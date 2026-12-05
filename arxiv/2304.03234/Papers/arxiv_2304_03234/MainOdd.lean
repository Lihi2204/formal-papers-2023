module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jop Briët, Davi Castro-Silva, "On the
   Threshold for Szemerédi's Theorem with Random Differences", arXiv:2304.03234 (v2),
   https://arxiv.org/abs/2304.03234v2, DOI: https://doi.org/10.37236/12415. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.MixedOperatorNorm
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2304_03234.Defs
public import Papers.arxiv_2304_03234.Reduction

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Odd-Length Progression Preparation, Good Sequences, and Pair Matrices

Formalizes Sections 3.3–3.4 of Briët–Castro-Silva (`arXiv:2304.03234v2`), preparing the odd
progression case `k = 2 * r + 1`:

1. **Odd-progression sign lifts** (`oddProg`, `oddPairProg`, `oddLiftSign`): shifted `2r`-term
   progression windows and multiplicative `±1` lifts `Z^{⊙s}` with symmetric-difference product
   `oddLiftSign_mul_oddLiftSign`.
2. **Existence of good difference sequences** (`exists_good_diffSeq_odd`): selects a fixed
   `D : Fin m → G` retaining bilinear sign correlation while satisfying the collision bound and the
   `24 r log |G|` nonzero-difference multiplicity bound.
3. **Symmetric pair matrices and operator-norm lower bound** (`pairMatrix`, `pairMatrix_isSymm`,
   `sum_pairMatrix_mul_oddLiftSign`, `avg_inftyToOneNorm_pairMatrix_ge`): lifts bilinear sign
   averages to `Matrix.inftyToOneNorm` expectations over `s`-element subsets.

(The companion modules `Papers.arxiv_2304_03234.MainOddHypergraph` and
`Papers.arxiv_2304_03234.MainOddBound` perform hypergraph pruning and apply Rademacher Khintchine
to deduce the odd-case threshold bound.)

## Main declarations

* `oddProg`, `oddProg_def`, `oddPairProg`, `oddPairProg_def`, `card_oddPairProg_eq_zero`,
  `oddProg_props_of_card`, `ne_zero_of_oddPairProg_card`
* `oddLiftSign`, `oddLiftSign_def`, `oddLiftSign_abs`, `oddLiftSign_mul_oddLiftSign`
* `exists_good_diffSeq_odd`
* `pairMatrix`, `pairMatrix_def`, `pairMatrix_nonneg`, `pairMatrix_isSymm`,
  `sum_pairMatrix_mul_oddLiftSign`, `avg_inftyToOneNorm_pairMatrix_ge`

## Source correspondence

* Jop Briët and Davi Castro-Silva, *On the Threshold for Szemerédi's Theorem with Random
  Differences*, `arXiv:2304.03234v2` (`random_szemeredi.tex`): Sections 3.3–3.4 (pp. 11–13,
  lines 637–753).

## Formalization Notes

None beyond the small-group, Khintchine, and Kim–Vu hypotheses made explicit in the companion
errata module; the proofs compile under standard Lean axioms.
-/

@[expose] public section

open Finset
open scoped BigOperators Matrix.Norms.L2Operator

namespace Papers.arxiv_2304_03234

/-! ### 1. Shifted Progressions and Multiplicative Sign Lifts -/

/-- The shifted progression `{x + ℓ • D i | 1 ≤ ℓ ≤ 2 * r}` used in the odd-`k` pairing. -/
def oddProg {G : Type*} [AddCommGroup G] [DecidableEq G] {m : ℕ}
    (D : Fin m → G) (i : Fin m) (r : ℕ) (x : G) : Finset G :=
  (Finset.Icc 1 (2 * r)).image fun ℓ ↦ x + ℓ • D i

/-- Definitional unfolding of `oddProg`. -/
theorem oddProg_def {G : Type*} [AddCommGroup G] [DecidableEq G] {m : ℕ}
    (D : Fin m → G) (i : Fin m) (r : ℕ) (x : G) :
    oddProg D i r x = (Finset.Icc 1 (2 * r)).image fun ℓ ↦ x + ℓ • D i :=
  rfl

/-- The paired progression `oddProg D i r x ∪ oddProg D j r x` for `k = 2 * r + 1`. -/
def oddPairProg {G : Type*} [AddCommGroup G] [DecidableEq G] {m : ℕ}
    (D : Fin m → G) (i j : Fin m) (r : ℕ) (x : G) : Finset G :=
  oddProg D i r x ∪ oddProg D j r x

/-- Definitional unfolding of `oddPairProg`. -/
theorem oddPairProg_def {G : Type*} [AddCommGroup G] [DecidableEq G] {m : ℕ}
    (D : Fin m → G) (i j : Fin m) (r : ℕ) (x : G) :
    oddPairProg D i j r x = oddProg D i r x ∪ oddProg D j r x :=
  rfl

/-- The lifted `{-1, 1}` sign `∏ y ∈ S, signZ Z y` associated to a subset `S : Finset G`. -/
def oddLiftSign {G : Type*} (Z : G → Bool) (S : Finset G) : ℝ :=
  ∏ y ∈ S, signZ Z y

/-- Definitional unfolding of `oddLiftSign`. -/
theorem oddLiftSign_def {G : Type*} (Z : G → Bool) (S : Finset G) :
    oddLiftSign Z S = ∏ y ∈ S, signZ Z y :=
  rfl

/-- Every lifted sign has absolute value `1`. -/
@[simp]
theorem oddLiftSign_abs {G : Type*} (Z : G → Bool) (S : Finset G) : |oddLiftSign Z S| = 1 := by
  rw [oddLiftSign_def, Finset.abs_prod]
  exact Finset.prod_eq_one fun y _ ↦ signZ_abs Z y

/-- Multiplying two lifted signs cancels repeated elements via `signZ Z y ^ 2 = 1`, leaving the
product over the symmetric difference `symmDiff S T`. -/
theorem oddLiftSign_mul_oddLiftSign {G : Type*} [DecidableEq G]
    (Z : G → Bool) (S T : Finset G) :
    oddLiftSign Z S * oddLiftSign Z T = ∏ y ∈ symmDiff S T, signZ Z y := by
  rw [oddLiftSign_def, oddLiftSign_def]
  have hS : S = (S \ T) ∪ (S ∩ T) := (Finset.sdiff_union_inter S T).symm
  have hT : T = (T \ S) ∪ (S ∩ T) := by
    rw [Finset.inter_comm]
    exact (Finset.sdiff_union_inter T S).symm
  have hdS : Disjoint (S \ T) (S ∩ T) := Finset.disjoint_sdiff_inter S T
  have hdT : Disjoint (T \ S) (S ∩ T) := by
    rw [Finset.inter_comm]
    exact Finset.disjoint_sdiff_inter T S
  have hprodS : (∏ y ∈ S, signZ Z y) =
      (∏ y ∈ S \ T, signZ Z y) * (∏ y ∈ S ∩ T, signZ Z y) := by
    conv_lhs => rw [hS]
    exact Finset.prod_union hdS
  have hprodT : (∏ y ∈ T, signZ Z y) =
      (∏ y ∈ T \ S, signZ Z y) * (∏ y ∈ S ∩ T, signZ Z y) := by
    conv_lhs => rw [hT]
    exact Finset.prod_union hdT
  have hsq : (∏ y ∈ S ∩ T, signZ Z y) * (∏ y ∈ S ∩ T, signZ Z y) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun y _ ↦ by rw [← sq, signZ_sq]
  rw [hprodS, hprodT]
  calc ((∏ y ∈ S \ T, signZ Z y) * (∏ y ∈ S ∩ T, signZ Z y)) *
        ((∏ y ∈ T \ S, signZ Z y) * (∏ y ∈ S ∩ T, signZ Z y))
      = (∏ y ∈ S \ T, signZ Z y) * (∏ y ∈ T \ S, signZ Z y) *
          ((∏ y ∈ S ∩ T, signZ Z y) * (∏ y ∈ S ∩ T, signZ Z y)) := by ring
    _ = (∏ y ∈ S \ T, signZ Z y) * (∏ y ∈ T \ S, signZ Z y) := by rw [hsq, mul_one]
    _ = ∏ y ∈ symmDiff S T, signZ Z y := by
        rw [Finset.symmDiff_def, Finset.prod_union disjoint_sdiff_sdiff]

private lemma oddProg_eq_image_zero {G : Type*} [AddCommGroup G] [DecidableEq G] {m : ℕ}
    (D : Fin m → G) (i : Fin m) (r : ℕ) (x : G) :
    oddProg D i r x = (oddProg D i r 0).image (x + ·) := by
  ext y
  simp only [oddProg_def, Finset.mem_image, zero_add]
  constructor
  · rintro ⟨ℓ, hℓ, rfl⟩
    exact ⟨ℓ • D i, ⟨ℓ, hℓ, rfl⟩, rfl⟩
  · rintro ⟨z, ⟨ℓ, hℓ, rfl⟩, rfl⟩
    exact ⟨ℓ, hℓ, rfl⟩

private lemma oddPairProg_eq_image_zero {G : Type*} [AddCommGroup G] [DecidableEq G] {m : ℕ}
    (D : Fin m → G) (i j : Fin m) (r : ℕ) (x : G) :
    oddPairProg D i j r x = (oddPairProg D i j r 0).image (x + ·) := by
  rw [oddPairProg_def, oddPairProg_def, Finset.image_union,
    ← oddProg_eq_image_zero, ← oddProg_eq_image_zero]

private lemma card_oddProg_eq_zero {G : Type*} [AddCommGroup G] [DecidableEq G] {m : ℕ}
    (D : Fin m → G) (i : Fin m) (r : ℕ) (x : G) :
    #(oddProg D i r x) = #(oddProg D i r 0) := by
  rw [oddProg_eq_image_zero]
  exact Finset.card_image_of_injective _ (add_right_injective x)

/-- Translation invariance of the cardinality of `oddPairProg D i j r x`. -/
theorem card_oddPairProg_eq_zero {G : Type*} [AddCommGroup G] [DecidableEq G] {m : ℕ}
    (D : Fin m → G) (i j : Fin m) (r : ℕ) (x : G) :
    #(oddPairProg D i j r x) = #(oddPairProg D i j r 0) := by
  rw [oddPairProg_eq_image_zero]
  exact Finset.card_image_of_injective _ (add_right_injective x)

private lemma card_oddProg_le {G : Type*} [AddCommGroup G] [DecidableEq G] {m : ℕ}
    (D : Fin m → G) (i : Fin m) (r : ℕ) (x : G) : #(oddProg D i r x) ≤ 2 * r := by
  rw [oddProg_def]
  exact (Finset.card_image_le).trans (by simp [Nat.card_Icc])

private lemma card_oddPairProg_le {G : Type*} [AddCommGroup G] [DecidableEq G] {m : ℕ}
    (D : Fin m → G) (i j : Fin m) (r : ℕ) (x : G) : #(oddPairProg D i j r x) ≤ 4 * r := by
  rw [oddPairProg_def]
  exact (Finset.card_union_le _ _).trans (by
    have h1 := card_oddProg_le D i r x
    have h2 := card_oddProg_le D j r x
    omega)

/-- Structural properties of `oddProg D i r x` and `oddProg D j r x` when
`#(oddPairProg D i j r 0) = 4 * r`: each has size `2 * r`, they are disjoint, and the defining
maps from `Finset.Icc 1 (2 * r)` are injective. -/
theorem oddProg_props_of_card {G : Type*} [AddCommGroup G] [DecidableEq G] {m : ℕ}
    {D : Fin m → G} {i j : Fin m} {r : ℕ} (hpair : #(oddPairProg D i j r 0) = 4 * r) (x : G) :
    #(oddProg D i r x) = 2 * r ∧ #(oddProg D j r x) = 2 * r ∧
      Disjoint (oddProg D i r x) (oddProg D j r x) ∧
      Set.InjOn (fun ℓ ↦ x + ℓ • D i) (Finset.Icc 1 (2 * r) : Set ℕ) ∧
      Set.InjOn (fun ℓ ↦ x + ℓ • D j) (Finset.Icc 1 (2 * r) : Set ℕ) := by
  have hx : #(oddPairProg D i j r x) = 4 * r := (card_oddPairProg_eq_zero D i j r x).trans hpair
  have h1 := card_oddProg_le D i r x
  have h2 := card_oddProg_le D j r x
  have hu : #(oddProg D i r x ∪ oddProg D j r x) + #(oddProg D i r x ∩ oddProg D j r x) =
      #(oddProg D i r x) + #(oddProg D j r x) := Finset.card_union_add_card_inter _ _
  rw [← oddPairProg_def, hx] at hu
  have hci : #(oddProg D i r x) = 2 * r := by omega
  have hcj : #(oddProg D j r x) = 2 * r := by omega
  have hinter0 : #(oddProg D i r x ∩ oddProg D j r x) = 0 := by omega
  have hdisj : Disjoint (oddProg D i r x) (oddProg D j r x) :=
    Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hinter0)
  have hinj1 : Set.InjOn (fun ℓ ↦ x + ℓ • D i) (Finset.Icc 1 (2 * r) : Set ℕ) :=
    Finset.card_image_iff.mp (by rw [← oddProg_def, hci, Nat.card_Icc]; omega)
  have hinj2 : Set.InjOn (fun ℓ ↦ x + ℓ • D j) (Finset.Icc 1 (2 * r) : Set ℕ) :=
    Finset.card_image_iff.mp (by rw [← oddProg_def, hcj, Nat.card_Icc]; omega)
  exact ⟨hci, hcj, hdisj, hinj1, hinj2⟩

private lemma prod_signZ_oddPairProg_eq {G : Type*} [AddCommGroup G] [DecidableEq G] {m : ℕ}
    {D : Fin m → G} {i j : Fin m} {r : ℕ} (hpair : #(oddPairProg D i j r 0) = 4 * r)
    (Z : G → Bool) (x : G) :
    (∏ y ∈ oddPairProg D i j r x, signZ Z y) =
      ∏ ℓ ∈ Finset.Icc 1 (2 * r), signZ Z (x + ℓ • D i) * signZ Z (x + ℓ • D j) := by
  obtain ⟨_, _, hdisj, hinj1, hinj2⟩ := oddProg_props_of_card hpair x
  rw [oddPairProg_def, Finset.prod_union hdisj, oddProg_def, oddProg_def,
    Finset.prod_image (fun a ha b hb h ↦ hinj1 ha hb h),
    Finset.prod_image (fun a ha b hb h ↦ hinj2 ha hb h), Finset.prod_mul_distrib]

/-- When `#(oddPairProg D i j r 0) = 4 * r` and `|G|` is coprime to `(2 * r)!`, every multiple
`(ℓ : ℤ) • D j` with `ℓ ∈ Finset.Icc 1 (2 * r)` is nonzero. -/
theorem ne_zero_of_oddPairProg_card {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {m : ℕ} {D : Fin m → G} {i j : Fin m} {r : ℕ}
    (hcop : Nat.Coprime (Fintype.card G) (2 * r).factorial)
    (hpair : #(oddPairProg D i j r 0) = 4 * r) {ℓ : ℕ} (hℓ : ℓ ∈ Finset.Icc 1 (2 * r)) :
    (ℓ : ℤ) • D j ≠ 0 := by
  obtain ⟨_, _, _, _, hinj2⟩ := oddProg_props_of_card hpair 0
  rw [Finset.mem_Icc] at hℓ
  have hd0 : D j ≠ 0 := by
    intro h0
    have h12 : (1 : ℕ) ∈ Finset.Icc 1 (2 * r) ∧ (2 : ℕ) ∈ Finset.Icc 1 (2 * r) := by
      simp only [Finset.mem_Icc]; omega
    have heq := hinj2 h12.1 h12.2 (by simp [h0])
    omega
  have hℓ0 : (ℓ : ℤ) ≠ 0 := by exact_mod_cast (by omega : ℓ ≠ 0)
  have hℓt : (ℓ : ℤ).natAbs ≤ 2 * r := by simp [hℓ.2]
  intro hzero
  exact hd0 ((mul_bijective_of_coprime hcop hℓ0 hℓt).1 (by simpa using hzero))

/-! ### 2. Existence of a Good Difference Sequence -/

private lemma injOn_smul_of_ne_zero {G : Type*} [AddCommGroup G] [Fintype G]
    {r : ℕ} (hcop : Nat.Coprime (Fintype.card G) (2 * r).factorial) {d : G} (hd : d ≠ 0) :
    Set.InjOn (fun ℓ : ℕ ↦ (0 : G) + ℓ • d) (Finset.Icc 1 (2 * r)) := by
  intro a ha b hb heq
  simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb
  simp only [zero_add] at heq
  by_contra hne
  have hdiff : ((a : ℤ) - (b : ℤ)) • d = 0 := by
    rw [sub_smul, natCast_zsmul, natCast_zsmul, heq, sub_self]
  have hz0 : (a : ℤ) - (b : ℤ) ≠ 0 := by omega
  have hzt : ((a : ℤ) - (b : ℤ)).natAbs ≤ 2 * r := by omega
  exact hd ((mul_bijective_of_coprime hcop hz0 hzt).1 (by simpa using hdiff))

private lemma oddPairProg_ne_imp {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {m r : ℕ} (hcop : Nat.Coprime (Fintype.card G) (2 * r).factorial)
    (D : Fin m → G) (i j : Fin m) (h : #(oddPairProg D i j r 0) ≠ 4 * r) :
    D i = 0 ∨ D j = 0 ∨
      ∃ ℓ ∈ Finset.Icc 1 (2 * r), ∃ ℓ' ∈ Finset.Icc 1 (2 * r),
        (ℓ : ℤ) • D i = (ℓ' : ℤ) • D j := by
  by_contra hno
  push Not at hno
  rcases hno with ⟨hdi, hdj, hdisj_el⟩
  have hi_card : #(oddProg D i r 0) = 2 * r := by
    rw [oddProg_def, Finset.card_image_of_injOn (injOn_smul_of_ne_zero hcop hdi)]
    simp [Nat.card_Icc]
  have hj_card : #(oddProg D j r 0) = 2 * r := by
    rw [oddProg_def, Finset.card_image_of_injOn (injOn_smul_of_ne_zero hcop hdj)]
    simp [Nat.card_Icc]
  have hdisj : Disjoint (oddProg D i r 0) (oddProg D j r 0) := by
    rw [Finset.disjoint_left]
    intro y hyi hyj
    rw [oddProg_def, Finset.mem_image] at hyi hyj
    rcases hyi with ⟨ℓ, hℓ, rfl⟩
    rcases hyj with ⟨ℓ', hℓ', heq⟩
    simp only [zero_add, ← natCast_zsmul] at heq
    exact hdisj_el ℓ hℓ ℓ' hℓ' heq.symm
  apply h
  rw [oddPairProg_def, Finset.card_union_of_disjoint hdisj, hi_card, hj_card]
  omega

private lemma sum_eq_zero_coord_real {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {m : ℕ} (i : Fin m) :
    (∑ D : Fin m → G, if D i = 0 then (1 : ℝ) else 0) = (Fintype.card G : ℝ) ^ (m - 1) := by
  let e : (Fin m → G) ≃ G × ({k : Fin m // k ≠ i} → G) :=
    { toFun := fun D ↦ (D i, fun k ↦ D k.1)
      invFun := fun p k ↦ if h : k = i then p.1 else p.2 ⟨k, h⟩
      left_inv := fun D ↦ by ext k; dsimp only; split_ifs with hk <;> [rw [hk]; rfl]
      right_inv := fun p ↦ Prod.ext (by simp) (by ext k; simp [k.2]) }
  have hcomp : (∑ D : Fin m → G, if D i = 0 then (1 : ℝ) else 0) =
      ∑ p : G × ({k : Fin m // k ≠ i} → G), if p.1 = 0 then (1 : ℝ) else 0 :=
    Fintype.sum_equiv e _ _ fun _ ↦ rfl
  rw [hcomp, Fintype.sum_prod_type_right]
  have hcard : Fintype.card {k : Fin m // k ≠ i} = m - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin]
    have h1 : Fintype.card {k : Fin m // k = i} = 1 := by simp
    rw [h1]
  simp [hcard]

private lemma sum_zsmul_eq_coord_real {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {m r : ℕ} (hcop : Nat.Coprime (Fintype.card G) (2 * r).factorial)
    {i j : Fin m} (hij : i ≠ j) {ℓ ℓ' : ℕ}
    (hℓ : ℓ ∈ Finset.Icc 1 (2 * r)) :
    (∑ D : Fin m → G, if (ℓ : ℤ) • D i = (ℓ' : ℤ) • D j then (1 : ℝ) else 0) =
      (Fintype.card G : ℝ) ^ (m - 1) := by
  have hm2 : 2 ≤ m := by
    have hle := Finset.card_le_card (Finset.subset_univ ({i, j} : Finset (Fin m)))
    rwa [Finset.card_pair hij, Finset.card_univ, Fintype.card_fin] at hle
  let e : (Fin m → G) ≃ G × G × ({k : Fin m // k ≠ i ∧ k ≠ j} → G) :=
    { toFun := fun D ↦ (D i, D j, fun k ↦ D k.1)
      invFun := fun p k ↦
        if hk1 : k = i then p.1
        else if hk2 : k = j then p.2.1
        else p.2.2 ⟨k, hk1, hk2⟩
      left_inv := fun D ↦ by
        ext k; dsimp only; split_ifs with hk1 hk2 <;> [rw [hk1]; rw [hk2]; rfl]
      right_inv := fun ⟨a, b, f⟩ ↦ Prod.ext (by simp)
        (Prod.ext (by simp [hij.symm]) (by ext ⟨k, hk1, hk2⟩; simp [hk1, hk2])) }
  have hcomp :
      (∑ D : Fin m → G, if (ℓ : ℤ) • D i = (ℓ' : ℤ) • D j then (1 : ℝ) else 0) =
        ∑ p : G × G × ({k : Fin m // k ≠ i ∧ k ≠ j} → G),
          if (ℓ : ℤ) • p.1 = (ℓ' : ℤ) • p.2.1 then (1 : ℝ) else 0 :=
    Fintype.sum_equiv e _ _ fun _ ↦ rfl
  rw [Finset.mem_Icc] at hℓ
  have hℓ0 : (ℓ : ℤ) ≠ 0 := by exact_mod_cast (by omega : ℓ ≠ 0)
  have hℓt : (ℓ : ℤ).natAbs ≤ 2 * r := by simp [hℓ.2]
  let mulL : G ≃ G := Equiv.ofBijective (fun d : G ↦ (ℓ : ℤ) • d)
    (mul_bijective_of_coprime hcop hℓ0 hℓt)
  rw [hcomp]
  simp_rw [Fintype.sum_prod_type]
  have hinner : ∀ b : G,
      (∑ a : G, ∑ _f : {k : Fin m // k ≠ i ∧ k ≠ j} → G,
          if (ℓ : ℤ) • a = (ℓ' : ℤ) • b then (1 : ℝ) else 0) =
        (Fintype.card G : ℝ) ^ (m - 2) := fun b ↦ by
    have hswap :
        (∑ a : G, ∑ _f : {k : Fin m // k ≠ i ∧ k ≠ j} → G,
            if (ℓ : ℤ) • a = (ℓ' : ℤ) • b then (1 : ℝ) else 0) =
          (∑ y : G, if y = (ℓ' : ℤ) • b then (1 : ℝ) else 0) *
            (Fintype.card ({k : Fin m // k ≠ i ∧ k ≠ j} → G) : ℝ) := by
      simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, mul_comm]
      congr 1
      exact Fintype.sum_equiv mulL _ (fun y ↦ if y = (ℓ' : ℤ) • b then (1 : ℝ) else 0)
        fun _ ↦ rfl
    have hcard_rest : Fintype.card {k : Fin m // k ≠ i ∧ k ≠ j} = m - 2 := by
      have hset : (Finset.univ.filter fun k : Fin m ↦ k ≠ i ∧ k ≠ j) =
          (Finset.univ : Finset (Fin m)) \ {i, j} := by
        ext k; simp [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
      rw [Fintype.card_subtype, hset, Finset.card_sdiff_of_subset (Finset.subset_univ _),
        Finset.card_univ, Fintype.card_fin, Finset.card_pair hij]
    rw [hswap]
    simp [hcard_rest]
  rw [Finset.sum_comm]
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hm1 : m - 1 = (m - 2) + 1 := by omega
  rw [hm1, pow_succ, mul_comm]

private lemma card_Icc_int_erase_zero (r : ℕ) :
    #((Finset.Icc (-(2 * (r : ℤ))) (2 * (r : ℤ))).erase 0) = 4 * r := by
  have h0 : (0 : ℤ) ∈ Finset.Icc (-(2 * (r : ℤ))) (2 * (r : ℤ)) := by
    simp only [Finset.mem_Icc]; omega
  rw [Finset.card_erase_of_mem h0, Int.card_Icc]
  omega

private lemma card_bad_mult_pair_le {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {m r : ℕ} (hm_le : m ≤ Fintype.card G)
    (hcop : Nat.Coprime (Fintype.card G) (2 * r).factorial)
    (x : G) {ℓ : ℤ} (hℓ0 : ℓ ≠ 0) (hℓt : ℓ.natAbs ≤ 2 * r) :
    (#(Finset.univ.filter fun D : Fin m → G ↦
        6 * Real.log (Fintype.card G : ℝ) <
          ∑ i : Fin m, if ℓ • D i = x then (1 : ℝ) else 0) : ℝ) ≤
      (Fintype.card G : ℝ) ^ m * Real.exp 2 / (Fintype.card G : ℝ) ^ 6 := by
  let N : ℝ := (Fintype.card G : ℝ)
  have hN_pos : 0 < N := by dsimp only [N]; exact_mod_cast Fintype.card_pos (α := G)
  let S : Finset (Fin m → G) := Finset.univ.filter fun D ↦
    6 * Real.log N < ∑ i : Fin m, if ℓ • D i = x then (1 : ℝ) else 0
  have hexp6 : Real.exp (6 * Real.log N) = N ^ 6 := by
    rw [show (6 : ℝ) * Real.log N = ((6 : ℕ) : ℝ) * Real.log N by norm_num,
      Real.exp_nat_mul, Real.exp_log hN_pos]
  have hmarkov : (#S : ℝ) * N ^ 6 ≤
      ∑ D : Fin m → G, Real.exp (∑ i : Fin m, if ℓ • D i = x then (1 : ℝ) else 0) := by
    calc (#S : ℝ) * N ^ 6
        = ∑ _D ∈ S, Real.exp (6 * Real.log N) := by
          rw [Finset.sum_const, nsmul_eq_mul, hexp6]
      _ ≤ ∑ D ∈ S, Real.exp (∑ i : Fin m, if ℓ • D i = x then (1 : ℝ) else 0) :=
          Finset.sum_le_sum fun D hD ↦
            Real.exp_le_exp.mpr ((Finset.mem_filter.mp hD).2).le
      _ ≤ ∑ D : Fin m → G, Real.exp (∑ i : Fin m, if ℓ • D i = x then (1 : ℝ) else 0) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun _ _ _ ↦
            (Real.exp_pos _).le
  have hexp_sum :
      (∑ D : Fin m → G, Real.exp (∑ i : Fin m, if ℓ • D i = x then (1 : ℝ) else 0)) =
        ∏ _i : Fin m, ∑ d : G, Real.exp (if ℓ • d = x then (1 : ℝ) else 0) := by
    simp_rw [Real.exp_sum]
    exact (Fintype.prod_sum fun _ d ↦ Real.exp (if ℓ • d = x then (1 : ℝ) else 0)).symm
  let mulL : G ≃ G := Equiv.ofBijective (fun d : G ↦ ℓ • d)
    (mul_bijective_of_coprime hcop hℓ0 hℓt)
  have hsingle : (∑ d : G, Real.exp (if ℓ • d = x then (1 : ℝ) else 0)) ≤ N + 2 := by
    have heq : (∑ d : G, Real.exp (if ℓ • d = x then (1 : ℝ) else 0)) =
        ∑ y : G, if y = x then Real.exp 1 else (1 : ℝ) := by
      refine Fintype.sum_equiv mulL _ _ fun d ↦ ?_
      dsimp only [mulL, Equiv.ofBijective, Equiv.coe_fn_mk]
      split_ifs <;> simp
    have hsplit : (∑ y : G, if y = x then Real.exp 1 else (1 : ℝ)) =
        Real.exp 1 + ((Fintype.card G - 1 : ℕ) : ℝ) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x), ite_eq_left rfl]
      congr 1
      have hconst : ∀ y ∈ Finset.univ.erase x,
          (if y = x then Real.exp 1 else (1 : ℝ)) = 1 := fun y hy ↦
        ite_eq_right (Finset.ne_of_mem_erase hy)
      rw [Finset.sum_congr rfl hconst, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, nsmul_eq_mul, mul_one]
    have hcard1 : ((Fintype.card G - 1 : ℕ) : ℝ) = N - 1 := by
      have hg : 1 ≤ Fintype.card G := Fintype.card_pos
      rw [Nat.cast_sub hg, Nat.cast_one]
    have hexp1 : Real.exp 1 ≤ 3 := (Real.exp_one_lt_d9.le).trans (by norm_num)
    linarith [heq, hsplit, hcard1]
  have hpow_le : (N + 2) ^ m ≤ N ^ m * Real.exp 2 := by
    have h1 : N + 2 ≤ N * Real.exp (2 / N) := by
      have hle := Real.add_one_le_exp (2 / N)
      have hmul : N * (2 / N + 1) ≤ N * Real.exp (2 / N) :=
        mul_le_mul_of_nonneg_left hle hN_pos.le
      have hrew : N * (2 / N + 1) = N + 2 := by field_simp [hN_pos.ne']; ring
      linarith
    calc (N + 2) ^ m ≤ (N * Real.exp (2 / N)) ^ m :=
          pow_le_pow_left₀ (by positivity) h1 m
      _ = N ^ m * (Real.exp (2 / N)) ^ m := mul_pow _ _ _
      _ = N ^ m * Real.exp ((m : ℝ) * (2 / N)) := by rw [← Real.exp_nat_mul]
      _ ≤ N ^ m * Real.exp 2 := by
          gcongr
          rw [mul_div_assoc', div_le_iff₀ hN_pos]
          have hmN : (m : ℝ) ≤ N := by dsimp only [N]; exact_mod_cast hm_le
          linarith
  have hprod_le :
      (∏ _i : Fin m, ∑ d : G, Real.exp (if ℓ • d = x then (1 : ℝ) else 0)) ≤
        N ^ m * Real.exp 2 := by
    calc (∏ _i : Fin m, ∑ d : G, Real.exp (if ℓ • d = x then (1 : ℝ) else 0))
        ≤ ∏ _i : Fin m, (N + 2) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le)
            fun _ _ ↦ hsingle
      _ = (N + 2) ^ m := by simp
      _ ≤ N ^ m * Real.exp 2 := hpow_le
  have htot : (#S : ℝ) * N ^ 6 ≤ N ^ m * Real.exp 2 := hmarkov.trans (hexp_sum ▸ hprod_le)
  exact (le_div_iff₀ (pow_pos hN_pos 6)).mpr htot

private lemma card_good_avg_diffSeq_gt {G : Type*} [AddCommGroup G] [Fintype G]
    {m : ℕ} (hm_pos : 1 ≤ m) {c1 : ℝ} (hc1 : 0 < c1) {X : (Fin m → G) → ℝ}
    (hX_le : ∀ D, X D ≤ (m : ℝ) ^ 2 * (Fintype.card G : ℝ))
    (havg_X : c1 * (m : ℝ) ^ 2 * (Fintype.card G : ℝ) ≤
      ((Fintype.card G : ℝ) ^ m)⁻¹ * ∑ D : Fin m → G, X D) :
    (c1 / 2) * (Fintype.card G : ℝ) ^ m <
      (#(Finset.univ.filter fun D : Fin m → G ↦
        (c1 / 2) * (m : ℝ) ^ 2 * (Fintype.card G : ℝ) ≤ X D) : ℝ) := by
  classical
  let N : ℝ := (Fintype.card G : ℝ)
  have hN_pos : 0 < N := by dsimp only [N]; exact_mod_cast Fintype.card_pos (α := G)
  have hm_pos_r : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  have hNm_pos : 0 < N ^ m := pow_pos hN_pos m
  have hm2N_pos : 0 < (m : ℝ) ^ 2 * N := by positivity
  have hc1_le : c1 ≤ 1 := by
    have hbound : (N ^ m)⁻¹ * ∑ D : Fin m → G, X D ≤ (m : ℝ) ^ 2 * N := by
      calc (N ^ m)⁻¹ * ∑ D : Fin m → G, X D
          ≤ (N ^ m)⁻¹ * ∑ _D : Fin m → G, ((m : ℝ) ^ 2 * N) := by
            gcongr with D; exact hX_le D
        _ = (m : ℝ) ^ 2 * N := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
              nsmul_eq_mul, Nat.cast_pow]
            change (N ^ m)⁻¹ * (N ^ m * ((m : ℝ) ^ 2 * N)) = (m : ℝ) ^ 2 * N
            field_simp [hNm_pos.ne']
    have hmul : c1 * ((m : ℝ) ^ 2 * N) ≤ 1 * ((m : ℝ) ^ 2 * N) := by linarith [havg_X, hbound]
    exact le_of_mul_le_mul_right hmul hm2N_pos
  let B : Finset (Fin m → G) := Finset.univ.filter fun D ↦ (c1 / 2) * (m : ℝ) ^ 2 * N ≤ X D
  change (c1 / 2) * N ^ m < (#B : ℝ)
  by_cases hBall : B = Finset.univ
  · have hcardB : (#B : ℝ) = N ^ m := by
      rw [hBall, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    rw [hcardB]
    nlinarith
  · have hne : (Finset.univ \ B).Nonempty :=
      Finset.nonempty_iff_ne_empty.mpr fun he ↦ hBall (Finset.eq_univ_iff_forall.mpr fun D ↦
        by_contra fun hD ↦ Finset.notMem_empty D (he ▸ Finset.mem_sdiff.mpr
          ⟨Finset.mem_univ D, hD⟩))
    have hsum_split : ∑ D : Fin m → G, X D = (∑ D ∈ B, X D) + ∑ D ∈ Finset.univ \ B, X D := by
      rw [← Finset.sum_sdiff (Finset.subset_univ B), add_comm]
    have hB_sum : ∑ D ∈ B, X D ≤ (#B : ℝ) * ((m : ℝ) ^ 2 * N) := by
      calc ∑ D ∈ B, X D ≤ ∑ _D ∈ B, ((m : ℝ) ^ 2 * N) := Finset.sum_le_sum fun D _ ↦ hX_le D
        _ = (#B : ℝ) * ((m : ℝ) ^ 2 * N) := by rw [Finset.sum_const, nsmul_eq_mul]
    have hBc_sum :
        ∑ D ∈ Finset.univ \ B, X D <
          (#(Finset.univ \ B) : ℝ) * ((c1 / 2) * (m : ℝ) ^ 2 * N) := by
      calc ∑ D ∈ Finset.univ \ B, X D
          < ∑ _D ∈ Finset.univ \ B, ((c1 / 2) * (m : ℝ) ^ 2 * N) :=
            Finset.sum_lt_sum_of_nonempty hne fun D hD ↦ by
              have hnot : D ∉ B := (Finset.mem_sdiff.mp hD).2
              simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
              exact hnot
        _ = (#(Finset.univ \ B) : ℝ) * ((c1 / 2) * (m : ℝ) ^ 2 * N) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hcard_sdiff : (#(Finset.univ \ B) : ℝ) = N ^ m - (#B : ℝ) := by
      have hsub : #(Finset.univ \ B) = Fintype.card G ^ m - #B := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ B), Finset.card_univ,
          Fintype.card_fun, Fintype.card_fin]
      rw [hsub, Nat.cast_sub (by simpa [Fintype.card_fun] using Finset.card_le_univ B)]
      push_cast; rfl
    rw [hcard_sdiff] at hBc_sum
    have havg_mul : N ^ m * (c1 * (m : ℝ) ^ 2 * N) ≤ ∑ D : Fin m → G, X D :=
      (le_inv_mul_iff₀ hNm_pos).mp havg_X
    have hlt_main : N ^ m * (c1 * (m : ℝ) ^ 2 * N) <
        (#B : ℝ) * ((m : ℝ) ^ 2 * N) + (N ^ m - (#B : ℝ)) * ((c1 / 2) * (m : ℝ) ^ 2 * N) := by
      linarith [havg_mul, hsum_split, hB_sum, hBc_sum]
    have hdiv : (c1 / 2) * N ^ m < (#B : ℝ) * (1 - c1 / 2) := by
      have hfactor :
          N ^ m * (c1 * (m : ℝ) ^ 2 * N) -
            ((#B : ℝ) * ((m : ℝ) ^ 2 * N) +
              (N ^ m - (#B : ℝ)) * ((c1 / 2) * (m : ℝ) ^ 2 * N)) =
            ((c1 / 2) * N ^ m - (#B : ℝ) * (1 - c1 / 2)) * ((m : ℝ) ^ 2 * N) := by ring
      nlinarith
    have h1c : (#B : ℝ) * (1 - c1 / 2) ≤ (#B : ℝ) := by nlinarith
    linarith

private lemma card_bad_distinct_diffSeq_le {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {r m : ℕ} (hm_pos : 1 ≤ m) {L R : Finset (Fin m)} (hdisj : Disjoint L R)
    (hcop : Nat.Coprime (Fintype.card G) (2 * r).factorial) {c1 : ℝ} (hc1 : 0 < c1) :
    (#(Finset.univ.filter fun D : Fin m → G ↦
        (4 / c1) * (4 * (r : ℝ) ^ 2 + 2) * (m : ℝ) ^ 2 / (Fintype.card G : ℝ) <
          (#((L ×ˢ R).filter fun ij ↦ #(oddPairProg D ij.1 ij.2 r 0) ≠ 4 * r) : ℝ)) : ℝ) ≤
      (c1 / 4) * (Fintype.card G : ℝ) ^ m := by
  let N : ℝ := (Fintype.card G : ℝ)
  have hN_pos : 0 < N := by dsimp only [N]; exact_mod_cast Fintype.card_pos (α := G)
  have hm_pos_r : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  let thr : ℝ := (4 / c1) * (4 * (r : ℝ) ^ 2 + 2) * (m : ℝ) ^ 2 / N
  have hthr_pos : 0 < thr := by positivity
  let bad1 : Finset (Fin m → G) := Finset.univ.filter fun D ↦
    thr < (#((L ×ˢ R).filter fun ij ↦ #(oddPairProg D ij.1 ij.2 r 0) ≠ 4 * r) : ℝ)
  have hpair_sum : ∀ ij ∈ L ×ˢ R,
      (∑ D : Fin m → G, if #(oddPairProg D ij.1 ij.2 r 0) ≠ 4 * r then (1 : ℝ) else 0) ≤
        (4 * (r : ℝ) ^ 2 + 2) * N ^ (m - 1) := by
    intro ij hij
    rcases Finset.mem_product.mp hij with ⟨hiL, hjR⟩
    have hne : ij.1 ≠ ij.2 := fun h ↦ Finset.disjoint_left.mp hdisj hiL (h ▸ hjR)
    let i := ij.1
    let j := ij.2
    change (∑ D : Fin m → G, if #(oddPairProg D i j r 0) ≠ 4 * r then (1 : ℝ) else 0) ≤
      (4 * (r : ℝ) ^ 2 + 2) * N ^ (m - 1)
    have hpt_le : ∀ D : Fin m → G,
        (if #(oddPairProg D i j r 0) ≠ 4 * r then (1 : ℝ) else 0) ≤
          (if D i = 0 then (1 : ℝ) else 0) + (if D j = 0 then (1 : ℝ) else 0) +
            ∑ ℓ ∈ Finset.Icc 1 (2 * r), ∑ ℓ' ∈ Finset.Icc 1 (2 * r),
              (if (ℓ : ℤ) • D i = (ℓ' : ℤ) • D j then (1 : ℝ) else 0) := fun D ↦ by
      by_cases hneq : #(oddPairProg D i j r 0) ≠ 4 * r
      · rw [ite_eq_left hneq]
        rcases oddPairProg_ne_imp hcop D i j hneq with hi0 | hj0 | ⟨ℓ, hℓ, ℓ', hℓ', heq⟩
        · have h1 : (1 : ℝ) ≤ if D i = 0 then (1 : ℝ) else 0 := by simp [hi0]
          have hnn1 : 0 ≤ if D j = 0 then (1 : ℝ) else 0 := by split_ifs <;> norm_num
          have hnn2 : 0 ≤ ∑ ℓ ∈ Finset.Icc 1 (2 * r), ∑ ℓ' ∈ Finset.Icc 1 (2 * r),
              (if (ℓ : ℤ) • D i = (ℓ' : ℤ) • D j then (1 : ℝ) else 0) :=
            Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num
          linarith
        · have h1 : (1 : ℝ) ≤ if D j = 0 then (1 : ℝ) else 0 := by simp [hj0]
          have hnn1 : 0 ≤ if D i = 0 then (1 : ℝ) else 0 := by split_ifs <;> norm_num
          have hnn2 : 0 ≤ ∑ ℓ ∈ Finset.Icc 1 (2 * r), ∑ ℓ' ∈ Finset.Icc 1 (2 * r),
              (if (ℓ : ℤ) • D i = (ℓ' : ℤ) • D j then (1 : ℝ) else 0) :=
            Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num
          linarith
        · have h1 : (1 : ℝ) ≤ ∑ ℓ ∈ Finset.Icc 1 (2 * r), ∑ ℓ' ∈ Finset.Icc 1 (2 * r),
              (if (ℓ : ℤ) • D i = (ℓ' : ℤ) • D j then (1 : ℝ) else 0) := by
            refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg
              fun _ _ ↦ by split_ifs <;> norm_num) hℓ)
            refine le_trans ?_ (Finset.single_le_sum
              (fun _ _ ↦ by split_ifs <;> norm_num) hℓ')
            simp [heq]
          have hnn1 : 0 ≤ if D i = 0 then (1 : ℝ) else 0 := by split_ifs <;> norm_num
          have hnn2 : 0 ≤ if D j = 0 then (1 : ℝ) else 0 := by split_ifs <;> norm_num
          linarith
      · rw [ite_eq_right hneq]
        positivity
    calc (∑ D : Fin m → G, if #(oddPairProg D i j r 0) ≠ 4 * r then (1 : ℝ) else 0)
        ≤ ∑ D : Fin m → G, ((if D i = 0 then (1 : ℝ) else 0) +
            (if D j = 0 then (1 : ℝ) else 0) +
            ∑ ℓ ∈ Finset.Icc 1 (2 * r), ∑ ℓ' ∈ Finset.Icc 1 (2 * r),
              (if (ℓ : ℤ) • D i = (ℓ' : ℤ) • D j then (1 : ℝ) else 0)) :=
          Finset.sum_le_sum fun D _ ↦ hpt_le D
      _ = (∑ D : Fin m → G, if D i = 0 then (1 : ℝ) else 0) +
            (∑ D : Fin m → G, if D j = 0 then (1 : ℝ) else 0) +
            ∑ ℓ ∈ Finset.Icc 1 (2 * r), ∑ ℓ' ∈ Finset.Icc 1 (2 * r),
              ∑ D : Fin m → G, if (ℓ : ℤ) • D i = (ℓ' : ℤ) • D j then (1 : ℝ) else 0 := by
          simp_rw [Finset.sum_add_distrib]
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ℓ _ ↦ Finset.sum_comm
      _ = N ^ (m - 1) + N ^ (m - 1) +
            ∑ ℓ ∈ Finset.Icc 1 (2 * r), ∑ _ℓ' ∈ Finset.Icc 1 (2 * r), N ^ (m - 1) := by
          rw [sum_eq_zero_coord_real i, sum_eq_zero_coord_real j]
          congr 1
          refine Finset.sum_congr rfl fun ℓ hℓ ↦ Finset.sum_congr rfl fun ℓ' _ ↦ ?_
          exact sum_zsmul_eq_coord_real hcop hne hℓ
      _ = (4 * (r : ℝ) ^ 2 + 2) * N ^ (m - 1) := by
          simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
          have hcc : 2 * r + 1 - 1 = 2 * r := by omega
          rw [hcc]
          push_cast
          ring
  have hsum_bad1 :
      (∑ D : Fin m → G,
        (#((L ×ˢ R).filter fun ij ↦ #(oddPairProg D ij.1 ij.2 r 0) ≠ 4 * r) : ℝ)) ≤
        (4 * (r : ℝ) ^ 2 + 2) * (m : ℝ) ^ 2 * N ^ (m - 1) := by
    have hrew :
        (∑ D : Fin m → G,
          (#((L ×ˢ R).filter fun ij ↦ #(oddPairProg D ij.1 ij.2 r 0) ≠ 4 * r) : ℝ)) =
          ∑ ij ∈ L ×ˢ R, ∑ D : Fin m → G,
            if #(oddPairProg D ij.1 ij.2 r 0) ≠ 4 * r then (1 : ℝ) else 0 := by
      have h1 : ∀ D : Fin m → G,
          (#((L ×ˢ R).filter fun ij ↦ #(oddPairProg D ij.1 ij.2 r 0) ≠ 4 * r) : ℝ) =
            ∑ ij ∈ L ×ˢ R, if #(oddPairProg D ij.1 ij.2 r 0) ≠ 4 * r then (1 : ℝ) else 0 := by
        intro D; rw [Finset.card_filter, Nat.cast_sum]; simp
      simp_rw [h1]
      exact Finset.sum_comm
    rw [hrew]
    have hLR_le : (#(L ×ˢ R) : ℝ) ≤ (m : ℝ) ^ 2 := by
      have hL : (#L : ℝ) ≤ (m : ℝ) := by
        exact_mod_cast (Finset.card_le_univ L).trans_eq (Fintype.card_fin m)
      have hR : (#R : ℝ) ≤ (m : ℝ) := by
        exact_mod_cast (Finset.card_le_univ R).trans_eq (Fintype.card_fin m)
      rw [Finset.card_product, Nat.cast_mul]
      nlinarith
    calc (∑ ij ∈ L ×ˢ R, ∑ D : Fin m → G,
          if #(oddPairProg D ij.1 ij.2 r 0) ≠ 4 * r then (1 : ℝ) else 0)
        ≤ ∑ _ij ∈ L ×ˢ R, (4 * (r : ℝ) ^ 2 + 2) * N ^ (m - 1) :=
          Finset.sum_le_sum fun ij hij ↦ hpair_sum ij hij
      _ = (#(L ×ˢ R) : ℝ) * ((4 * (r : ℝ) ^ 2 + 2) * N ^ (m - 1)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (m : ℝ) ^ 2 * ((4 * (r : ℝ) ^ 2 + 2) * N ^ (m - 1)) := by gcongr
      _ = (4 * (r : ℝ) ^ 2 + 2) * (m : ℝ) ^ 2 * N ^ (m - 1) := by ring
  have hmarkov1 : (#bad1 : ℝ) * thr ≤ (4 * (r : ℝ) ^ 2 + 2) * (m : ℝ) ^ 2 * N ^ (m - 1) := by
    calc (#bad1 : ℝ) * thr = ∑ _D ∈ bad1, thr := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ D ∈ bad1,
            (#((L ×ˢ R).filter fun ij ↦ #(oddPairProg D ij.1 ij.2 r 0) ≠ 4 * r) : ℝ) :=
          Finset.sum_le_sum fun D hD ↦ ((Finset.mem_filter.mp hD).2).le
      _ ≤ ∑ D : Fin m → G,
            (#((L ×ˢ R).filter fun ij ↦ #(oddPairProg D ij.1 ij.2 r 0) ≠ 4 * r) : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ bad1) fun _ _ _ ↦
            Nat.cast_nonneg _
      _ ≤ (4 * (r : ℝ) ^ 2 + 2) * (m : ℝ) ^ 2 * N ^ (m - 1) := hsum_bad1
  have hm1 : N ^ m = N ^ (m - 1) * N := by
    have hm_eq : m = (m - 1) + 1 := (Nat.sub_add_cancel hm_pos).symm
    conv_lhs => rw [hm_eq, pow_succ]
  have hthr_eq :
      (c1 / 4) * N ^ m * thr = (4 * (r : ℝ) ^ 2 + 2) * (m : ℝ) ^ 2 * N ^ (m - 1) := by
    dsimp only [thr]; rw [hm1]; field_simp [hc1.ne', hN_pos.ne']
  rw [← hthr_eq] at hmarkov1
  exact le_of_mul_le_mul_right hmarkov1 hthr_pos

private lemma card_bad_mult_diffSeq_lt {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {r m : ℕ} (hm_le : m ≤ Fintype.card G)
    (hcop : Nat.Coprime (Fintype.card G) (2 * r).factorial)
    {c1 : ℝ} (hc1 : 0 < c1)
    (hN : (16 * (r : ℝ) * Real.exp 2) / c1 < (Fintype.card G : ℝ) ^ 5) :
    (#(Finset.univ.filter fun D : Fin m → G ↦
        ¬ (∀ x : G, x ≠ 0 →
          ∑ i : Fin m, ∑ ℓ ∈ Finset.Icc (-(2 * (r : ℤ))) (2 * (r : ℤ)),
            (if ℓ • D i = x then (1 : ℝ) else 0) ≤
              24 * (r : ℝ) * Real.log (Fintype.card G : ℝ))) : ℝ) <
      (c1 / 4) * (Fintype.card G : ℝ) ^ m := by
  let N : ℝ := (Fintype.card G : ℝ)
  have hN_pos : 0 < N := by dsimp only [N]; exact_mod_cast Fintype.card_pos (α := G)
  have hNm_pos : 0 < N ^ m := pow_pos hN_pos m
  let I : Finset ℤ := (Finset.Icc (-(2 * (r : ℤ))) (2 * (r : ℤ))).erase 0
  let badPair : G → ℤ → Finset (Fin m → G) := fun x ℓ ↦ Finset.univ.filter fun D ↦
    6 * Real.log N < ∑ i : Fin m, if ℓ • D i = x then (1 : ℝ) else 0
  let bad2 : Finset (Fin m → G) := Finset.univ.filter fun D ↦
    ¬ (∀ x : G, x ≠ 0 →
        ∑ i : Fin m, ∑ ℓ ∈ Finset.Icc (-(2 * (r : ℤ))) (2 * (r : ℤ)),
          (if ℓ • D i = x then (1 : ℝ) else 0) ≤ 24 * (r : ℝ) * Real.log N)
  change (#bad2 : ℝ) < (c1 / 4) * N ^ m
  have hbad2_sub : bad2 ⊆ (Finset.univ.erase (0 : G)).biUnion fun x ↦ I.biUnion (badPair x) := by
    intro D hD
    simp only [bad2, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_le] at hD
    rcases hD with ⟨x, hx0, hgt⟩
    by_contra hnot
    have hle_all : ∀ ℓ ∈ I,
        (∑ i : Fin m, if ℓ • D i = x then (1 : ℝ) else 0) ≤ 6 * Real.log N := by
      intro ℓ hℓ
      by_contra hbad
      push Not at hbad
      exact hnot (Finset.mem_biUnion.mpr ⟨x, Finset.mem_erase.mpr ⟨hx0, Finset.mem_univ x⟩,
        Finset.mem_biUnion.mpr ⟨ℓ, hℓ, Finset.mem_filter.mpr ⟨Finset.mem_univ D, hbad⟩⟩⟩)
    have hsum_eq :
        (∑ i : Fin m, ∑ ℓ ∈ Finset.Icc (-(2 * (r : ℤ))) (2 * (r : ℤ)),
            if ℓ • D i = x then (1 : ℝ) else 0) =
          ∑ ℓ ∈ I, ∑ i : Fin m, if ℓ • D i = x then (1 : ℝ) else 0 := by
      rw [Finset.sum_comm]
      have h0 : (0 : ℤ) ∈ Finset.Icc (-(2 * (r : ℤ))) (2 * (r : ℤ)) := by
        simp only [Finset.mem_Icc]; omega
      rw [← Finset.add_sum_erase _ _ h0]
      have hz : (∑ i : Fin m, if (0 : ℤ) • D i = x then (1 : ℝ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [zero_smul, ite_eq_right hx0.symm]
      rw [hz, zero_add]
    have hle_sum :
        (∑ ℓ ∈ I, ∑ i : Fin m, if ℓ • D i = x then (1 : ℝ) else 0) ≤
          24 * (r : ℝ) * Real.log N := by
      calc (∑ ℓ ∈ I, ∑ i : Fin m, if ℓ • D i = x then (1 : ℝ) else 0)
          ≤ ∑ _ℓ ∈ I, (6 * Real.log N) := Finset.sum_le_sum fun ℓ hℓ ↦ hle_all ℓ hℓ
        _ = (#I : ℝ) * (6 * Real.log N) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = 24 * (r : ℝ) * Real.log N := by
            rw [card_Icc_int_erase_zero r]; push_cast; ring
    linarith
  have hcard_pair : ∀ x ∈ Finset.univ.erase (0 : G), ∀ ℓ ∈ I,
      (#(badPair x ℓ) : ℝ) ≤ N ^ m * Real.exp 2 / N ^ 6 := by
    intro x _ ℓ hℓ
    have hℓ0 : ℓ ≠ 0 := (Finset.mem_erase.mp hℓ).1
    have hℓmem := Finset.mem_Icc.mp (Finset.mem_erase.mp hℓ).2
    have hℓt : ℓ.natAbs ≤ 2 * r := by omega
    exact card_bad_mult_pair_le hm_le hcop x hℓ0 hℓt
  have hcard_union : (#bad2 : ℝ) ≤ 4 * (r : ℝ) * N * (N ^ m * Real.exp 2 / N ^ 6) := by
    have hnat : #bad2 ≤
        ∑ x ∈ Finset.univ.erase (0 : G), ∑ ℓ ∈ I, #(badPair x ℓ) :=
      (Finset.card_le_card hbad2_sub).trans
        (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ ↦ Finset.card_biUnion_le))
    have hcast : (#bad2 : ℝ) ≤
        ∑ x ∈ Finset.univ.erase (0 : G), ∑ ℓ ∈ I, (#(badPair x ℓ) : ℝ) := by
      exact_mod_cast hnat
    have hx_le : (#(Finset.univ.erase (0 : G)) : ℝ) ≤ N := by
      dsimp only [N]
      exact_mod_cast (Finset.card_le_univ _).trans_eq Finset.card_univ
    calc (#bad2 : ℝ)
        ≤ ∑ x ∈ Finset.univ.erase (0 : G), ∑ ℓ ∈ I, (#(badPair x ℓ) : ℝ) := hcast
      _ ≤ ∑ _x ∈ Finset.univ.erase (0 : G), ∑ _ℓ ∈ I, (N ^ m * Real.exp 2 / N ^ 6) :=
          Finset.sum_le_sum fun x hx ↦ Finset.sum_le_sum fun ℓ hℓ ↦ hcard_pair x hx ℓ hℓ
      _ = (#(Finset.univ.erase (0 : G)) : ℝ) * ((#I : ℝ) * (N ^ m * Real.exp 2 / N ^ 6)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ N * ((4 * (r : ℝ)) * (N ^ m * Real.exp 2 / N ^ 6)) := by
          rw [card_Icc_int_erase_zero r]; push_cast; gcongr
      _ = 4 * (r : ℝ) * N * (N ^ m * Real.exp 2 / N ^ 6) := by ring
  have hcoeff : 4 * (r : ℝ) * Real.exp 2 / N ^ 5 < c1 / 4 := by
    have h1 : 16 * (r : ℝ) * Real.exp 2 < c1 * N ^ 5 := by
      rw [mul_comm c1]
      exact (div_lt_iff₀ hc1).mp hN
    rw [div_lt_div_iff₀ (pow_pos hN_pos 5) (by norm_num)]
    linarith
  have hrew : 4 * (r : ℝ) * N * (N ^ m * Real.exp 2 / N ^ 6) =
      (4 * (r : ℝ) * Real.exp 2 / N ^ 5) * N ^ m := by
    field_simp [hN_pos.ne']
  have hlt : (4 * (r : ℝ) * Real.exp 2 / N ^ 5) * N ^ m < (c1 / 4) * N ^ m :=
    mul_lt_mul_of_pos_right hcoeff hNm_pos
  linarith

/-- **Existence of a good difference sequence for odd `k = 2 * r + 1`**: selects `D : Fin m → G`
preserving at least half of the bilinear sign correlation while bounding both the number of
colliding pairs `(i, j) ∈ L × R` and the maximum nonzero-difference multiplicity. -/
theorem exists_good_diffSeq_odd {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {r m : ℕ} (hm_pos : 1 ≤ m) (hm_le : m ≤ Fintype.card G)
    {L R : Finset (Fin m)} (hdisj : Disjoint L R)
    (hcop : Nat.Coprime (Fintype.card G) (2 * r).factorial)
    {c1 : ℝ} (hc1 : 0 < c1)
    (hN : (16 * (r : ℝ) * Real.exp 2) / c1 < (Fintype.card G : ℝ) ^ 5)
    (havg : c1 * (m : ℝ) ^ 2 * (Fintype.card G : ℝ) ≤
      ((Fintype.card G : ℝ) ^ m * (2 : ℝ) ^ #L * (2 : ℝ) ^ #R)⁻¹ *
        ∑ D : Fin m → G, ∑ σ : L → Bool, ∑ τ : R → Bool,
          (Finset.univ : Finset (G → Bool)).sup' ⟨fun _ ↦ true, Finset.mem_univ _⟩
            (fun Z ↦ ∑ i : L, ∑ j : R, ∑ x : G,
              (if σ i then (1 : ℝ) else -1) * (if τ j then (1 : ℝ) else -1) *
                ∏ ℓ ∈ Finset.Icc 1 (2 * r),
                  signZ Z (x + ℓ • D i.1) * signZ Z (x + ℓ • D j.1))) :
    ∃ D : Fin m → G,
      (c1 / 2) * (m : ℝ) ^ 2 * (Fintype.card G : ℝ) ≤
        ((2 : ℝ) ^ #L * (2 : ℝ) ^ #R)⁻¹ *
          ∑ σ : L → Bool, ∑ τ : R → Bool,
            (Finset.univ : Finset (G → Bool)).sup' ⟨fun _ ↦ true, Finset.mem_univ _⟩
              (fun Z ↦ ∑ i : L, ∑ j : R, ∑ x : G,
                (if σ i then (1 : ℝ) else -1) * (if τ j then (1 : ℝ) else -1) *
                  ∏ ℓ ∈ Finset.Icc 1 (2 * r),
                    signZ Z (x + ℓ • D i.1) * signZ Z (x + ℓ • D j.1)) ∧
      (#((L ×ˢ R).filter fun ij ↦ #(oddPairProg D ij.1 ij.2 r 0) ≠ 4 * r) : ℝ) ≤
        (4 / c1) * (4 * (r : ℝ) ^ 2 + 2) * (m : ℝ) ^ 2 / (Fintype.card G : ℝ) ∧
      ∀ x : G, x ≠ 0 →
        ∑ i : Fin m, ∑ ℓ ∈ Finset.Icc (-(2 * (r : ℤ))) (2 * (r : ℤ)),
          (if ℓ • D i = x then (1 : ℝ) else 0) ≤ 24 * (r : ℝ) * Real.log (Fintype.card G : ℝ) := by
  let N : ℝ := (Fintype.card G : ℝ)
  let X : (Fin m → G) → ℝ := fun D ↦
    ((2 : ℝ) ^ #L * (2 : ℝ) ^ #R)⁻¹ *
      ∑ σ : L → Bool, ∑ τ : R → Bool,
        (Finset.univ : Finset (G → Bool)).sup' ⟨fun _ ↦ true, Finset.mem_univ _⟩
          (fun Z ↦ ∑ i : L, ∑ j : R, ∑ x : G,
            (if σ i then (1 : ℝ) else -1) * (if τ j then (1 : ℝ) else -1) *
              ∏ ℓ ∈ Finset.Icc 1 (2 * r),
                signZ Z (x + ℓ • D i.1) * signZ Z (x + ℓ • D j.1))
  have hX_le : ∀ D : Fin m → G, X D ≤ (m : ℝ) ^ 2 * N := fun D ↦ by
    have hpt : ∀ (σ : L → Bool) (τ : R → Bool) (Z : G → Bool),
        (∑ i : L, ∑ j : R, ∑ x : G,
          (if σ i then (1 : ℝ) else -1) * (if τ j then (1 : ℝ) else -1) *
            ∏ ℓ ∈ Finset.Icc 1 (2 * r),
              signZ Z (x + ℓ • D i.1) * signZ Z (x + ℓ • D j.1)) ≤ (m : ℝ) ^ 2 * N := by
      intro σ τ Z
      have hterm_le : ∀ (i : L) (j : R) (x : G),
          (if σ i then (1 : ℝ) else -1) * (if τ j then (1 : ℝ) else -1) *
            ∏ ℓ ∈ Finset.Icc 1 (2 * r),
              signZ Z (x + ℓ • D i.1) * signZ Z (x + ℓ • D j.1) ≤ (1 : ℝ) := by
        intro i j x
        refine (le_abs_self _).trans_eq ?_
        rw [abs_mul, abs_mul, Finset.abs_prod]
        have hs : |if σ i then (1 : ℝ) else -1| = 1 := by cases σ i <;> simp
        have ht : |if τ j then (1 : ℝ) else -1| = 1 := by cases τ j <;> simp
        have hp : (∏ ℓ ∈ Finset.Icc 1 (2 * r),
            |signZ Z (x + ℓ • D i.1) * signZ Z (x + ℓ • D j.1)|) = 1 :=
          Finset.prod_eq_one fun ℓ _ ↦ by rw [abs_mul, signZ_abs, signZ_abs, mul_one]
        rw [hs, ht, hp, mul_one, mul_one]
      have hL_le : (#L : ℝ) ≤ (m : ℝ) := by
        exact_mod_cast (Finset.card_le_univ L).trans_eq (Fintype.card_fin m)
      have hR_le : (#R : ℝ) ≤ (m : ℝ) := by
        exact_mod_cast (Finset.card_le_univ R).trans_eq (Fintype.card_fin m)
      calc (∑ i : L, ∑ j : R, ∑ x : G,
            (if σ i then (1 : ℝ) else -1) * (if τ j then (1 : ℝ) else -1) *
              ∏ ℓ ∈ Finset.Icc 1 (2 * r),
                signZ Z (x + ℓ • D i.1) * signZ Z (x + ℓ • D j.1))
          ≤ ∑ _i : L, ∑ _j : R, ∑ _x : G, (1 : ℝ) :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
              Finset.sum_le_sum fun x _ ↦ hterm_le i j x
        _ = (#L : ℝ) * (#R : ℝ) * N := by simp [N]; ring
        _ ≤ (m : ℝ) * (m : ℝ) * N := by gcongr
        _ = (m : ℝ) ^ 2 * N := by ring
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ #L * (2 : ℝ) ^ #R := by positivity
    calc X D ≤ ((2 : ℝ) ^ #L * (2 : ℝ) ^ #R)⁻¹ *
          ∑ _σ : L → Bool, ∑ _τ : R → Bool, ((m : ℝ) ^ 2 * N) := by
          dsimp only [X]
          gcongr with σ _ τ
          exact Finset.sup'_le _ _ fun Z _ ↦ hpt σ τ Z
      _ = (m : ℝ) ^ 2 * N := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_coe,
            Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
          field_simp [h2pos.ne']
  have havg_X : c1 * (m : ℝ) ^ 2 * N ≤ (N ^ m)⁻¹ * ∑ D : Fin m → G, X D := by
    have hrew : (N ^ m * (2 : ℝ) ^ #L * (2 : ℝ) ^ #R)⁻¹ =
        (N ^ m)⁻¹ * ((2 : ℝ) ^ #L * (2 : ℝ) ^ #R)⁻¹ := by rw [mul_assoc, mul_inv]
    dsimp only [X]
    change c1 * (m : ℝ) ^ 2 * N ≤
      (N ^ m)⁻¹ * ∑ D : Fin m → G, ((2 : ℝ) ^ #L * (2 : ℝ) ^ #R)⁻¹ * _
    rw [← Finset.mul_sum, ← mul_assoc, ← hrew]
    simpa [N, mul_assoc] using havg
  have hB_gt := card_good_avg_diffSeq_gt hm_pos hc1 hX_le havg_X
  have hbad1_le := card_bad_distinct_diffSeq_le hm_pos hdisj hcop hc1 (r := r) (m := m)
  have hbad2_lt := card_bad_mult_diffSeq_lt hm_le hcop hc1 hN
  let B := Finset.univ.filter fun D : Fin m → G ↦ (c1 / 2) * (m : ℝ) ^ 2 * N ≤ X D
  let bad1 := Finset.univ.filter fun D : Fin m → G ↦
    (4 / c1) * (4 * (r : ℝ) ^ 2 + 2) * (m : ℝ) ^ 2 / N <
      (#((L ×ˢ R).filter fun ij ↦ #(oddPairProg D ij.1 ij.2 r 0) ≠ 4 * r) : ℝ)
  let bad2 := Finset.univ.filter fun D : Fin m → G ↦
    ¬ (∀ x : G, x ≠ 0 →
        ∑ i : Fin m, ∑ ℓ ∈ Finset.Icc (-(2 * (r : ℤ))) (2 * (r : ℤ)),
          (if ℓ • D i = x then (1 : ℝ) else 0) ≤ 24 * (r : ℝ) * Real.log N)
  have hdiff_pos : #(bad1 ∪ bad2) < #B := by
    have hcard_r : (#(bad1 ∪ bad2) : ℝ) < (#B : ℝ) := by
      have hle : (#(bad1 ∪ bad2) : ℝ) ≤ (#bad1 : ℝ) + (#bad2 : ℝ) := by
        exact_mod_cast Finset.card_union_le bad1 bad2
      change (#(bad1 ∪ bad2) : ℝ) < (#B : ℝ)
      linarith [hle, hbad1_le, hbad2_lt, hB_gt]
    exact_mod_cast hcard_r
  have hnonempty : (B \ (bad1 ∪ bad2)).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
    exact absurd (Finset.card_le_card hemp) (not_le_of_gt hdiff_pos)
  rcases hnonempty with ⟨D, hD⟩
  rcases Finset.mem_sdiff.mp hD with ⟨hDB, hDnot⟩
  rw [Finset.mem_union, not_or] at hDnot
  refine ⟨D, (Finset.mem_filter.mp hDB).2, ?_, ?_⟩
  · by_contra hgt
    push Not at hgt
    exact hDnot.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ D, hgt⟩)
  · by_contra hno
    exact hDnot.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ D, hno⟩)

/-! ### 3. Symmetric Pair Matrices and Operator-Norm Lower Bound -/

private lemma bilinear_term_le_one {G : Type*} [AddCommGroup G] {m r : ℕ}
    (D : Fin m → G) {L R : Finset (Fin m)} (σ : L → Bool) (τ : R → Bool)
    (Z : G → Bool) (i : L) (j : R) (x : G) :
    (if σ i then (1 : ℝ) else -1) * (if τ j then (1 : ℝ) else -1) *
      ∏ ℓ ∈ Finset.Icc 1 (2 * r), signZ Z (x + ℓ • D i.1) * signZ Z (x + ℓ • D j.1) ≤ 1 := by
  refine (le_abs_self _).trans_eq ?_
  rw [abs_mul, abs_mul, Finset.abs_prod]
  have hs : |if σ i then (1 : ℝ) else -1| = 1 := by cases σ i <;> simp
  have ht : |if τ j then (1 : ℝ) else -1| = 1 := by cases τ j <;> simp
  have hp : (∏ ℓ ∈ Finset.Icc 1 (2 * r),
      |signZ Z (x + ℓ • D i.1) * signZ Z (x + ℓ • D j.1)|) = 1 :=
    Finset.prod_eq_one fun ℓ _ ↦ by rw [abs_mul, signZ_abs, signZ_abs, mul_one]
  rw [hs, ht, hp, mul_one, mul_one]

/-- The `choose |G| s × choose |G| s` symmetric matrix `M_{ij}` associated to the pair `(i, j)`
for `k = 2 * r + 1`. Rows and columns are indexed by `s`-element subsets of `G`, and `(S, T)`
counts translations `x : G` splitting `S` evenly between `oddProg D i r x` and `oddProg D j r x`
with `symmDiff S T = oddPairProg D i j r x`, provided `#(oddPairProg D i j r 0) = 4 * r`. -/
noncomputable def pairMatrix {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {m : ℕ} (D : Fin m → G) (r s : ℕ) (i j : Fin m) :
    Matrix ↥((Finset.univ : Finset G).powersetCard s)
      ↥((Finset.univ : Finset G).powersetCard s) ℝ :=
  Matrix.of fun S T ↦
    if #(oddPairProg D i j r 0) = 4 * r then
      ∑ x : G,
        if #(S.1 ∩ oddProg D i r x) = r ∧ #(S.1 ∩ oddProg D j r x) = r ∧
            symmDiff S.1 T.1 = oddPairProg D i j r x then
          (1 : ℝ)
        else 0
    else 0

/-- Definitional unfolding of `pairMatrix`. -/
theorem pairMatrix_def {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {m : ℕ} (D : Fin m → G) (r s : ℕ) (i j : Fin m)
    (S T : ↥((Finset.univ : Finset G).powersetCard s)) :
    pairMatrix D r s i j S T =
      if #(oddPairProg D i j r 0) = 4 * r then
        ∑ x : G,
          if #(S.1 ∩ oddProg D i r x) = r ∧ #(S.1 ∩ oddProg D j r x) = r ∧
              symmDiff S.1 T.1 = oddPairProg D i j r x then
            (1 : ℝ)
          else 0
      else 0 :=
  rfl

/-- Entrywise nonnegativity of `pairMatrix`. -/
theorem pairMatrix_nonneg {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {m : ℕ} (D : Fin m → G) (r s : ℕ) (i j : Fin m)
    (S T : ↥((Finset.univ : Finset G).powersetCard s)) :
    0 ≤ pairMatrix D r s i j S T := by
  rw [pairMatrix_def]
  split_ifs
  · exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num
  · exact le_rfl

private lemma card_inter_symmDiff_eq {G : Type*} [DecidableEq G]
    {S T P : Finset G} (hP : P ⊆ symmDiff S T) : #(T ∩ P) = #P - #(S ∩ P) := by
  have heq : T ∩ P = P \ (S ∩ P) := by
    ext y
    simp only [Finset.mem_inter, Finset.mem_sdiff]
    constructor
    · rintro ⟨hyT, hyP⟩
      refine ⟨hyP, fun ⟨hyS, _⟩ ↦ ?_⟩
      rcases Finset.mem_symmDiff.mp (hP hyP) with ⟨_, hnt⟩ | ⟨_, hns⟩
      · exact hnt hyT
      · exact hns hyS
    · rintro ⟨hyP, hns⟩
      rcases Finset.mem_symmDiff.mp (hP hyP) with ⟨hyS, _⟩ | ⟨hyT, _⟩
      · exact absurd ⟨hyS, hyP⟩ hns
      · exact ⟨hyT, hyP⟩
  rw [heq, Finset.card_sdiff_of_subset Finset.inter_subset_right]

/-- Every `pairMatrix D r s i j` is symmetric. -/
theorem pairMatrix_isSymm {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {m : ℕ} (D : Fin m → G) (r s : ℕ) (i j : Fin m) :
    (pairMatrix D r s i j).IsSymm := by
  ext S T
  simp only [Matrix.transpose_apply, pairMatrix_def]
  by_cases hpair : #(oddPairProg D i j r 0) = 4 * r
  · rw [ite_eq_left hpair, ite_eq_left hpair]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    obtain ⟨hci, hcj, _, _, _⟩ := oddProg_props_of_card hpair x
    have hswap : ∀ {A B : Finset G},
        (#(A ∩ oddProg D i r x) = r ∧ #(A ∩ oddProg D j r x) = r ∧
            symmDiff A B = oddPairProg D i j r x) →
          (#(B ∩ oddProg D i r x) = r ∧ #(B ∩ oddProg D j r x) = r ∧
            symmDiff B A = oddPairProg D i j r x) := fun {A B} ⟨hAi, hAj, hsym⟩ ↦ by
      have h1 := card_inter_symmDiff_eq (hsym ▸ (oddPairProg_def D i j r x ▸
        Finset.subset_union_left))
      have h2 := card_inter_symmDiff_eq (hsym ▸ (oddPairProg_def D i j r x ▸
        Finset.subset_union_right))
      rw [hci, hAi] at h1
      rw [hcj, hAj] at h2
      rw [symmDiff_comm] at hsym
      exact ⟨by omega, by omega, hsym⟩
    have hiff :
        (#(T.1 ∩ oddProg D i r x) = r ∧ #(T.1 ∩ oddProg D j r x) = r ∧
            symmDiff T.1 S.1 = oddPairProg D i j r x) ↔
          (#(S.1 ∩ oddProg D i r x) = r ∧ #(S.1 ∩ oddProg D j r x) = r ∧
            symmDiff S.1 T.1 = oddPairProg D i j r x) := ⟨hswap, hswap⟩
    simp only [hiff]
  · rw [ite_eq_right hpair, ite_eq_right hpair]

private lemma mem_powersetCard_symmDiff_oddPairProg
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {m r s : ℕ} {D : Fin m → G} {i j : Fin m}
    (hpair : #(oddPairProg D i j r 0) = 4 * r)
    {S : Finset G} (hS : S ∈ (Finset.univ : Finset G).powersetCard s) {x : G}
    (hSi : #(S ∩ oddProg D i r x) = r) (hSj : #(S ∩ oddProg D j r x) = r) :
    symmDiff S (oddPairProg D i j r x) ∈ (Finset.univ : Finset G).powersetCard s := by
  refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
  obtain ⟨_, _, hdisj, _, _⟩ := oddProg_props_of_card hpair x
  have hPcard : #(oddPairProg D i j r x) = 4 * r :=
    (card_oddPairProg_eq_zero D i j r x).trans hpair
  have hinter_card : #(S ∩ oddPairProg D i j r x) = 2 * r := by
    rw [oddPairProg_def, Finset.inter_union_distrib_left,
      Finset.card_union_of_disjoint
        (hdisj.mono Finset.inter_subset_right Finset.inter_subset_right),
      hSi, hSj]; omega
  have h1 := Finset.card_sdiff_add_card_inter S (oddPairProg D i j r x)
  have h2 := Finset.card_sdiff_add_card_inter (oddPairProg D i j r x) S
  have hcomm : #(oddPairProg D i j r x ∩ S) = #(S ∩ oddPairProg D i j r x) := by
    rw [Finset.inter_comm]
  rw [Finset.symmDiff_def, Finset.card_union_of_disjoint disjoint_sdiff_sdiff]
  have hScard : #S = s := (Finset.mem_powersetCard.mp hS).2
  omega

private lemma sum_pairMatrix_inner_T
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {m r s : ℕ} (D : Fin m → G) (i j : Fin m)
    (hpair : #(oddPairProg D i j r 0) = 4 * r)
    (S : ↥((Finset.univ : Finset G).powersetCard s)) (x : G) :
    (∑ T : ↥((Finset.univ : Finset G).powersetCard s),
        if #(S.1 ∩ oddProg D i r x) = r ∧ #(S.1 ∩ oddProg D j r x) = r ∧
            symmDiff S.1 T.1 = oddPairProg D i j r x then (1 : ℝ) else 0) =
      if #(S.1 ∩ oddProg D i r x) = r ∧ #(S.1 ∩ oddProg D j r x) = r then (1 : ℝ) else 0 := by
  by_cases hcond : #(S.1 ∩ oddProg D i r x) = r ∧ #(S.1 ∩ oddProg D j r x) = r
  · rw [ite_eq_left hcond]
    let T0 : ↥((Finset.univ : Finset G).powersetCard s) :=
      ⟨symmDiff S.1 (oddPairProg D i j r x),
        mem_powersetCard_symmDiff_oddPairProg hpair S.2 hcond.1 hcond.2⟩
    have huniq : ∀ T : ↥((Finset.univ : Finset G).powersetCard s),
        (#(S.1 ∩ oddProg D i r x) = r ∧ #(S.1 ∩ oddProg D j r x) = r ∧
          symmDiff S.1 T.1 = oddPairProg D i j r x) ↔ T = T0 := fun T ↦ by
      simp only [hcond, true_and]
      exact ⟨fun hsym ↦ Subtype.ext (by
          dsimp only [T0]; rw [← hsym, symmDiff_symmDiff_cancel_left]),
        fun hT ↦ hT ▸ symmDiff_symmDiff_cancel_left S.1 (oddPairProg D i j r x)⟩
    simp [huniq]
  · rw [ite_eq_right hcond]
    exact Finset.sum_eq_zero fun T _ ↦ ite_eq_right fun ⟨h1, h2, _⟩ ↦ hcond ⟨h1, h2⟩

private lemma card_filter_powersetCard_oddProg
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {m r s : ℕ} (D : Fin m → G) (i j : Fin m)
    (hpair : #(oddPairProg D i j r 0) = 4 * r) (hrs : 2 * r ≤ s) (x : G) :
    (#(((Finset.univ : Finset G).powersetCard s).filter fun S ↦
        #(S ∩ oddProg D i r x) = r ∧ #(S ∩ oddProg D j r x) = r) : ℝ) =
      (Nat.choose (2 * r) r : ℝ) ^ 2 *
        (Nat.choose (Fintype.card G - 4 * r) (s - 2 * r) : ℝ) := by
  let Pi := oddProg D i r x
  let Pj := oddProg D j r x
  let Pij := oddPairProg D i j r x
  let Rest := Finset.univ \ Pij
  obtain ⟨hci, hcj, hdisj, _, _⟩ := oddProg_props_of_card hpair x
  have hPij_card : #Pij = 4 * r := (card_oddPairProg_eq_zero D i j r x).trans hpair
  have hRest_card : #Rest = Fintype.card G - 4 * r := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ Pij), Finset.card_univ, hPij_card]
  let lhs := ((Finset.univ : Finset G).powersetCard s).filter fun S ↦
    #(S ∩ Pi) = r ∧ #(S ∩ Pj) = r
  let rhs := (Pi.powersetCard r) ×ˢ (Pj.powersetCard r) ×ˢ (Rest.powersetCard (s - 2 * r))
  have hbij : #lhs = #rhs := by
    refine Finset.card_bij (fun S _ ↦ (S ∩ Pi, S ∩ Pj, S \ Pij)) ?_ ?_ ?_
    · intro S hS
      rcases Finset.mem_filter.mp hS with ⟨hSs, hSi, hSj⟩
      have hinter_card : #(S ∩ Pij) = 2 * r := by
        rw [show Pij = Pi ∪ Pj from oddPairProg_def D i j r x, Finset.inter_union_distrib_left,
          Finset.card_union_of_disjoint (hdisj.mono Finset.inter_subset_right
            Finset.inter_subset_right), hSi, hSj]; omega
      have hCcard : #(S \ Pij) = s - 2 * r := by
        have hsd := Finset.card_sdiff_add_card_inter S Pij
        have hSc : #S = s := (Finset.mem_powersetCard.mp hSs).2
        omega
      exact Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hSi⟩,
        Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hSj⟩,
          Finset.mem_powersetCard.mpr
            ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ S) le_rfl, hCcard⟩⟩⟩
    · intro S₁ _ S₂ _ heq
      rcases Prod.mk.inj heq with ⟨h1, heq2⟩
      rcases Prod.mk.inj heq2 with ⟨h2, h3⟩
      have hrec : ∀ S : Finset G, S = (S ∩ Pi) ∪ (S ∩ Pj) ∪ (S \ Pij) := fun S ↦ by
        rw [Finset.union_assoc]; ext y
        simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, Pij, oddPairProg_def]
        tauto
      rw [hrec S₁, hrec S₂, h1, h2, h3]
    · intro ⟨A, B, C⟩ hABC
      rcases Finset.mem_product.mp hABC with ⟨hA, hBC⟩
      rcases Finset.mem_product.mp hBC with ⟨hB, hC⟩
      rcases Finset.mem_powersetCard.mp hA with ⟨hAPi, hAc⟩
      rcases Finset.mem_powersetCard.mp hB with ⟨hBPj, hBc⟩
      rcases Finset.mem_powersetCard.mp hC with ⟨hCRest, hCc⟩
      have hdisj_all : Disjoint A B ∧ Disjoint A C ∧ Disjoint B C :=
        ⟨hdisj.mono hAPi hBPj,
          Finset.disjoint_left.mpr fun y hyA hyC ↦ (Finset.mem_sdiff.mp (hCRest hyC)).2
            (by dsimp only [Pij, Pi] at *; rw [oddPairProg_def]
                exact Finset.mem_union_left _ (hAPi hyA)),
          Finset.disjoint_left.mpr fun y hyB hyC ↦ (Finset.mem_sdiff.mp (hCRest hyC)).2
            (by dsimp only [Pij, Pj] at *; rw [oddPairProg_def]
                exact Finset.mem_union_right _ (hBPj hyB))⟩
      have hScard : #(A ∪ B ∪ C) = s := by
        rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
            ⟨hdisj_all.2.1, hdisj_all.2.2⟩),
          Finset.card_union_of_disjoint hdisj_all.1, hAc, hBc, hCc, ← two_mul,
          Nat.add_sub_of_le hrs]
      have hSA : (A ∪ B ∪ C) ∩ Pi = A := by
        ext y; simp only [Finset.mem_inter, Finset.mem_union]
        exact ⟨by rintro ⟨(hyA | hyB) | hyC, hyPi⟩
                  · exact hyA
                  · dsimp only [Pi, Pj] at hBPj hyPi
                    exact absurd (hBPj hyB) (Finset.disjoint_left.mp hdisj hyPi)
                  · exact absurd (Finset.mem_union_left _ hyPi) (by simpa [Pij, oddPairProg_def]
                      using (Finset.mem_sdiff.mp (hCRest hyC)).2),
          fun hyA ↦ ⟨Or.inl (Or.inl hyA), hAPi hyA⟩⟩
      have hSB : (A ∪ B ∪ C) ∩ Pj = B := by
        ext y; simp only [Finset.mem_inter, Finset.mem_union]
        exact ⟨by rintro ⟨(hyA | hyB) | hyC, hyPj⟩
                  · dsimp only [Pi, Pj] at hAPi hyPj
                    exact absurd (hAPi hyA) (Finset.disjoint_right.mp hdisj hyPj)
                  · exact hyB
                  · exact absurd (Finset.mem_union_right _ hyPj) (by simpa [Pij, oddPairProg_def]
                      using (Finset.mem_sdiff.mp (hCRest hyC)).2),
          fun hyB ↦ ⟨Or.inl (Or.inr hyB), hBPj hyB⟩⟩
      have hSC : (A ∪ B ∪ C) \ Pij = C := by
        ext y; simp only [Finset.mem_sdiff, Finset.mem_union]
        exact ⟨by rintro ⟨(hyA | hyB) | hyC, hyP⟩
                  · exact absurd (Finset.mem_union_left _ (hAPi hyA))
                      (by simpa [Pij, oddPairProg_def] using hyP)
                  · exact absurd (Finset.mem_union_right _ (hBPj hyB))
                      (by simpa [Pij, oddPairProg_def] using hyP)
                  · exact hyC,
          fun hyC ↦ ⟨Or.inr hyC, (Finset.mem_sdiff.mp (hCRest hyC)).2⟩⟩
      refine ⟨A ∪ B ∪ C, Finset.mem_filter.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hScard⟩,
          by rw [hSA, hAc], by rw [hSB, hBc]⟩, Prod.ext hSA (Prod.ext hSB hSC)⟩
  have hcast : (#lhs : ℝ) = (#rhs : ℝ) := by exact_mod_cast hbij
  rw [hcast]
  dsimp only [rhs]
  rw [Finset.card_product, Finset.card_product, Finset.card_powersetCard,
    Finset.card_powersetCard, Finset.card_powersetCard, hci, hcj, hRest_card]
  push_cast; ring

/-- **Bilinear evaluation of `pairMatrix` against lifted signs**: when
`#(oddPairProg D i j r 0) = 4 * r` and `2 * r ≤ s`, the quadratic form of `pairMatrix D r s i j`
on `oddLiftSign Z` equals `(choose (2r) r)^2 * choose (|G| - 4r) (s - 2r)` times the paired
progression sign sum. -/
theorem sum_pairMatrix_mul_oddLiftSign {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {m r s : ℕ} (D : Fin m → G) (i j : Fin m)
    (hpair : #(oddPairProg D i j r 0) = 4 * r) (hrs : 2 * r ≤ s) (Z : G → Bool) :
    ∑ S : ↥((Finset.univ : Finset G).powersetCard s),
      ∑ T : ↥((Finset.univ : Finset G).powersetCard s),
        pairMatrix D r s i j S T * oddLiftSign Z S.1 * oddLiftSign Z T.1 =
      (Nat.choose (2 * r) r : ℝ) ^ 2 *
        (Nat.choose (Fintype.card G - 4 * r) (s - 2 * r) : ℝ) *
        ∑ x : G, ∏ y ∈ oddPairProg D i j r x, signZ Z y := by
  let U := ↥((Finset.univ : Finset G).powersetCard s)
  have hstep : ∀ S T : U,
      pairMatrix D r s i j S T * oddLiftSign Z S.1 * oddLiftSign Z T.1 =
        ∑ x : G, if #(S.1 ∩ oddProg D i r x) = r ∧ #(S.1 ∩ oddProg D j r x) = r ∧
            symmDiff S.1 T.1 = oddPairProg D i j r x then
          oddLiftSign Z S.1 * oddLiftSign Z T.1 else 0 := fun S T ↦ by
    rw [pairMatrix_def, ite_eq_left hpair, mul_assoc, Finset.sum_mul]
    exact Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> ring
  simp_rw [hstep]
  have hswap : (∑ x : G, ∑ S : U, ∑ T : U,
      if #(S.1 ∩ oddProg D i r x) = r ∧ #(S.1 ∩ oddProg D j r x) = r ∧
          symmDiff S.1 T.1 = oddPairProg D i j r x then
        oddLiftSign Z S.1 * oddLiftSign Z T.1 else 0) =
      ∑ x : G, (∏ y ∈ oddPairProg D i j r x, signZ Z y) *
        ∑ S : U, ∑ T : U, if #(S.1 ∩ oddProg D i r x) = r ∧ #(S.1 ∩ oddProg D j r x) = r ∧
            symmDiff S.1 T.1 = oddPairProg D i j r x then (1 : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp_rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun S _ ↦ Finset.sum_congr rfl fun T _ ↦ by
      split_ifs with hc
      · rw [mul_one, oddLiftSign_mul_oddLiftSign, hc.2.2]
      · rw [mul_zero]
  rw [Finset.sum_congr rfl fun S _ ↦ Finset.sum_comm, Finset.sum_comm, hswap]
  have hcount : ∀ x : G,
      (∑ S : U, ∑ T : U,
        if #(S.1 ∩ oddProg D i r x) = r ∧ #(S.1 ∩ oddProg D j r x) = r ∧
            symmDiff S.1 T.1 = oddPairProg D i j r x then (1 : ℝ) else 0) =
      (Nat.choose (2 * r) r : ℝ) ^ 2 *
        (Nat.choose (Fintype.card G - 4 * r) (s - 2 * r) : ℝ) := fun x ↦ by
    have hinner :
        (∑ S : U, ∑ T : U,
          if #(S.1 ∩ oddProg D i r x) = r ∧ #(S.1 ∩ oddProg D j r x) = r ∧
              symmDiff S.1 T.1 = oddPairProg D i j r x then (1 : ℝ) else 0) =
        ∑ S : U,
          if #(S.1 ∩ oddProg D i r x) = r ∧ #(S.1 ∩ oddProg D j r x) = r then (1 : ℝ) else 0 :=
      Finset.sum_congr rfl fun S _ ↦ sum_pairMatrix_inner_T D i j hpair S x
    have hsub :
        (∑ S : U,
            if #(S.1 ∩ oddProg D i r x) = r ∧ #(S.1 ∩ oddProg D j r x) = r then (1 : ℝ) else 0) =
          (#(((Finset.univ : Finset G).powersetCard s).filter fun S ↦
            #(S ∩ oddProg D i r x) = r ∧ #(S ∩ oddProg D j r x) = r) : ℝ) := by
      rw [Finset.sum_coe_sort ((Finset.univ : Finset G).powersetCard s)
        (fun S ↦ if #(S ∩ oddProg D i r x) = r ∧ #(S ∩ oddProg D j r x) = r then (1 : ℝ) else 0),
        Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun S _ ↦ by split_ifs <;> simp
    rw [hinner, hsub, card_filter_powersetCard_oddProg D i j hpair hrs x]
  rw [Finset.sum_congr rfl fun x _ ↦ by rw [hcount x], ← Finset.sum_mul, mul_comm]

/-- **Average `∞ → 1` operator-norm lower bound**: dropping pairs with
`#(oddPairProg D i j r 0) ≠ 4 * r` when `(16 * (4 * r^2 + 2)) / c1^2 ≤ |G|`, lifts the bilinear
sign correlation to `Matrix.inftyToOneNorm` and fixes an optimal `τ : R → Bool` by pigeonhole. -/
theorem avg_inftyToOneNorm_pairMatrix_ge {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {r m s : ℕ} (hrs : 2 * r ≤ s) (D : Fin m → G)
    {L R : Finset (Fin m)} {c1 : ℝ} (hc1 : 0 < c1)
    (hN : (16 * (4 * (r : ℝ) ^ 2 + 2)) / c1 ^ 2 ≤ (Fintype.card G : ℝ))
    (hexp : (c1 / 2) * (m : ℝ) ^ 2 * (Fintype.card G : ℝ) ≤
      ((2 : ℝ) ^ #L * (2 : ℝ) ^ #R)⁻¹ *
        ∑ σ : L → Bool, ∑ τ : R → Bool,
          (Finset.univ : Finset (G → Bool)).sup' ⟨fun _ ↦ true, Finset.mem_univ _⟩
            (fun Z ↦ ∑ i : L, ∑ j : R, ∑ x : G,
              (if σ i then (1 : ℝ) else -1) * (if τ j then (1 : ℝ) else -1) *
                ∏ ℓ ∈ Finset.Icc 1 (2 * r),
                  signZ Z (x + ℓ • D i.1) * signZ Z (x + ℓ • D j.1)))
    (hdist : (#((L ×ˢ R).filter fun ij ↦ #(oddPairProg D ij.1 ij.2 r 0) ≠ 4 * r) : ℝ) ≤
      (4 / c1) * (4 * (r : ℝ) ^ 2 + 2) * (m : ℝ) ^ 2 / (Fintype.card G : ℝ)) :
    ∃ τ : R → Bool,
      (c1 / 4) * (Nat.choose (2 * r) r : ℝ) ^ 2 *
          (Nat.choose (Fintype.card G - 4 * r) (s - 2 * r) : ℝ) *
          (m : ℝ) ^ 2 * (Fintype.card G : ℝ) ≤
        ((2 : ℝ) ^ #L)⁻¹ * ∑ σ : L → Bool,
          Matrix.inftyToOneNorm
            (∑ i : L, (if σ i then (1 : ℝ) else -1) •
              ∑ j : R, (if τ j then (1 : ℝ) else -1) • pairMatrix D r s i.1 j.1) := by
  let N : ℝ := (Fintype.card G : ℝ)
  have hN_pos : 0 < N := by dsimp only [N]; exact_mod_cast Fintype.card_pos (α := G)
  let bad := (L ×ˢ R).filter fun ij ↦ #(oddPairProg D ij.1 ij.2 r 0) ≠ 4 * r
  have herr_le : (#bad : ℝ) * N ≤ (c1 / 4) * (m : ℝ) ^ 2 * N := by
    have h1 : (#bad : ℝ) * N ≤ (4 / c1) * (4 * (r : ℝ) ^ 2 + 2) * (m : ℝ) ^ 2 := by
      have := mul_le_mul_of_nonneg_right hdist hN_pos.le
      rwa [div_mul_cancel₀ _ hN_pos.ne'] at this
    have hN' : 16 * (4 * (r : ℝ) ^ 2 + 2) ≤ c1 ^ 2 * N := by
      rw [mul_comm (c1 ^ 2)]; exact (div_le_iff₀ (sq_pos_of_pos hc1)).mp hN
    have hmul := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hN' (sq_nonneg (m : ℝ)))
      (show 0 ≤ 4 * c1 by positivity)
    have hl : 16 * (4 * (r : ℝ) ^ 2 + 2) * (m : ℝ) ^ 2 / (4 * c1) =
        (4 / c1) * (4 * (r : ℝ) ^ 2 + 2) * (m : ℝ) ^ 2 := by field_simp [hc1.ne']; ring
    have hr' : c1 ^ 2 * N * (m : ℝ) ^ 2 / (4 * c1) = (c1 / 4) * (m : ℝ) ^ 2 * N := by
      field_simp [hc1.ne']
    linarith
  let coeff : ℝ := (Nat.choose (2 * r) r : ℝ) ^ 2 *
    (Nat.choose (Fintype.card G - 4 * r) (s - 2 * r) : ℝ)
  have hcoeff_nn : 0 ≤ coeff := by positivity
  let F : (L → Bool) → (R → Bool) → ℝ := fun σ τ ↦
    Matrix.inftyToOneNorm (∑ i : L, (if σ i then (1 : ℝ) else -1) •
      ∑ j : R, (if τ j then (1 : ℝ) else -1) • pairMatrix D r s i.1 j.1)
  have hsup_le : ∀ (σ : L → Bool) (τ : R → Bool),
      coeff * ((Finset.univ : Finset (G → Bool)).sup' ⟨fun _ ↦ true, Finset.mem_univ _⟩
          (fun Z ↦ ∑ i : L, ∑ j : R, ∑ x : G,
            (if σ i then (1 : ℝ) else -1) * (if τ j then (1 : ℝ) else -1) *
              ∏ ℓ ∈ Finset.Icc 1 (2 * r),
                signZ Z (x + ℓ • D i.1) * signZ Z (x + ℓ • D j.1))) ≤
        F σ τ + coeff * ((#bad : ℝ) * N) := fun σ τ ↦ by
    obtain ⟨Z0, _, hZ0⟩ := Finset.exists_mem_eq_sup' (⟨fun _ ↦ true, Finset.mem_univ _⟩ :
        (Finset.univ : Finset (G → Bool)).Nonempty)
      (fun Z ↦ ∑ i : L, ∑ j : R, ∑ x : G,
        (if σ i then (1 : ℝ) else -1) * (if τ j then (1 : ℝ) else -1) *
          ∏ ℓ ∈ Finset.Icc 1 (2 * r), signZ Z (x + ℓ • D i.1) * signZ Z (x + ℓ • D j.1))
    rw [hZ0]
    let term : L → R → ℝ := fun i j ↦ ∑ x : G,
      (if σ i then (1 : ℝ) else -1) * (if τ j then (1 : ℝ) else -1) *
        ∏ ℓ ∈ Finset.Icc 1 (2 * r), signZ Z0 (x + ℓ • D i.1) * signZ Z0 (x + ℓ • D j.1)
    have hsplit : (∑ i : L, ∑ j : R, term i j) =
        (∑ i : L, ∑ j : R, if #(oddPairProg D i.1 j.1 r 0) = 4 * r then term i j else 0) +
        (∑ i : L, ∑ j : R, if #(oddPairProg D i.1 j.1 r 0) ≠ 4 * r then term i j else 0) := by
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases h : #(oddPairProg D i.1 j.1 r 0) = 4 * r <;> simp [h]
    have hgood_eq :
        coeff * (∑ i : L, ∑ j : R, if #(oddPairProg D i.1 j.1 r 0) = 4 * r then term i j else 0) =
        ∑ S : ↥((Finset.univ : Finset G).powersetCard s),
          ∑ T : ↥((Finset.univ : Finset G).powersetCard s),
            oddLiftSign Z0 S.1 *
              ((∑ i : L, (if σ i then (1 : ℝ) else -1) •
                ∑ j : R, (if τ j then (1 : ℝ) else -1) • pairMatrix D r s i.1 j.1) S T) *
              oddLiftSign Z0 T.1 := by
      rw [Finset.mul_sum]
      have hpair_eq : ∀ (i : L) (j : R),
          coeff * (if #(oddPairProg D i.1 j.1 r 0) = 4 * r then term i j else 0) =
          ((if σ i then (1 : ℝ) else -1) * (if τ j then (1 : ℝ) else -1)) *
            ∑ S : ↥((Finset.univ : Finset G).powersetCard s),
              ∑ T : ↥((Finset.univ : Finset G).powersetCard s),
                pairMatrix D r s i.1 j.1 S T * oddLiftSign Z0 S.1 * oddLiftSign Z0 T.1 := by
        intro i j
        by_cases h : #(oddPairProg D i.1 j.1 r 0) = 4 * r
        · rw [ite_eq_left h, sum_pairMatrix_mul_oddLiftSign D i.1 j.1 h hrs Z0]
          dsimp only [term, coeff]
          have hrew : (∑ x : G, (if σ i then (1 : ℝ) else -1) * (if τ j then (1 : ℝ) else -1) *
              ∏ ℓ ∈ Finset.Icc 1 (2 * r),
                signZ Z0 (x + ℓ • D i.1) * signZ Z0 (x + ℓ • D j.1)) =
              ((if σ i then (1 : ℝ) else -1) * (if τ j then (1 : ℝ) else -1)) *
                ∑ x : G, ∏ y ∈ oddPairProg D i.1 j.1 r x, signZ Z0 y := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun x _ ↦ by rw [prod_signZ_oddPairProg_eq h Z0 x]
          rw [hrew]; ring
        · rw [ite_eq_right h, mul_zero]
          exact (mul_eq_zero_of_right _ (Finset.sum_eq_zero fun S _ ↦
            Finset.sum_eq_zero fun T _ ↦ by simp [pairMatrix_def, h])).symm
      simp_rw [Finset.mul_sum, hpair_eq, Finset.mul_sum]
      have hs1 : ∀ i : L,
          (∑ j : R, ∑ S : ↥((Finset.univ : Finset G).powersetCard s),
            ∑ T : ↥((Finset.univ : Finset G).powersetCard s),
              ((if σ i then (1 : ℝ) else -1) * (if τ j then (1 : ℝ) else -1)) *
                (pairMatrix D r s i.1 j.1 S T * oddLiftSign Z0 S.1 * oddLiftSign Z0 T.1)) =
          ∑ S : ↥((Finset.univ : Finset G).powersetCard s),
            ∑ T : ↥((Finset.univ : Finset G).powersetCard s), ∑ j : R,
              ((if σ i then (1 : ℝ) else -1) * (if τ j then (1 : ℝ) else -1)) *
                (pairMatrix D r s i.1 j.1 S T * oddLiftSign Z0 S.1 * oddLiftSign Z0 T.1) := by
        intro i; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun S _ ↦ Finset.sum_comm
      simp_rw [hs1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun T _ ↦ ?_
      have hST :
          ((∑ i : L, (if σ i then (1 : ℝ) else -1) •
              ∑ j : R, (if τ j then (1 : ℝ) else -1) • pairMatrix D r s i.1 j.1) S T) =
            ∑ i : L, ∑ j : R,
              (if σ i then (1 : ℝ) else -1) * (if τ j then (1 : ℝ) else -1) *
                pairMatrix D r s i.1 j.1 S T := by
        simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
      rw [hST, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hbad_le :
        (∑ i : L, ∑ j : R, if #(oddPairProg D i.1 j.1 r 0) ≠ 4 * r then term i j else 0) ≤
          (#bad : ℝ) * N := by
      have hterm_le : ∀ i j, term i j ≤ N := fun i j ↦
        (Finset.sum_le_sum fun x _ ↦ bilinear_term_le_one D σ τ Z0 i j x).trans_eq (by simp [N])
      calc (∑ i : L, ∑ j : R, if #(oddPairProg D i.1 j.1 r 0) ≠ 4 * r then term i j else 0)
          ≤ ∑ i : L, ∑ j : R, if #(oddPairProg D i.1 j.1 r 0) ≠ 4 * r then N else 0 :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
              split_ifs <;> [exact hterm_le i j; exact le_rfl]
        _ = ∑ i ∈ L, ∑ j ∈ R, if #(oddPairProg D i j r 0) ≠ 4 * r then N else 0 := by
            rw [Finset.sum_coe_sort L (fun i ↦ ∑ j : R,
              if #(oddPairProg D i j.1 r 0) ≠ 4 * r then N else 0)]
            exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_coe_sort R
              (fun j ↦ if #(oddPairProg D i j r 0) ≠ 4 * r then N else 0)
        _ = (#bad : ℝ) * N := by
            rw [← Finset.sum_product']
            simp only [bad, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul]
            simp
    have hinf := (le_abs_self _).trans (Matrix.abs_sum_mul_le_inftyToOneNorm
      (∑ i : L, (if σ i then (1 : ℝ) else -1) •
        ∑ j : R, (if τ j then (1 : ℝ) else -1) • pairMatrix D r s i.1 j.1)
      (fun S ↦ (oddLiftSign_abs Z0 S.1).le) (fun T ↦ (oddLiftSign_abs Z0 T.1).le))
    have hmul_pt := mul_le_mul_of_nonneg_left (by linarith [hsplit, hbad_le] :
      (∑ i : L, ∑ j : R, term i j) ≤
        (∑ i : L, ∑ j : R, if #(oddPairProg D i.1 j.1 r 0) = 4 * r then term i j else 0) +
          (#bad : ℝ) * N) hcoeff_nn
    rw [mul_add, hgood_eq] at hmul_pt
    exact hmul_pt.trans (add_le_add hinf le_rfl)
  have h2R : (0 : ℝ) < (2 : ℝ) ^ #R := by positivity
  have h2LR : (0 : ℝ) < (2 : ℝ) ^ #L * (2 : ℝ) ^ #R := by positivity
  have havg_ineq : coeff * ((c1 / 2) * (m : ℝ) ^ 2 * N) ≤
      ((2 : ℝ) ^ #L * (2 : ℝ) ^ #R)⁻¹ * ∑ σ : L → Bool, ∑ τ : R → Bool, F σ τ +
        coeff * ((#bad : ℝ) * N) := by
    have hsum_le : coeff * ∑ σ : L → Bool, ∑ τ : R → Bool,
          (Finset.univ : Finset (G → Bool)).sup' ⟨fun _ ↦ true, Finset.mem_univ _⟩
            (fun Z ↦ ∑ i : L, ∑ j : R, ∑ x : G,
              (if σ i then (1 : ℝ) else -1) * (if τ j then (1 : ℝ) else -1) *
                ∏ ℓ ∈ Finset.Icc 1 (2 * r), signZ Z (x + ℓ • D i.1) * signZ Z (x + ℓ • D j.1)) ≤
        ∑ σ : L → Bool, ∑ τ : R → Bool, (F σ τ + coeff * ((#bad : ℝ) * N)) := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun σ _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun τ _ ↦ hsup_le σ τ
    have hconst : ((2 : ℝ) ^ #L * (2 : ℝ) ^ #R)⁻¹ *
        ∑ _σ : L → Bool, ∑ _τ : R → Bool, (coeff * ((#bad : ℝ) * N)) =
        coeff * ((#bad : ℝ) * N) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_coe,
        Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      field_simp [h2LR.ne']
    have hinv := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr h2LR.le)
    rw [← mul_assoc, mul_comm ((2 ^ #L * 2 ^ #R)⁻¹ : ℝ) coeff, mul_assoc] at hinv
    simp only [Finset.sum_add_distrib, mul_add] at hinv
    rw [hconst] at hinv
    exact (mul_le_mul_of_nonneg_left hexp hcoeff_nn).trans hinv
  have hsub : (c1 / 4) * coeff * (m : ℝ) ^ 2 * N ≤
      ((2 : ℝ) ^ #R)⁻¹ * ∑ τ : R → Bool, ((2 : ℝ) ^ #L)⁻¹ * ∑ σ : L → Bool, F σ τ := by
    have herr_mul := mul_le_mul_of_nonneg_left herr_le hcoeff_nn
    have hswap : ((2 : ℝ) ^ #L * (2 : ℝ) ^ #R)⁻¹ * ∑ σ : L → Bool, ∑ τ : R → Bool, F σ τ =
        ((2 : ℝ) ^ #R)⁻¹ * ∑ τ : R → Bool, ((2 : ℝ) ^ #L)⁻¹ * ∑ σ : L → Bool, F σ τ := by
      rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum]
      rw [mul_inv, mul_comm ((2 : ℝ) ^ #L)⁻¹ ((2 : ℝ) ^ #R)⁻¹, mul_assoc]
    linarith
  by_contra hno
  push Not at hno
  have hlt_sum : ∑ τ : R → Bool, ((2 : ℝ) ^ #L)⁻¹ * ∑ σ : L → Bool, F σ τ <
      ∑ _τ : R → Bool, ((c1 / 4) * coeff * (m : ℝ) ^ 2 * N) :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun τ _ ↦ by
      have hτ := hno τ
      have hc : (c1 / 4) * coeff * (m : ℝ) ^ 2 * N =
          (c1 / 4) * (Nat.choose (2 * r) r : ℝ) ^ 2 *
            (Nat.choose (Fintype.card G - 4 * r) (s - 2 * r) : ℝ) *
            (m : ℝ) ^ 2 * (Fintype.card G : ℝ) := by dsimp only [coeff, N]; ring
      linarith
  have hconst_τ : ((2 : ℝ) ^ #R)⁻¹ * ∑ _τ : R → Bool, ((c1 / 4) * coeff * (m : ℝ) ^ 2 * N) =
      (c1 / 4) * coeff * (m : ℝ) ^ 2 * N := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_coe,
      Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    field_simp [h2R.ne']
  linarith [mul_lt_mul_of_pos_left hlt_sum (inv_pos.mpr h2R)]

end Papers.arxiv_2304_03234
