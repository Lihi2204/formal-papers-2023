module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cibele Cristina Trinca, Reginaldo Palazzo
   Jr., Ricardo Augusto Watanabe, Clarice Dias de Albuquerque, José Carmelo Interlando, Antônio
   Aparecido de Andrade, "New Three and Four-Dimensional Toric and Burst-Error-Correcting
   Quantum Codes", arXiv:2307.06241 (v1), https://arxiv.org/abs/2307.06241. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.CSSCode.Basic
public import Papers.arxiv_2307_06241.FourDimCode

import Mathlib.Data.Finset.SymmDiff
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Boundary and Distance-Transfer Helpers for the 4D Quotient Toric Code

This module provides the CSS submatrix distance-transfer lemmas, the `ZMod 9` discrete boundary
operator `bdry9` with its cardinality lower bounds, and the plaquette-slice incidence identities
used by `Papers.arxiv_2307_06241.FourDimDistance` to establish `d_X = d_Z = 6` (`≥ 3`) for
`quotientToricCode4D` from Section 5 of Trinca, Palazzo, Watanabe,
de Albuquerque, Interlando, and de Andrade (`arXiv:2307.06241v1`), under standard Lean axioms.

## Main declarations

* `zDistENat_eq_of_submatrix`, `xDistENat_eq_zDistENat_swap`, `xDistENat_eq_of_submatrix`:
  submatrix invariance of extended CSS `X`- and `Z`-distances.
* `bdry9`, `even_card_bdry9`, `two_le_card_bdry9`, `card_bdry9_eq_two_of_card_eq_one`,
  `bdry9_card_two_of_card_eq_two`, `card_bdry9_add_ge_six_of_card_eq_two`,
  `card_bdry9_add_ge_six_of_card_eq_three`: cardinality bounds on `bdry9`.
* `sliceSupp`, `sum_sliceSupp_card_eq_hammingNorm`, `mkPlaquette4`,
  `bdry9_eq_empty_of_two_empty`, `bdry9_eq_of_third_empty`, `bdry9_card_le_of_three`,
  `sum_plaquette4_six`, `other_two_fin4`: plaquette-slice support and boundary relations for
  `toric4ZMod9`.

## Source correspondence

* `Artigo_Quantum_Preprint.tex`, Section 5 (`\label{four}`,
  lines 298–301): boundary and slice helpers supporting `dist = 6 ≥ 3` of `quotientToricCode4D`.
-/

public section

open Finset Matrix
open scoped BigOperators Papers.arxiv_2307_06241

namespace Papers.arxiv_2307_06241

/-! ### 1. Submatrix Transfer for CSS Distances -/

section SubmatrixTransfer

private lemma zDistENat_le_of_submatrix {Q₁ X₁ Z₁ Q₂ X₂ Z₂ : Type*}
    [Fintype Q₁] [Fintype Z₁] [Fintype Q₂] [Fintype Z₂]
    {C₁ : QuantumCoding.CSSCode Q₁ X₁ Z₁} {C₂ : QuantumCoding.CSSCode Q₂ X₂ Z₂}
    (eX : X₁ ≃ X₂) (eZ : Z₁ ≃ Z₂) (eQ : Q₁ ≃ Q₂)
    (hX : C₂.hX.submatrix eX eQ = C₁.hX) (hZ : C₂.hZ.submatrix eZ eQ = C₁.hZ) :
    C₁.zDistENat ≤ C₂.zDistENat := by
  rw [QuantumCoding.CSSCode.le_zDistENat_iff]
  intro v₂ hv2n hv2s
  let v₁ : Q₁ → ZMod 2 := v₂ ∘ eQ
  have hv1n : v₁ ∈ C₁.zNormalizerCode := by
    rw [QuantumCoding.CSSCode.mem_zNormalizerCode_iff] at hv2n ⊢; ext x₁
    simpa [v₁, Matrix.mulVec_apply, dotProduct, ← hX, Matrix.submatrix_apply,
      ← Equiv.sum_comp eQ] using congrFun hv2n (eX x₁)
  have hv1s : v₁ ∉ C₁.zStabilizerCode := fun hmem ↦ by
    rw [QuantumCoding.CSSCode.mem_zStabilizerCode_iff] at hmem
    obtain ⟨a₁, ha₁⟩ := hmem; apply hv2s; rw [QuantumCoding.CSSCode.mem_zStabilizerCode_iff]
    refine ⟨a₁ ∘ eZ.symm, ?_⟩; ext q₂
    simpa [v₁, Matrix.vecMul, dotProduct, ← hZ, Matrix.submatrix_apply,
      ← Equiv.sum_comp eZ] using congrFun ha₁ (eQ.symm q₂)
  have hle := QuantumCoding.CSSCode.zDistENat_le_hammingNorm hv1n hv1s
  rw [← QuantumCoding.CSSCode.card_support_eq_hammingNorm] at hle ⊢
  rwa [show QuantumCoding.CSSCode.support v₁ = (QuantumCoding.CSSCode.support v₂).map
      eQ.symm.toEmbedding by ext q₁; simp [v₁, QuantumCoding.CSSCode.mem_support_iff],
    Finset.card_map] at hle

/-- Invariance of extended `Z`-distance under CSS matrix reindexing. -/
lemma zDistENat_eq_of_submatrix {Q₁ X₁ Z₁ Q₂ X₂ Z₂ : Type*}
    [Fintype Q₁] [Fintype Z₁] [Fintype Q₂] [Fintype Z₂]
    {C₁ : QuantumCoding.CSSCode Q₁ X₁ Z₁} {C₂ : QuantumCoding.CSSCode Q₂ X₂ Z₂}
    (eX : X₁ ≃ X₂) (eZ : Z₁ ≃ Z₂) (eQ : Q₁ ≃ Q₂)
    (hX : C₂.hX.submatrix eX eQ = C₁.hX) (hZ : C₂.hZ.submatrix eZ eQ = C₁.hZ) :
    C₁.zDistENat = C₂.zDistENat :=
  le_antisymm (zDistENat_le_of_submatrix eX eZ eQ hX hZ)
    (zDistENat_le_of_submatrix eX.symm eZ.symm eQ.symm
      (by ext x₂ q₂; simp [← hX, Matrix.submatrix_apply])
      (by ext z₂ q₂; simp [← hZ, Matrix.submatrix_apply]))

/-- Swapping `hX` and `hZ` exchanges extended `X`-distance and extended `Z`-distance. -/
lemma xDistENat_eq_zDistENat_swap {Q X Z : Type*} [Fintype Q] [Fintype X]
    (C : QuantumCoding.CSSCode Q X Z) :
    C.xDistENat = ({ hX := C.hZ, hZ := C.hX } : QuantumCoding.CSSCode Q Z X).zDistENat := by
  let C' : QuantumCoding.CSSCode Q Z X := { hX := C.hZ, hZ := C.hX }
  rw [QuantumCoding.CSSCode.xDistENat_def, QuantumCoding.CSSCode.zDistENat_def,
    show (C.xNormalizerCode : Set (Q → ZMod 2)) = C'.zNormalizerCode by
      ext v; simp [C', QuantumCoding.CSSCode.mem_xNormalizerCode_iff,
        QuantumCoding.CSSCode.mem_zNormalizerCode_iff],
    show (C.xStabilizerCode : Set (Q → ZMod 2)) = C'.zStabilizerCode by
      ext v; simp [C', QuantumCoding.CSSCode.mem_xStabilizerCode_iff,
        QuantumCoding.CSSCode.mem_zStabilizerCode_iff]]

/-- Invariance of extended `X`-distance under CSS matrix reindexing. -/
lemma xDistENat_eq_of_submatrix {Q₁ X₁ Z₁ Q₂ X₂ Z₂ : Type*}
    [Fintype Q₁] [Fintype X₁] [Fintype Q₂] [Fintype X₂]
    {C₁ : QuantumCoding.CSSCode Q₁ X₁ Z₁} {C₂ : QuantumCoding.CSSCode Q₂ X₂ Z₂}
    (eX : X₁ ≃ X₂) (eZ : Z₁ ≃ Z₂) (eQ : Q₁ ≃ Q₂)
    (hX : C₂.hX.submatrix eX eQ = C₁.hX) (hZ : C₂.hZ.submatrix eZ eQ = C₁.hZ) :
    C₁.xDistENat = C₂.xDistENat := by
  rw [xDistENat_eq_zDistENat_swap, xDistENat_eq_zDistENat_swap]
  exact zDistENat_eq_of_submatrix (C₁ := { hX := C₁.hZ, hZ := C₁.hX })
    (C₂ := { hX := C₂.hZ, hZ := C₂.hX }) eZ eX eQ hZ hX

end SubmatrixTransfer

/-! ### 2. Boundary Operator `bdry9` on `ZMod 9` and Cardinality Bounds -/

section BoundaryZMod9

/-- Every step `delta9 d` is nonzero in `ZMod 9`. -/
lemma delta9_ne_zero (d : Fin 4) : delta9 d ≠ 0 := by
  fin_cases d <;> simp only [delta9_apply] <;> decide

/-- Twice every step `delta9 d` is nonzero in `ZMod 9`. -/
lemma two_mul_delta9_ne_zero (d : Fin 4) : 2 * delta9 d ≠ 0 := by
  fin_cases d <;> simp only [delta9_apply] <;> decide

/-- Discrete `ZMod 9` boundary of `A` under translation by `δ`. -/
def bdry9 (A : Finset (ZMod 9)) (δ : ZMod 9) : Finset (ZMod 9) :=
  symmDiff A (A.image (· + δ))

private lemma mem_image_add_iff (A : Finset (ZMod 9)) (δ v : ZMod 9) :
    v ∈ A.image (· + δ) ↔ v - δ ∈ A := by
  simp only [Finset.mem_image]
  exact ⟨fun ⟨y, hy, h⟩ ↦ (eq_sub_of_add_eq h) ▸ hy, fun h ↦ ⟨v - δ, h, sub_add_cancel v δ⟩⟩

private lemma mem_bdry9_iff (A : Finset (ZMod 9)) (δ v : ZMod 9) :
    v ∈ bdry9 A δ ↔ ((v ∈ A ∧ v - δ ∉ A) ∨ (v ∉ A ∧ v - δ ∈ A)) := by
  simp only [bdry9, Finset.mem_symmDiff, mem_image_add_iff]; tauto

private lemma bdry9_image_add (A : Finset (ZMod 9)) (δ t : ZMod 9) :
    bdry9 (A.image (· + t)) δ = (bdry9 A δ).image (· + t) := by
  ext v; rw [mem_bdry9_iff, mem_image_add_iff, mem_image_add_iff, Finset.mem_image]
  constructor
  · intro hv; exact ⟨v - t, by simpa [mem_bdry9_iff, sub_right_comm] using hv, sub_add_cancel v t⟩
  · rintro ⟨x, hx, rfl⟩; rw [mem_bdry9_iff] at hx
    rw [show x + t - t = x by ring, show x + t - δ - t = x - δ by ring]; exact hx

private lemma bdry9_card_eq_two_mul_sdiff (A : Finset (ZMod 9)) (δ : ZMod 9) :
    (bdry9 A δ).card = 2 * (A \ A.image (· + δ)).card := by
  let B := A.image (· + δ)
  have hs1 := Finset.card_sdiff_add_card_inter A B
  have hs2 := Finset.card_sdiff_add_card_inter B A
  rw [Finset.inter_comm B A, Finset.card_image_of_injective A (add_left_injective δ)] at hs2
  have hdisj : Disjoint (A \ B) (B \ A) := Finset.disjoint_left.mpr fun _ h1 h2 ↦
    (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
  rw [bdry9, show symmDiff A B = (A \ B) ∪ (B \ A) by ext x; simp [Finset.mem_symmDiff],
    Finset.card_union_of_disjoint hdisj, show (A \ B).card = (B \ A).card by omega, two_mul]

/-- The cardinality of `bdry9 A δ` is always even. -/
lemma even_card_bdry9 (A : Finset (ZMod 9)) (δ : ZMod 9) : Even (bdry9 A δ).card :=
  bdry9_card_eq_two_mul_sdiff A δ ▸ even_two_mul _

private lemma card_bdry9_le_two_mul (A : Finset (ZMod 9)) (δ : ZMod 9) :
    (bdry9 A δ).card ≤ 2 * A.card :=
  bdry9_card_eq_two_mul_sdiff A δ ▸
    Nat.mul_le_mul_left 2 (Finset.card_le_card Finset.sdiff_subset)

private lemma card_coset3_zmod9 (u : ZMod 9) :
    ({u, u + 3, u + 6} : Finset (ZMod 9)).card = 3 := by
  have h1 : u ≠ u + 3 := fun h ↦
    absurd (add_left_cancel (h.symm.trans (add_zero u).symm)) (by decide : (3 : ZMod 9) ≠ 0)
  have h2 : u ≠ u + 6 := fun h ↦
    absurd (add_left_cancel (h.symm.trans (add_zero u).symm)) (by decide : (6 : ZMod 9) ≠ 0)
  have h3 : u + 3 ≠ u + 6 := fun h ↦
    absurd (add_left_cancel h) (by decide : (3 : ZMod 9) ≠ 6)
  rw [Finset.card_insert_of_notMem (by simp [h1, h2]), Finset.card_pair h3]

private lemma coset3_zmod9_disjoint (y z : ZMod 9)
    (hz : z ∉ ({y, y + 3, y + 6} : Finset (ZMod 9))) :
    Disjoint ({y, y + 3, y + 6} : Finset (ZMod 9)) {z, z + 3, z + 6} := by
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2 hz
  push Not at hz
  have h9 : (9 : ZMod 9) = 0 := by decide
  rcases hx1 with rfl | rfl | rfl <;> rcases hx2 with h | h | h
  · exact hz.1 h.symm
  · exact hz.2.2 (by linear_combination -h - h9)
  · exact hz.2.1 (by linear_combination -h - h9)
  · exact hz.2.1 h.symm
  · exact hz.1 (by linear_combination -h)
  · exact hz.2.2 (by linear_combination -h - h9)
  · exact hz.2.2 h.symm
  · exact hz.2.1 (by linear_combination -h)
  · exact hz.1 (by linear_combination -h)

private lemma coset3_add_delta9_ne (e : Fin 4) (he : e ≠ 2) (a b : ZMod 9)
    (ha : a = 0 ∨ a = 3 ∨ a = 6) (hb : b = 0 ∨ b = 3 ∨ b = 6) :
    b + delta9 e ≠ a := by
  fin_cases e
  · revert a b ha hb; simp only [delta9_apply]; decide
  · revert a b ha hb; simp only [delta9_apply]; decide
  · exact absurd rfl he
  · revert a b ha hb; simp only [delta9_apply]; decide

/-- Lower bound `2 ≤ (bdry9 A (delta9 d)).card` for small nonempty subsets `A`. -/
lemma two_le_card_bdry9 {A : Finset (ZMod 9)} {d : Fin 4}
    (hpos : 1 ≤ A.card) (hle : A.card ≤ 5) (hne3 : d = 2 → A.card ≠ 3) :
    2 ≤ (bdry9 A (delta9 d)).card := by
  have hne : bdry9 A (delta9 d) ≠ ∅ := by
    intro hemp; rw [bdry9, Finset.symmDiff_eq_empty] at hemp
    by_cases hd2 : d = 2
    · subst hd2; rw [show delta9 2 = 3 by simp [delta9_apply]] at hemp
      have hsub : ∀ u ∈ A, ({u, u + 3, u + 6} : Finset (ZMod 9)) ⊆ A := fun u hu x hx ↦ by
        have h3 : u + 3 ∈ A := hemp ▸ Finset.mem_image_of_mem _ hu
        have h6 : u + 6 ∈ A := by
          rw [show u + 6 = (u + 3) + 3 by ring, hemp]; exact Finset.mem_image_of_mem _ h3
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
      have h3lt : 3 < A.card :=
        lt_of_le_of_ne (card_coset3_zmod9 y ▸ Finset.card_le_card (hsub y hy)) (hne3 rfl).symm
      obtain ⟨z, hz⟩ := Finset.card_pos.mp
        (by rw [Finset.card_sdiff_of_subset (hsub y hy), card_coset3_zmod9 y]; omega :
          0 < (A \ {y, y + 3, y + 6}).card)
      rw [Finset.mem_sdiff] at hz
      have h6 : ({y, y + 3, y + 6} : Finset (ZMod 9)).card +
          ({z, z + 3, z + 6} : Finset (ZMod 9)).card ≤ A.card := by
        rw [← Finset.card_union_of_disjoint (coset3_zmod9_disjoint y z hz.2)]
        exact Finset.card_le_card (Finset.union_subset (hsub y hy) (hsub z hz.1))
      have := card_coset3_zmod9 y; have := card_coset3_zmod9 z; omega
    · obtain ⟨inv, hinv⟩ : ∃ inv : ZMod 9, delta9 d * inv = 1 := by
        fin_cases d <;> simp only [delta9_apply] <;>
          first | exact ⟨4, by decide⟩ | exact ⟨2, by decide⟩ | exact absurd rfl hd2 |
            exact ⟨1, by decide⟩
      obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
      have hwalk : ∀ k : ℕ, x + (k : ZMod 9) * delta9 d ∈ A := Nat.rec (by simpa using hx)
        fun k ih ↦ by
          rw [show x + ((k + 1 : ℕ) : ZMod 9) * delta9 d =
              (x + (k : ZMod 9) * delta9 d) + delta9 d by push_cast; ring, hemp]
          exact Finset.mem_image_of_mem _ ih
      have huniv : A = Finset.univ := Finset.eq_univ_iff_forall.mpr fun y ↦ by
        have hy := hwalk (((y - x) * inv).val)
        rwa [ZMod.natCast_zmod_val, mul_assoc, mul_comm inv (delta9 d), hinv, mul_one,
          add_sub_cancel] at hy
      rw [huniv, Finset.card_univ, ZMod.card] at hle; omega
  have hpos_b : 0 < (bdry9 A (delta9 d)).card :=
    Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
  obtain ⟨k, hk⟩ := even_card_bdry9 A (delta9 d); omega

/-- Boundary of a singleton `{y}` under translation by `delta9 d`. -/
lemma card_bdry9_eq_two_of_card_eq_one {A : Finset (ZMod 9)} {d : Fin 4}
    (h1 : A.card = 1) :
    ∃ y : ZMod 9, A = {y} ∧ bdry9 A (delta9 d) = {y, y + delta9 d} := by
  obtain ⟨y, rfl⟩ := Finset.card_eq_one.mp h1; refine ⟨y, rfl, ?_⟩
  have h0 : bdry9 ({0} : Finset (ZMod 9)) (delta9 d) = {0, delta9 d} := by
    fin_cases d <;> (simp only [delta9_apply, bdry9]; decide)
  rw [← show ({0} : Finset (ZMod 9)).image (· + y) = {y} by simp,
    bdry9_image_add, h0, Finset.image_insert, Finset.image_singleton, zero_add]
  simp [add_comm y]

/-- Equality of two `2`-element arithmetic pairs `{a, a + u} = {b, b + v}` forces `u = ±v`. -/
lemma eq_or_eq_neg_of_pair_eq {R : Type*} [AddCommGroup R] [DecidableEq R]
    {a b u v : R} (hu : u ≠ 0) (h : ({a, a + u} : Finset R) = {b, b + v}) :
    u = v ∨ u = -v := by
  have ha : a ∈ ({b, b + v} : Finset R) := h ▸ Finset.mem_insert_self a _
  have hau : a + u ∈ ({b, b + v} : Finset R) := h ▸ by simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hau
  rcases ha with rfl | rfl <;> rcases hau with h0 | h1
  · exact absurd (add_eq_left.mp h0) hu
  · exact Or.inl (add_left_cancel h1)
  · exact Or.inr (eq_neg_of_add_eq_zero_right
      (add_left_cancel (by rw [← add_assoc]; exact h0.trans (add_zero b).symm)))
  · exact absurd (add_eq_left.mp h1) hu

/-- Distinct steps `delta9 d₁`, `delta9 d₂` are never equal or opposite modulo `9`. -/
lemma delta9_ne_pm_delta9 {d₁ d₂ : Fin 4} (hd : d₁ ≠ d₂) :
    delta9 d₁ ≠ delta9 d₂ ∧ delta9 d₁ ≠ -delta9 d₂ := by
  fin_cases d₁ <;> fin_cases d₂ <;>
    first | exact absurd rfl hd | (simp only [delta9_apply]; decide)

private lemma bdry9_pair_delta9 (y : ZMod 9) (d : Fin 4) :
    bdry9 {y, y + delta9 d} (delta9 d) = {y, y + 2 * delta9 d} := by
  have h0 : bdry9 ({0, delta9 d} : Finset (ZMod 9)) (delta9 d) = {0, 2 * delta9 d} := by
    fin_cases d <;> (simp only [delta9_apply, bdry9]; decide)
  rw [← show ({0, delta9 d} : Finset (ZMod 9)).image (· + y) = {y, y + delta9 d} by
      rw [Finset.image_insert, Finset.image_singleton, zero_add, add_comm (delta9 d) y],
    bdry9_image_add, h0, Finset.image_insert, Finset.image_singleton, zero_add,
    add_comm (2 * delta9 d) y]

/-- Any `2`-element set `A` with `2`-element `delta9 d`-boundary is `{y, y + delta9 d}`. -/
lemma bdry9_card_two_of_card_eq_two {A : Finset (ZMod 9)} {d : Fin 4}
    (h2 : A.card = 2) (hb : (bdry9 A (delta9 d)).card = 2) :
    ∃ y : ZMod 9, A = {y, y + delta9 d} ∧ bdry9 A (delta9 d) = {y, y + 2 * delta9 d} := by
  obtain ⟨y₀, hy_eq⟩ := Finset.card_eq_one.mp (by
    have h := bdry9_card_eq_two_mul_sdiff A (delta9 d); rw [hb] at h; omega :
    (A \ A.image (· + delta9 d)).card = 1)
  have hy₀ : y₀ ∈ A := Finset.sdiff_subset (hy_eq ▸ Finset.mem_singleton_self y₀)
  obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hy₀, h2])
  have ha_er : a ∈ A.erase y₀ := ha_eq ▸ Finset.mem_singleton_self a
  have hA_eq : A = {y₀, a} := by rw [← Finset.insert_erase hy₀, ha_eq]
  have hm := (mem_image_add_iff A (delta9 d) a).mp <| by_contra fun hnot ↦
    (Finset.mem_erase.mp ha_er).1 (Finset.mem_singleton.mp
      (hy_eq ▸ Finset.mem_sdiff.mpr ⟨Finset.erase_subset _ _ ha_er, hnot⟩))
  rw [hA_eq, Finset.mem_insert, Finset.mem_singleton] at hm
  have ha_val : a = y₀ + delta9 d := hm.elim (fun h ↦ by linear_combination h)
    fun h ↦ absurd (sub_eq_self.mp h) (delta9_ne_zero d)
  rw [ha_val] at hA_eq
  exact ⟨y₀, hA_eq, by rw [hA_eq, bdry9_pair_delta9]⟩

/-- Lower bound `6` on the sum of two distinct `delta9`-boundaries of a `2`-element set. -/
lemma card_bdry9_add_ge_six_of_card_eq_two {A : Finset (ZMod 9)} {d₁ d₂ : Fin 4}
    (h2 : A.card = 2) (hd : d₁ ≠ d₂) :
    6 ≤ (bdry9 A (delta9 d₁)).card + (bdry9 A (delta9 d₂)).card := by
  have := two_le_card_bdry9 (A := A) (d := d₁) (by omega) (by omega) (fun _ ↦ by omega)
  have := two_le_card_bdry9 (A := A) (d := d₂) (by omega) (by omega) (fun _ ↦ by omega)
  obtain ⟨k1, hk1⟩ := even_card_bdry9 A (delta9 d₁)
  obtain ⟨k2, hk2⟩ := even_card_bdry9 A (delta9 d₂)
  by_contra hlt
  obtain ⟨_, hA1, _⟩ := bdry9_card_two_of_card_eq_two (d := d₁) h2 (by omega)
  obtain ⟨_, hA2, _⟩ := bdry9_card_two_of_card_eq_two (d := d₂) h2 (by omega)
  have hne := delta9_ne_pm_delta9 hd
  rcases eq_or_eq_neg_of_pair_eq (delta9_ne_zero d₁) (hA1.symm.trans hA2) with h | h <;>
    [exact hne.1 h; exact hne.2 h]

private lemma bdry9_card_two_of_card_eq_three {A : Finset (ZMod 9)} {d : Fin 4}
    (h3 : A.card = 3) (hb : (bdry9 A (delta9 d)).card = 2) :
    ∃ y₀ : ZMod 9, A = {y₀, y₀ + delta9 d, y₀ + 2 * delta9 d} := by
  obtain ⟨y₀, hy_eq⟩ := Finset.card_eq_one.mp (by
    have h := bdry9_card_eq_two_mul_sdiff A (delta9 d); rw [hb] at h; omega :
    (A \ A.image (· + delta9 d)).card = 1)
  have hy₀ : y₀ ∈ A := Finset.sdiff_subset (hy_eq ▸ Finset.mem_singleton_self y₀)
  obtain ⟨a, b, hab, hab_eq⟩ :=
    Finset.card_eq_two.mp (by rw [Finset.card_erase_of_mem hy₀, h3])
  have hA : A = {y₀, a, b} := by rw [← Finset.insert_erase hy₀, hab_eq]
  have ha_mem : a ∈ A := by rw [hA]; simp
  have hb_mem : b ∈ A := by rw [hA]; simp
  have hya : a ≠ y₀ := (Finset.mem_erase.mp (hab_eq ▸ Finset.mem_insert_self a _)).1
  have hyb : b ≠ y₀ :=
    (Finset.mem_erase.mp (hab_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))).1
  have had : a - delta9 d ∈ A := (mem_image_add_iff A (delta9 d) a).mp <| by_contra fun hnot ↦
    hya (Finset.mem_singleton.mp (hy_eq ▸ Finset.mem_sdiff.mpr ⟨ha_mem, hnot⟩))
  have hbd : b - delta9 d ∈ A := (mem_image_add_iff A (delta9 d) b).mp <| by_contra fun hnot ↦
    hyb (Finset.mem_singleton.mp (hy_eq ▸ Finset.mem_sdiff.mpr ⟨hb_mem, hnot⟩))
  rw [hA, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at had hbd
  rcases had with had_y | had_a | had_b
  · have ha_val : a = y₀ + delta9 d := eq_add_of_sub_eq had_y
    rcases hbd with hbd_y | hbd_a | hbd_b
    · exact absurd (ha_val.trans (eq_add_of_sub_eq hbd_y).symm) hab
    · have hb_val : b = y₀ + 2 * delta9 d := by linear_combination hbd_a + ha_val
      refine ⟨y₀, ?_⟩; rw [hA, ha_val, hb_val]
    · exact absurd (sub_eq_self.mp hbd_b) (delta9_ne_zero d)
  · exact absurd (sub_eq_self.mp had_a) (delta9_ne_zero d)
  · rcases hbd with hbd_y | hbd_a | hbd_b
    · have hb_val : b = y₀ + delta9 d := eq_add_of_sub_eq hbd_y
      have ha_val : a = y₀ + 2 * delta9 d := by linear_combination had_b + hb_val
      refine ⟨y₀, ?_⟩
      rw [hA, ha_val, hb_val]
      ext u
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    · have h2 : 2 * delta9 d = 0 := by linear_combination -(had_b + hbd_a)
      exact absurd h2 (two_mul_delta9_ne_zero d)
    · exact absurd (sub_eq_self.mp hbd_b) (delta9_ne_zero d)

private lemma disjoint_delta9_progression_three (e₁ e₂ : Fin 4) (he : e₁ ≠ e₂) (u : ZMod 9)
    (hu0 : u = 0 ∨ u = delta9 e₁ ∨ u = 2 * delta9 e₁)
    (hu1 : u + delta9 e₂ = 0 ∨ u + delta9 e₂ = delta9 e₁ ∨ u + delta9 e₂ = 2 * delta9 e₁)
    (hu2 : u + 2 * delta9 e₂ = 0 ∨ u + 2 * delta9 e₂ = delta9 e₁ ∨
      u + 2 * delta9 e₂ = 2 * delta9 e₁) : False := by
  fin_cases e₁ <;> fin_cases e₂ <;>
    first
      | exact absurd rfl he
      | (clear he; simp only [delta9_apply] at hu0 hu1 hu2; revert u hu0 hu1 hu2; decide)

/-- Lower bound `6` on the sum of two distinct `delta9`-boundaries of a `3`-element set. -/
lemma card_bdry9_add_ge_six_of_card_eq_three {A : Finset (ZMod 9)} {d₁ d₂ : Fin 4}
    (h3 : A.card = 3) (hd : d₁ ≠ d₂) :
    6 ≤ (bdry9 A (delta9 d₁)).card + (bdry9 A (delta9 d₂)).card := by
  have hcoset3 : ∀ (e₁ e₂ : Fin 4), e₁ = 2 → e₂ ≠ 2 →
      (bdry9 A (delta9 e₁)).card = 0 → (bdry9 A (delta9 e₂)).card = 6 := by
    intro e₁ e₂ he1 he2 h0
    subst he1
    rw [bdry9, Finset.card_eq_zero, Finset.symmDiff_eq_empty, delta9_apply] at h0
    obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
    have hsub : ({y, y + 3, y + 6} : Finset (ZMod 9)) ⊆ A := fun u hu ↦ by
      have hy3 : y + 3 ∈ A := by
        simpa [Matrix.cons_val_two, Matrix.cons_val_one, Matrix.cons_val_zero] using
          (h0 ▸ Finset.mem_image_of_mem _ hy)
      have hy6 : y + 6 ∈ A := by
        have h' : y + 3 + 3 ∈ A := by
          simpa [Matrix.cons_val_two, Matrix.cons_val_one, Matrix.cons_val_zero] using
            (h0 ▸ Finset.mem_image_of_mem _ hy3)
        rwa [show y + 3 + 3 = y + 6 by ring] at h'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl <;> assumption
    have hdisj : Disjoint A (A.image (· + delta9 e₂)) := by
      rw [Finset.disjoint_left]
      intro v hv hv'
      rw [Finset.mem_image] at hv'
      obtain ⟨w, hw, hvw⟩ := hv'
      have hA_eq : A = {y, y + 3, y + 6} :=
        (Finset.eq_of_subset_of_card_le hsub (by rw [card_coset3_zmod9 y, h3])).symm
      rw [hA_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hv hw
      exact coset3_add_delta9_ne e₂ he2 (v - y) (w - y)
        (hv.imp (fun h ↦ sub_eq_zero.mpr h)
          (Or.imp (fun h ↦ by linear_combination h) (fun h ↦ by linear_combination h)))
        (hw.imp (fun h ↦ sub_eq_zero.mpr h)
          (Or.imp (fun h ↦ by linear_combination h) (fun h ↦ by linear_combination h)))
        (by linear_combination hvw)
    have hcard_disj := Finset.card_sdiff_add_card_inter A (A.image (· + delta9 e₂))
    rw [Finset.disjoint_iff_inter_eq_empty.mp hdisj, Finset.card_empty, add_zero] at hcard_disj
    rw [bdry9_card_eq_two_mul_sdiff, hcard_disj, h3]
  by_cases hzero1 : (bdry9 A (delta9 d₁)).card = 0
  · have hd1 : d₁ = 2 := by
      by_contra hne
      have := two_le_card_bdry9 (A := A) (d := d₁) (by omega) (by omega) (fun h ↦ absurd h hne)
      omega
    rw [hzero1, hcoset3 d₁ d₂ hd1 (hd1 ▸ hd.symm) hzero1]
  by_cases hzero2 : (bdry9 A (delta9 d₂)).card = 0
  · have hd2 : d₂ = 2 := by
      by_contra hne
      have := two_le_card_bdry9 (A := A) (d := d₂) (by omega) (by omega) (fun h ↦ absurd h hne)
      omega
    rw [hzero2, hcoset3 d₂ d₁ hd2 (hd2 ▸ hd) hzero2]
  obtain ⟨k1, hk1⟩ := even_card_bdry9 A (delta9 d₁)
  obtain ⟨k2, hk2⟩ := even_card_bdry9 A (delta9 d₂)
  by_contra hlt
  obtain ⟨y₁, hA1⟩ := bdry9_card_two_of_card_eq_three (d := d₁) h3 (by omega)
  obtain ⟨y₂, hA2⟩ := bdry9_card_two_of_card_eq_three (d := d₂) h3 (by omega)
  have hm0 : y₂ ∈ ({y₁, y₁ + delta9 d₁, y₁ + 2 * delta9 d₁} : Finset (ZMod 9)) := by
    rw [← hA1, hA2]; simp
  have hm1 : y₂ + delta9 d₂ ∈ ({y₁, y₁ + delta9 d₁, y₁ + 2 * delta9 d₁} : Finset (ZMod 9)) := by
    rw [← hA1, hA2]; simp
  have hm2 : y₂ + 2 * delta9 d₂ ∈ ({y₁, y₁ + delta9 d₁, y₁ + 2 * delta9 d₁} : Finset (ZMod 9)) := by
    rw [← hA1, hA2]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm0 hm1 hm2
  exact disjoint_delta9_progression_three d₁ d₂ hd (y₂ - y₁)
    (hm0.imp (fun h ↦ sub_eq_zero.mpr h)
      (Or.imp (fun h ↦ by linear_combination h) (fun h ↦ by linear_combination h)))
    (hm1.imp (fun h ↦ by linear_combination h)
      (Or.imp (fun h ↦ by linear_combination h) (fun h ↦ by linear_combination h)))
    (hm2.imp (fun h ↦ by linear_combination h)
      (Or.imp (fun h ↦ by linear_combination h) (fun h ↦ by linear_combination h)))

end BoundaryZMod9

/-! ### 3. Slice Support, `hX` Boundary Relation, and `Plaquette4` Incidence -/

section SliceAndPlaquette

/-- Support of `w` restricted to plaquette orientation `p : Plaquette4`. -/
def sliceSupp (w : Plaquette4 × ZMod 9 → ZMod 2) (p : Plaquette4) : Finset (ZMod 9) :=
  Finset.univ.filter fun y : ZMod 9 ↦ w (p, y) ≠ 0

/-- Sum of slice support cardinalities equals total Hamming norm. -/
lemma sum_sliceSupp_card_eq_hammingNorm (w : Plaquette4 × ZMod 9 → ZMod 2) :
    ∑ p : Plaquette4, (sliceSupp w p).card = hammingNorm w := by
  rw [← QuantumCoding.CSSCode.card_support_eq_hammingNorm,
    Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := (Finset.univ : Finset Plaquette4))
      fun q _ ↦ Finset.mem_univ q.1]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.card_bij (fun y _ ↦ (p, y))
    (fun y hy ↦ by simpa [sliceSupp, QuantumCoding.CSSCode.mem_support_iff] using hy)
    (fun _ _ _ _ h ↦ (Prod.mk.inj h).2) fun ⟨q, y⟩ hqy ↦ ?_
  simp only [Finset.mem_filter, QuantumCoding.CSSCode.mem_support_iff] at hqy
  exact ⟨y, by simpa [sliceSupp, hqy.2] using hqy.1, Prod.ext hqy.2.symm rfl⟩

private lemma mulVec_hX_eq_sum_bdry9 (w : Plaquette4 × ZMod 9 → ZMod 2)
    (ρ : Fin 4) (v : ZMod 9) :
    (toric4ZMod9.hX *ᵥ w) (ρ, v) =
      ∑ p : Plaquette4,
        if ρ = p.1.1 ∨ ρ = p.1.2 then
          if v ∈ bdry9 (sliceSupp w p) (delta9 (otherDir4 p ρ)) then (1 : ZMod 2) else 0
        else 0 := by
  simp only [Matrix.mulVec_apply, dotProduct, Matrix.row_apply, Fintype.sum_prod_type,
    toric4ZMod9_hX_apply]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases hρ : ρ = p.1.1 ∨ ρ = p.1.2
  · simp only [eq_true hρ, ite_true]
    have hsum : ∀ u : ZMod 9, (∑ y : ZMod 9, (if y = u then (1 : ZMod 2) else 0) * w (p, y)) =
        if u ∈ sliceSupp w p then 1 else 0 := fun u ↦ by
      simp only [sliceSupp, Finset.mem_filter, Finset.mem_univ, true_and, ite_mul, one_mul,
        zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      exact (by decide : ∀ a : ZMod 2, a = if a ≠ 0 then 1 else 0) (w (p, u))
    have h2 : (∑ y : ZMod 9,
        (if y + delta9 (otherDir4 p ρ) = v then (1 : ZMod 2) else 0) * w (p, y)) =
        if v - delta9 (otherDir4 p ρ) ∈ sliceSupp w p then 1 else 0 := by
      simp only [← eq_sub_iff_add_eq]; exact hsum (v - delta9 (otherDir4 p ρ))
    rw [Finset.sum_congr rfl (fun y _ ↦ add_mul _ _ _), Finset.sum_add_distrib, hsum v, h2]
    by_cases hv : v ∈ sliceSupp w p <;>
      by_cases hvd : v - delta9 (otherDir4 p ρ) ∈ sliceSupp w p <;>
      simp only [hv, hvd, mem_bdry9_iff, ↓reduceIte, not_true_eq_false, not_false_eq_true,
        and_self, and_true, and_false, or_self, or_true, or_false, add_zero, zero_add]
    decide
  · simp [eq_false hρ]

/-- Constructs the unordered `Plaquette4` spanned by two distinct directions `a ≠ b`. -/
def mkPlaquette4 (a b : Fin 4) (h : a ≠ b) : Plaquette4 :=
  if hab : a < b then ⟨(a, b), hab⟩
  else ⟨(b, a), lt_of_le_of_ne (not_lt.mp hab) h.symm⟩

/-- Symmetry of `mkPlaquette4`. -/
lemma mkPlaquette4_comm (a b : Fin 4) (h : a ≠ b) :
    mkPlaquette4 a b h = mkPlaquette4 b a h.symm := by
  fin_cases a <;> fin_cases b <;> (revert h; decide)

private lemma mkPlaquette4_touch (a b : Fin 4) (h : a ≠ b) :
    a = (mkPlaquette4 a b h).1.1 ∨ a = (mkPlaquette4 a b h).1.2 := by
  fin_cases a <;> fin_cases b <;> (revert h; decide)

private lemma mkPlaquette4_dirs (a b : Fin 4) (h : a ≠ b) :
    ({(mkPlaquette4 a b h).1.1, (mkPlaquette4 a b h).1.2} : Finset (Fin 4)) = {a, b} := by
  fin_cases a <;> fin_cases b <;> (revert h; decide)

private lemma otherDir4_mkPlaquette4 (a b : Fin 4) (h : a ≠ b) :
    otherDir4 (mkPlaquette4 a b h) a = b := by
  fin_cases a <;> fin_cases b <;> (simp only [otherDir4_apply]; revert h; decide)

private lemma otherDir4_ne (p : Plaquette4) (ρ : Fin 4) (hρ : ρ = p.1.1 ∨ ρ = p.1.2) :
    ρ ≠ otherDir4 p ρ := by
  fin_cases p <;> fin_cases ρ <;> (simp only [otherDir4_apply]; revert hρ; decide)

private lemma mkPlaquette4_self (p : Plaquette4) (ρ : Fin 4) (hρ : ρ = p.1.1 ∨ ρ = p.1.2) :
    mkPlaquette4 ρ (otherDir4 p ρ) (otherDir4_ne p ρ hρ) = p := by
  fin_cases p <;> fin_cases ρ <;> (simp only [otherDir4_apply]; revert hρ; decide)

/-- Reconstruction of `p : Plaquette4` from its ordered coordinate directions. -/
lemma mkPlaquette4_self_dirs (p : Plaquette4) :
    mkPlaquette4 p.1.1 p.1.2 (ne_of_lt p.2) = p := by fin_cases p <;> decide

/-- Complement of `mkPlaquette4 a b` on four distinct directions `a, b, c, d`. -/
lemma complPlaquette4_eq_mkPlaquette4 {a b c d : Fin 4}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    complPlaquette4 (mkPlaquette4 a b hab) = mkPlaquette4 c d hcd := by
  have hcomp_dir : ∀ (q : Plaquette4) (x : Fin 4), x ≠ q.1.1 → x ≠ q.1.2 →
      x = (complPlaquette4 q).1.1 ∨ x = (complPlaquette4 q).1.2 := fun q x ↦ by
    fin_cases q <;> fin_cases x <;>
      simp only [complPlaquette4_apply, p01_def, p02_def, p03_def, p12_def, p13_def, p23_def] <;>
      decide
  have hnot : ∀ x : Fin 4, x ≠ a → x ≠ b →
      x ≠ (mkPlaquette4 a b hab).1.1 ∧ x ≠ (mkPlaquette4 a b hab).1.2 := fun x hxa hxb ↦ by
    have hm : x ∉ ({(mkPlaquette4 a b hab).1.1, (mkPlaquette4 a b hab).1.2} : Finset (Fin 4)) :=
      by rw [mkPlaquette4_dirs]; simp [hxa, hxb]
    simpa [Finset.mem_insert, Finset.mem_singleton, not_or] using hm
  have hext : ∀ {u : Plaquette4},
      (c = u.1.1 ∨ c = u.1.2) → (d = u.1.1 ∨ d = u.1.2) → u = mkPlaquette4 c d hcd :=
    fun {u} h1 h2 ↦ by fin_cases u <;> fin_cases c <;> fin_cases d <;> (revert hcd h1 h2; decide)
  exact hext (hcomp_dir _ c (hnot c hac.symm hbc.symm).1 (hnot c hac.symm hbc.symm).2)
    (hcomp_dir _ d (hnot d had.symm hbd.symm).1 (hnot d had.symm hbd.symm).2)

private lemma bdry9_symmDiff_of_three {w : Plaquette4 × ZMod 9 → ZMod 2}
    (hw : toric4ZMod9.hX *ᵥ w = 0) {ρ a b c : Fin 4}
    (hρa : ρ ≠ a) (hρb : ρ ≠ b) (hρc : ρ ≠ c) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    bdry9 (sliceSupp w (mkPlaquette4 ρ a hρa)) (delta9 a) =
      symmDiff (bdry9 (sliceSupp w (mkPlaquette4 ρ b hρb)) (delta9 b))
        (bdry9 (sliceSupp w (mkPlaquette4 ρ c hρc)) (delta9 c)) := by
  let p₁ := mkPlaquette4 ρ a hρa; let p₂ := mkPlaquette4 ρ b hρb; let p₃ := mkPlaquette4 ρ c hρc
  have hne : ∀ {x y : Fin 4} {hx : ρ ≠ x} {hy : ρ ≠ y}, x ≠ y →
      mkPlaquette4 ρ x hx ≠ mkPlaquette4 ρ y hy := fun hxy h ↦ hxy (by
    simpa only [otherDir4_mkPlaquette4] using congrArg (fun q ↦ otherDir4 q ρ) h)
  have huniv_er : ({a, b, c} : Finset (Fin 4)) = Finset.univ.erase ρ := by
    rw [← Finset.eq_univ_of_card ({ρ, a, b, c} : Finset (Fin 4)) (by
      rw [Finset.card_insert_of_notMem (by simp [hρa, hρb, hρc]),
        Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc,
        Fintype.card_fin]), Finset.erase_insert (by simp [hρa, hρb, hρc])]
  have hfilt : (Finset.univ.filter fun q : Plaquette4 ↦ ρ = q.1.1 ∨ ρ = q.1.2) =
      {p₁, p₂, p₃} := by
    ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨fun hq ↦ ?_, by rintro (rfl | rfl | rfl) <;> exact mkPlaquette4_touch _ _ _⟩
    have ho : otherDir4 q ρ ∈ ({a, b, c} : Finset (Fin 4)) := by
      rw [huniv_er, Finset.mem_erase]; exact ⟨(otherDir4_ne q ρ hq).symm, Finset.mem_univ _⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at ho
    rcases ho with ho | ho | ho <;> [left; (right; left); (right; right)] <;>
      · rw [← mkPlaquette4_self q ρ hq]; congr 1
  ext v; have hz : (toric4ZMod9.hX *ᵥ w) (ρ, v) = 0 := congrFun hw (ρ, v)
  rw [mulVec_hX_eq_sum_bdry9, ← Finset.sum_filter, hfilt,
    Finset.sum_insert (by simp [p₁, p₂, p₃, hne hab, hne hac]),
    Finset.sum_insert (by simp [p₂, p₃, hne hbc]), Finset.sum_singleton,
    otherDir4_mkPlaquette4, otherDir4_mkPlaquette4, otherDir4_mkPlaquette4] at hz
  rw [Finset.mem_symmDiff]
  by_cases h1 : v ∈ bdry9 (sliceSupp w p₁) (delta9 a) <;>
    by_cases h2 : v ∈ bdry9 (sliceSupp w p₂) (delta9 b) <;>
    by_cases h3 : v ∈ bdry9 (sliceSupp w p₃) (delta9 c) <;>
    (try tauto) <;> (simp only [h1, h2, h3, ↓reduceIte] at hz; exact absurd hz (by decide))

/-- If two of the three incident plaquette slices at `ρ` are empty, the third has empty boundary. -/
lemma bdry9_eq_empty_of_two_empty {w : Plaquette4 × ZMod 9 → ZMod 2}
    (hw : toric4ZMod9.hX *ᵥ w = 0) {ρ a b c : Fin 4}
    (hρa : ρ ≠ a) (hρb : ρ ≠ b) (hρc : ρ ≠ c) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hb : (sliceSupp w (mkPlaquette4 ρ b hρb)).card = 0)
    (hc : (sliceSupp w (mkPlaquette4 ρ c hρc)).card = 0) :
    bdry9 (sliceSupp w (mkPlaquette4 ρ a hρa)) (delta9 a) = ∅ := by
  rw [bdry9_symmDiff_of_three hw hρa hρb hρc hab hac hbc,
    Finset.card_eq_zero.mp hb, Finset.card_eq_zero.mp hc]; simp [bdry9]

/-- If one of the three incident plaquette slices at `ρ` is empty, the other two share boundary. -/
lemma bdry9_eq_of_third_empty {w : Plaquette4 × ZMod 9 → ZMod 2}
    (hw : toric4ZMod9.hX *ᵥ w = 0) {ρ a b c : Fin 4}
    (hρa : ρ ≠ a) (hρb : ρ ≠ b) (hρc : ρ ≠ c) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hc : (sliceSupp w (mkPlaquette4 ρ c hρc)).card = 0) :
    bdry9 (sliceSupp w (mkPlaquette4 ρ a hρa)) (delta9 a) =
      bdry9 (sliceSupp w (mkPlaquette4 ρ b hρb)) (delta9 b) := by
  rw [bdry9_symmDiff_of_three hw hρa hρb hρc hab hac hbc, Finset.card_eq_zero.mp hc]; simp [bdry9]

/-- Upper bound on one incident slice boundary in terms of the other two slice cardinalities. -/
lemma bdry9_card_le_of_three {w : Plaquette4 × ZMod 9 → ZMod 2}
    (hw : toric4ZMod9.hX *ᵥ w = 0) {ρ a b c : Fin 4}
    (hρa : ρ ≠ a) (hρb : ρ ≠ b) (hρc : ρ ≠ c) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (bdry9 (sliceSupp w (mkPlaquette4 ρ a hρa)) (delta9 a)).card ≤
      2 * ((sliceSupp w (mkPlaquette4 ρ b hρb)).card +
        (sliceSupp w (mkPlaquette4 ρ c hρc)).card) := by
  have h1 := Finset.card_le_card
    ((bdry9_symmDiff_of_three hw hρa hρb hρc hab hac hbc).symm ▸ symmDiff_le_sup)
  have h2 := Finset.card_union_le (bdry9 (sliceSupp w (mkPlaquette4 ρ b hρb)) (delta9 b))
    (bdry9 (sliceSupp w (mkPlaquette4 ρ c hρc)) (delta9 c))
  have := card_bdry9_le_two_mul (sliceSupp w (mkPlaquette4 ρ b hρb)) (delta9 b)
  have := card_bdry9_le_two_mul (sliceSupp w (mkPlaquette4 ρ c hρc)) (delta9 c); omega

/-- Expansion of a sum over `Plaquette4` along four distinct directions `μ₀, ν₀, α, β`. -/
lemma sum_plaquette4_six {μ₀ ν₀ α β : Fin 4}
    (hμν : μ₀ ≠ ν₀) (hμα : μ₀ ≠ α) (hμβ : μ₀ ≠ β)
    (hνα : ν₀ ≠ α) (hνβ : ν₀ ≠ β) (hαβ : α ≠ β) (f : Plaquette4 → ℕ) :
    ∑ q : Plaquette4, f q =
      f (mkPlaquette4 μ₀ ν₀ hμν) + f (mkPlaquette4 μ₀ α hμα) + f (mkPlaquette4 μ₀ β hμβ) +
      f (mkPlaquette4 ν₀ α hνα) + f (mkPlaquette4 ν₀ β hνβ) + f (mkPlaquette4 α β hαβ) := by
  let g : Fin 6 → Plaquette4 := fun
    | 0 => mkPlaquette4 μ₀ ν₀ hμν | 1 => mkPlaquette4 μ₀ α hμα
    | 2 => mkPlaquette4 μ₀ β hμβ | 3 => mkPlaquette4 ν₀ α hνα
    | 4 => mkPlaquette4 ν₀ β hνβ | 5 => mkPlaquette4 α β hαβ
  have hmk : ∀ {a b c d : Fin 4} {hab : a ≠ b} {hcd : c ≠ d},
      mkPlaquette4 a b hab = mkPlaquette4 c d hcd → (a = c ∧ b = d) ∨ (a = d ∧ b = c) :=
    fun {a b c d hab _} h ↦ by
      have hc := congrArg (fun p : Plaquette4 ↦ ({p.1.1, p.1.2} : Finset (Fin 4))) h
      simp only [mkPlaquette4_dirs] at hc
      have ha : a ∈ ({c, d} : Finset (Fin 4)) := hc ▸ Finset.mem_insert_self a _
      have hb : b ∈ ({c, d} : Finset (Fin 4)) := hc ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
        first | exact absurd rfl hab | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
  have hg_inj : Function.Injective g := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | rfl |
      (dsimp only [g] at hij; have h := hmk hij; clear hij g
       rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all)
  rw [← Equiv.sum_comp (Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr
    ⟨hg_inj, by rw [Fintype.card_fin, card_plaquette4]⟩)) f, Fin.sum_univ_six]; rfl

/-- Picks the remaining two distinct coordinate directions orthogonal to `μ ≠ ν` in `Fin 4`. -/
lemma other_two_fin4 (μ ν : Fin 4) (hμν : μ ≠ ν) :
    ∃ α β : Fin 4, α ≠ β ∧ μ ≠ α ∧ μ ≠ β ∧ ν ≠ α ∧ ν ≠ β := by
  fin_cases μ <;> fin_cases ν <;> revert hμν <;> decide

end SliceAndPlaquette

end Papers.arxiv_2307_06241

end
