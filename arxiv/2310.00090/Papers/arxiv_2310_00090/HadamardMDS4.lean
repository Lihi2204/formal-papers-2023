module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Susanta Samanta, "On the Counting of
   Involutory MDS Matrices", arXiv:2310.00090 (v4), https://arxiv.org/abs/2310.00090, DOI:
   https://doi.org/10.1007/s12095-024-00756-5. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_00090.Defs
public import Papers.arxiv_2310_00090.SubmatrixCharacterization
public import Mathlib.FieldTheory.Finite.Basic

import Mathlib.Algebra.CharP.Two
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Enumeration of 4×4 Hadamard MDS and Involutory Hadamard MDS Matrices

This module formalizes Section 3 (`\label{Sec:4Hadamard_MDS}`) and Figure 1 (`Count.png`) of
Susanta Samanta, *On the Counting of Involutory MDS Matrices* (`arXiv:2310.00090v4`), over finite
fields of characteristic `2` under standard Lean axioms:

* **Lemma 4** (`isMDSMatrix_ffHadamard4_iff`, `\label{Lemma_Hadamard_MDS}`): algebraic
  characterization of when a `4 × 4` Finite Field Hadamard matrix `ffHadamard ![a, b, c, d]` over
  a field of characteristic `2` is an MDS matrix, obtained from its `1 × 1`, `2 × 2`, `3 × 3`, and
  `4 × 4` submatrix determinants (`\label{Eqn_Factor_minors}`).
* **Theorem 2** (`card_ffHadamard4_isMDSMatrix`, `\label{Th_Hadamard_MDS_Counting}`): exact count
  `(2 ^ r - 1) * (2 ^ r - 2) * (2 ^ r - 4) * (2 ^ r - 7)` of `4 × 4` Hadamard MDS matrices over
  `F` of cardinality `2 ^ r` (`1 ≤ r`), following the case split in Figure 1 on the roots of
  `x ^ 3 = 1` in `F`.
* **Theorem 3** (`card_ffHadamard4_isInvolutory_isMDSMatrix`,
  `\label{Thm_Inv_Hadamard_MDS_Counting}`): exact count `(2 ^ r - 2) * (2 ^ r - 4) * (2 ^ r - 7)`
  of `4 × 4` involutory Hadamard MDS matrices via nonzero scalar multiplication.
* **Corollary 2** (`card_ffHadamard4_not_isInvolutory_isMDSMatrix`): exact count
  `(2 ^ r - 2) ^ 2 * (2 ^ r - 4) * (2 ^ r - 7)` of `4 × 4` non-involutory Hadamard MDS matrices.
* **Table 1** (`table1_hadamard_counts_r3` .. `table1_hadamard_counts_r8`,
  `\label{Table_Hadamard_count}`): exact numerical evaluations for `r = 3, 4, 5, 6, 7, 8`.

## Main declarations

* `Papers.«arxiv-2310.00090».isMDSMatrix_ffHadamard4_iff`: Lemma 4.
* `Papers.«arxiv-2310.00090».card_ffHadamard4_isMDSMatrix`: Theorem 2.
* `Papers.«arxiv-2310.00090».card_ffHadamard4_isInvolutory_isMDSMatrix`: Theorem 3.
* `Papers.«arxiv-2310.00090».card_ffHadamard4_not_isInvolutory_isMDSMatrix`: Corollary 2.
* `Papers.«arxiv-2310.00090».table1_hadamard_counts_r3` ..
  `Papers.«arxiv-2310.00090».table1_hadamard_counts_r8`: Table 1.

## Source correspondence

* `IMDS.tex` (`arXiv:2310.00090v4`), Section 3
  (`\label{Sec:4Hadamard_MDS}`): Lemma 4 (`\label{Lemma_Hadamard_MDS}`), Equation
  (`\label{Eqn_Factor_minors}`), Theorem 2 (`\label{Th_Hadamard_MDS_Counting}`), Figure 1
  (`\label{Figure_choices_d}`, `Count.png`), Theorem 3 (`\label{Thm_Inv_Hadamard_MDS_Counting}`),
  Corollary 2, Table 1 (`\label{Table_Hadamard_count}`).
-/

@[expose] public section

open Matrix Finset
open scoped Matrix

namespace Papers.arxiv_2310_00090

/-! ### Characteristic-2 algebraic helpers -/

section CharTwoHelpers

private lemma charTwo_sq_eq_sq_iff {F : Type*} [Field F] [CharP F 2] (x y : F) :
    x ^ 2 = y ^ 2 ↔ x = y := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  have h0 : (x + y) ^ 2 = 0 := by
    rw [add_pow_two, CharTwo.two_eq_zero (R := F)]; simp [h, CharTwo.add_self_eq_zero]
  exact CharTwo.add_eq_zero.mp (sq_eq_zero_iff.mp h0)

private lemma charTwo_add_pow_two {R : Type*} [CommRing R] [CharP R 2] (x y : R) :
    (x + y) ^ 2 = x ^ 2 + y ^ 2 := by
  rw [add_pow_two, CharTwo.two_eq_zero (R := R)]; ring

private lemma charTwo_cube_add_one {R : Type*} [CommRing R] [CharP R 2] (x : R) :
    (x + 1) * (x ^ 2 + x + 1) = x ^ 3 + 1 := by
  have h1 : (x + 1) * (x ^ 2 + x + 1) = (x ^ 3 + 1) + (x + x) + (x ^ 2 + x ^ 2) := by ring
  rw [h1, CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero]; ring

end CharTwoHelpers

/-! ### Lemma 4: MDS characterization of 4×4 Finite Field Hadamard matrices -/

section Lemma4

private lemma strictMono_fin1_fin4 (f : Fin 1 → Fin 4) :
    f = ![0] ∨ f = ![1] ∨ f = ![2] ∨ f = ![3] := by
  rcases h0 : f 0 with ⟨a, ha⟩
  interval_cases a
  · left; ext i; fin_cases i; simp [h0]
  · right; left; ext i; fin_cases i; simp [h0]
  · right; right; left; ext i; fin_cases i; simp [h0]
  · right; right; right; ext i; fin_cases i; simp [h0]

private lemma strictMono_fin2_fin4 {f : Fin 2 → Fin 4} (hf : StrictMono f) :
    f = ![0, 1] ∨ f = ![0, 2] ∨ f = ![0, 3] ∨ f = ![1, 2] ∨ f = ![1, 3] ∨ f = ![2, 3] := by
  have h01 : (f 0).1 < (f 1).1 := hf (by decide : (0 : Fin 2) < 1)
  rcases h0 : f 0 with ⟨a, ha⟩
  rcases h1 : f 1 with ⟨b, hb⟩
  rw [h0, h1] at h01
  dsimp only at h01
  interval_cases a <;> interval_cases b <;> first
    | omega
    | (left; funext i; fin_cases i; exact h0.trans rfl; exact h1.trans rfl)
    | (right; left; funext i; fin_cases i; exact h0.trans rfl; exact h1.trans rfl)
    | (right; right; left; funext i; fin_cases i; exact h0.trans rfl; exact h1.trans rfl)
    | (right; right; right; left; funext i; fin_cases i; exact h0.trans rfl; exact h1.trans rfl)
    | (right; right; right; right; left; funext i; fin_cases i;
        exact h0.trans rfl; exact h1.trans rfl)
    | (right; right; right; right; right; funext i; fin_cases i;
        exact h0.trans rfl; exact h1.trans rfl)

private lemma strictMono_fin3_fin4 {f : Fin 3 → Fin 4} (hf : StrictMono f) :
    f = ![0, 1, 2] ∨ f = ![0, 1, 3] ∨ f = ![0, 2, 3] ∨ f = ![1, 2, 3] := by
  have h01 : (f 0).1 < (f 1).1 := hf (by decide : (0 : Fin 3) < 1)
  have h12 : (f 1).1 < (f 2).1 := hf (by decide : (1 : Fin 3) < 2)
  rcases h0 : f 0 with ⟨a, ha⟩
  rcases h1 : f 1 with ⟨b, hb⟩
  rcases h2 : f 2 with ⟨c, hc⟩
  rw [h0, h1] at h01
  rw [h1, h2] at h12
  dsimp only at h01 h12
  interval_cases a <;> interval_cases b <;> interval_cases c <;> first
    | omega
    | (left; funext i; fin_cases i; exact h0.trans rfl; exact h1.trans rfl; exact h2.trans rfl)
    | (right; left; funext i; fin_cases i;
        exact h0.trans rfl; exact h1.trans rfl; exact h2.trans rfl)
    | (right; right; left; funext i; fin_cases i;
        exact h0.trans rfl; exact h1.trans rfl; exact h2.trans rfl)
    | (right; right; right; funext i; fin_cases i;
        exact h0.trans rfl; exact h1.trans rfl; exact h2.trans rfl)

private lemma strictMono_fin4_fin4 {f : Fin 4 → Fin 4} (hf : StrictMono f) :
    f = ![0, 1, 2, 3] := by
  have h01 : (f 0).1 < (f 1).1 := hf (by decide : (0 : Fin 4) < 1)
  have h12 : (f 1).1 < (f 2).1 := hf (by decide : (1 : Fin 4) < 2)
  have h23 : (f 2).1 < (f 3).1 := hf (by decide : (2 : Fin 4) < 3)
  rcases h0 : f 0 with ⟨a, ha⟩
  rcases h1 : f 1 with ⟨b, hb⟩
  rcases h2 : f 2 with ⟨c, hc⟩
  rcases h3 : f 3 with ⟨d, hd⟩
  rw [h0, h1] at h01
  rw [h1, h2] at h12
  rw [h2, h3] at h23
  dsimp only at h01 h12 h23
  obtain ⟨rfl, rfl, rfl, rfl⟩ : a = 0 ∧ b = 1 ∧ c = 2 ∧ d = 3 := by omega
  funext i; fin_cases i
  · exact h0.trans rfl
  · exact h1.trans rfl
  · exact h2.trans rfl
  · exact h3.trans rfl

private lemma exists_perm_strictMono {k n : ℕ} (f : Fin k → Fin n) (hf : Function.Injective f) :
    ∃ σ : Equiv.Perm (Fin k), StrictMono (f ∘ σ) := by
  let s : Finset (Fin n) := Finset.univ.image f
  have hcard : s.card = k := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_fin]
  let e : Fin k ≃o s := s.orderIsoOfFin hcard
  have hmem : ∀ x : Fin n, x ∈ s ↔ x ∈ Set.range f := by
    intro x
    simp [s]
  let σ : Equiv.Perm (Fin k) :=
    (e.toEquiv.trans (Equiv.subtypeEquivRight hmem)).trans (Equiv.ofInjective f hf).symm
  refine ⟨σ, ?_⟩
  have hcomp : f ∘ σ = fun i ↦ (e i).1 := by
    ext i : 1
    exact congrArg Subtype.val
      ((Equiv.ofInjective f hf).apply_symm_apply ((Equiv.subtypeEquivRight hmem) (e i)))
  rw [hcomp]
  intro i j hij
  exact e.strictMono hij

private lemma forall_injective_submatrix_isUnit_iff_strictMono {F : Type*} [Field F] {n g : ℕ}
    (M : Matrix (Fin n) (Fin n) F) :
    (∀ r c : Fin g → Fin n, Function.Injective r → Function.Injective c →
      IsUnit (M.submatrix r c)) ↔
    (∀ r c : Fin g → Fin n, StrictMono r → StrictMono c → IsUnit (M.submatrix r c)) := by
  constructor
  · intro h r c hr hc
    exact h r c hr.injective hc.injective
  · intro h r c hr hc
    obtain ⟨er, hsr⟩ := exists_perm_strictMono r hr
    obtain ⟨ec, hsc⟩ := exists_perm_strictMono c hc
    have hu := h (r ∘ er) (c ∘ ec) hsr hsc
    rw [Matrix.isUnit_iff_isUnit_det] at hu ⊢
    have hsub : M.submatrix (r ∘ er) (c ∘ ec) =
        ((M.submatrix r c).submatrix id ec).submatrix er id := by
      ext i j; rfl
    rw [hsub, Matrix.det_permute er, ← Matrix.det_transpose, Matrix.transpose_submatrix,
      Matrix.det_permute ec, Matrix.det_transpose] at hu
    rcases (Equiv.Perm.sign er).isUnit.map (Int.castRingHom F) with ⟨u1, hu1⟩
    rcases (Equiv.Perm.sign ec).isUnit.map (Int.castRingHom F) with ⟨u2, hu2⟩
    simp only [Int.coe_castRingHom] at hu1 hu2
    rw [← hu1, ← hu2, Units.isUnit_units_mul, Units.isUnit_units_mul] at hu
    exact hu

private lemma ffHadamard4_apply {α : Type*} (a b c d : α) (i j : Fin 4) :
    ffHadamard (m := 2) ![a, b, c, d] i j =
      ![a, b, c, d] ⟨i.1 ^^^ j.1, xor_lt_two_pow 2 i.1 j.1 i.2 j.2⟩ :=
  ffHadamard_apply_xor (m := 2) ![a, b, c, d] i j

private lemma ffHadamard4_entries {α : Type*} (a b c d : α) :
    (ffHadamard (m := 2) ![a, b, c, d] 0 0 = a ∧ ffHadamard (m := 2) ![a, b, c, d] 0 1 = b ∧
      ffHadamard (m := 2) ![a, b, c, d] 0 2 = c ∧ ffHadamard (m := 2) ![a, b, c, d] 0 3 = d) ∧
    (ffHadamard (m := 2) ![a, b, c, d] 1 0 = b ∧ ffHadamard (m := 2) ![a, b, c, d] 1 1 = a ∧
      ffHadamard (m := 2) ![a, b, c, d] 1 2 = d ∧ ffHadamard (m := 2) ![a, b, c, d] 1 3 = c) ∧
    (ffHadamard (m := 2) ![a, b, c, d] 2 0 = c ∧ ffHadamard (m := 2) ![a, b, c, d] 2 1 = d ∧
      ffHadamard (m := 2) ![a, b, c, d] 2 2 = a ∧ ffHadamard (m := 2) ![a, b, c, d] 2 3 = b) ∧
    (ffHadamard (m := 2) ![a, b, c, d] 3 0 = d ∧ ffHadamard (m := 2) ![a, b, c, d] 3 1 = c ∧
      ffHadamard (m := 2) ![a, b, c, d] 3 2 = b ∧ ffHadamard (m := 2) ![a, b, c, d] 3 3 = a) :=
  ⟨⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩⟩

private lemma ffHadamard4_det_submatrix_two {F : Type*} [Field F] [CharP F 2] (a b c d : F)
    {r c' : Fin 2 → Fin 4} (hr : StrictMono r) (hc : StrictMono c') :
    ((ffHadamard (m := 2) ![a, b, c, d]).submatrix r c').det ∈
      ({(a + b) ^ 2, (a + c) ^ 2, (a + d) ^ 2, (b + c) ^ 2, (b + d) ^ 2, (c + d) ^ 2,
        b * c + a * d, a * c + b * d, a * b + c * d} : Set F) := by
  have hsub : ∀ x y : F, x - y = x + y := CharTwo.sub_eq_add
  obtain ⟨hr0, hr1, hr2, hr3⟩ := ffHadamard4_entries a b c d
  rcases strictMono_fin2_fin4 hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases strictMono_fin2_fin4 hc with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Matrix.det_fin_two, Matrix.submatrix_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one,
      hr0.1, hr0.2.1, hr0.2.2.1, hr0.2.2.2, hr1.1, hr1.2.1, hr1.2.2.1, hr1.2.2.2,
      hr2.1, hr2.2.1, hr2.2.2.1, hr2.2.2.2, hr3.1, hr3.2.1, hr3.2.2.1, hr3.2.2.2,
      hsub, Set.mem_insert_iff, Set.mem_singleton_iff] <;>
    simp only [charTwo_add_pow_two] <;>
    ring_nf <;>
    simp only [true_or, or_true]

private lemma ffHadamard4_det_submatrix_three {F : Type*} [Field F] [CharP F 2] (a b c d : F)
    {r c' : Fin 3 → Fin 4} (hr : StrictMono r) (hc : StrictMono c') :
    ((ffHadamard (m := 2) ![a, b, c, d]).submatrix r c').det ∈
      ({a * (a + b + c + d) ^ 2, b * (a + b + c + d) ^ 2,
        c * (a + b + c + d) ^ 2, d * (a + b + c + d) ^ 2} : Set F) := by
  have hsub : ∀ x y : F, x - y = x + y := CharTwo.sub_eq_add
  have hsq : (a + b + c + d) ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 := by
    rw [charTwo_add_pow_two, charTwo_add_pow_two, charTwo_add_pow_two]
  obtain ⟨hr0, hr1, hr2, hr3⟩ := ffHadamard4_entries a b c d
  rcases strictMono_fin3_fin4 hr with rfl | rfl | rfl | rfl <;>
    rcases strictMono_fin3_fin4 hc with rfl | rfl | rfl | rfl <;>
    simp only [Matrix.det_fin_three, Matrix.submatrix_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons,
      hr0.1, hr0.2.1, hr0.2.2.1, hr0.2.2.2, hr1.1, hr1.2.1, hr1.2.2.1, hr1.2.2.2,
      hr2.1, hr2.2.1, hr2.2.2.1, hr2.2.2.2, hr3.1, hr3.2.1, hr3.2.2.1, hr3.2.2.2,
      hsub, hsq, Set.mem_insert_iff, Set.mem_singleton_iff] <;>
    ring_nf <;>
    simp only [CharTwo.two_eq_zero (R := F), mul_zero, zero_add, add_zero, true_or, or_true]

private lemma ffHadamard4_det {F : Type*} [Field F] [CharP F 2] (a b c d : F) :
    (ffHadamard (m := 2) ![a, b, c, d]).det = (a + b + c + d) ^ 4 := by
  let M := ffHadamard (m := 2) ![a, b, c, d]
  have hsum : (∑ i : Fin (2 ^ 2), (![a, b, c, d] : Fin (2 ^ 2) → F) i) = a + b + c + d := by
    simp [Fin.sum_univ_four, add_assoc]
  have hsqM : M * M = ((a + b + c + d) ^ 2) • (1 : Matrix (Fin 4) (Fin 4) F) := by
    rw [ffHadamard_sq, hsum]
  have hdet_sq : M.det ^ 2 = ((a + b + c + d) ^ 4) ^ 2 := by
    rw [sq, ← Matrix.det_mul, hsqM, Matrix.det_smul, Matrix.det_one, mul_one,
      Fintype.card_fin]
    ring
  exact (charTwo_sq_eq_sq_iff M.det ((a + b + c + d) ^ 4)).mp hdet_sq

/-- **Lemma 4 (`\label{Lemma_Hadamard_MDS}`)**: Over a field of characteristic `2`, the `4 × 4`
Finite Field Hadamard matrix `ffHadamard ![a, b, c, d]` is an MDS matrix if and only if
`a, b, c, d` are nonzero and pairwise distinct and `d` is distinct from `a⁻¹ * b * c`,
`a * b⁻¹ * c`, `a * b * c⁻¹`, and `a + b + c`. -/
theorem isMDSMatrix_ffHadamard4_iff {F : Type*} [Field F] [DecidableEq F] [CharP F 2]
    (a b c d : F) :
    IsMDSMatrix (ffHadamard (m := 2) ![a, b, c, d]) ↔
      (a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0) ∧
        (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) ∧
        d ≠ a⁻¹ * b * c ∧ d ≠ a * b⁻¹ * c ∧ d ≠ a * b * c⁻¹ ∧ d ≠ a + b + c := by
  let M : Matrix (Fin 4) (Fin 4) F := ffHadamard (m := 2) ![a, b, c, d]
  rw [isMDSMatrix_iff_forall_submatrix_isUnit (by omega : 1 ≤ 4) M]
  simp_rw [forall_injective_submatrix_isUnit_iff_strictMono M, Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero]
  have hne_add : ∀ x y : F, x + y ≠ 0 ↔ x ≠ y := fun x y ↦ not_congr CharTwo.add_eq_zero
  obtain ⟨hr0, hr1, hr2, hr3⟩ := ffHadamard4_entries a b c d
  constructor
  · intro h
    have h1 := fun r c' ↦ h 1 (by omega) (by omega) r c'
      (fun i j hij ↦ by fin_cases i; fin_cases j; simp at hij)
      (fun i j hij ↦ by fin_cases i; fin_cases j; simp at hij)
    have ha : a ≠ 0 := by have hm := h1 ![0] ![0]; rw [Matrix.det_fin_one] at hm; exact hm
    have hb : b ≠ 0 := by have hm := h1 ![0] ![1]; rw [Matrix.det_fin_one] at hm; exact hm
    have hc : c ≠ 0 := by have hm := h1 ![0] ![2]; rw [Matrix.det_fin_one] at hm; exact hm
    have hd : d ≠ 0 := by have hm := h1 ![0] ![3]; rw [Matrix.det_fin_one] at hm; exact hm
    have h2 := h 2 (by omega) (by omega)
    have hdiag2 : ∀ r c' : Fin 2 → Fin 4, StrictMono r → StrictMono c' →
        (M.submatrix r c').det ≠ 0 := h2
    have hsq_ne : ∀ r c' : Fin 2 → Fin 4, StrictMono r → StrictMono c' → ∀ x y : F,
        (M.submatrix r c').det = (x + y) ^ 2 → x ≠ y := by
      intro r c' hr hc' x y hdet
      have hm := hdiag2 r c' hr hc'
      rw [hdet, ne_eq, sq_eq_zero_iff, CharTwo.add_eq_zero] at hm
      exact hm
    have hab : a ≠ b := hsq_ne ![0, 1] ![0, 1] (by decide) (by decide) a b (by
      simp only [Matrix.det_fin_two, Matrix.submatrix_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, M, hr0.1, hr0.2.1, hr1.1, hr1.2.1,
        CharTwo.sub_eq_add, charTwo_add_pow_two]; ring)
    have hac : a ≠ c := hsq_ne ![0, 2] ![0, 2] (by decide) (by decide) a c (by
      simp only [Matrix.det_fin_two, Matrix.submatrix_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, M, hr0.1, hr0.2.2.1, hr2.1, hr2.2.2.1,
        CharTwo.sub_eq_add, charTwo_add_pow_two]; ring)
    have had : a ≠ d := hsq_ne ![0, 3] ![0, 3] (by decide) (by decide) a d (by
      simp only [Matrix.det_fin_two, Matrix.submatrix_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, M, hr0.1, hr0.2.2.2, hr3.1, hr3.2.2.2,
        CharTwo.sub_eq_add, charTwo_add_pow_two]; ring)
    have hbc : b ≠ c := hsq_ne ![0, 3] ![1, 2] (by decide) (by decide) b c (by
      simp only [Matrix.det_fin_two, Matrix.submatrix_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, M, hr0.2.1, hr0.2.2.1, hr3.2.1, hr3.2.2.1,
        CharTwo.sub_eq_add, charTwo_add_pow_two]; ring)
    have hbd : b ≠ d := hsq_ne ![0, 2] ![1, 3] (by decide) (by decide) b d (by
      simp only [Matrix.det_fin_two, Matrix.submatrix_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, M, hr0.2.1, hr0.2.2.2, hr2.2.1, hr2.2.2.2,
        CharTwo.sub_eq_add, charTwo_add_pow_two]; ring)
    have hcd : c ≠ d := hsq_ne ![2, 3] ![0, 1] (by decide) (by decide) c d (by
      simp only [Matrix.det_fin_two, Matrix.submatrix_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, M, hr2.1, hr2.2.1, hr3.1, hr3.2.1,
        CharTwo.sub_eq_add, charTwo_add_pow_two]; ring)
    have hbcad : b * c + a * d ≠ 0 := by
      have hm := h2 ![0, 1] ![0, 2] (by decide) (by decide)
      simp only [Matrix.det_fin_two, Matrix.submatrix_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, M, hr0.1, hr0.2.2.1, hr1.1, hr1.2.2.1,
        CharTwo.sub_eq_add] at hm
      rwa [mul_comm c b, add_comm] at hm
    have hacbd : a * c + b * d ≠ 0 := by
      have hm := h2 ![0, 1] ![0, 3] (by decide) (by decide)
      simp only [Matrix.det_fin_two, Matrix.submatrix_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, M, hr0.1, hr0.2.2.2, hr1.1, hr1.2.2.2,
        CharTwo.sub_eq_add] at hm
      rwa [mul_comm d b] at hm
    have habcd : a * b + c * d ≠ 0 := by
      have hm := h2 ![0, 2] ![0, 3] (by decide) (by decide)
      simp only [Matrix.det_fin_two, Matrix.submatrix_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, M, hr0.1, hr0.2.2.2, hr2.1, hr2.2.2.2,
        CharTwo.sub_eq_add] at hm
      rwa [mul_comm d c] at hm
    have h4 := h 4 (by omega) (by omega) ![0, 1, 2, 3] ![0, 1, 2, 3] (by decide) (by decide)
    have hsub4 : M.submatrix ![0, 1, 2, 3] ![0, 1, 2, 3] = M := by
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    rw [hsub4, ffHadamard4_det] at h4
    have habcd_sum : a + b + c + d ≠ 0 := (pow_ne_zero_iff (by omega)).mp h4
    refine ⟨⟨ha, hb, hc, hd⟩, ⟨hab, hac, had, hbc, hbd, hcd⟩, ?_, ?_, ?_, ?_⟩
    · intro hd_eq
      apply hbcad
      rw [hd_eq, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ ha, one_mul,
        CharTwo.add_self_eq_zero]
    · intro hd_eq
      apply hacbd
      rw [hd_eq, ← mul_assoc, ← mul_assoc, mul_right_comm b a b⁻¹, mul_inv_cancel₀ hb, one_mul,
        CharTwo.add_self_eq_zero]
    · intro hd_eq
      apply habcd
      rw [hd_eq, mul_comm c _, mul_assoc (a * b) c⁻¹ c, inv_mul_cancel₀ hc, mul_one,
        CharTwo.add_self_eq_zero]
    · intro hd_eq
      apply habcd_sum
      rw [hd_eq, CharTwo.add_self_eq_zero]
  · rintro ⟨⟨ha, hb, hc, hd⟩, ⟨hab, hac, had, hbc, hbd, hcd⟩, hd1, hd2, hd3, hd4⟩
    have h1 : b * c + a * d ≠ 0 := by
      intro h0
      apply hd1
      have heq : a * d = b * c := (CharTwo.add_eq_zero.mp h0).symm
      calc d = a⁻¹ * (a * d) := by rw [← mul_assoc, inv_mul_cancel₀ ha, one_mul]
        _ = a⁻¹ * b * c := by rw [heq, mul_assoc]
    have h2 : a * c + b * d ≠ 0 := by
      intro h0
      apply hd2
      have heq : b * d = a * c := (CharTwo.add_eq_zero.mp h0).symm
      calc d = b⁻¹ * (b * d) := by rw [← mul_assoc, inv_mul_cancel₀ hb, one_mul]
        _ = a * b⁻¹ * c := by rw [heq]; ring
    have h3 : a * b + c * d ≠ 0 := by
      intro h0
      apply hd3
      have heq : c * d = a * b := (CharTwo.add_eq_zero.mp h0).symm
      calc d = c⁻¹ * (c * d) := by rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
        _ = a * b * c⁻¹ := by rw [heq]; ring
    have hsum2 : (a + b + c + d) ^ 2 ≠ 0 :=
      pow_ne_zero 2 ((hne_add (a + b + c) d).mpr hd4.symm)
    intro g hg1 hg4 r c' hr hc'
    have hg_cases : g = 1 ∨ g = 2 ∨ g = 3 ∨ g = 4 := by omega
    rcases hg_cases with rfl | rfl | rfl | rfl
    · rw [Matrix.det_fin_one]
      rcases strictMono_fin1_fin4 r with rfl | rfl | rfl | rfl <;>
        rcases strictMono_fin1_fin4 c' with rfl | rfl | rfl | rfl <;>
        simp [M, ffHadamard4_apply, ha, hb, hc, hd]
    · have hmem := ffHadamard4_det_submatrix_two a b c d hr hc'
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
      rcases hmem with h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 <;> rw [h0]
      · exact pow_ne_zero 2 ((hne_add a b).mpr hab)
      · exact pow_ne_zero 2 ((hne_add a c).mpr hac)
      · exact pow_ne_zero 2 ((hne_add a d).mpr had)
      · exact pow_ne_zero 2 ((hne_add b c).mpr hbc)
      · exact pow_ne_zero 2 ((hne_add b d).mpr hbd)
      · exact pow_ne_zero 2 ((hne_add c d).mpr hcd)
      · exact h1
      · exact h2
      · exact h3
    · have hmem := ffHadamard4_det_submatrix_three a b c d hr hc'
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
      rcases hmem with h0 | h0 | h0 | h0 <;> rw [h0] <;>
        exact mul_ne_zero (by assumption) hsum2
    · rcases strictMono_fin4_fin4 hr with rfl
      rcases strictMono_fin4_fin4 hc' with rfl
      have hsub4 : M.submatrix ![0, 1, 2, 3] ![0, 1, 2, 3] = M := by
        ext i j; fin_cases i <;> fin_cases j <;> rfl
      rw [hsub4, ffHadamard4_det]
      exact pow_ne_zero 4 ((hne_add (a + b + c) d).mpr hd4.symm)

end Lemma4

/-! ### Theorem 2: Counting 4×4 Hadamard MDS matrices over `F_{2^r}` -/

section Theorem2

private def ffHadamard4TupleEquiv (F : Type*) [Field F] [DecidableEq F] :
    {t : F × F × F × F //
      IsMDSMatrix (ffHadamard (m := 2) ![t.1, t.2.1, t.2.2.1, t.2.2.2])} ≃
      {M : Matrix (Fin 4) (Fin 4) F //
        IsMDSMatrix M ∧ ∃ v : Fin 4 → F, M = ffHadamard (m := 2) v} where
  toFun t := ⟨ffHadamard (m := 2) ![t.1.1, t.1.2.1, t.1.2.2.1, t.1.2.2.2], t.2,
    ![t.1.1, t.1.2.1, t.1.2.2.1, t.1.2.2.2], rfl⟩
  invFun M := ⟨(M.1 0 0, M.1 0 1, M.1 0 2, M.1 0 3), by
    rcases M.2 with ⟨hMDS, v, hv⟩
    have hv' : ![M.1 0 0, M.1 0 1, M.1 0 2, M.1 0 3] = v := by
      ext i; rw [hv]; fin_cases i <;> rfl
    rw [hv', ← hv]
    exact hMDS⟩
  left_inv t := by ext <;> simp
  right_inv M := by
    ext1
    dsimp only
    rcases M.2 with ⟨_, v, hv⟩
    rw [hv]
    refine congrArg (ffHadamard (m := 2)) ?_
    ext i; fin_cases i <;> rfl

private lemma sq_bijective_charTwo (F : Type*) [Field F] [Finite F] [CharP F 2] :
    Function.Bijective (fun y : F ↦ y ^ 2) :=
  Finite.injective_iff_bijective.mp fun y₁ y₂ ↦ (charTwo_sq_eq_sq_iff y₁ y₂).mp

private noncomputable def frobeniusSqrt {F : Type*} [Field F] [Fintype F] [CharP F 2]
    (x : F) : F :=
  Function.surjInv (sq_bijective_charTwo F).2 x

private lemma frobeniusSqrt_sq {F : Type*} [Field F] [Fintype F] [CharP F 2] (x : F) :
    frobeniusSqrt x ^ 2 = x :=
  Function.surjInv_eq (sq_bijective_charTwo F).2 x

private lemma frobeniusSqrt_eq_iff {F : Type*} [Field F] [Fintype F] [CharP F 2] (y x : F) :
    frobeniusSqrt x = y ↔ x = y ^ 2 := by
  constructor
  · rintro rfl; exact (frobeniusSqrt_sq x).symm
  · rintro rfl; exact (charTwo_sq_eq_sq_iff _ _).mp (frobeniusSqrt_sq (y ^ 2))

private def excludedFourthSet {F : Type*} [Field F] [DecidableEq F] (a b c : F) : Finset F :=
  {0, a, b, c, a⁻¹ * b * c, a * b⁻¹ * c, a * b * c⁻¹, a + b + c}

private noncomputable def criticalThirdSet {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    [CharP F 2] (a b : F) : Finset F :=
  {a ^ 2 * b⁻¹, b ^ 2 * a⁻¹, a + b, frobeniusSqrt (a * b)}

private lemma mem_criticalThirdSet_iff {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    [CharP F 2] {a b c : F} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    c ∈ criticalThirdSet a b ↔
      a⁻¹ * b * c = a ∨ a * b⁻¹ * c = b ∨ a * b * c⁻¹ = c ∨ a + b + c = 0 := by
  simp only [criticalThirdSet, mem_insert, mem_singleton]
  have h1 : c = a ^ 2 * b⁻¹ ↔ a⁻¹ * b * c = a := by
    constructor
    · rintro rfl; field_simp [ha, hb]
    · intro h; calc c = a * b⁻¹ * (a⁻¹ * b * c) := by field_simp [ha, hb]
        _ = a ^ 2 * b⁻¹ := by rw [h]; ring
  have h2 : c = b ^ 2 * a⁻¹ ↔ a * b⁻¹ * c = b := by
    constructor
    · rintro rfl; field_simp [ha, hb]
    · intro h; calc c = a⁻¹ * b * (a * b⁻¹ * c) := by field_simp [ha, hb]
        _ = b ^ 2 * a⁻¹ := by rw [h]; ring
  have h3 : c = a + b ↔ a + b + c = 0 := by
    constructor
    · rintro rfl; exact CharTwo.add_self_eq_zero (a + b)
    · intro h; exact (CharTwo.add_eq_zero.mp h).symm
  have h4 : c = frobeniusSqrt (a * b) ↔ a * b * c⁻¹ = c := by
    rw [eq_comm, frobeniusSqrt_eq_iff]
    constructor
    · intro h; rw [h, sq, mul_assoc, mul_inv_cancel₀ hc, mul_one]
    · intro h; calc a * b = (a * b * c⁻¹) * c := by rw [mul_assoc, inv_mul_cancel₀ hc, mul_one]
        _ = c ^ 2 := by rw [h, sq]
  rw [h1, h2, h3, h4]
  tauto

private lemma criticalThirdSet_subset_sdiff {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    [CharP F 2] {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
    criticalThirdSet a b ⊆ (univ \ {0, a, b} : Finset F) := by
  intro c hc
  simp only [criticalThirdSet, mem_insert, mem_singleton] at hc
  simp only [mem_sdiff, mem_univ, mem_insert, mem_singleton, true_and, not_or]
  rcases hc with rfl | rfl | rfl | rfl
  · refine ⟨mul_ne_zero (pow_ne_zero 2 ha) (inv_ne_zero hb), ?_, ?_⟩
    · intro h
      have h1 : a * b⁻¹ = 1 := mul_left_cancel₀ ha (by simpa [sq, mul_assoc] using h)
      exact hab ((mul_inv_eq_one₀ hb).mp h1)
    · intro h
      have hsq : a ^ 2 = b ^ 2 := by
        calc a ^ 2 = (a ^ 2 * b⁻¹) * b := by rw [mul_assoc, inv_mul_cancel₀ hb, mul_one]
          _ = b ^ 2 := by rw [h, sq]
      exact hab ((charTwo_sq_eq_sq_iff a b).mp hsq)
  · refine ⟨mul_ne_zero (pow_ne_zero 2 hb) (inv_ne_zero ha), ?_, ?_⟩
    · intro h
      have hsq : b ^ 2 = a ^ 2 := by
        calc b ^ 2 = (b ^ 2 * a⁻¹) * a := by rw [mul_assoc, inv_mul_cancel₀ ha, mul_one]
          _ = a ^ 2 := by rw [h, sq]
      exact hab ((charTwo_sq_eq_sq_iff a b).mp hsq.symm)
    · intro h
      have h1 : b * a⁻¹ = 1 := mul_left_cancel₀ hb (by simpa [sq, mul_assoc] using h)
      exact hab ((mul_inv_eq_one₀ ha).mp h1).symm
  · refine ⟨CharTwo.add_eq_zero.not.mpr hab, ?_, ?_⟩
    · intro h; exact hb (by simpa using congrArg (a + ·) h)
    · intro h; exact ha (by simpa [add_comm] using congrArg (· + b) h)
  · set α := frobeniusSqrt (a * b)
    have hα2 : α ^ 2 = a * b := frobeniusSqrt_sq (a * b)
    refine ⟨?_, ?_, ?_⟩
    · intro h0; rw [h0, zero_pow (by omega)] at hα2; exact mul_ne_zero ha hb hα2.symm
    · intro h; rw [h, sq] at hα2; exact hab (mul_left_cancel₀ ha hα2)
    · intro h; rw [h, sq] at hα2; exact hab (mul_right_cancel₀ hb hα2.symm)

private lemma quad_rel_iff_cube_eq_one {F : Type*} [Field F] [CharP F 2]
    {a b : F} (ha : a ≠ 0) (hab : a ≠ b) :
    a ^ 2 + a * b + b ^ 2 = 0 ↔ (b * a⁻¹) ^ 3 = 1 := by
  have hx1 : b * a⁻¹ ≠ 1 := fun h ↦ hab ((mul_inv_eq_one₀ ha).mp h).symm
  have hscale : a ^ 2 + a * b + b ^ 2 = a ^ 2 * ((b * a⁻¹) ^ 2 + b * a⁻¹ + 1) := by
    field_simp [ha]; ring
  constructor
  · intro hrel
    rw [hscale] at hrel
    have hq : (b * a⁻¹) ^ 2 + b * a⁻¹ + 1 = 0 :=
      (mul_eq_zero.mp hrel).resolve_left (pow_ne_zero 2 ha)
    have hfac := charTwo_cube_add_one (b * a⁻¹)
    rw [hq, mul_zero] at hfac
    exact CharTwo.add_eq_zero.mp hfac.symm
  · intro hcube
    have hfac := charTwo_cube_add_one (b * a⁻¹)
    rw [hcube, CharTwo.add_self_eq_zero] at hfac
    have hq : (b * a⁻¹) ^ 2 + b * a⁻¹ + 1 = 0 :=
      (mul_eq_zero.mp hfac).resolve_left (CharTwo.add_eq_zero.not.mpr hx1)
    rw [hscale, hq, mul_zero]

private lemma criticalThirdSet_eq_singleton_of_cube_eq_one {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] [CharP F 2] {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b)
    (hcube : (b * a⁻¹) ^ 3 = 1) :
    criticalThirdSet a b = {a + b} := by
  have hrel := (quad_rel_iff_cube_eq_one ha hab).mpr hcube
  have hc1 : a ^ 2 * b⁻¹ = a + b := by
    apply mul_right_cancel₀ hb
    have h0 : a ^ 2 + (a + b) * b = 0 := by
      calc a ^ 2 + (a + b) * b = a ^ 2 + a * b + b ^ 2 := by ring
        _ = 0 := hrel
    calc a ^ 2 * b⁻¹ * b = a ^ 2 := by rw [mul_assoc, inv_mul_cancel₀ hb, mul_one]
      _ = (a + b) * b := CharTwo.add_eq_zero.mp h0
  have hc2 : b ^ 2 * a⁻¹ = a + b := by
    apply mul_right_cancel₀ ha
    have h0 : b ^ 2 + (a + b) * a = 0 := by
      calc b ^ 2 + (a + b) * a = a ^ 2 + a * b + b ^ 2 := by ring
        _ = 0 := hrel
    calc b ^ 2 * a⁻¹ * a = b ^ 2 := by rw [mul_assoc, inv_mul_cancel₀ ha, mul_one]
      _ = (a + b) * a := CharTwo.add_eq_zero.mp h0
  have hc4 : frobeniusSqrt (a * b) = a + b := by
    rw [frobeniusSqrt_eq_iff, charTwo_add_pow_two]
    have h0 : a * b + (a ^ 2 + b ^ 2) = 0 := by
      calc a * b + (a ^ 2 + b ^ 2) = a ^ 2 + a * b + b ^ 2 := by ring
        _ = 0 := hrel
    exact CharTwo.add_eq_zero.mp h0
  simp only [criticalThirdSet, hc1, hc2, hc4]
  ext x; simp

private lemma card_criticalThirdSet_of_cube_ne_one {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] [CharP F 2] {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b)
    (hcube : (b * a⁻¹) ^ 3 ≠ 1) :
    (criticalThirdSet a b).card = 4 := by
  have hrel : a ^ 2 + a * b + b ^ 2 ≠ 0 := mt (quad_rel_iff_cube_eq_one ha hab).mp hcube
  have ha3_ne_b3 : a ^ 3 ≠ b ^ 3 := by
    intro ha3
    apply hcube
    calc (b * a⁻¹) ^ 3 = b ^ 3 * (a ^ 3)⁻¹ := by rw [mul_pow, inv_pow]
      _ = 1 := by rw [ha3, mul_inv_cancel₀ (pow_ne_zero 3 hb)]
  have h12 : a ^ 2 * b⁻¹ ≠ b ^ 2 * a⁻¹ := by
    intro h
    apply ha3_ne_b3
    calc a ^ 3 = (a ^ 2 * b⁻¹) * (a * b) := by field_simp [ha, hb]
      _ = (b ^ 2 * a⁻¹) * (a * b) := by rw [h]
      _ = b ^ 3 := by field_simp [ha, hb]
  have h13 : a ^ 2 * b⁻¹ ≠ a + b := by
    intro h
    apply hrel
    have hsq : a ^ 2 = (a + b) * b := by
      calc a ^ 2 = (a ^ 2 * b⁻¹) * b := by rw [mul_assoc, inv_mul_cancel₀ hb, mul_one]
        _ = (a + b) * b := by rw [h]
    calc a ^ 2 + a * b + b ^ 2 = (a * b + b ^ 2) + (a * b + b ^ 2) := by rw [hsq]; ring
      _ = 0 := CharTwo.add_self_eq_zero _
  have h23 : b ^ 2 * a⁻¹ ≠ a + b := by
    intro h
    apply hrel
    have hsq : b ^ 2 = (a + b) * a := by
      calc b ^ 2 = (b ^ 2 * a⁻¹) * a := by rw [mul_assoc, inv_mul_cancel₀ ha, mul_one]
        _ = (a + b) * a := by rw [h]
    calc a ^ 2 + a * b + b ^ 2 = (a ^ 2 + a * b) + (a ^ 2 + a * b) := by rw [hsq]; ring
      _ = 0 := CharTwo.add_self_eq_zero _
  have h14 : a ^ 2 * b⁻¹ ≠ frobeniusSqrt (a * b) := by
    intro h
    apply ha3_ne_b3
    have hsq := congrArg (· ^ 2) h
    rw [frobeniusSqrt_sq] at hsq
    calc a ^ 3 = (a ^ 2 * b⁻¹) ^ 2 * (b ^ 2 * a⁻¹) := by field_simp [ha, hb]
      _ = (a * b) * (b ^ 2 * a⁻¹) := by rw [hsq]
      _ = b ^ 3 := by field_simp [ha]
  have h24 : b ^ 2 * a⁻¹ ≠ frobeniusSqrt (a * b) := by
    intro h
    apply ha3_ne_b3
    have hsq := congrArg (· ^ 2) h
    rw [frobeniusSqrt_sq] at hsq
    calc a ^ 3 = (a * b) * (a ^ 2 * b⁻¹) := by field_simp [hb]
      _ = (b ^ 2 * a⁻¹) ^ 2 * (a ^ 2 * b⁻¹) := by rw [← hsq]
      _ = b ^ 3 := by field_simp [ha, hb]
  have h34 : a + b ≠ frobeniusSqrt (a * b) := by
    intro h
    apply hrel
    have hsq := congrArg (· ^ 2) h
    rw [frobeniusSqrt_sq, charTwo_add_pow_two] at hsq
    calc a ^ 2 + a * b + b ^ 2 = (a ^ 2 + b ^ 2) + a * b := by ring
      _ = a * b + a * b := by rw [hsq]
      _ = 0 := CharTwo.add_self_eq_zero _
  simp only [criticalThirdSet]
  rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
  · simp [h34]
  · simp [h23, h24]
  · simp [h12, h13, h14]

private lemma four_derived_pairwise_ne {F : Type*} [Field F] [CharP F 2]
    {a b c : F} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b)
    (hc : c ≠ 0) (hac : a ≠ c) (hbc : b ≠ c) :
    a⁻¹ * b * c ≠ a * b⁻¹ * c ∧ a⁻¹ * b * c ≠ a * b * c⁻¹ ∧ a⁻¹ * b * c ≠ a + b + c ∧
    a * b⁻¹ * c ≠ a * b * c⁻¹ ∧ a * b⁻¹ * c ≠ a + b + c ∧ a * b * c⁻¹ ≠ a + b + c := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have hsq : b ^ 2 = a ^ 2 := by
      calc b ^ 2 = (a * b * c⁻¹) * (a⁻¹ * b * c) := by field_simp [ha, hc]
        _ = (a * b * c⁻¹) * (a * b⁻¹ * c) := by rw [h]
        _ = a ^ 2 := by field_simp [hb, hc]
    exact hab ((charTwo_sq_eq_sq_iff a b).mp hsq.symm)
  · intro h
    have hsq : c ^ 2 = a ^ 2 := by
      calc c ^ 2 = (a * b⁻¹ * c) * (a⁻¹ * b * c) := by field_simp [ha, hb]
        _ = (a * b⁻¹ * c) * (a * b * c⁻¹) := by rw [h]
        _ = a ^ 2 := by field_simp [hb, hc]
    exact hac ((charTwo_sq_eq_sq_iff a c).mp hsq.symm)
  · intro h
    have hbc' : b * c = a * (a + b + c) := by
      calc b * c = a * (a⁻¹ * b * c) := by field_simp [ha]
        _ = a * (a + b + c) := by rw [h]
    have hfac : (a + b) * (a + c) = 0 := by
      calc (a + b) * (a + c) = a * (a + b + c) + b * c := by ring
        _ = 0 := by rw [hbc', CharTwo.add_self_eq_zero]
    rcases mul_eq_zero.mp hfac with h0 | h0
    · exact hab (CharTwo.add_eq_zero.mp h0)
    · exact hac (CharTwo.add_eq_zero.mp h0)
  · intro h
    have hsq : c ^ 2 = b ^ 2 := by
      calc c ^ 2 = (a⁻¹ * b * c) * (a * b⁻¹ * c) := by field_simp [ha, hb]
        _ = (a⁻¹ * b * c) * (a * b * c⁻¹) := by rw [h]
        _ = b ^ 2 := by field_simp [ha, hc]
    exact hbc ((charTwo_sq_eq_sq_iff b c).mp hsq.symm)
  · intro h
    have hac' : a * c = b * (a + b + c) := by
      calc a * c = b * (a * b⁻¹ * c) := by field_simp [hb]
        _ = b * (a + b + c) := by rw [h]
    have hfac : (b + a) * (b + c) = 0 := by
      calc (b + a) * (b + c) = b * (a + b + c) + a * c := by ring
        _ = 0 := by rw [hac', CharTwo.add_self_eq_zero]
    rcases mul_eq_zero.mp hfac with h0 | h0
    · exact hab (CharTwo.add_eq_zero.mp h0).symm
    · exact hbc (CharTwo.add_eq_zero.mp h0)
  · intro h
    have hab' : a * b = c * (a + b + c) := by
      calc a * b = c * (a * b * c⁻¹) := by field_simp [hc]
        _ = c * (a + b + c) := by rw [h]
    have hfac : (c + a) * (c + b) = 0 := by
      calc (c + a) * (c + b) = c * (a + b + c) + a * b := by ring
        _ = 0 := by rw [hab', CharTwo.add_self_eq_zero]
    rcases mul_eq_zero.mp hfac with h0 | h0
    · exact hac (CharTwo.add_eq_zero.mp h0).symm
    · exact hbc (CharTwo.add_eq_zero.mp h0).symm

private lemma card_excludedFourthSet_eq {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    [CharP F 2] {a b c : F} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b)
    (hc : c ≠ 0) (hac : a ≠ c) (hbc : b ≠ c) :
    (excludedFourthSet a b c).card =
      if c ∉ criticalThirdSet a b then 8
      else if (b * a⁻¹) ^ 3 = 1 then 4 else 7 := by
  let A : Finset F := {0, a, b, c}
  let B : Finset F := {a⁻¹ * b * c, a * b⁻¹ * c, a * b * c⁻¹, a + b + c}
  have hAB_union : excludedFourthSet a b c = A ∪ B := by
    ext x
    simp only [excludedFourthSet, A, B, mem_union, mem_insert, mem_singleton]
    tauto
  have hA_card : A.card = 4 := by
    simp only [A]
    rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
    · simp [hbc]
    · simp [hac, hab]
    · simp [ha.symm, hb.symm, hc.symm]
  obtain ⟨h12, h13, h14, h23, h24, h34⟩ := four_derived_pairwise_ne ha hb hab hc hac hbc
  have hB_card : B.card = 4 := by
    simp only [B]
    rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
    · simp [h34]
    · simp [h23, h24]
    · simp [h12, h13, h14]
  have he4_0 : a⁻¹ * b * c ≠ 0 := mul_ne_zero (mul_ne_zero (inv_ne_zero ha) hb) hc
  have he4_b : a⁻¹ * b * c ≠ b := fun h ↦
    hac ((inv_mul_eq_one₀ ha).mp (mul_right_cancel₀ hb (by simpa [mul_right_comm] using h)))
  have he4_c : a⁻¹ * b * c ≠ c := fun h ↦
    hab ((inv_mul_eq_one₀ ha).mp (mul_right_cancel₀ hc (by simpa [mul_assoc] using h)))
  have he5_0 : a * b⁻¹ * c ≠ 0 := mul_ne_zero (mul_ne_zero ha (inv_ne_zero hb)) hc
  have he5_a : a * b⁻¹ * c ≠ a := fun h ↦
    hbc ((inv_mul_eq_one₀ hb).mp (mul_left_cancel₀ ha (by simpa [mul_assoc] using h)))
  have he5_c : a * b⁻¹ * c ≠ c := fun h ↦
    hab ((mul_inv_eq_one₀ hb).mp (mul_right_cancel₀ hc (by simpa using h)))
  have he6_0 : a * b * c⁻¹ ≠ 0 := mul_ne_zero (mul_ne_zero ha hb) (inv_ne_zero hc)
  have he6_a : a * b * c⁻¹ ≠ a := fun h ↦
    hbc ((mul_inv_eq_one₀ hc).mp (mul_left_cancel₀ ha (by simpa [mul_assoc] using h)))
  have he6_b : a * b * c⁻¹ ≠ b := fun h ↦
    hac ((mul_inv_eq_one₀ hc).mp (mul_right_cancel₀ hb (by simpa [mul_right_comm] using h)))
  have he7_a : a + b + c ≠ a := fun h ↦ hbc (CharTwo.add_eq_zero.mp (by
    simpa [add_assoc] using congrArg (a + ·) h))
  have he7_b : a + b + c ≠ b := by
    intro h
    apply hac
    apply CharTwo.add_eq_zero.mp
    calc a + c = a + c + (b + b) := by rw [CharTwo.add_self_eq_zero, add_zero]
      _ = (a + b + c) + b := by ring
      _ = b + b := by rw [h]
      _ = 0 := CharTwo.add_self_eq_zero b
  have he7_c : a + b + c ≠ c := fun h ↦ hab (CharTwo.add_eq_zero.mp (by
    simpa using congrArg (· + c) h))
  have hmemA_iff : ∀ x ∈ B, x ∈ A ↔
      (x = a⁻¹ * b * c ∧ a⁻¹ * b * c = a) ∨
      (x = a * b⁻¹ * c ∧ a * b⁻¹ * c = b) ∨
      (x = a * b * c⁻¹ ∧ a * b * c⁻¹ = c) ∨
      (x = a + b + c ∧ a + b + c = 0) := by
    intro x hx
    simp only [B, A, mem_insert, mem_singleton] at hx ⊢
    rcases hx with rfl | rfl | rfl | rfl
    · simp only [he4_0, he4_b, he4_c, h12, h13, h14, false_or, or_false, false_and, true_and]
    · simp only [he5_0, he5_a, he5_c, h12.symm, h23, h24, false_or, or_false, false_and, true_and]
    · simp only [he6_0, he6_a, he6_b, h13.symm, h23.symm, h34, false_or, or_false, false_and,
        true_and]
    · simp only [he7_a, he7_b, he7_c, h14.symm, h24.symm, h34.symm, false_or, or_false, false_and,
        true_and]
  have hcard_formula := card_union_add_card_inter A B
  rw [← hAB_union, hA_card, hB_card] at hcard_formula
  by_cases hmem : c ∈ criticalThirdSet a b
  · simp only [hmem, not_true_eq_false, ↓reduceIte]
    by_cases hcube : (b * a⁻¹) ^ 3 = 1
    · simp only [hcube, ↓reduceIte]
      have hcrit_eq := criticalThirdSet_eq_singleton_of_cube_eq_one ha hb hab hcube
      rw [hcrit_eq, mem_singleton] at hmem
      subst hmem
      have hinter : A ∩ B = B := by
        rw [inter_eq_right]
        intro x hx
        have hm1 : a ^ 2 * b⁻¹ ∈ criticalThirdSet a b := by simp [criticalThirdSet]
        have hm2 : b ^ 2 * a⁻¹ ∈ criticalThirdSet a b := by simp [criticalThirdSet]
        have hm4 : frobeniusSqrt (a * b) ∈ criticalThirdSet a b := by simp [criticalThirdSet]
        rw [hcrit_eq, mem_singleton] at hm1 hm2 hm4
        simp only [B, mem_insert, mem_singleton] at hx
        simp only [A, mem_insert, mem_singleton]
        rcases hx with rfl | rfl | rfl | rfl
        · right; left; rw [← hm1]; field_simp [ha, hb]
        · right; right; left; rw [← hm2]; field_simp [ha, hb]
        · right; right; right
          have hsq : (a + b) ^ 2 = a * b := by rw [← hm4, frobeniusSqrt_sq]
          calc a * b * (a + b)⁻¹ = (a + b) ^ 2 * (a + b)⁻¹ := by rw [hsq]
            _ = a + b := by rw [sq, mul_assoc, mul_inv_cancel₀ hc, mul_one]
        · left; exact CharTwo.add_self_eq_zero (a + b)
      rw [hinter, hB_card] at hcard_formula
      omega
    · simp only [hcube, ↓reduceIte]
      have hcard4 := card_criticalThirdSet_of_cube_ne_one ha hb hab hcube
      have hinter_nonempty : (A ∩ B).Nonempty := by
        rcases (mem_criticalThirdSet_iff ha hb hc).mp hmem with h0 | h0 | h0 | h0
        · exact ⟨a⁻¹ * b * c, mem_inter.mpr ⟨by simp [A, h0], by simp [B]⟩⟩
        · exact ⟨a * b⁻¹ * c, mem_inter.mpr ⟨by simp [A, h0], by simp [B]⟩⟩
        · exact ⟨a * b * c⁻¹, mem_inter.mpr ⟨by simp [A, h0], by simp [B]⟩⟩
        · exact ⟨a + b + c, mem_inter.mpr ⟨by simp [A, h0], by simp [B]⟩⟩
      have hinter_subsingleton : ∀ x ∈ A ∩ B, ∀ y ∈ A ∩ B, x = y := by
        have hdistinct : a ^ 2 * b⁻¹ ≠ b ^ 2 * a⁻¹ ∧ a ^ 2 * b⁻¹ ≠ a + b ∧
            a ^ 2 * b⁻¹ ≠ frobeniusSqrt (a * b) ∧ b ^ 2 * a⁻¹ ≠ a + b ∧
            b ^ 2 * a⁻¹ ≠ frobeniusSqrt (a * b) ∧ a + b ≠ frobeniusSqrt (a * b) := by
          have card_le_three : ∀ u v w : F, ({u, v, w} : Finset F).card ≤ 3 := fun u v w ↦
            (card_insert_le u {v, w}).trans (Nat.succ_le_succ
              ((card_insert_le v {w}).trans (Nat.succ_le_succ (card_singleton w).le)))
          refine ⟨fun heq ↦ ?_, fun heq ↦ ?_, fun heq ↦ ?_,
            fun heq ↦ ?_, fun heq ↦ ?_, fun heq ↦ ?_⟩
          · have h1 : ({b ^ 2 * a⁻¹, a + b, frobeniusSqrt (a * b)} : Finset F).card = 4 := by
              simpa [criticalThirdSet, heq] using hcard4
            have := card_le_three (b ^ 2 * a⁻¹) (a + b) (frobeniusSqrt (a * b)); omega
          · have h1 : ({b ^ 2 * a⁻¹, a + b, frobeniusSqrt (a * b)} : Finset F).card = 4 := by
              simpa [criticalThirdSet, heq] using hcard4
            have := card_le_three (b ^ 2 * a⁻¹) (a + b) (frobeniusSqrt (a * b)); omega
          · have h1 : ({b ^ 2 * a⁻¹, a + b, frobeniusSqrt (a * b)} : Finset F).card = 4 := by
              simpa [criticalThirdSet, heq] using hcard4
            have := card_le_three (b ^ 2 * a⁻¹) (a + b) (frobeniusSqrt (a * b)); omega
          · have h1 : ({a ^ 2 * b⁻¹, a + b, frobeniusSqrt (a * b)} : Finset F).card = 4 := by
              simpa [criticalThirdSet, heq] using hcard4
            have := card_le_three (a ^ 2 * b⁻¹) (a + b) (frobeniusSqrt (a * b)); omega
          · have h1 : ({a ^ 2 * b⁻¹, a + b, frobeniusSqrt (a * b)} : Finset F).card = 4 := by
              simpa [criticalThirdSet, heq] using hcard4
            have := card_le_three (a ^ 2 * b⁻¹) (a + b) (frobeniusSqrt (a * b)); omega
          · have h1 : ({a ^ 2 * b⁻¹, b ^ 2 * a⁻¹, frobeniusSqrt (a * b)} : Finset F).card = 4 := by
              simpa [criticalThirdSet, heq] using hcard4
            have := card_le_three (a ^ 2 * b⁻¹) (b ^ 2 * a⁻¹) (frobeniusSqrt (a * b)); omega
        have hcrit_val : ∀ z ∈ A ∩ B, ∃ u ∈ criticalThirdSet a b, c = u ∧
            ((u = a ^ 2 * b⁻¹ ∧ z = a⁻¹ * b * c) ∨ (u = b ^ 2 * a⁻¹ ∧ z = a * b⁻¹ * c) ∨
             (u = frobeniusSqrt (a * b) ∧ z = a * b * c⁻¹) ∨ (u = a + b ∧ z = a + b + c)) := by
          intro z hz
          rcases mem_inter.mp hz with ⟨hzA, hzB⟩
          rcases (hmemA_iff z hzB).mp hzA with ⟨rfl, h0⟩ | ⟨rfl, h0⟩ | ⟨rfl, h0⟩ | ⟨rfl, h0⟩
          · refine ⟨a ^ 2 * b⁻¹, by simp [criticalThirdSet], ?_, Or.inl ⟨rfl, rfl⟩⟩
            calc c = a * b⁻¹ * (a⁻¹ * b * c) := by field_simp [ha, hb]
              _ = a ^ 2 * b⁻¹ := by rw [h0]; ring
          · refine ⟨b ^ 2 * a⁻¹, by simp [criticalThirdSet], ?_, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
            calc c = a⁻¹ * b * (a * b⁻¹ * c) := by field_simp [ha, hb]
              _ = b ^ 2 * a⁻¹ := by rw [h0]; ring
          · refine ⟨frobeniusSqrt (a * b), by simp [criticalThirdSet], ?_,
              Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
            rw [eq_comm, frobeniusSqrt_eq_iff]
            calc a * b = (a * b * c⁻¹) * c := by field_simp [hc]
              _ = c ^ 2 := by rw [h0, sq]
          · exact ⟨a + b, by simp [criticalThirdSet], (CharTwo.add_eq_zero.mp h0).symm,
              Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩
        intro x hx y hy
        obtain ⟨ux, _, hcx, hux⟩ := hcrit_val x hx
        obtain ⟨uy, _, hcy, huy⟩ := hcrit_val y hy
        have hu_eq : ux = uy := hcx.symm.trans hcy
        rcases hux with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          rcases huy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          first
          | rfl
          | exact False.elim (hdistinct.1 hu_eq)
          | exact False.elim (hdistinct.1 hu_eq.symm)
          | exact False.elim (hdistinct.2.1 hu_eq)
          | exact False.elim (hdistinct.2.1 hu_eq.symm)
          | exact False.elim (hdistinct.2.2.1 hu_eq)
          | exact False.elim (hdistinct.2.2.1 hu_eq.symm)
          | exact False.elim (hdistinct.2.2.2.1 hu_eq)
          | exact False.elim (hdistinct.2.2.2.1 hu_eq.symm)
          | exact False.elim (hdistinct.2.2.2.2.1 hu_eq)
          | exact False.elim (hdistinct.2.2.2.2.1 hu_eq.symm)
          | exact False.elim (hdistinct.2.2.2.2.2 hu_eq)
          | exact False.elim (hdistinct.2.2.2.2.2 hu_eq.symm)
      have hinter_card : (A ∩ B).card = 1 := by
        rcases hinter_nonempty with ⟨z₀, hz₀⟩
        have heq : A ∩ B = {z₀} := by
          ext x
          simp only [mem_singleton]
          exact ⟨fun hx ↦ hinter_subsingleton x hx z₀ hz₀, fun hx ↦ hx ▸ hz₀⟩
        rw [heq, card_singleton]
      rw [hinter_card] at hcard_formula
      omega
  · simp only [hmem, not_false_eq_true, ↓reduceIte]
    have hinter : A ∩ B = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro x hx
      rcases mem_inter.mp hx with ⟨hxA, hxB⟩
      have hcrit := (mem_criticalThirdSet_iff ha hb hc).mpr
      rcases (hmemA_iff x hxB).mp hxA with ⟨_, h0⟩ | ⟨_, h0⟩ | ⟨_, h0⟩ | ⟨_, h0⟩
      · exact hmem (hcrit (Or.inl h0))
      · exact hmem (hcrit (Or.inr (Or.inl h0)))
      · exact hmem (hcrit (Or.inr (Or.inr (Or.inl h0))))
      · exact hmem (hcrit (Or.inr (Or.inr (Or.inr h0))))
    rw [hinter, card_empty, add_zero] at hcard_formula
    exact hcard_formula

private lemma card_validPairs_cd {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
    {r : ℕ} (hr : Fintype.card F = 2 ^ r) (hr3 : 3 ≤ r)
    {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
    ((univ \ {0, a, b} : Finset F).biUnion fun c ↦
      (univ \ excludedFourthSet a b c).image fun d ↦ (c, d)).card =
      (2 ^ r - 4) * (2 ^ r - 7) := by
  have h2r : 8 ≤ 2 ^ r := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) hr3
  let C : Finset F := univ \ {0, a, b}
  have hC_card : C.card = 2 ^ r - 3 := by
    have h0ab : ({0, a, b} : Finset F).card = 3 := by
      rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
      · simp [hab]
      · simp [ha.symm, hb.symm]
    rw [card_sdiff_of_subset (subset_univ _), card_univ, hr, h0ab]
  have hcrit_sub : criticalThirdSet a b ⊆ C := criticalThirdSet_subset_sdiff ha hb hab
  rw [card_biUnion]
  swap
  · intro c₁ _ c₂ _ hne
    dsimp only [Function.onFun]
    rw [disjoint_left]
    intro p hp₁ hp₂
    rcases mem_image.mp hp₁ with ⟨d₁, _, rfl⟩
    rcases mem_image.mp hp₂ with ⟨d₂, _, heq⟩
    exact hne (Prod.mk.inj heq).1.symm
  have hterm : ∀ c ∈ C,
      ((univ \ excludedFourthSet a b c).image fun d ↦ (c, d)).card =
        2 ^ r - (excludedFourthSet a b c).card := by
    intro c _
    rw [card_image_of_injective _ (fun d₁ d₂ h ↦ (Prod.mk.inj h).2),
      card_sdiff_of_subset (subset_univ _), card_univ, hr]
  rw [sum_congr rfl hterm]
  by_cases hcube : (b * a⁻¹) ^ 3 = 1
  · have hcrit_eq : criticalThirdSet a b = {a + b} :=
      criticalThirdSet_eq_singleton_of_cube_eq_one ha hb hab hcube
    have hab_mem : a + b ∈ C := hcrit_sub (by rw [hcrit_eq, mem_singleton])
    rw [← sum_sdiff (singleton_subset_iff.mpr hab_mem), sum_singleton]
    have hval1 : 2 ^ r - (excludedFourthSet a b (a + b)).card = 2 ^ r - 4 := by
      have hab_mem' := hab_mem
      simp only [C, mem_sdiff, mem_univ, mem_insert, mem_singleton, true_and, not_or] at hab_mem'
      have hc0 : a + b ≠ 0 := hab_mem'.1
      have hca : a ≠ a + b := Ne.symm hab_mem'.2.1
      have hcb : b ≠ a + b := Ne.symm hab_mem'.2.2
      rw [card_excludedFourthSet_eq ha hb hab hc0 hca hcb]
      simp [hcrit_eq, hcube]
    have hval2 : ∑ c ∈ C \ {a + b}, (2 ^ r - (excludedFourthSet a b c).card) =
        (2 ^ r - 4) * (2 ^ r - 8) := by
      have hconst : ∀ c ∈ C \ {a + b},
          2 ^ r - (excludedFourthSet a b c).card = 2 ^ r - 8 := by
        intro c hc
        rcases mem_sdiff.mp hc with ⟨hcC, hc_ne⟩
        rw [mem_singleton] at hc_ne
        simp only [C, mem_sdiff, mem_univ, mem_insert, mem_singleton, true_and, not_or] at hcC
        rw [card_excludedFourthSet_eq ha hb hab hcC.1 (Ne.symm hcC.2.1) (Ne.symm hcC.2.2)]
        simp [hcrit_eq, hc_ne]
      rw [sum_congr rfl hconst, sum_const,
        card_sdiff_of_subset (singleton_subset_iff.mpr hab_mem), hC_card, card_singleton,
        smul_eq_mul]
      have : 2 ^ r - 3 - 1 = 2 ^ r - 4 := by omega
      rw [this]
    rw [hval1, hval2]
    zify [show 4 ≤ 2 ^ r by omega, show 7 ≤ 2 ^ r by omega, show 8 ≤ 2 ^ r by omega]
    ring
  · have hcrit_card : (criticalThirdSet a b).card = 4 :=
      card_criticalThirdSet_of_cube_ne_one ha hb hab hcube
    rw [← sum_sdiff hcrit_sub]
    have hval1 : ∑ c ∈ criticalThirdSet a b, (2 ^ r - (excludedFourthSet a b c).card) =
        4 * (2 ^ r - 7) := by
      have hconst : ∀ c ∈ criticalThirdSet a b,
          2 ^ r - (excludedFourthSet a b c).card = 2 ^ r - 7 := by
        intro c hc
        have hcC := hcrit_sub hc
        simp only [C, mem_sdiff, mem_univ, mem_insert, mem_singleton, true_and, not_or] at hcC
        rw [card_excludedFourthSet_eq ha hb hab hcC.1 (Ne.symm hcC.2.1) (Ne.symm hcC.2.2)]
        simp [hc, hcube]
      rw [sum_congr rfl hconst, sum_const, hcrit_card, smul_eq_mul]
    have hval2 : ∑ c ∈ C \ criticalThirdSet a b, (2 ^ r - (excludedFourthSet a b c).card) =
        (2 ^ r - 7) * (2 ^ r - 8) := by
      have hconst : ∀ c ∈ C \ criticalThirdSet a b,
          2 ^ r - (excludedFourthSet a b c).card = 2 ^ r - 8 := by
        intro c hc
        rcases mem_sdiff.mp hc with ⟨hcC, hc_not⟩
        simp only [C, mem_sdiff, mem_univ, mem_insert, mem_singleton, true_and, not_or] at hcC
        rw [card_excludedFourthSet_eq ha hb hab hcC.1 (Ne.symm hcC.2.1) (Ne.symm hcC.2.2)]
        simp [hc_not]
      rw [sum_congr rfl hconst, sum_const, card_sdiff_of_subset hcrit_sub, hC_card, hcrit_card,
        smul_eq_mul]
      have : 2 ^ r - 3 - 4 = 2 ^ r - 7 := by omega
      rw [this]
    rw [hval1, hval2]
    zify [show 4 ≤ 2 ^ r by omega, show 7 ≤ 2 ^ r by omega, show 8 ≤ 2 ^ r by omega]
    ring

private lemma cube_roots_dichotomy {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
    {a : F} (ha : a ≠ 0) :
    (∀ b ∈ (univ \ {0, a} : Finset F), (b * a⁻¹) ^ 3 ≠ 1) ∨
      ((univ \ {0, a} : Finset F).filter fun b ↦ (b * a⁻¹) ^ 3 = 1).card = 2 := by
  by_cases hex : ∃ b ∈ (univ \ {0, a} : Finset F), (b * a⁻¹) ^ 3 = 1
  · right
    rcases hex with ⟨b₀, hb₀, hcube₀⟩
    simp only [mem_sdiff, mem_univ, mem_insert, mem_singleton, true_and, not_or] at hb₀
    have hb₀0 : b₀ ≠ 0 := hb₀.1
    have hab₀ : a ≠ b₀ := Ne.symm hb₀.2
    let ω := b₀ * a⁻¹
    have hω0 : ω ≠ 0 := mul_ne_zero hb₀0 (inv_ne_zero ha)
    have hω1 : ω ≠ 1 := fun h ↦ hab₀ ((mul_inv_eq_one₀ ha).mp h).symm
    have hω_quad : ω ^ 2 + ω + 1 = 0 := by
      have hfac := charTwo_cube_add_one ω
      rw [hcube₀, CharTwo.add_self_eq_zero] at hfac
      exact (mul_eq_zero.mp hfac).resolve_left (CharTwo.add_eq_zero.not.mpr hω1)
    have hω_ne_sq : ω ≠ ω ^ 2 := by
      intro h
      have h1 : ω * 1 = ω * ω := by simpa [sq] using h
      exact hω1 (mul_left_cancel₀ hω0 h1).symm
    have hfilter_eq : ((univ \ {0, a} : Finset F).filter fun b ↦ (b * a⁻¹) ^ 3 = 1) =
        {a * ω, a * ω ^ 2} := by
      ext b
      simp only [mem_filter, mem_sdiff, mem_univ, mem_insert, mem_singleton, true_and, not_or]
      constructor
      · rintro ⟨⟨_, hba⟩, hcube⟩
        set x := b * a⁻¹
        have hx1 : x ≠ 1 := fun h ↦ hba ((mul_inv_eq_one₀ ha).mp h)
        have hx_quad : x ^ 2 + x + 1 = 0 := by
          have hfac := charTwo_cube_add_one x
          rw [hcube, CharTwo.add_self_eq_zero] at hfac
          exact (mul_eq_zero.mp hfac).resolve_left (CharTwo.add_eq_zero.not.mpr hx1)
        have hfac2 : (x + ω) * (x + ω ^ 2) = 0 := by
          have h2 : (1 : F) + 1 = 0 := CharTwo.add_self_eq_zero 1
          calc (x + ω) * (x + ω ^ 2)
              = (x + ω) * (x + ω ^ 2) + (x + x) + (1 + 1) := by
                rw [CharTwo.add_self_eq_zero, h2, add_zero, add_zero]
            _ = (x ^ 2 + x + 1) + x * (ω ^ 2 + ω + 1) + (ω ^ 3 + 1) := by ring
            _ = 0 := by
                rw [hx_quad, hω_quad, hcube₀, CharTwo.add_self_eq_zero]
                ring
        have hb_eq : b = a * x := by
          calc b = a * (b * a⁻¹) := by
                rw [← mul_assoc, mul_right_comm a b a⁻¹, mul_inv_cancel₀ ha, one_mul]
            _ = a * x := rfl
        rcases mul_eq_zero.mp hfac2 with h0 | h0
        · left; rw [hb_eq, CharTwo.add_eq_zero.mp h0]
        · right; rw [hb_eq, CharTwo.add_eq_zero.mp h0]
      · rintro (rfl | rfl)
        · refine ⟨⟨mul_ne_zero ha hω0, ?_⟩, ?_⟩
          · intro h
            exact hω1 (mul_left_cancel₀ ha (by simpa using h))
          · have : (a * ω) * a⁻¹ = ω := by
              rw [mul_right_comm, mul_inv_cancel₀ ha, one_mul]
            rw [this]
            exact hcube₀
        · refine ⟨⟨mul_ne_zero ha (pow_ne_zero 2 hω0), ?_⟩, ?_⟩
          · intro h
            have hω2_1 : ω ^ 2 = 1 := mul_left_cancel₀ ha (by simpa using h)
            exact hω1 ((charTwo_sq_eq_sq_iff ω 1).mp (by simpa using hω2_1))
          · have : (a * ω ^ 2) * a⁻¹ = ω ^ 2 := by
              rw [mul_right_comm, mul_inv_cancel₀ ha, one_mul]
            rw [this]
            calc (ω ^ 2) ^ 3 = (ω ^ 3) ^ 2 := by ring
              _ = 1 := by rw [hcube₀, one_pow]
    rw [hfilter_eq, card_insert_of_notMem, card_singleton]
    simp only [mem_singleton]
    intro h
    exact hω_ne_sq (mul_left_cancel₀ ha h)
  · left
    push Not at hex
    exact hex

attribute [local instance] Classical.propDecidable

/-- **Theorem 2 (`\label{Th_Hadamard_MDS_Counting}`)**: Over a finite field `F` of cardinality
`2 ^ r` (`1 ≤ r`), the number of `4 × 4` Finite Field Hadamard MDS matrices is
`(2 ^ r - 1) * (2 ^ r - 2) * (2 ^ r - 4) * (2 ^ r - 7)`. -/
theorem card_ffHadamard4_isMDSMatrix {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    [CharP F 2] {r : ℕ} (hr : Fintype.card F = 2 ^ r) (hr1 : 1 ≤ r) :
    Fintype.card {M : Matrix (Fin 4) (Fin 4) F //
      IsMDSMatrix M ∧ ∃ v : Fin 4 → F, M = ffHadamard (m := 2) v} =
      (2 ^ r - 1) * (2 ^ r - 2) * (2 ^ r - 4) * (2 ^ r - 7) := by
  rw [← Fintype.card_congr (ffHadamard4TupleEquiv F), Fintype.card_subtype]
  let S : Finset (F × F × F × F) :=
    univ.filter fun t ↦ IsMDSMatrix (ffHadamard (m := 2) ![t.1, t.2.1, t.2.2.1, t.2.2.2])
  change S.card = _
  have hS_eq : S = (univ \ {0} : Finset F).biUnion fun a ↦
      (univ \ {0, a} : Finset F).biUnion fun b ↦
        (univ \ {0, a, b} : Finset F).biUnion fun c ↦
          (univ \ excludedFourthSet a b c).image fun d ↦ (a, b, c, d) := by
    ext ⟨a, b, c, d⟩
    simp only [S, mem_filter, mem_univ, true_and, mem_biUnion, mem_sdiff, mem_insert,
      mem_singleton, mem_image, Prod.mk.injEq, excludedFourthSet, not_or]
    rw [isMDSMatrix_ffHadamard4_iff]
    constructor
    · rintro ⟨⟨ha, hb, hc, hd⟩, ⟨hab, hac, had, hbc, hbd, hcd⟩, hd1, hd2, hd3, hd4⟩
      exact ⟨a, ha, b, ⟨hb, hab.symm⟩, c, ⟨hc, hac.symm, hbc.symm⟩,
        d, ⟨hd, had.symm, hbd.symm, hcd.symm, hd1, hd2, hd3, hd4⟩, rfl, rfl, rfl, rfl⟩
    · rintro ⟨a', ha', b', ⟨hb', hba'⟩, c', ⟨hc', hca', hcb'⟩,
        d', ⟨hd', hda', hdb', hdc', hd1, hd2, hd3, hd4⟩, rfl, rfl, rfl, rfl⟩
      exact ⟨⟨ha', hb', hc', hd'⟩,
        ⟨Ne.symm hba', Ne.symm hca', Ne.symm hda',
          Ne.symm hcb', Ne.symm hdb', Ne.symm hdc'⟩,
        hd1, hd2, hd3, hd4⟩
  rw [hS_eq]
  have hA_card : (univ \ {0} : Finset F).card = 2 ^ r - 1 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, hr, card_singleton]
  have hr_cases : r = 1 ∨ r = 2 ∨ 3 ≤ r := by omega
  rcases hr_cases with rfl | rfl | hr3
  · have hempty : ∀ a ∈ (univ \ {0} : Finset F), (univ \ {0, a} : Finset F) = ∅ := by
      intro a ha
      simp only [mem_sdiff, mem_univ, mem_singleton, true_and] at ha
      have h0a : ({0, a} : Finset F).card = 2 := card_pair (Ne.symm ha)
      rw [← card_eq_zero, card_sdiff_of_subset (subset_univ _), card_univ, hr, h0a]
      norm_num
    rw [card_biUnion]
    swap
    · intro a₁ _ a₂ _ hne
      dsimp only [Function.onFun]
      rw [hempty a₁ ‹_›, hempty a₂ ‹_›]
      exact disjoint_empty_left _
    have hsum0 : ∑ a ∈ (univ \ {0} : Finset F),
        ((univ \ {0, a} : Finset F).biUnion fun b ↦
          (univ \ {0, a, b} : Finset F).biUnion fun c ↦
            (univ \ excludedFourthSet a b c).image fun d ↦ (a, b, c, d)).card = 0 := by
      refine sum_eq_zero fun a ha ↦ ?_
      rw [hempty a ha, biUnion_empty, card_empty]
    rw [hsum0]
    norm_num
  · have h_inner_empty : ∀ a ∈ (univ \ {0} : Finset F), ∀ b ∈ (univ \ {0, a} : Finset F),
        ∀ c ∈ (univ \ {0, a, b} : Finset F), (univ \ excludedFourthSet a b c) = ∅ := by
      intro a ha b hb c hc
      simp only [mem_sdiff, mem_univ, mem_insert, mem_singleton, true_and, not_or] at ha hb hc
      have hsub4 : ({0, a, b, c} : Finset F) ⊆ excludedFourthSet a b c := by
        intro x hx
        simp only [mem_insert, mem_singleton] at hx
        simp only [excludedFourthSet, mem_insert, mem_singleton]
        tauto
      have hcard4 : ({0, a, b, c} : Finset F).card = 4 := by
        rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
        · simp [Ne.symm hc.2.2]
        · simp [Ne.symm hc.2.1, Ne.symm hb.2]
        · simp [Ne.symm ha, Ne.symm hb.1, Ne.symm hc.1]
      have huniv_eq : ({0, a, b, c} : Finset F) = univ :=
        eq_univ_of_card _ (by rw [hcard4, hr]; norm_num)
      have hex_univ : excludedFourthSet a b c = univ :=
        eq_univ_iff_forall.mpr fun x ↦ hsub4 (huniv_eq ▸ mem_univ x)
      rw [hex_univ, sdiff_self]
      rfl
    rw [card_biUnion]
    swap
    · intro a₁ _ a₂ _ hne
      dsimp only [Function.onFun]
      rw [disjoint_left]
      intro p hp₁ hp₂
      rcases mem_biUnion.mp hp₁ with ⟨b₁, _, hp₁'⟩
      rcases mem_biUnion.mp hp₁' with ⟨c₁, _, hp₁''⟩
      rcases mem_image.mp hp₁'' with ⟨d₁, _, rfl⟩
      rcases mem_biUnion.mp hp₂ with ⟨b₂, _, hp₂'⟩
      rcases mem_biUnion.mp hp₂' with ⟨c₂, _, hp₂''⟩
      rcases mem_image.mp hp₂'' with ⟨d₂, _, heq⟩
      exact hne (Prod.mk.inj heq).1.symm
    have hsum0 : ∑ a ∈ (univ \ {0} : Finset F),
        ((univ \ {0, a} : Finset F).biUnion fun b ↦
          (univ \ {0, a, b} : Finset F).biUnion fun c ↦
            (univ \ excludedFourthSet a b c).image fun d ↦ (a, b, c, d)).card = 0 := by
      refine sum_eq_zero fun a ha ↦ ?_
      rw [card_eq_zero, eq_empty_iff_forall_notMem]
      intro p hp
      rcases mem_biUnion.mp hp with ⟨b, hb, hp'⟩
      rcases mem_biUnion.mp hp' with ⟨c, hc, hp''⟩
      rw [h_inner_empty a ha b hb c hc, image_empty] at hp''
      exact notMem_empty p hp''
    rw [hsum0]
    norm_num
  · rw [card_biUnion]
    swap
    · intro a₁ _ a₂ _ hne
      dsimp only [Function.onFun]
      rw [disjoint_left]
      intro p hp₁ hp₂
      rcases mem_biUnion.mp hp₁ with ⟨b₁, _, hp₁'⟩
      rcases mem_biUnion.mp hp₁' with ⟨c₁, _, hp₁''⟩
      rcases mem_image.mp hp₁'' with ⟨d₁, _, rfl⟩
      rcases mem_biUnion.mp hp₂ with ⟨b₂, _, hp₂'⟩
      rcases mem_biUnion.mp hp₂' with ⟨c₂, _, hp₂''⟩
      rcases mem_image.mp hp₂'' with ⟨d₂, _, heq⟩
      exact hne (Prod.mk.inj heq).1.symm
    have h_outer_term : ∀ a ∈ (univ \ {0} : Finset F),
        ((univ \ {0, a} : Finset F).biUnion fun b ↦
          (univ \ {0, a, b} : Finset F).biUnion fun c ↦
            (univ \ excludedFourthSet a b c).image fun d ↦ (a, b, c, d)).card =
          (2 ^ r - 2) * (2 ^ r - 4) * (2 ^ r - 7) := by
      intro a ha
      simp only [mem_sdiff, mem_univ, mem_singleton, true_and] at ha
      let B_set : Finset F := univ \ {0, a}
      have hB_card : B_set.card = 2 ^ r - 2 := by
        rw [card_sdiff_of_subset (subset_univ _), card_univ, hr, card_pair (Ne.symm ha)]
      rw [card_biUnion]
      swap
      · intro b₁ _ b₂ _ hne
        dsimp only [Function.onFun]
        rw [disjoint_left]
        intro p hp₁ hp₂
        rcases mem_biUnion.mp hp₁ with ⟨c₁, _, hp₁'⟩
        rcases mem_image.mp hp₁' with ⟨d₁, _, rfl⟩
        rcases mem_biUnion.mp hp₂ with ⟨c₂, _, hp₂'⟩
        rcases mem_image.mp hp₂' with ⟨d₂, _, heq⟩
        exact hne (Prod.mk.inj (Prod.mk.inj heq).2).1.symm
      have h_b_term : ∀ b ∈ B_set,
          ((univ \ {0, a, b} : Finset F).biUnion fun c ↦
            (univ \ excludedFourthSet a b c).image fun d ↦ (a, b, c, d)).card =
            (2 ^ r - 4) * (2 ^ r - 7) := by
        intro b hb
        simp only [B_set, mem_sdiff, mem_univ, mem_insert, mem_singleton, true_and, not_or] at hb
        let f : F × F → F × F × F × F := fun cd ↦ (a, b, cd.1, cd.2)
        have hf_inj : Function.Injective f := by
          intro ⟨c₁, d₁⟩ ⟨c₂, d₂⟩ h
          simp only [f, Prod.mk.injEq] at h
          exact Prod.ext h.2.2.1 h.2.2.2
        have himg_eq : ((univ \ {0, a, b} : Finset F).biUnion fun c ↦
            (univ \ excludedFourthSet a b c).image fun d ↦ (a, b, c, d)) =
            ((univ \ {0, a, b} : Finset F).biUnion fun c ↦
              (univ \ excludedFourthSet a b c).image fun d ↦ (c, d)).image f := by
          ext p
          simp only [mem_biUnion, mem_image, f]
          constructor
          · rintro ⟨c, hc, d, hd, rfl⟩
            exact ⟨(c, d), ⟨c, hc, d, hd, rfl⟩, rfl⟩
          · rintro ⟨cd, ⟨c, hc, d, hd, rfl⟩, rfl⟩
            exact ⟨c, hc, d, hd, rfl⟩
        rw [himg_eq, card_image_of_injective _ hf_inj]
        exact card_validPairs_cd hr hr3 ha hb.1 (Ne.symm hb.2)
      rcases cube_roots_dichotomy ha with _ | h2roots
      · rw [sum_congr rfl h_b_term, sum_const, hB_card, smul_eq_mul, mul_assoc]
      · rw [← sum_filter_add_sum_filter_not B_set (fun b ↦ (b * a⁻¹) ^ 3 = 1)]
        have hcomp_card : (B_set.filter fun b ↦ ¬ (b * a⁻¹) ^ 3 = 1).card = 2 ^ r - 4 := by
          have hadd : (B_set.filter fun b ↦ (b * a⁻¹) ^ 3 = 1).card +
              (B_set.filter fun b ↦ ¬ (b * a⁻¹) ^ 3 = 1).card = B_set.card :=
            card_filter_add_card_filter_not _
          rw [h2roots, hB_card] at hadd
          omega
        rw [sum_congr rfl (fun b hb ↦ h_b_term b (mem_filter.mp hb).1),
          sum_congr rfl (fun b hb ↦ h_b_term b (mem_filter.mp hb).1),
          sum_const, sum_const, h2roots, hcomp_card, smul_eq_mul, smul_eq_mul]
        have h2r : 8 ≤ 2 ^ r := by
          calc 8 = 2 ^ 3 := by norm_num
            _ ≤ 2 ^ r := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hr3
        zify [show 4 ≤ 2 ^ r by omega, show 2 ≤ 2 ^ r by omega, show 7 ≤ 2 ^ r by omega]
        ring
    rw [sum_congr rfl h_outer_term, sum_const, hA_card, smul_eq_mul]
    ring

end Theorem2

/-! ### Theorem 3, Corollary 2, and Table 1 -/

section Theorem3AndTable1

private lemma isMDSMatrix_smul_iff {F : Type*} [Field F] [DecidableEq F] {n : ℕ} {t : F}
    (ht : t ≠ 0) (M : Matrix (Fin n) (Fin n) F) :
    IsMDSMatrix (t • M) ↔ IsMDSMatrix M := by
  have hdiag : t • M =
      Matrix.diagonal (fun _ : Fin n ↦ t) * M * Matrix.diagonal (fun _ : Fin n ↦ 1) := by
    ext i j
    simp [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.one_apply]
  rw [hdiag]
  exact isMDSMatrix_diagonal_mul_diagonal_iff (fun _ ↦ ht) (fun _ ↦ one_ne_zero) M

private lemma ffHadamard_smul {R : Type*} [CommRing R] {m : ℕ} (t : R) (v : Fin (2 ^ m) → R) :
    t • ffHadamard v = ffHadamard (t • v) := by
  ext i j
  simp [ffHadamard_apply_xor]

attribute [local instance] Classical.propDecidable

private noncomputable def hadamard4ScaleEquiv (F : Type*) [Field F] [DecidableEq F] [CharP F 2] :
    {t : F // t ≠ 0} ×
      {M₀ : Matrix (Fin 4) (Fin 4) F //
        IsInvolutory M₀ ∧ IsMDSMatrix M₀ ∧ ∃ v : Fin 4 → F, M₀ = ffHadamard (m := 2) v} ≃
      {M : Matrix (Fin 4) (Fin 4) F //
        IsMDSMatrix M ∧ ∃ v : Fin 4 → F, M = ffHadamard (m := 2) v} where
  toFun p := ⟨p.1.1 • p.2.1, by
    rcases p.2.2 with ⟨_, hMDS, v, hv⟩
    refine ⟨(isMDSMatrix_smul_iff p.1.2 p.2.1).mpr hMDS, p.1.1 • v, ?_⟩
    rw [hv, ffHadamard_smul]⟩
  invFun M :=
    let t : F := ∑ j : Fin 4, M.1 0 j
    have ht : t ≠ 0 := by
      rcases M.2 with ⟨hMDS, v, hv⟩
      have hv_eq : v = ![v 0, v 1, v 2, v 3] := by
        ext i; fin_cases i <;> rfl
      rw [hv, hv_eq, isMDSMatrix_ffHadamard4_iff] at hMDS
      have ht_eq : t = v 0 + v 1 + v 2 + v 3 := by
        simp [t, hv, Fin.sum_univ_four, add_assoc]
      rw [ht_eq]
      intro h0
      exact hMDS.2.2.2.2.2 ((CharTwo.add_eq_zero.mp h0).symm)
    ⟨⟨t, ht⟩, ⟨t⁻¹ • M.1, by
      rcases M.2 with ⟨hMDS, v, hv⟩
      refine ⟨?_, (isMDSMatrix_smul_iff (inv_ne_zero ht) M.1).mpr hMDS, t⁻¹ • v, ?_⟩
      · rw [hv, ffHadamard_smul, ffHadamard_isInvolutory_iff]
        have hv_sum : ∑ j : Fin 4, v j = t := by simp [t, hv]
        calc ∑ j : Fin 4, (t⁻¹ • v) j = t⁻¹ * ∑ j : Fin 4, v j := by
              simp [Pi.smul_apply, smul_eq_mul, mul_sum]
          _ = t⁻¹ * t := by rw [hv_sum]
          _ = 1 := inv_mul_cancel₀ ht
      · rw [hv, ffHadamard_smul]⟩⟩
  left_inv p := by
    rcases p with ⟨⟨t, ht⟩, ⟨M₀, hInv, _, v, hv⟩⟩
    have hv_sum : ∑ j : Fin 4, v j = 1 := by
      rw [hv, ffHadamard_isInvolutory_iff] at hInv
      exact hInv
    have ht_eq : (∑ j : Fin 4, (t • M₀) 0 j) = t := by
      calc ∑ j : Fin 4, (t • M₀) 0 j = t * ∑ j : Fin 4, v j := by simp [hv, mul_sum]
        _ = t := by rw [hv_sum, mul_one]
    ext
    · exact ht_eq
    · dsimp only
      rw [ht_eq, inv_smul_smul₀ ht]
  right_inv M := by
    ext1
    dsimp only
    set t : F := ∑ j : Fin 4, M.1 0 j
    have ht : t ≠ 0 := by
      rcases M.2 with ⟨hMDS, v, hv⟩
      have hv_eq : v = ![v 0, v 1, v 2, v 3] := by
        ext i; fin_cases i <;> rfl
      rw [hv, hv_eq, isMDSMatrix_ffHadamard4_iff] at hMDS
      have ht_eq : t = v 0 + v 1 + v 2 + v 3 := by
        simp [t, hv, Fin.sum_univ_four, add_assoc]
      rw [ht_eq]
      intro h0
      exact hMDS.2.2.2.2.2 ((CharTwo.add_eq_zero.mp h0).symm)
    exact smul_inv_smul₀ ht M.1

/-- **Theorem 3 (`\label{Thm_Inv_Hadamard_MDS_Counting}`)**: Over a finite field `F` of
cardinality `2 ^ r` (`1 ≤ r`), the number of `4 × 4` involutory Finite Field Hadamard MDS
matrices is `(2 ^ r - 2) * (2 ^ r - 4) * (2 ^ r - 7)`. -/
theorem card_ffHadamard4_isInvolutory_isMDSMatrix {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] [CharP F 2] {r : ℕ} (hr : Fintype.card F = 2 ^ r) (hr1 : 1 ≤ r) :
    Fintype.card {M : Matrix (Fin 4) (Fin 4) F //
      IsInvolutory M ∧ IsMDSMatrix M ∧ ∃ v : Fin 4 → F, M = ffHadamard (m := 2) v} =
      (2 ^ r - 2) * (2 ^ r - 4) * (2 ^ r - 7) := by
  have hcard := Fintype.card_congr (hadamard4ScaleEquiv F)
  rw [Fintype.card_prod, card_ffHadamard4_isMDSMatrix hr hr1] at hcard
  have hnz : Fintype.card {t : F // t ≠ 0} = 2 ^ r - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq 0, hr]
  rw [hnz] at hcard
  have hpos : 0 < 2 ^ r - 1 := by
    have : 2 ≤ 2 ^ r := Nat.le_self_pow (by omega) 2
    omega
  apply Nat.eq_of_mul_eq_mul_left hpos
  calc (2 ^ r - 1) * Fintype.card {M : Matrix (Fin 4) (Fin 4) F //
          IsInvolutory M ∧ IsMDSMatrix M ∧ ∃ v : Fin 4 → F, M = ffHadamard (m := 2) v}
      = (2 ^ r - 1) * (2 ^ r - 2) * (2 ^ r - 4) * (2 ^ r - 7) := hcard
    _ = (2 ^ r - 1) * ((2 ^ r - 2) * (2 ^ r - 4) * (2 ^ r - 7)) := by ring

/-- **Corollary 2**: Over a finite field `F` of cardinality `2 ^ r` (`1 ≤ r`), the number of
`4 × 4` non-involutory Finite Field Hadamard MDS matrices is
`(2 ^ r - 2) ^ 2 * (2 ^ r - 4) * (2 ^ r - 7)`. -/
theorem card_ffHadamard4_not_isInvolutory_isMDSMatrix {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] [CharP F 2] {r : ℕ} (hr : Fintype.card F = 2 ^ r) (hr1 : 1 ≤ r) :
    Fintype.card {M : Matrix (Fin 4) (Fin 4) F //
      ¬ IsInvolutory M ∧ IsMDSMatrix M ∧ ∃ v : Fin 4 → F, M = ffHadamard (m := 2) v} =
      (2 ^ r - 2) ^ 2 * (2 ^ r - 4) * (2 ^ r - 7) := by
  let P : Matrix (Fin 4) (Fin 4) F → Prop := fun M ↦
    IsMDSMatrix M ∧ ∃ v : Fin 4 → F, M = ffHadamard (m := 2) v
  classical
  have hsplit : Fintype.card {M : Matrix (Fin 4) (Fin 4) F // IsInvolutory M ∧ P M} +
      Fintype.card {M : Matrix (Fin 4) (Fin 4) F // ¬ IsInvolutory M ∧ P M} =
      Fintype.card {M : Matrix (Fin 4) (Fin 4) F // P M} := by
    simp only [Fintype.card_subtype]
    have h1 : (univ.filter fun M : Matrix (Fin 4) (Fin 4) F ↦ IsInvolutory M ∧ P M) =
        (univ.filter P).filter IsInvolutory := by
      ext M; simp [and_comm]
    have h2 : (univ.filter fun M : Matrix (Fin 4) (Fin 4) F ↦ ¬ IsInvolutory M ∧ P M) =
        (univ.filter P).filter fun M ↦ ¬ IsInvolutory M := by
      ext M; simp [and_comm]
    rw [h1, h2]
    exact card_filter_add_card_filter_not _
  rw [card_ffHadamard4_isInvolutory_isMDSMatrix hr hr1,
    card_ffHadamard4_isMDSMatrix hr hr1] at hsplit
  have h2r : 2 ≤ 2 ^ r := Nat.le_self_pow (by omega) 2
  zify [h2r, show 1 ≤ 2 ^ r by omega] at hsplit ⊢
  linarith

/-- **Table 1 (`\label{Table_Hadamard_count}`, row `r = 3`)**: Over a field of order `2 ^ 3`, there
are `168` Hadamard MDS, `24` involutory Hadamard MDS, and `144` non-involutory Hadamard MDS
matrices of order `4`. -/
theorem table1_hadamard_counts_r3 {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
    (hr : Fintype.card F = 2 ^ 3) :
    Fintype.card {M : Matrix (Fin 4) (Fin 4) F //
        IsMDSMatrix M ∧ ∃ v : Fin 4 → F, M = ffHadamard (m := 2) v} = 168 ∧
      Fintype.card {M : Matrix (Fin 4) (Fin 4) F //
        IsInvolutory M ∧ IsMDSMatrix M ∧ ∃ v : Fin 4 → F, M = ffHadamard (m := 2) v} = 24 ∧
      Fintype.card {M : Matrix (Fin 4) (Fin 4) F //
        ¬ IsInvolutory M ∧ IsMDSMatrix M ∧ ∃ v : Fin 4 → F, M = ffHadamard (m := 2) v} = 144 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [card_ffHadamard4_isMDSMatrix hr (by omega)]; norm_num
  · rw [card_ffHadamard4_isInvolutory_isMDSMatrix hr (by omega)]; norm_num
  · rw [card_ffHadamard4_not_isInvolutory_isMDSMatrix hr (by omega)]; norm_num

/-- **Table 1 (`\label{Table_Hadamard_count}`, row `r = 4`)**: Over a field of order `2 ^ 4`, there
are `22680` Hadamard MDS, `1512` involutory Hadamard MDS, and `21168` non-involutory Hadamard MDS
matrices of order `4`. -/
theorem table1_hadamard_counts_r4 {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
    (hr : Fintype.card F = 2 ^ 4) :
    Fintype.card {M : Matrix (Fin 4) (Fin 4) F //
        IsMDSMatrix M ∧ ∃ v : Fin 4 → F, M = ffHadamard (m := 2) v} = 22680 ∧
      Fintype.card {M : Matrix (Fin 4) (Fin 4) F //
        IsInvolutory M ∧ IsMDSMatrix M ∧ ∃ v : Fin 4 → F, M = ffHadamard (m := 2) v} = 1512 ∧
      Fintype.card {M : Matrix (Fin 4) (Fin 4) F //
        ¬ IsInvolutory M ∧ IsMDSMatrix M ∧ ∃ v : Fin 4 → F, M = ffHadamard (m := 2) v} = 21168 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [card_ffHadamard4_isMDSMatrix hr (by omega)]; norm_num
  · rw [card_ffHadamard4_isInvolutory_isMDSMatrix hr (by omega)]; norm_num
  · rw [card_ffHadamard4_not_isInvolutory_isMDSMatrix hr (by omega)]; norm_num

/-- **Table 1 (`\label{Table_Hadamard_count}`, row `r = 5`)**: Over a field of order `2 ^ 5`, there
are `651000` Hadamard MDS, `21000` involutory Hadamard MDS, and `630000` non-involutory Hadamard
MDS matrices of order `4`. -/
theorem table1_hadamard_counts_r5 {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
    (hr : Fintype.card F = 2 ^ 5) :
    Fintype.card {M : Matrix (Fin 4) (Fin 4) F //
        IsMDSMatrix M ∧ ∃ v : Fin 4 → F, M = ffHadamard (m := 2) v} = 651000 ∧
      Fintype.card {M : Matrix (Fin 4) (Fin 4) F //
        IsInvolutory M ∧ IsMDSMatrix M ∧
          ∃ v : Fin 4 → F, M = ffHadamard (m := 2) v} = 21000 ∧
      Fintype.card {M : Matrix (Fin 4) (Fin 4) F //
        ¬ IsInvolutory M ∧ IsMDSMatrix M ∧
          ∃ v : Fin 4 → F, M = ffHadamard (m := 2) v} = 630000 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [card_ffHadamard4_isMDSMatrix hr (by omega)]; norm_num
  · rw [card_ffHadamard4_isInvolutory_isMDSMatrix hr (by omega)]; norm_num
  · rw [card_ffHadamard4_not_isInvolutory_isMDSMatrix hr (by omega)]; norm_num

/-- **Table 1 (`\label{Table_Hadamard_count}`, row `r = 6`)**: Over a field of order `2 ^ 6`, there
are `13358520` Hadamard MDS, `212040` involutory Hadamard MDS, and `13146480` non-involutory
Hadamard MDS matrices of order `4`. -/
theorem table1_hadamard_counts_r6 {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
    (hr : Fintype.card F = 2 ^ 6) :
    Fintype.card {M : Matrix (Fin 4) (Fin 4) F //
        IsMDSMatrix M ∧ ∃ v : Fin 4 → F, M = ffHadamard (m := 2) v} = 13358520 ∧
      Fintype.card {M : Matrix (Fin 4) (Fin 4) F //
        IsInvolutory M ∧ IsMDSMatrix M ∧
          ∃ v : Fin 4 → F, M = ffHadamard (m := 2) v} = 212040 ∧
      Fintype.card {M : Matrix (Fin 4) (Fin 4) F //
        ¬ IsInvolutory M ∧ IsMDSMatrix M ∧
          ∃ v : Fin 4 → F, M = ffHadamard (m := 2) v} = 13146480 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [card_ffHadamard4_isMDSMatrix hr (by omega)]; norm_num
  · rw [card_ffHadamard4_isInvolutory_isMDSMatrix hr (by omega)]; norm_num
  · rw [card_ffHadamard4_not_isInvolutory_isMDSMatrix hr (by omega)]; norm_num

/-- **Table 1 (`\label{Table_Hadamard_count}`, row `r = 7`)**: Over a field of order `2 ^ 7`, there
are `240094008` Hadamard MDS, `1890504` involutory Hadamard MDS, and `238203504` non-involutory
Hadamard MDS matrices of order `4`. -/
theorem table1_hadamard_counts_r7 {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
    (hr : Fintype.card F = 2 ^ 7) :
    Fintype.card {M : Matrix (Fin 4) (Fin 4) F //
        IsMDSMatrix M ∧ ∃ v : Fin 4 → F, M = ffHadamard (m := 2) v} = 240094008 ∧
      Fintype.card {M : Matrix (Fin 4) (Fin 4) F //
        IsInvolutory M ∧ IsMDSMatrix M ∧
          ∃ v : Fin 4 → F, M = ffHadamard (m := 2) v} = 1890504 ∧
      Fintype.card {M : Matrix (Fin 4) (Fin 4) F //
        ¬ IsInvolutory M ∧ IsMDSMatrix M ∧
          ∃ v : Fin 4 → F, M = ffHadamard (m := 2) v} = 238203504 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [card_ffHadamard4_isMDSMatrix hr (by omega)]; norm_num
  · rw [card_ffHadamard4_isInvolutory_isMDSMatrix hr (by omega)]; norm_num
  · rw [card_ffHadamard4_not_isInvolutory_isMDSMatrix hr (by omega)]; norm_num

/-- **Table 1 (`\label{Table_Hadamard_count}`, row `r = 8`)**: Over a field of order `2 ^ 8`, there
are `4064187960` Hadamard MDS, `15937992` involutory Hadamard MDS, and `4048249968` non-involutory
Hadamard MDS matrices of order `4`. -/
theorem table1_hadamard_counts_r8 {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
    (hr : Fintype.card F = 2 ^ 8) :
    Fintype.card {M : Matrix (Fin 4) (Fin 4) F //
        IsMDSMatrix M ∧ ∃ v : Fin 4 → F, M = ffHadamard (m := 2) v} = 4064187960 ∧
      Fintype.card {M : Matrix (Fin 4) (Fin 4) F //
        IsInvolutory M ∧ IsMDSMatrix M ∧
          ∃ v : Fin 4 → F, M = ffHadamard (m := 2) v} = 15937992 ∧
      Fintype.card {M : Matrix (Fin 4) (Fin 4) F //
        ¬ IsInvolutory M ∧ IsMDSMatrix M ∧
          ∃ v : Fin 4 → F, M = ffHadamard (m := 2) v} = 4048249968 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [card_ffHadamard4_isMDSMatrix hr (by omega)]; norm_num
  · rw [card_ffHadamard4_isInvolutory_isMDSMatrix hr (by omega)]; norm_num
  · rw [card_ffHadamard4_not_isInvolutory_isMDSMatrix hr (by omega)]; norm_num

end Theorem3AndTable1

end Papers.arxiv_2310_00090
