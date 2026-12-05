module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anamari Nakic, "A few more Hadamard
   Partitioned Difference Families", arXiv:2307.09852, https://arxiv.org/abs/2307.09852.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_09852.DefsAndTwoBlocks

import PaperLib.Combinatorics.SpectralGraph.StronglyRegular
import Mathlib.NumberTheory.Real.Irrational

/-!
# Partial Difference Sets and Non-Existence of Three-Block HPDFs with a Singleton Block

Formalization of Section 4 of Anamari Nakić, *A few more Hadamard Partitioned Difference
Families* (`arXiv:2307.09852v1`) under standard Lean axioms, proving non-existence of any
three-block Hadamard partitioned difference family having a block of size `1` in full finite-group
generality (`[Group G]` and `[AddGroup G]`, without assuming commutativity).

## Main declarations

- **Admissible parameter sets (`main.tex:295-297`)**: `printed_triple_not_admissible`,
  `printed_triple_two_not_admissible`, `not_isMulHPDF_printed_triple`,
  `not_isHPDF_printed_triple`, `repaired_triple_admissible`.
- **Ma's PDS dichotomy (`\label{Ma}`)**: counterexamples `counterexample_ma_zmod_seven`,
  `counterexample_ma_zmod_thirteen`, `counterexample_ma_unit`, and repaired theorems
  `IsRegularMulPDS.params_eq_of_not_isSquare`, `IsRegularPDS.params_eq_of_not_isSquare`, plus the
  Paley benchmark `paleyFive_params_eq`.
- **Three-block PDFs with a singleton block (`\label{partial}`)**:
  `three_block_one_isMulPDF_basic`, `three_block_one_isPDF_basic`,
  `three_block_one_isMulPDF_of_odd`, `three_block_one_isPDF_of_odd`,
  `three_block_one_isMulPDF_of_even`, `three_block_one_isPDF_of_even`,
  `three_block_one_isMulPDF`, `three_block_one_isPDF`, and nontrivial witnesses in `ZMod 7` and
  `ZMod 5`.
- **Non-existence of `(v, [k₁, k₂, 1], l)`-HPDFs**: `not_isMulHPDF_one_last`,
  `not_isHPDF_one_last`, `not_isMulHPDF_of_eq_one`, `not_isHPDF_of_eq_one`,
  `not_isMulHPDFOfSizes_one`, `not_isHPDFOfSizes_one`,
  `not_isMulHPDFOfSizes_of_card_three_of_one_mem`, `not_isHPDFOfSizes_of_card_three_of_one_mem`,
  plus corollary-proof discriminant discrepancy `pdsDiscriminant_three_block_even_eq` and
  `corollary_discriminant_discrepancy_at_fourteen`.

## Source correspondence

- `main.tex` Section 4 (`main.tex:288-415`):
  - `main.tex:290-298`: `printed_triple_not_admissible`, `repaired_triple_admissible`.
  - `main.tex:301-310` (`\label{Ma}`, citing Ma 1994, Proposition 3(d)):
    `IsRegularMulPDS.params_eq_of_not_isSquare`, `IsRegularPDS.params_eq_of_not_isSquare`.
  - `main.tex:315-398` (`\label{partial}`): `three_block_one_isMulPDF*`, `three_block_one_isPDF*`.
  - `main.tex:401-413` (Corollary 4.3): `not_isMulHPDF*`, `not_isHPDF*`, `not_isMulHPDFOfSizes*`,
    `not_isHPDFOfSizes*`.
-/

@[expose] public section

namespace Papers.arxiv_2307_09852

open Finset

/-! ### 1. Admissible Parameter Triples with a Block of Size `1` -/

section ErratumAdmissibleTriple

private lemma three_pow_two_mul_sub_one_mod_eight {n : ℕ} (hn : 1 ≤ n) :
    3 ^ (2 * n - 1) % 8 = 3 := by
  induction n with
  | zero => omega
  | succ k ih =>
    rcases k with _ | m
    · decide
    · have hpow : 2 * (m + 1 + 1) - 1 = (2 * (m + 1) - 1) + 2 := by omega
      rw [hpow, pow_add]
      have hih := ih (by omega)
      omega

private lemma three_pow_mod_two (n : ℕ) : 3 ^ n % 2 = 1 := by
  induction n with
  | zero => decide
  | succ k ih => rw [pow_succ]; omega

private lemma three_pow_lt_two_mul_sub_one {n : ℕ} (hn : 2 ≤ n) :
    3 ^ n < 3 ^ (2 * n - 1) := by
  have hexp : n + 1 ≤ 2 * n - 1 := by omega
  calc
    3 ^ n < 3 * 3 ^ n := by have hpos : 0 < 3 ^ n := pow_pos (by decide) n; omega
    _ = 3 ^ (n + 1) := by rw [pow_succ']
    _ ≤ 3 ^ (2 * n - 1) := Nat.pow_le_pow_right (by decide) hexp

/-- For every `n ≥ 2`, the printed triple `((3^(2n-1)+1)/2, [(3^(2n-1)+3^n)/2, (3^(2n-1)-3^n)/2, 1],
(3^(2n-1)+1)/4)` fails `k₁ + k₂ + 1 = v`, `Even l`, and `k₁^2 + k₂^2 + 1^2 = l*(2*l+1)`. -/
theorem printed_triple_not_admissible (n : ℕ) (hn : 2 ≤ n) :
    let v := (3 ^ (2 * n - 1) + 1) / 2
    let k₁ := (3 ^ (2 * n - 1) + 3 ^ n) / 2
    let k₂ := (3 ^ (2 * n - 1) - 3 ^ n) / 2
    let l := (3 ^ (2 * n - 1) + 1) / 4
    k₁ + k₂ + 1 ≠ v ∧ Odd l ∧ k₁ ^ 2 + k₂ ^ 2 + 1 ^ 2 ≠ l * (2 * l + 1) := by
  dsimp only
  have hmod8 := three_pow_two_mul_sub_one_mod_eight (by omega : 1 ≤ n)
  have hlt := three_pow_lt_two_mul_sub_one hn
  have hmodA : 3 ^ (2 * n - 1) % 2 = 1 := three_pow_mod_two (2 * n - 1)
  have hmodB : 3 ^ n % 2 = 1 := three_pow_mod_two n
  have h3n : 9 ≤ 3 ^ n := by
    calc
      9 = 3 ^ 2 := by decide
      _ ≤ 3 ^ n := Nat.pow_le_pow_right (by decide) hn
  have hne_sum : (3 ^ (2 * n - 1) + 3 ^ n) / 2 + (3 ^ (2 * n - 1) - 3 ^ n) / 2 + 1 ≠
      (3 ^ (2 * n - 1) + 1) / 2 := by omega
  have hodd : Odd ((3 ^ (2 * n - 1) + 1) / 4) := ⟨3 ^ (2 * n - 1) / 8, by omega⟩
  have hne_sq : ((3 ^ (2 * n - 1) + 3 ^ n) / 2) ^ 2 +
      ((3 ^ (2 * n - 1) - 3 ^ n) / 2) ^ 2 + 1 ^ 2 ≠
      ((3 ^ (2 * n - 1) + 1) / 4) * (2 * ((3 ^ (2 * n - 1) + 1) / 4) + 1) := by
    intro heq
    have hgt : 2 * ((3 ^ (2 * n - 1) + 1) / 4) < (3 ^ (2 * n - 1) + 3 ^ n) / 2 := by omega
    have hl1 : 1 ≤ (3 ^ (2 * n - 1) + 1) / 4 := by omega
    nlinarith
  exact ⟨hne_sum, hodd, hne_sq⟩

/-- Concrete `n = 2` check: `(14, [18, 9, 1], 7)` satisfies `18 + 9 + 1 = 28 ≠ 14` and `Odd 7`. -/
theorem printed_triple_two_not_admissible :
    (3 ^ (2 * 2 - 1) + 1) / 2 = 14 ∧ (3 ^ (2 * 2 - 1) + 3 ^ 2) / 2 = 18 ∧
      (3 ^ (2 * 2 - 1) - 3 ^ 2) / 2 = 9 ∧ (3 ^ (2 * 2 - 1) + 1) / 4 = 7 ∧
      18 + 9 + 1 = 28 ∧ 18 + 9 + 1 ≠ 14 ∧ Odd 7 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, ⟨3, by decide⟩⟩

/-- No group carries a multiplicative HPDF with the printed parameters for any `n ≥ 2`. -/
theorem not_isMulHPDF_printed_triple {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (n : ℕ) (hn : 2 ≤ n) (B : Fin 3 → Finset G) :
    ¬ IsMulHPDF ![(3 ^ (2 * n - 1) + 3 ^ n) / 2, (3 ^ (2 * n - 1) - 3 ^ n) / 2, 1]
      ((3 ^ (2 * n - 1) + 1) / 4) B := by
  intro hB
  have hsum := hB.1.sum_eq_card
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, hB.2] at hsum
  have hmod8 := three_pow_two_mul_sub_one_mod_eight (by omega : 1 ≤ n)
  have hlt := three_pow_lt_two_mul_sub_one hn
  have hmodA : 3 ^ (2 * n - 1) % 2 = 1 := three_pow_mod_two (2 * n - 1)
  have hmodB : 3 ^ n % 2 = 1 := three_pow_mod_two n
  omega

/-- No additive group carries an HPDF with the printed parameters for any `n ≥ 2`. -/
theorem not_isHPDF_printed_triple {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
    (n : ℕ) (hn : 2 ≤ n) (B : Fin 3 → Finset G) :
    ¬ IsHPDF ![(3 ^ (2 * n - 1) + 3 ^ n) / 2, (3 ^ (2 * n - 1) - 3 ^ n) / 2, 1]
      ((3 ^ (2 * n - 1) + 1) / 4) B := by
  intro hB
  exact not_isMulHPDF_printed_triple n hn
    (fun i ↦ (B i).map Multiplicative.ofAdd.toEmbedding) (isMulHPDF_map_ofAdd_iff.mpr hB)

/-- For every `n ≥ 2`, the repaired triple `(3^(2n-1)+1, [(3^(2n-1)+3^n)/2, (3^(2n-1)-3^n)/2, 1],
(3^(2n-1)+1)/2)` satisfies every admissibility condition (`v = 2 * l`, `k₁ + k₂ + 1 = v`,
`k₁^2 + k₂^2 + 1^2 = l*(2*l+1)`, `Even l`, and `IsSquare (2 * l * (2 * 1 + 1) - 3 * 1^2)`). -/
theorem repaired_triple_admissible (n : ℕ) (hn : 2 ≤ n) :
    let v := 3 ^ (2 * n - 1) + 1
    let k₁ := (3 ^ (2 * n - 1) + 3 ^ n) / 2
    let k₂ := (3 ^ (2 * n - 1) - 3 ^ n) / 2
    let l := (3 ^ (2 * n - 1) + 1) / 2
    0 < k₁ ∧ 0 < k₂ ∧ v = 2 * l ∧ k₁ + k₂ + 1 = v ∧
      k₁ ^ 2 + k₂ ^ 2 + 1 ^ 2 = l * (2 * l + 1) ∧ Even l ∧
      2 * l * (2 * 1 + 1) - 3 * 1 ^ 2 = (3 ^ n) ^ 2 ∧
      IsSquare (2 * l * (2 * 1 + 1) - 3 * 1 ^ 2) := by
  dsimp only
  have hmod8 := three_pow_two_mul_sub_one_mod_eight (by omega : 1 ≤ n)
  have hlt := three_pow_lt_two_mul_sub_one hn
  have hmodA : 3 ^ (2 * n - 1) % 2 = 1 := three_pow_mod_two (2 * n - 1)
  have hmodB : 3 ^ n % 2 = 1 := three_pow_mod_two n
  have hge3 : 3 ≤ 3 ^ (2 * n - 1) := by
    calc
      3 = 3 ^ 1 := by decide
      _ ≤ 3 ^ (2 * n - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hge1 : 1 ≤ 3 ^ n := Nat.one_le_pow n 3 (by decide)
  let k₁ : ℕ := (3 ^ (2 * n - 1) + 3 ^ n) / 2
  let k₂ : ℕ := (3 ^ (2 * n - 1) - 3 ^ n) / 2
  let l : ℕ := (3 ^ (2 * n - 1) + 1) / 2
  have hk₁_pos : 0 < k₁ := Nat.div_pos (by omega) (by decide)
  have hk₂_pos : 0 < k₂ := Nat.div_pos (by omega) (by decide)
  have hv_eq : 3 ^ (2 * n - 1) + 1 = 2 * l := by dsimp only [l]; omega
  have hsum : k₁ + k₂ + 1 = 3 ^ (2 * n - 1) + 1 := by dsimp only [k₁, k₂]; omega
  have heven : Even l := ⟨2 * (3 ^ (2 * n - 1) / 8) + 1, by dsimp only [l]; omega⟩
  have hpow : (3 ^ n) ^ 2 = 3 * 3 ^ (2 * n - 1) := by
    rw [← pow_mul, show n * 2 = (2 * n - 1) + 1 by omega, pow_succ']
  have hsq_eq : 2 * l * (2 * 1 + 1) - 3 * 1 ^ 2 = (3 ^ n) ^ 2 := by
    rw [hpow]; dsimp only [l]; omega
  have hsum_sq : k₁ ^ 2 + k₂ ^ 2 + 1 ^ 2 = l * (2 * l + 1) := by
    have hk₁z : 2 * (k₁ : ℤ) = (3 ^ (2 * n - 1) : ℕ) + (3 ^ n : ℕ) := by
      dsimp only [k₁]; omega
    have hk₂z : 2 * (k₂ : ℤ) = (3 ^ (2 * n - 1) : ℕ) - (3 ^ n : ℕ) := by
      dsimp only [k₂]; omega
    have hlz : 2 * (l : ℤ) = (3 ^ (2 * n - 1) : ℕ) + 1 := by dsimp only [l]; omega
    have hpowz : ((3 ^ n : ℕ) : ℤ) ^ 2 = 3 * ((3 ^ (2 * n - 1) : ℕ) : ℤ) := by
      exact_mod_cast hpow
    have h4 : 4 * ((k₁ : ℤ) ^ 2 + (k₂ : ℤ) ^ 2 + 1 ^ 2) =
        4 * ((l : ℤ) * (2 * (l : ℤ) + 1)) := by
      calc
        4 * ((k₁ : ℤ) ^ 2 + (k₂ : ℤ) ^ 2 + 1 ^ 2)
            = (2 * (k₁ : ℤ)) ^ 2 + (2 * (k₂ : ℤ)) ^ 2 + 4 := by ring
        _ = (((3 ^ (2 * n - 1) : ℕ) : ℤ) + ((3 ^ n : ℕ) : ℤ)) ^ 2 +
              (((3 ^ (2 * n - 1) : ℕ) : ℤ) - ((3 ^ n : ℕ) : ℤ)) ^ 2 + 4 := by
            rw [hk₁z, hk₂z]
        _ = 2 * (((3 ^ (2 * n - 1) : ℕ) : ℤ)) ^ 2 + 2 * (((3 ^ n : ℕ) : ℤ)) ^ 2 + 4 := by ring
        _ = 2 * (((3 ^ (2 * n - 1) : ℕ) : ℤ)) ^ 2 +
              6 * ((3 ^ (2 * n - 1) : ℕ) : ℤ) + 4 := by rw [hpowz]; ring
        _ = (((3 ^ (2 * n - 1) : ℕ) : ℤ) + 1) *
              (2 * (((3 ^ (2 * n - 1) : ℕ) : ℤ) + 1) + 2) := by ring
        _ = 4 * ((l : ℤ) * (2 * (l : ℤ) + 1)) := by rw [← hlz]; ring
    have hZ : (k₁ : ℤ) ^ 2 + (k₂ : ℤ) ^ 2 + 1 ^ 2 = (l : ℤ) * (2 * (l : ℤ) + 1) := by linarith
    exact_mod_cast hZ
  exact ⟨hk₁_pos, hk₂_pos, hv_eq, hsum, hsum_sq, heven, hsq_eq,
    ⟨3 ^ n, by rw [hsq_eq, sq]⟩⟩

end ErratumAdmissibleTriple

/-! ### 2. Ma's PDS Dichotomy: Counterexamples and Repaired Statement -/

section MaLemma

private lemma not_isSquare_int_of_natAbs_lt {z : ℤ} {bound : ℕ}
    (hbound : ∀ r : ℕ, r ≤ bound → (r : ℤ) * r ≠ z)
    (hlarge : (bound + 1 : ℤ) * (bound + 1) > z) : ¬ IsSquare z := by
  rintro ⟨r, hr⟩
  have hr_eq : (r.natAbs : ℤ) * r.natAbs = z := by
    rw [← Int.natAbs_mul_self]; simpa [sq] using hr.symm
  have hle : r.natAbs ≤ bound := by
    by_contra hgt
    have h1 : (bound + 1 : ℤ) ≤ r.natAbs := by omega
    have h2 : (bound + 1 : ℤ) * (bound + 1) ≤ (r.natAbs : ℤ) * r.natAbs := by nlinarith
    omega
  exact hbound r.natAbs hle hr_eq

/-- Counterexample 1 to the unrestricted PDS dichotomy: `{1, 2, 4} ⊆ ZMod 7` is a `(7, 3, 1, 1)`-PDS
containing `0` outside the set (`0 ∉ {1, 2, 4}`) with non-square discriminant `8` (failing
negation-closure), yet `7 ≠ 4 * t + 1` for all `t : ℤ`. -/
theorem counterexample_ma_zmod_seven :
    ({1, 2, 4} : Finset (ZMod 7)).IsPartialDifferenceSet 7 3 1 1 ∧
      (0 : ZMod 7) ∉ ({1, 2, 4} : Finset (ZMod 7)) ∧
      Finset.pdsDiscriminant 3 1 1 = 8 ∧
      ¬ IsSquare (Finset.pdsDiscriminant 3 1 1) ∧
      ∀ t : ℤ, (7 : ℤ) = 4 * t + 1 → False := by
  refine ⟨?_, by decide, by decide, ?_, fun t ht ↦ by omega⟩
  · rw [Finset.isPartialDifferenceSet_same_iff_isDifferenceSet]
    exact Finset.isDifferenceSet_paleySevenDiffSet
  · rw [show Finset.pdsDiscriminant 3 1 1 = 8 by decide]
    refine not_isSquare_int_of_natAbs_lt (bound := 2) (fun r hr ↦ ?_) (by decide)
    interval_cases r <;> decide

/-- Counterexample 2 to the unrestricted PDS dichotomy: `{0, 1, 3, 4, 9, 10, 12} ⊆ ZMod 13` is a
negation-closed `(13, 7, 4, 3)`-PDS with non-square discriminant `17` (failing `0 ∉ B`), yet no
`t : ℤ` satisfies `13 = 4 * t + 1` and `7 = 2 * t`. -/
theorem counterexample_ma_zmod_thirteen :
    ({0, 1, 3, 4, 9, 10, 12} : Finset (ZMod 13)).IsPartialDifferenceSet 13 7 4 3 ∧
      ({0, 1, 3, 4, 9, 10, 12} : Finset (ZMod 13)).IsNegClosed ∧
      Finset.pdsDiscriminant 7 4 3 = 17 ∧
      ¬ IsSquare (Finset.pdsDiscriminant 7 4 3) ∧
      ¬ ∃ t : ℤ, (13 : ℤ) = 4 * t + 1 ∧ (7 : ℤ) = 2 * t := by
  refine ⟨?_, ?_, by decide, ?_, fun ⟨t, ht1, ht2⟩ ↦ by omega⟩
  · rw [Finset.isPartialDifferenceSet_iff, ZMod.card 13]; decide
  · rw [Finset.isNegClosed_iff]; decide
  · rw [show Finset.pdsDiscriminant 7 4 3 = 17 by decide]
    refine not_isSquare_int_of_natAbs_lt (bound := 4) (fun r hr ↦ ?_) (by decide)
    interval_cases r <;> decide

/-- Counterexample 3 to the unrestricted PDS dichotomy: `∅ ⊆ Unit` is a regular `(1, 0, 0, 1)`-PDS
with non-square discriminant `-3` (failing `Nontrivial G`), yet no `t : ℤ` satisfies
`(1, 0, 0, 1) = (4t + 1, 2t, t - 1, t)`. -/
theorem counterexample_ma_unit :
    (∅ : Finset Unit).IsRegularPDS 1 0 0 1 ∧
      Finset.pdsDiscriminant 0 0 1 = -3 ∧
      ¬ IsSquare (Finset.pdsDiscriminant 0 0 1) ∧
      ¬ ∃ t : ℤ, (1 : ℤ) = 4 * t + 1 ∧ (0 : ℤ) = 2 * t ∧ (0 : ℤ) = t - 1 ∧ (1 : ℤ) = t := by
  refine ⟨?_, by decide, ?_, fun ⟨t, ht1, _, _, ht4⟩ ↦ by omega⟩
  · rw [Finset.isRegularPDS_iff, Finset.isPartialDifferenceSet_iff, Finset.isNegClosed_iff]
    refine ⟨⟨by simp, by decide, fun g hg ↦ False.elim (hg (Subsingleton.elim g 0))⟩,
      by decide, by decide⟩
  · rw [show Finset.pdsDiscriminant 0 0 1 = -3 by decide]
    rintro ⟨r, hr⟩
    nlinarith

private def cayleyGraph {G : Type*} [Group G] {D : Finset G}
    (h1 : (1 : G) ∉ D) (hinv : D.IsInvClosed) : SimpleGraph G where
  Adj x y := x * y⁻¹ ∈ D
  symm := ⟨fun x y hxy ↦ by simpa [mul_inv_rev] using hinv hxy⟩
  loopless := ⟨fun x hx ↦ by rw [mul_inv_cancel] at hx; exact h1 hx⟩

private lemma cayleyGraph_isSRGWith {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {v k l m : ℕ} {D : Finset G} (hD : D.IsRegularMulPDS v k l m) :
    let _ := Classical.decRel (cayleyGraph hD.one_notMem hD.isInvClosed).Adj
    (cayleyGraph hD.one_notMem hD.isInvClosed).IsSRGWith v k l m := by
  classical
  let Γ := cayleyGraph hD.one_notMem hD.isInvClosed
  have hAdj : ∀ a b : G, Γ.Adj a b ↔ a * b⁻¹ ∈ D := fun _ _ ↦ Iff.rfl
  have hcommon : ∀ x y : G,
      Fintype.card (Γ.commonNeighbors x y) = Finset.mulDiffCount D D (x * y⁻¹) := by
    intro x y
    rw [← Set.toFinset_card, Finset.mulDiffCount_def]
    have hset : (Γ.commonNeighbors x y).toFinset =
        (Finset.univ : Finset G).filter fun z ↦ x * z⁻¹ ∈ D ∧ y * z⁻¹ ∈ D := by
      ext z; simp only [Set.mem_toFinset, SimpleGraph.mem_commonNeighbors, hAdj, mem_filter,
        mem_univ, true_and]
    rw [hset]
    refine Finset.card_bij (fun z _ ↦ (x * z⁻¹, y * z⁻¹)) ?_ ?_ ?_
    · intro z hz
      rw [mem_filter] at hz
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hz.2.1, hz.2.2⟩, by simp⟩
    · intro z₁ _ z₂ _ heq
      injection heq with h1 _
      exact inv_injective (mul_left_cancel h1)
    · rintro ⟨a, b⟩ hab
      rw [mem_filter, mem_product] at hab
      have hyx : y * x⁻¹ = b * a⁻¹ := by
        simpa [mul_inv_rev] using (congrArg (·⁻¹) hab.2).symm
      have hcalc : y * (a⁻¹ * x)⁻¹ = b := by
        rw [mul_inv_rev, inv_inv, ← mul_assoc, hyx, mul_assoc, inv_mul_cancel, mul_one]
      refine ⟨a⁻¹ * x, mem_filter.mpr ⟨mem_univ _, ?_, hcalc ▸ hab.1.2⟩,
        Prod.ext (by simp) hcalc⟩
      simpa [mul_assoc] using hab.1.1
  refine ⟨hD.1.card_group, fun x ↦ ?_, fun x y hxy ↦ ?_, fun x y hne hnadj ↦ ?_⟩
  · rw [← Γ.card_neighborFinset_eq_degree]
    refine (Finset.card_bij (fun y _ ↦ x * y⁻¹) ?_ ?_ ?_).trans hD.1.card
    · intro y hy
      rw [SimpleGraph.mem_neighborFinset] at hy
      exact hy
    · intro y₁ _ y₂ _ heq
      exact inv_injective (mul_left_cancel heq)
    · intro d hd
      exact ⟨d⁻¹ * x, (Γ.mem_neighborFinset x (d⁻¹ * x)).mpr
        (by simpa [hAdj, mul_assoc] using hd), by simp⟩
  · rw [hcommon x y]
    have hne1 : x * y⁻¹ ≠ 1 := fun h ↦ hD.one_notMem (h ▸ hxy)
    exact hD.1.mulDiffCount_eq_of_mem hne1 hxy
  · rw [hcommon x y]
    have hne1 : x * y⁻¹ ≠ 1 := fun h ↦ hne (mul_inv_eq_one.mp h)
    exact hD.1.mulDiffCount_eq_of_notMem hne1 hnadj

private lemma isRegularMulPDS_srg_spectral_eq
    {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {v k l m : ℕ} {D : Finset G} (hD : D.IsRegularMulPDS v k l m)
    (hm : 0 < m) (hkv : k + 1 < v) :
    0 < Finset.pdsDiscriminant k l m ∧
      ∃ f : ℕ,
        (2 * (k : ℝ) + ((v : ℝ) - 1) * ((l : ℝ) - (m : ℝ))) =
          (((v : ℤ) - 1 - 2 * (f : ℤ) : ℤ) : ℝ) *
            Real.sqrt ((Finset.pdsDiscriminant k l m : ℤ) : ℝ) := by
  classical
  let Γ := cayleyGraph hD.one_notMem hD.isInvClosed
  have hΓ : Γ.IsSRGWith v k l m := cayleyGraph_isSRGWith hD
  have hdisc_eq : SimpleGraph.srgDiscriminant k l m = ((Finset.pdsDiscriminant k l m : ℤ) : ℝ) := by
    rw [SimpleGraph.srgDiscriminant_def, Finset.pdsDiscriminant_def]
    push_cast; ring
  have hΔ_posR : 0 < ((Finset.pdsDiscriminant k l m : ℤ) : ℝ) := by
    rw [← hdisc_eq]; exact hΓ.srgDiscriminant_pos hm hkv
  have hΔ_pos : 0 < Finset.pdsDiscriminant k l m := by exact_mod_cast hΔ_posR
  have hsqrt_ne : Real.sqrt ((Finset.pdsDiscriminant k l m : ℤ) : ℝ) ≠ 0 :=
    (Real.sqrt_pos.mpr hΔ_posR).ne'
  have hmult := hΓ.eigenvalueMultiplicity_srgEigPos_eq hm hkv
  rw [hdisc_eq] at hmult
  refine ⟨hΔ_pos, Γ.eigenvalueMultiplicity (SimpleGraph.srgEigPos k l m), ?_⟩
  push_cast
  have heq : (2 * (k : ℝ) + ((v : ℝ) - 1) * ((l : ℝ) - (m : ℝ))) /
      Real.sqrt ((Finset.pdsDiscriminant k l m : ℤ) : ℝ) =
      ((v : ℝ) - 1 - 2 * (Γ.eigenvalueMultiplicity (SimpleGraph.srgEigPos k l m) : ℝ)) := by
    linarith [hmult]
  exact (div_eq_iff hsqrt_ne).mp heq

/-- **Repaired Ma's PDS dichotomy (multiplicative)**: if `D` is a regular `(v, k, l, m)`-partial
difference set in a nontrivial finite group `G` and `pdsDiscriminant k l m = (l - m)^2 + 4(k - m)`
is not a square in `ℤ`, then `(v, k, l, m) = (4 * t + 1, 2 * t, t - 1, t)` for some `t > 0`. -/
theorem IsRegularMulPDS.params_eq_of_not_isSquare
    {G : Type*} [Group G] [Fintype G] [DecidableEq G] [Nontrivial G]
    {v k l m : ℕ} {D : Finset G} (hD : D.IsRegularMulPDS v k l m)
    (hnsq : ¬ IsSquare (Finset.pdsDiscriminant k l m)) :
    ∃ t : ℕ, 0 < t ∧ v = 4 * t + 1 ∧ k = 2 * t ∧ l = t - 1 ∧ m = t := by
  have hv_gt1 : 1 < v := by rw [← hD.1.card_group]; exact Fintype.one_lt_card
  have hk_lt : k < v := hD.card_lt
  by_cases hk0 : k = 0
  · subst hk0
    have hD_empty : D = ∅ := Finset.card_eq_zero.mp hD.1.card
    obtain ⟨g, hg⟩ := exists_ne (1 : G)
    have hm0 : m = 0 := by
      have hm_eq := hD.1.mulDiffCount_eq_of_notMem hg (by rw [hD_empty]; exact notMem_empty g)
      rw [hD_empty, Finset.mulDiffCount_empty_left] at hm_eq
      exact hm_eq.symm
    subst hm0
    exfalso; apply hnsq
    refine ⟨(l : ℤ), ?_⟩
    rw [Finset.pdsDiscriminant_def]
    push_cast; ring
  have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
  by_cases hk_top : k = v - 1
  · have hsub : D ⊆ (Finset.univ : Finset G).erase 1 :=
      fun x hx ↦ Finset.mem_erase.mpr ⟨fun h ↦ hD.one_notMem (h ▸ hx), Finset.mem_univ x⟩
    have hcard_le : #((Finset.univ : Finset G).erase 1) ≤ #D := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ (1 : G)), Finset.card_univ,
        hD.1.card_group, hD.1.card, hk_top]
    have hD_eq : D = (Finset.univ : Finset G).erase 1 :=
      Finset.eq_of_subset_of_card_le hsub hcard_le
    obtain ⟨g, hg⟩ := Finset.card_pos.mp (by rw [hD.1.card, hk_top]; omega : 0 < #D)
    have hg1 : g ≠ 1 := fun h ↦ hD.one_notMem (h ▸ hg)
    have hDS := Finset.isMulDifferenceSet_univ_erase (1 : G)
    have hl_eq : l = v - 2 := by
      have h1 := hD.1.mulDiffCount_eq_of_mem hg1 hg
      have h2 := hDS.mulDiffCount_eq hg1
      rw [← hD_eq, h1, hD.1.card_group] at h2
      exact h2
    exfalso; apply hnsq
    refine ⟨(v : ℤ) - (m : ℤ), ?_⟩
    rw [Finset.pdsDiscriminant_def, hk_top, hl_eq]
    have h1v : 1 ≤ v := by omega
    have h2v : 2 ≤ v := by omega
    push_cast [Nat.cast_sub h1v, Nat.cast_sub h2v]
    ring
  have hkv : k + 1 < v := by omega
  by_cases hm0 : m = 0
  · subst hm0
    have hcnt := hD.counting_eq
    simp only [mul_zero, add_zero] at hcnt
    have hl_eq : l = k - 1 := (Nat.eq_of_mul_eq_mul_left hk_pos hcnt).symm
    exfalso; apply hnsq
    refine ⟨(k : ℤ) + 1, ?_⟩
    rw [Finset.pdsDiscriminant_def, hl_eq]
    push_cast [Nat.cast_sub hk_pos]
    ring
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
  obtain ⟨hΔ_pos, f, hspec⟩ := isRegularMulPDS_srg_spectral_eq hD hm_pos hkv
  let d : ℕ := (Finset.pdsDiscriminant k l m).toNat
  have hd_cast : (d : ℤ) = Finset.pdsDiscriminant k l m := Int.toNat_of_nonneg hΔ_pos.le
  have hnsq_d : ¬ IsSquare d := fun ⟨r, hr⟩ ↦ hnsq ⟨(r : ℤ), by
    rw [← hd_cast, hr]; push_cast; rfl⟩
  have hirr : Irrational (Real.sqrt d) := irrational_sqrt_natCast_iff.mpr hnsq_d
  have hc_zero : 2 * (k : ℤ) + ((v : ℤ) - 1) * ((l : ℤ) - (m : ℤ)) = 0 := by
    by_contra hc_ne
    let c : ℤ := 2 * (k : ℤ) + ((v : ℤ) - 1) * ((l : ℤ) - (m : ℤ))
    let q : ℤ := (v : ℤ) - 1 - 2 * (f : ℤ)
    have hdR : (d : ℝ) = ((Finset.pdsDiscriminant k l m : ℤ) : ℝ) := by exact_mod_cast hd_cast
    have hc_eq : (c : ℝ) = (q : ℝ) * Real.sqrt d := by
      dsimp only [c, q]; rw [hdR]; push_cast at hspec ⊢; exact hspec
    have hq_ne : q ≠ 0 := by
      intro hq0
      rw [hq0, Int.cast_zero, zero_mul] at hc_eq
      exact hc_ne (Int.cast_injective (α := ℝ) (by simpa [c] using hc_eq))
    have hsqrt_rat : Real.sqrt d = (c : ℝ) / (q : ℝ) := by
      rw [hc_eq, mul_div_cancel_left₀ _ (Int.cast_ne_zero.mpr hq_ne)]
    exact hirr ⟨(c : ℚ) / (q : ℚ), by push_cast; exact hsqrt_rat.symm⟩
  have hmul_eq : ((v : ℤ) - 1) * ((m : ℤ) - (l : ℤ)) = 2 * (k : ℤ) := by linarith
  have hm_sub_l_pos : 0 < (m : ℤ) - (l : ℤ) := by nlinarith
  have hm_sub_l_lt : (m : ℤ) - (l : ℤ) < 2 := by nlinarith
  have hm_sub_l : (m : ℤ) - (l : ℤ) = 1 := by omega
  rw [hm_sub_l, mul_one] at hmul_eq
  have hv_eq : v = 2 * k + 1 := by omega
  have hcnt := congrArg (Nat.cast (R := ℤ)) hD.counting_add_eq
  push_cast [Nat.cast_sub hk_pos, Nat.cast_sub (by omega : 1 ≤ v)] at hcnt
  have hkm : (k : ℤ) * (k : ℤ) = (k : ℤ) * (2 * (m : ℤ)) := by
    rw [show (v : ℤ) - 1 = 2 * (k : ℤ) by omega, show (l : ℤ) = (m : ℤ) - 1 by omega] at hcnt
    linear_combination hcnt
  have hk_eq : k = 2 * m := by
    have hk_ne : (k : ℤ) ≠ 0 := by omega
    exact Int.ofNat.inj (mul_left_cancel₀ hk_ne hkm)
  refine ⟨m, hm_pos, by omega, hk_eq, by omega, rfl⟩

/-- **Repaired Ma's PDS dichotomy (additive)**: if `D` is a regular `(v, k, l, m)`-partial
difference set in a nontrivial finite additive group `G` and `pdsDiscriminant k l m` is not a square
in `ℤ`, then `(v, k, l, m) = (4 * t + 1, 2 * t, t - 1, t)` for some `t > 0`. -/
theorem IsRegularPDS.params_eq_of_not_isSquare
    {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G] [Nontrivial G]
    {v k l m : ℕ} {D : Finset G} (hD : D.IsRegularPDS v k l m)
    (hnsq : ¬ IsSquare (Finset.pdsDiscriminant k l m)) :
    ∃ t : ℕ, 0 < t ∧ v = 4 * t + 1 ∧ k = 2 * t ∧ l = t - 1 ∧ m = t := by
  have : Nontrivial (Multiplicative G) := Multiplicative.ofAdd.nontrivial
  exact IsRegularMulPDS.params_eq_of_not_isSquare
    (Finset.isRegularMulPDS_map_ofAdd_iff.mpr hD) hnsq

/-- Benchmark for repaired Ma's dichotomy: `{1, 4} ⊆ ZMod 5` has `t = 1`
(`(5, 2, 0, 1) = (4*1 + 1, 2*1, 1 - 1, 1)`). -/
theorem paleyFive_params_eq :
    ∃ t : ℕ, 0 < t ∧ 5 = 4 * t + 1 ∧ 2 = 2 * t ∧ 0 = t - 1 ∧ 1 = t := by
  have : Nontrivial (ZMod 5) := ⟨⟨0, 1, by decide⟩⟩
  exact IsRegularPDS.params_eq_of_not_isSquare Finset.isRegularPDS_paleyFive (by
    intro hsq
    exact Finset.not_isTypeIIPDS_paleyFive ⟨Finset.isRegularPDS_paleyFive, hsq⟩)

end MaLemma

/-! ### 3. Three-Block PDFs with a Block of Size `1` -/

section ThreeBlockOne

private lemma mulDiffCount_union_left_disj {G : Type*} [Group G] [DecidableEq G]
    {A₁ A₂ B : Finset G} (hdisj : Disjoint A₁ A₂) (g : G) :
    Finset.mulDiffCount (A₁ ∪ A₂) B g =
      Finset.mulDiffCount A₁ B g + Finset.mulDiffCount A₂ B g := by
  simp only [Finset.mulDiffCount_def]
  rw [show ((A₁ ∪ A₂) ×ˢ B).filter (fun p ↦ p.1 * p.2⁻¹ = g) = (A₁ ×ˢ B).filter
      (fun p ↦ p.1 * p.2⁻¹ = g) ∪ (A₂ ×ˢ B).filter (fun p ↦ p.1 * p.2⁻¹ = g) from by
    ext ⟨a, b⟩; simp only [mem_filter, mem_product, mem_union]; tauto]
  refine card_union_of_disjoint (Finset.disjoint_left.mpr fun ⟨a, b⟩ h₁ h₂ ↦ ?_)
  exact Finset.disjoint_left.mp hdisj
    (mem_product.mp (mem_filter.mp h₁).1).1 (mem_product.mp (mem_filter.mp h₂).1).1

private lemma mulDiffCount_union_right_disj {G : Type*} [Group G] [DecidableEq G]
    {A B₁ B₂ : Finset G} (hdisj : Disjoint B₁ B₂) (g : G) :
    Finset.mulDiffCount A (B₁ ∪ B₂) g =
      Finset.mulDiffCount A B₁ g + Finset.mulDiffCount A B₂ g := by
  simp only [Finset.mulDiffCount_def]
  rw [show (A ×ˢ (B₁ ∪ B₂)).filter (fun p ↦ p.1 * p.2⁻¹ = g) = (A ×ˢ B₁).filter
      (fun p ↦ p.1 * p.2⁻¹ = g) ∪ (A ×ˢ B₂).filter (fun p ↦ p.1 * p.2⁻¹ = g) from by
    ext ⟨a, b⟩; simp only [mem_filter, mem_product, mem_union]; tauto]
  refine card_union_of_disjoint (Finset.disjoint_left.mpr fun ⟨a, b⟩ h₁ h₂ ↦ ?_)
  exact Finset.disjoint_left.mp hdisj
    (mem_product.mp (mem_filter.mp h₁).1).2 (mem_product.mp (mem_filter.mp h₂).1).2

private lemma mulDiffCount_singleton_right {G : Type*} [Group G] [DecidableEq G]
    (B : Finset G) (g : G) :
    Finset.mulDiffCount B ({1} : Finset G) g = if g ∈ B then 1 else 0 := by
  rw [Finset.mulDiffCount_def]
  split_ifs with hg
  · have hfilt : ((B ×ˢ ({1} : Finset G)).filter fun p ↦ p.1 * p.2⁻¹ = g) = {(g, 1)} := by
      ext ⟨a, b⟩; simp only [mem_filter, mem_product, mem_singleton, Prod.ext_iff]
      constructor
      · rintro ⟨⟨_, rfl⟩, hab⟩; exact ⟨by simpa using hab, rfl⟩
      · rintro ⟨rfl, rfl⟩; exact ⟨⟨hg, rfl⟩, by simp⟩
    rw [hfilt, card_singleton]
  · have hfilt : ((B ×ˢ ({1} : Finset G)).filter fun p ↦ p.1 * p.2⁻¹ = g) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      rintro ⟨a, b⟩ hab heq
      rw [mem_product, mem_singleton] at hab
      rcases hab with ⟨ha, rfl⟩
      simp only [inv_one, mul_one] at heq
      exact hg (heq ▸ ha)
    rw [hfilt, card_empty]

private lemma mulDiffCount_singleton_left {G : Type*} [Group G] [DecidableEq G]
    (B : Finset G) (g : G) :
    Finset.mulDiffCount ({1} : Finset G) B g = if g⁻¹ ∈ B then 1 else 0 := by
  rw [Finset.mulDiffCount_def]
  split_ifs with hg
  · have hfilt : ((({1} : Finset G) ×ˢ B).filter fun p ↦ p.1 * p.2⁻¹ = g) = {(1, g⁻¹)} := by
      ext ⟨a, b⟩; simp only [mem_filter, mem_product, mem_singleton, Prod.ext_iff]
      constructor
      · rintro ⟨⟨rfl, _⟩, hab⟩
        exact ⟨rfl, inv_injective (by simpa using hab)⟩
      · rintro ⟨rfl, rfl⟩; exact ⟨⟨rfl, hg⟩, by simp⟩
    rw [hfilt, card_singleton]
  · have hfilt : ((({1} : Finset G) ×ˢ B).filter fun p ↦ p.1 * p.2⁻¹ = g) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      rintro ⟨a, b⟩ hab heq
      rw [mem_product, mem_singleton] at hab
      rcases hab with ⟨rfl, hb⟩
      have hb' : b = g⁻¹ := inv_injective (by simpa using heq)
      exact hg (hb' ▸ hb)
    rw [hfilt, card_empty]

private lemma isMulPDF_three_swap {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {k₁ k₂ l : ℕ} {B₁ B₂ C : Finset G} (hB : IsMulPDF ![k₁, k₂, 1] l ![B₁, B₂, C]) :
    IsMulPDF ![k₂, k₁, 1] l ![B₂, B₁, C] := by
  have hperm := (isMulPDF_comp_equiv_iff (Equiv.swap (0 : Fin 3) 1)).mpr hB
  rwa [show ![k₁, k₂, 1] ∘ ⇑(Equiv.swap (0 : Fin 3) 1) = ![k₂, k₁, 1] by
      ext i; fin_cases i <;> rfl,
    show (![B₁, B₂, C] : Fin 3 → Finset G) ∘ ⇑(Equiv.swap (0 : Fin 3) 1) = ![B₂, B₁, C] by
      ext i; fin_cases i <;> rfl] at hperm

private lemma three_block_one_isMulPDF_master {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {k₁ k₂ l v : ℕ} {B₁ B₂ : Finset G}
    (hB : IsMulPDF ![k₁, k₂, 1] l ![B₁, B₂, {1}]) (hv : Fintype.card G = v) :
    (∀ g : G, g ≠ 1 → v + 2 * Finset.mulDiffCount B₁ B₁ g =
      2 * k₁ + l + (if g ∈ B₂ then 1 else 0) + (if g⁻¹ ∈ B₂ then 1 else 0)) ∧
    (∀ g : G, g ≠ 1 → (g ∉ B₁ ↔ g ∈ B₂)) := by
  have h1B₁ : (1 : G) ∉ B₁ :=
    Finset.disjoint_right.mp (hB.2.2.1 (by decide : (0 : Fin 3) ≠ 2)) (mem_singleton_self 1)
  have h1B₂ : (1 : G) ∉ B₂ :=
    Finset.disjoint_right.mp (hB.2.2.1 (by decide : (1 : Fin 3) ≠ 2)) (mem_singleton_self 1)
  have hdisj12 : Disjoint B₁ B₂ := hB.2.2.1 (by decide : (0 : Fin 3) ≠ 1)
  have hdisj21 : Disjoint B₂ {1} := hB.2.2.1 (by decide : (1 : Fin 3) ≠ 2)
  have hcov : ∀ x : G, x ∈ B₁ ∨ x ∈ B₂ ∨ x = 1 := by
    intro x
    have hx : x ∈ Finset.univ.biUnion (![B₁, B₂, {1}] : Fin 3 → Finset G) := by
      rw [hB.2.2.2]; exact mem_univ x
    rcases mem_biUnion.mp hx with ⟨i, -, hi⟩
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr (Or.inl hi)
    · exact Or.inr (Or.inr (mem_singleton.mp hi))
  have hcompl_eq : Finset.univ \ B₁ = B₂ ∪ {1} := by
    ext x
    simp only [mem_sdiff, mem_univ, true_and, mem_union, mem_singleton]
    rcases hcov x with hx1 | hx2 | rfl
    · refine iff_of_false (not_not.mpr hx1) ?_
      rintro (hx2 | rfl)
      · exact Finset.disjoint_left.mp hdisj12 hx1 hx2
      · exact h1B₁ hx1
    · exact ⟨fun _ ↦ Or.inl hx2, fun _ ↦ Finset.disjoint_right.mp hdisj12 hx2⟩
    · exact ⟨fun _ ↦ Or.inr rfl, fun _ ↦ h1B₁⟩
  have hB₁_card : #B₁ = k₁ := by simpa using hB.1.1 0
  refine ⟨fun g hg ↦ ?_, fun g hg ↦ ?_⟩
  · have hs : Finset.mulDiffCount ({1} : Finset G) ({1} : Finset G) g = 0 := by
      rw [Finset.mulDiffCount_singleton]
      split_ifs with h
      · exact absurd (by simpa using h) hg.symm
      · rfl
    have hcompl := mulDiffCount_compl_add B₁ g
    rw [hv, hB₁_card, hcompl_eq, mulDiffCount_union_left_disj hdisj21,
      mulDiffCount_union_right_disj hdisj21, mulDiffCount_union_right_disj hdisj21,
      mulDiffCount_singleton_right, mulDiffCount_singleton_left, hs] at hcompl
    have hpdf := hB.1.2 g hg
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one] at hpdf
    change Finset.mulDiffCount B₁ B₁ g + Finset.mulDiffCount B₂ B₂ g +
      Finset.mulDiffCount ({1} : Finset G) ({1} : Finset G) g = l at hpdf
    rw [hs, add_zero] at hpdf
    omega
  · constructor
    · intro hgn
      rcases hcov g with h1 | h2 | h3
      · exact False.elim (hgn h1)
      · exact h2
      · exact False.elim (hg h3)
    · intro hg2 hg1
      exact Finset.disjoint_left.mp hdisj12 hg1 hg2

/-- Basic parameter and disjointness properties of a multiplicative `(v, [k₁, k₂, 1], l)`-PDF
whose singleton block is `{1}`: `3 ≤ v`, `l ≤ v - 3` (`l < v`), `1 ∉ B₁`, `1 ∉ B₂`, `0 < k₁`,
`0 < k₂`, `k₁ + k₂ + 1 = v`, and `k₁ * (k₁ - 1) + k₂ * (k₂ - 1) = l * (v - 1)`. -/
theorem three_block_one_isMulPDF_basic {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {k₁ k₂ l v : ℕ} {B₁ B₂ : Finset G}
    (hB : IsMulPDF ![k₁, k₂, 1] l ![B₁, B₂, {1}]) (hv : Fintype.card G = v) :
    3 ≤ v ∧ l ≤ v - 3 ∧ l < v ∧ (1 : G) ∉ B₁ ∧ (1 : G) ∉ B₂ ∧
      0 < k₁ ∧ 0 < k₂ ∧ k₁ + k₂ + 1 = v ∧ k₁ * (k₁ - 1) + k₂ * (k₂ - 1) = l * (v - 1) := by
  have hk₁_eq : #B₁ = k₁ := by simpa using hB.1.1 0
  have hk₂_eq : #B₂ = k₂ := by simpa using hB.1.1 1
  have hk₁ : 0 < k₁ := hk₁_eq ▸ (hB.2.1 0).card_pos
  have hk₂ : 0 < k₂ := hk₂_eq ▸ (hB.2.1 1).card_pos
  have hsum : k₁ + k₂ + 1 = v := by
    have hs : k₁ + k₂ + 1 = Fintype.card G := by
      simpa [Fin.sum_univ_three] using hB.sum_eq_card
    omega
  have hv3 : 3 ≤ v := by omega
  have hsq : k₁ * (k₁ - 1) + k₂ * (k₂ - 1) = l * (v - 1) := by
    have hs : k₁ * (k₁ - 1) + k₂ * (k₂ - 1) + 1 * (1 - 1) = l * (Fintype.card G - 1) := by
      simpa [Fin.sum_univ_three] using hB.sum_mul_sub_one_eq
    rw [hv] at hs
    omega
  have hle : l ≤ v - 3 := by
    have hk₁_le : k₁ - 1 ≤ v - 3 := by omega
    have hk₂_le : k₂ - 1 ≤ v - 3 := by omega
    have hmul1 : k₁ * (k₁ - 1) ≤ k₁ * (v - 3) := Nat.mul_le_mul_left k₁ hk₁_le
    have hmul2 : k₂ * (k₂ - 1) ≤ k₂ * (v - 3) := Nat.mul_le_mul_left k₂ hk₂_le
    have htot : l * (v - 1) ≤ (v - 3) * (v - 1) := by
      calc
        l * (v - 1) = k₁ * (k₁ - 1) + k₂ * (k₂ - 1) := hsq.symm
        _ ≤ k₁ * (v - 3) + k₂ * (v - 3) := Nat.add_le_add hmul1 hmul2
        _ = (k₁ + k₂) * (v - 3) := by ring
        _ = (v - 3) * (v - 1) := by rw [show k₁ + k₂ = v - 1 by omega, mul_comm]
    exact Nat.le_of_mul_le_mul_right htot (by omega : 0 < v - 1)
  have h1B₁ : (1 : G) ∉ B₁ :=
    Finset.disjoint_right.mp (hB.2.2.1 (by decide : (0 : Fin 3) ≠ 2)) (mem_singleton_self 1)
  have h1B₂ : (1 : G) ∉ B₂ :=
    Finset.disjoint_right.mp (hB.2.2.1 (by decide : (1 : Fin 3) ≠ 2)) (mem_singleton_self 1)
  exact ⟨hv3, hle, by omega, h1B₁, h1B₂, hk₁, hk₂, hsum, hsq⟩

/-- Additive version of `three_block_one_isMulPDF_basic`. -/
theorem three_block_one_isPDF_basic {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
    {k₁ k₂ l v : ℕ} {B₁ B₂ : Finset G}
    (hB : IsPDF ![k₁, k₂, 1] l ![B₁, B₂, {0}]) (hv : Fintype.card G = v) :
    3 ≤ v ∧ l ≤ v - 3 ∧ l < v ∧ (0 : G) ∉ B₁ ∧ (0 : G) ∉ B₂ ∧
      0 < k₁ ∧ 0 < k₂ ∧ k₁ + k₂ + 1 = v ∧ k₁ * (k₁ - 1) + k₂ * (k₂ - 1) = l * (v - 1) := by
  have hM : IsMulPDF ![k₁, k₂, 1] l
      ![B₁.map Multiplicative.ofAdd.toEmbedding, B₂.map Multiplicative.ofAdd.toEmbedding, {1}] := by
    have h0 := isMulPDF_map_ofAdd_iff.mpr hB
    rwa [show (fun i ↦ (![B₁, B₂, {0}] i).map Multiplicative.ofAdd.toEmbedding) =
        ![B₁.map Multiplicative.ofAdd.toEmbedding, B₂.map Multiplicative.ofAdd.toEmbedding, {1}] by
      ext i x; fin_cases i <;> simp] at h0
  have hvM : Fintype.card (Multiplicative G) = v :=
    (Fintype.card_congr Multiplicative.ofAdd).symm.trans hv
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := three_block_one_isMulPDF_basic hM hvM
  refine ⟨h1, h2, h3, ?_, ?_, h6, h7, h8, h9⟩
  · simpa using h4
  · simpa using h5

private lemma three_block_one_isMulPDF_of_odd_first {G : Type*} [Group G] [Fintype G]
    [DecidableEq G] {k₁ k₂ l v : ℕ} {B₁ B₂ : Finset G}
    (hB : IsMulPDF ![k₁, k₂, 1] l ![B₁, B₂, {1}]) (hv : Fintype.card G = v)
    (hodd : Odd (v - l)) :
    4 ∣ v - 3 ∧ k₁ = (v - 1) / 2 ∧ k₂ = (v - 1) / 2 ∧ l = (v - 3) / 2 ∧
      B₁.IsMulDifferenceSet v ((v - 1) / 2) ((v - 3) / 4) := by
  obtain ⟨hv3, hlv3, -, h1B₁, h1B₂, hk₁, hk₂, hsum, hsq⟩ :=
    three_block_one_isMulPDF_basic hB hv
  obtain ⟨hmaster, hmem⟩ := three_block_one_isMulPDF_master hB hv
  obtain ⟨r_odd, hr_odd⟩ := hodd
  have hv_sub_l : v = l + (2 * r_odd + 1) := by omega
  have hc_one : ∀ g : G, g ≠ 1 →
      (if g ∈ B₂ then 1 else 0) + (if g⁻¹ ∈ B₂ then 1 else 0) = 1 := by
    intro g hg
    have hm := hmaster g hg
    split_ifs at hm ⊢ <;> omega
  have hk_eq : k₁ = k₂ := by
    rw [← show #B₁ = k₁ by simpa using hB.1.1 0, ← show #B₂ = k₂ by simpa using hB.1.1 1]
    refine Finset.card_bij (fun g _ ↦ g⁻¹) ?_ ?_ ?_
    · intro g hg
      have hg1 : g ≠ 1 := fun h ↦ h1B₁ (h ▸ hg)
      have hc := hc_one g⁻¹ (inv_ne_one.mpr hg1)
      have hnot2 : g ∉ B₂ := fun h ↦ ((hmem g hg1).mpr h) hg
      simp only [inv_inv, hnot2, ↓reduceIte] at hc
      by_contra hnot
      simp only [hnot, ↓reduceIte] at hc
      omega
    · intro x _ y _ heq; exact inv_injective heq
    · intro g hg
      have hg1 : g ≠ 1 := fun h ↦ h1B₂ (h ▸ hg)
      have hc := hc_one g hg1
      simp only [hg, ↓reduceIte] at hc
      have hinv2 : g⁻¹ ∉ B₂ := by intro h; simp only [h, ↓reduceIte] at hc; omega
      refine ⟨g⁻¹, ?_, inv_inv g⟩
      by_contra hnot
      exact hinv2 ((hmem g⁻¹ (inv_ne_one.mpr hg1)).mp hnot)
  have hk₁_val : k₁ = (v - 1) / 2 := by omega
  have hk₂_val : k₂ = (v - 1) / 2 := by omega
  have h2k₁ : 2 * k₁ = v - 1 := by omega
  have hmul : 2 * k₁ * (k₁ - 1) = 2 * k₁ * l := by
    calc
      2 * k₁ * (k₁ - 1) = k₁ * (k₁ - 1) + k₂ * (k₂ - 1) := by rw [← hk_eq]; ring
      _ = l * (v - 1) := hsq
      _ = 2 * k₁ * l := by rw [← h2k₁, mul_comm]
  have hl_val : l = (v - 3) / 2 := by
    have h1 := Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2 * k₁) hmul
    omega
  have hl_even : Even l := by
    have : Nontrivial G := Fintype.one_lt_card_iff_nontrivial.mp (by rw [hv]; omega)
    obtain ⟨g₀, hg₀⟩ := exists_ne (1 : G)
    have hm := hmaster g₀ hg₀
    have hc := hc_one g₀ hg₀
    exact ⟨Finset.mulDiffCount B₁ B₁ g₀, by omega⟩
  have hdvd : 4 ∣ v - 3 := by
    rcases hl_even with ⟨r, hr⟩
    refine ⟨r, ?_⟩
    omega
  refine ⟨hdvd, hk₁_val, hk₂_val, hl_val, hv, ?_, fun g hg ↦ ?_⟩
  · have hB₁_eq : #B₁ = k₁ := by simpa using hB.1.1 0
    omega
  · have hm := hmaster g hg
    have hc := hc_one g hg
    omega

/-- **Three-block singleton PDF (odd case, multiplicative)**: if `![B₁, B₂, {1}]` is a
`(v, [k₁, k₂, 1], l)`-PDF and `Odd (v - l)`, then `4 ∣ v - 3`, `k₁ = k₂ = (v - 1) / 2`,
`l = (v - 3) / 2`, and both `B₁` and `B₂` are `(v, (v - 1) / 2, (v - 3) / 4)`-difference sets. -/
theorem three_block_one_isMulPDF_of_odd {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {k₁ k₂ l v : ℕ} {B₁ B₂ : Finset G}
    (hB : IsMulPDF ![k₁, k₂, 1] l ![B₁, B₂, {1}]) (hv : Fintype.card G = v)
    (hodd : Odd (v - l)) :
    4 ∣ v - 3 ∧ k₁ = (v - 1) / 2 ∧ k₂ = (v - 1) / 2 ∧ l = (v - 3) / 2 ∧
      B₁.IsMulDifferenceSet v ((v - 1) / 2) ((v - 3) / 4) ∧
      B₂.IsMulDifferenceSet v ((v - 1) / 2) ((v - 3) / 4) := by
  obtain ⟨hdvd, hk₁, hk₂, hl, hDS₁⟩ := three_block_one_isMulPDF_of_odd_first hB hv hodd
  obtain ⟨_, _, _, _, hDS₂⟩ :=
    three_block_one_isMulPDF_of_odd_first (isMulPDF_three_swap hB) hv hodd
  exact ⟨hdvd, hk₁, hk₂, hl, hDS₁, hDS₂⟩

/-- **Three-block singleton PDF (odd case, additive)**: if `![B₁, B₂, {0}]` is a
`(v, [k₁, k₂, 1], l)`-PDF and `Odd (v - l)`, then `4 ∣ v - 3`, `k₁ = k₂ = (v - 1) / 2`,
`l = (v - 3) / 2`, and both `B₁` and `B₂` are `(v, (v - 1) / 2, (v - 3) / 4)`-difference sets. -/
theorem three_block_one_isPDF_of_odd {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
    {k₁ k₂ l v : ℕ} {B₁ B₂ : Finset G}
    (hB : IsPDF ![k₁, k₂, 1] l ![B₁, B₂, {0}]) (hv : Fintype.card G = v)
    (hodd : Odd (v - l)) :
    4 ∣ v - 3 ∧ k₁ = (v - 1) / 2 ∧ k₂ = (v - 1) / 2 ∧ l = (v - 3) / 2 ∧
      B₁.IsDifferenceSet v ((v - 1) / 2) ((v - 3) / 4) ∧
      B₂.IsDifferenceSet v ((v - 1) / 2) ((v - 3) / 4) := by
  have hM : IsMulPDF ![k₁, k₂, 1] l
      ![B₁.map Multiplicative.ofAdd.toEmbedding, B₂.map Multiplicative.ofAdd.toEmbedding, {1}] := by
    have h0 := isMulPDF_map_ofAdd_iff.mpr hB
    rwa [show (fun i ↦ (![B₁, B₂, {0}] i).map Multiplicative.ofAdd.toEmbedding) =
        ![B₁.map Multiplicative.ofAdd.toEmbedding, B₂.map Multiplicative.ofAdd.toEmbedding,
          {1}] by
      ext i x; fin_cases i <;> simp] at h0
  have hvM : Fintype.card (Multiplicative G) = v :=
    (Fintype.card_congr Multiplicative.ofAdd).symm.trans hv
  obtain ⟨hdvd, hk₁, hk₂, hl, hDS₁, hDS₂⟩ := three_block_one_isMulPDF_of_odd hM hvM hodd
  exact ⟨hdvd, hk₁, hk₂, hl, Finset.isMulDifferenceSet_map_ofAdd_iff.mp hDS₁,
    Finset.isMulDifferenceSet_map_ofAdd_iff.mp hDS₂⟩

private lemma three_block_one_isMulPDF_of_even_first {G : Type*} [Group G] [Fintype G]
    [DecidableEq G] {k₁ k₂ l v : ℕ} {B₁ B₂ : Finset G}
    (hB : IsMulPDF ![k₁, k₂, 1] l ![B₁, B₂, {1}]) (hv : Fintype.card G = v)
    (heven : Even (v - l)) :
    v ≤ 2 * k₁ + l ∧
      (((2 * k₁ + l - v) / 2 : ℕ) : ℤ) = (k₁ : ℤ) + ((l : ℤ) - (v : ℤ)) / 2 ∧
      B₁.IsRegularMulPDS v k₁ ((2 * k₁ + l - v) / 2) ((2 * k₁ + l - v) / 2 + 1) := by
  obtain ⟨_, hlv3, _, h1B₁, _, _, _, _, _⟩ := three_block_one_isMulPDF_basic hB hv
  obtain ⟨hmaster, hmem⟩ := three_block_one_isMulPDF_master hB hv
  obtain ⟨r_ev, hr_ev⟩ := heven
  have hv_sub_l : v = l + (r_ev + r_ev) := by omega
  have hc_even : ∀ g : G, g ≠ 1 → (g ∈ B₂ ↔ g⁻¹ ∈ B₂) := by
    intro g hg
    have hm := hmaster g hg
    by_cases h1 : g ∈ B₂ <;> by_cases h2 : g⁻¹ ∈ B₂ <;> simp [h1, h2] at hm ⊢ <;> omega
  obtain ⟨g₀, hg₀⟩ := hB.2.1 0
  have hg₀1 : g₀ ≠ 1 := fun h ↦ h1B₁ (h ▸ hg₀)
  have hg₀_n2 : g₀ ∉ B₂ := fun h ↦ ((hmem g₀ hg₀1).mpr h) hg₀
  have hg₀_inv_n2 : g₀⁻¹ ∉ B₂ := fun h ↦ hg₀_n2 ((hc_even g₀ hg₀1).mpr h)
  have hm₀ := hmaster g₀ hg₀1
  simp only [hg₀_n2, hg₀_inv_n2, ↓reduceIte, add_zero] at hm₀
  have hle : v ≤ 2 * k₁ + l := by omega
  have heven_sub : Even (2 * k₁ + l - v) := ⟨Finset.mulDiffCount B₁ B₁ g₀, by omega⟩
  have hcast_eq : (((2 * k₁ + l - v) / 2 : ℕ) : ℤ) = (k₁ : ℤ) + ((l : ℤ) - (v : ℤ)) / 2 := by
    rcases heven_sub with ⟨r, hr⟩
    omega
  have hB₁_eq : #B₁ = k₁ := by simpa using hB.1.1 0
  refine ⟨hle, hcast_eq, ⟨hv, hB₁_eq, fun g hg ↦ ?_⟩, h1B₁, fun g hg ↦ ?_⟩
  · constructor
    · intro hgB₁
      have hg2 : g ∉ B₂ := fun h ↦ ((hmem g hg).mpr h) hgB₁
      have hginv2 : g⁻¹ ∉ B₂ := fun h ↦ hg2 ((hc_even g hg).mpr h)
      have hm := hmaster g hg
      simp only [hg2, hginv2, ↓reduceIte, add_zero] at hm
      omega
    · intro hgnB₁
      have hg2 : g ∈ B₂ := (hmem g hg).mp hgnB₁
      have hginv2 : g⁻¹ ∈ B₂ := (hc_even g hg).mp hg2
      have hm := hmaster g hg
      simp only [hg2, hginv2, ↓reduceIte] at hm
      omega
  · have hg1 : g ≠ 1 := fun h ↦ h1B₁ (h ▸ hg)
    have hg2 : g ∉ B₂ := fun h ↦ ((hmem g hg1).mpr h) hg
    have hginv2 : g⁻¹ ∉ B₂ := fun h ↦ hg2 ((hc_even g hg1).mpr h)
    by_contra hnot
    exact hginv2 ((hmem g⁻¹ (inv_ne_one.mpr hg1)).mp hnot)

/-- **Three-block singleton PDF (even case, multiplicative)**: if `![B₁, B₂, {1}]` is a
`(v, [k₁, k₂, 1], l)`-PDF and `Even (v - l)`, then for `i ∈ {1, 2}`, `v ≤ 2 * kᵢ + l`,
`αᵢ := (2 * kᵢ + l - v) / 2` satisfies `(αᵢ : ℤ) = kᵢ + (l - v) / 2`, and `Bᵢ` is a regular
`(v, kᵢ, αᵢ, αᵢ + 1)`-PDS. -/
theorem three_block_one_isMulPDF_of_even {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {k₁ k₂ l v : ℕ} {B₁ B₂ : Finset G}
    (hB : IsMulPDF ![k₁, k₂, 1] l ![B₁, B₂, {1}]) (hv : Fintype.card G = v)
    (heven : Even (v - l)) :
    v ≤ 2 * k₁ + l ∧ v ≤ 2 * k₂ + l ∧
      (((2 * k₁ + l - v) / 2 : ℕ) : ℤ) = (k₁ : ℤ) + ((l : ℤ) - (v : ℤ)) / 2 ∧
      (((2 * k₂ + l - v) / 2 : ℕ) : ℤ) = (k₂ : ℤ) + ((l : ℤ) - (v : ℤ)) / 2 ∧
      B₁.IsRegularMulPDS v k₁ ((2 * k₁ + l - v) / 2) ((2 * k₁ + l - v) / 2 + 1) ∧
      B₂.IsRegularMulPDS v k₂ ((2 * k₂ + l - v) / 2) ((2 * k₂ + l - v) / 2 + 1) := by
  obtain ⟨hle1, hz1, hpds1⟩ := three_block_one_isMulPDF_of_even_first hB hv heven
  obtain ⟨hle2, hz2, hpds2⟩ :=
    three_block_one_isMulPDF_of_even_first (isMulPDF_three_swap hB) hv heven
  exact ⟨hle1, hle2, hz1, hz2, hpds1, hpds2⟩

/-- **Three-block singleton PDF (even case, additive)**: if `![B₁, B₂, {0}]` is a
`(v, [k₁, k₂, 1], l)`-PDF and `Even (v - l)`, then for `i ∈ {1, 2}`, `v ≤ 2 * kᵢ + l`,
`αᵢ := (2 * kᵢ + l - v) / 2` satisfies `(αᵢ : ℤ) = kᵢ + (l - v) / 2`, and `Bᵢ` is a regular
`(v, kᵢ, αᵢ, αᵢ + 1)`-PDS. -/
theorem three_block_one_isPDF_of_even {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
    {k₁ k₂ l v : ℕ} {B₁ B₂ : Finset G}
    (hB : IsPDF ![k₁, k₂, 1] l ![B₁, B₂, {0}]) (hv : Fintype.card G = v)
    (heven : Even (v - l)) :
    v ≤ 2 * k₁ + l ∧ v ≤ 2 * k₂ + l ∧
      (((2 * k₁ + l - v) / 2 : ℕ) : ℤ) = (k₁ : ℤ) + ((l : ℤ) - (v : ℤ)) / 2 ∧
      (((2 * k₂ + l - v) / 2 : ℕ) : ℤ) = (k₂ : ℤ) + ((l : ℤ) - (v : ℤ)) / 2 ∧
      B₁.IsRegularPDS v k₁ ((2 * k₁ + l - v) / 2) ((2 * k₁ + l - v) / 2 + 1) ∧
      B₂.IsRegularPDS v k₂ ((2 * k₂ + l - v) / 2) ((2 * k₂ + l - v) / 2 + 1) := by
  have hM : IsMulPDF ![k₁, k₂, 1] l
      ![B₁.map Multiplicative.ofAdd.toEmbedding, B₂.map Multiplicative.ofAdd.toEmbedding, {1}] := by
    have h0 := isMulPDF_map_ofAdd_iff.mpr hB
    rwa [show (fun i ↦ (![B₁, B₂, {0}] i).map Multiplicative.ofAdd.toEmbedding) =
        ![B₁.map Multiplicative.ofAdd.toEmbedding, B₂.map Multiplicative.ofAdd.toEmbedding,
          {1}] by
      ext i x; fin_cases i <;> simp] at h0
  have hvM : Fintype.card (Multiplicative G) = v :=
    (Fintype.card_congr Multiplicative.ofAdd).symm.trans hv
  obtain ⟨hle1, hle2, hz1, hz2, hpds1, hpds2⟩ := three_block_one_isMulPDF_of_even hM hvM heven
  exact ⟨hle1, hle2, hz1, hz2, Finset.isRegularMulPDS_map_ofAdd_iff.mp hpds1,
    Finset.isRegularMulPDS_map_ofAdd_iff.mp hpds2⟩

/-- Combined characterization of multiplicative `(v, [k₁, k₂, 1], l)`-PDFs with singleton block
`{1}` in both parity regimes (`Odd (v - l)` and `Even (v - l)`). -/
theorem three_block_one_isMulPDF {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {k₁ k₂ l v : ℕ} {B₁ B₂ : Finset G}
    (hB : IsMulPDF ![k₁, k₂, 1] l ![B₁, B₂, {1}]) (hv : Fintype.card G = v) :
    (3 ≤ v ∧ l ≤ v - 2 ∧ l < v ∧ (1 : G) ∉ B₁ ∧ (1 : G) ∉ B₂) ∧
      (Odd (v - l) →
        4 ∣ v - 3 ∧ k₁ = (v - 1) / 2 ∧ k₂ = (v - 1) / 2 ∧ l = (v - 3) / 2 ∧
          B₁.IsMulDifferenceSet v ((v - 1) / 2) ((v - 3) / 4) ∧
          B₂.IsMulDifferenceSet v ((v - 1) / 2) ((v - 3) / 4)) ∧
      (Even (v - l) →
        v ≤ 2 * k₁ + l ∧ v ≤ 2 * k₂ + l ∧
          (((2 * k₁ + l - v) / 2 : ℕ) : ℤ) = (k₁ : ℤ) + ((l : ℤ) - (v : ℤ)) / 2 ∧
          (((2 * k₂ + l - v) / 2 : ℕ) : ℤ) = (k₂ : ℤ) + ((l : ℤ) - (v : ℤ)) / 2 ∧
          B₁.IsRegularMulPDS v k₁ ((2 * k₁ + l - v) / 2) ((2 * k₁ + l - v) / 2 + 1) ∧
          B₂.IsRegularMulPDS v k₂ ((2 * k₂ + l - v) / 2) ((2 * k₂ + l - v) / 2 + 1)) := by
  obtain ⟨hv3, hlv3, hlv, h1B₁, h1B₂, _⟩ := three_block_one_isMulPDF_basic hB hv
  exact ⟨⟨hv3, by omega, hlv, h1B₁, h1B₂⟩,
    fun hodd ↦ three_block_one_isMulPDF_of_odd hB hv hodd,
    fun heven ↦ three_block_one_isMulPDF_of_even hB hv heven⟩

/-- Combined characterization of additive `(v, [k₁, k₂, 1], l)`-PDFs with singleton block `{0}`
in both parity regimes (`Odd (v - l)` and `Even (v - l)`). -/
theorem three_block_one_isPDF {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
    {k₁ k₂ l v : ℕ} {B₁ B₂ : Finset G}
    (hB : IsPDF ![k₁, k₂, 1] l ![B₁, B₂, {0}]) (hv : Fintype.card G = v) :
    (3 ≤ v ∧ l ≤ v - 2 ∧ l < v ∧ (0 : G) ∉ B₁ ∧ (0 : G) ∉ B₂) ∧
      (Odd (v - l) →
        4 ∣ v - 3 ∧ k₁ = (v - 1) / 2 ∧ k₂ = (v - 1) / 2 ∧ l = (v - 3) / 2 ∧
          B₁.IsDifferenceSet v ((v - 1) / 2) ((v - 3) / 4) ∧
          B₂.IsDifferenceSet v ((v - 1) / 2) ((v - 3) / 4)) ∧
      (Even (v - l) →
        v ≤ 2 * k₁ + l ∧ v ≤ 2 * k₂ + l ∧
          (((2 * k₁ + l - v) / 2 : ℕ) : ℤ) = (k₁ : ℤ) + ((l : ℤ) - (v : ℤ)) / 2 ∧
          (((2 * k₂ + l - v) / 2 : ℕ) : ℤ) = (k₂ : ℤ) + ((l : ℤ) - (v : ℤ)) / 2 ∧
          B₁.IsRegularPDS v k₁ ((2 * k₁ + l - v) / 2) ((2 * k₁ + l - v) / 2 + 1) ∧
          B₂.IsRegularPDS v k₂ ((2 * k₂ + l - v) / 2) ((2 * k₂ + l - v) / 2 + 1)) := by
  obtain ⟨hv3, hlv3, hlv, h0B₁, h0B₂, _⟩ := three_block_one_isPDF_basic hB hv
  exact ⟨⟨hv3, by omega, hlv, h0B₁, h0B₂⟩,
    fun hodd ↦ three_block_one_isPDF_of_odd hB hv hodd,
    fun heven ↦ three_block_one_isPDF_of_even hB hv heven⟩

/-- Nontrivial witness for the odd parity regime: `![{1, 2, 4}, {3, 5, 6}, {0}]` is a
`(7, [3, 3, 1], 2)`-PDF in `ZMod 7` with `Odd (7 - 2)`. -/
theorem isPDF_zmod_seven_three_three_one :
    IsPDF ![3, 3, 1] 2
      ![({1, 2, 4} : Finset (ZMod 7)), ({3, 5, 6} : Finset (ZMod 7)), {0}] := by
  rw [isPDF_iff, isDifferenceFamily_iff]
  refine ⟨⟨fun i ↦ by fin_cases i <;> decide, fun g hg ↦ ?_⟩,
    fun i ↦ by fin_cases i <;> decide,
    fun i j hij ↦ by fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide, ?_⟩
  · fin_cases g
    · exact False.elim (hg rfl)
    all_goals
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one]
      decide
  · have hu : Finset.univ.biUnion
        (![({1, 2, 4} : Finset (ZMod 7)), {3, 5, 6}, {0}]) =
        ({1, 2, 4} ∪ {3, 5, 6} ∪ {0} : Finset (ZMod 7)) := by
      ext y; simp [Fin.exists_fin_succ]; tauto
    rw [hu]; decide

/-- Nontrivial witness for the even parity regime: `![{1, 4}, {2, 3}, {0}]` is a
`(5, [2, 2, 1], 1)`-PDF in `ZMod 5` with `Even (5 - 1)`. -/
theorem isPDF_zmod_five_two_two_one :
    IsPDF ![2, 2, 1] 1
      ![({1, 4} : Finset (ZMod 5)), ({2, 3} : Finset (ZMod 5)), {0}] := by
  rw [isPDF_iff, isDifferenceFamily_iff]
  refine ⟨⟨fun i ↦ by fin_cases i <;> decide, fun g hg ↦ ?_⟩,
    fun i ↦ by fin_cases i <;> decide,
    fun i j hij ↦ by fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide, ?_⟩
  · fin_cases g
    · exact False.elim (hg rfl)
    all_goals
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one]
      decide
  · have hu : Finset.univ.biUnion
        (![({1, 4} : Finset (ZMod 5)), {2, 3}, {0}]) =
        ({1, 4} ∪ {2, 3} ∪ {0} : Finset (ZMod 5)) := by
      ext y; simp [Fin.exists_fin_succ]; tauto
    rw [hu]; decide

end ThreeBlockOne

/-! ### 4. Non-Existence of `(v, [k₁, k₂, 1], l)`-HPDFs -/

section CorollaryNoOneBlock

private lemma isMulHPDF_three_even_lambda {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {k₁ k₂ k₃ l : ℕ} {B : Fin 3 → Finset G} (hB : IsMulHPDF ![k₁, k₂, k₃] l B) :
    Even l ∧ k₁ + k₂ + k₃ = 2 * l ∧ k₁ ^ 2 + k₂ ^ 2 + k₃ ^ 2 = l * (2 * l + 1) := by
  have hk₁_eq : #(B 0) = k₁ := by simpa using hB.1.1.1 0
  have hk₂_eq : #(B 1) = k₂ := by simpa using hB.1.1.1 1
  have hk₃_eq : #(B 2) = k₃ := by simpa using hB.1.1.1 2
  have hk₁ : 1 ≤ k₁ := hk₁_eq ▸ (hB.1.2.1 0).card_pos
  have hk₂ : 1 ≤ k₂ := hk₂_eq ▸ (hB.1.2.1 1).card_pos
  have hk₃ : 1 ≤ k₃ := hk₃_eq ▸ (hB.1.2.1 2).card_pos
  have hsum : k₁ + k₂ + k₃ = 2 * l := by
    have hs := hB.1.sum_eq_card
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, hB.2] at hs
    exact hs
  have hmul : k₁ * (k₁ - 1) + k₂ * (k₂ - 1) + k₃ * (k₃ - 1) = l * (2 * l - 1) := by
    have hs := hB.1.sum_mul_sub_one_eq
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, hB.2] at hs
    exact hs
  have hsq : k₁ ^ 2 + k₂ ^ 2 + k₃ ^ 2 = l * (2 * l + 1) := by
    have hz := congrArg (Nat.cast (R := ℤ)) hmul
    push_cast [Nat.cast_sub hk₁, Nat.cast_sub hk₂, Nat.cast_sub hk₃,
      Nat.cast_sub (by omega : 1 ≤ 2 * l)] at hz
    have hcast : (((k₁ ^ 2 + k₂ ^ 2 + k₃ ^ 2 : ℕ) : ℤ)) = ((l * (2 * l + 1) : ℕ) : ℤ) := by
      push_cast; linear_combination hz + (by exact_mod_cast hsum : (k₁ : ℤ) + k₂ + k₃ = 2 * l)
    exact Int.ofNat.inj hcast
  have heven : Even l := by
    have hmod_mul : ∀ a : ℕ, 1 ≤ a → a * (a - 1) % 2 = 0 := fun a ha ↦ by
      rcases Nat.mod_two_eq_zero_or_one a with h | h
      · rw [Nat.mul_mod, h]; simp
      · have h1 : (a - 1) % 2 = 0 := by omega
        rw [Nat.mul_mod, h, h1]
    have hm1 := hmod_mul k₁ hk₁
    have hm2 := hmod_mul k₂ hk₂
    have hm3 := hmod_mul k₃ hk₃
    have hmod : (l * (2 * l - 1)) % 2 = 0 := by omega
    rw [Nat.mul_mod] at hmod
    have hodd_mod : (2 * l - 1) % 2 = 1 := by omega
    rw [hodd_mod, mul_one] at hmod
    exact Nat.even_iff.mpr (by omega)
  exact ⟨heven, hsum, hsq⟩

/-- Exact discriminant formula for the regular PDS obtained from a `(2 * l, [k₁, k₂, 1], l)`-PDF:
`pdsDiscriminant k₁ α (α + 1) = 2 * l - 3` whenever `2 * α + l = 2 * k₁`. -/
theorem pdsDiscriminant_three_block_even_eq {k₁ α l : ℕ} (hα : 2 * α + l = 2 * k₁) :
    Finset.pdsDiscriminant k₁ α (α + 1) = 2 * (l : ℤ) - 3 := by
  rw [Finset.pdsDiscriminant_def]
  have hαz : 2 * (α : ℤ) + (l : ℤ) = 2 * (k₁ : ℤ) := by exact_mod_cast hα
  push_cast
  linear_combination -2 * hαz

/-- Discrepancy witness at `λ = 14` (`v = 28`, `[18, 9, 1]`, `α₁ = 11`, `β₁ = 12`): the true PDS
discriminant `2λ - 3 = 25` and `6λ - 3 = 81` are both squares, while `2λ + 1 = 29` is not. -/
theorem corollary_discriminant_discrepancy_at_fourteen :
    Finset.pdsDiscriminant 18 11 12 = 2 * (14 : ℤ) - 3 ∧
      IsSquare (Finset.pdsDiscriminant 18 11 12) ∧
      IsSquare (6 * (14 : ℤ) - 3) ∧
      ¬ IsSquare (2 * (14 : ℤ) + 1) := by
  refine ⟨by decide, ⟨5, by decide⟩, ⟨9, by decide⟩, ?_⟩
  rw [show (2 * (14 : ℤ) + 1 : ℤ) = 29 by decide]
  refine not_isSquare_int_of_natAbs_lt (bound := 5) (fun r hr ↦ ?_) (by decide)
  interval_cases r <;> decide

private lemma no_three_block_arith {k₁ k₂ l : ℕ} {q : ℤ}
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (heven : Even l) (hl2 : 2 ≤ l)
    (hsum : k₁ + k₂ + 1 = 2 * l) (hdiff : ((k₁ : ℤ) - k₂) ^ 2 = 6 * (l : ℤ) - 3)
    (hprod : (q ^ 2 - 3) * (2 * (l : ℤ) - 3) = 6) : False := by
  have h2l_pos : 0 < 2 * (l : ℤ) - 3 := by omega
  have hq2_pos : 0 < q ^ 2 - 3 := by nlinarith
  have hl_le4 : l ≤ 4 := by nlinarith
  interval_cases l
  · have h9 : ((k₁ : ℤ) - k₂) ^ 2 = 9 := by omega
    have hk_sum : k₁ + k₂ = 3 := by omega
    nlinarith
  · exact absurd heven (by decide)
  · omega

/-- **Non-existence of `(v, [k₁, k₂, 1], l)`-HPDFs (multiplicative)**: no finite group (abelian or
non-abelian) admits a multiplicative Hadamard partitioned difference family with block sizes
`![k₁, k₂, 1]`. -/
theorem not_isMulHPDF_one_last {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (k₁ k₂ l : ℕ) (B : Fin 3 → Finset G) : ¬ IsMulHPDF ![k₁, k₂, 1] l B := by
  intro hB
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (by simpa using hB.1.1.1 2 : #(B 2) = 1)
  let B' : Fin 3 → Finset G := fun i ↦ (B i).image (· * x⁻¹)
  have hB' : IsMulHPDF ![k₁, k₂, 1] l B' := hB.image_mul_right x⁻¹
  have hB'2 : B' 2 = {1} := by simp [B', hx]
  have hB'_eq : B' = ![B' 0, B' 1, {1}] := by
    ext i y; fin_cases i <;> simp [hB'2]
  have hB'_pdf : IsMulPDF ![k₁, k₂, 1] l ![B' 0, B' 1, {1}] := hB'_eq ▸ hB'.1
  obtain ⟨heven_l, hsum, hsq⟩ := isMulHPDF_three_even_lambda hB'
  have hk₁_eq : #(B' 0) = k₁ := by simpa using hB'.1.1.1 0
  have hk₂_eq : #(B' 1) = k₂ := by simpa using hB'.1.1.1 1
  have hk₁ : 1 ≤ k₁ := hk₁_eq ▸ (hB'.1.2.1 0).card_pos
  have hk₂ : 1 ≤ k₂ := hk₂_eq ▸ (hB'.1.2.1 1).card_pos
  have hl_ge2 : 2 ≤ l := by omega
  have hdiff_sq : ((k₁ : ℤ) - k₂) ^ 2 = 6 * (l : ℤ) - 3 := by
    have hsumz : (k₁ : ℤ) + k₂ = 2 * (l : ℤ) - 1 := by omega
    have hsqz : (k₁ : ℤ) ^ 2 + (k₂ : ℤ) ^ 2 + 1 = (l : ℤ) * (2 * (l : ℤ) + 1) := by
      exact_mod_cast hsq
    linear_combination 2 * hsqz - ((k₁ : ℤ) + k₂ + 2 * l - 1) * hsumz
  have hk₂_gt1 : 1 < k₂ := by
    by_contra hk₂_le
    have hk₂_eq1 : k₂ = 1 := by omega
    rw [hk₂_eq1] at hsum hsq
    have hk₁_eq' : k₁ = 2 * l - 2 := by omega
    rw [hk₁_eq'] at hsq
    have hquad : 2 * l ^ 2 + 6 = 9 * l := by
      have hz := congrArg (Nat.cast (R := ℤ)) hsq
      push_cast [Nat.cast_sub (by omega : 2 ≤ 2 * l)] at hz
      have hcast : ((2 * l ^ 2 + 6 : ℕ) : ℤ) = ((9 * l : ℕ) : ℤ) := by
        push_cast; linear_combination hz
      exact Int.ofNat.inj hcast
    rcases le_or_gt l 4 with hle | hgt
    · interval_cases l <;> simp at hquad
    · nlinarith
  have hk₁_lt : k₁ + 1 < 2 * l := by omega
  have heven_vl : Even (2 * l - l) := by simpa [show 2 * l - l = l by omega] using heven_l
  obtain ⟨_, _, _, _, hpds₁, _⟩ :=
    three_block_one_isMulPDF_of_even hB'_pdf hB'.2 heven_vl
  let α : ℕ := (2 * k₁ + l - 2 * l) / 2
  have hα_pos : 0 < α + 1 := Nat.succ_pos α
  have h2α : 2 * α + l = 2 * k₁ := by
    rcases heven_l with ⟨r, hr⟩
    dsimp only [α]
    omega
  obtain ⟨_, f, hspec⟩ := isRegularMulPDS_srg_spectral_eq hpds₁ hα_pos hk₁_lt
  have hdisc : Finset.pdsDiscriminant k₁ α (α + 1) = 2 * (l : ℤ) - 3 :=
    pdsDiscriminant_three_block_even_eq h2α
  rw [hdisc] at hspec
  push_cast at hspec
  have hlhs : 2 * (k₁ : ℝ) + (2 * (l : ℝ) - 1) * ((α : ℝ) - ((α : ℝ) + 1)) =
      ((k₁ : ℤ) - (k₂ : ℤ) : ℝ) := by
    have hsumz : (k₁ : ℝ) + (k₂ : ℝ) = 2 * (l : ℝ) - 1 := by
      exact_mod_cast (by omega : (k₁ : ℤ) + k₂ = 2 * l - 1)
    push_cast
    linear_combination hsumz
  rw [hlhs] at hspec
  let q : ℤ := (2 * l : ℤ) - 1 - 2 * (f : ℤ)
  have hspec' : (((k₁ : ℤ) - k₂ : ℤ) : ℝ) = (q : ℝ) * Real.sqrt ((2 * (l : ℤ) - 3 : ℤ) : ℝ) := by
    dsimp only [q]; push_cast; exact hspec
  have hsqR := congrArg (· ^ 2) hspec'
  rw [mul_pow, Real.sq_sqrt (by exact_mod_cast (by omega : (0 : ℤ) ≤ 2 * (l : ℤ) - 3))] at hsqR
  have hsqZ : ((k₁ : ℤ) - k₂) ^ 2 = q ^ 2 * (2 * (l : ℤ) - 3) := by
    rw [← Int.cast_pow, ← Int.cast_pow, ← Int.cast_mul] at hsqR
    exact Int.cast_injective hsqR
  have hprod : (q ^ 2 - 3) * (2 * (l : ℤ) - 3) = 6 := by
    linear_combination -hsqZ + hdiff_sq
  exact no_three_block_arith hk₁ hk₂ heven_l hl_ge2 hsum hdiff_sq hprod

/-- **Non-existence of `(v, [k₁, k₂, 1], l)`-HPDFs (additive)**: no finite additive group admits
an HPDF with block sizes `![k₁, k₂, 1]`. -/
theorem not_isHPDF_one_last {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
    (k₁ k₂ l : ℕ) (B : Fin 3 → Finset G) : ¬ IsHPDF ![k₁, k₂, 1] l B := by
  intro hB
  exact not_isMulHPDF_one_last k₁ k₂ l
    (fun i ↦ (B i).map Multiplicative.ofAdd.toEmbedding) (isMulHPDF_map_ofAdd_iff.mpr hB)

/-- **Non-existence of three-block multiplicative HPDFs with a singleton block** (arbitrary block
position `i : Fin 3` with `k i = 1`). -/
theorem not_isMulHPDF_of_eq_one {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {k : Fin 3 → ℕ} {l : ℕ} {B : Fin 3 → Finset G} (i : Fin 3) (hi : k i = 1) :
    ¬ IsMulHPDF k l B := by
  intro hB
  have hperm := (isMulHPDF_comp_equiv_iff (Equiv.swap i 2)).mpr hB
  have hk2 : (k ∘ ⇑(Equiv.swap i 2)) 2 = 1 := by simp [hi]
  have hk_eq : k ∘ ⇑(Equiv.swap i 2) =
      ![(k ∘ ⇑(Equiv.swap i 2)) 0, (k ∘ ⇑(Equiv.swap i 2)) 1, 1] := by
    ext j; fin_cases j <;> [rfl; rfl; simpa using hk2]
  rw [hk_eq] at hperm
  exact not_isMulHPDF_one_last _ _ l (B ∘ ⇑(Equiv.swap i 2)) hperm

/-- **Non-existence of three-block additive HPDFs with a singleton block** (arbitrary block
position `i : Fin 3` with `k i = 1`). -/
theorem not_isHPDF_of_eq_one {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
    {k : Fin 3 → ℕ} {l : ℕ} {B : Fin 3 → Finset G} (i : Fin 3) (hi : k i = 1) :
    ¬ IsHPDF k l B := by
  intro hB
  exact not_isMulHPDF_of_eq_one i hi (isMulHPDF_map_ofAdd_iff.mpr hB)

/-- **`Finpartition` non-existence of three-block multiplicative HPDFs containing a block of size
`1`** (general multiset `K` of cardinality `3` with `1 ∈ K`). -/
theorem not_isMulHPDFOfSizes_of_card_three_of_one_mem
    {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {K : Multiset ℕ} (hcard : Multiset.card K = 3) (h1 : 1 ∈ K) (l : ℕ)
    (P : Finpartition (Finset.univ : Finset G)) : ¬ IsMulHPDFOfSizes K l P := by
  intro hP
  obtain ⟨t, k, B, hk, hB⟩ := hP.exists_isMulHPDF
  have ht : t = 3 := by
    have hc := congrArg Multiset.card hk
    simpa [List.length_ofFn] using hc.trans hcard
  subst ht
  have h1mem : 1 ∈ List.ofFn k := by rwa [← Multiset.mem_coe, hk]
  obtain ⟨i, hi⟩ := List.mem_ofFn.mp h1mem
  exact not_isMulHPDF_of_eq_one i hi hB

/-- **`Finpartition` non-existence of three-block additive HPDFs containing a block of size `1`**
(general multiset `K` of cardinality `3` with `1 ∈ K`). -/
theorem not_isHPDFOfSizes_of_card_three_of_one_mem
    {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
    {K : Multiset ℕ} (hcard : Multiset.card K = 3) (h1 : 1 ∈ K) (l : ℕ)
    (P : Finpartition (Finset.univ : Finset G)) : ¬ IsHPDFOfSizes K l P := by
  intro hP
  exact not_isMulHPDFOfSizes_of_card_three_of_one_mem hcard h1 l
    (finpartitionMapEquiv Multiplicative.ofAdd P) (isMulHPDFOfSizes_map_ofAdd_iff.mpr hP)

/-- **`Finpartition` non-existence of `(v, {k₁, k₂, 1}, l)`-HPDFs (multiplicative)**. -/
theorem not_isMulHPDFOfSizes_one {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (k₁ k₂ l : ℕ) (P : Finpartition (Finset.univ : Finset G)) :
    ¬ IsMulHPDFOfSizes ({k₁, k₂, 1} : Multiset ℕ) l P :=
  not_isMulHPDFOfSizes_of_card_three_of_one_mem (by simp) (by simp) l P

/-- **`Finpartition` non-existence of `(v, {k₁, k₂, 1}, l)`-HPDFs (additive)**. -/
theorem not_isHPDFOfSizes_one {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
    (k₁ k₂ l : ℕ) (P : Finpartition (Finset.univ : Finset G)) :
    ¬ IsHPDFOfSizes ({k₁, k₂, 1} : Multiset ℕ) l P :=
  not_isHPDFOfSizes_of_card_three_of_one_mem (by simp) (by simp) l P

end CorollaryNoOneBlock

end Papers.arxiv_2307_09852
