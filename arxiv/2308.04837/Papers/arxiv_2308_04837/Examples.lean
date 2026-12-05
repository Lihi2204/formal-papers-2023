module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Dan Zhang and Staal A. Vinterbo, "A New Family of Perfect Polyphase Sequences with Low
   Cross-Correlation", arXiv:2308.04837 (v1), https://arxiv.org/abs/2308.04837v1. Original
   paper copyright (c) 2023 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2308_04837.FlorentineFamily
public import PaperLib.Combinatorics.Design.FlorentineArray.Witnesses

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Example 1 and Boundary Counterexamples (`arXiv:2308.04837v1`)

Concrete verification of Example 1 ($N = 6$) and compiling counterexamples to edge cases of
Theorem 1 and Example 1 (`main-final.tex`, lines 417--431):

1. **Example 1 (`N = 6`, repaired period `36`)**:
   - `Papers.arxiv_2308_04837.norm_periodicCrossCorr_exampleOne` and
     `Papers.arxiv_2308_04837.maxCrossCorr_exampleOne`: for $N = 6$ with the Table 1 $6 \times 6$
     Florentine square and $\sigma = 0$, the family has size $6$, period $36$, $R_a = 0$, and
     $R_c = 12$ attained at $(i, j, \tau) = (0, 1, 2)$.
   - `Papers.arxiv_2308_04837.exists_florentineFamily_maxRows_six_rc_eq`: existential form at
     $F(6) = 6$ achieving $R_a = 0$ and $R_c = 12$.
2. **Boundary counterexamples (`N = 1`, `N = 3`, `N = 6` non-aligned `σ`, and Example 1 typo)**:
   - `Papers.arxiv_2308_04837.maxCrossCorr_florentineFamily_three_eq`: at $N = 3$, every
     $2 \times 3$ Florentine array over `ZMod 3` yields $R_c = 3 < 6 = 2N$ for all $\omega, \sigma$.
   - `Papers.arxiv_2308_04837.maxCrossCorr_florentineFamily_one_eq`: at $N = 1$, $F(1) = 1$ gives
     $R_c = 0 < 2 = 2N$.
   - `Papers.arxiv_2308_04837.nonAlignedPhaseSix` and
     `Papers.arxiv_2308_04837.maxCrossCorr_exampleSixStrictLt`: at $N = 6$ with the Table 1
     $6 \times 6$ Florentine square, choosing $\sigma = \mathrm{nonAlignedPhaseSix}$ gives
     $R_c < 12 = 2N$ for every primitive $36$-th root of unity $\omega$.
   - `Papers.arxiv_2308_04837.exampleOneLiteralSeq` and
     `Papers.arxiv_2308_04837.not_isPerfectSequence_exampleOneLiteral`: for every primitive
     $15$-th root of unity $\omega$, the literal formula $\omega^{\pi_0(t_1) t_2}$ printed in
     Example 1 fails to be perfect over $\mathbb{Z}/36\mathbb{Z}$.

## Main declarations

* `Papers.arxiv_2308_04837.norm_periodicCrossCorr_exampleOne`,
  `Papers.arxiv_2308_04837.maxCrossCorr_exampleOne`,
  `Papers.arxiv_2308_04837.exists_florentineFamily_maxRows_six_rc_eq`: Example 1 (`N = 6`).
* `Papers.arxiv_2308_04837.maxCrossCorr_florentineFamily_three_eq`,
  `Papers.arxiv_2308_04837.maxCrossCorr_florentineFamily_one_eq`,
  `Papers.arxiv_2308_04837.nonAlignedPhaseSix`,
  `Papers.arxiv_2308_04837.maxCrossCorr_exampleSixStrictLt`,
  `Papers.arxiv_2308_04837.exampleOneLiteralSeq`,
  `Papers.arxiv_2308_04837.not_isPerfectSequence_exampleOneLiteral`: boundary counterexamples.

## Source correspondence

* Section 3 (`main-final.tex`, lines 378--431): all declarations in
  this module.
-/

public section

open scoped BigOperators
open PaperLib

namespace Papers.arxiv_2308_04837

section ExamplesAndCounterexamples

/-- **Example 1, pointwise attainment**: for $N = 6$, the Table 1 $6 \times 6$ Florentine square
`florentineSixBySixZMod`, and zero phase offset $\sigma = 0$, the cross-correlation between
sequences `0` and `1` at shift `τ = 2` satisfies
$|R_{\mathbf{s}_0, \mathbf{s}_1}(2)| = 12$. -/
theorem norm_periodicCrossCorr_exampleOne {ω : ℂ} (hω : IsPrimitiveRoot ω (6 ^ 2)) :
    ‖periodicCrossCorr
      (florentineFamily FlorentineArray.florentineSixBySixZMod ω 0 0)
      (florentineFamily FlorentineArray.florentineSixBySixZMod ω 0 1) 2‖ = 12 := by
  have hiff := norm_periodicCrossCorr_florentineFamily_eq_two_mul_iff
    FlorentineArray.isFlorentineArray_florentineSixBySixZMod hω (0 : ZMod 6 → ZMod (6 ^ 2))
    (by decide : (0 : Fin 6) ≠ 1) (2 : ZMod (6 ^ 2))
  have ha : (0 : ZMod 6) ∈ FlorentineArray.numEqShiftFinset
      FlorentineArray.florentineSixBySixZMod 1 0 (lowDigit 6 2) := by
    rw [FlorentineArray.mem_numEqShiftFinset, FlorentineArray.rowZMod_apply,
      FlorentineArray.rowZMod_apply, FlorentineArray.florentineSixBySixZMod_apply,
      FlorentineArray.florentineSixBySixZMod_apply, FlorentineArray.florentineSixBySix_apply,
      FlorentineArray.florentineSixBySix_apply, lowDigit_apply]
    decide
  have hb : (4 : ZMod 6) ∈ FlorentineArray.numEqShiftFinset
      FlorentineArray.florentineSixBySixZMod 1 0 (lowDigit 6 2) := by
    rw [FlorentineArray.mem_numEqShiftFinset, FlorentineArray.rowZMod_apply,
      FlorentineArray.rowZMod_apply, FlorentineArray.florentineSixBySixZMod_apply,
      FlorentineArray.florentineSixBySixZMod_apply, FlorentineArray.florentineSixBySix_apply,
      FlorentineArray.florentineSixBySix_apply, lowDigit_apply]
    decide
  have hab : (0 : ZMod 6) ≠ 4 := by decide
  have hexp :
      frankExponent 6 (FlorentineArray.rowZMod FlorentineArray.florentineSixBySixZMod 0)
        0 (lowDigit 6 2) (highDigit 6 2) 0 =
      frankExponent 6 (FlorentineArray.rowZMod FlorentineArray.florentineSixBySixZMod 0)
        0 (lowDigit 6 2) (highDigit 6 2) 4 := by
    rw [frankExponent_def, frankExponent_def, FlorentineArray.rowZMod_apply,
      FlorentineArray.rowZMod_apply, FlorentineArray.florentineSixBySixZMod_apply,
      FlorentineArray.florentineSixBySixZMod_apply, FlorentineArray.florentineSixBySix_apply,
      FlorentineArray.florentineSixBySix_apply, lowDigit_apply, highDigit_apply,
      wrapCarry_apply, wrapCarry_apply]
    decide
  have h2N : (2 * ((6 : ℕ) : ℝ)) = 12 := by norm_num
  rw [← h2N]
  exact hiff.mpr ⟨0, ha, 4, hb, hab, hexp⟩

/-- **Example 1, maximum cross-correlation**: for $N = 6$, the Table 1 $6 \times 6$ Florentine
square, and $\sigma = 0$, the family of $6$ perfect polyphase sequences of period $36$ achieves
$R_c = 12 = 2N$. -/
theorem maxCrossCorr_exampleOne {ω : ℂ} (hω : IsPrimitiveRoot ω (6 ^ 2)) :
    maxCrossCorr (florentineFamily FlorentineArray.florentineSixBySixZMod ω 0) = 12 := by
  have hiff := maxCrossCorr_florentineFamily_eq_two_mul_iff
    FlorentineArray.isFlorentineArray_florentineSixBySixZMod hω (0 : ZMod 6 → ZMod (6 ^ 2))
  have h2N : (2 * ((6 : ℕ) : ℝ)) = 12 := by norm_num
  rw [← h2N]
  refine hiff.mpr ⟨0, 1, by decide, 2, ?_⟩
  rw [h2N]
  exact norm_periodicCrossCorr_exampleOne hω

/-- **Example 1 (`N = 6`), full family properties**: for $N = 6$, there exists a family of
`F(6) = 6` perfect polyphase sequences of period $36$ with $R_a = 0$ and exact $R_c = 12$. -/
theorem exists_florentineFamily_maxRows_six_rc_eq :
    ∃ S : Fin (FlorentineArray.florentineMaxRows 6) → ZMod (6 ^ 2) → ℂ,
      Function.Injective S ∧
      (∀ i, IsPolyphaseSequence (S i)) ∧
      (∀ i, IsPerfectSequence (S i)) ∧
      maxAutoCorr S = 0 ∧
      maxCrossCorr S = 12 := by
  let e : Fin (FlorentineArray.florentineMaxRows 6) ≃ Fin 6 :=
    Fin.castOrderIso FlorentineArray.florentineMaxRows_six |>.toEquiv
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / ((6 ^ 2 : ℕ) : ℂ))
  have hω : IsPrimitiveRoot ω (6 ^ 2) := Complex.isPrimitiveRoot_exp (6 ^ 2) (by decide)
  let S0 := florentineFamily FlorentineArray.florentineSixBySixZMod ω 0
  let S : Fin (FlorentineArray.florentineMaxRows 6) → ZMod (6 ^ 2) → ℂ := fun i ↦ S0 (e i)
  refine ⟨S, ?_, ?_, ?_, ?_, ?_⟩
  · exact (injective_florentineFamily_of_two_le (by decide)
      FlorentineArray.isFlorentineArray_florentineSixBySixZMod hω 0).comp e.injective
  · exact fun i ↦ isPolyphaseSequence_florentineFamily
      FlorentineArray.florentineSixBySixZMod hω 0 (e i)
  · exact fun i ↦ isPerfectSequence_florentineFamily
      FlorentineArray.isFlorentineArray_florentineSixBySixZMod hω 0 (e i)
  · exact maxAutoCorr_eq_zero_of_forall_isPerfect fun i ↦ isPerfectSequence_florentineFamily
      FlorentineArray.isFlorentineArray_florentineSixBySixZMod hω 0 (e i)
  · refine le_antisymm ?_ ?_
    · refine maxCrossCorr_le (by positivity) fun i j hij τ ↦ ?_
      have h2N : (2 * ((6 : ℕ) : ℝ)) = 12 := by norm_num
      rw [← h2N]
      exact norm_periodicCrossCorr_florentineFamily_le
        FlorentineArray.isFlorentineArray_florentineSixBySixZMod hω 0 (e.injective.ne hij) τ
    · have h12 : ‖periodicCrossCorr (S (e.symm 0)) (S (e.symm 1)) 2‖ = 12 := by
        simp only [S, Equiv.apply_symm_apply]
        exact norm_periodicCrossCorr_exampleOne hω
      rw [← h12]
      exact norm_periodicCrossCorr_le_maxCrossCorr S (e.symm.injective.ne (by decide)) 2

/-- **Counterexample 1 to Theorem 1 (`N = 3`)**: since $F(3) = 2$ and every $2 \times 3$
Florentine array over `ZMod 3` has unique shift coincidence $|\mathcal{N}^l_{(j, i)}| = 1$,
**every** Florentine family at $N = 3$ satisfies $R_c = 3 < 6 = 2N$ for all primitive $9$-th roots
`ω` and all phase functions `σ`. -/
theorem maxCrossCorr_florentineFamily_three_eq {C : Fin 2 → Fin 3 → ZMod 3}
    (hC : FlorentineArray.IsFlorentineArray C) {ω : ℂ} (hω : IsPrimitiveRoot ω (3 ^ 2))
    (σ : ZMod 3 → ZMod (3 ^ 2)) :
    maxCrossCorr (florentineFamily C ω σ) = 3 := by
  refine maxCrossCorr_eq_const (fun i j hij τ ↦ ?_) ⟨0, 1, by decide⟩
  rw [norm_periodicCrossCorr_florentineFamily_eq C hω σ i j τ]
  have hcard : (FlorentineArray.numEqShiftFinset C j i (lowDigit 3 τ)).card = 1 :=
    FlorentineArray.card_numEqShiftFinset_three_eq_one hC hij.symm (lowDigit 3 τ)
  obtain ⟨t₀, ht₀⟩ := Finset.card_eq_one.mp hcard
  rw [ht₀, Finset.sum_singleton, norm_frankCrossTerm_apply hω.pow_eq_one, mul_one]
  norm_num

/-- **Counterexample 2 to Theorem 1 (`N = 1`)**: since $F(1) = 1$, any $F(1) \times 1$ Florentine
array gives a family of size $1$, which has empty distinct-pair set and therefore $R_c = 0 < 2 =
2N$. -/
theorem maxCrossCorr_florentineFamily_one_eq
    (C : Fin (FlorentineArray.florentineMaxRows 1) → Fin 1 → ZMod 1)
    (ω : ℂ) (σ : ZMod 1 → ZMod (1 ^ 2)) :
    maxCrossCorr (florentineFamily C ω σ) = 0 := by
  have : Subsingleton (Fin (FlorentineArray.florentineMaxRows 1)) := by
    rw [FlorentineArray.florentineMaxRows_one]
    infer_instance
  exact maxCrossCorr_eq_zero_of_subsingleton (florentineFamily C ω σ)

/-- Explicit phase offset function on `ZMod 6` whose second differences modulo `6` vanish on none
of the 2-element shift coincidence sets of `FlorentineArray.florentineSixBySixZMod`. -/
def nonAlignedPhaseSix : ZMod 6 → ZMod (6 ^ 2) :=
  fun x ↦ ((![0, 1, 0, 2, 3, 5] : Fin 6 → ℕ) ⟨x.val, ZMod.val_lt x⟩ : ZMod (6 ^ 2))

private def rowSixBoolVal (i : Fin 6) (x : ZMod 6) : ℕ :=
  (i.val + (![0, 2, 1, 4, 5, 3] : Fin 6 → ℕ) ⟨x.val, ZMod.val_lt x⟩) % 6

private lemma rowZMod_florentineSixBySixZMod_eq_iff (i j : Fin 6) (x y : ZMod 6) :
    FlorentineArray.rowZMod FlorentineArray.florentineSixBySixZMod i x =
        FlorentineArray.rowZMod FlorentineArray.florentineSixBySixZMod j y ↔
      rowSixBoolVal i x = rowSixBoolVal j y := by
  rw [FlorentineArray.rowZMod_apply, FlorentineArray.rowZMod_apply,
    FlorentineArray.florentineSixBySixZMod_apply, FlorentineArray.florentineSixBySixZMod_apply,
    FlorentineArray.florentineSixBySix_apply, FlorentineArray.florentineSixBySix_apply]
  have h1 : (((i + (![0, 2, 1, 4, 5, 3] : Fin 6 → Fin 6) ⟨x.val, ZMod.val_lt x⟩).val : ℕ) :
      ZMod 6) = (rowSixBoolVal i x : ZMod 6) := by
    fin_cases i <;> fin_cases x <;> decide
  have h2 : (((j + (![0, 2, 1, 4, 5, 3] : Fin 6 → Fin 6) ⟨y.val, ZMod.val_lt y⟩).val : ℕ) :
      ZMod 6) = (rowSixBoolVal j y : ZMod 6) := by
    fin_cases j <;> fin_cases y <;> decide
  rw [h1, h2, ZMod.natCast_eq_natCast_iff]
  have hr1 : rowSixBoolVal i x < 6 := Nat.mod_lt _ (by decide)
  have hr2 : rowSixBoolVal j y < 6 := Nat.mod_lt _ (by decide)
  rw [Nat.ModEq, Nat.mod_eq_of_lt hr1, Nat.mod_eq_of_lt hr2]

private def checkPhaseSecondDiffModSixBool : Bool :=
  (List.finRange 6).all fun i ↦
    (List.finRange 6).all fun j ↦
      if i == j then true else
        (List.finRange 6).all fun l ↦
          let lZ : ZMod 6 := (l.val : ZMod 6)
          (List.finRange 6).all fun a ↦
            let aZ : ZMod 6 := (a.val : ZMod 6)
            (List.finRange 6).all fun b ↦
              let bZ : ZMod 6 := (b.val : ZMod 6)
              if rowSixBoolVal j aZ == rowSixBoolVal i (aZ + lZ) &&
                 rowSixBoolVal j bZ == rowSixBoolVal i (bZ + lZ) &&
                 aZ != bZ then
                ((nonAlignedPhaseSix (aZ + lZ)).val + (nonAlignedPhaseSix bZ).val) % 6 !=
                  ((nonAlignedPhaseSix (bZ + lZ)).val + (nonAlignedPhaseSix aZ).val) % 6
              else true

private lemma nonAlignedPhaseSix_second_diff_ne {i j : Fin 6} (hij : i ≠ j) (l a b : ZMod 6)
    (ha : a ∈ FlorentineArray.numEqShiftFinset FlorentineArray.florentineSixBySixZMod j i l)
    (hb : b ∈ FlorentineArray.numEqShiftFinset FlorentineArray.florentineSixBySixZMod j i l)
    (hab : a ≠ b) :
    ((nonAlignedPhaseSix (a + l)).val + (nonAlignedPhaseSix b).val) % 6 ≠
      ((nonAlignedPhaseSix (b + l)).val + (nonAlignedPhaseSix a).val) % 6 := by
  rw [FlorentineArray.mem_numEqShiftFinset, rowZMod_florentineSixBySixZMod_eq_iff] at ha hb
  have hcheck : checkPhaseSecondDiffModSixBool = true := by decide
  let lF : Fin 6 := ⟨l.val, ZMod.val_lt l⟩
  let aF : Fin 6 := ⟨a.val, ZMod.val_lt a⟩
  let bF : Fin 6 := ⟨b.val, ZMod.val_lt b⟩
  have hl_eq : (lF.val : ZMod 6) = l := ZMod.natCast_zmod_val l
  have ha_eq : (aF.val : ZMod 6) = a := ZMod.natCast_zmod_val a
  have hb_eq : (bF.val : ZMod 6) = b := ZMod.natCast_zmod_val b
  have h1 := List.all_eq_true.mp hcheck i (List.mem_finRange i)
  have h2 := List.all_eq_true.mp h1 j (List.mem_finRange j)
  have hij_b : (i == j) = false := beq_false_of_ne hij
  rw [hij_b] at h2
  have h3 := List.all_eq_true.mp h2 lF (List.mem_finRange lF)
  have h4 := List.all_eq_true.mp h3 aF (List.mem_finRange aF)
  have h5 := List.all_eq_true.mp h4 bF (List.mem_finRange bF)
  dsimp only at h5
  rw [hl_eq, ha_eq, hb_eq] at h5
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h5
  split_ifs at h5 with hcond
  · exact bne_iff_ne.mp h5
  · exact absurd ⟨⟨ha, hb⟩, hab⟩ hcond

/-- **Counterexample 3 to Theorem 1 (`N = 6`, arbitrary `σ`)**: even when $N = 6$ ($F(6) = 6 \ge 2$)
and $C$ is the Table 1 $6 \times 6$ Florentine square attaining $|\mathcal{N}^l_{(j, i)}| = 2$,
choosing $\sigma = \mathrm{nonAlignedPhaseSix}$ yields $R_c < 12 = 2N$ for **every** primitive
$36$-th root of unity `ω`. -/
theorem maxCrossCorr_exampleSixStrictLt {ω : ℂ} (hω : IsPrimitiveRoot ω (6 ^ 2)) :
    maxCrossCorr (florentineFamily FlorentineArray.florentineSixBySixZMod ω nonAlignedPhaseSix) <
      12 := by
  have h2N : (2 * ((6 : ℕ) : ℝ)) = 12 := by norm_num
  have hle : maxCrossCorr
      (florentineFamily FlorentineArray.florentineSixBySixZMod ω nonAlignedPhaseSix) ≤ 12 := by
    rw [← h2N]
    exact maxCrossCorr_florentineFamily_le
      FlorentineArray.isFlorentineArray_florentineSixBySixZMod hω nonAlignedPhaseSix
  refine lt_of_le_of_ne hle ?_
  intro heq
  have hiff := maxCrossCorr_florentineFamily_eq_two_mul_iff
    FlorentineArray.isFlorentineArray_florentineSixBySixZMod hω nonAlignedPhaseSix
  obtain ⟨i, j, hij, τ, hnorm⟩ := hiff.mp (heq.trans h2N.symm)
  have hiff2 := norm_periodicCrossCorr_florentineFamily_eq_two_mul_iff
    FlorentineArray.isFlorentineArray_florentineSixBySixZMod hω nonAlignedPhaseSix hij τ
  obtain ⟨a, ha, b, hb, hab, hexp⟩ := hiff2.mp hnorm
  have hproj : ZMod.castHom (by decide : 6 ∣ 6 ^ 2) (ZMod 6)
      (frankExponent 6 (FlorentineArray.rowZMod FlorentineArray.florentineSixBySixZMod i)
        nonAlignedPhaseSix (lowDigit 6 τ) (highDigit 6 τ) a) =
      ZMod.castHom (by decide : 6 ∣ 6 ^ 2) (ZMod 6)
      (frankExponent 6 (FlorentineArray.rowZMod FlorentineArray.florentineSixBySixZMod i)
        nonAlignedPhaseSix (lowDigit 6 τ) (highDigit 6 τ) b) :=
    congrArg _ hexp
  have hcast_term : ∀ t₁ : ZMod 6,
      ZMod.castHom (by decide : 6 ∣ 6 ^ 2) (ZMod 6)
        (frankExponent 6 (FlorentineArray.rowZMod FlorentineArray.florentineSixBySixZMod i)
          nonAlignedPhaseSix (lowDigit 6 τ) (highDigit 6 τ) t₁) =
        (((nonAlignedPhaseSix (t₁ + lowDigit 6 τ)).val : ZMod 6) -
          ((nonAlignedPhaseSix t₁).val : ZMod 6)) := by
    intro t₁
    rw [frankExponent_def, map_sub, map_add, map_mul, map_mul, map_natCast, ZMod.natCast_self,
      zero_mul, zero_mul, zero_add]
    have hs1 : nonAlignedPhaseSix (t₁ + lowDigit 6 τ) =
        (((nonAlignedPhaseSix (t₁ + lowDigit 6 τ)).val : ℕ) : ZMod (6 ^ 2)) :=
      (ZMod.natCast_zmod_val _).symm
    have hs2 : nonAlignedPhaseSix t₁ =
        (((nonAlignedPhaseSix t₁).val : ℕ) : ZMod (6 ^ 2)) :=
      (ZMod.natCast_zmod_val _).symm
    conv_lhs => rw [hs1, hs2, map_natCast, map_natCast]
  rw [hcast_term a, hcast_term b, sub_eq_sub_iff_add_eq_add,
    ← Nat.cast_add, ← Nat.cast_add, ZMod.natCast_eq_natCast_iff] at hproj
  exact nonAlignedPhaseSix_second_diff_ne hij (lowDigit 6 τ) a b ha hb hab hproj

/-- The literal formula written in Example 1 (`main-final.tex`, line 420), which uses a $15$-th
root of unity and omits the factor $N = 6$ in the exponent on `ZMod (6 ^ 2)`. -/
def exampleOneLiteralSeq (ω : ℂ) (i : Fin 6) (t : ZMod (6 ^ 2)) : ℂ :=
  ω ^ ((FlorentineArray.rowZMod FlorentineArray.florentineSixBySixZMod i (lowDigit 6 t)).val *
    (highDigit 6 t).val)

private def shift18ModFiveExp (t : ZMod (6 ^ 2)) : ℕ :=
  let r : ℕ := (rowSixBoolVal 0 (lowDigit 6 t)) % 5
  if (highDigit 6 t).val < 3 then r else (4 * r) % 5

private def checkShift18FiberCountsBool : Bool :=
  (List.finRange 5).all fun j ↦
    let cnt := (List.finRange 36).countP fun tF ↦
      shift18ModFiveExp (tF.val : ZMod (6 ^ 2)) == j.val
    cnt == (if j.val == 0 then 12 else 6)

private lemma sum_shift18ModFiveExp_eq (u : ℂ) :
    (∑ t : ZMod (6 ^ 2), u ^ (shift18ModFiveExp t)) =
      6 + 6 * ∑ j ∈ Finset.range 5, u ^ j := by
  have hcount : ∀ j : Fin 5,
      (∑ t : ZMod (6 ^ 2), if shift18ModFiveExp t = j.val then (1 : ℕ) else 0) =
        if j.val = 0 then 12 else 6 := by
    intro j
    have hcheck : checkShift18FiberCountsBool = true := by
      simp only [checkShift18FiberCountsBool, shift18ModFiveExp, lowDigit_apply, highDigit_apply]
      decide
    have hj := List.all_eq_true.mp hcheck j (List.mem_finRange j)
    dsimp only at hj
    rw [List.countP_eq_length_filter] at hj
    have hsum_range :
        (∑ t : ZMod (6 ^ 2), if shift18ModFiveExp t = j.val then (1 : ℕ) else 0) =
          ((List.finRange 36).filter fun tF : Fin 36 ↦
            shift18ModFiveExp (tF.val : ZMod (6 ^ 2)) == j.val).length := by
      have hcard :
          (Finset.univ.filter fun t : ZMod (6 ^ 2) ↦ shift18ModFiveExp t = j.val).card =
            ((List.finRange 36).filter fun tF : Fin 36 ↦
              shift18ModFiveExp (tF.val : ZMod (6 ^ 2)) == j.val).length := by
        have hbij :
            (Finset.univ.filter fun t : ZMod (6 ^ 2) ↦ shift18ModFiveExp t = j.val).card =
              (Finset.univ.filter fun tF : Fin 36 ↦
                shift18ModFiveExp (tF.val : ZMod (6 ^ 2)) = j.val).card := by
          refine Finset.card_bij (fun t _ ↦ ⟨t.val, ZMod.val_lt t⟩) ?_ ?_ ?_
          · intro t ht
            rw [Finset.mem_filter] at ht ⊢
            refine ⟨Finset.mem_univ _, ?_⟩
            simpa only [ZMod.natCast_zmod_val] using ht.2
          · intro t₁ _ t₂ _ h
            exact ZMod.val_injective (6 ^ 2) (Fin.mk.inj h)
          · intro tF htF
            rw [Finset.mem_filter] at htF
            refine ⟨(tF.val : ZMod (6 ^ 2)), Finset.mem_filter.mpr ⟨Finset.mem_univ _, htF.2⟩,
              Fin.ext (ZMod.val_cast_of_lt tF.isLt)⟩
        rw [hbij, ← List.toFinset_card_of_nodup ((List.nodup_finRange 36).filter _)]
        congr 1
        ext tF
        simp
      rw [← hcard, Finset.sum_boole, Nat.cast_id]
    rw [hsum_range]
    split_ifs at hj with hj0
    · have hjv : j.val = 0 := beq_iff_eq.mp hj0
      rw [hjv] at hj ⊢
      simpa using beq_iff_eq.mp hj
    · have hjv : j.val ≠ 0 := fun h ↦ hj0 (beq_iff_eq.mpr h)
      simp only [hjv, ↓reduceIte]
      exact beq_iff_eq.mp hj
  have hpart : ∀ t : ZMod (6 ^ 2), shift18ModFiveExp t < 5 := by
    intro t
    dsimp only [shift18ModFiveExp]
    split_ifs
    · exact Nat.mod_lt _ (by decide)
    · exact Nat.mod_lt _ (by decide)
  have hsplit : (∑ t : ZMod (6 ^ 2), u ^ (shift18ModFiveExp t)) =
      ∑ j : Fin 5, ∑ t : ZMod (6 ^ 2),
        if shift18ModFiveExp t = j.val then u ^ j.val else 0 := by
    have hinner : ∀ t : ZMod (6 ^ 2),
        (∑ j : Fin 5, if shift18ModFiveExp t = j.val then u ^ j.val else 0) =
          u ^ (shift18ModFiveExp t) := by
      intro t
      let jt : Fin 5 := ⟨shift18ModFiveExp t, hpart t⟩
      rw [Finset.sum_eq_single jt]
      · simp [jt]
      · intro j _ hj
        have hne : shift18ModFiveExp t ≠ j.val := fun h ↦ hj (Fin.ext h.symm)
        simp [hne]
      · intro hmem
        exact absurd (Finset.mem_univ jt) hmem
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ ↦ (hinner t).symm
  rw [hsplit]
  have hterm : ∀ j : Fin 5,
      (∑ t : ZMod (6 ^ 2), if shift18ModFiveExp t = j.val then u ^ j.val else 0) =
        ((if j.val = 0 then 12 else 6 : ℕ) : ℂ) * u ^ j.val := by
    intro j
    have hmul : ∀ t : ZMod (6 ^ 2),
        (if shift18ModFiveExp t = j.val then u ^ j.val else 0) =
          ((if shift18ModFiveExp t = j.val then (1 : ℕ) else 0 : ℕ) : ℂ) * u ^ j.val := by
      intro t
      split_ifs <;> simp
    rw [Finset.sum_congr rfl fun t _ ↦ hmul t, ← Finset.sum_mul, ← Nat.cast_sum, hcount j]
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j,
    Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ ((if j = 0 then 12 else 6 : ℕ) : ℂ) * u ^ j)]
  have h0 : (∑ j ∈ Finset.range 5, ((if j = 0 then 12 else 6 : ℕ) : ℂ) * u ^ j) =
      12 * u ^ 0 + ∑ j ∈ Finset.erase (Finset.range 5) 0, (6 : ℂ) * u ^ j := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (by decide : 0 < 5))]
    simp only [↓reduceIte, Nat.cast_ofNat]
    refine congrArg (_ + ·) (Finset.sum_congr rfl fun j hj ↦ ?_)
    have hj0 : j ≠ 0 := (Finset.mem_erase.mp hj).1
    simp [hj0]
  have h6 : 6 + 6 * ∑ j ∈ Finset.range 5, u ^ j =
      12 * u ^ 0 + ∑ j ∈ Finset.erase (Finset.range 5) 0, (6 : ℂ) * u ^ j := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (by decide : 0 < 5)),
      ← Finset.mul_sum]
    simp only [pow_zero, mul_one]
    ring
  rw [h0, h6]

private lemma rowZeroSix_val (x : ZMod 6) :
    (FlorentineArray.rowZMod FlorentineArray.florentineSixBySixZMod 0 x).val =
      rowSixBoolVal 0 x := by
  rw [FlorentineArray.rowZMod_apply, FlorentineArray.florentineSixBySixZMod_apply,
    FlorentineArray.florentineSixBySix_apply]
  fin_cases x <;> decide

/-- **Counterexample 4 (Example 1 formula typo)**: for any primitive $15$-th root of unity `ω`,
the literal formula $s_0(t) = \omega^{\pi_0(t_1) t_2}$ over $\mathbb{Z}/36\mathbb{Z}$ printed in
Example 1 (`main-final.tex`, line 420) fails to be a perfect sequence (`¬ IsPerfectSequence`). -/
theorem not_isPerfectSequence_exampleOneLiteral {ω : ℂ} (hω : IsPrimitiveRoot ω 15) :
    ¬ IsPerfectSequence (exampleOneLiteralSeq ω 0) := by
  rw [isPerfectSequence_iff]
  intro hperf
  have h18ne0 : (18 : ZMod (6 ^ 2)) ≠ 0 := by decide
  have hzero := hperf 18 h18ne0
  rw [periodicAutoCorr_apply] at hzero
  have h15ne0 : (15 : ℕ) ≠ 0 := by decide
  have hpow15 : ω ^ 15 = 1 := hω.pow_eq_one
  have hω_ne : ω ≠ 0 := by
    intro h0
    rw [h0, zero_pow h15ne0] at hpow15
    exact zero_ne_one hpow15
  have hnorm1 : ‖ω‖ = 1 := by
    have hp : ‖ω‖ ^ 15 = 1 := by rw [← norm_pow, hpow15, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg ω) h15ne0).mp hp
  have hstar : star ω = ω⁻¹ := by
    have hmul : ω * star ω = 1 := by
      change ω * starRingEnd ℂ ω = 1
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm1, one_pow, Complex.ofReal_one]
    exact mul_left_cancel₀ hω_ne (by rw [hmul, mul_inv_cancel₀ hω_ne])
  set u : ℂ := ω ^ 3
  have hu5 : u ^ 5 = 1 := by
    dsimp only [u]
    rw [← pow_mul]
    exact hpow15
  have hu_ne0 : u ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by decide)] at hu5
    exact zero_ne_one hu5
  have hu_ne1 : u ≠ 1 := by
    intro hu1
    have hdvd : 15 ∣ 3 := hω.dvd_of_pow_eq_one 3 hu1
    have hle : 15 ≤ 3 := Nat.le_of_dvd (by decide) hdvd
    omega
  have hgeom : (∑ j ∈ Finset.range 5, u ^ j) = 0 := by
    rw [geom_sum_eq hu_ne1, hu5, sub_self, zero_div]
  have hterm : ∀ t : ZMod (6 ^ 2),
      exampleOneLiteralSeq ω 0 (t + 18) * star (exampleOneLiteralSeq ω 0 t) =
        u ^ (shift18ModFiveExp t) := by
    intro t
    rw [exampleOneLiteralSeq, exampleOneLiteralSeq]
    have hlow : lowDigit 6 (t + 18) = lowDigit 6 t := by
      have h18 : lowDigit 6 (18 : ZMod (6 ^ 2)) = 0 := by
        rw [lowDigit_apply]
        decide
      rw [lowDigit_add, h18, add_zero]
    rw [hlow]
    set a : ℕ := (highDigit 6 t).val
    set b : ℕ := (highDigit 6 (t + 18)).val
    have ha_lt : a < 6 := ZMod.val_lt _
    have hb_eq : b = (a + 3) % 6 := by
      have hadd18 : highDigit 6 (t + 18) = highDigit 6 t + 3 := by
        have hlow18 : lowDigit 6 (18 : ZMod (6 ^ 2)) = 0 := by
          rw [lowDigit_apply]
          decide
        have hhigh18 : highDigit 6 (18 : ZMod (6 ^ 2)) = 3 := by
          rw [highDigit_apply]
          decide
        rw [highDigit_add, hlow18, wrapCarry_zero_right, add_zero, hhigh18]
      have h3val : (3 : ZMod 6).val = 3 := by decide
      dsimp only [b, a]
      rw [hadd18, ZMod.val_add, h3val]
    rw [rowZeroSix_val]
    set r : ℕ := rowSixBoolVal 0 (lowDigit 6 t)
    have hst_pow : ∀ m : ℕ, star (ω ^ m) = (ω⁻¹) ^ m := fun m ↦ by rw [star_pow, hstar]
    rw [hst_pow]
    dsimp only [shift18ModFiveExp]
    split_ifs with ha3
    · have hb_add : b = a + 3 := by
        rw [hb_eq]
        exact Nat.mod_eq_of_lt (by omega)
      have hmul_exp : r * b = r * a + 3 * r := by
        rw [hb_add]
        ring
      rw [hmul_exp, pow_add, mul_assoc, mul_comm (ω ^ (3 * r)), ← mul_assoc,
        inv_pow, mul_inv_cancel₀ (pow_ne_zero (r * a) hω_ne), one_mul, pow_mul]
      have hur : u ^ r = u ^ (r % 5) := by
        conv_lhs => rw [← Nat.div_add_mod r 5]
        rw [pow_add, pow_mul, hu5, one_pow, one_mul]
      exact hur
    · have ha_ge : 3 ≤ a := by omega
      have hb_add : a = b + 3 := by
        rw [hb_eq, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
      have hmul_exp : r * a = r * b + 3 * r := by
        rw [hb_add]
        ring
      rw [hmul_exp, inv_pow, pow_add, mul_inv, ← mul_assoc,
        mul_inv_cancel₀ (pow_ne_zero (r * b) hω_ne), one_mul, pow_mul]
      have hu_inv : u⁻¹ = u ^ 4 := by
        refine mul_left_cancel₀ hu_ne0 ?_
        rw [mul_inv_cancel₀ hu_ne0, ← pow_succ', hu5]
      rw [← inv_pow, hu_inv, ← pow_mul]
      have hur : u ^ (4 * r) = u ^ ((4 * r) % 5) := by
        conv_lhs => rw [← Nat.div_add_mod (4 * r) 5]
        rw [pow_add, pow_mul, hu5, one_pow, one_mul]
      rw [hur]
      congr 1
      rw [← Nat.mul_mod 4 r 5]
  rw [Finset.sum_congr rfl fun t _ ↦ hterm t, sum_shift18ModFiveExp_eq u, hgeom, mul_zero,
    add_zero] at hzero
  norm_num at hzero

end ExamplesAndCounterexamples

end Papers.arxiv_2308_04837
