module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jeffrey Shallit, "A Dombi Counterexample with Positive Lower Density", arXiv:2302.02138
(2023-02-04), https://arxiv.org/abs/2302.02138v1. Original paper copyright (c) 2023 Jeffrey
Shallit, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Mathlib.RingTheory.PowerSeries.Expand
public import Papers.arxiv_2302_02138.Defs

import TauCeti.Data.Nat.Digits

/-!
# Generating-Function Recurrences, 27-State Invariant, and DFAO for `shallitF`

This module develops the formal power series recurrences in `ℤ⟦X⟧` for
`Papers.arxiv_2302_02138.shallitCompl` and its 2-fold and 3-fold representation counts, extracts
base-4 recurrences, establishes the 27-state invariant closure for the 5-tuple recurrence state,
proves the inequality `shallitDiff n ≥ 4 * shallitDiff (n / 4) - 18`, determines the exact
28-element range of `Papers.arxiv_2302_02138.shallitF`, and builds computable fast evaluators
together with the binary MSB DFAO `Papers.arxiv_2302_02138.gfBinDFAO` establishing
`TauCeti.IsAutomatic 2 shallitF`.

## Main declarations

- `Papers.arxiv_2302_02138.shallitInd`, `Papers.arxiv_2302_02138.shallitB`,
  `Papers.arxiv_2302_02138.shallitRep2`, `Papers.arxiv_2302_02138.shallitDiff2`,
  `Papers.arxiv_2302_02138.shallitDD`: auxiliary indicator, 2-tuple count, and backward
  difference sequences.
- `Papers.arxiv_2302_02138.genA`, `Papers.arxiv_2302_02138.genR2`,
  `Papers.arxiv_2302_02138.genR3`, `Papers.arxiv_2302_02138.genB`,
  `Papers.arxiv_2302_02138.genD2`, `Papers.arxiv_2302_02138.genD`,
  `Papers.arxiv_2302_02138.genDD`, `Papers.arxiv_2302_02138.polyP`: formal power series in
  `ℤ⟦X⟧`, coefficient formulas, and exact `PowerSeries.expand 4` functional equations (`genA_eq`,
  `genB_eq`, `genD2_eq`, `genD_sub_four_mul_eq`, `genDD_eq`).
- `Papers.arxiv_2302_02138.shallitB_four_mul_add`,
  `Papers.arxiv_2302_02138.shallitDiff2_four_mul_add`,
  `Papers.arxiv_2302_02138.shallitF_four_mul_add`,
  `Papers.arxiv_2302_02138.shallitDD_four_mul_add`: base-4 recurrences for `q ≥ 2` and `q ≥ 3`.
- `Papers.arxiv_2302_02138.Tuple5`, `Papers.arxiv_2302_02138.tupleT`,
  `Papers.arxiv_2302_02138.stepT`, `Papers.arxiv_2302_02138.fT`,
  `Papers.arxiv_2302_02138.invariant27Finset`, `Papers.arxiv_2302_02138.shallitFRangeList`:
  5-tuple state transition, 27-state invariant closure (`tupleT_mem_invariant27Finset`),
  `\eqref{ineq}` (`shallitDiff_ge_four_mul_sub_18`), and exact 28-element range
  (`range_shallitF_eq`).
- `Papers.arxiv_2302_02138.tupleTNat`, `Papers.arxiv_2302_02138.shallitFNat`,
  `Papers.arxiv_2302_02138.shallitDiffNat`, `Papers.arxiv_2302_02138.GFBinState`,
  `Papers.arxiv_2302_02138.gfBinDFAO`, `Papers.arxiv_2302_02138.gfBinStateOfNat`,
  `Papers.arxiv_2302_02138.eval_gfBinDFAO`,
  `Papers.arxiv_2302_02138.output_eval_gfBinDFAO`,
  `Papers.arxiv_2302_02138.isAutomatic_two_shallitF`: computable fast evaluators, binary MSB
  output automaton, and `2`-automaticity of `shallitF`.

## Source correspondence

- `examp.tex` (Section 1 and ):
  `Papers.arxiv_2302_02138.genA_eq`, `Papers.arxiv_2302_02138.genB_eq`,
  `Papers.arxiv_2302_02138.genD2_eq`, `Papers.arxiv_2302_02138.genD_sub_four_mul_eq`,
  `Papers.arxiv_2302_02138.genDD_eq`, `Papers.arxiv_2302_02138.shallitF_four_mul_add`,
  `Papers.arxiv_2302_02138.invariant27Finset`, `Papers.arxiv_2302_02138.shallitF_ge_neg_18`,
  `Papers.arxiv_2302_02138.shallitDiff_ge_four_mul_sub_18`,
  `Papers.arxiv_2302_02138.range_shallitF_eq`,
  `Papers.arxiv_2302_02138.isAutomatic_two_shallitF`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2302_02138

open scoped PowerSeries

/-! ### 1. Auxiliary indicator and difference sequences -/

section AuxiliarySequences

/-- Characteristic indicator `ℕ → ℤ` of `shallitCompl`. -/
def shallitInd (n : ℕ) : ℤ :=
  if n ∈ shallitCompl then 1 else 0

/-- Definitional unfolding of `shallitInd`. -/
theorem shallitInd_def (n : ℕ) :
    shallitInd n = if n ∈ shallitCompl then 1 else 0 := by
  rfl

/-- Agreement of `shallitInd` with `Set.indicator` on `shallitCompl`. -/
theorem shallitInd_eq_indicator (n : ℕ) :
    shallitInd n = shallitCompl.indicator (1 : ℕ → ℤ) n := by
  rw [shallitInd_def]
  by_cases hn : n ∈ shallitCompl <;> simp [hn]

/-- First backward difference `b(n) := a(n) - a(n - 1)` of `shallitInd`, with `a(-1) = 0`. -/
def shallitB (n : ℕ) : ℤ :=
  shallitInd n - if n = 0 then 0 else shallitInd (n - 1)

/-- Definitional unfolding of `shallitB`. -/
theorem shallitB_def (n : ℕ) :
    shallitB n = shallitInd n - if n = 0 then 0 else shallitInd (n - 1) := by
  rfl

/-- Evaluation of `shallitB` at `0`. -/
@[simp]
theorem shallitB_zero : shallitB 0 = 1 := by
  rw [shallitB_def, shallitInd_def]
  simp

/-- Evaluation of `shallitB` at `n + 1`. -/
@[simp]
theorem shallitB_succ (n : ℕ) : shallitB (n + 1) = shallitInd (n + 1) - shallitInd n := by
  rw [shallitB_def]
  simp

/-- Number of ordered pairs `(i, j)` in `shallitCompl` summing to `n`, i.e. `r(2, A, n)`. -/
noncomputable def shallitRep2 (n : ℕ) : ℕ :=
  shallitCompl.tupleRepCount 2 n

/-- Definitional unfolding of `shallitRep2`. -/
theorem shallitRep2_def (n : ℕ) :
    shallitRep2 n = shallitCompl.tupleRepCount 2 n := by
  rfl

/-- First backward difference `d₂(n) := r(2, A, n) - r(2, A, n - 1)` in `ℤ`, with
`r(2, A, -1) = 0`. -/
noncomputable def shallitDiff2 (n : ℕ) : ℤ :=
  (shallitRep2 n : ℤ) - if n = 0 then 0 else (shallitRep2 (n - 1) : ℤ)

/-- Definitional unfolding of `shallitDiff2`. -/
theorem shallitDiff2_def (n : ℕ) :
    shallitDiff2 n = (shallitRep2 n : ℤ) - if n = 0 then 0 else (shallitRep2 (n - 1) : ℤ) := by
  rfl

/-- Evaluation of `shallitDiff2` at `n + 1`. -/
@[simp]
theorem shallitDiff2_succ (n : ℕ) :
    shallitDiff2 (n + 1) = (shallitRep2 (n + 1) : ℤ) - (shallitRep2 n : ℤ) := by
  rw [shallitDiff2_def]
  simp

/-- Second backward difference `dd(n) := d(n) - d(n - 1)` of `shallitDiff`, with `d(-1) = 0`. -/
noncomputable def shallitDD (n : ℕ) : ℤ :=
  shallitDiff n - if n = 0 then 0 else shallitDiff (n - 1)

/-- Definitional unfolding of `shallitDD`. -/
theorem shallitDD_def (n : ℕ) :
    shallitDD n = shallitDiff n - if n = 0 then 0 else shallitDiff (n - 1) := by
  rfl

/-- Evaluation of `shallitDD` at `0`. -/
@[simp]
theorem shallitDD_zero : shallitDD 0 = 1 := by
  rw [shallitDD_def]
  simp

/-- Evaluation of `shallitDD` at `n + 1`. -/
@[simp]
theorem shallitDD_succ (n : ℕ) : shallitDD (n + 1) = shallitDiff (n + 1) - shallitDiff n := by
  rw [shallitDD_def]
  simp

end AuxiliarySequences

/-! ### 2. Generating functions in `ℤ⟦X⟧` and base-4 recurrences -/

section GeneratingSeries

/-- Generating function `A(X) = ∑_{n ∈ shallitCompl} X^n` in `ℤ⟦X⟧`. -/
noncomputable def genA : ℤ⟦X⟧ :=
  PowerSeries.mk shallitInd

/-- Definitional unfolding of `genA`. -/
theorem genA_def : genA = PowerSeries.mk shallitInd := by
  rfl

/-- Generating function `A(X)^2` of `shallitRep2` in `ℤ⟦X⟧`. -/
noncomputable def genR2 : ℤ⟦X⟧ :=
  genA ^ 2

/-- Definitional unfolding of `genR2`. -/
theorem genR2_def : genR2 = genA ^ 2 := by
  rfl

/-- Generating function `A(X)^3` of `shallitRep3` in `ℤ⟦X⟧`. -/
noncomputable def genR3 : ℤ⟦X⟧ :=
  genA ^ 3

/-- Definitional unfolding of `genR3`. -/
theorem genR3_def : genR3 = genA ^ 3 := by
  rfl

/-- Generating function `(1 - X) * A(X)` of `shallitB` in `ℤ⟦X⟧`. -/
noncomputable def genB : ℤ⟦X⟧ :=
  (1 - PowerSeries.X) * genA

/-- Definitional unfolding of `genB`. -/
theorem genB_def : genB = (1 - PowerSeries.X) * genA := by
  rfl

/-- Generating function `(1 - X) * A(X)^2` of `shallitDiff2` in `ℤ⟦X⟧`. -/
noncomputable def genD2 : ℤ⟦X⟧ :=
  (1 - PowerSeries.X) * genR2

/-- Definitional unfolding of `genD2`. -/
theorem genD2_def : genD2 = (1 - PowerSeries.X) * genR2 := by
  rfl

/-- Generating function `(1 - X) * A(X)^3` of `shallitDiff` in `ℤ⟦X⟧`. -/
noncomputable def genD : ℤ⟦X⟧ :=
  (1 - PowerSeries.X) * genR3

/-- Definitional unfolding of `genD`. -/
theorem genD_def : genD = (1 - PowerSeries.X) * genR3 := by
  rfl

/-- Generating function `(1 - X)^2 * A(X)^3` of `shallitDD` in `ℤ⟦X⟧`. -/
noncomputable def genDD : ℤ⟦X⟧ :=
  (1 - PowerSeries.X) * genD

/-- Definitional unfolding of `genDD`. -/
theorem genDD_def : genDD = (1 - PowerSeries.X) * genD := by
  rfl

/-- The base-4 block multiplier polynomial `P(X) = 1 + X + X^2 + X^3` in `ℤ⟦X⟧`. -/
noncomputable def polyP : ℤ⟦X⟧ :=
  1 + PowerSeries.X + PowerSeries.X ^ 2 + PowerSeries.X ^ 3

/-- Definitional unfolding of `polyP`. -/
theorem polyP_def :
    polyP = 1 + PowerSeries.X + PowerSeries.X ^ 2 + PowerSeries.X ^ 3 := by
  rfl

/-- The `n`-th coefficient of `genA` is `shallitInd n`. -/
@[simp]
theorem coeff_genA (n : ℕ) : PowerSeries.coeff n genA = shallitInd n := by
  rw [genA_def, PowerSeries.coeff_mk]

private lemma genA_eq_mk_indicator :
    genA = PowerSeries.mk (shallitCompl.indicator (1 : ℕ → ℤ)) := by
  ext n
  rw [coeff_genA, PowerSeries.coeff_mk, shallitInd_eq_indicator]

/-- The `n`-th coefficient of `genR2` is `(shallitRep2 n : ℤ)`. -/
@[simp]
theorem coeff_genR2 (n : ℕ) : PowerSeries.coeff n genR2 = (shallitRep2 n : ℤ) := by
  rw [genR2_def, genA_eq_mk_indicator, PowerSeries.coeff_mk_indicator_pow, shallitRep2_def]

/-- The `n`-th coefficient of `genR3` is `(shallitRep3 n : ℤ)`. -/
@[simp]
theorem coeff_genR3 (n : ℕ) : PowerSeries.coeff n genR3 = (shallitRep3 n : ℤ) := by
  rw [genR3_def, genA_eq_mk_indicator, PowerSeries.coeff_mk_indicator_pow, shallitRep3_def]

private lemma coeff_one_sub_X_mul (f : ℤ⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n ((1 - PowerSeries.X) * f) =
      PowerSeries.coeff n f - if n = 0 then 0 else PowerSeries.coeff (n - 1) f := by
  rw [sub_mul, one_mul, map_sub]
  congr 1
  rw [← pow_one (PowerSeries.X : ℤ⟦X⟧), PowerSeries.coeff_X_pow_mul']
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have h1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    simp [hn, h1]

/-- The `n`-th coefficient of `genB` is `shallitB n`. -/
@[simp]
theorem coeff_genB (n : ℕ) : PowerSeries.coeff n genB = shallitB n := by
  rw [genB_def, coeff_one_sub_X_mul, shallitB_def]
  simp only [coeff_genA]

/-- The `n`-th coefficient of `genD2` is `shallitDiff2 n`. -/
@[simp]
theorem coeff_genD2 (n : ℕ) : PowerSeries.coeff n genD2 = shallitDiff2 n := by
  rw [genD2_def, coeff_one_sub_X_mul, shallitDiff2_def]
  simp only [coeff_genR2]

/-- The `n`-th coefficient of `genD` is `shallitDiff n`. -/
@[simp]
theorem coeff_genD (n : ℕ) : PowerSeries.coeff n genD = shallitDiff n := by
  rw [genD_def, coeff_one_sub_X_mul, shallitDiff_def]
  simp only [coeff_genR3]

/-- The `n`-th coefficient of `genDD` is `shallitDD n`. -/
@[simp]
theorem coeff_genDD (n : ℕ) : PowerSeries.coeff n genDD = shallitDD n := by
  rw [genDD_def, coeff_one_sub_X_mul, shallitDD_def]
  simp only [coeff_genD]

private lemma coeff_X_pow_mul_expand4 (f : ℤ⟦X⟧) {k : ℕ} (hk : k < 4) (n : ℕ) :
    PowerSeries.coeff n
        (PowerSeries.X ^ k * PowerSeries.expand 4 (by decide : (4 : ℕ) ≠ 0) f) =
      if n % 4 = k then PowerSeries.coeff (n / 4) f else 0 := by
  rw [PowerSeries.coeff_X_pow_mul']
  by_cases hkn : k ≤ n <;> by_cases hmod : n % 4 = k
  · have hdvd : 4 ∣ n - k := by omega
    have hdiv : (n - k) / 4 = n / 4 := by omega
    simp [hkn, hmod, PowerSeries.coeff_expand, hdvd, hdiv]
  · have hndvd : ¬ 4 ∣ n - k := by omega
    simp [hkn, hmod, PowerSeries.coeff_expand, hndvd]
  · omega
  · simp [hkn, hmod]

private lemma coeff_polyP_mul_expand4 (f : ℤ⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n (polyP * PowerSeries.expand 4 (by decide : (4 : ℕ) ≠ 0) f) =
      PowerSeries.coeff (n / 4) f := by
  rw [polyP_def]
  have hmul :
      (1 + PowerSeries.X + PowerSeries.X ^ 2 + PowerSeries.X ^ 3) *
          PowerSeries.expand 4 (by decide : (4 : ℕ) ≠ 0) f =
        PowerSeries.X ^ 0 * PowerSeries.expand 4 (by decide : (4 : ℕ) ≠ 0) f +
          PowerSeries.X ^ 1 * PowerSeries.expand 4 (by decide : (4 : ℕ) ≠ 0) f +
          PowerSeries.X ^ 2 * PowerSeries.expand 4 (by decide : (4 : ℕ) ≠ 0) f +
          PowerSeries.X ^ 3 * PowerSeries.expand 4 (by decide : (4 : ℕ) ≠ 0) f := by
    ring
  rw [hmul, map_add, map_add, map_add,
    coeff_X_pow_mul_expand4 f (k := 0) (by decide),
    coeff_X_pow_mul_expand4 f (k := 1) (by decide),
    coeff_X_pow_mul_expand4 f (k := 2) (by decide),
    coeff_X_pow_mul_expand4 f (k := 3) (by decide)]
  rcases (by omega : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3) with h | h | h | h <;>
    simp [h]

/-- Exact functional equation for `genA` under base-4 expansion:
`A(X) = P(X) * A(X^4) - X^3`. -/
theorem genA_eq :
    genA = polyP * PowerSeries.expand 4 (by decide : (4 : ℕ) ≠ 0) genA - PowerSeries.X ^ 3 := by
  ext n
  rw [coeff_genA, map_sub, coeff_polyP_mul_expand4, PowerSeries.coeff_X_pow, coeff_genA]
  rcases lt_or_ge n 4 with hn4 | hn4
  · interval_cases n <;> simp [shallitInd_def]
  · have hq : 0 < n / 4 := Nat.div_pos hn4 (by decide)
    have hr : n % 4 < 4 := Nat.mod_lt n (by decide)
    have hdecomp : 4 * (n / 4) + n % 4 = n := Nat.div_add_mod n 4
    have hiff : n ∈ shallitCompl ↔ n / 4 ∈ shallitCompl := by
      conv_lhs => rw [← hdecomp]
      exact mem_shallitCompl_four_mul_add hq hr
    have hne : n ≠ 3 := by omega
    simp [shallitInd_def, hiff, hne]

private lemma one_sub_X_mul_polyP :
    (1 - PowerSeries.X) * polyP = 1 - PowerSeries.X ^ 4 := by
  rw [polyP_def]
  ring

private lemma polyP_sq :
    polyP ^ 2 =
      4 * polyP - (3 + 2 * PowerSeries.X + PowerSeries.X ^ 2) * (1 - PowerSeries.X ^ 4) := by
  rw [polyP_def]
  ring

private lemma expand4_one_sub_X :
    PowerSeries.expand 4 (by decide : (4 : ℕ) ≠ 0) (1 - PowerSeries.X : ℤ⟦X⟧) =
      1 - PowerSeries.X ^ 4 := by
  simp

private lemma expand4_genB :
    PowerSeries.expand 4 (by decide : (4 : ℕ) ≠ 0) genB =
      (1 - PowerSeries.X ^ 4) * PowerSeries.expand 4 (by decide : (4 : ℕ) ≠ 0) genA := by
  rw [genB_def, map_mul, expand4_one_sub_X]

private lemma expand4_genD2 :
    PowerSeries.expand 4 (by decide : (4 : ℕ) ≠ 0) genD2 =
      PowerSeries.expand 4 (by decide : (4 : ℕ) ≠ 0) genB *
        PowerSeries.expand 4 (by decide : (4 : ℕ) ≠ 0) genA := by
  rw [genD2_def, genR2_def, sq, ← mul_assoc, ← genB_def, map_mul]

private lemma expand4_genD :
    PowerSeries.expand 4 (by decide : (4 : ℕ) ≠ 0) genD =
      PowerSeries.expand 4 (by decide : (4 : ℕ) ≠ 0) genD2 *
        PowerSeries.expand 4 (by decide : (4 : ℕ) ≠ 0) genA := by
  rw [genD_def, genR3_def, pow_succ, ← mul_assoc, ← genR2_def, ← genD2_def, map_mul]

private lemma expand4_genDD :
    PowerSeries.expand 4 (by decide : (4 : ℕ) ≠ 0) genDD =
      (1 - PowerSeries.X ^ 4) * PowerSeries.expand 4 (by decide : (4 : ℕ) ≠ 0) genD := by
  rw [genDD_def, map_mul, expand4_one_sub_X]

/-- Exact functional equation for `genB` under base-4 expansion:
`B(X) = B(X^4) - X^3 + X^4`. -/
theorem genB_eq :
    genB = PowerSeries.expand 4 (by decide : (4 : ℕ) ≠ 0) genB -
      PowerSeries.X ^ 3 + PowerSeries.X ^ 4 := by
  linear_combination
    genB_def + (1 - PowerSeries.X) * genA_eq - expand4_genB +
      PowerSeries.expand 4 (by decide : (4 : ℕ) ≠ 0) genA * one_sub_X_mul_polyP

/-- Exact functional equation for `genD2` under base-4 expansion:
`D₂(X) = P(X) * D₂(X^4) - 2 * X^3 * B(X^4) + X^6 - X^7`. -/
theorem genD2_eq :
    genD2 = polyP * PowerSeries.expand 4 (by decide : (4 : ℕ) ≠ 0) genD2 -
      2 * PowerSeries.X ^ 3 * PowerSeries.expand 4 (by decide : (4 : ℕ) ≠ 0) genB +
      PowerSeries.X ^ 6 - PowerSeries.X ^ 7 := by
  have hprod : genD2 = genB * genA := by
    rw [genD2_def, genB_def, genR2_def, sq, mul_assoc]
  linear_combination
    hprod + genA * genB_eq +
      (PowerSeries.expand 4 (by decide : (4 : ℕ) ≠ 0) genB - PowerSeries.X ^ 3 +
        PowerSeries.X ^ 4) * genA_eq -
      polyP * expand4_genD2 -
      PowerSeries.X ^ 3 * PowerSeries.expand 4 (by decide : (4 : ℕ) ≠ 0) genA *
        one_sub_X_mul_polyP +
      PowerSeries.X ^ 3 * expand4_genB

/-- Exact functional equation for `genD - 4 * P(X) * D(X^4)` in `ℤ⟦X⟧`. -/
theorem genD_sub_four_mul_eq :
    genD - 4 * polyP * PowerSeries.expand 4 (by decide : (4 : ℕ) ≠ 0) genD =
      -(3 + 2 * PowerSeries.X + PowerSeries.X ^ 2) *
          PowerSeries.expand 4 (by decide : (4 : ℕ) ≠ 0) genDD -
        3 * PowerSeries.X ^ 3 * polyP * PowerSeries.expand 4 (by decide : (4 : ℕ) ≠ 0) genD2 +
        3 * PowerSeries.X ^ 6 * PowerSeries.expand 4 (by decide : (4 : ℕ) ≠ 0) genB -
        PowerSeries.X ^ 9 + PowerSeries.X ^ 10 := by
  have hprod : genD = genD2 * genA := by
    rw [genD_def, genD2_def, genR3_def, genR2_def, pow_succ, mul_assoc]
  linear_combination
    hprod + genA * genD2_eq +
      (polyP * PowerSeries.expand 4 (by decide : (4 : ℕ) ≠ 0) genD2 -
        2 * PowerSeries.X ^ 3 * PowerSeries.expand 4 (by decide : (4 : ℕ) ≠ 0) genB +
        PowerSeries.X ^ 6 - PowerSeries.X ^ 7) * genA_eq -
      polyP ^ 2 * expand4_genD +
      PowerSeries.expand 4 (by decide : (4 : ℕ) ≠ 0) genD * polyP_sq +
      (3 + 2 * PowerSeries.X + PowerSeries.X ^ 2) * expand4_genDD +
      2 * PowerSeries.X ^ 3 * polyP * expand4_genD2 +
      PowerSeries.X ^ 6 * PowerSeries.expand 4 (by decide : (4 : ℕ) ≠ 0) genA *
        one_sub_X_mul_polyP -
      PowerSeries.X ^ 6 * expand4_genB

/-- Exact functional equation for `genDD` under base-4 expansion in `ℤ⟦X⟧`. -/
theorem genDD_eq :
    genDD = polyP * PowerSeries.expand 4 (by decide : (4 : ℕ) ≠ 0) genDD -
      3 * PowerSeries.X ^ 3 * PowerSeries.expand 4 (by decide : (4 : ℕ) ≠ 0) genD2 +
      3 * PowerSeries.X ^ 7 * PowerSeries.expand 4 (by decide : (4 : ℕ) ≠ 0) genD2 +
      3 * PowerSeries.X ^ 6 * PowerSeries.expand 4 (by decide : (4 : ℕ) ≠ 0) genB -
      3 * PowerSeries.X ^ 7 * PowerSeries.expand 4 (by decide : (4 : ℕ) ≠ 0) genB -
      PowerSeries.X ^ 9 + 2 * PowerSeries.X ^ 10 - PowerSeries.X ^ 11 := by
  have hpoly :
      4 - (1 - PowerSeries.X) * (3 + 2 * PowerSeries.X + PowerSeries.X ^ 2) = polyP := by
    rw [polyP_def]
    ring
  linear_combination
    genDD_def + (1 - PowerSeries.X) * genD_sub_four_mul_eq +
      4 * PowerSeries.expand 4 (by decide : (4 : ℕ) ≠ 0) genD * one_sub_X_mul_polyP -
      4 * expand4_genDD +
      PowerSeries.expand 4 (by decide : (4 : ℕ) ≠ 0) genDD * hpoly -
      3 * PowerSeries.X ^ 3 * PowerSeries.expand 4 (by decide : (4 : ℕ) ≠ 0) genD2 *
        one_sub_X_mul_polyP

/-- The `n`-th coefficient of `genD - 4 * polyP * expand 4 genD` equals `shallitF n`. -/
@[simp]
theorem coeff_genD_sub_four_mul (n : ℕ) :
    PowerSeries.coeff n
        (genD - 4 * polyP * PowerSeries.expand 4 (by decide : (4 : ℕ) ≠ 0) genD) =
      shallitF n := by
  rw [map_sub, coeff_genD, mul_assoc, PowerSeries.coeff_ofNat_mul, coeff_polyP_mul_expand4,
    coeff_genD, shallitF_def]

/-- Base-4 recurrence for `shallitB` when `q ≥ 2` and `r < 4`. -/
theorem shallitB_four_mul_add {q r : ℕ} (hq : 2 ≤ q) (hr : r < 4) :
    shallitB (4 * q + r) = if r = 0 then shallitB q else 0 := by
  rw [← coeff_genB, genB_eq, map_add, map_sub, PowerSeries.coeff_expand, PowerSeries.coeff_X_pow,
    PowerSeries.coeff_X_pow, coeff_genB]
  have hne3 : 4 * q + r ≠ 3 := by omega
  have hne4 : 4 * q + r ≠ 4 := by omega
  simp only [hne3, hne4, ↓reduceIte, sub_zero, add_zero]
  by_cases hr0 : r = 0
  · subst hr0
    simp [Nat.mul_div_right q (by decide : 0 < 4)]
  · have hndvd : ¬ 4 ∣ 4 * q + r := by omega
    simp [hr0, hndvd]

/-- Base-4 recurrence for `shallitDiff2` when `q ≥ 2` and `r < 4`. -/
theorem shallitDiff2_four_mul_add {q r : ℕ} (hq : 2 ≤ q) (hr : r < 4) :
    shallitDiff2 (4 * q + r) =
      if r = 3 then shallitDiff2 q - 2 * shallitB q else shallitDiff2 q := by
  rw [← coeff_genD2, genD2_eq]
  have hrw :
      polyP * PowerSeries.expand 4 (by decide : (4 : ℕ) ≠ 0) genD2 -
          2 * PowerSeries.X ^ 3 * PowerSeries.expand 4 (by decide : (4 : ℕ) ≠ 0) genB +
          PowerSeries.X ^ 6 - PowerSeries.X ^ 7 =
        polyP * PowerSeries.expand 4 (by decide : (4 : ℕ) ≠ 0) genD2 -
          2 * (PowerSeries.X ^ 3 * PowerSeries.expand 4 (by decide : (4 : ℕ) ≠ 0) genB) +
          PowerSeries.X ^ 6 - PowerSeries.X ^ 7 := by
    ring
  rw [hrw, map_sub, map_add, map_sub, coeff_polyP_mul_expand4, PowerSeries.coeff_ofNat_mul,
    coeff_X_pow_mul_expand4 genB (k := 3) (by decide), PowerSeries.coeff_X_pow,
    PowerSeries.coeff_X_pow, coeff_genD2, coeff_genB]
  have hne6 : 4 * q + r ≠ 6 := by omega
  have hne7 : 4 * q + r ≠ 7 := by omega
  have hdiv : (4 * q + r) / 4 = q := by omega
  have hmod : (4 * q + r) % 4 = r := by omega
  simp only [hne6, hne7, ↓reduceIte, add_zero, sub_zero, hdiv, hmod]
  split_ifs <;> ring

private lemma coeff_X_pow_mul_expand4_of_le (f : ℤ⟦X⟧) {m n : ℕ} (hmn : m ≤ n) :
    PowerSeries.coeff n
        (PowerSeries.X ^ m * PowerSeries.expand 4 (by decide : (4 : ℕ) ≠ 0) f) =
      if 4 ∣ n - m then PowerSeries.coeff ((n - m) / 4) f else 0 := by
  rw [PowerSeries.coeff_X_pow_mul', ite_eq_left hmn, PowerSeries.coeff_expand]

private lemma coeff_X_pow_six_mul_expand4 (f : ℤ⟦X⟧) {q r : ℕ} (hq : 2 ≤ q) (hr : r < 4) :
    PowerSeries.coeff (4 * q + r)
        (PowerSeries.X ^ 6 * PowerSeries.expand 4 (by decide : (4 : ℕ) ≠ 0) f) =
      if r = 2 then PowerSeries.coeff (q - 1) f else 0 := by
  rw [coeff_X_pow_mul_expand4_of_le f (by omega)]
  rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3) with rfl | rfl | rfl | rfl
  · rw [ite_eq_right (by omega : ¬ 4 ∣ 4 * q + 0 - 6), ite_eq_right (by decide : ¬ (0 = 2))]
  · rw [ite_eq_right (by omega : ¬ 4 ∣ 4 * q + 1 - 6), ite_eq_right (by decide : ¬ (1 = 2))]
  · rw [ite_eq_left (by omega : 4 ∣ 4 * q + 2 - 6), ite_eq_left (rfl : 2 = 2),
      show (4 * q + 2 - 6) / 4 = q - 1 by omega]
  · rw [ite_eq_right (by omega : ¬ 4 ∣ 4 * q + 3 - 6), ite_eq_right (by decide : ¬ (3 = 2))]

private lemma coeff_X_pow_seven_mul_expand4 (f : ℤ⟦X⟧) {q r : ℕ} (hq : 2 ≤ q) (hr : r < 4) :
    PowerSeries.coeff (4 * q + r)
        (PowerSeries.X ^ 7 * PowerSeries.expand 4 (by decide : (4 : ℕ) ≠ 0) f) =
      if r = 3 then PowerSeries.coeff (q - 1) f else 0 := by
  rw [coeff_X_pow_mul_expand4_of_le f (by omega)]
  rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3) with rfl | rfl | rfl | rfl
  · rw [ite_eq_right (by omega : ¬ 4 ∣ 4 * q + 0 - 7), ite_eq_right (by decide : ¬ (0 = 3))]
  · rw [ite_eq_right (by omega : ¬ 4 ∣ 4 * q + 1 - 7), ite_eq_right (by decide : ¬ (1 = 3))]
  · rw [ite_eq_right (by omega : ¬ 4 ∣ 4 * q + 2 - 7), ite_eq_right (by decide : ¬ (2 = 3))]
  · rw [ite_eq_left (by omega : 4 ∣ 4 * q + 3 - 7), ite_eq_left (rfl : 3 = 3),
      show (4 * q + 3 - 7) / 4 = q - 1 by omega]

/-- Base-4 recurrence for `shallitF` when `q ≥ 3` and `r : Fin 4`. -/
theorem shallitF_four_mul_add {q : ℕ} (hq : 3 ≤ q) (r : Fin 4) :
    shallitF (4 * q + r.1) =
      match r.1 with
      | 0 => -3 * shallitDD q - 3 * shallitDiff2 (q - 1)
      | 1 => -2 * shallitDD q - 3 * shallitDiff2 (q - 1)
      | 2 => -shallitDD q - 3 * shallitDiff2 (q - 1) + 3 * shallitB (q - 1)
      | _ => -3 * shallitDiff2 q := by
  rw [← coeff_genD_sub_four_mul, genD_sub_four_mul_eq]
  have hrw :
      -(3 + 2 * PowerSeries.X + PowerSeries.X ^ 2) *
            PowerSeries.expand 4 (by decide : (4 : ℕ) ≠ 0) genDD -
          3 * PowerSeries.X ^ 3 * polyP * PowerSeries.expand 4 (by decide : (4 : ℕ) ≠ 0) genD2 +
          3 * PowerSeries.X ^ 6 * PowerSeries.expand 4 (by decide : (4 : ℕ) ≠ 0) genB -
          PowerSeries.X ^ 9 + PowerSeries.X ^ 10 =
        -(3 * (PowerSeries.X ^ 0 * PowerSeries.expand 4 (by decide : (4 : ℕ) ≠ 0) genDD) +
            2 * (PowerSeries.X ^ 1 * PowerSeries.expand 4 (by decide : (4 : ℕ) ≠ 0) genDD) +
            PowerSeries.X ^ 2 * PowerSeries.expand 4 (by decide : (4 : ℕ) ≠ 0) genDD) -
          3 * (PowerSeries.X ^ 3 * (polyP * PowerSeries.expand 4 (by decide : (4 : ℕ) ≠ 0) genD2)) +
          3 * (PowerSeries.X ^ 6 * PowerSeries.expand 4 (by decide : (4 : ℕ) ≠ 0) genB) -
          PowerSeries.X ^ 9 + PowerSeries.X ^ 10 := by
    ring
  have hge3 : 3 ≤ 4 * q + r.1 := by omega
  have hne9 : 4 * q + r.1 ≠ 9 := by omega
  have hne10 : 4 * q + r.1 ≠ 10 := by omega
  rw [hrw, map_add, map_sub, map_add, map_sub, map_neg, map_add, map_add,
    PowerSeries.coeff_ofNat_mul, PowerSeries.coeff_ofNat_mul,
    PowerSeries.coeff_ofNat_mul, PowerSeries.coeff_ofNat_mul,
    coeff_X_pow_mul_expand4 genDD (k := 0) (by decide),
    coeff_X_pow_mul_expand4 genDD (k := 1) (by decide),
    coeff_X_pow_mul_expand4 genDD (k := 2) (by decide),
    PowerSeries.coeff_X_pow_mul', ite_eq_left hge3,
    coeff_polyP_mul_expand4, coeff_X_pow_six_mul_expand4 genB (by omega) r.isLt,
    PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow,
    coeff_genDD, coeff_genD2, coeff_genB]
  simp only [hne9, hne10, ↓reduceIte, sub_zero, add_zero]
  fin_cases r <;> dsimp only
  · rw [show (4 * q + 0) % 4 = 0 by omega, show (4 * q + 0) / 4 = q by omega,
      show (4 * q + 0 - 3) / 4 = q - 1 by omega]
    simp
  · rw [show (4 * q + 1) % 4 = 1 by omega, show (4 * q + 1) / 4 = q by omega,
      show (4 * q + 1 - 3) / 4 = q - 1 by omega]
    simp
  · rw [show (4 * q + 2) % 4 = 2 by omega, show (4 * q + 2) / 4 = q by omega,
      show (4 * q + 2 - 3) / 4 = q - 1 by omega]
    simp
  · rw [show (4 * q + 3) % 4 = 3 by omega, show (4 * q + 3 - 3) / 4 = q by omega]
    simp

/-- Base-4 recurrence for `shallitDD` when `q ≥ 3` and `r : Fin 4`. -/
theorem shallitDD_four_mul_add {q : ℕ} (hq : 3 ≤ q) (r : Fin 4) :
    shallitDD (4 * q + r.1) =
      match r.1 with
      | 0 => shallitDD q
      | 1 => shallitDD q
      | 2 => shallitDD q + 3 * shallitB (q - 1)
      | _ => shallitDD q - 3 * shallitDiff2 q + 3 * shallitDiff2 (q - 1) -
          3 * shallitB (q - 1) := by
  rw [← coeff_genDD, genDD_eq]
  have hrw :
      polyP * PowerSeries.expand 4 (by decide : (4 : ℕ) ≠ 0) genDD -
          3 * PowerSeries.X ^ 3 * PowerSeries.expand 4 (by decide : (4 : ℕ) ≠ 0) genD2 +
          3 * PowerSeries.X ^ 7 * PowerSeries.expand 4 (by decide : (4 : ℕ) ≠ 0) genD2 +
          3 * PowerSeries.X ^ 6 * PowerSeries.expand 4 (by decide : (4 : ℕ) ≠ 0) genB -
          3 * PowerSeries.X ^ 7 * PowerSeries.expand 4 (by decide : (4 : ℕ) ≠ 0) genB -
          PowerSeries.X ^ 9 + 2 * PowerSeries.X ^ 10 - PowerSeries.X ^ 11 =
        polyP * PowerSeries.expand 4 (by decide : (4 : ℕ) ≠ 0) genDD -
          3 * (PowerSeries.X ^ 3 * PowerSeries.expand 4 (by decide : (4 : ℕ) ≠ 0) genD2) +
          3 * (PowerSeries.X ^ 7 * PowerSeries.expand 4 (by decide : (4 : ℕ) ≠ 0) genD2) +
          3 * (PowerSeries.X ^ 6 * PowerSeries.expand 4 (by decide : (4 : ℕ) ≠ 0) genB) -
          3 * (PowerSeries.X ^ 7 * PowerSeries.expand 4 (by decide : (4 : ℕ) ≠ 0) genB) -
          PowerSeries.X ^ 9 + 2 * PowerSeries.X ^ 10 - PowerSeries.X ^ 11 := by
    ring
  have hne9 : 4 * q + r.1 ≠ 9 := by omega
  have hne10 : 4 * q + r.1 ≠ 10 := by omega
  have hne11 : 4 * q + r.1 ≠ 11 := by omega
  rw [hrw, map_sub, map_add, map_sub, map_sub, map_add, map_add, map_sub,
    coeff_polyP_mul_expand4, PowerSeries.coeff_ofNat_mul,
    PowerSeries.coeff_ofNat_mul, PowerSeries.coeff_ofNat_mul, PowerSeries.coeff_ofNat_mul,
    PowerSeries.coeff_ofNat_mul,
    coeff_X_pow_mul_expand4 genD2 (k := 3) (by decide),
    coeff_X_pow_seven_mul_expand4 genD2 (by omega) r.isLt,
    coeff_X_pow_six_mul_expand4 genB (by omega) r.isLt,
    coeff_X_pow_seven_mul_expand4 genB (by omega) r.isLt,
    PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow]
  simp only [hne9, hne10, hne11, ↓reduceIte, mul_zero, sub_zero, add_zero,
    coeff_genDD, coeff_genD2, coeff_genB]
  fin_cases r <;> dsimp only
  · rw [show (4 * q + 0) / 4 = q by omega, show (4 * q + 0) % 4 = 0 by omega]
    simp
  · rw [show (4 * q + 1) / 4 = q by omega, show (4 * q + 1) % 4 = 1 by omega]
    simp
  · rw [show (4 * q + 2) / 4 = q by omega, show (4 * q + 2) % 4 = 2 by omega]
    simp
  · rw [show (4 * q + 3) / 4 = q by omega, show (4 * q + 3) % 4 = 3 by omega,
      ite_eq_right (by decide : ¬ (3 = 2))]
    simp only [↓reduceIte]
    ring

end GeneratingSeries

/-! ### 3. Base values `0 ≤ n < 12`, 5-tuple recurrence, and 27-state invariant -/

section BaseAndInvariant

/-- Five-component recurrence state `(dd(q), d₂(q), d₂(q - 1), b(q), b(q - 1))` over `ℤ`. -/
abbrev Tuple5 : Type :=
  ℤ × ℤ × ℤ × ℤ × ℤ

/-- The 5-tuple state `tupleT q = (shallitDD q, shallitDiff2 q, shallitDiff2 (q - 1),
shallitB q, shallitB (q - 1))`. -/
noncomputable def tupleT (q : ℕ) : Tuple5 :=
  (shallitDD q, shallitDiff2 q, shallitDiff2 (q - 1), shallitB q, shallitB (q - 1))

/-- Definitional unfolding of `tupleT`. -/
theorem tupleT_def (q : ℕ) :
    tupleT q =
      (shallitDD q, shallitDiff2 q, shallitDiff2 (q - 1), shallitB q, shallitB (q - 1)) := by
  rfl

/-- Transition function updating `tupleT q` to `tupleT (4 * q + r)` for `q ≥ 3` and `r : Fin 4`. -/
@[expose] def stepT (t : Tuple5) (r : Fin 4) : Tuple5 :=
  let (ddq, d2q, d2qm, bq, bqm) := t
  match r.1 with
  | 0 => (ddq, d2q, d2qm - 2 * bqm, bq, 0)
  | 1 => (ddq, d2q, d2q, 0, bq)
  | 2 => (ddq + 3 * bqm, d2q, d2q, 0, 0)
  | _ => (ddq - 3 * d2q + 3 * d2qm - 3 * bqm, d2q - 2 * bq, d2q, 0, 0)

/-- Definitional unfolding of `stepT`. -/
theorem stepT_def (t : Tuple5) (r : Fin 4) :
    stepT t r =
      let (ddq, d2q, d2qm, bq, bqm) := t
      match r.1 with
      | 0 => (ddq, d2q, d2qm - 2 * bqm, bq, 0)
      | 1 => (ddq, d2q, d2q, 0, bq)
      | 2 => (ddq + 3 * bqm, d2q, d2q, 0, 0)
      | _ => (ddq - 3 * d2q + 3 * d2qm - 3 * bqm, d2q - 2 * bq, d2q, 0, 0) :=
  rfl

/-- Output function computing `shallitF (4 * q + r)` from `tupleT q` for `q ≥ 3` and
`r : Fin 4`. -/
@[expose] def fT (t : Tuple5) (r : Fin 4) : ℤ :=
  let (ddq, d2q, d2qm, _, bqm) := t
  match r.1 with
  | 0 => -3 * ddq - 3 * d2qm
  | 1 => -2 * ddq - 3 * d2qm
  | 2 => -ddq - 3 * d2qm + 3 * bqm
  | _ => -3 * d2q

/-- Definitional unfolding of `fT`. -/
theorem fT_def (t : Tuple5) (r : Fin 4) :
    fT t r =
      let (ddq, d2q, d2qm, _, bqm) := t
      match r.1 with
      | 0 => -3 * ddq - 3 * d2qm
      | 1 => -2 * ddq - 3 * d2qm
      | 2 => -ddq - 3 * d2qm + 3 * bqm
      | _ => -3 * d2q :=
  rfl

/-- Base-4 transition theorem for `tupleT` when `q ≥ 3`. -/
theorem tupleT_four_mul_add {q : ℕ} (hq : 3 ≤ q) (r : Fin 4) :
    tupleT (4 * q + r.1) = stepT (tupleT q) r := by
  have hq2 : 2 ≤ q := by omega
  have hqm2 : 2 ≤ q - 1 := by omega
  rw [tupleT_def, tupleT_def, stepT_def]
  fin_cases r <;> dsimp only
  · have hpred : 4 * q + 0 - 1 = 4 * (q - 1) + 3 := by omega
    rw [shallitDD_four_mul_add hq ⟨0, by decide⟩,
      shallitDiff2_four_mul_add hq2 (by decide : 0 < 4),
      shallitB_four_mul_add hq2 (by decide : 0 < 4), hpred,
      shallitDiff2_four_mul_add hqm2 (by decide : 3 < 4),
      shallitB_four_mul_add hqm2 (by decide : 3 < 4)]
    simp
  · have hpred : 4 * q + 1 - 1 = 4 * q + 0 := by omega
    rw [shallitDD_four_mul_add hq ⟨1, by decide⟩,
      shallitDiff2_four_mul_add hq2 (by decide : 1 < 4),
      shallitB_four_mul_add hq2 (by decide : 1 < 4), hpred,
      shallitDiff2_four_mul_add hq2 (by decide : 0 < 4),
      shallitB_four_mul_add hq2 (by decide : 0 < 4)]
    simp
  · have hpred : 4 * q + 2 - 1 = 4 * q + 1 := by omega
    rw [shallitDD_four_mul_add hq ⟨2, by decide⟩,
      shallitDiff2_four_mul_add hq2 (by decide : 2 < 4),
      shallitB_four_mul_add hq2 (by decide : 2 < 4), hpred,
      shallitDiff2_four_mul_add hq2 (by decide : 1 < 4),
      shallitB_four_mul_add hq2 (by decide : 1 < 4)]
    simp
  · have hpred : 4 * q + 3 - 1 = 4 * q + 2 := by omega
    rw [shallitDD_four_mul_add hq ⟨3, by decide⟩,
      shallitDiff2_four_mul_add hq2 (by decide : 3 < 4),
      shallitB_four_mul_add hq2 (by decide : 3 < 4), hpred,
      shallitDiff2_four_mul_add hq2 (by decide : 2 < 4),
      shallitB_four_mul_add hq2 (by decide : 2 < 4)]
    simp

/-- Base-4 readout theorem for `shallitF` in terms of `fT` and `tupleT` when `q ≥ 3`. -/
theorem shallitF_four_mul_add' {q : ℕ} (hq : 3 ≤ q) (r : Fin 4) :
    shallitF (4 * q + r.1) = fT (tupleT q) r := by
  rw [shallitF_four_mul_add hq r, tupleT_def, fT_def]

private lemma mem_shallitCompl_iff_ne_three {n : ℕ} (hn : n ≤ 11) :
    n ∈ shallitCompl ↔ n ≠ 3 := by
  interval_cases n <;> decide

private def shallitRep2Small (n : ℕ) : ℕ :=
  ∑ j ∈ (Finset.range (n + 1)).filter (· ≠ 3), if n - j ≠ 3 then 1 else 0

private def shallitRep3Small (n : ℕ) : ℕ :=
  ∑ j ∈ (Finset.range (n + 1)).filter (· ≠ 3), shallitRep2Small (n - j)

private def shallitIndSmall (n : ℕ) : ℤ :=
  if n ≠ 3 then 1 else 0

private def shallitBSmall (n : ℕ) : ℤ :=
  shallitIndSmall n - if n = 0 then 0 else shallitIndSmall (n - 1)

private def shallitDiff2Small (n : ℕ) : ℤ :=
  (shallitRep2Small n : ℤ) - if n = 0 then 0 else (shallitRep2Small (n - 1) : ℤ)

private def shallitDiffSmall (n : ℕ) : ℤ :=
  (shallitRep3Small n : ℤ) - if n = 0 then 0 else (shallitRep3Small (n - 1) : ℤ)

private def shallitDDSmall (n : ℕ) : ℤ :=
  shallitDiffSmall n - if n = 0 then 0 else shallitDiffSmall (n - 1)

private def shallitFSmall (n : ℕ) : ℤ :=
  shallitDiffSmall n - 4 * shallitDiffSmall (n / 4)

private def tupleTSmall (n : ℕ) : Tuple5 :=
  (shallitDDSmall n, shallitDiff2Small n, shallitDiff2Small (n - 1),
    shallitBSmall n, shallitBSmall (n - 1))

private lemma shallitRep2_eq_small {n : ℕ} (hn : n ≤ 11) :
    shallitRep2 n = shallitRep2Small n := by
  have hcongr :
      shallitCompl.tupleRepCount 2 n = ({m : ℕ | m ≠ 3} : Set ℕ).tupleRepCount 2 n :=
    Set.tupleRepCount_prefix_congr (fun m hm ↦ mem_shallitCompl_iff_ne_three (hm.trans hn)) 2 le_rfl
  rw [shallitRep2_def, hcongr, Set.tupleRepCount_succ_eq_sum_filter]
  simp only [Set.mem_ofPred_eq, Set.tupleRepCount_one, shallitRep2Small]

private lemma shallitRep3_eq_small {n : ℕ} (hn : n ≤ 11) :
    shallitRep3 n = shallitRep3Small n := by
  have hcongr :
      shallitCompl.tupleRepCount 3 n = ({m : ℕ | m ≠ 3} : Set ℕ).tupleRepCount 3 n :=
    Set.tupleRepCount_prefix_congr (fun m hm ↦ mem_shallitCompl_iff_ne_three (hm.trans hn)) 3 le_rfl
  rw [shallitRep3_def, hcongr, Set.tupleRepCount_succ_eq_sum_filter]
  simp only [Set.mem_ofPred_eq, shallitRep3Small]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hnj : n - j ≤ 11 := by
    have := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    omega
  rw [← Set.tupleRepCount_prefix_congr
    (fun m hm ↦ mem_shallitCompl_iff_ne_three (hm.trans hnj)) 2 le_rfl,
    ← shallitRep2_def, shallitRep2_eq_small hnj]

private lemma shallitInd_eq_small {n : ℕ} (hn : n ≤ 11) :
    shallitInd n = shallitIndSmall n := by
  simp only [shallitInd_def, shallitIndSmall, mem_shallitCompl_iff_ne_three hn]

private lemma shallitB_eq_small {n : ℕ} (hn : n ≤ 11) :
    shallitB n = shallitBSmall n := by
  rw [shallitB_def, shallitBSmall, shallitInd_eq_small hn]
  split_ifs with h0
  · rfl
  · rw [shallitInd_eq_small (by omega)]

private lemma shallitDiff2_eq_small {n : ℕ} (hn : n ≤ 11) :
    shallitDiff2 n = shallitDiff2Small n := by
  rw [shallitDiff2_def, shallitDiff2Small, shallitRep2_eq_small hn]
  split_ifs with h0
  · rfl
  · rw [shallitRep2_eq_small (by omega)]

private lemma shallitDiff_eq_small {n : ℕ} (hn : n ≤ 11) :
    shallitDiff n = shallitDiffSmall n := by
  rw [shallitDiff_def, shallitDiffSmall, shallitRep3_eq_small hn]
  split_ifs with h0
  · rfl
  · rw [shallitRep3_eq_small (by omega)]

private lemma shallitDD_eq_small {n : ℕ} (hn : n ≤ 11) :
    shallitDD n = shallitDDSmall n := by
  rw [shallitDD_def, shallitDDSmall, shallitDiff_eq_small hn]
  split_ifs with h0
  · rfl
  · rw [shallitDiff_eq_small (by omega)]

private lemma shallitF_eq_small {n : ℕ} (hn : n ≤ 11) :
    shallitF n = shallitFSmall n := by
  rw [shallitF_def, shallitFSmall, shallitDiff_eq_small hn, shallitDiff_eq_small (by omega)]

private lemma tupleT_eq_small {n : ℕ} (hn : n ≤ 11) :
    tupleT n = tupleTSmall n := by
  rw [tupleT_def, tupleTSmall, shallitDD_eq_small hn, shallitDiff2_eq_small hn,
    shallitDiff2_eq_small (by omega), shallitB_eq_small hn, shallitB_eq_small (by omega)]

/-- Exact values of `shallitDiff` on `0 ≤ n < 12`. -/
theorem shallitDiff_range_12 :
    (List.range 12).map shallitDiff = [1, 2, 3, 1, 2, 3, 7, 5, 6, 6, 9, 9] := by
  have hcongr : (List.range 12).map shallitDiff = (List.range 12).map shallitDiffSmall :=
    List.map_congr_left fun n hn ↦ shallitDiff_eq_small (by simp only [List.mem_range] at hn; omega)
  have hcomp : (List.range 12).map shallitDiffSmall = [1, 2, 3, 1, 2, 3, 7, 5, 6, 6, 9, 9] := by
    decide
  exact hcongr.trans hcomp

/-- Exact values of `shallitDiff2` on `0 ≤ n < 12`. -/
theorem shallitDiff2_range_12 :
    (List.range 12).map shallitDiff2 = [1, 1, 1, -1, 1, 1, 2, 0, 1, 1, 1, 1] := by
  have hcongr : (List.range 12).map shallitDiff2 = (List.range 12).map shallitDiff2Small :=
    List.map_congr_left fun n hn ↦
      shallitDiff2_eq_small (by simp only [List.mem_range] at hn; omega)
  have hcomp : (List.range 12).map shallitDiff2Small = [1, 1, 1, -1, 1, 1, 2, 0, 1, 1, 1, 1] := by
    decide
  exact hcongr.trans hcomp

/-- Exact values of `shallitDD` on `0 ≤ n < 12`. -/
theorem shallitDD_range_12 :
    (List.range 12).map shallitDD = [1, 1, 1, -2, 1, 1, 4, -2, 1, 0, 3, 0] := by
  have hcongr : (List.range 12).map shallitDD = (List.range 12).map shallitDDSmall :=
    List.map_congr_left fun n hn ↦ shallitDD_eq_small (by simp only [List.mem_range] at hn; omega)
  have hcomp : (List.range 12).map shallitDDSmall = [1, 1, 1, -2, 1, 1, 4, -2, 1, 0, 3, 0] := by
    decide
  exact hcongr.trans hcomp

/-- Exact values of `shallitB` on `0 ≤ n < 12`. -/
theorem shallitB_range_12 :
    (List.range 12).map shallitB = [1, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0] := by
  have hcongr : (List.range 12).map shallitB = (List.range 12).map shallitBSmall :=
    List.map_congr_left fun n hn ↦ shallitB_eq_small (by simp only [List.mem_range] at hn; omega)
  have hcomp : (List.range 12).map shallitBSmall = [1, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0] := by
    decide
  exact hcongr.trans hcomp

/-- Exact values of `shallitF` on `0 ≤ n < 12`. -/
theorem shallitF_range_12 :
    (List.range 12).map shallitF = [-3, -2, -1, -3, -6, -5, -1, -3, -6, -6, -3, -3] := by
  have hcongr : (List.range 12).map shallitF = (List.range 12).map shallitFSmall :=
    List.map_congr_left fun n hn ↦ shallitF_eq_small (by simp only [List.mem_range] at hn; omega)
  have hcomp : (List.range 12).map shallitFSmall =
      [-3, -2, -1, -3, -6, -5, -1, -3, -6, -6, -3, -3] := by
    decide
  exact hcongr.trans hcomp

/-- The exact 27-element invariant finite set of 5-tuples reachable from `tupleT 3..11` under
`stepT`. -/
def invariant27Finset : Finset Tuple5 :=
  ([ (-5, -1, -1, 0, 0),
     (-5, 1, 1, 0, 0),
     (-2, -1, -1, 0, -1),
     (-2, -1, -1, 0, 0),
     (-2, -1, 1, -1, 0),
     (-2, -1, 1, 0, 0),
     (-2, 0, 0, 0, 0),
     (-2, 0, 2, 0, 0),
     (-2, 1, 1, 0, 0),
     (0, 1, 1, 0, 0),
     (1, -1, -1, 0, 0),
     (1, -1, 1, 0, 0),
     (1, 1, -1, 0, 0),
     (1, 1, -1, 1, -1),
     (1, 1, 0, 0, 0),
     (1, 1, 1, 0, 0),
     (1, 1, 1, 0, 1),
     (1, 1, 1, 1, 0),
     (1, 2, 2, 0, 0),
     (3, 1, 1, 0, 0),
     (4, -1, -1, 0, 0),
     (4, 0, 0, 0, 0),
     (4, 1, -1, 0, 0),
     (4, 1, 1, 0, 0),
     (4, 2, 1, 0, 0),
     (4, 2, 2, 0, 0),
     (7, -1, -1, 0, 0) ] : List Tuple5).toFinset

/-- Definitional unfolding of `invariant27Finset`. -/
theorem invariant27Finset_def :
    invariant27Finset =
      ([ (-5, -1, -1, 0, 0),
         (-5, 1, 1, 0, 0),
         (-2, -1, -1, 0, -1),
         (-2, -1, -1, 0, 0),
         (-2, -1, 1, -1, 0),
         (-2, -1, 1, 0, 0),
         (-2, 0, 0, 0, 0),
         (-2, 0, 2, 0, 0),
         (-2, 1, 1, 0, 0),
         (0, 1, 1, 0, 0),
         (1, -1, -1, 0, 0),
         (1, -1, 1, 0, 0),
         (1, 1, -1, 0, 0),
         (1, 1, -1, 1, -1),
         (1, 1, 0, 0, 0),
         (1, 1, 1, 0, 0),
         (1, 1, 1, 0, 1),
         (1, 1, 1, 1, 0),
         (1, 2, 2, 0, 0),
         (3, 1, 1, 0, 0),
         (4, -1, -1, 0, 0),
         (4, 0, 0, 0, 0),
         (4, 1, -1, 0, 0),
         (4, 1, 1, 0, 0),
         (4, 2, 1, 0, 0),
         (4, 2, 2, 0, 0),
         (7, -1, -1, 0, 0) ] : List Tuple5).toFinset := by
  rfl

/-- `invariant27Finset` has cardinality `27`. -/
theorem invariant27Finset_card : invariant27Finset.card = 27 := by
  decide

/-- `invariant27Finset` is closed under `stepT` for every digit `r : Fin 4`. -/
theorem stepT_mem_invariant27Finset {t : Tuple5} (ht : t ∈ invariant27Finset) (r : Fin 4) :
    stepT t r ∈ invariant27Finset := by
  have h : ∀ u ∈ invariant27Finset, ∀ d : Fin 4, stepT u d ∈ invariant27Finset := by decide
  exact h t ht r

private lemma tupleTSmall_mem_invariant27Finset {n : ℕ} (hn3 : 3 ≤ n) (hn12 : n < 12) :
    tupleTSmall n ∈ invariant27Finset := by
  have h : ∀ k ∈ Finset.Ico 3 12, tupleTSmall k ∈ invariant27Finset := by decide
  exact h n (Finset.mem_Ico.mpr ⟨hn3, hn12⟩)

/-- Every 5-tuple `tupleT n` for `3 ≤ n` belongs to `invariant27Finset`. -/
theorem tupleT_mem_invariant27Finset {n : ℕ} (hn : 3 ≤ n) :
    tupleT n ∈ invariant27Finset := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases lt_or_ge n 12 with hn12 | hn12
    · rw [tupleT_eq_small (by omega)]
      exact tupleTSmall_mem_invariant27Finset hn hn12
    · have hq3 : 3 ≤ n / 4 := by omega
      have hq_lt : n / 4 < n := Nat.div_lt_self (by omega) (by decide)
      have hdecomp : 4 * (n / 4) + n % 4 = n := Nat.div_add_mod n 4
      have hr : n % 4 < 4 := Nat.mod_lt n (by decide)
      rw [← hdecomp, tupleT_four_mul_add hq3 ⟨n % 4, hr⟩]
      exact stepT_mem_invariant27Finset (ih (n / 4) hq_lt hq3) ⟨n % 4, hr⟩

/-- The exact sorted 28-element list of values attained by `shallitF`. -/
def shallitFRangeList : List ℤ :=
  [-18, -15, -14, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0,
    1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 18]

/-- Definitional unfolding of `shallitFRangeList`. -/
theorem shallitFRangeList_def :
    shallitFRangeList =
      [-18, -15, -14, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0,
        1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 18] := by
  rfl

private lemma fT_mem_shallitFRangeList {t : Tuple5} (ht : t ∈ invariant27Finset) (r : Fin 4) :
    fT t r ∈ shallitFRangeList := by
  have h : ∀ u ∈ invariant27Finset, ∀ d : Fin 4, fT u d ∈ shallitFRangeList := by decide
  exact h t ht r

private lemma shallitFSmall_mem_rangeList {n : ℕ} (hn : n < 12) :
    shallitFSmall n ∈ shallitFRangeList := by
  have h : ∀ k ∈ Finset.range 12, shallitFSmall k ∈ shallitFRangeList := by decide
  exact h n (Finset.mem_range.mpr hn)

/-- Every value `shallitF n` belongs to the 28-element list `shallitFRangeList`. -/
theorem shallitF_mem_rangeList (n : ℕ) : shallitF n ∈ shallitFRangeList := by
  rcases lt_or_ge n 12 with hn12 | hn12
  · rw [shallitF_eq_small (by omega)]
    exact shallitFSmall_mem_rangeList hn12
  · have hq3 : 3 ≤ n / 4 := by omega
    have hdecomp : 4 * (n / 4) + n % 4 = n := Nat.div_add_mod n 4
    have hr : n % 4 < 4 := Nat.mod_lt n (by decide)
    rw [← hdecomp, shallitF_four_mul_add' hq3 ⟨n % 4, hr⟩]
    exact fT_mem_shallitFRangeList (tupleT_mem_invariant27Finset hq3) ⟨n % 4, hr⟩

/-- Uniform lower bound `-18 ≤ shallitF n` for all `n : ℕ`. -/
theorem shallitF_ge_neg_18 (n : ℕ) : -18 ≤ shallitF n := by
  have hmin : ∀ x ∈ shallitFRangeList, -18 ≤ x := by decide
  exact hmin (shallitF n) (shallitF_mem_rangeList n)

/-- Inequality `\eqref{ineq}`: `shallitDiff n ≥ 4 * shallitDiff (n / 4) - 18` for all `n : ℕ`. -/
theorem shallitDiff_ge_four_mul_sub_18 (n : ℕ) :
    4 * shallitDiff (n / 4) - 18 ≤ shallitDiff n := by
  have h := shallitF_ge_neg_18 n
  rw [shallitF_def] at h
  omega

end BaseAndInvariant

/-! ### 4. Computable evaluators, exact 28-element range, and binary MSB DFAO -/

section FastEvaluatorsAndAutomaton

/-- Base lookup table of `tupleT n` on `0 ≤ n < 12`. -/
@[expose] def tupleTBase : ℕ → Tuple5
  | 0 => (1, 1, 1, 1, 1)
  | 1 => (1, 1, 1, 0, 1)
  | 2 => (1, 1, 1, 0, 0)
  | 3 => (-2, -1, 1, -1, 0)
  | 4 => (1, 1, -1, 1, -1)
  | 5 => (1, 1, 1, 0, 1)
  | 6 => (4, 2, 1, 0, 0)
  | 7 => (-2, 0, 2, 0, 0)
  | 8 => (1, 1, 0, 0, 0)
  | 9 => (0, 1, 1, 0, 0)
  | 10 => (3, 1, 1, 0, 0)
  | _ => (0, 1, 1, 0, 0)

/-- Fuel-bounded structural-recursion evaluator for `tupleT`. -/
@[expose] def tupleTNatAux : ℕ → ℕ → Tuple5
  | 0, n => tupleTBase n
  | fuel + 1, n =>
    if n < 12 then tupleTBase n
    else stepT (tupleTNatAux fuel (n / 4)) ⟨n % 4, Nat.mod_lt n (by decide)⟩

/-- Computable evaluator for `tupleT n` using base values for `n < 12` and `stepT` for
`n ≥ 12`. -/
@[expose] def tupleTNat (n : ℕ) : Tuple5 :=
  tupleTNatAux n n

/-- Definitional unfolding of `tupleTNat`. -/
theorem tupleTNat_def (n : ℕ) : tupleTNat n = tupleTNatAux n n :=
  rfl

private lemma tupleTNatAux_eq_tupleT (fuel n : ℕ) (hnf : n ≤ fuel) :
    tupleTNatAux fuel n = tupleT n := by
  induction fuel generalizing n with
  | zero =>
    obtain rfl : n = 0 := by omega
    have hbase : tupleTBase 0 = tupleTSmall 0 := by decide
    rw [tupleTNatAux, hbase, ← tupleT_eq_small (by omega)]
  | succ fuel ih =>
    rw [tupleTNatAux]
    split_ifs with hn12
    · have hbase : ∀ k ∈ Finset.range 12, tupleTBase k = tupleTSmall k := by decide
      rw [hbase n (Finset.mem_range.mpr hn12), tupleT_eq_small (by omega)]
    · have hq3 : 3 ≤ n / 4 := by omega
      have hqf : n / 4 ≤ fuel := by omega
      have hdecomp : 4 * (n / 4) + n % 4 = n := Nat.div_add_mod n 4
      have hr : n % 4 < 4 := Nat.mod_lt n (by decide)
      rw [ih (n / 4) hqf]
      conv_rhs => rw [← hdecomp, tupleT_four_mul_add hq3 ⟨n % 4, hr⟩]

/-- Agreement of the computable evaluator `tupleTNat` with `tupleT` for all `n : ℕ`. -/
theorem tupleTNat_eq_tupleT (n : ℕ) : tupleTNat n = tupleT n :=
  tupleTNatAux_eq_tupleT n n le_rfl

private lemma tupleTNat_of_ge_12 {n : ℕ} (hn : 12 ≤ n) :
    tupleTNat n = stepT (tupleTNat (n / 4)) ⟨n % 4, Nat.mod_lt n (by decide)⟩ := by
  have hq3 : 3 ≤ n / 4 := by omega
  have hdecomp : 4 * (n / 4) + n % 4 = n := Nat.div_add_mod n 4
  have hr : n % 4 < 4 := Nat.mod_lt n (by decide)
  rw [tupleTNat_eq_tupleT, tupleTNat_eq_tupleT]
  conv_lhs => rw [← hdecomp, tupleT_four_mul_add hq3 ⟨n % 4, hr⟩]

/-- Computable evaluator for `shallitF n` using base values for `n < 12` and `fT` for
`n ≥ 12`. -/
@[expose] def shallitFNat (n : ℕ) : ℤ :=
  if n < 12 then
    match n with
    | 0 => -3
    | 1 => -2
    | 2 => -1
    | 3 => -3
    | 4 => -6
    | 5 => -5
    | 6 => -1
    | 7 => -3
    | 8 => -6
    | 9 => -6
    | 10 => -3
    | _ => -3
  else
    fT (tupleTNat (n / 4)) ⟨n % 4, Nat.mod_lt n (by decide)⟩

/-- Definitional unfolding of `shallitFNat`. -/
theorem shallitFNat_def (n : ℕ) :
    shallitFNat n =
      if n < 12 then
        match n with
        | 0 => -3
        | 1 => -2
        | 2 => -1
        | 3 => -3
        | 4 => -6
        | 5 => -5
        | 6 => -1
        | 7 => -3
        | 8 => -6
        | 9 => -6
        | 10 => -3
        | _ => -3
      else
        fT (tupleTNat (n / 4)) ⟨n % 4, Nat.mod_lt n (by decide)⟩ :=
  rfl

/-- Agreement of the computable evaluator `shallitFNat` with `shallitF` for all `n : ℕ`. -/
theorem shallitFNat_eq_shallitF (n : ℕ) : shallitFNat n = shallitF n := by
  rcases lt_or_ge n 12 with hn12 | hn12
  · have hbase : ∀ k ∈ Finset.range 12, shallitFNat k = shallitFSmall k := by decide
    rw [hbase n (Finset.mem_range.mpr hn12), shallitF_eq_small (by omega)]
  · have hq3 : 3 ≤ n / 4 := by omega
    have hdecomp : 4 * (n / 4) + n % 4 = n := Nat.div_add_mod n 4
    have hr : n % 4 < 4 := Nat.mod_lt n (by decide)
    rw [shallitFNat_def, ite_eq_right (by omega : ¬ (n < 12)), tupleTNat_eq_tupleT]
    conv_rhs => rw [← hdecomp, shallitF_four_mul_add' hq3 ⟨n % 4, hr⟩]

/-- Fuel-bounded structural-recursion evaluator for `shallitDiff`. -/
@[expose] def shallitDiffNatAux : ℕ → ℕ → ℤ
  | 0, _ => 1
  | _ + 1, 0 => 1
  | fuel + 1, n + 1 => 4 * shallitDiffNatAux fuel ((n + 1) / 4) + shallitFNat (n + 1)

/-- Computable evaluator for `shallitDiff n` via the recurrence
`d(n) = 4 * d(⌊n / 4⌋) + f(n)` with base value `d(0) = 1`. -/
@[expose] def shallitDiffNat (n : ℕ) : ℤ :=
  shallitDiffNatAux n n

/-- Definitional unfolding of `shallitDiffNat`. -/
theorem shallitDiffNat_def (n : ℕ) : shallitDiffNat n = shallitDiffNatAux n n :=
  rfl

private lemma shallitDiffNatAux_eq_shallitDiff (fuel n : ℕ) (hnf : n ≤ fuel) :
    shallitDiffNatAux fuel n = shallitDiff n := by
  induction fuel generalizing n with
  | zero =>
    obtain rfl : n = 0 := by omega
    simp [shallitDiffNatAux]
  | succ fuel ih =>
    cases n with
    | zero => simp [shallitDiffNatAux]
    | succ n =>
      rw [shallitDiffNatAux, ih ((n + 1) / 4) (by omega), shallitFNat_eq_shallitF, shallitF_def]
      ring

/-- Agreement of the computable evaluator `shallitDiffNat` with `shallitDiff` for all `n : ℕ`. -/
theorem shallitDiffNat_eq_shallitDiff (n : ℕ) : shallitDiffNat n = shallitDiff n :=
  shallitDiffNatAux_eq_shallitDiff n n le_rfl

/-- Recurrence equation `shallitDiffNat n = 4 * shallitDiffNat (n / 4) + shallitFNat n` for all
`n : ℕ`. -/
theorem shallitDiffNat_eq_four_mul_add_shallitFNat (n : ℕ) :
    shallitDiffNat n = 4 * shallitDiffNat (n / 4) + shallitFNat n := by
  rw [shallitDiffNat_eq_shallitDiff, shallitDiffNat_eq_shallitDiff, shallitFNat_eq_shallitF,
    shallitF_def]
  ring

private def shallitFRangeWitnesses : List (ℤ × ℕ) :=
  [ (-18, 100), (-15, 24), (-14, 101), (-12, 40), (-11, 25), (-10, 102), (-9, 41),
    (-8, 109), (-7, 26), (-6, 4), (-5, 5), (-4, 30), (-3, 0), (-2, 1),
    (-1, 2), (0, 16), (1, 13), (2, 54), (3, 12), (4, 117), (5, 58),
    (6, 116), (7, 53), (8, 218), (9, 52), (12, 332), (13, 217), (18, 216) ]

/-- Exact 28-element range characterization of `shallitF`. -/
theorem range_shallitF_eq :
    Set.range shallitF = {x : ℤ | x ∈ shallitFRangeList} := by
  ext x
  simp only [Set.mem_range, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨n, rfl⟩
    exact shallitF_mem_rangeList n
  · intro hx
    have hmap : shallitFRangeWitnesses.map Prod.fst = shallitFRangeList := by decide
    have hval : ∀ p ∈ shallitFRangeWitnesses, shallitFNat p.2 = p.1 := by decide
    rw [← hmap, List.mem_map] at hx
    obtain ⟨p, hp, rfl⟩ := hx
    exact ⟨p.2, by rw [← shallitFNat_eq_shallitF, hval p hp]⟩

/-- State space for the binary MSB-first DFAO computing `shallitF`: exact small indices `n < 12`
plus large-index states carrying `(tupleT (n / 2), tupleT n, n % 2, shallitF n)`. -/
inductive GFBinState : Type
  | small (n : Fin 12) : GFBinState
  | large (tPrev tCur : Tuple5) (bit : Fin 2) (out : ℤ) : GFBinState
  deriving DecidableEq

/-- Transition function of the binary MSB-first DFAO `gfBinDFAO`. -/
@[expose] def gfBinStep : GFBinState → Fin 2 → GFBinState
  | .small n, bit =>
    let m := 2 * n.1 + bit.1
    if hm : m < 12 then .small ⟨m, hm⟩
    else .large (tupleTNat (m / 2)) (tupleTNat m) bit (shallitFNat m)
  | .large tPrev tCur c _, bit =>
    .large tCur (stepT tPrev ⟨2 * c.1 + bit.1, by omega⟩) bit
      (fT tPrev ⟨2 * c.1 + bit.1, by omega⟩)

/-- Output map of the binary MSB-first DFAO `gfBinDFAO`. -/
@[expose] def gfBinOut : GFBinState → ℤ
  | .small n => shallitFNat n.1
  | .large _ _ _ out => out

/-- Explicit binary MSB-first DFAO computing `shallitF` on every binary word (including empty
words and leading zeros). -/
def gfBinDFAO : TauCeti.DFAO (Fin 2) GFBinState ℤ where
  step := gfBinStep
  start := .small 0
  output := gfBinOut

/-- Definitional unfolding of `gfBinDFAO`. -/
theorem gfBinDFAO_def :
    gfBinDFAO = { step := gfBinStep, start := .small 0, output := gfBinOut } := by
  rfl

/-- Transition function of `gfBinDFAO`. -/
@[simp]
theorem gfBinDFAO_step (s : GFBinState) (a : Fin 2) :
    gfBinDFAO.step s a = gfBinStep s a := by
  rfl

/-- Initial state of `gfBinDFAO`. -/
@[simp]
theorem gfBinDFAO_start : gfBinDFAO.start = .small 0 := by
  rfl

/-- Output function of `gfBinDFAO`. -/
@[simp]
theorem gfBinDFAO_output (s : GFBinState) : gfBinDFAO.output s = gfBinOut s := by
  rfl

/-- Canonical state of `gfBinDFAO` associated with natural number `n`. -/
def gfBinStateOfNat (n : ℕ) : GFBinState :=
  if h : n < 12 then .small ⟨n, h⟩
  else .large (tupleTNat (n / 2)) (tupleTNat n) ⟨n % 2, Nat.mod_lt n (by decide)⟩ (shallitFNat n)

/-- Definitional unfolding of `gfBinStateOfNat`. -/
theorem gfBinStateOfNat_def (n : ℕ) :
    gfBinStateOfNat n =
      if h : n < 12 then .small ⟨n, h⟩
      else
        .large (tupleTNat (n / 2)) (tupleTNat n) ⟨n % 2, Nat.mod_lt n (by decide)⟩
          (shallitFNat n) := by
  rfl

/-- Compatibility of `gfBinStep` with binary MSB appending `n ↦ 2 * n + bit`. -/
theorem gfBinStep_gfBinStateOfNat (n : ℕ) (bit : Fin 2) :
    gfBinStep (gfBinStateOfNat n) bit = gfBinStateOfNat (2 * n + bit.1) := by
  have hbit : bit.1 < 2 := bit.isLt
  rw [gfBinStateOfNat_def n]
  split_ifs with hn
  · rw [gfBinStep, gfBinStateOfNat_def]
    split_ifs with hm
    · rfl
    · have hdiv2 : (2 * n + bit.1) / 2 = n := by omega
      have hbit_eq : bit = ⟨(2 * n + bit.1) % 2, Nat.mod_lt _ (by decide)⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hdiv2, ← hbit_eq]
  · have hm : ¬ (2 * n + bit.1 < 12) := by omega
    rw [gfBinStep, gfBinStateOfNat_def, dite_eq_right hm]
    have hdiv2 : (2 * n + bit.1) / 2 = n := by omega
    have hdiv4 : (2 * n + bit.1) / 4 = n / 2 := by omega
    have hfin4 :
        (⟨2 * (n % 2) + bit.1, by omega⟩ : Fin 4) =
          ⟨(2 * n + bit.1) % 4, Nat.mod_lt _ (by decide)⟩ :=
      Fin.ext (by dsimp; omega)
    have hbit_eq : bit = ⟨(2 * n + bit.1) % 2, Nat.mod_lt _ (by decide)⟩ :=
      Fin.ext (by dsimp; omega)
    have hT :
        tupleTNat (2 * n + bit.1) =
          stepT (tupleTNat (n / 2)) ⟨2 * (n % 2) + bit.1, by omega⟩ := by
      rw [tupleTNat_of_ge_12 (by omega), hdiv4, hfin4]
    have hF :
        shallitFNat (2 * n + bit.1) =
          fT (tupleTNat (n / 2)) ⟨2 * (n % 2) + bit.1, by omega⟩ := by
      rw [shallitFNat_def, ite_eq_right hm, hdiv4, hfin4]
    rw [hdiv2, hT, hF, ← hbit_eq]

/-- All-word MSB state invariant for `gfBinDFAO`: evaluating `gfBinDFAO` on any binary word `w`
reaches `gfBinStateOfNat (Nat.ofDigits 2 (w.map Fin.val).reverse)`. -/
theorem eval_gfBinDFAO (w : List (Fin 2)) :
    gfBinDFAO.eval w = gfBinStateOfNat (Nat.ofDigits 2 (w.map Fin.val).reverse) := by
  induction w using List.reverseRecOn with
  | nil => simp [gfBinStateOfNat_def]
  | append_singleton w a ih =>
    rw [TauCeti.DFAO.eval_append_singleton, ih, gfBinDFAO_step, gfBinStep_gfBinStateOfNat]
    simp only [List.map_append, List.map_cons, List.map_nil, List.reverse_append,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append,
      Nat.ofDigits_cons]
    ring_nf

/-- All-word MSB output specification for `gfBinDFAO`: on every binary word `w` (including empty
words and leading zeros), `gfBinDFAO` outputs `shallitF` at the MSB value of `w`. -/
theorem output_eval_gfBinDFAO (w : List (Fin 2)) :
    gfBinDFAO.output (gfBinDFAO.eval w) =
      shallitF (Nat.ofDigits 2 (w.map Fin.val).reverse) := by
  rw [eval_gfBinDFAO]
  generalize Nat.ofDigits 2 (w.map Fin.val).reverse = n
  rw [gfBinDFAO_output, gfBinStateOfNat_def]
  split_ifs with hn
  · simp [gfBinOut, shallitFNat_eq_shallitF]
  · simp [gfBinOut, shallitFNat_eq_shallitF]

private def gfBinReachableBound : Finset GFBinState :=
  (Finset.univ.image GFBinState.small) ∪
    (invariant27Finset ×ˢ invariant27Finset ×ˢ (Finset.univ : Finset (Fin 2)) ×ˢ
      shallitFRangeList.toFinset).image
      fun x ↦ GFBinState.large x.1 x.2.1 x.2.2.1 x.2.2.2

private lemma gfBinStateOfNat_mem_bound (n : ℕ) :
    gfBinStateOfNat n ∈ gfBinReachableBound := by
  rw [gfBinStateOfNat_def]
  split_ifs with hn
  · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  · refine Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨(tupleTNat (n / 2), tupleTNat n, ⟨n % 2, Nat.mod_lt n (by decide)⟩, shallitFNat n),
        ?_, rfl⟩)
    simp only [Finset.mem_product, Finset.mem_univ, List.mem_toFinset, true_and]
    refine ⟨?_, ?_, ?_⟩
    · rw [tupleTNat_eq_tupleT]
      exact tupleT_mem_invariant27Finset (by omega)
    · rw [tupleTNat_eq_tupleT]
      exact tupleT_mem_invariant27Finset (by omega)
    · rw [shallitFNat_eq_shallitF]
      exact shallitF_mem_rangeList n

/-- The reachable state set of `gfBinDFAO` inside `GFBinState` is finite. -/
theorem gfBinDFAO_reachable_finite : gfBinDFAO.reachable.Finite := by
  refine (gfBinReachableBound.finite_toSet).subset ?_
  intro q hq
  obtain ⟨w, rfl⟩ := gfBinDFAO.mem_reachable_iff.mp hq
  rw [eval_gfBinDFAO]
  exact gfBinStateOfNat_mem_bound _

/-- The 4-adic difference sequence `shallitF` is `2`-automatic. -/
theorem isAutomatic_two_shallitF : TauCeti.IsAutomatic 2 shallitF := by
  have hfin : gfBinDFAO.reachable.Finite := gfBinDFAO_reachable_finite
  have := hfin.to_subtype
  have := Fintype.ofFinite gfBinDFAO.reachable
  have hauto :=
    gfBinDFAO.restrictReachable.reverse.isAutomatic_of_finite_reachable (Set.toFinite _)
  have heq :
      (fun n ↦ gfBinDFAO.restrictReachable.reverse.output
        (gfBinDFAO.restrictReachable.reverse.eval ((Nat.digits 2 n).map (Fin.ofNat 2)))) =
        shallitF := by
    funext n
    rw [TauCeti.DFAO.output_eval_reverse, TauCeti.DFAO.output_eval_restrictReachable,
      output_eval_gfBinDFAO, List.map_reverse, List.reverse_reverse,
      Nat.map_val_map_ofNat_digits (b := 2) (by decide), Nat.ofDigits_digits]
  rwa [heq] at hauto

end FastEvaluatorsAndAutomaton

end Papers.arxiv_2302_02138
