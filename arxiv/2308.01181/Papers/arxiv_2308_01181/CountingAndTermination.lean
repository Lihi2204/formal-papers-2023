module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis H. Gallardo, Olivier Rahavandrainy,
   "On Collatz Conjecture for binary polynomials", arXiv:2308.01181,
   https://arxiv.org/abs/2308.01181. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Data.Fintype.Pi
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Topology.Order
public import Papers.arxiv_2308_01181.Basic

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Topology.Neighborhoods
import Mathlib.Tactic.Ring

/-!
# Counting Odd Binary Polynomials and Termination of the Collatz Process

This module formalizes Section 1 (the conjecture and main termination theorem) and all of
Section 2 of Gallardo and Rahavandrainy's paper *On Collatz Conjecture for binary polynomials*
(`arXiv:2308.01181`), under standard Lean axioms.

## Main declarations

* `polyDegSet`, `polyDeg00`, `polyDeg01`, `polyDeg10`, `polyDeg11`, `oddPolyDegSet`:
  finite sets of nonzero binary polynomials of degree `d` partitioned by values at `0` and `1`,
  together with cardinality formulas (`card_polyDegSet`, `card_polyDeg00`, `card_polyDeg01`,
  `card_polyDeg10`, `card_polyDeg11`, `card_oddPolyDegSet`, `sum_card_oddPolyDegSet`) and exact
  low-degree cases (`polyDegSet_zero`, `oddPolyDegSet_zero`, `oddPolyDegSet_one`,
  `oddPolyDegSet_two`).
* `exists_oddDeg_limit`, `exists_evenDeg_limit`, `exists_collatzDeg_limits`,
  `exists_stationary_collatzDeg`, `collatzEvenSeq_natDegree_eq_of_ge`,
  `collatzOddSeq_natDegree_eq_of_ge`, `exists_collatzSeq_periodic`: convergence, eventual
  constancy of degrees and valuations, and pigeonhole periodicity of the Collatz sequence.
* `collatzCirculantMatrix`, `det_collatzCirculantMatrix`, `det_collatzCirculantMatrix_ne_zero`,
  `collatzOddSeq_eq_one_of_stationary`, `exists_collatzOddSeq_eq_one_stationary`: the `t × t`
  circulant linear system over `(ZMod 2)[X]`, its determinant `M ^ t + (1 + M) ^ t`,
  non-vanishing, and eventual stabilization at `1`.
* `collatzStopIdx`, `collatzLength`, `collatzOddPrefix`, `collatzEvenPrefix`,
  `collatzLength_le_two_pow_pred`, `BinaryPolyCollatzConjecture`,
  `binaryPolyCollatzConjecture_holds`: stopping index and length API, finite distinct odd
  sequences bounded by `2 ^ (A.natDegree - 1)`, and proof of the binary polynomial Collatz
  conjecture.

## Source correspondence

* Section 1, Conjecture `collatzconject` (`main.tex`, lines
  80--82): `BinaryPolyCollatzConjecture` and `binaryPolyCollatzConjecture_holds`.
* Section 1, Theorem `collatz0` (`main.tex`, lines 85--90) and Section 2, Corollary `casell=0`
  (`main.tex`, lines 166--181): `collatzLength`, `collatzLength_le_two_pow_pred`,
  `collatzOddPrefix`, `collatzEvenPrefix`.
* Section 2, Lemma `oddpolyn` (`main.tex`, lines 94--116): `polyDegSet` through
  `sum_card_oddPolyDegSet`.
* Section 2, Corollaries `ellCV`, `stationnaire`, `samedegrees`, `cyclic` (`main.tex`, lines
  127--146): `exists_collatzDeg_limits` through `exists_collatzSeq_periodic` and
  `exists_collatzSeq_periodic_le_natDegree`.
* Section 2, Proposition `lesAjodd=1` (`main.tex`, lines 147--165): `collatzCirculantMatrix`
  through `exists_collatzOddSeq_eq_one_stationary`.

## Formalization notes

* In Corollary `cyclic` (`main.tex`, lines 142--143), the bound `1 ≤ t ≤ deg(A)` fails when
  `A = 1` (`deg(1) = 0`); we prove `1 ≤ t` in general and `1 ≤ t ≤ A.natDegree` under
  `1 ≤ A.natDegree`.
* In Theorem `collatz0` and Corollary `casell=0` (`main.tex`, lines 85--90, 166--170), the
  conclusions `m ∈ ℕ*`, `A_{2m} = x^2 + x`, and `m + 1 ≤ 2 ^ (deg(A) - 1)` fail at boundary and
  low-degree cases (`A = 1`, `A = X`, `A = M`); we formalize the minimal stopping index
  `collatzStopIdx A ≥ 0` and length `collatzLength A = collatzStopIdx A + 1`, giving
  `A_{2k+1} = 1` for `k ≥ collatzStopIdx A`, `A_{2k} = X ^ 2 + X` for `k ≥ collatzStopIdx A + 1`,
  `collatzLength 1 = 1`, and `collatzLength A ≤ 2 ^ (deg A - 1)` whenever `1 ≤ deg A`.
-/

public section

namespace Papers.arxiv_2308_01181

open Polynomial
open scoped Matrix

section DegreeSets

/-! ### Polynomial sets of fixed degree and Lemma `oddpolyn` -/

/-- The finite set of all nonzero binary polynomials of degree `d` in `(ZMod 2)[X]`. -/
noncomputable def polyDegSet (d : ℕ) : Finset (ZMod 2)[X] :=
  (Finset.univ : Finset (Fin d → ZMod 2)).image fun v =>
    X ^ d + ∑ i : Fin d, C (v i) * X ^ (i : ℕ)

/-- Definitional unfolding lemma for `polyDegSet`. -/
theorem polyDegSet_def (d : ℕ) :
    polyDegSet d = (Finset.univ : Finset (Fin d → ZMod 2)).image fun v =>
      X ^ d + ∑ i : Fin d, C (v i) * X ^ (i : ℕ) := by
  rfl

/-- The finite set of nonzero degree-`d` binary polynomials vanishing at `0`. -/
noncomputable def polyDeg00 (d : ℕ) : Finset (ZMod 2)[X] :=
  (polyDegSet d).filter fun S => S.eval 0 = 0

/-- The finite set of nonzero degree-`d` binary polynomials taking value `1` at `0`. -/
noncomputable def polyDeg01 (d : ℕ) : Finset (ZMod 2)[X] :=
  (polyDegSet d).filter fun S => S.eval 0 = 1

/-- The finite set of nonzero degree-`d` binary polynomials vanishing at `1`. -/
noncomputable def polyDeg10 (d : ℕ) : Finset (ZMod 2)[X] :=
  (polyDegSet d).filter fun S => S.eval 1 = 0

/-- The finite set of nonzero degree-`d` binary polynomials taking value `1` at `1`. -/
noncomputable def polyDeg11 (d : ℕ) : Finset (ZMod 2)[X] :=
  (polyDegSet d).filter fun S => S.eval 1 = 1

/-- The finite set of odd binary polynomials of degree `d`. -/
noncomputable def oddPolyDegSet (d : ℕ) : Finset (ZMod 2)[X] :=
  polyDeg01 d ∩ polyDeg11 d

private theorem degree_sum_fin_lt (d : ℕ) (v : Fin d → ZMod 2) :
    (∑ i : Fin d, C (v i) * X ^ (i : ℕ)).degree < (X ^ d : (ZMod 2)[X]).degree := by
  rw [degree_X_pow]
  refine (degree_sum_le _ _).trans_lt ?_
  refine (Finset.sup_lt_iff (WithBot.bot_lt_coe d)).mpr fun i _ => ?_
  refine (degree_C_mul_X_pow_le (i : ℕ) (v i)).trans_lt ?_
  exact WithBot.coe_lt_coe.mpr i.isLt

private theorem polyOfCoeff_ne_zero (d : ℕ) (v : Fin d → ZMod 2) :
    (X ^ d + ∑ i : Fin d, C (v i) * X ^ (i : ℕ)) ≠ 0 := by
  have hmon : (X ^ d + ∑ i : Fin d, C (v i) * X ^ (i : ℕ)).Monic :=
    (monic_X_pow d).add_of_left (degree_sum_fin_lt d v)
  exact hmon.ne_zero

private theorem natDegree_polyOfCoeff (d : ℕ) (v : Fin d → ZMod 2) :
    (X ^ d + ∑ i : Fin d, C (v i) * X ^ (i : ℕ)).natDegree = d := by
  rw [natDegree_add_eq_left_of_degree_lt (degree_sum_fin_lt d v), natDegree_X_pow]

private theorem coeff_polyOfCoeff {d : ℕ} (v : Fin d → ZMod 2) (j : Fin d) :
    (X ^ d + ∑ i : Fin d, C (v i) * X ^ (i : ℕ)).coeff (j : ℕ) = v j := by
  rw [coeff_add, coeff_X_pow, ite_eq_right j.isLt.ne, zero_add, finsetSum_coeff]
  simp_rw [coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    exact ite_eq_right (fun h => hij (Fin.ext h.symm))
  · intro hj
    exact absurd (Finset.mem_univ j) hj

private theorem polyOfCoeff_inj (d : ℕ) :
    Function.Injective fun v : Fin d → ZMod 2 =>
      (X ^ d + ∑ i : Fin d, C (v i) * X ^ (i : ℕ)) := by
  intro v₁ v₂ h
  funext j
  have hcoeff := congr_arg (fun P : (ZMod 2)[X] => P.coeff (j : ℕ)) h
  simpa only [coeff_polyOfCoeff] using hcoeff

private theorem eq_polyOfCoeff_of_ne_zero {d : ℕ} {S : (ZMod 2)[X]}
    (hS0 : S ≠ 0) (hSd : S.natDegree = d) :
    S = X ^ d + ∑ i : Fin d, C (S.coeff (i : ℕ)) * X ^ (i : ℕ) := by
  have hlead : S.coeff d = 1 := by
    rw [← hSd]
    exact (zmod_two_ne_zero_iff _).mp (leadingCoeff_ne_zero.mpr hS0)
  have hsum : S = ∑ k ∈ Finset.range (d + 1), C (S.coeff k) * X ^ k := by
    exact as_sum_range_C_mul_X_pow' S (by omega : S.natDegree < d + 1)
  conv_lhs => rw [hsum, Finset.sum_range_succ, hlead, C_1, one_mul, add_comm]
  congr 1
  exact (Fin.sum_univ_eq_sum_range (fun k => C (S.coeff k) * X ^ k) d).symm

/-- Membership in `polyDegSet d` characterizes nonzero binary polynomials of degree `d`. -/
@[simp, grind =]
theorem mem_polyDegSet_iff {d : ℕ} {S : (ZMod 2)[X]} :
    S ∈ polyDegSet d ↔ S ≠ 0 ∧ S.natDegree = d := by
  rw [polyDegSet_def, Finset.mem_image]
  refine ⟨?_, ?_⟩
  · rintro ⟨v, _, rfl⟩
    exact ⟨polyOfCoeff_ne_zero d v, natDegree_polyOfCoeff d v⟩
  · rintro ⟨hS0, hSd⟩
    refine ⟨fun i => S.coeff (i : ℕ), Finset.mem_univ _, ?_⟩
    exact (eq_polyOfCoeff_of_ne_zero hS0 hSd).symm

/-- Membership characterization for `polyDeg00`. -/
@[simp, grind =]
theorem mem_polyDeg00_iff {d : ℕ} {S : (ZMod 2)[X]} :
    S ∈ polyDeg00 d ↔ S ≠ 0 ∧ S.natDegree = d ∧ S.eval 0 = 0 := by
  simp [polyDeg00, and_assoc]

/-- Membership characterization for `polyDeg01`. -/
@[simp, grind =]
theorem mem_polyDeg01_iff {d : ℕ} {S : (ZMod 2)[X]} :
    S ∈ polyDeg01 d ↔ S ≠ 0 ∧ S.natDegree = d ∧ S.eval 0 = 1 := by
  simp [polyDeg01, and_assoc]

/-- Membership characterization for `polyDeg10`. -/
@[simp, grind =]
theorem mem_polyDeg10_iff {d : ℕ} {S : (ZMod 2)[X]} :
    S ∈ polyDeg10 d ↔ S ≠ 0 ∧ S.natDegree = d ∧ S.eval 1 = 0 := by
  simp [polyDeg10, and_assoc]

/-- Membership characterization for `polyDeg11`. -/
@[simp, grind =]
theorem mem_polyDeg11_iff {d : ℕ} {S : (ZMod 2)[X]} :
    S ∈ polyDeg11 d ↔ S ≠ 0 ∧ S.natDegree = d ∧ S.eval 1 = 1 := by
  simp [polyDeg11, and_assoc]

/-- Membership characterization for `oddPolyDegSet`. -/
@[simp, grind =]
theorem mem_oddPolyDegSet_iff {d : ℕ} {S : (ZMod 2)[X]} :
    S ∈ oddPolyDegSet d ↔ S.natDegree = d ∧ IsOddPoly S := by
  rw [oddPolyDegSet, Finset.mem_inter, mem_polyDeg01_iff, mem_polyDeg11_iff, isOddPoly_def]
  refine ⟨fun ⟨⟨_, hd, h0⟩, ⟨_, _, h1⟩⟩ => ⟨hd, h0, h1⟩, fun ⟨hd, h0, h1⟩ => ?_⟩
  have hodd : IsOddPoly S := (isOddPoly_def S).2 ⟨h0, h1⟩
  have hS0 : S ≠ 0 := hodd.ne_zero
  exact ⟨⟨hS0, hd, h0⟩, ⟨hS0, hd, h1⟩⟩

/-- `polyDegSet 0 = {1}`. -/
theorem polyDegSet_zero : polyDegSet 0 = {1} := by
  ext S
  simp only [mem_polyDegSet_iff, Finset.mem_singleton]
  refine ⟨fun ⟨hS0, hSdeg⟩ => ?_, ?_⟩
  · exact eq_polyOfCoeff_of_ne_zero hS0 hSdeg |>.trans (by simp)
  · rintro rfl
    exact ⟨one_ne_zero, natDegree_one⟩

/-- `oddPolyDegSet 0 = {1}`. -/
theorem oddPolyDegSet_zero : oddPolyDegSet 0 = {1} := by
  ext S
  simp only [mem_oddPolyDegSet_iff, Finset.mem_singleton]
  refine ⟨fun ⟨hdeg, hodd⟩ => ?_, ?_⟩
  · have hmem : S ∈ polyDegSet 0 := mem_polyDegSet_iff.mpr ⟨hodd.ne_zero, hdeg⟩
    rwa [polyDegSet_zero, Finset.mem_singleton] at hmem
  · rintro rfl
    exact ⟨natDegree_one, isOddPoly_one⟩

/-- `oddPolyDegSet 1 = ∅`. -/
theorem oddPolyDegSet_one : oddPolyDegSet 1 = ∅ := by
  ext S
  simp only [mem_oddPolyDegSet_iff, Finset.notMem_empty, iff_false, not_and]
  intro hdeg hodd
  exact (isOddPoly_iff_no_linear_dvd S).mp hodd S hdeg dvd_rfl

/-- `oddPolyDegSet 2 = {M}`. -/
theorem oddPolyDegSet_two : oddPolyDegSet 2 = {M} := by
  ext S
  simp only [mem_oddPolyDegSet_iff, Finset.mem_singleton]
  refine ⟨fun ⟨hdeg, hodd⟩ => ?_, ?_⟩
  · have h0 : S.coeff 0 = 1 := by
      rw [coeff_zero_eq_eval_zero]
      exact hodd.eval_zero
    have heq : S = X ^ 2 + C (S.coeff 1) * X + C (S.coeff 0) := by
      have h := eq_polyOfCoeff_of_ne_zero hodd.ne_zero hdeg
      simp only [Fin.sum_univ_two, Fin.val_zero, pow_zero, mul_one, Fin.val_one, pow_one] at h
      conv_lhs => rw [h]
      ring
    have h1 : S.coeff 1 = 1 := by
      have hev := hodd.eval_one
      rw [heq, h0] at hev
      simp only [eval_add, eval_pow, eval_X, eval_mul, eval_C, one_pow, mul_one, C_1, eval_one]
        at hev
      rcases zmod_two_eq_zero_or_one (S.coeff 1) with hc | hc
      · rw [hc] at hev
        exact absurd hev (by decide)
      · exact hc
    rw [heq, h0, h1, C_1, one_mul, M_def]
  · rintro rfl
    exact ⟨natDegree_M, isOddPoly_M⟩

/-- The cardinality of `polyDegSet d` is `2 ^ d`. -/
theorem card_polyDegSet (d : ℕ) : (polyDegSet d).card = 2 ^ d := by
  rw [polyDegSet_def, Finset.card_image_of_injective _ (polyOfCoeff_inj d), Finset.card_univ,
    Fintype.card_fun, ZMod.card, Fintype.card_fin]

private theorem add_one_ne_zero_and_natDegree_eq {d : ℕ} (hd : 1 ≤ d) {S : (ZMod 2)[X]}
    (hS0 : S ≠ 0) (hSd : S.natDegree = d) : S + 1 ≠ 0 ∧ (S + 1).natDegree = d := by
  have hlt : (1 : (ZMod 2)[X]).degree < S.degree := by
    rw [degree_one, degree_eq_natDegree hS0, hSd]
    exact WithBot.coe_lt_coe.mpr hd
  have hdeg : (S + 1).degree = S.degree := degree_add_eq_left_of_degree_lt hlt
  have hne : S + 1 ≠ 0 := by
    intro h0
    rw [h0, degree_zero, degree_eq_natDegree hS0] at hdeg
    exact WithBot.bot_ne_coe hdeg
  exact ⟨hne, by rw [natDegree_add_eq_left_of_degree_lt hlt, hSd]⟩

private theorem card_polyDeg00_eq_card_polyDeg01 {d : ℕ} (hd : 1 ≤ d) :
    (polyDeg00 d).card = (polyDeg01 d).card := by
  refine Finset.card_bij (fun S _ => S + 1) ?_ ?_ ?_
  · intro S hS
    rw [mem_polyDeg00_iff] at hS
    rw [mem_polyDeg01_iff]
    have ⟨hne, hnat⟩ := add_one_ne_zero_and_natDegree_eq hd hS.1 hS.2.1
    exact ⟨hne, hnat, by simp [hS.2.2]⟩
  · intro S₁ _ S₂ _ h
    exact add_right_cancel h
  · intro T hT
    rw [mem_polyDeg01_iff] at hT
    have ⟨hne, hnat⟩ := add_one_ne_zero_and_natDegree_eq hd hT.1 hT.2.1
    refine ⟨T + 1, ?_, by rw [add_assoc, char_two_add_self, add_zero]⟩
    rw [mem_polyDeg00_iff]
    refine ⟨hne, hnat, ?_⟩
    simp only [eval_add, eval_one, hT.2.2]
    decide

private theorem card_polyDeg10_eq_card_polyDeg11 {d : ℕ} (hd : 1 ≤ d) :
    (polyDeg10 d).card = (polyDeg11 d).card := by
  refine Finset.card_bij (fun S _ => S + 1) ?_ ?_ ?_
  · intro S hS
    rw [mem_polyDeg10_iff] at hS
    rw [mem_polyDeg11_iff]
    have ⟨hne, hnat⟩ := add_one_ne_zero_and_natDegree_eq hd hS.1 hS.2.1
    exact ⟨hne, hnat, by simp [hS.2.2]⟩
  · intro S₁ _ S₂ _ h
    exact add_right_cancel h
  · intro T hT
    rw [mem_polyDeg11_iff] at hT
    have ⟨hne, hnat⟩ := add_one_ne_zero_and_natDegree_eq hd hT.1 hT.2.1
    refine ⟨T + 1, ?_, by rw [add_assoc, char_two_add_self, add_zero]⟩
    rw [mem_polyDeg10_iff]
    refine ⟨hne, hnat, ?_⟩
    simp only [eval_add, eval_one, hT.2.2]
    decide

private theorem card_polyDeg00_eq_card_polyDeg10 (d : ℕ) :
    (polyDeg00 d).card = (polyDeg10 d).card := by
  refine Finset.card_bij (fun S _ => shiftOne S) ?_ ?_ ?_
  · intro S hS
    rw [mem_polyDeg00_iff] at hS
    rw [mem_polyDeg10_iff]
    refine ⟨(shiftOne_ne_zero_iff S).mpr hS.1, ?_, ?_⟩
    · rw [natDegree_shiftOne, hS.2.1]
    · rw [eval_shiftOne, show (1 : ZMod 2) + 1 = 0 by decide, hS.2.2]
  · intro S₁ _ S₂ _ h
    have h' := congr_arg shiftOne h
    simpa only [shiftOne_shiftOne] using h'
  · intro T hT
    rw [mem_polyDeg10_iff] at hT
    refine ⟨shiftOne T, ?_, shiftOne_shiftOne T⟩
    rw [mem_polyDeg00_iff]
    refine ⟨(shiftOne_ne_zero_iff T).mpr hT.1, ?_, ?_⟩
    · rw [natDegree_shiftOne, hT.2.1]
    · rw [eval_shiftOne, zero_add, hT.2.2]

private theorem card_polyDeg00_add_card_polyDeg01 (d : ℕ) :
    (polyDeg00 d).card + (polyDeg01 d).card = (polyDegSet d).card := by
  have hdisj : Disjoint (polyDeg00 d) (polyDeg01 d) := by
    rw [Finset.disjoint_left]
    intro S h0 h1
    rw [mem_polyDeg00_iff] at h0
    rw [mem_polyDeg01_iff] at h1
    exact zero_ne_one (h0.2.2.symm.trans h1.2.2)
  have hunion : polyDeg00 d ∪ polyDeg01 d = polyDegSet d := by
    ext S
    simp only [Finset.mem_union, mem_polyDeg00_iff, mem_polyDeg01_iff, mem_polyDegSet_iff]
    refine ⟨?_, ?_⟩
    · rintro (⟨h0, hd, _⟩ | ⟨h0, hd, _⟩) <;> exact ⟨h0, hd⟩
    · rintro ⟨h0, hd⟩
      rcases zmod_two_eq_zero_or_one (S.eval 0) with hev | hev
      · exact Or.inl ⟨h0, hd, hev⟩
      · exact Or.inr ⟨h0, hd, hev⟩
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

/-- For `1 ≤ d`, `(polyDeg00 d).card = 2 ^ (d - 1)`. -/
theorem card_polyDeg00 {d : ℕ} (hd : 1 ≤ d) : (polyDeg00 d).card = 2 ^ (d - 1) := by
  have hsum := card_polyDeg00_add_card_polyDeg01 d
  rw [← card_polyDeg00_eq_card_polyDeg01 hd, card_polyDegSet d] at hsum
  have hpow : 2 ^ d = 2 ^ (d - 1) + 2 ^ (d - 1) := by
    conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ, mul_two]
  omega

/-- For `1 ≤ d`, `(polyDeg01 d).card = 2 ^ (d - 1)`. -/
theorem card_polyDeg01 {d : ℕ} (hd : 1 ≤ d) : (polyDeg01 d).card = 2 ^ (d - 1) := by
  rw [← card_polyDeg00_eq_card_polyDeg01 hd, card_polyDeg00 hd]

/-- For `1 ≤ d`, `(polyDeg10 d).card = 2 ^ (d - 1)`. -/
theorem card_polyDeg10 {d : ℕ} (hd : 1 ≤ d) : (polyDeg10 d).card = 2 ^ (d - 1) := by
  rw [← card_polyDeg00_eq_card_polyDeg10 d, card_polyDeg00 hd]

/-- For `1 ≤ d`, `(polyDeg11 d).card = 2 ^ (d - 1)`. -/
theorem card_polyDeg11 {d : ℕ} (hd : 1 ≤ d) : (polyDeg11 d).card = 2 ^ (d - 1) := by
  rw [← card_polyDeg10_eq_card_polyDeg11 hd, card_polyDeg10 hd]

private theorem polyDeg01_eq_biUnion (d : ℕ) :
    polyDeg01 d =
      (Finset.range (d + 1)).biUnion fun b =>
        (oddPolyDegSet (d - b)).image fun S₁ => (X + 1) ^ b * S₁ := by
  ext S
  simp only [mem_polyDeg01_iff, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image,
    mem_oddPolyDegSet_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨hS0, hdeg, hev0⟩
    have hvx : valX S = 0 := (valX_eq_zero_iff S).mpr (Or.inr hev0)
    have hfac := eq_X_pow_mul_X_add_one_pow_mul_oddPart S
    rw [hvx, pow_zero, one_mul] at hfac
    have hdeg_eq := natDegree_eq_valX_add_valXAddOne_add_natDegree_oddPart S
    rw [hvx, zero_add, hdeg] at hdeg_eq
    refine ⟨valXAddOne S, by omega, oddPart S, ⟨by omega, isOddPoly_oddPart hS0⟩, hfac.symm⟩
  · rintro ⟨b, hb, S₁, ⟨hS₁deg, hS₁odd⟩, rfl⟩
    have hm : ((X + 1 : (ZMod 2)[X]) ^ b).Monic := monic_X_add_one.pow b
    have hmul0 : (X + 1) ^ b * S₁ ≠ 0 := mul_ne_zero hm.ne_zero hS₁odd.ne_zero
    have hev : ((X + 1) ^ b * S₁).eval 0 = 1 := by
      simp [hS₁odd.eval_zero]
    have hnat : ((X + 1) ^ b * S₁).natDegree = d := by
      rw [hm.natDegree_mul' hS₁odd.ne_zero, monic_X_add_one.natDegree_pow,
        natDegree_X_add_one, mul_one, hS₁deg]
      omega
    exact ⟨hmul0, hnat, hev⟩

private theorem card_polyDeg01_eq_sum_card_oddPolyDegSet (d : ℕ) :
    (polyDeg01 d).card = ∑ k ∈ Finset.range (d + 1), (oddPolyDegSet k).card := by
  rw [polyDeg01_eq_biUnion d, Finset.card_biUnion]
  · have hstep :
        (∑ b ∈ Finset.range (d + 1),
          ((oddPolyDegSet (d - b)).image fun S₁ => (X + 1) ^ b * S₁).card) =
        ∑ b ∈ Finset.range (d + 1), (oddPolyDegSet (d - b)).card := by
      refine Finset.sum_congr rfl fun b _ => Finset.card_image_of_injOn ?_
      intro S₁ hS₁ S₂ hS₂ h
      rw [Finset.mem_coe, mem_oddPolyDegSet_iff] at hS₁ hS₂
      dsimp only at h
      have hu₁ := valX_valXAddOne_oddPart_unique hS₁.2
        (S := (X + 1) ^ b * S₁) (a := 0) (b := b) (by simp)
      have hu₂ := valX_valXAddOne_oddPart_unique hS₂.2
        (S := (X + 1) ^ b * S₁) (a := 0) (b := b) (by rw [h]; simp)
      exact hu₁.2.2.symm.trans hu₂.2.2
    rw [hstep]
    simpa [Nat.add_sub_cancel] using
      (Finset.sum_range_reflect (fun k => (oddPolyDegSet k).card) (d + 1))
  · intro b₁ _ b₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro S h₁ h₂
    dsimp only at h₁ h₂
    rw [Finset.mem_image] at h₁ h₂
    obtain ⟨S₁, hS₁, rfl⟩ := h₁
    obtain ⟨S₂, hS₂, h⟩ := h₂
    rw [mem_oddPolyDegSet_iff] at hS₁ hS₂
    have hu₁ := valX_valXAddOne_oddPart_unique hS₁.2
      (S := (X + 1) ^ b₁ * S₁) (a := 0) (b := b₁) (by simp)
    have hu₂ := valX_valXAddOne_oddPart_unique hS₂.2
      (S := (X + 1) ^ b₁ * S₁) (a := 0) (b := b₂) (by rw [← h]; simp)
    exact hne (hu₁.2.1.symm.trans hu₂.2.1)

/-- For `1 ≤ d`, the total number of odd binary polynomials of degree at most `d` equals
`2 ^ (d - 1)`. -/
theorem sum_card_oddPolyDegSet {d : ℕ} (hd : 1 ≤ d) :
    ∑ k ∈ Finset.range (d + 1), (oddPolyDegSet k).card = 2 ^ (d - 1) := by
  rw [← card_polyDeg01_eq_sum_card_oddPolyDegSet d, card_polyDeg01 hd]

/-- For `2 ≤ d`, the number of odd binary polynomials of degree `d` equals `2 ^ (d - 2)`. -/
theorem card_oddPolyDegSet (d : ℕ) (hd : 2 ≤ d) :
    (oddPolyDegSet d).card = 2 ^ (d - 2) := by
  have hsum := sum_card_oddPolyDegSet (by omega : 1 ≤ d)
  have hprev := sum_card_oddPolyDegSet (by omega : 1 ≤ d - 1)
  have hsplit :
      ∑ k ∈ Finset.range (d + 1), (oddPolyDegSet k).card =
        (∑ k ∈ Finset.range d, (oddPolyDegSet k).card) + (oddPolyDegSet d).card :=
    Finset.sum_range_succ _ d
  rw [show (d - 1) + 1 = d by omega, show d - 1 - 1 = d - 2 by omega] at hprev
  rw [hprev] at hsplit
  rw [hsplit] at hsum
  have hpow : 2 ^ (d - 1) = 2 ^ (d - 2) + 2 ^ (d - 2) := by
    conv_lhs => rw [show d - 1 = (d - 2) + 1 by omega, pow_succ, mul_two]
  omega

end DegreeSets

section ConvergenceAndPeriodicity

/-! ### Convergence, eventual constancy, and pigeonhole periodicity -/

/-- For any `A ≠ 0`, the degrees and valuations along the Collatz sequence stabilize from some
index `m ≥ 1` onward. -/
theorem exists_stationary_collatzDeg {A : (ZMod 2)[X]} (hA : A ≠ 0) :
    ∃ m ≥ 1, ∃ p₁ p₂ : ℕ, p₂ = p₁ + 2 ∧
      ∀ k ≥ m,
        collatzDeg A (2 * k + 1) = p₁ ∧
        collatzDeg A (2 * k) = p₂ ∧
        collatzValX A k = 1 ∧
        collatzValXAddOne A k = 1 := by
  classical
  have hex : ∃ d : ℕ, ∃ k : ℕ, collatzDeg A (2 * k + 1) = d := ⟨collatzDeg A 1, 0, rfl⟩
  let p₁ : ℕ := Nat.find hex
  have hp₁_spec : ∃ k : ℕ, collatzDeg A (2 * k + 1) = p₁ := Nat.find_spec hex
  have hp₁_min : ∀ k : ℕ, p₁ ≤ collatzDeg A (2 * k + 1) := fun k =>
    Nat.find_min' hex ⟨k, rfl⟩
  obtain ⟨m₀, hm₀⟩ := hp₁_spec
  have hconst₀ : ∀ k ≥ m₀, collatzDeg A (2 * k + 1) = p₁ := by
    intro k hk
    have hle : collatzDeg A (2 * k + 1) ≤ p₁ := by
      rw [← hm₀]
      exact collatzDeg_odd_antitone_le hA hk
    exact le_antisymm hle (hp₁_min k)
  refine ⟨m₀ + 1, by omega, p₁, p₁ + 2, rfl, fun k hk => ?_⟩
  have hodd : collatzDeg A (2 * k + 1) = p₁ := hconst₀ k (by omega)
  have hprev : collatzDeg A (2 * k - 1) = p₁ := by
    have heq : 2 * k - 1 = 2 * (k - 1) + 1 := by omega
    rw [heq]
    exact hconst₀ (k - 1) (by omega)
  have heven : collatzDeg A (2 * k) = p₁ + 2 := by
    rw [collatzDeg_even_eq_add_two hA (by omega : 1 ≤ k), hprev]
  have hvals : collatzDeg A (2 * k) =
      collatzDeg A (2 * k + 1) + collatzValX A k + collatzValXAddOne A k :=
    collatzDeg_even_eq_add_vals A k
  have hx : 1 ≤ collatzValX A k := collatzValX_pos_of_one_le hA (by omega : 1 ≤ k)
  have hx1 : 1 ≤ collatzValXAddOne A k := collatzValXAddOne_pos_of_one_le hA (by omega : 1 ≤ k)
  rw [heven, hodd] at hvals
  exact ⟨hodd, heven, by omega, by omega⟩

/-- The sequence of odd Collatz degrees `d_{2k+1}` converges for `A ≠ 0`. -/
theorem exists_oddDeg_limit {A : (ZMod 2)[X]} (hA : A ≠ 0) :
    ∃ p₁ : ℕ, Filter.Tendsto (fun k => collatzDeg A (2 * k + 1)) Filter.atTop (nhds p₁) := by
  obtain ⟨m, _, p₁, _, _, hstat⟩ := exists_stationary_collatzDeg hA
  exact ⟨p₁, tendsto_atTop_of_eventually_const fun k hk => (hstat k hk).1⟩

/-- The sequence of even Collatz degrees `d_{2k}` converges for `A ≠ 0`. -/
theorem exists_evenDeg_limit {A : (ZMod 2)[X]} (hA : A ≠ 0) :
    ∃ p₂ : ℕ, Filter.Tendsto (fun k => collatzDeg A (2 * k)) Filter.atTop (nhds p₂) := by
  obtain ⟨m, _, _, p₂, _, hstat⟩ := exists_stationary_collatzDeg hA
  exact ⟨p₂, tendsto_atTop_of_eventually_const fun k hk => (hstat k hk).2.1⟩

/-- Both odd and even Collatz degree sequences converge, with limits differing by `2`. -/
theorem exists_collatzDeg_limits {A : (ZMod 2)[X]} (hA : A ≠ 0) :
    ∃ p₁ p₂ : ℕ, p₂ = p₁ + 2 ∧
      Filter.Tendsto (fun k => collatzDeg A (2 * k + 1)) Filter.atTop (nhds p₁) ∧
      Filter.Tendsto (fun k => collatzDeg A (2 * k)) Filter.atTop (nhds p₂) := by
  obtain ⟨m, _, p₁, p₂, hp, hstat⟩ := exists_stationary_collatzDeg hA
  exact ⟨p₁, p₂, hp,
    tendsto_atTop_of_eventually_const fun k hk => (hstat k hk).1,
    tendsto_atTop_of_eventually_const fun k hk => (hstat k hk).2.1⟩

/-- Once the odd degree reaches its minimum `p₁` at `m`, every `A_{2k+1}` (`k ≥ m`) has
degree `p₁`. -/
theorem collatzOddSeq_natDegree_eq_of_ge {A : (ZMod 2)[X]} (hA : A ≠ 0) {m k p₁ : ℕ}
    (hm : collatzDeg A (2 * m + 1) = p₁)
    (hmin : ∀ j : ℕ, p₁ ≤ collatzDeg A (2 * j + 1)) (hk : m ≤ k) :
    (collatzOddSeq A k).natDegree = p₁ := by
  rw [← collatzDeg_two_mul_add_one]
  have hle : collatzDeg A (2 * k + 1) ≤ p₁ := hm ▸ collatzDeg_odd_antitone_le hA hk
  exact le_antisymm hle (hmin k)

/-- Once the odd degree reaches its minimum `p₁` at `m`, every `A_{2k}` (`k > m`) has
degree `p₁ + 2`. -/
theorem collatzEvenSeq_natDegree_eq_of_ge {A : (ZMod 2)[X]} (hA : A ≠ 0) {m k p₁ : ℕ}
    (hm : collatzDeg A (2 * m + 1) = p₁)
    (hmin : ∀ j : ℕ, p₁ ≤ collatzDeg A (2 * j + 1)) (hk : m < k) :
    (collatzEvenSeq A k).natDegree = p₁ + 2 := by
  rw [← collatzDeg_two_mul, collatzDeg_even_eq_add_two hA (by omega : 1 ≤ k)]
  have hprev : 2 * k - 1 = 2 * (k - 1) + 1 := by omega
  rw [hprev, collatzDeg_two_mul_add_one, collatzOddSeq_natDegree_eq_of_ge hA hm hmin (by omega)]

/-- Combined stationary degree statement in terms of `collatzEvenSeq` and `collatzOddSeq`. -/
theorem exists_stationary_collatzSeq_natDegree {A : (ZMod 2)[X]} (hA : A ≠ 0) :
    ∃ m ≥ 1, ∃ p₁ p₂ : ℕ, p₂ = p₁ + 2 ∧
      ∀ k ≥ m, (collatzOddSeq A k).natDegree = p₁ ∧ (collatzEvenSeq A k).natDegree = p₂ := by
  obtain ⟨m, hm, p₁, p₂, hp, hstat⟩ := exists_stationary_collatzDeg hA
  refine ⟨m, hm, p₁, p₂, hp, fun k hk => ?_⟩
  rw [← collatzDeg_two_mul_add_one, ← collatzDeg_two_mul]
  exact ⟨(hstat k hk).1, (hstat k hk).2.1⟩

/-- By pigeonhole on `oddPolyDegSet p₁`, the stabilized Collatz sequence is eventually
periodic with period `t ≥ 1` bounded by `(oddPolyDegSet p₁).card`. -/
theorem exists_collatzSeq_periodic {A : (ZMod 2)[X]} (hA : A ≠ 0) :
    ∃ m ≥ 1, ∃ p₁ : ℕ, ∃ t ≥ 1, t ≤ (oddPolyDegSet p₁).card ∧
      (∀ k ≥ m,
        collatzOddSeq A k ∈ oddPolyDegSet p₁ ∧
        collatzValX A k = 1 ∧
        collatzValXAddOne A k = 1) ∧
      collatzEvenSeq A (m + t) = collatzEvenSeq A m ∧
      collatzOddSeq A (m + t) = collatzOddSeq A m := by
  obtain ⟨m₀, hm₀, p₁, _, _, hstat⟩ := exists_stationary_collatzDeg hA
  let N := (oddPolyDegSet p₁).card
  let f : ℕ → (ZMod 2)[X] := fun r => collatzOddSeq A (m₀ + r)
  have hmaps : Set.MapsTo f ↑(Finset.range (N + 1)) ↑(oddPolyDegSet p₁) := by
    intro r _
    rw [Finset.mem_coe, mem_oddPolyDegSet_iff]
    refine ⟨?_, isOddPoly_collatzOddSeq hA (m₀ + r)⟩
    rw [← collatzDeg_two_mul_add_one]
    exact (hstat (m₀ + r) (by omega)).1
  have hcard : (oddPolyDegSet p₁).card < (Finset.range (N + 1)).card := by
    rw [Finset.card_range]
    omega
  obtain ⟨i, hi, j, hj, hne, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  rw [Finset.mem_range] at hi hj
  wlog hij : i < j generalizing i j
  · exact this j hj i hi hne.symm heq.symm (by omega)
  let t := j - i
  let m := m₀ + i + 1
  have ht1 : 1 ≤ t := by omega
  have htN : t ≤ N := by omega
  have hodd_base : collatzOddSeq A (m₀ + i) = collatzOddSeq A (m₀ + i + t) := by
    simpa [f, show m₀ + i + t = m₀ + j by omega] using heq
  have hodd_per : collatzOddSeq A (m + t) = collatzOddSeq A m := by
    have h1 : m + t = (m₀ + i + t) + 1 := by omega
    have h2 : m = (m₀ + i) + 1 := by omega
    rw [h1, h2, collatzOddSeq_succ, collatzOddSeq_succ, hodd_base]
  have heven_per : collatzEvenSeq A (m + t) = collatzEvenSeq A m := by
    have h1 : m + t = (m₀ + i + t) + 1 := by omega
    have h2 : m = (m₀ + i) + 1 := by omega
    rw [h1, h2, collatzEvenSeq_succ, collatzEvenSeq_succ, hodd_base]
  refine ⟨m, by omega, p₁, t, ht1, htN, fun k hk => ?_, heven_per, hodd_per⟩
  have hk0 : m₀ ≤ k := by omega
  refine ⟨?_, (hstat k hk0).2.2.1, (hstat k hk0).2.2.2⟩
  rw [mem_oddPolyDegSet_iff, ← collatzDeg_two_mul_add_one]
  exact ⟨(hstat k hk0).1, isOddPoly_collatzOddSeq hA k⟩

end ConvergenceAndPeriodicity

section CirculantSystem

/-! ### Circulant matrix and Proposition `lesAjodd=1` -/

/-- The `t × t` circulant matrix over `(ZMod 2)[X]` with first row `[M, 1 + M, 0, ..., 0]`
(wrapping modulo `t`; for `t = 1`, the `1 × 1` matrix with single entry `1`). -/
noncomputable def collatzCirculantMatrix (t : ℕ) : Matrix (Fin t) (Fin t) (ZMod 2)[X] :=
  Matrix.of fun i j =>
    (if j = i then M else 0) + (if j.val = (i.val + 1) % t then 1 + M else 0)

/-- Definitional unfolding lemma for `collatzCirculantMatrix`. -/
theorem collatzCirculantMatrix_apply (t : ℕ) (i j : Fin t) :
    collatzCirculantMatrix t i j =
      (if j = i then M else 0) + (if j.val = (i.val + 1) % t then 1 + M else 0) := by
  rfl

/-- Applying `collatzCirculantMatrix t` to a vector `v` gives
`i ↦ M * v i + (1 + M) * v ⟨(i + 1) % t, _⟩`. -/
theorem collatzCirculantMatrix_mulVec_apply {t : ℕ} (ht : 1 ≤ t) (v : Fin t → (ZMod 2)[X])
    (i : Fin t) :
    (collatzCirculantMatrix t *ᵥ v) i =
      M * v i + (1 + M) * v ⟨(i.val + 1) % t, Nat.mod_lt _ (by omega)⟩ := by
  let i' : Fin t := ⟨(i.val + 1) % t, Nat.mod_lt _ (by omega)⟩
  change (∑ j : Fin t, collatzCirculantMatrix t i j * v j) = M * v i + (1 + M) * v i'
  simp_rw [collatzCirculantMatrix_apply, add_mul, Finset.sum_add_distrib]
  have h1 : (∑ j : Fin t, (if j = i then M else 0) * v j) = M * v i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hij
      simp [hij]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  have h2 : (∑ j : Fin t, (if j.val = (i.val + 1) % t then 1 + M else 0) * v j) =
      (1 + M) * v i' := by
    rw [Finset.sum_eq_single i']
    · simp [i']
    · intro j _ hij
      have hne : j.val ≠ (i.val + 1) % t := fun h => hij (Fin.ext h)
      simp [hne]
    · intro hi'
      exact absurd (Finset.mem_univ i') hi'
  rw [h1, h2]
  ring

/-- The all-ones vector is a solution of `collatzCirculantMatrix t *ᵥ v = 1`. -/
theorem collatzCirculantMatrix_mulVec_const_one {t : ℕ} (ht : 1 ≤ t) :
    collatzCirculantMatrix t *ᵥ (fun _ => 1) = fun _ => 1 := by
  funext i
  rw [collatzCirculantMatrix_mulVec_apply ht, mul_one, mul_one, ← add_assoc, add_comm M 1,
    add_assoc, char_two_add_self, add_zero]

private theorem submatrix_zero_isUpperTriangular (n : ℕ) :
    ((collatzCirculantMatrix (n + 2)).submatrix (Fin.succAbove 0) Fin.succ).IsUpperTriangular := by
  intro i j hij
  simp only [Matrix.submatrix_apply, Fin.succAbove_zero, collatzCirculantMatrix_apply]
  have hji : j < i := hij
  have hne1 : j.succ ≠ i.succ := fun h => hji.ne (Fin.succ_inj.mp h)
  have hne2 : (j.succ : ℕ) ≠ ((i.succ : ℕ) + 1) % (n + 2) := by
    simp only [Fin.val_succ]
    rcases Nat.lt_or_ge (i : ℕ) n with hin | hin
    · rw [Nat.mod_eq_of_lt (by omega)]
      omega
    · have hin_eq : (i : ℕ) = n := by omega
      rw [hin_eq, show n + 1 + 1 = n + 2 by omega, Nat.mod_self]
      omega
  rw [ite_eq_right hne1, ite_eq_right hne2, add_zero]

private theorem submatrix_zero_diag (n : ℕ) (i : Fin (n + 1)) :
    (collatzCirculantMatrix (n + 2)).submatrix (Fin.succAbove 0) Fin.succ i i = M := by
  simp only [Matrix.submatrix_apply, Fin.succAbove_zero, collatzCirculantMatrix_apply,
    ite_true]
  have hne : (i.succ : ℕ) ≠ ((i.succ : ℕ) + 1) % (n + 2) := by
    simp only [Fin.val_succ]
    rcases Nat.lt_or_ge (i : ℕ) n with hin | hin
    · rw [Nat.mod_eq_of_lt (by omega)]
      omega
    · have hin_eq : (i : ℕ) = n := by omega
      rw [hin_eq, show n + 1 + 1 = n + 2 by omega, Nat.mod_self]
      omega
  rw [ite_eq_right hne, add_zero]

private theorem submatrix_last_isLowerTriangular (n : ℕ) :
    ((collatzCirculantMatrix (n + 2)).submatrix
      (Fin.succAbove (Fin.last (n + 1))) Fin.succ).IsLowerTriangular := by
  intro i j hij
  have hil : i < j := hij
  simp only [Matrix.submatrix_apply, Fin.succAbove_last, collatzCirculantMatrix_apply]
  have hne1 : j.succ ≠ i.castSucc := by
    intro h
    have hv := congr_arg Fin.val h
    simp only [Fin.val_succ, Fin.val_castSucc] at hv
    omega
  have hne2 : (j.succ : ℕ) ≠ ((i.castSucc : ℕ) + 1) % (n + 2) := by
    simp only [Fin.val_succ, Fin.val_castSucc]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  rw [ite_eq_right hne1, ite_eq_right hne2, add_zero]

private theorem submatrix_last_diag (n : ℕ) (i : Fin (n + 1)) :
    (collatzCirculantMatrix (n + 2)).submatrix
      (Fin.succAbove (Fin.last (n + 1))) Fin.succ i i = 1 + M := by
  simp only [Matrix.submatrix_apply, Fin.succAbove_last, collatzCirculantMatrix_apply]
  have hne1 : i.succ ≠ i.castSucc := by
    intro h
    have hv := congr_arg Fin.val h
    simp only [Fin.val_succ, Fin.val_castSucc] at hv
    omega
  have heq2 : (i.succ : ℕ) = ((i.castSucc : ℕ) + 1) % (n + 2) := by
    simp only [Fin.val_succ, Fin.val_castSucc]
    rw [Nat.mod_eq_of_lt (by omega)]
  rw [ite_eq_right hne1, ite_eq_left heq2, zero_add]

/-- For `1 ≤ t`, the determinant of `collatzCirculantMatrix t` is `M ^ t + (1 + M) ^ t`. -/
theorem det_collatzCirculantMatrix {t : ℕ} (ht : 1 ≤ t) :
    (collatzCirculantMatrix t).det = M ^ t + (1 + M) ^ t := by
  rcases t with _ | _ | n
  · omega
  · rw [Matrix.det_fin_one, collatzCirculantMatrix_apply, pow_one, pow_one]
    simp
  · rw [Matrix.det_succ_column_zero]
    have hneg : ∀ i : ℕ, ((-1 : (ZMod 2)[X]) ^ i) = 1 := fun i => by
      rw [neg_eq_self, one_pow]
    simp_rw [hneg, one_mul]
    rw [Fin.sum_univ_succ]
    have hcol0 : collatzCirculantMatrix (n + 2) 0 0 = M := by
      rw [collatzCirculantMatrix_apply, ite_eq_left rfl]
      have hne : ((0 : Fin (n + 2)) : ℕ) ≠ (((0 : Fin (n + 2)) : ℕ) + 1) % (n + 2) := by
        simp [Nat.mod_eq_of_lt (by omega : 1 < n + 2)]
      rw [ite_eq_right hne, add_zero]
    have hdet0 : ((collatzCirculantMatrix (n + 2)).submatrix
        (Fin.succAbove 0) Fin.succ).det = M ^ (n + 1) := by
      rw [Matrix.det_of_isUpperTriangular (submatrix_zero_isUpperTriangular n)]
      have hdiag : ∀ i : Fin (n + 1),
          (collatzCirculantMatrix (n + 2)).submatrix (Fin.succAbove 0) Fin.succ i i = M :=
        submatrix_zero_diag n
      simp_rw [hdiag]
      simp
    rw [hcol0, hdet0, ← pow_succ']
    rw [Fin.sum_univ_castSucc]
    have hmid :
        (∑ i : Fin n,
          collatzCirculantMatrix (n + 2) i.castSucc.succ 0 *
            ((collatzCirculantMatrix (n + 2)).submatrix
              (Fin.succAbove i.castSucc.succ) Fin.succ).det) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      have hentry : collatzCirculantMatrix (n + 2) i.castSucc.succ 0 = 0 := by
        rw [collatzCirculantMatrix_apply]
        have hne1 : (0 : Fin (n + 2)) ≠ i.castSucc.succ := (Fin.succ_ne_zero _).symm
        have hne2 : ((0 : Fin (n + 2)) : ℕ) ≠
            ((i.castSucc.succ : ℕ) + 1) % (n + 2) := by
          simp only [Fin.val_zero, Fin.val_succ, Fin.val_castSucc]
          rw [Nat.mod_eq_of_lt (by omega)]
          omega
        rw [ite_eq_right hne1, ite_eq_right hne2, add_zero]
      rw [hentry, zero_mul]
    have hcolLast : collatzCirculantMatrix (n + 2) (Fin.last n).succ 0 = 1 + M := by
      rw [collatzCirculantMatrix_apply]
      have hne1 : (0 : Fin (n + 2)) ≠ (Fin.last n).succ := (Fin.succ_ne_zero _).symm
      have heq2 : ((0 : Fin (n + 2)) : ℕ) = (((Fin.last n).succ : ℕ) + 1) % (n + 2) := by
        simp [Nat.mod_self]
      rw [ite_eq_right hne1, ite_eq_left heq2, zero_add]
    have hlast_eq : (Fin.last n).succ = Fin.last (n + 1) := rfl
    have hdetLast : ((collatzCirculantMatrix (n + 2)).submatrix
        (Fin.succAbove (Fin.last n).succ) Fin.succ).det = (1 + M) ^ (n + 1) := by
      rw [hlast_eq, Matrix.det_of_isLowerTriangular _ (submatrix_last_isLowerTriangular n)]
      have hdiag : ∀ i : Fin (n + 1),
          (collatzCirculantMatrix (n + 2)).submatrix
            (Fin.succAbove (Fin.last (n + 1))) Fin.succ i i = 1 + M :=
        submatrix_last_diag n
      simp_rw [hdiag]
      simp
    rw [hmid, zero_add, hcolLast, hdetLast, ← pow_succ']

/-- For `1 ≤ t`, the determinant of `collatzCirculantMatrix t` is nonzero. -/
theorem det_collatzCirculantMatrix_ne_zero {t : ℕ} (ht : 1 ≤ t) :
    (collatzCirculantMatrix t).det ≠ 0 := by
  intro h0
  rw [det_collatzCirculantMatrix ht] at h0
  have hev := congr_arg (Polynomial.eval (0 : ZMod 2)) h0
  have h1m : (1 + M).eval 0 = 0 := by
    simp only [eval_add, eval_one, eval_zero_M]
    decide
  rw [eval_add, eval_pow, eval_pow, eval_zero_M, h1m, one_pow, zero_pow (by omega : t ≠ 0),
    add_zero, eval_zero] at hev
  exact one_ne_zero hev

/-- For `1 ≤ t`, the all-ones tuple is the unique solution of
`collatzCirculantMatrix t *ᵥ v = fun _ => 1`. -/
theorem eq_const_one_of_collatzCirculantMatrix_mulVec_eq_one {t : ℕ} (ht : 1 ≤ t)
    {v : Fin t → (ZMod 2)[X]} (hv : collatzCirculantMatrix t *ᵥ v = fun _ => 1) :
    v = fun _ => 1 := by
  have hw : collatzCirculantMatrix t *ᵥ (v - fun _ => 1) = 0 := by
    rw [Matrix.mulVec_sub, hv, collatzCirculantMatrix_mulVec_const_one ht, sub_self]
  funext i
  by_contra hne
  have hmem : v i - 1 ∈ nonZeroDivisors (ZMod 2)[X] :=
    mem_nonZeroDivisors_of_ne_zero (sub_ne_zero.mpr hne)
  exact det_collatzCirculantMatrix_ne_zero ht
    (Matrix.det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors hw (i := i) hmem)

/-- Proposition `lesAjodd=1` (`main.tex`, lines 147--149): for any `A ≠ 0` and any stationary
index `m` (with `p₁`, `p₂` as in Corollary `stationnaire`), `p₁ = 0`, `p₂ = 2`,
`A_{2k+1} = 1` and `A_{2k} = 1 + M` for all `k ≥ m`, and the period is `t = 1`. -/
theorem collatzOddSeq_eq_one_of_stationary {A : (ZMod 2)[X]} (hA : A ≠ 0)
    {m p₁ p₂ : ℕ}
    (hstat : ∀ k ≥ m,
      collatzDeg A (2 * k + 1) = p₁ ∧
      collatzDeg A (2 * k) = p₂ ∧
      collatzValX A k = 1 ∧
      collatzValXAddOne A k = 1) :
    p₁ = 0 ∧ p₂ = 2 ∧
      (∀ k ≥ m, collatzOddSeq A k = 1 ∧ collatzEvenSeq A k = 1 + M) ∧
      (collatzEvenSeq A (m + 1) = collatzEvenSeq A m ∧
        collatzOddSeq A (m + 1) = collatzOddSeq A m) := by
  let N := (oddPolyDegSet p₁).card
  let f : ℕ → (ZMod 2)[X] := fun r => collatzOddSeq A (m + r)
  have hmaps : Set.MapsTo f ↑(Finset.range (N + 1)) ↑(oddPolyDegSet p₁) := by
    intro r _
    rw [Finset.mem_coe, mem_oddPolyDegSet_iff]
    refine ⟨?_, isOddPoly_collatzOddSeq hA (m + r)⟩
    rw [← collatzDeg_two_mul_add_one]
    exact (hstat (m + r) (by omega)).1
  have hcard : (oddPolyDegSet p₁).card < (Finset.range (N + 1)).card := by
    rw [Finset.card_range]
    omega
  obtain ⟨i, hi, j, hj, hne, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  rw [Finset.mem_range] at hi hj
  have hex_per : ∃ m₀ t : ℕ, m ≤ m₀ ∧ 1 ≤ t ∧
      collatzOddSeq A (m₀ + t) = collatzOddSeq A m₀ := by
    rcases lt_or_gt_of_ne hne with hij | hji
    · refine ⟨m + i, j - i, by omega, by omega, ?_⟩
      simpa [f, show m + i + (j - i) = m + j by omega] using heq.symm
    · refine ⟨m + j, i - j, by omega, by omega, ?_⟩
      simpa [f, show m + j + (i - j) = m + i by omega] using heq
  obtain ⟨m₀, t, hm₀, ht, hodd_per⟩ := hex_per
  let v : Fin t → (ZMod 2)[X] := fun i => collatzOddSeq A (m₀ + i.val)
  have hsys : collatzCirculantMatrix t *ᵥ v = fun _ => 1 := by
    funext i
    rw [collatzCirculantMatrix_mulVec_apply ht]
    have hstep : M * collatzOddSeq A (m₀ + i.val) +
        (1 + M) * collatzOddSeq A (m₀ + i.val + 1) = 1 := by
      have heven₁ : collatzEvenSeq A (m₀ + i.val + 1) =
          1 + M * collatzOddSeq A (m₀ + i.val) :=
        collatzEvenSeq_succ A (m₀ + i.val)
      have heven₂ : collatzEvenSeq A (m₀ + i.val + 1) =
          (1 + M) * collatzOddSeq A (m₀ + i.val + 1) := by
        have hfac := collatzEvenSeq_eq_X_pow_mul A (m₀ + i.val + 1)
        have hvx := (hstat (m₀ + i.val + 1) (by omega)).2.2.1
        have hvx1 := (hstat (m₀ + i.val + 1) (by omega)).2.2.2
        rw [hvx, hvx1, pow_one, pow_one, ← one_add_M] at hfac
        exact hfac
      rw [heven₁] at heven₂
      calc
        M * collatzOddSeq A (m₀ + i.val) + (1 + M) * collatzOddSeq A (m₀ + i.val + 1)
          = M * collatzOddSeq A (m₀ + i.val) + (1 + M * collatzOddSeq A (m₀ + i.val)) := by
            rw [← heven₂]
        _ = (M * collatzOddSeq A (m₀ + i.val) + M * collatzOddSeq A (m₀ + i.val)) + 1 := by ring
        _ = 1 := by rw [char_two_add_self, zero_add]
    have hwrap : v ⟨(i.val + 1) % t, Nat.mod_lt _ (by omega)⟩ =
        collatzOddSeq A (m₀ + i.val + 1) := by
      rcases Nat.lt_or_ge (i.val + 1) t with hlt | hge
      · simp [v, Nat.mod_eq_of_lt hlt, add_assoc]
      · have heq_t : i.val + 1 = t := by omega
        simp [v, heq_t, Nat.mod_self, add_assoc, hodd_per]
    simpa only [v, hwrap] using hstep
  have hv1 := eq_const_one_of_collatzCirculantMatrix_mulVec_eq_one ht hsys
  have hm₁ : collatzOddSeq A m₀ = 1 := by
    have h := congr_fun hv1 ⟨0, by omega⟩
    simpa [v] using h
  have hp₁ : p₁ = 0 := by
    rw [← (hstat m₀ hm₀).1, collatzDeg_two_mul_add_one, hm₁, natDegree_one]
  have hp₂ : p₂ = 2 := by
    rw [← (hstat m le_rfl).2.1, collatzDeg_even_eq_add_vals, (hstat m le_rfl).1,
      (hstat m le_rfl).2.2.1, (hstat m le_rfl).2.2.2, hp₁]
  have hconst : ∀ k ≥ m, collatzOddSeq A k = 1 ∧ collatzEvenSeq A k = 1 + M := by
    intro k hk
    have hk_odd : collatzOddSeq A k = 1 := by
      have hmem : collatzOddSeq A k ∈ oddPolyDegSet 0 := by
        rw [mem_oddPolyDegSet_iff, ← collatzDeg_two_mul_add_one, ← hp₁]
        exact ⟨(hstat k hk).1, isOddPoly_collatzOddSeq hA k⟩
      rw [oddPolyDegSet_zero, Finset.mem_singleton] at hmem
      exact hmem
    have hk_even : collatzEvenSeq A k = 1 + M := by
      have hev := collatzEvenSeq_eq_X_pow_mul A k
      rw [(hstat k hk).2.2.1, (hstat k hk).2.2.2, hk_odd, pow_one, pow_one, mul_one,
        ← one_add_M] at hev
      exact hev
    exact ⟨hk_odd, hk_even⟩
  exact ⟨hp₁, hp₂, hconst,
    (hconst (m + 1) (by omega)).2.trans (hconst m le_rfl).2.symm,
    (hconst (m + 1) (by omega)).1.trans (hconst m le_rfl).1.symm⟩

/-- Existential form of `collatzOddSeq_eq_one_of_stationary`: for `A ≠ 0`, the Collatz sequences
stabilize at `A_{2k+1} = 1` and `A_{2k} = 1 + M` from some index `m ≥ 1` onward. -/
theorem exists_collatzOddSeq_eq_one_stationary {A : (ZMod 2)[X]} (hA : A ≠ 0) :
    ∃ m ≥ 1, ∀ k ≥ m, collatzOddSeq A k = 1 ∧ collatzEvenSeq A k = 1 + M := by
  obtain ⟨m, hm, _, _, _, hstat⟩ := exists_stationary_collatzDeg hA
  exact ⟨m, hm, (collatzOddSeq_eq_one_of_stationary hA hstat).2.2.1⟩

/-- When `1 ≤ A.natDegree`, the stabilized Collatz sequences admit a positive period `t` bounded
by `A.natDegree`. -/
theorem exists_collatzSeq_periodic_le_natDegree {A : (ZMod 2)[X]} (hA : A ≠ 0)
    (hdeg : 1 ≤ A.natDegree) :
    ∃ m ≥ 1, ∃ t : ℕ, 1 ≤ t ∧ t ≤ A.natDegree ∧
      collatzEvenSeq A (m + t) = collatzEvenSeq A m ∧
      collatzOddSeq A (m + t) = collatzOddSeq A m := by
  obtain ⟨m, hm, hstat⟩ := exists_collatzOddSeq_eq_one_stationary hA
  refine ⟨m, hm, 1, le_rfl, hdeg, ?_, ?_⟩
  · rw [(hstat (m + 1) (by omega)).2, (hstat m le_rfl).2]
  · rw [(hstat (m + 1) (by omega)).1, (hstat m le_rfl).1]

/-- For `A ≠ 0`, the odd Collatz degrees `d_{2k+1}` converge to `0`. -/
theorem collatzDeg_odd_tendsto_zero {A : (ZMod 2)[X]} (hA : A ≠ 0) :
    Filter.Tendsto (fun k => collatzDeg A (2 * k + 1)) Filter.atTop (nhds 0) := by
  obtain ⟨m, _, hstat⟩ := exists_collatzOddSeq_eq_one_stationary hA
  refine tendsto_atTop_of_eventually_const (i₀ := m) fun k hk => ?_
  rw [collatzDeg_two_mul_add_one, (hstat k hk).1, natDegree_one]

/-- For `A ≠ 0`, the even Collatz degrees `d_{2k}` converge to `2`. -/
theorem collatzDeg_even_tendsto_two {A : (ZMod 2)[X]} (hA : A ≠ 0) :
    Filter.Tendsto (fun k => collatzDeg A (2 * k)) Filter.atTop (nhds 2) := by
  obtain ⟨m, _, hstat⟩ := exists_collatzOddSeq_eq_one_stationary hA
  refine tendsto_atTop_of_eventually_const (i₀ := m) fun k hk => ?_
  rw [collatzDeg_two_mul, (hstat k hk).2, natDegree_one_add_M]

end CirculantSystem

section StoppingLengthAndConjecture

/-! ### Stopping index, stopping length, Theorem `collatz0`, and Conjecture `collatzconject` -/

/-- For every `A ≠ 0`, `collatzOddSeq A` eventually reaches `1`. -/
theorem exists_collatzOddSeq_eq_one {A : (ZMod 2)[X]} (hA : A ≠ 0) :
    ∃ m : ℕ, collatzOddSeq A m = 1 := by
  obtain ⟨m, _, hm⟩ := exists_collatzOddSeq_eq_one_stationary hA
  exact ⟨m, (hm m le_rfl).1⟩

/-- The least index `m : ℕ` at which `collatzOddSeq A m = 1` (defaulting to `0` when `A = 0`). -/
noncomputable def collatzStopIdx (A : (ZMod 2)[X]) : ℕ :=
  if hA : A = 0 then 0 else Nat.find (exists_collatzOddSeq_eq_one hA)

/-- The stopping length `ℓ_A` of the odd Collatz sequence `[A_1, A_3, ..., A_{2m+1} = 1]`
(defaulting to `0` when `A = 0`). -/
noncomputable def collatzLength (A : (ZMod 2)[X]) : ℕ :=
  if A = 0 then 0 else collatzStopIdx A + 1

/-- Definitional unfolding lemma for `collatzStopIdx`. -/
theorem collatzStopIdx_def (A : (ZMod 2)[X]) :
    collatzStopIdx A = if hA : A = 0 then 0 else Nat.find (exists_collatzOddSeq_eq_one hA) := by
  rfl

/-- Definitional unfolding lemma for `collatzLength`. -/
theorem collatzLength_def (A : (ZMod 2)[X]) :
    collatzLength A = if A = 0 then 0 else collatzStopIdx A + 1 := by
  rfl

/-- `collatzStopIdx 0 = 0`. -/
@[simp, grind =]
theorem collatzStopIdx_zero : collatzStopIdx 0 = 0 := by
  simp [collatzStopIdx_def]

/-- `collatzLength 0 = 0`. -/
@[simp, grind =]
theorem collatzLength_zero : collatzLength 0 = 0 := by
  simp [collatzLength_def]

/-- For `A ≠ 0`, `collatzLength A = collatzStopIdx A + 1`. -/
theorem collatzLength_of_ne_zero {A : (ZMod 2)[X]} (hA : A ≠ 0) :
    collatzLength A = collatzStopIdx A + 1 := by
  rw [collatzLength_def, ite_eq_right hA]

/-- For `A ≠ 0`, `1 ≤ collatzLength A`. -/
theorem collatzLength_pos {A : (ZMod 2)[X]} (hA : A ≠ 0) : 1 ≤ collatzLength A := by
  rw [collatzLength_of_ne_zero hA]
  exact Nat.le_add_left 1 _

/-- For `A ≠ 0`, `collatzOddSeq A (collatzStopIdx A) = 1`. -/
@[simp]
theorem collatzOddSeq_collatzStopIdx {A : (ZMod 2)[X]} (hA : A ≠ 0) :
    collatzOddSeq A (collatzStopIdx A) = 1 := by
  rw [collatzStopIdx_def, dite_eq_right hA]
  exact Nat.find_spec (exists_collatzOddSeq_eq_one hA)

/-- For `A ≠ 0` and `k < collatzStopIdx A`, `collatzOddSeq A k ≠ 1`. -/
theorem collatzOddSeq_ne_one_of_lt_collatzStopIdx {A : (ZMod 2)[X]} (hA : A ≠ 0)
    {k : ℕ} (hk : k < collatzStopIdx A) : collatzOddSeq A k ≠ 1 := by
  rw [collatzStopIdx_def, dite_eq_right hA] at hk
  exact Nat.find_min (exists_collatzOddSeq_eq_one hA) hk

/-- If `collatzOddSeq A m = 1` for `A ≠ 0`, then `collatzStopIdx A ≤ m`. -/
theorem collatzStopIdx_le_of_eq_one {A : (ZMod 2)[X]} (hA : A ≠ 0) {m : ℕ}
    (hm : collatzOddSeq A m = 1) : collatzStopIdx A ≤ m := by
  rw [collatzStopIdx_def, dite_eq_right hA]
  exact Nat.find_min' (exists_collatzOddSeq_eq_one hA) hm

/-- If `collatzOddSeq A j ≠ 1` for all `j < k`, then `k ≤ collatzStopIdx A`. -/
theorem le_collatzStopIdx_of_forall_ne_one {A : (ZMod 2)[X]} (hA : A ≠ 0) {k : ℕ}
    (hk : ∀ j < k, collatzOddSeq A j ≠ 1) : k ≤ collatzStopIdx A := by
  by_contra hlt
  exact hk (collatzStopIdx A) (by omega) (collatzOddSeq_collatzStopIdx hA)

/-- Exact characterization of `collatzStopIdx A`. -/
theorem collatzStopIdx_eq_of_eq_one {A : (ZMod 2)[X]} (hA : A ≠ 0) {m : ℕ}
    (hm : collatzOddSeq A m = 1) (hmin : ∀ k < m, collatzOddSeq A k ≠ 1) :
    collatzStopIdx A = m :=
  le_antisymm (collatzStopIdx_le_of_eq_one hA hm) (le_collatzStopIdx_of_forall_ne_one hA hmin)

/-- Exact characterization of `collatzLength A`. -/
theorem collatzLength_eq_of_eq_one {A : (ZMod 2)[X]} (hA : A ≠ 0) {m : ℕ}
    (hm : collatzOddSeq A m = 1) (hmin : ∀ k < m, collatzOddSeq A k ≠ 1) :
    collatzLength A = m + 1 := by
  rw [collatzLength_of_ne_zero hA, collatzStopIdx_eq_of_eq_one hA hm hmin]

/-- `collatzStopIdx 1 = 0`. -/
@[simp, grind =]
theorem collatzStopIdx_one : collatzStopIdx 1 = 0 :=
  collatzStopIdx_eq_of_eq_one one_ne_zero (collatzOddSeq_one 0) (fun _ hk => by omega)

/-- `collatzLength 1 = 1`. -/
@[simp, grind =]
theorem collatzLength_one : collatzLength 1 = 1 := by
  rw [collatzLength_of_ne_zero one_ne_zero, collatzStopIdx_one]

/-- Once `k ≥ collatzStopIdx A` (for `A ≠ 0`), `collatzOddSeq A k = 1`. -/
theorem collatzOddSeq_eq_one_of_collatzStopIdx_le {A : (ZMod 2)[X]} (hA : A ≠ 0) {k : ℕ}
    (hk : collatzStopIdx A ≤ k) : collatzOddSeq A k = 1 :=
  collatzOddSeq_eq_one_of_le (collatzOddSeq_collatzStopIdx hA) hk

/-- Once `k > collatzStopIdx A` (for `A ≠ 0`), `collatzEvenSeq A k = 1 + M`. -/
theorem collatzEvenSeq_eq_one_add_M_of_collatzStopIdx_lt {A : (ZMod 2)[X]} (hA : A ≠ 0) {k : ℕ}
    (hk : collatzStopIdx A < k) : collatzEvenSeq A k = 1 + M :=
  collatzEvenSeq_eq_one_add_M_of_lt (collatzOddSeq_collatzStopIdx hA) hk

/-- Once `k > collatzStopIdx A` (for `A ≠ 0`), `collatzEvenSeq A k = X ^ 2 + X`. -/
theorem collatzEvenSeq_eq_X_sq_add_X_of_collatzStopIdx_lt {A : (ZMod 2)[X]} (hA : A ≠ 0) {k : ℕ}
    (hk : collatzStopIdx A < k) : collatzEvenSeq A k = X ^ 2 + X := by
  rw [collatzEvenSeq_eq_one_add_M_of_collatzStopIdx_lt hA hk, one_add_M_eq_X_sq_add_X]

/-- For `A ≠ 0`, `collatzEvenSeq A (collatzStopIdx A + 1) = X ^ 2 + X`. -/
theorem collatzEvenSeq_collatzStopIdx_succ {A : (ZMod 2)[X]} (hA : A ≠ 0) :
    collatzEvenSeq A (collatzStopIdx A + 1) = X ^ 2 + X :=
  collatzEvenSeq_eq_X_sq_add_X_of_collatzStopIdx_lt hA (Nat.lt_succ_self _)

/-- For `A ≠ 0`, `collatzEvenSeq A (collatzStopIdx A + 1) = X * (X + 1)`. -/
theorem collatzEvenSeq_collatzStopIdx_succ_eq_mul {A : (ZMod 2)[X]} (hA : A ≠ 0) :
    collatzEvenSeq A (collatzStopIdx A + 1) = X * (X + 1) := by
  rw [collatzEvenSeq_eq_one_add_M_of_collatzStopIdx_lt hA (Nat.lt_succ_self _), one_add_M]

/-- `collatzStopIdx` is invariant under replacing `A` with `oddPart A`. -/
@[simp, grind =]
theorem collatzStopIdx_oddPart (A : (ZMod 2)[X]) :
    collatzStopIdx (oddPart A) = collatzStopIdx A := by
  by_cases hA : A = 0
  · simp [hA]
  have hodd : oddPart A ≠ 0 := oddPart_ne_zero hA
  have hseq : ∀ k, collatzOddSeq (oddPart A) k = collatzOddSeq A k := fun k => by
    simp [collatzOddSeq_def]
  refine collatzStopIdx_eq_of_eq_one hodd ?_ ?_
  · rw [hseq]
    exact collatzOddSeq_collatzStopIdx hA
  · intro k hk
    rw [hseq]
    exact collatzOddSeq_ne_one_of_lt_collatzStopIdx hA hk

/-- `collatzLength` is invariant under replacing `A` with `oddPart A`. -/
@[simp, grind =]
theorem collatzLength_oddPart (A : (ZMod 2)[X]) :
    collatzLength (oddPart A) = collatzLength A := by
  by_cases hA : A = 0
  · simp [hA]
  rw [collatzLength_of_ne_zero (oddPart_ne_zero hA), collatzLength_of_ne_zero hA,
    collatzStopIdx_oddPart]

/-- `collatzStopIdx` is invariant under `shiftOne`. -/
@[simp, grind =]
theorem collatzStopIdx_shiftOne (A : (ZMod 2)[X]) :
    collatzStopIdx (shiftOne A) = collatzStopIdx A := by
  by_cases hA : A = 0
  · simp [hA]
  have hshift : shiftOne A ≠ 0 := (shiftOne_ne_zero_iff A).mpr hA
  refine collatzStopIdx_eq_of_eq_one hshift ?_ ?_
  · rw [collatzOddSeq_shiftOne, collatzOddSeq_collatzStopIdx hA, shiftOne_one]
  · intro k hk heq
    rw [collatzOddSeq_shiftOne] at heq
    have h1 := congr_arg shiftOne heq
    rw [shiftOne_shiftOne, shiftOne_one] at h1
    exact collatzOddSeq_ne_one_of_lt_collatzStopIdx hA hk h1

/-- `collatzLength` is invariant under `shiftOne`. -/
@[simp, grind =]
theorem collatzLength_shiftOne (A : (ZMod 2)[X]) :
    collatzLength (shiftOne A) = collatzLength A := by
  by_cases hA : A = 0
  · simp [hA]
  rw [collatzLength_of_ne_zero ((shiftOne_ne_zero_iff A).mpr hA), collatzLength_of_ne_zero hA,
    collatzStopIdx_shiftOne]

/-- Telescoping formula for `collatzStopIdx` at any `k ≤ collatzStopIdx A`. -/
theorem collatzStopIdx_eq_add_of_le {A : (ZMod 2)[X]} (hA : A ≠ 0) {k : ℕ}
    (hk : k ≤ collatzStopIdx A) :
    collatzStopIdx A = k + collatzStopIdx (collatzOddSeq A k) := by
  have hB : collatzOddSeq A k ≠ 0 := collatzOddSeq_ne_zero hA k
  have hs : collatzStopIdx (collatzOddSeq A k) = collatzStopIdx A - k := by
    refine collatzStopIdx_eq_of_eq_one hB ?_ ?_
    · rw [← collatzOddSeq_shift hA k (collatzStopIdx A - k),
        Nat.add_sub_of_le hk, collatzOddSeq_collatzStopIdx hA]
    · intro j hj
      rw [← collatzOddSeq_shift hA k j]
      exact collatzOddSeq_ne_one_of_lt_collatzStopIdx hA (by omega)
  omega

/-- Telescoping formula for `collatzLength` at any `k ≤ collatzStopIdx A`. -/
theorem collatzLength_eq_add_of_le {A : (ZMod 2)[X]} (hA : A ≠ 0) {k : ℕ}
    (hk : k ≤ collatzStopIdx A) :
    collatzLength A = k + collatzLength (collatzOddSeq A k) := by
  rw [collatzLength_of_ne_zero hA, collatzLength_of_ne_zero (collatzOddSeq_ne_zero hA k),
    collatzStopIdx_eq_add_of_le hA hk]
  omega

/-- Telescoping formula for `collatzLength` when `collatzOddSeq A j ≠ 1` for all `j < k`. -/
theorem collatzLength_eq_add_of_forall_ne_one {A : (ZMod 2)[X]} (hA : A ≠ 0) {k : ℕ}
    (hk : ∀ j < k, collatzOddSeq A j ≠ 1) :
    collatzLength A = k + collatzLength (collatzOddSeq A k) :=
  collatzLength_eq_add_of_le hA (le_collatzStopIdx_of_forall_ne_one hA hk)

/-- Telescoping formula for `collatzLength` when `collatzOddSeq A k = B` and earlier odd terms
differ from `1`. -/
theorem collatzLength_eq_add_of_collatzOddSeq_eq {A B : (ZMod 2)[X]} (hA : A ≠ 0) {k : ℕ}
    (hk : ∀ j < k, collatzOddSeq A j ≠ 1) (heq : collatzOddSeq A k = B) :
    collatzLength A = k + collatzLength B := by
  rw [← heq]
  exact collatzLength_eq_add_of_forall_ne_one hA hk

/-- Single-step telescoping formula for `collatzLength` when `oddPart A ≠ 1`. -/
theorem collatzLength_eq_succ_collatzOddStep {A : (ZMod 2)[X]} (hA : A ≠ 0)
    (hodd : oddPart A ≠ 1) :
    collatzLength A = collatzLength (collatzOddStep (oddPart A)) + 1 := by
  have h := collatzLength_eq_add_of_forall_ne_one hA (k := 1) fun j hj => by
    have hj0 : j = 0 := by omega
    subst hj0
    simpa using hodd
  rw [collatzOddSeq_succ, collatzOddSeq_zero] at h
  omega

/-- Single-step telescoping formula for `collatzLength` when `A` is odd and `A ≠ 1`. -/
theorem collatzLength_eq_succ_collatzOddStep_of_isOddPoly {A : (ZMod 2)[X]} (hA : IsOddPoly A)
    (hne : A ≠ 1) :
    collatzLength A = collatzLength (collatzOddStep A) + 1 := by
  have hne' : oddPart A ≠ 1 := by simpa [oddPart_of_isOddPoly hA] using hne
  rw [collatzLength_eq_succ_collatzOddStep hA.ne_zero hne', oddPart_of_isOddPoly hA]

private theorem collatzOddSeq_add_mul_period {A : (ZMod 2)[X]}
    {j p : ℕ} (hp : collatzOddSeq A (j + p) = collatzOddSeq A j) (q : ℕ) :
    collatzOddSeq A (j + p * q) = collatzOddSeq A j := by
  have hstep : collatzOddStep^[p] (collatzOddSeq A j) = collatzOddSeq A j := by
    rw [← collatzOddSeq_add, hp]
  rw [collatzOddSeq_add, Function.iterate_mul]
  exact Function.iterate_fixed hstep q

/-- The odd Collatz sequence terms `A_1, A_3, ..., A_{2m+1}` (`0 ≤ k ≤ collatzStopIdx A`) are
pairwise distinct. -/
theorem collatzOddSeq_injOn_range_collatzLength {A : (ZMod 2)[X]} (hA : A ≠ 0) :
    Set.InjOn (collatzOddSeq A) ↑(Finset.range (collatzLength A)) := by
  intro j hj k hk heq
  rw [Finset.mem_coe, Finset.mem_range, collatzLength_of_ne_zero hA] at hj hk
  by_contra hne
  wlog hjk : j < k generalizing j k
  · exact this hk hj heq.symm (Ne.symm hne) (by omega)
  let p := k - j
  have hp_pos : 0 < p := by omega
  have hper : collatzOddSeq A (j + p) = collatzOddSeq A j := by
    rw [show j + p = k by omega, heq.symm]
  let m := collatzStopIdx A
  have hm_ge : j ≤ m := by omega
  let q := (m - j) / p
  let r := (m - j) % p
  have hr_lt : r < p := Nat.mod_lt (m - j) hp_pos
  have hm_eq : m = (j + p * q) + r := by
    have hdiv := Nat.div_add_mod (m - j) p
    dsimp [q, r]
    omega
  have h1 : collatzOddSeq A (j + r) = 1 := by
    have h : collatzOddSeq A m = 1 := collatzOddSeq_collatzStopIdx hA
    rw [hm_eq, collatzOddSeq_add, collatzOddSeq_add_mul_period hper q,
      ← collatzOddSeq_add] at h
    exact h
  have hjr_lt : j + r < m := by omega
  exact collatzOddSeq_ne_one_of_lt_collatzStopIdx hA hjr_lt h1

/-- For every `A ≠ 0` with `1 ≤ A.natDegree`, `collatzLength A ≤ 2 ^ (A.natDegree - 1)`. -/
theorem collatzLength_le_two_pow_pred {A : (ZMod 2)[X]} (hA : A ≠ 0) (hdeg : 1 ≤ A.natDegree) :
    collatzLength A ≤ 2 ^ (A.natDegree - 1) := by
  have hmaps :
      Set.MapsTo (collatzOddSeq A)
        ↑(Finset.range (collatzLength A))
        ↑((Finset.range (A.natDegree + 1)).biUnion oddPolyDegSet) := by
    intro k _
    rw [Finset.mem_coe, Finset.mem_biUnion]
    refine ⟨(collatzOddSeq A k).natDegree, ?_, ?_⟩
    · rw [Finset.mem_range, ← collatzDeg_two_mul_add_one]
      exact Nat.lt_succ_of_le (collatzDeg_odd_le_natDegree' hA k)
    · rw [mem_oddPolyDegSet_iff]
      exact ⟨rfl, isOddPoly_collatzOddSeq hA k⟩
  have hcard :
      collatzLength A ≤ ((Finset.range (A.natDegree + 1)).biUnion oddPolyDegSet).card := by
    have hinj := collatzOddSeq_injOn_range_collatzLength hA
    have himg := Finset.card_le_card (Finset.image_subset_iff.mpr fun k hk => hmaps hk)
    rwa [Finset.card_image_of_injOn hinj, Finset.card_range] at himg
  have hbound :
      ((Finset.range (A.natDegree + 1)).biUnion oddPolyDegSet).card ≤
        ∑ d ∈ Finset.range (A.natDegree + 1), (oddPolyDegSet d).card :=
    Finset.card_biUnion_le
  have hsum :
      ∑ d ∈ Finset.range (A.natDegree + 1), (oddPolyDegSet d).card = 2 ^ (A.natDegree - 1) :=
    sum_card_oddPolyDegSet hdeg
  exact hcard.trans (hbound.trans hsum.le)

/-- The finite sequence `[A_1, A_3, ..., A_{2m+1}]` of odd Collatz iterates up to `1`. -/
noncomputable def collatzOddPrefix (A : (ZMod 2)[X]) : List (ZMod 2)[X] :=
  List.ofFn fun i : Fin (collatzLength A) => collatzOddSeq A i

/-- The finite sequence `[A_2, A_4, ..., A_{2m+2}]` of even Collatz iterates up to `X ^ 2 + X`. -/
noncomputable def collatzEvenPrefix (A : (ZMod 2)[X]) : List (ZMod 2)[X] :=
  List.ofFn fun i : Fin (collatzLength A) => collatzEvenSeq A (i + 1)

/-- Definitional unfolding lemma for `collatzOddPrefix`. -/
theorem collatzOddPrefix_def (A : (ZMod 2)[X]) :
    collatzOddPrefix A = List.ofFn fun i : Fin (collatzLength A) => collatzOddSeq A i := by
  rfl

/-- Definitional unfolding lemma for `collatzEvenPrefix`. -/
theorem collatzEvenPrefix_def (A : (ZMod 2)[X]) :
    collatzEvenPrefix A = List.ofFn fun i : Fin (collatzLength A) => collatzEvenSeq A (i + 1) := by
  rfl

/-- The length of `collatzOddPrefix A` equals `collatzLength A`. -/
@[simp]
theorem length_collatzOddPrefix (A : (ZMod 2)[X]) :
    (collatzOddPrefix A).length = collatzLength A := by
  simp [collatzOddPrefix_def]

/-- The length of `collatzEvenPrefix A` equals `collatzLength A`. -/
@[simp]
theorem length_collatzEvenPrefix (A : (ZMod 2)[X]) :
    (collatzEvenPrefix A).length = collatzLength A := by
  simp [collatzEvenPrefix_def]

/-- For `A ≠ 0`, `collatzOddPrefix A` has no duplicate polynomials. -/
theorem nodup_collatzOddPrefix {A : (ZMod 2)[X]} (hA : A ≠ 0) :
    (collatzOddPrefix A).Nodup := by
  rw [collatzOddPrefix_def, List.nodup_ofFn]
  intro i j hij
  exact Fin.ext <|
    collatzOddSeq_injOn_range_collatzLength hA (Finset.mem_range.mpr i.isLt)
      (Finset.mem_range.mpr j.isLt) hij

/-- For `A ≠ 0`, `collatzOddPrefix A` starts at `oddPart A`. -/
theorem head_collatzOddPrefix {A : (ZMod 2)[X]} (hA : A ≠ 0) :
    (collatzOddPrefix A).head (by simp [collatzOddPrefix_def, collatzLength_of_ne_zero hA]) =
      oddPart A := by
  rw [List.head_eq_getElem]
  simp only [collatzOddPrefix_def, List.getElem_ofFn, collatzOddSeq_zero]

/-- For `A ≠ 0`, `collatzOddPrefix A` ends at `1`. -/
theorem getLast_collatzOddPrefix {A : (ZMod 2)[X]} (hA : A ≠ 0) :
    (collatzOddPrefix A).getLast (by simp [collatzOddPrefix_def, collatzLength_of_ne_zero hA]) =
      1 := by
  rw [List.getLast_eq_getElem]
  simp only [collatzOddPrefix_def, List.length_ofFn, List.getElem_ofFn,
    collatzLength_of_ne_zero hA, Nat.add_sub_cancel]
  exact collatzOddSeq_collatzStopIdx hA

/-- For `A ≠ 0`, `collatzEvenPrefix A` ends at `X ^ 2 + X`. -/
theorem getLast_collatzEvenPrefix {A : (ZMod 2)[X]} (hA : A ≠ 0) :
    (collatzEvenPrefix A).getLast (by simp [collatzEvenPrefix_def, collatzLength_of_ne_zero hA]) =
      X ^ 2 + X := by
  rw [List.getLast_eq_getElem]
  simp only [collatzEvenPrefix_def, List.length_ofFn, List.getElem_ofFn,
    collatzLength_of_ne_zero hA, Nat.add_sub_cancel]
  exact collatzEvenSeq_eq_X_sq_add_X_of_collatzStopIdx_lt hA (Nat.lt_succ_self _)

/-- The Collatz conjecture for binary polynomials: for every nonzero binary polynomial `A`, there
exists `m ≥ 1` such that `A_{2k} = X * (X + 1)` and `A_{2k+1} = 1` for all `k ≥ m`. -/
def BinaryPolyCollatzConjecture : Prop :=
  ∀ A : (ZMod 2)[X], A ≠ 0 →
    ∃ m : ℕ, 1 ≤ m ∧ ∀ k : ℕ, m ≤ k →
      collatzEvenSeq A k = X * (X + 1) ∧ collatzOddSeq A k = 1

/-- Definitional unfolding lemma for `BinaryPolyCollatzConjecture`. -/
theorem binaryPolyCollatzConjecture_def :
    BinaryPolyCollatzConjecture ↔
      ∀ A : (ZMod 2)[X], A ≠ 0 →
        ∃ m : ℕ, 1 ≤ m ∧ ∀ k : ℕ, m ≤ k →
          collatzEvenSeq A k = X * (X + 1) ∧ collatzOddSeq A k = 1 :=
  Iff.rfl

/-- Proof of the Collatz conjecture for binary polynomials. -/
theorem binaryPolyCollatzConjecture_holds : BinaryPolyCollatzConjecture := by
  intro A hA
  refine ⟨collatzStopIdx A + 1, Nat.le_add_left 1 _, fun k hk => ?_⟩
  refine ⟨?_, collatzOddSeq_eq_one_of_collatzStopIdx_le hA (by omega)⟩
  rw [collatzEvenSeq_eq_one_add_M_of_collatzStopIdx_lt hA (by omega), one_add_M]

end StoppingLengthAndConjecture

end Papers.arxiv_2308_01181
