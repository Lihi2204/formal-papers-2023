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

public import Papers.arxiv_2308_01181.Families

/-!
# Source Discrepancies and Sharp Repairs for Binary Polynomial Collatz Sequences

This module formalizes the mathematical statement discrepancies found in the compiled text of
Gallardo and Rahavandrainy's paper *On Collatz Conjecture for binary polynomials*
(`main.tex`, `arXiv:2308.01181`), together with concrete
counterexamples on `(ZMod 2)[X]` satisfying every standing and local paper assumption and sharp
repaired statements proved under standard Lean axioms.

## Main declarations

* `erratum_collatz0_X`, `erratum_collatz0_one`, `erratum_collatz0_oddPart_eq_one`,
  `erratum_collatz0_M_sq_add_one`, `erratum_collatz0_M`,
  `collatzEvenSeq_collatzStopIdx_ne_X_sq_add_X`, `collatz0_repaired`:
  counterexamples and sharp repair for Theorem `collatz0` and Corollary `casell=0`.
* `erratum_cyclic_one`, `cyclic_repaired`:
  counterexample at `A = 1` and sharp repair for Corollary `cyclic`.
* `erratum_lemmecasM2r_2v`, `lemmecasM2r_2v_repaired`:
  counterexample at `(r, v, u) = (4, 5, 1)` and sharp repairs for Proposition `lemmecasM2r-2v`.
* `erratum_theorempartcase_two`:
  boundary witness at `n = 2` for Section 3.10 Conjectures `proppartcase` and `theorempartcase`.

## Source correspondence

* Section 1, Theorem `collatz0` (`main.tex`, lines 85--90) and
  Section 2, Corollary `casell=0` (`main.tex`, lines 166--181): `erratum_collatz0_X` through
  `collatz0_repaired`.
* Section 2, Corollary `cyclic` (`main.tex`, lines 142--144): `erratum_cyclic_one` and
  `cyclic_repaired`.
* Section 3.3, Proposition `lemmecasM2r-2v` (`main.tex`, lines 202--304):
  `erratum_lemmecasM2r_2v` and `lemmecasM2r_2v_repaired`.
* Section 3.10, Conjectures `proppartcase` and `theorempartcase` (`main.tex`, lines 504--514):
  `erratum_theorempartcase_two`.

## Formalization notes

1. **Theorem `collatz0` and Corollary `casell=0` (`main.tex`, lines 85--90 and 166--181)**:
   The statements assert that for every nonzero binary polynomial `A`, the even and odd prefixes
   have the form `[A_0, ..., A_{2m-2}, X^2 + X]` (or `[A_2, ..., A_{2m-2}, X^2 + X]`) and
   `[A_1, ..., A_{2m-1}, 1]` with `m ≥ 1`, `A_{2m} = X^2 + X`, `A_{2m+1} = 1`, and
   `ℓ_A = m + 1 ≤ 2 ^ (deg A - 1)`. This fails in three ways on genuine nonzero polynomials:
   - At `A = X` (`deg X = 1`), `2 ^ (deg X - 1) = 1`, and at `A = 1` (`deg 1 = 0`), mathematically
     `2 ^ ((0 : ℤ) - 1) = 1 / 2` (or `1` under natural-number truncation), so in both cases no
     `m ≥ 1` satisfies `m + 1 ≤ 2 ^ (deg A - 1)`; moreover `ℓ_1 = 1 > 1 / 2 = 2 ^ ((0 : ℤ) - 1)`.
     More generally, whenever `oddPart A = 1` (as in Section 3's `ℓ_A = 1` cases such as
     `M ^ 2 + 1`), the minimal stopping index is `m = 0`.
   - At `A = M = X^2 + X + 1` (`deg M = 2`), `A_1 = M ≠ 1`, `A_2 = 1 + M^2 = (1 + M)^2 ≠ X^2 + X`,
     `A_3 = 1`, and `A_4 = X^2 + X`, so `m = 1` fails `A_{2m} = X^2 + X` while `m ≥ 2` violates
     `m + 1 ≤ 2 ^ (deg M - 1) = 2`. More generally, whenever `1 ≤ collatzStopIdx A`, the first
     occurrence of `X^2 + X` is `A_{2m+2}` (`collatzEvenSeq A (m + 1)`), not `A_{2m}`.
2. **Corollary `cyclic` (`main.tex`, lines 142--144)**:
   The bound `1 ≤ t ≤ deg A` fails at the nonzero polynomial `A = 1`, which has `deg 1 = 0`.
   Periodicity holds with `t ≥ 1` for all `A ≠ 0` (indeed `t = 1`), and with `1 ≤ t ≤ deg A`
   whenever `1 ≤ deg A`.
3. **Proposition `lemmecasM2r-2v` (`main.tex`, lines 202--304)**:
   For `A = (mGeomSum (2 ^ r - 2 * v)) ^ (2 ^ u)` with `u, v ≥ 1`, `r ≥ 2`, `2 * v < 2 ^ r`, and
   `2 ^ r - 2 * v` not a power of `2`, the stated formula `ℓ_A = 2 ^ u * (2 * v - 1) + 1` fails
   when `2 * v > 2 ^ (r - 1)`. At `(r, v, u) = (4, 5, 1)`, `2 ^ 4 - 2 * 5 = 6` is positive and
   not a power of `2`, yet `ℓ_A = 3 ≠ 19 = 2 ^ 1 * (2 * 5 - 1) + 1`. The formula holds sharply
   under `2 * v ≤ 2 ^ (r - 1)`, and in general equals `2 ^ u * (2 ^ s - (2 ^ r - 2 * v) - 1) + 1`
   where `2 ^ (s - 1) ≤ 2 ^ r - 2 * v < 2 ^ s`.
4. **Section 3.10 Conjectures `proppartcase` and `theorempartcase` (`main.tex`, lines 504--514)**:
   Section 3.10 introduces `{x^n + x + 1 : n ≥ 2}`, while `proppartcase` and `theorempartcase`
   define `s` as the greatest integer such that `n - 2 ^ (s + 1) ≥ 1`. At `n = 2`, no `s : ℕ`
   satisfies `2 - 2 ^ (s + 1) ≥ 1`, and over `ℤ` the greatest such integer is `s = -1`, giving
   `2 ^ (-1) + 1 = 3 / 2 ≠ 2 = ℓ_{X^2+X+1}`. Restricting `s : ℕ` places `proppartcase` and
   `theorempartcase` on `n ≥ 3`, while `n = 2` holds unconditionally
   (`trinomial_two_collatzLength`).
-/

public section

namespace Papers.arxiv_2308_01181

open Polynomial

section Collatz0AndCasellZero

/-! ### Discrepancy 1: Theorem `collatz0` and Corollary `casell=0` -/

private theorem natDegree_X_sq_add_X : (X ^ 2 + X : (ZMod 2)[X]).natDegree = 2 := by
  rw [← one_add_M_eq_X_sq_add_X, natDegree_one_add_M]

private theorem eval_zero_X_sq_add_X : (X ^ 2 + X : (ZMod 2)[X]).eval 0 = 0 := by
  simp

/-- The odd part of `X` in `(ZMod 2)[X]` is `1`. -/
theorem oddPart_X : oddPart (X : (ZMod 2)[X]) = 1 := by
  simpa using oddPart_X_pow_mul_X_add_one_pow 1 0

/-- The minimal stopping index of `X` is `0`. -/
theorem collatzStopIdx_X : collatzStopIdx (X : (ZMod 2)[X]) = 0 := by
  rw [← collatzStopIdx_oddPart, oddPart_X, collatzStopIdx_one]

/-- The stopping length of `X` is `1`. -/
theorem collatzLength_X : collatzLength (X : (ZMod 2)[X]) = 1 := by
  rw [collatzLength_of_ne_zero X_ne_zero, collatzStopIdx_X]

/-- Counterexample to Theorem `collatz0` and Corollary `casell=0` at `A = X`:
`X` is nonzero with `collatzStopIdx X = 0` and `collatzLength X = 1`, yet no integer `m ≥ 1`
satisfies `m + 1 ≤ 2 ^ (X.natDegree - 1)`. -/
theorem erratum_collatz0_X :
    (X : (ZMod 2)[X]) ≠ 0 ∧
    collatzStopIdx (X : (ZMod 2)[X]) = 0 ∧
    collatzLength (X : (ZMod 2)[X]) = 1 ∧
    ¬ ∃ m : ℕ, 1 ≤ m ∧ m + 1 ≤ 2 ^ ((X : (ZMod 2)[X]).natDegree - 1) := by
  refine ⟨X_ne_zero, collatzStopIdx_X, collatzLength_X, ?_⟩
  rintro ⟨m, hm1, hm2⟩
  rw [natDegree_X, Nat.sub_self, pow_zero] at hm2
  omega

/-- Counterexample to Theorem `collatz0` and Corollary `casell=0` at `A = 1`:
`1` is nonzero with `collatzStopIdx 1 = 0` and `collatzLength 1 = 1`, violating both `m ≥ 1`
and the mathematical bound `ℓ_1 ≤ 2 ^ (deg 1 - 1) = 1 / 2` over `ℚ` (since `(deg 1 : ℤ) - 1 = -1`).
Even under truncated natural-number subtraction, no integer `m ≥ 1` satisfies
`m + 1 ≤ 2 ^ ((1 : (ZMod 2)[X]).natDegree - 1)`. -/
theorem erratum_collatz0_one :
    (1 : (ZMod 2)[X]) ≠ 0 ∧
    collatzStopIdx (1 : (ZMod 2)[X]) = 0 ∧
    collatzLength (1 : (ZMod 2)[X]) = 1 ∧
    (2 : ℚ) ^ (((1 : (ZMod 2)[X]).natDegree : ℤ) - 1) <
      (collatzLength (1 : (ZMod 2)[X]) : ℚ) ∧
    ¬ ∃ m : ℕ, 1 ≤ m ∧ m + 1 ≤ 2 ^ ((1 : (ZMod 2)[X]).natDegree - 1) := by
  refine ⟨one_ne_zero, collatzStopIdx_one, collatzLength_one, ?_, ?_⟩
  · rw [natDegree_one, collatzLength_one]
    norm_num
  · rintro ⟨m, hm1, hm2⟩
    rw [natDegree_one, Nat.zero_sub, pow_zero] at hm2
    omega

/-- For every nonzero `A` with `oddPart A = 1` (for example `A = M ^ 2 + 1`), the minimal
stopping index is `0` and `collatzLength A = 1`, conflicting with `ℓ_A = m + 1` for `m ≥ 1`. -/
theorem erratum_collatz0_oddPart_eq_one {A : (ZMod 2)[X]} (hA : A ≠ 0) (hodd : oddPart A = 1) :
    collatzStopIdx A = 0 ∧ collatzLength A = 1 := by
  have hstop : collatzStopIdx A = 0 := by
    rw [← collatzStopIdx_oddPart, hodd, collatzStopIdx_one]
  exact ⟨hstop, by rw [collatzLength_of_ne_zero hA, hstop]⟩

/-- Concrete degree-`4` witness where `oddPart A = 1`: `M ^ 2 + 1` (Proposition `partcase1` at
`r = 1`, `j = 0`) has `collatzStopIdx (M ^ 2 + 1) = 0` and `collatzLength (M ^ 2 + 1) = 1`,
showing `m = 0` occurs at higher degrees whenever `oddPart A = 1`. -/
theorem erratum_collatz0_M_sq_add_one :
    M ^ 2 + 1 ≠ 0 ∧
    (M ^ 2 + 1).natDegree = 4 ∧
    oddPart (M ^ 2 + 1) = 1 ∧
    collatzStopIdx (M ^ 2 + 1) = 0 ∧
    collatzLength (M ^ 2 + 1) = 1 := by
  have hne : M ^ 2 + 1 ≠ 0 := by
    rw [add_comm]
    exact one_add_M_pow_ne_zero (by decide : 1 ≤ 2)
  have hdeg : (M ^ 2 + 1).natDegree = 4 := by
    rw [add_comm, natDegree_one_add_M_pow (by decide : 1 ≤ 2)]
  have hodd : oddPart (M ^ 2 + 1) = 1 := by
    have hsq : M ^ 2 + 1 = (1 + M) ^ 2 := by rw [add_pow_two, one_pow, add_comm]
    rw [hsq, oddPart_one_add_M_pow]
  exact ⟨hne, hdeg, hodd, erratum_collatz0_oddPart_eq_one hne hodd⟩

/-- The initial odd Collatz iterate of `M` is `M`. -/
theorem collatzOddSeq_M_zero : collatzOddSeq M 0 = M := by
  rw [collatzOddSeq_zero, oddPart_M]

/-- The first even Collatz iterate `A_2` of `M` is `(1 + M) ^ 2 = 1 + M ^ 2`. -/
theorem collatzEvenSeq_M_one : collatzEvenSeq M 1 = (1 + M) ^ 2 := by
  rw [collatzEvenSeq_succ, collatzOddSeq_M_zero, ← pow_two, add_pow_two, one_pow]

/-- The second odd Collatz iterate `A_3` of `M` is `1`. -/
theorem collatzOddSeq_M_one : collatzOddSeq M 1 = 1 := by
  have hsq : 1 + M ^ 2 = (1 + M) ^ 2 := by rw [add_pow_two, one_pow]
  rw [collatzOddSeq_succ, collatzOddSeq_M_zero, collatzOddStep_def, ← pow_two, hsq,
    oddPart_one_add_M_pow]

/-- The minimal stopping index of `M` is `1`. -/
theorem collatzStopIdx_M : collatzStopIdx M = 1 := by
  refine collatzStopIdx_eq_of_eq_one M_ne_zero collatzOddSeq_M_one fun k hk => ?_
  have hk0 : k = 0 := by omega
  subst hk0
  rw [collatzOddSeq_M_zero]
  intro h1
  have hdeg := congr_arg Polynomial.natDegree h1
  rw [natDegree_M, natDegree_one] at hdeg
  omega

/-- The stopping length of `M` is `2`. -/
theorem collatzLength_M : collatzLength M = 2 := by
  rw [collatzLength_of_ne_zero M_ne_zero, collatzStopIdx_M]

/-- The second even Collatz iterate `A_4` of `M` is `X ^ 2 + X`. -/
theorem collatzEvenSeq_M_two : collatzEvenSeq M 2 = X ^ 2 + X := by
  rw [collatzEvenSeq_succ, collatzOddSeq_M_one, mul_one, one_add_M_eq_X_sq_add_X]

/-- Counterexample to Theorem `collatz0` and Corollary `casell=0` at `A = M`:
`M` is nonzero with `M.natDegree = 2`, `collatzStopIdx M = 1`, `collatzLength M = 2`,
`collatzEvenSeq M 1 = (1 + M) ^ 2 ≠ X ^ 2 + X`, and `collatzEvenSeq M 2 = X ^ 2 + X`.
Consequently, no `m : ℕ` (whether `1 ≤ m` or `m = 0`) simultaneously satisfies
`collatzEvenSeq M m = X ^ 2 + X`, `collatzOddSeq M m = 1`, and `m + 1 ≤ 2 ^ (M.natDegree - 1)`. -/
theorem erratum_collatz0_M :
    M ≠ 0 ∧
    collatzStopIdx M = 1 ∧
    collatzLength M = 2 ∧
    collatzEvenSeq M 1 = (1 + M) ^ 2 ∧
    collatzEvenSeq M 2 = X ^ 2 + X ∧
    ¬ ∃ m : ℕ, collatzEvenSeq M m = X ^ 2 + X ∧ collatzOddSeq M m = 1 ∧
      m + 1 ≤ 2 ^ (M.natDegree - 1) := by
  refine ⟨M_ne_zero, collatzStopIdx_M, collatzLength_M, collatzEvenSeq_M_one,
    collatzEvenSeq_M_two, ?_⟩
  rintro ⟨m, hm_even, _, hm_bound⟩
  rw [natDegree_M] at hm_bound
  rcases m with _ | _ | m
  · rw [collatzEvenSeq_zero] at hm_even
    have hev := congr_arg (Polynomial.eval (0 : ZMod 2)) hm_even
    rw [eval_zero_M, eval_zero_X_sq_add_X] at hev
    exact one_ne_zero hev
  · rw [collatzEvenSeq_M_one, add_pow_two, one_pow] at hm_even
    have hdeg := congr_arg Polynomial.natDegree hm_even
    rw [natDegree_one_add_M_pow (by omega : 1 ≤ 2), natDegree_X_sq_add_X] at hdeg
    omega
  · omega

/-- Structural explanation for `A_{2m}` in Corollary `casell=0`: whenever `A ≠ 0` and
`1 ≤ collatzStopIdx A`, the even iterate `A_{2m} = collatzEvenSeq A (collatzStopIdx A)` has
degree at least `4`, hence differs from `X ^ 2 + X`. The first even iterate equal to
`X ^ 2 + X` is `A_{2m+2} = collatzEvenSeq A (collatzStopIdx A + 1)`. -/
theorem collatzEvenSeq_collatzStopIdx_ne_X_sq_add_X {A : (ZMod 2)[X]} (hA : A ≠ 0)
    (hm : 1 ≤ collatzStopIdx A) :
    collatzEvenSeq A (collatzStopIdx A) ≠ X ^ 2 + X := by
  let k := collatzStopIdx A - 1
  have hk_eq : collatzStopIdx A = k + 1 := by omega
  have hk_lt : k < collatzStopIdx A := by omega
  let S := collatzOddSeq A k
  have hS_odd : IsOddPoly S := isOddPoly_collatzOddSeq hA k
  have hS_ne1 : S ≠ 1 := collatzOddSeq_ne_one_of_lt_collatzStopIdx hA hk_lt
  have hS_deg2 : 2 ≤ S.natDegree := by
    by_contra hlt
    have hle : S.natDegree ≤ 1 := by omega
    rcases Nat.eq_zero_or_pos S.natDegree with h0 | h1
    · have hmem : S ∈ oddPolyDegSet 0 := mem_oddPolyDegSet_iff.mpr ⟨h0, hS_odd⟩
      rw [oddPolyDegSet_zero, Finset.mem_singleton] at hmem
      exact hS_ne1 hmem
    · have hdeg1 : S.natDegree = 1 := by omega
      have hmem : S ∈ oddPolyDegSet 1 := mem_oddPolyDegSet_iff.mpr ⟨hdeg1, hS_odd⟩
      rw [oddPolyDegSet_one] at hmem
      exact Finset.notMem_empty S hmem
  intro heq
  rw [hk_eq, collatzEvenSeq_succ] at heq
  have hdeg := congr_arg Polynomial.natDegree heq
  rw [natDegree_one_add_M_mul hS_odd.ne_zero, natDegree_X_sq_add_X] at hdeg
  omega

/-- For `A ≠ 0`, `collatzOddPrefix A` is nonempty. -/
theorem collatzOddPrefix_ne_nil {A : (ZMod 2)[X]} (hA : A ≠ 0) :
    collatzOddPrefix A ≠ [] := by
  intro hnil
  have hlen := length_collatzOddPrefix A
  rw [hnil, List.length_nil] at hlen
  have hpos := collatzLength_pos hA
  omega

/-- For `A ≠ 0`, `collatzEvenPrefix A` is nonempty. -/
theorem collatzEvenPrefix_ne_nil {A : (ZMod 2)[X]} (hA : A ≠ 0) :
    collatzEvenPrefix A ≠ [] := by
  intro hnil
  have hlen := length_collatzEvenPrefix A
  rw [hnil, List.length_nil] at hlen
  have hpos := collatzLength_pos hA
  omega

/-- Sharp repair of Theorem `collatz0` and Corollary `casell=0` (`main.tex`, lines 85--90 and
166--181): for every nonzero binary polynomial `A`, taking `m := collatzStopIdx A ≥ 0` (with
`1 ≤ m ↔ oddPart A ≠ 1`):
- `collatzOddPrefix A = [A_1, ..., A_{2m+1}]` has length `m + 1`, no duplicates, starts at
  `oddPart A`, and ends at `1`;
- `collatzEvenPrefix A = [A_2, ..., A_{2m+2}]` has length `m + 1` and ends at `X ^ 2 + X`;
- `A_{2k+1} ≠ 1` for `k < m`, `A_{2k+1} = 1` for `k ≥ m`, and `A_{2k} = X ^ 2 + X` for
  `k ≥ m + 1`;
- `collatzLength A = m + 1`, and whenever `1 ≤ A.natDegree`,
  `collatzLength A ≤ 2 ^ (A.natDegree - 1)`. -/
theorem collatz0_repaired {A : (ZMod 2)[X]} (hA : A ≠ 0) :
    let m := collatzStopIdx A
    (1 ≤ m ↔ oddPart A ≠ 1) ∧
    (collatzOddPrefix A).Nodup ∧
    (collatzOddPrefix A).length = m + 1 ∧
    (collatzEvenPrefix A).length = m + 1 ∧
    (collatzOddPrefix A).head (collatzOddPrefix_ne_nil hA) = oddPart A ∧
    (collatzOddPrefix A).getLast (collatzOddPrefix_ne_nil hA) = 1 ∧
    (collatzEvenPrefix A).getLast (collatzEvenPrefix_ne_nil hA) = X ^ 2 + X ∧
    (∀ k < m, collatzOddSeq A k ≠ 1) ∧
    (∀ k ≥ m, collatzOddSeq A k = 1) ∧
    (∀ k ≥ m + 1, collatzEvenSeq A k = X ^ 2 + X) ∧
    collatzLength A = m + 1 ∧
    (1 ≤ A.natDegree → collatzLength A ≤ 2 ^ (A.natDegree - 1)) := by
  have hm_iff : 1 ≤ collatzStopIdx A ↔ oddPart A ≠ 1 := by
    constructor
    · intro hm hodd
      have h0 : collatzStopIdx A = 0 := (erratum_collatz0_oddPart_eq_one hA hodd).1
      omega
    · intro hne
      by_contra hlt
      have hm0 : collatzStopIdx A = 0 := by omega
      have h1 : collatzOddSeq A 0 = 1 := hm0 ▸ collatzOddSeq_collatzStopIdx hA
      rw [collatzOddSeq_zero] at h1
      exact hne h1
  refine ⟨hm_iff, nodup_collatzOddPrefix hA, ?_, ?_, head_collatzOddPrefix hA,
    getLast_collatzOddPrefix hA, getLast_collatzEvenPrefix hA,
    fun k hk => collatzOddSeq_ne_one_of_lt_collatzStopIdx hA hk,
    fun k hk => collatzOddSeq_eq_one_of_collatzStopIdx_le hA hk,
    fun k hk => collatzEvenSeq_eq_X_sq_add_X_of_collatzStopIdx_lt hA hk,
    collatzLength_of_ne_zero hA, fun hdeg => collatzLength_le_two_pow_pred hA hdeg⟩
  · rw [length_collatzOddPrefix, collatzLength_of_ne_zero hA]
  · rw [length_collatzEvenPrefix, collatzLength_of_ne_zero hA]

end Collatz0AndCasellZero

section CyclicCorollary

/-! ### Discrepancy 2: Corollary `cyclic` -/

/-- Counterexample to Corollary `cyclic` (`main.tex`, lines 142--144) at `A = 1`:
`(1 : (ZMod 2)[X])` is nonzero, yet has degree `0`, so no `t : ℕ` satisfies
`1 ≤ t ∧ t ≤ (1 : (ZMod 2)[X]).natDegree`. In fact, `t = 1` witnesses periodicity for every
`m ≥ 1`. -/
theorem erratum_cyclic_one :
    (1 : (ZMod 2)[X]) ≠ 0 ∧
    (¬ ∃ m t : ℕ, 1 ≤ m ∧ 1 ≤ t ∧ t ≤ (1 : (ZMod 2)[X]).natDegree ∧
      collatzEvenSeq 1 (m + t) = collatzEvenSeq 1 m ∧
      collatzOddSeq 1 (m + t) = collatzOddSeq 1 m) ∧
    (∀ m : ℕ, 1 ≤ m →
      collatzEvenSeq 1 (m + 1) = collatzEvenSeq 1 m ∧
      collatzOddSeq 1 (m + 1) = collatzOddSeq 1 m) := by
  refine ⟨one_ne_zero, ?_, ?_⟩
  · rintro ⟨_, t, _, ht1, htle, _⟩
    rw [natDegree_one] at htle
    omega
  · intro m hm
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    refine ⟨?_, ?_⟩
    · rw [collatzEvenSeq_one_succ, collatzEvenSeq_one_succ]
    · rw [collatzOddSeq_one, collatzOddSeq_one]

/-- Sharp repair of Corollary `cyclic` (`main.tex`, lines 142--144):
1. For every `A ≠ 0`, eventual periodicity holds with `t = 1` and also with some `1 ≤ t` bounded
   by `(oddPolyDegSet p₁).card`.
2. Under the additional hypothesis `1 ≤ A.natDegree`, eventual periodicity holds with
   `1 ≤ t ≤ A.natDegree`. -/
theorem cyclic_repaired {A : (ZMod 2)[X]} (hA : A ≠ 0) :
    (∃ m ≥ 1,
      collatzEvenSeq A (m + 1) = collatzEvenSeq A m ∧
      collatzOddSeq A (m + 1) = collatzOddSeq A m) ∧
    (∃ m ≥ 1, ∃ p₁ : ℕ, ∃ t ≥ 1, t ≤ (oddPolyDegSet p₁).card ∧
      collatzEvenSeq A (m + t) = collatzEvenSeq A m ∧
      collatzOddSeq A (m + t) = collatzOddSeq A m) ∧
    (1 ≤ A.natDegree →
      ∃ m ≥ 1, ∃ t : ℕ, 1 ≤ t ∧ t ≤ A.natDegree ∧
        collatzEvenSeq A (m + t) = collatzEvenSeq A m ∧
        collatzOddSeq A (m + t) = collatzOddSeq A m) := by
  refine ⟨?_, ?_, exists_collatzSeq_periodic_le_natDegree hA⟩
  · obtain ⟨m, hm, hstat⟩ := exists_collatzOddSeq_eq_one_stationary hA
    exact ⟨m, hm, (hstat (m + 1) (by omega)).2.trans (hstat m le_rfl).2.symm,
      (hstat (m + 1) (by omega)).1.trans (hstat m le_rfl).1.symm⟩
  · obtain ⟨m, hm, p₁, t, ht1, htle, _, heven, hodd⟩ := exists_collatzSeq_periodic hA
    exact ⟨m, hm, p₁, t, ht1, htle, heven, hodd⟩

end CyclicCorollary

section LemmecasM2r2v

/-! ### Discrepancy 3: Proposition `lemmecasM2r-2v` -/

/-- Counterexample to Proposition `lemmecasM2r-2v` (`main.tex`, lines 202--304) at
`(r, v, u) = (4, 5, 1)`: all standing and local hypotheses hold (`1 ≤ u`, `1 ≤ v`, `2 ≤ r`,
`2 * v < 2 ^ r`, and `2 ^ r - 2 * v = 6` is not a power of `2`), yet
`collatzLength ((mGeomSum 6) ^ 2) = 3 ≠ 19 = 2 ^ 1 * (2 * 5 - 1) + 1`. -/
theorem erratum_lemmecasM2r_2v :
    let r := 4
    let v := 5
    let u := 1
    1 ≤ u ∧ 1 ≤ v ∧ 2 ≤ r ∧ 2 * v < 2 ^ r ∧
      (∀ k : ℕ, 2 ^ r - 2 * v ≠ 2 ^ k) ∧
      collatzLength ((mGeomSum (2 ^ r - 2 * v)) ^ (2 ^ u)) = 3 ∧
      collatzLength ((mGeomSum (2 ^ r - 2 * v)) ^ (2 ^ u)) ≠ 2 ^ u * (2 * v - 1) + 1 := by
  refine ⟨by decide, by decide, by decide, by decide, ?_, ?_, ?_⟩
  · intro k hk
    rcases k with _ | _ | _ | k
    · exact absurd hk (by decide)
    · exact absurd hk (by decide)
    · exact absurd hk (by decide)
    · have hpow : 2 ^ 3 ≤ 2 ^ (k + 3) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
  · have hlen := family3_even_collatzLength_general (r := 4) (u := 1) (v := 5) (s := 3)
      (by decide) (by decide) (by decide) (by decide)
    rw [hlen]
    decide
  · have hlen := family3_even_collatzLength_general (r := 4) (u := 1) (v := 5) (s := 3)
      (by decide) (by decide) (by decide) (by decide)
    rw [hlen]
    decide

private theorem lt_two_pow_self (n : ℕ) : n < 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ']
    omega

private theorem exists_two_pow_interval {n : ℕ} (hn : 1 ≤ n) :
    ∃ s : ℕ, 1 ≤ s ∧ 2 ^ (s - 1) ≤ n ∧ n < 2 ^ s := by
  classical
  have hex : ∃ s : ℕ, n < 2 ^ s := ⟨n, lt_two_pow_self n⟩
  let s := Nat.find hex
  have hs_spec : n < 2 ^ s := Nat.find_spec hex
  have hs_pos : 1 ≤ s := by
    by_contra hlt
    have hs0 : s = 0 := by omega
    rw [hs0, pow_zero] at hs_spec
    omega
  have hs_lo : 2 ^ (s - 1) ≤ n := by
    by_contra hlt
    have hmin : n < 2 ^ (s - 1) := by omega
    exact Nat.find_min hex (by omega : s - 1 < s) hmin
  exact ⟨s, hs_pos, hs_lo, hs_spec⟩

/-- Sharp repairs of Proposition `lemmecasM2r-2v` (`main.tex`, lines 225--304):
1. Under the missing bound `2 * v ≤ 2 ^ (r - 1)` (with `1 ≤ v`, `2 ≤ r`), the paper's formula
   `collatzLength ((mGeomSum (2 ^ r - 2 * v)) ^ (2 ^ u)) = 2 ^ u * (2 * v - 1) + 1` holds.
2. For arbitrary `1 ≤ 2 * v < 2 ^ r`, there exists `s ≥ 1` with
   `2 ^ (s - 1) ≤ 2 ^ r - 2 * v < 2 ^ s` (uniquely determined), and
   `collatzLength ((mGeomSum (2 ^ r - 2 * v)) ^ (2 ^ u))` equals
   `2 ^ u * (2 ^ s - (2 ^ r - 2 * v) - 1) + 1`. -/
theorem lemmecasM2r_2v_repaired :
    (∀ {r u v : ℕ}, 1 ≤ v → 2 ≤ r → 2 * v ≤ 2 ^ (r - 1) →
      collatzLength ((mGeomSum (2 ^ r - 2 * v)) ^ (2 ^ u)) = 2 ^ u * (2 * v - 1) + 1) ∧
    (∀ {r u v : ℕ}, 2 * v < 2 ^ r →
      ∃ s : ℕ, 1 ≤ s ∧ 2 ^ (s - 1) ≤ 2 ^ r - 2 * v ∧ 2 ^ r - 2 * v < 2 ^ s ∧
        collatzLength ((mGeomSum (2 ^ r - 2 * v)) ^ (2 ^ u)) =
          2 ^ u * (2 ^ s - (2 ^ r - 2 * v) - 1) + 1) := by
  refine ⟨fun hv hr hbound => family3_even_collatzLength hv hr hbound, ?_⟩
  intro r u v hlt
  obtain ⟨s, hs, hlo, hhi⟩ := exists_two_pow_interval (by omega : 1 ≤ 2 ^ r - 2 * v)
  exact ⟨s, hs, hlo, hhi, family3_even_collatzLength_general hlt hs hlo hhi⟩

end LemmecasM2r2v

section Section310Boundary

/-! ### Discrepancy 4: Section 3.10 `n = 2` boundary for `proppartcase` and `theorempartcase` -/

/-- Boundary witness at `n = 2` for Section 3.10 Conjectures `proppartcase` and
`theorempartcase` (`main.tex`, lines 504--514):
1. `X ^ 2 + X + 1 = M ≠ 0` has `collatzLength (X ^ 2 + X + 1) = 2`.
2. No `s : ℕ` satisfies `2 - 2 ^ (s + 1) ≥ 1` (i.e. `2 ^ (s + 1) < 2`), restricting the
   natural-number index `s : ℕ` to `n ≥ 3`.
3. Over `s : ℤ`, the greatest integer satisfying `(1 : ℚ) ≤ 2 - (2 : ℚ) ^ (s + 1)` is `s = -1`,
   where `(2 : ℚ) ^ (-1 : ℤ) + 1 = 3 / 2 ≠ 2 = collatzLength (X ^ 2 + X + 1)`. -/
theorem erratum_theorempartcase_two :
    (X ^ 2 + X + 1 : (ZMod 2)[X]) ≠ 0 ∧
    collatzLength (X ^ 2 + X + 1) = 2 ∧
    (¬ ∃ s : ℕ, 2 ^ (s + 1) < 2) ∧
    (∀ s : ℤ, (1 : ℚ) ≤ 2 - (2 : ℚ) ^ (s + 1) ↔ s ≤ -1) ∧
    (2 : ℚ) ^ (-1 : ℤ) + 1 ≠ (collatzLength (X ^ 2 + X + 1) : ℚ) := by
  have hM : (X ^ 2 + X + 1 : (ZMod 2)[X]) = M := M_def.symm
  have hlen : collatzLength (X ^ 2 + X + 1) = 2 := by rw [hM, collatzLength_M]
  refine ⟨by rw [hM]; exact M_ne_zero, hlen, ?_, ?_, ?_⟩
  · rintro ⟨s, hs⟩
    have hpow : 2 ^ 1 ≤ 2 ^ (s + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  · intro s
    constructor
    · intro hs
      by_contra hlt
      have h1 : (2 : ℚ) ≤ (2 : ℚ) ^ (s + 1) := by
        simpa using zpow_le_zpow_right₀ (by norm_num : (1 : ℚ) ≤ 2) (by omega : (1 : ℤ) ≤ s + 1)
      rw [le_sub_iff_add_le] at hs
      have hbad : (1 : ℚ) + 2 ≤ 2 := le_trans (add_le_add le_rfl h1) hs
      norm_num at hbad
    · intro hs
      have h0 : (2 : ℚ) ^ (s + 1) ≤ 1 := by
        simpa using zpow_le_zpow_right₀ (by norm_num : (1 : ℚ) ≤ 2) (by omega : s + 1 ≤ 0)
      rw [le_sub_iff_add_le]
      calc (1 : ℚ) + (2 : ℚ) ^ (s + 1) ≤ 1 + 1 := add_le_add le_rfl h0
        _ = 2 := by norm_num
  · rw [hlen]
    norm_num

end Section310Boundary

end Papers.arxiv_2308_01181
