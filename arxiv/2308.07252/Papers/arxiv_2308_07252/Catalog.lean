module

/- Source paper attribution (adapted work):
   Katie Anders, Madeline Locus Dawsey, Bruce Reznick, and Simone Sisneros-Thiry,
   "Representations of integers as quotients of sums of distinct powers of three",
   arXiv:2308.07252v1 (2023-08-14), https://arxiv.org/abs/2308.07252v1.
   Copyright © 2023 Katie Anders, Madeline Locus Dawsey, Bruce Reznick, Simone Sisneros-Thiry.
   Licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode) without warranties (Section 5).
   This Lean 4 formalization is an AI-generated adapted work derived from the source preprint.
   The authors and licensors do not endorse this formalization (no endorsement is implied). -/

public import Papers.arxiv_2308_07252.LocalRepresentations
public import Papers.arxiv_2308_07252.ThreePowSubTwo

/-!
# Catalog of Knowledge (`m ≤ 364`), Case Study `181`, and Minimality of `529, 592, 601, 616`

Formalization of Section 4 (*Catalog of knowledge*) and the Section 1
minimality assertion for the first four feasible non-representable integers `529, 592, 601, 616`
of Katie Anders, Madeline Locus Dawsey, Bruce Reznick, and Simone Sisneros-Thiry,
*Representations of integers as quotients of sums of distinct powers of three*
(`arXiv:2308.07252v1`, https://arxiv.org/abs/2308.07252v1).

For `m = 181`, the transducer digraph `D_{181}` has `10` active vertices
`{0, 1, 3, 10, 30, 60, 80, 87, 89, 90}` and a `12`-vertex forward-closed trap
`{2, 7, 20, 22, 23, 29, 61, 67, 68, 70, 83, 88}` excluding `0`. Every indecomposable
representation corresponds to looping `j ≥ 0` times at `90 → 90` with polynomial quotient
`X ^ 5 - X ^ 4 + X ^ 3 - X ^ 2 + 1`, so all representations of `181` are universal. Combining
this with `HasOnlyUniversalReps` on the special families and `100`, certified indecomposable
universal and local witnesses, and sliding-window non-universality certificates classifies all
`104` feasible integers `m ≡ 1 (mod 3)` up to `364 = ⌊3/2 · 3^5⌋`, and establishes that
`{529, 592, 601, 616}` are the exact feasible non-representable integers `m ≡ 1 (mod 3)` up
to `616`.

## Main declarations

- **Full classification of `m = 181`**:
  - `Papers.arxiv_2308_07252.oneEightyOneTrace`,
    `Papers.arxiv_2308_07252.oneEightyOneTrace_def`,
    `Papers.arxiv_2308_07252.oneEightyOne_dead_closed`: trace family and forward-closed
    `12`-vertex trap
    avoiding `0` in `D_{181}`.
  - `Papers.arxiv_2308_07252.isIndecomposableRep_oneEightyOne_iff`,
    `Papers.arxiv_2308_07252.oneEightyOne_onlyUniversal`: classification of indecomposable
    representations and
    universality of all representations of `181`.
- **Feasible sets and Section 4 catalog**:
  - `Papers.arxiv_2308_07252.catalogFeasibleList`,
    `Papers.arxiv_2308_07252.catalogFeasibleList_def`,
    `Papers.arxiv_2308_07252.mem_catalogFeasibleList_iff`.
  - `Papers.arxiv_2308_07252.catalog_universalStars`,
    `Papers.arxiv_2308_07252.catalog_noUniversal`,
    `Papers.arxiv_2308_07252.catalog_localStars`, `Papers.arxiv_2308_07252.catalog_onlyLocal`,
    `Papers.arxiv_2308_07252.catalog_noLocal`, `Papers.arxiv_2308_07252.catalog_289_universal`,
    `Papers.arxiv_2308_07252.catalog_of_knowledge`.
- **Minimality of `529, 592, 601, 616`**:
  - `Papers.arxiv_2308_07252.smallest_nonRepresentable_le_616`.

## Source correspondence

- `arXiv:2308.07252v1`:
  - Section 4: `Papers.arxiv_2308_07252.oneEightyOne_onlyUniversal`,
    `Papers.arxiv_2308_07252.mem_catalogFeasibleList_iff`,
    `Papers.arxiv_2308_07252.catalog_universalStars`,
    `Papers.arxiv_2308_07252.catalog_noUniversal`, `Papers.arxiv_2308_07252.catalog_localStars`,
    `Papers.arxiv_2308_07252.catalog_onlyLocal`, `Papers.arxiv_2308_07252.catalog_noLocal`,
    `Papers.arxiv_2308_07252.catalog_289_universal`,
    `Papers.arxiv_2308_07252.catalog_of_knowledge`.
  - Section 1: `Papers.arxiv_2308_07252.smallest_nonRepresentable_le_616`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2308_07252

open Polynomial

/-! ### Bit-Code Trace Decoding and List Polynomial Multiplication Checkers -/

section CertificateHelpers

private def traceOfCodes (len pCode qCode : ℕ) : List (Bool × Bool) :=
  (List.range len).map fun i ↦ (pCode.testBit i, qCode.testBit i)

private lemma map_fst_traceOfCodes (len pCode qCode : ℕ) :
    (traceOfCodes len pCode qCode).map Prod.fst = (List.range len).map pCode.testBit := by
  simp [traceOfCodes, Function.comp_def]

private lemma map_snd_traceOfCodes (len pCode qCode : ℕ) :
    (traceOfCodes len pCode qCode).map Prod.snd = (List.range len).map qCode.testBit := by
  simp [traceOfCodes, Function.comp_def]

private lemma bitsCode_map_testBit (n len : ℕ) (hn : n < 2 ^ len) :
    bitsCode ((List.range len).map n.testBit) = n := by
  induction len generalizing n with
  | zero =>
    rw [pow_zero] at hn
    have hn0 : n = 0 := by omega
    subst hn0
    simp
  | succ len ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, bitsCode_cons]
    have hdiv : n / 2 < 2 ^ len := by rw [pow_succ'] at hn; omega
    have hmap : ((List.range len).map (n.testBit ∘ Nat.succ)) =
        (List.range len).map (n / 2).testBit :=
      List.map_congr_left fun k _ ↦ by simp [Nat.testBit_add_one]
    rw [hmap, ih (n / 2) hdiv, Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one n with hm | hm <;> simp [hm] <;> omega

private def boolBitsToInts (bs : List Bool) : List ℤ :=
  bs.map fun b ↦ if b then 1 else 0

private noncomputable def coeffsToPoly : List ℤ → ℤ[X]
  | [] => 0
  | c :: cs => C c + X * coeffsToPoly cs

@[simp]
private lemma coeffsToPoly_nil : coeffsToPoly [] = 0 := rfl

@[simp]
private lemma coeffsToPoly_cons (c : ℤ) (cs : List ℤ) :
    coeffsToPoly (c :: cs) = C c + X * coeffsToPoly cs := rfl

private lemma coeffsToPoly_boolBitsToInts (bs : List Bool) :
    coeffsToPoly (boolBitsToInts bs) = bitsToPoly bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [boolBitsToInts, List.map_cons, coeffsToPoly_cons, bitsToPoly_cons]
    rw [← ih, boolBitsToInts]

private def polyAddCoeffs : List ℤ → List ℤ → List ℤ
  | [] => fun ys ↦ ys
  | x :: xs => fun
    | [] => x :: xs
    | y :: ys => (x + y) :: polyAddCoeffs xs ys

private lemma coeffsToPoly_polyAddCoeffs (xs ys : List ℤ) :
    coeffsToPoly (polyAddCoeffs xs ys) = coeffsToPoly xs + coeffsToPoly ys := by
  induction xs generalizing ys with
  | nil => simp [polyAddCoeffs]
  | cons x xs ih =>
    cases ys with
    | nil => simp [polyAddCoeffs]
    | cons y ys =>
      rw [polyAddCoeffs, coeffsToPoly_cons, ih ys]
      simp only [coeffsToPoly_cons, map_add]
      ring

private def polyScaleCoeffs (c : ℤ) : List ℤ → List ℤ
  | [] => []
  | x :: xs => (c * x) :: polyScaleCoeffs c xs

private lemma coeffsToPoly_polyScaleCoeffs (c : ℤ) (xs : List ℤ) :
    coeffsToPoly (polyScaleCoeffs c xs) = C c * coeffsToPoly xs := by
  induction xs with
  | nil => simp [polyScaleCoeffs]
  | cons x xs ih =>
    rw [polyScaleCoeffs, coeffsToPoly_cons, ih]
    simp only [coeffsToPoly_cons, map_mul]
    ring

private def polyMulCoeffs : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: as, bs => polyAddCoeffs (polyScaleCoeffs a bs) (0 :: polyMulCoeffs as bs)

private lemma coeffsToPoly_polyMulCoeffs (xs ys : List ℤ) :
    coeffsToPoly (polyMulCoeffs xs ys) = coeffsToPoly xs * coeffsToPoly ys := by
  induction xs with
  | nil => simp [polyMulCoeffs]
  | cons x xs ih =>
    rw [polyMulCoeffs, coeffsToPoly_polyAddCoeffs, coeffsToPoly_polyScaleCoeffs,
      coeffsToPoly_cons, ih]
    simp only [coeffsToPoly_cons, map_zero, zero_add]
    ring

private def polyEqCoeffs : List ℤ → List ℤ → Bool
  | [] => fun ys ↦ ys.all (· == 0)
  | x :: xs => fun
    | [] => (x == 0) && xs.all (· == 0)
    | y :: ys => (x == y) && polyEqCoeffs xs ys

private lemma coeffsToPoly_eq_zero_of_all_beq_zero :
    ∀ xs : List ℤ, xs.all (· == 0) = true → coeffsToPoly xs = 0
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    rw [coeffsToPoly_cons, h.1, coeffsToPoly_eq_zero_of_all_beq_zero xs h.2]
    simp

private lemma coeffsToPoly_eq_of_polyEqCoeffs :
    ∀ xs ys : List ℤ, polyEqCoeffs xs ys = true → coeffsToPoly xs = coeffsToPoly ys
  | [], ys, h => by
    rw [polyEqCoeffs] at h
    rw [coeffsToPoly_nil, coeffsToPoly_eq_zero_of_all_beq_zero ys h]
  | x :: xs, [], h => by
    simp only [polyEqCoeffs, Bool.and_eq_true, beq_iff_eq] at h
    rw [coeffsToPoly_cons, h.1, coeffsToPoly_eq_zero_of_all_beq_zero xs h.2, coeffsToPoly_nil]
    simp
  | x :: xs, y :: ys, h => by
    simp only [polyEqCoeffs, Bool.and_eq_true, beq_iff_eq] at h
    rw [coeffsToPoly_cons, coeffsToPoly_cons, h.1, coeffsToPoly_eq_of_polyEqCoeffs xs ys h.2]

private def checkUnivEntryBool (entry : ℕ × ℕ × ℕ × ℕ × List ℤ) : Bool :=
  let m := entry.1
  let len := entry.2.1
  let pCode := entry.2.2.1
  let qCode := entry.2.2.2.1
  let g := entry.2.2.2.2
  let tr := traceOfCodes len pCode qCode
  decide (1 ≤ m ∧ m % 3 = 1) && isIndecomposableTraceBool m tr &&
    polyEqCoeffs (polyMulCoeffs g (boolBitsToInts (tr.map Prod.snd)))
      (boolBitsToInts (tr.map Prod.fst))

private lemma univ_rep_of_checkUnivEntryBool {entry : ℕ × ℕ × ℕ × ℕ × List ℤ}
    (h : checkUnivEntryBool entry = true) :
    ∃ p q : ℤ[X], IsIndecomposableRep (entry.1 : ℤ) p q ∧ IsUniversalRep (entry.1 : ℤ) p q := by
  rw [checkUnivEntryBool, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨hm, hm3⟩, htrace⟩, heq⟩
  set tr := traceOfCodes entry.2.1 entry.2.2.1 entry.2.2.2.1
  have hind := isIndecomposableRep_of_validTrace_bool hm hm3 tr htrace
  have hmul : coeffsToPoly entry.2.2.2.2 * bitsToPoly (tr.map Prod.snd) =
      bitsToPoly (tr.map Prod.fst) := by
    rw [← coeffsToPoly_boolBitsToInts, ← coeffsToPoly_boolBitsToInts, ← coeffsToPoly_polyMulCoeffs]
    exact coeffsToPoly_eq_of_polyEqCoeffs _ _ heq
  exact ⟨bitsToPoly (tr.map Prod.fst), bitsToPoly (tr.map Prod.snd), hind,
    hind.toRep, ⟨coeffsToPoly entry.2.2.2.2, by rw [← hmul, mul_comm]⟩⟩

private def checkLocalEntryBool (entry : ℕ × ℕ × ℕ × ℕ) : Bool :=
  let m := entry.1
  let len := entry.2.1
  let pCode := entry.2.2.1
  let qCode := entry.2.2.2
  let tr := traceOfCodes len pCode qCode
  decide (1 ≤ m ∧ m % 3 = 1 ∧ pCode < 2 ^ len ∧ qCode < 2 ^ len) &&
    isIndecomposableTraceBool m tr && decide (pCode % qCode ≠ 0)

private lemma local_rep_of_checkLocalEntryBool {entry : ℕ × ℕ × ℕ × ℕ}
    (h : checkLocalEntryBool entry = true) :
    ∃ p q : ℤ[X], IsIndecomposableRep (entry.1 : ℤ) p q ∧ IsLocalRep (entry.1 : ℤ) p q := by
  rw [checkLocalEntryBool, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨hm, hm3, hp_lt, hq_lt⟩, htrace⟩, hndvd⟩
  set tr := traceOfCodes entry.2.1 entry.2.2.1 entry.2.2.2
  have hind := isIndecomposableRep_of_validTrace_bool hm hm3 tr htrace
  have hp_code : bitsCode (tr.map Prod.fst) = entry.2.2.1 := by
    rw [map_fst_traceOfCodes]
    exact bitsCode_map_testBit entry.2.2.1 entry.2.1 hp_lt
  have hq_code : bitsCode (tr.map Prod.snd) = entry.2.2.2 := by
    rw [map_snd_traceOfCodes]
    exact bitsCode_map_testBit entry.2.2.2 entry.2.1 hq_lt
  have hndvd' : ¬ (bitsCode (tr.map Prod.snd) ∣ bitsCode (tr.map Prod.fst)) := by
    rw [hp_code, hq_code]
    exact Nat.dvd_iff_mod_eq_zero.not.mpr hndvd
  exact ⟨bitsToPoly (tr.map Prod.fst), bitsToPoly (tr.map Prod.snd), hind,
    isLocalRep_of_validTrace_eval_two hm hm3 tr htrace hndvd'⟩

private def checkRepEntryBool (entry : ℕ × ℕ × ℕ × ℕ) : Bool :=
  decide (1 ≤ entry.1 ∧ entry.1 % 3 = 1) &&
    isIndecomposableTraceBool entry.1 (traceOfCodes entry.2.1 entry.2.2.1 entry.2.2.2)

private lemma mem_ternaryQuotientSet_of_checkRepEntryBool {entry : ℕ × ℕ × ℕ × ℕ}
    (h : checkRepEntryBool entry = true) :
    (entry.1 : ℤ) ∈ ternaryQuotientSet := by
  rw [checkRepEntryBool, Bool.and_eq_true, decide_eq_true_eq] at h
  exact (isIndecomposableRep_of_validTrace_bool h.1.1 h.1.2 _ h.2).toRep.mem_ternaryQuotientSet

end CertificateHelpers

/-! ### Case Study `m = 181`: Full Digraph Classification -/

section OneEightyOne

private def oneEightyOnePre : List (Bool × Bool) :=
  [(true, true), (true, true), (false, true), (true, true), (false, true)]

private def oneEightyOneMid : List (Bool × Bool) :=
  [(false, false), (true, false), (false, false), (true, false)]

private def oneEightyOneSuf : List (Bool × Bool) :=
  [(false, false), (false, false), (true, false), (false, false), (true, false)]

/-- Trace formed by walking `0 → 60 → 80 → 87 → 89 → 90`, looping `j` times at `90 → 90`, and
exiting `90 → 30 → 10 → 3 → 1 → 0`. -/
def oneEightyOneTrace (j : ℕ) : List (Bool × Bool) :=
  [(true, true), (true, true), (false, true), (true, true), (false, true)] ++
    List.replicate j (true, true) ++
    [(false, false), (false, false), (true, false), (false, false), (true, false)]

/-- Unfolding equation for `Papers.arxiv_2308_07252.oneEightyOneTrace`. -/
theorem oneEightyOneTrace_def (j : ℕ) :
    oneEightyOneTrace j =
      [(true, true), (true, true), (false, true), (true, true), (false, true)] ++
        List.replicate j (true, true) ++
        [(false, false), (false, false), (true, false), (false, false), (true, false)] := rfl

private lemma oneEightyOneTrace_eq_pre_rep_suf (j : ℕ) :
    oneEightyOneTrace j = oneEightyOnePre ++ List.replicate j (true, true) ++ oneEightyOneSuf := rfl

private lemma transducerStep_181_eq {v w : ℕ} {pb qb : Bool}
    (h : transducerStep 181 v w pb qb) :
    181 * qb.toNat + v = pb.toNat + 3 * w :=
  (transducerStep_iff_eq (by decide)).mp h

private lemma transducerStep_181_60 {w : ℕ} {pb qb : Bool} (h : transducerStep 181 60 w pb qb) :
    (pb = false ∧ qb = false ∧ w = 20) ∨ (pb = true ∧ qb = true ∧ w = 80) := by
  have heq := transducerStep_181_eq h
  cases pb <;> cases qb <;> simp at heq <;>
    first | exact Or.inl ⟨rfl, rfl, by omega⟩ | exact Or.inr ⟨rfl, rfl, by omega⟩ | omega

private lemma transducerStep_181_80 {w : ℕ} {pb qb : Bool} (h : transducerStep 181 80 w pb qb) :
    pb = false ∧ qb = true ∧ w = 87 := by
  have heq := transducerStep_181_eq h
  cases pb <;> cases qb <;> simp at heq <;> first | exact ⟨rfl, rfl, by omega⟩ | omega

private lemma transducerStep_181_87 {w : ℕ} {pb qb : Bool} (h : transducerStep 181 87 w pb qb) :
    (pb = false ∧ qb = false ∧ w = 29) ∨ (pb = true ∧ qb = true ∧ w = 89) := by
  have heq := transducerStep_181_eq h
  cases pb <;> cases qb <;> simp at heq <;>
    first | exact Or.inl ⟨rfl, rfl, by omega⟩ | exact Or.inr ⟨rfl, rfl, by omega⟩ | omega

private lemma transducerStep_181_89 {w : ℕ} {pb qb : Bool} (h : transducerStep 181 89 w pb qb) :
    pb = false ∧ qb = true ∧ w = 90 := by
  have heq := transducerStep_181_eq h
  cases pb <;> cases qb <;> simp at heq <;> first | exact ⟨rfl, rfl, by omega⟩ | omega

private lemma transducerStep_181_90 {w : ℕ} {pb qb : Bool} (h : transducerStep 181 90 w pb qb) :
    (pb = false ∧ qb = false ∧ w = 30) ∨ (pb = true ∧ qb = true ∧ w = 90) := by
  have heq := transducerStep_181_eq h
  cases pb <;> cases qb <;> simp at heq <;>
    first | exact Or.inl ⟨rfl, rfl, by omega⟩ | exact Or.inr ⟨rfl, rfl, by omega⟩ | omega

private lemma transducerStep_181_30 {w : ℕ} {pb qb : Bool} (h : transducerStep 181 30 w pb qb) :
    (pb = false ∧ qb = false ∧ w = 10) ∨ (pb = true ∧ qb = true ∧ w = 70) := by
  have heq := transducerStep_181_eq h
  cases pb <;> cases qb <;> simp at heq <;>
    first | exact Or.inl ⟨rfl, rfl, by omega⟩ | exact Or.inr ⟨rfl, rfl, by omega⟩ | omega

private lemma transducerStep_181_10 {w : ℕ} {pb qb : Bool} (h : transducerStep 181 10 w pb qb) :
    pb = true ∧ qb = false ∧ w = 3 := by
  have heq := transducerStep_181_eq h
  cases pb <;> cases qb <;> simp at heq <;> first | exact ⟨rfl, rfl, by omega⟩ | omega

private lemma transducerStep_181_3 {w : ℕ} {pb qb : Bool} (h : transducerStep 181 3 w pb qb) :
    (pb = false ∧ qb = false ∧ w = 1) ∨ (pb = true ∧ qb = true ∧ w = 61) := by
  have heq := transducerStep_181_eq h
  cases pb <;> cases qb <;> simp at heq <;>
    first | exact Or.inl ⟨rfl, rfl, by omega⟩ | exact Or.inr ⟨rfl, rfl, by omega⟩ | omega

private lemma transducerStep_181_1 {w : ℕ} {pb qb : Bool} (h : transducerStep 181 1 w pb qb) :
    pb = true ∧ qb = false ∧ w = 0 := by
  have heq := transducerStep_181_eq h
  cases pb <;> cases qb <;> simp at heq <;> first | exact ⟨rfl, rfl, by omega⟩ | omega

/-- Forward-closed `12`-vertex trap in `D_{181}` avoiding `0`:
`{2, 7, 20, 22, 23, 29, 61, 67, 68, 70, 83, 88}`. -/
theorem oneEightyOne_dead_closed :
    (20 : ℕ) ∈ ({2, 7, 20, 22, 23, 29, 61, 67, 68, 70, 83, 88} : Finset ℕ) ∧
    (29 : ℕ) ∈ ({2, 7, 20, 22, 23, 29, 61, 67, 68, 70, 83, 88} : Finset ℕ) ∧
    (70 : ℕ) ∈ ({2, 7, 20, 22, 23, 29, 61, 67, 68, 70, 83, 88} : Finset ℕ) ∧
    (61 : ℕ) ∈ ({2, 7, 20, 22, 23, 29, 61, 67, 68, 70, 83, 88} : Finset ℕ) ∧
    (0 : ℕ) ∉ ({2, 7, 20, 22, 23, 29, 61, 67, 68, 70, 83, 88} : Finset ℕ) ∧
    ∀ v ∈ ({2, 7, 20, 22, 23, 29, 61, 67, 68, 70, 83, 88} : Finset ℕ),
      ∀ pb qb w, transducerStep 181 v w pb qb →
        w ∈ ({2, 7, 20, 22, 23, 29, 61, 67, 68, 70, 83, 88} : Finset ℕ) := by
  have hnext :
      ∀ v ∈ ({2, 7, 20, 22, 23, 29, 61, 67, 68, 70, 83, 88} : Finset ℕ), ∀ qb : Bool,
        transducerNextCarry 181 v qb ∈
          ({2, 7, 20, 22, 23, 29, 61, 67, 68, 70, 83, 88} : Finset ℕ) := by
    decide
  refine ⟨by decide, by decide, by decide, by decide, by decide, fun v hv pb qb w hstep ↦ ?_⟩
  rw [transducerNextCarry_eq_of_transducerStep hstep]
  exact hnext v hv qb

private lemma not_isValidTransducerTrace_181_dead {v : ℕ}
    (hv : v ∈ ({2, 7, 20, 22, 23, 29, 61, 67, 68, 70, 83, 88} : Finset ℕ))
    (tr : List (Bool × Bool)) : ¬ IsValidTransducerTrace 181 v 0 tr := by
  induction tr generalizing v with
  | nil =>
    intro h0
    rw [isValidTransducerTrace_nil] at h0
    exact oneEightyOne_dead_closed.2.2.2.2.1 (h0 ▸ hv)
  | cons st rs ih =>
    rintro ⟨w, hstep, hrs⟩
    exact ih (oneEightyOne_dead_closed.2.2.2.2.2 v hv st.1 st.2 w hstep) hrs

private lemma oneEightyOne_tail_eq :
    ∀ (tr : List (Bool × Bool)),
      IsValidTransducerTrace 181 30 0 tr →
      0 ∉ traceCarries 181 30 tr →
      tr = oneEightyOneMid := by
  intro tr hvalid hno0
  cases tr with
  | nil => rw [isValidTransducerTrace_nil] at hvalid; omega
  | cons s₁ r₁ =>
    rcases s₁ with ⟨pb₁, qb₁⟩
    obtain ⟨w₁, hst₁, hr₁⟩ := hvalid
    rcases transducerStep_181_30 hst₁ with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · cases r₁ with
      | nil => rw [isValidTransducerTrace_nil] at hr₁; omega
      | cons s₂ r₂ =>
        rcases s₂ with ⟨pb₂, qb₂⟩
        obtain ⟨w₂, hst₂, hr₂⟩ := hr₁
        rcases transducerStep_181_10 hst₂ with ⟨rfl, rfl, rfl⟩
        cases r₂ with
        | nil => rw [isValidTransducerTrace_nil] at hr₂; omega
        | cons s₃ r₃ =>
          rcases s₃ with ⟨pb₃, qb₃⟩
          obtain ⟨w₃, hst₃, hr₃⟩ := hr₂
          rcases transducerStep_181_3 hst₃ with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
          · cases r₃ with
            | nil => rw [isValidTransducerTrace_nil] at hr₃; omega
            | cons s₄ r₄ =>
              rcases s₄ with ⟨pb₄, qb₄⟩
              obtain ⟨w₄, hst₄, hr₄⟩ := hr₃
              rcases transducerStep_181_1 hst₄ with ⟨rfl, rfl, rfl⟩
              cases r₄ with
              | nil => rfl
              | cons s₅ r₅ =>
                exfalso
                have hpre : IsValidTransducerTrace 181 30 0 oneEightyOneMid := by decide
                have hfull : IsValidTransducerTrace 181 30 0 (oneEightyOneMid ++ s₅ :: r₅) :=
                  (isValidTransducerTrace_append 181 30 0 _ _).mpr ⟨0, hpre, hr₄⟩
                exact hno0 ((mem_traceCarries_iff_split hfull).mpr
                  ⟨oneEightyOneMid, s₅ :: r₅, by simp [oneEightyOneMid], by simp, rfl, hpre, hr₄⟩)
          · exact absurd hr₃
              (not_isValidTransducerTrace_181_dead oneEightyOne_dead_closed.2.2.2.1 r₃)
    · exact absurd hr₁ (not_isValidTransducerTrace_181_dead oneEightyOne_dead_closed.2.2.1 r₁)

private lemma oneEightyOne_loop_classification :
    ∀ (tr : List (Bool × Bool)),
      IsValidTransducerTrace 181 90 0 tr →
      0 ∉ traceCarries 181 90 tr →
      ∃ j : ℕ, tr = List.replicate j (true, true) ++ oneEightyOneSuf := by
  intro tr
  induction hlen : tr.length using Nat.strong_induction_on generalizing tr with
  | ind n ih =>
    intro hvalid hno0
    cases tr with
    | nil => rw [isValidTransducerTrace_nil] at hvalid; omega
    | cons s₁ r₁ =>
      rcases s₁ with ⟨pb₁, qb₁⟩
      obtain ⟨w₁, hst₁, hr₁⟩ := hvalid
      rcases transducerStep_181_90 hst₁ with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · have hno0₁ : 0 ∉ traceCarries 181 30 r₁ := by
          intro hmem
          cases r₁ with
          | nil => simp at hmem
          | cons s₂ r₂ =>
            apply hno0
            rw [traceCarries_cons_cons, ← transducerNextCarry_eq_of_transducerStep hst₁]
            exact List.mem_cons_of_mem _ hmem
        have hr₁_eq := oneEightyOne_tail_eq r₁ hr₁ hno0₁
        exact ⟨0, by rw [List.replicate_zero, List.nil_append, hr₁_eq]; rfl⟩
      · have hno0₁ : 0 ∉ traceCarries 181 90 r₁ := by
          intro hmem
          cases r₁ with
          | nil => simp at hmem
          | cons s₂ r₂ =>
            apply hno0
            rw [traceCarries_cons_cons, ← transducerNextCarry_eq_of_transducerStep hst₁]
            exact List.mem_cons_of_mem _ hmem
        have hlt : r₁.length < n := by rw [← hlen]; simp
        obtain ⟨j, hj⟩ := ih r₁.length hlt r₁ rfl hr₁ hno0₁
        exact ⟨j + 1, by rw [List.replicate_succ, List.cons_append, hj]⟩

private lemma isValidTransducerTrace_oneEightyOne_loop (j : ℕ) :
    IsValidTransducerTrace 181 90 90 (List.replicate j (true, true)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [List.replicate_succ, isValidTransducerTrace_cons]
    exact ⟨90, by decide, ih⟩

private lemma traceCarries_oneEightyOne_loop_suf (j : ℕ) :
    ∀ u ∈ traceCarries 181 90 (List.replicate j (true, true) ++ oneEightyOneSuf), u ≠ 0 := by
  induction j with
  | zero =>
    intro u hu
    have hc : traceCarries 181 90 oneEightyOneSuf = [30, 10, 3, 1] := by decide
    rw [List.replicate_zero, List.nil_append, hc] at hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    omega
  | succ j ih =>
    intro u hu
    have hsplit : List.replicate (j + 1) (true, true) ++ oneEightyOneSuf =
        [(true, true)] ++ (List.replicate j (true, true) ++ oneEightyOneSuf) := rfl
    have h1 : IsValidTransducerTrace 181 90 90 [(true, true)] := by decide
    have hne : List.replicate j (true, true) ++ oneEightyOneSuf ≠ [] :=
      List.append_ne_nil_of_right_ne_nil _ (by simp [oneEightyOneSuf])
    rw [hsplit, traceCarries_append (List.cons_ne_nil _ _) hne h1] at hu
    simp only [traceCarries_singleton, List.nil_append, List.singleton_append, List.mem_cons] at hu
    rcases hu with rfl | hu'
    · decide
    · exact ih u hu'

private lemma bitsToPoly_oneEightyOneTrace_eq (j : ℕ) :
    bitsToPoly ((oneEightyOneTrace j).map Prod.fst) =
      (X ^ 5 - X ^ 4 + X ^ 3 - X ^ 2 + 1) * bitsToPoly ((oneEightyOneTrace j).map Prod.snd) := by
  induction j with
  | zero =>
    rw [oneEightyOneTrace_eq_pre_rep_suf, List.replicate_zero, List.append_nil,
      List.map_append, bitsToPoly_append, List.length_map]
    have hp1 : bitsToPoly (oneEightyOnePre.map Prod.fst) = 1 + X + X ^ 3 := by
      simp [oneEightyOnePre, bitsToPoly_cons, bitsToPoly_nil]; ring
    have hp2 : bitsToPoly (oneEightyOneSuf.map Prod.fst) = X ^ 2 + X ^ 4 := by
      simp [oneEightyOneSuf, bitsToPoly_cons, bitsToPoly_nil]; ring
    have hq1 : bitsToPoly (oneEightyOnePre.map Prod.snd) = 1 + X + X ^ 2 + X ^ 3 + X ^ 4 := by
      simp [oneEightyOnePre, bitsToPoly_cons, bitsToPoly_nil]; ring
    have hq2 : bitsToPoly (oneEightyOneSuf.map Prod.snd) = 0 := by
      simp [oneEightyOneSuf, bitsToPoly_cons, bitsToPoly_nil]
    have hlp : oneEightyOnePre.length = 5 := rfl
    rw [List.map_append, bitsToPoly_append, List.length_map, hlp, hp1, hp2, hq1, hq2]
    ring
  | succ j ih =>
    have hlen_rep : ∀ k, (List.replicate k true).length = k := fun _ ↦ List.length_replicate
    have hlen_pre : oneEightyOnePre.length = 5 := rfl
    have hfst_rep : ∀ k, (List.replicate k (true, true)).map Prod.fst = List.replicate k true := by
      intro k
      apply List.ext_getElem (by simp)
      intro i _ _
      simp
    have hsnd_rep : ∀ k, (List.replicate k (true, true)).map Prod.snd = List.replicate k true := by
      intro k
      apply List.ext_getElem (by simp)
      intro i _ _
      simp
    have hrep_succ : List.replicate (j + 1) true = List.replicate j true ++ [true] := by
      simp [List.replicate_succ']
    have hsuf_p : bitsToPoly (oneEightyOneSuf.map Prod.fst) = X ^ 2 + X ^ 4 := by
      simp [oneEightyOneSuf, bitsToPoly_cons, bitsToPoly_nil]; ring
    have hpre_p : bitsToPoly (oneEightyOnePre.map Prod.fst) = 1 + X + X ^ 3 := by
      simp [oneEightyOnePre, bitsToPoly_cons, bitsToPoly_nil]; ring
    have hsuf_q : bitsToPoly (oneEightyOneSuf.map Prod.snd) = 0 := by
      simp [oneEightyOneSuf, bitsToPoly_cons, bitsToPoly_nil]
    have hpre_q : bitsToPoly (oneEightyOnePre.map Prod.snd) = 1 + X + X ^ 2 + X ^ 3 + X ^ 4 := by
      simp [oneEightyOnePre, bitsToPoly_cons, bitsToPoly_nil]; ring
    have hfst :
        bitsToPoly ((oneEightyOneTrace (j + 1)).map Prod.fst) =
          bitsToPoly ((oneEightyOneTrace j).map Prod.fst) +
            X ^ (5 + j) * (1 + (X - 1) * (X ^ 2 + X ^ 4)) := by
      have hlhs :
          bitsToPoly ((oneEightyOneTrace (j + 1)).map Prod.fst) =
            (1 + X + X ^ 3) + X ^ 5 * (bitsToPoly (List.replicate j true) +
              X ^ j * (1 + X * (X ^ 2 + X ^ 4))) := by
        rw [oneEightyOneTrace_eq_pre_rep_suf, List.append_assoc, List.map_append, List.map_append,
          bitsToPoly_append, bitsToPoly_append, hfst_rep, hrep_succ, bitsToPoly_append,
          List.length_map, hlen_pre, List.length_append, hlen_rep, List.length_singleton,
          hsuf_p, hpre_p]
        simp only [bitsToPoly_cons, bitsToPoly_nil, ↓reduceIte, map_one, mul_zero, add_zero]
        rw [pow_add, mul_add]
        ring
      have hrhs :
          bitsToPoly ((oneEightyOneTrace j).map Prod.fst) =
            (1 + X + X ^ 3) + X ^ 5 * (bitsToPoly (List.replicate j true) +
              X ^ j * (X ^ 2 + X ^ 4)) := by
        rw [oneEightyOneTrace_eq_pre_rep_suf, List.append_assoc, List.map_append, List.map_append,
          bitsToPoly_append, bitsToPoly_append, hfst_rep,
          List.length_map, hlen_pre, hlen_rep, hsuf_p, hpre_p]
      rw [hlhs, hrhs, pow_add]
      ring
    have hsnd :
        bitsToPoly ((oneEightyOneTrace (j + 1)).map Prod.snd) =
          bitsToPoly ((oneEightyOneTrace j).map Prod.snd) + X ^ (5 + j) := by
      have hlhs :
          bitsToPoly ((oneEightyOneTrace (j + 1)).map Prod.snd) =
            (1 + X + X ^ 2 + X ^ 3 + X ^ 4) +
              X ^ 5 * (bitsToPoly (List.replicate j true) + X ^ j) := by
        rw [oneEightyOneTrace_eq_pre_rep_suf, List.append_assoc, List.map_append, List.map_append,
          bitsToPoly_append, bitsToPoly_append, hsnd_rep, hrep_succ, bitsToPoly_append,
          List.length_map, hlen_pre, hlen_rep, hsuf_q, hpre_q]
        simp only [bitsToPoly_cons, bitsToPoly_nil, ↓reduceIte, map_one, mul_zero, add_zero,
          mul_one]
      have hrhs :
          bitsToPoly ((oneEightyOneTrace j).map Prod.snd) =
            (1 + X + X ^ 2 + X ^ 3 + X ^ 4) + X ^ 5 * bitsToPoly (List.replicate j true) := by
        rw [oneEightyOneTrace_eq_pre_rep_suf, List.append_assoc, List.map_append, List.map_append,
          bitsToPoly_append, bitsToPoly_append, hsnd_rep,
          List.length_map, hlen_pre, hsuf_q, hpre_q]
        simp
      rw [hlhs, hrhs, pow_add]
      ring
    rw [hfst, ih, hsnd, mul_add]
    ring

private lemma step_zero_not_carries {m v w : ℕ} {pb qb : Bool} {r : List (Bool × Bool)}
    (hstep : transducerStep m v w pb qb) (hno0 : 0 ∉ traceCarries m v ((pb, qb) :: r)) :
    0 ∉ traceCarries m w r := by
  intro hmem
  cases r with
  | nil => simp at hmem
  | cons s rest =>
    apply hno0
    rw [traceCarries_cons_cons, ← transducerNextCarry_eq_of_transducerStep hstep]
    exact List.mem_cons_of_mem _ hmem

/-- **Classification of indecomposable representations of `181`**: `(p, q)` is an indecomposable
representation of `181` if and only if `(p, q)` arises from looping `j ≥ 0` times at carry `90` in
`D_{181}`. -/
theorem isIndecomposableRep_oneEightyOne_iff (p q : ℤ[X]) :
    IsIndecomposableRep 181 p q ↔
      ∃ j : ℕ, p = bitsToPoly ((oneEightyOneTrace j).map Prod.fst) ∧
        q = bitsToPoly ((oneEightyOneTrace j).map Prod.snd) := by
  constructor
  · rintro ⟨_, _, tr, ⟨hhead, htrace, hno0⟩, hp_tr, hq_tr⟩
    change IsValidTransducerTrace 181 0 0 tr at htrace
    change 0 ∉ traceCarries 181 0 tr at hno0
    cases tr with
    | nil => simp at hhead
    | cons s₀ r₀ =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      obtain ⟨w₀, hst₀, hr₀⟩ := htrace
      rw [transducerStep_zero_left_iff] at hst₀
      rcases hst₀ with ⟨_, hf, _⟩ | ⟨rfl, _, _⟩
      · cases hf
      · have hno0₀ := step_zero_not_carries (m := 181) (v := 0) (w := 60) (pb := true)
          (qb := true) (by simp) hno0
        cases r₀ with
        | nil => rw [isValidTransducerTrace_nil] at hr₀; omega
        | cons s₁ r₁ =>
          rcases s₁ with ⟨pb₁, qb₁⟩
          obtain ⟨w₁, hst₁, hr₁⟩ := hr₀
          rcases transducerStep_181_60 hst₁ with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
          · exact absurd hr₁ (not_isValidTransducerTrace_181_dead oneEightyOne_dead_closed.1 r₁)
          · have hno0₁ := step_zero_not_carries hst₁ hno0₀
            cases r₁ with
            | nil => rw [isValidTransducerTrace_nil] at hr₁; omega
            | cons s₂ r₂ =>
              rcases s₂ with ⟨pb₂, qb₂⟩
              obtain ⟨w₂, hst₂, hr₂⟩ := hr₁
              rcases transducerStep_181_80 hst₂ with ⟨rfl, rfl, rfl⟩
              have hno0₂ := step_zero_not_carries hst₂ hno0₁
              cases r₂ with
              | nil => rw [isValidTransducerTrace_nil] at hr₂; omega
              | cons s₃ r₃ =>
                rcases s₃ with ⟨pb₃, qb₃⟩
                obtain ⟨w₃, hst₃, hr₃⟩ := hr₂
                rcases transducerStep_181_87 hst₃ with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
                · exact absurd hr₃
                    (not_isValidTransducerTrace_181_dead oneEightyOne_dead_closed.2.1 r₃)
                · have hno0₃ := step_zero_not_carries hst₃ hno0₂
                  cases r₃ with
                  | nil => rw [isValidTransducerTrace_nil] at hr₃; omega
                  | cons s₄ r₄ =>
                    rcases s₄ with ⟨pb₄, qb₄⟩
                    obtain ⟨w₄, hst₄, hr₄⟩ := hr₃
                    rcases transducerStep_181_89 hst₄ with ⟨rfl, rfl, rfl⟩
                    have hno0₄ := step_zero_not_carries hst₄ hno0₃
                    obtain ⟨j, hj⟩ := oneEightyOne_loop_classification r₄ hr₄ hno0₄
                    have htr_eq :
                        (true, true) :: (true, true) :: (false, true) :: (true, true) ::
                            (false, true) :: r₄ = oneEightyOneTrace j := by
                      rw [oneEightyOneTrace_eq_pre_rep_suf, List.append_assoc, hj]
                      rfl
                    exact ⟨j, by rw [hp_tr, htr_eq], by rw [hq_tr, htr_eq]⟩
  · rintro ⟨j, rfl, rfl⟩
    have hhead : (oneEightyOneTrace j).head? = some (true, true) := by
      simp [oneEightyOneTrace_def]
    refine ⟨by decide, by decide, oneEightyOneTrace j, ⟨hhead, ?_, ?_⟩, rfl, rfl⟩
    · change IsValidTransducerTrace 181 0 0 (oneEightyOneTrace j)
      have hpre : IsValidTransducerTrace 181 0 90 oneEightyOnePre := by decide
      have hsuf : IsValidTransducerTrace 181 90 0 oneEightyOneSuf := by decide
      rw [oneEightyOneTrace_eq_pre_rep_suf, List.append_assoc]
      exact (isValidTransducerTrace_append 181 0 0 _ _).mpr
        ⟨90, hpre, (isValidTransducerTrace_append 181 90 0 _ _).mpr
          ⟨90, isValidTransducerTrace_oneEightyOne_loop j, hsuf⟩⟩
    · change 0 ∉ traceCarries 181 0 (oneEightyOneTrace j)
      have hpre : IsValidTransducerTrace 181 0 90 oneEightyOnePre := by decide
      have hne : List.replicate j (true, true) ++ oneEightyOneSuf ≠ [] :=
        List.append_ne_nil_of_right_ne_nil _ (by simp [oneEightyOneSuf])
      rw [oneEightyOneTrace_eq_pre_rep_suf, List.append_assoc,
        traceCarries_append (by simp [oneEightyOnePre]) hne hpre]
      have hc : traceCarries 181 0 oneEightyOnePre = [60, 80, 87, 89] := by decide
      rw [hc]
      intro hmem
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with ((h | h | h | h) | h) | h'
      · omega
      · omega
      · omega
      · omega
      · exact absurd h (by decide)
      · exact traceCarries_oneEightyOne_loop_suf j 0 h' rfl

/-- Every representation of `181` (indecomposable or decomposable) is universal with polynomial
quotient `X ^ 5 - X ^ 4 + X ^ 3 - X ^ 2 + 1`. -/
theorem oneEightyOne_onlyUniversal :
    HasOnlyUniversalReps 181 ∧
      ∀ p q : ℤ[X], IsTernaryQuotientRep 181 p q →
        p = (X ^ 5 - X ^ 4 + X ^ 3 - X ^ 2 + 1) * q := by
  have hall : ∀ p q : ℤ[X], IsTernaryQuotientRep 181 p q →
      IsUniversalRep 181 p q ∧ p = (X ^ 5 - X ^ 4 + X ^ 3 - X ^ 2 + 1) * q := by
    intro p q hrep
    obtain ⟨w, n, ps, qs, -, -, hind, -, -, rfl, rfl, -⟩ :=
      exists_sum_indecomposable_of_isTernaryQuotientRep hrep
    have hpq : ∀ j < w, ps j = (X ^ 5 - X ^ 4 + X ^ 3 - X ^ 2 + 1) * qs j := by
      intro j hj
      obtain ⟨k, hp_k, hq_k⟩ := (isIndecomposableRep_oneEightyOne_iff (ps j) (qs j)).mp (hind j hj)
      rw [hp_k, hq_k]
      exact bitsToPoly_oneEightyOneTrace_eq k
    have hshift := isUniversalRep_sum_shift hpq hrep.1 hrep.2.1
    have heval : (X ^ 5 - X ^ 4 + X ^ 3 - X ^ 2 + 1 : ℤ[X]).eval 3 = 181 := by
      norm_num [eval_add, eval_sub, eval_pow, eval_X, eval_one]
    rwa [heval] at hshift
  have hex : ∃ p q : ℤ[X], IsTernaryQuotientRep 181 p q :=
    ⟨bitsToPoly ((oneEightyOneTrace 0).map Prod.fst),
      bitsToPoly ((oneEightyOneTrace 0).map Prod.snd),
      ((isIndecomposableRep_oneEightyOne_iff _ _).mpr ⟨0, rfl, rfl⟩).toRep⟩
  rw [hasOnlyUniversalReps_iff]
  exact ⟨⟨hex, fun p q hrep ↦ (hall p q hrep).1.2⟩, fun p q hrep ↦ (hall p q hrep).2⟩

end OneEightyOne

/-! ### Section 4: Catalog of Knowledge (`m ≤ 364`) -/

section CatalogOfKnowledge

/-- Complete sorted list of all `104` feasible integers `m ≡ 1 (mod 3)` up to `364`
(`⌊3/2 · 3^5⌋`). -/
def catalogFeasibleList : List ℕ := [
  1, 4, 7, 10, 13, 19, 22, 25, 28, 31, 34, 37, 40, 55, 58, 61, 64, 67, 70, 73, 76, 79, 82, 85, 88,
  91, 94, 97, 100, 103, 106, 109, 112, 115, 118, 121, 163, 166, 169, 172, 175, 178, 181, 184, 187,
  190, 193, 196, 199, 202, 205, 208, 211, 214, 217, 220, 223, 226, 229, 232, 235, 238, 241, 244,
  247, 250, 253, 256, 259, 262, 265, 268, 271, 274, 277, 280, 283, 286, 289, 292, 295, 298, 301,
  304, 307, 310, 313, 316, 319, 322, 325, 328, 331, 334, 337, 340, 343, 346, 349, 352, 355, 358,
  361, 364
]

/-- Unfolding equation for `Papers.arxiv_2308_07252.catalogFeasibleList`. -/
theorem catalogFeasibleList_def : catalogFeasibleList = [
  1, 4, 7, 10, 13, 19, 22, 25, 28, 31, 34, 37, 40, 55, 58, 61, 64, 67, 70, 73, 76, 79, 82, 85, 88,
  91, 94, 97, 100, 103, 106, 109, 112, 115, 118, 121, 163, 166, 169, 172, 175, 178, 181, 184, 187,
  190, 193, 196, 199, 202, 205, 208, 211, 214, 217, 220, 223, 226, 229, 232, 235, 238, 241, 244,
  247, 250, 253, 256, 259, 262, 265, 268, 271, 274, 277, 280, 283, 286, 289, 292, 295, 298, 301,
  304, 307, 310, 313, 316, 319, 322, 325, 328, 331, 334, 337, 340, 343, 346, 349, 352, 355, 358,
  361, 364
] := rfl

private lemma mem_feasibleInterval_gap_between {r : ℕ} {m : ℤ}
    (hlo : (3 : ℤ) ^ (r + 1) ≤ 2 * m) (hhi : m ≤ 2 * (3 : ℤ) ^ r) (s : ℤ) :
    (m : ℝ) ∉ feasibleInterval s := by
  intro hms
  obtain ⟨-, hs0⟩ := nonneg_of_int_mem_feasibleInterval hms
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hs0
  rw [mem_feasibleInterval_iff, zpow_natCast] at hms
  rcases le_or_gt k r with hkr | hrk
  · have hpow : (3 : ℝ) ^ k ≤ (3 : ℝ) ^ r := by
      exact_mod_cast Nat.pow_le_pow_right (by decide) hkr
    have hlo_r : ((3 : ℤ) ^ (r + 1) : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hlo
    rw [pow_succ'] at hlo_r
    push_cast at hlo_r
    linarith [hms.2]
  · have hpow : (3 : ℝ) ^ (r + 1) ≤ (3 : ℝ) ^ k := by
      exact_mod_cast Nat.pow_le_pow_right (by decide) hrk
    have hhi_r : (m : ℝ) ≤ 2 * (3 : ℝ) ^ r := by exact_mod_cast hhi
    rw [pow_succ'] at hpow
    linarith [hms.1]

private def isFeasibleSmallBool (m : ℕ) : Bool :=
  m % 3 == 1 && (List.range 6).any fun r ↦
    decide (2 * 3 ^ r < 3 * m ∧ 2 * m < 3 ^ (r + 1))

private lemma exists_mem_feasibleInterval_le_364_iff (m : ℕ) (hm : m ≤ 364) :
    ((∃ r : ℤ, (m : ℝ) ∈ feasibleInterval r) ∧ m % 3 = 1) ↔
      isFeasibleSmallBool m = true := by
  constructor
  · rintro ⟨⟨r, hr⟩, hm3⟩
    obtain ⟨hm_pos, hr0⟩ := nonneg_of_int_mem_feasibleInterval hr
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hr0
    have hlo_hi := (mem_feasibleInterval_nat_iff m k).mp hr
    have hk_le : k ≤ 5 := by
      by_contra hgt
      have h6 : 6 ≤ k := by omega
      have hpow : 3 ^ 6 ≤ 3 ^ k := Nat.pow_le_pow_right (by decide) h6
      have hm_gt : 486 < m := by omega
      omega
    rw [isFeasibleSmallBool, Bool.and_eq_true, beq_iff_eq, List.any_eq_true]
    refine ⟨hm3, k, List.mem_range.mpr (by omega), decide_eq_true hlo_hi⟩
  · intro h
    rw [isFeasibleSmallBool, Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at h
    rcases h with ⟨hm3, k, _, hk⟩
    rw [decide_eq_true_eq] at hk
    exact ⟨⟨(k : ℤ), (mem_feasibleInterval_nat_iff m k).mpr hk⟩, hm3⟩

/-- Exact characterization of the `104` feasible integers `m ≡ 1 (mod 3)` up to `364`:
`m ≤ 364` lies in `⋃_{r ∈ ℤ} I_r` with `m % 3 = 1` if and only if
`m ∈ Papers.arxiv_2308_07252.catalogFeasibleList`. -/
theorem mem_catalogFeasibleList_iff (m : ℕ) (hm : m ≤ 364) :
    ((∃ r : ℤ, (m : ℝ) ∈ feasibleInterval r) ∧ m % 3 = 1) ↔ m ∈ catalogFeasibleList := by
  rw [exists_mem_feasibleInterval_le_364_iff m hm]
  have hcheck :
      (List.range 122).all (fun k ↦
        isFeasibleSmallBool (3 * k + 1) == catalogFeasibleList.contains (3 * k + 1)) = true := by
    decide
  have hmod3 :
      catalogFeasibleList.all (fun x ↦ decide (x ≤ 364 ∧ x % 3 = 1)) = true := by
    decide
  constructor
  · intro h
    have hm3 : m % 3 = 1 := by
      rw [isFeasibleSmallBool, Bool.and_eq_true, beq_iff_eq] at h
      exact h.1
    rw [List.all_eq_true] at hcheck
    have hk := hcheck (m / 3) (List.mem_range.mpr (by omega))
    have hmeq : 3 * (m / 3) + 1 = m := by omega
    rw [hmeq, beq_iff_eq, List.contains_eq_mem, h] at hk
    simpa [List.contains_eq_mem] using hk.symm
  · intro hmem
    rw [List.all_eq_true] at hmod3
    have hlt := hmod3 m hmem
    rw [decide_eq_true_eq] at hlt
    rw [List.all_eq_true] at hcheck
    have hk := hcheck (m / 3) (List.mem_range.mpr (by omega))
    have hmeq : 3 * (m / 3) + 1 = m := by omega
    rw [hmeq, beq_iff_eq, List.contains_eq_mem] at hk
    rw [hk]
    simp [hmem]

private def catalogUnivWitnesses : List (ℕ × ℕ × ℕ × ℕ × List ℤ) := [
  (1, 1, 1, 1, [1]), (4, 2, 3, 1, [1, 1]), (7, 4, 9, 3, [1, -1, 1]), (10, 3, 5, 1, [1, 0, 1]),
  (13, 3, 7, 1, [1, 1, 1]), (19, 6, 35, 7, [1, 0, -1, 1]), (25, 6, 49, 7, [1, -1, 0, 1]),
  (28, 4, 9, 1, [1, 0, 0, 1]), (31, 4, 11, 1, [1, 1, 0, 1]), (37, 4, 13, 1, [1, 0, 1, 1]),
  (40, 4, 15, 1, [1, 1, 1, 1]), (55, 8, 135, 15, [1, 0, 0, -1, 1]),
  (61, 6, 33, 3, [1, -1, 1, -1, 1]), (64, 6, 39, 3, [1, 0, 1, -1, 1]),
  (70, 6, 45, 3, [1, -1, 2, -1, 1]), (73, 7, 65, 5, [1, 0, -1, 0, 1]),
  (76, 7, 75, 5, [1, 1, -1, 0, 1]), (79, 8, 225, 15, [1, -1, 0, 0, 1]),
  (82, 5, 17, 1, [1, 0, 0, 0, 1]), (85, 5, 19, 1, [1, 1, 0, 0, 1]),
  (88, 6, 57, 3, [1, -1, 1, 0, 1]), (91, 5, 21, 1, [1, 0, 1, 0, 1]),
  (94, 5, 23, 1, [1, 1, 1, 0, 1]), (100, 7, 105, 5, [1, 0, -1, 1, 1]),
  (109, 5, 25, 1, [1, 0, 0, 1, 1]), (112, 5, 27, 1, [1, 1, 0, 1, 1]),
  (118, 5, 29, 1, [1, 0, 1, 1, 1]), (121, 5, 31, 1, [1, 1, 1, 1, 1]),
  (163, 10, 527, 31, [1, 0, 0, 0, -1, 1]), (169, 8, 133, 7, [1, -1, 1, 0, -1, 1]),
  (181, 10, 651, 31, [1, 0, -1, 1, -1, 1]), (187, 8, 161, 7, [1, -1, 0, 1, -1, 1]),
  (190, 7, 75, 3, [1, 0, 0, 1, -1, 1]), (196, 8, 189, 7, [1, -1, 1, 1, -1, 1]),
  (211, 11, 1035, 45, [1, 1, -1, -1, 0, 1]), (217, 10, 775, 31, [1, 0, 0, -1, 0, 1]),
  (220, 8, 135, 5, [1, 1, 0, -1, 0, 1]), (223, 10, 837, 31, [1, -1, 1, -1, 0, 1]),
  (235, 10, 899, 31, [1, 0, -1, 0, 0, 1]), (241, 10, 961, 31, [1, -1, 0, 0, 0, 1]),
  (244, 6, 33, 1, [1, 0, 0, 0, 0, 1]), (247, 6, 35, 1, [1, 1, 0, 0, 0, 1]),
  (250, 7, 105, 3, [1, -1, 1, 0, 0, 1]), (253, 6, 37, 1, [1, 0, 1, 0, 0, 1]),
  (256, 6, 39, 1, [1, 1, 1, 0, 0, 1]), (271, 6, 41, 1, [1, 0, 0, 1, 0, 1]),
  (274, 6, 43, 1, [1, 1, 0, 1, 0, 1]), (280, 6, 45, 1, [1, 0, 1, 1, 0, 1]),
  (283, 6, 47, 1, [1, 1, 1, 1, 0, 1]), (289, 11, 1665, 45, [1, 0, -1, -1, 1, 1]),
  (292, 8, 195, 5, [1, 1, -1, -1, 1, 1]), (301, 8, 215, 5, [1, 1, 0, -1, 1, 1]),
  (316, 8, 225, 5, [1, 0, -1, 0, 1, 1]), (319, 8, 235, 5, [1, 1, -1, 0, 1, 1]),
  (325, 6, 49, 1, [1, 0, 0, 0, 1, 1]), (328, 6, 51, 1, [1, 1, 0, 0, 1, 1]),
  (334, 6, 53, 1, [1, 0, 1, 0, 1, 1]), (337, 6, 55, 1, [1, 1, 1, 0, 1, 1]),
  (352, 6, 57, 1, [1, 0, 0, 1, 1, 1]), (355, 6, 59, 1, [1, 1, 0, 1, 1, 1]),
  (361, 6, 61, 1, [1, 0, 1, 1, 1, 1]), (364, 6, 63, 1, [1, 1, 1, 1, 1, 1])
]

private def catalogLocalWitnesses : List (ℕ × ℕ × ℕ × ℕ) := [
  (22, 7, 83, 13), (31, 10, 775, 93), (34, 7, 113, 11), (37, 12, 3591, 315), (58, 9, 303, 29),
  (64, 10, 735, 59), (67, 9, 327, 25), (70, 15, 16925, 1491), (76, 15, 26795, 1893),
  (85, 14, 14859, 889), (88, 12, 4005, 215), (94, 11, 1551, 89), (97, 8, 213, 11),
  (103, 12, 3843, 189), (106, 13, 6849, 311), (109, 16, 53295, 2295), (112, 12, 3735, 157),
  (115, 10, 1005, 39), (118, 13, 7703, 283), (166, 12, 2203, 121), (169, 15, 17941, 951),
  (172, 12, 2445, 121), (175, 11, 1215, 57), (178, 10, 549, 27), (184, 9, 291, 13),
  (187, 14, 9233, 407), (190, 13, 5965, 245), (193, 12, 2827, 113), (196, 10, 657, 27),
  (199, 15, 21559, 843), (202, 11, 1295, 49), (205, 7, 85, 3), (208, 15, 23115, 807),
  (211, 16, 47627, 1581), (214, 14, 8793, 359), (220, 14, 12927, 493), (223, 9, 313, 11),
  (226, 11, 1157, 41), (229, 11, 1239, 41), (232, 10, 525, 19), (238, 11, 1611, 53),
  (247, 12, 3871, 117), (250, 12, 2841, 83), (253, 11, 1485, 41), (256, 12, 3615, 105),
  (259, 12, 2565, 75), (262, 11, 1929, 53), (265, 9, 499, 13), (268, 11, 1489, 39),
  (271, 11, 1485, 37), (274, 17, 90267, 2289), (277, 16, 47117, 1143), (280, 13, 6375, 187),
  (283, 13, 6303, 177), (286, 9, 413, 11), (292, 18, 225315, 5861), (295, 12, 3337, 87),
  (298, 11, 1731, 43), (301, 14, 14351, 381), (304, 11, 1861, 47), (307, 9, 463, 11),
  (310, 13, 6375, 153), (313, 10, 829, 19), (316, 12, 3363, 79), (319, 18, 247835, 5621),
  (322, 21, 1659649, 36079), (325, 13, 7959, 167), (328, 14, 13515, 281), (331, 11, 1753, 35),
  (334, 17, 114781, 2473), (337, 15, 28975, 601), (340, 12, 3765, 75), (343, 11, 1971, 39),
  (346, 15, 29475, 573), (349, 13, 8065, 151), (352, 18, 239147, 4339), (355, 13, 7815, 141),
  (358, 12, 4077, 71), (361, 15, 31863, 539)
]

private def catalogExtraNoUnivCerts : List (ℕ × ℕ × List (List ℤ × List Bool × ℕ)) := [
  (166, 5, [
    ([1, 0, 0, -1], [true, false, false, false, true], 131072),
    ([1, 0, 0, -1], [true, false, false, true, false], 33948180),
    ([1, 0, 0, -1], [true, false, false, true, true], 33554432),
    ([1, 0, 0, -1], [true, false, true, false, true], 2097152)
  ]),
  (172, 5, [
    ([0, 1, 0, -1], [true, false, false, false, true], 33947924),
    ([0, 1, 0, -1], [true, false, false, true, true], 33554432),
    ([0, 1, 0, -1], [true, true, false, false, true], 34079232)
  ]),
  (226, 5, [
    ([0, 1, -1, 0], [true, false, false, true, false], 512),
    ([0, 1, -1, 0], [true, false, false, true, true], 33554432),
    ([0, 1, -1, 0], [true, true, false, false, true], 524800),
    ([0, 1, -1, 0], [true, true, false, true, true], 134217728)
  ]),
  (262, 5, [
    ([0, -1, 1, 0], [true, false, true, false, true], 2097152),
    ([0, -1, 1, 0], [true, true, true, false, false], 128),
    ([0, -1, 1, 0], [true, true, true, false, true], 8388608),
    ([0, -1, 1, 0], [true, true, true, true, false], 32896),
    ([0, -1, 1, 0], [true, true, true, true, true], 2147516544)
  ]),
  (268, 5, [
    ([-1, 0, 1, 0], [true, true, true, false, false], 128),
    ([-1, 0, 1, 0], [true, true, true, true, false], 32768),
    ([-1, 0, 1, 0], [true, true, true, true, true], 2147516416)
  ]),
  (322, 5, [
    ([-1, 0, 0, 1], [true, true, true, true, false], 32768),
    ([-1, 0, 0, 1], [true, true, true, true, true], 2147516416)
  ]),
  (343, 5, [
    ([0, -1, 1, 1], [true, false, true, false, false], 32),
    ([0, -1, 1, 1], [true, false, true, false, true], 2097152),
    ([0, -1, 1, 1], [true, true, true, false, false], 128),
    ([0, -1, 1, 1], [true, true, true, true, false], 32768)
  ]),
  (346, 5, []),
  (349, 5, [
    ([-1, 0, 1, 1], [true, true, true, true, false], 32768)
  ]),
  (358, 5, [
    ([-1, 1, -2, 2], [true, true, false, true, true], 134217728)
  ])
]

private lemma catalog_extra_noUniv :
    ∀ n ∈ ([166, 172, 226, 262, 268, 322, 343, 346, 349, 358] : List ℤ),
      ¬ HasUniversalRep n := by
  intro n hn
  have hmap :
      ([166, 172, 226, 262, 268, 322, 343, 346, 349, 358] : List ℤ) =
        catalogExtraNoUnivCerts.map (fun e ↦ (e.1 : ℤ)) := rfl
  rw [hmap, List.mem_map] at hn
  obtain ⟨entry, hentry, rfl⟩ := hn
  exact not_hasUniversalRep_of_list_cert catalogExtraNoUnivCerts (by decide) entry hentry

private lemma catalogUnivWitnesses_all :
    catalogUnivWitnesses.all checkUnivEntryBool = true := by
  have hall : catalogUnivWitnesses.all (fun entry ↦
      decide (1 ≤ entry.1 ∧ entry.1 % 3 = 1) &&
        isIndecomposableTraceBool entry.1
          (traceOfCodes entry.2.1 entry.2.2.1 entry.2.2.2.1) &&
        polyEqCoeffs
          (polyMulCoeffs entry.2.2.2.2
            (boolBitsToInts ((traceOfCodes entry.2.1 entry.2.2.1 entry.2.2.2.1).map Prod.snd)))
          (boolBitsToInts ((traceOfCodes entry.2.1 entry.2.2.1 entry.2.2.2.1).map Prod.fst))) =
      true := by
    decide
  simpa [checkUnivEntryBool] using hall

/-- Every integer in the `62`-element universal catalog list (`m ≤ 364`, `m ≡ 1 (mod 3)`) admits
an indecomposable universal representation. -/
theorem catalog_universalStars :
    ∀ m ∈ ([
      1, 4, 7, 10, 13, 19, 25, 28, 31, 37, 40, 55, 61, 64, 70, 73, 76, 79, 82, 85, 88, 91, 94, 100,
      109, 112, 118, 121, 163, 169, 181, 187, 190, 196, 211, 217, 220, 223, 235, 241, 244, 247, 250,
      253, 256, 271, 274, 280, 283, 289, 292, 301, 316, 319, 325, 328, 334, 337, 352, 355, 361, 364
    ] : List ℤ), ∃ p q : ℤ[X], IsIndecomposableRep m p q ∧ IsUniversalRep m p q := by
  intro m hm
  have hmap :
      ([1, 4, 7, 10, 13, 19, 25, 28, 31, 37, 40, 55, 61, 64, 70, 73, 76, 79, 82, 85, 88, 91, 94,
        100, 109, 112, 118, 121, 163, 169, 181, 187, 190, 196, 211, 217, 220, 223, 235, 241, 244,
        247, 250, 253, 256, 271, 274, 280, 283, 289, 292, 301, 316, 319, 325, 328, 334, 337, 352,
        355, 361, 364] : List ℤ) = catalogUnivWitnesses.map (fun e ↦ (e.1 : ℤ)) := rfl
  rw [hmap, List.mem_map] at hm
  obtain ⟨entry, hentry, rfl⟩ := hm
  have hall := catalogUnivWitnesses_all
  rw [List.all_eq_true] at hall
  exact univ_rep_of_checkUnivEntryBool (hall entry hentry)

/-- None of the `42` non-universal feasible integers `m ≤ 364` (`m ≡ 1 (mod 3)`) admits any
universal representation (indecomposable or decomposable). -/
theorem catalog_noUniversal :
    ∀ m ∈ ([
      22, 34, 58, 67, 97, 103, 106, 115, 166, 172, 175, 178, 184, 193, 199, 202, 205, 208, 214,
      226, 229, 232, 238, 259, 262, 265, 268, 277, 286, 295, 298, 304, 307, 310, 313, 322, 331,
      340, 343, 346, 349, 358
    ] : List ℤ), ¬ HasUniversalRep m := by
  intro m hm
  have hextra := catalog_extra_noUniv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl
  · exact twentyTwo_not_hasUniversalRep
  · exact (onlyLocal_list_line_1120 34 (by simp)).not_hasUniversalRep
  · exact (onlyLocal_list_line_1120 58 (by simp)).not_hasUniversalRep
  · exact (onlyLocal_list_line_1120 67 (by simp)).not_hasUniversalRep
  · exact (onlyLocal_list_line_1120 97 (by simp)).not_hasUniversalRep
  · exact (onlyLocal_list_line_1120 103 (by simp)).not_hasUniversalRep
  · exact (onlyLocal_list_line_1120 106 (by simp)).not_hasUniversalRep
  · exact (onlyLocal_list_line_1120 115 (by simp)).not_hasUniversalRep
  · exact hextra 166 (by simp)
  · exact hextra 172 (by simp)
  · exact (onlyLocal_list_line_1120 175 (by simp)).not_hasUniversalRep
  · exact (onlyLocal_list_line_1120 178 (by simp)).not_hasUniversalRep
  · exact (onlyLocal_list_line_1120 184 (by simp)).not_hasUniversalRep
  · exact (onlyLocal_list_line_1120 193 (by simp)).not_hasUniversalRep
  · exact (onlyLocal_list_line_1120 199 (by simp)).not_hasUniversalRep
  · exact (onlyLocal_list_line_1120 202 (by simp)).not_hasUniversalRep
  · exact (onlyLocal_list_line_1120 205 (by simp)).not_hasUniversalRep
  · exact (onlyLocal_list_line_1120 208 (by simp)).not_hasUniversalRep
  · exact (onlyLocal_list_line_1120 214 (by simp)).not_hasUniversalRep
  · exact hextra 226 (by simp)
  · exact (onlyLocal_list_line_1120 229 (by simp)).not_hasUniversalRep
  · exact (onlyLocal_list_line_1120 232 (by simp)).not_hasUniversalRep
  · exact (onlyLocal_list_line_1120 238 (by simp)).not_hasUniversalRep
  · exact (onlyLocal_list_line_1120 259 (by simp)).not_hasUniversalRep
  · exact hextra 262 (by simp)
  · exact (onlyLocal_list_line_1120 265 (by simp)).not_hasUniversalRep
  · exact hextra 268 (by simp)
  · exact (onlyLocal_list_line_1120 277 (by simp)).not_hasUniversalRep
  · exact (onlyLocal_list_line_1120 286 (by simp)).not_hasUniversalRep
  · exact (onlyLocal_list_line_1120 295 (by simp)).not_hasUniversalRep
  · exact (onlyLocal_list_line_1120 298 (by simp)).not_hasUniversalRep
  · exact (onlyLocal_list_line_1120 304 (by simp)).not_hasUniversalRep
  · exact (onlyLocal_list_line_1120 307 (by simp)).not_hasUniversalRep
  · exact (onlyLocal_list_line_1120 310 (by simp)).not_hasUniversalRep
  · exact (onlyLocal_list_line_1120 313 (by simp)).not_hasUniversalRep
  · exact hextra 322 (by simp)
  · exact (onlyLocal_list_line_1120 331 (by simp)).not_hasUniversalRep
  · exact (onlyLocal_list_line_1120 340 (by simp)).not_hasUniversalRep
  · exact hextra 343 (by simp)
  · exact hextra 346 (by simp)
  · exact hextra 349 (by simp)
  · exact hextra 358 (by simp)

/-- Every integer in the `79`-element local catalog list (`m ≤ 364`, `m ≡ 1 (mod 3)`) admits an
indecomposable local representation. -/
theorem catalog_localStars :
    ∀ m ∈ ([
      22, 31, 34, 37, 58, 64, 67, 70, 76, 85, 88, 94, 97, 103, 106, 109, 112, 115, 118, 166, 169,
      172, 175, 178, 184, 187, 190, 193, 196, 199, 202, 205, 208, 211, 214, 220, 223, 226, 229, 232,
      238, 247, 250, 253, 256, 259, 262, 265, 268, 271, 274, 277, 280, 283, 286, 292, 295, 298, 301,
      304, 307, 310, 313, 316, 319, 322, 325, 328, 331, 334, 337, 340, 343, 346, 349, 352, 355, 358,
      361
    ] : List ℤ), ∃ p q : ℤ[X], IsIndecomposableRep m p q ∧ IsLocalRep m p q := by
  intro m hm
  have hmap :
      ([22, 31, 34, 37, 58, 64, 67, 70, 76, 85, 88, 94, 97, 103, 106, 109, 112, 115, 118, 166, 169,
        172, 175, 178, 184, 187, 190, 193, 196, 199, 202, 205, 208, 211, 214, 220, 223, 226, 229,
        232, 238, 247, 250, 253, 256, 259, 262, 265, 268, 271, 274, 277, 280, 283, 286, 292, 295,
        298, 301, 304, 307, 310, 313, 316, 319, 322, 325, 328, 331, 334, 337, 340, 343, 346, 349,
        352, 355, 358, 361] : List ℤ) = catalogLocalWitnesses.map (fun e ↦ (e.1 : ℤ)) := rfl
  rw [hmap, List.mem_map] at hm
  obtain ⟨entry, hentry, rfl⟩ := hm
  have hall : catalogLocalWitnesses.all checkLocalEntryBool = true := by decide
  rw [List.all_eq_true] at hall
  exact local_rep_of_checkLocalEntryBool (hall entry hentry)

/-- Every one of the `42` non-universal feasible integers `m ≤ 364` (`m ≡ 1 (mod 3)`) admits only
local representations (both indecomposable and decomposable). -/
theorem catalog_onlyLocal :
    ∀ m ∈ ([
      22, 34, 58, 67, 97, 103, 106, 115, 166, 172, 175, 178, 184, 193, 199, 202, 205, 208, 214,
      226, 229, 232, 238, 259, 262, 265, 268, 277, 286, 295, 298, 304, 307, 310, 313, 322, 331,
      340, 343, 346, 349, 358
    ] : List ℤ), HasOnlyLocalReps m := by
  intro m hm
  have hnu := catalog_noUniversal m hm
  have hmem :
      m ∈ ([
        22, 31, 34, 37, 58, 64, 67, 70, 76, 85, 88, 94, 97, 103, 106, 109, 112, 115, 118, 166, 169,
        172, 175, 178, 184, 187, 190, 193, 196, 199, 202, 205, 208, 211, 214, 220, 223, 226, 229,
        232, 238, 247, 250, 253, 256, 259, 262, 265, 268, 271, 274, 277, 280, 283, 286, 292, 295,
        298, 301, 304, 307, 310, 313, 316, 319, 322, 325, 328, 331, 334, 337, 340, 343, 346, 349,
        352, 355, 358, 361
      ] : List ℤ) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
    rcases hm with h | h | h | h | h | h | h | h | h | h | h | h |
        h | h | h | h | h | h | h | h | h | h | h | h |
        h | h | h | h | h | h | h | h | h | h | h | h |
        h | h | h | h | h | h <;> simp [h]
  obtain ⟨p, q, -, hloc⟩ := catalog_localStars m hmem
  exact hasOnlyLocalReps_of_rep_of_not_hasUniversalRep hloc.toRep hnu

/-- Every one of the `24` exclusively-universal feasible integers `m ≤ 364` (`m ≡ 1 (mod 3)`) has
only universal representations (and no local representation, indecomposable or decomposable). -/
theorem catalog_noLocal :
    ∀ m ∈ ([
      1, 4, 7, 10, 13, 19, 25, 28, 40, 55, 61, 73, 79, 82, 91, 100, 121, 163, 181, 217, 235, 241,
      244, 364
    ] : List ℤ), HasOnlyUniversalReps m := by
  intro m hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hasOnlyUniversalReps_specialFamilies_le_121 1 (by simp)
  · exact hasOnlyUniversalReps_specialFamilies_le_121 4 (by simp)
  · exact hasOnlyUniversalReps_specialFamilies_le_121 7 (by simp)
  · exact hasOnlyUniversalReps_specialFamilies_le_121 10 (by simp)
  · exact hasOnlyUniversalReps_specialFamilies_le_121 13 (by simp)
  · exact hasOnlyUniversalReps_specialFamilies_le_121 19 (by simp)
  · exact hasOnlyUniversalReps_specialFamilies_le_121 25 (by simp)
  · exact hasOnlyUniversalReps_specialFamilies_le_121 28 (by simp)
  · exact hasOnlyUniversalReps_specialFamilies_le_121 40 (by simp)
  · exact hasOnlyUniversalReps_specialFamilies_le_121 55 (by simp)
  · exact hasOnlyUniversalReps_specialFamilies_le_121 61 (by simp)
  · exact hasOnlyUniversalReps_specialFamilies_le_121 73 (by simp)
  · exact hasOnlyUniversalReps_specialFamilies_le_121 79 (by simp)
  · exact hasOnlyUniversalReps_specialFamilies_le_121 82 (by simp)
  · exact hasOnlyUniversalReps_specialFamilies_le_121 91 (by simp)
  · exact hundred_onlyUniversal.1
  · exact hasOnlyUniversalReps_specialFamilies_le_121 121 (by simp)
  · simpa using hasOnlyUniversalReps_three_pow_sub_add_one (r := 5) (s := 4) (by decide) (by decide)
  · exact oneEightyOne_onlyUniversal.1
  · simpa using hasOnlyUniversalReps_three_pow_sub_add_one (r := 5) (s := 3) (by decide) (by decide)
  · simpa using hasOnlyUniversalReps_three_pow_sub_add_one (r := 5) (s := 2) (by decide) (by decide)
  · simpa using hasOnlyUniversalReps_three_pow_sub_add_one (r := 5) (s := 1) (by decide) (by decide)
  · simpa using hasOnlyUniversalReps_three_pow_add_one (r := 5) (by decide)
  · have h := hasOnlyUniversalReps_geomSum 5 (by decide : 1 ≤ 1)
    norm_num [Finset.sum_range_succ] at h
    exact h

/-- For `m = 289` (the single feasible integer `m ≤ 364` whose local representability remains open),
`289` admits an indecomposable universal representation, namely
`(X^10 + X^9 + X^7 + 1)/(X^5 + X^3 + X^2 + 1) = 80920/280`. -/
theorem catalog_289_universal :
    ∃ p q : ℤ[X], IsIndecomposableRep 289 p q ∧ IsUniversalRep 289 p q :=
  catalog_universalStars 289 (by simp)

/-- **Combined catalog summary (`m ≤ 364`)**: classifies the `104` feasible integers
`m ≡ 1 (mod 3)` up to `364` across indecomposable universal witnesses (`62`), non-universal
entries (`42`), indecomposable local witnesses (`79`), exclusively universal entries (`24`), and
the open-local entry `289`, together with representability of every feasible integer `m ≤ 364`. -/
theorem catalog_of_knowledge :
    (∀ m : ℕ, m ≤ 364 →
      (((∃ r : ℤ, (m : ℝ) ∈ feasibleInterval r) ∧ m % 3 = 1) ↔ m ∈ catalogFeasibleList)) ∧
    (∀ m ∈ catalogFeasibleList, (m : ℤ) ∈ ternaryQuotientSet) ∧
    (∀ m ∈ ([
      1, 4, 7, 10, 13, 19, 25, 28, 31, 37, 40, 55, 61, 64, 70, 73, 76, 79, 82, 85, 88, 91, 94, 100,
      109, 112, 118, 121, 163, 169, 181, 187, 190, 196, 211, 217, 220, 223, 235, 241, 244, 247, 250,
      253, 256, 271, 274, 280, 283, 289, 292, 301, 316, 319, 325, 328, 334, 337, 352, 355, 361, 364
    ] : List ℤ), ∃ p q : ℤ[X], IsIndecomposableRep m p q ∧ IsUniversalRep m p q) ∧
    (∀ m ∈ ([
      22, 34, 58, 67, 97, 103, 106, 115, 166, 172, 175, 178, 184, 193, 199, 202, 205, 208, 214,
      226, 229, 232, 238, 259, 262, 265, 268, 277, 286, 295, 298, 304, 307, 310, 313, 322, 331,
      340, 343, 346, 349, 358
    ] : List ℤ), ¬ HasUniversalRep m) ∧
    (∀ m ∈ ([
      22, 31, 34, 37, 58, 64, 67, 70, 76, 85, 88, 94, 97, 103, 106, 109, 112, 115, 118, 166, 169,
      172, 175, 178, 184, 187, 190, 193, 196, 199, 202, 205, 208, 211, 214, 220, 223, 226, 229, 232,
      238, 247, 250, 253, 256, 259, 262, 265, 268, 271, 274, 277, 280, 283, 286, 292, 295, 298, 301,
      304, 307, 310, 313, 316, 319, 322, 325, 328, 331, 334, 337, 340, 343, 346, 349, 352, 355, 358,
      361
    ] : List ℤ), ∃ p q : ℤ[X], IsIndecomposableRep m p q ∧ IsLocalRep m p q) ∧
    (∀ m ∈ ([
      1, 4, 7, 10, 13, 19, 25, 28, 40, 55, 61, 73, 79, 82, 91, 100, 121, 163, 181, 217, 235, 241,
      244, 364
    ] : List ℤ), HasOnlyUniversalReps m) := by
  refine ⟨mem_catalogFeasibleList_iff, fun m hm ↦ ?_, catalog_universalStars, catalog_noUniversal,
    catalog_localStars, catalog_noLocal⟩
  by_cases hu : m ∈ catalogUnivWitnesses.map Prod.fst
  · rw [List.mem_map] at hu
    obtain ⟨entry, hentry, rfl⟩ := hu
    have hmap : (entry.1 : ℤ) ∈ catalogUnivWitnesses.map (fun e ↦ (e.1 : ℤ)) :=
      List.mem_map_of_mem hentry
    obtain ⟨p, q, hind, _⟩ := catalog_universalStars (entry.1 : ℤ) hmap
    exact hind.toRep.mem_ternaryQuotientSet
  · have hnu : (m : ℤ) ∈ ([
        22, 34, 58, 67, 97, 103, 106, 115, 166, 172, 175, 178, 184, 193, 199, 202, 205, 208, 214,
        226, 229, 232, 238, 259, 262, 265, 268, 277, 286, 295, 298, 304, 307, 310, 313, 322, 331,
        340, 343, 346, 349, 358
      ] : List ℤ) := by
      have hall_check :
          catalogFeasibleList.all (fun x ↦
            (catalogUnivWitnesses.map Prod.fst).contains x ||
              [22, 34, 58, 67, 97, 103, 106, 115, 166, 172, 175, 178, 184, 193, 199, 202, 205,
               208, 214, 226, 229, 232, 238, 259, 262, 265, 268, 277, 286, 295, 298, 304, 307, 310,
               313, 322, 331, 340, 343, 346, 349, 358].contains x) = true := by
        decide
      rw [List.all_eq_true] at hall_check
      have hx := hall_check m hm
      simp only [Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hx
      rcases hx with hu' | hnu'
      · exact absurd hu' hu
      · exact List.mem_map_of_mem hnu'
    exact (catalog_onlyLocal (m : ℤ) hnu).mem_ternaryQuotientSet

end CatalogOfKnowledge

/-! ### Section 1: Minimality of `529, 592, 601, 616` -/

section Minimality

private def repWitnesses487To615 : List (ℕ × ℕ × ℕ × ℕ) := [
  (487, 12, 2079, 63), (490, 15, 16947, 497), (493, 10, 525, 15), (496, 14, 9021, 249),
  (499, 14, 8951, 241), (502, 12, 2165, 59), (505, 9, 259, 7), (508, 14, 9171, 237),
  (511, 9, 273, 7), (514, 9, 287, 7), (517, 12, 2503, 61), (520, 13, 4845, 119),
  (523, 13, 4637, 113), (526, 13, 4863, 113), (532, 9, 315, 7), (535, 10, 539, 13),
  (538, 17, 69929, 1687), (541, 10, 565, 13), (544, 11, 1059, 25), (547, 8, 129, 3),
  (550, 8, 135, 3), (553, 13, 5447, 121), (556, 8, 141, 3), (559, 10, 617, 13),
  (562, 13, 4683, 101), (565, 10, 705, 15), (568, 8, 147, 3), (571, 11, 1259, 25),
  (574, 8, 153, 3), (577, 8, 159, 3), (580, 12, 2895, 57), (583, 14, 12245, 235),
  (586, 9, 371, 7), (589, 26, 43936547, 885853), (595, 16, 44605, 869), (598, 10, 679, 13),
  (604, 15, 22807, 443), (607, 13, 5151, 97), (610, 8, 165, 3), (613, 10, 721, 13)
]

private lemma mem_ternaryQuotientSet_of_le_615 {n : ℕ} (hn_le : n ≤ 615) (hn3 : n % 3 = 1)
    (hfeas : ∃ r : ℤ, (n : ℝ) ∈ feasibleInterval r)
    (hne : n ≠ 529 ∧ n ≠ 592 ∧ n ≠ 601 ∧ n ≠ 616) :
    (n : ℤ) ∈ ternaryQuotientSet := by
  by_cases hn364 : n ≤ 364
  · have hmem : n ∈ catalogFeasibleList := (mem_catalogFeasibleList_iff n hn364).mp ⟨hfeas, hn3⟩
    exact catalog_of_knowledge.2.1 n hmem
  · have hn_ge_487 : 487 ≤ n := by
      by_contra hlt
      have hlo : (3 : ℤ) ^ (5 + 1) ≤ 2 * (n : ℤ) := by omega
      have hhi : (n : ℤ) ≤ 2 * (3 : ℤ) ^ 5 := by omega
      obtain ⟨r, hr⟩ := hfeas
      exact mem_feasibleInterval_gap_between hlo hhi r hr
    have hmem_rep : n ∈ repWitnesses487To615.map Prod.fst := by
      have hall :
          (((List.range 43).map fun k ↦ 3 * (k + 162) + 1).filter fun k ↦
            decide (k ≠ 529 ∧ k ≠ 592 ∧ k ≠ 601)) =
            repWitnesses487To615.map Prod.fst := by
        decide
      rw [← hall, List.mem_filter, List.mem_map]
      refine ⟨⟨n / 3 - 162, List.mem_range.mpr (by omega), by omega⟩, ?_⟩
      exact decide_eq_true ⟨hne.1, hne.2.1, hne.2.2.1⟩
    rw [List.mem_map] at hmem_rep
    obtain ⟨entry, hentry, rfl⟩ := hmem_rep
    have hcheck : repWitnesses487To615.all checkRepEntryBool = true := by decide
    rw [List.all_eq_true] at hcheck
    exact mem_ternaryQuotientSet_of_checkRepEntryBool (hcheck entry hentry)

/-- **Smallest counterexamples to feasibility**: among integers `m ≤ 616` satisfying
`m ≡ 1 (mod 3)` and lying in `⋃_{r ∈ ℤ} I_r`, the non-representable integers are precisely
`529, 592, 601`, and `616`. -/
theorem smallest_nonRepresentable_le_616 {m : ℤ} (hm : m ≤ 616) (hmod : m ≡ 1 [ZMOD 3])
    (hfeas : ∃ r : ℤ, (m : ℝ) ∈ feasibleInterval r) :
    m ∉ ternaryQuotientSet ↔ m = 529 ∨ m = 592 ∨ m = 601 ∨ m = 616 := by
  obtain ⟨r, hr⟩ := hfeas
  have hm_pos : 0 < m := (nonneg_of_int_mem_feasibleInterval hr).1
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hm_pos.le
  constructor
  · intro hnot
    by_contra hne
    have hn_ne : n ≠ 529 ∧ n ≠ 592 ∧ n ≠ 601 ∧ n ≠ 616 := by omega
    have hn_le : n ≤ 615 := by omega
    have hn3 : n % 3 = 1 := by
      change ((n : ℤ) % 3) = 1 % 3 at hmod
      omega
    exact hnot (mem_ternaryQuotientSet_of_le_615 hn_le hn3 ⟨r, hr⟩ hn_ne)
  · intro hor
    rcases hor with h | h | h | h
    · have : (n : ℤ) = 529 := h; rw [this]; exact notMem_ternaryQuotientSet_529
    · have : (n : ℤ) = 592 := h; rw [this]; exact notMem_ternaryQuotientSet_592
    · have : (n : ℤ) = 601 := h; rw [this]; exact notMem_ternaryQuotientSet_601
    · have : (n : ℤ) = 616 := h; rw [this]; exact notMem_ternaryQuotientSet_616

end Minimality

end Papers.arxiv_2308_07252
