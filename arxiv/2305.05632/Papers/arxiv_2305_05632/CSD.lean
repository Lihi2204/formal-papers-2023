module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benedek Kovács, Zoltán Lóránt Nagy,
   "Avoiding intersections of given size in finite affine spaces AG(n,2)", arXiv:2305.05632v3,
   https://arxiv.org/abs/2305.05632, DOI: https://doi.org/10.1016/j.jcta.2024.105959. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Data.Nat.Popcount
public import Mathlib.Data.Nat.Digits.Defs

import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic.Ring

/-!
# Canonical Signed-Digit Representations and Subadditivity

This module formalizes the binary digit-sum and canonical signed-digit (CSD / non-adjacent form)
core used in `arXiv:2305.05632v3` under standard Lean axioms: signed-digit lists, canonical
representations `intToCSD`, the CSD weight `csdWeight` ($s_2^*$), right-to-left binary run
replacement, uniqueness, the nonzero block bijection, weight minimality, and subadditivity over
finite sums.

## Main declarations

* `Papers.arxiv_2305_05632.popcount_sum_le`: subadditivity of `Nat.popcount` over finite sums.
* `Papers.arxiv_2305_05632.SignedDigit`, `Papers.arxiv_2305_05632.evalSignedDigits`,
  `Papers.arxiv_2305_05632.signedWeight`, `Papers.arxiv_2305_05632.IsNonAdjacent`,
  `Papers.arxiv_2305_05632.IsCSD`, `Papers.arxiv_2305_05632.intToCSD`,
  `Papers.arxiv_2305_05632.csdWeight`: signed-digit carriers, CSD representation, and $s_2^*(z)$.
* `Papers.arxiv_2305_05632.natToCSDViaRuns`, `Papers.arxiv_2305_05632.intToCSDViaRuns`,
  `Papers.arxiv_2305_05632.csdBlockEquiv`: binary run replacement and nonzero block bijection.
* `Papers.arxiv_2305_05632.csdWeight_le_signedWeight`,
  `Papers.arxiv_2305_05632.csdWeight_add_le`, `Papers.arxiv_2305_05632.csdWeight_sum_le`:
  minimality and subadditivity of $s_2^*$.

## Source correspondence

* Lemma 3.5 (`bin_sum`, `main.tex`, lines 400–401): `popcount_sum_le`.
* Proposition 3.7 (`CSD_properties`, `main.tex`, lines 425–433):
  `natToCSDViaRuns_eq_intToCSD`, `isCSD_intToCSD`, `evalSignedDigits_intToCSD`, `isCSD_unique`,
  `csdBlockEquiv`, `csdWeight_le_signedWeight`.
* Lemma 3.8 (`CSDbin_sum`, `main.tex`, lines 452–453): `csdWeight_add_le`,
  `csdWeight_sum_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_05632

/-! ### Binary Hamming weight subadditivity -/

/-- The binary digit sum `Nat.popcount` is subadditive over any finite sum of natural numbers. -/
theorem popcount_sum_le {ι : Type*} (s : Finset ι) (a : ι → ℕ) :
    (∑ i ∈ s, a i).popcount ≤ ∑ i ∈ s, (a i).popcount := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j t hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact (Nat.popcount_add_le (a j) (∑ i ∈ t, a i)).trans (Nat.add_le_add_left ih _)

/-! ### Signed-digit and canonical signed-digit (CSD) representations -/

/-- The three digits `-1`, `0`, `+1` of the binary signed-digit number system. -/
inductive SignedDigit : Type
  | neg | zero | pos
  deriving DecidableEq, Repr

/-- Integer value `-1`, `0`, or `1` of a `SignedDigit`. -/
def SignedDigit.toInt : SignedDigit → ℤ
  | .neg => -1 | .zero => 0 | .pos => 1

/-- Unapplied definition of `SignedDigit.toInt`. -/
theorem SignedDigit.toInt_def :
    SignedDigit.toInt = fun d ↦ match d with | .neg => -1 | .zero => 0 | .pos => 1 := by rfl

@[simp] theorem SignedDigit.toInt_neg : SignedDigit.neg.toInt = -1 := by rfl
@[simp] theorem SignedDigit.toInt_zero : SignedDigit.zero.toInt = 0 := by rfl
@[simp] theorem SignedDigit.toInt_pos : SignedDigit.pos.toInt = 1 := by rfl

/-- Sign negation on `SignedDigit`, swapping `.neg` and `.pos` and fixing `.zero`. -/
def SignedDigit.negate : SignedDigit → SignedDigit
  | .neg => .pos | .zero => .zero | .pos => .neg

/-- Unapplied definition of `SignedDigit.negate`. -/
theorem SignedDigit.negate_def :
    SignedDigit.negate = fun d ↦ match d with | .neg => .pos | .zero => .zero | .pos => .neg := by
  rfl

@[simp] theorem SignedDigit.negate_neg : SignedDigit.neg.negate = .pos := by rfl
@[simp] theorem SignedDigit.negate_zero : SignedDigit.zero.negate = .zero := by rfl
@[simp] theorem SignedDigit.negate_pos : SignedDigit.pos.negate = .neg := by rfl
@[simp] theorem SignedDigit.negate_negate (d : SignedDigit) : d.negate.negate = d := by
  cases d <;> rfl
@[simp] theorem SignedDigit.toInt_negate (d : SignedDigit) : d.negate.toInt = -d.toInt := by
  cases d <;> rfl
@[simp] theorem SignedDigit.negate_eq_zero_iff {d : SignedDigit} :
    d.negate = .zero ↔ d = .zero := by
  cases d <;> simp
@[simp] theorem SignedDigit.toInt_eq_zero_iff {d : SignedDigit} : d.toInt = 0 ↔ d = .zero := by
  cases d <;> decide

/-- Evaluates a least-significant-bit-first list of signed digits in base `2`. -/
def evalSignedDigits : List SignedDigit → ℤ
  | [] => 0
  | d :: ds => d.toInt + 2 * evalSignedDigits ds

/-- Unapplied characterization of `evalSignedDigits` via `List.foldr`. -/
theorem evalSignedDigits_def :
    evalSignedDigits = List.foldr (fun d acc ↦ d.toInt + 2 * acc) 0 := by
  ext ds; induction ds with
  | nil => rfl
  | cons d ds ih => exact congrArg (fun x ↦ d.toInt + 2 * x) ih

@[simp] theorem evalSignedDigits_nil : evalSignedDigits [] = 0 := by rfl
@[simp] theorem evalSignedDigits_cons (d : SignedDigit) (ds : List SignedDigit) :
    evalSignedDigits (d :: ds) = d.toInt + 2 * evalSignedDigits ds := by rfl

/-- Base-`2` evaluation of concatenated LSB-first signed-digit lists. -/
theorem evalSignedDigits_append (ds₁ ds₂ : List SignedDigit) :
    evalSignedDigits (ds₁ ++ ds₂) =
      evalSignedDigits ds₁ + (2 : ℤ) ^ ds₁.length * evalSignedDigits ds₂ := by
  induction ds₁ with
  | nil => simp
  | cons d ds₁ ih =>
    simp only [List.cons_append, evalSignedDigits_cons, List.length_cons, pow_succ, ih]; ring

/-- Negating every digit negates the evaluated integer. -/
@[simp] theorem evalSignedDigits_map_negate (ds : List SignedDigit) :
    evalSignedDigits (ds.map SignedDigit.negate) = -evalSignedDigits ds := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    simp only [List.map_cons, evalSignedDigits_cons, SignedDigit.toInt_negate, ih]; ring

/-- Number of nonzero digits in a signed-digit list. -/
def signedWeight (ds : List SignedDigit) : ℕ := ds.countP (fun d ↦ d ≠ .zero)

/-- Unapplied definition of `signedWeight`. -/
theorem signedWeight_def :
    signedWeight = fun ds : List SignedDigit ↦ ds.countP (fun d ↦ d ≠ .zero) := by rfl

theorem signedWeight_eq_countP (ds : List SignedDigit) :
    signedWeight ds = ds.countP (fun d ↦ d ≠ .zero) := by rfl

@[simp] theorem signedWeight_nil : signedWeight [] = 0 := by rfl
@[simp] theorem signedWeight_cons (d : SignedDigit) (ds : List SignedDigit) :
    signedWeight (d :: ds) = (if d = .zero then 0 else 1) + signedWeight ds := by
  cases d <;> simp [signedWeight, Nat.add_comm]
@[simp] theorem signedWeight_append (ds₁ ds₂ : List SignedDigit) :
    signedWeight (ds₁ ++ ds₂) = signedWeight ds₁ + signedWeight ds₂ := by
  simp [signedWeight, List.countP_append]
@[simp] theorem signedWeight_map_negate (ds : List SignedDigit) :
    signedWeight (ds.map SignedDigit.negate) = signedWeight ds := by
  induction ds with | nil => rfl | cons d ds ih => cases d <;> simp [ih]

/-- Non-adjacency predicate: no two consecutive signed digits are both nonzero. -/
def IsNonAdjacent : List SignedDigit → Prop
  | [] | [_] => True
  | d₁ :: d₂ :: ds => (d₁ = .zero ∨ d₂ = .zero) ∧ IsNonAdjacent (d₂ :: ds)

/-- Unapplied characterization of `IsNonAdjacent`. -/
theorem isNonAdjacent_def :
    IsNonAdjacent = fun ds ↦ ∀ i : ℕ, (hi : i + 1 < ds.length) →
      ds[i] = .zero ∨ ds[i + 1] = .zero := by
  ext ds; induction ds with
  | nil => simp [IsNonAdjacent]
  | cons d₁ tail ih =>
    cases tail with
    | nil => simp only [IsNonAdjacent, List.length_singleton, true_iff]; omega
    | cons d₂ ds =>
      simp only [IsNonAdjacent, ih]
      refine ⟨fun ⟨h0, hr⟩ i hi ↦ ?_, fun h ↦ ⟨h 0 (by simp), fun j hj ↦ h (j + 1) (by
        simpa using hj)⟩⟩
      cases i with | zero => exact h0 | succ j => exact hr j (by simpa using hi)

@[simp] theorem isNonAdjacent_nil : IsNonAdjacent [] := trivial
@[simp] theorem isNonAdjacent_singleton (d : SignedDigit) : IsNonAdjacent [d] := trivial
@[simp] theorem isNonAdjacent_cons_cons (d₁ d₂ : SignedDigit) (ds : List SignedDigit) :
    IsNonAdjacent (d₁ :: d₂ :: ds) ↔ (d₁ = .zero ∨ d₂ = .zero) ∧ IsNonAdjacent (d₂ :: ds) := by
  rfl

/-- Digitwise negation preserves non-adjacency. -/
theorem IsNonAdjacent.map_negate {ds : List SignedDigit} (h : IsNonAdjacent ds) :
    IsNonAdjacent (ds.map SignedDigit.negate) := by
  induction ds with
  | nil => simp
  | cons d₁ tail ih =>
    cases tail with
    | nil => simp
    | cons d₂ ds =>
      rcases h with ⟨h0, hrest⟩
      exact ⟨by rcases h0 with rfl | rfl <;> simp, ih hrest⟩

/-- Canonical signed-digit (CSD) predicate: non-adjacent with no trailing most-significant zero. -/
def IsCSD (ds : List SignedDigit) : Prop := IsNonAdjacent ds ∧ ds.getLast? ≠ some .zero

/-- Unapplied definition of `IsCSD`. -/
theorem isCSD_def :
    IsCSD = fun ds : List SignedDigit ↦ IsNonAdjacent ds ∧ ds.getLast? ≠ some .zero := by rfl

@[simp] theorem isCSD_iff {ds : List SignedDigit} :
    IsCSD ds ↔ IsNonAdjacent ds ∧ ds.getLast? ≠ some .zero := by rfl

theorem isCSD_nil : IsCSD [] := by simp

/-- Digitwise negation preserves the CSD property. -/
theorem IsCSD.map_negate {ds : List SignedDigit} (h : IsCSD ds) :
    IsCSD (ds.map SignedDigit.negate) := by
  rw [isCSD_iff] at h ⊢
  refine ⟨h.1.map_negate, fun hlast ↦ ?_⟩
  rw [List.getLast?_map] at hlast
  cases hget : ds.getLast? with
  | none => simp [hget] at hlast
  | some d =>
    simp only [hget, Option.map_some, Option.some.injEq, SignedDigit.negate_eq_zero_iff] at hlast
    exact h.2 (hget.trans (congrArg some hlast))

/-- Canonical signed-digit (CSD) representation of an integer `z`, LSB-first. -/
def intToCSD (z : ℤ) : List SignedDigit :=
  if z = 0 then []
  else if z % 2 = 0 then .zero :: intToCSD (z / 2)
  else if z % 4 = 1 then
    if z = 1 then [.pos] else .pos :: .zero :: intToCSD ((z - 1) / 4)
  else
    if z = -1 then [.neg] else .neg :: .zero :: intToCSD ((z + 1) / 4)
termination_by z.natAbs
decreasing_by all_goals omega

/-- Unfolding equation for `intToCSD`. -/
theorem intToCSD_def (z : ℤ) :
    intToCSD z =
      if z = 0 then []
      else if z % 2 = 0 then .zero :: intToCSD (z / 2)
      else if z % 4 = 1 then
        if z = 1 then [.pos] else .pos :: .zero :: intToCSD ((z - 1) / 4)
      else
        if z = -1 then [.neg] else .neg :: .zero :: intToCSD ((z + 1) / 4) := by
  rw [intToCSD]

@[simp] theorem intToCSD_zero : intToCSD 0 = [] := by rw [intToCSD]; simp
@[simp] theorem intToCSD_one : intToCSD 1 = [.pos] := by rw [intToCSD]; decide
@[simp] theorem intToCSD_neg_one : intToCSD (-1) = [.neg] := by rw [intToCSD]; decide

theorem intToCSD_two_mul {z : ℤ} (hz : z ≠ 0) :
    intToCSD (2 * z) = .zero :: intToCSD z := by
  rw [intToCSD]
  simp [show 2 * z ≠ 0 by omega, show (2 * z) % 2 = 0 by omega, show (2 * z) / 2 = z by omega]

theorem intToCSD_four_mul_add_one {q : ℤ} (hq : q ≠ 0) :
    intToCSD (4 * q + 1) = .pos :: .zero :: intToCSD q := by
  rw [intToCSD]
  split_ifs <;> first | omega | exact congrArg _ (congrArg _ (congrArg intToCSD (by omega)))

theorem intToCSD_four_mul_sub_one {q : ℤ} (hq : q ≠ 0) :
    intToCSD (4 * q - 1) = .neg :: .zero :: intToCSD q := by
  rw [intToCSD]
  split_ifs <;> first | omega | exact congrArg _ (congrArg _ (congrArg intToCSD (by omega)))

@[simp] theorem intToCSD_eq_nil_iff {z : ℤ} : intToCSD z = [] ↔ z = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ intToCSD_zero⟩
  rw [intToCSD] at h; split_ifs at h; assumption

private lemma csd_induction {P : ℤ → Prop} (h0 : P 0) (h1 : P 1) (hn1 : P (-1))
    (heven : ∀ q, q ≠ 0 → P q → P (2 * q))
    (hmod1 : ∀ q, q ≠ 0 → P q → P (4 * q + 1))
    (hmod3 : ∀ q, q ≠ 0 → P q → P (4 * q - 1)) (z : ℤ) : P z := by
  induction h : z.natAbs using Nat.strong_induction_on generalizing z with
  | _ k ih =>
    subst h
    by_cases hz : z = 0; · exact hz ▸ h0
    by_cases hev : z % 2 = 0
    · obtain ⟨q, rfl⟩ : ∃ q, z = 2 * q := ⟨z / 2, by omega⟩
      exact heven q (by omega) (ih q.natAbs (by omega) q rfl)
    · by_cases hm4 : z % 4 = 1
      · by_cases hz1 : z = 1; · exact hz1 ▸ h1
        obtain ⟨q, rfl⟩ : ∃ q, z = 4 * q + 1 := ⟨(z - 1) / 4, by omega⟩
        exact hmod1 q (by omega) (ih q.natAbs (by omega) q rfl)
      · by_cases hzn1 : z = -1; · exact hzn1 ▸ hn1
        obtain ⟨q, rfl⟩ : ∃ q, z = 4 * q - 1 := ⟨(z + 1) / 4, by omega⟩
        exact hmod3 q (by omega) (ih q.natAbs (by omega) q rfl)

theorem intToCSD_neg (z : ℤ) : intToCSD (-z) = (intToCSD z).map SignedDigit.negate := by
  induction z using csd_induction with
  | h0 | h1 | hn1 => simp
  | heven q hq ih =>
    rw [show -(2 * q) = 2 * (-q) by ring, intToCSD_two_mul (by omega), intToCSD_two_mul hq,
      List.map_cons, SignedDigit.negate_zero, ih]
  | hmod1 q hq ih =>
    rw [show -(4 * q + 1) = 4 * (-q) - 1 by ring, intToCSD_four_mul_sub_one (by omega),
      intToCSD_four_mul_add_one hq, List.map_cons, List.map_cons, SignedDigit.negate_pos,
      SignedDigit.negate_zero, ih]
  | hmod3 q hq ih =>
    rw [show -(4 * q - 1) = 4 * (-q) + 1 by ring, intToCSD_four_mul_add_one (by omega),
      intToCSD_four_mul_sub_one hq, List.map_cons, List.map_cons, SignedDigit.negate_neg,
      SignedDigit.negate_zero, ih]

/-- The canonical signed-digit weight $s_2^*(z)$, counting nonzero digits in `intToCSD z`. -/
def csdWeight (z : ℤ) : ℕ := signedWeight (intToCSD z)

/-- Unapplied definition of `csdWeight`. -/
theorem csdWeight_def : csdWeight = fun z : ℤ ↦ signedWeight (intToCSD z) := by rfl

theorem csdWeight_apply (z : ℤ) : csdWeight z = signedWeight (intToCSD z) := by rfl

@[simp] theorem csdWeight_zero : csdWeight 0 = 0 := by simp [csdWeight]
@[simp] theorem csdWeight_one : csdWeight 1 = 1 := by simp [csdWeight]
theorem csdWeight_neg_one : csdWeight (-1) = 1 := by simp [csdWeight]
@[simp] theorem csdWeight_neg (z : ℤ) : csdWeight (-z) = csdWeight z := by
  simp [csdWeight, intToCSD_neg]

@[simp] theorem csdWeight_two_mul (z : ℤ) : csdWeight (2 * z) = csdWeight z := by
  by_cases hz : z = 0; · subst hz; simp
  simp [csdWeight, intToCSD_two_mul hz]

theorem csdWeight_four_mul_add_one (q : ℤ) : csdWeight (4 * q + 1) = csdWeight q + 1 := by
  by_cases hq : q = 0; · subst hq; simp
  simp [csdWeight, intToCSD_four_mul_add_one hq, Nat.add_comm]

theorem csdWeight_four_mul_sub_one (q : ℤ) : csdWeight (4 * q - 1) = csdWeight q + 1 := by
  by_cases hq : q = 0; · subst hq; simp
  simp [csdWeight, intToCSD_four_mul_sub_one hq, Nat.add_comm]

theorem csdWeight_two_mul_add_one (z : ℤ) :
    csdWeight (2 * z + 1) =
      if z % 2 = 0 then csdWeight (z / 2) + 1 else csdWeight ((z + 1) / 2) + 1 := by
  split_ifs with h
  · obtain ⟨q, rfl⟩ : ∃ q, z = 2 * q := ⟨z / 2, by omega⟩
    rw [show 2 * (2 * q) + 1 = 4 * q + 1 by ring, show (2 * q) / 2 = q by omega,
      csdWeight_four_mul_add_one]
  · obtain ⟨q, _⟩ : ∃ q, z = 2 * q - 1 := ⟨(z + 1) / 2, by omega⟩
    rw [show 2 * z + 1 = 4 * q - 1 by omega, show (z + 1) / 2 = q by omega,
      csdWeight_four_mul_sub_one]

@[simp] theorem csdWeight_two_pow (k : ℕ) : csdWeight ((2 : ℤ) ^ k) = 1 := by
  induction k with | zero => simp | succ k ih => rw [pow_succ', csdWeight_two_mul, ih]

@[simp] theorem csdWeight_eq_zero_iff {z : ℤ} : csdWeight z = 0 ↔ z = 0 := by
  induction z using csd_induction with
  | h0 | h1 | hn1 => simp
  | heven q hq ih => simp [csdWeight_two_mul, ih, hq]
  | hmod1 q _ _ => rw [csdWeight_four_mul_add_one]; omega
  | hmod3 q _ _ => rw [csdWeight_four_mul_sub_one]; omega

@[simp] theorem csdWeight_pos_iff {z : ℤ} : 0 < csdWeight z ↔ z ≠ 0 := by
  rw [Nat.pos_iff_ne_zero, not_iff_not, csdWeight_eq_zero_iff]

/-! ### Existence, uniqueness, run replacement, block bijection, and minimality -/

private lemma isNonAdjacent_zero_cons {ds : List SignedDigit} (h : IsNonAdjacent ds) :
    IsNonAdjacent (.zero :: ds) := by cases ds with | nil => simp | cons _ _ => simp [h]

private lemma isCSD_zero_cons {ds : List SignedDigit} (h : IsCSD ds) (hne : ds ≠ []) :
    IsCSD (.zero :: ds) := by
  rw [isCSD_iff] at h ⊢
  exact ⟨isNonAdjacent_zero_cons h.1, (List.getLast?_cons_of_ne_nil hne).trans_ne h.2⟩

private lemma isCSD_signed_zero_cons (d : SignedDigit) {ds : List SignedDigit}
    (h : IsCSD ds) (hne : ds ≠ []) : IsCSD (d :: .zero :: ds) := by
  have hsub := isCSD_zero_cons h hne; rw [isCSD_iff] at hsub ⊢
  exact ⟨⟨Or.inr rfl, hsub.1⟩,
    (List.getLast?_cons_of_ne_nil (List.cons_ne_nil _ _)).trans_ne hsub.2⟩

/-- Every integer's `intToCSD` list satisfies the canonical signed-digit predicate. -/
theorem isCSD_intToCSD (z : ℤ) : IsCSD (intToCSD z) := by
  induction z using csd_induction with
  | h0 | h1 | hn1 => simp
  | heven q hq ih =>
    rw [intToCSD_two_mul hq]; exact isCSD_zero_cons ih (intToCSD_eq_nil_iff.not.mpr hq)
  | hmod1 q hq ih =>
    rw [intToCSD_four_mul_add_one hq]
    exact isCSD_signed_zero_cons .pos ih (intToCSD_eq_nil_iff.not.mpr hq)
  | hmod3 q hq ih =>
    rw [intToCSD_four_mul_sub_one hq]
    exact isCSD_signed_zero_cons .neg ih (intToCSD_eq_nil_iff.not.mpr hq)

/-- Evaluating `intToCSD z` recovers `z`. -/
@[simp] theorem evalSignedDigits_intToCSD (z : ℤ) : evalSignedDigits (intToCSD z) = z := by
  induction z using csd_induction with
  | h0 | h1 | hn1 => simp
  | heven q hq ih =>
    rw [intToCSD_two_mul hq, evalSignedDigits_cons, SignedDigit.toInt_zero, ih]; ring
  | hmod1 q hq ih =>
    rw [intToCSD_four_mul_add_one hq, evalSignedDigits_cons, evalSignedDigits_cons,
      SignedDigit.toInt_pos, SignedDigit.toInt_zero, ih]; ring
  | hmod3 q hq ih =>
    rw [intToCSD_four_mul_sub_one hq, evalSignedDigits_cons, evalSignedDigits_cons,
      SignedDigit.toInt_neg, SignedDigit.toInt_zero, ih]; ring

/-- Uniqueness of the canonical signed-digit representation: any list satisfying `IsCSD` equals
`intToCSD` of its base-`2` evaluation. -/
theorem isCSD_unique {ds : List SignedDigit} (h : IsCSD ds) :
    ds = intToCSD (evalSignedDigits ds) := by
  induction hlen : ds.length using Nat.strong_induction_on generalizing ds with
  | _ k ih =>
    subst hlen; cases ds with
    | nil => simp
    | cons d tail =>
      cases d with
      | zero =>
        have htail_ne : tail ≠ [] := by rintro rfl; exact h.2 (by simp)
        have htail_csd : IsCSD tail :=
          ⟨by cases tail with | nil => simp | cons d₂ rest => exact h.1.2,
            (List.getLast?_cons_of_ne_nil htail_ne).symm.trans_ne h.2⟩
        have heq := ih tail.length (by simp) htail_csd rfl
        have hval_ne : evalSignedDigits tail ≠ 0 := fun h0 ↦
          htail_ne (by rw [h0, intToCSD_zero] at heq; exact heq)
        simp only [evalSignedDigits_cons, SignedDigit.toInt_zero, zero_add]
        rw [intToCSD_two_mul hval_ne, ← heq]
      | pos =>
        cases tail with
        | nil => simp
        | cons d₂ rest =>
          rcases h.1.1.resolve_left (by decide) with rfl
          have hrest_ne : rest ≠ [] := by rintro rfl; exact h.2 (by simp)
          have hrest_csd : IsCSD rest :=
            ⟨by cases rest with | nil => simp | cons _ _ => exact h.1.2.2,
              by have hl := h.2; rwa [List.getLast?_cons_of_ne_nil (List.cons_ne_nil _ _),
                List.getLast?_cons_of_ne_nil hrest_ne] at hl⟩
          have heq := ih rest.length (by simp) hrest_csd rfl
          have hval_ne : evalSignedDigits rest ≠ 0 := fun h0 ↦
            hrest_ne (by rw [h0, intToCSD_zero] at heq; exact heq)
          rw [show evalSignedDigits (.pos :: .zero :: rest) = 4 * evalSignedDigits rest + 1 by
            simp only [evalSignedDigits_cons, SignedDigit.toInt_pos, SignedDigit.toInt_zero]; ring,
            intToCSD_four_mul_add_one hval_ne, ← heq]
      | neg =>
        cases tail with
        | nil => simp
        | cons d₂ rest =>
          rcases h.1.1.resolve_left (by decide) with rfl
          have hrest_ne : rest ≠ [] := by rintro rfl; exact h.2 (by simp)
          have hrest_csd : IsCSD rest :=
            ⟨by cases rest with | nil => simp | cons _ _ => exact h.1.2.2,
              by have hl := h.2; rwa [List.getLast?_cons_of_ne_nil (List.cons_ne_nil _ _),
                List.getLast?_cons_of_ne_nil hrest_ne] at hl⟩
          have heq := ih rest.length (by simp) hrest_csd rfl
          have hval_ne : evalSignedDigits rest ≠ 0 := fun h0 ↦
            hrest_ne (by rw [h0, intToCSD_zero] at heq; exact heq)
          rw [show evalSignedDigits (.neg :: .zero :: rest) = 4 * evalSignedDigits rest - 1 by
            simp only [evalSignedDigits_cons, SignedDigit.toInt_neg, SignedDigit.toInt_zero]; ring,
            intToCSD_four_mul_sub_one hval_ne, ← heq]

/-- Right-to-left state machine replacing maximal runs `0 1 1 ... 1` (of length `≥ 3`, i.e. `≥ 2`
ones preceded on the left by `0`) by `1 0 ... 0 (-1)` in LSB-first order. -/
def replaceBinaryRunsAux : ℕ → List ℕ → List SignedDigit
  | 0, [] => [] | 1, [] => [.pos]
  | k + 2, [] => .neg :: (List.replicate (k + 1) .zero ++ [.pos])
  | run, d :: ds =>
    if d = 0 then
      match run with
      | 0 => .zero :: replaceBinaryRunsAux 0 ds
      | 1 => .pos :: .zero :: replaceBinaryRunsAux 0 ds
      | k + 2 => .neg :: (List.replicate (k + 1) .zero ++ replaceBinaryRunsAux 1 ds)
    else replaceBinaryRunsAux (run + 1) ds

/-- Base-case unfolding equation for `replaceBinaryRunsAux`. -/
theorem replaceBinaryRunsAux_nil (run : ℕ) :
    replaceBinaryRunsAux run [] =
      match run with
      | 0 => [] | 1 => [.pos] | k + 2 => .neg :: (List.replicate (k + 1) .zero ++ [.pos]) := by
  cases run with | zero => rfl | succ r => cases r <;> rfl

/-- Step unfolding equation for `replaceBinaryRunsAux`. -/
theorem replaceBinaryRunsAux_cons (run d : ℕ) (ds : List ℕ) :
    replaceBinaryRunsAux run (d :: ds) =
      if d = 0 then
        match run with
        | 0 => .zero :: replaceBinaryRunsAux 0 ds
        | 1 => .pos :: .zero :: replaceBinaryRunsAux 0 ds
        | k + 2 => .neg :: (List.replicate (k + 1) .zero ++ replaceBinaryRunsAux 1 ds)
      else replaceBinaryRunsAux (run + 1) ds := by
  cases run with | zero => rfl | succ r => cases r <;> rfl

/-- Right-to-left binary run replacement producing the CSD representation of `n : ℕ` from its
base-`2` digits `Nat.digits 2 n`. -/
def natToCSDViaRuns (n : ℕ) : List SignedDigit := replaceBinaryRunsAux 0 (Nat.digits 2 n)

/-- Unapplied definition of `natToCSDViaRuns`. -/
theorem natToCSDViaRuns_def :
    natToCSDViaRuns = fun n : ℕ ↦ replaceBinaryRunsAux 0 (Nat.digits 2 n) := by rfl

/-- Right-to-left binary run replacement extended to all integers `z : ℤ` via sign symmetry. -/
def intToCSDViaRuns (z : ℤ) : List SignedDigit :=
  if 0 ≤ z then natToCSDViaRuns z.natAbs else (natToCSDViaRuns z.natAbs).map SignedDigit.negate

/-- Unapplied definition of `intToCSDViaRuns`. -/
theorem intToCSDViaRuns_def :
    intToCSDViaRuns = fun z : ℤ ↦
      if 0 ≤ z then natToCSDViaRuns z.natAbs
      else (natToCSDViaRuns z.natAbs).map SignedDigit.negate := by rfl

private lemma evalSignedDigits_replicate_zero_append (m : ℕ) (ds : List SignedDigit) :
    evalSignedDigits (List.replicate m .zero ++ ds) = (2 : ℤ) ^ m * evalSignedDigits ds := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [List.replicate_succ, List.cons_append, evalSignedDigits_cons,
      SignedDigit.toInt_zero, zero_add, ih, pow_succ]; ring

private lemma ofDigits_two_pos {ds : List ℕ} (hne : ds ≠ []) (hlast : ds.getLast? ≠ some 0) :
    0 < Nat.ofDigits 2 ds := by
  induction ds with
  | nil => contradiction
  | cons x xs ih =>
    rw [Nat.ofDigits_cons]
    cases xs with
    | nil => simp only [List.getLast?_singleton, ne_eq, Option.some.injEq] at hlast; omega
    | cons y ys =>
      have hpos := ih (List.cons_ne_nil _ _)
        (by rwa [List.getLast?_cons_of_ne_nil (List.cons_ne_nil _ _)] at hlast)
      omega

private lemma evalSignedDigits_replaceBinaryRunsAux (ds : List ℕ)
    (hds : ∀ d ∈ ds, d = 0 ∨ d = 1) :
    ∀ run : ℕ, evalSignedDigits (replaceBinaryRunsAux run ds) =
      ((2 : ℤ) ^ run - 1) + (2 : ℤ) ^ run * ((Nat.ofDigits 2 ds : ℕ) : ℤ) := by
  induction ds with
  | nil =>
    intro run; rcases run with _ | _ | k
    · simp [replaceBinaryRunsAux]
    · simp [replaceBinaryRunsAux]
    · simp only [replaceBinaryRunsAux, evalSignedDigits_cons, SignedDigit.toInt_neg,
        evalSignedDigits_replicate_zero_append, SignedDigit.toInt_pos, evalSignedDigits_nil,
        mul_zero, add_zero, mul_one, Nat.ofDigits_nil, Nat.cast_zero, pow_succ]; ring
  | cons d ds ih =>
    intro run
    have hrest : ∀ x ∈ ds, x = 0 ∨ x = 1 := fun x hx ↦ hds x (List.mem_cons_of_mem d hx)
    rw [replaceBinaryRunsAux_cons, Nat.ofDigits_cons, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    rcases hds d List.mem_cons_self with rfl | rfl
    · rcases run with _ | _ | k
      · simp only [↓reduceIte, evalSignedDigits_cons, SignedDigit.toInt_zero,
          ih hrest 0, pow_zero, sub_self, zero_add, one_mul, Nat.cast_zero]
      · simp only [↓reduceIte, evalSignedDigits_cons, SignedDigit.toInt_pos,
          SignedDigit.toInt_zero, ih hrest 0, pow_zero, sub_self, zero_add, one_mul, pow_one,
          Nat.cast_zero]; ring
      · simp only [↓reduceIte, evalSignedDigits_cons, SignedDigit.toInt_neg,
          evalSignedDigits_replicate_zero_append, ih hrest 1, Nat.cast_zero, pow_succ]; ring
    · simp only [one_ne_zero, ↓reduceIte, ih hrest (run + 1), Nat.cast_one, pow_succ]; ring

private lemma isCSD_zero_replicate_append (m : ℕ) {ds : List SignedDigit}
    (hcsd : IsCSD ds) (hne : ds ≠ []) :
    IsCSD (List.replicate (m + 1) .zero ++ ds) := by
  induction m with
  | zero => simpa using isCSD_zero_cons hcsd hne
  | succ m ih =>
    rw [List.replicate_succ, List.cons_append]
    exact isCSD_zero_cons ih (List.append_ne_nil_of_right_ne_nil _ hne)

private lemma replaceBinaryRunsAux_ne_nil_of_pos (ds : List ℕ) (run : ℕ) (hrun : 0 < run) :
    replaceBinaryRunsAux run ds ≠ [] := by
  induction ds generalizing run with
  | nil => rcases run with _ | _ | k <;> simp [replaceBinaryRunsAux] at hrun ⊢
  | cons d ds ih =>
    rw [replaceBinaryRunsAux_cons]
    by_cases hd : d = 0
    · subst hd; rcases run with _ | _ | k <;> simp at hrun ⊢
    · simp only [hd, ↓reduceIte]; exact ih (run + 1) (by omega)

private lemma isCSD_neg_replicate_zero_append (k : ℕ) {ds : List SignedDigit}
    (hcsd : IsCSD ds) (hne : ds ≠ []) :
    IsCSD (.neg :: (List.replicate (k + 1) .zero ++ ds)) := by
  have hsub := isCSD_zero_replicate_append k hcsd hne
  have hrep_ne := List.append_ne_nil_of_right_ne_nil (List.replicate (k + 1) .zero) hne
  rw [isCSD_iff] at hsub ⊢
  refine ⟨?_, (List.getLast?_cons_of_ne_nil hrep_ne).trans_ne hsub.2⟩
  rw [List.replicate_succ, List.cons_append] at hsub ⊢
  exact ⟨Or.inr rfl, hsub.1⟩

private lemma isCSD_replaceBinaryRunsAux (ds : List ℕ)
    (hds : ∀ d ∈ ds, d = 0 ∨ d = 1) (hlast : ds.getLast? ≠ some 0) :
    ∀ run : ℕ, IsCSD (replaceBinaryRunsAux run ds) := by
  induction ds with
  | nil =>
    intro run; rcases run with _ | _ | k
    · exact isCSD_nil
    · simp [replaceBinaryRunsAux]
    · exact isCSD_neg_replicate_zero_append k (by simp) (by simp)
  | cons d ds ih =>
    intro run
    have hrest : ∀ x ∈ ds, x = 0 ∨ x = 1 := fun x hx ↦ hds x (List.mem_cons_of_mem d hx)
    have hlast_ds : ds.getLast? ≠ some 0 := by
      cases ds with
      | nil => simp
      | cons d₂ ds' => rwa [List.getLast?_cons_of_ne_nil (List.cons_ne_nil _ _)] at hlast
    rw [replaceBinaryRunsAux_cons]
    rcases hds d List.mem_cons_self with rfl | rfl
    · have hds_ne : ds ≠ [] := by rintro rfl; exact hlast rfl
      have h0_ne : replaceBinaryRunsAux 0 ds ≠ [] := fun hnil ↦ by
        have heval := evalSignedDigits_replaceBinaryRunsAux ds hrest 0
        have hpos := ofDigits_two_pos hds_ne hlast_ds
        rw [hnil, evalSignedDigits_nil] at heval; omega
      rcases run with _ | _ | k
      · exact isCSD_zero_cons (ih hrest hlast_ds 0) h0_ne
      · exact isCSD_signed_zero_cons .pos (ih hrest hlast_ds 0) h0_ne
      · exact isCSD_neg_replicate_zero_append k (ih hrest hlast_ds 1)
          (replaceBinaryRunsAux_ne_nil_of_pos ds 1 (by omega))
    · simp only [one_ne_zero, ↓reduceIte]; exact ih hrest hlast_ds (run + 1)

/-- Evaluating `natToCSDViaRuns n` yields `n`. -/
@[simp] theorem evalSignedDigits_natToCSDViaRuns (n : ℕ) :
    evalSignedDigits (natToCSDViaRuns n) = n := by
  rw [natToCSDViaRuns, evalSignedDigits_replaceBinaryRunsAux, Nat.ofDigits_digits]
  · simp
  · intro d hd; have hlt := Nat.digits_lt_base (b := 2) (by omega) hd; omega

/-- The list produced by right-to-left binary run replacement satisfies `IsCSD`. -/
theorem isCSD_natToCSDViaRuns (n : ℕ) : IsCSD (natToCSDViaRuns n) := by
  rw [natToCSDViaRuns]
  refine isCSD_replaceBinaryRunsAux _ (fun d hd ↦ ?_) ?_ _
  · have hlt := Nat.digits_lt_base (b := 2) (by omega) hd; omega
  · by_cases hn : n = 0
    · subst hn; simp
    · rw [List.getLast?_eq_some_getLast (Nat.digits_ne_nil_iff_ne_zero.mpr hn)]
      simp [Nat.getLast_digit_ne_zero 2 hn]

/-- Right-to-left binary run replacement coincides with `intToCSD` on all natural numbers. -/
theorem natToCSDViaRuns_eq_intToCSD (n : ℕ) : natToCSDViaRuns n = intToCSD n := by
  have h := isCSD_unique (isCSD_natToCSDViaRuns n)
  rwa [evalSignedDigits_natToCSDViaRuns] at h

/-- Right-to-left binary run replacement coincides with `intToCSD` on all integers. -/
theorem intToCSDViaRuns_eq_intToCSD (z : ℤ) : intToCSDViaRuns z = intToCSD z := by
  rw [intToCSDViaRuns]; split_ifs with hz
  · rw [natToCSDViaRuns_eq_intToCSD, Int.natAbs_of_nonneg hz]
  · rw [natToCSDViaRuns_eq_intToCSD, ← intToCSD_neg, show -(z.natAbs : ℤ) = z by omega]

/-- Blocks following the leading nonzero digit in an MSB-first CSD representation. -/
inductive CSDBlock : Type
  | zero | zeroPos | zeroNeg
  deriving DecidableEq, Repr

/-- The digits `[0]`, `[0, +1]`, or `[0, -1]` of a `CSDBlock` in MSB-to-LSB order. -/
def CSDBlock.toMSB : CSDBlock → List SignedDigit
  | .zero => [.zero] | .zeroPos => [.zero, .pos] | .zeroNeg => [.zero, .neg]

/-- Unapplied definition of `CSDBlock.toMSB`. -/
theorem CSDBlock.toMSB_def :
    CSDBlock.toMSB = fun b ↦ match b with
      | .zero => [.zero] | .zeroPos => [.zero, .pos] | .zeroNeg => [.zero, .neg] := by rfl

@[simp] theorem CSDBlock.toMSB_zero : CSDBlock.zero.toMSB = [.zero] := by rfl
@[simp] theorem CSDBlock.toMSB_zeroPos : CSDBlock.zeroPos.toMSB = [.zero, .pos] := by rfl
@[simp] theorem CSDBlock.toMSB_zeroNeg : CSDBlock.zeroNeg.toMSB = [.zero, .neg] := by rfl

/-- Expands a leading sign `posLead` (`true` for `+1`, `false` for `-1`) and MSB-first block list
into the corresponding LSB-first signed-digit list. -/
def expandCSDBlocks (posLead : Bool) (bs : List CSDBlock) : List SignedDigit :=
  ((if posLead then SignedDigit.pos else .neg) :: bs.flatMap CSDBlock.toMSB).reverse

/-- Unapplied definition of `expandCSDBlocks`. -/
theorem expandCSDBlocks_def :
    expandCSDBlocks = fun posLead bs ↦
      ((if posLead then SignedDigit.pos else .neg) :: bs.flatMap CSDBlock.toMSB).reverse := by rfl

private def expandCSDBlocksRev (posLead : Bool) : List CSDBlock → List SignedDigit
  | [] => [if posLead then .pos else .neg]
  | .zero :: rbs => .zero :: expandCSDBlocksRev posLead rbs
  | .zeroPos :: rbs => .pos :: .zero :: expandCSDBlocksRev posLead rbs
  | .zeroNeg :: rbs => .neg :: .zero :: expandCSDBlocksRev posLead rbs

private lemma expandCSDBlocks_eq_rev (posLead : Bool) (bs : List CSDBlock) :
    expandCSDBlocks posLead bs = expandCSDBlocksRev posLead bs.reverse := by
  rw [expandCSDBlocks]
  induction bs using List.reverseRecOn with
  | nil => simp [expandCSDBlocksRev]
  | append_singleton bs b ih =>
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.flatMap_append, List.flatMap_singleton, ← List.cons_append, List.reverse_append]
    cases b <;> simpa [expandCSDBlocksRev, CSDBlock.toMSB] using ih

private lemma expandCSDBlocksRev_ne_nil (posLead : Bool) (rbs : List CSDBlock) :
    expandCSDBlocksRev posLead rbs ≠ [] := by
  cases rbs with
  | nil => simp [expandCSDBlocksRev]
  | cons b rbs => cases b <;> simp [expandCSDBlocksRev]

private lemma isCSD_expandCSDBlocksRev (posLead : Bool) (rbs : List CSDBlock) :
    IsCSD (expandCSDBlocksRev posLead rbs) := by
  induction rbs with
  | nil => cases posLead <;> simp [expandCSDBlocksRev]
  | cons b rbs ih =>
    have hne := expandCSDBlocksRev_ne_nil posLead rbs
    cases b with
    | zero => exact isCSD_zero_cons ih hne
    | zeroPos => exact isCSD_signed_zero_cons .pos ih hne
    | zeroNeg => exact isCSD_signed_zero_cons .neg ih hne

/-- Every block-expanded sequence is a valid canonical signed-digit list. -/
theorem isCSD_expandCSDBlocks (posLead : Bool) (bs : List CSDBlock) :
    IsCSD (expandCSDBlocks posLead bs) := by
  rw [expandCSDBlocks_eq_rev]; exact isCSD_expandCSDBlocksRev posLead bs.reverse

private lemma evalSignedDigits_expandCSDBlocksRev_ne_zero (posLead : Bool) (rbs : List CSDBlock) :
    evalSignedDigits (expandCSDBlocksRev posLead rbs) ≠ 0 := fun h0 ↦ by
  have hcsd := isCSD_unique (isCSD_expandCSDBlocksRev posLead rbs)
  rw [h0, intToCSD_zero] at hcsd
  exact expandCSDBlocksRev_ne_nil posLead rbs hcsd

/-- Every block-expanded sequence evaluates to a nonzero integer. -/
theorem evalSignedDigits_expandCSDBlocks_ne_zero (posLead : Bool) (bs : List CSDBlock) :
    evalSignedDigits (expandCSDBlocks posLead bs) ≠ 0 := by
  rw [expandCSDBlocks_eq_rev]; exact evalSignedDigits_expandCSDBlocksRev_ne_zero posLead bs.reverse

/-- Evaluating a block-expanded sequence and taking `intToCSD` recovers the expanded sequence. -/
@[simp] theorem intToCSD_evalSignedDigits_expandCSDBlocks (posLead : Bool) (bs : List CSDBlock) :
    intToCSD (evalSignedDigits (expandCSDBlocks posLead bs)) = expandCSDBlocks posLead bs :=
  (isCSD_unique (isCSD_expandCSDBlocks posLead bs)).symm

private def dsToRevBlocks : List SignedDigit → Bool × List CSDBlock
  | [] | [.pos] => (true, [])
  | [.neg] => (false, [])
  | .zero :: ds => ((dsToRevBlocks ds).1, .zero :: (dsToRevBlocks ds).2)
  | .pos :: _ :: ds => ((dsToRevBlocks ds).1, .zeroPos :: (dsToRevBlocks ds).2)
  | .neg :: _ :: ds => ((dsToRevBlocks ds).1, .zeroNeg :: (dsToRevBlocks ds).2)

private lemma dsToRevBlocks_expandCSDBlocksRev (p : Bool) :
    ∀ rbs : List CSDBlock, dsToRevBlocks (expandCSDBlocksRev p rbs) = (p, rbs)
  | [] => by cases p <;> rfl
  | .zero :: r => by
    have ih := dsToRevBlocks_expandCSDBlocksRev p r
    cases h : expandCSDBlocksRev p r with
    | nil => exact absurd h (expandCSDBlocksRev_ne_nil p r)
    | cons d ds =>
      simp only [expandCSDBlocksRev, dsToRevBlocks]
      rw [ih]
  | .zeroPos :: r => by
    have ih := dsToRevBlocks_expandCSDBlocksRev p r
    simp only [expandCSDBlocksRev, dsToRevBlocks]
    rw [ih]
  | .zeroNeg :: r => by
    have ih := dsToRevBlocks_expandCSDBlocksRev p r
    simp only [expandCSDBlocksRev, dsToRevBlocks]
    rw [ih]

private lemma expandCSDBlocksRev_dsToRevBlocks :
    ∀ {ds : List SignedDigit}, IsCSD ds → ds ≠ [] →
      expandCSDBlocksRev (dsToRevBlocks ds).1 (dsToRevBlocks ds).2 = ds
  | [], _, hne => absurd rfl hne
  | [d], h, _ => by
    cases d with
    | zero => exact absurd rfl h.2
    | pos | neg => rfl
  | .zero :: d₂ :: rest, h, _ => by
    have hcsd : IsCSD (d₂ :: rest) :=
      ⟨h.1.2, (List.getLast?_cons_of_ne_nil (List.cons_ne_nil _ _)).symm.trans_ne h.2⟩
    simpa [dsToRevBlocks, expandCSDBlocksRev] using
      expandCSDBlocksRev_dsToRevBlocks hcsd (List.cons_ne_nil _ _)
  | .pos :: d₂ :: rest, h, _ => by
    rcases h.1.1.resolve_left (by decide) with rfl
    have hne : rest ≠ [] := by rintro rfl; exact h.2 (by simp)
    have hcsd : IsCSD rest := ⟨by cases rest with | nil => simp | cons _ _ => exact h.1.2.2,
      by have hl := h.2; rwa [List.getLast?_cons_of_ne_nil (List.cons_ne_nil _ _),
        List.getLast?_cons_of_ne_nil hne] at hl⟩
    simpa [dsToRevBlocks, expandCSDBlocksRev] using expandCSDBlocksRev_dsToRevBlocks hcsd hne
  | .neg :: d₂ :: rest, h, _ => by
    rcases h.1.1.resolve_left (by decide) with rfl
    have hne : rest ≠ [] := by rintro rfl; exact h.2 (by simp)
    have hcsd : IsCSD rest := ⟨by cases rest with | nil => simp | cons _ _ => exact h.1.2.2,
      by have hl := h.2; rwa [List.getLast?_cons_of_ne_nil (List.cons_ne_nil _ _),
        List.getLast?_cons_of_ne_nil hne] at hl⟩
    simpa [dsToRevBlocks, expandCSDBlocksRev] using expandCSDBlocksRev_dsToRevBlocks hcsd hne

/-- Canonical bijection between `(posLead, blocks)` pairs and nonzero integers via CSD
representations. -/
def csdBlockEquiv : (Bool × List CSDBlock) ≃ {z : ℤ // z ≠ 0} where
  toFun p := ⟨evalSignedDigits (expandCSDBlocks p.1 p.2),
    evalSignedDigits_expandCSDBlocks_ne_zero p.1 p.2⟩
  invFun z := ((dsToRevBlocks (intToCSD z.1)).1, (dsToRevBlocks (intToCSD z.1)).2.reverse)
  left_inv p := by
    rcases p with ⟨posLead, bs⟩; dsimp only
    rw [intToCSD_evalSignedDigits_expandCSDBlocks, expandCSDBlocks_eq_rev,
      dsToRevBlocks_expandCSDBlocksRev, List.reverse_reverse]
  right_inv z := by
    ext; dsimp only
    rw [expandCSDBlocks_eq_rev, List.reverse_reverse,
      expandCSDBlocksRev_dsToRevBlocks (isCSD_intToCSD z.1) (intToCSD_eq_nil_iff.not.mpr z.2),
      evalSignedDigits_intToCSD]

@[simp] theorem csdBlockEquiv_apply (p : Bool × List CSDBlock) :
    (csdBlockEquiv p : ℤ) = evalSignedDigits (expandCSDBlocks p.1 p.2) := by rfl

/-- Evaluation identity for `expandCSDBlocks` via `csdBlockEquiv`. -/
theorem evalSignedDigits_expandCSDBlocks (posLead : Bool) (bs : List CSDBlock) :
    evalSignedDigits (expandCSDBlocks posLead bs) = (csdBlockEquiv (posLead, bs) : ℤ) := by rfl

/-! ### Weight minimality and subadditivity -/

private lemma csdWeight_succ_pred_parity (z : ℤ) :
    (z % 2 = 0 → csdWeight (z + 1) ≤ csdWeight z + 1 ∧ csdWeight (z - 1) ≤ csdWeight z + 1) ∧
    (z % 2 ≠ 0 → csdWeight (z + 1) ≤ csdWeight z ∧ csdWeight (z - 1) ≤ csdWeight z) := by
  induction h : z.natAbs using Nat.strong_induction_on generalizing z with
  | _ k ih =>
    subst h; by_cases hz : z = 0; · subst hz; simp
    by_cases heven : z % 2 = 0
    · refine ⟨fun _ ↦ ?_, fun hodd ↦ absurd heven hodd⟩
      obtain ⟨q, rfl⟩ : ∃ q, z = 2 * q := ⟨z / 2, by omega⟩
      have hpos_step : ∀ r : ℤ, (r % 2 ≠ 0 → csdWeight (r + 1) ≤ csdWeight r) →
          csdWeight (2 * r + 1) ≤ csdWeight r + 1 := fun r hr ↦ by
        rw [csdWeight_two_mul_add_one]; split_ifs with hr2
        · obtain ⟨m, rfl⟩ : ∃ m, r = 2 * m := ⟨r / 2, by omega⟩
          rw [show (2 * m) / 2 = m by omega, csdWeight_two_mul]
        · have hw : csdWeight ((r + 1) / 2) = csdWeight (r + 1) := by
            conv_rhs => rw [show r + 1 = 2 * ((r + 1) / 2) by omega, csdWeight_two_mul]
          rw [hw]; exact Nat.add_le_add_right (hr hr2) 1
      rw [csdWeight_two_mul]
      refine ⟨hpos_step q (fun ho ↦ ((ih q.natAbs (by omega) q rfl).2 ho).1), ?_⟩
      rw [show 2 * q - 1 = -(2 * (-q) + 1) by ring, csdWeight_neg, ← csdWeight_neg q]
      exact hpos_step (-q) (fun ho ↦ ((ih (-q).natAbs (by omega) (-q) rfl).2 ho).1)
    · refine ⟨fun hev ↦ absurd hev heven, fun _ ↦ ?_⟩
      have h2 : csdWeight 2 = 1 := by simpa using csdWeight_two_mul 1
      have hn2 : csdWeight (-2) = 1 := by simpa using csdWeight_two_mul (-1)
      by_cases hmod4 : z % 4 = 1
      · by_cases hz1 : z = 1; · subst hz1; simp [h2]
        obtain ⟨q, rfl⟩ : ∃ q, z = 4 * q + 1 := ⟨(z - 1) / 4, by omega⟩
        have h2q := (ih (2 * q).natAbs (by omega) (2 * q) rfl).1 (by omega)
        rw [csdWeight_four_mul_add_one]; refine ⟨?_, ?_⟩
        · rw [show 4 * q + 1 + 1 = 2 * (2 * q + 1) by ring, csdWeight_two_mul]; simpa using h2q.1
        · rw [show 4 * q + 1 - 1 = 2 * (2 * q) by ring, csdWeight_two_mul, csdWeight_two_mul]; omega
      · by_cases hzn1 : z = -1; · subst hzn1; simp [hn2]
        obtain ⟨q, rfl⟩ : ∃ q, z = 4 * q - 1 := ⟨(z + 1) / 4, by omega⟩
        have h2q := (ih (2 * q).natAbs (by omega) (2 * q) rfl).1 (by omega)
        rw [csdWeight_four_mul_sub_one]; refine ⟨?_, ?_⟩
        · rw [show 4 * q - 1 + 1 = 2 * (2 * q) by ring, csdWeight_two_mul, csdWeight_two_mul]; omega
        · rw [show 4 * q - 1 - 1 = 2 * (2 * q - 1) by ring, csdWeight_two_mul]; simpa using h2q.2

/-- Incrementing an integer increases its CSD weight by at most `1`. -/
theorem csdWeight_add_one_le (z : ℤ) : csdWeight (z + 1) ≤ csdWeight z + 1 := by
  by_cases hz : z % 2 = 0
  · exact ((csdWeight_succ_pred_parity z).1 hz).1
  · exact ((csdWeight_succ_pred_parity z).2 hz).1.trans (Nat.le_succ _)

/-- Decrementing an integer increases its CSD weight by at most `1`. -/
theorem csdWeight_sub_one_le (z : ℤ) : csdWeight (z - 1) ≤ csdWeight z + 1 := by
  by_cases hz : z % 2 = 0
  · exact ((csdWeight_succ_pred_parity z).1 hz).2
  · exact ((csdWeight_succ_pred_parity z).2 hz).2.trans (Nat.le_succ _)

/-- Minimality of CSD weight: for every signed-digit representation `ds`, the CSD weight of its
value is at most the number of nonzero digits in `ds`. -/
theorem csdWeight_le_signedWeight (ds : List SignedDigit) :
    csdWeight (evalSignedDigits ds) ≤ signedWeight ds := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    cases d with
    | zero => simpa using ih
    | pos =>
      simp only [evalSignedDigits_cons, SignedDigit.toInt_pos, signedWeight_cons,
        reduceCtorEq, ↓reduceIte]
      rw [show 1 + 2 * evalSignedDigits ds = 2 * evalSignedDigits ds + 1 by ring]
      exact (csdWeight_add_one_le _).trans (by rw [csdWeight_two_mul]; omega)
    | neg =>
      simp only [evalSignedDigits_cons, SignedDigit.toInt_neg, signedWeight_cons,
        reduceCtorEq, ↓reduceIte]
      rw [show -1 + 2 * evalSignedDigits ds = 2 * evalSignedDigits ds - 1 by ring]
      exact (csdWeight_sub_one_le _).trans (by rw [csdWeight_two_mul]; omega)

private lemma csdWeight_add_two_pow_le (a : ℤ) (k : ℕ) :
    csdWeight (a + (2 : ℤ) ^ k) ≤ csdWeight a + 1 := by
  induction k using Nat.strong_induction_on generalizing a with
  | _ k ih =>
    rcases k with _ | k
    · simpa using csdWeight_add_one_le a
    · by_cases heven : a % 2 = 0
      · obtain ⟨q, rfl⟩ : ∃ q, a = 2 * q := ⟨a / 2, by omega⟩
        rw [show 2 * q + (2 : ℤ) ^ (k + 1) = 2 * (q + (2 : ℤ) ^ k) by rw [pow_succ']; ring,
          csdWeight_two_mul, csdWeight_two_mul]
        exact ih k (by omega) q
      · rcases k with _ | m
        · by_cases hmod4 : a % 4 = 1
          · obtain ⟨q, rfl⟩ : ∃ q, a = 4 * q + 1 := ⟨(a - 1) / 4, by omega⟩
            rw [show 4 * q + 1 + (2 : ℤ) ^ 1 = 4 * (q + 1) - 1 by ring,
              csdWeight_four_mul_sub_one, csdWeight_four_mul_add_one]
            exact Nat.add_le_add_right (csdWeight_add_one_le q) 1
          · obtain ⟨q, rfl⟩ : ∃ q, a = 4 * q - 1 := ⟨(a + 1) / 4, by omega⟩
            rw [show 4 * q - 1 + (2 : ℤ) ^ 1 = 4 * q + 1 by ring,
              csdWeight_four_mul_add_one, csdWeight_four_mul_sub_one]; omega
        · by_cases hmod4 : a % 4 = 1
          · obtain ⟨q, rfl⟩ : ∃ q, a = 4 * q + 1 := ⟨(a - 1) / 4, by omega⟩
            rw [show 4 * q + 1 + (2 : ℤ) ^ (m + 2) = 4 * (q + (2 : ℤ) ^ m) + 1 by
                rw [pow_succ', pow_succ']; ring,
              csdWeight_four_mul_add_one, csdWeight_four_mul_add_one]
            exact Nat.add_le_add_right (ih m (by omega) q) 1
          · obtain ⟨q, rfl⟩ : ∃ q, a = 4 * q - 1 := ⟨(a + 1) / 4, by omega⟩
            rw [show 4 * q - 1 + (2 : ℤ) ^ (m + 2) = 4 * (q + (2 : ℤ) ^ m) - 1 by
                rw [pow_succ', pow_succ']; ring,
              csdWeight_four_mul_sub_one, csdWeight_four_mul_sub_one]
            exact Nat.add_le_add_right (ih m (by omega) q) 1

private lemma csdWeight_sub_two_pow_le (a : ℤ) (k : ℕ) :
    csdWeight (a - (2 : ℤ) ^ k) ≤ csdWeight a + 1 := by
  rw [show a - (2 : ℤ) ^ k = -(-a + (2 : ℤ) ^ k) by ring, csdWeight_neg]
  simpa using csdWeight_add_two_pow_le (-a) k

private lemma csdWeight_add_two_pow_mul_eval_le (ds : List SignedDigit) :
    ∀ (a : ℤ) (k : ℕ),
      csdWeight (a + (2 : ℤ) ^ k * evalSignedDigits ds) ≤ csdWeight a + signedWeight ds := by
  induction ds with
  | nil => intro a k; simp
  | cons d ds ih =>
    intro a k; cases d with
    | zero =>
      rw [show a + (2 : ℤ) ^ k * evalSignedDigits (.zero :: ds) =
        a + (2 : ℤ) ^ (k + 1) * evalSignedDigits ds by simp [pow_succ]; ring]
      simpa using ih a (k + 1)
    | pos =>
      rw [show a + (2 : ℤ) ^ k * evalSignedDigits (.pos :: ds) =
        (a + (2 : ℤ) ^ k) + (2 : ℤ) ^ (k + 1) * evalSignedDigits ds by simp [pow_succ]; ring]
      have h1 := ih (a + (2 : ℤ) ^ k) (k + 1); have h2 := csdWeight_add_two_pow_le a k
      simp only [signedWeight_cons, reduceCtorEq, ↓reduceIte]; omega
    | neg =>
      rw [show a + (2 : ℤ) ^ k * evalSignedDigits (.neg :: ds) =
        (a - (2 : ℤ) ^ k) + (2 : ℤ) ^ (k + 1) * evalSignedDigits ds by simp [pow_succ]; ring]
      have h1 := ih (a - (2 : ℤ) ^ k) (k + 1); have h2 := csdWeight_sub_two_pow_le a k
      simp only [signedWeight_cons, reduceCtorEq, ↓reduceIte]; omega

/-- Subadditivity of CSD weight under integer addition. -/
theorem csdWeight_add_le (a b : ℤ) : csdWeight (a + b) ≤ csdWeight a + csdWeight b := by
  simpa [csdWeight_apply] using csdWeight_add_two_pow_mul_eval_le (intToCSD b) a 0

/-- Subadditivity of CSD weight under integer subtraction. -/
theorem csdWeight_sub_le (a b : ℤ) : csdWeight (a - b) ≤ csdWeight a + csdWeight b := by
  rw [sub_eq_add_neg, ← csdWeight_neg b]; exact csdWeight_add_le a (-b)

/-- Subadditivity of CSD weight over any finite sum of integers. -/
theorem csdWeight_sum_le {ι : Type*} (s : Finset ι) (a : ι → ℤ) :
    csdWeight (∑ i ∈ s, a i) ≤ ∑ i ∈ s, csdWeight (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j t hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact (csdWeight_add_le (a j) (∑ i ∈ t, a i)).trans (Nat.add_le_add_left ih _)

end Papers.arxiv_2305_05632
