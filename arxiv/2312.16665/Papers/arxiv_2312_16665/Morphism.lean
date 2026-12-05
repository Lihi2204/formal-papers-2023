module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James D. Currie, Narad Rampersad, "A small
   morphism giving Abelian repetition threshold less than 2", arXiv:2312.16665v1,
   https://arxiv.org/abs/2312.16665v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Words.AbelianPower
public import PaperLib.Combinatorics.Words.UniformMorphism

import Mathlib.Tactic.FinCases

/-!
# Preliminaries and the Currie–Rampersad `13`-Uniform Cyclic Morphism (`arXiv:2312.16665v1`)

Formalizes Section 2 (`Preliminaries`) together with the auxiliary boundary count bounds,
non-repeating adjacent letter property, block-alignment divisibility, and factor boundary
decompositions of James D. Currie and Narad Rampersad, *"A small morphism giving Abelian
repetition threshold less than 2"* (`main.tex`,
`arXiv:2312.16665v1`):

1. **Cyclic shift on `Fin 8`**: `sigmaLetter` and `sigmaWord`, bijectivity/injectivity,
   order-`8` periodicity, closed-form iterates, and anagram invariance.
2. **The `13`-uniform cyclic morphism `f`**: `crZero`, `crSubst`, uniformity (`13`), cyclic
   equivariance (`IsEquivariantSubst`), length scaling `13 * w.length`, and letter-count formulas
   `count_crSubst` and `count_subst_crSubst`.
3. **Infinite fixed point `f^ω(0)` and finite iterates `f^n(0)`**: `crWord`, `crIter`,
   prefix/factor/slice self-similarity, and the length-`11` prefix
   `[0, 7, 4, 0, 1, 0, 3, 0, 5, 0, 2]`.
4. **Proper prefix/suffix count bounds, adjacency, alignment, and boundary decomposition**:
   sharp proper prefix/suffix count bounds (`≤ 5` for matching letter, `≤ 1` for distinct letters,
   and minimum lengths `8` and `10` for counts `4` and `5`), distinctness of adjacent letters
   `crWord_ne_succ`, alignment `13 ∣ i` for occurrences of `crSubst k`, and
   `exists_boundary_decomp_crWord` for factors of length at least `12`.

## Main declarations

- `Papers.arxiv_2312_16665.sigmaLetter`, `Papers.arxiv_2312_16665.sigmaLetter_bijective`,
  `Papers.arxiv_2312_16665.sigmaLetter_iter_eight`,
  `Papers.arxiv_2312_16665.sigmaLetter_iter_apply`.
- `Papers.arxiv_2312_16665.sigmaWord`, `Papers.arxiv_2312_16665.sigmaWord_injective`,
  `Papers.arxiv_2312_16665.sigmaWord_iter_eight`,
  `Papers.arxiv_2312_16665.sigmaWord_iter_apply`,
  `Papers.arxiv_2312_16665.sigmaWord_isAnagram_iff`,
  `Papers.arxiv_2312_16665.sigmaWord_iter_isAnagram_iff`.
- `Papers.arxiv_2312_16665.crZero`, `Papers.arxiv_2312_16665.crSubst`,
  `Papers.arxiv_2312_16665.isUniformSubst_crSubst`,
  `Papers.arxiv_2312_16665.isEquivariantSubst_sigmaLetter_crSubst`,
  `Papers.arxiv_2312_16665.subst_crSubst_sigmaWord_iter`,
  `Papers.arxiv_2312_16665.length_subst_crSubst`,
  `Papers.arxiv_2312_16665.count_crSubst`, `Papers.arxiv_2312_16665.count_subst_crSubst`.
- `Papers.arxiv_2312_16665.crWord`, `Papers.arxiv_2312_16665.crIter`,
  `Papers.arxiv_2312_16665.crIter_eq_infPrefix`,
  `Papers.arxiv_2312_16665.isFactorOfInf_crWord_iff_exists_infix_crIter`,
  `Papers.arxiv_2312_16665.subst_crSubst_infPrefix`,
  `Papers.arxiv_2312_16665.subst_crSubst_infSlice`,
  `Papers.arxiv_2312_16665.crWord_prefix_eleven`,
  `Papers.arxiv_2312_16665.prefix_eleven_prefix_crSubst_zero`.
- `Papers.arxiv_2312_16665.count_prefix_crSubst_self_le`,
  `Papers.arxiv_2312_16665.count_prefix_crSubst_ne_le`,
  `Papers.arxiv_2312_16665.count_suffix_crSubst_self_le`,
  `Papers.arxiv_2312_16665.count_suffix_crSubst_ne_le`,
  `Papers.arxiv_2312_16665.eight_le_length_of_prefix_four_le_count`,
  `Papers.arxiv_2312_16665.ten_le_length_of_prefix_five_le_count`,
  `Papers.arxiv_2312_16665.eight_le_length_of_suffix_four_le_count`,
  `Papers.arxiv_2312_16665.ten_le_length_of_suffix_five_le_count`,
  `Papers.arxiv_2312_16665.crWord_ne_succ`,
  `Papers.arxiv_2312_16665.dvd_index_of_infSlice_eq_crSubst`,
  `Papers.arxiv_2312_16665.exists_boundary_decomp_crWord`,
  `Papers.arxiv_2312_16665.exists_boundary_decomp_of_isFactorOfInf_crWord`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2312.16665v1`):
- Section 2 (`Preliminaries`): `sigmaLetter`, `sigmaWord`, `crZero`, `crSubst`, `crWord`, `crIter`,
  `isUniformSubst_crSubst`, `isEquivariantSubst_sigmaLetter_crSubst`,
  `subst_crSubst_sigmaWord_iter`, `length_subst_crSubst`, `count_crSubst`, `count_subst_crSubst`.
- Section 3 (`Preimages and anagrams`, boundary bounds and parsing):
  `count_prefix_crSubst_self_le`, `count_prefix_crSubst_ne_le`, `count_suffix_crSubst_self_le`,
  `count_suffix_crSubst_ne_le`, `eight_le_length_of_prefix_four_le_count`,
  `ten_le_length_of_prefix_five_le_count`, `eight_le_length_of_suffix_four_le_count`,
  `ten_le_length_of_suffix_five_le_count`, `exists_boundary_decomp_crWord`,
  `exists_boundary_decomp_of_isFactorOfInf_crWord`.
- Section 4 (`Preimages of Abelian powers`, block-index divisibility): `crWord_ne_succ`,
  `dvd_index_of_infSlice_eq_crSubst`.
- Section 5 (`Search depth`, length-`11` prefix): `crWord_prefix_eleven`,
  `prefix_eleven_prefix_crSubst_zero`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2312_16665

/-! ### 1. Cyclic Shift on `Fin 8` -/

section CyclicShift

open scoped Fin.NatCast

/-- Cyclic shift by `1` modulo `8` on the 8-letter alphabet `Fin 8`. -/
def sigmaLetter (a : Fin 8) : Fin 8 := a + 1

lemma sigmaLetter_def (a : Fin 8) : sigmaLetter a = a + 1 := rfl

/-- `sigmaLetter` is injective on `Fin 8`. -/
lemma sigmaLetter_injective : Function.Injective sigmaLetter := fun _ _ h ↦ by
  simp only [sigmaLetter_def, add_left_inj] at h
  exact h

/-- `sigmaLetter` is bijective on `Fin 8`. -/
theorem sigmaLetter_bijective : Function.Bijective sigmaLetter :=
  ⟨sigmaLetter_injective, fun b ↦ ⟨b - 1, by simp [sigmaLetter_def]⟩⟩

/-- Closed form for `n`-fold iteration of `sigmaLetter`: shifting by `n` in `Fin 8`. -/
lemma sigmaLetter_iter_apply (n : ℕ) (a : Fin 8) : sigmaLetter^[n] a = a + (n : Fin 8) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, sigmaLetter_def, Nat.cast_add, Nat.cast_one, add_assoc]

/-- Eight applications of `sigmaLetter` return every letter to itself. -/
lemma sigmaLetter_iter_eight (a : Fin 8) : sigmaLetter^[8] a = a := by
  rw [sigmaLetter_iter_apply, Fin.natCast_self 8, add_zero]

/-- The cyclic shift morphism acting letterwise on finite words over `Fin 8`. -/
def sigmaWord (w : List (Fin 8)) : List (Fin 8) := w.map sigmaLetter

lemma sigmaWord_def (w : List (Fin 8)) : sigmaWord w = w.map sigmaLetter := rfl
@[simp, grind =] lemma sigmaWord_nil : sigmaWord [] = [] := rfl
@[simp, grind =] lemma sigmaWord_cons (a : Fin 8) (w : List (Fin 8)) :
    sigmaWord (a :: w) = sigmaLetter a :: sigmaWord w := rfl
@[simp, grind =] lemma sigmaWord_append (u v : List (Fin 8)) :
    sigmaWord (u ++ v) = sigmaWord u ++ sigmaWord v := List.map_append
@[simp, grind =] lemma sigmaWord_length (w : List (Fin 8)) : (sigmaWord w).length = w.length :=
  List.length_map _

/-- `sigmaWord` is injective on finite words over `Fin 8`. -/
theorem sigmaWord_injective : Function.Injective sigmaWord :=
  List.map_injective_iff.mpr sigmaLetter_injective

/-- Iterated `sigmaWord` equals letterwise mapping of `sigmaLetter^[n]`. -/
lemma sigmaWord_iter_map (n : ℕ) (w : List (Fin 8)) :
    sigmaWord^[n] w = w.map (sigmaLetter^[n]) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, sigmaWord_def, List.map_map]
    conv_rhs => rw [Function.iterate_succ']

/-- Closed form for `n`-fold iteration of `sigmaWord`: adding `(n : Fin 8)` letterwise. -/
lemma sigmaWord_iter_apply (n : ℕ) (w : List (Fin 8)) :
    sigmaWord^[n] w = w.map (fun a ↦ a + (n : Fin 8)) := by
  rw [sigmaWord_iter_map]
  exact List.map_congr_left fun a _ ↦ sigmaLetter_iter_apply n a

/-- Eight applications of `sigmaWord` return every word to itself. -/
lemma sigmaWord_iter_eight (w : List (Fin 8)) : sigmaWord^[8] w = w := by
  rw [sigmaWord_iter_map]
  exact (List.map_congr_left fun a _ ↦ sigmaLetter_iter_eight a).trans (List.map_id w)

@[simp, grind =] lemma sigmaWord_iter_length (n : ℕ) (w : List (Fin 8)) :
    (sigmaWord^[n] w).length = w.length := by
  rw [sigmaWord_iter_map, List.length_map]

@[simp, grind =] lemma sigmaWord_iter_append (n : ℕ) (u v : List (Fin 8)) :
    sigmaWord^[n] (u ++ v) = sigmaWord^[n] u ++ sigmaWord^[n] v := by
  simp only [sigmaWord_iter_map, List.map_append]

/-- `sigmaWord` preserves and reflects anagrams. -/
lemma sigmaWord_isAnagram_iff {u v : List (Fin 8)} :
    (sigmaWord u).IsAnagram (sigmaWord v) ↔ u.IsAnagram v :=
  List.isAnagram_map_iff sigmaLetter_injective

/-- Iterated cyclic shift `sigmaWord^[n]` preserves and reflects anagrams. -/
lemma sigmaWord_iter_isAnagram_iff {n : ℕ} {u v : List (Fin 8)} :
    (sigmaWord^[n] u).IsAnagram (sigmaWord^[n] v) ↔ u.IsAnagram v := by
  rw [sigmaWord_iter_map, sigmaWord_iter_map]
  exact List.isAnagram_map_iff fun _ _ h ↦ by
    simpa only [sigmaLetter_iter_apply, add_left_inj] using h

end CyclicShift

/-! ### 2. The Currie–Rampersad `13`-Uniform Cyclic Morphism -/

section Morphism

/-- Generating image word `0740103050260` of length `13` over `Fin 8`. -/
def crZero : List (Fin 8) := [0, 7, 4, 0, 1, 0, 3, 0, 5, 0, 2, 6, 0]

lemma crZero_def : crZero = [0, 7, 4, 0, 1, 0, 3, 0, 5, 0, 2, 6, 0] := rfl

private lemma length_crZero : crZero.length = 13 := rfl

/-- The Currie–Rampersad `13`-uniform cyclic letter substitution on `Fin 8`, mapping `a` to
`crZero.map (· + a)`. -/
def crSubst (a : Fin 8) : List (Fin 8) := crZero.map (fun x ↦ x + a)

lemma crSubst_def (a : Fin 8) : crSubst a = crZero.map (fun x ↦ x + a) := rfl

@[simp, grind =] lemma crSubst_zero : crSubst 0 = crZero := by simp [crSubst_def]

@[simp, grind =] lemma length_crSubst (a : Fin 8) : (crSubst a).length = 13 := by
  simp [crSubst_def, crZero_def]

/-- `crSubst` is a `13`-uniform substitution on `Fin 8`. -/
theorem isUniformSubst_crSubst : List.IsUniformSubst 13 crSubst := length_crSubst

/-- Shifting the letter `a` by `sigmaLetter` shifts `crSubst a` by `sigmaWord`. -/
lemma crSubst_sigmaLetter (a : Fin 8) : crSubst (sigmaLetter a) = sigmaWord (crSubst a) := by
  simp only [crSubst_def, sigmaLetter_def, sigmaWord_def, List.map_map]
  refine List.map_congr_left fun x _ ↦ ?_
  exact (add_assoc x a 1).symm

/-- `sigmaLetter` is equivariant with respect to `crSubst`. -/
theorem isEquivariantSubst_sigmaLetter_crSubst :
    List.IsEquivariantSubst sigmaLetter crSubst crSubst :=
  crSubst_sigmaLetter

/-- Iterated cyclic shifts commute with `List.subst crSubst`. -/
theorem subst_crSubst_sigmaWord_iter (n : ℕ) (w : List (Fin 8)) :
    List.subst crSubst (sigmaWord^[n] w) = sigmaWord^[n] (List.subst crSubst w) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih, sigmaWord_def,
      sigmaWord_def]
    exact List.subst_map_of_isEquivariantSubst isEquivariantSubst_sigmaLetter_crSubst _

/-- For every `n : ℕ` and `a : Fin 8`, `crSubst (sigmaLetter^[n] a) = sigmaWord^[n] (crSubst a)`.
-/
theorem crSubst_sigmaLetter_iter (n : ℕ) (a : Fin 8) :
    crSubst (sigmaLetter^[n] a) = sigmaWord^[n] (crSubst a) := by
  simpa only [← List.subst_singleton crSubst, sigmaWord_iter_map, List.map_singleton] using
    subst_crSubst_sigmaWord_iter n [a]

/-- Explicit `cons` expansion of `crSubst 0`. -/
lemma crSubst_zero_eq_cons : crSubst 0 = 0 :: [7, 4, 0, 1, 0, 3, 0, 5, 0, 2, 6, 0] := rfl

/-- `crSubst 0` begins with the letter `0`. -/
lemma crSubst_zero_cons : ∃ t, crSubst 0 = 0 :: t :=
  ⟨[7, 4, 0, 1, 0, 3, 0, 5, 0, 2, 6, 0], rfl⟩

/-- Applying `List.subst crSubst` multiplies the length of any word by `13`. -/
@[simp, grind =] theorem length_subst_crSubst (w : List (Fin 8)) :
    (List.subst crSubst w).length = 13 * w.length :=
  List.length_subst_of_isUniformSubst isUniformSubst_crSubst w

private lemma count_crZero (k : Fin 8) : crZero.count k = if (0 : Fin 8) = k then 6 else 1 := by
  fin_cases k <;> decide

private lemma count_map_add (w : List (Fin 8)) (a k : Fin 8) :
    (w.map (fun x ↦ x + a)).count k = w.count (k - a) := by
  have hinj : Function.Injective (fun x : Fin 8 ↦ x + a) := fun _ _ h ↦ add_right_cancel h
  simpa only [sub_add_cancel] using List.count_map_of_injective w (fun x ↦ x + a) hinj (k - a)

/-- Each letter `k : Fin 8` occurs `6` times in `crSubst a` if `a = k` and `1` time if `a ≠ k`.
-/
theorem count_crSubst (a k : Fin 8) : (crSubst a).count k = if a = k then 6 else 1 := by
  rw [crSubst_def, count_map_add, count_crZero]
  have heq : ((0 : Fin 8) = k - a) ↔ a = k := by
    rw [eq_comm, sub_eq_zero, eq_comm]
  simp only [heq]

/-- For every word `w : List (Fin 8)` and letter `k : Fin 8`,
`(List.subst crSubst w).count k = w.length + 5 * w.count k`. -/
theorem count_subst_crSubst (w : List (Fin 8)) (k : Fin 8) :
    (List.subst crSubst w).count k = w.length + 5 * w.count k := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [List.subst_cons, List.count_append, ih, count_crSubst, List.length_cons,
      List.count_cons]
    by_cases h : a = k
    · simp only [h, ↓reduceIte, beq_self_eq_true]; omega
    · have hne : (a == k) = false := beq_false_of_ne h
      simp only [h, ↓reduceIte, hne, Bool.false_eq_true]; omega

end Morphism

/-! ### 3. Fixed Point `crWord` and Finite Iterates `crIter` -/

section FixedPoint

/-- The right-infinite fixed-point word `f^ω(0)` of the Currie–Rampersad substitution `crSubst`.
-/
def crWord : ℕ → Fin 8 := List.morphFixedPoint crSubst 0

lemma crWord_def : crWord = List.morphFixedPoint crSubst 0 := rfl

@[simp, grind =] lemma crWord_zero : crWord 0 = 0 :=
  List.morphFixedPoint_zero crSubst_zero_cons

/-- The `n`-th finite iterate `f^n(0)` of `crSubst` starting from `[0]`. -/
def crIter (n : ℕ) : List (Fin 8) := (List.subst crSubst)^[n] [0]

lemma crIter_def (n : ℕ) : crIter n = (List.subst crSubst)^[n] [0] := rfl
@[simp, grind =] lemma crIter_zero : crIter 0 = [0] := rfl

/-- Recurrence step for `crIter`: `crIter (n + 1) = List.subst crSubst (crIter n)`. -/
lemma crIter_succ (n : ℕ) : crIter (n + 1) = List.subst crSubst (crIter n) :=
  List.subst_iter_succ crSubst n [0]

/-- Each iterate `crIter n` is a prefix of `crIter (n + 1)`. -/
lemma crIter_prefix_succ (n : ℕ) : crIter n <+: crIter (n + 1) :=
  List.subst_iter_prefix_succ crSubst_zero_cons n

/-- Iterates `crIter` are monotone under the prefix order. -/
lemma crIter_prefix_of_le {m n : ℕ} (hmn : m ≤ n) : crIter m <+: crIter n :=
  List.subst_iter_prefix_of_le crSubst_zero_cons hmn

@[simp, grind =] lemma length_crIter (n : ℕ) : (crIter n).length = 13 ^ n := by
  rw [crIter_def, List.length_subst_iter_of_isUniformSubst isUniformSubst_crSubst,
    List.length_singleton, Nat.mul_one]

/-- The `n`-th iterate `crIter n` equals the prefix of length `13 ^ n` of `crWord`. -/
theorem crIter_eq_infPrefix (n : ℕ) : crIter n = List.infPrefix crWord (13 ^ n) :=
  (List.infPrefix_morphFixedPoint_pow isUniformSubst_crSubst (by decide : 2 ≤ 13)
    crSubst_zero_cons n).symm

/-- Every finite iterate `crIter n` is a factor of `crWord`. -/
lemma isFactorOfInf_crIter (n : ℕ) : List.IsFactorOfInf (crIter n) crWord := by
  rw [crIter_eq_infPrefix]
  exact List.isFactorOfInf_infPrefix crWord (13 ^ n)

/-- A finite word `u` is a factor of `crWord` iff `u` is an infix of some iterate `crIter n`. -/
theorem isFactorOfInf_crWord_iff_exists_infix_crIter {u : List (Fin 8)} :
    List.IsFactorOfInf u crWord ↔ ∃ n, u <:+: crIter n :=
  List.isFactorOfInf_morphFixedPoint_iff isUniformSubst_crSubst (by decide : 2 ≤ 13)
    crSubst_zero_cons

/-- Factors of `crWord` are closed under `List.subst crSubst`. -/
theorem isFactorOfInf_subst_crSubst {u : List (Fin 8)} (hu : List.IsFactorOfInf u crWord) :
    List.IsFactorOfInf (List.subst crSubst u) crWord :=
  List.isFactorOfInf_subst_morphFixedPoint isUniformSubst_crSubst (by decide : 2 ≤ 13)
    crSubst_zero_cons hu

/-- Self-similarity on prefixes: `List.subst crSubst (List.infPrefix crWord m)` equals
`List.infPrefix crWord (13 * m)`. -/
theorem subst_crSubst_infPrefix (m : ℕ) :
    List.subst crSubst (List.infPrefix crWord m) = List.infPrefix crWord (13 * m) :=
  List.subst_infPrefix_morphFixedPoint isUniformSubst_crSubst (by decide : 2 ≤ 13)
    crSubst_zero_cons m

/-- Self-similarity on contiguous slices: `List.subst crSubst (List.infSlice crWord i m)` equals
`List.infSlice crWord (13 * i) (13 * m)`. -/
theorem subst_crSubst_infSlice (i m : ℕ) :
    List.subst crSubst (List.infSlice crWord i m) = List.infSlice crWord (13 * i) (13 * m) :=
  List.subst_infSlice_morphFixedPoint isUniformSubst_crSubst (by decide : 2 ≤ 13)
    crSubst_zero_cons i m

/-- Each aligned length-`13` block `List.infSlice crWord (13 * i) 13` equals
`crSubst (crWord i)`. -/
lemma infSlice_crWord_mul (i : ℕ) :
    List.infSlice crWord (13 * i) 13 = crSubst (crWord i) :=
  List.infSlice_morphFixedPoint_mul isUniformSubst_crSubst (by decide : 2 ≤ 13)
    crSubst_zero_cons i

/-- Block-coordinate fixed-point identity for `crWord` at index `13 * q + r` (`r < 13`). -/
lemma crWord_mul_add (q : ℕ) {r : ℕ} (hr : r < 13) :
    crWord (13 * q + r) = (crSubst (crWord q))[r]'(by rw [length_crSubst]; exact hr) :=
  List.morphFixedPoint_mul_add isUniformSubst_crSubst (by decide : 2 ≤ 13)
    crSubst_zero_cons q hr

/-- Division-remainder fixed-point identity for `crWord`. -/
lemma crWord_div_mod (n : ℕ) :
    crWord n = (crSubst (crWord (n / 13)))[n % 13]'(by
      rw [length_crSubst]; exact Nat.mod_lt n (by decide)) :=
  List.morphFixedPoint_div_mod isUniformSubst_crSubst (by decide : 2 ≤ 13)
    crSubst_zero_cons n

/-- `[0, 7, 4, 0, 1, 0, 3, 0, 5, 0, 2]` is a prefix of `crSubst 0`. -/
lemma prefix_eleven_prefix_crSubst_zero :
    ([0, 7, 4, 0, 1, 0, 3, 0, 5, 0, 2] : List (Fin 8)) <+: crSubst 0 :=
  ⟨[6, 0], rfl⟩

/-- The length-`11` prefix of `crWord` is `[0, 7, 4, 0, 1, 0, 3, 0, 5, 0, 2]`. -/
theorem crWord_prefix_eleven :
    List.infPrefix crWord 11 = [0, 7, 4, 0, 1, 0, 3, 0, 5, 0, 2] := by
  have h13 : List.infPrefix crWord 13 = crSubst 0 := by
    rw [show (13 : ℕ) = 13 ^ 1 from rfl, ← crIter_eq_infPrefix 1, crIter_succ, crIter_zero,
      List.subst_singleton]
  have h11 : List.infPrefix crWord 11 = (List.infPrefix crWord 13).take 11 := by
    rw [List.infPrefix_take]; rfl
  rw [h11, h13, crSubst_zero, crZero_def]
  decide

end FixedPoint

/-! ### 4. Proper Boundary Count Bounds, Adjacency, Alignment, and Parsing -/

section BoundaryAndAlignment

private lemma map_sub_crSubst (a : Fin 8) : (crSubst a).map (fun x ↦ x - a) = crZero := by
  rw [crSubst_def, List.map_map]
  exact (List.map_congr_left fun x _ ↦ add_sub_cancel_right x a).trans (List.map_id crZero)

private lemma prefix_map_sub_crZero {p : List (Fin 8)} {a : Fin 8} (hp : p <+: crSubst a) :
    p.map (fun x ↦ x - a) = crZero.take p.length := by
  have hpref : p.map (fun x ↦ x - a) <+: crZero := map_sub_crSubst a ▸ hp.map (fun x ↦ x - a)
  rcases hpref with ⟨r, hr⟩
  conv_rhs => rw [← hr, ← List.length_map (f := fun x ↦ x - a) (as := p), List.take_left]

private lemma suffix_map_sub_crZero {s : List (Fin 8)} {b : Fin 8} (hs : s <:+ crSubst b) :
    s.map (fun x ↦ x - b) = crZero.drop (13 - s.length) := by
  have hsuff : s.map (fun x ↦ x - b) <:+ crZero := map_sub_crSubst b ▸ hs.map (fun x ↦ x - b)
  rcases hsuff with ⟨l, hl⟩
  have hlen : l.length = 13 - s.length := by
    have h0 := congrArg List.length hl
    simp only [List.length_append, List.length_map, crZero_def, List.length_cons,
      List.length_nil] at h0
    omega
  rw [← hl, List.drop_left' hlen]

private lemma count_map_sub_zero (w : List (Fin 8)) (a : Fin 8) :
    (w.map (fun x ↦ x - a)).count 0 = w.count a := by
  have hinj : Function.Injective (fun x : Fin 8 ↦ x - a) := fun x y h ↦ by
    simpa only [sub_add_cancel] using congrArg (· + a) h
  simpa only [sub_self] using List.count_map_of_injective w (fun x ↦ x - a) hinj a

/-- Every proper prefix `p` of `crSubst a` (`p.length ≤ 12`) contains `a` at most `5` times. -/
theorem count_prefix_crSubst_self_le {p : List (Fin 8)} {a : Fin 8}
    (hp : p <+: crSubst a) (hlen : p.length ≤ 12) : p.count a ≤ 5 := by
  rw [← count_map_sub_zero p a, prefix_map_sub_crZero hp]
  exact (by decide : ∀ m : Fin 13, (crZero.take m.1).count 0 ≤ 5)
    ⟨p.length, Nat.lt_succ_of_le hlen⟩

/-- Every prefix `p` of `crSubst a` contains any letter `k ≠ a` at most once. -/
theorem count_prefix_crSubst_ne_le {p : List (Fin 8)} {a k : Fin 8}
    (hp : p <+: crSubst a) (hne : k ≠ a) : p.count k ≤ 1 := by
  calc p.count k ≤ (crSubst a).count k := hp.sublist.count_le k
    _ = 1 := by simp only [count_crSubst, hne.symm, ↓reduceIte]

/-- Every proper suffix `s` of `crSubst b` (`s.length ≤ 12`) contains `b` at most `5` times. -/
theorem count_suffix_crSubst_self_le {s : List (Fin 8)} {b : Fin 8}
    (hs : s <:+ crSubst b) (hlen : s.length ≤ 12) : s.count b ≤ 5 := by
  rw [← count_map_sub_zero s b, suffix_map_sub_crZero hs]
  exact (by decide : ∀ m : Fin 13, (crZero.drop (13 - m.1)).count 0 ≤ 5)
    ⟨s.length, Nat.lt_succ_of_le hlen⟩

/-- Every suffix `s` of `crSubst b` contains any letter `k ≠ b` at most once. -/
theorem count_suffix_crSubst_ne_le {s : List (Fin 8)} {b k : Fin 8}
    (hs : s <:+ crSubst b) (hne : k ≠ b) : s.count k ≤ 1 := by
  calc s.count k ≤ (crSubst b).count k := hs.sublist.count_le k
    _ = 1 := by simp only [count_crSubst, hne.symm, ↓reduceIte]

/-- Any proper prefix of `crSubst k` containing at least `4` occurrences of `k` has length at
least `8`. -/
theorem eight_le_length_of_prefix_four_le_count {p : List (Fin 8)} {k : Fin 8}
    (hp : p <+: crSubst k) (hlen : p.length ≤ 12) (hcount : 4 ≤ p.count k) :
    8 ≤ p.length := by
  rw [← count_map_sub_zero p k, prefix_map_sub_crZero hp] at hcount
  exact (by decide : ∀ m : Fin 13, 4 ≤ (crZero.take m.1).count 0 → 8 ≤ m.1)
    ⟨p.length, Nat.lt_succ_of_le hlen⟩ hcount

/-- Any proper prefix of `crSubst k` containing at least `5` occurrences of `k` has length at
least `10`. -/
theorem ten_le_length_of_prefix_five_le_count {p : List (Fin 8)} {k : Fin 8}
    (hp : p <+: crSubst k) (hlen : p.length ≤ 12) (hcount : 5 ≤ p.count k) :
    10 ≤ p.length := by
  rw [← count_map_sub_zero p k, prefix_map_sub_crZero hp] at hcount
  exact (by decide : ∀ m : Fin 13, 5 ≤ (crZero.take m.1).count 0 → 10 ≤ m.1)
    ⟨p.length, Nat.lt_succ_of_le hlen⟩ hcount

/-- Any proper suffix of `crSubst k` containing at least `4` occurrences of `k` has length at
least `8`. -/
theorem eight_le_length_of_suffix_four_le_count {s : List (Fin 8)} {k : Fin 8}
    (hs : s <:+ crSubst k) (hlen : s.length ≤ 12) (hcount : 4 ≤ s.count k) :
    8 ≤ s.length := by
  rw [← count_map_sub_zero s k, suffix_map_sub_crZero hs] at hcount
  exact (by decide : ∀ m : Fin 13, 4 ≤ (crZero.drop (13 - m.1)).count 0 → 8 ≤ m.1)
    ⟨s.length, Nat.lt_succ_of_le hlen⟩ hcount

/-- Any proper suffix of `crSubst k` containing at least `5` occurrences of `k` has length at
least `10`. -/
theorem ten_le_length_of_suffix_five_le_count {s : List (Fin 8)} {k : Fin 8}
    (hs : s <:+ crSubst k) (hlen : s.length ≤ 12) (hcount : 5 ≤ s.count k) :
    10 ≤ s.length := by
  rw [← count_map_sub_zero s k, suffix_map_sub_crZero hs] at hcount
  exact (by decide : ∀ m : Fin 13, 5 ≤ (crZero.drop (13 - m.1)).count 0 → 10 ≤ m.1)
    ⟨s.length, Nat.lt_succ_of_le hlen⟩ hcount

private lemma crZero_getElem_ne_succ :
    ∀ r : Fin 12,
      crZero[r.1]'(by rw [length_crZero]; omega) ≠
        crZero[r.1 + 1]'(by rw [length_crZero]; omega) := by
  decide

private lemma getElem_crSubst (a : Fin 8) {r : ℕ} (hr : r < 13) :
    (crSubst a)[r]'(by rw [length_crSubst]; exact hr) =
      crZero[r]'(by rw [length_crZero]; exact hr) + a := by
  simp only [crSubst_def, List.getElem_map]

/-- No two adjacent letters in `crWord` are equal. -/
theorem crWord_ne_succ : ∀ i : ℕ, crWord i ≠ crWord (i + 1) := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    set q := i / 13
    set r := i % 13
    have hqr : 13 * q + r = i := by rw [Nat.mul_comm]; exact Nat.div_add_mod' i 13
    have hr_lt : r < 13 := Nat.mod_lt i (by decide)
    by_cases hr12 : r < 12
    · have hi : crWord i = (crSubst (crWord q))[r]'(by rw [length_crSubst]; exact hr_lt) := by
        conv_lhs => rw [← hqr]
        exact crWord_mul_add q hr_lt
      have hi1 : crWord (i + 1) =
          (crSubst (crWord q))[r + 1]'(by rw [length_crSubst]; omega) := by
        rw [show i + 1 = 13 * q + (r + 1) by omega]
        exact crWord_mul_add q (by omega)
      rw [hi, hi1, getElem_crSubst _ hr_lt, getElem_crSubst _ (by omega)]
      intro heq
      exact crZero_getElem_ne_succ ⟨r, hr12⟩ (add_right_cancel heq)
    · have hr_eq : r = 12 := by omega
      have hi : crWord i = crWord q := by
        conv_lhs => rw [← hqr, hr_eq]
        rw [crWord_mul_add q (by decide : 12 < 13), getElem_crSubst _ (by decide : 12 < 13)]
        exact zero_add _
      have hi1 : crWord (i + 1) = crWord (q + 1) := by
        rw [show i + 1 = 13 * (q + 1) + 0 by omega]
        rw [crWord_mul_add (q + 1) (by decide : 0 < 13),
          getElem_crSubst _ (by decide : 0 < 13)]
        exact zero_add _
      rw [hi, hi1]
      exact ih q (by omega)

private lemma crZero_shift_prefix_ne :
    ∀ t : Fin 3,
      ¬ (crZero[t.1 + 1]'(by rw [length_crZero]; omega) =
          crZero[0]'(by rw [length_crZero]; omega) ∧
        crZero[t.1 + 2]'(by rw [length_crZero]; omega) =
          crZero[1]'(by rw [length_crZero]; omega)) := by
  decide

private lemma crZero_shift_suffix_ne :
    ∀ t : Fin 3,
      ¬ (crZero[t.1 + 8]'(by rw [length_crZero]; omega) =
          crZero[11]'(by rw [length_crZero]; omega) ∧
        crZero[t.1 + 9]'(by rw [length_crZero]; omega) =
          crZero[12]'(by rw [length_crZero]; omega)) := by
  decide

private lemma crWord_eq_crZero_add_of_infSlice_eq {i : ℕ} {k : Fin 8}
    (h : List.infSlice crWord i 13 = crSubst k) {j : ℕ} (hj : j < 13) :
    crWord (i + j) = crZero[j]'(by rw [length_crZero]; exact hj) + k := by
  have hg := congrArg (fun l ↦ l[j]?) h
  rw [List.getElem?_eq_getElem (by rw [List.length_infSlice]; exact hj),
    List.getElem?_eq_getElem (by rw [length_crSubst]; exact hj), List.getElem_infSlice,
    Option.some.injEq, getElem_crSubst k hj] at hg
  exact hg

/-- Every occurrence of an image block `crSubst k` inside `crWord` starts at an index divisible by
`13`. -/
theorem dvd_index_of_infSlice_eq_crSubst {i : ℕ} {k : Fin 8}
    (h : List.infSlice crWord i 13 = crSubst k) : 13 ∣ i := by
  rw [Nat.dvd_iff_mod_eq_zero]
  by_contra hr0
  set q := i / 13
  set r := i % 13
  have hqr : 13 * q + r = i := by rw [Nat.mul_comm]; exact Nat.div_add_mod' i 13
  have hr_lt : r < 13 := Nat.mod_lt i (by decide)
  let s := List.infSlice crWord i (13 - r)
  let p := List.infSlice crWord (13 * (q + 1)) r
  have hslice : List.infSlice crWord i 13 = s ++ p := by
    conv_lhs =>
      rw [show (13 : ℕ) = (13 - r) + r by omega, List.infSlice_add,
        show i + (13 - r) = 13 * (q + 1) by omega]
  have hs_suff : s <:+ crSubst (crWord q) := by
    rw [← infSlice_crWord_mul q]
    refine ⟨List.infSlice crWord (13 * q) r, ?_⟩
    dsimp only [s]
    rw [show i = 13 * q + r from hqr.symm, ← List.infSlice_add, show r + (13 - r) = 13 by omega]
  have hp_pref : p <+: crSubst (crWord (q + 1)) := by
    rw [← infSlice_crWord_mul (q + 1)]
    refine ⟨List.infSlice crWord (13 * (q + 1) + r) (13 - r), ?_⟩
    dsimp only [p]
    rw [← List.infSlice_add, show r + (13 - r) = 13 by omega]
  have hs_len : s.length ≤ 12 := by simp only [s, List.length_infSlice]; omega
  have hp_len : p.length ≤ 12 := by simp only [p, List.length_infSlice]; omega
  have hcnt : s.count k + p.count k = 6 := by
    rw [← List.count_append, ← hslice, h, count_crSubst]
    simp only [↓reduceIte]
  have hqne : crWord q ≠ crWord (q + 1) := crWord_ne_succ q
  by_cases hqk : crWord q = k
  · have hq1k : k ≠ crWord (q + 1) := by rw [← hqk]; exact hqne
    have hp1 : p.count k ≤ 1 := count_prefix_crSubst_ne_le hp_pref hq1k
    have hs5 : 5 ≤ s.count k := by omega
    have hs10 : 10 ≤ s.length :=
      ten_le_length_of_suffix_five_le_count (hqk ▸ hs_suff) hs_len hs5
    have hr3 : r ≤ 3 := by simp only [s, List.length_infSlice] at hs10; omega
    have h0 := crWord_eq_crZero_add_of_infSlice_eq h (by decide : 0 < 13)
    have h1 := crWord_eq_crZero_add_of_infSlice_eq h (by decide : 1 < 13)
    have h0' : crWord (i + 0) = crZero[r]'(by rw [length_crZero]; exact hr_lt) + k := by
      rw [Nat.add_zero, ← hqr, crWord_mul_add q hr_lt, getElem_crSubst _ hr_lt, hqk]
    have h1' : crWord (i + 1) = crZero[r + 1]'(by rw [length_crZero]; omega) + k := by
      rw [show i + 1 = 13 * q + (r + 1) by omega, crWord_mul_add q (by omega),
        getElem_crSubst _ (by omega), hqk]
    exact crZero_shift_prefix_ne ⟨r - 1, by omega⟩
      ⟨by simpa only [show r - 1 + 1 = r by omega] using add_right_cancel (h0'.symm.trans h0),
        by simpa only [show r - 1 + 2 = r + 1 by omega] using add_right_cancel (h1'.symm.trans h1)⟩
  · have hs1 : s.count k ≤ 1 := count_suffix_crSubst_ne_le hs_suff (Ne.symm hqk)
    have hq1k : crWord (q + 1) = k := by
      by_contra hne
      have hp1 : p.count k ≤ 1 := count_prefix_crSubst_ne_le hp_pref (Ne.symm hne)
      omega
    have hp5 : 5 ≤ p.count k := by omega
    have hp10 : 10 ≤ p.length :=
      ten_le_length_of_prefix_five_le_count (hq1k ▸ hp_pref) hp_len hp5
    have hr10 : 10 ≤ r := by simp only [p, List.length_infSlice] at hp10; exact hp10
    have h11 := crWord_eq_crZero_add_of_infSlice_eq h (by decide : 11 < 13)
    have h12 := crWord_eq_crZero_add_of_infSlice_eq h (by decide : 12 < 13)
    have h11' : crWord (i + 11) = crZero[r - 2]'(by rw [length_crZero]; omega) + k := by
      rw [show i + 11 = 13 * (q + 1) + (r - 2) by omega,
        crWord_mul_add (q + 1) (by omega), getElem_crSubst _ (by omega), hq1k]
    have h12' : crWord (i + 12) = crZero[r - 1]'(by rw [length_crZero]; omega) + k := by
      rw [show i + 12 = 13 * (q + 1) + (r - 1) by omega,
        crWord_mul_add (q + 1) (by omega), getElem_crSubst _ (by omega), hq1k]
    exact crZero_shift_suffix_ne ⟨r - 10, by omega⟩
      ⟨by simpa only [show r - 10 + 8 = r - 2 by omega] using
          add_right_cancel (h11'.symm.trans h11),
        by simpa only [show r - 10 + 9 = r - 1 by omega] using
          add_right_cancel (h12'.symm.trans h12)⟩

/-- Boundary-block decomposition for any slice `List.infSlice crWord S L` with `12 ≤ L`. -/
theorem exists_boundary_decomp_crWord (S : ℕ) {L : ℕ} (hlen : 12 ≤ L) :
    ∃ (b a₀ : Option (Fin 8)) (s p x : List (Fin 8)),
      List.infSlice crWord S L = s ++ List.subst crSubst x ++ p ∧
      s <:+ (match b with | none => [] | some b₀ => crSubst b₀) ∧ s.length ≤ 12 ∧
      p <+: (match a₀ with | none => [] | some a' => crSubst a') ∧ p.length ≤ 12 ∧
      Option.toList b ++ x ++ Option.toList a₀ <:+:
        List.infSlice crWord (S / 13) ((S + L + 12) / 13 - S / 13) ∧
      List.IsFactorOfInf (Option.toList b ++ x ++ Option.toList a₀) crWord := by
  obtain ⟨b, a₀, s, p, x, heq, hs, hslen, hp, hplen, hinf, hfac⟩ :=
    List.exists_boundary_decomp_of_infSlice_morphFixedPoint isUniformSubst_crSubst
      (by decide : 2 ≤ 13) crSubst_zero_cons (S := S) hlen
  exact ⟨b, a₀, s, p, x, heq, by cases b <;> exact hs, Nat.lt_succ_iff.mp hslen,
    by cases a₀ <;> exact hp, Nat.lt_succ_iff.mp hplen, hinf, hfac⟩

/-- Boundary-block decomposition for any factor `X` of `crWord` with `12 ≤ X.length`. -/
theorem exists_boundary_decomp_of_isFactorOfInf_crWord {X : List (Fin 8)}
    (hX : List.IsFactorOfInf X crWord) (hlen : 12 ≤ X.length) :
    ∃ (b a₀ : Option (Fin 8)) (s p x : List (Fin 8)),
      X = s ++ List.subst crSubst x ++ p ∧
      s <:+ (match b with | none => [] | some b₀ => crSubst b₀) ∧ s.length ≤ 12 ∧
      p <+: (match a₀ with | none => [] | some a' => crSubst a') ∧ p.length ≤ 12 ∧
      List.IsFactorOfInf (Option.toList b ++ x ++ Option.toList a₀) crWord := by
  rcases hX with ⟨S, hS⟩
  obtain ⟨b, a₀, s, p, x, heq, hs, hslen, hp, hplen, _, hfac⟩ :=
    exists_boundary_decomp_crWord S hlen
  exact ⟨b, a₀, s, p, x, hS ▸ heq, by cases b <;> exact hs, hslen,
    by cases a₀ <;> exact hp, hplen, hfac⟩

end BoundaryAndAlignment

end Papers.arxiv_2312_16665
