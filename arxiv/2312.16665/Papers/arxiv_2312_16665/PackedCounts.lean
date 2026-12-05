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

public import Papers.arxiv_2312_16665.SearchDepth

/-!
# Base-`1024` Packed Letter Counts and Prefix-Range Extraction (`arXiv:2312.16665v1`)

Provides the base-`1024` packed letter-count encodings and `O(se.length)` block-range prefix
extraction used by the Section 6 kernel checkers in
James D. Currie and Narad Rampersad, *"A small morphism giving Abelian repetition threshold less
than 2"* (`main.tex`, `arXiv:2312.16665v1`):

1. **Base-`1024` packed letter-count encodings** (`packStep`, `toNatWord`, `wordPack`,
   `isAnagram_iff_wordPack_eq`, `prefPacked`, `wordPack_slice_eq_iff`) reducing 8-letter anagram
   tests on words of length `< 1024` to single `Nat` additions and comparisons.
2. **`Nat`-level substitution, normalization, and block-range prefix lookup** (`addMod8`,
   `subMod8`, `crBlock`, `substNat`, `normWord`, `normFinWord`, `listEq`, `memWord`, `memPair`,
   `prefBlock`, `crBlkData`, `skipBlocksAcc`, `expandBlocksN`, `prefRange`,
   `headD_prefRange_one`).

## Main declarations

- `Papers.arxiv_2312_16665.toNatWord`, `Papers.arxiv_2312_16665.wordPack`,
  `Papers.arxiv_2312_16665.isAnagram_iff_wordPack_eq`.
- `Papers.arxiv_2312_16665.normWord`, `Papers.arxiv_2312_16665.normFinWord`,
  `Papers.arxiv_2312_16665.substNat`.
- `Papers.arxiv_2312_16665.prefRange`, `Papers.arxiv_2312_16665.getElem_prefRange_of_lt`,
  `Papers.arxiv_2312_16665.headD_prefRange_one`.

## Source correspondence

Supports Section 6 (`Search result and bound`) of `main.tex`
(`arXiv:2312.16665v1`), consumed by `Papers.arxiv_2312_16665.FiniteSearchCert` and
`Papers.arxiv_2312_16665.FiniteSearch`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2312_16665

/-! ### 1. Base-`1024` Packed Letter Counts and Soundness -/

section PackedCounts

/-- Base-`1024` weight `1024 ^ k` assigned to letter `k < 8`. -/
def packStep : ℕ → ℕ
  | 0 => 1
  | 1 => 1024
  | 2 => 1048576
  | 3 => 1073741824
  | 4 => 1099511627776
  | 5 => 1125899906842624
  | 6 => 1152921504606846976
  | _ => 1180591620717411303424

lemma packStep_def (a : ℕ) :
    packStep a = match a with
      | 0 => 1
      | 1 => 1024
      | 2 => 1048576
      | 3 => 1073741824
      | 4 => 1099511627776
      | 5 => 1125899906842624
      | 6 => 1152921504606846976
      | _ => 1180591620717411303424 := rfl

private lemma packStep_fin8 (a : Fin 8) : packStep a.1 = 1024 ^ a.1 := by
  fin_cases a <;> rfl

/-- Converts a word over `Fin 8` into its underlying `List ℕ` of letter values `< 8`. -/
def toNatWord (w : List (Fin 8)) : List ℕ := w.map Fin.val

lemma toNatWord_def (w : List (Fin 8)) : toNatWord w = w.map Fin.val := rfl
@[simp, grind =] lemma toNatWord_nil : toNatWord [] = [] := rfl
@[simp, grind =] lemma toNatWord_cons (a : Fin 8) (w : List (Fin 8)) :
    toNatWord (a :: w) = a.1 :: toNatWord w := rfl
@[simp, grind =] lemma toNatWord_append (u v : List (Fin 8)) :
    toNatWord (u ++ v) = toNatWord u ++ toNatWord v := List.map_append
@[simp, grind =] lemma length_toNatWord (w : List (Fin 8)) :
    (toNatWord w).length = w.length := List.length_map _

lemma toNatWord_injective : Function.Injective toNatWord :=
  List.map_injective_iff.mpr Fin.val_injective

/-- Total base-`1024` packed count of a `List ℕ` word. -/
def wordPack : List ℕ → ℕ
  | [] => 0
  | x :: xs => packStep x + wordPack xs

lemma wordPack_def (w : List ℕ) :
    wordPack w = match w with | [] => 0 | x :: xs => packStep x + wordPack xs := by
  cases w <;> rfl

@[simp, grind =] lemma wordPack_nil : wordPack [] = 0 := rfl
@[simp, grind =] lemma wordPack_cons (x : ℕ) (xs : List ℕ) :
    wordPack (x :: xs) = packStep x + wordPack xs := rfl

lemma wordPack_append (u v : List ℕ) : wordPack (u ++ v) = wordPack u + wordPack v := by
  induction u with
  | nil => simp
  | cons x xs ih => simp only [List.cons_append, wordPack_cons, ih, Nat.add_assoc]

private lemma wordPack_eq_of_perm {l₁ l₂ : List ℕ} (hp : l₁.Perm l₂) :
    wordPack l₁ = wordPack l₂ := by
  induction hp with
  | nil => rfl
  | cons x _ ih => simp only [wordPack_cons, ih]
  | swap x y l => simp only [wordPack_cons, ← Nat.add_assoc, Nat.add_comm (packStep x)]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

lemma wordPack_eq_of_isAnagram {u v : List (Fin 8)} (h : u.IsAnagram v) :
    wordPack (toNatWord u) = wordPack (toNatWord v) :=
  wordPack_eq_of_perm (h.map Fin.val)

private lemma base1024_digit_extract :
    ∀ c0 c1 c2 c3 c4 c5 c6 c7 d0 d1 d2 d3 d4 d5 d6 d7 : ℕ,
      c0 < 1024 → c1 < 1024 → c2 < 1024 → c3 < 1024 →
      c4 < 1024 → c5 < 1024 → c6 < 1024 → c7 < 1024 →
      d0 < 1024 → d1 < 1024 → d2 < 1024 → d3 < 1024 →
      d4 < 1024 → d5 < 1024 → d6 < 1024 → d7 < 1024 →
      c0 + 1024 * c1 + 1024 ^ 2 * c2 + 1024 ^ 3 * c3 +
        1024 ^ 4 * c4 + 1024 ^ 5 * c5 + 1024 ^ 6 * c6 + 1024 ^ 7 * c7 =
      d0 + 1024 * d1 + 1024 ^ 2 * d2 + 1024 ^ 3 * d3 +
        1024 ^ 4 * d4 + 1024 ^ 5 * d5 + 1024 ^ 6 * d6 + 1024 ^ 7 * d7 →
      c0 = d0 ∧ c1 = d1 ∧ c2 = d2 ∧ c3 = d3 ∧ c4 = d4 ∧ c5 = d5 ∧ c6 = d6 ∧ c7 = d7 := by
  intro c0 c1 c2 c3 c4 c5 c6 c7 d0 d1 d2 d3 d4 d5 d6 d7
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

private lemma wordPack_toNatWord_expand (u : List (Fin 8)) :
    wordPack (toNatWord u) =
      u.count 0 + 1024 * u.count 1 + 1024 ^ 2 * u.count 2 + 1024 ^ 3 * u.count 3 +
      1024 ^ 4 * u.count 4 + 1024 ^ 5 * u.count 5 + 1024 ^ 6 * u.count 6 +
      1024 ^ 7 * u.count 7 := by
  induction u with
  | nil => simp
  | cons a xs ih =>
    rw [toNatWord_cons, wordPack_cons, ih, packStep_fin8]
    fin_cases a <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, List.count_cons,
      beq_iff_eq, Fin.reduceEq, ↓reduceIte] <;> omega

/-- Two words `u, v : List (Fin 8)` of length `< 1024` are anagrams if and only if their packed
base-`1024` counts agree. -/
theorem isAnagram_iff_wordPack_eq {u v : List (Fin 8)} (hu : u.length < 1024)
    (hv : v.length < 1024) :
    u.IsAnagram v ↔ wordPack (toNatWord u) = wordPack (toNatWord v) := by
  refine ⟨wordPack_eq_of_isAnagram, fun heq ↦ ?_⟩
  rw [wordPack_toNatWord_expand, wordPack_toNatWord_expand] at heq
  have hcu : ∀ k : Fin 8, u.count k < 1024 := fun k ↦ Nat.lt_of_le_of_lt List.count_le_length hu
  have hcv : ∀ k : Fin 8, v.count k < 1024 := fun k ↦ Nat.lt_of_le_of_lt List.count_le_length hv
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := base1024_digit_extract
    (u.count 0) (u.count 1) (u.count 2) (u.count 3)
    (u.count 4) (u.count 5) (u.count 6) (u.count 7)
    (v.count 0) (v.count 1) (v.count 2) (v.count 3)
    (v.count 4) (v.count 5) (v.count 6) (v.count 7)
    (hcu 0) (hcu 1) (hcu 2) (hcu 3) (hcu 4) (hcu 5) (hcu 6) (hcu 7)
    (hcv 0) (hcv 1) (hcv 2) (hcv 3) (hcv 4) (hcv 5) (hcv 6) (hcv 7) heq
  rw [List.isAnagram_iff_count]
  intro k
  fin_cases k
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7

/-- Prefix-sum list of base-`1024` packed counts starting from accumulator `acc`. -/
def prefPacked (acc : ℕ) : List ℕ → List ℕ
  | [] => [acc]
  | x :: xs => acc :: prefPacked (acc + packStep x) xs

lemma prefPacked_def (acc : ℕ) (w : List ℕ) :
    prefPacked acc w = match w with
      | [] => [acc]
      | x :: xs => acc :: prefPacked (acc + packStep x) xs := by
  cases w <;> rfl

lemma length_prefPacked (acc : ℕ) (w : List ℕ) :
    (prefPacked acc w).length = w.length + 1 := by
  induction w generalizing acc with
  | nil => rfl
  | cons x xs ih => simp only [prefPacked, List.length_cons, ih]

lemma getElem_prefPacked (acc : ℕ) (w : List ℕ) {i : ℕ} (hi : i ≤ w.length) :
    (prefPacked acc w)[i]'(by rw [length_prefPacked]; omega) = acc + wordPack (w.take i) := by
  induction w generalizing acc i with
  | nil =>
    have hi0 : i = 0 := Nat.le_zero.mp hi
    subst hi0
    simp [prefPacked]
  | cons x xs ih =>
    cases i with
    | zero => simp [prefPacked]
    | succ j =>
      have hj : j ≤ xs.length := by simpa using hi
      simp only [prefPacked, List.getElem_cons_succ, ih (acc + packStep x) hj,
        List.take_succ_cons, wordPack_cons, Nat.add_assoc]

lemma drop_headD_prefPacked (w : List ℕ) {i : ℕ} (hi : i ≤ w.length) :
    ((prefPacked 0 w).drop i).headD 0 = wordPack (w.take i) := by
  have hlt : i < (prefPacked 0 w).length := by rw [length_prefPacked]; omega
  rw [List.drop_eq_getElem_cons hlt, List.headD_cons, getElem_prefPacked 0 w hi, Nat.zero_add]

lemma wordPack_slice_eq_iff {w : List ℕ} {a b c d : ℕ}
    (hab : a ≤ b) (hcd : c ≤ d) :
    wordPack ((w.drop a).take (b - a)) = wordPack ((w.drop c).take (d - c)) ↔
      wordPack (w.take b) + wordPack (w.take c) = wordPack (w.take a) + wordPack (w.take d) := by
  have split_pack : ∀ p q : ℕ, p ≤ q → wordPack (w.take q) =
      wordPack (w.take p) + wordPack ((w.drop p).take (q - p)) := fun p q hpq ↦ by
    have ht : w.take q = w.take p ++ (w.drop p).take (q - p) := by
      conv_lhs => rw [show q = p + (q - p) by omega, List.take_add]
    rw [ht, wordPack_append]
  rw [split_pack a b hab, split_pack c d hcd]
  omega

end PackedCounts

/-! ### 2. `Nat`-Level Substitution, Normalization, and Block-Range Prefix Lookup -/

section NatSubstAndBlocks

/-- Addition modulo `8` for `x < 8` and `a < 8`. -/
def addMod8 (x a : ℕ) : ℕ :=
  let s := x + a
  cond (Nat.blt s 8) s (s - 8)

lemma addMod8_def (x a : ℕ) :
    addMod8 x a = (let s := x + a; cond (Nat.blt s 8) s (s - 8)) := rfl

/-- Subtraction modulo `8` for `x < 8` and `a < 8`. -/
def subMod8 (x a : ℕ) : ℕ :=
  cond (Nat.ble a x) (x - a) (x + 8 - a)

lemma subMod8_def (x a : ℕ) :
    subMod8 x a = cond (Nat.ble a x) (x - a) (x + 8 - a) := rfl

private lemma subMod8_fin8 (x a : Fin 8) : subMod8 x.1 a.1 = (x - a).1 := by
  fin_cases x <;> fin_cases a <;> rfl

/-- `13`-letter `Nat` block corresponding to `crSubst a`. -/
def crBlock (a : ℕ) : List ℕ :=
  [a, addMod8 7 a, addMod8 4 a, a, addMod8 1 a, a, addMod8 3 a, a,
   addMod8 5 a, a, addMod8 2 a, addMod8 6 a, a]

lemma crBlock_def (a : ℕ) :
    crBlock a = [a, addMod8 7 a, addMod8 4 a, a, addMod8 1 a, a, addMod8 3 a, a,
      addMod8 5 a, a, addMod8 2 a, addMod8 6 a, a] := rfl

lemma crBlock_toNat (a : Fin 8) : crBlock a.1 = toNatWord (crSubst a) := by
  fin_cases a <;> rfl

/-- `Nat`-level word substitution matching `List.subst crSubst` on `toNatWord`. -/
def substNat : List ℕ → List ℕ
  | [] => []
  | a :: ws => crBlock a ++ substNat ws

lemma substNat_def (w : List ℕ) :
    substNat w = match w with | [] => [] | a :: ws => crBlock a ++ substNat ws := by
  cases w <;> rfl

@[simp, grind =] lemma substNat_nil : substNat [] = [] := rfl
@[simp, grind =] lemma substNat_cons (a : ℕ) (ws : List ℕ) :
    substNat (a :: ws) = crBlock a ++ substNat ws := rfl

lemma substNat_toNatWord (w : List (Fin 8)) :
    substNat (toNatWord w) = toNatWord (List.subst crSubst w) := by
  induction w with
  | nil => rfl
  | cons a ws ih =>
    rw [toNatWord_cons, substNat_cons, List.subst_cons, toNatWord_append, crBlock_toNat, ih]

lemma length_substNat (w : List ℕ) : (substNat w).length = 13 * w.length := by
  induction w with
  | nil => rfl
  | cons a ws ih =>
    simp only [substNat_cons, List.length_append, crBlock_def, List.length_cons,
      List.length_nil, ih]
    omega

/-- Normalizes a nonempty `Nat` word over `0..7` by subtracting its first letter modulo `8`. -/
def normWord : List ℕ → List ℕ
  | [] => []
  | a :: xs => 0 :: xs.map (fun x ↦ subMod8 x a)

lemma normWord_def (w : List ℕ) :
    normWord w = match w with | [] => [] | a :: xs => 0 :: xs.map (fun x ↦ subMod8 x a) := by
  cases w <;> rfl

/-- Canonical shift-normalized `Fin 8` word subtracting its first letter. -/
def normFinWord : List (Fin 8) → List (Fin 8)
  | [] => []
  | a :: xs => 0 :: xs.map (fun x ↦ x - a)

lemma normFinWord_def (w : List (Fin 8)) :
    normFinWord w = match w with | [] => [] | a :: xs => 0 :: xs.map (fun x ↦ x - a) := by
  cases w <;> rfl

lemma toNatWord_normFinWord (w : List (Fin 8)) :
    toNatWord (normFinWord w) = normWord (toNatWord w) := by
  cases w with
  | nil => rfl
  | cons a xs =>
    rw [normFinWord, toNatWord_cons, toNatWord_cons, normWord]
    congr 1
    rw [toNatWord_def, toNatWord_def, List.map_map, List.map_map]
    exact List.map_congr_left fun x _ ↦ (subMod8_fin8 x a).symm

lemma shiftEquiv_normFinWord (w : List (Fin 8)) : ShiftEquiv w (normFinWord w) := by
  cases w with
  | nil => exact ShiftEquiv.refl []
  | cons a xs =>
    open scoped Fin.NatCast in
    refine ⟨a.1, ?_⟩
    have hcast : ((a.1 : ℕ) : Fin 8) = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
    simp only [normFinWord, sigmaWord_iter_apply, List.map_cons, List.map_map,
      Function.comp_def, zero_add, hcast, sub_add_cancel, List.map_id']

lemma normFinWord_eq_of_shiftEquiv {u v : List (Fin 8)} (h : ShiftEquiv u v) :
    normFinWord u = normFinWord v := by
  rcases h with ⟨i, rfl⟩
  cases v with
  | nil => simp [sigmaWord_iter_apply, normFinWord]
  | cons a xs =>
    simp only [sigmaWord_iter_apply, List.map_cons, normFinWord, List.map_map,
      Function.comp_def]
    congr 1
    refine List.map_congr_left fun x _ ↦ ?_
    abel

/-- Kernel-friendly Boolean equality on `List ℕ`. -/
def listEq : List ℕ → List ℕ → Bool
  | [], [] => true
  | x :: xs, y :: ys => Nat.beq x y && listEq xs ys
  | _, _ => false

lemma listEq_iff {u v : List ℕ} : listEq u v = true ↔ u = v := by
  induction u generalizing v with
  | nil => cases v <;> simp [listEq]
  | cons x xs ih =>
    cases v with
    | nil => simp [listEq]
    | cons y ys => simp [listEq, Nat.beq_eq, ih]

/-- Membership test for `List ℕ` inside `List (List ℕ)`. -/
def memWord (u : List ℕ) : List (List ℕ) → Bool
  | [] => false
  | w :: ws => listEq u w || memWord u ws

lemma memWord_iff {u : List ℕ} {ws : List (List ℕ)} : memWord u ws = true ↔ u ∈ ws := by
  induction ws with
  | nil => simp [memWord]
  | cons w ws ih => simp [memWord, listEq_iff, ih]

/-- Membership test for `(y, u)` inside a bucket `List (ℕ × List ℕ)`. -/
def memPair (y : ℕ) (u : List ℕ) : List (ℕ × List ℕ) → Bool
  | [] => false
  | (y', w) :: ws => (Nat.beq y y' && listEq u w) || memPair y u ws

lemma memPair_iff {y : ℕ} {u : List ℕ} {ws : List (ℕ × List ℕ)} :
    memPair y u ws = true ↔ (y, u) ∈ ws := by
  induction ws with
  | nil => simp [memPair]
  | cons p ws ih =>
    rcases p with ⟨y', w⟩
    simp [memPair, Nat.beq_eq, listEq_iff, ih]

/-- Computes `(blockPrefs, finalAcc)` for a single 13-letter block. -/
def prefBlock (acc : ℕ) : List ℕ → List ℕ × ℕ
  | [] => ([], acc)
  | x :: xs =>
    let (rest, fin) := prefBlock (acc + packStep x) xs
    (acc :: rest, fin)

private lemma prefBlock_append_prefPacked (acc : ℕ) (b tail : List ℕ) :
    (prefBlock acc b).1 ++ prefPacked (prefBlock acc b).2 tail = prefPacked acc (b ++ tail) := by
  induction b generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    dsimp only [prefBlock, List.cons_append, prefPacked]
    exact congrArg (acc :: ·) (ih (acc + packStep x))

private lemma length_prefBlock_fst (acc : ℕ) (b : List ℕ) :
    (prefBlock acc b).1.length = b.length := by
  induction b generalizing acc with
  | nil => rfl
  | cons x xs ih => simp only [prefBlock, List.length_cons, ih]

/-- Precomputed `prefBlock 0 (crBlock a)` table for `0 ≤ a < 8`. -/
def crBlkData : ℕ → List ℕ × ℕ
  | 0 => ([0, 1, 1180591620717411303425, 1180591621816922931201, 1180591621816922931202,
      1180591621816922932226, 1180591621816922932227, 1180591621817996674051,
      1180591621817996674052, 1180592747717903516676, 1180592747717903516677,
      1180592747717904565253, 1181745669222511412229], 1181745669222511412230)
  | 1 => ([0, 1024, 1025, 1125899906843649, 1125899906844673, 1125899907893249,
      1125899907894273, 1126999419522049, 1126999419523073, 1154048504026370049,
      1154048504026371073, 1154048505100112897, 1181745669222511416321], 1181745669222511417345)
  | 2 => ([0, 1048576, 1049600, 1152921504607896576, 1152921504608945152,
      1152921505682686976, 1152921505683735552, 1154047405590578176,
      1154047405591626752, 1181745668123002930176, 1181745668123003978752,
      1181745669222515606528, 1181745669222515606529], 1181745669222516655105)
  | 3 => ([0, 1073741824, 1074790400, 1180591620718486093824, 1180591620719559835648,
      1180591621819071463424, 1180591621820145205248, 1181744543324752052224,
      1181744543325825794048, 1181744543325825794049, 1181744543326899535873,
      1181745669226806378497, 1181745669226806379521], 1181745669227880121345)
  | 4 => ([0, 1099511627776, 1100585369600, 1100585369601, 2200096997377,
      1128100003840001, 1129199515467777, 1180592749916926771201,
      1180592751016438398977, 1180592751016438400001, 1180592752115950027777,
      1181745673620556874753, 1181745673620557923329], 1181745674720069551105)
  | 5 => ([0, 1125899906842624, 1126999418470400, 1126999418471424, 2252899325314048,
      1155174403932161024, 1156300303839003648, 1156300303839003649,
      1157426203745846273, 1157426203746894849, 1158552103653737473,
      1181750172821065040897, 1181750172822138782721], 1181751298722045625345)
  | 6 => ([0, 1152921504606846976, 1154047404513689600, 1154047404514738176,
      2306968909121585152, 1182898589626532888576, 1184051511131139735552,
      1184051511131139736576, 1185204432635746583552, 1185204432636820325376,
      1186357354141427172352, 1186357354141427172353, 1186357355240938800129],
      1187510276745545647105)
  | 7 => ([0, 1180591620717411303424, 1181744542222018150400, 1181744542223091892224,
      2362336162940503195648, 2362336162940503195649, 3542927783657914499073,
      3542927783657915547649, 4723519404375326851073, 4723519405474838478849,
      5904111026192249782273, 5904111026192249783297, 5904112152092156625921],
      7084703772809567929345)
  | a => prefBlock 0 (crBlock a)

private lemma crBlkData_eq (a : ℕ) : crBlkData a = prefBlock 0 (crBlock a) := by
  match a with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | 4 => rfl
  | 5 => rfl
  | 6 => rfl
  | 7 => rfl
  | _ + 8 => rfl

/-- Adds `acc` to every element of a block prefix list. -/
def addAcc (acc : ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: xs => (acc + x) :: addAcc acc xs

private lemma prefBlock_add (acc₀ acc₁ : ℕ) (b : List ℕ) :
    (prefBlock (acc₀ + acc₁) b).1 = addAcc acc₀ (prefBlock acc₁ b).1 ∧
    (prefBlock (acc₀ + acc₁) b).2 = acc₀ + (prefBlock acc₁ b).2 := by
  induction b generalizing acc₁ with
  | nil => exact ⟨rfl, rfl⟩
  | cons x xs ih =>
    have h1 := ih (acc₁ + packStep x)
    rw [← Nat.add_assoc] at h1
    simp only [prefBlock, addAcc, h1.1, h1.2, and_self]

private lemma prefBlock_eq_addAcc (acc : ℕ) (b : List ℕ) :
    (prefBlock acc b).1 = addAcc acc (prefBlock 0 b).1 ∧
    (prefBlock acc b).2 = acc + (prefBlock 0 b).2 := by
  simpa only [Nat.add_zero] using prefBlock_add acc 0 b

/-- Skips `q` blocks of `se`, accumulating packed counts starting from `acc`. -/
def skipBlocksAcc (acc : ℕ) : ℕ → List ℕ → ℕ × List ℕ
  | 0, ws => (acc, ws)
  | _ + 1, [] => (acc, [])
  | q + 1, a :: ws => skipBlocksAcc (acc + (crBlkData a).2) q ws

private lemma prefPacked_drop_mul (acc : ℕ) (se : List ℕ) (q : ℕ) (hq : q ≤ se.length) :
    (prefPacked acc (substNat se)).drop (13 * q) =
      prefPacked (skipBlocksAcc acc q se).1 (substNat (skipBlocksAcc acc q se).2) := by
  induction q generalizing acc se with
  | zero => rfl
  | succ q' ih =>
    cases se with
    | nil => simp only [List.length_nil] at hq; omega
    | cons a ws =>
      have hq' : q' ≤ ws.length := Nat.le_of_succ_le_succ hq
      simp only [substNat_cons, ← prefBlock_append_prefPacked, skipBlocksAcc]
      have hlen : (prefBlock acc (crBlock a)).1.length = 13 := by
        rw [length_prefBlock_fst]; rfl
      rw [Nat.mul_succ, Nat.add_comm (13 * q') 13, ← List.drop_drop, List.drop_left' hlen]
      have hacc : (prefBlock acc (crBlock a)).2 = acc + (crBlkData a).2 := by
        rw [crBlkData_eq]; exact (prefBlock_eq_addAcc acc (crBlock a)).2
      rw [hacc]
      exact ih (acc + (crBlkData a).2) ws hq'

/-- Expands at most `b` blocks of `substNat se` prefix sums starting from `acc`. -/
def expandBlocksN (acc : ℕ) : ℕ → List ℕ → List ℕ
  | 0, _ => []
  | _ + 1, [] => [acc]
  | b + 1, a :: ws =>
    let d := crBlkData a
    addAcc acc d.1 ++ expandBlocksN (acc + d.2) b ws

private lemma take_expandBlocksN_eq (acc : ℕ) (b : ℕ) (se : List ℕ)
    {m : ℕ} (hm : m ≤ 13 * b) :
    (expandBlocksN acc b se).take m = (prefPacked acc (substNat se)).take m := by
  induction b generalizing acc se m with
  | zero =>
    have hm0 : m = 0 := Nat.le_zero.mp hm
    subst hm0
    simp
  | succ b' ih =>
    cases se with
    | nil => simp [expandBlocksN, substNat_nil, prefPacked]
    | cons a ws =>
      simp only [expandBlocksN, substNat_cons, ← prefBlock_append_prefPacked]
      rw [crBlkData_eq, (prefBlock_eq_addAcc acc (crBlock a)).1.symm,
        (prefBlock_eq_addAcc acc (crBlock a)).2.symm]
      have hlen : (prefBlock acc (crBlock a)).1.length = 13 := by
        rw [length_prefBlock_fst]; rfl
      rw [List.take_append, List.take_append, hlen]
      congr 1
      exact ih (prefBlock acc (crBlock a)).2 ws (by omega)

/-- Extracts `((prefPacked 0 (substNat se)).drop start).take len` in `O(se.length)` recursion
depth without building prefix lists longer than `13 * ((len + 25) / 13)`. -/
def prefRange (se : List ℕ) (start len : ℕ) : List ℕ :=
  let (acc, tail) := skipBlocksAcc 0 (start / 13) se
  ((expandBlocksN acc ((start % 13 + len) / 13 + 1) tail).drop (start % 13)).take len

lemma prefRange_eq (se : List ℕ) (start len : ℕ) (hstart : start ≤ 13 * se.length) :
    prefRange se start len = ((prefPacked 0 (substNat se)).drop start).take len := by
  have hq_le : start / 13 ≤ se.length := by omega
  have hqr : 13 * (start / 13) + start % 13 = start := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod' start 13
  have hr_lt : start % 13 < 13 := Nat.mod_lt start (by decide)
  have hm : start % 13 + len ≤ 13 * ((start % 13 + len) / 13 + 1) := by
    have := Nat.div_add_mod' (start % 13 + len) 13
    have := Nat.mod_lt (start % 13 + len) (by decide : 0 < 13)
    omega
  dsimp only [prefRange]
  have hr_add : (expandBlocksN (skipBlocksAcc 0 (start / 13) se).1
      ((start % 13 + len) / 13 + 1) (skipBlocksAcc 0 (start / 13) se).2).take
        (start % 13 + len) =
      (prefPacked (skipBlocksAcc 0 (start / 13) se).1
        (substNat (skipBlocksAcc 0 (start / 13) se).2)).take (start % 13 + len) :=
    take_expandBlocksN_eq _ _ _ hm
  rw [List.take_drop, hr_add, ← List.take_drop]
  conv_rhs =>
    rw [← hqr, ← List.drop_drop, prefPacked_drop_mul 0 se (start / 13) hq_le]

lemma getElem_prefRange_of_lt {se : List ℕ} {start len i : ℕ}
    (hi_len : i < len) (hbound : start + i ≤ 13 * se.length) :
    ∃ hi : i < (prefRange se start len).length,
      (prefRange se start len)[i]'hi = wordPack ((substNat se).take (start + i)) := by
  have hstart : start ≤ 13 * se.length := by omega
  rw [prefRange_eq se start len hstart]
  set pref := prefPacked 0 (substNat se)
  have hplen : pref.length = 13 * se.length + 1 := by
    rw [length_prefPacked, length_substNat]
  have hilt : i < ((pref.drop start).take len).length := by
    rw [List.length_take, List.length_drop, hplen]
    omega
  refine ⟨hilt, ?_⟩
  rw [List.getElem_take, List.getElem_drop]
  simpa only [Nat.zero_add] using getElem_prefPacked 0 (substNat se)
    (i := start + i) (by rw [length_substNat]; exact hbound)

/-- Extracts the single packed prefix sum `wordPack ((substNat se).take idx)` via `prefRange`. -/
theorem headD_prefRange_one (se : List ℕ) {idx : ℕ} (hidx : idx ≤ 13 * se.length) :
    (prefRange se idx 1).headD 0 = wordPack ((substNat se).take idx) := by
  obtain ⟨h0, heq⟩ := getElem_prefRange_of_lt (se := se) (start := idx) (len := 1)
    (i := 0) (by decide) (by simpa only [Nat.add_zero] using hidx)
  rw [← List.drop_zero (l := prefRange se idx 1), List.drop_eq_getElem_cons h0, List.headD_cons]
  simpa only [Nat.add_zero] using heq

lemma toNatWord_take_drop (w : List (Fin 8)) (d t : ℕ) :
    toNatWord ((w.drop d).take t) = ((toNatWord w).drop d).take t := by
  rw [toNatWord_def, toNatWord_def, ← List.map_drop, ← List.map_take]

end NatSubstAndBlocks

end Papers.arxiv_2312_16665
