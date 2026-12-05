module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Skyler Ruiter, Seth Wolfgang, Marc Tunnell,
   Timothy Triche, Erin Carrier, Zachary DeBruine, "Value-Compressed Sparse Column (VCSC):
   Sparse Matrix Storage for Redundant Data", arXiv:2309.04355,
   https://arxiv.org/abs/2309.04355, DOI: https://doi.org/10.1109/BigData62323.2024.10825091.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Log

import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.List.Pairwise
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Positive-Delta Encoding and Variable-Width Byte-Packing

This module formalizes the index-compression primitives underlying the Index- and Value-Compressed
Sparse Column (IVCSC) format of `arXiv:2309.04355` (Section 3.2, `main.tex:233-260`):

1. **Positive-delta encoding** (`positiveDeltaEncode`, `positiveDeltaDecode`) for strictly
   increasing row-index sequences `r₀ < r₁ < ⋯ < r_{k-1}`, storing `d₀ = r₀` and
   `d_t = r_t - r_{t-1} ≥ 1` for `t ≥ 1`.
2. **Minimum uniform byte width** (`byteWidth`, `listByteWidth`) computing the least `w ≥ 1` such
   that every encoded delta fits in `w` unsigned bytes (`< 256 ^ w`).
3. **Little-endian fixed-width byte-packing** (`packNat`, `unpackNat`) discarding leading zero
   bytes beyond `w`.
4. **Zero-delimited streaming byte encoding** (`encodeDeltaBytes`, `decodeDeltaBytes`), appending a
   `w`-byte zero delimiter after the encoded deltas so each unique-value section in an IVCSC column
   is prefix-free and occupies exactly `(nnz_j + 1) * idxWid_j` bytes (`eq:ivcscmem`).

All results are proved strictly under standard Lean axioms.

## Main definitions

* `positiveDeltaEncode` / `positiveDeltaDecode`
* `byteWidth` / `listByteWidth`
* `packNat` / `unpackNat`
* `encodeDeltaBytes` / `decodeDeltaBytes`

## Main results

* `positiveDeltaDecode_encode` — lossless round-trip on strictly increasing sequences.
* `positiveDeltaEncode_tail_pos` — every delta after the initial index is strictly positive.
* `positiveDeltaEncode_max_le_gap` — tight pigeonhole bound `d ≤ m - k + 1` on `k` indices in
  `{0, ..., m - 1}`, giving `listByteWidth = 1` for dense constant columns (`k = m`).
* `unpackNat_packNat` — lossless byte-packing round-trip below `256 ^ w`.
* `encodeDeltaBytes_length` — exact byte count `(ds.length + 1) * w`.
* `decodeDeltaBytes_encodeDeltaBytes_append` — prefix-free streaming decode round-trip.
-/

public section

namespace Papers.arxiv_2309_04355

/-! ### Positive-delta encoding -/

/-- Auxiliary step for `positiveDeltaEncode` recording consecutive differences from `prev`. -/
public def positiveDeltaStep (prev : ℕ) : List ℕ → List ℕ
  | [] => []
  | r :: rs => (r - prev) :: positiveDeltaStep r rs

/-- Positive-delta encoding of a list of row indices: stores the first index verbatim and each
subsequent index as the difference from its predecessor. -/
public def positiveDeltaEncode : List ℕ → List ℕ
  | [] => []
  | r₀ :: rs => r₀ :: positiveDeltaStep r₀ rs

/-- Auxiliary step for `positiveDeltaDecode` accumulating deltas from `prev`. -/
public def positiveDeltaDecodeStep (prev : ℕ) : List ℕ → List ℕ
  | [] => []
  | d :: ds =>
    let next := prev + d
    next :: positiveDeltaDecodeStep next ds

/-- Inverse of `positiveDeltaEncode`: reconstructs row indices by prefix sums. -/
public def positiveDeltaDecode : List ℕ → List ℕ
  | [] => []
  | d₀ :: ds => d₀ :: positiveDeltaDecodeStep d₀ ds

@[simp]
public theorem positiveDeltaStep_nil (prev : ℕ) : positiveDeltaStep prev [] = [] := by rfl

@[simp]
public theorem positiveDeltaStep_cons (prev r : ℕ) (rs : List ℕ) :
    positiveDeltaStep prev (r :: rs) = (r - prev) :: positiveDeltaStep r rs := by rfl

@[simp]
public theorem positiveDeltaEncode_nil : positiveDeltaEncode [] = [] := by rfl

@[simp]
public theorem positiveDeltaEncode_cons (r₀ : ℕ) (rs : List ℕ) :
    positiveDeltaEncode (r₀ :: rs) = r₀ :: positiveDeltaStep r₀ rs := by rfl

@[simp]
public theorem positiveDeltaDecodeStep_nil (prev : ℕ) :
    positiveDeltaDecodeStep prev [] = [] := by rfl

@[simp]
public theorem positiveDeltaDecodeStep_cons (prev d : ℕ) (ds : List ℕ) :
    positiveDeltaDecodeStep prev (d :: ds) =
      (prev + d) :: positiveDeltaDecodeStep (prev + d) ds := by rfl

@[simp]
public theorem positiveDeltaDecode_nil : positiveDeltaDecode [] = [] := by rfl

@[simp]
public theorem positiveDeltaDecode_cons (d₀ : ℕ) (ds : List ℕ) :
    positiveDeltaDecode (d₀ :: ds) = d₀ :: positiveDeltaDecodeStep d₀ ds := by rfl

/-- `positiveDeltaStep` preserves list length. -/
@[simp]
public theorem positiveDeltaStep_length (prev : ℕ) (rs : List ℕ) :
    (positiveDeltaStep prev rs).length = rs.length := by
  induction rs generalizing prev with
  | nil => rfl
  | cons r rs ih => simp [positiveDeltaStep, ih]

/-- `positiveDeltaEncode` preserves list length. -/
@[simp]
public theorem positiveDeltaEncode_length (rs : List ℕ) :
    (positiveDeltaEncode rs).length = rs.length := by
  cases rs with
  | nil => rfl
  | cons r₀ rs => simp

/-- `positiveDeltaDecodeStep` preserves list length. -/
@[simp]
public theorem positiveDeltaDecodeStep_length (prev : ℕ) (ds : List ℕ) :
    (positiveDeltaDecodeStep prev ds).length = ds.length := by
  induction ds generalizing prev with
  | nil => rfl
  | cons d ds ih => simp [positiveDeltaDecodeStep, ih]

/-- `positiveDeltaDecode` preserves list length. -/
@[simp]
public theorem positiveDeltaDecode_length (ds : List ℕ) :
    (positiveDeltaDecode ds).length = ds.length := by
  cases ds with
  | nil => rfl
  | cons d₀ ds => simp

private theorem positiveDeltaDecodeStep_encode (prev : ℕ) (rs : List ℕ)
    (h : List.Pairwise (· < ·) (prev :: rs)) :
    positiveDeltaDecodeStep prev (positiveDeltaStep prev rs) = rs := by
  induction rs generalizing prev with
  | nil => rfl
  | cons r rs ih =>
    rw [List.pairwise_cons] at h
    have hprev : prev < r := h.1 r List.mem_cons_self
    have hadd : prev + (r - prev) = r := by omega
    simp only [positiveDeltaStep_cons, positiveDeltaDecodeStep_cons, hadd]
    congr 1
    exact ih r h.2

/-- Lossless round-trip: `positiveDeltaDecode` recovers any strictly increasing list from its
positive-delta encoding. -/
public theorem positiveDeltaDecode_encode {rs : List ℕ} (h : rs.Pairwise (· < ·)) :
    positiveDeltaDecode (positiveDeltaEncode rs) = rs := by
  cases rs with
  | nil => rfl
  | cons r₀ rs =>
    simp only [positiveDeltaEncode_cons, positiveDeltaDecode_cons]
    congr 1
    exact positiveDeltaDecodeStep_encode r₀ rs h

private theorem positiveDeltaStep_pos (prev : ℕ) (rs : List ℕ)
    (h : List.Pairwise (· < ·) (prev :: rs)) :
    ∀ d ∈ positiveDeltaStep prev rs, 0 < d := by
  induction rs generalizing prev with
  | nil => intro d hd; simp at hd
  | cons r rs ih =>
    rw [List.pairwise_cons] at h
    have hprev : prev < r := h.1 r List.mem_cons_self
    intro d hd
    simp only [positiveDeltaStep_cons, List.mem_cons] at hd
    rcases hd with rfl | hd
    · omega
    · exact ih r h.2 d hd

/-- Every delta after the initial entry is strictly positive for strictly increasing indices.
This guarantees that the zero delimiter never collides with any delta in positions `≥ 1`. -/
public theorem positiveDeltaEncode_tail_pos {rs : List ℕ} (h : rs.Pairwise (· < ·)) :
    ∀ d ∈ (positiveDeltaEncode rs).tail, 0 < d := by
  cases rs with
  | nil => intro d hd; simp at hd
  | cons r₀ rs =>
    simpa [positiveDeltaEncode_cons] using positiveDeltaStep_pos r₀ rs h

private theorem positiveDeltaDecodeStep_gt (prev : ℕ) (ds : List ℕ) (hpos : ∀ d ∈ ds, 0 < d) :
    ∀ r ∈ positiveDeltaDecodeStep prev ds, prev < r := by
  induction ds generalizing prev with
  | nil => intro r hr; simp at hr
  | cons d ds ih =>
    have hd : 0 < d := hpos d List.mem_cons_self
    have htail : ∀ x ∈ ds, 0 < x := fun x hx ↦ hpos x (List.mem_cons_of_mem d hx)
    intro r hr
    simp only [positiveDeltaDecodeStep_cons, List.mem_cons] at hr
    rcases hr with rfl | hr
    · omega
    · have h1 := ih (prev + d) htail r hr
      omega

private theorem positiveDeltaDecodeStep_pairwise (prev : ℕ) (ds : List ℕ)
    (hpos : ∀ d ∈ ds, 0 < d) :
    (positiveDeltaDecodeStep prev ds).Pairwise (· < ·) := by
  induction ds generalizing prev with
  | nil => exact List.Pairwise.nil
  | cons d ds ih =>
    have htail : ∀ x ∈ ds, 0 < x := fun x hx ↦ hpos x (List.mem_cons_of_mem d hx)
    rw [positiveDeltaDecodeStep_cons, List.pairwise_cons]
    exact ⟨positiveDeltaDecodeStep_gt (prev + d) ds htail, ih (prev + d) htail⟩

/-- Decoding any delta list whose tail entries are strictly positive yields a strictly increasing
list of row indices. -/
public theorem positiveDeltaDecode_pairwise {ds : List ℕ} (hpos : ∀ d ∈ ds.tail, 0 < d) :
    (positiveDeltaDecode ds).Pairwise (· < ·) := by
  cases ds with
  | nil => exact List.Pairwise.nil
  | cons d₀ ds =>
    rw [positiveDeltaDecode_cons, List.pairwise_cons]
    exact ⟨positiveDeltaDecodeStep_gt d₀ ds hpos, positiveDeltaDecodeStep_pairwise d₀ ds hpos⟩

private theorem positiveDeltaEncode_step_of_decode (prev : ℕ) (ds : List ℕ) :
    positiveDeltaStep prev (positiveDeltaDecodeStep prev ds) = ds := by
  induction ds generalizing prev with
  | nil => rfl
  | cons d ds ih =>
    simp only [positiveDeltaDecodeStep_cons, positiveDeltaStep_cons, Nat.add_sub_cancel_left]
    congr 1
    exact ih (prev + d)

/-- Encoding the decoded form of any delta list recovers the exact delta list. -/
public theorem positiveDeltaEncode_decode (ds : List ℕ) :
    positiveDeltaEncode (positiveDeltaDecode ds) = ds := by
  cases ds with
  | nil => rfl
  | cons d₀ ds =>
    simp only [positiveDeltaDecode_cons, positiveDeltaEncode_cons]
    congr 1
    exact positiveDeltaEncode_step_of_decode d₀ ds

private theorem positiveDeltaDecodeStep_sum_bound (prev : ℕ) (ds : List ℕ) :
    ∀ r ∈ positiveDeltaDecodeStep prev ds, r ≤ prev + ds.sum := by
  induction ds generalizing prev with
  | nil => intro r hr; simp at hr
  | cons d ds ih =>
    intro r hr
    simp only [positiveDeltaDecodeStep_cons, List.mem_cons] at hr
    rcases hr with rfl | hr
    · simp only [List.sum_cons]; omega
    · have h1 := ih (prev + d) r hr
      simp only [List.sum_cons]
      omega

/-- Every decoded index is bounded above by the sum of all deltas. -/
public theorem positiveDeltaDecode_le_sum {ds : List ℕ} :
    ∀ r ∈ positiveDeltaDecode ds, r ≤ ds.sum := by
  cases ds with
  | nil => intro r hr; simp at hr
  | cons d₀ ds =>
    intro r hr
    simp only [positiveDeltaDecode_cons, List.mem_cons] at hr
    rcases hr with rfl | hr
    · simp only [List.sum_cons]; omega
    · simpa [List.sum_cons] using positiveDeltaDecodeStep_sum_bound d₀ ds r hr

private theorem positiveDeltaStep_sum (prev : ℕ) (rs : List ℕ)
    (h : List.Pairwise (· < ·) (prev :: rs)) :
    prev + (positiveDeltaStep prev rs).sum = (prev :: rs).getLast (List.cons_ne_nil _ _) := by
  induction rs generalizing prev with
  | nil => simp
  | cons r rs ih =>
    rw [List.pairwise_cons] at h
    have hprev : prev < r := h.1 r List.mem_cons_self
    have hlast : (prev :: r :: rs).getLast (List.cons_ne_nil _ _) =
        (r :: rs).getLast (List.cons_ne_nil _ _) := rfl
    rw [hlast, positiveDeltaStep_cons, List.sum_cons]
    have h1 := ih r h.2
    omega

/-- The sum of the positive-delta encoding of a nonempty strictly increasing list equals its
largest (final) element. -/
public theorem positiveDeltaEncode_sum {r₀ : ℕ} {rs : List ℕ}
    (h : (r₀ :: rs).Pairwise (· < ·)) :
    (positiveDeltaEncode (r₀ :: rs)).sum = (r₀ :: rs).getLast (List.cons_ne_nil _ _) := by
  simp only [positiveDeltaEncode_cons, List.sum_cons]
  exact positiveDeltaStep_sum r₀ rs h

private theorem positiveDeltaStep_le_last (prev : ℕ) (rs : List ℕ)
    (h : List.Pairwise (· < ·) (prev :: rs)) :
    ∀ d ∈ positiveDeltaStep prev rs, d ≤ (prev :: rs).getLast (List.cons_ne_nil _ _) := by
  induction rs generalizing prev with
  | nil => intro d hd; simp at hd
  | cons r rs ih =>
    rw [List.pairwise_cons] at h
    have hlast : (prev :: r :: rs).getLast (List.cons_ne_nil _ _) =
        (r :: rs).getLast (List.cons_ne_nil _ _) := rfl
    rw [hlast]
    intro d hd
    simp only [positiveDeltaStep_cons, List.mem_cons] at hd
    rcases hd with rfl | hd
    · have hsum := positiveDeltaStep_sum r rs h.2
      omega
    · exact ih r h.2 d hd

/-- Magnitude reduction (`main.tex:238`): every positive-delta encoded entry is at most the maximum
(final) row index. -/
public theorem positiveDeltaEncode_le_last {r₀ : ℕ} {rs : List ℕ}
    (h : (r₀ :: rs).Pairwise (· < ·)) :
    ∀ d ∈ positiveDeltaEncode (r₀ :: rs), d ≤ (r₀ :: rs).getLast (List.cons_ne_nil _ _) := by
  intro d hd
  simp only [positiveDeltaEncode_cons, List.mem_cons] at hd
  rcases hd with rfl | hd
  · have hsum := positiveDeltaStep_sum d rs h
    omega
  · exact positiveDeltaStep_le_last r₀ rs h d hd

private theorem list_sum_ge_length_of_pos {l : List ℕ} (h : ∀ x ∈ l, 0 < x) :
    l.length ≤ l.sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hx : 0 < x := h x List.mem_cons_self
    have hxs := ih (fun y hy ↦ h y (List.mem_cons_of_mem x hy))
    simp only [List.length_cons, List.sum_cons]
    omega

private theorem mem_le_sum_sub_pred_length {l : List ℕ} (h : ∀ x ∈ l, 0 < x) :
    ∀ x ∈ l, x + (l.length - 1) ≤ l.sum := by
  induction l with
  | nil => intro x hx; simp at hx
  | cons a as ih =>
    have ha : 0 < a := h a List.mem_cons_self
    have has : ∀ y ∈ as, 0 < y := fun y hy ↦ h y (List.mem_cons_of_mem a hy)
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · have hlen := list_sum_ge_length_of_pos has
      simp only [List.length_cons, List.sum_cons]
      omega
    · have h1 := ih has x hx
      cases as with
      | nil => simp at hx
      | cons b bs =>
        simp only [List.length_cons, List.sum_cons] at h1 ⊢
        omega

/-- Pigeonhole gap bound for positive-delta encoding: if `rs` is a strictly increasing list of
`k = rs.length` row indices strictly below `m`, then every encoded delta satisfies
`d ≤ m - k + 1` (and `d < m`). In particular, when `k = m` (a fully dense constant column), every
delta is at most `1`. -/
public theorem positiveDeltaEncode_le_gap {m : ℕ} {rs : List ℕ}
    (hsort : rs.Pairwise (· < ·)) (hlt : ∀ r ∈ rs, r < m) :
    ∀ d ∈ positiveDeltaEncode rs, d ≤ m - rs.length + 1 := by
  cases rs with
  | nil => intro d hd; simp at hd
  | cons r₀ rs =>
    have hlast_mem : (r₀ :: rs).getLast (List.cons_ne_nil _ _) ∈ r₀ :: rs :=
      List.getLast_mem (List.cons_ne_nil _ _)
    have hlast_lt : (r₀ :: rs).getLast (List.cons_ne_nil _ _) < m := hlt _ hlast_mem
    have hsum := positiveDeltaStep_sum r₀ rs hsort
    have hpos := positiveDeltaStep_pos r₀ rs hsort
    have hlen : (positiveDeltaStep r₀ rs).length = rs.length := positiveDeltaStep_length r₀ rs
    intro d hd
    simp only [positiveDeltaEncode_cons, List.mem_cons] at hd
    rcases hd with rfl | hd
    · have hge := list_sum_ge_length_of_pos hpos
      simp only [List.length_cons]
      omega
    · have hmem := mem_le_sum_sub_pred_length hpos d hd
      cases rs with
      | nil => simp at hd
      | cons r₁ rs' =>
        simp only [List.length_cons] at hlen ⊢
        omega

/-- Strict bound `d < m` for every positive-delta encoded entry of indices `< m`. -/
public theorem positiveDeltaEncode_lt {m : ℕ} {rs : List ℕ}
    (hsort : rs.Pairwise (· < ·)) (hlt : ∀ r ∈ rs, r < m) :
    ∀ d ∈ positiveDeltaEncode rs, d < m := by
  cases rs with
  | nil => intro d hd; simp at hd
  | cons r₀ rs =>
    have hlast_lt : (r₀ :: rs).getLast (List.cons_ne_nil _ _) < m :=
      hlt _ (List.getLast_mem (List.cons_ne_nil _ _))
    intro d hd
    exact lt_of_le_of_lt (positiveDeltaEncode_le_last hsort d hd) hlast_lt

/-! ### Minimum byte width and little-endian byte-packing -/

/-- Minimum number of bytes (`≥ 1`) required to represent `x : ℕ` in base 256. -/
public def byteWidth (x : ℕ) : ℕ := Nat.log 256 x + 1

/-- Every natural number requires at least 1 byte in IVCSC byte-packing. -/
public theorem byteWidth_pos (x : ℕ) : 0 < byteWidth x := Nat.succ_pos _

/-- `byteWidth x ≥ 1`. -/
public theorem one_le_byteWidth (x : ℕ) : 1 ≤ byteWidth x := Nat.succ_le_succ (Nat.zero_le _)

/-- `0` fits in 1 byte. -/
@[simp]
public theorem byteWidth_zero : byteWidth 0 = 1 := by
  simp [byteWidth]

/-- `x` is strictly smaller than `256 ^ (byteWidth x)`. -/
public theorem lt_pow_byteWidth (x : ℕ) : x < 256 ^ byteWidth x :=
  Nat.lt_pow_succ_log_self (by norm_num : 1 < 256) x

/-- Minimality of `byteWidth`: if `x < 256 ^ w` with `1 ≤ w`, then `byteWidth x ≤ w`. -/
public theorem byteWidth_le_of_lt_pow {x w : ℕ} (hw : 1 ≤ w) (hx : x < 256 ^ w) :
    byteWidth x ≤ w := by
  unfold byteWidth
  by_cases hx0 : x = 0
  · subst hx0; simpa using hw
  · exact Nat.succ_le_of_lt (Nat.log_lt_of_lt_pow hx0 hx)

/-- `byteWidth` is monotone. -/
@[gcongr]
public theorem byteWidth_mono {x y : ℕ} (h : x ≤ y) : byteWidth x ≤ byteWidth y :=
  Nat.succ_le_succ (Nat.log_mono_right h)

/-- `byteWidth x = 1` iff `x < 256`. -/
public theorem byteWidth_eq_one_iff {x : ℕ} : byteWidth x = 1 ↔ x < 256 := by
  constructor
  · intro h
    have hlt := lt_pow_byteWidth x
    rw [h, pow_one] at hlt
    exact hlt
  · intro hx
    have hle := byteWidth_le_of_lt_pow le_rfl (by simpa using hx)
    have hge := one_le_byteWidth x
    omega

/-- Maximum element of a list of natural numbers (0 for the empty list). -/
public def listMax (ds : List ℕ) : ℕ := ds.foldl max 0

private theorem foldl_max_ge_init (init : ℕ) (ds : List ℕ) : init ≤ ds.foldl max init := by
  induction ds generalizing init with
  | nil => exact le_rfl
  | cons d ds ih =>
    simp only [List.foldl_cons]
    exact le_trans (le_max_left init d) (ih (max init d))

private theorem mem_le_foldl_max (init : ℕ) (ds : List ℕ) :
    ∀ d ∈ ds, d ≤ ds.foldl max init := by
  induction ds generalizing init with
  | nil => intro d hd; simp at hd
  | cons a ds ih =>
    intro d hd
    simp only [List.mem_cons] at hd
    simp only [List.foldl_cons]
    rcases hd with rfl | hd
    · exact le_trans (le_max_right init d) (foldl_max_ge_init (max init d) ds)
    · exact ih (max init a) d hd

private theorem foldl_max_le (init b : ℕ) (ds : List ℕ) (hi : init ≤ b) (h : ∀ d ∈ ds, d ≤ b) :
    ds.foldl max init ≤ b := by
  induction ds generalizing init with
  | nil => exact hi
  | cons a ds ih =>
    simp only [List.foldl_cons]
    apply ih
    · exact max_le hi (h a List.mem_cons_self)
    · exact fun d hd ↦ h d (List.mem_cons_of_mem a hd)

/-- Every element of `ds` is at most `listMax ds`. -/
public theorem le_listMax {ds : List ℕ} {d : ℕ} (hd : d ∈ ds) : d ≤ listMax ds :=
  mem_le_foldl_max 0 ds d hd

/-- `listMax ds ≤ b` whenever all entries of `ds` are `≤ b`. -/
public theorem listMax_le {ds : List ℕ} {b : ℕ} (h : ∀ d ∈ ds, d ≤ b) : listMax ds ≤ b :=
  foldl_max_le 0 b ds (Nat.zero_le b) h

/-- Uniform minimal byte width (`idxWid_j` in `eq:ivcscmem`) fitting every entry of `ds`. -/
public def listByteWidth (ds : List ℕ) : ℕ := byteWidth (listMax ds)

/-- `listByteWidth ds ≥ 1`. -/
public theorem one_le_listByteWidth (ds : List ℕ) : 1 ≤ listByteWidth ds :=
  one_le_byteWidth _

/-- Every entry of `ds` fits strictly below `256 ^ listByteWidth ds`. -/
public theorem lt_pow_listByteWidth {ds : List ℕ} {d : ℕ} (hd : d ∈ ds) :
    d < 256 ^ listByteWidth ds :=
  lt_of_le_of_lt (le_listMax hd) (lt_pow_byteWidth (listMax ds))

/-- Upper bound on `listByteWidth ds` from a uniform entry bound `b`. -/
public theorem listByteWidth_le_of_le {ds : List ℕ} {b : ℕ} (h : ∀ d ∈ ds, d ≤ b) :
    listByteWidth ds ≤ byteWidth b :=
  byteWidth_mono (listMax_le h)

/-- Upper bound `listByteWidth ds ≤ w` whenever `1 ≤ w` and all entries are `< 256 ^ w`. -/
public theorem listByteWidth_le_of_lt_pow {ds : List ℕ} {w : ℕ} (hw : 1 ≤ w)
    (h : ∀ d ∈ ds, d < 256 ^ w) : listByteWidth ds ≤ w := by
  apply byteWidth_le_of_lt_pow hw
  have hpow_pos : 0 < 256 ^ w := by positivity
  have hle : listMax ds ≤ 256 ^ w - 1 := listMax_le (fun d hd ↦ Nat.le_sub_one_of_lt (h d hd))
  omega

/-- Minimality of `listByteWidth`: if `1 ≤ w` and every element of `ds` fits in `w` bytes, then
`listByteWidth ds ≤ w`. -/
public theorem listByteWidth_minimal {ds : List ℕ} {w : ℕ} (hw : 1 ≤ w)
    (h : ∀ d ∈ ds, d < 256 ^ w) : listByteWidth ds ≤ w :=
  listByteWidth_le_of_lt_pow hw h

/-- For a strictly increasing list of row indices in `Fin m` with `m ≤ 256 ^ w` (`1 ≤ w`), the
positive-delta byte width is at most `w`. -/
public theorem listByteWidth_positiveDeltaEncode_le_of_rows {m w : ℕ} {rs : List ℕ}
    (hw : 1 ≤ w) (hm : m ≤ 256 ^ w) (hsort : rs.Pairwise (· < ·)) (hlt : ∀ r ∈ rs, r < m) :
    listByteWidth (positiveDeltaEncode rs) ≤ w :=
  listByteWidth_le_of_lt_pow hw
    (fun d hd ↦ lt_of_lt_of_le (positiveDeltaEncode_lt hsort hlt d hd) hm)

/-- For a fully dense constant column (`rs.length = m`), every positive delta is `≤ 1`, so IVCSC
byte-packs the indices in a single byte (`listByteWidth = 1`). -/
public theorem listByteWidth_positiveDeltaEncode_dense {m : ℕ} {rs : List ℕ}
    (hsort : rs.Pairwise (· < ·)) (hlt : ∀ r ∈ rs, r < m) (hdense : rs.length = m) :
    listByteWidth (positiveDeltaEncode rs) = 1 := by
  have hle : listByteWidth (positiveDeltaEncode rs) ≤ 1 := by
    apply listByteWidth_le_of_lt_pow le_rfl
    intro d hd
    have hgap := positiveDeltaEncode_le_gap hsort hlt d hd
    omega
  have hge := one_le_listByteWidth (positiveDeltaEncode rs)
  omega

/-- Little-endian `w`-byte packing of a natural number `x`, discarding leading zero bytes beyond
width `w`. -/
public def packNat : ℕ → ℕ → List UInt8
  | 0, _ => []
  | w + 1, x => UInt8.ofNat (x % 256) :: packNat w (x / 256)

/-- Little-endian decoding of a byte list into a natural number. -/
public def unpackNat : List UInt8 → ℕ
  | [] => 0
  | b :: bs => b.toNat + 256 * unpackNat bs

@[simp]
public theorem packNat_zero_width (x : ℕ) : packNat 0 x = [] := by rfl

@[simp]
public theorem packNat_succ_width (w x : ℕ) :
    packNat (w + 1) x = UInt8.ofNat (x % 256) :: packNat w (x / 256) := by rfl

@[simp]
public theorem unpackNat_nil : unpackNat [] = 0 := by rfl

@[simp]
public theorem unpackNat_cons (b : UInt8) (bs : List UInt8) :
    unpackNat (b :: bs) = b.toNat + 256 * unpackNat bs := by rfl

/-- `packNat w x` produces exactly `w` bytes. -/
@[simp]
public theorem packNat_length (w x : ℕ) : (packNat w x).length = w := by
  induction w generalizing x with
  | zero => rfl
  | succ w ih => simp [packNat, ih]

/-- Packing `0` produces `w` zero bytes. -/
@[simp]
public theorem packNat_zero (w : ℕ) : packNat w 0 = List.replicate w 0 := by
  induction w with
  | zero => rfl
  | succ w ih =>
    simp only [packNat_succ_width, Nat.zero_mod, Nat.zero_div, ih, List.replicate_succ]
    rfl

/-- Unpacking `w` zero bytes yields `0`. -/
@[simp]
public theorem unpackNat_replicate_zero (w : ℕ) : unpackNat (List.replicate w 0) = 0 := by
  induction w with
  | zero => rfl
  | succ w ih => simp [List.replicate_succ, ih]

/-- Lossless round-trip: `unpackNat (packNat w x) = x` whenever `x < 256 ^ w`. -/
public theorem unpackNat_packNat {w x : ℕ} (hx : x < 256 ^ w) :
    unpackNat (packNat w x) = x := by
  induction w generalizing x with
  | zero =>
    simp only [pow_zero] at hx
    have hx0 : x = 0 := by omega
    subst hx0; rfl
  | succ w ih =>
    have hdiv : x / 256 < 256 ^ w := by
      rw [pow_succ'] at hx
      exact Nat.div_lt_of_lt_mul hx
    have hmod : (UInt8.ofNat (x % 256)).toNat = x % 256 := by
      simp
    simp only [packNat_succ_width, unpackNat_cons, hmod, ih hdiv]
    omega

/-- For `x < 256 ^ w`, the unpacked value of `packNat w x` is `0` iff `x = 0`. -/
public theorem unpackNat_packNat_eq_zero_iff {w x : ℕ} (hx : x < 256 ^ w) :
    unpackNat (packNat w x) = 0 ↔ x = 0 := by
  rw [unpackNat_packNat hx]

/-! ### Zero-delimited byte-packed delta streams (IVCSC index payloads) -/

/-- Encodes a nonempty list of deltas `ds` at uniform byte width `w` followed by a `w`-byte zero
delimiter (`main.tex:235-236, 256`). -/
public def encodeDeltaBytes (w : ℕ) (ds : List ℕ) : List UInt8 :=
  ds.flatMap (packNat w) ++ packNat w 0

/-- Exact byte length of `encodeDeltaBytes w ds`: `(ds.length + 1) * w`, matching
`(nnz_j + 1) * idxWid_j` in `eq:ivcscmem` (`main.tex:256`). -/
public theorem encodeDeltaBytes_length (w : ℕ) (ds : List ℕ) :
    (encodeDeltaBytes w ds).length = (ds.length + 1) * w := by
  unfold encodeDeltaBytes
  rw [List.length_append, List.length_flatMap, packNat_length]
  have hsum : (ds.map (fun x ↦ (packNat w x).length)).sum = ds.length * w := by
    induction ds with
    | nil => simp
    | cons d ds _ => simp [Nat.add_mul, Nat.add_comm]
  rw [hsum]
  ring

/-- Reads `w`-byte unsigned integers sequentially from `bytes` until encountering the `w`-byte zero
delimiter, returning the tail deltas and remaining unread bytes. -/
public def decodeDeltaTail (w : ℕ) (bytes : List UInt8) : Option (List ℕ × List UInt8) :=
  if w = 0 then none
  else if bytes.length < w then none
  else
    let d := unpackNat (bytes.take w)
    let rest := bytes.drop w
    if d = 0 then
      some ([], rest)
    else
      match decodeDeltaTail w rest with
      | none => none
      | some (ds, rem) => some (d :: ds, rem)
termination_by bytes.length
decreasing_by
  simp only [List.length_drop]
  omega

/-- Decodes a zero-delimited byte-packed delta stream of width `w` (`w ≥ 1`) starting with the
mandatory initial index delta `d₀` (which may be `0` when row `0` is present), followed by strictly
positive deltas terminated by a `w`-byte zero delimiter. -/
public def decodeDeltaBytes (w : ℕ) (bytes : List UInt8) : Option (List ℕ × List UInt8) :=
  if w = 0 then none
  else if bytes.length < w then none
  else
    let d₀ := unpackNat (bytes.take w)
    let rest := bytes.drop w
    match decodeDeltaTail w rest with
    | none => none
    | some (ds, rem) => some (d₀ :: ds, rem)

private theorem decodeDeltaTail_encode_append {w : ℕ} (hw : 0 < w) (ds : List ℕ)
    (rest : List UInt8) (hpos : ∀ d ∈ ds, 0 < d) (hlt : ∀ d ∈ ds, d < 256 ^ w) :
    decodeDeltaTail w (ds.flatMap (packNat w) ++ packNat w 0 ++ rest) = some (ds, rest) := by
  induction ds with
  | nil =>
    simp only [List.flatMap_nil, List.nil_append]
    rw [decodeDeltaTail]
    have hw0 : w ≠ 0 := Nat.ne_of_gt hw
    have hlen : ¬ (packNat w 0 ++ rest).length < w := by simp
    have htake : (packNat w 0 ++ rest).take w = packNat w 0 := by
      rw [List.take_append_of_le_length (by simp)]
      simp
    have hdrop : (packNat w 0 ++ rest).drop w = rest := by
      rw [List.drop_append_of_le_length (by simp)]
      simp
    have hzero : unpackNat (packNat w 0) = 0 := by
      rw [packNat_zero, unpackNat_replicate_zero]
    simp only [hw0, ↓reduceIte, hlen, htake, hdrop, hzero]
  | cons d ds ih =>
    have hd_pos : 0 < d := hpos d List.mem_cons_self
    have hd_lt : d < 256 ^ w := hlt d List.mem_cons_self
    have hds_pos : ∀ x ∈ ds, 0 < x := fun x hx ↦ hpos x (List.mem_cons_of_mem d hx)
    have hds_lt : ∀ x ∈ ds, x < 256 ^ w := fun x hx ↦ hlt x (List.mem_cons_of_mem d hx)
    set tailBytes := ds.flatMap (packNat w) ++ packNat w 0 ++ rest
    have hassoc : (d :: ds).flatMap (packNat w) ++ packNat w 0 ++ rest =
        packNat w d ++ tailBytes := by
      simp [tailBytes, List.flatMap_cons, List.append_assoc]
    rw [hassoc, decodeDeltaTail]
    have hw0 : w ≠ 0 := Nat.ne_of_gt hw
    have hlen : ¬ (packNat w d ++ tailBytes).length < w := by simp
    have htake : (packNat w d ++ tailBytes).take w = packNat w d := by
      rw [List.take_append_of_le_length (by simp)]
      simp
    have hdrop : (packNat w d ++ tailBytes).drop w = tailBytes := by
      rw [List.drop_append_of_le_length (by simp)]
      simp
    have hunpack : unpackNat (packNat w d) = d := unpackNat_packNat hd_lt
    have hd_ne : d ≠ 0 := Nat.ne_of_gt hd_pos
    simp only [hw0, ↓reduceIte, hlen, htake, hdrop, hunpack, hd_ne]
    rw [ih hds_pos hds_lt]

/-- Prefix-free streaming decode theorem: `decodeDeltaBytes` recovers any nonempty valid delta list
`d₀ :: ds` from `encodeDeltaBytes w (d₀ :: ds) ++ rest` and returns the exact unread suffix `rest`.
-/
public theorem decodeDeltaBytes_encodeDeltaBytes_append {w d₀ : ℕ} (hw : 0 < w) (ds : List ℕ)
    (rest : List UInt8) (hd₀ : d₀ < 256 ^ w) (hpos : ∀ d ∈ ds, 0 < d)
    (hlt : ∀ d ∈ ds, d < 256 ^ w) :
    decodeDeltaBytes w (encodeDeltaBytes w (d₀ :: ds) ++ rest) = some (d₀ :: ds, rest) := by
  unfold encodeDeltaBytes decodeDeltaBytes
  set tailBytes := ds.flatMap (packNat w) ++ packNat w 0 ++ rest
  have hassoc : (d₀ :: ds).flatMap (packNat w) ++ packNat w 0 ++ rest =
      packNat w d₀ ++ tailBytes := by
    simp [tailBytes, List.flatMap_cons, List.append_assoc]
  rw [hassoc]
  have hw0 : w ≠ 0 := Nat.ne_of_gt hw
  have hlen : ¬ (packNat w d₀ ++ tailBytes).length < w := by simp
  have htake : (packNat w d₀ ++ tailBytes).take w = packNat w d₀ := by
    rw [List.take_append_of_le_length (by simp)]
    simp
  have hdrop : (packNat w d₀ ++ tailBytes).drop w = tailBytes := by
    rw [List.drop_append_of_le_length (by simp)]
    simp
  have hunpack : unpackNat (packNat w d₀) = d₀ := unpackNat_packNat hd₀
  simp only [hw0, ↓reduceIte, hlen, htake, hdrop, hunpack]
  rw [decodeDeltaTail_encode_append hw ds rest hpos hlt]

private theorem decodeDeltaTail_rem_length_le :
    ∀ (n : ℕ) (w : ℕ) (bytes : List UInt8) (ds : List ℕ) (rem : List UInt8),
      bytes.length ≤ n → decodeDeltaTail w bytes = some (ds, rem) → rem.length ≤ bytes.length
  | 0, w, bytes, ds, rem, hle, h => by
    have hnil : bytes = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil
    rw [decodeDeltaTail] at h
    split_ifs at h with hw hlt
    simp at hlt; omega
  | n + 1, w, bytes, ds, rem, hle, h => by
    rw [decodeDeltaTail] at h
    split_ifs at h with hw hlt
    dsimp only at h
    split_ifs at h with hd
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨-, rfl⟩
      simp
    · cases hrec : decodeDeltaTail w (bytes.drop w) with
      | none => simp [hrec] at h
      | some p =>
        rw [hrec] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨-, rfl⟩
        have hdrop_le : (bytes.drop w).length ≤ n := by
          simp only [List.length_drop]
          omega
        have hih := decodeDeltaTail_rem_length_le n w (bytes.drop w) p.1 p.2 hdrop_le hrec
        have h2 : (bytes.drop w).length ≤ bytes.length := by simp
        exact le_trans hih h2

/-- Any successful `decodeDeltaBytes` call strictly consumes at least `w ≥ 1` bytes from the input
stream (`rem.length < bytes.length`). -/
public theorem decodeDeltaBytes_rem_length_lt {w : ℕ} {bytes : List UInt8}
    {ds : List ℕ} {rem : List UInt8} (h : decodeDeltaBytes w bytes = some (ds, rem)) :
    rem.length < bytes.length := by
  unfold decodeDeltaBytes at h
  split_ifs at h with hw hlen
  dsimp only at h
  cases htail : decodeDeltaTail w (bytes.drop w) with
  | none => simp [htail] at h
  | some p =>
    rw [htail] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨-, rfl⟩
    have hle := decodeDeltaTail_rem_length_le (bytes.drop w).length w (bytes.drop w) p.1 p.2
      le_rfl htail
    simp only [List.length_drop] at hle
    omega

/-- Combined positive-delta + byte-packing round-trip on any nonempty strictly increasing list of
row indices `r₀ :: rs`, using its minimal byte width `w = listByteWidth (positiveDeltaEncode _)`. -/
public theorem positiveDelta_bytePack_roundtrip {r₀ : ℕ} {rs : List ℕ}
    (hsort : (r₀ :: rs).Pairwise (· < ·)) (rest : List UInt8) :
    let ds := positiveDeltaEncode (r₀ :: rs)
    let w := listByteWidth ds
    (decodeDeltaBytes w (encodeDeltaBytes w ds ++ rest)).map
      (fun p ↦ (positiveDeltaDecode p.1, p.2)) = some (r₀ :: rs, rest) := by
  dsimp only
  set ds := positiveDeltaEncode (r₀ :: rs) with hds_def
  set w := listByteWidth ds
  have hw_pos : 0 < w := one_le_listByteWidth ds
  have hd₀_lt : r₀ < 256 ^ w := lt_pow_listByteWidth (by simp [hds_def])
  have htail_pos : ∀ d ∈ positiveDeltaStep r₀ rs, 0 < d := by
    simpa [hds_def] using positiveDeltaEncode_tail_pos hsort
  have htail_lt : ∀ d ∈ positiveDeltaStep r₀ rs, d < 256 ^ w :=
    fun d hd ↦ lt_pow_listByteWidth (by simp [hds_def, hd])
  have hdec := decodeDeltaBytes_encodeDeltaBytes_append hw_pos (positiveDeltaStep r₀ rs) rest
    hd₀_lt htail_pos htail_lt
  simp only [hds_def, positiveDeltaEncode_cons] at hdec ⊢
  rw [hdec]
  simp only [Option.map_some]
  congr 1
  exact Prod.ext (positiveDeltaDecode_encode hsort) rfl

end Papers.arxiv_2309_04355

end
