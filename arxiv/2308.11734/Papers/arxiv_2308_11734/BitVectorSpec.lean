module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luiz Fernando Afra Brito, Marcelo Keese
   Albertini, Bruno Augusto Nassif Travençolo, Gonzalo Navarro, "Dynamic Compact Data Structure
   for Temporal Reachability with Unsorted Contact Insertions", arXiv:2308.11734,
   https://arxiv.org/abs/2308.11734. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.List.Sort
import Mathlib.Data.List.GetD

/-!
# 1-Indexed Bit-Vector Specification

This module defines the 1-indexed bit-vector semantics over `List Bool` used throughout the
formalization of Brito et al. (`arXiv:2308.11734`, Sections 2.2 and 3): `bvOneCount`, `bvAccess`,
`bvRank1`, `bvSelect1`, `bvUpdate`, `bvEnsureCapacity`, `bvUnsetOneRange`, and `bvUnsetLoop`.

## Main definitions

- `bvOneCount`: total number of `1`-bits in a bit-vector.
- `bvAccess`: 1-indexed bit access (`false` outside `[1, bs.length]`).
- `bvRank1`: 1-indexed count of `1`-bits in `[1, i]`.
- `bvSelect1`: 1-indexed position of the `j`-th `1`-bit.
- `bvUpdate`, `bvEnsureCapacity`, `bvUnsetOneRange`, `bvUnsetLoop`: bit-vector update operations.

## Main results

- `bvSelect1_le_iff_le_bvRank1`: Galois connection between `bvSelect1` and `bvRank1`.
- `bvSelect1_unset_kth`, `bvSelect1_set_at`: exact rank shifts under single-bit updates.
- `bvUnsetLoop_eq_bvUnsetOneRange`: semantic equivalence between the `d`-iteration unset loop of
  Algorithm 3 (`alg:2bitvectors-1`) and the range-clearing primitive `unset_one_range`.
-/

public section

namespace Papers.arxiv_2308_11734

/-- Total number of `1`-bits (`true` entries) in a bit-vector. -/
@[expose] def bvOneCount (bs : List Bool) : ℕ :=
  bs.count true

/-- 1-indexed bit access on a bit-vector, returning `false` for `i = 0` or `i > bs.length`. -/
@[expose] def bvAccess (bs : List Bool) (i : ℕ) : Bool :=
  if i = 0 then false else bs.getD (i - 1) false

/-- 1-indexed `rank₁(B, i)`: count of `1`-bits in positions `1, ..., i`.
Returns `0` when `i = 0` and `bvOneCount bs` when `i ≥ bs.length`. -/
@[expose] def bvRank1 (bs : List Bool) (i : ℕ) : ℕ :=
  (bs.take i).count true

/-- Auxiliary search for the `j`-th `1`-bit (`j ≥ 1`), tracking the current 1-based position. -/
@[expose] def bvSelect1Aux : List Bool → ℕ → ℕ → ℕ
  | [], _, _ => 0
  | false :: rest, j, pos => bvSelect1Aux rest j (pos + 1)
  | true :: rest, j, pos =>
    if j ≤ 1 then pos else bvSelect1Aux rest (j - 1) (pos + 1)

/-- 1-indexed `select₁(B, j)`: 1-based position of the `j`-th `1`-bit in `bs` (`j ≥ 1`),
or `0` if `j = 0` or `j > bvOneCount bs`. -/
@[expose] def bvSelect1 (bs : List Bool) (j : ℕ) : ℕ :=
  if j = 0 then 0 else bvSelect1Aux bs j 1

/-- 1-indexed bit update `update_b(B, i)`: replaces position `i` (`1 ≤ i ≤ bs.length`) with `b`,
leaving `bs` unchanged if `i = 0` or `i > bs.length`. -/
@[expose] def bvUpdate (bs : List Bool) (i : ℕ) (b : Bool) : List Bool :=
  if i = 0 then bs else bs.set (i - 1) b

/-- Extend a bit-vector with trailing `0`-bits so its length is at least `pos`. -/
@[expose] def bvEnsureCapacity (bs : List Bool) (pos : ℕ) : List Bool :=
  bs ++ List.replicate (pos - bs.length) false

/-- Clear all bits in the closed 1-based range `[bvSelect1 bs j₁, bvSelect1 bs j₂]`,
leaving all other bits unchanged. -/
@[expose] def bvUnsetOneRange (bs : List Bool) (j₁ j₂ : ℕ) : List Bool :=
  let p₁ := bvSelect1 bs j₁
  let p₂ := bvSelect1 bs j₂
  bs.mapIdx fun idx b => if p₁ ≤ idx + 1 ∧ idx + 1 ≤ p₂ then false else b

/-- Iteratively clear the `(r + 1)`-th `1`-bit `d` times (the loop of Algorithm 3). -/
@[expose] def bvUnsetLoop : List Bool → ℕ → ℕ → List Bool
  | bs, _, 0 => bs
  | bs, r, d + 1 => bvUnsetLoop (bvUpdate bs (bvSelect1 bs (r + 1)) false) r d

/-- Auxiliary extraction of strictly increasing 1-based positions of `1`-bits. -/
@[expose] def bvOnesAux : List Bool → ℕ → List ℕ
  | [], _ => []
  | false :: rest, pos => bvOnesAux rest (pos + 1)
  | true :: rest, pos => pos :: bvOnesAux rest (pos + 1)

/-- The strictly increasing list of 1-based positions of all `1`-bits in `bs`. -/
@[expose] def bvOnes (bs : List Bool) : List ℕ :=
  bvOnesAux bs 1

/-! ### Basic Properties of `bvOneCount`, `bvAccess`, `bvRank1`, and `bvOnes` -/

@[simp]
theorem bvOneCount_nil : bvOneCount [] = 0 := rfl

@[simp]
theorem bvOneCount_cons (b : Bool) (bs : List Bool) :
    bvOneCount (b :: bs) = (if b then 1 else 0) + bvOneCount bs := by
  cases b <;> simp [bvOneCount, Nat.add_comm]

@[simp]
theorem bvOneCount_append (bs₁ bs₂ : List Bool) :
    bvOneCount (bs₁ ++ bs₂) = bvOneCount bs₁ + bvOneCount bs₂ := by
  simp [bvOneCount, List.count_append]

@[simp]
theorem bvOneCount_replicate_false (n : ℕ) :
    bvOneCount (List.replicate n false) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [List.replicate_succ] using ih

theorem bvOneCount_le_length (bs : List Bool) : bvOneCount bs ≤ bs.length := by
  simpa [bvOneCount] using List.count_le_length (a := true) (l := bs)

@[simp]
theorem bvAccess_zero (bs : List Bool) : bvAccess bs 0 = false := rfl

theorem bvAccess_nil (i : ℕ) : bvAccess [] i = false := by
  simp [bvAccess]

theorem bvAccess_eq_getElem {bs : List Bool} {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ bs.length) :
    bvAccess bs i = bs[i - 1]'(by omega) := by
  have hne : i ≠ 0 := by omega
  have hlt : i - 1 < bs.length := by omega
  simp [bvAccess, hne, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]

theorem bvAccess_of_gt {bs : List Bool} {i : ℕ} (hi : bs.length < i) :
    bvAccess bs i = false := by
  have hne : i ≠ 0 := by omega
  simp [bvAccess, hne, List.getD_eq_getElem?_getD,
    List.getElem?_eq_none (by omega : bs.length ≤ i - 1)]

theorem bvAccess_append_left {bs₁ bs₂ : List Bool} {i : ℕ} (hi : i ≤ bs₁.length) :
    bvAccess (bs₁ ++ bs₂) i = bvAccess bs₁ i := by
  rcases eq_or_ne i 0 with rfl | hne
  · simp
  · rw [bvAccess_eq_getElem (by omega) (by simp; omega),
      bvAccess_eq_getElem (by omega) hi, List.getElem_append_left (by omega)]

theorem bvAccess_append_right {bs₁ bs₂ : List Bool} {i : ℕ} (hi : bs₁.length < i) :
    bvAccess (bs₁ ++ bs₂) i = bvAccess bs₂ (i - bs₁.length) := by
  rcases le_or_gt i (bs₁.length + bs₂.length) with hle | hgt
  · rw [bvAccess_eq_getElem (by omega) (by simp; omega),
      bvAccess_eq_getElem (by omega) (by omega),
      List.getElem_append_right (by omega)]
    congr 1
    omega
  · rw [bvAccess_of_gt (by simp; omega), bvAccess_of_gt (by omega)]

theorem bvAccess_ensureCapacity (bs : List Bool) (pos i : ℕ) :
    bvAccess (bvEnsureCapacity bs pos) i = bvAccess bs i := by
  unfold bvEnsureCapacity
  rcases le_or_gt i bs.length with hle | hgt
  · exact bvAccess_append_left hle
  · rw [bvAccess_append_right hgt, bvAccess_of_gt hgt]
    rcases le_or_gt (i - bs.length) (pos - bs.length) with hle2 | hgt2
    · rw [bvAccess_eq_getElem (by omega) (by simp; omega)]
      simp
    · exact bvAccess_of_gt (by simp; omega)

@[simp]
theorem bvRank1_zero (bs : List Bool) : bvRank1 bs 0 = 0 := rfl

theorem bvRank1_nil (i : ℕ) : bvRank1 [] i = 0 := by
  simp [bvRank1]

theorem bvRank1_eq_bvOneCount_take (bs : List Bool) (i : ℕ) :
    bvRank1 bs i = bvOneCount (bs.take i) := rfl

theorem bvRank1_of_ge {bs : List Bool} {i : ℕ} (hi : bs.length ≤ i) :
    bvRank1 bs i = bvOneCount bs := by
  simp [bvRank1, bvOneCount, List.take_of_length_le hi]

theorem bvRank1_le_oneCount (bs : List Bool) (i : ℕ) : bvRank1 bs i ≤ bvOneCount bs := by
  have h := List.take_append_drop i bs
  have hc : bvOneCount (bs.take i ++ bs.drop i) = bvOneCount bs := by rw [h]
  rw [bvOneCount_append] at hc
  have hle : bvOneCount (bs.take i) ≤ bvOneCount (bs.take i) + bvOneCount (bs.drop i) :=
    Nat.le_add_right _ _
  simpa [bvRank1, bvOneCount] using hle.trans hc.le

theorem bvRank1_succ (bs : List Bool) (i : ℕ) :
    bvRank1 bs (i + 1) = bvRank1 bs i + if bvAccess bs (i + 1) then 1 else 0 := by
  rcases lt_or_ge i bs.length with hlt | hge
  · have htake : bs.take (i + 1) = bs.take i ++ [bs[i]] := List.take_succ_eq_append_getElem hlt
    rw [bvRank1, htake, List.count_append, bvAccess_eq_getElem (by omega) (by omega)]
    simp only [Nat.add_sub_cancel, bvRank1]
    cases h : bs[i] <;> simp
  · rw [bvRank1_of_ge (by omega), bvRank1_of_ge hge, bvAccess_of_gt (by omega)]
    simp

theorem bvRank1_mono {bs : List Bool} {i j : ℕ} (hij : i ≤ j) :
    bvRank1 bs i ≤ bvRank1 bs j := by
  induction hij with
  | refl => exact le_rfl
  | @step m _ ih =>
    rw [bvRank1_succ]
    omega

theorem bvRank1_append_left {bs₁ bs₂ : List Bool} {i : ℕ} (hi : i ≤ bs₁.length) :
    bvRank1 (bs₁ ++ bs₂) i = bvRank1 bs₁ i := by
  simp [bvRank1, List.take_append_of_le_length hi]

theorem bvRank1_append_right {bs₁ bs₂ : List Bool} {i : ℕ} (hi : bs₁.length ≤ i) :
    bvRank1 (bs₁ ++ bs₂) i = bvOneCount bs₁ + bvRank1 bs₂ (i - bs₁.length) := by
  simp [bvRank1, bvOneCount, List.take_append, List.take_of_length_le hi, List.count_append]

theorem bvRank1_ensureCapacity (bs : List Bool) (pos i : ℕ) :
    bvRank1 (bvEnsureCapacity bs pos) i = bvRank1 bs i := by
  unfold bvEnsureCapacity
  rcases le_or_gt i bs.length with hle | hgt
  · exact bvRank1_append_left hle
  · rw [bvRank1_append_right hgt.le, bvRank1_of_ge hgt.le]
    have h0 : bvRank1 (List.replicate (pos - bs.length) false) (i - bs.length) = 0 := by
      rw [bvRank1, List.take_replicate]
      exact bvOneCount_replicate_false _
    omega

theorem bvRank1_eq_bvRank1_pred_add_access (bs : List Bool) (t : ℕ) :
    bvRank1 bs t = bvRank1 bs (t - 1) + if bvAccess bs t then 1 else 0 := by
  rcases eq_or_ne t 0 with rfl | hne
  · simp
  · have ht : t = (t - 1) + 1 := by omega
    conv_lhs => rw [ht]
    rw [bvRank1_succ, ← ht]

theorem bvOnesAux_length (bs : List Bool) (pos : ℕ) :
    (bvOnesAux bs pos).length = bvOneCount bs := by
  induction bs generalizing pos with
  | nil => rfl
  | cons b rest ih =>
    cases b <;> simp [bvOnesAux, ih, Nat.add_comm]

theorem bvOnes_length (bs : List Bool) : (bvOnes bs).length = bvOneCount bs :=
  bvOnesAux_length bs 1

theorem bvOnesAux_mem_bounds {bs : List Bool} {pos p : ℕ} (hp : p ∈ bvOnesAux bs pos) :
    pos ≤ p ∧ p < pos + bs.length := by
  induction bs generalizing pos with
  | nil => simp [bvOnesAux] at hp
  | cons b rest ih =>
    cases b with
    | false =>
      simp only [bvOnesAux] at hp
      obtain ⟨h1, h2⟩ := ih hp
      simp only [List.length_cons]
      omega
    | true =>
      simp only [bvOnesAux, List.mem_cons] at hp
      rcases hp with rfl | hp'
      · simp only [List.length_cons]; omega
      · obtain ⟨h1, h2⟩ := ih hp'
        simp only [List.length_cons]
        omega

theorem bvOnes_mem_bounds {bs : List Bool} {p : ℕ} (hp : p ∈ bvOnes bs) :
    1 ≤ p ∧ p ≤ bs.length := by
  have ⟨h1, h2⟩ := bvOnesAux_mem_bounds hp
  omega

theorem bvOnesAux_pairwise_lt (bs : List Bool) (pos : ℕ) :
    (bvOnesAux bs pos).Pairwise (· < ·) := by
  induction bs generalizing pos with
  | nil => simp [bvOnesAux]
  | cons b rest ih =>
    cases b with
    | false => exact ih (pos + 1)
    | true =>
      simp only [bvOnesAux, List.pairwise_cons]
      refine ⟨fun p hp => ?_, ih (pos + 1)⟩
      have ⟨h1, _⟩ := bvOnesAux_mem_bounds hp
      omega

theorem bvOnes_pairwise_lt (bs : List Bool) : (bvOnes bs).Pairwise (· < ·) :=
  bvOnesAux_pairwise_lt bs 1

theorem bvOnesAux_mem_iff {bs : List Bool} {pos p : ℕ} :
    p ∈ bvOnesAux bs pos ↔ pos ≤ p ∧ bvAccess bs (p - pos + 1) = true := by
  induction bs generalizing pos with
  | nil => simp [bvOnesAux, bvAccess]
  | cons b rest ih =>
    cases b with
    | false =>
      simp only [bvOnesAux, ih]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨by omega, ?_⟩
        have hsub : p - pos + 1 = (p - (pos + 1) + 1) + 1 := by omega
        rw [hsub]
        have hne : p - (pos + 1) + 1 ≠ 0 := by omega
        simpa [bvAccess, hne, List.getD_cons_succ] using h2
      · rintro ⟨h1, h2⟩
        rcases eq_or_lt_of_le h1 with rfl | hlt
        · simp [bvAccess] at h2
        · refine ⟨by omega, ?_⟩
          have hsub : p - pos + 1 = (p - (pos + 1) + 1) + 1 := by omega
          rw [hsub] at h2
          have hne : p - (pos + 1) + 1 ≠ 0 := by omega
          simpa [bvAccess, hne, List.getD_cons_succ] using h2
    | true =>
      simp only [bvOnesAux, List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨h1, h2⟩)
        · simp [bvAccess]
        · refine ⟨by omega, ?_⟩
          have hsub : p - pos + 1 = (p - (pos + 1) + 1) + 1 := by omega
          rw [hsub]
          have hne : p - (pos + 1) + 1 ≠ 0 := by omega
          simpa [bvAccess, hne, List.getD_cons_succ] using h2
      · rintro ⟨h1, h2⟩
        rcases eq_or_lt_of_le h1 with rfl | hlt
        · left; rfl
        · right
          refine ⟨by omega, ?_⟩
          have hsub : p - pos + 1 = (p - (pos + 1) + 1) + 1 := by omega
          rw [hsub] at h2
          have hne : p - (pos + 1) + 1 ≠ 0 := by omega
          simpa [bvAccess, hne, List.getD_cons_succ] using h2

theorem mem_bvOnes_iff {bs : List Bool} {p : ℕ} :
    p ∈ bvOnes bs ↔ bvAccess bs p = true := by
  rw [bvOnes, bvOnesAux_mem_iff]
  constructor
  · rintro ⟨h1, h2⟩
    have hsub : p - 1 + 1 = p := by omega
    rwa [hsub] at h2
  · intro h
    have hne : p ≠ 0 := by
      intro hp0; subst hp0; simp [bvAccess] at h
    refine ⟨by omega, ?_⟩
    have hsub : p - 1 + 1 = p := by omega
    rwa [hsub]

/-! ### `bvSelect1` Properties and Galois Connection with `bvRank1` -/

theorem bvSelect1Aux_eq_getElem {bs : List Bool} {j pos : ℕ}
    (hj1 : 1 ≤ j) (hj2 : j ≤ bvOneCount bs) :
    bvSelect1Aux bs j pos =
      (bvOnesAux bs pos)[j - 1]'(by rw [bvOnesAux_length]; omega) := by
  induction bs generalizing j pos with
  | nil => simp [bvOneCount] at hj2; omega
  | cons b rest ih =>
    cases b with
    | false =>
      simp only [bvSelect1Aux, bvOnesAux]
      simp only [bvOneCount_cons, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hj2
      exact ih hj1 hj2
    | true =>
      simp only [bvOneCount_cons, ↓reduceIte] at hj2
      cases j with
      | zero => omega
      | succ j' =>
        cases j' with
        | zero => simp [bvSelect1Aux, bvOnesAux]
        | succ j'' =>
          have hnot : ¬ j'' + 2 ≤ 1 := by omega
          simp only [bvSelect1Aux, hnot, ↓reduceIte, bvOnesAux, Nat.add_sub_cancel,
            List.getElem_cons_succ]
          exact ih (by omega) (by omega)

theorem bvSelect1_eq_getElem {bs : List Bool} {j : ℕ}
    (hj1 : 1 ≤ j) (hj2 : j ≤ bvOneCount bs) :
    bvSelect1 bs j = (bvOnes bs)[j - 1]'(by rw [bvOnes_length]; omega) := by
  have hne : j ≠ 0 := by omega
  simp only [bvSelect1, hne, ↓reduceIte, bvOnes]
  exact bvSelect1Aux_eq_getElem hj1 hj2

theorem bvSelect1_bounds {bs : List Bool} {j : ℕ}
    (hj1 : 1 ≤ j) (hj2 : j ≤ bvOneCount bs) :
    1 ≤ bvSelect1 bs j ∧ bvSelect1 bs j ≤ bs.length := by
  rw [bvSelect1_eq_getElem hj1 hj2]
  exact bvOnes_mem_bounds (List.getElem_mem _)

theorem bvAccess_bvSelect1 {bs : List Bool} {j : ℕ}
    (hj1 : 1 ≤ j) (hj2 : j ≤ bvOneCount bs) :
    bvAccess bs (bvSelect1 bs j) = true := by
  rw [← mem_bvOnes_iff, bvSelect1_eq_getElem hj1 hj2]
  exact List.getElem_mem _

theorem bvSelect1_strictMono {bs : List Bool} {j₁ j₂ : ℕ}
    (h1 : 1 ≤ j₁) (hlt : j₁ < j₂) (h2 : j₂ ≤ bvOneCount bs) :
    bvSelect1 bs j₁ < bvSelect1 bs j₂ := by
  rw [bvSelect1_eq_getElem h1 (by omega), bvSelect1_eq_getElem (by omega) h2]
  exact List.pairwise_iff_getElem.mp (bvOnes_pairwise_lt bs) (j₁ - 1) (j₂ - 1)
    (by rw [bvOnes_length]; omega) (by rw [bvOnes_length]; omega) (by omega)

theorem bvSelect1_mono {bs : List Bool} {j₁ j₂ : ℕ}
    (h1 : 1 ≤ j₁) (hle : j₁ ≤ j₂) (h2 : j₂ ≤ bvOneCount bs) :
    bvSelect1 bs j₁ ≤ bvSelect1 bs j₂ := by
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  · exact (bvSelect1_strictMono h1 hlt h2).le

private theorem bvSelect1Aux_le_iff {l : List Bool} {pos j t : ℕ}
    (hj1 : 1 ≤ j) (hj2 : j ≤ bvOneCount l) :
    bvSelect1Aux l j pos ≤ pos + t ↔ j ≤ bvRank1 l (t + 1) := by
  induction l generalizing pos j t with
  | nil => simp [bvOneCount] at hj2; omega
  | cons b rest ih =>
    cases b with
    | false =>
      simp only [bvOneCount_cons, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hj2
      simp only [bvSelect1Aux, bvRank1, List.take_succ_cons,
        List.count_cons_of_ne (a := true) (b := false) (by decide)]
      cases t with
      | zero =>
        simp only [List.take_zero, List.count_nil, Nat.add_zero]
        have hmem : bvSelect1Aux rest j (pos + 1) ∈ bvOnesAux rest (pos + 1) := by
          rw [bvSelect1Aux_eq_getElem hj1 hj2]
          exact List.getElem_mem _
        have hge := (bvOnesAux_mem_bounds hmem).1
        omega
      | succ t' =>
        have h := ih (pos := pos + 1) (t := t') hj1 hj2
        have hadd : pos + 1 + t' = pos + (t' + 1) := by omega
        simpa [bvRank1, hadd] using h
    | true =>
      simp only [bvOneCount_cons, ↓reduceIte] at hj2
      simp only [bvSelect1Aux, bvRank1, List.take_succ_cons, List.count_cons_self]
      rcases eq_or_lt_of_le hj1 with rfl | hlt
      · simp only [le_refl, ↓reduceIte, Nat.le_add_right, true_iff]
        omega
      · have hnot : ¬ j ≤ 1 := by omega
        simp only [hnot, ↓reduceIte]
        cases t with
        | zero =>
          simp only [List.take_zero, List.count_nil, Nat.zero_add, Nat.add_zero]
          have hmem : bvSelect1Aux rest (j - 1) (pos + 1) ∈ bvOnesAux rest (pos + 1) := by
            rw [bvSelect1Aux_eq_getElem (by omega) (by omega)]
            exact List.getElem_mem _
          have hge := (bvOnesAux_mem_bounds hmem).1
          omega
        | succ t' =>
          have h := ih (pos := pos + 1) (j := j - 1) (t := t') (by omega) (by omega)
          have hadd : pos + 1 + t' = pos + (t' + 1) := by omega
          rw [hadd] at h
          simp only [bvRank1] at h
          omega

theorem bvSelect1_le_iff_le_bvRank1 {bs : List Bool} {j t : ℕ}
    (hj1 : 1 ≤ j) (hj2 : j ≤ bvOneCount bs) :
    bvSelect1 bs j ≤ t ↔ j ≤ bvRank1 bs t := by
  rcases eq_or_ne t 0 with rfl | hne
  · have hb := (bvSelect1_bounds hj1 hj2).1
    simp only [bvRank1_zero]
    omega
  · have ht : t = (t - 1) + 1 := by omega
    have hne' : j ≠ 0 := by omega
    simp only [bvSelect1, hne', ↓reduceIte]
    have h := bvSelect1Aux_le_iff (l := bs) (pos := 1) (t := t - 1) hj1 hj2
    have hadd : 1 + (t - 1) = t := by omega
    rwa [hadd, ← ht] at h

theorem bvRank1_bvSelect1 {bs : List Bool} {j : ℕ}
    (hj1 : 1 ≤ j) (hj2 : j ≤ bvOneCount bs) :
    bvRank1 bs (bvSelect1 bs j) = j := by
  have hle : j ≤ bvRank1 bs (bvSelect1 bs j) :=
    (bvSelect1_le_iff_le_bvRank1 hj1 hj2).mp le_rfl
  by_contra hne
  have hgt : j + 1 ≤ bvRank1 bs (bvSelect1 bs j) := by omega
  have hbound : j + 1 ≤ bvOneCount bs := hgt.trans (bvRank1_le_oneCount bs _)
  have hsel : bvSelect1 bs (j + 1) ≤ bvSelect1 bs j :=
    (bvSelect1_le_iff_le_bvRank1 (by omega) hbound).mpr hgt
  have hlt := bvSelect1_strictMono hj1 (by omega : j < j + 1) hbound
  omega

theorem bvRank1_bvSelect1_pred {bs : List Bool} {j : ℕ}
    (hj1 : 1 ≤ j) (hj2 : j ≤ bvOneCount bs) :
    bvRank1 bs (bvSelect1 bs j - 1) = j - 1 := by
  have hb := (bvSelect1_bounds hj1 hj2).1
  have hsucc := bvRank1_succ bs (bvSelect1 bs j - 1)
  have hsub : bvSelect1 bs j - 1 + 1 = bvSelect1 bs j := by omega
  rw [hsub, bvRank1_bvSelect1 hj1 hj2, bvAccess_bvSelect1 hj1 hj2] at hsucc
  simp only [↓reduceIte] at hsucc
  omega

theorem bvSelect1_lt_iff_le_bvRank1_pred {bs : List Bool} {j t : ℕ}
    (hj1 : 1 ≤ j) (hj2 : j ≤ bvOneCount bs) :
    bvSelect1 bs j < t ↔ j ≤ bvRank1 bs (t - 1) := by
  rcases eq_or_ne t 0 with rfl | hne
  · rw [Nat.zero_sub, bvRank1_zero]
    constructor <;> intro <;> omega
  · rw [← bvSelect1_le_iff_le_bvRank1 hj1 hj2]
    omega

theorem bvSelect1_gt_iff_bvRank1_lt {bs : List Bool} {j t : ℕ}
    (hj1 : 1 ≤ j) (hj2 : j ≤ bvOneCount bs) :
    t < bvSelect1 bs j ↔ bvRank1 bs t < j := by
  have h := bvSelect1_le_iff_le_bvRank1 (t := t) hj1 hj2
  omega

theorem bvSelect1_ge_iff_bvRank1_pred_lt {bs : List Bool} {j t : ℕ}
    (hj1 : 1 ≤ j) (hj2 : j ≤ bvOneCount bs) :
    t ≤ bvSelect1 bs j ↔ bvRank1 bs (t - 1) < j := by
  have h := bvSelect1_lt_iff_le_bvRank1_pred (t := t) hj1 hj2
  omega

theorem bvSelect1_append_left {bs₁ bs₂ : List Bool} {j : ℕ}
    (hj1 : 1 ≤ j) (hj2 : j ≤ bvOneCount bs₁) :
    bvSelect1 (bs₁ ++ bs₂) j = bvSelect1 bs₁ j := by
  have hbound : j ≤ bvOneCount (bs₁ ++ bs₂) := by rw [bvOneCount_append]; omega
  apply le_antisymm
  · rw [bvSelect1_le_iff_le_bvRank1 hj1 hbound]
    have hb := (bvSelect1_bounds hj1 hj2).2
    rw [bvRank1_append_left hb, bvRank1_bvSelect1 hj1 hj2]
  · rw [bvSelect1_le_iff_le_bvRank1 hj1 hj2]
    have hle : bvSelect1 (bs₁ ++ bs₂) j ≤ bs₁.length := by
      rw [bvSelect1_le_iff_le_bvRank1 hj1 hbound, bvRank1_append_left le_rfl,
        bvRank1_of_ge le_rfl]
      exact hj2
    rw [← bvRank1_append_left (bs₂ := bs₂) hle, bvRank1_bvSelect1 hj1 hbound]

theorem bvSelect1_append_right {bs₁ bs₂ : List Bool} {j : ℕ}
    (hj1 : bvOneCount bs₁ < j) (hj2 : j ≤ bvOneCount bs₁ + bvOneCount bs₂) :
    bvSelect1 (bs₁ ++ bs₂) j = bs₁.length + bvSelect1 bs₂ (j - bvOneCount bs₁) := by
  have hbound : j ≤ bvOneCount (bs₁ ++ bs₂) := by rw [bvOneCount_append]; omega
  have hj'1 : 1 ≤ j - bvOneCount bs₁ := by omega
  have hj'2 : j - bvOneCount bs₁ ≤ bvOneCount bs₂ := by omega
  apply le_antisymm
  · rw [bvSelect1_le_iff_le_bvRank1 (by omega) hbound,
      bvRank1_append_right (Nat.le_add_right _ _)]
    simp only [Nat.add_sub_cancel_left, bvRank1_bvSelect1 hj'1 hj'2]
    omega
  · have hgt : bs₁.length < bvSelect1 (bs₁ ++ bs₂) j := by
      rw [bvSelect1_gt_iff_bvRank1_lt (by omega) hbound, bvRank1_append_left le_rfl,
        bvRank1_of_ge le_rfl]
      exact hj1
    have hle : bvSelect1 bs₂ (j - bvOneCount bs₁) ≤ bvSelect1 (bs₁ ++ bs₂) j - bs₁.length := by
      rw [bvSelect1_le_iff_le_bvRank1 hj'1 hj'2]
      have hr := bvRank1_bvSelect1 (by omega : 1 ≤ j) hbound
      rw [bvRank1_append_right hgt.le] at hr
      omega
    omega

theorem bvSelect1_ensureCapacity {bs : List Bool} {pos j : ℕ}
    (hj1 : 1 ≤ j) (hj2 : j ≤ bvOneCount bs) :
    bvSelect1 (bvEnsureCapacity bs pos) j = bvSelect1 bs j :=
  bvSelect1_append_left hj1 hj2

theorem bvOneCount_ensureCapacity (bs : List Bool) (pos : ℕ) :
    bvOneCount (bvEnsureCapacity bs pos) = bvOneCount bs := by
  simp [bvEnsureCapacity]

theorem bvEnsureCapacity_eq_append (bs : List Bool) (pos : ℕ) :
    bvEnsureCapacity bs pos = bs ++ List.replicate (pos - bs.length) false := rfl

theorem bvEnsureCapacity_of_le {bs : List Bool} {pos : ℕ} (h : pos ≤ bs.length) :
    bvEnsureCapacity bs pos = bs := by
  unfold bvEnsureCapacity
  have hsub : pos - bs.length = 0 := Nat.sub_eq_zero_of_le h
  simp [hsub]

theorem le_length_bvEnsureCapacity (bs : List Bool) (pos : ℕ) :
    pos ≤ (bvEnsureCapacity bs pos).length := by
  unfold bvEnsureCapacity
  simp only [List.length_append, List.length_replicate]
  omega

theorem bvUpdate_pos (bs : List Bool) {i : ℕ} (hi : i ≠ 0) (b : Bool) :
    bvUpdate bs i b = bs.set (i - 1) b := by
  simp [bvUpdate, hi]

theorem bvUnsetLoop_zero (bs : List Bool) (r : ℕ) :
    bvUnsetLoop bs r 0 = bs := rfl

/-! ### Bit Updates, Range Clearing, and Rank Shifts -/

theorem bvLength_bvUpdate (bs : List Bool) (i : ℕ) (b : Bool) :
    (bvUpdate bs i b).length = bs.length := by
  by_cases hi : i = 0 <;> simp [bvUpdate, hi]

theorem bvAccess_bvUpdate_self {bs : List Bool} {i : ℕ} {b : Bool}
    (hi1 : 1 ≤ i) (hi2 : i ≤ bs.length) :
    bvAccess (bvUpdate bs i b) i = b := by
  have hne : i ≠ 0 := by omega
  rw [bvAccess_eq_getElem hi1 (by simp [bvUpdate, hne]; omega)]
  simp [bvUpdate, hne]

theorem bvAccess_bvUpdate_ne {bs : List Bool} {i k : ℕ} {b : Bool} (hne : k ≠ i) :
    bvAccess (bvUpdate bs i b) k = bvAccess bs k := by
  rcases eq_or_ne i 0 with rfl | hi0
  · simp [bvUpdate]
  · rcases eq_or_ne k 0 with rfl | hk0
    · simp
    · rcases le_or_gt k bs.length with hk | hk
      · rw [bvAccess_eq_getElem (by omega) (by simp [bvUpdate, hi0]; omega),
          bvAccess_eq_getElem (by omega) hk]
        simp only [bvUpdate, hi0, ↓reduceIte]
        exact List.getElem_set_ne (by omega : i - 1 ≠ k - 1) _
      · rw [bvAccess_of_gt (by simp [bvUpdate, hi0]; omega), bvAccess_of_gt hk]

theorem bvRank1_bvUpdate {bs : List Bool} {i t : ℕ} {b : Bool}
    (hi1 : 1 ≤ i) (hi2 : i ≤ bs.length) :
    bvRank1 (bvUpdate bs i b) t =
      if t < i then bvRank1 bs t
      else bvRank1 bs t + (if b then 1 else 0) - (if bvAccess bs i then 1 else 0) := by
  induction t with
  | zero =>
    have hlt : 0 < i := by omega
    simp [hlt]
  | succ t ih =>
    rw [bvRank1_succ, bvRank1_succ, ih]
    rcases lt_trichotomy (t + 1) i with hlt | heq | hgt
    · have hlt' : t < i := by omega
      simp only [hlt, hlt', ↓reduceIte, bvAccess_bvUpdate_ne (by omega : t + 1 ≠ i)]
    · subst heq
      have hlt' : t < t + 1 := by omega
      have hnot : ¬ t + 1 < t + 1 := by omega
      simp only [hlt', hnot, ↓reduceIte, bvAccess_bvUpdate_self hi1 hi2]
      cases b <;> cases bvAccess bs (t + 1) <;> simp
    · have hge1 : ¬ t + 1 < i := by omega
      have hge2 : ¬ t < i := by omega
      simp only [hge1, hge2, ↓reduceIte, bvAccess_bvUpdate_ne (by omega : t + 1 ≠ i)]
      have hle : (if bvAccess bs i then 1 else 0) ≤ bvRank1 bs t := by
        cases h : bvAccess bs i
        · simp
        · simp only [↓reduceIte]
          have h1 : bvRank1 bs i = bvRank1 bs (i - 1) + 1 := by
            have := bvRank1_eq_bvRank1_pred_add_access bs i
            rw [h] at this; simpa using this
          have h2 : bvRank1 bs i ≤ bvRank1 bs t := bvRank1_mono (by omega)
          omega
      cases b <;> cases hbi : bvAccess bs i <;> cases hbt : bvAccess bs (t + 1) <;> simp_all

theorem bvOneCount_bvUpdate_false {bs : List Bool} {i : ℕ}
    (hi1 : 1 ≤ i) (hi2 : i ≤ bs.length) (hbit : bvAccess bs i = true) :
    bvOneCount (bvUpdate bs i false) = bvOneCount bs - 1 := by
  have hnot : ¬ bs.length < i := by omega
  rw [← bvRank1_of_ge (i := bs.length) (by rw [bvLength_bvUpdate]),
    bvRank1_bvUpdate hi1 hi2]
  simp [hnot, bvRank1_of_ge le_rfl, hbit]

theorem bvOneCount_bvUpdate_true {bs : List Bool} {i : ℕ}
    (hi1 : 1 ≤ i) (hi2 : i ≤ bs.length) (hbit : bvAccess bs i = false) :
    bvOneCount (bvUpdate bs i true) = bvOneCount bs + 1 := by
  have hnot : ¬ bs.length < i := by omega
  rw [← bvRank1_of_ge (i := bs.length) (by rw [bvLength_bvUpdate]),
    bvRank1_bvUpdate hi1 hi2]
  simp [hnot, bvRank1_of_ge le_rfl, hbit]

/-- Clearing the `k`-th `1`-bit shifts all `1`-bits after `k` down by 1 in rank. -/
theorem bvSelect1_unset_kth {bs : List Bool} {k j : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ bvOneCount bs)
    (hj1 : 1 ≤ j) (hj2 : j ≤ bvOneCount bs - 1) :
    bvSelect1 (bvUpdate bs (bvSelect1 bs k) false) j =
      if j < k then bvSelect1 bs j else bvSelect1 bs (j + 1) := by
  set p := bvSelect1 bs k
  have hp : 1 ≤ p ∧ p ≤ bs.length := bvSelect1_bounds hk1 hk2
  have hbit : bvAccess bs p = true := bvAccess_bvSelect1 hk1 hk2
  set bs' := bvUpdate bs p false
  have hcnt : bvOneCount bs' = bvOneCount bs - 1 := bvOneCount_bvUpdate_false hp.1 hp.2 hbit
  have hj2' : j ≤ bvOneCount bs' := by omega
  by_cases hlt : j < k
  · simp only [hlt, ↓reduceIte]
    apply le_antisymm
    · rw [bvSelect1_le_iff_le_bvRank1 hj1 hj2', bvRank1_bvUpdate hp.1 hp.2]
      have hplt : bvSelect1 bs j < p := bvSelect1_strictMono hj1 hlt hk2
      simp only [hplt, ↓reduceIte]
      rw [bvRank1_bvSelect1 hj1 (by omega)]
    · rw [bvSelect1_le_iff_le_bvRank1 hj1 (by omega)]
      have hr := bvRank1_bvSelect1 hj1 hj2'
      rw [bvRank1_bvUpdate hp.1 hp.2] at hr
      by_cases hlt2 : bvSelect1 bs' j < p
      · simp only [hlt2, ↓reduceIte] at hr; omega
      · simp only [hlt2, ↓reduceIte, Bool.false_eq_true, hbit] at hr; omega
  · simp only [hlt, ↓reduceIte]
    apply le_antisymm
    · rw [bvSelect1_le_iff_le_bvRank1 hj1 hj2', bvRank1_bvUpdate hp.1 hp.2]
      have hpgt : ¬ bvSelect1 bs (j + 1) < p := by
        have := bvSelect1_strictMono (bs := bs) hk1 (by omega : k < j + 1) (by omega)
        omega
      simp only [hpgt, ↓reduceIte, Bool.false_eq_true, hbit]
      rw [bvRank1_bvSelect1 (by omega) (by omega)]
      omega
    · rw [bvSelect1_le_iff_le_bvRank1 (by omega) (by omega)]
      have hr := bvRank1_bvSelect1 hj1 hj2'
      rw [bvRank1_bvUpdate hp.1 hp.2] at hr
      by_cases hlt2 : bvSelect1 bs' j < p
      · simp only [hlt2, ↓reduceIte] at hr
        have hle : bvRank1 bs (bvSelect1 bs' j) ≤ bvRank1 bs (p - 1) :=
          bvRank1_mono (by omega)
        rw [bvRank1_bvSelect1_pred hk1 hk2] at hle
        omega
      · simp only [hlt2, ↓reduceIte, Bool.false_eq_true, hbit] at hr
        omega

/-- Setting a `0`-bit at position `p` with `bvRank1 bs (p - 1) = r` inserts `p` at rank `r + 1`. -/
theorem bvSelect1_set_at {bs : List Bool} {p r j : ℕ}
    (hp1 : 1 ≤ p) (hp2 : p ≤ bs.length) (hbit : bvAccess bs p = false)
    (hr : bvRank1 bs (p - 1) = r)
    (hj1 : 1 ≤ j) (hj2 : j ≤ bvOneCount bs + 1) :
    bvSelect1 (bvUpdate bs p true) j =
      if j ≤ r then bvSelect1 bs j
      else if j = r + 1 then p
      else bvSelect1 bs (j - 1) := by
  set bs' := bvUpdate bs p true
  have hcnt : bvOneCount bs' = bvOneCount bs + 1 := bvOneCount_bvUpdate_true hp1 hp2 hbit
  have hj2' : j ≤ bvOneCount bs' := by omega
  have hrp : bvRank1 bs p = r := by
    rw [bvRank1_eq_bvRank1_pred_add_access, hr, hbit]; simp
  have hr_le : r ≤ bvOneCount bs := by
    rw [← hrp]; exact bvRank1_le_oneCount bs p
  by_cases h1 : j ≤ r
  · simp only [h1, ↓reduceIte]
    apply le_antisymm
    · rw [bvSelect1_le_iff_le_bvRank1 hj1 hj2', bvRank1_bvUpdate hp1 hp2]
      have hlt : bvSelect1 bs j < p := by
        rw [bvSelect1_lt_iff_le_bvRank1_pred hj1 (by omega), hr]; exact h1
      simp only [hlt, ↓reduceIte]
      rw [bvRank1_bvSelect1 hj1 (by omega)]
    · rw [bvSelect1_le_iff_le_bvRank1 hj1 (by omega)]
      have hsel := bvRank1_bvSelect1 hj1 hj2'
      rw [bvRank1_bvUpdate hp1 hp2] at hsel
      by_cases hlt : bvSelect1 bs' j < p
      · simp only [hlt, ↓reduceIte] at hsel; omega
      · simp only [hlt, ↓reduceIte, hbit, Bool.false_eq_true] at hsel
        have hge : bvRank1 bs p ≤ bvRank1 bs (bvSelect1 bs' j) := bvRank1_mono (by omega)
        omega
  · by_cases h2 : j = r + 1
    · subst h2
      simp only [h1, ↓reduceIte]
      apply le_antisymm
      · rw [bvSelect1_le_iff_le_bvRank1 hj1 hj2', bvRank1_bvUpdate hp1 hp2]
        simp [hrp, hbit]
      · by_contra hlt
        push Not at hlt
        have hsel := bvRank1_bvSelect1 hj1 hj2'
        rw [bvRank1_bvUpdate hp1 hp2] at hsel
        simp only [hlt, ↓reduceIte] at hsel
        have hle : bvRank1 bs (bvSelect1 bs' (r + 1)) ≤ bvRank1 bs (p - 1) :=
          bvRank1_mono (by omega)
        omega
    · simp only [h1, h2, ↓reduceIte]
      apply le_antisymm
      · rw [bvSelect1_le_iff_le_bvRank1 hj1 hj2', bvRank1_bvUpdate hp1 hp2]
        have hgt : ¬ bvSelect1 bs (j - 1) < p := by
          have : p < bvSelect1 bs (j - 1) := by
            rw [bvSelect1_gt_iff_bvRank1_lt (by omega) (by omega), hrp]; omega
          omega
        simp only [hgt, ↓reduceIte, hbit, Bool.false_eq_true]
        rw [bvRank1_bvSelect1 (by omega) (by omega)]
        omega
      · rw [bvSelect1_le_iff_le_bvRank1 (by omega) (by omega)]
        have hsel := bvRank1_bvSelect1 hj1 hj2'
        rw [bvRank1_bvUpdate hp1 hp2] at hsel
        by_cases hlt : bvSelect1 bs' j < p
        · simp only [hlt, ↓reduceIte] at hsel
          have hle : bvRank1 bs (bvSelect1 bs' j) ≤ bvRank1 bs (p - 1) :=
            bvRank1_mono (by omega)
          omega
        · simp only [hlt, ↓reduceIte, hbit, Bool.false_eq_true] at hsel
          omega

theorem bvAccess_bvUnsetOneRange {bs : List Bool} {j₁ j₂ i : ℕ} :
    bvAccess (bvUnsetOneRange bs j₁ j₂) i =
      if bvSelect1 bs j₁ ≤ i ∧ i ≤ bvSelect1 bs j₂ then false else bvAccess bs i := by
  unfold bvUnsetOneRange
  rcases eq_or_ne i 0 with rfl | hi0
  · simp [bvAccess]
  · rcases le_or_gt i bs.length with hle | hgt
    · rw [bvAccess_eq_getElem (by omega) (by simp; omega),
        bvAccess_eq_getElem (by omega) hle]
      simp only [List.getElem_mapIdx]
      have hsub : i - 1 + 1 = i := by omega
      simp [hsub]
    · rw [bvAccess_of_gt (by simp; omega), bvAccess_of_gt hgt]
      simp

theorem bvLength_bvUnsetOneRange (bs : List Bool) (j₁ j₂ : ℕ) :
    (bvUnsetOneRange bs j₁ j₂).length = bs.length := by
  simp [bvUnsetOneRange]

theorem bvLength_bvUnsetLoop (bs : List Bool) (r d : ℕ) :
    (bvUnsetLoop bs r d).length = bs.length := by
  induction d generalizing bs with
  | zero => rfl
  | succ d ih => simp [bvUnsetLoop, ih, bvLength_bvUpdate]

theorem bvOneCount_bvUnsetLoop {bs : List Bool} {r d : ℕ}
    (hd : r + d ≤ bvOneCount bs) :
    bvOneCount (bvUnsetLoop bs r d) = bvOneCount bs - d := by
  induction d generalizing bs with
  | zero => simp [bvUnsetLoop]
  | succ d ih =>
    simp only [bvUnsetLoop]
    set p := bvSelect1 bs (r + 1)
    have hp := bvSelect1_bounds (by omega : 1 ≤ r + 1) (by omega : r + 1 ≤ bvOneCount bs)
    have hbit := bvAccess_bvSelect1 (by omega : 1 ≤ r + 1) (by omega : r + 1 ≤ bvOneCount bs)
    have hcnt : bvOneCount (bvUpdate bs p false) = bvOneCount bs - 1 :=
      bvOneCount_bvUpdate_false hp.1 hp.2 hbit
    have hd' : r + d ≤ bvOneCount (bvUpdate bs p false) := by omega
    rw [ih hd', hcnt]
    omega

theorem bvSelect1_bvUnsetLoop {bs : List Bool} {r d j : ℕ}
    (hd : r + d ≤ bvOneCount bs) (hj1 : 1 ≤ j) (hj2 : j ≤ bvOneCount bs - d) :
    bvSelect1 (bvUnsetLoop bs r d) j =
      if j ≤ r then bvSelect1 bs j else bvSelect1 bs (j + d) := by
  induction d generalizing bs with
  | zero => simp [bvUnsetLoop]
  | succ d ih =>
    simp only [bvUnsetLoop]
    set p := bvSelect1 bs (r + 1)
    have hp := bvSelect1_bounds (by omega : 1 ≤ r + 1) (by omega : r + 1 ≤ bvOneCount bs)
    have hbit := bvAccess_bvSelect1 (by omega : 1 ≤ r + 1) (by omega : r + 1 ≤ bvOneCount bs)
    set bs' := bvUpdate bs p false
    have hcnt : bvOneCount bs' = bvOneCount bs - 1 := bvOneCount_bvUpdate_false hp.1 hp.2 hbit
    have hd' : r + d ≤ bvOneCount bs' := by omega
    have hj2' : j ≤ bvOneCount bs' - d := by omega
    rw [ih hd' hj2']
    by_cases hle : j ≤ r
    · simp only [hle, ↓reduceIte]
      have hlt : j < r + 1 := by omega
      rw [bvSelect1_unset_kth (by omega) (by omega) hj1 (by omega)]
      simp only [hlt, ↓reduceIte]
    · simp only [hle, ↓reduceIte]
      have hnot : ¬ j + d < r + 1 := by omega
      rw [bvSelect1_unset_kth (by omega) (by omega) (by omega) (by omega)]
      simp only [hnot, ↓reduceIte, Nat.add_assoc]

theorem bvAccess_bvUnsetLoop {bs : List Bool} {r d i : ℕ}
    (hd : r + d ≤ bvOneCount bs) :
    bvAccess (bvUnsetLoop bs r d) i =
      if d = 0 then bvAccess bs i
      else if bvSelect1 bs (r + 1) ≤ i ∧ i ≤ bvSelect1 bs (r + d) then false
      else bvAccess bs i := by
  induction d generalizing bs with
  | zero => simp [bvUnsetLoop]
  | succ d ih =>
    simp only [bvUnsetLoop]
    set p := bvSelect1 bs (r + 1)
    have hp : 1 ≤ p ∧ p ≤ bs.length := bvSelect1_bounds (by omega) (by omega)
    have hbit : bvAccess bs p = true := bvAccess_bvSelect1 (by omega) (by omega)
    set bs' := bvUpdate bs p false
    have hcnt : bvOneCount bs' = bvOneCount bs - 1 := bvOneCount_bvUpdate_false hp.1 hp.2 hbit
    rw [ih (by omega : r + d ≤ bvOneCount bs')]
    cases d with
    | zero =>
      simp only [↓reduceIte, Nat.succ_ne_zero, Nat.zero_add]
      by_cases hip : i = p
      · subst hip
        rw [bvAccess_bvUpdate_self hp.1 hp.2]
        split_ifs <;> first | rfl | omega
      · rw [bvAccess_bvUpdate_ne hip]
        split_ifs <;> first | rfl | omega
    | succ d' =>
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      have hsel1 : bvSelect1 bs' (r + 1) = bvSelect1 bs (r + 2) := by
        rw [bvSelect1_unset_kth (by omega) (by omega) (by omega) (by omega)]
        simp
      have hsel2 : bvSelect1 bs' (r + (d' + 1)) = bvSelect1 bs (r + (d' + 1 + 1)) := by
        rw [bvSelect1_unset_kth (by omega) (by omega) (by omega) (by omega)]
        have hnot : ¬ r + (d' + 1) < r + 1 := by omega
        simp only [hnot, ↓reduceIte, Nat.add_assoc]
      rw [hsel1, hsel2]
      have hlt12 : p < bvSelect1 bs (r + 2) :=
        bvSelect1_strictMono (by omega) (by omega) (by omega)
      have hle2 : bvSelect1 bs (r + 2) ≤ bvSelect1 bs (r + (d' + 1 + 1)) :=
        bvSelect1_mono (by omega) (by omega) (by omega)
      by_cases hip : i = p
      · subst hip
        rw [bvAccess_bvUpdate_self hp.1 hp.2]
        split_ifs <;> first | rfl | omega
      · rw [bvAccess_bvUpdate_ne hip]
        split_ifs with hmid houter houter2
        · rfl
        · omega
        · by_contra htrue
          have hbi : bvAccess bs i = true := by cases h : bvAccess bs i <;> simp_all
          have hr1 : bvRank1 bs p ≤ bvRank1 bs (i - 1) := bvRank1_mono (by omega)
          have hr2 : bvRank1 bs i ≤ bvRank1 bs (bvSelect1 bs (r + 2) - 1) :=
            bvRank1_mono (by omega)
          rw [bvRank1_bvSelect1 (by omega) (by omega)] at hr1
          rw [bvRank1_bvSelect1_pred (by omega) (by omega)] at hr2
          have hstep := bvRank1_eq_bvRank1_pred_add_access bs i
          rw [hbi] at hstep
          simp only [↓reduceIte] at hstep
          omega
        · rfl

/-- Exact semantic identity between `bvUnsetLoop` and `bvUnsetOneRange` when `d ≥ 1`. -/
theorem bvUnsetLoop_eq_bvUnsetOneRange {bs : List Bool} {r d : ℕ}
    (hd1 : 1 ≤ d) (hd2 : r + d ≤ bvOneCount bs) :
    bvUnsetLoop bs r d = bvUnsetOneRange bs (r + 1) (r + d) := by
  apply List.ext_getElem
  · rw [bvLength_bvUnsetLoop, bvLength_bvUnsetOneRange]
  · intro idx h1 h2
    have h1' : idx + 1 ≤ (bvUnsetLoop bs r d).length := by omega
    have h2' : idx + 1 ≤ (bvUnsetOneRange bs (r + 1) (r + d)).length := by omega
    have ha1 := bvAccess_eq_getElem (by omega : 1 ≤ idx + 1) h1'
    have ha2 := bvAccess_eq_getElem (by omega : 1 ≤ idx + 1) h2'
    simp only [Nat.add_sub_cancel] at ha1 ha2
    have hd0 : d ≠ 0 := by omega
    rw [← ha1, ← ha2, bvAccess_bvUnsetLoop hd2]
    simp only [hd0, ↓reduceIte, bvAccess_bvUnsetOneRange]

end Papers.arxiv_2308_11734
