module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debasish Pattanayak, Andrzej Pelc,
   "Deterministic Treasure Hunt and Rendezvous in Arbitrary Connected Graphs", arXiv:2310.01136,
   https://arxiv.org/abs/2310.01136. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Bits
public import Mathlib.Data.Nat.Log
import CslibFrontier.Foundations.Data.Nat.BinarySize
import CslibFrontier.Foundations.Data.Nat.Bits
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rendezvous Tape Encoding and Quadratic Bit Schedule

Self-contained binary tape encoding `Trans(ℓ)` / `Tape(ℓ)` and quadratic round-allocation
schedule `a_i = 3 i²` used by Algorithm `URV` in Section 3 (`main.tex:422-448, 458-485`) of
Pattanayak and Pelc, *Deterministic Treasure Hunt and Rendezvous in Arbitrary Connected Graphs*
(`arXiv:2310.01136`).

## Main definitions

- `Papers.arxiv_2310_01136.manchester`: Balanced Manchester encoding `false ↦ [false, true]`,
  `true ↦ [true, false]`.
- `Papers.arxiv_2310_01136.trans`: Self-synchronizing binary segment `Trans(ℓ)` of length
  `2 |bits(ℓ)| + 12 = O(log ℓ)`.
- `Papers.arxiv_2310_01136.tape`: Infinite periodic binary sequence `Tape(ℓ) = Trans(ℓ)^ω`.
- `Papers.arxiv_2310_01136.bitDur`, `cumDur`: Quadratic bit duration `a_i = 3 i²` and
  cumulative round count `∑_{j=1}^n 3 j² = n(n + 1)(2n + 1) / 2`.

## Main results

- `Papers.arxiv_2310_01136.trans_length_le_log`: For `1 ≤ ℓ ≤ L` and `2 ≤ L`,
  `(trans ℓ).length ≤ 16 * Nat.log 2 L`.
- `Papers.arxiv_2310_01136.tape_not_dominated`: For any distinct positive labels `ℓ₁ ≠ ℓ₂`
  and any offset `s`, `Trans(ℓ₂)` is not bitwise dominated by `Tape(ℓ₁)` shifted by `s`.
- `Papers.arxiv_2310_01136.cumDur_eq`: Exact closed form `cumDur n = n(n + 1)(2n + 1) / 2`.
-/

public section

namespace Papers.arxiv_2310_01136

/-! ### Balanced Manchester encoding and self-synchronizing tape `Trans(ℓ)` -/

/-- Balanced Manchester encoding mapping `b ↦ [b, !b]`. -/
public def manchester : List Bool → List Bool
  | [] => []
  | b :: bs => b :: (!b) :: manchester bs

@[simp]
public theorem manchester_length (bs : List Bool) : (manchester bs).length = 2 * bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [manchester, List.length_cons, ih]
    omega

private theorem manchester_getElem_even (bs : List Bool) {k : ℕ} (hk : k < bs.length) :
    (manchester bs)[2 * k]'(by rw [manchester_length]; omega) = bs[k] := by
  induction bs generalizing k with
  | nil => simp at hk
  | cons b bs ih =>
    cases k with
    | zero => simp [manchester]
    | succ k' =>
      have hk' : k' < bs.length := by simp at hk; omega
      have hidx : 2 * (k' + 1) = (2 * k') + 2 := by omega
      simp only [manchester, hidx, List.getElem_cons_succ, ih hk']

private theorem manchester_getElem_odd (bs : List Bool) {k : ℕ} (hk : k < bs.length) :
    (manchester bs)[2 * k + 1]'(by rw [manchester_length]; omega) = !bs[k] := by
  induction bs generalizing k with
  | nil => simp at hk
  | cons b bs ih =>
    cases k with
    | zero => simp [manchester]
    | succ k' =>
      have hk' : k' < bs.length := by simp at hk; omega
      have hidx : 2 * (k' + 1) + 1 = (2 * k' + 1) + 2 := by omega
      simp only [manchester, hidx, List.getElem_cons_succ, ih hk']

private theorem manchester_no_three_true (bs : List Bool) {i : ℕ}
    (hi : i + 2 < (manchester bs).length) :
    ¬ ((manchester bs)[i]'(by omega) = true ∧
      (manchester bs)[i + 1]'(by omega) = true ∧
      (manchester bs)[i + 2]'(by omega) = true) := by
  rw [manchester_length] at hi
  rintro ⟨h0, h1, h2⟩
  by_cases heven : i % 2 = 0
  · let k := i / 2
    have hik : i = 2 * k := by omega
    have hk : k < bs.length := by omega
    have e0 := manchester_getElem_even bs hk
    have e1 := manchester_getElem_odd bs hk
    have h0' : (manchester bs)[2 * k]'(by rw [manchester_length]; omega) = true := by
      simpa only [hik] using h0
    have h1' : (manchester bs)[2 * k + 1]'(by rw [manchester_length]; omega) = true := by
      simpa only [hik] using h1
    rw [e0] at h0'
    rw [e1, h0'] at h1'
    simp at h1'
  · let k := (i + 1) / 2
    have hik : i + 1 = 2 * k := by omega
    have hik2 : i + 2 = 2 * k + 1 := by omega
    have hk : k < bs.length := by omega
    have e1 := manchester_getElem_even bs hk
    have e2 := manchester_getElem_odd bs hk
    have h1' : (manchester bs)[2 * k]'(by rw [manchester_length]; omega) = true := by
      simpa only [hik] using h1
    have h2' : (manchester bs)[2 * k + 1]'(by rw [manchester_length]; omega) = true := by
      simpa only [hik2] using h2
    rw [e1] at h1'
    rw [e2, h1'] at h2'
    simp at h2'

/-- Self-synchronizing finite binary segment `Trans(ℓ)` of length `2 * ℓ.bits.length + 12`:
header `[0, 0, 1, 1, 1, 1, 0]`, Manchester-encoded binary representation of `ℓ`, and trailer
`[0, 1, 1, 1, 0]`. -/
public def trans (ℓ : ℕ) : List Bool :=
  [false, false, true, true, true, true, false] ++
    manchester ℓ.bits ++ [false, true, true, true, false]

public theorem trans_length (ℓ : ℕ) : (trans ℓ).length = 2 * ℓ.bits.length + 12 := by
  unfold trans
  simp only [List.length_append, List.length_cons, List.length_nil, manchester_length]
  omega

public theorem trans_length_pos (ℓ : ℕ) : 0 < (trans ℓ).length := by
  rw [trans_length]
  omega

private theorem bits_length_eq_size (n : ℕ) : n.bits.length = n.size := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h0 : n = 0
    · subst h0; simp
    · have hpos : 0 < n := Nat.pos_of_ne_zero h0
      have hdiv : n / 2 < n := Nat.div_lt_self hpos (by omega)
      have hbits : n.bits = decide (n % 2 = 1) :: (n / 2).bits := by
        have hb := Nat.bits_append_bit (n / 2) (decide (n % 2 = 1)) fun h ↦ by
          have hmod : n % 2 = 0 ∨ n % 2 = 1 := by omega
          rcases hmod with hm | hm
          · omega
          · simp [hm]
        have hbit : Nat.bit (decide (n % 2 = 1)) (n / 2) = n := by
          unfold Nat.bit
          have hmod : n % 2 = 0 ∨ n % 2 = 1 := by omega
          rcases hmod with hm | hm <;> simp [hm] <;> omega
        rw [hbit] at hb
        exact hb
      rw [hbits, List.length_cons, ih (n / 2) hdiv, Nat.size_div_two_add_one h0]

public theorem one_le_bits_length {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : 1 ≤ ℓ.bits.length := by
  have hne : ℓ.bits ≠ [] := mt Nat.bits_eq_nil_iff.1 (by omega)
  exact List.length_pos_of_ne_nil hne

public theorem trans_length_ge_14 {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : 14 ≤ (trans ℓ).length := by
  rw [trans_length]
  have := one_le_bits_length hℓ
  omega

/-- Segment length bound (`main.tex:423, 447`): for `ℓ ≤ L` and `2 ≤ L`,
`(trans ℓ).length ≤ 16 * Nat.log 2 L`. -/
public theorem trans_length_le_log {ℓ L : ℕ} (hℓL : ℓ ≤ L) (hL : 2 ≤ L) :
    (trans ℓ).length ≤ 16 * Nat.log 2 L := by
  rw [trans_length, bits_length_eq_size]
  have hsz : ℓ.size ≤ L.size := Nat.size_le_size hℓL
  have hlog : L.size ≤ Nat.log 2 L + 1 := Nat.size_le_log_two_add_one L
  have hlog1 : 1 ≤ Nat.log 2 L := by
    have := Nat.log_mono_right (b := 2) hL
    have h2 : Nat.log 2 2 = 1 := by decide
    omega
  omega

/-- Infinite periodic tape `Tape(ℓ) = Trans(ℓ)^ω` (0-indexed). -/
public def tape (ℓ n : ℕ) : Bool :=
  (trans ℓ)[n % (trans ℓ).length]'(Nat.mod_lt n (trans_length_pos ℓ))

public theorem tape_eq_getElem (ℓ n : ℕ) :
    tape ℓ n = (trans ℓ)[n % (trans ℓ).length]'(Nat.mod_lt n (trans_length_pos ℓ)) := by rfl

public theorem tape_eq_trans_getElem {ℓ i : ℕ} (hi : i < (trans ℓ).length) :
    tape ℓ i = (trans ℓ)[i]'hi := by
  unfold tape
  simp only [Nat.mod_eq_of_lt hi]

public theorem tape_periodic (ℓ k r : ℕ) :
    tape ℓ (k * (trans ℓ).length + r) = tape ℓ r := by
  unfold tape
  congr 1
  rw [Nat.mul_add_mod_self_right]

private theorem trans_getElem_header (ℓ : ℕ) {i : ℕ} (hi : i < 7) :
    (trans ℓ)[i]'(by rw [trans_length]; omega) =
      ([false, false, true, true, true, true, false] : List Bool)[i]'hi := by
  simp only [trans, List.append_assoc]
  exact List.getElem_append_left hi

private theorem trans_getElem_body (ℓ : ℕ) {i : ℕ} (hi1 : 7 ≤ i)
    (hi2 : i < 7 + 2 * ℓ.bits.length) :
    (trans ℓ)[i]'(by rw [trans_length]; omega) =
      (manchester ℓ.bits)[i - 7]'(by rw [manchester_length]; omega) := by
  have hleft : i < ([false, false, true, true, true, true, false] ++ manchester ℓ.bits).length := by
    simp only [List.length_append, List.length_cons, List.length_nil, manchester_length]
    omega
  simp only [trans, List.getElem_append_left hleft]
  rw [List.getElem_append_right (by simp; omega)]
  simp

private theorem trans_getElem_trailer (ℓ : ℕ) {i : ℕ}
    (hi1 : 7 + 2 * ℓ.bits.length ≤ i) (hi2 : i < (trans ℓ).length) :
    (trans ℓ)[i]'hi2 =
      ([false, true, true, true, false] : List Bool)[i - (7 + 2 * ℓ.bits.length)]'(by
        simp only [List.length_cons, List.length_nil]; rw [trans_length] at hi2; omega) := by
  have hge : ([false, false, true, true, true, true, false] ++ manchester ℓ.bits).length ≤ i := by
    simp only [List.length_append, List.length_cons, List.length_nil, manchester_length]
    omega
  simp only [trans, List.getElem_append_right hge, List.length_append, List.length_cons,
    List.length_nil, manchester_length]

/-- Key synchronization lemma: four consecutive `true` bits in `Tape(ℓ)` can start ONLY at
residue `2 (mod |Trans(ℓ)|)`. -/
private theorem tape_four_ones_mod {ℓ p : ℕ} (hℓ : 1 ≤ ℓ)
    (h0 : tape ℓ p = true) (h1 : tape ℓ (p + 1) = true)
    (h2 : tape ℓ (p + 2) = true) (h3 : tape ℓ (p + 3) = true) :
    p % (trans ℓ).length = 2 := by
  let L := (trans ℓ).length
  let t := ℓ.bits.length
  have hL : L = 2 * t + 12 := trans_length ℓ
  have ht : 1 ≤ t := one_le_bits_length hℓ
  let r := p % L
  have hrlt : r < L := Nat.mod_lt p (by omega)
  have hmod : ∀ d, tape ℓ (p + d) = tape ℓ (r + d) := by
    intro d
    rw [tape_eq_getElem, tape_eq_getElem]
    congr 1
    exact (Nat.mod_add_mod p L d).symm
  have hf : ∀ d ≤ 3, (hdlt : r + d < L) → (trans ℓ)[r + d]'hdlt = true := by
    intro d hd hdlt
    rw [← tape_eq_trans_getElem hdlt, ← hmod d]
    have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · simpa using h0
    · exact h1
    · exact h2
    · exact h3
  have hfalse : ∀ d ≤ 3, (hdlt : r + d < L) → (trans ℓ)[r + d]'hdlt = false → False := by
    intro d hd hdlt hval
    rw [hf d hd hdlt] at hval
    simp at hval
  by_cases h01 : r ≤ 1
  · exfalso
    refine hfalse 0 (by omega) (by omega) ?_
    rw [trans_getElem_header ℓ (by omega)]
    have : r + 0 = 0 ∨ r + 0 = 1 := by omega
    rcases this with h | h <;> simp [h]
  · by_cases h2eq : r = 2
    · exact h2eq
    · by_cases h36 : r ≤ 6
      · exfalso
        refine hfalse (6 - r) (by omega) (by omega) ?_
        have hsum : r + (6 - r) = 6 := by omega
        rw [trans_getElem_header ℓ (by omega)]
        simp [hsum]
      · by_cases hbody : r + 2 < 7 + 2 * t
        · exfalso
          have b0 := hf 0 (by omega) (by omega)
          have b1 := hf 1 (by omega) (by omega)
          have b2 := hf 2 (by omega) (by omega)
          rw [trans_getElem_body ℓ (by omega) (by omega)] at b0
          rw [trans_getElem_body ℓ (by omega) (by omega)] at b1
          rw [trans_getElem_body ℓ (by omega) (by omega)] at b2
          have hno := manchester_no_three_true ℓ.bits (i := r - 7)
            (by rw [manchester_length]; omega)
          exact hno ⟨by simpa only [Nat.add_zero] using b0,
            by simpa only [show r + 1 - 7 = r - 7 + 1 by omega] using b1,
            by simpa only [show r + 2 - 7 = r - 7 + 2 by omega] using b2⟩
        · by_cases htrail0 : r ≤ 7 + 2 * t
          · exfalso
            refine hfalse (7 + 2 * t - r) (by omega) (by omega) ?_
            rw [trans_getElem_trailer ℓ (by omega) (by omega)]
            have hsub : r + (7 + 2 * t - r) - (7 + 2 * ℓ.bits.length) = 0 := by omega
            simp [hsub]
          · exfalso
            refine hfalse (L - 1 - r) (by omega) (by omega) ?_
            rw [trans_getElem_trailer ℓ (by omega) (by omega)]
            have hsub : r + (L - 1 - r) - (7 + 2 * ℓ.bits.length) = 4 := by omega
            simp [hsub]

/-- **No-Domination Theorem**: For any distinct positive labels `ℓ₁ ≠ ℓ₂` and any tape offset `s`,
there exists a `true` bit position `r` in `Trans(ℓ₂)` where `Tape(ℓ₁)` at `s + r` is `false`. -/
public theorem tape_not_dominated {ℓ₁ ℓ₂ : ℕ} (h₁ : 1 ≤ ℓ₁) (h₂ : 1 ≤ ℓ₂) (hne : ℓ₁ ≠ ℓ₂)
    (s : ℕ) :
    ∃ r, ∃ hr : r < (trans ℓ₂).length, (trans ℓ₂)[r]'hr = true ∧ tape ℓ₁ (s + r) = false := by
  by_contra hall
  push Not at hall
  have hdom : ∀ r (hr : r < (trans ℓ₂).length),
      (trans ℓ₂)[r]'hr = true → tape ℓ₁ (s + r) = true := by
    intro r hr htr
    have hnf := hall r hr htr
    cases h : tape ℓ₁ (s + r) with
    | true => rfl
    | false => exact absurd h hnf
  let L₁ := (trans ℓ₁).length
  let L₂ := (trans ℓ₂).length
  let t₁ := ℓ₁.bits.length
  let t₂ := ℓ₂.bits.length
  have hL₁ : L₁ = 2 * t₁ + 12 := trans_length ℓ₁
  have hL₂ : L₂ = 2 * t₂ + 12 := trans_length ℓ₂
  have ht₁ : 1 ≤ t₁ := one_le_bits_length h₁
  have ht₂ : 1 ≤ t₂ := one_le_bits_length h₂
  -- Claim 1: Alignment `s % L₁ = 0` from the `1111` header at positions `2, 3, 4, 5`
  have hs2 : (s + 2) % L₁ = 2 := by
    refine tape_four_ones_mod h₁ ?_ ?_ ?_ ?_
    · exact hdom 2 (by omega) (by rw [trans_getElem_header ℓ₂ (by omega)]; rfl)
    · simpa only [Nat.add_assoc] using
        hdom 3 (by omega) (by rw [trans_getElem_header ℓ₂ (by omega)]; rfl)
    · simpa only [Nat.add_assoc] using
        hdom 4 (by omega) (by rw [trans_getElem_header ℓ₂ (by omega)]; rfl)
    · simpa only [Nat.add_assoc] using
        hdom 5 (by omega) (by rw [trans_getElem_header ℓ₂ (by omega)]; rfl)
  have hs0 : s % L₁ = 0 := by
    have hlt : s % L₁ < L₁ := Nat.mod_lt s (by omega)
    have hmod : (s % L₁ + 2) % L₁ = 2 := by
      rw [Nat.mod_add_mod]
      exact hs2
    by_cases hsmall : s % L₁ + 2 < L₁
    · rw [Nat.mod_eq_of_lt hsmall] at hmod; omega
    · have hsub : (s % L₁ + 2) % L₁ = s % L₁ + 2 - L₁ := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
  have htape_eq : ∀ r, tape ℓ₁ (s + r) = tape ℓ₁ r := by
    intro r
    rw [tape_eq_getElem, tape_eq_getElem]
    congr 1
    change (s + r) % L₁ = r % L₁
    rw [Nat.add_mod, hs0, zero_add, Nat.mod_mod]
  -- Claim 2: `¬ L₂ < L₁` using the `111` trailer of `trans ℓ₂`
  have hnot_lt : ¬ L₂ < L₁ := by
    intro hlt
    have hle2 : L₂ ≤ L₁ - 2 := by omega
    have h3 : ∀ d (hd : d ≤ 2),
        (trans ℓ₁)[L₂ - 4 + d]'(by change L₂ - 4 + d < L₁; omega) = true := by
      intro d hd
      have hu : (trans ℓ₂)[L₂ - 4 + d]'(by omega) = true := by
        rw [trans_getElem_trailer ℓ₂ (by omega) (by omega)]
        have hidx : L₂ - 4 + d - (7 + 2 * ℓ₂.bits.length) = d + 1 := by omega
        simp only [hidx]
        have : d = 0 ∨ d = 1 ∨ d = 2 := by omega
        rcases this with rfl | rfl | rfl <;> rfl
      have hw := hdom (L₂ - 4 + d) (by omega) hu
      rw [htape_eq, tape_eq_trans_getElem (by omega)] at hw
      exact hw
    by_cases heq2 : L₂ = L₁ - 2
    · have h1 := h3 1 (by omega)
      rw [trans_getElem_trailer ℓ₁ (by omega) (by omega)] at h1
      have hidx : L₂ - 4 + 1 - (7 + 2 * ℓ₁.bits.length) = 0 := by omega
      simp only [hidx] at h1
      simp at h1
    · have hle4 : L₂ ≤ L₁ - 4 := by omega
      have h0 := h3 0 (by omega)
      have h1 := h3 1 (by omega)
      have h2 := h3 2 (by omega)
      rw [trans_getElem_body ℓ₁ (by omega) (by omega)] at h0 h1 h2
      have hno := manchester_no_three_true ℓ₁.bits (i := L₂ - 4 - 7)
        (by rw [manchester_length]; omega)
      exact hno ⟨by simpa only [Nat.add_zero] using h0,
        by simpa only [show L₂ - 4 + 1 - 7 = L₂ - 4 - 7 + 1 by omega] using h1,
        by simpa only [show L₂ - 4 + 2 - 7 = L₂ - 4 - 7 + 2 by omega] using h2⟩
  -- Claim 3: `¬ L₁ < L₂` using the `00` wrap-around boundary `(L₁ - 1, L₁)` of `tape ℓ₁`
  have hnot_gt : ¬ L₁ < L₂ := by
    intro hgt
    have hz1 : tape ℓ₁ (L₁ - 1) = false := by
      rw [tape_eq_trans_getElem (by omega), trans_getElem_trailer ℓ₁ (by omega) (by omega)]
      have hidx : L₁ - 1 - (7 + 2 * ℓ₁.bits.length) = 4 := by omega
      simp only [hidx]
      rfl
    have hz2 : tape ℓ₁ L₁ = false := by
      rw [tape_eq_getElem]
      have hmod : L₁ % (trans ℓ₁).length = 0 := Nat.mod_self L₁
      simp only [hmod]
      rw [trans_getElem_header ℓ₁ (by omega)]
      rfl
    by_cases heq2 : L₂ = L₁ + 2
    · have hu : (trans ℓ₂)[L₁ - 1]'(by omega) = true := by
        rw [trans_getElem_trailer ℓ₂ (by omega) (by omega)]
        have hidx : L₁ - 1 - (7 + 2 * ℓ₂.bits.length) = 2 := by omega
        simp only [hidx]
        rfl
      have hw := hdom (L₁ - 1) (by omega) hu
      rw [htape_eq, hz1] at hw
      simp at hw
    · by_cases heq4 : L₂ = L₁ + 4
      · have hu : (trans ℓ₂)[L₁]'(by omega) = true := by
          rw [trans_getElem_trailer ℓ₂ (by omega) (by omega)]
          have hidx : L₁ - (7 + 2 * ℓ₂.bits.length) = 1 := by omega
          simp only [hidx]
          rfl
        have hw := hdom L₁ (by omega) hu
        rw [htape_eq, hz2] at hw
        simp at hw
      · have hge6 : L₁ + 6 ≤ L₂ := by omega
        let k := t₁ + 2
        have hk : k < t₂ := by omega
        have hb1 : (trans ℓ₂)[L₁ - 1]'(by omega) = ℓ₂.bits[k]'hk := by
          rw [trans_getElem_body ℓ₂ (by omega) (by omega)]
          have hsub : L₁ - 1 - 7 = 2 * k := by omega
          simpa only [hsub] using manchester_getElem_even ℓ₂.bits hk
        have hb2 : (trans ℓ₂)[L₁]'(by omega) = !ℓ₂.bits[k]'hk := by
          rw [trans_getElem_body ℓ₂ (by omega) (by omega)]
          have hsub : L₁ - 7 = 2 * k + 1 := by omega
          simpa only [hsub] using manchester_getElem_odd ℓ₂.bits hk
        cases hbit : ℓ₂.bits[k]'hk with
        | true =>
          rw [hbit] at hb1
          have hw := hdom (L₁ - 1) (by omega) hb1
          rw [htape_eq, hz1] at hw; simp at hw
        | false =>
          rw [hbit] at hb2
          have hw := hdom L₁ (by omega) hb2
          rw [htape_eq, hz2] at hw; simp at hw
  -- Claim 4: `L₁ = L₂`, hence `ℓ₁.bits = ℓ₂.bits`, hence `ℓ₁ = ℓ₂`
  have hLeq : L₁ = L₂ := by omega
  have hteq : t₁ = t₂ := by omega
  have hbits_eq : ℓ₁.bits = ℓ₂.bits := by
    refine List.ext_getElem hteq fun k hk₁ hk₂ ↦ ?_
    have heven₁ : (trans ℓ₁)[7 + 2 * k]'(by omega) = ℓ₁.bits[k]'hk₁ := by
      rw [trans_getElem_body ℓ₁ (by omega) (by omega)]
      simpa only [Nat.add_sub_cancel_left] using manchester_getElem_even ℓ₁.bits hk₁
    have hodd₁ : (trans ℓ₁)[7 + 2 * k + 1]'(by omega) = !ℓ₁.bits[k]'hk₁ := by
      rw [trans_getElem_body ℓ₁ (by omega) (by omega)]
      have hsub : 7 + 2 * k + 1 - 7 = 2 * k + 1 := by omega
      simpa only [hsub] using manchester_getElem_odd ℓ₁.bits hk₁
    have heven₂ : (trans ℓ₂)[7 + 2 * k]'(by omega) = ℓ₂.bits[k]'hk₂ := by
      rw [trans_getElem_body ℓ₂ (by omega) (by omega)]
      simpa only [Nat.add_sub_cancel_left] using manchester_getElem_even ℓ₂.bits hk₂
    have hodd₂ : (trans ℓ₂)[7 + 2 * k + 1]'(by omega) = !ℓ₂.bits[k]'hk₂ := by
      rw [trans_getElem_body ℓ₂ (by omega) (by omega)]
      have hsub : 7 + 2 * k + 1 - 7 = 2 * k + 1 := by omega
      simpa only [hsub] using manchester_getElem_odd ℓ₂.bits hk₂
    cases h2k : ℓ₂.bits[k]'hk₂ with
    | true =>
      rw [h2k] at heven₂
      have hw := hdom (7 + 2 * k) (by omega) heven₂
      rw [htape_eq, tape_eq_trans_getElem (by omega), heven₁] at hw
      exact hw
    | false =>
      rw [h2k] at hodd₂
      have hw := hdom (7 + 2 * k + 1) (by omega) hodd₂
      rw [htape_eq, tape_eq_trans_getElem (by omega), hodd₁] at hw
      cases h1k : ℓ₁.bits[k]'hk₁ with
      | false => rfl
      | true => rw [h1k] at hw; simp at hw
  have hEq : ℓ₁ = ℓ₂ := by
    rw [← Nat.foldr_bit_bits ℓ₁, ← Nat.foldr_bit_bits ℓ₂, hbits_eq]
  exact hne hEq

/-! ### Quadratic round allocation `a_i = 3 i²` and cumulative sums -/

/-- Duration `a_i = 3 i²` allocated to the `i`-th bit (1-indexed) of the tape (`main.tex:432`). -/
public def bitDur (i : ℕ) : ℕ :=
  3 * i ^ 2

@[simp]
public theorem bitDur_eq (i : ℕ) : bitDur i = 3 * i ^ 2 := by rfl

/-- Cumulative rounds `∑_{j=1}^n a_j = ∑_{j=1}^n 3 j²` spent on the first `n` bits
(`main.tex:448, 483`). -/
public def cumDur (n : ℕ) : ℕ :=
  ∑ j ∈ Finset.range n, bitDur (j + 1)

@[simp]
public theorem cumDur_zero : cumDur 0 = 0 := by
  unfold cumDur; simp

public theorem cumDur_succ (n : ℕ) : cumDur (n + 1) = cumDur n + 3 * (n + 1) ^ 2 := by
  unfold cumDur
  rw [Finset.sum_range_succ, bitDur_eq]

public theorem two_mul_cumDur (n : ℕ) : 2 * cumDur n = n * (n + 1) * (2 * n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [cumDur_succ]
    linarith [ih]

/-- Exact closed-form formula (`main.tex:448, 483`):
`∑_{j=1}^n 3 j² = n(n + 1)(2n + 1) / 2`. -/
public theorem cumDur_eq (n : ℕ) : cumDur n = n * (n + 1) * (2 * n + 1) / 2 := by
  have h := two_mul_cumDur n
  omega

/-- Cubic upper bound: `cumDur n ≤ 3 * n ^ 3` for all `n`. -/
public theorem cumDur_le_cube (n : ℕ) : cumDur n ≤ 3 * n ^ 3 := by
  have h := two_mul_cumDur n
  cases n with
  | zero => simp
  | succ m =>
    have hring : (m + 1) * (m + 1 + 1) * (2 * (m + 1) + 1) + (4 * m ^ 3 + 9 * m ^ 2 + 5 * m) =
        6 * (m + 1) ^ 3 := by ring
    omega

public theorem cumDur_strictMono : StrictMono cumDur := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  rw [cumDur_succ]
  have : 0 < 3 * (n + 1) ^ 2 := by positivity
  omega

public theorem cumDur_mono {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) : cumDur n₁ ≤ cumDur n₂ :=
  cumDur_strictMono.monotone h

end Papers.arxiv_2310_01136
