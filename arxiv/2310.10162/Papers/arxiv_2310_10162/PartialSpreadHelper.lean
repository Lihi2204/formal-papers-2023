module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandr Polujan, Enes Pasalic, Sadmir
   Kudin, Fengrong Zhang, "Bent functions satisfying the dual bent condition and permutations
   with the $(\mathcal{A}_m)$ property", arXiv:2310.10162, https://arxiv.org/abs/2310.10162.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_10162.PartialSpreadBase
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card

import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.IntervalCases

/-!
# Bitwise, RREF, Counter, and Tree Helpers for Partial-Spread Exclusion

Supporting `Nat`/`List`/`Bool` theorems for `Papers.arxiv_2310_10162.PartialSpreadBase`:
linear parity identities (`parity12`, `parity20`), row-reduction completeness (`insertRow`,
`backReduce`, `enumSolsFast`, `prepHyper`), bitmask counter upper bounds (`chkMax1`, `checkMax2`,
`checkMax8`), and `NatTree` membership (`sub3Tree`).
-/

public section

namespace Papers.arxiv_2310_10162

open Finset

/-! ### 1. General `Nat`, `allNat`, `forNat`, `List.foldl`, and Parity Helpers -/

lemma allNat_iff {n : ℕ} {f : ℕ → Bool} :
    allNat n f = true ↔ ∀ i, i < n → f i = true := by
  induction n with
  | zero => rw [allNat_zero]; simp
  | succ n ih =>
    simp only [allNat_succ, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨hn, hlt⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
      · exact hlt i h
      · exact hn
    · intro h
      exact ⟨h n (Nat.lt_succ_self n), fun i hi ↦ h i (Nat.lt_succ_of_lt hi)⟩

lemma forNat_inv {α : Type*} (n : ℕ) (f : ℕ → α → α) (P : α → Prop)
    (init : α) (h0 : P init) (hstep : ∀ k acc, k < n → P acc → P (f k acc)) :
    P (forNat n f init) := by
  induction n generalizing init with
  | zero => exact h0
  | succ n ih =>
    exact ih (f n init) (hstep n init (Nat.lt_succ_self n) h0)
      (fun k acc hk ↦ hstep k acc (Nat.lt_succ_of_lt hk))

lemma forNat_mono_mem {α : Type*} (n : ℕ) (f : ℕ → List α → List α)
    (hmono : ∀ k acc, k < n → ∀ x ∈ acc, x ∈ f k acc)
    (init : List α) : ∀ x ∈ init, x ∈ forNat n f init := by
  induction n generalizing init with
  | zero => intro x hx; exact hx
  | succ n ih =>
    intro x hx
    exact ih (fun k acc hk ↦ hmono k acc (Nat.lt_succ_of_lt hk))
      (f n init) x (hmono n init (Nat.lt_succ_self n) x hx)

lemma forNat_mem_of_step {α : Type*} (n : ℕ) (f : ℕ → List α → List α)
    (hmono : ∀ k acc, k < n → ∀ x ∈ acc, x ∈ f k acc)
    (k : ℕ) (hk : k < n) (y : α) (hy : ∀ acc, y ∈ f k acc)
    (init : List α) : y ∈ forNat n f init := by
  induction n generalizing init with
  | zero => omega
  | succ m ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | heq
    · exact ih (fun j acc hj ↦ hmono j acc (Nat.lt_succ_of_lt hj)) hlt (f m init)
    · subst heq
      exact forNat_mono_mem k f (fun j acc hj ↦ hmono j acc (Nat.lt_succ_of_lt hj))
        (f k init) y (hy init)

lemma forNat_testBit_of_step (n : ℕ) (f : ℕ → ℕ → ℕ) (c : ℕ)
    (hmono : ∀ k acc, k < n → acc.testBit c = true → (f k acc).testBit c = true)
    (k : ℕ) (hk : k < n) (hstep : ∀ acc, (f k acc).testBit c = true)
    (init : ℕ) : (forNat n f init).testBit c = true := by
  induction n generalizing init with
  | zero => omega
  | succ m ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | heq
    · exact ih (fun j acc hj ↦ hmono j acc (Nat.lt_succ_of_lt hj)) hlt (f m init)
    · subst heq
      exact forNat_inv k f (fun a ↦ a.testBit c = true) (f k init) (hstep init)
        (fun j acc hj ha ↦ hmono j acc (Nat.lt_succ_of_lt hj) ha)

lemma foldl_mono_mem {α β : Type*} (f : List α → β → List α) (xs : List β)
    (hmono : ∀ acc b, ∀ x ∈ acc, x ∈ f acc b) (init : List α) :
    ∀ x ∈ init, x ∈ xs.foldl f init := by
  induction xs generalizing init with
  | nil => intro x hx; exact hx
  | cons a rest ih =>
    intro x hx
    exact ih (f init a) x (hmono init a x hx)

lemma foldl_mem_of_step {α β : Type*} (f : List α → β → List α) (xs : List β)
    (hmono : ∀ acc b, ∀ x ∈ acc, x ∈ f acc b)
    (b₀ : β) (hb : b₀ ∈ xs) (y : α) (hy : ∀ acc, y ∈ f acc b₀)
    (init : List α) : y ∈ xs.foldl f init := by
  induction xs generalizing init with
  | nil => simp at hb
  | cons a rest ih =>
    rcases List.mem_cons.mp hb with rfl | hb'
    · exact foldl_mono_mem f rest hmono (f init b₀) y (hy init)
    · exact ih hb' (f init a)

lemma forNat_filter_range (n : ℕ) (P : ℕ → Bool) (init : List ℕ)
    (hinit : ∀ x ∈ init, n ≤ x) (hnodup : init.Nodup) :
    (forNat n (fun i acc ↦ if P i then acc else i :: acc) init).Nodup ∧
      ∀ x, x ∈ forNat n (fun i acc ↦ if P i then acc else i :: acc) init ↔
        (x ∈ init ∨ (x < n ∧ P x = false)) := by
  induction n generalizing init with
  | zero =>
    refine ⟨hnodup, fun x ↦ ⟨fun h ↦ Or.inl h, fun h ↦ ?_⟩⟩
    rcases h with h | ⟨hlt, _⟩
    · exact h
    · omega
  | succ m ih =>
    let step := if P m then init else m :: init
    have hstep_ge : ∀ x ∈ step, m ≤ x := by
      intro x hx
      dsimp only [step] at hx
      split_ifs at hx
      · exact Nat.le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self m) (hinit x hx))
      · rcases List.mem_cons.mp hx with rfl | hx'
        · exact le_rfl
        · exact Nat.le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self m) (hinit x hx'))
    have hstep_nd : step.Nodup := by
      dsimp only [step]
      split_ifs
      · exact hnodup
      · refine List.nodup_cons.mpr ⟨fun hn ↦ ?_, hnodup⟩
        have := hinit m hn
        omega
    obtain ⟨hnd, hmem⟩ := ih step hstep_ge hstep_nd
    refine ⟨hnd, fun x ↦ ?_⟩
    change x ∈ forNat m (fun i acc ↦ if P i then acc else i :: acc) step ↔ _
    rw [hmem x]
    dsimp only [step]
    split_ifs with hPm
    · constructor
      · rintro (hx | ⟨hxlt, hPx⟩)
        · exact Or.inl hx
        · exact Or.inr ⟨Nat.lt_succ_of_lt hxlt, hPx⟩
      · rintro (hx | ⟨hxlt, hPx⟩)
        · exact Or.inl hx
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hxlt with h | rfl
          · exact Or.inr ⟨h, hPx⟩
          · simp [hPm] at hPx
    · constructor
      · rintro (hx | ⟨hxlt, hPx⟩)
        · rcases List.mem_cons.mp hx with hx_eq | hx'
          · rw [hx_eq]; exact Or.inr ⟨Nat.lt_succ_self m, Bool.eq_false_iff.mpr hPm⟩
          · exact Or.inl hx'
        · exact Or.inr ⟨Nat.lt_succ_of_lt hxlt, hPx⟩
      · rintro (hx | ⟨hxlt, hPx⟩)
        · exact Or.inl (List.mem_cons_of_mem m hx)
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hxlt with h | rfl
          · exact Or.inr ⟨h, hPx⟩
          · exact Or.inl List.mem_cons_self

lemma testBit_lor_shiftLeft_one (m c i : ℕ) :
    (m ||| (1 <<< c)).testBit i = (m.testBit i || decide (i = c)) := by
  rw [Nat.testBit_lor, Nat.testBit_shiftLeft]
  by_cases hic : i = c
  · subst hic; simp [Nat.testBit_zero]
  · by_cases hlt : i < c
    · have hc : ¬(c ≤ i) := by omega
      simp [hic, hc]
    · have hc : c ≤ i := by omega
      have hpos : 0 < i - c := by omega
      have htb : (1 : ℕ).testBit (i - c) = false := by
        rw [Nat.testBit_eq_decide_div_mod_eq]
        have : 1 / 2 ^ (i - c) = 0 :=
          Nat.div_eq_of_lt (Nat.lt_of_lt_of_le (by omega) (Nat.pow_le_pow_right (by omega) hpos))
        simp [this]
      simp [hic, hc, htb]

lemma parity12_xor (a b : ℕ) : parity12 (a ^^^ b) = parity12 a ^^^ parity12 b := by
  simp only [parity12_def, Nat.shiftRight_xor_distrib, Nat.and_xor_distrib_right]
  ac_rfl

lemma parity20_xor (a b : ℕ) : parity20 (a ^^^ b) = parity20 a ^^^ parity20 b := by
  simp only [parity20_def, Nat.shiftRight_xor_distrib, Nat.and_xor_distrib_right]
  ac_rfl

lemma parity8_xor (a b : ℕ) : parity8 (a ^^^ b) = parity8 a ^^^ parity8 b := by
  simp only [parity8_def, Nat.shiftRight_xor_distrib, Nat.and_xor_distrib_right]
  ac_rfl

lemma parity5_xor (a b : ℕ) : parity5 (a ^^^ b) = parity5 a ^^^ parity5 b := by
  simp only [parity5_def, Nat.shiftRight_xor_distrib, Nat.and_xor_distrib_right]
  ac_rfl

lemma dot3_xor_right (a b c : ℕ) : dot3 a (b ^^^ c) = dot3 a b ^^^ dot3 a c := by
  simp only [dot3_def, Nat.and_xor_distrib_left, Nat.shiftRight_xor_distrib,
    Nat.and_xor_distrib_right]
  ac_rfl

lemma dot3_xor_left (a b c : ℕ) : dot3 (a ^^^ b) c = dot3 a c ^^^ dot3 b c := by
  simp only [dot3_def, Nat.and_xor_distrib_right, Nat.shiftRight_xor_distrib]
  ac_rfl

lemma parity12_zero : parity12 0 = 0 := rfl

lemma parity20_zero : parity20 0 = 0 := rfl

lemma parity12_one_shiftLeft {p : ℕ} (hp : p < 12) : parity12 (1 <<< p) = 1 := by
  have h : ∀ i : Fin 12, parity12 (1 <<< i.1) = 1 := by decide
  exact h ⟨p, hp⟩

lemma parity20_one_shiftLeft {p : ℕ} (hp : p < 20) : parity20 (1 <<< p) = 1 := by
  have h : ∀ i : Fin 20, parity20 (1 <<< i.1) = 1 := by decide
  exact h ⟨p, hp⟩

lemma parity12_lt_two (a : ℕ) : parity12 a < 2 := by
  rw [parity12_def, Nat.and_one_is_mod]; exact Nat.mod_lt _ (by omega)

lemma parity20_lt_two (a : ℕ) : parity20 a < 2 := by
  rw [parity20_def, Nat.and_one_is_mod]; exact Nat.mod_lt _ (by omega)

lemma and_one_shiftLeft_eq_ite (x p : ℕ) :
    x &&& (1 <<< p) = if x.testBit p then 1 <<< p else 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  split_ifs with hxp
  · by_cases hip : i = p
    · subst hip; simp [hxp, Nat.testBit_shiftLeft]
    · have : (1 <<< p).testBit i = false := by
        rw [Nat.testBit_shiftLeft]
        by_cases hle : p ≤ i
        · have hpos : 0 < i - p := by omega
          have h1 : 1 / 2 ^ (i - p) = 0 :=
            Nat.div_eq_of_lt (Nat.lt_of_lt_of_le (by omega) (Nat.pow_le_pow_right (by omega) hpos))
          simp [hle, Nat.testBit_eq_decide_div_mod_eq, h1]
        · simp [hle]
      simp [this]
  · by_cases hip : i = p
    · subst hip; simp [hxp]
    · have : (1 <<< p).testBit i = false := by
        rw [Nat.testBit_shiftLeft]
        by_cases hle : p ≤ i
        · have hpos : 0 < i - p := by omega
          have h1 : 1 / 2 ^ (i - p) = 0 :=
            Nat.div_eq_of_lt (Nat.lt_of_lt_of_le (by omega) (Nat.pow_le_pow_right (by omega) hpos))
          simp [hle, Nat.testBit_eq_decide_div_mod_eq, h1]
        · simp [hle]
      simp [this]

lemma parity12_and_one_shiftLeft {x p : ℕ} (hp : p < 12) :
    parity12 (x &&& (1 <<< p)) = if x.testBit p then 1 else 0 := by
  rw [and_one_shiftLeft_eq_ite]
  split_ifs
  · exact parity12_one_shiftLeft hp
  · rfl

lemma parity20_and_one_shiftLeft {x p : ℕ} (hp : p < 20) :
    parity20 (x &&& (1 <<< p)) = if x.testBit p then 1 else 0 := by
  rw [and_one_shiftLeft_eq_ite]
  split_ifs
  · exact parity20_one_shiftLeft hp
  · rfl

lemma and_fff_eq_self_of_lt {x : ℕ} (hx : x < 4096) (r : ℕ) :
    x &&& (r &&& 0xfff) = x &&& r := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and]
  by_cases hi : i < 12
  · have ht : (0xfff : ℕ).testBit i = true := by
      have : ∀ j : Fin 12, (0xfff : ℕ).testBit j.1 = true := by decide
      exact this ⟨i, hi⟩
    rw [ht, Bool.and_true]
  · have hge : 12 ≤ i := Nat.le_of_not_lt hi
    have hxi : x.testBit i = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (show x < 2 ^ 12 from hx)
        (Nat.pow_le_pow_right (by decide) hge))
    rw [hxi, Bool.false_and, Bool.false_and]

lemma parity12_split3 {l0 l1 l2 l3 : ℕ}
    (h0 : l0 < 8) (h1 : l1 < 8) (h2 : l2 < 8) (h3 : l3 < 8) :
    parity12 (l0 ||| (l1 <<< 3) ||| (l2 <<< 6) ||| (l3 <<< 9)) =
      (dot3 l0 7) ^^^ (dot3 l1 7) ^^^ (dot3 l2 7) ^^^ (dot3 l3 7) := by
  have hx0 : parity12 l0 = dot3 l0 7 := by
    have h : ∀ a : Fin 8, parity12 a.1 = dot3 a.1 7 := by decide
    exact h ⟨l0, h0⟩
  have hx1 : parity12 (l1 <<< 3) = dot3 l1 7 := by
    have h : ∀ a : Fin 8, parity12 (a.1 <<< 3) = dot3 a.1 7 := by decide
    exact h ⟨l1, h1⟩
  have hx2 : parity12 (l2 <<< 6) = dot3 l2 7 := by
    have h : ∀ a : Fin 8, parity12 (a.1 <<< 6) = dot3 a.1 7 := by decide
    exact h ⟨l2, h2⟩
  have hx3 : parity12 (l3 <<< 9) = dot3 l3 7 := by
    have h : ∀ a : Fin 8, parity12 (a.1 <<< 9) = dot3 a.1 7 := by decide
    exact h ⟨l3, h3⟩
  have hdisj : ∀ (a b : ℕ) (k : ℕ), a < 2 ^ k → a ||| (b <<< k) = a ^^^ (b <<< k) := by
    intro a b k ha
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_lor, Nat.testBit_xor, Nat.testBit_shiftLeft]
    by_cases hi : i < k
    · have : ¬(k ≤ i) := by omega
      simp [this]
    · have hle : k ≤ i := Nat.le_of_not_lt hi
      have ha0 : a.testBit i = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) hle))
      simp [ha0]
  have hlt1 : l0 ||| (l1 <<< 3) < 64 := by
    have : l1 <<< 3 < 64 := by rw [Nat.shiftLeft_eq]; omega
    exact Nat.or_lt_two_pow (n := 6) (by omega) this
  have hlt2 : l0 ||| (l1 <<< 3) ||| (l2 <<< 6) < 512 := by
    have : l2 <<< 6 < 512 := by rw [Nat.shiftLeft_eq]; omega
    exact Nat.or_lt_two_pow (n := 9) (by omega) this
  rw [hdisj _ l3 9 hlt2, parity12_xor, hdisj _ l2 6 hlt1, parity12_xor,
    hdisj l0 l1 3 (by omega), parity12_xor, hx0, hx1, hx2, hx3]

lemma and_or_shiftLeft {a b c d k : ℕ} (ha : a < 2 ^ k) (hc : c < 2 ^ k) :
    (a ||| (b <<< k)) &&& (c ||| (d <<< k)) = (a &&& c) ||| ((b &&& d) <<< k) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and, Nat.testBit_lor, Nat.testBit_shiftLeft]
  by_cases hik : i < k
  · have hk : ¬(k ≤ i) := by omega
    simp [hk]
  · have hle : k ≤ i := Nat.le_of_not_lt hik
    have ha0 : a.testBit i = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) hle))
    have hc0 : c.testBit i = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hc (Nat.pow_le_pow_right (by omega) hle))
    simp [hle, ha0, hc0]

lemma or_lt_two_pow_three {a b : ℕ} (ha : a < 8) (hb : b < 8) : a ||| (b <<< 3) < 64 := by
  have hb' : b <<< 3 < 64 := by rw [Nat.shiftLeft_eq]; omega
  exact Nat.or_lt_two_pow (n := 6) (by omega) hb'

lemma or_lt_two_pow_six {a b : ℕ} (ha : a < 64) (hb : b < 8) : a ||| (b <<< 6) < 512 := by
  have hb' : b <<< 6 < 512 := by rw [Nat.shiftLeft_eq]; omega
  exact Nat.or_lt_two_pow (n := 9) (by omega) hb'

lemma or_lt_two_pow_nine {a b : ℕ} (ha : a < 512) (hb : b < 8) : a ||| (b <<< 9) < 4096 := by
  have hb' : b <<< 9 < 4096 := by rw [Nat.shiftLeft_eq]; omega
  exact Nat.or_lt_two_pow (n := 12) (by omega) hb'

lemma and_pack4 {a0 a1 a2 a3 b0 b1 b2 b3 : ℕ}
    (ha0 : a0 < 8) (ha1 : a1 < 8) (ha2 : a2 < 8) (_ha3 : a3 < 8)
    (hb0 : b0 < 8) (hb1 : b1 < 8) (hb2 : b2 < 8) (_hb3 : b3 < 8) :
    (a0 ||| (a1 <<< 3) ||| (a2 <<< 6) ||| (a3 <<< 9)) &&&
      (b0 ||| (b1 <<< 3) ||| (b2 <<< 6) ||| (b3 <<< 9)) =
      (a0 &&& b0) ||| ((a1 &&& b1) <<< 3) ||| ((a2 &&& b2) <<< 6) ||| ((a3 &&& b3) <<< 9) := by
  have ha01 := or_lt_two_pow_three ha0 ha1
  have hb01 := or_lt_two_pow_three hb0 hb1
  have ha012 := or_lt_two_pow_six ha01 ha2
  have hb012 := or_lt_two_pow_six hb01 hb2
  rw [and_or_shiftLeft ha012 hb012, and_or_shiftLeft ha01 hb01, and_or_shiftLeft ha0 hb0]

lemma parity12_pack4_and {a0 a1 a2 a3 b0 b1 b2 b3 : ℕ}
    (ha0 : a0 < 8) (ha1 : a1 < 8) (ha2 : a2 < 8) (ha3 : a3 < 8)
    (hb0 : b0 < 8) (hb1 : b1 < 8) (hb2 : b2 < 8) (hb3 : b3 < 8) :
    parity12 ((a0 ||| (a1 <<< 3) ||| (a2 <<< 6) ||| (a3 <<< 9)) &&&
        (b0 ||| (b1 <<< 3) ||| (b2 <<< 6) ||| (b3 <<< 9))) =
      dot3 a0 b0 ^^^ dot3 a1 b1 ^^^ dot3 a2 b2 ^^^ dot3 a3 b3 := by
  rw [and_pack4 ha0 ha1 ha2 ha3 hb0 hb1 hb2 hb3]
  have hlt0 : a0 &&& b0 < 8 := lt_of_le_of_lt Nat.and_le_right hb0
  have hlt1 : a1 &&& b1 < 8 := lt_of_le_of_lt Nat.and_le_right hb1
  have hlt2 : a2 &&& b2 < 8 := lt_of_le_of_lt Nat.and_le_right hb2
  have hlt3 : a3 &&& b3 < 8 := lt_of_le_of_lt Nat.and_le_right hb3
  rw [parity12_split3 hlt0 hlt1 hlt2 hlt3]
  have hd : ∀ n : Fin 8, dot3 n.1 7 = (let x := n.1; (x ^^^ (x >>> 1) ^^^ (x >>> 2)) &&& 1) := by
    decide
  have heq : ∀ a b : ℕ, b < 8 → dot3 (a &&& b) 7 = dot3 a b := fun a b hb ↦ by
    have hlt : a &&& b < 8 := lt_of_le_of_lt Nat.and_le_right hb
    rw [hd ⟨a &&& b, hlt⟩]; rfl
  rw [heq a0 b0 hb0, heq a1 b1 hb1, heq a2 b2 hb2, heq a3 b3 hb3]

/-! ### 2. `NatTree` Membership and Bitmask Counter Upper Bounds -/

lemma natTree_mem_insert (x y : ℕ) (t : NatTree) :
    (t.insert x).mem y = ((x == y) || t.mem y) := by
  induction t with
  | leaf =>
    simp only [natTree_insert_leaf, natTree_mem_node]
    by_cases h1 : y < x
    · have hne : (x == y) = false := beq_false_of_ne (by omega)
      simp [h1, hne, natTree_mem_leaf]
    · by_cases h2 : x < y
      · have hne : (x == y) = false := beq_false_of_ne (by omega)
        simp [h1, h2, hne, natTree_mem_leaf]
      · have heq : x = y := by omega
        simp [heq]
  | node z l r ihl ihr =>
    rw [natTree_insert_node]
    split_ifs with hxz hzx
    · rw [natTree_mem_node, natTree_mem_node]
      split_ifs with hyz hzy
      · exact ihl
      · have hne : (x == y) = false := beq_false_of_ne (by omega)
        simp [hne]
      · have hne : (x == y) = false := beq_false_of_ne (by omega)
        simp [hne]
    · rw [natTree_mem_node, natTree_mem_node]
      split_ifs with hyz hzy
      · have hne : (x == y) = false := beq_false_of_ne (by omega)
        simp [hne]
      · exact ihr
      · have hne : (x == y) = false := beq_false_of_ne (by omega)
        simp [hne]
    · have hxz_eq : x = z := by omega
      subst hxz_eq
      rw [natTree_mem_node]
      split_ifs with hyx hxy
      · have hne : (x == y) = false := beq_false_of_ne (by omega)
        simp [hne]
      · have hne : (x == y) = false := beq_false_of_ne (by omega)
        simp [hne]
      · have heq : x = y := by omega
        simp [heq]

lemma foldl_insert_mem {α : Type*} (xs : List α) (f : α → ℕ) (init : NatTree) (y : ℕ) :
    (xs.foldl (fun t x ↦ t.insert (f x)) init).mem y = true ↔
      (∃ x ∈ xs, f x = y) ∨ init.mem y = true := by
  induction xs generalizing init with
  | nil => simp
  | cons a rest ih =>
    simp only [List.foldl_cons, ih, natTree_mem_insert, Bool.or_eq_true, beq_iff_eq]
    constructor
    · rintro (⟨x, hx, rfl⟩ | hfa | hinit)
      · exact Or.inl ⟨x, List.mem_cons_of_mem a hx, rfl⟩
      · exact Or.inl ⟨a, List.mem_cons_self, hfa⟩
      · exact Or.inr hinit
    · rintro (⟨x, hx, rfl⟩ | hinit)
      · rcases List.mem_cons.mp hx with rfl | hx'
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl ⟨x, hx', rfl⟩
      · exact Or.inr (Or.inr hinit)

lemma sub3Tree_mem_iff (y : ℕ) :
    sub3Tree.mem y = true ↔ ∃ e ∈ sub3List, e.2.2.2.2.2.2.2.2 = y := by
  rw [sub3Tree_def, foldl_insert_mem]
  simp [natTree_mem_leaf]

private lemma testBit_and_eq_zero_not_both (a b c : ℕ) (h : (a &&& b) = 0)
    (hb : b.testBit c = true) : a.testBit c = false := by
  have ht := congrArg (fun x ↦ x.testBit c) h
  rw [Nat.testBit_and, hb, Bool.and_true, Nat.zero_testBit] at ht
  exact ht

private lemma testBit_false_of_and_neq_zero {a b c : ℕ} (h : (a &&& b) = 0)
    (hb : b.testBit c = true) : a.testBit c = false :=
  testBit_and_eq_zero_not_both a b c h hb

private lemma card_filter_cons {m : ℕ} {rest : List ℕ} {c : ℕ} :
    (Finset.univ.filter fun j : Fin (m :: rest).length ↦ (m :: rest)[j].testBit c = true).card =
      (if m.testBit c then 1 else 0) +
        (Finset.univ.filter fun j : Fin rest.length ↦ rest[j].testBit c = true).card := by
  let S := Finset.univ.filter fun j : Fin (m :: rest).length ↦ (m :: rest)[j].testBit c = true
  let S0 := Finset.univ.filter fun j : Fin rest.length ↦ rest[j].testBit c = true
  change S.card = (if m.testBit c then 1 else 0) + S0.card
  have hbij : S = (if m.testBit c then ({0} : Finset (Fin (rest.length + 1))) else ∅) ∪
      S0.map (Fin.succEmb rest.length) := by
    ext j
    refine Fin.cases ?_ ?_ j
    · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_map]
      split_ifs with hm <;> simp [hm, Fin.succ_ne_zero]
    · intro k
      split_ifs with hm <;> simp [S, S0, Fin.succ_ne_zero]
  rw [hbij, Finset.card_union_of_disjoint]
  · rw [Finset.card_map]; split_ifs <;> simp
  · split_ifs <;> simp

lemma chkMax1_card_le (ms : List ℕ) (seen c : ℕ) (h : chkMax1 ms seen = true) :
    (Finset.univ.filter fun j : Fin ms.length ↦ ms[j].testBit c = true).card +
      (if seen.testBit c then 1 else 0) ≤ 1 := by
  induction ms generalizing seen with
  | nil =>
    simp only [List.length_nil, Finset.univ_eq_empty, Finset.filter_empty, Finset.card_empty,
      zero_add]
    split_ifs <;> omega
  | cons m rest ih =>
    rw [chkMax1_cons] at h
    by_cases hne : (seen &&& m) != 0
    · simp [hne] at h
    · simp only [hne, Bool.false_eq_true, ↓reduceIte] at h
      have hand : (seen &&& m) = 0 := by simpa using hne
      have ih' := ih (seen ||| m) h
      rw [card_filter_cons]
      have hsc : (seen ||| m).testBit c = (seen.testBit c || m.testBit c) := Nat.testBit_lor _ _ _
      by_cases hm : m.testBit c = true
      · have hs : seen.testBit c = false := testBit_false_of_and_neq_zero hand hm
        rw [hsc, hm, hs] at ih'
        simp only [Bool.false_or, ↓reduceIte] at ih'
        simp only [hm, hs, ↓reduceIte, Bool.false_eq_true]
        omega
      · have hmf : m.testBit c = false := Bool.eq_false_iff.mpr hm
        rw [hsc, hmf, Bool.or_false] at ih'
        simp only [hmf, Bool.false_eq_true, ↓reduceIte, zero_add]
        exact ih'

lemma chkMax1_bound {ms : List ℕ} {c : ℕ} (h : chkMax1 ms 0 = true) :
    (Finset.univ.filter fun j : Fin ms.length ↦ ms[j].testBit c = true).card ≤ 1 := by
  have h1 := chkMax1_card_le ms 0 c h
  simpa using h1

/-- Bit-slice count (`0`, `1`, or `2`) tracked by `checkMax2` at bit `c`. -/
def cnt2 (b1 b2 c : ℕ) : ℕ :=
  if b2.testBit c then 2 else if b1.testBit c then 1 else 0

lemma checkMax2_card_le (ms : List ℕ) (b1 b2 c : ℕ) (h : checkMax2 ms b1 b2 = true) :
    (Finset.univ.filter fun j : Fin ms.length ↦ ms[j].testBit c = true).card +
      cnt2 b1 b2 c ≤ 2 := by
  induction ms generalizing b1 b2 with
  | nil =>
    simp only [List.length_nil, Finset.univ_eq_empty, Finset.filter_empty, Finset.card_empty,
      zero_add]
    dsimp [cnt2]; split_ifs <;> omega
  | cons m rest ih =>
    rw [checkMax2_cons] at h
    by_cases hne : (b2 &&& m) != 0
    · simp [hne] at h
    · simp only [hne, Bool.false_eq_true, ↓reduceIte] at h
      have hand : (b2 &&& m) = 0 := by simpa using hne
      have ih' := ih (b1 ||| m) (b2 ||| (b1 &&& m)) h
      rw [card_filter_cons]
      by_cases hm : m.testBit c = true
      · have hb2 : b2.testBit c = false := testBit_false_of_and_neq_zero hand hm
        have hcnt : cnt2 (b1 ||| m) (b2 ||| (b1 &&& m)) c = cnt2 b1 b2 c + 1 := by
          dsimp [cnt2]
          simp only [Nat.testBit_lor, Nat.testBit_and, hm, hb2, Bool.or_true, Bool.false_or,
            Bool.and_true]
          cases b1.testBit c <;> simp
        rw [hcnt] at ih'
        simp only [hm, ↓reduceIte]
        omega
      · have hmf : m.testBit c = false := Bool.eq_false_iff.mpr hm
        have hcnt : cnt2 (b1 ||| m) (b2 ||| (b1 &&& m)) c = cnt2 b1 b2 c := by
          dsimp [cnt2]
          simp only [Nat.testBit_lor, Nat.testBit_and, hmf, Bool.or_false, Bool.and_false]
        rw [hcnt] at ih'
        simp only [hmf, Bool.false_eq_true, ↓reduceIte, zero_add]
        exact ih'

lemma checkMax2_bound {ms : List ℕ} {c : ℕ} (h : checkMax2 ms 0 0 = true) :
    (Finset.univ.filter fun j : Fin ms.length ↦ ms[j].testBit c = true).card ≤ 2 := by
  have h1 := checkMax2_card_le ms 0 0 c h
  simpa [cnt2] using h1

/-- Bit-slice count (`0`..`15`) tracked by `checkMax8` at bit `c`. -/
def cnt8 (b1 b2 b4 b8 c : ℕ) : ℕ :=
  (if b1.testBit c then 1 else 0) + (if b2.testBit c then 2 else 0) +
    (if b4.testBit c then 4 else 0) + (if b8.testBit c then 8 else 0)

lemma checkMax8_card_le (ms : List ℕ) (b1 b2 b4 b8 c : ℕ)
    (hle : cnt8 b1 b2 b4 b8 c ≤ 8) (h : checkMax8 ms b1 b2 b4 b8 = true) :
    (Finset.univ.filter fun j : Fin ms.length ↦ ms[j].testBit c = true).card +
      cnt8 b1 b2 b4 b8 c ≤ 8 := by
  induction ms generalizing b1 b2 b4 b8 with
  | nil =>
    simp only [List.length_nil, Finset.univ_eq_empty, Finset.filter_empty, Finset.card_empty,
      zero_add]
    exact hle
  | cons m rest ih =>
    rw [checkMax8_cons] at h
    by_cases hne : (b8 &&& m) != 0
    · simp [hne] at h
    · simp only [hne, Bool.false_eq_true, ↓reduceIte] at h
      have hand : (b8 &&& m) = 0 := by simpa using hne
      let c1 := b1 &&& m; let b1' := b1 ^^^ m
      let c2 := b2 &&& c1; let b2' := b2 ^^^ c1
      let c4 := b4 &&& c2; let b4' := b4 ^^^ c2
      let b8' := b8 ||| c4
      rw [card_filter_cons]
      by_cases hm : m.testBit c = true
      · have hb8 : b8.testBit c = false := testBit_false_of_and_neq_zero hand hm
        have hcnt : cnt8 b1' b2' b4' b8' c = cnt8 b1 b2 b4 b8 c + 1 := by
          dsimp [cnt8, b1', b2', b4', b8', c1, c2, c4]
          simp only [Nat.testBit_xor, Nat.testBit_lor, Nat.testBit_and, hm, hb8,
            Bool.false_or, Bool.and_true]
          cases b1.testBit c <;> cases b2.testBit c <;> cases b4.testBit c <;> simp
        have hle' : cnt8 b1' b2' b4' b8' c ≤ 8 := by
          rw [hcnt]
          dsimp [cnt8]
          rw [hb8]
          cases b1.testBit c <;> cases b2.testBit c <;> cases b4.testBit c <;> simp
        have ih' := ih b1' b2' b4' b8' hle' h
        rw [hcnt] at ih'
        simp only [hm, ↓reduceIte]
        omega
      · have hmf : m.testBit c = false := Bool.eq_false_iff.mpr hm
        have hcnt : cnt8 b1' b2' b4' b8' c = cnt8 b1 b2 b4 b8 c := by
          dsimp [cnt8, b1', b2', b4', b8', c1, c2, c4]
          simp [Nat.testBit_xor, Nat.testBit_and, hmf]
        have hle' : cnt8 b1' b2' b4' b8' c ≤ 8 := by rw [hcnt]; exact hle
        have ih' := ih b1' b2' b4' b8' hle' h
        rw [hcnt] at ih'
        simp only [hmf, Bool.false_eq_true, ↓reduceIte, zero_add]
        exact ih'

lemma checkMax8_bound {ms : List ℕ} {c : ℕ} (h : checkMax8 ms 0 0 0 0 = true) :
    (Finset.univ.filter fun j : Fin ms.length ↦ ms[j].testBit c = true).card ≤ 8 := by
  have hle : cnt8 0 0 0 0 c ≤ 8 := by simp [cnt8]
  have h1 := checkMax8_card_le ms 0 0 0 0 c hle h
  simpa [cnt8] using h1

lemma card_le_of_inj_mask {I : Type*} [Fintype I] {ms : List ℕ} {c : ℕ}
    (idx : I → Fin ms.length) (hinj : Function.Injective idx)
    (hbit : ∀ i : I, (ms[idx i]).testBit c = true) :
    Fintype.card I ≤ (Finset.univ.filter fun j : Fin ms.length ↦ ms[j].testBit c = true).card := by
  calc Fintype.card I
      = (Finset.univ.map ⟨idx, hinj⟩).card := (Finset.card_map _).symm
    _ ≤ (Finset.univ.filter fun j : Fin ms.length ↦ ms[j].testBit c = true).card := by
        refine Finset.card_le_card fun j hj ↦ ?_
        obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hj
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbit i⟩

/-! ### 3. RREF Completeness (`insertRow`, `backReduce`, `enumSolsFast`) -/

/-- Satisfaction predicate for a packed RREF row `(coeffs ||| rhsMask)` at `(x, rhsVec)`. -/
@[expose]
def SatRow (x rhsVec r : ℕ) : Prop :=
  parity12 (x &&& r) = parity20 (rhsVec &&& (r >>> 12))

lemma satRow_def (x rhsVec r : ℕ) :
    SatRow x rhsVec r ↔ parity12 (x &&& r) = parity20 (rhsVec &&& (r >>> 12)) := Iff.rfl

lemma satRow_xor {x rhsVec r₁ r₂ : ℕ}
    (h₁ : SatRow x rhsVec r₁) (h₂ : SatRow x rhsVec r₂) :
    SatRow x rhsVec (r₁ ^^^ r₂) := by
  dsimp only [SatRow] at h₁ h₂ ⊢
  rw [Nat.and_xor_distrib_left, parity12_xor, h₁, h₂, Nat.shiftRight_xor_distrib,
    Nat.and_xor_distrib_left, parity20_xor]

/-- Pivot-list invariant maintained by `insertRow` before back-reduction. -/
@[expose]
def PivInv : List (ℕ × ℕ) → Prop
  | [] => True
  | (p, r) :: rest =>
    PivInv rest ∧ p < 12 ∧ r.testBit p = true ∧
      ∀ q ∈ rest, q.1 ≠ p ∧ r.testBit q.1 = false

/-- Reduced row-echelon form invariant maintained by `backReduce`. -/
@[expose]
def RrefInv (rref : List (ℕ × ℕ)) : Prop :=
  (rref.map Prod.fst).Nodup ∧
    (∀ pr ∈ rref, pr.1 < 12 ∧ pr.2.testBit pr.1 = true) ∧
    (∀ pr ∈ rref, ∀ q ∈ rref, q.1 ≠ pr.1 → pr.2.testBit q.1 = false)

private lemma testBit_eq_true_of_and_pow {c k : ℕ} (h : (c &&& (2 ^ k)) != 0) :
    c.testBit k = true := by
  have ht : c &&& (1 <<< k) ≠ 0 := by
    rw [Nat.shiftLeft_eq, one_mul]; exact bne_iff_ne.mp h
  rw [and_one_shiftLeft_eq_ite] at ht
  split_ifs at ht with htb
  · exact htb
  · contradiction

private lemma testBit_eq_false_of_and_pow {c k : ℕ} (h : ¬((c &&& (2 ^ k)) != 0)) :
    c.testBit k = false := by
  have h0 : c &&& (1 <<< k) = 0 := by
    rw [Nat.shiftLeft_eq, one_mul]
    simpa only [bne_iff_ne, ne_eq, not_not] using h
  rw [and_one_shiftLeft_eq_ite] at h0
  split_ifs at h0 with htb
  · exfalso; exact absurd h0 (by rw [Nat.shiftLeft_eq, one_mul]; exact pow_ne_zero _ (by decide))
  · exact Bool.eq_false_iff.mpr htb

private lemma eq_zero_of_all_testBit_false {c : ℕ} (hc : c < 4096)
    (hb : ∀ i < 12, c.testBit i = false) : c = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.zero_testBit]
  by_cases hi : i < 12
  · exact hb i hi
  · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (show c < 2 ^ 12 from hc)
      (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hi)))

private lemma lowestBitIdx12_spec {coeff : ℕ} (hne : coeff ≠ 0) (hlt : coeff < 4096) :
    lowestBitIdx12 coeff < 12 ∧ coeff.testBit (lowestBitIdx12 coeff) = true := by
  rw [lowestBitIdx12_def]
  by_cases h0 : (coeff &&& 1) != 0
  · simp only [h0, ↓reduceIte]
    exact ⟨by decide, testBit_eq_true_of_and_pow (k := 0) (by simpa using h0)⟩
  simp only [h0]; by_cases h1 : (coeff &&& 2) != 0
  · simp only [h1, ↓reduceIte]
    exact ⟨by decide, testBit_eq_true_of_and_pow (k := 1) (by simpa using h1)⟩
  simp only [h1]; by_cases h2 : (coeff &&& 4) != 0
  · simp only [h2, ↓reduceIte]
    exact ⟨by decide, testBit_eq_true_of_and_pow (k := 2) (by simpa using h2)⟩
  simp only [h2]; by_cases h3 : (coeff &&& 8) != 0
  · simp only [h3, ↓reduceIte]
    exact ⟨by decide, testBit_eq_true_of_and_pow (k := 3) (by simpa using h3)⟩
  simp only [h3]; by_cases h4 : (coeff &&& 16) != 0
  · simp only [h4, ↓reduceIte]
    exact ⟨by decide, testBit_eq_true_of_and_pow (k := 4) (by simpa using h4)⟩
  simp only [h4]; by_cases h5 : (coeff &&& 32) != 0
  · simp only [h5, ↓reduceIte]
    exact ⟨by decide, testBit_eq_true_of_and_pow (k := 5) (by simpa using h5)⟩
  simp only [h5]; by_cases h6 : (coeff &&& 64) != 0
  · simp only [h6, ↓reduceIte]
    exact ⟨by decide, testBit_eq_true_of_and_pow (k := 6) (by simpa using h6)⟩
  simp only [h6]; by_cases h7 : (coeff &&& 128) != 0
  · simp only [h7, ↓reduceIte]
    exact ⟨by decide, testBit_eq_true_of_and_pow (k := 7) (by simpa using h7)⟩
  simp only [h7]; by_cases h8 : (coeff &&& 256) != 0
  · simp only [h8, ↓reduceIte]
    exact ⟨by decide, testBit_eq_true_of_and_pow (k := 8) (by simpa using h8)⟩
  simp only [h8]; by_cases h9 : (coeff &&& 512) != 0
  · simp only [h9, ↓reduceIte]
    exact ⟨by decide, testBit_eq_true_of_and_pow (k := 9) (by simpa using h9)⟩
  simp only [h9]; by_cases h10 : (coeff &&& 1024) != 0
  · simp only [h10, ↓reduceIte]
    exact ⟨by decide, testBit_eq_true_of_and_pow (k := 10) (by simpa using h10)⟩
  simp only [h10]; by_cases h11 : (coeff &&& 2048) != 0
  · simp only [h11, ↓reduceIte]
    exact ⟨by decide, testBit_eq_true_of_and_pow (k := 11) (by simpa using h11)⟩
  simp only [h11]; exfalso; apply hne; apply eq_zero_of_all_testBit_false hlt
  intro i hi
  interval_cases i
  · exact testBit_eq_false_of_and_pow (k := 0) (by simpa using h0)
  · exact testBit_eq_false_of_and_pow (k := 1) (by simpa using h1)
  · exact testBit_eq_false_of_and_pow (k := 2) (by simpa using h2)
  · exact testBit_eq_false_of_and_pow (k := 3) (by simpa using h3)
  · exact testBit_eq_false_of_and_pow (k := 4) (by simpa using h4)
  · exact testBit_eq_false_of_and_pow (k := 5) (by simpa using h5)
  · exact testBit_eq_false_of_and_pow (k := 6) (by simpa using h6)
  · exact testBit_eq_false_of_and_pow (k := 7) (by simpa using h7)
  · exact testBit_eq_false_of_and_pow (k := 8) (by simpa using h8)
  · exact testBit_eq_false_of_and_pow (k := 9) (by simpa using h9)
  · exact testBit_eq_false_of_and_pow (k := 10) (by simpa using h10)
  · exact testBit_eq_false_of_and_pow (k := 11) (by simpa using h11)

private lemma and_0xfff_lt (r : ℕ) : r &&& 0xfff < 4096 :=
  Nat.lt_of_le_of_lt Nat.and_le_right (by omega)

private lemma testBit_and_0xfff {r p : ℕ} (hp : p < 12) :
    (r &&& 0xfff).testBit p = r.testBit p := by
  rw [Nat.testBit_and]
  have ht : ∀ i : Fin 12, (0xfff : ℕ).testBit i.1 = true := by decide
  rw [ht ⟨p, hp⟩, Bool.and_true]

private lemma foldElim_spec (pivs : List (ℕ × ℕ)) (hpiv : PivInv pivs)
    (x rhsVec row : ℕ) (hrow : SatRow x rhsVec row)
    (hpiv_sat : ∀ pr ∈ pivs, SatRow x rhsVec pr.2) :
    let r := pivs.foldr
      (fun (col, prow) acc ↦ if ((acc >>> col) &&& 1) != 0 then acc ^^^ prow else acc) row
    SatRow x rhsVec r ∧ ∀ q ∈ pivs, r.testBit q.1 = false := by
  induction pivs with
  | nil => exact ⟨hrow, fun q hq ↦ by simp at hq⟩
  | cons pr rest ih =>
    rcases pr with ⟨p, rp⟩
    rcases hpiv with ⟨hrest, _, hrp, hzero⟩
    have ih' := ih hrest (fun q hq ↦ hpiv_sat q (List.mem_cons_of_mem (p, rp) hq))
    set a := rest.foldr
      (fun (col, prow) acc ↦ if ((acc >>> col) &&& 1) != 0 then acc ^^^ prow else acc) row
    have hsat_p : SatRow x rhsVec rp := hpiv_sat (p, rp) List.mem_cons_self
    change SatRow x rhsVec
        (if ((a >>> p) &&& 1) != 0 then a ^^^ rp else a) ∧
      ∀ q ∈ (p, rp) :: rest,
        (if ((a >>> p) &&& 1) != 0 then a ^^^ rp else a).testBit q.1 = false
    have hbit : ((a >>> p) &&& 1) != 0 ↔ a.testBit p = true := by
      rw [Nat.and_one_is_mod]
      have htb : (a >>> p).testBit 0 = a.testBit p := by rw [Nat.testBit_shiftRight, Nat.add_zero]
      rw [← htb, Nat.testBit_zero]
      have hlt : (a >>> p) % 2 < 2 := Nat.mod_lt _ (by omega)
      interval_cases (a >>> p) % 2 <;> decide
    split_ifs with hc
    · have hap : a.testBit p = true := hbit.mp hc
      refine ⟨satRow_xor ih'.1 hsat_p, fun q hq ↦ ?_⟩
      rcases List.mem_cons.mp hq with rfl | hq'
      · simp [Nat.testBit_xor, hap, hrp]
      · simp [Nat.testBit_xor, ih'.2 q hq', (hzero q hq').2]
    · have hap : a.testBit p = false := Bool.eq_false_iff.mpr (fun ht ↦ hc (hbit.mpr ht))
      refine ⟨ih'.1, fun q hq ↦ ?_⟩
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact hap
      · exact ih'.2 q hq'

lemma insertRow_inv {row : ℕ} {pivs : List (ℕ × ℕ)} {nulls : List ℕ}
    {x rhsVec : ℕ} (hx : x < 4096)
    (hpiv : PivInv pivs) (hrow : SatRow x rhsVec row)
    (hsat : ∀ pr ∈ pivs, SatRow x rhsVec pr.2)
    (hnull : ∀ nm ∈ nulls, parity20 (rhsVec &&& nm) = 0)
    (hbound_p : ∀ pr ∈ pivs, pr.2 >>> 12 < 2 ^ 20)
    (hbound_n : ∀ nm ∈ nulls, nm < 2 ^ 20)
    (hrow_lt : row >>> 12 < 2 ^ 20) :
    let res := insertRow row pivs nulls
    PivInv res.1 ∧
      (∀ pr ∈ res.1, SatRow x rhsVec pr.2 ∧ pr.2 >>> 12 < 2 ^ 20) ∧
      (∀ nm ∈ res.2, parity20 (rhsVec &&& nm) = 0 ∧ nm < 2 ^ 20) := by
  rw [insertRow_def]
  have ⟨hsat_r, hzero_r⟩ := foldElim_spec pivs hpiv x rhsVec row hrow hsat
  set r := pivs.foldr
    (fun (col, prow) acc ↦ if ((acc >>> col) &&& 1) != 0 then acc ^^^ prow else acc) row
  have hr_lt : r >>> 12 < 2 ^ 20 := by
    have hfold_lt : ∀ ps : List (ℕ × ℕ), (∀ pr ∈ ps, pr.2 >>> 12 < 2 ^ 20) →
        (ps.foldr (fun (col, prow) acc ↦ if ((acc >>> col) &&& 1) != 0 then acc ^^^ prow else acc)
          row) >>> 12 < 2 ^ 20 := by
      intro ps hps
      induction ps with
      | nil => exact hrow_lt
      | cons pr rest ih =>
        dsimp only [List.foldr_cons]
        split_ifs
        · rw [Nat.shiftRight_xor_distrib]
          exact Nat.xor_lt_two_pow (ih fun q hq ↦ hps q (List.mem_cons_of_mem pr hq))
            (hps pr List.mem_cons_self)
        · exact ih fun q hq ↦ hps q (List.mem_cons_of_mem pr hq)
    exact hfold_lt pivs hbound_p
  by_cases hcoeff : (r &&& 0xfff) = 0
  · simp only [hcoeff, beq_self_eq_true, ↓reduceIte]
    have hxand : x &&& r = 0 := by
      rw [← and_fff_eq_self_of_lt hx r, hcoeff, Nat.and_zero]
    have hpar0 : parity20 (rhsVec &&& (r >>> 12)) = 0 := by
      have := hsat_r
      dsimp only [SatRow] at this
      rw [hxand, parity12_zero] at this
      exact this.symm
    split_ifs with hrm
    · refine ⟨hpiv, fun pr hpr ↦ ⟨hsat pr hpr, hbound_p pr hpr⟩,
        fun nm hnm ↦ ⟨hnull nm hnm, hbound_n nm hnm⟩⟩
    · refine ⟨hpiv, fun pr hpr ↦ ⟨hsat pr hpr, hbound_p pr hpr⟩, fun nm hnm ↦ ?_⟩
      rcases List.mem_cons.mp hnm with rfl | hnm'
      · exact ⟨hpar0, hr_lt⟩
      · exact ⟨hnull nm hnm', hbound_n nm hnm'⟩
  · have hbeq : ((r &&& 0xfff) == 0) = false := beq_false_of_ne hcoeff
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨hp_lt, hcoeff_bit⟩ := lowestBitIdx12_spec hcoeff (and_0xfff_lt r)
    set p := lowestBitIdx12 (r &&& 0xfff)
    have hrp : r.testBit p = true := by rwa [← testBit_and_0xfff hp_lt]
    refine ⟨⟨hpiv, hp_lt, hrp, fun q hq ↦ ?_⟩, ?_, fun nm hnm ↦ ⟨hnull nm hnm, hbound_n nm hnm⟩⟩
    · have hqz := hzero_r q hq
      exact ⟨fun hqp ↦ by rw [hqp, hrp] at hqz; simp at hqz, hqz⟩
    · intro pr hpr
      rcases List.mem_cons.mp hpr with rfl | hpr'
      · exact ⟨hsat_r, hr_lt⟩
      · exact ⟨hsat pr hpr', hbound_p pr hpr'⟩

lemma backReduce_map_fst (pivs : List (ℕ × ℕ)) :
    (backReduce pivs).map Prod.fst = pivs.map Prod.fst := by
  induction pivs with
  | nil => rfl
  | cons pr rest ih =>
    rcases pr with ⟨p, r⟩
    rw [backReduce_cons]
    rw [List.map_cons, List.map_cons, List.map_map]
    have hmp : (backReduce rest).map (Prod.fst ∘ fun (col, prow) ↦
          (col, if ((prow >>> p) &&& 1) != 0 then prow ^^^ r else prow)) =
        (backReduce rest).map Prod.fst := List.map_congr_left fun ⟨_, _⟩ _ ↦ rfl
    rw [hmp, ih]

lemma backReduce_inv (pivs : List (ℕ × ℕ)) (x rhsVec : ℕ)
    (hpiv : PivInv pivs) (hsat : ∀ pr ∈ pivs, SatRow x rhsVec pr.2) :
    RrefInv (backReduce pivs) ∧ ∀ pr ∈ backReduce pivs, SatRow x rhsVec pr.2 := by
  induction pivs with
  | nil =>
    dsimp only [RrefInv]
    rw [backReduce_nil]
    exact ⟨⟨List.nodup_nil, by simp, by simp⟩, by simp⟩
  | cons pr rest ih =>
    rcases pr with ⟨p, r⟩
    rcases hpiv with ⟨hrest, hp_lt, hr_p, hzero⟩
    obtain ⟨⟨ih_nd, ih_piv, ih_zero⟩, ih_sat⟩ :=
      ih hrest (fun q hq ↦ hsat q (List.mem_cons_of_mem (p, r) hq))
    have hsat_r : SatRow x rhsVec r := hsat (p, r) List.mem_cons_self
    have hp_notin : p ∉ (backReduce rest).map Prod.fst := by
      rw [backReduce_map_fst]
      intro hin
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hin
      exact (hzero q hq).1 rfl
    let stepFn : ℕ × ℕ → ℕ × ℕ := fun (col, prow) ↦
      (col, if ((prow >>> p) &&& 1) != 0 then prow ^^^ r else prow)
    have hbit : ∀ prow : ℕ, (((prow >>> p) &&& 1) != 0) ↔ prow.testBit p = true := fun prow ↦ by
      rw [Nat.and_one_is_mod]
      have htb : (prow >>> p).testBit 0 = prow.testBit p := by
        rw [Nat.testBit_shiftRight, Nat.add_zero]
      rw [← htb, Nat.testBit_zero]
      have hlt : (prow >>> p) % 2 < 2 := Nat.mod_lt _ (by omega)
      interval_cases (prow >>> p) % 2 <;> decide
    have hstep_sat : ∀ q ∈ backReduce rest, SatRow x rhsVec (stepFn q).2 := by
      intro ⟨col, prow⟩ hq
      have hqsat := ih_sat (col, prow) hq
      dsimp only [stepFn]
      split_ifs
      · exact satRow_xor hqsat hsat_r
      · exact hqsat
    have hstep_fst : ((backReduce rest).map stepFn).map Prod.fst =
        (backReduce rest).map Prod.fst := by
      rw [List.map_map]; refine List.map_congr_left fun ⟨c, _⟩ _ ↦ rfl
    have hr_q : ∀ q ∈ (backReduce rest).map stepFn, q.1 ≠ p ∧ r.testBit q.1 = false := by
      intro q hq
      have hmem : q.1 ∈ ((backReduce rest).map stepFn).map Prod.fst := List.mem_map.mpr ⟨q, hq, rfl⟩
      rw [hstep_fst, backReduce_map_fst] at hmem
      obtain ⟨q₀, hq₀, hqf⟩ := List.mem_map.mp hmem
      have hz := hzero q₀ hq₀
      rw [← hqf]
      exact hz
    have hq_p : ∀ q ∈ (backReduce rest).map stepFn, q.2.testBit p = false := by
      intro q hq
      obtain ⟨⟨col, prow⟩, hmem, rfl⟩ := List.mem_map.mp hq
      dsimp only [stepFn]
      split_ifs with hc
      · simp [Nat.testBit_xor, (hbit prow).mp hc, hr_p]
      · exact Bool.eq_false_iff.mpr fun ht ↦ hc ((hbit prow).mpr ht)
    rw [backReduce_cons]
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · rw [List.map_cons, List.nodup_cons, hstep_fst]
      exact ⟨hp_notin, ih_nd⟩
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact ⟨hp_lt, hr_p⟩
      · obtain ⟨⟨col, prow⟩, hmem, rfl⟩ := List.mem_map.mp hq'
        obtain ⟨hcol_lt, hprow_col⟩ := ih_piv (col, prow) hmem
        have hcol_ne_p : col ≠ p :=
          fun hcp ↦ hp_notin (hcp ▸ List.mem_map.mpr ⟨(col, prow), hmem, rfl⟩)
        have hr_col : r.testBit col = false := by
          have hmem2 : col ∈ (backReduce rest).map Prod.fst :=
            List.mem_map.mpr ⟨(col, prow), hmem, rfl⟩
          rw [backReduce_map_fst] at hmem2
          obtain ⟨q₀, hq₀, hqf⟩ := List.mem_map.mp hmem2
          rw [← hqf]; exact (hzero q₀ hq₀).2
        refine ⟨hcol_lt, ?_⟩
        dsimp only [stepFn]
        split_ifs
        · simp [Nat.testBit_xor, hprow_col, hr_col]
        · exact hprow_col
    · intro pr' hpr' q' hq' hne
      rcases List.mem_cons.mp hpr' with rfl | hpr''
      · rcases List.mem_cons.mp hq' with rfl | hq''
        · exact absurd rfl hne
        · exact (hr_q q' hq'').2
      · rcases List.mem_cons.mp hq' with rfl | hq''
        · exact hq_p pr' hpr''
        · obtain ⟨⟨col, prow⟩, hmem, rfl⟩ := List.mem_map.mp hpr''
          obtain ⟨⟨col2, prow2⟩, hmem2, rfl⟩ := List.mem_map.mp hq''
          dsimp only [stepFn] at hne ⊢
          have hne' : col2 ≠ col := hne
          have hprow_col2 := ih_zero (col, prow) hmem (col2, prow2) hmem2 hne'
          have hr_col2 : r.testBit col2 = false := by
            have hmem3 : col2 ∈ (backReduce rest).map Prod.fst :=
              List.mem_map.mpr ⟨(col2, prow2), hmem2, rfl⟩
            rw [backReduce_map_fst] at hmem3
            obtain ⟨q₀, hq₀, hqf⟩ := List.mem_map.mp hmem3
            rw [← hqf]; exact (hzero q₀ hq₀).2
          split_ifs
          · simp [Nat.testBit_xor, hprow_col2, hr_col2]
          · exact hprow_col2
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact hsat_r
      · obtain ⟨q₀, hmem, rfl⟩ := List.mem_map.mp hq'
        exact hstep_sat q₀ hmem

private def xorSub (xBase : ℕ) (choose : ℕ → Bool) : List (ℕ × ℕ) → ℕ
  | [] => xBase
  | (fc, v) :: rest =>
    if choose fc then (xorSub xBase choose rest) ^^^ v else xorSub xBase choose rest

private lemma xorSub_mem_span (xBase : ℕ) (choose : ℕ → Bool) (pairs : List (ℕ × ℕ)) :
    xorSub xBase choose pairs ∈ enumSolsFast.span xBase (pairs.map Prod.snd) := by
  induction pairs with
  | nil => simp [xorSub, enumSolsFast.span]
  | cons fv rest ih =>
    rcases fv with ⟨fc, v⟩
    dsimp only [xorSub, List.map_cons, enumSolsFast.span]
    split_ifs
    · exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨_, ih, rfl⟩))
    · exact List.mem_append.mpr (Or.inl ih)

private lemma testBit_foldl_cond_or_shl_notMem {α : Type*} (xs : List α) (cond : α → Bool)
    (col : α → ℕ) (init j : ℕ) (hnot : j ∉ xs.map col) :
    (xs.foldl (fun a x ↦ if cond x then a ||| (1 <<< col x) else a) init).testBit j =
      init.testBit j := by
  induction xs generalizing init with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hnot
    dsimp only [List.foldl_cons]
    rw [ih _ hnot.2]
    split_ifs
    · rw [testBit_lor_shiftLeft_one]
      have hne : j ≠ col a := hnot.1
      simp [hne]
    · rfl

private lemma testBit_foldl_cond_or_shl_mem {α : Type*} (xs : List α) (cond : α → Bool)
    (col : α → ℕ) (init : ℕ) (hnd : (xs.map col).Nodup) {x : α} (hx : x ∈ xs) :
    (xs.foldl (fun a y ↦ if cond y then a ||| (1 <<< col y) else a) init).testBit (col x) =
      (init.testBit (col x) || cond x) := by
  induction xs generalizing init with
  | nil => simp at hx
  | cons a rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    dsimp only [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | hx'
    · rw [testBit_foldl_cond_or_shl_notMem rest cond col _ (col x) hnd.1]
      by_cases hca : cond x = true
      · simp [hca]
      · simp [Bool.eq_false_iff.mpr hca]
    · have hne : col x ≠ col a := fun h ↦ hnd.1 (h ▸ List.mem_map.mpr ⟨x, hx', rfl⟩)
      rw [ih _ hnd.2 hx']
      by_cases hca : cond a = true
      · have heq : decide (col x = col a) = false := decide_eq_false hne
        simp only [hca, ↓reduceIte]
        rw [testBit_lor_shiftLeft_one, heq]; simp
      · simp [Bool.eq_false_iff.mpr hca]

private lemma bool_bne_right_comm (a b c : Bool) : ((a != b) != c) = ((a != c) != b) := by
  cases a <;> cases b <;> cases c <;> rfl

lemma bool_bne_eq_xor (a b : Bool) : (a != b) = Bool.xor a b := by
  cases a <;> cases b <;> rfl

lemma testBit_shiftRight_and_one (a p : ℕ) : (((a >>> p) &&& 1) != 0) = a.testBit p := by
  rw [Nat.and_one_is_mod]
  have htb : (a >>> p).testBit 0 = a.testBit p := by rw [Nat.testBit_shiftRight, Nat.add_zero]
  rw [← htb, Nat.testBit_zero]
  have hlt : (a >>> p) % 2 < 2 := Nat.mod_lt _ (by omega)
  interval_cases (a >>> p) % 2 <;> decide

private lemma testBit_xorSub {xBase : ℕ} {choose : ℕ → Bool} {pairs : List (ℕ × ℕ)} (j : ℕ) :
    (xorSub xBase choose pairs).testBit j =
      pairs.foldl (fun b (fc, v) ↦ if choose fc then b != v.testBit j else b)
        (xBase.testBit j) := by
  induction pairs with
  | nil => rfl
  | cons fv rest ih =>
    rcases fv with ⟨fc, v⟩
    dsimp only [xorSub, List.foldl_cons]
    have hfold_comm : ∀ (l : List (ℕ × ℕ)) (b c : Bool),
        l.foldl (fun acc (fc', v') ↦ if choose fc' then acc != v'.testBit j else acc)
          (b != c) =
          ((l.foldl (fun acc (fc', v') ↦ if choose fc' then acc != v'.testBit j else acc) b) !=
            c) := by
      intro l b c
      induction l generalizing b with
      | nil => rfl
      | cons q rs ihr =>
        rcases q with ⟨fq, vq⟩
        dsimp only [List.foldl_cons]
        split_ifs
        · rw [bool_bne_right_comm, ihr]
        · exact ihr b
    split_ifs with hfc
    · rw [Nat.testBit_xor, ih]
      exact (hfold_comm rest (xBase.testBit j) (v.testBit j)).symm
    · exact ih

private lemma parity12_eq_foldl_range (a : ℕ) :
    (parity12 a != 0) = (List.range 12).foldl (fun acc i ↦ acc != a.testBit i) false := by
  have h0 : ∀ n : ℕ, ((n &&& 1) != 0) = n.testBit 0 := fun n ↦ by
    simpa using testBit_shiftRight_and_one n 0
  have hL : (parity12 a != 0) =
      (let x1 := a ^^^ (a >>> 6)
       let x2 := x1 ^^^ (x1 >>> 3)
       let x3 := x2 ^^^ (x2 >>> 1)
       (x3 ^^^ (x2 >>> 2)).testBit 0) := by
    rw [parity12_def]
    rw [h0 _]
  rw [hL]
  simp only [Nat.testBit_xor, Nat.testBit_shiftRight, Nat.add_zero]
  have hsum : (1 : ℕ) + 6 = 7 ∧ (1 : ℕ) + 3 = 4 ∧ (1 : ℕ) + (3 + 6) = 10 ∧
      (3 : ℕ) + 6 = 9 ∧ (2 : ℕ) + 6 = 8 ∧ (2 : ℕ) + 3 = 5 ∧ (2 : ℕ) + (3 + 6) = 11 := by decide
  rw [hsum.1, hsum.2.1, hsum.2.2.1, hsum.2.2.2.1, hsum.2.2.2.2.1, hsum.2.2.2.2.2.1,
    hsum.2.2.2.2.2.2]
  simp only [List.range_succ, List.range_zero, List.foldl_nil, List.foldl_append,
    List.foldl_cons, bool_bne_eq_xor, Bool.false_xor]
  let _ : Std.Associative Bool.xor := ⟨by decide⟩
  let _ : Std.Commutative Bool.xor := ⟨by decide⟩
  ac_rfl

lemma enumSolsFast_complete (rref : List (ℕ × ℕ)) (hrref : RrefInv rref) (x rhsVec : ℕ)
    (hx : x < 4096) (hsat : ∀ pr ∈ rref, SatRow x rhsVec pr.2) :
    let rrefMasks := rref.map fun (p, r) ↦ (p, r >>> 12)
    let free := forNat 12 (fun i acc ↦
      if rref.any (fun (c, _) ↦ c == i) then acc else i :: acc) []
    let kerVecs := free.map fun fc ↦
      rref.foldl (fun (v : ℕ) (pr : ℕ × ℕ) ↦
        if ((pr.2 >>> fc) &&& 1) != 0 then v ||| (1 <<< pr.1) else v) (1 <<< fc)
    x ∈ enumSolsFast rrefMasks kerVecs rhsVec := by
  dsimp only
  rw [enumSolsFast_def]
  set rrefMasks := rref.map fun (p, r) ↦ (p, r >>> 12)
  set free := forNat 12 (fun i acc ↦
    if rref.any (fun (c, _) ↦ c == i) then acc else i :: acc) []
  set kerVec := fun fc ↦
    rref.foldl (fun (v : ℕ) (pr : ℕ × ℕ) ↦
      if ((pr.2 >>> fc) &&& 1) != 0 then v ||| (1 <<< pr.1) else v) (1 <<< fc)
  set xBase := rrefMasks.foldl (fun a (p, rm) ↦
    if parity20 (rhsVec &&& rm) != 0 then a ||| (1 <<< p) else a) 0
  let kerPairs := free.map fun fc ↦ (fc, kerVec fc)
  let choose : ℕ → Bool := fun fc ↦ x.testBit fc
  let x' := xorSub xBase choose kerPairs
  have hmem_pairs : kerPairs.map Prod.snd = free.map kerVec := by rw [List.map_map]; rfl
  have hmem : x' ∈ enumSolsFast.span xBase (free.map kerVec) := by
    rw [← hmem_pairs]; exact xorSub_mem_span xBase choose kerPairs
  obtain ⟨hfree_nd, hfree_mem⟩ :=
    forNat_filter_range 12 (fun i ↦ rref.any (fun (c, _) ↦ c == i)) [] (fun _ h ↦ by simp at h)
      List.nodup_nil
  have hfree_iff : ∀ i, i ∈ free ↔ i < 12 ∧ i ∉ rref.map Prod.fst := by
    intro i
    rw [hfree_mem i]
    simp only [List.mem_nil_iff, false_or, Bool.eq_false_iff, ne_eq, List.any_eq_true,
      beq_iff_eq, not_exists, List.mem_map, Prod.exists, exists_and_right, exists_eq_right]
  have hshl_lt12 : ∀ c : ℕ, c < 12 → 1 <<< c < 4096 := fun c hc ↦ by
    rw [Nat.shiftLeft_eq, one_mul]
    exact Nat.pow_lt_pow_right (by omega) hc
  have hker_lt : ∀ fc ∈ free, kerVec fc < 4096 := by
    intro fc hfc
    have hfold_lt : ∀ ps : List (ℕ × ℕ), (∀ pr ∈ ps, pr.1 < 12) →
        ∀ v, v < 4096 →
          (ps.foldl (fun (a : ℕ) (pr : ℕ × ℕ) ↦
            if ((pr.2 >>> fc) &&& 1) != 0 then a ||| (1 <<< pr.1) else a) v) < 4096 := by
      intro ps hps v hv
      induction ps generalizing v with
      | nil => exact hv
      | cons pr rest ih =>
        dsimp only [List.foldl_cons]
        apply ih (fun q hq ↦ hps q (List.mem_cons_of_mem pr hq))
        split_ifs
        · exact Nat.or_lt_two_pow (n := 12) hv (hshl_lt12 pr.1 (hps pr List.mem_cons_self))
        · exact hv
    exact hfold_lt rref (fun pr hpr ↦ (hrref.2.1 pr hpr).1) (1 <<< fc)
      (hshl_lt12 fc ((hfree_iff fc).mp hfc).1)
  have hxBase_lt : xBase < 4096 := by
    have hfold_lt : ∀ ps : List (ℕ × ℕ), (∀ pr ∈ ps, pr.1 < 12) →
        ∀ v, v < 4096 →
          (ps.foldl (fun a (p, rm) ↦
            if parity20 (rhsVec &&& rm) != 0 then a ||| (1 <<< p) else a) v) < 4096 := by
      intro ps hps v hv
      induction ps generalizing v with
      | nil => exact hv
      | cons pr rest ih =>
        rcases pr with ⟨p, rm⟩
        dsimp only [List.foldl_cons]
        apply ih (fun q hq ↦ hps q (List.mem_cons_of_mem (p, rm) hq))
        split_ifs
        · exact Nat.or_lt_two_pow (n := 12) hv (hshl_lt12 p (hps (p, rm) List.mem_cons_self))
        · exact hv
    exact hfold_lt rrefMasks (fun pr hpr ↦ by
      obtain ⟨⟨p, r⟩, hmem_r, rfl⟩ := List.mem_map.mp hpr
      exact (hrref.2.1 (p, r) hmem_r).1) 0 (by omega)
  have hx'_lt : x' < 4096 := by
    have hsub : ∀ ps : List (ℕ × ℕ), (∀ kv ∈ ps, kv.2 < 4096) →
        xorSub xBase choose ps < 4096 := by
      intro ps hps
      induction ps with
      | nil => exact hxBase_lt
      | cons kv rest ih =>
        rcases kv with ⟨fc, v⟩
        dsimp only [xorSub]
        split_ifs
        · exact Nat.xor_lt_two_pow (n := 12)
            (ih fun q hq ↦ hps q (List.mem_cons_of_mem (fc, v) hq))
            (hps (fc, v) List.mem_cons_self)
        · exact ih fun q hq ↦ hps q (List.mem_cons_of_mem (fc, v) hq)
    exact hsub kerPairs fun kv hkv ↦ by
      obtain ⟨fc, hfc, rfl⟩ := List.mem_map.mp hkv
      exact hker_lt fc hfc
  have hbit_rhs : ∀ (ps : List (ℕ × ℕ)) (j : ℕ) (b : Bool),
      ps.foldl (fun acc (fc, v) ↦ if choose fc then acc != v.testBit j else acc) b =
        (b != ps.foldl (fun acc (fc, v) ↦
          if choose fc then acc != v.testBit j else acc) false) := by
    intro ps j b
    induction ps generalizing b with
    | nil => simp
    | cons kv rest ih =>
      rcases kv with ⟨fc, v⟩
      dsimp only [List.foldl_cons]
      split_ifs
      · rw [ih (b != v.testBit j)]; conv_rhs => rw [ih (false != v.testBit j)]
        generalize (List.foldl (fun acc (fc, v) ↦
          if choose fc then acc != v.testBit j else acc) false rest) = r
        cases b <;> cases (v.testBit j) <;> cases r <;> rfl
      · exact ih b
  have hbit_xor_fold_comm : ∀ (l : List ℕ) (g : ℕ → Bool) (b c : Bool),
      l.foldl (fun acc i ↦ acc != g i) (b != c) =
        ((l.foldl (fun acc i ↦ acc != g i) b) != c) := by
    intro l g b c
    induction l generalizing b with
    | nil => rfl
    | cons a rs ih => dsimp only [List.foldl_cons]; rw [bool_bne_right_comm, ih]
  have hbit_xor_fold_perm : ∀ {l₁ l₂ : List ℕ} (g : ℕ → Bool) (b : Bool),
      l₁.Perm l₂ → l₁.foldl (fun acc i ↦ acc != g i) b = l₂.foldl (fun acc i ↦ acc != g i) b := by
    intro l₁ l₂ g b hp
    induction hp generalizing b with
    | nil => rfl
    | cons a _ ih => exact ih (b != g a)
    | swap _ _ _ => dsimp only [List.foldl_cons]; rw [bool_bne_right_comm]
    | trans _ _ ih₁ ih₂ => exact (ih₁ b).trans (ih₂ b)
  have hbit_xor_fold_false : ∀ (l : List ℕ) (g : ℕ → Bool),
      (∀ i ∈ l, g i = false) → l.foldl (fun acc i ↦ acc != g i) false = false := by
    intro l g hg
    induction l with
    | nil => rfl
    | cons a rs ih =>
      simp only [List.foldl_cons, hg a List.mem_cons_self, Bool.bne_false]
      exact ih fun i hi ↦ hg i (List.mem_cons_of_mem a hi)
  have hbit_xor_fold_single : ∀ (l : List ℕ) (g : ℕ → Bool) (j : ℕ),
      l.Nodup → j ∈ l → (∀ i ∈ l, i ≠ j → g i = false) →
      l.foldl (fun acc i ↦ acc != g i) false = g j := by
    intro l g j hnd hj hzero
    induction l with
    | nil => simp at hj
    | cons a rs ih =>
      rw [List.nodup_cons] at hnd
      dsimp only [List.foldl_cons]
      rcases List.mem_cons.mp hj with rfl | hj'
      · have hrs : rs.foldl (fun acc i ↦ acc != g i) false = false :=
          hbit_xor_fold_false rs g fun i hi ↦ hzero i (List.mem_cons_of_mem j hi)
            (fun h ↦ hnd.1 (h ▸ hi))
        rw [hbit_xor_fold_comm rs g false (g j), hrs, Bool.false_bne]
      · have hne : a ≠ j := fun h ↦ hnd.1 (h ▸ hj')
        rw [hzero a List.mem_cons_self hne, Bool.false_bne]
        exact ih hnd.2 hj' fun i hi hij ↦ hzero i (List.mem_cons_of_mem a hi) hij
  have heq : x' = x := by
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases hj12 : j < 12
    · have hker_pairs_tb :
          kerPairs.foldl (fun acc (fc, v) ↦ if choose fc then acc != v.testBit j else acc) false =
            free.foldl (fun acc fc ↦ acc != (choose fc && (kerVec fc).testBit j)) false := by
        dsimp only [kerPairs]
        suffices ∀ (ps : List ℕ) (b : Bool),
            (ps.map fun fc ↦ (fc, kerVec fc)).foldl
              (fun acc (fc, v) ↦ if choose fc then acc != v.testBit j else acc) b =
              ps.foldl (fun acc fc ↦ acc != (choose fc && (kerVec fc).testBit j)) b from
          this free false
        intro ps b
        induction ps generalizing b with
        | nil => rfl
        | cons a rest ih =>
          dsimp only [List.map_cons, List.foldl_cons]
          by_cases hca : choose a = true
          · simp [hca, ih]
          · simp [Bool.eq_false_iff.mpr hca, ih]
      by_cases hfree : j ∈ free
      · have hj_notin_rref : j ∉ rref.map Prod.fst := ((hfree_iff j).mp hfree).2
        have hj_notin_masks : j ∉ rrefMasks.map Prod.fst := by
          dsimp only [rrefMasks]; rwa [List.map_map]
        have hxBase_j : xBase.testBit j = false := by
          dsimp only [xBase]
          rw [testBit_foldl_cond_or_shl_notMem rrefMasks _ Prod.fst 0 j hj_notin_masks]
          simp
        have hker_j : ∀ fc ∈ free, (kerVec fc).testBit j = decide (j = fc) := fun fc _ ↦ by
          dsimp only [kerVec]
          rw [testBit_foldl_cond_or_shl_notMem rref _ Prod.fst (1 <<< fc) j hj_notin_rref]
          have := testBit_lor_shiftLeft_one 0 fc j
          simpa using this
        rw [testBit_xorSub, hbit_rhs, hxBase_j, Bool.false_bne, hker_pairs_tb]
        have hfold_eq :
            free.foldl (fun acc fc ↦ acc != (choose fc && (kerVec fc).testBit j)) false =
              free.foldl (fun acc fc ↦ acc != (choose fc && decide (j = fc))) false := by
          suffices ∀ (ps : List ℕ) (b : Bool),
              (∀ fc ∈ ps, (kerVec fc).testBit j = decide (j = fc)) →
              ps.foldl (fun acc fc ↦ acc != (choose fc && (kerVec fc).testBit j)) b =
                ps.foldl (fun acc fc ↦ acc != (choose fc && decide (j = fc))) b from
            this free false hker_j
          intro ps b hps
          induction ps generalizing b with
          | nil => rfl
          | cons a rest ih =>
            dsimp only [List.foldl_cons]
            rw [hps a List.mem_cons_self]
            exact ih _ fun fc hfc ↦ hps fc (List.mem_cons_of_mem a hfc)
        rw [hfold_eq, hbit_xor_fold_single free (fun fc ↦ choose fc && decide (j = fc)) j hfree_nd
          hfree (fun fc _ hne ↦ by simp [hne.symm])]
        simp [choose]
      · have hj_rref : j ∈ rref.map Prod.fst := by
          by_contra hnot; exact hfree ((hfree_iff j).mpr ⟨hj12, hnot⟩)
        obtain ⟨⟨p, r⟩, hpr_mem, hpr_eq⟩ := List.mem_map.mp hj_rref
        dsimp only at hpr_eq; subst hpr_eq
        have hrrefMasks_nd : (rrefMasks.map Prod.fst).Nodup := by
          dsimp only [rrefMasks]; rw [List.map_map]; exact hrref.1
        have hxBase_p : xBase.testBit p = (parity20 (rhsVec &&& (r >>> 12)) != 0) := by
          dsimp only [xBase]
          have hmem_m : (p, r >>> 12) ∈ rrefMasks := List.mem_map.mpr ⟨(p, r), hpr_mem, rfl⟩
          have htb := testBit_foldl_cond_or_shl_mem rrefMasks
            (fun pr : ℕ × ℕ ↦ parity20 (rhsVec &&& pr.2) != 0) Prod.fst 0 hrrefMasks_nd hmem_m
          simpa using htb
        have hker_p : ∀ fc ∈ free, (kerVec fc).testBit p = r.testBit fc := fun fc hfc ↦ by
          dsimp only [kerVec]
          have htb := testBit_foldl_cond_or_shl_mem rref
            (fun pr : ℕ × ℕ ↦ ((pr.2 >>> fc) &&& 1) != 0) Prod.fst (1 <<< fc) hrref.1 hpr_mem
          have hfc_ne : p ≠ fc := fun h ↦ hfree (h ▸ hfc)
          have hsh : (1 <<< fc).testBit p = false := by
            have := testBit_lor_shiftLeft_one 0 fc p
            simp only [Nat.zero_or, Nat.zero_testBit, Bool.false_or] at this
            rw [this, decide_eq_false hfc_ne]
          rw [htb, hsh, Bool.false_or, testBit_shiftRight_and_one]
        rw [testBit_xorSub, hbit_rhs, hxBase_p, hker_pairs_tb]
        have hfold_free :
            free.foldl (fun acc fc ↦ acc != (choose fc && (kerVec fc).testBit p)) false =
              free.foldl (fun acc fc ↦ acc != (x.testBit fc && r.testBit fc)) false := by
          suffices ∀ (ps : List ℕ) (b : Bool), (∀ fc ∈ ps, (kerVec fc).testBit p = r.testBit fc) →
              ps.foldl (fun acc fc ↦ acc != (choose fc && (kerVec fc).testBit p)) b =
                ps.foldl (fun acc fc ↦ acc != (x.testBit fc && r.testBit fc)) b from
            this free false hker_p
          intro ps b hps
          induction ps generalizing b with
          | nil => rfl
          | cons a rest ih =>
            dsimp only [List.foldl_cons]
            rw [hps a List.mem_cons_self]
            exact ih _ fun fc hfc ↦ hps fc (List.mem_cons_of_mem a hfc)
        rw [hfold_free]
        have hperm : (rref.map Prod.fst ++ free).Perm (List.range 12) := by
          refine (List.perm_ext_iff_of_nodup ?_ List.nodup_range).mpr fun i ↦ ?_
          · rw [List.nodup_append]
            refine ⟨hrref.1, hfree_nd, fun a ha b hb hab ↦ ?_⟩
            subst hab; exact ((hfree_iff a).mp hb).2 ha
          · simp only [List.mem_append, List.mem_range]
            constructor
            · rintro (hi | hi)
              · obtain ⟨pr, hpr, rfl⟩ := List.mem_map.mp hi
                exact (hrref.2.1 pr hpr).1
              · exact ((hfree_iff i).mp hi).1
            · intro hi
              by_cases him : i ∈ rref.map Prod.fst
              · exact Or.inl him
              · exact Or.inr ((hfree_iff i).mpr ⟨hi, him⟩)
        have hsat_p : (parity20 (rhsVec &&& (r >>> 12)) != 0) = (parity12 (x &&& r) != 0) := by
          rw [← hsat (p, r) hpr_mem]
        rw [hsat_p, parity12_eq_foldl_range (x &&& r), ← hbit_xor_fold_perm _ false hperm,
          List.foldl_append]
        have hpiv_fold : (rref.map Prod.fst).foldl
            (fun acc i ↦ acc != (x &&& r).testBit i) false = x.testBit p := by
          have hrp : r.testBit p = true := (hrref.2.1 (p, r) hpr_mem).2
          rw [hbit_xor_fold_single (rref.map Prod.fst) (fun i ↦ (x &&& r).testBit i) p hrref.1
            hj_rref (fun i hi hip ↦ ?_)]
          · simp [Nat.testBit_and, hrp]
          · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hi
            rw [Nat.testBit_and, hrref.2.2 (p, r) hpr_mem q hq hip, Bool.and_false]
        have hfree_fold_xr :
            free.foldl (fun acc i ↦ acc != (x &&& r).testBit i) (x.testBit p) =
              (x.testBit p != free.foldl (fun acc fc ↦ acc != (x.testBit fc && r.testBit fc))
                false) := by
          conv_lhs => rw [← Bool.false_bne (x.testBit p), hbit_xor_fold_comm]
          have hfl :
              free.foldl (fun acc i ↦ acc != (x &&& r).testBit i) false =
                free.foldl (fun acc fc ↦ acc != (x.testBit fc && r.testBit fc)) false := by
            suffices ∀ (ps : List ℕ) (b : Bool),
                ps.foldl (fun acc i ↦ acc != (x &&& r).testBit i) b =
                  ps.foldl (fun acc fc ↦ acc != (x.testBit fc && r.testBit fc)) b from
              this free false
            intro ps b
            induction ps generalizing b with
            | nil => rfl
            | cons a rest ih =>
              dsimp only [List.foldl_cons]
              rw [Nat.testBit_and, ih]
          rw [hfl]
          cases (x.testBit p) <;>
            cases (free.foldl (fun acc fc ↦ acc != (x.testBit fc && r.testBit fc)) false) <;> rfl
        rw [hpiv_fold, hfree_fold_xr]
        cases (x.testBit p) <;>
          cases (free.foldl (fun acc fc ↦ acc != (x.testBit fc && r.testBit fc)) false) <;> rfl
    · have hge : 12 ≤ j := Nat.le_of_not_lt hj12
      have hpow : 4096 ≤ 2 ^ j := by
        change 2 ^ 12 ≤ 2 ^ j; exact Nat.pow_le_pow_right (by decide) hge
      have h1 := Nat.testBit_lt_two_pow (lt_of_lt_of_le hx'_lt hpow)
      have h2 := Nat.testBit_lt_two_pow (lt_of_lt_of_le hx hpow)
      rw [h1, h2]
  exact heq ▸ hmem

end Papers.arxiv_2310_10162
