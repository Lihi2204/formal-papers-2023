module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sándor Kisfaludi-Bak, Geert van Wordragen,
   "A Quadtree, a Steiner Spanner, and Approximate Nearest Neighbours in Hyperbolic Space",
   arXiv:2305.01356, https://arxiv.org/abs/2305.01356, DOI:
   https://doi.org/10.20382/jocg.v16i2a5. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_01356.Covering

import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Log

/-!
# Cost-Tracked Real-RAM Model and `O(1)` 1D 2-Adic Grid Separation Scales

This module provides the primitive-operation-counted Real-RAM computation monad `RealRAM`,
precomputed cyclic modular inverse-power tables `Inv2PowTable n` for odd `n`, and `O(1)`-operation
algorithms for computing exact 1D separation scales in both unshifted dyadic grids (`r = 0`) and
coherent 2-adic shifted grids (`0 < r < n`), supporting `LOrder` (Lemma `lem:lorder`) and
`Applications` (Theorem `thm:applications`).

## Main definitions

* `RealRAM`: cost-tracked Real-RAM monad charging every primitive arithmetic, floor, `log₂`,
  `2^·`, bitwise `XOR`, comparison, and array lookup.
* `Inv2PowTable`, `buildInv2PowTableOp`, `fastShiftLiftOp`: `O(n)`-space table of
  `2^{-t} mod n` enabling `O(1)` evaluation of `shiftLift n r M`.
* `gridIdx`, `sepScaleUnshiftedOp`, `sepScaleShiftedOp`: 1D shifted dyadic grid index and `O(1)`
  separation-scale evaluators.

## Main results

* `buildInv2PowTableOp_cost`, `fastShiftLiftOp_eq_shiftLift`, `fastShiftLiftOp_cost`: exactness
  and `O(n)` build / `O(1)` lookup bounds.
* `sepScaleUnshiftedOp_spec`, `sepScaleUnshiftedOp_cost`, `sepScaleShiftedOp_spec`,
  `sepScaleShiftedOp_cost_le`: exact 1D separation scales in `O(1)` Real-RAM operations.
-/

public section

namespace Papers.arxiv_2305_01356

/-! ### Cost-tracked Real-RAM model and modular inverse-power tables -/

section RealRAMModel

/-- A cost-tracked Real-RAM computation returning `val : α` while structurally charging `cost : ℕ`
primitive Real-RAM operations (arithmetic, floor, `log₂`, `2^·`, `√`, bitwise `XOR`, comparisons,
and `O(1)` array lookups). -/
@[ext]
structure RealRAM (α : Type*) where
  /-- Output value of the computation. -/
  val : α
  /-- Number of primitive Real-RAM operations executed. -/
  cost : ℕ

namespace RealRAM

/-- Pure zero-cost Real-RAM value. -/
@[expose] def pure {α : Type*} (a : α) : RealRAM α := ⟨a, 0⟩

/-- Sequential composition of Real-RAM computations, summing their primitive operation costs. -/
@[expose] def bind {α β : Type*} (m : RealRAM α) (f : α → RealRAM β) : RealRAM β :=
  let r := f m.val
  ⟨r.val, m.cost + r.cost⟩

/-- A single primitive Real-RAM operation costing `1` unit. -/
@[expose] def op {α : Type*} (a : α) : RealRAM α := ⟨a, 1⟩

/-- Execute `m` and add `k` units of accounting cost. -/
@[expose] def tick {α : Type*} (k : ℕ) (m : RealRAM α) : RealRAM α := ⟨m.val, m.cost + k⟩

instance : Monad RealRAM where
  pure := RealRAM.pure
  bind := RealRAM.bind

@[simp]
theorem pure_val {α : Type*} (a : α) : (Pure.pure a : RealRAM α).val = a := rfl

@[simp]
theorem pure_cost {α : Type*} (a : α) : (Pure.pure a : RealRAM α).cost = 0 := rfl

@[simp]
theorem bind_val {α β : Type*} (m : RealRAM α) (f : α → RealRAM β) :
    (RealRAM.bind m f).val = (f m.val).val := rfl

@[simp]
theorem bind_cost {α β : Type*} (m : RealRAM α) (f : α → RealRAM β) :
    (RealRAM.bind m f).cost = m.cost + (f m.val).cost := rfl

@[simp]
theorem op_bind_val {α β : Type*} (a : α) (f : α → RealRAM β) :
    (RealRAM.bind (op a) f).val = (f a).val := rfl

@[simp]
theorem op_bind_cost {α β : Type*} (a : α) (f : α → RealRAM β) :
    (RealRAM.bind (op a) f).cost = 1 + (f a).cost := rfl

@[simp]
theorem op_val {α : Type*} (a : α) : (op a).val = a := rfl

@[simp]
theorem op_cost {α : Type*} (a : α) : (op a).cost = 1 := rfl

@[simp]
theorem tick_val {α : Type*} (k : ℕ) (m : RealRAM α) : (tick k m).val = m.val := rfl

@[simp]
theorem tick_cost {α : Type*} (k : ℕ) (m : RealRAM α) : (tick k m).cost = m.cost + k := rfl

@[simp]
theorem ite_val {α : Type*} (c : Prop) [Decidable c] (t f : RealRAM α) :
    (if c then t else f).val = if c then t.val else f.val := by
  split_ifs <;> rfl

@[simp]
theorem ite_cost {α : Type*} (c : Prop) [Decidable c] (t f : RealRAM α) :
    (if c then t else f).cost = if c then t.cost else f.cost := by
  split_ifs <;> rfl

end RealRAM

/-- Precomputed cyclic table of `2^{-t} mod n` (`0 ≤ t < ord`) for an odd modulus `n`, occupying
`≤ n` words of space and supporting `O(1)` lookup of `2^{-M} mod n` for any `M : ℕ`. -/
@[ext]
structure Inv2PowTable (n : ℕ) where
  /-- Cyclic entries `entries[t] = ((n + 1) / 2)^t % n`. -/
  entries : Array ℕ
  /-- The table is nonempty. -/
  size_pos : 0 < entries.size
  /-- Table size is at most `n`. -/
  size_le : entries.size ≤ n
  /-- Exact inverse-power invariant modulo `n` for every `M : ℕ`. -/
  mul_two_pow_mod : ∀ M : ℕ, (2 ^ M * entries.getD (M % entries.size) 0) % n = 1 % n

private def buildInv2PowLoop (n inv2 : ℕ) : ℕ → ℕ → Array ℕ → RealRAM (Array ℕ)
  | 0, _, acc => pure acc
  | fuel + 1, cur, acc =>
    if cur = 1 % n then
      RealRAM.tick 1 (pure acc)
    else
      RealRAM.tick 4 (buildInv2PowLoop n inv2 fuel ((cur * inv2) % n) (acc.push cur))

private theorem buildInv2PowLoop_cost_le (n inv2 fuel cur : ℕ) (acc : Array ℕ) :
    (buildInv2PowLoop n inv2 fuel cur acc).cost ≤ 4 * fuel := by
  induction fuel generalizing cur acc with
  | zero => simp [buildInv2PowLoop]
  | succ fuel ih =>
    simp only [buildInv2PowLoop, RealRAM.ite_cost, RealRAM.tick_cost, RealRAM.pure_cost]
    split_ifs
    · omega
    · have h := ih ((cur * inv2) % n) (acc.push cur)
      omega

private theorem buildInv2PowLoop_props (n inv2 : ℕ) :
    ∀ (fuel : ℕ) (cur : ℕ) (acc : Array ℕ),
      (∀ t (ht : t < acc.size), acc[t] = inv2 ^ t % n) →
      cur = inv2 ^ acc.size % n →
      let res := (buildInv2PowLoop n inv2 fuel cur acc).val
      acc.size ≤ res.size ∧
      res.size ≤ acc.size + fuel ∧
      (∀ t (ht : t < res.size), res[t] = inv2 ^ t % n) ∧
      ((∃ ord, acc.size ≤ ord ∧ ord < acc.size + fuel ∧ inv2 ^ ord % n = 1 % n) →
        inv2 ^ res.size % n = 1 % n) := by
  intro fuel
  induction fuel with
  | zero =>
    intro cur acc hacc _
    refine ⟨le_rfl, le_rfl, hacc, ?_⟩
    rintro ⟨ord, h1, h2, _⟩; omega
  | succ fuel ih =>
    intro cur acc hacc hcur
    simp only [buildInv2PowLoop, RealRAM.ite_val, RealRAM.tick_val, RealRAM.pure_val]
    by_cases hdone : cur = 1 % n
    · simp only [hdone, ↓reduceIte]
      refine ⟨le_rfl, by omega, hacc, fun _ ↦ hcur ▸ hdone⟩
    · simp only [hdone, ↓reduceIte]
      have hacc' : ∀ t (ht : t < (acc.push cur).size), (acc.push cur)[t] = inv2 ^ t % n := by
        intro t ht
        rw [Array.size_push] at ht
        by_cases hlt : t < acc.size
        · rw [Array.getElem_push_lt hlt]; exact hacc t hlt
        · have heq : t = acc.size := by omega
          subst heq
          rw [Array.getElem_push_eq]; exact hcur
      have hcur' : (cur * inv2) % n = inv2 ^ (acc.push cur).size % n := by
        rw [Array.size_push, hcur, Nat.mod_mul_mod, pow_succ]
      obtain ⟨h1, h2, h3, h4⟩ := ih ((cur * inv2) % n) (acc.push cur) hacc' hcur'
      rw [Array.size_push] at h1 h2 h4
      refine ⟨by omega, by omega, h3, ?_⟩
      rintro ⟨ord, hlo, hhi, hpow⟩
      have hne : ord ≠ acc.size := by
        intro heq; subst heq; exact hdone (hcur.trans hpow)
      exact h4 ⟨ord, by omega, by omega, hpow⟩

private theorem buildInv2PowLoop_size_le_of_period (n inv2 m0 : ℕ) (hm0 : inv2 ^ m0 % n = 1 % n) :
    ∀ (fuel cur : ℕ) (acc : Array ℕ),
      acc.size ≤ m0 →
      cur = inv2 ^ acc.size % n →
      (buildInv2PowLoop n inv2 fuel cur acc).val.size ≤ m0 := by
  intro fuel
  induction fuel with
  | zero => intro _ acc hle _; simpa [buildInv2PowLoop] using hle
  | succ fuel ih =>
    intro cur acc hle hcur
    simp only [buildInv2PowLoop, RealRAM.ite_val, RealRAM.tick_val, RealRAM.pure_val]
    by_cases hdone : cur = 1 % n
    · simp only [hdone, ↓reduceIte]; exact hle
    · simp only [hdone, ↓reduceIte]
      have hne : acc.size ≠ m0 := by
        intro heq; rw [heq] at hcur; exact hdone (hcur.trans hm0)
      have hle' : (acc.push cur).size ≤ m0 := by rw [Array.size_push]; omega
      have hcur' : (cur * inv2) % n = inv2 ^ (acc.push cur).size % n := by
        rw [Array.size_push, hcur, Nat.mod_mul_mod, pow_succ]
      exact ih ((cur * inv2) % n) (acc.push cur) hle' hcur'

private theorem exists_inv2_order {n : ℕ} (hn_odd : Odd n) :
    ∃ ord, 1 ≤ ord ∧ ord ≤ n ∧ ((n + 1) / 2) ^ ord % n = 1 % n := by
  have hn_pos : 0 < n := by obtain ⟨k, rfl⟩ := hn_odd; omega
  set inv2 : ℕ := (n + 1) / 2
  have h2inv : 2 * inv2 = n + 1 := by obtain ⟨k, rfl⟩ := hn_odd; omega
  have hcop : Nat.Coprime inv2 n := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have hd1 : Nat.gcd inv2 n ∣ 2 * inv2 := dvd_mul_of_dvd_right (Nat.gcd_dvd_left inv2 n) 2
    have hd2 : Nat.gcd inv2 n ∣ n := Nat.gcd_dvd_right inv2 n
    have hd3 : Nat.gcd inv2 n ∣ 1 := by
      rw [h2inv] at hd1
      exact (Nat.dvd_add_right hd2).mp hd1
    exact Nat.dvd_one.mp hd3
  let f : Fin (n + 1) → Fin n := fun t ↦ ⟨inv2 ^ t.val % n, Nat.mod_lt _ hn_pos⟩
  have hnot_inj : ¬ Function.Injective f := by
    intro hinj
    have hcard := Fintype.card_le_of_injective f hinj
    simp only [Fintype.card_fin] at hcard
    omega
  rw [Function.Injective] at hnot_inj
  push Not at hnot_inj
  obtain ⟨a, b, hfab, hne⟩ := hnot_inj
  have hab : a.val ≠ b.val := fun h ↦ hne (Fin.ext h)
  wlog hlt : a.val < b.val generalizing a b
  · exact this b a hfab.symm hne.symm hab.symm (by omega)
  refine ⟨b.val - a.val, by omega, by omega, ?_⟩
  have hmod : inv2 ^ a.val ≡ inv2 ^ b.val [MOD n] := congrArg Fin.val hfab
  have hsplit : inv2 ^ b.val = inv2 ^ a.val * inv2 ^ (b.val - a.val) := by
    rw [← pow_add, Nat.add_sub_cancel' hlt.le]
  rw [hsplit] at hmod
  have hmod' : inv2 ^ a.val * 1 ≡ inv2 ^ a.val * inv2 ^ (b.val - a.val) [MOD n] := by
    simpa [mul_one] using hmod
  have hcancel := Nat.ModEq.cancel_left_of_coprime (hcop.pow_left a.val).symm hmod'
  exact hcancel.symm

/-- Build `Inv2PowTable n` for any odd `n` in at most `4 * n + 4` Real-RAM operations and at most
`n` words of space. -/
def buildInv2PowTableOp {n : ℕ} (hn_odd : Odd n) : RealRAM (Inv2PowTable n) :=
  let inv2 : ℕ := (n + 1) / 2
  let loopRes := buildInv2PowLoop n inv2 n (inv2 % n) #[1 % n]
  let arr := loopRes.val
  have hacc0 : ∀ t (ht : t < #[1 % n].size), #[1 % n][t] = inv2 ^ t % n := by
    intro t ht
    have ht0 : t = 0 := by simp at ht; omega
    subst ht0; simp
  have hcur0 : inv2 % n = inv2 ^ #[1 % n].size % n := by simp
  have hprops := buildInv2PowLoop_props n inv2 n (inv2 % n) #[1 % n] hacc0 hcur0
  have hlo : #[1 % n].size ≤ arr.size := hprops.1
  have hentry : ∀ t (ht : t < arr.size), arr[t] = inv2 ^ t % n := hprops.2.2.1
  have hord := hprops.2.2.2
  have hex_ord := exists_inv2_order hn_odd
  have hperiod : inv2 ^ arr.size % n = 1 % n := by
    obtain ⟨ord, hord_lo, hord_hi, hord_eq⟩ := hex_ord
    exact hord ⟨ord, by simp; omega, by simp; omega, hord_eq⟩
  have hsize_le : arr.size ≤ n := by
    obtain ⟨ord, hord_lo, hord_hi, hord_eq⟩ := hex_ord
    exact (buildInv2PowLoop_size_le_of_period n inv2 ord hord_eq n (inv2 % n) #[1 % n]
      (by simp; omega) hcur0).trans hord_hi
  ⟨{
    entries := arr
    size_pos := by simp at hlo; omega
    size_le := hsize_le
    mul_two_pow_mod := fun M ↦ by
      have hsize_pos : 0 < arr.size := by simp at hlo; omega
      have hmod_lt : M % arr.size < arr.size := Nat.mod_lt M hsize_pos
      have hget : arr.getD (M % arr.size) 0 = inv2 ^ (M % arr.size) % n := by
        simp only [Array.getD, hmod_lt, ↓reduceDIte]
        exact hentry (M % arr.size) hmod_lt
      rw [hget, Nat.mul_mod_mod]
      have h2inv : (2 * inv2) % n = 1 % n := by
        have h1 : 2 * inv2 = n + 1 := by obtain ⟨k, rfl⟩ := hn_odd; omega
        rw [h1, Nat.add_mod_left]
      have hpow_period : ∀ q : ℕ, inv2 ^ (arr.size * q) % n = 1 % n := by
        intro q
        induction q with
        | zero => simp
        | succ q ih =>
          rw [Nat.mul_succ, pow_add, Nat.mul_mod, ih, hperiod, ← Nat.mul_mod, one_mul]
      have hinvM : inv2 ^ M % n = inv2 ^ (M % arr.size) % n := by
        conv_lhs => rw [← Nat.div_add_mod M arr.size]
        rw [pow_add, Nat.mul_mod, hpow_period (M / arr.size), ← Nat.mul_mod, one_mul]
      calc (2 ^ M * inv2 ^ (M % arr.size)) % n
          = ((2 ^ M % n) * (inv2 ^ (M % arr.size) % n)) % n := Nat.mul_mod _ _ _
        _ = ((2 ^ M % n) * (inv2 ^ M % n)) % n := by rw [hinvM]
        _ = (2 ^ M * inv2 ^ M) % n := (Nat.mul_mod _ _ _).symm
        _ = (2 * inv2) ^ M % n := by rw [mul_pow]
        _ = ((2 * inv2) % n) ^ M % n := Nat.pow_mod _ _ _
        _ = (1 % n) ^ M % n := by rw [h2inv]
        _ = 1 ^ M % n := (Nat.pow_mod 1 M n).symm
        _ = 1 % n := by rw [one_pow]
  }, 4 + loopRes.cost⟩

theorem buildInv2PowTableOp_cost {n : ℕ} (hn_odd : Odd n) :
    (buildInv2PowTableOp hn_odd).cost ≤ 4 * n + 4 := by
  simp only [buildInv2PowTableOp]
  have h := buildInv2PowLoop_cost_le n ((n + 1) / 2) n (((n + 1) / 2) % n) #[1 % n]
  omega

/-- Constant-size precomputed `Inv2PowTable 3` (`entries = #[1, 2]`) for vertical 2-adic shifts. -/
def inv2PowTable3 : Inv2PowTable 3 :=
  (buildInv2PowTableOp (n := 3) ⟨1, rfl⟩).val

/-- Compute `shiftLift n r M` in `10` Real-RAM operations using `tbl : Inv2PowTable n`. -/
def fastShiftLiftOp {n : ℕ} (tbl : Inv2PowTable n) (r M : ℕ) : RealRAM ℕ :=
  let inv2M := tbl.entries.getD (M % tbl.entries.size) 0
  let c := ((n - r) * inv2M) % n
  let p2 := 2 ^ M
  ⟨((c * p2 + r) / n) % p2, 10⟩

theorem fastShiftLiftOp_cost {n : ℕ} (tbl : Inv2PowTable n) (r M : ℕ) :
    (fastShiftLiftOp tbl r M).cost = 10 := by
  rfl

theorem fastShiftLiftOp_eq_shiftLift {n : ℕ} (hn_odd : Odd n) (tbl : Inv2PowTable n)
    {r : ℕ} (hr : r < n) (M : ℕ) :
    (fastShiftLiftOp tbl r M).val = shiftLift n r M := by
  simp only [fastShiftLiftOp]
  set inv2M := tbl.entries.getD (M % tbl.entries.size) 0
  set c := ((n - r) * inv2M) % n
  set num := c * 2 ^ M + r
  set a := (num / n) % 2 ^ M
  have hmul_mod : (2 ^ M * inv2M) % n = 1 % n := tbl.mul_two_pow_mod M
  have hdvd : n ∣ num := by
    rw [Nat.dvd_iff_mod_eq_zero]
    have h1 : (c * 2 ^ M) % n = (n - r) % n := by
      calc (c * 2 ^ M) % n
          = (((n - r) * inv2M) * 2 ^ M) % n := Nat.mod_mul_mod _ _ _
        _ = ((n - r) * (2 ^ M * inv2M)) % n := by ring_nf
        _ = (((n - r) % n) * ((2 ^ M * inv2M) % n)) % n := Nat.mul_mod _ _ _
        _ = (((n - r) % n) * (1 % n)) % n := by rw [hmul_mod]
        _ = ((n - r) * 1) % n := (Nat.mul_mod _ _ _).symm
        _ = (n - r) % n := by rw [mul_one]
    calc num % n
        = ((c * 2 ^ M) % n + r % n) % n := Nat.add_mod _ _ _
      _ = ((n - r) % n + r % n) % n := by rw [h1]
      _ = ((n - r) + r) % n := (Nat.add_mod _ _ _).symm
      _ = n % n := by rw [Nat.sub_add_cancel hr.le]
      _ = 0 := Nat.mod_self n
  have hna : n * a ≡ r [MOD 2 ^ M] := by
    have hq : n * (num / n) = num := Nat.mul_div_cancel' hdvd
    have hcongr1 : n * a ≡ n * (num / n) [MOD 2 ^ M] :=
      Nat.ModEq.mul_left n (Nat.mod_modEq (num / n) (2 ^ M))
    have hcongr2 : num ≡ r [MOD 2 ^ M] := by
      change (c * 2 ^ M + r) % 2 ^ M = r % 2 ^ M
      rw [Nat.mul_add_mod_self_right]
    exact hcongr1.trans (by rw [hq]; exact hcongr2)
  have hshift := shiftLift_congr hn_odd r M
  have hboth : n * a ≡ n * shiftLift n r M [MOD 2 ^ M] := hna.trans hshift.symm
  have hcop : Nat.Coprime (2 ^ M) n := (Nat.coprime_two_left.mpr hn_odd).pow_left M
  have heq_mod := Nat.ModEq.cancel_left_of_coprime hcop hboth
  rw [Nat.ModEq, Nat.mod_eq_of_lt (Nat.mod_lt _ (by positivity)),
    Nat.mod_eq_of_lt (shiftLift_lt n r M)] at heq_mod
  exact heq_mod

end RealRAMModel

/-! ### 1D shifted dyadic grid indices and `O(1)` separation-scale computation -/

section OneDimGrid

/-- 1D shifted dyadic grid cell index at scale `m ∈ ℤ` for odd modulus `n` and shift index `r`. -/
@[expose] noncomputable def gridIdx (n r : ℕ) (m : ℤ) (u : ℝ) : ℤ :=
  ⌊(u - dyadicShift n r m) / (2 : ℝ) ^ m⌋

theorem gridIdx_eq_floor (n r : ℕ) (m : ℤ) (u : ℝ) :
    gridIdx n r m u = ⌊(u - dyadicShift n r m) / (2 : ℝ) ^ m⌋ :=
  rfl

theorem gridIdx_zero_shift (n : ℕ) (m : ℤ) (u : ℝ) :
    gridIdx n 0 m u = ⌊u / (2 : ℝ) ^ m⌋ := by
  simp only [gridIdx, dyadicShift_zero, sub_zero]

theorem gridIdx_of_nonneg (n r : ℕ) {m : ℤ} (hm : 0 ≤ m) (u : ℝ) :
    gridIdx n r m u =
      ⌊(u - ((shiftLift n r m.toNat : ℝ) - (r : ℝ) / (n : ℝ))) / (2 : ℝ) ^ m⌋ := by
  simp only [gridIdx, dyadicShift_of_nonneg n r hm]

theorem gridIdx_of_neg (n r : ℕ) {m : ℤ} (hm : m < 0) (u : ℝ) :
    gridIdx n r m u = ⌊(u + (r : ℝ) / (n : ℝ)) / (2 : ℝ) ^ m⌋ := by
  simp only [gridIdx, dyadicShift_of_neg n r hm, sub_neg_eq_add]

theorem gridIdx_mono (n r : ℕ) (m : ℤ) {u v : ℝ} (h : u ≤ v) :
    gridIdx n r m u ≤ gridIdx n r m v := by
  apply Int.floor_mono
  exact div_le_div_of_nonneg_right (by linarith) (zpow_pos (by norm_num) m).le

theorem floor_div_two_pow_eq_ediv (x : ℝ) (t : ℕ) :
    ⌊x / (2 : ℝ) ^ t⌋ = ⌊x⌋ / (2 ^ t : ℤ) := by
  have h2t_pos : (0 : ℝ) < (2 : ℝ) ^ t := by positivity
  have h2t_zpos : (0 : ℤ) < (2 ^ t : ℤ) := by positivity
  rw [Int.floor_eq_iff, le_div_iff₀ h2t_pos, div_lt_iff₀ h2t_pos]
  set g := ⌊x⌋
  have hdm : g = (2 ^ t : ℤ) * (g / (2 ^ t : ℤ)) + g % (2 ^ t : ℤ) :=
    (Int.mul_ediv_add_emod g (2 ^ t : ℤ)).symm
  have hrem_nn : 0 ≤ g % (2 ^ t : ℤ) := Int.emod_nonneg g h2t_zpos.ne'
  have hrem_lt : g % (2 ^ t : ℤ) < (2 ^ t : ℤ) := Int.emod_lt_of_pos g h2t_zpos
  have hlo_z : (g / (2 ^ t : ℤ)) * (2 ^ t : ℤ) ≤ g := by nlinarith
  have hhi_z : g + 1 ≤ (g / (2 ^ t : ℤ) + 1) * (2 ^ t : ℤ) := by nlinarith
  have hlo_r : ((g / (2 ^ t : ℤ) : ℤ) : ℝ) * (2 : ℝ) ^ t ≤ (g : ℝ) := by exact_mod_cast hlo_z
  have hhi_r : (g : ℝ) + 1 ≤ (((g / (2 ^ t : ℤ) : ℤ) : ℝ) + 1) * (2 : ℝ) ^ t := by
    exact_mod_cast hhi_z
  exact ⟨hlo_r.trans (Int.floor_le x), (Int.lt_floor_add_one x).trans_le hhi_r⟩

theorem gridIdx_succ_of_shift_eq {n r : ℕ} {m : ℤ}
    (hsh : dyadicShift n r (m + 1) = dyadicShift n r m) (u : ℝ) :
    gridIdx n r (m + 1) u = gridIdx n r m u / 2 := by
  have h2m1 : (2 : ℝ) ^ (m + 1) = 2 * (2 : ℝ) ^ m := by
    rw [zpow_add_one₀ two_ne_zero]; ring
  simp only [gridIdx, hsh, h2m1]
  rw [mul_comm (2 : ℝ) ((2 : ℝ) ^ m), ← div_div]
  simpa using floor_div_two_pow_eq_ediv ((u - dyadicShift n r m) / (2 : ℝ) ^ m) 1

theorem gridIdx_succ_of_shift_add {n r : ℕ} {m : ℤ}
    (hsh : dyadicShift n r (m + 1) = dyadicShift n r m + (2 : ℝ) ^ m) (u : ℝ) :
    gridIdx n r (m + 1) u = (gridIdx n r m u - 1) / 2 := by
  have h2m : (0 : ℝ) < (2 : ℝ) ^ m := zpow_pos (by norm_num) m
  have h2m1 : (2 : ℝ) ^ (m + 1) = 2 * (2 : ℝ) ^ m := by
    rw [zpow_add_one₀ two_ne_zero]; ring
  simp only [gridIdx, hsh, h2m1]
  have hsub_div : (u - (dyadicShift n r m + (2 : ℝ) ^ m)) / (2 * (2 : ℝ) ^ m) =
      ((u - dyadicShift n r m) / (2 : ℝ) ^ m - 1) / 2 := by
    field_simp [h2m.ne']
    ring
  rw [hsub_div]
  simpa [Int.floor_sub_one] using
    floor_div_two_pow_eq_ediv ((u - dyadicShift n r m) / (2 : ℝ) ^ m - 1) 1

theorem gridIdx_neg_div_two_pow (n r : ℕ) {ℓ : ℤ} (hℓ : ℓ < 0) (u : ℝ) :
    gridIdx n r ℓ u / (2 ^ (-ℓ).toNat : ℤ) = gridIdx n r 0 u := by
  have hm_eq : ℓ = -((-ℓ).toNat : ℤ) := by omega
  have hβ : dyadicShift n r ℓ = dyadicShift n r 0 := by
    rw [dyadicShift_of_neg n r hℓ, dyadicShift_of_nonneg n r le_rfl]
    simp [shiftLift_zero_step]
  simp only [gridIdx, hβ, zpow_zero, div_one]
  have h1 : (u - dyadicShift n r 0) / (2 : ℝ) ^ ℓ =
      (u - dyadicShift n r 0) * (2 : ℝ) ^ (-ℓ).toNat := by
    conv_lhs => rw [hm_eq]
    rw [zpow_neg, zpow_natCast, div_inv_eq_mul]
  rw [h1]
  have h2 := floor_div_two_pow_eq_ediv
    ((u - dyadicShift n r 0) * (2 : ℝ) ^ (-ℓ).toNat) (-ℓ).toNat
  have hpow_ne : (2 : ℝ) ^ (-ℓ).toNat ≠ 0 := by positivity
  rw [mul_div_cancel_right₀ _ hpow_ne] at h2
  exact h2.symm

theorem gridIdx_step_eq (n r : ℕ) (m : ℤ) :
    ∃ c : ℤ, (c = 0 ∨ c = 1) ∧
      ∀ u : ℝ, gridIdx n r (m + 1) u = (gridIdx n r m u - c) / 2 := by
  have h2m : (0 : ℝ) < (2 : ℝ) ^ m := zpow_pos (by norm_num) m
  have h2m1 : (2 : ℝ) ^ (m + 1) = 2 * (2 : ℝ) ^ m := by
    rw [zpow_add_one₀ two_ne_zero]; ring
  rcases dyadicShift_step n r m with hstep | hstep
  · refine ⟨0, Or.inl rfl, fun u ↦ ?_⟩
    have hsh : dyadicShift n r (m + 1) = dyadicShift n r m := by linarith
    simp only [gridIdx, hsh, sub_zero, h2m1]
    rw [mul_comm (2 : ℝ) ((2 : ℝ) ^ m), ← div_div]
    simpa using floor_div_two_pow_eq_ediv ((u - dyadicShift n r m) / (2 : ℝ) ^ m) 1
  · refine ⟨1, Or.inr rfl, fun u ↦ ?_⟩
    have hsh : dyadicShift n r (m + 1) = dyadicShift n r m + (2 : ℝ) ^ m := by linarith
    simp only [gridIdx, hsh, h2m1]
    have hsub_div : (u - (dyadicShift n r m + (2 : ℝ) ^ m)) / (2 * (2 : ℝ) ^ m) =
        ((u - dyadicShift n r m) / (2 : ℝ) ^ m - 1) / 2 := by
      field_simp [h2m.ne']
      ring
    rw [hsub_div]
    simpa [Int.floor_sub_one] using
      floor_div_two_pow_eq_ediv ((u - dyadicShift n r m) / (2 : ℝ) ^ m - 1) 1

theorem gridIdx_eq_of_le {n r : ℕ} {m₁ m₂ : ℤ} {u v : ℝ} (hle : m₁ ≤ m₂)
    (heq : gridIdx n r m₁ u = gridIdx n r m₁ v) :
    gridIdx n r m₂ u = gridIdx n r m₂ v := by
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hle)
  have hm₂ : m₂ = m₁ + (k : ℤ) := by omega
  subst hm₂
  clear hle hk
  induction k with
  | zero => simpa using heq
  | succ k ih =>
    have hadd : m₁ + ((k + 1 : ℕ) : ℤ) = (m₁ + (k : ℤ)) + 1 := by push_cast; ring
    rw [hadd]
    obtain ⟨c, _, hc⟩ := gridIdx_step_eq n r (m₁ + (k : ℤ))
    rw [hc u, hc v, ih]

theorem gridIdx_ne_of_le {n r : ℕ} {m₁ m₂ : ℤ} {u v : ℝ} (hle : m₁ ≤ m₂)
    (hne : gridIdx n r m₂ u ≠ gridIdx n r m₂ v) :
    gridIdx n r m₁ u ≠ gridIdx n r m₁ v :=
  fun heq ↦ hne (gridIdx_eq_of_le hle heq)

theorem gridIdx_lt_iff_of_ne {n r : ℕ} {m : ℤ} {u v : ℝ}
    (hne : gridIdx n r m u ≠ gridIdx n r m v) :
    gridIdx n r m u < gridIdx n r m v ↔ u < v := by
  constructor
  · intro hlt
    by_contra hge
    exact not_le.mpr hlt (gridIdx_mono n r m (not_lt.mp hge))
  · intro hlt
    exact lt_of_le_of_ne (gridIdx_mono n r m hlt.le) hne

theorem exists_gridIdx_ne {n r : ℕ} {u v : ℝ} (huv : u ≠ v) :
    ∃ m : ℤ, gridIdx n r m u ≠ gridIdx n r m v := by
  have hpos : 0 < |u - v| := abs_pos.mpr (sub_ne_zero.mpr huv)
  set m : ℤ := ⌊Real.logb 2 |u - v|⌋
  refine ⟨m, fun heq ↦ ?_⟩
  have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := zpow_pos (by norm_num) m
  have h2m_le : (2 : ℝ) ^ m ≤ |u - v| := by
    calc (2 : ℝ) ^ m = (2 : ℝ) ^ (m : ℝ) := (Real.rpow_intCast 2 m).symm
      _ ≤ (2 : ℝ) ^ Real.logb 2 |u - v| :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (Int.floor_le _)
      _ = |u - v| := Real.rpow_logb (by norm_num) (by norm_num) hpos
  set g := gridIdx n r m u
  have hu_lo : (g : ℝ) * (2 : ℝ) ^ m ≤ u - dyadicShift n r m :=
    (le_div_iff₀ h2m_pos).mp (Int.floor_le _)
  have hu_hi : u - dyadicShift n r m < ((g : ℝ) + 1) * (2 : ℝ) ^ m :=
    (div_lt_iff₀ h2m_pos).mp (Int.lt_floor_add_one _)
  have hv_lo : (g : ℝ) * (2 : ℝ) ^ m ≤ v - dyadicShift n r m := by
    have : g = gridIdx n r m v := heq
    rw [this]; exact (le_div_iff₀ h2m_pos).mp (Int.floor_le _)
  have hv_hi : v - dyadicShift n r m < ((g : ℝ) + 1) * (2 : ℝ) ^ m := by
    have : g = gridIdx n r m v := heq
    rw [this]; exact (div_lt_iff₀ h2m_pos).mp (Int.lt_floor_add_one _)
  have habs_lt : |u - v| < (2 : ℝ) ^ m := by
    rw [abs_lt]; constructor <;> linarith
  linarith

private theorem nat_div_two_pow_eq_iff_xor {A B t : ℕ} (hne : A ≠ B) :
    A / 2 ^ t = B / 2 ^ t ↔ Nat.log 2 (A ^^^ B) + 1 ≤ t := by
  have hxor_ne : A ^^^ B ≠ 0 := by
    intro h0
    apply hne
    apply Nat.eq_of_testBit_eq
    intro i
    have hi := congrArg (fun x ↦ x.testBit i) h0
    rw [Nat.testBit_xor, Nat.zero_testBit] at hi
    cases hA : A.testBit i <;> cases hB : B.testBit i <;> simp_all
  have hbit : A / 2 ^ t = B / 2 ^ t ↔ A ^^^ B < 2 ^ t := by
    constructor
    · intro hdiv
      have hxor_div : (A ^^^ B) / 2 ^ t = 0 := by
        apply Nat.eq_of_testBit_eq
        intro i
        rw [Nat.testBit_div_two_pow, Nat.testBit_xor, Nat.zero_testBit]
        have h1 : A.testBit (i + t) = B.testBit (i + t) := by
          have := congrArg (fun x ↦ x.testBit i) hdiv
          simpa [Nat.testBit_div_two_pow] using this
        rw [h1]; exact Bool.xor_self _
      exact (Nat.div_eq_zero_iff_lt (by positivity)).mp hxor_div
    · intro hlt
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]
      have hxor_div : (A ^^^ B) / 2 ^ t = 0 := Nat.div_eq_of_lt hlt
      have hbit0 : (A ^^^ B).testBit (i + t) = false := by
        have := congrArg (fun x ↦ x.testBit i) hxor_div
        simpa [Nat.testBit_div_two_pow] using this
      rw [Nat.testBit_xor] at hbit0
      cases hA : A.testBit (i + t) <;> cases hB : B.testBit (i + t) <;> simp_all
  rw [hbit, ← Nat.log_lt_iff_lt_pow (by norm_num : 1 < 2) hxor_ne]
  omega

private theorem neg_sub_one_ediv_two_pow (A t : ℕ) :
    (-(A : ℤ) - 1) / (2 ^ t : ℤ) = -((A / 2 ^ t : ℕ) : ℤ) - 1 := by
  have h2t_pos : (0 : ℤ) < (2 ^ t : ℤ) := by positivity
  have hdm : A = 2 ^ t * (A / 2 ^ t) + A % 2 ^ t := (Nat.div_add_mod A (2 ^ t)).symm
  have hrem_lt : A % 2 ^ t < 2 ^ t := Nat.mod_lt A (by positivity)
  have hdm_z : -(A : ℤ) - 1 =
      (2 ^ t : ℤ) * (-((A / 2 ^ t : ℕ) : ℤ) - 1) + ((2 ^ t : ℤ) - 1 - (A % 2 ^ t : ℤ)) := by
    have h1 : (A : ℤ) = (2 ^ t : ℤ) * ((A / 2 ^ t : ℕ) : ℤ) + (A % 2 ^ t : ℤ) := by
      exact_mod_cast hdm
    linarith
  rw [hdm_z, Int.mul_add_ediv_left _ _ h2t_pos.ne']
  have hq0 : ((2 ^ t : ℤ) - 1 - (A % 2 ^ t : ℤ)) / (2 ^ t : ℤ) = 0 :=
    Int.ediv_eq_zero_of_lt (by omega) (by omega)
  omega

/-- Compute the exact smallest scale `M : ℤ` with `gridIdx n 0 M u = gridIdx n 0 M v` in `16`
Real-RAM operations when `u ≠ v` have the same sign. -/
noncomputable def sepScaleUnshiftedOp (u v : ℝ) : RealRAM ℤ :=
  let k : ℤ := ⌊Real.logb 2 |u - v|⌋
  let p2k : ℝ := (2 : ℝ) ^ k
  let aZ : ℤ := ⌊u / p2k⌋
  let bZ : ℤ := ⌊v / p2k⌋
  let ans : ℤ :=
    if 0 ≤ aZ then k + ((Nat.log 2 (aZ.toNat ^^^ bZ.toNat) + 1 : ℕ) : ℤ)
    else k + ((Nat.log 2 ((-aZ - 1).toNat ^^^ (-bZ - 1).toNat) + 1 : ℕ) : ℤ)
  ⟨ans, 16⟩

theorem sepScaleUnshiftedOp_cost (u v : ℝ) : (sepScaleUnshiftedOp u v).cost = 16 := by
  rfl

theorem sepScaleUnshiftedOp_spec {n : ℕ} {u v : ℝ} (huv : u ≠ v)
    (hsame : (0 ≤ u ∧ 0 ≤ v) ∨ (u < 0 ∧ v < 0)) (m : ℤ) :
    gridIdx n 0 m u = gridIdx n 0 m v ↔ (sepScaleUnshiftedOp u v).val ≤ m := by
  have hpos : 0 < |u - v| := abs_pos.mpr (sub_ne_zero.mpr huv)
  set k : ℤ := ⌊Real.logb 2 |u - v|⌋
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos (by norm_num) k
  have h2k_le : (2 : ℝ) ^ k ≤ |u - v| := by
    calc (2 : ℝ) ^ k = (2 : ℝ) ^ (k : ℝ) := (Real.rpow_intCast 2 k).symm
      _ ≤ (2 : ℝ) ^ Real.logb 2 |u - v| :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (Int.floor_le _)
      _ = |u - v| := Real.rpow_logb (by norm_num) (by norm_num) hpos
  set aZ : ℤ := ⌊u / (2 : ℝ) ^ k⌋
  set bZ : ℤ := ⌊v / (2 : ℝ) ^ k⌋
  have hab_ne : aZ ≠ bZ := by
    intro heq
    have h1 : (aZ : ℝ) ≤ u / (2 : ℝ) ^ k := Int.floor_le _
    have h2 : u / (2 : ℝ) ^ k < (aZ : ℝ) + 1 := Int.lt_floor_add_one _
    have h3 : (aZ : ℝ) ≤ v / (2 : ℝ) ^ k := heq ▸ Int.floor_le _
    have h4 : v / (2 : ℝ) ^ k < (aZ : ℝ) + 1 := heq ▸ Int.lt_floor_add_one _
    have h5 : |u / (2 : ℝ) ^ k - v / (2 : ℝ) ^ k| < 1 := by
      rw [abs_lt]; constructor <;> linarith
    have h6 : |u - v| / (2 : ℝ) ^ k = |u / (2 : ℝ) ^ k - v / (2 : ℝ) ^ k| := by
      rw [← sub_div, abs_div, abs_of_pos h2k_pos]
    rw [← h6, div_lt_one h2k_pos] at h5
    linarith
  have hgrid_shift : ∀ t : ℕ,
      gridIdx n 0 (k + (t : ℤ)) u = aZ / (2 ^ t : ℤ) ∧
      gridIdx n 0 (k + (t : ℤ)) v = bZ / (2 ^ t : ℤ) := by
    intro t
    have hpow : (2 : ℝ) ^ (k + (t : ℤ)) = (2 : ℝ) ^ k * (2 : ℝ) ^ t := by
      rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]
    simp only [gridIdx, dyadicShift_zero, sub_zero, hpow, ← div_div]
    exact ⟨floor_div_two_pow_eq_ediv _ t, floor_div_two_pow_eq_ediv _ t⟩
  rcases hsame with ⟨hu0, hv0⟩ | ⟨hu0, hv0⟩
  · have haZ_nn : 0 ≤ aZ := Int.floor_nonneg.mpr (div_nonneg hu0 h2k_pos.le)
    have hbZ_nn : 0 ≤ bZ := Int.floor_nonneg.mpr (div_nonneg hv0 h2k_pos.le)
    have hval : (sepScaleUnshiftedOp u v).val =
        k + ((Nat.log 2 (aZ.toNat ^^^ bZ.toNat) + 1 : ℕ) : ℤ) := by
      unfold sepScaleUnshiftedOp
      change (if 0 ≤ aZ then _ else _) = _
      simp only [haZ_nn, ↓reduceIte]; rfl
    rw [hval]
    set A := aZ.toNat
    set B := bZ.toNat
    have hAB_ne : A ≠ B := by omega
    by_cases hmk : k ≤ m
    · obtain ⟨t, ht⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hmk)
      have hm_eq : m = k + (t : ℤ) := by omega
      rw [hm_eq, (hgrid_shift t).1, (hgrid_shift t).2]
      have ha_eq : aZ = (A : ℤ) := (Int.toNat_of_nonneg haZ_nn).symm
      have hb_eq : bZ = (B : ℤ) := (Int.toNat_of_nonneg hbZ_nn).symm
      rw [ha_eq, hb_eq]
      have hdiv_iff : (A : ℤ) / (2 ^ t : ℤ) = (B : ℤ) / (2 ^ t : ℤ) ↔
          A / 2 ^ t = B / 2 ^ t := by
        have h1 : (A : ℤ) / (2 ^ t : ℤ) = ((A / 2 ^ t : ℕ) : ℤ) := by norm_cast
        have h2 : (B : ℤ) / (2 ^ t : ℤ) = ((B / 2 ^ t : ℕ) : ℤ) := by norm_cast
        rw [h1, h2, Int.ofNat_inj]
      rw [hdiv_iff, nat_div_two_pow_eq_iff_xor hAB_ne]
      omega
    · have hlt : m < k := not_le.mp hmk
      have hne_k : gridIdx n 0 k u ≠ gridIdx n 0 k v := by
        simpa [gridIdx, dyadicShift_zero] using hab_ne
      exact ⟨fun heq ↦ absurd (gridIdx_eq_of_le hlt.le heq) hne_k, fun hge ↦ by omega⟩
  · have haZ_neg : aZ < 0 := Int.floor_lt.mpr (by simpa using div_neg_of_neg_of_pos hu0 h2k_pos)
    have hbZ_neg : bZ < 0 := Int.floor_lt.mpr (by simpa using div_neg_of_neg_of_pos hv0 h2k_pos)
    have hval : (sepScaleUnshiftedOp u v).val =
        k + ((Nat.log 2 ((-aZ - 1).toNat ^^^ (-bZ - 1).toNat) + 1 : ℕ) : ℤ) := by
      unfold sepScaleUnshiftedOp
      change (if 0 ≤ aZ then _ else _) = _
      simp only [not_le.mpr haZ_neg, ↓reduceIte]; rfl
    rw [hval]
    set A := (-aZ - 1).toNat
    set B := (-bZ - 1).toNat
    have hAB_ne : A ≠ B := by omega
    have ha_eq : aZ = -(A : ℤ) - 1 := by omega
    have hb_eq : bZ = -(B : ℤ) - 1 := by omega
    by_cases hmk : k ≤ m
    · obtain ⟨t, ht⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hmk)
      have hm_eq : m = k + (t : ℤ) := by omega
      rw [hm_eq, (hgrid_shift t).1, (hgrid_shift t).2, ha_eq, hb_eq,
        neg_sub_one_ediv_two_pow, neg_sub_one_ediv_two_pow]
      have hiff : -((A / 2 ^ t : ℕ) : ℤ) - 1 = -((B / 2 ^ t : ℕ) : ℤ) - 1 ↔
          A / 2 ^ t = B / 2 ^ t := by omega
      rw [hiff, nat_div_two_pow_eq_iff_xor hAB_ne]
      omega
    · have hlt : m < k := not_le.mp hmk
      have hne_k : gridIdx n 0 k u ≠ gridIdx n 0 k v := by
        simpa [gridIdx, dyadicShift_zero] using hab_ne
      exact ⟨fun heq ↦ absurd (gridIdx_eq_of_le hlt.le heq) hne_k, fun hge ↦ by omega⟩

/-- Bitwise 2-adic valuation identity: for every positive `m : ℕ`, `v = Nat.log 2 (m ^^^ (m - 1))`
is the exact largest exponent with `2 ^ v ∣ m` (i.e., `2 ^ k ∣ m ↔ k ≤ v`). -/
private theorem two_pow_dvd_iff_le_log_xor_pred {m : ℕ} (hm : 0 < m) (k : ℕ) :
    2 ^ k ∣ m ↔ k ≤ Nat.log 2 (m ^^^ (m - 1)) := by
  have hdecomp : ∃ v q : ℕ, m = (2 * q + 1) * 2 ^ v := by
    induction m using Nat.strong_induction_on with
    | ind n ih =>
      by_cases heven : 2 ∣ n
      · obtain ⟨n', rfl⟩ := heven
        obtain ⟨v, q, hq⟩ := ih n' (by omega) (by omega)
        refine ⟨v + 1, q, ?_⟩
        rw [hq, pow_succ]; ring
      · exact ⟨0, n / 2, by omega⟩
  obtain ⟨v, q, hmq⟩ := hdecomp
  have hxor_eq : m ^^^ (m - 1) = 2 ^ (v + 1) - 1 := by
    apply Nat.eq_of_testBit_eq
    intro i
    have hpow_pos : 0 < 2 ^ v := by positivity
    have hm1 : m = q * 2 ^ (v + 1) + 2 ^ v := by rw [hmq, pow_succ]; ring
    have hm2 : m - 1 = q * 2 ^ (v + 1) + (2 ^ v - 1) := by omega
    have htest_add : ∀ x : ℕ, x < 2 ^ (v + 1) →
        (q * 2 ^ (v + 1) + x).testBit i =
          if i < v + 1 then x.testBit i else q.testBit (i - (v + 1)) := by
      intro x hx
      split_ifs with hi
      · have hdiv : (q * 2 ^ (v + 1) + x) / 2 ^ i = q * 2 ^ (v + 1 - i) + x / 2 ^ i := by
          have hpow : 2 ^ (v + 1) = 2 ^ i * 2 ^ (v + 1 - i) := by
            rw [← pow_add, Nat.add_sub_cancel' hi.le]
          rw [hpow, show q * (2 ^ i * 2 ^ (v + 1 - i)) = 2 ^ i * (q * 2 ^ (v + 1 - i)) by ring,
            Nat.mul_add_div (by positivity)]
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, hdiv]
        have h2dvd : 2 ∣ q * 2 ^ (v + 1 - i) :=
          dvd_mul_of_dvd_right (dvd_pow_self 2 (by omega)) q
        obtain ⟨c, hc⟩ := h2dvd
        rw [hc, show 2 * c + x / 2 ^ i = x / 2 ^ i + 2 * c by ring, Nat.add_mul_mod_self_left]
      · have hge : v + 1 ≤ i := not_lt.mp hi
        have hdiv : (q * 2 ^ (v + 1) + x) / 2 ^ i = q / 2 ^ (i - (v + 1)) := by
          have hpow : 2 ^ i = 2 ^ (v + 1) * 2 ^ (i - (v + 1)) := by
            rw [← pow_add, Nat.add_sub_cancel' hge]
          rw [hpow, ← Nat.div_div_eq_div_mul, mul_comm q (2 ^ (v + 1)),
            Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hx, add_zero]
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, hdiv]
    have h2v_lt : 2 ^ v < 2 ^ (v + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    rw [Nat.testBit_xor, hm2, hm1, htest_add (2 ^ v) h2v_lt, htest_add (2 ^ v - 1) (by omega)]
    have htest_pred : ∀ n j : ℕ, (2 ^ n - 1).testBit j = decide (j < n) := by
      intro n j
      rw [Nat.testBit_eq_decide_div_mod_eq]
      by_cases hj : j < n
      · have h1 : (2 ^ n - 1) / 2 ^ j = 2 ^ (n - j) - 1 := by
          have hpow : 2 ^ n = 2 ^ (n - j) * 2 ^ j := by rw [← pow_add, Nat.sub_add_cancel hj.le]
          have hsub : 2 ^ n - 1 = 2 ^ j * (2 ^ (n - j) - 1) + (2 ^ j - 1) := by
            have h1p : 1 ≤ 2 ^ (n - j) := Nat.one_le_pow _ _ (by norm_num)
            have h2p : 1 ≤ 2 ^ j := Nat.one_le_pow _ _ (by norm_num)
            zify [Nat.one_le_pow n 2 (by norm_num), h1p, h2p]
            have : ((2 ^ n : ℕ) : ℤ) = ((2 ^ (n - j) : ℕ) : ℤ) * ((2 ^ j : ℕ) : ℤ) := by
              exact_mod_cast hpow
            linarith
          rw [hsub, Nat.mul_add_div (by positivity),
            Nat.div_eq_of_lt (Nat.sub_lt (by positivity) Nat.zero_lt_one), add_zero]
        rw [h1]
        have heven : 2 ∣ 2 ^ (n - j) := dvd_pow_self 2 (by omega)
        have hpos' : 1 ≤ 2 ^ (n - j) := Nat.one_le_pow _ _ (by norm_num)
        simp only [decide_eq_true hj, decide_eq_true_eq]
        omega
      · rw [Nat.div_eq_of_lt]
        · simp [hj]
        · have hle : 2 ^ n ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (not_lt.mp hj)
          have hpos' : 0 < 2 ^ n := by positivity
          omega
    rw [htest_pred (v + 1) i]
    split_ifs with hi
    · rw [htest_pred v i, Nat.testBit_two_pow]
      by_cases hiv : i = v
      · subst hiv; simp
      · have hilt : i < v := by omega
        simp [hilt, Ne.symm hiv]; omega
    · simp [hi]
  have hlog_eq : Nat.log 2 (m ^^^ (m - 1)) = v := by
    rw [hxor_eq]
    apply le_antisymm
    · have hlt : 2 ^ (v + 1) - 1 < 2 ^ (v + 1) := Nat.sub_lt (by positivity) Nat.zero_lt_one
      have hne0 : 2 ^ (v + 1) - 1 ≠ 0 := by
        have h1 : 1 ≤ 2 ^ v := Nat.one_le_pow _ _ (by norm_num)
        rw [pow_succ]; omega
      have := (Nat.log_lt_iff_lt_pow (by norm_num : 1 < 2) hne0).mpr hlt
      omega
    · apply Nat.le_log_of_pow_le (by norm_num)
      have h1 : 1 ≤ 2 ^ v := Nat.one_le_pow _ _ (by norm_num)
      rw [pow_succ]; omega
  rw [hlog_eq, hmq]
  constructor
  · intro hdvd
    by_contra hgt
    have hge : v + 1 ≤ k := not_le.mp hgt
    have hpow : 2 ^ (v + 1) ∣ (2 * q + 1) * 2 ^ v := (Nat.pow_dvd_pow 2 hge).trans hdvd
    rw [pow_succ'] at hpow
    have h2 : 2 ∣ 2 * q + 1 := (Nat.mul_dvd_mul_iff_right (by positivity)).mp hpow
    omega
  · intro hle
    exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow 2 hle) _

private noncomputable def sepScaleShiftedOrderedOp {n : ℕ} (tbl : Inv2PowTable n) (r : ℕ)
    (lo hi : ℝ) : RealRAM ℤ :=
  let shift0 : ℝ := (r : ℝ) / (n : ℝ)
  let loS : ℝ := lo + shift0
  let hiS : ℝ := hi + shift0
  let U : ℤ := ⌊loS⌋
  let V : ℤ := ⌊hiS⌋
  if U = V then
    RealRAM.tick 10 (sepScaleUnshiftedOp (loS - (U : ℝ)) (hiS - (U : ℝ)))
  else
    let M : ℕ := Nat.log 2 (V - U).toNat + 1
    RealRAM.bind (fastShiftLiftOp tbl r M) fun aM ↦
      let p2MZ : ℤ := (2 ^ M : ℤ)
      let qU : ℤ := (U - (aM : ℤ)) / p2MZ
      let qV : ℤ := (V - (aM : ℤ)) / p2MZ
      if qU = qV then
        ⟨(M : ℤ), 19⟩
      else
        let tStar : ℤ := qV * p2MZ + (aM : ℤ)
        let val : ℕ := ((n : ℤ) * tStar - (r : ℤ)).natAbs
        ⟨((Nat.log 2 (val ^^^ (val - 1)) + 1 : ℕ) : ℤ), 28⟩

private theorem sepScaleShiftedOrderedOp_cost_le {n : ℕ} (tbl : Inv2PowTable n) (r : ℕ)
    (lo hi : ℝ) : (sepScaleShiftedOrderedOp tbl r lo hi).cost ≤ 44 := by
  unfold sepScaleShiftedOrderedOp
  dsimp only
  split_ifs
  · simp only [RealRAM.tick_cost, sepScaleUnshiftedOp_cost]; omega
  · simp only [RealRAM.bind_cost, fastShiftLiftOp_cost]
    split_ifs <;> dsimp only <;> omega

/-- Compute the exact smallest scale `M : ℤ` with `gridIdx n r M u = gridIdx n r M v` in `O(1)`
(`≤ 44`) Real-RAM operations for odd `n`, `0 < r < n`, and `u ≠ v`, using `tbl : Inv2PowTable n`. -/
noncomputable def sepScaleShiftedOp {n : ℕ} (tbl : Inv2PowTable n) (r : ℕ) (u v : ℝ) : RealRAM ℤ :=
  if v < u then sepScaleShiftedOrderedOp tbl r v u else sepScaleShiftedOrderedOp tbl r u v

theorem sepScaleShiftedOp_cost_le {n : ℕ} (tbl : Inv2PowTable n) (r : ℕ) (u v : ℝ) :
    (sepScaleShiftedOp tbl r u v).cost ≤ 44 := by
  unfold sepScaleShiftedOp
  split_ifs <;> exact sepScaleShiftedOrderedOp_cost_le tbl r _ _

private theorem sepScaleShiftedOp_val_symm {n : ℕ} (tbl : Inv2PowTable n) (r : ℕ) {u v : ℝ}
    (hgt : v < u) : (sepScaleShiftedOp tbl r u v).val = (sepScaleShiftedOp tbl r v u).val := by
  simp only [sepScaleShiftedOp, hgt, not_lt.mpr hgt.le, ↓reduceIte]

private theorem sepScaleShiftedOp_val_of_lt_eq {n : ℕ} (tbl : Inv2PowTable n) (r : ℕ) {u v : ℝ}
    (hlt : u < v) (heq : ⌊u + (r : ℝ) / (n : ℝ)⌋ = ⌊v + (r : ℝ) / (n : ℝ)⌋) :
    (sepScaleShiftedOp tbl r u v).val =
      (sepScaleUnshiftedOp (u + (r : ℝ) / (n : ℝ) - (⌊u + (r : ℝ) / (n : ℝ)⌋ : ℝ))
        (v + (r : ℝ) / (n : ℝ) - (⌊u + (r : ℝ) / (n : ℝ)⌋ : ℝ))).val := by
  simp only [sepScaleShiftedOp, sepScaleShiftedOrderedOp, not_lt.mpr hlt.le, heq, ↓reduceIte,
    RealRAM.tick_val]

private theorem sepScaleShiftedOp_val_of_lt_ne {n : ℕ} (tbl : Inv2PowTable n) (r : ℕ) {u v : ℝ}
    (hlt : u < v) (hne : ⌊u + (r : ℝ) / (n : ℝ)⌋ ≠ ⌊v + (r : ℝ) / (n : ℝ)⌋) :
    let U : ℤ := ⌊u + (r : ℝ) / (n : ℝ)⌋
    let V : ℤ := ⌊v + (r : ℝ) / (n : ℝ)⌋
    let M : ℕ := Nat.log 2 (V - U).toNat + 1
    let aM : ℕ := (fastShiftLiftOp tbl r M).val
    let qU : ℤ := (U - (aM : ℤ)) / (2 ^ M : ℤ)
    let qV : ℤ := (V - (aM : ℤ)) / (2 ^ M : ℤ)
    (sepScaleShiftedOp tbl r u v).val =
      if qU = qV then (M : ℤ)
      else
        let val : ℕ := ((n : ℤ) * (qV * (2 ^ M : ℤ) + (aM : ℤ)) - (r : ℤ)).natAbs
        ((Nat.log 2 (val ^^^ (val - 1)) + 1 : ℕ) : ℤ) := by
  simp only [sepScaleShiftedOp, sepScaleShiftedOrderedOp, not_lt.mpr hlt.le, hne, ↓reduceIte,
    RealRAM.bind_val, RealRAM.ite_val]

private theorem gridIdx_nonneg_eq_ediv (n r : ℕ) (m : ℕ) (x : ℝ) :
    gridIdx n r (m : ℤ) x =
      (⌊x + (r : ℝ) / (n : ℝ)⌋ - (shiftLift n r m : ℤ)) / (2 ^ m : ℤ) := by
  simp only [gridIdx, dyadicShift_of_nonneg n r (Int.natCast_nonneg m), Int.toNat_natCast,
    zpow_natCast]
  have hsub : x - ((shiftLift n r m : ℝ) - (r : ℝ) / (n : ℝ)) =
      (x + (r : ℝ) / (n : ℝ)) - ((shiftLift n r m : ℤ) : ℝ) := by push_cast; ring
  rw [hsub, floor_div_two_pow_eq_ediv, Int.floor_sub_intCast]

theorem sepScaleShiftedOp_spec {n : ℕ} (hn_odd : Odd n) (tbl : Inv2PowTable n)
    {r : ℕ} (hr0 : 0 < r) (hr : r < n) {u v : ℝ} (huv : u ≠ v) (m : ℤ) :
    gridIdx n r m u = gridIdx n r m v ↔ (sepScaleShiftedOp tbl r u v).val ≤ m := by
  wlog hlt : u < v generalizing u v
  · have hgt : v < u := lt_of_le_of_ne (not_lt.mp hlt) huv.symm
    rw [eq_comm, sepScaleShiftedOp_val_symm tbl r hgt]
    exact this huv.symm hgt
  set shift0 : ℝ := (r : ℝ) / (n : ℝ)
  set U : ℤ := ⌊u + shift0⌋
  set V : ℤ := ⌊v + shift0⌋
  have hUV : U ≤ V := Int.floor_mono (by linarith)
  by_cases heqUV : U = V
  · rw [sepScaleShiftedOp_val_of_lt_eq tbl r hlt heqUV]
    set u' : ℝ := u + shift0 - (U : ℝ)
    set v' : ℝ := v + shift0 - (U : ℝ)
    have hu'_nn : 0 ≤ u' := sub_nonneg.mpr (Int.floor_le _)
    have hv'_nn : 0 ≤ v' := by linarith
    have hu'_lt1 : u' < 1 := by linarith [Int.lt_floor_add_one (u + shift0)]
    have hv'_lt1 : v' < 1 := by
      have : v + shift0 < (V : ℝ) + 1 := Int.lt_floor_add_one _
      rw [← heqUV] at this; linarith
    have huv' : u' ≠ v' := by intro h; linarith
    have hspec := sepScaleUnshiftedOp_spec (n := n) huv' (Or.inl ⟨hu'_nn, hv'_nn⟩)
    have hle0 : (sepScaleUnshiftedOp u' v').val ≤ 0 := by
      rw [← hspec 0]
      simp only [gridIdx, dyadicShift_zero, sub_zero, zpow_zero, div_one]
      rw [Int.floor_eq_zero_iff.mpr ⟨hu'_nn, hu'_lt1⟩, Int.floor_eq_zero_iff.mpr ⟨hv'_nn, hv'_lt1⟩]
    by_cases hm0 : 0 ≤ m
    · have hgrid0 : gridIdx n r 0 u = gridIdx n r 0 v := by
        rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) by rfl, gridIdx_nonneg_eq_ediv, gridIdx_nonneg_eq_ediv,
          shiftLift_zero_step]
        simpa only [Nat.cast_zero, sub_zero, pow_zero, Int.ediv_one] using heqUV
      exact ⟨fun _ ↦ hle0.trans hm0, fun _ ↦ gridIdx_eq_of_le hm0 hgrid0⟩
    · have hm_neg : m < 0 := not_le.mp hm0
      rw [← hspec m]
      set k : ℕ := (-m).toNat
      have hm_eq : m = -(k : ℤ) := by omega
      have hshift_eq : ∀ w : ℝ,
          gridIdx n r m w = gridIdx n 0 m (w + shift0 - (U : ℝ)) + U * (2 ^ k : ℤ) := by
        intro w
        simp only [gridIdx, dyadicShift_of_neg n r hm_neg, dyadicShift_zero, sub_zero, shift0]
        rw [hm_eq, zpow_neg, zpow_natCast, div_inv_eq_mul, div_inv_eq_mul]
        have h1 : (w - -((r : ℝ) / (n : ℝ))) * (2 : ℝ) ^ k =
            (w + (r : ℝ) / (n : ℝ) - (U : ℝ)) * (2 : ℝ) ^ k + ((U * (2 ^ k : ℤ) : ℤ) : ℝ) := by
          push_cast; ring
        rw [h1, Int.floor_add_intCast]
      rw [hshift_eq u, hshift_eq v]
      exact add_left_inj (U * (2 ^ k : ℤ))
  · have hUV_lt : U < V := lt_of_le_of_ne hUV heqUV
    set diff : ℕ := (V - U).toNat
    have hdiff_pos : 0 < diff := by omega
    have hdiff_z : (diff : ℤ) = V - U := Int.toNat_of_nonneg (by omega)
    set M : ℕ := Nat.log 2 diff + 1
    have hM_pos : 1 ≤ M := by omega
    have h2M_lo : (2 ^ (M - 1) : ℤ) ≤ V - U := by
      have h1 : 2 ^ Nat.log 2 diff ≤ diff := Nat.pow_log_le_self 2 hdiff_pos.ne'
      have h2 : M - 1 = Nat.log 2 diff := by omega
      have h1z : (2 ^ Nat.log 2 diff : ℤ) ≤ (diff : ℤ) := by exact_mod_cast h1
      rw [h2]; linarith
    have h2M_hi : V - U < (2 ^ M : ℤ) := by
      have h1 : diff < 2 ^ M := Nat.lt_pow_succ_log_self (by norm_num) diff
      have h1z : (diff : ℤ) < (2 ^ M : ℤ) := by exact_mod_cast h1
      linarith
    set aM : ℕ := shiftLift n r M
    have hfast : (fastShiftLiftOp tbl r M).val = aM := fastShiftLiftOp_eq_shiftLift hn_odd tbl hr M
    set qU : ℤ := (U - (aM : ℤ)) / (2 ^ M : ℤ)
    set qV : ℤ := (V - (aM : ℤ)) / (2 ^ M : ℤ)
    have hne_prev : gridIdx n r ((M - 1 : ℕ) : ℤ) u ≠ gridIdx n r ((M - 1 : ℕ) : ℤ) v := by
      rw [gridIdx_nonneg_eq_ediv, gridIdx_nonneg_eq_ediv]
      set d0 : ℤ := (2 ^ (M - 1) : ℤ)
      have hd0_pos : 0 < d0 := by positivity
      intro heq
      change (U - (shiftLift n r (M - 1) : ℤ)) / d0 = (V - (shiftLift n r (M - 1) : ℤ)) / d0 at heq
      have h1 : d0 * ((U - (shiftLift n r (M - 1) : ℤ)) / d0) ≤
          U - (shiftLift n r (M - 1) : ℤ) := by
        have := Int.mul_ediv_add_emod (U - (shiftLift n r (M - 1) : ℤ)) d0
        have := Int.emod_nonneg (U - (shiftLift n r (M - 1) : ℤ)) hd0_pos.ne'
        linarith
      have h2 : V - (shiftLift n r (M - 1) : ℤ) <
          d0 * ((V - (shiftLift n r (M - 1) : ℤ)) / d0) + d0 := by
        have := Int.mul_ediv_add_emod (V - (shiftLift n r (M - 1) : ℤ)) d0
        have := Int.emod_lt_of_pos (V - (shiftLift n r (M - 1) : ℤ)) hd0_pos
        linarith
      rw [← heq] at h2
      linarith
    have hval_split := sepScaleShiftedOp_val_of_lt_ne tbl r hlt heqUV
    dsimp only at hval_split
    change (sepScaleShiftedOp tbl r u v).val =
        if (U - ((fastShiftLiftOp tbl r M).val : ℤ)) / (2 ^ M : ℤ) =
            (V - ((fastShiftLiftOp tbl r M).val : ℤ)) / (2 ^ M : ℤ) then (M : ℤ)
        else _ at hval_split
    rw [hfast] at hval_split
    change (sepScaleShiftedOp tbl r u v).val = if qU = qV then (M : ℤ) else _ at hval_split
    by_cases hq : qU = qV
    · have hval : (sepScaleShiftedOp tbl r u v).val = (M : ℤ) := by
        rw [hval_split]; simp only [hq, ↓reduceIte]
      rw [hval]
      have heqM : gridIdx n r (M : ℤ) u = gridIdx n r (M : ℤ) v := by
        rw [gridIdx_nonneg_eq_ediv, gridIdx_nonneg_eq_ediv]; exact hq
      constructor
      · intro heqm
        by_contra hltm
        exact hne_prev (gridIdx_eq_of_le (by omega) heqm)
      · intro hlem
        exact gridIdx_eq_of_le hlem heqM
    · have h2M_pos : (0 : ℤ) < (2 ^ M : ℤ) := by positivity
      have hqU_le_qV : qU ≤ qV := Int.ediv_le_ediv h2M_pos (by omega)
      have hqU_lt_qV : qU < qV := lt_of_le_of_ne hqU_le_qV hq
      have hqV_eq : qV = qU + 1 := by
        have h1 : (2 ^ M : ℤ) * qU + (2 ^ M : ℤ) > U - (aM : ℤ) := by
          have := Int.mul_ediv_add_emod (U - (aM : ℤ)) (2 ^ M : ℤ)
          have := Int.emod_lt_of_pos (U - (aM : ℤ)) h2M_pos
          linarith
        have h2 : (2 ^ M : ℤ) * qV ≤ V - (aM : ℤ) := by
          have := Int.mul_ediv_add_emod (V - (aM : ℤ)) (2 ^ M : ℤ)
          have := Int.emod_nonneg (V - (aM : ℤ)) h2M_pos.ne'
          linarith
        nlinarith
      set tStar : ℤ := qV * (2 ^ M : ℤ) + (aM : ℤ)
      have htStar_gt : U < tStar := by
        have h1 : U - (aM : ℤ) < (2 ^ M : ℤ) * qU + (2 ^ M : ℤ) := by
          have := Int.mul_ediv_add_emod (U - (aM : ℤ)) (2 ^ M : ℤ)
          have := Int.emod_lt_of_pos (U - (aM : ℤ)) h2M_pos
          linarith
        nlinarith
      have htStar_le : tStar ≤ V := by
        have h2 : (2 ^ M : ℤ) * qV ≤ V - (aM : ℤ) := by
          have := Int.mul_ediv_add_emod (V - (aM : ℤ)) (2 ^ M : ℤ)
          have := Int.emod_nonneg (V - (aM : ℤ)) h2M_pos.ne'
          linarith
        nlinarith
      set val : ℕ := ((n : ℤ) * tStar - (r : ℤ)).natAbs
      have hval_pos : 0 < val := by
        by_contra h0
        have heq0 : (n : ℤ) * tStar - (r : ℤ) = 0 := Int.natAbs_eq_zero.mp (by omega)
        have hdvd_r : (n : ℤ) ∣ (r : ℤ) := ⟨tStar, by linarith⟩
        have h1 : (r : ℤ) % (n : ℤ) = 0 := Int.emod_eq_zero_of_dvd hdvd_r
        have h2 : (r : ℤ) % (n : ℤ) = (r : ℤ) := Int.emod_eq_of_lt (by omega) (by omega)
        omega
      have hval_eq : (sepScaleShiftedOp tbl r u v).val =
          ((Nat.log 2 (val ^^^ (val - 1)) + 1 : ℕ) : ℤ) := by
        rw [hval_split]; simp only [hq, ↓reduceIte]
      rw [hval_eq]
      have hM_dvd_val : 2 ^ M ∣ val := by
        have hd1 : (2 ^ M : ℤ) ∣ (tStar - (aM : ℤ)) := ⟨qV, by simp only [tStar]; ring⟩
        have hd2 : (2 ^ M : ℤ) ∣ ((n : ℤ) * (aM : ℤ) - (r : ℤ)) := by
          rw [Int.dvd_iff_emod_eq_zero, Int.sub_emod]
          have hcong : ((n * aM : ℕ) : ℤ) % ((2 ^ M : ℕ) : ℤ) =
              ((r : ℕ) : ℤ) % ((2 ^ M : ℕ) : ℤ) := by
            exact_mod_cast shiftLift_congr hn_odd r M
          push_cast at hcong
          rw [hcong, sub_self, Int.zero_emod]
        have hd3 : (2 ^ M : ℤ) ∣ ((n : ℤ) * tStar - (r : ℤ)) := by
          have hlin : (n : ℤ) * tStar - (r : ℤ) =
              (n : ℤ) * (tStar - (aM : ℤ)) + ((n : ℤ) * (aM : ℤ) - (r : ℤ)) := by ring
          rw [hlin]
          exact dvd_add (dvd_mul_of_dvd_right hd1 _) hd2
        exact Int.ofNat_dvd_left.mp (by simpa using hd3)
      have hM_le_v2 : M ≤ Nat.log 2 (val ^^^ (val - 1)) :=
        (two_pow_dvd_iff_le_log_xor_pred hval_pos M).mp hM_dvd_val
      have hK_iff : ∀ K : ℕ, M ≤ K →
          (gridIdx n r (K : ℤ) u = gridIdx n r (K : ℤ) v ↔ ¬ (2 ^ K ∣ val)) := by
        intro K hMK
        rw [gridIdx_nonneg_eq_ediv, gridIdx_nonneg_eq_ediv]
        set aK := shiftLift n r K
        have h2K_pos : (0 : ℤ) < (2 ^ K : ℤ) := by positivity
        have haK_congr : (2 ^ M : ℤ) ∣ ((aK : ℤ) - (aM : ℤ)) := by
          have h1 : n * aK ≡ r [MOD 2 ^ K] := shiftLift_congr hn_odd r K
          have h2 : n * aK ≡ r [MOD 2 ^ M] := h1.of_dvd (Nat.pow_dvd_pow 2 hMK)
          have h3 : n * aK ≡ n * aM [MOD 2 ^ M] := h2.trans (shiftLift_congr hn_odd r M).symm
          have h4 : aK ≡ aM [MOD 2 ^ M] :=
            Nat.ModEq.cancel_left_of_coprime ((Nat.coprime_two_left.mpr hn_odd).pow_left M) h3
          rw [Int.dvd_iff_emod_eq_zero, Int.sub_emod]
          have h5 : ((aK : ℕ) : ℤ) % ((2 ^ M : ℕ) : ℤ) =
              ((aM : ℕ) : ℤ) % ((2 ^ M : ℕ) : ℤ) := by
            exact_mod_cast h4
          push_cast at h5
          rw [h5, sub_self, Int.zero_emod]
        have hdvd_iff : (2 ^ K : ℤ) ∣ (tStar - (aK : ℤ)) ↔ 2 ^ K ∣ val := by
          have hcop : IsCoprime (n : ℤ) (2 ^ K : ℤ) := by
            have hc : Nat.Coprime n (2 ^ K) := (Nat.coprime_two_right.mpr hn_odd).pow_right K
            exact_mod_cast hc.isCoprime
          have hd_aK : (2 ^ K : ℤ) ∣ ((n : ℤ) * (aK : ℤ) - (r : ℤ)) := by
            rw [Int.dvd_iff_emod_eq_zero, Int.sub_emod]
            have h5 : ((n * aK : ℕ) : ℤ) % ((2 ^ K : ℕ) : ℤ) =
                ((r : ℕ) : ℤ) % ((2 ^ K : ℕ) : ℤ) := by
              exact_mod_cast shiftLift_congr hn_odd r K
            push_cast at h5
            rw [h5, sub_self, Int.zero_emod]
          have hlin : (n : ℤ) * tStar - (r : ℤ) =
              (n : ℤ) * (tStar - (aK : ℤ)) + ((n : ℤ) * (aK : ℤ) - (r : ℤ)) := by ring
          have h1 : (2 ^ K : ℤ) ∣ (tStar - (aK : ℤ)) ↔
              (2 ^ K : ℤ) ∣ ((n : ℤ) * (tStar - (aK : ℤ))) :=
            ⟨fun h ↦ dvd_mul_of_dvd_right h _, fun h ↦ hcop.symm.dvd_of_dvd_mul_left h⟩
          have h2 : (2 ^ K : ℤ) ∣ ((n : ℤ) * (tStar - (aK : ℤ))) ↔
              (2 ^ K : ℤ) ∣ ((n : ℤ) * tStar - (r : ℤ)) := by
            rw [hlin]
            exact ⟨fun h ↦ dvd_add h hd_aK, fun h ↦ (dvd_add_left hd_aK).mp h⟩
          have h3 : (2 ^ K : ℤ) ∣ ((n : ℤ) * tStar - (r : ℤ)) ↔ 2 ^ K ∣ val := by
            simpa [val] using
              Int.ofNat_dvd_left (n := 2 ^ K) (z := (n : ℤ) * tStar - (r : ℤ))
          exact h1.trans (h2.trans h3)
        rw [← hdvd_iff]
        constructor
        · intro heq hdvd
          obtain ⟨q, hq_eq⟩ := hdvd
          have h1 : (U - (aK : ℤ)) / (2 ^ K : ℤ) < q :=
            Int.ediv_lt_of_lt_mul h2K_pos (by linarith)
          have h2 : q ≤ (V - (aK : ℤ)) / (2 ^ K : ℤ) :=
            Int.le_ediv_of_mul_le h2K_pos (by linarith)
          exact not_le.mpr h1 (heq ▸ h2)
        · intro hndvd
          by_contra hne
          have hltK : (U - (aK : ℤ)) / (2 ^ K : ℤ) < (V - (aK : ℤ)) / (2 ^ K : ℤ) :=
            lt_of_le_of_ne (Int.ediv_le_ediv h2K_pos (by omega)) hne
          set q := (V - (aK : ℤ)) / (2 ^ K : ℤ)
          set t := q * (2 ^ K : ℤ) + (aK : ℤ)
          have ht_gt : U < t := by
            have h1 := Int.mul_ediv_add_emod (U - (aK : ℤ)) (2 ^ K : ℤ)
            have h2 := Int.emod_lt_of_pos (U - (aK : ℤ)) h2K_pos
            have h3 : (U - (aK : ℤ)) / (2 ^ K : ℤ) + 1 ≤ q := by omega
            nlinarith
          have ht_le : t ≤ V := by
            have h1 := Int.mul_ediv_add_emod (V - (aK : ℤ)) (2 ^ K : ℤ)
            have h2 := Int.emod_nonneg (V - (aK : ℤ)) h2K_pos.ne'
            nlinarith
          have hd_t : (2 ^ K : ℤ) ∣ (t - (aK : ℤ)) := ⟨q, by simp only [t]; ring⟩
          have hd_tM : (2 ^ M : ℤ) ∣ (t - (aM : ℤ)) := by
            have h1 : t - (aM : ℤ) = (t - (aK : ℤ)) + ((aK : ℤ) - (aM : ℤ)) := by ring
            rw [h1]
            exact dvd_add ((pow_dvd_pow (2 : ℤ) hMK).trans hd_t) haK_congr
          have hd_diff : (2 ^ M : ℤ) ∣ (t - tStar) := by
            have h1 : t - tStar = (t - (aM : ℤ)) - (tStar - (aM : ℤ)) := by ring
            rw [h1]
            exact dvd_sub hd_tM ⟨qV, by simp only [tStar]; ring⟩
          obtain ⟨c, hc⟩ := hd_diff
          have ht_eq_tStar : t = tStar := by
            have habs_lo : -(2 ^ M : ℤ) < t - tStar := by omega
            have habs_hi : t - tStar < (2 ^ M : ℤ) := by omega
            have hc0 : c = 0 := by
              rcases lt_trichotomy c 0 with hneg | rfl | hpos
              · have : (2 ^ M : ℤ) * c ≤ (2 ^ M : ℤ) * (-1) :=
                  mul_le_mul_of_nonneg_left (by omega) h2M_pos.le
                linarith
              · rfl
              · have : (2 ^ M : ℤ) * 1 ≤ (2 ^ M : ℤ) * c :=
                  mul_le_mul_of_nonneg_left (by omega) h2M_pos.le
                linarith
            rw [hc0, mul_zero] at hc
            omega
          exact hndvd (ht_eq_tStar ▸ hd_t)
      by_cases hmM : (M : ℤ) ≤ m
      · obtain ⟨K, hK⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ m by omega)
        subst hK
        have hMK : M ≤ K := by omega
        rw [hK_iff K hMK, two_pow_dvd_iff_le_log_xor_pred hval_pos K]
        omega
      · have hm_lt : m < (M : ℤ) := not_le.mp hmM
        constructor
        · intro heqm
          have heqM := gridIdx_eq_of_le hm_lt.le heqm
          rw [gridIdx_nonneg_eq_ediv, gridIdx_nonneg_eq_ediv] at heqM
          exact absurd heqM hq
        · intro hge; omega

/-- Unified 1D separation-scale evaluator handling both `r = 0` and `0 < r < n` in `≤ 45`
Real-RAM operations. -/
noncomputable def sepScale1DOp {n : ℕ} (tbl : Inv2PowTable n) (r : ℕ) (u v : ℝ) : RealRAM ℤ :=
  if r = 0 then RealRAM.tick 1 (sepScaleUnshiftedOp u v)
  else RealRAM.tick 1 (sepScaleShiftedOp tbl r u v)

theorem sepScale1DOp_cost_le {n : ℕ} (tbl : Inv2PowTable n) (r : ℕ) (u v : ℝ) :
    (sepScale1DOp tbl r u v).cost ≤ 45 := by
  unfold sepScale1DOp
  split_ifs
  · simp only [RealRAM.tick_cost, sepScaleUnshiftedOp_cost]; omega
  · have := sepScaleShiftedOp_cost_le tbl r u v
    simp only [RealRAM.tick_cost]; omega

theorem sepScale1DOp_spec {n : ℕ} (hn_odd : Odd n) (tbl : Inv2PowTable n)
    {r : ℕ} (hr : r < n) {u v : ℝ} (huv : u ≠ v)
    (hsame : r ≠ 0 ∨ (0 ≤ u ∧ 0 ≤ v) ∨ (u < 0 ∧ v < 0)) (m : ℤ) :
    gridIdx n r m u = gridIdx n r m v ↔ (sepScale1DOp tbl r u v).val ≤ m := by
  unfold sepScale1DOp
  by_cases hr0 : r = 0
  · subst hr0
    simp only [↓reduceIte, RealRAM.tick_val]
    exact sepScaleUnshiftedOp_spec huv (hsame.resolve_left (not_not.mpr rfl)) m
  · simp only [hr0, ↓reduceIte, RealRAM.tick_val]
    exact sepScaleShiftedOp_spec hn_odd tbl (Nat.pos_of_ne_zero hr0) hr huv m

end OneDimGrid

end Papers.arxiv_2305_01356
