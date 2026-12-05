module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kashif Ishaq, Awais Ahmed Qarni, "An
   Innovative Design of Substitution Box Using Trigonometric Transformation", arXiv:2311.16107,
   https://arxiv.org/abs/2311.16107. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_16107.Theory
import Mathlib.Tactic.Positivity

/-!
# Verified Fast Boolean Transforms on Balanced Binary Trees (`arXiv:2311.16107`)

Kernel-verified `O(n 2^n)` algorithms on depth-`n` balanced binary trees `BTree α n` indexed by
`BitString n` (most-significant bit at the root, matching `Cslib.BitString.equivFin`), enabling
exact, `native_decide`-free formal verification of all `8 × 8` S-box security metrics under
standard Lean axioms.

## Main definitions

* `BTree`: depth-`n` balanced binary tree representing a function `BitString n → α`.
* `BTree.get`, `BTree.ofFn`, `BTree.ofList`, `BTree.map`, `BTree.zipWith`, `BTree.xorShift`.
* `BTree.fwht`: recursive butterfly Fast Walsh–Hadamard Transform (`n * 2^n` integer operations).
* `BTree.fmt`: recursive butterfly Fast Möbius Transform over `Bool` (ANF computation).
* `BTree.foldSum`, `BTree.foldMax`, `BTree.foldMaxAbs`, `BTree.all`, `BTree.countTrue`,
  `BTree.maxTrueWeight`, `BTree.incAt`, `BTree.histogram`: verified tree reductions and
  DDT frequency histograms.

## Main results

* `BTree.fwht_get_eq_walshSum`, `BTree.foldMaxAbs_fwht_eq_maxWalshAbs`: soundness of the Fast
  Walsh–Hadamard Transform against `walshSum` and `maxWalshAbs`.
* `BTree.fmt_get_eq_anfCoeff`, `BTree.countTrue_fmt_eq_anfNonzeroCount`,
  `BTree.maxTrueWeight_fmt_eq_algebraicDegree`: soundness of the Fast Möbius Transform against
  `anfCoeff`, `anfNonzeroCount`, and `algebraicDegree`.
* `BTree.xorShift_get`, `BTree.histogram_get_eq_card`: soundness of XOR-shift subtree swapping
  and histogram counting for SAC, BIC-SAC, and DDT verification.
-/

public section

namespace Papers.arxiv_2311_16107

open Cslib Cslib.BitString Finset

universe u v w

/-! ### 1. Depth-`n` Balanced Binary Trees -/

/-- A complete binary tree of depth `n` storing `2 ^ n` values indexed by `BitString n`. -/
inductive BTree (α : Type u) : ℕ → Type u
  | leaf : α → BTree α 0
  | node {n : ℕ} : BTree α n → BTree α n → BTree α (n + 1)

/-- Look up the entry of a depth-`n` binary tree at bit string `x : BitString n` (branching on
the most significant bit `x (Fin.last n)` at the root). -/
@[expose] def BTree.get {α : Type u} : ∀ {n : ℕ}, BTree α n → BitString n → α
  | 0, .leaf v, _ => v
  | n + 1, .node l r, x =>
    if x (Fin.last n) then r.get (Fin.init x) else l.get (Fin.init x)

/-- Lookup on a leaf node returns its stored value. -/
theorem BTree.get_leaf {α : Type u} (v : α) (x : BitString 0) :
    (BTree.leaf v).get x = v := rfl

/-- Lookup on an internal node branches on the most significant bit `x (Fin.last n)`. -/
theorem BTree.get_node {α : Type u} {n : ℕ} (l r : BTree α n) (x : BitString (n + 1)) :
    (BTree.node l r).get x =
      if x (Fin.last n) then r.get (Fin.init x) else l.get (Fin.init x) := rfl

/-- Build a depth-`n` binary tree from a function `BitString n → α`. -/
@[expose] def BTree.ofFn {α : Type u} : ∀ {n : ℕ}, (BitString n → α) → BTree α n
  | 0, f => .leaf (f fun i ↦ Fin.elim0 i)
  | _ + 1, f =>
    .node (BTree.ofFn fun y ↦ f (Fin.snoc y false))
      (BTree.ofFn fun y ↦ f (Fin.snoc y true))

/-- Build a depth-`n` binary tree from a `List α` (reading index `i` at `equivFin n x = i`,
defaulting to `d`). -/
@[expose] def BTree.ofList {α : Type u} (d : α) : ∀ (n : ℕ), List α → BTree α n
  | 0, l => .leaf (l.getD 0 d)
  | n + 1, l =>
    let k := 2 ^ n
    .node (BTree.ofList d n (l.take k)) (BTree.ofList d n (l.drop k))

/-- Map a function across all leaves of a `BTree`. -/
@[expose] def BTree.map {α : Type u} {β : Type v} (g : α → β) :
    ∀ {n : ℕ}, BTree α n → BTree β n
  | 0, .leaf v => .leaf (g v)
  | _ + 1, .node l r => .node (l.map g) (r.map g)

/-- Combine two depth-`n` binary trees leafwise. -/
@[expose] def BTree.zipWith {α : Type u} {β : Type v} {γ : Type w} (g : α → β → γ) :
    ∀ {n : ℕ}, BTree α n → BTree β n → BTree γ n
  | 0, .leaf a, .leaf b => .leaf (g a b)
  | _ + 1, .node l₁ r₁, .node l₂ r₂ => .node (BTree.zipWith g l₁ l₂) (BTree.zipWith g r₁ r₂)

/-- Shift indices by XOR with `dx : BitString n` via subtree swaps (`O(2^n)` operations). -/
@[expose] def BTree.xorShift {α : Type u} : ∀ {n : ℕ}, BitString n → BTree α n → BTree α n
  | 0, _, .leaf v => .leaf v
  | n + 1, dx, .node l r =>
    if dx (Fin.last n) then
      .node (r.xorShift (Fin.init dx)) (l.xorShift (Fin.init dx))
    else
      .node (l.xorShift (Fin.init dx)) (r.xorShift (Fin.init dx))

/-- Shift indices by XOR with a natural-number bitmask `dx : ℕ` (reading bit `n` at depth `n+1`). -/
@[expose] def BTree.xorShiftNat {α : Type u} : ∀ {n : ℕ}, ℕ → BTree α n → BTree α n
  | 0, _, .leaf v => .leaf v
  | n + 1, dx, .node l r =>
    if (dx >>> n) % 2 = 1 then
      .node (r.xorShiftNat dx) (l.xorShiftNat dx)
    else
      .node (l.xorShiftNat dx) (r.xorShiftNat dx)

/-- Universal predicate check over all leaves of a `BTree`. -/
@[expose] def BTree.all {α : Type u} (p : α → Bool) : ∀ {n : ℕ}, BTree α n → Bool
  | 0, .leaf v => p v
  | _ + 1, .node l r => l.all p && r.all p

/-- Sum all natural-number leaves of a `BTree`. -/
@[expose] def BTree.foldSumNat : ∀ {n : ℕ}, BTree ℕ n → ℕ
  | 0, .leaf v => v
  | _ + 1, .node l r => l.foldSumNat + r.foldSumNat

/-- Maximum over all natural-number leaves of a `BTree`. -/
@[expose] def BTree.foldMaxNat : ∀ {n : ℕ}, BTree ℕ n → ℕ
  | 0, .leaf v => v
  | _ + 1, .node l r => max l.foldMaxNat r.foldMaxNat

/-- Maximum absolute value over all integer leaves of a `BTree`. -/
@[expose] def BTree.foldMaxAbs : ∀ {n : ℕ}, BTree ℤ n → ℕ
  | 0, .leaf v => v.natAbs
  | _ + 1, .node l r => max l.foldMaxAbs r.foldMaxAbs

/-- Count the number of `true` leaves in a `BTree Bool n`. -/
@[expose] def BTree.countTrue : ∀ {n : ℕ}, BTree Bool n → ℕ
  | 0, .leaf b => if b then 1 else 0
  | _ + 1, .node l r => l.countTrue + r.countTrue

/-- Maximum Hamming weight among indices whose leaf is `true` (`0` if all leaves are `false`). -/
@[expose] def BTree.maxTrueWeightAux : ∀ {n : ℕ}, ℕ → BTree Bool n → ℕ
  | 0, w, .leaf b => if b then w else 0
  | _ + 1, w, .node l r => max (l.maxTrueWeightAux w) (r.maxTrueWeightAux (w + 1))

/-- Maximum Hamming weight among indices whose leaf is `true`. -/
@[expose] def BTree.maxTrueWeight {n : ℕ} (t : BTree Bool n) : ℕ :=
  t.maxTrueWeightAux 0

/-! ### 2. Basic Lookup Soundness Lemmas -/

/-- `BTree.get` on `BTree.ofFn f` recovers `f`. -/
@[simp] theorem BTree.ofFn_get {α : Type u} :
    ∀ {n : ℕ} (f : BitString n → α) (x : BitString n), (BTree.ofFn f).get x = f x
  | 0, f, x => by
    simp only [BTree.ofFn, BTree.get]
    congr 1
    funext i
    exact Fin.elim0 i
  | n + 1, f, x => by
    simp only [BTree.ofFn, BTree.get]
    split_ifs with h
    · rw [BTree.ofFn_get]
      congr 1
      simpa [h] using Fin.snoc_init_self x
    · rw [BTree.ofFn_get]
      have hf : x (Fin.last n) = false := Bool.eq_false_iff.mpr h
      congr 1
      simpa [hf] using Fin.snoc_init_self x

/-- `BTree.get` commutes with `BTree.map`. -/
@[simp] theorem BTree.map_get {α : Type u} {β : Type v} (g : α → β) :
    ∀ {n : ℕ} (t : BTree α n) (x : BitString n), (t.map g).get x = g (t.get x)
  | 0, .leaf _, _ => rfl
  | _ + 1, .node l r, x => by
    simp only [BTree.map, BTree.get]
    split_ifs
    · exact BTree.map_get g r (Fin.init x)
    · exact BTree.map_get g l (Fin.init x)

/-- `BTree.get` commutes with `BTree.zipWith`. -/
@[simp] theorem BTree.zipWith_get {α : Type u} {β : Type v} {γ : Type w} (g : α → β → γ) :
    ∀ {n : ℕ} (t₁ : BTree α n) (t₂ : BTree β n) (x : BitString n),
      (BTree.zipWith g t₁ t₂).get x = g (t₁.get x) (t₂.get x)
  | 0, .leaf _, .leaf _, _ => rfl
  | _ + 1, .node l₁ r₁, .node l₂ r₂, x => by
    simp only [BTree.zipWith, BTree.get]
    split_ifs
    · exact BTree.zipWith_get g r₁ r₂ (Fin.init x)
    · exact BTree.zipWith_get g l₁ l₂ (Fin.init x)

/-- `BTree.ofList d n l` agrees with `l.getD (equivFin n x) d` on every bit string `x`. -/
theorem BTree.ofList_get {α : Type u} (d : α) :
    ∀ (n : ℕ) (l : List α) (x : BitString n),
      (BTree.ofList d n l).get x = l.getD (BitString.equivFin n x : ℕ) d
  | 0, l, x => by
    simp [BTree.ofList, BTree.get]
  | n + 1, l, x => by
    simp only [BTree.ofList, BTree.get]
    rw [BitString.val_equivFin_succ]
    have hinit_lt : (BitString.equivFin n (Fin.init x) : ℕ) < 2 ^ n :=
      (BitString.equivFin n (Fin.init x)).isLt
    split_ifs with h
    · rw [BTree.ofList_get, h, Bool.toNat_true, one_mul, List.getD_eq_getElem?_getD,
        List.getD_eq_getElem?_getD, List.getElem?_drop, add_comm]
    · rw [BTree.ofList_get]
      have hf : x (Fin.last n) = false := Bool.eq_false_iff.mpr h
      rw [hf, Bool.toNat_false, zero_mul, add_zero, List.getD_eq_getElem?_getD,
        List.getD_eq_getElem?_getD, List.getElem?_take,
          ite_eq_left_iff.mpr (fun h' ↦ absurd hinit_lt h')]

/-- `BTree.xorShift dx t` shifts lookups by `x + dx`. -/
@[simp] theorem BTree.xorShift_get {α : Type u} :
    ∀ {n : ℕ} (dx : BitString n) (t : BTree α n) (x : BitString n),
      (t.xorShift dx).get x = t.get (x + dx)
  | 0, _, .leaf _, _ => rfl
  | n + 1, dx, .node l r, x => by
    have hinit : Fin.init (x + dx) = Fin.init x + Fin.init dx := by
      funext i; rfl
    have hlast : (x + dx) (Fin.last n) = (x (Fin.last n) ^^ dx (Fin.last n)) := rfl
    simp only [BTree.xorShift]
    cases hdx : dx (Fin.last n) <;> cases hx : x (Fin.last n) <;>
      simp [BTree.get, hinit, hlast, hdx, hx, BTree.xorShift_get]

/-- Helper extracting bit `i` of a natural number via shift and mod 2. -/
@[expose] def natBit (k i : ℕ) : Bool :=
  decide ((k >>> i) % 2 = 1)

/-- `natBit k i` agrees with `Nat.testBit k i`. -/
theorem natBit_eq_testBit (k i : ℕ) : natBit k i = k.testBit i := by
  rw [natBit, Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]

/-- For `k < 2 ^ n`, `(equivFin n).symm ⟨k, hk⟩` has `i`-th bit `natBit k i`. -/
theorem equivFin_symm_apply {n : ℕ} (k : ℕ) (hk : k < 2 ^ n) (i : Fin n) :
    (BitString.equivFin n).symm ⟨k, hk⟩ i = natBit k i.val := by
  induction n generalizing k with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    let x := (BitString.equivFin (n + 1)).symm ⟨k, hk⟩
    have hxval : (BitString.equivFin (n + 1) x : ℕ) = k := by
      simp [x]
    rw [BitString.val_equivFin_succ] at hxval
    have hinit_lt : (BitString.equivFin n (Fin.init x) : ℕ) < 2 ^ n :=
      (BitString.equivFin n (Fin.init x)).isLt
    have hdiv : k / 2 ^ n = (x (Fin.last n)).toNat := by
      have hpos : 0 < 2 ^ n := by positivity
      rw [← hxval, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hinit_lt, zero_add]
    have hmod : k % 2 ^ n = (BitString.equivFin n (Fin.init x) : ℕ) := by
      rw [← hxval, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hinit_lt]
    refine Fin.lastCases ?_ ?_ i
    · change x (Fin.last n) = natBit k n
      simp only [natBit, Nat.shiftRight_eq_div_pow, hdiv]
      cases x (Fin.last n) <;> decide
    · intro j
      have hsub : Fin.init x =
        (BitString.equivFin n).symm ⟨k % 2 ^ n, Nat.mod_lt _ (by positivity)⟩ := by
        apply (BitString.equivFin n).injective
        ext
        simp [hmod]
      change Fin.init x j = natBit k j.val
      rw [hsub, ih (k % 2 ^ n) (Nat.mod_lt _ (by positivity)) j]
      simp only [natBit, Nat.shiftRight_eq_div_pow]
      have hpow : 2 ^ n = 2 ^ j.val * 2 ^ (n - j.val) := by
        rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt j.isLt)]
      have hmoddiv : (k % 2 ^ n) / 2 ^ j.val = (k / 2 ^ j.val) % 2 ^ (n - j.val) := by
        rw [hpow, Nat.mod_mul_right_div_self]
      have h2dvd : 2 ∣ 2 ^ (n - j.val) := dvd_pow_self 2 (by omega)
      rw [hmoddiv, Nat.mod_mod_of_dvd _ h2dvd]

/-- `BTree.xorShiftNat k` agrees with `BTree.xorShift ((equivFin n).symm ⟨k, hk⟩)`. -/
theorem BTree.xorShiftNat_eq_xorShift {α : Type u} :
    ∀ {n : ℕ} (k : ℕ) (hk : k < 2 ^ n) (t : BTree α n),
      t.xorShiftNat k = t.xorShift ((BitString.equivFin n).symm ⟨k, hk⟩)
  | 0, _, _, .leaf _ => rfl
  | n + 1, k, hk, .node l r => by
    have hlast : (BitString.equivFin (n + 1)).symm ⟨k, hk⟩ (Fin.last n) = natBit k n :=
      equivFin_symm_apply k hk (Fin.last n)
    have hinit : Fin.init ((BitString.equivFin (n + 1)).symm ⟨k, hk⟩) =
        (BitString.equivFin n).symm ⟨k % 2 ^ n, Nat.mod_lt _ (by positivity)⟩ := by
      funext j
      change (BitString.equivFin (n + 1)).symm ⟨k, hk⟩ j.castSucc = _
      rw [equivFin_symm_apply k hk j.castSucc, equivFin_symm_apply]
      simp only [Fin.val_castSucc, natBit, Nat.shiftRight_eq_div_pow]
      have hpow : 2 ^ n = 2 ^ j.val * 2 ^ (n - j.val) := by
        rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt j.isLt)]
      rw [hpow, Nat.mod_mul_right_div_self,
        Nat.mod_mod_of_dvd _ (dvd_pow_self 2 (by omega))]
    have hmod_eq : ∀ (t' : BTree α n), t'.xorShiftNat k = t'.xorShiftNat (k % 2 ^ n) := by
      clear l r hlast hinit hk
      induction n generalizing k with
      | zero => intro t'; cases t'; rfl
      | succ m ihm =>
        intro t'
        cases t' with
        | node l' r' =>
          have hbit : (k >>> m) % 2 = ((k % 2 ^ (m + 1)) >>> m) % 2 := by
            simp only [Nat.shiftRight_eq_div_pow]
            have hpow : 2 ^ (m + 1) = 2 ^ m * 2 := pow_succ 2 m
            rw [hpow, Nat.mod_mul_right_div_self, Nat.mod_mod]
          have hmod_nest : (k % 2 ^ (m + 1)) % 2 ^ m = k % 2 ^ m :=
            Nat.mod_mod_of_dvd k (pow_dvd_pow 2 (Nat.le_succ m))
          simp only [BTree.xorShiftNat, hbit]
          split_ifs
          · congr 1
            · rw [ihm k r', ihm (k % 2 ^ (m + 1)) r', hmod_nest]
            · rw [ihm k l', ihm (k % 2 ^ (m + 1)) l', hmod_nest]
          · congr 1
            · rw [ihm k l', ihm (k % 2 ^ (m + 1)) l', hmod_nest]
            · rw [ihm k r', ihm (k % 2 ^ (m + 1)) r', hmod_nest]
    simp only [BTree.xorShiftNat, BTree.xorShift, hlast, natBit, hinit]
    by_cases h : (k >>> n) % 2 = 1
    · simp only [h, ↓reduceIte, decide_true]
      congr 1
      · rw [hmod_eq r, BTree.xorShiftNat_eq_xorShift (k % 2 ^ n) (Nat.mod_lt _ (by positivity)) r]
      · rw [hmod_eq l, BTree.xorShiftNat_eq_xorShift (k % 2 ^ n) (Nat.mod_lt _ (by positivity)) l]
    · simp only [h, ↓reduceIte, decide_false, Bool.false_eq_true]
      congr 1
      · rw [hmod_eq l, BTree.xorShiftNat_eq_xorShift (k % 2 ^ n) (Nat.mod_lt _ (by positivity)) l]
      · rw [hmod_eq r, BTree.xorShiftNat_eq_xorShift (k % 2 ^ n) (Nat.mod_lt _ (by positivity)) r]

/-- `BTree.all p t = true` iff `p (t.get x) = true` for every `x : BitString n`. -/
theorem BTree.all_eq_true_iff {α : Type u} (p : α → Bool) :
    ∀ {n : ℕ} (t : BTree α n), t.all p = true ↔ ∀ x : BitString n, p (t.get x) = true
  | 0, .leaf v => by
    simp only [BTree.all, BTree.get]
    exact ⟨fun h _ ↦ h, fun h ↦ h (fun i ↦ Fin.elim0 i)⟩
  | n + 1, .node l r => by
    simp only [BTree.all, Bool.and_eq_true, BTree.all_eq_true_iff]
    constructor
    · rintro ⟨hl, hr⟩ x
      simp only [BTree.get]
      split_ifs
      · exact hr (Fin.init x)
      · exact hl (Fin.init x)
    · intro h
      refine ⟨fun y ↦ ?_, fun y ↦ ?_⟩
      · simpa [BTree.get, Fin.snoc_last, Fin.init_snoc] using h (Fin.snoc y false)
      · simpa [BTree.get, Fin.snoc_last, Fin.init_snoc] using h (Fin.snoc y true)

/-- Splitting a sum over `BitString (n + 1)` into last-bit `false` and last-bit `true`. -/
private theorem sum_bitString_succ {M : Type*} [AddCommMonoid M] {n : ℕ}
    (g : BitString (n + 1) → M) :
    ∑ x : BitString (n + 1), g x =
      (∑ y : BitString n, g (Fin.snoc y false)) + (∑ y : BitString n, g (Fin.snoc y true)) := by
  let e : BitString n × Bool ≃ BitString (n + 1) :=
    { toFun := fun p ↦ Fin.snoc p.1 p.2
      invFun := fun x ↦ (Fin.init x, x (Fin.last n))
      left_inv := fun p ↦ by ext <;> simp
      right_inv := fun x ↦ Fin.snoc_init_self x }
  rw [← Fintype.sum_equiv e (fun p ↦ g (Fin.snoc p.1 p.2)) g (fun _ ↦ rfl),
    Fintype.sum_prod_type_right, Fintype.sum_bool, add_comm]

/-- `BTree.foldSumNat t` equals the sum of `t.get x` over all `x : BitString n`. -/
theorem BTree.foldSumNat_eq_sum :
    ∀ {n : ℕ} (t : BTree ℕ n), t.foldSumNat = ∑ x : BitString n, t.get x
  | 0, .leaf v => by
    simp [BTree.foldSumNat, BTree.get]
  | n + 1, .node l r => by
    rw [sum_bitString_succ, BTree.foldSumNat, BTree.foldSumNat_eq_sum l, BTree.foldSumNat_eq_sum r]
    congr 1 <;> refine sum_congr rfl fun y _ ↦ ?_ <;>
      simp [BTree.get, Fin.snoc_last, Fin.init_snoc]

/-- `BTree.foldMaxNat t` bounds every leaf from above. -/
theorem BTree.get_le_foldMaxNat :
    ∀ {n : ℕ} (t : BTree ℕ n) (x : BitString n), t.get x ≤ t.foldMaxNat
  | 0, .leaf _, _ => le_rfl
  | n + 1, .node l r, x => by
    simp only [BTree.get, BTree.foldMaxNat]
    split_ifs
    · exact (BTree.get_le_foldMaxNat r (Fin.init x)).trans (le_max_right _ _)
    · exact (BTree.get_le_foldMaxNat l (Fin.init x)).trans (le_max_left _ _)

/-- Some leaf attains `BTree.foldMaxNat t`. -/
theorem BTree.exists_get_eq_foldMaxNat :
    ∀ {n : ℕ} (t : BTree ℕ n), ∃ x : BitString n, t.get x = t.foldMaxNat
  | 0, .leaf _ => ⟨fun i ↦ Fin.elim0 i, rfl⟩
  | n + 1, .node l r => by
    rcases le_total l.foldMaxNat r.foldMaxNat with h | h
    · obtain ⟨y, hy⟩ := BTree.exists_get_eq_foldMaxNat r
      refine ⟨Fin.snoc y true, ?_⟩
      simp [BTree.get, BTree.foldMaxNat, Fin.snoc_last, Fin.init_snoc, hy, max_eq_right h]
    · obtain ⟨y, hy⟩ := BTree.exists_get_eq_foldMaxNat l
      refine ⟨Fin.snoc y false, ?_⟩
      simp [BTree.get, BTree.foldMaxNat, Fin.snoc_last, Fin.init_snoc, hy, max_eq_left h]

/-- `BTree.foldMaxAbs t` bounds `(t.get x).natAbs` for every `x : BitString n`. -/
theorem BTree.natAbs_get_le_foldMaxAbs :
    ∀ {n : ℕ} (t : BTree ℤ n) (x : BitString n), (t.get x).natAbs ≤ t.foldMaxAbs
  | 0, .leaf _, _ => le_rfl
  | n + 1, .node l r, x => by
    simp only [BTree.get, BTree.foldMaxAbs]
    split_ifs
    · exact (BTree.natAbs_get_le_foldMaxAbs r (Fin.init x)).trans (le_max_right _ _)
    · exact (BTree.natAbs_get_le_foldMaxAbs l (Fin.init x)).trans (le_max_left _ _)

/-- Some leaf attains `BTree.foldMaxAbs t`. -/
theorem BTree.exists_natAbs_get_eq_foldMaxAbs :
    ∀ {n : ℕ} (t : BTree ℤ n), ∃ x : BitString n, (t.get x).natAbs = t.foldMaxAbs
  | 0, .leaf _ => ⟨fun i ↦ Fin.elim0 i, rfl⟩
  | n + 1, .node l r => by
    rcases le_total l.foldMaxAbs r.foldMaxAbs with h | h
    · obtain ⟨y, hy⟩ := BTree.exists_natAbs_get_eq_foldMaxAbs r
      refine ⟨Fin.snoc y true, ?_⟩
      simp [BTree.get, BTree.foldMaxAbs, Fin.snoc_last, Fin.init_snoc, hy, max_eq_right h]
    · obtain ⟨y, hy⟩ := BTree.exists_natAbs_get_eq_foldMaxAbs l
      refine ⟨Fin.snoc y false, ?_⟩
      simp [BTree.get, BTree.foldMaxAbs, Fin.snoc_last, Fin.init_snoc, hy, max_eq_left h]

/-- `BTree.countTrue t` equals the cardinality `#{x | t.get x = true}`. -/
theorem BTree.countTrue_eq_card :
    ∀ {n : ℕ} (t : BTree Bool n), t.countTrue = #{x : BitString n | t.get x = true}
  | 0, .leaf b => by
    cases b <;> simp [BTree.countTrue, BTree.get]
  | n + 1, .node l r => by
    rw [BTree.countTrue, BTree.countTrue_eq_card l, BTree.countTrue_eq_card r,
      Finset.card_filter, Finset.card_filter, Finset.card_filter, sum_bitString_succ]
    congr 1 <;> refine sum_congr rfl fun y _ ↦ ?_ <;>
      simp [BTree.get, Fin.snoc_last, Fin.init_snoc]

/-! ### 3. Verified Fast Walsh–Hadamard Transform (FWHT) -/

/-- Recursive butterfly Fast Walsh–Hadamard Transform on `BTree ℤ n`. -/
@[expose] def BTree.fwht : ∀ {n : ℕ}, BTree ℤ n → BTree ℤ n
  | 0, .leaf v => .leaf v
  | _ + 1, .node l r =>
    let l' := l.fwht
    let r' := r.fwht
    .node (BTree.zipWith (· + ·) l' r') (BTree.zipWith (· - ·) l' r')

/-- **Soundness of `BTree.fwht`**: leaf `a` of `t.fwht` equals the exact Walsh–Hadamard sum
`∑ x, (-1) ^ (a ⬝ᵥ x) * t.get x`. -/
theorem BTree.fwht_get :
    ∀ {n : ℕ} (t : BTree ℤ n) (a : BitString n),
      t.fwht.get a = ∑ x : BitString n, (if a ⬝ᵥ x then (-1 : ℤ) else 1) * t.get x
  | 0, .leaf v, a => by
    simp [BTree.fwht, BTree.get]
  | n + 1, .node l r, a => by
    have hdot : ∀ (y : BitString n) (b : Bool),
        a ⬝ᵥ Fin.snoc y b = ((Fin.init a ⬝ᵥ y) ^^ (a (Fin.last n) && b)) := by
      intro y b
      simp only [dotProduct, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
      rfl
    rw [sum_bitString_succ]
    have hleft :
        ∑ y : BitString n, (if a ⬝ᵥ Fin.snoc y false then (-1 : ℤ) else 1) *
            (BTree.node l r).get (Fin.snoc y false) = l.fwht.get (Fin.init a) := by
      rw [BTree.fwht_get l (Fin.init a)]
      refine sum_congr rfl fun y _ ↦ ?_
      simp [hdot, BTree.get, Fin.snoc_last, Fin.init_snoc]
    have hright :
        ∑ y : BitString n, (if a ⬝ᵥ Fin.snoc y true then (-1 : ℤ) else 1) *
            (BTree.node l r).get (Fin.snoc y true) =
          if a (Fin.last n) then -r.fwht.get (Fin.init a) else r.fwht.get (Fin.init a) := by
      rw [BTree.fwht_get r (Fin.init a)]
      cases ha : a (Fin.last n)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        refine sum_congr rfl fun y _ ↦ ?_
        simp [hdot, ha, BTree.get, Fin.snoc_last, Fin.init_snoc]
      · simp only [↓reduceIte, ← sum_neg_distrib]
        refine sum_congr rfl fun y _ ↦ ?_
        simp only [hdot, ha, Bool.and_true, BTree.get, Fin.snoc_last, Fin.init_snoc]
        cases Fin.init a ⬝ᵥ y <;> simp
    rw [hleft, hright]
    simp only [BTree.fwht, BTree.get]
    split_ifs with ha
    · rw [BTree.zipWith_get, sub_eq_add_neg]
    · rw [BTree.zipWith_get]

/-- Evaluating `BTree.fwht` on the `±1` truth-table tree of `f` yields `walshSum f a`. -/
theorem BTree.fwht_get_eq_walshSum {n : ℕ} (f : BooleanFunction n) (t : BTree ℤ n)
    (ht : ∀ x : BitString n, t.get x = if f x then (-1 : ℤ) else 1) (a : BitString n) :
    t.fwht.get a = walshSum f a := by
  rw [BTree.fwht_get, walshSum_eq_sum]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [ht x]
  cases f x <;> cases a ⬝ᵥ x <;> decide

/-- `foldMaxAbs t.fwht` equals `maxWalshAbs f` whenever `t` holds the `±1` truth table of `f`. -/
theorem BTree.foldMaxAbs_fwht_eq_maxWalshAbs {n : ℕ} (f : BooleanFunction n) (t : BTree ℤ n)
    (ht : ∀ x : BitString n, t.get x = if f x then (-1 : ℤ) else 1) :
    t.fwht.foldMaxAbs = maxWalshAbs f := by
  apply le_antisymm
  · obtain ⟨a, ha⟩ := BTree.exists_natAbs_get_eq_foldMaxAbs t.fwht
    rw [← ha, BTree.fwht_get_eq_walshSum f t ht a]
    exact natAbs_walshSum_le_maxWalshAbs f a
  · rw [maxWalshAbs_le_iff]
    intro a
    rw [← BTree.fwht_get_eq_walshSum f t ht a]
    exact BTree.natAbs_get_le_foldMaxAbs t.fwht a

/-! ### 4. Verified Fast Möbius Transform (ANF / Algebraic Degree) -/

/-- Recursive butterfly Fast Möbius Transform over `Bool` (`ZMod 2`). -/
@[expose] def BTree.fmt : ∀ {n : ℕ}, BTree Bool n → BTree Bool n
  | 0, .leaf v => .leaf v
  | _ + 1, .node l r =>
    let l' := l.fmt
    let r' := r.fmt
    .node l' (BTree.zipWith xor l' r')

/-- **Soundness of `BTree.fmt`**: leaf `a` of `t.fmt` equals
`decide (anfCoeff f (maskSupport a) ≠ 0)` whenever `t` holds the truth table of `f`. -/
theorem BTree.fmt_get_eq_anfCoeff :
    ∀ {n : ℕ} (f : BooleanFunction n) (t : BTree Bool n),
      (∀ x : BitString n, t.get x = f x) →
      ∀ a : BitString n,
        bitVal (ZMod 2) (t.fmt.get a) = anfCoeff f (maskSupport a)
  | 0, f, .leaf v, ht, a => by
    have hv : v = f (fun i ↦ Fin.elim0 i) := ht _
    have hempty : maskSupport a = ∅ := by
      ext i; exact Fin.elim0 i
    rw [hempty, anfCoeff_eq, subsetMobius]
    simp only [powerset_empty, sum_singleton, card_empty, Nat.sub_self, pow_zero, one_zsmul,
      BTree.fmt, BTree.get, hv]
    congr 2
    funext i
    exact Fin.elim0 i
  | n + 1, f, .node l r, ht, a => by
    let fl : BooleanFunction n := fun y ↦ f (Fin.snoc y false)
    let fr : BooleanFunction n := fun y ↦ f (Fin.snoc y true)
    have htl : ∀ y : BitString n, l.get y = fl y := fun y ↦ by
      simpa [fl, BTree.get, Fin.snoc_last, Fin.init_snoc] using ht (Fin.snoc y false)
    have htr : ∀ y : BitString n, r.get y = fr y := fun y ↦ by
      simpa [fr, BTree.get, Fin.snoc_last, Fin.init_snoc] using ht (Fin.snoc y true)
    have hih_l := BTree.fmt_get_eq_anfCoeff fl l htl (Fin.init a)
    have hih_r := BTree.fmt_get_eq_anfCoeff fr r htr (Fin.init a)
    have hneg1 : ∀ (k : ℕ) (z : ZMod 2), (-1 : ℤ) ^ k • z = z := fun k z ↦ by
      rw [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
      have h : (-1 : ZMod 2) = 1 := by decide
      rw [h, one_pow, one_mul]
    have hcastSub : ∀ (U : Finset (Fin n)),
        (fun i : Fin (n + 1) ↦ decide (i ∈ U.map Fin.castSuccEmb)) =
          Fin.snoc (fun j : Fin n ↦ decide (j ∈ U)) false := by
      intro U
      funext i
      refine Fin.lastCases ?_ ?_ i
      · simp
      · intro j
        simp
    have hcastIns : ∀ (U : Finset (Fin n)),
        (fun i : Fin (n + 1) ↦ decide (i ∈ insert (Fin.last n) (U.map Fin.castSuccEmb))) =
          Fin.snoc (fun j : Fin n ↦ decide (j ∈ U)) true := by
      intro U
      funext i
      refine Fin.lastCases ?_ ?_ i
      · simp
      · intro j
        simp [Fin.castSucc_ne_last]
    have hsupp_false (ha : a (Fin.last n) = false) :
        maskSupport a = (maskSupport (Fin.init a)).map Fin.castSuccEmb := by
      ext i
      refine Fin.lastCases ?_ ?_ i
      · simp [ha]
      · intro j
        simp [Fin.init]
    have hsupp_true (ha : a (Fin.last n) = true) :
        maskSupport a = insert (Fin.last n) ((maskSupport (Fin.init a)).map Fin.castSuccEmb) := by
      ext i
      refine Fin.lastCases ?_ ?_ i
      · simp [ha]
      · intro j
        simp [Fin.init, Fin.castSucc_ne_last]
    have hsum_map_powerset : ∀ (S : Finset (Fin n)) (g : Finset (Fin (n + 1)) → ZMod 2),
        ∑ V ∈ (S.map Fin.castSuccEmb).powerset, g V =
          ∑ U ∈ S.powerset, g (U.map Fin.castSuccEmb) := by
      intro S g
      symm
      refine Finset.sum_bij (fun U _ ↦ U.map Fin.castSuccEmb) ?_ ?_ ?_ ?_
      · intro U hU
        rw [mem_powerset] at hU ⊢
        intro i hi
        rcases mem_map.mp hi with ⟨j, hj, rfl⟩
        exact mem_map.mpr ⟨j, hU hj, rfl⟩
      · intro U₁ _ U₂ _ heq
        exact Finset.map_injective Fin.castSuccEmb heq
      · intro V hV
        refine ⟨univ.filter fun j : Fin n ↦ j.castSucc ∈ V, ?_, ?_⟩
        · rw [mem_powerset] at hV ⊢
          intro j hj
          have hmem := hV (mem_filter.mp hj).2
          simpa using hmem
        · ext i
          refine Fin.lastCases ?_ ?_ i
          · have h1 : Fin.last n ∉ V := fun h ↦ by
              have := mem_powerset.mp hV h
              simp [Fin.castSucc_ne_last] at this
            simp [h1]
          · intro j
            simp
      · intro _ _
        rfl
    simp only [BTree.fmt, BTree.get]
    cases ha : a (Fin.last n)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hih_l, anfCoeff_eq, anfCoeff_eq, subsetMobius, subsetMobius, hsupp_false ha]
      simp_rw [hneg1]
      rw [hsum_map_powerset]
      refine sum_congr rfl fun U _ ↦ ?_
      change bitVal (ZMod 2) (f (Fin.snoc (fun j ↦ decide (j ∈ U)) false)) = _
      rw [← hcastSub U]
    · simp only [↓reduceIte, BTree.zipWith_get]
      have hxor : ∀ (b₁ b₂ : Bool),
          bitVal (ZMod 2) (b₁ ^^ b₂) = bitVal (ZMod 2) b₁ + bitVal (ZMod 2) b₂ := by
        intro b₁ b₂; cases b₁ <;> cases b₂ <;> decide
      rw [hxor, hih_l, hih_r, anfCoeff_eq, anfCoeff_eq, anfCoeff_eq,
        subsetMobius, subsetMobius, subsetMobius, hsupp_true ha]
      simp_rw [hneg1]
      have hnotmem : Fin.last n ∉ (maskSupport (Fin.init a)).map Fin.castSuccEmb := by
        simp [Fin.castSucc_ne_last]
      rw [Finset.powerset_insert, Finset.sum_union]
      · rw [hsum_map_powerset, Finset.sum_image, hsum_map_powerset]
        · congr 1
          · refine sum_congr rfl fun U _ ↦ ?_
            change bitVal (ZMod 2) (f (Fin.snoc (fun j ↦ decide (j ∈ U)) false)) = _
            rw [← hcastSub U]
          · refine sum_congr rfl fun U _ ↦ ?_
            change bitVal (ZMod 2) (f (Fin.snoc (fun j ↦ decide (j ∈ U)) true)) = _
            rw [← hcastIns U]
        · intro U₁ hU₁ U₂ hU₂ heq
          have h1 : Fin.last n ∉ U₁ := fun hmem ↦ hnotmem (mem_powerset.mp hU₁ hmem)
          have h2 : Fin.last n ∉ U₂ := fun hmem ↦ hnotmem (mem_powerset.mp hU₂ hmem)
          have h3 := congrArg (fun S ↦ S.erase (Fin.last n)) heq
          simpa [Finset.erase_insert h1, Finset.erase_insert h2] using h3
      · rw [Finset.disjoint_left]
        intro S hS hS'
        rcases mem_image.mp hS' with ⟨U, _, rfl⟩
        exact hnotmem (mem_powerset.mp hS (mem_insert_self _ _))

/-- `BTree.countTrue t.fmt` equals `anfNonzeroCount f`. -/
theorem BTree.countTrue_fmt_eq_anfNonzeroCount {n : ℕ} (f : BooleanFunction n) (t : BTree Bool n)
    (ht : ∀ x : BitString n, t.get x = f x) :
    t.fmt.countTrue = anfNonzeroCount f := by
  rw [BTree.countTrue_eq_card, anfNonzeroCount_eq]
  refine Finset.card_bij (fun a _ ↦ maskSupport a) ?_ ?_ ?_
  · intro a ha
    simp only [mem_filter, mem_univ, true_and] at ha ⊢
    rw [← BTree.fmt_get_eq_anfCoeff f t ht a, ha]
    decide
  · intro a₁ _ a₂ _ h
    exact (maskSupportEquiv n).injective (by simpa using h)
  · intro T hT
    simp only [mem_filter, mem_univ, true_and] at hT
    have heq : maskSupport ((maskSupportEquiv n).symm T) = T := by
      rw [← maskSupportEquiv_apply]
      exact (maskSupportEquiv n).apply_symm_apply T
    refine ⟨(maskSupportEquiv n).symm T, ?_, heq⟩
    simp only [mem_filter, mem_univ, true_and]
    have hcoeff := BTree.fmt_get_eq_anfCoeff f t ht ((maskSupportEquiv n).symm T)
    rw [heq] at hcoeff
    cases hval : t.fmt.get ((maskSupportEquiv n).symm T)
    · rw [hval, bitVal_false] at hcoeff
      exact absurd hcoeff.symm hT
    · rfl

/-- Helper characterization of `BTree.maxTrueWeightAux`. -/
private theorem BTree.maxTrueWeightAux_spec :
    ∀ {n : ℕ} (w : ℕ) (t : BTree Bool n),
      (∀ a : BitString n, t.get a = true → w + #(maskSupport a) ≤ t.maxTrueWeightAux w) ∧
      (t.maxTrueWeightAux w = 0 ∨
        ∃ a : BitString n, t.get a = true ∧ w + #(maskSupport a) = t.maxTrueWeightAux w)
  | 0, w, .leaf b => by
    cases b
    · refine ⟨fun a ha ↦ absurd ha (by simp [BTree.get]), Or.inl rfl⟩
    · refine ⟨fun a _ ↦ ?_, Or.inr ⟨fun i ↦ Fin.elim0 i, rfl, ?_⟩⟩
      · have hempty : maskSupport a = ∅ := by ext i; exact Fin.elim0 i
        simp [BTree.maxTrueWeightAux, hempty]
      · have hempty : maskSupport (fun i : Fin 0 ↦ Fin.elim0 i) = ∅ := by ext i; exact Fin.elim0 i
        simp [BTree.maxTrueWeightAux, hempty]
  | n + 1, w, .node l r => by
    have hcard_false : ∀ a : BitString (n + 1), a (Fin.last n) = false →
        #(maskSupport a) = #(maskSupport (Fin.init a)) := by
      intro a ha
      have h : maskSupport a = (maskSupport (Fin.init a)).map Fin.castSuccEmb := by
        ext i; refine Fin.lastCases ?_ ?_ i
        · simp [ha]
        · intro j; simp [Fin.init]
      rw [h, Finset.card_map]
    have hcard_true : ∀ a : BitString (n + 1), a (Fin.last n) = true →
        #(maskSupport a) = #(maskSupport (Fin.init a)) + 1 := by
      intro a ha
      have h : maskSupport a =
          insert (Fin.last n) ((maskSupport (Fin.init a)).map Fin.castSuccEmb) := by
        ext i; refine Fin.lastCases ?_ ?_ i
        · simp [ha]
        · intro j; simp [Fin.init, Fin.castSucc_ne_last]
      rw [h, Finset.card_insert_of_notMem (by simp [Fin.castSucc_ne_last]), Finset.card_map]
    obtain ⟨hl1, hl2⟩ := BTree.maxTrueWeightAux_spec w l
    obtain ⟨hr1, hr2⟩ := BTree.maxTrueWeightAux_spec (w + 1) r
    constructor
    · intro a ha
      simp only [BTree.maxTrueWeightAux]
      cases hlast : a (Fin.last n)
      · rw [hcard_false a hlast]
        have hlget : l.get (Fin.init a) = true := by simpa [BTree.get, hlast] using ha
        exact (hl1 (Fin.init a) hlget).trans (le_max_left _ _)
      · rw [hcard_true a hlast]
        have hrget : r.get (Fin.init a) = true := by simpa [BTree.get, hlast] using ha
        have hstep := hr1 (Fin.init a) hrget
        omega
    · simp only [BTree.maxTrueWeightAux]
      rcases le_total (l.maxTrueWeightAux w) (r.maxTrueWeightAux (w + 1)) with hle | hle
      · rw [max_eq_right hle]
        rcases hr2 with hr0 | ⟨y, hy1, hy2⟩
        · exact Or.inl hr0
        · refine Or.inr ⟨Fin.snoc y true, ?_, ?_⟩
          · simpa [BTree.get, Fin.snoc_last, Fin.init_snoc] using hy1
          · rw [hcard_true _ (by simp), Fin.init_snoc]
            omega
      · rw [max_eq_left hle]
        rcases hl2 with hl0 | ⟨y, hy1, hy2⟩
        · exact Or.inl hl0
        · refine Or.inr ⟨Fin.snoc y false, ?_, ?_⟩
          · simpa [BTree.get, Fin.snoc_last, Fin.init_snoc] using hy1
          · rw [hcard_false _ (by simp), Fin.init_snoc]
            exact hy2

/-- `BTree.maxTrueWeight t.fmt` equals `algebraicDegree f`. -/
theorem BTree.maxTrueWeight_fmt_eq_algebraicDegree {n : ℕ} (f : BooleanFunction n)
    (t : BTree Bool n) (ht : ∀ x : BitString n, t.get x = f x) :
    t.fmt.maxTrueWeight = algebraicDegree f := by
  obtain ⟨h1, h2⟩ := BTree.maxTrueWeightAux_spec 0 t.fmt
  apply le_antisymm
  · rcases h2 with h0 | ⟨a, ha1, ha2⟩
    · simp [BTree.maxTrueWeight, h0]
    · simp only [BTree.maxTrueWeight, ← ha2, zero_add]
      refine card_le_algebraicDegree_of_anfCoeff_ne_zero ?_
      rw [← BTree.fmt_get_eq_anfCoeff f t ht a, ha1]
      decide
  · refine algebraicDegree_le_of_forall fun T hT ↦ ?_
    let a := (maskSupportEquiv n).symm T
    have ha_supp : maskSupport a = T := by
      rw [← maskSupportEquiv_apply]
      exact (maskSupportEquiv n).apply_symm_apply T
    have hcoeff := BTree.fmt_get_eq_anfCoeff f t ht a
    rw [ha_supp] at hcoeff
    have htrue : t.fmt.get a = true := by
      cases hv : t.fmt.get a
      · rw [hv, bitVal_false] at hcoeff; exact absurd hcoeff.symm hT
      · rfl
    have hbound := h1 a htrue
    simpa [BTree.maxTrueWeight, ha_supp] using hbound

/-! ### 5. Verified Frequency Histograms for DDT Evaluation -/

/-- Constant `0` tree of depth `n`. -/
@[expose] def BTree.zeroNat : ∀ (n : ℕ), BTree ℕ n
  | 0 => .leaf 0
  | n + 1 => .node (BTree.zeroNat n) (BTree.zeroNat n)

/-- Increment the leaf at natural-number bitstring index `k` (reading bit `n` at depth `n + 1`). -/
@[expose] def BTree.incAtNat : ∀ {n : ℕ}, ℕ → BTree ℕ n → BTree ℕ n
  | 0, _, .leaf v => .leaf (v + 1)
  | n + 1, k, .node l r =>
    if (k >>> n) % 2 = 1 then
      .node l (r.incAtNat k)
    else
      .node (l.incAtNat k) r

/-- Fold all leaves of a `BTree ℕ m` into an accumulator `BTree ℕ n` by incrementing at each
leaf value. -/
@[expose] def BTree.addHistogram {n : ℕ} : ∀ {m : ℕ}, BTree ℕ m → BTree ℕ n → BTree ℕ n
  | 0, .leaf k, acc => acc.incAtNat k
  | _ + 1, .node l r, acc => r.addHistogram (l.addHistogram acc)

/-- Frequency histogram of a `BTree ℕ m` with leaf values `< 2 ^ n`. -/
@[expose] def BTree.histogram (n : ℕ) {m : ℕ} (t : BTree ℕ m) : BTree ℕ n :=
  t.addHistogram (BTree.zeroNat n)

/-- Every leaf of `BTree.zeroNat n` is `0`. -/
@[simp] theorem BTree.zeroNat_get :
    ∀ (n : ℕ) (y : BitString n), (BTree.zeroNat n).get y = 0
  | 0, _ => rfl
  | n + 1, y => by
    simp only [BTree.zeroNat, BTree.get]
    split_ifs <;> exact BTree.zeroNat_get n (Fin.init y)

/-- Incrementing `acc` at natural index `k < 2 ^ n` increments the leaf `equivFin n y = k`. -/
theorem BTree.incAtNat_get :
    ∀ {n : ℕ} (k : ℕ), k < 2 ^ n → ∀ (acc : BTree ℕ n) (y : BitString n),
      (acc.incAtNat k).get y = acc.get y + if (BitString.equivFin n y : ℕ) = k then 1 else 0
  | 0, k, hk, .leaf v, y => by
    have hk0 : k = 0 := by omega
    simp [BTree.incAtNat, BTree.get, hk0]
  | n + 1, k, hk, .node l r, y => by
    have hval := BitString.val_equivFin_succ y
    have hinit_lt : (BitString.equivFin n (Fin.init y) : ℕ) < 2 ^ n :=
      (BitString.equivFin n (Fin.init y)).isLt
    have hbit : (k >>> n) % 2 = 1 ↔ 2 ^ n ≤ k := by
      rw [Nat.shiftRight_eq_div_pow]
      have hlt2 : k / 2 ^ n < 2 := by
        rw [Nat.div_lt_iff_lt_mul (by positivity)]
        simpa [pow_succ, mul_comm] using hk
      have hge : 1 ≤ k / 2 ^ n ↔ 2 ^ n ≤ k := by
        rw [Nat.le_div_iff_mul_le (by positivity), one_mul]
      have hcases : k / 2 ^ n = 0 ∨ k / 2 ^ n = 1 := by
        generalize hq : k / 2 ^ n = q at hlt2 ⊢
        omega
      rcases hcases with h0 | h1
      · simp [h0, ← hge]
      · simp [h1, ← hge]
    have hinc_mod : ∀ (t' : BTree ℕ n), t'.incAtNat k = t'.incAtNat (k % 2 ^ n) := by
      clear l r hval hinit_lt hbit hk y
      induction n generalizing k with
      | zero => intro t'; cases t'; rfl
      | succ m ihm =>
        intro t'
        cases t' with
        | node l' r' =>
          have hbit' : (k >>> m) % 2 = ((k % 2 ^ (m + 1)) >>> m) % 2 := by
            simp only [Nat.shiftRight_eq_div_pow]
            have hpow : 2 ^ (m + 1) = 2 ^ m * 2 := pow_succ 2 m
            rw [hpow, Nat.mod_mul_right_div_self, Nat.mod_mod]
          have hmod_nest : (k % 2 ^ (m + 1)) % 2 ^ m = k % 2 ^ m :=
            Nat.mod_mod_of_dvd k (pow_dvd_pow 2 (Nat.le_succ m))
          simp only [BTree.incAtNat, hbit']
          split_ifs
          · congr 1; rw [ihm k r', ihm (k % 2 ^ (m + 1)) r', hmod_nest]
          · congr 1; rw [ihm k l', ihm (k % 2 ^ (m + 1)) l', hmod_nest]
    by_cases h1 : (k >>> n) % 2 = 1
    · simp only [BTree.incAtNat, h1, ↓reduceIte, BTree.get]
      cases h2 : y (Fin.last n)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hge : 2 ^ n ≤ k := hbit.mp h1
        have hne : (BitString.equivFin (n + 1) y : ℕ) ≠ k := by
          rw [hval, h2, Bool.toNat_false, zero_mul, add_zero]
          omega
        simp [hne]
      · simp only [↓reduceIte]
        rw [hinc_mod r,
          BTree.incAtNat_get (k % 2 ^ n) (Nat.mod_lt _ (by positivity)) r (Fin.init y)]
        congr 1
        have hge : 2 ^ n ≤ k := hbit.mp h1
        have hkm : k % 2 ^ n + 2 ^ n = k := by
          have hlt2 : k < 2 ^ n + 2 ^ n := by
            have : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [pow_succ]; omega
            omega
          have hsub : k % 2 ^ n = k - 2 ^ n := by
            rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
          omega
        have heq_iff : (BitString.equivFin n (Fin.init y) : ℕ) = k % 2 ^ n ↔
            (BitString.equivFin (n + 1) y : ℕ) = k := by
          rw [hval, h2, Bool.toNat_true, one_mul]
          omega
        simp [heq_iff]
    · simp only [BTree.incAtNat, h1, ↓reduceIte, BTree.get]
      have hlt : k < 2 ^ n := not_le.mp (fun h ↦ h1 (hbit.mpr h))
      cases h2 : y (Fin.last n)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [BTree.incAtNat_get k hlt l (Fin.init y)]
        congr 1
        have heq_iff : (BitString.equivFin n (Fin.init y) : ℕ) = k ↔
            (BitString.equivFin (n + 1) y : ℕ) = k := by
          rw [hval, h2, Bool.toNat_false, zero_mul, add_zero]
        simp [heq_iff]
      · simp only [↓reduceIte]
        have hne : (BitString.equivFin (n + 1) y : ℕ) ≠ k := by
          rw [hval, h2, Bool.toNat_true, one_mul]
          omega
        simp [hne]

/-- Soundness of `BTree.addHistogram` against `Finset.card`. -/
theorem BTree.addHistogram_get {n : ℕ} :
    ∀ {m : ℕ} (t : BTree ℕ m), (∀ x : BitString m, t.get x < 2 ^ n) →
      ∀ (acc : BTree ℕ n) (y : BitString n),
        (t.addHistogram acc).get y =
          acc.get y + #{x : BitString m | t.get x = (BitString.equivFin n y : ℕ)}
  | 0, .leaf k, ht, acc, y => by
    have hk : k < 2 ^ n := ht (fun i ↦ Fin.elim0 i)
    rw [BTree.addHistogram, BTree.incAtNat_get k hk acc y]
    congr 1
    by_cases heq : (BitString.equivFin n y : ℕ) = k
    · simp [BTree.get, heq]
    · have hne : k ≠ (BitString.equivFin n y : ℕ) := Ne.symm heq
      simp [BTree.get, heq, hne]
  | m + 1, .node l r, ht, acc, y => by
    have htl : ∀ z : BitString m, l.get z < 2 ^ n := fun z ↦ by
      simpa [BTree.get, Fin.snoc_last, Fin.init_snoc] using ht (Fin.snoc z false)
    have htr : ∀ z : BitString m, r.get z < 2 ^ n := fun z ↦ by
      simpa [BTree.get, Fin.snoc_last, Fin.init_snoc] using ht (Fin.snoc z true)
    rw [BTree.addHistogram, BTree.addHistogram_get r htr, BTree.addHistogram_get l htl, add_assoc]
    congr 1
    rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, sum_bitString_succ]
    congr 1 <;> refine sum_congr rfl fun z _ ↦ ?_ <;>
      simp [BTree.get, Fin.snoc_last, Fin.init_snoc]

/-- **Soundness of `BTree.histogram`**: leaf `y` equals the exact count of `x` with
`t.get x = equivFin n y`. -/
theorem BTree.histogram_get_eq_card {m n : ℕ} (t : BTree ℕ m)
    (ht : ∀ x : BitString m, t.get x < 2 ^ n) (y : BitString n) :
    (t.histogram n).get y = #{x : BitString m | t.get x = (BitString.equivFin n y : ℕ)} := by
  simpa [BTree.histogram] using BTree.addHistogram_get t ht (BTree.zeroNat n) y

/-! ### 6. Direct `BTree` Literals, `toList`, and `rangeAux` -/

/-- Build a depth-4 `BTree` directly from 16 leaf values (zero list-splitting overhead). -/
@[expose] def BTree.ofRow16 {α : Type u}
    (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 : α) : BTree α 4 :=
  .node
    (.node (.node (.node (.leaf a0) (.leaf a1)) (.node (.leaf a2) (.leaf a3)))
           (.node (.node (.leaf a4) (.leaf a5)) (.node (.leaf a6) (.leaf a7))))
    (.node (.node (.node (.leaf a8) (.leaf a9)) (.node (.leaf a10) (.leaf a11)))
           (.node (.node (.leaf a12) (.leaf a13)) (.node (.leaf a14) (.leaf a15))))

/-- Build a depth-8 `BTree` directly from 16 depth-4 row trees. -/
@[expose] def BTree.ofRows16 {α : Type u}
    (r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 : BTree α 4) : BTree α 8 :=
  .node
    (.node (.node (.node r0 r1) (.node r2 r3))
           (.node (.node r4 r5) (.node r6 r7)))
    (.node (.node (.node r8 r9) (.node r10 r11))
           (.node (.node r12 r13) (.node r14 r15)))

/-- Linearize a `BTree` into a list with an accumulator (tail-friendly, zero `append`). -/
@[expose] def BTree.toListAux {α : Type u} : ∀ {n : ℕ}, BTree α n → List α → List α
  | 0, .leaf v, acc => v :: acc
  | _ + 1, .node l r, acc => l.toListAux (r.toListAux acc)

/-- Linearize a `BTree` into a `2 ^ n`-element list in `BitString.equivFin` order. -/
@[expose] def BTree.toList {α : Type u} {n : ℕ} (t : BTree α n) : List α :=
  t.toListAux []

/-- `toListAux t acc` equals `t.toList ++ acc`. -/
theorem BTree.toListAux_eq_append {α : Type u} :
    ∀ {n : ℕ} (t : BTree α n) (acc : List α), t.toListAux acc = t.toList ++ acc
  | 0, .leaf _, _ => rfl
  | _ + 1, .node l r, acc => by
    rw [BTree.toList, BTree.toListAux, BTree.toListAux, BTree.toListAux_eq_append l,
      BTree.toListAux_eq_append r acc, BTree.toListAux_eq_append l, BTree.toListAux_eq_append r,
      List.append_nil, List.append_assoc]

/-- Length of `t.toList` is `2 ^ n`. -/
theorem BTree.length_toList {α : Type u} :
    ∀ {n : ℕ} (t : BTree α n), t.toList.length = 2 ^ n
  | 0, .leaf _ => rfl
  | n + 1, .node l r => by
    rw [BTree.toList, BTree.toListAux, BTree.toListAux_eq_append l,
      BTree.toListAux_eq_append r, List.append_nil, List.length_append,
      BTree.length_toList l, BTree.length_toList r, pow_succ]
    omega

/-- Reading `t.toList` at `equivFin n x` recovers `t.get x`. -/
theorem BTree.toList_getD {α : Type u} (d : α) :
    ∀ {n : ℕ} (t : BTree α n) (x : BitString n),
      t.toList.getD (BitString.equivFin n x : ℕ) d = t.get x
  | 0, .leaf _, _ => by
    simp [BTree.toList, BTree.toListAux, BTree.get]
  | n + 1, .node l r, x => by
    rw [BTree.toList, BTree.toListAux, BTree.toListAux_eq_append l,
      BTree.toListAux_eq_append r, List.append_nil, BitString.val_equivFin_succ, BTree.get]
    have hlen : l.toList.length = 2 ^ n := BTree.length_toList l
    have hinit : (BitString.equivFin n (Fin.init x) : ℕ) < 2 ^ n :=
      (BitString.equivFin n (Fin.init x)).isLt
    cases hx : x (Fin.last n)
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.toNat_false, zero_mul, add_zero,
        List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left (by omega)]
      simpa [List.getD_eq_getElem?_getD] using BTree.toList_getD d l (Fin.init x)
    · simp only [↓reduceIte, Bool.toNat_true, one_mul, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (by omega), hlen, Nat.add_sub_cancel]
      simpa [List.getD_eq_getElem?_getD] using BTree.toList_getD d r (Fin.init x)

/-- Build the depth-`n` range tree `a, a + 1, ..., a + 2^n - 1` directly with zero list ops. -/
@[expose] def BTree.rangeAux : ∀ (n : ℕ), ℕ → BTree ℕ n
  | 0, a => .leaf a
  | n + 1, a => .node (BTree.rangeAux n a) (BTree.rangeAux n (a + 2 ^ n))

/-- Lookup into `BTree.rangeAux n a` equals `a + equivFin n x`. -/
theorem BTree.rangeAux_get :
    ∀ (n a : ℕ) (x : BitString n),
      (BTree.rangeAux n a).get x = a + (BitString.equivFin n x : ℕ)
  | 0, a, _ => by
    simp [BTree.rangeAux, BTree.get]
  | n + 1, a, x => by
    rw [BTree.rangeAux, BTree.get, BitString.val_equivFin_succ]
    cases hx : x (Fin.last n)
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.toNat_false, zero_mul, add_zero]
      exact BTree.rangeAux_get n a (Fin.init x)
    · simp only [↓reduceIte, Bool.toNat_true, one_mul]
      rw [BTree.rangeAux_get n (a + 2 ^ n) (Fin.init x)]
      omega

end Papers.arxiv_2311_16107
