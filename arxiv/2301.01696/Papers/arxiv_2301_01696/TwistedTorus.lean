module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leslie Ann Goldberg, Marc Roth,
   "Parameterised and Fine-grained Subgraph Counting, modulo $2$", arXiv:2301.01696,
   https://arxiv.org/abs/2301.01696, DOI: https://doi.org/10.1007/s00453-023-01178-0. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_01696.FractureBasis
public import Papers.arxiv_2301_01696.GridFamilies

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.Nat.Log
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Index
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Split Directed Torus Family with Odd Directed Eulerian Trail Count

This module constructs the explicit family `splitTorusGraph m` (`m = 2 ^ r ≥ max 4 (k + 1)`) used
in Section 4.1 (`TreeCaseH2Path`) to prove `⊕W[1]`-hardness of `ParitySub 𝒯` when `𝒯` is a
recursively enumerable class of trees with unbounded `2`-paths:

* `splitTorusGraph m`: on `m^2 + 2` vertices (`0 .. m^2 - 1`, `s* = m^2`, `t* = m^2 + 1`),
  obtained from the `4`-regular directed torus `D_m` (`x → x + 1` and `x → x + m` mod `m^2`) by
  splitting the single arc `0 → 1` into `e_start = (m^2 → 1)` and `e_end = (0 → m^2 + 1)`.
* `splitTorusCert k m`: valid singleton-bag `k × k` grid-minor certificate for `k + 1 ≤ m`,
  polynomial-time computable in unary `(k, m)`.
* `SingleCycle m`: transition systems `σ : ZMod (m * m) → Bool` whose arc-step permutation
  `torusStep m σ` is a single cycle of length `2 * m^2`. By a `2`-group translation action of
  `ZMod (2 ^ (2 * r))` (`odd_card_singleCycle`), `Fintype.card (SingleCycle (2 ^ r))` is **odd**
  for all `r ≥ 2`.
* `torusFracture m hm σ`: injective map from `SingleCycle m` into `2`-block fractures of
  `(splitTorusGraph m).induced`.
-/

public section

namespace Papers.arxiv_2301_01696

open Cslib Cslib.Complexity Turing.MultiTapeTM

/-! ### 1. Power-of-Two Side Length `torusSide` -/

section TorusSide

/-- Smallest power of `2` that is at least `max 4 (k + 1)`. -/
@[expose]
def torusSide (k : ℕ) : ℕ :=
  2 ^ (Nat.clog 2 (max 4 (k + 1)))

theorem four_le_torusSide (k : ℕ) : 4 ≤ torusSide k := by
  have h := Nat.le_pow_clog (by omega : 1 < 2) (max 4 (k + 1))
  exact le_trans (le_max_left 4 (k + 1)) h

theorem succ_le_torusSide (k : ℕ) : k + 1 ≤ torusSide k := by
  have h := Nat.le_pow_clog (by omega : 1 < 2) (max 4 (k + 1))
  exact le_trans (le_max_right 4 (k + 1)) h

theorem two_le_clog_torusSide (k : ℕ) : 2 ≤ Nat.clog 2 (max 4 (k + 1)) := by
  have h4 := four_le_torusSide k
  unfold torusSide at h4
  by_contra hlt
  have hle : Nat.clog 2 (max 4 (k + 1)) ≤ 1 := by omega
  have hpow : 2 ^ Nat.clog 2 (max 4 (k + 1)) ≤ 2 ^ 1 := Nat.pow_le_pow_right (by omega) hle
  omega

/-- Iterative power-of-two doubling helper for computing `torusSide` in polytime. -/
private def doubleUntil (bound : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | steps + 1, acc => if bound ≤ acc then acc else doubleUntil bound steps (2 * acc)

private theorem doubleUntil_eq_two_pow (bound : ℕ) :
    ∀ (steps r : ℕ), bound ≤ 2 ^ (r + steps) → (∀ j < r, 2 ^ j < bound) →
      doubleUntil bound steps (2 ^ r) = 2 ^ (Nat.clog 2 bound) := by
  intro steps
  induction steps with
  | zero =>
    intro r hle hlt
    simp only [doubleUntil, add_zero] at hle ⊢
    have hge : Nat.clog 2 bound ≤ r := (Nat.clog_le_iff_le_pow (by omega)).mpr hle
    have hle' : r ≤ Nat.clog 2 bound := by
      by_contra h
      have h1 := hlt (Nat.clog 2 bound) (by omega)
      have h2 := Nat.le_pow_clog (by omega : 1 < 2) bound
      omega
    rw [le_antisymm hle' hge]
  | succ steps ih =>
    intro r hle hlt
    simp only [doubleUntil]
    split_ifs with hcond
    · have hge : Nat.clog 2 bound ≤ r := (Nat.clog_le_iff_le_pow (by omega)).mpr hcond
      have hle' : r ≤ Nat.clog 2 bound := by
        by_contra h
        have h1 := hlt (Nat.clog 2 bound) (by omega)
        have h2 := Nat.le_pow_clog (by omega : 1 < 2) bound
        omega
      rw [le_antisymm hle' hge]
    · have h2 : 2 * 2 ^ r = 2 ^ (r + 1) := by rw [pow_succ']
      rw [h2]
      refine ih (r + 1) (by convert hle using 2; omega) fun j hj => ?_
      by_cases hjr : j < r
      · exact hlt j hjr
      · have hjeq : j = r := by omega
        subst hjeq; omega

private theorem torusSide_eq_doubleUntil (k : ℕ) :
    torusSide k = doubleUntil (max 4 (k + 1)) (max 4 (k + 1)) 1 := by
  have hle : max 4 (k + 1) ≤ 2 ^ (0 + max 4 (k + 1)) := by
    rw [zero_add]
    exact le_of_lt (Nat.lt_two_pow_self)
  have h := doubleUntil_eq_two_pow (max 4 (k + 1)) (max 4 (k + 1)) 0 hle (fun _ hj => by omega)
  simpa [torusSide] using h.symm

theorem torusSide_le (k : ℕ) : torusSide k ≤ 2 * max 4 (k + 1) := by
  have hpos : 0 < Nat.clog 2 (max 4 (k + 1)) := by
    have := two_le_clog_torusSide k; omega
  have hlt : 2 ^ (Nat.clog 2 (max 4 (k + 1)) - 1) < max 4 (k + 1) := by
    by_contra h
    push Not at h
    have hle := (Nat.clog_le_iff_le_pow (by omega)).mpr h
    omega
  have hpow : 2 ^ Nat.clog 2 (max 4 (k + 1)) = 2 * 2 ^ (Nat.clog 2 (max 4 (k + 1)) - 1) := by
    conv_lhs => rw [show Nat.clog 2 (max 4 (k + 1)) = (Nat.clog 2 (max 4 (k + 1)) - 1) + 1
      by omega]
    rw [pow_succ']
  unfold torusSide; omega

theorem computableInPolyTime_torusSide :
    ComputableInPolyTime torusSide encUnary encUnary := by
  have hbound : ComputableInPolyTime (fun k : ℕ => max 4 (k + 1)) encUnary encUnary := by
    have hk1 := ComputableInPolyTime.unary_add' ComputableInPolyTime.id'
      (ComputableInPolyTime.const 1)
    have hlt := ComputableInPolyTime.binary_lt'
      (ComputableInPolyTime.unary_to_binary.comp hk1) (ComputableInPolyTime.const 4)
    refine ComputableInPolyTime.of_enc_eq
      (ComputableInPolyTime.ite hlt (ComputableInPolyTime.const 4) hk1) fun k => ?_
    congr 1; by_cases h : k + 1 < 4 <;> simp [h] <;> omega
  have hstep : ComputableInPolyTime
      (fun p : ℕ × ℕ => if p.2 ≤ p.1 then p.1 else 2 * p.1)
      (encPair encUnary encUnary) encUnary := by
    have hacc := ComputableInPolyTime.fst encUnary encUnary
    have hb := ComputableInPolyTime.snd encUnary encUnary
    have hlt := ComputableInPolyTime.binary_lt'
      (ComputableInPolyTime.unary_to_binary.comp hacc)
      (ComputableInPolyTime.unary_to_binary.comp hb)
    have hdbl := ComputableInPolyTime.unary_add' hacc hacc
    refine ComputableInPolyTime.of_enc_eq
      (ComputableInPolyTime.ite hlt hdbl hacc) fun p => ?_
    congr 1; dsimp only [Function.comp_apply]
    by_cases h : p.1 < p.2
    · have hnot : ¬(p.2 ≤ p.1) := by omega
      simp only [h, decide_true, ↓reduceIte, hnot]; omega
    · have hle : p.2 ≤ p.1 := by omega
      simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, hle]
  have hfold : ComputableInPolyTime
      (fun b : ℕ => (List.replicate b b).foldl
        (fun acc bd => if bd ≤ acc then acc else 2 * acc) 1)
      encUnary encUnary := by
    have hlist : ComputableInPolyTime (fun b : ℕ => List.replicate b b)
        encUnary (encList encUnary) :=
      (ComputableInPolyTime.mapWithInput ComputableInPolyTime.range
        (ComputableInPolyTime.fst encUnary encUnary)).of_enc_eq fun b => by
          congr 1; rw [List.map_const', List.length_range]
    refine ComputableInPolyTime.foldl' (encA := encUnary) (encL := encList encUnary)
      (encB := encUnary) hlist (ComputableInPolyTime.const 1) hstep
      (B := fun b => 2 * b + 1)
      (PolyBounded.of_forall_le 2 1 fun b => by
        change 2 * b + 1 ≤ 2 * (List.replicate b true).length ^ 1 + 2
        rw [List.length_replicate, pow_one]; omega)
      fun b i _ => ?_
    have hle : ∀ (l : List ℕ) (acc : ℕ), (∀ x ∈ l, x = b) → acc ≤ 2 * b + 1 →
        l.foldl (fun a bd => if bd ≤ a then a else 2 * a) acc ≤ 2 * b + 1 := by
      intro l
      induction l with
      | nil => intro acc _ h; exact h
      | cons x xs ih =>
        intro acc hl hacc
        have hxb : x = b := hl x (List.mem_cons_self ..)
        simp only [List.foldl_cons, hxb]
        refine ih _ (fun y hy => hl y (List.mem_cons_of_mem x hy)) ?_
        split_ifs with h <;> omega
    change (List.replicate (((List.replicate b b).take i).foldl
      (fun a bd => if bd ≤ a then a else 2 * a) 1) true).length ≤ 2 * b + 1
    rw [List.length_replicate]
    refine hle ((List.replicate b b).take i) 1 (fun x hx => ?_) (by omega)
    exact List.eq_of_mem_replicate (List.mem_of_mem_take hx)
  have heq : ∀ b s acc,
      (List.replicate s b).foldl (fun a bd => if bd ≤ a then a else 2 * a) acc =
      doubleUntil b s acc := by
    intro b s
    induction s with
    | zero => intro acc; rfl
    | succ s ih =>
      intro acc
      simp only [List.replicate_succ, List.foldl_cons, doubleUntil]
      split_ifs with h
      · clear ih
        induction s with
        | zero => rfl
        | succ s ihs =>
          simp only [List.replicate_succ, List.foldl_cons, h, ↓reduceIte, ihs]
      · exact ih (2 * acc)
  exact (hfold.comp hbound).of_enc_eq fun k => by
    congr 1; dsimp only [Function.comp_apply]; rw [torusSide_eq_doubleUntil, heq]

end TorusSide

/-! ### 2. Directed Torus Transition Systems and `2`-Group Oddness -/

section OddEulerian

/-- A permutation `π` of a nonempty finite type is a single cycle if every element reaches every
other element by iterating `π`. -/
@[expose]
def IsSingleCycle {α : Type*} (π : Equiv.Perm α) : Prop :=
  ∀ a b : α, ∃ n : ℕ, (π^[n]) a = b

/-- Arc-step permutation `π_σ` on `ZMod (m * m) × Bool` induced by transition choices
`σ : ZMod (m * m) → Bool` (`false` = straight, `true` = turn). -/
@[expose]
def torusStep (m : ℕ) (σ : ZMod (m * m) → Bool) : Equiv.Perm (ZMod (m * m) × Bool) where
  toFun p :=
    let y := p.1 + if p.2 then (m : ZMod (m * m)) else 1
    (y, xor p.2 (σ y))
  invFun q :=
    let b := xor q.2 (σ q.1)
    (q.1 - if b then (m : ZMod (m * m)) else 1, b)
  left_inv p := by
    dsimp only
    have hx : xor (xor p.2 (σ (p.1 + if p.2 then (m : ZMod (m * m)) else 1)))
        (σ (p.1 + if p.2 then (m : ZMod (m * m)) else 1)) = p.2 := by
      cases p.2 <;> cases σ (p.1 + if p.2 then (m : ZMod (m * m)) else 1) <;> simp
    ext
    · dsimp only; rw [hx]; ring
    · exact hx
  right_inv q := by
    dsimp only
    have hy : q.1 - (if xor q.2 (σ q.1) then (m : ZMod (m * m)) else 1) +
        (if xor q.2 (σ q.1) then (m : ZMod (m * m)) else 1) = q.1 := by ring
    ext
    · exact hy
    · dsimp only; rw [hy]
      cases q.2 <;> cases σ q.1 <;> simp

theorem torusStep_apply (m : ℕ) (σ : ZMod (m * m) → Bool) (p : ZMod (m * m) × Bool) :
    torusStep m σ p =
      (let y := p.1 + if p.2 then (m : ZMod (m * m)) else 1
       (y, xor p.2 (σ y))) := rfl

/-- Single-cycle transition systems on the `m × m` directed torus `D_m`. -/
@[expose]
def SingleCycle (m : ℕ) : Type :=
  {σ : ZMod (m * m) → Bool // IsSingleCycle (torusStep m σ)}

noncomputable instance instFintypeSingleCycle (m : ℕ) [NeZero (m * m)] :
    Fintype (SingleCycle m) := by
  classical exact Subtype.fintype _

/-- General `2`-group fixed-point parity lemma: if a group of order `2^e` acts on a finite set `α`,
then `card α` and `card {a // ∀ g, g • a = a}` have the same parity. -/
private theorem odd_card_iff_odd_fixedPoints {G α : Type*} [Group G] [Fintype G] [Fintype α]
    [MulAction G α] {e : ℕ} (hG : Fintype.card G = 2 ^ e) :
    Odd (Fintype.card α) ↔ Odd (Nat.card {a : α // ∀ g : G, g • a = a}) := by
  classical
  rw [Nat.card_eq_fintype_card]
  let s := MulAction.orbitRel G α
  have hpart : Fintype.card α =
      ∑ o : Quotient s, Fintype.card {a : α // Quotient.mk s a = o} := by
    let eSum : α ≃ Σ o : Quotient s, {a : α // Quotient.mk s a = o} :=
      { toFun := fun a => ⟨Quotient.mk s a, ⟨a, rfl⟩⟩
        invFun := fun p => p.2.1
        left_inv := fun _ => rfl
        right_inv := fun ⟨o, ⟨a, ha⟩⟩ => by subst ha; rfl }
    rw [Fintype.card_congr eSum, Fintype.card_sigma]
  have hfix : Fintype.card {a : α // ∀ g : G, g • a = a} =
      ∑ o : Quotient s, if Fintype.card {a : α // Quotient.mk s a = o} = 1 then 1 else 0 := by
    let fixO := {o : Quotient s // Fintype.card {a : α // Quotient.mk s a = o} = 1}
    have hsum : (∑ o : Quotient s,
        if Fintype.card {a : α // Quotient.mk s a = o} = 1 then 1 else 0) =
        Fintype.card fixO := by
      rw [Fintype.card_subtype, Finset.card_filter]
    rw [hsum]
    refine Fintype.card_congr
      { toFun := fun ⟨a, ha⟩ => ⟨Quotient.mk s a, by
          have h1 : ∀ b : {x : α // Quotient.mk s x = Quotient.mk s a}, b = ⟨a, rfl⟩ := by
            rintro ⟨b, hb⟩
            apply Subtype.ext
            have hrel : s.r b a := Quotient.exact hb
            rcases hrel with ⟨g, rfl⟩
            exact ha g
          exact Fintype.card_eq_one_iff.mpr ⟨⟨a, rfl⟩, h1⟩⟩
        invFun := fun ⟨o, ho⟩ =>
          let x := (Fintype.card_eq_one_iff.mp ho).choose
          ⟨x.1, fun g => by
            have huniq := (Fintype.card_eq_one_iff.mp ho).choose_spec
            have hmem : Quotient.mk s (g • x.1) = o :=
              (Quotient.sound (s := s) ⟨g, rfl⟩).trans x.2
            exact congrArg Subtype.val (huniq ⟨g • x.1, hmem⟩)⟩
        left_inv := fun ⟨a, ha⟩ => by
          apply Subtype.ext
          set o := Quotient.mk s a
          have ho : Fintype.card {x : α // Quotient.mk s x = o} = 1 := by
            have h1 : ∀ b : {x : α // Quotient.mk s x = o}, b = ⟨a, rfl⟩ := by
              rintro ⟨b, hb⟩; apply Subtype.ext
              rcases Quotient.exact hb with ⟨g, rfl⟩; exact ha g
            exact Fintype.card_eq_one_iff.mpr ⟨⟨a, rfl⟩, h1⟩
          have huniq := (Fintype.card_eq_one_iff.mp ho).choose_spec
          exact (congrArg Subtype.val (huniq ⟨a, rfl⟩)).symm
        right_inv := fun ⟨o, ho⟩ => by
          apply Subtype.ext
          exact (Fintype.card_eq_one_iff.mp ho).choose.2 }
  have hdvd : ∀ o : Quotient s, Fintype.card {a : α // Quotient.mk s a = o} ∣ 2 ^ e := by
    intro o
    refine Quotient.inductionOn o fun a => ?_
    have heq : Fintype.card {x : α // Quotient.mk s x = Quotient.mk s a} =
        Fintype.card (MulAction.orbit G a) := by
      refine Fintype.card_congr
        { toFun := fun ⟨x, hx⟩ => ⟨x, Quotient.exact hx⟩
          invFun := fun ⟨x, hx⟩ => ⟨x, Quotient.sound hx⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [heq, Fintype.card_congr (MulAction.orbitEquivQuotientStabilizer G a), ← hG,
      ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    exact Subgroup.card_quotient_dvd_card (MulAction.stabilizer G a)
  rw [hpart, hfix]
  have hmod : ∀ o : Quotient s,
      Fintype.card {a : α // Quotient.mk s a = o} % 2 =
      (if Fintype.card {a : α // Quotient.mk s a = o} = 1 then 1 else 0) % 2 := by
    intro o
    have hd := hdvd o
    rcases (Nat.dvd_prime_pow Nat.prime_two).mp hd with ⟨k, _, hk⟩
    rw [hk]
    cases k with
    | zero => simp
    | succ k =>
      have hne : 2 ^ (k + 1) ≠ 1 := by
        have := Nat.one_le_two_pow (n := k); rw [pow_succ']; omega
      have hmod2 : 2 ^ (k + 1) % 2 = 0 := by rw [pow_succ', Nat.mul_mod_right]
      rw [hmod2]
      simp only [hne, ↓reduceIte, Nat.zero_mod]
  have hsum_mod : (∑ o : Quotient s, Fintype.card {a : α // Quotient.mk s a = o}) % 2 =
      (∑ o : Quotient s,
        if Fintype.card {a : α // Quotient.mk s a = o} = 1 then 1 else 0) % 2 := by
    conv_lhs => rw [Finset.sum_nat_mod]
    conv_rhs => rw [Finset.sum_nat_mod]
    congr 1
    exact Finset.sum_congr rfl fun o _ => hmod o
  rw [Nat.odd_iff, Nat.odd_iff, hsum_mod]

private theorem torusStep_translate_iterate (m : ℕ) (σ : ZMod (m * m) → Bool)
    (g : ZMod (m * m)) (n : ℕ) (p : ZMod (m * m) × Bool) :
    ((torusStep m (fun y => σ (y - g)))^[n]) (p.1 + g, p.2) =
      (((torusStep m σ)^[n] p).1 + g, ((torusStep m σ)^[n] p).2) := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply]
    have h1 : torusStep m (fun y => σ (y - g)) (p.1 + g, p.2) =
        ((torusStep m σ p).1 + g, (torusStep m σ p).2) := by
      simp only [torusStep, Equiv.coe_fn_mk]
      have hadd : p.1 + g + (if p.2 then (m : ZMod (m * m)) else 1) =
          (p.1 + if p.2 then (m : ZMod (m * m)) else 1) + g := by ring
      rw [hadd, add_sub_cancel_right]
    rw [h1, ih (torusStep m σ p)]

private theorem isSingleCycle_translate {m : ℕ} {σ : ZMod (m * m) → Bool}
    (hσ : IsSingleCycle (torusStep m σ)) (g : ZMod (m * m)) :
    IsSingleCycle (torusStep m (fun y => σ (y - g))) := by
  intro a b
  obtain ⟨n, hn⟩ := hσ (a.1 - g, a.2) (b.1 - g, b.2)
  refine ⟨n, ?_⟩
  have h := torusStep_translate_iterate m σ g n (a.1 - g, a.2)
  rw [sub_add_cancel, hn, sub_add_cancel] at h
  exact h

private theorem not_isSingleCycle_false (m : ℕ) :
    ¬IsSingleCycle (torusStep m (fun _ => false)) := by
  intro h
  obtain ⟨n, hn⟩ := h (0, false) (0, true)
  have hfalse : ∀ k (x : ZMod (m * m)),
      ((torusStep m (fun _ => false))^[k] (x, false)).2 = false := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro x
      simp only [Function.iterate_succ_apply]
      have h1 : torusStep m (fun _ => false) (x, false) = (x + 1, false) := rfl
      rw [h1]; exact ih (x + 1)
  have h0 := hfalse n 0
  rw [hn] at h0
  exact Bool.noConfusion h0

private theorem nat_coprime_succ_sq {m : ℕ} (hm : 1 ≤ m) : Nat.Coprime (m + 1) (m * m) := by
  rw [Nat.coprime_iff_gcd_eq_one]
  set d := Nat.gcd (m + 1) (m * m)
  have hd1 : d ∣ m + 1 := Nat.gcd_dvd_left _ _
  have hd2 : d ∣ m * m := Nat.gcd_dvd_right _ _
  have hd3 : d ∣ (m + 1) * (m - 1) := dvd_mul_of_dvd_left hd1 (m - 1)
  have heq : (m + 1) * (m - 1) + 1 = m * m := by
    zify [hm]; ring
  have hd4 : d ∣ 1 := (Nat.dvd_add_right hd3).mp (heq ▸ hd2)
  exact Nat.eq_one_of_dvd_one hd4

private theorem isSingleCycle_true {m : ℕ} (hm : 1 ≤ m) :
    IsSingleCycle (torusStep m (fun _ => true)) := by
  have : NeZero (m * m) := ⟨by positivity⟩
  have hstep2 : ∀ (k : ℕ) (x : ZMod (m * m)),
      ((torusStep m (fun _ => true))^[2 * k]) (x, false) =
        (x + (k : ZMod (m * m)) * ((m : ZMod (m * m)) + 1), false) := by
    intro k
    induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      rw [show 2 * (k + 1) = 2 * k + 2 by omega, Function.iterate_add_apply]
      have h2 : ((torusStep m (fun _ => true))^[2]) (x, false) =
          (x + ((m : ZMod (m * m)) + 1), false) := by
        simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, torusStep,
          Equiv.coe_fn_mk, Bool.false_eq_true, ↓reduceIte, Bool.xor_true, Bool.not_false,
          Bool.not_true]
        ext <;> [ring; rfl]
      rw [h2, ih]
      ext
      · push_cast; ring
      · rfl
  have hreach_from_false : ∀ (x : ZMod (m * m)) (b : ZMod (m * m) × Bool),
      ∃ n : ℕ, ((torusStep m (fun _ => true))^[n]) (x, false) = b := by
    intro x ⟨y, bt⟩
    have hcop : Nat.Coprime (m + 1) (m * m) := nat_coprime_succ_sq hm
    have hunit : IsUnit ((m + 1 : ℕ) : ZMod (m * m)) := (ZMod.isUnit_iff_coprime _ _).mpr hcop
    obtain ⟨u, hu⟩ := hunit
    have hu_eq : (u : ZMod (m * m)) = (m : ZMod (m * m)) + 1 := by
      rw [hu]; push_cast; rfl
    cases bt with
    | false =>
      set c : ZMod (m * m) := (y - x) * (u⁻¹ : (ZMod (m * m))ˣ)
      refine ⟨2 * c.val, ?_⟩
      rw [hstep2, ZMod.natCast_zmod_val, ← hu_eq]
      ext
      · dsimp only [c]; rw [mul_assoc, Units.inv_mul, mul_one, add_sub_cancel]
      · rfl
    | true =>
      set c : ZMod (m * m) := (y - 1 - x) * (u⁻¹ : (ZMod (m * m))ˣ)
      refine ⟨2 * c.val + 1, ?_⟩
      rw [Function.iterate_succ_apply', hstep2, ZMod.natCast_zmod_val, ← hu_eq]
      have hx : x + c * (u : ZMod (m * m)) = y - 1 := by
        dsimp only [c]; rw [mul_assoc, Units.inv_mul, mul_one, add_sub_cancel]
      rw [hx]
      simp only [torusStep, Equiv.coe_fn_mk, Bool.false_eq_true, ↓reduceIte, Bool.xor_true,
        Bool.not_false]
      ext <;> [ring; rfl]
  intro ⟨x, bx⟩ b
  cases bx with
  | false => exact hreach_from_false x b
  | true =>
    obtain ⟨n, hn⟩ := hreach_from_false (x + (m : ZMod (m * m))) b
    refine ⟨n + 1, ?_⟩
    rw [Function.iterate_succ_apply]
    have h1 : torusStep m (fun _ => true) (x, true) = (x + (m : ZMod (m * m)), false) := by
      simp [torusStep]
    rw [h1, hn]

/-- **2-Group Oddness Theorem**: for every `r ≥ 2`, the number of single-cycle transition systems
on the `(2^r) × (2^r)` directed torus `D_{2^r}` is **odd**. -/
theorem odd_card_singleCycle {r : ℕ} (hr : 2 ≤ r) :
    have : NeZero (2 ^ r * 2 ^ r) := ⟨by positivity⟩
    Odd (Fintype.card (SingleCycle (2 ^ r))) := by
  classical
  set m := 2 ^ r
  have hm : 4 ≤ m := by
    have : 2 ^ 2 ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) hr
    omega
  have : NeZero (m * m) := ⟨by positivity⟩
  let _ : MulAction (Multiplicative (ZMod (m * m))) (SingleCycle m) :=
    { smul := fun g σ =>
        ⟨fun y => σ.1 (y - Multiplicative.toAdd g),
         isSingleCycle_translate σ.2 (Multiplicative.toAdd g)⟩
      one_smul := fun σ => Subtype.ext (funext fun y => by
        change σ.1 (y - 0) = σ.1 y; rw [sub_zero])
      mul_smul := fun g h σ => Subtype.ext (funext fun y => by
        change σ.1 (y - (Multiplicative.toAdd g + Multiplicative.toAdd h)) =
          σ.1 ((y - Multiplicative.toAdd g) - Multiplicative.toAdd h)
        rw [sub_sub]) }
  have hcardG : Fintype.card (Multiplicative (ZMod (m * m))) = 2 ^ (2 * r) := by
    rw [Fintype.card_congr Multiplicative.toAdd, ZMod.card]
    change 2 ^ r * 2 ^ r = 2 ^ (2 * r)
    rw [← pow_add, two_mul]
  rw [odd_card_iff_odd_fixedPoints (G := Multiplicative (ZMod (m * m))) hcardG,
    Nat.card_eq_fintype_card]
  have hcard1 : Fintype.card {σ : SingleCycle m //
      ∀ g : Multiplicative (ZMod (m * m)), g • σ = σ} = 1 := by
    refine Fintype.card_eq_one_iff.mpr
      ⟨⟨⟨fun _ => true, isSingleCycle_true (by omega)⟩, fun _ => rfl⟩, ?_⟩
    rintro ⟨⟨σ, hσ⟩, hfix⟩
    apply Subtype.ext; apply Subtype.ext; funext y
    have hconst : ∀ z : ZMod (m * m), σ z = σ 0 := fun z => by
      have h := congrFun (congrArg Subtype.val (hfix (Multiplicative.ofAdd z))) z
      change σ (z - z) = σ z at h
      rw [sub_self] at h
      exact h.symm
    cases h0 : σ 0 with
    | false =>
      have hfun : σ = fun _ => false := funext fun z => (hconst z).trans h0
      exact absurd (hfun ▸ hσ) (not_isSingleCycle_false m)
    | true =>
      exact (hconst y).trans h0
  rw [hcard1]; exact odd_one

end OddEulerian

/-! ### 3. Split Torus Graph `splitTorusGraph m` and Grid-Minor Certificate -/

section SplitTorusGraph

/-- The `2 * m^2 + 1` directed arcs of `splitTorusGraph m`:
- index `0`: `(m^2, 1)` (`e_start`)
- index `1`: `(0, m^2 + 1)` (`e_end`)
- indices `2 .. m^2`: `(x, (x + 1) % m^2)` for `1 ≤ x < m^2`
- indices `m^2 + 1 .. 2 * m^2`: `(x, (x + m) % m^2)` for `0 ≤ x < m^2`. -/
@[expose]
def splitTorusArcs (m : ℕ) : List (ℕ × ℕ) :=
  let N := m * m
  [(N, 1), (0, N + 1)] ++
    ((List.range (N - 1)).map fun i => (i + 1, (i + 2) % N)) ++
    ((List.range N).map fun x => (x, (x + m) % N))

/-- The split directed torus `Q''_m` on `m^2 + 2` vertices (`0 .. m^2 - 1`, `s* = m^2`,
`t* = m^2 + 1`). -/
@[expose]
def splitTorusGraph (m : ℕ) : Graph :=
  ⟨List.range (m * m + 2), splitTorusArcs m⟩

theorem splitTorusGraph_def (m : ℕ) :
    splitTorusGraph m = (⟨List.range (m * m + 2), splitTorusArcs m⟩) := rfl

/-- Singleton-bag `k × k` grid-minor certificate inside `splitTorusGraph m` (`k + 1 ≤ m`),
mapping `(i, j)` to `(i + 1) * m + (j + 1)` (completely avoiding `0, 1, m^2, m^2 + 1`). -/
@[expose]
def splitTorusCert (k m : ℕ) : GridMinorCert :=
  ⟨splitTorusGraph m, k,
    (List.range k).flatMap fun i =>
      (List.range k).map fun j => ((i + 1) * m + (j + 1), (i, j))⟩

theorem splitTorusArcs_length {m : ℕ} (hm : 1 ≤ m) :
    (splitTorusArcs m).length = 2 * (m * m) + 1 := by
  have h1 : 1 ≤ m * m := Nat.mul_le_mul hm hm
  simp only [splitTorusArcs, List.length_append, List.length_cons, List.length_nil,
    List.length_map, List.length_range]
  omega

theorem mem_splitTorusArcs_iff {m : ℕ} (hm : 1 ≤ m) (u v : ℕ) :
    (u, v) ∈ splitTorusArcs m ↔
      (u = m * m ∧ v = 1) ∨
      (u = 0 ∧ v = m * m + 1) ∨
      (1 ≤ u ∧ u < m * m ∧ v = (u + 1) % (m * m)) ∨
      (u < m * m ∧ v = (u + m) % (m * m)) := by
  have h1 : 1 ≤ m * m := Nat.mul_le_mul hm hm
  simp only [splitTorusArcs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro (((h | h) | ⟨i, hi, rfl, rfl⟩) | ⟨x, hx, rfl, rfl⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by rw [show i + 1 + 1 = i + 2 by omega]⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hx, rfl⟩))
  · rintro (h | h | ⟨hu1, huN, rfl⟩ | ⟨huN, rfl⟩)
    · exact Or.inl (Or.inl (Or.inl h))
    · exact Or.inl (Or.inl (Or.inr h))
    · refine Or.inl (Or.inr ⟨u - 1, by omega, by omega, ?_⟩)
      congr 1; omega
    · exact Or.inr ⟨u, huN, rfl, rfl⟩

/-- No two arcs of `splitTorusArcs m` (`m ≥ 4`) are self-loops or anti-parallel. -/
theorem splitTorusArcs_irrefl {m : ℕ} (hm : 4 ≤ m) {u v : ℕ}
    (h : (u, v) ∈ splitTorusArcs m) : u ≠ v := by
  have hN : 16 ≤ m * m := by nlinarith
  have hm_lt : m < m * m := by nlinarith
  rw [mem_splitTorusArcs_iff (by omega)] at h
  intro heq; subst heq
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨hu1, huN, hv⟩ | ⟨huN, hv⟩
  · omega
  · omega
  · by_cases hlt : u + 1 < m * m
    · rw [Nat.mod_eq_of_lt hlt] at hv; omega
    · have : u + 1 = m * m := by omega
      rw [this, Nat.mod_self] at hv; omega
  · by_cases hlt : u + m < m * m
    · rw [Nat.mod_eq_of_lt hlt] at hv; omega
    · have hmod : (u + m) % (m * m) = u + m - m * m := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hmod] at hv; omega

theorem splitTorusArcs_asymm {m : ℕ} (hm : 4 ≤ m) {u v : ℕ}
    (h1 : (u, v) ∈ splitTorusArcs m) (h2 : (v, u) ∈ splitTorusArcs m) : False := by
  have hN : 16 ≤ m * m := by nlinarith
  have : NeZero (m * m) := ⟨by omega⟩
  rw [mem_splitTorusArcs_iff (by omega)] at h1 h2
  have hmod_add : ∀ a b : ℕ, a < m * m → b < m * m →
      (a + b) % (m * m) = a → b = 0 := fun a b ha hb h => by
    have hZ : ((a + b : ℕ) : ZMod (m * m)) = (a : ZMod (m * m)) := by
      rw [← ZMod.natCast_mod, h]
    have hbZ : (b : ZMod (m * m)) = 0 := by
      push_cast at hZ; exact add_left_cancel (hZ.trans (add_zero _).symm)
    have hbdvd : m * m ∣ b := (ZMod.natCast_eq_zero_iff b (m * m)).mp hbZ
    exact Nat.eq_zero_of_dvd_of_lt hbdvd hb
  have hmod_step : ∀ a s t : ℕ, a < m * m → s + t < m * m → 0 < s + t →
      ((a + s) % (m * m) + t) % (m * m) ≠ a := fun a s t ha hst hpos h => by
    rw [Nat.mod_add_mod, add_assoc] at h
    exact absurd (hmod_add a (s + t) ha hst h) (by omega)
  rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hu1, huN, rfl⟩ | ⟨huN, rfl⟩
  · rcases h2 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, h⟩ | ⟨_, h⟩
    · omega
    · omega
    · have := Nat.mod_lt (1 + 1) (by omega : 0 < m * m); omega
    · have := Nat.mod_lt (1 + m) (by omega : 0 < m * m); omega
  · rcases h2 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h, _⟩ | ⟨h, _⟩ <;> omega
  · rcases h2 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, heq⟩ | ⟨_, heq⟩
    · have := Nat.mod_lt (u + 1) (by omega : 0 < m * m); omega
    · omega
    · exact hmod_step u 1 1 huN (by omega) (by omega) heq.symm
    · exact hmod_step u 1 m huN (by nlinarith) (by omega) heq.symm
  · rcases h2 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, heq⟩ | ⟨_, heq⟩
    · have := Nat.mod_lt (u + m) (by omega : 0 < m * m); omega
    · omega
    · exact hmod_step u m 1 huN (by nlinarith) (by omega) heq.symm
    · exact hmod_step u m m huN (by nlinarith) (by omega) heq.symm

theorem splitTorusArcs_nodup {m : ℕ} (hm : 4 ≤ m) : (splitTorusArcs m).Nodup := by
  have hN : 16 ≤ m * m := by nlinarith
  unfold splitTorusArcs
  rw [List.nodup_append, List.nodup_append]
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · simp; omega
  · exact (List.nodup_range (n := m * m - 1)).map fun i j h => by
      have := (Prod.mk.inj h).1; omega
  · intro ⟨u, v⟩ h1 ⟨u', v'⟩ h2 heq
    rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h1
    simp only [List.mem_map, List.mem_range, Prod.mk.injEq] at h2
    rcases h2 with ⟨i, hi, rfl, rfl⟩
    rcases h1 with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  · exact (List.nodup_range (n := m * m)).map fun x y h => (Prod.mk.inj h).1
  · intro ⟨u, v⟩ h1 ⟨u', v'⟩ h2 heq
    rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
      List.mem_range, Prod.mk.injEq] at h1 h2
    rcases h2 with ⟨x, hx, rfl, rfl⟩
    rcases h1 with (⟨h, _⟩ | ⟨h, _⟩) | ⟨i, hi, hu, hv⟩
    · omega
    · have := Nat.mod_lt (x + m) (by omega : 0 < m * m); omega
    · subst hu
      have hne : (i + 2) % (m * m) ≠ (i + 1 + m) % (m * m) := by
        intro heq
        have : NeZero (m * m) := ⟨by omega⟩
        have hZ : ((i + 2 : ℕ) : ZMod (m * m)) = ((i + 1 + m : ℕ) : ZMod (m * m)) := by
          rw [← ZMod.natCast_mod (i + 2) (m * m), ← ZMod.natCast_mod (i + 1 + m) (m * m), heq]
        have hm1 : ((m - 1 : ℕ) : ZMod (m * m)) = 0 := by
          have : ((i + 2 + (m - 1) : ℕ) : ZMod (m * m)) = ((i + 2 : ℕ) : ZMod (m * m)) := by
            rw [show i + 2 + (m - 1) = i + 1 + m by omega]; exact hZ.symm
          rw [Nat.cast_add] at this
          exact add_left_cancel (this.trans (add_zero _).symm)
        have hdvd : m * m ∣ m - 1 := (ZMod.natCast_eq_zero_iff (m - 1) (m * m)).mp hm1
        have hle := Nat.le_of_dvd (by omega) hdvd
        have : m * m ≤ m := by omega
        nlinarith
      exact hne hv

theorem splitTorusGraph_adj_iff {m : ℕ} (hm : 4 ≤ m)
    (u v : {w // w ∈ (splitTorusGraph m).vertices}) :
    (splitTorusGraph m).induced.Adj u v ↔
      (u.1, v.1) ∈ splitTorusArcs m ∨ (v.1, u.1) ∈ splitTorusArcs m := by
  constructor
  · intro h; exact h.2
  · intro h
    refine ⟨?_, h⟩
    intro heq
    have huv : u.1 = v.1 := heq
    rcases h with h | h
    · exact splitTorusArcs_irrefl hm h huv
    · exact splitTorusArcs_irrefl hm h huv.symm

theorem splitTorusGraph_noIsolated {m : ℕ} (hm : 4 ≤ m) :
    NoIsolated (splitTorusGraph m).induced := by
  have hN : 16 ≤ m * m := by nlinarith
  intro ⟨v, hv⟩
  simp only [splitTorusGraph, List.mem_range] at hv
  by_cases hlt : v < m * m
  · refine ⟨⟨(v + m) % (m * m), by
      simp only [splitTorusGraph, List.mem_range]
      exact lt_trans (Nat.mod_lt _ (by omega)) (by omega)⟩, ?_⟩
    rw [splitTorusGraph_adj_iff hm]
    left
    exact (mem_splitTorusArcs_iff (by omega) _ _).mpr (Or.inr (Or.inr (Or.inr ⟨hlt, rfl⟩)))
  · by_cases hvN : v = m * m
    · subst hvN
      refine ⟨⟨1, by simp only [splitTorusGraph, List.mem_range]; omega⟩, ?_⟩
      rw [splitTorusGraph_adj_iff hm]
      left
      exact (mem_splitTorusArcs_iff (by omega) _ _).mpr (Or.inl ⟨rfl, rfl⟩)
    · have hvN1 : v = m * m + 1 := by omega
      subst hvN1
      refine ⟨⟨0, by simp only [splitTorusGraph, List.mem_range]; omega⟩, ?_⟩
      rw [splitTorusGraph_adj_iff hm]
      right
      exact (mem_splitTorusArcs_iff (by omega) _ _).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))

theorem splitTorusCert_valid {k m : ℕ} (hk : 2 ≤ k) (hm : 4 ≤ m) (hkm : k + 1 ≤ m) :
    (splitTorusCert k m).IsValid := by
  refine ⟨hk, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (((List.range k).flatMap fun i =>
      (List.range k).map fun j => ((i + 1) * m + (j + 1), (i, j))).map Prod.fst).Nodup
    rw [List.map_flatMap]
    simp only [List.map_map, Function.comp_def]
    rw [List.nodup_flatMap]
    refine ⟨fun i _ => (List.nodup_range (n := k)).map fun j₁ j₂ heq => by omega, ?_⟩
    exact (List.nodup_range (n := k)).imp fun {i₁ i₂} hne => by
      intro x hx₁ hx₂
      rw [List.mem_map] at hx₁ hx₂
      rcases hx₁ with ⟨j₁, hj₁, rfl⟩
      rcases hx₂ with ⟨j₂, hj₂, heq⟩
      rw [List.mem_range] at hj₁ hj₂
      have hp := pair_coord_inj (k := m) (by omega) (by omega) heq
      omega
  · intro e he
    simp only [splitTorusCert, List.mem_flatMap, List.mem_map, List.mem_range] at he
    rcases he with ⟨i, hi, j, hj, rfl⟩
    refine ⟨?_, hi, hj⟩
    simp only [splitTorusCert, splitTorusGraph, List.mem_range]
    have hlt := pair_coord_lt_sq (k := m) (i := i + 1) (j := j + 1) (by omega) (by omega)
    omega
  · intro i j hi hj
    change i < k at hi; change j < k at hj
    refine ⟨(i + 1) * m + (j + 1), ?_⟩
    simp only [splitTorusCert, List.mem_flatMap, List.mem_map, List.mem_range]
    exact ⟨i, hi, j, hj, rfl⟩
  · intro i j q₁ q₂ h₁ h₂ _ _
    simp only [splitTorusCert, List.mem_flatMap, List.mem_map, List.mem_range] at h₁ h₂
    rcases h₁ with ⟨i₁, _, j₁, _, heq₁⟩; rcases h₂ with ⟨i₂, _, j₂, _, heq₂⟩
    rcases Prod.mk.inj heq₁ with ⟨rfl, hij₁⟩; rcases Prod.mk.inj heq₂ with ⟨rfl, hij₂⟩
    rcases Prod.mk.inj hij₁ with ⟨rfl, rfl⟩; rcases Prod.mk.inj hij₂ with ⟨rfl, rfl⟩
    exact SimpleGraph.Reachable.refl _
  · intro i j hi hj
    change i < k at hi; change j + 1 < k at hj
    refine ⟨(i + 1) * m + (j + 1), (i + 1) * m + (j + 2), ?_, ?_, ?_⟩
    · simp only [splitTorusCert, List.mem_flatMap, List.mem_map, List.mem_range]
      exact ⟨i, hi, j, by omega, rfl⟩
    · simp only [splitTorusCert, List.mem_flatMap, List.mem_map, List.mem_range]
      exact ⟨i, hi, j + 1, hj, rfl⟩
    · have hlt := pair_coord_lt_sq (k := m) (i := i + 1) (j := j + 1) (by omega) (by omega)
      have hlt2 := pair_coord_lt_sq (k := m) (i := i + 1) (j := j + 2) (by omega) (by omega)
      refine ⟨by omega, Or.inl ?_⟩
      change ((i + 1) * m + (j + 1), (i + 1) * m + (j + 2)) ∈ splitTorusArcs m
      rw [mem_splitTorusArcs_iff (by omega)]
      right; right; left
      refine ⟨by nlinarith, hlt, ?_⟩
      rw [show (i + 1) * m + (j + 1) + 1 = (i + 1) * m + (j + 2) by omega, Nat.mod_eq_of_lt hlt2]
  · intro i j hi hj
    change i + 1 < k at hi; change j < k at hj
    refine ⟨(i + 1) * m + (j + 1), (i + 2) * m + (j + 1), ?_, ?_, ?_⟩
    · simp only [splitTorusCert, List.mem_flatMap, List.mem_map, List.mem_range]
      exact ⟨i, by omega, j, hj, rfl⟩
    · simp only [splitTorusCert, List.mem_flatMap, List.mem_map, List.mem_range]
      exact ⟨i + 1, hi, j, hj, rfl⟩
    · have hlt := pair_coord_lt_sq (k := m) (i := i + 1) (j := j + 1) (by omega) (by omega)
      have hlt2 := pair_coord_lt_sq (k := m) (i := i + 2) (j := j + 1) (by omega) (by omega)
      refine ⟨by nlinarith, Or.inl ?_⟩
      change ((i + 1) * m + (j + 1), (i + 2) * m + (j + 1)) ∈ splitTorusArcs m
      rw [mem_splitTorusArcs_iff (by omega)]
      right; right; right
      refine ⟨hlt, ?_⟩
      rw [show (i + 1) * m + (j + 1) + m = (i + 2) * m + (j + 1) by ring, Nat.mod_eq_of_lt hlt2]

end SplitTorusGraph

/-! ### 4. Polynomial-Time `splitTorusCert` -/

section SplitTorusPoly

private theorem computableInPolyTime_splitTorusArcs :
    ComputableInPolyTime splitTorusArcs encUnary (encList (encPair encNat encNat)) := by
  have hmU := ComputableInPolyTime.id' (encIn := encUnary)
  have hN_U : ComputableInPolyTime (fun m : ℕ => m * m) encUnary encUnary :=
    ComputableInPolyTime.unary_mul' hmU hmU
  have hN_B : ComputableInPolyTime (fun m : ℕ => m * m) encUnary encNat :=
    ComputableInPolyTime.unary_to_binary.comp hN_U
  have hN1_B : ComputableInPolyTime (fun m : ℕ => m * m + 1) encUnary encNat :=
    ComputableInPolyTime.binary_add' hN_B (ComputableInPolyTime.const 1)
  have hhead : ComputableInPolyTime (fun m : ℕ => [(m * m, 1), (0, m * m + 1)])
      encUnary (encList (encPair encNat encNat)) :=
    ComputableInPolyTime.cons' (hN_B.prod (ComputableInPolyTime.const 1))
      (ComputableInPolyTime.cons' ((ComputableInPolyTime.const 0).prod hN1_B)
        (ComputableInPolyTime.const []))
  have hNsub1_U : ComputableInPolyTime (fun m : ℕ => m * m - 1) encUnary encUnary :=
    ComputableInPolyTime.unary_sub' hN_U (ComputableInPolyTime.const 1)
  have hvArcs : ComputableInPolyTime
      (fun m : ℕ => (List.range (m * m - 1)).map fun i => (i + 1, (i + 2) % (m * m)))
      encUnary (encList (encPair encNat encNat)) := by
    have hstep : ComputableInPolyTime
        (fun p : ℕ × ℕ => (p.2 + 1, if p.2 + 2 < p.1 * p.1 then p.2 + 2 else 0))
        (encPair encUnary encUnary) (encPair encNat encNat) := by
      have hmP := ComputableInPolyTime.fst encUnary encUnary
      have hiP := ComputableInPolyTime.snd encUnary encUnary
      have hi1 := ComputableInPolyTime.binary_add'
        (ComputableInPolyTime.unary_to_binary.comp hiP) (ComputableInPolyTime.const 1)
      have hi2 := ComputableInPolyTime.binary_add'
        (ComputableInPolyTime.unary_to_binary.comp hiP) (ComputableInPolyTime.const 2)
      have hNP := hN_B.comp hmP
      have hlt := ComputableInPolyTime.binary_lt' hi2 hNP
      have hmod : ComputableInPolyTime
          (fun p : ℕ × ℕ => if p.2 + 2 < p.1 * p.1 then p.2 + 2 else 0)
          (encPair encUnary encUnary) encNat :=
        ComputableInPolyTime.of_enc_eq
          (ComputableInPolyTime.ite hlt hi2 (ComputableInPolyTime.const 0)) fun p => by
            congr 1; dsimp only [Function.comp_apply]
            by_cases h : p.2 + 2 < p.1 * p.1 <;> simp [h]
      exact hi1.prod hmod
    refine (ComputableInPolyTime.mapWithInput (f := fun m i =>
        (i + 1, if i + 2 < m * m then i + 2 else 0))
      (ComputableInPolyTime.range.comp hNsub1_U) hstep).of_enc_eq fun m => ?_
    congr 1
    refine List.map_congr_left fun i hi => ?_
    rw [List.mem_range] at hi
    congr 1
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · have heq : i + 2 = m * m := by omega
      rw [heq, Nat.mod_self]
  have hhArcs : ComputableInPolyTime
      (fun m : ℕ => (List.range (m * m)).map fun x => (x, (x + m) % (m * m)))
      encUnary (encList (encPair encNat encNat)) := by
    have hstep : ComputableInPolyTime
        (fun p : ℕ × ℕ =>
          (p.2, if p.2 + p.1 < p.1 * p.1 then p.2 + p.1 else p.2 + p.1 - p.1 * p.1))
        (encPair encUnary encUnary) (encPair encNat encNat) := by
      have hmP := ComputableInPolyTime.fst encUnary encUnary
      have hxP := ComputableInPolyTime.snd encUnary encUnary
      have hxB := ComputableInPolyTime.unary_to_binary.comp hxP
      have hxmU := ComputableInPolyTime.unary_add' hxP hmP
      have hxmB := ComputableInPolyTime.unary_to_binary.comp hxmU
      have hNU := hN_U.comp hmP
      have hNB := ComputableInPolyTime.unary_to_binary.comp hNU
      have hsubB := ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.unary_sub' hxmU hNU)
      have hlt := ComputableInPolyTime.binary_lt' hxmB hNB
      have hmod : ComputableInPolyTime
          (fun p : ℕ × ℕ => if p.2 + p.1 < p.1 * p.1 then p.2 + p.1 else p.2 + p.1 - p.1 * p.1)
          (encPair encUnary encUnary) encNat :=
        ComputableInPolyTime.of_enc_eq
          (ComputableInPolyTime.ite hlt hxmB hsubB) fun p => by
            congr 1; dsimp only [Function.comp_apply]
            by_cases h : p.2 + p.1 < p.1 * p.1 <;> simp [h]
      exact hxB.prod hmod
    refine (ComputableInPolyTime.mapWithInput (f := fun m x =>
        (x, if x + m < m * m then x + m else x + m - m * m))
      (ComputableInPolyTime.range.comp hN_U) hstep).of_enc_eq fun m => ?_
    congr 1
    refine List.map_congr_left fun x hx => ?_
    rw [List.mem_range] at hx
    congr 1
    have hmp : m ≤ m * m := Nat.le_mul_self m
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  have h12 : ComputableInPolyTime
      (fun m : ℕ => [(m * m, 1), (0, m * m + 1)] ++
        (List.range (m * m - 1)).map fun i => (i + 1, (i + 2) % (m * m)))
      encUnary (encList (encPair encNat encNat)) :=
    ComputableInPolyTime.listAppend' hhead hvArcs
  exact (ComputableInPolyTime.listAppend' h12 hhArcs).of_enc_eq fun _ => rfl

theorem computableInPolyTime_splitTorusCert :
    ComputableInPolyTime (fun p : ℕ × ℕ => splitTorusCert p.1 p.2)
      (encPair encUnary encUnary) encGridMinorCert := by
  let encP := encPair encUnary encUnary
  have hk := ComputableInPolyTime.fst encUnary encUnary
  have hm := ComputableInPolyTime.snd encUnary encUnary
  have hN_U := ComputableInPolyTime.unary_mul' hm hm
  have hverts : ComputableInPolyTime (fun p : ℕ × ℕ => List.range (p.2 * p.2 + 2))
      encP (encList encNat) :=
    computableInPolyTime_range_nat.comp
      (ComputableInPolyTime.unary_add' hN_U (ComputableInPolyTime.const 2))
  have hgraph : ComputableInPolyTime (fun p : ℕ × ℕ => splitTorusGraph p.2) encP encGraph :=
    encGraph_mk_polyTime hverts (computableInPolyTime_splitTorusArcs.comp hm)
  have hrow : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × ℕ =>
        (List.range q.1.1).map fun j => ((q.2 + 1) * q.1.2 + (j + 1), (q.2, j)))
      (encPair encP encUnary) (encList (encPair encNat (encPair encNat encNat))) := by
    let encQ := encPair encP encUnary
    have hinner : ComputableInPolyTime
        (fun r : ((ℕ × ℕ) × ℕ) × ℕ =>
          ((r.1.2 + 1) * r.1.1.2 + (r.2 + 1), (r.1.2, r.2)))
        (encPair encQ encUnary) (encPair encNat (encPair encNat encNat)) := by
      have hq := ComputableInPolyTime.fst encQ encUnary
      have hj := ComputableInPolyTime.snd encQ encUnary
      have hi := (ComputableInPolyTime.snd encP encUnary).comp hq
      have hm' := hm.comp ((ComputableInPolyTime.fst encP encUnary).comp hq)
      have hiB := ComputableInPolyTime.unary_to_binary.comp hi
      have hjB := ComputableInPolyTime.unary_to_binary.comp hj
      have hi1 := ComputableInPolyTime.binary_add' hiB (ComputableInPolyTime.const 1)
      have hj1 := ComputableInPolyTime.binary_add' hjB (ComputableInPolyTime.const 1)
      have hmB := ComputableInPolyTime.unary_to_binary.comp hm'
      have hvid := ComputableInPolyTime.binary_add'
        (ComputableInPolyTime.binary_mul' hi1 hmB) hj1
      exact hvid.prod (hiB.prod hjB)
    exact ComputableInPolyTime.mapWithInput
      (f := fun (q : (ℕ × ℕ) × ℕ) j => ((q.2 + 1) * q.1.2 + (j + 1), (q.2, j)))
      (ComputableInPolyTime.range.comp (hk.comp (ComputableInPolyTime.fst encP encUnary)))
      hinner
  have hcell : ComputableInPolyTime
      (fun p : ℕ × ℕ => (List.range p.1).flatMap fun i =>
        (List.range p.1).map fun j => ((i + 1) * p.2 + (j + 1), (i, j)))
      encP (encList (encPair encNat (encPair encNat encNat))) :=
    ComputableInPolyTime.flatMapWithInput
      (f := fun (p : ℕ × ℕ) i => (List.range p.1).map fun j => ((i + 1) * p.2 + (j + 1), (i, j)))
      (ComputableInPolyTime.range.comp hk) hrow
  exact encGridMinorCert_mk_polyTime hgraph (ComputableInPolyTime.unary_to_binary.comp hk) hcell

end SplitTorusPoly

/-! ### 5. `2`-Block Fractures from Single-Cycle Transition Systems -/

section TorusFracture

/-- Classify the four incident edges of an internal vertex `x < m^2` in `splitTorusGraph m`:
- `0`: incoming `V`-arc (`inV(x)`): neighbor `(x + m^2 - 1) % m^2` if `x ≠ 1`, else `m^2` (`s*`)
- `1`: incoming `H`-arc (`inH(x)`): neighbor `(x + m^2 - m) % m^2`
- `2`: outgoing `V`-arc (`outV(x)`): neighbor `(x + 1) % m^2` if `x ≠ 0`, else `m^2 + 1` (`t*`)
- `3`: outgoing `H`-arc (`outH(x)`): neighbor `(x + m) % m^2`. -/
@[expose]
def torusNbr (m x : ℕ) : Fin 4 → ℕ
  | ⟨0, _⟩ => if x = 1 then m * m else (x + m * m - 1) % (m * m)
  | ⟨1, _⟩ => (x + m * m - m) % (m * m)
  | ⟨2, _⟩ => if x = 0 then m * m + 1 else (x + 1) % (m * m)
  | ⟨3, _⟩ => (x + m) % (m * m)

theorem torusNbr_0 (m x : ℕ) :
    torusNbr m x 0 = (if x = 1 then m * m else (x + m * m - 1) % (m * m)) := rfl

theorem torusNbr_1 (m x : ℕ) :
    torusNbr m x 1 = (x + m * m - m) % (m * m) := rfl

theorem torusNbr_2 (m x : ℕ) :
    torusNbr m x 2 = (if x = 0 then m * m + 1 else (x + 1) % (m * m)) := rfl

theorem torusNbr_3 (m x : ℕ) :
    torusNbr m x 3 = (x + m) % (m * m) := rfl

private theorem pred_mod_eq {N a s : ℕ} (ha : a < N) (hs : s < N) :
    ((a + N - s) % N + s) % N = a := by
  by_cases h : s ≤ a
  · have h1 : (a + N - s) % N = a - s := by
      rw [show a + N - s = (a - s) + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1, Nat.sub_add_cancel h, Nat.mod_eq_of_lt ha]
  · have h1 : (a + N - s) % N = a + N - s := Nat.mod_eq_of_lt (by omega)
    rw [h1, show a + N - s + s = a + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt ha]

private theorem succ_pred_mod_eq {N a s : ℕ} (ha : a < N) (hs : s < N) :
    ((a + s) % N + N - s) % N = a := by
  by_cases h : a + s < N
  · rw [Nat.mod_eq_of_lt h, show a + s + N - s = a + N by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt ha]
  · have h1 : (a + s) % N = a + s - N := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [h1, show a + s - N + N - s = a by omega, Nat.mod_eq_of_lt ha]

theorem torusNbr_mem {m x : ℕ} (hm : 4 ≤ m) (_hx : x < m * m) (d : Fin 4) :
    torusNbr m x d ∈ (splitTorusGraph m).vertices := by
  have hN : 16 ≤ m * m := by nlinarith
  simp only [splitTorusGraph, List.mem_range]
  fin_cases d
  · dsimp only [torusNbr]; split_ifs
    · omega
    · exact lt_trans (Nat.mod_lt _ (by omega)) (by omega)
  · dsimp only [torusNbr]; exact lt_trans (Nat.mod_lt _ (by omega)) (by omega)
  · dsimp only [torusNbr]; split_ifs
    · omega
    · exact lt_trans (Nat.mod_lt _ (by omega)) (by omega)
  · dsimp only [torusNbr]; exact lt_trans (Nat.mod_lt _ (by omega)) (by omega)

theorem torusNbr_adj {m x : ℕ} (hm : 4 ≤ m) (hx : x < m * m) (d : Fin 4) :
    (splitTorusGraph m).induced.Adj
      ⟨x, by simp [splitTorusGraph]; omega⟩
      ⟨torusNbr m x d, torusNbr_mem hm hx d⟩ := by
  have hN : 16 ≤ m * m := by nlinarith
  rw [splitTorusGraph_adj_iff hm]
  fin_cases d
  · right; dsimp only [torusNbr]
    rw [mem_splitTorusArcs_iff (by omega)]
    split_ifs with hx1
    · subst hx1; exact Or.inl ⟨rfl, rfl⟩
    · right; right; left
      have hpos : 1 ≤ (x + m * m - 1) % (m * m) := by
        by_cases hx0 : x = 0
        · subst hx0; rw [zero_add, Nat.mod_eq_of_lt (by omega)]; omega
        · have : (x + m * m - 1) % (m * m) = x - 1 := by
            rw [show x + m * m - 1 = (x - 1) + m * m by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)]
          rw [this]; omega
      exact ⟨hpos, Nat.mod_lt _ (by omega), (pred_mod_eq hx (by omega)).symm⟩
  · right; dsimp only [torusNbr]
    rw [mem_splitTorusArcs_iff (by omega)]
    exact Or.inr (Or.inr (Or.inr ⟨Nat.mod_lt _ (by omega), (pred_mod_eq hx (by nlinarith)).symm⟩))
  · left; dsimp only [torusNbr]
    rw [mem_splitTorusArcs_iff (by omega)]
    split_ifs with hx0
    · subst hx0; exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨by omega, hx, rfl⟩))
  · left; dsimp only [torusNbr]
    rw [mem_splitTorusArcs_iff (by omega)]
    exact Or.inr (Or.inr (Or.inr ⟨hx, rfl⟩))

theorem torusNbr_inj {m x : ℕ} (hm : 4 ≤ m) (_hx : x < m * m) :
    Function.Injective (torusNbr m x) := by
  have hN : 16 ≤ m * m := by nlinarith
  have hm_lt : m < m * m := by nlinarith
  have h2m_lt : 2 * m < m * m := by nlinarith
  have : NeZero (m * m) := ⟨by omega⟩
  have hdiff_ne : ∀ (a b s : ℕ), 0 < s → s < m * m →
      ((a : ZMod (m * m)) + (s : ZMod (m * m)) = (b : ZMod (m * m))) →
      a % (m * m) ≠ b % (m * m) := fun a b s hs0 hsN hab h => by
    have hZ : (a : ZMod (m * m)) = (b : ZMod (m * m)) := by
      rw [← ZMod.natCast_mod a (m * m), ← ZMod.natCast_mod b (m * m), h]
    have hs0' : (s : ZMod (m * m)) = 0 := by
      rw [← hZ] at hab; exact add_left_cancel (hab.trans (add_zero _).symm)
    have := Nat.le_of_dvd hs0 ((ZMod.natCast_eq_zero_iff s (m * m)).mp hs0')
    omega
  have hcast_sub : ∀ (s : ℕ), s ≤ m * m →
      ((x + m * m - s : ℕ) : ZMod (m * m)) = (x : ZMod (m * m)) - (s : ZMod (m * m)) := by
    intro s hs
    have h1 : x + m * m - s + s = x + m * m := by omega
    have h2 : ((x + m * m - s : ℕ) : ZMod (m * m)) + (s : ZMod (m * m)) =
        (x : ZMod (m * m)) := by
      rw [← Nat.cast_add, h1, Nat.cast_add, ZMod.natCast_self, add_zero]
    exact eq_sub_of_add_eq h2
  intro d₁ d₂ h
  suffices hlt : ∀ a b : Fin 4, a.1 < b.1 → torusNbr m x a ≠ torusNbr m x b by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne (fun heq => hne (Fin.ext heq)) with h1 | h2
    · exact hlt d₁ d₂ h1 h
    · exact hlt d₂ d₁ h2 h.symm
  intro a b hab heq
  fin_cases a <;> fin_cases b <;> try (dsimp only at hab; omega)
  all_goals dsimp only [torusNbr] at heq
  · -- 0 vs 1
    split_ifs at heq with hx1
    · have := Nat.mod_lt (x + m * m - m) (by omega : 0 < m * m); omega
    · exact hdiff_ne (x + m * m - m) (x + m * m - 1) (m - 1) (by omega) (by omega) (by
        rw [hcast_sub m (by omega), hcast_sub 1 (by omega), Nat.cast_sub (by omega : 1 ≤ m)]
        push_cast; ring) heq.symm
  · -- 0 vs 2
    split_ifs at heq with hx1 hx0 hx0
    · omega
    · have := Nat.mod_lt (x + 1) (by omega : 0 < m * m); omega
    · have := Nat.mod_lt (x + m * m - 1) (by omega : 0 < m * m); omega
    · exact hdiff_ne (x + m * m - 1) (x + 1) 2 (by omega) (by omega) (by
        rw [hcast_sub 1 (by omega)]; push_cast; ring) heq
  · -- 0 vs 3
    split_ifs at heq with hx1
    · have := Nat.mod_lt (x + m) (by omega : 0 < m * m); omega
    · exact hdiff_ne (x + m * m - 1) (x + m) (m + 1) (by omega) (by omega) (by
        rw [hcast_sub 1 (by omega)]; push_cast; ring) heq
  · -- 1 vs 2
    split_ifs at heq with hx0
    · have := Nat.mod_lt (x + m * m - m) (by omega : 0 < m * m); omega
    · exact hdiff_ne (x + m * m - m) (x + 1) (m + 1) (by omega) (by omega) (by
        rw [hcast_sub m (by omega)]; push_cast; ring) heq
  · -- 1 vs 3
    exact hdiff_ne (x + m * m - m) (x + m) (2 * m) (by omega) h2m_lt (by
      rw [hcast_sub m (by omega)]; push_cast; ring) heq
  · -- 2 vs 3
    split_ifs at heq with hx0
    · have := Nat.mod_lt (x + m) (by omega : 0 < m * m); omega
    · exact hdiff_ne (x + 1) (x + m) (m - 1) (by omega) (by omega) (by
        rw [Nat.cast_sub (by omega : 1 ≤ m)]; push_cast; ring) heq

theorem splitTorusGraph_adj_internal_iff {m x : ℕ} (hm : 4 ≤ m) (hx : x < m * m)
    (w : {v // v ∈ (splitTorusGraph m).vertices}) :
    (splitTorusGraph m).induced.Adj ⟨x, by simp [splitTorusGraph]; omega⟩ w ↔
      ∃ d : Fin 4, w.1 = torusNbr m x d := by
  have hN : 16 ≤ m * m := by nlinarith
  constructor
  · intro hadj
    rw [splitTorusGraph_adj_iff hm] at hadj
    dsimp only at hadj
    rcases hadj with h | h
    · rw [mem_splitTorusArcs_iff (by omega)] at h
      rcases h with ⟨h, _⟩ | ⟨rfl, hw⟩ | ⟨_, _, hw⟩ | ⟨_, hw⟩
      · omega
      · exact ⟨2, by simp [torusNbr, hw]⟩
      · refine ⟨2, ?_⟩
        dsimp only [torusNbr]
        split_ifs with hx0
        · omega
        · exact hw
      · exact ⟨3, hw⟩
    · rw [mem_splitTorusArcs_iff (by omega)] at h
      rcases h with ⟨hw, rfl⟩ | ⟨_, h⟩ | ⟨_, hwN, hx_eq⟩ | ⟨hwN, hx_eq⟩
      · exact ⟨0, by simp [torusNbr, hw]⟩
      · omega
      · refine ⟨0, ?_⟩; dsimp only [torusNbr]
        split_ifs with hx1
        · subst hx1
          have hmod1 : (w.1 + 1) % (m * m) = 1 := hx_eq.symm
          have hw0 : w.1 = 0 := by
            by_cases hlt : w.1 + 1 < m * m
            · rw [Nat.mod_eq_of_lt hlt] at hmod1; omega
            · have heq : w.1 + 1 = m * m := by omega
              rw [heq, Nat.mod_self] at hmod1; omega
          omega
        · rw [hx_eq, succ_pred_mod_eq hwN (by omega)]
      · refine ⟨1, ?_⟩; dsimp only [torusNbr]
        rw [hx_eq, succ_pred_mod_eq hwN (by nlinarith)]
  · rintro ⟨d, hd⟩
    have hweq : w = ⟨torusNbr m x d, torusNbr_mem hm hx d⟩ := Subtype.ext hd
    rw [hweq]; exact torusNbr_adj hm hx d

/-- Classify the block (`false` or `true`) of an incident edge at internal vertex `x < m^2`
under transition choice `b = σ (x : ZMod (m^2))`:
- if `b = false` (straight): `{inV, outV}` (`false`) and `{inH, outH}` (`true`)
- if `b = true` (turn): `{inV, outH}` (`false`) and `{inH, outV}` (`true`). -/
@[expose]
def torusBlockOfDir (turn : Bool) : Fin 4 → Bool
  | ⟨0, _⟩ => false
  | ⟨1, _⟩ => true
  | ⟨2, _⟩ => turn
  | ⟨3, _⟩ => !turn

theorem torusBlockOfDir_0 (turn : Bool) : torusBlockOfDir turn 0 = false := rfl

theorem torusBlockOfDir_1 (turn : Bool) : torusBlockOfDir turn 1 = true := rfl

theorem torusBlockOfDir_2 (turn : Bool) : torusBlockOfDir turn 2 = turn := rfl

theorem torusBlockOfDir_3 (turn : Bool) : torusBlockOfDir turn 3 = !turn := rfl

/-- The other endpoint of an incident edge `e` at `v` in a simple graph. -/
@[expose]
noncomputable def incOtherVert {V : Type*} {Q : SimpleGraph V} {v : V}
    (e : IncidentEdge Q v) : {w : V // Q.Adj v w} :=
  ⟨e.2.other, by
    have hmem : e.1.1 ∈ Q.edgeSet := e.1.2
    rw [← Sym2.other_spec e.2] at hmem
    exact hmem⟩

private theorem incOtherVert_incidentEdgeOfAdj {V : Type*} {Q : SimpleGraph V} {u w : V}
    (h : Q.Adj u w) : (incOtherVert (incidentEdgeOfAdj h)).1 = w := by
  have hs : s(u, (incOtherVert (incidentEdgeOfAdj h)).1) = s(u, w) :=
    Sym2.other_spec (incidentEdgeOfAdj h).2
  rcases Sym2.eq_iff.mp hs with ⟨_, heq⟩ | ⟨huw, _⟩
  · exact heq
  · exact (h.ne huw).elim

/-- Given an incident edge at internal vertex `x < m^2`, return its direction `d : Fin 4`. -/
noncomputable def torusDirOfInc {m x : ℕ} (hm : 4 ≤ m) (hx : x < m * m)
    (e : IncidentEdge (splitTorusGraph m).induced ⟨x, by simp [splitTorusGraph]; omega⟩) :
    Fin 4 :=
  ((splitTorusGraph_adj_internal_iff hm hx (incOtherVert e).1).mp (incOtherVert e).2).choose

theorem torusNbr_torusDirOfInc {m x : ℕ} (hm : 4 ≤ m) (hx : x < m * m)
    (e : IncidentEdge (splitTorusGraph m).induced ⟨x, by simp [splitTorusGraph]; omega⟩) :
    torusNbr m x (torusDirOfInc hm hx e) = (incOtherVert e).1.1 :=
  ((splitTorusGraph_adj_internal_iff hm hx (incOtherVert e).1).mp
    (incOtherVert e).2).choose_spec.symm

theorem torusDirOfInc_eq_of_adj {m x : ℕ} (hm : 4 ≤ m) (hx : x < m * m) (d : Fin 4) :
    torusDirOfInc hm hx (incidentEdgeOfAdj (torusNbr_adj hm hx d)) = d := by
  apply torusNbr_inj hm hx
  rw [torusNbr_torusDirOfInc, incOtherVert_incidentEdgeOfAdj]

/-- The `2`-block fracture `ρ_σ` of `(splitTorusGraph m).induced` induced by `σ : SingleCycle m`.
At `s* = m^2` and `t* = m^2 + 1` (degree `1`), all incident edges are equivalent (`1` block);
at every `x < m^2`, the `4` incident edges are partitioned into two pairs `{inV, out}` and
`{inH, out'}` according to `σ (x : ZMod (m^2))`. -/
@[expose]
noncomputable def torusFracture (m : ℕ) (hm : 4 ≤ m) (σ : SingleCycle m) :
    Fracture (splitTorusGraph m).induced where
  rel v :=
    if hv : v.1 < m * m then
      { r := fun e₁ e₂ =>
          torusBlockOfDir (σ.1 (v.1 : ZMod (m * m))) (torusDirOfInc hm hv e₁) =
          torusBlockOfDir (σ.1 (v.1 : ZMod (m * m))) (torusDirOfInc hm hv e₂)
        iseqv := ⟨fun _ => rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩ }
    else
      { r := fun _ _ => True
        iseqv := ⟨fun _ => trivial, fun _ => trivial, fun _ _ => trivial⟩ }

theorem torusFracture_numBlocks_le_two {m : ℕ} (hm : 4 ≤ m) (σ : SingleCycle m)
    (v : {w // w ∈ (splitTorusGraph m).vertices}) :
    (torusFracture m hm σ).numBlocks v ≤ 2 := by
  classical
  simp only [Fracture.numBlocks_def]
  rw [Nat.card_eq_fintype_card]
  by_cases hv : v.1 < m * m
  · have hrel : (torusFracture m hm σ).rel v =
        { r := fun e₁ e₂ =>
            torusBlockOfDir (σ.1 (v.1 : ZMod (m * m))) (torusDirOfInc hm hv e₁) =
            torusBlockOfDir (σ.1 (v.1 : ZMod (m * m))) (torusDirOfInc hm hv e₂)
          iseqv := ⟨fun _ => rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩ } :=
      dite_eq_left_of_eq_true (eq_true hv)
    let f : Quotient ((torusFracture m hm σ).rel v) → Bool :=
      Quotient.lift
        (fun e => torusBlockOfDir (σ.1 (v.1 : ZMod (m * m))) (torusDirOfInc hm hv e))
        (fun a b hab => by rw [hrel] at hab; exact hab)
    have hf_inj : Function.Injective f := by
      intro q₁ q₂ hq
      refine Quotient.inductionOn₂ q₁ q₂ (fun a b hab => ?_) hq
      apply Quotient.sound
      rw [hrel]; exact hab
    calc Fintype.card (Quotient ((torusFracture m hm σ).rel v))
        ≤ Fintype.card Bool := Fintype.card_le_of_injective f hf_inj
      _ = 2 := Fintype.card_bool
  · have hrel : (torusFracture m hm σ).rel v =
        { r := fun _ _ => True
          iseqv := ⟨fun _ => trivial, fun _ => trivial, fun _ _ => trivial⟩ } :=
      dite_eq_right_of_eq_false (eq_false hv)
    have hsub : Subsingleton (Quotient ((torusFracture m hm σ).rel v)) :=
      ⟨fun q₁ q₂ => Quotient.inductionOn₂ q₁ q₂ fun _ _ =>
        Quotient.sound (by change ((torusFracture m hm σ).rel v).r _ _; rw [hrel]; exact trivial)⟩
    have hle : Fintype.card (Quotient ((torusFracture m hm σ).rel v)) ≤ 1 :=
      Fintype.card_le_one_iff_subsingleton.mpr hsub
    omega

theorem torusFracture_injective {m : ℕ} (hm : 4 ≤ m) :
    Function.Injective (torusFracture m hm) := by
  have : NeZero (m * m) := ⟨by nlinarith⟩
  intro σ₁ σ₂ heq
  apply Subtype.ext; funext z
  set x := z.val
  have hx : x < m * m := ZMod.val_lt z
  set v : {w // w ∈ (splitTorusGraph m).vertices} := ⟨x, by simp [splitTorusGraph]; omega⟩
  let e0 : IncidentEdge (splitTorusGraph m).induced v :=
    incidentEdgeOfAdj (torusNbr_adj hm hx 0)
  let e2 : IncidentEdge (splitTorusGraph m).induced v :=
    incidentEdgeOfAdj (torusNbr_adj hm hx 2)
  have hr : ((torusFracture m hm σ₁).rel v).r e0 e2 ↔ ((torusFracture m hm σ₂).rel v).r e0 e2 := by
    rw [heq]
  have hrel1 : (torusFracture m hm σ₁).rel v =
      { r := fun e₁ e₂ =>
          torusBlockOfDir (σ₁.1 (v.1 : ZMod (m * m))) (torusDirOfInc hm hx e₁) =
          torusBlockOfDir (σ₁.1 (v.1 : ZMod (m * m))) (torusDirOfInc hm hx e₂)
        iseqv := ⟨fun _ => rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩ } :=
    dite_eq_left_of_eq_true (eq_true hx)
  have hrel2 : (torusFracture m hm σ₂).rel v =
      { r := fun e₁ e₂ =>
          torusBlockOfDir (σ₂.1 (v.1 : ZMod (m * m))) (torusDirOfInc hm hx e₁) =
          torusBlockOfDir (σ₂.1 (v.1 : ZMod (m * m))) (torusDirOfInc hm hx e₂)
        iseqv := ⟨fun _ => rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩ } :=
    dite_eq_left_of_eq_true (eq_true hx)
  rw [hrel1, hrel2] at hr
  dsimp only [e0, e2] at hr
  rw [torusDirOfInc_eq_of_adj hm hx 0, torusDirOfInc_eq_of_adj hm hx 2] at hr
  simp only [torusBlockOfDir, v, x, ZMod.natCast_zmod_val] at hr
  cases h1 : σ₁.1 z <;> cases h2 : σ₂.1 z <;> simp_all

end TorusFracture

end Papers.arxiv_2301_01696
