module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pablo Barcelo, Alexander Kozachinskiy,
   Anthony Widjaja Lin, Vladimir Podolskii, "Logical Languages Accepted by Transformer Encoders
   with Hard Attention", arXiv:2310.03817, https://arxiv.org/abs/2310.03817. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.Languages.RegularLanguage
public import Papers.arxiv_2310_03817.Defs

import Cslib.Computability.Languages.SyntacticMonoid
import CslibFrontier.Computability.Circuit.Boolean.AC0
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Papers.arxiv_2310_03817.HastadModP
import Papers.arxiv_2310_03817.UHATExpressivity
import Papers.arxiv_2310_03817.Wilke
import Papers.arxiv_2310_03817.WilkeBlocks

/-!
# Regular Languages in `AC^0` and Corollary 1 (`Regular ∩ AC^0 ⊆ UHAT`)

This module proves unconditionally under standard Lean axioms the Barrington–Compton–Straubing–
Thérien characterization direction needed for **Corollary 1** (`main.tex:441-444`):

- `regular_ac0_ltlMon`: every regular language in `AC^0` over a finite alphabet agrees on all
  nonempty words with an `LTL(Mon)` formula using only `modNumPred` numerical predicates (proving
  that the idempotent length-`d` subsemigroup of `L.SyntacticMonoid` is aperiodic via
  `HastadModP.lean`, applying Wilke's Theorem from `Wilke.lean`, and lifting to `LTL(Mod)`).
- `regular_ac0_uhat_accepted`: **Corollary 1** (`main.tex:441-444`): every regular language in
  `AC^0` over a finite alphabet is accepted by a Unique Hard Attention Transformer (`UHAT`).

All declarations live inside `namespace Papers.arxiv_2310_03817`.
-/

public section

namespace Papers.arxiv_2310_03817

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

/-! ### 1. Power-Idempotent Subsemigroup of `L.SyntacticMonoid` and Aperiodicity -/

/-- `powSet h t` is the image in `M` of all words over `α` of exact length `t + 1`. -/
private def powSet {α M : Type*} [Fintype α] [DecidableEq M] [Monoid M] (h : α → M) :
    ℕ → Finset M
  | 0 => Finset.univ.image h
  | t + 1 => (powSet h t).biUnion fun x ↦ (Finset.univ.image h).image (x * ·)

/-- Elements of `powSet h t` are precisely the monoid hom images of words of length `t + 1`. -/
private theorem mem_powSet_iff {α M : Type*} [Fintype α] [DecidableEq M] [Monoid M]
    (h : α → M) (t : ℕ) (m : M) :
    m ∈ powSet h t ↔
      ∃ w : List α, w.length = t + 1 ∧ FreeMonoid.lift h (FreeMonoid.ofList w) = m := by
  induction t generalizing m with
  | zero =>
    simp only [powSet, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨[a], rfl, by simp⟩
    · rintro ⟨w, hlen, hw⟩
      cases w with
      | nil => simp at hlen
      | cons a ws =>
        cases ws with
        | nil => exact ⟨a, by simpa using hw⟩
        | cons _ _ => simp at hlen
  | succ t ih =>
    simp only [powSet, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, hx, b, ⟨a, rfl⟩, rfl⟩
      obtain ⟨u, hulen, hu⟩ := (ih x).mp hx
      refine ⟨u ++ [a], by simp [hulen], ?_⟩
      rw [FreeMonoid.ofList_append, map_mul, hu]
      simp
    · rintro ⟨w, hlen, hw⟩
      have hne : w ≠ [] := fun h0 ↦ by simp [h0] at hlen
      let u := w.dropLast
      let a := w.getLast hne
      have hsplit : u ++ [a] = w := List.dropLast_append_getLast hne
      have hulen : u.length = t + 1 := by
        have := congrArg List.length hsplit
        simp at this
        omega
      refine ⟨FreeMonoid.lift h (FreeMonoid.ofList u), (ih _).mpr ⟨u, hulen, rfl⟩,
        h a, ⟨a, rfl⟩, ?_⟩
      rw [← hw, ← hsplit, FreeMonoid.ofList_append, map_mul]
      simp

/-- Product of `powSet h t₁` and `powSet h t₂` lands in `powSet h (t₁ + t₂ + 1)`. -/
private theorem mul_mem_powSet {α M : Type*} [Fintype α] [DecidableEq M] [Monoid M]
    (h : α → M) {t₁ t₂ : ℕ} {x y : M} (hx : x ∈ powSet h t₁) (hy : y ∈ powSet h t₂) :
    x * y ∈ powSet h (t₁ + t₂ + 1) := by
  obtain ⟨u, hu, rfl⟩ := (mem_powSet_iff h t₁ x).mp hx
  obtain ⟨v, hv, rfl⟩ := (mem_powSet_iff h t₂ y).mp hy
  refine (mem_powSet_iff h (t₁ + t₂ + 1) _).mpr ⟨u ++ v, by simp [hu, hv]; omega, ?_⟩
  rw [FreeMonoid.ofList_append, map_mul]

/-- In a finite monoid, there exists `d ≥ 1` such that `powSet h (d - 1)` is closed under
multiplication (`powSet h (2*d - 1) = powSet h (d - 1)`). -/
private theorem exists_idempotent_powSet {α M : Type*} [Fintype α] [Finite M] [DecidableEq M]
    [Monoid M] (h : α → M) :
    ∃ d : ℕ, 0 < d ∧ ∀ x ∈ powSet h (d - 1), ∀ y ∈ powSet h (d - 1), x * y ∈ powSet h (d - 1) := by
  let _ : Fintype M := Fintype.ofFinite M
  have hnotinj : ¬ Function.Injective (powSet h) := fun hinj ↦ by
    let _ : Finite ℕ := Finite.of_injective _ hinj
    exact not_finite ℕ
  unfold Function.Injective at hnotinj
  push Not at hnotinj
  obtain ⟨i, j, hij_eq, hij_ne⟩ := hnotinj
  have hpair : ∃ a b : ℕ, a < b ∧ powSet h a = powSet h b := by
    rcases lt_or_gt_of_ne hij_ne with hlt | hgt
    · exact ⟨i, j, hlt, hij_eq⟩
    · exact ⟨j, i, hgt, hij_eq.symm⟩
  obtain ⟨a, b, hab, heq⟩ := hpair
  set q := b - a
  have hq : 0 < q := by omega
  have hstep : ∀ t : ℕ, powSet h (a + t) = powSet h (a + t + q) := by
    intro t
    induction t with
    | zero => simpa [q, Nat.add_sub_of_le (le_of_lt hab)] using heq
    | succ t ih =>
      have h1 : a + (t + 1) = (a + t) + 1 := by omega
      have h2 : a + (t + 1) + q = (a + t + q) + 1 := by omega
      rw [h2, h1, powSet, powSet, ih]
  have hmulq : ∀ (k : ℕ) (t : ℕ), a ≤ t → powSet h (t + k * q) = powSet h t := by
    intro k
    induction k with
    | zero => intro t _; simp
    | succ k ih =>
      intro t ht
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le ht
      have h1 : a + r + (k + 1) * q = (a + (r + k * q)) + q := by ring
      rw [h1, ← hstep (r + k * q)]
      have h2 : a + (r + k * q) = (a + r) + k * q := by ring
      rw [h2, ih (a + r) (Nat.le_add_right a r)]
  let d := (a + 1) * q
  have hd : 0 < d := Nat.mul_pos (Nat.succ_pos a) hq
  have ha_le : a ≤ d - 1 := by
    have h1 : a + 1 ≤ (a + 1) * q := Nat.le_mul_of_pos_right (a + 1) hq
    omega
  refine ⟨d, hd, fun x hx y hy ↦ ?_⟩
  have hprod := mul_mem_powSet h hx hy
  have hidx : d - 1 + (d - 1) + 1 = (d - 1) + (a + 1) * q := by dsimp only [d]; omega
  rw [hidx, hmulq (a + 1) (d - 1) ha_le] at hprod
  exact hprod

/-- The idempotent length-`d` subsemigroup of `M` as a standalone carrier (no orphan instance). -/
@[ext]
private structure PowSubsemigroup {α M : Type*} [Fintype α] [DecidableEq M] [Monoid M]
    (h : α → M) (d : ℕ)
    (hclosed : ∀ x ∈ powSet h (d - 1), ∀ y ∈ powSet h (d - 1), x * y ∈ powSet h (d - 1)) where
  val : M
  mem : val ∈ powSet h (d - 1)

private instance instSemigroupPowSubsemigroup {α M : Type*} [Fintype α] [DecidableEq M] [Monoid M]
    (h : α → M) (d : ℕ)
    (hclosed : ∀ x ∈ powSet h (d - 1), ∀ y ∈ powSet h (d - 1), x * y ∈ powSet h (d - 1)) :
    Semigroup (PowSubsemigroup h d hclosed) where
  mul x y := ⟨x.val * y.val, hclosed x.val x.mem y.val y.mem⟩
  mul_assoc x y z := PowSubsemigroup.ext (mul_assoc x.val y.val z.val)

private theorem powSubsemigroup_finite {α M : Type*} [Fintype α] [Finite M] [DecidableEq M]
    [Monoid M] (h : α → M) (d : ℕ)
    (hclosed : ∀ x ∈ powSet h (d - 1), ∀ y ∈ powSet h (d - 1), x * y ∈ powSet h (d - 1)) :
    Finite (PowSubsemigroup h d hclosed) :=
  Finite.of_injective PowSubsemigroup.val fun _ _ heq ↦ PowSubsemigroup.ext heq

/-- If a finite semigroup `S` is not aperiodic, it contains an idempotent `e` and an element `g ≠ e`
generating a cyclic subgroup of period `p ≥ 2` with identity `e`. -/
private theorem exists_nontrivial_cyclic_of_not_aperiodic {S : Type*} [Finite S] [Semigroup S]
    (hnot : ¬ IsAperiodicSemigroup S) :
    ∃ (e g : S) (p : ℕ), 2 ≤ p ∧ e * e = e ∧ e * g = g ∧ g * e = g ∧ g ≠ e ∧
      spow g (p - 1) = e := by
  classical
  let _ : Fintype S := Fintype.ofFinite S
  have hnot_all : ¬ ∀ s : S, ∃ t : ℕ, spow s (t + 1) = spow s t := by
    intro hall
    apply hnot
    choose t ht using hall
    let ω := Finset.univ.sup t
    refine isAperiodicSemigroup_iff.mpr ⟨ω, fun s ↦ ?_⟩
    have hle : t s ≤ ω := Finset.le_sup (f := t) (Finset.mem_univ s)
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
    have hconst : ∀ m : ℕ, spow s (t s + m) = spow s (t s) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [show t s + (m + 1) = (t s + m) + 1 by omega, spow_succ, ih, ← spow_succ, ht s]
    rw [hk, show t s + k + 1 = t s + (k + 1) by omega, hconst (k + 1), hconst k]
  push Not at hnot_all
  obtain ⟨s, hs_ne⟩ := hnot_all
  have hnotinj : ¬ Function.Injective (spow s) := fun hinj ↦ by
    let _ : Finite ℕ := Finite.of_injective _ hinj
    exact not_finite ℕ
  unfold Function.Injective at hnotinj
  push Not at hnotinj
  obtain ⟨i, j, hij_eq, hij_ne⟩ := hnotinj
  have hpair : ∃ t₀ q : ℕ, 0 < q ∧ spow s (t₀ + q) = spow s t₀ := by
    rcases lt_or_gt_of_ne hij_ne with hlt | hgt
    · exact ⟨i, j - i, by omega, by rw [Nat.add_sub_of_le (le_of_lt hlt)]; exact hij_eq.symm⟩
    · exact ⟨j, i - j, by omega, by rw [Nat.add_sub_of_le (le_of_lt hgt)]; exact hij_eq⟩
  obtain ⟨t₀, q₀, hq₀_pos, hq₀_eq⟩ := hpair
  let P : ℕ → Prop := fun p ↦ 0 < p ∧ spow s (t₀ + p) = spow s t₀
  have hPex : ∃ p, P p := ⟨q₀, hq₀_pos, hq₀_eq⟩
  let p := Nat.find hPex
  have hp_spec : 0 < p ∧ spow s (t₀ + p) = spow s t₀ := Nat.find_spec hPex
  have hp_min : ∀ r, r < p → ¬ (0 < r ∧ spow s (t₀ + r) = spow s t₀) :=
    fun r hr ↦ Nat.find_min hPex hr
  have hp2 : 2 ≤ p := by
    by_contra hlt
    have hp1 : p = 1 := by omega
    rw [hp1] at hp_spec
    exact hs_ne t₀ hp_spec.2
  have hper : ∀ k : ℕ, spow s (t₀ + k + p) = spow s (t₀ + k) := by
    intro k
    induction k with
    | zero => simpa using hp_spec.2
    | succ k ih =>
      rw [show t₀ + (k + 1) + p = (t₀ + k + p) + 1 by omega, spow_succ, ih,
        show t₀ + (k + 1) = (t₀ + k) + 1 by omega, spow_succ]
  have hper_mul : ∀ (m r : ℕ), t₀ ≤ r → spow s (r + m * p) = spow s r := by
    intro m
    induction m with
    | zero => intro r _; simp
    | succ m ih =>
      intro r hr
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hr
      have h1 : t₀ + k + (m + 1) * p = (t₀ + (k + m * p)) + p := by ring
      rw [h1, hper (k + m * p)]
      have h2 : t₀ + (k + m * p) = (t₀ + k) + m * p := by ring
      rw [h2, ih (t₀ + k) (Nat.le_add_right t₀ k)]
  have hspow_add : ∀ a b : ℕ, spow s a * spow s b = spow s (a + b + 1) := spow_add s
  let q := (t₀ + 1) * p
  have hq_def : q = (t₀ + 1) * p := rfl
  have hq_ge : t₀ ≤ q - 1 := by
    have : t₀ + 1 ≤ (t₀ + 1) * p := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hq1 : 1 ≤ q := by
    have : t₀ + 1 ≤ (t₀ + 1) * p := Nat.le_mul_of_pos_right _ (by omega)
    omega
  let e : S := spow s (q - 1)
  let g : S := spow s q
  have hee : e * e = e := by
    dsimp only [e]
    rw [hspow_add, show q - 1 + (q - 1) + 1 = (q - 1) + q by omega, hq_def,
      hper_mul (t₀ + 1) (q - 1) hq_ge]
  have heg : e * g = g := by
    dsimp only [e, g]
    rw [hspow_add, show q - 1 + q + 1 = q + q by omega, hq_def,
      hper_mul (t₀ + 1) q (by omega)]
  have hge : g * e = g := by
    dsimp only [e, g]
    rw [hspow_add, show q + (q - 1) + 1 = q + q by omega, hq_def,
      hper_mul (t₀ + 1) q (by omega)]
  have hne : g ≠ e := by
    intro hEq
    have h1 : spow s (t₀ + 1) = spow s t₀ := by
      have hm : spow s (t₀ + (t₀ + 1) * p) = spow s t₀ := hper_mul (t₀ + 1) t₀ le_rfl
      have hm1 : spow s (t₀ + 1 + (t₀ + 1) * p) = spow s (t₀ + 1) :=
        hper_mul (t₀ + 1) (t₀ + 1) (Nat.le_succ t₀)
      have hshift : ∀ k : ℕ, spow s (q + k) = spow s (q - 1 + k) := by
        intro k
        induction k with
        | zero => simpa [g, e] using hEq
        | succ k ih =>
          rw [show q + (k + 1) = (q + k) + 1 by omega, spow_succ, ih,
            show q - 1 + (k + 1) = (q - 1 + k) + 1 by omega, spow_succ]
      have h2 := hshift (t₀ + 1)
      have hl : q + (t₀ + 1) = t₀ + 1 + (t₀ + 1) * p := by rw [← hq_def]; omega
      have hr : q - 1 + (t₀ + 1) = t₀ + (t₀ + 1) * p := by rw [← hq_def]; omega
      rw [hl, hr, hm1, hm] at h2
      exact h2
    exact hs_ne t₀ h1
  have hgpow : ∀ k : ℕ, spow g k = spow s (q - 1 + (k + 1)) := by
    intro k
    induction k with
    | zero =>
      rw [spow_zero]
      dsimp only [g]
      congr 1; omega
    | succ k ih =>
      rw [spow_succ, ih]
      dsimp only [g]
      rw [hspow_add, show q - 1 + (k + 1) + q + 1 = (q - 1 + (k + 2)) + q by omega, hq_def,
        hper_mul (t₀ + 1) (q - 1 + (k + 2)) (by omega)]
  have hgp : spow g (p - 1) = e := by
    rw [hgpow (p - 1), show q - 1 + (p - 1 + 1) = (q - 1) + 1 * p by omega,
      hper_mul 1 (q - 1) hq_ge]
  exact ⟨e, g, p, hp2, hee, heg, hge, hne, hgp⟩

/-- Evaluating a list of `m ≥ 1` choices from `{e, g}` (where `e^2 = e`, `eg = ge = g`, `g^p = e`)
depends only on the number of `g`-choices modulo `p`. -/
private theorem eval_cyclic_choices {M : Type*} [Monoid M] {e g : M} {p : ℕ} (hp : 2 ≤ p)
    (hee : e * e = e) (heg : e * g = g) (hge : g * e = g) (hgp : spow g (p - 1) = e)
    {m : ℕ} (hm : 0 < m) (z : BitString m) :
    let prod : M := (List.ofFn fun i : Fin m ↦ if z i then g else e).prod
    (hammingWeight z % p = 0 → prod = e) ∧ (hammingWeight z % p = 1 → prod = g) := by
  have hg_pow_mod : ∀ k : ℕ, g ^ k * e = if k % p = 0 then e else g ^ (k % p) * e := by
    intro k
    have hmul_p : g ^ p * e = e := by
      have hspow_eq : ∀ r : ℕ, g ^ (r + 1) = spow g r := by
        intro r
        induction r with
        | zero => simp [spow_zero]
        | succ r ih => rw [pow_succ, ih, spow_succ]
      have h1 : g ^ p = e := by
        have := hspow_eq (p - 1)
        rw [Nat.sub_add_cancel (by omega : 1 ≤ p)] at this
        rw [this, hgp]
      rw [h1, hee]
    have hred : ∀ q : ℕ, g ^ (q * p + k % p) * e = g ^ (k % p) * e := by
      intro q
      induction q with
      | zero => simp
      | succ q ih =>
        rw [show (q + 1) * p + k % p = q * p + k % p + p by ring, pow_add, mul_assoc, hmul_p, ih]
    have hdiv := Nat.div_add_mod k p
    have hkey : g ^ k * e = g ^ (k % p) * e := by
      conv_lhs => rw [← hdiv, mul_comm p (k / p)]
      exact hred (k / p)
    rw [hkey]
    split_ifs with h0
    · rw [h0, pow_zero, one_mul]
    · rfl
  have hcomm : ∀ r : ℕ, e * g ^ r = g ^ r * e := by
    intro r
    induction r with
    | zero => simp
    | succ r ihr =>
      calc e * g ^ (r + 1) = (e * g ^ r) * g := by rw [pow_succ, mul_assoc]
        _ = (g ^ r * e) * g := by rw [ihr]
        _ = g ^ r * (e * g) := by rw [mul_assoc]
        _ = g ^ r * (g * e) := by rw [heg, hge]
        _ = g ^ (r + 1) * e := by rw [pow_succ, mul_assoc]
  have hlist_prod : ∀ l : List Bool, l ≠ [] →
      (l.map fun b ↦ if b then g else e).prod = g ^ (l.count true) * e := by
    intro l hl
    induction l with
    | nil => exact absurd rfl hl
    | cons b bs ih =>
      cases bs with
      | nil =>
        cases b <;> simp [hge]
      | cons b' bs' =>
        have hbs : b' :: bs' ≠ [] := List.cons_ne_nil _ _
        rw [List.map_cons, List.prod_cons, ih hbs]
        cases b
        · have hcnt_f : (false :: b' :: bs').count true = (b' :: bs').count true :=
            List.count_cons_of_ne (by decide)
          simp only [Bool.false_eq_true, ↓reduceIte, hcnt_f]
          rw [← mul_assoc, hcomm, mul_assoc, hee]
        · simp only [↓reduceIte, List.count_cons_self, pow_succ', mul_assoc]
  have hmap_eq : (List.ofFn fun i : Fin m ↦ if z i then g else e) =
      (List.ofFn z).map fun b ↦ if b then g else e := by
    rw [List.map_ofFn]
    rfl
  have hne : List.ofFn z ≠ [] := by simp [List.ofFn_eq_nil_iff]; omega
  have hcnt : (List.ofFn z).count true = hammingWeight z := by
    rw [hammingWeight_eq]
    have hfilt : ∀ l : List Bool, l.count true = (l.filter (· == true)).length := by
      intro l
      induction l with
      | nil => rfl
      | cons b bs ih => cases b <;> simp [ih]
    have h1 : (List.ofFn z).count true = ((List.finRange m).filter fun i ↦ z i == true).length := by
      rw [hfilt, List.ofFn_eq_map, List.filter_map, List.length_map]
      rfl
    rw [h1]
    have h2 : (Finset.univ.filter fun i : Fin m ↦ z i = true) =
        ((List.finRange m).filter fun i ↦ z i == true).toFinset := by
      ext i; simp
    rw [h2, List.toFinset_card_of_nodup ((List.nodup_finRange m).filter _)]
  dsimp only
  rw [hmap_eq, hlist_prod (List.ofFn z) hne, hcnt, hg_pow_mod (hammingWeight z)]
  constructor
  · intro h0; simp [h0]
  · intro h1
    simp [h1, hge]

/-- Core algebraic-circuit step of Barrington–Compton–Straubing–Thérien: if a regular language `L`
over a finite alphabet belongs to `AC^0`, then its idempotent length-`d` subsemigroup is
aperiodic! -/
private theorem isAperiodic_powSubsemigroup_of_inAC0 {α : Type} [Fintype α]
    {L : _root_.Language α} (hreg : L.IsRegular) (hac0 : InAC0 L) :
    let _ : Finite L.SyntacticMonoid := (Language.IsRegular.iff_finite_syntacticMonoid L).mp hreg
    let _ : Fintype L.SyntacticMonoid := Fintype.ofFinite L.SyntacticMonoid
    let _ : DecidableEq L.SyntacticMonoid := Classical.decEq L.SyntacticMonoid
    let h : α → L.SyntacticMonoid := fun a ↦ L.homSyntacticMonoid (FreeMonoid.of a)
    ∃ (d : ℕ) (_ : 0 < d)
      (hclosed : ∀ x ∈ powSet h (d - 1), ∀ y ∈ powSet h (d - 1), x * y ∈ powSet h (d - 1)),
      IsAperiodicSemigroup (PowSubsemigroup h d hclosed) := by
  classical
  have hfinM : Finite L.SyntacticMonoid := (Language.IsRegular.iff_finite_syntacticMonoid L).mp hreg
  let _ : Fintype L.SyntacticMonoid := Fintype.ofFinite L.SyntacticMonoid
  let _ : DecidableEq L.SyntacticMonoid := Classical.decEq L.SyntacticMonoid
  let h : α → L.SyntacticMonoid := fun a ↦ L.homSyntacticMonoid (FreeMonoid.of a)
  obtain ⟨d, hd, hclosed⟩ := exists_idempotent_powSet h
  refine ⟨d, hd, hclosed, ?_⟩
  by_contra hnot
  have hfinS : Finite (PowSubsemigroup h d hclosed) := powSubsemigroup_finite h d hclosed
  obtain ⟨e, g, p, hp2, hee, heg, hge, hne, hgp⟩ :=
    exists_nontrivial_cyclic_of_not_aperiodic hnot
  obtain ⟨u, hulen, hu_hom⟩ := (mem_powSet_iff h (d - 1) g.val).mp g.mem
  obtain ⟨v, hvlen, hv_hom⟩ := (mem_powSet_iff h (d - 1) e.val).mp e.mem
  have hulen' : u.length = d := by omega
  have hvlen' : v.length = d := by omega
  have hhom_eq : ∀ w : List α, FreeMonoid.lift h (FreeMonoid.ofList w) =
      L.homSyntacticMonoid (FreeMonoid.ofList w) := by
    intro w
    induction w with
    | nil => simp
    | cons a ws ih =>
      rw [FreeMonoid.ofList_cons, map_mul, map_mul, ih]
      simp [h]
  rw [hhom_eq] at hu_hom hv_hom
  have hneq_val : L.homSyntacticMonoid (FreeMonoid.ofList u) ≠
      L.homSyntacticMonoid (FreeMonoid.ofList v) := by
    rw [hu_hom, hv_hom]
    exact fun heq ↦ hne (PowSubsemigroup.ext heq)
  have hnot_congr : ¬ L.MyhillCongruence.eq u v :=
    mt (Language.homSyntacticMonoid_iff_myhillCongruence (l := L)).mpr hneq_val
  have hdiff : ∃ x y : List α, ¬ (x ++ u ++ y ∈ L ↔ x ++ v ++ y ∈ L) := by
    by_contra hall
    push Not at hall
    exact hnot_congr hall
  obtain ⟨x, y, hxy⟩ := hdiff
  obtain ⟨k, hk, enc, hAC0⟩ := inAC0_iff.mp hac0
  obtain ⟨D, size, hsize, hcirc⟩ := ConstDepth.mem_iff.mp hAC0
  let b₀ : Bool := decide (x ++ v ++ y ∈ L)
  have hb₀_v : (x ++ v ++ y ∈ L) ↔ b₀ = true := by simp [b₀]
  have hb₀_u : (x ++ u ++ y ∈ L) ↔ (!b₀) = true := by
    cases hb : b₀
    · simp only [Bool.not_false, iff_true]
      have hnv : x ++ v ++ y ∉ L := fun h ↦ by
        have := hb₀_v.mp h; rw [hb] at this; cases this
      by_contra hnu; exact hxy ⟨fun h ↦ absurd h hnu, fun h ↦ absurd h hnv⟩
    · simp only [Bool.not_true, Bool.false_eq_true, iff_false]
      have hv : x ++ v ++ y ∈ L := hb₀_v.mpr hb
      intro hu; exact hxy ⟨fun _ ↦ hv, fun _ ↦ hu⟩
  let Nof (m : ℕ) : ℕ := (x.length + m * d + y.length) * k
  have hpoly : PolynomiallyBounded fun s ↦
      Nof ((s + p) * (16 * s + 1) ^ (D + 1)) + size (Nof ((s + p) * (16 * s + 1) ^ (D + 1))) := by
    have hlin : PolynomiallyBounded fun s ↦ Nof ((s + p) * (16 * s + 1) ^ (D + 1)) := by
      dsimp only [Nof]
      fun_prop
    exact hlin.add (hsize.comp hlin)
  obtain ⟨s, hs_lt, hs2⟩ := (hpoly.eventually_lt_two_pow.and (Filter.eventually_ge_atTop 2)).exists
  set m := (s + p) * (16 * s + 1) ^ (D + 1)
  have hm_pos : 0 < m := Nat.mul_pos (by omega) (by positivity)
  obtain ⟨C, hCcomp, hCdepth, hCsize⟩ := hcirc (Nof m)
  let wordOf (z : BitString m) : List α :=
    x ++ (List.ofFn fun i : Fin m ↦ if z i then u else v).flatten ++ y
  have hwordLen : ∀ z : BitString m, (wordOf z).length = x.length + m * d + y.length := by
    intro z
    simp only [wordOf, List.length_append, List.length_flatten, List.map_ofFn]
    have hsum : (List.ofFn (List.length ∘ fun i : Fin m ↦ if z i then u else v)).sum = m * d := by
      have heq : (List.length ∘ fun i : Fin m ↦ if z i then u else v) = fun _ ↦ d := by
        funext i; dsimp; split_ifs <;> assumption
      rw [heq, List.ofFn_const, List.sum_replicate, smul_eq_mul]
    rw [hsum]
  let encX := encodeWord enc x
  let encU := encodeWord enc u
  let encV := encodeWord enc v
  let encY := encodeWord enc y
  have hencX : encX.length = x.length * k := encodeWord_length enc x
  have hencU : encU.length = d * k := by rw [encodeWord_length, hulen']
  have hencV : encV.length = d * k := by rw [encodeWord_length, hvlen']
  have hencY : encY.length = y.length * k := encodeWord_length enc y
  let gMap : Fin (Nof m) → Bool ⊕ (Fin m × Bool) := fun j ↦
    if h1 : j.val < x.length * k then .inl (encX[j.val]'(by omega))
    else if h2 : j.val < (x.length + m * d) * k then
      let off := j.val - x.length * k
      let blk : Fin m := ⟨off / (d * k), by
        have : off < m * (d * k) := by
          have : (x.length + m * d) * k = x.length * k + m * (d * k) := by ring
          omega
        exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩
      let rem : ℕ := off % (d * k)
      have hrem : rem < d * k := Nat.mod_lt _ (Nat.mul_pos hd hk)
      let bu := encU[rem]'(by omega)
      let bv := encV[rem]'(by omega)
      if bu = bv then .inl bu
      else if bu = true then .inr (blk, false)
      else .inr (blk, true)
    else
      .inl (encY[j.val - (x.length + m * d) * k]'(by
        have : Nof m = (x.length + m * d) * k + y.length * k := by dsimp only [Nof]; ring
        have := j.isLt; omega))
  let Csub := substWires C gMap
  have hencWord : ∀ z : BitString m,
      encodeWord enc (wordOf z) =
        List.ofFn fun j : Fin (Nof m) ↦
          match gMap j with
          | .inl b => b
          | .inr (i, false) => z i
          | .inr (i, true) => !z i := by
    intro z
    have hlen_lhs : (encodeWord enc (wordOf z)).length = Nof m := by
      rw [encodeWord_length, hwordLen]
    refine List.ext_getElem (by rw [hlen_lhs, List.length_ofFn]) fun j hj1 hj2 ↦ ?_
    rw [List.getElem_ofFn]
    have hsplit : encodeWord enc (wordOf z) =
        encX ++ (List.ofFn fun i : Fin m ↦ if z i then encU else encV).flatten ++ encY := by
      have henc_flat : ∀ ls : List (List α),
          encodeWord enc ls.flatten = (ls.map (encodeWord enc)).flatten := by
        intro ls
        induction ls with
        | nil => exact encodeWord_nil enc
        | cons s ss ih =>
          rw [List.flatten_cons, encodeWord_append, ih, List.map_cons, List.flatten_cons]
      dsimp only [wordOf, encX, encU, encV, encY]
      rw [encodeWord_append, encodeWord_append, henc_flat, List.map_ofFn]
      congr 4
      funext i
      dsimp only [Function.comp_apply]
      split_ifs <;> rfl
    have hmid_len : (List.ofFn fun i : Fin m ↦ if z i then encU else encV).flatten.length =
        m * (d * k) := by
      rw [List.length_flatten, List.map_ofFn]
      have heq : (List.length ∘ fun i : Fin m ↦ if z i then encU else encV) = fun _ ↦ d * k := by
        funext i; dsimp; split_ifs <;> assumption
      rw [heq, List.ofFn_const, List.sum_replicate, smul_eq_mul]
    have hget_mid : ∀ (off : ℕ) (hoff : off < m * (d * k)),
        ((List.ofFn fun i : Fin m ↦ if z i then encU else encV).flatten)[off]'(by
          rw [hmid_len]; exact hoff) =
          (if z ⟨off / (d * k), Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩ then encU else encV)[
            off % (d * k)]'(by
              have hrem := Nat.mod_lt off (Nat.mul_pos hd hk)
              split_ifs <;> omega) := by
      intro off hoff
      have hdk : 0 < d * k := Nat.mul_pos hd hk
      have hdiv_lt : off / (d * k) < m := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
      have hmod_lt : off % (d * k) < d * k := Nat.mod_lt off hdk
      let blocks : List (List Bool) := List.ofFn fun i : Fin m ↦ if z i then encU else encV
      have hlen_all : ∀ l ∈ blocks, l.length = d * k := by
        intro l hl
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hl
        split_ifs <;> assumption
      have htake_drop : blocks = blocks.take (off / (d * k)) ++
          blocks[off / (d * k)]'(by simp [blocks, hdiv_lt]) :: blocks.drop (off / (d * k) + 1) := by
        have h1 := (List.take_append_drop (off / (d * k)) blocks).symm
        rwa [List.drop_eq_getElem_cons (by simp [blocks, hdiv_lt])] at h1
      have hflat_split : blocks.flatten = (blocks.take (off / (d * k))).flatten ++
          (blocks[off / (d * k)]'(by simp [blocks, hdiv_lt]) ++
            (blocks.drop (off / (d * k) + 1)).flatten) := by
        conv_lhs => rw [htake_drop]
        rw [List.flatten_append, List.flatten_cons]
      have hpre_len : (blocks.take (off / (d * k))).flatten.length = off / (d * k) * (d * k) := by
        rw [List.length_flatten]
        have hmap : (blocks.take (off / (d * k))).map List.length =
            List.replicate (off / (d * k)) (d * k) := by
          refine List.ext_getElem (by simp [blocks, le_of_lt hdiv_lt]) fun r hr1 hr2 ↦ ?_
          rw [List.getElem_map, List.getElem_take, List.getElem_replicate]
          exact hlen_all _ (List.getElem_mem _)
        rw [hmap, List.sum_replicate, smul_eq_mul]
      have hcongr : ∀ {l₁ l₂ : List Bool} (hl : l₁ = l₂) (i : ℕ)
          (h1 : i < l₁.length) (h2 : i < l₂.length), l₁[i]'h1 = l₂[i]'h2 := by
        rintro l₁ _ rfl _ _ _; rfl
      have hoff_eq : off - (blocks.take (off / (d * k))).flatten.length = off % (d * k) := by
        rw [hpre_len]
        have := Nat.div_add_mod off (d * k)
        have hmul : (d * k) * (off / (d * k)) = off / (d * k) * (d * k) := mul_comm _ _
        omega
      have hstep := hcongr hflat_split off (by rw [hmid_len]; exact hoff)
        (by rw [← hflat_split, hmid_len]; exact hoff)
      rw [hstep, List.getElem_append_right
        (by rw [hpre_len]; exact Nat.div_mul_le_self off (d * k))]
      have hblk_len : (blocks[off / (d * k)]'(by simp [blocks, hdiv_lt])).length = d * k :=
        hlen_all _ (List.getElem_mem _)
      rw [List.getElem_append_left (by omega)]
      simp only [blocks, List.getElem_ofFn]
      have hcongr2 : ∀ {l : List Bool} {i₁ i₂ : ℕ} (hi : i₁ = i₂)
          (h1 : i₁ < l.length) (h2 : i₂ < l.length), l[i₁]'h1 = l[i₂]'h2 := by
        rintro l i₁ _ rfl _ _; rfl
      exact hcongr2 hoff_eq _ _
    have hcongr : ∀ {l₁ l₂ : List Bool} (hl : l₁ = l₂) (i : ℕ)
        (h1 : i < l₁.length) (h2 : i < l₂.length), l₁[i]'h1 = l₂[i]'h2 := by
      rintro l₁ _ rfl _ _ _; rfl
    rw [hcongr hsplit j hj1 (by rw [← hsplit]; exact hj1)]
    dsimp only [gMap]
    by_cases h1 : j < x.length * k
    · simp only [h1, ↓reduceDIte]
      rw [List.getElem_append_left (by rw [List.length_append, hencX]; omega),
        List.getElem_append_left (by omega)]
    · by_cases h2 : j < (x.length + m * d) * k
      · simp only [h1, h2, ↓reduceDIte]
        have hlen12 :
            (encX ++ (List.ofFn fun i : Fin m ↦ if z i then encU else encV).flatten).length =
              (x.length + m * d) * k := by
          rw [List.length_append, hencX, hmid_len]; ring
        rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
        have hoff : j - x.length * k < m * (d * k) := by
          have : (x.length + m * d) * k = x.length * k + m * (d * k) := by ring
          omega
        have hsub : j - encX.length = j - x.length * k := by rw [hencX]
        have hcongr_idx : ∀ {l : List Bool} {i₁ i₂ : ℕ} (hi : i₁ = i₂)
            (h1 : i₁ < l.length) (h2 : i₂ < l.length), l[i₁]'h1 = l[i₂]'h2 := by
          rintro l i₁ _ rfl _ _; rfl
        rw [hcongr_idx hsub _ (by rw [hmid_len]; exact hoff), hget_mid (j - x.length * k) hoff]
        have hcase : ∀ (idx : Fin m) (bu bv : Bool),
            (if z idx = true then bu else bv) =
              match (if bu = bv then Sum.inl bu
                else if bu = true then Sum.inr (idx, false) else Sum.inr (idx, true)) with
              | .inl b => b
              | .inr (i, false) => z i
              | .inr (i, true) => !z i := by
          intro idx bu bv
          cases hzi : z idx <;> cases bu <;> cases bv <;> simp [hzi]
        have hif : (if z ⟨(j - x.length * k) / (d * k),
              Nat.div_lt_of_lt_mul (by linarith [mul_comm m (d * k)])⟩ = true
            then encU else encV)[(j - x.length * k) % (d * k)]'(by
              have := Nat.mod_lt (j - x.length * k) (Nat.mul_pos hd hk)
              split_ifs <;> omega) =
            if z ⟨(j - x.length * k) / (d * k),
                Nat.div_lt_of_lt_mul (by linarith [mul_comm m (d * k)])⟩ = true
            then encU[(j - x.length * k) % (d * k)]'(by
              have := Nat.mod_lt (j - x.length * k) (Nat.mul_pos hd hk); omega)
            else encV[(j - x.length * k) % (d * k)]'(by
              have := Nat.mod_lt (j - x.length * k) (Nat.mul_pos hd hk); omega) := by
          split_ifs <;> rfl
        rw [hif]
        exact hcase _ _ _
      · simp only [h1, h2, ↓reduceDIte]
        have hlen12 :
            (encX ++ (List.ofFn fun i : Fin m ↦ if z i then encU else encV).flatten).length =
              (x.length + m * d) * k := by
          rw [List.length_append, hencX, hmid_len]; ring
        rw [List.getElem_append_right (by omega)]
        have hcongr_idx : ∀ {l : List Bool} {i₁ i₂ : ℕ} (hi : i₁ = i₂)
            (h1 : i₁ < l.length) (h2 : i₂ < l.length), l[i₁]'h1 = l[i₂]'h2 := by
          rintro l i₁ _ rfl _ _; rfl
        exact hcongr_idx (by rw [hlen12]) _ _
  let f : BitString m → Bool := fun z ↦ decide (wordOf z ∈ L)
  have hCsub_comp : Csub.Computes Unbounded.interpretation (single f) := by
    intro z
    funext idx
    fin_cases idx
    change (substWires C gMap).eval Unbounded.interpretation z 0 = decide (wordOf z ∈ L)
    rw [eval_substWires]
    have hslice := congrFun (hCcomp (fun j : Fin (Nof m) ↦
      match gMap j with
      | .inl b => b
      | .inr (i, false) => z i
      | .inr (i, true) => !z i)) 0
    refine hslice.trans ?_
    rw [single_apply, Bool.eq_iff_iff, Language.slice_eq_true_iff, ← hencWord z, mem_encodeLang_iff,
      decide_eq_true_eq]
    have hinj := encodeWord_injective hk enc
    exact ⟨fun ⟨w', hw', heq⟩ ↦ hinj heq ▸ hw', fun hw ↦ ⟨wordOf z, hw, rfl⟩⟩
  have hhom_wordOf : ∀ z : BitString m,
      L.homSyntacticMonoid (FreeMonoid.ofList (wordOf z)) =
        L.homSyntacticMonoid (FreeMonoid.ofList x) *
          (List.ofFn fun i : Fin m ↦ if z i then g.val else e.val).prod *
          L.homSyntacticMonoid (FreeMonoid.ofList y) := by
    intro z
    simp only [wordOf, FreeMonoid.ofList_append, map_mul]
    congr 2
    have hflat : ∀ l : List (List α),
        L.homSyntacticMonoid (FreeMonoid.ofList l.flatten) =
          (l.map fun s ↦ L.homSyntacticMonoid (FreeMonoid.ofList s)).prod := by
      intro l
      induction l with
      | nil => simp
      | cons s ss ih =>
        rw [List.flatten_cons, FreeMonoid.ofList_append, map_mul, ih, List.map_cons, List.prod_cons]
    rw [hflat, List.map_ofFn]
    congr 2
    funext i
    dsimp only [Function.comp_apply]
    split_ifs
    · exact hu_hom
    · exact hv_hom
  have hee_val : e.val * e.val = e.val := congrArg PowSubsemigroup.val hee
  have heg_val : e.val * g.val = g.val := congrArg PowSubsemigroup.val heg
  have hge_val : g.val * e.val = g.val := congrArg PowSubsemigroup.val hge
  have hgp_val : spow g.val (p - 1) = e.val := by
    have hspow_val : ∀ r : ℕ, (spow g r).val = spow g.val r := by
      intro r
      induction r with
      | zero => rw [spow_zero, spow_zero]
      | succ r ih => rw [spow_succ, spow_succ, ← ih]; rfl
    rw [← hspow_val (p - 1), hgp]
  have hf0 : ∀ z : BitString m, hammingWeight z % p = 0 → f z = b₀ := by
    intro z hz
    have hprod := (eval_cyclic_choices hp2 hee_val heg_val hge_val hgp_val hm_pos z).1 hz
    have hhom : L.homSyntacticMonoid (FreeMonoid.ofList (wordOf z)) =
        L.homSyntacticMonoid (FreeMonoid.ofList (x ++ v ++ y)) := by
      rw [hhom_wordOf z, hprod, FreeMonoid.ofList_append, FreeMonoid.ofList_append,
        map_mul, map_mul, hv_hom]
    have hcongr := (Language.homSyntacticMonoid_iff_myhillCongruence (l := L)).mp hhom
    have hmem : wordOf z ∈ L ↔ x ++ v ++ y ∈ L := by
      have := hcongr [] []
      simpa using this
    simp [f, hmem, b₀]
  have hf1 : ∀ z : BitString m, hammingWeight z % p = 1 → f z = !b₀ := by
    intro z hz
    have hprod := (eval_cyclic_choices hp2 hee_val heg_val hge_val hgp_val hm_pos z).2 hz
    have hhom : L.homSyntacticMonoid (FreeMonoid.ofList (wordOf z)) =
        L.homSyntacticMonoid (FreeMonoid.ofList (x ++ u ++ y)) := by
      rw [hhom_wordOf z, hprod, FreeMonoid.ofList_append, FreeMonoid.ofList_append,
        map_mul, map_mul, hu_hom]
    have hcongr := (Language.homSyntacticMonoid_iff_myhillCongruence (l := L)).mp hhom
    have hmem : wordOf z ∈ L ↔ x ++ u ++ y ∈ L := by
      have := hcongr [] []
      simpa using this
    dsimp only [f]
    cases hb : b₀
    · simp only [Bool.not_false, decide_eq_true_eq, hmem]
      exact hb₀_u.mpr (by simp [hb])
    · simp only [Bool.not_true, decide_eq_false_iff_not, hmem]
      intro hu
      have := hb₀_u.mp hu
      simp [hb] at this
  have hdepth_le : Csub.depth ≤ D + 1 :=
    (depth_substWires_le C gMap).trans (Nat.add_le_add_right hCdepth 1)
  have hm_ge : (s + p) * (16 * s + 1) ^ Csub.depth ≤ m :=
    Nat.mul_le_mul_left (s + p) (Nat.pow_le_pow_right (by omega) hdepth_le)
  have hlb := two_pow_le_size_of_computes_mod_p hp2 hf0 hf1 hCsub_comp hs2 hm_ge
  have hub : Csub.size ≤ Nof m + size (Nof m) :=
    (size_substWires_le C gMap).trans (Nat.add_le_add_left hCsize _)
  omega

/-! ### 4. Lifting `d`-Block Pure LTL to `LTL(Mod)` and Corollary 1 -/

/-- `k`-fold next operator `X^k φ`. -/
private def nextPow {α : Type*} : ℕ → LTLMon α → LTLMon α
  | 0, φ => φ
  | k + 1, φ => .next (nextPow k φ)

private theorem sat_nextPow {α : Type*} (w : List α) (hw : w ≠ []) (k : ℕ) (φ : LTLMon α) :
    ∀ i : Fin w.length,
      LTLMon.Sat w hw i (nextPow k φ) ↔
        ∃ h : i.val + k < w.length, LTLMon.Sat w hw ⟨i.val + k, h⟩ φ := by
  induction k with
  | zero =>
    intro i
    simp [nextPow, i.isLt]
  | succ k ih =>
    intro i
    simp only [nextPow, LTLMon.sat_next, ih]
    constructor
    · rintro ⟨hi1, hk, hsat⟩
      refine ⟨by omega, ?_⟩
      convert hsat using 1
      ext; dsimp; omega
    · rintro ⟨hk, hsat⟩
      refine ⟨by omega, by omega, ?_⟩
      convert hsat using 1
      ext; dsimp; omega

/-- Formula holding at position `i` iff `i % d = 0` and `i + d ≤ w.length`. -/
private def isBlockStart {α : Type*} (d : ℕ) : LTLMon α :=
  LTLMon.and (.numPred (modNumPred d 0)) (nextPow (d - 1) .top)

private theorem sat_isBlockStart {α : Type*} {d : ℕ} (hd : 0 < d) (w : List α) (hw : w ≠ [])
    (i : Fin w.length) :
    LTLMon.Sat w hw i (isBlockStart d) ↔ i.val % d = 0 ∧ i.val + d ≤ w.length := by
  simp only [isBlockStart, LTLMon.sat_and, LTLMon.sat_numPred, modNumPred_eval, decide_eq_true_eq,
    sat_nextPow, LTLMon.sat_top, Fin.val_castSucc]
  constructor
  · rintro ⟨hmod, hlt, _⟩; exact ⟨hmod, by omega⟩
  · rintro ⟨hmod, hle⟩; exact ⟨hmod, by omega, trivial⟩

/-- Extract the list of `w.length / d` consecutive length-`d` blocks of `w`. -/
private def wordBlocks {α : Type*} (d : ℕ) (w : List α) : List (Fin d → α) :=
  List.ofFn fun q : Fin (w.length / d) ↦ fun r : Fin d ↦
    w[q.val * d + r.val]'(by
      have h1 : (q.val + 1) * d ≤ (w.length / d) * d := Nat.mul_le_mul_right d q.isLt
      have h2 : (w.length / d) * d ≤ w.length := Nat.div_mul_le_self w.length d
      have h3 : r.val < d := r.isLt
      have h4 : (q.val + 1) * d = q.val * d + d := by ring
      omega)

private theorem wordBlocks_length {α : Type*} (d : ℕ) (w : List α) :
    (wordBlocks d w).length = w.length / d := by
  simp [wordBlocks]

private theorem wordBlocks_flatten_eq_take {α : Type*} {d : ℕ} (hd : 0 < d) (w : List α) :
    ((wordBlocks d w).map List.ofFn).flatten = w.take ((w.length / d) * d) := by
  have hlen : ((wordBlocks d w).map List.ofFn).flatten.length = (w.length / d) * d := by
    rw [List.length_flatten, List.map_map]
    have hmap : (wordBlocks d w).map (List.length ∘ List.ofFn) =
        List.replicate (w.length / d) d := by
      refine List.ext_getElem (by simp [wordBlocks]) fun q hq1 hq2 ↦ ?_
      simp [wordBlocks]
    rw [hmap, List.sum_replicate, smul_eq_mul]
  refine List.ext_getElem
    (by rw [hlen, List.length_take, Nat.min_eq_left (Nat.div_mul_le_self _ _)])
    fun j hj1 hj2 ↦ ?_
  rw [List.getElem_take]
  have hj_lt : j < (w.length / d) * d := by rwa [hlen] at hj1
  have hq : j / d < w.length / d := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
  have hr : j % d < d := Nat.mod_lt j hd
  let bs : List (List α) := (wordBlocks d w).map List.ofFn
  have hblen : ∀ l ∈ bs, l.length = d := by
    intro l hl
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hl
    simp
  have hsplit : bs = bs.take (j / d) ++ bs[j / d]'(by simp [bs, wordBlocks, hq]) ::
      bs.drop (j / d + 1) := by
    have h1 := (List.take_append_drop (j / d) bs).symm
    rwa [List.drop_eq_getElem_cons (by simp [bs, wordBlocks, hq])] at h1
  have hflat : bs.flatten = (bs.take (j / d)).flatten ++
      (bs[j / d]'(by simp [bs, wordBlocks, hq]) ++ (bs.drop (j / d + 1)).flatten) := by
    conv_lhs => rw [hsplit]
    rw [List.flatten_append, List.flatten_cons]
  have hpre : (bs.take (j / d)).flatten.length = (j / d) * d := by
    rw [List.length_flatten]
    have hmap : (bs.take (j / d)).map List.length = List.replicate (j / d) d := by
      refine List.ext_getElem (by simp [bs, wordBlocks, le_of_lt hq]) fun r hr1 hr2 ↦ ?_
      rw [List.getElem_map, List.getElem_take, List.getElem_replicate]
      exact hblen _ (List.getElem_mem _)
    rw [hmap, List.sum_replicate, smul_eq_mul]
  have hcongr : ∀ {l₁ l₂ : List α} (hl : l₁ = l₂) (i : ℕ)
      (h1 : i < l₁.length) (h2 : i < l₂.length), l₁[i]'h1 = l₂[i]'h2 := by
    rintro l₁ _ rfl _ _ _; rfl
  rw [hcongr hflat j hj1 (by rw [← hflat]; exact hj1),
    List.getElem_append_right (by rw [hpre]; exact Nat.div_mul_le_self j d)]
  have hmod_eq : j - (bs.take (j / d)).flatten.length = j % d := by
    rw [hpre]
    have := Nat.div_add_mod j d
    have hmul : d * (j / d) = (j / d) * d := mul_comm _ _
    omega
  have hcur_len : (bs[j / d]'(by simp [bs, wordBlocks, hq])).length = d :=
    hblen _ (List.getElem_mem _)
  rw [List.getElem_append_left (by omega)]
  simp only [bs, wordBlocks, List.getElem_map, List.getElem_ofFn]
  have hidx_eq : (j / d) * d + (j - (bs.take (j / d)).flatten.length) = j := by
    rw [hmod_eq]
    have := Nat.div_add_mod j d
    have hmul : d * (j / d) = (j / d) * d := mul_comm _ _
    omega
  have hcongr2 : ∀ {i₁ i₂ : ℕ} (hi : i₁ = i₂) (h1 : i₁ < w.length) (h2 : i₂ < w.length),
      w[i₁]'h1 = w[i₂]'h2 := by
    rintro i₁ _ rfl _ _; rfl
  exact hcongr2 hidx_eq _ _

/-- Lift a pure `LTLMon (Fin d → α)` formula to `LTLMon α` via `modNumPred d 0`. -/
private def liftMod {α : Type*} (d : ℕ) : LTLMon (Fin d → α) → LTLMon α
  | .letter b => LTLMon.bigAnd ((List.finRange d).map fun r ↦ nextPow r.val (.letter (b r)))
  | .numPred _ => .bot
  | .bot => .bot
  | .not φ => .not (liftMod d φ)
  | .or φ ψ => .or (liftMod d φ) (liftMod d ψ)
  | .next φ => nextPow d (LTLMon.and (isBlockStart d) (liftMod d φ))
  | .untilOp φ ψ =>
      .untilOp (LTLMon.imp (isBlockStart d) (liftMod d φ))
        (LTLMon.and (isBlockStart d) (liftMod d ψ))

private theorem sat_liftMod {α : Type*} {d : ℕ} (hd : 0 < d) (w : List α) (hw : w ≠ [])
    (hdw : d ≤ w.length) (φ : LTLMon (Fin d → α)) (hp : φ.IsPure) :
    have hbw : wordBlocks d w ≠ [] := by
      rw [ne_eq, ← List.length_eq_zero_iff, wordBlocks_length]
      have : 1 ≤ w.length / d := (Nat.le_div_iff_mul_le hd).mpr (by simpa using hdw)
      omega
    ∀ q : Fin (wordBlocks d w).length,
      LTLMon.Sat w hw ⟨q.val * d, by
          have hq : q.val < w.length / d := by simpa [wordBlocks_length] using q.isLt
          have h1 : (q.val + 1) * d ≤ (w.length / d) * d := Nat.mul_le_mul_right d hq
          have h2 : (w.length / d) * d ≤ w.length := Nat.div_mul_le_self _ _
          have h3 : (q.val + 1) * d = q.val * d + d := by ring
          omega⟩ (liftMod d φ) ↔
        LTLMon.Sat (wordBlocks d w) hbw q φ := by
  intro hbw
  induction φ with
  | letter b =>
    intro q
    simp only [liftMod, LTLMon.sat_bigAnd, List.mem_map, List.mem_finRange, true_and,
      forall_exists_index, forall_apply_eq_imp_iff, sat_nextPow, LTLMon.sat_letter]
    have hq_lt : q.val < w.length / d := by simpa [wordBlocks_length] using q.isLt
    have hblk_get : (wordBlocks d w)[q] = fun r : Fin d ↦
        w[q.val * d + r.val]'(by
          have h1 : (q.val + 1) * d ≤ (w.length / d) * d := Nat.mul_le_mul_right d hq_lt
          have h2 : (w.length / d) * d ≤ w.length := Nat.div_mul_le_self _ _
          have h3 : r.val < d := r.isLt
          have h4 : (q.val + 1) * d = q.val * d + d := by ring
          omega) := by
      change (wordBlocks d w)[q.val] = _
      simp [wordBlocks]
    rw [hblk_get, funext_iff]
    constructor
    · intro hall r
      obtain ⟨_, heq⟩ := hall r
      exact heq
    · intro hall r
      have hlt : q.val * d + r.val < w.length := by
        have h1 : (q.val + 1) * d ≤ (w.length / d) * d := Nat.mul_le_mul_right d hq_lt
        have h2 : (w.length / d) * d ≤ w.length := Nat.div_mul_le_self _ _
        have h3 : r.val < d := r.isLt
        have h4 : (q.val + 1) * d = q.val * d + d := by ring
        omega
      exact ⟨hlt, hall r⟩
  | numPred _ => exact False.elim hp
  | bot => intro q; simp [liftMod]
  | not φ ih => intro q; simp [liftMod, ih hp q]
  | or φ ψ ih₁ ih₂ => intro q; simp [liftMod, ih₁ hp.1 q, ih₂ hp.2 q]
  | next φ ih =>
    intro q
    simp only [liftMod, sat_nextPow, LTLMon.sat_and, sat_isBlockStart hd, LTLMon.sat_next]
    constructor
    · rintro ⟨hlt, ⟨_, hle⟩, hsat⟩
      have hq1 : q.val + 1 < (wordBlocks d w).length := by
        conv_rhs => rw [wordBlocks_length]
        have hmul : (q.val + 2) * d ≤ w.length := by
          have : (q.val + 2) * d = q.val * d + d + d := by ring
          omega
        exact (Nat.le_div_iff_mul_le hd).mpr hmul
      refine ⟨hq1, (ih hp ⟨q.val + 1, hq1⟩).mp ?_⟩
      convert hsat using 1
      ext; dsimp; ring
    · rintro ⟨hq1, hsat⟩
      have hq1' : q.val + 1 < w.length / d := by simpa [wordBlocks_length] using hq1
      have hle : (q.val + 1) * d + d ≤ w.length := by
        have h1 : (q.val + 2) * d ≤ (w.length / d) * d := Nat.mul_le_mul_right d hq1'
        have h2 : (w.length / d) * d ≤ w.length := Nat.div_mul_le_self _ _
        have h3 : (q.val + 2) * d = (q.val + 1) * d + d := by ring
        omega
      have hmul_eq : q.val * d + d = (q.val + 1) * d := by ring
      refine ⟨by omega, ⟨by rw [hmul_eq]; exact Nat.mul_mod_left _ _, by omega⟩, ?_⟩
      have h := (ih hp ⟨q.val + 1, hq1⟩).mpr hsat
      convert h using 1
      ext; dsimp; ring
  | untilOp φ ψ ih₁ ih₂ =>
    intro q
    simp only [liftMod, LTLMon.sat_untilOp, LTLMon.sat_imp, LTLMon.sat_and, sat_isBlockStart hd]
    constructor
    · rintro ⟨j, hqj, ⟨⟨hjmod, hjle⟩, hjsat⟩, hall⟩
      have hj_eq : (j.val / d) * d = j.val := by
        have := Nat.div_add_mod j.val d
        have hmul : d * (j.val / d) = (j.val / d) * d := mul_comm _ _
        omega
      have hjq_lt : j.val / d < (wordBlocks d w).length := by
        rw [wordBlocks_length]
        have : (j.val / d + 1) * d ≤ w.length := by
          have h1 : (j.val / d + 1) * d = (j.val / d) * d + d := by ring
          omega
        exact (Nat.le_div_iff_mul_le hd).mpr this
      have hqj' : q.val * d ≤ j.val := hqj
      have hq_le : q ≤ ⟨j.val / d, hjq_lt⟩ := by
        refine Fin.le_def.mpr ?_
        dsimp
        exact (Nat.le_div_iff_mul_le hd).mpr hqj'
      refine ⟨⟨j.val / d, hjq_lt⟩, hq_le,
        (ih₂ hp.2 ⟨j.val / d, hjq_lt⟩).mp (by convert hjsat using 1; exact Fin.ext hj_eq),
        fun r hqr hrj ↦ ?_⟩
      have hr_lt : r.val < w.length / d := by simpa [wordBlocks_length] using r.isLt
      have hr_le : r.val * d + d ≤ w.length := by
        have h1 : (r.val + 1) * d ≤ (w.length / d) * d := Nat.mul_le_mul_right d hr_lt
        have h2 : (w.length / d) * d ≤ w.length := Nat.div_mul_le_self _ _
        have h3 : (r.val + 1) * d = r.val * d + d := by ring
        omega
      have hr_pos_lt : r.val * d < w.length := by omega
      have hqr' : q.val ≤ r.val := hqr
      have hrj' : r.val < j.val / d := hrj
      have hpos_ge : q.val * d ≤ r.val * d := Nat.mul_le_mul_right d hqr'
      have hpos_lt : r.val * d < j.val := by
        have h1 : r.val * d < (j.val / d) * d := Nat.mul_lt_mul_of_pos_right hrj' hd
        omega
      exact (ih₁ hp.1 r).mp (hall ⟨r.val * d, hr_pos_lt⟩ (Fin.le_def.mpr hpos_ge)
        (Fin.lt_def.mpr hpos_lt) ⟨Nat.mul_mod_left r.val d, hr_le⟩)
    · rintro ⟨j, hqj, hjsat, hall⟩
      have hj_lt : j.val < w.length / d := by simpa [wordBlocks_length] using j.isLt
      have hj_le : j.val * d + d ≤ w.length := by
        have h1 : (j.val + 1) * d ≤ (w.length / d) * d := Nat.mul_le_mul_right d hj_lt
        have h2 : (w.length / d) * d ≤ w.length := Nat.div_mul_le_self _ _
        have h3 : (j.val + 1) * d = j.val * d + d := by ring
        omega
      have hqj' : q.val ≤ j.val := hqj
      refine ⟨⟨j.val * d, by omega⟩, Fin.le_def.mpr (Nat.mul_le_mul_right d hqj'),
        ⟨⟨Nat.mul_mod_left j.val d, hj_le⟩, (ih₂ hp.2 j).mpr hjsat⟩,
        fun k hqk hkj ⟨hkmod, hkle⟩ ↦ ?_⟩
      have hk_eq : (k.val / d) * d = k.val := by
        have := Nat.div_add_mod k.val d
        have hmul : d * (k.val / d) = (k.val / d) * d := mul_comm _ _
        omega
      have hkq_lt : k.val / d < (wordBlocks d w).length := by
        rw [wordBlocks_length]
        have : (k.val / d + 1) * d ≤ w.length := by
          have h1 : (k.val / d + 1) * d = (k.val / d) * d + d := by ring
          omega
        exact (Nat.le_div_iff_mul_le hd).mpr this
      have hqk' : q.val * d ≤ k.val := hqk
      have hkj' : k.val < j.val * d := hkj
      have hq_le : q ≤ ⟨k.val / d, hkq_lt⟩ :=
        Fin.le_def.mpr ((Nat.le_div_iff_mul_le hd).mpr hqk')
      have hk_lt : (⟨k.val / d, hkq_lt⟩ : Fin (wordBlocks d w).length) < j := by
        refine Fin.lt_def.mpr ?_
        dsimp
        exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])
      have hsat := (ih₁ hp.1 ⟨k.val / d, hkq_lt⟩).mpr (hall ⟨k.val / d, hkq_lt⟩ hq_le hk_lt)
      convert hsat using 1
      exact Fin.ext hk_eq.symm

/-- Exact-word `LTLMon α` formula matching a fixed nonempty word `u`. -/
private def exactWordLTL {α : Type*} (u : List α) : LTLMon α :=
  LTLMon.and
    (LTLMon.bigAnd ((List.finRange u.length).map fun r ↦ nextPow r.val (.letter u[r])))
    (nextPow (u.length - 1) LTLMon.isLast)

private theorem sat_exactWordLTL {α : Type*} (u : List α) (hu : u ≠ []) (w : List α) (hw : w ≠ []) :
    LTLMon.Sat w hw ⟨0, List.length_pos_of_ne_nil hw⟩ (exactWordLTL u) ↔ w = u := by
  have hupos : 0 < u.length := List.length_pos_of_ne_nil hu
  simp only [exactWordLTL, LTLMon.sat_and, LTLMon.sat_bigAnd, List.mem_map, List.mem_finRange,
    true_and, forall_exists_index, forall_apply_eq_imp_iff, sat_nextPow, LTLMon.sat_letter,
    LTLMon.sat_isLast, Nat.zero_add]
  constructor
  · rintro ⟨hlets, hlt, hlast⟩
    have hlen : w.length = u.length := by omega
    refine List.ext_getElem hlen fun j hj1 hj2 ↦ ?_
    obtain ⟨_, heq⟩ := hlets ⟨j, hj2⟩
    exact heq
  · rintro rfl
    exact ⟨fun r ↦ ⟨r.isLt, rfl⟩, by omega, by omega⟩

/-- Suffix-remainder matcher for `d ≤ w.length`: checks `w.length % d = r` and
`w.drop ((w.length / d) * d) = List.ofFn u`. -/
private def remSuffixLTL {α : Type*} (d : ℕ) (r : Fin d) (u : Fin r.val → α) : LTLMon α :=
  if r.val = 0 then
    LTLMon.eventually (LTLMon.and (.numPred (modNumPred d (d - 1))) LTLMon.isLast)
  else
    LTLMon.eventually
      (LTLMon.and (.numPred (modNumPred d 0))
        (LTLMon.and
          (LTLMon.bigAnd ((List.finRange r.val).map fun j ↦ nextPow j.val (.letter (u j))))
          (nextPow (r.val - 1) LTLMon.isLast)))

private theorem sat_remSuffixLTL {α : Type*} {d : ℕ} (hd : 0 < d) (r : Fin d) (u : Fin r.val → α)
    (w : List α) (hw : w ≠ []) :
    LTLMon.Sat w hw ⟨0, List.length_pos_of_ne_nil hw⟩ (remSuffixLTL d r u) ↔
      w.length % d = r.val ∧ w.drop ((w.length / d) * d) = List.ofFn u := by
  have hwpos : 0 < w.length := List.length_pos_of_ne_nil hw
  unfold remSuffixLTL
  split_ifs with hr0
  · simp only [LTLMon.sat_eventually, LTLMon.sat_and, LTLMon.sat_numPred, modNumPred_eval,
      decide_eq_true_eq, LTLMon.sat_isLast, Fin.val_castSucc]
    constructor
    · rintro ⟨j, _, hjmod, hjlast⟩
      have hjv : j.val = w.length - 1 := by omega
      rw [hjv] at hjmod
      have hmod0 : w.length % d = 0 := by
        have h1 : (w.length - 1 + 1) % d = ((w.length - 1) % d + 1) % d := by simp [Nat.add_mod]
        rw [Nat.sub_add_cancel hwpos, hjmod, Nat.sub_add_cancel hd, Nat.mod_self] at h1
        exact h1
      refine ⟨by omega, ?_⟩
      have hfull : (w.length / d) * d = w.length := by
        have := Nat.div_add_mod w.length d
        have hmul : d * (w.length / d) = (w.length / d) * d := mul_comm _ _
        omega
      rw [hfull, List.drop_length]
      refine List.ext_getElem (by simp [hr0]) fun j hj _ ↦ by simp at hj
    · rintro ⟨hmod, _⟩
      have hmod0 : w.length % d = 0 := by omega
      refine ⟨⟨w.length - 1, by omega⟩, Fin.le_def.mpr (Nat.zero_le _), ?_, by dsimp; omega⟩
      dsimp only
      have hdiv : w.length = (w.length / d) * d := by
        have := Nat.div_add_mod w.length d
        have hmul : d * (w.length / d) = (w.length / d) * d := mul_comm _ _
        omega
      have hqpos : 0 < w.length / d := by
        by_contra h0
        have hq0 : w.length / d = 0 := Nat.eq_zero_of_not_pos h0
        rw [hq0, zero_mul] at hdiv
        omega
      have hsub : w.length - 1 = (w.length / d - 1) * d + (d - 1) := by
        conv_lhs => rw [hdiv]
        rw [Nat.sub_mul, one_mul]
        have : d ≤ (w.length / d) * d := Nat.le_mul_of_pos_left d hqpos
        omega
      rw [hsub, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  · simp only [LTLMon.sat_eventually, LTLMon.sat_and, LTLMon.sat_numPred, modNumPred_eval,
      decide_eq_true_eq, LTLMon.sat_bigAnd, List.mem_map, List.mem_finRange, true_and,
      forall_exists_index, forall_apply_eq_imp_iff, sat_nextPow, LTLMon.sat_letter,
      LTLMon.sat_isLast, Fin.val_castSucc]
    constructor
    · rintro ⟨j, _, hjmod, hlets, hlt, hlast⟩
      have hjv : j.val + r.val = w.length := by omega
      have hmod : w.length % d = r.val := by
        rw [← hjv, Nat.add_mod, hjmod, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt r.isLt]
      have hdiv : (w.length / d) * d = j.val := by
        have := Nat.div_add_mod w.length d
        have hmul : d * (w.length / d) = (w.length / d) * d := mul_comm _ _
        omega
      refine ⟨hmod, ?_⟩
      refine List.ext_getElem (by rw [List.length_drop, List.length_ofFn]; omega) fun k hk1 hk2 ↦ ?_
      rw [List.getElem_drop, List.getElem_ofFn]
      have hk_r : k < r.val := by simpa using hk2
      obtain ⟨_, heq⟩ := hlets ⟨k, hk_r⟩
      have hcongr : ∀ {i₁ i₂ : ℕ} (hi : i₁ = i₂) (h1 : i₁ < w.length) (h2 : i₂ < w.length),
          w[i₁]'h1 = w[i₂]'h2 := by
        rintro i₁ _ rfl _ _; rfl
      have hidx : (w.length / d) * d + k = j.val + k := congrArg (· + k) hdiv
      exact (hcongr hidx _ _).trans heq
    · rintro ⟨hmod, hdrop⟩
      have hdiv_eq : (w.length / d) * d + r.val = w.length := by
        have := Nat.div_add_mod w.length d
        have hmul : d * (w.length / d) = (w.length / d) * d := mul_comm _ _
        omega
      have hjlt : (w.length / d) * d < w.length := by omega
      refine ⟨⟨(w.length / d) * d, hjlt⟩, Fin.le_def.mpr (Nat.zero_le _),
        Nat.mul_mod_left _ _, fun k ↦ ⟨by dsimp; omega, ?_⟩, by dsimp; omega, by dsimp; omega⟩
      have hget := congrArg (fun l : List α ↦ l[k.val]?) hdrop
      simp only [List.getElem?_drop, List.getElem?_ofFn, k.isLt, ↓reduceDIte] at hget
      rw [List.getElem?_eq_getElem (by omega)] at hget
      exact Option.some.inj hget

/-- Universe-0 core of Barrington–Compton–Straubing–Thérien (`Regular ∩ AC^0 ⊆ LTL(Mod)`). -/
private theorem regular_ac0_ltlMon_type0 {α : Type} [Finite α] {L : _root_.Language α}
    (hreg : L.IsRegular) (hac0 : InAC0 L) :
    ∃ φ : LTLMon α, ∀ (w : List α) (hw : w ≠ []),
      w ∈ L ↔ LTLMon.Sat w hw ⟨0, List.length_pos_of_ne_nil hw⟩ φ := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  have hfinM : Finite L.SyntacticMonoid := (Language.IsRegular.iff_finite_syntacticMonoid L).mp hreg
  let _ : Fintype L.SyntacticMonoid := Fintype.ofFinite L.SyntacticMonoid
  let _ : DecidableEq L.SyntacticMonoid := Classical.decEq L.SyntacticMonoid
  let h : α → L.SyntacticMonoid := fun a ↦ L.homSyntacticMonoid (FreeMonoid.of a)
  obtain ⟨d, hd, hclosed, haper⟩ := isAperiodic_powSubsemigroup_of_inAC0 hreg hac0
  let S := PowSubsemigroup h d hclosed
  have hfinS : Finite S := powSubsemigroup_finite h d hclosed
  let _ : Fintype S := Fintype.ofFinite S
  have hhom_eq : ∀ w : List α, FreeMonoid.lift h (FreeMonoid.ofList w) =
      L.homSyntacticMonoid (FreeMonoid.ofList w) := by
    intro w
    induction w with
    | nil => simp
    | cons a ws ih => rw [FreeMonoid.ofList_cons, map_mul, map_mul, ih]; simp [h]
  let hblk : (Fin d → α) → S := fun b ↦
    ⟨L.homSyntacticMonoid (FreeMonoid.ofList (List.ofFn b)),
      (mem_powSet_iff h (d - 1) _).mpr
        ⟨List.ofFn b, by simp; omega, hhom_eq (List.ofFn b)⟩⟩
  have hwilke : ∀ s : S, ∃ Φ : LTLMon (Fin d → α), Φ.IsPure ∧
      ∀ (bs : List (Fin d → α)) (hbs : bs ≠ []),
        LTLMon.Sat bs hbs ⟨0, List.length_pos_of_ne_nil hbs⟩ Φ ↔ evalSemigroup hblk bs hbs = s :=
    fun s ↦ wilke_aperiodic_monoid haper hblk s
  choose Φ hΦ_pure hΦ_sat using hwilke
  have heval_blocks : ∀ (w : List α) (hdw : d ≤ w.length) (hbw : wordBlocks d w ≠ []),
      (evalSemigroup hblk (wordBlocks d w) hbw).val =
        L.homSyntacticMonoid (FreeMonoid.ofList (w.take ((w.length / d) * d))) := by
    intro w hdw hbw
    rw [← wordBlocks_flatten_eq_take hd w]
    have hflat : ∀ (bs : List (Fin d → α)) (hbs : bs ≠ []),
        (evalSemigroup hblk bs hbs).val =
          L.homSyntacticMonoid (FreeMonoid.ofList (bs.map List.ofFn).flatten) := by
      intro bs hbs
      induction bs with
      | nil => exact absurd rfl hbs
      | cons b bs' ih =>
        cases bs' with
        | nil => simp [evalSemigroup_singleton, hblk]
        | cons b' bs'' =>
          have hne : b' :: bs'' ≠ [] := List.cons_ne_nil _ _
          rw [evalSemigroup_cons hblk b hne]
          change (hblk b).val * (evalSemigroup hblk (b' :: bs'') hne).val = _
          rw [ih hne, List.map_cons, List.flatten_cons, FreeMonoid.ofList_append, map_mul]
          rfl
    exact hflat (wordBlocks d w) hbw
  have hmem_of_hom : ∀ u v : List α,
      L.homSyntacticMonoid (FreeMonoid.ofList u) = L.homSyntacticMonoid (FreeMonoid.ofList v) →
        (u ∈ L ↔ v ∈ L) := by
    intro u v heq
    have hcongr := (Language.homSyntacticMonoid_iff_myhillCongruence (l := L)).mp heq
    have := hcongr [] []
    simpa using this
  -- Short words: `1 ≤ w.length < d`
  let shortFormulas : List (LTLMon α) :=
    (List.finRange d).flatMap fun l ↦
      if l.val = 0 then []
      else ((Finset.univ : Finset (Fin l.val → α)).toList.filter fun u ↦
        decide (List.ofFn u ∈ L)).map fun u ↦ exactWordLTL (List.ofFn u)
  -- Long words: `d ≤ w.length`
  let longFormulas : List (LTLMon α) :=
    (List.finRange d).flatMap fun r ↦
      (Finset.univ : Finset (Fin r.val → α)).toList.flatMap fun u ↦
        ((Finset.univ : Finset S).toList.filter fun s ↦
          decide (∃ w₀ : List α, L.homSyntacticMonoid (FreeMonoid.ofList w₀) =
            s.val * L.homSyntacticMonoid (FreeMonoid.ofList (List.ofFn u)) ∧ w₀ ∈ L)).map fun s ↦
          LTLMon.and (isBlockStart d) (LTLMon.and (liftMod d (Φ s)) (remSuffixLTL d r u))
  refine ⟨.or (LTLMon.bigOr shortFormulas) (LTLMon.bigOr longFormulas), fun w hw ↦ ?_⟩
  simp only [LTLMon.sat_or, LTLMon.sat_bigOr]
  have hshort_iff : (∃ θ ∈ shortFormulas,
      LTLMon.Sat w hw ⟨0, List.length_pos_of_ne_nil hw⟩ θ) ↔ w.length < d ∧ w ∈ L := by
    simp only [shortFormulas, List.mem_flatMap, List.mem_finRange, true_and]
    constructor
    · rintro ⟨θ, ⟨l, hθ⟩, hsat⟩
      split_ifs at hθ with hl0
      · simp at hθ
      · simp only [List.mem_map, List.mem_filter, Finset.mem_toList, Finset.mem_univ, true_and,
          decide_eq_true_eq] at hθ
        obtain ⟨u, huL, rfl⟩ := hθ
        have hune : List.ofFn u ≠ [] := by simp [List.ofFn_eq_nil_iff]; omega
        have heq := (sat_exactWordLTL (List.ofFn u) hune w hw).mp hsat
        rw [heq]
        exact ⟨by simp, huL⟩
    · rintro ⟨hlt, hwL⟩
      have hwpos : 0 < w.length := List.length_pos_of_ne_nil hw
      let l : Fin d := ⟨w.length, hlt⟩
      let u : Fin l.val → α := fun i ↦ w[i]
      have hu_eq : List.ofFn u = w := List.ofFn_getElem (xs := w)
      refine ⟨exactWordLTL (List.ofFn u), ⟨l, ?_⟩,
        (sat_exactWordLTL (List.ofFn u) (hu_eq ▸ hw) w hw).mpr hu_eq.symm⟩
      have hl0 : l.val ≠ 0 := by dsimp [l]; omega
      simp only [hl0, ↓reduceIte, List.mem_map, List.mem_filter, Finset.mem_toList,
        Finset.mem_univ, true_and, decide_eq_true_eq]
      exact ⟨u, hu_eq ▸ hwL, rfl⟩
  have hlong_iff : (∃ θ ∈ longFormulas,
      LTLMon.Sat w hw ⟨0, List.length_pos_of_ne_nil hw⟩ θ) ↔ d ≤ w.length ∧ w ∈ L := by
    simp only [longFormulas, List.mem_flatMap, List.mem_finRange, Finset.mem_toList,
      Finset.mem_univ, true_and, List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨θ, ⟨r, u, s, ⟨w₀, hw₀_hom, hw₀L⟩, rfl⟩, hsat⟩
      simp only [LTLMon.sat_and, sat_isBlockStart hd, Nat.zero_mod, zero_add, true_and] at hsat
      obtain ⟨hdw, hlift, hrem⟩ := hsat
      have hbw : wordBlocks d w ≠ [] := by
        rw [ne_eq, ← List.length_eq_zero_iff, wordBlocks_length]
        have : 1 ≤ w.length / d := (Nat.le_div_iff_mul_le hd).mpr (by simpa using hdw)
        omega
      have hsat_bs :=
        (sat_liftMod hd w hw hdw (Φ s) (hΦ_pure s) ⟨0, List.length_pos_of_ne_nil hbw⟩).mp
          (by convert hlift using 1; ext; simp)
      have hs_eq : evalSemigroup hblk (wordBlocks d w) hbw = s :=
        (hΦ_sat s (wordBlocks d w) hbw).mp hsat_bs
      have hrem_spec := (sat_remSuffixLTL hd r u w hw).mp hrem
      have hhom_w : L.homSyntacticMonoid (FreeMonoid.ofList w) =
          s.val * L.homSyntacticMonoid (FreeMonoid.ofList (List.ofFn u)) := by
        conv_lhs => rw [← List.take_append_drop ((w.length / d) * d) w]
        rw [FreeMonoid.ofList_append, map_mul, ← heval_blocks w hdw hbw, hs_eq, hrem_spec.2]
      exact ⟨hdw, (hmem_of_hom w w₀ (hhom_w.trans hw₀_hom.symm)).mpr hw₀L⟩
    · rintro ⟨hdw, hwL⟩
      have hbw : wordBlocks d w ≠ [] := by
        rw [ne_eq, ← List.length_eq_zero_iff, wordBlocks_length]
        have : 1 ≤ w.length / d := (Nat.le_div_iff_mul_le hd).mpr (by simpa using hdw)
        omega
      let r : Fin d := ⟨w.length % d, Nat.mod_lt _ hd⟩
      have hdrop_len : (w.drop ((w.length / d) * d)).length = r.val := by
        rw [List.length_drop]
        have := Nat.div_add_mod w.length d
        have hmul : d * (w.length / d) = (w.length / d) * d := mul_comm _ _
        dsimp only [r]; omega
      let u : Fin r.val → α := fun k ↦ (w.drop ((w.length / d) * d))[k.val]'(by omega)
      have hu_eq : w.drop ((w.length / d) * d) = List.ofFn u := by
        refine List.ext_getElem (by simp [hdrop_len]) fun k hk1 hk2 ↦ ?_
        simp [u]
      let s : S := evalSemigroup hblk (wordBlocks d w) hbw
      have hhom_w : L.homSyntacticMonoid (FreeMonoid.ofList w) =
          s.val * L.homSyntacticMonoid (FreeMonoid.ofList (List.ofFn u)) := by
        conv_lhs => rw [← List.take_append_drop ((w.length / d) * d) w]
        rw [FreeMonoid.ofList_append, map_mul, ← heval_blocks w hdw hbw, hu_eq]
      refine ⟨LTLMon.and (isBlockStart d) (LTLMon.and (liftMod d (Φ s)) (remSuffixLTL d r u)),
        ⟨r, u, s, ⟨w, hhom_w, hwL⟩, rfl⟩, ?_⟩
      simp only [LTLMon.sat_and, sat_isBlockStart hd, Nat.zero_mod, zero_add, true_and]
      refine ⟨hdw, ?_, (sat_remSuffixLTL hd r u w hw).mpr ⟨rfl, hu_eq⟩⟩
      have h := (sat_liftMod hd w hw hdw (Φ s) (hΦ_pure s) ⟨0, List.length_pos_of_ne_nil hbw⟩).mpr
        ((hΦ_sat s (wordBlocks d w) hbw).mpr rfl)
      convert h using 1
      ext; simp
  rw [hshort_iff, hlong_iff]
  by_cases hlt : w.length < d
  · have hnot : ¬ d ≤ w.length := by omega
    simp [hlt, hnot]
  · have hge : d ≤ w.length := not_lt.mp hlt
    simp [hlt, hge]

/-- Rename letters in an `LTLMon` formula along an equivalence `e : β ≃ α`. -/
private def renameLTL {α β : Type*} (e : β → α) : LTLMon β → LTLMon α
  | .letter b => .letter (e b)
  | .numPred Θ => .numPred Θ
  | .bot => .bot
  | .not φ => .not (renameLTL e φ)
  | .or φ ψ => .or (renameLTL e φ) (renameLTL e ψ)
  | .next φ => .next (renameLTL e φ)
  | .untilOp φ ψ => .untilOp (renameLTL e φ) (renameLTL e ψ)

private theorem sat_renameLTL {α β : Type*} (e : β ≃ α) (φ : LTLMon β)
    (w : List α) (hw : w ≠ []) :
    have hw' : w.map e.symm ≠ [] := by simpa using hw
    ∀ i : Fin w.length,
      LTLMon.Sat w hw i (renameLTL e φ) ↔
        LTLMon.Sat (w.map e.symm) hw' (Fin.cast (List.length_map e.symm).symm i) φ := by
  intro hw'
  induction φ with
  | letter b =>
    intro i
    simp only [renameLTL, LTLMon.sat_letter, Fin.getElem_fin, Fin.val_cast, List.getElem_map]
    exact ⟨fun h ↦ by rw [h, e.symm_apply_apply], fun h ↦ by rw [← h, e.apply_symm_apply]⟩
  | numPred Θ =>
    intro i
    simp only [renameLTL, LTLMon.sat_numPred]
    have hcongr : ∀ {n₁ n₂ : ℕ} (heq : n₁ = n₂) (h1 : 0 < n₁) (h2 : 0 < n₂) (k : Fin n₁),
        Θ.eval n₁ h1 k.castSucc = Θ.eval n₂ h2 (Fin.cast heq k).castSucc := by
      rintro n₁ _ rfl _ _ _; rfl
    rw [hcongr (List.length_map e.symm).symm]
  | bot => intro i; simp [renameLTL]
  | not φ ih => intro i; simp [renameLTL, ih i]
  | or φ ψ ih₁ ih₂ => intro i; simp [renameLTL, ih₁ i, ih₂ i]
  | next φ ih =>
    intro i
    simp only [renameLTL, LTLMon.sat_next, List.length_map, Fin.val_cast]
    exact exists_congr fun h ↦ ih ⟨i.val + 1, h⟩
  | untilOp φ ψ ih₁ ih₂ =>
    intro i
    simp only [renameLTL, LTLMon.sat_untilOp]
    constructor
    · rintro ⟨j, hij, hjsat, hall⟩
      refine ⟨Fin.cast (List.length_map e.symm).symm j, hij, (ih₂ j).mp hjsat,
        fun k hik hkj ↦ ?_⟩
      let k' : Fin w.length := Fin.cast (List.length_map e.symm) k
      have hk' : Fin.cast (List.length_map e.symm).symm k' = k := by ext; rfl
      rw [← hk']
      exact (ih₁ k').mp (hall k' hik hkj)
    · rintro ⟨j, hij, hjsat, hall⟩
      let j' : Fin w.length := Fin.cast (List.length_map e.symm) j
      have hj' : Fin.cast (List.length_map e.symm).symm j' = j := by ext; rfl
      refine ⟨j', hij, (ih₂ j').mpr (hj'.symm ▸ hjsat), fun k hik hkj ↦ ?_⟩
      exact (ih₁ k).mpr (hall (Fin.cast (List.length_map e.symm).symm k) hik hkj)

/-- Barrington–Compton–Straubing–Thérien (`Regular ∩ AC^0 ⊆ LTL(Mod)`): every regular language
in `AC^0` over a finite alphabet agrees on all nonempty words with an `LTLMon α` formula. -/
theorem regular_ac0_ltlMon {α : Type*} [Finite α] {L : _root_.Language α}
    (hreg : L.IsRegular) (hac0 : InAC0 L) :
    ∃ φ : LTLMon α, ∀ (w : List α) (hw : w ≠ []),
      w ∈ L ↔ LTLMon.Sat w hw ⟨0, List.length_pos_of_ne_nil hw⟩ φ := by
  let _ : Fintype α := Fintype.ofFinite α
  let eα : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  let L0 : _root_.Language (Fin (Fintype.card α)) := { u | u.map eα.symm ∈ L }
  have hreg0 : L0.IsRegular := by
    obtain ⟨State, _, M, rfl⟩ := hreg
    let M0 : DFA (Fin (Fintype.card α)) State := ⟨fun s i ↦ M.step s (eα.symm i), M.start, M.accept⟩
    refine ⟨State, inferInstance, M0, ?_⟩
    have hev : ∀ (u : List (Fin (Fintype.card α))) (s : State),
        M0.evalFrom s u = M.evalFrom s (u.map eα.symm) := by
      intro u
      induction u with
      | nil => intro s; rfl
      | cons a us ih => intro s; exact ih (M.step s (eα.symm a))
    ext u
    exact iff_of_eq (congrArg (· ∈ M.accept) (hev u M.start))
  have hac0_0 : InAC0 L0 := by
    obtain ⟨k, hk, enc, hmem⟩ := inAC0_iff.mp hac0
    rw [inAC0_iff]
    refine ⟨k, hk, eα.symm.toEmbedding.trans enc, ?_⟩
    have heq : encodeLang (eα.symm.toEmbedding.trans enc) L0 = encodeLang enc L := by
      ext bs
      rw [mem_encodeLang_iff, mem_encodeLang_iff]
      constructor
      · rintro ⟨u, hu, rfl⟩
        exact ⟨u.map eα.symm, hu, encodeWord_map eα.symm.toEmbedding enc u⟩
      · rintro ⟨w, hw, rfl⟩
        refine ⟨w.map eα, ?_, ?_⟩
        · change (w.map eα).map eα.symm ∈ L
          rw [List.map_map]
          simpa using hw
        · rw [← encodeWord_map eα.symm.toEmbedding enc (w.map eα), List.map_map]
          simp
    rwa [heq]
  obtain ⟨φ0, hφ0⟩ := regular_ac0_ltlMon_type0 hreg0 hac0_0
  refine ⟨renameLTL eα.symm φ0, fun w hw ↦ ?_⟩
  have hw0 : w.map eα ≠ [] := by simpa using hw
  have hmem : w ∈ L ↔ w.map eα ∈ L0 := by
    change w ∈ L ↔ (w.map eα).map eα.symm ∈ L
    rw [List.map_map]
    simp
  rw [hmem, hφ0 (w.map eα) hw0]
  exact (sat_renameLTL eα.symm φ0 w hw ⟨0, List.length_pos_of_ne_nil hw⟩).symm

/-- **Corollary 1 (`main.tex:441-444`)**: Let `L ⊆ α^+` be a regular language in `AC^0` over a
finite alphabet `α`. There is a Unique Hard Attention Transformer (`UHAT`) that accepts `L`. -/
theorem regular_ac0_uhat_accepted {α : Type*} [Finite α] {L : _root_.Language α}
    (hreg : L.IsRegular) (hac0 : InAC0 L) :
    IsUHATLanguage L := by
  obtain ⟨φ, hφ⟩ := regular_ac0_ltlMon hreg hac0
  obtain ⟨d, e, T, hacc⟩ := isUHATLanguage_iff.mp (ltlMon_uhat_accepted φ)
  obtain ⟨f, p, t, hacc⟩ := UHAT.accepts_iff.mp hacc
  rw [isUHATLanguage_iff]
  refine ⟨d, e, T, UHAT.accepts_iff.mpr ⟨f, p, t, fun w hw ↦ ?_⟩⟩
  have hiff : w ∈ L ↔ w ∈ φ.lang := by
    rw [mem_ltlMonLang_iff, hφ w hw]
    exact ⟨fun h ↦ ⟨hw, h⟩, fun ⟨_, h⟩ ↦ h⟩
  exact ⟨fun h ↦ (hacc w hw).1 (hiff.mp h), fun h ↦ (hacc w hw).2 (mt hiff.mpr h)⟩

end Papers.arxiv_2310_03817
