module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Davies, "Optimal Message-Passing with
   Noisy Beeps", arXiv:2303.15346, https://arxiv.org/abs/2303.15346. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import Cslib.Probability.PMF
public import CslibFrontier.Foundations.Data.BitString.Weight
public import Mathlib.InformationTheory.Hamming
public import Mathlib.Data.Finset.Sort
import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Probability.Chernoff
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Probability.Product
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Superimposed, Beep, Distance, and Combined Codes

This module formalizes Section 1.4–1.5 (superimposed codes and binary string notation), Section 2
(beep codes, Theorem `thm:beepcode`, distance codes, Lemma `lem:distcode`), and the combined code
construction of Section 3 from Peter Davies, *"Optimal Message-Passing with Noisy Beeps"*
(`arXiv:2303.15346`).

## Main definitions

* `bitAnd`, `bitOr`, `bitNot`, `superimpose`: bitwise logical operations and set superimposition
  on `Cslib.BitString b`.
* `dIntersects`: the $d$-intersection predicate $\mathbf{1}(s \land s') \ge d$ (`main.tex:125`).
* `IsSuperimposedCode`: classic $(a, k)$-superimposed codes (`main.tex:104`).
* `IsBeepCode`: $(a, k, \delta)$-beep codes (`main.tex:134`).
* `IsDistanceCode`: $(a, \delta)$-distance codes (`main.tex:214`).
* `nthOnePos`, `combinedCode`, `extractAtOnes`: position of the $i$-th $\mathbf{1}$ (`main.tex:256`)
  and the combined code $CD(r, m)$ (`main.tex:260`).

## Main results

* `randomBeepCode_prob_isBeepCode` & `exists_beepCode`: Theorem `thm:beepcode` (`main.tex:148`).
* `randomDistanceCode_prob_isDistanceCode` & `exists_distanceCode`: Lemma `lem:distcode`
  (`main.tex:218`).
* `extractAtOnes_combinedCode` & `hammingDist_extractAtOnes_le_weight_bitAnd`: noiseless recovery
  and interference distance bound for the combined code.
-/

public section

namespace Papers.arxiv_2303_15346

open Cslib Cslib.BitString Finset
open scoped BigOperators

/-! ### Bitwise Operations, Intersection, and Superimposition -/

/-- Bitwise logical AND of two length-`b` binary strings (`main.tex:123`). -/
@[expose] def bitAnd {b : ℕ} (s t : BitString b) : BitString b :=
  fun i ↦ s i && t i

/-- Bitwise logical OR of two length-`b` binary strings (`main.tex:123`). -/
@[expose] def bitOr {b : ℕ} (s t : BitString b) : BitString b :=
  fun i ↦ s i || t i

/-- Bitwise logical NOT of a length-`b` binary string (`main.tex:313`). -/
@[expose] def bitNot {b : ℕ} (s : BitString b) : BitString b :=
  fun i ↦ !s i

/-- Superimposition (bitwise OR) of a finite set of binary strings indexed by `S`
(`main.tex:129`). -/
@[expose] def superimpose {α : Type*} {b : ℕ} (f : α → BitString b) (S : Finset α) :
    BitString b :=
  fun j ↦ decide (∃ x ∈ S, f x j = true)

/-- The set of coordinates where a binary string has a `1` (`true`). -/
@[expose] def onesFinset {b : ℕ} (s : BitString b) : Finset (Fin b) :=
  Finset.univ.filter fun j ↦ s j = true

/-- A binary string `s` `d`-intersects `s'` if $\mathbf{1}(s \land s') \ge d$ (`main.tex:125`). -/
@[expose] def dIntersects {b : ℕ} (d : ℝ) (s s' : BitString b) : Prop :=
  d ≤ (weight (bitAnd s s') : ℝ)

theorem dIntersects_iff {b : ℕ} {d : ℝ} {s s' : BitString b} :
    dIntersects d s s' ↔ d ≤ (weight (bitAnd s s') : ℝ) := by
  rfl

@[simp] theorem bitAnd_apply {b : ℕ} (s t : BitString b) (i : Fin b) :
    bitAnd s t i = (s i && t i) := rfl

@[simp] theorem bitOr_apply {b : ℕ} (s t : BitString b) (i : Fin b) :
    bitOr s t i = (s i || t i) := rfl

@[simp] theorem bitNot_apply {b : ℕ} (s : BitString b) (i : Fin b) :
    bitNot s i = !s i := rfl

@[simp] theorem superimpose_apply_eq_true {α : Type*} {b : ℕ} (f : α → BitString b)
    (S : Finset α) (j : Fin b) :
    superimpose f S j = true ↔ ∃ x ∈ S, f x j = true := by
  simp [superimpose]

@[simp] theorem mem_onesFinset {b : ℕ} {s : BitString b} {j : Fin b} :
    j ∈ onesFinset s ↔ s j = true := by
  simp [onesFinset]

theorem card_onesFinset {b : ℕ} (s : BitString b) : (onesFinset s).card = weight s := by
  rw [onesFinset, weight_eq_card_subtype, Fintype.card_subtype]

theorem weight_bitAnd_comm {b : ℕ} (s t : BitString b) :
    weight (bitAnd s t) = weight (bitAnd t s) := by
  congr 1
  funext i
  exact Bool.and_comm (s i) (t i)

theorem dIntersects_comm {b : ℕ} (d : ℝ) (s t : BitString b) :
    dIntersects d s t ↔ dIntersects d t s := by
  rw [dIntersects, dIntersects, weight_bitAnd_comm]

theorem weight_bitAnd_le_left {b : ℕ} (s t : BitString b) :
    weight (bitAnd s t) ≤ weight s := by
  rw [← card_onesFinset, ← card_onesFinset]
  refine Finset.card_le_card fun j hj ↦ ?_
  rw [mem_onesFinset, bitAnd_apply, Bool.and_eq_true] at hj
  exact mem_onesFinset.mpr hj.1

theorem weight_bitAnd_le_right {b : ℕ} (s t : BitString b) :
    weight (bitAnd s t) ≤ weight t := by
  rw [weight_bitAnd_comm]
  exact weight_bitAnd_le_left t s

theorem weight_bitAnd_add_bitNot {b : ℕ} (s t : BitString b) :
    weight (bitAnd s t) + weight (bitAnd s (bitNot t)) = weight s := by
  simp only [weight_eq_sum_toNat, ← Finset.sum_add_distrib, bitAnd_apply, bitNot_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  cases s i <;> cases t i <;> rfl

theorem weight_superimpose_le_sum {α : Type*} {b : ℕ} (f : α → BitString b) (S : Finset α) :
    weight (superimpose f S) ≤ ∑ x ∈ S, weight (f x) := by
  rw [← card_onesFinset]
  have hsub : onesFinset (superimpose f S) ⊆ S.biUnion fun x ↦ onesFinset (f x) := by
    intro j hj
    rw [mem_onesFinset, superimpose_apply_eq_true] at hj
    obtain ⟨x, hx, hxj⟩ := hj
    exact Finset.mem_biUnion.mpr ⟨x, hx, mem_onesFinset.mpr hxj⟩
  exact (Finset.card_le_card hsub).trans
    ((Finset.card_biUnion_le).trans_eq (Finset.sum_congr rfl fun x _ ↦ card_onesFinset (f x)))

theorem weight_bitAnd_superimpose_mono {α : Type*} {b : ℕ} (f : α → BitString b)
    {S T : Finset α} (hST : S ⊆ T) (s : BitString b) :
    weight (bitAnd s (superimpose f S)) ≤ weight (bitAnd s (superimpose f T)) := by
  rw [← card_onesFinset, ← card_onesFinset]
  refine Finset.card_le_card fun j hj ↦ ?_
  rw [mem_onesFinset, bitAnd_apply, Bool.and_eq_true, superimpose_apply_eq_true] at hj ⊢
  exact ⟨hj.1, let ⟨x, hx, hxj⟩ := hj.2; ⟨x, hST hx, hxj⟩⟩

theorem dIntersects_superimpose_mono {α : Type*} {b : ℕ} {d : ℝ} (f : α → BitString b)
    {S T : Finset α} (hST : S ⊆ T) (s : BitString b)
    (h : dIntersects d s (superimpose f S)) :
    dIntersects d s (superimpose f T) :=
  h.trans (Nat.cast_le.mpr (weight_bitAnd_superimpose_mono f hST s))

/-! ### Superimposed Codes, Beep Codes, and Distance Codes -/

/-- An `(a, k)`-superimposed code of length `b` (`main.tex:104`): any superimposition of at most
`k` codewords is unique. -/
def IsSuperimposedCode (a k b : ℕ) (C : BitString a → BitString b) : Prop :=
  ∀ S T : Finset (BitString a), S.card ≤ k → T.card ≤ k →
    superimpose C S = superimpose C T → S = T

/-- The set of size-`k` subsets `S ⊆ {0, 1}^a` whose superimposition under `C`
`(5 δ² b / k)`-intersects some codeword `C x` with `x ∉ S`. -/
noncomputable def badBeepSubsets (a k : ℕ) (δ : ℝ) (b : ℕ) (C : BitString a → BitString b) :
    Finset (Finset (BitString a)) :=
  by
    classical
    exact (Finset.univ.powersetCard k).filter fun S ↦
      ∃ x : BitString a, x ∉ S ∧ dIntersects (5 * δ ^ 2 * (b : ℝ) / (k : ℝ)) (superimpose C S) (C x)

/-- An `(a, k, δ)`-beep code of length `b` (`main.tex:134`):
1. every codeword has Hamming weight `δ b / k`, and
2. at most `C(2^a, k) * 2^(-2a)` size-`k` subsets `S ⊆ {0, 1}^a` have superimposition
   `(5 δ² b / k)`-intersecting some codeword `C x` (`x ∉ S`). -/
def IsBeepCode (a k : ℕ) (δ : ℝ) (b : ℕ) (C : BitString a → BitString b) : Prop :=
  (∀ x : BitString a, (weight (C x) : ℝ) = δ * (b : ℝ) / (k : ℝ)) ∧
  ((badBeepSubsets a k δ b C).card : ℝ) ≤
    (((2 ^ a).choose k : ℕ) : ℝ) * (2 : ℝ) ^ (-(2 * a : ℤ))

/-- An `(a, δ)`-distance code of length `b` (`main.tex:214`): every pair of distinct codewords has
Hamming distance at least `δ b`. -/
def IsDistanceCode (a : ℕ) (δ : ℝ) (b : ℕ) (D : BitString a → BitString b) : Prop :=
  ∀ x y : BitString a, x ≠ y → δ * (b : ℝ) ≤ (hammingDist (D x) (D y) : ℝ)

theorem mem_badBeepSubsets_iff {a k : ℕ} {δ : ℝ} {b : ℕ} {C : BitString a → BitString b}
    {S : Finset (BitString a)} :
    S ∈ badBeepSubsets a k δ b C ↔
      S.card = k ∧ ∃ x : BitString a, x ∉ S ∧
        dIntersects (5 * δ ^ 2 * (b : ℝ) / (k : ℝ)) (superimpose C S) (C x) := by
  classical
  simp [badBeepSubsets]

theorem IsBeepCode.weight_eq {a k : ℕ} {δ : ℝ} {b : ℕ} {C : BitString a → BitString b}
    (h : IsBeepCode a k δ b C) (x : BitString a) :
    (weight (C x) : ℝ) = δ * (b : ℝ) / (k : ℝ) :=
  h.1 x

theorem IsBeepCode.card_badBeepSubsets_le {a k : ℕ} {δ : ℝ} {b : ℕ} {C : BitString a → BitString b}
    (h : IsBeepCode a k δ b C) :
    ((badBeepSubsets a k δ b C).card : ℝ) ≤
      (((2 ^ a).choose k : ℕ) : ℝ) * (2 : ℝ) ^ (-(2 * a : ℤ)) :=
  h.2

theorem IsDistanceCode.le_hammingDist {a : ℕ} {δ : ℝ} {b : ℕ} {D : BitString a → BitString b}
    (h : IsDistanceCode a δ b D) {x y : BitString a} (hxy : x ≠ y) :
    δ * (b : ℝ) ≤ (hammingDist (D x) (D y) : ℝ) :=
  h x y hxy

theorem isDistanceCode_of_forall {a : ℕ} {δ : ℝ} {b : ℕ} {D : BitString a → BitString b}
    (h : ∀ x y : BitString a, x ≠ y → δ * (b : ℝ) ≤ (hammingDist (D x) (D y) : ℝ)) :
    IsDistanceCode a δ b D :=
  h

/-! ### Existence of Beep Codes (Theorem `thm:beepcode`) -/

section BeepCodeProof

private theorem mul_pow_descFactorial_le {c M b : ℕ} (hc : 1 ≤ c) (hMb : c * M ≤ b) (t : ℕ) :
    c ^ t * M.descFactorial t ≤ b.descFactorial t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', Nat.descFactorial_succ, Nat.descFactorial_succ, mul_mul_mul_comm]
    refine Nat.mul_le_mul ?_ ih
    by_cases hMt : M ≤ t
    · simp [Nat.sub_eq_zero_of_le hMt]
    · have htM : t ≤ M := Nat.le_of_not_ge hMt
      have hct : t ≤ c * t := Nat.le_mul_of_pos_left t hc
      have hsub : c * (M - t) = c * M - c * t := Nat.mul_sub_left_distrib c M t
      omega

private theorem mul_pow_choose_le {c M b : ℕ} (hc : 1 ≤ c) (hMb : c * M ≤ b) (t : ℕ) :
    c ^ t * M.choose t ≤ b.choose t := by
  have h := mul_pow_descFactorial_le hc hMb t
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose] at h
  have h' : t.factorial * (c ^ t * M.choose t) ≤ t.factorial * b.choose t := by
    calc t.factorial * (c ^ t * M.choose t)
        = c ^ t * (t.factorial * M.choose t) := by ring
      _ ≤ t.factorial * b.choose t := h
  exact Nat.le_of_mul_le_mul_left h' (Nat.factorial_pos t)

private theorem choose_le_exp_mul_div_pow (w t : ℕ) (ht : 0 < t) :
    (w.choose t : ℝ) ≤ (Real.exp 1 * (w : ℝ) / (t : ℝ)) ^ t := by
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  have hfact : (t : ℝ) ^ t / (t.factorial : ℝ) ≤ Real.exp (t : ℝ) := by
    have hsum := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg t) (t + 1)
    have hmem : t ∈ Finset.range (t + 1) := Finset.mem_range.mpr (Nat.lt_succ_self t)
    exact (Finset.single_le_sum (fun i _ ↦ by positivity) hmem).trans hsum
  have hexp_t : Real.exp (t : ℝ) = (Real.exp 1) ^ t := by
    rw [← Real.exp_nat_mul, mul_one]
  have hdesc : (w.choose t : ℝ) * (t.factorial : ℝ) ≤ (w : ℝ) ^ t := by
    exact_mod_cast (show w.choose t * t.factorial ≤ w ^ t by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow w t)
  have hfact_pos : (0 : ℝ) < t.factorial := Nat.cast_pos.mpr (Nat.factorial_pos t)
  rw [div_pow, mul_pow, ← hexp_t]
  rw [le_div_iff₀ (pow_pos ht_pos t)]
  have h1 : (w.choose t : ℝ) * ((t : ℝ) ^ t / (t.factorial : ℝ)) ≤
      (w.choose t : ℝ) * Real.exp (t : ℝ) :=
    mul_le_mul_of_nonneg_left hfact (Nat.cast_nonneg _)
  have h2 : (w.choose t : ℝ) * (t : ℝ) ^ t =
      ((w.choose t : ℝ) * (t.factorial : ℝ)) * ((t : ℝ) ^ t / (t.factorial : ℝ)) := by
    field_simp
  calc (w.choose t : ℝ) * (t : ℝ) ^ t
      = ((w.choose t : ℝ) * (t.factorial : ℝ)) * ((t : ℝ) ^ t / (t.factorial : ℝ)) := h2
    _ ≤ (w : ℝ) ^ t * Real.exp (t : ℝ) := by
        exact mul_le_mul hdesc hfact (by positivity) (by positivity)
    _ = Real.exp (t : ℝ) * (w : ℝ) ^ t := mul_comm _ _

private theorem exp_div_five_pow_five_le : (Real.exp 1 / 5) ^ 5 ≤ (2 : ℝ) ^ (-4 : ℤ) := by
  have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have he0 : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
  have h1 : (Real.exp 1 / 5) ^ 5 < (2.7182818286 / 5 : ℝ) ^ 5 := by
    gcongr
  have h2 : (2.7182818286 / 5 : ℝ) ^ 5 ≤ (2 : ℝ) ^ (-4 : ℤ) := by norm_num
  exact h1.le.trans h2

private theorem card_weightLayer_subset_inter {b w : ℕ} (T : Finset (Fin b)) (hTw : T.card ≤ w) :
    ((weightLayer b w).filter fun z ↦ ∀ j ∈ T, z j = true).card =
      (b - T.card).choose (w - T.card) := by
  let f : BitString b → Finset (Fin b) := fun z ↦ onesFinset z \ T
  have hbij :
      ((weightLayer b w).filter fun z ↦ ∀ j ∈ T, z j = true).card =
        ((Finset.univ \ T).powersetCard (w - T.card)).card := by
    refine Finset.card_bij (fun z _ ↦ f z) ?_ ?_ ?_
    · intro z hz
      simp only [Finset.mem_filter, mem_weightLayer, Finset.mem_powersetCard] at hz ⊢
      have hTsub : T ⊆ onesFinset z := fun j hj ↦ mem_onesFinset.mpr (hz.2 j hj)
      refine ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ _) (Subset.refl T), ?_⟩
      rw [Finset.card_sdiff_of_subset hTsub, card_onesFinset, hz.1]
    · intro z₁ hz₁ z₂ hz₂ hfeq
      simp only [Finset.mem_filter, mem_weightLayer] at hz₁ hz₂
      funext j
      by_cases hjT : j ∈ T
      · rw [hz₁.2 j hjT, hz₂.2 j hjT]
      · have hmem : j ∈ f z₁ ↔ j ∈ f z₂ := by rw [hfeq]
        simp only [f, Finset.mem_sdiff, mem_onesFinset, hjT, not_false_eq_true, and_true] at hmem
        cases hz1 : z₁ j <;> cases hz2 : z₂ j <;> simp_all
    · intro U hU
      rw [Finset.mem_powersetCard] at hU
      have hdisj : Disjoint U T :=
        Disjoint.mono_left hU.1 disjoint_sdiff_self_left
      let z : BitString b := fun j ↦ decide (j ∈ U ∪ T)
      have hones : onesFinset z = U ∪ T := by
        ext j
        simp [z]
      refine ⟨z, ?_, ?_⟩
      · simp only [Finset.mem_filter, mem_weightLayer]
        refine ⟨?_, fun j hj ↦ by simp [z, hj]⟩
        rw [← card_onesFinset, hones, Finset.card_union_of_disjoint hdisj, hU.2,
          Nat.sub_add_cancel hTw]
      · simp only [f, hones]
        rw [Finset.union_sdiff_cancel_right hdisj]
  rw [hbij, Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ T),
    Finset.card_univ, Fintype.card_fin]

private theorem card_weightLayer_inter_ge_le {b w t : ℕ} (u : BitString b) (htw : t ≤ w) :
    ((weightLayer b w).filter fun z ↦ t ≤ weight (bitAnd z u)).card ≤
      (weight u).choose t * (b - t).choose (w - t) := by
  set A := onesFinset u
  have hsub : ((weightLayer b w).filter fun z ↦ t ≤ weight (bitAnd z u)) ⊆
      (A.powersetCard t).biUnion fun T ↦
        (weightLayer b w).filter fun z ↦ ∀ j ∈ T, z j = true := by
    intro z hz
    simp only [Finset.mem_filter, mem_weightLayer] at hz
    have hcard : t ≤ (onesFinset z ∩ A).card := by
      have heq : onesFinset (bitAnd z u) = onesFinset z ∩ A := by
        ext j
        simp [A, Bool.and_eq_true]
      rw [← heq, card_onesFinset]
      exact hz.2
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hcard
    refine Finset.mem_biUnion.mpr ⟨T, Finset.mem_powersetCard.mpr
      ⟨hTsub.trans Finset.inter_subset_right, hTcard⟩, ?_⟩
    exact Finset.mem_filter.mpr ⟨mem_weightLayer.mpr hz.1,
      fun j hj ↦ mem_onesFinset.mp (Finset.inter_subset_left (hTsub hj))⟩
  calc ((weightLayer b w).filter fun z ↦ t ≤ weight (bitAnd z u)).card
      ≤ ∑ T ∈ A.powersetCard t,
          ((weightLayer b w).filter fun z ↦ ∀ j ∈ T, z j = true).card :=
        (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ = ∑ T ∈ A.powersetCard t, (b - t).choose (w - t) := by
        refine Finset.sum_congr rfl fun T hT ↦ ?_
        have hTcard : T.card = t := (Finset.mem_powersetCard.mp hT).2
        rw [card_weightLayer_subset_inter T (hTcard ▸ htw), hTcard]
    _ = (weight u).choose t * (b - t).choose (w - t) := by
        rw [Finset.sum_const, Finset.card_powersetCard, card_onesFinset, smul_eq_mul]

private theorem prob_weightLayer_inter_le {a k c : ℕ} (ha : 0 < a) (hk : 0 < k) (hc : 5 ≤ c)
    (u : BitString (c ^ 2 * k * a)) (hu : weight u ≤ c * k * a) :
    (((weightLayer (c ^ 2 * k * a) (c * a)).filter fun z ↦
        5 * a ≤ weight (bitAnd z u)).card : ℝ) /
      ((weightLayer (c ^ 2 * k * a) (c * a)).card : ℝ) ≤
        (2 : ℝ) ^ (-(4 * a : ℤ)) := by
  let b := c ^ 2 * k * a
  let w := c * a
  let t := 5 * a
  have htw : t ≤ w := Nat.mul_le_mul_right a hc
  have hwb : w ≤ b := by
    calc w = 1 * (c * a) := (one_mul _).symm
      _ ≤ (c * k) * (c * a) := Nat.mul_le_mul_right _ (Nat.mul_pos (by omega) hk)
      _ = b := by simp only [b]; ring
  have hc1 : 1 ≤ c := by omega
  have hMb : c * weight u ≤ b := by
    calc c * weight u ≤ c * (c * k * a) := Nat.mul_le_mul_left c hu
      _ = b := by simp only [b]; ring
  have hchoose_mul : b.choose w * w.choose t = b.choose t * (b - t).choose (w - t) :=
    Nat.choose_mul htw
  have hnat : c ^ t * ((weightLayer b w).filter fun z ↦ t ≤ weight (bitAnd z u)).card ≤
      (weightLayer b w).card * w.choose t := by
    calc c ^ t * ((weightLayer b w).filter fun z ↦ t ≤ weight (bitAnd z u)).card
        ≤ c ^ t * ((weight u).choose t * (b - t).choose (w - t)) :=
          Nat.mul_le_mul_left _ (card_weightLayer_inter_ge_le u htw)
      _ = (c ^ t * (weight u).choose t) * (b - t).choose (w - t) := by ring
      _ ≤ b.choose t * (b - t).choose (w - t) :=
          Nat.mul_le_mul_right _ (mul_pow_choose_le hc1 hMb t)
      _ = b.choose w * w.choose t := hchoose_mul.symm
      _ = (weightLayer b w).card * w.choose t := by rw [card_weightLayer]
  have hcard_pos : (0 : ℝ) < (weightLayer b w).card := by
    rw [card_weightLayer]
    exact Nat.cast_pos.mpr (Nat.choose_pos hwb)
  have hct_pos : (0 : ℝ) < (c : ℝ) ^ t := by positivity
  have hdiv :
      (((weightLayer b w).filter fun z ↦ t ≤ weight (bitAnd z u)).card : ℝ) /
        ((weightLayer b w).card : ℝ) ≤ (w.choose t : ℝ) / (c : ℝ) ^ t := by
    rw [div_le_div_iff₀ hcard_pos hct_pos]
    have hnatR : (c : ℝ) ^ t *
        (((weightLayer b w).filter fun z ↦ t ≤ weight (bitAnd z u)).card : ℝ) ≤
        ((weightLayer b w).card : ℝ) * (w.choose t : ℝ) := by
      exact_mod_cast hnat
    linarith
  have ht_pos : 0 < t := Nat.mul_pos (by omega) ha
  have hbound : (w.choose t : ℝ) / (c : ℝ) ^ t ≤ (Real.exp 1 / 5) ^ (5 * a) := by
    have h1 := choose_le_exp_mul_div_pow w t ht_pos
    have hsimp : (Real.exp 1 * (w : ℝ) / (t : ℝ)) ^ t / (c : ℝ) ^ t =
        (Real.exp 1 / 5) ^ (5 * a) := by
      rw [← div_pow]
      congr 1
      have hc0 : (c : ℝ) ≠ 0 := by positivity
      have ha0 : (a : ℝ) ≠ 0 := by positivity
      simp only [w, t, Nat.cast_mul, Nat.cast_ofNat]
      field_simp
    calc (w.choose t : ℝ) / (c : ℝ) ^ t
        ≤ (Real.exp 1 * (w : ℝ) / (t : ℝ)) ^ t / (c : ℝ) ^ t :=
          div_le_div_of_nonneg_right h1 hct_pos.le
      _ = (Real.exp 1 / 5) ^ (5 * a) := hsimp
  have hpow : (Real.exp 1 / 5) ^ (5 * a) ≤ (2 : ℝ) ^ (-(4 * a : ℤ)) := by
    rw [pow_mul]
    calc ((Real.exp 1 / 5) ^ 5) ^ a
        ≤ ((2 : ℝ) ^ (-4 : ℤ)) ^ a := pow_le_pow_left₀ (by positivity) exp_div_five_pow_five_le a
      _ = (2 : ℝ) ^ (-(4 * a : ℤ)) := by
          rw [← zpow_natCast, ← zpow_mul, neg_mul]
  exact hdiv.trans (hbound.trans hpow)

private theorem beepCode_pair_prob_le {a k c : ℕ} (ha : 0 < a) (hk : 0 < k) (hc5 : 5 ≤ c)
    [Nonempty {x : BitString (c ^ 2 * k * a) // x ∈ weightLayer (c ^ 2 * k * a) (c * a)}]
    (S : Finset (BitString a)) (hSk : S.card = k) (x : BitString a) (hxS : x ∉ S) :
    ((Cslib.Probability.PMF.uniformOfFintype (BitString a →
        {x : BitString (c ^ 2 * k * a) // x ∈ weightLayer (c ^ 2 * k * a) (c * a)})).toOuterMeasure
      {f | 5 * a ≤ weight (bitAnd (f x).1 (superimpose (fun y ↦ (f y).1) S))}).toReal ≤
        (2 : ℝ) ^ (-(4 * a : ℤ)) := by
  classical
  let b := c ^ 2 * k * a
  let w := c * a
  let W := {z : BitString b // z ∈ weightLayer b w}
  let e : (BitString a → W) ≃ W × ({y : BitString a // y ≠ x} → W) :=
    { toFun := fun f ↦ (f x, fun y ↦ f y.1)
      invFun := fun p y ↦ if h : y = x then p.1 else p.2 ⟨y, h⟩
      left_inv := fun f ↦ by funext y; by_cases h : y = x <;> simp [h]
      right_inv := fun ⟨z, g⟩ ↦ by
        refine Prod.ext (by simp) ?_
        funext y
        simp [y.2] }
  let supOf : ({y : BitString a // y ≠ x} → W) → BitString b := fun g ↦
    superimpose (fun y ↦ if h : y = x then (fun _ ↦ false) else (g ⟨y, h⟩).1) S
  have hsup_eq : ∀ f : BitString a → W,
      superimpose (fun y ↦ (f y).1) S = supOf (e f).2 := by
    intro f
    funext j
    simp only [supOf, superimpose]
    refine decide_eq_decide.mpr (exists_congr fun y ↦ and_congr_right fun hy ↦ ?_)
    have hyx : y ≠ x := fun h ↦ hxS (h ▸ hy)
    rw [dite_eq_right fun h ↦ absurd h hyx]
    rfl
  rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
  have hcard_eq :
      (Finset.univ.filter fun f : BitString a → W ↦
          f ∈ {f : BitString a → W |
            5 * a ≤ weight (bitAnd (f x).1 (superimpose (fun y ↦ (f y).1) S))}).card =
        ∑ g : {y : BitString a // y ≠ x} → W,
          ((weightLayer b w).filter fun z ↦ 5 * a ≤ weight (bitAnd z (supOf g))).card := by
    have h1 : (Finset.univ.filter fun f : BitString a → W ↦
          f ∈ {f : BitString a → W |
            5 * a ≤ weight (bitAnd (f x).1 (superimpose (fun y ↦ (f y).1) S))}).card =
        (Finset.univ.filter fun p : W × ({y : BitString a // y ≠ x} → W) ↦
          5 * a ≤ weight (bitAnd p.1.1 (supOf p.2))).card := by
      refine Finset.card_bij (fun f _ ↦ e f) ?_ ?_ ?_
      · intro f hf
        rw [Finset.mem_filter] at hf ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        have hfx : (e f).1 = f x := rfl
        simpa only [Set.mem_ofPred_eq, hsup_eq f, hfx] using hf.2
      · intro f₁ _ f₂ _ h; exact e.injective h
      · intro p hp
        rw [Finset.mem_filter] at hp
        refine ⟨e.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply p⟩
        have hpx : (e.symm p x).1 = p.1.1 := by simp [e]
        have hpe : (e (e.symm p)).2 = p.2 := by rw [e.apply_symm_apply]
        simpa only [Set.mem_ofPred_eq, hsup_eq (e.symm p), hpx, hpe] using hp.2
    rw [h1, Finset.card_filter, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [← Finset.card_filter]
    refine Finset.card_bij (fun z _ ↦ z.1) ?_ ?_ ?_
    · intro z hz
      rw [Finset.mem_filter] at hz ⊢
      exact ⟨z.2, hz.2⟩
    · intro z₁ _ z₂ _ h; exact Subtype.ext h
    · intro z hz
      rw [Finset.mem_filter] at hz
      exact ⟨⟨z, hz.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz.2⟩, rfl⟩
  rw [hcard_eq]
  have hcard_total : (Fintype.card (BitString a → W) : ℝ) =
      (Fintype.card ({y : BitString a // y ≠ x} → W) : ℝ) * ((weightLayer b w).card : ℝ) := by
    have h1 : Fintype.card (BitString a → W) =
        Fintype.card (W × ({y : BitString a // y ≠ x} → W)) := Fintype.card_congr e
    rw [h1, Fintype.card_prod, Fintype.card_coe, mul_comm]
    push_cast
    rfl
  rw [hcard_total, Nat.cast_sum, Finset.sum_div]
  calc ∑ g : {y : BitString a // y ≠ x} → W,
          (((weightLayer b w).filter fun z ↦ 5 * a ≤ weight (bitAnd z (supOf g))).card : ℝ) /
            ((Fintype.card ({y : BitString a // y ≠ x} → W) : ℝ) * ((weightLayer b w).card : ℝ))
      ≤ ∑ _g : {y : BitString a // y ≠ x} → W,
          (2 : ℝ) ^ (-(4 * a : ℤ)) / (Fintype.card ({y : BitString a // y ≠ x} → W) : ℝ) := by
        refine Finset.sum_le_sum fun g _ ↦ ?_
        rw [div_mul_eq_div_div, div_right_comm]
        refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
        have hu : weight (supOf g) ≤ c * k * a := by
          calc weight (supOf g)
              ≤ ∑ y ∈ S, weight (if h : y = x then (fun _ ↦ false) else (g ⟨y, h⟩).1) :=
                weight_superimpose_le_sum _ S
            _ = ∑ _y ∈ S, w := Finset.sum_congr rfl fun y hy ↦ by
                have hyx : y ≠ x := fun h ↦ hxS (h ▸ hy)
                rw [dite_eq_right fun h ↦ absurd h hyx]
                exact mem_weightLayer.mp (g ⟨y, hyx⟩).2
            _ = S.card * w := by rw [Finset.sum_const, smul_eq_mul]
            _ = c * k * a := by rw [hSk]; simp only [w]; ring
        exact prob_weightLayer_inter_le ha hk hc5 (supOf g) hu
    _ = (2 : ℝ) ^ (-(4 * a : ℤ)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have hpos : (Fintype.card ({y : BitString a // y ≠ x} → W) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr Fintype.card_ne_zero
        field_simp

end BeepCodeProof

/-- Uniform random distribution on weight-`(c a)` beep-code candidates
`{0, 1}^a → {0, 1}^(c^2 k a)` (`main.tex:192`). -/
noncomputable def randomBeepCodePMF (a k c : ℕ) (hk : 0 < k) (hc : 0 < c) :
    PMF (BitString a → BitString (c ^ 2 * k * a)) :=
  have hwb : c * a ≤ c ^ 2 * k * a := by
    calc c * a = 1 * (c * a) := (one_mul _).symm
      _ ≤ (c * k) * (c * a) := Nat.mul_le_mul_right _ (Nat.mul_pos hc hk)
      _ = c ^ 2 * k * a := by ring
  let _ : Nonempty {x : BitString (c ^ 2 * k * a) // x ∈ weightLayer (c ^ 2 * k * a) (c * a)} :=
    let ⟨x, hx⟩ := weightLayer_nonempty hwb
    ⟨⟨x, hx⟩⟩
  (Cslib.Probability.PMF.uniformOfFintype (BitString a →
    {x : BitString (c ^ 2 * k * a) // x ∈ weightLayer (c ^ 2 * k * a) (c * a)})).map
    (fun f x ↦ (f x).1)

/-- Choosing each codeword independently uniformly at random from all length-`c^2 k a` bitstrings
of weight `c a` produces an `(a, k, 1/c)`-beep code with probability at least `1 - 2^(-a)`
(`main.tex:204`, proof of Theorem `thm:beepcode`). -/
theorem randomBeepCode_prob_isBeepCode {a k c : ℕ} (hk : 0 < k) (hc : 0 < c) :
    1 - (2 : ℝ) ^ (-(a : ℤ)) ≤
      ((randomBeepCodePMF a k c hk hc).toOuterMeasure
        {C | IsBeepCode a k (1 / (c : ℝ)) (c ^ 2 * k * a) C}).toReal := by
  classical
  let b := c ^ 2 * k * a
  let w := c * a
  have hwb : w ≤ b := by
    calc w = 1 * (c * a) := (one_mul _).symm
      _ ≤ (c * k) * (c * a) := Nat.mul_le_mul_right _ (Nat.mul_pos hc hk)
      _ = b := by simp only [b]; ring
  let W := {x : BitString b // x ∈ weightLayer b w}
  have : Nonempty W := let ⟨x, hx⟩ := weightLayer_nonempty hwb; ⟨⟨x, hx⟩⟩
  have hδw : (1 / (c : ℝ)) * (b : ℝ) / (k : ℝ) = (w : ℝ) := by
    have hc0 : (c : ℝ) ≠ 0 := by positivity
    have hk0 : (k : ℝ) ≠ 0 := by positivity
    simp only [b, w, Nat.cast_mul, Nat.cast_pow]
    field_simp
  have hδt : 5 * (1 / (c : ℝ)) ^ 2 * (b : ℝ) / (k : ℝ) = (5 * a : ℝ) := by
    have hc0 : (c : ℝ) ≠ 0 := by positivity
    have hk0 : (k : ℝ) ≠ 0 := by positivity
    simp only [b, Nat.cast_mul, Nat.cast_pow]
    field_simp
  let μ : PMF (BitString a → W) := Cslib.Probability.PMF.uniformOfFintype (BitString a → W)
  have hμ_map : randomBeepCodePMF a k c hk hc = μ.map (fun f x ↦ (f x).1) := rfl
  -- Handle `a = 0` or `c < 5` directly: every candidate in the support is already a beep code.
  by_cases ha0 : a = 0
  · subst ha0
    have hall : ∀ f : BitString 0 → W,
        IsBeepCode 0 k (1 / (c : ℝ)) b (fun x ↦ (f x).1) := by
      intro f
      refine ⟨fun x ↦ ?_, ?_⟩
      · rw [hδw]
        exact_mod_cast mem_weightLayer.mp (f x).2
      · simp only [Nat.cast_zero, mul_zero, neg_zero, zpow_zero, mul_one]
        have hsub : badBeepSubsets 0 k (1 / (c : ℝ)) b (fun x ↦ (f x).1) ⊆
            Finset.univ.powersetCard k := Finset.filter_subset _ _
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_powersetCard, Finset.card_univ, Cslib.BitString.card] at hcard
        exact_mod_cast hcard
    have hprob1 : ((randomBeepCodePMF 0 k c hk hc).toOuterMeasure
        {C | IsBeepCode 0 k (1 / (c : ℝ)) b C}).toReal = 1 := by
      rw [hμ_map, PMF.toOuterMeasure_map_apply]
      have huniv : (fun f : BitString 0 → W ↦ fun x ↦ (f x).1) ⁻¹'
          {C | IsBeepCode 0 k (1 / (c : ℝ)) b C} = Set.univ :=
        Set.eq_univ_iff_forall.mpr hall
      rw [huniv, PMF.toOuterMeasure_apply, Set.indicator_univ, PMF.tsum_coe, ENNReal.toReal_one]
    rw [hprob1]
    norm_num
  have ha : 0 < a := Nat.pos_of_ne_zero ha0
  by_cases hc5 : c < 5
  · have hall : ∀ f : BitString a → W,
        IsBeepCode a k (1 / (c : ℝ)) b (fun x ↦ (f x).1) := by
      intro f
      refine ⟨fun x ↦ ?_, ?_⟩
      · rw [hδw]
        exact_mod_cast mem_weightLayer.mp (f x).2
      · have hzero : badBeepSubsets a k (1 / (c : ℝ)) b (fun x ↦ (f x).1) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro S hS
          simp only [badBeepSubsets, Finset.mem_filter, dIntersects, hδt] at hS
          obtain ⟨_, x, _, hle⟩ := hS
          have hw : weight (bitAnd (superimpose (fun y ↦ (f y).1) S) (f x).1) ≤ w :=
            (weight_bitAnd_le_right _ _).trans_eq (mem_weightLayer.mp (f x).2)
          have hwR : (weight (bitAnd (superimpose (fun y ↦ (f y).1) S) (f x).1) : ℝ) ≤
              (c * a : ℝ) := by exact_mod_cast hw
          have hlt : (c * a : ℝ) < (5 * a : ℝ) := by
            exact_mod_cast Nat.mul_lt_mul_of_pos_right hc5 ha
          linarith
        rw [hzero, Finset.card_empty, Nat.cast_zero]
        positivity
    have hprob1 : ((randomBeepCodePMF a k c hk hc).toOuterMeasure
        {C | IsBeepCode a k (1 / (c : ℝ)) b C}).toReal = 1 := by
      rw [hμ_map, PMF.toOuterMeasure_map_apply]
      have huniv : (fun f : BitString a → W ↦ fun x ↦ (f x).1) ⁻¹'
          {C | IsBeepCode a k (1 / (c : ℝ)) b C} = Set.univ :=
        Set.eq_univ_iff_forall.mpr hall
      rw [huniv, PMF.toOuterMeasure_apply, Set.indicator_univ, PMF.tsum_coe, ENNReal.toReal_one]
    rw [hprob1]
    have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ (-(a : ℤ)) := by positivity
    linarith
  have hc5 : 5 ≤ c := Nat.le_of_not_lt hc5
  -- If `k > 2^a`, there are no size-`k` subsets at all.
  by_cases hk2a : 2 ^ a < k
  · have hall : ∀ f : BitString a → W,
        IsBeepCode a k (1 / (c : ℝ)) b (fun x ↦ (f x).1) := by
      intro f
      refine ⟨fun x ↦ ?_, ?_⟩
      · rw [hδw]
        exact_mod_cast mem_weightLayer.mp (f x).2
      · have hemp : badBeepSubsets a k (1 / (c : ℝ)) b (fun x ↦ (f x).1) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro S hS
          have hmem := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2
          have hle := Finset.card_le_univ S
          rw [Cslib.BitString.card] at hle
          omega
        rw [hemp, Finset.card_empty, Nat.cast_zero]
        positivity
    have hprob1 : ((randomBeepCodePMF a k c hk hc).toOuterMeasure
        {C | IsBeepCode a k (1 / (c : ℝ)) b C}).toReal = 1 := by
      rw [hμ_map, PMF.toOuterMeasure_map_apply]
      have huniv : (fun f : BitString a → W ↦ fun x ↦ (f x).1) ⁻¹'
          {C | IsBeepCode a k (1 / (c : ℝ)) b C} = Set.univ :=
        Set.eq_univ_iff_forall.mpr hall
      rw [huniv, PMF.toOuterMeasure_apply, Set.indicator_univ, PMF.tsum_coe, ENNReal.toReal_one]
    rw [hprob1]
    have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ (-(a : ℤ)) := by positivity
    linarith
  have hk_le : k ≤ 2 ^ a := Nat.le_of_not_lt hk2a
  -- For a fixed `S` of card `k` and `x ∉ S`, bound `Pr[∨(C S) 5a-intersects C x]`.
  have hpair_bound : ∀ (S : Finset (BitString a)) (_ : S.card = k) (x : BitString a) (_ : x ∉ S),
      (μ.toOuterMeasure {f : BitString a → W |
        dIntersects (5 * (1 / (c : ℝ)) ^ 2 * (b : ℝ) / (k : ℝ))
          (superimpose (fun y ↦ (f y).1) S) (f x).1}).toReal ≤ (2 : ℝ) ^ (-(4 * a : ℤ)) := by
    intro S hSk x hxS
    have hset : {f : BitString a → W |
          dIntersects (5 * (1 / (c : ℝ)) ^ 2 * (b : ℝ) / (k : ℝ))
            (superimpose (fun y ↦ (f y).1) S) (f x).1} =
        {f : BitString a → W |
          5 * a ≤ weight (bitAnd (f x).1 (superimpose (fun y ↦ (f y).1) S))} := by
      ext f
      simp only [Set.mem_ofPred_eq, dIntersects, hδt, weight_bitAnd_comm]
      exact_mod_cast Iff.rfl
    rw [hset]
    exact beepCode_pair_prob_le ha hk hc5 S hSk x hxS
  -- Union bound over `x ∉ S`: each size-`k` subset `S` is bad with probability `≤ 2^(-3a)`.
  have hS_bound : ∀ S ∈ (Finset.univ : Finset (BitString a)).powersetCard k,
      (μ.toOuterMeasure {f : BitString a → W |
        S ∈ badBeepSubsets a k (1 / (c : ℝ)) b (fun y ↦ (f y).1)}).toReal ≤
        (2 : ℝ) ^ (-(3 * a : ℤ)) := by
    intro S hS
    have hSk : S.card = k := (Finset.mem_powersetCard.mp hS).2
    have hsub : {f : BitString a → W |
          S ∈ badBeepSubsets a k (1 / (c : ℝ)) b (fun y ↦ (f y).1)} ⊆
        ⋃ x ∈ (Finset.univ \ S), {f : BitString a → W |
          dIntersects (5 * (1 / (c : ℝ)) ^ 2 * (b : ℝ) / (k : ℝ))
            (superimpose (fun y ↦ (f y).1) S) (f x).1} := by
      intro f hf
      simp only [Set.mem_ofPred_eq, badBeepSubsets, Finset.mem_filter] at hf
      obtain ⟨_, x, hxS, hdx⟩ := hf
      exact Set.mem_biUnion (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxS⟩) hdx
    calc (μ.toOuterMeasure {f | S ∈ badBeepSubsets a k (1 / (c : ℝ)) b (fun y ↦ (f y).1)}).toReal
        ≤ (μ.toOuterMeasure (⋃ x ∈ (Finset.univ \ S), {f |
            dIntersects (5 * (1 / (c : ℝ)) ^ 2 * (b : ℝ) / (k : ℝ))
              (superimpose (fun y ↦ (f y).1) S) (f x).1})).toReal :=
          ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
            (μ.toOuterMeasure.mono hsub)
      _ ≤ ∑ x ∈ (Finset.univ \ S), (μ.toOuterMeasure {f |
            dIntersects (5 * (1 / (c : ℝ)) ^ 2 * (b : ℝ) / (k : ℝ))
              (superimpose (fun y ↦ (f y).1) S) (f x).1}).toReal :=
          Cslib.Probability.PMF.toOuterMeasure_toReal_biUnion_finset_le μ _ _
      _ ≤ ∑ _x ∈ (Finset.univ \ S), (2 : ℝ) ^ (-(4 * a : ℤ)) :=
          Finset.sum_le_sum fun x hx ↦ hpair_bound S hSk x (Finset.mem_sdiff.mp hx).2
      _ = ((Finset.univ \ S).card : ℝ) * (2 : ℝ) ^ (-(4 * a : ℤ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((2 ^ a : ℕ) : ℝ) * (2 : ℝ) ^ (-(4 * a : ℤ)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hle : (Finset.univ \ S).card ≤ 2 ^ a := by
            calc (Finset.univ \ S).card ≤ (Finset.univ : Finset (BitString a)).card :=
                  Finset.card_le_card Finset.sdiff_subset
              _ = 2 ^ a := by rw [Finset.card_univ, Cslib.BitString.card]
          exact_mod_cast hle
      _ = (2 : ℝ) ^ (-(3 * a : ℤ)) := by
          rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
          congr 1
          omega
  -- Linearity of expectation and Markov's inequality.
  set B : ℝ := (((2 ^ a).choose k : ℕ) : ℝ) * (2 : ℝ) ^ (-(2 * a : ℤ))
  have hB_pos : 0 < B := by
    have hch : 0 < (2 ^ a).choose k := Nat.choose_pos hk_le
    positivity
  have hexp :
      ∑ f : BitString a → W, (μ f).toReal *
          ((badBeepSubsets a k (1 / (c : ℝ)) b (fun y ↦ (f y).1)).card : ℝ) ≤
        (((2 ^ a).choose k : ℕ) : ℝ) * (2 : ℝ) ^ (-(3 * a : ℤ)) := by
    have hswap :
        ∑ f : BitString a → W, (μ f).toReal *
            ((badBeepSubsets a k (1 / (c : ℝ)) b (fun y ↦ (f y).1)).card : ℝ) =
          ∑ S ∈ (Finset.univ : Finset (BitString a)).powersetCard k,
            (μ.toOuterMeasure {f |
              S ∈ badBeepSubsets a k (1 / (c : ℝ)) b (fun y ↦ (f y).1)}).toReal := by
      have hcard_f : ∀ f : BitString a → W,
          ((badBeepSubsets a k (1 / (c : ℝ)) b (fun y ↦ (f y).1)).card : ℝ) =
            ∑ S ∈ (Finset.univ : Finset (BitString a)).powersetCard k,
              if S ∈ badBeepSubsets a k (1 / (c : ℝ)) b (fun y ↦ (f y).1) then (1 : ℝ) else 0 := by
        intro f
        rw [Finset.sum_boole]
        congr 1
        refine Finset.card_bij (fun S _ ↦ S) ?_ ?_ ?_
        · intro S hS
          exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hS).1, hS⟩
        · intro _ _ _ _ h; exact h
        · intro S hS
          exact ⟨S, (Finset.mem_filter.mp hS).2, rfl⟩
      simp_rw [hcard_f, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      rw [Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite]
      rfl
    rw [hswap]
    calc ∑ S ∈ (Finset.univ : Finset (BitString a)).powersetCard k,
            (μ.toOuterMeasure {f |
              S ∈ badBeepSubsets a k (1 / (c : ℝ)) b (fun y ↦ (f y).1)}).toReal
        ≤ ∑ _S ∈ (Finset.univ : Finset (BitString a)).powersetCard k, (2 : ℝ) ^ (-(3 * a : ℤ)) :=
          Finset.sum_le_sum hS_bound
      _ = (((2 ^ a).choose k : ℕ) : ℝ) * (2 : ℝ) ^ (-(3 * a : ℤ)) := by
          rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Cslib.BitString.card,
            nsmul_eq_mul]
    exact le_rfl
  -- Complement bound via Markov: `Pr[card > B] ≤ E[card] / B ≤ 2^(-a)`.
  have hfail :
      (μ.toOuterMeasure {f : BitString a → W |
          ¬ IsBeepCode a k (1 / (c : ℝ)) b (fun y ↦ (f y).1)}).toReal ≤
        (2 : ℝ) ^ (-(a : ℤ)) := by
    have hsub : {f : BitString a → W | ¬ IsBeepCode a k (1 / (c : ℝ)) b (fun y ↦ (f y).1)} ⊆
        {f : BitString a → W |
          B ≤ ((badBeepSubsets a k (1 / (c : ℝ)) b (fun y ↦ (f y).1)).card : ℝ)} := by
      intro f hf
      simp only [Set.mem_ofPred_eq, IsBeepCode, not_and, not_le] at hf ⊢
      exact (hf fun x ↦ by rw [hδw]; exact_mod_cast mem_weightLayer.mp (f x).2).le
    have hmarkov : B * (μ.toOuterMeasure {f : BitString a → W |
          B ≤ ((badBeepSubsets a k (1 / (c : ℝ)) b (fun y ↦ (f y).1)).card : ℝ)}).toReal ≤
        ∑ f : BitString a → W, (μ f).toReal *
          ((badBeepSubsets a k (1 / (c : ℝ)) b (fun y ↦ (f y).1)).card : ℝ) := by
      rw [Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite, Finset.mul_sum]
      refine Finset.sum_le_sum fun f _ ↦ ?_
      by_cases hf : B ≤ ((badBeepSubsets a k (1 / (c : ℝ)) b (fun y ↦ (f y).1)).card : ℝ)
      · simp only [Set.mem_ofPred_eq, hf, ↓reduceIte, mul_one]
        rw [mul_comm B]
        exact mul_le_mul_of_nonneg_left hf ENNReal.toReal_nonneg
      · simp only [Set.mem_ofPred_eq, hf, ↓reduceIte, mul_zero]
        positivity
    have hle1 : (μ.toOuterMeasure {f : BitString a → W |
          ¬ IsBeepCode a k (1 / (c : ℝ)) b (fun y ↦ (f y).1)}).toReal ≤
        (μ.toOuterMeasure {f : BitString a → W |
          B ≤ ((badBeepSubsets a k (1 / (c : ℝ)) b (fun y ↦ (f y).1)).card : ℝ)}).toReal :=
      ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
        (μ.toOuterMeasure.mono hsub)
    have hle2 : (μ.toOuterMeasure {f : BitString a → W |
          B ≤ ((badBeepSubsets a k (1 / (c : ℝ)) b (fun y ↦ (f y).1)).card : ℝ)}).toReal ≤
        (2 : ℝ) ^ (-(a : ℤ)) := by
      rw [← mul_le_mul_iff_right₀ hB_pos]
      calc B * (μ.toOuterMeasure {f |
              B ≤ ((badBeepSubsets a k (1 / (c : ℝ)) b (fun y ↦ (f y).1)).card : ℝ)}).toReal
          ≤ (((2 ^ a).choose k : ℕ) : ℝ) * (2 : ℝ) ^ (-(3 * a : ℤ)) := hmarkov.trans hexp
        _ = B * (2 : ℝ) ^ (-(a : ℤ)) := by
            simp only [B, mul_assoc]
            congr 1
            rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
            congr 1
            omega
    exact hle1.trans hle2
  rw [hμ_map, PMF.toOuterMeasure_map_apply]
  have hcompl := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl μ
    ((fun f : BitString a → W ↦ fun y ↦ (f y).1) ⁻¹'
      {C | IsBeepCode a k (1 / (c : ℝ)) b C})
  have hcomp_eq :
      ((fun f : BitString a → W ↦ fun y ↦ (f y).1) ⁻¹'
        {C | IsBeepCode a k (1 / (c : ℝ)) b C})ᶜ =
      {f : BitString a → W | ¬ IsBeepCode a k (1 / (c : ℝ)) b (fun y ↦ (f y).1)} := rfl
  rw [hcomp_eq] at hcompl
  linarith

/-- **Theorem `thm:beepcode`** (`main.tex:148`): for any `a : ℕ` and positive `k, c : ℕ`, there
exists an `(a, k, 1/c)`-beep code of length `b = c^2 * k * a`. -/
theorem exists_beepCode {a k c : ℕ} (hk : 0 < k) (hc : 0 < c) :
    ∃ C : BitString a → BitString (c ^ 2 * k * a),
      IsBeepCode a k (1 / (c : ℝ)) (c ^ 2 * k * a) C := by
  classical
  by_cases ha : a = 0
  · subst ha
    refine ⟨fun _ ↦ Fin.elim0, fun _ ↦ by simp [weight_eq_sum_toNat], ?_⟩
    have hsub : badBeepSubsets 0 k (1 / (c : ℝ)) (c ^ 2 * k * 0) (fun _ ↦ Fin.elim0) ⊆
        Finset.univ.powersetCard k := Finset.filter_subset _ _
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_powersetCard, Finset.card_univ, Cslib.BitString.card] at hcard
    simpa using (Nat.cast_le (α := ℝ)).mpr hcard
  · have hprob := randomBeepCode_prob_isBeepCode (a := a) hk hc
    have hlt : (2 : ℝ) ^ (-(a : ℤ)) < 1 := by
      rw [zpow_neg, zpow_natCast, inv_lt_one_iff₀]
      right
      exact one_lt_pow₀ (by norm_num) ha
    have hpos : 0 < ((randomBeepCodePMF a k c hk hc).toOuterMeasure
        {C | IsBeepCode a k (1 / (c : ℝ)) (c ^ 2 * k * a) C}).toReal := by linarith
    obtain ⟨C, hC, _⟩ :=
      (Cslib.Probability.PMF.toOuterMeasure_toReal_pos_iff _ _).mp hpos
    exact ⟨C, hC⟩

/-! ### Existence of Distance Codes (Lemma `lem:distcode`) -/

/-- Uniform random distribution on candidate distance codes `{0, 1}^a → {0, 1}^b`
(`main.tex:223`). -/
noncomputable def randomDistanceCodePMF (a b : ℕ) : PMF (BitString a → BitString b) :=
  Cslib.Probability.PMF.uniformOfFintype (BitString a → BitString b)

private theorem exp_neg_three_le_two_pow_neg_four :
    Real.exp (-3) ≤ (2 : ℝ) ^ (-4 : ℤ) := by
  have h1 : (2 : ℝ) ^ 4 ≤ Real.exp 3 := by
    have he : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
    have h3 : (2.7182818283 : ℝ) ^ 3 < (Real.exp 1) ^ 3 :=
      pow_lt_pow_left₀ he (by norm_num) (by norm_num)
    rw [← Real.exp_nat_mul, mul_one] at h3
    norm_num at h3 ⊢
    linarith
  rw [Real.exp_neg, zpow_neg]
  exact inv_anti₀ (by positivity) h1

/-- Choosing each codeword independently uniformly at random from `{0, 1}^b` produces an
`(a, δ)`-distance code with probability at least `1 - 2^(-2a)` whenever
`δ < 1/2` (in particular for `δ ∈ (0, 1/2)`) and `b ≥ 12 (1 - 2 δ)^(-2) a`
(`main.tex:237`, proof of Lemma `lem:distcode`). -/
theorem randomDistanceCode_prob_isDistanceCode {a b : ℕ} {δ : ℝ}
    (hδ1 : δ < 1 / 2)
    (hb : 12 * (1 - 2 * δ) ^ (-2 : ℤ) * (a : ℝ) ≤ (b : ℝ)) :
    1 - (2 : ℝ) ^ (-(2 * a : ℤ)) ≤
      ((randomDistanceCodePMF a b).toOuterMeasure {D | IsDistanceCode a δ b D}).toReal := by
  classical
  let μ := randomDistanceCodePMF a b
  -- Handle `a = 0`: `{0, 1}^0` has only one element so there are no distinct pairs.
  by_cases ha : a = 0
  · subst ha
    have huniv : {D : BitString 0 → BitString b | IsDistanceCode 0 δ b D} = Set.univ := by
      refine Set.eq_univ_iff_forall.mpr fun D x y hxy ↦ ?_
      exact absurd (Subsingleton.elim x y) hxy
    rw [huniv]
    simp
  have hpair : ∀ x y : BitString a, x ≠ y →
      (μ.toOuterMeasure {D : BitString a → BitString b |
        (hammingDist (D x) (D y) : ℝ) < δ * (b : ℝ)}).toReal ≤ (2 : ℝ) ^ (-(4 * a : ℤ)) := by
    intro x y hxy
    -- Restricting a uniform map `BitString a → BitString b` to `{x, y}` yields independent uniform
    -- bitstrings, and their coordinatewise XOR is a product of `b` fair coins.
    let pairBit : (BitString a → BitString b) → BitString b := fun D i ↦ xor (D x i) (D y i)
    have hmap : μ.map pairBit =
        Cslib.Probability.PMF.pi (fun _ : Fin b ↦ Cslib.Probability.PMF.uniformOfFintype Bool) := by
      rw [Cslib.Probability.PMF.pi_uniformOfFintype]
      let e : (BitString a → BitString b) ≃
          BitString b × ({z : BitString a // z ≠ x} → BitString b) :=
        { toFun := fun D ↦ (pairBit D, fun z ↦ D z.1)
          invFun := fun p z ↦
            if h : z = x then (fun i ↦ xor (p.1 i) (p.2 ⟨y, hxy.symm⟩ i)) else p.2 ⟨z, h⟩
          left_inv := fun D ↦ by
            funext z i
            by_cases h : z = x
            · subst h
              simp [pairBit]
            · simp [h]
          right_inv := fun ⟨s, g⟩ ↦ by
            refine Prod.ext ?_ ?_
            · funext i
              simp [pairBit, hxy.symm]
            · funext z
              simp [z.2] }
      have heq : pairBit = Prod.fst ∘ e := rfl
      rw [heq, ← PMF.map_comp, show μ.map e = Cslib.Probability.PMF.uniformOfFintype _ from by
        ext p
        simp only [μ, randomDistanceCodePMF, PMF.map_apply,
          Cslib.Probability.PMF.uniformOfFintype_apply]
        rw [tsum_eq_single (e.symm p)]
        · simp [Fintype.card_congr e]
        · intro D hD
          exact ite_eq_right fun h ↦ hD (by rw [h, e.symm_apply_apply])]
      exact Cslib.Probability.PMF.uniformOfFintype_prod_map_fst
    have hdist : ∀ D : BitString a → BitString b,
        (hammingDist (D x) (D y) : ℝ) =
          ∑ i : Fin b, if pairBit D i = true then (1 : ℝ) else 0 := by
      intro D
      rw [hammingDist, Finset.sum_boole]
      congr 1
    let score : Fin b → Bool → ℝ := fun _ bit ↦ if bit = true then 1 else 0
    have hscore : ∀ (i : Fin b) (bit : Bool),
        bit ∈ (Cslib.Probability.PMF.uniformOfFintype Bool).support →
          score i bit ∈ Set.Icc (0 : ℝ) 1 := by
      intro _ bit _
      cases bit <;> simp [score]
    have hmean : ∑ _i : Fin b, ∑ bit : Bool,
        ((Cslib.Probability.PMF.uniformOfFintype Bool) bit).toReal * score _i bit =
          (b : ℝ) / 2 := by
      have h1 : ∀ i : Fin b, ∑ bit : Bool,
          ((Cslib.Probability.PMF.uniformOfFintype Bool) bit).toReal * score i bit =
            (1 : ℝ) / 2 := by
        intro i
        simp [score, Cslib.Probability.PMF.uniformOfFintype_apply]
      simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    have hcher := Cslib.Probability.PMF.pi_sum_le_one_sub_mul
      (p := fun _ : Fin b ↦ Cslib.Probability.PMF.uniformOfFintype Bool) score hscore
      (μ := (b : ℝ) / 2) (δ := 1 - 2 * δ) (by rw [hmean]) (by linarith)
    have hthresh : (1 - (1 - 2 * δ)) * ((b : ℝ) / 2) = δ * (b : ℝ) := by ring
    rw [hthresh] at hcher
    have hsub : {D : BitString a → BitString b | (hammingDist (D x) (D y) : ℝ) < δ * (b : ℝ)} ⊆
        pairBit ⁻¹' {s : BitString b | ∑ i : Fin b, score i (s i) ≤ δ * (b : ℝ)} := by
      intro D hD
      simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hD ⊢
      rw [← hdist D]
      exact hD.le
    calc (μ.toOuterMeasure {D | (hammingDist (D x) (D y) : ℝ) < δ * (b : ℝ)}).toReal
        ≤ (μ.toOuterMeasure (pairBit ⁻¹' {s | ∑ i : Fin b, score i (s i) ≤ δ * (b : ℝ)})).toReal :=
          ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
            (μ.toOuterMeasure.mono hsub)
      _ = ((μ.map pairBit).toOuterMeasure {s | ∑ i : Fin b, score i (s i) ≤
        δ * (b : ℝ)}).toReal := by
          rw [PMF.toOuterMeasure_map_apply]
      _ ≤ Real.exp (-((1 - 2 * δ) ^ 2 * ((b : ℝ) / 2) / 2)) := by
          rw [hmap]
          exact hcher
      _ ≤ Real.exp (-(3 * (a : ℝ))) := by
          apply Real.exp_le_exp.mpr
          have h12 : 0 < 1 - 2 * δ := by linarith
          have hpos : 0 < (1 - 2 * δ) ^ 2 := sq_pos_of_pos h12
          have hb' : 12 * (a : ℝ) ≤ (1 - 2 * δ) ^ 2 * (b : ℝ) := by
            have hz : (1 - 2 * δ) ^ (-2 : ℤ) = ((1 - 2 * δ) ^ 2)⁻¹ := by
              rw [zpow_neg]
              norm_cast
            rw [hz] at hb
            have hmul := mul_le_mul_of_nonneg_left hb hpos.le
            have hlhs : (1 - 2 * δ) ^ 2 * (12 * ((1 - 2 * δ) ^ 2)⁻¹ * (a : ℝ)) = 12 * (a : ℝ) := by
              rw [← mul_assoc, mul_left_comm ((1 -
                2 * δ) ^ 2) 12, mul_inv_cancel₀ hpos.ne', mul_one]
            linarith
          linarith
      _ ≤ (2 : ℝ) ^ (-(4 * a : ℤ)) := by
          have hexp_eq : Real.exp (-(3 * (a : ℝ))) = (Real.exp (-3)) ^ a := by
            rw [← Real.exp_nat_mul]
            congr 1
            ring
          rw [hexp_eq]
          calc (Real.exp (-3)) ^ a
              ≤ ((2 : ℝ) ^ (-4 : ℤ)) ^ a :=
                pow_le_pow_left₀ (Real.exp_pos _).le exp_neg_three_le_two_pow_neg_four a
            _ = (2 : ℝ) ^ (-(4 * a : ℤ)) := by
                rw [← zpow_natCast, ← zpow_mul, neg_mul]
  -- Union bound over all unordered (or ordered) pairs `(x, y)` with `x ≠ y`.
  let pairs : Finset (BitString a × BitString a) :=
    Finset.univ.filter fun p ↦ p.1 ≠ p.2
  have hfail :
      (μ.toOuterMeasure {D : BitString a → BitString b | ¬ IsDistanceCode a δ b D}).toReal ≤
        (2 : ℝ) ^ (-(2 * a : ℤ)) := by
    have hsub : {D : BitString a → BitString b | ¬ IsDistanceCode a δ b D} ⊆
        ⋃ p ∈ pairs, {D : BitString a → BitString b |
          (hammingDist (D p.1) (D p.2) : ℝ) < δ * (b : ℝ)} := by
      intro D hD
      simp only [Set.mem_ofPred_eq, IsDistanceCode, not_forall, not_le] at hD
      obtain ⟨x, y, hxy, hlt⟩ := hD
      exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ (x, y), hxy⟩) hlt
    calc (μ.toOuterMeasure {D | ¬ IsDistanceCode a δ b D}).toReal
        ≤ (μ.toOuterMeasure (⋃ p ∈ pairs, {D |
            (hammingDist (D p.1) (D p.2) : ℝ) < δ * (b : ℝ)})).toReal :=
          ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
            (μ.toOuterMeasure.mono hsub)
      _ ≤ ∑ p ∈ pairs, (μ.toOuterMeasure {D |
            (hammingDist (D p.1) (D p.2) : ℝ) < δ * (b : ℝ)}).toReal :=
          Cslib.Probability.PMF.toOuterMeasure_toReal_biUnion_finset_le μ _ _
      _ ≤ ∑ _p ∈ pairs, (2 : ℝ) ^ (-(4 * a : ℤ)) :=
          Finset.sum_le_sum fun p hp ↦ hpair p.1 p.2 (Finset.mem_filter.mp hp).2
      _ = (pairs.card : ℝ) * (2 : ℝ) ^ (-(4 * a : ℤ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (((2 ^ a) * (2 ^ a) : ℕ) : ℝ) * (2 : ℝ) ^ (-(4 * a : ℤ)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hcard : pairs.card ≤ 2 ^ a * 2 ^ a := by
            calc pairs.card ≤ (Finset.univ : Finset (BitString a × BitString a)).card :=
                  Finset.card_le_card (Finset.filter_subset _ _)
              _ = 2 ^ a * 2 ^ a := by
                  rw [Finset.card_univ, Fintype.card_prod, Cslib.BitString.card]
          exact_mod_cast hcard
      _ = (2 : ℝ) ^ (-(2 * a : ℤ)) := by
          rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ← pow_add, ← zpow_natCast,
            ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
          congr 1
          omega
  have hcompl := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl μ
    {D : BitString a → BitString b | IsDistanceCode a δ b D}
  have hcomp_eq : {D : BitString a → BitString b | IsDistanceCode a δ b D}ᶜ =
      {D : BitString a → BitString b | ¬ IsDistanceCode a δ b D} := rfl
  rw [hcomp_eq] at hcompl
  linarith

/-- **Lemma `lem:distcode`** (`main.tex:218`): for any `δ < 1/2` (in particular `δ ∈ (0, 1/2)`),
`a : ℕ`, and `cδ : ℕ` with `cδ ≥ 12 (1 - 2 δ)^(-2)`, there exists an `(a, δ)`-distance code of
length `b = cδ * a`. -/
theorem exists_distanceCode {a cδ : ℕ} {δ : ℝ} (hδ1 : δ < 1 / 2)
    (hcδ : 12 * (1 - 2 * δ) ^ (-2 : ℤ) ≤ (cδ : ℝ)) :
    ∃ D : BitString a → BitString (cδ * a), IsDistanceCode a δ (cδ * a) D := by
  by_cases ha : a = 0
  · subst ha
    exact ⟨fun _ ↦ Fin.elim0, fun x y hxy ↦ absurd (Subsingleton.elim x y) hxy⟩
  · have hb : 12 * (1 - 2 * δ) ^ (-2 : ℤ) * (a : ℝ) ≤ ((cδ * a : ℕ) : ℝ) := by
      rw [Nat.cast_mul]
      exact mul_le_mul_of_nonneg_right hcδ (Nat.cast_nonneg a)
    have hprob := randomDistanceCode_prob_isDistanceCode hδ1 hb
    have hlt : (2 : ℝ) ^ (-(2 * a : ℤ)) < 1 := by
      have hcast : (2 : ℝ) ^ (-(2 * a : ℤ)) = ((2 : ℝ) ^ (2 * a))⁻¹ := by
        rw [zpow_neg]
        norm_cast
      rw [hcast, inv_lt_one_iff₀]
      right
      exact one_lt_pow₀ (by norm_num) (by omega)
    have hpos : 0 < ((randomDistanceCodePMF a (cδ * a)).toOuterMeasure
        {D | IsDistanceCode a δ (cδ * a) D}).toReal := by linarith
    obtain ⟨D, hD, _⟩ :=
      (Cslib.Probability.PMF.toOuterMeasure_toReal_pos_iff _ _).mp hpos
    exact ⟨D, hD⟩

/-! ### Position of the `i`-th One and the Combined Code `CD(r, m)` -/

/-- Position of the `i`-th `1` (0-indexed) in a binary string `s`, or `none` (`NULL`) if `s` has
at most `i` ones (`main.tex:256`). -/
def nthOnePos {b : ℕ} (s : BitString b) (i : ℕ) : Option (Fin b) :=
  if h : i < (onesFinset s).card then
    some ((onesFinset s).orderEmbOfFin rfl ⟨i, h⟩)
  else none

theorem nthOnePos_eq_some_iff {b : ℕ} (s : BitString b) (i : ℕ) (j : Fin b) :
    nthOnePos s i = some j ↔
      ∃ h : i < (onesFinset s).card, (onesFinset s).orderEmbOfFin rfl ⟨i, h⟩ = j := by
  unfold nthOnePos
  split_ifs with h
  · simp [h]
  · simp [h]

theorem nthOnePos_isSome {b : ℕ} (s : BitString b) {i : ℕ} (hi : i < weight s) :
    (nthOnePos s i).isSome := by
  have hi' : i < (onesFinset s).card := (card_onesFinset s).symm ▸ hi
  simp [nthOnePos, hi']

theorem apply_eq_true_of_nthOnePos_eq_some {b : ℕ} {s : BitString b} {i : ℕ} {j : Fin b}
    (h : nthOnePos s i = some j) : s j = true := by
  obtain ⟨hi, rfl⟩ := (nthOnePos_eq_some_iff s i j).mp h
  exact mem_onesFinset.mp ((onesFinset s).orderEmbOfFin_mem rfl ⟨i, hi⟩)

theorem nthOnePos_injective {b : ℕ} (s : BitString b) {i₁ i₂ : ℕ} {j : Fin b}
    (h₁ : nthOnePos s i₁ = some j) (h₂ : nthOnePos s i₂ = some j) : i₁ = i₂ := by
  obtain ⟨hi₁, hj₁⟩ := (nthOnePos_eq_some_iff s i₁ j).mp h₁
  obtain ⟨hi₂, hj₂⟩ := (nthOnePos_eq_some_iff s i₂ j).mp h₂
  have heq := ((onesFinset s).orderEmbOfFin rfl).injective (hj₁.trans hj₂.symm)
  exact congrArg Fin.val heq

/-- The combined code `CD(r, m)` (`main.tex:260`): writes the bits of `D(m)` into the positions
where `C(r)` has `1`s and leaves all other positions `0`. -/
def combinedCode {aC aD b L : ℕ}
    (C : BitString aC → BitString b) (D : BitString aD → BitString L)
    (r : BitString aC) (m : BitString aD) : BitString b :=
  fun j ↦ decide (∃ i : Fin L, nthOnePos (C r) i = some j ∧ D m i = true)

/-- Extracts the length-`L` subsequence of `y` at the first `L` one-positions of `s`
(`main.tex:385`). -/
def extractAtOnes {b : ℕ} (s y : BitString b) (L : ℕ) : BitString L :=
  fun i ↦ match nthOnePos s i with
    | some j => y j
    | none => false

/-- Evaluating `extractAtOnes s y L` at index `i` when `nthOnePos s i = some j` yields `y j`. -/
theorem extractAtOnes_apply_of_nthOnePos {b : ℕ} {s y : BitString b} {L : ℕ}
    {i : Fin L} {j : Fin b} (h : nthOnePos s i = some j) :
    extractAtOnes s y L i = y j := by
  simp [extractAtOnes, h]

theorem combinedCode_apply_eq_true_iff {aC aD b L : ℕ}
    (C : BitString aC → BitString b) (D : BitString aD → BitString L)
    (r : BitString aC) (m : BitString aD) (j : Fin b) :
    combinedCode C D r m j = true ↔
      ∃ i : Fin L, nthOnePos (C r) i = some j ∧ D m i = true := by
  simp [combinedCode]

theorem beep_eq_true_of_combinedCode_eq_true {aC aD b L : ℕ}
    (C : BitString aC → BitString b) (D : BitString aD → BitString L)
    (r : BitString aC) (m : BitString aD) {j : Fin b}
    (h : combinedCode C D r m j = true) : C r j = true := by
  obtain ⟨_, hpos, _⟩ := (combinedCode_apply_eq_true_iff C D r m j).mp h
  exact apply_eq_true_of_nthOnePos_eq_some hpos

theorem combinedCode_at_nthOnePos {aC aD b L : ℕ}
    (C : BitString aC → BitString b) (D : BitString aD → BitString L)
    (r : BitString aC) (m : BitString aD) {i : Fin L} {j : Fin b}
    (hpos : nthOnePos (C r) i = some j) :
    combinedCode C D r m j = D m i := by
  cases hD : D m i
  · rw [Bool.eq_false_iff]
    intro htrue
    obtain ⟨i', hpos', hD'⟩ := (combinedCode_apply_eq_true_iff C D r m j).mp htrue
    have hi : i' = i := Fin.ext (nthOnePos_injective (C r) hpos' hpos)
    subst hi
    rw [hD] at hD'
    exact Bool.false_ne_true hD'
  · exact (combinedCode_apply_eq_true_iff C D r m j).mpr ⟨i, hpos, hD⟩

/-- Extracting `CD(r, m)` at the one-positions of `C(r)` recovers `D(m)` exactly whenever
`weight (C r) = L`. -/
theorem extractAtOnes_combinedCode {aC aD b L : ℕ}
    (C : BitString aC → BitString b) (D : BitString aD → BitString L)
    (r : BitString aC) (m : BitString aD) (hw : weight (C r) = L) :
    extractAtOnes (C r) (combinedCode C D r m) L = D m := by
  funext i
  have hi : (i : ℕ) < weight (C r) := hw.symm ▸ i.isLt
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp (nthOnePos_isSome (C r) hi)
  simp only [extractAtOnes, hj]
  exact combinedCode_at_nthOnePos C D r m hj

/-- In Phase 2, if `y` is the noiseless superimposition of `CD(r_w, m_w)` with `other` codewords
whose beep-code superimposition is `otherBeep`, then the Hamming distance between `D(m_w)` and the
extracted subsequence `extractAtOnes (C r_w) y L` is bounded by `weight (bitAnd (C r_w) otherBeep)`
(`main.tex:387`). -/
theorem hammingDist_extractAtOnes_le_weight_bitAnd {aC aD b L : ℕ}
    (C : BitString aC → BitString b) (D : BitString aD → BitString L)
    (r : BitString aC) (m : BitString aD) (hw : weight (C r) = L)
    (other otherBeep : BitString b)
    (hle : ∀ j, other j = true → otherBeep j = true) :
    hammingDist (D m) (extractAtOnes (C r) (bitOr (combinedCode C D r m) other) L) ≤
      weight (bitAnd (C r) otherBeep) := by
  rw [hammingDist, ← card_onesFinset]
  let f : Fin L → Fin b := fun i ↦
    (onesFinset (C r)).orderEmbOfFin (card_onesFinset (C r) ▸ hw) i
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro i hi
    rw [Finset.mem_coe, Finset.mem_filter] at hi
    have hpos : nthOnePos (C r) i = some (f i) := by
      rw [nthOnePos_eq_some_iff]
      refine ⟨(card_onesFinset (C r)).symm ▸ (hw.symm ▸ i.isLt), rfl⟩
    have hmem : C r (f i) = true := apply_eq_true_of_nthOnePos_eq_some hpos
    have hdiff : D m i ≠ (combinedCode C D r m (f i) || other (f i)) := by
      simpa only [extractAtOnes, hpos, bitOr_apply] using hi.2
    rw [combinedCode_at_nthOnePos C D r m hpos] at hdiff
    have hother : other (f i) = true := by
      cases ho : other (f i)
      · rw [ho, Bool.or_false] at hdiff
        exact absurd rfl hdiff
      · rfl
    exact Finset.mem_coe.mpr
      (mem_onesFinset.mpr (by rw [bitAnd_apply, hmem, hle (f i) hother]; rfl))
  · intro i₁ _ i₂ _ h
    exact ((onesFinset (C r)).orderEmbOfFin _).injective h

/-! ### Non-Vacuity Witnesses -/

/-- Non-degenerate witness that `IsSuperimposedCode` is inhabited (identity code of weight 1). -/
theorem exists_nondegenerate_superimposedCode :
    ∃ C : BitString 2 → BitString 4, IsSuperimposedCode 2 2 4 C := by
  let C : BitString 2 → BitString 4 := fun x j ↦ decide ((BitString.equivFin 2 x : ℕ) = (j : ℕ))
  refine ⟨C, fun S T _ _ hST ↦ ?_⟩
  ext x
  have hx := congrFun hST (BitString.equivFin 2 x)
  have hmem : ∀ U : Finset (BitString 2),
      superimpose C U (BitString.equivFin 2 x) = true ↔ x ∈ U := by
    intro U
    rw [superimpose_apply_eq_true]
    constructor
    · rintro ⟨y, hy, hyx⟩
      have heq : BitString.equivFin 2 y = BitString.equivFin 2 x :=
        Fin.ext (by simpa [C] using hyx)
      rwa [← (BitString.equivFin 2).injective heq]
    · intro hxU
      exact ⟨x, hxU, by simp [C]⟩
  rw [← hmem S, ← hmem T, hx]

/-- Non-degenerate witness that `IsBeepCode` is inhabited for `a = 2, k = 3, c = 5`. -/
theorem exists_nondegenerate_beepCode :
    ∃ C : BitString 2 → BitString (5 ^ 2 * 3 * 2),
      IsBeepCode 2 3 (1 / (5 : ℝ)) (5 ^ 2 * 3 * 2) C :=
  exists_beepCode (a := 2) (k := 3) (c := 5) (by omega) (by omega)

/-- Non-degenerate witness that `IsDistanceCode` is inhabited for `a = 2, δ = 1/3, cδ = 108`. -/
theorem exists_nondegenerate_distanceCode :
    ∃ D : BitString 2 → BitString (108 * 2),
      IsDistanceCode 2 (1 / 3 : ℝ) (108 * 2) D :=
  exists_distanceCode (a := 2) (cδ := 108) (δ := 1 / 3) (by norm_num) (by norm_num)

end Papers.arxiv_2303_15346
