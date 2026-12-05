module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krishna Gopal Benerjee, Adrish Banerjee,
   "Bounds on Size of Homopolymer Free Codes", arXiv:2305.10741 (v1),
   https://arxiv.org/abs/2305.10741. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2305_10741/README.md.
-/

public import Papers.arxiv_2305_10741.Enumeration

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FinCases

/-!
# Closed-Form HF Sphere Sizes of Radius 1 and 2 (Lemmas 3.4 and 3.5)

This module formalizes Lemmas 3.4–3.5 and Appendix A of `arXiv:2305.10741v1`:
1. **Radius-1 HF sphere size**: Lemma 3.4 (`V 1 gen`), giving exact formulas for
   `|(hfSphere a 1)|` over `ℤ` (`card_hfSphere_one_int`) and `ℕ` (`card_hfSphere_one`), plus the
   length-1 formula (`card_hfSphere_one_of_len_one`).
2. **Radius-2 HF sphere size**: Lemma 3.5 (`V 2 gen`, `App. V 2 gen proof`), proving the exact
   length-2 formula (`card_hfSphere_two_of_len_two`) and the repaired length `n ≥ 3` formula over
   `ℤ` (`card_hfSphere_two_int`) and `ℕ` (`card_hfSphere_two`).

## Main declarations
* `card_hfSphere_one_of_len_one`, `card_hfSphere_one_int`, `card_hfSphere_one`.
* `card_hfSphere_two_of_len_two`, `card_hfSphere_two_int`, `card_hfSphere_two`.

## Source correspondence
* `Arxiv.tex` (`arXiv:2305.10741v1`):
  * Lemma `\label{V 1 gen}` (lines 315–334): `card_hfSphere_one_int`, `card_hfSphere_one`.
  * Lemma `\label{V 2 gen}` & Appendix `\label{App. V 2 gen proof}` (lines 335–354, 647–784):
    `card_hfSphere_two_of_len_two`, `card_hfSphere_two_int`, `card_hfSphere_two`.

## Formalization Notes
* **Lemma 3.5 (`\label{V 2 gen}`, Eq. `eq: V 2 gen`, Appendix A)**: requires `n ≥ 3`, replaces the
  duplicated Case 3 sum `2(q-2) ∑_{j=3}^{n-1}` with
  `(q-2) (∑_{j=3}^{n-1} ((q-3)+τ_j^{(2)}) + ∑_{i=2}^{n-2} ((q-3)+τ_i^{(2)}))`, and corrects the
  Case 4 sign `((q-3) - τ_i^{(2)})` to `((q-3) + τ_i^{(2)})`. Explicit counterexamples are proved
  in `PeriodicSpheres.lean` and documented in `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2305_10741

open Finset

/-! ### Coordinate-update helpers for radius-1 and radius-2 spheres -/

section SphereHelpers

private lemma a_eq_of_val {n : ℕ} {α : Type*} (a : Fin n → α) {i j : Fin n} (h : i.1 = j.1) :
    a i = a j := congrArg a (Fin.ext h)

private lemma sum_Ico_shift_one {M : Type*} [AddCommMonoid M] (f g : ℕ → M) (a b : ℕ)
    (h : ∀ k ∈ Finset.Ico a b, f k = g (k + 1)) :
    ∑ k ∈ Finset.Ico a b, f k = ∑ k ∈ Finset.Ico (a + 1) (b + 1), g k := by
  rw [← Finset.sum_Ico_add' g a b 1]; exact Finset.sum_congr rfl h

private def allowedSingle {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (a : Fin n → α) (j : Fin n) : Finset α :=
  Finset.univ.filter fun b ↦
    b ≠ a j ∧ (∀ h : 0 < j.1, b ≠ a ⟨j.1 - 1, by omega⟩) ∧
      (∀ h : j.1 + 1 < n, b ≠ a ⟨j.1 + 1, h⟩)

private lemma mem_allowedSingle {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    {a : Fin n → α} {j : Fin n} {b : α} :
    b ∈ allowedSingle a j ↔
      b ≠ a j ∧ (∀ h : 0 < j.1, b ≠ a ⟨j.1 - 1, by omega⟩) ∧
        (∀ h : j.1 + 1 < n, b ≠ a ⟨j.1 + 1, h⟩) := by simp [allowedSingle]

private lemma isHFSeq_update_iff {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    {a : Fin n → α} (ha : IsHFSeq a) {j : Fin n} {b : α} (hb : b ≠ a j) :
    IsHFSeq (Function.update a j b) ↔ b ∈ allowedSingle a j := by
  rw [isHFSeq_iff, mem_allowedSingle]
  refine ⟨fun hz ↦ ⟨hb, fun hj0 ↦ ?_, fun hjn ↦ ?_⟩, fun ⟨_, hprev, hnext⟩ k hk ↦ ?_⟩
  · have hk := hz ⟨j.1 - 1, by omega⟩ (by dsimp only; omega)
    dsimp only at hk; simp only [Function.update_apply, Fin.ext_iff] at hk
    split_ifs at hk <;> first | omega | exact hk.symm
  · have hk := hz j hjn
    simp only [Function.update_apply, Fin.ext_iff] at hk; split_ifs at hk <;> omega
  · simp only [Function.update_apply, Fin.ext_iff]
    split_ifs
    · omega
    · rw [a_eq_of_val a (i := ⟨k.1 + 1, hk⟩) (j := ⟨j.1 + 1, by omega⟩) (by dsimp only; omega)]
      exact hnext (by omega)
    · rw [a_eq_of_val a (i := k) (j := ⟨j.1 - 1, by omega⟩) (by dsimp only; omega)]
      exact (hprev (by omega)).symm
    · exact ha.ne_succ hk

private lemma hammingDist_update {n : ℕ} {α : Type*} [DecidableEq α]
    {a : Fin n → α} {j : Fin n} {b : α} (hb : b ≠ a j) :
    hammingDist a (Function.update a j b) = 1 := by
  have hfilt : (Finset.univ.filter fun k : Fin n ↦ a k ≠ Function.update a j b k) = {j} := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Function.update_apply]
    split_ifs with hkj
    · subst hkj; simp [hb.symm]
    · simp [hkj]
  simpa [hammingDist] using congrArg Finset.card hfilt

private lemma hfSphere_one_eq_biUnion {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    {a : Fin n → α} (ha : IsHFSeq a) :
    hfSphere a 1 =
      Finset.univ.biUnion fun j : Fin n ↦ (allowedSingle a j).image (Function.update a j) := by
  ext z; rw [mem_hfSphere, Finset.mem_biUnion]
  constructor
  · rintro ⟨hz, hd⟩
    obtain ⟨j, hj⟩ := Finset.card_eq_one.mp (by simpa [hammingDist] using hd)
    have hmem : j ∈ Finset.univ.filter (fun k : Fin n ↦ a k ≠ z k) := by
      rw [hj]; exact Finset.mem_singleton_self j
    have hne : z j ≠ a j := ((Finset.mem_filter.mp hmem).2).symm
    have hz_eq : Function.update a j (z j) = z := by
      ext k; simp only [Function.update_apply]
      split_ifs with hkj
      · rw [hkj]
      · by_contra hnek
        have hkm : k ∈ Finset.univ.filter (fun i : Fin n ↦ a i ≠ z i) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ k, fun h ↦ hnek h⟩
        rw [hj, Finset.mem_singleton] at hkm; exact hkj hkm
    exact ⟨j, Finset.mem_univ j, Finset.mem_image.mpr
      ⟨z j, (isHFSeq_update_iff ha hne).mp (by rwa [hz_eq]), hz_eq⟩⟩
  · rintro ⟨j, _, hz⟩
    rcases Finset.mem_image.mp hz with ⟨b, hb, rfl⟩
    have hne : b ≠ a j := (mem_allowedSingle.mp hb).1
    exact ⟨(isHFSeq_update_iff ha hne).mpr hb, hammingDist_update hne⟩

private lemma card_univ_erase_two {α : Type*} [Fintype α] [DecidableEq α]
    (x₀ x₁ : α) (h01 : x₀ ≠ x₁) :
    (((Finset.univ.erase x₀).erase x₁).card : ℤ) = (Fintype.card α : ℤ) - 2 := by
  have hmem : x₁ ∈ Finset.univ.erase x₀ := Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ _⟩
  have h2 : 1 < Fintype.card α := Fintype.one_lt_card_iff.mpr ⟨x₀, x₁, h01⟩
  rw [Finset.card_erase_of_mem hmem, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  omega

private lemma card_allowedSingle_zero {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (hn : 2 ≤ n) {a : Fin n → α} (ha : IsHFSeq a) :
    ((allowedSingle a ⟨0, by omega⟩).card : ℤ) = (Fintype.card α : ℤ) - 2 := by
  have heq : allowedSingle a ⟨0, by omega⟩ =
      (Finset.univ.erase (a ⟨0, by omega⟩)).erase (a ⟨1, by omega⟩) := by
    ext b; simp only [mem_allowedSingle, Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun ⟨h0, _, hnext⟩ ↦ ⟨hnext (by omega), h0⟩,
      fun ⟨h1, h0⟩ ↦ ⟨h0, fun h ↦ by omega, fun _ ↦ h1⟩⟩
  rw [heq]; exact card_univ_erase_two _ _ (ha.ne_succ (by omega))

private lemma card_allowedSingle_last {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (hn : 2 ≤ n) {a : Fin n → α} (ha : IsHFSeq a) :
    ((allowedSingle a ⟨n - 1, by omega⟩).card : ℤ) = (Fintype.card α : ℤ) - 2 := by
  have heq : allowedSingle a ⟨n - 1, by omega⟩ =
      (Finset.univ.erase (a ⟨n - 1, by omega⟩)).erase (a ⟨n - 2, by omega⟩) := by
    ext b; simp only [mem_allowedSingle, Finset.mem_erase, Finset.mem_univ, and_true]
    refine ⟨fun ⟨h1, hprev, _⟩ ↦ ?_, fun ⟨h2, h1⟩ ↦ ⟨h1, fun _ ↦ ?_, fun h ↦ by omega⟩⟩
    · have hp := hprev (by omega)
      rw [a_eq_of_val a (i := ⟨n - 1 - 1, by omega⟩) (j := ⟨n - 2, by omega⟩)
        (by dsimp only; omega)] at hp; exact ⟨hp, h1⟩
    · rw [a_eq_of_val a (i := ⟨n - 1 - 1, by omega⟩) (j := ⟨n - 2, by omega⟩)
        (by dsimp only; omega)]; exact h2
  have hne : a ⟨n - 1, by omega⟩ ≠ a ⟨n - 2, by omega⟩ := by
    rw [a_eq_of_val a (i := ⟨n - 1, by omega⟩) (j := ⟨n - 2 + 1, by omega⟩) (by dsimp only; omega)]
    exact (ha.ne_succ (i := n - 2) (by omega)).symm
  rw [heq]; exact card_univ_erase_two _ _ hne

private lemma card_allowedSingle_mid {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    {a : Fin n → α} (ha : IsHFSeq a) {j : Fin n} (hj0 : 0 < j.1) (hjn : j.1 + 1 < n) :
    ((allowedSingle a j).card : ℤ) = (Fintype.card α : ℤ) - 3 + (tau a 2 (j.1 + 1) : ℤ) := by
  let x₀ := a ⟨j.1 - 1, by omega⟩; let x₁ := a j; let x₂ := a ⟨j.1 + 1, hjn⟩
  have h01 : x₀ ≠ x₁ := by
    dsimp only [x₀, x₁]
    rw [a_eq_of_val a (i := j) (j := ⟨j.1 - 1 + 1, by omega⟩) (by dsimp only; omega)]
    exact ha.ne_succ (i := j.1 - 1) (by omega)
  have heq : allowedSingle a j = ((Finset.univ.erase x₁).erase x₀).erase x₂ := by
    ext b; simp only [mem_allowedSingle, Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun ⟨hb1, hprev, hnext⟩ ↦ ⟨hnext hjn, hprev hj0, hb1⟩,
      fun ⟨hb2, hb0, hb1⟩ ↦ ⟨hb1, fun _ ↦ hb0, fun _ ↦ hb2⟩⟩
  have htau : tau a 2 (j.1 + 1) = if x₀ = x₂ then 1 else 0 := by
    rw [tau_eq_ite a (by omega) (by omega),
      a_eq_of_val a (i := ⟨j.1 + 1 - 2, by omega⟩) (j := ⟨j.1 - 1, by omega⟩)
        (by dsimp only; omega),
      a_eq_of_val a (i := ⟨j.1 + 1 - 2 + 2, by omega⟩) (j := ⟨j.1 + 1, hjn⟩)
        (by dsimp only; omega)]
  have hcard1 := card_univ_erase_two x₁ x₀ h01.symm
  rw [heq, htau]
  by_cases h02 : x₀ = x₂
  · rw [Finset.erase_eq_self.mpr (by rw [h02]; exact Finset.notMem_erase _ _), hcard1]
    simp [h02]; ring
  · have hmem2 : x₂ ∈ (Finset.univ.erase x₁).erase x₀ := Finset.mem_erase.mpr
      ⟨Ne.symm h02, Finset.mem_erase.mpr ⟨(ha.ne_succ hjn).symm, Finset.mem_univ _⟩⟩
    have hpos2 : 0 < ((Finset.univ.erase x₁).erase x₀).card := Finset.card_pos.mpr ⟨_, hmem2⟩
    rw [Finset.card_erase_of_mem hmem2]; simp only [h02, ↓reduceIte]; omega

end SphereHelpers

/-! ### Lemma 3.4: Exact size of the radius-1 HF sphere -/

section RadiusOne

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- For any length-1 sequence `a : Fin 1 → α`, `(hfSphere a 1).card = Fintype.card α - 1`. -/
theorem card_hfSphere_one_of_len_one (a : Fin 1 → α) :
    (hfSphere a 1).card = Fintype.card α - 1 := by
  have heq : hfSphere a 1 = (Finset.univ.erase (a 0)).image (fun b _ ↦ b) := by
    ext z; rw [mem_hfSphere, Finset.mem_image]
    constructor
    · rintro ⟨_, hd⟩
      have hne : z 0 ≠ a 0 := fun h ↦ by
        have hza : z = a := by ext i; fin_cases i; exact h
        rw [hza, hammingDist_self] at hd; omega
      exact ⟨z 0, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩, by ext i; fin_cases i; rfl⟩
    · rintro ⟨b, hb, rfl⟩
      exact ⟨isHFSeq_one _, by simp [hammingDist, Finset.card_filter,
        (Finset.mem_erase.mp hb).1.symm]⟩
  rw [heq, Finset.card_image_of_injective _ (fun b₁ b₂ h ↦ congrFun h 0),
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]

/-- For any `1 ≤ n` and HF sequence `a : Fin n → α`, the radius-1 HF sphere cardinality over `ℤ` is
`2 + n * (q - 3) + ∑ i ∈ Ico 2 n, tau a 2 i` where `q = Fintype.card α`. -/
theorem card_hfSphere_one_int {n : ℕ} (hn : 1 ≤ n) {a : Fin n → α} (ha : IsHFSeq a) :
    ((hfSphere a 1).card : ℤ) =
      2 + (n : ℤ) * ((Fintype.card α : ℤ) - 3) + ∑ i ∈ Finset.Ico 2 n, (tau a 2 i : ℤ) := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · have hpos : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨a 0⟩
    rw [card_hfSphere_one_of_len_one a, Finset.Ico_eq_empty_of_le (by omega), Finset.sum_empty]
    omega
  · have hdisj : ((Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint
        fun j ↦ (allowedSingle a j).image (Function.update a j) := by
      intro j₁ _ j₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      rintro w hw₁ hw₂
      rcases Finset.mem_image.mp hw₁ with ⟨b₁, hb₁, rfl⟩
      rcases Finset.mem_image.mp hw₂ with ⟨b₂, hb₂, heq⟩
      have hw1 := congrFun heq.symm j₁
      rw [Function.update_self, Function.update_of_ne hne] at hw1
      exact (mem_allowedSingle.mp hb₁).1 hw1
    rw [hfSphere_one_eq_biUnion ha, Finset.card_biUnion hdisj]
    have hterm : ∀ j : Fin n,
        ((allowedSingle a j).image (Function.update a j)).card = (allowedSingle a j).card :=
      fun j ↦ Finset.card_image_of_injective _ fun b₁ b₂ h ↦ by
        simpa [Function.update_self] using congrFun h j
    rw [Finset.sum_congr rfl (fun j _ ↦ hterm j)]; push_cast
    let f : ℕ → ℤ := fun j ↦ if hj : j < n then ((allowedSingle a ⟨j, hj⟩).card : ℤ) else 0
    have hsum_range : ∑ j : Fin n, ((allowedSingle a j).card : ℤ) = ∑ j ∈ Finset.range n, f j := by
      rw [← Fin.sum_univ_eq_sum_range]; exact Finset.sum_congr rfl fun j _ ↦ by simp [f]
    rw [hsum_range, ← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < n)]
    have htop : ∑ k ∈ Finset.Ico 1 n, f k = (∑ k ∈ Finset.Ico 1 (n - 1), f k) + f (n - 1) := by
      have h := Finset.sum_Ico_succ_top (by omega : 1 ≤ n - 1) f
      rwa [show n - 1 + 1 = n by omega] at h
    rw [htop]
    have h0 : f 0 = (Fintype.card α : ℤ) - 2 := by
      simp [f, show 0 < n by omega, card_allowedSingle_zero hn2 ha]
    have hlast : f (n - 1) = (Fintype.card α : ℤ) - 2 := by
      simp [f, show n - 1 < n by omega, card_allowedSingle_last hn2 ha]
    have hmid : ∑ j ∈ Finset.Ico 1 (n - 1), f j =
        ∑ k ∈ Finset.Ico 2 n, ((Fintype.card α : ℤ) - 3 + (tau a 2 k : ℤ)) := by
      have hs := sum_Ico_shift_one f (fun k ↦ (Fintype.card α : ℤ) - 3 + (tau a 2 k : ℤ)) 1 (n - 1)
        fun j hj ↦ by
          rw [Finset.mem_Ico] at hj; simp only [f, show j < n by omega, ↓reduceDIte]
          simpa using card_allowedSingle_mid ha (j := ⟨j, by omega⟩)
            (by dsimp only; omega) (by dsimp only; omega)
      rwa [show 1 + 1 = 2 by rfl, show n - 1 + 1 = n by omega] at hs
    rw [h0, hlast, hmid, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    have hn_cast : ((n - 2 : ℕ) : ℤ) = (n : ℤ) - 2 := by omega
    rw [hn_cast]; ring

/-- For `1 ≤ n`, `3 ≤ Fintype.card α`, and any HF sequence `a : Fin n → α`, the radius-1 HF sphere
cardinality is `2 + n * (Fintype.card α - 3) + ∑ i ∈ Ico 2 n, tau a 2 i`. -/
theorem card_hfSphere_one {n : ℕ} (hn : 1 ≤ n) (hq : 3 ≤ Fintype.card α)
    {a : Fin n → α} (ha : IsHFSeq a) :
    (hfSphere a 1).card =
      2 + n * (Fintype.card α - 3) + ∑ i ∈ Finset.Ico 2 n, tau a 2 i := by
  have h := card_hfSphere_one_int hn ha; zify [hq]; exact h

end RadiusOne

/-! ### Lemma 3.5: Exact size of the radius-2 HF sphere -/

section RadiusTwoHelpers

private def updatePair {n : ℕ} {α : Type*} (a : Fin n → α) (i j : Fin n) (p : α × α) :
    Fin n → α :=
  Function.update (Function.update a i p.1) j p.2

private lemma updatePair_apply {n : ℕ} {α : Type*} (a : Fin n → α) (i j k : Fin n) (p : α × α) :
    updatePair a i j p k = if k = j then p.2 else if k = i then p.1 else a k := by
  simp [updatePair, Function.update_apply]

private def pairValid {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (a : Fin n → α) (i j : Fin n) : Finset (α × α) :=
  Finset.univ.filter fun p ↦ p.1 ≠ a i ∧ p.2 ≠ a j ∧ IsHFSeq (updatePair a i j p)

private lemma mem_pairValid {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    {a : Fin n → α} {i j : Fin n} {p : α × α} :
    p ∈ pairValid a i j ↔ p.1 ≠ a i ∧ p.2 ≠ a j ∧ IsHFSeq (updatePair a i j p) := by
  simp [pairValid]

private lemma filter_ne_updatePair {n : ℕ} {α : Type*} [DecidableEq α]
    {a : Fin n → α} {i j : Fin n} (hij : i < j) {p : α × α} (hp1 : p.1 ≠ a i) (hp2 : p.2 ≠ a j) :
    (Finset.univ.filter fun k : Fin n ↦ a k ≠ updatePair a i j p k) = {i, j} := by
  ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, updatePair_apply]
  split_ifs with hkj hki
  · subst hkj; simp [hij.ne.symm, hp2.symm]
  · subst hki; simp [hp1.symm]
  · simp [hki, hkj]

private lemma hfSphere_two_card_eq_sum {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    {a : Fin n → α} :
    (hfSphere a 2).card =
      ∑ ij ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.1 < p.2),
        (pairValid a ij.1 ij.2).card := by
  let P := (Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.1 < p.2)
  have hbi : hfSphere a 2 =
      P.biUnion fun ij ↦ (pairValid a ij.1 ij.2).image (updatePair a ij.1 ij.2) := by
    ext z; rw [mem_hfSphere, Finset.mem_biUnion]
    constructor
    · rintro ⟨hz, hd⟩
      obtain ⟨k₁, k₂, hne, hk⟩ := Finset.card_eq_two.mp (by simpa [hammingDist] using hd)
      obtain ⟨i, j, hij, hij_set⟩ : ∃ i j : Fin n, i < j ∧
          (Finset.univ.filter fun k : Fin n ↦ a k ≠ z k) = {i, j} := by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact ⟨k₁, k₂, hlt, hk⟩
        · exact ⟨k₂, k₁, hgt, by rw [Finset.pair_comm]; exact hk⟩
      have hk_mem : ∀ k : Fin n, a k ≠ z k ↔ k = i ∨ k = j := fun k ↦ by
        simpa using Finset.ext_iff.mp hij_set k
      have hz_eq : updatePair a i j (z i, z j) = z := by
        ext k; simp only [updatePair_apply]
        split_ifs with hkj hki
        · rw [hkj]
        · rw [hki]
        · by_contra hnek
          rcases (hk_mem k).mp (fun h ↦ hnek h) with rfl | rfl <;> contradiction
      exact ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩,
        Finset.mem_image.mpr ⟨(z i, z j), mem_pairValid.mpr
          ⟨((hk_mem i).mpr (Or.inl rfl)).symm, ((hk_mem j).mpr (Or.inr rfl)).symm,
            by rwa [hz_eq]⟩, hz_eq⟩⟩
    · rintro ⟨⟨i, j⟩, hij, hz⟩
      have hij_lt : i < j := (Finset.mem_filter.mp hij).2
      rcases Finset.mem_image.mp hz with ⟨p, hp, rfl⟩
      rcases mem_pairValid.mp hp with ⟨hp1, hp2, hhf⟩
      exact ⟨hhf, by
        rw [hammingDist, filter_ne_updatePair hij_lt hp1 hp2, Finset.card_pair hij_lt.ne]⟩
  have hdisj : (P : Set (Fin n × Fin n)).PairwiseDisjoint
      fun ij ↦ (pairValid a ij.1 ij.2).image (updatePair a ij.1 ij.2) := by
    intro ij₁ hij₁ ij₂ hij₂ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    rintro w hw₁ hw₂
    have hlt1 := (Finset.mem_filter.mp hij₁).2; have hlt2 := (Finset.mem_filter.mp hij₂).2
    rcases Finset.mem_image.mp hw₁ with ⟨p₁, hp₁, rfl⟩
    rcases Finset.mem_image.mp hw₂ with ⟨p₂, hp₂, heq⟩
    rcases mem_pairValid.mp hp₁ with ⟨hp11, hp12, _⟩
    rcases mem_pairValid.mp hp₂ with ⟨hp21, hp22, _⟩
    have hset : ({ij₁.1, ij₁.2} : Finset (Fin n)) = {ij₂.1, ij₂.2} := by
      rw [← filter_ne_updatePair hlt1 hp11 hp12, ← heq, filter_ne_updatePair hlt2 hp21 hp22]
    have hm11 : ij₁.1 ∈ ({ij₂.1, ij₂.2} : Finset (Fin n)) := by rw [← hset]; simp
    have hm12 : ij₁.2 ∈ ({ij₂.1, ij₂.2} : Finset (Fin n)) := by rw [← hset]; simp
    have hm21 : ij₂.1 ∈ ({ij₁.1, ij₁.2} : Finset (Fin n)) := by rw [hset]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm11 hm12 hm21
    exact hne (Prod.ext (by omega) (by omega))
  have hinj : ∀ ij ∈ P, Function.Injective (updatePair a ij.1 ij.2) := fun ij hij p₁ p₂ h ↦ by
    have hij_lt := (Finset.mem_filter.mp hij).2
    have h1 := congrFun h ij.1; have h2 := congrFun h ij.2
    simp only [updatePair_apply, hij_lt.ne, ↓reduceIte] at h1 h2; exact Prod.ext h1 h2
  rw [hbi, Finset.card_biUnion (fun ij₁ hij₁ ij₂ hij₂ hne ↦ hdisj hij₁ hij₂ hne)]
  exact Finset.sum_congr rfl fun ij hij ↦ Finset.card_image_of_injective _ (hinj ij hij)

private lemma sum_card_erase_pair_int {α : Type*} [Fintype α] [DecidableEq α]
    (B₁ : Finset α) (x₂ x₃ : α) (h23 : x₂ ≠ x₃) :
    ∑ b₁ ∈ B₁, ((((Finset.univ.erase x₂).erase x₃).erase b₁).card : ℤ) =
      (B₁.card : ℤ) * ((Fintype.card α : ℤ) - 3) +
        (if x₂ ∈ B₁ then 1 else 0) + (if x₃ ∈ B₁ then 1 else 0) := by
  let S : Finset α := (Finset.univ.erase x₂).erase x₃
  have hS : (S.card : ℤ) = (Fintype.card α : ℤ) - 2 := card_univ_erase_two x₂ x₃ h23
  have hterm : ∀ b₁ ∈ B₁, ((S.erase b₁).card : ℤ) =
      (Fintype.card α : ℤ) - 3 + (if b₁ = x₂ then 1 else 0) + (if b₁ = x₃ then 1 else 0) := by
    intro b₁ _
    by_cases h2 : b₁ = x₂
    · have hb : b₁ ∉ S := by
        rw [h2]; exact fun h ↦ Finset.notMem_erase _ _ (Finset.mem_erase.mp h).2
      rw [Finset.erase_eq_self.mpr hb, hS]; simp [h2, h23]; ring
    · by_cases h3 : b₁ = x₃
      · rw [Finset.erase_eq_self.mpr (by rw [h3]; exact Finset.notMem_erase _ _), hS]
        simp [h3, h23.symm]; ring
      · have hb : b₁ ∈ S := Finset.mem_erase.mpr ⟨h3, Finset.mem_erase.mpr ⟨h2, Finset.mem_univ _⟩⟩
        have hpos : 0 < S.card := Finset.card_pos.mpr ⟨_, hb⟩
        rw [Finset.card_erase_of_mem hb]; simp only [h2, h3, ↓reduceIte]; omega
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_const, nsmul_eq_mul]; simp only [Finset.sum_ite_eq']

private lemma card_filter_fiber {α : Type*} [Fintype α]
    {p : α × α → Prop} [DecidablePred p] (B : Finset α) (S : α → Finset α) (useSnd : Bool)
    (hspec : ∀ b₁ b₂ : α, p (b₁, b₂) ↔
      if useSnd then b₂ ∈ B ∧ b₁ ∈ S b₂ else b₁ ∈ B ∧ b₂ ∈ S b₁) :
    (Finset.univ.filter p).card = ∑ b ∈ B, (S b).card := by
  classical
  let F := Finset.univ.filter p; let proj : α × α → α := if useSnd then Prod.snd else Prod.fst
  rw [Finset.card_eq_sum_card_fiberwise (s := F) (t := B) (f := proj) (fun x hx ↦ by
    have hp := (hspec x.1 x.2).mp (Finset.mem_filter.mp hx).2
    cases useSnd <;> simpa [proj] using hp.1)]
  refine Finset.sum_congr rfl fun b hb ↦
    Finset.card_bij (fun x _ ↦ if useSnd then x.1 else x.2) ?_ ?_ ?_
  · intro x hx; rcases Finset.mem_filter.mp hx with ⟨hxF, hpr⟩
    have hp := (hspec x.1 x.2).mp (Finset.mem_filter.mp hxF).2
    cases useSnd <;> simp_all [proj]
  · intro x₁ hx₁ x₂ hx₂ hother
    rw [Finset.mem_filter] at hx₁ hx₂
    cases useSnd <;> simp only [proj, ↓reduceIte, Bool.false_eq_true] at hx₁ hx₂
    · exact Prod.ext (hx₁.2.trans hx₂.2.symm) hother
    · exact Prod.ext hother (hx₁.2.trans hx₂.2.symm)
  · intro u hu; cases useSnd
    · exact ⟨(b, u), Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hspec b u).mpr ⟨hb, hu⟩⟩, rfl⟩, rfl⟩
    · exact ⟨(u, b), Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hspec u b).mpr ⟨hb, hu⟩⟩, rfl⟩, rfl⟩

private lemma isHFSeq_updatePair_consec_iff {n : ℕ} {α : Type*}
    {a : Fin n → α} (ha : IsHFSeq a) {i : ℕ} (hi1 : i + 1 < n) {p : α × α} :
    IsHFSeq (updatePair a ⟨i, by omega⟩ ⟨i + 1, hi1⟩ p) ↔
      (∀ h : 0 < i, p.1 ≠ a ⟨i - 1, by omega⟩) ∧ p.1 ≠ p.2 ∧
        (∀ h : i + 2 < n, p.2 ≠ a ⟨i + 2, h⟩) := by
  classical
  rw [isHFSeq_iff]
  constructor
  · intro hhf
    refine ⟨fun hi0 ↦ ?_, ?_, fun hi2 ↦ ?_⟩
    · have hk := hhf ⟨i - 1, by omega⟩ (by dsimp only; omega)
      dsimp only at hk; simp only [updatePair_apply, Fin.ext_iff] at hk
      split_ifs at hk <;> first | omega | exact hk.symm
    · have hk := hhf ⟨i, by omega⟩ hi1
      dsimp only at hk; simp only [updatePair_apply, Fin.ext_iff] at hk; split_ifs at hk <;> omega
    · have hk := hhf ⟨i + 1, hi1⟩ hi2
      dsimp only at hk; simp only [updatePair_apply, Fin.ext_iff] at hk; split_ifs at hk <;> omega
  · rintro ⟨hprev, h12, hnext⟩ k hk
    simp only [updatePair_apply, Fin.ext_iff]
    split_ifs
    · omega
    · omega
    · rw [a_eq_of_val a (i := ⟨k.1 + 1, hk⟩) (j := ⟨i + 2, by omega⟩) (by dsimp only; omega)]
      exact hnext (by omega)
    · exact h12
    · omega
    · omega
    · omega
    · rw [a_eq_of_val a (i := k) (j := ⟨i - 1, by omega⟩) (by dsimp only; omega)]
      exact (hprev (by omega)).symm
    · exact ha.ne_succ hk

private lemma pairValid_consec_zero {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (hn : 3 ≤ n) {a : Fin n → α} (ha : IsHFSeq a) :
    ((pairValid a ⟨0, by omega⟩ ⟨1, by omega⟩).card : ℤ) =
      ((Fintype.card α : ℤ) - 2) ^ 2 + 1 - (tau a 2 2 : ℤ) := by
  let B₁ := Finset.univ.erase (a ⟨0, by omega⟩)
  have hcard : (pairValid a ⟨0, by omega⟩ ⟨1, by omega⟩).card =
      ∑ b₁ ∈ B₁,
        (((Finset.univ.erase (a ⟨1, by omega⟩)).erase (a ⟨2, by omega⟩)).erase b₁).card := by
    rw [pairValid]; refine card_filter_fiber B₁ _ false fun b₁ b₂ ↦ ?_
    simp only [B₁, Bool.false_eq_true, ↓reduceIte, Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun ⟨hp1, hp2, hhf⟩ ↦ by
        have hc := (isHFSeq_updatePair_consec_iff ha (by omega : 0 + 1 < n)).mp hhf
        exact ⟨hp1, hc.2.1.symm, hc.2.2 (by omega), hp2⟩,
      fun ⟨hp1, h12, h22, hp2⟩ ↦ ⟨hp1, hp2,
        (isHFSeq_updatePair_consec_iff ha (by omega : 0 + 1 < n)).mpr
          ⟨fun h ↦ by omega, h12.symm, fun _ ↦ h22⟩⟩⟩
  have hB1 : (B₁.card : ℤ) = (Fintype.card α : ℤ) - 1 := by
    have hpos : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨a ⟨0, by omega⟩⟩
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]; omega
  have h1B : a ⟨1, by omega⟩ ∈ B₁ := Finset.mem_erase.mpr
    ⟨(ha.ne_succ (by omega)).symm, Finset.mem_univ _⟩
  have h2B : (if a ⟨2, by omega⟩ ∈ B₁ then (1 : ℤ) else 0) = 1 - (tau a 2 2 : ℤ) := by
    rw [tau_eq_ite a (by omega) (by omega)]
    by_cases h02 : a ⟨0, by omega⟩ = a ⟨2, by omega⟩ <;> simp [B₁, h02, ne_comm]
  rw [hcard]; push_cast
  rw [sum_card_erase_pair_int B₁ _ _ (ha.ne_succ (by omega)), hB1]
  simp only [h1B, ↓reduceIte, h2B]; ring

private lemma pairValid_consec_last {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (hn : 3 ≤ n) {a : Fin n → α} (ha : IsHFSeq a) :
    ((pairValid a ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩).card : ℤ) =
      ((Fintype.card α : ℤ) - 2) ^ 2 + 1 - (tau a 2 (n - 1) : ℤ) := by
  let B₂ := Finset.univ.erase (a ⟨n - 1, by omega⟩)
  have hidx_last : (⟨n - 2 + 1, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ :=
    Fin.ext (by dsimp only; omega)
  have hcard : (pairValid a ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩).card =
      ∑ b₂ ∈ B₂, (((Finset.univ.erase (a ⟨n - 2, by omega⟩)).erase
        (a ⟨n - 3, by omega⟩)).erase b₂).card := by
    rw [pairValid]; refine card_filter_fiber B₂ _ true fun b₁ b₂ ↦ ?_
    simp only [B₂, ↓reduceIte, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro ⟨hp1, hp2, hhf⟩
      have hhf' : IsHFSeq (updatePair a ⟨n - 2, by omega⟩ ⟨n - 2 + 1, by omega⟩ (b₁, b₂)) := by
        rwa [hidx_last]
      have hc := (isHFSeq_updatePair_consec_iff ha (i := n - 2) (by omega)).mp hhf'
      have hprev : b₁ ≠ a ⟨n - 3, by omega⟩ := by
        rw [a_eq_of_val a (i := ⟨n - 3, by omega⟩) (j := ⟨n - 2 - 1, by omega⟩)
          (by dsimp only; omega)]; exact hc.1 (by omega)
      exact ⟨hp2, hc.2.1, hprev, hp1⟩
    · rintro ⟨hp2, h12, hprev, hp1⟩
      have hhf' := (isHFSeq_updatePair_consec_iff ha (i := n - 2) (by omega) (p := (b₁, b₂))).mpr
        ⟨fun _ ↦ by
          rw [a_eq_of_val a (i := ⟨n - 2 - 1, by omega⟩) (j := ⟨n - 3, by omega⟩)
            (by dsimp only; omega)]; exact hprev, h12, fun h ↦ by omega⟩
      exact ⟨hp1, hp2, by rwa [← hidx_last]⟩
  have hB2 : (B₂.card : ℤ) = (Fintype.card α : ℤ) - 1 := by
    have hpos : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨a ⟨n - 1, by omega⟩⟩
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]; omega
  have h2B : a ⟨n - 2, by omega⟩ ∈ B₂ := by
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
    rw [← hidx_last]; exact ha.ne_succ (i := n - 2) (by omega)
  have h3B : (if a ⟨n - 3, by omega⟩ ∈ B₂ then (1 : ℤ) else 0) = 1 - (tau a 2 (n - 1) : ℤ) := by
    rw [tau_eq_ite a (by omega) (by omega),
      a_eq_of_val a (i := ⟨n - 1 - 2, by omega⟩) (j := ⟨n - 3, by omega⟩) (by dsimp only; omega),
      a_eq_of_val a (i := ⟨n - 1 - 2 + 2, by omega⟩) (j := ⟨n - 1, by omega⟩)
        (by dsimp only; omega)]
    by_cases h31 : a ⟨n - 3, by omega⟩ = a ⟨n - 1, by omega⟩ <;> simp [B₂, h31]
  have h23 : a ⟨n - 2, by omega⟩ ≠ a ⟨n - 3, by omega⟩ := by
    rw [a_eq_of_val a (i := ⟨n - 2, by omega⟩) (j := ⟨n - 3 + 1, by omega⟩) (by dsimp only; omega)]
    exact (ha.ne_succ (i := n - 3) (by omega)).symm
  rw [hcard]; push_cast
  rw [sum_card_erase_pair_int B₂ _ _ h23, hB2]; simp only [h2B, ↓reduceIte, h3B]; ring

private lemma pairValid_consec_mid {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    {a : Fin n → α} (ha : IsHFSeq a) {i : ℕ} (hi0 : 0 < i) (hi2 : i + 2 < n) :
    ((pairValid a ⟨i, by omega⟩ ⟨i + 1, by omega⟩).card : ℤ) =
      ((Fintype.card α : ℤ) - 2) * ((Fintype.card α : ℤ) - 3) + 2
        - (tau a 2 (i + 1) : ℤ) - (tau a 2 (i + 2) : ℤ) - (tau a 3 (i + 1) : ℤ) := by
  let x₀ := a ⟨i - 1, by omega⟩; let x₁ := a ⟨i, by omega⟩
  let x₂ := a ⟨i + 1, by omega⟩; let x₃ := a ⟨i + 2, hi2⟩
  let B₁ := (Finset.univ.erase x₀).erase x₁
  have hcard : (pairValid a ⟨i, by omega⟩ ⟨i + 1, by omega⟩).card =
      ∑ b₁ ∈ B₁, (((Finset.univ.erase x₂).erase x₃).erase b₁).card := by
    rw [pairValid]; refine card_filter_fiber B₁ _ false fun b₁ b₂ ↦ ?_
    simp only [B₁, Bool.false_eq_true, ↓reduceIte, Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun ⟨hp1, hp2, hhf⟩ ↦ by
        have hc := (isHFSeq_updatePair_consec_iff ha (by omega : i + 1 < n)).mp hhf
        exact ⟨⟨hp1, hc.1 hi0⟩, hc.2.1.symm, hc.2.2 hi2, hp2⟩,
      fun ⟨⟨hp1, hp0⟩, h12, h23, hp2⟩ ↦ ⟨hp1, hp2,
        (isHFSeq_updatePair_consec_iff ha (by omega : i + 1 < n)).mpr
          ⟨fun _ ↦ hp0, h12.symm, fun _ ↦ h23⟩⟩⟩
  have h01 : x₀ ≠ x₁ := by
    dsimp only [x₀, x₁]
    rw [a_eq_of_val a (i := ⟨i, by omega⟩) (j := ⟨i - 1 + 1, by omega⟩) (by dsimp only; omega)]
    exact ha.ne_succ (i := i - 1) (by omega)
  have hx2 : (if x₂ ∈ B₁ then (1 : ℤ) else 0) = 1 - (tau a 2 (i + 1) : ℤ) := by
    rw [tau_eq_ite a (by omega) (by omega),
      a_eq_of_val a (i := ⟨i + 1 - 2, by omega⟩) (j := ⟨i - 1, by omega⟩) (by dsimp only; omega),
      a_eq_of_val a (i := ⟨i + 1 - 2 + 2, by omega⟩) (j := ⟨i + 1, by omega⟩)
        (by dsimp only; omega)]
    have h12 : x₁ ≠ x₂ := ha.ne_succ (by omega)
    by_cases h02 : x₀ = x₂ <;> simp [B₁, x₀, x₁, x₂, h12.symm, h02, ne_comm]
  have hx3 : (if x₃ ∈ B₁ then (1 : ℤ) else 0) =
      1 - (tau a 2 (i + 2) : ℤ) - (tau a 3 (i + 1) : ℤ) := by
    rw [tau_eq_ite a (by omega : 2 ≤ i + 2) (by omega),
      tau_eq_ite a (by omega : 2 ≤ i + 1) (by omega),
      a_eq_of_val a (i := ⟨i + 2 - 2, by omega⟩) (j := ⟨i, by omega⟩) (by dsimp only; omega),
      a_eq_of_val a (i := ⟨i + 2 - 2 + 2, by omega⟩) (j := ⟨i + 2, hi2⟩) (by dsimp only; omega),
      a_eq_of_val a (i := ⟨i + 1 - 2, by omega⟩) (j := ⟨i - 1, by omega⟩) (by dsimp only; omega),
      a_eq_of_val a (i := ⟨i + 1 - 2 + 3, by omega⟩) (j := ⟨i + 2, hi2⟩) (by dsimp only; omega)]
    by_cases h13 : x₁ = x₃
    · have hnot : x₃ ∉ B₁ := fun h ↦ (Finset.mem_erase.mp h).1 h13.symm
      have h03' : x₀ ≠ x₃ := h13 ▸ h01
      simp [x₀, x₁, x₃, hnot, h13, h03']
    · by_cases h03 : x₀ = x₃
      · simp [B₁, x₀, x₁, x₃, h13, h03]
      · simp [B₁, x₀, x₁, x₃, h13, h03, Ne.symm h13, Ne.symm h03]
  rw [hcard]; push_cast
  rw [sum_card_erase_pair_int B₁ x₂ x₃ (ha.ne_succ hi2), card_univ_erase_two x₀ x₁ h01, hx2, hx3]
  ring

private lemma pairValid_nonConsec_eq_product {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    {a : Fin n → α} (ha : IsHFSeq a) {i j : Fin n} (hij : i.1 + 1 < j.1) :
    pairValid a i j = allowedSingle a i ×ˢ allowedSingle a j := by
  ext p; rw [mem_pairValid, Finset.mem_product, mem_allowedSingle, mem_allowedSingle, isHFSeq_iff]
  constructor
  · rintro ⟨hp1, hp2, hhf⟩
    refine ⟨⟨hp1, fun hi0 ↦ ?_, fun hin ↦ ?_⟩, ⟨hp2, fun hj0 ↦ ?_, fun hjn ↦ ?_⟩⟩
    · have hk := hhf ⟨i.1 - 1, by omega⟩ (by dsimp only; omega)
      dsimp only at hk; simp only [updatePair_apply, Fin.ext_iff] at hk
      split_ifs at hk <;> first | omega | exact hk.symm
    · have hk := hhf i hin
      simp only [updatePair_apply, Fin.ext_iff] at hk; split_ifs at hk <;> omega
    · have hk := hhf ⟨j.1 - 1, by omega⟩ (by dsimp only; omega)
      dsimp only at hk; simp only [updatePair_apply, Fin.ext_iff] at hk
      split_ifs at hk <;> first | omega | exact hk.symm
    · have hk := hhf j hjn
      simp only [updatePair_apply, Fin.ext_iff] at hk; split_ifs at hk <;> omega
  · rintro ⟨⟨hp1, hiprev, hinext⟩, ⟨hp2, hjprev, hjnext⟩⟩
    refine ⟨hp1, hp2, fun k hk ↦ ?_⟩
    simp only [updatePair_apply, Fin.ext_iff]
    split_ifs
    · omega
    · omega
    · rw [a_eq_of_val a (i := ⟨k.1 + 1, hk⟩) (j := ⟨j.1 + 1, by omega⟩) (by dsimp only; omega)]
      exact hjnext (by omega)
    · omega
    · omega
    · rw [a_eq_of_val a (i := ⟨k.1 + 1, hk⟩) (j := ⟨i.1 + 1, by omega⟩) (by dsimp only; omega)]
      exact hinext (by omega)
    · rw [a_eq_of_val a (i := k) (j := ⟨j.1 - 1, by omega⟩) (by dsimp only; omega)]
      exact (hjprev (by omega)).symm
    · rw [a_eq_of_val a (i := k) (j := ⟨i.1 - 1, by omega⟩) (by dsimp only; omega)]
      exact (hiprev (by omega)).symm
    · exact ha.ne_succ hk

end RadiusTwoHelpers

/-! ### Closed-form radius-2 HF sphere formulas -/

section RadiusTwo

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- For any length-2 HF sequence `a : Fin 2 → α`,
`(hfSphere a 2).card = (Fintype.card α - 1) * (Fintype.card α - 2) + 1`. -/
theorem card_hfSphere_two_of_len_two (a : Fin 2 → α) (ha : IsHFSeq a) :
    (hfSphere a 2).card = (Fintype.card α - 1) * (Fintype.card α - 2) + 1 := by
  have hsum := hfSphere_two_card_eq_sum (a := a)
  have hP : ((Finset.univ : Finset (Fin 2 × Fin 2)).filter (fun p ↦ p.1 < p.2)) = {(0, 1)} := by
    ext p; rcases p with ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp
  rw [hP, Finset.sum_singleton] at hsum
  let B₁ := Finset.univ.erase (a 0)
  have hcard : (pairValid a 0 1).card = ∑ b₁ ∈ B₁, ((Finset.univ.erase (a 1)).erase b₁).card := by
    rw [pairValid]; refine card_filter_fiber B₁ _ false fun b₁ b₂ ↦ ?_
    simp only [B₁, Bool.false_eq_true, ↓reduceIte, Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun ⟨hp1, hp2, hhf⟩ ↦ by
        have hc := (isHFSeq_updatePair_consec_iff ha (i := 0) (by omega)).mp hhf
        exact ⟨hp1, hc.2.1.symm, hp2⟩,
      fun ⟨hp1, h12, hp2⟩ ↦ ⟨hp1, hp2,
        (isHFSeq_updatePair_consec_iff ha (i := 0) (by omega)).mpr
          ⟨fun h ↦ by omega, h12.symm, fun h ↦ by omega⟩⟩⟩
  have h01 : a 0 ≠ a 1 := ha.ne_succ (i := 0) (by omega)
  have hq2 : 2 ≤ Fintype.card α := by
    have hmem : a 1 ∈ B₁ := Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ _⟩
    have hpos : 0 < B₁.card := Finset.card_pos.mpr ⟨_, hmem⟩
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ] at hpos; omega
  have hsplit : B₁ = insert (a 1) (B₁.erase (a 1)) :=
    (Finset.insert_erase (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ _⟩)).symm
  have hrest : (B₁.erase (a 1)).card = Fintype.card α - 2 := by
    have := card_univ_erase_two (a 0) (a 1) h01; zify [hq2]; exact this
  have hterm : ∀ b₁ ∈ B₁.erase (a 1), ((Finset.univ.erase (a 1)).erase b₁).card =
      Fintype.card α - 2 := fun b₁ hb₁ ↦ by
    have := card_univ_erase_two (a 1) b₁ (Finset.mem_erase.mp hb₁).1.symm; zify [hq2]; exact this
  have ha1 : ((Finset.univ.erase (a 1)).erase (a 1)).card = Fintype.card α - 1 := by
    rw [Finset.erase_eq_self.mpr (Finset.notMem_erase _ _),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  rw [hsum, hcard, hsplit, Finset.sum_insert (Finset.notMem_erase _ _), ha1,
    Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, hrest]
  zify [show 1 ≤ Fintype.card α by omega, hq2]; ring

/-- For `3 ≤ n` and any HF sequence `a : Fin n → α`, gives the exact integer formula for
`((hfSphere a 2).card : ℤ)` in terms of the type-2 and type-3 characteristic sequence entries
`tau a 2` and `tau a 3`. -/
theorem card_hfSphere_two_int {n : ℕ} (hn : 3 ≤ n) {a : Fin n → α} (ha : IsHFSeq a) :
    let q : ℤ := Fintype.card α
    ((hfSphere a 2).card : ℤ) =
      3 * (q - 2) ^ 2 + 2 + ((n : ℤ) - 3) * ((q - 2) * (q - 3) + 2)
        - 2 * ∑ k ∈ Finset.Ico 2 n, (tau a 2 k : ℤ)
        - ∑ k ∈ Finset.Ico 2 (n - 1), (tau a 3 k : ℤ)
        + (q - 2) * (∑ j ∈ Finset.Ico 3 n, ((q - 3) + (tau a 2 j : ℤ))
            + ∑ i ∈ Finset.Ico 2 (n - 1), ((q - 3) + (tau a 2 i : ℤ)))
        + ∑ i ∈ Finset.Ico 2 (n - 2), (((q - 3) + (tau a 2 i : ℤ)) *
            ∑ j ∈ Finset.Ico (i + 2) n, ((q - 3) + (tau a 2 j : ℤ))) := by
  dsimp only; let q : ℤ := Fintype.card α
  let pairCount : ℕ → ℕ → ℤ := fun i j ↦
    if hi : i < n then if hj : j < n then ((pairValid a ⟨i, hi⟩ ⟨j, hj⟩).card : ℤ) else 0 else 0
  let singleCount : ℕ → ℤ := fun k ↦
    if hk : k < n then ((allowedSingle a ⟨k, hk⟩).card : ℤ) else 0
  have hsum_cast : ((hfSphere a 2).card : ℤ) =
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.Ico (i + 1) n, pairCount i j := by
    rw [hfSphere_two_card_eq_sum]; push_cast; rw [Finset.sum_sigma']
    refine Finset.sum_bij (fun ij _ ↦ ⟨ij.1.1, ij.2.1⟩)
      (fun ij hij ↦ Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr ij.1.2,
        Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hij).2, ij.2.2⟩⟩)
      (by rintro ⟨⟨i₁, hi₁⟩, ⟨j₁, hj₁⟩⟩ _ ⟨⟨i₂, hi₂⟩, ⟨j₂, hj₂⟩⟩ _ h; cases h; rfl)
      (by rintro ⟨i, j⟩ hij; rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at hij
          exact ⟨(⟨i, hij.1⟩, ⟨j, hij.2.2⟩),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij.2.1⟩, rfl⟩)
      (fun ij _ ↦ by simp [pairCount])
  have hsplit : ∑ i ∈ Finset.range n, ∑ j ∈ Finset.Ico (i + 1) n, pairCount i j =
      (∑ i ∈ Finset.range (n - 1), pairCount i (i + 1)) +
        ∑ i ∈ Finset.range (n - 1), ∑ j ∈ Finset.Ico (i + 2) n, pairCount i j := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, Finset.sum_range_succ]
    rw [Finset.Ico_eq_empty_of_le (by omega), Finset.sum_empty, add_zero, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi; rw [show n - 1 + 1 = n by omega]
    exact Finset.sum_eq_sum_Ico_succ_bot (by omega) (fun j ↦ pairCount i j)
  have hconsec : ∑ i ∈ Finset.range (n - 1), pairCount i (i + 1) =
      2 * (q - 2) ^ 2 + 2 + ((n : ℤ) - 3) * ((q - 2) * (q - 3) + 2)
        - 2 * ∑ k ∈ Finset.Ico 2 n, (tau a 2 k : ℤ)
        - ∑ k ∈ Finset.Ico 2 (n - 1), (tau a 3 k : ℤ) := by
    rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < n - 1),
      show n - 1 = (n - 2) + 1 by omega, Finset.sum_Ico_succ_top (by omega : 1 ≤ n - 2)]
    have hc0 : pairCount 0 1 = (q - 2) ^ 2 + 1 - (tau a 2 2 : ℤ) := by
      simp only [pairCount, show 0 < n by omega, show 1 < n by omega, ↓reduceDIte]
      exact pairValid_consec_zero hn ha
    have hclast : pairCount (n - 2) (n - 2 + 1) = (q - 2) ^ 2 + 1 - (tau a 2 (n - 1) : ℤ) := by
      simp only [pairCount, show n - 2 < n by omega, show n - 2 + 1 < n by omega, ↓reduceDIte]
      have hid : (⟨n - 2 + 1, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [hid]; exact pairValid_consec_last hn ha
    have hcmid : ∑ i ∈ Finset.Ico 1 (n - 2), pairCount i (i + 1) =
        ∑ k ∈ Finset.Ico 2 (n - 1),
          ((q - 2) * (q - 3) + 2 - (tau a 2 k : ℤ) - (tau a 2 (k + 1) : ℤ) - (tau a 3 k : ℤ)) := by
      have hs := sum_Ico_shift_one (fun i ↦ pairCount i (i + 1)) (fun k ↦
        (q - 2) * (q - 3) + 2 - (tau a 2 k : ℤ) - (tau a 2 (k + 1) : ℤ) - (tau a 3 k : ℤ))
        1 (n - 2) fun i hi ↦ by
          rw [Finset.mem_Ico] at hi
          simp only [pairCount, show i < n by omega, show i + 1 < n by omega, ↓reduceDIte]
          exact pairValid_consec_mid ha hi.1 (by omega)
      rwa [show 1 + 1 = 2 by rfl, show n - 2 + 1 = n - 1 by omega] at hs
    rw [hc0, hclast, hcmid, show n - 2 + 1 = n - 1 by omega]
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    have htau_a : (tau a 2 (n - 1) : ℤ) + ∑ k ∈ Finset.Ico 2 (n - 1), (tau a 2 k : ℤ) =
        ∑ k ∈ Finset.Ico 2 n, (tau a 2 k : ℤ) := by
      have h := Finset.sum_Ico_succ_top (by omega : 2 ≤ n - 1) (fun k ↦ (tau a 2 k : ℤ))
      rw [show n - 1 + 1 = n by omega] at h; linarith
    have htau_b : (tau a 2 2 : ℤ) + ∑ k ∈ Finset.Ico 2 (n - 1), (tau a 2 (k + 1) : ℤ) =
        ∑ k ∈ Finset.Ico 2 n, (tau a 2 k : ℤ) := by
      have hs := sum_Ico_shift_one (fun k ↦ (tau a 2 (k + 1) : ℤ)) (fun k ↦ (tau a 2 k : ℤ))
        2 (n - 1) fun _ _ ↦ rfl
      rw [show 2 + 1 = 3 by rfl, show n - 1 + 1 = n by omega] at hs
      rw [hs, ← Finset.sum_eq_sum_Ico_succ_bot (by omega : 2 < n) (fun k ↦ (tau a 2 k : ℤ))]
    have hn_cast : ((n - 1 - 2 : ℕ) : ℤ) = (n : ℤ) - 3 := by omega
    rw [hn_cast]; linarith
  have hs0 : singleCount 0 = q - 2 := by
    simp only [singleCount, show 0 < n by omega, ↓reduceDIte]
    exact card_allowedSingle_zero (by omega) ha
  have hslast : singleCount (n - 1) = q - 2 := by
    simp only [singleCount, show n - 1 < n by omega, ↓reduceDIte]
    exact card_allowedSingle_last (by omega) ha
  have hsmid : ∀ k : ℕ, 1 ≤ k → k + 1 < n → singleCount k = (q - 3) + (tau a 2 (k + 1) : ℤ) :=
    fun k hk1 hk2 ↦ by
      simp only [singleCount, show k < n by omega, ↓reduceDIte]
      exact card_allowedSingle_mid ha (j := ⟨k, by omega⟩) hk1 hk2
  have hshift : ∀ a₀ b₀ : ℕ, 1 ≤ a₀ → b₀ < n →
      ∑ k ∈ Finset.Ico a₀ b₀, singleCount k =
        ∑ k ∈ Finset.Ico (a₀ + 1) (b₀ + 1), ((q - 3) + (tau a 2 k : ℤ)) := fun a₀ b₀ ha₀ hb₀ ↦
    sum_Ico_shift_one singleCount (fun k ↦ (q - 3) + (tau a 2 k : ℤ)) a₀ b₀ fun k hk ↦ by
      rw [Finset.mem_Ico] at hk; exact hsmid k (by omega) (by omega)
  have hnonconsec :
      ∑ i ∈ Finset.range (n - 1), ∑ j ∈ Finset.Ico (i + 2) n, pairCount i j =
        (q - 2) ^ 2 + (q - 2) * (∑ j ∈ Finset.Ico 3 n, ((q - 3) + (tau a 2 j : ℤ))
            + ∑ i ∈ Finset.Ico 2 (n - 1), ((q - 3) + (tau a 2 i : ℤ)))
          + ∑ i ∈ Finset.Ico 2 (n - 2), (((q - 3) + (tau a 2 i : ℤ)) *
              ∑ j ∈ Finset.Ico (i + 2) n, ((q - 3) + (tau a 2 j : ℤ))) := by
    have hprod : ∑ i ∈ Finset.range (n - 1), ∑ j ∈ Finset.Ico (i + 2) n, pairCount i j =
        ∑ i ∈ Finset.range (n - 1), singleCount i * ∑ j ∈ Finset.Ico (i + 2) n, singleCount j := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hi; rw [Finset.mem_Ico] at hj
      simp only [pairCount, singleCount, show i < n by omega, show j < n by omega, ↓reduceDIte]
      rw [pairValid_nonConsec_eq_product ha (by dsimp only; omega), Finset.card_product]
      push_cast; rfl
    rw [hprod, ← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < n - 1), hs0]
    have htop0 : ∑ j ∈ Finset.Ico 2 n, singleCount j =
        (∑ j ∈ Finset.Ico 3 n, ((q - 3) + (tau a 2 j : ℤ))) + (q - 2) := by
      have h := Finset.sum_Ico_succ_top (by omega : 2 ≤ n - 1) singleCount
      rw [show n - 1 + 1 = n by omega, hslast, hshift 2 (n - 1) (by omega) (by omega),
        show 2 + 1 = 3 by rfl, show n - 1 + 1 = n by omega] at h; exact h
    have htail :
        ∑ i ∈ Finset.Ico 1 (n - 1), singleCount i * ∑ j ∈ Finset.Ico (i + 2) n, singleCount j =
          (q - 2) * ∑ i ∈ Finset.Ico 2 (n - 1), ((q - 3) + (tau a 2 i : ℤ)) +
            ∑ i ∈ Finset.Ico 2 (n - 2), (((q - 3) + (tau a 2 i : ℤ)) *
              ∑ j ∈ Finset.Ico (i + 2) n, ((q - 3) + (tau a 2 j : ℤ))) := by
      conv_lhs =>
        rw [show n - 1 = (n - 2) + 1 by omega, Finset.sum_Ico_succ_top (by omega : 1 ≤ n - 2),
          show n - 2 + 2 = n by omega, Finset.Ico_self, Finset.sum_empty, mul_zero, add_zero]
      have hinner : ∀ i ∈ Finset.Ico 1 (n - 2),
          singleCount i * ∑ j ∈ Finset.Ico (i + 2) n, singleCount j =
            (q - 2) * singleCount i +
              singleCount i * ∑ j ∈ Finset.Ico (i + 2) (n - 1), singleCount j := by
        intro i hi; rw [Finset.mem_Ico] at hi
        have h := Finset.sum_Ico_succ_top (by omega : i + 2 ≤ n - 1) singleCount
        rw [show n - 1 + 1 = n by omega, hslast] at h; rw [h]; ring
      rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, ← Finset.mul_sum,
        hshift 1 (n - 2) (by omega) (by omega), show 1 + 1 = 2 by rfl,
        show n - 2 + 1 = n - 1 by omega]
      congr 1
      rcases eq_or_lt_of_le hn with rfl | hn4
      · simp
      · conv_lhs =>
          rw [show n - 2 = (n - 3) + 1 by omega, Finset.sum_Ico_succ_top (by omega : 1 ≤ n - 3),
            show n - 3 + 2 = n - 1 by omega, Finset.Ico_self, Finset.sum_empty, mul_zero, add_zero]
        have hs := sum_Ico_shift_one
          (fun i ↦ singleCount i * ∑ j ∈ Finset.Ico (i + 2) (n - 1), singleCount j)
          (fun i ↦ ((q - 3) + (tau a 2 i : ℤ)) *
            ∑ j ∈ Finset.Ico (i + 2) n, ((q - 3) + (tau a 2 j : ℤ))) 1 (n - 3) fun i hi ↦ by
            rw [Finset.mem_Ico] at hi
            rw [hsmid i hi.1 (by omega), hshift (i + 2) (n - 1) (by omega) (by omega),
              show i + 2 + 1 = (i + 1) + 2 by omega, show n - 1 + 1 = n by omega]
        rwa [show 1 + 1 = 2 by rfl, show n - 3 + 1 = n - 2 by omega] at hs
    rw [htop0, htail]; ring
  rw [hsum_cast, hsplit, hconsec, hnonconsec]; ring

/-- For `3 ≤ n`, `3 ≤ Fintype.card α`, and any HF sequence `a : Fin n → α`, gives the exact
natural-number formula for `(hfSphere a 2).card`. -/
theorem card_hfSphere_two {n : ℕ} (hn : 3 ≤ n) (hq : 3 ≤ Fintype.card α)
    {a : Fin n → α} (ha : IsHFSeq a) :
    let q := Fintype.card α
    (hfSphere a 2).card =
      3 * (q - 2) ^ 2 + 2 + (n - 3) * ((q - 2) * (q - 3) + 2)
        + (q - 2) * (∑ j ∈ Finset.Ico 3 n, ((q - 3) + tau a 2 j)
            + ∑ i ∈ Finset.Ico 2 (n - 1), ((q - 3) + tau a 2 i))
        + ∑ i ∈ Finset.Ico 2 (n - 2), (((q - 3) + tau a 2 i) *
            ∑ j ∈ Finset.Ico (i + 2) n, ((q - 3) + tau a 2 j))
        - 2 * ∑ k ∈ Finset.Ico 2 n, tau a 2 k
        - ∑ k ∈ Finset.Ico 2 (n - 1), tau a 3 k := by
  dsimp only; set q := Fintype.card α
  set posPart : ℕ :=
    3 * (q - 2) ^ 2 + 2 + (n - 3) * ((q - 2) * (q - 3) + 2)
      + (q - 2) * (∑ j ∈ Finset.Ico 3 n, ((q - 3) + tau a 2 j)
          + ∑ i ∈ Finset.Ico 2 (n - 1), ((q - 3) + tau a 2 i))
      + ∑ i ∈ Finset.Ico 2 (n - 2), (((q - 3) + tau a 2 i) *
          ∑ j ∈ Finset.Ico (i + 2) n, ((q - 3) + tau a 2 j))
  set negPart : ℕ := 2 * ∑ k ∈ Finset.Ico 2 n, tau a 2 k + ∑ k ∈ Finset.Ico 2 (n - 1), tau a 3 k
  have hint := card_hfSphere_two_int hn ha
  have hpos_cast : (posPart : ℤ) - (negPart : ℤ) = ((hfSphere a 2).card : ℤ) := by
    rw [hint]; dsimp only [posPart, negPart]; push_cast [show 2 ≤ q by omega, hq, hn]; ring
  have hle : negPart ≤ posPart := by
    exact_mod_cast (sub_nonneg.mp (hpos_cast.symm ▸ Nat.cast_nonneg _))
  rw [Nat.sub_sub]; exact Nat.cast_inj (R := ℤ).mp (by rw [Nat.cast_sub hle, hpos_cast])

end RadiusTwo

end Papers.arxiv_2305_10741
