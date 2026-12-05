module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reza Dastbasteh, Josu Etxezarreta Martinez,
   Andrew Nemec, Antonio deMarti iOlius, Pedro Crespo Bofill, "An infinite class of quantum
   codes derived from duadic constacyclic codes", arXiv:2312.06504 (v1),
   https://arxiv.org/abs/2312.06504. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_06504.StabilizerBackground

import Mathlib.Tactic.Ring

/-!
# Lisoněk Lengthening Construction and Constacyclic Extension Parameter

This module formalizes Theorem `\ref{lisonek}` and the constacyclic extension parameter formula
from Section 2.3 of `arXiv:2312.06504v1`:

* **Theorem `\ref{lisonek}`** (`exists_lisonek_stabilizerCode`): any `[n, k]₄` linear code `D` with
  `e = lisonekParam D = n - k - dim(D ∩ D^{⊥_h})` extends to an `[[n + e, 2k - n + e, d]]₂`
  binary stabilizer code with `d ≥ min {d(D), d(D + D^{⊥_h}) + 1}`.
* **Remark after Theorem `\ref{lisonek}`** (`lisonekParam_constacyclic_eq_card_inter_negTwo`):
  for an `a`-constacyclic code of odd length `n` over `𝔽₄` with defining set `A ⊆ Ω_a`,
  `e = |A ∩ (-2 A)|`.
* **Even-weight property of Hermitian self-dual quaternary codes**
  (`even_hammingNorm_of_isHermitianSelfDual`): every codeword of a Hermitian self-dual code
  over `𝔽₄` has even Hamming weight.

## Main declarations

* `Papers.arxiv_2312_06504.lisonekParam`, `lisonekParam_def`,
  `exists_lisonek_stabilizerCode`, `lisonekParam_constacyclic_eq_card_inter_negTwo`,
  `even_hammingNorm_of_isHermitianSelfDual`.

## Source correspondence

* Section 2.3: Lisoněk lengthening construction and `e = |A ∩ -2A|`.

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2312_06504

open Polynomial TauCeti

/-- Lisoněk's lengthening parameter `e = n - k - dim(D ∩ D^{⊥_h})` for a quaternary linear code `D`
of length `n`. -/
noncomputable def lisonekParam {n : ℕ} (D : LinearCode GF4 (Fin n)) : ℕ :=
  n - Module.finrank GF4 D - Module.finrank GF4 (D ⊓ hermitianDual D : LinearCode GF4 (Fin n))

/-- Definitional unfolding of `lisonekParam`. -/
theorem lisonekParam_def {n : ℕ} (D : LinearCode GF4 (Fin n)) :
    lisonekParam D =
      n - Module.finrank GF4 D -
        Module.finrank GF4 (D ⊓ hermitianDual D : LinearCode GF4 (Fin n)) := rfl

private lemma hermitianInner_smul_left {n : ℕ} (c : GF4) (x y : Fin n → GF4) :
    hermitianInner (c • x) y = c * hermitianInner x y := by
  simp only [hermitianInner_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

private lemma hermitianInner_smul_right {n : ℕ} (c : GF4) (x y : Fin n → GF4) :
    hermitianInner x (c • y) = c ^ 2 * hermitianInner x y := by
  simp only [hermitianInner_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

private lemma hermitianInner_add_left {n : ℕ} (x₁ x₂ y : Fin n → GF4) :
    hermitianInner (x₁ + x₂) y = hermitianInner x₁ y + hermitianInner x₂ y := by
  simp only [hermitianInner_def, Pi.add_apply, add_mul, Finset.sum_add_distrib]

private lemma hermitianInner_add_right {n : ℕ} (x y₁ y₂ : Fin n → GF4) :
    hermitianInner x (y₁ + y₂) = hermitianInner x y₁ + hermitianInner x y₂ := by
  have hchar : CharP GF4 2 := inferInstance
  simp only [hermitianInner_def, Pi.add_apply, add_sq', mul_add, Finset.sum_add_distrib]
  have h2 : ∀ z : GF4, z + z = 0 := CharTwo.add_self_eq_zero
  have hcross : ∑ i : Fin n, x i * (2 * y₁ i * y₂ i) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    calc
      x i * (2 * y₁ i * y₂ i) = x i * ((1 + 1 : GF4) * y₁ i * y₂ i) := by norm_num
      _ = x i * y₁ i * y₂ i + x i * y₁ i * y₂ i := by ring
      _ = 0 := h2 _
  rw [hcross, add_zero]

private lemma hermitianInner_sub_right {n : ℕ} (x y₁ y₂ : Fin n → GF4) :
    hermitianInner x (y₁ - y₂) = hermitianInner x y₁ - hermitianInner x y₂ := by
  have h2 : ∀ z : GF4, -z = z := CharTwo.neg_eq
  rw [sub_eq_add_neg, sub_eq_add_neg, hermitianInner_add_right]
  congr 1
  calc
    hermitianInner x (-y₂) = hermitianInner x ((-1 : GF4) • y₂) := by simp
    _ = (-1 : GF4) ^ 2 * hermitianInner x y₂ := hermitianInner_smul_right _ _ _
    _ = hermitianInner x y₂ := by norm_num
    _ = -hermitianInner x y₂ := (h2 _).symm

private lemma hermitianInner_sum_left {ι : Type*} {n : ℕ}
    (S : Finset ι) (f : ι → (Fin n → GF4)) (y : Fin n → GF4) :
    hermitianInner (∑ i ∈ S, f i) y = ∑ i ∈ S, hermitianInner (f i) y := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [hermitianInner_def]
  | insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, hermitianInner_add_left, ih]

private lemma hermitianInner_sum_right {ι : Type*} {n : ℕ}
    (x : Fin n → GF4) (S : Finset ι) (f : ι → (Fin n → GF4)) :
    hermitianInner x (∑ i ∈ S, f i) = ∑ i ∈ S, hermitianInner x (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [hermitianInner_def]
  | insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, hermitianInner_add_right, ih]

private lemma hermitianInner_symm {n : ℕ} (x y : Fin n → GF4) :
    hermitianInner y x = (hermitianInner x y) ^ 2 := by
  have hchar : CharP GF4 2 := inferInstance
  have h2 : ∀ z : GF4, z + z = 0 := CharTwo.add_self_eq_zero
  rw [hermitianInner_def, hermitianInner_def]
  have hcross : ∀ (S : Finset (Fin n)) (u : Fin n → GF4),
      (∑ i ∈ S, u i) ^ 2 = ∑ i ∈ S, u i ^ 2 := by
    intro S u
    induction S using Finset.induction_on with
    | empty => simp
    | insert i S hi ih =>
      rw [Finset.sum_insert hi, add_sq', ih, Finset.sum_insert hi]
      have hterm : 2 * u i * ∑ j ∈ S, u j = 0 := by
        calc
          2 * u i * ∑ j ∈ S, u j = (1 + 1 : GF4) * u i * ∑ j ∈ S, u j := by norm_num
          _ = (u i * ∑ j ∈ S, u j) + (u i * ∑ j ∈ S, u j) := by ring
          _ = 0 := h2 _
      rw [hterm, add_zero]
  rw [hcross]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h4 : (y i) ^ 4 = y i := by
    rcases gf4_eq_cases (y i) with h | h | h | h <;> rw [h]
    · simp
    · simp
    · calc omega ^ 4 = omega ^ 3 * omega := by ring
        _ = 1 * omega := by rw [omega_pow_three]
        _ = omega := one_mul _
    · calc (omega ^ 2) ^ 4 = (omega ^ 3) ^ 2 * omega ^ 2 := by ring
        _ = 1 ^ 2 * omega ^ 2 := by rw [omega_pow_three]
        _ = omega ^ 2 := by ring
  calc
    y i * x i ^ 2 = x i ^ 2 * y i := mul_comm _ _
    _ = (x i * y i ^ 2) ^ 2 := by rw [mul_pow, ← pow_mul, show 2 * 2 = 4 by norm_num, h4]

private lemma hermitianInner_self_eq_one_of_ne_zero {n : ℕ} {u : Fin n → GF4}
    (hne : hermitianInner u u ≠ 0) : hermitianInner u u = 1 := by
  have hval : ∀ z : GF4, z * z ^ 2 = 0 ∨ z * z ^ 2 = 1 := by
    intro z
    rcases gf4_eq_cases z with rfl | rfl | rfl | rfl
    · left; simp
    · right; simp
    · right; calc omega * omega ^ 2 = omega ^ 3 := by ring
        _ = 1 := omega_pow_three
    · right; calc omega ^ 2 * (omega ^ 2) ^ 2 = (omega ^ 3) ^ 2 := by ring
        _ = 1 := by rw [omega_pow_three]; ring
  have hsum : ∀ (S : Finset (Fin n)),
      (∑ i ∈ S, u i * u i ^ 2) = 0 ∨ (∑ i ∈ S, u i * u i ^ 2) = 1 := by
    intro S
    induction S using Finset.induction_on with
    | empty => left; simp
    | insert i S hi ih =>
      rw [Finset.sum_insert hi]
      rcases hval (u i) with h1 | h1 <;> rcases ih with h2 | h2 <;> rw [h1, h2]
      · left; simp
      · right; simp
      · right; simp
      · left; exact CharTwo.add_self_eq_zero 1
  rcases hsum Finset.univ with h0 | h1
  · exact False.elim (hne h0)
  · exact h1

/-- Every codeword in a Hermitian self-dual linear code over `𝔽₄` has even Hamming weight. -/
theorem even_hammingNorm_of_isHermitianSelfDual {n : ℕ}
    {D : LinearCode GF4 (Fin n)} (hself : hermitianDual D = D) {c : Fin n → GF4} (hc : c ∈ D) :
    let _ := Classical.decEq GF4
    Even (hammingNorm c) := by
  classical
  dsimp only
  have hc_orth : hermitianInner c c = 0 := by
    have hc' : c ∈ hermitianDual D := hself.symm ▸ hc
    exact mem_hermitianDual_iff.mp hc' c hc
  have hterm : ∀ i : Fin n, c i * (c i) ^ 2 = if c i ≠ 0 then 1 else 0 := by
    intro i
    rcases gf4_eq_cases (c i) with h | h | h | h <;> rw [h]
    · simp
    · simp
    · rw [ite_eq_left_iff.mpr fun h0 ↦ False.elim (h0 omega_ne_zero)]
      calc omega * omega ^ 2 = omega ^ 3 := by ring
        _ = 1 := omega_pow_three
    · have hne : omega ^ 2 ≠ 0 := pow_ne_zero 2 omega_ne_zero
      rw [ite_eq_left_iff.mpr fun h0 ↦ False.elim (h0 hne)]
      calc omega ^ 2 * (omega ^ 2) ^ 2 = (omega ^ 3) ^ 2 := by ring
        _ = 1 := by rw [omega_pow_three]; ring
  have hcast : (hammingNorm c : GF4) = 0 := by
    rw [← hc_orth, hermitianInner_def]
    simp_rw [hterm, hammingNorm, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
      Nat.cast_zero]
  have hchar : CharP GF4 2 := inferInstance
  have h2_gf4 : ((2 : ℕ) : GF4) = 0 := CharTwo.two_eq_zero
  rcases Nat.even_or_odd (hammingNorm c) with heven | ⟨k, hodd⟩
  · exact heven
  · rw [hodd, Nat.cast_add, Nat.cast_mul, h2_gf4, zero_mul, zero_add, Nat.cast_one] at hcast
    exact False.elim (one_ne_zero hcast)

private lemma linearIndependent_of_hermitian_orthonormal {n m : ℕ} {w : Fin m → (Fin n → GF4)}
    (horth : ∀ i j, hermitianInner (w i) (w j) = if i = j then 1 else 0) :
    LinearIndependent GF4 w := by
  rw [Fintype.linearIndependent_iff]
  intro α hα j
  have h0 : hermitianInner (∑ i : Fin m, α i • w i) (w j) = 0 := by
    rw [hα]; simp [hermitianInner_def]
  rw [hermitianInner_sum_left] at h0
  simp_rw [hermitianInner_smul_left, horth, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq'] at h0
  simpa using h0

private lemma exists_hermitian_orthonormal_basis_aux :
    ∀ (m : ℕ) {n : ℕ} (W : Submodule GF4 (Fin n → GF4)),
      Module.finrank GF4 W = m →
      (W ⊓ hermitianDual W : LinearCode GF4 (Fin n)) = ⊥ →
      ∃ w : Fin m → (Fin n → GF4),
        (∀ i, w i ∈ W) ∧
        (∀ i j, hermitianInner (w i) (w j) = if i = j then 1 else 0) := by
  intro m
  induction m with
  | zero =>
    intro n W _ _
    exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  | succ k ih =>
    intro n W hdim hnondeg
    have hex_noniso : ∃ u ∈ W, hermitianInner u u ≠ 0 := by
      by_contra hall
      push Not at hall
      have h2 : ∀ z : GF4, z + z = 0 := CharTwo.add_self_eq_zero
      have horth : W ≤ hermitianDual W := by
        intro y hyW
        rw [mem_hermitianDual_iff]
        intro x hxW
        have h1 : hermitianInner x y + (hermitianInner x y) ^ 2 = 0 := by
          have h := hall (x + y) (W.add_mem hxW hyW)
          rw [hermitianInner_add_left, hermitianInner_add_right, hermitianInner_add_right,
            hall x hxW, hall y hyW, hermitianInner_symm x y, zero_add, add_zero] at h
          exact h
        have h2' : omega ^ 2 * hermitianInner x y + omega * (hermitianInner x y) ^ 2 = 0 := by
          have h := hall (x + omega • y) (W.add_mem hxW (W.smul_mem omega hyW))
          rw [hermitianInner_add_left, hermitianInner_add_right, hermitianInner_add_right,
            hermitianInner_smul_left, hermitianInner_smul_right,
            hermitianInner_smul_left, hermitianInner_smul_right,
            hall x hxW, hall y hyW, hermitianInner_symm x y,
            mul_zero, mul_zero, zero_add, add_zero] at h
          exact h
        have h3 : (omega ^ 2 + omega) * hermitianInner x y = 0 := by
          have hcomb :
              (omega ^ 2 * hermitianInner x y + omega * (hermitianInner x y) ^ 2) +
                omega * (hermitianInner x y + (hermitianInner x y) ^ 2) = 0 := by
            rw [h2', h1, mul_zero, add_zero]
          have hident :
              (omega ^ 2 + omega) * hermitianInner x y =
                ((omega ^ 2 * hermitianInner x y + omega * (hermitianInner x y) ^ 2) +
                  omega * (hermitianInner x y + (hermitianInner x y) ^ 2)) -
                  (omega * (hermitianInner x y) ^ 2 + omega * (hermitianInner x y) ^ 2) := by
            ring
          rw [hident, hcomb, h2, sub_self]
        have hw1 : omega ^ 2 + omega = 1 := by
          calc
            omega ^ 2 + omega = (omega + 1) + omega := by rw [omega_sq]
            _ = (omega + omega) + 1 := by ring
            _ = 1 := by rw [h2, zero_add]
        rw [hw1, one_mul] at h3
        exact h3
      have hbot : W = ⊥ := by
        rw [← inf_of_le_left horth]
        exact hnondeg
      rw [hbot, finrank_bot] at hdim
      omega
    obtain ⟨u, huW, hu_self0⟩ := hex_noniso
    have hu_self : hermitianInner u u = 1 := hermitianInner_self_eq_one_of_ne_zero hu_self0
    let L : Submodule GF4 (Fin n → GF4) := Submodule.span GF4 {u}
    let W' : Submodule GF4 (Fin n → GF4) := W ⊓ hermitianDual L
    have hLW'_disj : Disjoint L W' := by
      rw [Submodule.disjoint_def]
      intro x hxL hxW'
      rcases Submodule.mem_span_singleton.mp hxL with ⟨c, rfl⟩
      have horth := mem_hermitianDual_iff.mp hxW'.2 u
        (Submodule.subset_span (Set.mem_singleton u))
      rw [hermitianInner_smul_right, hu_self, mul_one] at horth
      rw [sq_eq_zero_iff.mp horth, zero_smul]
    have hLW'_sup : L ⊔ W' = W := by
      apply le_antisymm
      · refine sup_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr huW)) inf_le_left
      · intro y hyW
        let c : GF4 := hermitianInner y u
        have hcL : c • u ∈ L :=
          Submodule.smul_mem L c (Submodule.subset_span (Set.mem_singleton u))
        have hyW' : y - c • u ∈ W' := by
          refine ⟨W.sub_mem hyW (Submodule.smul_mem W c huW), ?_⟩
          refine SetLike.mem_coe.mpr (mem_hermitianDual_iff.mpr fun z hzL ↦ ?_)
          rcases Submodule.mem_span_singleton.mp hzL with ⟨d, rfl⟩
          rw [hermitianInner_smul_left, hermitianInner_sub_right, hermitianInner_smul_right,
            hu_self, mul_one, hermitianInner_symm y u, sub_self, mul_zero]
        have hy_eq : y = c • u + (y - c • u) := (add_sub_cancel _ _).symm
        rw [hy_eq]
        exact Submodule.add_mem_sup hcL hyW'
    have hL_dim : Module.finrank GF4 L = 1 := by
      refine finrank_span_singleton ?_
      intro hu0
      apply hu_self0
      simp [hu0, hermitianInner_def]
    have hW'_dim : Module.finrank GF4 W' = k := by
      have hmod := Submodule.finrank_sup_add_finrank_inf_eq L W'
      rw [hLW'_sup, hdim, hL_dim, disjoint_iff.mp hLW'_disj, finrank_bot, add_zero] at hmod
      omega
    have hW'_nondeg : W' ⊓ hermitianDual W' = ⊥ := by
      rw [eq_bot_iff]
      intro z hz
      have hz_in : z ∈ W ⊓ hermitianDual W := by
        refine ⟨hz.1.1, ?_⟩
        refine SetLike.mem_coe.mpr (mem_hermitianDual_iff.mpr fun y hyW ↦ ?_)
        have hy_sup : y ∈ L ⊔ W' := by rw [hLW'_sup]; exact hyW
        rcases Submodule.mem_sup.mp hy_sup with ⟨x₁, hx₁L, x₂, hx₂W', rfl⟩
        rw [hermitianInner_add_left,
          mem_hermitianDual_iff.mp hz.1.2 x₁ hx₁L,
          mem_hermitianDual_iff.mp hz.2 x₂ hx₂W', add_zero]
      rw [hnondeg] at hz_in
      exact hz_in
    obtain ⟨w', hw'W', hw'orth⟩ := ih W' hW'_dim hW'_nondeg
    refine ⟨Fin.cons u w', ?_, ?_⟩
    · intro i
      refine Fin.cases huW (fun j ↦ (hw'W' j).1) i
    · intro i j
      refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
      · simp [hu_self]
      · rw [Fin.cons_zero, Fin.cons_succ, ite_eq_right_iff.mpr fun h ↦ nomatch h]
        exact mem_hermitianDual_iff.mp (hw'W' j').2 u
          (Submodule.subset_span (Set.mem_singleton u))
      · rw [Fin.cons_succ, Fin.cons_zero, ite_eq_right_iff.mpr fun h ↦ nomatch h]
        rw [hermitianInner_symm u (w' i'),
          mem_hermitianDual_iff.mp (hw'W' i').2 u (Submodule.subset_span (Set.mem_singleton u))]
        exact (zero_pow (by decide : 2 ≠ 0) : (0 : GF4) ^ 2 = 0)
      · simp only [Fin.cons_succ, Fin.succ_inj]
        exact hw'orth i' j'

private lemma exists_hermitian_orthonormal_basis {n : ℕ} (W : Submodule GF4 (Fin n → GF4))
    (hnondeg : W ⊓ hermitianDual W = ⊥) :
    ∃ w : Fin (Module.finrank GF4 W) → (Fin n → GF4),
      (∀ i, w i ∈ W) ∧
      (∀ i j, hermitianInner (w i) (w j) = if i = j then 1 else 0) :=
  exists_hermitian_orthonormal_basis_aux (Module.finrank GF4 W) W rfl hnondeg

private lemma exists_lisonek_extension {n : ℕ} (D : LinearCode GF4 (Fin n)) :
    let _ := Classical.decEq GF4
    ∃ D_ext : LinearCode GF4 (Fin (n + lisonekParam D)),
      IsHermitianDualContaining D_ext ∧
      Module.finrank GF4 D_ext = Module.finrank GF4 D + lisonekParam D ∧
      (∀ v ∈ D_ext, v ≠ 0 → (D ≤ hermitianDual D ∨ v ∉ hermitianDual D_ext) →
        min ((D : Set (Fin n → GF4)).hammingMinDist : ℕ)
            (((D ⊔ hermitianDual D : LinearCode GF4 (Fin n)) :
              Set (Fin n → GF4)).hammingMinDist + 1) ≤ hammingNorm v) := by
  classical
  dsimp only
  let H : LinearCode GF4 (Fin n) := D ⊓ hermitianDual D
  have hH_le : H ≤ hermitianDual D := inf_le_right
  obtain ⟨W, hHW⟩ := Submodule.exists_isCompl H
  let W' : LinearCode GF4 (Fin n) := W ⊓ hermitianDual D
  have hHW'_disj : Disjoint H W' := by
    rw [Submodule.disjoint_def]
    intro x hxH hxW'
    have h1 : x ∈ H ⊓ W := ⟨hxH, hxW'.1⟩
    rwa [disjoint_iff.mp hHW.1] at h1
  have hHW'_sup : H ⊔ W' = hermitianDual D := by
    apply le_antisymm (sup_le hH_le inf_le_right)
    intro y hy
    have hy_top : y ∈ H ⊔ W := by rw [codisjoint_iff.mp hHW.2]; trivial
    rcases Submodule.mem_sup.mp hy_top with ⟨h, hh, w, hw, rfl⟩
    refine Submodule.add_mem_sup hh ⟨hw, ?_⟩
    have hw_eq : w = (h + w) - h := (add_sub_cancel_left h w).symm
    rw [hw_eq]
    exact (hermitianDual D).sub_mem hy (hH_le hh)
  have hdual_dim := RingEquiv.finrank_add_finrank_galoisDual (frobeniusEquiv GF4 2) D
  rw [Fintype.card_fin, ← hermitianDual_def] at hdual_dim
  have hH_le_D : Module.finrank GF4 H ≤ Module.finrank GF4 D := Submodule.finrank_mono inf_le_left
  have hH_le_dual : Module.finrank GF4 H ≤ Module.finrank GF4 (hermitianDual D) :=
    Submodule.finrank_mono inf_le_right
  have hW'_dim : Module.finrank GF4 W' = lisonekParam D := by
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq H W'
    rw [hHW'_sup, disjoint_iff.mp hHW'_disj, finrank_bot, add_zero] at hmod
    rw [lisonekParam_def]
    dsimp only [H] at hmod hH_le_D hH_le_dual
    omega
  have hW'_nondeg : W' ⊓ hermitianDual W' = ⊥ := by
    rw [eq_bot_iff]
    intro z hz
    have hz_in_H : z ∈ H := by
      refine ⟨?_, hz.1.2⟩
      rw [← hermitianDual_hermitianDual D]
      refine SetLike.mem_coe.mpr (mem_hermitianDual_iff.mpr fun y hy ↦ ?_)
      have hy_sup : y ∈ H ⊔ W' := by rw [hHW'_sup]; exact hy
      rcases Submodule.mem_sup.mp hy_sup with ⟨h, hh, w, hw, rfl⟩
      rw [hermitianInner_add_left,
        mem_hermitianDual_iff.mp hz.1.2 h hh.1,
        mem_hermitianDual_iff.mp hz.2 w hw, add_zero]
    have hz_disj : z ∈ H ⊓ W' := ⟨hz_in_H, hz.1⟩
    rwa [disjoint_iff.mp hHW'_disj] at hz_disj
  let e := lisonekParam D
  obtain ⟨w', hw'W', hw'orth⟩ := exists_hermitian_orthonormal_basis W' hW'_nondeg
  let w : Fin e → (Fin n → GF4) := fun j ↦ w' (Fin.cast hW'_dim.symm j)
  have hwW' : ∀ j : Fin e, w j ∈ W' := fun j ↦ hw'W' _
  have hworth : ∀ i j : Fin e, hermitianInner (w i) (w j) = if i = j then 1 else 0 := by
    intro i j
    dsimp only [w]
    rw [hw'orth]
    simp
  let embL : (Fin n → GF4) →ₗ[GF4] (Fin (n + e) → GF4) :=
    { toFun := fun c ↦ Fin.append c 0
      map_add' := fun c₁ c₂ ↦ by ext i; refine Fin.addCases (fun j ↦ by simp) (fun j ↦ by simp) i
      map_smul' := fun r c ↦ by ext i; refine Fin.addCases (fun j ↦ by simp) (fun j ↦ by simp) i }
  let basisR : Fin e → (Fin (n + e) → GF4) :=
    fun j ↦ Fin.append (w j) (Pi.single j 1)
  let D_ext : LinearCode GF4 (Fin (n + e)) :=
    D.map embL ⊔ Submodule.span GF4 (Set.range basisR)
  have hD_ext_dim : Module.finrank GF4 D_ext = Module.finrank GF4 D + e := by
    let R_sub : Submodule GF4 (Fin (n + e) → GF4) := Submodule.span GF4 (Set.range basisR)
    have hdisj_LR : Disjoint (D.map embL) R_sub := by
      rw [Submodule.disjoint_def]
      intro v hvL hvR
      rcases hvL with ⟨c, hc, rfl⟩
      rw [Submodule.mem_span_range_iff_exists_fun] at hvR
      obtain ⟨α, hα⟩ := hvR
      have hα0 : α = 0 := by
        ext j
        have hcoord := congrFun hα (Fin.natAdd n j)
        simp only [embL, LinearMap.coe_mk, AddHom.coe_mk, Fin.append_right, Pi.zero_apply,
          Finset.sum_apply, Pi.smul_apply, smul_eq_mul, basisR, Pi.single_apply] at hcoord
        rw [Finset.sum_eq_single j] at hcoord
        · simpa using hcoord
        · intro j' _ hne; simp [hne.symm]
        · intro hj; exact False.elim (hj (Finset.mem_univ j))
      rw [hα0] at hα
      simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero] at hα
      exact hα.symm
    have hemb_inj : Function.Injective embL := by
      intro c₁ c₂ heq
      ext i
      simpa [embL] using congrFun heq (Fin.castAdd e i)
    have hR_ind : LinearIndependent GF4 basisR := by
      rw [Fintype.linearIndependent_iff]
      intro α hα j
      have hcoord := congrFun hα (Fin.natAdd n j)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, basisR, Fin.append_right,
        Pi.single_apply, Pi.zero_apply] at hcoord
      rw [Finset.sum_eq_single j] at hcoord
      · simpa using hcoord
      · intro j' _ hne; simp [hne.symm]
      · intro hj; exact False.elim (hj (Finset.mem_univ j))
    have hmap_dim : Module.finrank GF4 (D.map embL) = Module.finrank GF4 D :=
      (Submodule.equivMapOfInjective embL hemb_inj D).finrank_eq.symm
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq (D.map embL) R_sub
    rw [disjoint_iff.mp hdisj_LR, finrank_bot, add_zero, hmap_dim,
      finrank_span_eq_card hR_ind, Fintype.card_fin] at hmod
    exact hmod
  have hinner_append : ∀ (x₁ x₂ : Fin n → GF4) (z₁ z₂ : Fin e → GF4),
      hermitianInner (Fin.append x₁ z₁) (Fin.append x₂ z₂) =
        hermitianInner x₁ x₂ + hermitianInner z₁ z₂ := by
    intro x₁ x₂ z₁ z₂
    simp only [hermitianInner_def, Fin.sum_univ_add, Fin.append_left, Fin.append_right]
  have hw_orth_sum : ∀ (i : Fin e) (α : Fin e → GF4),
      hermitianInner (w i) (∑ j : Fin e, α j • w j) = (α i) ^ 2 := by
    intro i α
    rw [hermitianInner_sum_right]
    simp_rw [hermitianInner_smul_right, hworth, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
    simp only [Finset.mem_univ, ↓reduceIte]
  have hsingle_inner : ∀ (i : Fin e) (z : Fin e → GF4),
      hermitianInner (Pi.single i (1 : GF4)) z = (z i) ^ 2 := by
    intro i z
    simp only [hermitianInner_def, Pi.single_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hne; simp [hne]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  have hdual_ext_char : ∀ v : Fin (n + e) → GF4,
      v ∈ hermitianDual D_ext ↔
        ∃ (h : Fin n → GF4) (α : Fin e → GF4),
          h ∈ H ∧ v = Fin.append (h + ∑ j : Fin e, α j • w j) α := by
    intro v
    let y : Fin n → GF4 := fun i ↦ v (Fin.castAdd e i)
    let z : Fin e → GF4 := fun j ↦ v (Fin.natAdd n j)
    have hv_app : v = Fin.append y z := by
      ext i
      refine Fin.addCases (fun j ↦ by simp [y]) (fun j ↦ by simp [z]) i
    constructor
    · intro hv
      rw [mem_hermitianDual_iff] at hv
      have hy_dual : y ∈ hermitianDual D := by
        rw [mem_hermitianDual_iff]
        intro c hc
        have h0 := hv (embL c) (Submodule.mem_sup_left (Submodule.mem_map_of_mem hc))
        rw [hv_app] at h0
        dsimp only [embL, LinearMap.coe_mk, AddHom.coe_mk] at h0
        rw [hinner_append] at h0
        have hz0 : hermitianInner (0 : Fin e → GF4) z = 0 := by simp [hermitianInner_def]
        rwa [hz0, add_zero] at h0
      have hy_sup : y ∈ H ⊔ W' := by rw [hHW'_sup]; exact hy_dual
      rcases Submodule.mem_sup.mp hy_sup with ⟨h, hh, u, hu, hy_eq⟩
      have hu_span : u ∈ Submodule.span GF4 (Set.range w) := by
        have hsp_eq : Submodule.span GF4 (Set.range w) = W' := by
          refine Submodule.eq_of_le_of_finrank_eq
            (Submodule.span_le.mpr (Set.range_subset_iff.mpr hwW')) ?_
          rw [finrank_span_eq_card (linearIndependent_of_hermitian_orthonormal hworth),
            Fintype.card_fin, hW'_dim]
        rwa [hsp_eq]
      rw [Submodule.mem_span_range_iff_exists_fun] at hu_span
      obtain ⟨α, hα⟩ := hu_span
      refine ⟨h, α, hh, ?_⟩
      rw [hv_app, ← hy_eq, ← hα]
      congr 1
      ext j
      have h0 := hv (basisR j) (Submodule.mem_sup_right (Submodule.subset_span ⟨j, rfl⟩))
      rw [hv_app, ← hy_eq, ← hα] at h0
      dsimp only [basisR] at h0
      rw [hinner_append, hermitianInner_add_right] at h0
      have hwh0 : hermitianInner (w j) h = 0 := by
        rw [hermitianInner_symm, mem_hermitianDual_iff.mp (hwW' j).2 h hh.1,
          (zero_pow (by decide : 2 ≠ 0) : (0 : GF4) ^ 2 = 0)]
      rw [hwh0, zero_add, hw_orth_sum, hsingle_inner] at h0
      have hsq : (α j + z j) ^ 2 = 0 := by
        have hchar : CharP GF4 2 := inferInstance
        rw [add_sq']
        have hterm : 2 * α j * z j = 0 := by
          calc
            2 * α j * z j = (1 + 1 : GF4) * α j * z j := by norm_num
            _ = α j * z j + α j * z j := by ring
            _ = 0 := CharTwo.add_self_eq_zero _
        rw [hterm, add_zero]
        exact h0
      have hsum0 : α j + z j = 0 := sq_eq_zero_iff.mp hsq
      have hz_eq : z j = α j := by
        have hchar : CharP GF4 2 := inferInstance
        calc z j = 0 + z j := (zero_add _).symm
          _ = (α j + α j) + z j := by rw [CharTwo.add_self_eq_zero]
          _ = α j + (α j + z j) := by ring
          _ = α j + 0 := by rw [hsum0]
          _ = α j := add_zero _
      exact hz_eq
    · rintro ⟨h, α, hh, rfl⟩
      rw [mem_hermitianDual_iff]
      intro u huD
      rcases Submodule.mem_sup.mp huD with ⟨x₁, hx₁L, x₂, hx₂R, rfl⟩
      rw [hermitianInner_add_left]
      have h1 : hermitianInner x₁ (Fin.append (h + ∑ j : Fin e, α j • w j) α) = 0 := by
        rcases hx₁L with ⟨c, hc, rfl⟩
        dsimp only [embL, LinearMap.coe_mk, AddHom.coe_mk]
        rw [hinner_append]
        have hz0 : hermitianInner (0 : Fin e → GF4) α = 0 := by simp [hermitianInner_def]
        rw [hz0, add_zero, hermitianInner_add_right,
          mem_hermitianDual_iff.mp hh.2 c hc, zero_add, hermitianInner_sum_right]
        simp_rw [hermitianInner_smul_right]
        simp [fun j ↦ mem_hermitianDual_iff.mp (hwW' j).2 c hc]
      have h2 : hermitianInner x₂ (Fin.append (h + ∑ j : Fin e, α j • w j) α) = 0 := by
        rw [Submodule.mem_span_range_iff_exists_fun] at hx₂R
        obtain ⟨β, rfl⟩ := hx₂R
        rw [hermitianInner_sum_left]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [hermitianInner_smul_left]
        dsimp only [basisR]
        rw [hinner_append, hermitianInner_add_right]
        have hwh0 : hermitianInner (w i) h = 0 := by
          rw [hermitianInner_symm, mem_hermitianDual_iff.mp (hwW' i).2 h hh.1,
            (zero_pow (by decide : 2 ≠ 0) : (0 : GF4) ^ 2 = 0)]
        rw [hwh0, zero_add, hw_orth_sum, hsingle_inner, CharTwo.add_self_eq_zero, mul_zero]
      rw [h1, h2, add_zero]
  have hsum_basisR : ∀ (c : Fin n → GF4) (α : Fin e → GF4),
      embL c + ∑ j : Fin e, α j • basisR j = Fin.append (c + ∑ j : Fin e, α j • w j) α := by
    intro c α
    ext i
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
    · simp [embL, basisR, Finset.sum_apply]
    · simp only [embL, LinearMap.coe_mk, AddHom.coe_mk, Fin.append_right, Pi.zero_apply,
        Pi.add_apply, zero_add, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, basisR,
        Pi.single_apply]
      rw [Finset.sum_eq_single j]
      · simp
      · intro j' _ hne; simp [hne.symm]
      · intro hj; exact False.elim (hj (Finset.mem_univ j))
  have hD_ext_dual_cont : IsHermitianDualContaining D_ext := by
    intro v hv
    obtain ⟨h, α, hh, rfl⟩ := (hdual_ext_char v).mp hv
    rw [← hsum_basisR]
    exact Submodule.add_mem_sup
      (Submodule.mem_map_of_mem hh.1)
      (Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
  have hwt_append : ∀ (x : Fin n → GF4) (z : Fin e → GF4),
      hammingNorm (Fin.append x z) = hammingNorm x + hammingNorm z := by
    intro x z
    simp only [hammingNorm, Finset.card_filter, Fin.sum_univ_add, Fin.append_left,
      Fin.append_right]
  refine ⟨D_ext, hD_ext_dual_cont, hD_ext_dim, fun v hvD hv0 hv_cond ↦ ?_⟩
  rcases Submodule.mem_sup.mp hvD with ⟨x₁, hx₁L, x₂, hx₂R, rfl⟩
  rcases hx₁L with ⟨c, hc, rfl⟩
  rw [Submodule.mem_span_range_iff_exists_fun] at hx₂R
  obtain ⟨α, rfl⟩ := hx₂R
  rw [hsum_basisR, hwt_append]
  by_cases hα0 : α = 0
  · subst hα0
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero, hammingNorm_zero]
    have hc0 : c ≠ 0 := by
      rcases hv_cond with _ | hv_not_dual
      · intro hc_eq
        apply hv0
        rw [hsum_basisR, hc_eq]
        ext i; refine Fin.addCases (fun j ↦ by simp) (fun j ↦ by simp) i
      · intro hc_eq
        apply hv_not_dual
        rw [hsum_basisR, hdual_ext_char]
        exact ⟨c, 0, ⟨hc, hc_eq ▸ (hermitianDual D).zero_mem⟩, by simp⟩
    exact le_trans (min_le_left _ _) (Set.hammingMinDist_le_hammingNorm D.zero_mem hc hc0)
  · have hα_pos : 1 ≤ hammingNorm α :=
      Nat.pos_of_ne_zero (mt hammingNorm_eq_zero.mp hα0)
    have hleft_mem : c + ∑ j : Fin e, α j • w j ∈ D ⊔ hermitianDual D :=
      Submodule.add_mem_sup hc
        (Submodule.sum_mem _ fun j _ ↦
          Submodule.smul_mem _ _ (hHW'_sup ▸ Submodule.mem_sup_right (hwW' j)))
    have hleft_ne0 : c + ∑ j : Fin e, α j • w j ≠ 0 := by
      intro h0
      have hw_sum_in : ∑ j : Fin e, α j • w j ∈ H ⊓ W' := by
        refine ⟨?_, Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (hwW' j)⟩
        have heq_neg : ∑ j : Fin e, α j • w j = -c :=
          eq_neg_of_add_eq_zero_right h0
        have hsum_dual : ∑ j : Fin e, α j • w j ∈ hermitianDual D :=
          hHW'_sup ▸ Submodule.mem_sup_right
            (Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (hwW' j))
        exact ⟨heq_neg ▸ D.neg_mem hc, hsum_dual⟩
      rw [disjoint_iff.mp hHW'_disj, Submodule.mem_bot] at hw_sum_in
      exact hα0 (funext (Fintype.linearIndependent_iff.mp
        (linearIndependent_of_hermitian_orthonormal hworth) α hw_sum_in))
    have hle := Set.hammingMinDist_le_hammingNorm
      (D ⊔ hermitianDual D).zero_mem hleft_mem hleft_ne0
    refine le_trans (min_le_right _ _) ?_
    omega

/-- **Theorem `\ref{lisonek}` (Lisoněk lengthening construction)**: Any quaternary linear `[n, k]₄`
code `D` with `e = lisonekParam D = n - k - dim(D ∩ D^{⊥_h})` and positive quantum dimension
`2k - n + e > 0` yields a binary quantum stabilizer code with parameters `[[n + e, 2k - n + e, d]]₂`
and `d ≥ min {d(D), d(D + D^{⊥_h}) + 1}`. -/
theorem exists_lisonek_stabilizerCode {n : ℕ} (D : LinearCode GF4 (Fin n))
    (hdim : n < 2 * Module.finrank GF4 D + lisonekParam D) :
    let _ := Classical.decEq GF4
    ∃ Q : BinaryStabilizerCode (n + lisonekParam D),
      Q.logicalDim = 2 * Module.finrank GF4 D + lisonekParam D - n ∧
      min ((D : Set (Fin n → GF4)).hammingMinDist : ℕ)
          (((D ⊔ hermitianDual D : LinearCode GF4 (Fin n)) :
            Set (Fin n → GF4)).hammingMinDist + 1) ≤ Q.minDist := by
  classical
  dsimp only
  obtain ⟨D_ext, hD_ext_dual_cont, hD_ext_dim, hdist_bound⟩ := exists_lisonek_extension D
  refine ⟨crssStabilizerCode hD_ext_dual_cont, ?_, ?_⟩
  · rw [logicalDim_crssStabilizerCode, hD_ext_dim]
    omega
  · by_cases hself : hermitianDual D_ext = D_ext
    · exfalso
      have hdual_ext_dim :=
        RingEquiv.finrank_add_finrank_galoisDual (frobeniusEquiv GF4 2) D_ext
      rw [Fintype.card_fin, ← hermitianDual_def, hself] at hdual_ext_dim
      omega
    · rw [minDist_crssStabilizerCode_of_ne hD_ext_dual_cont hself]
      dsimp only
      have hnonempty :
          {d : ℕ | ∃ c ∈ D_ext, c ∉ hermitianDual D_ext ∧ hammingNorm c = d}.Nonempty := by
        have hnot_le : ¬ D_ext ≤ hermitianDual D_ext := fun hle ↦
          hself (le_antisymm hD_ext_dual_cont hle)
        obtain ⟨v, hvD, hvD'⟩ := IsConcreteLE.not_le_iff_exists.mp hnot_le
        exact ⟨hammingNorm v, v, hvD, hvD', rfl⟩
      refine le_csInf hnonempty ?_
      rintro d ⟨v, hvD, hvD', rfl⟩
      have hv0 : v ≠ 0 := fun h0 ↦ hvD' (h0 ▸ (hermitianDual D_ext).zero_mem)
      exact hdist_bound v hvD hv0 (Or.inr hvD')

/-- **Theorem `\ref{lisonek}` (Self-dual boundary case)**: If `D ≤ D^{⊥_h}`, then Lisoněk
lengthening produces an `[[n + e, 0, d]]₂` binary stabilizer code from a Hermitian self-dual
code, so `d` is even and `d ≥ min {d(D), d(D + D^{⊥_h}) + 1}`. -/
theorem exists_lisonek_stabilizerCode_selfDual {n : ℕ}
    (D : LinearCode GF4 (Fin n)) (hle : D ≤ hermitianDual D) :
    let _ := Classical.decEq GF4
    ∃ Q : BinaryStabilizerCode (n + lisonekParam D),
      Q.logicalDim = 0 ∧
      Even Q.minDist ∧
      min ((D : Set (Fin n → GF4)).hammingMinDist : ℕ)
          (((D ⊔ hermitianDual D : LinearCode GF4 (Fin n)) :
            Set (Fin n → GF4)).hammingMinDist + 1) ≤ Q.minDist := by
  classical
  dsimp only
  obtain ⟨D_ext, hD_ext_dual_cont, hD_ext_dim, hdist_bound⟩ := exists_lisonek_extension D
  have hinf_eq : (D ⊓ hermitianDual D : LinearCode GF4 (Fin n)) = D := inf_of_le_left hle
  have hdual_dim := RingEquiv.finrank_add_finrank_galoisDual (frobeniusEquiv GF4 2) D
  rw [Fintype.card_fin, ← hermitianDual_def] at hdual_dim
  have hle_dual : Module.finrank GF4 D ≤ Module.finrank GF4 (hermitianDual D) :=
    Submodule.finrank_mono hle
  have hparam_eq : 2 * Module.finrank GF4 D + lisonekParam D = n := by
    rw [lisonekParam_def, hinf_eq]; omega
  have hself : hermitianDual D_ext = D_ext := by
    refine Submodule.eq_of_le_of_finrank_eq hD_ext_dual_cont ?_
    have hdual_ext_dim :=
      RingEquiv.finrank_add_finrank_galoisDual (frobeniusEquiv GF4 2) D_ext
    rw [Fintype.card_fin, ← hermitianDual_def] at hdual_ext_dim
    omega
  have hmin_props :
      Even (crssStabilizerCode hD_ext_dual_cont).minDist ∧
      min ((D : Set (Fin n → GF4)).hammingMinDist : ℕ)
          (((D ⊔ hermitianDual D : LinearCode GF4 (Fin n)) :
            Set (Fin n → GF4)).hammingMinDist + 1) ≤
        (crssStabilizerCode hD_ext_dual_cont).minDist := by
    rw [minDist_crssStabilizerCode_of_eq hD_ext_dual_cont hself]
    by_cases hbot : D_ext = ⊥
    · have hsub : (D_ext : Set (Fin (n + lisonekParam D) → GF4)).Subsingleton := by
        rw [hbot]; intro x hx y hy
        rw [SetLike.mem_coe, Submodule.mem_bot] at hx hy; rw [hx, hy]
      rw [Set.hammingMinDist_eq_zero_of_subsingleton hsub]
      have hD_dim0 : Module.finrank GF4 D = 0 := by
        have h1 : Module.finrank GF4 D_ext = 0 := hbot ▸ finrank_bot GF4 _
        omega
      have hD_sub : (D : Set (Fin n → GF4)).Subsingleton := by
        rw [Submodule.finrank_eq_zero.mp hD_dim0]; intro x hx y hy
        rw [SetLike.mem_coe, Submodule.mem_bot] at hx hy; rw [hx, hy]
      exact ⟨Even.zero, by
        rw [Set.hammingMinDist_eq_zero_of_subsingleton hD_sub, min_eq_left (Nat.zero_le _)]⟩
    · have hadd_ne : D_ext.toAddSubgroup ≠ ⊥ := fun h ↦ hbot (Submodule.toAddSubgroup_injective h)
      obtain ⟨v, hvD, hv0, hwt⟩ := Set.exists_hammingNorm_eq_hammingMinDist hadd_ne
      change v ∈ D_ext at hvD
      change hammingNorm v = (D_ext : Set (Fin (n + lisonekParam D) → GF4)).hammingMinDist at hwt
      rw [← hwt]
      exact ⟨even_hammingNorm_of_isHermitianSelfDual hself hvD,
        hdist_bound v hvD hv0 (Or.inl hle)⟩
  exact ⟨crssStabilizerCode hD_ext_dual_cont,
    by rw [logicalDim_crssStabilizerCode, hD_ext_dim]; omega, hmin_props.1, hmin_props.2⟩

/-- **Remark after Theorem `\ref{lisonek}`**: For an `a`-constacyclic code `D` of odd length `n`
over `𝔽₄` with defining set `A ⊆ Ω_a` (`A` a union of `4`-cyclotomic cosets), Lisoněk's
extension parameter equals `|A ∩ (-2 A)|`. -/
theorem lisonekParam_constacyclic_eq_card_inter_negTwo
    {K : Type*} [Field K] [Algebra GF4 K] [Algebra.IsAlgebraic GF4 K]
    {n : ℕ} (hn : Odd n) (a : GF4ˣ) {α : K} (hα : IsConstacyclicRoot n a α)
    {A : Finset (ZMod (orderOf a * n))}
    (hA_sub : A ⊆ omegaSet n (orderOf a)) (hA_union : IsCyclotomicUnion (orderOf a * n) A) :
    lisonekParam (cyclicCodeOfGenPoly n (genPolyOfSet hn.pos a hα hA_union)) =
      (A ∩ A.image (multiplier (orderOf a * n) (-2))).card := by
  have hn_pos : 0 < n := hn.pos
  have : NeZero n := ⟨hn_pos.ne'⟩
  have : NeZero (orderOf a * n) := neZero_orderOf_mul hn_pos a
  have hcop4 : Nat.Coprime 4 (orderOf a * n) := coprime_four_orderOf_mul hn a
  have hcop2 : Nat.Coprime 2 (orderOf a * n) := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.coprime_pow_left_iff (by norm_num)] at hcop4
    exact hcop4
  have hu2 : IsUnit (-2 : ZMod (orderOf a * n)) :=
    IsUnit.neg ((ZMod.isUnit_iff_coprime 2 (orderOf a * n)).mpr hcop2)
  set D := cyclicCodeOfGenPoly n (genPolyOfSet hn_pos a hα hA_union)
  set neg2A := A.image (multiplier (orderOf a * n) (-2))
  set B := omegaSet n (orderOf a) \ neg2A
  have hB_union : IsCyclotomicUnion (orderOf a * n) B :=
    isCyclotomicUnion_omegaSet_sdiff_negTwo hn a hA_union
  have hB_sub : B ⊆ omegaSet n (orderOf a) := Finset.sdiff_subset
  have hAB_union : IsCyclotomicUnion (orderOf a * n) (A ∪ B) := by
    intro s hs
    rcases Finset.mem_union.mp hs with hsA | hsB
    · exact (hA_union s hsA).trans Finset.subset_union_left
    · exact (hB_union s hsB).trans Finset.subset_union_right
  have hAB_sub : A ∪ B ⊆ omegaSet n (orderOf a) := Finset.union_subset hA_sub hB_sub
  have hinf_eq : D ⊓ hermitianDual D =
      cyclicCodeOfGenPoly n (genPolyOfSet hn_pos a hα hAB_union) := by
    rw [definingSet_hermitianDual hn a hα hA_sub hA_union]
    ext y
    dsimp only [D]
    simp only [Submodule.mem_inf, mem_cyclicCodeOfGenPoly]
    rw [← Polynomial.map_dvd_map' (algebraMap GF4 K), ← Polynomial.map_dvd_map' (algebraMap GF4 K),
      ← Polynomial.map_dvd_map' (algebraMap GF4 K),
      map_genPolyOfSet, map_genPolyOfSet, map_genPolyOfSet]
    have hprod_eq : ∀ T : Finset (ZMod (orderOf a * n)),
        (∏ s ∈ T, (X - C (α ^ s.val))) =
          (Multiset.map (fun b : K ↦ X - C b)
            (T.val.map (fun s : ZMod (orderOf a * n) ↦ α ^ s.val))).prod := by
      intro T
      rw [Finset.prod_eq_multiset_prod, Multiset.map_map]; rfl
    have hnodup : ∀ T : Finset (ZMod (orderOf a * n)),
        (Multiset.map (fun s : ZMod (orderOf a * n) ↦ α ^ s.val) T.val).Nodup := by
      intro T
      refine Multiset.Nodup.map_on ?_ T.nodup
      intro s₁ _ s₂ _ hs
      exact ZMod.pow_val_injective hα.1 hs
    by_cases hy0 : (codewordToPoly y).map (algebraMap GF4 K) = 0
    · simp [hy0]
    · rw [hprod_eq A, hprod_eq B, hprod_eq (A ∪ B),
        Multiset.prod_X_sub_C_dvd_iff_le_roots hy0,
        Multiset.prod_X_sub_C_dvd_iff_le_roots hy0,
        Multiset.prod_X_sub_C_dvd_iff_le_roots hy0,
        Multiset.le_iff_subset (hnodup A),
        Multiset.le_iff_subset (hnodup B),
        Multiset.le_iff_subset (hnodup (A ∪ B))]
      constructor
      · rintro ⟨hA, hB⟩ β hβ
        obtain ⟨s, hs, rfl⟩ := Multiset.mem_map.mp hβ
        rcases Finset.mem_union.mp hs with hsA | hsB
        · exact hA (Multiset.mem_map.mpr ⟨s, hsA, rfl⟩)
        · exact hB (Multiset.mem_map.mpr ⟨s, hsB, rfl⟩)
      · intro hAB
        refine ⟨fun β hβ ↦ hAB ?_, fun β hβ ↦ hAB ?_⟩
        · obtain ⟨s, hs, rfl⟩ := Multiset.mem_map.mp hβ
          exact Multiset.mem_map.mpr ⟨s, Finset.mem_union_left _ hs, rfl⟩
        · obtain ⟨s, hs, rfl⟩ := Multiset.mem_map.mp hβ
          exact Multiset.mem_map.mpr ⟨s, Finset.mem_union_right _ hs, rfl⟩
  rw [lisonekParam_def, hinf_eq,
    finrank_cyclicCodeOfGenPoly_genPolyOfSet hn_pos a hα hA_sub hA_union,
    finrank_cyclicCodeOfGenPoly_genPolyOfSet hn_pos a hα hAB_sub hAB_union]
  have hneg2_sub : neg2A ⊆ omegaSet n (orderOf a) := by
    intro x hx
    obtain ⟨s, hsA, rfl⟩ := Finset.mem_image.mp hx
    rw [multiplier_apply]
    push_cast
    exact neg_two_mul_mem_omegaSet hn_pos a (hA_sub hsA)
  have hneg2_card : neg2A.card = A.card := by
    refine Finset.card_image_of_injective A fun x y hxy ↦ ?_
    rw [multiplier_apply, multiplier_apply] at hxy
    push_cast at hxy
    exact hu2.mul_left_cancel hxy
  have hAB_eq : A ∪ B = omegaSet n (orderOf a) \ (neg2A \ A) := by
    ext x
    simp only [B, Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro (hxA | ⟨hxO, hxN⟩)
      · exact ⟨hA_sub hxA, fun h ↦ h.2 hxA⟩
      · exact ⟨hxO, fun h ↦ hxN h.1⟩
    · rintro ⟨hxO, hxNA⟩
      by_cases hxA : x ∈ A
      · exact Or.inl hxA
      · exact Or.inr ⟨hxO, fun hxN ↦ hxNA ⟨hxN, hxA⟩⟩
  have hsdiff_sub : neg2A \ A ⊆ omegaSet n (orderOf a) :=
    Finset.sdiff_subset.trans hneg2_sub
  have hAB_card : (A ∪ B).card = n - (A.card - (A ∩ neg2A).card) := by
    rw [hAB_eq, Finset.card_sdiff_of_subset hsdiff_sub, card_omegaSet hn_pos a,
      Finset.card_sdiff, hneg2_card]
  have hA_le : A.card ≤ n := by
    calc A.card ≤ (omegaSet n (orderOf a)).card := Finset.card_le_card hA_sub
      _ = n := card_omegaSet hn_pos a
  have hinter_le : (A ∩ neg2A).card ≤ A.card := Finset.card_le_card Finset.inter_subset_left
  omega

end Papers.arxiv_2312_06504
