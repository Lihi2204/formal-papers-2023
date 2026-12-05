module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milan Bašić, Aleksandar Ilić, Aleksandar
   Stamenković, "Maximal diameter of integral circulant graphs", arXiv:2307.09081,
   https://arxiv.org/abs/2307.09081v1, DOI: https://doi.org/10.1016/j.ic.2024.105208. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_09081.SubRankBound

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-!
# Strict Sub-Rank Upper Bound When Not All Prime Factors Are Private

This module proves the strict sub-rank distance reduction for Theorem 3.8 `(i)` and `(ii)` of
Milan Bašić, Aleksandar Ilić, and Aleksandar Stamenković, *Maximal diameter
of integral circulant graphs* (`arXiv:2307.09081v1`, `arXiv:2307.09081`), showing that whenever some
prime factor of `n` is not private to any divisor in `D`, every vertex `l : ZMod n` lies at
distance strictly below `maxDiamBound n + (if n % 4 = 2 then 1 else 0)`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2307_09081.dist_add_one_le_of_not_all_private`: unified walk-length bound
  `(icgGraph n D).dist 0 l + 1 ≤ maxDiamBound n + if n % 4 = 2 then 1 else 0` when some prime
  factor of `n` belongs to no `privatePrimes n D d`.

## Source correspondence

* `elsarticle-template-1-num.tex`, Section 3, Theorem 3.8
  (`\label{thm:t<k}`, parts `(i)` and `(ii)`, lines 1077–1157).
-/

public section

namespace Papers.arxiv_2307_09081

open SimpleGraph

private def primeWeight (n q : ℕ) : ℕ := if padicValNat q n = 1 then 1 else 2

private lemma one_le_primeWeight (n q : ℕ) : 1 ≤ primeWeight n q := by
  dsimp only [primeWeight]; split_ifs <;> omega

private lemma padicValNat_pos_of_pf {n q : ℕ} (hq : q ∈ n.primeFactors) :
    1 ≤ padicValNat q n := by
  obtain ⟨hp, hd, hn0⟩ := Nat.mem_primeFactors.mp hq
  rw [Nat.padicValNat_def, ← Nat.factorization_def n hp]
  exact hp.factorization_pos_of_dvd hn0 hd

private lemma prime_sq_dvd_iff_one_lt_padicValNat {p d : ℕ} (hp : p.Prime) (hd0 : d ≠ 0) :
    p ^ 2 ∣ d ↔ 1 < padicValNat p d := by
  rw [Nat.padicValNat_def, ← Nat.factorization_def d hp, hp.pow_dvd_iff_le_factorization hd0]
  omega

private lemma padicValNat_two_eq_one_of_mod_four_eq_two {n : ℕ} (hn4 : n % 4 = 2) :
    padicValNat 2 n = 1 := by
  have := padicValNat_pos_of_pf (Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two, Nat.dvd_of_mod_eq_zero (show n % 2 = 0 by omega), by omega⟩)
  by_contra hne
  obtain ⟨_, _⟩ := (prime_sq_dvd_iff_one_lt_padicValNat (d := n) Nat.prime_two (by omega)).mpr
    (by omega); omega

private lemma one_lt_padicValNat_two_of_mem_of_mod_four_ne_two {n : ℕ}
    (h2 : 2 ∈ n.primeFactors) (hn4 : n % 4 ≠ 2) : 1 < padicValNat 2 n := by
  obtain ⟨_, ⟨k, rfl⟩, hn0⟩ := Nat.mem_primeFactors.mp h2
  exact (prime_sq_dvd_iff_one_lt_padicValNat Nat.prime_two hn0).mp ⟨k / 2, by omega⟩

private lemma primeWeight_two_of_ne_two {n : ℕ} (h2 : 2 ∈ n.primeFactors) (hn4 : n % 4 ≠ 2) :
    primeWeight n 2 = 2 := by
  have := one_lt_padicValNat_two_of_mem_of_mod_four_ne_two h2 hn4
  simp [primeWeight, show padicValNat 2 n ≠ 1 by omega]

private lemma eq_of_mem_privatePrimes {n : ℕ} {D : Finset ℕ} {d₁ d₂ q : ℕ}
    (hd₂ : d₂ ∈ D) (hq₁ : q ∈ privatePrimes n D d₁) (hq₂ : q ∈ privatePrimes n D d₂) :
    d₁ = d₂ :=
  by_contra fun hne ↦ Finset.disjoint_left.mp (disjoint_privatePrimes_of_ne n hd₂ hne) hq₁ hq₂

private lemma mem_of_image_univ {t : ℕ} {f : Fin t → ℕ} {S : Finset ℕ}
    (hf : Finset.univ.image f = S) {x : ℕ} (hx : x ∈ S) : ∃ i, f i = x :=
  let ⟨i, _, hi⟩ := Finset.mem_image.mp (hf.symm ▸ hx); ⟨i, hi⟩

private lemma image_univ_mem {t : ℕ} {f : Fin t → ℕ} {S : Finset ℕ}
    (hf : Finset.univ.image f = S) (i : Fin t) : f i ∈ S :=
  hf ▸ Finset.mem_image_of_mem f (Finset.mem_univ i)

private lemma exists_fin_enum (D : Finset ℕ) :
    ∃ d : Fin D.card → ℕ, Finset.univ.image d = D ∧ Function.Injective d := by
  let e : Fin D.card ≃ D := D.equivFin.symm
  refine ⟨fun i ↦ (e i).1, ?_, Subtype.val_injective.comp e.injective⟩
  ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e i).2, fun hx ↦ ⟨e.symm ⟨x, hx⟩, by simp⟩⟩

private lemma selector_mem_privatePrimes {n t : ℕ} {D : Finset ℕ} {d p : Fin t → ℕ}
    (hd_img : Finset.univ.image d = D) (hp_mem : ∀ i, p i ∈ n.primeFactors)
    (h_nd : ∀ i, ¬ p i ∣ d i) (h_dv : ∀ i j, j ≠ i → p j ∣ d i) (i : Fin t) :
    p i ∈ privatePrimes n D (d i) :=
  mem_privatePrimes_iff.mpr ⟨hp_mem i, h_nd i, fun _ hd' hne ↦
    let ⟨j, hj⟩ := mem_of_image_univ hd_img hd'
    hj ▸ h_dv j i fun h ↦ hne (hj.symm.trans (congrArg d h.symm))⟩

private lemma exists_private_selectors_of_sub_rank {n : ℕ} {D : Finset ℕ}
    (hpriv : ∀ x ∈ D, (privatePrimes n D x).Nonempty) :
    ∃ (d p : Fin D.card → ℕ), Finset.univ.image d = D ∧ (∀ i, p i ∈ n.primeFactors) ∧
      Function.Injective p ∧ (∀ i, ¬ p i ∣ d i) ∧ (∀ i j, j ≠ i → p j ∣ d i) := by
  classical
  obtain ⟨d, hd_img, hd_inj⟩ := exists_fin_enum D
  let p : Fin D.card → ℕ := fun i ↦ (hpriv (d i) (image_univ_mem hd_img i)).choose
  have hp : ∀ i, p i ∈ privatePrimes n D (d i) :=
    fun i ↦ (hpriv (d i) (image_univ_mem hd_img i)).choose_spec
  exact ⟨d, p, hd_img, fun i ↦ (mem_privatePrimes_iff.mp (hp i)).1, fun i j hij ↦
    hd_inj (eq_of_mem_privatePrimes (image_univ_mem hd_img j) (hp i) (hij ▸ hp j)),
    fun i ↦ (mem_privatePrimes_iff.mp (hp i)).2.1, fun i j hji ↦
    (mem_privatePrimes_iff.mp (hp j)).2.2 (d i) (image_univ_mem hd_img i) (hd_inj.ne hji.symm)⟩

private lemma modEq_two_of_dvd_iff {L : ℤ} {u : ℕ} (h : (2 : ℤ) ∣ L ↔ u % 2 = 0) :
    L ≡ (u : ℤ) [ZMOD 2] := by
  rw [Int.modEq_iff_dvd, Int.dvd_iff_emod_eq_zero]
  by_cases hL : (2 : ℤ) ∣ L
  · have := h.mp hL; rw [Int.dvd_iff_emod_eq_zero] at hL; omega
  · have := h.not.mp hL; rw [Int.dvd_iff_emod_eq_zero] at hL; omega

private lemma sum_update_add {t : ℕ} (S : Finset (Fin t)) (f : Fin t → ℕ)
    {i : Fin t} (hi : i ∈ S) (v : ℕ) :
    (∑ j ∈ S, Function.update f i v j) + f i = (∑ j ∈ S, f j) + v := by
  have heq : ∑ j ∈ S.erase i, Function.update f i v j = ∑ j ∈ S.erase i, f j :=
    Finset.sum_congr rfl fun j hj ↦ Function.update_of_ne (Finset.ne_of_mem_erase hj) v f
  rw [← Finset.add_sum_erase _ (Function.update f i v) hi, ← Finset.add_sum_erase _ f hi,
    Function.update_self, heq]; omega

private lemma filter_nondiv_inside_eq_singleton {t : ℕ} {d p : Fin t → ℕ}
    (h_nondiv : ∀ i, ¬ p i ∣ d i) (h_div : ∀ i j, j ≠ i → p j ∣ d i) (j : Fin t) :
    Finset.univ.filter (fun i : Fin t ↦ ¬ p j ∣ d i) = {j} := by
  ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  exact ⟨fun hnd ↦ by_contra fun hij ↦ hnd (h_div i j (Ne.symm hij)), fun h ↦ h ▸ h_nondiv j⟩

private lemma maxDiamBound_eq_sum_inside_add_outside {n t : ℕ} {p : Fin t → ℕ}
    (hp_mem : ∀ i, p i ∈ n.primeFactors) (hp_inj : Function.Injective p) :
    maxDiamBound n = (∑ i : Fin t, primeWeight n (p i)) +
      ∑ q ∈ n.primeFactors \ Finset.univ.image p, primeWeight n q := by
  have hsub : Finset.univ.image p ⊆ n.primeFactors := fun q hq ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq; exact hp_mem i
  rw [maxDiamBound_eq_sum_primeFactors]; change (∑ q ∈ n.primeFactors, primeWeight n q) = _
  rw [← Finset.sum_sdiff hsub, add_comm, Finset.sum_image fun _ _ _ _ h ↦ hp_inj h]

private lemma sum_le_sub_card {t : ℕ} (f g : Fin t → ℕ) (S : Finset (Fin t))
    (hle : ∀ i, f i ≤ g i) (hplus : ∀ i ∈ S, f i + 1 ≤ g i) :
    (∑ i : Fin t, f i) + S.card ≤ ∑ i : Fin t, g i := by
  have h1 := add_le_add (Finset.sum_le_sum hplus)
    (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ \ S) ↦ hle i)
  have := Finset.sum_sdiff (f := f) (Finset.subset_univ S)
  have := Finset.sum_sdiff (f := g) (Finset.subset_univ S)
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at h1; omega

private lemma primeWeight_two_add_ite {n : ℕ} (h2 : 2 ∈ n.primeFactors) :
    primeWeight n 2 + (if n % 4 = 2 then 1 else 0) = 2 := by
  by_cases hn4 : n % 4 = 2
  · simp [primeWeight, padicValNat_two_eq_one_of_mod_four_eq_two hn4, hn4]
  · simp [primeWeight_two_of_ne_two h2 hn4, hn4]

private def outsideBaseM {n t : ℕ} (p : Fin t → ℕ) (B : Finset (Fin t)) (L : ℤ)
    (i : Fin t) : ℕ :=
  if p i = 2 then if (2 : ℤ) ∣ L then (if i ∈ B then 2 else if padicValNat 2 n = 1 then 0 else 2)
    else (if i ∈ B then 3 else 1)
  else if i ∈ B then 2 else if padicValNat (p i) n = 1 then (if (p i : ℤ) ∣ L then 0 else 1)
    else 2

private def outsideBaseCap {n t : ℕ} (p : Fin t → ℕ) (B : Finset (Fin t)) (i : Fin t) : ℕ :=
  primeWeight n (p i) + (if i ∈ B then 1 else 0) + (if p i = 2 ∧ n % 4 = 2 then 1 else 0)

private lemma outsideBaseM_le_and_save {n t : ℕ} {p : Fin t → ℕ}
    (hp_mem : ∀ i, p i ∈ n.primeFactors) (B : Finset (Fin t)) (L : ℤ) (i : Fin t) :
    outsideBaseM (n := n) p B L i ≤ outsideBaseCap (n := n) p B i ∧
      (((p i = 2 ∧ outsideBaseM (n := n) p B L i ≤ 1) ∨
        (p i ≠ 2 ∧ outsideBaseM (n := n) p B L i = 0)) →
          outsideBaseM (n := n) p B L i + 1 ≤ outsideBaseCap (n := n) p B i) := by
  by_cases hp2 : p i = 2
  · have h2 := primeWeight_two_add_ite (hp2 ▸ hp_mem i)
    dsimp only [outsideBaseM, outsideBaseCap]; rw [hp2]
    refine ⟨by split_ifs at h2 ⊢ <;> omega, ?_⟩
    rintro (⟨_, hm1⟩ | ⟨hne, _⟩)
    · split_ifs at h2 hm1 ⊢ <;> omega
    · exact absurd rfl hne
  · refine ⟨by dsimp only [outsideBaseM, outsideBaseCap, primeWeight]; simp [hp2]; split_ifs <;>
        omega,
      fun h ↦ ?_⟩
    rcases h with ⟨h2', _⟩ | ⟨_, hm0⟩
    · exact absurd h2' hp2
    · dsimp only [outsideBaseM, outsideBaseCap, primeWeight] at hm0 ⊢
      simp only [hp2, false_and, ↓reduceIte] at hm0 ⊢; (split_ifs at hm0 ⊢; omega)

private lemma sum_outsideBaseCap_le {n t : ℕ} {p : Fin t → ℕ}
    (hp_inj : Function.Injective p) (φ : ℕ → Fin t) (E : Finset ℕ) :
    (∑ i : Fin t, outsideBaseCap (n := n) p (E.image φ) i) ≤
      (∑ i : Fin t, primeWeight n (p i)) + (∑ q ∈ E, primeWeight n q) +
        if (∃ i, p i = 2) ∧ n % 4 = 2 then 1 else 0 := by
  have hB : (E.image φ).card ≤ ∑ q ∈ E, primeWeight n q := Finset.card_image_le.trans
    (by simpa using Finset.sum_le_sum fun q (_ : q ∈ E) ↦ one_le_primeWeight n q)
  have hp2 : (Finset.univ.filter (fun i : Fin t ↦ p i = 2 ∧ n % 4 = 2)).card ≤
      if (∃ i, p i = 2) ∧ n % 4 = 2 then 1 else 0 := by
    split_ifs with h
    · exact Finset.card_le_one.mpr fun i hi j hj ↦
        hp_inj ((Finset.mem_filter.mp hi).2.1.trans (Finset.mem_filter.mp hj).2.1.symm)
    · rw [Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun i _ ⟨hp, hn⟩ ↦
        h ⟨⟨i, hp⟩, hn⟩)]
  dsimp only [outsideBaseCap]; rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp only [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, Nat.cast_id]; omega

private lemma dist_le_of_outsideBaseM {n t : ℕ} (hn : 2 ≤ n) [NeZero n] {D : Finset ℕ}
    (hD : D ⊆ n.properDivisors) {d p : Fin t → ℕ} (hd_img : Finset.univ.image d = D)
    (h_nondiv : ∀ i, ¬ p i ∣ d i) (h_div : ∀ i j, j ≠ i → p j ∣ d i)
    (B : Finset (Fin t)) (L : ℤ) (m : Fin t → ℕ)
    (hm_p2 : ∀ i, p i = 2 → m i = outsideBaseM (n := n) p B L i)
    (hm_podd : ∀ i, p i ≠ 2 → m i = outsideBaseM (n := n) p B L i ∨ 2 ≤ m i)
    (hm_two : 2 ∈ n.primeFactors \ Finset.univ.image p →
      (2 ≤ (∑ i ∈ Finset.univ.filter (fun i : Fin t ↦ ¬ 2 ∣ d i), m i) ∧
        L ≡ ((∑ i ∈ Finset.univ.filter (fun i : Fin t ↦ ¬ 2 ∣ d i), m i : ℕ) : ℤ)
          [ZMOD 2]) ∨
      ((∑ i ∈ Finset.univ.filter (fun i : Fin t ↦ ¬ 2 ∣ d i), m i) = 1 ∧ ¬ (2 : ℤ) ∣ L))
    (hm_out : ∀ q ∈ n.primeFactors \ Finset.univ.image p, 2 < q →
      2 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin t ↦ ¬ q ∣ d i), m i) :
    (icgGraph n (D : Set ℕ)).dist 0 (L : ZMod n) ≤ ∑ i, m i := by
  refine dist_zero_le_of_multiplicity_spec hn hD hd_img m L (fun h2 ↦ ?_) fun q hq hq2 ↦ ?_
  · by_cases him : 2 ∈ Finset.univ.image p
    · obtain ⟨j, _, hj⟩ := Finset.mem_image.mp him
      rw [← hj, filter_nondiv_inside_eq_singleton h_nondiv h_div j, Finset.sum_singleton, hj,
        hm_p2 j hj]
      simp only [outsideBaseM, hj, ↓reduceIte]; split_ifs with h2L _ hv1
      exacts [Or.inl ⟨by omega, modEq_two_of_dvd_iff (by simp [h2L])⟩,
        Or.inr (Or.inr ⟨rfl, hv1, h2L⟩),
        Or.inl ⟨by omega, modEq_two_of_dvd_iff (by simp [h2L])⟩,
        Or.inl ⟨by omega, modEq_two_of_dvd_iff (by simp [h2L])⟩, Or.inr (Or.inl ⟨rfl, h2L⟩)]
    · exact (hm_two (Finset.mem_sdiff.mpr ⟨h2, him⟩)).imp id Or.inl
  · by_cases him : q ∈ Finset.univ.image p
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp him; have hne : p j ≠ 2 := by omega
      rw [filter_nondiv_inside_eq_singleton h_nondiv h_div j, Finset.sum_singleton]
      rcases hm_podd j hne with heq | hm2
      · rw [heq]; simp only [outsideBaseM, hne, ↓reduceIte]; split_ifs with _ _ _
        exacts [Or.inl (by omega), Or.inr (Or.inl ⟨rfl, ‹_›, ‹_›⟩),
          Or.inr (Or.inr ⟨rfl, ‹_›⟩), Or.inl (by omega)]
      · exact Or.inl hm2
    · exact Or.inl (hm_out q (Finset.mem_sdiff.mpr ⟨hq, him⟩) hq2)

private lemma adjustTwo_even {t : ℕ} (A₂ : Finset (Fin t)) {i₀ : Fin t} (hi₀ : i₀ ∈ A₂)
    (L : ℤ) (f : Fin t → ℕ) :
    ∃ m : Fin t → ℕ, (∀ i, f i ≤ m i) ∧ (∀ i, m i = f i ∨ 2 ≤ m i) ∧
      ((∑ i ∈ A₂, f i = 0 → ∑ i, m i ≤ (∑ i, f i) + 3 ∧ 2 ≤ m i₀) ∧
        (0 < ∑ i ∈ A₂, f i → ∑ i, m i ≤ (∑ i, f i) + 1)) ∧
      ((2 ≤ (∑ i ∈ A₂, m i) ∧ L ≡ ((∑ i ∈ A₂, m i : ℕ) : ℤ) [ZMOD 2]) ∨
        ((∑ i ∈ A₂, m i) = 1 ∧ ¬ (2 : ℤ) ∣ L)) := by
  classical
  rcases Nat.eq_zero_or_pos (∑ i ∈ A₂, f i) with hU0 | hUpos
  · have hf0 : f i₀ = 0 := (Finset.sum_eq_zero_iff.mp hU0) i₀ hi₀
    let c : ℕ := if (2 : ℤ) ∣ L then 2 else 3
    have hc : 2 ≤ c ∧ c ≤ 3 := by dsimp only [c]; split_ifs <;> omega
    have := sum_update_add Finset.univ f (Finset.mem_univ i₀) c
    have hUA := sum_update_add A₂ f hi₀ c
    rw [hf0, add_zero] at this hUA; rw [hU0, zero_add] at hUA
    refine ⟨Function.update f i₀ c, fun i ↦ by by_cases hi : i = i₀ <;> simp [hi, hf0],
      fun i ↦ if hi : i = i₀ then Or.inr (by subst i; simpa using hc.1)
        else Or.inl (Function.update_of_ne hi c f),
      ⟨fun _ ↦ ⟨by omega, by simpa using hc.1⟩, fun _ ↦ by omega⟩, Or.inl ⟨by omega, ?_⟩⟩
    rw [hUA]
    exact modEq_two_of_dvd_iff (by dsimp only [c]; by_cases hL : (2 : ℤ) ∣ L <;> simp [hL])
  · by_cases hpar : L ≡ ((∑ i ∈ A₂, f i : ℕ) : ℤ) [ZMOD 2]
    · refine ⟨f, fun _ ↦ le_rfl, fun _ ↦ Or.inl rfl, ⟨fun _ ↦ by omega, fun _ ↦ by omega⟩, ?_⟩
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hUpos) with h1 | hge2
      · exact Or.inr ⟨h1.symm, fun h2L ↦ (by decide : ¬ ((0 : ℤ) ≡ 1 [ZMOD 2]))
          ((Int.modEq_zero_iff_dvd.mpr h2L).symm.trans (by simpa [← h1] using hpar))⟩
      · exact Or.inl ⟨hge2, hpar⟩
    · obtain ⟨j, hj, _⟩ : ∃ j ∈ A₂, 0 < f j := by_contra fun hall0 ↦ by
        push Not at hall0
        have := Finset.sum_eq_zero fun i hi ↦ Nat.eq_zero_of_le_zero (hall0 i hi); omega
      have := sum_update_add Finset.univ f (Finset.mem_univ j) (f j + 1)
      have := sum_update_add A₂ f hj (f j + 1)
      refine ⟨Function.update f j (f j + 1), fun i ↦ by by_cases hi : i = j <;> simp [hi],
        fun i ↦ if hi : i = j then Or.inr (by subst i; rw [Function.update_self]; omega)
          else Or.inl (Function.update_of_ne hi _ f),
        ⟨fun _ ↦ by omega, fun _ ↦ by omega⟩, Or.inl ⟨by omega, ?_⟩⟩
      rw [show (∑ i ∈ A₂, Function.update f j (f j + 1) i) = (∑ i ∈ A₂, f i) + 1 by omega,
        Int.modEq_iff_dvd, Int.dvd_iff_emod_eq_zero]
      rw [Int.modEq_iff_dvd, Int.dvd_iff_emod_eq_zero] at hpar; omega

private lemma sum_le_of_pair_le {t : ℕ} {f g : Fin t → ℕ} {i₁ i₂ : Fin t} (hi₁₂ : i₁ ≠ i₂)
    (hpair : f i₁ + f i₂ ≤ g i₁ + g i₂) (hrest : ∀ i, i ≠ i₁ → i ≠ i₂ → f i ≤ g i) :
    ∑ i, f i ≤ ∑ i, g i := by
  have hi₂_er : i₂ ∈ Finset.univ.erase i₁ := Finset.mem_erase.mpr ⟨hi₁₂.symm, Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase _ f (Finset.mem_univ i₁), ← Finset.add_sum_erase _ f hi₂_er,
    ← Finset.add_sum_erase _ g (Finset.mem_univ i₁), ← Finset.add_sum_erase _ g hi₂_er]
  have hr : ∑ i ∈ (Finset.univ.erase i₁).erase i₂, f i ≤
      ∑ i ∈ (Finset.univ.erase i₁).erase i₂, g i := Finset.sum_le_sum fun i hi ↦
    hrest i (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)) (Finset.ne_of_mem_erase hi)
  omega

private lemma bump_pair_sum_ge2 {t : ℕ} {p : Fin t → ℕ} (hp_inj : Function.Injective p)
    {m₀ g : Fin t → ℕ} (hle_cap : ∀ i, m₀ i ≤ g i)
    (hsave : ∀ i, ((p i = 2 ∧ m₀ i ≤ 1) ∨ (p i ≠ 2 ∧ m₀ i = 0)) → m₀ i + 1 ≤ g i)
    {i₁ i₂ : Fin t} (hi₁₂ : i₁ ≠ i₂) :
    ∃ f : Fin t → ℕ, (∀ i, m₀ i ≤ f i) ∧ (∀ i, p i = 2 → f i = m₀ i) ∧
      (∀ i, p i ≠ 2 → f i = m₀ i ∨ 2 ≤ f i) ∧ 2 ≤ f i₁ + f i₂ ∧
      f i₁ + f i₂ ≤ g i₁ + g i₂ ∧ (∀ i, i ≠ i₁ → i ≠ i₂ → f i = m₀ i) := by
  by_cases h12 : 2 ≤ m₀ i₁ + m₀ i₂
  · exact ⟨m₀, fun _ ↦ le_rfl, fun _ _ ↦ rfl, fun _ _ ↦ Or.inl rfl, h12,
      add_le_add (hle_cap i₁) (hle_cap i₂), fun _ _ _ ↦ rfl⟩
  · obtain ⟨a, b, hab_eq, hpa, _, hb_save⟩ : ∃ a b : Fin t,
        (a = i₁ ∧ b = i₂ ∨ a = i₂ ∧ b = i₁) ∧ p a ≠ 2 ∧ m₀ a ≤ 1 ∧
          ((p b = 2 ∧ m₀ b ≤ 1) ∨ (p b ≠ 2 ∧ m₀ b = 0)) := by
      by_cases h1 : p i₁ = 2
      · exact ⟨i₂, i₁, Or.inr ⟨rfl, rfl⟩, fun h ↦ hi₁₂ (hp_inj (h1.trans h.symm)),
          by omega, Or.inl ⟨h1, by omega⟩⟩
      · by_cases h2 : p i₂ = 2
        · exact ⟨i₁, i₂, Or.inl ⟨rfl, rfl⟩, h1, by omega, Or.inl ⟨h2, by omega⟩⟩
        · exact if h3 : m₀ i₁ = 0 then ⟨i₂, i₁, Or.inr ⟨rfl, rfl⟩, h2, by omega, Or.inr ⟨h1, h3⟩⟩
          else ⟨i₁, i₂, Or.inl ⟨rfl, rfl⟩, h1, by omega, Or.inr ⟨h2, by omega⟩⟩
    have hgb := hsave b hb_save; have hga_le := hle_cap a
    have hga1 : 1 ≤ g a := if h0 : m₀ a = 0 then by have := hsave a (Or.inr ⟨hpa, h0⟩); omega
      else by omega
    let f := Function.update m₀ a 2
    refine ⟨f, fun i ↦ if hi : i = a then by subst i; simp [f]; omega else by simp [f, hi],
      fun i hpi ↦ Function.update_of_ne (fun h : i = a ↦ hpa (h ▸ hpi)) 2 m₀,
      fun i _ ↦ if hi : i = a then Or.inr (by subst i; simp [f]) else Or.inl (by simp [f, hi]),
      ?_, ?_, fun i hi1 hi2 ↦ Function.update_of_ne
        (by rcases hab_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto) 2 m₀⟩ <;>
      · rcases hab_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          simp only [f, Function.update_self, Function.update_of_ne hi₁₂,
            Function.update_of_ne hi₁₂.symm] <;> omega

/-- When `D` admits private primes yet some prime factor of `n` is not private to any `d ∈ D`,
every vertex `l : ZMod n` satisfies `(icgGraph n D).dist 0 l + 1 ≤ maxDiamBound n + (if n % 4 = 2
then 1 else 0)`. -/
theorem dist_add_one_le_of_not_all_private {n : ℕ} (hn : 2 ≤ n) [NeZero n]
    {D : Finset ℕ} (hD : D ⊆ n.properDivisors) (hconn : (icgGraph n (D : Set ℕ)).Connected)
    (hpriv : ∀ x ∈ D, (privatePrimes n D x).Nonempty)
    (hnot_all : ¬ ∀ q ∈ n.primeFactors, ∃ x ∈ D, q ∈ privatePrimes n D x) (l : ZMod n) :
    (icgGraph n (D : Set ℕ)).dist 0 l + 1 ≤ maxDiamBound n + if n % 4 = 2 then 1 else 0 := by
  classical
  push Not at hnot_all; obtain ⟨q_star, hqs_pf, hqs_np⟩ := hnot_all
  obtain ⟨d, p, hd_img, hp_mem, hp_inj, h_nondiv, h_div⟩ :=
    exists_private_selectors_of_sub_rank hpriv
  have hd_mem := image_univ_mem hd_img
  have hp_priv := selector_mem_privatePrimes hd_img hp_mem h_nondiv h_div
  obtain ⟨i_def, _⟩ := exists_not_dvd_of_connected hn hD hconn hd_img hqs_pf
  choose φ hφ using (fun q : ℕ ↦ if hq : q ∈ n.primeFactors then
      let ⟨i, hi⟩ := exists_not_dvd_of_connected hn hD hconn hd_img hq; ⟨i, fun _ ↦ hi⟩
    else ⟨i_def, fun h' ↦ absurd h' hq⟩ : ∀ q, ∃ i : Fin D.card, q ∈ n.primeFactors → ¬ q ∣ d i)
  let i₁ := φ q_star; have hi₁ : ¬ q_star ∣ d i₁ := hφ q_star hqs_pf
  obtain ⟨i₂, hi₁₂, hi₂⟩ : ∃ i₂ : Fin D.card, i₁ ≠ i₂ ∧ ¬ q_star ∣ d i₂ := by
    have hm := hqs_np (d i₁) (hd_mem i₁); rw [mem_privatePrimes_iff] at hm; push Not at hm
    obtain ⟨d₂, hd₂, hne, hnd₂⟩ := hm hqs_pf hi₁
    obtain ⟨j, rfl⟩ := mem_of_image_univ hd_img hd₂; exact ⟨j, fun h ↦ hne (h ▸ rfl), hnd₂⟩
  let Q := n.primeFactors \ Finset.univ.image p
  have hqs_Q : q_star ∈ Q := Finset.mem_sdiff.mpr ⟨hqs_pf, fun hm ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hm; exact hqs_np _ (hd_mem i) (hp_priv i)⟩
  have hmax := maxDiamBound_eq_sum_inside_add_outside hp_mem hp_inj
  let L : ℤ := (l.val : ℤ); rw [← ZMod.natCast_zmod_val l, ← Int.cast_natCast l.val]
  let A₂ := Finset.univ.filter (fun i : Fin D.card ↦ ¬ 2 ∣ d i)
  have hp_ge2 : ∀ m : Fin D.card → ℕ, 2 ≤ m i₁ + m i₂ →
      2 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin D.card ↦ ¬ q_star ∣ d i), m i := fun m hm ↦ by
    have hsub : ({i₁, i₂} : Finset (Fin D.card)) ⊆
        Finset.univ.filter (fun i : Fin D.card ↦ ¬ q_star ∣ d i) := Finset.insert_subset_iff.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ i₁, hi₁⟩,
        Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ i₂, hi₂⟩)⟩
    have hle := Finset.sum_le_sum_of_subset (f := m) hsub; rw [Finset.sum_pair hi₁₂] at hle; omega
  have hf_ge2 : ∀ (m : Fin D.card → ℕ) (q : ℕ), q ∈ Q → 2 ≤ m (φ q) →
      2 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin D.card ↦ ¬ q ∣ d i), m i := fun m q hq hm ↦
    hm.trans (Finset.single_le_sum (f := m) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hφ q (Finset.mem_sdiff.mp hq).1⟩))
  have hmB : ∀ B L i, i ∈ B → 2 ≤ outsideBaseM (n := n) p B L i := fun _ _ _ _ ↦ by
    dsimp only [outsideBaseM]; split_ifs <;> omega
  by_cases h2Q : 2 ∈ Q
  · have hQ2 := (Finset.add_sum_erase Q (primeWeight n) h2Q).symm
    have hw2 := primeWeight_two_add_ite (Finset.mem_sdiff.mp h2Q).1
    have hp_ne2 : ∀ i, p i ≠ 2 := fun i hp ↦ (Finset.mem_sdiff.mp h2Q).2
      (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hp⟩)
    let E := (Q.erase 2).erase q_star; let B := E.image φ
    have hcap := sum_outsideBaseCap_le (n := n) hp_inj φ E
    simp only [hp_ne2, exists_false, false_and, ↓reduceIte, add_zero] at hcap
    let m₀ := outsideBaseM (n := n) p B L; let g := outsideBaseCap (n := n) p B
    have hle : ∀ i, m₀ i ≤ g i := fun i ↦ (outsideBaseM_le_and_save hp_mem B L i).1
    have hs0 : ∀ i, m₀ i = 0 → m₀ i + 1 ≤ g i := fun i h0 ↦
      (outsideBaseM_le_and_save hp_mem B L i).2 (Or.inr ⟨hp_ne2 i, h0⟩)
    by_cases hqq2 : q_star = 2
    · subst hqq2; have hE : E = Q.erase 2 := Finset.erase_idem
      have hi₁_A₂ : i₁ ∈ A₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₁⟩
      obtain ⟨m, hm_ge, hm_or, hsm, hm_two⟩ := adjustTwo_even A₂ hi₁_A₂ L m₀
      have hm_sum : (∑ i, m i) + 1 ≤ maxDiamBound n + if n % 4 = 2 then 1 else 0 := by
        have hcap' : ∑ i, g i ≤
            (∑ i, primeWeight n (p i)) + ∑ q ∈ Q.erase 2, primeWeight n q := by
          simpa [g, B, hE] using hcap
        dsimp only [Q] at hQ2; rw [hmax, hQ2]
        rcases Nat.eq_zero_or_pos (∑ i ∈ A₂, m₀ i) with hU0 | hUp
        · have h2 := sum_le_sub_card m₀ g {i₁, i₂} hle fun _ hi ↦ (Finset.mem_insert.mp hi).elim
            (fun h ↦ h ▸ hs0 i₁ ((Finset.sum_eq_zero_iff.mp hU0) i₁ hi₁_A₂)) fun h ↦
              (Finset.mem_singleton.mp h) ▸ hs0 i₂ ((Finset.sum_eq_zero_iff.mp hU0) i₂
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₂⟩))
          rw [Finset.card_pair hi₁₂] at h2; have := (hsm.1 hU0).1; dsimp only [m₀, Q] at *; omega
        · have : ∑ i, m₀ i ≤ ∑ i, g i := Finset.sum_le_sum fun i _ ↦ hle i
          have := hsm.2 hUp; dsimp only [m₀, Q] at *; omega
      have hdist := dist_le_of_outsideBaseM hn hD hd_img h_nondiv h_div B L m
        (fun i hp ↦ absurd hp (hp_ne2 i)) (fun i _ ↦ hm_or i) (fun _ ↦ hm_two) fun q hq _ ↦
          hf_ge2 m q hq ((hmB B L _ (Finset.mem_image_of_mem φ
            (hE.symm ▸ Finset.mem_erase.mpr ⟨by omega, hq⟩))).trans (hm_ge (φ q)))
      dsimp only [L] at hdist hm_sum ⊢; omega
    · have hi₀_A₂ : φ 2 ∈ A₂ := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hφ 2 (Finset.mem_sdiff.mp h2Q).1⟩
      have hQs : (∑ q ∈ Q, primeWeight n q) =
          primeWeight n 2 + (primeWeight n q_star + ∑ q ∈ E, primeWeight n q) := by
        rw [← Finset.add_sum_erase Q (primeWeight n) h2Q, ← Finset.add_sum_erase (Q.erase 2)
          (primeWeight n) (Finset.mem_erase.mpr ⟨hqq2, hqs_Q⟩)]
      obtain ⟨m, hm_ge, hm_or, hm12, hm_sum, hm_two⟩ :
          ∃ m : Fin D.card → ℕ, (∀ i, m₀ i ≤ m i) ∧ (∀ i, m i = m₀ i ∨ 2 ≤ m i) ∧
            2 ≤ m i₁ + m i₂ ∧ (∑ i, m i) ≤ (∑ i, g i) + 2 ∧
            ((2 ≤ (∑ i ∈ A₂, m i) ∧ L ≡ ((∑ i ∈ A₂, m i : ℕ) : ℤ) [ZMOD 2]) ∨
              ((∑ i ∈ A₂, m i) = 1 ∧ ¬ (2 : ℤ) ∣ L)) := by
        by_cases hcase : (∑ i ∈ A₂, m₀ i) = 0 ∧ (i₁ ∈ A₂ ∨ i₂ ∈ A₂)
        · obtain ⟨c, hcA, hce⟩ : ∃ c ∈ A₂, c = i₁ ∨ c = i₂ :=
            hcase.2.elim (fun h ↦ ⟨i₁, h, Or.inl rfl⟩) (fun h ↦ ⟨i₂, h, Or.inr rfl⟩)
          have h1 := sum_le_sub_card m₀ g {c} hle fun _ h ↦
            (Finset.mem_singleton.mp h) ▸ hs0 c ((Finset.sum_eq_zero_iff.mp hcase.1) c hcA)
          rw [Finset.card_singleton] at h1
          obtain ⟨m, hm_ge, hm_or, hsm, hm_two⟩ := adjustTwo_even A₂ hcA L m₀
          obtain ⟨_, hmc2⟩ := hsm.1 hcase.1
          exact ⟨m, hm_ge, hm_or, by rcases hce with rfl | rfl <;> omega, by omega, hm_two⟩
        · obtain ⟨f, hf_ge, _, hf_o, hf12, hfp, hfr⟩ := bump_pair_sum_ge2 hp_inj hle
            (fun i ↦ (outsideBaseM_le_and_save hp_mem B L i).2) hi₁₂
          have hf_sum : ∑ i, f i ≤ ∑ i, g i :=
            sum_le_of_pair_le hi₁₂ hfp fun i hi1 hi2 ↦ (hfr i hi1 hi2) ▸ hle i
          obtain ⟨m, hm_ge, hm_or, hsm, hm_two⟩ := adjustTwo_even A₂ hi₀_A₂ L f
          have hm12 : 2 ≤ m i₁ + m i₂ := by have := hm_ge i₁; have := hm_ge i₂; omega
          have hm_sum : ∑ i, m i ≤ ∑ i, g i + 2 := by
            rcases Nat.eq_zero_or_pos (∑ i ∈ A₂, m₀ i) with hU0 | hUp
            · have hi₁A : i₁ ∉ A₂ := fun h ↦ hcase ⟨hU0, Or.inl h⟩
              have hi₂A : i₂ ∉ A₂ := fun h ↦ hcase ⟨hU0, Or.inr h⟩
              have hφ1 : φ 2 ≠ i₁ := fun h ↦ hi₁A (h ▸ hi₀_A₂)
              have hφ2 : φ 2 ≠ i₂ := fun h ↦ hi₂A (h ▸ hi₀_A₂)
              have hUf0 : ∑ i ∈ A₂, f i = 0 := (Finset.sum_congr rfl fun i hi ↦
                hfr i (fun h ↦ hi₁A (h ▸ hi)) (fun h ↦ hi₂A (h ▸ hi))).trans hU0
              have hsφ : f (φ 2) + 1 ≤ g (φ 2) := by
                rw [hfr (φ 2) hφ1 hφ2]; exact hs0 _ ((Finset.sum_eq_zero_iff.mp hU0) _ hi₀_A₂)
              have hle1 : (∑ i, Function.update f (φ 2) (f (φ 2) + 1) i) ≤ ∑ i, g i :=
                sum_le_of_pair_le hi₁₂ (by simpa [Function.update_of_ne, hφ1.symm, hφ2.symm]
                  using hfp) fun i hi1 hi2 ↦
                  if h : i = φ 2 then by subst i; simpa using hsφ
                  else by simp [Function.update_of_ne h, hfr i hi1 hi2, hle i]
              have := sum_update_add Finset.univ f (Finset.mem_univ (φ 2)) (f (φ 2) + 1)
              have := (hsm.1 hUf0).1; omega
            · have := hsm.2 (lt_of_lt_of_le hUp (Finset.sum_le_sum fun i _ ↦ hf_ge i)); omega
          refine ⟨m, fun i ↦ (hf_ge i).trans (hm_ge i), fun i ↦ ?_, hm12, hm_sum, hm_two⟩
          rcases hm_or i with hmf | hm2
          · exact (hf_o i (hp_ne2 i)).elim (fun h ↦ Or.inl (hmf.trans h))
              fun h ↦ Or.inr (h.trans (hmf ▸ le_rfl))
          · exact Or.inr hm2
      have := one_le_primeWeight n q_star
      have hdist := dist_le_of_outsideBaseM hn hD hd_img h_nondiv h_div B L m
        (fun i hp ↦ absurd hp (hp_ne2 i)) (fun i _ ↦ hm_or i) (fun _ ↦ hm_two) fun q hq _ ↦
        if hqqs : q = q_star then hqqs ▸ hp_ge2 m hm12
        else hf_ge2 m q hq ((hmB B L _ (Finset.mem_image_of_mem φ
          (Finset.mem_erase.mpr ⟨hqqs, Finset.mem_erase.mpr ⟨by omega, hq⟩⟩))).trans
          (hm_ge (φ q)))
      rw [hmax, hQs]; dsimp only [B, E, L, g] at hcap hm_sum hdist ⊢; omega
  · have hq_ne2 : q_star ≠ 2 := fun h ↦ h2Q (h ▸ hqs_Q)
    let E := Q.erase q_star; let B := E.image φ; let m₀ := outsideBaseM (n := n) p B L
    let g := outsideBaseCap (n := n) p B
    have hQs := (Finset.add_sum_erase Q (primeWeight n) hqs_Q).symm
    have hw_star := one_le_primeWeight n q_star
    have hcap := sum_outsideBaseCap_le (n := n) hp_inj φ E
    have hle : ∀ i, m₀ i ≤ g i := fun i ↦ (outsideBaseM_le_and_save hp_mem B L i).1
    obtain ⟨m, _, hm2, hmo, hm12, hmp, hmr⟩ := bump_pair_sum_ge2 hp_inj hle
      (fun i ↦ (outsideBaseM_le_and_save hp_mem B L i).2) hi₁₂
    have hm_sum : ∑ i, m i ≤ ∑ i, g i :=
      sum_le_of_pair_le hi₁₂ hmp fun i hi1 hi2 ↦ (hmr i hi1 hi2) ▸ hle i
    have hdist := dist_le_of_outsideBaseM hn hD hd_img h_nondiv h_div B L m hm2 hmo
      (fun h2' ↦ absurd h2' h2Q) fun q hq _ ↦ if hqqs : q = q_star then hqqs ▸ hp_ge2 m hm12
      else hf_ge2 m q hq (by
        have hφB : φ q ∈ B := Finset.mem_image_of_mem φ (Finset.mem_erase.mpr ⟨hqqs, hq⟩)
        by_cases hp2 : p (φ q) = 2
        · rw [hm2 (φ q) hp2]; exact hmB B L _ hφB
        · exact (hmo (φ q) hp2).elim (fun heq ↦ heq ▸ hmB B L _ hφB) id)
    rw [hmax, hQs]; dsimp only [B, E, L, g] at hcap hm_sum hdist ⊢
    by_cases hn4 : n % 4 = 2 <;>
      simp only [hn4, and_true, and_false, ↓reduceIte] at hcap ⊢ <;>
      (try split_ifs at hcap) <;> omega

end Papers.arxiv_2307_09081
