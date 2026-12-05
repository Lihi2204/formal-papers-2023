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

public import Papers.arxiv_2307_09081.SubRankModLower

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Papers.arxiv_2307_09081.SubRankModUpper

/-!
# Sub-Rank Extremal Characterizations for `r(n)` and `r(n) + 1`

This module completes parts `(i)` and `(ii)` of Theorem 3.8 of Milan Bašić,
Aleksandar Ilić, and Aleksandar Stamenković, *Maximal diameter of integral circulant graphs*
(`arXiv:2307.09081v1`, `arXiv:2307.09081`), giving necessary and sufficient conditions for
`(icgGraph n D).diam = maxDiamBound n + 1` when `n % 4 = 2` and
`(icgGraph n D).diam = maxDiamBound n` when `n % 4 ≠ 2`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2307_09081.diam_icgGraph_eq_maxDiamBound_add_one_iff_of_sub_rank`: exact
  diameter equality characterization when `n % 4 = 2` and `D.card < n.primeFactors.card`.
* `Papers.arxiv_2307_09081.diam_icgGraph_eq_maxDiamBound_iff_of_sub_rank`: exact diameter
  equality characterization when `n % 4 ≠ 2` and `D.card < n.primeFactors.card`.

## Source correspondence

* `elsarticle-template-1-num.tex`, Section 3, Theorem 3.8
  (`\label{thm:t<k}`, parts `(i)` and `(ii)`, lines 1077–1157).

## Formalization Notes

See `README.md#formalization-notes` for the boundary precision analysis of Theorem 3.8 `(i)`
(`n % 4 ≠ 2`) and `(iii)`–`(iv)`.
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

private lemma exists_ne_of_two_le_card {S : Finset ℕ} (h : 2 ≤ S.card) (a : ℕ) :
    ∃ b ∈ S, b ≠ a :=
  let ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  if hxa : x = a then ⟨y, hy, hxa ▸ hxy.symm⟩ else ⟨x, hx, hxa⟩

private lemma eq_pair_and_val_one_of_sum_primeWeight_le_two {n : ℕ} {S : Finset ℕ} {a b : ℕ}
    (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) (hsum : (∑ r ∈ S, primeWeight n r) ≤ 2) :
    S = {a, b} ∧ padicValNat a n = 1 ∧ padicValNat b n = 1 := by
  have hsub : ({a, b} : Finset ℕ) ⊆ S := Finset.insert_subset_iff.mpr ⟨ha, by simpa⟩
  have hsp := (Finset.sum_le_sum_of_subset (f := primeWeight n) hsub).trans hsum
  rw [Finset.sum_pair hab] at hsp
  have hval : padicValNat a n = 1 ∧ padicValNat b n = 1 := by
    dsimp only [primeWeight] at hsp; split_ifs at hsp <;> omega
  refine ⟨Finset.eq_of_subset_of_card_le (fun r hr ↦ by_contra fun hr_not ↦ ?_)
    (Finset.card_le_card hsub), hval⟩
  have h3 := (Finset.sum_le_sum_of_subset (f := primeWeight n)
    (Finset.insert_subset hr hsub)).trans hsum
  rw [Finset.sum_insert hr_not, Finset.sum_pair hab] at h3
  have := one_le_primeWeight n r; dsimp only [primeWeight] at h3; split_ifs at h3 <;> omega

private lemma eq_singleton_of_sum_primeWeight_le_two {n : ℕ} {S : Finset ℕ} {a : ℕ}
    (ha : a ∈ S) (hα : padicValNat a n ≠ 1) (hsum : (∑ r ∈ S, primeWeight n r) ≤ 2) :
    S = {a} := by
  refine Finset.eq_of_subset_of_card_le (fun r hr ↦ by_contra fun hr_ne ↦ ?_)
    (Finset.card_le_card (Finset.singleton_subset_iff.mpr ha))
  have hle := (Finset.sum_le_sum_of_subset (f := primeWeight n)
    (Finset.insert_subset hr (Finset.singleton_subset_iff.mpr ha))).trans hsum
  rw [Finset.sum_pair (Finset.mem_singleton.not.mp hr_ne)] at hle
  have := one_le_primeWeight n r; have : primeWeight n a = 2 := by simp [primeWeight, hα]
  omega

private def fiberTarget (n : ℕ) (D : Finset ℕ) (d : ℕ) : ℕ :=
  (∑ q ∈ privatePrimes n D d, primeWeight n q) +
    if n % 4 = 2 ∧ 2 ∈ privatePrimes n D d then 1 else 0

private lemma sum_fiberTarget_of_partition {n : ℕ} {D : Finset ℕ}
    (hpart : ∀ q ∈ n.primeFactors, ∃ d ∈ D, q ∈ privatePrimes n D d) :
    (∑ d ∈ D, fiberTarget n D d) = maxDiamBound n + if n % 4 = 2 then 1 else 0 := by
  classical
  have hwt : (∑ d ∈ D, ∑ q ∈ privatePrimes n D d, primeWeight n q) = maxDiamBound n := by
    rw [maxDiamBound_eq_sum_primeFactors, ← show D.biUnion (privatePrimes n D) = n.primeFactors by
      ext q; simp only [Finset.mem_biUnion]
      exact ⟨fun ⟨_, _, hq⟩ ↦ (mem_privatePrimes_iff.mp hq).1, hpart q⟩]
    exact (Finset.sum_biUnion fun _ _ _ hd₂ hne ↦ disjoint_privatePrimes_of_ne n hd₂ hne).symm
  have hbon : (∑ d ∈ D, if n % 4 = 2 ∧ 2 ∈ privatePrimes n D d then 1 else 0) =
      if n % 4 = 2 then 1 else 0 := by
    by_cases hn4 : n % 4 = 2
    · obtain ⟨d₂, hd₂, h2⟩ := hpart 2
        (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, Nat.dvd_of_mod_eq_zero (by omega), by omega⟩)
      rw [Finset.sum_eq_single d₂ (fun _ _ hne ↦ ite_eq_right_iff.mpr fun h ↦
        absurd (eq_of_mem_privatePrimes hd₂ h.2 h2) hne) (fun h ↦ absurd hd₂ h)]
      simp [hn4, h2]
    · simp [hn4]
  change (∑ d ∈ D, ((∑ q ∈ privatePrimes n D d, primeWeight n q) + _)) = _
  rw [Finset.sum_add_distrib, hwt, hbon]

private lemma not_dvd_div_of_dvd_not_sq {q x : ℕ} (hdvd : q ∣ x) (hnsq : ¬ q ^ 2 ∣ x) :
    ¬ q ∣ x / q := fun ⟨c, hc⟩ ↦ hnsq ⟨c, by
  have h := (Nat.mul_div_cancel' hdvd).symm; rw [hc] at h; rw [h]; ring⟩

private lemma modEq_two_of_dvd_iff {L : ℤ} {u : ℕ} (h : (2 : ℤ) ∣ L ↔ u % 2 = 0) :
    L ≡ (u : ℤ) [ZMOD 2] := by
  rw [Int.modEq_iff_dvd, Int.dvd_iff_emod_eq_zero]
  by_cases hL : (2 : ℤ) ∣ L
  · have := h.mp hL; rw [Int.dvd_iff_emod_eq_zero] at hL; omega
  · have := h.not.mp hL; rw [Int.dvd_iff_emod_eq_zero] at hL; omega

private lemma exists_local_mul_scaled {n t q : ℕ} (hq : q ∈ n.primeFactors)
    (d m : Fin t → ℕ) (L' : ℤ) (hdiv_pos : ∀ i, 0 < m i → q ∣ d i)
    (hsol : ∃ z : (i : Fin t) → Fin (m i) → ℤ, (∀ i s, ¬ (q : ℤ) ∣ z i s) ∧
      (∑ i : Fin t, ∑ s : Fin (m i), ((d i / q : ℕ) : ℤ) * z i s) ≡
        L' [ZMOD (q ^ (padicValNat q n - 1) : ℤ)]) :
    ∃ z : (i : Fin t) → Fin (m i) → ℤ, (∀ i s, ¬ (q : ℤ) ∣ z i s) ∧
      (∑ i : Fin t, ∑ s : Fin (m i), (d i : ℤ) * z i s) ≡
        (q : ℤ) * L' [ZMOD (q ^ padicValNat q n : ℤ)] := by
  obtain ⟨z, hz_nd, hz_mod⟩ := hsol; have hα := padicValNat_pos_of_pf hq
  refine ⟨z, hz_nd, ?_⟩
  rw [show (q ^ padicValNat q n : ℤ) = (q : ℤ) * (q ^ (padicValNat q n - 1) : ℤ) by
      rw [← pow_succ', Nat.sub_add_cancel hα],
    show (∑ i : Fin t, ∑ s : Fin (m i), (d i : ℤ) * z i s) =
      (q : ℤ) * ∑ i : Fin t, ∑ s : Fin (m i), ((d i / q : ℕ) : ℤ) * z i s from by
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
      rw [show (d i : ℤ) = (q : ℤ) * ((d i / q : ℕ) : ℤ) by
        exact_mod_cast (Nat.mul_div_cancel' (hdiv_pos i (Nat.zero_lt_of_lt s.isLt))).symm,
        mul_assoc],
    Int.modEq_iff_dvd, ← mul_sub]
  exact mul_dvd_mul_left (q : ℤ) (Int.modEq_iff_dvd.mp hz_mod)

private lemma sum_update_add {t : ℕ} (S : Finset (Fin t)) (f : Fin t → ℕ)
    {i : Fin t} (hi : i ∈ S) (v : ℕ) :
    (∑ j ∈ S, Function.update f i v j) + f i = (∑ j ∈ S, f j) + v := by
  have heq : ∑ j ∈ S.erase i, Function.update f i v j = ∑ j ∈ S.erase i, f j :=
    Finset.sum_congr rfl fun j hj ↦ Function.update_of_ne (Finset.ne_of_mem_erase hj) v f
  rw [← Finset.add_sum_erase _ (Function.update f i v) hi, ← Finset.add_sum_erase _ f hi,
    Function.update_self, heq]; omega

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

private def partBaseMult (n : ℕ) (D : Finset ℕ) (d : ℕ) (L : ℤ) : ℕ :=
  let P := privatePrimes n D d; let W := ∑ q ∈ P, primeWeight n q
  if 2 ∈ P then
    if P.card = 1 then
      if n % 4 = 2 then (if (2 : ℤ) ∣ L then 0 else 1) else (if (2 : ℤ) ∣ L then 2 else 1)
    else if (2 : ℤ) ∣ L then 2 else 3
  else if P.card = 1 then
    if W = 1 then (if (∏ q ∈ P, (q : ℤ)) ∣ L then 0 else 1)
    else (if (∏ q ∈ P, (q : ℤ)) ∣ L then 2 else 1)
  else 2

private lemma sum_fiberTarget_fin {n t : ℕ} {D : Finset ℕ} {d : Fin t → ℕ}
    (hd_img : Finset.univ.image d = D) (hd_inj : Function.Injective d)
    (hpart : ∀ q ∈ n.primeFactors, ∃ x ∈ D, q ∈ privatePrimes n D x) :
    (∑ i, fiberTarget n D (d i)) = maxDiamBound n + if n % 4 = 2 then 1 else 0 := by
  rw [← Finset.sum_image (f := fun x ↦ fiberTarget n D x) fun _ _ _ _ h ↦ hd_inj h, hd_img]
  exact sum_fiberTarget_of_partition hpart

private lemma fiberTarget_eq_two_of_two_mem_card_one {n : ℕ} {D : Finset ℕ} {d : ℕ}
    (h2 : 2 ∈ privatePrimes n D d) (hcard : (privatePrimes n D d).card = 1) :
    fiberTarget n D d = 2 := by
  obtain ⟨q, hq_eq⟩ := Finset.card_eq_one.mp hcard
  obtain rfl : q = 2 := (Finset.mem_singleton.mp (hq_eq ▸ h2)).symm
  have h2w := primeWeight_two_add_ite (mem_privatePrimes_iff.mp h2).1
  dsimp only [fiberTarget]; rw [hq_eq, Finset.sum_singleton]; simp [h2w]

private lemma three_le_fiberTarget_of_two_mem {n : ℕ} {D : Finset ℕ} {d : ℕ}
    (h2 : 2 ∈ privatePrimes n D d) (hcard : (privatePrimes n D d).card ≠ 1) :
    3 ≤ fiberTarget n D d := by
  have := Finset.card_pos.mpr ⟨2, h2⟩
  obtain ⟨q₂, hq₂, hne⟩ := exists_ne_of_two_le_card (S := privatePrimes n D d) (by omega) 2
  have hle := Finset.sum_le_sum_of_subset (f := primeWeight n)
    (Finset.insert_subset h2 (Finset.singleton_subset_iff.mpr hq₂))
  rw [Finset.sum_pair hne.symm] at hle; have := one_le_primeWeight n q₂
  dsimp only [fiberTarget]; by_cases hn4 : n % 4 = 2
  · have := one_le_primeWeight n 2; simp [hn4, h2]; omega
  · have := primeWeight_two_of_ne_two (mem_privatePrimes_iff.mp h2).1 hn4; simp [hn4]; omega

private lemma one_le_fiberTarget {n : ℕ} {D : Finset ℕ}
    (hpriv : ∀ d ∈ D, (privatePrimes n D d).Nonempty) {d : ℕ} (hd : d ∈ D) :
    1 ≤ fiberTarget n D d := by
  obtain ⟨r, hr⟩ := hpriv d hd; have := one_le_primeWeight n r
  have := Finset.single_le_sum (f := primeWeight n) (fun _ _ ↦ Nat.zero_le _) hr
  dsimp only [fiberTarget]; omega

private lemma partBaseMult_le_fiberTarget {n : ℕ} {D : Finset ℕ}
    (hpriv : ∀ d ∈ D, (privatePrimes n D d).Nonempty) {d : ℕ} (hd : d ∈ D) (L : ℤ) :
    partBaseMult n D d L ≤ fiberTarget n D d := by
  classical
  set P := privatePrimes n D d with hP_def
  by_cases h2 : 2 ∈ P
  · by_cases hcard1 : P.card = 1
    · rw [fiberTarget_eq_two_of_two_mem_card_one h2 hcard1]
      dsimp only [partBaseMult]; rw [← hP_def]; simp only [h2, hcard1, ↓reduceIte]
      split_ifs <;> omega
    · have := three_le_fiberTarget_of_two_mem h2 hcard1
      dsimp only [partBaseMult]; rw [← hP_def]; simp only [h2, hcard1, ↓reduceIte]
      split_ifs <;> omega
  · dsimp only [partBaseMult, fiberTarget]; rw [← hP_def]
    simp only [h2, and_false, ↓reduceIte, add_zero]
    by_cases hcard1 : P.card = 1
    · obtain ⟨q, hq_eq⟩ := Finset.card_eq_one.mp hcard1
      simp only [hcard1, ↓reduceIte]; rw [hq_eq, Finset.sum_singleton]
      have : primeWeight n q ≠ 1 → primeWeight n q = 2 := fun hne ↦ by
        dsimp only [primeWeight] at hne ⊢; split_ifs at hne ⊢ <;> omega
      split_ifs <;> omega
    · obtain ⟨q₀, hq₀⟩ := hpriv d hd
      have hpos : 0 < P.card := Finset.card_pos.mpr ⟨q₀, hP_def.symm ▸ hq₀⟩
      have hle := Finset.sum_le_sum fun q (_ : q ∈ P) ↦ one_le_primeWeight n q
      simp only [Finset.sum_const, smul_eq_mul, mul_one, hcard1, ↓reduceIte] at hle ⊢; omega

private lemma exists_local_mul_single_slot {t q β : ℕ} (hq : q.Prime) (hβ : 0 < β)
    (d m : Fin t → ℕ) (L : ℤ) (i : Fin t) (hmi : m i = 1) (hndvd : ¬ q ∣ d i)
    (hdiv : ∀ j, j ≠ i → q ∣ d j) (hqL : ¬ (q : ℤ) ∣ L) :
    ∃ z : (i : Fin t) → Fin (m i) → ℤ, (∀ j s, ¬ (q : ℤ) ∣ z j s) ∧
      (∑ j : Fin t, ∑ s : Fin (m j), (d j : ℤ) * z j s) ≡ L [ZMOD (q ^ β : ℤ)] := by
  have hgcd : Int.gcd (d i : ℤ) (q ^ β : ℤ) = 1 := by
    rw [← Int.natCast_pow]; exact ((hq.coprime_iff_not_dvd.mpr hndvd).symm.pow_right β).gcd_eq_one
  let R : ℤ := ∑ j ∈ Finset.univ.erase i, ∑ _s : Fin (m j), (d j : ℤ)
  have hqR : (q : ℤ) ∣ R := Finset.dvd_sum fun j hj ↦ Finset.dvd_sum fun _ _ ↦
    Int.ofNat_dvd.mpr (hdiv j (Finset.ne_of_mem_erase hj))
  let w : ℤ := Int.gcdA (d i : ℤ) (q ^ β : ℤ) * (L - R)
  have hdw : (d i : ℤ) * w ≡ L - R [ZMOD (q ^ β : ℤ)] := by
    have hdb : (d i : ℤ) * Int.gcdA (d i : ℤ) (q ^ β : ℤ) ≡ 1 [ZMOD (q ^ β : ℤ)] :=
      Int.modEq_iff_dvd.mpr ⟨Int.gcdB (d i : ℤ) (q ^ β : ℤ), by
        have hab := Int.gcd_eq_gcd_ab (d i : ℤ) (q ^ β : ℤ)
        rw [hgcd, Nat.cast_one] at hab; rw [hab]; ring⟩
    dsimp only [w]; rw [← mul_assoc]; simpa using hdb.mul_right (L - R)
  have hqw : ¬ (q : ℤ) ∣ w := fun hdvd ↦ hqL (by
    have hadd := dvd_add (Int.modEq_iff_dvd.mp (hdw.of_dvd (dvd_pow_self (q : ℤ) hβ.ne')))
      (dvd_mul_of_dvd_right hdvd (d i : ℤ))
    rw [sub_add_cancel] at hadd; simpa using dvd_add hadd hqR)
  refine ⟨fun j _ ↦ if j = i then w else 1, fun j _ ↦ by
    dsimp only; split_ifs; exacts [hqw, fun h ↦ hq.not_dvd_one (Int.ofNat_dvd.mp h)], ?_⟩
  have her : (∑ j ∈ Finset.univ.erase i, ∑ _s : Fin (m j), (d j : ℤ) * (if j = i then w else 1)) =
      R := Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun _ _ ↦ by
    simp [Finset.ne_of_mem_erase hj]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), show (∑ _s : Fin (m i),
    (d i : ℤ) * (if i = i then w else 1)) = (d i : ℤ) * w by
      revert hmi; generalize m i = k; rintro rfl; simp, her]
  exact (hdw.add_right R).trans (by rw [sub_add_cancel])

private lemma part_prime_local_sol {n t : ℕ} {D : Finset ℕ} {d : Fin t → ℕ}
    (hd_img : Finset.univ.image d = D) (hd_inj : Function.Injective d)
    (hpart : ∀ q ∈ n.primeFactors, ∃ x ∈ D, q ∈ privatePrimes n D x)
    (m : Fin t → ℕ) (L : ℤ) {q : ℕ}
    (hm_valid : ∀ i : Fin t, q ∈ privatePrimes n D (d i) →
      m i = partBaseMult n D (d i) L ∨ (2 ∉ privatePrimes n D (d i) ∧ 2 ≤ m i) ∨
        (2 ∈ privatePrimes n D (d i) ∧ m i = if (2 : ℤ) ∣ L then 2 else 3))
    (hq : q ∈ n.primeFactors) :
    ∃ z : (i : Fin t) → Fin (m i) → ℤ, (∀ i s, ¬ (q : ℤ) ∣ z i s) ∧
      (∑ i : Fin t, ∑ s : Fin (m i), (d i : ℤ) * z i s) ≡ L [ZMOD (q ^ padicValNat q n : ℤ)] := by
  classical
  have hd_mem := image_univ_mem hd_img
  obtain ⟨x, hx_D, hqx⟩ := hpart q hq; obtain ⟨i, rfl⟩ := mem_of_image_univ hd_img hx_D
  have hndvd : ¬ q ∣ d i := (mem_privatePrimes_iff.mp hqx).2.1
  have hdiv : ∀ j, j ≠ i → q ∣ d j := fun j hji ↦
    (mem_privatePrimes_iff.mp hqx).2.2 (d j) (hd_mem j) (hd_inj.ne hji)
  have hsum_filt : (∑ j ∈ Finset.univ.filter (fun j : Fin t ↦ ¬ q ∣ d j), m j) = m i := by
    rw [show Finset.univ.filter (fun j : Fin t ↦ ¬ q ∣ d j) = {i} by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun hnd ↦ by_contra fun hji ↦ hnd (hdiv j hji), fun h ↦ h ▸ hndvd⟩,
      Finset.sum_singleton]
  have hpr := Nat.prime_of_mem_primeFactors hq
  rcases eq_or_lt_of_le hpr.two_le with rfl | hq2
  · refine exists_local_mul_of_two_parity d m L ?_; rw [hsum_filt]
    rcases hm_valid i hqx with hbase | ⟨h2_not, _⟩ | ⟨_, h23⟩
    · rw [hbase]; dsimp only [partBaseMult]; simp only [hqx, ↓reduceIte]
      by_cases hc1 : (privatePrimes n D (d i)).card = 1
      · by_cases h2L : (2 : ℤ) ∣ L
        · by_cases hn4 : n % 4 = 2
          · exact Or.inr (Or.inr
              ⟨by simp [hc1, hn4, h2L], padicValNat_two_eq_one_of_mod_four_eq_two hn4, h2L⟩)
          · exact Or.inl ⟨by simp [hc1, hn4, h2L], modEq_two_of_dvd_iff (by simp [hc1, hn4, h2L])⟩
        · exact Or.inr (Or.inl ⟨by simp [hc1, h2L], h2L⟩)
      · refine Or.inl ⟨by simp [hc1]; split_ifs <;> omega, modEq_two_of_dvd_iff ?_⟩
        by_cases h2L : (2 : ℤ) ∣ L <;> simp [hc1, h2L]
    · exact absurd hqx h2_not
    · rw [h23]; refine Or.inl ⟨by split_ifs <;> omega, modEq_two_of_dvd_iff ?_⟩
      by_cases h2L : (2 : ℤ) ∣ L <;> simp [h2L]
  · by_cases h2_in : 2 ∈ privatePrimes n D (d i)
    · refine exists_local_mul_of_odd_prime_two_le hpr hq2 d m L ?_; rw [hsum_filt]
      rcases hm_valid i hqx with hbase | ⟨h2_not, _⟩ | ⟨_, h23⟩
      · have hne1 : (privatePrimes n D (d i)).card ≠ 1 :=
          (Finset.one_lt_card.mpr ⟨2, h2_in, q, hqx, hq2.ne⟩).ne'
        rw [hbase]; dsimp only [partBaseMult]; simp only [h2_in, hne1, ↓reduceIte]
        split_ifs <;> omega
      · exact absurd h2_in h2_not
      · rw [h23]; split_ifs <;> omega
    · rcases hm_valid i hqx with hbase | ⟨_, hm2⟩ | ⟨h2_abs, _⟩
      · by_cases hc1 : (privatePrimes n D (d i)).card = 1
        · obtain ⟨q', hq'_eq⟩ := Finset.card_eq_one.mp hc1
          obtain rfl : q = q' := Finset.mem_singleton.mp (hq'_eq ▸ hqx)
          have hm_eq : m i = if primeWeight n q = 1 then (if (q : ℤ) ∣ L then 0 else 1)
              else (if (q : ℤ) ∣ L then 2 else 1) := by
            rw [hbase]; dsimp only [partBaseMult]; simp only [h2_in, hc1, ↓reduceIte]
            rw [hq'_eq, Finset.prod_singleton, Finset.sum_singleton]
          by_cases hqL : (q : ℤ) ∣ L
          · by_cases hw1 : primeWeight n q = 1
            · have hα1 : padicValNat q n = 1 := by
                dsimp only [primeWeight] at hw1; split_ifs at hw1 with h <;> omega
              refine ⟨fun _ _ ↦ 1, fun _ _ h ↦ hpr.not_dvd_one (Int.ofNat_dvd.mp h), ?_⟩
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hα1, pow_one,
                show (∑ _s : Fin (m i), (d i : ℤ) * 1) = 0 by
                  have : m i = 0 := by simp [hm_eq, hw1, hqL]
                  revert this; generalize m i = k; rintro rfl; simp, zero_add, Int.modEq_iff_dvd]
              exact dvd_sub hqL (Finset.dvd_sum fun j hj ↦ Finset.dvd_sum fun _ _ ↦
                dvd_mul_of_dvd_left (Int.ofNat_dvd.mpr (hdiv j (Finset.ne_of_mem_erase hj))) 1)
            · refine exists_local_mul_of_odd_prime_two_le hpr hq2 d m L ?_
              rw [hsum_filt, hm_eq]; simp [hw1, hqL]
          · exact exists_local_mul_single_slot hpr (padicValNat_pos_of_pf hq) d m L i
              (by rw [hm_eq]; split_ifs <;> rfl) hndvd hdiv hqL
        · refine exists_local_mul_of_odd_prime_two_le hpr hq2 d m L ?_
          rw [hsum_filt, hbase]; dsimp only [partBaseMult]; simp [h2_in, hc1]
      · refine exists_local_mul_of_odd_prime_two_le hpr hq2 d m L ?_; rwa [hsum_filt]
      · exact absurd h2_abs h2_in

private lemma dist_add_one_le_of_partBaseMult_lt {n : ℕ} (hn : 2 ≤ n) [NeZero n]
    {D : Finset ℕ} (hD : D ⊆ n.properDivisors)
    (hpriv : ∀ d ∈ D, (privatePrimes n D d).Nonempty)
    (hpart : ∀ q ∈ n.primeFactors, ∃ d ∈ D, q ∈ privatePrimes n D d)
    (l : ZMod n) {d₀ : ℕ} (hd₀ : d₀ ∈ D)
    (hlt : partBaseMult n D d₀ (l.val : ℤ) < fiberTarget n D d₀) :
    (icgGraph n (D : Set ℕ)).dist 0 l + 1 ≤ maxDiamBound n + if n % 4 = 2 then 1 else 0 := by
  classical
  obtain ⟨d, hd_img, hd_inj⟩ := exists_fin_enum D; have hd_mem := image_univ_mem hd_img
  obtain ⟨i₀, hd_i₀⟩ := mem_of_image_univ hd_img hd₀
  let L : ℤ := (l.val : ℤ); let m : Fin D.card → ℕ := fun i ↦ partBaseMult n D (d i) L
  have hsum_lt := sum_le_sub_card m (fun i ↦ fiberTarget n D (d i)) {i₀}
    (fun i ↦ partBaseMult_le_fiberTarget hpriv (hd_mem i) L) fun _ h ↦
    (Finset.mem_singleton.mp h) ▸ (by dsimp only [m, L]; rw [hd_i₀]; exact Nat.succ_le_of_lt hlt)
  rw [Finset.card_singleton] at hsum_lt; have := sum_fiberTarget_fin hd_img hd_inj hpart
  rw [← ZMod.natCast_zmod_val l, ← Int.cast_natCast l.val]
  have hdist := dist_zero_le_sum_of_forall_primeFactors hn hD hd_img m L
    fun q hq ↦ part_prime_local_sol hd_img hd_inj hpart m L (fun _ _ ↦ Or.inl rfl) hq
  dsimp only [L] at hdist; omega

private lemma dist_add_one_le_of_double_override {n t : ℕ} (hn : 2 ≤ n) [NeZero n]
    {D : Finset ℕ} (hD : D ⊆ n.properDivisors)
    (hpriv : ∀ x ∈ D, (privatePrimes n D x).Nonempty)
    (hpart : ∀ q ∈ n.primeFactors, ∃ x ∈ D, q ∈ privatePrimes n D x)
    {d : Fin t → ℕ} (hd_img : Finset.univ.image d = D) (hd_inj : Function.Injective d)
    (l : ZMod n) {i₀ i₁ : Fin t} (hi₁₀ : i₁ ≠ i₀) (c₁ q_bad : ℕ) (L' : ℤ)
    (hL_eq : (l.val : ℤ) = (q_bad : ℤ) * L') (hpriv_d₀ : privatePrimes n D (d i₀) = {q_bad})
    (hc₁_le : c₁ + 1 ≤ fiberTarget n D (d i₀) + fiberTarget n D (d i₁))
    (hc₁_valid : c₁ = partBaseMult n D (d i₁) (l.val : ℤ) ∨
      (2 ∉ privatePrimes n D (d i₁) ∧ 2 ≤ c₁) ∨
      (2 ∈ privatePrimes n D (d i₁) ∧ c₁ = if (2 : ℤ) ∣ (l.val : ℤ) then 2 else 3))
    (hlocal_scaled : q_bad ∈ n.primeFactors →
      let m := Function.update (Function.update (fun i ↦ partBaseMult n D (d i) (l.val : ℤ))
        i₀ 0) i₁ c₁
      ∃ z : (i : Fin t) → Fin (m i) → ℤ, (∀ i s, ¬ (q_bad : ℤ) ∣ z i s) ∧
        (∑ i : Fin t, ∑ s : Fin (m i), ((d i / q_bad : ℕ) : ℤ) * z i s) ≡
          L' [ZMOD (q_bad ^ (padicValNat q_bad n - 1) : ℤ)]) :
    (icgGraph n (D : Set ℕ)).dist 0 l + 1 ≤ maxDiamBound n + if n % 4 = 2 then 1 else 0 := by
  classical
  have hd_mem := image_univ_mem hd_img; let L : ℤ := (l.val : ℤ)
  let m := Function.update (Function.update (fun i ↦ partBaseMult n D (d i) L) i₀ 0) i₁ c₁
  let ft : Fin t → ℕ := fun i ↦ fiberTarget n D (d i)
  let ft₁ := Function.update ft i₀ 0; let ft₂ := Function.update ft₁ i₁ c₁
  have hm_le_ft₂ : ∑ i, m i ≤ ∑ i, ft₂ i := Finset.sum_le_sum fun i _ ↦
    if h1 : i = i₁ then by subst i; simp [m, ft₂]
    else if h0 : i = i₀ then by subst i; simp [m, ft₂, ft₁, h1]
    else by
      dsimp only [m, ft₂, ft₁, ft]; simp only [Function.update_of_ne h1, Function.update_of_ne h0]
      exact partBaseMult_le_fiberTarget hpriv (hd_mem i) L
  have := sum_update_add Finset.univ ft (Finset.mem_univ i₀) 0
  have := sum_update_add Finset.univ ft₁ (Finset.mem_univ i₁) c₁
  have : ft₁ i₁ = ft i₁ := Function.update_of_ne hi₁₀ 0 ft
  have := sum_fiberTarget_fin hd_img hd_inj hpart
  rw [← ZMod.natCast_zmod_val l, ← Int.cast_natCast l.val]
  have hdist := dist_zero_le_sum_of_forall_primeFactors hn hD hd_img m L fun q hq ↦ ?_
  · dsimp only [ft₂, ft₁, ft, L] at *; omega
  · by_cases hqq : q = q_bad
    · subst q; have hq_d₀ : q_bad ∈ privatePrimes n D (d i₀) :=
        hpriv_d₀ ▸ Finset.mem_singleton_self q_bad
      change ∃ z : (i : Fin t) → Fin (m i) → ℤ, (∀ i s, ¬ (q_bad : ℤ) ∣ z i s) ∧
        (∑ i, ∑ s, (d i : ℤ) * z i s) ≡ L [ZMOD (q_bad ^ padicValNat q_bad n : ℤ)]
      dsimp only [L]; rw [hL_eq]
      refine exists_local_mul_scaled hq d m L' (fun i hmi ↦ ?_) (hlocal_scaled hq)
      have hii₀ : i ≠ i₀ := fun heq ↦ by subst i; simp [m, hi₁₀.symm] at hmi
      exact (mem_privatePrimes_iff.mp hq_d₀).2.2 (d i) (hd_mem i) (hd_inj.ne hii₀)
    · refine part_prime_local_sol hd_img hd_inj hpart m L (fun i hqi ↦ ?_) hq
      if hii₁ : i = i₁ then subst i; rw [show m i₁ = c₁ by simp [m]]; exact hc₁_valid
      else if hii₀ : i = i₀ then
        subst i; exact absurd (Finset.mem_singleton.mp (hpriv_d₀ ▸ hqi)) hqq
      else exact Or.inl (by simp [m, hii₁, hii₀])

private lemma dist_add_one_le_of_odd_sq_fail {n : ℕ} (hn : 2 ≤ n) [NeZero n]
    {D : Finset ℕ} (hD : D ⊆ n.properDivisors)
    (hpriv : ∀ d ∈ D, (privatePrimes n D d).Nonempty)
    (hpart : ∀ q ∈ n.primeFactors, ∃ d ∈ D, q ∈ privatePrimes n D d)
    (hcap_two : ∀ d ∈ D, 2 ∈ privatePrimes n D d →
      ∀ q ∈ privatePrimes n D d, q ≠ 2 → padicValNat q n = 1)
    (hcap_odd : ∀ d ∈ D, 2 ∉ privatePrimes n D d →
      (∑ q ∈ privatePrimes n D d, primeWeight n q) ≤ 2)
    {q₀ d₁ : ℕ} (hq₀_pf : q₀ ∈ n.primeFactors) (hq₀_ne2 : q₀ ≠ 2)
    (hα₀ : 1 < padicValNat q₀ n) (hd₁ : d₁ ∈ D) (hq₀_d₁ : q₀ ∣ d₁) (hnsq : ¬ q₀ ^ 2 ∣ d₁)
    (l : ZMod n) :
    (icgGraph n (D : Set ℕ)).dist 0 l + 1 ≤ maxDiamBound n + if n % 4 = 2 then 1 else 0 := by
  classical
  obtain ⟨d₀, hd₀, hq₀_priv⟩ := hpart q₀ hq₀_pf
  have h2_not_d₀ : 2 ∉ privatePrimes n D d₀ := fun h2 ↦ by
    have := hcap_two d₀ hd₀ h2 q₀ hq₀_priv hq₀_ne2; omega
  have hpriv_d₀ := eq_singleton_of_sum_primeWeight_le_two hq₀_priv
    (by omega) (hcap_odd d₀ hd₀ h2_not_d₀)
  have hft_d₀ : fiberTarget n D d₀ = 2 := by
    dsimp only [fiberTarget]; rw [hpriv_d₀, Finset.sum_singleton]
    simp [primeWeight, hq₀_ne2.symm, show padicValNat q₀ n ≠ 1 by omega]
  let L : ℤ := (l.val : ℤ)
  by_cases hq₀L : (q₀ : ℤ) ∣ L
  · obtain ⟨L', hL'⟩ := hq₀L; obtain ⟨d, hd_img, hd_inj⟩ := exists_fin_enum D
    obtain ⟨i₀, hd_i₀⟩ := mem_of_image_univ hd_img hd₀
    obtain ⟨i₁, hd_i₁⟩ := mem_of_image_univ hd_img hd₁
    have hi₁₀ : i₁ ≠ i₀ := fun h ↦ (mem_privatePrimes_iff.mp hq₀_priv).2.1
      (hd_i₀ ▸ (h ▸ hd_i₁).symm ▸ hq₀_d₁)
    let c₁ : ℕ := if 2 ∈ privatePrimes n D d₁ then (if (2 : ℤ) ∣ L then 2 else 3) else 2
    have hft1 := one_le_fiberTarget hpriv hd₁
    have hc₁_le : c₁ + 1 ≤ fiberTarget n D (d i₀) + fiberTarget n D (d i₁) := by
      rw [hd_i₀, hd_i₁, hft_d₀]; dsimp only [c₁]
      by_cases h2_d₁ : 2 ∈ privatePrimes n D d₁
      · have hft2 : 2 ≤ fiberTarget n D d₁ := if hc1 : (privatePrimes n D d₁).card = 1 then
          (fiberTarget_eq_two_of_two_mem_card_one h2_d₁ hc1).ge
          else by have := three_le_fiberTarget_of_two_mem h2_d₁ hc1; omega
        simp only [h2_d₁, ↓reduceIte]; split_ifs <;> omega
      · simp only [h2_d₁, ↓reduceIte]; omega
    refine dist_add_one_le_of_double_override hn hD hpriv hpart hd_img hd_inj l hi₁₀ c₁ q₀ L' hL'
      (by rwa [hd_i₀]) hc₁_le ?_ fun hq ↦ ?_
    · rw [hd_i₁]; dsimp only [c₁]; by_cases h2_d₁ : 2 ∈ privatePrimes n D d₁
      exacts [Or.inr (Or.inr ⟨h2_d₁, by simp [h2_d₁, L]⟩),
        Or.inr (Or.inl ⟨h2_d₁, by simp [h2_d₁]⟩)]
    · have hpr := Nat.prime_of_mem_primeFactors hq
      have hc₁_ge2 : 2 ≤ c₁ := by dsimp only [c₁]; split_ifs <;> omega
      refine exists_local_mul_of_odd_prime_two_le hpr (by have := hpr.two_le; omega)
        (fun i ↦ d i / q₀) _ L' ?_
      exact (show 2 ≤ Function.update (Function.update
          (fun i ↦ partBaseMult n D (d i) (l.val : ℤ)) i₀ 0) i₁ c₁ i₁ by simp [hc₁_ge2]).trans
        (Finset.single_le_sum (f := Function.update (Function.update
            (fun i ↦ partBaseMult n D (d i) (l.val : ℤ)) i₀ 0) i₁ c₁) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ i₁,
            not_dvd_div_of_dvd_not_sq (hd_i₁ ▸ hq₀_d₁) (hd_i₁ ▸ hnsq)⟩))
  · refine dist_add_one_le_of_partBaseMult_lt hn hD hpriv hpart l hd₀ ?_
    have hq₀L' : ¬ (q₀ : ℤ) ∣ l.cast := by simpa [L] using hq₀L
    dsimp only [partBaseMult]; simp only [h2_not_d₀, ↓reduceIte]
    rw [hpriv_d₀, Finset.card_singleton, Finset.prod_singleton, Finset.sum_singleton]
    simp [primeWeight, show padicValNat q₀ n ≠ 1 by omega, hq₀L', hft_d₀]

private lemma dist_add_one_le_of_four_dvd_fail {n : ℕ} (hn : 2 ≤ n) [NeZero n]
    (hn4 : n % 4 ≠ 2) {D : Finset ℕ} (hD : D ⊆ n.properDivisors)
    (hpriv : ∀ d ∈ D, (privatePrimes n D d).Nonempty)
    (hpart : ∀ q ∈ n.primeFactors, ∃ d ∈ D, q ∈ privatePrimes n D d) {d₀ d₁ : ℕ} (hd₀ : d₀ ∈ D)
    (h2_priv : 2 ∈ privatePrimes n D d₀) (hcard1 : (privatePrimes n D d₀).card = 1)
    (hd₁ : d₁ ∈ D) (hd₁_ne : d₁ ≠ d₀) (hnot4 : ¬ 4 ∣ d₁) (l : ZMod n) :
    (icgGraph n (D : Set ℕ)).dist 0 l + 1 ≤ maxDiamBound n + if n % 4 = 2 then 1 else 0 := by
  classical
  have hft_d₀ := fiberTarget_eq_two_of_two_mem_card_one h2_priv hcard1; let L : ℤ := (l.val : ℤ)
  by_cases h2L : (2 : ℤ) ∣ L
  · by_cases hm1_0 : partBaseMult n D d₁ L = 0
    · refine dist_add_one_le_of_partBaseMult_lt hn hD hpriv hpart l hd₁ ?_
      have := one_le_fiberTarget hpriv hd₁; change partBaseMult n D d₁ L < _; omega
    · obtain ⟨L', hL'⟩ := h2L; obtain ⟨d, hd_img, hd_inj⟩ := exists_fin_enum D
      obtain ⟨i₀, hd_i₀⟩ := mem_of_image_univ hd_img hd₀
      obtain ⟨i₁, hd_i₁⟩ := mem_of_image_univ hd_img hd₁
      have hi₁₀ : i₁ ≠ i₀ := fun h ↦ hd₁_ne (hd_i₁.symm.trans (h ▸ hd_i₀))
      have h2_d₁ : 2 ∣ d₁ := (mem_privatePrimes_iff.mp h2_priv).2.2 d₁ hd₁ hd₁_ne
      have h2_not_d₁ : 2 ∉ privatePrimes n D d₁ := fun h ↦ (mem_privatePrimes_iff.mp h).2.1 h2_d₁
      let m₀ : Fin D.card → ℕ := fun i ↦ partBaseMult n D (d i) L
      have hm₀_pos : 1 ≤ m₀ i₁ := Nat.pos_of_ne_zero (by dsimp only [m₀]; rwa [hd_i₁])
      let A' := Finset.univ.filter (fun i : Fin D.card ↦ ¬ 2 ∣ (d i / 2))
      have hi₁_A' : i₁ ∈ A' := Finset.mem_filter.mpr ⟨Finset.mem_univ i₁, by
        rw [hd_i₁]; exact not_dvd_div_of_dvd_not_sq h2_d₁ (by simpa [sq] using hnot4)⟩
      let m_mid := Function.update m₀ i₀ 0; let R' : ℕ := ∑ i ∈ A'.erase i₁, m_mid i
      let c₁ : ℕ := if (2 : ℤ) ∣ L' - (R' : ℤ) then 2 else if m₀ i₁ = 1 then 1 else 3
      have hft_le : m₀ i₁ ≤ fiberTarget n D d₁ := by
        dsimp only [m₀]; rw [hd_i₁]; exact partBaseMult_le_fiberTarget hpriv hd₁ L
      have hc₁_le : c₁ + 1 ≤ fiberTarget n D (d i₀) + fiberTarget n D (d i₁) := by
        rw [hd_i₀, hd_i₁, hft_d₀]; dsimp only [c₁]; split_ifs <;> omega
      obtain ⟨q', hq'⟩ := Finset.card_eq_one.mp hcard1
      have hpriv_d₀ : privatePrimes n D d₀ = {2} :=
        (Finset.mem_singleton.mp (hq' ▸ h2_priv)) ▸ hq'
      refine dist_add_one_le_of_double_override hn hD hpriv hpart hd_img hd_inj l hi₁₀ c₁ 2 L'
        (by exact_mod_cast hL') (by rwa [hd_i₀]) hc₁_le ?_ fun _ ↦ ?_
      · rw [hd_i₁]; by_cases hc1_eq : c₁ = 1
        · have hm1 : m₀ i₁ = 1 := by
            by_contra hne; dsimp only [c₁] at hc1_eq; split_ifs at hc1_eq <;> omega
          exact Or.inl (hc1_eq.trans
            (by dsimp only [m₀] at hm1; rw [hd_i₁] at hm1; exact hm1.symm))
        · exact Or.inr (Or.inl ⟨h2_not_d₁,
            by dsimp only [c₁] at hc1_eq ⊢; split_ifs at hc1_eq ⊢ <;> omega⟩)
      · refine exists_local_mul_of_two_parity (fun i ↦ d i / 2) _ L' ?_
        let m := Function.update (Function.update (fun i ↦ partBaseMult n D (d i) (l.val : ℤ))
          i₀ 0) i₁ c₁
        have hU' : (∑ i ∈ A', m i) = c₁ + R' := by
          rw [← Finset.add_sum_erase A' m hi₁_A', show m i₁ = c₁ by simp [m]]
          congr 1; exact Finset.sum_congr rfl fun i hi ↦
            show Function.update (Function.update m₀ i₀ 0) i₁ c₁ i = m_mid i from
              Function.update_of_ne (Finset.ne_of_mem_erase hi) c₁ m_mid
        have hmod : L' ≡ ((c₁ + R' : ℕ) : ℤ) [ZMOD 2] := by
          rw [Int.modEq_iff_dvd, Int.dvd_iff_emod_eq_zero]; dsimp only [c₁]
          by_cases hpar : (2 : ℤ) ∣ L' - (R' : ℤ) <;> simp only [hpar, ↓reduceIte]
          · rw [Int.dvd_iff_emod_eq_zero] at hpar; omega
          · rw [Int.dvd_iff_emod_eq_zero] at hpar; split_ifs <;> omega
        have hpos : 1 ≤ c₁ + R' := by dsimp only [c₁]; split_ifs <;> omega
        change (2 ≤ (∑ i ∈ A', m i) ∧ L' ≡ ((∑ i ∈ A', m i : ℕ) : ℤ) [ZMOD 2]) ∨
          ((∑ i ∈ A', m i) = 1 ∧ ¬ (2 : ℤ) ∣ L') ∨ _; rw [hU']
        rcases eq_or_lt_of_le hpos with h1 | h2
        · exact Or.inr (Or.inl ⟨h1.symm, fun hL'2 ↦ (by decide : ¬ ((0 : ℤ) ≡ 1 [ZMOD 2]))
            ((Int.modEq_zero_iff_dvd.mpr hL'2).symm.trans (by simpa [← h1] using hmod))⟩)
        · exact Or.inl ⟨h2, hmod⟩
  · refine dist_add_one_le_of_partBaseMult_lt hn hD hpriv hpart l hd₀ ?_
    dsimp only [partBaseMult]; simp only [h2_priv, hcard1, hn4, ↓reduceIte, hft_d₀]
    split_ifs <;> omega

private lemma eq_of_not_forall_dist_add_one_le {n : ℕ} [NeZero n] {D : Finset ℕ}
    (hconn : (icgGraph n (D : Set ℕ)).Connected) {B : ℕ}
    (hlt : ∀ l : ZMod n, (icgGraph n (D : Set ℕ)).dist 0 l + 1 ≤ B) :
    (icgGraph n (D : Set ℕ)).diam ≠ B := fun heq ↦ by
  have h1 : 1 ≤ B := by have := hlt 0; omega
  have := (diam_icgGraph_le_iff_forall_dist_zero_le hconn (B - 1)).mpr fun l ↦ by
    have := hlt l; omega
  omega

/-- Theorem 3.8 `(ii)`: when `n % 4 = 2` and `D.card < n.primeFactors.card`,
a connected private-prime divisor system `D ⊆ n.properDivisors` attains `(icgGraph n D).diam =
maxDiamBound n + 1` if and only if `SubRankModFourTwoExtremalCond n D` holds. -/
theorem diam_icgGraph_eq_maxDiamBound_add_one_iff_of_sub_rank {n : ℕ} (hn : 2 ≤ n) [NeZero n]
    (hn4 : n % 4 = 2) {D : Finset ℕ} (hD : D ⊆ n.properDivisors)
    (hconn : (icgGraph n (D : Set ℕ)).Connected)
    (hpriv : ∀ d ∈ D, (privatePrimes n D d).Nonempty) (_ht : D.card < n.primeFactors.card) :
    (icgGraph n (D : Set ℕ)).diam = maxDiamBound n + 1 ↔ SubRankModFourTwoExtremalCond n D := by
  classical
  obtain ⟨d, p, hd_img, hp_mem, hp_inj, h_nondiv, h_div⟩ :=
    exists_private_selectors_of_sub_rank hpriv
  have hle_ub := diam_icgGraph_le_maxDiamBound_add_one_of_sub_rank hn hn4 hD hconn
    hd_img hp_mem hp_inj h_nondiv h_div
  refine ⟨fun hdiam ↦ by_contra fun hnot ↦
      eq_of_not_forall_dist_add_one_le hconn (fun l ↦ ?_) hdiam,
    fun hcond ↦ le_antisymm hle_ub
      (diam_ge_of_subRankModFourTwoExtremalCond hn hn4 hconn hpriv hcond)⟩
  rw [subRankModFourTwoExtremalCond_iff] at hnot
  by_cases hc1 : ∀ q ∈ n.primeFactors, ∃ d ∈ D, q ∈ privatePrimes n D d
  · by_cases hc3 : ∀ d ∈ D,
        (2 ∈ privatePrimes n D d →
          (privatePrimes n D d).card = 2 ∧ ∀ q ∈ privatePrimes n D d, padicValNat q n = 1) ∧
        (2 ∉ privatePrimes n D d →
          (∑ q ∈ privatePrimes n D d, if padicValNat q n = 1 then 1 else 2) ≤ 2)
    · have hnot2 : ¬ ∀ q ∈ n.primeFactors,
          1 < padicValNat q n → ∀ d ∈ D, q ∣ d → q ^ 2 ∣ d := fun hc2 ↦ hnot ⟨hc1, hc2, hc3⟩
      push Not at hnot2; obtain ⟨q₀, hq₀_pf, hα₀, d₁, hd₁, hq₀_d₁, hnsq⟩ := hnot2
      have hq₀_ne2 : q₀ ≠ 2 := fun h ↦ by
        subst h; have := padicValNat_two_eq_one_of_mod_four_eq_two hn4; omega
      simpa [hn4] using dist_add_one_le_of_odd_sq_fail hn hD hpriv hc1
        (fun d hd h2 q hq _ ↦ ((hc3 d hd).1 h2).2 q hq)
        (fun d hd h2 ↦ (hc3 d hd).2 h2) hq₀_pf hq₀_ne2 hα₀ hd₁ hq₀_d₁ hnsq l
    · obtain ⟨d₀, hd₀, hbad⟩ : ∃ d₀ ∈ D, ¬ ((2 ∈ privatePrimes n D d₀ →
            (privatePrimes n D d₀).card = 2 ∧ ∀ q ∈ privatePrimes n D d₀, padicValNat q n = 1) ∧
          (2 ∉ privatePrimes n D d₀ →
            (∑ q ∈ privatePrimes n D d₀, if padicValNat q n = 1 then 1 else 2) ≤ 2)) :=
        by_contra fun hall ↦ hc3 fun d₀ hd₀ ↦ by_contra fun hb ↦ hall ⟨d₀, hd₀, hb⟩
      suffices hlt_base : partBaseMult n D d₀ (l.val : ℤ) < fiberTarget n D d₀ by
        simpa [hn4] using dist_add_one_le_of_partBaseMult_lt hn hD hpriv hc1 l hd₀ hlt_base
      set P := privatePrimes n D d₀ with hP_def
      by_cases h2 : 2 ∈ P
      · by_cases hcard1 : P.card = 1
        · rw [fiberTarget_eq_two_of_two_mem_card_one h2 hcard1]
          dsimp only [partBaseMult]; rw [← hP_def]; simp only [h2, hcard1, hn4, ↓reduceIte]
          split_ifs <;> omega
        · by_contra hge
          have hsum2 : (∑ q ∈ P, primeWeight n q) ≤ 2 := by
            dsimp only [partBaseMult, fiberTarget] at hge; rw [← hP_def] at hge
            simp only [h2, hcard1, hn4, and_true, ↓reduceIte] at hge; split_ifs at hge <;> omega
          have := Finset.card_pos.mpr ⟨2, h2⟩
          have hcard_le : P.card ≤ ∑ q ∈ P, primeWeight n q := by
            simpa using Finset.sum_le_sum fun q (_ : q ∈ P) ↦ one_le_primeWeight n q
          refine hbad ⟨fun _ ↦ ⟨by omega, fun q hq ↦ by_contra fun hne1 ↦ ?_⟩,
            fun h ↦ absurd h2 h⟩
          have hq_ne2 : q ≠ 2 := fun h ↦ by
            subst h; have := padicValNat_two_eq_one_of_mod_four_eq_two hn4; omega
          exact hne1 (eq_pair_and_val_one_of_sum_primeWeight_le_two h2 hq hq_ne2.symm hsum2).2.2
      · have hnot_le : ¬ ((∑ q ∈ P, primeWeight n q) ≤ 2) := fun hle ↦
          hbad ⟨fun h ↦ absurd h h2, fun _ ↦ hle⟩
        dsimp only [partBaseMult, fiberTarget]; rw [← hP_def]
        simp only [h2, and_false, ↓reduceIte, add_zero]; split_ifs <;> omega
  · simpa [hn4] using dist_add_one_le_of_not_all_private hn hD hconn hpriv hc1 l

/-- Theorem 3.8 `(i)`: when `n % 4 ≠ 2` and `D.card < n.primeFactors.card`,
a connected private-prime divisor system `D ⊆ n.properDivisors` attains `(icgGraph n D).diam =
maxDiamBound n` if and only if `SubRankNonModFourTwoExtremalCond n D` holds. -/
theorem diam_icgGraph_eq_maxDiamBound_iff_of_sub_rank {n : ℕ} (hn : 2 ≤ n) [NeZero n]
    (hn4 : n % 4 ≠ 2) {D : Finset ℕ} (hD : D ⊆ n.properDivisors)
    (hconn : (icgGraph n (D : Set ℕ)).Connected)
    (hpriv : ∀ d ∈ D, (privatePrimes n D d).Nonempty) (_ht : D.card < n.primeFactors.card) :
    (icgGraph n (D : Set ℕ)).diam = maxDiamBound n ↔ SubRankNonModFourTwoExtremalCond n D := by
  classical
  obtain ⟨d, p, hd_img, hp_mem, hp_inj, h_nondiv, h_div⟩ :=
    exists_private_selectors_of_sub_rank hpriv
  have hle_ub := diam_icgGraph_le_maxDiamBound_of_sub_rank hn hn4 hD hconn
    hd_img hp_mem hp_inj h_nondiv h_div
  refine ⟨fun hdiam ↦ by_contra fun hnot ↦
      eq_of_not_forall_dist_add_one_le hconn (fun l ↦ ?_) hdiam,
    fun hcond ↦ le_antisymm hle_ub
      (diam_ge_of_subRankNonModFourTwoExtremalCond hn hn4 hconn hpriv hcond)⟩
  rw [subRankNonModFourTwoExtremalCond_iff] at hnot
  by_cases hc1 : ∀ q ∈ n.primeFactors, ∃ d ∈ D, q ∈ privatePrimes n D d
  · by_cases hc4 : ∀ d ∈ D,
        (∑ q ∈ privatePrimes n D d, if padicValNat q n = 1 then 1 else 2) ≤
          if 2 ∈ privatePrimes n D d then 3 else 2
    · by_cases hc2 : ∀ q ∈ n.primeFactors,
          q ≠ 2 → 1 < padicValNat q n → ∀ d ∈ D, q ∣ d → q ^ 2 ∣ d
      · have hnot3 : ¬ (2 ∈ n.primeFactors → ∀ d₂ ∈ D, 2 ∈ privatePrimes n D d₂ →
            (privatePrimes n D d₂).card = 1 → ∀ d ∈ D, d ≠ d₂ → 4 ∣ d) :=
          fun hc3 ↦ hnot ⟨hc1, hc2, hc3, hc4⟩
        push Not at hnot3
        obtain ⟨_, d₀, hd₀, h2_priv, hcard1, d₁, hd₁, hd₁_ne, hnot4⟩ := hnot3
        simpa [hn4] using dist_add_one_le_of_four_dvd_fail hn hn4 hD hpriv hc1
          hd₀ h2_priv hcard1 hd₁ hd₁_ne hnot4 l
      · push Not at hc2; obtain ⟨q₀, hq₀_pf, hq₀_ne2, hα₀, d₁, hd₁, hq₀_d₁, hnsq⟩ := hc2
        have hcap_two : ∀ d ∈ D, 2 ∈ privatePrimes n D d →
            ∀ q ∈ privatePrimes n D d, q ≠ 2 → padicValNat q n = 1 := fun d hd h2 q hq hne ↦ by
          have hw2 := primeWeight_two_of_ne_two (mem_privatePrimes_iff.mp h2).1 hn4
          have hW_ge := (Finset.sum_le_sum_of_subset (f := primeWeight n)
            (Finset.insert_subset h2 (Finset.singleton_subset_iff.mpr hq))).trans
            (by simpa [primeWeight, h2] using hc4 d hd :
              (∑ r ∈ privatePrimes n D d, primeWeight n r) ≤ 3)
          rw [Finset.sum_pair hne.symm] at hW_ge
          have hwq1 : primeWeight n q = 1 := by have := one_le_primeWeight n q; omega
          dsimp only [primeWeight] at hwq1; split_ifs at hwq1 with h <;> omega
        simpa [hn4] using dist_add_one_le_of_odd_sq_fail hn hD hpriv hc1 hcap_two
          (fun d hd h2 ↦ by simpa [primeWeight, h2] using hc4 d hd)
          hq₀_pf hq₀_ne2 hα₀ hd₁ hq₀_d₁ hnsq l
    · push Not at hc4; obtain ⟨d₀, hd₀, hbad⟩ := hc4
      change (if 2 ∈ privatePrimes n D d₀ then 3 else 2) <
        ∑ q ∈ privatePrimes n D d₀, primeWeight n q at hbad
      suffices hlt_base : partBaseMult n D d₀ (l.val : ℤ) < fiberTarget n D d₀ by
        simpa [hn4] using dist_add_one_le_of_partBaseMult_lt hn hD hpriv hc1 l hd₀ hlt_base
      dsimp only [partBaseMult, fiberTarget]; simp only [hn4, false_and, ↓reduceIte, add_zero]
      split_ifs at hbad ⊢ <;> omega
  · simpa [hn4] using dist_add_one_le_of_not_all_private hn hD hconn hpriv hc1 l

end Papers.arxiv_2307_09081
