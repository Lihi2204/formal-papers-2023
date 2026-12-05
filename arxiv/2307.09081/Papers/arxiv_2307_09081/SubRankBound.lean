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

public import Papers.arxiv_2307_09081.DivisorBounds
public import Papers.arxiv_2307_09081.ModularSums

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-!
# Sub-Rank Integral Circulant Graph Diameter Upper Bounds and Cardinality Regimes

This module formalizes the upper-bound half of Theorem 3.8 and Remark 3.9 of
Milan Bašić, Aleksandar Ilić, and Aleksandar Stamenković, *Maximal diameter of integral circulant
graphs* (`arXiv:2307.09081v1`, `arXiv:2307.09081`), establishing congruence-walk multiplicity
lifting and sharp diameter upper bounds when `|D| = t < k = n.primeFactors.card` under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2307_09081.dist_zero_le_sum_of_forall_primeFactors`: local-to-global Chinese
  remainder lifting from prime-power multiplicity solutions to walks in `icgGraph n D`.
* `Papers.arxiv_2307_09081.diam_icgGraph_le_two_mul_of_odd`,
  `Papers.arxiv_2307_09081.diam_icgGraph_le_two_mul_add_one_of_even`: parity-`t` upper bounds
  `diam ≤ 2 * t` (for `Odd n`) and `diam ≤ 2 * t + 1` (for `Even n`).
* `Papers.arxiv_2307_09081.diam_icgGraph_le_maxDiamBound_of_sub_rank`,
  `Papers.arxiv_2307_09081.diam_icgGraph_le_maxDiamBound_add_one_of_sub_rank`,
  `Papers.arxiv_2307_09081.diam_icgGraph_le_two_mul_of_sub_rank_odd`,
  `Papers.arxiv_2307_09081.diam_icgGraph_le_two_mul_add_one_of_sub_rank_even`: the four upper
  bounds of Theorem 3.8 `(i)`–`(iv)`.
* `Papers.arxiv_2307_09081.exists_odd_simple_prime_iff_two_le_simplePrimeCount`: equivalence
  between existence of an odd simple prime factor and `2 ≤ simplePrimeCount n` when `n % 4 = 2`.
* `Papers.arxiv_2307_09081.two_mul_add_one_le_maxDiamBound_of_lt_card_sub_half`,
  `Papers.arxiv_2307_09081.diam_icgGraph_lt_maxDiamBound_of_odd_lt_card_sub_half`,
  `Papers.arxiv_2307_09081.diam_icgGraph_le_maxDiamBound_of_even_lt_card_sub_half`: Remark 3.9
  small-cardinality regime bounds when `t < k - s(n) / 2`.

## Source correspondence

* `elsarticle-template-1-num.tex`, Section 3, Theorem 3.8
  (`\label{thm:t<k}`, lines 1077–1178) and Remark 3.9 (lines 1180–1183).

## Formalization Notes

None in the upper-bound assertions formalized in this module; exact equality-condition repairs and
counterexamples are established in `Papers/arxiv_2307_09081/SubRankExtremal.lean`.
-/

public section

namespace Papers.arxiv_2307_09081

open SimpleGraph

/-! ### 1. Prime-Power Multiplicity Solvers and Local-to-Global Congruence Lifting -/

private lemma padicValNat_pos_of_mem_primeFactors' {n q : ℕ} (hq : q ∈ n.primeFactors) :
    1 ≤ padicValNat q n := by
  obtain ⟨hprime, hdvd, hn0⟩ := Nat.mem_primeFactors.mp hq
  rw [Nat.padicValNat_def, ← Nat.factorization_def n hprime]
  exact hprime.factorization_pos_of_dvd hn0 hdvd

private lemma prime_not_dvd_one_int {q : ℕ} (hq : q.Prime) : ¬ (q : ℤ) ∣ 1 :=
  fun h ↦ hq.not_dvd_one (Int.ofNat_dvd.mp h)

private lemma exists_inv_prime_pow_int {q β : ℕ} (hq : q.Prime) {a : ℤ} (ha : ¬ (q : ℤ) ∣ a) :
    ∃ b : ℤ, a * b ≡ 1 [ZMOD (q ^ β : ℤ)] := by
  have hndvd : ¬ q ∣ a.natAbs := fun h ↦ ha (Int.ofNat_dvd_left.mpr h)
  have hcop : Nat.Coprime a.natAbs (q ^ β) := (hq.coprime_iff_not_dvd.mpr hndvd).symm.pow_right β
  have hgcd : Int.gcd a (q ^ β) = 1 := by
    change Nat.gcd a.natAbs (q ^ β : ℤ).natAbs = 1
    rw [show (q ^ β : ℤ).natAbs = q ^ β by rw [← Nat.cast_pow, Int.natAbs_natCast]]
    exact hcop.gcd_eq_one
  refine ⟨Int.gcdA a (q ^ β), Int.modEq_iff_dvd.mpr ⟨Int.gcdB a (q ^ β), ?_⟩⟩
  have hab := Int.gcd_eq_gcd_ab a (q ^ β)
  rw [hgcd, Nat.cast_one] at hab
  calc
    1 - a * Int.gcdA a (q ^ β)
        = (1 - (a * Int.gcdA a (q ^ β) + (q ^ β : ℤ) * Int.gcdB a (q ^ β))) +
            (q ^ β : ℤ) * Int.gcdB a (q ^ β) := by ring
    _ = (q ^ β : ℤ) * Int.gcdB a (q ^ β) := by rw [← hab, sub_self, zero_add]

/-- Every connected divisor system admits, for each prime factor `q` of `n`, at least one index
`i : Fin t` with `¬ q ∣ d i`. -/
theorem exists_not_dvd_of_connected {n t : ℕ} (hn : 2 ≤ n) [NeZero n] {D : Finset ℕ}
    (hD : D ⊆ n.properDivisors) (hconn : (icgGraph n (D : Set ℕ)).Connected) {d : Fin t → ℕ}
    (hd_img : Finset.univ.image d = D) {q : ℕ} (hq : q ∈ n.primeFactors) :
    ∃ i : Fin t, ¬ q ∣ d i := by
  by_contra hall; push Not at hall
  have hgcd : D.gcd id = 1 := (icgGraph_connected_iff_gcd_eq_one hn hD).mp hconn
  have hdvdD : ∀ x ∈ D, q ∣ x := fun x hx ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hd_img ▸ hx); exact hall i
  exact (Nat.prime_of_mem_primeFactors hq).not_dvd_one (hgcd ▸ Finset.dvd_gcd hdvdD)

/-- Local-to-global Chinese remainder walk bound: if a multiplicity tuple `m : Fin t → ℕ` admits,
for every prime factor `q` of `n`, `q`-avoiding step multipliers summing modulo
`q ^ padicValNat q n` to `L`, then `dist 0 (L : ZMod n) ≤ ∑ i, m i` in `icgGraph n D`. -/
theorem dist_zero_le_sum_of_forall_primeFactors {n t : ℕ} (hn : 2 ≤ n) [NeZero n] {D : Finset ℕ}
    (hD : D ⊆ n.properDivisors) {d : Fin t → ℕ} (hd_img : Finset.univ.image d = D)
    (m : Fin t → ℕ) (L : ℤ)
    (hlocal : ∀ q ∈ n.primeFactors, ∃ z : (i : Fin t) → Fin (m i) → ℤ,
      (∀ i s, ¬ (q : ℤ) ∣ z i s) ∧
      (∑ i : Fin t, ∑ s : Fin (m i), (d i : ℤ) * z i s) ≡ L [ZMOD (q ^ padicValNat q n : ℤ)]) :
    (icgGraph n (D : Set ℕ)).dist 0 (L : ZMod n) ≤ ∑ i, m i := by
  have hn_pos : 0 < n := by omega
  have hnD : n ∉ (D : Set ℕ) := fun hm ↦ (Nat.mem_properDivisors.mp (hD hm)).2.ne rfl
  have hd_mem : ∀ i, d i ∈ D := fun i ↦ hd_img ▸ Finset.mem_image_of_mem d (Finset.mem_univ i)
  have hd_dvd : ∀ i, d i ∣ n := fun i ↦ (Nat.mem_properDivisors.mp (hD (hd_mem i))).1
  have hloc' : ∀ q : ℕ, ∃ z : (i : Fin t) → Fin (m i) → ℤ,
      q ∈ n.primeFactors →
        (∀ i s, ¬ (q : ℤ) ∣ z i s) ∧
        (∑ i : Fin t, ∑ s : Fin (m i), (d i : ℤ) * z i s) ≡ L [ZMOD (q ^ padicValNat q n : ℤ)] := by
    intro q
    by_cases hq : q ∈ n.primeFactors
    · obtain ⟨z, hz1, hz2⟩ := hlocal q hq; exact ⟨z, fun _ ↦ ⟨hz1, hz2⟩⟩
    · exact ⟨fun _ _ ↦ 0, fun h ↦ False.elim (hq h)⟩
  choose z hz using hloc'
  choose y hy using fun (i : Fin t) (s : Fin (m i)) ↦
    exists_int_modEq_primeFactors hn_pos (fun q ↦ z q i s)
  have hmod_n : (∑ i : Fin t, ∑ s : Fin (m i), (d i : ℤ) * y i s) ≡ L [ZMOD (n : ℤ)] := by
    rw [int_modEq_iff_forall_primeFactors hn_pos]
    intro q hq
    refine (Int.modEq_iff_dvd.mpr ?_).trans (hz q hq).2
    rw [← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.dvd_sum fun s _ ↦ Int.modEq_iff_dvd.mp ((hy i s q hq).mul_left (d i : ℤ))
  have hgcd_y : ∀ (i : Fin t) (s : Fin (m i)), Int.gcd ((d i : ℤ) * y i s) n = d i := by
    intro i s
    rw [int_gcd_mul_eq_iff_forall_primeFactors hn_pos (hd_dvd i)]
    intro q hq _ hdvd_y
    have hpos : 0 < padicValNat q n := padicValNat_pos_of_mem_primeFactors' hq
    have hmod_q : y i s ≡ z q i s [ZMOD (q : ℤ)] :=
      (hy i s q hq).of_dvd (dvd_pow_self (q : ℤ) hpos.ne')
    exact (hz q hq).1 i s (by simpa using dvd_add (Int.modEq_iff_dvd.mp hmod_q) hdvd_y)
  let S := Σ i : Fin t, Fin (m i)
  have hcardS : Fintype.card S = ∑ i : Fin t, m i := by simp [S, Fintype.card_sigma]
  let e : Fin (∑ i, m i) ≃ S := (finCongr hcardS.symm).trans (Fintype.equivFin S).symm
  let x : Fin (∑ i, m i) → ℤ := fun r ↦ (d (e r).1 : ℤ) * y (e r).1 (e r).2
  have hx_sum : (∑ r, (x r : ZMod n)) = (L : ZMod n) := by
    have h1 : (∑ r, (x r : ZMod n)) = ∑ p : S, (((d p.1 : ℤ) * y p.1 p.2 : ℤ) : ZMod n) :=
      Fintype.sum_equiv e _ _ fun _ ↦ rfl
    rw [h1, Fintype.sum_sigma]
    simpa [Int.cast_sum] using (ZMod.intCast_eq_intCast_iff _ _ n).mpr hmod_n
  have hx_mem : ∀ r, Int.gcd (x r) n ∈ (D : Set ℕ) := fun r ↦ by
    change Int.gcd ((d (e r).1 : ℤ) * y (e r).1 (e r).2) n ∈ (D : Set ℕ)
    rw [hgcd_y]; exact hd_mem (e r).1
  exact (reachable_and_dist_zero_le_of_int_steps hnD x hx_sum hx_mem).2

private lemma extend_nondiv_multipliers {t q β : ℕ} (hq : q.Prime) (d m : Fin t → ℕ) (L : ℤ)
    (w : (Σ i : ↥(Finset.univ.filter (fun i : Fin t ↦ ¬ q ∣ d i)), Fin (m i.1)) → ℤ)
    (hw_ndvd : ∀ p, ¬ (q : ℤ) ∣ w p)
    (hw_mod :
      (∑ p : (Σ i : ↥(Finset.univ.filter (fun i : Fin t ↦ ¬ q ∣ d i)), Fin (m i.1)),
        (d p.1.1 : ℤ) * w p) ≡
        L - (∑ i ∈ Finset.univ.filter (fun i : Fin t ↦ q ∣ d i), ∑ _s : Fin (m i), (d i : ℤ))
          [ZMOD (q ^ β : ℤ)]) :
    ∃ z : (i : Fin t) → Fin (m i) → ℤ,
      (∀ i s, ¬ (q : ℤ) ∣ z i s) ∧
      (∑ i : Fin t, ∑ s : Fin (m i), (d i : ℤ) * z i s) ≡ L [ZMOD (q ^ β : ℤ)] := by
  let A := Finset.univ.filter (fun i : Fin t ↦ ¬ q ∣ d i)
  let B := Finset.univ.filter (fun i : Fin t ↦ q ∣ d i)
  let z : (i : Fin t) → Fin (m i) → ℤ := fun i s ↦
    if hi : i ∈ A then w ⟨⟨i, hi⟩, s⟩ else 1
  refine ⟨z, fun i s ↦ ?_, ?_⟩
  · by_cases hi : i ∈ A <;> simp [z, hi, hw_ndvd, prime_not_dvd_one_int hq]
  · have hpart : (∑ i : Fin t, ∑ s : Fin (m i), (d i : ℤ) * z i s) =
        (∑ i ∈ A, ∑ s : Fin (m i), (d i : ℤ) * z i s) +
        (∑ i ∈ B, ∑ s : Fin (m i), (d i : ℤ) * z i s) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin t ↦ ¬ q ∣ d i)]
      congr 2; ext i; simp [B]
    have hsumA : (∑ i ∈ A, ∑ s : Fin (m i), (d i : ℤ) * z i s) =
        ∑ p : (Σ i : ↥A, Fin (m i.1)), (d p.1.1 : ℤ) * w p := by
      rw [← A.sum_attach (fun i ↦ ∑ s : Fin (m i), (d i : ℤ) * z i s), Fintype.sum_sigma]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun s _ ↦ by simp [z, i.2]
    have hsumB : (∑ i ∈ B, ∑ s : Fin (m i), (d i : ℤ) * z i s) =
        ∑ i ∈ B, ∑ _s : Fin (m i), (d i : ℤ) := by
      refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
      have hnotA : i ∉ A := by simp [A, (Finset.mem_filter.mp hi).2]
      simp [z, hnotA]
    rw [hpart, hsumA, hsumB]
    exact (hw_mod.add_right _).trans (by rw [sub_add_cancel])

/-- Local odd-prime multiplicity solver: whenever at least `2` step slots belong to divisors not
divisible by an odd prime `q > 2`, every target `L` is solvable modulo `q ^ β` by `q`-avoiding
multipliers. -/
theorem exists_local_mul_of_odd_prime_two_le {t q β : ℕ} (hq : q.Prime) (hq2 : 2 < q)
    (d m : Fin t → ℕ) (L : ℤ)
    (hU : 2 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin t ↦ ¬ q ∣ d i), m i) :
    ∃ z : (i : Fin t) → Fin (m i) → ℤ,
      (∀ i s, ¬ (q : ℤ) ∣ z i s) ∧
      (∑ i : Fin t, ∑ s : Fin (m i), (d i : ℤ) * z i s) ≡ L [ZMOD (q ^ β : ℤ)] := by
  let A := Finset.univ.filter (fun i : Fin t ↦ ¬ q ∣ d i)
  let T := Σ i : ↥A, Fin (m i.1)
  have hcardT : Fintype.card T = ∑ i ∈ A, m i := by
    rw [Fintype.card_sigma]; simp only [Fintype.card_fin]; exact A.sum_attach m
  have hU_card : 2 ≤ Fintype.card T := hcardT.symm ▸ hU
  let efin : T ≃ Fin (Fintype.card T) := Fintype.equivFin T
  let a : Fin (Fintype.card T) → ℤ := fun r ↦ (d (efin.symm r).1.1 : ℤ)
  have ha : ∀ r, ¬ (q : ℤ) ∣ a r := fun r hdvd ↦
    (Finset.mem_filter.mp (efin.symm r).1.2).2 (Int.ofNat_dvd.mp hdvd)
  let R : ℤ := ∑ i ∈ Finset.univ.filter (fun i : Fin t ↦ q ∣ d i), ∑ _s : Fin (m i), (d i : ℤ)
  obtain ⟨w, hw_ndvd, hw_mod⟩ :=
    exists_fin_not_dvd_weighted_sum_modEq_of_odd_prime (β := β) hq hq2 hU_card a ha (L - R)
  refine extend_nondiv_multipliers hq d m L (fun p ↦ w (efin p)) (fun p ↦ hw_ndvd _) ?_
  have heq : (∑ p : T, (d p.1.1 : ℤ) * w (efin p)) = ∑ r, a r * w r :=
    Fintype.sum_equiv efin _ _ fun p ↦ by simp [a]
  rwa [heq]

private lemma exists_local_mul_of_sum_zero_or_one {t q β : ℕ} (hq : q.Prime) (d m : Fin t → ℕ)
    (L : ℤ)
    (hcond :
      ((∑ i ∈ Finset.univ.filter (fun i : Fin t ↦ ¬ q ∣ d i), m i) = 0 ∧ β = 1 ∧ (q : ℤ) ∣ L) ∨
      ((∑ i ∈ Finset.univ.filter (fun i : Fin t ↦ ¬ q ∣ d i), m i) = 1 ∧ ¬ (q : ℤ) ∣ L)) :
    ∃ z : (i : Fin t) → Fin (m i) → ℤ,
      (∀ i s, ¬ (q : ℤ) ∣ z i s) ∧
      (∑ i : Fin t, ∑ s : Fin (m i), (d i : ℤ) * z i s) ≡ L [ZMOD (q ^ β : ℤ)] := by
  rcases eq_or_ne β 0 with rfl | hβ
  · refine ⟨fun _ _ ↦ 1, fun _ _ ↦ prime_not_dvd_one_int hq, ?_⟩
    rw [pow_zero]; exact Int.modEq_one
  let A := Finset.univ.filter (fun i : Fin t ↦ ¬ q ∣ d i)
  let R : ℤ := ∑ i ∈ Finset.univ.filter (fun i : Fin t ↦ q ∣ d i), ∑ _s : Fin (m i), (d i : ℤ)
  have hR_dvd : (q : ℤ) ∣ R := Finset.dvd_sum fun i hi ↦ Finset.dvd_sum fun _ _ ↦
    Int.ofNat_dvd.mpr (Finset.mem_filter.mp hi).2
  let T := Σ i : ↥A, Fin (m i.1)
  have hcardT : Fintype.card T = ∑ i ∈ A, m i := by
    rw [Fintype.card_sigma]; simp only [Fintype.card_fin]; exact A.sum_attach m
  rcases hcond with ⟨hU0, rfl, hqL⟩ | ⟨hU1, hnotL⟩
  · refine extend_nondiv_multipliers hq d m L (fun _ ↦ 1) (fun _ ↦ prime_not_dvd_one_int hq) ?_
    let _ : IsEmpty T := Fintype.card_eq_zero_iff.mp (hcardT.trans hU0)
    rw [show (∑ p : T, (d p.1.1 : ℤ) * 1) = 0 by simp, pow_one, Int.modEq_iff_dvd, sub_zero]
    exact dvd_sub hqL hR_dvd
  · have hcard1 : Fintype.card T = 1 := hcardT.trans hU1
    let efin : Fin 1 ≃ T := (finCongr hcard1.symm).trans (Fintype.equivFin T).symm
    let p₀ : T := efin 0
    have hd_ndvd : ¬ (q : ℤ) ∣ (d p₀.1.1 : ℤ) :=
      fun hdvd ↦ (Finset.mem_filter.mp p₀.1.2).2 (Int.ofNat_dvd.mp hdvd)
    obtain ⟨b, hb⟩ := exists_inv_prime_pow_int (β := β) hq hd_ndvd
    let w₀ : ℤ := b * (L - R)
    have hw₀_mod : (d p₀.1.1 : ℤ) * w₀ ≡ L - R [ZMOD (q ^ β : ℤ)] := by
      dsimp only [w₀]; rw [← mul_assoc]; simpa only [one_mul] using hb.mul_right (L - R)
    have hw₀_ndvd : ¬ (q : ℤ) ∣ w₀ := by
      intro hdvd
      have hmodq : (d p₀.1.1 : ℤ) * w₀ ≡ L - R [ZMOD (q : ℤ)] :=
        hw₀_mod.of_dvd (dvd_pow_self (q : ℤ) hβ)
      have hadd := dvd_add (Int.modEq_iff_dvd.mp hmodq) (dvd_mul_of_dvd_right hdvd (d p₀.1.1 : ℤ))
      rw [sub_add_cancel] at hadd
      exact hnotL (by simpa using dvd_add hadd hR_dvd)
    refine extend_nondiv_multipliers hq d m L (fun _ ↦ w₀) (fun _ ↦ hw₀_ndvd) ?_
    have heq : (∑ p : T, (d p.1.1 : ℤ) * w₀) = (d p₀.1.1 : ℤ) * w₀ := by
      rw [← Fintype.sum_equiv efin _ _ (fun _ ↦ rfl), Fin.sum_univ_one]
    rwa [heq]

/-- Local `2`-adic multiplicity solver: handles `U₂ ≥ 2` with matching parity `L ≡ U₂ [ZMOD 2]`,
`U₂ = 1` for odd `L`, and `U₂ = 0` at `β = 1` for even `L`. -/
theorem exists_local_mul_of_two_parity {t β : ℕ} (d m : Fin t → ℕ) (L : ℤ)
    (hcond :
      (2 ≤ (∑ i ∈ Finset.univ.filter (fun i : Fin t ↦ ¬ 2 ∣ d i), m i) ∧
        L ≡ ((∑ i ∈ Finset.univ.filter (fun i : Fin t ↦ ¬ 2 ∣ d i), m i : ℕ) : ℤ) [ZMOD 2]) ∨
      ((∑ i ∈ Finset.univ.filter (fun i : Fin t ↦ ¬ 2 ∣ d i), m i) = 1 ∧ ¬ (2 : ℤ) ∣ L) ∨
      ((∑ i ∈ Finset.univ.filter (fun i : Fin t ↦ ¬ 2 ∣ d i), m i) = 0 ∧ β = 1 ∧ (2 : ℤ) ∣ L)) :
    ∃ z : (i : Fin t) → Fin (m i) → ℤ,
      (∀ i s, ¬ (2 : ℤ) ∣ z i s) ∧
      (∑ i : Fin t, ∑ s : Fin (m i), (d i : ℤ) * z i s) ≡ L [ZMOD ((2 : ℕ) ^ β : ℤ)] := by
  rcases hcond with ⟨hU2, hpar⟩ | hU1 | hU0
  · let A := Finset.univ.filter (fun i : Fin t ↦ ¬ 2 ∣ d i)
    let R : ℤ := ∑ i ∈ Finset.univ.filter (fun i : Fin t ↦ 2 ∣ d i), ∑ _s : Fin (m i), (d i : ℤ)
    have hR_even : (2 : ℤ) ∣ R := Finset.dvd_sum fun i hi ↦ Finset.dvd_sum fun _ _ ↦
      Int.ofNat_dvd.mpr (Finset.mem_filter.mp hi).2
    let T := Σ i : ↥A, Fin (m i.1)
    have hcardT : Fintype.card T = ∑ i ∈ A, m i := by
      rw [Fintype.card_sigma]; simp only [Fintype.card_fin]; exact A.sum_attach m
    have hU_card : 2 ≤ Fintype.card T := hcardT.symm ▸ hU2
    let efin : T ≃ Fin (Fintype.card T) := Fintype.equivFin T
    let a : Fin (Fintype.card T) → ℤ := fun r ↦ (d (efin.symm r).1.1 : ℤ)
    have ha : ∀ r, ¬ (2 : ℤ) ∣ a r := fun r hdvd ↦
      (Finset.mem_filter.mp (efin.symm r).1.2).2 (Int.ofNat_dvd.mp hdvd)
    have hLR_par : L - R ≡ (Fintype.card T : ℤ) [ZMOD 2] := by
      rw [hcardT]; exact (hpar.sub (Int.modEq_zero_iff_dvd.mpr hR_even)).trans (by rw [sub_zero])
    obtain ⟨w, hw_odd, hw_mod⟩ :=
      exists_fin_not_dvd_two_weighted_sum_modEq_of_parity (β := β) hU_card a ha (L - R) hLR_par
    refine extend_nondiv_multipliers Nat.prime_two d m L (fun p ↦ w (efin p))
      (fun p ↦ hw_odd _) ?_
    have heq : (∑ p : T, (d p.1.1 : ℤ) * w (efin p)) = ∑ r, a r * w r :=
      Fintype.sum_equiv efin _ _ fun p ↦ by simp [a]
    rwa [heq]
  · exact exists_local_mul_of_sum_zero_or_one Nat.prime_two d m L (Or.inr hU1)
  · exact exists_local_mul_of_sum_zero_or_one Nat.prime_two d m L (Or.inl hU0)

/-- Unified multiplicity-sum walk criterion dispatching `2` and odd prime factors of `n`. -/
theorem dist_zero_le_of_multiplicity_spec {n t : ℕ} (hn : 2 ≤ n) [NeZero n] {D : Finset ℕ}
    (hD : D ⊆ n.properDivisors) {d : Fin t → ℕ} (hd_img : Finset.univ.image d = D)
    (m : Fin t → ℕ) (L : ℤ)
    (htwo : 2 ∈ n.primeFactors →
      (2 ≤ (∑ i ∈ Finset.univ.filter (fun i : Fin t ↦ ¬ 2 ∣ d i), m i) ∧
        L ≡ ((∑ i ∈ Finset.univ.filter (fun i : Fin t ↦ ¬ 2 ∣ d i), m i : ℕ) : ℤ) [ZMOD 2]) ∨
      ((∑ i ∈ Finset.univ.filter (fun i : Fin t ↦ ¬ 2 ∣ d i), m i) = 1 ∧ ¬ (2 : ℤ) ∣ L) ∨
      ((∑ i ∈ Finset.univ.filter (fun i : Fin t ↦ ¬ 2 ∣ d i), m i) = 0 ∧
        padicValNat 2 n = 1 ∧ (2 : ℤ) ∣ L))
    (hodd : ∀ q ∈ n.primeFactors, 2 < q →
      2 ≤ (∑ i ∈ Finset.univ.filter (fun i : Fin t ↦ ¬ q ∣ d i), m i) ∨
      ((∑ i ∈ Finset.univ.filter (fun i : Fin t ↦ ¬ q ∣ d i), m i) = 0 ∧
        padicValNat q n = 1 ∧ (q : ℤ) ∣ L) ∨
      ((∑ i ∈ Finset.univ.filter (fun i : Fin t ↦ ¬ q ∣ d i), m i) = 1 ∧ ¬ (q : ℤ) ∣ L)) :
    (icgGraph n (D : Set ℕ)).dist 0 (L : ZMod n) ≤ ∑ i, m i := by
  refine dist_zero_le_sum_of_forall_primeFactors hn hD hd_img m L fun q hq ↦ ?_
  have hpr := Nat.prime_of_mem_primeFactors hq
  rcases eq_or_lt_of_le hpr.two_le with rfl | hq2
  · exact exists_local_mul_of_two_parity d m L (htwo hq)
  · rcases hodd q hq hq2 with hU2 | hU01
    · exact exists_local_mul_of_odd_prime_two_le hpr hq2 d m L hU2
    · exact exists_local_mul_of_sum_zero_or_one hpr d m L hU01

/-! ### 2. Unconditional Parity-`t` Upper Bounds (`2 * t` and `2 * t + 1`) -/

private lemma modEq_two_of_dvd_iff {L : ℤ} {u : ℕ} (h : (2 : ℤ) ∣ L ↔ u % 2 = 0) :
    L ≡ (u : ℤ) [ZMOD 2] := by
  rw [Int.modEq_iff_dvd]
  by_cases hL : (2 : ℤ) ∣ L
  · have hu := h.mp hL; obtain ⟨k, hk⟩ := hL; exact ⟨(u / 2 : ℕ) - k, by omega⟩
  · have hu : u % 2 = 1 := by have := h.not.mp hL; omega
    have hnz : L % 2 ≠ 0 := fun hz ↦ hL (Int.dvd_of_emod_eq_zero hz)
    exact ⟨((u - 1) / 2 : ℕ) - (L - 1) / 2, by omega⟩

/-- For odd `n ≥ 2` and any connected divisor set `D` of size `t`,
`(icgGraph n D).diam ≤ 2 * t`. -/
theorem diam_icgGraph_le_two_mul_of_odd {n t : ℕ} (hn : 2 ≤ n) [NeZero n] (hodd : Odd n)
    {D : Finset ℕ} (hD : D ⊆ n.properDivisors) (hconn : (icgGraph n (D : Set ℕ)).Connected)
    {d : Fin t → ℕ} (hd_img : Finset.univ.image d = D) :
    (icgGraph n (D : Set ℕ)).diam ≤ 2 * t := by
  rw [diam_icgGraph_le_iff_forall_dist_zero_le hconn]; intro l
  let m : Fin t → ℕ := fun _ ↦ 2
  rw [← ZMod.natCast_zmod_val l, ← Int.cast_natCast l.val,
    ← (by simp [m, mul_comm] : (∑ i : Fin t, m i) = 2 * t)]
  refine dist_zero_le_of_multiplicity_spec hn hD hd_img m (l.val : ℤ) (fun h2 ↦ ?_) fun q hq _ ↦ ?_
  · exfalso; have := Nat.dvd_of_mem_primeFactors h2; obtain ⟨r, hr⟩ := hodd; omega
  · obtain ⟨i₀, hi₀⟩ := exists_not_dvd_of_connected hn hD hconn hd_img hq
    exact Or.inl (Finset.single_le_sum (f := m) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩))

/-- For even `n ≥ 2` and any connected divisor set `D` of size `t`,
`(icgGraph n D).diam ≤ 2 * t + 1`. -/
theorem diam_icgGraph_le_two_mul_add_one_of_even {n t : ℕ} (hn : 2 ≤ n) [NeZero n]
    (heven : Even n) {D : Finset ℕ} (hD : D ⊆ n.properDivisors)
    (hconn : (icgGraph n (D : Set ℕ)).Connected) {d : Fin t → ℕ}
    (hd_img : Finset.univ.image d = D) :
    (icgGraph n (D : Set ℕ)).diam ≤ 2 * t + 1 := by
  rw [diam_icgGraph_le_iff_forall_dist_zero_le hconn]; intro l
  have h2_mem : 2 ∈ n.primeFactors := by
    obtain ⟨r, hr⟩ := heven; exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two, ⟨r, by omega⟩, by omega⟩
  obtain ⟨i₀, hi₀⟩ := exists_not_dvd_of_connected hn hD hconn hd_img h2_mem
  let L : ℤ := (l.val : ℤ)
  let m : Fin t → ℕ := fun i ↦ if i = i₀ ∧ ¬ (2 : ℤ) ∣ L then 3 else 2
  have hm_le : (∑ i : Fin t, m i) ≤ 2 * t + 1 := by
    have hsplit : (∑ i : Fin t, m i) ≤
        (∑ _i : Fin t, 2) + ∑ i : Fin t, (if i = i₀ then 1 else 0) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ ↦ by dsimp only [m]; split_ifs <;> omega
    have h1 : (∑ _i : Fin t, 2) = 2 * t := by simp [mul_comm]
    have h2 : (∑ i : Fin t, if i = i₀ then 1 else 0) = 1 := by simp
    omega
  rw [← ZMod.natCast_zmod_val l, ← Int.cast_natCast l.val]
  refine (dist_zero_le_of_multiplicity_spec hn hD hd_img m L (fun _ ↦ ?_) fun q hq _ ↦ ?_).trans
    hm_le
  · let A₂ := Finset.univ.filter (fun i : Fin t ↦ ¬ 2 ∣ d i)
    have hi₀_A₂ : i₀ ∈ A₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩
    have hU2_eq : (∑ i ∈ A₂, m i) = 2 * A₂.card + if ¬ (2 : ℤ) ∣ L then 1 else 0 := by
      have h1 : (∑ i ∈ A₂, m i) =
          ∑ i ∈ A₂, (2 + if i = i₀ ∧ ¬ (2 : ℤ) ∣ L then 1 else 0) :=
        Finset.sum_congr rfl fun i _ ↦ by dsimp only [m]; split_ifs <;> omega
      rw [h1, Finset.sum_add_distrib]
      have hconst : (∑ _i ∈ A₂, 2) = 2 * A₂.card := by simp [mul_comm]
      have hdelta : (∑ i ∈ A₂, if i = i₀ ∧ ¬ (2 : ℤ) ∣ L then 1 else 0) =
          if ¬ (2 : ℤ) ∣ L then 1 else 0 := by
        by_cases hL : ¬ (2 : ℤ) ∣ L <;> simp [hL, hi₀_A₂]
      rw [hconst, hdelta]
    have hA₂_pos : 1 ≤ A₂.card := Finset.card_pos.mpr ⟨i₀, hi₀_A₂⟩
    have hU2_ge : 2 ≤ ∑ i ∈ A₂, m i := by omega
    refine Or.inl ⟨hU2_ge, modEq_two_of_dvd_iff ?_⟩
    change (2 : ℤ) ∣ L ↔ (∑ i ∈ A₂, m i) % 2 = 0
    rw [hU2_eq]; by_cases hL : (2 : ℤ) ∣ L <;> simp [hL]
  · obtain ⟨j₀, hj₀⟩ := exists_not_dvd_of_connected hn hD hconn hd_img hq
    have hmj₀ : 2 ≤ m j₀ := by dsimp only [m]; split_ifs <;> omega
    exact Or.inl (hmj₀.trans (Finset.single_le_sum (f := m) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀⟩)))

/-! ### 3. Theorem 3.8 `(i)`–`(iv)` Upper Bounds -/

private def primeWeight (n q : ℕ) : ℕ :=
  if padicValNat q n = 1 then 1 else 2

private lemma one_le_primeWeight (n q : ℕ) : 1 ≤ primeWeight n q := by
  dsimp only [primeWeight]; split_ifs <;> omega

private lemma maxDiamBound_eq_sum_inside_add_outside {n t : ℕ} {p : Fin t → ℕ}
    (hp_mem : ∀ i, p i ∈ n.primeFactors) (hp_inj : Function.Injective p) :
    maxDiamBound n =
      (∑ i : Fin t, primeWeight n (p i)) +
        ∑ q ∈ n.primeFactors \ Finset.univ.image p, primeWeight n q := by
  have hsub : Finset.univ.image p ⊆ n.primeFactors := fun q hq ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq; exact hp_mem i
  rw [maxDiamBound_eq_sum_primeFactors]
  change (∑ q ∈ n.primeFactors, primeWeight n q) = _
  rw [← Finset.sum_sdiff hsub, add_comm, Finset.sum_image fun _ _ _ _ h ↦ hp_inj h]

private lemma padicValNat_two_eq_one_of_mod_four_eq_two {n : ℕ} (hn4 : n % 4 = 2) :
    padicValNat 2 n = 1 := by
  have h2_mem : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, ⟨n / 2, by omega⟩, by omega⟩
  have hge : 1 ≤ padicValNat 2 n := padicValNat_pos_of_mem_primeFactors' h2_mem
  by_contra hne
  have hdvd_ord : 2 ^ padicValNat 2 n ∣ n := by
    rw [Nat.padicValNat_def, ← Nat.factorization_def n Nat.prime_two]
    exact Nat.ordProj_dvd n 2
  have hdvd_n : 2 ^ 2 ∣ n := (Nat.pow_dvd_pow 2 (show 2 ≤ padicValNat 2 n by omega)).trans hdvd_ord
  obtain ⟨k, hk⟩ := hdvd_n
  omega

private lemma one_lt_padicValNat_two_of_mem_of_mod_four_ne_two {n : ℕ}
    (h2 : 2 ∈ n.primeFactors) (hn4 : n % 4 ≠ 2) :
    1 < padicValNat 2 n := by
  obtain ⟨_, h2_dvd, hn0⟩ := Nat.mem_primeFactors.mp h2
  have h4_dvd : 2 ^ 2 ∣ n := by obtain ⟨k, rfl⟩ := h2_dvd; exact ⟨k / 2, by omega⟩
  have hge : 1 ≤ padicValNat 2 n := padicValNat_pos_of_mem_primeFactors' h2
  by_contra hnot
  have hfac : n.factorization 2 = 1 := by
    rw [Nat.factorization_def n Nat.prime_two, ← Nat.padicValNat_def]; omega
  have h22 : (2 ^ 2).factorization 2 ≤ n.factorization 2 :=
    (Nat.factorization_le_iff_dvd (by decide) hn0).mpr h4_dvd 2
  rw [Nat.prime_two.factorization_pow, Finsupp.single_eq_same] at h22
  omega

/-- Equivalence between `2 ≤ simplePrimeCount n` and existence of at least one odd prime factor
dividing `n` to the first power when `n % 4 = 2` (Theorem 3.8 `(ii)` hypothesis). -/
theorem exists_odd_simple_prime_iff_two_le_simplePrimeCount {n : ℕ} (hn4 : n % 4 = 2) :
    (∃ q ∈ n.primeFactors, Odd q ∧ padicValNat q n = 1) ↔ 2 ≤ simplePrimeCount n := by
  let S := n.primeFactors.filter (fun q ↦ padicValNat q n = 1)
  have h2_mem : 2 ∈ S := Finset.mem_filter.mpr
    ⟨Nat.mem_primeFactors.mpr ⟨Nat.prime_two, ⟨n / 2, by omega⟩, by omega⟩,
      padicValNat_two_eq_one_of_mod_four_eq_two hn4⟩
  rw [simplePrimeCount_def]
  change (∃ q ∈ n.primeFactors, Odd q ∧ padicValNat q n = 1) ↔ 2 ≤ S.card
  constructor
  · rintro ⟨q, hq_pf, hq_odd, hq_val⟩
    have hq_ne : q ≠ 2 := by rintro rfl; obtain ⟨k, hk⟩ := hq_odd; omega
    exact Finset.one_lt_card.mpr ⟨q, Finset.mem_filter.mpr ⟨hq_pf, hq_val⟩, 2, h2_mem, hq_ne⟩
  · intro hcard
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hcard
    by_cases ha2 : a = 2
    · subst ha2
      have hb_pf := (Finset.mem_filter.mp hb).1
      exact ⟨b, hb_pf, (Nat.prime_of_mem_primeFactors hb_pf).odd_of_ne_two hab.symm,
        (Finset.mem_filter.mp hb).2⟩
    · have ha_pf := (Finset.mem_filter.mp ha).1
      exact ⟨a, ha_pf, (Nat.prime_of_mem_primeFactors ha_pf).odd_of_ne_two ha2,
        (Finset.mem_filter.mp ha).2⟩

private lemma filter_nondiv_inside_eq_singleton {t : ℕ} {d p : Fin t → ℕ}
    (h_nondiv : ∀ i, ¬ p i ∣ d i) (h_div : ∀ i j, j ≠ i → p j ∣ d i) (j : Fin t) :
    Finset.univ.filter (fun i : Fin t ↦ ¬ p j ∣ d i) = {j} := by
  ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  exact ⟨fun hnd ↦ by by_contra hij; exact hnd (h_div i j (Ne.symm hij)), fun h ↦ h ▸ h_nondiv j⟩

private lemma sum_update_add {t : ℕ} (S : Finset (Fin t)) (f : Fin t → ℕ)
    {i : Fin t} (hi : i ∈ S) (v : ℕ) :
    (∑ j ∈ S, Function.update f i v j) + f i = (∑ j ∈ S, f j) + v := by
  rw [← Finset.add_sum_erase _ (Function.update f i v) hi, ← Finset.add_sum_erase _ f hi,
    Function.update_self]
  have heq : ∑ j ∈ S.erase i, Function.update f i v j = ∑ j ∈ S.erase i, f j :=
    Finset.sum_congr rfl fun j hj ↦ Function.update_of_ne (Finset.ne_of_mem_erase hj) v f
  rw [heq]; omega

private lemma unified_diam_upper_bound {n t : ℕ} (hn : 2 ≤ n) [NeZero n] {D : Finset ℕ}
    (hD : D ⊆ n.properDivisors) (hconn : (icgGraph n (D : Set ℕ)).Connected)
    {d p : Fin t → ℕ} (hd_img : Finset.univ.image d = D)
    (hp_mem : ∀ i, p i ∈ n.primeFactors) (hp_inj : Function.Injective p)
    (h_nondiv : ∀ i, ¬ p i ∣ d i) (h_div : ∀ i j, j ≠ i → p j ∣ d i) :
    (icgGraph n (D : Set ℕ)).diam ≤ maxDiamBound n + if n % 4 = 2 then 1 else 0 := by
  rw [diam_icgGraph_le_iff_forall_dist_zero_le hconn]
  intro l
  let L : ℤ := (l.val : ℤ)
  rw [← ZMod.natCast_zmod_val l, ← Int.cast_natCast l.val]
  let Q := n.primeFactors \ Finset.univ.image p
  have hmax : maxDiamBound n = (∑ i : Fin t, primeWeight n (p i)) + ∑ q ∈ Q, primeWeight n q :=
    maxDiamBound_eq_sum_inside_add_outside hp_mem hp_inj
  have hφ_ex : ∀ q : ℕ, ∃ i : Fin t, q ∈ n.primeFactors → ¬ q ∣ d i := fun q ↦ by
    by_cases hq : q ∈ n.primeFactors
    · obtain ⟨i, hi⟩ := exists_not_dvd_of_connected hn hD hconn hd_img hq; exact ⟨i, fun _ ↦ hi⟩
    · obtain ⟨q₀, hq₀⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
      obtain ⟨i₀, _⟩ := exists_not_dvd_of_connected hn hD hconn hd_img
        (Nat.mem_primeFactors.mpr ⟨hq₀.1, hq₀.2, by omega⟩)
      exact ⟨i₀, fun h ↦ False.elim (hq h)⟩
  choose φ hφ using hφ_ex
  by_cases h2Q : 2 ∈ Q
  · let Q' := Q.erase 2
    let B' : Finset (Fin t) := Q'.image φ
    have hB'_card : B'.card ≤ ∑ q ∈ Q', primeWeight n q :=
      Finset.card_image_le.trans (by
        simpa using Finset.sum_le_sum fun q (_ : q ∈ Q') ↦ one_le_primeWeight n q)
    have hQ_sum : (∑ q ∈ Q, primeWeight n q) = primeWeight n 2 + ∑ q ∈ Q', primeWeight n q :=
      (Finset.add_sum_erase Q (primeWeight n) h2Q).symm
    have hw2_eq : primeWeight n 2 + (if n % 4 = 2 then 1 else 0) = 2 := by
      by_cases hn4 : n % 4 = 2
      · simp [primeWeight, padicValNat_two_eq_one_of_mod_four_eq_two hn4, hn4]
      · have hv := one_lt_padicValNat_two_of_mem_of_mod_four_ne_two
          (Finset.mem_sdiff.mp h2Q).1 hn4
        simp [primeWeight, show padicValNat 2 n ≠ 1 by omega, hn4]
    let m' : Fin t → ℕ := fun i ↦
      if i ∈ B' then 2
      else if padicValNat (p i) n = 1 then (if ((p i : ℕ) : ℤ) ∣ L then 0 else 1) else 2
    have hm'_le : ∀ i, m' i ≤ primeWeight n (p i) + if i ∈ B' then 1 else 0 := fun i ↦ by
      dsimp only [m', primeWeight]; split_ifs <;> omega
    have hm'_sum_le : (∑ i : Fin t, m' i) ≤ (∑ i : Fin t, primeWeight n (p i)) + B'.card := by
      refine (Finset.sum_le_sum fun i _ ↦ hm'_le i).trans ?_
      rw [Finset.sum_add_distrib]; simp
    let A₂ := Finset.univ.filter (fun i : Fin t ↦ ¬ 2 ∣ d i)
    have hi₀_A₂ : φ 2 ∈ A₂ := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hφ 2 (Finset.mem_sdiff.mp h2Q).1⟩
    let U₂' := ∑ i ∈ A₂, m' i
    have hex_m : ∃ m : Fin t → ℕ,
        (∀ i, m' i ≤ m i) ∧ (∀ i, m i ≠ m' i → 2 ≤ m i) ∧
        (∑ i : Fin t, m i) ≤ (∑ i : Fin t, primeWeight n (p i)) + B'.card + 2 ∧
        ((2 ≤ (∑ i ∈ A₂, m i) ∧ L ≡ ((∑ i ∈ A₂, m i : ℕ) : ℤ) [ZMOD 2]) ∨
          ((∑ i ∈ A₂, m i) = 1 ∧ ¬ (2 : ℤ) ∣ L)) := by
      rcases Nat.eq_zero_or_pos U₂' with hU0 | hUpos
      · have hm'0 : m' (φ 2) = 0 := (Finset.sum_eq_zero_iff.mp hU0) (φ 2) hi₀_A₂
        have hnotB' : φ 2 ∉ B' := fun hb ↦ by simp [m', hb] at hm'0
        have hval1 : padicValNat (p (φ 2)) n = 1 := by
          by_contra hne1; simp [m', hnotB', hne1] at hm'0
        have hsaved : (∑ i : Fin t, m' i) + 1 ≤
            (∑ i : Fin t, primeWeight n (p i)) + B'.card := by
          let g : Fin t → ℕ := fun i ↦ primeWeight n (p i) + if i ∈ B' then 1 else 0
          have hstrict : m' (φ 2) + 1 ≤ g (φ 2) := by simp [g, hm'0, primeWeight, hval1, hnotB']
          have h2 := Nat.add_le_add hstrict
            (Finset.sum_le_sum (s := Finset.univ.erase (φ 2)) fun i _ ↦ hm'_le i)
          rw [add_right_comm, Finset.add_sum_erase _ m' (Finset.mem_univ _),
            Finset.add_sum_erase _ g (Finset.mem_univ _)] at h2
          have hg : (∑ i : Fin t, g i) = (∑ i : Fin t, primeWeight n (p i)) + B'.card := by
            dsimp only [g]; rw [Finset.sum_add_distrib]; simp
          omega
        let c : ℕ := if (2 : ℤ) ∣ L then 2 else 3
        have hc_le : c ≤ 3 := by dsimp only [c]; split_ifs <;> omega
        have hc_ge : 2 ≤ c := by dsimp only [c]; split_ifs <;> omega
        have hsum_m := sum_update_add Finset.univ m' (Finset.mem_univ (φ 2)) c
        have hUA := sum_update_add A₂ m' hi₀_A₂ c
        have hU0' : (∑ j ∈ A₂, m' j) = 0 := hU0
        rw [hm'0, add_zero] at hsum_m hUA; rw [hU0', zero_add] at hUA
        refine ⟨Function.update m' (φ 2) c, ?_, ?_, by omega, Or.inl ⟨by omega, ?_⟩⟩
        · intro i; by_cases hi : i = φ 2 <;> simp [hi, hm'0]
        · intro i hne; by_cases hi : i = φ 2
          · subst hi; simpa using hc_ge
          · exact False.elim (hne (Function.update_of_ne hi c m'))
        · rw [hUA]; refine modEq_two_of_dvd_iff ?_
          dsimp only [c]; by_cases hL : (2 : ℤ) ∣ L <;> simp [hL]
      · by_cases hpar' : L ≡ (U₂' : ℤ) [ZMOD 2]
        · refine ⟨m', fun _ ↦ le_rfl, fun _ hne ↦ False.elim (hne rfl), by omega, ?_⟩
          rcases eq_or_lt_of_le (Nat.succ_le_of_lt hUpos) with h1 | hge2
          · refine Or.inr ⟨h1.symm, fun h2L ↦ ?_⟩
            have hmod : L ≡ 1 [ZMOD 2] := by simpa [← h1] using hpar'
            have h01 : (0 : ℤ) ≡ 1 [ZMOD 2] := (Int.modEq_zero_iff_dvd.mpr h2L).symm.trans hmod
            exact (by decide : ¬ ((0 : ℤ) ≡ 1 [ZMOD 2])) h01
          · exact Or.inl ⟨hge2, hpar'⟩
        · obtain ⟨i₁, hi₁_A₂, hi₁_pos⟩ : ∃ i₁ ∈ A₂, 0 < m' i₁ := by
            by_contra hall0; push Not at hall0
            have : U₂' = 0 := Finset.sum_eq_zero fun i hi ↦ Nat.eq_zero_of_le_zero (hall0 i hi)
            omega
          have hsum_m := sum_update_add Finset.univ m' (Finset.mem_univ i₁) (m' i₁ + 1)
          have hUA := sum_update_add A₂ m' hi₁_A₂ (m' i₁ + 1)
          have hUA_eq : (∑ j ∈ A₂, Function.update m' i₁ (m' i₁ + 1) j) = U₂' + 1 := by
            change (∑ j ∈ A₂, Function.update m' i₁ (m' i₁ + 1) j) + m' i₁ = U₂' + (m' i₁ + 1)
              at hUA; omega
          refine ⟨Function.update m' i₁ (m' i₁ + 1), ?_, ?_, by omega, Or.inl ⟨by omega, ?_⟩⟩
          · intro i; by_cases hi : i = i₁ <;> simp [hi]
          · intro i hne; by_cases hi : i = i₁
            · subst hi; rw [Function.update_self]; omega
            · exact False.elim (hne (Function.update_of_ne hi _ m'))
          · rw [hUA_eq, Nat.cast_add, Nat.cast_one, Int.modEq_iff_dvd]
            have hndvd : ¬ (2 : ℤ) ∣ (U₂' : ℤ) - L := fun hd ↦ hpar' (Int.modEq_iff_dvd.mpr hd)
            have hnz : ((U₂' : ℤ) - L) % 2 ≠ 0 := fun hz ↦ hndvd (Int.dvd_of_emod_eq_zero hz)
            exact ⟨((U₂' : ℤ) + 1 - L) / 2, by omega⟩
    obtain ⟨m, hm_ge, hm_bump, hm_sum, hm_two⟩ := hex_m
    have htotal_le : (∑ i : Fin t, m i) ≤ maxDiamBound n + if n % 4 = 2 then 1 else 0 := by omega
    refine (dist_zero_le_of_multiplicity_spec hn hD hd_img m L
      (fun _ ↦ hm_two.imp id Or.inl) fun q hq hq2 ↦ ?_).trans htotal_le
    by_cases hq_im : q ∈ Finset.univ.image p
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hq_im
      rw [filter_nondiv_inside_eq_singleton h_nondiv h_div j, Finset.sum_singleton]
      by_cases hmj2 : 2 ≤ m j
      · exact Or.inl hmj2
      · have hmj_eq : m j = m' j := by by_contra hne; exact hmj2 (hm_bump j hne)
        have hjB' : j ∉ B' := fun hb ↦ by
          have h2 : m' j = 2 := by simp [m', hb]
          omega
        have hval1 : padicValNat (p j) n = 1 := by
          by_contra hne1
          have h2 : m' j = 2 := by simp [m', hjB', hne1]
          omega
        by_cases hpjL : ((p j : ℕ) : ℤ) ∣ L
        · exact Or.inr (Or.inl ⟨by rw [hmj_eq]; simp [m', hjB', hval1, hpjL], hval1, hpjL⟩)
        · exact Or.inr (Or.inr ⟨by rw [hmj_eq]; simp [m', hjB', hval1, hpjL], hpjL⟩)
    · have hφB' : φ q ∈ B' := Finset.mem_image_of_mem φ
        (Finset.mem_erase.mpr ⟨by omega, Finset.mem_sdiff.mpr ⟨hq, hq_im⟩⟩)
      have hm2 : 2 ≤ m (φ q) := (by simp [m', hφB'] : 2 ≤ m' (φ q)).trans (hm_ge (φ q))
      exact Or.inl (hm2.trans (Finset.single_le_sum (f := m) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hφ q hq⟩)))
  · let B : Finset (Fin t) := Q.image φ
    have hB_card : B.card ≤ ∑ q ∈ Q, primeWeight n q :=
      Finset.card_image_le.trans (by
        simpa using Finset.sum_le_sum fun q (_ : q ∈ Q) ↦ one_le_primeWeight n q)
    let m : Fin t → ℕ := fun i ↦
      if p i = 2 then
        if (2 : ℤ) ∣ L then
          if i ∈ B then 2 else if padicValNat 2 n = 1 then 0 else 2
        else
          if i ∈ B then 3 else 1
      else
        if i ∈ B then 2
        else if padicValNat (p i) n = 1 then (if ((p i : ℕ) : ℤ) ∣ L then 0 else 1) else 2
    have htotal_le : (∑ i : Fin t, m i) ≤ maxDiamBound n + if n % 4 = 2 then 1 else 0 := by
      by_cases hn4 : n % 4 = 2
      · have hle_each : ∀ i : Fin t,
            m i ≤ primeWeight n (p i) + (if i ∈ B then 1 else 0) +
              if p i = 2 then 1 else 0 := fun i ↦ by
          by_cases hp2 : p i = 2
          · dsimp only [m, primeWeight]; simp only [hp2, ↓reduceIte]; split_ifs <;> omega
          · dsimp only [m, primeWeight]; simp only [hp2, ↓reduceIte]; split_ifs <;> omega
        have hsum1 : (∑ i : Fin t, m i) ≤
            (∑ i : Fin t, primeWeight n (p i)) + B.card +
              ∑ i : Fin t, if p i = 2 then 1 else 0 := by
          refine (Finset.sum_le_sum fun i _ ↦ hle_each i).trans ?_
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]; simp
        have hp2_le1 : (∑ i : Fin t, if p i = 2 then 1 else 0) ≤ 1 := by
          rw [Finset.sum_boole, Nat.cast_id]
          exact Finset.card_le_one.mpr fun i hi j hj ↦
            hp_inj ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm)
        simp only [hn4, ↓reduceIte]; omega
      · have hle_each : ∀ i : Fin t,
            m i ≤ primeWeight n (p i) + if i ∈ B then 1 else 0 := fun i ↦ by
          by_cases hp2 : p i = 2
          · have hv := one_lt_padicValNat_two_of_mem_of_mod_four_ne_two (hp2 ▸ hp_mem i) hn4
            dsimp only [m, primeWeight]
            simp only [hp2, ↓reduceIte, show padicValNat 2 n ≠ 1 by omega]
            split_ifs <;> omega
          · dsimp only [m, primeWeight]; simp only [hp2, ↓reduceIte]; split_ifs <;> omega
        have hsum1 : (∑ i : Fin t, m i) ≤ (∑ i : Fin t, primeWeight n (p i)) + B.card := by
          refine (Finset.sum_le_sum fun i _ ↦ hle_each i).trans ?_
          rw [Finset.sum_add_distrib]; simp
        simp only [hn4, ↓reduceIte, add_zero]; omega
    refine (dist_zero_le_of_multiplicity_spec hn hD hd_img m L (fun h2 ↦ ?_)
      fun q hq hq2 ↦ ?_).trans htotal_le
    · have h2_im : 2 ∈ Finset.univ.image p := by
        by_contra hnot; exact h2Q (Finset.mem_sdiff.mpr ⟨h2, hnot⟩)
      obtain ⟨j, _, hpj_eq2⟩ := Finset.mem_image.mp h2_im
      rw [← hpj_eq2, filter_nondiv_inside_eq_singleton h_nondiv h_div j, Finset.sum_singleton,
        hpj_eq2]
      by_cases h2L : (2 : ℤ) ∣ L
      · by_cases hjB : j ∈ B
        · have hmj : m j = 2 := by simp [m, hpj_eq2, h2L, hjB]
          rw [hmj]; exact Or.inl ⟨by omega, modEq_two_of_dvd_iff (by simp [h2L])⟩
        · by_cases hv1 : padicValNat 2 n = 1
          · exact Or.inr (Or.inr ⟨by simp [m, hpj_eq2, h2L, hjB, hv1], hv1, h2L⟩)
          · have hmj : m j = 2 := by simp [m, hpj_eq2, h2L, hv1]
            rw [hmj]; exact Or.inl ⟨by omega, modEq_two_of_dvd_iff (by simp [h2L])⟩
      · by_cases hjB : j ∈ B
        · have hmj : m j = 3 := by simp [m, hpj_eq2, h2L, hjB]
          rw [hmj]; exact Or.inl ⟨by omega, modEq_two_of_dvd_iff (by simp [h2L])⟩
        · exact Or.inr (Or.inl ⟨by simp [m, hpj_eq2, h2L, hjB], h2L⟩)
    · by_cases hq_im : q ∈ Finset.univ.image p
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hq_im
        have hpj_ne2 : p j ≠ 2 := by omega
        rw [filter_nondiv_inside_eq_singleton h_nondiv h_div j, Finset.sum_singleton]
        by_cases hjB : j ∈ B
        · exact Or.inl (by simp [m, hpj_ne2, hjB])
        · by_cases hv1 : padicValNat (p j) n = 1
          · by_cases hpjL : ((p j : ℕ) : ℤ) ∣ L
            · exact Or.inr (Or.inl ⟨by simp [m, hpj_ne2, hjB, hv1, hpjL], hv1, hpjL⟩)
            · exact Or.inr (Or.inr ⟨by simp [m, hpj_ne2, hjB, hv1, hpjL], hpjL⟩)
          · exact Or.inl (by simp [m, hpj_ne2, hjB, hv1])
      · have hφB : φ q ∈ B := Finset.mem_image_of_mem φ (Finset.mem_sdiff.mpr ⟨hq, hq_im⟩)
        have hm2 : 2 ≤ m (φ q) := by
          dsimp only [m]; by_cases hp2 : p (φ q) = 2
          · simp only [hp2, ↓reduceIte, hφB]; split_ifs <;> omega
          · simp [hp2, hφB]
        exact Or.inl (hm2.trans (Finset.single_le_sum (f := m) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hφ q hq⟩)))

/-- Theorem 3.8 `(i)` upper bound: when `n % 4 ≠ 2`, any connected divisor
system admitting private primes satisfies `(icgGraph n D).diam ≤ maxDiamBound n`. -/
theorem diam_icgGraph_le_maxDiamBound_of_sub_rank {n t : ℕ} (hn : 2 ≤ n) [NeZero n]
    (hn4 : n % 4 ≠ 2) {D : Finset ℕ} (hD : D ⊆ n.properDivisors)
    (hconn : (icgGraph n (D : Set ℕ)).Connected) {d p : Fin t → ℕ}
    (hd_img : Finset.univ.image d = D) (hp_mem : ∀ i, p i ∈ n.primeFactors)
    (hp_inj : Function.Injective p) (h_nondiv : ∀ i, ¬ p i ∣ d i)
    (h_div : ∀ i j, j ≠ i → p j ∣ d i) :
    (icgGraph n (D : Set ℕ)).diam ≤ maxDiamBound n := by
  have h := unified_diam_upper_bound hn hD hconn hd_img hp_mem hp_inj h_nondiv h_div
  simpa [hn4] using h

/-- Theorem 3.8 `(ii)` upper bound: when `n % 4 = 2`, any connected divisor
system admitting private primes satisfies `(icgGraph n D).diam ≤ maxDiamBound n + 1`. -/
theorem diam_icgGraph_le_maxDiamBound_add_one_of_sub_rank {n t : ℕ} (hn : 2 ≤ n) [NeZero n]
    (hn4 : n % 4 = 2) {D : Finset ℕ} (hD : D ⊆ n.properDivisors)
    (hconn : (icgGraph n (D : Set ℕ)).Connected) {d p : Fin t → ℕ}
    (hd_img : Finset.univ.image d = D) (hp_mem : ∀ i, p i ∈ n.primeFactors)
    (hp_inj : Function.Injective p) (h_nondiv : ∀ i, ¬ p i ∣ d i)
    (h_div : ∀ i j, j ≠ i → p j ∣ d i) :
    (icgGraph n (D : Set ℕ)).diam ≤ maxDiamBound n + 1 := by
  have h := unified_diam_upper_bound hn hD hconn hd_img hp_mem hp_inj h_nondiv h_div
  simpa [hn4] using h

/-- Theorem 3.8 `(iii)` upper bound and strict sub-`r(n)` comparison: when
`Odd n`, `t < k`, and `simplePrimeCount n ≤ 1`, `(icgGraph n D).diam ≤ 2 * t` and
`2 * t < maxDiamBound n`. -/
theorem diam_icgGraph_le_two_mul_of_sub_rank_odd {n t : ℕ} (hn : 2 ≤ n) [NeZero n]
    (ht_lt : t < n.primeFactors.card) (hodd : Odd n) (hs : simplePrimeCount n ≤ 1)
    {D : Finset ℕ} (hD : D ⊆ n.properDivisors) (hconn : (icgGraph n (D : Set ℕ)).Connected)
    {d : Fin t → ℕ} (hd_img : Finset.univ.image d = D) :
    (icgGraph n (D : Set ℕ)).diam ≤ 2 * t ∧ 2 * t < maxDiamBound n := by
  refine ⟨diam_icgGraph_le_two_mul_of_odd hn hodd hD hconn hd_img, ?_⟩
  have hrel := maxDiamBound_add_simplePrimeCount n
  omega

/-- Theorem 3.8 `(iv)` upper bound and `r(n)` comparison: when `Even n`,
`t < k`, and `simplePrimeCount n ≤ 1`, `(icgGraph n D).diam ≤ 2 * t + 1` and
`2 * t + 1 ≤ maxDiamBound n`. -/
theorem diam_icgGraph_le_two_mul_add_one_of_sub_rank_even {n t : ℕ} (hn : 2 ≤ n) [NeZero n]
    (ht_lt : t < n.primeFactors.card) (heven : Even n) (hs : simplePrimeCount n ≤ 1)
    {D : Finset ℕ} (hD : D ⊆ n.properDivisors) (hconn : (icgGraph n (D : Set ℕ)).Connected)
    {d : Fin t → ℕ} (hd_img : Finset.univ.image d = D) :
    (icgGraph n (D : Set ℕ)).diam ≤ 2 * t + 1 ∧ 2 * t + 1 ≤ maxDiamBound n := by
  refine ⟨diam_icgGraph_le_two_mul_add_one_of_even hn heven hD hconn hd_img, ?_⟩
  have hrel := maxDiamBound_add_simplePrimeCount n
  omega

/-! ### 4. Remark 3.9: Small-Cardinality Regime `t < k - s(n) / 2` -/

/-- Arithmetic comparison from Remark 3.9: whenever
`t < n.primeFactors.card - simplePrimeCount n / 2`, one has `2 * t + 1 ≤ maxDiamBound n` (and in
particular `2 * t < maxDiamBound n`). -/
theorem two_mul_add_one_le_maxDiamBound_of_lt_card_sub_half {n t : ℕ}
    (ht : t < n.primeFactors.card - simplePrimeCount n / 2) :
    2 * t + 1 ≤ maxDiamBound n := by
  have hle := simplePrimeCount_le_card n
  have hrel := maxDiamBound_add_simplePrimeCount n
  omega

/-- Remark 3.9 for odd `n`: when `t < k - s(n) / 2`, `(icgGraph n D).diam ≤ 2 * t` and hence
strictly `(icgGraph n D).diam < maxDiamBound n`. -/
theorem diam_icgGraph_lt_maxDiamBound_of_odd_lt_card_sub_half {n t : ℕ} (hn : 2 ≤ n) [NeZero n]
    (hodd : Odd n) (ht : t < n.primeFactors.card - simplePrimeCount n / 2) {D : Finset ℕ}
    (hD : D ⊆ n.properDivisors) (hconn : (icgGraph n (D : Set ℕ)).Connected) {d : Fin t → ℕ}
    (hd_img : Finset.univ.image d = D) :
    (icgGraph n (D : Set ℕ)).diam ≤ 2 * t ∧ (icgGraph n (D : Set ℕ)).diam < maxDiamBound n := by
  have hd_le := diam_icgGraph_le_two_mul_of_odd hn hodd hD hconn hd_img
  have hr_le := two_mul_add_one_le_maxDiamBound_of_lt_card_sub_half ht
  exact ⟨hd_le, by omega⟩

/-- Remark 3.9 for even `n`: when `t < k - s(n) / 2`, `(icgGraph n D).diam ≤ 2 * t + 1` and
`(icgGraph n D).diam ≤ maxDiamBound n` (in particular `< maxDiamBound n + 1` when `n % 4 = 2`). -/
theorem diam_icgGraph_le_maxDiamBound_of_even_lt_card_sub_half {n t : ℕ} (hn : 2 ≤ n) [NeZero n]
    (heven : Even n) (ht : t < n.primeFactors.card - simplePrimeCount n / 2) {D : Finset ℕ}
    (hD : D ⊆ n.properDivisors) (hconn : (icgGraph n (D : Set ℕ)).Connected) {d : Fin t → ℕ}
    (hd_img : Finset.univ.image d = D) :
    (icgGraph n (D : Set ℕ)).diam ≤ 2 * t + 1 ∧
      (icgGraph n (D : Set ℕ)).diam ≤ maxDiamBound n := by
  have hd_le := diam_icgGraph_le_two_mul_add_one_of_even hn heven hD hconn hd_img
  have hr_le := two_mul_add_one_le_maxDiamBound_of_lt_card_sub_half ht
  exact ⟨hd_le, hd_le.trans hr_le⟩

end Papers.arxiv_2307_09081
