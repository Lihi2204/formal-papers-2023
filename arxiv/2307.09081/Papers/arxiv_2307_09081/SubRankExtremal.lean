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

public import Papers.arxiv_2307_09081.FullRankBound
public import Papers.arxiv_2307_09081.SubRankBound

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-!
# Sub-Rank Extremal Characterizations for `2t` and `2t + 1`

This module formalizes parts `(iii)` and `(iv)` of Theorem 3.8 of Milan
Bašić, Aleksandar Ilić, and Aleksandar Stamenković, *Maximal diameter of integral circulant graphs*
(`arXiv:2307.09081v1`, `arXiv:2307.09081`), giving necessary and sufficient conditions for
`(icgGraph n D).diam = 2 * D.card` (odd `n`) and `(icgGraph n D).diam = 2 * D.card + 1`
(even `n`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2307_09081.SubRankOddTwoMulCond`,
  `Papers.arxiv_2307_09081.diam_icgGraph_eq_two_mul_iff_of_odd`,
  `Papers.arxiv_2307_09081.diam_icgGraph_eq_two_mul_of_sq_dvd_odd`: exact characterization and
  squared-prime sufficiency for `(icgGraph n D).diam = 2 * D.card` when `Odd n`.
* `Papers.arxiv_2307_09081.SubRankEvenTwoMulAddOneCond`,
  `Papers.arxiv_2307_09081.diam_icgGraph_eq_two_mul_add_one_iff_of_even`,
  `Papers.arxiv_2307_09081.diam_icgGraph_eq_two_mul_add_one_of_odd_sq_dvd_even`: exact
  characterization and odd squared-prime sufficiency for `(icgGraph n D).diam = 2 * D.card + 1`
  when `Even n`.

## Source correspondence

* `elsarticle-template-1-num.tex`, Section 3, Theorem 3.8
  (`\label{thm:t<k}`, parts `(iii)` and `(iv)`, lines 1077–1179).
-/

public section

namespace Papers.arxiv_2307_09081

open SimpleGraph

/-! ### 1. Extremal Predicates and Private-Prime Fiber Lower Bounds -/

/-- Exact extremal condition for `(icgGraph n D).diam = 2 * D.card` when `Odd n`: every `d ∈ D`
either admits at least two private primes or admits a higher-multiplicity private prime `q` whose
square divides every other `d' ∈ D`. -/
def SubRankOddTwoMulCond (n : ℕ) (D : Finset ℕ) : Prop :=
  ∀ d ∈ D, 2 ≤ (privatePrimes n D d).card ∨
    ∃ q ∈ privatePrimes n D d, 1 < padicValNat q n ∧ ∀ d' ∈ D, d' ≠ d → q ^ 2 ∣ d'

theorem SubRankOddTwoMulCond_def (n : ℕ) (D : Finset ℕ) :
    SubRankOddTwoMulCond n D =
      (∀ d ∈ D, 2 ≤ (privatePrimes n D d).card ∨
        ∃ q ∈ privatePrimes n D d, 1 < padicValNat q n ∧ ∀ d' ∈ D, d' ≠ d → q ^ 2 ∣ d') := by rfl

@[simp, grind =]
theorem subRankOddTwoMulCond_iff {n : ℕ} {D : Finset ℕ} :
    SubRankOddTwoMulCond n D ↔
      ∀ d ∈ D, 2 ≤ (privatePrimes n D d).card ∨
        ∃ q ∈ privatePrimes n D d, 1 < padicValNat q n ∧ ∀ d' ∈ D, d' ≠ d → q ^ 2 ∣ d' := by rfl

/-- Exact extremal condition for `(icgGraph n D).diam = 2 * D.card + 1` when `Even n`: every
`d ∈ D` either admits at least two private primes or admits an odd higher-multiplicity private
prime `q ≠ 2` whose square divides every other `d' ∈ D`. -/
def SubRankEvenTwoMulAddOneCond (n : ℕ) (D : Finset ℕ) : Prop :=
  ∀ d ∈ D, 2 ≤ (privatePrimes n D d).card ∨
    ∃ q ∈ privatePrimes n D d, q ≠ 2 ∧ 1 < padicValNat q n ∧ ∀ d' ∈ D, d' ≠ d → q ^ 2 ∣ d'

theorem SubRankEvenTwoMulAddOneCond_def (n : ℕ) (D : Finset ℕ) :
    SubRankEvenTwoMulAddOneCond n D =
      (∀ d ∈ D, 2 ≤ (privatePrimes n D d).card ∨
        ∃ q ∈ privatePrimes n D d,
          q ≠ 2 ∧ 1 < padicValNat q n ∧ ∀ d' ∈ D, d' ≠ d → q ^ 2 ∣ d') := by rfl

@[simp, grind =]
theorem subRankEvenTwoMulAddOneCond_iff {n : ℕ} {D : Finset ℕ} :
    SubRankEvenTwoMulAddOneCond n D ↔
      ∀ d ∈ D, 2 ≤ (privatePrimes n D d).card ∨
        ∃ q ∈ privatePrimes n D d,
          q ≠ 2 ∧ 1 < padicValNat q n ∧ ∀ d' ∈ D, d' ≠ d → q ^ 2 ∣ d' := by rfl

private def stepFiber {m : ℕ} (n : ℕ) (x : Fin m → ℤ) (d : ℕ) : Finset (Fin m) :=
  Finset.univ.filter (fun s ↦ Int.gcd (x s) n = d)

private lemma sum_card_stepFiber {m : ℕ} {n : ℕ} {D : Finset ℕ} {x : Fin m → ℤ}
    (hgcd : ∀ s, Int.gcd (x s) n ∈ (D : Set ℕ)) :
    (∑ d ∈ D, (stepFiber n x d).card) = m := by
  classical
  have hbi : D.biUnion (stepFiber n x) = Finset.univ := by
    ext s; simp only [Finset.mem_biUnion, stepFiber, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    exact ⟨Int.gcd (x s) n, hgcd s, rfl⟩
  have hdisj : (D : Set ℕ).PairwiseDisjoint (stepFiber n x) := fun d₁ _ d₂ _ hne ↦
    Finset.disjoint_left.mpr fun s hs₁ hs₂ ↦
      hne ((Finset.mem_filter.mp hs₁).2.symm.trans (Finset.mem_filter.mp hs₂).2)
  rw [← Finset.card_biUnion hdisj, hbi, Finset.card_fin]

private lemma zmod_sum_dvd_sub {m n : ℕ} {x : Fin m → ℤ} {L : ℤ}
    (hsum : (∑ s, (x s : ZMod n)) = (L : ZMod n)) :
    (n : ℤ) ∣ (∑ s, x s) - L := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_sum, hsum, sub_self]

private lemma stepFiber_card_ge_one_of_not_dvd {m n : ℕ} {D : Finset ℕ} {x : Fin m → ℤ} {L : ℤ}
    (hgcd : ∀ s, Int.gcd (x s) n ∈ (D : Set ℕ))
    (hsum : (∑ s, (x s : ZMod n)) = (L : ZMod n)) {d q : ℕ}
    (hq : q ∈ privatePrimes n D d) (hndvdL : ¬ (q : ℤ) ∣ L) :
    1 ≤ (stepFiber n x d).card := by
  by_contra hlt
  have hemp : stepFiber n x d = ∅ := Finset.card_eq_zero.mp (by omega)
  obtain ⟨hq_pf, _, hq_div⟩ := mem_privatePrimes_iff.mp hq
  have hq_n : (q : ℤ) ∣ (n : ℤ) := Int.ofNat_dvd.mpr (Nat.dvd_of_mem_primeFactors hq_pf)
  have hq_xs : ∀ s, (q : ℤ) ∣ x s := fun s ↦ by
    have hne : Int.gcd (x s) n ≠ d := fun he ↦ by
      have : s ∈ stepFiber n x d := Finset.mem_filter.mpr ⟨Finset.mem_univ s, he⟩
      simp [hemp] at this
    exact (Int.ofNat_dvd.mpr (hq_div _ (hgcd s) hne)).trans (Int.gcd_dvd_left (x s) n)
  have hsum_dvd : (q : ℤ) ∣ ∑ s : Fin m, x s := Finset.dvd_sum fun s _ ↦ hq_xs s
  have hsub := hq_n.trans (zmod_sum_dvd_sub hsum)
  exact hndvdL (by simpa using dvd_sub hsum_dvd hsub)

private lemma stepFiber_card_ne_one_of_dvd {m n : ℕ} {D : Finset ℕ} {x : Fin m → ℤ} {L : ℤ}
    (hgcd : ∀ s, Int.gcd (x s) n ∈ (D : Set ℕ))
    (hsum : (∑ s, (x s : ZMod n)) = (L : ZMod n)) {d q : ℕ}
    (hq : q ∈ privatePrimes n D d) (hdvdL : (q : ℤ) ∣ L) :
    (stepFiber n x d).card ≠ 1 := by
  intro h1
  obtain ⟨s₀, hs₀⟩ := Finset.card_eq_one.mp h1
  obtain ⟨hq_pf, hq_ndvd, hq_div⟩ := mem_privatePrimes_iff.mp hq
  have hq_n : (q : ℤ) ∣ (n : ℤ) := Int.ofNat_dvd.mpr (Nat.dvd_of_mem_primeFactors hq_pf)
  have hs₀_mem : s₀ ∈ stepFiber n x d := hs₀.symm ▸ Finset.mem_singleton_self s₀
  have hs₀_gcd : Int.gcd (x s₀) n = d := (Finset.mem_filter.mp hs₀_mem).2
  have hq_erase : (q : ℤ) ∣ ∑ s ∈ Finset.univ.erase s₀, x s := Finset.dvd_sum fun s hs ↦ by
    have hne_s : s ≠ s₀ := Finset.ne_of_mem_erase hs
    have hne_d : Int.gcd (x s) n ≠ d := fun he ↦ hne_s <| Finset.mem_singleton.mp <|
      hs₀ ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ s, he⟩
    exact (Int.ofNat_dvd.mpr (hq_div _ (hgcd s) hne_d)).trans (Int.gcd_dvd_left (x s) n)
  have htot : (q : ℤ) ∣ ∑ s, x s := by
    simpa using dvd_add (hq_n.trans (zmod_sum_dvd_sub hsum)) hdvdL
  rw [← Finset.add_sum_erase _ x (Finset.mem_univ s₀)] at htot
  have hq_xs₀ : (q : ℤ) ∣ x s₀ := by simpa using dvd_sub htot hq_erase
  exact hq_ndvd (hs₀_gcd ▸ Nat.dvd_gcd (Int.ofNat_dvd_left.mp hq_xs₀)
    (Nat.dvd_of_mem_primeFactors hq_pf))

private lemma stepFiber_card_ge_two_of_sq {m n : ℕ} {D : Finset ℕ} {x : Fin m → ℤ} {L : ℤ}
    (hgcd : ∀ s, Int.gcd (x s) n ∈ (D : Set ℕ))
    (hsum : (∑ s, (x s : ZMod n)) = (L : ZMod n)) {d q : ℕ}
    (hq : q ∈ privatePrimes n D d) (hα : 1 < padicValNat q n)
    (hsq : ∀ d' ∈ D, d' ≠ d → q ^ 2 ∣ d')
    (hL : L ≡ (q : ℤ) [ZMOD (q ^ padicValNat q n : ℤ)]) :
    2 ≤ (stepFiber n x d).card := by
  obtain ⟨hq_pf, _, _⟩ := mem_privatePrimes_iff.mp hq
  have hpr := Nat.prime_of_mem_primeFactors hq_pf
  have hq2_pow : (q ^ 2 : ℤ) ∣ (q ^ padicValNat q n : ℤ) :=
    pow_dvd_pow (q : ℤ) (by omega : 2 ≤ padicValNat q n)
  have hq_pow : (q : ℤ) ∣ (q ^ padicValNat q n : ℤ) :=
    (dvd_pow_self (q : ℤ) (by decide : 2 ≠ 0)).trans hq2_pow
  have hdvdL : (q : ℤ) ∣ L := by
    have hsub := Int.modEq_iff_dvd.mp (hL.symm.of_dvd hq_pow)
    simpa using dvd_add (dvd_refl (q : ℤ)) hsub
  have hne1 := stepFiber_card_ne_one_of_dvd hgcd hsum hq hdvdL
  suffices hne0 : (stepFiber n x d).card ≠ 0 by omega
  intro h0
  have hemp : stepFiber n x d = ∅ := Finset.card_eq_zero.mp h0
  have hq2_n : (q ^ 2 : ℤ) ∣ (n : ℤ) := by
    have hord : q ^ padicValNat q n ∣ n := by
      rw [Nat.padicValNat_def, ← Nat.factorization_def n hpr]; exact Nat.ordProj_dvd n q
    exact_mod_cast (Nat.pow_dvd_pow q (by omega : 2 ≤ padicValNat q n)).trans hord
  have hq2_xs : ∀ s, (q ^ 2 : ℤ) ∣ x s := fun s ↦ by
    have hne : Int.gcd (x s) n ≠ d := fun he ↦ by
      have : s ∈ stepFiber n x d := Finset.mem_filter.mpr ⟨Finset.mem_univ s, he⟩
      simp [hemp] at this
    have hsq_d : (q ^ 2 : ℤ) ∣ (Int.gcd (x s) n : ℤ) :=
      Int.ofNat_dvd.mpr (by simpa using hsq _ (hgcd s) hne)
    exact hsq_d.trans (Int.gcd_dvd_left (x s) n)
  have hsum_dvd : (q ^ 2 : ℤ) ∣ ∑ s : Fin m, x s := Finset.dvd_sum fun s _ ↦ hq2_xs s
  have hq2_L : (q ^ 2 : ℤ) ∣ L := by
    simpa using dvd_sub hsum_dvd (hq2_n.trans (zmod_sum_dvd_sub hsum))
  have hq2_q : (q ^ 2 : ℤ) ∣ (q : ℤ) := by
    simpa using dvd_add hq2_L (Int.modEq_iff_dvd.mp (hL.of_dvd hq2_pow))
  have hnat : q ^ 2 ∣ q := Int.ofNat_dvd.mp (by simpa using hq2_q)
  have hle : q * q ≤ q := by simpa [sq] using Nat.le_of_dvd hpr.pos hnat
  have hge : 2 * q ≤ q * q := Nat.mul_le_mul_right q hpr.two_le
  have hpos : 0 < q := hpr.pos
  omega

private lemma odd_sum_stepFiber_not_two_dvd {m n : ℕ} (heven : Even n) {D : Finset ℕ}
    {x : Fin m → ℤ} {L : ℤ} (hgcd : ∀ s, Int.gcd (x s) n ∈ (D : Set ℕ))
    (hsum : (∑ s, (x s : ZMod n)) = (L : ZMod n)) (hL_odd : ¬ (2 : ℤ) ∣ L) :
    Odd (∑ d ∈ D.filter (fun d ↦ ¬ 2 ∣ d), (stepFiber n x d).card) := by
  classical
  have h2n : (2 : ℤ) ∣ (n : ℤ) := by obtain ⟨r, hr⟩ := heven; exact ⟨r, by omega⟩
  have h2n_nat : 2 ∣ n := Int.ofNat_dvd.mp h2n
  let A₂ := D.filter (fun d ↦ ¬ 2 ∣ d)
  have hmod_step : ∀ s, x s ≡ (if ¬ 2 ∣ Int.gcd (x s) n then 1 else 0) [ZMOD 2] := fun s ↦ by
    by_cases h2d : 2 ∣ Int.gcd (x s) n
    · simp only [h2d, not_true_eq_false, ↓reduceIte]
      exact Int.modEq_zero_iff_dvd.mpr ((Int.ofNat_dvd.mpr h2d).trans (Int.gcd_dvd_left (x s) n))
    · simp only [h2d, not_false_eq_true, ↓reduceIte]
      have h2xs : ¬ (2 : ℤ) ∣ x s := fun hx ↦
        h2d (Nat.dvd_gcd (Int.ofNat_dvd_left.mp hx) h2n_nat)
      rw [Int.modEq_iff_dvd]
      have hnz : x s % 2 ≠ 0 := fun hz ↦ h2xs (Int.dvd_of_emod_eq_zero hz)
      exact ⟨(1 - x s) / 2, by omega⟩
  have hsum_mod : (∑ s, x s) ≡
      (∑ s : Fin m, if ¬ 2 ∣ Int.gcd (x s) n then (1 : ℤ) else 0) [ZMOD 2] := by
    rw [Int.modEq_iff_dvd, ← Finset.sum_sub_distrib]
    exact Finset.dvd_sum fun s _ ↦ Int.modEq_iff_dvd.mp (hmod_step s)
  have hcnt_eq : (∑ s : Fin m, if ¬ 2 ∣ Int.gcd (x s) n then (1 : ℤ) else 0) =
      ((∑ d ∈ A₂, (stepFiber n x d).card : ℕ) : ℤ) := by
    rw [Finset.sum_boole]
    congr 1
    have hbi : A₂.biUnion (stepFiber n x) =
        Finset.univ.filter (fun s : Fin m ↦ ¬ 2 ∣ Int.gcd (x s) n) := by
      ext s
      simp only [Finset.mem_biUnion, A₂, Finset.mem_filter, stepFiber, Finset.mem_univ, true_and]
      exact ⟨fun ⟨d, ⟨_, hnd⟩, heq⟩ ↦ heq ▸ hnd, fun hnd ↦ ⟨_, ⟨hgcd s, hnd⟩, rfl⟩⟩
    have hdisj : (A₂ : Set ℕ).PairwiseDisjoint (stepFiber n x) := fun d₁ _ d₂ _ hne ↦
      Finset.disjoint_left.mpr fun s hs₁ hs₂ ↦
        hne ((Finset.mem_filter.mp hs₁).2.symm.trans (Finset.mem_filter.mp hs₂).2)
    rw [← hbi, Finset.card_biUnion hdisj]
  rw [hcnt_eq] at hsum_mod
  have hL_mod : L ≡ ((∑ d ∈ A₂, (stepFiber n x d).card : ℕ) : ℤ) [ZMOD 2] :=
    (Int.modEq_iff_dvd.mpr (h2n.trans (zmod_sum_dvd_sub hsum))).trans hsum_mod
  by_contra hnot_odd
  rw [Nat.not_odd_iff_even] at hnot_odd
  obtain ⟨r, hr⟩ := hnot_odd
  have h2_sum : (2 : ℤ) ∣ ((∑ d ∈ A₂, (stepFiber n x d).card : ℕ) : ℤ) := by
    exact_mod_cast (show 2 ∣ ∑ d ∈ A₂, (stepFiber n x d).card by rw [hr]; exact ⟨r, by omega⟩)
  exact hL_odd (by simpa using dvd_sub h2_sum (Int.modEq_iff_dvd.mp hL_mod))

private lemma modEq_one_not_dvd {q α : ℕ} (hq : q.Prime) (hα : 1 ≤ α) {L : ℤ}
    (hL : L ≡ 1 [ZMOD (q ^ α : ℤ)]) : ¬ (q : ℤ) ∣ L := by
  intro hd
  have h1 : (q : ℤ) ∣ 1 := by
    have hsub := Int.modEq_iff_dvd.mp (hL.of_dvd (dvd_pow_self (q : ℤ) (by omega)))
    simpa using dvd_add hd hsub
  exact hq.not_dvd_one (Int.ofNat_dvd.mp h1)

private lemma modEq_zero_dvd {q α : ℕ} (hα : 1 ≤ α) {L : ℤ}
    (hL : L ≡ 0 [ZMOD (q ^ α : ℤ)]) : (q : ℤ) ∣ L := by
  have hsub := Int.modEq_iff_dvd.mp (hL.symm.of_dvd (dvd_pow_self (q : ℤ) (by omega)))
  simpa using hsub

private lemma padicValNat_pos_of_pf {n q : ℕ} (hq : q ∈ n.primeFactors) :
    1 ≤ padicValNat q n := by
  obtain ⟨hp, hd, hn0⟩ := Nat.mem_primeFactors.mp hq
  rw [Nat.padicValNat_def, ← Nat.factorization_def n hp]
  exact hp.factorization_pos_of_dvd hn0 hd

private lemma exists_local_mul_scaled {n t q : ℕ} (hq : q ∈ n.primeFactors)
    (d m : Fin t → ℕ) (L' : ℤ) (hdiv_pos : ∀ i, 0 < m i → q ∣ d i)
    (hsol : ∃ z : (i : Fin t) → Fin (m i) → ℤ,
      (∀ i s, ¬ (q : ℤ) ∣ z i s) ∧
      (∑ i : Fin t, ∑ s : Fin (m i), ((d i / q : ℕ) : ℤ) * z i s) ≡
        L' [ZMOD (q ^ (padicValNat q n - 1) : ℤ)]) :
    ∃ z : (i : Fin t) → Fin (m i) → ℤ,
      (∀ i s, ¬ (q : ℤ) ∣ z i s) ∧
      (∑ i : Fin t, ∑ s : Fin (m i), (d i : ℤ) * z i s) ≡
        (q : ℤ) * L' [ZMOD (q ^ padicValNat q n : ℤ)] := by
  obtain ⟨z, hz_ndvd, hz_mod⟩ := hsol
  refine ⟨z, hz_ndvd, ?_⟩
  have hα := padicValNat_pos_of_pf hq
  have hpow : (q ^ padicValNat q n : ℤ) = (q : ℤ) * (q ^ (padicValNat q n - 1) : ℤ) := by
    conv_lhs => rw [show padicValNat q n = 1 + (padicValNat q n - 1) by omega, pow_add, pow_one]
  have hsum_eq : (∑ i : Fin t, ∑ s : Fin (m i), (d i : ℤ) * z i s) =
      (q : ℤ) * ∑ i : Fin t, ∑ s : Fin (m i), ((d i / q : ℕ) : ℤ) * z i s := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hqd : (d i : ℤ) = (q : ℤ) * ((d i / q : ℕ) : ℤ) := by
      exact_mod_cast (Nat.mul_div_cancel' (hdiv_pos i (Nat.zero_lt_of_lt s.isLt))).symm
    rw [hqd, mul_assoc]
  rw [hpow, hsum_eq, Int.modEq_iff_dvd, ← mul_sub]
  exact mul_dvd_mul_left (q : ℤ) (Int.modEq_iff_dvd.mp hz_mod)

private lemma not_dvd_div_of_dvd_not_sq {q x : ℕ} (hdvd : q ∣ x) (hnsq : ¬ q ^ 2 ∣ x) :
    ¬ q ∣ x / q := by
  intro hdiv
  obtain ⟨c, hc⟩ := hdiv
  exact hnsq ⟨c, by calc
    x = q * (x / q) := (Nat.mul_div_cancel' hdvd).symm
    _ = q ^ 2 * c := by rw [hc]; ring⟩

private lemma modEq_two_of_dvd_iff' {L : ℤ} {u : ℕ} (h : (2 : ℤ) ∣ L ↔ u % 2 = 0) :
    L ≡ (u : ℤ) [ZMOD 2] := by
  rw [Int.modEq_iff_dvd]
  by_cases hL : (2 : ℤ) ∣ L
  · have hu := h.mp hL; obtain ⟨k, hk⟩ := hL; exact ⟨(u / 2 : ℕ) - k, by omega⟩
  · have hu : u % 2 = 1 := by have := h.not.mp hL; omega
    have hnz : L % 2 ≠ 0 := fun hz ↦ hL (Int.dvd_of_emod_eq_zero hz)
    exact ⟨((u - 1) / 2 : ℕ) - (L - 1) / 2, by omega⟩

private lemma exists_local_mul_zero_or_one {t q β : ℕ} (hq : q.Prime) (d m : Fin t → ℕ) (L : ℤ)
    (hcond :
      ((∑ i ∈ Finset.univ.filter (fun i : Fin t ↦ ¬ q ∣ d i), m i) = 0 ∧ β = 1 ∧ (q : ℤ) ∣ L) ∨
      ((∑ i ∈ Finset.univ.filter (fun i : Fin t ↦ ¬ q ∣ d i), m i) = 1 ∧ ¬ (q : ℤ) ∣ L)) :
    ∃ z : (i : Fin t) → Fin (m i) → ℤ,
      (∀ i s, ¬ (q : ℤ) ∣ z i s) ∧
      (∑ i : Fin t, ∑ s : Fin (m i), (d i : ℤ) * z i s) ≡ L [ZMOD (q ^ β : ℤ)] := by
  have hnot1 : ¬ (q : ℤ) ∣ 1 := fun h ↦ hq.not_dvd_one (Int.ofNat_dvd.mp h)
  rcases eq_or_ne β 0 with rfl | hβ
  · exact ⟨fun _ _ ↦ 1, fun _ _ ↦ hnot1, by rw [pow_zero]; exact Int.modEq_one⟩
  let A := Finset.univ.filter (fun i : Fin t ↦ ¬ q ∣ d i)
  rcases hcond with ⟨hU0, rfl, hqL⟩ | ⟨hU1, hnotL⟩
  · refine ⟨fun _ _ ↦ 1, fun _ _ ↦ hnot1, ?_⟩
    rw [pow_one, Int.modEq_iff_dvd]
    refine dvd_sub hqL (Finset.dvd_sum fun i _ ↦ Finset.dvd_sum fun s _ ↦ ?_)
    have hqd : q ∣ d i := by
      by_contra hnd
      have hm0 := (Finset.sum_eq_zero_iff.mp hU0) i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hnd⟩)
      exact Nat.not_lt_zero s.1 (hm0 ▸ s.2)
    simpa using Int.ofNat_dvd.mpr hqd
  · obtain ⟨i₀, hi₀_A, hmi₀_pos⟩ : ∃ i₀ ∈ A, 0 < m i₀ := by
      by_contra hall0; push Not at hall0
      have hsum0 : ∑ i ∈ A, m i = 0 :=
        Finset.sum_eq_zero fun i hi ↦ Nat.eq_zero_of_le_zero (hall0 i hi)
      change ∑ i ∈ A, m i = 1 at hU1
      omega
    have hmi₀_eq1 : m i₀ = 1 := by
      have hle : m i₀ ≤ ∑ i ∈ A, m i :=
        Finset.single_le_sum (f := m) (fun _ _ ↦ Nat.zero_le _) hi₀_A
      change ∑ i ∈ A, m i = 1 at hU1
      omega
    have hother0 : ∀ i ∈ A, i ≠ i₀ → m i = 0 := fun i hi hne ↦ by
      have hadd := Finset.add_sum_erase A m hi₀_A
      have hle : m i ≤ ∑ j ∈ A.erase i₀, m j :=
        Finset.single_le_sum (f := m) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_erase.mpr ⟨hne, hi⟩)
      change ∑ i ∈ A, m i = 1 at hU1
      omega
    let R : ℤ := ∑ i ∈ Finset.univ.erase i₀, ∑ _s : Fin (m i), (d i : ℤ)
    have hR_dvd : (q : ℤ) ∣ R := Finset.dvd_sum fun i hi ↦ Finset.dvd_sum fun s _ ↦ by
      have hqd : q ∣ d i := by
        by_contra hnd
        have hm0 := hother0 i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hnd⟩)
          (Finset.ne_of_mem_erase hi)
        exact Nat.not_lt_zero s.1 (hm0 ▸ s.2)
      exact Int.ofNat_dvd.mpr hqd
    have hd_ndvd : ¬ q ∣ d i₀ := (Finset.mem_filter.mp hi₀_A).2
    have hcop : Nat.Coprime (d i₀) (q ^ β) := (hq.coprime_iff_not_dvd.mpr hd_ndvd).symm.pow_right β
    have hgcd : Int.gcd (d i₀ : ℤ) (q ^ β : ℤ) = 1 := by
      rw [← Nat.cast_pow, Int.gcd_natCast_natCast]; exact hcop.gcd_eq_one
    let b : ℤ := Int.gcdA (d i₀ : ℤ) (q ^ β : ℤ)
    have hb_mod : (d i₀ : ℤ) * b ≡ 1 [ZMOD (q ^ β : ℤ)] := by
      rw [Int.modEq_iff_dvd]; refine ⟨Int.gcdB (d i₀ : ℤ) (q ^ β : ℤ), ?_⟩
      have hab := Int.gcd_eq_gcd_ab (d i₀ : ℤ) (q ^ β : ℤ); rw [hgcd, Nat.cast_one] at hab
      calc 1 - (d i₀ : ℤ) * b
          = (1 - ((d i₀ : ℤ) * b + (q ^ β : ℤ) * Int.gcdB (d i₀ : ℤ) (q ^ β : ℤ))) +
              (q ^ β : ℤ) * Int.gcdB (d i₀ : ℤ) (q ^ β : ℤ) := by ring
        _ = (q ^ β : ℤ) * Int.gcdB (d i₀ : ℤ) (q ^ β : ℤ) := by rw [← hab, sub_self, zero_add]
    let w₀ : ℤ := b * (L - R)
    have hw₀_mod : (d i₀ : ℤ) * w₀ ≡ L - R [ZMOD (q ^ β : ℤ)] := by
      dsimp only [w₀]; rw [← mul_assoc]; simpa only [one_mul] using hb_mod.mul_right (L - R)
    have hw₀_ndvd : ¬ (q : ℤ) ∣ w₀ := fun hdvd ↦ by
      have hmodq := hw₀_mod.of_dvd (dvd_pow_self (q : ℤ) hβ)
      have hadd := dvd_add (Int.modEq_iff_dvd.mp hmodq) (dvd_mul_of_dvd_right hdvd (d i₀ : ℤ))
      rw [sub_add_cancel] at hadd
      exact hnotL (by simpa using dvd_add hadd hR_dvd)
    refine ⟨fun i _ ↦ if i = i₀ then w₀ else 1, fun i _ ↦ ?_, ?_⟩
    · by_cases hi : i = i₀ <;> simp [hi, hw₀_ndvd, hnot1]
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      have hi₀_sum : (∑ s : Fin (m i₀), (d i₀ : ℤ) * (if i₀ = i₀ then w₀ else 1)) =
          (d i₀ : ℤ) * w₀ := by
        let e1 : Fin 1 ≃ Fin (m i₀) := finCongr hmi₀_eq1.symm
        rw [← Fintype.sum_equiv e1 _ _ (fun _ ↦ rfl), Fin.sum_univ_one]; simp
      have her_sum : (∑ i ∈ Finset.univ.erase i₀, ∑ s : Fin (m i),
          (d i : ℤ) * (if i = i₀ then w₀ else 1)) = R :=
        Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun _ _ ↦ by
          simp [Finset.ne_of_mem_erase hi]
      rw [hi₀_sum, her_sum]
      exact (hw₀_mod.add_right R).trans (by rw [sub_add_cancel])

private lemma fiber_two_target_spec {n : ℕ} {D : Finset ℕ} {d' : ℕ}
    (h : 2 ≤ (privatePrimes n D d').card ∨
      ∃ q ∈ privatePrimes n D d', 1 < padicValNat q n ∧ ∀ y ∈ D, y ≠ d' → q ^ 2 ∣ y) :
    ∃ f : ℕ → ℤ, ∀ {m : ℕ} (x : Fin m → ℤ) (L : ℤ),
      (∀ s, Int.gcd (x s) n ∈ (D : Set ℕ)) →
      (∑ s, (x s : ZMod n)) = (L : ZMod n) →
      (∀ q ∈ privatePrimes n D d', L ≡ f q [ZMOD (q ^ padicValNat q n : ℤ)]) →
      2 ≤ (stepFiber n x d').card := by
  classical
  rcases h with hcard | ⟨q, hq, hα, hsq⟩
  · obtain ⟨q₁, hq₁, q₂, hq₂, hne⟩ := Finset.one_lt_card.mp hcard
    refine ⟨fun q ↦ if q = q₁ then 0 else 1, fun x L hgcd hsum hL ↦ ?_⟩
    have hq₁_pf := (mem_privatePrimes_iff.mp hq₁).1
    have hq₂_pf := (mem_privatePrimes_iff.mp hq₂).1
    have hL₁ : (q₁ : ℤ) ∣ L := modEq_zero_dvd (padicValNat_pos_of_pf hq₁_pf)
      (by simpa using hL q₁ hq₁)
    have hL₂ : ¬ (q₂ : ℤ) ∣ L := modEq_one_not_dvd (Nat.prime_of_mem_primeFactors hq₂_pf)
      (padicValNat_pos_of_pf hq₂_pf) (by simpa [hne.symm] using hL q₂ hq₂)
    have hne1 := stepFiber_card_ne_one_of_dvd hgcd hsum hq₁ hL₁
    have hge1 := stepFiber_card_ge_one_of_not_dvd hgcd hsum hq₂ hL₂
    omega
  · refine ⟨fun r ↦ (r : ℤ), fun x L hgcd hsum hL ↦ ?_⟩
    exact stepFiber_card_ge_two_of_sq hgcd hsum hq hα hsq (hL q hq)

/-- Exact characterization for odd `n`: if `D ⊆ n.properDivisors` is connected and every `d ∈ D`
admits at least one private prime, then `(icgGraph n D).diam = 2 * D.card` if and only if
`SubRankOddTwoMulCond n D` holds. -/
theorem diam_icgGraph_eq_two_mul_iff_of_odd {n : ℕ} (hn : 2 ≤ n) [NeZero n] (hodd : Odd n)
    {D : Finset ℕ} (hD : D ⊆ n.properDivisors) (hconn : (icgGraph n (D : Set ℕ)).Connected)
    (hpriv : ∀ d ∈ D, (privatePrimes n D d).Nonempty) :
    (icgGraph n (D : Set ℕ)).diam = 2 * D.card ↔ SubRankOddTwoMulCond n D := by
  classical
  let t := D.card
  let e : Fin t ≃ D := D.equivFin.symm
  let d : Fin t → ℕ := fun i ↦ (e i).1
  have hd_inj : Function.Injective d := Subtype.val_injective.comp e.injective
  have hd_img : Finset.univ.image d = D := by
    ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, d]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e i).2, fun hx ↦ ⟨e.symm ⟨x, hx⟩, by simp⟩⟩
  have hle_diam : (icgGraph n (D : Set ℕ)).diam ≤ 2 * D.card :=
    diam_icgGraph_le_two_mul_of_odd hn hodd hD hconn hd_img
  constructor
  · intro hdiam
    by_contra hnot
    rw [subRankOddTwoMulCond_iff] at hnot; push Not at hnot
    obtain ⟨d₀, hd₀_mem, hlt2, hnot_sq⟩ := hnot
    obtain ⟨i₀, _, hd_i₀⟩ := Finset.mem_image.mp (hd_img.symm ▸ hd₀_mem)
    obtain ⟨q₀, hq₀_priv⟩ := hpriv d₀ hd₀_mem
    have hcard1 : (privatePrimes n D d₀).card = 1 := by
      have : 0 < (privatePrimes n D d₀).card := Finset.card_pos.mpr ⟨q₀, hq₀_priv⟩
      omega
    obtain ⟨q', hq'_eq⟩ := Finset.card_eq_one.mp hcard1
    have hq'_eq_q₀ : q₀ = q' := Finset.mem_singleton.mp (hq'_eq ▸ hq₀_priv)
    subst hq'_eq_q₀
    have ht_pos : 1 ≤ t := Finset.card_pos.mpr ⟨d₀, hd₀_mem⟩
    have hdiam_le : (icgGraph n (D : Set ℕ)).diam ≤ 2 * t - 1 := by
      rw [diam_icgGraph_le_iff_forall_dist_zero_le hconn]; intro l
      let L : ℤ := (l.val : ℤ)
      rw [← ZMod.natCast_zmod_val l, ← Int.cast_natCast l.val]
      let m : Fin t → ℕ := fun i ↦
        if i = i₀ then (if (q₀ : ℤ) ∣ L then 0 else 1) else 2
      have hm_sum : ∑ i : Fin t, m i ≤ 2 * t - 1 := by
        rw [← Finset.add_sum_erase _ m (Finset.mem_univ i₀)]
        have her : ∑ i ∈ Finset.univ.erase i₀, m i = 2 * (t - 1) := by
          have heq : ∑ i ∈ Finset.univ.erase i₀, m i = ∑ _i ∈ Finset.univ.erase i₀, 2 :=
            Finset.sum_congr rfl fun i hi ↦ by simp [m, Finset.ne_of_mem_erase hi]
          rw [heq, Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ i₀),
            Finset.card_fin]; omega
        have hi₀_le : m i₀ ≤ 1 := by dsimp only [m]; split_ifs <;> omega
        omega
      refine (dist_zero_le_sum_of_forall_primeFactors hn hD hd_img m L fun q hq ↦ ?_).trans hm_sum
      have hpr := Nat.prime_of_mem_primeFactors hq
      have hq_gt2 : 2 < q := by
        rcases eq_or_lt_of_le hpr.two_le with rfl | hgt
        · exfalso; have := Nat.dvd_of_mem_primeFactors hq; obtain ⟨r, hr⟩ := hodd; omega
        · exact hgt
      by_cases hqq₀ : q = q₀
      · subst hqq₀
        have hfilt : Finset.univ.filter (fun i : Fin t ↦ ¬ q ∣ d i) = {i₀} := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          refine ⟨fun hnd ↦ ?_, fun h ↦ h ▸ hd_i₀ ▸ (mem_privatePrimes_iff.mp hq₀_priv).2.1⟩
          by_contra hii₀
          exact hnd ((mem_privatePrimes_iff.mp hq₀_priv).2.2 (d i) (e i).2
            (hd_i₀ ▸ hd_inj.ne hii₀))
        by_cases hqL : (q : ℤ) ∣ L
        · rcases eq_or_lt_of_le (padicValNat_pos_of_pf hq) with hα1 | hα_gt1
          · exact exists_local_mul_zero_or_one hpr d m L
              (Or.inl ⟨by rw [hfilt]; simp [m, hqL], hα1.symm, hqL⟩)
          · obtain ⟨d₁, hd₁_mem, hd₁_ne, hnsq⟩ := hnot_sq q hq₀_priv hα_gt1
            obtain ⟨i₁, _, hd_i₁⟩ := Finset.mem_image.mp (hd_img.symm ▸ hd₁_mem)
            have hi₁_ne : i₁ ≠ i₀ := fun heq ↦ hd₁_ne (hd_i₁.symm.trans (heq ▸ hd_i₀))
            have hq_d₁ : q ∣ d i₁ :=
              (mem_privatePrimes_iff.mp hq₀_priv).2.2 (d i₁) (e i₁).2 (hd_i₀ ▸ hd_inj.ne hi₁_ne)
            have hndvd_div := not_dvd_div_of_dvd_not_sq hq_d₁ (hd_i₁ ▸ hnsq)
            obtain ⟨L', hL'⟩ := hqL
            rw [hL']
            refine exists_local_mul_scaled hq d m L' (fun i hmi ↦ ?_)
              (exists_local_mul_of_odd_prime_two_le hpr hq_gt2 (fun i ↦ d i / q) m L' ?_)
            · have hii₀ : i ≠ i₀ := fun heq ↦ by subst heq; simp [m, hL'] at hmi
              exact (mem_privatePrimes_iff.mp hq₀_priv).2.2 (d i) (e i).2
                (hd_i₀ ▸ hd_inj.ne hii₀)
            · have hmi₁ : m i₁ = 2 := by simp [m, hi₁_ne]
              exact hmi₁ ▸ Finset.single_le_sum (f := m) (fun _ _ ↦ Nat.zero_le _)
                (Finset.mem_filter.mpr ⟨Finset.mem_univ i₁, hndvd_div⟩)
        · exact exists_local_mul_zero_or_one hpr d m L
            (Or.inr ⟨by rw [hfilt]; simp [m, hqL], hqL⟩)
      · have hnot_priv : q ∉ privatePrimes n D d₀ := fun hm ↦
          hqq₀ (Finset.mem_singleton.mp (hq'_eq ▸ hm))
        obtain ⟨i₁, hi₁_ne, hndvd₁⟩ : ∃ i₁ : Fin t, i₁ ≠ i₀ ∧ ¬ q ∣ d i₁ := by
          by_contra hall; push Not at hall
          obtain ⟨i₂, hi₂⟩ := exists_not_dvd_of_connected hn hD hconn hd_img hq
          have hi₂_eq : i₂ = i₀ := by by_contra hne; exact hi₂ (hall i₂ hne)
          refine hnot_priv (mem_privatePrimes_iff.mpr
            ⟨hq, hd_i₀ ▸ hi₂_eq ▸ hi₂, fun d' hd' hne ↦ ?_⟩)
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (hd_img.symm ▸ hd')
          exact hall j fun hj ↦ hne (hj ▸ hd_i₀)
        refine exists_local_mul_of_odd_prime_two_le hpr hq_gt2 d m L ?_
        have hmi₁ : m i₁ = 2 := by simp [m, hi₁_ne]
        exact hmi₁ ▸ Finset.single_le_sum (f := m) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ i₁, hndvd₁⟩)
    omega
  · intro hcond
    apply le_antisymm hle_diam
    have hf_ex : ∀ d' : ℕ, ∃ f : ℕ → ℤ, d' ∈ D →
        ∀ {m : ℕ} (x : Fin m → ℤ) (L : ℤ),
          (∀ s, Int.gcd (x s) n ∈ (D : Set ℕ)) →
          (∑ s, (x s : ZMod n)) = (L : ZMod n) →
          (∀ q ∈ privatePrimes n D d', L ≡ f q [ZMOD (q ^ padicValNat q n : ℤ)]) →
          2 ≤ (stepFiber n x d').card := fun d' ↦ by
      by_cases hd' : d' ∈ D
      · obtain ⟨f, hf⟩ := fiber_two_target_spec (hcond d' hd')
        exact ⟨f, fun _ ↦ hf⟩
      · exact ⟨fun _ ↦ 0, fun h ↦ False.elim (hd' h)⟩
    choose f hf using hf_ex
    let target : ℕ → ℤ := fun q ↦
      if h : ∃ d' ∈ D, q ∈ privatePrimes n D d' then f h.choose q else 1
    obtain ⟨L, hL⟩ := exists_int_modEq_primeFactors (by omega : 0 < n) target
    refine (le_dist_zero_of_forall_lt_int_steps hconn (l := (L : ZMod n))
      fun m hm x hgcd hsum ↦ ?_).trans
      (dist_le_diam (connected_iff_ediam_ne_top.mp hconn))
    have hfib : ∀ d' ∈ D, 2 ≤ (stepFiber n x d').card := fun d' hd' ↦
      hf d' hd' x L hgcd hsum fun q hq ↦ by
        have hLq := hL q (mem_privatePrimes_iff.mp hq).1
        have htarget : target q = f d' q := by
          dsimp only [target]
          split_ifs with hex'
          · have heq_y : hex'.choose = d' := by
              by_contra hne
              exact Finset.disjoint_left.mp (disjoint_privatePrimes_of_ne n hd' hne)
                hex'.choose_spec.2 hq
            rw [heq_y]
          · exact False.elim (hex' ⟨d', hd', hq⟩)
        rwa [htarget] at hLq
    have hsum_ge : 2 * D.card ≤ ∑ d' ∈ D, (stepFiber n x d').card := by
      simpa [mul_comm] using Finset.sum_le_sum hfib
    rw [sum_card_stepFiber hgcd] at hsum_ge
    omega

private lemma le_two_mul_add_one_sub_rank_core {n : ℕ} (hn : 2 ≤ n) [NeZero n]
    (heven : Even n) {D : Finset ℕ} (hD : D ⊆ n.properDivisors)
    (hconn : (icgGraph n (D : Set ℕ)).Connected) {d : Fin D.card → ℕ}
    (hd_img : Finset.univ.image d = D) (hd_inj : Function.Injective d)
    (d₀ : D) (i₀ : Fin D.card) (hd_i₀ : d i₀ = d₀.1)
    {q₀ : ℕ} (hq₀_priv : q₀ ∈ privatePrimes n D d₀.1) (hq₀2 : q₀ ≠ 2)
    (hq'_eq : privatePrimes n D d₀.1 = {q₀})
    (hnot_sq : ∀ q ∈ privatePrimes n D d₀.1, 1 < padicValNat q n →
      ∃ d₁ ∈ D, d₁ ≠ d₀.1 ∧ ¬ q ^ 2 ∣ d₁) :
    (icgGraph n (D : Set ℕ)).diam ≤ 2 * D.card := by
  classical
  let t := D.card
  have hd_e : ∀ i, d i ∈ D := fun i ↦ by
    rw [← hd_img]; exact Finset.mem_image_of_mem d (Finset.mem_univ i)
  have h2_pf : 2 ∈ n.primeFactors := by
    obtain ⟨r, hr⟩ := heven; exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two, ⟨r, by omega⟩, by omega⟩
  rw [diam_icgGraph_le_iff_forall_dist_zero_le hconn]; intro l
  let L : ℤ := (l.val : ℤ)
  rw [← ZMod.natCast_zmod_val l, ← Int.cast_natCast l.val]
  let A₂ := Finset.univ.filter (fun i : Fin t ↦ ¬ 2 ∣ d i)
  have hq₀_pr := Nat.prime_of_mem_primeFactors (mem_privatePrimes_iff.mp hq₀_priv).1
  have hq₀_gt2 : 2 < q₀ := by have := hq₀_pr.two_le; omega
  have hex_i₂ : ∃ i₂ ∈ A₂, i₂ ≠ i₀ := by
    by_contra hall; push Not at hall
    obtain ⟨i₂, hi₂⟩ := exists_not_dvd_of_connected hn hD hconn hd_img h2_pf
    have hi₂_eq : i₂ = i₀ := hall i₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ i₂, hi₂⟩)
    have h2_priv : 2 ∈ privatePrimes n D d₀.1 := by
      refine mem_privatePrimes_iff.mpr ⟨h2_pf, hd_i₀ ▸ hi₂_eq ▸ hi₂, fun d' hd' hne ↦ ?_⟩
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (hd_img.symm ▸ hd')
      by_contra hnd2
      exact hne (hall j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hnd2⟩) ▸ hd_i₀)
    rw [hq'_eq, Finset.mem_singleton] at h2_priv
    exact hq₀2 h2_priv.symm
  obtain ⟨i₂, hi₂_A₂, hi₂_ne⟩ := hex_i₂
  have ht_ge2 : 2 ≤ t :=
    Finset.one_lt_card.mpr ⟨d i₂, hd_e i₂, d i₀, hd_e i₀, hd_inj.ne hi₂_ne⟩
  let m' : Fin t → ℕ := fun i ↦ if i = i₀ then (if (q₀ : ℤ) ∣ L then 0 else 1) else 2
  have hm'_sum : ∑ i : Fin t, m' i ≤ 2 * t - 1 := by
    rw [← Finset.add_sum_erase _ m' (Finset.mem_univ i₀)]
    have her : ∑ i ∈ Finset.univ.erase i₀, m' i = 2 * (t - 1) := by
      have heq : ∑ i ∈ Finset.univ.erase i₀, m' i = ∑ _i ∈ Finset.univ.erase i₀, 2 :=
        Finset.sum_congr rfl fun i hi ↦ by simp [m', Finset.ne_of_mem_erase hi]
      rw [heq, Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ i₀),
        Finset.card_fin]
      dsimp only [t]; omega
    have hi₀_le : m' i₀ ≤ 1 := by dsimp only [m']; split_ifs <;> omega
    rw [her]; omega
  let U₂' := ∑ i ∈ A₂, m' i
  have hU₂'_ge2 : 2 ≤ U₂' := by
    have : m' i₂ = 2 := by simp [m', hi₂_ne]
    exact this ▸ Finset.single_le_sum (f := m') (fun _ _ ↦ Nat.zero_le _) hi₂_A₂
  let m : Fin t → ℕ :=
    if L ≡ (U₂' : ℤ) [ZMOD 2] then m' else Function.update m' i₂ 3
  have hm_i₀ : m i₀ = m' i₀ := by
    dsimp only [m]; split_ifs
    · rfl
    · exact Function.update_of_ne hi₂_ne.symm 3 m'
  have hm_ge2 : ∀ i ≠ i₀, 2 ≤ m i := fun i hne ↦ by
    dsimp only [m]; split_ifs
    · simp [m', hne]
    · by_cases hi : i = i₂ <;> simp [hi, m', hne]
  have hm_sum : ∑ i : Fin t, m i ≤ 2 * t := by
    dsimp only [m]; split_ifs
    · omega
    · have hup : (∑ j : Fin t, Function.update m' i₂ 3 j) + m' i₂ =
          (∑ j : Fin t, m' j) + 3 := by
        rw [← Finset.add_sum_erase _ (Function.update m' i₂ 3) (Finset.mem_univ i₂),
          ← Finset.add_sum_erase _ m' (Finset.mem_univ i₂), Function.update_self]
        have heq : ∑ j ∈ Finset.univ.erase i₂, Function.update m' i₂ 3 j =
            ∑ j ∈ Finset.univ.erase i₂, m' j :=
          Finset.sum_congr rfl fun j hj ↦
            Function.update_of_ne (Finset.ne_of_mem_erase hj) 3 m'
        rw [heq]; omega
      have hmi₂ : m' i₂ = 2 := by simp [m', hi₂_ne]
      omega
  refine (dist_zero_le_sum_of_forall_primeFactors hn hD hd_img m L fun q hq ↦ ?_).trans
    hm_sum
  have hpr := Nat.prime_of_mem_primeFactors hq
  rcases eq_or_lt_of_le hpr.two_le with rfl | hq_gt2
  · refine exists_local_mul_of_two_parity d m L (Or.inl ?_)
    change 2 ≤ (∑ i ∈ A₂, m i) ∧ L ≡ ((∑ i ∈ A₂, m i : ℕ) : ℤ) [ZMOD 2]
    by_cases hpar : L ≡ (U₂' : ℤ) [ZMOD 2]
    · simp only [m, hpar, ↓reduceIte]; exact ⟨hU₂'_ge2, hpar⟩
    · simp only [m, hpar, ↓reduceIte]
      have hUA : (∑ j ∈ A₂, Function.update m' i₂ 3 j) + m' i₂ = U₂' + 3 := by
        have hA1 := Finset.add_sum_erase A₂ (Function.update m' i₂ 3) hi₂_A₂
        have hA2 := Finset.add_sum_erase A₂ m' hi₂_A₂
        have heq : ∑ j ∈ A₂.erase i₂, Function.update m' i₂ 3 j = ∑ j ∈ A₂.erase i₂, m' j :=
          Finset.sum_congr rfl fun j hj ↦
            Function.update_of_ne (Finset.ne_of_mem_erase hj) 3 m'
        dsimp only [U₂']
        rw [← hA1, ← hA2, Function.update_self, heq]
        omega
      have hmi₂ : m' i₂ = 2 := by simp [m', hi₂_ne]
      have hUA_eq : (∑ j ∈ A₂, Function.update m' i₂ 3 j) = U₂' + 1 := by omega
      rw [hUA_eq]
      refine ⟨by omega, ?_⟩
      rw [Nat.cast_add, Nat.cast_one, Int.modEq_iff_dvd]
      have hndvd : ¬ (2 : ℤ) ∣ (U₂' : ℤ) - L := fun hd ↦ hpar (Int.modEq_iff_dvd.mpr hd)
      have hnz : ((U₂' : ℤ) - L) % 2 ≠ 0 := fun hz ↦ hndvd (Int.dvd_of_emod_eq_zero hz)
      exact ⟨((U₂' : ℤ) + 1 - L) / 2, by omega⟩
  · by_cases hqq₀ : q = q₀
    · subst hqq₀
      have hfilt : Finset.univ.filter (fun i : Fin t ↦ ¬ q ∣ d i) = {i₀} := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        refine ⟨fun hnd ↦ ?_, fun h ↦ h ▸ hd_i₀ ▸ (mem_privatePrimes_iff.mp hq₀_priv).2.1⟩
        by_contra hii₀
        exact hnd ((mem_privatePrimes_iff.mp hq₀_priv).2.2 (d i) (hd_e i)
          (hd_i₀ ▸ hd_inj.ne hii₀))
      by_cases hqL : (q : ℤ) ∣ L
      · rcases eq_or_lt_of_le (padicValNat_pos_of_pf hq) with hα1 | hα_gt1
        · exact exists_local_mul_zero_or_one hpr d m L
            (Or.inl ⟨by rw [hfilt, Finset.sum_singleton, hm_i₀]; simp [m', hqL],
              hα1.symm, hqL⟩)
        · obtain ⟨d₁, hd₁_mem, hd₁_ne, hnsq⟩ := hnot_sq q hq₀_priv hα_gt1
          obtain ⟨i₁, _, hd_i₁⟩ := Finset.mem_image.mp (hd_img.symm ▸ hd₁_mem)
          have hi₁_ne : i₁ ≠ i₀ := fun heq ↦ hd₁_ne (hd_i₁.symm.trans (heq ▸ hd_i₀))
          have hq_d₁ : q ∣ d i₁ :=
            (mem_privatePrimes_iff.mp hq₀_priv).2.2 (d i₁) (hd_e i₁)
              (hd_i₀ ▸ hd_inj.ne hi₁_ne)
          have hndvd_div := not_dvd_div_of_dvd_not_sq hq_d₁ (hd_i₁ ▸ hnsq)
          obtain ⟨L', hL'⟩ := hqL
          rw [hL']
          refine exists_local_mul_scaled hq d m L' (fun i hmi ↦ ?_)
            (exists_local_mul_of_odd_prime_two_le hpr hq_gt2 (fun i ↦ d i / q) m L' ?_)
          · have hii₀ : i ≠ i₀ := fun heq ↦ by
              subst heq; rw [hm_i₀] at hmi; simp [m', hL'] at hmi
            exact (mem_privatePrimes_iff.mp hq₀_priv).2.2 (d i) (hd_e i)
              (hd_i₀ ▸ hd_inj.ne hii₀)
          · exact (hm_ge2 i₁ hi₁_ne).trans (Finset.single_le_sum (f := m)
              (fun _ _ ↦ Nat.zero_le _)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ i₁, hndvd_div⟩))
      · exact exists_local_mul_zero_or_one hpr d m L
          (Or.inr ⟨by rw [hfilt, Finset.sum_singleton, hm_i₀]; simp [m', hqL], hqL⟩)
    · have hnot_priv : q ∉ privatePrimes n D d₀.1 := fun hm ↦
        hqq₀ (Finset.mem_singleton.mp (hq'_eq ▸ hm))
      obtain ⟨i₁, hi₁_ne, hndvd₁⟩ : ∃ i₁ : Fin t, i₁ ≠ i₀ ∧ ¬ q ∣ d i₁ := by
        by_contra hall; push Not at hall
        obtain ⟨i₃, hi₃⟩ := exists_not_dvd_of_connected hn hD hconn hd_img hq
        have hi₃_eq : i₃ = i₀ := by by_contra hne; exact hi₃ (hall i₃ hne)
        refine hnot_priv (mem_privatePrimes_iff.mpr
          ⟨hq, hd_i₀ ▸ hi₃_eq ▸ hi₃, fun d' hd' hne ↦ ?_⟩)
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (hd_img.symm ▸ hd')
        exact hall j fun hj ↦ hne (hj ▸ hd_i₀)
      exact exists_local_mul_of_odd_prime_two_le hpr hq_gt2 d m L
        ((hm_ge2 i₁ hi₁_ne).trans (Finset.single_le_sum (f := m) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ i₁, hndvd₁⟩)))

/-- Exact characterization for even `n`: if `D ⊆ n.properDivisors` is connected and every `d ∈ D`
admits at least one private prime, then `(icgGraph n D).diam = 2 * D.card + 1` if and only if
`SubRankEvenTwoMulAddOneCond n D` holds. -/
theorem diam_icgGraph_eq_two_mul_add_one_iff_of_even {n : ℕ} (hn : 2 ≤ n) [NeZero n]
    (heven : Even n) {D : Finset ℕ} (hD : D ⊆ n.properDivisors)
    (hconn : (icgGraph n (D : Set ℕ)).Connected)
    (hpriv : ∀ d ∈ D, (privatePrimes n D d).Nonempty) :
    (icgGraph n (D : Set ℕ)).diam = 2 * D.card + 1 ↔ SubRankEvenTwoMulAddOneCond n D := by
  classical
  let t := D.card
  let e : Fin t ≃ D := D.equivFin.symm
  let d : Fin t → ℕ := fun i ↦ (e i).1
  have hd_inj : Function.Injective d := Subtype.val_injective.comp e.injective
  have hd_img : Finset.univ.image d = D := by
    ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, d]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e i).2, fun hx ↦ ⟨e.symm ⟨x, hx⟩, by simp⟩⟩
  have hle_diam : (icgGraph n (D : Set ℕ)).diam ≤ 2 * D.card + 1 :=
    diam_icgGraph_le_two_mul_add_one_of_even hn heven hD hconn hd_img
  have h2_pf : 2 ∈ n.primeFactors := by
    obtain ⟨r, hr⟩ := heven; exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two, ⟨r, by omega⟩, by omega⟩
  constructor
  · intro hdiam
    by_contra hnot
    rw [subRankEvenTwoMulAddOneCond_iff] at hnot; push Not at hnot
    obtain ⟨d₀, hd₀_mem, hlt2, hnot_sq⟩ := hnot
    obtain ⟨i₀, _, hd_i₀⟩ := Finset.mem_image.mp (hd_img.symm ▸ hd₀_mem)
    obtain ⟨q₀, hq₀_priv⟩ := hpriv d₀ hd₀_mem
    have hcard1 : (privatePrimes n D d₀).card = 1 := by
      have : 0 < (privatePrimes n D d₀).card := Finset.card_pos.mpr ⟨q₀, hq₀_priv⟩
      omega
    obtain ⟨q', hq'_eq⟩ := Finset.card_eq_one.mp hcard1
    have hq'_eq_q₀ : q₀ = q' := Finset.mem_singleton.mp (hq'_eq ▸ hq₀_priv)
    subst hq'_eq_q₀
    have hdiam_le : (icgGraph n (D : Set ℕ)).diam ≤ 2 * t := by
      by_cases hq₀2 : q₀ = 2
      · subst hq₀2
        rw [diam_icgGraph_le_iff_forall_dist_zero_le hconn]; intro l
        let L : ℤ := (l.val : ℤ)
        rw [← ZMod.natCast_zmod_val l, ← Int.cast_natCast l.val]
        let A₂ := Finset.univ.filter (fun i : Fin t ↦ ¬ 2 ∣ d i)
        have hA₂_eq : A₂ = {i₀} := by
          ext i; simp only [A₂, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          refine ⟨fun hnd ↦ ?_, fun h ↦ h ▸ hd_i₀ ▸ (mem_privatePrimes_iff.mp hq₀_priv).2.1⟩
          by_contra hii₀
          exact hnd ((mem_privatePrimes_iff.mp hq₀_priv).2.2 (d i) (e i).2
            (hd_i₀ ▸ hd_inj.ne hii₀))
        let m : Fin t → ℕ := fun i ↦ if i = i₀ then (if (2 : ℤ) ∣ L then 2 else 1) else 2
        have hm_sum : ∑ i : Fin t, m i ≤ 2 * t := by
          calc
            ∑ i : Fin t, m i ≤ ∑ _i : Fin t, 2 := Finset.sum_le_sum fun i _ ↦ by
              dsimp only [m]; split_ifs <;> omega
            _ = 2 * t := by simp [mul_comm]
        refine (dist_zero_le_of_multiplicity_spec hn hD hd_img m L (fun _ ↦ ?_)
          fun q hq hq2 ↦ ?_).trans hm_sum
        · rw [show Finset.univ.filter (fun i : Fin t ↦ ¬ 2 ∣ d i) = {i₀} from hA₂_eq,
            Finset.sum_singleton]
          by_cases h2L : (2 : ℤ) ∣ L
          · exact Or.inl ⟨by simp [m, h2L], modEq_two_of_dvd_iff' (by simp [m, h2L])⟩
          · exact Or.inr (Or.inl ⟨by simp [m, h2L], h2L⟩)
        · have hnot_priv : q ∉ privatePrimes n D d₀ := fun hm ↦
            hq2.ne' (Finset.mem_singleton.mp (hq'_eq ▸ hm))
          obtain ⟨i₁, hi₁_ne, hndvd₁⟩ : ∃ i₁ : Fin t, i₁ ≠ i₀ ∧ ¬ q ∣ d i₁ := by
            by_contra hall; push Not at hall
            obtain ⟨i₂, hi₂⟩ := exists_not_dvd_of_connected hn hD hconn hd_img hq
            have hi₂_eq : i₂ = i₀ := by by_contra hne; exact hi₂ (hall i₂ hne)
            refine hnot_priv (mem_privatePrimes_iff.mpr
              ⟨hq, hd_i₀ ▸ hi₂_eq ▸ hi₂, fun d' hd' hne ↦ ?_⟩)
            obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (hd_img.symm ▸ hd')
            exact hall j fun hj ↦ hne (hj ▸ hd_i₀)
          have hmi₁ : m i₁ = 2 := by simp [m, hi₁_ne]
          exact Or.inl (hmi₁ ▸ Finset.single_le_sum (f := m) (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ i₁, hndvd₁⟩))
      · refine le_two_mul_add_one_sub_rank_core hn heven hD hconn hd_img hd_inj
          ⟨d₀, hd₀_mem⟩ i₀ hd_i₀ hq₀_priv hq₀2 hq'_eq fun q hq hα ↦ ?_
        have hq_eq : q = q₀ := Finset.mem_singleton.mp (hq'_eq ▸ hq)
        exact hnot_sq q hq (hq_eq ▸ hq₀2) hα
    omega
  · intro hcond
    apply le_antisymm hle_diam
    let A₂ := D.filter (fun d' ↦ ¬ 2 ∣ d')
    have hA₂_ne : A₂.Nonempty := by
      obtain ⟨i₁, hi₁⟩ := exists_not_dvd_of_connected hn hD hconn hd_img h2_pf
      exact ⟨d i₁, Finset.mem_filter.mpr ⟨(e i₁).2, hi₁⟩⟩
    have hf_ex : ∀ d' : ℕ, ∃ f : ℕ → ℤ, d' ∈ D → 2 ∉ privatePrimes n D d' →
        ∀ {m : ℕ} (x : Fin m → ℤ) (L : ℤ),
          (∀ s, Int.gcd (x s) n ∈ (D : Set ℕ)) →
          (∑ s, (x s : ZMod n)) = (L : ZMod n) →
          (∀ q ∈ privatePrimes n D d', L ≡ f q [ZMOD (q ^ padicValNat q n : ℤ)]) →
          2 ≤ (stepFiber n x d').card := fun d' ↦ by
      by_cases hd' : d' ∈ D
      · have hor : 2 ≤ (privatePrimes n D d').card ∨
            ∃ q ∈ privatePrimes n D d', 1 < padicValNat q n ∧ ∀ y ∈ D, y ≠ d' → q ^ 2 ∣ y :=
          (hcond d' hd').imp id fun ⟨q, hq, _, hα, hsq⟩ ↦ ⟨q, hq, hα, hsq⟩
        obtain ⟨f, hf⟩ := fiber_two_target_spec hor
        exact ⟨f, fun _ _ ↦ hf⟩
      · exact ⟨fun _ ↦ 0, fun h ↦ False.elim (hd' h)⟩
    choose f hf using hf_ex
    by_cases h2_priv_ex : ∃ d₂ ∈ D, 2 ∈ privatePrimes n D d₂
    · obtain ⟨d₂, hd₂_D, h2_d₂⟩ := h2_priv_ex
      have hcard_d₂ : 2 ≤ (privatePrimes n D d₂).card := by
        rcases hcond d₂ hd₂_D with hge2 | ⟨q, hq, hqne2, _⟩
        · exact hge2
        · exact Finset.one_lt_card.mpr ⟨q, hq, 2, h2_d₂, hqne2⟩
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hcard_d₂
      obtain ⟨q₂, hq₂_priv, hq₂_ne2⟩ : ∃ q₂ ∈ privatePrimes n D d₂, q₂ ≠ 2 := by
        by_cases ha2 : a = 2
        · exact ⟨b, hb, ha2 ▸ hab.symm⟩
        · exact ⟨a, ha, ha2⟩
      let target : ℕ → ℤ := fun q ↦
        if q = 2 then 1
        else if q = q₂ then 0
        else if h : ∃ d' ∈ D, q ∈ privatePrimes n D d' then f h.choose q else 1
      obtain ⟨L, hL⟩ := exists_int_modEq_primeFactors (by omega : 0 < n) target
      have hL_odd : ¬ (2 : ℤ) ∣ L := modEq_one_not_dvd Nat.prime_two
        (padicValNat_pos_of_pf h2_pf) (by simpa [target] using hL 2 h2_pf)
      have hq₂_pf := (mem_privatePrimes_iff.mp hq₂_priv).1
      have hq₂_L : (q₂ : ℤ) ∣ L := modEq_zero_dvd (padicValNat_pos_of_pf hq₂_pf)
        (by simpa [target, hq₂_ne2] using hL q₂ hq₂_pf)
      refine (le_dist_zero_of_forall_lt_int_steps hconn (l := (L : ZMod n))
        fun m hm x hgcd hsum ↦ ?_).trans
        (dist_le_diam (connected_iff_ediam_ne_top.mp hconn))
      have hA₂_eq : A₂ = {d₂} := by
        ext y; simp only [A₂, Finset.mem_filter, Finset.mem_singleton]
        refine ⟨fun ⟨hy, hnd⟩ ↦ ?_, fun hy ↦ hy ▸ ⟨hd₂_D, (mem_privatePrimes_iff.mp h2_d₂).2.1⟩⟩
        by_contra hne
        exact hnd ((mem_privatePrimes_iff.mp h2_d₂).2.2 y hy hne)
      have hodd_d₂ : Odd (stepFiber n x d₂).card := by
        have hodd_A₂ := odd_sum_stepFiber_not_two_dvd heven hgcd hsum hL_odd
        change Odd (∑ d ∈ A₂, (stepFiber n x d).card) at hodd_A₂
        rwa [hA₂_eq, Finset.sum_singleton] at hodd_A₂
      have hne1_d₂ := stepFiber_card_ne_one_of_dvd hgcd hsum hq₂_priv hq₂_L
      have hge3_d₂ : 3 ≤ (stepFiber n x d₂).card := by
        obtain ⟨r, hr⟩ := hodd_d₂; omega
      have hother_ge2 : ∀ d' ∈ D.erase d₂, 2 ≤ (stepFiber n x d').card := fun d' hd' ↦ by
        have hd'_ne : d' ≠ d₂ := Finset.ne_of_mem_erase hd'
        have hd'_D : d' ∈ D := Finset.mem_of_mem_erase hd'
        have h2_not : 2 ∉ privatePrimes n D d' := fun h2' ↦
          Finset.disjoint_left.mp (disjoint_privatePrimes_of_ne n hd₂_D hd'_ne) h2' h2_d₂
        refine hf d' hd'_D h2_not x L hgcd hsum fun q hq ↦ ?_
        have hq_ne2 : q ≠ 2 := fun h ↦ h2_not (h ▸ hq)
        have hq_neq₂ : q ≠ q₂ := fun h ↦
          Finset.disjoint_left.mp (disjoint_privatePrimes_of_ne n hd₂_D hd'_ne)
            (h ▸ hq) hq₂_priv
        have hLq := hL q (mem_privatePrimes_iff.mp hq).1
        have htarget : target q = f d' q := by
          dsimp only [target]
          rw [ite_eq_right_iff.mpr fun h ↦ (hq_ne2 h).elim,
            ite_eq_right_iff.mpr fun h ↦ (hq_neq₂ h).elim]
          split_ifs with hex'
          · have heq_y : hex'.choose = d' := by
              by_contra hne
              exact Finset.disjoint_left.mp (disjoint_privatePrimes_of_ne n hd'_D hne)
                hex'.choose_spec.2 hq
            rw [heq_y]
          · exact False.elim (hex' ⟨d', hd'_D, hq⟩)
        rwa [htarget] at hLq
      have htot := sum_card_stepFiber hgcd
      rw [← Finset.add_sum_erase _ _ hd₂_D] at htot
      have her_ge : 2 * (D.card - 1) ≤ ∑ d' ∈ D.erase d₂, (stepFiber n x d').card := by
        have := Finset.sum_le_sum hother_ge2
        simpa [Finset.card_erase_of_mem hd₂_D, mul_comm] using this
      have hD_pos : 1 ≤ D.card := Finset.card_pos.mpr ⟨d₂, hd₂_D⟩
      omega
    · let target : ℕ → ℤ := fun q ↦
        if q = 2 then 1
        else if h : ∃ d' ∈ D, q ∈ privatePrimes n D d' then f h.choose q else 1
      obtain ⟨L, hL⟩ := exists_int_modEq_primeFactors (by omega : 0 < n) target
      have hL_odd : ¬ (2 : ℤ) ∣ L := modEq_one_not_dvd Nat.prime_two
        (padicValNat_pos_of_pf h2_pf) (by simpa [target] using hL 2 h2_pf)
      refine (le_dist_zero_of_forall_lt_int_steps hconn (l := (L : ZMod n))
        fun m hm x hgcd hsum ↦ ?_).trans
        (dist_le_diam (connected_iff_ediam_ne_top.mp hconn))
      have hall_ge2 : ∀ d' ∈ D, 2 ≤ (stepFiber n x d').card := fun d' hd' ↦ by
        have h2_not : 2 ∉ privatePrimes n D d' := fun h2' ↦ h2_priv_ex ⟨d', hd', h2'⟩
        refine hf d' hd' h2_not x L hgcd hsum fun q hq ↦ ?_
        have hq_ne2 : q ≠ 2 := fun h ↦ h2_not (h ▸ hq)
        have hLq := hL q (mem_privatePrimes_iff.mp hq).1
        have htarget : target q = f d' q := by
          dsimp only [target]
          split_ifs with h2 hex'
          · exact False.elim (hq_ne2 h2)
          · have heq_y : hex'.choose = d' := by
              by_contra hne
              exact Finset.disjoint_left.mp (disjoint_privatePrimes_of_ne n hd' hne)
                hex'.choose_spec.2 hq
            rw [heq_y]
          · exact False.elim (hex' ⟨d', hd', hq⟩)
        rwa [htarget] at hLq
      have hodd_A₂ := odd_sum_stepFiber_not_two_dvd heven hgcd hsum hL_odd
      have hA₂_ge : 2 * A₂.card ≤ ∑ d' ∈ A₂, (stepFiber n x d').card := by
        have hle := Finset.sum_le_sum fun d' (hd' : d' ∈ A₂) ↦
          hall_ge2 d' (Finset.mem_filter.mp hd').1
        rw [Finset.sum_const, smul_eq_mul, mul_comm] at hle
        exact hle
      have hA₂_strict : 2 * A₂.card + 1 ≤ ∑ d' ∈ A₂, (stepFiber n x d').card := by
        obtain ⟨r, hr⟩ := hodd_A₂
        have hneq : ∑ d' ∈ A₂, (stepFiber n x d').card ≠ 2 * A₂.card := by
          change ∑ d' ∈ A₂, (stepFiber n x d').card = 2 * r + 1 at hr
          omega
        omega
      have hB₂_ge : 2 * (D.filter (fun d' ↦ 2 ∣ d')).card ≤
          ∑ d' ∈ D.filter (fun d' ↦ 2 ∣ d'), (stepFiber n x d').card := by
        have hle := Finset.sum_le_sum fun d' (hd' : d' ∈ D.filter (fun d' ↦ 2 ∣ d')) ↦
          hall_ge2 d' (Finset.mem_filter.mp hd').1
        rw [Finset.sum_const, smul_eq_mul, mul_comm] at hle
        exact hle
      have hpart := Finset.sum_filter_add_sum_filter_not D (fun d' ↦ 2 ∣ d')
        (fun d' ↦ (stepFiber n x d').card)
      have hcard_part := Finset.card_filter_add_card_filter_not (fun d' ↦ 2 ∣ d') (s := D)
      rw [sum_card_stepFiber hgcd] at hpart
      change _ + ∑ d' ∈ A₂, (stepFiber n x d').card = m at hpart
      change _ + A₂.card = D.card at hcard_part
      omega

private lemma exists_other_fin_index {t : ℕ} (ht : 2 ≤ t) (i : Fin t) :
    ∃ j : Fin t, j ≠ i := by
  by_cases hi0 : i.val = 0
  · refine ⟨⟨1, ht⟩, fun heq ↦ ?_⟩
    have hv := congrArg Fin.val heq
    dsimp at hv; omega
  · refine ⟨⟨0, by omega⟩, fun heq ↦ ?_⟩
    have hv := congrArg Fin.val heq
    dsimp at hv; omega

private lemma sq_dvd_private_witness {n t : ℕ} (hn : 2 ≤ n) (ht2 : 2 ≤ t)
    {D : Finset ℕ} (hD : D ⊆ n.properDivisors) {d p : Fin t → ℕ}
    (hd_img : Finset.univ.image d = D) (hp_mem : ∀ i, p i ∈ n.primeFactors)
    (h_nondiv : ∀ i, ¬ p i ∣ d i) (h_div : ∀ i j, j ≠ i → p j ∣ d i)
    (h_sq : ∀ i j, j ≠ i → (p j) ^ 2 ∣ d i) (i : Fin t) :
    p i ∈ privatePrimes n D (d i) ∧ 1 < padicValNat (p i) n ∧
      ∀ d' ∈ D, d' ≠ d i → (p i) ^ 2 ∣ d' := by
  have hp_priv : p i ∈ privatePrimes n D (d i) := by
    refine mem_privatePrimes_iff.mpr ⟨hp_mem i, h_nondiv i, fun d' hd' hne ↦ ?_⟩
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (hd_img ▸ hd')
    exact h_div j i (fun hij ↦ hne (hij ▸ rfl))
  obtain ⟨j, hj_ne⟩ := exists_other_fin_index ht2 i
  have hsq_n : (p i) ^ 2 ∣ n := (h_sq j i hj_ne.symm).trans
    (Nat.mem_properDivisors.mp
      (hD (hd_img ▸ Finset.mem_image_of_mem d (Finset.mem_univ j)))).1
  have hpr := Nat.prime_of_mem_primeFactors (hp_mem i)
  have hα : 1 < padicValNat (p i) n := by
    rw [Nat.padicValNat_def, ← Nat.factorization_def n hpr]
    have := (hpr.pow_dvd_iff_le_factorization (by omega)).mp hsq_n; omega
  refine ⟨hp_priv, hα, fun d' hd' hne ↦ ?_⟩
  obtain ⟨j', _, rfl⟩ := Finset.mem_image.mp (hd_img ▸ hd')
  exact h_sq j' i fun hij ↦ hne (hij ▸ rfl)

private lemma privatePrimes_singleton_card_eq_primeFactors {n : ℕ} (hn : 2 ≤ n) [NeZero n]
    {D : Finset ℕ} (hD : D ⊆ n.properDivisors) (hconn : (icgGraph n (D : Set ℕ)).Connected)
    {d : ℕ} (hd : d ∈ D) (hcard1 : D.card = 1) :
    privatePrimes n D d = n.primeFactors := by
  obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hcard1
  have hD_eq : D = {d} := by
    have hmem : d ∈ ({u} : Finset ℕ) := hu ▸ hd
    rw [Finset.mem_singleton] at hmem
    simpa [hmem] using hu
  have hd1 : d = 1 := by
    simpa [hD_eq] using (icgGraph_connected_iff_gcd_eq_one hn hD).mp hconn
  ext q
  simp only [mem_privatePrimes_iff, hd1, hD_eq, Finset.mem_singleton, and_iff_left_iff_imp]
  intro hq
  exact ⟨(Nat.prime_of_mem_primeFactors hq).not_dvd_one,
    fun _ h1 h2 ↦ False.elim (h2 (hd1 ▸ h1))⟩

/-- Sufficiency of squared private-prime divisibility for `(icgGraph n D).diam = 2 * t` when
`Odd n` and `t < n.primeFactors.card`. -/
theorem diam_icgGraph_eq_two_mul_of_sq_dvd_odd {n t : ℕ} (hn : 2 ≤ n) [NeZero n]
    (ht_lt : t < n.primeFactors.card) (hodd : Odd n) {D : Finset ℕ}
    (hD : D ⊆ n.properDivisors) (hconn : (icgGraph n (D : Set ℕ)).Connected)
    {d p : Fin t → ℕ} (hd_img : Finset.univ.image d = D)
    (hp_mem : ∀ i, p i ∈ n.primeFactors) (h_nondiv : ∀ i, ¬ p i ∣ d i)
    (h_div : ∀ i j, j ≠ i → p j ∣ d i) (h_sq : ∀ i j, j ≠ i → (p j) ^ 2 ∣ d i) :
    (icgGraph n (D : Set ℕ)).diam = 2 * t := by
  have hd_inj := injective_of_private_primes h_nondiv h_div
  have hcard : D.card = t := by
    rw [← hd_img, Finset.card_image_of_injective _ hd_inj, Finset.card_fin]
  have hpriv : ∀ d' ∈ D, (privatePrimes n D d').Nonempty := fun d' hd' ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hd_img ▸ hd')
    refine ⟨p i, mem_privatePrimes_iff.mpr ⟨hp_mem i, h_nondiv i, fun d'' hd'' hne ↦ ?_⟩⟩
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (hd_img ▸ hd'')
    exact h_div j i fun hij ↦ hne (hij ▸ rfl)
  rw [← hcard, diam_icgGraph_eq_two_mul_iff_of_odd hn hodd hD hconn hpriv, subRankOddTwoMulCond_iff]
  intro d' hd'
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hd_img ▸ hd')
  rcases eq_or_lt_of_le (show 1 ≤ t from hcard ▸ Finset.card_pos.mpr ⟨d i, hd'⟩) with ht1 | ht2
  · left
    rw [privatePrimes_singleton_card_eq_primeFactors hn hD hconn hd' (hcard.trans ht1.symm)]
    omega
  · right
    exact ⟨p i, sq_dvd_private_witness hn ht2 hD hd_img hp_mem h_nondiv h_div h_sq i⟩

/-- Sufficiency of odd squared private-prime divisibility for `(icgGraph n D).diam = 2 * t + 1`
when `Even n` and `t < n.primeFactors.card`. -/
theorem diam_icgGraph_eq_two_mul_add_one_of_odd_sq_dvd_even {n t : ℕ} (hn : 2 ≤ n) [NeZero n]
    (ht_lt : t < n.primeFactors.card) (heven : Even n) {D : Finset ℕ}
    (hD : D ⊆ n.properDivisors) (hconn : (icgGraph n (D : Set ℕ)).Connected)
    {d p : Fin t → ℕ} (hd_img : Finset.univ.image d = D)
    (hp_mem : ∀ i, p i ∈ n.primeFactors) (hp_odd : ∀ i, Odd (p i))
    (h_nondiv : ∀ i, ¬ p i ∣ d i) (h_div : ∀ i j, j ≠ i → p j ∣ d i)
    (h_sq : ∀ i j, j ≠ i → (p j) ^ 2 ∣ d i) :
    (icgGraph n (D : Set ℕ)).diam = 2 * t + 1 := by
  have hd_inj := injective_of_private_primes h_nondiv h_div
  have hcard : D.card = t := by
    rw [← hd_img, Finset.card_image_of_injective _ hd_inj, Finset.card_fin]
  have hpriv : ∀ d' ∈ D, (privatePrimes n D d').Nonempty := fun d' hd' ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hd_img ▸ hd')
    refine ⟨p i, mem_privatePrimes_iff.mpr ⟨hp_mem i, h_nondiv i, fun d'' hd'' hne ↦ ?_⟩⟩
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (hd_img ▸ hd'')
    exact h_div j i fun hij ↦ hne (hij ▸ rfl)
  rw [← hcard, diam_icgGraph_eq_two_mul_add_one_iff_of_even hn heven hD hconn hpriv,
    subRankEvenTwoMulAddOneCond_iff]
  intro d' hd'
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hd_img ▸ hd')
  rcases eq_or_lt_of_le (show 1 ≤ t from hcard ▸ Finset.card_pos.mpr ⟨d i, hd'⟩) with ht1 | ht2
  · left
    rw [privatePrimes_singleton_card_eq_primeFactors hn hD hconn hd' (hcard.trans ht1.symm)]
    omega
  · right
    obtain ⟨hp_priv, hα, hsq_d⟩ :=
      sq_dvd_private_witness hn ht2 hD hd_img hp_mem h_nondiv h_div h_sq i
    have hp_ne2 : p i ≠ 2 := by intro h2; obtain ⟨r, hr⟩ := hp_odd i; omega
    exact ⟨p i, hp_priv, hp_ne2, hα, hsq_d⟩

end Papers.arxiv_2307_09081
