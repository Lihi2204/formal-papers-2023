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
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-!
# Full-Rank Upper Bounds and Non-Extremal Diameter Reduction

This module formalizes Lemma 3.1 and the upper-bound half of Theorem 3.2 from Section 3 of Milan
Bašić, Aleksandar Ilić, and Aleksandar Stamenković,
*Maximal diameter of integral circulant graphs* (`arXiv:2307.09081v1`, `arXiv:2307.09081`), under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2307_09081.diam_icgGraph_le_maxDiamBound_of_full_rank`: Lemma 3.1, showing
  `(icgGraph n D).diam ≤ maxDiamBound n` for any full-rank private-prime divisor system.
* `Papers.arxiv_2307_09081.diam_icgGraph_le_maxDiamBound_of_card_eq_private`,
  `Papers.arxiv_2307_09081.diam_icgGraph_le_two_mul_card_of_full_rank`: Finset private-prime
  and `2 k` diameter corollaries.
* `Papers.arxiv_2307_09081.FullRankExtremalCondI`,
  `Papers.arxiv_2307_09081.FullRankExtremalCondII`: the two extremal conditions of Theorem 3.2.
* `Papers.arxiv_2307_09081.diam_lt_maxDiamBound_of_not_extremal`: strict upper bound
  `(icgGraph n D).diam < maxDiamBound n` whenever neither extremal condition holds.
* `Papers.arxiv_2307_09081.diam_le_maxDiamBound_add_one_sub_card_of_two_private`: sharpened
  bound `maxDiamBound n + 1 - J.card` when `p i₁ = 2` (`2 ‖ n`) and `J` higher-multiplicity odd
  primes divide `d i₁` to the exact first power.

## Source correspondence

* `elsarticle-template-1-num.tex`, Lemma 3.1 (lines 508–581,
  810–812) and Theorem 3.2 upper-bound proof (lines 585–713).
-/

public section

namespace Papers.arxiv_2307_09081

open SimpleGraph

/-! ### 1. Full-Rank Private-Prime Arithmetic and Connectedness -/

private lemma padicValNat_eq_fac {p : ℕ} (hp : p.Prime) (m : ℕ) :
    padicValNat p m = m.factorization p := by
  rw [Nat.padicValNat_def, Nat.factorization_def m hp]

private lemma padicValNat_pos_of_mem {n p : ℕ} (hp : p ∈ n.primeFactors) :
    1 ≤ padicValNat p n := by
  obtain ⟨hprime, hdvd, hn0⟩ := Nat.mem_primeFactors.mp hp
  rw [padicValNat_eq_fac hprime n]; exact hprime.factorization_pos_of_dvd hn0 hdvd

private lemma prime_sq_dvd_iff_one_lt_padicValNat {p d : ℕ} (hp : p.Prime) (hd0 : d ≠ 0) :
    p ^ 2 ∣ d ↔ 1 < padicValNat p d := by
  rw [padicValNat_eq_fac hp d, hp.pow_dvd_iff_le_factorization hd0]; omega

private lemma not_prime_dvd_div_of_padicValNat_eq_one {p d : ℕ} (hp : p.Prime) (hd0 : d ≠ 0)
    (h1 : padicValNat p d = 1) : ¬ (p : ℤ) ∣ ((d / p : ℕ) : ℤ) := by
  have hdvd : p ∣ d := by
    have hle : p ^ 1 ∣ d := by
      rw [hp.pow_dvd_iff_le_factorization hd0, ← padicValNat_eq_fac hp d]; omega
    simpa using hle
  intro hdiv; obtain ⟨c, hc⟩ := Int.ofNat_dvd.mp hdiv
  have hsq : p ^ 2 ∣ d := ⟨c, by
    calc d = p * (d / p) := (Nat.mul_div_cancel' hdvd).symm
      _ = p ^ 2 * c := by rw [hc]; ring⟩
  have := (prime_sq_dvd_iff_one_lt_padicValNat hp hd0).mp hsq; omega

private lemma prime_dvd_div_of_one_lt_padicValNat {p d : ℕ} (hp : p.Prime) (hd0 : d ≠ 0)
    (hgt : 1 < padicValNat p d) : (p : ℤ) ∣ ((d / p : ℕ) : ℤ) := by
  obtain ⟨c, hc⟩ := (prime_sq_dvd_iff_one_lt_padicValNat hp hd0).mpr hgt
  have hdiv : d / p = p * c := Nat.eq_of_mul_eq_mul_left hp.pos <| by
    rw [Nat.mul_div_cancel' ⟨p * c, by rw [hc]; ring⟩, hc]; ring
  rw [hdiv, Nat.cast_mul]; exact dvd_mul_right (p : ℤ) (c : ℤ)

private lemma padicValNat_two_eq_one_iff_mod_four {n : ℕ} (h2 : 2 ∈ n.primeFactors) :
    padicValNat 2 n = 1 ↔ n % 4 = 2 := by
  obtain ⟨hp2, hdvd2, hn0⟩ := Nat.mem_primeFactors.mp h2
  have hpos := padicValNat_pos_of_mem h2
  have hsq := prime_sq_dvd_iff_one_lt_padicValNat hp2 hn0
  refine ⟨fun h1 ↦ ?_, fun hmod ↦ ?_⟩
  · have : ¬ 4 ∣ n := fun h4 ↦ by have := hsq.mp h4; omega
    omega
  · have hn4 : ¬ 2 ^ 2 ∣ n := by omega
    have : ¬ 1 < padicValNat 2 n := fun hgt ↦ hn4 (hsq.mpr hgt); omega

private lemma two_lt_prime_of_ne_two {n p : ℕ} (hp : p ∈ n.primeFactors) (hne : p ≠ 2) :
    2 < p := by
  have := (Nat.mem_primeFactors.mp hp).1.two_le; omega

private lemma image_prime_eq_primeFactors {n : ℕ} {p : Fin n.primeFactors.card → ℕ}
    (hp_mem : ∀ i, p i ∈ n.primeFactors) (hp_inj : Function.Injective p) :
    Finset.univ.image p = n.primeFactors := by
  apply Finset.eq_of_subset_of_card_le
  · intro q hq; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq; exact hp_mem i
  · rw [Finset.card_image_of_injective _ hp_inj, Finset.card_fin]

private lemma maxDiamBound_eq_sum_fin {n : ℕ} {p : Fin n.primeFactors.card → ℕ}
    (hp_mem : ∀ i, p i ∈ n.primeFactors) (hp_inj : Function.Injective p) :
    maxDiamBound n =
      ∑ j : Fin n.primeFactors.card, if padicValNat (p j) n = 1 then 1 else 2 := by
  have h := maxDiamBound_eq_sum_primeFactors n
  rw [← image_prime_eq_primeFactors hp_mem hp_inj,
    Finset.sum_image (fun i _ j _ heq ↦ hp_inj heq)] at h
  exact h

/-- Any full-rank divisor system `D ⊆ n.properDivisors` (`2 ≤ n`) admitting an injective
private-prime assignment `p : Fin n.primeFactors.card → ℕ` yields a connected `icgGraph n D`. -/
theorem icgGraph_connected_of_full_rank_private {n : ℕ} (hn : 2 ≤ n) [NeZero n] {D : Finset ℕ}
    (hD : D ⊆ n.properDivisors) {d p : Fin n.primeFactors.card → ℕ}
    (hd_img : Finset.univ.image d = D) (hp_mem : ∀ i, p i ∈ n.primeFactors)
    (hp_inj : Function.Injective p) (h_nondiv : ∀ i, ¬ p i ∣ d i) :
    (icgGraph n (D : Set ℕ)).Connected := by
  rw [icgGraph_connected_iff_gcd_eq_one hn hD]
  obtain ⟨q₀, hq₀_prime, hq₀_dvd⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
  have himg := image_prime_eq_primeFactors hp_mem hp_inj
  obtain ⟨i₀, _, _⟩ := Finset.mem_image.mp
    (himg.symm ▸ Nat.mem_primeFactors.mpr ⟨hq₀_prime, hq₀_dvd, by omega⟩)
  have hd₀_mem : d i₀ ∈ D := hd_img ▸ Finset.mem_image_of_mem d (Finset.mem_univ i₀)
  by_contra hne
  obtain ⟨q, hq_prime, hq_dvd_g⟩ := Nat.exists_prime_and_dvd hne
  have hq_dvd_n : q ∣ n :=
    hq_dvd_g.trans ((Finset.gcd_dvd hd₀_mem).trans (Nat.mem_properDivisors.mp (hD hd₀_mem)).1)
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp
    (himg.symm ▸ Nat.mem_primeFactors.mpr ⟨hq_prime, hq_dvd_n, by omega⟩)
  exact h_nondiv j (hq_dvd_g.trans (Finset.gcd_dvd
    (hd_img ▸ Finset.mem_image_of_mem d (Finset.mem_univ j))))

/-! ### 2. Decoupled Prime-Power Congruence Solvers -/

private lemma int_prime_dvd_mul {p : ℕ} (hp : p.Prime) {a b : ℤ} (h : (p : ℤ) ∣ a * b) :
    (p : ℤ) ∣ a ∨ (p : ℤ) ∣ b := by
  have hnat : p ∣ a.natAbs * b.natAbs := by
    rw [← Int.natAbs_mul]; exact Int.ofNat_dvd_left.mp h
  exact (hp.dvd_mul.mp hnat).imp Int.ofNat_dvd_left.mpr Int.ofNat_dvd_left.mpr

private lemma int_prime_not_dvd_one' {p : ℕ} (hp : p.Prime) : ¬ (p : ℤ) ∣ 1 :=
  fun h ↦ hp.not_dvd_one (Int.ofNat_dvd.mp h)

private lemma exists_inv_prime_pow_int {p β : ℕ} (hp : p.Prime) {a : ℤ} (ha : ¬ (p : ℤ) ∣ a) :
    ∃ b : ℤ, a * b ≡ 1 [ZMOD (p ^ β : ℤ)] ∧ (0 < β → ¬ (p : ℤ) ∣ b) := by
  have hcop : Nat.Coprime a.natAbs (p ^ β) :=
    (hp.coprime_iff_not_dvd.mpr fun h ↦ ha (Int.ofNat_dvd_left.mpr h)).symm.pow_right β
  have hgcd : Int.gcd a (p ^ β) = 1 := by
    change Nat.gcd a.natAbs (p ^ β : ℤ).natAbs = 1
    rw [← Nat.cast_pow, Int.natAbs_natCast]; exact hcop.gcd_eq_one
  have hmod : a * Int.gcdA a (p ^ β) ≡ 1 [ZMOD (p ^ β : ℤ)] := by
    rw [Int.modEq_iff_dvd]; refine ⟨Int.gcdB a (p ^ β), ?_⟩
    have hab := Int.gcd_eq_gcd_ab a (p ^ β); rw [hgcd, Nat.cast_one] at hab
    calc
      1 - a * Int.gcdA a (p ^ β)
          = (1 - (a * Int.gcdA a (p ^ β) + (p ^ β : ℤ) * Int.gcdB a (p ^ β))) +
              (p ^ β : ℤ) * Int.gcdB a (p ^ β) := by ring
      _ = (p ^ β : ℤ) * Int.gcdB a (p ^ β) := by rw [← hab, sub_self, zero_add]
  refine ⟨Int.gcdA a (p ^ β), hmod, fun hβ hdvd ↦ ?_⟩
  have hsub := Int.modEq_iff_dvd.mp (hmod.of_dvd (dvd_pow_self (p : ℤ) hβ.ne'))
  have h1 : (p : ℤ) ∣ 1 := by simpa using dvd_add hsub (dvd_mul_of_dvd_right hdvd a)
  exact hp.not_dvd_one (Int.ofNat_dvd.mp h1)

private lemma exists_range_sum_not_dvd {p m : ℕ} (hp : p.Prime) (t : ℤ)
    (hm : m = 1 ∧ ¬ (p : ℤ) ∣ t ∨ m = 2 ∧ ((p : ℤ) ∣ t ∨ 2 < p) ∨
      m = 3 ∧ (2 < p ∨ p = 2 ∧ ¬ (2 : ℤ) ∣ t)) :
    ∃ z : ℕ → ℤ, (∀ r < m, ¬ (p : ℤ) ∣ z r) ∧ (∑ r ∈ Finset.range m, z r) = t := by
  rcases hm with ⟨rfl, hnd⟩ | ⟨rfl, h2⟩ | ⟨rfl, h3⟩
  · exact ⟨fun _ ↦ t, fun _ _ ↦ hnd, by simp⟩
  · obtain ⟨z₀, z₁, hz₀, hz₁, hsum⟩ :
        ∃ z₀ z₁ : ℤ, ¬ (p : ℤ) ∣ z₀ ∧ ¬ (p : ℤ) ∣ z₁ ∧ z₀ + z₁ = t :=
      h2.elim (exists_two_not_dvd_add_eq_of_dvd hp)
        (fun hp2 ↦ exists_two_not_dvd_add_eq_of_odd_prime hp hp2 t)
    refine ⟨fun r ↦ if r = 0 then z₀ else z₁, ?_, ?_⟩
    · intro r _; dsimp only; split_ifs <;> assumption
    · rw [Finset.sum_range_succ, Finset.sum_range_one]; simpa using hsum
  · obtain ⟨z₀, z₁, z₂, hz₀, hz₁, hz₂, hsum⟩ :
        ∃ z₀ z₁ z₂ : ℤ, ¬ (p : ℤ) ∣ z₀ ∧ ¬ (p : ℤ) ∣ z₁ ∧ ¬ (p : ℤ) ∣ z₂ ∧
          z₀ + z₁ + z₂ = t := by
      rcases h3 with hp2 | ⟨rfl, hodd⟩
      · obtain ⟨z₁, z₂, hz₁, hz₂, hs⟩ := exists_two_not_dvd_add_eq_of_odd_prime hp hp2 (t - 1)
        exact ⟨1, z₁, z₂, int_prime_not_dvd_one' hp, hz₁, hz₂, by omega⟩
      · exact exists_three_not_dvd_two_add_eq_of_odd hodd
    refine ⟨fun r ↦ if r = 0 then z₀ else if r = 1 then z₁ else z₂, ?_, ?_⟩
    · intro r _; dsimp only; split_ifs <;> assumption
    · rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]; simpa using hsum

private def LocalSol (n : ℕ) {k : ℕ} (d p : Fin k → ℕ) (c : Fin k → ℕ) (L : ℤ) (j : Fin k) :
    Prop :=
  ∃ w : Fin k → ℕ → ℤ, (∀ i r, r < c i → ¬ (p j : ℤ) ∣ w i r) ∧
    (∑ i : Fin k, (d i : ℤ) * ∑ r ∈ Finset.range (c i), w i r) ≡
      L [ZMOD (p j ^ padicValNat (p j) n : ℤ)]

private lemma dist_zero_le_sum_of_localSol {n : ℕ} (hn : 2 ≤ n) [NeZero n] {D : Finset ℕ}
    (hD : D ⊆ n.properDivisors) {d p : Fin n.primeFactors.card → ℕ}
    (hd_img : Finset.univ.image d = D) (hp_mem : ∀ i, p i ∈ n.primeFactors)
    (hp_inj : Function.Injective p) (l : ZMod n) (c : Fin n.primeFactors.card → ℕ)
    (hloc : ∀ j : Fin n.primeFactors.card, LocalSol n d p c (l.val : ℤ) j) :
    (icgGraph n (D : Set ℕ)).dist 0 l ≤ ∑ i, c i := by
  classical
  have hnD : n ∉ (D : Set ℕ) := fun hmem ↦ (Nat.mem_properDivisors.mp (hD hmem)).2.ne rfl
  have himg := image_prime_eq_primeFactors hp_mem hp_inj
  choose w hw_ndvd hw_mod using hloc
  have hy_ex : ∀ (i : Fin n.primeFactors.card) (r : Fin (c i)), ∃ y : ℤ,
      ∀ j : Fin n.primeFactors.card,
        y ≡ w j i r.val [ZMOD (p j ^ padicValNat (p j) n : ℤ)] := fun i r ↦ by
    let target : ℕ → ℤ := fun q ↦ if h : ∃ j, p j = q then w h.choose i r.val else 0
    obtain ⟨y, hy⟩ := exists_int_modEq_primeFactors (by omega : 0 < n) target
    refine ⟨y, fun j ↦ ?_⟩
    have hj_ex : ∃ j', p j' = p j := ⟨j, rfl⟩
    simpa [target, hj_ex, hp_inj hj_ex.choose_spec] using hy (p j) (hp_mem j)
  choose y hy using hy_ex
  let S := Σ i : Fin n.primeFactors.card, Fin (c i)
  let e : Fin (∑ i, c i) ≃ S :=
    (finCongr (by simp [S] : Fintype.card S = ∑ i, c i)).symm.trans (Fintype.equivFin S).symm
  let x : Fin (∑ i, c i) → ℤ := fun s ↦ (d (e s).1 : ℤ) * y (e s).1 (e s).2
  have hgcd : ∀ s, Int.gcd (x s) n ∈ (D : Set ℕ) := fun s ↦ by
    let i := (e s).1; let r := (e s).2
    have hdi_mem : d i ∈ D := hd_img ▸ Finset.mem_image_of_mem d (Finset.mem_univ i)
    have hg : Int.gcd ((d i : ℤ) * y i r) n = d i := by
      rw [int_gcd_mul_eq_iff_forall_primeFactors (by omega)
        (Nat.mem_properDivisors.mp (hD hdi_mem)).1]
      intro q hq _ hdvd
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (himg.symm ▸ hq)
      have hp_pow : (p j : ℤ) ∣ (p j ^ padicValNat (p j) n : ℤ) :=
        dvd_pow_self (p j : ℤ) (by have := padicValNat_pos_of_mem (hp_mem j); omega)
      have hsub := Int.modEq_iff_dvd.mp ((hy i r j).of_dvd hp_pow)
      exact hw_ndvd j i r.val r.isLt (by simpa using dvd_add hsub hdvd)
    change Int.gcd ((d i : ℤ) * y i r) n ∈ (D : Set ℕ); rw [hg]; exact hdi_mem
  have hsum_mod : (∑ s, x s) ≡ (l.val : ℤ) [ZMOD (n : ℤ)] := by
    have hsum_sigma : (∑ s, x s) = ∑ i, (d i : ℤ) * ∑ r : Fin (c i), y i r := by
      calc (∑ s, x s) = ∑ u : S, (d u.1 : ℤ) * y u.1 u.2 :=
            Fintype.sum_equiv e x (fun u ↦ (d u.1 : ℤ) * y u.1 u.2) (fun _ ↦ rfl)
        _ = ∑ i, ∑ r : Fin (c i), (d i : ℤ) * y i r := by
            simpa [S] using (Finset.sum_sigma (Finset.univ : Finset (Fin n.primeFactors.card))
              (fun i ↦ (Finset.univ : Finset (Fin (c i)))) (fun u ↦ (d u.1 : ℤ) * y u.1 u.2))
        _ = ∑ i, (d i : ℤ) * ∑ r : Fin (c i), y i r :=
            Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
    rw [hsum_sigma, int_modEq_iff_forall_primeFactors (by omega)]
    intro q hq; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (himg.symm ▸ hq)
    refine (Int.modEq_iff_dvd.mpr ?_).trans (hw_mod j)
    rw [← Finset.sum_sub_distrib]; refine Finset.dvd_sum fun i _ ↦ ?_
    rw [← mul_sub]; refine dvd_mul_of_dvd_right ?_ (d i : ℤ)
    rw [← Fin.sum_univ_eq_sum_range (fun r ↦ w j i r) (c i), ← Finset.sum_sub_distrib]
    exact Finset.dvd_sum fun r _ ↦ Int.modEq_iff_dvd.mp (hy i r j)
  have hsum_zmod : (∑ s, (x s : ZMod n)) = l := by
    have hcast : ((∑ s, x s : ℤ) : ZMod n) = ((l.val : ℤ) : ZMod n) :=
      (ZMod.intCast_eq_intCast_iff _ _ n).mpr hsum_mod
    simpa [Int.cast_sum, ZMod.natCast_zmod_val] using hcast
  exact (reachable_and_dist_zero_le_of_int_steps hnD x hsum_zmod hgcd).2

/-! ### 3. Diagonal and Off-Diagonal Prime-Power Solvers -/

private def ValidDiag (n : ℕ) {k : ℕ} (p : Fin k → ℕ) (L : ℤ) (j : Fin k) (m : ℕ) : Prop :=
  m = 0 ∧ padicValNat (p j) n = 1 ∧ (p j : ℤ) ∣ L ∨
    m = 1 ∧ ¬ (p j : ℤ) ∣ L ∨
    m = 2 ∧ ((p j : ℤ) ∣ L ∨ 2 < p j) ∨
    m = 3 ∧ (2 < p j ∨ p j = 2 ∧ ¬ (2 : ℤ) ∣ L)

private lemma localSol_self {n k : ℕ} {d p c : Fin k → ℕ} {L : ℤ} {j : Fin k}
    (hp_mem : p j ∈ n.primeFactors) (h_nondiv : ¬ p j ∣ d j)
    (h_div : ∀ i, i ≠ j → p j ∣ d i) (hcase : ValidDiag n p L j (c j)) :
    LocalSol n d p c L j := by
  classical
  have hpj : (p j).Prime := (Nat.mem_primeFactors.mp hp_mem).1
  let S := ∑ i ∈ Finset.univ.erase j, (d i : ℤ) * (c i : ℤ)
  have hpS : (p j : ℤ) ∣ S := Finset.dvd_sum fun i hi ↦
    dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr (h_div i (Finset.mem_erase.mp hi).1)) _
  obtain ⟨inv, hinv_mod, hinv_ndvd0⟩ := exists_inv_prime_pow_int
    (β := padicValNat (p j) n) hpj (fun h ↦ h_nondiv (Int.ofNat_dvd.mp h))
  have hinv_ndvd : ¬ (p j : ℤ) ∣ inv := hinv_ndvd0 (padicValNat_pos_of_mem hp_mem)
  rcases hcase with ⟨hc0, hα1, hpL⟩ | h123
  · refine ⟨fun _ _ ↦ 1, fun _ _ _ ↦ int_prime_not_dvd_one' hpj, ?_⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    have hj0 : (d j : ℤ) * (∑ _r ∈ Finset.range (c j), (1 : ℤ)) = 0 := by simp [hc0]
    have her : (∑ i ∈ Finset.univ.erase j, (d i : ℤ) * ∑ _r ∈ Finset.range (c i), (1 : ℤ)) = S :=
      by simp [S]
    rw [hj0, zero_add, her, hα1, pow_one, Int.modEq_iff_dvd]; exact dvd_sub hpL hpS
  · have hm : c j = 1 ∧ ¬ (p j : ℤ) ∣ inv * (L - S) ∨
        c j = 2 ∧ ((p j : ℤ) ∣ inv * (L - S) ∨ 2 < p j) ∨
        c j = 3 ∧ (2 < p j ∨ p j = 2 ∧ ¬ (2 : ℤ) ∣ inv * (L - S)) := by
      rcases h123 with ⟨hc1, hndL⟩ | ⟨hc2, h2⟩ | ⟨hc3, h3⟩
      · refine Or.inl ⟨hc1, fun hd ↦ ?_⟩
        rcases int_prime_dvd_mul hpj hd with h1 | h2
        · exact hinv_ndvd h1
        · exact hndL (by simpa using dvd_add h2 hpS)
      · exact Or.inr (Or.inl ⟨hc2, h2.imp
          (fun hpL ↦ dvd_mul_of_dvd_right (dvd_sub hpL hpS) inv) id⟩)
      · refine Or.inr (Or.inr ⟨hc3, h3.imp id fun ⟨hp_eq2, hL_odd⟩ ↦ ⟨hp_eq2, fun hd ↦ ?_⟩⟩)
        rcases int_prime_dvd_mul Nat.prime_two hd with h1 | h2
        · exact hinv_ndvd (by rwa [hp_eq2])
        · have hpS2 : (2 : ℤ) ∣ S := by simpa [hp_eq2] using hpS
          have h2' : (2 : ℤ) ∣ L - S := by exact_mod_cast h2
          exact hL_odd (by simpa using dvd_add h2' hpS2)
    obtain ⟨z, hz_ndvd, hz_sum⟩ := exists_range_sum_not_dvd hpj (inv * (L - S)) hm
    let w : Fin k → ℕ → ℤ := fun i r ↦ if i = j then z r else 1
    refine ⟨w, fun i r hr ↦ ?_, ?_⟩
    · dsimp only [w]; split_ifs with h
      · exact hz_ndvd r (h ▸ hr)
      · exact int_prime_not_dvd_one' hpj
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      have hj : (∑ r ∈ Finset.range (c j), w j r) = inv * (L - S) := by simp [w, hz_sum]
      have her : (∑ i ∈ Finset.univ.erase j, (d i : ℤ) * ∑ r ∈ Finset.range (c i), w i r) = S :=
        Finset.sum_congr rfl fun i hi ↦ by simp [w, (Finset.mem_erase.mp hi).1]
      rw [hj, her, ← mul_assoc]
      have hm' := hinv_mod.mul_right (L - S); rw [one_mul] at hm'
      simpa [sub_add_cancel] using hm'.add_right S

private def baseCount (n : ℕ) {k : ℕ} (p : Fin k → ℕ) (L : ℤ) (j : Fin k) : ℕ :=
  if (p j : ℤ) ∣ L then (if padicValNat (p j) n = 1 then 0 else 2) else 1

private lemma baseCount_le_wt (n : ℕ) {k : ℕ} (p : Fin k → ℕ) (L : ℤ) (j : Fin k) :
    baseCount n p L j ≤ if padicValNat (p j) n = 1 then 1 else 2 := by
  dsimp only [baseCount]; split_ifs <;> omega

private lemma validDiag_baseCount (n : ℕ) {k : ℕ} (p : Fin k → ℕ) (L : ℤ) (j : Fin k) :
    ValidDiag n p L j (baseCount n p L j) := by
  dsimp only [baseCount]
  by_cases hpL : (p j : ℤ) ∣ L
  · by_cases hα1 : padicValNat (p j) n = 1
    · exact Or.inl ⟨by simp [hpL, hα1], hα1, hpL⟩
    · exact Or.inr (Or.inr (Or.inl ⟨by simp [hpL, hα1], Or.inl hpL⟩))
  · exact Or.inr (Or.inl ⟨by simp [hpL], hpL⟩)

private lemma localSol_if_eq_baseCount {n k : ℕ} {d p c : Fin k → ℕ} {L : ℤ} {j : Fin k}
    (hp_mem : p j ∈ n.primeFactors) (h_nondiv : ¬ p j ∣ d j)
    (h_div : ∀ i, i ≠ j → p j ∣ d i) (hcj : c j = baseCount n p L j) :
    LocalSol n d p c L j :=
  localSol_self hp_mem h_nondiv h_div (hcj.symm ▸ validDiag_baseCount n p L j)

private lemma localSol_zero_of_div_modEq {n k : ℕ} {d p c : Fin k → ℕ} {L' : ℤ} {j : Fin k}
    (hp_mem : p j ∈ n.primeFactors) (h_div : ∀ i, i ≠ j → p j ∣ d i) (hcj : c j = 0)
    (w : Fin k → ℕ → ℤ) (hw : ∀ i r, r < c i → ¬ (p j : ℤ) ∣ w i r)
    (hmod : (∑ i ∈ Finset.univ.erase j,
      ((d i / p j : ℕ) : ℤ) * ∑ r ∈ Finset.range (c i), w i r) ≡
      L' [ZMOD (p j ^ (padicValNat (p j) n - 1) : ℤ)]) :
    LocalSol n d p c ((p j : ℤ) * L') j := by
  refine ⟨w, hw, ?_⟩
  have hα_pos := padicValNat_pos_of_mem hp_mem
  have hpow : (p j ^ padicValNat (p j) n : ℤ) =
      (p j : ℤ) * (p j ^ (padicValNat (p j) n - 1) : ℤ) := by
    have hnat : padicValNat (p j) n = 1 + (padicValNat (p j) n - 1) := by omega
    conv_lhs => rw [hnat, pow_add, pow_one]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  have hj0 : (d j : ℤ) * (∑ r ∈ Finset.range (c j), w j r) = 0 := by simp [hcj]
  rw [hj0, zero_add, hpow]
  have hd_eq : (∑ i ∈ Finset.univ.erase j, (d i : ℤ) * ∑ r ∈ Finset.range (c i), w i r) =
      (p j : ℤ) * ∑ i ∈ Finset.univ.erase j,
        ((d i / p j : ℕ) : ℤ) * ∑ r ∈ Finset.range (c i), w i r := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hdi : (d i : ℤ) = (p j : ℤ) * ((d i / p j : ℕ) : ℤ) := by
      exact_mod_cast (Nat.mul_div_cancel' (h_div i (Finset.mem_erase.mp hi).1)).symm
    rw [hdi, mul_assoc]
  rw [hd_eq, Int.modEq_iff_dvd, ← mul_sub]
  exact mul_dvd_mul_left (p j : ℤ) (Int.modEq_iff_dvd.mp hmod)

private lemma localSol_zero_via_single {n k : ℕ} {d p c : Fin k → ℕ} {L' : ℤ} {j i₁ : Fin k}
    (hp_mem : p j ∈ n.primeFactors) (hd_pos : ∀ i, d i ≠ 0)
    (h_div : ∀ i, i ≠ j → p j ∣ d i) (hi₁j : i₁ ≠ j) (hval1 : padicValNat (p j) (d i₁) = 1)
    (hcj : c j = 0)
    (hmode : 2 < p j ∧ (c i₁ = 2 ∨ c i₁ = 3) ∨
      p j = 2 ∧ (∀ i, i ≠ i₁ → i ≠ j → 1 < padicValNat 2 (d i)) ∧
        (c i₁ = 2 ∧ (2 : ℤ) ∣ L' ∨ (c i₁ = 1 ∨ c i₁ = 3) ∧ ¬ (2 : ℤ) ∣ L')) :
    LocalSol n d p c ((p j : ℤ) * L') j := by
  classical
  have hpj : (p j).Prime := (Nat.mem_primeFactors.mp hp_mem).1
  let β := padicValNat (p j) n - 1
  let q : Fin k → ℤ := fun i ↦ ((d i / p j : ℕ) : ℤ)
  obtain ⟨inv, hinv_mod, hinv_ndvd0⟩ := exists_inv_prime_pow_int (β := β) hpj
    (not_prime_dvd_div_of_padicValNat_eq_one hpj (hd_pos i₁) hval1)
  let T : Finset (Fin k) := (Finset.univ.erase j).erase i₁
  let S_T : ℤ := ∑ i ∈ T, q i * (c i : ℤ)
  let rem : ℤ := L' - S_T
  have hex_z : ∃ z : ℕ → ℤ, (∀ r < c i₁, ¬ (p j : ℤ) ∣ z r) ∧
      (∑ r ∈ Finset.range (c i₁), z r) ≡ inv * rem [ZMOD (p j ^ β : ℤ)] := by
    rcases eq_or_ne β 0 with hβ0 | hβ
    · exact ⟨fun _ ↦ 1, fun _ _ ↦ int_prime_not_dvd_one' hpj,
        by rw [hβ0, pow_zero]; exact Int.modEq_one⟩
    · have hinv_ndvd : ¬ (p j : ℤ) ∣ inv := hinv_ndvd0 (by omega)
      have hm : c i₁ = 1 ∧ ¬ (p j : ℤ) ∣ inv * rem ∨
          c i₁ = 2 ∧ ((p j : ℤ) ∣ inv * rem ∨ 2 < p j) ∨
          c i₁ = 3 ∧ (2 < p j ∨ p j = 2 ∧ ¬ (2 : ℤ) ∣ inv * rem) := by
        rcases hmode with ⟨hp2, hc2 | hc3⟩ | ⟨hp_eq2, hother, hpar⟩
        · exact Or.inr (Or.inl ⟨hc2, Or.inr hp2⟩)
        · exact Or.inr (Or.inr ⟨hc3, Or.inl hp2⟩)
        · have hST_even : (2 : ℤ) ∣ S_T := Finset.dvd_sum fun i hi ↦ by
            have hii₁ : i ≠ i₁ := (Finset.mem_erase.mp hi).1
            have hij : i ≠ j := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hi)).1
            dsimp only [q]; rw [hp_eq2]
            exact dvd_mul_of_dvd_left
              (prime_dvd_div_of_one_lt_padicValNat Nat.prime_two (hd_pos i) (hother i hii₁ hij)) _
          rcases hpar with ⟨hc2, hL'_even⟩ | ⟨hc1 | hc3, hL'_odd⟩
          · refine Or.inr (Or.inl ⟨hc2, Or.inl ?_⟩)
            rw [hp_eq2]; exact_mod_cast dvd_mul_of_dvd_right (dvd_sub hL'_even hST_even) inv
          · refine Or.inl ⟨hc1, fun hd ↦ ?_⟩
            have hd2 : (2 : ℤ) ∣ inv * rem := by simpa [hp_eq2] using hd
            rcases int_prime_dvd_mul Nat.prime_two hd2 with h1 | h2
            · exact hinv_ndvd (by rwa [hp_eq2])
            · exact hL'_odd (by simpa [rem] using dvd_add h2 hST_even)
          · refine Or.inr (Or.inr ⟨hc3, Or.inr ⟨hp_eq2, fun hd2 ↦ ?_⟩⟩)
            rcases int_prime_dvd_mul Nat.prime_two hd2 with h1 | h2
            · exact hinv_ndvd (by rwa [hp_eq2])
            · exact hL'_odd (by simpa [rem] using dvd_add h2 hST_even)
      obtain ⟨z, hz_ndvd, hz_sum⟩ := exists_range_sum_not_dvd hpj (inv * rem) hm
      exact ⟨z, hz_ndvd, by rw [hz_sum]⟩
  obtain ⟨z, hz_ndvd, hz_mod⟩ := hex_z
  let w : Fin k → ℕ → ℤ := fun i r ↦ if i = i₁ then z r else 1
  refine localSol_zero_of_div_modEq hp_mem h_div hcj w (fun i r hr ↦ ?_) ?_
  · dsimp only [w]; split_ifs with h
    · exact hz_ndvd r (h ▸ hr)
    · exact int_prime_not_dvd_one' hpj
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hi₁j, Finset.mem_univ _⟩)]
    have h_i₁ : (∑ r ∈ Finset.range (c i₁), w i₁ r) = ∑ r ∈ Finset.range (c i₁), z r := by
      simp [w]
    have h_T : (∑ i ∈ T, q i * ∑ r ∈ Finset.range (c i), w i r) = S_T :=
      Finset.sum_congr rfl fun i hi ↦ by simp [w, (Finset.mem_erase.mp hi).1]
    change q i₁ * (∑ r ∈ Finset.range (c i₁), w i₁ r) +
      (∑ i ∈ T, q i * ∑ r ∈ Finset.range (c i), w i r) ≡ L' [ZMOD (p j ^ β : ℤ)]
    rw [h_i₁, h_T]
    have hm2 : q i₁ * (inv * rem) ≡ rem [ZMOD (p j ^ β : ℤ)] := by
      rw [← mul_assoc]; simpa only [one_mul] using hinv_mod.mul_right rem
    simpa [rem, sub_add_cancel] using ((hz_mod.mul_left (q i₁)).trans hm2).add_right S_T

private lemma localSol_zero_at_two_pair {n k : ℕ} {d p c : Fin k → ℕ} {L' : ℤ}
    {j i₁ i₂ : Fin k} (hp_mem : p j ∈ n.primeFactors) (hp2_eq : p j = 2)
    (hd_pos : ∀ i, d i ≠ 0) (h_div : ∀ i, i ≠ j → p j ∣ d i)
    (hi₁j : i₁ ≠ j) (hi₂j : i₂ ≠ j) (hi₁₂ : i₁ ≠ i₂)
    (hval1 : padicValNat 2 (d i₁) = 1) (hval2 : padicValNat 2 (d i₂) = 1)
    (hcj : c j = 0) (hu2 : 2 ≤ c i₁ + c i₂)
    (hpar : L' - (∑ i ∈ ((Finset.univ.erase j).erase i₁).erase i₂,
      ((d i / 2 : ℕ) : ℤ) * (c i : ℤ)) ≡ ((c i₁ + c i₂ : ℕ) : ℤ) [ZMOD 2]) :
    LocalSol n d p c (2 * L') j := by
  classical
  let β := padicValNat (p j) n - 1
  let q : Fin k → ℤ := fun i ↦ ((d i / 2 : ℕ) : ℤ)
  have hq₁_odd := not_prime_dvd_div_of_padicValNat_eq_one Nat.prime_two (hd_pos i₁) hval1
  have hq₂_odd := not_prime_dvd_div_of_padicValNat_eq_one Nat.prime_two (hd_pos i₂) hval2
  let T : Finset (Fin k) := ((Finset.univ.erase j).erase i₁).erase i₂
  let S_T : ℤ := ∑ i ∈ T, q i * (c i : ℤ)
  let a : Fin (c i₁ + c i₂) → ℤ := fun s ↦ if s.val < c i₁ then q i₁ else q i₂
  have ha_odd : ∀ s, ¬ (2 : ℤ) ∣ a s := fun s ↦ by dsimp only [a]; split_ifs <;> assumption
  obtain ⟨y, hy_odd, hy_mod⟩ :=
    exists_fin_not_dvd_two_weighted_sum_modEq_of_parity (β := β) hu2 a ha_odd (L' - S_T) hpar
  let y_nat : ℕ → ℤ := fun m ↦ if hm : m < c i₁ + c i₂ then y ⟨m, hm⟩ else 1
  let w : Fin k → ℕ → ℤ := fun i r ↦
    if i = i₁ then y_nat r else if i = i₂ then y_nat (c i₁ + r) else 1
  have hsol := localSol_zero_of_div_modEq (L' := L') hp_mem h_div hcj w (fun i r hr ↦ ?_) ?_
  · simpa [hp2_eq] using hsol
  · rw [hp2_eq]; dsimp only [w, y_nat]; split_ifs with h1 _ h3
    · exact hy_odd _
    · subst h1; omega
    · exact hy_odd _
    · subst h3; omega
    · decide
  · have hi₁_mem : i₁ ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hi₁j, Finset.mem_univ _⟩
    have hi₂_mem : i₂ ∈ (Finset.univ.erase j).erase i₁ :=
      Finset.mem_erase.mpr ⟨hi₁₂.symm, Finset.mem_erase.mpr ⟨hi₂j, Finset.mem_univ _⟩⟩
    have hsum_u : q i₁ * (∑ r ∈ Finset.range (c i₁), w i₁ r) +
        q i₂ * (∑ r ∈ Finset.range (c i₂), w i₂ r) = ∑ s : Fin (c i₁ + c i₂), a s * y s := by
      let f : ℕ → ℤ := fun m ↦ (if m < c i₁ then q i₁ else q i₂) * y_nat m
      have hfin : (∑ s : Fin (c i₁ + c i₂), a s * y s) =
          ∑ m ∈ Finset.range (c i₁ + c i₂), f m := by
        rw [← Fin.sum_univ_eq_sum_range]
        exact Finset.sum_congr rfl fun s _ ↦ by simp [a, f, y_nat, s.isLt]
      rw [hfin, Finset.sum_range_add, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · exact Finset.sum_congr rfl fun r hr ↦ by simp [w, f, Finset.mem_range.mp hr]
      · refine Finset.sum_congr rfl fun r _ ↦ ?_
        have hnlt : ¬ c i₁ + r < c i₁ := by omega
        simp [w, hi₁₂.symm, f, hnlt]
    have h_T : (∑ i ∈ T, q i * ∑ r ∈ Finset.range (c i), w i r) = S_T :=
      Finset.sum_congr rfl fun i hi ↦ by
        simp [w, (Finset.mem_erase.mp (Finset.mem_of_mem_erase hi)).1, (Finset.mem_erase.mp hi).1]
    have hq_eq : (∑ i ∈ Finset.univ.erase j,
        ((d i / p j : ℕ) : ℤ) * ∑ r ∈ Finset.range (c i), w i r) =
        ∑ i ∈ Finset.univ.erase j, q i * ∑ r ∈ Finset.range (c i), w i r := by
      simp [q, hp2_eq]
    rw [hq_eq, ← Finset.add_sum_erase _ _ hi₁_mem, ← Finset.add_sum_erase _ _ hi₂_mem,
      ← add_assoc, hsum_u, h_T]
    simpa [hp2_eq, β, sub_add_cancel] using hy_mod.add_right S_T

/-! ### 4. Lemma 3.1 and Immediate Corollaries -/

/-- **Lemma 3.1**: For `2 ≤ n` and any full-rank divisor system
`D ⊆ n.properDivisors` with `d, p : Fin n.primeFactors.card → ℕ` satisfying the private-prime
relations `¬ p i ∣ d i` and `j ≠ i → p j ∣ d i`, `(icgGraph n D).diam ≤ maxDiamBound n`. -/
theorem diam_icgGraph_le_maxDiamBound_of_full_rank {n : ℕ} (hn : 2 ≤ n) [NeZero n]
    {D : Finset ℕ} (hD : D ⊆ n.properDivisors) {d p : Fin n.primeFactors.card → ℕ}
    (hd_img : Finset.univ.image d = D) (hp_mem : ∀ i, p i ∈ n.primeFactors)
    (hp_inj : Function.Injective p) (h_nondiv : ∀ i, ¬ p i ∣ d i)
    (h_div : ∀ i j, j ≠ i → p j ∣ d i) :
    (icgGraph n (D : Set ℕ)).diam ≤ maxDiamBound n := by
  have hconn := icgGraph_connected_of_full_rank_private hn hD hd_img hp_mem hp_inj h_nondiv
  rw [diam_icgGraph_le_iff_forall_dist_zero_le hconn]; intro l
  refine (dist_zero_le_sum_of_localSol hn hD hd_img hp_mem hp_inj l
    (baseCount n p (l.val : ℤ)) fun j ↦
      localSol_if_eq_baseCount (hp_mem j) (h_nondiv j)
        (fun i hij ↦ h_div i j hij.symm) rfl).trans ?_
  rw [maxDiamBound_eq_sum_fin hp_mem hp_inj]
  exact Finset.sum_le_sum fun j _ ↦ baseCount_le_wt n p (l.val : ℤ) j

/-- Finset version of Lemma 3.1: if `D ⊆ n.properDivisors` has cardinality `n.primeFactors.card`
and every `x ∈ D` admits at least one private prime in `privatePrimes n D x`, then
`(icgGraph n D).diam ≤ maxDiamBound n`. -/
theorem diam_icgGraph_le_maxDiamBound_of_card_eq_private {n : ℕ} (hn : 2 ≤ n) [NeZero n]
    {D : Finset ℕ} (hD : D ⊆ n.properDivisors) (hcard : D.card = n.primeFactors.card)
    (hpriv : ∀ x ∈ D, (privatePrimes n D x).Nonempty) :
    (icgGraph n (D : Set ℕ)).diam ≤ maxDiamBound n := by
  let e' : Fin n.primeFactors.card ≃ D := (D.equivFin.trans (finCongr hcard)).symm
  let d : Fin n.primeFactors.card → ℕ := fun i ↦ (e' i).1
  let p : Fin n.primeFactors.card → ℕ := fun i ↦ (hpriv (d i) (e' i).2).choose
  have hp_spec : ∀ i, p i ∈ privatePrimes n D (d i) :=
    fun i ↦ (hpriv (d i) (e' i).2).choose_spec
  have hd_inj : Function.Injective d := Subtype.val_injective.comp e'.injective
  have himg : Finset.univ.image d = D := by
    ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, d]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e' i).2, fun hx ↦ ⟨e'.symm ⟨x, hx⟩, by simp⟩⟩
  have hp_inj : Function.Injective p := fun i j hij ↦ by
    by_contra hne
    exact Finset.disjoint_left.mp (disjoint_privatePrimes_of_ne n (e' j).2 (hd_inj.ne hne))
      (hp_spec i) (hij ▸ hp_spec j)
  exact diam_icgGraph_le_maxDiamBound_of_full_rank hn hD himg
    (fun i ↦ (mem_privatePrimes_iff.mp (hp_spec i)).1) hp_inj
    (fun i ↦ (mem_privatePrimes_iff.mp (hp_spec i)).2.1)
    (fun i j hji ↦ (mem_privatePrimes_iff.mp (hp_spec j)).2.2 (d i) (e' i).2 (hd_inj.ne hji.symm))

/-- Consequence noted at the end of Section 3.1 (lines 810–812): for any full-rank private-prime
divisor system `D` of `n ≥ 2`, `(icgGraph n D).diam ≤ 2 * n.primeFactors.card`. -/
theorem diam_icgGraph_le_two_mul_card_of_full_rank {n : ℕ} (hn : 2 ≤ n) [NeZero n]
    {D : Finset ℕ} (hD : D ⊆ n.properDivisors) {d p : Fin n.primeFactors.card → ℕ}
    (hd_img : Finset.univ.image d = D) (hp_mem : ∀ i, p i ∈ n.primeFactors)
    (hp_inj : Function.Injective p) (h_nondiv : ∀ i, ¬ p i ∣ d i)
    (h_div : ∀ i j, j ≠ i → p j ∣ d i) :
    (icgGraph n (D : Set ℕ)).diam ≤ 2 * n.primeFactors.card :=
  (diam_icgGraph_le_maxDiamBound_of_full_rank hn hD hd_img hp_mem hp_inj h_nondiv h_div).trans
    (maxDiamBound_le_two_mul_card n)

/-! ### 5. Extremal Conditions and Upper-Bound Half of Theorem 3.2 -/

/-- Condition (i) of Theorem 3.2: for every prime index `j` with
`1 < padicValNat (p j) n`, every other divisor `d i` (`i ≠ j`) satisfies
`1 < padicValNat (p j) (d i)`. -/
def FullRankExtremalCondI (n : ℕ) {t : ℕ} (d p : Fin t → ℕ) : Prop :=
  ∀ j : Fin t, 1 < padicValNat (p j) n → ∀ i : Fin t, i ≠ j → 1 < padicValNat (p j) (d i)

theorem FullRankExtremalCondI_def (n : ℕ) {t : ℕ} (d p : Fin t → ℕ) :
    FullRankExtremalCondI n d p ↔
      ∀ j : Fin t, 1 < padicValNat (p j) n →
        ∀ i : Fin t, i ≠ j → 1 < padicValNat (p j) (d i) := by rfl

/-- Condition (ii) of Theorem 3.2: `n ≡ 2 (mod 4)` and there exist a divisor
index `i₁` with private prime `p i₁ = 2` and a unique higher-multiplicity prime index `j ≠ i₁`
(`1 < padicValNat (p j) n`) such that `padicValNat (p j) (d i₁) = 1`,
`1 < padicValNat (p j) (d i)` for all `i ∉ {i₁, j}`, and every other prime index `m ≠ j` with
`1 < padicValNat (p m) n` satisfies `1 < padicValNat (p m) (d i)` for all `i ≠ m`. -/
def FullRankExtremalCondII (n : ℕ) {k : ℕ} (d p : Fin k → ℕ) : Prop :=
  n % 4 = 2 ∧ ∃ i₁ j : Fin k, p i₁ = 2 ∧ j ≠ i₁ ∧ 1 < padicValNat (p j) n ∧
    padicValNat (p j) (d i₁) = 1 ∧
    (∀ i : Fin k, i ≠ i₁ → i ≠ j → 1 < padicValNat (p j) (d i)) ∧
    (∀ m : Fin k, m ≠ j → 1 < padicValNat (p m) n →
      ∀ i : Fin k, i ≠ m → 1 < padicValNat (p m) (d i))

theorem FullRankExtremalCondII_def (n : ℕ) {k : ℕ} (d p : Fin k → ℕ) :
    FullRankExtremalCondII n d p ↔
      n % 4 = 2 ∧ ∃ i₁ j : Fin k, p i₁ = 2 ∧ j ≠ i₁ ∧ 1 < padicValNat (p j) n ∧
        padicValNat (p j) (d i₁) = 1 ∧
        (∀ i : Fin k, i ≠ i₁ → i ≠ j → 1 < padicValNat (p j) (d i)) ∧
        (∀ m : Fin k, m ≠ j → 1 < padicValNat (p m) n →
          ∀ i : Fin k, i ≠ m → 1 < padicValNat (p m) (d i)) := by rfl

private lemma diam_lt_of_forall_dist_add_one_le {n : ℕ} [NeZero n] {D : Set ℕ} {B : ℕ}
    (hconn : (icgGraph n D).Connected) (hall : ∀ l : ZMod n, (icgGraph n D).dist 0 l + 1 ≤ B) :
    (icgGraph n D).diam < B := by
  have hle : (icgGraph n D).diam ≤ B - 1 :=
    (diam_icgGraph_le_iff_forall_dist_zero_le hconn (B - 1)).mpr fun l ↦ by
      have := hall l; omega
  have := hall 0; omega

private lemma dist_add_one_le_baseCount_of_lt_at {n : ℕ} (hn : 2 ≤ n) [NeZero n] {D : Finset ℕ}
    (hD : D ⊆ n.properDivisors) {d p : Fin n.primeFactors.card → ℕ}
    (hd_img : Finset.univ.image d = D) (hp_mem : ∀ i, p i ∈ n.primeFactors)
    (hp_inj : Function.Injective p) (h_nondiv : ∀ i, ¬ p i ∣ d i)
    (h_div : ∀ i j, j ≠ i → p j ∣ d i) (l : ZMod n) {L : ℤ} (hL : L = (l.val : ℤ))
    (m₀ : Fin n.primeFactors.card)
    (hlt : baseCount n p L m₀ < if padicValNat (p m₀) n = 1 then 1 else 2) :
    (icgGraph n (D : Set ℕ)).dist 0 l + 1 ≤ maxDiamBound n := by
  classical
  have hdist := dist_zero_le_sum_of_localSol hn hD hd_img hp_mem hp_inj l (baseCount n p L)
    fun m ↦ by
      rw [← hL]
      exact localSol_if_eq_baseCount (hp_mem m) (h_nondiv m) (fun i him ↦ h_div i m him.symm) rfl
  have hpt : ∀ i, baseCount n p L i + (if i = m₀ then 1 else 0) ≤
      if padicValNat (p i) n = 1 then 1 else 2 := fun i ↦ by
    by_cases hi : i = m₀
    · subst hi; simp only [↓reduceIte]; omega
    · simpa [hi] using baseCount_le_wt n p L i
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hpt i
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hsum
  rw [maxDiamBound_eq_sum_fin hp_mem hp_inj]; omega

private lemma dist_add_one_le_of_override {n : ℕ} (hn : 2 ≤ n) [NeZero n] {D : Finset ℕ}
    (hD : D ⊆ n.properDivisors) {d p : Fin n.primeFactors.card → ℕ}
    (hd_img : Finset.univ.image d = D) (hp_mem : ∀ i, p i ∈ n.primeFactors)
    (hp_inj : Function.Injective p) (h_nondiv : ∀ i, ¬ p i ∣ d i)
    (h_div : ∀ i j, j ≠ i → p j ∣ d i) {j i₁ : Fin n.primeFactors.card}
    (hαj : 1 < padicValNat (p j) n) (hi₁j : i₁ ≠ j) (l : ZMod n) {L : ℤ} (hL : L = (l.val : ℤ))
    (h_dvd_case : (p j : ℤ) ∣ L →
      (∃ m₀ : Fin n.primeFactors.card, padicValNat (p m₀) n = 1 ∧ (p m₀ : ℤ) ∣ L) ∨
      ∃ c₁ : ℕ, c₁ + 1 ≤ 2 + (if padicValNat (p i₁) n = 1 then 1 else 2) ∧
        ValidDiag n p L i₁ c₁ ∧
        LocalSol n d p (fun i ↦ if i = j then 0 else if i = i₁ then c₁ else baseCount n p L i)
          L j) :
    (icgGraph n (D : Set ℕ)).dist 0 l + 1 ≤ maxDiamBound n := by
  classical
  by_cases hpL : (p j : ℤ) ∣ L
  · rcases h_dvd_case hpL with ⟨m₀, hαm₀, hpm₀L⟩ | ⟨c₁, hc₁_le, hdiag, hsol_j⟩
    · exact dist_add_one_le_baseCount_of_lt_at hn hD hd_img hp_mem hp_inj h_nondiv h_div l hL m₀
        (by simp [baseCount, hpm₀L, hαm₀])
    · let c : Fin n.primeFactors.card → ℕ :=
        fun i ↦ if i = j then 0 else if i = i₁ then c₁ else baseCount n p L i
      have hdist : (icgGraph n (D : Set ℕ)).dist 0 l ≤ ∑ i, c i := by
        refine dist_zero_le_sum_of_localSol hn hD hd_img hp_mem hp_inj l c fun m ↦ ?_
        rw [← hL]
        by_cases hmj : m = j
        · rwa [hmj]
        · by_cases hmi₁ : m = i₁
          · rw [hmi₁]
            exact localSol_self (hp_mem i₁) (h_nondiv i₁) (fun i him ↦ h_div i i₁ him.symm)
              (by simpa [c, hi₁j] using hdiag)
          · exact localSol_if_eq_baseCount (hp_mem m) (h_nondiv m)
              (fun i him ↦ h_div i m him.symm) (by simp [c, hmj, hmi₁])
      let wt : Fin n.primeFactors.card → ℕ := fun i ↦ if padicValNat (p i) n = 1 then 1 else 2
      have hwj : wt j = 2 := by dsimp only [wt]; split_ifs <;> omega
      have hpt : ∀ i, c i + (if i = j then 2 else 0) + (if i = i₁ then wt i₁ else 0) ≤
          wt i + (if i = i₁ then c₁ else 0) := fun i ↦ by
        by_cases hij : i = j
        · subst hij; simp [c, hi₁j.symm, hwj]
        · by_cases hii₁ : i = i₁
          · subst hii₁; simp only [c, hij, ↓reduceIte]; omega
          · simpa [c, hij, hii₁, wt] using baseCount_le_wt n p L i
      have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hpt i
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hsum
      rw [maxDiamBound_eq_sum_fin hp_mem hp_inj]
      dsimp only [wt] at hsum ⊢; omega
  · refine dist_add_one_le_baseCount_of_lt_at hn hD hd_img hp_mem hp_inj h_nondiv h_div l hL j ?_
    have : ¬ padicValNat (p j) n = 1 := by omega
    simp [baseCount, hpL, this]

private lemma diam_lt_of_two_pair_val_one {n : ℕ} (hn : 2 ≤ n) [NeZero n] {D : Finset ℕ}
    (hD : D ⊆ n.properDivisors) {d p : Fin n.primeFactors.card → ℕ}
    (hd_img : Finset.univ.image d = D) (hp_mem : ∀ i, p i ∈ n.primeFactors)
    (hp_inj : Function.Injective p) (h_nondiv : ∀ i, ¬ p i ∣ d i)
    (h_div : ∀ i j, j ≠ i → p j ∣ d i) {j i₁ i₂ : Fin n.primeFactors.card}
    (hαj : 1 < padicValNat (p j) n) (hpj2 : p j = 2) (hi₁j : i₁ ≠ j) (hi₂j : i₂ ≠ j)
    (hi₁₂ : i₁ ≠ i₂) (hval1 : padicValNat 2 (d i₁) = 1) (hval2 : padicValNat 2 (d i₂) = 1) :
    (icgGraph n (D : Set ℕ)).diam < maxDiamBound n := by
  classical
  have hconn := icgGraph_connected_of_full_rank_private hn hD hd_img hp_mem hp_inj h_nondiv
  have hd_pos : ∀ i, d i ≠ 0 := fun i ↦
    (Nat.pos_of_dvd_of_pos (Nat.mem_properDivisors.mp
      (hD (hd_img ▸ Finset.mem_image_of_mem d (Finset.mem_univ i)))).1 (by omega)).ne'
  have hp₁_gt2 := two_lt_prime_of_ne_two (hp_mem i₁) fun h ↦ hi₁j (hp_inj (h.trans hpj2.symm))
  have hp₂_gt2 := two_lt_prime_of_ne_two (hp_mem i₂) fun h ↦ hi₂j (hp_inj (h.trans hpj2.symm))
  refine diam_lt_of_forall_dist_add_one_le hconn fun l ↦ ?_
  set L : ℤ := (l.val : ℤ) with hL_def
  by_cases hpL : (p j : ℤ) ∣ L
  · obtain ⟨L', hL_eq⟩ : (2 : ℤ) ∣ L := by simpa [hpj2] using hpL
    let T : Finset (Fin n.primeFactors.card) := ((Finset.univ.erase j).erase i₁).erase i₂
    let rem : ℤ := L' - ∑ i ∈ T, ((d i / 2 : ℕ) : ℤ) * (baseCount n p L i : ℤ)
    let wt : Fin n.primeFactors.card → ℕ := fun i ↦ if padicValNat (p i) n = 1 then 1 else 2
    let b₁ := baseCount n p L i₁; let b₂ := baseCount n p L i₂
    have hb₁_le : b₁ ≤ wt i₁ := baseCount_le_wt n p L i₁
    have hb₂_le : b₂ ≤ wt i₂ := baseCount_le_wt n p L i₂
    have hw₁_pos : 1 ≤ wt i₁ := by dsimp only [wt]; split_ifs <;> omega
    have hw₂_pos : 1 ≤ wt i₂ := by dsimp only [wt]; split_ifs <;> omega
    have hv_odd : ∀ i m, 2 < p i → (m = 2 ∨ m = 3) → ValidDiag n p L i m := by
      rintro i _ hpi (rfl | rfl)
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr hpi⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, Or.inl hpi⟩))
    have hpar_pick : ∀ b : ℕ, ∃ m : ℕ, (m = 2 ∨ m = 3) ∧ rem ≡ ((b + m : ℕ) : ℤ) [ZMOD 2] :=
      fun b ↦ by
        by_cases he : (2 : ℤ) ∣ rem - (b : ℤ)
        · obtain ⟨q, hq⟩ := he
          exact ⟨2, Or.inl rfl, Int.modEq_iff_dvd.mpr ⟨1 - q, by omega⟩⟩
        · have hnz : (rem - (b : ℤ)) % 2 ≠ 0 := fun hz ↦ he (Int.dvd_of_emod_eq_zero hz)
          exact ⟨3, Or.inr rfl, Int.modEq_iff_dvd.mpr ⟨1 - (rem - (b : ℤ) - 1) / 2, by omega⟩⟩
    have hchoice : ∃ c₁ c₂ : ℕ, 2 ≤ c₁ + c₂ ∧ rem ≡ ((c₁ + c₂ : ℕ) : ℤ) [ZMOD 2] ∧
        c₁ + c₂ + 1 ≤ wt i₁ + wt i₂ + 2 ∧ ValidDiag n p L i₁ c₁ ∧ ValidDiag n p L i₂ c₂ := by
      by_cases hbase : 2 ≤ b₁ + b₂ ∧ (2 : ℤ) ∣ rem - ((b₁ + b₂ : ℕ) : ℤ)
      · obtain ⟨q, hq⟩ := hbase.2
        exact ⟨b₁, b₂, hbase.1, Int.modEq_iff_dvd.mpr ⟨-q, by omega⟩, by omega,
          validDiag_baseCount n p L i₁, validDiag_baseCount n p L i₂⟩
      · by_cases hlt1 : b₁ < wt i₁
        · obtain ⟨m, hm23, hmpar⟩ := hpar_pick b₁
          exact ⟨b₁, m, by omega, hmpar, by omega, validDiag_baseCount n p L i₁,
            hv_odd i₂ m hp₂_gt2 hm23⟩
        · by_cases hlt2 : b₂ < wt i₂
          · obtain ⟨m, hm23, hmpar⟩ := hpar_pick b₂
            exact ⟨m, b₂, by omega, by simpa [add_comm] using hmpar, by omega,
              hv_odd i₁ m hp₁_gt2 hm23, validDiag_baseCount n p L i₂⟩
          · have hb₁_eq : b₁ = wt i₁ := by omega
            have hb₂_eq : b₂ = wt i₂ := by omega
            have hb₂_23 : b₂ + 1 = 2 ∨ b₂ + 1 = 3 := by
              dsimp only [wt] at hb₂_eq; split_ifs at hb₂_eq <;> omega
            have hndvd : ¬ (2 : ℤ) ∣ rem - ((b₁ + b₂ : ℕ) : ℤ) := fun hd ↦ hbase ⟨by omega, hd⟩
            have hnz : (rem - ((b₁ + b₂ : ℕ) : ℤ)) % 2 ≠ 0 :=
              fun hz ↦ hndvd (Int.dvd_of_emod_eq_zero hz)
            exact ⟨b₁, b₂ + 1, by omega, Int.modEq_iff_dvd.mpr
              ⟨-((rem - ((b₁ + b₂ : ℕ) : ℤ) - 1) / 2), by omega⟩, by omega,
              validDiag_baseCount n p L i₁, hv_odd i₂ (b₂ + 1) hp₂_gt2 hb₂_23⟩
    obtain ⟨c₁, c₂, hu2, hpar_rem, hbound, hsol₁, hsol₂⟩ := hchoice
    let c : Fin n.primeFactors.card → ℕ := fun i ↦
      if i = j then 0 else if i = i₁ then c₁ else if i = i₂ then c₂ else baseCount n p L i
    have hcj : c j = 0 := by simp [c]
    have hci₁ : c i₁ = c₁ := by simp [c, hi₁j]
    have hci₂ : c i₂ = c₂ := by simp [c, hi₂j, hi₁₂.symm]
    have hdist : (icgGraph n (D : Set ℕ)).dist 0 l ≤ ∑ i, c i := by
      refine dist_zero_le_sum_of_localSol hn hD hd_img hp_mem hp_inj l c fun m ↦ ?_
      rw [← hL_def]
      by_cases hmj : m = j
      · rw [hmj, hL_eq]
        refine localSol_zero_at_two_pair (hp_mem j) hpj2 hd_pos
          (fun i him ↦ h_div i j him.symm) hi₁j hi₂j hi₁₂ hval1 hval2 hcj (by omega) ?_
        have hT_eq : (∑ i ∈ T, ((d i / 2 : ℕ) : ℤ) * (c i : ℤ)) =
            ∑ i ∈ T, ((d i / 2 : ℕ) : ℤ) * (baseCount n p L i : ℤ) :=
          Finset.sum_congr rfl fun i hi ↦ by
            have hii₂ : i ≠ i₂ := (Finset.mem_erase.mp hi).1
            have hii₁ : i ≠ i₁ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hi)).1
            have hij : i ≠ j :=
              (Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi))).1
            simp [c, hij, hii₁, hii₂]
        rw [hT_eq, hci₁, hci₂]; exact hpar_rem
      · by_cases hmi₁ : m = i₁
        · rw [hmi₁]; exact localSol_self (hp_mem i₁) (h_nondiv i₁)
            (fun i him ↦ h_div i i₁ him.symm) (hci₁.symm ▸ hsol₁)
        · by_cases hmi₂ : m = i₂
          · rw [hmi₂]; exact localSol_self (hp_mem i₂) (h_nondiv i₂)
              (fun i him ↦ h_div i i₂ him.symm) (hci₂.symm ▸ hsol₂)
          · exact localSol_if_eq_baseCount (hp_mem m) (h_nondiv m)
              (fun i him ↦ h_div i m him.symm) (by simp [c, hmj, hmi₁, hmi₂])
    have hwj : wt j = 2 := by dsimp only [wt]; split_ifs <;> omega
    have hpt : ∀ i, c i + (if i = j then 2 else 0) + (if i = i₁ then wt i₁ else 0) +
        (if i = i₂ then wt i₂ else 0) ≤
        wt i + (if i = i₁ then c₁ else 0) + (if i = i₂ then c₂ else 0) := fun i ↦ by
      by_cases hij : i = j
      · subst hij; simp [c, hi₁j.symm, hi₂j.symm, hwj]
      · by_cases hii₁ : i = i₁
        · subst hii₁; simp only [c, hij, hi₁₂, ↓reduceIte]; omega
        · by_cases hii₂ : i = i₂
          · subst hii₂; simp only [c, hij, hii₁, ↓reduceIte]; omega
          · simpa [c, hij, hii₁, hii₂, wt] using baseCount_le_wt n p L i
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hpt i
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hsum
    rw [maxDiamBound_eq_sum_fin hp_mem hp_inj]
    dsimp only [wt] at hbound hsum ⊢; omega
  · exact dist_add_one_le_of_override hn hD hd_img hp_mem hp_inj h_nondiv h_div hαj hi₁j l hL_def
      fun h ↦ (hpL h).elim

/-- Sharpened multi-prime bound (lines 702–710 of Theorem 3.2): when `p i₁ = 2`,
`padicValNat 2 n = 1`, and `J` is a set of indices `j ≠ i₁` with
`1 < padicValNat (p j) n` and `padicValNat (p j) (d i₁) = 1`, the diameter satisfies
`(icgGraph n D).diam ≤ maxDiamBound n + 1 - J.card`. -/
theorem diam_le_maxDiamBound_add_one_sub_card_of_two_private {n : ℕ} (hn : 2 ≤ n) [NeZero n]
    {D : Finset ℕ} (hD : D ⊆ n.properDivisors) {d p : Fin n.primeFactors.card → ℕ}
    (hd_img : Finset.univ.image d = D) (hp_mem : ∀ i, p i ∈ n.primeFactors)
    (hp_inj : Function.Injective p) (h_nondiv : ∀ i, ¬ p i ∣ d i)
    (h_div : ∀ i j, j ≠ i → p j ∣ d i) {i₁ : Fin n.primeFactors.card}
    (hpi₁2 : p i₁ = 2) (hαi₁ : padicValNat 2 n = 1)
    {J : Finset (Fin n.primeFactors.card)}
    (hJ : ∀ j ∈ J, j ≠ i₁ ∧ 1 < padicValNat (p j) n ∧ padicValNat (p j) (d i₁) = 1) :
    (icgGraph n (D : Set ℕ)).diam ≤ maxDiamBound n + 1 - J.card := by
  classical
  have hconn := icgGraph_connected_of_full_rank_private hn hD hd_img hp_mem hp_inj h_nondiv
  have hd_pos : ∀ i, d i ≠ 0 := fun i ↦
    (Nat.pos_of_dvd_of_pos (Nat.mem_properDivisors.mp
      (hD (hd_img ▸ Finset.mem_image_of_mem d (Finset.mem_univ i)))).1 (by omega)).ne'
  have hi₁_not_J : i₁ ∉ J := fun hmem ↦ (hJ i₁ hmem).1 rfl
  rw [diam_icgGraph_le_iff_forall_dist_zero_le hconn]; intro l
  set L : ℤ := (l.val : ℤ) with hL_def
  let S_div := J.filter (fun j ↦ (p j : ℤ) ∣ L)
  let S_ndiv := J.filter (fun j ↦ ¬ (p j : ℤ) ∣ L)
  have hpart_J : S_div.card + S_ndiv.card = J.card := Finset.card_filter_add_card_filter_not _
  let wt : Fin n.primeFactors.card → ℕ := fun i ↦ if padicValNat (p i) n = 1 then 1 else 2
  have hwi₁ : wt i₁ = 1 := by dsimp only [wt]; rw [hpi₁2, hαi₁]; rfl
  have hwJ : ∀ j ∈ J, wt j = 2 := fun j hj ↦ by
    have := (hJ j hj).2.1; dsimp only [wt]; split_ifs <;> omega
  by_cases hS2 : 2 ≤ S_div.card
  · let c₁ : ℕ := if (2 : ℤ) ∣ L then 2 else 3
    let c : Fin n.primeFactors.card → ℕ := fun i ↦
      if i ∈ S_div then 0 else if i = i₁ then c₁ else baseCount n p L i
    have hi₁_not_S : i₁ ∉ S_div := fun h ↦ hi₁_not_J (Finset.mem_of_mem_filter i₁ h)
    have hci₁_eq : c i₁ = c₁ := by simp [c, hi₁_not_S]
    have hdist : (icgGraph n (D : Set ℕ)).dist 0 l ≤ ∑ i, c i := by
      refine dist_zero_le_sum_of_localSol hn hD hd_img hp_mem hp_inj l c fun m ↦ ?_
      rw [← hL_def]
      by_cases hmS : m ∈ S_div
      · obtain ⟨hmJ, ⟨L', hL'⟩⟩ := Finset.mem_filter.mp hmS
        obtain ⟨hmi₁, _, hval1⟩ := hJ m hmJ
        have hpm_gt2 := two_lt_prime_of_ne_two (hp_mem m)
          fun h ↦ hmi₁ (hp_inj (h.trans hpi₁2.symm))
        rw [hL']
        refine localSol_zero_via_single (hp_mem m) hd_pos (fun i him ↦ h_div i m him.symm)
          hmi₁.symm hval1 (by simp [c, hmS]) (Or.inl ⟨hpm_gt2, ?_⟩)
        rw [hci₁_eq]; dsimp only [c₁]; split_ifs <;> omega
      · by_cases hmi₁ : m = i₁
        · rw [hmi₁]
          refine localSol_self (hp_mem i₁) (h_nondiv i₁) (fun i him ↦ h_div i i₁ him.symm) ?_
          by_cases h2L : (2 : ℤ) ∣ L
          · exact Or.inr (Or.inr (Or.inl ⟨by simp [hci₁_eq, c₁, h2L], Or.inl (by rwa [hpi₁2])⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨by simp [hci₁_eq, c₁, h2L], Or.inr ⟨hpi₁2, h2L⟩⟩))
        · exact localSol_if_eq_baseCount (hp_mem m) (h_nondiv m)
            (fun i him ↦ h_div i m him.symm) (by simp [c, hmS, hmi₁])
    have hpt : ∀ i, c i + (if i ∈ S_div then 2 else 0) + (if i ∈ S_ndiv then 1 else 0) ≤
        wt i + (if i = i₁ then 2 else 0) := fun i ↦ by
      by_cases hiS : i ∈ S_div
      · obtain ⟨hiJ, hpL⟩ := Finset.mem_filter.mp hiS
        have hiN : i ∉ S_ndiv := fun hn' ↦ (Finset.mem_filter.mp hn').2 hpL
        simp [c, hiS, hiN, hwJ i hiJ]
      · by_cases hiN : i ∈ S_ndiv
        · obtain ⟨hiJ, hnd⟩ := Finset.mem_filter.mp hiN
          simp [c, hiS, hiN, (hJ i hiJ).1, baseCount, hnd, hwJ i hiJ]
        · by_cases hii₁ : i = i₁
          · subst hii₁
            have hc₁_le : c₁ ≤ 3 := by dsimp only [c₁]; split_ifs <;> omega
            simp only [hiS, hiN, ↓reduceIte, hci₁_eq, hwi₁]; omega
          · simpa [c, hiS, hiN, hii₁, wt] using baseCount_le_wt n p L i
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hpt i
    simp only [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
      smul_eq_mul, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hsum
    rw [maxDiamBound_eq_sum_fin hp_mem hp_inj]
    dsimp only [wt] at hsum; omega
  · have hdist := dist_zero_le_sum_of_localSol hn hD hd_img hp_mem hp_inj l
      (baseCount n p L) fun m ↦ by
        rw [← hL_def]
        exact localSol_if_eq_baseCount (hp_mem m) (h_nondiv m) (fun i him ↦ h_div i m him.symm) rfl
    have hpt : ∀ i, baseCount n p L i + (if i ∈ S_ndiv then 1 else 0) ≤ wt i := fun i ↦ by
      by_cases hiN : i ∈ S_ndiv
      · obtain ⟨hiJ, hnd⟩ := Finset.mem_filter.mp hiN
        simp [hiN, baseCount, hnd, hwJ i hiJ]
      · simpa [hiN, wt] using baseCount_le_wt n p L i
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hpt i
    simp only [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
      smul_eq_mul, mul_one] at hsum
    rw [maxDiamBound_eq_sum_fin hp_mem hp_inj]
    dsimp only [wt] at hsum; omega

/-- **Upper-bound half of Theorem 3.2**: if a full-rank private-prime divisor
system `(d, p)` satisfies neither `FullRankExtremalCondI` nor `FullRankExtremalCondII`, then
`(icgGraph n D).diam < maxDiamBound n`. -/
theorem diam_lt_maxDiamBound_of_not_extremal {n : ℕ} (hn : 2 ≤ n) [NeZero n] {D : Finset ℕ}
    (hD : D ⊆ n.properDivisors) {d p : Fin n.primeFactors.card → ℕ}
    (hd_img : Finset.univ.image d = D) (hp_mem : ∀ i, p i ∈ n.primeFactors)
    (hp_inj : Function.Injective p) (h_nondiv : ∀ i, ¬ p i ∣ d i)
    (h_div : ∀ i j, j ≠ i → p j ∣ d i) (hnotI : ¬ FullRankExtremalCondI n d p)
    (hnotII : ¬ FullRankExtremalCondII n d p) :
    (icgGraph n (D : Set ℕ)).diam < maxDiamBound n := by
  classical
  have hconn := icgGraph_connected_of_full_rank_private hn hD hd_img hp_mem hp_inj h_nondiv
  have hd_pos : ∀ i, d i ≠ 0 := fun i ↦
    (Nat.pos_of_dvd_of_pos (Nat.mem_properDivisors.mp
      (hD (hd_img ▸ Finset.mem_image_of_mem d (Finset.mem_univ i)))).1 (by omega)).ne'
  have hval_eq1_iff : ∀ i j : Fin n.primeFactors.card, i ≠ j →
      (¬ 1 < padicValNat (p j) (d i) ↔ padicValNat (p j) (d i) = 1) := fun i j hij ↦ by
    have hpj := (Nat.mem_primeFactors.mp (hp_mem j)).1
    have hge : 1 ≤ padicValNat (p j) (d i) := by
      rw [padicValNat_eq_fac hpj (d i)]
      exact hpj.factorization_pos_of_dvd (hd_pos i) (h_div i j hij.symm)
    omega
  by_cases hA : ∃ j i₁ : Fin n.primeFactors.card,
      1 < padicValNat (p j) n ∧ 2 < p j ∧ i₁ ≠ j ∧ padicValNat (p j) (d i₁) = 1 ∧ 2 < p i₁
  · obtain ⟨j, i₁, hαj, hpj2, hi₁j, hval1, hpi₁2⟩ := hA
    refine diam_lt_of_forall_dist_add_one_le hconn fun l ↦
      dist_add_one_le_of_override hn hD hd_img hp_mem hp_inj h_nondiv h_div hαj hi₁j l rfl
        fun ⟨L', hL'⟩ ↦ Or.inr ⟨2, by split_ifs <;> omega,
          Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr hpi₁2⟩)), ?_⟩
    rw [hL']
    exact localSol_zero_via_single (hp_mem j) hd_pos (fun i him ↦ h_div i j him.symm)
      hi₁j hval1 (by simp) (Or.inl ⟨hpj2, Or.inl (by simp [hi₁j])⟩)
  · by_cases hB : ∃ j i₁ i₂ : Fin n.primeFactors.card,
        1 < padicValNat (p j) n ∧ p j = 2 ∧ i₁ ≠ j ∧ i₂ ≠ j ∧ i₁ ≠ i₂ ∧
          padicValNat 2 (d i₁) = 1 ∧ padicValNat 2 (d i₂) = 1
    · obtain ⟨j, i₁, i₂, hαj, hpj2, hi₁j, hi₂j, hi₁₂, hval1, hval2⟩ := hB
      exact diam_lt_of_two_pair_val_one hn hD hd_img hp_mem hp_inj h_nondiv h_div hαj hpj2 hi₁j
        hi₂j hi₁₂ hval1 hval2
    · by_cases hC : ∃ j i₁ : Fin n.primeFactors.card,
          1 < padicValNat (p j) n ∧ p j = 2 ∧ i₁ ≠ j ∧ padicValNat 2 (d i₁) = 1
      · obtain ⟨j, i₁, hαj, hpj2, hi₁j, hval1⟩ := hC
        have hother : ∀ i, i ≠ i₁ → i ≠ j → 1 < padicValNat 2 (d i) := fun i hii₁ hij ↦ by
          by_contra hle
          have hv : padicValNat 2 (d i) = 1 :=
            hpj2 ▸ (hval_eq1_iff i j hij).mp (by rwa [hpj2])
          exact hB ⟨j, i₁, i, hαj, hpj2, hi₁j, hij, hii₁.symm, hval1, hv⟩
        have hp₁_gt2 :=
          two_lt_prime_of_ne_two (hp_mem i₁) fun h ↦ hi₁j (hp_inj (h.trans hpj2.symm))
        refine diam_lt_of_forall_dist_add_one_le hconn fun l ↦ ?_
        set L : ℤ := (l.val : ℤ) with hL_def
        refine dist_add_one_le_of_override hn hD hd_img hp_mem hp_inj h_nondiv h_div hαj hi₁j l
          hL_def fun ⟨L', hL'⟩ ↦ ?_
        by_cases hsimple : ¬ (2 : ℤ) ∣ L' ∧ (p i₁ : ℤ) ∣ L ∧ padicValNat (p i₁) n = 1
        · exact Or.inl ⟨i₁, hsimple.2.2, hsimple.2.1⟩
        · let c₁ : ℕ := if (2 : ℤ) ∣ L' then 2 else if (p i₁ : ℤ) ∣ L then 3 else 1
          refine Or.inr ⟨c₁, ?_, ?_, ?_⟩
          · by_cases h1 : (2 : ℤ) ∣ L'
            · simp only [c₁, h1, ↓reduceIte]; split_ifs <;> omega
            · by_cases h2 : (p i₁ : ℤ) ∣ L
              · by_cases h3 : padicValNat (p i₁) n = 1
                · exact False.elim (hsimple ⟨h1, h2, h3⟩)
                · simp only [c₁, h1, h2, h3, ↓reduceIte]; omega
              · simp only [c₁, h1, h2, ↓reduceIte]; split_ifs <;> omega
          · dsimp only [c₁]; split_ifs with h1 h2
            · exact Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr hp₁_gt2⟩))
            · exact Or.inr (Or.inr (Or.inr ⟨rfl, Or.inl hp₁_gt2⟩))
            · exact Or.inr (Or.inl ⟨rfl, h2⟩)
          · rw [hL']
            refine localSol_zero_via_single (hp_mem j) hd_pos (fun i him ↦ h_div i j him.symm)
              hi₁j (hpj2.symm ▸ hval1) (by simp) (Or.inr ⟨hpj2, hother, ?_⟩)
            simp only [hi₁j, ↓reduceIte, c₁]
            by_cases h1 : (2 : ℤ) ∣ L'
            · exact Or.inl ⟨by simp [h1], h1⟩
            · by_cases h2 : (p i₁ : ℤ) ∣ L
              · exact Or.inr ⟨Or.inr (by simp [h1, h2]), h1⟩
              · exact Or.inr ⟨Or.inl (by simp [h1, h2]), h1⟩
      · rw [FullRankExtremalCondI_def] at hnotI; push Not at hnotI
        obtain ⟨j, hαj, i₁, hi₁j, hle1⟩ := hnotI
        have hval1 : padicValNat (p j) (d i₁) = 1 := (hval_eq1_iff i₁ j hi₁j).mp (by omega)
        have hpj_gt2 := two_lt_prime_of_ne_two (hp_mem j) fun h2 ↦
          hC ⟨j, i₁, hαj, h2, hi₁j, h2 ▸ hval1⟩
        have hpi₁_eq2 : p i₁ = 2 := by
          by_contra hne
          exact hA ⟨j, i₁, hαj, hpj_gt2, hi₁j, hval1, two_lt_prime_of_ne_two (hp_mem i₁) hne⟩
        rcases eq_or_lt_of_le (padicValNat_pos_of_mem (hp_mem i₁)) with hαi₁_1 | hαi₁_gt1
        · have hα2_1 : padicValNat 2 n = 1 := hpi₁_eq2 ▸ hαi₁_1.symm
          have hn_mod4 := (padicValNat_two_eq_one_iff_mod_four (hpi₁_eq2 ▸ hp_mem i₁)).mp hα2_1
          have hj_only_i₁ : ∀ i : Fin n.primeFactors.card,
              i ≠ i₁ → i ≠ j → 1 < padicValNat (p j) (d i) := fun i hii₁ hij ↦ by
            by_contra hle
            exact hA ⟨j, i, hαj, hpj_gt2, hij, (hval_eq1_iff i j hij).mp hle,
              two_lt_prime_of_ne_two (hp_mem i) fun h2 ↦ hii₁ (hp_inj (h2.trans hpi₁_eq2.symm))⟩
          have hex_j' : ∃ j' : Fin n.primeFactors.card, j' ≠ j ∧ 1 < padicValNat (p j') n ∧
              ∃ i' : Fin n.primeFactors.card, i' ≠ j' ∧ padicValNat (p j') (d i') = 1 := by
            by_contra hall_m; push Not at hall_m
            refine hnotII ((FullRankExtremalCondII_def n d p).mpr ⟨hn_mod4, i₁, j, hpi₁_eq2,
              hi₁j.symm, hαj, hval1, hj_only_i₁, fun m hmj hαm i him ↦ ?_⟩)
            by_contra hle; exact hall_m m hmj hαm i him ((hval_eq1_iff i m him).mp hle)
          obtain ⟨j', hj'j, hαj', i', hi'j', hval1'⟩ := hex_j'
          have hpj'_gt2 := two_lt_prime_of_ne_two (hp_mem j') fun h2 ↦
            hC ⟨j', i', hαj', h2, hi'j', h2 ▸ hval1'⟩
          have hpi'_eq2 : p i' = 2 := by
            by_contra hne
            exact hA ⟨j', i', hαj', hpj'_gt2, hi'j', hval1',
              two_lt_prime_of_ne_two (hp_mem i') hne⟩
          have hi'_eq : i' = i₁ := hp_inj (hpi'_eq2.trans hpi₁_eq2.symm)
          let J : Finset (Fin n.primeFactors.card) := {j, j'}
          have hJ_card : J.card = 2 := Finset.card_pair hj'j.symm
          have hle_diam := diam_le_maxDiamBound_add_one_sub_card_of_two_private hn hD hd_img
            hp_mem hp_inj h_nondiv h_div hpi₁_eq2 hα2_1 (J := J) fun m hm ↦ by
              rcases Finset.mem_insert.mp hm with rfl | hm'
              · exact ⟨hi₁j.symm, hαj, hval1⟩
              · rw [Finset.mem_singleton.mp hm']
                exact ⟨(hi'_eq ▸ hi'j').symm, hαj', hi'_eq ▸ hval1'⟩
          have hmax_ge : 5 ≤ maxDiamBound n := by
            rw [maxDiamBound_eq_sum_fin hp_mem hp_inj]
            let wt : Fin n.primeFactors.card → ℕ :=
              fun i ↦ if padicValNat (p i) n = 1 then 1 else 2
            have hle_sum := Finset.sum_le_sum_of_subset (f := wt)
              (Finset.subset_univ (insert i₁ {j, j'}))
            have hi₁_not : i₁ ∉ ({j, j'} : Finset (Fin n.primeFactors.card)) := by
              intro hm; rcases Finset.mem_insert.mp hm with h1 | h2
              · exact hi₁j h1
              · exact (hi'_eq ▸ hi'j') (Finset.mem_singleton.mp h2)
            rw [Finset.sum_insert hi₁_not, Finset.sum_pair hj'j.symm] at hle_sum
            have hw1 : wt i₁ = 1 := by dsimp only [wt]; rw [hpi₁_eq2, hα2_1]; rfl
            have hwj : wt j = 2 := by dsimp only [wt]; split_ifs <;> omega
            have hwj' : wt j' = 2 := by dsimp only [wt]; split_ifs <;> omega
            dsimp only [wt] at hw1 hwj hwj' hle_sum; omega
          omega
        · refine diam_lt_of_forall_dist_add_one_le hconn fun l ↦ ?_
          set L : ℤ := (l.val : ℤ) with hL_def
          refine dist_add_one_le_of_override hn hD hd_img hp_mem hp_inj h_nondiv h_div hαj hi₁j l
            hL_def fun ⟨L', hL'⟩ ↦ ?_
          let c₁ : ℕ := if (2 : ℤ) ∣ L then 2 else 3
          refine Or.inr ⟨c₁, ?_, ?_, ?_⟩
          · have hw1 : (if padicValNat (p i₁) n = 1 then 1 else 2) = 2 := by split_ifs <;> omega
            dsimp only [c₁]; split_ifs <;> omega
          · by_cases h2L : (2 : ℤ) ∣ L
            · exact Or.inr (Or.inr (Or.inl ⟨by simp [c₁, h2L], Or.inl (by rwa [hpi₁_eq2])⟩))
            · exact Or.inr (Or.inr (Or.inr ⟨by simp [c₁, h2L], Or.inr ⟨hpi₁_eq2, h2L⟩⟩))
          · rw [hL']
            refine localSol_zero_via_single (hp_mem j) hd_pos (fun i him ↦ h_div i j him.symm)
              hi₁j hval1 (by simp) (Or.inl ⟨hpj_gt2, ?_⟩)
            simp only [hi₁j, ↓reduceIte, c₁]; split_ifs <;> omega

end Papers.arxiv_2307_09081
