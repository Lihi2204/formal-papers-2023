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

public import Papers.arxiv_2307_09081.CoprimeMaximal
public import Papers.arxiv_2307_09081.FullRankExtremal
public import Papers.arxiv_2307_09081.SubRankExtremal
public import Papers.arxiv_2307_09081.SubRankModExtremal

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2307_09081.SubRankBound

/-!
# Maximal Diameter Formula by Order and Divisor-Set Cardinality

This module formalizes Eq. and the global maximal diameter theorem (Section 1,
lines 159–167 and 323–332; Section 3, lines 1210–1240) of Milan Bašić, Aleksandar Ilić, and
Aleksandar Stamenković, *Maximal diameter of integral circulant graphs* (`arXiv:2307.09081v1`,
`arXiv:2307.09081`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2307_09081.maxDiamByOrderCard`,
  `Papers.arxiv_2307_09081.maxDiamByOrderCard_def`: the seven-branch formula
  for the maximal diameter at prescribed order `n` and divisor-set cardinality `t`.
* `Papers.arxiv_2307_09081.diam_icgGraph_le_maxDiamByOrderCard_of_lt_card`,
  `Papers.arxiv_2307_09081.diam_icgGraph_le_maxDiamByOrderCard_of_private`,
  `Papers.arxiv_2307_09081.exists_private_diam_eq_maxDiamByOrderCard`: upper bounds (for all
  connected `D` with `D.card < k`, and all private-prime `D` with `D.card ≤ k`) and universal
  attainability across all seven branches.
* `Papers.arxiv_2307_09081.counterexample_eqn_main_270`: non-minimal full-rank counterexample
  at `n = 270`, `D = {9, 10, 90}` (`D.card = 3 = k`, `diam = 5 > 4 = maxDiamBound 270`).
* `Papers.arxiv_2307_09081.diam_icgGraph_le_globalMax`,
  `Papers.arxiv_2307_09081.exists_diam_eq_globalMax`,
  `Papers.arxiv_2307_09081.not_diam_eq_two_mul_card_add_one_of_card_lt`: global maximal
  diameter over all connected `icgGraph n D` (`maxDiamBound n + 1` when `n % 4 = 2` and
  `2 ≤ simplePrimeCount n`, otherwise `maxDiamBound n`), attainability with `D.card ≤ k`, and
  unattainability of `2 * D.card + 1` for `k < D.card`.
* `Papers.arxiv_2307_09081.counterexample_global_max_two`,
  `Papers.arxiv_2307_09081.counterexample_global_max_eighteen`: boundary counterexamples showing
  `2 ≤ simplePrimeCount n` is required when `n % 4 = 2`.

## Source correspondence

* `elsarticle-template-1-num.tex`, Section 3, Eq.
  (`\label{eqn:main}`, lines 1211–1222), global maximal diameter derivation (lines 1224–1240), and
  Section 1 (lines 323–332).

## Formalization Notes

1. Section 1 (line 324 of `arXiv:2307.09081v1`): swaps `r(n) + 1` and `r(n)` between
   `n ∉ 4ℕ + 2` and `n ∈ 4ℕ + 2`; the paper's abstract (line 162) and Section 3 (line 1240)
   state the intended order (`r(n) + 1` when `n ≡ 2 (mod 4)`).
2. Abstract / Section 1 / Section 3 (lines 162, 324, 1240): for `n ≡ 2 (mod 4)` with
   `simplePrimeCount n = 1` (e.g. `n = 2` or `n = 18`), the true global maximum is `r(n)` rather
   than `r(n) + 1` (`counterexample_global_max_two`, `counterexample_global_max_eighteen`).
3. Section 3 (Eq. `\label{eqn:main}`, line 1214): the `t = k` branch `r(n)` requires minimal
   connectedness (`privatePrimes` nonempty) and fails for non-minimal `D` (`n = 270`,
   `D = {9, 10, 90}` has `D.card = 3 = k` and `diam = 5 > 4 = r(270)`;
   `counterexample_eqn_main_270`).
-/

public section

namespace Papers.arxiv_2307_09081

open SimpleGraph

/-! ### 1. Seven-Branch Formula of Eq. and Upper Bounds -/

/-- The seven-branch maximal diameter formula of Eq. as a function of
graph order `n` and divisor-set cardinality `t`. -/
def maxDiamByOrderCard (n t : ℕ) : ℕ :=
  let k := n.primeFactors.card
  let s := simplePrimeCount n
  if t = k then maxDiamBound n
  else if n % 4 = 2 ∧ 2 ≤ s ∧ k - s / 2 ≤ t ∧ t < k then maxDiamBound n + 1
  else if n % 4 ≠ 2 ∧ 2 ≤ s ∧ k - s / 2 ≤ t ∧ t < k then maxDiamBound n
  else if Even n ∧ 2 ≤ s ∧ t < k - s / 2 then 2 * t + 1
  else if Odd n ∧ 2 ≤ s ∧ t < k - s / 2 then 2 * t
  else if Even n ∧ s ≤ 1 ∧ t < k then 2 * t + 1
  else if Odd n ∧ s ≤ 1 ∧ t < k then 2 * t
  else 0

theorem maxDiamByOrderCard_def (n t : ℕ) :
    maxDiamByOrderCard n t =
      let k := n.primeFactors.card
      let s := simplePrimeCount n
      if t = k then maxDiamBound n
      else if n % 4 = 2 ∧ 2 ≤ s ∧ k - s / 2 ≤ t ∧ t < k then maxDiamBound n + 1
      else if n % 4 ≠ 2 ∧ 2 ≤ s ∧ k - s / 2 ≤ t ∧ t < k then maxDiamBound n
      else if Even n ∧ 2 ≤ s ∧ t < k - s / 2 then 2 * t + 1
      else if Odd n ∧ 2 ≤ s ∧ t < k - s / 2 then 2 * t
      else if Even n ∧ s ≤ 1 ∧ t < k then 2 * t + 1
      else if Odd n ∧ s ≤ 1 ∧ t < k then 2 * t
      else 0 := by rfl

private lemma exists_fin_enum_md (S : Finset ℕ) :
    ∃ d : Fin S.card → ℕ, Finset.univ.image d = S := by
  let e : Fin S.card ≃ S := S.equivFin.symm
  refine ⟨fun i ↦ (e i).1, ?_⟩
  ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e i).2, fun hx ↦ ⟨e.symm ⟨x, hx⟩, by simp⟩⟩

/-- Sub-rank upper bound for Eq.: for every `2 ≤ n` (`[NeZero n]`) and
every connected `D ⊆ n.properDivisors` with `D.card < n.primeFactors.card`,
`(icgGraph n D).diam ≤ maxDiamByOrderCard n D.card`. -/
theorem diam_icgGraph_le_maxDiamByOrderCard_of_lt_card {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    {D : Finset ℕ} (hD : D ⊆ n.properDivisors) (hconn : (icgGraph n (D : Set ℕ)).Connected)
    (ht : D.card < n.primeFactors.card) :
    (icgGraph n (D : Set ℕ)).diam ≤ maxDiamByOrderCard n D.card := by
  obtain ⟨D', t', d', p', hD'_sub, hcard', _, _, hd'_img, _, hconn', hdiam_le, hD'_prop,
    hp'_mem, hp'_inj, h_nondiv, h_div⟩ := exists_minimal_connected_private_primes hn hD hconn
  have hD'_sub_prop : D' ⊆ n.properDivisors := hD'_sub.trans hD
  have ht'_le : t' ≤ D.card := hcard' ▸ Finset.card_le_card hD'_sub
  rw [maxDiamByOrderCard_def]
  have hne : D.card ≠ n.primeFactors.card := ht.ne
  simp only [hne, ↓reduceIte]
  by_cases hs : 2 ≤ simplePrimeCount n
  · by_cases hrange : n.primeFactors.card - simplePrimeCount n / 2 ≤ D.card
    · by_cases hn4 : n % 4 = 2
      · simp only [hn4, hs, hrange, ht, and_self, ↓reduceIte]
        exact hdiam_le.trans (diam_icgGraph_le_maxDiamBound_add_one_of_sub_rank hn hn4 hD'_sub_prop
          hconn' hd'_img hp'_mem hp'_inj h_nondiv h_div)
      · simp only [hn4, false_and, ↓reduceIte, hs, hrange, ht, ne_eq, not_false_eq_true, and_self]
        exact hdiam_le.trans (diam_icgGraph_le_maxDiamBound_of_sub_rank hn hn4 hD'_sub_prop
          hconn' hd'_img hp'_mem hp'_inj h_nondiv h_div)
    · have hlt : D.card < n.primeFactors.card - simplePrimeCount n / 2 := by omega
      have hn4_not : ¬ (n % 4 = 2 ∧ 2 ≤ simplePrimeCount n ∧
          n.primeFactors.card - simplePrimeCount n / 2 ≤ D.card ∧
          D.card < n.primeFactors.card) := fun h ↦ hrange h.2.2.1
      have hn4_not' : ¬ (n % 4 ≠ 2 ∧ 2 ≤ simplePrimeCount n ∧
          n.primeFactors.card - simplePrimeCount n / 2 ≤ D.card ∧
          D.card < n.primeFactors.card) := fun h ↦ hrange h.2.2.1
      simp only [hn4_not, ↓reduceIte, hn4_not']
      rcases Nat.even_or_odd n with heven | hodd
      · simp only [heven, hs, hlt, and_self, ↓reduceIte]
        have h2 := diam_icgGraph_le_two_mul_add_one_of_even hn heven hD'_sub_prop hconn' hd'_img
        omega
      · have hnot_even : ¬ Even n := Nat.not_even_iff_odd.mpr hodd
        simp only [hnot_even, false_and, ↓reduceIte, hodd, hs, hlt, and_self]
        have h2 := diam_icgGraph_le_two_mul_of_odd hn hodd hD'_sub_prop hconn' hd'_img
        omega
  · have hs1 : simplePrimeCount n ≤ 1 := by omega
    have h1 : ¬ (n % 4 = 2 ∧ 2 ≤ simplePrimeCount n ∧
        n.primeFactors.card - simplePrimeCount n / 2 ≤ D.card ∧
        D.card < n.primeFactors.card) := fun h ↦ hs h.2.1
    have h2 : ¬ (n % 4 ≠ 2 ∧ 2 ≤ simplePrimeCount n ∧
        n.primeFactors.card - simplePrimeCount n / 2 ≤ D.card ∧
        D.card < n.primeFactors.card) := fun h ↦ hs h.2.1
    have h3 : ¬ (Even n ∧ 2 ≤ simplePrimeCount n ∧
        D.card < n.primeFactors.card - simplePrimeCount n / 2) := fun h ↦ hs h.2.1
    have h4 : ¬ (Odd n ∧ 2 ≤ simplePrimeCount n ∧
        D.card < n.primeFactors.card - simplePrimeCount n / 2) := fun h ↦ hs h.2.1
    simp only [h1, ↓reduceIte, h2, h3, h4]
    rcases Nat.even_or_odd n with heven | hodd
    · simp only [heven, hs1, ht, and_self, ↓reduceIte]
      have hbd := diam_icgGraph_le_two_mul_add_one_of_even hn heven hD'_sub_prop hconn' hd'_img
      omega
    · have hnot_even : ¬ Even n := Nat.not_even_iff_odd.mpr hodd
      simp only [hnot_even, false_and, ↓reduceIte, hodd, hs1, ht, and_self]
      have hbd := diam_icgGraph_le_two_mul_of_odd hn hodd hD'_sub_prop hconn' hd'_img
      omega

/-- Unified upper bound for Eq.: for every `2 ≤ n` (`[NeZero n]`) and
every connected private-prime divisor system `D ⊆ n.properDivisors` with
`D.card ≤ n.primeFactors.card`, `(icgGraph n D).diam ≤ maxDiamByOrderCard n D.card`. -/
theorem diam_icgGraph_le_maxDiamByOrderCard_of_private {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    {D : Finset ℕ} (hD : D ⊆ n.properDivisors) (hconn : (icgGraph n (D : Set ℕ)).Connected)
    (hpriv : ∀ x ∈ D, (privatePrimes n D x).Nonempty) (hle : D.card ≤ n.primeFactors.card) :
    (icgGraph n (D : Set ℕ)).diam ≤ maxDiamByOrderCard n D.card := by
  rcases eq_or_lt_of_le hle with heq | hlt
  · rw [maxDiamByOrderCard_def]
    simp only [heq, ↓reduceIte]
    exact diam_icgGraph_le_maxDiamBound_of_card_eq_private hn hD heq hpriv
  · exact diam_icgGraph_le_maxDiamByOrderCard_of_lt_card hn hD hconn hlt

/-! ### 2. Partition Construction and Attainability Across All Seven Branches -/

private lemma prod_primeFactors_pow_padicValNat {n : ℕ} (hn0 : n ≠ 0) :
    (∏ q ∈ n.primeFactors, q ^ padicValNat q n) = n := by
  calc ∏ q ∈ n.primeFactors, q ^ padicValNat q n
      = ∏ q ∈ n.factorization.support, q ^ n.factorization q := by
        rw [Nat.support_factorization]
        exact Finset.prod_congr rfl fun q hq ↦ by
          have hqp := Nat.prime_of_mem_primeFactors hq
          rw [Nat.padicValNat_def, ← Nat.factorization_def n hqp]
    _ = n := Nat.prod_factorization_pow_eq_self hn0

private lemma padicValNat_pos_of_pf_md {n q : ℕ} (hq : q ∈ n.primeFactors) :
    1 ≤ padicValNat q n := by
  obtain ⟨hp, hd, hn0⟩ := Nat.mem_primeFactors.mp hq
  rw [Nat.padicValNat_def, ← Nat.factorization_def n hp]
  exact hp.factorization_pos_of_dvd hn0 hd

private lemma prime_sq_dvd_iff_one_lt_padicValNat_md {p d : ℕ} (hp : p.Prime) (hd0 : d ≠ 0) :
    p ^ 2 ∣ d ↔ 1 < padicValNat p d := by
  rw [Nat.padicValNat_def, ← Nat.factorization_def d hp, hp.pow_dvd_iff_le_factorization hd0]
  omega

private lemma build_divisor_system_of_partition {n t : ℕ} (hn : 2 ≤ n) [NeZero n]
    (P : Fin t → Finset ℕ) (ht : 1 ≤ t) (hP_ne : ∀ i, (P i).Nonempty)
    (hP_sub : ∀ i, P i ⊆ n.primeFactors) (hP_disj : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    (hP_union : Finset.univ.biUnion P = n.primeFactors) :
    ∃ d : Fin t → ℕ,
      (Finset.univ.image d) ⊆ n.properDivisors ∧
      (Finset.univ.image d).card = t ∧
      (icgGraph n ((Finset.univ.image d) : Set ℕ)).Connected ∧
      (∀ x ∈ Finset.univ.image d, (privatePrimes n (Finset.univ.image d) x).Nonempty) ∧
      Function.Injective d ∧
      (∀ i, d i ∣ n) ∧
      (∀ i, privatePrimes n (Finset.univ.image d) (d i) = P i) ∧
      (∀ i q, q ∈ n.primeFactors \ P i → q ∣ d i ∧ padicValNat q (d i) = padicValNat q n) := by
  classical
  let d : Fin t → ℕ := fun i ↦ ∏ q ∈ n.primeFactors \ P i, q ^ padicValNat q n
  let D : Finset ℕ := Finset.univ.image d
  have hn0 : n ≠ 0 := by omega
  have hprod_eq : ∀ i : Fin t, (∏ q ∈ P i, q ^ padicValNat q n) * d i = n := fun i ↦ by
    rw [mul_comm, Finset.prod_sdiff (hP_sub i)]
    exact prod_primeFactors_pow_padicValNat hn0
  have hd_dvd : ∀ i, d i ∣ n := fun i ↦ ⟨∏ q ∈ P i, q ^ padicValNat q n, (hprod_eq i).symm.trans
    (mul_comm _ _)⟩
  have hd_pos : ∀ i, 0 < d i := fun i ↦ Nat.pos_of_dvd_of_pos (hd_dvd i) (by omega)
  have hd_prop : ∀ i, d i ∈ n.properDivisors := fun i ↦ by
    obtain ⟨q₀, hq₀⟩ := hP_ne i
    have hq₀_pf := hP_sub i hq₀
    have hq₀_pr := Nat.prime_of_mem_primeFactors hq₀_pf
    have hq₀_val := padicValNat_pos_of_pf_md hq₀_pf
    have hq₀_ge : 2 ≤ q₀ ^ padicValNat q₀ n :=
      (hq₀_pr.two_le).trans (Nat.le_self_pow (by omega) q₀)
    have hm_ge : 2 ≤ ∏ q ∈ P i, q ^ padicValNat q n :=
      hq₀_ge.trans (Nat.le_of_dvd (Finset.prod_pos fun q hq ↦ pow_pos
        (Nat.prime_of_mem_primeFactors (hP_sub i hq)).pos _)
        (Finset.dvd_prod_of_mem (fun q ↦ q ^ padicValNat q n) hq₀))
    refine Nat.mem_properDivisors.mpr ⟨hd_dvd i, ?_⟩
    have hlt : 1 * d i < (∏ q ∈ P i, q ^ padicValNat q n) * d i :=
      Nat.mul_lt_mul_of_pos_right (by omega) (hd_pos i)
    rwa [one_mul, hprod_eq i] at hlt
  have hnd : ∀ i q, q ∈ P i → ¬ q ∣ d i := fun i q hq hdvd ↦ by
    have hqp := Nat.prime_of_mem_primeFactors (hP_sub i hq)
    have hcop : Nat.Coprime q (d i) := by
      dsimp only [d]
      refine Finset.prod_induction _ (fun m ↦ Nat.Coprime q m)
        (fun _ _ ha hb ↦ ha.mul_right hb) (Nat.coprime_one_right q) fun r hr ↦ ?_
      have hr' := Finset.mem_sdiff.mp hr
      have hrp := Nat.prime_of_mem_primeFactors hr'.1
      have hne : q ≠ r := fun h ↦ hr'.2 (h ▸ hq)
      exact ((Nat.coprime_primes hqp hrp).mpr hne).pow_right _
    exact hqp.not_dvd_one (hcop.symm ▸ Nat.dvd_gcd hdvd (dvd_refl q))
  have hval_out : ∀ i q, q ∈ n.primeFactors \ P i →
      q ∣ d i ∧ padicValNat q (d i) = padicValNat q n := fun i q hq ↦ by
    obtain ⟨hq_pf, _⟩ := Finset.mem_sdiff.mp hq
    have hqp := Nat.prime_of_mem_primeFactors hq_pf
    have hpow_dvd : q ^ padicValNat q n ∣ d i := Finset.dvd_prod_of_mem _ hq
    have hval_ge : padicValNat q n ≤ padicValNat q (d i) := by
      rw [Nat.padicValNat_def, ← Nat.factorization_def _ hqp] at hpow_dvd
      rw [Nat.padicValNat_def, Nat.padicValNat_def, ← Nat.factorization_def _ hqp,
        ← Nat.factorization_def _ hqp]
      exact (hqp.pow_dvd_iff_le_factorization (hd_pos i).ne').mp hpow_dvd
    have hval_le : padicValNat q (d i) ≤ padicValNat q n := by
      rw [Nat.padicValNat_def, Nat.padicValNat_def, ← Nat.factorization_def _ hqp,
        ← Nat.factorization_def _ hqp]
      exact Nat.factorization_le_iff_dvd (hd_pos i).ne' hn0 |>.mpr (hd_dvd i) q
    have hval_eq : padicValNat q (d i) = padicValNat q n := by omega
    have h1 := padicValNat_pos_of_pf_md hq_pf
    exact ⟨(dvd_pow_self q (by omega)).trans hpow_dvd, hval_eq⟩
  have hd_inj : Function.Injective d := fun i j hij ↦ by
    by_contra hne
    obtain ⟨q, hq⟩ := hP_ne i
    have hq_out : q ∈ n.primeFactors \ P j :=
      Finset.mem_sdiff.mpr ⟨hP_sub i hq, Finset.disjoint_left.mp (hP_disj i j hne) hq⟩
    exact hnd i q hq (hij ▸ (hval_out j q hq_out).1)
  have hD_sub : D ⊆ n.properDivisors := fun x hx ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact hd_prop i
  have hD_card : D.card = t := by
    rw [Finset.card_image_of_injective _ hd_inj, Finset.card_fin]
  have hpriv_eq : ∀ i, privatePrimes n D (d i) = P i := fun i ↦ by
    ext q
    simp only [mem_privatePrimes_iff]
    constructor
    · rintro ⟨hq_pf, hq_nd, hq_other⟩
      obtain ⟨j, _, hqj⟩ := Finset.mem_biUnion.mp (hP_union.symm ▸ hq_pf)
      by_cases hji : j = i
      · exact hji ▸ hqj
      · exact absurd (hq_other (d j) (Finset.mem_image_of_mem d (Finset.mem_univ j))
          (hd_inj.ne hji)) (hnd j q hqj)
    · intro hq
      refine ⟨hP_sub i hq, hnd i q hq, fun d' hd' hne ↦ ?_⟩
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hd'
      have hji : j ≠ i := fun h ↦ hne (h ▸ rfl)
      exact (hval_out j q (Finset.mem_sdiff.mpr
        ⟨hP_sub i hq, Finset.disjoint_left.mp (hP_disj i j hji.symm) hq⟩)).1
  have hpriv_ne : ∀ x ∈ D, (privatePrimes n D x).Nonempty := fun x hx ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    rw [hpriv_eq i]; exact hP_ne i
  have hgcd : D.gcd id = 1 := by
    by_contra hne
    obtain ⟨q, hqp, hqg⟩ := Nat.exists_prime_and_dvd hne
    let i₀ : Fin t := ⟨0, ht⟩
    have hqd₀ : q ∣ d i₀ :=
      hqg.trans (Finset.gcd_dvd (Finset.mem_image_of_mem d (Finset.mem_univ i₀)))
    have hq_pf : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hqp, hqd₀.trans (hd_dvd i₀), hn0⟩
    obtain ⟨j, _, hqj⟩ := Finset.mem_biUnion.mp (hP_union.symm ▸ hq_pf)
    exact hnd j q hqj (hqg.trans (Finset.gcd_dvd (Finset.mem_image_of_mem d (Finset.mem_univ j))))
  have hconn : (icgGraph n (D : Set ℕ)).Connected :=
    (icgGraph_connected_iff_gcd_eq_one hn hD_sub).mpr hgcd
  exact ⟨d, hD_sub, hD_card, hconn, hpriv_ne, hd_inj, hd_dvd, hpriv_eq, hval_out⟩

private lemma exists_partition_ge_two (R : Finset ℕ) (m : ℕ) (hm : 1 ≤ m) (hR : 2 * m ≤ R.card) :
    ∃ B : Fin m → Finset ℕ, (∀ j, 2 ≤ (B j).card) ∧ (∀ j, B j ⊆ R) ∧
      (∀ j₁ j₂, j₁ ≠ j₂ → Disjoint (B j₁) (B j₂)) ∧ Finset.univ.biUnion B = R := by
  classical
  let e : Fin R.card ≃ R := R.equivFin.symm
  let bucket : Fin R.card → Fin m := fun idx ↦ ⟨min (idx.1 / 2) (m - 1), by omega⟩
  let B : Fin m → Finset ℕ := fun j ↦
    (Finset.univ.filter (fun idx : Fin R.card ↦ bucket idx = j)).image (fun idx ↦ (e idx).1)
  refine ⟨B, fun j ↦ ?_, fun j x hx ↦ ?_, fun j₁ j₂ hne ↦ ?_, ?_⟩
  · let a₀ : Fin R.card := ⟨2 * j.1, by omega⟩
    let a₁ : Fin R.card := ⟨2 * j.1 + 1, by omega⟩
    have ha₀ : bucket a₀ = j := Fin.ext (by dsimp [bucket, a₀]; omega)
    have ha₁ : bucket a₁ = j := Fin.ext (by dsimp [bucket, a₁]; omega)
    have hpair : ({(e a₀).1, (e a₁).1} : Finset ℕ) ⊆ B j := Finset.insert_subset_iff.mpr
      ⟨Finset.mem_image.mpr ⟨a₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha₀⟩, rfl⟩,
        Finset.singleton_subset_iff.mpr
          (Finset.mem_image.mpr ⟨a₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha₁⟩, rfl⟩)⟩
    have hne_val : (e a₀).1 ≠ (e a₁).1 := fun heq ↦ by
      have := congrArg Fin.val (e.injective (Subtype.ext heq))
      dsimp [a₀, a₁] at this; omega
    simpa [Finset.card_pair hne_val] using Finset.card_le_card hpair
  · obtain ⟨idx, _, rfl⟩ := Finset.mem_image.mp hx; exact (e idx).2
  · rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    obtain ⟨idx₁, hm₁, rfl⟩ := Finset.mem_image.mp hx₁
    obtain ⟨idx₂, hm₂, heq⟩ := Finset.mem_image.mp hx₂
    have heq' : idx₁ = idx₂ := e.injective (Subtype.ext heq.symm)
    subst heq'
    exact hne ((Finset.mem_filter.mp hm₁).2.symm.trans (Finset.mem_filter.mp hm₂).2)
  · ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, B, Finset.mem_image,
      Finset.mem_filter]
    constructor
    · rintro ⟨j, idx, _, rfl⟩; exact (e idx).2
    · intro hx
      refine ⟨bucket (e.symm ⟨x, hx⟩), e.symm ⟨x, hx⟩, rfl, by simp⟩

private lemma exists_partition_eq_two (S₀ : Finset ℕ) (u : ℕ) (hu : 1 ≤ u)
    (hS₀ : S₀.card = 2 * u) :
    ∃ B : Fin u → Finset ℕ, (∀ j, (B j).card = 2) ∧ (∀ j, B j ⊆ S₀) ∧
      (∀ j₁ j₂, j₁ ≠ j₂ → Disjoint (B j₁) (B j₂)) ∧ Finset.univ.biUnion B = S₀ := by
  classical
  obtain ⟨B, hB_ge, hB_sub, hB_disj, hB_union⟩ := exists_partition_ge_two S₀ u hu (by omega)
  have hsum_card : ∑ j : Fin u, (B j).card = 2 * u := by
    rw [← Finset.card_biUnion (fun j₁ _ j₂ _ hne ↦ hB_disj j₁ j₂ hne), hB_union, hS₀]
  refine ⟨B, fun j ↦ ?_, hB_sub, hB_disj, hB_union⟩
  by_contra hne2
  have hgt2 : 3 ≤ (B j).card := by have := hB_ge j; omega
  have hsum_ge : 2 * u + 1 ≤ ∑ i : Fin u, (B i).card := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    have her : ∑ i ∈ Finset.univ.erase j, 2 ≤ ∑ i ∈ Finset.univ.erase j, (B i).card :=
      Finset.sum_le_sum fun i _ ↦ hB_ge i
    simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j),
      Finset.card_fin, smul_eq_mul] at her
    omega
  omega

private lemma exists_pair_singleton_diam_eq {n t : ℕ} (hn : 2 ≤ n) [NeZero n]
    (htk : t < n.primeFactors.card) (hs : 2 ≤ simplePrimeCount n)
    (hrange : n.primeFactors.card - simplePrimeCount n / 2 ≤ t) :
    ∃ D : Finset ℕ, D ⊆ n.properDivisors ∧ D.card = t ∧
      (icgGraph n (D : Set ℕ)).Connected ∧ (∀ x ∈ D, (privatePrimes n D x).Nonempty) ∧
      (icgGraph n (D : Set ℕ)).diam =
        if n % 4 = 2 then maxDiamBound n + 1 else maxDiamBound n := by
  classical
  let k := n.primeFactors.card
  let S := n.primeFactors.filter (fun q ↦ padicValNat q n = 1)
  have hS_sub : S ⊆ n.primeFactors := Finset.filter_subset _ _
  have hs_eq : S.card = simplePrimeCount n := (simplePrimeCount_def n).symm
  let u := k - t
  have hu1 : 1 ≤ u := by omega
  have h2u_le_s : 2 * u ≤ S.card := by omega
  have hut : u ≤ t := by
    have : S.card ≤ k := Finset.card_le_card hS_sub
    omega
  obtain ⟨S₀, hS₀_sub, hS₀_card, h2_S₀⟩ :
      ∃ S₀ ⊆ S, S₀.card = 2 * u ∧ (2 ∈ S → 2 ∈ S₀) := by
    by_cases h2 : 2 ∈ S
    · obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq (s := S.erase 2)
        (by rw [Finset.card_erase_of_mem h2]; omega : 2 * u - 1 ≤ (S.erase 2).card)
      refine ⟨insert 2 T, Finset.insert_subset_iff.mpr ⟨h2, hT_sub.trans (Finset.erase_subset _ _)⟩,
        ?_, fun _ ↦ Finset.mem_insert_self 2 T⟩
      rw [Finset.card_insert_of_notMem fun h ↦ (Finset.mem_erase.mp (hT_sub h)).1 rfl, hT_card]
      omega
    · obtain ⟨S₀, hS₀_sub, hS₀_card⟩ := Finset.exists_subset_card_eq h2u_le_s
      exact ⟨S₀, hS₀_sub, hS₀_card, fun h ↦ absurd h h2⟩
  obtain ⟨Q₀, hQ₀_card, hQ₀_sub, hQ₀_disj, hQ₀_union⟩ := exists_partition_eq_two S₀ u hu1 hS₀_card
  let R := n.primeFactors \ S₀
  have hS₀_pf : S₀ ⊆ n.primeFactors := hS₀_sub.trans hS_sub
  have hR_card : R.card = t - u := by
    rw [Finset.card_sdiff_of_subset hS₀_pf, hS₀_card]
    change k - 2 * (k - t) = t - (k - t)
    omega
  let eR : Fin (t - u) ≃ R := (R.equivFin.trans (finCongr hR_card)).symm
  let P : Fin t → Finset ℕ := fun i ↦
    if hi : i.1 < u then Q₀ ⟨i.1, hi⟩ else {(eR ⟨i.1 - u, by omega⟩).1}
  have hP_ne : ∀ i, (P i).Nonempty := fun i ↦ by
    dsimp only [P]; split_ifs with hi
    · exact Finset.card_pos.mp (by rw [hQ₀_card]; omega)
    · exact Finset.singleton_nonempty _
  have hP_sub : ∀ i, P i ⊆ n.primeFactors := fun i ↦ by
    dsimp only [P]; split_ifs with hi
    · exact (hQ₀_sub _).trans hS₀_pf
    · exact Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mp (eR _).2).1
  have hP_disj : ∀ i j, i ≠ j → Disjoint (P i) (P j) := fun i j hij ↦ by
    dsimp only [P]
    split_ifs with hi hj hj
    · exact hQ₀_disj _ _ fun heq ↦ hij (Fin.ext (by simpa using congrArg Fin.val heq))
    · refine Finset.disjoint_singleton_right.mpr fun hmem ↦ ?_
      have h1 := hQ₀_sub _ hmem
      exact (Finset.mem_sdiff.mp (eR ⟨j.1 - u, by omega⟩).2).2 h1
    · refine Finset.disjoint_singleton_left.mpr fun hmem ↦ ?_
      have h1 := hQ₀_sub _ hmem
      exact (Finset.mem_sdiff.mp (eR ⟨i.1 - u, by omega⟩).2).2 h1
    · refine Finset.disjoint_singleton.mpr fun heq ↦ hij ?_
      have := congrArg Fin.val (eR.injective (Subtype.ext heq))
      dsimp at this; exact Fin.ext (by omega)
  have hP_union : Finset.univ.biUnion P = n.primeFactors := by
    ext q; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi⟩; exact hP_sub i hi
    · intro hq
      by_cases hqS : q ∈ S₀
      · obtain ⟨j, _, hqj⟩ := Finset.mem_biUnion.mp (hQ₀_union.symm ▸ hqS)
        exact ⟨⟨j.1, by omega⟩, by simpa [P, j.isLt] using hqj⟩
      · let j : Fin (t - u) := eR.symm ⟨q, Finset.mem_sdiff.mpr ⟨hq, hqS⟩⟩
        have hj_ge : ¬ (j.1 + u < u) := by omega
        refine ⟨⟨j.1 + u, by omega⟩, ?_⟩
        dsimp only [P]; simp only [hj_ge, ↓reduceDIte]
        have : (⟨j.1 + u - u, by omega⟩ : Fin (t - u)) = j := Fin.ext (by dsimp; omega)
        rw [this]; simp [j]
  have ht1 : 1 ≤ t := by omega
  obtain ⟨d, hD_sub, hD_card, hconn, hpriv_ne, hd_inj, _, hpriv_eq, hval_out⟩ :=
    build_divisor_system_of_partition hn P ht1 hP_ne hP_sub hP_disj hP_union
  let D := Finset.univ.image d
  have hwt_le : ∀ i, (∑ q ∈ P i, if padicValNat q n = 1 then 1 else 2) ≤ 2 := fun i ↦ by
    dsimp only [P]; split_ifs with hi
    · have hsum1 : ∑ q ∈ Q₀ ⟨i.1, hi⟩, (if padicValNat q n = 1 then 1 else 2) =
          ∑ _q ∈ Q₀ ⟨i.1, hi⟩, 1 := Finset.sum_congr rfl fun q hq ↦ by
        have hqS := (Finset.mem_filter.mp (hS₀_sub (hQ₀_sub _ hq))).2
        simp [hqS]
      rw [hsum1, Finset.sum_const, smul_eq_mul, mul_one, hQ₀_card]
    · rw [Finset.sum_singleton]; split_ifs <;> omega
  have hsq_all : ∀ q ∈ n.primeFactors, 1 < padicValNat q n → ∀ x ∈ D, q ∣ x → q ^ 2 ∣ x :=
    fun q hq_pf hα x hx hqx ↦ by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      have hqp := Nat.prime_of_mem_primeFactors hq_pf
      have hq_notP : q ∉ P i := fun hqP ↦
        (mem_privatePrimes_iff.mp (hpriv_eq i ▸ hqP)).2.1 hqx
      have hval := (hval_out i q (Finset.mem_sdiff.mpr ⟨hq_pf, hq_notP⟩)).2
      exact (prime_sq_dvd_iff_one_lt_padicValNat_md hqp (Nat.pos_of_dvd_of_pos
        (Nat.mem_properDivisors.mp (hD_sub hx)).1 (by omega)).ne').mpr (hval ▸ hα)
  refine ⟨D, hD_sub, hD_card, hconn, hpriv_ne, ?_⟩
  by_cases hn4 : n % 4 = 2
  · simp only [hn4, ↓reduceIte]
    have hcond : SubRankModFourTwoExtremalCond n D := subRankModFourTwoExtremalCond_iff.mpr ⟨
      fun q hq ↦ let ⟨i, _, hi⟩ := Finset.mem_biUnion.mp (hP_union.symm ▸ hq)
        ⟨d i, Finset.mem_image_of_mem d (Finset.mem_univ i), (hpriv_eq i).symm ▸ hi⟩,
      hsq_all,
      fun x hx ↦ by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
        rw [hpriv_eq i]
        refine ⟨fun h2 ↦ ?_, fun _ ↦ hwt_le i⟩
        have h2pf : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
          ⟨Nat.prime_two, Nat.dvd_of_mod_eq_zero (by omega), by omega⟩
        have h2val : padicValNat 2 n = 1 := by
          by_contra hne1
          have h1 := padicValNat_pos_of_pf_md h2pf
          have h4 : 4 ∣ n := (prime_sq_dvd_iff_one_lt_padicValNat_md Nat.prime_two
            (by omega)).mpr (by omega)
          omega
        have h2S : 2 ∈ S := Finset.mem_filter.mpr ⟨h2pf, h2val⟩
        have h2S₀ : 2 ∈ S₀ := h2_S₀ h2S
        have hi_lt : i.1 < u := by
          by_contra hge
          dsimp only [P] at h2; simp only [hge, ↓reduceDIte, Finset.mem_singleton] at h2
          exact (Finset.mem_sdiff.mp (eR _).2).2 (h2 ▸ h2S₀)
        dsimp only [P] at h2 ⊢; simp only [hi_lt, ↓reduceDIte]
        exact ⟨hQ₀_card _, fun q hq ↦ (Finset.mem_filter.mp (hS₀_sub (hQ₀_sub _ hq))).2⟩⟩
    exact (diam_icgGraph_eq_maxDiamBound_add_one_iff_of_sub_rank hn hn4 hD_sub hconn hpriv_ne
      (hD_card.symm ▸ htk)).mpr hcond
  · simp only [hn4, ↓reduceIte]
    have hcond : SubRankNonModFourTwoExtremalCond n D := subRankNonModFourTwoExtremalCond_iff.mpr ⟨
      fun q hq ↦ let ⟨i, _, hi⟩ := Finset.mem_biUnion.mp (hP_union.symm ▸ hq)
        ⟨d i, Finset.mem_image_of_mem d (Finset.mem_univ i), (hpriv_eq i).symm ▸ hi⟩,
      fun q hq _ hα ↦ hsq_all q hq hα,
      fun h2pf x hx h2 _ x' hx' hne' ↦ by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx'
        have h2val : 1 < padicValNat 2 n := by
          have hpos := padicValNat_pos_of_pf_md h2pf
          by_contra hle1
          have h1 : padicValNat 2 n = 1 := by omega
          have h4 : ¬ 4 ∣ n := fun h4 ↦ by
            have := (prime_sq_dvd_iff_one_lt_padicValNat_md Nat.prime_two (by omega)).mp h4
            omega
          obtain ⟨k2, hk2⟩ := Nat.dvd_of_mem_primeFactors h2pf
          omega
        have h2_not : 2 ∉ privatePrimes n D (d i) := fun h2' ↦
          hne' (by
            by_contra hne_dd
            exact Finset.disjoint_left.mp (disjoint_privatePrimes_of_ne n hx hne_dd) h2' h2)
        have h2sq : 2 ^ 2 ∣ d i := hsq_all 2 h2pf h2val (d i) hx'
          (hval_out i 2 (Finset.mem_sdiff.mpr ⟨h2pf, (hpriv_eq i) ▸ h2_not⟩)).1
        simpa using h2sq,
      fun x hx ↦ by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
        rw [hpriv_eq i]
        exact (hwt_le i).trans (by split_ifs <;> omega)⟩
    exact (diam_icgGraph_eq_maxDiamBound_iff_of_sub_rank hn hn4 hD_sub hconn hpriv_ne
      (hD_card.symm ▸ htk)).mpr hcond

private lemma exists_small_card_diam_eq {n t : ℕ} (hn : 2 ≤ n) [NeZero n]
    (ht1 : 1 ≤ t) (htk : t < n.primeFactors.card)
    (hsmall : ¬ (2 ≤ simplePrimeCount n ∧ n.primeFactors.card - simplePrimeCount n / 2 ≤ t)) :
    ∃ D : Finset ℕ, D ⊆ n.properDivisors ∧ D.card = t ∧
      (icgGraph n (D : Set ℕ)).Connected ∧ (∀ x ∈ D, (privatePrimes n D x).Nonempty) ∧
      (icgGraph n (D : Set ℕ)).diam = if Even n then 2 * t + 1 else 2 * t := by
  classical
  let k := n.primeFactors.card
  let S := n.primeFactors.filter (fun q ↦ padicValNat q n = 1)
  let H_odd := n.primeFactors.filter (fun q ↦ q ≠ 2 ∧ 1 < padicValNat q n)
  let R := n.primeFactors \ H_odd
  have hH_sub : H_odd ⊆ n.primeFactors := Finset.filter_subset _ _
  have h_part_spec : ∃ P : Fin t → Finset ℕ, (∀ i, (P i).Nonempty) ∧
      (∀ i, P i ⊆ n.primeFactors) ∧ (∀ i j, i ≠ j → Disjoint (P i) (P j)) ∧
      Finset.univ.biUnion P = n.primeFactors ∧
      (∀ i, 2 ≤ (P i).card ∨ ∃ q ∈ P i, q ∈ H_odd) := by
    by_cases hta : t ≤ H_odd.card
    · obtain ⟨H₀, hH₀_sub, hH₀_card⟩ := Finset.exists_subset_card_eq hta
      let eH : Fin t ≃ H₀ := (H₀.equivFin.trans (finCongr hH₀_card)).symm
      let P : Fin t → Finset ℕ := fun i ↦
        if i.1 = 0 then insert (eH i).1 (n.primeFactors \ H₀) else {(eH i).1}
      refine ⟨P, fun i ↦ by dsimp [P]; split_ifs <;> simp, fun i ↦ by
        dsimp only [P]; split_ifs
        · exact Finset.insert_subset_iff.mpr
            ⟨hH_sub (hH₀_sub (eH i).2), Finset.sdiff_subset⟩
        · exact Finset.singleton_subset_iff.mpr (hH_sub (hH₀_sub (eH i).2)),
        fun i j hij ↦ by
          dsimp only [P]; split_ifs with hi hj hj
          · exact absurd (Fin.ext (hi.trans hj.symm)) hij
          · refine Finset.disjoint_singleton_right.mpr ?_
            simp only [Finset.mem_insert, Finset.mem_sdiff, not_or]
            exact ⟨fun heq ↦ hij (Fin.ext (congrArg Fin.val (eH.injective (Subtype.ext heq)).symm)),
              fun h ↦ h.2 (eH j).2⟩
          · refine Finset.disjoint_singleton_left.mpr ?_
            simp only [Finset.mem_insert, Finset.mem_sdiff, not_or]
            exact ⟨fun heq ↦ hij (Fin.ext (congrArg Fin.val (eH.injective (Subtype.ext heq)))),
              fun h ↦ h.2 (eH i).2⟩
          · refine Finset.disjoint_singleton.mpr fun heq ↦ hij
              (eH.injective (Subtype.ext heq)), ?_, fun i ↦ Or.inr ⟨(eH i).1, by
            dsimp only [P]; split_ifs <;> simp, hH₀_sub (eH i).2⟩⟩
      ext q; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi⟩
        dsimp only [P] at hi; split_ifs at hi
        · rcases Finset.mem_insert.mp hi with rfl | hm
          · exact hH_sub (hH₀_sub (eH i).2)
          · exact (Finset.mem_sdiff.mp hm).1
        · exact Finset.mem_singleton.mp hi ▸ hH_sub (hH₀_sub (eH i).2)
      · intro hq
        by_cases hq₀ : q ∈ H₀
        · let i := eH.symm ⟨q, hq₀⟩
          refine ⟨i, ?_⟩
          dsimp only [P]; split_ifs <;> simp [i]
        · refine ⟨⟨0, ht1⟩, ?_⟩
          dsimp only [P]; simp [Finset.mem_sdiff, hq, hq₀]
    · have hat : H_odd.card < t := by omega
      let a := H_odd.card
      let m := t - a
      have hm1 : 1 ≤ m := by omega
      have hS_sub : S ⊆ R := fun q hq ↦ by
        obtain ⟨hq_pf, hq1⟩ := Finset.mem_filter.mp hq
        refine Finset.mem_sdiff.mpr ⟨hq_pf, fun hqH ↦ ?_⟩
        have := (Finset.mem_filter.mp hqH).2.2; omega
      have hR_le : R.card ≤ S.card + 1 := by
        have hsub : R ⊆ insert 2 S := fun q hq ↦ by
          obtain ⟨hq_pf, hq_not⟩ := Finset.mem_sdiff.mp hq
          by_cases hq2 : q = 2
          · exact hq2 ▸ Finset.mem_insert_self 2 S
          · refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hq_pf, ?_⟩)
            have h1 := padicValNat_pos_of_pf_md hq_pf
            by_contra hne1
            exact hq_not (Finset.mem_filter.mpr ⟨hq_pf, hq2, by omega⟩)
        exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
      have h2m_le_R : 2 * m ≤ R.card := by
        have haR : a + R.card = k := by
          simpa [a, R, add_comm] using Finset.card_sdiff_add_card_eq_card hH_sub
        have hs_eq : S.card = simplePrimeCount n := (simplePrimeCount_def n).symm
        have hS_le : S.card ≤ R.card := Finset.card_le_card hS_sub
        by_cases hs2 : 2 ≤ simplePrimeCount n
        · have htk_s : t < k - simplePrimeCount n / 2 := by
            by_contra hge; exact hsmall ⟨hs2, by omega⟩
          omega
        · have hs1 : simplePrimeCount n ≤ 1 := by omega
          omega
      obtain ⟨B, hB_ge, hB_sub, hB_disj, hB_union⟩ := exists_partition_ge_two R m hm1 h2m_le_R
      let eH : Fin a ≃ H_odd := H_odd.equivFin.symm
      let P : Fin t → Finset ℕ := fun i ↦
        if hi : i.1 < a then {(eH ⟨i.1, hi⟩).1} else B ⟨i.1 - a, by omega⟩
      refine ⟨P, fun i ↦ by
        dsimp only [P]; split_ifs with hi
        · exact Finset.singleton_nonempty _
        · exact Finset.card_pos.mp (by have := hB_ge ⟨i.1 - a, by omega⟩; omega),
        fun i ↦ by
          dsimp only [P]; split_ifs with hi
          · exact Finset.singleton_subset_iff.mpr (hH_sub (eH _).2)
          · exact (hB_sub _).trans Finset.sdiff_subset,
        fun i j hij ↦ by
          dsimp only [P]; split_ifs with hi hj hj
          · refine Finset.disjoint_singleton.mpr fun heq ↦ hij ?_
            have := congrArg Fin.val (eH.injective (Subtype.ext heq))
            dsimp at this; exact Fin.ext this
          · refine Finset.disjoint_singleton_left.mpr fun hmem ↦ ?_
            exact (Finset.mem_sdiff.mp (hB_sub _ hmem)).2 (eH _).2
          · refine Finset.disjoint_singleton_right.mpr fun hmem ↦ ?_
            exact (Finset.mem_sdiff.mp (hB_sub _ hmem)).2 (eH _).2
          · exact hB_disj _ _ fun heq ↦ hij (Fin.ext (by
              have := congrArg Fin.val heq; dsimp at this; omega)), ?_,
        fun i ↦ by
          dsimp only [P]; split_ifs with hi
          · exact Or.inr ⟨(eH ⟨i.1, hi⟩).1, Finset.mem_singleton_self _, (eH _).2⟩
          · exact Or.inl (hB_ge _)⟩
      ext q; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi⟩
        dsimp only [P] at hi; split_ifs at hi
        · exact Finset.mem_singleton.mp hi ▸ hH_sub (eH _).2
        · exact Finset.sdiff_subset (hB_sub _ hi)
      · intro hq
        by_cases hqH : q ∈ H_odd
        · let j := eH.symm ⟨q, hqH⟩
          refine ⟨⟨j.1, by omega⟩, ?_⟩
          dsimp only [P]; simp [j.isLt, j]
        · obtain ⟨j, _, hqj⟩ := Finset.mem_biUnion.mp
            (hB_union.symm ▸ show q ∈ R from Finset.mem_sdiff.mpr ⟨hq, hqH⟩)
          refine ⟨⟨j.1 + a, by omega⟩, ?_⟩
          have hna : ¬ (j.1 + a < a) := by omega
          dsimp only [P]; simp only [hna, ↓reduceDIte]
          have : (⟨j.1 + a - a, by omega⟩ : Fin m) = j := Fin.ext (by dsimp; omega)
          rwa [this]
  obtain ⟨P, hP_ne, hP_sub, hP_disj, hP_union, hP_prop⟩ := h_part_spec
  obtain ⟨d, hD_sub, hD_card, hconn, hpriv_ne, _, _, hpriv_eq, hval_out⟩ :=
    build_divisor_system_of_partition hn P ht1 hP_ne hP_sub hP_disj hP_union
  let D := Finset.univ.image d
  have hsq_priv : ∀ x ∈ D, 2 ≤ (privatePrimes n D x).card ∨
      ∃ q ∈ privatePrimes n D x, q ≠ 2 ∧ 1 < padicValNat q n ∧
        ∀ d' ∈ D, d' ≠ x → q ^ 2 ∣ d' := fun x hx ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    rw [hpriv_eq i]
    rcases hP_prop i with h2 | ⟨q, hqP, hqH⟩
    · exact Or.inl h2
    · obtain ⟨hq_pf, hq2, hq_val⟩ := Finset.mem_filter.mp hqH
      refine Or.inr ⟨q, hqP, hq2, hq_val, fun d' hd' hne ↦ ?_⟩
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hd'
      have hji : j ≠ i := fun h ↦ hne (h ▸ rfl)
      have hq_not : q ∈ n.primeFactors \ P j :=
        Finset.mem_sdiff.mpr ⟨hq_pf, Finset.disjoint_left.mp (hP_disj i j hji.symm) hqP⟩
      have hval_j := (hval_out j q hq_not).2
      exact (prime_sq_dvd_iff_one_lt_padicValNat_md (Nat.prime_of_mem_primeFactors hq_pf)
        (Nat.pos_of_dvd_of_pos (Nat.mem_properDivisors.mp (hD_sub hd')).1 (by omega)).ne').mpr
        (hval_j ▸ hq_val)
  refine ⟨D, hD_sub, hD_card, hconn, hpriv_ne, ?_⟩
  rcases Nat.even_or_odd n with heven | hodd
  · simp only [heven, ↓reduceIte, ← hD_card]
    exact (diam_icgGraph_eq_two_mul_add_one_iff_of_even hn heven hD_sub hconn hpriv_ne).mpr
      (subRankEvenTwoMulAddOneCond_iff.mpr hsq_priv)
  · have hneven : ¬ Even n := Nat.not_even_iff_odd.mpr hodd
    simp only [hneven, ↓reduceIte, ← hD_card]
    refine (diam_icgGraph_eq_two_mul_iff_of_odd hn hodd hD_sub hconn hpriv_ne).mpr
      (subRankOddTwoMulCond_iff.mpr fun x hx ↦ ?_)
    rcases hsq_priv x hx with h2 | ⟨q, hq, _, hα, hsq⟩
    · exact Or.inl h2
    · exact Or.inr ⟨q, hq, hα, hsq⟩

/-- Attainability of all seven branches of Eq.: for every `2 ≤ n`
(`[NeZero n]`) and every `1 ≤ t ≤ n.primeFactors.card`, there exists a connected private-prime
divisor system `D ⊆ n.properDivisors` with `D.card = t` and
`(icgGraph n D).diam = maxDiamByOrderCard n t`. -/
theorem exists_private_diam_eq_maxDiamByOrderCard {n t : ℕ} [NeZero n] (hn : 2 ≤ n)
    (ht1 : 1 ≤ t) (htk : t ≤ n.primeFactors.card) :
    ∃ D : Finset ℕ, D ⊆ n.properDivisors ∧ D.card = t ∧
      (icgGraph n (D : Set ℕ)).Connected ∧ (∀ x ∈ D, (privatePrimes n D x).Nonempty) ∧
      (icgGraph n (D : Set ℕ)).diam = maxDiamByOrderCard n t := by
  rw [maxDiamByOrderCard_def]
  rcases eq_or_lt_of_le htk with rfl | hlt
  · simp only [↓reduceIte]
    exact exists_full_rank_diam_eq_maxDiamBound hn
  · have hne : t ≠ n.primeFactors.card := hlt.ne
    simp only [hne, ↓reduceIte]
    by_cases hmid : 2 ≤ simplePrimeCount n ∧ n.primeFactors.card - simplePrimeCount n / 2 ≤ t
    · obtain ⟨D, hD, hcard, hconn, hpriv, hdiam⟩ :=
        exists_pair_singleton_diam_eq hn hlt hmid.1 hmid.2
      refine ⟨D, hD, hcard, hconn, hpriv, ?_⟩
      by_cases hn4 : n % 4 = 2
      · simp only [hn4, hmid.1, hmid.2, hlt, and_self, ↓reduceIte] at hdiam ⊢
        exact hdiam
      · simp only [hn4, false_and, ↓reduceIte, hmid.1, hmid.2, hlt, ne_eq, not_false_eq_true,
          and_self] at hdiam ⊢
        exact hdiam
    · obtain ⟨D, hD, hcard, hconn, hpriv, hdiam⟩ := exists_small_card_diam_eq hn ht1 hlt hmid
      refine ⟨D, hD, hcard, hconn, hpriv, ?_⟩
      have hn4_not : ¬ (n % 4 = 2 ∧ 2 ≤ simplePrimeCount n ∧
          n.primeFactors.card - simplePrimeCount n / 2 ≤ t ∧ t < n.primeFactors.card) :=
        fun h ↦ hmid ⟨h.2.1, h.2.2.1⟩
      have hn4_not' : ¬ (n % 4 ≠ 2 ∧ 2 ≤ simplePrimeCount n ∧
          n.primeFactors.card - simplePrimeCount n / 2 ≤ t ∧ t < n.primeFactors.card) :=
        fun h ↦ hmid ⟨h.2.1, h.2.2.1⟩
      simp only [hn4_not, ↓reduceIte, hn4_not']
      by_cases hs : 2 ≤ simplePrimeCount n
      · have hlt_s : t < n.primeFactors.card - simplePrimeCount n / 2 := by
          by_contra hge; exact hmid ⟨hs, by omega⟩
        rcases Nat.even_or_odd n with heven | hodd
        · simp only [heven, hs, hlt_s, and_self, ↓reduceIte] at hdiam ⊢
          exact hdiam
        · have hneven : ¬ Even n := Nat.not_even_iff_odd.mpr hodd
          simp only [hneven, false_and, ↓reduceIte, hodd, hs, hlt_s, and_self] at hdiam ⊢
          exact hdiam
      · have hs1 : simplePrimeCount n ≤ 1 := by omega
        have h3 : ¬ (Even n ∧ 2 ≤ simplePrimeCount n ∧
            t < n.primeFactors.card - simplePrimeCount n / 2) := fun h ↦ hs h.2.1
        have h4 : ¬ (Odd n ∧ 2 ≤ simplePrimeCount n ∧
            t < n.primeFactors.card - simplePrimeCount n / 2) := fun h ↦ hs h.2.1
        simp only [h3, ↓reduceIte, h4]
        rcases Nat.even_or_odd n with heven | hodd
        · simp only [heven, hs1, hlt, and_self, ↓reduceIte] at hdiam ⊢
          exact hdiam
        · have hneven : ¬ Even n := Nat.not_even_iff_odd.mpr hodd
          simp only [hneven, false_and, ↓reduceIte, hodd, hs1, hlt, and_self] at hdiam ⊢
          exact hdiam

/-! ### 3. Full-Rank Non-Minimal Counterexample at `n = 270` -/

private lemma finsupp_sum_apply_md {ι : Type*} (s : Finset ι) (g : ι → ℕ →₀ ℕ) (a : ℕ) :
    (∑ i ∈ s, g i) a = ∑ i ∈ s, g i a := by
  classical
  exact Finset.induction_on s (by simp) fun i t hit _ ↦ by simp [Finset.sum_insert hit]

private lemma prime_dvd_finset_prod_md {ι : Type*} {q : ℕ} (hq : q.Prime) (s : Finset ι)
    (g : ι → ℕ) (hdvd : q ∣ ∏ i ∈ s, g i) : ∃ i ∈ s, q ∣ g i := by
  classical
  revert hdvd
  refine Finset.induction_on s (fun h1 ↦ (hq.not_dvd_one h1).elim) fun i t hit ih hd ↦ ?_
  rw [Finset.prod_insert hit] at hd
  rcases hq.dvd_mul.mp hd with hi | ht
  · exact ⟨i, Finset.mem_insert_self i t, hi⟩
  · obtain ⟨j, hjt, hj⟩ := ih ht; exact ⟨j, Finset.mem_insert_of_mem hjt, hj⟩

/-- Non-minimal full-rank counterexample for Eq.: at `n = 270`,
`D = {9, 10, 90}` has `D.card = 3 = (270).primeFactors.card` and is connected, yet
`(icgGraph 270 D).diam = 5 > 4 = maxDiamBound 270 = maxDiamByOrderCard 270 3`. -/
theorem counterexample_eqn_main_270 :
    ({9, 10, 90} : Finset ℕ) ⊆ (270 : ℕ).properDivisors ∧
      ({9, 10, 90} : Finset ℕ).card = (270 : ℕ).primeFactors.card ∧
      (icgGraph 270 ({9, 10, 90} : Set ℕ)).Connected ∧
      maxDiamBound 270 = 4 ∧
      maxDiamByOrderCard 270 3 = 4 ∧
      (icgGraph 270 ({9, 10, 90} : Set ℕ)).diam = 5 := by
  classical
  let D : Finset ℕ := {9, 10, 90}
  let D₀ : Finset ℕ := {9, 10}
  let p : Fin 3 → ℕ := ![2, 3, 5]
  let α : Fin 3 → ℕ := ![1, 3, 1]
  have hp_p : ∀ j, (p j).Prime := by decide
  have hp_inj : Function.Injective p := by decide
  have hn_prod : (∏ j : Fin 3, p j ^ α j) = 270 := by simp [Fin.prod_univ_three, p, α]
  have hpf_eq : (270 : ℕ).primeFactors = Finset.univ.image p := by
    ext q; simp only [Nat.mem_primeFactors, Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨fun ⟨hq, hqd, _⟩ ↦ ?_, fun ⟨j, hj⟩ ↦ hj ▸ ⟨hp_p j, hn_prod ▸
      (dvd_pow_self (p j) (by fin_cases j <;> decide)).trans
        (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)), by omega⟩⟩
    obtain ⟨j, _, hqj⟩ := prime_dvd_finset_prod_md hq Finset.univ _ (hn_prod ▸ hqd)
    exact ⟨j, ((Nat.prime_dvd_prime_iff_eq hq (hp_p j)).mp (hq.dvd_of_dvd_pow hqj)).symm⟩
  have hpf_card : (270 : ℕ).primeFactors.card = 3 := by
    rw [hpf_eq, Finset.card_image_of_injective _ hp_inj, Finset.card_fin]
  have hv_n : ∀ j : Fin 3, padicValNat (p j) 270 = α j := fun j₀ ↦ by
    rw [← hn_prod, Nat.padicValNat_def, ← Nat.factorization_def _ (hp_p j₀),
      Nat.factorization_prod fun j _ ↦ pow_ne_zero (α j) (hp_p j).ne_zero,
      finsupp_sum_apply_md, Finset.sum_eq_single j₀ (fun j _ hne ↦ by
        rw [(hp_p j).factorization_pow, Finsupp.single_eq_of_ne (hp_inj.ne hne.symm)])
        (fun h ↦ False.elim (h (Finset.mem_univ j₀))),
      (hp_p j₀).factorization_pow, Finsupp.single_eq_same]
  have hmax : maxDiamBound 270 = 4 := by
    rw [maxDiamBound_eq_sum_primeFactors, hpf_eq, Finset.sum_image fun _ _ _ _ h ↦ hp_inj h]
    simp only [Fin.sum_univ_three, hv_n 0, hv_n 1, hv_n 2, α]
    decide
  have hD_sub : D ⊆ (270 : ℕ).properDivisors := by decide
  have hD₀_sub : D₀ ⊆ (270 : ℕ).properDivisors := by decide
  have hconn' : (icgGraph 270 (D : Set ℕ)).Connected :=
    (icgGraph_connected_iff_gcd_eq_one (by decide) hD_sub).mpr (by decide)
  have hconn₀ : (icgGraph 270 (D₀ : Set ℕ)).Connected :=
    (icgGraph_connected_iff_gcd_eq_one (by decide) hD₀_sub).mpr (by decide)
  have hdiam_le5 : (icgGraph 270 (D : Set ℕ)).diam ≤ 5 := by
    let d₀ : Fin 2 → ℕ := ![9, 10]
    let p₀ : Fin 2 → ℕ := ![2, 3]
    have hd₀_img : Finset.univ.image d₀ = D₀ := by
      ext x; simp [Fin.exists_fin_two, d₀, D₀]; omega
    have hbd := diam_icgGraph_le_maxDiamBound_add_one_of_sub_rank (n := 270) (t := 2)
      (by decide) (by decide) hD₀_sub hconn₀ (d := d₀) (p := p₀) hd₀_img
      (fun i ↦ by rw [hpf_eq]; fin_cases i <;> [exact Finset.mem_image_of_mem p (Finset.mem_univ 0);
        exact Finset.mem_image_of_mem p (Finset.mem_univ 1)])
      (by decide) (by decide) (by decide)
    have hsub_le := diam_icgGraph_le_of_subset (Finset.coe_subset.mpr (by decide : D₀ ⊆ D)) hconn₀
    omega
  have hdiam_ge5 : 5 ≤ (icgGraph 270 (D : Set ℕ)).diam := by
    refine (le_dist_zero_of_forall_lt_int_steps hconn' (l := (165 : ZMod 270))
      fun m hm x hgcd hsum ↦ ?_).trans (dist_le_diam (connected_iff_ediam_ne_top.mp hconn'))
    have h270 : ((270 : ℕ) : ℤ) ∣ (∑ s, x s) - 165 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_sum, hsum]
      simp
    let A₉ := Finset.univ.filter (fun s : Fin m ↦ Int.gcd (x s) 270 = 9)
    let A₁₀ := Finset.univ.filter (fun s : Fin m ↦ Int.gcd (x s) 270 = 10)
    have hdisj : Disjoint A₉ A₁₀ := Finset.disjoint_left.mpr fun s h1 h2 ↦ by
      have e1 := (Finset.mem_filter.mp h1).2
      have e2 := (Finset.mem_filter.mp h2).2
      omega
    have hx_mem : ∀ s : Fin m,
        Int.gcd (x s) 270 = 9 ∨ Int.gcd (x s) 270 = 10 ∨ Int.gcd (x s) 270 = 90 := fun s ↦ by
      simpa [D] using hgcd s
    have hx_mod2 : ∀ s : Fin m, x s % 2 = if s ∈ A₉ then 1 else 0 := fun s ↦ by
      have hg := Int.gcd_dvd_left (x s) 270
      by_cases hs : s ∈ A₉
      · have hs9 : Int.gcd (x s) 270 = 9 := (Finset.mem_filter.mp hs).2
        simp only [hs, ↓reduceIte]
        by_contra hne
        have h2x : (2 : ℤ) ∣ x s := by omega
        have h2d : 2 ∣ Int.gcd (x s) 270 :=
          Int.dvd_gcd h2x (by norm_num : (2 : ℤ) ∣ 270)
        rw [hs9] at h2d; revert h2d; decide
      · have hne9 : Int.gcd (x s) 270 ≠ 9 := fun h ↦
          hs (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        have h2d : (2 : ℤ) ∣ Int.gcd (x s) 270 := by
          rcases hx_mem s with h9 | h10 | h90
          · exact False.elim (hne9 h9)
          · rw [h10]; decide
          · rw [h90]; decide
        simp only [hs, ↓reduceIte]
        exact Int.dvd_iff_emod_eq_zero.mp (h2d.trans hg)
    have hA₉_odd : A₉.card % 2 = 1 := by
      have h2sum : (2 : ℤ) ∣ (∑ s, x s) - 165 := (by decide : (2 : ℤ) ∣ 270).trans h270
      have hmod_sum : (∑ s : Fin m, x s) % 2 = (A₉.card : ℤ) % 2 := by
        rw [Int.emod_eq_emod_iff_emod_sub_eq_zero, ← Int.dvd_iff_emod_eq_zero]
        have hsumA : (A₉.card : ℤ) = ∑ s : Fin m, if s ∈ A₉ then (1 : ℤ) else 0 := by
          simp [A₉]
        rw [hsumA, ← Finset.sum_sub_distrib]
        refine Finset.dvd_sum fun s _ ↦ ?_
        have := hx_mod2 s; omega
      omega
    have hA₉_ne1 : A₉.card ≠ 1 := fun h1 ↦ by
      obtain ⟨s₀, hs₀⟩ := Finset.card_eq_one.mp h1
      have h5sum : (5 : ℤ) ∣ ∑ s : Fin m, x s := by
        have := (by decide : (5 : ℤ) ∣ 270).trans h270
        omega
      have h5er : (5 : ℤ) ∣ ∑ s ∈ Finset.univ.erase s₀, x s := Finset.dvd_sum fun s hs ↦ by
        have hne : s ≠ s₀ := Finset.ne_of_mem_erase hs
        have hns : Int.gcd (x s) 270 ≠ 9 := fun h9 ↦ hne <| Finset.mem_singleton.mp <|
          hs₀ ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h9⟩
        have h5d : (5 : ℤ) ∣ Int.gcd (x s) 270 := by
          rcases hx_mem s with h9 | h10 | h90
          · exact False.elim (hns h9)
          · rw [h10]; decide
          · rw [h90]; decide
        exact h5d.trans (Int.gcd_dvd_left (x s) 270)
      rw [← Finset.add_sum_erase _ x (Finset.mem_univ s₀)] at h5sum
      have h5s₀ : (5 : ℤ) ∣ x s₀ := by simpa using dvd_sub h5sum h5er
      have h5g : 5 ∣ Int.gcd (x s₀) 270 :=
        Int.dvd_gcd h5s₀ (by norm_num : (5 : ℤ) ∣ 270)
      have h9 := (Finset.mem_filter.mp (hs₀ ▸ Finset.mem_singleton_self s₀)).2
      rw [h9] at h5g; revert h5g; decide
    have hA₉_ge3 : 3 ≤ A₉.card := by omega
    have hA₁₀_ne0 : A₁₀.card ≠ 0 := fun h0 ↦ by
      have h9sum : (9 : ℤ) ∣ ∑ s : Fin m, x s := Finset.dvd_sum fun s _ ↦ by
        have hns : Int.gcd (x s) 270 ≠ 10 := fun h10 ↦ by
          have hs : s ∈ A₁₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h10⟩
          rw [Finset.card_eq_zero.mp h0] at hs; simp at hs
        have h9d : (9 : ℤ) ∣ Int.gcd (x s) 270 := by
          rcases hx_mem s with h9 | h10 | h90
          · rw [h9]; decide
          · exact False.elim (hns h10)
          · rw [h90]; decide
        exact h9d.trans (Int.gcd_dvd_left (x s) 270)
      have h9_165 : (9 : ℤ) ∣ 165 := by
        simpa using dvd_sub h9sum ((by decide : (9 : ℤ) ∣ 270).trans h270)
      revert h9_165; decide
    have hA₁₀_ne1 : A₁₀.card ≠ 1 := fun h1 ↦ by
      obtain ⟨s₁, hs₁⟩ := Finset.card_eq_one.mp h1
      have h3sum : (3 : ℤ) ∣ ∑ s : Fin m, x s := by
        have := (by decide : (3 : ℤ) ∣ 270).trans h270
        omega
      have h3er : (3 : ℤ) ∣ ∑ s ∈ Finset.univ.erase s₁, x s := Finset.dvd_sum fun s hs ↦ by
        have hne : s ≠ s₁ := Finset.ne_of_mem_erase hs
        have hns : Int.gcd (x s) 270 ≠ 10 := fun h10 ↦ hne <| Finset.mem_singleton.mp <|
          hs₁ ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h10⟩
        have h3d : (3 : ℤ) ∣ Int.gcd (x s) 270 := by
          rcases hx_mem s with h9 | h10 | h90
          · rw [h9]; decide
          · exact False.elim (hns h10)
          · rw [h90]; decide
        exact h3d.trans (Int.gcd_dvd_left (x s) 270)
      rw [← Finset.add_sum_erase _ x (Finset.mem_univ s₁)] at h3sum
      have h3s₁ : (3 : ℤ) ∣ x s₁ := by simpa using dvd_sub h3sum h3er
      have h3g : 3 ∣ Int.gcd (x s₁) 270 :=
        Int.dvd_gcd h3s₁ (by norm_num : (3 : ℤ) ∣ 270)
      have h10 := (Finset.mem_filter.mp (hs₁ ▸ Finset.mem_singleton_self s₁)).2
      rw [h10] at h3g; revert h3g; decide
    have hA₁₀_ge2 : 2 ≤ A₁₀.card := by omega
    have hcard_le : (A₉ ∪ A₁₀).card ≤ m := (Finset.card_le_univ _).trans (by simp)
    rw [Finset.card_union_of_disjoint hdisj] at hcard_le
    omega
  have hD_card : ({9, 10, 90} : Finset ℕ).card = 3 := by
    rw [Finset.card_insert_of_notMem (by decide), Finset.card_insert_of_notMem (by decide),
      Finset.card_singleton]
  refine ⟨hD_sub, hD_card.trans hpf_card.symm, ?_, hmax, ?_, ?_⟩
  · simpa [D] using hconn'
  · rw [maxDiamByOrderCard_def, hpf_card, hmax]; simp
  · simpa [D] using le_antisymm hdiam_le5 hdiam_ge5

/-! ### 4. Global Maximal Diameter, Unattainability for `k < |D|`, and Boundary Examples -/

/-- Global maximal diameter upper bound over all connected integral circulant graphs of order
`n ≥ 2`: `(icgGraph n D).diam ≤ maxDiamBound n + (if n % 4 = 2 ∧ 2 ≤ simplePrimeCount n then 1
else 0)`. -/
theorem diam_icgGraph_le_globalMax {n : ℕ} [NeZero n] (hn : 2 ≤ n) {D : Finset ℕ}
    (hD : D ⊆ n.properDivisors) (hconn : (icgGraph n (D : Set ℕ)).Connected) :
    (icgGraph n (D : Set ℕ)).diam ≤
      maxDiamBound n + if n % 4 = 2 ∧ 2 ≤ simplePrimeCount n then 1 else 0 := by
  obtain ⟨D', t', d', p', hD'_sub, hcard', _, htk, hd'_img, _, hconn', hdiam_le, _, hp'_mem,
    hp'_inj, h_nondiv, h_div⟩ := exists_minimal_connected_private_primes hn hD hconn
  have hD'_sub_prop : D' ⊆ n.properDivisors := hD'_sub.trans hD
  rcases eq_or_lt_of_le htk with rfl | hlt
  · have hbd := diam_icgGraph_le_maxDiamBound_of_full_rank hn hD'_sub_prop hd'_img hp'_mem hp'_inj
      h_nondiv h_div
    omega
  · by_cases hn4 : n % 4 = 2
    · by_cases hs : 2 ≤ simplePrimeCount n
      · simp only [hn4, hs, and_self, ↓reduceIte]
        exact hdiam_le.trans (diam_icgGraph_le_maxDiamBound_add_one_of_sub_rank hn hn4 hD'_sub_prop
          hconn' hd'_img hp'_mem hp'_inj h_nondiv h_div)
      · have hs1 : simplePrimeCount n ≤ 1 := by omega
        have heven : Even n := Nat.even_iff.mpr (by omega)
        have hbd := diam_icgGraph_le_two_mul_add_one_of_sub_rank_even hn hlt heven hs1
          hD'_sub_prop hconn' hd'_img
        omega
    · have hbd := diam_icgGraph_le_maxDiamBound_of_sub_rank hn hn4 hD'_sub_prop hconn' hd'_img
        hp'_mem hp'_inj h_nondiv h_div
      simp only [hn4, false_and, ↓reduceIte, add_zero]
      exact hdiam_le.trans hbd

/-- Global maximal diameter attainability: for every `n ≥ 2` (`[NeZero n]`), there exists a
connected private-prime divisor system `D ⊆ n.properDivisors` with `D.card ≤ n.primeFactors.card`
attaining `maxDiamBound n + (if n % 4 = 2 ∧ 2 ≤ simplePrimeCount n then 1 else 0)`. -/
theorem exists_diam_eq_globalMax {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    ∃ D : Finset ℕ, D ⊆ n.properDivisors ∧ D.card ≤ n.primeFactors.card ∧
      (icgGraph n (D : Set ℕ)).Connected ∧ (∀ x ∈ D, (privatePrimes n D x).Nonempty) ∧
      (icgGraph n (D : Set ℕ)).diam =
        maxDiamBound n + if n % 4 = 2 ∧ 2 ≤ simplePrimeCount n then 1 else 0 := by
  by_cases hcond : n % 4 = 2 ∧ 2 ≤ simplePrimeCount n
  · have hs_le := simplePrimeCount_le_card n
    have ht1 : 1 ≤ n.primeFactors.card - 1 := by omega
    obtain ⟨D, hD, hcard, hconn, hpriv, hdiam⟩ := exists_private_diam_eq_maxDiamByOrderCard hn ht1
      (Nat.sub_le _ 1)
    refine ⟨D, hD, hcard ▸ Nat.sub_le _ 1, hconn, hpriv, ?_⟩
    rw [hdiam, maxDiamByOrderCard_def]
    have hne : n.primeFactors.card - 1 ≠ n.primeFactors.card := by omega
    have hlt : n.primeFactors.card - 1 < n.primeFactors.card := by omega
    have hrng : n.primeFactors.card - simplePrimeCount n / 2 ≤ n.primeFactors.card - 1 := by
      have : 1 ≤ simplePrimeCount n / 2 := by omega
      omega
    simp only [hcond.1, hcond.2, hne, hlt, hrng, and_self, ↓reduceIte]
  · obtain ⟨p₀, hp₀_pr, hp₀_dvd⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
    have hk1 : 1 ≤ n.primeFactors.card := Finset.card_pos.mpr
      ⟨p₀, Nat.mem_primeFactors.mpr ⟨hp₀_pr, hp₀_dvd, by omega⟩⟩
    obtain ⟨D, hD, hcard, hconn, hpriv, hdiam⟩ :=
      exists_private_diam_eq_maxDiamByOrderCard hn hk1 le_rfl
    refine ⟨D, hD, hcard ▸ le_rfl, hconn, hpriv, ?_⟩
    rw [hdiam, maxDiamByOrderCard_def]
    simp [hcond]

/-- Consequence stated in Section 1 (line 330): whenever `D ⊆ n.properDivisors` is connected and
`n.primeFactors.card < D.card`, the Saxena–Severini–Shparlinski upper bound `2 * D.card + 1` of
Eq. (1) is never attained (`(icgGraph n D).diam < 2 * D.card + 1`). -/
theorem not_diam_eq_two_mul_card_add_one_of_card_lt {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    {D : Finset ℕ} (hD : D ⊆ n.properDivisors) (hconn : (icgGraph n (D : Set ℕ)).Connected)
    (hlt : n.primeFactors.card < D.card) :
    (icgGraph n (D : Set ℕ)).diam < 2 * D.card + 1 := by
  have h1 := diam_icgGraph_le_globalMax hn hD hconn
  have h2 := maxDiamBound_le_two_mul_card n
  split_ifs at h1 <;> omega

/-- Boundary counterexample at `n = 2` (`2 % 4 = 2`, `simplePrimeCount 2 = 1`): every connected
`D ⊆ (2).properDivisors` satisfies `(icgGraph 2 D).diam ≤ 1 = maxDiamBound 2 < maxDiamBound 2 + 1`,
and `D = {1}` attains `1`. -/
theorem counterexample_global_max_two :
    2 % 4 = 2 ∧ simplePrimeCount 2 = 1 ∧ maxDiamBound 2 = 1 ∧
      (∀ D : Finset ℕ, D ⊆ (2 : ℕ).properDivisors → (icgGraph 2 (D : Set ℕ)).Connected →
        (icgGraph 2 (D : Set ℕ)).diam ≤ maxDiamBound 2) ∧
      (icgGraph 2 ({1} : Set ℕ)).diam = 1 := by
  have hr2 : maxDiamBound 2 = 1 := maxDiamBound_prime Nat.prime_two
  have hpf2 : (2 : ℕ).primeFactors.card = 1 := by
    rw [Nat.Prime.primeFactors Nat.prime_two, Finset.card_singleton]
  have hs2 : simplePrimeCount 2 = 1 := by
    have := maxDiamBound_add_simplePrimeCount 2
    omega
  refine ⟨by decide, hs2, hr2, fun D hD hconn ↦ ?_, diam_icgGraph_two_one⟩
  have h := diam_icgGraph_le_globalMax (by decide) hD hconn
  simp [hs2] at h
  omega

/-- Boundary counterexample at `n = 18` (`18 % 4 = 2`, `simplePrimeCount 18 = 1`): every connected
`D ⊆ (18).properDivisors` satisfies `(icgGraph 18 D).diam ≤ 3 = maxDiamBound 18 < 4`, and
`D = {3, 2}` attains `3`. -/
theorem counterexample_global_max_eighteen :
    18 % 4 = 2 ∧ simplePrimeCount 18 = 1 ∧ maxDiamBound 18 = 3 ∧
      (∀ D : Finset ℕ, D ⊆ (18 : ℕ).properDivisors → (icgGraph 18 (D : Set ℕ)).Connected →
        (icgGraph 18 (D : Set ℕ)).diam ≤ maxDiamBound 18) ∧
      (icgGraph 18 ({3, 2} : Set ℕ)).diam = 3 := by
  obtain ⟨hdiam, hr18, _, _⟩ := counterexample_thm32_ii_eighteen
  have hcop : Nat.Coprime 2 9 := by decide
  have hpf9 : (9 : ℕ).primeFactors.card = 1 := by
    rw [show (9 : ℕ) = 3 ^ 2 by decide, Nat.primeFactors_pow 3 (by decide),
      Nat.Prime.primeFactors Nat.prime_three, Finset.card_singleton]
  have hpf18 : (18 : ℕ).primeFactors.card = 2 := by
    rw [show (18 : ℕ) = 2 * 9 by decide, hcop.primeFactors_mul,
      Finset.card_union_of_disjoint hcop.disjoint_primeFactors,
      Nat.Prime.primeFactors Nat.prime_two, Finset.card_singleton, hpf9]
  have hs18 : simplePrimeCount 18 = 1 := by
    have := maxDiamBound_add_simplePrimeCount 18
    omega
  refine ⟨by decide, hs18, hr18, fun D hD hconn ↦ ?_, hdiam.trans hr18⟩
  have h := diam_icgGraph_le_globalMax (by decide) hD hconn
  simp [hs18] at h
  omega

end Papers.arxiv_2307_09081
