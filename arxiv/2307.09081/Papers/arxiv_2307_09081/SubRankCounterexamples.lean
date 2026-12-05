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

public import Papers.arxiv_2307_09081.Defs
public import Papers.arxiv_2307_09081.DivisorBounds

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2307_09081.SubRankExtremal
import Papers.arxiv_2307_09081.SubRankModExtremal

/-!
# Boundary Precision Counterexamples for Sub-Rank Extremal Conditions

This module formalizes the four concrete Section 3 boundary counterexamples for Theorem 3.8 of
Milan Bašić, Aleksandar Ilić, and Aleksandar Stamenković, *Maximal diameter
of integral circulant graphs* (`arXiv:2307.09081v1`, `arXiv:2307.09081`), at orders `n = 1575`,
`180`, `60`, and `420`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2307_09081.counterexample_thm38_iii_1575`: counterexample for Theorem 3.8
  `(iii)` at `n = 1575`, `D = {35, 9}` (`diam = 4 < 5 = r(1575)`).
* `Papers.arxiv_2307_09081.counterexample_thm38_iv_180`: extremal graph at `n = 180`,
  `D = {9, 10}` attaining `diam = 5 = r(180)` with `¬ 4 ∣ 10`.
* `Papers.arxiv_2307_09081.counterexample_thm38_i_60`: extremal graph at `n = 60`,
  `D = {15, 4}` attaining `diam = 4 = r(60)` with `simplePrimeCount 60 = 2`.
* `Papers.arxiv_2307_09081.counterexample_thm38_i_420`: extremal graph at `n = 420`,
  `D = {21, 70, 30}` attaining `diam = 5 = r(420)` with `¬ 4 ∣ 70`, `¬ 4 ∣ 30`.

## Source correspondence

* `elsarticle-template-1-num.tex`, Section 3, Theorem 3.8
  (`\label{thm:t<k}`, lines 1077–1178).
-/

public section

namespace Papers.arxiv_2307_09081

open SimpleGraph

private lemma mem_of_image_univ {t : ℕ} {f : Fin t → ℕ} {S : Finset ℕ}
    (hf : Finset.univ.image f = S) {x : ℕ} (hx : x ∈ S) : ∃ i, f i = x :=
  let ⟨i, _, hi⟩ := Finset.mem_image.mp (hf.symm ▸ hx); ⟨i, hi⟩

private lemma image_univ_mem {t : ℕ} {f : Fin t → ℕ} {S : Finset ℕ}
    (hf : Finset.univ.image f = S) (i : Fin t) : f i ∈ S :=
  hf ▸ Finset.mem_image_of_mem f (Finset.mem_univ i)

private lemma prime_sq_dvd_iff_one_lt_padicValNat {p d : ℕ} (hp : p.Prime) (hd0 : d ≠ 0) :
    p ^ 2 ∣ d ↔ 1 < padicValNat p d := by
  rw [Nat.padicValNat_def, ← Nat.factorization_def d hp, hp.pow_dvd_iff_le_factorization hd0]
  omega

private lemma padicValNat_prod_prime_pow {k m : ℕ} {p β : Fin k → ℕ}
    (hp_prime : ∀ j, (p j).Prime) (hp_inj : Function.Injective p)
    (hm : (∏ j : Fin k, p j ^ β j) = m) (j₀ : Fin k) : padicValNat (p j₀) m = β j₀ := by
  have hsum : (∑ j : Fin k, (p j ^ β j).factorization) (p j₀) =
      ∑ j : Fin k, (p j ^ β j).factorization (p j₀) := by simp
  rw [← hm, Nat.padicValNat_def, ← Nat.factorization_def _ (hp_prime j₀),
    Nat.factorization_prod fun j _ ↦ pow_ne_zero (β j) (hp_prime j).ne_zero, hsum,
    Finset.sum_eq_single j₀ (fun j _ hne ↦ by
      rw [(hp_prime j).factorization_pow, Finsupp.single_eq_of_ne (hp_inj.ne hne.symm)])
      (fun h ↦ False.elim (h (Finset.mem_univ j₀))),
    (hp_prime j₀).factorization_pow, Finsupp.single_eq_same]

private def matrixPrivIdx {k t : ℕ} (β : Fin t → Fin k → ℕ) (i : Fin t) : Finset (Fin k) :=
  Finset.univ.filter fun j ↦ β i j = 0 ∧ ∀ i', i' ≠ i → 1 ≤ β i' j

private lemma setup_sub_rank_matrix {k t n : ℕ} {p α : Fin k → ℕ} {d : Fin t → ℕ}
    (β : Fin t → Fin k → ℕ) {D : Finset ℕ} (hp_prime : ∀ j, (p j).Prime)
    (hp_inj : Function.Injective p) (hα_pos : ∀ j, 1 ≤ α j) (hn : (∏ j, p j ^ α j) = n)
    (hd_prod : ∀ i, (∏ j, p j ^ β i j) = d i) (hd_inj : Function.Injective d)
    (hd_img : Finset.univ.image d = D) :
    n.primeFactors = Finset.univ.image p ∧ (∀ j, padicValNat (p j) n = α j) ∧
    (∀ i j, padicValNat (p j) (d i) = β i j) ∧
    maxDiamBound n = (∑ j : Fin k, if α j = 1 then 1 else 2) ∧
    ∀ i, privatePrimes n D (d i) = (matrixPrivIdx β i).image p := by
  classical
  have hn0 : n ≠ 0 :=
    hn ▸ Finset.prod_ne_zero_iff.mpr fun j _ ↦ pow_ne_zero _ (hp_prime j).ne_zero
  have hd0 : ∀ i, d i ≠ 0 := fun i ↦
    hd_prod i ▸ Finset.prod_ne_zero_iff.mpr fun j _ ↦ pow_ne_zero _ (hp_prime j).ne_zero
  have hpf : n.primeFactors = Finset.univ.image p := by
    ext q; simp only [Nat.mem_primeFactors, Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨fun ⟨hq, hqd, _⟩ ↦ ?_, fun ⟨j, hj⟩ ↦ hj ▸ ⟨hp_prime j,
      hn ▸ (dvd_pow_self (p j) (by have := hα_pos j; omega)).trans
        (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)), hn0⟩⟩
    have hex : ∀ s : Finset (Fin k), q ∣ ∏ j ∈ s, p j ^ α j → ∃ j ∈ s, q ∣ p j ^ α j := by
      intro s hs; induction s using Finset.induction_on with
      | empty => exact (hq.not_dvd_one hs).elim
      | @insert a s has ih =>
        rw [Finset.prod_insert has] at hs
        exact (hq.dvd_mul.mp hs).elim (fun ha ↦ ⟨a, Finset.mem_insert_self a s, ha⟩)
          fun ht ↦ let ⟨j, hjs, hj⟩ := ih ht; ⟨j, Finset.mem_insert_of_mem hjs, hj⟩
    obtain ⟨j, _, hqj⟩ := hex Finset.univ (hn ▸ hqd)
    exact ⟨j, ((Nat.prime_dvd_prime_iff_eq hq (hp_prime j)).mp (hq.dvd_of_dvd_pow hqj)).symm⟩
  have hv_n := padicValNat_prod_prime_pow hp_prime hp_inj hn
  have hv_d : ∀ i j, padicValNat (p j) (d i) = β i j :=
    fun i ↦ padicValNat_prod_prime_pow hp_prime hp_inj (hd_prod i)
  have hmax : maxDiamBound n = ∑ j : Fin k, if α j = 1 then 1 else 2 := by
    rw [maxDiamBound_eq_sum_primeFactors, hpf, Finset.sum_image fun _ _ _ _ h ↦ hp_inj h]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hv_n j]
  have hdvd_iff : ∀ i j, p j ∣ d i ↔ 1 ≤ β i j := fun i j ↦ ⟨fun hdvd ↦ by
    have hpos := (hp_prime j).factorization_pos_of_dvd (hd0 i) hdvd
    rw [Nat.factorization_def (d i) (hp_prime j), ← Nat.padicValNat_def, hv_d i j] at hpos; omega,
    fun h1 ↦ (hd_prod i) ▸ (dvd_pow_self (p j) (by omega)).trans
      (Finset.dvd_prod_of_mem _ (Finset.mem_univ j))⟩
  refine ⟨hpf, hv_n, hv_d, hmax, fun i ↦ ?_⟩
  ext q; simp only [mem_privatePrimes_iff, hpf, Finset.mem_image, Finset.mem_univ, true_and,
    matrixPrivIdx, Finset.mem_filter]
  exact ⟨fun ⟨⟨j, hj⟩, hnd, hall⟩ ↦ ⟨j, ⟨by_contra fun h ↦ hnd
    (hj ▸ (hdvd_iff i j).mpr (by omega)), fun i' hi' ↦ (hdvd_iff i' j).mp
      (hj ▸ hall (d i') (image_univ_mem hd_img i') (hd_inj.ne hi'))⟩, hj⟩,
    fun ⟨j, ⟨_, hall⟩, hj⟩ ↦ hj ▸ ⟨⟨j, rfl⟩, fun hdvd ↦ by have := (hdvd_iff i j).mp hdvd; omega,
      fun d' hd' hne ↦ by
        obtain ⟨i', rfl⟩ := mem_of_image_univ hd_img hd'
        exact (hdvd_iff i' j).mpr (hall i' fun heq ↦ hne (heq ▸ rfl))⟩⟩

private lemma counterexample_non_mod42_of_matrix {k t : ℕ} (n : ℕ) (hn : 2 ≤ n) [NeZero n]
    (hn4 : n % 4 ≠ 2) (p α : Fin k → ℕ) (d : Fin t → ℕ) (β : Fin t → Fin k → ℕ) (D : Finset ℕ)
    (htk : t < k) (hp_prime : ∀ j, (p j).Prime) (hp_inj : Function.Injective p)
    (hα_pos : ∀ j, 1 ≤ α j) (hn_prod : (∏ j, p j ^ α j) = n)
    (hd_prod : ∀ i, (∏ j, p j ^ β i j) = d i) (hd_inj : Function.Injective d)
    (hd_img : Finset.univ.image d = D) (hD : D ⊆ n.properDivisors) (hgcd : D.gcd id = 1)
    (hpriv_ne : ∀ i, (matrixPrivIdx β i).Nonempty) (hc1 : ∀ j, ∃ i, j ∈ matrixPrivIdx β i)
    (hc2 : ∀ j, p j ≠ 2 → 1 < α j → ∀ i, 1 ≤ β i j → 2 ≤ β i j)
    (hc3 : ∀ i₂, (matrixPrivIdx β i₂).card = 1 → (∀ j ∈ matrixPrivIdx β i₂, p j = 2) →
      ∀ i, i ≠ i₂ → ∀ j, p j = 2 → 2 ≤ β i j)
    (hc4 : ∀ i, (∑ j ∈ matrixPrivIdx β i, if α j = 1 then 1 else 2) ≤
      if (∃ j ∈ matrixPrivIdx β i, p j = 2) then 3 else 2) :
    (icgGraph n (D : Set ℕ)).diam = maxDiamBound n ∧
      maxDiamBound n = (∑ j : Fin k, if α j = 1 then 1 else 2) ∧
      (∀ i j, padicValNat (p j) (d i) = β i j) ∧
      (∀ i, privatePrimes n D (d i) = (matrixPrivIdx β i).image p) ∧
      n.primeFactors.card = k := by
  classical
  obtain ⟨hpf_eq, hv_n, hv_d, hmax, hpriv_eq⟩ :=
    setup_sub_rank_matrix β hp_prime hp_inj hα_pos hn_prod hd_prod hd_inj hd_img
  have hpf_card : n.primeFactors.card = k := by
    rw [hpf_eq, Finset.card_image_of_injective _ hp_inj, Finset.card_fin]
  have hcard_lt : D.card < n.primeFactors.card := by
    rw [← hd_img, Finset.card_image_of_injective _ hd_inj, Finset.card_fin, hpf_card]; exact htk
  have hpriv : ∀ x ∈ D, (privatePrimes n D x).Nonempty := fun x hx ↦ by
    obtain ⟨i, rfl⟩ := mem_of_image_univ hd_img hx; rw [hpriv_eq i]; exact (hpriv_ne i).image p
  have hd0 : ∀ i, d i ≠ 0 := fun i ↦
    hd_prod i ▸ Finset.prod_ne_zero_iff.mpr fun j _ ↦ pow_ne_zero _ (hp_prime j).ne_zero
  refine ⟨(diam_icgGraph_eq_maxDiamBound_iff_of_sub_rank hn hn4 hD
    ((icgGraph_connected_iff_gcd_eq_one hn hD).mpr hgcd) hpriv hcard_lt).mpr
    ((subRankNonModFourTwoExtremalCond_iff).mpr ⟨?_, ?_, ?_, ?_⟩),
    hmax, hv_d, hpriv_eq, hpf_card⟩
  · intro q hq; obtain ⟨j, rfl⟩ := mem_of_image_univ hpf_eq.symm hq; obtain ⟨i, hi⟩ := hc1 j
    exact ⟨d i, image_univ_mem hd_img i, hpriv_eq i ▸ Finset.mem_image_of_mem p hi⟩
  · intro q hq hne2 hα x hx hqx
    obtain ⟨j, rfl⟩ := mem_of_image_univ hpf_eq.symm hq
    obtain ⟨i, rfl⟩ := mem_of_image_univ hd_img hx
    have hpos := (hp_prime j).factorization_pos_of_dvd (hd0 i) hqx
    rw [Nat.factorization_def (d i) (hp_prime j), ← Nat.padicValNat_def, hv_d i j] at hpos
    have := hc2 j hne2 (hv_n j ▸ hα) i hpos
    exact (prime_sq_dvd_iff_one_lt_padicValNat (hp_prime j) (hd0 i)).mpr (by rw [hv_d i j]; omega)
  · intro _ d₂ hd₂ h2 hcard1 x hx hne
    obtain ⟨i₂, rfl⟩ := mem_of_image_univ hd_img hd₂
    obtain ⟨i, rfl⟩ := mem_of_image_univ hd_img hx
    rw [hpriv_eq i₂] at hcard1 h2; rw [Finset.card_image_of_injective _ hp_inj] at hcard1
    obtain ⟨j₂, hj₂, hpj₂⟩ := Finset.mem_image.mp h2
    have h2le := hc3 i₂ hcard1 (fun j hj ↦
      (Finset.card_le_one.mp (by omega) j hj j₂ hj₂) ▸ hpj₂) i (fun h ↦ hne (h ▸ rfl)) j₂ hpj₂
    simpa [hpj₂] using (prime_sq_dvd_iff_one_lt_padicValNat (hp_prime j₂) (hd0 i)).mpr
      (by rw [hv_d i j₂]; omega)
  · intro x hx; obtain ⟨i, rfl⟩ := mem_of_image_univ hd_img hx
    rw [hpriv_eq i, Finset.sum_image (fun _ _ _ _ h ↦ hp_inj h),
      Finset.sum_congr rfl fun j _ ↦ by rw [hv_n j]]
    by_cases hex2 : ∃ j ∈ matrixPrivIdx β i, p j = 2
    · have h2m : 2 ∈ (matrixPrivIdx β i).image p := Finset.mem_image.mpr hex2
      simp only [h2m, ↓reduceIte]; simpa [hex2] using hc4 i
    · have h2m : 2 ∉ (matrixPrivIdx β i).image p := fun h ↦ hex2 (Finset.mem_image.mp h)
      simp only [h2m, ↓reduceIte]; simpa [hex2] using hc4 i

/-- Boundary counterexample for Theorem 3.8 `(iii)`: for `n = 1575` (`Odd n`,
`k = 3`) and `D = {35, 9}` (`t = 2`), every divisor admits private primes (`priv(35) = {3}`,
`priv(9) = {5, 7}`) and `1 < padicValNat 5 1575`, yet `(icgGraph 1575 D).diam = 4 < 5 =
maxDiamBound 1575` because `padicValNat 5 35 = 1 < 2`. -/
theorem counterexample_thm38_iii_1575 :
    Odd 1575 ∧ ({35, 9} : Finset ℕ).card < (1575 : ℕ).primeFactors.card ∧
      (icgGraph 1575 ({35, 9} : Set ℕ)).diam = 4 ∧ maxDiamBound 1575 = 5 ∧
      1 < padicValNat 5 1575 ∧ padicValNat 5 35 = 1 := by
  let p : Fin 3 → ℕ := ![3, 5, 7]; let α : Fin 3 → ℕ := ![2, 2, 1]
  let d : Fin 2 → ℕ := ![35, 9]; let D : Finset ℕ := {35, 9}
  obtain ⟨hpf_eq, hv_n, hv_d, hmax, hpriv_eq⟩ := setup_sub_rank_matrix (p := p) (α := α)
    (d := d) ![![0, 1, 1], ![2, 0, 0]] (D := D) (by decide) (by decide) (by decide)
    (by simp [Fin.prod_univ_three, p, α] : (∏ j, p j ^ α j) = 1575)
    (fun i ↦ by fin_cases i <;> simp [Fin.prod_univ_three, p, d])
    (by decide) (by ext x; simp [Fin.exists_fin_two, d, D]; omega)
  have hD : D ⊆ (1575 : ℕ).properDivisors := by decide
  have hp0 : privatePrimes 1575 D 35 = {3} := (hpriv_eq 0).trans (by decide)
  have hp1 : privatePrimes 1575 D 9 = {5, 7} := (hpriv_eq 1).trans (by decide)
  have hpriv : ∀ x ∈ D, (privatePrimes 1575 D x).Nonempty := fun x hx ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · rw [hp0]; exact ⟨3, by decide⟩
    · rw [Finset.mem_singleton.mp hx', hp1]; exact ⟨5, by decide⟩
  have hcond : SubRankOddTwoMulCond 1575 D := subRankOddTwoMulCond_iff.mpr fun x hx ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · refine Or.inr ⟨3, by rw [hp0]; decide, by have := hv_n 0; simp [p, α] at this; omega, ?_⟩
      intro d' hd' hne
      rcases Finset.mem_insert.mp hd' with rfl | hd''
      · exact absurd rfl hne
      · rw [Finset.mem_singleton.mp hd'']; decide
    · rw [Finset.mem_singleton.mp hx', hp1]; exact Or.inl (by decide)
  have hdiam := (diam_icgGraph_eq_two_mul_iff_of_odd (by norm_num) (by decide) hD
    ((icgGraph_connected_iff_gcd_eq_one (by norm_num) hD).mpr (by decide)) hpriv).mpr hcond
  have hv5_n : padicValNat 5 1575 = 2 := hv_n 1
  exact ⟨by decide, by rw [hpf_eq]; decide, by simpa [D] using hdiam,
    hmax.trans (by decide), by omega, hv_d 0 1⟩

/-- Boundary counterexample for Theorem 3.8 `(iv)`: for `n = 180`
(`n % 4 = 0`) and `D = {9, 10}`, `(icgGraph 180 D).diam = maxDiamBound 180 = 5` is attained even
though `padicValNat 2 10 = 1` (`¬ 4 ∣ 10`), because `privatePrimes 180 {9, 10} 9 = {2, 5}`. -/
theorem counterexample_thm38_iv_180 :
    (icgGraph 180 ({9, 10} : Set ℕ)).diam = maxDiamBound 180 ∧ maxDiamBound 180 = 5 ∧
      padicValNat 2 10 = 1 ∧ privatePrimes 180 {9, 10} 9 = {2, 5} := by
  let D : Finset ℕ := {9, 10}
  obtain ⟨hdiam, hmax, hv_d, hpriv_eq, _⟩ := counterexample_non_mod42_of_matrix 180 (by norm_num)
    (by decide) ![2, 3, 5] ![2, 2, 1] ![9, 10] ![![0, 2, 0], ![1, 0, 1]] D (by decide)
    (by decide) (by decide) (by decide) (by simp [Fin.prod_univ_three])
    (fun i ↦ by fin_cases i <;> simp [Fin.prod_univ_three]) (by decide)
    (by ext x; simp [Fin.exists_fin_two, D]; omega) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  exact ⟨by simpa [D] using hdiam, hmax.trans (by decide), hv_d 1 0,
    (hpriv_eq 0).trans (by decide)⟩

/-- Boundary counterexample for Theorem 3.8 `(i)`: for `n = 60` (`n % 4 = 0`)
and `D = {15, 4}`, `(icgGraph 60 D).diam = maxDiamBound 60 = 4` is attained even though
`simplePrimeCount 60 = 2` (via the simple primes `3, 5`), because
`privatePrimes 60 {15, 4} 15 = {2}` and `privatePrimes 60 {15, 4} 4 = {3, 5}`. -/
theorem counterexample_thm38_i_60 :
    (icgGraph 60 ({15, 4} : Set ℕ)).diam = maxDiamBound 60 ∧ maxDiamBound 60 = 4 ∧
      simplePrimeCount 60 = 2 ∧ privatePrimes 60 {15, 4} 15 = {2} ∧
      privatePrimes 60 {15, 4} 4 = {3, 5} := by
  let D : Finset ℕ := {15, 4}
  obtain ⟨hdiam, hmax, _, hpriv_eq, _⟩ := counterexample_non_mod42_of_matrix 60
    (by norm_num) (by decide) ![2, 3, 5] ![2, 1, 1] ![15, 4] ![![0, 1, 1], ![2, 0, 0]] D
    (by decide) (by decide) (by decide) (by decide) (by simp [Fin.prod_univ_three])
    (fun i ↦ by fin_cases i <;> simp [Fin.prod_univ_three]) (by decide)
    (by ext x; simp [Fin.exists_fin_two, D]; omega) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have hmax_eq : maxDiamBound 60 = 4 := hmax.trans (by decide)
  have := maxDiamBound_add_simplePrimeCount 60
  exact ⟨by simpa [D] using hdiam, hmax_eq, by omega,
    (hpriv_eq 0).trans (by decide), (hpriv_eq 1).trans (by decide)⟩

/-- Boundary counterexample for Theorem 3.8 `(i)`: for `n = 420` (`n % 4 = 0`)
and `D = {21, 70, 30}`, `(icgGraph 420 D).diam = maxDiamBound 420 = 5` is attained even though
`padicValNat 2 70 = 1` and `padicValNat 2 30 = 1` (`¬ 4 ∣ 70`, `¬ 4 ∣ 30`), because
`privatePrimes 420 {21, 70, 30} 21 = {2, 5}`. -/
theorem counterexample_thm38_i_420 :
    (icgGraph 420 ({21, 70, 30} : Set ℕ)).diam = maxDiamBound 420 ∧ maxDiamBound 420 = 5 ∧
      padicValNat 2 70 = 1 ∧ padicValNat 2 30 = 1 ∧
      privatePrimes 420 {21, 70, 30} 21 = {2, 5} := by
  let D : Finset ℕ := {21, 70, 30}
  obtain ⟨hdiam, hmax, hv_d, hpriv_eq, _⟩ := counterexample_non_mod42_of_matrix 420 (by norm_num)
    (by decide) ![2, 3, 5, 7] ![2, 1, 1, 1] ![21, 70, 30]
    ![![0, 1, 0, 1], ![1, 0, 1, 1], ![1, 1, 1, 0]] D (by decide) (by decide) (by decide)
    (by decide) (by simp [Fin.prod_univ_four])
    (fun i ↦ by fin_cases i <;> simp [Fin.prod_univ_four])
    (by decide) (by ext x; simp [Fin.exists_fin_succ, D]; omega) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  exact ⟨by simpa [D] using hdiam, hmax.trans (by decide),
    hv_d 1 0, hv_d 2 0, (hpriv_eq 0).trans (by decide)⟩

end Papers.arxiv_2307_09081
