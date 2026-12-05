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

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Full-Rank Extremal Characterization, Precision Counterexamples, and Explicit Examples

This module completes the proof of Theorem 3.2, establishes attainability of
the bound `maxDiamBound n` (`r(n)`) by a full-rank divisor set for every `n ≥ 2`, records concrete
precision counterexamples clarifying the index and multiplicity restrictions in Condition (ii) of
Theorem 3.2, and formalizes Examples (i)–(v) from Section 3.1 of Milan Bašić, Aleksandar Ilić, and
Aleksandar Stamenković, *Maximal diameter of integral circulant graphs* (`arXiv:2307.09081v1`,
`arXiv:2307.09081`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2307_09081.diam_eq_maxDiamBound_of_condI`,
  `Papers.arxiv_2307_09081.diam_eq_maxDiamBound_of_condII`: the lower-bound half of Theorem 3.2,
  showing `(icgGraph n D).diam = maxDiamBound n` under each extremal condition.
* `Papers.arxiv_2307_09081.diam_icgGraph_eq_maxDiamBound_iff_of_full_rank`: complete equivalence
  characterizing when a full-rank private-prime divisor system attains diameter `maxDiamBound n`.
* `Papers.arxiv_2307_09081.exists_full_rank_diam_eq_maxDiamBound`: explicit construction of a
  connected full-rank proper-divisor set `D` with `(icgGraph n D).diam = maxDiamBound n` for every
  `n ≥ 2`.
* `Papers.arxiv_2307_09081.counterexample_thm32_ii_eighteen`,
  `Papers.arxiv_2307_09081.counterexample_thm32_ii_ninety`: concrete extremal graphs at `n = 18`
  and `n = 90` demonstrating why Condition (ii) excludes `i = j` from `1 < padicValNat (p j) (d i)`
  and restricts uniqueness of `padicValNat (p j) (d i₁) = 1` to higher-multiplicity prime factors.
* `Papers.arxiv_2307_09081.diam_icgGraph_example_i`,
  `Papers.arxiv_2307_09081.diam_icgGraph_example_ii`,
  `Papers.arxiv_2307_09081.diam_icgGraph_example_iii`,
  `Papers.arxiv_2307_09081.diam_icgGraph_example_iv`,
  `Papers.arxiv_2307_09081.diam_icgGraph_example_v`: exact algebraic diameter computations for
  Examples (i)–(v) of orders `540`, `6750`, `1260`, `420`, and `22050`.

## Source correspondence

* `elsarticle-template-1-num.tex`, Theorem 3.2 (`\label{thm:r(n)}`,
  lines 585–766): `diam_eq_maxDiamBound_of_condI`, `diam_eq_maxDiamBound_of_condII`,
  `diam_icgGraph_eq_maxDiamBound_iff_of_full_rank`, `exists_full_rank_diam_eq_maxDiamBound`,
  `counterexample_thm32_ii_eighteen`, `counterexample_thm32_ii_ninety`.
* Section 3.1, Examples (i)–(v) (lines 768–806): `diam_icgGraph_example_i` (lines 770–795,
  including `dist 0 354 = 5` and `dist 0 l = 3` for `Nat.Coprime l.val 540`),
  `diam_icgGraph_example_ii` (line 796), `diam_icgGraph_example_iii` (lines 798–800),
  `diam_icgGraph_example_iv` (line 802), `diam_icgGraph_example_v` (line 805).
-/

public section

namespace Papers.arxiv_2307_09081

open SimpleGraph

/-! ### 1. Congruence Walk Fibers and Modular Cardinality Lower Bounds -/

private def stepFiber (n : ℕ) {m : ℕ} (x : Fin m → ℤ) (di : ℕ) : Finset (Fin m) :=
  Finset.univ.filter (fun s ↦ Int.gcd (x s) n = di)

private lemma mem_stepFiber {n m : ℕ} {x : Fin m → ℤ} {di : ℕ} {s : Fin m} :
    s ∈ stepFiber n x di ↔ Int.gcd (x s) n = di := by
  simp [stepFiber]

private lemma disjoint_stepFiber {n m : ℕ} (x : Fin m → ℤ) {a b : ℕ} (hab : a ≠ b) :
    Disjoint (stepFiber n x a) (stepFiber n x b) := by
  rw [Finset.disjoint_left]
  exact fun _ ha hb ↦ hab ((mem_stepFiber.mp ha).symm.trans (mem_stepFiber.mp hb))

private lemma biUnion_stepFiber_eq_univ {n m k : ℕ} {D : Finset ℕ} {d : Fin k → ℕ}
    (hd_img : Finset.univ.image d = D) {x : Fin m → ℤ}
    (hgcd : ∀ s, Int.gcd (x s) n ∈ (D : Set ℕ)) :
    Finset.univ.biUnion (fun i ↦ stepFiber n x (d i)) = Finset.univ := by
  ext s
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_stepFiber, iff_true]
  have hs : Int.gcd (x s) n ∈ D := hgcd s
  rw [← hd_img, Finset.mem_image] at hs
  obtain ⟨i, _, hi⟩ := hs
  exact ⟨i, hi.symm⟩

private lemma sum_card_stepFiber {n m k : ℕ} {D : Finset ℕ} {d : Fin k → ℕ}
    (hd_img : Finset.univ.image d = D) (hd_inj : Function.Injective d) {x : Fin m → ℤ}
    (hgcd : ∀ s, Int.gcd (x s) n ∈ (D : Set ℕ)) :
    (∑ i : Fin k, (stepFiber n x (d i)).card) = m :=
  calc
    (∑ i : Fin k, (stepFiber n x (d i)).card) =
        (Finset.univ.biUnion (fun i ↦ stepFiber n x (d i))).card :=
      (Finset.card_biUnion fun _ _ _ _ hij ↦ disjoint_stepFiber x (hd_inj.ne hij)).symm
    _ = m := by rw [biUnion_stepFiber_eq_univ hd_img hgcd, Finset.card_fin]

private lemma sum_stepFiber_eq_sum {n m k : ℕ} {D : Finset ℕ} {d : Fin k → ℕ}
    (hd_img : Finset.univ.image d = D) (hd_inj : Function.Injective d) {x : Fin m → ℤ}
    (hgcd : ∀ s, Int.gcd (x s) n ∈ (D : Set ℕ)) :
    (∑ i : Fin k, ∑ s ∈ stepFiber n x (d i), x s) = ∑ s : Fin m, x s := by
  rw [← Finset.sum_biUnion (fun _ _ _ _ hij ↦ disjoint_stepFiber x (hd_inj.ne hij)),
    biUnion_stepFiber_eq_univ hd_img hgcd]

private lemma dvd_step_of_dvd {n m : ℕ} {x : Fin m → ℤ} {di a : ℕ} {s : Fin m}
    (hs : s ∈ stepFiber n x di) (ha : a ∣ di) : (a : ℤ) ∣ x s :=
  (Int.natCast_dvd_natCast.mpr ha).trans (mem_stepFiber.mp hs ▸ Int.gcd_dvd_left (x s) n)

private lemma not_dvd_step_of_not_dvd {n m : ℕ} {x : Fin m → ℤ} {di a : ℕ} {s : Fin m}
    (hs : s ∈ stepFiber n x di) (han : a ∣ n) (hand : ¬ a ∣ di) : ¬ (a : ℤ) ∣ x s := fun hax ↦
  hand (mem_stepFiber.mp hs ▸
    Int.natCast_dvd_natCast.mp (Int.dvd_coe_gcd hax (Int.natCast_dvd_natCast.mpr han)))

private lemma dvd_fiber_sum_of_dvd {n m : ℕ} {x : Fin m → ℤ} {di a : ℕ} (ha : a ∣ di) :
    (a : ℤ) ∣ ∑ s ∈ stepFiber n x di, x s :=
  Finset.dvd_sum fun _ hs ↦ dvd_step_of_dvd hs ha

private lemma dvd_sum_sub_of_zmod_eq {n m : ℕ} {x : Fin m → ℤ} {L : ℤ}
    (hsum : (∑ s, (x s : ZMod n)) = (L : ZMod n)) : (n : ℤ) ∣ (∑ s, x s) - L := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_sum, hsum, sub_self]

private lemma one_le_card_stepFiber {n m k : ℕ} {D : Finset ℕ} {d : Fin k → ℕ}
    (hd_img : Finset.univ.image d = D) (hd_inj : Function.Injective d) {x : Fin m → ℤ}
    (hgcd : ∀ s, Int.gcd (x s) n ∈ (D : Set ℕ)) {L : ℤ} (hmod : (n : ℤ) ∣ (∑ s, x s) - L)
    (j : Fin k) {q : ℕ} (hqn : q ∣ n) (hdiv : ∀ i, i ≠ j → q ∣ d i) (hndL : ¬ (q : ℤ) ∣ L) :
    1 ≤ (stepFiber n x (d j)).card := by
  by_contra hlt
  have hempty : stepFiber n x (d j) = ∅ := Finset.card_eq_zero.mp (by omega)
  have hqd_sum : (q : ℤ) ∣ ∑ s : Fin m, x s := by
    rw [← sum_stepFiber_eq_sum hd_img hd_inj hgcd,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ j), hempty, Finset.sum_empty, zero_add]
    exact Finset.dvd_sum fun i hi ↦ dvd_fiber_sum_of_dvd (hdiv i (Finset.mem_erase.mp hi).1)
  have hq_diff : (q : ℤ) ∣ (∑ s, x s) - L := (Int.natCast_dvd_natCast.mpr hqn).trans hmod
  exact hndL (by simpa using dvd_sub hqd_sum hq_diff)

private lemma card_stepFiber_two_odd {n m k : ℕ} {D : Finset ℕ} {d : Fin k → ℕ}
    (hd_img : Finset.univ.image d = D) (hd_inj : Function.Injective d) {x : Fin m → ℤ}
    (hgcd : ∀ s, Int.gcd (x s) n ∈ (D : Set ℕ)) {L : ℤ} (hmod : (n : ℤ) ∣ (∑ s, x s) - L)
    (i₁ : Fin k) (h2n : 2 ∣ n) (hnd1 : ¬ 2 ∣ d i₁) (hdiv : ∀ i, i ≠ i₁ → 2 ∣ d i)
    (hL_odd : ¬ (2 : ℤ) ∣ L) :
    (stepFiber n x (d i₁)).card = 1 ∨ 3 ≤ (stepFiber n x (d i₁)).card := by
  have hpar_f : (2 : ℤ) ∣
      (∑ s ∈ stepFiber n x (d i₁), x s) - ((stepFiber n x (d i₁)).card : ℤ) := by
    have hsub : (∑ s ∈ stepFiber n x (d i₁), x s) - ((stepFiber n x (d i₁)).card : ℤ) =
        ∑ s ∈ stepFiber n x (d i₁), (x s - 1) := by simp [Finset.sum_sub_distrib]
    rw [hsub]
    refine Finset.dvd_sum fun s hs ↦ ?_
    have hodd : ¬ (2 : ℤ) ∣ x s := not_dvd_step_of_not_dvd hs h2n hnd1
    omega
  have her : (2 : ℤ) ∣ ∑ i ∈ Finset.univ.erase i₁, ∑ s ∈ stepFiber n x (d i), x s :=
    Finset.dvd_sum fun i hi ↦ dvd_fiber_sum_of_dvd (hdiv i (Finset.mem_erase.mp hi).1)
  have h2_diff : (2 : ℤ) ∣ (∑ s, x s) - L := (Int.natCast_dvd_natCast.mpr h2n).trans hmod
  rw [← sum_stepFiber_eq_sum hd_img hd_inj hgcd,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i₁)] at h2_diff
  have hcard_L : (2 : ℤ) ∣ ((stepFiber n x (d i₁)).card : ℤ) - L := by
    simpa using dvd_sub (dvd_sub h2_diff her) hpar_f
  have hcard_odd : ¬ (2 : ℤ) ∣ ((stepFiber n x (d i₁)).card : ℤ) := fun hd ↦
    hL_odd (by simpa using dvd_sub hd hcard_L)
  omega

private lemma two_le_card_stepFiber_of_sq_dvd {n m k : ℕ} {D : Finset ℕ} {d : Fin k → ℕ}
    (hd_img : Finset.univ.image d = D) (hd_inj : Function.Injective d) {x : Fin m → ℤ}
    (hgcd : ∀ s, Int.gcd (x s) n ∈ (D : Set ℕ)) {L : ℤ} (hmod : (n : ℤ) ∣ (∑ s, x s) - L)
    (j : Fin k) {q : ℕ} (hq_sq_n : q ^ 2 ∣ n) (hndj : ¬ q ∣ d j)
    (hdiv_sq : ∀ i, i ≠ j → q ^ 2 ∣ d i) (hqL : (q : ℤ) ∣ L)
    (hnsqL : ¬ ((q ^ 2 : ℕ) : ℤ) ∣ L) :
    2 ≤ (stepFiber n x (d j)).card := by
  have hq_n : q ∣ n := dvd_trans ⟨q, sq q⟩ hq_sq_n
  have hsq_diff : ((q ^ 2 : ℕ) : ℤ) ∣ (∑ s, x s) - L :=
    (Int.natCast_dvd_natCast.mpr hq_sq_n).trans hmod
  rw [← sum_stepFiber_eq_sum hd_img hd_inj hgcd,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at hsq_diff
  have her : ((q ^ 2 : ℕ) : ℤ) ∣ ∑ i ∈ Finset.univ.erase j, ∑ s ∈ stepFiber n x (d i), x s :=
    Finset.dvd_sum fun i hi ↦ dvd_fiber_sum_of_dvd (hdiv_sq i (Finset.mem_erase.mp hi).1)
  have hfj : ((q ^ 2 : ℕ) : ℤ) ∣ (∑ s ∈ stepFiber n x (d j), x s) - L := by
    have hsub := dvd_sub hsq_diff her
    rwa [add_sub_right_comm, add_sub_cancel_right] at hsub
  by_contra hlt
  rcases (by omega : (stepFiber n x (d j)).card = 0 ∨ (stepFiber n x (d j)).card = 1) with
    hc0 | hc1
  · rw [Finset.card_eq_zero.mp hc0, Finset.sum_empty, zero_sub, dvd_neg] at hfj
    exact hnsqL hfj
  · obtain ⟨s₀, hs₀⟩ := Finset.card_eq_one.mp hc1
    have hs₀_mem : s₀ ∈ stepFiber n x (d j) := hs₀ ▸ Finset.mem_singleton_self s₀
    rw [hs₀, Finset.sum_singleton] at hfj
    have hq_sq : (q : ℤ) ∣ ((q ^ 2 : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr ⟨q, sq q⟩
    have hq_xs₀ : (q : ℤ) ∣ x s₀ := by simpa using dvd_add (hq_sq.trans hfj) hqL
    exact not_dvd_step_of_not_dvd hs₀_mem hq_n hndj hq_xs₀

private lemma two_le_card_stepFiber_of_singleton {n m k : ℕ} {D : Finset ℕ} {d : Fin k → ℕ}
    (hd_img : Finset.univ.image d = D) (hd_inj : Function.Injective d) {x : Fin m → ℤ}
    (hgcd : ∀ s, Int.gcd (x s) n ∈ (D : Set ℕ)) {L : ℤ} (hmod : (n : ℤ) ∣ (∑ s, x s) - L)
    {i₁ j : Fin k} (hi₁j : i₁ ≠ j) {q : ℕ} (hq_sq_n : q ^ 2 ∣ n) (hndj : ¬ q ∣ d j)
    (hq_d1 : q ∣ d i₁) (hnsq_d1 : ¬ q ^ 2 ∣ d i₁)
    (hdiv_sq : ∀ i, i ≠ i₁ → i ≠ j → q ^ 2 ∣ d i) (hsqL : ((q ^ 2 : ℕ) : ℤ) ∣ L)
    (hc1 : (stepFiber n x (d i₁)).card = 1) :
    2 ≤ (stepFiber n x (d j)).card := by
  have hq_n : q ∣ n := dvd_trans ⟨q, sq q⟩ hq_sq_n
  obtain ⟨s₁, hs₁⟩ := Finset.card_eq_one.mp hc1
  have hs₁_mem : s₁ ∈ stepFiber n x (d i₁) := hs₁ ▸ Finset.mem_singleton_self s₁
  have hq_xs₁ : (q : ℤ) ∣ x s₁ := dvd_step_of_dvd hs₁_mem hq_d1
  have hnsq_xs₁ : ¬ ((q ^ 2 : ℕ) : ℤ) ∣ x s₁ := not_dvd_step_of_not_dvd hs₁_mem hq_sq_n hnsq_d1
  have hsq_diff : ((q ^ 2 : ℕ) : ℤ) ∣ (∑ s, x s) - L :=
    (Int.natCast_dvd_natCast.mpr hq_sq_n).trans hmod
  have hj_mem : j ∈ Finset.univ.erase i₁ := Finset.mem_erase.mpr ⟨hi₁j.symm, Finset.mem_univ j⟩
  rw [← sum_stepFiber_eq_sum hd_img hd_inj hgcd,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i₁), ← Finset.add_sum_erase _ _ hj_mem,
    hs₁, Finset.sum_singleton] at hsq_diff
  have her : ((q ^ 2 : ℕ) : ℤ) ∣
      ∑ i ∈ (Finset.univ.erase i₁).erase j, ∑ s ∈ stepFiber n x (d i), x s :=
    Finset.dvd_sum fun i hi ↦ dvd_fiber_sum_of_dvd (hdiv_sq i
      (Finset.mem_erase.mp (Finset.mem_of_mem_erase hi)).1 (Finset.mem_erase.mp hi).1)
  have hpair : ((q ^ 2 : ℕ) : ℤ) ∣ x s₁ + ∑ s ∈ stepFiber n x (d j), x s := by
    have hsub := dvd_sub (dvd_add hsq_diff hsqL) her
    have heq : (x s₁ + (∑ s ∈ stepFiber n x (d j), x s +
        ∑ i ∈ (Finset.univ.erase i₁).erase j, ∑ s ∈ stepFiber n x (d i), x s) - L + L) -
        ∑ i ∈ (Finset.univ.erase i₁).erase j, ∑ s ∈ stepFiber n x (d i), x s =
        x s₁ + ∑ s ∈ stepFiber n x (d j), x s := by ring
    rwa [heq] at hsub
  by_contra hlt
  rcases (by omega : (stepFiber n x (d j)).card = 0 ∨ (stepFiber n x (d j)).card = 1) with
    hc0 | hcj1
  · rw [Finset.card_eq_zero.mp hc0, Finset.sum_empty, add_zero] at hpair
    exact hnsq_xs₁ hpair
  · obtain ⟨s₀, hs₀⟩ := Finset.card_eq_one.mp hcj1
    have hs₀_mem : s₀ ∈ stepFiber n x (d j) := hs₀ ▸ Finset.mem_singleton_self s₀
    rw [hs₀, Finset.sum_singleton] at hpair
    have hq_sq : (q : ℤ) ∣ ((q ^ 2 : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr ⟨q, sq q⟩
    have hq_xs₀ : (q : ℤ) ∣ x s₀ := by simpa using dvd_sub (hq_sq.trans hpair) hq_xs₁
    exact not_dvd_step_of_not_dvd hs₀_mem hq_n hndj hq_xs₀

/-! ### 2. Lower-Bound Half and Full Equivalence of the Full-Rank Extremal Theorem -/

private lemma padicValNat_eq_fac' {p : ℕ} (hp : p.Prime) (m : ℕ) :
    padicValNat p m = m.factorization p := by
  rw [Nat.padicValNat_def, Nat.factorization_def m hp]

private lemma prime_sq_dvd_of_one_lt_padicValNat {p m : ℕ} (hp : p.Prime) (hm0 : m ≠ 0)
    (hgt : 1 < padicValNat p m) : p ^ 2 ∣ m := by
  rw [hp.pow_dvd_iff_le_factorization hm0, ← padicValNat_eq_fac' hp m]; omega

private lemma not_prime_sq_dvd_of_padicValNat_eq_one {p m : ℕ} (hp : p.Prime) (hm0 : m ≠ 0)
    (heq : padicValNat p m = 1) : ¬ p ^ 2 ∣ m := by
  rw [hp.pow_dvd_iff_le_factorization hm0, ← padicValNat_eq_fac' hp m]; omega

private lemma padicValNat_pos_of_mem' {n p : ℕ} (hp : p ∈ n.primeFactors) :
    1 ≤ padicValNat p n := by
  obtain ⟨hprime, hdvd, hn0⟩ := Nat.mem_primeFactors.mp hp
  rw [padicValNat_eq_fac' hprime n]
  exact hprime.factorization_pos_of_dvd hn0 hdvd

private lemma maxDiamBound_eq_sum_fin' {n : ℕ} {p : Fin n.primeFactors.card → ℕ}
    (hp_mem : ∀ i, p i ∈ n.primeFactors) (hp_inj : Function.Injective p) :
    maxDiamBound n =
      ∑ j : Fin n.primeFactors.card, if padicValNat (p j) n = 1 then 1 else 2 := by
  have himg : Finset.univ.image p = n.primeFactors := by
    apply Finset.eq_of_subset_of_card_le
    · intro q hq; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq; exact hp_mem i
    · rw [Finset.card_image_of_injective _ hp_inj, Finset.card_fin]
  have h := maxDiamBound_eq_sum_primeFactors n
  rw [← himg, Finset.sum_image (fun _ _ _ _ heq ↦ hp_inj heq)] at h
  exact h

private lemma not_dvd_of_modEq_neg_one {p α : ℕ} (hp : p.Prime) (hα : 1 ≤ α) {L : ℤ}
    (hmod : L ≡ -1 [ZMOD (p ^ α : ℤ)]) : ¬ (p : ℤ) ∣ L := by
  intro hd
  have hp_pow : (p : ℤ) ∣ (p ^ α : ℤ) := dvd_pow_self (p : ℤ) (by omega)
  have hsub : (p : ℤ) ∣ -1 - L := hp_pow.trans (Int.modEq_iff_dvd.mp hmod)
  have h1 : (p : ℤ) ∣ 1 := by simpa using dvd_neg.mpr (dvd_add hsub hd)
  exact hp.not_dvd_one (Int.ofNat_dvd.mp h1)

private lemma dvd_and_not_sq_dvd_of_modEq_prime {p α : ℕ} (hp : p.Prime) (hα : 1 < α) {L : ℤ}
    (hmod : L ≡ (p : ℤ) [ZMOD (p ^ α : ℤ)]) :
    (p : ℤ) ∣ L ∧ ¬ ((p ^ 2 : ℕ) : ℤ) ∣ L := by
  have hsq_pow : ((p ^ 2 : ℕ) : ℤ) ∣ (p ^ α : ℤ) := by
    exact_mod_cast pow_dvd_pow p (by omega : 2 ≤ α)
  have hsub : ((p ^ 2 : ℕ) : ℤ) ∣ (p : ℤ) - L := hsq_pow.trans (Int.modEq_iff_dvd.mp hmod)
  have hp_sq : (p : ℤ) ∣ ((p ^ 2 : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr ⟨p, sq p⟩
  refine ⟨by simpa using dvd_sub (dvd_refl (p : ℤ)) (hp_sq.trans hsub), fun hsqL ↦ ?_⟩
  have hsq_p : p ^ 2 ∣ p := Int.ofNat_dvd.mp (by simpa using dvd_add hsub hsqL)
  have hle : p * p ≤ p := by simpa [sq] using Nat.le_of_dvd hp.pos hsq_p
  have hge : p * 2 ≤ p * p := Nat.mul_le_mul_left p hp.two_le
  have hp2 := hp.two_le
  omega

/-- If a full-rank private-prime divisor system `(d, p)` of `n ≥ 2` satisfies
`FullRankExtremalCondI n d p`, then the integral circulant graph `icgGraph n D` attains diameter
`maxDiamBound n`. -/
theorem diam_eq_maxDiamBound_of_condI {n : ℕ} (hn : 2 ≤ n) [NeZero n] {D : Finset ℕ}
    (hD : D ⊆ n.properDivisors) {d p : Fin n.primeFactors.card → ℕ}
    (hd_img : Finset.univ.image d = D) (hp_mem : ∀ i, p i ∈ n.primeFactors)
    (hp_inj : Function.Injective p) (h_nondiv : ∀ i, ¬ p i ∣ d i)
    (h_div : ∀ i j, j ≠ i → p j ∣ d i) (hI : FullRankExtremalCondI n d p) :
    (icgGraph n (D : Set ℕ)).diam = maxDiamBound n := by
  have hconn := icgGraph_connected_of_full_rank_private hn hD hd_img hp_mem hp_inj h_nondiv
  have hd_inj := injective_of_private_primes h_nondiv h_div
  have hd_ne0 : ∀ i, d i ≠ 0 := fun i ↦
    (Nat.pos_of_dvd_of_pos (Nat.mem_properDivisors.mp
      (hD (hd_img ▸ Finset.mem_image_of_mem d (Finset.mem_univ i)))).1 (by omega)).ne'
  obtain ⟨L, hL⟩ := exists_int_modEq_primeFactors (by omega : 0 < n)
    (fun q ↦ if padicValNat q n = 1 then -1 else (q : ℤ))
  refine le_antisymm
    (diam_icgGraph_le_maxDiamBound_of_full_rank hn hD hd_img hp_mem hp_inj h_nondiv h_div) ?_
  refine (le_dist_zero_of_forall_lt_int_steps hconn (l := (L : ZMod n)) ?_).trans
    (dist_le_diam (connected_iff_ediam_ne_top.mp hconn))
  intro m hm x hgcd hsum
  have hmod := dvd_sum_sub_of_zmod_eq hsum
  have hpt : ∀ j : Fin n.primeFactors.card,
      (if padicValNat (p j) n = 1 then 1 else 2) ≤ (stepFiber n x (d j)).card := fun j ↦ by
    obtain ⟨hpj, hpj_dvd, _⟩ := Nat.mem_primeFactors.mp (hp_mem j)
    have hα_pos := padicValNat_pos_of_mem' (hp_mem j)
    have hLj := hL (p j) (hp_mem j)
    by_cases hα1 : padicValNat (p j) n = 1
    · simp only [hα1, ↓reduceIte] at hLj ⊢
      exact one_le_card_stepFiber hd_img hd_inj hgcd hmod j hpj_dvd
        (fun i hij ↦ h_div i j hij.symm) (not_dvd_of_modEq_neg_one hpj (by omega) hLj)
    · have hα_gt1 : 1 < padicValNat (p j) n := by omega
      simp only [hα1, ↓reduceIte] at hLj ⊢
      obtain ⟨hpL, hnsqL⟩ := dvd_and_not_sq_dvd_of_modEq_prime hpj hα_gt1 hLj
      exact two_le_card_stepFiber_of_sq_dvd hd_img hd_inj hgcd hmod j
        (prime_sq_dvd_of_one_lt_padicValNat hpj (by omega) hα_gt1) (h_nondiv j)
        (fun i hij ↦ prime_sq_dvd_of_one_lt_padicValNat hpj (hd_ne0 i)
          ((FullRankExtremalCondI_def n d p).mp hI j hα_gt1 i hij)) hpL hnsqL
  have hle_m : maxDiamBound n ≤ m := by
    rw [maxDiamBound_eq_sum_fin' hp_mem hp_inj, ← sum_card_stepFiber hd_img hd_inj hgcd]
    exact Finset.sum_le_sum fun j _ ↦ hpt j
  omega

/-- If a full-rank private-prime divisor system `(d, p)` of `n ≥ 2` satisfies
`FullRankExtremalCondII n d p`, then the integral circulant graph `icgGraph n D` attains diameter
`maxDiamBound n`. -/
theorem diam_eq_maxDiamBound_of_condII {n : ℕ} (hn : 2 ≤ n) [NeZero n] {D : Finset ℕ}
    (hD : D ⊆ n.properDivisors) {d p : Fin n.primeFactors.card → ℕ}
    (hd_img : Finset.univ.image d = D) (hp_mem : ∀ i, p i ∈ n.primeFactors)
    (hp_inj : Function.Injective p) (h_nondiv : ∀ i, ¬ p i ∣ d i)
    (h_div : ∀ i j, j ≠ i → p j ∣ d i) (hII : FullRankExtremalCondII n d p) :
    (icgGraph n (D : Set ℕ)).diam = maxDiamBound n := by
  classical
  obtain ⟨hn_mod4, i₁, j, hpi₁, hji₁, hαj, hval1, hj_other, hm_other⟩ :=
    (FullRankExtremalCondII_def n d p).mp hII
  have hconn := icgGraph_connected_of_full_rank_private hn hD hd_img hp_mem hp_inj h_nondiv
  have hd_inj := injective_of_private_primes h_nondiv h_div
  have hd_ne0 : ∀ i, d i ≠ 0 := fun i ↦
    (Nat.pos_of_dvd_of_pos (Nat.mem_properDivisors.mp
      (hD (hd_img ▸ Finset.mem_image_of_mem d (Finset.mem_univ i)))).1 (by omega)).ne'
  have hαi₁ : padicValNat (p i₁) n = 1 := by
    have hpos := padicValNat_pos_of_mem' (hp_mem i₁)
    by_contra hne
    have h4 : 2 ^ 2 ∣ n := prime_sq_dvd_of_one_lt_padicValNat Nat.prime_two (by omega)
      (hpi₁ ▸ (by omega : 1 < padicValNat (p i₁) n))
    omega
  obtain ⟨L, hL⟩ := exists_int_modEq_primeFactors (by omega : 0 < n)
    (fun q ↦ if q = p j then ((p j ^ 2 : ℕ) : ℤ) else
      if padicValNat q n = 1 then -1 else (q : ℤ))
  refine le_antisymm
    (diam_icgGraph_le_maxDiamBound_of_full_rank hn hD hd_img hp_mem hp_inj h_nondiv h_div) ?_
  refine (le_dist_zero_of_forall_lt_int_steps hconn (l := (L : ZMod n)) ?_).trans
    (dist_le_diam (connected_iff_ediam_ne_top.mp hconn))
  intro m hm x hgcd hsum
  have hmod := dvd_sum_sub_of_zmod_eq hsum
  have hsqL_j : ((p j ^ 2 : ℕ) : ℤ) ∣ L := by
    have hLj := hL (p j) (hp_mem j)
    simp only [↓reduceIte] at hLj
    have hsq_pow : ((p j ^ 2 : ℕ) : ℤ) ∣ (p j ^ padicValNat (p j) n : ℤ) := by
      exact_mod_cast pow_dvd_pow (p j) (by omega : 2 ≤ padicValNat (p j) n)
    have hsub := hsq_pow.trans (Int.modEq_iff_dvd.mp hLj)
    exact by simpa using dvd_sub (dvd_refl ((p j ^ 2 : ℕ) : ℤ)) hsub
  have hL_odd : ¬ (2 : ℤ) ∣ L := by
    have hLi₁ := hL (p i₁) (hp_mem i₁)
    have hpne : p i₁ ≠ p j := hp_inj.ne hji₁.symm
    simp only [hpne, hαi₁, ↓reduceIte] at hLi₁
    have hnd := not_dvd_of_modEq_neg_one (hpi₁ ▸ Nat.prime_two) (by omega) hLi₁
    rwa [hpi₁] at hnd
  have hpair_ge : 3 ≤ (stepFiber n x (d i₁)).card + (stepFiber n x (d j)).card := by
    have h2n : 2 ∣ n := hpi₁ ▸ (Nat.mem_primeFactors.mp (hp_mem i₁)).2.1
    rcases card_stepFiber_two_odd hd_img hd_inj hgcd hmod i₁ h2n (hpi₁ ▸ h_nondiv i₁)
        (fun i hi ↦ hpi₁ ▸ h_div i i₁ hi.symm) hL_odd with hc1 | hc3
    · have hpj : (p j).Prime := (Nat.mem_primeFactors.mp (hp_mem j)).1
      have hc2 := two_le_card_stepFiber_of_singleton hd_img hd_inj hgcd hmod hji₁.symm
        (prime_sq_dvd_of_one_lt_padicValNat hpj (by omega) hαj) (h_nondiv j)
        (h_div i₁ j hji₁) (not_prime_sq_dvd_of_padicValNat_eq_one hpj (hd_ne0 i₁) hval1)
        (fun i hi₁ hij ↦ prime_sq_dvd_of_one_lt_padicValNat hpj (hd_ne0 i) (hj_other i hi₁ hij))
        hsqL_j hc1
      omega
    · omega
  let wt : Fin n.primeFactors.card → ℕ := fun i ↦ if padicValNat (p i) n = 1 then 1 else 2
  have hrest : ∀ i ∈ (Finset.univ.erase i₁).erase j, wt i ≤ (stepFiber n x (d i)).card := by
    intro i hi
    have hij : i ≠ j := (Finset.mem_erase.mp hi).1
    have hpne : p i ≠ p j := hp_inj.ne hij
    obtain ⟨hpi, hpi_dvd, _⟩ := Nat.mem_primeFactors.mp (hp_mem i)
    have hα_pos := padicValNat_pos_of_mem' (hp_mem i)
    have hLi := hL (p i) (hp_mem i)
    by_cases hα1 : padicValNat (p i) n = 1
    · simp only [wt, hpne, hα1, ↓reduceIte] at hLi ⊢
      exact one_le_card_stepFiber hd_img hd_inj hgcd hmod i hpi_dvd
        (fun i' hi' ↦ h_div i' i hi'.symm) (not_dvd_of_modEq_neg_one hpi (by omega) hLi)
    · have hα_gt1 : 1 < padicValNat (p i) n := by omega
      simp only [wt, hpne, hα1, ↓reduceIte] at hLi ⊢
      obtain ⟨hpL, hnsqL⟩ := dvd_and_not_sq_dvd_of_modEq_prime hpi hα_gt1 hLi
      exact two_le_card_stepFiber_of_sq_dvd hd_img hd_inj hgcd hmod i
        (prime_sq_dvd_of_one_lt_padicValNat hpi (by omega) hα_gt1) (h_nondiv i)
        (fun i' hi' ↦ prime_sq_dvd_of_one_lt_padicValNat hpi (hd_ne0 i')
          (hm_other i hij hα_gt1 i' hi')) hpL hnsqL
  have hj_mem : j ∈ Finset.univ.erase i₁ := Finset.mem_erase.mpr ⟨hji₁, Finset.mem_univ j⟩
  have hwt_sum : maxDiamBound n =
      wt i₁ + (wt j + ∑ i ∈ (Finset.univ.erase i₁).erase j, wt i) := by
    rw [maxDiamBound_eq_sum_fin' hp_mem hp_inj]
    change (∑ i, wt i) = _
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₁), ← Finset.add_sum_erase _ _ hj_mem]
  have hm_sum : (stepFiber n x (d i₁)).card +
      ((stepFiber n x (d j)).card +
        ∑ i ∈ (Finset.univ.erase i₁).erase j, (stepFiber n x (d i)).card) = m := by
    calc
      (stepFiber n x (d i₁)).card +
          ((stepFiber n x (d j)).card +
            ∑ i ∈ (Finset.univ.erase i₁).erase j, (stepFiber n x (d i)).card) =
          (stepFiber n x (d i₁)).card +
            ∑ i ∈ Finset.univ.erase i₁, (stepFiber n x (d i)).card := by
        rw [Finset.add_sum_erase (Finset.univ.erase i₁)
          (fun i ↦ (stepFiber n x (d i)).card) hj_mem]
      _ = ∑ i : Fin n.primeFactors.card, (stepFiber n x (d i)).card := by
        rw [Finset.add_sum_erase Finset.univ (fun i ↦ (stepFiber n x (d i)).card)
          (Finset.mem_univ i₁)]
      _ = m := sum_card_stepFiber hd_img hd_inj hgcd
  have hw1 : wt i₁ = 1 := by simp [wt, hαi₁]
  have hwj : wt j = 2 := by dsimp only [wt]; split_ifs <;> omega
  have hsum_rest := Finset.sum_le_sum hrest
  omega

/-- For `2 ≤ n` and any full-rank divisor system `D ⊆ n.properDivisors` with private-prime
enumeration `(d, p)`, the graph `icgGraph n D` attains the maximal full-rank diameter
`maxDiamBound n` if and only if either `FullRankExtremalCondI n d p` or
`FullRankExtremalCondII n d p` holds. -/
theorem diam_icgGraph_eq_maxDiamBound_iff_of_full_rank {n : ℕ} (hn : 2 ≤ n) [NeZero n]
    {D : Finset ℕ} (hD : D ⊆ n.properDivisors) {d p : Fin n.primeFactors.card → ℕ}
    (hd_img : Finset.univ.image d = D) (hp_mem : ∀ i, p i ∈ n.primeFactors)
    (hp_inj : Function.Injective p) (h_nondiv : ∀ i, ¬ p i ∣ d i)
    (h_div : ∀ i j, j ≠ i → p j ∣ d i) :
    (icgGraph n (D : Set ℕ)).diam = maxDiamBound n ↔
      FullRankExtremalCondI n d p ∨ FullRankExtremalCondII n d p := by
  constructor
  · intro heq
    by_contra hnor
    push Not at hnor
    exact (diam_lt_maxDiamBound_of_not_extremal hn hD hd_img hp_mem hp_inj h_nondiv h_div
      hnor.1 hnor.2).ne heq
  · rintro (hI | hII)
    · exact diam_eq_maxDiamBound_of_condI hn hD hd_img hp_mem hp_inj h_nondiv h_div hI
    · exact diam_eq_maxDiamBound_of_condII hn hD hd_img hp_mem hp_inj h_nondiv h_div hII

/-- Every integer `n ≥ 2` admits an explicit connected full-rank proper-divisor set
`D ⊆ n.properDivisors` of cardinality `n.primeFactors.card` in which each divisor has a private
prime factor and `(icgGraph n D).diam = maxDiamBound n`. -/
theorem exists_full_rank_diam_eq_maxDiamBound {n : ℕ} (hn : 2 ≤ n) [NeZero n] :
    ∃ D : Finset ℕ, D ⊆ n.properDivisors ∧ D.card = n.primeFactors.card ∧
      (icgGraph n (D : Set ℕ)).Connected ∧ (∀ x ∈ D, (privatePrimes n D x).Nonempty) ∧
      (icgGraph n (D : Set ℕ)).diam = maxDiamBound n := by
  classical
  let f : ℕ → ℕ := fun q ↦ n / q ^ padicValNat q n
  let D : Finset ℕ := n.primeFactors.image f
  have hf_dvd : ∀ q ∈ n.primeFactors, q ^ padicValNat q n ∣ n := fun q hq ↦ by
    have hqp := (Nat.mem_primeFactors.mp hq).1
    rw [hqp.pow_dvd_iff_le_factorization (by omega), ← padicValNat_eq_fac' hqp n]
  have hf_fac : ∀ q ∈ n.primeFactors, ∀ r : ℕ, r.Prime →
      padicValNat r (f q) = if r = q then 0 else padicValNat r n := fun q hq r hr ↦ by
    have hqp := (Nat.mem_primeFactors.mp hq).1
    rw [padicValNat_eq_fac' hr (f q), Nat.factorization_div (hf_dvd q hq), Finsupp.tsub_apply,
      hqp.factorization_pow, ← padicValNat_eq_fac' hr n]
    by_cases hrq : r = q
    · subst hrq; simp [Finsupp.single_eq_same]
    · simp [hrq]
  have hf_not_dvd : ∀ q ∈ n.primeFactors, ¬ q ∣ f q := fun q hq hdvd ↦ by
    have hqp := (Nat.mem_primeFactors.mp hq).1
    have hf0 : f q ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (by omega) (hf_dvd q hq))
      (Nat.pos_of_dvd_of_pos (hf_dvd q hq) (by omega))).ne'
    have hpos : 0 < padicValNat q (f q) := by
      rw [padicValNat_eq_fac' hqp (f q)]
      exact hqp.factorization_pos_of_dvd hf0 hdvd
    rw [hf_fac q hq q hqp] at hpos
    simp at hpos
  have hf_dvd_other : ∀ q₁ ∈ n.primeFactors, ∀ q₂ ∈ n.primeFactors, q₂ ≠ q₁ → q₂ ∣ f q₁ :=
    fun q₁ hq₁ q₂ hq₂ hne ↦ by
      have hq₂p := (Nat.mem_primeFactors.mp hq₂).1
      have hpos := padicValNat_pos_of_mem' hq₂
      have hfac : 0 < (f q₁).factorization q₂ := by
        rw [← padicValNat_eq_fac' hq₂p (f q₁), hf_fac q₁ hq₁ q₂ hq₂p]
        simp only [hne, ↓reduceIte]; omega
      exact Nat.dvd_of_factorization_pos hfac.ne'
  have hf_inj : Set.InjOn f (n.primeFactors : Set ℕ) := fun q₁ hq₁ q₂ hq₂ heq ↦ by
    by_contra hne
    exact hf_not_dvd q₂ hq₂ (heq ▸ hf_dvd_other q₁ hq₁ q₂ hq₂ (Ne.symm hne))
  have hD_sub : D ⊆ n.properDivisors := fun x hx ↦ by
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hx
    have hqp := (Nat.mem_primeFactors.mp hq).1
    have hα := padicValNat_pos_of_mem' hq
    have hgt1 : 1 < q ^ padicValNat q n := one_lt_pow₀ hqp.one_lt (by omega)
    exact Nat.mem_properDivisors.mpr ⟨Nat.div_dvd_of_dvd (hf_dvd q hq),
      Nat.div_lt_self (by omega) hgt1⟩
  let e : Fin n.primeFactors.card ≃ n.primeFactors := n.primeFactors.equivFin.symm
  let p : Fin n.primeFactors.card → ℕ := fun i ↦ (e i).1
  let d : Fin n.primeFactors.card → ℕ := fun i ↦ f (p i)
  have hp_mem : ∀ i, p i ∈ n.primeFactors := fun i ↦ (e i).2
  have hp_inj : Function.Injective p := Subtype.val_injective.comp e.injective
  have hd_img : Finset.univ.image d = D := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, d, p, D]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨(e i).1, (e i).2, hi⟩,
      fun ⟨q, hq, hfq⟩ ↦ ⟨e.symm ⟨q, hq⟩, by simp [hfq]⟩⟩
  have h_nondiv : ∀ i, ¬ p i ∣ d i := fun i ↦ hf_not_dvd (p i) (hp_mem i)
  have h_div : ∀ i j, j ≠ i → p j ∣ d i := fun i j hji ↦
    hf_dvd_other (p i) (hp_mem i) (p j) (hp_mem j) (hp_inj.ne hji)
  have hI : FullRankExtremalCondI n d p := (FullRankExtremalCondI_def n d p).mpr
    fun j hαj i hij ↦ by
      have hpj := (Nat.mem_primeFactors.mp (hp_mem j)).1
      rw [hf_fac (p i) (hp_mem i) (p j) hpj]
      simpa [hp_inj.ne hij.symm] using hαj
  refine ⟨D, hD_sub, Finset.card_image_of_injOn hf_inj,
    icgGraph_connected_of_full_rank_private hn hD_sub hd_img hp_mem hp_inj h_nondiv, ?_,
    diam_eq_maxDiamBound_of_condI hn hD_sub hd_img hp_mem hp_inj h_nondiv h_div hI⟩
  intro x hx
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hx
  refine ⟨q, mem_privatePrimes_iff.mpr ⟨hq, hf_not_dvd q hq, fun d' hd' hne ↦ ?_⟩⟩
  obtain ⟨q', hq', rfl⟩ := Finset.mem_image.mp hd'
  exact hf_dvd_other q' hq' q hq (fun heq ↦ hne (heq ▸ rfl))

/-! ### 3. Algebraic Prime-Exponent Matrix Evaluators for Concrete Examples -/

private lemma finsupp_sum_apply {ι : Type*} (s : Finset ι) (g : ι → ℕ →₀ ℕ) (a : ℕ) :
    (∑ i ∈ s, g i) a = ∑ i ∈ s, g i a := by
  classical
  exact Finset.induction_on s (by simp) fun i t hit _ ↦ by simp [Finset.sum_insert hit]

private lemma prime_dvd_finset_prod {ι : Type*} {q : ℕ} (hq : q.Prime) (s : Finset ι)
    (g : ι → ℕ) (hdvd : q ∣ ∏ i ∈ s, g i) : ∃ i ∈ s, q ∣ g i := by
  classical
  revert hdvd
  refine Finset.induction_on s (fun h1 ↦ (hq.not_dvd_one h1).elim) fun i t hit ih hd ↦ ?_
  rw [Finset.prod_insert hit] at hd
  rcases hq.dvd_mul.mp hd with hi | ht
  · exact ⟨i, Finset.mem_insert_self i t, hi⟩
  · obtain ⟨j, hjt, hj⟩ := ih ht
    exact ⟨j, Finset.mem_insert_of_mem hjt, hj⟩

private lemma padicValNat_prod_prime_pow {k m : ℕ} {p β : Fin k → ℕ}
    (hp_prime : ∀ j, (p j).Prime) (hp_inj : Function.Injective p)
    (hm : (∏ j : Fin k, p j ^ β j) = m) (j₀ : Fin k) :
    padicValNat (p j₀) m = β j₀ := by
  rw [← hm, padicValNat_eq_fac' (hp_prime j₀),
    Nat.factorization_prod fun j _ ↦ pow_ne_zero (β j) (hp_prime j).ne_zero,
    finsupp_sum_apply]
  have hterm : ∀ j : Fin k,
      (p j ^ β j).factorization (p j₀) = if j = j₀ then β j₀ else 0 := fun j ↦ by
    rw [(hp_prime j).factorization_pow]
    by_cases hjj : j = j₀
    · subst hjj; simp [Finsupp.single_eq_same]
    · rw [Finsupp.single_apply, ite_eq_right_iff.mpr (fun h ↦ (hp_inj.ne hjj h).elim),
        ite_eq_right_iff.mpr (fun h ↦ (hjj h).elim)]
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j]
  simp

private lemma image_eq_primeFactors_of_prod {k n : ℕ} {p α : Fin k → ℕ}
    (hp_prime : ∀ j, (p j).Prime) (_hp_inj : Function.Injective p) (hα_pos : ∀ j, 1 ≤ α j)
    (hn : (∏ j : Fin k, p j ^ α j) = n) :
    Finset.univ.image p = n.primeFactors := by
  have hn0 : n ≠ 0 := hn ▸ Finset.prod_ne_zero_iff.mpr fun j _ ↦
    pow_ne_zero (α j) (hp_prime j).ne_zero
  ext q
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Nat.mem_primeFactors]
  constructor
  · rintro ⟨j, rfl⟩
    refine ⟨hp_prime j, ?_, hn0⟩
    rw [← hn]
    exact (dvd_pow_self (p j) (by have := hα_pos j; omega)).trans
      (Finset.dvd_prod_of_mem _ (Finset.mem_univ j))
  · rintro ⟨hq_prime, hq_dvd, _⟩
    rw [← hn] at hq_dvd
    obtain ⟨j, _, hqj⟩ := prime_dvd_finset_prod hq_prime Finset.univ _ hq_dvd
    exact ⟨j, ((Nat.prime_dvd_prime_iff_eq hq_prime (hp_prime j)).mp
      (hq_prime.dvd_of_dvd_pow hqj)).symm⟩

private lemma maxDiamBound_of_prod {k n : ℕ} {p α : Fin k → ℕ}
    (hp_prime : ∀ j, (p j).Prime) (hp_inj : Function.Injective p) (hα_pos : ∀ j, 1 ≤ α j)
    (hn : (∏ j : Fin k, p j ^ α j) = n) :
    maxDiamBound n = ∑ j : Fin k, if α j = 1 then 1 else 2 := by
  rw [maxDiamBound_eq_sum_primeFactors, ← image_eq_primeFactors_of_prod hp_prime hp_inj hα_pos hn,
    Finset.sum_image (fun _ _ _ _ heq ↦ hp_inj heq)]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [padicValNat_prod_prime_pow hp_prime hp_inj hn j]

private lemma exp_matrix_private_props {k n : ℕ} {p α d : Fin k → ℕ} {β : Fin k → Fin k → ℕ}
    {D : Finset ℕ} (hp_prime : ∀ j, (p j).Prime) (hp_inj : Function.Injective p)
    (hα_pos : ∀ j, 1 ≤ α j) (hn : (∏ j, p j ^ α j) = n)
    (hd_prod : ∀ i, (∏ j, p j ^ β i j) = d i) (hβ_le : ∀ i j, β i j ≤ α j)
    (hβ_diag : ∀ i, β i i = 0) (hβ_off : ∀ i j, j ≠ i → 1 ≤ β i j)
    (hd_img : Finset.univ.image d = D) :
    D ⊆ n.properDivisors ∧ Function.Injective d ∧ (∀ i, ¬ p i ∣ d i) ∧
      (∀ i j, j ≠ i → p j ∣ d i) := by
  have hn_pos : 0 < n := Nat.pos_of_ne_zero (hn ▸ Finset.prod_ne_zero_iff.mpr fun j _ ↦
    pow_ne_zero (α j) (hp_prime j).ne_zero)
  have hv_n : ∀ j, padicValNat (p j) n = α j := padicValNat_prod_prime_pow hp_prime hp_inj hn
  have hv_d : ∀ i j, padicValNat (p j) (d i) = β i j := fun i ↦
    padicValNat_prod_prime_pow hp_prime hp_inj (hd_prod i)
  have h_nondiv : ∀ i, ¬ p i ∣ d i := fun i hdvd ↦ by
    have hd0 : d i ≠ 0 := hd_prod i ▸ Finset.prod_ne_zero_iff.mpr fun j _ ↦
      pow_ne_zero (β i j) (hp_prime j).ne_zero
    have hpos := (hp_prime i).factorization_pos_of_dvd hd0 hdvd
    rw [← padicValNat_eq_fac' (hp_prime i), hv_d i i, hβ_diag i] at hpos
    omega
  have h_div : ∀ i j, j ≠ i → p j ∣ d i := fun i j hji ↦ by
    rw [← hd_prod i]
    exact (dvd_pow_self (p j) (by have := hβ_off i j hji; omega)).trans
      (Finset.dvd_prod_of_mem _ (Finset.mem_univ j))
  have hD_sub : D ⊆ n.properDivisors := fun x hx ↦ by
    rw [← hd_img, Finset.mem_image] at hx
    obtain ⟨i, _, rfl⟩ := hx
    have hdvd : d i ∣ n := by
      rw [← hd_prod i, ← hn]
      exact Finset.prod_dvd_prod_of_dvd _ _ fun j _ ↦ pow_dvd_pow (p j) (hβ_le i j)
    refine Nat.mem_properDivisors.mpr ⟨hdvd, lt_of_le_of_ne (Nat.le_of_dvd hn_pos hdvd)
      fun heq ↦ ?_⟩
    have h01 := hv_d i i
    rw [heq, hv_n i, hβ_diag i] at h01
    have := hα_pos i; omega
  exact ⟨hD_sub, injective_of_private_primes h_nondiv h_div, h_nondiv, h_div⟩

private lemma setup_exp_matrix_example {k n : ℕ} {p α d : Fin k → ℕ} {β : Fin k → Fin k → ℕ}
    {D : Finset ℕ} (hp_p : ∀ j, (p j).Prime) (hp_inj : Function.Injective p)
    (hα_pos : ∀ j, 1 ≤ α j) (hn : (∏ j, p j ^ α j) = n)
    (hd_prod : ∀ i, (∏ j, p j ^ β i j) = d i) (hβ_le : ∀ i j, β i j ≤ α j)
    (hβ_diag : ∀ i, β i i = 0) (hβ_off : ∀ i j, j ≠ i → 1 ≤ β i j)
    (hd_img : Finset.univ.image d = D) :
    D ⊆ n.properDivisors ∧ Function.Injective d ∧ (∀ i, ¬ p i ∣ d i) ∧
      (∀ i j, j ≠ i → p j ∣ d i) ∧ Finset.univ.image p = n.primeFactors ∧
      (∀ j, padicValNat (p j) n = α j) ∧ (∀ i j, padicValNat (p j) (d i) = β i j) ∧
      maxDiamBound n = ∑ j : Fin k, (if α j = 1 then 1 else 2) := by
  obtain ⟨hD, hd_inj, h_ndiv, h_div⟩ := exp_matrix_private_props hp_p hp_inj hα_pos hn hd_prod
    hβ_le hβ_diag hβ_off hd_img
  refine ⟨hD, hd_inj, h_ndiv, h_div, image_eq_primeFactors_of_prod hp_p hp_inj hα_pos hn,
    padicValNat_prod_prime_pow hp_p hp_inj hn,
    fun i ↦ padicValNat_prod_prime_pow hp_p hp_inj (hd_prod i),
    maxDiamBound_of_prod hp_p hp_inj hα_pos hn⟩

private lemma reindex_full_rank {k n : ℕ} {D : Finset ℕ} {d p : Fin k → ℕ}
    (hd_img : Finset.univ.image d = D) (hp_img : Finset.univ.image p = n.primeFactors)
    (hp_inj : Function.Injective p) :
    ∃ e : Fin n.primeFactors.card ≃ Fin k,
      Finset.univ.image (d ∘ e) = D ∧
      (∀ i, (p ∘ e) i ∈ n.primeFactors) ∧
      Function.Injective (p ∘ e) := by
  have hcard : n.primeFactors.card = k := by
    rw [← hp_img, Finset.card_image_of_injective _ hp_inj, Finset.card_fin]
  let e : Fin n.primeFactors.card ≃ Fin k := finCongr hcard
  have hp_sub : Finset.univ.image p ⊆ n.primeFactors := hp_img.subset
  refine ⟨e, ?_, fun i ↦ hp_sub (Finset.mem_image_of_mem p (Finset.mem_univ (e i))),
    hp_inj.comp e.injective⟩
  rw [← hd_img]
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨e i, hi⟩, fun ⟨j, hj⟩ ↦ ⟨e.symm j, by simp [hj]⟩⟩

private lemma diam_eq_of_condI_fin {k n : ℕ} (hn : 2 ≤ n) [NeZero n] {D : Finset ℕ}
    (hD : D ⊆ n.properDivisors) {d p : Fin k → ℕ} (hd_img : Finset.univ.image d = D)
    (hp_img : Finset.univ.image p = n.primeFactors) (hp_inj : Function.Injective p)
    (h_nondiv : ∀ i, ¬ p i ∣ d i) (h_div : ∀ i j, j ≠ i → p j ∣ d i)
    (hI : FullRankExtremalCondI n d p) :
    (icgGraph n (D : Set ℕ)).diam = maxDiamBound n := by
  obtain ⟨e, hd', hp_mem', hp_inj'⟩ := reindex_full_rank hd_img hp_img hp_inj
  refine diam_eq_maxDiamBound_of_condI hn hD hd' hp_mem' hp_inj' (fun i ↦ h_nondiv (e i))
    (fun i j hji ↦ h_div (e i) (e j) (e.injective.ne hji)) ?_
  rw [FullRankExtremalCondI_def] at hI ⊢
  exact fun j hαj i hij ↦ hI (e j) hαj (e i) (e.injective.ne hij)

private lemma diam_eq_of_condII_fin {k n : ℕ} (hn : 2 ≤ n) [NeZero n] {D : Finset ℕ}
    (hD : D ⊆ n.properDivisors) {d p : Fin k → ℕ} (hd_img : Finset.univ.image d = D)
    (hp_img : Finset.univ.image p = n.primeFactors) (hp_inj : Function.Injective p)
    (h_nondiv : ∀ i, ¬ p i ∣ d i) (h_div : ∀ i j, j ≠ i → p j ∣ d i)
    (hII : FullRankExtremalCondII n d p) :
    (icgGraph n (D : Set ℕ)).diam = maxDiamBound n := by
  obtain ⟨e, hd', hp_mem', hp_inj'⟩ := reindex_full_rank hd_img hp_img hp_inj
  refine diam_eq_maxDiamBound_of_condII hn hD hd' hp_mem' hp_inj' (fun i ↦ h_nondiv (e i))
    (fun i j hji ↦ h_div (e i) (e j) (e.injective.ne hji)) ?_
  rw [FullRankExtremalCondII_def] at hII ⊢
  obtain ⟨hmod4, i₁, j, hpi₁, hji₁, hαj, hval1, hj_other, hm_other⟩ := hII
  refine ⟨hmod4, e.symm i₁, e.symm j, by simp [hpi₁], e.symm.injective.ne hji₁,
    by simpa using hαj, by simpa using hval1, ?_, ?_⟩
  · intro i hi₁ hij
    simpa using hj_other (e i) (fun h ↦ hi₁ (e.injective (by simpa using h)))
      (fun h ↦ hij (e.injective (by simpa using h)))
  · intro m hmj hαm i him
    exact hm_other (e m) (fun h ↦ hmj (e.injective (by simpa using h))) hαm (e i)
      (e.injective.ne him)

private lemma diam_lt_of_not_extremal_fin {k n : ℕ} (hn : 2 ≤ n) [NeZero n] {D : Finset ℕ}
    (hD : D ⊆ n.properDivisors) {d p : Fin k → ℕ} (hd_img : Finset.univ.image d = D)
    (hp_img : Finset.univ.image p = n.primeFactors) (hp_inj : Function.Injective p)
    (h_nondiv : ∀ i, ¬ p i ∣ d i) (h_div : ∀ i j, j ≠ i → p j ∣ d i)
    (hnotI : ¬ FullRankExtremalCondI n d p) (hnotII : ¬ FullRankExtremalCondII n d p) :
    (icgGraph n (D : Set ℕ)).diam < maxDiamBound n := by
  obtain ⟨e, hd', hp_mem', hp_inj'⟩ := reindex_full_rank hd_img hp_img hp_inj
  refine diam_lt_maxDiamBound_of_not_extremal hn hD hd' hp_mem' hp_inj'
    (fun i ↦ h_nondiv (e i)) (fun i j hji ↦ h_div (e i) (e j) (e.injective.ne hji)) ?_ ?_
  · intro hI'
    apply hnotI; rw [FullRankExtremalCondI_def] at hI' ⊢
    exact fun j hαj i hij ↦ by
      simpa using hI' (e.symm j) (by simpa using hαj) (e.symm i) (e.symm.injective.ne hij)
  · intro hII'
    apply hnotII; rw [FullRankExtremalCondII_def] at hII' ⊢
    obtain ⟨hmod4, i₁, j, hpi₁, hji₁, hαj, hval1, hj_other, hm_other⟩ := hII'
    refine ⟨hmod4, e i₁, e j, hpi₁, e.injective.ne hji₁, hαj, hval1, ?_, ?_⟩
    · intro i hi₁ hij
      simpa using hj_other (e.symm i) (fun h ↦ hi₁ (by simpa using congrArg e h))
        (fun h ↦ hij (by simpa using congrArg e h))
    · intro m hmj hαm i him
      simpa using hm_other (e.symm m) (fun h ↦ hmj (by simpa using congrArg e h))
        (by simpa using hαm) (e.symm i) (e.symm.injective.ne him)

private lemma connected_of_fin {k n : ℕ} (hn : 2 ≤ n) [NeZero n] {D : Finset ℕ}
    (hD : D ⊆ n.properDivisors) {d p : Fin k → ℕ} (hd_img : Finset.univ.image d = D)
    (hp_img : Finset.univ.image p = n.primeFactors) (hp_inj : Function.Injective p)
    (h_nondiv : ∀ i, ¬ p i ∣ d i) :
    (icgGraph n (D : Set ℕ)).Connected := by
  obtain ⟨e, hd', hp_mem', hp_inj'⟩ := reindex_full_rank hd_img hp_img hp_inj
  exact icgGraph_connected_of_full_rank_private hn hD hd' hp_mem' hp_inj' (fun i ↦ h_nondiv (e i))

/-! ### 4. Precision Counterexamples for the Second Extremal Condition -/

/-- At `n = 18` and `D = {3, 2}`, the integral circulant graph attains maximal full-rank diameter
`maxDiamBound 18 = 3` even though `padicValNat 3 2 = 0`, confirming that the valuation bound
`1 < padicValNat (p j) (d i)` in `FullRankExtremalCondII` applies only to indices `i` distinct
from both `i₁` and `j`. -/
theorem counterexample_thm32_ii_eighteen :
    (icgGraph 18 ({3, 2} : Set ℕ)).diam = maxDiamBound 18 ∧
      maxDiamBound 18 = 3 ∧ padicValNat 3 3 = 1 ∧ padicValNat 3 2 = 0 := by
  let p : Fin 2 → ℕ := ![2, 3]
  let α : Fin 2 → ℕ := ![1, 2]
  let d : Fin 2 → ℕ := ![3, 2]
  let β : Fin 2 → Fin 2 → ℕ := ![![0, 1], ![1, 0]]
  have hp_p : ∀ j, (p j).Prime := by decide
  have hp_inj : Function.Injective p := by decide
  have hα_pos : ∀ j, 1 ≤ α j := by decide
  have hn : (∏ j, p j ^ α j) = 18 := by simp [Fin.prod_univ_two, p, α]
  have hd_prod : ∀ i, (∏ j, p j ^ β i j) = d i := fun i ↦ by
    fin_cases i <;> simp [Fin.prod_univ_two, p, β, d]
  have hd_img : Finset.univ.image d = ({3, 2} : Finset ℕ) := by
    ext x; simp [Fin.exists_fin_two, d]; omega
  obtain ⟨hD, _, h_ndiv, h_div, hp_img, hv_n, hv_d, hmax_sum⟩ := setup_exp_matrix_example hp_p
    hp_inj hα_pos hn hd_prod (by decide) (by decide) (by decide) hd_img
  have hII : FullRankExtremalCondII 18 d p := (FullRankExtremalCondII_def 18 d p).mpr
    ⟨by norm_num, 0, 1, rfl, by decide, by simp [hv_n 1, α],
      hv_d 0 1,
      fun i hi0 hi1 ↦ by fin_cases i <;> contradiction,
      fun m hm1 hgt ↦ by
        rw [hv_n m] at hgt
        fin_cases m
        · simp [α] at hgt
        · exact (hm1 rfl).elim⟩
  have hdiam := diam_eq_of_condII_fin (by norm_num) hD hd_img hp_img hp_inj h_ndiv h_div hII
  have hmax : maxDiamBound 18 = 3 := by rw [hmax_sum]; decide
  exact ⟨by simpa using hdiam, hmax, hv_d 0 1, hv_d 1 1⟩

/-- At `n = 90` and `D = {15, 10, 18}`, the integral circulant graph attains maximal full-rank
diameter `maxDiamBound 90 = 4` even though both `padicValNat 3 15 = 1` (`1 < padicValNat 3 90`) and
`padicValNat 5 15 = 1` (`padicValNat 5 90 = 1`), confirming that uniqueness of the prime dividing
`d i₁` to the exact first power in `FullRankExtremalCondII` restricts to prime factors with
multiplicity greater than `1` in `n`. -/
theorem counterexample_thm32_ii_ninety :
    (icgGraph 90 ({15, 10, 18} : Set ℕ)).diam = maxDiamBound 90 ∧
      maxDiamBound 90 = 4 ∧ 1 < padicValNat 3 90 ∧ padicValNat 3 15 = 1 ∧
      padicValNat 5 90 = 1 ∧ padicValNat 5 15 = 1 := by
  let p : Fin 3 → ℕ := ![2, 3, 5]
  let α : Fin 3 → ℕ := ![1, 2, 1]
  let d : Fin 3 → ℕ := ![15, 10, 18]
  let β : Fin 3 → Fin 3 → ℕ := ![![0, 1, 1], ![1, 0, 1], ![1, 2, 0]]
  have hp_p : ∀ j, (p j).Prime := by decide
  have hp_inj : Function.Injective p := by decide
  have hα_pos : ∀ j, 1 ≤ α j := by decide
  have hn : (∏ j, p j ^ α j) = 90 := by simp [Fin.prod_univ_three, p, α]
  have hd_prod : ∀ i, (∏ j, p j ^ β i j) = d i := fun i ↦ by
    fin_cases i <;> simp [Fin.prod_univ_three, p, β, d]
  have hd_img : Finset.univ.image d = ({15, 10, 18} : Finset ℕ) := by
    ext x; simp [Fin.exists_fin_succ, d]; omega
  obtain ⟨hD, _, h_ndiv, h_div, hp_img, hv_n, hv_d, hmax_sum⟩ := setup_exp_matrix_example hp_p
    hp_inj hα_pos hn hd_prod (by decide) (by decide) (by decide) hd_img
  have hv3_90 : padicValNat 3 90 = 2 := hv_n 1
  have hv5_90 : padicValNat 5 90 = 1 := hv_n 2
  have hII : FullRankExtremalCondII 90 d p := (FullRankExtremalCondII_def 90 d p).mpr
    ⟨by norm_num, 0, 1, rfl, by decide, by simp [hv_n 1, α],
      hv_d 0 1,
      fun i hi0 hi1 ↦ by
        fin_cases i
        · exact (hi0 rfl).elim
        · exact (hi1 rfl).elim
        · simp [hv_d 2 1, β],
      fun m hm1 hgt ↦ by
        rw [hv_n m] at hgt
        fin_cases m
        · simp [α] at hgt
        · exact (hm1 rfl).elim
        · simp [α] at hgt⟩
  have hdiam := diam_eq_of_condII_fin (by norm_num) hD hd_img hp_img hp_inj h_ndiv h_div hII
  have hmax : maxDiamBound 90 = 4 := by rw [hmax_sum]; decide
  exact ⟨by simpa using hdiam, hmax, by omega, hv_d 0 1, hv5_90, hv_d 0 2⟩

/-! ### 5. Section 3 Worked Examples (`(i)`–`(v)`) -/

/-- For `n = 540 = 2^2 * 3^3 * 5` and `D = {45, 20, 108}`, the integral circulant graph satisfies
`maxDiamBound 540 = 5`, `(icgGraph 540 D).diam = 5`, `(icgGraph 540 D).dist 0 354 = 5`, and every
unit residue `l : ZMod 540` (`Nat.Coprime l.val 540`) has distance `3` from `0`. -/
theorem diam_icgGraph_example_i :
    (icgGraph 540 ({45, 20, 108} : Set ℕ)).diam = 5 ∧
      maxDiamBound 540 = 5 ∧
      (icgGraph 540 ({45, 20, 108} : Set ℕ)).dist 0 354 = 5 ∧
      ∀ l : ZMod 540, Nat.Coprime l.val 540 →
        (icgGraph 540 ({45, 20, 108} : Set ℕ)).dist 0 l = 3 := by
  let p : Fin 3 → ℕ := ![2, 3, 5]
  let α : Fin 3 → ℕ := ![2, 3, 1]
  let d : Fin 3 → ℕ := ![45, 20, 108]
  let β : Fin 3 → Fin 3 → ℕ := ![![0, 2, 1], ![2, 0, 1], ![2, 3, 0]]
  let D : Finset ℕ := {45, 20, 108}
  have hp_p : ∀ j, (p j).Prime := by decide
  have hp_inj : Function.Injective p := by decide
  have hα_pos : ∀ j, 1 ≤ α j := by decide
  have hn : (∏ j, p j ^ α j) = 540 := by simp [Fin.prod_univ_three, p, α]
  have hd_prod : ∀ i, (∏ j, p j ^ β i j) = d i := fun i ↦ by
    fin_cases i <;> simp [Fin.prod_univ_three, p, β, d]
  have hd_img : Finset.univ.image d = D := by ext x; simp [Fin.exists_fin_succ, d, D]; omega
  obtain ⟨hD, hd_inj, h_ndiv, h_div, hp_img, hv_n, hv_d, hmax_sum⟩ :=
    setup_exp_matrix_example hp_p hp_inj hα_pos hn hd_prod
      (by decide) (by decide) (by decide) hd_img
  have hconn := connected_of_fin (by norm_num) hD hd_img hp_img hp_inj h_ndiv
  have hmax : maxDiamBound 540 = 5 := by rw [hmax_sum]; decide
  have hI : FullRankExtremalCondI 540 d p := (FullRankExtremalCondI_def 540 d p).mpr
    fun j hαj i hij ↦ by
      rw [hv_d i j]; rw [hv_n j] at hαj
      fin_cases j <;> fin_cases i <;> simp [α, β] at hαj hij ⊢
  have hdiam : (icgGraph 540 (D : Set ℕ)).diam = 5 := by
    rw [diam_eq_of_condI_fin (by norm_num) hD hd_img hp_img hp_inj h_ndiv h_div hI, hmax]
  have hdiv_sq0 : ∀ i : Fin 3, i ≠ 0 → p 0 ^ 2 ∣ d i := by dsimp only [p, d]; decide
  have hdiv_sq1 : ∀ i : Fin 3, i ≠ 1 → p 1 ^ 2 ∣ d i := by dsimp only [p, d]; decide
  have hdist354 : (icgGraph 540 (D : Set ℕ)).dist 0 354 = 5 := by
    refine le_antisymm ((dist_le_diam (connected_iff_ediam_ne_top.mp hconn)).trans hdiam.le) ?_
    refine le_dist_zero_of_forall_lt_int_steps hconn (l := ((354 : ℤ) : ZMod 540)) ?_
    intro m hm x hgcd hsum
    have hmod := dvd_sum_sub_of_zmod_eq hsum
    have hc0 := two_le_card_stepFiber_of_sq_dvd hd_img hd_inj hgcd hmod 0
      (by dsimp only [p]; decide) (h_ndiv 0) hdiv_sq0
      (by dsimp only [p]; decide) (by dsimp only [p]; decide)
    have hc1 := two_le_card_stepFiber_of_sq_dvd hd_img hd_inj hgcd hmod 1
      (by dsimp only [p]; decide) (h_ndiv 1) hdiv_sq1
      (by dsimp only [p]; decide) (by dsimp only [p]; decide)
    have hc2 := one_le_card_stepFiber hd_img hd_inj hgcd hmod 2
      (by dsimp only [p]; decide) (fun i hi ↦ h_div i 2 hi.symm) (by dsimp only [p]; decide)
    have hcard := sum_card_stepFiber hd_img hd_inj hgcd
    rw [Fin.sum_univ_three] at hcard; omega
  have hcop_dist : ∀ l : ZMod 540, Nat.Coprime l.val 540 →
      (icgGraph 540 (D : Set ℕ)).dist 0 l = 3 := fun l hcop ↦ by
    set L : ℤ := (l.val : ℤ)
    have hnd : ∀ j : Fin 3, ¬ (p j : ℤ) ∣ L := fun j hj ↦ by
      have hp_dvd : p j ∣ 540 := by fin_cases j <;> decide
      have hg : p j ∣ Nat.gcd l.val 540 := Nat.dvd_gcd (Int.ofNat_dvd.mp hj) hp_dvd
      rw [hcop.gcd_eq_one] at hg
      exact (hp_p j).not_dvd_one hg
    refine le_antisymm ?_ ?_
    · let steps : Fin 3 → ℤ := ![45 * L, 20 * (14 * L), 108 * (2 * L)]
      have hnD : 540 ∉ (D : Set ℕ) := by simp [D]
      have hsum : (∑ i, (steps i : ZMod 540)) = l := by
        rw [Fin.sum_univ_three]
        have hid : (45 * L + 20 * (14 * L) + 108 * (2 * L) : ℤ) = 540 * L + L := by ring
        have h540 : ((540 : ℤ) : ZMod 540) = 0 := by decide
        have hcast : ((45 * L : ℤ) : ZMod 540) + ((20 * (14 * L) : ℤ) : ZMod 540) +
            ((108 * (2 * L) : ℤ) : ZMod 540) = (L : ZMod 540) := by
          rw [← Int.cast_add, ← Int.cast_add, hid, Int.cast_add, Int.cast_mul, h540, zero_mul,
            zero_add]
        simpa [steps, L] using hcast
      have hgcd_steps : ∀ i, Int.gcd (steps i) 540 ∈ (D : Set ℕ) := fun i ↦ by
        fin_cases i
        · have hg : Int.gcd (((45 : ℕ) : ℤ) * L) (540 : ℕ) = 45 := by
            rw [int_gcd_mul_eq_iff_gcd_div_eq_one (by norm_num) (by norm_num)]
            change Nat.gcd (l.val : ℤ).natAbs (540 / 45) = 1
            rw [Int.natAbs_natCast, (by norm_num : 540 / 45 = 12)]
            exact (hcop.coprime_dvd_right (by norm_num : 12 ∣ 540)).gcd_eq_one
          have hmem : (45 : ℕ) ∈ (D : Set ℕ) := by simp [D]
          simpa [steps] using hg.symm ▸ hmem
        · have hg : Int.gcd (((20 : ℕ) : ℤ) * ((14 * l.val : ℕ) : ℤ)) (540 : ℕ) = 20 := by
            rw [int_gcd_mul_eq_iff_gcd_div_eq_one (by norm_num) (by norm_num)]
            change Nat.gcd ((14 * l.val : ℕ) : ℤ).natAbs (540 / 20) = 1
            rw [Int.natAbs_natCast, (by norm_num : 540 / 20 = 27)]
            have h14 : Nat.Coprime 14 27 := by decide
            exact (h14.mul_left
              (hcop.coprime_dvd_right (by norm_num : 27 ∣ 540))).gcd_eq_one
          have hmul : (20 : ℤ) * (14 * L) = ((20 : ℕ) : ℤ) * ((14 * l.val : ℕ) : ℤ) := by
            simp [L]
          have hmem : (20 : ℕ) ∈ (D : Set ℕ) := by simp [D]
          simpa [steps, hmul] using hg.symm ▸ hmem
        · have hg : Int.gcd (((108 : ℕ) : ℤ) * ((2 * l.val : ℕ) : ℤ)) (540 : ℕ) = 108 := by
            rw [int_gcd_mul_eq_iff_gcd_div_eq_one (by norm_num) (by norm_num)]
            change Nat.gcd ((2 * l.val : ℕ) : ℤ).natAbs (540 / 108) = 1
            rw [Int.natAbs_natCast, (by norm_num : 540 / 108 = 5)]
            have h25 : Nat.Coprime 2 5 := by decide
            exact (h25.mul_left
              (hcop.coprime_dvd_right (by norm_num : 5 ∣ 540))).gcd_eq_one
          have hmul : (108 : ℤ) * (2 * L) = ((108 : ℕ) : ℤ) * ((2 * l.val : ℕ) : ℤ) := by
            simp [L]
          have hmem : (108 : ℕ) ∈ (D : Set ℕ) := by simp [D]
          simpa [steps, hmul] using hg.symm ▸ hmem
      exact (reachable_and_dist_zero_le_of_int_steps hnD steps hsum hgcd_steps).2
    · have hl_eq : l = (L : ZMod 540) := by simp [L]
      rw [hl_eq]
      refine le_dist_zero_of_forall_lt_int_steps hconn (l := (L : ZMod 540)) ?_
      intro m hm x hgcd hsum
      have hmod := dvd_sum_sub_of_zmod_eq hsum
      have hp540 : ∀ j : Fin 3, p j ∣ 540 := by dsimp only [p]; decide
      have hc : ∀ j : Fin 3, 1 ≤ (stepFiber 540 x (d j)).card := fun j ↦
        one_le_card_stepFiber hd_img hd_inj hgcd hmod j
          (hp540 j) (fun i hi ↦ h_div i j hi.symm) (hnd j)
      have hcard := sum_card_stepFiber hd_img hd_inj hgcd
      have h0 := hc 0; have h1 := hc 1; have h2 := hc 2
      rw [Fin.sum_univ_three] at hcard; omega
  exact ⟨by simpa [D] using hdiam, hmax, by simpa [D] using hdist354,
    fun l hcop ↦ by simpa [D] using hcop_dist l hcop⟩

/-- For `n = 6750 = 2 * 3^3 * 5^3` and `D = {75, 250, 18}`, the integral circulant graph satisfies
`maxDiamBound 6750 = 5` and attains `(icgGraph 6750 D).diam = 5` via the second extremal
condition. -/
theorem diam_icgGraph_example_ii :
    (icgGraph 6750 ({75, 250, 18} : Set ℕ)).diam = 5 ∧ maxDiamBound 6750 = 5 := by
  let p : Fin 3 → ℕ := ![2, 3, 5]
  let α : Fin 3 → ℕ := ![1, 3, 3]
  let d : Fin 3 → ℕ := ![75, 250, 18]
  let β : Fin 3 → Fin 3 → ℕ := ![![0, 1, 2], ![1, 0, 3], ![1, 2, 0]]
  have hp_p : ∀ j, (p j).Prime := by decide
  have hp_inj : Function.Injective p := by decide
  have hα_pos : ∀ j, 1 ≤ α j := by decide
  have hn : (∏ j, p j ^ α j) = 6750 := by simp [Fin.prod_univ_three, p, α]
  have hd_prod : ∀ i, (∏ j, p j ^ β i j) = d i := fun i ↦ by
    fin_cases i <;> simp [Fin.prod_univ_three, p, β, d]
  have hd_img : Finset.univ.image d = ({75, 250, 18} : Finset ℕ) := by
    ext x; simp [Fin.exists_fin_succ, d]; omega
  obtain ⟨hD, _, h_ndiv, h_div, hp_img, hv_n, hv_d, hmax_sum⟩ := setup_exp_matrix_example hp_p
    hp_inj hα_pos hn hd_prod (by decide) (by decide) (by decide) hd_img
  have hmax : maxDiamBound 6750 = 5 := by rw [hmax_sum]; decide
  have hII : FullRankExtremalCondII 6750 d p := (FullRankExtremalCondII_def 6750 d p).mpr
    ⟨by norm_num, 0, 1, rfl, by decide, by simp [hv_n 1, α],
      hv_d 0 1,
      fun i hi0 hi1 ↦ by
        rw [hv_d i 1]; fin_cases i <;> simp [β] at hi0 hi1 ⊢,
      fun m hm1 hgt i him ↦ by
        rw [hv_d i m]; rw [hv_n m] at hgt
        fin_cases m <;> fin_cases i <;> simp [α, β] at hm1 hgt him ⊢⟩
  have hdiam := diam_eq_of_condII_fin (by norm_num) hD hd_img hp_img hp_inj h_ndiv h_div hII
  exact ⟨by simpa [hmax] using hdiam, hmax⟩

private lemma setup_four_prime_example {n : ℕ} (p α d : Fin 4 → ℕ) (β : Fin 4 → Fin 4 → ℕ)
    (D : Finset ℕ) (hp_p : ∀ j, (p j).Prime) (hp_inj : Function.Injective p)
    (hα_pos : ∀ j, 1 ≤ α j) (hn : (∏ j, p j ^ α j) = n)
    (hd_prod : ∀ i, (∏ j, p j ^ β i j) = d i) (hβ_le : ∀ i j, β i j ≤ α j)
    (hβ_diag : ∀ i, β i i = 0) (hβ_off : ∀ i j, j ≠ i → 1 ≤ β i j)
    (hd_img : Finset.univ.image d = D) :
    (D ⊆ n.properDivisors ∧ Function.Injective d ∧ (∀ i, ¬ p i ∣ d i) ∧
      (∀ i j, j ≠ i → p j ∣ d i) ∧ Finset.univ.image p = n.primeFactors ∧
      (∀ j, padicValNat (p j) n = α j) ∧ (∀ i j, padicValNat (p j) (d i) = β i j) ∧
      maxDiamBound n = ∑ j : Fin 4, (if α j = 1 then 1 else 2)) ∧
    (2 ≤ n → [NeZero n] → (icgGraph n (D : Set ℕ)).Connected) := by
  have hsetup := setup_exp_matrix_example hp_p hp_inj hα_pos hn hd_prod hβ_le hβ_diag hβ_off
    hd_img
  refine ⟨hsetup, fun hn2 _ ↦ ?_⟩
  exact connected_of_fin hn2 hsetup.1 hd_img hsetup.2.2.2.2.1 hp_inj hsetup.2.2.1

/-- For `n = 1260 = 2^2 * 3^2 * 5 * 7` and `D = {105, 140, 252, 180}`, `maxDiamBound 1260 = 6`
while `(icgGraph 1260 D).diam = 5`, since `4 ∣ 1260` violates the second extremal condition and
`padicValNat 3 105 = 1` violates the first. -/
theorem diam_icgGraph_example_iii :
    (icgGraph 1260 ({105, 140, 252, 180} : Set ℕ)).diam = 5 ∧ maxDiamBound 1260 = 6 := by
  let p : Fin 4 → ℕ := ![2, 3, 5, 7]
  let α : Fin 4 → ℕ := ![2, 2, 1, 1]
  let d : Fin 4 → ℕ := ![105, 140, 252, 180]
  let β : Fin 4 → Fin 4 → ℕ := ![![0, 1, 1, 1], ![2, 0, 1, 1], ![2, 2, 0, 1], ![2, 2, 1, 0]]
  let D : Finset ℕ := {105, 140, 252, 180}
  have hd_prod : ∀ i, (∏ j, p j ^ β i j) = d i := fun i ↦ by
    fin_cases i <;> simp [Fin.prod_univ_four, p, β, d]
  have hd_img : Finset.univ.image d = D := by ext x; simp [Fin.exists_fin_succ, d, D]; omega
  obtain ⟨⟨hD, hd_inj, h_ndiv, h_div, hp_img, hv_n, hv_d, hmax_sum⟩, hconn_fn⟩ :=
    setup_four_prime_example (n := 1260) p α d β D (by decide) (by decide) (by decide)
      (by simp [Fin.prod_univ_four, p, α]) hd_prod (by decide) (by decide) (by decide) hd_img
  have hconn := hconn_fn (by norm_num)
  have hmax : maxDiamBound 1260 = 6 := by rw [hmax_sum]; decide
  have hnotI : ¬ FullRankExtremalCondI 1260 d p := fun hI ↦ by
    have h := (FullRankExtremalCondI_def 1260 d p).mp hI 1
      (by simp [hv_n 1, α]) 0 (by decide)
    rw [hv_d 0 1] at h; simp [β] at h
  have hnotII : ¬ FullRankExtremalCondII 1260 d p := fun hII ↦ by
    obtain ⟨h4, _⟩ := (FullRankExtremalCondII_def 1260 d p).mp hII; omega
  have hlt : (icgGraph 1260 (D : Set ℕ)).diam < 6 := by
    rw [← hmax]
    exact diam_lt_of_not_extremal_fin (by norm_num) hD hd_img hp_img (by decide) h_ndiv h_div
      hnotI hnotII
  have hge : 5 ≤ (icgGraph 1260 (D : Set ℕ)).diam := by
    refine (le_dist_zero_of_forall_lt_int_steps hconn (l := ((46 : ℤ) : ZMod 1260)) ?_).trans
      (dist_le_diam (connected_iff_ediam_ne_top.mp hconn))
    intro m hm x hgcd hsum
    have hmod := dvd_sum_sub_of_zmod_eq hsum
    have hc0 := two_le_card_stepFiber_of_sq_dvd hd_img hd_inj hgcd hmod 0
      (by dsimp only [p]; decide) (h_ndiv 0)
      (by dsimp only [p, d]; decide)
      (by dsimp only [p]; decide) (by dsimp only [p]; decide)
    have hc1 := one_le_card_stepFiber hd_img hd_inj hgcd hmod 1 (by dsimp only [p]; decide)
      (fun i hi ↦ h_div i 1 hi.symm) (by dsimp only [p]; decide)
    have hc2 := one_le_card_stepFiber hd_img hd_inj hgcd hmod 2 (by dsimp only [p]; decide)
      (fun i hi ↦ h_div i 2 hi.symm) (by dsimp only [p]; decide)
    have hc3 := one_le_card_stepFiber hd_img hd_inj hgcd hmod 3 (by dsimp only [p]; decide)
      (fun i hi ↦ h_div i 3 hi.symm) (by dsimp only [p]; decide)
    have hcard := sum_card_stepFiber hd_img hd_inj hgcd
    rw [Fin.sum_univ_four] at hcard; omega
  exact ⟨by simpa [D] using (by omega : (icgGraph 1260 (D : Set ℕ)).diam = 5), hmax⟩

/-- For `n = 420 = 2^2 * 3 * 5 * 7` and `D = {105, 70, 84, 60}`, `maxDiamBound 420 = 5` while
`(icgGraph 420 D).diam = 4`, since `padicValNat 2 70 = 1 < padicValNat 2 420` violates the first
extremal condition and `4 ∣ 420` violates the second. -/
theorem diam_icgGraph_example_iv :
    (icgGraph 420 ({105, 70, 84, 60} : Set ℕ)).diam = 4 ∧ maxDiamBound 420 = 5 := by
  let p : Fin 4 → ℕ := ![2, 3, 5, 7]
  let α : Fin 4 → ℕ := ![2, 1, 1, 1]
  let d : Fin 4 → ℕ := ![105, 70, 84, 60]
  let β : Fin 4 → Fin 4 → ℕ := ![![0, 1, 1, 1], ![1, 0, 1, 1], ![2, 1, 0, 1], ![2, 1, 1, 0]]
  let D : Finset ℕ := {105, 70, 84, 60}
  have hd_prod : ∀ i, (∏ j, p j ^ β i j) = d i := fun i ↦ by
    fin_cases i <;> simp [Fin.prod_univ_four, p, β, d]
  have hd_img : Finset.univ.image d = D := by ext x; simp [Fin.exists_fin_succ, d, D]; omega
  obtain ⟨⟨hD, hd_inj, h_ndiv, h_div, hp_img, hv_n, hv_d, hmax_sum⟩, hconn_fn⟩ :=
    setup_four_prime_example (n := 420) p α d β D (by decide) (by decide) (by decide)
      (by simp [Fin.prod_univ_four, p, α]) hd_prod (by decide) (by decide) (by decide) hd_img
  have hconn := hconn_fn (by norm_num)
  have hmax : maxDiamBound 420 = 5 := by rw [hmax_sum]; decide
  have hnotI : ¬ FullRankExtremalCondI 420 d p := fun hI ↦ by
    have h := (FullRankExtremalCondI_def 420 d p).mp hI 0
      (by simp [hv_n 0, α]) 1 (by decide)
    rw [hv_d 1 0] at h; simp [β] at h
  have hnotII : ¬ FullRankExtremalCondII 420 d p := fun hII ↦ by
    obtain ⟨h4, _⟩ := (FullRankExtremalCondII_def 420 d p).mp hII; omega
  have hlt : (icgGraph 420 (D : Set ℕ)).diam < 5 := by
    rw [← hmax]
    exact diam_lt_of_not_extremal_fin (by norm_num) hD hd_img hp_img (by decide) h_ndiv h_div
      hnotI hnotII
  have hge : 4 ≤ (icgGraph 420 (D : Set ℕ)).diam := by
    refine (le_dist_zero_of_forall_lt_int_steps hconn (l := ((1 : ℤ) : ZMod 420)) ?_).trans
      (dist_le_diam (connected_iff_ediam_ne_top.mp hconn))
    intro m hm x hgcd hsum
    have hmod := dvd_sum_sub_of_zmod_eq hsum
    have hp420 : ∀ j : Fin 4, p j ∣ 420 := by dsimp only [p]; decide
    have hnd1 : ∀ j : Fin 4, ¬ (p j : ℤ) ∣ (1 : ℤ) := by dsimp only [p]; decide
    have hc : ∀ j : Fin 4, 1 ≤ (stepFiber 420 x (d j)).card := fun j ↦
      one_le_card_stepFiber hd_img hd_inj hgcd hmod j
        (hp420 j) (fun i hi ↦ h_div i j hi.symm) (hnd1 j)
    have hcard := sum_card_stepFiber hd_img hd_inj hgcd
    have h0 := hc 0; have h1 := hc 1; have h2 := hc 2; have h3 := hc 3
    rw [Fin.sum_univ_four] at hcard; omega
  exact ⟨by simpa [D] using (by omega : (icgGraph 420 (D : Set ℕ)).diam = 4), hmax⟩

/-- For `n = 22050 = 2 * 3^2 * 5^2 * 7^2` and `D = {105, 2450, 882, 450}`,
`maxDiamBound 22050 = 7` while `(icgGraph 22050 D).diam = 5`, since all three odd prime factors
`3, 5, 7` divide the odd divisor `105` to the exact first power. -/
theorem diam_icgGraph_example_v :
    (icgGraph 22050 ({105, 2450, 882, 450} : Set ℕ)).diam = 5 ∧ maxDiamBound 22050 = 7 := by
  let p : Fin 4 → ℕ := ![2, 3, 5, 7]
  let α : Fin 4 → ℕ := ![1, 2, 2, 2]
  let d : Fin 4 → ℕ := ![105, 2450, 882, 450]
  let β : Fin 4 → Fin 4 → ℕ := ![![0, 1, 1, 1], ![1, 0, 2, 2], ![1, 2, 0, 2], ![1, 2, 2, 0]]
  let D : Finset ℕ := {105, 2450, 882, 450}
  have hd_prod : ∀ i, (∏ j, p j ^ β i j) = d i := fun i ↦ by
    fin_cases i <;> simp [Fin.prod_univ_four, p, β, d]
  have hd_img : Finset.univ.image d = D := by ext x; simp [Fin.exists_fin_succ, d, D]; omega
  obtain ⟨⟨hD, hd_inj, h_ndiv, h_div, hp_img, hv_n, hv_d, hmax_sum⟩, hconn_fn⟩ :=
    setup_four_prime_example (n := 22050) p α d β D (by decide) (by decide) (by decide)
      (by simp [Fin.prod_univ_four, p, α]) hd_prod (by decide) (by decide) (by decide) hd_img
  have hconn := hconn_fn (by norm_num)
  have hmax : maxDiamBound 22050 = 7 := by rw [hmax_sum]; decide
  have hle : (icgGraph 22050 (D : Set ℕ)).diam ≤ 5 := by
    obtain ⟨e, hd', hp_mem', hp_inj'⟩ := reindex_full_rank hd_img hp_img (by decide)
    let J₀ : Finset (Fin 4) := {1, 2, 3}
    let J : Finset (Fin (22050 : ℕ).primeFactors.card) := J₀.map e.symm.toEmbedding
    have hJ_card : J.card = 3 := by rw [Finset.card_map]; decide
    have hbound := diam_le_maxDiamBound_add_one_sub_card_of_two_private
      (n := 22050) (by norm_num) hD hd' hp_mem' hp_inj'
      (fun i ↦ h_ndiv (e i)) (fun i j hji ↦ h_div (e i) (e j) (e.injective.ne hji))
      (i₁ := e.symm 0) (by simp [p]) (by simpa [p, α] using hv_n 0) (J := J) ?_
    · rw [hmax, hJ_card] at hbound; omega
    · intro j hj
      obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hj
      refine ⟨e.symm.injective.ne ?_, ?_, ?_⟩
      · fin_cases k <;> simp [J₀] at hk <;> decide
      · have hk' : 1 < α k := by fin_cases k <;> simp [J₀] at hk <;> decide
        simpa [hv_n k] using hk'
      · have hk' : β 0 k = 1 := by fin_cases k <;> simp [J₀, β] at hk ⊢
        simpa [hv_d 0 k] using hk'
  have hge : 5 ≤ (icgGraph 22050 (D : Set ℕ)).diam := by
    refine (le_dist_zero_of_forall_lt_int_steps hconn (l := ((81 : ℤ) : ZMod 22050)) ?_).trans
      (dist_le_diam (connected_iff_ediam_ne_top.mp hconn))
    intro m hm x hgcd hsum
    have hmod := dvd_sum_sub_of_zmod_eq hsum
    have hc2 := one_le_card_stepFiber hd_img hd_inj hgcd hmod 2
      (by dsimp only [p]; decide) (fun i hi ↦ h_div i 2 hi.symm) (by dsimp only [p]; decide)
    have hc3 := one_le_card_stepFiber hd_img hd_inj hgcd hmod 3
      (by dsimp only [p]; decide) (fun i hi ↦ h_div i 3 hi.symm) (by dsimp only [p]; decide)
    have h01 : 3 ≤ (stepFiber 22050 x (d 0)).card + (stepFiber 22050 x (d 1)).card := by
      rcases card_stepFiber_two_odd hd_img hd_inj hgcd hmod 0
          (by decide) (h_ndiv 0) (fun i hi ↦ h_div i 0 hi.symm)
          (by decide) with hc0_1 | hc0_3
      · have hc1 := two_le_card_stepFiber_of_singleton hd_img hd_inj hgcd hmod (i₁ := 0) (j := 1)
          (by decide) (q := 3) (by decide) (h_ndiv 1) (h_div 0 1 (by decide))
          (by decide)
          (by decide)
          (by decide) hc0_1
        omega
      · omega
    have hcard := sum_card_stepFiber hd_img hd_inj hgcd
    rw [Fin.sum_univ_four] at hcard; omega
  exact ⟨by simpa [D] using le_antisymm hle hge, hmax⟩

end Papers.arxiv_2307_09081
