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
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-!
# Coprime Order Extensions for Integral Circulant Graph Diameters

This module formalizes the coprime order-extension theory for diameters of integral circulant
graphs `icgGraph (m * n') D` when `D ⊆ m.properDivisors` and `Nat.Coprime m n'` in Section 3 of
Milan Bašić, Aleksandar Ilić, and Aleksandar Stamenković, *Maximal diameter of integral circulant
graphs* (`arXiv:2307.09081v1`, `arXiv:2307.09081`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2307_09081.subset_properDivisors_mul`,
  `Papers.arxiv_2307_09081.icgGraph_mul_connected`,
  `Papers.arxiv_2307_09081.diam_icgGraph_congr`: preservation of proper-divisor jump sets,
  connectedness under coprime extension, and order-equality congruence for `diam`.
* `Papers.arxiv_2307_09081.dist_icgGraph_castHom_le`,
  `Papers.arxiv_2307_09081.diam_icgGraph_le_mul_coprime`,
  `Papers.arxiv_2307_09081.diam_icgGraph_add_one_le_mul_coprime_of_even`,
  `Papers.arxiv_2307_09081.two_le_diam_icgGraph_mul_coprime`,
  `Papers.arxiv_2307_09081.three_le_diam_icgGraph_mul_coprime_of_even`: projection modulo `m`
  and parity lower bounds for `icgGraph (m * n') D`.
* `Papers.arxiv_2307_09081.exists_lift_steps_mul_coprime`,
  `Papers.arxiv_2307_09081.diam_icgGraph_mul_coprime_le_max_three_of_odd`,
  `Papers.arxiv_2307_09081.diam_icgGraph_mul_coprime_eq_max_three_of_even`,
  `Papers.arxiv_2307_09081.diam_icgGraph_mul_coprime_of_two_lt`,
  `Papers.arxiv_2307_09081.diam_icgGraph_mul_coprime_even`,
  `Papers.arxiv_2307_09081.diam_icgGraph_mul_coprime_odd`: Chinese remainder lifting of
  multi-summand congruence walks and exact diameter formula `d + 1` (`Even n'`) or `d` (`Odd n'`)
  whenever `2 < (icgGraph m D).diam`.
* `Papers.arxiv_2307_09081.diam_icgGraph_properDivisors`,
  `Papers.arxiv_2307_09081.diam_icgGraph_mul_coprime_of_diam_eq_one_of_even`,
  `Papers.arxiv_2307_09081.diam_icgGraph_properDivisors_mul_coprime_of_even`: complete integral
  circulant graphs (`diam = 1`) and their even coprime extensions (`diam = 3`).

## Source correspondence

* `elsarticle-template-1-num.tex`, Section 3, Theorem 3.4
  (`\label{thm:d,d+1}`, lines 859–983) and Remark 3.5 (`\label{rem:1}`, lines 989, 1057):
  `int_gcd_eq_of_mem_mul_coprime`, `dist_icgGraph_castHom_le`, `diam_icgGraph_le_mul_coprime`,
  `diam_icgGraph_add_one_le_mul_coprime_of_even`, `exists_lift_steps_mul_coprime`,
  `diam_icgGraph_mul_coprime_le_max_three_of_odd`,
  `diam_icgGraph_mul_coprime_eq_max_three_of_even`,
  `diam_icgGraph_mul_coprime_of_two_lt`, `diam_icgGraph_mul_coprime_even`,
  `diam_icgGraph_mul_coprime_odd`, `diam_icgGraph_properDivisors`,
  `diam_icgGraph_mul_coprime_of_diam_eq_one_of_even`,
  `diam_icgGraph_properDivisors_mul_coprime_of_even`.

## Formalization Notes

None in this module (odd-multiplier boundary regimes for `diam ≤ 2` are treated in
`SpecialFamilies.lean`).
-/

public section

namespace Papers.arxiv_2307_09081

open SimpleGraph

/-! ### 1. Coprime Extension Connectedness, Projection, and Parity Lower Bounds -/

/-- Congruence of integral circulant graph diameter under equality of orders. -/
theorem diam_icgGraph_congr {n₁ n₂ : ℕ} [NeZero n₁] [NeZero n₂] (h : n₁ = n₂) (D : Set ℕ) :
    (icgGraph n₁ D).diam = (icgGraph n₂ D).diam := by
  subst h
  rfl

/-- Proper divisors of `m` remain proper divisors of `m * n'` whenever `0 < m` and `1 < n'`. -/
theorem subset_properDivisors_mul {m n' : ℕ} (hm : 0 < m) (hn' : 1 < n') {D : Finset ℕ}
    (hD : D ⊆ m.properDivisors) :
    D ⊆ (m * n').properDivisors := by
  intro d hd
  obtain ⟨hd_dvd, hd_lt⟩ := Nat.mem_properDivisors.mp (hD hd)
  exact Nat.mem_properDivisors.mpr
    ⟨dvd_mul_of_dvd_left hd_dvd n', hd_lt.trans (lt_mul_of_one_lt_right hm hn')⟩

/-- Connectedness of `icgGraph m D` (`2 ≤ m`, `D ⊆ m.properDivisors`) transfers to
`icgGraph (m * n') D` for every `1 < n'`. -/
theorem icgGraph_mul_connected {m n' : ℕ} [NeZero m] [NeZero n'] (hm : 2 ≤ m) (hn' : 1 < n')
    {D : Finset ℕ} (hD : D ⊆ m.properDivisors) (hconn : (icgGraph m (D : Set ℕ)).Connected) :
    (icgGraph (m * n') (D : Set ℕ)).Connected := by
  have hmn' : 2 ≤ m * n' := le_trans hm (Nat.le_mul_of_pos_right m (by omega))
  have hD' : D ⊆ (m * n').properDivisors := subset_properDivisors_mul (by omega) hn' hD
  have hgcd : D.gcd id = 1 := (icgGraph_connected_iff_gcd_eq_one hm hD).mp hconn
  exact (icgGraph_connected_iff_gcd_eq_one hmn' hD').mpr hgcd

private lemma nonempty_of_icgGraph_connected {m : ℕ} [NeZero m] (hm : 2 ≤ m) {D : Finset ℕ}
    (hD : D ⊆ m.properDivisors) (hconn : (icgGraph m (D : Set ℕ)).Connected) :
    D.Nonempty := by
  have hgcd : D.gcd id = 1 := (icgGraph_connected_iff_gcd_eq_one hm hD).mp hconn
  by_contra hempty
  rw [Finset.not_nonempty_iff_eq_empty] at hempty
  subst hempty
  simp at hgcd

private lemma notMem_of_subset_properDivisors {n : ℕ} {D : Finset ℕ}
    (hD : D ⊆ n.properDivisors) :
    n ∉ (D : Set ℕ) := by
  intro hn
  exact (Nat.mem_properDivisors.mp (hD hn)).2.ne rfl

private lemma int_gcd_congr_modEq {n : ℕ} [NeZero n] {a b : ℤ} (h : a ≡ b [ZMOD (n : ℤ)]) :
    Int.gcd a n = Int.gcd b n := by
  have hcast : (a : ZMod n) = (b : ZMod n) := (ZMod.intCast_eq_intCast_iff a b n).mpr h
  rw [← nat_gcd_zmod_intCast (n := n) a, ← nat_gcd_zmod_intCast (n := n) b, hcast]

private lemma odd_of_coprime_of_even_right {m n' : ℕ} (hcop : Nat.Coprime m n')
    (heven : Even n') :
    Odd m := by
  rw [← Nat.not_even_iff_odd]
  intro hm_even
  have h21 : 2 ∣ 1 :=
    hcop.gcd_eq_one ▸ Nat.dvd_gcd (even_iff_two_dvd.mp hm_even) (even_iff_two_dvd.mp heven)
  omega

/-- If `Nat.Coprime m n'`, `D ⊆ m.properDivisors`, and `Int.gcd x (m * n') ∈ D`, then
`Int.gcd x m = Int.gcd x (m * n')` and `x / d` is coprime to `n'`. -/
theorem int_gcd_eq_of_mem_mul_coprime {m n' : ℕ} (hm : 0 < m) (hn' : 0 < n')
    (hcop : Nat.Coprime m n') {D : Finset ℕ} (hD : D ⊆ m.properDivisors) {x : ℤ}
    (hx : Int.gcd x ((m * n' : ℕ) : ℤ) ∈ (D : Set ℕ)) :
    Int.gcd x m = Int.gcd x ((m * n' : ℕ) : ℤ) ∧
      ∃ d ∈ D, ∃ y : ℤ, x = (d : ℤ) * y ∧ Int.gcd y n' = 1 := by
  set d := Int.gcd x ((m * n' : ℕ) : ℤ)
  have hd_mem : d ∈ D := hx
  have hd_dvd_m : d ∣ m := (Nat.mem_properDivisors.mp (hD hd_mem)).1
  obtain ⟨y, hy⟩ := Int.gcd_dvd_left x ((m * n' : ℕ) : ℤ)
  have hmul_gcd : Int.gcd ((d : ℤ) * y) ((m : ℤ) * (n' : ℤ)) = d := by rw [← Nat.cast_mul, ← hy]
  obtain ⟨hg_m, hg_n'⟩ := (int_gcd_mul_coprime_iff hm hn' hcop hd_dvd_m y).mp hmul_gcd
  have hg_m' : Int.gcd x m = d := by rw [hy]; exact hg_m
  exact ⟨hg_m', d, hd_mem, y, hy, hg_n'⟩

private lemma step_modEq_one_mod_two_of_even {m n' : ℕ} (hm : 0 < m) (hn' : 0 < n')
    (hcop : Nat.Coprime m n') (heven : Even n') {D : Finset ℕ} (hD : D ⊆ m.properDivisors)
    {x : ℤ} (hx : Int.gcd x ((m * n' : ℕ) : ℤ) ∈ (D : Set ℕ)) :
    x ≡ 1 [ZMOD 2] := by
  have hodd_m : Odd m := odd_of_coprime_of_even_right hcop heven
  obtain ⟨_, d, hd_mem, y, rfl, hg_n'⟩ := int_gcd_eq_of_mem_mul_coprime hm hn' hcop hD hx
  have hodd_d : Odd d := hodd_m.of_dvd_nat (Nat.mem_properDivisors.mp (hD hd_mem)).1
  have h2_mem : 2 ∈ n'.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, even_iff_two_dvd.mp heven, hn'.ne'⟩
  have hy_not_two : ¬ (2 : ℤ) ∣ y :=
    (int_gcd_eq_one_iff_forall_primeFactors_not_dvd hn' y).mp hg_n' 2 h2_mem
  obtain ⟨k, rfl⟩ := hodd_d
  have hy_nz : y % 2 ≠ 0 := fun hz ↦ hy_not_two (Int.dvd_of_emod_eq_zero hz)
  have hd_mod : ((2 * k + 1 : ℕ) : ℤ) % 2 = 1 := by omega
  have hy_mod : y % 2 = 1 := by omega
  change (((2 * k + 1 : ℕ) : ℤ) * y) % 2 = (1 : ℤ) % 2
  rw [Int.mul_emod, hd_mod, hy_mod]
  rfl

private lemma walk_len_modEq_mod_two_of_even {m n' : ℕ} (hm : 0 < m)
    (hn' : 0 < n') (hcop : Nat.Coprime m n') (heven : Even n') {D : Finset ℕ}
    (hD : D ⊆ m.properDivisors) {q : ℕ} (x : Fin q → ℤ) {a : ℤ}
    (hsum : (∑ i, (x i : ZMod (m * n'))) = (a : ZMod (m * n')))
    (hgcd : ∀ i, Int.gcd (x i) (m * n') ∈ (D : Set ℕ)) :
    (q : ℤ) ≡ a [ZMOD 2] := by
  have hmod_mn' : (∑ i, x i) ≡ a [ZMOD ((m * n' : ℕ) : ℤ)] :=
    (ZMod.intCast_eq_intCast_iff _ _ (m * n')).mp (by simpa using hsum)
  have h2_dvd : (2 : ℤ) ∣ ((m * n' : ℕ) : ℤ) := by
    exact_mod_cast dvd_mul_of_dvd_right (even_iff_two_dvd.mp heven) m
  have hsum_q : (∑ i : Fin q, x i) ≡ (q : ℤ) [ZMOD 2] := by
    have h1 : (∑ i : Fin q, x i) ≡ (∑ _i : Fin q, (1 : ℤ)) [ZMOD 2] := by
      rw [Int.modEq_iff_dvd, ← Finset.sum_sub_distrib]
      exact Finset.dvd_sum fun i _ ↦
        Int.modEq_iff_dvd.mp (step_modEq_one_mod_two_of_even hm hn' hcop heven hD (hgcd i))
    simpa using h1
  exact hsum_q.symm.trans (hmod_mn'.of_dvd h2_dvd)

/-- Graph distance from `0` in `icgGraph (m * n') D` bounds graph distance from `0` to the
projected residue modulo `m` in `icgGraph m D`. -/
theorem dist_icgGraph_castHom_le {m n' : ℕ} [NeZero m] [NeZero n'] (hm : 2 ≤ m) (hn' : 1 < n')
    (hcop : Nat.Coprime m n') {D : Finset ℕ} (hD : D ⊆ m.properDivisors)
    (hconn : (icgGraph m (D : Set ℕ)).Connected) (l : ZMod (m * n')) :
    (icgGraph m (D : Set ℕ)).dist 0 (ZMod.castHom (dvd_mul_right m n') (ZMod m) l) ≤
      (icgGraph (m * n') (D : Set ℕ)).dist 0 l := by
  have hconn' := icgGraph_mul_connected hm hn' hD hconn
  obtain ⟨x, hsum, hgcd⟩ := exists_int_steps_eq_dist_of_reachable (hconn' 0 l)
  let π : ZMod (m * n') →+* ZMod m := ZMod.castHom (dvd_mul_right m n') (ZMod m)
  have hsum_m : (∑ i, (x i : ZMod m)) = π l := by simpa [π] using congrArg π hsum
  have hgcd_m : ∀ i, Int.gcd (x i) m ∈ (D : Set ℕ) := by
    intro i
    rw [(int_gcd_eq_of_mem_mul_coprime (by omega) (by omega) hcop hD (hgcd i)).1]
    exact hgcd i
  exact (reachable_and_dist_zero_le_of_int_steps (notMem_of_subset_properDivisors hD) x hsum_m
    hgcd_m).2

/-- Monotonicity lower bound `(icgGraph m D).diam ≤ (icgGraph (m * n') D).diam` under coprime
order extension. -/
theorem diam_icgGraph_le_mul_coprime {m n' : ℕ} [NeZero m] [NeZero n'] (hm : 2 ≤ m)
    (hn' : 1 < n') (hcop : Nat.Coprime m n') {D : Finset ℕ} (hD : D ⊆ m.properDivisors)
    (hconn : (icgGraph m (D : Set ℕ)).Connected) :
    (icgGraph m (D : Set ℕ)).diam ≤ (icgGraph (m * n') (D : Set ℕ)).diam := by
  have hconn' := icgGraph_mul_connected hm hn' hD hconn
  obtain ⟨_, u₀, hu₀⟩ := (diam_icgGraph_eq_iff hconn _).mp rfl
  let l₀ : ZMod (m * n') := (u₀.val : ZMod (m * n'))
  have hπ : ZMod.castHom (dvd_mul_right m n') (ZMod m) l₀ = u₀ := by simp [l₀]
  calc
    (icgGraph m (D : Set ℕ)).diam ≤ (icgGraph m (D : Set ℕ)).dist 0 u₀ := hu₀
    _ = (icgGraph m (D : Set ℕ)).dist 0 (ZMod.castHom (dvd_mul_right m n') (ZMod m) l₀) := by
      rw [hπ]
    _ ≤ (icgGraph (m * n') (D : Set ℕ)).dist 0 l₀ :=
      dist_icgGraph_castHom_le hm hn' hcop hD hconn l₀
    _ ≤ (icgGraph (m * n') (D : Set ℕ)).diam :=
      dist_le_diam (connected_iff_ediam_ne_top.mp hconn')

/-- Parity lower bound `(icgGraph m D).diam + 1 ≤ (icgGraph (m * n') D).diam` when `Even n'` and
`Nat.Coprime m n'`. -/
theorem diam_icgGraph_add_one_le_mul_coprime_of_even {m n' : ℕ} [NeZero m] [NeZero n']
    (hm : 2 ≤ m) (hn' : 1 < n') (hcop : Nat.Coprime m n') (heven : Even n') {D : Finset ℕ}
    (hD : D ⊆ m.properDivisors) (hconn : (icgGraph m (D : Set ℕ)).Connected) :
    (icgGraph m (D : Set ℕ)).diam + 1 ≤ (icgGraph (m * n') (D : Set ℕ)).diam := by
  have hconn' := icgGraph_mul_connected hm hn' hD hconn
  set d := (icgGraph m (D : Set ℕ)).diam
  obtain ⟨_, u₀, hu₀⟩ := (diam_icgGraph_eq_iff hconn d).mp rfl
  obtain ⟨a, ha_m, ha_n'⟩ := exists_int_modEq_coprime hcop (u₀.val : ℤ) ((d : ℤ) + 1)
  let l₀ : ZMod (m * n') := (a : ZMod (m * n'))
  have hπ : ZMod.castHom (dvd_mul_right m n') (ZMod m) l₀ = u₀ := by
    have hmap : ZMod.castHom (dvd_mul_right m n') (ZMod m) l₀ = (a : ZMod m) := by simp [l₀]
    rw [hmap, (ZMod.intCast_eq_intCast_iff a u₀.val m).mpr ha_m]
    simp
  set q := (icgGraph (m * n') (D : Set ℕ)).dist 0 l₀
  have hd_le_q : d ≤ q := by
    calc
      d ≤ (icgGraph m (D : Set ℕ)).dist 0 u₀ := hu₀
      _ = (icgGraph m (D : Set ℕ)).dist 0 (ZMod.castHom (dvd_mul_right m n') (ZMod m) l₀) := by
        rw [hπ]
      _ ≤ q := dist_icgGraph_castHom_le hm hn' hcop hD hconn l₀
  obtain ⟨x, hsum, hgcd⟩ := exists_int_steps_eq_dist_of_reachable (hconn' 0 l₀)
  have hq_mod : (q : ℤ) ≡ a [ZMOD 2] :=
    walk_len_modEq_mod_two_of_even (by omega) (by omega) hcop heven hD x hsum hgcd
  have h2_n' : (2 : ℤ) ∣ (n' : ℤ) := by exact_mod_cast even_iff_two_dvd.mp heven
  have hqd : q ≠ d := by
    intro h_eq
    have hcontra : (d : ℤ) ≡ (d : ℤ) + 1 [ZMOD 2] := by
      simpa [h_eq] using hq_mod.trans (ha_n'.of_dvd h2_n')
    obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hcontra
    omega
  exact (by omega : d + 1 ≤ q).trans (dist_le_diam (connected_iff_ediam_ne_top.mp hconn'))

private lemma not_single_step_of_modEq_zero_left {m n' : ℕ} [NeZero m] (hm : 2 ≤ m)
    (hn' : 1 < n') (hcop : Nat.Coprime m n') {D : Finset ℕ} (hD : D ⊆ m.properDivisors) {a : ℤ}
    (ha_m : a ≡ 0 [ZMOD (m : ℤ)]) (x : Fin 1 → ℤ)
    (hgcd : ∀ i, Int.gcd (x i) (m * n') ∈ (D : Set ℕ))
    (hsum : (∑ i, (x i : ZMod (m * n'))) = (a : ZMod (m * n'))) :
    False := by
  rw [Fin.sum_univ_one] at hsum
  have hmod : x 0 ≡ a [ZMOD ((m * n' : ℕ) : ℤ)] :=
    (ZMod.intCast_eq_intCast_iff (x 0) a (m * n')).mp hsum
  have hm_dvd : (m : ℤ) ∣ ((m * n' : ℕ) : ℤ) := by exact_mod_cast dvd_mul_right m n'
  have hx0_m : x 0 ≡ 0 [ZMOD (m : ℤ)] := (hmod.of_dvd hm_dvd).trans ha_m
  have hg_eq : Int.gcd (x 0) m = m := by
    rw [int_gcd_congr_modEq hx0_m, Int.gcd_zero_left, Int.natAbs_natCast]
  have hg_mem : Int.gcd (x 0) m ∈ (D : Set ℕ) := by
    rw [(int_gcd_eq_of_mem_mul_coprime (by omega) (by omega) hcop hD (hgcd 0)).1]
    exact hgcd 0
  rw [hg_eq] at hg_mem
  exact notMem_of_subset_properDivisors hD hg_mem

/-- For any `2 ≤ m`, `1 < n'`, `Nat.Coprime m n'`, and connected `D ⊆ m.properDivisors`, the
extended graph `icgGraph (m * n') D` has diameter at least `2`. -/
theorem two_le_diam_icgGraph_mul_coprime {m n' : ℕ} [NeZero m] [NeZero n'] (hm : 2 ≤ m)
    (hn' : 1 < n') (hcop : Nat.Coprime m n') {D : Finset ℕ} (hD : D ⊆ m.properDivisors)
    (hconn : (icgGraph m (D : Set ℕ)).Connected) :
    2 ≤ (icgGraph (m * n') (D : Set ℕ)).diam := by
  have hconn' := icgGraph_mul_connected hm hn' hD hconn
  obtain ⟨a, ha_m, ha_n'⟩ := exists_int_modEq_coprime hcop 0 1
  let l₀ : ZMod (m * n') := (a : ZMod (m * n'))
  have hdist : 2 ≤ (icgGraph (m * n') (D : Set ℕ)).dist 0 l₀ := by
    refine le_dist_zero_of_forall_lt_int_steps hconn' fun q hq x hgcd hsum ↦ ?_
    rcases q with _ | _ | q
    · rw [Finset.univ_eq_empty, Finset.sum_empty] at hsum
      have hmod : (0 : ℤ) ≡ a [ZMOD ((m * n' : ℕ) : ℤ)] :=
        (ZMod.intCast_eq_intCast_iff 0 a (m * n')).mp (by simpa [l₀] using hsum)
      have hn'_dvd : (n' : ℤ) ∣ ((m * n' : ℕ) : ℤ) := by exact_mod_cast dvd_mul_left n' m
      obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp ((hmod.of_dvd hn'_dvd).trans ha_n')
      have hk_nat : n' ∣ 1 := Int.ofNat_dvd.mp ⟨k, by omega⟩
      have := Nat.le_of_dvd (by decide) hk_nat
      omega
    · exact not_single_step_of_modEq_zero_left hm hn' hcop hD ha_m x hgcd hsum
    · omega
  exact hdist.trans (dist_le_diam (connected_iff_ediam_ne_top.mp hconn'))

/-- When `Even n'` and `Nat.Coprime m n'`, the extended graph `icgGraph (m * n') D` has diameter
at least `3` even when `(icgGraph m D).diam = 1`. -/
theorem three_le_diam_icgGraph_mul_coprime_of_even {m n' : ℕ} [NeZero m] [NeZero n'] (hm : 2 ≤ m)
    (hn' : 1 < n') (hcop : Nat.Coprime m n') (heven : Even n') {D : Finset ℕ}
    (hD : D ⊆ m.properDivisors) (hconn : (icgGraph m (D : Set ℕ)).Connected) :
    3 ≤ (icgGraph (m * n') (D : Set ℕ)).diam := by
  have hconn' := icgGraph_mul_connected hm hn' hD hconn
  obtain ⟨a, ha_m, ha_n'⟩ := exists_int_modEq_coprime hcop 0 1
  let l₀ : ZMod (m * n') := (a : ZMod (m * n'))
  have h2_n' : (2 : ℤ) ∣ (n' : ℤ) := by exact_mod_cast even_iff_two_dvd.mp heven
  have ha_mod2 : a ≡ 1 [ZMOD 2] := ha_n'.of_dvd h2_n'
  have hdist : 3 ≤ (icgGraph (m * n') (D : Set ℕ)).dist 0 l₀ := by
    refine le_dist_zero_of_forall_lt_int_steps hconn' fun q hq x hgcd hsum ↦ ?_
    have hq_mod : (q : ℤ) ≡ 1 [ZMOD 2] :=
      (walk_len_modEq_mod_two_of_even (by omega) (by omega) hcop heven hD x hsum hgcd).trans
        ha_mod2
    have hq1 : q = 1 := by
      obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hq_mod
      omega
    subst hq1
    exact not_single_step_of_modEq_zero_left hm hn' hcop hD ha_m x hgcd hsum
  exact hdist.trans (dist_le_diam (connected_iff_ediam_ne_top.mp hconn'))

/-! ### 2. Multi-Summand Lifting and Coprime Extension Formula -/

private lemma modEq_mul_of_coprime {m n' : ℕ} (hcop : Nat.Coprime m n') {a b : ℤ}
    (hm : a ≡ b [ZMOD (m : ℤ)]) (hn' : a ≡ b [ZMOD (n' : ℤ)]) :
    a ≡ b [ZMOD ((m * n' : ℕ) : ℤ)] := by
  rw [Int.modEq_iff_dvd] at hm hn' ⊢
  obtain ⟨u, hu⟩ := hm
  obtain ⟨v, hv⟩ := hn'
  have hbez : (m : ℤ) * Nat.gcdA m n' + (n' : ℤ) * Nat.gcdB m n' = 1 := by
    have h := Nat.gcd_eq_gcd_ab m n'
    rw [hcop.gcd_eq_one, Nat.cast_one] at h
    exact h.symm
  rw [Nat.cast_mul]
  refine ⟨v * Nat.gcdA m n' + u * Nat.gcdB m n', ?_⟩
  calc
    b - a = (b - a) * ((m : ℤ) * Nat.gcdA m n' + (n' : ℤ) * Nat.gcdB m n') := by
      rw [hbez, mul_one]
    _ = (b - a) * ((m : ℤ) * Nat.gcdA m n') + (b - a) * ((n' : ℤ) * Nat.gcdB m n') := by ring
    _ = ((n' : ℤ) * v) * ((m : ℤ) * Nat.gcdA m n') +
          ((m : ℤ) * u) * ((n' : ℤ) * Nat.gcdB m n') := by rw [← hv, ← hu]
    _ = (m : ℤ) * (n' : ℤ) * (v * Nat.gcdA m n' + u * Nat.gcdB m n') := by ring

/-- Chinese remainder lifting of an `s`-step congruence walk (`2 ≤ s`) from `icgGraph m D` to
`icgGraph (m * n') D` when `Nat.Coprime m n'` and `Even n' → a ≡ s [ZMOD 2]`. -/
theorem exists_lift_steps_mul_coprime {m n' s : ℕ} [NeZero m] [NeZero n'] (hm : 2 ≤ m)
    (hn' : 1 < n') (hcop : Nat.Coprime m n') {D : Finset ℕ} (hD : D ⊆ m.properDivisors)
    (hs : 2 ≤ s) {a : ℤ} (x : Fin s → ℤ) (hsum : (∑ i, x i) ≡ a [ZMOD (m : ℤ)])
    (hgcd : ∀ i, Int.gcd (x i) m ∈ (D : Set ℕ)) (hpar : Even n' → a ≡ (s : ℤ) [ZMOD 2]) :
    ∃ x' : Fin s → ℤ,
      (∑ i, x' i) ≡ a [ZMOD ((m * n' : ℕ) : ℤ)] ∧
        ∀ i, Int.gcd (x' i) (m * n') = Int.gcd (x i) m := by
  classical
  let d' : Fin s → ℕ := fun i ↦ Int.gcd (x i) m
  have hd'_dvd_m : ∀ i, d' i ∣ m := fun i ↦ (Nat.mem_properDivisors.mp (hD (hgcd i))).1
  let y₀ : Fin s → ℤ := fun i ↦ x i / (d' i : ℤ)
  have hy₀_mul : ∀ i, (d' i : ℤ) * y₀ i = x i :=
    fun i ↦ Int.mul_ediv_cancel' (Int.gcd_dvd_left (x i) m)
  have hd'_not_dvd : ∀ p ∈ n'.primeFactors, ∀ i, ¬ (p : ℤ) ∣ (d' i : ℤ) := by
    intro p hp_mem i hdvd
    obtain ⟨hp_prime, hp_dvd_n', _⟩ := Nat.mem_primeFactors.mp hp_mem
    have hp_dvd_m : p ∣ m := (Int.ofNat_dvd.mp hdvd).trans (hd'_dvd_m i)
    exact hp_prime.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hp_dvd_m hp_dvd_n')
  have hlocal : ∀ p : ℕ, ∃ w : Fin s → ℤ, p ∈ n'.primeFactors →
      (∀ i, ¬ (p : ℤ) ∣ w i) ∧
        (∑ i, (d' i : ℤ) * w i) ≡ a [ZMOD (p ^ padicValNat p n' : ℤ)] := by
    intro p
    by_cases hp_mem : p ∈ n'.primeFactors
    · have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
      rcases eq_or_lt_of_le hp_prime.two_le with rfl | hp2
      · have heven_n' : Even n' := even_iff_two_dvd.mpr (Nat.dvd_of_mem_primeFactors hp_mem)
        obtain ⟨w, hw_ndvd, hw_mod⟩ :=
          exists_fin_not_dvd_two_weighted_sum_modEq_of_parity (β := padicValNat 2 n') hs
            (fun i ↦ (d' i : ℤ)) (hd'_not_dvd 2 hp_mem) a (hpar heven_n')
        refine ⟨w, fun _ ↦ ⟨hw_ndvd, ?_⟩⟩
        simpa only [Nat.cast_pow, Nat.cast_ofNat] using hw_mod
      · obtain ⟨w, hw_ndvd, hw_mod⟩ :=
          exists_fin_not_dvd_weighted_sum_modEq_of_odd_prime (β := padicValNat p n') hp_prime hp2
            hs (fun i ↦ (d' i : ℤ)) (hd'_not_dvd p hp_mem) a
        exact ⟨w, fun _ ↦ ⟨hw_ndvd, hw_mod⟩⟩
    · exact ⟨fun _ ↦ 0, fun h ↦ False.elim (hp_mem h)⟩
  choose w hw using hlocal
  have hz_ex : ∀ i : Fin s, ∃ z : ℤ,
      ∀ p ∈ n'.primeFactors, z ≡ w p i [ZMOD (p ^ padicValNat p n' : ℤ)] :=
    fun i ↦ exists_int_modEq_primeFactors (by omega) (fun p ↦ w p i)
  choose z hz using hz_ex
  have hp_dvd_pow : ∀ p ∈ n'.primeFactors, (p : ℤ) ∣ (p ^ padicValNat p n' : ℤ) := by
    intro p hp_mem
    obtain ⟨hp_prime, hp_dvd, _⟩ := Nat.mem_primeFactors.mp hp_mem
    have hpos : 0 < padicValNat p n' := by
      rw [Nat.padicValNat_def, ← Nat.factorization_def n' hp_prime]
      exact hp_prime.factorization_pos_of_dvd (by omega) hp_dvd
    exact dvd_pow_self (p : ℤ) hpos.ne'
  have hz_gcd : ∀ i, Int.gcd (z i) n' = 1 := by
    intro i
    rw [int_gcd_eq_one_iff_forall_primeFactors_not_dvd (by omega)]
    intro p hp_mem hdvd
    have hmod : z i ≡ w p i [ZMOD (p : ℤ)] := (hz i p hp_mem).of_dvd (hp_dvd_pow p hp_mem)
    exact (hw p hp_mem).1 i (by simpa using dvd_add (Int.modEq_iff_dvd.mp hmod) hdvd)
  have hz_sum : (∑ i, (d' i : ℤ) * z i) ≡ a [ZMOD (n' : ℤ)] := by
    rw [int_modEq_iff_forall_primeFactors (by omega)]
    intro p hp_mem
    have hcong : (∑ i, (d' i : ℤ) * z i) ≡ (∑ i, (d' i : ℤ) * w p i)
        [ZMOD (p ^ padicValNat p n' : ℤ)] := by
      rw [Int.modEq_iff_dvd, ← Finset.sum_sub_distrib]
      exact Finset.dvd_sum fun i _ ↦ Int.modEq_iff_dvd.mp ((hz i p hp_mem).mul_left (d' i : ℤ))
    exact hcong.trans (hw p hp_mem).2
  have hy_ex : ∀ i : Fin s, ∃ y : ℤ, y ≡ y₀ i [ZMOD (m : ℤ)] ∧ y ≡ z i [ZMOD (n' : ℤ)] :=
    fun i ↦ exists_int_modEq_coprime hcop (y₀ i) (z i)
  choose y hy using hy_ex
  let x' : Fin s → ℤ := fun i ↦ (d' i : ℤ) * y i
  have hx'_mod_m : ∀ i, x' i ≡ x i [ZMOD (m : ℤ)] :=
    fun i ↦ by simpa only [x', hy₀_mul i] using (hy i).1.mul_left (d' i : ℤ)
  refine ⟨x', ?_, ?_⟩
  · refine modEq_mul_of_coprime hcop ?_ ?_
    · have h1 : (∑ i, x' i) ≡ (∑ i, x i) [ZMOD (m : ℤ)] := by
        rw [Int.modEq_iff_dvd, ← Finset.sum_sub_distrib]
        exact Finset.dvd_sum fun i _ ↦ Int.modEq_iff_dvd.mp (hx'_mod_m i)
      exact h1.trans hsum
    · have h1 : (∑ i, x' i) ≡ (∑ i, (d' i : ℤ) * z i) [ZMOD (n' : ℤ)] := by
        rw [Int.modEq_iff_dvd, ← Finset.sum_sub_distrib]
        exact Finset.dvd_sum fun i _ ↦ Int.modEq_iff_dvd.mp ((hy i).2.mul_left (d' i : ℤ))
      exact h1.trans hz_sum
  · intro i
    have hg_m : Int.gcd (x' i) m = d' i := int_gcd_congr_modEq (hx'_mod_m i)
    have hg_n' : Int.gcd (y i) n' = 1 := (int_gcd_congr_modEq (hy i).2).trans (hz_gcd i)
    have hmul := (int_gcd_mul_coprime_iff (by omega) (by omega) hcop (hd'_dvd_m i) (y i)).mpr
      ⟨hg_m, hg_n'⟩
    simpa only [x', Nat.cast_mul] using hmul

private lemma dist_zero_le_of_lift_steps {m n' s : ℕ} [NeZero m] [NeZero n'] (hm : 2 ≤ m)
    (hn' : 1 < n') (hcop : Nat.Coprime m n') {D : Finset ℕ} (hD : D ⊆ m.properDivisors)
    (hs : 2 ≤ s) (l : ZMod (m * n')) (x : Fin s → ℤ)
    (hsum : (∑ i, x i) ≡ (l.val : ℤ) [ZMOD (m : ℤ)])
    (hgcd : ∀ i, Int.gcd (x i) m ∈ (D : Set ℕ))
    (hpar : Even n' → (l.val : ℤ) ≡ (s : ℤ) [ZMOD 2]) :
    (icgGraph (m * n') (D : Set ℕ)).dist 0 l ≤ s := by
  have hmn'_notMem := notMem_of_subset_properDivisors (subset_properDivisors_mul (by omega) hn' hD)
  obtain ⟨x', hsum', hgcd'⟩ :=
    exists_lift_steps_mul_coprime hm hn' hcop hD hs x hsum hgcd hpar
  have hsum'_zmod : (∑ i, (x' i : ZMod (m * n'))) = l := by
    have hcast : ((∑ i, x' i : ℤ) : ZMod (m * n')) = ((l.val : ℤ) : ZMod (m * n')) :=
      (ZMod.intCast_eq_intCast_iff _ _ (m * n')).mpr hsum'
    simpa using hcast
  have hgcd'_mem : ∀ i, Int.gcd (x' i) (m * n') ∈ (D : Set ℕ) := by
    intro i; rw [hgcd' i]; exact hgcd i
  exact (reachable_and_dist_zero_le_of_int_steps hmn'_notMem x' hsum'_zmod hgcd'_mem).2

private lemma exists_succ_steps_of_odd {m r : ℕ} (hm : 0 < m) (hodd : Odd m) {D : Finset ℕ}
    (hD : D ⊆ m.properDivisors) {a : ℤ} (x : Fin (r + 1) → ℤ)
    (hsum : (∑ i, x i) ≡ a [ZMOD (m : ℤ)]) (hgcd : ∀ i, Int.gcd (x i) m ∈ (D : Set ℕ)) :
    ∃ x' : Fin (r + 2) → ℤ,
      (∑ i, x' i) ≡ a [ZMOD (m : ℤ)] ∧ ∀ i, Int.gcd (x' i) m ∈ (D : Set ℕ) := by
  set d₀ := Int.gcd (x 0) m
  have hd₀_mem : d₀ ∈ (D : Set ℕ) := hgcd 0
  have hd₀_dvd_m : d₀ ∣ m := (Nat.mem_properDivisors.mp (hD hd₀_mem)).1
  have hodd_div : Odd (m / d₀) := (Nat.odd_mul.mp (Nat.mul_div_cancel' hd₀_dvd_m ▸ hodd)).2
  obtain ⟨z₁, z₂, hz_mod, hgz₁, hgz₂⟩ :=
    exists_two_summands_of_odd_div hm hd₀_dvd_m (x 0) (Int.gcd_dvd_left (x 0) m) hodd_div
  let x' : Fin (r + 2) → ℤ :=
    Fin.cons ((d₀ : ℤ) * z₁) (Fin.cons ((d₀ : ℤ) * z₂) (fun j : Fin r ↦ x j.succ))
  refine ⟨x', ?_, ?_⟩
  · have hsplit : (∑ i : Fin (r + 2), x' i) =
        (d₀ : ℤ) * (z₁ + z₂) + ∑ j : Fin r, x j.succ := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp only [x', Fin.cons_zero, Fin.cons_succ]
      ring
    rw [hsplit]
    exact (hz_mod.add_right _).trans (Fin.sum_univ_succ x ▸ hsum)
  · intro i
    refine Fin.cases ?_ (fun k ↦ Fin.cases ?_ (fun j ↦ ?_) k) i
    · simp only [x', Fin.cons_zero, hgz₁]; exact hd₀_mem
    · simp only [x', Fin.cons_succ, Fin.cons_zero, hgz₂]; exact hd₀_mem
    · simp only [x', Fin.cons_succ]; exact hgcd j.succ

/-- If `dist 0 (a : ZMod m) ≤ 1` in a connected `icgGraph m D`, then some `d₀ ∈ D` divides `a`. -/
theorem exists_dvd_of_dist_le_one {m : ℕ} [NeZero m] (hm : 2 ≤ m) {D : Finset ℕ}
    (hD : D ⊆ m.properDivisors) (hconn : (icgGraph m (D : Set ℕ)).Connected) (a : ℤ)
    (hs : (icgGraph m (D : Set ℕ)).dist 0 (a : ZMod m) ≤ 1) :
    ∃ d₀ ∈ D, (d₀ : ℤ) ∣ a := by
  obtain ⟨s, hs1, x, hsum, hgcd⟩ :=
    (dist_zero_le_iff_exists_int_steps (notMem_of_subset_properDivisors hD) hconn (a : ZMod m)
      1).mp hs
  rcases s with _ | _ | s
  · rw [Finset.univ_eq_empty, Finset.sum_empty] at hsum
    obtain ⟨d₀, hd₀⟩ := nonempty_of_icgGraph_connected hm hD hconn
    have hd₀_dvd_m : (d₀ : ℤ) ∣ (m : ℤ) :=
      Int.natCast_dvd_natCast.mpr (Nat.mem_properDivisors.mp (hD hd₀)).1
    exact ⟨d₀, hd₀, hd₀_dvd_m.trans ((ZMod.intCast_zmod_eq_zero_iff_dvd a m).mp hsum.symm)⟩
  · rw [Fin.sum_univ_one] at hsum
    set d₀ := Int.gcd (x 0) m
    have hd₀_mem : d₀ ∈ D := hgcd 0
    have hd₀_m : (d₀ : ℤ) ∣ (m : ℤ) :=
      Int.natCast_dvd_natCast.mpr (Nat.mem_properDivisors.mp (hD hd₀_mem)).1
    have hsub : (d₀ : ℤ) ∣ a - x 0 :=
      hd₀_m.trans (Int.modEq_iff_dvd.mp ((ZMod.intCast_eq_intCast_iff (x 0) a m).mp hsum))
    exact ⟨d₀, hd₀_mem, by simpa using dvd_add hsub (Int.gcd_dvd_left (x 0) m)⟩
  · omega

/-- For odd `n' > 1` coprime to `m`, `(icgGraph (m * n') D).diam ≤ max 3 (icgGraph m D).diam`. -/
theorem diam_icgGraph_mul_coprime_le_max_three_of_odd {m n' : ℕ} [NeZero m] [NeZero n']
    (hm : 2 ≤ m) (hn' : 1 < n') (hcop : Nat.Coprime m n') (hodd : Odd n') {D : Finset ℕ}
    (hD : D ⊆ m.properDivisors) (hconn : (icgGraph m (D : Set ℕ)).Connected) :
    (icgGraph (m * n') (D : Set ℕ)).diam ≤ max 3 (icgGraph m (D : Set ℕ)).diam := by
  have hconn' := icgGraph_mul_connected hm hn' hD hconn
  have hnot_even : ¬ Even n' := Nat.not_even_iff_odd.mpr hodd
  rw [diam_icgGraph_le_iff_forall_dist_zero_le hconn']
  intro l
  set s := (icgGraph m (D : Set ℕ)).dist 0 ((l.val : ℤ) : ZMod m)
  have hs_le_d : s ≤ (icgGraph m (D : Set ℕ)).diam :=
    dist_le_diam (connected_iff_ediam_ne_top.mp hconn)
  by_cases hs2 : 2 ≤ s
  · obtain ⟨x, hsum_zmod, hgcd⟩ :=
      exists_int_steps_eq_dist_of_reachable (hconn 0 ((l.val : ℤ) : ZMod m))
    have hsum : (∑ i, x i) ≡ (l.val : ℤ) [ZMOD (m : ℤ)] :=
      (ZMod.intCast_eq_intCast_iff _ _ m).mp (by simpa using hsum_zmod)
    exact (dist_zero_le_of_lift_steps hm hn' hcop hD hs2 l x hsum hgcd
      (fun he ↦ False.elim (hnot_even he))).trans (hs_le_d.trans (le_max_right 3 _))
  · obtain ⟨d₀, hd₀_mem, hd₀_dvd_a⟩ := exists_dvd_of_dist_le_one hm hD hconn l.val (by omega)
    have hd₀_dvd_m : d₀ ∣ m := (Nat.mem_properDivisors.mp (hD hd₀_mem)).1
    obtain ⟨y₁, y₂, h23, hg₁, hg₂⟩ :=
      exists_two_or_three_summands_of_dvd (by omega) hd₀_dvd_m l.val hd₀_dvd_a
    rcases h23 with hmod2 | hmod3
    · let x : Fin 2 → ℤ := ![(d₀ : ℤ) * y₁, (d₀ : ℤ) * y₂]
      have hsum : (∑ i, x i) ≡ (l.val : ℤ) [ZMOD (m : ℤ)] := by
        simpa [x, Fin.sum_univ_two, mul_add] using hmod2
      have hgcd : ∀ i, Int.gcd (x i) m ∈ (D : Set ℕ) := by
        intro i; fin_cases i <;> simp [x, hg₁, hg₂, hd₀_mem]
      exact (dist_zero_le_of_lift_steps hm hn' hcop hD le_rfl l x hsum hgcd
        (fun he ↦ False.elim (hnot_even he))).trans ((by decide : 2 ≤ 3).trans (le_max_left 3 _))
    · let x : Fin 3 → ℤ := ![(d₀ : ℤ) * y₁, (d₀ : ℤ) * y₂, (d₀ : ℤ)]
      have hg₃ : Int.gcd (d₀ : ℤ) m = d₀ := by
        rw [Int.gcd_natCast_natCast, Nat.gcd_eq_left hd₀_dvd_m]
      have hsum : (∑ i, x i) ≡ (l.val : ℤ) [ZMOD (m : ℤ)] := by
        rw [Fin.sum_univ_three]
        simpa [x, mul_add, mul_one, add_assoc] using hmod3
      have hgcd : ∀ i, Int.gcd (x i) m ∈ (D : Set ℕ) := by
        intro i; fin_cases i <;> simp [x, hg₁, hg₂, hg₃, hd₀_mem]
      exact (dist_zero_le_of_lift_steps hm hn' hcop hD (by decide : 2 ≤ 3) l x hsum hgcd
        (fun he ↦ False.elim (hnot_even he))).trans (le_max_left 3 _)

/-- Exact diameter formula `(icgGraph (m * n') D).diam = max 3 ((icgGraph m D).diam + 1)` for all
even `n' > 1` coprime to `m`. -/
theorem diam_icgGraph_mul_coprime_eq_max_three_of_even {m n' : ℕ} [NeZero m] [NeZero n']
    (hm : 2 ≤ m) (hn' : 1 < n') (hcop : Nat.Coprime m n') (heven : Even n') {D : Finset ℕ}
    (hD : D ⊆ m.properDivisors) (hconn : (icgGraph m (D : Set ℕ)).Connected) :
    (icgGraph (m * n') (D : Set ℕ)).diam = max 3 ((icgGraph m (D : Set ℕ)).diam + 1) := by
  apply le_antisymm
  · have hconn' := icgGraph_mul_connected hm hn' hD hconn
    have hodd_m : Odd m := odd_of_coprime_of_even_right hcop heven
    rw [diam_icgGraph_le_iff_forall_dist_zero_le hconn']
    intro l
    have hlift_pair : ∀ {r : ℕ} (hr : 2 ≤ r) (x : Fin r → ℤ),
        (∑ i, x i) ≡ (l.val : ℤ) [ZMOD (m : ℤ)] → (∀ i, Int.gcd (x i) m ∈ (D : Set ℕ)) →
        (icgGraph (m * n') (D : Set ℕ)).dist 0 l ≤ r + 1 := by
      intro r hr x hsum hgcd
      by_cases hpar : (l.val : ℤ) ≡ (r : ℤ) [ZMOD 2]
      · exact (dist_zero_le_of_lift_steps hm hn' hcop hD hr l x hsum hgcd (fun _ ↦ hpar)).trans
          (Nat.le_succ r)
      · rcases r with _ | r₀
        · omega
        · obtain ⟨x₁, hsum₁, hgcd₁⟩ :=
            exists_succ_steps_of_odd (by omega) hodd_m hD x hsum hgcd
          have hpar₁ : (l.val : ℤ) ≡ ((r₀ + 2 : ℕ) : ℤ) [ZMOD 2] := by
            rw [Int.ModEq] at hpar ⊢; omega
          exact dist_zero_le_of_lift_steps hm hn' hcop hD (by omega : 2 ≤ r₀ + 2) l x₁ hsum₁ hgcd₁
            (fun _ ↦ hpar₁)
    set s := (icgGraph m (D : Set ℕ)).dist 0 ((l.val : ℤ) : ZMod m)
    have hs_le_d : s ≤ (icgGraph m (D : Set ℕ)).diam :=
      dist_le_diam (connected_iff_ediam_ne_top.mp hconn)
    by_cases hs2 : 2 ≤ s
    · obtain ⟨x, hsum_zmod, hgcd⟩ :=
        exists_int_steps_eq_dist_of_reachable (hconn 0 ((l.val : ℤ) : ZMod m))
      have hsum : (∑ i, x i) ≡ (l.val : ℤ) [ZMOD (m : ℤ)] :=
        (ZMod.intCast_eq_intCast_iff _ _ m).mp (by simpa using hsum_zmod)
      exact (hlift_pair hs2 x hsum hgcd).trans
        ((Nat.add_le_add_right hs_le_d 1).trans (le_max_right 3 _))
    · obtain ⟨d₀, hd₀_mem, hd₀_dvd_a⟩ := exists_dvd_of_dist_le_one hm hD hconn l.val (by omega)
      have hd₀_dvd_m : d₀ ∣ m := (Nat.mem_properDivisors.mp (hD hd₀_mem)).1
      have hodd_div : Odd (m / d₀) := (Nat.odd_mul.mp (Nat.mul_div_cancel' hd₀_dvd_m ▸ hodd_m)).2
      obtain ⟨y₁, y₂, hmod2, hg₁, hg₂⟩ :=
        exists_two_summands_of_odd_div (by omega) hd₀_dvd_m l.val hd₀_dvd_a hodd_div
      let x : Fin 2 → ℤ := ![(d₀ : ℤ) * y₁, (d₀ : ℤ) * y₂]
      have hsum : (∑ i, x i) ≡ (l.val : ℤ) [ZMOD (m : ℤ)] := by
        simpa [x, Fin.sum_univ_two, mul_add] using hmod2
      have hgcd : ∀ i, Int.gcd (x i) m ∈ (D : Set ℕ) := by
        intro i; fin_cases i <;> simp [x, hg₁, hg₂, hd₀_mem]
      exact (hlift_pair le_rfl x hsum hgcd).trans (le_max_left 3 _)
  · exact max_le (three_le_diam_icgGraph_mul_coprime_of_even hm hn' hcop heven hD hconn)
      (diam_icgGraph_add_one_le_mul_coprime_of_even hm hn' hcop heven hD hconn)

/-- When `2 < (icgGraph m D).diam`, `1 < n'`, and `Nat.Coprime m n'`, extending the modulus from
`m` to `m * n'` increases the diameter by `1` for even `n'` and preserves the diameter for odd
`n'`. -/
theorem diam_icgGraph_mul_coprime_of_two_lt {m n' : ℕ} [NeZero m] [NeZero n'] (hm : 2 ≤ m)
    (hn' : 1 < n') (hcop : Nat.Coprime m n') {D : Finset ℕ} (hD : D ⊆ m.properDivisors)
    (hconn : (icgGraph m (D : Set ℕ)).Connected) (hd : 2 < (icgGraph m (D : Set ℕ)).diam) :
    (icgGraph (m * n') (D : Set ℕ)).diam =
      if Even n' then (icgGraph m (D : Set ℕ)).diam + 1 else (icgGraph m (D : Set ℕ)).diam := by
  split_ifs with heven
  · rw [diam_icgGraph_mul_coprime_eq_max_three_of_even hm hn' hcop heven hD hconn]
    omega
  · have hodd : Odd n' := Nat.not_even_iff_odd.mp heven
    exact le_antisymm
      ((diam_icgGraph_mul_coprime_le_max_three_of_odd hm hn' hcop hodd hD hconn).trans (by omega))
      (diam_icgGraph_le_mul_coprime hm hn' hcop hD hconn)

/-- Even-multiplier specialization of coprime extension when `2 < (icgGraph m D).diam`. -/
theorem diam_icgGraph_mul_coprime_even {m n' : ℕ} [NeZero m] [NeZero n'] (hm : 2 ≤ m)
    (hn' : 1 < n') (hcop : Nat.Coprime m n') (heven : Even n') {D : Finset ℕ}
    (hD : D ⊆ m.properDivisors) (hconn : (icgGraph m (D : Set ℕ)).Connected)
    (hd : 2 < (icgGraph m (D : Set ℕ)).diam) :
    (icgGraph (m * n') (D : Set ℕ)).diam = (icgGraph m (D : Set ℕ)).diam + 1 := by
  rw [diam_icgGraph_mul_coprime_of_two_lt hm hn' hcop hD hconn hd,
    ite_eq_left_iff.mpr fun h ↦ False.elim (h heven)]

/-- Odd-multiplier specialization of coprime extension when `2 < (icgGraph m D).diam`. -/
theorem diam_icgGraph_mul_coprime_odd {m n' : ℕ} [NeZero m] [NeZero n'] (hm : 2 ≤ m)
    (hn' : 1 < n') (hcop : Nat.Coprime m n') (hodd : Odd n') {D : Finset ℕ}
    (hD : D ⊆ m.properDivisors) (hconn : (icgGraph m (D : Set ℕ)).Connected)
    (hd : 2 < (icgGraph m (D : Set ℕ)).diam) :
    (icgGraph (m * n') (D : Set ℕ)).diam = (icgGraph m (D : Set ℕ)).diam := by
  rw [diam_icgGraph_mul_coprime_of_two_lt hm hn' hcop hD hconn hd,
    ite_eq_right_iff.mpr fun heven ↦ False.elim (Nat.not_even_iff_odd.mpr hodd heven)]

/-! ### 3. Complete Integral Circulant Graphs and Even Coprime Extensions -/

/-- With all proper divisors `m.properDivisors` as jump gcd values, `icgGraph m m.properDivisors`
is the complete simple graph on `ZMod m`. -/
theorem icgGraph_properDivisors_eq_top (m : ℕ) [NeZero m] :
    icgGraph m (m.properDivisors : Set ℕ) = ⊤ := by
  ext u v
  simp only [icgGraph_adj, top_adj, Finset.mem_coe, Nat.mem_properDivisors, and_iff_left_iff_imp]
  intro huv
  have hsub : u - v ≠ 0 := sub_ne_zero.mpr huv
  have hpos : 0 < (u - v).val := Nat.pos_of_ne_zero fun h0 ↦ hsub ((ZMod.val_eq_zero _).mp h0)
  exact ⟨Nat.gcd_dvd_right _ _,
    (Nat.le_of_dvd hpos (Nat.gcd_dvd_left _ _)).trans_lt (u - v).val_lt⟩

/-- For `2 ≤ m`, `icgGraph m m.properDivisors` is connected. -/
theorem icgGraph_properDivisors_connected {m : ℕ} [NeZero m] (hm : 2 ≤ m) :
    (icgGraph m (m.properDivisors : Set ℕ)).Connected := by
  refine (icgGraph_connected_iff_gcd_eq_one hm subset_rfl).mpr ?_
  exact Nat.eq_one_of_dvd_one (Finset.gcd_dvd (Nat.mem_properDivisors.mpr ⟨one_dvd m, by omega⟩))

/-- For `2 ≤ m`, the complete integral circulant graph `icgGraph m m.properDivisors` has diameter
`1`. -/
theorem diam_icgGraph_properDivisors {m : ℕ} [NeZero m] (hm : 2 ≤ m) :
    (icgGraph m (m.properDivisors : Set ℕ)).diam = 1 := by
  have hconn := icgGraph_properDivisors_connected hm
  rw [diam_icgGraph_eq_iff hconn 1]
  refine ⟨fun l ↦ ?_, 1, ?_⟩
  · by_cases hl : l = 0
    · subst hl; simp
    · have hadj : (icgGraph m (m.properDivisors : Set ℕ)).Adj 0 l := by
        rw [icgGraph_properDivisors_eq_top, top_adj]; exact Ne.symm hl
      exact (dist_le hadj.toWalk).trans le_rfl
  · let _ : Fact (1 < m) := ⟨by omega⟩
    exact hconn.pos_dist_of_ne zero_ne_one

/-- Whenever `(icgGraph m D).diam = 1`, `Even n'`, and `Nat.Coprime m n'`,
`(icgGraph (m * n') D).diam = 3`. -/
theorem diam_icgGraph_mul_coprime_of_diam_eq_one_of_even {m n' : ℕ} [NeZero m] [NeZero n']
    (hm : 2 ≤ m) (hn' : 1 < n') (hcop : Nat.Coprime m n') (heven : Even n') {D : Finset ℕ}
    (hD : D ⊆ m.properDivisors) (hconn : (icgGraph m (D : Set ℕ)).Connected)
    (hd : (icgGraph m (D : Set ℕ)).diam = 1) :
    (icgGraph (m * n') (D : Set ℕ)).diam = 3 := by
  rw [diam_icgGraph_mul_coprime_eq_max_three_of_even hm hn' hcop heven hD hconn, hd]
  rfl

/-- For `2 ≤ m`, `1 < n'`, `Even n'`, and `Nat.Coprime m n'`,
`(icgGraph (m * n') m.properDivisors).diam = 3`. -/
theorem diam_icgGraph_properDivisors_mul_coprime_of_even {m n' : ℕ} [NeZero m] [NeZero n']
    (hm : 2 ≤ m) (hn' : 1 < n') (hcop : Nat.Coprime m n') (heven : Even n') :
    (icgGraph (m * n') (m.properDivisors : Set ℕ)).diam = 3 :=
  diam_icgGraph_mul_coprime_of_diam_eq_one_of_even hm hn' hcop heven subset_rfl
    (icgGraph_properDivisors_connected hm) (diam_icgGraph_properDivisors hm)

end Papers.arxiv_2307_09081
