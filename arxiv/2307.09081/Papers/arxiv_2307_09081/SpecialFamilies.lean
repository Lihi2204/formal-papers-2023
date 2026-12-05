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

public import Papers.arxiv_2307_09081.CoprimeExtension

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-!
# Low-Diameter Coprime Extensions and Special Maximal-Diameter Families

This module formalizes the odd-multiplier coprime extension characterizations for complete and
diameter-two integral circulant graphs, boundary counterexamples, and the five special
prime-factorization families attaining `r(n)` or `r(n) + 1` in Section 3 of Milan Bašić,
Aleksandar Ilić, and Aleksandar Stamenković, *Maximal diameter of integral circulant graphs*
(`arXiv:2307.09081v1`, `arXiv:2307.09081`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2307_09081.diam_icgGraph_mul_coprime_eq_two_iff_of_odd`,
  `Papers.arxiv_2307_09081.diam_icgGraph_mul_coprime_eq_three_iff_of_odd`,
  `Papers.arxiv_2307_09081.diam_icgGraph_mul_coprime_of_diam_eq_one_of_odd`,
  `Papers.arxiv_2307_09081.diam_icgGraph_properDivisors_mul_coprime_of_odd`,
  `Papers.arxiv_2307_09081.diam_icgGraph_mul_coprime_of_diam_eq_two_of_odd_left`,
  `Papers.arxiv_2307_09081.diam_icgGraph_mul_coprime_eq_two_iff_of_diam_le_two`,
  `Papers.arxiv_2307_09081.diam_icgGraph_mul_coprime_eq_three_iff_of_diam_le_two`: low-diameter
  coprime extension theorems for `diam = 1` and `diam = 2`.
* `Papers.arxiv_2307_09081.diam_icgGraph_odd_prime_pow_one`,
  `Papers.arxiv_2307_09081.diam_icgGraph_prime_mul_pair`: diameter-`2` building blocks on odd
  prime powers `p ^ α` (`2 ≤ α`) and prime products `q₁ * q₂` with jump set `{q₁, q₂}`.
* `Papers.arxiv_2307_09081.diam_icgGraph_odd_semiprime_one`,
  `Papers.arxiv_2307_09081.diam_icgGraph_four_mul_odd_prime_one`,
  `Papers.arxiv_2307_09081.diam_icgGraph_two_mul_odd_semiprime`,
  `Papers.arxiv_2307_09081.diam_icgGraph_two_mul_odd_prime_sq`,
  `Papers.arxiv_2307_09081.diam_icgGraph_two_mul_odd_prime_one`: exact diameters in terms of
  `maxDiamBound` for the five special families `p₁ * p₂`, `4 * p₂`, `2 * p₂ * p₃`, `2 * p₂ ^ 2`,
  and `2 * p₂`.

## Source correspondence

* `elsarticle-template-1-num.tex`, Section 3, Remark 3.5
  (`\label{rem:1}`, lines 987–994, 1057–1067):
  `diam_icgGraph_mul_coprime_of_diam_eq_one_of_odd`,
  `diam_icgGraph_properDivisors_mul_coprime_of_odd`,
  `diam_icgGraph_mul_coprime_of_diam_eq_two_of_odd_left`,
  `diam_icgGraph_mul_coprime_eq_two_iff_of_diam_le_two`,
  `diam_icgGraph_mul_coprime_eq_three_iff_of_diam_le_two`.
* Section 3, unlabeled theorem following Theorem 3.6 (lines 1044–1069):
  `diam_icgGraph_odd_semiprime_one`, `diam_icgGraph_four_mul_odd_prime_one`,
  `diam_icgGraph_two_mul_odd_semiprime`, `diam_icgGraph_two_mul_odd_prime_sq`,
  `diam_icgGraph_two_mul_odd_prime_one`.

## Formalization Notes

In Remark 3.5 (`\label{rem:1}`, lines 989–993 of `arXiv:2307.09081v1`):
1. For the complete integral circulant graph `D = m.properDivisors` and odd `n' > 1` coprime to
   `m`, `(icgGraph (m * n') D).diam = 2` requires `3 ≤ m`; at `m = 2, n' = 3`,
   `(icgGraph 6 {1}).diam = 3` (`counterexample_rem35_complete_two`).
2. For odd `m` with `(icgGraph m D).diam = 2` and `n' > 1` coprime to `m`,
   `(icgGraph (m * n') D).diam` equals `3` when `n'` is even and `2` when `n'` is odd; at
   `m = 9, D = {1}, n' = 5`, `(icgGraph 45 {1}).diam = 2` (`counterexample_rem35_odd_m_odd_n'`).
3. For even `m` with `(icgGraph m D).diam = 2`, the `2`-walk criterion `0 - l₁ - l` ranges over
   all `l₁ : ZMod m` without restricting `l₁.val ≤ l.val`; at `m = 6, D = {1, 2}, n' = 5` and
   `l = 0`, `(icgGraph 30 {1, 2}).diam = 2` whereas `l₁.val ≤ 0` forces `l₁ = 0`, which cannot be
   adjacent to `0` (`counterexample_rem35_even_m_zero`).
-/

public section

namespace Papers.arxiv_2307_09081

open SimpleGraph

/-! ### 1. Odd-Multiplier and Diameter-Two Coprime Extensions -/

private lemma notMem_properDivisors_self {n : ℕ} {D : Finset ℕ} (hD : D ⊆ n.properDivisors) :
    n ∉ (D : Set ℕ) := by
  intro hn
  exact (Nat.mem_properDivisors.mp (hD hn)).2.ne rfl

private lemma odd_of_coprime_even {m n' : ℕ} (hcop : Nat.Coprime m n') (heven : Even n') :
    Odd m := by
  rw [← Nat.not_even_iff_odd]
  intro hm_even
  have h21 : 2 ∣ 1 :=
    hcop.gcd_eq_one ▸ Nat.dvd_gcd (even_iff_two_dvd.mp hm_even) (even_iff_two_dvd.mp heven)
  omega

private lemma adj_add_intCast_of_gcd_mem {m : ℕ} [NeZero m] {D : Finset ℕ}
    (hD : D ⊆ m.properDivisors) (u : ZMod m) {z : ℤ} (hz : Int.gcd z m ∈ (D : Set ℕ)) :
    (icgGraph m (D : Set ℕ)).Adj u (u + (z : ZMod m)) := by
  rw [adj_comm, icgGraph_adj, add_sub_cancel_left, nat_gcd_zmod_intCast]
  refine ⟨fun heq ↦ ?_, hz⟩
  have hz0 : (z : ZMod m) = 0 := by simpa using congrArg (fun w ↦ w - u) heq
  have hg_m : Int.gcd z m = m := by
    rw [← nat_gcd_zmod_intCast (n := m) z, hz0, ZMod.val_zero, Nat.gcd_zero_left]
  exact notMem_properDivisors_self hD (hg_m ▸ hz)

/-- For odd `n' > 1` coprime to `m`, `(icgGraph (m * n') D).diam = 2` if and only if every vertex
`l : ZMod m` admits a length-`2` walk `0 - l₁ - l` in `icgGraph m D`. -/
theorem diam_icgGraph_mul_coprime_eq_two_iff_of_odd {m n' : ℕ} [NeZero m] [NeZero n']
    (hm : 2 ≤ m) (hn' : 1 < n') (hcop : Nat.Coprime m n') (hodd : Odd n') {D : Finset ℕ}
    (hD : D ⊆ m.properDivisors) (hconn : (icgGraph m (D : Set ℕ)).Connected) :
    (icgGraph (m * n') (D : Set ℕ)).diam = 2 ↔
      ∀ l : ZMod m, ∃ l₁ : ZMod m,
        (icgGraph m (D : Set ℕ)).Adj 0 l₁ ∧ (icgGraph m (D : Set ℕ)).Adj l₁ l := by
  have hconn' := icgGraph_mul_connected hm hn' hD hconn
  have hmn'_notMem := notMem_properDivisors_self (subset_properDivisors_mul (by omega) hn' hD)
  constructor
  · intro hdiam u
    by_cases hu0 : u = 0
    · subst hu0
      obtain ⟨d₀, hd₀, _⟩ := exists_dvd_of_dist_le_one hm hD hconn 0 (by simp)
      have hd₀_gcd : Int.gcd (d₀ : ℤ) m ∈ (D : Set ℕ) := by
        rw [Int.gcd_natCast_natCast, Nat.gcd_eq_left (Nat.mem_properDivisors.mp (hD hd₀)).1]
        exact hd₀
      have hadj : (icgGraph m (D : Set ℕ)).Adj 0 (d₀ : ZMod m) := by
        simpa using adj_add_intCast_of_gcd_mem hD 0 hd₀_gcd
      exact ⟨(d₀ : ZMod m), hadj, hadj.symm⟩
    · obtain ⟨a, ha_m, ha_n'⟩ := exists_int_modEq_coprime hcop (u.val : ℤ) 0
      let l : ZMod (m * n') := (a : ZMod (m * n'))
      have hdist_le : (icgGraph (m * n') (D : Set ℕ)).dist 0 l ≤ 2 :=
        (diam_icgGraph_le_iff_forall_dist_zero_le hconn' 2).mp hdiam.le l
      obtain ⟨q, hq2, x, hsum, hgcd⟩ :=
        (dist_zero_le_iff_exists_int_steps hmn'_notMem hconn' l 2).mp hdist_le
      let π : ZMod (m * n') →+* ZMod m := ZMod.castHom (dvd_mul_right m n') (ZMod m)
      have hπl : π l = u := by
        have hmap : π l = (a : ZMod m) := by simp [π, l]
        rw [hmap, (ZMod.intCast_eq_intCast_iff a u.val m).mpr ha_m]
        simp
      rcases q with _ | _ | _ | q
      · rw [Finset.univ_eq_empty, Finset.sum_empty] at hsum
        exact False.elim (hu0 (by simpa [← hπl] using congrArg π hsum.symm))
      · rw [Fin.sum_univ_one] at hsum
        have hmod : x 0 ≡ a [ZMOD ((m * n' : ℕ) : ℤ)] :=
          (ZMod.intCast_eq_intCast_iff (x 0) a (m * n')).mp hsum
        have hn'_dvd_mn' : (n' : ℤ) ∣ ((m * n' : ℕ) : ℤ) := by exact_mod_cast dvd_mul_left n' m
        have hn'_x0 : (n' : ℤ) ∣ x 0 := by
          simpa using ((hmod.of_dvd hn'_dvd_mn').trans ha_n').symm.dvd
        set d₀ := Int.gcd (x 0) ((m * n' : ℕ) : ℤ)
        have hn'_d₀ : n' ∣ d₀ := Int.ofNat_dvd.mp (dvd_gcd hn'_x0 hn'_dvd_mn')
        have hd₀_m : d₀ ∣ m := (Nat.mem_properDivisors.mp (hD (hgcd 0))).1
        have hn'_one : n' ∣ 1 := hcop.gcd_eq_one ▸ Nat.dvd_gcd (hn'_d₀.trans hd₀_m) (dvd_refl n')
        have := Nat.le_of_dvd (by decide) hn'_one
        omega
      · rw [Fin.sum_univ_two] at hsum
        have hsum_m : (x 0 : ZMod m) + (x 1 : ZMod m) = u := by
          simpa [π, hπl] using congrArg π hsum
        have hg0 : Int.gcd (x 0) m ∈ (D : Set ℕ) := by
          rw [(int_gcd_eq_of_mem_mul_coprime (by omega) (by omega) hcop hD (hgcd 0)).1]
          exact hgcd 0
        have hg1 : Int.gcd (x 1) m ∈ (D : Set ℕ) := by
          rw [(int_gcd_eq_of_mem_mul_coprime (by omega) (by omega) hcop hD (hgcd 1)).1]
          exact hgcd 1
        refine ⟨(x 0 : ZMod m), by simpa using adj_add_intCast_of_gcd_mem hD 0 hg0, ?_⟩
        have hadj₁ := adj_add_intCast_of_gcd_mem hD (x 0 : ZMod m) hg1
        rwa [hsum_m] at hadj₁
      · omega
  · intro h2walk
    apply le_antisymm _ (two_le_diam_icgGraph_mul_coprime hm hn' hcop hD hconn)
    have hnot_even : ¬ Even n' := Nat.not_even_iff_odd.mpr hodd
    rw [diam_icgGraph_le_iff_forall_dist_zero_le hconn']
    intro l
    let u : ZMod m := ((l.val : ℤ) : ZMod m)
    obtain ⟨l₁, hadj₀, hadj₁⟩ := h2walk u
    let x : Fin 2 → ℤ := ![(l₁.val : ℤ), ((u - l₁).val : ℤ)]
    have hsum_zmod : (∑ i, (x i : ZMod m)) = u := by simp [x, Fin.sum_univ_two]
    have hsum : (∑ i, x i) ≡ (l.val : ℤ) [ZMOD (m : ℤ)] :=
      (ZMod.intCast_eq_intCast_iff _ _ m).mp (by simpa [u] using hsum_zmod)
    have hgcd : ∀ i, Int.gcd (x i) m ∈ (D : Set ℕ) := by
      intro i
      fin_cases i
      · change Int.gcd (l₁.val : ℤ) m ∈ (D : Set ℕ)
        rw [Int.gcd_natCast_natCast]
        simpa using hadj₀.symm.2
      · change Int.gcd ((u - l₁).val : ℤ) m ∈ (D : Set ℕ)
        rw [Int.gcd_natCast_natCast]
        exact hadj₁.symm.2
    obtain ⟨x', hsum', hgcd'⟩ :=
      exists_lift_steps_mul_coprime hm hn' hcop hD le_rfl x hsum hgcd
        (fun he ↦ False.elim (hnot_even he))
    have hsum'_zmod : (∑ i, (x' i : ZMod (m * n'))) = l := by
      have hcast : ((∑ i, x' i : ℤ) : ZMod (m * n')) = ((l.val : ℤ) : ZMod (m * n')) :=
        (ZMod.intCast_eq_intCast_iff _ _ (m * n')).mpr hsum'
      simpa using hcast
    have hgcd'_mem : ∀ i, Int.gcd (x' i) (m * n') ∈ (D : Set ℕ) := by
      intro i; rw [hgcd' i]; exact hgcd i
    exact (reachable_and_dist_zero_le_of_int_steps hmn'_notMem x' hsum'_zmod hgcd'_mem).2

/-- When `(icgGraph m D).diam ≤ 2` and `Odd n'`, `(icgGraph (m * n') D).diam = 3` if and only if
some vertex `l : ZMod m` fails to admit a length-`2` walk `0 - l₁ - l` in `icgGraph m D`. -/
theorem diam_icgGraph_mul_coprime_eq_three_iff_of_odd {m n' : ℕ} [NeZero m] [NeZero n']
    (hm : 2 ≤ m) (hn' : 1 < n') (hcop : Nat.Coprime m n') (hodd : Odd n') {D : Finset ℕ}
    (hD : D ⊆ m.properDivisors) (hconn : (icgGraph m (D : Set ℕ)).Connected)
    (hd : (icgGraph m (D : Set ℕ)).diam ≤ 2) :
    (icgGraph (m * n') (D : Set ℕ)).diam = 3 ↔
      ¬ ∀ l : ZMod m, ∃ l₁ : ZMod m,
        (icgGraph m (D : Set ℕ)).Adj 0 l₁ ∧ (icgGraph m (D : Set ℕ)).Adj l₁ l := by
  have hge2 := two_le_diam_icgGraph_mul_coprime hm hn' hcop hD hconn
  have hle3 : (icgGraph (m * n') (D : Set ℕ)).diam ≤ 3 :=
    (diam_icgGraph_mul_coprime_le_max_three_of_odd hm hn' hcop hodd hD hconn).trans (by omega)
  rw [← diam_icgGraph_mul_coprime_eq_two_iff_of_odd hm hn' hcop hodd hD hconn]
  omega

/-- For even `m`, `(icgGraph m D).diam ≤ 2`, and `1 < n'` coprime to `m`,
`(icgGraph (m * n') D).diam = 2` if and only if every `l : ZMod m` admits a length-`2` walk
`0 - l₁ - l` in `icgGraph m D`. -/
theorem diam_icgGraph_mul_coprime_eq_two_iff_of_diam_le_two {m n' : ℕ} [NeZero m] [NeZero n']
    (hm : 2 ≤ m) (heven_m : Even m) (hn' : 1 < n') (hcop : Nat.Coprime m n') {D : Finset ℕ}
    (hD : D ⊆ m.properDivisors) (hconn : (icgGraph m (D : Set ℕ)).Connected) :
    (icgGraph (m * n') (D : Set ℕ)).diam = 2 ↔
      ∀ l : ZMod m, ∃ l₁ : ZMod m,
        (icgGraph m (D : Set ℕ)).Adj 0 l₁ ∧ (icgGraph m (D : Set ℕ)).Adj l₁ l :=
  diam_icgGraph_mul_coprime_eq_two_iff_of_odd hm hn' hcop
    (odd_of_coprime_even hcop.symm heven_m) hD hconn

/-- For even `m`, `(icgGraph m D).diam ≤ 2`, and `1 < n'` coprime to `m`,
`(icgGraph (m * n') D).diam = 3` if and only if some `l : ZMod m` admits no length-`2` walk
`0 - l₁ - l` in `icgGraph m D`. -/
theorem diam_icgGraph_mul_coprime_eq_three_iff_of_diam_le_two {m n' : ℕ} [NeZero m] [NeZero n']
    (hm : 2 ≤ m) (heven_m : Even m) (hn' : 1 < n') (hcop : Nat.Coprime m n') {D : Finset ℕ}
    (hD : D ⊆ m.properDivisors) (hconn : (icgGraph m (D : Set ℕ)).Connected)
    (hd : (icgGraph m (D : Set ℕ)).diam ≤ 2) :
    (icgGraph (m * n') (D : Set ℕ)).diam = 3 ↔
      ¬ ∀ l : ZMod m, ∃ l₁ : ZMod m,
        (icgGraph m (D : Set ℕ)).Adj 0 l₁ ∧ (icgGraph m (D : Set ℕ)).Adj l₁ l :=
  diam_icgGraph_mul_coprime_eq_three_iff_of_odd hm hn' hcop
    (odd_of_coprime_even hcop.symm heven_m) hD hconn hd

/-- Whenever `3 ≤ m`, `(icgGraph m D).diam = 1`, `Odd n'`, and `Nat.Coprime m n'`,
`(icgGraph (m * n') D).diam = 2`. -/
theorem diam_icgGraph_mul_coprime_of_diam_eq_one_of_odd {m n' : ℕ} [NeZero m] [NeZero n']
    (hm : 3 ≤ m) (hn' : 1 < n') (hcop : Nat.Coprime m n') (hodd : Odd n') {D : Finset ℕ}
    (hD : D ⊆ m.properDivisors) (hconn : (icgGraph m (D : Set ℕ)).Connected)
    (hd : (icgGraph m (D : Set ℕ)).diam = 1) :
    (icgGraph (m * n') (D : Set ℕ)).diam = 2 := by
  rw [diam_icgGraph_mul_coprime_eq_two_iff_of_odd (by omega) hn' hcop hodd hD hconn]
  have hadj_of_ne : ∀ {u v : ZMod m}, u ≠ v → (icgGraph m (D : Set ℕ)).Adj u v := by
    intro u v huv
    have hpos : 0 < (icgGraph m (D : Set ℕ)).dist u v := hconn.pos_dist_of_ne huv
    have hle : (icgGraph m (D : Set ℕ)).dist u v ≤ 1 :=
      (dist_le_diam (connected_iff_ediam_ne_top.mp hconn)).trans hd.le
    exact dist_eq_one_iff_adj.mp (by omega)
  let u₁ : ZMod m := ((1 : ℕ) : ZMod m)
  let u₂ : ZMod m := ((2 : ℕ) : ZMod m)
  have hu₁_val : u₁.val = 1 := ZMod.val_natCast_of_lt (by omega)
  have hu₂_val : u₂.val = 2 := ZMod.val_natCast_of_lt (by omega)
  have h01 : (0 : ZMod m) ≠ u₁ := fun h ↦ by have := congrArg ZMod.val h; simp [hu₁_val] at this
  have h02 : (0 : ZMod m) ≠ u₂ := fun h ↦ by have := congrArg ZMod.val h; simp [hu₂_val] at this
  have h12 : u₂ ≠ u₁ := fun h ↦ by have := congrArg ZMod.val h; omega
  intro l
  by_cases hl : l = u₁
  · exact ⟨u₂, hadj_of_ne h02, hadj_of_ne (hl ▸ h12)⟩
  · exact ⟨u₁, hadj_of_ne h01, hadj_of_ne (Ne.symm hl)⟩

/-- For `3 ≤ m`, `1 < n'`, `Odd n'`, and `Nat.Coprime m n'`,
`(icgGraph (m * n') m.properDivisors).diam = 2`. -/
theorem diam_icgGraph_properDivisors_mul_coprime_of_odd {m n' : ℕ} [NeZero m] [NeZero n']
    (hm : 3 ≤ m) (hn' : 1 < n') (hcop : Nat.Coprime m n') (hodd : Odd n') :
    (icgGraph (m * n') (m.properDivisors : Set ℕ)).diam = 2 :=
  diam_icgGraph_mul_coprime_of_diam_eq_one_of_odd hm hn' hcop hodd subset_rfl
    (icgGraph_properDivisors_connected (by omega)) (diam_icgGraph_properDivisors (by omega))

/-- For odd `m` with `(icgGraph m D).diam = 2` and `1 < n'` coprime to `m`,
`(icgGraph (m * n') D).diam` equals `3` when `Even n'` and `2` when `Odd n'`. -/
theorem diam_icgGraph_mul_coprime_of_diam_eq_two_of_odd_left {m n' : ℕ} [NeZero m] [NeZero n']
    (hm : 2 ≤ m) (hodd_m : Odd m) (hn' : 1 < n') (hcop : Nat.Coprime m n') {D : Finset ℕ}
    (hD : D ⊆ m.properDivisors) (hconn : (icgGraph m (D : Set ℕ)).Connected)
    (hd : (icgGraph m (D : Set ℕ)).diam = 2) :
    (icgGraph (m * n') (D : Set ℕ)).diam = if Even n' then 3 else 2 := by
  split_ifs with heven
  · rw [diam_icgGraph_mul_coprime_eq_max_three_of_even hm hn' hcop heven hD hconn, hd]
    rfl
  · have hodd_n' : Odd n' := Nat.not_even_iff_odd.mp heven
    rw [diam_icgGraph_mul_coprime_eq_two_iff_of_odd hm hn' hcop hodd_n' hD hconn]
    intro l
    set s := (icgGraph m (D : Set ℕ)).dist 0 l
    have hs_le : s ≤ 2 := (dist_le_diam (connected_iff_ediam_ne_top.mp hconn)).trans hd.le
    by_cases hs2 : s = 2
    · obtain ⟨x, hsum, hgcd⟩ := exists_int_steps_eq_dist_of_reachable (hconn 0 l)
      let e : Fin 2 ≃ Fin s := finCongr hs2.symm
      have hsum2 : (x (e 0) : ZMod m) + (x (e 1) : ZMod m) = l := by
        have heq : (∑ i : Fin 2, (x (e i) : ZMod m)) = ∑ j : Fin s, (x j : ZMod m) :=
          Fintype.sum_equiv e _ _ fun _ ↦ rfl
        rw [Fin.sum_univ_two] at heq
        exact heq.trans hsum
      refine ⟨(x (e 0) : ZMod m),
        by simpa using adj_add_intCast_of_gcd_mem hD 0 (hgcd (e 0)), ?_⟩
      have hadj₂ := adj_add_intCast_of_gcd_mem hD (x (e 0) : ZMod m) (hgcd (e 1))
      rwa [hsum2] at hadj₂
    · have hl_cast : ((l.val : ℤ) : ZMod m) = l := by simp
      have hs1 : (icgGraph m (D : Set ℕ)).dist 0 ((l.val : ℤ) : ZMod m) ≤ 1 := by
        rw [hl_cast]; omega
      obtain ⟨d₀, hd₀_mem, hd₀_dvd⟩ := exists_dvd_of_dist_le_one hm hD hconn l.val hs1
      have hd₀_dvd_m : d₀ ∣ m := (Nat.mem_properDivisors.mp (hD hd₀_mem)).1
      have hodd_div : Odd (m / d₀) := (Nat.odd_mul.mp (Nat.mul_div_cancel' hd₀_dvd_m ▸ hodd_m)).2
      obtain ⟨y₁, y₂, hmod2, hg₁, hg₂⟩ :=
        exists_two_summands_of_odd_div (by omega) hd₀_dvd_m l.val hd₀_dvd hodd_div
      have hsum_zmod : (((d₀ : ℤ) * y₁ : ℤ) : ZMod m) + (((d₀ : ℤ) * y₂ : ℤ) : ZMod m) = l := by
        have hcast := (ZMod.intCast_eq_intCast_iff _ _ m).mpr hmod2
        simpa [mul_add] using hcast
      have hg₁_mem : Int.gcd ((d₀ : ℤ) * y₁) m ∈ (D : Set ℕ) := by rw [hg₁]; exact hd₀_mem
      have hg₂_mem : Int.gcd ((d₀ : ℤ) * y₂) m ∈ (D : Set ℕ) := by rw [hg₂]; exact hd₀_mem
      refine ⟨(((d₀ : ℤ) * y₁ : ℤ) : ZMod m),
        by simpa using adj_add_intCast_of_gcd_mem hD 0 hg₁_mem, ?_⟩
      have hadj₂ := adj_add_intCast_of_gcd_mem hD (((d₀ : ℤ) * y₁ : ℤ) : ZMod m) hg₂_mem
      rwa [hsum_zmod] at hadj₂

/-! ### 2. Prime-Power and Semiprime Building Blocks + Boundary Counterexamples -/

/-- For any odd prime `p > 2` and exponent `2 ≤ α`, the unitary Cayley graph
`icgGraph (p ^ α) {1}` has diameter `2`. -/
theorem diam_icgGraph_odd_prime_pow_one {p α : ℕ} [NeZero p] (hp : p.Prime) (hp_odd : 2 < p)
    (hα : 2 ≤ α) :
    (icgGraph (p ^ α) ({1} : Set ℕ)).diam = 2 := by
  have hp_lt_pow : p < p ^ α := by
    calc
      p = p ^ 1 := (pow_one p).symm
      _ < p ^ α := Nat.pow_lt_pow_right hp.one_lt (by omega)
  have hpow_pos : 0 < p ^ α := by omega
  have hsub : ({1} : Finset ℕ) ⊆ (p ^ α).properDivisors := by
    intro d hd
    rw [Finset.mem_singleton.mp hd]
    exact Nat.mem_properDivisors.mpr ⟨one_dvd _, by omega⟩
  have hconn : (icgGraph (p ^ α) ({1} : Set ℕ)).Connected := by
    simpa using (icgGraph_connected_iff_gcd_eq_one (by omega) hsub).mpr (by simp)
  rw [diam_icgGraph_eq_iff hconn 2]
  refine ⟨fun l ↦ ?_, (p : ZMod (p ^ α)), ?_⟩
  · obtain ⟨y₁, y₂, hy₁, hy₂, hsum⟩ :=
      exists_two_not_dvd_add_eq_of_odd_prime hp hp_odd (l.val : ℤ)
    have hpf : (p ^ α).primeFactors = {p} := by
      rw [Nat.primeFactors_pow p (by omega), hp.primeFactors]
    have hg₁ : Int.gcd y₁ ((p ^ α : ℕ) : ℤ) = 1 := by
      rw [int_gcd_eq_one_iff_forall_primeFactors_not_dvd hpow_pos, hpf]
      intro q hq; rw [Finset.mem_singleton.mp hq]; exact hy₁
    have hg₂ : Int.gcd y₂ ((p ^ α : ℕ) : ℤ) = 1 := by
      rw [int_gcd_eq_one_iff_forall_primeFactors_not_dvd hpow_pos, hpf]
      intro q hq; rw [Finset.mem_singleton.mp hq]; exact hy₂
    have hsum_zmod : (∑ i : Fin 2, (![y₁, y₂] i : ZMod (p ^ α))) = l := by
      rw [Fin.sum_univ_two]
      have hcast : ((y₁ + y₂ : ℤ) : ZMod (p ^ α)) = ((l.val : ℤ) : ZMod (p ^ α)) :=
        congrArg Int.cast hsum
      simpa using hcast
    have hgcd : ∀ i : Fin 2, Int.gcd (![y₁, y₂] i) ((p ^ α : ℕ) : ℤ) ∈ ({1} : Set ℕ) := by
      intro i; fin_cases i
      · exact Set.mem_singleton_iff.mpr hg₁
      · exact Set.mem_singleton_iff.mpr hg₂
    have hnotMem : p ^ α ∉ ({1} : Set ℕ) := by simpa using notMem_properDivisors_self hsub
    exact (reachable_and_dist_zero_le_of_int_steps hnotMem ![y₁, y₂] hsum_zmod hgcd).2
  · have hval_p : ((p : ZMod (p ^ α))).val = p := ZMod.val_natCast_of_lt hp_lt_pow
    refine le_dist_zero_of_forall_lt_int_steps hconn fun q hq x hgcd hsum ↦ ?_
    rcases q with _ | _ | q
    · rw [Finset.univ_eq_empty, Finset.sum_empty] at hsum
      have := congrArg ZMod.val hsum
      simp [hval_p] at this
      omega
    · rw [Fin.sum_univ_one] at hsum
      have hg0 : Nat.gcd (p : ZMod (p ^ α)).val (p ^ α) = 1 := by
        rw [← hsum, nat_gcd_zmod_intCast]
        exact hgcd 0
      rw [hval_p, Nat.gcd_eq_left (dvd_pow_self p (by omega))] at hg0
      omega
    · omega

/-- For any two distinct primes `q₁` and `q₂`, `icgGraph (q₁ * q₂) {q₁, q₂}` is connected and has
diameter `2`. -/
theorem diam_icgGraph_prime_mul_pair {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂] (hq₁ : q₁.Prime)
    (hq₂ : q₂.Prime) (hne : q₁ ≠ q₂) :
    (icgGraph (q₁ * q₂) ({q₁, q₂} : Set ℕ)).diam = 2 := by
  have hprod_ge : 4 ≤ q₁ * q₂ := Nat.mul_le_mul hq₁.two_le hq₂.two_le
  have hcop : Nat.Coprime q₁ q₂ := (Nat.coprime_primes hq₁ hq₂).mpr hne
  have hlt₁ : q₁ < q₁ * q₂ := by
    calc q₁ = q₁ * 1 := (mul_one q₁).symm
      _ < q₁ * q₂ := Nat.mul_lt_mul_of_pos_left hq₂.one_lt hq₁.pos
  have hlt₂ : q₂ < q₁ * q₂ := by
    calc q₂ = 1 * q₂ := (one_mul q₂).symm
      _ < q₁ * q₂ := Nat.mul_lt_mul_of_pos_right hq₁.one_lt hq₂.pos
  have hsub : ({q₁, q₂} : Finset ℕ) ⊆ (q₁ * q₂).properDivisors := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with hd | hd
    · rw [hd]; exact Nat.mem_properDivisors.mpr ⟨dvd_mul_right q₁ q₂, hlt₁⟩
    · rw [hd]; exact Nat.mem_properDivisors.mpr ⟨dvd_mul_left q₂ q₁, hlt₂⟩
  have hconn : (icgGraph (q₁ * q₂) ({q₁, q₂} : Set ℕ)).Connected := by
    have hgcd : ({q₁, q₂} : Finset ℕ).gcd id = 1 :=
      Nat.eq_one_of_dvd_one <|
        hcop.gcd_eq_one ▸ Nat.dvd_gcd (Finset.gcd_dvd (by simp)) (Finset.gcd_dvd (by simp))
    simpa using (icgGraph_connected_iff_gcd_eq_one (by omega) hsub).mpr hgcd
  have hnotMem : q₁ * q₂ ∉ ({q₁, q₂} : Set ℕ) := by simpa using notMem_properDivisors_self hsub
  rw [diam_icgGraph_eq_iff hconn 2]
  refine ⟨fun l ↦ ?_, 1, ?_⟩
  · by_cases h1 : q₁ ∣ l.val
    · by_cases h2 : q₂ ∣ l.val
      · have hdvd : q₁ * q₂ ∣ l.val := hcop.mul_dvd_of_dvd_of_dvd h1 h2
        have hl0 : l = 0 := (ZMod.val_eq_zero l).mp (Nat.eq_zero_of_dvd_of_lt hdvd l.val_lt)
        subst hl0; simp
      · obtain ⟨k, hk⟩ := h1
        have hcop_k : Nat.Coprime k q₂ :=
          (hq₂.coprime_iff_not_dvd.mpr fun h ↦ h2 (hk ▸ dvd_mul_of_dvd_right h q₁)).symm
        have hg : Int.gcd (l.val : ℤ) ((q₁ * q₂ : ℕ) : ℤ) ∈ ({q₁, q₂} : Set ℕ) := by
          rw [Int.gcd_natCast_natCast, hk, Nat.gcd_mul_left, hcop_k.gcd_eq_one, mul_one]
          exact Or.inl rfl
        exact ((reachable_and_dist_zero_le_of_int_steps hnotMem ![(l.val : ℤ)]
          (by simp) (fun i ↦ by fin_cases i; exact hg)).2).trans (by decide)
    · by_cases h2 : q₂ ∣ l.val
      · obtain ⟨k, hk⟩ := h2
        have hcop_k : Nat.Coprime k q₁ :=
          (hq₁.coprime_iff_not_dvd.mpr fun h ↦ h1 (hk ▸ dvd_mul_of_dvd_right h q₂)).symm
        have hg : Int.gcd (l.val : ℤ) ((q₁ * q₂ : ℕ) : ℤ) ∈ ({q₁, q₂} : Set ℕ) := by
          rw [Int.gcd_natCast_natCast, hk, mul_comm q₁ q₂, Nat.gcd_mul_left, hcop_k.gcd_eq_one,
            mul_one]
          exact Or.inr rfl
        exact ((reachable_and_dist_zero_le_of_int_steps hnotMem ![(l.val : ℤ)]
          (by simp) (fun i ↦ by fin_cases i; exact hg)).2).trans (by decide)
      · let a : ℤ := l.val
        let u : ℤ := Nat.gcdA q₁ q₂
        let v : ℤ := Nat.gcdB q₁ q₂
        have hbez : (q₁ : ℤ) * u + (q₂ : ℤ) * v = 1 := by
          have h := Nat.gcd_eq_gcd_ab q₁ q₂
          rw [hcop.gcd_eq_one, Nat.cast_one] at h
          exact h.symm
        let x₁ : ℤ := (q₁ : ℤ) * (u * a)
        let x₂ : ℤ := (q₂ : ℤ) * (v * a)
        have hsum_int : x₁ + x₂ = a := by
          calc x₁ + x₂ = ((q₁ : ℤ) * u + (q₂ : ℤ) * v) * a := by ring
            _ = a := by rw [hbez, one_mul]
        have hnot_q₂ : ¬ (q₂ : ℤ) ∣ u * a := fun hdvd ↦ by
          have hdvd_a : (q₂ : ℤ) ∣ (l.val : ℤ) := by
            change (q₂ : ℤ) ∣ a; rw [← hsum_int]
            exact dvd_add (dvd_mul_of_dvd_right hdvd (q₁ : ℤ)) (dvd_mul_right (q₂ : ℤ) (v * a))
          exact h2 (Int.ofNat_dvd.mp hdvd_a)
        have hnot_q₁ : ¬ (q₁ : ℤ) ∣ v * a := fun hdvd ↦ by
          have hdvd_a : (q₁ : ℤ) ∣ (l.val : ℤ) := by
            change (q₁ : ℤ) ∣ a; rw [← hsum_int]
            exact dvd_add (dvd_mul_right (q₁ : ℤ) (u * a)) (dvd_mul_of_dvd_right hdvd (q₂ : ℤ))
          exact h1 (Int.ofNat_dvd.mp hdvd_a)
        have hg₁ : Int.gcd x₁ ((q₁ * q₂ : ℕ) : ℤ) = q₁ := by
          rw [int_gcd_mul_eq_iff_gcd_div_eq_one (by omega) (dvd_mul_right q₁ q₂), ← Int.natCast_div,
            Nat.mul_div_cancel_left q₂ hq₁.pos,
            int_gcd_eq_one_iff_forall_primeFactors_not_dvd hq₂.pos, hq₂.primeFactors]
          intro r hr; rw [Finset.mem_singleton.mp hr]; exact hnot_q₂
        have hg₂ : Int.gcd x₂ ((q₁ * q₂ : ℕ) : ℤ) = q₂ := by
          rw [int_gcd_mul_eq_iff_gcd_div_eq_one (by omega) (dvd_mul_left q₂ q₁), ← Int.natCast_div,
            Nat.mul_div_cancel q₁ hq₂.pos,
            int_gcd_eq_one_iff_forall_primeFactors_not_dvd hq₁.pos, hq₁.primeFactors]
          intro r hr; rw [Finset.mem_singleton.mp hr]; exact hnot_q₁
        have hsum_zmod : (∑ i : Fin 2, (![x₁, x₂] i : ZMod (q₁ * q₂))) = l := by
          rw [Fin.sum_univ_two]
          have hcast : ((x₁ + x₂ : ℤ) : ZMod (q₁ * q₂)) = (a : ZMod (q₁ * q₂)) :=
            congrArg Int.cast hsum_int
          simpa [a] using hcast
        have hgcd : ∀ i : Fin 2,
            Int.gcd (![x₁, x₂] i) ((q₁ * q₂ : ℕ) : ℤ) ∈ ({q₁, q₂} : Set ℕ) := by
          intro i; fin_cases i
          · exact Or.inl hg₁
          · exact Or.inr hg₂
        exact (reachable_and_dist_zero_le_of_int_steps hnotMem ![x₁, x₂] hsum_zmod hgcd).2
  · let _ : Fact (1 < q₁ * q₂) := ⟨by omega⟩
    have hval1 : ((1 : ZMod (q₁ * q₂))).val = 1 := ZMod.val_one (q₁ * q₂)
    refine le_dist_zero_of_forall_lt_int_steps hconn fun q hq x hgcd hsum ↦ ?_
    rcases q with _ | _ | q
    · rw [Finset.univ_eq_empty, Finset.sum_empty] at hsum
      exact zero_ne_one hsum
    · rw [Fin.sum_univ_one] at hsum
      have hg0 := hgcd 0
      rw [← nat_gcd_zmod_intCast (n := q₁ * q₂) (x 0), hsum, hval1, Nat.gcd_one_left] at hg0
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg0
      have := hq₁.two_le; have := hq₂.two_le; omega
    · omega

/-- At `m = 2` and `n' = 3`, `icgGraph 2 (2).properDivisors` is complete (`diam = 1`), `Odd 3`,
and `Nat.Coprime 2 3`, yet `(icgGraph 6 (2).properDivisors).diam = 3` rather than `2`. -/
theorem counterexample_rem35_complete_two :
    (icgGraph 2 ((2 : ℕ).properDivisors : Set ℕ)).diam = 1 ∧
      Odd 3 ∧ Nat.Coprime 2 3 ∧
      (icgGraph (2 * 3) ((2 : ℕ).properDivisors : Set ℕ)).diam = 3 := by
  have h1 : (icgGraph 2 ((2 : ℕ).properDivisors : Set ℕ)).diam = 1 :=
    diam_icgGraph_properDivisors le_rfl
  refine ⟨h1, by decide, by decide, ?_⟩
  rw [diam_icgGraph_mul_coprime_eq_three_iff_of_diam_le_two le_rfl (by decide) (by decide)
    (by decide) subset_rfl (icgGraph_properDivisors_connected le_rfl) (by omega)]
  intro hall
  obtain ⟨l₁, hadj₀, hadj₁⟩ := hall 1
  fin_cases l₁
  · exact hadj₀.ne rfl
  · exact hadj₁.ne rfl

/-- At `m = 9`, `D = {1}`, and `n' = 5`, `Odd 9`, `Odd 5`, `Nat.Coprime 9 5`, and
`(icgGraph 9 {1}).diam = 2`, while `(icgGraph 45 {1}).diam = 2` rather than `3`. -/
theorem counterexample_rem35_odd_m_odd_n' :
    Odd 9 ∧ Odd 5 ∧ Nat.Coprime 9 5 ∧
      ({1} : Finset ℕ) ⊆ (9 : ℕ).properDivisors ∧
      (icgGraph 9 ({1} : Set ℕ)).Connected ∧
      (icgGraph 9 ({1} : Set ℕ)).diam = 2 ∧
      (icgGraph (9 * 5) ({1} : Set ℕ)).diam = 2 := by
  have hsub : ({1} : Finset ℕ) ⊆ (9 : ℕ).properDivisors := by decide
  have hconn' : (icgGraph 9 (({1} : Finset ℕ) : Set ℕ)).Connected :=
    (icgGraph_connected_iff_gcd_eq_one (by decide) hsub).mpr (by decide)
  have hconn : (icgGraph 9 ({1} : Set ℕ)).Connected := by simpa using hconn'
  have hd9 : (icgGraph 9 ({1} : Set ℕ)).diam = 2 := by
    rw [diam_icgGraph_congr (by decide : 9 = 3 ^ 2)]
    exact diam_icgGraph_odd_prime_pow_one Nat.prime_three (by decide) le_rfl
  have hd9' : (icgGraph 9 (({1} : Finset ℕ) : Set ℕ)).diam = 2 := by simpa using hd9
  refine ⟨by decide, by decide, by decide, hsub, hconn, hd9, ?_⟩
  have hd45 := diam_icgGraph_mul_coprime_of_diam_eq_two_of_odd_left (m := 9) (n' := 5)
    (by decide) (by decide) (by decide) (by decide) hsub hconn' hd9'
  rw [ite_eq_right_iff.mpr fun h ↦ False.elim ((by decide : ¬ Even 5) h)] at hd45
  simpa using hd45

/-- At `m = 6`, `D = {1, 2}`, and `n' = 5`, both `icgGraph 6 {1, 2}` and `icgGraph 30 {1, 2}`
have diameter `2`, whereas at `l = 0` no intermediate vertex `l₁ : ZMod 6` with `l₁.val ≤ 0` can
be adjacent to `0`. -/
theorem counterexample_rem35_even_m_zero :
    Even 6 ∧ Nat.Coprime 6 5 ∧
      ({1, 2} : Finset ℕ) ⊆ (6 : ℕ).properDivisors ∧
      (icgGraph 6 ({1, 2} : Set ℕ)).Connected ∧
      (icgGraph 6 ({1, 2} : Set ℕ)).diam = 2 ∧
      (icgGraph (6 * 5) ({1, 2} : Set ℕ)).diam = 2 ∧
      ¬ ∃ l₁ : ZMod 6, l₁.val ≤ (0 : ZMod 6).val ∧
        (icgGraph 6 ({1, 2} : Set ℕ)).Adj 0 l₁ ∧
        (icgGraph 6 ({1, 2} : Set ℕ)).Adj l₁ 0 := by
  have hsub : ({1, 2} : Finset ℕ) ⊆ (6 : ℕ).properDivisors := by decide
  have hconn' : (icgGraph 6 (({1, 2} : Finset ℕ) : Set ℕ)).Connected :=
    (icgGraph_connected_iff_gcd_eq_one (by decide) hsub).mpr (by decide)
  have hconn : (icgGraph 6 ({1, 2} : Set ℕ)).Connected := by simpa using hconn'
  have h2walk : ∀ l : ZMod 6, ∃ l₁ : ZMod 6,
      (icgGraph 6 ({1, 2} : Set ℕ)).Adj 0 l₁ ∧ (icgGraph 6 ({1, 2} : Set ℕ)).Adj l₁ l := by
    have hdec : ∀ l : ZMod 6, ∃ l₁ : ZMod 6,
        ((0 : ZMod 6) ≠ l₁ ∧ (Nat.gcd (0 - l₁).val 6 = 1 ∨ Nat.gcd (0 - l₁).val 6 = 2)) ∧
          (l₁ ≠ l ∧ (Nat.gcd (l₁ - l).val 6 = 1 ∨ Nat.gcd (l₁ - l).val 6 = 2)) := by decide
    intro l
    obtain ⟨l₁, h0, hl⟩ := hdec l
    exact ⟨l₁, by simpa [icgGraph_adj] using h0, by simpa [icgGraph_adj] using hl⟩
  have hd6 : (icgGraph 6 ({1, 2} : Set ℕ)).diam = 2 := by
    rw [diam_icgGraph_eq_iff hconn 2]
    refine ⟨fun l ↦ ?_, 3, ?_⟩
    · obtain ⟨l₁, hadj₀, hadj₁⟩ := h2walk l
      exact (dist_le (hadj₀.toWalk.append hadj₁.toWalk)).trans (by simp)
    · refine le_dist_zero_of_forall_lt_int_steps hconn fun q hq x hgcd hsum ↦ ?_
      rcases q with _ | _ | q
      · rw [Finset.univ_eq_empty, Finset.sum_empty] at hsum
        exact (by decide : (0 : ZMod 6) ≠ 3) hsum
      · rw [Fin.sum_univ_one] at hsum
        have hg := hgcd 0
        rw [← nat_gcd_zmod_intCast (n := 6) (x 0), hsum] at hg
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
        exact (by decide : ¬ (Nat.gcd (3 : ZMod 6).val 6 = 1 ∨
          Nat.gcd (3 : ZMod 6).val 6 = 2)) hg
      · omega
  have hd30' : (icgGraph (6 * 5) (({1, 2} : Finset ℕ) : Set ℕ)).diam = 2 := by
    refine (diam_icgGraph_mul_coprime_eq_two_iff_of_diam_le_two (by decide) (by decide)
      (by decide) (by decide) hsub hconn').mpr ?_
    simpa using h2walk
  have hd30 : (icgGraph (6 * 5) ({1, 2} : Set ℕ)).diam = 2 := by simpa using hd30'
  refine ⟨by decide, by decide, hsub, hconn, hd6, hd30, ?_⟩
  rintro ⟨l₁, hl₁_le, hadj₀, _⟩
  have hl₁_zero : l₁ = 0 := (ZMod.val_eq_zero l₁).mp (by simpa using hl₁_le)
  subst hl₁_zero
  exact hadj₀.ne rfl

/-! ### 3. Special Maximal-Diameter Families -/

private lemma coprime_two_of_odd_prime {p : ℕ} (hp : p.Prime) (hp_odd : 2 < p) :
    Nat.Coprime 2 p :=
  Nat.prime_two.coprime_iff_not_dvd.mpr fun h ↦ by
    rcases hp.eq_one_or_self_of_dvd 2 h with h1 | h2 <;> omega

private lemma diam_two_mul_eq_three_of_diam_le_two {m : ℕ} [NeZero m] (hm : 2 ≤ m)
    (hcop : Nat.Coprime m 2) {D : Finset ℕ} (hD : D ⊆ m.properDivisors)
    (hconn : (icgGraph m (D : Set ℕ)).Connected) (hd : (icgGraph m (D : Set ℕ)).diam ≤ 2) :
    (icgGraph (2 * m) (D : Set ℕ)).diam = 3 := by
  rw [diam_icgGraph_congr (Nat.mul_comm 2 m),
    diam_icgGraph_mul_coprime_eq_max_three_of_even hm (by decide) hcop (by decide) hD hconn]
  omega

private lemma diam_two_mul_of_one_mem_subset {m : ℕ} [NeZero m] (hm : 2 ≤ m)
    (hcop : Nat.Coprime m 2) (hd_one : (icgGraph m ({1} : Set ℕ)).diam = 2) {E : Finset ℕ}
    (h1E : 1 ∈ E) (hE_sub : E ⊆ m.properDivisors) :
    (icgGraph (2 * m) (E : Set ℕ)).diam = 3 := by
  have hsub1 : ({1} : Finset ℕ) ⊆ m.properDivisors := Finset.singleton_subset_iff.mpr (hE_sub h1E)
  have hconn1 : (icgGraph m ({1} : Set ℕ)).Connected := by
    simpa using (icgGraph_connected_iff_gcd_eq_one hm hsub1).mpr (by simp)
  have hE_conn : (icgGraph m (E : Set ℕ)).Connected :=
    (icgGraph_connected_iff_gcd_eq_one hm hE_sub).mpr
      (Nat.eq_one_of_dvd_one (Finset.gcd_dvd h1E))
  have hsub_set : ({1} : Set ℕ) ⊆ (E : Set ℕ) := by
    intro x hx; rw [Set.mem_singleton_iff.mp hx]; exact h1E
  exact diam_two_mul_eq_three_of_diam_le_two hm hcop hE_sub hE_conn
    ((diam_icgGraph_le_of_subset hsub_set hconn1).trans hd_one.le)

/-- For any odd primes `p₁` and `p₂` (equal or distinct), `maxDiamBound (p₁ * p₂) = 2` and
`(icgGraph (p₁ * p₂) {1}).diam = maxDiamBound (p₁ * p₂)`. -/
theorem diam_icgGraph_odd_semiprime_one {p₁ p₂ : ℕ} [NeZero p₁] [NeZero p₂] (hp₁ : p₁.Prime)
    (hp₂ : p₂.Prime) (hp₁_odd : 2 < p₁) (hp₂_odd : 2 < p₂) :
    (icgGraph (p₁ * p₂) ({1} : Set ℕ)).diam = maxDiamBound (p₁ * p₂) ∧
      maxDiamBound (p₁ * p₂) = 2 := by
  by_cases hne : p₁ = p₂
  · subst hne
    have hr : maxDiamBound (p₁ * p₁) = 2 := by
      rw [← sq]
      exact maxDiamBound_prime_pow_of_one_lt hp₁ (by decide)
    refine ⟨?_, hr⟩
    rw [hr, diam_icgGraph_congr (sq p₁).symm]
    exact diam_icgGraph_odd_prime_pow_one hp₁ hp₁_odd le_rfl
  · have hcop : Nat.Coprime p₁ p₂ := (Nat.coprime_primes hp₁ hp₂).mpr hne
    have hr : maxDiamBound (p₁ * p₂) = 2 := by
      rw [maxDiamBound_coprime_mul hcop hp₁.ne_zero hp₂.ne_zero, maxDiamBound_prime hp₁,
        maxDiamBound_prime hp₂]
    have hodd₂ : Odd p₂ := hp₂.odd_of_ne_two (by omega)
    refine ⟨?_, hr⟩
    have hd := diam_icgGraph_properDivisors_mul_coprime_of_odd (m := p₁) (n' := p₂)
      (by omega) hp₂.one_lt hcop hodd₂
    rw [hp₁.properDivisors] at hd
    rw [hr]
    simpa using hd

/-- For any odd prime `p₂ > 2`, `maxDiamBound (4 * p₂) = 3` and
`(icgGraph (4 * p₂) {1}).diam = maxDiamBound (4 * p₂)`. -/
theorem diam_icgGraph_four_mul_odd_prime_one {p₂ : ℕ} [NeZero p₂] (hp₂ : p₂.Prime)
    (hp₂_odd : 2 < p₂) :
    (icgGraph (4 * p₂) ({1} : Set ℕ)).diam = maxDiamBound (4 * p₂) ∧
      maxDiamBound (4 * p₂) = 3 := by
  have hcop : Nat.Coprime 4 p₂ := (coprime_two_of_odd_prime hp₂ hp₂_odd).pow_left 2
  have hr : maxDiamBound (4 * p₂) = 3 := by
    have h4 : maxDiamBound 4 = 2 :=
      maxDiamBound_prime_pow_of_one_lt (p := 2) (α := 2) Nat.prime_two (by decide)
    rw [maxDiamBound_coprime_mul hcop (by decide) hp₂.ne_zero, h4, maxDiamBound_prime hp₂]
  refine ⟨?_, hr⟩
  rw [hr, diam_icgGraph_congr (Nat.mul_comm 4 p₂)]
  have hd := diam_icgGraph_properDivisors_mul_coprime_of_even (m := p₂) (n' := 4)
    (by omega) (by decide) hcop.symm (by decide)
  rw [hp₂.properDivisors] at hd
  simpa using hd

/-- For distinct odd primes `p₂, p₃ > 2` and any jump set
`D ∈ {{1}, {1, p₂}, {2, p₂}, {p₂, p₃}, {1, p₂, p₃}}`, `maxDiamBound (2 * p₂ * p₃) = 3` and
`(icgGraph (2 * p₂ * p₃) D).diam = maxDiamBound (2 * p₂ * p₃)`. -/
theorem diam_icgGraph_two_mul_odd_semiprime {p₂ p₃ : ℕ} [NeZero p₂] [NeZero p₃]
    (hp₂ : p₂.Prime) (hp₃ : p₃.Prime) (hp₂_odd : 2 < p₂) (hp₃_odd : 2 < p₃)
    (hne : p₂ ≠ p₃) {D : Finset ℕ}
    (hD : D ∈ ({{1}, {1, p₂}, {2, p₂}, {p₂, p₃}, {1, p₂, p₃}} : Set (Finset ℕ))) :
    (icgGraph (2 * p₂ * p₃) (D : Set ℕ)).diam = maxDiamBound (2 * p₂ * p₃) ∧
      maxDiamBound (2 * p₂ * p₃) = 3 := by
  have hcop23 : Nat.Coprime p₂ p₃ := (Nat.coprime_primes hp₂ hp₃).mpr hne
  have hcop2_2 : Nat.Coprime 2 p₂ := coprime_two_of_odd_prime hp₂ hp₂_odd
  have hcop2_3 : Nat.Coprime 2 p₃ := coprime_two_of_odd_prime hp₃ hp₃_odd
  have hcop_2p2_p3 : Nat.Coprime (2 * p₂) p₃ := hcop2_3.mul_left hcop23
  have hcop_p2p3_2 : Nat.Coprime (p₂ * p₃) 2 := (hcop2_2.mul_right hcop2_3).symm
  have hr : maxDiamBound (2 * p₂ * p₃) = 3 := by
    rw [maxDiamBound_coprime_mul hcop_2p2_p3 (by omega) hp₃.ne_zero,
      maxDiamBound_coprime_mul hcop2_2 (by decide) hp₂.ne_zero, maxDiamBound_prime Nat.prime_two,
      maxDiamBound_prime hp₂, maxDiamBound_prime hp₃]
  refine ⟨?_, hr⟩
  rw [hr]
  have hp2_lt : p₂ < p₂ * p₃ := by
    calc p₂ = p₂ * 1 := (mul_one p₂).symm
      _ < p₂ * p₃ := Nat.mul_lt_mul_of_pos_left hp₃.one_lt hp₂.pos
  have hp3_lt : p₃ < p₂ * p₃ := by
    calc p₃ = 1 * p₃ := (one_mul p₃).symm
      _ < p₂ * p₃ := Nat.mul_lt_mul_of_pos_right hp₂.one_lt hp₃.pos
  have h1_prop : 1 ∈ (p₂ * p₃).properDivisors :=
    Nat.mem_properDivisors.mpr ⟨one_dvd _, by omega⟩
  have hp2_prop : p₂ ∈ (p₂ * p₃).properDivisors :=
    Nat.mem_properDivisors.mpr ⟨dvd_mul_right p₂ p₃, hp2_lt⟩
  have hp3_prop : p₃ ∈ (p₂ * p₃).properDivisors :=
    Nat.mem_properDivisors.mpr ⟨dvd_mul_left p₃ p₂, hp3_lt⟩
  have hd_semi_one : (icgGraph (p₂ * p₃) ({1} : Set ℕ)).diam = 2 := by
    have h := (diam_icgGraph_odd_semiprime_one hp₂ hp₃ hp₂_odd hp₃_odd).1
    rw [(diam_icgGraph_odd_semiprime_one hp₂ hp₃ hp₂_odd hp₃_odd).2] at h
    exact h
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hD
  rcases hD with rfl | rfl | rfl | rfl | rfl
  · rw [diam_icgGraph_congr (by ring : 2 * p₂ * p₃ = 2 * (p₂ * p₃))]
    exact diam_two_mul_of_one_mem_subset (by omega) hcop_p2p3_2 hd_semi_one (by simp)
      (Finset.singleton_subset_iff.mpr h1_prop)
  · rw [diam_icgGraph_congr (by ring : 2 * p₂ * p₃ = 2 * (p₂ * p₃))]
    refine diam_two_mul_of_one_mem_subset (by omega) hcop_p2p3_2 hd_semi_one (by simp) fun x hx ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  · have hsub_2p2 : ({2, p₂} : Finset ℕ) ⊆ (2 * p₂).properDivisors := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with hx | hx
      · rw [hx]; exact Nat.mem_properDivisors.mpr ⟨dvd_mul_right 2 p₂, by omega⟩
      · rw [hx]; exact Nat.mem_properDivisors.mpr ⟨dvd_mul_left p₂ 2, by omega⟩
    have hgcd_2p2 : ({2, p₂} : Finset ℕ).gcd id = 1 :=
      Nat.eq_one_of_dvd_one <|
        hcop2_2.gcd_eq_one ▸ Nat.dvd_gcd (Finset.gcd_dvd (by simp)) (Finset.gcd_dvd (by simp))
    have hconn_2p2 : (icgGraph (2 * p₂) (({2, p₂} : Finset ℕ) : Set ℕ)).Connected :=
      (icgGraph_connected_iff_gcd_eq_one (by omega) hsub_2p2).mpr hgcd_2p2
    have hd_2p2 : (icgGraph (2 * p₂) (({2, p₂} : Finset ℕ) : Set ℕ)).diam ≤ 2 := by
      have hd := diam_icgGraph_prime_mul_pair Nat.prime_two hp₂ (by omega)
      simpa using hd.le
    have hd3 := (diam_icgGraph_mul_coprime_eq_three_iff_of_diam_le_two (by omega)
      (even_two_mul p₂) hp₃.one_lt hcop_2p2_p3 hsub_2p2 hconn_2p2 hd_2p2).mpr
    suffices hno : ¬ ∀ l : ZMod (2 * p₂), ∃ l₁ : ZMod (2 * p₂),
        (icgGraph (2 * p₂) (({2, p₂} : Finset ℕ) : Set ℕ)).Adj 0 l₁ ∧
          (icgGraph (2 * p₂) (({2, p₂} : Finset ℕ) : Set ℕ)).Adj l₁ l by
      simpa using hd3 hno
    intro hall
    obtain ⟨l₁, hadj₀, hadj₁⟩ := hall (p₂ : ZMod (2 * p₂))
    have hp₂_val : ((p₂ : ZMod (2 * p₂))).val = p₂ := ZMod.val_natCast_of_lt (by omega)
    have honly_p₂ : ∀ s : ZMod (2 * p₂), s ≠ 0 → Nat.gcd s.val (2 * p₂) = p₂ →
        s = (p₂ : ZMod (2 * p₂)) := by
      intro s hs0 hg
      have hs_pos : 0 < s.val := Nat.pos_of_ne_zero fun h0 ↦ hs0 ((ZMod.val_eq_zero s).mp h0)
      have hs_lt : s.val < 2 * p₂ := s.val_lt
      have hdvd_s : p₂ ∣ s.val := by
        have h := Nat.gcd_dvd_left s.val (2 * p₂)
        rwa [hg] at h
      obtain ⟨k, hk⟩ := hdvd_s
      have hk1 : k = 1 := by
        rcases k with _ | _ | k
        · rw [Nat.mul_zero] at hk; exact absurd hk hs_pos.ne'
        · rfl
        · exfalso
          have hge : 2 * p₂ ≤ s.val := by
            rw [hk, mul_comm 2 p₂]
            exact Nat.mul_le_mul_left p₂ (by omega)
          exact not_lt_of_ge hge hs_lt
      apply ZMod.val_injective
      rw [hk, hk1, mul_one, hp₂_val]
    have hg0 : Nat.gcd l₁.val (2 * p₂) = 2 ∨ Nat.gcd l₁.val (2 * p₂) = p₂ := by
      simpa using hadj₀.symm.2
    have hg1 : Nat.gcd ((p₂ : ZMod (2 * p₂)) - l₁).val (2 * p₂) = 2 ∨
        Nat.gcd ((p₂ : ZMod (2 * p₂)) - l₁).val (2 * p₂) = p₂ := by
      simpa using hadj₁.symm.2
    rcases hg0 with hg0_2 | hg0_p
    · rcases hg1 with hg1_2 | hg1_p
      · obtain ⟨a, ha⟩ := hg0_2 ▸ Nat.gcd_dvd_left l₁.val (2 * p₂)
        obtain ⟨b, hb⟩ := hg1_2 ▸ Nat.gcd_dvd_left ((p₂ : ZMod (2 * p₂)) - l₁).val (2 * p₂)
        have hsum_zmod : ((l₁.val : ℤ) : ZMod (2 * p₂)) +
            ((((p₂ : ZMod (2 * p₂)) - l₁).val : ℤ) : ZMod (2 * p₂)) = (p₂ : ZMod (2 * p₂)) := by
          simp
        have hmod : (l₁.val : ℤ) + (((p₂ : ZMod (2 * p₂)) - l₁).val : ℤ) ≡ (p₂ : ℤ)
            [ZMOD ((2 * p₂ : ℕ) : ℤ)] :=
          (ZMod.intCast_eq_intCast_iff _ _ (2 * p₂)).mp (by simp)
        obtain ⟨c, hc⟩ := Int.modEq_iff_dvd.mp hmod
        have h2_int : (2 : ℤ) ∣ (p₂ : ℤ) := by
          refine ⟨(a : ℤ) + (b : ℤ) + (p₂ : ℤ) * c, ?_⟩
          have ha' : (l₁.val : ℤ) = 2 * (a : ℤ) := by exact_mod_cast ha
          have hb' : (((p₂ : ZMod (2 * p₂)) - l₁).val : ℤ) = 2 * (b : ℤ) := by exact_mod_cast hb
          rw [Nat.cast_mul, Nat.cast_ofNat] at hc
          calc (p₂ : ℤ)
              = ((p₂ : ℤ) - ((l₁.val : ℤ) + (((p₂ : ZMod (2 * p₂)) - l₁).val : ℤ))) +
                  (l₁.val : ℤ) + (((p₂ : ZMod (2 * p₂)) - l₁).val : ℤ) := by ring
            _ = 2 * (p₂ : ℤ) * c + 2 * (a : ℤ) + 2 * (b : ℤ) := by rw [hc, ha', hb']
            _ = 2 * ((a : ℤ) + (b : ℤ) + (p₂ : ℤ) * c) := by ring
        rcases hp₂.eq_one_or_self_of_dvd 2 (Int.ofNat_dvd.mp h2_int) with h | h <;> omega
      · have hsub_ne : (p₂ : ZMod (2 * p₂)) - l₁ ≠ 0 := sub_ne_zero.mpr hadj₁.symm.ne
        have heq := honly_p₂ _ hsub_ne hg1_p
        have hl₁0 : l₁ = 0 := by
          have := congrArg (fun z ↦ (p₂ : ZMod (2 * p₂)) - z) heq
          simpa using this
        exact hadj₀.ne hl₁0.symm
    · exact hadj₁.ne (honly_p₂ l₁ hadj₀.ne.symm hg0_p)
  · have hsub_pp : ({p₂, p₃} : Finset ℕ) ⊆ (p₂ * p₃).properDivisors := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hgcd_pp : ({p₂, p₃} : Finset ℕ).gcd id = 1 :=
      Nat.eq_one_of_dvd_one <|
        hcop23.gcd_eq_one ▸ Nat.dvd_gcd (Finset.gcd_dvd (by simp)) (Finset.gcd_dvd (by simp))
    have hconn_pp : (icgGraph (p₂ * p₃) (({p₂, p₃} : Finset ℕ) : Set ℕ)).Connected :=
      (icgGraph_connected_iff_gcd_eq_one (by omega) hsub_pp).mpr hgcd_pp
    have hd_pp : (icgGraph (p₂ * p₃) (({p₂, p₃} : Finset ℕ) : Set ℕ)).diam ≤ 2 := by
      have hd := diam_icgGraph_prime_mul_pair hp₂ hp₃ hne
      simpa using hd.le
    rw [diam_icgGraph_congr (by ring : 2 * p₂ * p₃ = 2 * (p₂ * p₃))]
    have hres := diam_two_mul_eq_three_of_diam_le_two (by omega) hcop_p2p3_2 hsub_pp hconn_pp hd_pp
    simpa using hres
  · rw [diam_icgGraph_congr (by ring : 2 * p₂ * p₃ = 2 * (p₂ * p₃))]
    refine diam_two_mul_of_one_mem_subset (by omega) hcop_p2p3_2 hd_semi_one (by simp) fun x hx ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption

/-- For any odd prime `p₂ > 2` and `D ∈ {{1}, {1, p₂}}`, `maxDiamBound (2 * p₂ ^ 2) = 3` and
`(icgGraph (2 * p₂ ^ 2) D).diam = maxDiamBound (2 * p₂ ^ 2)`. -/
theorem diam_icgGraph_two_mul_odd_prime_sq {p₂ : ℕ} [NeZero p₂] (hp₂ : p₂.Prime)
    (hp₂_odd : 2 < p₂) {D : Finset ℕ} (hD : D ∈ ({{1}, {1, p₂}} : Set (Finset ℕ))) :
    (icgGraph (2 * p₂ ^ 2) (D : Set ℕ)).diam = maxDiamBound (2 * p₂ ^ 2) ∧
      maxDiamBound (2 * p₂ ^ 2) = 3 := by
  have hcop2 : Nat.Coprime 2 (p₂ ^ 2) := (coprime_two_of_odd_prime hp₂ hp₂_odd).pow_right 2
  have hr : maxDiamBound (2 * p₂ ^ 2) = 3 := by
    rw [maxDiamBound_coprime_mul hcop2 (by decide) (pow_ne_zero 2 hp₂.ne_zero),
      maxDiamBound_prime Nat.prime_two, maxDiamBound_prime_pow_of_one_lt hp₂ (by decide)]
  refine ⟨?_, hr⟩
  rw [hr]
  have hp_lt_sq : p₂ < p₂ ^ 2 := by
    calc p₂ = p₂ * 1 := (mul_one p₂).symm
      _ < p₂ * p₂ := Nat.mul_lt_mul_of_pos_left hp₂.one_lt hp₂.pos
      _ = p₂ ^ 2 := (sq p₂).symm
  have h1_prop : 1 ∈ (p₂ ^ 2).properDivisors :=
    Nat.mem_properDivisors.mpr ⟨one_dvd _, by omega⟩
  have hp_prop : p₂ ∈ (p₂ ^ 2).properDivisors :=
    Nat.mem_properDivisors.mpr ⟨dvd_pow_self p₂ (by decide), hp_lt_sq⟩
  have hd_sq_one : (icgGraph (p₂ ^ 2) ({1} : Set ℕ)).diam = 2 :=
    diam_icgGraph_odd_prime_pow_one hp₂ hp₂_odd le_rfl
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hD
  rcases hD with rfl | rfl
  · exact diam_two_mul_of_one_mem_subset (by omega) hcop2.symm hd_sq_one (by simp)
      (Finset.singleton_subset_iff.mpr h1_prop)
  · refine diam_two_mul_of_one_mem_subset (by omega) hcop2.symm hd_sq_one (by simp) fun x hx ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption

/-- For any odd prime `p₂ > 2`, `maxDiamBound (2 * p₂) = 2` and
`(icgGraph (2 * p₂) {1}).diam = maxDiamBound (2 * p₂) + 1 = 3`. -/
theorem diam_icgGraph_two_mul_odd_prime_one {p₂ : ℕ} [NeZero p₂] (hp₂ : p₂.Prime)
    (hp₂_odd : 2 < p₂) :
    (icgGraph (2 * p₂) ({1} : Set ℕ)).diam = maxDiamBound (2 * p₂) + 1 ∧
      maxDiamBound (2 * p₂) = 2 := by
  have hcop : Nat.Coprime 2 p₂ := coprime_two_of_odd_prime hp₂ hp₂_odd
  have hr : maxDiamBound (2 * p₂) = 2 := by
    rw [maxDiamBound_coprime_mul hcop (by decide) hp₂.ne_zero, maxDiamBound_prime Nat.prime_two,
      maxDiamBound_prime hp₂]
  refine ⟨?_, hr⟩
  rw [hr, diam_icgGraph_congr (Nat.mul_comm 2 p₂)]
  have hd := diam_icgGraph_properDivisors_mul_coprime_of_even (m := p₂) (n' := 2)
    (by omega) (by decide) hcop.symm (by decide)
  rw [hp₂.properDivisors] at hd
  simpa using hd

end Papers.arxiv_2307_09081
