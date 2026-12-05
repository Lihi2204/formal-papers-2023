module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Goodman, "On Power Sums and the
   Kummer Congruences", arXiv:2305.05522, https://arxiv.org/abs/2305.05522v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_05522.Preliminaries

import Papers.arxiv_2305_05522.ShiftEquivariance
import Papers.arxiv_2305_05522.StabilizerInclusion
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Corollary 2 and Power-Sum Linearity (`arXiv:2305.05522`)

Counterexamples and sharp repair for Corollary 2, vanishing of power sums of Goodman's
polynomial, and power-sum linearity (Theorem 2) from Samuel Goodman, *"On Power Sums and the
Kummer Congruences"* (`arXiv:2305.05522`).

## Main declarations

* `Papers.arxiv_2305_05522.corollary2_counterexample_five`,
  `Papers.arxiv_2305_05522.corollary2_counterexample_three_branch`:
  counterexamples showing that Corollary 2 as stated fails at $(a, t, b) = (0, 0, 1)$ and at
  $(p, a, t, b, v) = (3, 0, 1, 3, 1)$.
* `Papers.arxiv_2305_05522.corollary2_sum_dvd`:
  sharp repaired congruence for Corollary 2 excluding the two boundary cases.
* `Papers.arxiv_2305_05522.theorem2_linearity`:
  Theorem 2 ($\sum_{n=1}^{p^{a+1}} n^{(k+p^a(p-1)r)p^t} \equiv r \sum_{n=1}^{p^{a+1}}
  n^{(k+p^a(p-1))p^t} \pmod{p^{3a+t+v+2}}$).

## Source correspondence

* `main.tex`:
  - Section "Theorem 1", Corollary 2: `corollary2_counterexample_five`,
    `corollary2_counterexample_three_branch`, `corollary2_sum_dvd`.
  - Section "Theorem 2": `theorem2_linearity`.

## Formalization Notes

* Corollary 2 in `main.tex` claims
  $\sum_{n=1}^{p^{a+1}} n^b (n^{p^{a+t}(p-1)} - 1)^2 \equiv 0 \pmod{p^{3a+t+v+2}}$ for all
  nonnegative $a, b, t$ (and $0 \le v \le t$) with $p^{a+t} \mid b$ and $(p - 1) \nmid b$.
  This fails when $a = 0, t = 0, b = 1$ (e.g. $p = 5$, where the sum is $2226630 = 5 \cdot 445326
  \not\equiv 0 \pmod{5^2}$) and when $p = 3, a = 0, t = 1, b = 3, v = 1$ (where the sum is
  $14341320 \equiv 27 \not\equiv 0 \pmod{3^4}$). Excluding these two boundary cases gives the sharp
  repaired congruence `corollary2_sum_dvd`.
-/

public section

open Finset Nat Polynomial

namespace Papers.arxiv_2305_05522

/-! ### Corollary 2: Counterexamples and Sharp Repair -/

/-- Counterexample to Corollary 2 as stated at $p = 5, a = 0, b = 1, t = 0$:
$\sum_{n=1}^{5} n^1 (n^4 - 1)^2 = 2226630 = 5 \cdot 445326 \not\equiv 0 \pmod{5^{2+v}}$ for any
$v \ge 0$. -/
theorem corollary2_counterexample_five (v : ℕ) :
    ¬ (5 ^ (3 * 0 + 0 + v + 2) ∣
      ∑ n ∈ Finset.Icc 1 (5 ^ (0 + 1)), n ^ 1 * (n ^ (5 ^ (0 + 0) * (5 - 1)) - 1) ^ 2) := by
  intro hdvd
  have hsum := dvd_trans (pow_dvd_pow 5 (by omega : 2 ≤ 3 * 0 + 0 + v + 2)) hdvd
  norm_num [Finset.sum_Icc_succ_top] at hsum

/-- Counterexample to Corollary 2 as stated at $p = 3, a = 0, b = 3, t = 1$ with $v = 1$:
$\sum_{n=1}^{3} n^3 (n^6 - 1)^2 = 14341320 \equiv 27 \not\equiv 0 \pmod{3^4}$. -/
theorem corollary2_counterexample_three_branch :
    ¬ (3 ^ (3 * 0 + 1 + 1 + 2) ∣
      ∑ n ∈ Finset.Icc 1 (3 ^ (0 + 1)), n ^ 3 * (n ^ (3 ^ (0 + 1) * (3 - 1)) - 1) ^ 2) := by
  norm_num [Finset.sum_Icc_succ_top]

private lemma exists_primitive_dParam_root_unit {p M d : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (hM : 2 ≤ M) (hd1 : 1 < d) (hd_dvd : d ∣ p - 1) :
    ∃ g : (ZMod (p ^ M))ˣ, g ^ d = 1 ∧ IsUnit ((g : ZMod (p ^ M)) - 1) := by
  have : NeZero (p ^ M) := ⟨pow_ne_zero M hp.ne_zero⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨γ, _, hordγ_eq⟩ := cyclic_unit_generator hp hp_odd (by omega : 1 ≤ M)
  set ordγ := orderOf γ
  have ⟨c, hc⟩ := hd_dvd
  set g : (ZMod (p ^ M))ˣ := γ ^ (p ^ (M - 1) * c)
  have hg_d : g ^ d = 1 := by
    dsimp only [g]
    rw [← pow_mul, show p ^ (M - 1) * c * d = p ^ (M - 1) * (d * c) by ring, ← hc, ← hordγ_eq,
      pow_orderOf_eq_one]
  have hg_ne_1 : g ≠ 1 := by
    intro hg1
    have hdvd_ord : ordγ ∣ p ^ (M - 1) * c := orderOf_dvd_iff_pow_eq_one.mpr hg1
    rw [hordγ_eq, hc] at hdvd_ord
    have hdvd_c : d * c ∣ c := Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos (M - 1)) hdvd_ord
    have hc_pos : 0 < c := Nat.pos_of_ne_zero fun h0 ↦ by
      have := hp.one_lt; rw [h0, mul_zero] at hc; omega
    have hle : d * c ≤ c := Nat.le_of_dvd hc_pos hdvd_c
    nlinarith
  have hu_sub : IsUnit ((g : ZMod (p ^ M)) - 1) := by
    by_contra hnu
    set π := ZMod.castHom (dvd_pow_self p (by omega : M ≠ 0)) (ZMod p)
    have hπ_sub : π ((g : ZMod (p ^ M)) - 1) = 0 := by
      have hp_dvd : p ∣ ((g : ZMod (p ^ M)) - 1).val := by
        by_contra hnp
        rw [← ZMod.natCast_zmod_val ((g : ZMod (p ^ M)) - 1), ZMod.isUnit_iff_coprime] at hnu
        exact hnu ((hp.coprime_iff_not_dvd.mpr hnp).symm.pow_right M)
      rw [← ZMod.natCast_eq_zero_iff] at hp_dvd; simpa [π] using hp_dvd
    have hπ_g : π (g : ZMod (p ^ M)) = 1 := by
      rw [map_sub, map_one, sub_eq_zero] at hπ_sub; exact hπ_sub
    set s : ZMod (p ^ M) := ∑ i ∈ Finset.range d, (g : ZMod (p ^ M)) ^ i
    have hπ_s : π s = (d : ZMod p) := by dsimp only [s]; rw [map_sum]; simp [hπ_g]
    have hd_lt_p : d < p := by
      have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) hd_dvd
      omega
    have hπ_s_ne : π s ≠ 0 := by
      rw [hπ_s, Ne, ZMod.natCast_eq_zero_iff]; exact Nat.not_dvd_of_pos_of_lt (by omega) hd_lt_p
    have hu_s : IsUnit s := by
      rw [← ZMod.natCast_zmod_val s, ZMod.isUnit_iff_coprime]
      refine Nat.Coprime.pow_right M ?_; rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
      intro hps; rw [← ZMod.natCast_eq_zero_iff] at hps; exact hπ_s_ne (by simpa [π] using hps)
    have hmul_zero : s * ((g : ZMod (p ^ M)) - 1) = 0 := by
      dsimp only [s]; rw [geom_sum_mul, ← Units.val_pow_eq_pow_val, hg_d, Units.val_one, sub_self]
    have hg1_val : (g : ZMod (p ^ M)) - 1 = 0 := hu_s.mul_left_cancel (by simpa using hmul_zero)
    rw [sub_eq_zero] at hg1_val; exact hg_ne_1 (Units.ext hg1_val)
  exact ⟨g, hg_d, hu_sub⟩

private lemma sum_Icc_goodmanPoly_eq_zero {p a t k : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (hk_pos : 0 < k) (hk_dvd : p ^ (2 * a + 1) ∣ k) (hk_ndvd : ¬ ((p - 1) ∣ k))
    (hM_ge2 : 2 ≤ modulusExp a t (vParam p a t k))
    (he₂_ge : modulusExp a t (vParam p a t k) ≤ (k - p ^ a * (p - 1)) * p ^ t) :
    (∑ n ∈ Finset.Icc 1 (p ^ (a + 1)),
      ((n : ZMod (p ^ modulusExp a t (vParam p a t k))) ^ ((k + p ^ a * (p - 1)) * p ^ t) +
        (n : ZMod (p ^ modulusExp a t (vParam p a t k))) ^
          ((k - p ^ a * (p - 1)) * p ^ t))) = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 := hp.two_le; have hp3 : 3 ≤ p := by obtain ⟨q, rfl⟩ := hp_odd; omega
  set M := modulusExp a t (vParam p a t k)
  set P := p ^ (a + 1)
  have hlt : p ^ a * (p - 1) < k := pow_mul_pred_lt_of_pow_dvd hp hk_pos hk_dvd
  set e₁ := (k + p ^ a * (p - 1)) * p ^ t
  set e₂ := (k - p ^ a * (p - 1)) * p ^ t
  have he₁_pos : 1 ≤ e₁ := Nat.mul_pos (by omega) (pow_pos hp.pos t)
  have he₂_pos : 1 ≤ e₂ := Nat.mul_pos (by omega) (pow_pos hp.pos t)
  have hc_lt : Nat.gcd k (p - 1) < p - 1 :=
    lt_of_le_of_ne (Nat.gcd_le_right k (by omega))
      (fun heq ↦ hk_ndvd (heq ▸ Nat.gcd_dvd_left k (p - 1)))
  have hd1 : 1 < dParam p k := by
    have hmul := gcd_mul_dParam p k
    have hc_pos : 0 < Nat.gcd k (p - 1) := Nat.gcd_pos_of_pos_right k (by omega)
    nlinarith
  obtain ⟨g, hg_d, hu_g_sub⟩ :=
    exists_primitive_dParam_root_unit hp hp_odd hM_ge2 hd1 (dParam_dvd p k)
  have hstab := theorem1_stabilizer hp hp_odd hk_pos hk_dvd g hg_d
  classical
  let f_elem : ℕ → Option (ZMod (p ^ M))ˣ := fun n ↦
    let r : ZMod (p ^ M) := ((goodmanPoly p a t k).eval (n : ℤ) : ℤ)
    if h : IsUnit r then some h.unit else none
  set S_res : ZMod (p ^ M) := (((Finset.Icc 1 P).val.filterMap f_elem).map Units.val).sum
  have hg_fix : (g : ZMod (p ^ M)) * S_res = S_res := by
    have hstab' : g • ((Finset.Icc 1 P).val.filterMap f_elem) =
        (Finset.Icc 1 P).val.filterMap f_elem := by simpa [residueMultiset_def, f_elem] using hstab
    have hmap_sum : (((g • ((Finset.Icc 1 P).val.filterMap f_elem)).map Units.val).sum) =
        (g : ZMod (p ^ M)) * S_res := by
      simp only [smul_multiset_eq_map, smul_eq_mul, Multiset.map_map, Function.comp_def,
        Units.val_mul]
      exact Multiset.sum_map_mul_left
    rw [← hmap_sum, hstab']
  have hS_res_zero : S_res = 0 :=
    hu_g_sub.mul_left_cancel (by simpa using (by linear_combination hg_fix :
      ((g : ZMod (p ^ M)) - 1) * S_res = 0))
  have hsum_eq :
      (∑ n ∈ Finset.Icc 1 P, ((n : ZMod (p ^ M)) ^ e₁ + (n : ZMod (p ^ M)) ^ e₂)) = S_res := by
    have hterm_eq : ∀ n ∈ Finset.Icc 1 P,
        ((n : ZMod (p ^ M)) ^ e₁ + (n : ZMod (p ^ M)) ^ e₂) =
          (Option.map Units.val (f_elem n)).getD 0 := by
      intro n _
      have hval_eq : (((goodmanPoly p a t k).eval (n : ℤ) : ℤ) : ZMod (p ^ M)) =
          (n : ZMod (p ^ M)) ^ e₁ + (n : ZMod (p ^ M)) ^ e₂ := by
        simp [goodmanPoly_eval, e₁, e₂]
      dsimp only [f_elem]
      by_cases hu : IsUnit (((goodmanPoly p a t k).eval (n : ℤ) : ℤ) : ZMod (p ^ M))
      · split_ifs; simp [← hval_eq]
      · split_ifs; rw [Option.map_none, Option.getD_none, ← hval_eq]
        have hpn : p ∣ n := by
          by_contra hnp
          have hmod_p : (((goodmanPoly p a t k).eval (n : ℤ) : ℤ) : ZMod p) =
              2 * (n : ZMod p) ^ (k * p ^ t) := by
            have hflt : (n : ZMod p) ^ (p - 1) = 1 :=
              ZMod.pow_card_sub_one_eq_one (by rw [Ne, ZMod.natCast_eq_zero_iff]; exact hnp)
            have he1_eq : (n : ZMod p) ^ ((k + p ^ a * (p - 1)) * p ^ t) =
                (n : ZMod p) ^ (k * p ^ t) * ((n : ZMod p) ^ (p - 1)) ^ p ^ (a + t) := by
              rw [show (k + p ^ a * (p - 1)) * p ^ t = k * p ^ t + (p - 1) * p ^ (a + t) by ring,
                pow_add]; congr 1; exact pow_mul (n : ZMod p) (p - 1) (p ^ (a + t))
            have he2_eq : (n : ZMod p) ^ (k * p ^ t) =
                (n : ZMod p) ^ ((k - p ^ a * (p - 1)) * p ^ t) *
                  ((n : ZMod p) ^ (p - 1)) ^ p ^ (a + t) := by
              rw [show k * p ^ t = (k - p ^ a * (p - 1)) * p ^ t + (p - 1) * p ^ (a + t) by
                zify [hlt.le, hp.pos]; ring, pow_add]
              congr 1; exact pow_mul (n : ZMod p) (p - 1) (p ^ (a + t))
            simp only [goodmanPoly_eval, Int.cast_add, Int.cast_pow, Int.cast_natCast]
            rw [he1_eq, he2_eq, hflt, one_pow, mul_one]; ring
          have hne0_p : (((goodmanPoly p a t k).eval (n : ℤ) : ℤ) : ZMod p) ≠ 0 := by
            rw [hmod_p]
            have h2_ne : (2 : ZMod p) ≠ 0 := by
              change ((2 : ℕ) : ZMod p) ≠ 0
              rw [Ne, ZMod.natCast_eq_zero_iff]; exact Nat.not_dvd_of_pos_of_lt (by omega) hp3
            have hn_ne : (n : ZMod p) ≠ 0 := by rw [Ne, ZMod.natCast_eq_zero_iff]; exact hnp
            exact mul_ne_zero h2_ne (pow_ne_zero _ hn_ne)
          have hp_ndvd_eval : ¬ (p : ℤ) ∣ (goodmanPoly p a t k).eval (n : ℤ) := by
            intro hd; rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hd; exact hne0_p hd
          exact hu ((isUnit_intCast_zmod_prime_pow_iff hp (by omega) _).mpr hp_ndvd_eval)
        have hMe1 : M ≤ e₁ := le_trans he₂_ge (Nat.mul_le_mul_right (p ^ t) (by omega))
        have h1 : (n : ZMod (p ^ M)) ^ e₁ = 0 := by
          rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
          exact dvd_trans (pow_dvd_pow p hMe1) (pow_dvd_pow_of_dvd hpn e₁)
        have h2 : (n : ZMod (p ^ M)) ^ e₂ = 0 := by
          rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
          exact dvd_trans (pow_dvd_pow p he₂_ge) (pow_dvd_pow_of_dvd hpn e₂)
        rw [hval_eq, h1, h2, add_zero]
    rw [Finset.sum_congr rfl hterm_eq]; dsimp only [S_res]; clear hterm_eq
    induction (Finset.Icc 1 P) using Finset.induction_on with
    | empty => simp
    | insert x s hx ih =>
      rw [Finset.sum_insert hx, Finset.insert_val_of_notMem hx, Multiset.filterMap_cons]
      cases f_elem x with
      | none => simp [ih]
      | some u => simp [ih]
  exact hsum_eq.trans hS_res_zero

private lemma corollary2_small_case {p a b t v m : ℕ} (hp3 : 3 ≤ p) (hp_odd : Odd p)
    (hm_pos : 1 ≤ m) (hm_eq : b = p ^ (a + t) * m) (hb_lt : b < 3 * a + t + v + 2)
    (hv : v ≤ t)
    (hsharp : (a = 0 → t = 0 → b ≠ 1) ∧ (p = 3 → a = 0 → t = 1 → b = 3 → v = 0)) :
    a = 1 ∧ t = 0 ∧ p = 3 ∧ b = 3 ∧ v = 0 := by
  have ⟨qp, hqp⟩ := hp_odd
  have h3s : ∀ s : ℕ, 2 ≤ s → 3 * s + 2 ≤ 3 ^ s := fun s hs ↦ by
    induction s with
    | zero => omega
    | succ s ih =>
      rcases eq_or_ne s 1 with rfl | hs1
      · norm_num
      · have ih' := ih (by omega)
        have h1 : 2 ≤ 3 ^ s := by have := Nat.one_le_pow s 3 (by omega); omega
        calc 3 * (s + 1) + 2 = (3 * s + 2) + 3 := by omega
          _ ≤ 3 ^ s + 2 * 3 ^ s := by omega
          _ = 3 ^ (s + 1) := by ring
  have hat_lt2 : a + t < 2 := by
    by_contra hat_ge2; push Not at hat_ge2
    have hM_le : 3 * a + t + v + 2 ≤ b := calc 3 * a + t + v + 2 ≤ 3 * (a + t) + 2 := by omega
      _ ≤ 3 ^ (a + t) := h3s (a + t) hat_ge2
      _ ≤ p ^ (a + t) := Nat.pow_le_pow_left hp3 (a + t)
      _ ≤ p ^ (a + t) * m := Nat.le_mul_of_pos_right _ hm_pos
      _ = b := hm_eq.symm
    omega
  rcases eq_or_ne a 0 with rfl | ha0
  · rcases eq_or_ne t 0 with rfl | ht0
    · have hbm : b = m := by simpa using hm_eq
      exact absurd (by omega : b = 1) (hsharp.1 rfl rfl)
    · have ht1 : t = 1 := by omega
      subst ht1
      have hp_eq3 : p = 3 := by
        by_contra hp_ne3
        have hM_le : 3 * 0 + 1 + v + 2 ≤ b := calc 3 * 0 + 1 + v + 2 ≤ 4 := by omega
          _ ≤ p ^ (0 + 1) := by rw [zero_add, pow_one]; omega
          _ ≤ p ^ (0 + 1) * m := Nat.le_mul_of_pos_right _ hm_pos
          _ = b := hm_eq.symm
        omega
      subst hp_eq3
      have hm1 : m = 1 := by
        by_contra hm_ne1; have hm2 : 2 ≤ m := by omega
        have hM_le : 3 * 0 + 1 + v + 2 ≤ b := calc 3 * 0 + 1 + v + 2 ≤ 4 := by omega
          _ ≤ 3 ^ (0 + 1) * 2 := by norm_num
          _ ≤ 3 ^ (0 + 1) * m := Nat.mul_le_mul_left _ hm2
          _ = b := hm_eq.symm
        omega
      have hb3 : b = 3 := by rw [hm_eq, hm1]; norm_num
      have hv0 : v = 0 := hsharp.2 rfl rfl rfl hb3; omega
  · have ha1 : a = 1 := by omega
    have ht0 : t = 0 := by omega
    have hv0 : v = 0 := by omega
    subst ha1 ht0 hv0
    have hp_eq3 : p = 3 := by
      by_contra hp_ne3
      have hM_le : 3 * 1 + 0 + 0 + 2 ≤ b := calc 3 * 1 + 0 + 0 + 2 = 5 := by omega
        _ ≤ p ^ (1 + 0) := by rw [add_zero, pow_one]; omega
        _ ≤ p ^ (1 + 0) * m := Nat.le_mul_of_pos_right _ hm_pos
        _ = b := hm_eq.symm
      omega
    subst hp_eq3
    have hm1 : m = 1 := by
      by_contra hm_ne1; have hm2 : 2 ≤ m := by omega
      have hM_le : 3 * 1 + 0 + 0 + 2 ≤ b := calc 3 * 1 + 0 + 0 + 2 = 5 := by omega
        _ ≤ 3 ^ (1 + 0) * 2 := by norm_num
        _ ≤ 3 ^ (1 + 0) * m := Nat.mul_le_mul_left _ hm2
        _ = b := hm_eq.symm
      omega
    exact ⟨rfl, rfl, rfl, by rw [hm_eq, hm1]; norm_num, rfl⟩

/-- **Repaired Corollary 2**: For any odd prime $p$, nonnegative integers $a, b, t, v$ with
$v \le t$, $p^{a+t} \mid b$, and $(p - 1) \nmid b$, excluding the two boundary cases
$(a, t, b) = (0, 0, 1)$ and $(p, a, t, b, v) = (3, 0, 1, 3, 1)$, we have
$$\sum_{n=1}^{p^{a+1}} n^b \left(n^{p^{a+t}(p-1)} - 1\right)^2 \equiv 0 \pmod{p^{3a+t+v+2}}.$$ -/
theorem corollary2_sum_dvd {p : ℕ} (hp : p.Prime) (hp_odd : Odd p) (a b t v : ℕ)
    (hv : v ≤ t) (hb_dvd : p ^ (a + t) ∣ b) (hb_ndvd : ¬ ((p - 1) ∣ b))
    (hsharp : (a = 0 → t = 0 → b ≠ 1) ∧ (p = 3 → a = 0 → t = 1 → b = 3 → v = 0)) :
    p ^ (3 * a + t + v + 2) ∣
      ∑ n ∈ Finset.Icc 1 (p ^ (a + 1)), n ^ b * (n ^ (p ^ (a + t) * (p - 1)) - 1) ^ 2 := by
  have : Fact p.Prime := ⟨hp⟩
  have hp3 : 3 ≤ p := by obtain ⟨q, rfl⟩ := hp_odd; have := hp.two_le; omega
  obtain ⟨m, hm_eq⟩ := hb_dvd
  have hb_pos : 0 < b := Nat.pos_of_ne_zero fun h0 ↦ hb_ndvd (h0 ▸ dvd_zero (p - 1))
  have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hm_eq; omega
  set B := p - 1; have hB_pos : 0 < B := by omega
  have : NeZero B := ⟨hB_pos.ne'⟩; set A := p ^ (2 * a + 2 + v)
  have hu_A : IsUnit (A : ZMod B) :=
    (ZMod.isUnit_iff_coprime A B).mpr (prime_pow_coprime_pred hp (2 * a + 2 + v))
  set z : ZMod B := (((m * p ^ a : ℕ) : ZMod B) - 1) * (A : ZMod B)⁻¹
  set q_A : ℕ := z.val + B; set k : ℕ := p ^ (2 * a + 1 + v) + A * q_A
  have hk_pos : 0 < k := Nat.add_pos_left (pow_pos hp.pos (2 * a + 1 + v)) (A * q_A)
  have hk_eq_mul : k = p ^ (2 * a + 1 + v) * (1 + p * q_A) := by
    dsimp only [k, A]; rw [show 2 * a + 2 + v = (2 * a + 1 + v) + 1 by omega, pow_succ]; ring
  have hk_dvd : p ^ (2 * a + 1) ∣ k :=
    dvd_trans (pow_dvd_pow p (by omega : 2 * a + 1 ≤ 2 * a + 1 + v)) ⟨1 + p * q_A, hk_eq_mul⟩
  have hvk : padicValNat p k = 2 * a + 1 + v := by
    have hndvd_1pq : ¬ p ∣ 1 + p * q_A := fun ⟨r, hr⟩ ↦
      hp.not_dvd_one ⟨r - q_A, by rw [Nat.mul_sub]; omega⟩
    rw [Nat.padicValNat_def, ← Nat.factorization_def k hp, hk_eq_mul,
      Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (by omega)]
    simp [hp.factorization_pow, Nat.factorization_eq_zero_of_not_dvd hndvd_1pq]
  have hv_eq : vParam p a t k = v := by rw [vParam_def, hvk]; omega
  set M := modulusExp a t (vParam p a t k)
  have hM_val : M = 3 * a + t + v + 2 := by dsimp only [M]; rw [modulusExp_def, hv_eq]
  rw [← hM_val]
  have hp_zB : (p : ZMod B) = 1 := prime_zmod_eq_one_of_dvd_pred hp hB_pos (dvd_refl B)
  have hmp_zB : ((m * p ^ a : ℕ) : ZMod B) = (m : ZMod B) := by
    rw [Nat.cast_mul, Nat.cast_pow, hp_zB, one_pow, mul_one]
  have hk_zB : (k : ZMod B) = ((m * p ^ a : ℕ) : ZMod B) := by
    have hqA_z : (q_A : ZMod B) = z := by dsimp only [q_A]; push_cast; simp
    dsimp only [k]; push_cast; rw [hqA_z]; dsimp only [z]
    rw [hmp_zB]
    simp only [hp_zB, one_pow, mul_one]
    rw [mul_comm _ (A : ZMod B)⁻¹, ← mul_assoc, ZMod.mul_inv_of_unit _ hu_A, one_mul,
      add_sub_cancel]
  have hk_ndvd : ¬ (B ∣ k) := by
    rw [← ZMod.natCast_eq_zero_iff, hk_zB, hmp_zB]
    intro hm0; apply hb_ndvd
    rw [← ZMod.natCast_eq_zero_iff, hm_eq, Nat.cast_mul, Nat.cast_pow, hp_zB, one_pow,
      one_mul, hm0]
  set P := p ^ (a + 1)
  have hlt : p ^ a * (p - 1) < k := pow_mul_pred_lt_of_pow_dvd hp hk_pos hk_dvd
  set e₁ := (k + p ^ a * (p - 1)) * p ^ t; set e₂ := (k - p ^ a * (p - 1)) * p ^ t
  have he₂_pos : 0 < e₂ := Nat.mul_pos (by omega) (pow_pos hp.pos t)
  have he₂_ge_M : M ≤ e₂ := by
    have hk_ge : 2 * p ^ (2 * a + 2 + v) ≤ k := calc
      2 * p ^ (2 * a + 2 + v) = A * 2 := by dsimp only [A]; ring
      _ ≤ A * q_A := Nat.mul_le_mul_left A (by omega)
      _ ≤ k := Nat.le_add_left _ _
    have hpa_lt : p ^ a * (p - 1) ≤ p ^ (2 * a + 2 + v) := by
      have h1 : p ^ a * (p - 1) ≤ p ^ (a + 1) := by
        rw [pow_succ]; exact Nat.mul_le_mul_left (p ^ a) (by omega)
      exact le_trans h1 (Nat.pow_le_pow_right hp.pos (by omega))
    have hM_le : M ≤ p ^ (2 * a + 2 + v) * p ^ t := by
      rw [← pow_add, show 2 * a + 2 + v + t = 2 * a + t + v + 2 by omega]
      exact le_trans (by omega) (le_trans (three_pow_ge_two_mul_add_one (2 * a + t + v + 2))
        (Nat.pow_le_pow_left hp3 _))
    exact le_trans hM_le (Nat.mul_le_mul_right (p ^ t) (by omega))
  have hsum_f_zero := sum_Icc_goodmanPoly_eq_zero hp hp_odd hk_pos hk_dvd hk_ndvd
    (by omega : 2 ≤ M) he₂_ge_M
  have hsum_kpt_zero : (∑ n ∈ Finset.Icc 1 P, (n : ZMod (p ^ M)) ^ (k * p ^ t)) = 0 := by
    have hkpt_ge : (2 * a + t + v + 1) + (a + 1) ≤ k * p ^ t := by
      have hk_ge : p ^ (2 * a + 2 + v) ≤ k :=
        le_trans (by simp [A]) (le_trans (Nat.mul_le_mul_left A (by omega : 1 ≤ q_A))
          (Nat.le_add_left _ _))
      have h3 : p ^ (2 * a + t + v + 2) ≤ k * p ^ t := by
        rw [show 2 * a + t + v + 2 = (2 * a + 2 + v) + t by omega, pow_add]
        exact Nat.mul_le_mul_right (p ^ t) hk_ge
      have h12 : 2 * (2 * a + t + v + 2) + 1 ≤ p ^ (2 * a + t + v + 2) :=
        le_trans (three_pow_ge_two_mul_add_one (2 * a + t + v + 2)) (Nat.pow_le_pow_left hp3 _)
      omega
    have hkpt_dvd : p ^ (2 * a + t + v + 1) ∣ k * p ^ t := by
      rw [show 2 * a + t + v + 1 = (2 * a + 1 + v) + t by omega, pow_add]
      exact mul_dvd_mul ⟨1 + p * q_A, hk_eq_mul⟩ (dvd_refl (p ^ t))
    have hkpt_ndvd : ¬ (B ∣ k * p ^ t) :=
      fun hd ↦ hk_ndvd ((prime_pow_coprime_pred hp t).symm.dvd_of_dvd_mul_right hd)
    have hL2 := sum_Icc_pow_modEq_zero hp hp_odd (Nat.succ_pos a) hkpt_ge hkpt_dvd hkpt_ndvd
    rw [show (2 * a + t + v + 1) + (a + 1) = M by omega, ← ZMod.natCast_eq_zero_iff] at hL2
    simpa [P] using hL2
  set D_t := p ^ (a + t) * (p - 1)
  have hsum_e2_zero :
      (∑ n ∈ Finset.Icc 1 P, (n : ZMod (p ^ M)) ^ e₂ * ((n : ZMod (p ^ M)) ^ D_t - 1) ^ 2) = 0 := by
    have hterm : ∀ n ∈ Finset.Icc 1 P,
        (n : ZMod (p ^ M)) ^ e₂ * ((n : ZMod (p ^ M)) ^ D_t - 1) ^ 2 =
        ((n : ZMod (p ^ M)) ^ e₁ + (n : ZMod (p ^ M)) ^ e₂) -
          2 * (n : ZMod (p ^ M)) ^ (k * p ^ t) := by
      intro n _
      have he1_eq : e₁ = e₂ + 2 * D_t := by dsimp only [e₁, e₂, D_t]; zify [hlt.le, hp.pos]; ring
      have hkpt_eq : k * p ^ t = e₂ + D_t := by dsimp only [e₂, D_t]; zify [hlt.le, hp.pos]; ring
      rw [he1_eq, hkpt_eq, pow_add, pow_add, mul_comm 2 D_t, pow_mul]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_f_zero,
      hsum_kpt_zero, mul_zero, sub_zero]
  have he₂_mod_Dt : e₂ ≡ b [MOD D_t] := by
    rw [Nat.modEq_iff_dvd]
    have hdiffZ : ((b : ℤ) - (e₂ : ℤ)) =
        ((p : ℤ) ^ (a + t) * ((p : ℤ) - 1)) - ((k : ℤ) - (m : ℤ) * (p : ℤ) ^ a) * (p : ℤ) ^ t := by
      have he₂Z : (e₂ : ℤ) = ((k : ℤ) - (p : ℤ) ^ a * ((p : ℤ) - 1)) * (p : ℤ) ^ t := by
        dsimp only [e₂]; zify [hlt.le, hp.pos]
      have hbZ : (b : ℤ) = (p : ℤ) ^ (a + t) * (m : ℤ) := by exact_mod_cast hm_eq
      rw [he₂Z, hbZ, pow_add]; ring
    have hdvd_k_m : (p ^ a * B : ℤ) ∣ (k : ℤ) - (m : ℤ) * (p : ℤ) ^ a := by
      have hpa_k : (p : ℤ) ^ a ∣ (k : ℤ) - (m : ℤ) * (p : ℤ) ^ a :=
        dvd_sub (Int.natCast_dvd_natCast.mpr
          (dvd_trans (pow_dvd_pow p (by omega : a ≤ 2 * a + 1)) hk_dvd)) (dvd_mul_left _ _)
      have hB_k : (B : ℤ) ∣ (k : ℤ) - (m : ℤ) * (p : ℤ) ^ a := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast, Int.cast_mul,
          Int.cast_natCast, Int.cast_pow, Int.cast_natCast, hk_zB]; push_cast; ring
      exact (prime_pow_coprime_pred hp a).isCoprime.mul_dvd hpa_k hB_k
    have hBZ : (B : ℤ) = (p : ℤ) - 1 := by
      dsimp only [B]; rw [Nat.cast_sub hp.pos, Nat.cast_one]
    have hDtZ : (D_t : ℤ) = (p : ℤ) ^ (a + t) * (B : ℤ) := by
      dsimp only [D_t]; rw [Nat.cast_mul, Nat.cast_pow, hBZ]
    rw [hdiffZ, ← hBZ, hDtZ]; obtain ⟨q, hq⟩ := hdvd_k_m
    refine dvd_sub (dvd_refl ((p : ℤ) ^ (a + t) * (B : ℤ))) ⟨q, ?_⟩; rw [hq, pow_add]; ring
  have hcop_congr : ∀ n ∈ Finset.Icc 1 P, n.Coprime p →
      (n : ZMod (p ^ M)) ^ b * ((n : ZMod (p ^ M)) ^ D_t - 1) ^ 2 =
      (n : ZMod (p ^ M)) ^ e₂ * ((n : ZMod (p ^ M)) ^ D_t - 1) ^ 2 := by
    intro n _ hn_cop
    have hdvd_Dt_sub : (p : ℤ) ^ (a + t + 1) ∣ (n : ℤ) ^ D_t - 1 := by
      simpa using zmod_pow_sub_pow_dvd hp hn_cop (Nat.modEq_zero_iff_dvd.mpr (dvd_refl D_t))
    have hdvd_eb : (p : ℤ) ^ (a + t + 1) ∣ (n : ℤ) ^ e₂ - (n : ℤ) ^ b :=
      zmod_pow_sub_pow_dvd hp hn_cop he₂_mod_Dt
    have hdvd_prod : (p : ℤ) ^ M ∣ ((n : ℤ) ^ e₂ - (n : ℤ) ^ b) * ((n : ℤ) ^ D_t - 1) ^ 2 := by
      refine dvd_trans (pow_dvd_pow (p : ℤ) (by omega : M ≤ (a + t + 1) + 2 * (a + t + 1))) ?_
      rw [pow_add, show 2 * (a + t + 1) = (a + t + 1) * 2 by omega, pow_mul]
      exact mul_dvd_mul hdvd_eb (pow_dvd_pow_of_dvd hdvd_Dt_sub 2)
    rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd] at hdvd_prod
    push_cast at hdvd_prod; linear_combination -hdvd_prod
  by_cases hMb : M ≤ b
  · rw [← ZMod.natCast_eq_zero_iff]; simp only [Nat.cast_sum, Nat.cast_mul]; rw [← hsum_e2_zero]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn_dt_ge1 : 1 ≤ n ^ D_t := Nat.one_le_pow D_t n (Finset.mem_Icc.mp hn).1
    rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_sub hn_dt_ge1, Nat.cast_one, Nat.cast_pow]
    by_cases hn_cop : n.Coprime p
    · exact hcop_congr n hn hn_cop
    · have hpn : p ∣ n := by
        by_contra hnp; exact hn_cop (hp.coprime_iff_not_dvd.mpr hnp).symm
      have hnb0 : (n : ZMod (p ^ M)) ^ b = 0 := by
        rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
        exact dvd_trans (pow_dvd_pow p hMb) (pow_dvd_pow_of_dvd hpn b)
      have hne20 : (n : ZMod (p ^ M)) ^ e₂ = 0 := by
        rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
        exact dvd_trans (pow_dvd_pow p he₂_ge_M) (pow_dvd_pow_of_dvd hpn e₂)
      rw [hnb0, hne20]
  · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ :=
      corollary2_small_case hp3 hp_odd hm_pos hm_eq (by omega) hv hsharp
    rw [hM_val]; norm_num [Finset.sum_Icc_succ_top]

/-! ### Theorem 2: Power-Sum Linearity -/

/-- **Theorem 2**: For an odd prime $p$, $a, t \ge 0$, positive $k$ with $2 p^{2a+1} \mid k$ and
$(p - 1) \nmid k$, and any integer $r$ with $k + p^a (p - 1) r > 0$, we have
$$\sum_{n=1}^{p^{a+1}} n^{(k + p^a (p - 1) r) p^t} \equiv r \sum_{n=1}^{p^{a+1}}
n^{(k + p^a (p - 1)) p^t} \pmod{p^{3a+t+v+2}}.$$ -/
theorem theorem2_linearity {p a t k : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (hk_pos : 0 < k) (hk_dvd : 2 * p ^ (2 * a + 1) ∣ k) (hk_ndvd : ¬ ((p - 1) ∣ k))
    (r : ℤ) (hr : 0 < (k : ℤ) + (p : ℤ) ^ a * ((p : ℤ) - 1) * r) :
    ((p : ℤ) ^ modulusExp a t (vParam p a t k)) ∣
      (∑ n ∈ Finset.Icc 1 (p ^ (a + 1)),
        (n : ℤ) ^ (((k : ℤ) + (p : ℤ) ^ a * ((p : ℤ) - 1) * r).toNat * p ^ t)) -
      r * ∑ n ∈ Finset.Icc 1 (p ^ (a + 1)),
        (n : ℤ) ^ ((k + p ^ a * (p - 1)) * p ^ t) := by
  have hp3 : 3 ≤ p := by obtain ⟨q, rfl⟩ := hp_odd; have := hp.two_le; omega
  set v := vParam p a t k; set M := modulusExp a t v
  let K : ℤ → ℤ := fun m ↦ (k : ℤ) + (p : ℤ) ^ a * ((p : ℤ) - 1) * m
  let S : ℤ → ℤ := fun m ↦
    ∑ n ∈ Finset.Icc 1 (p ^ (a + 1)), (n : ℤ) ^ ((K m).toNat * p ^ t)
  have hS1_eq : S 1 = ∑ n ∈ Finset.Icc 1 (p ^ (a + 1)),
      (n : ℤ) ^ ((k + p ^ a * (p - 1)) * p ^ t) := by
    have hK1 : (K 1).toNat = k + p ^ a * (p - 1) := by
      have hcast : K 1 = ((k + p ^ a * (p - 1) : ℕ) : ℤ) := by
        dsimp only [K]; zify [hp.pos]; ring
      rw [hcast, Int.toNat_natCast]
    simp [S, hK1]
  rw [← hS1_eq]; change ((p : ℤ) ^ M) ∣ S r - r * S 1
  have hpa_nn : 0 ≤ (p : ℤ) ^ a * ((p : ℤ) - 1) := by
    have : (1 : ℤ) ≤ p := by exact_mod_cast hp.pos
    positivity
  have hrec : ∀ m : ℤ, 0 < K m → ((p : ℤ) ^ M) ∣ S (m + 2) - 2 * S (m + 1) + S m := by
    intro m hm; set b := (K m).toNat * p ^ t; set D_t := p ^ (a + t) * (p - 1)
    have hm_cast : ((K m).toNat : ℤ) = K m := Int.toNat_of_nonneg hm.le
    have hKm1_pos : 0 < K (m + 1) := by dsimp only [K] at hm ⊢; linarith
    have hKm2_pos : 0 < K (m + 2) := by dsimp only [K] at hm ⊢; linarith
    have hexp1 : (K (m + 1)).toNat * p ^ t = b + D_t := by
      have h1 : ((K (m + 1)).toNat : ℤ) = ((K m).toNat + p ^ a * (p - 1) : ℕ) := by
        rw [Int.toNat_of_nonneg hKm1_pos.le, Nat.cast_add, hm_cast]
        dsimp only [K]; rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hp.pos, Nat.cast_one]; ring
      rw [Int.ofNat.inj h1]; dsimp only [b, D_t]; rw [pow_add]; ring
    have hexp2 : (K (m + 2)).toNat * p ^ t = b + 2 * D_t := by
      have h2 : ((K (m + 2)).toNat : ℤ) = ((K m).toNat + 2 * (p ^ a * (p - 1)) : ℕ) := by
        rw [Int.toNat_of_nonneg hKm2_pos.le, Nat.cast_add, hm_cast]; dsimp only [K]
        rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hp.pos,
          Nat.cast_one]; ring
      rw [Int.ofNat.inj h2]; dsimp only [b, D_t]; rw [pow_add]; ring
    have hsum_eq : S (m + 2) - 2 * S (m + 1) + S m =
        ((∑ n ∈ Finset.Icc 1 (p ^ (a + 1)), n ^ b * (n ^ D_t - 1) ^ 2 : ℕ) : ℤ) := by
      dsimp only [S]; rw [Nat.cast_sum]; simp only [Nat.cast_mul, Nat.cast_pow]
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hndt1 : 1 ≤ n ^ D_t := Nat.one_le_pow D_t n (Finset.mem_Icc.mp hn).1
      rw [hexp1, hexp2, Nat.cast_sub hndt1, Nat.cast_one, Nat.cast_pow, pow_add, pow_add,
        mul_comm 2 D_t, pow_mul]; ring
    have hb_dvd : p ^ (a + t) ∣ b := by
      obtain ⟨qk, hqk⟩ := dvd_trans (pow_dvd_pow p (by omega : a ≤ 2 * a + 1))
        (dvd_trans (dvd_mul_left _ 2) hk_dvd)
      have hKm_dvd : (p : ℤ) ^ a ∣ ((K m).toNat : ℤ) := by
        rw [hm_cast]; exact ⟨(qk : ℤ) + ((p : ℤ) - 1) * m, by
          dsimp only [K]; rw [show (k : ℤ) = (p : ℤ) ^ a * (qk : ℤ) by exact_mod_cast hqk]; ring⟩
      obtain ⟨qm, hqm⟩ := Int.natCast_dvd_natCast.mp hKm_dvd
      exact ⟨qm, by dsimp only [b]; rw [hqm, pow_add]; ring⟩
    have hb_ndvd : ¬ ((p - 1) ∣ b) := by
      intro hd
      have hd_Km : (p - 1) ∣ (K m).toNat :=
        (prime_pow_coprime_pred hp t).symm.dvd_of_dvd_mul_right hd
      have hd_KmZ : ((p : ℤ) - 1) ∣ ((K m).toNat : ℤ) := by
        have h1 := Int.natCast_dvd_natCast.mpr hd_Km
        rwa [Int.natCast_sub hp.pos, Nat.cast_one] at h1
      rw [hm_cast] at hd_KmZ
      have hd_kZ : ((p : ℤ) - 1) ∣ (k : ℤ) := by
        rw [show (k : ℤ) = K m - (p : ℤ) ^ a * ((p : ℤ) - 1) * m by dsimp only [K]; ring]
        exact dvd_sub hd_KmZ (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
      exact hk_ndvd (by
        rw [← Int.natCast_dvd_natCast, Int.natCast_sub hp.pos, Nat.cast_one]; exact hd_kZ)
    have hb_even : 2 ∣ b := by
      obtain ⟨qk, hqk⟩ := dvd_trans (dvd_mul_right 2 (p ^ (2 * a + 1))) hk_dvd
      obtain ⟨qp, hqp⟩ := hp_odd
      have h2Km : (2 : ℤ) ∣ ((K m).toNat : ℤ) := by
        rw [hm_cast]; exact ⟨(qk : ℤ) + (p : ℤ) ^ a * (qp : ℤ) * m, by
          dsimp only [K]
          rw [show (k : ℤ) = 2 * (qk : ℤ) by exact_mod_cast hqk,
            show (p : ℤ) = 2 * (qp : ℤ) + 1 by exact_mod_cast hqp]; ring⟩
      obtain ⟨qb, hqb⟩ := Int.natCast_dvd_natCast.mp h2Km
      exact ⟨qb * p ^ t, by dsimp only [b]; rw [hqb, mul_assoc]⟩
    have hcor2 := corollary2_sum_dvd hp hp_odd a b t v (vParam_le_right p a t k) hb_dvd hb_ndvd
      ⟨fun _ _ hb1 ↦ by omega, fun _ _ _ hb3 ↦ by omega⟩
    rw [hsum_eq, show M = 3 * a + t + v + 2 from modulusExp_def a t v]
    exact Int.natCast_dvd_natCast.mpr hcor2
  have hS0 : ((p : ℤ) ^ M) ∣ S 0 := by
    have hS0_eq : S 0 = ((∑ n ∈ Finset.Icc 1 (p ^ (a + 1)), n ^ (k * p ^ t) : ℕ) : ℤ) := by
      simp [S, K]
    have hv_le : v ≤ t := vParam_le_right p a t k
    have hk_v : p ^ (2 * a + 1 + v) ∣ k :=
      (pow_two_mul_add_one_add_vParam_dvd hp hk_pos (dvd_trans (dvd_mul_left _ 2) hk_dvd)).2
    have hkpt_ge : (2 * a + t + v + 1) + (a + 1) ≤ k * p ^ t := by
      have hk_ge : 2 * p ^ (2 * a + 1) ≤ k := Nat.le_of_dvd hk_pos hk_dvd
      have h12 : 2 * (2 * a + t) + 1 ≤ p ^ (2 * a + t) :=
        le_trans (three_pow_ge_two_mul_add_one (2 * a + t)) (Nat.pow_le_pow_left hp3 _)
      have h3 : 2 * p ^ (2 * a + 1) * p ^ t = 2 * p * p ^ (2 * a + t) := by
        rw [show 2 * a + 1 = (2 * a) + 1 by omega, pow_succ, pow_add]; ring
      have h4 : 6 * p ^ (2 * a + t) ≤ k * p ^ t := calc
        6 * p ^ (2 * a + t) ≤ 2 * p * p ^ (2 * a + t) := Nat.mul_le_mul_right _ (by omega)
        _ = 2 * p ^ (2 * a + 1) * p ^ t := h3.symm
        _ ≤ k * p ^ t := Nat.mul_le_mul_right (p ^ t) hk_ge
      omega
    have hkpt_dvd : p ^ (2 * a + t + v + 1) ∣ k * p ^ t := by
      rw [show 2 * a + t + v + 1 = (2 * a + 1 + v) + t by omega, pow_add]
      exact mul_dvd_mul hk_v (dvd_refl (p ^ t))
    have hkpt_ndvd : ¬ ((p - 1) ∣ k * p ^ t) :=
      fun hd ↦ hk_ndvd ((prime_pow_coprime_pred hp t).symm.dvd_of_dvd_mul_right hd)
    have hL2 := sum_Icc_pow_modEq_zero hp hp_odd (Nat.succ_pos a) hkpt_ge hkpt_dvd hkpt_ndvd
    rw [show (2 * a + t + v + 1) + (a + 1) = M by dsimp only [M]; rw [modulusExp_def]; omega] at hL2
    rw [hS0_eq]; exact Int.natCast_dvd_natCast.mpr hL2
  have hnat : ∀ n : ℕ, ((p : ℤ) ^ M) ∣ S (n : ℤ) - (n : ℤ) * S 1 := by
    intro n; induction n using Nat.strong_induction_on with
    | _ n ih =>
      rcases eq_or_ne n 0 with rfl | hn0
      · simpa using hS0
      rcases eq_or_ne n 1 with rfl | hn1
      · simp
      set n₀ := n - 2
      have hn_eq : (n : ℤ) = (n₀ : ℤ) + 2 := by exact_mod_cast (show n = n₀ + 2 by omega)
      have hn1_eq : ((n - 1 : ℕ) : ℤ) = (n₀ : ℤ) + 1 := by
        exact_mod_cast (show n - 1 = n₀ + 1 by omega)
      have hKn₀ : 0 < K (n₀ : ℤ) := by
        have hpa_nn' : 0 ≤ (p : ℤ) ^ a * ((p : ℤ) - 1) * (n₀ : ℤ) := by
          have : (1 : ℤ) ≤ p := by exact_mod_cast hp.pos
          positivity
        dsimp only [K]; linarith [show (0 : ℤ) < k by exact_mod_cast hk_pos]
      have hd_rec := hrec (n₀ : ℤ) hKn₀
      have ih1 := ih (n - 1) (by omega); have ih0 := ih n₀ (by omega)
      rw [hn1_eq] at ih1; rw [hn_eq]
      rw [show S ((n₀ : ℤ) + 2) - ((n₀ : ℤ) + 2) * S 1 =
          (S ((n₀ : ℤ) + 2) - 2 * S ((n₀ : ℤ) + 1) + S (n₀ : ℤ)) +
            2 * (S ((n₀ : ℤ) + 1) - ((n₀ : ℤ) + 1) * S 1) -
            (S (n₀ : ℤ) - (n₀ : ℤ) * S 1) by ring]
      exact dvd_sub (dvd_add hd_rec (dvd_mul_of_dvd_right ih1 2)) ih0
  have hneg : ∀ m : ℕ, 0 < K (-(m : ℤ)) → ((p : ℤ) ^ M) ∣ S (-(m : ℤ)) - (-(m : ℤ)) * S 1 := by
    intro m; induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro hm; rcases eq_or_ne m 0 with rfl | hm0
      · simp [hS0]
      set r₀ : ℤ := -(m : ℤ)
      have hKr1 : 0 < K (r₀ + 1) := by dsimp only [K] at hm ⊢; linarith
      have hKr2 : 0 < K (r₀ + 2) := by dsimp only [K] at hm ⊢; linarith
      have hd_rec := hrec r₀ hm
      have hd_r1 : ((p : ℤ) ^ M) ∣ S (r₀ + 1) - (r₀ + 1) * S 1 := by
        have hr1_eq : r₀ + 1 = -((m - 1 : ℕ) : ℤ) := by
          dsimp only [r₀]; zify [show 1 ≤ m by omega]; ring
        rw [hr1_eq] at hKr1 ⊢; exact ih (m - 1) (by omega) hKr1
      have hd_r2 : ((p : ℤ) ^ M) ∣ S (r₀ + 2) - (r₀ + 2) * S 1 := by
        rcases eq_or_ne m 1 with rfl | hm1
        · have hr2_eq : r₀ + 2 = (1 : ℤ) := by dsimp only [r₀]; norm_num
          rw [hr2_eq]; simp
        · have hr2_eq : r₀ + 2 = -((m - 2 : ℕ) : ℤ) := by
            dsimp only [r₀]; zify [show 2 ≤ m by omega]; ring
          rw [hr2_eq] at hKr2 ⊢; exact ih (m - 2) (by omega) hKr2
      change ((p : ℤ) ^ M) ∣ S r₀ - r₀ * S 1
      rw [show S r₀ - r₀ * S 1 =
          (S (r₀ + 2) - 2 * S (r₀ + 1) + S r₀) -
            (S (r₀ + 2) - (r₀ + 2) * S 1) +
            2 * (S (r₀ + 1) - (r₀ + 1) * S 1) by ring]
      exact dvd_add (dvd_sub hd_rec hd_r2) (dvd_mul_of_dvd_right hd_r1 2)
  rcases le_or_gt 0 r with hr_nn | hr_neg
  · rw [← Int.toNat_of_nonneg hr_nn]; exact hnat r.toNat
  · have hr_eq : r = -((-r).toNat : ℤ) := by rw [Int.toNat_of_nonneg (by omega), neg_neg]
    rw [hr_eq] at hr ⊢; exact hneg (-r).toNat hr

end Papers.arxiv_2305_05522
