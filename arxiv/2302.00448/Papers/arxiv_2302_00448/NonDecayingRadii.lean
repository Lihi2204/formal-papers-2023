module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver Nash, "A formalisation of
   Gallagher's ergodic theorem", arXiv:2302.00448 (v1), https://arxiv.org/abs/2302.00448v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_00448.BasicConcepts

import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Totient
import TauCeti.NumberTheory.PrimeFactors.Bounds

/-!
# Non-Decaying Radii: Removing the `δₙ → 0` Hypothesis

Formalizes the non-decaying-radius branch discussed in Section 7.1 (,
`paper.tex`, lines 861–879) of Oliver Nash, *"A formalisation of
Gallagher's ergodic theorem"* (`arXiv:2302.00448v1`), under standard Lean axioms.

When `0 ≤ δ n` for all `n` and `¬ Tendsto δ atTop (𝓝 0)`, an elementary prime-factor
inclusion-exclusion sieve combined with the subpower prime-factor bound
`TauCeti.exists_pow_card_primeFactors_le_mul_rpow` shows that every point of `AddCircle T` (and
hence every real number) lies in `addWellApproximable (AddCircle T) δ` and
`wellApproximableSet δ` respectively.

## Main declarations

- `Papers.arxiv_2302_00448.exists_coprime_mem_Icc_eventually`: for any `c > 0`, eventually
  every `n > 0` admits a coprime integer in every block `L + 1, ..., L + ⌊c * n⌋₊`.
- `Papers.arxiv_2302_00448.addCircle_univ_subset_approxAddOrderOf_eventually`: for any `ε > 0`,
  eventually every point of `AddCircle T` lies within `ε` of a point of order `n`.
- `Papers.arxiv_2302_00448.addCircle_addWellApproximable_eq_univ_of_not_tendsto`: if `0 ≤ δ n`
  for all `n` and `¬ Tendsto δ atTop (𝓝 0)`, then
  `addWellApproximable (AddCircle T) δ = Set.univ`.
- `Papers.arxiv_2302_00448.wellApproximableSet_eq_univ_of_not_tendsto`: if `0 ≤ δ n` for all
  `n` and `¬ Tendsto δ atTop (𝓝 0)`, then `wellApproximableSet δ = Set.univ`.

## Source correspondence

- Section 7.1 (, `paper.tex`, lines 861–879):
  `exists_coprime_mem_Icc_eventually`, `addCircle_univ_subset_approxAddOrderOf_eventually`,
  `addCircle_addWellApproximable_eq_univ_of_not_tendsto`,
  `wellApproximableSet_eq_univ_of_not_tendsto`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2302_00448

open Filter Metric Set
open scoped Topology

private lemma isCoprime_int_iff_forall_primeFactors_not_dvd {n : ℕ} (hn : n ≠ 0) (m : ℤ) :
    IsCoprime m (n : ℤ) ↔ ∀ p ∈ n.primeFactors, ¬ (p : ℤ) ∣ m := by
  rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_def, Int.natAbs_natCast]
  constructor
  · intro hgcd p hp hdvd
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_n : p ∣ n := Nat.dvd_of_mem_primeFactors hp
    have hp_m : p ∣ m.natAbs := Int.natCast_dvd.mp hdvd
    exact hp_prime.not_dvd_one (hgcd ▸ Nat.dvd_gcd hp_m hp_n)
  · intro hforall
    by_contra hnot
    set d : ℕ := m.natAbs.gcd n
    set p : ℕ := d.minFac
    have hp_d : p ∣ d := Nat.minFac_dvd d
    exact hforall p (Nat.mem_primeFactors.mpr
      ⟨Nat.minFac_prime hnot, hp_d.trans (Nat.gcd_dvd_right _ _), hn⟩)
      (Int.natCast_dvd.mpr (hp_d.trans (Nat.gcd_dvd_left _ _)))

private lemma nat_prod_dvd_iff_forall_mem_dvd {A : Finset ℕ} (hA : ∀ p ∈ A, p.Prime) (k : ℕ) :
    (∏ p ∈ A, p) ∣ k ↔ ∀ p ∈ A, p ∣ k := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ha_prime : a.Prime := hA a (Finset.mem_insert_self a s)
    have hs_prime : ∀ p ∈ s, p.Prime := fun p hp ↦ hA p (Finset.mem_insert_of_mem hp)
    rw [Finset.prod_insert ha]
    constructor
    · intro hdvd p hp
      rcases Finset.mem_insert.mp hp with rfl | hp_s
      · exact (dvd_mul_right p _).trans hdvd
      · exact (ih hs_prime).mp ((dvd_mul_left _ a).trans hdvd) p hp_s
    · intro hforall
      have ha_dvd : a ∣ k := hforall a (Finset.mem_insert_self a s)
      have hs_dvd : (∏ p ∈ s, p) ∣ k :=
        (ih hs_prime).mpr fun p hp ↦ hforall p (Finset.mem_insert_of_mem hp)
      have hcop : Nat.Coprime a (∏ p ∈ s, p) := Nat.Coprime.prod_right fun p hp ↦
        (Nat.coprime_primes ha_prime (hs_prime p hp)).mpr (ne_of_mem_of_not_mem hp ha).symm
      exact hcop.mul_dvd_of_dvd_of_dvd ha_dvd hs_dvd

private lemma prod_primeFactors_subset_dvd_iff {n : ℕ} {A : Finset ℕ} (hA : A ⊆ n.primeFactors)
    (m : ℤ) :
    ((∏ p ∈ A, p : ℕ) : ℤ) ∣ m ↔ ∀ p ∈ A, (p : ℤ) ∣ m := by
  rw [Int.natCast_dvd, nat_prod_dvd_iff_forall_mem_dvd]
  · simp only [Int.natCast_dvd]
  · exact fun p hp ↦ Nat.prime_of_mem_primeFactors (hA hp)

private lemma indicator_isCoprime_eq_sum_powerset {n : ℕ} (hn : n ≠ 0) (m : ℤ) :
    (if IsCoprime m (n : ℤ) then (1 : ℝ) else 0) =
      ∑ A ∈ n.primeFactors.powerset,
        if ((∏ p ∈ A, p : ℕ) : ℤ) ∣ m then (-1 : ℝ) ^ A.card else 0 := by
  have h1 : (if IsCoprime m (n : ℤ) then (1 : ℝ) else 0) =
      ∏ p ∈ n.primeFactors, (1 + if (p : ℤ) ∣ m then (-1 : ℝ) else 0) := by
    by_cases hcop : IsCoprime m (n : ℤ)
    · have hnot := (isCoprime_int_iff_forall_primeFactors_not_dvd hn m).mp hcop
      have hprod : (∏ p ∈ n.primeFactors, (1 + if (p : ℤ) ∣ m then (-1 : ℝ) else 0)) = 1 :=
        Finset.prod_eq_one fun p hp ↦ by simp [hnot p hp]
      simp [hcop, hprod]
    · have hex : ∃ p ∈ n.primeFactors, (p : ℤ) ∣ m := by
        have hnot := (isCoprime_int_iff_forall_primeFactors_not_dvd hn m).not.mp hcop
        push Not at hnot; exact hnot
      obtain ⟨p, hp, hdvd⟩ := hex
      have hprod : (∏ p ∈ n.primeFactors, (1 + if (p : ℤ) ∣ m then (-1 : ℝ) else 0)) = 0 :=
        Finset.prod_eq_zero hp (by simp [hdvd])
      simp [hcop, hprod]
  rw [h1, Finset.prod_one_add]
  refine Finset.sum_congr rfl fun A hA ↦ ?_
  have hA_sub : A ⊆ n.primeFactors := Finset.mem_powerset.mp hA
  by_cases hdvd : ((∏ p ∈ A, p : ℕ) : ℤ) ∣ m
  · have hforall := (prod_primeFactors_subset_dvd_iff hA_sub m).mp hdvd
    calc
      (∏ p ∈ A, if (p : ℤ) ∣ m then (-1 : ℝ) else 0) = ∏ _p ∈ A, (-1 : ℝ) :=
        Finset.prod_congr rfl fun p hp ↦ by simp [hforall p hp]
      _ = (-1 : ℝ) ^ A.card := Finset.prod_const _
      _ = if ((∏ p ∈ A, p : ℕ) : ℤ) ∣ m then (-1 : ℝ) ^ A.card else 0 :=
        (ite_eq_left_iff.mpr fun h ↦ absurd hdvd h).symm
  · have hex : ∃ p ∈ A, ¬ (p : ℤ) ∣ m := by
      have hnot := (prod_primeFactors_subset_dvd_iff hA_sub m).not.mp hdvd
      push Not at hnot; exact hnot
    obtain ⟨p, hp, hndvd⟩ := hex
    have hzero : (∏ i ∈ A, if (i : ℤ) ∣ m then (-1 : ℝ) else 0) = 0 :=
      Finset.prod_eq_zero hp (by simp [hndvd])
    exact hzero.trans (ite_eq_right_iff.mpr fun h ↦ absurd h hdvd).symm

private lemma abs_card_filter_dvd_Icc_sub_div_le (L : ℤ) (B d : ℕ) (hd : 0 < d) :
    |(((Finset.Icc (L + 1) (L + (B : ℤ))).filter (fun m : ℤ ↦ (d : ℤ) ∣ m)).card : ℝ) -
        (B : ℝ) / (d : ℝ)| ≤ 1 := by
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hdZ : (d : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hd.ne'
  set a : ℤ := ⌊(L : ℝ) / d⌋
  set b : ℤ := ⌊((L + (B : ℤ) : ℤ) : ℝ) / d⌋
  have hbij :
      ((Finset.Icc (L + 1) (L + (B : ℤ))).filter (fun m : ℤ ↦ (d : ℤ) ∣ m)).card =
        (Finset.Icc (a + 1) b).card := by
    refine (Finset.card_bij (fun k _ ↦ k * (d : ℤ)) ?_ ?_ ?_).symm
    · intro k hk
      rw [Finset.mem_Icc] at hk
      have hk_lo : (L : ℝ) / d < (k : ℝ) := by
        exact_mod_cast (Int.floor_lt.mp (Int.add_one_le_iff.mp hk.1))
      have hk_hi : (k : ℝ) ≤ ((L + (B : ℤ) : ℤ) : ℝ) / d := by
        exact_mod_cast (Int.le_floor.mp hk.2)
      have hL_lt_Z : L < k * (d : ℤ) := by exact_mod_cast (div_lt_iff₀ hdR).mp hk_lo
      have hhi_le_Z : k * (d : ℤ) ≤ L + (B : ℤ) := by exact_mod_cast (le_div_iff₀ hdR).mp hk_hi
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, hhi_le_Z⟩, dvd_mul_left _ _⟩
      omega
    · intro k₁ _ k₂ _ heq
      exact mul_right_cancel₀ hdZ heq
    · intro m hm
      rw [Finset.mem_filter, Finset.mem_Icc] at hm
      obtain ⟨k, rfl⟩ := hm.2
      refine ⟨k, Finset.mem_Icc.mpr ⟨?_, ?_⟩, mul_comm k (d : ℤ)⟩
      · have hL_lt : (L : ℝ) < (k : ℝ) * d := by
          have : L < (d : ℤ) * k := by omega
          exact_mod_cast (by simpa [mul_comm] using this : L < k * (d : ℤ))
        have ha_lt : a < k := Int.floor_lt.mpr ((div_lt_iff₀ hdR).mpr hL_lt)
        omega
      · have hhi_le : (k : ℝ) * d ≤ ((L + (B : ℤ) : ℤ) : ℝ) := by
          have : (d : ℤ) * k ≤ L + (B : ℤ) := hm.1.2
          exact_mod_cast (by simpa [mul_comm] using this : k * (d : ℤ) ≤ L + (B : ℤ))
        exact Int.le_floor.mpr ((le_div_iff₀ hdR).mpr hhi_le)
  have hab : a ≤ b := by
    refine Int.floor_mono ?_
    gcongr
    exact_mod_cast Int.le_add_of_nonneg_right (Int.natCast_nonneg B)
  have hcardR :
      (((Finset.Icc (L + 1) (L + (B : ℤ))).filter (fun m : ℤ ↦ (d : ℤ) ∣ m)).card : ℝ) =
        (b : ℝ) - (a : ℝ) := by
    rw [hbij]
    have hcardZ : ((Finset.Icc (a + 1) b).card : ℤ) = b - a := by
      rw [Int.card_Icc_of_le (a + 1) b (by omega)]; ring
    exact_mod_cast hcardZ
  rw [hcardR]
  have hx1 := Int.floor_le ((L : ℝ) / d)
  have hx2 := Int.sub_one_lt_floor ((L : ℝ) / d)
  have hy1 := Int.floor_le (((L + (B : ℤ) : ℤ) : ℝ) / d)
  have hy2 := Int.sub_one_lt_floor (((L + (B : ℤ) : ℤ) : ℝ) / d)
  have hdiff : ((L + (B : ℤ) : ℤ) : ℝ) / d - (L : ℝ) / d = (B : ℝ) / d := by push_cast; ring
  rw [abs_le]
  constructor <;> linarith

private lemma totient_div_eq_prod_one_sub {n : ℕ} (hn : n ≠ 0) :
    (Nat.totient n : ℝ) / (n : ℝ) = ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) := by
  have htotR : (Nat.totient n : ℝ) = (n : ℝ) * ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) := by
    simpa using congrArg (fun x : ℚ ↦ (x : ℝ)) (Nat.totient_eq_mul_prod_factors n)
  rw [htotR, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hn)]

private lemma totient_div_le_sum_indicator_isCoprime (L : ℤ) (B n : ℕ) (hn : n ≠ 0) :
    (B : ℝ) * (Nat.totient n : ℝ) / (n : ℝ) - (2 : ℝ) ^ n.primeFactors.card ≤
      ∑ m ∈ Finset.Icc (L + 1) (L + (B : ℤ)), (if IsCoprime m (n : ℤ) then (1 : ℝ) else 0) := by
  let S : Finset ℤ := Finset.Icc (L + 1) (L + (B : ℤ))
  have hswap :
      (∑ m ∈ S, if IsCoprime m (n : ℤ) then (1 : ℝ) else 0) =
        ∑ A ∈ n.primeFactors.powerset,
          (-1 : ℝ) ^ A.card *
            ((S.filter (fun m : ℤ ↦ ((∏ p ∈ A, p : ℕ) : ℤ) ∣ m)).card : ℝ) := by
    calc
      (∑ m ∈ S, if IsCoprime m (n : ℤ) then (1 : ℝ) else 0) =
          ∑ m ∈ S, ∑ A ∈ n.primeFactors.powerset,
            if ((∏ p ∈ A, p : ℕ) : ℤ) ∣ m then (-1 : ℝ) ^ A.card else 0 :=
        Finset.sum_congr rfl fun m _ ↦ indicator_isCoprime_eq_sum_powerset hn m
      _ = ∑ A ∈ n.primeFactors.powerset,
            ∑ m ∈ S, if ((∏ p ∈ A, p : ℕ) : ℤ) ∣ m then (-1 : ℝ) ^ A.card else 0 :=
        Finset.sum_comm
      _ = ∑ A ∈ n.primeFactors.powerset,
            (-1 : ℝ) ^ A.card *
              ((S.filter (fun m : ℤ ↦ ((∏ p ∈ A, p : ℕ) : ℤ) ∣ m)).card : ℝ) := by
        refine Finset.sum_congr rfl fun A _ ↦ ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hterm : ∀ A ∈ n.primeFactors.powerset,
      (-1 : ℝ) ^ A.card * ((B : ℝ) / ((∏ p ∈ A, p : ℕ) : ℝ)) - 1 ≤
        (-1 : ℝ) ^ A.card *
          ((S.filter (fun m : ℤ ↦ ((∏ p ∈ A, p : ℕ) : ℤ) ∣ m)).card : ℝ) := by
    intro A hA
    have hA_sub : A ⊆ n.primeFactors := Finset.mem_powerset.mp hA
    have hd_pos : 0 < ∏ p ∈ A, p :=
      Finset.prod_pos fun p hp ↦ (Nat.prime_of_mem_primeFactors (hA_sub hp)).pos
    have habs := abs_card_filter_dvd_Icc_sub_div_le L B (∏ p ∈ A, p) hd_pos
    have herr :
        |(-1 : ℝ) ^ A.card *
            (((S.filter (fun m : ℤ ↦ ((∏ p ∈ A, p : ℕ) : ℤ) ∣ m)).card : ℝ) -
              (B : ℝ) / ((∏ p ∈ A, p : ℕ) : ℝ))| ≤ 1 := by
      rw [abs_mul, show |(-1 : ℝ) ^ A.card| = 1 by simp, one_mul]
      exact habs
    linarith [(abs_le.mp herr).1]
  have hsum_le :
      ∑ A ∈ n.primeFactors.powerset,
          ((-1 : ℝ) ^ A.card * ((B : ℝ) / ((∏ p ∈ A, p : ℕ) : ℝ)) - 1) ≤
        ∑ m ∈ S, if IsCoprime m (n : ℤ) then (1 : ℝ) else 0 := by
    rw [hswap]; exact Finset.sum_le_sum hterm
  have hmain :
      (∑ A ∈ n.primeFactors.powerset,
          ((-1 : ℝ) ^ A.card * ((B : ℝ) / ((∏ p ∈ A, p : ℕ) : ℝ)) - 1)) =
        (B : ℝ) * (Nat.totient n : ℝ) / (n : ℝ) - (2 : ℝ) ^ n.primeFactors.card := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_powerset, nsmul_eq_mul, mul_one,
      Nat.cast_pow, Nat.cast_ofNat]
    have hprod_id :
        (∑ A ∈ n.primeFactors.powerset,
            (-1 : ℝ) ^ A.card * ((B : ℝ) / ((∏ p ∈ A, p : ℕ) : ℝ))) =
          (B : ℝ) * ∑ A ∈ n.primeFactors.powerset, ∏ p ∈ A, (-(p : ℝ)⁻¹) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun A _ ↦ ?_
      rw [Finset.prod_neg, Finset.prod_inv_distrib]
      push_cast; ring
    have htot :
        ∑ A ∈ n.primeFactors.powerset, ∏ p ∈ A, (-(p : ℝ)⁻¹) =
          (Nat.totient n : ℝ) / (n : ℝ) := by
      rw [← Finset.prod_one_add, totient_div_eq_prod_one_sub hn]
      exact Finset.prod_congr rfl fun p _ ↦ by ring
    rw [hprod_id, htot]; ring
  linarith

private lemma one_half_pow_card_primeFactors_le_totient_div {n : ℕ} (hn : n ≠ 0) :
    (1 / 2 : ℝ) ^ n.primeFactors.card ≤ (Nat.totient n : ℝ) / (n : ℝ) := by
  rw [totient_div_eq_prod_one_sub hn, ← Finset.prod_const]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ by norm_num) fun p hp ↦ ?_
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  have hinv : (p : ℝ)⁻¹ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ (by norm_num) hp2
  linarith

private lemma addCircle_norm_coe_le_abs (T : ℝ) (hT : 0 < T) (u : ℝ) :
    ‖(u : AddCircle T)‖ ≤ |u| := by
  rw [AddCircle.norm_eq' T hT]
  have hround : |T⁻¹ * u - round (T⁻¹ * u)| ≤ |T⁻¹ * u| := by simpa using round_le (T⁻¹ * u) 0
  calc
    T * |T⁻¹ * u - round (T⁻¹ * u)| ≤ T * |T⁻¹ * u| := by gcongr
    _ = |T| * |T⁻¹ * u| := by rw [abs_of_pos hT]
    _ = |T * (T⁻¹ * u)| := (abs_mul _ _).symm
    _ = |u| := by rw [mul_inv_cancel_left₀ hT.ne']

/-- For every `c > 0`, for all sufficiently large `n : ℕ`, every block `L + 1, ..., L + ⌊c * n⌋₊`
of consecutive integers contains an integer coprime to `n`. -/
theorem exists_coprime_mem_Icc_eventually {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in Filter.atTop,
      0 < n ∧ ∀ L : ℤ, ∃ m ∈ Finset.Icc (L + 1) (L + (⌊c * n⌋₊ : ℤ)), IsCoprime m (n : ℤ) := by
  obtain ⟨A, hA_pos, hA_bound⟩ :=
    TauCeti.exists_pow_card_primeFactors_le_mul_rpow (C := 4) (ε := 1 / 2) (by norm_num)
      (by norm_num)
  obtain ⟨N, hN⟩ := exists_nat_gt (max (1 : ℝ) (((1 + A) / c) ^ 2))
  rw [eventually_atTop]
  refine ⟨N, fun n hnN ↦ ?_⟩
  have h1N : (1 : ℝ) < N := lt_of_le_of_lt (le_max_left _ _) hN
  have hsqN : ((1 + A) / c) ^ 2 < N := lt_of_le_of_lt (le_max_right _ _) hN
  have hn_gt_one : (1 : ℝ) < n := lt_of_lt_of_le h1N (Nat.cast_le.mpr hnN)
  have hn_pos : 0 < n := by exact_mod_cast lt_trans zero_lt_one hn_gt_one
  refine ⟨hn_pos, fun L ↦ ?_⟩
  let B : ℕ := ⌊c * n⌋₊
  let S : Finset ℤ := Finset.Icc (L + 1) (L + (B : ℤ))
  have hs_ge_one : 1 ≤ Real.sqrt n := by simpa using Real.sqrt_le_sqrt hn_gt_one.le
  have hsq_lt : ((1 + A) / c) ^ 2 < (Real.sqrt n) ^ 2 := by
    rw [Real.sq_sqrt (Nat.cast_nonneg n)]; exact lt_of_lt_of_le hsqN (Nat.cast_le.mpr hnN)
  have hratio_lt : (1 + A) / c < Real.sqrt n :=
    lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg n) hsq_lt
  have h1A_lt : 1 + A < c * Real.sqrt n := by rw [mul_comm]; exact (div_lt_iff₀ hc).mp hratio_lt
  have hmul_s : (1 + A) * Real.sqrt n < c * (Real.sqrt n * Real.sqrt n) := by nlinarith
  have hn_sq : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt (Nat.cast_nonneg n)
  have h1As : 1 + A * Real.sqrt n < c * n := by nlinarith [hmul_s, hn_sq, hs_ge_one]
  have h4_lt : (4 : ℝ) ^ n.primeFactors.card < (B : ℝ) := by
    have hcn_lt : c * n < (B : ℝ) + 1 := Nat.lt_floor_add_one (c * n)
    have hbound := hA_bound n hn_pos.ne'
    rw [← Real.sqrt_eq_rpow] at hbound
    linarith
  have hpow4 : (4 : ℝ) ^ n.primeFactors.card =
      (2 : ℝ) ^ n.primeFactors.card * (2 : ℝ) ^ n.primeFactors.card := by
    rw [← mul_pow]; norm_num
  have hpow2_pos : (0 : ℝ) < (2 : ℝ) ^ n.primeFactors.card := by positivity
  have hhalf : (1 / 2 : ℝ) ^ n.primeFactors.card = ((2 : ℝ) ^ n.primeFactors.card)⁻¹ := by
    rw [one_div, inv_pow]
  have hmain_pos :
      (2 : ℝ) ^ n.primeFactors.card < (B : ℝ) * (Nat.totient n : ℝ) / (n : ℝ) := by
    have hstep1 :
        (2 : ℝ) ^ n.primeFactors.card < (B : ℝ) * (1 / 2 : ℝ) ^ n.primeFactors.card := by
      rw [hhalf, ← div_eq_mul_inv, lt_div_iff₀ hpow2_pos, ← hpow4]
      exact h4_lt
    have hstep2 : (B : ℝ) * (1 / 2 : ℝ) ^ n.primeFactors.card ≤
        (B : ℝ) * (Nat.totient n : ℝ) / (n : ℝ) := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left
        (one_half_pow_card_primeFactors_le_totient_div hn_pos.ne') (Nat.cast_nonneg B)
    linarith
  have hsieve := totient_div_le_sum_indicator_isCoprime L B n hn_pos.ne'
  have hsum_pos : 0 < ∑ m ∈ S, (if IsCoprime m (n : ℤ) then (1 : ℝ) else 0) := by linarith
  by_contra hnone
  push Not at hnone
  have hzero : (∑ m ∈ S, if IsCoprime m (n : ℤ) then (1 : ℝ) else 0) = 0 :=
    Finset.sum_eq_zero fun m hm ↦ by simp [hnone m hm]
  linarith

/-- For every `ε > 0`, eventually every point of `AddCircle T` lies within distance `ε` of a
point of exact additive order `n`. -/
theorem addCircle_univ_subset_approxAddOrderOf_eventually (T : ℝ) [Fact (0 < T)] {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      0 < n ∧ ∀ x : AddCircle T, x ∈ approxAddOrderOf (AddCircle T) n ε := by
  have hT : 0 < T := Fact.out
  have hc : 0 < ε / (2 * T) := div_pos hε (by positivity)
  filter_upwards [exists_coprime_mem_Icc_eventually hc] with n ⟨hn, hcov⟩
  refine ⟨hn, fun x ↦ ?_⟩
  induction x using QuotientAddGroup.induction_on with | H t =>
  let L : ℤ := ⌊(t / T) * n⌋
  obtain ⟨m, hm_mem, hm_cop⟩ := hcov L
  rw [Finset.mem_Icc] at hm_mem
  let y : AddCircle T := ↑((m : ℝ) / n * T)
  have hgcd : m.natAbs.gcd n = 1 := by
    simpa [Int.gcd_def] using Int.isCoprime_iff_gcd_eq_one.mp hm_cop
  have hy_ord : addOrderOf y = n := AddCircle.addOrderOf_div_of_gcd_eq_one' hn hgcd
  have hdist : dist (t : AddCircle T) y < ε := by
    rw [dist_eq_norm, ← QuotientAddGroup.mk_sub]
    have hnorm := addCircle_norm_coe_le_abs T hT (t - (m : ℝ) / n * T)
    have hL_le : (L : ℝ) ≤ (t / T) * n := Int.floor_le ((t / T) * n)
    have hL_gt : (t / T) * n - 1 < (L : ℝ) := Int.sub_one_lt_floor ((t / T) * n)
    have hm_lo : (L : ℝ) + 1 ≤ m := by exact_mod_cast hm_mem.1
    have hm_hi : (m : ℝ) ≤ L + (⌊(ε / (2 * T)) * n⌋₊ : ℕ) := by exact_mod_cast hm_mem.2
    have hB_le : (⌊(ε / (2 * T)) * n⌋₊ : ℝ) ≤ ε / (2 * T) * n := Nat.floor_le (by positivity)
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have heq_sub : t - (m : ℝ) / n * T = (T / n) * ((t / T) * n - m) := by
      field_simp [hT.ne', hnR.ne']
    have habs_sub : |t - (m : ℝ) / n * T| ≤ ε / 2 := by
      rw [heq_sub, abs_mul, abs_of_pos (div_pos hT hnR), abs_sub_comm,
        abs_of_nonneg (by linarith : 0 ≤ (m : ℝ) - (t / T) * n)]
      calc
        T / n * ((m : ℝ) - t / T * n) ≤ T / n * (ε / (2 * T) * n) := by gcongr; linarith
        _ = ε / 2 := by field_simp [hT.ne', hnR.ne']
    linarith
  exact mem_approx_add_orderOf_iff.mpr ⟨y, hy_ord, Metric.mem_ball.mpr hdist⟩

/-- Removing the decaying-radius hypothesis on `AddCircle T`: if `0 ≤ δ n` for all `n` and
`¬ Tendsto δ atTop (𝓝 0)`, then `addWellApproximable (AddCircle T) δ = Set.univ`. -/
theorem addCircle_addWellApproximable_eq_univ_of_not_tendsto {T : ℝ} [Fact (0 < T)]
    {δ : ℕ → ℝ} (hδ_nn : ∀ n, 0 ≤ δ n) (hδ_not : ¬ Tendsto δ atTop (𝓝 0)) :
    addWellApproximable (AddCircle T) δ = Set.univ := by
  rw [Metric.tendsto_atTop] at hδ_not
  push Not at hδ_not
  obtain ⟨ε, hε, hfreq_N⟩ := hδ_not
  have hfreq : ∃ᶠ n : ℕ in Filter.atTop, ε ≤ δ n := by
    rw [Filter.frequently_atTop]
    intro N
    obtain ⟨n, hn, hdist⟩ := hfreq_N N
    refine ⟨n, hn, ?_⟩
    simpa [Real.dist_eq, abs_of_nonneg (hδ_nn n)] using hdist
  have hev := addCircle_univ_subset_approxAddOrderOf_eventually T hε
  have hboth := hfreq.and_eventually hev
  refine Set.eq_univ_iff_forall.mpr fun x ↦ ?_
  rw [mem_add_wellApproximable_iff, blimsup_set_eq_inf_often, Set.mem_ofPred_eq,
    ← Nat.frequently_atTop_iff_infinite]
  refine hboth.mono fun n ⟨hεn, hn_pos, hx⟩ ↦ ⟨hn_pos, ?_⟩
  obtain ⟨y, hy_ord, hball⟩ := mem_approx_add_orderOf_iff.mp (hx x)
  exact mem_approx_add_orderOf_iff.mpr ⟨y, hy_ord, Metric.ball_subset_ball hεn hball⟩

/-- Removing the decaying-radius hypothesis on `ℝ`: if `0 ≤ δ n` for all `n` and
`¬ Tendsto δ atTop (𝓝 0)`, then `wellApproximableSet δ = Set.univ`. -/
theorem wellApproximableSet_eq_univ_of_not_tendsto {δ : ℕ → ℝ} (hδ_nn : ∀ n, 0 ≤ δ n)
    (hδ_not : ¬ Tendsto δ atTop (𝓝 0)) :
    wellApproximableSet δ = Set.univ := by
  rw [← preimage_addWellApproximable_eq,
    addCircle_addWellApproximable_eq_univ_of_not_tendsto (T := 1) hδ_nn hδ_not, Set.preimage_univ]

end Papers.arxiv_2302_00448
