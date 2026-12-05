module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Kenison, Klara Nosan, Mahsa
   Shirmohammadi, James Worrell, "The Membership Problem for Hypergeometric Sequences with
   Quadratic Parameters", arXiv:2303.09204, https://arxiv.org/abs/2303.09204. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_09204.Defs
public import Papers.arxiv_2303_09204.Computability
public import Papers.arxiv_2303_09204.KroneckerCert
public import Papers.arxiv_2303_09204.QuadResMertens
public import Papers.arxiv_2303_09204.LargePrimeDivisorsAux
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# Large Prime Divisors of Quadratic Products over Arithmetic Progressions (Theorem 5)

This file formalizes Claim 7 (`claim-small-prime-F`, `main.tex:490-496`), Claim 8
(`claim-average-prime`, `main.tex:551-559`), and Theorem 5 (`theo:bigprimespolyT`,
`main.tex:452-456`) of Kenison, Nosan, Shirmohammadi, and Worrell, *The Membership Problem
for Hypergeometric Sequences with Quadratic Parameters*, building on the repaired Claim 6 and
Equation (`eq:BOUND`) in `LargePrimeDivisorsAux.lean`.

## Main definitions

- `Papers.arxiv_2303_09204.smallPrimeConst`: explicit constant for effective Claim 7.
- `Papers.arxiv_2303_09204.avgPrimeConst`: explicit constant for effective Claim 8.
- `Papers.arxiv_2303_09204.bigPrimesThresholdNat`: explicit computable threshold for Theorem 5
  parameterized by a `kroneckerL1Cert (-β) N` witness.

## Main results

- `Papers.arxiv_2303_09204.claim_small_prime_F_effective`
- `Papers.arxiv_2303_09204.claim_small_prime_F`: Claim 7 (`main.tex:490-496`).
- `Papers.arxiv_2303_09204.claim_average_prime_effective`
- `Papers.arxiv_2303_09204.claim_average_prime`: Claim 8 (`main.tex:551-559`).
- `Papers.arxiv_2303_09204.theo_bigprimespolyT_effective`: effective Theorem 5.
- `Papers.arxiv_2303_09204.theo_bigprimespolyT`: Theorem 5 (`main.tex:452-456`).
-/

namespace Papers.arxiv_2303_09204

public section

/-! ### Claim 7: Small Primes `p < n` -/

private lemma bad_prime_val_bound {β : ℤ} (hβ : ¬ IsSquare (-β)) {a b : ℚ}
    (ha : 0 ≤ a) (hab : a < b) {c d n p : ℕ} (hn : 2 ≤ n) (hp : p.Prime) :
    (((quadProd β a b c d n).natAbs.factorization p : ℕ) : ℝ) ≤
      (((2 * β.natAbs + 5) * ((⌈b⌉₊ + 1) * n + 1) +
        4 * ((⌈b⌉₊ + 1) ^ 2 + β.natAbs + 3) * n : ℕ) : ℝ) := by
  have hb_pos : 0 < b := lt_of_le_of_lt ha hab
  have hβ0 : β ≠ 0 := fun h0 ↦ hβ (by rw [h0, neg_zero]; exact ⟨0, by ring⟩)
  set r : ℕ := β.natAbs.factorization p
  have hr_le : r ≤ β.natAbs := by
    have hpow : p ^ r ≤ β.natAbs :=
      Nat.le_of_dvd (Int.natAbs_pos.mpr hβ0) (Nat.ordProj_dvd β.natAbs p)
    have hlt : r < p ^ r := Nat.lt_pow_self hp.one_lt
    omega
  set M : ℕ := (⌈b⌉₊ + 1) * n
  have hI_sub : intervalAP a b c d n ⊆ Finset.Icc 0 M := by
    intro k hk
    have hk_le : (k : ℚ) ≤ b * (n : ℚ) := ((mem_intervalAP_iff hb_pos.le).mp hk).2.1
    have h1 : b ≤ (⌈b⌉₊ : ℚ) + 1 := le_trans (Nat.le_ceil b) (by linarith)
    have h2 : (k : ℚ) ≤ (M : ℚ) := by
      simp only [M]; push_cast
      exact le_trans hk_le (mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg n))
    exact Finset.mem_Icc.mpr ⟨Nat.zero_le k, by exact_mod_cast h2⟩
  rw [quadProd_factorization_eq_sum hβ]
  have hsum_le_M : ∑ k ∈ intervalAP a b c d n, (((k : ℤ) ^ 2 + β).natAbs).factorization p ≤
      ∑ k ∈ Finset.Icc 0 M, (((k : ℤ) ^ 2 + β).natAbs).factorization p :=
    Finset.sum_le_sum_of_subset hI_sub
  by_cases hodd : r % 2 = 1
  · have hterm : ∀ k ∈ Finset.Icc 0 M, (((k : ℤ) ^ 2 + β).natAbs).factorization p ≤ r := by
      intro k _
      by_contra hgt
      push Not at hgt
      have hpr1 : p ^ (r + 1) ∣ ((k : ℤ) ^ 2 + β).natAbs :=
        (hp.pow_dvd_iff_le_factorization
          (Int.natAbs_ne_zero.mpr (fun h0 ↦ hβ ⟨k, by linarith⟩))).mpr hgt
      have hpr1_z : ((p ^ (r + 1) : ℕ) : ℤ) ∣ (k : ℤ) ^ 2 + β := Int.natCast_dvd.mpr hpr1
      have hpr_b : ((p ^ r : ℕ) : ℤ) ∣ β := Int.natCast_dvd.mpr (Nat.ordProj_dvd β.natAbs p)
      have hpr_k2 : ((p ^ r : ℕ) : ℤ) ∣ (k : ℤ) ^ 2 := by
        have h1 : ((p ^ r : ℕ) : ℤ) ∣ (k : ℤ) ^ 2 + β :=
          dvd_trans (by exact_mod_cast pow_dvd_pow p (Nat.le_succ r)) hpr1_z
        exact (dvd_add_left hpr_b).mp h1
      have hpr_k2_nat : p ^ r ∣ k ^ 2 := by
        have := Int.natCast_dvd.mp hpr_k2
        simpa [Int.natAbs_pow] using this
      have hk_ge : (r + 1) / 2 ≤ k.factorization p ∨ k = 0 := by
        by_cases hk0 : k = 0
        · exact Or.inr hk0
        · left
          have h1 := (hp.pow_dvd_iff_le_factorization (pow_ne_zero 2 hk0)).mp hpr_k2_nat
          rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at h1
          omega
      have hpr1_k2 : ((p ^ (r + 1) : ℕ) : ℤ) ∣ (k : ℤ) ^ 2 := by
        rcases hk_ge with hle | rfl
        · have hd : p ^ ((r + 1) / 2) ∣ k :=
            (hp.pow_dvd_iff_le_factorization (by intro h0; subst h0; simp at hle; omega)).mpr hle
          have hd2 : (p ^ ((r + 1) / 2)) ^ 2 ∣ k ^ 2 := pow_dvd_pow_of_dvd hd 2
          rw [← pow_mul] at hd2
          have hexp : r + 1 ≤ (r + 1) / 2 * 2 := by omega
          exact_mod_cast dvd_trans (pow_dvd_pow p hexp) hd2
        · simp
      have hpr1_b : p ^ (r + 1) ∣ β.natAbs :=
        Int.natCast_dvd.mp ((dvd_add_right hpr1_k2).mp hpr1_z)
      have hle_r := (hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hβ0)).mp hpr1_b
      omega
    have hnat_bound : ∑ k ∈ intervalAP a b c d n, (((k : ℤ) ^ 2 + β).natAbs).factorization p ≤
        r * (M + 1) := by
      calc _ ≤ ∑ k ∈ Finset.Icc 0 M, (((k : ℤ) ^ 2 + β).natAbs).factorization p := hsum_le_M
        _ ≤ ∑ _k ∈ Finset.Icc 0 M, r := Finset.sum_le_sum hterm
        _ = r * (M + 1) := by simp [Finset.sum_const, Nat.card_Icc, mul_comm]
    have hle_big : r * (M + 1) ≤ (2 * β.natAbs + 5) * (M + 1) +
        4 * ((⌈b⌉₊ + 1) ^ 2 + β.natAbs + 3) * n := by nlinarith
    exact_mod_cast le_trans hnat_bound hle_big
  · set s : ℕ := r / 2
    have hr_eq : r = 2 * s := by omega
    have hp2s_dvd : ((p ^ (2 * s) : ℕ) : ℤ) ∣ β := by
      rw [← hr_eq]; exact Int.natCast_dvd.mpr (Nat.ordProj_dvd β.natAbs p)
    rcases hp2s_dvd with ⟨β', hβ_eq⟩
    have hp_ndvd_β' : ¬ ((p : ℤ) ∣ β') := by
      intro hd
      have hpr1 : ((p ^ (r + 1) : ℕ) : ℤ) ∣ β := by
        rw [hβ_eq, hr_eq, pow_succ, Nat.cast_mul]
        exact mul_dvd_mul_left _ hd
      have hle := (hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hβ0)).mp
        (Int.natCast_dvd.mp hpr1)
      omega
    have hβ'_not_sq : ¬ IsSquare (-β') := by
      rintro ⟨u, hu⟩
      apply hβ
      refine ⟨(p ^ s : ℕ) * u, ?_⟩
      have h1 : ((p ^ (2 * s) : ℕ) : ℤ) = ((p ^ s : ℕ) : ℤ) * ((p ^ s : ℕ) : ℤ) := by
        rw [← Nat.cast_mul, ← pow_add]; congr 2; omega
      rw [hβ_eq, h1]
      linear_combination ((p ^ s : ℕ) : ℤ) * ((p ^ s : ℕ) : ℤ) * hu
    have hβ'_le : β'.natAbs ≤ β.natAbs := by
      rw [hβ_eq, Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.le_mul_of_pos_left _ (pow_pos hp.pos _)
    have hterm_split : ∀ k ∈ Finset.Icc 0 M,
        (((k : ℤ) ^ 2 + β).natAbs).factorization p ≤
          2 * s + if p ^ s ∣ k then ((( (k / p ^ s : ℕ) : ℤ) ^ 2 + β').natAbs).factorization p
            else 0 := by
      intro k _
      by_cases hps : p ^ s ∣ k
      · simp only [hps, ↓reduceIte]
        have hk_eq : k = p ^ s * (k / p ^ s) := (Nat.mul_div_cancel' hps).symm
        have hfac_eq : (k : ℤ) ^ 2 + β =
            ((p ^ (2 * s) : ℕ) : ℤ) * (((k / p ^ s : ℕ) : ℤ) ^ 2 + β') := by
          conv_lhs => rw [hk_eq, hβ_eq]
          push_cast; rw [mul_pow, ← pow_mul, mul_comm s 2]; ring
        rw [hfac_eq, Int.natAbs_mul, Int.natAbs_natCast]
        have hne1 : p ^ (2 * s) ≠ 0 := pow_ne_zero _ hp.ne_zero
        have hne2 : (((k / p ^ s : ℕ) : ℤ) ^ 2 + β').natAbs ≠ 0 :=
          Int.natAbs_ne_zero.mpr (fun h0 ↦ hβ'_not_sq ⟨(k / p ^ s : ℕ), by linarith⟩)
        rw [Nat.factorization_mul hne1 hne2, Finsupp.add_apply, hp.factorization_pow,
          Finsupp.single_eq_same]
      · simp only [hps, ↓reduceIte, add_zero]
        by_contra hgt
        push Not at hgt
        have h2s_dvd : ((p ^ (2 * s) : ℕ) : ℤ) ∣ (k : ℤ) ^ 2 + β :=
          Int.natCast_dvd.mpr ((hp.pow_dvd_iff_le_factorization
            (Int.natAbs_ne_zero.mpr (fun h0 ↦ hβ ⟨k, by linarith⟩))).mpr (by omega))
        have h2s_k2 : p ^ (2 * s) ∣ k ^ 2 := by
          have := (dvd_add_left (by rw [hβ_eq]; exact dvd_mul_right _ _)).mp h2s_dvd
          simpa [Int.natAbs_pow] using Int.natCast_dvd.mp this
        have hk0 : k ≠ 0 := fun h0 ↦ hps (h0 ▸ dvd_zero _)
        have hle := (hp.pow_dvd_iff_le_factorization (pow_ne_zero 2 hk0)).mp h2s_k2
        rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hle
        exact hps ((hp.pow_dvd_iff_le_factorization hk0).mpr (by omega))
    set Kpow : ℕ := (⌈b⌉₊ + 1) ^ 2 + β.natAbs + 3
    set E : ℕ := Kpow * n
    have hm_le_E : ∀ m ∈ Finset.Icc 0 M,
        (((m : ℤ) ^ 2 + β').natAbs).factorization p ≤ E := by
      intro m hm
      have hmM : m ≤ M := (Finset.mem_Icc.mp hm).2
      have hne : ((m : ℤ) ^ 2 + β').natAbs ≠ 0 :=
        Int.natAbs_ne_zero.mpr (fun h0 ↦ hβ'_not_sq ⟨m, by linarith⟩)
      have hval_le : ((m : ℤ) ^ 2 + β').natAbs ≤ 2 ^ E := by
        have h1 : ((m : ℤ) ^ 2 + β').natAbs ≤ m ^ 2 + β'.natAbs := by
          have := Int.natAbs_add_le ((m : ℤ) ^ 2) β'
          rwa [← Int.natCast_pow, Int.natAbs_natCast] at this
        have h2 : m ^ 2 + β'.natAbs ≤ ((⌈b⌉₊ + 1) ^ 2 + β.natAbs) * n ^ 2 := by
          have hm2 : m ^ 2 ≤ (⌈b⌉₊ + 1) ^ 2 * n ^ 2 := by
            have : m ≤ (⌈b⌉₊ + 1) * n := hmM
            nlinarith
          have hn2 : 1 ≤ n ^ 2 := by nlinarith
          have hβn : β'.natAbs ≤ β.natAbs * n ^ 2 :=
            le_trans hβ'_le (Nat.le_mul_of_pos_right _ hn2)
          nlinarith
        have h3 : ((⌈b⌉₊ + 1) ^ 2 + β.natAbs) * n ^ 2 ≤ 2 ^ E := by
          have hpow1 : (⌈b⌉₊ + 1) ^ 2 + β.natAbs ≤ 2 ^ ((⌈b⌉₊ + 1) ^ 2 + β.natAbs) :=
            (Nat.lt_pow_self (by decide : 1 < 2)).le
          have hpow2 : n ^ 2 ≤ 2 ^ (2 * n) := by
            have hn2 := (Nat.lt_pow_self (by decide : 1 < 2) (n := n)).le
            calc n ^ 2 ≤ (2 ^ n) ^ 2 := Nat.pow_le_pow_left hn2 2
              _ = 2 ^ (2 * n) := by rw [← pow_mul, mul_comm]
          have hexp : (⌈b⌉₊ + 1) ^ 2 + β.natAbs + 2 * n ≤ E := by
            simp only [E, Kpow]; nlinarith
          calc ((⌈b⌉₊ + 1) ^ 2 + β.natAbs) * n ^ 2
              ≤ 2 ^ ((⌈b⌉₊ + 1) ^ 2 + β.natAbs) * 2 ^ (2 * n) := Nat.mul_le_mul hpow1 hpow2
            _ = 2 ^ ((⌈b⌉₊ + 1) ^ 2 + β.natAbs + 2 * n) := (pow_add 2 _ _).symm
            _ ≤ 2 ^ E := Nat.pow_le_pow_right (by decide) hexp
        exact le_trans (le_trans h1 h2) h3
      set e := (((m : ℤ) ^ 2 + β').natAbs).factorization p
      have hpe : 2 ^ e ≤ 2 ^ E := by
        calc 2 ^ e ≤ p ^ e := Nat.pow_le_pow_left hp.two_le e
          _ ≤ ((m : ℤ) ^ 2 + β').natAbs :=
            Nat.le_of_dvd (Nat.pos_of_ne_zero hne) (Nat.ordProj_dvd _ p)
          _ ≤ 2 ^ E := hval_le
      exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpe
    have hcard_m : ∀ e ∈ Finset.Icc 1 E,
        ((Finset.Icc 0 M).filter (fun (m : ℕ) ↦ p ^ e ∣ ((m : ℤ) ^ 2 + β').natAbs)).card ≤
          4 * (M / p ^ e + 1) := by
      intro e he
      have he1 : 1 ≤ e := (Finset.mem_Icc.mp he).1
      have : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
      set roots := (Finset.univ : Finset (ZMod (p ^ e))).filter
        (fun x ↦ x ^ 2 + (β' : ZMod (p ^ e)) = 0)
      have hroots_le : roots.card ≤ 4 := by
        by_cases hp2 : p = 2
        · subst hp2
          exact card_sq_add_roots_zmod_two_pow_le_four he1 hp_ndvd_β'
        · exact le_trans
            (card_sq_add_roots_zmod_prime_pow_le_two hp hp2 he1 hp_ndvd_β') (by decide)
      have hsub : (Finset.Icc 0 M).filter (fun (m : ℕ) ↦ p ^ e ∣ ((m : ℤ) ^ 2 + β').natAbs) ⊆
          roots.biUnion
            (fun r ↦ (Finset.Icc 0 M).filter (fun (m : ℕ) ↦ (m : ZMod (p ^ e)) = r)) := by
        intro m hm
        rcases Finset.mem_filter.mp hm with ⟨hmI, hdvd⟩
        have hzero : (m : ZMod (p ^ e)) ^ 2 + (β' : ZMod (p ^ e)) = 0 := by
          have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ e)).mpr (Int.natCast_dvd.mpr hdvd)
          simpa using hz
        exact Finset.mem_biUnion.mpr ⟨(m : ZMod (p ^ e)),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzero⟩, Finset.mem_filter.mpr ⟨hmI, rfl⟩⟩
      calc ((Finset.Icc 0 M).filter (fun (m : ℕ) ↦ p ^ e ∣ ((m : ℤ) ^ 2 + β').natAbs)).card
          ≤ (roots.biUnion (fun r ↦ (Finset.Icc 0 M).filter
              (fun (m : ℕ) ↦ (m : ZMod (p ^ e)) = r))).card := Finset.card_le_card hsub
        _ ≤ ∑ r ∈ roots,
              ((Finset.Icc 0 M).filter (fun (m : ℕ) ↦ (m : ZMod (p ^ e)) = r)).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _r ∈ roots, (M / p ^ e + 1) :=
            Finset.sum_le_sum fun r _ ↦ by
              simpa using card_Icc_mod_eq_le 0 M (p ^ e) (Nat.one_le_pow e p hp.pos) r
        _ = roots.card * (M / p ^ e + 1) := by simp [Finset.sum_const]
        _ ≤ 4 * (M / p ^ e + 1) := Nat.mul_le_mul_right _ hroots_le
    have hsum_m_real : ((∑ m ∈ Finset.Icc 0 M,
        (((m : ℤ) ^ 2 + β').natAbs).factorization p : ℕ) : ℝ) ≤
        4 * (M : ℝ) + 4 * (E : ℝ) := by
      rw [sum_factorization_eq_sum_card_pow_dvd _ _
        (fun m _ ↦ Int.natAbs_ne_zero.mpr (fun h0 ↦ hβ'_not_sq ⟨m, by linarith⟩)) hp hm_le_E]
      have h1 : ((∑ e ∈ Finset.Icc 1 E,
          ((Finset.Icc 0 M).filter
            (fun (m : ℕ) ↦ p ^ e ∣ ((m : ℤ) ^ 2 + β').natAbs)).card : ℕ) : ℝ) ≤
          ∑ e ∈ Finset.Icc 1 E, (4 * ((M : ℝ) / ((p ^ e : ℕ) : ℝ) + 1)) := by
        push_cast
        refine Finset.sum_le_sum fun e he ↦ ?_
        have hc_le : (((Finset.Icc 0 M).filter
            (fun (m : ℕ) ↦ p ^ e ∣ ((m : ℤ) ^ 2 + β').natAbs)).card : ℝ) ≤
            4 * (((M / p ^ e : ℕ) : ℝ) + 1) := by exact_mod_cast hcard_m e he
        have hdiv : ((M / p ^ e : ℕ) : ℝ) ≤ (M : ℝ) / ((p ^ e : ℕ) : ℝ) := by
          rw [le_div_iff₀ (Nat.cast_pos.mpr (pow_pos hp.pos e))]
          exact_mod_cast Nat.div_mul_le_self M (p ^ e)
        rw [Nat.cast_pow] at hdiv
        linarith
      have heq : ∑ e ∈ Finset.Icc 1 E, (4 * ((M : ℝ) / ((p ^ e : ℕ) : ℝ) + 1)) =
          4 * (M : ℝ) * (∑ e ∈ Finset.Icc 1 E, (1 : ℝ) / ((p ^ e : ℕ) : ℝ)) + 4 * (E : ℝ) := by
        have h2 : ∀ e ∈ Finset.Icc 1 E,
            4 * ((M : ℝ) / ((p ^ e : ℕ) : ℝ) + 1) =
              4 * (M : ℝ) * ((1 : ℝ) / ((p ^ e : ℕ) : ℝ)) + 4 := fun e _ ↦ by ring
        rw [Finset.sum_congr rfl h2, Finset.sum_add_distrib, ← Finset.mul_sum]
        simp [Finset.sum_const, Nat.card_Icc]; ring
      rw [heq] at h1
      have hgeom := geom_sum_inv_prime_pow_le (E := E) hp
      have hp1_ge : (1 : ℝ) ≤ (p : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
        linarith
      have hinv_le1 : 1 / ((p : ℝ) - 1) ≤ 1 := by rw [div_le_one (by linarith)]; exact hp1_ge
      have hmul : 4 * (M : ℝ) * (∑ e ∈ Finset.Icc 1 E, (1 : ℝ) / ((p ^ e : ℕ) : ℝ)) ≤
          4 * (M : ℝ) := by
        have := mul_le_mul_of_nonneg_left (le_trans hgeom hinv_le1)
          (by positivity : (0 : ℝ) ≤ 4 * (M : ℝ))
        linarith
      linarith
    have hsum_k_le : ∑ k ∈ Finset.Icc 0 M, (((k : ℤ) ^ 2 + β).natAbs).factorization p ≤
        2 * s * (M + 1) + ∑ m ∈ Finset.Icc 0 M, (((m : ℤ) ^ 2 + β').natAbs).factorization p := by
      have h1 := Finset.sum_le_sum hterm_split
      rw [Finset.sum_add_distrib] at h1
      simp only [Finset.sum_const, Nat.card_Icc, Nat.sub_zero, smul_eq_mul, mul_comm (M + 1)] at h1
      refine le_trans h1 (Nat.add_le_add_left ?_ _)
      rw [← Finset.sum_filter]
      have hinj : Set.InjOn (fun k : ℕ ↦ k / p ^ s)
          (((Finset.Icc 0 M).filter (fun k ↦ p ^ s ∣ k) : Finset ℕ) : Set ℕ) := by
        intro k₁ hk₁ k₂ hk₂ heq
        dsimp only at heq
        have hd1 := (Finset.mem_filter.mp hk₁).2
        have hd2 := (Finset.mem_filter.mp hk₂).2
        rw [← Nat.mul_div_cancel' hd1, ← Nat.mul_div_cancel' hd2, heq]
      have hmaps : Set.MapsTo (fun k : ℕ ↦ k / p ^ s)
          (((Finset.Icc 0 M).filter (fun k ↦ p ^ s ∣ k) : Finset ℕ) : Set ℕ)
          ((Finset.Icc 0 M : Finset ℕ) : Set ℕ) := by
        intro k hk
        have hkM := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).2
        exact Finset.mem_Icc.mpr ⟨Nat.zero_le _, le_trans (Nat.div_le_self k _) hkM⟩
      have hsum_img : ∑ k ∈ (Finset.Icc 0 M).filter (fun k ↦ p ^ s ∣ k),
          ((((k / p ^ s : ℕ) : ℤ) ^ 2 + β').natAbs).factorization p =
          ∑ m ∈ ((Finset.Icc 0 M).filter (fun k ↦ p ^ s ∣ k)).image (fun k ↦ k / p ^ s),
            (((m : ℤ) ^ 2 + β').natAbs).factorization p :=
        (Finset.sum_image (f := fun m : ℕ ↦ (((m : ℤ) ^ 2 + β').natAbs).factorization p)
          (fun x hx y hy h ↦ hinj hx hy h)).symm
      rw [hsum_img]
      refine Finset.sum_le_sum_of_subset fun m hm ↦ ?_
      rcases Finset.mem_image.mp hm with ⟨k, hk, rfl⟩
      exact hmaps hk
    have hreal_tot : ((∑ k ∈ intervalAP a b c d n,
        (((k : ℤ) ^ 2 + β).natAbs).factorization p : ℕ) : ℝ) ≤
        2 * (s : ℝ) * ((M : ℝ) + 1) + (4 * (M : ℝ) + 4 * (E : ℝ)) := by
      have hnat : ((∑ k ∈ intervalAP a b c d n,
          (((k : ℤ) ^ 2 + β).natAbs).factorization p : ℕ) : ℝ) ≤
          ((2 * s * (M + 1) + ∑ m ∈ Finset.Icc 0 M,
            (((m : ℤ) ^ 2 + β').natAbs).factorization p : ℕ) : ℝ) :=
        by exact_mod_cast le_trans hsum_le_M hsum_k_le
      push_cast at hnat hsum_m_real ⊢
      linarith
    have hs_le : (2 * s : ℝ) ≤ (2 * β.natAbs : ℝ) := by
      exact_mod_cast (by omega : 2 * s ≤ 2 * β.natAbs)
    have hM1_nn : (0 : ℝ) ≤ ((⌈b⌉₊ : ℝ) + 1) * (n : ℝ) + 1 := by positivity
    push_cast
    simp only [M, E, Kpow] at hreal_tot ⊢
    push_cast at hreal_tot ⊢
    nlinarith

private lemma sum_log_div_sq_sub_le (M : ℕ) :
    ∑ p ∈ Nat.primesLE M, Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 8 := by
  have hsub : Nat.primesLE M ⊆ Finset.Icc 2 (max 2 M) := by
    intro p hp
    exact Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primesLE hp).two_le,
      le_trans (Nat.le_of_mem_primesLE hp) (le_max_right 2 M)⟩
  have h1 : ∑ p ∈ Nat.primesLE M, Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤
      ∑ m ∈ Finset.Icc 2 (max 2 M), Real.log (m : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun m hm _ ↦ ?_
    have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hm).1
    exact div_nonneg (Real.log_nonneg (by linarith)) (by nlinarith)
  have hterm : ∀ m ∈ Finset.Icc 2 (max 2 M),
      Real.log (m : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) ≤
        8 * (1 / Real.sqrt ((m - 1 : ℕ) : ℝ) - 1 / Real.sqrt (m : ℝ)) := by
    intro m hm
    have hm2 : 2 ≤ m := (Finset.mem_Icc.mp hm).1
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - 1)
    have hcast_sub : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
    have hsqrt_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
    have hsqrt1_pos : 0 < Real.sqrt ((m - 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hm1_pos
    have hlog_le : Real.log (m : ℝ) ≤ 2 * Real.sqrt (m : ℝ) := by
      have := Real.log_le_sub_one_of_pos hsqrt_pos
      rw [Real.log_sqrt hm_pos.le] at this; linarith
    have hm_half : (m : ℝ) / 2 ≤ (m : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
      linarith
    have hpart1 : Real.log (m : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) ≤
        4 / ((m : ℝ) * Real.sqrt (m : ℝ)) := by
      rw [div_le_div_iff₀ (mul_pos hm_pos (by linarith)) (mul_pos hm_pos hsqrt_pos)]
      have hsq : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) := Real.mul_self_sqrt hm_pos.le
      have hA : Real.log (m : ℝ) * ((m : ℝ) * Real.sqrt (m : ℝ)) ≤ 2 * (m : ℝ) * (m : ℝ) := by
        have := mul_le_mul_of_nonneg_right hlog_le (mul_nonneg hm_pos.le hsqrt_pos.le)
        nlinarith
      nlinarith
    have hpart2 : 1 / ((m : ℝ) * Real.sqrt (m : ℝ)) ≤
        2 * (1 / Real.sqrt ((m - 1 : ℕ) : ℝ) - 1 / Real.sqrt (m : ℝ)) := by
      have hsqrt_le : Real.sqrt ((m - 1 : ℕ) : ℝ) ≤ Real.sqrt (m : ℝ) :=
        Real.sqrt_le_sqrt (by rw [hcast_sub]; linarith)
      have hdiff_sq : (Real.sqrt (m : ℝ) - Real.sqrt ((m - 1 : ℕ) : ℝ)) *
          (Real.sqrt (m : ℝ) + Real.sqrt ((m - 1 : ℕ) : ℝ)) = 1 := by
        have : (Real.sqrt (m : ℝ) - Real.sqrt ((m - 1 : ℕ) : ℝ)) *
            (Real.sqrt (m : ℝ) + Real.sqrt ((m - 1 : ℕ) : ℝ)) =
            Real.sqrt (m : ℝ) ^ 2 - Real.sqrt ((m - 1 : ℕ) : ℝ) ^ 2 := by ring
        rw [this, Real.sq_sqrt hm_pos.le, Real.sq_sqrt hm1_pos.le, hcast_sub]; ring
      have hprod_le : Real.sqrt ((m - 1 : ℕ) : ℝ) * Real.sqrt (m : ℝ) *
          (Real.sqrt (m : ℝ) + Real.sqrt ((m - 1 : ℕ) : ℝ)) ≤
          2 * (m : ℝ) * Real.sqrt (m : ℝ) := by
        have hsq : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) := Real.mul_self_sqrt hm_pos.le
        nlinarith
      have hinv_diff : 1 / Real.sqrt ((m - 1 : ℕ) : ℝ) - 1 / Real.sqrt (m : ℝ) =
          1 / (Real.sqrt ((m - 1 : ℕ) : ℝ) * Real.sqrt (m : ℝ) *
            (Real.sqrt (m : ℝ) + Real.sqrt ((m - 1 : ℕ) : ℝ))) := by
        have hsum_pos : 0 < Real.sqrt (m : ℝ) + Real.sqrt ((m - 1 : ℕ) : ℝ) := by linarith
        field_simp [hsqrt1_pos.ne', hsqrt_pos.ne', hsum_pos.ne']
        linarith [hdiff_sq]
      rw [hinv_diff]
      have hle_inv : 1 / (2 * (m : ℝ) * Real.sqrt (m : ℝ)) ≤
          1 / (Real.sqrt ((m - 1 : ℕ) : ℝ) * Real.sqrt (m : ℝ) *
            (Real.sqrt (m : ℝ) + Real.sqrt ((m - 1 : ℕ) : ℝ))) :=
        one_div_le_one_div_of_le (by positivity) hprod_le
      have heq : 2 * (1 / (2 * (m : ℝ) * Real.sqrt (m : ℝ))) =
          1 / ((m : ℝ) * Real.sqrt (m : ℝ)) := by field_simp [hm_pos.ne', hsqrt_pos.ne']
      linarith
    have h4 : 4 / ((m : ℝ) * Real.sqrt (m : ℝ)) = 4 * (1 / ((m : ℝ) * Real.sqrt (m : ℝ))) := by
      ring
    linarith
  have htele : ∀ K : ℕ, 2 ≤ K →
      ∑ m ∈ Finset.Icc 2 K, (1 / Real.sqrt ((m - 1 : ℕ) : ℝ) - 1 / Real.sqrt (m : ℝ)) =
        1 - 1 / Real.sqrt (K : ℝ) := by
    intro K hK
    induction K with
    | zero => omega
    | succ k ih =>
      by_cases hk : k = 1
      · subst hk; simp
      · rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ k + 1), ih (by omega)]
        simp only [Nat.add_sub_cancel]; ring
  calc ∑ p ∈ Nat.primesLE M, Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))
      ≤ ∑ m ∈ Finset.Icc 2 (max 2 M), Real.log (m : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) := h1
    _ ≤ ∑ m ∈ Finset.Icc 2 (max 2 M),
          8 * (1 / Real.sqrt ((m - 1 : ℕ) : ℝ) - 1 / Real.sqrt (m : ℝ)) := Finset.sum_le_sum hterm
    _ = 8 * (1 - 1 / Real.sqrt ((max 2 M : ℕ) : ℝ)) := by
        rw [← Finset.mul_sum, htele (max 2 M) (le_max_left 2 M)]
    _ ≤ 8 := by
        have : 0 ≤ 1 / Real.sqrt ((max 2 M : ℕ) : ℝ) := by positivity
        linarith

private lemma primeCounting_mul_log_le_six_mul {n : ℕ} (hn : 2 ≤ n) :
    (Nat.primeCounting n : ℝ) * Real.log (n : ℝ) ≤ 6 * (n : ℝ) := by
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn1
  have hpi := Chebyshev.pi_le_log4_mul_div hn1
  rw [Nat.floor_natCast, Real.log_sqrt hn_pos.le] at hpi
  have hmul := mul_le_mul_of_nonneg_right hpi hlog_pos.le
  have hterm1 : Real.log 4 * (n : ℝ) / (Real.log (n : ℝ) / 2) * Real.log (n : ℝ) =
      2 * Real.log 4 * (n : ℝ) := by field_simp [hlog_pos.ne']
  have hlog4 : Real.log 4 ≤ 2 := by
    have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [h4, Real.log_pow]; norm_num
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
  have hsqrt_log : Real.sqrt (n : ℝ) * Real.log (n : ℝ) ≤ 2 * (n : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hn_pos)
    rw [Real.log_sqrt hn_pos.le] at h1
    have h2 : Real.log (n : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by linarith
    have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
    nlinarith [Real.sqrt_nonneg (n : ℝ)]
  rw [add_mul, hterm1] at hmul
  nlinarith

/-- Explicit constant `C_small` for Claim 7 (`claim-small-prime-F`) parameterized by `N`
from `kroneckerL1Cert (-β) N = true`. -/
def smallPrimeConst (β : ℤ) (b : ℚ) (c N : ℕ) : ℕ :=
  let B := ⌈b⌉₊ + 1
  let Kpow := B ^ 2 + β.natAbs + 3
  let eps2 := 2 * Kpow + 6
  let Mbad := 2 * β.natAbs * c
  let Cbad := Mbad * Mbad * ((2 * β.natAbs + 5) * (B + 1) + 4 * Kpow)
  Cbad + 6 * eps2 + 2 * B * (7 * N + β.natAbs + 18) + 2

/-- **Effective Claim 7 (`claim-small-prime-F`, `main.tex:490-496`)**: whenever
`kroneckerL1Cert (-β) N = true`, for every `n ≥ 2`,
`∑_{p < n, p ∣ F_n} v_p(F_n) log p ≤ A n log n + C_small n`. -/
theorem claim_small_prime_F_effective {β : ℤ} (hβ : ¬ IsSquare (-β)) {a b : ℚ}
    (ha : 0 ≤ a) (hab : a < b) {c d N n : ℕ} (hc : 1 ≤ c)
    (hcert : kroneckerL1Cert (-β) N = true) (hn : 2 ≤ n) :
    ∑ p ∈ (quadProd β a b c d n).natAbs.primeFactors.filter (· < n),
        (((quadProd β a b c d n).natAbs.factorization p : ℕ) : ℝ) * Real.log (p : ℝ) ≤
      (((b - a : ℚ) : ℝ) / (c : ℝ)) * (n : ℝ) * Real.log (n : ℝ) +
        (smallPrimeConst β b c N : ℝ) * (n : ℝ) := by
  have hb_pos : 0 < b := lt_of_le_of_lt ha hab
  have hβ0 : β ≠ 0 := fun h0 ↦ hβ (by rw [h0, neg_zero]; exact ⟨0, by ring⟩)
  have hA_le : (((b - a : ℚ) : ℝ) / (c : ℝ)) ≤ ((⌈b⌉₊ + 1 : ℕ) : ℝ) := by
    have h1 : b - a ≤ ((⌈b⌉₊ + 1 : ℕ) : ℚ) := by
      have := Nat.le_ceil b
      have : (⌈b⌉₊ : ℚ) ≤ ((⌈b⌉₊ + 1 : ℕ) : ℚ) := by exact_mod_cast Nat.le_succ _
      linarith
    have h2 : (b - a) / (c : ℚ) ≤ b - a := by
      rw [div_le_iff₀ (by exact_mod_cast hc : (0 : ℚ) < (c : ℚ))]
      have h1c : (1 : ℚ) ≤ (c : ℚ) := by exact_mod_cast hc
      nlinarith [sub_pos.mpr hab]
    exact_mod_cast le_trans h2 h1
  set P_lt := (quadProd β a b c d n).natAbs.primeFactors.filter (· < n)
  set S_n := P_lt.filter (fun (p : ℕ) ↦ p ≠ 2 ∧ ¬ ((p : ℤ) ∣ β) ∧ ¬ (p ∣ c))
  set B_n := P_lt.filter (fun (p : ℕ) ↦ ¬ (p ≠ 2 ∧ ¬ ((p : ℤ) ∣ β) ∧ ¬ (p ∣ c)))
  have hpart : ∑ p ∈ P_lt,
      (((quadProd β a b c d n).natAbs.factorization p : ℕ) : ℝ) * Real.log (p : ℝ) =
      (∑ p ∈ S_n, (((quadProd β a b c d n).natAbs.factorization p : ℕ) : ℝ) * Real.log (p : ℝ)) +
      (∑ p ∈ B_n, (((quadProd β a b c d n).natAbs.factorization p : ℕ) : ℝ) * Real.log (p : ℝ))
        := by
    rw [Finset.sum_filter_add_sum_filter_not]
  rw [hpart]
  set B := ⌈b⌉₊ + 1
  set Kpow := B ^ 2 + β.natAbs + 3
  set eps2 := 2 * Kpow + 6
  set Mbad := 2 * β.natAbs * c
  have hMbad_pos : 1 ≤ Mbad := by
    have h1 : 1 ≤ β.natAbs := Int.natAbs_pos.mpr hβ0
    have hmul : 1 * 1 ≤ β.natAbs * c := Nat.mul_le_mul h1 hc
    simp only [Mbad]; nlinarith
  have hbad_sum : ∑ p ∈ B_n,
      (((quadProd β a b c d n).natAbs.factorization p : ℕ) : ℝ) * Real.log (p : ℝ) ≤
      ((Mbad * Mbad * ((2 * β.natAbs + 5) * (B + 1) + 4 * Kpow) : ℕ) : ℝ) * (n : ℝ) := by
    have hBn_sub : B_n ⊆ Finset.Icc 1 Mbad := by
      intro p hp
      have hpP := (Finset.mem_filter.mp hp).1
      have hprime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hpP).1
      have hbad := (Finset.mem_filter.mp hp).2
      refine Finset.mem_Icc.mpr ⟨hprime.one_le, ?_⟩
      by_cases h2 : p = 2
      · subst h2
        have h1 : 1 ≤ β.natAbs := Int.natAbs_pos.mpr hβ0
        have hmul : 1 ≤ β.natAbs * c := Nat.mul_le_mul h1 hc
        simp only [Mbad]; nlinarith
      · by_cases hβd : (p : ℤ) ∣ β
        · have hd : p ∣ β.natAbs := Int.natCast_dvd.mp hβd
          have hle : p ≤ β.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hβ0) hd
          have hmul : β.natAbs ≤ β.natAbs * c := Nat.le_mul_of_pos_right _ hc
          simp only [Mbad]; nlinarith
        · have hcd : p ∣ c := by tauto
          have hle : p ≤ c := Nat.le_of_dvd hc hcd
          have h1 : 1 ≤ β.natAbs := Int.natAbs_pos.mpr hβ0
          have hmul : c ≤ β.natAbs * c := Nat.le_mul_of_pos_left _ h1
          simp only [Mbad]; nlinarith
    have hcard_Bn : B_n.card ≤ Mbad := by
      calc B_n.card ≤ (Finset.Icc 1 Mbad).card := Finset.card_le_card hBn_sub
        _ = Mbad := by simp [Nat.card_Icc]
    have hterm_bad : ∀ p ∈ B_n,
        (((quadProd β a b c d n).natAbs.factorization p : ℕ) : ℝ) * Real.log (p : ℝ) ≤
          ((Mbad * ((2 * β.natAbs + 5) * (B + 1) + 4 * Kpow) : ℕ) : ℝ) * (n : ℝ) := by
      intro p hp
      have hpP := (Finset.mem_filter.mp hp).1
      have hprime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hpP).1
      have hp_le : p ≤ Mbad := (Finset.mem_Icc.mp (hBn_sub hp)).2
      have hlogp_le : Real.log (p : ℝ) ≤ (Mbad : ℝ) := by
        have h1 : Real.log (p : ℝ) ≤ (p : ℝ) := by
          linarith [Real.log_le_sub_one_of_pos (Nat.cast_pos.mpr hprime.pos)]
        exact le_trans h1 (by exact_mod_cast hp_le)
      have hval := bad_prime_val_bound hβ ha hab hn hprime (c := c) (d := d)
      have hval2 : (((2 * β.natAbs + 5) * ((⌈b⌉₊ + 1) * n + 1) +
          4 * ((⌈b⌉₊ + 1) ^ 2 + β.natAbs + 3) * n : ℕ) : ℝ) ≤
          (((2 * β.natAbs + 5) * (B + 1) + 4 * Kpow : ℕ) : ℝ) * (n : ℝ) := by
        have h1 : B * n + 1 ≤ (B + 1) * n := by nlinarith
        have hnat : (2 * β.natAbs + 5) * (B * n + 1) + 4 * Kpow * n ≤
            ((2 * β.natAbs + 5) * (B + 1) + 4 * Kpow) * n := by
          calc (2 * β.natAbs + 5) * (B * n + 1) + 4 * Kpow * n
              ≤ (2 * β.natAbs + 5) * ((B + 1) * n) + 4 * Kpow * n :=
                Nat.add_le_add_right (Nat.mul_le_mul_left _ h1) _
            _ = ((2 * β.natAbs + 5) * (B + 1) + 4 * Kpow) * n := by ring
        exact_mod_cast hnat
      have hval_tot := le_trans hval hval2
      calc (((quadProd β a b c d n).natAbs.factorization p : ℕ) : ℝ) * Real.log (p : ℝ)
          ≤ ((((2 * β.natAbs + 5) * (B + 1) + 4 * Kpow : ℕ) : ℝ) * (n : ℝ)) * (Mbad : ℝ) :=
            mul_le_mul hval_tot hlogp_le
              (Real.log_nonneg (by exact_mod_cast hprime.one_le)) (by positivity)
        _ = ((Mbad * ((2 * β.natAbs + 5) * (B + 1) + 4 * Kpow) : ℕ) : ℝ) * (n : ℝ) := by
            push_cast; ring
    calc ∑ p ∈ B_n, (((quadProd β a b c d n).natAbs.factorization p : ℕ) : ℝ) * Real.log (p : ℝ)
        ≤ ∑ _p ∈ B_n, ((Mbad * ((2 * β.natAbs + 5) * (B + 1) + 4 * Kpow) : ℕ) : ℝ) * (n : ℝ) :=
          Finset.sum_le_sum hterm_bad
      _ = (B_n.card : ℝ) *
            (((Mbad * ((2 * β.natAbs + 5) * (B + 1) + 4 * Kpow) : ℕ) : ℝ) * (n : ℝ)) := by
          simp [Finset.sum_const]
      _ ≤ (Mbad : ℝ) *
            (((Mbad * ((2 * β.natAbs + 5) * (B + 1) + 4 * Kpow) : ℕ) : ℝ) * (n : ℝ)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_Bn) (by positivity)
      _ = ((Mbad * Mbad * ((2 * β.natAbs + 5) * (B + 1) + 4 * Kpow) : ℕ) : ℝ) * (n : ℝ) := by
          push_cast; ring
  have hSn_sub : S_n ⊆ Nat.primesLE n := by
    intro p hp
    have hpP := (Finset.mem_filter.mp hp).1
    exact Nat.mem_primesLE.mpr ⟨(Finset.mem_filter.mp hpP).2.le,
      Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hpP).1⟩
  have hSn_qr : ∀ p ∈ S_n, IsQuadraticResidueMod (-β) p := by
    intro p hp
    have hpP := (Finset.mem_filter.mp hp).1
    have hprime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hpP).1
    have hdvd : p ∣ (quadProd β a b c d n).natAbs :=
      Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hpP).1
    rw [quadProd_natAbs_eq_prod] at hdvd
    have hex_dvd : ∀ s : Finset ℕ, p ∣ ∏ k ∈ s, ((k : ℤ) ^ 2 + β).natAbs →
        ∃ k ∈ s, p ∣ ((k : ℤ) ^ 2 + β).natAbs := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        intro h1
        have h2 := hprime.two_le
        exact absurd (Nat.le_of_dvd Nat.one_pos h1) (by omega)
      | @insert a t ha ih =>
        rw [Finset.prod_insert ha]
        intro hmul
        rcases hprime.dvd_mul.mp hmul with h1 | h2
        · exact ⟨a, Finset.mem_insert_self a t, h1⟩
        · rcases ih h2 with ⟨k, hk, hkd⟩
          exact ⟨k, Finset.mem_insert_of_mem hk, hkd⟩
    obtain ⟨k, _, hk_dvd⟩ := hex_dvd _ hdvd
    have hk_z : (p : ℤ) ∣ (k : ℤ) ^ 2 + β := Int.natCast_dvd.mpr hk_dvd
    have hmod : ((k : ℤ) : ZMod p) ^ 2 = ((-β : ℤ) : ZMod p) := by
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hk_z
      push_cast at hz ⊢
      linear_combination hz
    have hpβ : ¬ ((p : ℤ) ∣ β) := (Finset.mem_filter.mp hp).2.2.1
    have hcop : IsCoprime (-β) (p : ℤ) :=
      ((Nat.prime_iff_prime_int.mp hprime).coprime_iff_not_dvd.mpr
        fun hd ↦ hpβ (dvd_neg.mp hd)).symm
    exact (isQuadraticResidueMod_iff (-β) p).mpr ⟨hprime, ⟨(k : ℤ), hmod⟩, hcop⟩
  have hgood_step1 : ∑ p ∈ S_n,
      (((quadProd β a b c d n).natAbs.factorization p : ℕ) : ℝ) * Real.log (p : ℝ) ≤
      2 * (((b - a : ℚ) : ℝ) / (c : ℝ)) * (n : ℝ) *
        (∑ p ∈ S_n, Real.log (p : ℝ) / ((p : ℝ) - 1)) +
        (eps2 : ℝ) * ((S_n.card : ℝ) * Real.log (n : ℝ)) := by
    have hterm : ∀ p ∈ S_n,
        (((quadProd β a b c d n).natAbs.factorization p : ℕ) : ℝ) * Real.log (p : ℝ) ≤
          2 * (((b - a : ℚ) : ℝ) / (c : ℝ)) * (n : ℝ) * (Real.log (p : ℝ) / ((p : ℝ) - 1)) +
            (eps2 : ℝ) * Real.log (n : ℝ) := by
      intro p hp
      have hpP := (Finset.mem_filter.mp hp).1
      have hprime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hpP).1
      have hpn := (Finset.mem_filter.mp hpP).2
      rcases (Finset.mem_filter.mp hp).2 with ⟨hp2, hpβ, hpc⟩
      have hbd := eq_BOUND hβ ha hab hc hn hprime hpn hp2 hpβ hpc (d := d)
      have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hprime.one_lt)
      have hmul := mul_le_mul_of_nonneg_right hbd hlogp_pos.le
      have hrhs : (2 * (((b - a : ℚ) : ℝ) / (c : ℝ)) * (n : ℝ) / ((p : ℝ) - 1) +
          (eps2 : ℝ) * Real.log (n : ℝ) / Real.log (p : ℝ)) * Real.log (p : ℝ) =
          2 * (((b - a : ℚ) : ℝ) / (c : ℝ)) * (n : ℝ) * (Real.log (p : ℝ) / ((p : ℝ) - 1)) +
            (eps2 : ℝ) * Real.log (n : ℝ) := by
        field_simp [hlogp_pos.ne']
      linarith
    calc _ ≤ ∑ p ∈ S_n,
          (2 * (((b - a : ℚ) : ℝ) / (c : ℝ)) * (n : ℝ) * (Real.log (p : ℝ) / ((p : ℝ) - 1)) +
            (eps2 : ℝ) * Real.log (n : ℝ)) := Finset.sum_le_sum hterm
      _ = _ := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp [Finset.sum_const]; ring
  have hSn_card_le : (S_n.card : ℝ) ≤ (Nat.primeCounting n : ℝ) := by
    have hcard : S_n.card ≤ (Nat.primesLE n).card := Finset.card_le_card hSn_sub
    have hpc : (Nat.primesLE n).card = Nat.primeCounting n := by
      rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
      apply congr_arg Finset.card
      ext p
      simp only [Nat.mem_primesLE, Finset.mem_filter, Finset.mem_range]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by omega, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨by omega, h2⟩⟩
    exact_mod_cast hpc ▸ hcard
  have hterm_pi : (eps2 : ℝ) * ((S_n.card : ℝ) * Real.log (n : ℝ)) ≤
      6 * (eps2 : ℝ) * (n : ℝ) := by
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    have h1 := mul_le_mul_of_nonneg_right hSn_card_le hlog_nn
    have h2 := primeCounting_mul_log_le_six_mul hn
    nlinarith
  have hsum_pm1 : ∑ p ∈ S_n, Real.log (p : ℝ) / ((p : ℝ) - 1) ≤
      (1 / 2 : ℝ) * Real.log (n : ℝ) + (7 * (N : ℝ) + (β.natAbs : ℝ) + 18) := by
    have hsplit_p : ∀ p ∈ S_n,
        Real.log (p : ℝ) / ((p : ℝ) - 1) =
          Real.log (p : ℝ) / (p : ℝ) + Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
      intro p hp
      have hprime := Nat.prime_of_mem_primesLE (hSn_sub hp)
      have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hprime.ne_zero
      have hp1 : (p : ℝ) - 1 ≠ 0 := by
        have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hprime.two_le
        linarith
      field_simp [hp0, hp1]; ring
    rw [Finset.sum_congr rfl hsplit_p, Finset.sum_add_distrib]
    have hqr_sum : ∑ p ∈ S_n, Real.log (p : ℝ) / (p : ℝ) ≤ quadResPrimeSum (-β) (n : ℝ) := by
      classical
      rw [quadResPrimeSum_eq_sum_filter, Nat.floor_natCast]
      have hsub : S_n ⊆ (Nat.primesLE n).filter (fun p ↦ IsQuadraticResidueMod (-β) p) :=
        fun p hp ↦ Finset.mem_filter.mpr ⟨hSn_sub hp, hSn_qr p hp⟩
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ ↦
        div_nonneg (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesLE
          (Finset.mem_filter.mp hp).1).one_le)) (Nat.cast_nonneg p)
    have hmert := quadResMertens_effective hβ hcert
      (by exact_mod_cast (by omega : 1 ≤ n) : (1 : ℝ) ≤ (n : ℝ))
    have hqr_ub : quadResPrimeSum (-β) (n : ℝ) ≤
        (1 / 2 : ℝ) * Real.log (n : ℝ) + (7 * (N : ℝ) + (β.natAbs : ℝ) + 10) := by
      have h1 := (abs_sub_le_iff.mp hmert).1
      rw [Int.natAbs_neg] at h1
      linarith
    have htail_ub : ∑ p ∈ S_n, Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 8 := by
      refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hSn_sub fun p hp _ ↦ ?_)
        (sum_log_div_sq_sub_le n)
      have h2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).two_le
      exact div_nonneg (Real.log_nonneg (by linarith)) (by nlinarith)
    linarith
  have hA_nn : 0 ≤ (((b - a : ℚ) : ℝ) / (c : ℝ)) := by
    have : (0 : ℝ) < ((b - a : ℚ) : ℝ) := by exact_mod_cast sub_pos.mpr hab
    positivity
  have hgood_tot : ∑ p ∈ S_n,
      (((quadProd β a b c d n).natAbs.factorization p : ℕ) : ℝ) * Real.log (p : ℝ) ≤
      (((b - a : ℚ) : ℝ) / (c : ℝ)) * (n : ℝ) * Real.log (n : ℝ) +
        (2 * (B : ℝ) * (7 * (N : ℝ) + (β.natAbs : ℝ) + 18) + 6 * (eps2 : ℝ)) * (n : ℝ) := by
    have hmul1 : 2 * (((b - a : ℚ) : ℝ) / (c : ℝ)) * (n : ℝ) *
        (∑ p ∈ S_n, Real.log (p : ℝ) / ((p : ℝ) - 1)) ≤
        2 * (((b - a : ℚ) : ℝ) / (c : ℝ)) * (n : ℝ) *
          ((1 / 2 : ℝ) * Real.log (n : ℝ) + (7 * (N : ℝ) + (β.natAbs : ℝ) + 18)) :=
      mul_le_mul_of_nonneg_left hsum_pm1 (by positivity)
    have hmul2 : 2 * (((b - a : ℚ) : ℝ) / (c : ℝ)) * (n : ℝ) *
        (7 * (N : ℝ) + (β.natAbs : ℝ) + 18) ≤
        2 * (B : ℝ) * (7 * (N : ℝ) + (β.natAbs : ℝ) + 18) * (n : ℝ) := by
      calc 2 * (((b - a : ℚ) : ℝ) / (c : ℝ)) * (n : ℝ) * (7 * (N : ℝ) + (β.natAbs : ℝ) + 18)
          = (2 * (((b - a : ℚ) : ℝ) / (c : ℝ))) *
              ((n : ℝ) * (7 * (N : ℝ) + (β.natAbs : ℝ) + 18)) := by ring
        _ ≤ (2 * (B : ℝ)) * ((n : ℝ) * (7 * (N : ℝ) + (β.natAbs : ℝ) + 18)) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = 2 * (B : ℝ) * (7 * (N : ℝ) + (β.natAbs : ℝ) + 18) * (n : ℝ) := by ring
    linarith
  have hconst : (smallPrimeConst β b c N : ℝ) =
      ((Mbad * Mbad * ((2 * β.natAbs + 5) * (B + 1) + 4 * Kpow) : ℕ) : ℝ) +
        6 * (eps2 : ℝ) + 2 * (B : ℝ) * (7 * (N : ℝ) + (β.natAbs : ℝ) + 18) + 2 := by
    simp only [smallPrimeConst, B, Kpow, eps2, Mbad]; push_cast; ring
  rw [hconst]
  nlinarith

/-- **Claim 7 (`claim-small-prime-F`, `main.tex:490-496`)**: there exist `ε, n₀ > 0` such that
for all `n > n₀`, `∑_{p < n} v_p(F_n) log p ≤ A n log n + ε n`. -/
theorem claim_small_prime_F {β : ℤ} (hβ : ¬ IsSquare (-β)) {a b : ℚ}
    (ha : 0 ≤ a) (hab : a < b) {c d : ℕ} (hc : 1 ≤ c) :
    ∃ (ε : ℝ) (n₀ : ℕ), 0 < ε ∧ 0 < n₀ ∧ ∀ n : ℕ, n₀ < n →
      ∑ p ∈ (quadProd β a b c d n).natAbs.primeFactors.filter (· < n),
          (((quadProd β a b c d n).natAbs.factorization p : ℕ) : ℝ) * Real.log (p : ℝ) ≤
        (((b - a : ℚ) : ℝ) / (c : ℝ)) * (n : ℝ) * Real.log (n : ℝ) + ε * (n : ℝ) := by
  obtain ⟨N, hcert⟩ := exists_kroneckerL1Cert hβ
  refine ⟨(smallPrimeConst β b c N : ℝ) + 1, 1, by positivity, Nat.one_pos, fun n hn ↦ ?_⟩
  have h := claim_small_prime_F_effective hβ ha hab hc hcert (by omega : 2 ≤ n) (d := d)
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

/-! ### Claim 8: Medium Primes `n ≤ p ≤ M n` -/

/-- Explicit constant `C_avg` for Claim 8 (`claim-average-prime`). -/
def avgPrimeConst (β : ℤ) (a b : ℚ) (M : ℕ) : ℕ :=
  4 * (⌈b - a⌉₊ + 1) * ((⌈b⌉₊ + 1) ^ 2 + β.natAbs + 3) * M + 1

/-- **Effective Claim 8 (`claim-average-prime`, `main.tex:551-559`)**: for all `n ≥ 2`,
`∑_{n ≤ p ≤ M n} v_p(F_n) log p ≤ avgPrimeConst β a b M * n`. -/
theorem claim_average_prime_effective {β : ℤ} (hβ : ¬ IsSquare (-β)) {a b : ℚ}
    (ha : 0 ≤ a) (hab : a < b) {c d M n : ℕ} (hn : 2 ≤ n) :
    ∑ p ∈ (quadProd β a b c d n).natAbs.primeFactors.filter (fun p ↦ n ≤ p ∧ p ≤ M * n),
        (((quadProd β a b c d n).natAbs.factorization p : ℕ) : ℝ) * Real.log (p : ℝ) ≤
      (avgPrimeConst β a b M : ℝ) * (n : ℝ) := by
  have hb_pos : 0 < b := lt_of_le_of_lt ha hab
  set B0 : ℕ := (⌈b⌉₊ + 1) ^ 2 + β.natAbs + 1
  set Rba : ℕ := ⌈b - a⌉₊ + 1
  have hep_le : ∀ p ∈ (quadProd β a b c d n).natAbs.primeFactors.filter
      (fun p ↦ n ≤ p ∧ p ≤ M * n),
      (quadProd β a b c d n).natAbs.factorization p ≤ 2 * Rba * (B0 + 2) := by
    intro p hp
    have hprime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
    have hnp : n ≤ p := (Finset.mem_filter.mp hp).2.1
    have : Fact p.Prime := ⟨hprime⟩
    have hval_k : ∀ k ∈ intervalAP a b c d n,
        (((k : ℤ) ^ 2 + β).natAbs).factorization p ≤ B0 + 2 := by
      intro k hk
      have hk_le : (k : ℚ) ≤ b * (n : ℚ) := ((mem_intervalAP_iff hb_pos.le).mp hk).2.1
      have hk_nat : k ≤ (⌈b⌉₊ + 1) * n := by
        have h1 : b ≤ (⌈b⌉₊ : ℚ) + 1 := le_trans (Nat.le_ceil b) (by linarith)
        have h2 : (k : ℚ) ≤ (((⌈b⌉₊ + 1) * n : ℕ) : ℚ) := by
          push_cast; exact le_trans hk_le (mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg n))
        exact_mod_cast h2
      have hne : ((k : ℤ) ^ 2 + β).natAbs ≠ 0 :=
        Int.natAbs_ne_zero.mpr (fun h0 ↦ hβ ⟨k, by linarith⟩)
      have hval_le : ((k : ℤ) ^ 2 + β).natAbs ≤ B0 * p ^ 2 := by
        have h1 : ((k : ℤ) ^ 2 + β).natAbs ≤ k ^ 2 + β.natAbs := by
          have := Int.natAbs_add_le ((k : ℤ) ^ 2) β
          rwa [← Int.natCast_pow, Int.natAbs_natCast] at this
        have h2 : k ^ 2 + β.natAbs ≤ B0 * n ^ 2 := by
          have hk2 : k ^ 2 ≤ (⌈b⌉₊ + 1) ^ 2 * n ^ 2 := by nlinarith
          have hn2 : 1 ≤ n ^ 2 := by nlinarith
          have hβn : β.natAbs ≤ β.natAbs * n ^ 2 := Nat.le_mul_of_pos_right _ hn2
          simp only [B0]; nlinarith
        have h3 : n ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left hnp 2
        exact le_trans (le_trans h1 h2) (Nat.mul_le_mul_left B0 h3)
      set e := (((k : ℤ) ^ 2 + β).natAbs).factorization p
      by_contra hgt
      push Not at hgt
      have hpe : p ^ e ≤ B0 * p ^ 2 :=
        le_trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hne) (Nat.ordProj_dvd _ p)) hval_le
      have hsplit : p ^ e = p ^ (e - 2) * p ^ 2 := by
        rw [← pow_add]; congr 1; omega
      rw [hsplit] at hpe
      have hdiv := Nat.le_of_mul_le_mul_right hpe (pow_pos hprime.pos 2)
      have hlt : e - 2 < p ^ (e - 2) := Nat.lt_pow_self hprime.one_lt
      omega
    have hcard_div : ((intervalAP a b c d n).filter
        (fun (k : ℕ) ↦ p ∣ ((k : ℤ) ^ 2 + β).natAbs)).card ≤ 2 * Rba := by
      set L := ⌈a * (n : ℚ)⌉₊
      set R := ⌊b * (n : ℚ)⌋₊
      set roots := (Finset.univ : Finset (ZMod p)).filter (fun r ↦ r ^ 2 + (β : ZMod p) = 0)
      have hroots_le : roots.card ≤ 2 := by
        by_cases hemp : roots = ∅
        · simp [hemp]
        · obtain ⟨r₀, hr₀⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
          have hr₀_eq : r₀ ^ 2 + (β : ZMod p) = 0 := (Finset.mem_filter.mp hr₀).2
          have hsub : roots ⊆ ({r₀, -r₀} : Finset (ZMod p)) := by
            intro r hr
            have hr_eq : r ^ 2 + (β : ZMod p) = 0 := (Finset.mem_filter.mp hr).2
            have hmul0 : (r - r₀) * (r + r₀) = 0 := by linear_combination hr_eq - hr₀_eq
            rw [Finset.mem_insert, Finset.mem_singleton]
            rcases mul_eq_zero.mp hmul0 with h1 | h2
            · left; exact sub_eq_zero.mp h1
            · right; linear_combination h2
          exact le_trans (Finset.card_le_card hsub) (by
            calc ({r₀, -r₀} : Finset (ZMod p)).card ≤ ({-r₀} : Finset (ZMod p)).card + 1 :=
                  Finset.card_insert_le _ _
              _ = 2 := by simp)
      have hsub : (intervalAP a b c d n).filter (fun (k : ℕ) ↦ p ∣ ((k : ℤ) ^ 2 + β).natAbs) ⊆
          roots.biUnion (fun r ↦ (Finset.Icc L R).filter (fun (k : ℕ) ↦ (k : ZMod p) = r)) := by
        intro k hk
        rcases Finset.mem_filter.mp hk with ⟨hkI, hdvd⟩
        have hkLR : k ∈ Finset.Icc L R := by
          rcases (mem_intervalAP_iff hb_pos.le).mp hkI with ⟨hlo, hhi, _⟩
          exact Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr hlo, Nat.le_floor hhi⟩
        have hzero : (k : ZMod p) ^ 2 + (β : ZMod p) = 0 := by
          have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (Int.natCast_dvd.mpr hdvd)
          simpa using hz
        exact Finset.mem_biUnion.mpr ⟨(k : ZMod p),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzero⟩, Finset.mem_filter.mpr ⟨hkLR, rfl⟩⟩
      have hRL_le : (R - L) / p + 1 ≤ Rba := by
        have hdiff : R - L ≤ ⌈b - a⌉₊ * p := by
          by_cases hRL : R ≤ L
          · omega
          · push Not at hRL
            have hR : (R : ℚ) ≤ b * (n : ℚ) :=
              Nat.floor_le (mul_nonneg hb_pos.le (Nat.cast_nonneg n))
            have hL : a * (n : ℚ) ≤ (L : ℚ) := Nat.le_ceil _
            have hba : b - a ≤ (⌈b - a⌉₊ : ℚ) := Nat.le_ceil _
            have hnp_q : (n : ℚ) ≤ (p : ℚ) := by exact_mod_cast hnp
            have hq : ((R - L : ℕ) : ℚ) ≤ (⌈b - a⌉₊ : ℚ) * (p : ℚ) := by
              rw [Nat.cast_sub hRL.le]
              have h1 : (R : ℚ) - (L : ℚ) ≤ (b - a) * (n : ℚ) := by linarith
              exact le_trans h1 (mul_le_mul hba hnp_q (Nat.cast_nonneg n) (Nat.cast_nonneg _))
            exact_mod_cast hq
        have hdiv : (R - L) / p ≤ ⌈b - a⌉₊ := by
          rw [Nat.div_le_iff_le_mul_add_pred hprime.pos]
          nlinarith
        omega
      calc ((intervalAP a b c d n).filter (fun (k : ℕ) ↦ p ∣ ((k : ℤ) ^ 2 + β).natAbs)).card
          ≤ (roots.biUnion (fun r ↦ (Finset.Icc L R).filter
              (fun (k : ℕ) ↦ (k : ZMod p) = r))).card := Finset.card_le_card hsub
        _ ≤ ∑ r ∈ roots, ((Finset.Icc L R).filter (fun (k : ℕ) ↦ (k : ZMod p) = r)).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _r ∈ roots, Rba :=
            Finset.sum_le_sum fun r _ ↦ le_trans (card_Icc_mod_eq_le L R p hprime.one_le r) hRL_le
        _ = roots.card * Rba := by simp [Finset.sum_const]
        _ ≤ 2 * Rba := Nat.mul_le_mul_right Rba hroots_le
    rw [quadProd_factorization_eq_sum hβ]
    have hsplit_zero : ∑ k ∈ intervalAP a b c d n, (((k : ℤ) ^ 2 + β).natAbs).factorization p =
        ∑ k ∈ (intervalAP a b c d n).filter (fun (k : ℕ) ↦ p ∣ ((k : ℤ) ^ 2 + β).natAbs),
          (((k : ℤ) ^ 2 + β).natAbs).factorization p := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun k hk hnot ↦ ?_
      have hndvd : ¬ (p ∣ ((k : ℤ) ^ 2 + β).natAbs) := fun hd ↦
        hnot (Finset.mem_filter.mpr ⟨hk, hd⟩)
      exact Nat.factorization_eq_zero_of_not_dvd hndvd
    rw [hsplit_zero]
    calc _ ≤ ∑ _k ∈ (intervalAP a b c d n).filter (fun (k : ℕ) ↦ p ∣ ((k : ℤ) ^ 2 + β).natAbs),
            (B0 + 2) := Finset.sum_le_sum fun k hk ↦ hval_k k (Finset.mem_filter.mp hk).1
      _ = ((intervalAP a b c d n).filter
            (fun (k : ℕ) ↦ p ∣ ((k : ℤ) ^ 2 + β).natAbs)).card * (B0 + 2) := by
          simp [Finset.sum_const]
      _ ≤ 2 * Rba * (B0 + 2) := Nat.mul_le_mul_right (B0 + 2) hcard_div
  have hsub_primes : (quadProd β a b c d n).natAbs.primeFactors.filter
      (fun p ↦ n ≤ p ∧ p ≤ M * n) ⊆ Nat.primesLE (M * n) := by
    intro p hp
    exact Nat.mem_primesLE.mpr ⟨(Finset.mem_filter.mp hp).2.2,
      Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1⟩
  have htheta : Chebyshev.theta ((M * n : ℕ) : ℝ) ≤ 2 * ((M * n : ℕ) : ℝ) := by
    have h1 := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg (M * n))
    have hlog4 : Real.log 4 ≤ 2 := by
      have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
      rw [h4, Real.log_pow]; norm_num
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
    nlinarith [Nat.cast_nonneg (α := ℝ) (M * n)]
  calc ∑ p ∈ (quadProd β a b c d n).natAbs.primeFactors.filter (fun p ↦ n ≤ p ∧ p ≤ M * n),
        (((quadProd β a b c d n).natAbs.factorization p : ℕ) : ℝ) * Real.log (p : ℝ)
      ≤ ∑ p ∈ (quadProd β a b c d n).natAbs.primeFactors.filter (fun p ↦ n ≤ p ∧ p ≤ M * n),
          ((2 * Rba * (B0 + 2) : ℕ) : ℝ) * Real.log (p : ℝ) := by
        refine Finset.sum_le_sum fun p hp ↦ ?_
        have hprime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hep_le p hp)
          (Real.log_nonneg (by exact_mod_cast hprime.one_le))
    _ = ((2 * Rba * (B0 + 2) : ℕ) : ℝ) *
          ∑ p ∈ (quadProd β a b c d n).natAbs.primeFactors.filter (fun p ↦ n ≤ p ∧ p ≤ M * n),
            Real.log (p : ℝ) := (Finset.mul_sum _ _ _).symm
    _ ≤ ((2 * Rba * (B0 + 2) : ℕ) : ℝ) * ∑ p ∈ Nat.primesLE (M * n), Real.log (p : ℝ) := by
        refine mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg hsub_primes fun p hp _ ↦
            Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_le))
          (Nat.cast_nonneg _)
    _ = ((2 * Rba * (B0 + 2) : ℕ) : ℝ) * Chebyshev.theta ((M * n : ℕ) : ℝ) := by
        rw [Chebyshev.theta_eq_sum_primesLE_log]
    _ ≤ ((2 * Rba * (B0 + 2) : ℕ) : ℝ) * (2 * ((M * n : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left htheta (Nat.cast_nonneg _)
    _ ≤ (avgPrimeConst β a b M : ℝ) * (n : ℝ) := by
        simp only [avgPrimeConst, Rba, B0]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) n]

/-- **Claim 8 (`claim-average-prime`, `main.tex:551-559`)**: there exist effectively computable
constants `n₀, ε > 0` such that for all `n > n₀`,
`∑_{n ≤ p ≤ M n} v_p(F_n) log p ≤ ε n`. -/
theorem claim_average_prime {β : ℤ} (hβ : ¬ IsSquare (-β)) {a b : ℚ}
    (ha : 0 ≤ a) (hab : a < b) {c d M : ℕ} :
    ∃ (n₀ : ℕ) (ε : ℝ), 0 < n₀ ∧ 0 < ε ∧ ∀ n : ℕ, n₀ < n →
      ∑ p ∈ (quadProd β a b c d n).natAbs.primeFactors.filter (fun p ↦ n ≤ p ∧ p ≤ M * n),
          (((quadProd β a b c d n).natAbs.factorization p : ℕ) : ℝ) * Real.log (p : ℝ) ≤
        ε * (n : ℝ) :=
  ⟨1, (avgPrimeConst β a b M : ℝ), Nat.one_pos, by simp only [avgPrimeConst]; positivity,
    fun _ hn ↦ claim_average_prime_effective hβ ha hab (by omega)⟩

/-! ### Theorem 5: Large Prime Divisors (`theo:bigprimespolyT`) -/

/-- Explicit computable threshold `B(β, a, b, c, d, M, N)` for Theorem 5 given a valid
`kroneckerL1Cert (-β) N = true` witness. -/
def bigPrimesThresholdNat (β : ℤ) (a b : ℚ) (c d M N : ℕ) : ℕ :=
  let Ctot := sizeLowConst β b c d + smallPrimeConst β b c N + avgPrimeConst β a b M + 1
  let Kexp := Ctot * c * (⌈((b - a)⁻¹ : ℚ)⌉₊ + 1) + 1
  max (sizeLowStart β a b c d) (3 ^ Kexp)

/-- **Effective Theorem 5 (`theo:bigprimespolyT`)**: given any `N` certifying
`kroneckerL1Cert (-β) N = true`, for every `n > bigPrimesThresholdNat β a b c d M N`,
there exists a prime `p > M * n` dividing `quadProd β a b c d n`. -/
theorem theo_bigprimespolyT_effective {β : ℤ} (hβ : ¬ IsSquare (-β)) {a b : ℚ}
    (ha : 0 ≤ a) (hab : a < b) {c d M N n : ℕ} (hc : 1 ≤ c)
    (hcert : kroneckerL1Cert (-β) N = true)
    (hn : bigPrimesThresholdNat β a b c d M N < n) :
    ∃ p : ℕ, p.Prime ∧ M * n < p ∧ (p : ℤ) ∣ quadProd β a b c d n := by
  have hn_low : sizeLowStart β a b c d ≤ n := le_trans (le_max_left _ _) hn.le
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hc_pos : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr hc
  set Ctot : ℕ := sizeLowConst β b c d + smallPrimeConst β b c N + avgPrimeConst β a b M + 1
  set invBA : ℕ := ⌈((b - a)⁻¹ : ℚ)⌉₊ + 1
  set Kexp : ℕ := Ctot * c * invBA + 1
  have hn_exp : 3 ^ Kexp < n := lt_of_le_of_lt (le_max_right _ _) hn
  have hn4 : 4 ≤ n := by
    have h3 : 3 ≤ 3 ^ Kexp := by
      simpa using Nat.pow_le_pow_right (by norm_num : 1 ≤ 3) (by omega : 1 ≤ Kexp)
    omega
  have hn2 : 2 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlogn_gt : (Kexp : ℝ) < Real.log (n : ℝ) := by
    have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hlog3 : (1 : ℝ) < Real.log 3 := by
      rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) he
    have h1 := Real.log_lt_log (by positivity : (0 : ℝ) < ((3 ^ Kexp : ℕ) : ℝ))
      (by exact_mod_cast hn_exp : ((3 ^ Kexp : ℕ) : ℝ) < (n : ℝ))
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at h1
    have hKpos : (0 : ℝ) < (Kexp : ℝ) := by exact_mod_cast (by omega : 0 < Kexp)
    nlinarith
  have hA_mul_log : (Ctot : ℝ) < (((b - a : ℚ) : ℝ) / (c : ℝ)) * Real.log (n : ℝ) := by
    have hinv_mul : (1 : ℚ) ≤ (b - a) * (invBA : ℚ) := by
      have h1 : (b - a)⁻¹ ≤ (invBA : ℚ) :=
        le_trans (Nat.le_ceil _) (by exact_mod_cast Nat.le_succ _)
      have := mul_le_mul_of_nonneg_left h1 hba_pos.le
      rwa [mul_inv_cancel₀ hba_pos.ne'] at this
    have hinv_r : (1 : ℝ) ≤ ((b - a : ℚ) : ℝ) * (invBA : ℝ) := by exact_mod_cast hinv_mul
    have hKge : (Ctot : ℝ) ≤ (((b - a : ℚ) : ℝ) / (c : ℝ)) * (Kexp : ℝ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc_pos]
      have h1 : (Ctot : ℝ) * (c : ℝ) ≤
          (Ctot : ℝ) * (c : ℝ) * (((b - a : ℚ) : ℝ) * (invBA : ℝ)) :=
        le_mul_of_one_le_right (by positivity) hinv_r
      have h2 : (Ctot : ℝ) * (c : ℝ) * (((b - a : ℚ) : ℝ) * (invBA : ℝ)) =
          ((b - a : ℚ) : ℝ) * ((Ctot : ℝ) * (c : ℝ) * (invBA : ℝ)) := by ring
      have h3 : (Ctot : ℝ) * (c : ℝ) * (invBA : ℝ) ≤ (Kexp : ℝ) := by
        simp only [Kexp]; push_cast; linarith
      have hba_r : (0 : ℝ) < ((b - a : ℚ) : ℝ) := by exact_mod_cast hba_pos
      nlinarith
    have hA_pos : (0 : ℝ) < (((b - a : ℚ) : ℝ) / (c : ℝ)) := by
      have : (0 : ℝ) < ((b - a : ℚ) : ℝ) := by exact_mod_cast hba_pos
      positivity
    nlinarith
  set P := (quadProd β a b c d n).natAbs.primeFactors
  set fterm : ℕ → ℝ := fun p ↦
    (((quadProd β a b c d n).natAbs.factorization p : ℕ) : ℝ) * Real.log (p : ℝ)
  have hlog_eq : Real.log ((quadProd β a b c d n).natAbs : ℝ) = ∑ p ∈ P, fterm p :=
    log_quadProd_eq_sum_factorization hβ a b c d n
  have hpart_le : ∑ p ∈ P, fterm p ≤
      (∑ p ∈ P.filter (· < n), fterm p) +
      (∑ p ∈ P.filter (fun p ↦ n ≤ p ∧ p ≤ M * n), fterm p) +
      (∑ p ∈ P.filter (fun p ↦ M * n < p), fterm p) := by
    have hsplit1 : ∑ p ∈ P, fterm p =
        (∑ p ∈ P.filter (· < n), fterm p) + (∑ p ∈ P.filter (fun p ↦ ¬ p < n), fterm p) :=
      (Finset.sum_filter_add_sum_filter_not P (· < n) fterm).symm
    have hsplit2 : ∑ p ∈ P.filter (fun p ↦ ¬ p < n), fterm p =
        (∑ p ∈ (P.filter (fun p ↦ ¬ p < n)).filter (· ≤ M * n), fterm p) +
        (∑ p ∈ (P.filter (fun p ↦ ¬ p < n)).filter (fun p ↦ ¬ p ≤ M * n), fterm p) :=
      (Finset.sum_filter_add_sum_filter_not _ (· ≤ M * n) fterm).symm
    have heq_mid : (P.filter (fun p ↦ ¬ p < n)).filter (· ≤ M * n) =
        P.filter (fun p ↦ n ≤ p ∧ p ≤ M * n) := by
      ext p; simp only [Finset.mem_filter]
      exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, by omega, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, by omega⟩, h3⟩⟩
    have hsub_hi : (P.filter (fun p ↦ ¬ p < n)).filter (fun p ↦ ¬ p ≤ M * n) ⊆
        P.filter (fun p ↦ M * n < p) := by
      intro p hp; simp only [Finset.mem_filter] at hp ⊢
      exact ⟨hp.1.1, by omega⟩
    have hhi_le : ∑ p ∈ (P.filter (fun p ↦ ¬ p < n)).filter (fun p ↦ ¬ p ≤ M * n), fterm p ≤
        ∑ p ∈ P.filter (fun p ↦ M * n < p), fterm p :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub_hi fun p hp _ ↦ by
        have hprime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
        exact mul_nonneg (Nat.cast_nonneg _)
          (Real.log_nonneg (by exact_mod_cast hprime.one_le))
    rw [heq_mid] at hsplit2
    linarith [hsplit1, hsplit2, hhi_le]
  have hlow := claim_sizefunnyQ_repaired hβ ha hab hc hn_low
  have hsmall : ∑ p ∈ P.filter (· < n), fterm p ≤
      (((b - a : ℚ) : ℝ) / (c : ℝ)) * (n : ℝ) * Real.log (n : ℝ) +
        (smallPrimeConst β b c N : ℝ) * (n : ℝ) :=
    claim_small_prime_F_effective hβ ha hab hc hcert hn2 (d := d)
  have havg : ∑ p ∈ P.filter (fun p ↦ n ≤ p ∧ p ≤ M * n), fterm p ≤
      (avgPrimeConst β a b M : ℝ) * (n : ℝ) :=
    claim_average_prime_effective hβ ha hab hn2 (c := c) (d := d) (M := M)
  have hhi_pos : 0 < ∑ p ∈ P.filter (fun p ↦ M * n < p), fterm p := by
    have hC_eq : (Ctot : ℝ) =
        (sizeLowConst β b c d : ℝ) + (smallPrimeConst β b c N : ℝ) +
          (avgPrimeConst β a b M : ℝ) + 1 := by simp only [Ctot]; push_cast; ring
    have hAn : (Ctot : ℝ) * (n : ℝ) <
        (((b - a : ℚ) : ℝ) / (c : ℝ)) * (n : ℝ) * Real.log (n : ℝ) := by
      have := mul_lt_mul_of_pos_right hA_mul_log hn_pos
      linarith
    nlinarith
  have hnonempty : (P.filter (fun p ↦ M * n < p)).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty] at hhi_pos
    exact lt_irrefl 0 hhi_pos
  obtain ⟨p, hp⟩ := hnonempty
  rcases Finset.mem_filter.mp hp with ⟨hpP, hp_gt⟩
  exact ⟨p, Nat.prime_of_mem_primeFactors hpP, hp_gt,
    Int.natCast_dvd.mpr (Nat.dvd_of_mem_primeFactors hpP)⟩

/-- Pure-`ℕ` upper bound on `bigPrimesThresholdNat β a b c d M N` parameterized by integer upper
bounds `cb, cba, cinvb, cinvba` on `⌈b⌉₊, ⌈b - a⌉₊, ⌈b⁻¹⌉₊, ⌈(b - a)⁻¹⌉₊`. -/
def bigPrimesBoundNat (βabs c d M N cb cba cinvb cinvba : ℕ) : ℕ :=
  let B := cb + 1
  let K := 2 * βabs + 2
  let cLow := 2 * B * (2 * c * (cinvb + 1) + B + 3) + 2 * (K + d + 2)
  let sLow := max 4 (4 * c * (K + d + 4) * (cinvba + 1) +
    4 * c * (d + 2) * (cinvb + 1) + 4 * d + 10)
  let Kpow := B ^ 2 + βabs + 3
  let eps2 := 2 * Kpow + 6
  let Mbad := 2 * βabs * c
  let cSmall := Mbad * Mbad * ((2 * βabs + 5) * (B + 1) + 4 * Kpow) +
    6 * eps2 + 2 * B * (7 * N + βabs + 18) + 2
  let cAvg := 4 * (cba + 1) * (B ^ 2 + βabs + 3) * M + 1
  let Ctot := cLow + cSmall + cAvg + 1
  let Kexp := Ctot * c * (cinvba + 1) + 1
  max sLow (3 ^ Kexp)

/-- Monotonicity bound `bigPrimesThresholdNat ≤ bigPrimesBoundNat`. -/
theorem bigPrimesThresholdNat_le_bigPrimesBoundNat {β : ℤ} {a b : ℚ}
    {c d M N cb cba cinvb cinvba : ℕ}
    (hb : ⌈b⌉₊ ≤ cb) (hba : ⌈b - a⌉₊ ≤ cba)
    (hinvb : ⌈(b⁻¹ : ℚ)⌉₊ ≤ cinvb) (hinvba : ⌈((b - a)⁻¹ : ℚ)⌉₊ ≤ cinvba) :
    bigPrimesThresholdNat β a b c d M N ≤
      bigPrimesBoundNat β.natAbs c d M N cb cba cinvb cinvba := by
  have h1 := sizeLowConst_le (β := β) (c := c) (d := d) hb hinvb
  have h2 := sizeLowStart_le (β := β) (c := c) (d := d) hinvb hinvba
  have h3 : smallPrimeConst β b c N ≤
      (2 * β.natAbs * c) * (2 * β.natAbs * c) *
        ((2 * β.natAbs + 5) * ((cb + 1) + 1) + 4 * ((cb + 1) ^ 2 + β.natAbs + 3)) +
      6 * (2 * ((cb + 1) ^ 2 + β.natAbs + 3) + 6) +
      2 * (cb + 1) * (7 * N + β.natAbs + 18) + 2 := by
    unfold smallPrimeConst; dsimp only; gcongr
  have h4 : avgPrimeConst β a b M ≤
      4 * (cba + 1) * ((cb + 1) ^ 2 + β.natAbs + 3) * M + 1 := by
    unfold avgPrimeConst; gcongr
  unfold bigPrimesThresholdNat bigPrimesBoundNat
  dsimp only
  apply max_le_max h2
  apply Nat.pow_le_pow_right (by decide : 1 ≤ 3)
  gcongr

/-- Composition lemma showing `bigPrimesBoundNat` preserves primitive recursiveness. -/
theorem primrec_bigPrimesBoundNat_comp {α : Type*} [Primcodable α]
    {fβ fc fd fM fN fcb fcba fcinvb fcinvba : α → ℕ}
    (hβ : Primrec fβ) (hc : Primrec fc) (hd : Primrec fd) (hM : Primrec fM) (hN : Primrec fN)
    (hcb : Primrec fcb) (hcba : Primrec fcba) (hcinvb : Primrec fcinvb)
    (hcinvba : Primrec fcinvba) :
    Primrec (fun x ↦ bigPrimesBoundNat (fβ x) (fc x) (fd x) (fM x) (fN x)
      (fcb x) (fcba x) (fcinvb x) (fcinvba x)) := by
  have hB : Primrec (fun x ↦ fcb x + 1) := Primrec.nat_add.comp hcb (Primrec.const 1)
  have hK : Primrec (fun x ↦ 2 * fβ x + 2) :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) hβ) (Primrec.const 2)
  have hinvb1 : Primrec (fun x ↦ fcinvb x + 1) := Primrec.nat_add.comp hcinvb (Primrec.const 1)
  have hinvba1 : Primrec (fun x ↦ fcinvba x + 1) := Primrec.nat_add.comp hcinvba (Primrec.const 1)
  have hcLow : Primrec (fun x ↦ 2 * (fcb x + 1) * (2 * fc x * (fcinvb x + 1) + (fcb x + 1) + 3) +
      2 * ((2 * fβ x + 2) + fd x + 2)) :=
    Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 2) hB)
        (Primrec.nat_add.comp
          (Primrec.nat_add.comp
            (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 2) hc) hinvb1) hB)
          (Primrec.const 3)))
      (Primrec.nat_mul.comp (Primrec.const 2)
        (Primrec.nat_add.comp (Primrec.nat_add.comp hK hd) (Primrec.const 2)))
  have hsLow : Primrec (fun x ↦ max 4 (4 * fc x * ((2 * fβ x + 2) + fd x + 4) * (fcinvba x + 1) +
      4 * fc x * (fd x + 2) * (fcinvb x + 1) + 4 * fd x + 10)) :=
    Primrec.nat_max.comp (Primrec.const 4)
      (Primrec.nat_add.comp
        (Primrec.nat_add.comp
          (Primrec.nat_add.comp
            (Primrec.nat_mul.comp
              (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 4) hc)
                (Primrec.nat_add.comp (Primrec.nat_add.comp hK hd) (Primrec.const 4)))
              hinvba1)
            (Primrec.nat_mul.comp
              (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 4) hc)
                (Primrec.nat_add.comp hd (Primrec.const 2)))
              hinvb1))
          (Primrec.nat_mul.comp (Primrec.const 4) hd))
        (Primrec.const 10))
  have hBsq : Primrec (fun x ↦ (fcb x + 1) ^ 2) :=
    (Primrec.nat_mul.comp hB hB).of_eq fun x ↦ by ring
  have hKpow : Primrec (fun x ↦ (fcb x + 1) ^ 2 + fβ x + 3) :=
    Primrec.nat_add.comp (Primrec.nat_add.comp hBsq hβ) (Primrec.const 3)
  have heps2 : Primrec (fun x ↦ 2 * ((fcb x + 1) ^ 2 + fβ x + 3) + 6) :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) hKpow) (Primrec.const 6)
  have hMbad : Primrec (fun x ↦ 2 * fβ x * fc x) :=
    Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 2) hβ) hc
  have hcSmall : Primrec (fun x ↦
      (2 * fβ x * fc x) * (2 * fβ x * fc x) *
        ((2 * fβ x + 5) * ((fcb x + 1) + 1) + 4 * ((fcb x + 1) ^ 2 + fβ x + 3)) +
      6 * (2 * ((fcb x + 1) ^ 2 + fβ x + 3) + 6) +
      2 * (fcb x + 1) * (7 * fN x + fβ x + 18) + 2) :=
    Primrec.nat_add.comp
      (Primrec.nat_add.comp
        (Primrec.nat_add.comp
          (Primrec.nat_mul.comp (Primrec.nat_mul.comp hMbad hMbad)
            (Primrec.nat_add.comp
              (Primrec.nat_mul.comp
                (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) hβ)
                  (Primrec.const 5))
                (Primrec.nat_add.comp hB (Primrec.const 1)))
              (Primrec.nat_mul.comp (Primrec.const 4) hKpow)))
          (Primrec.nat_mul.comp (Primrec.const 6) heps2))
        (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 2) hB)
          (Primrec.nat_add.comp
            (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 7) hN) hβ)
            (Primrec.const 18))))
      (Primrec.const 2)
  have hcAvg : Primrec (fun x ↦ 4 * (fcba x + 1) * ((fcb x + 1) ^ 2 + fβ x + 3) * fM x + 1) :=
    Primrec.nat_add.comp
      (Primrec.nat_mul.comp
        (Primrec.nat_mul.comp
          (Primrec.nat_mul.comp (Primrec.const 4)
            (Primrec.nat_add.comp hcba (Primrec.const 1)))
          hKpow)
        hM)
      (Primrec.const 1)
  have hCtot := Primrec.nat_add.comp
    (Primrec.nat_add.comp (Primrec.nat_add.comp hcLow hcSmall) hcAvg) (Primrec.const 1)
  have hKexp := Primrec.nat_add.comp
    (Primrec.nat_mul.comp (Primrec.nat_mul.comp hCtot hc) hinvba1) (Primrec.const 1)
  have hpow3 : Primrec (fun n : ℕ ↦ 3 ^ n) := by
    have heq : (fun n : ℕ ↦ 3 ^ n) = fun n ↦ (List.range n).foldl (fun acc _ ↦ acc * 3) 1 := by
      funext n
      induction n with
      | zero => simp
      | succ k ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ← ih, pow_succ]
    rw [heq]
    exact Primrec.list_foldl Primrec.list_range (Primrec.const 1)
      (Primrec.to₂ (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 3)))
  exact (Primrec.nat_max.comp hsLow (hpow3.comp hKexp)).of_eq fun x ↦ by
    simp only [bigPrimesBoundNat]

/-- **Theorem 5 (`theo:bigprimespolyT`, `main.tex:452-456`)**: for `f(x) = x^2 + β` with `-β`
non-square, `0 ≤ a < b`, `c ≥ 1`, `d ∈ ℕ`, and any `M ∈ ℕ`, there exists a threshold `B ∈ ℕ`
(effectively computable via `bigPrimesThresholdNat` and a `kroneckerL1Cert (-β) N` witness) such
that for all `n > B` there exists a prime `p > M * n` dividing `F_n`. -/
theorem theo_bigprimespolyT {β : ℤ} (hβ : ¬ IsSquare (-β)) {a b : ℚ}
    (ha : 0 ≤ a) (hab : a < b) {c d M : ℕ} (hc : 1 ≤ c) :
    ∃ B : ℕ, ∀ n : ℕ, B < n → ∃ p : ℕ, p.Prime ∧ M * n < p ∧ (p : ℤ) ∣ quadProd β a b c d n := by
  obtain ⟨N, hcert⟩ := exists_kroneckerL1Cert hβ
  exact ⟨bigPrimesThresholdNat β a b c d M N,
    fun _ hn ↦ theo_bigprimespolyT_effective hβ ha hab hc hcert hn⟩

end

end Papers.arxiv_2303_09204
