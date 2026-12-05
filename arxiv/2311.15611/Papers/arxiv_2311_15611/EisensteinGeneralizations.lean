module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jitender Singh, Rishu Garg, "Some
   factorization results on polynomials having integer coefficients", arXiv:2311.15611,
   https://arxiv.org/abs/2311.15611, DOI: https://doi.org/10.1080/00927872.2023.2301530.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_15611.FactorCountHelpers

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.RingTheory.Polynomial.RationalRoot

/-!
# Generalized Eisenstein Factorization Criteria

Generalized Eisenstein divisibility and factorization criteria over $\mathbb{Z}[X]$,
including irreducibility criteria for $j = m$ and $j = m - 1$ and the cyclotomic-quotient
irreducible family $p^{m - 1} \frac{X^n - 1}{X - 1} \pm X^m$, isolated inside
`Papers.arxiv_2311_15611`:
1. `dvd_coeff_of_mul_of_prime_pow_dvd_coeff`: generalized Eisenstein divisibility lemma
   for products $f = g h \in \mathbb{Z}[X]$ when $p^k \mid a_i$ ($i < j$), $p^{k+1} \nmid a_0$,
   $\gcd(k, j) = 1$, and $p \mid g(0), p \mid h(0)$.
2. `exists_factor_natDegree_le_of_prime_pow_dvd_coeff`: generalized Eisenstein factor
   degree bound $k_0 \in \{0, m - j\}$ and irreducibility criteria for $j = m$ and $j = m - 1$.
3. `example1Poly`, `irreducible_example1Poly`, and concrete joint non-vacuity witnesses for both
   $j = m$ and $j = m - 1$.

## Main declarations

- `dvd_coeff_of_mul_of_prime_pow_dvd_coeff`: divisibility at index $j$ when both
  constant terms are divisible by $p$.
- `exists_factor_natDegree_le_of_prime_pow_dvd_coeff`: degree-bound and irreducibility
  criterion with $\gcd(k, j) = 1$.
- `example1Poly`, `example1Poly_def`, `mul_X_sub_one_example1Poly`, `irreducible_example1Poly`:
  family $P_1(X) = p^{m - 1} \frac{X^n - 1}{X - 1} \pm X^m$ and proof of its irreducibility.
- `th1_witness_irreducible_j_eq_m`, `th1_witness_irreducible_j_eq_m_sub_one`: concrete irreducible
  instances in both cases $j = m$ and $j = m - 1$.

## Source correspondence

Read against `arXiv:2311.15611v1` (`JSRG-2023v1.tex`):
- Section 3, `\label{L1}` (lines 233–236):
  `dvd_coeff_of_mul_of_prime_pow_dvd_coeff`.
- Section 2, `\label{th:1}` (lines 130–132):
  `exists_factor_natDegree_le_of_prime_pow_dvd_coeff`.
- Section 2, `Example 1` (lines 185–191):
  `example1Poly`, `mul_X_sub_one_example1Poly`, `irreducible_example1Poly`.
-/

@[expose] public section

namespace Papers.arxiv_2311_15611

open Polynomial

section EisensteinGeneralizations

private lemma int_pow_dvd_iff_le_factorization {p e : ℕ} (hp : p.Prime) {z : ℤ} (hz : z ≠ 0) :
    (p : ℤ) ^ e ∣ z ↔ e ≤ z.natAbs.factorization p := by
  rw [← Int.natCast_pow, Int.natCast_dvd]
  exact hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hz)

private lemma exists_finset_min_arg_min {S : Finset ℕ} (hS : S.Nonempty) (e : ℕ → ℤ) :
    ∃ r₀ ∈ S, (∀ r ∈ S, e r₀ ≤ e r) ∧ (∀ r ∈ S, e r = e r₀ → r₀ ≤ r) := by
  classical
  let M := S.inf' hS e
  have hne : (S.filter fun r ↦ e r = M).Nonempty := by
    obtain ⟨r, hr, hrm⟩ := S.exists_mem_eq_inf' hS e
    exact ⟨r, Finset.mem_filter.mpr ⟨hr, hrm.symm⟩⟩
  refine ⟨(S.filter fun r ↦ e r = M).min' hne, ?_, ?_, ?_⟩
  · exact (Finset.mem_filter.mp (Finset.min'_mem _ hne)).1
  · intro r hr
    rw [(Finset.mem_filter.mp (Finset.min'_mem _ hne)).2]
    exact Finset.inf'_le e hr
  · intro r hr heq
    have hmem : r ∈ S.filter fun x ↦ e x = M :=
      Finset.mem_filter.mpr ⟨hr, heq.trans (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2⟩
    exact Finset.min'_le _ _ hmem

private lemma weighted_sum_neg_imp_lt {j k α β a b r₀ s₀ : ℕ}
    (hj : 0 < j) (hαβ : α + β = k)
    (hneg : ((j : ℤ) * a + (k : ℤ) * r₀ - (j : ℤ) * α) +
      ((j : ℤ) * b + (k : ℤ) * s₀ - (j : ℤ) * β) < 0) :
    a + b < k := by
  have hj' : (0 : ℤ) < j := by exact_mod_cast hj
  have hαβ' : (α : ℤ) + β = k := by exact_mod_cast hαβ
  have h0 : (0 : ℤ) ≤ (k : ℤ) * ((r₀ : ℤ) + s₀) := by positivity
  have hmul : (j : ℤ) * (a + b : ℕ) < (j : ℤ) * k := by
    push_cast
    nlinarith [hαβ', h0]
  exact_mod_cast lt_of_mul_lt_mul_left hmul hj'.le

private lemma weighted_sum_lt_imp_add_lt {j k α β a b c d r₀ s₀ r s : ℕ}
    (hj : 0 < j) (hrs : r + s = r₀ + s₀)
    (hlt : ((j : ℤ) * a + (k : ℤ) * r₀ - (j : ℤ) * α) +
        ((j : ℤ) * b + (k : ℤ) * s₀ - (j : ℤ) * β) <
      ((j : ℤ) * c + (k : ℤ) * r - (j : ℤ) * α) +
        ((j : ℤ) * d + (k : ℤ) * s - (j : ℤ) * β)) :
    a + b < c + d := by
  have hrs' : (r : ℤ) + s = r₀ + s₀ := by exact_mod_cast hrs
  have hkrs : (k : ℤ) * r + (k : ℤ) * s = (k : ℤ) * r₀ + (k : ℤ) * s₀ := by
    linear_combination (k : ℤ) * hrs'
  have hj' : (0 : ℤ) < j := by exact_mod_cast hj
  have hmul : (j : ℤ) * (a + b : ℕ) < (j : ℤ) * (c + d : ℕ) := by
    push_cast
    linarith [hkrs]
  exact_mod_cast lt_of_mul_lt_mul_left hmul hj'.le

/-- **Generalized Eisenstein divisibility lemma**: if $f = g h$ in $\mathbb{Z}[X]$, $p$ is prime,
$j \ge 1$ with $\gcd(k, j) = 1$, $p^k \mid f_i$ for $0 \le i < j$, $p^{k+1} \nmid f_0$, and
$p \mid g(0)$ and $p \mid h(0)$, then $p \mid f_j$. -/
theorem dvd_coeff_of_mul_of_prime_pow_dvd_coeff {f g h : ℤ[X]} (hf : f = g * h)
    {p k j : ℕ} (hp : p.Prime) (hj : 1 ≤ j) (hcop : Nat.Coprime k j)
    (hpi : ∀ i < j, (p : ℤ) ^ k ∣ f.coeff i) (hndvd : ¬ (p : ℤ) ^ (k + 1) ∣ f.coeff 0)
    (hb0 : (p : ℤ) ∣ g.coeff 0) (hc0 : (p : ℤ) ∣ h.coeff 0) :
    (p : ℤ) ∣ f.coeff j := by
  have ha0_ne : f.coeff 0 ≠ 0 := fun h0 ↦ hndvd (h0 ▸ dvd_zero _)
  have ha0_mul : f.coeff 0 = g.coeff 0 * h.coeff 0 := by rw [hf, mul_coeff_zero]
  have hb0_ne : g.coeff 0 ≠ 0 := left_ne_zero_of_mul (ha0_mul ▸ ha0_ne)
  have hc0_ne : h.coeff 0 ≠ 0 := right_ne_zero_of_mul (ha0_mul ▸ ha0_ne)
  set α : ℕ := (g.coeff 0).natAbs.factorization p
  set β : ℕ := (h.coeff 0).natAbs.factorization p
  have hα_pos : 1 ≤ α := by
    have hp1 : (p : ℤ) ^ 1 ∣ g.coeff 0 := by simpa using hb0
    exact (int_pow_dvd_iff_le_factorization hp hb0_ne).mp hp1
  have hβ_pos : 1 ≤ β := by
    have hp1 : (p : ℤ) ^ 1 ∣ h.coeff 0 := by simpa using hc0
    exact (int_pow_dvd_iff_le_factorization hp hc0_ne).mp hp1
  have hαβ_eq : α + β = k := by
    have hfac : (f.coeff 0).natAbs.factorization p = α + β := by
      rw [ha0_mul, Int.natAbs_mul,
        Nat.factorization_mul (Int.natAbs_ne_zero.mpr hb0_ne) (Int.natAbs_ne_zero.mpr hc0_ne)]
      rfl
    have hle : k ≤ α + β := hfac ▸ (int_pow_dvd_iff_le_factorization hp ha0_ne).mp (hpi 0 hj)
    have hnot : ¬ (k + 1 ≤ α + β) := by
      rw [← hfac, ← int_pow_dvd_iff_le_factorization hp ha0_ne]
      exact hndvd
    omega
  by_contra hpj
  let Sg : Finset ℕ := (Finset.range (j + 1)).filter fun r ↦ g.coeff r ≠ 0
  let Sh : Finset ℕ := (Finset.range (j + 1)).filter fun s ↦ h.coeff s ≠ 0
  have h0_Sg : 0 ∈ Sg := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hb0_ne⟩
  have h0_Sh : 0 ∈ Sh := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hc0_ne⟩
  let eb : ℕ → ℤ := fun r ↦
    (j : ℤ) * ((g.coeff r).natAbs.factorization p : ℤ) + (k : ℤ) * r - (j : ℤ) * α
  let ec : ℕ → ℤ := fun s ↦
    (j : ℤ) * ((h.coeff s).natAbs.factorization p : ℤ) + (k : ℤ) * s - (j : ℤ) * β
  obtain ⟨r₀, hr₀_mem, hr₀_min, hr₀_least⟩ := exists_finset_min_arg_min ⟨0, h0_Sg⟩ eb
  obtain ⟨s₀, hs₀_mem, hs₀_min, hs₀_least⟩ := exists_finset_min_arg_min ⟨0, h0_Sh⟩ ec
  have hr₀_ne : g.coeff r₀ ≠ 0 := (Finset.mem_filter.mp hr₀_mem).2
  have hr₀_le_j : r₀ ≤ j :=
    Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hr₀_mem).1)
  have hs₀_ne : h.coeff s₀ ≠ 0 := (Finset.mem_filter.mp hs₀_mem).2
  have hs₀_le_j : s₀ ≤ j :=
    Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hs₀_mem).1)
  have heb0 : eb 0 = 0 := by simp [eb, α]
  have hec0 : ec 0 = 0 := by simp [ec, β]
  have heb_le : eb r₀ ≤ 0 := heb0 ▸ hr₀_min 0 h0_Sg
  have hec_le : ec s₀ ≤ 0 := hec0 ▸ hs₀_min 0 h0_Sh
  have hr₀_lt_j : r₀ < j := by
    refine lt_of_le_of_ne hr₀_le_j fun hjeq ↦ ?_
    have hj_pos : (0 : ℤ) < (j : ℤ) := by omega
    have hge : (j : ℤ) ≤ eb r₀ := by
      dsimp only [eb]
      rw [hjeq]
      nlinarith [show (0 : ℤ) ≤ ((g.coeff j).natAbs.factorization p : ℤ) from Int.natCast_nonneg _,
        show (k : ℤ) = (α : ℤ) + (β : ℤ) by exact_mod_cast hαβ_eq.symm,
        show (1 : ℤ) ≤ (β : ℤ) by exact_mod_cast hβ_pos]
    omega
  have hs₀_lt_j : s₀ < j := by
    refine lt_of_le_of_ne hs₀_le_j fun hjeq ↦ ?_
    have hj_pos : (0 : ℤ) < (j : ℤ) := by omega
    have hge : (j : ℤ) ≤ ec s₀ := by
      dsimp only [ec]
      rw [hjeq]
      nlinarith [show (0 : ℤ) ≤ ((h.coeff j).natAbs.factorization p : ℤ) from Int.natCast_nonneg _,
        show (k : ℤ) = (α : ℤ) + (β : ℤ) by exact_mod_cast hαβ_eq.symm,
        show (1 : ℤ) ≤ (α : ℤ) by exact_mod_cast hα_pos]
    omega
  have hr₀_neg : 0 < r₀ → eb r₀ < 0 := fun hpos ↦ by
    refine lt_of_le_of_ne heb_le fun h0 ↦ ?_
    have hle := hr₀_least 0 h0_Sg (heb0.trans h0.symm)
    omega
  have hs₀_neg : 0 < s₀ → ec s₀ < 0 := fun hpos ↦ by
    refine lt_of_le_of_ne hec_le fun h0 ↦ ?_
    have hle := hs₀_least 0 h0_Sh (hec0.trans h0.symm)
    omega
  have hesum_lt : eb r₀ + ec s₀ < 0 := by
    have hsum : f.coeff j = ∑ x ∈ Finset.antidiagonal j, g.coeff x.1 * h.coeff x.2 := by
      rw [hf, coeff_mul]
    have hex : ∃ x ∈ Finset.antidiagonal j, ¬ (p : ℤ) ∣ g.coeff x.1 * h.coeff x.2 := by
      by_contra! hall
      exact hpj (hsum ▸ Finset.dvd_sum hall)
    rcases hex with ⟨⟨r', s'⟩, hmem, hndvd'⟩
    have hrs : r' + s' = j := Finset.mem_antidiagonal.mp hmem
    have hpr' : ¬ (p : ℤ) ∣ g.coeff r' := fun hdiv ↦ hndvd' (dvd_mul_of_dvd_left hdiv _)
    have hps' : ¬ (p : ℤ) ∣ h.coeff s' := fun hdiv ↦ hndvd' (dvd_mul_of_dvd_right hdiv _)
    have hr'_ne : g.coeff r' ≠ 0 := fun h0 ↦ hpr' (h0 ▸ dvd_zero _)
    have hs'_ne : h.coeff s' ≠ 0 := fun h0 ↦ hps' (h0 ▸ dvd_zero _)
    have hr'_pos : 0 < r' := Nat.pos_of_ne_zero fun h0 ↦ hpr' (h0 ▸ hb0)
    have hs'_pos : 0 < s' := Nat.pos_of_ne_zero fun h0 ↦ hps' (h0 ▸ hc0)
    have hr'_mem : r' ∈ Sg := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hr'_ne⟩
    have hs'_mem : s' ∈ Sh := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hs'_ne⟩
    have hfac_r' : (g.coeff r').natAbs.factorization p = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (by rwa [← Int.natCast_dvd])
    have hfac_s' : (h.coeff s').natAbs.factorization p = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (by rwa [← Int.natCast_dvd])
    have hesum : eb r' + ec s' = 0 := by
      dsimp only [eb, ec]
      rw [hfac_r', hfac_s']
      push_cast
      have h1 : (r' : ℤ) + (s' : ℤ) = (j : ℤ) := by exact_mod_cast hrs
      have h2 : (α : ℤ) + (β : ℤ) = (k : ℤ) := by exact_mod_cast hαβ_eq
      linear_combination (k : ℤ) * h1 - (j : ℤ) * h2
    have heb_ne : eb r' ≠ 0 := by
      intro h0
      dsimp only [eb] at h0
      rw [hfac_r'] at h0
      have h0' : (k : ℤ) * (r' : ℤ) = (j : ℤ) * (α : ℤ) := by
        simp only [Nat.cast_zero, mul_zero, zero_add] at h0
        linarith
      have hmul_nat : k * r' = j * α := by exact_mod_cast h0'
      have hdvd_r' : j ∣ r' := hcop.symm.dvd_of_dvd_mul_left ⟨α, hmul_nat⟩
      exact absurd (Nat.le_of_dvd hr'_pos hdvd_r') (by omega)
    have hr'_ge : eb r₀ ≤ eb r' := hr₀_min r' hr'_mem
    have hs'_ge : ec s₀ ≤ ec s' := hs₀_min s' hs'_mem
    omega
  have hi₀_lt : r₀ + s₀ < j := by
    by_cases hr0 : r₀ = 0
    · omega
    · by_cases hs0 : s₀ = 0
      · omega
      · have hmb_neg : eb r₀ < 0 := hr₀_neg (Nat.pos_of_ne_zero hr0)
        have hmc_neg : ec s₀ < 0 := hs₀_neg (Nat.pos_of_ne_zero hs0)
        have hk1 : (k : ℤ) * r₀ < (j : ℤ) * α := by
          dsimp only [eb] at hmb_neg
          nlinarith [show (0 : ℤ) ≤ ((g.coeff r₀).natAbs.factorization p : ℤ) from
            Int.natCast_nonneg _]
        have hk2 : (k : ℤ) * s₀ < (j : ℤ) * β := by
          dsimp only [ec] at hmc_neg
          nlinarith [show (0 : ℤ) ≤ ((h.coeff s₀).natAbs.factorization p : ℤ) from
            Int.natCast_nonneg _]
        have hk_sum : (k : ℤ) * ((r₀ : ℤ) + s₀) < (j : ℤ) * k := by
          have : (α : ℤ) + (β : ℤ) = (k : ℤ) := by exact_mod_cast hαβ_eq
          nlinarith
        have hk_pos : (0 : ℤ) < (k : ℤ) := by omega
        have : (r₀ : ℤ) + (s₀ : ℤ) < (j : ℤ) := by nlinarith
        omega
  set i₀ : ℕ := r₀ + s₀
  set v : ℕ := (g.coeff r₀).natAbs.factorization p + (h.coeff s₀).natAbs.factorization p
  have hv_lt : v < k := weighted_sum_neg_imp_lt hj hαβ_eq hesum_lt
  have hnot_v : ¬ (p : ℤ) ^ (v + 1) ∣ g.coeff r₀ * h.coeff s₀ := by
    rw [int_pow_dvd_iff_le_factorization hp (mul_ne_zero hr₀_ne hs₀_ne), Int.natAbs_mul,
      Nat.factorization_mul (Int.natAbs_ne_zero.mpr hr₀_ne) (Int.natAbs_ne_zero.mpr hs₀_ne)]
    change ¬ (v + 1 ≤ v)
    omega
  have hsum_i₀ : f.coeff i₀ = g.coeff r₀ * h.coeff s₀ +
      ∑ y ∈ (Finset.antidiagonal i₀).erase (r₀, s₀), g.coeff y.1 * h.coeff y.2 := by
    rw [hf, coeff_mul, add_comm]
    exact (Finset.sum_erase_add (Finset.antidiagonal i₀)
      (fun y ↦ g.coeff y.1 * h.coeff y.2) (Finset.mem_antidiagonal.mpr rfl)).symm
  have hdvd_other : (p : ℤ) ^ (v + 1) ∣
      ∑ y ∈ (Finset.antidiagonal i₀).erase (r₀, s₀), g.coeff y.1 * h.coeff y.2 := by
    refine Finset.dvd_sum fun y hy ↦ ?_
    obtain ⟨hne, hy_anti⟩ := Finset.mem_erase.mp hy
    have hysum : y.1 + y.2 = i₀ := Finset.mem_antidiagonal.mp hy_anti
    by_cases hgy : g.coeff y.1 = 0
    · simp [hgy]
    · by_cases hhy : h.coeff y.2 = 0
      · simp [hhy]
      · have hy1_mem : y.1 ∈ Sg := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hgy⟩
        have hy2_mem : y.2 ∈ Sh := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hhy⟩
        have h1_le : eb r₀ ≤ eb y.1 := hr₀_min y.1 hy1_mem
        have h2_le : ec s₀ ≤ ec y.2 := hs₀_min y.2 hy2_mem
        have hstrict : eb r₀ + ec s₀ < eb y.1 + ec y.2 := by
          refine lt_of_le_of_ne (add_le_add h1_le h2_le) fun heq ↦ hne ?_
          have h1eq : eb y.1 = eb r₀ := by omega
          have h2eq : ec y.2 = ec s₀ := by omega
          have hr_le : r₀ ≤ y.1 := hr₀_least y.1 hy1_mem h1eq
          have hs_le : s₀ ≤ y.2 := hs₀_least y.2 hy2_mem h2eq
          ext <;> dsimp only <;> omega
        have hv_lt_y : v + 1 ≤
            (g.coeff y.1).natAbs.factorization p + (h.coeff y.2).natAbs.factorization p :=
          weighted_sum_lt_imp_add_lt hj hysum hstrict
        rw [int_pow_dvd_iff_le_factorization hp (mul_ne_zero hgy hhy), Int.natAbs_mul,
          Nat.factorization_mul (Int.natAbs_ne_zero.mpr hgy) (Int.natAbs_ne_zero.mpr hhy)]
        exact hv_lt_y
  have hdvd_fi₀ : (p : ℤ) ^ (v + 1) ∣ f.coeff i₀ :=
    (pow_dvd_pow (p : ℤ) (Nat.succ_le_of_lt hv_lt)).trans (hpi i₀ hi₀_lt)
  have hdvd_lead : (p : ℤ) ^ (v + 1) ∣ g.coeff r₀ * h.coeff s₀ := by
    have hdiff : g.coeff r₀ * h.coeff s₀ =
        f.coeff i₀ - ∑ y ∈ (Finset.antidiagonal i₀).erase (r₀, s₀), g.coeff y.1 * h.coeff y.2 :=
      eq_sub_of_add_eq hsum_i₀.symm
    rw [hdiff]
    exact dvd_sub hdvd_fi₀ hdvd_other
  exact hnot_v hdvd_lead

private lemma natDegree_right_le_of_not_dvd {f g h : ℤ[X]} (hmul : f = g * h)
    {m p k j : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (hjm : j ≤ m) (hdeg : f.natDegree ≤ m)
    (hpj : ¬ (p : ℤ) ∣ f.coeff j) (hpi : ∀ i < j, (p : ℤ) ^ k ∣ f.coeff i)
    (hc0 : ¬ (p : ℤ) ∣ h.coeff 0) :
    h.natDegree ≤ m - j := by
  have hcop : IsCoprime ((p : ℤ) ^ k) (h.coeff 0) :=
    ((Prime.coprime_iff_not_dvd (Nat.prime_iff_prime_int.mp hp)).mpr hc0).pow_left
  have hb_dvd : ∀ i < j, (p : ℤ) ^ k ∣ g.coeff i := by
    intro i hi
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      have hci : f.coeff i = g.coeff i * h.coeff 0 +
          ∑ x ∈ (Finset.antidiagonal i).erase (i, 0), g.coeff x.1 * h.coeff x.2 := by
        rw [hmul, coeff_mul, add_comm]
        exact (Finset.sum_erase_add (Finset.antidiagonal i)
          (fun x ↦ g.coeff x.1 * h.coeff x.2) (Finset.mem_antidiagonal.mpr (add_zero i))).symm
      have hdvd_sum : (p : ℤ) ^ k ∣
          ∑ x ∈ (Finset.antidiagonal i).erase (i, 0), g.coeff x.1 * h.coeff x.2 := by
        refine Finset.dvd_sum fun x hx ↦ ?_
        obtain ⟨hne, hx_anti⟩ := Finset.mem_erase.mp hx
        have hxsum : x.1 + x.2 = i := Finset.mem_antidiagonal.mp hx_anti
        have hx1_lt : x.1 < i := by
          refine lt_of_le_of_ne (by omega) fun heq ↦ hne ?_
          ext <;> dsimp only <;> omega
        exact dvd_mul_of_dvd_left (ih x.1 hx1_lt (hx1_lt.trans hi)) _
      have hdvd_prod : (p : ℤ) ^ k ∣ g.coeff i * h.coeff 0 := by
        have hdiff : g.coeff i * h.coeff 0 = f.coeff i -
            ∑ x ∈ (Finset.antidiagonal i).erase (i, 0), g.coeff x.1 * h.coeff x.2 :=
          eq_sub_of_add_eq hci.symm
        rw [hdiff]
        exact dvd_sub (hpi i hi) hdvd_sum
      exact hcop.dvd_of_dvd_mul_right hdvd_prod
  have hcj : f.coeff j = g.coeff j * h.coeff 0 +
      ∑ x ∈ (Finset.antidiagonal j).erase (j, 0), g.coeff x.1 * h.coeff x.2 := by
    rw [hmul, coeff_mul, add_comm]
    exact (Finset.sum_erase_add (Finset.antidiagonal j)
      (fun x ↦ g.coeff x.1 * h.coeff x.2) (Finset.mem_antidiagonal.mpr (add_zero j))).symm
  have hdvd_tail : (p : ℤ) ∣
      ∑ x ∈ (Finset.antidiagonal j).erase (j, 0), g.coeff x.1 * h.coeff x.2 := by
    refine Finset.dvd_sum fun x hx ↦ ?_
    obtain ⟨hne, hx_anti⟩ := Finset.mem_erase.mp hx
    have hxsum : x.1 + x.2 = j := Finset.mem_antidiagonal.mp hx_anti
    have hx1_lt : x.1 < j := by
      refine lt_of_le_of_ne (by omega) fun heq ↦ hne ?_
      ext <;> dsimp only <;> omega
    have hp_dvd : (p : ℤ) ∣ g.coeff x.1 := by
      simpa only [pow_one] using (pow_dvd_pow (p : ℤ) hk).trans (hb_dvd x.1 hx1_lt)
    exact dvd_mul_of_dvd_left hp_dvd _
  have hgj_ne : g.coeff j ≠ 0 := fun h0 ↦ by
    apply hpj
    rw [hcj, h0, zero_mul, zero_add]
    exact hdvd_tail
  have hf_ne : f ≠ 0 := fun h0 ↦ hpj (by simp [h0])
  have hg_ne : g ≠ 0 := left_ne_zero_of_mul (hmul ▸ hf_ne)
  have hh_ne : h ≠ 0 := right_ne_zero_of_mul (hmul ▸ hf_ne)
  have hj_le_g : j ≤ g.natDegree := le_natDegree_of_ne_zero hgj_ne
  have hgh_deg : g.natDegree + h.natDegree ≤ j + (m - j) := by
    rw [← natDegree_mul hg_ne hh_ne, ← hmul, Nat.add_sub_of_le hjm]
    exact hdeg
  omega

/-- **Generalized Eisenstein factorization and irreducibility criterion**: if
$f \in \mathbb{Z}[X]$ has $\deg f \le m$, $p$ is prime, $k, j \ge 1$ are coprime with
$j \le m$, $p \nmid f_j$, $p^k \mid f_i$ for $0 \le i < j$, and $p^{k+1} \nmid f_0$, then every
factorization $f = g h$ in $\mathbb{Z}[X]$ has a factor of degree at most some
$k_0 \in \{0, m - j\}$. In particular, if $f$ is primitive, then $f$ is irreducible when $j = m$,
or when $j = m - 1$ and $f$ has no rational root. -/
theorem exists_factor_natDegree_le_of_prime_pow_dvd_coeff (f : ℤ[X]) {m p k j : ℕ}
    (hp : p.Prime) (hk : 1 ≤ k) (hj : 1 ≤ j) (hjm : j ≤ m) (hcop : Nat.Coprime k j)
    (hdeg : f.natDegree ≤ m) (hpj : ¬ (p : ℤ) ∣ f.coeff j)
    (hpi : ∀ i < j, (p : ℤ) ^ k ∣ f.coeff i)
    (hndvd : ¬ (p : ℤ) ^ (k + 1) ∣ f.coeff 0) :
    (∃ k₀ ∈ ({0, m - j} : Set ℕ),
      ∀ g h : ℤ[X], f = g * h → min g.natDegree h.natDegree ≤ k₀) ∧
      (f.IsPrimitive → j = m → Irreducible f) ∧
      (f.IsPrimitive → j = m - 1 → (¬ ∃ q : ℚ, aeval q f = 0) → Irreducible f) := by
  have hpart1 : ∀ g h : ℤ[X], f = g * h → min g.natDegree h.natDegree ≤ m - j := by
    intro g h hmul
    by_cases hc0 : (p : ℤ) ∣ h.coeff 0
    · by_cases hb0 : (p : ℤ) ∣ g.coeff 0
      · exact False.elim (hpj (dvd_coeff_of_mul_of_prime_pow_dvd_coeff hmul hp hj hcop hpi hndvd
          hb0 hc0))
      · have hmul' : f = h * g := hmul.trans (mul_comm g h)
        exact (min_le_left _ _).trans
          (natDegree_right_le_of_not_dvd hmul' hp hk hjm hdeg hpj hpi hb0)
    · exact (min_le_right _ _).trans
        (natDegree_right_le_of_not_dvd hmul hp hk hjm hdeg hpj hpi hc0)
  have hm_pos : 1 ≤ m := hj.trans hjm
  have hf_nu : ¬ IsUnit f := fun hu ↦ by
    have hdeg0 : f.natDegree = 0 := natDegree_eq_zero_of_isUnit hu
    have hf_ne : f.coeff j ≠ 0 := fun h0 ↦ hpj (h0 ▸ dvd_zero _)
    have hj_le := le_natDegree_of_ne_zero hf_ne
    omega
  refine ⟨⟨m - j, Or.inr rfl, hpart1⟩, ?_, ?_⟩
  · intro hf_prim hjm_eq
    refine irreducible_of_isPrimitive_of_min_natDegree_eq_zero hf_prim hf_nu fun g h hmul ↦ ?_
    have hle := hpart1 g h hmul
    rw [hjm_eq, Nat.sub_self] at hle
    exact Nat.le_zero.mp hle
  · intro hf_prim hjm_eq hnoroot
    refine irreducible_of_isPrimitive_of_min_natDegree_le_one hf_prim hf_nu hnoroot
      fun g h hmul ↦ ?_
    have hle := hpart1 g h hmul
    have hsub : m - j ≤ 1 := by omega
    exact hle.trans hsub

end EisensteinGeneralizations

section Example1

/-- The polynomial $P_1(X) = p^{m - 1} \sum_{i = 0}^{n - 1} X^i + s X^m \in \mathbb{Z}[X]$
with $s = \pm 1$. -/
noncomputable def example1Poly (p m n : ℕ) (s : ℤ) : ℤ[X] :=
  C ((p : ℤ) ^ (m - 1)) * (∑ i ∈ Finset.range n, X ^ i) + C s * X ^ m

/-- Definitional unfolding of `example1Poly`. -/
theorem example1Poly_def (p m n : ℕ) (s : ℤ) :
    example1Poly p m n s = C ((p : ℤ) ^ (m - 1)) * (∑ i ∈ Finset.range n, X ^ i) + C s * X ^ m :=
  rfl

/-- Relating `example1Poly` to the quotient expression $(X^n - 1) / (X - 1)$:
$(X - 1) P_1(X) = p^{m - 1} (X^n - 1) + s (X - 1) X^m$. -/
theorem mul_X_sub_one_example1Poly (p m n : ℕ) (s : ℤ) :
    (X - 1) * example1Poly p m n s =
      C ((p : ℤ) ^ (m - 1)) * (X ^ n - 1) + C s * (X - 1) * X ^ m := by
  rw [example1Poly_def, mul_add]
  have hgeom : (X - 1 : ℤ[X]) * (∑ i ∈ Finset.range n, X ^ i) = X ^ n - 1 := by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
      ring
  calc (X - 1) * (C ((p : ℤ) ^ (m - 1)) * ∑ i ∈ Finset.range n, X ^ i) +
        (X - 1) * (C s * X ^ m)
      = C ((p : ℤ) ^ (m - 1)) * ((X - 1) * ∑ i ∈ Finset.range n, X ^ i) +
          C s * (X - 1) * X ^ m := by ring
    _ = C ((p : ℤ) ^ (m - 1)) * (X ^ n - 1) + C s * (X - 1) * X ^ m := by rw [hgeom]

private lemma coeff_example1Poly_of_lt {p m n : ℕ} (s : ℤ) {i : ℕ} (hi : i < m) :
    (example1Poly p m n s).coeff i = if i < n then (p : ℤ) ^ (m - 1) else 0 := by
  rw [example1Poly_def, coeff_add, coeff_C_mul, finsetSum_coeff, coeff_C_mul_X_pow,
    ite_eq_right hi.ne, add_zero]
  simp only [coeff_X_pow]
  by_cases hin : i < n
  · rw [ite_eq_left hin, Finset.sum_eq_single i]
    · simp
    · intro k _ hki
      simp [hki.symm]
    · intro hi_not
      exact False.elim (hi_not (Finset.mem_range.mpr hin))
  · rw [ite_eq_right hin]
    have hsum0 : (∑ k ∈ Finset.range n, if i = k then (1 : ℤ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hkn := Finset.mem_range.mp hk
      simp [show i ≠ k by omega]
    rw [hsum0, mul_zero]

private lemma coeff_example1Poly_self {p m n : ℕ} (hm : n ≤ m) (s : ℤ) :
    (example1Poly p m n s).coeff m = s := by
  rw [example1Poly_def, coeff_add, coeff_C_mul, finsetSum_coeff, coeff_C_mul_X_pow,
    ite_eq_left rfl]
  have hsum0 : (∑ k ∈ Finset.range n, (X ^ k : ℤ[X]).coeff m) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hkn := Finset.mem_range.mp hk
    rw [coeff_X_pow, ite_eq_right (by omega)]
  rw [hsum0, mul_zero, zero_add]

private lemma natDegree_example1Poly_le {p m n : ℕ} (hm : n ≤ m) (s : ℤ) :
    (example1Poly p m n s).natDegree ≤ m := by
  refine natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
  rw [example1Poly_def, coeff_add, coeff_C_mul, finsetSum_coeff, coeff_C_mul_X_pow,
    ite_eq_right hk.ne', add_zero]
  have hsum0 : (∑ i ∈ Finset.range n, (X ^ i : ℤ[X]).coeff k) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hin := Finset.mem_range.mp hi
    rw [coeff_X_pow, ite_eq_right (by omega)]
  rw [hsum0, mul_zero]

/-- For a prime $p$, integers $m \ge n \ge 2$, and $s \in \{1, -1\}$,
`example1Poly p m n s` is irreducible in $\mathbb{Z}[X]$. -/
theorem irreducible_example1Poly {p m n : ℕ} (hp : p.Prime) (hn : 2 ≤ n) (hm : n ≤ m)
    {s : ℤ} (hs : s = 1 ∨ s = -1) :
    Irreducible (example1Poly p m n s) := by
  have hm2 : 2 ≤ m := hn.trans hm
  have hk : 1 ≤ m - 1 := by omega
  have hj : 1 ≤ m := by omega
  have hcop : Nat.Coprime (m - 1) m := by
    conv_rhs => rw [show m = (m - 1) + 1 by omega]
    exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  have hdeg : (example1Poly p m n s).natDegree ≤ m := natDegree_example1Poly_le hm s
  have hpm : ¬ (p : ℤ) ∣ (example1Poly p m n s).coeff m := by
    rw [coeff_example1Poly_self hm]
    intro hdvd
    have h1 : (p : ℤ) ∣ 1 := by
      rcases hs with rfl | rfl
      · exact hdvd
      · exact Int.dvd_neg.mp hdvd
    have := Int.ofNat_dvd.mp h1
    exact hp.not_dvd_one this
  have hpi : ∀ i < m, (p : ℤ) ^ (m - 1) ∣ (example1Poly p m n s).coeff i := fun i hi ↦ by
    rw [coeff_example1Poly_of_lt s hi]
    split_ifs <;> simp
  have hc0 : (example1Poly p m n s).coeff 0 = (p : ℤ) ^ (m - 1) := by
    rw [coeff_example1Poly_of_lt s (by omega), ite_eq_left (by omega)]
  have hndvd : ¬ (p : ℤ) ^ ((m - 1) + 1) ∣ (example1Poly p m n s).coeff 0 := by
    rw [hc0, ← Int.natCast_pow, ← Int.natCast_pow, Int.ofNat_dvd,
      Nat.pow_dvd_pow_iff_le_right hp.one_lt]
    omega
  have hprim : (example1Poly p m n s).IsPrimitive := by
    refine isPrimitive_iff_isUnit_of_C_dvd.mpr fun r hr ↦ ?_
    have hrdvd := (C_dvd_iff_dvd_coeff r (example1Poly p m n s)).mp hr m
    rw [coeff_example1Poly_self hm] at hrdvd
    have hus : IsUnit s := by
      rcases hs with rfl | rfl <;> simp
    exact isUnit_of_dvd_unit hrdvd hus
  exact (exists_factor_natDegree_le_of_prime_pow_dvd_coeff (example1Poly p m n s)
    hp hk hj le_rfl hcop hdeg hpm hpi hndvd).2.1 hprim rfl

/-- Concrete joint non-vacuity witness for
`exists_factor_natDegree_le_of_prime_pow_dvd_coeff` in the $j = m$ branch:
$4 + 4 X + X^3 \in \mathbb{Z}[X]$ (i.e. $p = 2, m = 3, n = 2, s = 1$) is irreducible. -/
theorem th1_witness_irreducible_j_eq_m : Irreducible (4 + 4 * X + X ^ 3 : ℤ[X]) := by
  have heq : example1Poly 2 3 2 1 = 4 + 4 * X + X ^ 3 := by
    simp only [example1Poly_def, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      zero_add, pow_zero, pow_one]
    norm_num
    ring
  rw [← heq]
  exact irreducible_example1Poly Nat.prime_two le_rfl (by decide) (Or.inl rfl)

/-- Concrete joint non-vacuity witness for
`exists_factor_natDegree_le_of_prime_pow_dvd_coeff` in the $j = m - 1$ branch:
$2 + 2 X + 3 X^2 + X^3 \in \mathbb{Z}[X]$ ($p = 2, k = 1, m = 3, j = 2$) is irreducible. -/
theorem th1_witness_irreducible_j_eq_m_sub_one :
    Irreducible (2 + 2 * X + 3 * X ^ 2 + X ^ 3 : ℤ[X]) := by
  let f : ℤ[X] := C 2 * X ^ 0 + C 2 * X ^ 1 + C 3 * X ^ 2 + C 1 * X ^ 3
  have hf_def : f = 2 + 2 * X + 3 * X ^ 2 + X ^ 3 := by simp [f]
  rw [← hf_def]
  have hf_c0 : f.coeff 0 = 2 := by simp only [f, coeff_add, coeff_C_mul_X_pow]; decide
  have hf_c1 : f.coeff 1 = 2 := by simp only [f, coeff_add, coeff_C_mul_X_pow]; decide
  have hf_c2 : f.coeff 2 = 3 := by simp only [f, coeff_add, coeff_C_mul_X_pow]; decide
  have hf_c3 : f.coeff 3 = 1 := by simp only [f, coeff_add, coeff_C_mul_X_pow]; decide
  have hf_above : ∀ k > 3, f.coeff k = 0 := fun k hk ↦ by
    simp only [f, coeff_add, coeff_C_mul_X_pow, ite_eq_right (show k ≠ 0 by omega),
      ite_eq_right (show k ≠ 1 by omega), ite_eq_right (show k ≠ 2 by omega),
      ite_eq_right (show k ≠ 3 by omega), add_zero]
  have hdeg : f.natDegree ≤ 3 := natDegree_le_iff_coeff_eq_zero.mpr hf_above
  have hdeg3 : f.natDegree = 3 := natDegree_eq_of_le_of_coeff_ne_zero hdeg (by omega)
  have hf_monic : f.Monic := by rw [Monic, leadingCoeff, hdeg3, hf_c3]
  have hpi : ∀ i < 2, ((2 : ℕ) : ℤ) ^ 1 ∣ f.coeff i := fun i hi ↦ by
    interval_cases i <;> simp [hf_c0, hf_c1]
  have hnoroot : ¬ ∃ q : ℚ, aeval q f = 0 := by
    rintro ⟨q, hq⟩
    obtain ⟨z, rfl, hzdvd⟩ := exists_integer_of_is_root_of_monic hf_monic hq
    have hz_eq : 2 + 2 * z + 3 * z ^ 2 + z ^ 3 = 0 := by
      have hcast : ((2 + 2 * z + 3 * z ^ 2 + z ^ 3 : ℤ) : ℚ) = 0 := by
        simp only [hf_def, map_add, map_mul, map_pow, map_ofNat, aeval_X, eq_intCast] at hq
        push_cast
        exact hq
      exact_mod_cast hcast
    have hz_abs : z.natAbs ∣ 2 := by
      have : z ∣ (2 : ℤ) := hf_c0 ▸ hzdvd
      exact Int.natAbs_dvd_natAbs.mpr this
    have hz_le : z.natAbs ≤ 2 := Nat.le_of_dvd (by decide) hz_abs
    have hcases : z = -2 ∨ z = -1 ∨ z = 0 ∨ z = 1 ∨ z = 2 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl <;> omega
  exact (exists_factor_natDegree_le_of_prime_pow_dvd_coeff f (m := 3) (p := 2) (k := 1) (j := 2)
    Nat.prime_two le_rfl (by decide) (by decide) (by decide) hdeg
    (by simp [hf_c2]) hpi (by simp [hf_c0])).2.2 hf_monic.isPrimitive rfl hnoroot

end Example1

end Papers.arxiv_2311_15611
