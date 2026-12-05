module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elif Kızıldere Mutlu, Maohua Le, Gökhan
   Soydan, "An elementary approach to the generalized Ramanujan-Nagell equation",
   arXiv:2301.05431, https://arxiv.org/abs/2301.05431. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2301_05431/README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Topology.Separation.Hausdorff

import PaperLib.NumberTheory.Sieve.ProgressionReciprocal
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.ZMod.QuotientRing

/-!
# Asymptotic Density of Parameters Eliminated by Modular Congruence for `arXiv:2301.05431`

This module formalizes the unnumbered density statement following Theorem 1.1 in
`main.tex` (lines 84–88): letting $N_0(N)$ be the number of
integers $1 \le k \le N$ such that $2k - 1$ has a divisor $d \equiv \pm 3 \pmod 8$, the
prime reciprocal sum $\sum_{p \equiv \pm 3 \pmod 8} 1/p$ diverges, the Euler product
$\prod_{p \le P,\, p \equiv \pm 3 \pmod 8} (1 - 1/p)$ converges to $0$, and a finite sieve
modulo $\prod_{p \in S} p$ yields $\lim_{N \to \infty} N_0(N) / N = 1$.

## Main declarations

- `Papers.arxiv_2301_05431.hasDivModThreeOrFive`: predicate that `2 * k - 1` has a divisor
  congruent to `3` or `5` modulo `8`.
- `Papers.arxiv_2301_05431.hasDivModThreeOrFive_iff_prime`: equivalence with having a prime
  divisor `p ≡ ±3 (mod 8)`.
- `Papers.arxiv_2301_05431.exceptionalCount`: count $N_0(N)$ of `1 ≤ k ≤ N` satisfying
  `hasDivModThreeOrFive k`.
- `Papers.arxiv_2301_05431.sum_inv_primesModThreeOrFive_gt`: divergence of the prime
  reciprocal sum over `p ≡ ±3 (mod 8)`.
- `Papers.arxiv_2301_05431.tendsto_one_sub_euler_prod`: convergence of
  `1 - ∏_{p ≤ P, p ≡ ±3 [8]} (1 - 1/p)` to `1`.
- `Papers.arxiv_2301_05431.card_Icc_filter_not_dvd_le`: finite sieve upper bound via the
  Chinese Remainder Theorem.
- `Papers.arxiv_2301_05431.tendsto_exceptionalCount_div_one`: `N₀(N) / N → 1` as `N → ∞`.
- `Papers.arxiv_2301_05431.exceptionalCount_ratio_tendsto_euler`: matching limits
  `lim N₀(N)/N = 1 = lim (1 - ∏ (1 - 1/p))`.

## Source correspondence

- `main.tex` lines 80–88 (`arXiv:2301.05431`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_05431

section ExceptionalSet

/-- Predicate that `2 * k - 1` has a natural divisor `d` satisfying `d ≡ ±3 (mod 8)` (i.e.
`d % 8 = 3 ∨ d % 8 = 5`). -/
def hasDivModThreeOrFive (k : ℕ) : Prop :=
  ∃ d : ℕ, d ∣ 2 * k - 1 ∧ (d % 8 = 3 ∨ d % 8 = 5)

/-- Definitional equality for `hasDivModThreeOrFive`. -/
theorem hasDivModThreeOrFive_def :
    hasDivModThreeOrFive = fun k : ℕ ↦ ∃ d : ℕ, d ∣ 2 * k - 1 ∧ (d % 8 = 3 ∨ d % 8 = 5) := by
  rfl

/-- Characterizing equivalence for `hasDivModThreeOrFive`. -/
@[simp, grind =]
theorem hasDivModThreeOrFive_iff {k : ℕ} :
    hasDivModThreeOrFive k ↔ ∃ d : ℕ, d ∣ 2 * k - 1 ∧ (d % 8 = 3 ∨ d % 8 = 5) := by
  rfl

/-- Decidability of `hasDivModThreeOrFive`. -/
instance instDecidableHasDivModThreeOrFive (k : ℕ) : Decidable (hasDivModThreeOrFive k) :=
  if hk : k = 0 then
    isTrue (hasDivModThreeOrFive_iff.mpr ⟨3, by simp [hk], Or.inl (by decide)⟩)
  else
    decidable_of_iff
      (∃ d ∈ Finset.Icc 1 (2 * k - 1), d ∣ 2 * k - 1 ∧ (d % 8 = 3 ∨ d % 8 = 5))
      (by
        rw [hasDivModThreeOrFive_iff]
        refine ⟨fun ⟨d, _, hd, hm⟩ ↦ ⟨d, hd, hm⟩, fun ⟨d, hd, hm⟩ ↦ ⟨d, ?_, hd, hm⟩⟩
        have hm1 : 0 < 2 * k - 1 := by omega
        have hd0 : d ≠ 0 := fun h0 ↦ by simp [h0] at hm
        exact Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hd0, Nat.le_of_dvd hm1 hd⟩)

private lemma exists_prime_dvd_mod_eight :
    ∀ d : ℕ, d % 8 = 3 ∨ d % 8 = 5 → ∃ p : ℕ, p.Prime ∧ p ∣ d ∧ (p % 8 = 3 ∨ p % 8 = 5) := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro hm
    have hd2 : 2 ≤ d := by omega
    by_cases hp : d.Prime
    · exact ⟨d, hp, dvd_rfl, hm⟩
    · let p := d.minFac
      have hpr : p.Prime := Nat.minFac_prime (by omega)
      have hpd : p ∣ d := Nat.minFac_dvd d
      by_cases hpm : p % 8 = 3 ∨ p % 8 = 5
      · exact ⟨p, hpr, hpd, hpm⟩
      · let q := d / p
        have hpq : p * q = d := Nat.mul_div_cancel' hpd
        have hq_pos : 0 < q := by
          rcases Nat.eq_zero_or_pos q with hq0 | hq0
          · rw [hq0, mul_zero] at hpq; omega
          · exact hq0
        have hqd : q < d := by
          have hp2 : 2 ≤ p := hpr.two_le
          nlinarith
        have hd_odd : d % 2 = 1 := by omega
        have hp_odd : p % 2 = 1 := by
          have h2 : (p * q) % 2 = 1 := by rw [hpq]; exact hd_odd
          rw [Nat.mul_mod] at h2
          rcases Nat.mod_two_eq_zero_or_one p with h | h <;> simp_all
        have hq_odd : q % 2 = 1 := by
          have h2 : (p * q) % 2 = 1 := by rw [hpq]; exact hd_odd
          rw [Nat.mul_mod] at h2
          rcases Nat.mod_two_eq_zero_or_one q with h | h <;> simp_all
        have hp_17 : p % 8 = 1 ∨ p % 8 = 7 := by omega
        have hqm : q % 8 = 3 ∨ q % 8 = 5 := by
          have h8 : (p * q) % 8 = 3 ∨ (p * q) % 8 = 5 := by rw [hpq]; exact hm
          rw [Nat.mul_mod] at h8
          rcases hp_17 with h1 | h7
          · rw [h1] at h8; omega
          · rw [h7] at h8; omega
        obtain ⟨r, hr, hrq, hrm⟩ := ih q hqd hqm
        exact ⟨r, hr, hrq.trans (Nat.div_dvd_of_dvd hpd), hrm⟩

/-- A natural number `2 * k - 1` has a divisor `d ≡ ±3 (mod 8)` iff it has a prime divisor
`p ≡ ±3 (mod 8)`. -/
theorem hasDivModThreeOrFive_iff_prime (k : ℕ) :
    hasDivModThreeOrFive k ↔
      ∃ p : ℕ, p.Prime ∧ p ∣ 2 * k - 1 ∧ (p % 8 = 3 ∨ p % 8 = 5) := by
  rw [hasDivModThreeOrFive_iff]
  refine ⟨?_, fun ⟨p, _, hp, hm⟩ ↦ ⟨p, hp, hm⟩⟩
  rintro ⟨d, hd, hm⟩
  obtain ⟨p, hp, hpd, hpm⟩ := exists_prime_dvd_mod_eight d hm
  exact ⟨p, hp, hpd.trans hd, hpm⟩

/-- For `1 ≤ k`, `hasDivModThreeOrFive k` is equivalent to the existence of an integer divisor
`d` of `2 * (k : ℤ) - 1` satisfying `d ≡ 3 [ZMOD 8]` or `d ≡ -3 [ZMOD 8]`. -/
theorem hasDivModThreeOrFive_iff_int {k : ℕ} (hk : 1 ≤ k) :
    hasDivModThreeOrFive k ↔
      ∃ d : ℤ, d ∣ 2 * (k : ℤ) - 1 ∧ (d ≡ 3 [ZMOD 8] ∨ d ≡ -3 [ZMOD 8]) := by
  have hcast : ((2 * k - 1 : ℕ) : ℤ) = 2 * (k : ℤ) - 1 := by omega
  rw [hasDivModThreeOrFive_iff]
  constructor
  · rintro ⟨d, hd, h3 | h5⟩
    · refine ⟨(d : ℤ), hcast ▸ Int.natCast_dvd_natCast.mpr hd, Or.inl ?_⟩
      change ((d : ℤ) % 8) = (3 : ℤ) % 8
      omega
    · refine ⟨(d : ℤ), hcast ▸ Int.natCast_dvd_natCast.mpr hd, Or.inr ?_⟩
      change ((d : ℤ) % 8) = (-3 : ℤ) % 8
      omega
  · rintro ⟨d, hd, hm⟩
    refine ⟨d.natAbs, ?_, ?_⟩
    · rw [← Int.natCast_dvd_natCast, hcast]
      exact Int.natAbs_dvd.mpr hd
    · rcases Int.natAbs_eq d with hna | hna
      · rcases hm with h3 | h3
        · have : d % 8 = 3 := by change d % 8 = (3 : ℤ) % 8 at h3; omega
          omega
        · have : d % 8 = 5 := by change d % 8 = (-3 : ℤ) % 8 at h3; omega
          omega
      · rcases hm with h3 | h3
        · have : d % 8 = 3 := by change d % 8 = (3 : ℤ) % 8 at h3; omega
          omega
        · have : d % 8 = 5 := by change d % 8 = (-3 : ℤ) % 8 at h3; omega
          omega

/-- The count $N_0(N)$ of positive integers `1 ≤ k ≤ N` for which `2 * k - 1` has a divisor
congruent to `3` or `5` modulo `8`. -/
def exceptionalCount (N : ℕ) : ℕ :=
  ((Finset.Icc 1 N).filter hasDivModThreeOrFive).card

/-- Definitional equality for `exceptionalCount`. -/
theorem exceptionalCount_def (N : ℕ) :
    exceptionalCount N = ((Finset.Icc 1 N).filter hasDivModThreeOrFive).card := by
  rfl

/-- Upper bound `exceptionalCount N ≤ N`. -/
theorem exceptionalCount_le (N : ℕ) : exceptionalCount N ≤ N := by
  rw [exceptionalCount_def]
  calc ((Finset.Icc 1 N).filter hasDivModThreeOrFive).card
      ≤ (Finset.Icc 1 N).card := Finset.card_filter_le _ _
    _ = N := by rw [Nat.card_Icc]; omega

/-- Witness: `k = 2` satisfies `hasDivModThreeOrFive` (`2 * 2 - 1 = 3`). -/
theorem hasDivModThreeOrFive_two : hasDivModThreeOrFive 2 := by
  decide

/-- Non-witness: `k = 1` does not satisfy `hasDivModThreeOrFive` (`2 * 1 - 1 = 1`). -/
theorem not_hasDivModThreeOrFive_one : ¬ hasDivModThreeOrFive 1 := by
  decide

/-- Non-witness: `k = 4` does not satisfy `hasDivModThreeOrFive` (`2 * 4 - 1 = 7`). -/
theorem not_hasDivModThreeOrFive_four : ¬ hasDivModThreeOrFive 4 := by
  decide

/-- Exact count at `N = 2`: `exceptionalCount 2 = 1`. -/
theorem exceptionalCount_two : exceptionalCount 2 = 1 := by
  decide

end ExceptionalSet

section PrimeReciprocalAndEulerProduct

/-- Finite set of primes `p ≤ P` satisfying `p ≡ ±3 (mod 8)`. -/
def primesModThreeOrFive (P : ℕ) : Finset ℕ :=
  (Finset.Icc 1 P).filter (fun p ↦ p.Prime ∧ (p % 8 = 3 ∨ p % 8 = 5))

/-- Definitional equality for `primesModThreeOrFive`. -/
theorem primesModThreeOrFive_def (P : ℕ) :
    primesModThreeOrFive P =
      (Finset.Icc 1 P).filter (fun p ↦ p.Prime ∧ (p % 8 = 3 ∨ p % 8 = 5)) := by
  rfl

/-- Membership characterization for `primesModThreeOrFive`. -/
@[simp, grind =]
theorem mem_primesModThreeOrFive_iff {P p : ℕ} :
    p ∈ primesModThreeOrFive P ↔ 1 ≤ p ∧ p ≤ P ∧ p.Prime ∧ (p % 8 = 3 ∨ p % 8 = 5) := by
  rw [primesModThreeOrFive_def, Finset.mem_filter, Finset.mem_Icc]
  tauto

/-- Monotonicity of `primesModThreeOrFive` in the cutoff `P`. -/
theorem primesModThreeOrFive_mono {P Q : ℕ} (hPQ : P ≤ Q) :
    primesModThreeOrFive P ⊆ primesModThreeOrFive Q := by
  intro p hp
  rw [mem_primesModThreeOrFive_iff] at hp ⊢
  exact ⟨hp.1, hp.2.1.trans hPQ, hp.2.2⟩

/-- Divergence of the reciprocal sum over primes `p ≡ ±3 (mod 8)`. -/
theorem sum_inv_primesModThreeOrFive_gt (M : ℝ) :
    ∃ P : ℕ,
      M < ∑ p ∈ (Finset.Icc 1 P).filter (fun p ↦ p.Prime ∧ (p % 8 = 3 ∨ p % 8 = 5)),
        (1 : ℝ) / p := by
  obtain ⟨C, hC, hmain⟩ := Nat.exists_abs_sum_inv_primesMod_gt_sub_le 1 zero_lt_one
  have hcop : IsCoprime (3 : ℤ) (8 : ℤ) := ⟨3, -1, by norm_num⟩
  have hphi : ((Nat.totient 8 : ℕ) : ℝ) = 4 := by
    have ht : Nat.totient 8 = 4 := by decide
    rw [ht]
    norm_num
  let K : ℝ := max 8 (4 * M + C * (1 + Real.log (8 : ℝ)) + 4)
  have hK8 : 8 ≤ K := le_max_left _ _
  have hK_bd : 4 * M + C * (1 + Real.log (8 : ℝ)) + 4 ≤ K := le_max_right _ _
  let x : ℝ := Real.exp (Real.exp K)
  have h_e_le_K : Real.exp 1 ≤ K := (Real.exp_one_lt_three.le).trans (by linarith)
  have h_K_le_expK : K ≤ Real.exp K := by
    have := Real.add_one_le_exp K
    linarith
  have hx_ge_ee : Real.exp (Real.exp 1) ≤ x :=
    Real.exp_le_exp.mpr (h_e_le_K.trans h_K_le_expK)
  have h8_le_logx : (8 : ℝ) ≤ (Real.log x) ^ (1 : ℝ) := by
    rw [Real.rpow_one, Real.log_exp]
    exact hK8.trans h_K_le_expK
  have hbound := hmain 8 (by decide) 3 hcop x hx_ge_ee h8_le_logx
  have hloglog : Real.log (Real.log x) = K := by
    simp only [x, Real.log_exp]
  rw [hloglog, hphi] at hbound
  have hlower :
      K / 4 - C * (1 + Real.log (8 : ℝ)) / 4 ≤
        ∑ p ∈ (Nat.primesMod 8 3 x).filter (fun p ↦ 8 < p), (1 / (p : ℝ)) := by
    linarith [(abs_le.mp hbound).1]
  have hM_lt : M < K / 4 - C * (1 + Real.log (8 : ℝ)) / 4 := by linarith
  refine ⟨⌊x⌋₊, hM_lt.trans_le (hlower.trans ?_)⟩
  rw [← primesModThreeOrFive_def]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ by positivity)
  intro p hp
  rw [Finset.mem_filter, Nat.mem_primesMod_iff_le_floor] at hp
  rcases hp with ⟨⟨hpr, hpx, hmod⟩, h8⟩
  rw [mem_primesModThreeOrFive_iff]
  refine ⟨hpr.one_le, hpx, hpr, Or.inl ?_⟩
  change ((p : ℤ) % 8) = (3 : ℤ) % 8 at hmod
  omega

/-- The reciprocal sum `∑_{p ≤ P, p ≡ ±3 [8]} 1 / p` tends to `+∞` as `P → ∞`. -/
theorem tendsto_sum_inv_primesModThreeOrFive :
    Filter.Tendsto
      (fun P : ℕ ↦ ∑ p ∈ primesModThreeOrFive P, (1 : ℝ) / p)
      Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro M
  obtain ⟨P, hP⟩ := sum_inv_primesModThreeOrFive_gt M
  rw [← primesModThreeOrFive_def] at hP
  refine ⟨P, fun Q hPQ ↦ hP.le.trans ?_⟩
  exact Finset.sum_le_sum_of_subset_of_nonneg (primesModThreeOrFive_mono hPQ)
    (fun _ _ _ ↦ by positivity)

/-- The truncated Euler product `∏_{p ≤ P, p ≡ ±3 [8]} (1 - 1 / p)` tends to `0`. -/
theorem tendsto_euler_prod_zero :
    Filter.Tendsto
      (fun P : ℕ ↦
        ∏ p ∈ (Finset.Icc 1 P).filter (fun p ↦ p.Prime ∧ (p % 8 = 3 ∨ p % 8 = 5)),
          (1 - (1 : ℝ) / p))
      Filter.atTop (nhds 0) := by
  have hexp :
      Filter.Tendsto
        (fun P : ℕ ↦ Real.exp (-(∑ p ∈ primesModThreeOrFive P, (1 : ℝ) / p)))
        Filter.atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp
      (Filter.tendsto_neg_atTop_atBot.comp tendsto_sum_inv_primesModThreeOrFive)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hexp (fun P ↦ ?_)
    (fun P ↦ ?_)
  · refine Finset.prod_nonneg fun p hp ↦ ?_
    rw [Finset.mem_filter] at hp
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.2.1.one_le
    have hdiv : (1 : ℝ) / p ≤ 1 := div_le_one_of_le₀ hp1 (by positivity)
    linarith
  · rw [← primesModThreeOrFive_def, ← Finset.sum_neg_distrib, Real.exp_sum]
    refine Finset.prod_le_prod₀ (fun p hp ↦ ?_) (fun p _ ↦ Real.one_sub_le_exp_neg _)
    rw [mem_primesModThreeOrFive_iff] at hp
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.1
    have hdiv : (1 : ℝ) / p ≤ 1 := div_le_one_of_le₀ hp1 (by positivity)
    linarith

/-- The Euler-product expression `1 - ∏_{p ≤ P, p ≡ ±3 [8]} (1 - 1 / p)` tends to `1`. -/
theorem tendsto_one_sub_euler_prod :
    Filter.Tendsto
      (fun P : ℕ ↦
        1 - ∏ p ∈ (Finset.Icc 1 P).filter (fun p ↦ p.Prime ∧ (p % 8 = 3 ∨ p % 8 = 5)),
          (1 - (1 : ℝ) / p))
      Filter.atTop (nhds 1) := by
  simpa using tendsto_const_nhds.sub tendsto_euler_prod_zero

end PrimeReciprocalAndEulerProduct

section SieveAndDensity

private lemma card_Icc_mod_eq_le {M : ℕ} (hM : 0 < M) (N : ℕ) (r : ZMod M) :
    ((Finset.Icc 1 N).filter (fun k : ℕ ↦ (k : ZMod M) = r)).card ≤ N / M + 1 := by
  have : NeZero M := ⟨hM.ne'⟩
  let A : Finset ℕ := (Finset.Icc 1 N).filter (fun k : ℕ ↦ (k : ZMod M) = r)
  have h_inj : Set.InjOn (fun k ↦ k / M) (A : Set ℕ) := by
    intro k₁ hk₁ k₂ hk₂ hdiv
    simp only [Finset.mem_coe, A, Finset.mem_filter] at hk₁ hk₂
    have hm₁ : k₁ % M = r.val := by rw [← hk₁.2, ZMod.val_natCast]
    have hm₂ : k₂ % M = r.val := by rw [← hk₂.2, ZMod.val_natCast]
    change k₁ / M = k₂ / M at hdiv
    calc k₁ = M * (k₁ / M) + k₁ % M := (Nat.div_add_mod k₁ M).symm
      _ = M * (k₂ / M) + k₂ % M := by rw [hdiv, hm₁, hm₂]
      _ = k₂ := Nat.div_add_mod k₂ M
  have h_maps : Set.MapsTo (fun k ↦ k / M) (A : Set ℕ) (Finset.range (N / M + 1) : Set ℕ) := by
    intro k hk
    simp only [Finset.mem_coe, A, Finset.mem_filter, Finset.mem_Icc] at hk
    simp only [Finset.mem_coe, Finset.mem_range]
    exact Nat.lt_succ_of_le (Nat.div_le_div_right hk.1.2)
  simpa [A] using Finset.card_le_card_of_injOn (fun k ↦ k / M) h_maps h_inj

private lemma card_Icc_filter_not_dvd_le_of_odd (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2) (N : ℕ) :
    ((Finset.Icc 1 N).filter (fun k ↦ ∀ p ∈ S, ¬ p ∣ 2 * k - 1)).card ≤
      (N / (∏ p ∈ S, p) + 1) * ∏ p ∈ S, (p - 1) := by
  rw [← Finset.prod_coe_sort S (fun p ↦ p), ← Finset.prod_coe_sort S (fun p ↦ p - 1)]
  let M : ℕ := ∏ i : S, i.1
  have hM_pos : 0 < M := Finset.prod_pos fun i _ ↦ (hS i.1 i.2).1.pos
  have : NeZero M := ⟨hM_pos.ne'⟩
  have hcop2 : Nat.Coprime 2 M := by
    refine Nat.Coprime.prod_right fun i _ ↦ ?_
    exact Nat.prime_two.coprime_iff_not_dvd.mpr fun h2 ↦
      (hS i.1 i.2).2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hS i.1 i.2).1).mp h2).symm
  obtain ⟨u, hu_eq⟩ := (ZMod.isUnit_iff_coprime 2 M).mpr hcop2
  have hpair : Pairwise (Function.onFun Nat.Coprime fun i : S ↦ i.1) := fun i j hij ↦
    (Nat.coprime_primes (hS i.1 i.2).1 (hS j.1 j.2).1).mpr (fun h ↦ hij (Subtype.ext h))
  let e : ZMod M ≃+* (∀ i : S, ZMod i.1) := ZMod.prodEquivPi (fun i : S ↦ i.1) hpair
  let g : ZMod M ≃ ZMod M :=
    { toFun := fun r ↦ (u : ZMod M) * r - 1
      invFun := fun s ↦ ((u⁻¹ : (ZMod M)ˣ) : ZMod M) * (s + 1)
      left_inv := fun r ↦ by
        dsimp only
        rw [sub_add_cancel, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
      right_inv := fun s ↦ by
        dsimp only
        rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul,
          add_sub_cancel_right] }
  let Φ : ZMod M ≃ (∀ i : S, ZMod i.1) := g.trans e.toEquiv
  have : ∀ i : S, NeZero i.1 := fun i ↦ ⟨(hS i.1 i.2).1.ne_zero⟩
  let goodPi : Finset (∀ i : S, ZMod i.1) :=
    Fintype.piFinset (fun i : S ↦ (Finset.univ : Finset (ZMod i.1)).erase 0)
  let goodRes : Finset (ZMod M) := goodPi.map Φ.symm.toEmbedding
  have hgoodRes_card : goodRes.card = ∏ i : S, (i.1 - 1) := by
    rw [Finset.card_map]
    simp only [goodPi, Fintype.card_piFinset]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, ZMod.card]
  let T : Finset ℕ := (Finset.Icc 1 N).filter (fun k ↦ ∀ p ∈ S, ¬ p ∣ 2 * k - 1)
  have hT_mem : ∀ k ∈ T, (k : ZMod M) ∈ goodRes := by
    intro k hk
    simp only [T, Finset.mem_filter, Finset.mem_Icc] at hk
    rw [Finset.mem_map_equiv]
    simp only [goodPi, Fintype.mem_piFinset, Finset.mem_erase, Finset.mem_univ, and_true, ne_eq]
    intro i
    have hk_eq : (g (k : ZMod M) : ZMod M) = ((2 * k - 1 : ℕ) : ZMod M) := by
      have h1k : 1 ≤ 2 * k := by omega
      change (u : ZMod M) * (k : ZMod M) - 1 = ((2 * k - 1 : ℕ) : ZMod M)
      rw [hu_eq, Nat.cast_sub h1k, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    have hPhi : Φ.symm.symm (k : ZMod M) i = ((2 * k - 1 : ℕ) : ZMod i.1) := by
      change e (g (k : ZMod M)) i = ((2 * k - 1 : ℕ) : ZMod i.1)
      rw [hk_eq, map_natCast]
      rfl
    rw [hPhi, ZMod.natCast_eq_zero_iff]
    exact hk.2 i.1 i.2
  have hfiber : T.card = ∑ r ∈ goodRes, (T.filter (fun k : ℕ ↦ (k : ZMod M) = r)).card :=
    Finset.card_eq_sum_card_fiberwise hT_mem
  calc T.card
      = ∑ r ∈ goodRes, (T.filter (fun k : ℕ ↦ (k : ZMod M) = r)).card := hfiber
    _ ≤ ∑ r ∈ goodRes, ((Finset.Icc 1 N).filter (fun k : ℕ ↦ (k : ZMod M) = r)).card := by
        refine Finset.sum_le_sum fun r _ ↦ Finset.card_le_card fun k hk ↦ ?_
        simp only [T, Finset.mem_filter] at hk ⊢
        exact ⟨hk.1.1, hk.2⟩
    _ ≤ ∑ _r ∈ goodRes, (N / M + 1) :=
        Finset.sum_le_sum fun r _ ↦ card_Icc_mod_eq_le hM_pos N r
    _ = (N / M + 1) * ∏ i : S, (i.1 - 1) := by
        rw [Finset.sum_const, smul_eq_mul, hgoodRes_card, mul_comm]

/-- Finite sieve upper bound: for any finite set `S` of primes `p ≡ ±3 (mod 8)`, the number of
integers `1 ≤ k ≤ N` such that no prime in `S` divides `2 * k - 1` is at most
`(N / ∏ p ∈ S, p + 1) * ∏ p ∈ S, (p - 1)`. -/
theorem card_Icc_filter_not_dvd_le (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ (p % 8 = 3 ∨ p % 8 = 5)) (N : ℕ) :
    ((Finset.Icc 1 N).filter (fun k ↦ ∀ p ∈ S, ¬ p ∣ 2 * k - 1)).card ≤
      (N / (∏ p ∈ S, p) + 1) * ∏ p ∈ S, (p - 1) :=
  card_Icc_filter_not_dvd_le_of_odd S (fun p hp ↦ ⟨(hS p hp).1, by have := (hS p hp).2; omega⟩) N

/-- Sieve upper bound on the complement count `N - exceptionalCount N`. -/
theorem sub_exceptionalCount_le (P N : ℕ) :
    N - exceptionalCount N ≤
      (N / (∏ p ∈ primesModThreeOrFive P, p) + 1) * ∏ p ∈ primesModThreeOrFive P, (p - 1) := by
  have hsum :
      ((Finset.Icc 1 N).filter hasDivModThreeOrFive).card +
        ((Finset.Icc 1 N).filter (fun k ↦ ¬ hasDivModThreeOrFive k)).card = N := by
    rw [Finset.card_filter_add_card_filter_not, Nat.card_Icc]
    omega
  have hsub_eq :
      N - exceptionalCount N =
        ((Finset.Icc 1 N).filter (fun k ↦ ¬ hasDivModThreeOrFive k)).card := by
    rw [exceptionalCount_def]
    omega
  rw [hsub_eq]
  have hle_sieve :
      ((Finset.Icc 1 N).filter (fun k ↦ ¬ hasDivModThreeOrFive k)).card ≤
        ((Finset.Icc 1 N).filter
          (fun k ↦ ∀ p ∈ primesModThreeOrFive P, ¬ p ∣ 2 * k - 1)).card := by
    refine Finset.card_le_card fun k hk ↦ ?_
    rw [Finset.mem_filter] at hk ⊢
    refine ⟨hk.1, fun p hp hdiv ↦ hk.2 ?_⟩
    rw [mem_primesModThreeOrFive_iff] at hp
    exact hasDivModThreeOrFive_iff.mpr ⟨p, hdiv, hp.2.2.2⟩
  refine hle_sieve.trans (card_Icc_filter_not_dvd_le (primesModThreeOrFive P) (fun p hp ↦ ?_) N)
  rw [mem_primesModThreeOrFive_iff] at hp
  exact hp.2.2

private lemma prod_sub_one_div_prod_eq (S : Finset ℕ) (hS : ∀ p ∈ S, 1 ≤ p) :
    ((∏ p ∈ S, (p - 1) : ℕ) : ℝ) / ((∏ p ∈ S, p : ℕ) : ℝ) =
      ∏ p ∈ S, (1 - (1 : ℝ) / p) := by
  push_cast
  rw [← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have hp1 : 1 ≤ p := hS p hp
  have hpr : (0 : ℝ) < p := by exact_mod_cast hp1
  rw [Nat.cast_sub hp1, Nat.cast_one, sub_div, div_self hpr.ne']

/-- Asymptotic density: `exceptionalCount N / N → 1` as `N → ∞`. -/
theorem tendsto_exceptionalCount_div_one :
    Filter.Tendsto (fun N : ℕ ↦ (exceptionalCount N : ℝ) / (N : ℝ)) Filter.atTop (nhds 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hprod0 :
      Filter.Tendsto (fun P : ℕ ↦ ∏ p ∈ primesModThreeOrFive P, (1 - (1 : ℝ) / p))
        Filter.atTop (nhds 0) := by
    simpa only [primesModThreeOrFive_def] using tendsto_euler_prod_zero
  rw [Metric.tendsto_atTop] at hprod0
  obtain ⟨P, hP⟩ := hprod0 (ε / 2) (half_pos hε)
  have hP_lt : ∏ p ∈ primesModThreeOrFive P, (1 - (1 : ℝ) / p) < ε / 2 := by
    have hspec := hP P le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg] at hspec
    · exact hspec
    · refine Finset.prod_nonneg fun p hp ↦ ?_
      rw [mem_primesModThreeOrFive_iff] at hp
      have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.1
      have hdiv : (1 : ℝ) / p ≤ 1 := div_le_one_of_le₀ hp1 (by positivity)
      linarith
  let S := primesModThreeOrFive P
  let M : ℕ := ∏ p ∈ S, p
  let C : ℝ := ((∏ p ∈ S, (p - 1) : ℕ) : ℝ)
  have hS1 : ∀ p ∈ S, 1 ≤ p := fun p hp ↦ (mem_primesModThreeOrFive_iff.mp hp).1
  have hM_pos : (0 : ℝ) < M := by
    exact_mod_cast Finset.prod_pos fun p hp ↦ (hS1 p hp)
  have hC_nn : 0 ≤ C := by positivity
  let N₀ : ℕ := ⌊2 * C / ε⌋₊ + 1
  refine ⟨N₀, fun N hN ↦ ?_⟩
  have hN_pos : 0 < N := lt_of_lt_of_le (Nat.succ_pos _) hN
  have hNr_pos : (0 : ℝ) < N := by exact_mod_cast hN_pos
  have h_le1 : (exceptionalCount N : ℝ) / (N : ℝ) ≤ 1 := by
    rw [div_le_one hNr_pos]
    exact_mod_cast exceptionalCount_le N
  have h_diff_eq :
      1 - (exceptionalCount N : ℝ) / (N : ℝ) = ((N - exceptionalCount N : ℕ) : ℝ) / (N : ℝ) := by
    rw [Nat.cast_sub (exceptionalCount_le N), sub_div, div_self hNr_pos.ne']
  have h_sieve_real :
      ((N - exceptionalCount N : ℕ) : ℝ) ≤ ((N : ℝ) / (M : ℝ) + 1) * C := by
    have h1_nat : N - exceptionalCount N ≤ (N / M + 1) * ∏ p ∈ S, (p - 1) :=
      sub_exceptionalCount_le P N
    have h1 : ((N - exceptionalCount N : ℕ) : ℝ) ≤ ((N / M + 1 : ℕ) : ℝ) * C := by
      simpa only [C, Nat.cast_mul] using (Nat.cast_le (α := ℝ)).mpr h1_nat
    have hdiv : ((N / M : ℕ) : ℝ) ≤ (N : ℝ) / (M : ℝ) := by
      rw [le_div_iff₀ hM_pos]
      exact_mod_cast Nat.div_mul_le_self N M
    push_cast at h1
    nlinarith
  have h_ratio_bd :
      1 - (exceptionalCount N : ℝ) / (N : ℝ) ≤
        ∏ p ∈ S, (1 - (1 : ℝ) / p) + C / (N : ℝ) := by
    rw [h_diff_eq, div_le_iff₀ hNr_pos]
    calc ((N - exceptionalCount N : ℕ) : ℝ)
        ≤ ((N : ℝ) / (M : ℝ) + 1) * C := h_sieve_real
      _ = (C / (M : ℝ)) * (N : ℝ) + C := by ring
      _ = (∏ p ∈ S, (1 - (1 : ℝ) / p)) * (N : ℝ) + C := by
          rw [prod_sub_one_div_prod_eq S hS1]
      _ = (∏ p ∈ S, (1 - (1 : ℝ) / p) + C / (N : ℝ)) * (N : ℝ) := by
          rw [add_mul, div_mul_cancel₀ C hNr_pos.ne']
  have hC_N_lt : C / (N : ℝ) < ε / 2 := by
    have hN0_lt : 2 * C / ε < (N₀ : ℝ) := by
      dsimp [N₀]
      push_cast
      exact Nat.lt_floor_add_one _
    have hN_gt : 2 * C / ε < (N : ℝ) := lt_of_lt_of_le hN0_lt (by exact_mod_cast hN)
    rw [div_lt_iff₀ hNr_pos]
    have h2C : 2 * C < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN_gt
    linarith
  have h_one_sub_lt : 1 - (exceptionalCount N : ℝ) / (N : ℝ) < ε := by
    linarith
  rw [Real.dist_eq, abs_sub_lt_iff]
  exact ⟨by linarith, by linarith⟩

/-- Both `exceptionalCount N / N` and the truncated Euler-product complement
`1 - ∏_{p ≤ P, p ≡ ±3 [8]} (1 - 1 / p)` converge to `1`. -/
theorem exceptionalCount_ratio_tendsto_euler :
    Filter.Tendsto (fun N : ℕ ↦ (exceptionalCount N : ℝ) / (N : ℝ)) Filter.atTop (nhds 1) ∧
      Filter.Tendsto
        (fun P : ℕ ↦
          1 - ∏ p ∈ (Finset.Icc 1 P).filter (fun p ↦ p.Prime ∧ (p % 8 = 3 ∨ p % 8 = 5)),
            (1 - (1 : ℝ) / p))
        Filter.atTop (nhds 1) :=
  ⟨tendsto_exceptionalCount_div_one, tendsto_one_sub_euler_prod⟩

/-- The asymptotic density `lim N₀(N) / N` equals the Euler-product limit
`lim (1 - ∏_{p ≤ P, p ≡ ±3 [8]} (1 - 1 / p))`. -/
theorem exceptionalCount_limUnder_eq_euler :
    Filter.limUnder Filter.atTop (fun N : ℕ ↦ (exceptionalCount N : ℝ) / (N : ℝ)) =
      Filter.limUnder Filter.atTop
        (fun P : ℕ ↦
          1 - ∏ p ∈ (Finset.Icc 1 P).filter (fun p ↦ p.Prime ∧ (p % 8 = 3 ∨ p % 8 = 5)),
            (1 - (1 : ℝ) / p)) := by
  rw [tendsto_exceptionalCount_div_one.limUnder_eq, tendsto_one_sub_euler_prod.limUnder_eq]

/-- The difference between `exceptionalCount N / N` and `1 - ∏_{p ≤ N, p ≡ ±3 [8]} (1 - 1 / p)`
tends to `0` as `N → ∞`. -/
theorem tendsto_exceptionalCount_div_sub_euler :
    Filter.Tendsto
      (fun N : ℕ ↦
        (exceptionalCount N : ℝ) / (N : ℝ) -
          (1 - ∏ p ∈ (Finset.Icc 1 N).filter (fun p ↦ p.Prime ∧ (p % 8 = 3 ∨ p % 8 = 5)),
            (1 - (1 : ℝ) / p)))
      Filter.atTop (nhds 0) := by
  simpa using tendsto_exceptionalCount_div_one.sub tendsto_one_sub_euler_prod

end SieveAndDensity

end Papers.arxiv_2301_05431
