module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Herbert Batte, Florian Luca, "On the
   Largest Prime factor of the k-generalized Lucas numbers", arXiv:2311.13047,
   https://arxiv.org/abs/2311.13047. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Prime.Nth
public import Papers.arxiv_2311_13047.Defs

import PaperLib.NumberTheory.DiophantineApproximation.MatveevLaurent
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
import Papers.arxiv_2311_13047.BinetError
import Papers.arxiv_2311_13047.HeightsAndAnalytic
import Papers.arxiv_2311_13047.Irreducibility
import TauCeti.NumberTheory.NumberField.Minpoly

/-!
# Linear Forms in Logarithms Upper Bound on $n$

This module formalizes the Matveev upper bound `\eqref{eq3.5}` and `\label{lem3.1}` on $n$ in
terms of $s$ and $k$ for $s \ge 2$ (Section 3.1 of Batte and Luca, `arXiv:2311.13047v1`), together
with the prime-factorization bridge to consecutive primes.

## Main declarations

- `Papers.arxiv_2311_13047.genLucasNat_ge_four`: $L_n^{(k)} \ge 4$ for $k \ge 2$ and
  $n \ge k + 1$.
- `Papers.arxiv_2311_13047.binet_mulLinearFormSubOne_ne_zero`: nonvanishing of the linear form
  exponent product $L_n^{(k)} ((2\alpha(k) - 1) f_k(\alpha(k)) \alpha(k)^{n-1})^{-1} - 1 \ne 0$
  for all $k \ge 2$ and $n \ge k + 1$.
- `Papers.arxiv_2311_13047.prime_factorization_eq_prod_nth_prime`: equivalence between
  $P(m) \le p_s$ and $m = \prod_{i=1}^s p_i^{\beta_i}$.
- `Papers.arxiv_2311_13047.add_one_lt_matveev_bound_of_prime_prod`: explicit Matveev bound
  `\eqref{eq3.5}` on $n + 1$ for $s \ge 2$.
- `Papers.arxiv_2311_13047.lemma3_1_of_two_le`: Lemma `\label{lem3.1}` for $s \ge 2$.

## Source correspondence

- Section 3.1, `\eqref{eq3.2}`, `\eqref{eq3.3}`, `\eqref{eq3.4}`, `\eqref{eq3.5}`, `\label{lem3.1}`:
  `binet_mulLinearFormSubOne_ne_zero`, `add_one_lt_matveev_bound_of_prime_prod`,
  `lemma3_1_of_two_le`.

## Formalization notes

- At `main.tex:323`, the paper cites an invalid bound $h(2\alpha(k) - 1) < 3 / k$ (false at $k = 4$,
  see `three_div_four_lt_absLogHeight₁_two_mul_dominantRoot_sub_one`). Applying Matveev's theorem
  with $t = s + 2$ to the combined coefficient $(2\alpha(k) - 1) f_k(\alpha(k))$ via
  `mul_absLogHeight₁_two_mul_sub_one_mul_binetCoeff_lt` yields a smaller prefactor
  ($2 \cdot 10^{10} < 1.21 \cdot 10^{13}$) and establishes `\eqref{eq3.5}` and `\label{lem3.1}`
  intact.
-/

public section

open Polynomial Finset IntermediateField NumberField Height

namespace Papers.arxiv_2311_13047

/-! ### 1. Lower Bound $L_n^{(k)} \ge 4$ and Nonvanishing of $\Lambda$ -/

/-- For all $k \ge 2$ and $n \ge k + 1$, the $k$-generalized Lucas number satisfies
$L_n^{(k)} \ge 4$. -/
theorem genLucasNat_ge_four {k n : ℕ} (hk : 2 ≤ k) (hn : k + 1 ≤ n) :
    4 ≤ genLucasNat k n := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [genLucasNat_succ_self hk]
    have hpow : 2 ≤ 2 ^ (k - 1) := by
      simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ k - 1)
    omega
  | succ m hm ih =>
    have hrec := genLucasNat_eq_sum_of_le (by omega : 1 ≤ k) (by omega : k + 1 ≤ m + 1)
    have h0 : 0 ∈ range k := mem_range.mpr (by omega)
    have hsub := Finset.single_le_sum (f := fun j ↦ genLucasNat k (m + 1 - 1 - j))
      (fun _ _ ↦ Nat.zero_le _) h0
    simp only [Nat.add_sub_cancel] at hrec
    simp only [Nat.add_sub_cancel, Nat.sub_zero] at hsub
    omega

/-- For all $k \ge 2$ and $n \ge k + 1$, the dominant-root Binet main term does not equal
$L_n^{(k)}$, so the multiplicative linear form $\Lambda$ is nonzero. -/
theorem binet_mulLinearFormSubOne_ne_zero {k n : ℕ} (hk : 2 ≤ k) (hn : k + 1 ≤ n) :
    (genLucasNat k n : ℝ) *
      ((2 * dominantRoot k - 1) * binetCoeff k (dominantRoot k))⁻¹ *
        dominantRoot k ^ (-((n - 1 : ℕ) : ℤ)) - 1 ≠ 0 := by
  classical
  have ha_pos := dominantRoot_pos hk
  have hc_pos := binetCoeff_pos hk
  have h2a_pos : 0 < 2 * dominantRoot k - 1 := by linarith [one_lt_dominantRoot hk]
  have hden_ne : (2 * dominantRoot k - 1) * binetCoeff k (dominantRoot k) *
      dominantRoot k ^ (n - 1) ≠ 0 := by positivity
  intro hzero
  have heqR : (genLucasNat k n : ℝ) =
      (2 * dominantRoot k - 1) * binetCoeff k (dominantRoot k) * dominantRoot k ^ (n - 1) := by
    have h1 : (genLucasNat k n : ℝ) *
        ((2 * dominantRoot k - 1) * binetCoeff k (dominantRoot k))⁻¹ *
          dominantRoot k ^ (-((n - 1 : ℕ) : ℤ)) = 1 := sub_eq_zero.mp hzero
    rw [zpow_neg, zpow_natCast] at h1
    have h2 : (genLucasNat k n : ℝ) /
        ((2 * dominantRoot k - 1) * binetCoeff k (dominantRoot k) *
          dominantRoot k ^ (n - 1)) = 1 := by
      calc (genLucasNat k n : ℝ) /
            ((2 * dominantRoot k - 1) * binetCoeff k (dominantRoot k) *
              dominantRoot k ^ (n - 1))
          = (genLucasNat k n : ℝ) *
              ((2 * dominantRoot k - 1) * binetCoeff k (dominantRoot k))⁻¹ *
                (dominantRoot k ^ (n - 1))⁻¹ := by rw [div_eq_mul_inv, mul_inv]; ring
        _ = 1 := h1
    exact (div_eq_one_iff_eq hden_ne).mp h2
  let K := ℚ⟮dominantRoot k⟯
  have : FiniteDimensional ℚ K := adjoin.finiteDimensional (isIntegral_dominantRoot hk).tower_top
  have : NumberField K := {}
  let a : K := AdjoinSimple.gen ℚ (dominantRoot k)
  let rhs : K := (2 * a - 1) * binetCoeff k a * a ^ (n - 1)
  have hdenK : 2 + ((k : K) + 1) * (a - 2) ≠ 0 := by
    intro h0
    have h0R := congrArg (algebraMap K ℝ) h0
    simp only [map_add, map_mul, map_sub, map_one, map_ofNat, map_natCast, map_zero, a] at h0R
    exact (two_add_mul_dominantRoot_sub_two_pos hk).ne' h0R
  have heqK : (genLucasNat k n : K) = rhs := (algebraMap K ℝ).injective <| by
    simp only [map_natCast, rhs, binetCoeff_def, map_mul, map_sub, map_div₀, map_add, map_one,
      map_ofNat, map_pow, a]
    simpa [binetCoeff_def] using heqR
  have hcard_erase : (((charPoly k).aroots ℂ).toFinset.erase (dominantRoot k : ℂ)).card =
      k - 1 := by
    have hsep : ((charPoly k).map (Int.castRingHom ℚ)).Separable :=
      (irreducible_charPoly_rat hk).separable
    have hmap : ((charPoly k).map (Int.castRingHom ℚ)).map (algebraMap ℚ ℂ) =
        (charPoly k).map (Int.castRingHom ℂ) := by
      rw [Polynomial.map_map, Subsingleton.elim
        ((algebraMap ℚ ℂ).comp (Int.castRingHom ℚ)) (Int.castRingHom ℂ)]
    have hnd : ((charPoly k).aroots ℂ).Nodup := by
      rw [aroots_def, algebraMap_int_eq, ← hmap]; exact nodup_roots hsep.map
    have hcard : ((charPoly k).aroots ℂ).toFinset.card = k := by
      rw [Multiset.toFinset_card_of_nodup hnd, aroots_def, algebraMap_int_eq,
        ← (IsAlgClosed.splits ((charPoly k).map (Int.castRingHom ℂ))).natDegree_eq_card_roots,
        natDegree_map_eq_of_injective (RingHom.injective_int _), natDegree_charPoly]
    have ha_mem : (dominantRoot k : ℂ) ∈ ((charPoly k).aroots ℂ).toFinset := by
      rw [Multiset.mem_toFinset, mem_aroots]
      refine ⟨charPoly_ne_zero k, ?_⟩
      simpa using (aeval_algebraMap_apply ℂ (dominantRoot k) (charPoly k)).trans
        (by simp [aeval_dominantRoot hk])
    rw [Finset.card_erase_of_mem ha_mem, hcard]
  have hne_erase : (((charPoly k).aroots ℂ).toFinset.erase (dominantRoot k : ℂ)).Nonempty := by
    rw [← Finset.card_pos, hcard_erase]; omega
  obtain ⟨z, hz_erase⟩ := hne_erase
  obtain ⟨hz_ne, hz_mem⟩ := Finset.mem_erase.mp hz_erase
  rw [Multiset.mem_toFinset] at hz_mem
  have hz_min : z ∈ ((minpoly ℚ (AdjoinSimple.gen ℚ (dominantRoot k))).map
      (algebraMap ℚ ℂ)).roots := by
    have hmin_gen : minpoly ℚ a = (charPoly k).map (Int.castRingHom ℚ) := by
      rw [← minpoly.algHom_eq (IntermediateField.val K) (IntermediateField.val K).injective a,
        IntermediateField.coe_val, AdjoinSimple.coe_gen, minpoly_rat_dominantRoot hk]
    have hmap : (minpoly ℚ a).map (algebraMap ℚ ℂ) = (charPoly k).map (Int.castRingHom ℂ) := by
      rw [hmin_gen, Polynomial.map_map, Subsingleton.elim
        ((algebraMap ℚ ℂ).comp (Int.castRingHom ℚ)) (Int.castRingHom ℂ)]
    rwa [hmap, ← algebraMap_int_eq, ← aroots_def]
  obtain ⟨φ, rfl⟩ := (NumberField.mem_roots_map_minpoly_iff a z).mp hz_min
  have hz_eval : ((charPoly k).map (Int.castRingHom ℂ)).eval (φ a) = 0 := by
    rw [mem_aroots] at hz_mem
    simpa [aeval_def, eval₂_eq_eval_map] using hz_mem.2
  have hz_lt1 : ‖φ a‖ < 1 := norm_lt_one_of_root_charPoly hk hz_eval hz_ne
  have hfc_lt1 : ‖binetCoeff k (φ a)‖ < 1 :=
    norm_binetCoeff_lt_one_of_root_charPoly hk hz_eval hz_ne
  have h2z_lt3 : ‖2 * φ a - 1‖ < 3 := by
    calc ‖2 * φ a - 1‖ ≤ ‖2 * φ a‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 * ‖φ a‖ + 1 := by rw [norm_mul, Complex.norm_ofNat, norm_one]
      _ < 2 * 1 + 1 := by linarith
      _ = 3 := by norm_num
  have hpow_le1 : ‖(φ a) ^ (n - 1)‖ ≤ 1 := by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hz_lt1.le
  have hnorm_rhs : ‖φ rhs‖ < 3 := by
    have hφrhs : φ rhs = (2 * φ a - 1) * binetCoeff k (φ a) * (φ a) ^ (n - 1) := by
      simp only [rhs, binetCoeff_def, map_mul, map_sub, map_div₀, map_add, map_one, map_ofNat,
        map_natCast, map_pow]
    rw [hφrhs, norm_mul, norm_mul]
    calc ‖2 * φ a - 1‖ * ‖binetCoeff k (φ a)‖ * ‖(φ a) ^ (n - 1)‖
        ≤ ‖2 * φ a - 1‖ * ‖binetCoeff k (φ a)‖ * 1 :=
          mul_le_mul_of_nonneg_left hpow_le1 (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = ‖2 * φ a - 1‖ * ‖binetCoeff k (φ a)‖ := mul_one _
      _ < 3 * 1 := mul_lt_mul'' h2z_lt3 hfc_lt1 (norm_nonneg _) (norm_nonneg _)
      _ = 3 := mul_one _
  have hnorm_lhs : (4 : ℝ) ≤ ‖φ (genLucasNat k n : K)‖ := by
    rw [map_natCast, Complex.norm_natCast]
    exact_mod_cast genLucasNat_ge_four hk hn
  have hcon : φ (genLucasNat k n : K) = φ rhs := congrArg φ heqK
  rw [hcon] at hnorm_lhs
  linarith

/-! ### 2. Prime Factorization Bridge and Section 3.1 Matveev Bound -/

/-- For a positive natural number `m ≠ 0` and `1 ≤ s`, having `P(m) ≤ p_s` (where
$p_i = \mathrm{nth}\,\mathrm{Prime}\,(i - 1)$) is equivalent to admitting a factorization
$m = \prod_{i=1}^s p_i^{\beta_i}$ over `Fin s → ℕ`. -/
theorem prime_factorization_eq_prod_nth_prime {m s : ℕ} (hm : m ≠ 0) (hs : 1 ≤ s) :
    largestPrimeFactorNat m ≤ Nat.nth Nat.Prime (s - 1) ↔
      ∃ β : Fin s → ℕ, m = ∏ i : Fin s, Nat.nth Nat.Prime i.1 ^ β i := by
  constructor
  · intro hle
    refine ⟨fun i ↦ m.factorization (Nat.nth Nat.Prime i.1), ?_⟩
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hm]
    rw [Finsupp.prod]
    let f : Fin s → ℕ := fun i ↦ Nat.nth Nat.Prime i.1
    have hf_inj : Function.Injective f := by
      intro i j hij
      exact Fin.ext ((Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective hij)
    rw [← Finset.prod_image (f := fun p ↦ p ^ m.factorization p)
      (fun a _ b _ hab ↦ hf_inj hab)]
    refine Finset.prod_subset (fun p hp ↦ ?_) (fun p hp hp_not ↦ ?_)
    · rw [Nat.support_factorization] at hp
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hp_le : p ≤ Nat.nth Nat.Prime (s - 1) :=
        (primeFactors_subset_Iic_largestPrimeFactorNat m p hp).trans hle
      have hcnt_le : Nat.count Nat.Prime p ≤ Nat.count Nat.Prime (Nat.nth Nat.Prime (s - 1)) :=
        Nat.count_monotone Nat.Prime hp_le
      rw [Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime] at hcnt_le
      refine Finset.mem_image.mpr ⟨⟨Nat.count Nat.Prime p, by omega⟩, Finset.mem_univ _, ?_⟩
      exact Nat.nth_count hp_prime
    · rw [Nat.support_factorization] at hp_not
      have h0 : m.factorization p = 0 :=
        Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
      rw [h0, pow_zero]
  · rintro ⟨β, hprod⟩
    rw [largestPrimeFactorNat_le_iff hm (Nat.Prime.one_le
      (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (s - 1)))]
    intro p hp hd
    rw [hprod] at hd
    obtain ⟨i, _, hpi⟩ := Prime.exists_mem_finset_dvd hp.prime hd
    have hpi' : p = Nat.nth Nat.Prime i.1 :=
      (Nat.prime_dvd_prime_iff_eq hp
        (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i.1)).mp
          (hp.dvd_of_dvd_pow hpi)
    rw [hpi']
    exact (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (by omega : i.1 ≤ s - 1)

private lemma mul_absLogHeight₁_combined_le {k : ℕ} (hk : 2 ≤ k) :
    (k : ℝ) * NumberField.absLogHeight₁ ((2 * dominantRoot k - 1) * binetCoeff k (dominantRoot k)) <
      4 * (k : ℝ) * Real.log k := by
  have h1 := mul_absLogHeight₁_two_mul_sub_one_mul_binetCoeff_lt hk
  rcases eq_or_lt_of_le hk with rfl | hk3
  · norm_num at h1 ⊢
    have hlog : Real.log 6 + Real.log 42 < 4 * (2 : ℝ) * Real.log 2 := by
      rw [← Real.log_mul (by norm_num) (by norm_num),
        show 4 * (2 : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ (8 : ℕ)) by
          rw [Real.log_pow]; norm_num]
      exact Real.log_lt_log (by norm_num) (by norm_num)
    linarith
  · have hk3R : (3 : ℝ) ≤ k := by exact_mod_cast hk3
    have hk2 : (9 : ℝ) ≤ (k : ℝ) ^ (2 : ℕ) := by nlinarith
    have hk4 : (81 : ℝ) ≤ (k : ℝ) ^ (4 : ℕ) := by
      calc (81 : ℝ) = 9 ^ 2 := by norm_num
        _ ≤ ((k : ℝ) ^ (2 : ℕ)) ^ 2 := pow_le_pow_left₀ (by norm_num) hk2 2
        _ = (k : ℝ) ^ (4 : ℕ) := by ring
    have h6 : Real.log 6 ≤ Real.log ((k : ℝ) ^ (4 : ℕ)) :=
      Real.log_le_log (by norm_num) (by linarith)
    have h18k : 18 * (k : ℝ) + 6 ≤ (k : ℝ) ^ (4 : ℕ) := by
      have hk3' : 0 ≤ (k : ℝ) - 3 := by linarith
      nlinarith [sq_nonneg ((k : ℝ) - 3)]
    have h18 : Real.log (18 * (k : ℝ) + 6) ≤ Real.log ((k : ℝ) ^ (4 : ℕ)) :=
      Real.log_le_log (by positivity) h18k
    have hmul : ((k : ℝ) - 1) * Real.log (18 * (k : ℝ) + 6) ≤
        ((k : ℝ) - 1) * Real.log ((k : ℝ) ^ (4 : ℕ)) :=
      mul_le_mul_of_nonneg_left h18 (by linarith)
    have hpow4 : Real.log ((k : ℝ) ^ (4 : ℕ)) = 4 * Real.log k := by
      rw [Real.log_pow]; norm_num
    rw [hpow4] at h6 hmul
    linarith

private lemma dominantRoot_gt_three_halves {k : ℕ} (hk : 2 ≤ k) :
    (3 : ℝ) / 2 < dominantRoot k := by
  have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ k := by
    exact_mod_cast (show 2 ^ 2 ≤ 2 ^ k from Nat.pow_le_pow_right (by decide) hk)
  have hpow : (2 : ℝ)⁻¹ ^ k ≤ 1 / 4 := by
    rw [inv_pow, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) h4
  linarith [two_mul_one_sub_lt_dominantRoot hk]

private lemma log_combined_coeff_lt_one {k : ℕ} (hk : 2 ≤ k) :
    |Real.log ((2 * dominantRoot k - 1) * binetCoeff k (dominantRoot k))| < 1 := by
  have h2a_gt : 2 < 2 * dominantRoot k - 1 := by linarith [dominantRoot_gt_three_halves hk]
  have h2a_lt : 2 * dominantRoot k - 1 < 3 := by linarith [dominantRoot_lt_two hk]
  have hf_gt : (1 : ℝ) / 2 < binetCoeff k (dominantRoot k) := (binetCoeff_bounds hk).1
  have hf_lt : binetCoeff k (dominantRoot k) < 3 / 4 := (binetCoeff_bounds hk).2
  have hprod_gt1 : 1 < (2 * dominantRoot k - 1) * binetCoeff k (dominantRoot k) := by nlinarith
  have hprod_lt3 : (2 * dominantRoot k - 1) * binetCoeff k (dominantRoot k) < 9 / 4 := by nlinarith
  rw [abs_of_pos (Real.log_pos hprod_gt1)]
  have hlog_le := Real.log_le_sub_one_of_pos (by positivity :
    (0 : ℝ) < (2 * dominantRoot k - 1) * binetCoeff k (dominantRoot k) / 2)
  rw [Real.log_div (by positivity) two_ne_zero] at hlog_le
  have h94 : (2 * dominantRoot k - 1) * binetCoeff k (dominantRoot k) / 2 < 9 / 8 := by linarith
  linarith [Real.log_two_lt_d9]

private lemma binet_abs_sub_one_lt_six {k n : ℕ} (hk : 2 ≤ k) (hn : k + 1 ≤ n) :
    |(genLucasNat k n : ℝ) *
      ((2 * dominantRoot k - 1) * binetCoeff k (dominantRoot k))⁻¹ *
        dominantRoot k ^ (-((n - 1 : ℕ) : ℤ)) - 1| ≤
      6 * dominantRoot k ^ (-((n - 1 : ℕ) : ℝ)) := by
  have ha_pos := dominantRoot_pos hk
  have hc_pos := binetCoeff_pos hk
  have h2a_gt2 : 2 < 2 * dominantRoot k - 1 := by linarith [dominantRoot_gt_three_halves hk]
  have hf_gt : (1 : ℝ) / 2 < binetCoeff k (dominantRoot k) := (binetCoeff_bounds hk).1
  have hden_gt1 : 1 < (2 * dominantRoot k - 1) * binetCoeff k (dominantRoot k) := by nlinarith
  have hden_pos : 0 < (2 * dominantRoot k - 1) * binetCoeff k (dominantRoot k) *
      dominantRoot k ^ (n - 1) := by positivity
  have herr := abs_genLucas_sub_binet_lt hk (by omega : (2 : ℤ) - k ≤ (n : ℤ))
  have hcast : (genLucas k (n : ℤ) : ℝ) = (genLucasNat k n : ℝ) := by rw [genLucas_natCast]; rfl
  have hzpow : dominantRoot k ^ ((n : ℤ) - 1) = dominantRoot k ^ (n - 1) := by
    rw [show ((n : ℤ) - 1) = ((n - 1 : ℕ) : ℤ) by omega, zpow_natCast]
  rw [hcast, hzpow] at herr
  have hid : (genLucasNat k n : ℝ) *
      ((2 * dominantRoot k - 1) * binetCoeff k (dominantRoot k))⁻¹ *
        dominantRoot k ^ (-((n - 1 : ℕ) : ℤ)) - 1 =
      ((genLucasNat k n : ℝ) -
        binetCoeff k (dominantRoot k) * (2 * dominantRoot k - 1) *
          dominantRoot k ^ (n - 1)) /
        ((2 * dominantRoot k - 1) * binetCoeff k (dominantRoot k) *
          dominantRoot k ^ (n - 1)) := by
    rw [zpow_neg, zpow_natCast]; field_simp [hden_pos.ne']
  rw [hid, abs_div, abs_of_pos hden_pos]
  have hrpow_eq : dominantRoot k ^ (-((n - 1 : ℕ) : ℝ)) = (dominantRoot k ^ (n - 1))⁻¹ := by
    rw [Real.rpow_neg ha_pos.le, Real.rpow_natCast]
  rw [hrpow_eq, div_le_iff₀ hden_pos]
  have hlt :
      |(genLucasNat k n : ℝ) -
        binetCoeff k (dominantRoot k) * (2 * dominantRoot k - 1) * dominantRoot k ^ (n - 1)| <
      6 * (dominantRoot k ^ (n - 1))⁻¹ *
        ((2 * dominantRoot k - 1) * binetCoeff k (dominantRoot k) *
          dominantRoot k ^ (n - 1)) := by
    calc |(genLucasNat k n : ℝ) -
          binetCoeff k (dominantRoot k) * (2 * dominantRoot k - 1) * dominantRoot k ^ (n - 1)|
        < 3 / 2 := herr
      _ ≤ 6 * 1 := by norm_num
      _ ≤ 6 * ((2 * dominantRoot k - 1) * binetCoeff k (dominantRoot k)) :=
          mul_le_mul_of_nonneg_left hden_gt1.le (by norm_num)
      _ = 6 * (dominantRoot k ^ (n - 1))⁻¹ *
            ((2 * dominantRoot k - 1) * binetCoeff k (dominantRoot k) *
              dominantRoot k ^ (n - 1)) := by
          field_simp [pow_ne_zero (n - 1) ha_pos.ne']
  exact hlt.le

private lemma prod_univ_add_two_eq {s : ℕ} (f : Fin (s + 2) → ℝ) :
    (∏ i : Fin (s + 2), f i) =
      (∏ i : Fin s, f i.castSucc.castSucc) * f ⟨s, by omega⟩ * f ⟨s + 1, by omega⟩ := by
  rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
  rfl

private lemma matveev_rhs_add_one_lt {k n s : ℕ} (hk : 2 ≤ k) (hn : k + 1 ≤ n) (hs : 1 ≤ s)
    (hmat : ((n - 1 : ℕ) : ℝ) * Real.log (dominantRoot k) - Real.log 6 <
      1.4 * 30 ^ (s + 5) * ((s : ℝ) + 2) ^ (4.5 : ℝ) * (k : ℝ) ^ (3 + s) * (1 + Real.log k) *
        (1 + Real.log (n + 1)) * (4 * (7 / 10 : ℝ)) * Real.log k *
        Real.log (Nat.nth Nat.Prime (s - 1)) ^ s) :
    (n : ℝ) + 1 <
      9.4e8 * 30 ^ s * ((s : ℝ) + 2) ^ (4.5 : ℝ) * (k : ℝ) ^ (3 + s) *
        Real.log k ^ 2 * Real.log (Nat.nth Nat.Prime (s - 1)) ^ s * Real.log (n + 1) := by
  set ps : ℕ := Nat.nth Nat.Prime (s - 1)
  have hps_ge2 : 2 ≤ ps := (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (s - 1)).two_le
  have hk_real : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hlogk_pos : 0 < Real.log k := Real.log_pos (by linarith)
  have hlogps_pos : 0 < Real.log ps := Real.log_pos (by exact_mod_cast (by omega : 1 < ps))
  have hlogn_pos : 0 < Real.log ((n : ℝ) + 1) := by
    have hn4 : (4 : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast (by omega : 4 ≤ n + 1)
    exact Real.log_pos (by linarith)
  have h1logk' : 1 + Real.log k ≤ 2.45 * Real.log k := by
    have hl2 : Real.log 2 ≤ Real.log k := Real.log_le_log two_pos hk_real
    have hinv : 1 / Real.log 2 ≤ 1.45 := by
      rw [div_le_iff₀ (Real.log_pos one_lt_two)]
      linarith [Real.log_two_gt_d9]
    have h1 : 1 ≤ (1 / Real.log 2) * Real.log k := by
      rw [one_div_mul_eq_div, one_le_div (Real.log_pos one_lt_two)]
      exact hl2
    nlinarith
  have h1logn : 1 + Real.log (n + 1) ≤ 1.73 * Real.log (n + 1) := by
    have hn4 : (4 : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast (by omega : 4 ≤ n + 1)
    have hlog4 : 2 * Real.log 2 ≤ Real.log ((n : ℝ) + 1) := by
      have h4 : (2 : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ (2 : ℕ)) := by
        rw [Real.log_pow]; norm_num
      rw [h4]
      exact Real.log_le_log (by norm_num) (by norm_num; linarith)
    linarith [Real.log_two_gt_d9]
  have h30 : (30 : ℝ) ^ (s + 5) = 24300000 * 30 ^ s := by rw [pow_add]; norm_num; ring
  have hmat_bound : ((n - 1 : ℕ) : ℝ) * Real.log (dominantRoot k) - Real.log 6 <
      4.1e8 * 30 ^ s * ((s : ℝ) + 2) ^ (4.5 : ℝ) * (k : ℝ) ^ (3 + s) *
        Real.log k ^ 2 * Real.log ps ^ s * Real.log (n + 1) := by
    refine hmat.trans_le ?_
    rw [h30]
    have hK_nn : 0 ≤ 1.4 * 24300000 * (4 * (7 / 10 : ℝ)) *
        30 ^ s * ((s : ℝ) + 2) ^ (4.5 : ℝ) * (k : ℝ) ^ (3 + s) *
          Real.log k * Real.log ps ^ s := by positivity
    have hrest_nn : 0 ≤ 30 ^ s * ((s : ℝ) + 2) ^ (4.5 : ℝ) * (k : ℝ) ^ (3 + s) *
        Real.log k ^ 2 * Real.log ps ^ s * Real.log (n + 1) := by positivity
    calc 1.4 * (24300000 * 30 ^ s) * ((s : ℝ) + 2) ^ (4.5 : ℝ) * (k : ℝ) ^ (3 + s) *
          (1 + Real.log k) * (1 + Real.log (n + 1)) * (4 * (7 / 10 : ℝ)) *
            Real.log k * Real.log ps ^ s
        = (1.4 * 24300000 * (4 * (7 / 10 : ℝ)) * 30 ^ s * ((s : ℝ) + 2) ^ (4.5 : ℝ) *
            (k : ℝ) ^ (3 + s) * Real.log k * Real.log ps ^ s) *
              ((1 + Real.log k) * (1 + Real.log (n + 1))) := by ring
      _ ≤ (1.4 * 24300000 * (4 * (7 / 10 : ℝ)) * 30 ^ s * ((s : ℝ) + 2) ^ (4.5 : ℝ) *
            (k : ℝ) ^ (3 + s) * Real.log k * Real.log ps ^ s) *
              ((2.45 * Real.log k) * (1.73 * Real.log (n + 1))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul h1logk' h1logn (by positivity) (by positivity)) hK_nn
      _ = (1.4 * 24300000 * (4 * (7 / 10 : ℝ)) * 2.45 * 1.73) *
            (30 ^ s * ((s : ℝ) + 2) ^ (4.5 : ℝ) * (k : ℝ) ^ (3 + s) *
              Real.log k ^ 2 * Real.log ps ^ s * Real.log (n + 1)) := by ring
      _ ≤ 4.1e8 * (30 ^ s * ((s : ℝ) + 2) ^ (4.5 : ℝ) * (k : ℝ) ^ (3 + s) *
            Real.log k ^ 2 * Real.log ps ^ s * Real.log (n + 1)) :=
            mul_le_mul_of_nonneg_right (by norm_num) hrest_nn
      _ = 4.1e8 * 30 ^ s * ((s : ℝ) + 2) ^ (4.5 : ℝ) * (k : ℝ) ^ (3 + s) *
            Real.log k ^ 2 * Real.log ps ^ s * Real.log (n + 1) := by ring
  have hlog_a_pos : 0 < Real.log (dominantRoot k) := Real.log_pos (one_lt_dominantRoot hk)
  have hinv_a := inv_log_dominantRoot_lt hk
  have hn1_lt : ((n - 1 : ℕ) : ℝ) <
      (4.1e8 * 30 ^ s * ((s : ℝ) + 2) ^ (4.5 : ℝ) * (k : ℝ) ^ (3 + s) *
        Real.log k ^ 2 * Real.log ps ^ s * Real.log (n + 1) + Real.log 6) * (21 / 10 : ℝ) := by
    calc ((n - 1 : ℕ) : ℝ)
        < (4.1e8 * 30 ^ s * ((s : ℝ) + 2) ^ (4.5 : ℝ) * (k : ℝ) ^ (3 + s) *
            Real.log k ^ 2 * Real.log ps ^ s * Real.log (n + 1) + Real.log 6) *
              (Real.log (dominantRoot k))⁻¹ := by
          rw [← div_eq_mul_inv, lt_div_iff₀ hlog_a_pos]; linarith
      _ < _ := mul_lt_mul_of_pos_left hinv_a (by positivity)
  have htail_ge1 : (1 : ℝ) ≤ 30 ^ s * ((s : ℝ) + 2) ^ (4.5 : ℝ) * (k : ℝ) ^ (3 + s) *
      Real.log k ^ 2 * Real.log ps ^ s * Real.log (n + 1) := by
    have hs2 : (1 : ℝ) ≤ ((s : ℝ) + 2) ^ (4.5 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
    have hk_pow : (16 : ℝ) ≤ (k : ℝ) ^ (3 + s) := by
      have : 2 ^ 4 ≤ k ^ (3 + s) :=
        (Nat.pow_le_pow_left hk 4).trans (Nat.pow_le_pow_right (by omega) (by omega))
      exact_mod_cast this
    have hlogk_sq : (0.45 : ℝ) ≤ Real.log k ^ 2 := by
      have hl := Real.log_le_log two_pos hk_real
      nlinarith [Real.log_two_gt_d9]
    have h30_mul : (10 : ℝ) ≤ 30 ^ s * Real.log ps ^ s := by
      rw [← mul_pow]
      have h20 : (20 : ℝ) ≤ 30 * Real.log ps := by
        have := Real.log_le_log two_pos (by exact_mod_cast hps_ge2 : (2 : ℝ) ≤ ps)
        linarith [Real.log_two_gt_d9]
      exact le_trans (by norm_num) ((pow_le_pow_right₀ (by norm_num) hs).trans
        (pow_le_pow_left₀ (by norm_num) h20 s))
    have hlogn_ge : (1 : ℝ) ≤ Real.log ((n : ℝ) + 1) := by
      have hn4 : (4 : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast (by omega : 4 ≤ n + 1)
      have := Real.log_le_log (by norm_num) hn4
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow] at this
      linarith [Real.log_two_gt_d9]
    calc (1 : ℝ) ≤ 10 * 1 * 16 * 0.45 * 1 := by norm_num
      _ ≤ (30 ^ s * Real.log ps ^ s) * ((s : ℝ) + 2) ^ (4.5 : ℝ) * (k : ℝ) ^ (3 + s) *
            Real.log k ^ 2 * Real.log (n + 1) := by gcongr
      _ = _ := by ring
  have hlog6_lt : Real.log 6 * (21 / 10 : ℝ) + 2 < 10 ^ 7 := by
    have hlog6 : Real.log 6 < 2 := by
      rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul two_ne_zero (by norm_num)]
      linarith [Real.log_two_lt_d9, Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 2),
        Real.log_div (by norm_num : (3 : ℝ) ≠ 0) two_ne_zero]
    linarith
  have hn_eq : (n : ℝ) + 1 = ((n - 1 : ℕ) : ℝ) + 2 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n)]; ring
  have hcalc : ((n - 1 : ℕ) : ℝ) + 2 <
      9.4e8 * 30 ^ s * ((s : ℝ) + 2) ^ (4.5 : ℝ) * (k : ℝ) ^ (3 + s) *
        Real.log k ^ 2 * Real.log ps ^ s * Real.log (n + 1) := by
    calc ((n - 1 : ℕ) : ℝ) + 2
        < (4.1e8 * 30 ^ s * ((s : ℝ) + 2) ^ (4.5 : ℝ) * (k : ℝ) ^ (3 + s) *
            Real.log k ^ 2 * Real.log ps ^ s * Real.log (n + 1)) * (21 / 10 : ℝ) +
            (Real.log 6 * (21 / 10 : ℝ) + 2) := by linarith
      _ < (8.61e8 * 30 ^ s * ((s : ℝ) + 2) ^ (4.5 : ℝ) * (k : ℝ) ^ (3 + s) *
            Real.log k ^ 2 * Real.log ps ^ s * Real.log (n + 1)) + 10 ^ 7 * 1 := by nlinarith
      _ ≤ (8.61e8 + 10 ^ 7) * (30 ^ s * ((s : ℝ) + 2) ^ (4.5 : ℝ) * (k : ℝ) ^ (3 + s) *
            Real.log k ^ 2 * Real.log ps ^ s * Real.log (n + 1)) := by nlinarith [htail_ge1]
      _ ≤ 9.4e8 * 30 ^ s * ((s : ℝ) + 2) ^ (4.5 : ℝ) * (k : ℝ) ^ (3 + s) *
            Real.log k ^ 2 * Real.log ps ^ s * Real.log (n + 1) := by
          have hnum : (8.61e8 + 10 ^ 7 : ℝ) ≤ 9.4e8 := by norm_num
          nlinarith
  rwa [← hn_eq] at hcalc

/-- Core Matveev inequality (analog of `\eqref{eq3.4}` and `\eqref{eq3.5}`): for $s \ge 1$,
$k \ge 2$, $n \ge k + 1$, and $L_n^{(k)} = \prod_{i=1}^s p_i^{\beta_i}$ where
$p_i = \mathrm{nth}\,\mathrm{Prime}\,(i - 1)$, we have
$$n + 1 < 2.2 \cdot 10^{10} \cdot 30^s s^{4.5} k^{3+s} (\log k)^2 (\log p_s)^s \log(n + 1)$$
whenever $s \ge 2$ (and with $(s + 2)^{4.5}$ in general for all $s \ge 1$). -/
theorem add_one_lt_matveev_general {k n s : ℕ} (hk : 2 ≤ k) (hn : k + 1 ≤ n) (hs : 1 ≤ s)
    (β : Fin s → ℕ) (hfact : genLucasNat k n = ∏ i : Fin s, Nat.nth Nat.Prime i.1 ^ β i) :
    (n : ℝ) + 1 <
      9.4e8 * 30 ^ s * ((s : ℝ) + 2) ^ (4.5 : ℝ) * (k : ℝ) ^ (3 + s) *
        Real.log k ^ 2 * Real.log (Nat.nth Nat.Prime (s - 1)) ^ s * Real.log (n + 1) := by
  classical
  let K := ℚ⟮dominantRoot k⟯
  have : FiniteDimensional ℚ K := adjoin.finiteDimensional (isIntegral_dominantRoot hk).tower_top
  let aK : K := AdjoinSimple.gen ℚ (dominantRoot k)
  let cK : K := (2 * aK - 1) * binetCoeff k aK
  have hcK_coe : (cK : ℝ) = (2 * dominantRoot k - 1) * binetCoeff k (dominantRoot k) := by
    change (algebraMap K ℝ) cK = _
    simp only [cK, binetCoeff_def, map_mul, map_sub, map_div₀, map_add, map_one, map_ofNat, aK]
    rfl
  let γ : Fin (s + 2) → K := fun i ↦
    if _ : i.1 < s then (Nat.nth Nat.Prime i.1 : K)
    else if i.1 = s then cK else aK
  let b : Fin (s + 2) → ℤ := fun i ↦
    if hi : i.1 < s then (β ⟨i.1, hi⟩ : ℤ)
    else if i.1 = s then -1 else -((n - 1 : ℕ) : ℤ)
  have hγ_coe_lt : ∀ {i : Fin (s + 2)}, i.1 < s → (γ i : ℝ) = (Nat.nth Nat.Prime i.1 : ℝ) := by
    intro i hi; simp [γ, hi]
  have hγ_coe_s : (γ ⟨s, by omega⟩ : ℝ) =
      (2 * dominantRoot k - 1) * binetCoeff k (dominantRoot k) := by
    simp [γ, hcK_coe]
  have hγ_coe_last : (γ ⟨s + 1, by omega⟩ : ℝ) = dominantRoot k := by
    simp [γ, aK]
  have hγ_pos : ∀ i : Fin (s + 2), 0 < (γ i : ℝ) := fun i ↦ by
    have hi_lt : i.1 < s + 2 := i.isLt
    by_cases hi : i.1 < s
    · rw [hγ_coe_lt hi]
      exact_mod_cast (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i.1).pos
    · by_cases his : i.1 = s
      · have heq : i = ⟨s, by omega⟩ := Fin.ext his
        rw [heq, hγ_coe_s]
        exact mul_pos (by linarith [one_lt_dominantRoot hk]) (binetCoeff_pos hk)
      · have his1 : i.1 = s + 1 := by omega
        have heq : i = ⟨s + 1, by omega⟩ := Fin.ext his1
        rw [heq, hγ_coe_last]
        exact dominantRoot_pos hk
  have hprod_eq : PaperLib.Real.mulLinearFormSubOne b (fun i ↦ (γ i : ℝ)) =
      (genLucasNat k n : ℝ) *
        ((2 * dominantRoot k - 1) * binetCoeff k (dominantRoot k))⁻¹ *
          dominantRoot k ^ (-((n - 1 : ℕ) : ℤ)) - 1 := by
    rw [PaperLib.Real.mulLinearFormSubOne_def, prod_univ_add_two_eq (fun i ↦ (γ i : ℝ) ^ b i)]
    congr 1
    have hs_prod : (∏ i : Fin s, (γ i.castSucc.castSucc : ℝ) ^ b i.castSucc.castSucc) =
        (genLucasNat k n : ℝ) := by
      rw [hfact, Nat.cast_prod]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hi : i.castSucc.castSucc.1 < s := i.isLt
      rw [hγ_coe_lt hi]
      have hbi : b i.castSucc.castSucc = (β i : ℤ) := by simp [b]
      rw [hbi, zpow_natCast, Nat.cast_pow, Fin.val_castSucc, Fin.val_castSucc]
    have hlast_s : (γ ⟨s, by omega⟩ : ℝ) ^ b ⟨s, by omega⟩ =
        ((2 * dominantRoot k - 1) * binetCoeff k (dominantRoot k))⁻¹ := by
      rw [hγ_coe_s, show b ⟨s, by omega⟩ = -1 by simp [b], zpow_neg_one]
    have hlast_t : (γ ⟨s + 1, by omega⟩ : ℝ) ^ b ⟨s + 1, by omega⟩ =
        dominantRoot k ^ (-((n - 1 : ℕ) : ℤ)) := by
      rw [hγ_coe_last, show b ⟨s + 1, by omega⟩ = -((n - 1 : ℕ) : ℤ) by simp [b]]
    rw [hs_prod, hlast_s, hlast_t]
  have hΛ : PaperLib.Real.mulLinearFormSubOne b (fun i ↦ (γ i : ℝ)) ≠ 0 := by
    rw [hprod_eq]; exact binet_mulLinearFormSubOne_ne_zero hk hn
  have hβ_lt : ∀ i : Fin s, β i < n + 1 := fun i ↦ by
    refine prime_pow_exponent_lt hk (by omega)
      (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i.1) ?_
    rw [hfact]; exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  have hB : ∀ i : Fin (s + 2), |(b i : ℝ)| ≤ (n : ℝ) + 1 := fun i ↦ by
    have hi_lt : i.1 < s + 2 := i.isLt
    by_cases hi : i.1 < s
    · have hbi : b i = (β ⟨i.1, hi⟩ : ℤ) := by simp [b, hi]
      rw [hbi, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast (hβ_lt ⟨i.1, hi⟩).le
    · by_cases his : i.1 = s
      · rw [show b i = -1 by simp [b, his]]; norm_num
      · rw [show b i = -((n - 1 : ℕ) : ℤ) by simp [b, hi, his], Int.cast_neg,
          Int.cast_natCast, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
        exact_mod_cast (by omega : n - 1 ≤ n + 1)
  set ps : ℕ := Nat.nth Nat.Prime (s - 1)
  have hps_ge2 : 2 ≤ ps := (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (s - 1)).two_le
  have hk_real : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hfinD : Module.finrank ℚ K = k := finrank_adjoin_dominantRoot hk
  let A : Fin (s + 2) → ℝ := fun i ↦
    if i.1 < s then (k : ℝ) * Real.log ps
    else if i.1 = s then 4 * (k : ℝ) * Real.log k else (7 / 10 : ℝ)
  have hA : ∀ i : Fin (s + 2),
      max ((Module.finrank ℚ K : ℝ) * NumberField.absLogHeight₁ (γ i : ℝ))
        (max |Real.log (γ i : ℝ)| 0.16) ≤ A i := fun i ↦ by
    have hi_lt : i.1 < s + 2 := i.isLt
    rw [hfinD]
    by_cases hi : i.1 < s
    · have hAi : A i = (k : ℝ) * Real.log ps := by simp [A, hi]
      rw [hAi, hγ_coe_lt hi]
      set pi : ℕ := Nat.nth Nat.Prime i.1
      have hpi_le_ps : pi ≤ ps :=
        (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (by omega : i.1 ≤ s - 1)
      have hpi_ge2 : 2 ≤ pi := (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i.1).two_le
      have hlog_le : Real.log pi ≤ Real.log ps :=
        Real.log_le_log (by positivity) (by exact_mod_cast hpi_le_ps)
      have hlog_pos : 0 < Real.log pi :=
        Real.log_pos (by exact_mod_cast (by omega : 1 < pi))
      have hlogps_gt : 0.69 < Real.log ps := by
        have : Real.log 2 ≤ Real.log ps := Real.log_le_log two_pos (by exact_mod_cast hps_ge2)
        linarith [Real.log_two_gt_d9]
      have hht_pi : NumberField.absLogHeight₁ (pi : ℝ) = Real.log pi := by
        have h := absLogHeight₁_rat_div_eq_log_max (p := (pi : ℤ)) (q := 1) le_rfl
          isCoprime_one_right
        simp only [Int.cast_natCast, Nat.cast_one, div_one, Nat.abs_cast] at h
        rw [h, max_eq_left (by exact_mod_cast (by omega : 1 ≤ pi))]
      rw [hht_pi, abs_of_pos hlog_pos]
      refine max_le (mul_le_mul_of_nonneg_left hlog_le (by positivity)) (max_le ?_ ?_)
      · calc Real.log pi ≤ Real.log ps := hlog_le
          _ = 1 * Real.log ps := (one_mul _).symm
          _ ≤ (k : ℝ) * Real.log ps := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      · nlinarith
    · by_cases his : i.1 = s
      · have hAi : A i = 4 * (k : ℝ) * Real.log k := by simp [A, his]
        have heq : i = ⟨s, by omega⟩ := Fin.ext his
        rw [hAi, heq, hγ_coe_s]
        have h4k_ge : 4 ≤ 4 * (k : ℝ) * Real.log k := by
          have hlogk : 0.69 < Real.log k := by
            have := Real.log_le_log two_pos hk_real
            linarith [Real.log_two_gt_d9]
          nlinarith
        exact max_le (mul_absLogHeight₁_combined_le hk).le
          (max_le ((log_combined_coeff_lt_one hk).le.trans (by linarith)) (by linarith))
      · have his1 : i.1 = s + 1 := by omega
        have hAi : A i = (7 / 10 : ℝ) := by simp [A, hi, his]
        have heq : i = ⟨s + 1, by omega⟩ := Fin.ext his1
        rw [hAi, heq, hγ_coe_last]
        have hht := absLogHeight₁_dominantRoot_lt hk
        have hk_pos : (0 : ℝ) < k := by positivity
        have hmul_ht : (k : ℝ) * NumberField.absLogHeight₁ (dominantRoot k) < 7 / 10 :=
          (lt_div_iff₀' hk_pos).mp hht
        have hlog_a : |Real.log (dominantRoot k)| < 7 / 10 := by
          rw [abs_of_pos (Real.log_pos (one_lt_dominantRoot hk))]
          exact (Real.log_lt_log (dominantRoot_pos hk) (dominantRoot_lt_two hk)).trans
            (by linarith [Real.log_two_lt_d9])
        exact max_le hmul_ht.le (max_le hlog_a.le (by norm_num))
  have hub : |PaperLib.Real.mulLinearFormSubOne b (fun i ↦ (γ i : ℝ))| ≤
      6 * dominantRoot k ^ (-((n - 1 : ℕ) : ℝ)) := by
    rw [hprod_eq]; exact binet_abs_sub_one_lt_six hk hn
  have hmat := PaperLib.Real.mul_log_sub_log_lt_of_matveev K hγ_pos hΛ hB hA
    (by norm_num : (0 : ℝ) < 6) (dominantRoot_pos hk) hub
  have hprodA : ∏ i : Fin (s + 2), A i =
      ((k : ℝ) * Real.log ps) ^ s * (4 * (k : ℝ) * Real.log k) * (7 / 10 : ℝ) := by
    rw [prod_univ_add_two_eq A]
    have hp1 : (∏ i : Fin s, A i.castSucc.castSucc) = ((k : ℝ) * Real.log ps) ^ s := by
      have : ∀ i : Fin s, A i.castSucc.castSucc = (k : ℝ) * Real.log ps := fun i ↦ by
        simp [A, i.isLt]
      rw [Finset.prod_congr rfl (fun i _ ↦ this i), Finset.prod_const, Finset.card_fin]
    rw [hp1, show A ⟨s, by omega⟩ = 4 * (k : ℝ) * Real.log k by simp [A],
      show A ⟨s + 1, by omega⟩ = (7 / 10 : ℝ) by simp [A]]
  have hrhs_eq : PaperLib.Real.matveevLowerBoundRHS (s + 2) (Module.finrank ℚ K) ((n : ℝ) + 1) A =
      1.4 * 30 ^ (s + 5) * ((s : ℝ) + 2) ^ (4.5 : ℝ) * (k : ℝ) ^ (3 + s) * (1 + Real.log k) *
        (1 + Real.log (n + 1)) * (4 * (7 / 10 : ℝ)) * Real.log k * Real.log ps ^ s := by
    rw [PaperLib.Real.matveevLowerBoundRHS_def, hfinD, hprodA, show s + 2 + 3 = s + 5 from by omega]
    have hk_pow : (k : ℝ) ^ 2 * (k : ℝ) ^ s * (k : ℝ) = (k : ℝ) ^ (3 + s) := by
      rw [← pow_add, ← pow_succ]; congr 1; omega
    rw [mul_pow, ← hk_pow]
    push_cast
    ring
  rw [hrhs_eq] at hmat
  exact matveev_rhs_add_one_lt hk hn hs hmat

/-- Explicit Matveev inequality `\eqref{eq3.5}` for $s \ge 2$:
$n + 1 < 2.2 \cdot 10^{10} \cdot 30^s s^{4.5} k^{3+s} (\log k)^2 (\log p_s)^s \log(n + 1)$. -/
theorem add_one_lt_matveev_bound_of_prime_prod {k n s : ℕ} (hk : 2 ≤ k) (hn : k + 1 ≤ n)
    (hs : 2 ≤ s) (β : Fin s → ℕ)
    (hfact : genLucasNat k n = ∏ i : Fin s, Nat.nth Nat.Prime i.1 ^ β i) :
    (n : ℝ) + 1 <
      2.2e10 * 30 ^ s * (s : ℝ) ^ (4.5 : ℝ) * (k : ℝ) ^ (3 + s) *
        Real.log k ^ 2 * Real.log (Nat.nth Nat.Prime (s - 1)) ^ s * Real.log (n + 1) := by
  have hgen := add_one_lt_matveev_general hk hn (by omega) β hfact
  refine hgen.trans_le ?_
  have hs_real : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hs2 : (s : ℝ) + 2 ≤ 2 * (s : ℝ) := by linarith
  have hrpow : ((s : ℝ) + 2) ^ (4.5 : ℝ) ≤ (2 : ℝ) ^ (4.5 : ℝ) * (s : ℝ) ^ (4.5 : ℝ) := by
    rw [← Real.mul_rpow (by norm_num) (by positivity)]
    exact Real.rpow_le_rpow (by positivity) hs2 (by norm_num)
  have h2rpow : (2 : ℝ) ^ (4.5 : ℝ) ≤ 23 := by
    have h45 : (4.5 : ℝ) ≤ (5 : ℕ) := by norm_num
    have h1 : (2 : ℝ) ^ (4.5 : ℝ) = (2 : ℝ) ^ (4 : ℕ) * (2 : ℝ) ^ (0.5 : ℝ) := by
      rw [← Real.rpow_natCast (2 : ℝ) 4, ← Real.rpow_add two_pos]; norm_num
    have h2 : (2 : ℝ) ^ (0.5 : ℝ) ≤ (142 / 100 : ℝ) := by
      have hsq : ((2 : ℝ) ^ (0.5 : ℝ)) ^ 2 = 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]; norm_num
      nlinarith [Real.rpow_nonneg (zero_le_two) (0.5 : ℝ)]
    rw [h1]; norm_num at h2 ⊢; linarith
  have hlogk_pos : 0 ≤ Real.log k := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k))
  have hps_ge2 : 2 ≤ Nat.nth Nat.Prime (s - 1) :=
    (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (s - 1)).two_le
  have hlogps_pos : 0 ≤ Real.log (Nat.nth Nat.Prime (s - 1)) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Nat.nth Nat.Prime (s - 1)))
  have hlogn_pos : 0 ≤ Real.log ((n : ℝ) + 1) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n + 1))
  have hprod_nn : 0 ≤ 30 ^ s * (k : ℝ) ^ (3 + s) * Real.log k ^ 2 *
      Real.log (Nat.nth Nat.Prime (s - 1)) ^ s * Real.log (n + 1) := by positivity
  calc 9.4e8 * 30 ^ s * ((s : ℝ) + 2) ^ (4.5 : ℝ) * (k : ℝ) ^ (3 + s) *
        Real.log k ^ 2 * Real.log (Nat.nth Nat.Prime (s - 1)) ^ s * Real.log (n + 1)
      ≤ 9.4e8 * 30 ^ s * (23 * (s : ℝ) ^ (4.5 : ℝ)) * (k : ℝ) ^ (3 + s) *
          Real.log k ^ 2 * Real.log (Nat.nth Nat.Prime (s - 1)) ^ s * Real.log (n + 1) := by
        gcongr
        exact hrpow.trans
          (mul_le_mul_of_nonneg_right h2rpow (Real.rpow_nonneg (by positivity) _))
    _ ≤ 2.2e10 * 30 ^ s * (s : ℝ) ^ (4.5 : ℝ) * (k : ℝ) ^ (3 + s) *
          Real.log k ^ 2 * Real.log (Nat.nth Nat.Prime (s - 1)) ^ s * Real.log (n + 1) := by
        have h94 : (9.4e8 * 23 : ℝ) ≤ 2.2e10 := by norm_num
        nlinarith [mul_nonneg hprod_nn (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ s) (4.5 : ℝ))]

private lemma log_22e9_lt_24 : Real.log 2.2e10 < 24 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have he1 : (2.718 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he3 : (20 : ℝ) ≤ Real.exp 3 := by
    rw [show (3 : ℝ) = (3 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    exact (by norm_num : (20 : ℝ) ≤ (2.718 : ℝ) ^ 3).trans
      (pow_le_pow_left₀ (by norm_num) he1.le 3)
  have he24 : (20 : ℝ) ^ 8 ≤ Real.exp 24 := by
    rw [show (24 : ℝ) = (8 : ℕ) * 3 by norm_num, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) he3 8
  linarith [show (2.2e10 : ℝ) < (20 : ℝ) ^ 8 by norm_num]

private lemma log_eight_mul_22e9_lt_26 : Real.log (8 * 2.2e10) < 26 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have he1 : (2.718 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he3 : (20 : ℝ) ≤ Real.exp 3 := by
    rw [show (3 : ℝ) = (3 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    exact (by norm_num : (20 : ℝ) ≤ (2.718 : ℝ) ^ 3).trans
      (pow_le_pow_left₀ (by norm_num) he1.le 3)
  have he24 : (20 : ℝ) ^ 8 ≤ Real.exp 24 := by
    rw [show (24 : ℝ) = (8 : ℕ) * 3 by norm_num, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) he3 8
  have he2 : (7 : ℝ) ≤ Real.exp 2 := by
    rw [show (2 : ℝ) = (2 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    exact (by norm_num : (7 : ℝ) ≤ (2.718 : ℝ) ^ 2).trans
      (pow_le_pow_left₀ (by norm_num) he1.le 2)
  have hexp26 : (20 : ℝ) ^ 8 * 7 ≤ Real.exp 26 := by
    rw [show (26 : ℝ) = 24 + 2 by norm_num, Real.exp_add]
    exact mul_le_mul he24 he2 (by norm_num) (Real.exp_pos 24).le
  linarith [show (8 * 2.2e10 : ℝ) < (20 : ℝ) ^ 8 * 7 by norm_num]

private lemma log_sixty_le_four_point_two : Real.log 60 ≤ 4.2 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have he1 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he4 : (2.7 : ℝ) ^ 4 ≤ Real.exp 4 := by
    rw [show (4 : ℝ) = (4 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) he1 4
  have he02 : (1.2 : ℝ) ≤ Real.exp 0.2 := by linarith [Real.add_one_le_exp (0.2 : ℝ)]
  have hexp42 : (2.7 : ℝ) ^ 4 * 1.2 ≤ Real.exp 4.2 := by
    rw [show (4.2 : ℝ) = 4 + 0.2 by norm_num, Real.exp_add]
    exact mul_le_mul he4 he02 (by norm_num) (Real.exp_pos 4).le
  linarith [show (60 : ℝ) ≤ (2.7 : ℝ) ^ 4 * 1.2 by norm_num]

private lemma log_three_le : Real.log 3 ≤ 111 / 100 := by
  have h98 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 9 / 8)
  have hsplit : Real.log ((9 : ℝ) / 8) = 2 * Real.log 3 - 3 * Real.log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num),
      show (9 : ℝ) = 3 ^ (2 : ℕ) by norm_num, Real.log_pow,
      show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow]
    norm_num
  linarith [Real.log_two_lt_d9]

private lemma lemma3_1_logT_lt {k s : ℕ} (hk : 2 ≤ k) (hs : 2 ≤ s)
    {T : ℝ} (hT_eq : T = 2.2e10 * (s : ℝ) ^ (4.5 : ℝ) * (k : ℝ) ^ (3 + s) *
      (60 * Real.log s) ^ s) :
    Real.log T < (s : ℝ) * (12 * (s : ℝ) + k) := by
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hs_real : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hlogs_pos : 0 < Real.log s := Real.log_pos (by linarith)
  have hlogk_pos : 0 < Real.log k := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
  have hlogT_eq : Real.log T =
      Real.log 2.2e10 + 4.5 * Real.log s + ((3 + s : ℕ) : ℝ) * Real.log k +
        (s : ℝ) * Real.log (60 * Real.log s) := by
    rw [hT_eq, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_rpow hs_pos, Real.log_pow, Real.log_pow]
  have hlog_k_term : (1 + 3 / (s : ℝ)) * Real.log k < k := by
    have h1 : (1 + 3 / (s : ℝ)) * Real.log k ≤ 2.5 * Real.log k := by
      refine mul_le_mul_of_nonneg_right ?_ hlogk_pos.le
      have : 3 / (s : ℝ) ≤ 3 / 2 :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) hs_real
      linarith
    rcases eq_or_lt_of_le hk with rfl | hk3
    · norm_num at h1 ⊢; linarith [Real.log_two_lt_d9]
    · have hk3R : (3 : ℝ) ≤ k := by exact_mod_cast hk3
      have hdiv3 : Real.log ((k : ℝ) / 3) ≤ (k : ℝ) / 3 - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hk_pos (by norm_num))
      rw [Real.log_div hk_pos.ne' (by norm_num)] at hdiv3
      have hlk : Real.log k ≤ (k : ℝ) / 3 + 11 / 100 := by linarith [log_three_le]
      linarith
  have hlog_s_term : Real.log 2.2e10 / (s : ℝ) + (4.5 / (s : ℝ)) * Real.log s +
      Real.log (60 * Real.log s) < 12 * (s : ℝ) := by
    have hc_le : Real.log 2.2e10 < 24 := log_22e9_lt_24
    have hc_div : Real.log 2.2e10 / (s : ℝ) < 12 := (div_lt_iff₀ hs_pos).mpr (by nlinarith)
    have hs_div : (4.5 / (s : ℝ)) * Real.log s ≤ 4.5 := by
      have hl : Real.log s ≤ (s : ℝ) - 1 := Real.log_le_sub_one_of_pos hs_pos
      rw [div_mul_eq_mul_div, div_le_iff₀ hs_pos]
      nlinarith
    have h60_le : Real.log (60 * Real.log s) ≤ 4.2 + (s : ℝ) - 1 := by
      have hls_le : 60 * Real.log s ≤ 60 * (s : ℝ) := by
        nlinarith [Real.log_le_sub_one_of_pos hs_pos]
      have h1 : Real.log (60 * Real.log s) ≤ Real.log (60 * (s : ℝ)) :=
        Real.log_le_log (mul_pos (by norm_num) hlogs_pos) hls_le
      conv_rhs at h1 => rw [Real.log_mul (by norm_num) hs_pos.ne']
      linarith [log_sixty_le_four_point_two, Real.log_le_sub_one_of_pos hs_pos]
    linarith
  have hfac : Real.log T = (s : ℝ) * (Real.log 2.2e10 / (s : ℝ) +
      (4.5 / (s : ℝ)) * Real.log s + (1 + 3 / (s : ℝ)) * Real.log k +
      Real.log (60 * Real.log s)) := by
    rw [hlogT_eq]; push_cast; field_simp [hs_pos.ne']; ring
  rw [hfac]
  exact mul_lt_mul_of_pos_left (by linarith) hs_pos

private lemma lemma3_1_logn_of_bound {k n s : ℕ} (hk : 2 ≤ k) (hn : k + 1 ≤ n) (hs : 2 ≤ s)
    (hn_lt : (n : ℝ) < 8 * 2.2e10 * (s : ℝ) ^ (7.5 : ℝ) * (k : ℝ) ^ (3 + s) *
      (60 * Real.log s) ^ s * (12 * (s : ℝ) + k) ^ 3) :
    Real.log n < 35 * (s : ℝ) * Real.log s + 3 * (s : ℝ) * Real.log k +
      3 * Real.log (12 * (s : ℝ) + k) := by
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hs_real : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hlogs_pos : 0 < Real.log s := Real.log_pos (by linarith)
  have hlogk_pos : 0 < Real.log k := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
  have h60_pos : 0 < 60 * Real.log s := mul_pos (by norm_num) hlogs_pos
  have h12_pos : 0 < 12 * (s : ℝ) + k := by linarith
  have hlogn_lt : Real.log n <
      Real.log (8 * 2.2e10) + 7.5 * Real.log s + ((3 + s : ℕ) : ℝ) * Real.log k +
        (s : ℝ) * Real.log (60 * Real.log s) + 3 * Real.log (12 * (s : ℝ) + k) := by
    have h1 := Real.log_lt_log hn_pos hn_lt
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_rpow hs_pos, Real.log_pow, Real.log_pow, Real.log_pow] at h1
    linarith
  have hconst_lt : Real.log (8 * 2.2e10) < 26 := log_eight_mul_22e9_lt_26
  have h3s : ((3 + s : ℕ) : ℝ) * Real.log k ≤ 3 * (s : ℝ) * Real.log k := by
    refine mul_le_mul_of_nonneg_right ?_ hlogk_pos.le
    exact_mod_cast (by omega : 3 + s ≤ 3 * s)
  have hlogs_ge : (0.693 : ℝ) < Real.log s := by
    have := Real.log_le_log two_pos hs_real; linarith [Real.log_two_gt_d9]
  have h19 : (26 : ℝ) < 19 * (s : ℝ) * Real.log s := by nlinarith
  have h75 : (7.5 : ℝ) * Real.log s < 4 * (s : ℝ) * Real.log s := by nlinarith
  have h60s : (s : ℝ) * Real.log (60 * Real.log s) < 8 * (s : ℝ) * Real.log s := by
    have h1 : Real.log (60 * Real.log s) ≤ 4.2 + Real.log s - 1 := by
      rw [Real.log_mul (by norm_num) hlogs_pos.ne']
      have hl60 : Real.log 60 ≤ 4.2 := log_sixty_le_four_point_two
      have hl_log : Real.log (Real.log s) ≤ Real.log s - 1 := Real.log_le_sub_one_of_pos hlogs_pos
      linarith
    have h2 : (4.2 + Real.log s - 1) < 8 * Real.log s := by nlinarith
    nlinarith
  linarith

/-- Lemma `\label{lem3.1}` for $s \ge 2$: if $n \ge k + 1$ and $L_n^{(k)} = \prod_{i=1}^s
p_i^{\beta_i}$, then $\log n < 35 s \log s + 3 s \log k + 3 \log(12 s + k)$. -/
theorem lemma3_1_of_two_le {k n s : ℕ} (hk : 2 ≤ k) (hn : k + 1 ≤ n) (hs : 2 ≤ s)
    (β : Fin s → ℕ) (hfact : genLucasNat k n = ∏ i : Fin s, Nat.nth Nat.Prime i.1 ^ β i) :
    Real.log n < 35 * (s : ℝ) * Real.log s + 3 * (s : ℝ) * Real.log k +
      3 * Real.log (12 * (s : ℝ) + k) := by
  have hmat := add_one_lt_matveev_bound_of_prime_prod hk hn hs β hfact
  set ps : ℕ := Nat.nth Nat.Prime (s - 1)
  have hps_lt : (ps : ℝ) < (s : ℝ) ^ 2 := by exact_mod_cast nth_prime_sub_one_lt_sq hs
  have hps_pos : (0 : ℝ) < ps :=
    by exact_mod_cast (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (s - 1)).pos
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hs_real : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hlogs_pos : 0 < Real.log s := Real.log_pos (by linarith)
  have hlogps_lt : Real.log ps < 2 * Real.log s := by
    calc Real.log ps < Real.log ((s : ℝ) ^ (2 : ℕ)) := Real.log_lt_log hps_pos hps_lt
      _ = 2 * Real.log s := by rw [Real.log_pow]; norm_num
  have h30ps : (30 : ℝ) ^ s * Real.log ps ^ s < (60 * Real.log s) ^ s := by
    rw [← mul_pow]
    refine pow_lt_pow_left₀ ?_ (mul_nonneg (by norm_num) (Real.log_nonneg (by exact_mod_cast
      (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (s - 1)).one_le))) (by omega)
    nlinarith
  have hk_lt_n1 : (k : ℝ) < (n : ℝ) + 1 := by exact_mod_cast (by omega : k < n + 1)
  have hlogk_lt_n1 : Real.log k < Real.log ((n : ℝ) + 1) := Real.log_lt_log hk_pos hk_lt_n1
  have hlogk_pos : 0 < Real.log k := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
  have hlogn1_pos : 0 < Real.log ((n : ℝ) + 1) := by linarith
  have hn1_gt1 : (1 : ℝ) < (n : ℝ) + 1 := by exact_mod_cast (by omega : 1 < n + 1)
  let T : ℝ := 2.2e10 * (s : ℝ) ^ (4.5 : ℝ) * (k : ℝ) ^ (3 + s) * (60 * Real.log s) ^ s
  have hdiv_lt_T : ((n : ℝ) + 1) / Real.log ((n : ℝ) + 1) ^ 3 < T := by
    rw [div_lt_iff₀ (pow_pos hlogn1_pos 3)]
    have hlog_cube : Real.log k ^ 2 * Real.log ((n : ℝ) + 1) < Real.log ((n : ℝ) + 1) ^ 3 := by
      have hsq : Real.log k ^ 2 < Real.log ((n : ℝ) + 1) ^ 2 :=
        pow_lt_pow_left₀ hlogk_lt_n1 hlogk_pos.le (by decide : 2 ≠ 0)
      nlinarith
    have hmat_assoc : (n : ℝ) + 1 < (2.2e10 * (s : ℝ) ^ (4.5 : ℝ) * (k : ℝ) ^ (3 + s)) *
        ((30 ^ s * Real.log ps ^ s) * (Real.log k ^ 2 * Real.log ((n : ℝ) + 1))) := by
      convert hmat using 1; ring
    have hpre_pos : 0 < 2.2e10 * (s : ℝ) ^ (4.5 : ℝ) * (k : ℝ) ^ (3 + s) :=
      mul_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos hs_pos _)) (pow_pos hk_pos _)
    have hprod_lt : (30 ^ s * Real.log ps ^ s) * (Real.log k ^ 2 * Real.log ((n : ℝ) + 1)) <
        (60 * Real.log s) ^ s * Real.log ((n : ℝ) + 1) ^ 3 :=
      mul_lt_mul'' h30ps hlog_cube (mul_nonneg (pow_nonneg (by norm_num) s)
        (pow_nonneg (Real.log_nonneg (by exact_mod_cast
          (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (s - 1)).one_le)) s))
        (mul_nonneg (sq_nonneg _) hlogn1_pos.le)
    calc (n : ℝ) + 1
        < (2.2e10 * (s : ℝ) ^ (4.5 : ℝ) * (k : ℝ) ^ (3 + s)) *
            ((30 ^ s * Real.log ps ^ s) * (Real.log k ^ 2 * Real.log ((n : ℝ) + 1))) :=
          hmat_assoc
      _ < (2.2e10 * (s : ℝ) ^ (4.5 : ℝ) * (k : ℝ) ^ (3 + s)) *
            ((60 * Real.log s) ^ s * Real.log ((n : ℝ) + 1) ^ 3) :=
          mul_lt_mul_of_pos_left hprod_lt hpre_pos
      _ = T * Real.log (n + 1) ^ 3 := by dsimp [T]; ring
  have hT_gt : (4 * (3 : ℝ) ^ 2) ^ (3 : ℕ) < T := by
    have h60 : (1 : ℝ) ≤ (60 * Real.log s) ^ s := by
      refine one_le_pow₀ ?_
      have : Real.log 2 ≤ Real.log s := Real.log_le_log two_pos hs_real
      linarith [Real.log_two_gt_d9]
    have hk1 : (1 : ℝ) ≤ (k : ℝ) ^ (3 + s) :=
      one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ k))
    have hs1 : (1 : ℝ) ≤ (s : ℝ) ^ (4.5 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
    calc (4 * (3 : ℝ) ^ 2) ^ (3 : ℕ) = 46656 := by norm_num
      _ < 2.2e10 * 1 * 1 * 1 := by norm_num
      _ ≤ T := by dsimp [T]; gcongr
  have hguz :=
    lt_two_pow_mul_mul_log_pow_of_div_log_pow_lt (by decide : 1 ≤ 3) hT_gt hn1_gt1 hdiv_lt_T
  have hlogT_lt : Real.log T < (s : ℝ) * (12 * (s : ℝ) + k) := lemma3_1_logT_lt hk hs rfl
  have hlogT_pos : 0 < Real.log T := by
    have h46 : (1 : ℝ) < (4 * (3 : ℝ) ^ 2) ^ (3 : ℕ) := by norm_num
    exact Real.log_pos (h46.trans hT_gt)
  have hn_lt : (n : ℝ) < 8 * 2.2e10 * (s : ℝ) ^ (7.5 : ℝ) * (k : ℝ) ^ (3 + s) *
      (60 * Real.log s) ^ s * (12 * (s : ℝ) + k) ^ 3 := by
    have hlogT_cube : Real.log T ^ 3 < ((s : ℝ) * (12 * (s : ℝ) + k)) ^ 3 :=
      pow_lt_pow_left₀ hlogT_lt hlogT_pos.le (by decide : 3 ≠ 0)
    have h23T_pos : 0 ≤ (2 : ℝ) ^ 3 * T := by
      have : 0 < T := (by norm_num : (0 : ℝ) < (4 * (3 : ℝ) ^ 2) ^ (3 : ℕ)).trans hT_gt
      exact mul_nonneg (pow_nonneg zero_le_two 3) this.le
    calc (n : ℝ) < (n : ℝ) + 1 := by linarith
      _ < (2 : ℝ) ^ 3 * T * Real.log T ^ 3 := hguz
      _ ≤ (2 : ℝ) ^ 3 * T * ((s : ℝ) * (12 * (s : ℝ) + k)) ^ 3 :=
          mul_le_mul_of_nonneg_left hlogT_cube.le h23T_pos
      _ = 8 * 2.2e10 * ((s : ℝ) ^ (4.5 : ℝ) * (s : ℝ) ^ (3 : ℕ)) * (k : ℝ) ^ (3 + s) *
            (60 * Real.log s) ^ s * (12 * (s : ℝ) + k) ^ 3 := by dsimp [T]; ring
      _ = _ := by
          rw [← Real.rpow_natCast (s : ℝ) 3, ← Real.rpow_add hs_pos]
          norm_num
  exact lemma3_1_logn_of_bound hk hn hs hn_lt

end Papers.arxiv_2311_13047
