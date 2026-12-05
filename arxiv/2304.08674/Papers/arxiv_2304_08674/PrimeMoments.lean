module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Y. Wang, "Prime Hasse principles via
   Diophantine second moments", arXiv:2304.08674, https://arxiv.org/abs/2304.08674, DOI:
   https://doi.org/10.56994/JAMR.003.001.001. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_08674.PrimeMomentSieve

import PaperLib.Analysis.Fourier.CompactPoissonResidue
import PaperLib.NumberTheory.SmoothNumbers.Basic
import Mathlib.Analysis.PSeries
import TauCeti.NumberTheory.ArithmeticFunction.DivisorBounds

/-!
# Restricted Prime Moments for General Bilinear Convolutions

Prime-indexed analogue of Lemma 3.8 (used for Remark 1.3 / H3) in Victor Y. Wang, *Prime Hasse
principles via Diophantine second moments* (`arXiv:2304.08674v1`), proved under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2304_08674.restricted_prime_moment_general_convolution`:
  restricted $2j$-th moment bound for general bilinear convolutions over primes $p \le A$ when
  $A \ge (K_1 K_2)^{4j}$ (`main.tex:1639`, Remark 1.3 `main.tex:371--377`).

## Source correspondence

* `arXiv:2304.08674v1` (`main.tex`, lines 1638--1717, 371--377):
  prime-restricted version of `\label{LEM:restricted-2jth-moment-bound-for-general-convolution}`.

## Formalization Notes

None.
-/

public section

open Complex Diophantine Filter Finset Function
open scoped Topology

namespace Papers.arxiv_2304_08674

private lemma prod_primes_coprime_of_notMem {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) {p : ℕ}
    (hp : p.Prime) (hpS : p ∉ S) : Nat.Coprime p (∏ q ∈ S, q) :=
  Nat.Coprime.prod_right fun q hq ↦ (Nat.coprime_primes hp (hS q hq)).mpr fun h ↦ hpS (h ▸ hq)

private lemma mem_of_prime_dvd_prod {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) {p : ℕ}
    (hp : p.Prime) (hdvd : p ∣ ∏ q ∈ S, q) : p ∈ S := by
  obtain ⟨q, hq, hpq⟩ := (hp.prime.dvd_finsetProd_iff id).mp hdvd
  dsimp only [id] at hpq
  rwa [((hS q hq).eq_one_or_self_of_dvd p hpq).resolve_left hp.ne_one]

private lemma squarefree_prod_primes {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) :
    Squarefree (∏ q ∈ S, q) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert p S' hpS' ih =>
    have hS' : ∀ q ∈ S', q.Prime := fun q hq ↦ hS q (mem_insert_of_mem hq)
    rw [prod_insert hpS', Nat.squarefree_mul_iff]
    exact ⟨prod_primes_coprime_of_notMem hS' (hS p (mem_insert_self p S')) hpS',
      (hS p (mem_insert_self p S')).squarefree, ih hS'⟩

/-! ### 2. Restricted Prime-Moment Estimate -/

private lemma cubefullPart_eq_one_of_squarefree {n : ℕ} (hn : Squarefree n) :
    cubefullPart n = 1 := by
  rw [cubefullPart_def]; refine Finset.prod_eq_one fun p hp ↦ ?_
  have h3 := (mem_filter.mp hp).2
  have h1 := (Nat.squarefree_iff_factorization_le_one hn.ne_zero).mp hn p; omega

private lemma factorization_prod_primes {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) (q : ℕ) :
    (∏ r ∈ S, r).factorization q = if q ∈ S then 1 else 0 := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert p S' hpS' ih =>
    have hp := hS p (mem_insert_self p S')
    have hS' : ∀ r ∈ S', r.Prime := fun r hr ↦ hS r (mem_insert_of_mem hr)
    rw [prod_insert hpS', Nat.factorization_mul hp.ne_zero
      (Finset.prod_pos fun r hr ↦ (hS' r hr).pos).ne', Finsupp.coe_add, Pi.add_apply, ih hS',
      hp.factorization, Finsupp.single_apply]
    by_cases hq : q = p <;> simp [hq, hpS', eq_comm]

private lemma sum_Icc_dvd_mul_periodic {d M B_box : ℕ} (hd : 1 ≤ d) (hM : 1 ≤ M)
    (f T : ℤ → ℝ) (hT : ∀ a₁ a₂ : ℤ, a₁ ≡ a₂ [ZMOD (M : ℤ)] → T a₁ = T a₂) :
    (∑ a ∈ Finset.Icc (-(B_box : ℤ)) B_box, if (d : ℤ) ∣ a then f a * T a else 0) =
      ∑ b ∈ (Finset.range (d * M)).filter (d ∣ ·), T (b : ℤ) *
        ∑ a ∈ (Finset.Icc (-(B_box : ℤ)) B_box).filter (· ≡ (b : ℤ) [ZMOD ((d * M : ℕ) : ℤ)]),
          f a := by
  set L := d * M; have hL : 0 < (L : ℤ) := by positivity
  let g : ℤ → ℕ := fun a ↦ (a % (L : ℤ)).toNat
  rw [← Finset.sum_filter, ← Finset.sum_fiberwise_of_maps_to
    (s := (Finset.Icc (-(B_box : ℤ)) B_box).filter ((d : ℤ) ∣ ·))
    (t := (Finset.range L).filter (d ∣ ·)) (g := g) (fun a ha ↦ by
      have hga : (g a : ℤ) = a % (L : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg a hL.ne')
      refine mem_filter.mpr ⟨mem_range.mpr (by exact_mod_cast hga ▸ Int.emod_lt_of_pos a hL),
        Int.natCast_dvd_natCast.mp ?_⟩
      rw [hga, Int.emod_def]
      exact dvd_sub (mem_filter.mp ha).2
        (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr (dvd_mul_right d M)) _))]
  refine sum_congr rfl fun b hb ↦ ?_
  have hbL : b < L := mem_range.mp (mem_filter.mp hb).1
  have hdb : d ∣ b := (mem_filter.mp hb).2
  have hb_mod : (b : ℤ) % (L : ℤ) = (b : ℤ) :=
    Int.emod_eq_of_lt (Nat.cast_nonneg b) (by exact_mod_cast hbL)
  have hfilt : ((Finset.Icc (-(B_box : ℤ)) B_box).filter ((d : ℤ) ∣ ·)).filter (g · = b) =
      (Finset.Icc (-(B_box : ℤ)) B_box).filter (· ≡ (b : ℤ) [ZMOD (L : ℤ)]) := by
    ext a; rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
    refine ⟨fun ⟨⟨haI, _⟩, hga⟩ ↦ ⟨haI, ?_⟩, fun ⟨haI, hmod⟩ ↦ ⟨⟨haI, ?_⟩, ?_⟩⟩
    · dsimp only [g] at hga
      rw [Int.ModEq, hb_mod, ← Int.toNat_of_nonneg (Int.emod_nonneg a hL.ne'), hga]
    · have hmod' : a % (L : ℤ) = (b : ℤ) := by simpa [Int.ModEq, hb_mod] using hmod
      have hdecomp : a = (L : ℤ) * (a / (L : ℤ)) + (b : ℤ) := by linarith [Int.emod_def a (L : ℤ)]
      rw [hdecomp]
      exact dvd_add (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr (dvd_mul_right d M)) _)
        (Int.natCast_dvd_natCast.mpr hdb)
    · have hmod' : a % (L : ℤ) = (b : ℤ) := by simpa [Int.ModEq, hb_mod] using hmod
      simp [g, hmod']
  rw [hfilt, Finset.mul_sum]; refine sum_congr rfl fun a ha ↦ ?_
  rw [hT a (b : ℤ) ((mem_filter.mp ha).2.of_dvd (Int.natCast_dvd_natCast.mpr (dvd_mul_left M d))),
    mul_comm]

private lemma prime_moment_small_primes_le (j : ℕ) (_hj : 1 ≤ j) :
    ∃ C_sm : ℝ, 0 < C_sm ∧ ∀ {A K₁ K₂ z : ℕ}, 2 ≤ A → 1 ≤ K₁ → 1 ≤ K₂ →
      (K₁ * K₂) ^ (4 * j) ≤ A → 1 ≤ z → (z : ℝ) ≤ (A : ℝ) ^ ((1 : ℝ) / 20) →
      ∀ (β : ℕ → ℕ → ℝ) (B : ℝ), (∀ m n, |β m n| ≤ B) →
        ∑ p ∈ ((Finset.Icc 1 A).filter Nat.Prime).filter (· < z),
          |∑ m ∈ (Finset.Ico K₁ (2 * K₁)).filter (cubefullPart · ≤ 27),
            ∑ n ∈ (Finset.Ico K₂ (2 * K₂)).filter Squarefree,
              β m n * normedLocalExpSum (p : ℤ) m * normedLocalExpSum (p : ℤ) n| ^ (2 * j) ≤
          C_sm * ((A : ℝ) / Real.log (A : ℝ)) * ((K₁ * K₂ : ℕ) : ℝ) ^ (j : ℝ) * B ^ (2 * j) := by
  obtain ⟨C₂₇, hC₂₇_pos, hC₂₇⟩ :=
    exists_pos_const_pow_primeFactors_le (B := 27) (η := (1 : ℝ) / 20) (by norm_num) (by norm_num)
  set C_pt : ℝ := C₂₇ ^ 2 * 144
  refine ⟨C_pt ^ (2 * j) * (40 / 17), by positivity,
    fun {A K₁ K₂ z} hA hK₁ hK₂ hAK hz hzA β B hB ↦ ?_⟩
  have hB0 : 0 ≤ B := (abs_nonneg (β 0 0)).trans (hB 0 0)
  have hK12_pos : (0 : ℝ) < ((K₁ * K₂ : ℕ) : ℝ) := by positivity
  have hA0 : (0 : ℝ) < (A : ℝ) := by positivity
  have hlogA_pos : 0 < Real.log (A : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < A))
  set I₁ := (Finset.Ico K₁ (2 * K₁)).filter (cubefullPart · ≤ 27)
  set I₂ := (Finset.Ico K₂ (2 * K₂)).filter Squarefree
  have hTx : ∀ (p x K : ℕ), 1 ≤ x → x ≤ 2 * K → cubefullPart x ≤ 27 →
      |normedLocalExpSum (p : ℤ) x| ≤ 6 * C₂₇ * (2 * (K : ℝ)) ^ ((11 : ℝ) / 20) :=
    fun p x K hx1 hxK hc ↦ by
      have hcub : ((cubefullPart x * x : ℕ) : ℝ) ^ ((1 : ℝ) / 2) ≤ 6 * (x : ℝ) ^ ((1 : ℝ) / 2) := by
        rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
        refine mul_le_mul_of_nonneg_right (nonneg_le_nonneg_of_sq_le_sq (by norm_num) ?_)
          (by positivity)
        rw [← sq, ← sq, ← Real.rpow_mul_natCast (Nat.cast_nonneg _)]; norm_num
        exact (Nat.cast_le.mpr hc).trans (by norm_num)
      have hle : (x : ℝ) ^ ((11 : ℝ) / 20) ≤ (2 * (K : ℝ)) ^ ((11 : ℝ) / 20) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hxK) (by norm_num)
      calc |normedLocalExpSum (p : ℤ) x|
          ≤ (C₂₇ * (x : ℝ) ^ ((1 : ℝ) / 20)) * (6 * (x : ℝ) ^ ((1 : ℝ) / 2)) :=
            (abs_normedLocalExpSum_le_mul_cubefullPart (p : ℤ) hx1).trans
              (mul_le_mul (hC₂₇ x hx1) hcub (by positivity) (by positivity))
        _ = 6 * C₂₇ * ((x : ℝ) ^ ((1 : ℝ) / 20) * (x : ℝ) ^ ((1 : ℝ) / 2)) := by ring
        _ ≤ 6 * C₂₇ * (2 * (K : ℝ)) ^ ((11 : ℝ) / 20) := by
            rw [← Real.rpow_add (by positivity)]; norm_num; gcongr
  have hinner : ∀ p : ℕ, |∑ m ∈ I₁, ∑ n ∈ I₂,
      β m n * normedLocalExpSum (p : ℤ) m * normedLocalExpSum (p : ℤ) n| ^ (2 * j) ≤
      C_pt ^ (2 * j) * B ^ (2 * j) * ((K₁ * K₂ : ℕ) : ℝ) ^ ((31 : ℝ) * (j : ℝ) / 10) := fun p ↦ by
    have h4 : (2 * (K₁ : ℝ)) ^ ((11 : ℝ) / 20) * (2 * (K₂ : ℝ)) ^ ((11 : ℝ) / 20) ≤
        4 * ((K₁ * K₂ : ℕ) : ℝ) ^ ((11 : ℝ) / 20) := by
      rw [← Real.mul_rpow (by positivity) (by positivity), Nat.cast_mul,
        show (2 * (K₁ : ℝ)) * (2 * (K₂ : ℝ)) = 4 * ((K₁ : ℝ) * (K₂ : ℝ)) by ring,
        Real.mul_rpow (by norm_num) (by positivity)]
      exact mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (by norm_num : (11 : ℝ) / 20 ≤ 1)).trans_eq (Real.rpow_one 4)) (by positivity)
    have hpt : ∀ m ∈ I₁, ∀ n ∈ I₂,
        |β m n * normedLocalExpSum (p : ℤ) m * normedLocalExpSum (p : ℤ) n| ≤
          C_pt * B * ((K₁ * K₂ : ℕ) : ℝ) ^ ((11 : ℝ) / 20) := fun m hm n hn ↦ by
      rw [abs_mul, abs_mul]
      have hm' := mem_Ico.mp (mem_filter.mp hm).1; have hn' := mem_Ico.mp (mem_filter.mp hn).1
      have hTm := hTx p m K₁ (hK₁.trans hm'.1) hm'.2.le (mem_filter.mp hm).2
      have hTn := hTx p n K₂ (hK₂.trans hn'.1) hn'.2.le (by
        rw [cubefullPart_eq_one_of_squarefree (mem_filter.mp hn).2]; omega)
      calc |β m n| * |normedLocalExpSum (p : ℤ) m| * |normedLocalExpSum (p : ℤ) n|
          ≤ B * (6 * C₂₇ * (2 * (K₁ : ℝ)) ^ ((11 : ℝ) / 20)) *
              (6 * C₂₇ * (2 * (K₂ : ℝ)) ^ ((11 : ℝ) / 20)) :=
            mul_le_mul (mul_le_mul (hB m n) hTm (abs_nonneg _) hB0) hTn (abs_nonneg _)
              (by positivity)
        _ ≤ 36 * C₂₇ ^ 2 * B * (4 * ((K₁ * K₂ : ℕ) : ℝ) ^ ((11 : ℝ) / 20)) := by
            rw [show B * (6 * C₂₇ * (2 * (K₁ : ℝ)) ^ ((11 : ℝ) / 20)) *
              (6 * C₂₇ * (2 * (K₂ : ℝ)) ^ ((11 : ℝ) / 20)) = 36 * C₂₇ ^ 2 * B *
              ((2 * (K₁ : ℝ)) ^ ((11 : ℝ) / 20) * (2 * (K₂ : ℝ)) ^ ((11 : ℝ) / 20)) by ring]
            gcongr
        _ = C_pt * B * ((K₁ * K₂ : ℕ) : ℝ) ^ ((11 : ℝ) / 20) := by dsimp only [C_pt]; ring
    have hsum_le : |∑ m ∈ I₁, ∑ n ∈ I₂,
        β m n * normedLocalExpSum (p : ℤ) m * normedLocalExpSum (p : ℤ) n| ≤
        C_pt * B * ((K₁ * K₂ : ℕ) : ℝ) ^ ((31 : ℝ) / 20) := by
      have h1 : |∑ m ∈ I₁, ∑ n ∈ I₂,
          β m n * normedLocalExpSum (p : ℤ) m * normedLocalExpSum (p : ℤ) n| ≤
          ∑ _m ∈ I₁, ∑ _n ∈ I₂, (C_pt * B * ((K₁ * K₂ : ℕ) : ℝ) ^ ((11 : ℝ) / 20)) :=
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m hm ↦ (abs_sum_le_sum_abs _ _).trans
          (sum_le_sum fun n hn ↦ hpt m hm n hn))
      refine h1.trans ?_
      simp only [sum_const, nsmul_eq_mul]
      have hI1 : I₁.card ≤ K₁ := (card_filter_le _ _).trans_eq (by rw [Nat.card_Ico]; omega)
      have hI2 : I₂.card ≤ K₂ := (card_filter_le _ _).trans_eq (by rw [Nat.card_Ico]; omega)
      have hcard : (I₁.card : ℝ) * (I₂.card : ℝ) ≤ ((K₁ * K₂ : ℕ) : ℝ) := by
        rw [Nat.cast_mul]; exact mul_le_mul (by exact_mod_cast hI1) (by exact_mod_cast hI2)
          (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      rw [← mul_assoc]
      refine (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq ?_
      rw [show ((K₁ * K₂ : ℕ) : ℝ) * (C_pt * B * ((K₁ * K₂ : ℕ) : ℝ) ^ ((11 : ℝ) / 20)) =
        C_pt * B * (((K₁ * K₂ : ℕ) : ℝ) ^ (1 : ℝ) * ((K₁ * K₂ : ℕ) : ℝ) ^ ((11 : ℝ) / 20)) by
          rw [Real.rpow_one]; ring, ← Real.rpow_add hK12_pos]; norm_num
    refine (pow_le_pow_left₀ (abs_nonneg _) hsum_le (2 * j)).trans_eq ?_
    rw [mul_pow, mul_pow, ← Real.rpow_mul_natCast hK12_pos.le]; congr 1; congr 1; push_cast; ring
  have hP_card : (((Finset.Icc 1 A).filter Nat.Prime).filter (· < z)).card ≤ z :=
    (card_le_card fun p hp ↦ mem_range.mpr (mem_filter.mp hp).2).trans_eq (card_range z)
  have hAK_rpow : ((K₁ * K₂ : ℕ) : ℝ) ^ ((21 : ℝ) * (j : ℝ) / 10) ≤ (A : ℝ) ^ ((21 : ℝ) / 40) := by
    have hpow : ((K₁ * K₂ : ℕ) : ℝ) ^ ((4 * j : ℕ) : ℝ) ≤ (A : ℝ) := by
      rw [Real.rpow_natCast]; exact_mod_cast hAK
    calc _ = (((K₁ * K₂ : ℕ) : ℝ) ^ ((4 * j : ℕ) : ℝ)) ^ ((21 : ℝ) / 40) := by
            rw [← Real.rpow_mul hK12_pos.le]; congr 1; push_cast; ring
      _ ≤ (A : ℝ) ^ ((21 : ℝ) / 40) := Real.rpow_le_rpow (by positivity) hpow (by norm_num)
  have hA_log : (A : ℝ) ^ ((23 : ℝ) / 40) ≤ (40 / 17) * ((A : ℝ) / Real.log (A : ℝ)) := by
    have hlog := Real.log_le_rpow_div hA0.le (by norm_num : (0 : ℝ) < 17 / 40)
    have h2317 : (A : ℝ) ^ ((23 : ℝ) / 40) * (A : ℝ) ^ ((17 : ℝ) / 40) = (A : ℝ) := by
      rw [← Real.rpow_add hA0]; norm_num
    rw [← mul_div_assoc, le_div_iff₀ hlogA_pos]
    calc _ ≤ (A : ℝ) ^ ((23 : ℝ) / 40) * ((A : ℝ) ^ ((17 : ℝ) / 40) / (17 / 40)) := by gcongr
      _ = 40 / 17 * (A : ℝ) := by rw [← mul_div_assoc, h2317]; ring
  calc _ ≤ (z : ℝ) * (C_pt ^ (2 * j) * B ^ (2 * j) *
          ((K₁ * K₂ : ℕ) : ℝ) ^ ((31 : ℝ) * (j : ℝ) / 10)) :=
        (sum_le_sum fun p _ ↦ hinner p).trans (by
          rw [sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hP_card) (by positivity))
    _ ≤ (A : ℝ) ^ ((1 : ℝ) / 20) * (C_pt ^ (2 * j) * B ^ (2 * j) *
          (((K₁ * K₂ : ℕ) : ℝ) ^ (j : ℝ) * (A : ℝ) ^ ((21 : ℝ) / 40))) := by
        rw [show ((K₁ * K₂ : ℕ) : ℝ) ^ ((31 : ℝ) * (j : ℝ) / 10) =
          ((K₁ * K₂ : ℕ) : ℝ) ^ (j : ℝ) * ((K₁ * K₂ : ℕ) : ℝ) ^ ((21 : ℝ) * (j : ℝ) / 10) from by
            rw [← Real.rpow_add hK12_pos]; congr 1; ring]
        gcongr
    _ = C_pt ^ (2 * j) * (A : ℝ) ^ ((23 : ℝ) / 40) *
          ((K₁ * K₂ : ℕ) : ℝ) ^ (j : ℝ) * B ^ (2 * j) := by
        have hsum : (A : ℝ) ^ ((1 : ℝ) / 20) * (A : ℝ) ^ ((21 : ℝ) / 40) =
            (A : ℝ) ^ ((23 : ℝ) / 40) := by rw [← Real.rpow_add hA0]; norm_num
        linear_combination C_pt ^ (2 * j) * B ^ (2 * j) * ((K₁ * K₂ : ℕ) : ℝ) ^ (j : ℝ) * hsum
    _ ≤ C_pt ^ (2 * j) * ((40 / 17) * ((A : ℝ) / Real.log (A : ℝ))) *
          ((K₁ * K₂ : ℕ) : ℝ) ^ (j : ℝ) * B ^ (2 * j) := by gcongr
    _ = _ := by ring

private lemma prime_moment_fiber_sum_le (j : ℕ) (hj : 1 ≤ j) {ε : ℝ} (hε : 0 < ε) :
    ∃ C_fib : ℝ, 0 < C_fib ∧ ∀ {K₁ K₂ : ℕ}, 1 ≤ K₁ → 1 ≤ K₂ →
      let r := 2 * j
      let ε' := ε / (20 * (j : ℝ) ^ 2 + 10 * (j : ℝ) + 1)
      let I₁ := (Finset.Ico K₁ (2 * K₁)).filter (cubefullPart · ≤ 27)
      let I₂ := (Finset.Ico K₂ (2 * K₂)).filter Squarefree
      let P_idx := Fintype.piFinset (fun _ : Fin r ↦ I₁ ×ˢ I₂)
      ∑ p ∈ P_idx,
        (∏ i : Fin r, ((cubefullPart (p i).1 * cubefullPart (p i).2 : ℕ) : ℝ) ^ ((1 : ℝ) / 2) *
          (((p i).1 * (p i).2 : ℕ) : ℝ) ^ ((1 : ℝ) / 2 + ε')) /
          (((∏ q ∈ (∏ i : Fin r, (p i).1 * (p i).2).primeFactors.filter
              ((∏ i : Fin r, (p i).1 * (p i).2).factorization · = 1), q) *
            (∏ q ∈ (∏ i : Fin r, (p i).1 * (p i).2).primeFactors.filter
              (2 ≤ (∏ i : Fin r, (p i).1 * (p i).2).factorization ·), q) : ℕ) : ℝ) ≤
        C_fib * ((K₁ * K₂ : ℕ) : ℝ) ^ ((j : ℝ) + ε) := by
  set r := 2 * j; set ε' := ε / (20 * (j : ℝ) ^ 2 + 10 * (j : ℝ) + 1)
  have hε' : 0 < ε' := by positivity
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  obtain ⟨C_div, hCdiv_pos, hCdiv⟩ := TauCeti.exists_pos_card_divisors_le_rpow hε'
  obtain ⟨C_sm, hCsm_pos, hCsm⟩ := exists_pos_card_radicalSmoothIcc_le hε'
  have hsumm : Summable (fun n : ℕ ↦ ((n : ℝ) ^ (1 + 2 * (r : ℝ) * ε'))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by linarith [mul_pos (mul_pos two_pos hr_pos) hε'])
  set S_zeta : ℝ := ∑' n : ℕ, ((n : ℝ) ^ (1 + 2 * (r : ℝ) * ε'))⁻¹
  have hS_zeta_ge : 1 ≤ S_zeta := by
    simpa [S_zeta] using hsumm.sum_le_tsum ({1} : Finset ℕ) (fun _ _ ↦ by positivity)
  set K_f : ℝ := 6 ^ r * (C_div * C_sm) ^ (2 * r)
  set C_fib : ℝ := K_f * (1 + (r : ℝ) * ε'⁻¹) * S_zeta * (4 : ℝ) ^ ((j : ℝ) + ε)
  refine ⟨C_fib, by positivity, fun {K₁ K₂} hK₁ hK₂ ↦ ?_⟩
  dsimp only
  set I₁ := (Finset.Ico K₁ (2 * K₁)).filter (cubefullPart · ≤ 27)
  set I₂ := (Finset.Ico K₂ (2 * K₂)).filter Squarefree
  set P_idx := Fintype.piFinset (fun _ : Fin r ↦ I₁ ×ˢ I₂)
  set X := 4 * K₁ * K₂; set H₁ := X ^ r; set H₂ := X ^ j
  have hX1 : 1 ≤ X := Nat.succ_le_of_lt (mul_pos (mul_pos (by decide) hK₁) hK₂)
  have hH₁1 : 1 ≤ H₁ := Nat.one_le_pow _ _ hX1; have hH₂1 : 1 ≤ H₂ := Nat.one_le_pow _ _ hX1
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX1
  have hX_pos : (0 : ℝ) < (X : ℝ) := by positivity
  let M_of : (Fin r → ℕ × ℕ) → ℕ := fun p ↦ ∏ i : Fin r, (p i).1 * (p i).2
  let M₁_of : (Fin r → ℕ × ℕ) → ℕ := fun p ↦
    ∏ q ∈ (M_of p).primeFactors.filter ((M_of p).factorization · = 1), q
  let R_of : (Fin r → ℕ × ℕ) → ℕ := fun p ↦
    ∏ q ∈ (M_of p).primeFactors.filter (2 ≤ (M_of p).factorization ·), q
  have hbd : ∀ p ∈ P_idx, ∀ i : Fin r, 1 ≤ (p i).1 ∧ (p i).1 ≤ X ∧ 1 ≤ (p i).2 ∧ (p i).2 ≤ X ∧
      1 ≤ (p i).1 * (p i).2 ∧ (p i).1 * (p i).2 ≤ X := fun p hp i ↦ by
    have hi := mem_product.mp ((Fintype.mem_piFinset.mp hp) i)
    have h1 := mem_Ico.mp (mem_filter.mp hi.1).1; have h2 := mem_Ico.mp (mem_filter.mp hi.2).1
    exact ⟨hK₁.trans h1.1, by dsimp only [X]; nlinarith, hK₂.trans h2.1,
      by dsimp only [X]; nlinarith, Nat.succ_le_of_lt (mul_pos (by omega) (by omega)),
      by dsimp only [X]; nlinarith⟩
  have hM_le : ∀ p ∈ P_idx, 1 ≤ M_of p ∧ M_of p ≤ H₁ := fun p hp ↦
    ⟨Nat.succ_le_of_lt (Finset.prod_pos fun i _ ↦ (hbd p hp i).2.2.2.2.1),
      (Finset.prod_le_prod fun i _ ↦ (hbd p hp i).2.2.2.2.2).trans_eq
        (by rw [prod_const, card_univ, Fintype.card_fin])⟩
  have hnum_le : ∀ p ∈ P_idx,
      (∏ i : Fin r, ((cubefullPart (p i).1 * cubefullPart (p i).2 : ℕ) : ℝ) ^ ((1 : ℝ) / 2) *
        (((p i).1 * (p i).2 : ℕ) : ℝ) ^ ((1 : ℝ) / 2 + ε')) ≤
      (6 : ℝ) ^ r * (X : ℝ) ^ ((j : ℝ) + 2 * (j : ℝ) * ε') := fun p hp ↦ by
    calc (∏ i : Fin r, ((cubefullPart (p i).1 * cubefullPart (p i).2 : ℕ) : ℝ) ^ ((1 : ℝ) / 2) *
            (((p i).1 * (p i).2 : ℕ) : ℝ) ^ ((1 : ℝ) / 2 + ε'))
        ≤ ∏ _i : Fin r, (6 : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 2 + ε') :=
          Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦ by
            have hi := mem_product.mp ((Fintype.mem_piFinset.mp hp) i)
            have hc1 :
                ((cubefullPart (p i).1 * cubefullPart (p i).2 : ℕ) : ℝ) ^ ((1 : ℝ) / 2) ≤ 6 := by
              rw [cubefullPart_eq_one_of_squarefree (mem_filter.mp hi.2).2, mul_one]
              refine nonneg_le_nonneg_of_sq_le_sq (by norm_num) ?_
              rw [← sq, ← sq, ← Real.rpow_mul_natCast (Nat.cast_nonneg _)]; norm_num
              exact (Nat.cast_le.mpr (mem_filter.mp hi.1).2).trans (by norm_num)
            have h2 : (((p i).1 * (p i).2 : ℕ) : ℝ) ^ ((1 : ℝ) / 2 + ε') ≤
                (X : ℝ) ^ ((1 : ℝ) / 2 + ε') :=
              Real.rpow_le_rpow (Nat.cast_nonneg _)
                (by exact_mod_cast (hbd p hp i).2.2.2.2.2 : (((p i).1 * (p i).2 : ℕ) : ℝ) ≤ (X : ℝ))
                (by positivity)
            exact mul_le_mul hc1 h2 (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by norm_num)
      _ = (6 : ℝ) ^ r * (X : ℝ) ^ ((j : ℝ) + 2 * (j : ℝ) * ε') := by
          rw [prod_const, card_univ, Fintype.card_fin, mul_pow, ← Real.rpow_mul_natCast hX_pos.le,
            show ((1 : ℝ) / 2 + ε') * (r : ℕ) = (j : ℝ) + 2 * (j : ℝ) * ε' by
              dsimp only [r]; push_cast; ring]
  have hmaps : ∀ p ∈ P_idx, (M₁_of p, R_of p) ∈ Finset.Icc 1 H₁ ×ˢ Finset.Icc 1 H₂ :=
    fun p hp ↦ by
      have hM0 : M_of p ≠ 0 := Nat.ne_of_gt (hM_le p hp).1
      have hM1_pos : 1 ≤ M₁_of p := Nat.succ_le_of_lt (Finset.prod_pos fun q hq ↦
        (Nat.prime_of_mem_primeFactors (filter_subset _ _ hq)).pos)
      have hR_pos : 1 ≤ R_of p := Nat.succ_le_of_lt (Finset.prod_pos fun q hq ↦
        (Nat.prime_of_mem_primeFactors (filter_subset _ _ hq)).pos)
      have hdvd_M : M₁_of p * R_of p ^ 2 ∣ M_of p := by
        rw [← Nat.factorization_le_iff_dvd
          (mul_ne_zero (Nat.ne_of_gt hM1_pos) (pow_ne_zero 2 (Nat.ne_of_gt hR_pos))) hM0]
        intro q
        rw [Nat.factorization_mul (Nat.ne_of_gt hM1_pos) (pow_ne_zero 2 (Nat.ne_of_gt hR_pos)),
          Nat.factorization_pow, Finsupp.coe_add, Pi.add_apply, Finsupp.coe_smul, Pi.smul_apply,
          smul_eq_mul, factorization_prod_primes (fun r hr ↦ Nat.prime_of_mem_primeFactors
            (filter_subset _ _ hr)), factorization_prod_primes (fun r hr ↦
            Nat.prime_of_mem_primeFactors (filter_subset _ _ hr))]
        simp only [mem_filter]; split_ifs <;> omega
      have hdvd := Nat.le_of_dvd (hM_le p hp).1 hdvd_M
      have hR_sq : R_of p ^ 2 ≤ H₂ ^ 2 :=
        (Nat.le_mul_of_pos_left _ hM1_pos).trans (hdvd.trans ((hM_le p hp).2.trans_eq
          (by dsimp only [H₁, H₂, r]; rw [← pow_mul, mul_comm j 2])))
      have hR_le : R_of p ≤ H₂ := by
        by_contra! hgt; have := Nat.pow_lt_pow_left hgt (by decide : 2 ≠ 0); omega
      rw [mem_product, mem_Icc, mem_Icc]
      exact ⟨⟨hM1_pos, (Nat.le_mul_of_pos_right _ (pow_pos hR_pos 2)).trans
        (hdvd.trans (hM_le p hp).2)⟩, ⟨hR_pos, hR_le⟩⟩
  have hfib_le : ∀ M₁ ∈ Finset.Icc 1 H₁, ∀ R ∈ Finset.Icc 1 H₂,
      ((P_idx.filter (fun p ↦ (M₁_of p, R_of p) = (M₁, R))).card : ℝ) ≤
        (C_div * C_sm) ^ (2 * r) * (R : ℝ) ^ (2 * (r : ℝ) * ε') *
          (X : ℝ) ^ ((2 * (j : ℝ) + 1) * (2 * (r : ℝ)) * ε') := by
    intro M₁ hM₁ R hR
    have hM₁1 := (mem_Icc.mp hM₁).1; have hM₁_le := (mem_Icc.mp hM₁).2
    have hR1 := (mem_Icc.mp hR).1
    let Φ : (Fin r → ℕ × ℕ) → Fin r → (ℕ × ℕ) × (ℕ × ℕ) := fun p i ↦
      ((Nat.radicalCoprimePart R (p i).1, Nat.radicalPart R (p i).1),
        (Nat.radicalCoprimePart R (p i).2, Nat.radicalPart R (p i).2))
    set S_f := M₁.divisors ×ˢ Nat.radicalSmoothIcc R X
    set T_fib := Fintype.piFinset fun _ : Fin r ↦ S_f ×ˢ S_f
    have hcard_le := Finset.card_le_card_of_injOn Φ
      (s := P_idx.filter (fun p ↦ (M₁_of p, R_of p) = (M₁, R))) (t := T_fib) (fun p hp ↦ by
        obtain ⟨hpP, hfib⟩ := mem_filter.mp (mem_coe.mp hp)
        have hM1_eq : M₁_of p = M₁ := congrArg Prod.fst hfib
        have hR_eq : R_of p = R := congrArg Prod.snd hfib
        have hpart (x : ℕ) (hx1 : 1 ≤ x) (hxX : x ≤ X) (hxM : x ∣ M_of p) :
            (Nat.radicalCoprimePart R x, Nat.radicalPart R x) ∈ S_f := by
          refine mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨?_, by omega⟩,
            Nat.mem_radicalSmoothIcc.mpr ⟨⟨Nat.radicalPart_pos R x,
              (Nat.le_of_dvd hx1 (Nat.radicalPart_dvd R x)).trans hxX⟩,
              Nat.isRadicalSmooth_radicalPart R x⟩⟩
          set u := Nat.radicalCoprimePart R x; have hu0 := (Nat.radicalCoprimePart_pos R x).ne'
          rw [← hM1_eq, ← Nat.factorization_le_iff_dvd hu0 (Finset.prod_pos fun q hq ↦
            (Nat.prime_of_mem_primeFactors (filter_subset _ _ hq)).pos).ne']
          intro q; by_cases hq_pr : q.Prime
          · by_cases hqu : q ∣ u
            · have hqM : q ∣ M_of p := hqu.trans ((Nat.radicalCoprimePart_dvd R x).trans hxM)
              have hnqR : ¬ q ∣ R := fun hqR ↦ hq_pr.not_dvd_one
                ((Nat.coprime_radicalCoprimePart R x).gcd_eq_one ▸ Nat.dvd_gcd hqu hqR)
              have hq_pf : q ∈ (M_of p).primeFactors :=
                Nat.mem_primeFactors.mpr ⟨hq_pr, hqM, Nat.ne_of_gt (hM_le p hpP).1⟩
              have hfac_lt : (M_of p).factorization q < 2 := by
                by_contra! h2
                exact hnqR (hR_eq ▸ Finset.dvd_prod_of_mem _ (mem_filter.mpr ⟨hq_pf, h2⟩))
              have hfac1 : (M_of p).factorization q = 1 := by
                have := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp
                  (Nat.support_factorization (M_of p) ▸ hq_pf)); omega
              have hu_le : u.factorization q ≤ (M_of p).factorization q :=
                (Nat.factorization_le_iff_dvd hu0 (Nat.ne_of_gt (hM_le p hpP).1)).mpr
                  ((Nat.radicalCoprimePart_dvd R x).trans hxM) q
              rw [factorization_prod_primes (fun r hr ↦ Nat.prime_of_mem_primeFactors
                (filter_subset _ _ hr)), ite_eq_left_iff.mpr fun h ↦
                absurd (mem_filter.mpr ⟨hq_pf, hfac1⟩) h]
              exact hu_le.trans hfac1.le
            · rw [Nat.factorization_eq_zero_of_not_dvd hqu]; exact Nat.zero_le _
          · rw [Nat.factorization_eq_zero_of_not_prime u hq_pr]; exact Nat.zero_le _
        exact mem_coe.mpr (Fintype.mem_piFinset.mpr fun i ↦ mem_product.mpr
          ⟨hpart (p i).1 (hbd p hpP i).1 (hbd p hpP i).2.1
            ((dvd_mul_right _ _).trans (Finset.dvd_prod_of_mem _ (mem_univ i))),
            hpart (p i).2 (hbd p hpP i).2.2.1 (hbd p hpP i).2.2.2.1
            ((dvd_mul_left _ _).trans (Finset.dvd_prod_of_mem _ (mem_univ i)))⟩))
      (fun p₁ hp₁ p₂ hp₂ heq ↦ funext fun i ↦ by
        have h1 := (mem_filter.mp (mem_coe.mp hp₁)).1; have h2 := (mem_filter.mp (mem_coe.mp hp₂)).1
        have hi := congrFun heq i
        have hp1 := Nat.radicalPart_mul_radicalCoprimePart R (Nat.ne_of_gt (hbd p₁ h1 i).1)
        have hp2 := Nat.radicalPart_mul_radicalCoprimePart R (Nat.ne_of_gt (hbd p₂ h2 i).1)
        have hq1 := Nat.radicalPart_mul_radicalCoprimePart R (Nat.ne_of_gt (hbd p₁ h1 i).2.2.1)
        have hq2 := Nat.radicalPart_mul_radicalCoprimePart R (Nat.ne_of_gt (hbd p₂ h2 i).2.2.1)
        have heq1a : R.radicalCoprimePart (p₁ i).1 = R.radicalCoprimePart (p₂ i).1 :=
          congrArg (fun x ↦ x.1.1) hi
        have heq1b : R.radicalPart (p₁ i).1 = R.radicalPart (p₂ i).1 :=
          congrArg (fun x ↦ x.1.2) hi
        have heq2a : R.radicalCoprimePart (p₁ i).2 = R.radicalCoprimePart (p₂ i).2 :=
          congrArg (fun x ↦ x.2.1) hi
        have heq2b : R.radicalPart (p₁ i).2 = R.radicalPart (p₂ i).2 :=
          congrArg (fun x ↦ x.2.2) hi
        exact Prod.ext (by rw [← hp1, ← hp2, heq1a, heq1b]) (by rw [← hq1, ← hq2, heq2a, heq2b]))
    have hSf_le : (S_f.card : ℝ) ≤
        (C_div * C_sm) * (R : ℝ) ^ ε' * (X : ℝ) ^ ((2 * (j : ℝ) + 1) * ε') := by
      have hM₁_rpow : (M₁ : ℝ) ^ ε' ≤ (X : ℝ) ^ (2 * (j : ℝ) * ε') :=
        (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hM₁_le : (M₁ : ℝ) ≤ (H₁ : ℝ))
          hε'.le).trans_eq (by
          dsimp only [H₁, r]; rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]
          congr 1; push_cast; ring)
      have hadd : (X : ℝ) ^ (2 * (j : ℝ) * ε') * (X : ℝ) ^ ε' =
          (X : ℝ) ^ ((2 * (j : ℝ) + 1) * ε') := by
        rw [← Real.rpow_add hX_pos]; congr 1; ring
      dsimp only [S_f]; rw [card_product, Nat.cast_mul]
      calc _ ≤ (C_div * (X : ℝ) ^ (2 * (j : ℝ) * ε')) * (C_sm * (R : ℝ) ^ ε' * (X : ℝ) ^ ε') :=
            mul_le_mul ((hCdiv M₁).trans (mul_le_mul_of_nonneg_left hM₁_rpow hCdiv_pos.le))
              (hCsm R X hR1 hX1) (Nat.cast_nonneg _) (by positivity)
        _ = (C_div * C_sm) * (R : ℝ) ^ ε' * ((X : ℝ) ^ (2 * (j : ℝ) * ε') * (X : ℝ) ^ ε') := by ring
        _ = _ := by rw [hadd]
    calc ((P_idx.filter (fun p ↦ (M₁_of p, R_of p) = (M₁, R))).card : ℝ)
        ≤ (T_fib.card : ℝ) := by exact_mod_cast hcard_le
      _ = (S_f.card : ℝ) ^ (2 * r) := by
          dsimp only [T_fib]; rw [Fintype.card_piFinset_const, card_product]
          push_cast; rw [← sq, ← pow_mul]
      _ ≤ ((C_div * C_sm) * (R : ℝ) ^ ε' * (X : ℝ) ^ ((2 * (j : ℝ) + 1) * ε')) ^ (2 * r) :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hSf_le (2 * r)
      _ = _ := by
          rw [mul_pow, mul_pow, ← Real.rpow_mul_natCast (Nat.cast_nonneg R),
            ← Real.rpow_mul_natCast hX_pos.le]
          congr 1
          · congr 1; congr 1; push_cast; ring
          · congr 1; push_cast; ring
  have hM1_sum : ∑ M₁ ∈ Finset.Icc 1 H₁, (M₁ : ℝ)⁻¹ ≤ (1 + (r : ℝ) * ε'⁻¹) * (X : ℝ) ^ ε' := by
    have hlogH : Real.log (H₁ : ℝ) ≤ (r : ℝ) * ((X : ℝ) ^ ε' / ε') := by
      rw [show Real.log (H₁ : ℝ) = (r : ℝ) * Real.log (X : ℝ) by
        dsimp only [H₁]; rw [Nat.cast_pow, Real.log_pow]]
      exact mul_le_mul_of_nonneg_left (Real.log_le_rpow_div hX_pos.le hε') hr_pos.le
    have hlog : ∑ M₁ ∈ Finset.Icc 1 H₁, (M₁ : ℝ)⁻¹ ≤ 1 + (r : ℝ) * ((X : ℝ) ^ ε' / ε') := by
      linarith [sum_Icc_inv_le_one_add_log hH₁1, hlogH]
    have h1X : 1 ≤ (X : ℝ) ^ ε' := Real.one_le_rpow hX_ge1 hε'.le
    calc _ ≤ 1 + (r : ℝ) * ((X : ℝ) ^ ε' / ε') := hlog
      _ = 1 + (r : ℝ) * ε'⁻¹ * (X : ℝ) ^ ε' := by ring
      _ ≤ (X : ℝ) ^ ε' + (r : ℝ) * ε'⁻¹ * (X : ℝ) ^ ε' := by gcongr
      _ = (1 + (r : ℝ) * ε'⁻¹) * (X : ℝ) ^ ε' := by ring
  have hR_sum : ∑ R ∈ Finset.Icc 1 H₂, (R : ℝ) ^ (2 * (r : ℝ) * ε') * (R : ℝ)⁻¹ ≤
      (X : ℝ) ^ (4 * (j : ℝ) * (r : ℝ) * ε') * S_zeta := by
    refine (sum_le_sum fun R hR ↦ ?_).trans (by
      rw [← mul_sum]; exact mul_le_mul_of_nonneg_left
        (hsumm.sum_le_tsum (Finset.Icc 1 H₂) (fun _ _ ↦ by positivity)) (by positivity))
    have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (mem_Icc.mp hR).1
    have hR_H₂ : (R : ℝ) ^ (4 * (r : ℝ) * ε') ≤ (X : ℝ) ^ (4 * (j : ℝ) * (r : ℝ) * ε') :=
      (Real.rpow_le_rpow hR_pos.le (by exact_mod_cast (mem_Icc.mp hR).2 : (R : ℝ) ≤ (H₂ : ℝ))
        (by positivity)).trans_eq
        (by dsimp only [H₂]; rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]
            congr 1; ring)
    rw [show (R : ℝ) ^ (2 * (r : ℝ) * ε') * (R : ℝ)⁻¹ =
        (R : ℝ) ^ (4 * (r : ℝ) * ε') * ((R : ℝ) ^ (1 + 2 * (r : ℝ) * ε'))⁻¹ from by
      rw [← Real.rpow_neg_one (R : ℝ), ← Real.rpow_neg hR_pos.le,
        ← Real.rpow_add hR_pos, ← Real.rpow_add hR_pos]; congr 1; ring]
    exact mul_le_mul_of_nonneg_right hR_H₂ (by positivity)
  have hX_exp : (X : ℝ) ^ ((j : ℝ) + 2 * (j : ℝ) * ε') *
      (X : ℝ) ^ ((2 * (j : ℝ) + 1) * (2 * (r : ℝ)) * ε') *
      (X : ℝ) ^ ε' * (X : ℝ) ^ (4 * (j : ℝ) * (r : ℝ) * ε') ≤ (X : ℝ) ^ ((j : ℝ) + ε) := by
    rw [← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos]
    refine Real.rpow_le_rpow_of_exponent_le hX_ge1 ?_
    have hr_j : (r : ℝ) = 2 * (j : ℝ) := by dsimp only [r]; push_cast; ring
    have hj_ge1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    have hden_pos : (0 : ℝ) < 20 * (j : ℝ) ^ 2 + 10 * (j : ℝ) + 1 := by positivity
    have h16 : (16 * (j : ℝ) ^ 2 + 6 * (j : ℝ) + 1) * ε' ≤ ε := by
      dsimp only [ε']; rw [mul_div_assoc', div_le_iff₀ hden_pos]
      nlinarith [sq_nonneg ((j : ℝ) - 1)]
    calc _ = (j : ℝ) + (16 * (j : ℝ) ^ 2 + 6 * (j : ℝ) + 1) * ε' := by rw [hr_j]; ring
      _ ≤ (j : ℝ) + ε := by linarith
  rw [← Finset.sum_fiberwise_of_maps_to (s := P_idx) (t := Finset.Icc 1 H₁ ×ˢ Finset.Icc 1 H₂)
    (g := fun p ↦ (M₁_of p, R_of p)) hmaps]
  calc _ ≤ ∑ MR ∈ Finset.Icc 1 H₁ ×ˢ Finset.Icc 1 H₂,
          (K_f * (X : ℝ) ^ ((j : ℝ) + 2 * (j : ℝ) * ε') *
            (X : ℝ) ^ ((2 * (j : ℝ) + 1) * (2 * (r : ℝ)) * ε')) *
          ((MR.1 : ℝ)⁻¹ * ((MR.2 : ℝ) ^ (2 * (r : ℝ) * ε') * (MR.2 : ℝ)⁻¹)) := by
        refine sum_le_sum fun ⟨M₁, R⟩ hMR ↦ ?_
        have hsum_pt : ∑ p ∈ P_idx.filter (fun p ↦ (M₁_of p, R_of p) = (M₁, R)),
            (∏ i : Fin r, ((cubefullPart (p i).1 * cubefullPart (p i).2 : ℕ) : ℝ) ^ ((1 : ℝ) / 2) *
              (((p i).1 * (p i).2 : ℕ) : ℝ) ^ ((1 : ℝ) / 2 + ε')) / ((M₁_of p * R_of p : ℕ) : ℝ) ≤
            ((P_idx.filter (fun p ↦ (M₁_of p, R_of p) = (M₁, R))).card : ℝ) *
              (6 ^ r * (X : ℝ) ^ ((j : ℝ) + 2 * (j : ℝ) * ε') * ((M₁ : ℝ)⁻¹ * (R : ℝ)⁻¹)) := by
          refine (sum_le_sum fun p hp ↦ ?_).trans (by rw [sum_const, nsmul_eq_mul])
          have hfib := (mem_filter.mp hp).2
          rw [show M₁_of p = M₁ from congrArg Prod.fst hfib,
            show R_of p = R from congrArg Prod.snd hfib, div_eq_mul_inv, Nat.cast_mul, mul_inv]
          exact mul_le_mul_of_nonneg_right (hnum_le p (mem_filter.mp hp).1) (by positivity)
        refine hsum_pt.trans ((mul_le_mul_of_nonneg_right
          (hfib_le M₁ (mem_product.mp hMR).1 R (mem_product.mp hMR).2) (by positivity)).trans_eq ?_)
        dsimp only [K_f]; ring
    _ = K_f * (X : ℝ) ^ ((j : ℝ) + 2 * (j : ℝ) * ε') *
          (X : ℝ) ^ ((2 * (j : ℝ) + 1) * (2 * (r : ℝ)) * ε') *
          ((∑ M₁ ∈ Finset.Icc 1 H₁, (M₁ : ℝ)⁻¹) *
            ∑ R ∈ Finset.Icc 1 H₂, (R : ℝ) ^ (2 * (r : ℝ) * ε') * (R : ℝ)⁻¹) := by
        rw [sum_product, sum_mul_sum]; dsimp only; simp only [← Finset.mul_sum]
    _ ≤ K_f * (X : ℝ) ^ ((j : ℝ) + 2 * (j : ℝ) * ε') *
          (X : ℝ) ^ ((2 * (j : ℝ) + 1) * (2 * (r : ℝ)) * ε') *
          (((1 + (r : ℝ) * ε'⁻¹) * (X : ℝ) ^ ε') *
            ((X : ℝ) ^ (4 * (j : ℝ) * (r : ℝ) * ε') * S_zeta)) := by gcongr
    _ = K_f * (1 + (r : ℝ) * ε'⁻¹) * S_zeta *
          ((X : ℝ) ^ ((j : ℝ) + 2 * (j : ℝ) * ε') *
            (X : ℝ) ^ ((2 * (j : ℝ) + 1) * (2 * (r : ℝ)) * ε') *
            (X : ℝ) ^ ε' * (X : ℝ) ^ (4 * (j : ℝ) * (r : ℝ) * ε')) := by ring
    _ ≤ K_f * (1 + (r : ℝ) * ε'⁻¹) * S_zeta * (X : ℝ) ^ ((j : ℝ) + ε) := by gcongr
    _ = C_fib * ((K₁ * K₂ : ℕ) : ℝ) ^ ((j : ℝ) + ε) := by
        dsimp only [C_fib, X]
        rw [show ((4 * K₁ * K₂ : ℕ) : ℝ) = (4 : ℝ) * ((K₁ * K₂ : ℕ) : ℝ) by push_cast; ring,
          Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)]; ring

/-- Prime analogue of Lemma 3.8 (used for Remark 1.3 / H3): restricted $2j$-th moment bound for
general bilinear convolutions over primes $p \le A$ when $A \ge (K_1 K_2)^{4j}$. -/
theorem restricted_prime_moment_general_convolution (j : ℕ) (hj : 1 ≤ j)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {A K₁ K₂ : ℕ}, 2 ≤ A → 1 ≤ K₁ → 1 ≤ K₂ →
      (K₁ * K₂) ^ (4 * j) ≤ A → ∀ (β : ℕ → ℕ → ℝ) (B : ℝ),
        (∀ m n, (m ∉ Finset.Ico K₁ (2 * K₁) ∨ n ∉ Finset.Ico K₂ (2 * K₂)) → β m n = 0) →
        (∀ m n, |β m n| ≤ B) →
        (∑ p ∈ (Finset.Icc 1 A).filter Nat.Prime,
          |∑ m ∈ Finset.Ico K₁ (2 * K₁),
            ∑ n ∈ (Finset.Ico K₂ (2 * K₂)).filter Squarefree,
              β m n * normedLocalExpSum (p : ℤ) m * normedLocalExpSum (p : ℤ) n| ^ (2 * j)) ≤
          C * ((A : ℝ) / Real.log (A : ℝ)) * ((K₁ * K₂ : ℕ) : ℝ) ^ ((j : ℝ) + ε) * B ^ (2 * j) := by
  set r := 2 * j; set ε' := ε / (20 * (j : ℝ) ^ 2 + 10 * (j : ℝ) + 1)
  have hε' : 0 < ε' := by positivity
  obtain ⟨C_sm, hCsm_pos, hCsm⟩ := prime_moment_small_primes_le j hj
  obtain ⟨C_avg, hCavg_pos, hCavg⟩ := sum_selberg_prod_normedLocalExpSum_le (r := r) (by omega) hε'
  obtain ⟨c_sel, hcsel_pos, hcsel⟩ := exists_pos_mul_log_le_reciprocalDivisorSieve_selbergSum
  obtain ⟨C_fib, hCfib_pos, hCfib⟩ := prime_moment_fiber_sum_le j hj hε
  obtain ⟨φ, hφ_cd, _, hφ_tsupp, hφ_nn, hφ_le1, hφ_one, _, hφ_int_le, hφ_deriv⟩ :=
    Fourier.exists_smooth_unit_plateau
  obtain ⟨C_pois, hCpois_nn, hCpois⟩ := hφ_deriv 10
  set C₁ : ℝ := 2 ^ 40 * (2 ^ 64) ^ (2 * j)
  set C_main : ℝ := 160 * C_avg * C_fib / c_sel
  set C_err : ℝ := 16384 * C_pois * (4 : ℝ) ^ (24 * j)
  refine ⟨C₁ + C_sm + C_main + C_err, by positivity,
    fun {A K₁ K₂} hA hK₁ hK₂ hAK β B _ hB ↦ ?_⟩
  have hB0 : 0 ≤ B := (abs_nonneg (β 0 0)).trans (hB 0 0)
  have hA_pos : (0 : ℝ) < (A : ℝ) := by positivity
  have hlogA_pos : 0 < Real.log (A : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < A))
  have hA_log_ge1 : 1 ≤ (A : ℝ) / Real.log (A : ℝ) :=
    (one_le_div hlogA_pos).mpr ((Real.log_le_sub_one_of_pos hA_pos).trans (by linarith))
  have hK12_ge1 : 1 ≤ K₁ * K₂ := Nat.succ_le_of_lt (mul_pos hK₁ hK₂)
  have hK12_rpow_ge1 : (1 : ℝ) ≤ ((K₁ * K₂ : ℕ) : ℝ) ^ ((j : ℝ) + ε) :=
    Real.one_le_rpow (by exact_mod_cast hK12_ge1) (by positivity)
  have hK12_rpow_le : ((K₁ * K₂ : ℕ) : ℝ) ^ (j : ℝ) ≤ ((K₁ * K₂ : ℕ) : ℝ) ^ ((j : ℝ) + ε) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hK12_ge1) (by linarith)
  by_cases hA_big : 2 ^ 40 ≤ A
  · set z := Nat.floor ((A : ℝ) ^ ((1 : ℝ) / 20))
    have hz4 : 4 ≤ z := Nat.le_floor <| (show (4 : ℝ) = ((2 ^ 40 : ℕ) : ℝ) ^ ((1 : ℝ) / 20) by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num)]
      norm_num).trans_le
        (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hA_big) (by norm_num))
    have hz_le : (z : ℝ) ≤ (A : ℝ) ^ ((1 : ℝ) / 20) := Nat.floor_le (by positivity)
    set I₁ := (Finset.Ico K₁ (2 * K₁)).filter (cubefullPart · ≤ 27)
    set I₂ := (Finset.Ico K₂ (2 * K₂)).filter Squarefree
    let Q : ℤ → ℝ := fun a ↦ ∑ m ∈ I₁, ∑ n ∈ I₂,
      β m n * normedLocalExpSum a m * normedLocalExpSum a n
    have hprime_eq : ∀ p ∈ (Finset.Icc 1 A).filter Nat.Prime,
        (∑ m ∈ Finset.Ico K₁ (2 * K₁), ∑ n ∈ I₂,
          β m n * normedLocalExpSum (p : ℤ) m * normedLocalExpSum (p : ℤ) n) = Q (p : ℤ) := by
      intro p hp; have hp_pr := (mem_filter.mp hp).2
      have hp_S1 : (p : ℤ) ∈ nearlySquarefreeSet (1 : ℕ) := by
        rw [Nat.cast_one, natCast_mem_nearlySquarefreeSet_one_iff]
        exact ⟨hp_pr.pos, hp_pr.squarefree⟩
      dsimp only [Q, I₁]; rw [Finset.sum_filter]; refine sum_congr rfl fun m hm ↦ ?_
      split_ifs with hm27; · rfl
      refine sum_eq_zero fun n _ ↦ ?_
      have hm0 : normedLocalExpSum (p : ℤ) m = 0 := by
        by_contra hne
        have hmem := mem_nearlyCubefullSet_of_localExpSum_ne_zero (D := 1) le_rfl
          (hK₁.trans (mem_Ico.mp hm).1) hp_S1
          (fun h0 ↦ hne (by rw [normedLocalExpSum_def, h0, mul_zero]))
        rw [mem_nearlyCubefullSet_iff, Int.natAbs_natCast, Nat.cast_one, Real.one_rpow,
          mul_one] at hmem
        exact hm27 (by exact_mod_cast hmem.2)
      rw [hm0, mul_zero, zero_mul]
    rw [sum_congr rfl fun p hp ↦ by rw [hprime_eq p hp],
      ← sum_filter_add_sum_filter_not ((Finset.Icc 1 A).filter Nat.Prime) (· < z)]
    have hsmall : ∑ p ∈ ((Finset.Icc 1 A).filter Nat.Prime).filter (· < z), |Q (p : ℤ)| ^ r ≤
        C_sm * ((A : ℝ) / Real.log (A : ℝ)) * ((K₁ * K₂ : ℕ) : ℝ) ^ ((j : ℝ) + ε) * B ^ r := by
      refine (hCsm hA hK₁ hK₂ hAK (by omega) hz_le β B hB).trans ?_; gcongr
    set S_odd := (Finset.range z).filter (fun q ↦ q.Prime ∧ q ≠ 2)
    set P_sieve := ∏ q ∈ S_odd, q
    have hS_odd_pr : ∀ q ∈ S_odd, q.Prime := fun q hq ↦ (mem_filter.mp hq).2.1
    have hP_sq : Squarefree P_sieve := squarefree_prod_primes hS_odd_pr
    have hP2 : ¬ 2 ∣ P_sieve := fun h ↦
      (mem_filter.mp (mem_of_prime_dvd_prod hS_odd_pr Nat.prime_two h)).2.2 rfl
    set s := reciprocalDivisorSieve P_sieve hP_sq
    set P_z := P_sieve.divisors.filter (· ≤ z)
    set P_large := ((Finset.Icc 1 A).filter Nat.Prime).filter (fun p ↦ ¬ p < z)
    have hS_pos : 0 < s.selbergSum z := by
      have hz_ge : (A : ℝ) ^ ((1 : ℝ) / 20) / 2 ≤ (z : ℝ) := by
        have := Nat.lt_floor_add_one ((A : ℝ) ^ ((1 : ℝ) / 20))
        have : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast (by omega : 1 ≤ z)
        linarith
      have hlogz : (1 / 40 : ℝ) * Real.log (A : ℝ) ≤ Real.log (z : ℝ) := by
        have h1 := Real.log_le_log (by positivity) hz_ge
        have h2 : Real.log (2 : ℝ) ≤ (1 / 40 : ℝ) * Real.log (A : ℝ) := by
          have hlogA_big := Real.log_le_log (by positivity : (0 : ℝ) < ((2 ^ 40 : ℕ) : ℝ))
            (by exact_mod_cast hA_big : ((2 ^ 40 : ℕ) : ℝ) ≤ (A : ℝ))
          rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Nat.cast_ofNat] at hlogA_big; linarith
        rw [Real.log_div (by positivity) (by norm_num), Real.log_rpow hA_pos] at h1; linarith
      have hS_ge : (c_sel / 40) * Real.log (A : ℝ) ≤ s.selbergSum z := by
        calc (c_sel / 40) * Real.log (A : ℝ) = c_sel * ((1 / 40 : ℝ) * Real.log (A : ℝ)) := by ring
          _ ≤ c_sel * Real.log (z : ℝ) := mul_le_mul_of_nonneg_left hlogz hcsel_pos.le
          _ ≤ s.selbergSum z := hcsel hP_sq hP2 (by omega) fun q hq hqz hq2 ↦
                Finset.dvd_prod_of_mem _ (mem_filter.mpr ⟨mem_range.mpr hqz, hq, hq2⟩)
      exact lt_of_lt_of_le (by positivity) hS_ge
    have hS_inv_le : (s.selbergSum z)⁻¹ ≤ (40 / c_sel) / Real.log (A : ℝ) := by
      have hz_ge : (A : ℝ) ^ ((1 : ℝ) / 20) / 2 ≤ (z : ℝ) := by
        have := Nat.lt_floor_add_one ((A : ℝ) ^ ((1 : ℝ) / 20))
        have : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast (by omega : 1 ≤ z)
        linarith
      have hlogz : (1 / 40 : ℝ) * Real.log (A : ℝ) ≤ Real.log (z : ℝ) := by
        have h1 := Real.log_le_log (by positivity) hz_ge
        have h2 : Real.log (2 : ℝ) ≤ (1 / 40 : ℝ) * Real.log (A : ℝ) := by
          have hlogA_big := Real.log_le_log (by positivity : (0 : ℝ) < ((2 ^ 40 : ℕ) : ℝ))
            (by exact_mod_cast hA_big : ((2 ^ 40 : ℕ) : ℝ) ≤ (A : ℝ))
          rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Nat.cast_ofNat] at hlogA_big; linarith
        rw [Real.log_div (by positivity) (by norm_num), Real.log_rpow hA_pos] at h1; linarith
      have hS_ge : (c_sel / 40) * Real.log (A : ℝ) ≤ s.selbergSum z := by
        calc (c_sel / 40) * Real.log (A : ℝ) = c_sel * ((1 / 40 : ℝ) * Real.log (A : ℝ)) := by ring
          _ ≤ c_sel * Real.log (z : ℝ) := mul_le_mul_of_nonneg_left hlogz hcsel_pos.le
          _ ≤ s.selbergSum z := hcsel hP_sq hP2 (by omega) fun q hq hqz hq2 ↦
                Finset.dvd_prod_of_mem _ (mem_filter.mpr ⟨mem_range.mpr hqz, hq, hq2⟩)
      rw [le_div_iff₀ hlogA_pos, inv_mul_le_iff₀ hS_pos]
      calc Real.log (A : ℝ) = (40 / c_sel) * ((c_sel / 40) * Real.log (A : ℝ)) := by
            field_simp [hcsel_pos.ne']
        _ ≤ (40 / c_sel) * s.selbergSum z := mul_le_mul_of_nonneg_left hS_ge (by positivity)
        _ = s.selbergSum z * (40 / c_sel) := mul_comm _ _
    have hlarge_maj : ∑ p ∈ P_large, |Q (p : ℤ)| ^ r ≤
        ∑ a ∈ Finset.Icc (-(2 * A : ℤ)) (2 * A),
          φ ((a : ℝ) / (A : ℝ)) * (∑ d ∈ P_z, if (d : ℤ) ∣ a then s.selbergWeight z d else 0) ^ 2 *
            (Q a) ^ r := by
      have hterm_eq : ∀ p ∈ P_large, |Q (p : ℤ)| ^ r =
          φ (((p : ℤ) : ℝ) / (A : ℝ)) *
            (∑ d ∈ P_z, if (d : ℤ) ∣ (p : ℤ) then s.selbergWeight z d else 0) ^ 2 *
            (Q (p : ℤ)) ^ r := fun p hp ↦ by
        have hpI := (mem_filter.mp (mem_filter.mp hp).1).1
        have hp_pr := (mem_filter.mp (mem_filter.mp hp).1).2
        have hzp : z ≤ p := Nat.le_of_not_lt (mem_filter.mp hp).2
        have hφ1 : φ (((p : ℤ) : ℝ) / (A : ℝ)) = 1 := hφ_one _ ⟨by
          have : (0 : ℝ) ≤ ((p : ℤ) : ℝ) / (A : ℝ) := by positivity
          linarith, (div_le_one hA_pos).mpr (by exact_mod_cast (mem_Icc.mp hpI).2)⟩
        have hcop_pP : Nat.Coprime p P_sieve := prod_primes_coprime_of_notMem hS_odd_pr hp_pr
          fun h ↦ by linarith [mem_range.mp (mem_filter.mp h).1]
        have hs1 : (∑ d ∈ P_z, if (d : ℤ) ∣ (p : ℤ) then s.selbergWeight z d else 0) = 1 := by
          have h1P : 1 ∈ P_z := mem_filter.mpr ⟨Nat.one_mem_divisors.mpr hP_sq.ne_zero, by omega⟩
          rw [← Finset.add_sum_erase _ _ h1P,
            ite_eq_left_iff.mpr fun h ↦ absurd (Int.natCast_dvd_natCast.mpr (one_dvd p)) h,
            s.selbergWeight_one (by omega),
            sum_eq_zero fun d hd ↦ ite_eq_right_iff.mpr fun hdp ↦
              absurd (Nat.dvd_one.mp (hcop_pP.gcd_eq_one ▸ Nat.dvd_gcd
                (Int.natCast_dvd_natCast.mp hdp)
                (Nat.dvd_of_mem_divisors (mem_filter.mp (mem_erase.mp hd).2).1)))
                (mem_erase.mp hd).1,
            add_zero]
        rw [hφ1, hs1, one_pow, one_mul, one_mul, Even.pow_abs (even_two_mul j)]
      rw [sum_congr rfl hterm_eq, ← Finset.sum_image
        (f := fun a : ℤ ↦ φ ((a : ℝ) / (A : ℝ)) *
          (∑ d ∈ P_z, if (d : ℤ) ∣ a then s.selbergWeight z d else 0) ^ 2 * (Q a) ^ r)
        (g := (Nat.cast : ℕ → ℤ)) (fun _ _ _ _ h ↦ Nat.cast_injective h)]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun a ha ↦ ?_) fun a _ _ ↦
        mul_nonneg (mul_nonneg (hφ_nn _) (sq_nonneg _)) (Even.pow_nonneg (even_two_mul j) _)
      obtain ⟨p, hp, rfl⟩ := mem_image.mp ha
      have hpI := mem_Icc.mp (mem_filter.mp (mem_filter.mp hp).1).1
      exact mem_Icc.mpr ⟨by omega, by omega⟩
    set P_idx := Fintype.piFinset (fun _ : Fin r ↦ I₁ ×ˢ I₂)
    let M_of : (Fin r → ℕ × ℕ) → ℕ := fun p ↦ ∏ i : Fin r, (p i).1 * (p i).2
    let T_of : (Fin r → ℕ × ℕ) → ℤ → ℝ := fun p a ↦
      ∏ i : Fin r, normedLocalExpSum a (p i).1 * normedLocalExpSum a (p i).2
    let MainT : (Fin r → ℕ × ℕ) → ℕ → ℕ → ℝ := fun p d₁ d₂ ↦
      s.selbergWeight z d₁ * s.selbergWeight z d₂ *
        (((d₁.lcm d₂ * M_of p : ℕ) : ℝ)⁻¹ *
          ∑ b ∈ (Finset.range (d₁.lcm d₂ * M_of p)).filter (d₁.lcm d₂ ∣ ·), T_of p (b : ℤ))
    let ErrT : (Fin r → ℕ × ℕ) → ℕ → ℕ → ℝ := fun p d₁ d₂ ↦
      s.selbergWeight z d₁ * s.selbergWeight z d₂ *
        ∑ b ∈ (Finset.range (d₁.lcm d₂ * M_of p)).filter (d₁.lcm d₂ ∣ ·),
          T_of p (b : ℤ) *
            ((∑ a ∈ (Finset.Icc (-(2 * A : ℤ)) (2 * A)).filter
                (· ≡ (b : ℤ) [ZMOD ((d₁.lcm d₂ * M_of p : ℕ) : ℤ)]), φ ((a : ℝ) / (A : ℝ))) -
              ((A : ℝ) / ((d₁.lcm d₂ * M_of p : ℕ) : ℝ)) * ∫ y, φ y)
    have hM_ge1 : ∀ p ∈ P_idx, 1 ≤ M_of p := fun p hp ↦
      Nat.succ_le_of_lt (Finset.prod_pos fun i _ ↦ by
        have hi := mem_product.mp ((Fintype.mem_piFinset.mp hp) i)
        exact mul_pos (hK₁.trans (mem_Ico.mp (mem_filter.mp hi.1).1).1)
          (hK₂.trans (mem_Ico.mp (mem_filter.mp hi.2).1).1))
    have hβ_prod : ∀ p : Fin r → ℕ × ℕ, |∏ i : Fin r, β (p i).1 (p i).2| ≤ B ^ r := fun p ↦ by
      rw [Finset.abs_prod]
      exact (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _)
        (fun i _ ↦ hB (p i).1 (p i).2)).trans_eq (by rw [prod_const, card_univ, Fintype.card_fin])
    have hexpand : ∑ a ∈ Finset.Icc (-(2 * A : ℤ)) (2 * A),
          φ ((a : ℝ) / (A : ℝ)) * (∑ d ∈ P_z, if (d : ℤ) ∣ a then s.selbergWeight z d else 0) ^ 2 *
            (Q a) ^ r =
        ((A : ℝ) * (∫ y, φ y)) * ∑ p ∈ P_idx, (∏ i : Fin r, β (p i).1 (p i).2) *
            ∑ d₁ ∈ P_z, ∑ d₂ ∈ P_z, MainT p d₁ d₂ +
          ∑ p ∈ P_idx, (∏ i : Fin r, β (p i).1 (p i).2) *
            ∑ d₁ ∈ P_z, ∑ d₂ ∈ P_z, ErrT p d₁ d₂ := by
      have hQ_pow (a : ℤ) : (Q a) ^ r =
          ∑ p ∈ P_idx, (∏ i : Fin r, β (p i).1 (p i).2) * T_of p a := by
        rw [show Q a = ∑ mn ∈ I₁ ×ˢ I₂,
          β mn.1 mn.2 * (normedLocalExpSum a mn.1 * normedLocalExpSum a mn.2) by
            dsimp only [Q]; rw [Finset.sum_product]
            exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring,
          Finset.sum_pow']
        refine sum_congr rfl fun p _ ↦ ?_
        dsimp only [T_of]; rw [← Finset.prod_mul_distrib]
      have hS_sq (a : ℤ) : (∑ d ∈ P_z, if (d : ℤ) ∣ a then s.selbergWeight z d else 0) ^ 2 =
          ∑ d₁ ∈ P_z, ∑ d₂ ∈ P_z, if ((d₁.lcm d₂ : ℕ) : ℤ) ∣ a then
            s.selbergWeight z d₁ * s.selbergWeight z d₂ else 0 := by
        rw [sq, Finset.sum_mul]; refine sum_congr rfl fun d₁ _ ↦ ?_
        rw [Finset.mul_sum]; refine sum_congr rfl fun d₂ _ ↦ ?_
        have hdvd : ((d₁ : ℤ) ∣ a ∧ (d₂ : ℤ) ∣ a) ↔ ((d₁.lcm d₂ : ℕ) : ℤ) ∣ a := by
          rw [Int.natCast_dvd, Int.natCast_dvd, Int.natCast_dvd, Nat.lcm_dvd_iff]
        by_cases h1 : (d₁ : ℤ) ∣ a <;> by_cases h2 : (d₂ : ℤ) ∣ a
        · have hl : ((d₁.lcm d₂ : ℕ) : ℤ) ∣ a := hdvd.mp ⟨h1, h2⟩
          simp [h1, h2, hl]
        · have hl : ¬ ((d₁.lcm d₂ : ℕ) : ℤ) ∣ a := fun h ↦ h2 (hdvd.mpr h).2
          simp [h1, h2, hl]
        · have hl : ¬ ((d₁.lcm d₂ : ℕ) : ℤ) ∣ a := fun h ↦ h1 (hdvd.mpr h).1
          simp [h1, h2, hl]
        · have hl : ¬ ((d₁.lcm d₂ : ℕ) : ℤ) ∣ a := fun h ↦ h1 (hdvd.mpr h).1
          simp [h1, h2, hl]
      have hrearr : ∑ a ∈ Finset.Icc (-(2 * A : ℤ)) (2 * A),
            φ ((a : ℝ) / (A : ℝ)) *
              (∑ d ∈ P_z, if (d : ℤ) ∣ a then s.selbergWeight z d else 0) ^ 2 * (Q a) ^ r =
          ∑ p ∈ P_idx, (∏ i : Fin r, β (p i).1 (p i).2) *
            ∑ d₁ ∈ P_z, ∑ d₂ ∈ P_z, (s.selbergWeight z d₁ * s.selbergWeight z d₂) *
              ∑ a ∈ Finset.Icc (-(2 * A : ℤ)) (2 * A),
                if ((d₁.lcm d₂ : ℕ) : ℤ) ∣ a then φ ((a : ℝ) / (A : ℝ)) * T_of p a else 0 := by
        simp_rw [hQ_pow, hS_sq, mul_sum, sum_mul]
        rw [Finset.sum_comm]; refine sum_congr rfl fun p _ ↦ ?_
        have hterm (a : ℤ) (d₁ d₂ : ℕ) :
            (φ ((a : ℝ) / (A : ℝ)) * if ((d₁.lcm d₂ : ℕ) : ℤ) ∣ a then
              s.selbergWeight z d₁ * s.selbergWeight z d₂ else 0) *
              ((∏ i : Fin r, β (p i).1 (p i).2) * T_of p a) =
            (∏ i : Fin r, β (p i).1 (p i).2) * ((s.selbergWeight z d₁ * s.selbergWeight z d₂) *
              (if ((d₁.lcm d₂ : ℕ) : ℤ) ∣ a then φ ((a : ℝ) / (A : ℝ)) * T_of p a else 0)) := by
          split_ifs <;> ring
        simp_rw [hterm, ← Finset.mul_sum]; congr 1
        rw [Finset.sum_comm]; refine sum_congr rfl fun d₁ _ ↦ ?_
        rw [Finset.sum_comm]; refine sum_congr rfl fun d₂ _ ↦ ?_
        rw [← Finset.mul_sum]
      rw [hrearr, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine sum_congr rfl fun p hp ↦ ?_
      rw [mul_left_comm ((A : ℝ) * ∫ y, φ y) (∏ i : Fin r, β (p i).1 (p i).2), ← mul_add]; congr 1
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]; refine sum_congr rfl fun d₁ hd₁ ↦ ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]; refine sum_congr rfl fun d₂ hd₂ ↦ ?_
      have hd1 : 1 ≤ d₁.lcm d₂ := Nat.pos_of_ne_zero (Nat.lcm_ne_zero
        (Nat.pos_of_mem_divisors (mem_filter.mp hd₁).1).ne'
        (Nat.pos_of_mem_divisors (mem_filter.mp hd₂).1).ne')
      have hT_per : ∀ a₁ a₂ : ℤ, a₁ ≡ a₂ [ZMOD (M_of p : ℤ)] → T_of p a₁ = T_of p a₂ :=
        fun a₁ a₂ ha ↦ Finset.prod_congr rfl fun i _ ↦ by
          have hi : (p i).1 * (p i).2 ∣ M_of p := Finset.dvd_prod_of_mem _ (mem_univ i)
          rw [normedLocalExpSum_congr (ha.of_dvd (Int.natCast_dvd_natCast.mpr
                ((dvd_mul_right _ _).trans hi))),
            normedLocalExpSum_congr (ha.of_dvd (Int.natCast_dvd_natCast.mpr
                ((dvd_mul_left _ _).trans hi)))]
      have hIcc_eq : Finset.Icc (-(2 * A : ℤ)) (2 * A) =
          Finset.Icc (-((2 * A : ℕ) : ℤ)) ((2 * A : ℕ) : ℤ) := by push_cast; rfl
      rw [hIcc_eq, sum_Icc_dvd_mul_periodic hd1 (hM_ge1 p hp)
        (fun a ↦ φ ((a : ℝ) / (A : ℝ))) (T_of p) hT_per, ← hIcc_eq]
      dsimp only [MainT, ErrT]
      set L := ((d₁.lcm d₂ * M_of p : ℕ) : ℝ)
      set S_b := ∑ b ∈ (Finset.range (d₁.lcm d₂ * M_of p)).filter (d₁.lcm d₂ ∣ ·), T_of p (b : ℤ)
      have hsplit : ∀ b : ℕ, T_of p (b : ℤ) *
          (∑ a ∈ (Finset.Icc (-(2 * A : ℤ)) (2 * A)).filter
            (· ≡ (b : ℤ) [ZMOD ((d₁.lcm d₂ * M_of p : ℕ) : ℤ)]), φ ((a : ℝ) / (A : ℝ))) =
          T_of p (b : ℤ) * (((A : ℝ) / L) * ∫ y, φ y) +
          T_of p (b : ℤ) * ((∑ a ∈ (Finset.Icc (-(2 * A : ℤ)) (2 * A)).filter
            (· ≡ (b : ℤ) [ZMOD ((d₁.lcm d₂ * M_of p : ℕ) : ℤ)]), φ ((a : ℝ) / (A : ℝ))) -
            ((A : ℝ) / L) * ∫ y, φ y) := fun _ ↦ by ring
      simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_mul, mul_add]
      congr 1
      dsimp only [S_b]
      rw [div_eq_mul_inv]; ring
    have hmain_le : ((A : ℝ) * (∫ y, φ y)) * |∑ p ∈ P_idx, (∏ i : Fin r, β (p i).1 (p i).2) *
          ∑ d₁ ∈ P_z, ∑ d₂ ∈ P_z, MainT p d₁ d₂| ≤
        C_main * ((A : ℝ) / Real.log (A : ℝ)) * ((K₁ * K₂ : ℕ) : ℝ) ^ ((j : ℝ) + ε) * B ^ r := by
      have hInt_nn : 0 ≤ ∫ y, φ y := MeasureTheory.integral_nonneg hφ_nn
      let fibTerm : (Fin r → ℕ × ℕ) → ℝ := fun p ↦
        (∏ i : Fin r, ((cubefullPart (p i).1 * cubefullPart (p i).2 : ℕ) : ℝ) ^ ((1 : ℝ) / 2) *
          (((p i).1 * (p i).2 : ℕ) : ℝ) ^ ((1 : ℝ) / 2 + ε')) /
        (((∏ q ∈ (∏ i : Fin r, (p i).1 * (p i).2).primeFactors.filter
            ((∏ i : Fin r, (p i).1 * (p i).2).factorization · = 1), q) *
          (∏ q ∈ (∏ i : Fin r, (p i).1 * (p i).2).primeFactors.filter
            (2 ≤ (∏ i : Fin r, (p i).1 * (p i).2).factorization ·), q) : ℕ) : ℝ)
      have hmain_pt : ∀ p ∈ P_idx, |(∏ i : Fin r, β (p i).1 (p i).2) *
            ∑ d₁ ∈ P_z, ∑ d₂ ∈ P_z, MainT p d₁ d₂| ≤
          B ^ r * ((C_avg * (s.selbergSum z)⁻¹) * fibTerm p) := fun p hp ↦ by
        have hp_bd : ∀ i : Fin r, 1 ≤ (p i).1 ∧ 1 ≤ (p i).2 := fun i ↦ by
          have hi := mem_product.mp ((Fintype.mem_piFinset.mp hp) i)
          exact ⟨hK₁.trans (mem_Ico.mp (mem_filter.mp hi.1).1).1,
            hK₂.trans (mem_Ico.mp (mem_filter.mp hi.2).1).1⟩
        rw [abs_mul]
        have havg := hCavg (fun i ↦ (p i).1) (fun i ↦ (p i).2)
          (fun i ↦ (hp_bd i).1) (fun i ↦ (hp_bd i).2) P_sieve z hP_sq hP2 (by omega)
        have havg' : |∑ d₁ ∈ P_z, ∑ d₂ ∈ P_z, MainT p d₁ d₂| ≤
            (C_avg * (s.selbergSum z)⁻¹) * fibTerm p := by
          dsimp only [MainT, fibTerm]; rw [← mul_div_assoc]; exact havg
        exact mul_le_mul (hβ_prod p) havg' (abs_nonneg _) (pow_nonneg hB0 r)
      have hsum_main : |∑ p ∈ P_idx, (∏ i : Fin r, β (p i).1 (p i).2) *
            ∑ d₁ ∈ P_z, ∑ d₂ ∈ P_z, MainT p d₁ d₂| ≤
          B ^ r * (C_avg * (s.selbergSum z)⁻¹ * (C_fib * ((K₁ * K₂ : ℕ) : ℝ) ^ ((j : ℝ) + ε))) := by
        calc |∑ p ∈ P_idx, (∏ i : Fin r, β (p i).1 (p i).2) *
              ∑ d₁ ∈ P_z, ∑ d₂ ∈ P_z, MainT p d₁ d₂|
            ≤ ∑ p ∈ P_idx, |(∏ i : Fin r, β (p i).1 (p i).2) *
                ∑ d₁ ∈ P_z, ∑ d₂ ∈ P_z, MainT p d₁ d₂| := abs_sum_le_sum_abs _ _
          _ ≤ ∑ p ∈ P_idx, B ^ r * ((C_avg * (s.selbergSum z)⁻¹) * fibTerm p) :=
              sum_le_sum hmain_pt
          _ = B ^ r * ((C_avg * (s.selbergSum z)⁻¹) * ∑ p ∈ P_idx, fibTerm p) := by
              simp_rw [← mul_sum]
          _ ≤ B ^ r * (C_avg * (s.selbergSum z)⁻¹ *
                (C_fib * ((K₁ * K₂ : ℕ) : ℝ) ^ ((j : ℝ) + ε))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (hCfib hK₁ hK₂)
                  (mul_nonneg hCavg_pos.le (inv_nonneg.mpr hS_pos.le)))
                (pow_nonneg hB0 r)
      have hsum_main' : |∑ p ∈ P_idx, (∏ i : Fin r, β (p i).1 (p i).2) *
            ∑ d₁ ∈ P_z, ∑ d₂ ∈ P_z, MainT p d₁ d₂| ≤
          B ^ r * (C_avg * ((40 / c_sel) / Real.log (A : ℝ)) *
            (C_fib * ((K₁ * K₂ : ℕ) : ℝ) ^ ((j : ℝ) + ε))) :=
        hsum_main.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hS_inv_le hCavg_pos.le)
          (mul_nonneg hCfib_pos.le (Real.rpow_nonneg (Nat.cast_nonneg _) _))) (pow_nonneg hB0 r))
      calc ((A : ℝ) * ∫ y, φ y) * |∑ p ∈ P_idx, (∏ i : Fin r, β (p i).1 (p i).2) *
              ∑ d₁ ∈ P_z, ∑ d₂ ∈ P_z, MainT p d₁ d₂|
          ≤ ((A : ℝ) * 4) * (B ^ r * (C_avg * ((40 / c_sel) / Real.log (A : ℝ)) *
              (C_fib * ((K₁ * K₂ : ℕ) : ℝ) ^ ((j : ℝ) + ε)))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hφ_int_le hA_pos.le) hsum_main' (abs_nonneg _)
              (mul_nonneg hA_pos.le (by norm_num))
        _ = _ := by dsimp only [C_main]; ring
    have herr_le : |∑ p ∈ P_idx, (∏ i : Fin r, β (p i).1 (p i).2) *
          ∑ d₁ ∈ P_z, ∑ d₂ ∈ P_z, ErrT p d₁ d₂| ≤
        C_err * ((A : ℝ) / Real.log (A : ℝ)) * ((K₁ * K₂ : ℕ) : ℝ) ^ ((j : ℝ) + ε) * B ^ r := by
      have hK12_2j_le : ((K₁ * K₂ : ℕ) : ℝ) ^ (r : ℝ) ≤ (A : ℝ) ^ ((1 : ℝ) / 2) := by
        calc ((K₁ * K₂ : ℕ) : ℝ) ^ (r : ℝ)
            = ((K₁ * K₂ : ℕ) : ℝ) ^ (((4 * j : ℕ) : ℝ) * ((1 : ℝ) / 2)) := by
              congr 1; dsimp only [r]; push_cast; ring
          _ = (((K₁ * K₂ : ℕ) : ℝ) ^ (4 * j)) ^ ((1 : ℝ) / 2) := by
              rw [Real.rpow_mul (Nat.cast_nonneg _), Real.rpow_natCast]
          _ ≤ (A : ℝ) ^ ((1 : ℝ) / 2) :=
              Real.rpow_le_rpow (pow_nonneg (Nat.cast_nonneg _) _)
                (by exact_mod_cast hAK) (by norm_num)
      have hP_idx_card : (P_idx.card : ℝ) ≤ (A : ℝ) ^ ((1 : ℝ) / 2) := by
        have hI1 : I₁.card ≤ K₁ := (card_filter_le _ _).trans_eq (by rw [Nat.card_Ico]; omega)
        have hI2 : I₂.card ≤ K₂ := (card_filter_le _ _).trans_eq (by rw [Nat.card_Ico]; omega)
        have hc : P_idx.card ≤ (K₁ * K₂) ^ r := by
          rw [Fintype.card_piFinset_const, card_product]
          exact Nat.pow_le_pow_left (Nat.mul_le_mul hI1 hI2) r
        exact (by exact_mod_cast hc : (P_idx.card : ℝ) ≤ ((K₁ * K₂ : ℕ) : ℝ) ^ r).trans
          (by rw [← Real.rpow_natCast]; exact hK12_2j_le)
      have hPz_card : (P_z.card : ℝ) ≤ (A : ℝ) ^ ((1 : ℝ) / 20) := by
        have hc : P_z.card ≤ z := (card_le_card fun d hd ↦ mem_Icc.mpr
          ⟨Nat.pos_of_mem_divisors (mem_filter.mp hd).1, (mem_filter.mp hd).2⟩).trans_eq
          ((Nat.card_Icc 1 z).trans (by omega))
        exact (by exact_mod_cast hc : (P_z.card : ℝ) ≤ (z : ℝ)).trans hz_le
      have herr_pt : ∀ p ∈ P_idx, ∀ d₁ ∈ P_z, ∀ d₂ ∈ P_z, |ErrT p d₁ d₂| ≤
          (16384 * C_pois * (4 : ℝ) ^ (12 * r)) * (A : ℝ) ^ (-(9 : ℝ) / 5) := by
        intro p hp d₁ hd₁ d₂ hd₂
        have hd1_pos := Nat.pos_of_mem_divisors (mem_filter.mp hd₁).1
        have hd2_pos := Nat.pos_of_mem_divisors (mem_filter.mp hd₂).1
        set d := d₁.lcm d₂; set M := M_of p; set L := d * M
        have hd1 : 1 ≤ d := Nat.pos_of_ne_zero (Nat.lcm_ne_zero hd1_pos.ne' hd2_pos.ne')
        have hM1 := hM_ge1 p hp
        have hd_le_A : (d : ℝ) ≤ (A : ℝ) ^ ((1 : ℝ) / 10) := by
          have hz2 : d ≤ z * z := (Nat.lcm_le_mul hd1_pos hd2_pos).trans
            (Nat.mul_le_mul (mem_filter.mp hd₁).2 (mem_filter.mp hd₂).2)
          exact (by exact_mod_cast hz2 : (d : ℝ) ≤ (z : ℝ) * (z : ℝ)).trans
            ((mul_le_mul hz_le hz_le (Nat.cast_nonneg _) (by positivity)).trans_eq (by
              rw [← Real.rpow_add hA_pos]; norm_num))
        have hM_le_A : (M : ℝ) ≤ (4 : ℝ) ^ r * (A : ℝ) ^ ((1 : ℝ) / 2) := by
          have hMn : M ≤ (4 * (K₁ * K₂)) ^ r := by
            calc M = ∏ i : Fin r, (p i).1 * (p i).2 := rfl
              _ ≤ ∏ _i : Fin r, 4 * (K₁ * K₂) := Finset.prod_le_prod fun i _ ↦ by
                  have hi := mem_product.mp ((Fintype.mem_piFinset.mp hp) i)
                  have h1 := mem_Ico.mp (mem_filter.mp hi.1).1
                  have h2 := mem_Ico.mp (mem_filter.mp hi.2).1
                  nlinarith
              _ = (4 * (K₁ * K₂)) ^ r := by rw [prod_const, card_univ, Fintype.card_fin]
          exact ((by exact_mod_cast hMn : (M : ℝ) ≤ ((4 * (K₁ * K₂) : ℕ) : ℝ) ^ r).trans_eq
            (by rw [Nat.cast_mul, mul_pow, Nat.cast_ofNat, Real.rpow_natCast])).trans
            (mul_le_mul_of_nonneg_left hK12_2j_le (pow_nonneg (by norm_num) r))
        have hL_le_A : (L : ℝ) ≤ (4 : ℝ) ^ r * (A : ℝ) ^ ((3 : ℝ) / 5) := by
          dsimp only [L]; rw [Nat.cast_mul]
          calc _ ≤ (A : ℝ) ^ ((1 : ℝ) / 10) * ((4 : ℝ) ^ r * (A : ℝ) ^ ((1 : ℝ) / 2)) :=
                mul_le_mul hd_le_A hM_le_A (Nat.cast_nonneg _) (Real.rpow_nonneg hA_pos.le _)
            _ = (4 : ℝ) ^ r * ((A : ℝ) ^ ((1 : ℝ) / 10) * (A : ℝ) ^ ((1 : ℝ) / 2)) := by ring
            _ = _ := by rw [← Real.rpow_add hA_pos]; norm_num
        have hT_le : ∀ b : ℤ, |T_of p b| ≤ (L : ℝ) ^ 2 := fun b ↦ by
          have hML : (M : ℝ) ≤ (L : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_left M hd1
          have hTM : |T_of p b| ≤ (M : ℝ) ^ 2 := by
            dsimp only [T_of, M]; rw [Finset.abs_prod, Nat.cast_prod, ← Finset.prod_pow]
            exact Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ by
              rw [abs_mul, Nat.cast_mul, mul_pow]
              exact mul_le_mul (abs_normedLocalExpSum_le b (p i).1)
                (abs_normedLocalExpSum_le b (p i).2) (abs_nonneg _) (sq_nonneg _)
          exact hTM.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hML 2)
        have hsum_b : |∑ b ∈ (Finset.range L).filter (d ∣ ·), T_of p (b : ℤ) *
            ((∑ a ∈ (Finset.Icc (-(2 * A : ℤ)) (2 * A)).filter
              (· ≡ (b : ℤ) [ZMOD (L : ℤ)]), φ ((a : ℝ) / (A : ℝ))) -
              ((A : ℝ) / (L : ℝ)) * ∫ y, φ y)| ≤
            16384 * C_pois * (L : ℝ) ^ 12 / (A : ℝ) ^ 9 := by
          have hpois : ∀ b : ℤ, |∑ a ∈ (Finset.Icc (-(2 * A : ℤ)) (2 * A)).filter
                (· ≡ b [ZMOD (L : ℤ)]), φ ((a : ℝ) / (A : ℝ)) -
              ((A : ℝ) / (L : ℝ)) * ∫ y, φ y| ≤ 16384 * C_pois * ((L : ℝ) / (A : ℝ)) ^ 9 := fun b ↦
            (Fourier.abs_sum_filter_modEq_sub_integral_le hφ_cd (by norm_num : (0 : ℝ) < 2)
              hφ_tsupp (by decide : 2 ≤ 10) hCpois hA_pos (Nat.mul_pos hd1 hM1) b
              (by push_cast; rfl)).trans_eq
              (by rw [show (10 - 1 : ℕ) = 9 by decide]; ring)
          have hcb : (((Finset.range L).filter (d ∣ ·)).card : ℝ) ≤ (L : ℝ) := by
            exact_mod_cast (card_filter_le _ _).trans_eq (card_range L)
          have hrhs_nn : 0 ≤ (L : ℝ) ^ 2 * (16384 * C_pois * ((L : ℝ) / (A : ℝ)) ^ 9) :=
            mul_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) hCpois_nn)
              (pow_nonneg (div_nonneg (Nat.cast_nonneg _) hA_pos.le) 9))
          calc |∑ b ∈ (Finset.range L).filter (d ∣ ·), T_of p (b : ℤ) *
                  ((∑ a ∈ (Finset.Icc (-(2 * A : ℤ)) (2 * A)).filter
                    (· ≡ (b : ℤ) [ZMOD (L : ℤ)]), φ ((a : ℝ) / (A : ℝ))) -
                    ((A : ℝ) / (L : ℝ)) * ∫ y, φ y)|
              ≤ ∑ b ∈ (Finset.range L).filter (d ∣ ·), |T_of p (b : ℤ) *
                  ((∑ a ∈ (Finset.Icc (-(2 * A : ℤ)) (2 * A)).filter
                    (· ≡ (b : ℤ) [ZMOD (L : ℤ)]), φ ((a : ℝ) / (A : ℝ))) -
                    ((A : ℝ) / (L : ℝ)) * ∫ y, φ y)| := abs_sum_le_sum_abs _ _
            _ ≤ ∑ _b ∈ (Finset.range L).filter (d ∣ ·),
                  (L : ℝ) ^ 2 * (16384 * C_pois * ((L : ℝ) / (A : ℝ)) ^ 9) :=
                sum_le_sum fun b _ ↦ by
                  rw [abs_mul]
                  exact mul_le_mul (hT_le (b : ℤ)) (hpois (b : ℤ))
                    (abs_nonneg _) (sq_nonneg (L : ℝ))
            _ = (((Finset.range L).filter (d ∣ ·)).card : ℝ) *
                  ((L : ℝ) ^ 2 * (16384 * C_pois * ((L : ℝ) / (A : ℝ)) ^ 9)) := by
                rw [sum_const, nsmul_eq_mul]
            _ ≤ (L : ℝ) * ((L : ℝ) ^ 2 * (16384 * C_pois * ((L : ℝ) / (A : ℝ)) ^ 9)) :=
                mul_le_mul_of_nonneg_right hcb hrhs_nn
            _ = 16384 * C_pois * (L : ℝ) ^ 12 / (A : ℝ) ^ 9 := by rw [div_pow]; ring
        dsimp only [ErrT]; rw [abs_mul, abs_mul]
        calc |s.selbergWeight z d₁| * |s.selbergWeight z d₂| * _
            ≤ 1 * 1 * (16384 * C_pois * (L : ℝ) ^ 12 / (A : ℝ) ^ 9) :=
              mul_le_mul (mul_le_mul (s.abs_selbergWeight_le_one z d₁)
                (s.abs_selbergWeight_le_one z d₂) (abs_nonneg _) zero_le_one) hsum_b
                (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 * 1)
          _ ≤ 16384 * C_pois * ((4 : ℝ) ^ r * (A : ℝ) ^ ((3 : ℝ) / 5)) ^ 12 / (A : ℝ) ^ 9 := by
              rw [one_mul, one_mul]
              exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (Nat.cast_nonneg _) hL_le_A 12)
                (mul_nonneg (by norm_num) hCpois_nn)) (pow_nonneg hA_pos.le 9)
          _ = _ := by
              rw [mul_pow, ← pow_mul, mul_comm r 12, ← Real.rpow_mul_natCast hA_pos.le,
                ← Real.rpow_natCast (A : ℝ) 9, div_eq_mul_inv, ← Real.rpow_neg hA_pos.le]
              have hA_exp : (A : ℝ) ^ ((3 : ℝ) / 5 * (12 : ℕ)) * (A : ℝ) ^ (-((9 : ℕ) : ℝ)) =
                  (A : ℝ) ^ (-(9 : ℝ) / 5) := by
                rw [← Real.rpow_add hA_pos]; congr 1; norm_num
              linear_combination (16384 * C_pois * (4 : ℝ) ^ (12 * r)) * hA_exp
      have herr_p : ∀ p ∈ P_idx, |(∏ i : Fin r, β (p i).1 (p i).2) *
            ∑ d₁ ∈ P_z, ∑ d₂ ∈ P_z, ErrT p d₁ d₂| ≤
          B ^ r * ((P_z.card : ℝ) * ((P_z.card : ℝ) *
            ((16384 * C_pois * (4 : ℝ) ^ (12 * r)) * (A : ℝ) ^ (-(9 : ℝ) / 5)))) := by
        intro p hp; rw [abs_mul]
        refine mul_le_mul (hβ_prod p) ?_ (abs_nonneg _) (pow_nonneg hB0 r)
        calc |∑ d₁ ∈ P_z, ∑ d₂ ∈ P_z, ErrT p d₁ d₂|
            ≤ ∑ d₁ ∈ P_z, |∑ d₂ ∈ P_z, ErrT p d₁ d₂| := abs_sum_le_sum_abs _ _
          _ ≤ ∑ d₁ ∈ P_z, ∑ d₂ ∈ P_z, |ErrT p d₁ d₂| := sum_le_sum fun _ _ ↦ abs_sum_le_sum_abs _ _
          _ ≤ ∑ _d₁ ∈ P_z, ∑ _d₂ ∈ P_z,
                ((16384 * C_pois * (4 : ℝ) ^ (12 * r)) * (A : ℝ) ^ (-(9 : ℝ) / 5)) :=
              sum_le_sum fun d₁ hd₁ ↦ sum_le_sum fun d₂ hd₂ ↦ herr_pt p hp d₁ hd₁ d₂ hd₂
          _ = (P_z.card : ℝ) * ((P_z.card : ℝ) *
                ((16384 * C_pois * (4 : ℝ) ^ (12 * r)) * (A : ℝ) ^ (-(9 : ℝ) / 5))) := by
              simp only [sum_const, nsmul_eq_mul]
      have hsum_err_raw : |∑ p ∈ P_idx, (∏ i : Fin r, β (p i).1 (p i).2) *
            ∑ d₁ ∈ P_z, ∑ d₂ ∈ P_z, ErrT p d₁ d₂| ≤
          (P_idx.card : ℝ) * (B ^ r * ((P_z.card : ℝ) * ((P_z.card : ℝ) *
            ((16384 * C_pois * (4 : ℝ) ^ (12 * r)) * (A : ℝ) ^ (-(9 : ℝ) / 5))))) := by
        calc |∑ p ∈ P_idx, (∏ i : Fin r, β (p i).1 (p i).2) *
              ∑ d₁ ∈ P_z, ∑ d₂ ∈ P_z, ErrT p d₁ d₂|
            ≤ ∑ p ∈ P_idx, |(∏ i : Fin r, β (p i).1 (p i).2) *
                ∑ d₁ ∈ P_z, ∑ d₂ ∈ P_z, ErrT p d₁ d₂| := abs_sum_le_sum_abs _ _
          _ ≤ ∑ _p ∈ P_idx, B ^ r * ((P_z.card : ℝ) * ((P_z.card : ℝ) *
                ((16384 * C_pois * (4 : ℝ) ^ (12 * r)) * (A : ℝ) ^ (-(9 : ℝ) / 5)))) :=
              sum_le_sum herr_p
          _ = (P_idx.card : ℝ) * (B ^ r * ((P_z.card : ℝ) * ((P_z.card : ℝ) *
                ((16384 * C_pois * (4 : ℝ) ^ (12 * r)) * (A : ℝ) ^ (-(9 : ℝ) / 5))))) := by
              rw [sum_const, nsmul_eq_mul]
      have hA_fin : (A : ℝ) ^ ((1 : ℝ) / 2) * ((A : ℝ) ^ ((1 : ℝ) / 20) *
          ((A : ℝ) ^ ((1 : ℝ) / 20) * (A : ℝ) ^ (-(9 : ℝ) / 5))) ≤ 1 := by
        rw [← Real.rpow_add hA_pos, ← Real.rpow_add hA_pos, ← Real.rpow_add hA_pos]
        exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (by omega : 1 ≤ A))
          (by norm_num)
      have hA_pow12_nn : 0 ≤ (A : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_nonneg hA_pos.le _
      have hA_pow20_nn : 0 ≤ (A : ℝ) ^ ((1 : ℝ) / 20) := Real.rpow_nonneg hA_pos.le _
      have hK_pow_nn : 0 ≤ (16384 * C_pois * (4 : ℝ) ^ (12 * r)) * (A : ℝ) ^ (-(9 : ℝ) / 5) :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCpois_nn) (pow_nonneg (by norm_num) _))
          (Real.rpow_nonneg hA_pos.le _)
      have herr_bd1 : (P_idx.card : ℝ) * (B ^ r * ((P_z.card : ℝ) * ((P_z.card : ℝ) *
            ((16384 * C_pois * (4 : ℝ) ^ (12 * r)) * (A : ℝ) ^ (-(9 : ℝ) / 5))))) ≤
          (A : ℝ) ^ ((1 : ℝ) / 2) * (B ^ r * ((A : ℝ) ^ ((1 : ℝ) / 20) *
            ((A : ℝ) ^ ((1 : ℝ) / 20) *
              ((16384 * C_pois * (4 : ℝ) ^ (12 * r)) * (A : ℝ) ^ (-(9 : ℝ) / 5))))) :=
        mul_le_mul hP_idx_card
          (mul_le_mul_of_nonneg_left
            (mul_le_mul hPz_card (mul_le_mul_of_nonneg_right hPz_card hK_pow_nn)
              (mul_nonneg (Nat.cast_nonneg _) hK_pow_nn) hA_pow20_nn)
            (pow_nonneg hB0 r))
          (mul_nonneg (pow_nonneg hB0 r)
            (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hK_pow_nn)))
          hA_pow12_nn
      have hCerr_nn : 0 ≤ C_err := mul_nonneg (mul_nonneg (by norm_num) hCpois_nn)
        (pow_nonneg (by norm_num) _)
      calc _ ≤ (A : ℝ) ^ ((1 : ℝ) / 2) * (B ^ r * ((A : ℝ) ^ ((1 : ℝ) / 20) *
              ((A : ℝ) ^ ((1 : ℝ) / 20) *
                ((16384 * C_pois * (4 : ℝ) ^ (12 * r)) * (A : ℝ) ^ (-(9 : ℝ) / 5))))) :=
            hsum_err_raw.trans herr_bd1
        _ = C_err * ((A : ℝ) ^ ((1 : ℝ) / 2) * ((A : ℝ) ^ ((1 : ℝ) / 20) *
              ((A : ℝ) ^ ((1 : ℝ) / 20) * (A : ℝ) ^ (-(9 : ℝ) / 5)))) * B ^ r := by
            dsimp only [C_err]; rw [show 12 * r = 24 * j by dsimp only [r]; omega]; ring
        _ ≤ C_err * 1 * 1 * B ^ r :=
            mul_le_mul_of_nonneg_right
              (by rw [mul_one]; exact mul_le_mul_of_nonneg_left hA_fin hCerr_nn) (pow_nonneg hB0 r)
        _ ≤ C_err * ((A : ℝ) / Real.log (A : ℝ)) * ((K₁ * K₂ : ℕ) : ℝ) ^ ((j : ℝ) + ε) * B ^ r :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul (mul_le_mul_of_nonneg_left hA_log_ge1 hCerr_nn) hK12_rpow_ge1
                zero_le_one (mul_nonneg hCerr_nn (div_nonneg hA_pos.le hlogA_pos.le)))
              (pow_nonneg hB0 r)
    have hlarge_le : ∑ p ∈ P_large, |Q (p : ℤ)| ^ r ≤
        (C_main + C_err) * ((A : ℝ) / Real.log (A : ℝ)) *
          ((K₁ * K₂ : ℕ) : ℝ) ^ ((j : ℝ) + ε) * B ^ r := by
      have htot := hlarge_maj.trans_eq hexpand
      calc ∑ p ∈ P_large, |Q (p : ℤ)| ^ r
          ≤ |((A : ℝ) * (∫ y, φ y)) * ∑ p ∈ P_idx, (∏ i : Fin r, β (p i).1 (p i).2) *
                ∑ d₁ ∈ P_z, ∑ d₂ ∈ P_z, MainT p d₁ d₂| +
              |∑ p ∈ P_idx, (∏ i : Fin r, β (p i).1 (p i).2) *
                ∑ d₁ ∈ P_z, ∑ d₂ ∈ P_z, ErrT p d₁ d₂| :=
            htot.trans ((le_abs_self _).trans (abs_add_le _ _))
        _ = ((A : ℝ) * (∫ y, φ y)) * |∑ p ∈ P_idx, (∏ i : Fin r, β (p i).1 (p i).2) *
                ∑ d₁ ∈ P_z, ∑ d₂ ∈ P_z, MainT p d₁ d₂| +
              |∑ p ∈ P_idx, (∏ i : Fin r, β (p i).1 (p i).2) *
                ∑ d₁ ∈ P_z, ∑ d₂ ∈ P_z, ErrT p d₁ d₂| := by
            rw [abs_mul, abs_of_nonneg (mul_nonneg hA_pos.le (MeasureTheory.integral_nonneg hφ_nn))]
        _ ≤ _ := by linarith [hmain_le, herr_le]
    have hC1_nn : 0 ≤ C₁ := by dsimp only [C₁]; positivity
    calc _ ≤ (C_sm + C_main + C_err) * ((A : ℝ) / Real.log (A : ℝ)) *
            ((K₁ * K₂ : ℕ) : ℝ) ^ ((j : ℝ) + ε) * B ^ r := by linarith [hsmall, hlarge_le]
      _ ≤ (C₁ + C_sm + C_main + C_err) * ((A : ℝ) / Real.log (A : ℝ)) *
            ((K₁ * K₂ : ℕ) : ℝ) ^ ((j : ℝ) + ε) * B ^ r :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (by linarith [hC1_nn])
                (div_nonneg hA_pos.le hlogA_pos.le))
              (Real.rpow_nonneg (Nat.cast_nonneg _) _))
            (pow_nonneg hB0 r)
  · have hA_lt : A < 2 ^ 40 := lt_of_not_ge hA_big
    have hK12_lt : K₁ * K₂ < 2 ^ 10 := by
      by_contra! hge
      have := Nat.pow_le_pow_left hge (4 * j)
      have : 2 ^ 40 ≤ (2 ^ 10) ^ (4 * j) := by
        rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hpt : ∀ p : ℕ, |∑ m ∈ Finset.Ico K₁ (2 * K₁),
        ∑ n ∈ (Finset.Ico K₂ (2 * K₂)).filter Squarefree,
          β m n * normedLocalExpSum (p : ℤ) m * normedLocalExpSum (p : ℤ) n| ≤
        (2 ^ 64 : ℝ) * B := fun p ↦ by
      have hK1 : K₁ ≤ 2 ^ 10 := (Nat.le_mul_of_pos_right K₁ hK₂).trans hK12_lt.le
      have hK2 : K₂ ≤ 2 ^ 10 := (Nat.le_mul_of_pos_left K₂ hK₁).trans hK12_lt.le
      have hc1 : ((Finset.Ico K₁ (2 * K₁)).card : ℝ) ≤ 2 ^ 10 := by
        exact_mod_cast (by rw [Nat.card_Ico]; omega : (Finset.Ico K₁ (2 * K₁)).card ≤ 2 ^ 10)
      have hc2 : (((Finset.Ico K₂ (2 * K₂)).filter Squarefree).card : ℝ) ≤ 2 ^ 10 := by
        exact_mod_cast ((card_filter_le _ _).trans_eq (Nat.card_Ico _ _)).trans (by omega)
      have hterm : ∀ m ∈ Finset.Ico K₁ (2 * K₁),
          ∀ n ∈ (Finset.Ico K₂ (2 * K₂)).filter Squarefree,
            |β m n * normedLocalExpSum (p : ℤ) m * normedLocalExpSum (p : ℤ) n| ≤
              B * (2 ^ 11 : ℝ) ^ 2 * (2 ^ 11 : ℝ) ^ 2 := fun m hm n hn ↦ by
        have hm_bd : (m : ℝ) ≤ 2 ^ 11 := by
          exact_mod_cast (by have := (mem_Ico.mp hm).2; omega : m ≤ 2 ^ 11)
        have hn_bd : (n : ℝ) ≤ 2 ^ 11 := by
          exact_mod_cast (by have := (mem_Ico.mp (mem_filter.mp hn).1).2; omega : n ≤ 2 ^ 11)
        rw [abs_mul, abs_mul]
        exact mul_le_mul (mul_le_mul (hB m n) ((abs_normedLocalExpSum_le (p : ℤ) m).trans
          (pow_le_pow_left₀ (Nat.cast_nonneg _) hm_bd 2)) (abs_nonneg _) hB0)
          ((abs_normedLocalExpSum_le (p : ℤ) n).trans
            (pow_le_pow_left₀ (Nat.cast_nonneg _) hn_bd 2))
          (abs_nonneg _) (by positivity)
      calc |∑ m ∈ Finset.Ico K₁ (2 * K₁), ∑ n ∈ (Finset.Ico K₂ (2 * K₂)).filter Squarefree,
              β m n * normedLocalExpSum (p : ℤ) m * normedLocalExpSum (p : ℤ) n|
          ≤ ∑ m ∈ Finset.Ico K₁ (2 * K₁), |∑ n ∈ (Finset.Ico K₂ (2 * K₂)).filter Squarefree,
              β m n * normedLocalExpSum (p : ℤ) m * normedLocalExpSum (p : ℤ) n| :=
            abs_sum_le_sum_abs _ _
        _ ≤ ∑ m ∈ Finset.Ico K₁ (2 * K₁), ∑ n ∈ (Finset.Ico K₂ (2 * K₂)).filter Squarefree,
              |β m n * normedLocalExpSum (p : ℤ) m * normedLocalExpSum (p : ℤ) n| :=
            sum_le_sum fun _ _ ↦ abs_sum_le_sum_abs _ _
        _ ≤ ∑ _m ∈ Finset.Ico K₁ (2 * K₁), ∑ _n ∈ (Finset.Ico K₂ (2 * K₂)).filter Squarefree,
              B * (2 ^ 11 : ℝ) ^ 2 * (2 ^ 11 : ℝ) ^ 2 :=
            sum_le_sum fun m hm ↦ sum_le_sum fun n hn ↦ hterm m hm n hn
        _ = ((Finset.Ico K₁ (2 * K₁)).card : ℝ) *
              ((((Finset.Ico K₂ (2 * K₂)).filter Squarefree).card : ℝ) *
                (B * (2 ^ 11 : ℝ) ^ 2 * (2 ^ 11 : ℝ) ^ 2)) := by
            simp only [sum_const, nsmul_eq_mul]
        _ ≤ (2 ^ 10 : ℝ) * ((2 ^ 10 : ℝ) * (B * (2 ^ 11 : ℝ) ^ 2 * (2 ^ 11 : ℝ) ^ 2)) := by
            gcongr
        _ = (2 ^ 64 : ℝ) * B := by ring
    have hsum_le : ∑ p ∈ (Finset.Icc 1 A).filter Nat.Prime,
        |∑ m ∈ Finset.Ico K₁ (2 * K₁), ∑ n ∈ (Finset.Ico K₂ (2 * K₂)).filter Squarefree,
          β m n * normedLocalExpSum (p : ℤ) m * normedLocalExpSum (p : ℤ) n| ^ (2 * j) ≤
        C₁ * B ^ (2 * j) := by
      refine (sum_le_sum fun p _ ↦ pow_le_pow_left₀ (abs_nonneg _) (hpt p) (2 * j)).trans ?_
      rw [sum_const, nsmul_eq_mul]
      have hc : (((Finset.Icc 1 A).filter Nat.Prime).card : ℝ) ≤ 2 ^ 40 := by
        exact_mod_cast ((card_filter_le _ _).trans_eq (Nat.card_Icc 1 A)).trans (by omega)
      exact (mul_le_mul_of_nonneg_right hc (pow_nonneg (mul_nonneg (by norm_num) hB0) _)).trans_eq
        (by dsimp only [C₁]; rw [mul_pow]; ring)
    have hCmain_nn : 0 ≤ C_main := by
      dsimp only [C_main]
      exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCavg_pos.le) hCfib_pos.le)
        hcsel_pos.le
    have hCerr_nn : 0 ≤ C_err := by dsimp only [C_err]; positivity
    calc _ ≤ C₁ * 1 * 1 * B ^ (2 * j) := by linarith [hsum_le]
      _ ≤ C₁ * ((A : ℝ) / Real.log (A : ℝ)) *
            ((K₁ * K₂ : ℕ) : ℝ) ^ ((j : ℝ) + ε) * B ^ (2 * j) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (mul_le_mul_of_nonneg_left hA_log_ge1 (by positivity)) hK12_rpow_ge1
              zero_le_one (by positivity))
            (pow_nonneg hB0 _)
      _ ≤ _ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (by linarith [hCsm_pos, hCmain_nn, hCerr_nn])
                (div_nonneg hA_pos.le hlogA_pos.le))
              (Real.rpow_nonneg (Nat.cast_nonneg _) _))
            (pow_nonneg hB0 _)

end Papers.arxiv_2304_08674
