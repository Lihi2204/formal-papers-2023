module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bikash Bhattacharjya, Hermie Monterde,
   Hiranmoy Pal, "Quantum walks on blow-up graphs", arXiv:2308.13887 (v1),
   https://arxiv.org/abs/2308.13887. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_13887.PathSupport

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots

/-!
# Pretty Good State Transfer on Blow-Ups of Paths (Theorems 8 and 9)

This module formalizes the cyclotomic `ℚ`-linear independence lemmas and the pretty good state
transfer (PGST) characterizations (Theorems 8 and 9, `\label{pnthm}` and `\label{pnlem}`) from
Section 8 of Bikash Bhattacharjya, Hermie Monterde, and Hiranmoy Pal,
*Quantum walks on blow-up graphs* (`arXiv:2308.13887v1`).

## Main declarations

- **Theorem 8**:
  `Papers.arxiv_2308_13887.hasPrettyGoodStateTransfer_blowUp_two_pathGraph_prime_sub_one`,
  `Papers.arxiv_2308_13887.not_hasPrettyGoodStateTransfer_blowUp_two_pathGraph_one`,
  `Papers.arxiv_2308_13887.hasPGST_blowUp_two_pathGraph_two_mul_prime_sub_one_iff`,
  `Papers.arxiv_2308_13887.hasPGST_blowUp_two_pathGraph_three_iff`,
  `Papers.arxiv_2308_13887.hasPGST_blowUp_two_pathGraph_two_mul_prime_sub_one_iff_of_prime`,
  `Papers.arxiv_2308_13887.hasPrettyGoodStateTransfer_blowUp_two_pathGraph_two_pow_sub_one_iff`.
- **Theorem 9**:
  `Papers.arxiv_2308_13887.geom_sum_pathAdjEigenvalue_eq_zero`,
  `Papers.arxiv_2308_13887.not_hasPrettyGoodStateTransfer_blowUp_two_pathGraph_of_not_prime`,
  `Papers.arxiv_2308_13887.not_hasPrettyGoodStateTransfer_blowUp_two_pathGraph_of_not_dvd`.

## Source correspondence

Corresponds to `arXiv_Version_2.tex` (`arXiv:2308.13887v1`),
Section 8 (Theorems `\label{pnthm}` and `\label{pnlem}`).

## Formalization Notes

None in Theorems `\label{pnthm}` and `\label{pnlem}` (for `p = 2`, `n = p - 1 = 1` has
`0 ∈ (pathGraph 1).eigenvalueSupport 0`, so `blowUp 2 (pathGraph 1)` has no PGST; Theorem
`\label{pnthm}`(1) applies to odd primes `p`, whereas Theorem `\label{pnthm}`(2) holds for all
primes `p`, including `p = 2` where `n = 2p - 1 = 3`).
-/

public section

open Filter SimpleGraph
open scoped IntermediateField Kronecker Matrix Topology

namespace Papers.arxiv_2308_13887

/-! ### 1. Cyclotomic Linear Independence over `ℚ` -/

section CyclotomicLinearIndependence

private lemma linearIndependent_primRoot_pow {M : ℕ} (hM : 0 < M) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ M) :
    LinearIndependent ℚ (fun i : Fin (Nat.totient M) ↦ ζ ^ (i : ℕ)) := by
  have : NeZero M := ⟨by omega⟩
  have hirr : Irreducible (Polynomial.cyclotomic M ℚ) := Polynomial.cyclotomic.irreducible_rat hM
  obtain ⟨P, hP_monic, hP_eval⟩ := hζ.isIntegral hM
  have hintQ : IsIntegral ℚ ζ :=
    ⟨P.map (algebraMap ℤ ℚ), hP_monic.map _, by rw [Polynomial.eval₂_map]; exact hP_eval⟩
  let pb : PowerBasis ℚ ℚ⟮ζ⟯ := IntermediateField.adjoin.powerBasis hintQ
  have hdim : pb.dim = Nat.totient M := by
    rw [IntermediateField.adjoin.powerBasis_dim, ← hζ.minpoly_eq_cyclotomic_of_irreducible hirr,
      Polynomial.natDegree_cyclotomic]
  have hli_sub :=
    pb.basis.linearIndependent.comp (finCongr hdim.symm) (finCongr hdim.symm).injective
  have hli_c := hli_sub.map' ℚ⟮ζ⟯.val.toLinearMap (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  have hgen : (pb.gen : ℂ) = ζ :=
    congrArg Subtype.val (IntermediateField.adjoin.powerBasis_gen hintQ)
  convert hli_c using 1
  ext i
  simp [hgen]

private lemma two_cos_pi_mul_div_eq_primRoot_sub {N : ℕ} (hN : 0 < N) {k : ℕ} (hk : k ≤ N) :
    ((2 * Real.cos (Real.pi * (k : ℝ) / (N : ℝ)) : ℝ) : ℂ) =
      Complex.exp (2 * Real.pi * Complex.I / ((2 * N : ℕ) : ℂ)) ^ k -
        Complex.exp (2 * Real.pi * Complex.I / ((2 * N : ℕ) : ℂ)) ^ (N - k) := by
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let ζ := Complex.exp (2 * Real.pi * Complex.I / ((2 * N : ℕ) : ℂ))
  have hζ : IsPrimitiveRoot ζ (2 * N) := Complex.isPrimitiveRoot_exp (2 * N) (by omega)
  have hhalf : ζ ^ N = -1 := by
    dsimp only [ζ]; rw [← Complex.exp_nat_mul,
      show (N : ℂ) * (2 * Real.pi * Complex.I / ((2 * N : ℕ) : ℂ)) = Real.pi * Complex.I by
        push_cast; field_simp [hN_ne], Complex.exp_pi_mul_I]
  have hmul : ζ ^ k * ζ ^ (2 * N - k) = 1 := by
    rw [← pow_add, show k + (2 * N - k) = 2 * N by omega, hζ.pow_eq_one]
  have hzk : ζ ^ (2 * N - k) = (ζ⁻¹) ^ k := by rw [inv_pow]; exact eq_inv_of_mul_eq_one_right hmul
  have hzk2 : ζ ^ (2 * N - k) = -(ζ ^ (N - k)) := by
    rw [show 2 * N - k = N + (N - k) by omega, pow_add, hhalf]; ring
  have hinv : ζ⁻¹ = Complex.exp (-(2 * Real.pi * Complex.I / ((2 * N : ℕ) : ℂ))) := by
    rw [← Complex.exp_neg]
  change _ = ζ ^ k + -(ζ ^ (N - k)); rw [← hzk2, hzk, hinv]
  dsimp only [ζ]
  rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Complex.ofReal_cos, Complex.cos]
  have ha1 : (k : ℂ) * (2 * Real.pi * Complex.I / ((2 * N : ℕ) : ℂ)) =
      ((Real.pi * (k : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; field_simp [hN_ne]
  have ha2 : (k : ℂ) * -(2 * Real.pi * Complex.I / ((2 * N : ℕ) : ℂ)) =
      -((Real.pi * (k : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; field_simp [hN_ne]
  rw [ha1, ha2]; ring

private lemma sum_elim_cos_to_primRoot {N K : ℕ} (hN : 0 < N) (hKN : K ≤ N)
    (c : Unit ⊕ Fin K → ℚ)
    (hc : ∑ i, c i • Sum.elim (fun _ : Unit ↦ (1 : ℝ))
      (fun k : Fin K ↦ 2 * Real.cos (Real.pi * ((k.val : ℝ) + 1) / (N : ℝ))) i = 0) :
    (c (Sum.inl ()) : ℂ) + ∑ k : Fin K, (c (Sum.inr k) : ℂ) *
      (Complex.exp (2 * Real.pi * Complex.I / ((2 * N : ℕ) : ℂ)) ^ (k.val + 1) -
        Complex.exp (2 * Real.pi * Complex.I / ((2 * N : ℕ) : ℂ)) ^ (N - (k.val + 1))) = 0 := by
  have hcast := congrArg Complex.ofReal hc; push_cast at hcast
  rw [Fintype.sum_sum_type] at hcast
  simp only [Sum.elim_inl, Sum.elim_inr, Finset.univ_unique, PUnit.default_eq_unit,
    Finset.sum_singleton, Rat.smul_def, Complex.ofReal_one, mul_one] at hcast
  rw [← hcast]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk := k.isLt
  have harg : Real.pi * ((k.val : ℝ) + 1) / (N : ℝ) =
      Real.pi * ((k.val + 1 : ℕ) : ℝ) / (N : ℝ) := by
    push_cast; ring
  rw [harg, two_cos_pi_mul_div_eq_primRoot_sub hN (by omega : k.val + 1 ≤ N)]

private lemma sum_range_ite_zero {M : ℕ} (hM : 0 < M) (a : ℚ) (ζ : ℂ) :
    ∑ i ∈ Finset.range M, ((if i = 0 then a else 0 : ℚ) : ℂ) * ζ ^ i = (a : ℂ) := by
  have hsplit : Finset.range M = Finset.range (1 + (M - 1)) := by congr 1; omega
  rw [hsplit, Finset.sum_range_add, Finset.sum_range_one]
  rw [Finset.sum_eq_zero fun x _ ↦ by
    split_ifs with h
    · omega
    · simp]
  simp

private lemma sum_range_dite_fin {M K : ℕ} (hKM : K + 1 ≤ M) (f : Fin K → ℂ) :
    ∑ i ∈ Finset.range M, (if h : 1 ≤ i ∧ i ≤ K then f ⟨i - 1, by omega⟩ else 0) =
      ∑ k : Fin K, f k := by
  have hsplit : Finset.range M = Finset.range ((1 + K) + (M - 1 - K)) := by congr 1; omega
  rw [hsplit, Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range_one]
  have h0 : (if h : 1 ≤ (0 : ℕ) ∧ 0 ≤ K then f ⟨0 - 1, by omega⟩ else 0) = 0 := by
    split_ifs with h
    · omega
    · rfl
  have htail : ∑ x ∈ Finset.range (M - 1 - K),
      (if h : 1 ≤ 1 + K + x ∧ 1 + K + x ≤ K then f ⟨1 + K + x - 1, by omega⟩ else 0) = 0 :=
    Finset.sum_eq_zero fun x _ ↦ by
      split_ifs with h
      · omega
      · rfl
  rw [h0, zero_add, htail, add_zero, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk := k.isLt
  split_ifs with h
  · congr 1; exact Fin.ext (by dsimp; omega)
  · omega

private lemma sum_range_dite_fin_rev {M L K : ℕ} (hKL : K ≤ L) (hLM : L + 1 ≤ M) (f : Fin K → ℂ) :
    ∑ i ∈ Finset.range M,
      (if h : L + 1 - K ≤ i ∧ i ≤ L then f ⟨L - i, by omega⟩ else 0) =
      ∑ k : Fin K, f k := by
  have hsplit : Finset.range M = Finset.range (((L + 1 - K) + K) + (M - (L + 1))) := by
    congr 1; omega
  rw [hsplit, Finset.sum_range_add, Finset.sum_range_add]
  have hhead : ∑ x ∈ Finset.range (L + 1 - K),
      (if h : L + 1 - K ≤ x ∧ x ≤ L then f ⟨L - x, by omega⟩ else 0) = 0 :=
    Finset.sum_eq_zero fun x hx ↦ by
      have := Finset.mem_range.mp hx
      split_ifs with h
      · omega
      · rfl
  have htail : ∑ x ∈ Finset.range (M - (L + 1)),
      (if h : L + 1 - K ≤ (L + 1 - K) + K + x ∧ (L + 1 - K) + K + x ≤ L then
        f ⟨L - ((L + 1 - K) + K + x), by omega⟩ else 0) = 0 :=
    Finset.sum_eq_zero fun x _ ↦ by
      split_ifs with h
      · omega
      · rfl
  rw [hhead, zero_add, htail, add_zero, ← Fin.sum_univ_eq_sum_range]
  refine Fintype.sum_equiv
    ⟨fun k : Fin K ↦ ⟨K - 1 - k.val, by omega⟩, fun k : Fin K ↦ ⟨K - 1 - k.val, by omega⟩,
      fun k ↦ Fin.ext (by dsimp; omega), fun k ↦ Fin.ext (by dsimp; omega)⟩ _ _ fun k ↦ ?_
  have hk := k.isLt
  split_ifs with h
  · congr 1; exact Fin.ext (by dsimp; omega)
  · omega

private lemma linearIndependent_one_cos_two_pow {t : ℕ} (ht : 2 ≤ t) :
    LinearIndependent ℚ
      (Sum.elim (fun _ : Unit ↦ (1 : ℝ))
        (fun k : Fin ((2 ^ t - 1) / 2) ↦
          2 * Real.cos (Real.pi * ((k.val : ℝ) + 1) / ((2 ^ t : ℕ) : ℝ)))) := by
  have hN_pos : 0 < 2 ^ t := pow_pos (by omega) t
  have hN4 : 4 ≤ 2 ^ t := le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by omega) ht)
  let K := (2 ^ t - 1) / 2
  have hK : 2 * K + 2 = 2 ^ t := by
    obtain ⟨m, hm⟩ := Even.pow_of_ne_zero (even_two : Even (2 : ℕ)) (by omega : t ≠ 0)
    dsimp [K]; omega
  have htot : Nat.totient (2 * 2 ^ t) = 2 ^ t := by
    rw [show 2 * 2 ^ t = 2 ^ (t + 1) by ring, Nat.totient_prime_pow Nat.prime_two (by omega)]; simp
  let ζ := Complex.exp (2 * Real.pi * Complex.I / ((2 * 2 ^ t : ℕ) : ℂ))
  have hli := linearIndependent_primRoot_pow (by omega : 0 < 2 * 2 ^ t)
    (Complex.isPrimitiveRoot_exp (2 * 2 ^ t) (by omega))
  rw [Fintype.linearIndependent_iff] at hli ⊢
  intro c hc
  have hc_c := sum_elim_cos_to_primRoot hN_pos (by omega : K ≤ 2 ^ t) c hc
  let g : ℕ → ℚ := fun i ↦
    (if i = 0 then c (Sum.inl ()) else 0) +
    (if h1 : 1 ≤ i ∧ i ≤ K then c (Sum.inr ⟨i - 1, by omega⟩) else 0) +
    (if h2 : 2 ^ t - K ≤ i ∧ i ≤ 2 ^ t - 1 then -c (Sum.inr ⟨2 ^ t - 1 - i, by omega⟩) else 0)
  have hg_sum : ∑ i ∈ Finset.range (2 ^ t), (g i : ℂ) * ζ ^ i = 0 := by
    simp_rw [g, Rat.cast_add, add_mul, Finset.sum_add_distrib]
    have h1 : ∑ i ∈ Finset.range (2 ^ t),
        ((if h1 : 1 ≤ i ∧ i ≤ K then c (Sum.inr ⟨i - 1, by omega⟩) else 0 : ℚ) : ℂ) * ζ ^ i =
        ∑ k : Fin K, (c (Sum.inr k) : ℂ) * ζ ^ (k.val + 1) := by
      have h := sum_range_dite_fin (by omega : K + 1 ≤ 2 ^ t)
        (fun k : Fin K ↦ (c (Sum.inr k) : ℂ) * ζ ^ (k.val + 1))
      rw [← h]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs with hi
      · simp only [show i - 1 + 1 = i by omega]
      · simp
    have h2 : ∑ i ∈ Finset.range (2 ^ t),
        ((if h2 : 2 ^ t - K ≤ i ∧ i ≤ 2 ^ t - 1 then
          -c (Sum.inr ⟨2 ^ t - 1 - i, by omega⟩) else 0 : ℚ) : ℂ) * ζ ^ i =
        ∑ k : Fin K, -((c (Sum.inr k) : ℂ) * ζ ^ (2 ^ t - (k.val + 1))) := by
      have h := sum_range_dite_fin_rev (by omega : K ≤ 2 ^ t - 1) (by omega : 2 ^ t - 1 + 1 ≤ 2 ^ t)
        (fun k : Fin K ↦ -((c (Sum.inr k) : ℂ) * ζ ^ (2 ^ t - (k.val + 1))))
      rw [← h]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs with h2a h2b
      · simp only [Rat.cast_neg, show 2 ^ t - (2 ^ t - 1 - i + 1) = i by omega]; ring
      · omega
      · omega
      · simp
    rw [sum_range_ite_zero hN_pos, h1, h2]
    have hc_c' : (c (Sum.inl ()) : ℂ) + ∑ k : Fin K,
        ((c (Sum.inr k) : ℂ) * ζ ^ (k.val + 1) +
          -((c (Sum.inr k) : ℂ) * ζ ^ (2 ^ t - (k.val + 1)))) = 0 := by
      rw [← hc_c]; dsimp only [ζ]; congr 1; refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [Finset.sum_add_distrib] at hc_c'; linear_combination hc_c'
  have hg0 := hli (fun i : Fin (Nat.totient (2 * 2 ^ t)) ↦ g i.val) (by
    rw [Fintype.sum_equiv (finCongr htot) _ (fun j : Fin (2 ^ t) ↦ (g j.val : ℂ) * ζ ^ j.val)
      (fun _ ↦ by dsimp only [ζ]; simp [Rat.smul_def]),
      Fin.sum_univ_eq_sum_range (fun j ↦ (g j : ℂ) * ζ ^ j)]
    exact hg_sum)
  rintro (u | k)
  · have h0 := hg0 ⟨0, by rw [htot]; omega⟩
    dsimp [g, K] at h0; split_ifs at h0 <;> try omega
    linarith
  · have hk := hg0 ⟨k.val + 1, by rw [htot]; have := k.isLt; omega⟩
    have := k.isLt; dsimp [g, K] at hk; split_ifs at hk <;> try omega
    linarith

private lemma linearIndependent_one_cos_prime_tail {p : ℕ} (hp : Nat.Prime p) (hp_odd : Odd p) :
    LinearIndependent ℚ
      (Sum.elim (fun _ : Unit ↦ (1 : ℝ))
        (fun k : Fin ((p - 1) / 2 - 1) ↦
          2 * Real.cos (Real.pi * ((k.val : ℝ) + 2) / (p : ℝ)))) := by
  obtain ⟨m, rfl⟩ := hp_odd
  have hm1 : 1 ≤ m := by have := hp.two_le; omega
  by_cases hm_eq1 : m = 1
  · subst hm_eq1
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rintro (u | k)
    · cases u
      have : IsEmpty (Fin ((2 * 1 + 1 - 1) / 2 - 1)) := ⟨fun k ↦ by have := k.isLt; omega⟩
      rw [Fintype.sum_sum_type, Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton,
        Fintype.sum_empty, add_zero, Sum.elim_inl, Rat.smul_def, mul_one] at hc
      simpa using hc
    · exact False.elim (by have := k.isLt; omega)
  have hm2 : 2 ≤ m := by omega
  have htot : Nat.totient (2 * (2 * m + 1)) = 2 * m := by
    rw [Nat.totient_mul (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)),
      Nat.totient_two, Nat.totient_prime hp]; simp
  let ζ := Complex.exp (2 * Real.pi * Complex.I / ((2 * (2 * m + 1) : ℕ) : ℂ))
  have hζ : IsPrimitiveRoot ζ (2 * (2 * m + 1)) :=
    Complex.isPrimitiveRoot_exp (2 * (2 * m + 1)) (by omega)
  have hli := linearIndependent_primRoot_pow (by omega : 0 < 2 * (2 * m + 1)) hζ
  rw [Fintype.linearIndependent_iff] at hli ⊢
  intro c hc
  let K := (2 * m + 1 - 1) / 2 - 1
  have hK_eq : K = m - 1 := by dsimp [K]; omega
  have hc_c : (c (Sum.inl ()) : ℂ) + ∑ k : Fin K, (c (Sum.inr k) : ℂ) *
      (ζ ^ (k.val + 2) - ζ ^ (2 * m + 1 - (k.val + 2))) = 0 := by
    have hcast := congrArg Complex.ofReal hc; push_cast at hcast
    rw [Fintype.sum_sum_type] at hcast
    simp only [Sum.elim_inl, Sum.elim_inr, Finset.univ_unique, PUnit.default_eq_unit,
      Finset.sum_singleton, Rat.smul_def, Complex.ofReal_one, mul_one] at hcast
    rw [← hcast]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk := k.isLt
    have harg : Real.pi * ((k.val : ℝ) + 2) / (2 * (m : ℝ) + 1) =
        Real.pi * ((k.val + 2 : ℕ) : ℝ) / ((2 * m + 1 : ℕ) : ℝ) := by
      push_cast; ring
    rw [harg, two_cos_pi_mul_div_eq_primRoot_sub (by omega : 0 < 2 * m + 1)
      (by omega : k.val + 2 ≤ 2 * m + 1)]
  let g : ℕ → ℚ := fun i ↦
    (if i = 0 then c (Sum.inl ()) else 0) +
    (if h1 : 2 ≤ i ∧ i ≤ K + 1 then c (Sum.inr ⟨i - 2, by omega⟩) else 0) +
    (if h2 : 2 * m - K ≤ i ∧ i ≤ 2 * m - 1 then -c (Sum.inr ⟨2 * m - 1 - i, by omega⟩) else 0)
  have hg_sum : ∑ i ∈ Finset.range (2 * m), (g i : ℂ) * ζ ^ i = 0 := by
    simp_rw [g, Rat.cast_add, add_mul, Finset.sum_add_distrib]
    have h1 : ∑ i ∈ Finset.range (2 * m),
        ((if h1 : 2 ≤ i ∧ i ≤ K + 1 then c (Sum.inr ⟨i - 2, by omega⟩) else 0 : ℚ) : ℂ) *
          ζ ^ i =
        ∑ k : Fin K, (c (Sum.inr k) : ℂ) * ζ ^ (k.val + 2) := by
      let f1 : Fin (K + 1) → ℂ := fun r ↦
        if hr : 1 ≤ r.val then (c (Sum.inr ⟨r.val - 1, by omega⟩) : ℂ) * ζ ^ (r.val + 1) else 0
      have h := sum_range_dite_fin (by omega : K + 1 + 1 ≤ 2 * m) f1
      have hf1 : ∑ r : Fin (K + 1), f1 r =
          ∑ k : Fin K, (c (Sum.inr k) : ℂ) * ζ ^ (k.val + 2) := by
        rw [Fin.sum_univ_succ]
        have h0 : f1 0 = 0 := by simp [f1]
        rw [h0, zero_add]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [f1, Fin.val_succ, show 1 ≤ k.val + 1 by omega, ↓reduceDIte,
          Nat.add_sub_cancel, show k.val + 1 + 1 = k.val + 2 by omega, Fin.eta]
      rw [← hf1, ← h]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : 2 ≤ i ∧ i ≤ K + 1
      · have hi' : 1 ≤ i ∧ i ≤ K + 1 := ⟨by omega, hi.2⟩
        rw [dite_eq_left hi, dite_eq_left hi']
        dsimp only [f1]
        rw [dite_eq_left (by omega : 1 ≤ i - 1)]
        have hidx : (⟨i - 1 - 1, by omega⟩ : Fin K) = ⟨i - 2, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hidx, show i - 1 + 1 = i by omega]
      · rw [dite_eq_right hi, Rat.cast_zero, zero_mul]
        by_cases hi' : 1 ≤ i ∧ i ≤ K + 1
        · have hi1 : i = 1 := by omega
          rw [dite_eq_left hi']
          simp [f1, hi1]
        · rw [dite_eq_right hi']
    have h2 : ∑ i ∈ Finset.range (2 * m),
        ((if h2 : 2 * m - K ≤ i ∧ i ≤ 2 * m - 1 then
          -c (Sum.inr ⟨2 * m - 1 - i, by omega⟩) else 0 : ℚ) : ℂ) * ζ ^ i =
        ∑ k : Fin K, -((c (Sum.inr k) : ℂ) * ζ ^ (2 * m + 1 - (k.val + 2))) := by
      have h := sum_range_dite_fin_rev (M := 2 * m) (L := 2 * m - 1) (K := K)
        (by omega) (by omega)
        (fun k : Fin K ↦ -((c (Sum.inr k) : ℂ) * ζ ^ (2 * m + 1 - (k.val + 2))))
      rw [← h]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs with h2a h2b
      · simp only [Rat.cast_neg, show 2 * m + 1 - (2 * m - 1 - i + 2) = i by omega]; ring
      · omega
      · omega
      · simp
    rw [sum_range_ite_zero (by omega), h1, h2]
    have hc_c' : (c (Sum.inl ()) : ℂ) + ∑ k : Fin K,
        ((c (Sum.inr k) : ℂ) * ζ ^ (k.val + 2) +
          -((c (Sum.inr k) : ℂ) * ζ ^ (2 * m + 1 - (k.val + 2)))) = 0 := by
      rw [← hc_c]; congr 1; refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [Finset.sum_add_distrib] at hc_c'; linear_combination hc_c'
  have hg0 := hli (fun i : Fin (Nat.totient (2 * (2 * m + 1))) ↦ g i.val) (by
    rw [Fintype.sum_equiv (finCongr htot) _ (fun j : Fin (2 * m) ↦ (g j.val : ℂ) * ζ ^ j.val)
      (fun _ ↦ by dsimp only [ζ]; simp [Rat.smul_def]),
      Fin.sum_univ_eq_sum_range (fun j ↦ (g j : ℂ) * ζ ^ j)]
    exact hg_sum)
  rintro (u | k)
  · have h0 := hg0 ⟨0, by rw [htot]; omega⟩
    dsimp [g, K] at h0; split_ifs at h0 <;> try omega
    linarith
  · have hk := hg0 ⟨k.val + 2, by rw [htot]; have := k.isLt; omega⟩
    have := k.isLt; dsimp [g, K] at hk; split_ifs at hk <;> try omega
    simp only [zero_add, add_zero, Nat.add_sub_cancel, Fin.eta] at hk
    exact hk

private lemma linearIndependent_one_cos_two_mul_prime_init {p : ℕ} (hp : Nat.Prime p)
    (hp_odd : Odd p) :
    LinearIndependent ℚ
      (Sum.elim (fun _ : Unit ↦ (1 : ℝ))
        (fun k : Fin (p - 2) ↦
          2 * Real.cos (Real.pi * ((k.val : ℝ) + 1) / ((2 * p : ℕ) : ℝ)))) := by
  obtain ⟨m, rfl⟩ := hp_odd
  have hm1 : 1 ≤ m := by have := hp.two_le; omega
  have htot : Nat.totient (4 * (2 * m + 1)) = 4 * m := by
    rw [show 4 * (2 * m + 1) = 2 ^ 2 * (2 * m + 1) by ring,
      Nat.totient_mul (Nat.Coprime.pow_left 2
        (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega))),
      Nat.totient_prime_pow Nat.prime_two (by omega), Nat.totient_prime hp]; simp; omega
  let ζ := Complex.exp (2 * Real.pi * Complex.I / ((4 * (2 * m + 1) : ℕ) : ℂ))
  have hζ : IsPrimitiveRoot ζ (4 * (2 * m + 1)) :=
    Complex.isPrimitiveRoot_exp (4 * (2 * m + 1)) (by omega)
  have hli := linearIndependent_primRoot_pow (by omega : 0 < 4 * (2 * m + 1)) hζ
  have hhalf : ζ ^ (2 * (2 * m + 1)) = -1 := by
    dsimp only [ζ]; rw [← Complex.exp_nat_mul]
    have hne : ((2 * (2 * m + 1) : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h4 : ((4 * (2 * m + 1) : ℕ) : ℂ) = 2 * ((2 * (2 * m + 1) : ℕ) : ℂ) := by
      push_cast; ring
    rw [show ((2 * (2 * m + 1) : ℕ) : ℂ) *
      (2 * Real.pi * Complex.I / ((4 * (2 * m + 1) : ℕ) : ℂ)) = Real.pi * Complex.I by
        rw [h4]; field_simp [hne],
      Complex.exp_pi_mul_I]
  have hrel2 : ζ ^ (4 * m) =
      ∑ j ∈ Finset.range (2 * m), ((-1 : ℚ) ^ (j + 1) : ℂ) * ζ ^ (2 * j) := by
    have hne : 1 + ζ ^ 2 ≠ 0 := fun h0 ↦ by
      have hdvd := hζ.dvd_of_pow_eq_one 4 (by linear_combination (ζ ^ 2 - 1) * h0)
      have := Nat.le_of_dvd (by omega) hdvd; omega
    have hgeom : (∑ j ∈ Finset.range (2 * m + 1), (-ζ ^ 2) ^ j) * (1 + ζ ^ 2) = 0 := by
      have hg := geom_sum_mul (-ζ ^ 2) (2 * m + 1)
      rw [neg_pow, Odd.neg_one_pow ⟨m, rfl⟩, ← pow_mul, hhalf, show (-1 : ℂ) * -1 = 1 by ring,
        sub_self] at hg
      linear_combination -hg
    have hsum0 : ∑ j ∈ Finset.range (2 * m + 1), (-ζ ^ 2) ^ j = 0 :=
      (mul_eq_zero.mp hgeom).resolve_right hne
    rw [Finset.sum_range_succ, neg_pow, Even.neg_one_pow ⟨m, two_mul m⟩, one_mul, ← pow_mul,
      show 2 * (2 * m) = 4 * m by ring] at hsum0
    rw [eq_neg_of_add_eq_zero_right hsum0, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hp2 : (-ζ ^ 2) ^ j = (-1 : ℂ) ^ j * ζ ^ (2 * j) := by rw [neg_pow, ← pow_mul]
    rw [hp2, pow_succ]; push_cast; ring
  have hrel1 : ζ ^ (4 * m + 1) =
      ∑ j ∈ Finset.range (2 * m), ((-1 : ℚ) ^ (j + 1) : ℂ) * ζ ^ (2 * j + 1) := by
    rw [pow_succ, hrel2, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [pow_succ]; ring
  rw [Fintype.linearIndependent_iff] at hli ⊢
  intro c hc
  have hc_c := sum_elim_cos_to_primRoot (by omega : 0 < 2 * (2 * m + 1)) (by omega) c hc
  let K := 2 * m + 1 - 2
  let k0 : Fin K := ⟨0, by omega⟩
  by_cases hm_eq1 : m = 1
  · subst hm_eq1
    let g : ℕ → ℚ := fun i ↦
      if i = 0 then c (Sum.inl ()) else if i = 1 then 2 * c (Sum.inr k0)
      else if i = 3 then -c (Sum.inr k0) else 0
    have hg_sum : ∑ i ∈ Finset.range (4 * 1), (g i : ℂ) * ζ ^ i = 0 := by
      have hrel1' : ζ ^ 5 = -ζ + ζ ^ 3 := by
        simpa [Finset.sum_range_succ] using hrel1
      have hζ_eq :
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I / 12) = ζ := by
        dsimp [ζ]
      have hc_c' : (c (Sum.inl ()) : ℂ) + (c (Sum.inr k0) : ℂ) * (ζ ^ 1 - ζ ^ 5) = 0 := by
        simpa [K, k0, Finset.univ_unique, hζ_eq] using hc_c
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, g,
        ↓reduceIte, one_ne_zero, pow_zero, mul_one,
        show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, show (2 : ℕ) ≠ 3 by decide,
        Rat.cast_zero, zero_mul, add_zero, show (3 : ℕ) ≠ 0 by decide,
        show (3 : ℕ) ≠ 1 by decide, Rat.cast_neg, Rat.cast_mul, Rat.cast_ofNat]
      rw [hrel1'] at hc_c'
      linear_combination hc_c'
    have hg0 := hli (fun i : Fin (Nat.totient (4 * (2 * 1 + 1))) ↦ g i.val) (by
      rw [Fintype.sum_equiv (finCongr htot) _ (fun j : Fin (4 * 1) ↦ (g j.val : ℂ) * ζ ^ j.val)
        (fun _ ↦ by dsimp only [ζ]; simp [Rat.smul_def]),
        Fin.sum_univ_eq_sum_range (fun j ↦ (g j : ℂ) * ζ ^ j)]
      exact hg_sum)
    have h0 : g 0 = 0 := hg0 ⟨0, by rw [htot]; omega⟩
    have h3 : g 3 = 0 := hg0 ⟨3, by rw [htot]; omega⟩
    dsimp [g] at h0 h3
    rintro (u | k)
    · simpa using h0
    · have hk : k = k0 := Fin.ext (by have := k.isLt; dsimp [K] at *; omega)
      subst hk; simpa using h3
  have hm2 : 2 ≤ m := by omega
  let k1 : Fin K := ⟨1, by omega⟩
  let g : ℕ → ℚ := fun i ↦
    (if i = 0 then c (Sum.inl ()) else 0) +
    (if h1 : 1 ≤ i ∧ i ≤ K then c (Sum.inr ⟨i - 1, by omega⟩) else 0) +
    (if h2 : 4 * m + 2 - K ≤ i ∧ i ≤ 4 * m - 1 then
      -c (Sum.inr ⟨4 * m + 1 - i, by omega⟩) else 0) -
    (if Even i then c (Sum.inr k1) else c (Sum.inr k0)) * (-1 : ℚ) ^ (i / 2 + 1)
  have hg_sum : ∑ i ∈ Finset.range (4 * m), (g i : ℂ) * ζ ^ i = 0 := by
    simp_rw [g, Rat.cast_sub, Rat.cast_add, sub_mul, add_mul, Finset.sum_sub_distrib,
      Finset.sum_add_distrib]
    have hev_odd : ∑ i ∈ Finset.range (4 * m),
        (((if Even i then c (Sum.inr k1) else c (Sum.inr k0)) *
          (-1 : ℚ) ^ (i / 2 + 1) : ℚ) : ℂ) * ζ ^ i =
        (c (Sum.inr k1) : ℂ) * ζ ^ (4 * m) + (c (Sum.inr k0) : ℂ) * ζ ^ (4 * m + 1) := by
      have hpair (j : ℕ) :
          (((if Even (2 * j) then c (Sum.inr k1) else c (Sum.inr k0)) *
            (-1 : ℚ) ^ ((2 * j) / 2 + 1) : ℚ) : ℂ) * ζ ^ (2 * j) +
          (((if Even (2 * j + 1) then c (Sum.inr k1) else c (Sum.inr k0)) *
            (-1 : ℚ) ^ ((2 * j + 1) / 2 + 1) : ℚ) : ℂ) * ζ ^ (2 * j + 1) =
          (c (Sum.inr k1) : ℂ) * (((-1 : ℚ) ^ (j + 1) : ℂ) * ζ ^ (2 * j)) +
          (c (Sum.inr k0) : ℂ) * (((-1 : ℚ) ^ (j + 1) : ℂ) * ζ ^ (2 * j + 1)) := by
        simp only [even_two_mul, ↓reduceIte, Nat.not_even_two_mul_add_one,
          show (2 * j) / 2 = j by omega, show (2 * j + 1) / 2 = j by omega,
          Rat.cast_mul, Rat.cast_pow, Rat.cast_neg, Rat.cast_one]
        ring
      have hsum_pair : ∀ M : ℕ, ∑ i ∈ Finset.range (2 * M),
          (((if Even i then c (Sum.inr k1) else c (Sum.inr k0)) *
            (-1 : ℚ) ^ (i / 2 + 1) : ℚ) : ℂ) * ζ ^ i =
          ∑ j ∈ Finset.range M,
            ((c (Sum.inr k1) : ℂ) * (((-1 : ℚ) ^ (j + 1) : ℂ) * ζ ^ (2 * j)) +
             (c (Sum.inr k0) : ℂ) * (((-1 : ℚ) ^ (j + 1) : ℂ) * ζ ^ (2 * j + 1))) := by
        intro M
        induction M with
        | zero => simp
        | succ n ih =>
          rw [show 2 * (n + 1) = 2 * n + 2 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
            Finset.sum_range_succ, ih, ← hpair n]; ring
      have hsum_4m := hsum_pair (2 * m)
      rw [show 2 * (2 * m) = 4 * m by ring] at hsum_4m
      rw [hsum_4m, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hrel2, hrel1]
    have h1 : ∑ i ∈ Finset.range (4 * m),
        ((if h1 : 1 ≤ i ∧ i ≤ K then c (Sum.inr ⟨i - 1, by omega⟩) else 0 : ℚ) : ℂ) * ζ ^ i =
        ∑ k : Fin K, (c (Sum.inr k) : ℂ) * ζ ^ (k.val + 1) := by
      have h := sum_range_dite_fin (by omega : K + 1 ≤ 4 * m)
        (fun k : Fin K ↦ (c (Sum.inr k) : ℂ) * ζ ^ (k.val + 1))
      rw [← h]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs with hi
      · simp only [show i - 1 + 1 = i by omega]
      · simp
    have h2 : ∑ i ∈ Finset.range (4 * m),
        ((if h2 : 4 * m + 2 - K ≤ i ∧ i ≤ 4 * m - 1 then
          -c (Sum.inr ⟨4 * m + 1 - i, by omega⟩) else 0 : ℚ) : ℂ) * ζ ^ i =
        ∑ k : Fin K, -((c (Sum.inr k) : ℂ) * ζ ^ (2 * (2 * m + 1) - (k.val + 1))) +
          (c (Sum.inr k0) : ℂ) * ζ ^ (4 * m + 1) + (c (Sum.inr k1) : ℂ) * ζ ^ (4 * m) := by
      have h := sum_range_dite_fin_rev (M := 4 * m + 2) (L := 4 * m + 1) (K := K)
        (by omega) (by omega)
        (fun k : Fin K ↦ -((c (Sum.inr k) : ℂ) * ζ ^ (2 * (2 * m + 1) - (k.val + 1))))
      rw [Finset.sum_range_succ, Finset.sum_range_succ] at h
      split_ifs at h with hk0c hk1c <;> try (exfalso; dsimp [K] at *; omega)
      have hidx0 : (⟨4 * m + 1 - (4 * m + 1), by omega⟩ : Fin K) = k0 :=
        Fin.ext (by dsimp [K, k0]; omega)
      have hidx1 : (⟨4 * m + 1 - 4 * m, by omega⟩ : Fin K) = k1 :=
        Fin.ext (by dsimp [K, k1]; omega)
      rw [hidx0, hidx1, show 2 * (2 * m + 1) - (k0.val + 1) = 4 * m + 1 by dsimp [k0]; omega,
        show 2 * (2 * m + 1) - (k1.val + 1) = 4 * m by dsimp [k1]; omega] at h
      have hcongr : ∑ i ∈ Finset.range (4 * m),
          ((if h2 : 4 * m + 2 - K ≤ i ∧ i ≤ 4 * m - 1 then
            -c (Sum.inr ⟨4 * m + 1 - i, by omega⟩) else 0 : ℚ) : ℂ) * ζ ^ i =
          ∑ i ∈ Finset.range (4 * m),
            if h : 4 * m + 1 + 1 - K ≤ i ∧ i ≤ 4 * m + 1 then
              -((c (Sum.inr ⟨4 * m + 1 - i, by omega⟩) : ℂ) *
                ζ ^ (2 * (2 * m + 1) - (4 * m + 1 - i + 1)))
            else 0 := by
        refine Finset.sum_congr rfl fun i hi_mem ↦ ?_
        have hi_lt := Finset.mem_range.mp hi_mem
        split_ifs with h2a h2b
        · simp only [Rat.cast_neg, show 2 * (2 * m + 1) - (4 * m + 1 - i + 1) = i by omega]; ring
        · omega
        · omega
        · simp
      rw [hcongr]; linear_combination h
    rw [sum_range_ite_zero (by omega), h1, h2, hev_odd]
    have hc_c' : (c (Sum.inl ()) : ℂ) + ∑ k : Fin K,
        ((c (Sum.inr k) : ℂ) * ζ ^ (k.val + 1) +
          -((c (Sum.inr k) : ℂ) * ζ ^ (2 * (2 * m + 1) - (k.val + 1)))) = 0 := by
      rw [← hc_c]; dsimp only [ζ]
      rw [show (2 * (2 * (2 * m + 1)) : ℕ) = 4 * (2 * m + 1) by ring]
      congr 1; refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [Finset.sum_add_distrib] at hc_c'; linear_combination hc_c'
  have hg0 := hli (fun i : Fin (Nat.totient (4 * (2 * m + 1))) ↦ g i.val) (by
    rw [Fintype.sum_equiv (finCongr htot) _ (fun j : Fin (4 * m) ↦ (g j.val : ℂ) * ζ ^ j.val)
      (fun _ ↦ by dsimp only [ζ]; simp [Rat.smul_def]),
      Fin.sum_univ_eq_sum_range (fun j ↦ (g j : ℂ) * ζ ^ j)]
    exact hg_sum)
  have hc1 : c (Sum.inr k1) = 0 := by
    have hm_eq := hg0 ⟨2 * m, by rw [htot]; omega⟩
    have h1n : ¬ (1 ≤ 2 * m ∧ 2 * m ≤ K) := by dsimp [K]; omega
    have h2n : ¬ (4 * m + 2 - K ≤ 2 * m ∧ 2 * m ≤ 4 * m - 1) := by dsimp [K]; omega
    dsimp only [g] at hm_eq
    rw [ite_eq_right (by omega), dite_eq_right h1n, dite_eq_right h2n,
      ite_eq_left (even_two_mul m)] at hm_eq
    have hmul0 : c (Sum.inr k1) * (-1 : ℚ) ^ (2 * m / 2 + 1) = 0 := by linarith
    exact (mul_eq_zero.mp hmul0).resolve_right (pow_ne_zero _ (by norm_num))
  have hc0 : c (Sum.inr k0) = 0 := by
    have hm1_eq := hg0 ⟨2 * m + 1, by rw [htot]; omega⟩
    have h1n : ¬ (1 ≤ 2 * m + 1 ∧ 2 * m + 1 ≤ K) := by dsimp [K]; omega
    have h2n : ¬ (4 * m + 2 - K ≤ 2 * m + 1 ∧ 2 * m + 1 ≤ 4 * m - 1) := by dsimp [K]; omega
    dsimp only [g] at hm1_eq
    rw [ite_eq_right (by omega), dite_eq_right h1n, dite_eq_right h2n,
      ite_eq_right (Nat.not_even_two_mul_add_one m)] at hm1_eq
    have hmul0 : c (Sum.inr k0) * (-1 : ℚ) ^ ((2 * m + 1) / 2 + 1) = 0 := by linarith
    exact (mul_eq_zero.mp hmul0).resolve_right (pow_ne_zero _ (by norm_num))
  rintro (u | k)
  · cases u
    have h0 := hg0 ⟨0, by rw [htot]; omega⟩
    have h1n : ¬ (1 ≤ 0 ∧ 0 ≤ K) := by omega
    have h2n : ¬ (4 * m + 2 - K ≤ 0 ∧ 0 ≤ 4 * m - 1) := by dsimp [K]; omega
    dsimp only [g] at h0
    rw [ite_eq_left rfl, dite_eq_right h1n, dite_eq_right h2n, hc0, hc1, ite_self] at h0
    linarith
  · have hk := hg0 ⟨k.val + 1, by rw [htot]; have := k.isLt; omega⟩
    have := k.isLt
    have h1p : 1 ≤ k.val + 1 ∧ k.val + 1 ≤ K := by omega
    have h2n : ¬ (4 * m + 2 - K ≤ k.val + 1 ∧ k.val + 1 ≤ 4 * m - 1) := by dsimp [K]; omega
    dsimp only [g] at hk
    rw [ite_eq_right (by omega), dite_eq_left h1p, dite_eq_right h2n, hc0, hc1, ite_self] at hk
    have hsub : (⟨k.val + 1 - 1, by omega⟩ : Fin K) = k := Fin.ext rfl
    rw [hsub] at hk
    linarith

end CyclotomicLinearIndependence

/-! ### 2. Theorem 8 and Theorem 9 -/

section TheoremEightAndNine

private lemma sum_alt_two_cos_prime {m : ℕ} (hm : 1 ≤ m) :
    ∑ r ∈ Finset.range m, ((-1 : ℝ) ^ r) *
      (2 * Real.cos (Real.pi * ((r : ℝ) + 1) / ((2 * m + 1 : ℕ) : ℝ))) = 1 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg,
    Complex.ofReal_one, Complex.ofReal_ofNat]
  let N := 2 * m + 1
  have hN : 0 < N := by omega
  let ζ := Complex.exp (2 * Real.pi * Complex.I / ((2 * N : ℕ) : ℂ))
  have hζ : IsPrimitiveRoot ζ (2 * N) := Complex.isPrimitiveRoot_exp (2 * N) (by omega)
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hhalf : ζ ^ N = -1 := by
    dsimp only [ζ]; rw [← Complex.exp_nat_mul,
      show (N : ℂ) * (2 * Real.pi * Complex.I / ((2 * N : ℕ) : ℂ)) = Real.pi * Complex.I by
        push_cast; field_simp [hN_ne], Complex.exp_pi_mul_I]
  have h1ζ : 1 + ζ ≠ 0 := fun h0 ↦ by
    have hdvd := hζ.dvd_of_pow_eq_one 2 (by linear_combination (ζ - 1) * h0)
    have := Nat.le_of_dvd (by omega) hdvd; dsimp [N] at *; omega
  have hgeom : (∑ j ∈ Finset.range (2 * m + 1), (-ζ) ^ j) * (1 + ζ) = 0 := by
    have hg := geom_sum_mul (-ζ) (2 * m + 1)
    rw [neg_pow, Odd.neg_one_pow ⟨m, rfl⟩, show 2 * m + 1 = N by rfl, hhalf] at hg
    linear_combination -hg
  have hsum0 : ∑ j ∈ Finset.range (2 * m + 1), (-ζ) ^ j = 0 :=
    (mul_eq_zero.mp hgeom).resolve_right h1ζ
  rw [Finset.sum_range_succ', pow_zero] at hsum0
  have hsum_neg : ∑ j ∈ Finset.range (2 * m), (-1 : ℂ) ^ j * ζ ^ (j + 1) = 1 := by
    have h1 : ∑ j ∈ Finset.range (2 * m), (-ζ) ^ (j + 1) = -1 :=
      eq_neg_of_add_eq_zero_left hsum0
    have h2 : ∑ j ∈ Finset.range (2 * m), (-ζ) ^ (j + 1) =
        - ∑ j ∈ Finset.range (2 * m), (-1 : ℂ) ^ j * ζ ^ (j + 1) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [neg_pow, pow_succ]; ring
    rw [h2] at h1; linear_combination -h1
  have hcos : ∀ r ∈ Finset.range m,
      (-1 : ℂ) ^ r * (2 * (Real.cos (Real.pi * ((r : ℝ) + 1) / (N : ℝ)) : ℂ)) =
      (-1 : ℂ) ^ r * (ζ ^ (r + 1) - ζ ^ (N - (r + 1))) := by
    intro r hr
    have hr_lt := Finset.mem_range.mp hr
    have h2 := two_cos_pi_mul_div_eq_primRoot_sub hN (by omega : r + 1 ≤ N)
    simp only [Nat.cast_add, Nat.cast_one, Complex.ofReal_mul, Complex.ofReal_ofNat] at h2
    congr 1
  rw [Finset.sum_congr rfl hcos]
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  have hsplit : ∑ j ∈ Finset.range (2 * m), (-1 : ℂ) ^ j * ζ ^ (j + 1) =
      (∑ r ∈ Finset.range m, (-1 : ℂ) ^ r * ζ ^ (r + 1)) -
      ∑ r ∈ Finset.range m, (-1 : ℂ) ^ r * ζ ^ (N - (r + 1)) := by
    rw [show 2 * m = m + m by omega, Finset.sum_range_add]
    rw [sub_eq_add_neg]; congr 1
    rw [← Finset.sum_range_reflect (fun r ↦ (-1 : ℂ) ^ (m + r) * ζ ^ (m + r + 1)) m,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hr_lt := Finset.mem_range.mp hr
    have hexp : m + (m - 1 - r) + 1 = N - (r + 1) := by dsimp [N]; omega
    have hpar : (-1 : ℂ) ^ (m + (m - 1 - r)) = -((-1 : ℂ) ^ r) := by
      have hpow : (-1 : ℂ) ^ (m + (m - 1 - r)) * (-1 : ℂ) ^ r = -1 := by
        rw [← pow_add, show m + (m - 1 - r) + r = 2 * m - 1 by omega]
        have hodd : Odd (2 * m - 1) := ⟨m - 1, by omega⟩
        exact hodd.neg_one_pow
      have hr2 : (-1 : ℂ) ^ r * (-1 : ℂ) ^ r = 1 := by
        rw [← pow_add, ← two_mul]; exact (Even.neg_one_pow ⟨r, two_mul r⟩)
      calc (-1 : ℂ) ^ (m + (m - 1 - r))
          = (-1 : ℂ) ^ (m + (m - 1 - r)) * ((-1 : ℂ) ^ r * (-1 : ℂ) ^ r) := by rw [hr2, mul_one]
        _ = ((-1 : ℂ) ^ (m + (m - 1 - r)) * (-1 : ℂ) ^ r) * (-1 : ℂ) ^ r := by ring
        _ = -((-1 : ℂ) ^ r) := by rw [hpow]; ring
    rw [hexp, hpar]; ring
  rw [← hsplit, hsum_neg]

/-- **Theorem 8, Part 1 (`n = p - 1`, `p` odd prime)**: For any odd prime `p`
and every vertex `u : Fin (p - 1)`, `blowUp 2 (pathGraph (p - 1))` exhibits PGST between
`(0, u)` and `(1, u)`. -/
theorem hasPrettyGoodStateTransfer_blowUp_two_pathGraph_prime_sub_one
    {p : ℕ} (hp : Nat.Prime p) (hp_odd : Odd p) (u : Fin (p - 1)) :
    (blowUp 2 (pathGraph (p - 1))).HasPrettyGoodStateTransfer (0, u) (1, u) := by
  obtain ⟨m, rfl⟩ := hp_odd
  have hm1 : 1 ≤ m := by have := hp.two_le; omega
  let β : Fin ((2 * m + 1 - 1) / 2 - 1) → ℝ := fun k ↦
    2 * Real.cos (Real.pi * ((k.val : ℝ) + 2) / ((2 * m + 1 : ℕ) : ℝ))
  let θ₀ : ℝ := 2 * Real.cos (Real.pi * 1 / ((2 * m + 1 : ℕ) : ℝ))
  let a : Fin ((2 * m + 1 - 1) / 2 - 1) → ℤ := fun k ↦ (-1 : ℤ) ^ (k.val + 1)
  have hrel : θ₀ = 1 - ∑ k : Fin ((2 * m + 1 - 1) / 2 - 1), (a k : ℝ) * β k := by
    have halt := sum_alt_two_cos_prime hm1
    have hsplit : ∑ r ∈ Finset.range m, ((-1 : ℝ) ^ r) *
          (2 * Real.cos (Real.pi * ((r : ℝ) + 1) / ((2 * m + 1 : ℕ) : ℝ))) =
        θ₀ + ∑ k : Fin ((2 * m + 1 - 1) / 2 - 1), (a k : ℝ) * β k := by
      nth_rw 1 [show m = (m - 1) + 1 by omega]
      rw [Finset.sum_range_succ']
      simp only [pow_zero, one_mul, Nat.cast_zero, zero_add, mul_one, θ₀]
      rw [add_comm]
      congr 1
      have hlen : m - 1 = (2 * m + 1 - 1) / 2 - 1 := by omega
      rw [← Fin.sum_univ_eq_sum_range]
      refine Fintype.sum_equiv (finCongr hlen) _ _ fun r ↦ ?_
      simp only [a, β, finCongr_apply, Fin.val_cast, Nat.cast_add, Nat.cast_one, Int.cast_pow,
        Int.cast_neg, Int.cast_one]
      rw [show (r.val : ℝ) + 1 + 1 = (r.val : ℝ) + 2 by ring]
    linarith
  refine hasPGST_blowUp_two_of_pm_linearIndependent_add_rel
    (pathGraph (2 * m + 1 - 1)) u β (linearIndependent_one_cos_prime_tail hp ⟨m, rfl⟩)
    θ₀ a hrel fun θ hθ ↦ ?_
  obtain ⟨j, rfl, _⟩ := (mem_eigenvalueSupport_pathGraph_iff_exists (2 * m + 1 - 1) u θ).mp hθ
  obtain ⟨k, hk⟩ := pathAdjEigenvalue_mem_pm_half
    (by omega : (2 * m + 1 - 1) / 2 ≤ (2 * m + 1 - 1) / 2) j
    (fun hodd ↦ False.elim (Nat.not_even_iff_odd.mpr hodd ⟨m, by omega⟩))
  have hk_mem : (∃ i : Fin ((2 * m + 1 - 1) / 2 - 1),
      2 * Real.cos (Real.pi * ((k.val : ℝ) + 1) / ((2 * m + 1 : ℕ) : ℝ)) = β i ∨
      2 * Real.cos (Real.pi * ((k.val : ℝ) + 1) / ((2 * m + 1 : ℕ) : ℝ)) = -β i) ∨
      2 * Real.cos (Real.pi * ((k.val : ℝ) + 1) / ((2 * m + 1 : ℕ) : ℝ)) = θ₀ ∨
      2 * Real.cos (Real.pi * ((k.val : ℝ) + 1) / ((2 * m + 1 : ℕ) : ℝ)) = -θ₀ := by
    by_cases hk0 : k.val = 0
    · right; left; simp [θ₀, hk0]
    · left; refine ⟨⟨k.val - 1, by have := k.isLt; omega⟩, Or.inl ?_⟩
      dsimp [β]; congr 3; rw [Nat.cast_sub (by omega)]; ring
  have hneg_mem : ∀ s : ℝ,
      ((∃ i : Fin ((2 * m + 1 - 1) / 2 - 1), s = β i ∨ s = -β i) ∨ s = θ₀ ∨ s = -θ₀) →
      ((∃ i : Fin ((2 * m + 1 - 1) / 2 - 1), -s = β i ∨ -s = -β i) ∨ -s = θ₀ ∨ -s = -θ₀) := by
    rintro s (⟨i, rfl | rfl⟩ | rfl | rfl)
    · left; exact ⟨i, Or.inr rfl⟩
    · left; exact ⟨i, Or.inl (neg_neg _)⟩
    · right; right; rfl
    · right; left; exact neg_neg _
  rcases hk with hpos | hneg
  · rwa [hpos, show 2 * m + 1 - 1 + 1 = 2 * m + 1 by omega]
  · rw [hneg, show 2 * m + 1 - 1 + 1 = 2 * m + 1 by omega]
    exact hneg_mem _ hk_mem

/-- **Theorem 8, boundary `p = 2` (`n = 1`)**: `blowUp 2 (pathGraph 1)` has
no PGST between `(0, 0)` and `(1, 0)` since `0 ∈ (pathGraph 1).eigenvalueSupport 0`. -/
theorem not_hasPrettyGoodStateTransfer_blowUp_two_pathGraph_one :
    ¬ (blowUp 2 (pathGraph 1)).HasPrettyGoodStateTransfer (0, (0 : Fin 1)) (1, (0 : Fin 1)) :=
  not_hasPrettyGoodStateTransfer_blowUp_two_of_zero_mem_support (pathGraph 1)
    ((zero_mem_eigenvalueSupport_pathGraph_iff 1 0).mpr ⟨⟨0, rfl⟩, ⟨0, rfl⟩⟩)

/-- **Theorem 8, Part 2a (`n = 2p - 1`, `p` odd prime)**: For any odd prime `p`
and `u : Fin (2 * p - 1)`, `blowUp 2 (pathGraph (2 * p - 1))` exhibits PGST between `(0, u)`
and `(1, u)` if and only if `Odd u.val` (i.e. 1-based vertex index `u.val + 1` is even). -/
theorem hasPGST_blowUp_two_pathGraph_two_mul_prime_sub_one_iff
    {p : ℕ} (hp : Nat.Prime p) (hp_odd : Odd p) (u : Fin (2 * p - 1)) :
    (blowUp 2 (pathGraph (2 * p - 1))).HasPrettyGoodStateTransfer (0, u) (1, u) ↔ Odd u.val := by
  obtain ⟨m, rfl⟩ := hp_odd
  have hm1 : 1 ≤ m := by have := hp.two_le; omega
  constructor
  · intro hpgst; by_contra hnot_odd
    exact not_hasPrettyGoodStateTransfer_blowUp_two_of_zero_mem_support
      (pathGraph (2 * (2 * m + 1) - 1))
      ((zero_mem_eigenvalueSupport_pathGraph_iff (2 * (2 * m + 1) - 1) u).mpr
        ⟨⟨2 * m, by omega⟩, Nat.not_odd_iff_even.mp hnot_odd⟩) hpgst
  · intro hodd_u
    let β : Fin (2 * m + 1 - 2) → ℝ := fun k ↦
      2 * Real.cos (Real.pi * ((k.val : ℝ) + 1) / ((2 * (2 * m + 1) : ℕ) : ℝ))
    let c₀ : ℝ :=
      2 * Real.cos (Real.pi * ((2 * m : ℕ) : ℝ) / ((2 * (2 * m + 1) : ℕ) : ℝ))
    let θ₀ : ℝ := (-1 : ℝ) ^ (m - 1) * c₀
    let a : Fin (2 * m + 1 - 2) → ℤ := fun k ↦
      if k.val % 2 = 1 then (-1 : ℤ) ^ (k.val / 2) else 0
    have hrel : θ₀ = 1 - ∑ k : Fin (2 * m + 1 - 2), (a k : ℝ) * β k := by
      have halt := sum_alt_two_cos_prime hm1
      have hsplit : ∑ r ∈ Finset.range m, ((-1 : ℝ) ^ r) *
            (2 * Real.cos (Real.pi * ((r : ℝ) + 1) / ((2 * m + 1 : ℕ) : ℝ))) =
          θ₀ + ∑ k : Fin (2 * m + 1 - 2), (a k : ℝ) * β k := by
        nth_rw 1 [show m = (m - 1) + 1 by omega]
        rw [Finset.sum_range_succ]
        have hlast : (-1 : ℝ) ^ (m - 1) *
            (2 * Real.cos (Real.pi * (((m - 1 : ℕ) : ℝ) + 1) / ((2 * m + 1 : ℕ) : ℝ))) = θ₀ := by
          dsimp [θ₀, c₀]; congr 3
          rw [Nat.cast_sub hm1]; push_cast; field_simp; ring
        rw [hlast, add_comm]
        congr 1
        have hsum_even : ∑ k : Fin (2 * m + 1 - 2), (a k : ℝ) * β k =
            ∑ r ∈ Finset.range (m - 1), ((-1 : ℝ) ^ r) *
              (2 * Real.cos (Real.pi * ((r : ℝ) + 1) / ((2 * m + 1 : ℕ) : ℝ))) := by
          have hpair : ∀ M : ℕ, (hM : 2 * M + 1 ≤ 2 * m + 1 - 2) →
              ∑ r ∈ Finset.range M,
                ((if (2 * r) % 2 = 1 then ((-1 : ℤ) ^ ((2 * r) / 2) : ℝ) else 0) *
                    (2 * Real.cos (Real.pi * ((2 * r : ℝ) + 1) / ((2 * (2 * m + 1) : ℕ) : ℝ))) +
                  (if (2 * r + 1) % 2 = 1 then ((-1 : ℤ) ^ ((2 * r + 1) / 2) : ℝ) else 0) *
                    (2 * Real.cos
                      (Real.pi * ((2 * r + 1 : ℝ) + 1) / ((2 * (2 * m + 1) : ℕ) : ℝ)))) =
              ∑ r ∈ Finset.range M, ((-1 : ℝ) ^ r) *
                (2 * Real.cos (Real.pi * ((r : ℝ) + 1) / ((2 * m + 1 : ℕ) : ℝ))) := by
            intro M _
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            have he : (2 * r) % 2 = 0 := by omega
            have ho : (2 * r + 1) % 2 = 1 := by omega
            have hd : (2 * r + 1) / 2 = r := by omega
            rw [ite_eq_right (by omega), zero_mul, zero_add, ite_eq_left ho, hd]
            congr 1
            · push_cast; rfl
            · congr 2; push_cast; field_simp; ring
          have hfin : ∑ k : Fin (2 * m + 1 - 2), (a k : ℝ) * β k =
              ∑ i ∈ Finset.range (2 * (m - 1) + 1),
                (if i % 2 = 1 then ((-1 : ℤ) ^ (i / 2) : ℝ) else 0) *
                  (2 * Real.cos (Real.pi * ((i : ℝ) + 1) / ((2 * (2 * m + 1) : ℕ) : ℝ))) := by
            have hlen : 2 * m + 1 - 2 = 2 * (m - 1) + 1 := by omega
            dsimp only [a, β]
            rw [Fin.sum_univ_eq_sum_range (fun i : ℕ ↦
              ((if i % 2 = 1 then (-1 : ℤ) ^ (i / 2) else 0 : ℤ) : ℝ) *
                (2 * Real.cos (Real.pi * ((i : ℝ) + 1) / ((2 * (2 * m + 1) : ℕ) : ℝ)))), hlen]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            split_ifs <;> simp
          rw [hfin, Finset.sum_range_succ]
          have hlast0 : (if (2 * (m - 1)) % 2 = 1 then ((-1 : ℤ) ^ ((2 * (m - 1)) / 2) : ℝ)
              else 0) *
              (2 * Real.cos (Real.pi * (((2 * (m - 1) : ℕ) : ℝ) + 1) /
                ((2 * (2 * m + 1) : ℕ) : ℝ))) = 0 := by
            rw [ite_eq_right (by omega), zero_mul]
          rw [hlast0, add_zero]
          have hpair_ind : ∀ M : ℕ, ∑ i ∈ Finset.range (2 * M),
              (if i % 2 = 1 then ((-1 : ℤ) ^ (i / 2) : ℝ) else 0) *
                (2 * Real.cos (Real.pi * ((i : ℝ) + 1) / ((2 * (2 * m + 1) : ℕ) : ℝ))) =
              ∑ r ∈ Finset.range M,
                ((if (2 * r) % 2 = 1 then ((-1 : ℤ) ^ ((2 * r) / 2) : ℝ) else 0) *
                    (2 * Real.cos (Real.pi * ((2 * r : ℝ) + 1) / ((2 * (2 * m + 1) : ℕ) : ℝ))) +
                  (if (2 * r + 1) % 2 = 1 then ((-1 : ℤ) ^ ((2 * r + 1) / 2) : ℝ) else 0) *
                    (2 * Real.cos
                      (Real.pi * ((2 * r + 1 : ℝ) + 1) / ((2 * (2 * m + 1) : ℕ) : ℝ)))) := by
            intro M
            induction M with
            | zero => simp
            | succ n ih =>
              rw [show 2 * (n + 1) = 2 * n + 2 by ring, Finset.sum_range_succ,
                Finset.sum_range_succ, Finset.sum_range_succ, ih]; push_cast; ring
          rw [hpair_ind (m - 1), hpair (m - 1) (by omega)]
        exact hsum_even.symm
      linarith
    refine hasPGST_blowUp_two_of_pm_linearIndependent_add_rel
      (pathGraph (2 * (2 * m + 1) - 1)) u β
      (linearIndependent_one_cos_two_mul_prime_init hp ⟨m, rfl⟩) θ₀ a hrel fun θ hθ ↦ ?_
    obtain ⟨j, rfl, hdvd⟩ :=
      (mem_eigenvalueSupport_pathGraph_iff_exists (2 * (2 * m + 1) - 1) u θ).mp hθ
    obtain ⟨k, hk⟩ := pathAdjEigenvalue_mem_pm_half
      (by omega : (2 * (2 * m + 1) - 1) / 2 ≤ 2 * m) j fun _ hmid ↦ by
        apply hdvd; obtain ⟨r, hr⟩ := hodd_u; refine ⟨r + 1, ?_⟩
        rw [hmid, show 2 * (2 * m + 1) - 1 + 1 = 2 * (2 * m + 1) by omega,
          show (2 * (2 * m + 1) - 1) / 2 + 1 = 2 * m + 1 by omega,
          show u.val + 1 = 2 * (r + 1) by omega]; ring
    have hc0_pm : c₀ = θ₀ ∨ c₀ = -θ₀ := by
      rcases neg_one_pow_eq_or ℝ (m - 1) with h1 | h1
      · left; dsimp [θ₀]; rw [h1, one_mul]
      · right; dsimp [θ₀]; rw [h1]; ring
    have hk_mem : (∃ i : Fin (2 * m + 1 - 2),
        2 * Real.cos (Real.pi * ((k.val : ℝ) + 1) / ((2 * (2 * m + 1) : ℕ) : ℝ)) = β i ∨
        2 * Real.cos (Real.pi * ((k.val : ℝ) + 1) / ((2 * (2 * m + 1) : ℕ) : ℝ)) = -β i) ∨
        2 * Real.cos (Real.pi * ((k.val : ℝ) + 1) / ((2 * (2 * m + 1) : ℕ) : ℝ)) = θ₀ ∨
        2 * Real.cos (Real.pi * ((k.val : ℝ) + 1) / ((2 * (2 * m + 1) : ℕ) : ℝ)) = -θ₀ := by
      by_cases hlast : k.val = 2 * m - 1
      · right
        have hs' : 2 * Real.cos (Real.pi * ((k.val : ℝ) + 1) / ((2 * (2 * m + 1) : ℕ) : ℝ)) =
            c₀ := by
          rw [hlast]; dsimp [c₀]; congr 3
          rw [Nat.cast_sub (by omega)]; push_cast; ring
        rwa [hs']
      · left; exact ⟨⟨k.val, by have := k.isLt; omega⟩, Or.inl rfl⟩
    have hneg_mem : ∀ s : ℝ,
        ((∃ i : Fin (2 * m + 1 - 2), s = β i ∨ s = -β i) ∨ s = θ₀ ∨ s = -θ₀) →
        ((∃ i : Fin (2 * m + 1 - 2), -s = β i ∨ -s = -β i) ∨ -s = θ₀ ∨ -s = -θ₀) := by
      rintro s (⟨i, rfl | rfl⟩ | rfl | rfl)
      · left; exact ⟨i, Or.inr rfl⟩
      · left; exact ⟨i, Or.inl (neg_neg _)⟩
      · right; right; rfl
      · right; left; exact neg_neg _
    rcases hk with hpos | hneg
    · rwa [hpos, show 2 * (2 * m + 1) - 1 + 1 = 2 * (2 * m + 1) by omega]
    · rw [hneg, show 2 * (2 * m + 1) - 1 + 1 = 2 * (2 * m + 1) by omega]
      exact hneg_mem _ hk_mem

/-- **Theorem 8, Part 2b (`n = 2^t - 1`, `2 ≤ t`)**: For `2 ≤ t` and
`u : Fin (2 ^ t - 1)`, `blowUp 2 (pathGraph (2 ^ t - 1))` exhibits PGST between `(0, u)`
and `(1, u)` if and only if `Odd u.val` (i.e. 1-based vertex index `u.val + 1` is even). -/
theorem hasPrettyGoodStateTransfer_blowUp_two_pathGraph_two_pow_sub_one_iff
    {t : ℕ} (ht : 2 ≤ t) (u : Fin (2 ^ t - 1)) :
    (blowUp 2 (pathGraph (2 ^ t - 1))).HasPrettyGoodStateTransfer (0, u) (1, u) ↔ Odd u.val := by
  have hN4 : 4 ≤ 2 ^ t := le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by omega) ht)
  obtain ⟨k, hk⟩ := Even.pow_of_ne_zero (even_two : Even (2 : ℕ)) (by omega : t ≠ 0)
  constructor
  · intro hpgst; by_contra hnot_odd
    exact not_hasPrettyGoodStateTransfer_blowUp_two_of_zero_mem_support (pathGraph (2 ^ t - 1))
      ((zero_mem_eigenvalueSupport_pathGraph_iff (2 ^ t - 1) u).mpr
        ⟨⟨k - 1, by omega⟩, Nat.not_odd_iff_even.mp hnot_odd⟩) hpgst
  · intro hodd_u
    refine hasPrettyGoodStateTransfer_blowUp_two_of_support_subset_pm_linearIndependent
      (pathGraph (2 ^ t - 1)) u
      (fun k : Fin ((2 ^ t - 1) / 2) ↦
        2 * Real.cos (Real.pi * ((k.val : ℝ) + 1) / ((2 ^ t : ℕ) : ℝ)))
      (linearIndependent_one_cos_two_pow ht) fun θ hθ ↦ ?_
    obtain ⟨j, rfl, hdvd⟩ := (mem_eigenvalueSupport_pathGraph_iff_exists (2 ^ t - 1) u θ).mp hθ
    have h := pathAdjEigenvalue_mem_pm_half le_rfl j fun _ hmid ↦ by
      apply hdvd; obtain ⟨r, hr⟩ := hodd_u; refine ⟨r + 1, ?_⟩
      rw [hmid, show 2 ^ t - 1 + 1 = 2 * k by omega, show (2 ^ t - 1) / 2 + 1 = k by omega,
        show u.val + 1 = 2 * (r + 1) by omega]; ring
    simpa only [show 2 ^ t - 1 + 1 = 2 ^ t by omega] using h

/-- **Theorem 8, `p = 2` case of `2p - 1` (`n = 3`)**: `blowUp 2 (pathGraph 3)`
exhibits PGST between `(0, u)` and `(1, u)` if and only if `Odd u.val` (i.e. `u = 1`). -/
theorem hasPGST_blowUp_two_pathGraph_three_iff (u : Fin 3) :
    (blowUp 2 (pathGraph 3)).HasPrettyGoodStateTransfer (0, u) (1, u) ↔ Odd u.val :=
  hasPrettyGoodStateTransfer_blowUp_two_pathGraph_two_pow_sub_one_iff (t := 2) (by decide) u

/-- **Theorem 8, Part 2a (all primes `p`)**: For every prime `p` (including
`p = 2`) and `u : Fin (2 * p - 1)`, `blowUp 2 (pathGraph (2 * p - 1))` exhibits PGST between
`(0, u)` and `(1, u)` if and only if `Odd u.val`. -/
theorem hasPGST_blowUp_two_pathGraph_two_mul_prime_sub_one_iff_of_prime
    {p : ℕ} (hp : Nat.Prime p) (u : Fin (2 * p - 1)) :
    (blowUp 2 (pathGraph (2 * p - 1))).HasPrettyGoodStateTransfer (0, u) (1, u) ↔ Odd u.val := by
  rcases hp.eq_two_or_odd' with rfl | hp_odd
  · exact hasPGST_blowUp_two_pathGraph_three_iff u
  · exact hasPGST_blowUp_two_pathGraph_two_mul_prime_sub_one_iff hp hp_odd u

/-- Alternating root-of-unity cosine identity: for odd `q ≥ 3` and `step ≥ 2`,
`∑_{i=0}^{q-1} (-1)^i * pathAdjEigenvalue (q * step - 1) ⟨i * step, _⟩ = 0`. -/
theorem geom_sum_pathAdjEigenvalue_eq_zero {q step : ℕ} (hq3 : 3 ≤ q) (hq_odd : Odd q)
    (hstep : 2 ≤ step) :
    ∑ i : Fin q, ((-1 : ℤ) ^ i.val : ℝ) *
      pathAdjEigenvalue (q * step - 1) ⟨i.val * step, by
        have hle : i.val * step + step ≤ q * step := by
          simpa [Nat.succ_mul] using Nat.mul_le_mul_right step i.isLt
        omega⟩ = 0 := by
  have hN_pos : 0 < q * step := by nlinarith
  let ω : ℂ := Complex.exp (((Real.pi / (q : ℝ) : ℝ) : ℂ) * Complex.I)
  have hq_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hω_pow : ω ^ q = -1 := by
    dsimp only [ω]; rw [← Complex.exp_nat_mul]
    have harg : (q : ℂ) * (((Real.pi / (q : ℝ) : ℝ) : ℂ) * Complex.I) = Real.pi * Complex.I := by
      push_cast; field_simp [hq_ne]
    rw [harg, Complex.exp_pi_mul_I]
  have hω_ne : 1 + ω ≠ 0 := by
    intro h0
    have h1 : ω = -1 := eq_neg_of_add_eq_zero_right h0
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp (h1.trans Complex.exp_pi_mul_I.symm)
    rw [show (Real.pi : ℂ) * Complex.I + (k : ℂ) * (2 * Real.pi * Complex.I) =
      ((Real.pi + (k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I by push_cast; ring] at hk
    have him := congrArg Complex.im hk
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_one, mul_zero, add_zero] at him
    have hk_eq : (1 : ℝ) = (1 + 2 * (k : ℝ)) * (q : ℝ) := by
      have hmul := congrArg (fun x : ℝ ↦ x * (q : ℝ) / Real.pi) him
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      have hqr : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hpi, hqr] at hmul; linarith
    have hk_int : (1 : ℤ) = (1 + 2 * k) * (q : ℤ) := by exact_mod_cast hk_eq
    have hdvd : (q : ℤ) ∣ 1 := ⟨1 + 2 * k, by linarith⟩
    have := Int.le_of_dvd zero_lt_one hdvd; omega
  have hgeom : ∑ i ∈ Finset.range q, (-ω) ^ i = 0 := by
    have hg := geom_sum_mul (-ω) q
    rw [neg_pow, hq_odd.neg_one_pow, hω_pow, show (-1 : ℂ) * -1 = 1 by ring, sub_self] at hg
    exact (mul_eq_zero.mp hg).resolve_right (fun h ↦ hω_ne (by linear_combination -h))
  let α₀ : ℂ := Complex.exp (Complex.I * (Real.pi / ((q * step : ℕ) : ℝ)))
  have hsum_c : ∑ i : Fin q, ((-1 : ℤ) ^ i.val : ℝ) *
      Complex.exp (Complex.I *
        ((((i.val * step + 1 : ℕ) : ℝ) * Real.pi / ((q * step : ℕ) : ℝ) : ℝ) : ℂ)) = 0 := by
    have hterm (i : Fin q) : ((-1 : ℤ) ^ i.val : ℝ) *
        Complex.exp (Complex.I *
          ((((i.val * step + 1 : ℕ) : ℝ) * Real.pi / ((q * step : ℕ) : ℝ) : ℝ) : ℂ)) =
        α₀ * (-ω) ^ i.val := by
      dsimp only [α₀, ω]
      rw [neg_pow, ← Complex.exp_nat_mul, ← mul_assoc, mul_comm α₀, mul_assoc, ← Complex.exp_add]
      push_cast; congr 2
      have hs_ne : (step : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hq_ne, hs_ne]; ring
    simp_rw [hterm, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range, hgeom, mul_zero]
  have hre := congrArg Complex.re hsum_c
  simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, Complex.zero_re] at hre
  have hcos_eq : ∀ i : Fin q,
      ((-1 : ℤ) ^ i.val : ℝ) * pathAdjEigenvalue (q * step - 1) ⟨i.val * step, by
        have hle : i.val * step + step ≤ q * step := by
          simpa [Nat.succ_mul] using Nat.mul_le_mul_right step i.isLt
        omega⟩ =
      2 * (((-1 : ℤ) ^ i.val : ℝ) *
        (Complex.exp (Complex.I *
          ((((i.val * step + 1 : ℕ) : ℝ) * Real.pi / ((q * step : ℕ) : ℝ) : ℝ) : ℂ))).re) := by
    intro i
    simp only [pathAdjEigenvalue_apply]
    rw [show Complex.I *
          ((((i.val * step + 1 : ℕ) : ℝ) * Real.pi / ((q * step : ℕ) : ℝ) : ℝ) : ℂ) =
        ((((i.val * step + 1 : ℕ) : ℝ) * Real.pi / ((q * step : ℕ) : ℝ) : ℝ) : ℂ) *
          Complex.I by ring,
      Complex.exp_ofReal_mul_I_re,
      show ((q * step - 1 : ℕ) : ℝ) + 1 = ((q * step : ℕ) : ℝ) by
        exact_mod_cast (show q * step - 1 + 1 = q * step by omega)]
    push_cast; ring
  simp_rw [hcos_eq, ← Finset.mul_sum, hre, mul_zero]

private lemma odd_sum_neg_one_pow {q : ℕ} (hq : Odd q) : Odd (∑ i : Fin q, (-1 : ℤ) ^ i.val) := by
  obtain ⟨m, rfl⟩ := hq
  rw [Fin.sum_univ_eq_sum_range]
  have h : ∑ i ∈ Finset.range (2 * m + 1), (-1 : ℤ) ^ i = 1 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by ring, Finset.sum_range_succ,
        Finset.sum_range_succ, ih, Odd.neg_one_pow ⟨m, rfl⟩,
        Even.neg_one_pow ⟨m + 1, by ring⟩]; ring
  rw [h]; exact odd_one

private lemma not_hasPGST_pathGraph_of_odd_step {N q step : ℕ} (u : Fin (N - 1))
    (hN : q * step = N) (hq3 : 3 ≤ q) (hq_odd : Odd q) (hstep : 2 ≤ step)
    (hndvd : ∀ i : Fin q, ¬ ((N / Nat.gcd N (u.val + 1)) ∣ i.val * step + 1)) :
    ¬ (blowUp 2 (pathGraph (N - 1))).HasPrettyGoodStateTransfer (0, u) (1, u) := by
  have hN_pos : 0 < N := by nlinarith
  have ha_lt : u.val + 1 < N := by have := u.isLt; omega
  refine not_hasPrettyGoodStateTransfer_blowUp_two_of_odd_int_relation (pathGraph (N - 1)) u
    (fun i : Fin q ↦ pathAdjEigenvalue (N - 1) ⟨i.val * step, by
      have hle : i.val * step + step ≤ q * step := by
        simpa [Nat.succ_mul] using Nat.mul_le_mul_right step i.isLt
      omega⟩)
    (fun i : Fin q ↦ (-1 : ℤ) ^ i.val)
    (fun i ↦ (eigenvalueSupport_pathGraph_iff (N - 1) u _).mpr ?_)
    ?_ (odd_sum_neg_one_pow hq_odd)
  · rw [show N - 1 + 1 = N by omega]
    intro hdvd; apply hndvd i
    have hg_pos : 0 < Nat.gcd N (u.val + 1) := Nat.gcd_pos_of_pos_left _ hN_pos
    have h1 : (N / Nat.gcd N (u.val + 1)) * Nat.gcd N (u.val + 1) ∣
        ((u.val + 1) / Nat.gcd N (u.val + 1)) * Nat.gcd N (u.val + 1) * (i.val * step + 1) := by
      rw [Nat.div_mul_cancel (Nat.gcd_dvd_left N _), Nat.div_mul_cancel (Nat.gcd_dvd_right N _)]
      exact hdvd
    rw [mul_right_comm] at h1
    exact (Nat.coprime_div_gcd_div_gcd hg_pos).dvd_of_dvd_mul_left
      ((Nat.mul_dvd_mul_iff_right hg_pos).mp h1)
  · subst hN
    simpa only [Int.cast_pow, Int.cast_neg, Int.cast_one] using
      geom_sum_pathAdjEigenvalue_eq_zero hq3 hq_odd hstep

/-- **Theorem 9, Part 1**: For `n = 2 ^ t * r - 1` where `1 < r`, `Odd r`,
and `¬ Nat.Prime r` (i.e. `r` is an odd composite number), `blowUp 2 (pathGraph n)` does not
exhibit PGST between `(0, u)` and `(1, u)` for any `u : Fin n`. -/
theorem not_hasPrettyGoodStateTransfer_blowUp_two_pathGraph_of_not_prime
    {t r : ℕ} (hr1 : 1 < r) (hr_odd : Odd r) (hr_comp : ¬ Nat.Prime r)
    (u : Fin (2 ^ t * r - 1)) :
    ¬ (blowUp 2 (pathGraph (2 ^ t * r - 1))).HasPrettyGoodStateTransfer (0, u) (1, u) := by
  let N := 2 ^ t * r
  have hN_pos : 0 < N := mul_pos (pow_pos (by omega) t) (by omega)
  have ha_lt : u.val + 1 < N := by have := u.isLt; dsimp [N]; omega
  let d := N / Nat.gcd N (u.val + 1)
  have hd_dvd_N : d ∣ N := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left N _)
  have hd2 : 2 ≤ d := by
    have hg_le : Nat.gcd N (u.val + 1) ≤ u.val + 1 := Nat.gcd_le_right N (by omega)
    have hmul : d * Nat.gcd N (u.val + 1) = N := Nat.div_mul_cancel (Nat.gcd_dvd_left N _)
    have hd_ne0 : d ≠ 0 := fun h ↦ by rw [h, zero_mul] at hmul; omega
    nlinarith
  have hodd_quo {p : ℕ} (hp : Nat.Prime p) (hpr : p ∣ r) : Odd (r / p) ∧ 3 ≤ r / p := by
    obtain ⟨k, hk⟩ := hpr
    rw [hk, Nat.mul_div_cancel_left k hp.pos]
    rw [hk] at hr_odd
    have hk_odd : Odd k := (Nat.odd_mul.mp hr_odd).2
    have hk_ne1 : k ≠ 1 := fun h1 ↦ hr_comp (by rw [hk, h1, mul_one]; exact hp)
    obtain ⟨m, hm⟩ := hk_odd; exact ⟨⟨m, hm⟩, by omega⟩
  by_cases hodd_prime : ∃ p : ℕ, Nat.Prime p ∧ Odd p ∧ p ∣ d
  · obtain ⟨p, hp, hp_odd, hpd⟩ := hodd_prime
    have hpr : p ∣ r := by
      rcases hp.dvd_mul.mp (hpd.trans hd_dvd_N) with hp2 | hpr
      · have := Nat.le_of_dvd (by omega) (hp.dvd_of_dvd_pow hp2)
        have := hp.two_le; obtain ⟨k, rfl⟩ := hp_odd; omega
      · exact hpr
    obtain ⟨hq_odd, hq3⟩ := hodd_quo hp hpr
    have hstep : 2 ≤ 2 ^ t * p := by
      have := hp.two_le; have := Nat.one_le_two_pow (n := t); nlinarith
    have hN_eq : r / p * (2 ^ t * p) = N := by
      dsimp [N]; rw [← mul_assoc, mul_comm (r / p), mul_assoc, Nat.div_mul_cancel hpr, mul_comm]
    refine not_hasPGST_pathGraph_of_odd_step u hN_eq hq3 hq_odd hstep fun i hdx ↦ ?_
    have hp1 : p ∣ 1 := (Nat.dvd_add_right ⟨i.val * 2 ^ t, by ring⟩).mp (hpd.trans hdx)
    have := Nat.le_of_dvd zero_lt_one hp1; have := hp.two_le; omega
  · push Not at hodd_prime
    have h2d : 2 ∣ d := by
      obtain ⟨p, hpp, hpd⟩ := Nat.exists_prime_and_dvd (by omega : d ≠ 1)
      rcases Nat.even_or_odd p with hev | hodd
      · rwa [← hpp.even_iff.mp hev]
      · exact False.elim (hodd_prime p hpp hodd hpd)
    have ht0 : t ≠ 0 := by
      intro ht0
      subst ht0
      simp only [pow_zero, one_mul, N] at hd_dvd_N
      have h2r : 2 ∣ r := h2d.trans hd_dvd_N
      obtain ⟨k, rfl⟩ := hr_odd
      omega
    let p := r.minFac
    have hp : Nat.Prime p := Nat.minFac_prime (by omega)
    have hpr : p ∣ r := Nat.minFac_dvd r
    obtain ⟨hq_odd, hq3⟩ := hodd_quo hp hpr
    have hstep : 2 ≤ 2 ^ t * p := by
      have := hp.two_le; have := Nat.one_le_two_pow (n := t); nlinarith
    have hN_eq : r / p * (2 ^ t * p) = N := by
      dsimp [N]; rw [← mul_assoc, mul_comm (r / p), mul_assoc, Nat.div_mul_cancel hpr, mul_comm]
    refine not_hasPGST_pathGraph_of_odd_step u hN_eq hq3 hq_odd hstep fun i hdx ↦ ?_
    have h2x : 2 ∣ i.val * (2 ^ t * p) + 1 := h2d.trans hdx
    have h2_even : 2 ∣ i.val * (2 ^ t * p) :=
      dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self 2 ht0) p) i.val
    obtain ⟨a, ha⟩ := h2x; obtain ⟨b, hb⟩ := h2_even; omega

/-- **Theorem 9, Part 2**: For `n = 2 ^ t * r - 1` where `1 ≤ t`, `Nat.Prime r`,
`Odd r`, and `¬ (2 ^ (t - 1) ∣ u.val + 1)` (i.e. 1-based vertex index is not a multiple of
`2 ^ (t - 1)`), `blowUp 2 (pathGraph n)` does not exhibit PGST between `(0, u)` and `(1, u)`. -/
theorem not_hasPrettyGoodStateTransfer_blowUp_two_pathGraph_of_not_dvd
    {t r : ℕ} (ht : 1 ≤ t) (hr : Nat.Prime r) (hr_odd : Odd r)
    (u : Fin (2 ^ t * r - 1)) (hndvd : ¬ (2 ^ (t - 1) ∣ u.val + 1)) :
    ¬ (blowUp 2 (pathGraph (2 ^ t * r - 1))).HasPrettyGoodStateTransfer (0, u) (1, u) := by
  let N := 2 ^ t * r
  let d := N / Nat.gcd N (u.val + 1)
  have h2d : 2 ∣ d := by
    by_contra hnot2
    have hmul : d * Nat.gcd N (u.val + 1) = N := Nat.div_mul_cancel (Nat.gcd_dvd_left N _)
    have h2t : 2 ^ t ∣ Nat.gcd N (u.val + 1) := by
      refine Nat.Coprime.dvd_of_dvd_mul_left
        (Nat.Coprime.pow_left t (Nat.prime_two.coprime_iff_not_dvd.mpr hnot2)) ?_
      rw [hmul]; exact dvd_mul_right (2 ^ t) r
    exact hndvd ((Nat.pow_dvd_pow 2 (by omega)).trans (h2t.trans (Nat.gcd_dvd_right N _)))
  have hr3 : 3 ≤ r := by have := hr.two_le; obtain ⟨m, rfl⟩ := hr_odd; omega
  have hstep : 2 ≤ 2 ^ t := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by omega) ht)
  refine not_hasPGST_pathGraph_of_odd_step u (mul_comm r (2 ^ t)) hr3 hr_odd hstep fun i hdx ↦ ?_
  have h2x : 2 ∣ i.val * 2 ^ t + 1 := h2d.trans hdx
  have h2_pow : 2 ∣ i.val * 2 ^ t :=
    dvd_mul_of_dvd_right (dvd_pow_self 2 (by omega : t ≠ 0)) i.val
  omega

end TheoremEightAndNine

end Papers.arxiv_2308_13887
