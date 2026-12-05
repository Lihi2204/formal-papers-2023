module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruge Lin, "Entanglement Trajectory and its
   Boundary", arXiv:2303.13587v5, https://arxiv.org/abs/2303.13587, DOI:
   https://doi.org/10.22331/q-2024-03-14-1282. Original paper copyright (c) 2023 Ruge Lin,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Order.Filter.Defs
public import Mathlib.Topology.Defs.Basic
public import Papers.arxiv_2303_13587.Defs

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Almost-Prime States and Their Unions (`arXiv:2303.13587v5`, Sec. 4.4)

Formalizes `k`-almost prime states `|ℙ_k⟩`, unions `|𝕌_k⟩`, `n = 4` identities, `k = n - 1`
characterization, vanishing natural-bipartition entropy of `|ℙ_{n-1}⟩` (even `n ≥ 4`), and the
exact rank-2 spectral analysis of `|𝕌_{n-1}⟩` (`S > 0` for even `n ≥ 4`, `n = 4`, `n → ∞`)
using `unionBasisVec₀` (`unionBasisVec₀_def`), `unionBasisVec₁` (`unionBasisVec₁_def`),
`unionMuPlus`, and `unionMuMinus`.
-/

public section

noncomputable section

namespace Papers.arxiv_2303_13587

open scoped BigOperators ComplexOrder Matrix Topology
open Filter

/-! ### Section 1: Basic Identities and Explicit `n = 4` Computations -/

section BasicAndFour

open ArithmeticFunction

/-- `1`-almost prime numbers `< 2 ^ n` are exactly the primes `< 2 ^ n`. -/
theorem almostPrimeSet_one_eq_filter_prime (n : ℕ) :
    almostPrimeSet n 1 = (Finset.range (2 ^ n)).filter Nat.Prime := by
  ext m; simp [mem_almostPrimeSet, cardFactors_eq_one_iff_prime]

/-- The `1`-almost prime state coincides with `|𝕌₁⟩`: `|ℙ⟩ = |ℙ₁⟩ = |𝕌₁⟩`. -/
theorem almostPrimeState_one_eq_union_one (n : ℕ) :
    almostPrimeState n 1 = almostPrimeUnionState n 1 := by
  rw [almostPrimeState_def, almostPrimeUnionState_def, almostPrimeUnionSet_one]

private def cf16 (m : ℕ) : ℕ :=
  if m ∈ ({2, 3, 5, 7, 11, 13} : Finset ℕ) then 1
  else if m ∈ ({4, 6, 9, 10, 14, 15} : Finset ℕ) then 2
  else if m ∈ ({8, 12} : Finset ℕ) then 3 else 0

private lemma cardFactors_lt_16 {m : ℕ} (hm : m < 16) : cardFactors m = cf16 m := by
  have hp {p : ℕ} (h : Nat.Prime p) := cardFactors_apply_prime h
  have h2 := hp (by decide : Nat.Prime 2); have h3 := hp (by decide : Nat.Prime 3)
  have h5 := hp (by decide : Nat.Prime 5); have h7 := hp (by decide : Nat.Prime 7)
  have h11 := hp (by decide : Nat.Prime 11); have h13 := hp (by decide : Nat.Prime 13)
  have hm' (a b : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) := cardFactors_mul ha hb
  have h4 : cardFactors 4 = 2 := by simpa [h2] using hm' 2 2 (by decide) (by decide)
  have h6 : cardFactors 6 = 2 := by simpa [h2, h3] using hm' 2 3 (by decide) (by decide)
  have h8 : cardFactors 8 = 3 := by simpa [h2, h4] using hm' 2 4 (by decide) (by decide)
  have h9 : cardFactors 9 = 2 := by simpa [h3] using hm' 3 3 (by decide) (by decide)
  have h10 : cardFactors 10 = 2 := by simpa [h2, h5] using hm' 2 5 (by decide) (by decide)
  have h12 : cardFactors 12 = 3 := by simpa [h2, h6] using hm' 2 6 (by decide) (by decide)
  have h14 : cardFactors 14 = 2 := by simpa [h2, h7] using hm' 2 7 (by decide) (by decide)
  have h15 : cardFactors 15 = 2 := by simpa [h3, h5] using hm' 3 5 (by decide) (by decide)
  interval_cases m <;>
    simp [cf16, cardFactors_one, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]

private lemma ap_four_filter {k : ℕ} {S : Finset ℕ}
    (hS : S = (Finset.range 16).filter (fun m ↦ cf16 m = k)) : almostPrimeSet 4 k = S := by
  ext m; rw [hS]; simp only [mem_almostPrimeSet, Finset.mem_filter, Finset.mem_range]
  rw [show (2 ^ 4 : ℕ) = 16 by norm_num]
  exact ⟨fun ⟨hm, _⟩ ↦ ⟨hm, by rwa [← cardFactors_lt_16 hm]⟩,
    fun ⟨hm, _⟩ ↦ ⟨hm, by rwa [cardFactors_lt_16 hm]⟩⟩
private lemma apu_four_filter {k : ℕ} {S : Finset ℕ}
    (hS : S = (Finset.range 16).filter (fun m ↦ 1 ≤ cf16 m ∧ cf16 m ≤ k)) :
    almostPrimeUnionSet 4 k = S := by
  ext m; rw [hS]; simp only [mem_almostPrimeUnionSet, Finset.mem_filter, Finset.mem_range]
  rw [show (2 ^ 4 : ℕ) = 16 by norm_num]
  exact ⟨fun ⟨hm, _⟩ ↦ ⟨hm, by rwa [← cardFactors_lt_16 hm]⟩,
    fun ⟨hm, _⟩ ↦ ⟨hm, by rwa [cardFactors_lt_16 hm]⟩⟩

/-- Explicit `n = 4`, `k = 1` almost-prime set `{2, 3, 5, 7, 11, 13}`. -/
theorem almostPrimeSet_four_one : almostPrimeSet 4 1 = {2, 3, 5, 7, 11, 13} :=
  ap_four_filter (by decide)

/-- Explicit `n = 4`, `k = 2` almost-prime set `{4, 6, 9, 10, 14, 15}`. -/
theorem almostPrimeSet_four_two : almostPrimeSet 4 2 = {4, 6, 9, 10, 14, 15} :=
  ap_four_filter (by decide)

/-- Explicit `n = 4`, `k = 3` almost-prime set `{8, 12}`. -/
theorem almostPrimeSet_four_three : almostPrimeSet 4 3 = {8, 12} := ap_four_filter (by decide)

/-- Explicit `n = 4`, `k = 2` almost-prime union set (`12` elements). -/
theorem almostPrimeUnionSet_four_two :
    almostPrimeUnionSet 4 2 = {2, 3, 4, 5, 6, 7, 9, 10, 11, 13, 14, 15} :=
  apu_four_filter (by decide)

/-- Explicit `n = 4`, `k = 3` almost-prime union set (`14` elements). -/
theorem almostPrimeUnionSet_four_three :
    almostPrimeUnionSet 4 3 = {2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15} :=
  apu_four_filter (by decide)

/-- Cardinality of `almostPrimeSet 4 1` is `6`. -/
theorem card_almostPrimeSet_four_one : (almostPrimeSet 4 1).card = 6 := by
  rw [almostPrimeSet_four_one]; decide

/-- Cardinality of `almostPrimeSet 4 2` is `6`. -/
theorem card_almostPrimeSet_four_two : (almostPrimeSet 4 2).card = 6 := by
  rw [almostPrimeSet_four_two]; decide

/-- Cardinality of `almostPrimeSet 4 3` is `2`. -/
theorem card_almostPrimeSet_four_three : (almostPrimeSet 4 3).card = 2 := by
  rw [almostPrimeSet_four_three]; decide

/-- Cardinality of `almostPrimeUnionSet 4 2` is `12`. -/
theorem card_almostPrimeUnionSet_four_two : (almostPrimeUnionSet 4 2).card = 12 := by
  rw [almostPrimeUnionSet_four_two]; decide

/-- Cardinality of `almostPrimeUnionSet 4 3` is `14`. -/
theorem card_almostPrimeUnionSet_four_three : (almostPrimeUnionSet 4 3).card = 14 := by
  rw [almostPrimeUnionSet_four_three]; decide

private lemma dm_red_ap {a b k : ℕ} (hne : (almostPrimeSet (a + b) k).Nonempty) :
    (reducedDensityMatrix (bipartiteSplit a b (almostPrimeState (a + b) k))).IsDensityMatrix := by
  rw [almostPrimeState_def]; exact isDensityMatrix_reducedDensityMatrix
    ((sum_normSq_bipartiteSplit a b _).trans
      (normSq_subsetState_of_subset (almostPrimeSet_subset_range _ _) hne))
private lemma dm_red_apu {a b k : ℕ} (hne : (almostPrimeUnionSet (a + b) k).Nonempty) :
    (reducedDensityMatrix
      (bipartiteSplit a b (almostPrimeUnionState (a + b) k))).IsDensityMatrix := by
  rw [almostPrimeUnionState_def]; exact isDensityMatrix_reducedDensityMatrix
    ((sum_normSq_bipartiteSplit a b _).trans
      (normSq_subsetState_of_subset (almostPrimeUnionSet_subset_range _ _) hne))

/-- Pure density matrix of `|ℙ⟩` for `n = 4` is a density matrix. -/
theorem isDensityMatrix_pure_almostPrimeState_four_one :
    (pureDensityMatrix (almostPrimeState 4 1)).IsDensityMatrix := by
  rw [almostPrimeState_def]; exact isDensityMatrix_pureDensityMatrix (normSq_subsetState_of_subset
    (almostPrimeSet_subset_range 4 1) (by rw [almostPrimeSet_four_one]; exact ⟨2, by decide⟩))

/-- Reduced density matrix of `|ℙ₁⟩` for `n = 4` (`2 + 2` split) is a density matrix. -/
theorem isDensityMatrix_reduced_almostPrimeState_four_one :
    (reducedDensityMatrix (bipartiteSplit 2 2 (almostPrimeState 4 1))).IsDensityMatrix :=
  dm_red_ap (a := 2) (b := 2) (by rw [almostPrimeSet_four_one]; exact ⟨2, by decide⟩)

/-- Reduced density matrix of `|ℙ₂⟩` for `n = 4` (`2 + 2` split) is a density matrix. -/
theorem isDensityMatrix_reduced_almostPrimeState_four_two :
    (reducedDensityMatrix (bipartiteSplit 2 2 (almostPrimeState 4 2))).IsDensityMatrix :=
  dm_red_ap (a := 2) (b := 2) (by rw [almostPrimeSet_four_two]; exact ⟨4, by decide⟩)

/-- Reduced density matrix of `|ℙ₃⟩` for `n = 4` (`2 + 2` split) is a density matrix. -/
theorem isDensityMatrix_reduced_almostPrimeState_four_three :
    (reducedDensityMatrix (bipartiteSplit 2 2 (almostPrimeState 4 3))).IsDensityMatrix :=
  dm_red_ap (a := 2) (b := 2) (by rw [almostPrimeSet_four_three]; exact ⟨8, by decide⟩)

/-- Reduced density matrix of `|𝕌₂⟩` for `n = 4` (`2 + 2` split) is a density matrix. -/
theorem isDensityMatrix_reduced_almostPrimeUnionState_four_two :
    (reducedDensityMatrix (bipartiteSplit 2 2 (almostPrimeUnionState 4 2))).IsDensityMatrix :=
  dm_red_apu (a := 2) (b := 2) (by rw [almostPrimeUnionSet_four_two]; exact ⟨2, by decide⟩)

/-- Reduced density matrix of `|𝕌₃⟩` for `n = 4` (`2 + 2` split) is a density matrix. -/
theorem isDensityMatrix_reduced_almostPrimeUnionState_four_three :
    (reducedDensityMatrix (bipartiteSplit 2 2 (almostPrimeUnionState 4 3))).IsDensityMatrix :=
  dm_red_apu (a := 2) (b := 2) (by rw [almostPrimeUnionSet_four_three]; exact ⟨2, by decide⟩)

theorem almostPrimeState_four_one_apply (i : Fin (2 ^ 4)) : almostPrimeState 4 1 i =
    if i.val ∈ ({2, 3, 5, 7, 11, 13} : Finset ℕ) then ((6 : ℝ)⁻¹.sqrt : ℂ) else 0 := by
  rw [almostPrimeState_apply, card_almostPrimeSet_four_one, almostPrimeSet_four_one]; norm_num
theorem almostPrimeState_four_two_apply (i : Fin (2 ^ 4)) : almostPrimeState 4 2 i =
    if i.val ∈ ({4, 6, 9, 10, 14, 15} : Finset ℕ) then ((6 : ℝ)⁻¹.sqrt : ℂ) else 0 := by
  rw [almostPrimeState_apply, card_almostPrimeSet_four_two, almostPrimeSet_four_two]; norm_num
theorem almostPrimeState_four_three_apply (i : Fin (2 ^ 4)) : almostPrimeState 4 3 i =
    if i.val ∈ ({8, 12} : Finset ℕ) then ((2 : ℝ)⁻¹.sqrt : ℂ) else 0 := by
  rw [almostPrimeState_apply, card_almostPrimeSet_four_three, almostPrimeSet_four_three]; norm_num
theorem almostPrimeUnionState_four_two_apply (i : Fin (2 ^ 4)) : almostPrimeUnionState 4 2 i =
    if i.val ∈ ({2, 3, 4, 5, 6, 7, 9, 10, 11, 13, 14, 15} : Finset ℕ) then
      ((12 : ℝ)⁻¹.sqrt : ℂ) else 0 := by
  rw [almostPrimeUnionState_apply, card_almostPrimeUnionSet_four_two,
    almostPrimeUnionSet_four_two]; norm_num
theorem almostPrimeUnionState_four_three_apply (i : Fin (2 ^ 4)) : almostPrimeUnionState 4 3 i =
    if i.val ∈ ({2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15} : Finset ℕ) then
      ((14 : ℝ)⁻¹.sqrt : ℂ) else 0 := by
  rw [almostPrimeUnionState_apply, card_almostPrimeUnionSet_four_three,
    almostPrimeUnionSet_four_three]; norm_num

end BasicAndFour

/-! ### Section 2: General `k = n - 1` Characterization -/

section GeneralSubOne

open ArithmeticFunction

private lemma pow_len_le {k : ℕ} {L : List ℕ} (h : ∀ p ∈ L, k ≤ p) : k ^ L.length ≤ L.prod := by
  induction L with
  | nil => simp
  | cons p ps ih =>
    simpa [pow_succ'] using Nat.mul_le_mul (h p List.mem_cons_self)
      (ih fun q hq ↦ h q (List.mem_cons_of_mem p hq))

/-- Every positive integer `m` satisfies `2 ^ Ω(m) ≤ m`. -/
theorem pow_cardFactors_le (m : ℕ) (hm : 0 < m) : 2 ^ cardFactors m ≤ m :=
  (cardFactors_apply (n := m)).symm ▸ (pow_len_le fun _ hp ↦
    (Nat.prime_of_mem_primeFactorsList hp).two_le).trans_eq (Nat.prod_primeFactorsList hm.ne')

/-- For `1 ≤ k` and `n ≤ k`, there are no `k`-almost prime integers `< 2 ^ n`. -/
theorem almostPrimeSet_eq_empty_of_le {n k : ℕ} (hk : 1 ≤ k) (hnk : n ≤ k) :
    almostPrimeSet n k = ∅ := by
  ext m; simp only [mem_almostPrimeSet, Finset.notMem_empty, iff_false, not_and]; intro hm hcf
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h ↦ by subst h; rw [cardFactors_zero] at hcf; omega
  have := hcf ▸ pow_cardFactors_le m hm0
  have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hnk; omega

private lemma three_pow_cf_le {m : ℕ} (hm : 0 < m) (hodd : ¬ 2 ∣ m) : 3 ^ cardFactors m ≤ m := by
  rw [cardFactors_apply]
  refine (pow_len_le fun p hp ↦ ?_).trans_eq (Nat.prod_primeFactorsList hm.ne')
  have := (Nat.prime_of_mem_primeFactorsList hp).two_le
  have : p ≠ 2 := fun h ↦ hodd (h ▸ Nat.dvd_of_mem_primeFactorsList hp); omega

private lemma two_pow_succ_le_three {n : ℕ} (hn : 2 ≤ n) : 2 ^ (n + 1) ≤ 3 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k _ ih => simpa [pow_succ'] using Nat.mul_le_mul (by norm_num : 2 ≤ 3) ih

/-- For `n ≥ 2`, the `(n - 1)`-almost prime numbers `< 2 ^ n` are `{2^(n-1), 3 * 2^(n-2)}`. -/
theorem almostPrimeSet_sub_one {n : ℕ} (hn : 2 ≤ n) :
    almostPrimeSet n (n - 1) = {2 ^ (n - 1), 3 * 2 ^ (n - 2)} := by
  ext m; simp only [mem_almostPrimeSet, Finset.mem_insert, Finset.mem_singleton]; constructor
  · revert m; induction n, hn using Nat.le_induction with
    | base => rintro m ⟨hm, hcf⟩; rw [cardFactors_eq_one_iff_prime] at hcf
              interval_cases m <;> simp_all [Nat.not_prime_zero, Nat.not_prime_one]
    | succ k hk ih =>
      rintro m ⟨hm, hcf⟩
      have hm0 : m ≠ 0 := by rintro rfl; rw [cardFactors_zero] at hcf; omega
      by_cases hdvd : 2 ∣ m
      · obtain ⟨q, rfl⟩ := hdvd
        have hq : cardFactors q = k - 1 := by
          rw [cardFactors_mul (by decide) (by omega), cardFactors_apply_prime (by decide)] at hcf
          omega
        have : 2 * q < 2 * 2 ^ k := by simpa [pow_succ'] using hm
        rcases ih q ⟨by omega, hq⟩ with rfl | rfl
        · left; rw [show k + 1 - 1 = (k - 1) + 1 by omega, pow_succ']
        · right; rw [show k + 1 - 2 = (k - 2) + 1 by omega, pow_succ']; ring
      · have hle := three_pow_cf_le (Nat.pos_of_ne_zero hm0) hdvd
        rw [hcf, Nat.add_sub_cancel] at hle; have := two_pow_succ_le_three hk; omega
  · rintro (rfl | rfl)
    · exact ⟨Nat.pow_lt_pow_right (by norm_num) (by omega), by
        rw [cardFactors_pow, cardFactors_apply_prime (by decide), mul_one]⟩
    · refine ⟨by calc 3 * 2 ^ (n - 2) < 4 * 2 ^ (n - 2) := by gcongr; norm_num
        _ = 2 ^ (2 + (n - 2)) := by rw [pow_add]; norm_num
        _ = 2 ^ n := by rw [show 2 + (n - 2) = n by omega], ?_⟩
      rw [cardFactors_mul (by decide) (pow_ne_zero _ (by decide)),
        cardFactors_apply_prime (by decide), cardFactors_pow,
        cardFactors_apply_prime (by decide), mul_one]; omega

/-- For `n ≥ 2`, there are exactly `2` integers `< 2 ^ n` with `n - 1` prime factors. -/
theorem card_almostPrimeSet_sub_one {n : ℕ} (hn : 2 ≤ n) :
    (almostPrimeSet n (n - 1)).card = 2 := by
  rw [almostPrimeSet_sub_one hn, Finset.card_pair]
  have : 2 ^ (n - 1) = 2 * 2 ^ (n - 2) := by
    rw [show n - 1 = 1 + (n - 2) by omega, pow_add]; norm_num
  have : 0 < 2 ^ (n - 2) := pow_pos (by norm_num) _; omega

/-- For `n ≥ 1`, `almostPrimeUnionSet n (n - 1) = Finset.Ico 2 (2 ^ n)`. -/
theorem almostPrimeUnionSet_sub_one {n : ℕ} (hn : 1 ≤ n) :
    almostPrimeUnionSet n (n - 1) = Finset.Ico 2 (2 ^ n) := by
  ext m; simp only [mem_almostPrimeUnionSet, Finset.mem_Ico]
  refine ⟨fun ⟨hm, hlo, _⟩ ↦ ⟨by have := cardFactors_pos_iff_one_lt.mp hlo; omega, hm⟩,
    fun ⟨hm2, hm⟩ ↦ ?_⟩
  have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp
    ((pow_cardFactors_le m (by omega)).trans_lt hm)
  exact ⟨hm, cardFactors_pos_iff_one_lt.mpr (by omega), by omega⟩

/-- For `n ≥ 1`, `almostPrimeUnionSet n (n - 1)` has cardinality `2 ^ n - 2`. -/
theorem card_almostPrimeUnionSet_sub_one {n : ℕ} (hn : 1 ≤ n) :
    (almostPrimeUnionSet n (n - 1)).card = 2 ^ n - 2 := by
  rw [almostPrimeUnionSet_sub_one hn, Nat.card_Ico]

end GeneralSubOne

/-! ### Section 3: Spectral Helpers and Vanishing Entropy of `|ℙ_{n-1}⟩` -/

section SpectralHelpers

private lemma sum_eig_eq_roots {α : Type*} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℂ} (hA : A.IsHermitian) (g : ℝ → ℝ) :
    ∑ i : α, g (hA.eigenvalues i) = ((A.charpoly.roots.map RCLike.re).map g).sum := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card α))
  rw [Fintype.sum_equiv e.symm _ (fun i ↦ g (hA.eigenvalues₀ i)) fun i ↦ by
    rw [← e.apply_symm_apply i, Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq hA,
      e.symm_apply_apply], hA.roots_charpoly_eq_eigenvalues₀, Multiset.map_map, Multiset.map_map]
  simp only [Function.comp_apply, RCLike.re_to_complex]
  exact Finset.sum_eq_multiset_sum (Finset.univ : Finset (Fin (Fintype.card α))) _

private lemma domEig_eq_of_roots {N : ℕ} [NeZero N] {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) {c : ℝ} (hle : ∀ x ∈ A.charpoly.roots.map RCLike.re, x ≤ c)
    (hmem : c ∈ A.charpoly.roots.map RCLike.re) : dominantEigenvalue A hA = c := by
  have hsort := hA.sort_roots_charpoly_eq_eigenvalues₀
  have h0 : dominantEigenvalue A hA ∈ List.ofFn hA.eigenvalues₀ := by
    rw [dominantEigenvalue_def]; exact List.mem_ofFn.mpr ⟨⟨0, Fintype.card_pos⟩, rfl⟩
  rw [← hsort, Multiset.mem_sort] at h0
  obtain ⟨i, hi⟩ := List.mem_ofFn.mp (hsort ▸ (Multiset.mem_sort (· ≥ ·)).mpr hmem)
  exact le_antisymm (hle _ h0) (hi ▸ eigenvalues₀_le_dominantEigenvalue hA i)

private lemma roots_pureDM {N : ℕ} [NeZero N] {v : Fin N → ℂ} (hv : ∑ i : Fin N, ‖v i‖ ^ 2 = 1) :
    (pureDensityMatrix v).charpoly.roots = (N - 1) • ({0} : Multiset ℂ) + {1} := by
  let W : Matrix (Fin N) (Fin 1) ℂ := Matrix.of fun i _ ↦ v i
  have hW : Wᴴ * W = 1 := by
    ext a b; fin_cases a; fin_cases b
    have hnorm (i : Fin N) : star (v i) * v i = ((‖v i‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.ofReal_pow]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply_eq,
      W, hnorm, ← Complex.ofReal_sum, hv, Complex.ofReal_one]
  have hcp : (pureDensityMatrix v).charpoly =
      Polynomial.X ^ (N - 1) * (Polynomial.X - Polynomial.C (1 : ℂ)) := by
    rw [show pureDensityMatrix v = W * Wᴴ by ext a b; simp [pureDensityMatrix_apply,
      Matrix.mul_apply, W], Matrix.charpoly_mul_comm_of_le W Wᴴ
      (by simp only [Fintype.card_fin]; exact NeZero.pos N), hW]
    simp only [Fintype.card_fin, Matrix.charpoly_one, pow_one, map_one]
  rw [hcp, Polynomial.roots_mul (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero)
    (Polynomial.X_sub_C_ne_zero 1)), Polynomial.roots_X_pow, Polynomial.roots_X_sub_C]

private lemma domEig_pureDM {N : ℕ} [NeZero N] {v : Fin N → ℂ} (hv : ∑ i : Fin N, ‖v i‖ ^ 2 = 1) :
    dominantEigenvalue (pureDensityMatrix v) (isHermitian_pureDensityMatrix v) = 1 := by
  have hr := roots_pureDM hv
  refine domEig_eq_of_roots (isHermitian_pureDensityMatrix v) (fun x hx ↦ ?_)
    (by rw [hr, Multiset.map_add, Multiset.mem_add]; right; simp)
  simp only [hr, Multiset.map_add, Multiset.map_nsmul, Multiset.map_singleton, Multiset.mem_add,
    Multiset.mem_nsmul, Multiset.mem_singleton, RCLike.re_to_complex, Complex.zero_re,
    Complex.one_re] at hx
  rcases hx with ⟨_, rfl⟩ | rfl <;> norm_num

private lemma vnEntropy_pureDM {N : ℕ} [NeZero N] {v : Fin N → ℂ}
    (hv : ∑ i : Fin N, ‖v i‖ ^ 2 = 1) : (pureDensityMatrix v).vonNeumannEntropy = 0 := by
  have hH := isHermitian_pureDensityMatrix v
  rw [hH.vonNeumannEntropy_eq_sum_negMulLog, sum_eig_eq_roots hH, roots_pureDM hv]
  simp [Multiset.map_nsmul, Multiset.sum_nsmul, Real.negMulLog_zero, Real.negMulLog_one]

end SpectralHelpers

section AlmostPrimeHalfEntropy

/-- Binary-encoding check (Sec. 4.4): for `m ≥ 2`, `2^(2m-1) + 2^(m-1) ≠ 3 * 2^(2m-2)`,
confirming that `3 * 2^(2m-2)` corresponds to `|110…0⟩|0…0⟩` (as written in `v5`) rather than
`|10…0⟩|10…0⟩`. -/
theorem two_pow_sub_one_add_half_ne_three_mul {m : ℕ} (hm : 2 ≤ m) :
    2 ^ (2 * m - 1) + 2 ^ (m - 1) ≠ 3 * 2 ^ (2 * m - 2) := by
  have : 2 ^ (m - 1) < 2 ^ (2 * m - 2) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have : 2 ^ (2 * m - 1) = 2 * 2 ^ (2 * m - 2) := by
    rw [show 2 * m - 1 = 1 + (2 * m - 2) by omega, pow_add]; norm_num
  omega

/-- Half-system state vector `v_P = (|2^(m-1)⟩ + |3 * 2^(m-2)⟩) / √2` on `Fin (2 ^ m)`. -/
def almostPrimeHalfVec (m : ℕ) : Fin (2 ^ m) → ℂ :=
  fun i ↦ if i.val = 2 ^ (m - 1) ∨ i.val = 3 * 2 ^ (m - 2) then ((2⁻¹ : ℝ).sqrt : ℂ) else 0
theorem almostPrimeHalfVec_def (m : ℕ) : almostPrimeHalfVec m = fun i ↦
    if i.val = 2 ^ (m - 1) ∨ i.val = 3 * 2 ^ (m - 2) then ((2⁻¹ : ℝ).sqrt : ℂ) else 0 := by rfl
@[simp] theorem almostPrimeHalfVec_apply (m : ℕ) (i : Fin (2 ^ m)) : almostPrimeHalfVec m i =
    if i.val = 2 ^ (m - 1) ∨ i.val = 3 * 2 ^ (m - 2) then ((2⁻¹ : ℝ).sqrt : ℂ) else 0 := by rfl

/-- Normalization `∑ ‖v_P i‖² = 1` for `m ≥ 2`. -/
theorem sum_normSq_almostPrimeHalfVec {m : ℕ} (hm : 2 ≤ m) :
    ∑ i : Fin (2 ^ m), ‖almostPrimeHalfVec m i‖ ^ 2 = 1 := by
  have h1 : 2 ^ (m - 1) < 2 ^ m := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have h2 : 3 * 2 ^ (m - 2) < 2 ^ m := by
    calc 3 * 2 ^ (m - 2) < 4 * 2 ^ (m - 2) := by gcongr; norm_num
      _ = 2 ^ (2 + (m - 2)) := by rw [pow_add]; norm_num
      _ = 2 ^ m := by rw [show 2 + (m - 2) = m by omega]
  have hne : (⟨2 ^ (m - 1), h1⟩ : Fin (2 ^ m)) ≠ ⟨3 * 2 ^ (m - 2), h2⟩ := by
    intro h; have hval := congr_arg Fin.val h; dsimp at hval
    have : 2 ^ (m - 1) = 2 * 2 ^ (m - 2) := by
      rw [show m - 1 = 1 + (m - 2) by omega, pow_add]; norm_num
    have : 0 < 2 ^ (m - 2) := pow_pos (by norm_num) _; omega
  have hterm (i : Fin (2 ^ m)) : ‖almostPrimeHalfVec m i‖ ^ 2 =
      if i = ⟨2 ^ (m - 1), h1⟩ ∨ i = ⟨3 * 2 ^ (m - 2), h2⟩ then (2⁻¹ : ℝ) else 0 := by
    simp only [almostPrimeHalfVec_apply, show (i.val = 2 ^ (m - 1) ∨ i.val = 3 * 2 ^ (m - 2)) ↔
      (i = ⟨2 ^ (m - 1), h1⟩ ∨ i = ⟨3 * 2 ^ (m - 2), h2⟩) by simp [Fin.ext_iff]]
    split_ifs <;> simp [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  simp only [hterm, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul]
  rw [show Finset.univ.filter (fun i : Fin (2 ^ m) ↦
      i = ⟨2 ^ (m - 1), h1⟩ ∨ i = ⟨3 * 2 ^ (m - 2), h2⟩) =
      {⟨2 ^ (m - 1), h1⟩, ⟨3 * 2 ^ (m - 2), h2⟩} by ext; simp, Finset.card_pair hne]; norm_num

private lemma bipartiteSplit_ap_sub_one {m : ℕ} (hm : 2 ≤ m) (i j : Fin (2 ^ m)) :
    bipartiteSplit m m (almostPrimeState (m + m) (m + m - 1)) (i, j) =
      if j.val = 0 then almostPrimeHalfVec m i else 0 := by
  rw [bipartiteSplit_apply, almostPrimeState_apply, card_almostPrimeSet_sub_one (by omega),
    almostPrimeSet_sub_one (by omega)]
  have h1 : 2 ^ (m + m - 1) = 2 ^ (m - 1) * 2 ^ m := by
    rw [← pow_add, show m - 1 + m = m + m - 1 by omega]
  have h2 : 3 * 2 ^ (m + m - 2) = (3 * 2 ^ (m - 2)) * 2 ^ m := by
    rw [mul_assoc, ← pow_add, show m - 2 + m = m + m - 2 by omega]
  have hdec (c : ℕ) (heq : i.val * 2 ^ m + j.val = c * 2 ^ m) : j.val = 0 ∧ i.val = c := by
    have hj0 : j.val = 0 := by
      have hm := congr_arg (· % 2 ^ m) heq
      rwa [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt j.isLt, Nat.mul_mod_left] at hm
    rw [hj0, add_zero] at heq; exact ⟨hj0, Nat.mul_right_cancel (pow_pos (by norm_num) m) heq⟩
  have hiff : (i.val * 2 ^ m + j.val ∈ ({2 ^ (m + m - 1), 3 * 2 ^ (m + m - 2)} : Finset ℕ)) ↔
      (j.val = 0 ∧ (i.val = 2 ^ (m - 1) ∨ i.val = 3 * 2 ^ (m - 2))) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, h1, h2]
    exact ⟨fun h ↦ by rcases h with h | h <;> [have := hdec _ h; have := hdec _ h] <;> tauto,
      fun ⟨hj0, hi⟩ ↦ by rcases hi with hi | hi <;> simp [hj0, hi]⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hiff
  simp only [Finset.mem_insert, Finset.mem_singleton, hiff, almostPrimeHalfVec_apply]
  by_cases hj : j.val = 0 <;> simp [hj]

/-- Reindexing cast compatibility between `2 * m` and `m + m` for `almostPrimeState`. -/
theorem almostPrimeState_two_mul_cast (m k : ℕ) (i : Fin (2 ^ (m + m))) :
    almostPrimeState (2 * m) k (Fin.cast (by rw [two_mul]) i) = almostPrimeState (m + m) k i := by
  simp [almostPrimeState_apply, two_mul]

/-- For `n = m + m ≥ 4`, the reduced density matrix of `|ℙ_{n-1}⟩` is `|v_P⟩⟨v_P|`. -/
theorem reducedDensityMatrix_almostPrimeState_sub_one {m : ℕ} (hm : 2 ≤ m) :
    reducedDensityMatrix (bipartiteSplit m m (almostPrimeState (m + m) (m + m - 1))) =
      pureDensityMatrix (almostPrimeHalfVec m) := by
  ext a₁ a₂; rw [reducedDensityMatrix_apply, pureDensityMatrix_apply]
  rw [Finset.sum_eq_single (⟨0, pow_pos (by norm_num) m⟩ : Fin (2 ^ m))
    (fun j _ hj ↦ by simp [bipartiteSplit_ap_sub_one hm, Fin.ext_iff.not.mp hj])
    (fun h ↦ absurd (Finset.mem_univ _) h),
    bipartiteSplit_ap_sub_one hm, bipartiteSplit_ap_sub_one hm]; simp

/-- Reduced density matrix of `|ℙ_{n-1}⟩` (`n = m + m ≥ 4`) is a density matrix. -/
theorem isDensityMatrix_reducedDensityMatrix_almostPrimeState_sub_one {m : ℕ} (hm : 2 ≤ m) :
    (reducedDensityMatrix
      (bipartiteSplit m m (almostPrimeState (m + m) (m + m - 1)))).IsDensityMatrix := by
  rw [reducedDensityMatrix_almostPrimeState_sub_one hm]
  exact isDensityMatrix_pureDensityMatrix (sum_normSq_almostPrimeHalfVec hm)

/-- Dominant eigenvalue of the reduced density matrix of `|ℙ_{n-1}⟩` (`n = m + m ≥ 4`) is `1`. -/
theorem dominantEigenvalue_reducedDensityMatrix_almostPrimeState_sub_one {m : ℕ} (hm : 2 ≤ m) :
    dominantEigenvalue
      (reducedDensityMatrix (bipartiteSplit m m (almostPrimeState (m + m) (m + m - 1))))
      (isHermitian_reducedDensityMatrix _) = 1 := by
  simp_rw [reducedDensityMatrix_almostPrimeState_sub_one hm]
  exact domEig_pureDM (sum_normSq_almostPrimeHalfVec hm)

/-- Confirmation of Sec. 4.4 for `|ℙ_{n-1}⟩`: for all even `n = m + m ≥ 4`, the natural
bipartition von Neumann entropy vanishes. -/
theorem vonNeumannEntropy_reducedDensityMatrix_almostPrimeState_sub_one {m : ℕ} (hm : 2 ≤ m) :
    (reducedDensityMatrix
      (bipartiteSplit m m (almostPrimeState (m + m) (m + m - 1)))).vonNeumannEntropy = 0 := by
  rw [reducedDensityMatrix_almostPrimeState_sub_one hm]
  exact vnEntropy_pureDM (sum_normSq_almostPrimeHalfVec hm)

end AlmostPrimeHalfEntropy

/-! ### Section 4: Exact Spectrum, Entropy, Counterexample & Asymptotics of `|𝕌_{n-1}⟩` -/

section AlmostPrimeUnionSpectrum

/-- At `n = 2`, the `(n - 1)`-almost prime union set is `{2, 3}`. -/
theorem almostPrimeUnionSet_two_one : almostPrimeUnionSet 2 1 = {2, 3} := by
  rw [almostPrimeUnionSet_one, almostPrimeSet_sub_one (le_refl 2)]; norm_num

private lemma normSq_two_one_vec :
    ∑ i : Fin 2, ‖if i.val = 1 then (1 : ℂ) else 0‖ ^ 2 = 1 := by simp [Fin.sum_univ_two]

/-- At `n = 2`, the reduced density matrix of `|𝕌₁⟩` is `|1⟩⟨1|`. -/
theorem reducedDensityMatrix_almostPrimeUnionState_two_one :
    reducedDensityMatrix (bipartiteSplit 1 1 (almostPrimeUnionState 2 1)) =
      pureDensityMatrix (fun i : Fin 2 ↦ if i.val = 1 then (1 : ℂ) else 0) := by
  have hsplit (i j : Fin 2) : bipartiteSplit 1 1 (almostPrimeUnionState 2 1) (i, j) =
      if i.val = 1 then ((2⁻¹ : ℝ).sqrt : ℂ) else 0 := by
    rw [bipartiteSplit_apply, almostPrimeUnionState_apply, almostPrimeUnionSet_two_one,
      show ({2, 3} : Finset ℕ).card = 2 by decide]
    fin_cases i <;> fin_cases j <;> simp
  ext a₁ a₂; rw [reducedDensityMatrix_apply, pureDensityMatrix_apply]; simp_rw [hsplit]
  have hsq : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = 2⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt zero_le_two, Complex.ofReal_ofNat]
  fin_cases a₁ <;> fin_cases a₂ <;> simp [hsq]

/-- Reduced density matrix of `|𝕌₁⟩` at `n = 2` is a density matrix. -/
theorem isDensityMatrix_reducedDensityMatrix_almostPrimeUnionState_two_one :
    (reducedDensityMatrix (bipartiteSplit 1 1 (almostPrimeUnionState 2 1))).IsDensityMatrix := by
  rw [reducedDensityMatrix_almostPrimeUnionState_two_one]
  exact isDensityMatrix_pureDensityMatrix normSq_two_one_vec

/-- Dominant eigenvalue of the reduced density matrix of `|𝕌₁⟩` at `n = 2` is `1`. -/
theorem dominantEigenvalue_reducedDensityMatrix_almostPrimeUnionState_two_one :
    dominantEigenvalue (reducedDensityMatrix (bipartiteSplit 1 1 (almostPrimeUnionState 2 1)))
      (isHermitian_reducedDensityMatrix _) = 1 := by
  simp_rw [reducedDensityMatrix_almostPrimeUnionState_two_one]
  exact domEig_pureDM normSq_two_one_vec

/-- At `n = 2`, the natural bipartition entropy of `|𝕌₁⟩` is `0`. -/
theorem vonNeumannEntropy_reducedDensityMatrix_almostPrimeUnionState_two_one :
    (reducedDensityMatrix (bipartiteSplit 1 1 (almostPrimeUnionState 2 1))).vonNeumannEntropy =
      0 := by
  rw [reducedDensityMatrix_almostPrimeUnionState_two_one]
  exact vnEntropy_pureDM normSq_two_one_vec

/-- First orthonormal basis vector `e₀ = |0⟩` in `Fin (2 ^ m) → ℂ`. -/
def unionBasisVec₀ (m : ℕ) : Fin (2 ^ m) → ℂ := fun i ↦ if i.val = 0 then 1 else 0
theorem unionBasisVec₀_def (m : ℕ) :
    unionBasisVec₀ m = fun i ↦ if i.val = 0 then 1 else 0 := by rfl
@[simp] theorem unionBasisVec₀_apply (m : ℕ) (i : Fin (2 ^ m)) :
    unionBasisVec₀ m i = if i.val = 0 then 1 else 0 := by rfl

/-- Second orthonormal basis vector `u₁ = (2^m - 1)^(-1/2) ∑_{i ≠ 0} |i⟩` in `Fin (2 ^ m) → ℂ`. -/
def unionBasisVec₁ (m : ℕ) : Fin (2 ^ m) → ℂ :=
  fun i ↦ if i.val = 0 then 0 else (((2 ^ m : ℝ) - 1)⁻¹.sqrt : ℂ)
theorem unionBasisVec₁_def (m : ℕ) :
    unionBasisVec₁ m = fun i ↦ if i.val = 0 then 0 else (((2 ^ m : ℝ) - 1)⁻¹.sqrt : ℂ) := by rfl
@[simp] theorem unionBasisVec₁_apply (m : ℕ) (i : Fin (2 ^ m)) :
    unionBasisVec₁ m i = if i.val = 0 then 0 else (((2 ^ m : ℝ) - 1)⁻¹.sqrt : ℂ) := by rfl

/-- Dominant eigenvalue `μ₊(m)` of the reduced density matrix of `|𝕌_{2m-1}⟩` for `m ≥ 2`. -/
def unionMuPlus (m : ℕ) : ℝ :=
  (1 + Real.sqrt (1 - 8 * ((2 ^ m : ℝ) - 1) * ((2 ^ m : ℝ) - 2) /
    ((2 ^ (2 * m) : ℝ) - 2) ^ 2)) / 2
theorem unionMuPlus_def : unionMuPlus = fun m ↦ (1 + Real.sqrt
    (1 - 8 * ((2 ^ m : ℝ) - 1) * ((2 ^ m : ℝ) - 2) / ((2 ^ (2 * m) : ℝ) - 2) ^ 2)) / 2 := by rfl
@[simp] theorem unionMuPlus_apply (m : ℕ) : unionMuPlus m = (1 + Real.sqrt
    (1 - 8 * ((2 ^ m : ℝ) - 1) * ((2 ^ m : ℝ) - 2) / ((2 ^ (2 * m) : ℝ) - 2) ^ 2)) / 2 := by rfl

/-- Subdominant nonzero eigenvalue `μ₋(m)` of the reduced density matrix of `|𝕌_{2m-1}⟩`. -/
def unionMuMinus (m : ℕ) : ℝ :=
  (1 - Real.sqrt (1 - 8 * ((2 ^ m : ℝ) - 1) * ((2 ^ m : ℝ) - 2) /
    ((2 ^ (2 * m) : ℝ) - 2) ^ 2)) / 2
theorem unionMuMinus_def : unionMuMinus = fun m ↦ (1 - Real.sqrt
    (1 - 8 * ((2 ^ m : ℝ) - 1) * ((2 ^ m : ℝ) - 2) / ((2 ^ (2 * m) : ℝ) - 2) ^ 2)) / 2 := by rfl
@[simp] theorem unionMuMinus_apply (m : ℕ) : unionMuMinus m = (1 - Real.sqrt
    (1 - 8 * ((2 ^ m : ℝ) - 1) * ((2 ^ m : ℝ) - 2) / ((2 ^ (2 * m) : ℝ) - 2) ^ 2)) / 2 := by rfl

/-- Reindexing cast compatibility between `2 * m` and `m + m` for `almostPrimeUnionState`. -/
theorem almostPrimeUnionState_two_mul_cast (m k : ℕ) (i : Fin (2 ^ (m + m))) :
    almostPrimeUnionState (2 * m) k (Fin.cast (by rw [two_mul]) i) =
      almostPrimeUnionState (m + m) k i := by simp [almostPrimeUnionState_apply, two_mul]

/-- Reduced density matrix of `|𝕌_{2m-1}⟩` (`m ≥ 1`) is a density matrix. -/
theorem isDensityMatrix_reducedDensityMatrix_almostPrimeUnionState_sub_one {m : ℕ} (hm : 1 ≤ m) :
    (reducedDensityMatrix
      (bipartiteSplit m m (almostPrimeUnionState (m + m) (m + m - 1)))).IsDensityMatrix := by
  refine dm_red_apu ?_; rw [almostPrimeUnionSet_sub_one (by omega)]
  exact ⟨2, Finset.mem_Ico.mpr ⟨le_rfl, by
    have : 2 ^ 2 ≤ 2 ^ (m + m) := Nat.pow_le_pow_right (by norm_num) (by omega); omega⟩⟩

private lemma two_pow_ge_four {m : ℕ} (hm : 2 ≤ m) : (4 : ℝ) ≤ (2 ^ m : ℝ) := by
  exact_mod_cast le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hm)

private lemma sum_fin_ite_zero {N : ℕ} (hN : 0 < N) (a b : ℂ) :
    ∑ i : Fin N, (if i.val = 0 then a else b) = a + ((N - 1 : ℕ) : ℂ) * b := by
  have h0 : (⟨0, hN⟩ : Fin N) ∈ Finset.univ := Finset.mem_univ _
  rw [← Finset.add_sum_erase Finset.univ (fun i : Fin N ↦ if i.val = 0 then a else b) h0,
    show (if (⟨0, hN⟩ : Fin N).val = 0 then a else b) = a from by simp,
    Finset.sum_congr rfl fun i hi ↦ ite_eq_right_iff.mpr fun hz ↦
      False.elim ((Finset.mem_erase.mp hi).1 (Fin.ext hz))]
  simp [Finset.card_univ]

private lemma card_filter_two_le {N : ℕ} :
    (Finset.univ.filter (fun j : Fin N ↦ 2 ≤ j.val)).card = N - 2 := by
  have him : Finset.image Fin.val (Finset.univ.filter (fun j : Fin N ↦ 2 ≤ j.val)) =
      Finset.Ico 2 N := by
    ext k; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_Ico]
    exact ⟨by rintro ⟨j, hj, rfl⟩; exact ⟨hj, j.isLt⟩, fun ⟨hk2, hkN⟩ ↦ ⟨⟨k, hkN⟩, hk2, rfl⟩⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, him, Nat.card_Ico]

private lemma rdm_apu_entry {m : ℕ} (hm : 2 ≤ m) (a₁ a₂ : Fin (2 ^ m)) :
    reducedDensityMatrix (bipartiteSplit m m (almostPrimeUnionState (m + m) (m + m - 1))) a₁ a₂ =
      if a₁.val = 0 ∨ a₂.val = 0 then
        ((((2 ^ m : ℝ) - 2) / ((2 ^ (2 * m) : ℝ) - 2) : ℝ) : ℂ)
      else (((2 ^ m : ℝ) / ((2 ^ (2 * m) : ℝ) - 2) : ℝ) : ℂ) := by
  have hN4 : 4 ≤ 2 ^ m := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hm)
  have hDpos : (0 : ℝ) < (2 ^ (2 * m) : ℝ) - 2 := by
    have := two_pow_ge_four (by omega : 2 ≤ 2 * m); linarith
  let invSqrt : ℂ := (((2 ^ (2 * m) : ℝ) - 2)⁻¹.sqrt : ℝ)
  have hsq : invSqrt * star invSqrt = ((((2 ^ (2 * m) : ℝ) - 2)⁻¹ : ℝ) : ℂ) := by
    dsimp [invSqrt]
    rw [Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt (inv_nonneg.mpr hDpos.le)]
  have hsplit (a j : Fin (2 ^ m)) :
      bipartiteSplit m m (almostPrimeUnionState (m + m) (m + m - 1)) (a, j) =
        if a.val = 0 ∧ j.val < 2 then 0 else invSqrt := by
    rw [bipartiteSplit_apply, almostPrimeUnionState_apply,
      card_almostPrimeUnionSet_sub_one (by omega : 1 ≤ m + m),
      almostPrimeUnionSet_sub_one (by omega : 1 ≤ m + m)]
    have h2le : 2 ≤ a.val * 2 ^ m + j.val ↔ ¬ (a.val = 0 ∧ j.val < 2) := by
      by_cases ha : a.val = 0
      · simp only [ha, zero_mul, zero_add, true_and]; omega
      · have := le_trans hN4 (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero ha))
        exact ⟨fun _ h ↦ ha h.1, fun _ ↦ by omega⟩
    have hsub : ((2 ^ (m + m) - 2 : ℕ) : ℝ) = (2 ^ (2 * m) : ℝ) - 2 := by
      have : 4 ≤ 2 ^ (m + m) :=
        le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega : 2 ≤ m + m))
      rw [Nat.cast_sub (by omega)]; push_cast [two_mul]; rfl
    simp only [Finset.mem_Ico, bipartiteSplit_bound a j, and_true, h2le, hsub]; split_ifs <;> rfl
  rw [reducedDensityMatrix_apply]; simp_rw [hsplit]
  by_cases h0 : a₁.val = 0 ∨ a₂.val = 0
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd h0 h]
    have hterm (j : Fin (2 ^ m)) :
        (if a₁.val = 0 ∧ j.val < 2 then (0 : ℂ) else invSqrt) *
          star (if a₂.val = 0 ∧ j.val < 2 then (0 : ℂ) else invSqrt) =
          if 2 ≤ j.val then ((((2 ^ (2 * m) : ℝ) - 2)⁻¹ : ℝ) : ℂ) else 0 := by
      by_cases hj : 2 ≤ j.val
      · simp only [show ¬ j.val < 2 by omega, and_false, ite_false, hj, ite_true]; exact hsq
      · rcases h0 with ha | ha <;> simp [hj, ha, show j.val < 2 by omega]
    simp only [hterm, Finset.sum_ite, Finset.sum_const, smul_zero, add_zero, nsmul_eq_mul,
      card_filter_two_le, Nat.cast_sub (by omega : 2 ≤ 2 ^ m)]
    push_cast; rw [div_eq_mul_inv]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h0]; rw [not_or] at h0
    simp_rw [show ∀ j : Fin (2 ^ m),
      (if a₁.val = 0 ∧ j.val < 2 then (0 : ℂ) else invSqrt) *
        star (if a₂.val = 0 ∧ j.val < 2 then (0 : ℂ) else invSqrt) =
        ((((2 ^ (2 * m) : ℝ) - 2)⁻¹ : ℝ) : ℂ) from fun j ↦ by
      simp only [h0.1, h0.2, false_and, ite_false]; exact hsq]
    simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; push_cast; rw [div_eq_mul_inv]

private noncomputable def unionTwoByTwo (m : ℕ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    if i = 0 then
      if j = 0 then ((((2 ^ m : ℝ) - 2) / ((2 ^ (2 * m) : ℝ) - 2) : ℝ) : ℂ)
      else ((Real.sqrt ((2 ^ m : ℝ) - 1) * ((2 ^ m : ℝ) - 2) /
        ((2 ^ (2 * m) : ℝ) - 2) : ℝ) : ℂ)
    else
      if j = 0 then ((Real.sqrt ((2 ^ m : ℝ) - 1) * ((2 ^ m : ℝ) - 2) /
        ((2 ^ (2 * m) : ℝ) - 2) : ℝ) : ℂ)
      else ((((2 ^ m : ℝ) * ((2 ^ m : ℝ) - 1)) / ((2 ^ (2 * m) : ℝ) - 2) : ℝ) : ℂ)

private noncomputable def unionSubspaceIso (m : ℕ) : Matrix (Fin (2 ^ m)) (Fin 2) ℂ :=
  Matrix.of fun i k ↦ if k = 0 then unionBasisVec₀ m i else unionBasisVec₁ m i

private lemma unionSubspaceIso_conjTranspose_mul {m : ℕ} (hm : 2 ≤ m) :
    (unionSubspaceIso m)ᴴ * unionSubspaceIso m = 1 := by
  have hNpos : 0 < 2 ^ m := pow_pos (by norm_num) m
  have hNm1_pos : (0 : ℝ) < (2 ^ m : ℝ) - 1 := by have := two_pow_ge_four hm; linarith
  ext a b; fin_cases a <;> fin_cases b <;> dsimp <;>
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, unionSubspaceIso,
      Fin.isValue, ite_true, one_ne_zero, ite_false]
  · simp_rw [show ∀ i : Fin (2 ^ m), star (unionBasisVec₀ m i) * unionBasisVec₀ m i =
      if i.val = 0 then (1 : ℂ) else 0 from fun i ↦ by by_cases hi : i.val = 0 <;> simp [hi],
      sum_fin_ite_zero hNpos]; simp
  · exact Finset.sum_eq_zero fun i _ ↦ by by_cases hi : i.val = 0 <;> simp [hi]
  · exact Finset.sum_eq_zero fun i _ ↦ by by_cases hi : i.val = 0 <;> simp [hi]
  · have hsq : star (((2 ^ m : ℝ) - 1)⁻¹.sqrt : ℂ) * (((2 ^ m : ℝ) - 1)⁻¹.sqrt : ℂ) =
        ((((2 ^ m : ℝ) - 1)⁻¹ : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (inv_nonneg.mpr hNm1_pos.le)]
    simp_rw [show ∀ i : Fin (2 ^ m), star (unionBasisVec₁ m i) * unionBasisVec₁ m i =
        if i.val = 0 then (0 : ℂ) else ((((2 ^ m : ℝ) - 1)⁻¹ : ℝ) : ℂ) from fun i ↦ by
      by_cases hi : i.val = 0 <;>
        [simp [hi]; (simp only [unionBasisVec₁_apply, hi, ite_false]; exact hsq)],
      sum_fin_ite_zero hNpos, zero_add]
    rw [Matrix.one_apply_eq, show ((2 ^ m - 1 : ℕ) : ℂ) = (((2 ^ m : ℝ) - 1 : ℝ) : ℂ) from by
      rw [← Complex.ofReal_natCast, Nat.cast_sub (by omega : 1 ≤ 2 ^ m)]; push_cast; rfl,
      ← Complex.ofReal_mul, mul_inv_cancel₀ hNm1_pos.ne', Complex.ofReal_one]

private lemma rdm_eq_iso_mul {m : ℕ} (hm : 2 ≤ m) :
    reducedDensityMatrix (bipartiteSplit m m (almostPrimeUnionState (m + m) (m + m - 1))) =
      unionSubspaceIso m * unionTwoByTwo m * (unionSubspaceIso m)ᴴ := by
  have hNm1_pos : (0 : ℝ) < (2 ^ m : ℝ) - 1 := by have := two_pow_ge_four hm; linarith
  have hcancel : Real.sqrt ((2 ^ m : ℝ) - 1) * ((2 ^ m : ℝ) - 1)⁻¹.sqrt = 1 := by
    rw [Real.sqrt_inv, mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr hNm1_pos)]
  have hsq : ((2 ^ m : ℝ) - 1)⁻¹.sqrt * ((2 ^ m : ℝ) - 1)⁻¹.sqrt = ((2 ^ m : ℝ) - 1)⁻¹ :=
    Real.mul_self_sqrt (inv_nonneg.mpr hNm1_pos.le)
  ext a₁ a₂; rw [rdm_apu_entry hm]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, unionSubspaceIso,
    Fin.sum_univ_two, Fin.isValue, ite_true, one_ne_zero, ite_false, unionTwoByTwo,
    unionBasisVec₀_apply, unionBasisVec₁_apply]
  by_cases ha₁ : a₁.val = 0 <;> by_cases ha₂ : a₂.val = 0
  · simp [ha₁, ha₂]
  · simp only [ha₁, ha₂, ite_true, ite_false, true_or, map_zero, mul_zero, zero_mul,
      add_zero, zero_add, one_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Complex.ofReal_inj]
    rw [div_mul_eq_mul_div, mul_right_comm, hcancel, one_mul]
  · simp only [ha₁, ha₂, ite_true, ite_false, or_true, map_zero, map_one, mul_zero, zero_mul,
      add_zero, zero_add, mul_one, Complex.star_def, ← Complex.ofReal_mul, Complex.ofReal_inj]
    rw [mul_div_assoc', ← mul_assoc, mul_comm _ (Real.sqrt _), hcancel, one_mul]
  · simp only [ha₁, ha₂, ite_false, or_self, map_zero, mul_zero, zero_mul, zero_add,
      Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_inj]
    rw [mul_right_comm, hsq]; have hne : (2 ^ m : ℝ) - 1 ≠ 0 := hNm1_pos.ne'; field_simp

/-- Exact rank-2 Hermitian representation of the reduced density matrix of `|𝕌_{2m-1}⟩`
for all `m ≥ 2`. -/
theorem reducedDensityMatrix_almostPrimeUnionState_sub_one_eq {m : ℕ} (hm : 2 ≤ m) :
    reducedDensityMatrix (bipartiteSplit m m (almostPrimeUnionState (m + m) (m + m - 1))) =
      ((((2 ^ m : ℝ) - 2) / ((2 ^ (2 * m) : ℝ) - 2) : ℝ) : ℂ) •
        Matrix.vecMulVec (unionBasisVec₀ m) (star (unionBasisVec₀ m)) +
      ((Real.sqrt ((2 ^ m : ℝ) - 1) * ((2 ^ m : ℝ) - 2) /
          ((2 ^ (2 * m) : ℝ) - 2) : ℝ) : ℂ) •
        (Matrix.vecMulVec (unionBasisVec₀ m) (star (unionBasisVec₁ m)) +
          Matrix.vecMulVec (unionBasisVec₁ m) (star (unionBasisVec₀ m))) +
      ((((2 ^ m : ℝ) * ((2 ^ m : ℝ) - 1)) / ((2 ^ (2 * m) : ℝ) - 2) : ℝ) : ℂ) •
        Matrix.vecMulVec (unionBasisVec₁ m) (star (unionBasisVec₁ m)) := by
  rw [rdm_eq_iso_mul hm]; ext a₁ a₂
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, unionSubspaceIso,
    Fin.sum_univ_two, Fin.isValue, ite_true, one_ne_zero, ite_false, unionTwoByTwo,
    Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, Pi.star_apply]
  ring

private lemma union_disc_bounds {m : ℕ} (hm : 2 ≤ m) :
    0 < 1 - 8 * ((2 ^ m : ℝ) - 1) * ((2 ^ m : ℝ) - 2) / ((2 ^ (2 * m) : ℝ) - 2) ^ 2 ∧
      1 - 8 * ((2 ^ m : ℝ) - 1) * ((2 ^ m : ℝ) - 2) / ((2 ^ (2 * m) : ℝ) - 2) ^ 2 < 1 := by
  have hN4 := two_pow_ge_four hm
  rw [show (2 ^ (2 * m) : ℝ) = (2 ^ m : ℝ) ^ 2 by rw [mul_comm, pow_mul]]
  have hDsq : 0 < ((2 ^ m : ℝ) ^ 2 - 2) ^ 2 := sq_pos_of_pos (by nlinarith)
  have hdiff : ((2 ^ m : ℝ) ^ 2 - 2) ^ 2 - 8 * ((2 ^ m : ℝ) - 1) * ((2 ^ m : ℝ) - 2) =
      ((2 ^ m : ℝ) ^ 2 - 6) ^ 2 + 24 * ((2 ^ m : ℝ) - 2) := by ring
  exact ⟨sub_pos.mpr ((div_lt_one hDsq).mpr (by nlinarith [sq_nonneg ((2 ^ m : ℝ) ^ 2 - 6)])),
    sub_lt_self _ (div_pos (by nlinarith) hDsq)⟩

private lemma sqrt_disc_lt_one {m : ℕ} (hm : 2 ≤ m) :
    Real.sqrt (1 - 8 * ((2 ^ m : ℝ) - 1) * ((2 ^ m : ℝ) - 2) /
      ((2 ^ (2 * m) : ℝ) - 2) ^ 2) < 1 :=
  (Real.sqrt_lt' (by norm_num)).mpr (by simpa using (union_disc_bounds hm).2)

/-- Subdominant nonzero eigenvalue `μ₋(m)` is strictly positive for `m ≥ 2`. -/
theorem zero_lt_unionMuMinus {m : ℕ} (hm : 2 ≤ m) : 0 < unionMuMinus m := by
  rw [unionMuMinus_apply]; linarith [sqrt_disc_lt_one hm]

/-- `μ₋(m) < μ₊(m)` for all `m ≥ 2`. -/
theorem unionMuMinus_lt_unionMuPlus {m : ℕ} (hm : 2 ≤ m) : unionMuMinus m < unionMuPlus m := by
  have hpos := Real.sqrt_pos.mpr (union_disc_bounds hm).1
  rw [unionMuMinus_apply, unionMuPlus_apply]; linarith

/-- Dominant eigenvalue `μ₊(m) < 1` for all `m ≥ 2`. -/
theorem unionMuPlus_lt_one {m : ℕ} (hm : 2 ≤ m) : unionMuPlus m < 1 := by
  rw [unionMuPlus_apply]; linarith [sqrt_disc_lt_one hm]

/-- Trace identity `μ₊(m) + μ₋(m) = 1`. -/
theorem unionMuPlus_add_unionMuMinus (m : ℕ) : unionMuPlus m + unionMuMinus m = 1 := by
  rw [unionMuPlus_apply, unionMuMinus_apply]; ring

/-- Determinant identity for `unionMuPlus m * unionMuMinus m` when `m ≥ 2`. -/
theorem unionMuPlus_mul_unionMuMinus {m : ℕ} (hm : 2 ≤ m) :
    unionMuPlus m * unionMuMinus m =
      2 * ((2 ^ m : ℝ) - 1) * ((2 ^ m : ℝ) - 2) / ((2 ^ (2 * m) : ℝ) - 2) ^ 2 := by
  have hsq := Real.sq_sqrt (union_disc_bounds hm).1.le
  rw [unionMuPlus_apply, unionMuMinus_apply]
  calc ((1 + Real.sqrt _) / 2) * ((1 - Real.sqrt _) / 2) = (1 - Real.sqrt _ ^ 2) / 4 := by ring
    _ = _ := by rw [hsq]; ring

private lemma charpoly_unionTwoByTwo {m : ℕ} (hm : 2 ≤ m) :
    (unionTwoByTwo m).charpoly =
      (Polynomial.X - Polynomial.C (unionMuPlus m : ℂ)) *
        (Polynomial.X - Polynomial.C (unionMuMinus m : ℂ)) := by
  have hN4 := two_pow_ge_four hm
  have hpow : (2 ^ (2 * m) : ℝ) = (2 ^ m : ℝ) ^ 2 := by rw [mul_comm, pow_mul]
  have hDne : (2 ^ m : ℝ) ^ 2 - 2 ≠ 0 := by nlinarith
  have htr : (unionTwoByTwo m).trace = (unionMuPlus m : ℂ) + (unionMuMinus m : ℂ) := by
    rw [← Complex.ofReal_add, unionMuPlus_add_unionMuMinus m, Complex.ofReal_one]
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Fin.isValue, unionTwoByTwo,
      Matrix.of_apply, ite_true, one_ne_zero, ite_false, ← Complex.ofReal_add]
    congr 1; rw [hpow]; field_simp; ring
  have hdet : (unionTwoByTwo m).det = (unionMuPlus m : ℂ) * (unionMuMinus m : ℂ) := by
    rw [← Complex.ofReal_mul, unionMuPlus_mul_unionMuMinus hm]
    simp only [Matrix.det_fin_two, Fin.isValue, unionTwoByTwo, Matrix.of_apply,
      ite_true, one_ne_zero, ite_false, ← Complex.ofReal_mul, ← Complex.ofReal_sub]
    congr 1; rw [hpow]
    have hsq := Real.mul_self_sqrt (by linarith : 0 ≤ (2 ^ m : ℝ) - 1)
    field_simp; nlinarith [hsq]
  rw [Matrix.charpoly_fin_two, htr, hdet]; simp only [map_add, map_mul]; ring

/-- Exact characteristic polynomial of the reduced density matrix of `|𝕌_{2m-1}⟩` for `m ≥ 2`. -/
theorem charpoly_reducedDensityMatrix_almostPrimeUnionState_sub_one {m : ℕ} (hm : 2 ≤ m) :
    (reducedDensityMatrix
      (bipartiteSplit m m (almostPrimeUnionState (m + m) (m + m - 1)))).charpoly =
      Polynomial.X ^ (2 ^ m - 2) *
        ((Polynomial.X - Polynomial.C (unionMuPlus m : ℂ)) *
          (Polynomial.X - Polynomial.C (unionMuMinus m : ℂ))) := by
  have hle : Fintype.card (Fin 2) ≤ Fintype.card (Fin (2 ^ m)) := by
    simp only [Fintype.card_fin]
    exact le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hm)
  rw [rdm_eq_iso_mul hm, Matrix.charpoly_mul_comm_of_le (unionSubspaceIso m * unionTwoByTwo m)
    (unionSubspaceIso m)ᴴ hle]
  simp only [Fintype.card_fin, ← Matrix.mul_assoc, unionSubspaceIso_conjTranspose_mul hm,
    Matrix.one_mul, charpoly_unionTwoByTwo hm]

private lemma roots_rdm_apu {m : ℕ} (hm : 2 ≤ m) :
    (reducedDensityMatrix
      (bipartiteSplit m m (almostPrimeUnionState (m + m) (m + m - 1)))).charpoly.roots =
      (2 ^ m - 2) • ({0} : Multiset ℂ) + {(unionMuPlus m : ℂ), (unionMuMinus m : ℂ)} := by
  have hmul : (Polynomial.X - Polynomial.C (unionMuPlus m : ℂ)) *
      (Polynomial.X - Polynomial.C (unionMuMinus m : ℂ)) ≠ 0 :=
    mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)
  rw [charpoly_reducedDensityMatrix_almostPrimeUnionState_sub_one hm,
    Polynomial.roots_mul (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) hmul),
    Polynomial.roots_X_pow, Polynomial.roots_mul hmul, Polynomial.roots_X_sub_C,
    Polynomial.roots_X_sub_C]; rfl

/-- Exact dominant eigenvalue `λ₀ = μ₊(m)` of the reduced density matrix of `|𝕌_{2m-1}⟩`. -/
theorem dominantEigenvalue_reducedDensityMatrix_almostPrimeUnionState_sub_one {m : ℕ}
    (hm : 2 ≤ m) :
    dominantEigenvalue
      (reducedDensityMatrix (bipartiteSplit m m (almostPrimeUnionState (m + m) (m + m - 1))))
      (isHermitian_reducedDensityMatrix _) = unionMuPlus m := by
  have hr := roots_rdm_apu hm
  have hpos : 0 < unionMuPlus m :=
    (zero_lt_unionMuMinus hm).trans (unionMuMinus_lt_unionMuPlus hm)
  refine domEig_eq_of_roots (isHermitian_reducedDensityMatrix _) (fun x hx ↦ ?_)
    (by rw [hr, Multiset.map_add, Multiset.mem_add]; right; simp)
  simp only [hr, Multiset.map_add, Multiset.map_nsmul, Multiset.insert_eq_cons, Multiset.map_cons,
    Multiset.map_singleton, Multiset.mem_add, Multiset.mem_nsmul, Multiset.mem_cons,
    Multiset.mem_singleton, RCLike.re_to_complex, Complex.zero_re, Complex.ofReal_re] at hx
  rcases hx with ⟨_, rfl⟩ | rfl | rfl <;>
    first | exact hpos.le | exact le_rfl | exact (unionMuMinus_lt_unionMuPlus hm).le

/-- Dominant eigenvalue of the reduced density matrix of `|𝕌_{2m-1}⟩` is `< 1` for `m ≥ 2`. -/
theorem dominantEigenvalue_almostPrimeUnionState_sub_one_lt_one {m : ℕ} (hm : 2 ≤ m) :
    dominantEigenvalue
      (reducedDensityMatrix (bipartiteSplit m m (almostPrimeUnionState (m + m) (m + m - 1))))
      (isHermitian_reducedDensityMatrix _) < 1 := by
  rw [dominantEigenvalue_reducedDensityMatrix_almostPrimeUnionState_sub_one hm]
  exact unionMuPlus_lt_one hm

/-- Exact von Neumann entropy of `|𝕌_{2m-1}⟩` for all `m ≥ 2`. -/
theorem vonNeumannEntropy_reducedDensityMatrix_almostPrimeUnionState_sub_one {m : ℕ}
    (hm : 2 ≤ m) :
    (reducedDensityMatrix
      (bipartiteSplit m m (almostPrimeUnionState (m + m) (m + m - 1)))).vonNeumannEntropy =
      Real.negMulLog (unionMuPlus m) + Real.negMulLog (unionMuMinus m) := by
  have hH := isHermitian_reducedDensityMatrix
    (bipartiteSplit m m (almostPrimeUnionState (m + m) (m + m - 1)))
  rw [hH.vonNeumannEntropy_eq_sum_negMulLog, sum_eig_eq_roots hH, roots_rdm_apu hm]
  simp [Multiset.map_nsmul, Multiset.sum_nsmul, Real.negMulLog_zero]

private lemma negMulLog_pos_of_mem_Ioo {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    0 < Real.negMulLog x := by
  rw [Real.negMulLog, neg_mul, neg_pos]; exact mul_neg_of_pos_of_neg hx0 (Real.log_neg hx0 hx1)

/-- Refutation of the Sec. 4.4 zero-entropy claim for `|𝕌_{n-1}⟩`: for ALL even
`n = m + m ≥ 4`, the natural bipartition von Neumann entropy of `|𝕌_{n-1}⟩` is strictly
positive. -/
theorem vonNeumannEntropy_almostPrimeUnionState_sub_one_pos {m : ℕ} (hm : 2 ≤ m) :
    0 < (reducedDensityMatrix
      (bipartiteSplit m m (almostPrimeUnionState (m + m) (m + m - 1)))).vonNeumannEntropy := by
  rw [vonNeumannEntropy_reducedDensityMatrix_almostPrimeUnionState_sub_one hm]
  exact add_pos
    (negMulLog_pos_of_mem_Ioo ((zero_lt_unionMuMinus hm).trans (unionMuMinus_lt_unionMuPlus hm))
      (unionMuPlus_lt_one hm))
    (negMulLog_pos_of_mem_Ioo (zero_lt_unionMuMinus hm)
      ((unionMuMinus_lt_unionMuPlus hm).trans (unionMuPlus_lt_one hm)))

private lemma union_disc_two :
    Real.sqrt (1 - 8 * ((2 ^ 2 : ℝ) - 1) * ((2 ^ 2 : ℝ) - 2) / ((2 ^ (2 * 2) : ℝ) - 2) ^ 2) =
      Real.sqrt 37 / 7 := by
  rw [show (1 : ℝ) - 8 * ((2 ^ 2 : ℝ) - 1) * ((2 ^ 2 : ℝ) - 2) / ((2 ^ (2 * 2) : ℝ) - 2) ^ 2 =
      37 / 7 ^ 2 by norm_num, Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num)]

/-- Explicit value `μ₊(2) = (7 + √37) / 14`. -/
theorem unionMuPlus_two : unionMuPlus 2 = (7 + Real.sqrt 37) / 14 := by
  rw [unionMuPlus_apply, union_disc_two]; ring

/-- Explicit value `μ₋(2) = (7 - √37) / 14`. -/
theorem unionMuMinus_two : unionMuMinus 2 = (7 - Real.sqrt 37) / 14 := by
  rw [unionMuMinus_apply, union_disc_two]; ring

/-- Concrete `n = 4` counterexample to the Sec. 4.4 zero-entropy claim: `S(ρ_A(|𝕌₃⟩)) > 0`
with exact spectrum `(7 ± √37) / 14` and `0, 0`. -/
theorem vonNeumannEntropy_almostPrimeUnionState_four_three_eq :
    (reducedDensityMatrix (bipartiteSplit 2 2 (almostPrimeUnionState 4 3))).vonNeumannEntropy =
      Real.negMulLog ((7 + Real.sqrt 37) / 14) + Real.negMulLog ((7 - Real.sqrt 37) / 14) := by
  change (reducedDensityMatrix
    (bipartiteSplit 2 2 (almostPrimeUnionState (2 + 2) (2 + 2 - 1)))).vonNeumannEntropy = _
  rw [vonNeumannEntropy_reducedDensityMatrix_almostPrimeUnionState_sub_one (le_refl 2),
    unionMuPlus_two, unionMuMinus_two]

/-- Strict positivity of the `n = 4` counterexample entropy `S(ρ_A(|𝕌₃⟩)) > 0`. -/
theorem vonNeumannEntropy_almostPrimeUnionState_four_three_pos :
    0 < (reducedDensityMatrix
      (bipartiteSplit 2 2 (almostPrimeUnionState 4 3))).vonNeumannEntropy := by
  change 0 < (reducedDensityMatrix
    (bipartiteSplit 2 2 (almostPrimeUnionState (2 + 2) (2 + 2 - 1)))).vonNeumannEntropy
  exact vonNeumannEntropy_almostPrimeUnionState_sub_one_pos (le_refl 2)

private lemma tendsto_union_disc_sqrt :
    Tendsto (fun m : ℕ ↦ Real.sqrt (1 - 8 * ((2 ^ m : ℝ) - 1) * ((2 ^ m : ℝ) - 2) /
      ((2 ^ (2 * m) : ℝ) - 2) ^ 2)) atTop (𝓝 1) := by
  have hinv : Tendsto (fun m : ℕ ↦ 32 / ((2 : ℝ) ^ m) ^ 2) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (32 : ℝ))).div_atTop ((tendsto_pow_atTop
      (by norm_num : 2 ≠ 0)).comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)))
  have hbound : ∀ᶠ m : ℕ in atTop,
      0 ≤ 8 * ((2 ^ m : ℝ) - 1) * ((2 ^ m : ℝ) - 2) / ((2 ^ (2 * m) : ℝ) - 2) ^ 2 ∧
      8 * ((2 ^ m : ℝ) - 1) * ((2 ^ m : ℝ) - 2) / ((2 ^ (2 * m) : ℝ) - 2) ^ 2 ≤
        32 / ((2 : ℝ) ^ m) ^ 2 := by
    filter_upwards [eventually_ge_atTop 2] with m hm
    have h4 := two_pow_ge_four hm
    rw [show (2 ^ (2 * m) : ℝ) = (2 ^ m : ℝ) ^ 2 by rw [mul_comm, pow_mul]]
    have hD_sq : (((2 ^ m : ℝ) ^ 2) / 2) ^ 2 ≤ ((2 ^ m : ℝ) ^ 2 - 2) ^ 2 := by
      have hge : (2 ^ m : ℝ) ^ 2 / 2 ≤ (2 ^ m : ℝ) ^ 2 - 2 := by nlinarith
      exact pow_le_pow_left₀ (by positivity) hge 2
    refine ⟨div_nonneg (by nlinarith) (sq_nonneg _), ?_⟩
    calc 8 * ((2 ^ m : ℝ) - 1) * ((2 ^ m : ℝ) - 2) / ((2 ^ m : ℝ) ^ 2 - 2) ^ 2
      _ ≤ (8 * (2 ^ m : ℝ) ^ 2) / (((2 ^ m : ℝ) ^ 2) / 2) ^ 2 :=
          div_le_div₀ (by positivity) (by nlinarith) (by positivity) hD_sq
      _ = 32 / (2 ^ m : ℝ) ^ 2 := by
          have hpos : (2 ^ m : ℝ) ≠ 0 := by positivity
          field_simp; ring
  have herr := tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x := (0 : ℝ)))
    hinv (hbound.mono fun _ h ↦ h.1) (hbound.mono fun _ h ↦ h.2)
  have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub herr
  rw [sub_zero] at hsub
  have hcomp := (Real.continuous_sqrt.tendsto 1).comp hsub
  rw [Real.sqrt_one] at hcomp; exact hcomp

/-- Asymptotic limit `μ₊(m) → 1` as `m → ∞`. -/
theorem tendsto_unionMuPlus : Tendsto unionMuPlus atTop (𝓝 1) := by
  simpa only [unionMuPlus_def, show ((1 : ℝ) + 1) / 2 = 1 by norm_num] using
    ((tendsto_const_nhds (x := (1 : ℝ))).add tendsto_union_disc_sqrt).div_const 2

/-- Asymptotic limit `μ₋(m) → 0` as `m → ∞`. -/
theorem tendsto_unionMuMinus : Tendsto unionMuMinus atTop (𝓝 0) := by
  simpa only [unionMuMinus_def, show ((1 : ℝ) - 1) / 2 = 0 by norm_num] using
    ((tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_union_disc_sqrt).div_const 2

/-- Asymptotically as `n = m + m → ∞`, the dominant eigenvalue of `|𝕌_{n-1}⟩` approaches `1`. -/
theorem tendsto_dominantEigenvalue_almostPrimeUnionState_sub_one :
    Tendsto (fun m ↦ dominantEigenvalue
      (reducedDensityMatrix (bipartiteSplit m m (almostPrimeUnionState (m + m) (m + m - 1))))
      (isHermitian_reducedDensityMatrix _)) atTop (𝓝 1) := by
  refine tendsto_unionMuPlus.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with m hm
  exact (dominantEigenvalue_reducedDensityMatrix_almostPrimeUnionState_sub_one hm).symm

/-- Asymptotically as `n = m + m → ∞`, the natural bipartition entropy of `|𝕌_{n-1}⟩`
converges to `0`, explaining why Fig. 16 at `n = 26` approaches `(1, 0)`. -/
theorem tendsto_vonNeumannEntropy_almostPrimeUnionState_sub_one :
    Tendsto (fun m ↦ (reducedDensityMatrix
      (bipartiteSplit m m (almostPrimeUnionState (m + m) (m + m - 1)))).vonNeumannEntropy)
      atTop (𝓝 0) := by
  have h1 : Tendsto (fun m ↦ Real.negMulLog (unionMuPlus m)) atTop (𝓝 0) := by
    rw [← Real.negMulLog_one]
    exact (Real.continuous_negMulLog.tendsto 1).comp tendsto_unionMuPlus
  have h2 : Tendsto (fun m ↦ Real.negMulLog (unionMuMinus m)) atTop (𝓝 0) := by
    rw [← Real.negMulLog_zero]
    exact (Real.continuous_negMulLog.tendsto 0).comp tendsto_unionMuMinus
  have hsum : Tendsto (fun m ↦ Real.negMulLog (unionMuPlus m) + Real.negMulLog (unionMuMinus m))
      atTop (𝓝 0) := by simpa only [add_zero] using h1.add h2
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with m hm
  exact (vonNeumannEntropy_reducedDensityMatrix_almostPrimeUnionState_sub_one hm).symm

end AlmostPrimeUnionSpectrum

end Papers.arxiv_2303_13587
