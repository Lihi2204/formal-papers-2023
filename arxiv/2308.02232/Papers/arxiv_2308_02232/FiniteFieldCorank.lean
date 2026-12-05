module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue Xu, Xiuwu Zhu, "Error term in the
   Cohen-Lenstra heuristic via random matrix approach", arXiv:2308.02232,
   https://arxiv.org/abs/2308.02232. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.RankEnumeration
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.FieldTheory.Finite.Basic

/-!
# Finite-Field Matrix Corank Distributions and Skew Centrosymmetric Reduction

This module formalizes the finite-field random-matrix foundations from Sections 1.3, 4.1, and 4.2
of Xu and Zhu (*Error term in the Cohen-Lenstra heuristic via random matrix approach*,
`arXiv:2308.02232`).

## Main declarations

- `corank`, `corankProb`, `ffEtaFin`: matrix corank `r - M.rank`, uniform corank probability on
  `n × (n + m)` matrices over a finite field `F`, and the truncated Euler product `ffEtaFin`.
- `corankProb_eq_card_rankFinset_div`, `corankProb_eq_etaFin`, `sum_corankProb_eq_one`: exact
  bridge to `Matrix.rankFinset` and the classical finite-field corank distribution formula.
- `transUniform`, `markovDist`, `gerth_uniform_corank`: the uniform corank Markov transition
  kernel and Gerth's theorem identifying `corankProb n m k F` with the `n`-step distribution
  starting from `δ₀`.
- `IsSkewCentrosymmetric`, `skewCentrosymSubspace`, `skewCentrosymEvenEquiv`,
  `skewCentrosymOddEquiv`: the subspace of skew centrosymmetric matrices over a field of
  characteristic not `2` and explicit linear equivalences to `n × n` and `n × (n + 1)` matrices.
- `even_rank_of_isSkewCentrosymmetric`, `skewCentrosymEven_corank_eq`, `skewCentrosymOdd_corank_eq`,
  `prob_corank_skewCentrosym_even`, `prob_corank_skewCentrosym_odd`: even-rank theorem and exact
  corank distribution identities for odd-characteristic skew centrosymmetric matrices.

## Source correspondence

- `Error_term.tex`, Section 1.3 (lines 305-320) and Section 4.1
  (lines 738-750, 871-875): `corank`, `corankProb`, `corankProb_eq_etaFin`, `transUniform`,
  `markovDist`, `gerth_uniform_corank`.
- `Error_term.tex`, Section 4.2 (lines 914-931):
  `IsSkewCentrosymmetric`, `skewCentrosymSubspace`, `even_rank_of_isSkewCentrosymmetric`,
  `skewCentrosymEvenEquiv`, `skewCentrosymOddEquiv`, `prob_corank_skewCentrosym_even`,
  `prob_corank_skewCentrosym_odd`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2308_02232

open scoped Matrix

/-! ### Section 1: Matrix Corank and Uniform Corank Distribution -/

section Corank

/-- The corank of an `r × c` matrix `M` over a field `F`, defined as `r - M.rank`. -/
@[expose] noncomputable def corank {r c : ℕ} {F : Type*} [Field F]
    (M : Matrix (Fin r) (Fin c) F) : ℕ := r - M.rank

/-- Definitional unfolding lemma for `corank`. -/
theorem corank_def {r c : ℕ} {F : Type*} [Field F] (M : Matrix (Fin r) (Fin c) F) :
    corank M = r - M.rank := rfl

/-- The corank of an `r × c` matrix is at most `r`. -/
theorem corank_le {r c : ℕ} {F : Type*} [Field F] (M : Matrix (Fin r) (Fin c) F) :
    corank M ≤ r := Nat.sub_le r M.rank

/-- The rank and corank of an `r × c` matrix sum to `r`. -/
theorem rank_add_corank {r c : ℕ} {F : Type*} [Field F] (M : Matrix (Fin r) (Fin c) F) :
    M.rank + corank M = r := by have := M.rank_le_height; rw [corank_def]; omega

/-- The corank and rank of an `r × c` matrix sum to `r`. -/
theorem corank_add_rank {r c : ℕ} {F : Type*} [Field F] (M : Matrix (Fin r) (Fin c) F) :
    corank M + M.rank = r := by rw [add_comm, rank_add_corank]

/-- Characterization of `corank M = k` in terms of `M.rank = r - k` when `k ≤ r`. -/
theorem corank_eq_iff {r c : ℕ} {F : Type*} [Field F] (M : Matrix (Fin r) (Fin c) F)
    {k : ℕ} (hk : k ≤ r) : corank M = k ↔ M.rank = r - k := by
  have := M.rank_le_height; rw [corank_def]; omega

/-- Reindexing rows and columns by equivalences preserves matrix corank. -/
@[simp] theorem corank_submatrix_equiv {r c : ℕ} {F : Type*} [Field F]
    (M : Matrix (Fin r) (Fin c) F) (e₁ : Fin r ≃ Fin r) (e₂ : Fin c ≃ Fin c) :
    corank (M.submatrix e₁ e₂) = corank M := by simp [corank_def, Matrix.rank_submatrix]

/-- Transposing a square matrix preserves its corank. -/
@[simp] theorem corank_transpose_sq {n : ℕ} {F : Type*} [Field F]
    (M : Matrix (Fin n) (Fin n) F) : corank Mᵀ = corank M := by simp [corank_def]

/-- Uniform probability that an `n × (n + m)` matrix over a finite field `F` has corank `k`. -/
@[expose] noncomputable def corankProb (n m k : ℕ) (F : Type*) [Field F] [Fintype F] : ℝ :=
  ((Finset.univ.filter
    (fun M : Matrix (Fin n) (Fin (n + m)) F ↦ corank M = k)).card : ℝ) /
    ((Fintype.card F : ℝ) ^ (n * (n + m)))

/-- Definitional characterization of `corankProb`. -/
theorem corankProb_def (n m k : ℕ) (F : Type*) [Field F] [Fintype F] :
    corankProb n m k F =
      ((Finset.univ.filter
        (fun M : Matrix (Fin n) (Fin (n + m)) F ↦ corank M = k)).card : ℝ) /
        ((Fintype.card F : ℝ) ^ (n * (n + m))) := rfl

/-- `corankProb n m k F` is nonnegative. -/
theorem corankProb_nonneg (n m k : ℕ) (F : Type*) [Field F] [Fintype F] :
    0 ≤ corankProb n m k F := by rw [corankProb_def]; positivity

/-- When `k ≤ n`, `corankProb n m k F` expresses directly in terms of `Matrix.rankFinset`. -/
theorem corankProb_eq_card_rankFinset_div (n m k : ℕ) (F : Type*) [Field F] [Fintype F]
    (hk : k ≤ n) :
    corankProb n m k F =
      ((Matrix.rankFinset (Fin n) (Fin (n + m)) F (n - k)).card : ℝ) /
        ((Fintype.card F : ℝ) ^ (n * (n + m))) := by
  classical
  have hset : Finset.univ.filter (fun M : Matrix (Fin n) (Fin (n + m)) F ↦ corank M = k) =
      Matrix.rankFinset (Fin n) (Fin (n + m)) F (n - k) := by
    ext M; simp [Matrix.rankFinset_def, corank_eq_iff M hk]
  rw [corankProb_def, hset]

/-- `corankProb n m k F` vanishes for `n < k`. -/
theorem corankProb_eq_zero_of_lt (n m k : ℕ) (F : Type*) [Field F] [Fintype F]
    (hk : n < k) : corankProb n m k F = 0 := by
  rw [corankProb_def]
  have hfilt : Finset.univ.filter
      (fun M : Matrix (Fin n) (Fin (n + m)) F ↦ corank M = k) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro M hM; rw [Finset.mem_filter] at hM; exact absurd (hM.2 ▸ corank_le M) (not_le_of_gt hk)
  simp [hfilt]

/-- At `n = 0`, the unique `0 × (0 + m)` matrix has corank `0`. -/
@[simp] theorem corankProb_zero_left (m k : ℕ) (F : Type*) [Field F] [Fintype F] :
    corankProb 0 m k F = if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst hk; simp [corankProb_eq_card_rankFinset_div 0 m 0 F le_rfl]
  · simp [hk, corankProb_eq_zero_of_lt 0 m k F (Nat.pos_of_ne_zero hk)]

/-- The corank probabilities over `0 ≤ k ≤ n` sum to `1`. -/
theorem sum_corankProb_eq_one (n m : ℕ) (F : Type*) [Field F] [Fintype F] :
    ∑ k ∈ Finset.range (n + 1), corankProb n m k F = 1 := by
  have hsum : ∑ k ∈ Finset.range (n + 1), corankProb n m k F =
      ∑ k ∈ Finset.range (n + 1),
        ((Matrix.rankFinset (Fin n) (Fin (n + m)) F (n - k)).card : ℝ) *
          ((Fintype.card F : ℝ) ^ (n * (n + m)))⁻¹ :=
    Finset.sum_congr rfl fun k hk ↦ by
      rw [corankProb_eq_card_rankFinset_div n m k F (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)),
        div_eq_mul_inv]
  have hflip :
      ∑ k ∈ Finset.range (n + 1), (Matrix.rankFinset (Fin n) (Fin (n + m)) F (n - k)).card =
        ∑ r ∈ Finset.range (n + 1), (Matrix.rankFinset (Fin n) (Fin (n + m)) F r).card := by
    rw [← Finset.sum_range_reflect (fun r ↦ (Matrix.rankFinset (Fin n) (Fin (n + m)) F r).card)
      (n + 1)]
    exact Finset.sum_congr rfl fun _ _ ↦ rfl
  have hcard_sum : ∑ r ∈ Finset.range (n + 1), (Matrix.rankFinset (Fin n) (Fin (n + m)) F r).card =
      Fintype.card F ^ (n * (n + m)) := by
    simpa [Fintype.card_fin, min_eq_left (Nat.le_add_right n m)] using
      Matrix.sum_card_rankFinset (m := Fin n) (n := Fin (n + m)) (F := F)
  have hqpos : (0 : ℝ) < (Fintype.card F : ℝ) ^ (n * (n + m)) := by
    have : 0 < Fintype.card F := Fintype.card_pos; positivity
  rw [hsum, ← Finset.sum_mul, ← Nat.cast_sum, hflip, hcard_sum, Nat.cast_pow,
    mul_inv_cancel₀ hqpos.ne']

/-- Truncated finite-field Euler product `∏ j ∈ Finset.range k, (1 - q ^ (-(j + 1 : ℤ)))`. -/
@[expose] noncomputable def ffEtaFin (k : ℕ) (q : ℝ) : ℝ :=
  ∏ j ∈ Finset.range k, (1 - q ^ (-(j + 1 : ℤ)))

/-- Definitional unfolding of `ffEtaFin`. -/
theorem ffEtaFin_def (k : ℕ) (q : ℝ) :
    ffEtaFin k q = ∏ j ∈ Finset.range k, (1 - q ^ (-(j + 1 : ℤ))) := rfl

/-- `ffEtaFin 0 q = 1`. -/
@[simp] theorem ffEtaFin_zero (q : ℝ) : ffEtaFin 0 q = 1 := by simp [ffEtaFin_def]

/-- Recurrence step `ffEtaFin (k + 1) q = ffEtaFin k q * (1 - q ^ (-(k + 1 : ℤ)))`. -/
theorem ffEtaFin_succ (k : ℕ) (q : ℝ) :
    ffEtaFin (k + 1) q = ffEtaFin k q * (1 - q ^ (-(k + 1 : ℤ))) := by
  simp [ffEtaFin_def, Finset.prod_range_succ]

private lemma one_sub_zpow_neg_pos {q : ℝ} (hq : 1 < q) {k : ℕ} (hk : k ≠ 0) :
    0 < 1 - q ^ (-(k : ℤ)) := by
  rw [sub_pos, zpow_neg]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast one_lt_pow₀ hq hk)

private lemma one_sub_zpow_neg_ne_zero {q : ℝ} (hq : 1 < q) {k : ℕ} (hk : k ≠ 0) :
    1 - q ^ (-(k : ℤ)) ≠ 0 := (one_sub_zpow_neg_pos hq hk).ne'

/-- For `1 < q`, `ffEtaFin k q` is strictly positive for every `k`. -/
theorem ffEtaFin_pos {q : ℝ} (hq : 1 < q) (k : ℕ) : 0 < ffEtaFin k q := by
  rw [ffEtaFin_def]
  exact Finset.prod_pos fun j _ ↦ by simpa using one_sub_zpow_neg_pos hq (Nat.succ_ne_zero j)

/-- For `1 < q`, `ffEtaFin k q` is nonzero for every `k`. -/
theorem ffEtaFin_ne_zero {q : ℝ} (hq : 1 < q) (k : ℕ) : ffEtaFin k q ≠ 0 :=
  (ffEtaFin_pos hq k).ne'

private lemma prod_one_sub_zpow_sub_mul_ffEtaFin (q : ℝ) {a k : ℕ} (hk : k ≤ a) :
    (∏ j ∈ Finset.range k, (1 - q ^ (-((a - j : ℕ) : ℤ)))) * ffEtaFin (a - k) q =
      ffEtaFin a q := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, mul_assoc]
    have hstep :
        (1 - q ^ (-((a - k : ℕ) : ℤ))) * ffEtaFin (a - (k + 1)) q = ffEtaFin (a - k) q := by
      rw [show a - k = (a - (k + 1)) + 1 by omega, ffEtaFin_succ, mul_comm]; push_cast; rfl
    rw [hstep, ih (Nat.le_of_succ_le hk)]

/-- Classical finite-field corank formula: for `r ≤ n` and `q = Fintype.card F`,
`corankProb n m r F = q ^ (-(r * (r + m) : ℤ)) * ffEtaFin (n + m) q * ffEtaFin n q /
  (ffEtaFin (n - r) q * ffEtaFin r q * ffEtaFin (r + m) q)`. -/
theorem corankProb_eq_etaFin (n m r : ℕ) (F : Type*) [Field F] [Fintype F] (hr : r ≤ n) :
    corankProb n m r F =
      (Fintype.card F : ℝ) ^ (-(r * (r + m) : ℤ)) *
        ffEtaFin (n + m) (Fintype.card F) * ffEtaFin n (Fintype.card F) /
        (ffEtaFin (n - r) (Fintype.card F) * ffEtaFin r (Fintype.card F) *
          ffEtaFin (r + m) (Fintype.card F)) := by
  set q : ℝ := (Fintype.card F : ℝ); set k : ℕ := n - r
  have hq_def : (Fintype.card F : ℝ) = q := rfl
  have hk_le : k ≤ n := Nat.sub_le n r; have hkr : k + r = n := Nat.sub_add_cancel hr
  have hq1 : 1 < q := Nat.one_lt_cast.mpr Fintype.one_lt_card
  have hq0 : q ≠ 0 := by linarith
  have hcard : ((Matrix.rankFinset (Fin n) (Fin (n + m)) F k).card : ℝ) =
      ∏ j ∈ Finset.range k, ((q ^ n - q ^ j) * (q ^ (n + m) - q ^ j)) / (q ^ k - q ^ j) := by
    have hrat := congrArg ((↑) : ℚ → ℝ)
      (Matrix.card_rankFinset_fin_rect_eq_prod_rat (F := F) n (n + m) k)
    simpa [q, Rat.cast_prod, Rat.cast_div, Rat.cast_mul, Rat.cast_sub, Rat.cast_pow,
      Rat.cast_natCast] using hrat
  rw [corankProb_eq_card_rankFinset_div n m r F hr, hq_def, hcard]
  have hfactor : ∀ j ∈ Finset.range k,
      ((q ^ n - q ^ j) * (q ^ (n + m) - q ^ j)) / (q ^ k - q ^ j) =
        q ^ ((n + (n + m) : ℤ) - k) *
          (((1 - q ^ (-((n - j : ℕ) : ℤ))) * (1 - q ^ (-((n + m - j : ℕ) : ℤ)))) /
            (1 - q ^ (-((k - j : ℕ) : ℤ)))) := by
    intro j hj; have hj_lt : j < k := Finset.mem_range.mp hj
    have hpow_sub (a : ℕ) (hja : j ≤ a) :
        q ^ a - q ^ j = q ^ a * (1 - q ^ (-((a - j : ℕ) : ℤ))) := by
      have ha_eq : (a : ℤ) + (-((a - j : ℕ) : ℤ)) = (j : ℤ) := by omega
      rw [mul_sub, mul_one, ← zpow_natCast q a, ← zpow_add₀ hq0, ha_eq]; norm_cast
    rw [hpow_sub n (hj_lt.le.trans hk_le),
      hpow_sub (n + m) (hj_lt.le.trans (hk_le.trans (Nat.le_add_right n m))), hpow_sub k hj_lt.le]
    have hden_ne := one_sub_zpow_neg_ne_zero hq1 (Nat.sub_pos_of_lt hj_lt).ne'
    have hpow_quot : q ^ ((n + (n + m) : ℤ) - k) = q ^ n * q ^ (n + m) / q ^ k := by
      rw [← zpow_natCast q n, ← zpow_natCast q (n + m), ← zpow_natCast q k,
        ← zpow_add₀ hq0, ← zpow_sub₀ hq0]; norm_cast
    rw [hpow_quot]; field_simp [pow_ne_zero k hq0, hden_ne]
  rw [Finset.prod_congr rfl hfactor, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_range, Finset.prod_div_distrib, Finset.prod_mul_distrib]
  have hpow_comb :
      (q ^ ((n + (n + m) : ℤ) - k)) ^ k / q ^ (n * (n + m)) = q ^ (-(r * (r + m) : ℤ)) := by
    rw [← zpow_natCast (q ^ ((n + (n + m) : ℤ) - k)) k, ← zpow_mul,
      ← zpow_natCast q (n * (n + m)), div_eq_mul_inv, ← zpow_neg, ← zpow_add₀ hq0]
    congr 1; have hnZ : (n : ℤ) = (k : ℤ) + (r : ℤ) := by exact_mod_cast hkr.symm
    push_cast; rw [hnZ]; ring
  have hp1 :
      ∏ j ∈ Finset.range k, (1 - q ^ (-((n - j : ℕ) : ℤ))) = ffEtaFin n q / ffEtaFin r q := by
    have h := prod_one_sub_zpow_sub_mul_ffEtaFin q hk_le
    rw [show n - k = r by omega] at h; exact eq_div_of_mul_eq (ffEtaFin_ne_zero hq1 r) h
  have hp2 : ∏ j ∈ Finset.range k, (1 - q ^ (-((n + m - j : ℕ) : ℤ))) =
      ffEtaFin (n + m) q / ffEtaFin (r + m) q := by
    have h := prod_one_sub_zpow_sub_mul_ffEtaFin q (hk_le.trans (Nat.le_add_right n m))
    rw [show n + m - k = r + m by omega] at h
    exact eq_div_of_mul_eq (ffEtaFin_ne_zero hq1 (r + m)) h
  have hp3 : ∏ j ∈ Finset.range k, (1 - q ^ (-((k - j : ℕ) : ℤ))) = ffEtaFin k q := by
    simpa using prod_one_sub_zpow_sub_mul_ffEtaFin q le_rfl
  rw [hp1, hp2, hp3, ← hpow_comb]
  field_simp [ffEtaFin_ne_zero hq1 k, ffEtaFin_ne_zero hq1 r, ffEtaFin_ne_zero hq1 (r + m)]

/-- At `r = n`, the uniform corank probability equals `q ^ (-(n * (n + m) : ℤ))`. -/
theorem corankProb_self (n m : ℕ) (F : Type*) [Field F] [Fintype F] :
    corankProb n m n F = (Fintype.card F : ℝ) ^ (-(n * (n + m) : ℤ)) := by
  have h := corankProb_eq_etaFin n m n F le_rfl
  have hq1 : (1 : ℝ) < (Fintype.card F : ℝ) := Nat.one_lt_cast.mpr Fintype.one_lt_card
  rw [Nat.sub_self, ffEtaFin_zero, one_mul] at h
  rw [h]; field_simp [ffEtaFin_ne_zero hq1 n, ffEtaFin_ne_zero hq1 (n + m)]

end Corank

/-! ### Section 2: Uniform Corank Markov Chain and Gerth's Theorem -/

section MarkovChain

/-- Uniform corank Markov transition kernel `P_m(i, j)` on `ℕ` for parameters `q` and `m`. -/
@[expose] noncomputable def transUniform (q m : ℝ) (i j : ℕ) : ℝ :=
  if j = i + 1 then q ^ (-(1 : ℝ) - 2 * (i : ℝ) - m)
  else if j = i then
    1 - (1 - q ^ (-(i : ℝ))) * (1 - q ^ (-m - (i : ℝ))) - q ^ (-(1 : ℝ) - 2 * (i : ℝ) - m)
  else if i = j + 1 then (1 - q ^ (-(i : ℝ))) * (1 - q ^ (-m - (i : ℝ)))
  else 0

/-- Definitional unfolding of `transUniform`. -/
theorem transUniform_def (q m : ℝ) (i j : ℕ) :
    transUniform q m i j =
      if j = i + 1 then q ^ (-(1 : ℝ) - 2 * (i : ℝ) - m)
      else if j = i then
        1 - (1 - q ^ (-(i : ℝ))) * (1 - q ^ (-m - (i : ℝ))) - q ^ (-(1 : ℝ) - 2 * (i : ℝ) - m)
      else if i = j + 1 then (1 - q ^ (-(i : ℝ))) * (1 - q ^ (-m - (i : ℝ)))
      else 0 := rfl

/-- Up-step transition probability `P_m(i, i + 1)`. -/
@[simp] theorem transUniform_succ_right (q m : ℝ) (i : ℕ) :
    transUniform q m i (i + 1) = q ^ (-(1 : ℝ) - 2 * (i : ℝ) - m) := by simp [transUniform_def]

/-- Diagonal transition probability `P_m(i, i)`. -/
@[simp] theorem transUniform_self (q m : ℝ) (i : ℕ) :
    transUniform q m i i =
      1 - (1 - q ^ (-(i : ℝ))) * (1 - q ^ (-m - (i : ℝ))) - q ^ (-(1 : ℝ) - 2 * (i : ℝ) - m) := by
  simp [transUniform_def]

/-- Down-step transition probability `P_m(j + 1, j)`. -/
@[simp] theorem transUniform_succ_left (q m : ℝ) (j : ℕ) :
    transUniform q m (j + 1) j =
      (1 - q ^ (-((j + 1 : ℕ) : ℝ))) * (1 - q ^ (-m - ((j + 1 : ℕ) : ℝ))) := by
  have h1 : j ≠ j + 1 + 1 := by omega
  simp [transUniform_def, h1]

/-- `transUniform q m i j = 0` whenever `i + 1 < j`. -/
theorem transUniform_eq_zero_of_lt_succ (q m : ℝ) {i j : ℕ} (h : i + 1 < j) :
    transUniform q m i j = 0 := by rw [transUniform_def]; split_ifs <;> first | rfl | omega

/-- `transUniform q m i j = 0` whenever `j + 1 < i`. -/
theorem transUniform_eq_zero_of_succ_lt (q m : ℝ) {i j : ℕ} (h : j + 1 < i) :
    transUniform q m i j = 0 := by rw [transUniform_def]; split_ifs <;> first | rfl | omega

/-- For `1 < q` and `-1 < m`, every diagonal entry `transUniform q m i i` is strictly positive. -/
theorem transUniform_self_pos {q m : ℝ} (hq : 1 < q) (hm : -1 < m) (i : ℕ) :
    0 < transUniform q m i i := by
  have hq0 : 0 < q := by linarith
  have hlt : ∀ x : ℝ, x < 0 → q ^ x < 1 := fun x hx ↦ by
    rw [← Real.rpow_zero q]; exact Real.rpow_lt_rpow_of_exponent_lt hq hx
  rw [transUniform_self]
  by_cases hi : i = 0
  · subst hi
    simp only [Nat.cast_zero, neg_zero, Real.rpow_zero, sub_self, zero_mul, sub_zero, mul_zero]
    exact sub_pos.mpr (hlt _ (by linarith))
  · have hi1 : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hi
    have hpow : q ^ (-(1 : ℝ) - 2 * (i : ℝ) - m) =
        q ^ (-m - (i : ℝ)) * q ^ (-(1 : ℝ) - (i : ℝ)) := by rw [← Real.rpow_add hq0]; ring_nf
    have hrew : 1 - (1 - q ^ (-(i : ℝ))) * (1 - q ^ (-m - (i : ℝ))) -
          q ^ (-(1 : ℝ) - 2 * (i : ℝ) - m) =
        q ^ (-(i : ℝ)) * (1 - q ^ (-m - (i : ℝ))) +
          q ^ (-m - (i : ℝ)) * (1 - q ^ (-(1 : ℝ) - (i : ℝ))) := by rw [hpow]; ring
    rw [hrew]
    exact add_pos (mul_pos (Real.rpow_pos_of_pos hq0 _) (sub_pos.mpr (hlt _ (by linarith))))
      (mul_pos (Real.rpow_pos_of_pos hq0 _) (sub_pos.mpr (hlt _ (by linarith))))

/-- For `1 < q` and `-1 < m`, every entry `transUniform q m i j` is nonnegative. -/
theorem transUniform_nonneg {q m : ℝ} (hq : 1 < q) (hm : -1 < m) (i j : ℕ) :
    0 ≤ transUniform q m i j := by
  have hq0 : 0 < q := by linarith
  have hlt : ∀ x : ℝ, x < 0 → q ^ x < 1 := fun x hx ↦ by
    rw [← Real.rpow_zero q]; exact Real.rpow_lt_rpow_of_exponent_lt hq hx
  by_cases h1 : j = i + 1
  · subst h1; exact (transUniform_succ_right q m i ▸ Real.rpow_pos_of_pos hq0 _).le
  · by_cases h2 : j = i
    · subst h2; exact (transUniform_self_pos hq hm j).le
    · by_cases h3 : i = j + 1
      · subst h3; rw [transUniform_succ_left]
        have hj1 : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := Nat.one_le_cast.mpr (Nat.succ_pos j)
        exact (mul_pos (sub_pos.mpr (hlt _ (by linarith)))
          (sub_pos.mpr (hlt _ (by linarith)))).le
      · simp [transUniform_def, h1, h2, h3]

/-- Row sum of `transUniform q m i` over `Finset.range (i + 2)` equals `1`. -/
theorem sum_transUniform_range_eq_one (q m : ℝ) (i : ℕ) :
    ∑ j ∈ Finset.range (i + 2), transUniform q m i j = 1 := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ]
  cases i with
  | zero => simp
  | succ k =>
    rw [Finset.sum_range_succ]
    have hz : ∑ j ∈ Finset.range k, transUniform q m (k + 1) j = 0 :=
      Finset.sum_eq_zero fun j hj ↦
        transUniform_eq_zero_of_succ_lt q m (by have := Finset.mem_range.mp hj; omega)
    rw [hz, zero_add, transUniform_succ_left, transUniform_self, transUniform_succ_right]; ring

/-- Infinite row sum `∑' j, transUniform q m i j = 1`. -/
theorem tsum_transUniform_eq_one (q m : ℝ) (i : ℕ) : ∑' j, transUniform q m i j = 1 := by
  rw [tsum_eq_sum (s := Finset.range (i + 2))]
  · exact sum_transUniform_range_eq_one q m i
  · intro j hj; rw [Finset.mem_range, not_lt] at hj
    exact transUniform_eq_zero_of_lt_succ q m (by omega)

/-- Finite-step distribution `(δ₀ P^n)(k)` of a Markov kernel `P : ℕ → ℕ → ℝ` on `ℕ`, starting
from the point mass `δ₀` at `0`. -/
@[expose] noncomputable def markovDist (P : ℕ → ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, k => if k = 0 then 1 else 0
  | n + 1, j => ∑ i ∈ Finset.range (n + 1), markovDist P n i * P i j

/-- At step `0`, `markovDist P 0` is the Dirac mass at `0`. -/
@[simp] theorem markovDist_zero (P : ℕ → ℕ → ℝ) (k : ℕ) :
    markovDist P 0 k = if k = 0 then 1 else 0 := rfl

/-- One-step recurrence for `markovDist`. -/
theorem markovDist_succ (P : ℕ → ℕ → ℝ) (n j : ℕ) :
    markovDist P (n + 1) j = ∑ i ∈ Finset.range (n + 1), markovDist P n i * P i j := rfl

/-- If `P` never jumps more than `+1`, then `markovDist P n` vanishes above `n`. -/
theorem markovDist_eq_zero_of_lt (P : ℕ → ℕ → ℝ) (hP : ∀ i j, i + 1 < j → P i j = 0) :
    ∀ {n j : ℕ}, n < j → markovDist P n j = 0
  | 0, j, hj => by simp [markovDist_zero, hj.ne']
  | n + 1, j, hj => by
    rw [markovDist_succ]; refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [hP i j (by have := Finset.mem_range.mp hi; omega), mul_zero]

/-- For right-bounded kernels, `markovDist P (n + 1) j` equals the infinite sum
`∑' i, markovDist P n i * P i j`. -/
theorem markovDist_succ_eq_tsum (P : ℕ → ℕ → ℝ) (hP : ∀ i j, i + 1 < j → P i j = 0)
    (n j : ℕ) : markovDist P (n + 1) j = ∑' i, markovDist P n i * P i j := by
  rw [markovDist_succ]; symm; refine tsum_eq_sum fun i hi ↦ ?_
  rw [markovDist_eq_zero_of_lt P hP (by rw [Finset.mem_range, not_lt] at hi; exact hi), zero_mul]

private lemma sum_range_mul_tridiag (f : ℕ → ℝ) (P : ℕ → ℕ → ℝ)
    (hP_up : ∀ i j, i + 1 < j → P i j = 0) (hP_dn : ∀ i j, j + 1 < i → P i j = 0)
    {n k : ℕ} (hk : k ≤ n) :
    ∑ i ∈ Finset.range (n + 1), f i * P i k =
      (if 0 < k then f (k - 1) * P (k - 1) k else 0) + f k * P k k +
        (if k < n then f (k + 1) * P (k + 1) k else 0) := by
  rw [show n + 1 = (k + 1) + (n - k) by omega, Finset.sum_range_add]
  have hL : ∑ i ∈ Finset.range (k + 1), f i * P i k =
      (if 0 < k then f (k - 1) * P (k - 1) k else 0) + f k * P k k := by
    rw [Finset.sum_range_succ]
    cases k with
    | zero => simp
    | succ k' =>
      rw [Finset.sum_range_succ]
      have hz : ∑ i ∈ Finset.range k', f i * P i (k' + 1) = 0 := Finset.sum_eq_zero fun i hi ↦ by
        rw [hP_up i (k' + 1) (by have := Finset.mem_range.mp hi; omega), mul_zero]
      simp [hz]
  have hR : ∑ i ∈ Finset.range (n - k), f (k + 1 + i) * P (k + 1 + i) k =
      if k < n then f (k + 1) * P (k + 1) k else 0 := by
    by_cases hkn : k < n
    · rw [show n - k = (n - k - 1) + 1 by omega, Finset.sum_range_succ', add_zero]
      have hz : ∑ i ∈ Finset.range (n - k - 1), f (k + 1 + (i + 1)) * P (k + 1 + (i + 1)) k = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by rw [hP_dn (k + 1 + (i + 1)) k (by omega), mul_zero]
      simp [hz, hkn]
    · simp [show n - k = 0 by omega, hkn]
  rw [hL, hR]

private lemma gerth_interior_step (n m k : ℕ) (F : Type*) [Field F] [Fintype F] (hk : k ≤ n) :
    corankProb (n + 1) m k F =
      (if 0 < k then corankProb n m (k - 1) F * transUniform (Fintype.card F) m (k - 1) k else 0) +
        corankProb n m k F * transUniform (Fintype.card F) m k k +
        (if k < n then corankProb n m (k + 1) F * transUniform (Fintype.card F) m (k + 1) k
          else 0) := by
  set q : ℝ := (Fintype.card F : ℝ); set P : ℕ → ℕ → ℝ := transUniform q (m : ℝ)
  have hq_def : (Fintype.card F : ℝ) = q := rfl
  have hq1 : 1 < q := Nat.one_lt_cast.mpr Fintype.one_lt_card; have hq0 : q ≠ 0 := by linarith
  set a : ℝ := q ^ (-(k : ℤ)); set b : ℝ := q ^ (-((k + m : ℕ) : ℤ))
  set c : ℝ := q ^ (-((n + 1 - k : ℕ) : ℤ))
  set C : ℝ := q ^ (-(k * (k + m) : ℤ)) * ffEtaFin (n + m) q * ffEtaFin n q /
    (ffEtaFin (n + 1 - k) q * ffEtaFin k q * ffEtaFin (k + m) q)
  have he1 := ffEtaFin_ne_zero hq1 (n + 1 - k)
  have he2 := ffEtaFin_ne_zero hq1 k; have he3 := ffEtaFin_ne_zero hq1 (k + m)
  have hLHS : corankProb (n + 1) m k F = C * ((1 - c * b) * (1 - c * a)) := by
    rw [corankProb_eq_etaFin (n + 1) m k F (Nat.le_succ_of_le hk), hq_def]
    have hnm : ffEtaFin (n + 1 + m) q = ffEtaFin (n + m) q * (1 - c * b) := by
      rw [show n + 1 + m = (n + m) + 1 by omega, ffEtaFin_succ]
      congr 2; rw [← zpow_add₀ hq0]; congr 1; omega
    have hn1 : ffEtaFin (n + 1) q = ffEtaFin n q * (1 - c * a) := by
      rw [ffEtaFin_succ]; congr 2; rw [← zpow_add₀ hq0]; congr 1; omega
    rw [hnm, hn1]; dsimp [C]; field_simp [he1, he2, he3]
  have hT1 :
      (if 0 < k then corankProb n m (k - 1) F * P (k - 1) k else 0) = C * ((1 - a) * (1 - b)) := by
    by_cases hk0 : 0 < k
    · simp only [hk0, ↓reduceIte]; rw [corankProb_eq_etaFin n m (k - 1) F (by omega), hq_def]
      have hidx : (k - 1) + 1 = k := Nat.sub_add_cancel hk0
      have hP1' : transUniform q (m : ℝ) (k - 1) k = q ^ (-(1 + 2 * (k - 1 : ℕ) + m : ℤ)) := by
        rw [show transUniform q (m : ℝ) (k - 1) k =
          transUniform q (m : ℝ) (k - 1) ((k - 1) + 1) by rw [hidx],
          transUniform_succ_right, ← Real.rpow_intCast]
        congr 1; push_cast; ring
      have hek : ffEtaFin k q = ffEtaFin (k - 1) q * (1 - a) := by
        rw [← hidx, ffEtaFin_succ]; congr 2; dsimp [a]; congr 1; omega
      have hekm : ffEtaFin (k + m) q = ffEtaFin (k - 1 + m) q * (1 - b) := by
        rw [show k + m = (k - 1 + m) + 1 by omega, ffEtaFin_succ]
        congr 2; dsimp [b]; congr 1; omega
      have hqexp : q ^ (-(((k - 1 : ℕ) : ℤ) * ((k - 1 : ℕ) + (m : ℤ)))) *
          q ^ (-(1 + 2 * (k - 1 : ℕ) + m : ℤ)) = q ^ (-((k : ℤ) * ((k : ℤ) + (m : ℤ)))) := by
        rw [← zpow_add₀ hq0]; congr 1; have hkZ : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
        rw [hkZ]; ring
      have hek' := ffEtaFin_ne_zero hq1 (k - 1); have hekm' := ffEtaFin_ne_zero hq1 (k - 1 + m)
      have ha1 : 1 - a ≠ 0 := one_sub_zpow_neg_ne_zero hq1 hk0.ne'
      have hb1 : 1 - b ≠ 0 := one_sub_zpow_neg_ne_zero hq1 (by omega : k + m ≠ 0)
      have hnum :
          q ^ (-(((k - 1 : ℕ) : ℤ) * ((k - 1 : ℕ) + (m : ℤ)))) *
              ffEtaFin (n + m) q * ffEtaFin n q * q ^ (-(1 + 2 * (k - 1 : ℕ) + m : ℤ)) =
            q ^ (-((k : ℤ) * ((k : ℤ) + (m : ℤ)))) * ffEtaFin (n + m) q * ffEtaFin n q := by
        rw [← hqexp]; ring
      change _ * transUniform q (m : ℝ) (k - 1) k = _
      rw [hP1', show n - (k - 1) = n + 1 - k by omega, div_mul_eq_mul_div, hnum]
      dsimp [C]; rw [hek, hekm]; field_simp [he1, hek', hekm', ha1, hb1]
    · have hk0' : k = 0 := by omega
      subst hk0'
      simp only [lt_self_iff_false, ↓reduceIte, a, Nat.cast_zero, neg_zero, zpow_zero, sub_self,
        zero_mul, mul_zero]
  have hT2 :
      corankProb n m k F * P k k = C * ((1 - c) * (1 - (1 - a) * (1 - b) - q⁻¹ * a * b)) := by
    rw [corankProb_eq_etaFin n m k F hk, hq_def]
    have hqpos : 0 < q := by linarith
    have ha' : q ^ (-(k : ℝ)) = a := by
      dsimp [a]; rw [← Real.rpow_intCast]; congr 1; push_cast; rfl
    have hb' : q ^ (-(m : ℝ) - (k : ℝ)) = b := by
      dsimp [b]; rw [← Real.rpow_intCast]; congr 1; push_cast; ring
    have hqab : q ^ (-(1 : ℝ) - 2 * (k : ℝ) - (m : ℝ)) = q⁻¹ * a * b := by
      dsimp [a, b]
      rw [← Real.rpow_neg_one, ← Real.rpow_intCast, ← Real.rpow_intCast,
        ← Real.rpow_add hqpos, ← Real.rpow_add hqpos]
      congr 1; push_cast; ring
    have hP2 : P k k = 1 - (1 - a) * (1 - b) - q⁻¹ * a * b := by
      dsimp [P]; rw [transUniform_self, ha', hb', hqab]
    have henc : ffEtaFin (n + 1 - k) q = ffEtaFin (n - k) q * (1 - c) := by
      rw [show n + 1 - k = (n - k) + 1 by omega, ffEtaFin_succ]; congr 2; dsimp [c]; congr 1; omega
    have henk := ffEtaFin_ne_zero hq1 (n - k)
    have hc1 : 1 - c ≠ 0 := one_sub_zpow_neg_ne_zero hq1 (by omega : n + 1 - k ≠ 0)
    rw [hP2]; dsimp [C]; rw [henc]; field_simp [henk, he2, he3, hc1]
  have hT3 : (if k < n then corankProb n m (k + 1) F * P (k + 1) k else 0) =
      C * (q⁻¹ * a * b * (1 - c) * (1 - q * c)) := by
    by_cases hkn : k < n
    · simp only [hkn, ↓reduceIte]; rw [corankProb_eq_etaFin n m (k + 1) F hkn, hq_def]
      have hP3 : P (k + 1) k =
          (1 - q ^ (-((k + 1 : ℕ) : ℤ))) * (1 - q ^ (-((k + 1 + m : ℕ) : ℤ))) := by
        dsimp [P]; rw [transUniform_succ_left]
        congr 1
        · rw [← Real.rpow_intCast]; push_cast; rfl
        · rw [← Real.rpow_intCast]; congr 2; push_cast; ring
      have hek1 : ffEtaFin (k + 1) q = ffEtaFin k q * (1 - q ^ (-((k + 1 : ℕ) : ℤ))) := by
        rw [ffEtaFin_succ]; push_cast; rfl
      have hekm1 : ffEtaFin (k + 1 + m) q =
          ffEtaFin (k + m) q * (1 - q ^ (-((k + 1 + m : ℕ) : ℤ))) := by
        rw [show k + 1 + m = (k + m) + 1 by omega, ffEtaFin_succ]; congr 2
      have hq_c : q * c = q ^ (-((n - k : ℕ) : ℤ)) := by
        dsimp [c]; conv_lhs => arg 1; rw [← zpow_one q]
        rw [← zpow_add₀ hq0]; congr 1; omega
      have henc2 : ffEtaFin (n + 1 - k) q = ffEtaFin (n - (k + 1)) q * (1 - q * c) * (1 - c) := by
        have hsub1 : -(((n - (k + 1) : ℕ) : ℤ) + 1) = -((n - k : ℕ) : ℤ) := by omega
        have hsub : -(((n - (k + 1) : ℕ) : ℤ) + 1 + 1) = -((n + 1 - k : ℕ) : ℤ) := by omega
        rw [show n + 1 - k = (n - k) + 1 by omega, ffEtaFin_succ,
          show n - k = (n - (k + 1)) + 1 by omega, ffEtaFin_succ, hq_c]
        dsimp [c]; rw [hsub1, hsub]
      have hqpow :
          q ^ (-(((k + 1 : ℕ) : ℤ) * (((k + 1 : ℕ) : ℤ) + (m : ℤ)))) =
            q ^ (-((k : ℤ) * ((k : ℤ) + (m : ℤ)))) * (q⁻¹ * a * b) := by
        dsimp [a, b]; rw [← zpow_neg_one]; simp_rw [← zpow_add₀ hq0]; congr 1; ring
      have henk1 := ffEtaFin_ne_zero hq1 (n - (k + 1))
      have hd1 : 1 - q ^ (-((k : ℤ) + 1)) ≠ 0 := by
        simpa [Nat.cast_succ] using one_sub_zpow_neg_ne_zero hq1 (Nat.succ_ne_zero k)
      have hd2 : 1 - q ^ (-((k : ℤ) + 1 + (m : ℤ))) ≠ 0 := by
        simpa [Nat.cast_add, Nat.cast_one] using
          one_sub_zpow_neg_ne_zero hq1 (by omega : k + 1 + m ≠ 0)
      have hc1 : 1 - c ≠ 0 := one_sub_zpow_neg_ne_zero hq1 (by omega : n + 1 - k ≠ 0)
      have hqc1 : 1 - q * c ≠ 0 := by
        rw [hq_c]; exact one_sub_zpow_neg_ne_zero hq1 (by omega : n - k ≠ 0)
      have hC_def : C = q ^ (-(k * (k + m) : ℤ)) * ffEtaFin (n + m) q * ffEtaFin n q /
          (ffEtaFin (n + 1 - k) q * ffEtaFin k q * ffEtaFin (k + m) q) := rfl
      rw [hP3, hqpow, hek1, hekm1, hC_def, henc2]
      push_cast; field_simp [henk1, he2, he3, hd1, hd2, hc1, hqc1]
    · have hkn_eq : k = n := by omega
      have hqc : q * c = 1 := by
        dsimp [c]; rw [hkn_eq, show n + 1 - n = 1 by omega]; simp [hq0]
      simp only [hkn, ↓reduceIte]; rw [hqc]; ring
  rw [hLHS, hT1, hT2, hT3]; field_simp [hq0]; ring

/-- **Gerth's theorem (uniform finite-field corank Markov chain).** For every `n m k : ℕ` and
finite field `F`, `corankProb n m k F` equals the `n`-step Markov distribution
`markovDist (transUniform (Fintype.card F) m) n k` starting from `δ₀`. -/
theorem gerth_uniform_corank (n m k : ℕ) (F : Type*) [Field F] [Fintype F] :
    corankProb n m k F = markovDist (transUniform (Fintype.card F) m) n k := by
  set q : ℝ := (Fintype.card F : ℝ); set P : ℕ → ℕ → ℝ := transUniform q (m : ℝ)
  have hq1 : 1 < q := Nat.one_lt_cast.mpr Fintype.one_lt_card
  induction n generalizing k with
  | zero => simp [corankProb_zero_left]
  | succ n ih =>
    rw [markovDist_succ]
    have hsum_ih : ∑ i ∈ Finset.range (n + 1), markovDist P n i * P i k =
        ∑ i ∈ Finset.range (n + 1), corankProb n m i F * P i k :=
      Finset.sum_congr rfl fun i _ ↦ by rw [ih i]
    rw [hsum_ih]
    rcases lt_trichotomy k (n + 1) with hk_lt | rfl | hk_gt
    · rw [sum_range_mul_tridiag (fun i ↦ corankProb n m i F) P
        (fun i j ↦ transUniform_eq_zero_of_lt_succ q m)
        (fun i j ↦ transUniform_eq_zero_of_succ_lt q m) (Nat.lt_succ_iff.mp hk_lt)]
      exact gerth_interior_step n m k F (Nat.lt_succ_iff.mp hk_lt)
    · rw [corankProb_self (n + 1) m F, Finset.sum_eq_single n]
      · rw [corankProb_self n m F]; dsimp [P]
        rw [transUniform_succ_right, ← Real.rpow_intCast, ← Real.rpow_intCast,
          ← Real.rpow_add (by linarith)]
        congr 1; push_cast; ring
      · intro i hi hne
        rw [show P i (n + 1) = 0 from
          transUniform_eq_zero_of_lt_succ q m (by have := Finset.mem_range.mp hi; omega), mul_zero]
      · intro hmem; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hmem
    · rw [corankProb_eq_zero_of_lt (n + 1) m k F hk_gt]; symm
      exact Finset.sum_eq_zero fun i hi ↦ by
        rw [show P i k = 0 from
          transUniform_eq_zero_of_lt_succ q m (by have := Finset.mem_range.mp hi; omega), mul_zero]

end MarkovChain

/-! ### Section 3: Skew Centrosymmetric Matrices and Rank Reduction -/

section SkewCentrosymmetric

/-- A square matrix `M : Matrix (Fin n) (Fin n) F` is skew centrosymmetric if it is
skew-symmetric (`M i j = -M j i`) and symmetric across the antidiagonal
(`M i j = M j.rev i.rev`). -/
@[expose] def IsSkewCentrosymmetric {n : ℕ} {F : Type*} [Ring F]
    (M : Matrix (Fin n) (Fin n) F) : Prop :=
  (∀ i j, M i j = -M j i) ∧ (∀ i j, M i j = M j.rev i.rev)

/-- Definitional unfolding lemma for `IsSkewCentrosymmetric`. -/
theorem isSkewCentrosymmetric_def {n : ℕ} {F : Type*} [Ring F]
    (M : Matrix (Fin n) (Fin n) F) :
    IsSkewCentrosymmetric M ↔ (∀ i j, M i j = -M j i) ∧ (∀ i j, M i j = M j.rev i.rev) :=
  Iff.rfl

/-- The zero matrix is skew centrosymmetric. -/
theorem isSkewCentrosymmetric_zero {n : ℕ} {F : Type*} [Ring F] :
    IsSkewCentrosymmetric (0 : Matrix (Fin n) (Fin n) F) := ⟨fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩

/-- The sum of two skew centrosymmetric matrices is skew centrosymmetric. -/
theorem isSkewCentrosymmetric_add {n : ℕ} {F : Type*} [Ring F]
    {M N : Matrix (Fin n) (Fin n) F} (hM : IsSkewCentrosymmetric M)
    (hN : IsSkewCentrosymmetric N) : IsSkewCentrosymmetric (M + N) :=
  ⟨fun i j ↦ by simp [hM.1 i j, hN.1 i j]; abel, fun i j ↦ by simp [hM.2 i j, hN.2 i j]⟩

/-- The negation of a skew centrosymmetric matrix is skew centrosymmetric. -/
theorem isSkewCentrosymmetric_neg {n : ℕ} {F : Type*} [Ring F]
    {M : Matrix (Fin n) (Fin n) F} (hM : IsSkewCentrosymmetric M) :
    IsSkewCentrosymmetric (-M) := ⟨fun i j ↦ by simp [hM.1 i j], fun i j ↦ by simp [hM.2 i j]⟩

/-- Scalar multiples of a skew centrosymmetric matrix over a commutative ring are skew
centrosymmetric. -/
theorem isSkewCentrosymmetric_smul {n : ℕ} {F : Type*} [CommRing F]
    (c : F) {M : Matrix (Fin n) (Fin n) F} (hM : IsSkewCentrosymmetric M) :
    IsSkewCentrosymmetric (c • M) := ⟨fun i j ↦ by simp [hM.1 i j], fun i j ↦ by simp [hM.2 i j]⟩

/-- Over a field `F`, the skew centrosymmetric matrices of order `n` form an `F`-submodule of
`Matrix (Fin n) (Fin n) F`. -/
@[expose] def skewCentrosymSubspace (n : ℕ) (F : Type*) [Field F] :
    Submodule F (Matrix (Fin n) (Fin n) F) where
  carrier := {M | IsSkewCentrosymmetric M}
  zero_mem' := isSkewCentrosymmetric_zero
  add_mem' := isSkewCentrosymmetric_add
  smul_mem' c _ hM := isSkewCentrosymmetric_smul c hM

/-- Membership characterization for `skewCentrosymSubspace`. -/
@[simp, grind =] theorem mem_skewCentrosymSubspace {n : ℕ} {F : Type*} [Field F]
    (M : Matrix (Fin n) (Fin n) F) :
    M ∈ skewCentrosymSubspace n F ↔ IsSkewCentrosymmetric M := Iff.rfl

/-- If a finite field `F` has odd cardinality, then `(2 : F) ≠ 0`. -/
theorem two_ne_zero_of_odd_card {F : Type*} [Field F] [Fintype F]
    (hq : Odd (Fintype.card F)) : (2 : F) ≠ 0 := by
  intro h2
  have hchar : CharP F 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr (by exact_mod_cast h2)
  obtain ⟨k, _, hcard⟩ := FiniteField.card F 2; rw [hcard] at hq
  exact Nat.not_odd_iff_even.mpr (even_iff_two_dvd.mpr (dvd_pow_self 2 k.ne_zero)) hq

/-- Over a field with `(2 : F) ≠ 0`, every diagonal entry of a skew centrosymmetric matrix
vanishes. -/
theorem diag_eq_zero_of_isSkewCentrosymmetric {n : ℕ} {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    {M : Matrix (Fin n) (Fin n) F} (hM : IsSkewCentrosymmetric M) (i : Fin n) :
    M i i = 0 := by
  have h2m : (2 : F) * M i i = 0 := by
    calc (2 : F) * M i i = M i i + M i i := two_mul _
      _ = M i i + (-M i i) := by rw [← hM.1 i i]
      _ = 0 := add_neg_cancel _
  exact (mul_eq_zero.mp h2m).resolve_left h2

/-- The rank of a block-diagonal matrix `fromBlocks A 0 0 D` over a field is `A.rank + D.rank`. -/
theorem rank_fromBlocks_zero₁₂_zero₂₁ {m₁ m₂ n₁ n₂ : Type*} {F : Type*}
    [Finite m₁] [Finite m₂] [Fintype n₁] [Fintype n₂] [Field F]
    (A : Matrix m₁ n₁ F) (D : Matrix m₂ n₂ F) :
    (Matrix.fromBlocks A (0 : Matrix m₁ n₂ F) (0 : Matrix m₂ n₁ F) D).rank =
      A.rank + D.rank := by
  have := Fintype.ofFinite m₁; have := Fintype.ofFinite m₂
  let e : (m₁ ⊕ m₂ → F) ≃ₗ[F] (m₁ → F) × (m₂ → F) :=
    { toFun := fun v ↦ (v ∘ Sum.inl, v ∘ Sum.inr)
      invFun := fun p ↦ Sum.elim p.1 p.2
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun v ↦ by ext (i | i) <;> rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  have hmulVec (x₁ : n₁ → F) (x₂ : n₂ → F) :
      (Matrix.fromBlocks A (0 : Matrix m₁ n₂ F) (0 : Matrix m₂ n₁ F) D) *ᵥ Sum.elim x₁ x₂ =
        Sum.elim (A *ᵥ x₁) (D *ᵥ x₂) := by
    ext (i | i) <;> simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  have hmap : Submodule.map e.toLinearMap (LinearMap.range
      (Matrix.fromBlocks A (0 : Matrix m₁ n₂ F) (0 : Matrix m₂ n₁ F) D).mulVecLin) =
      (LinearMap.range A.mulVecLin).prod (LinearMap.range D.mulVecLin) := by
    ext ⟨v₁, v₂⟩
    simp only [Submodule.mem_map, LinearMap.mem_range, Matrix.mulVecLin_apply,
      LinearEquiv.coe_coe, Submodule.mem_prod]
    constructor
    · rintro ⟨v, ⟨x, rfl⟩, hve⟩
      have hdecomp : x = Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) := by ext (j | j) <;> rfl
      have hx1 : (Matrix.fromBlocks A 0 0 D *ᵥ x) ∘ Sum.inl = v₁ := congrArg Prod.fst hve
      have hx2 : (Matrix.fromBlocks A 0 0 D *ᵥ x) ∘ Sum.inr = v₂ := congrArg Prod.snd hve
      rw [hdecomp, hmulVec] at hx1 hx2
      exact ⟨⟨x ∘ Sum.inl, by simpa using hx1⟩, ⟨x ∘ Sum.inr, by simpa using hx2⟩⟩
    · rintro ⟨⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩⟩
      refine ⟨Sum.elim (A *ᵥ x₁) (D *ᵥ x₂), ⟨Sum.elim x₁ x₂, hmulVec x₁ x₂⟩, ?_⟩
      ext i <;> simp [e, hx₁, hx₂]
  let pEquiv : ↥((LinearMap.range A.mulVecLin).prod (LinearMap.range D.mulVecLin)) ≃ₗ[F]
      ↥(LinearMap.range A.mulVecLin) × ↥(LinearMap.range D.mulVecLin) :=
    { toFun := fun x ↦ (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩)
      invFun := fun y ↦ ⟨(y.1.1, y.2.1), y.1.2, y.2.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl }
  rw [Matrix.rank, Matrix.rank, Matrix.rank, ← LinearEquiv.finrank_map_eq e, hmap,
    LinearEquiv.finrank_eq pEquiv, Module.finrank_prod]

private def evenSumEquiv (n : ℕ) : Fin n ⊕ Fin n ≃ Fin (2 * n) :=
  finSumFinEquiv.trans (finCongr (two_mul n).symm)

private def evenAntidiag {n : ℕ} : Fin n ⊕ Fin n → Fin n ⊕ Fin n
  | .inl i => .inr i.rev | .inr i => .inl i.rev

private lemma rev_evenSumEquiv (n : ℕ) (x : Fin n ⊕ Fin n) :
    (evenSumEquiv n x).rev = evenSumEquiv n (evenAntidiag x) := by
  apply Fin.ext; rcases x with i | i <;> simp [evenSumEquiv, evenAntidiag, Fin.val_rev,
    finSumFinEquiv] <;> omega

private def evenSwapRev (n : ℕ) : Fin n ⊕ Fin n ≃ Fin n ⊕ Fin n where
  toFun | .inl i => .inl i | .inr i => .inr i.rev
  invFun | .inl i => .inl i | .inr i => .inr i.rev
  left_inv x := by rcases x with i | i <;> simp
  right_inv x := by rcases x with i | i <;> simp

@[simp] private lemma evenSwapRev_inl (n : ℕ) (i : Fin n) : evenSwapRev n (.inl i) = .inl i := rfl
@[simp] private lemma evenSwapRev_inr (n : ℕ) (i : Fin n) :
    evenSwapRev n (.inr i) = .inr i.rev := rfl

private def evenBlockMat {n : ℕ} {F : Type*} [Neg F] (A B : Matrix (Fin n) (Fin n) F) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F
  | .inl i, .inl j => A i j | .inl i, .inr j => B i j
  | .inr i, .inl j => -B j i | .inr i, .inr j => -A i.rev j.rev

private lemma isSkewCentrosymmetric_evenBlockMat {n : ℕ} {F : Type*} [Ring F]
    {A B : Matrix (Fin n) (Fin n) F} (hA : ∀ i j, A i j = -A j i)
    (hB : ∀ i j, B i j = B j.rev i.rev) :
    IsSkewCentrosymmetric ((evenBlockMat A B).reindex (evenSumEquiv n) (evenSumEquiv n)) := by
  rw [isSkewCentrosymmetric_def]
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
  · obtain ⟨a, rfl⟩ := (evenSumEquiv n).surjective i
    obtain ⟨b, rfl⟩ := (evenSumEquiv n).surjective j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
    rcases a with i | i <;> rcases b with j | j
    · simp only [evenBlockMat]; exact hA i j
    · simp [evenBlockMat]
    · simp [evenBlockMat]
    · simp only [evenBlockMat, neg_neg]; rw [hA i.rev j.rev]; simp
  · obtain ⟨a, rfl⟩ := (evenSumEquiv n).surjective i
    obtain ⟨b, rfl⟩ := (evenSumEquiv n).surjective j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, rev_evenSumEquiv,
      Equiv.symm_apply_apply]
    rcases a with i | i <;> rcases b with j | j
    · simp only [evenBlockMat, evenAntidiag]; rw [hA i j]; simp
    · simp only [evenBlockMat, evenAntidiag]; exact hB i j
    · simp only [evenBlockMat, evenAntidiag]; exact congrArg Neg.neg (hB j i)
    · simp only [evenBlockMat, evenAntidiag]; rw [hA i.rev j.rev]; simp

private lemma evenBlock_rels {n : ℕ} {F : Type*} [Ring F]
    {M : Matrix (Fin (2 * n)) (Fin (2 * n)) F} (hM : IsSkewCentrosymmetric M) (i j : Fin n) :
    M (evenSumEquiv n (.inl j)) (evenSumEquiv n (.inl i)) =
        -M (evenSumEquiv n (.inl i)) (evenSumEquiv n (.inl j)) ∧
      M (evenSumEquiv n (.inl j)) (evenSumEquiv n (.inr i.rev)) =
        M (evenSumEquiv n (.inl i)) (evenSumEquiv n (.inr j.rev)) ∧
      M (evenSumEquiv n (.inr i)) (evenSumEquiv n (.inl j)) =
        -M (evenSumEquiv n (.inl j)) (evenSumEquiv n (.inr i)) ∧
      M (evenSumEquiv n (.inr i)) (evenSumEquiv n (.inr j)) =
        -M (evenSumEquiv n (.inl i.rev)) (evenSumEquiv n (.inl j.rev)) := by
  refine ⟨hM.1 _ _, ?_, hM.1 _ _, ?_⟩
  · simpa [rev_evenSumEquiv, evenAntidiag] using
      hM.2 (evenSumEquiv n (.inl j)) (evenSumEquiv n (.inr i.rev))
  · have ha := hM.2 (evenSumEquiv n (.inr i)) (evenSumEquiv n (.inr j))
    simp only [rev_evenSumEquiv, evenAntidiag] at ha; rw [ha, hM.1]

/-- Explicit `F`-linear equivalence from `2n × 2n` skew centrosymmetric matrices over a field `F`
with `(2 : F) ≠ 0` to `n × n` matrices over `F`. -/
noncomputable def skewCentrosymEvenEquiv (n : ℕ) {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) :
    skewCentrosymSubspace (2 * n) F ≃ₗ[F] Matrix (Fin n) (Fin n) F where
  toFun M := Matrix.of fun i j ↦
    M.1 (evenSumEquiv n (.inl i)) (evenSumEquiv n (.inl j)) -
      M.1 (evenSumEquiv n (.inl i)) (evenSumEquiv n (.inr j.rev))
  invFun X :=
    let A : Matrix (Fin n) (Fin n) F := (2 : F)⁻¹ • (X - Xᵀ)
    let B : Matrix (Fin n) (Fin n) F := (-(2 : F)⁻¹ • (X + Xᵀ)).submatrix id Fin.rev
    ⟨(evenBlockMat A B).reindex (evenSumEquiv n) (evenSumEquiv n),
      (mem_skewCentrosymSubspace _).mpr (isSkewCentrosymmetric_evenBlockMat
        (fun i j ↦ by simp [A]; ring) (fun i j ↦ by simp [B]; ring))⟩
  map_add' _ _ := by ext i j; simp [Matrix.add_apply]; ring
  map_smul' _ _ := by ext i j; simp [Matrix.smul_apply]; ring
  left_inv M := by
    ext i j; obtain ⟨a, rfl⟩ := (evenSumEquiv n).surjective i
    obtain ⟨b, rfl⟩ := (evenSumEquiv n).surjective j
    have hM := (mem_skewCentrosymSubspace M.1).mp M.2
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
    rcases a with i | i <;> rcases b with j | j
    · obtain ⟨h1, h2r, _, _⟩ := evenBlock_rels hM i j
      simp only [evenBlockMat, Matrix.smul_apply, Matrix.sub_apply, Matrix.transpose_apply,
        Matrix.of_apply, smul_eq_mul]; rw [h1, h2r]; field_simp [h2]; ring
    · obtain ⟨h1, h2r, _, _⟩ := evenBlock_rels hM i j.rev
      simp only [Fin.rev_rev] at h2r
      simp only [evenBlockMat, Matrix.submatrix_apply, id_eq, Matrix.smul_apply,
        Matrix.add_apply, Matrix.transpose_apply, Matrix.of_apply, smul_eq_mul, Fin.rev_rev]
      rw [h1, h2r]; field_simp [h2]; ring
    · obtain ⟨h1, h2r, _, _⟩ := evenBlock_rels hM j i.rev
      simp only [Fin.rev_rev] at h2r
      have h3' := (evenBlock_rels hM i j).2.2.1
      simp only [evenBlockMat, Matrix.submatrix_apply, id_eq, Matrix.smul_apply,
        Matrix.add_apply, Matrix.transpose_apply, Matrix.of_apply, smul_eq_mul, Fin.rev_rev]
      rw [h3', h1, ← h2r]; field_simp [h2]; ring
    · obtain ⟨h1, h2r, _, _⟩ := evenBlock_rels hM i.rev j.rev
      simp only [Fin.rev_rev] at h2r
      have h4 := (evenBlock_rels hM i j).2.2.2
      simp only [evenBlockMat, Matrix.smul_apply, Matrix.sub_apply, Matrix.transpose_apply,
        Matrix.of_apply, smul_eq_mul, Fin.rev_rev]; rw [h4, h1, h2r]; field_simp [h2]; ring
  right_inv X := by
    ext i j; simp only [Matrix.of_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_apply_apply, evenBlockMat, Matrix.smul_apply, Matrix.sub_apply,
      Matrix.transpose_apply, Matrix.add_apply, id_eq, Fin.rev_rev, smul_eq_mul]
    field_simp [h2]; ring

private lemma skewCentrosymEvenEquiv_apply (n : ℕ) {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    (M : skewCentrosymSubspace (2 * n) F) (i j : Fin n) :
    skewCentrosymEvenEquiv n h2 M i j =
      M.1 (evenSumEquiv n (.inl i)) (evenSumEquiv n (.inl j)) -
        M.1 (evenSumEquiv n (.inl i)) (evenSumEquiv n (.inr j.rev)) := rfl

/-- The rank of a `2n × 2n` skew centrosymmetric matrix over a field with `(2 : F) ≠ 0` is twice
the rank of its `n × n` image under `skewCentrosymEvenEquiv`. -/
theorem skewCentrosymEven_rank_eq (n : ℕ) {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    (M : skewCentrosymSubspace (2 * n) F) :
    M.1.rank = 2 * (skewCentrosymEvenEquiv n h2 M).rank := by
  let X := skewCentrosymEvenEquiv n h2 M
  let M' : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F :=
    M.1.submatrix (evenSumEquiv n) (evenSumEquiv n)
  let N : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F := M'.submatrix (evenSwapRev n) (evenSwapRev n)
  let U₁ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F := Matrix.fromBlocks 1 1 1 (-1)
  let U₂ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F := Matrix.fromBlocks 1 1 (-1) 1
  let W₂ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F := Matrix.fromBlocks 1 (-1) 1 1
  let V₁ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F := (2 : F)⁻¹ • U₁
  let V₂ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F := (2 : F)⁻¹ • W₂
  have htwo_one : (1 : Matrix (Fin n) (Fin n) F) + 1 = (2 : F) • 1 := by
    ext i j; simp [Matrix.one_apply]; split_ifs <;> simp [← two_mul]
  have hU₁sq : U₁ * U₁ = (2 : F) • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F) := by
    simp [U₁, Matrix.fromBlocks_multiply, htwo_one, ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul]
  have hU₂W₂ : U₂ * W₂ = (2 : F) • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F) := by
    simp [U₂, W₂, Matrix.fromBlocks_multiply, htwo_one, ← Matrix.fromBlocks_one,
      Matrix.fromBlocks_smul]
  have hW₂U₂ : W₂ * U₂ = (2 : F) • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F) := by
    simp [U₂, W₂, Matrix.fromBlocks_multiply, htwo_one, ← Matrix.fromBlocks_one,
      Matrix.fromBlocks_smul]
  have hU₁det : IsUnit U₁.det := (Matrix.isUnit_iff_isUnit_det U₁).mp ⟨⟨U₁, V₁,
    by rw [Matrix.mul_smul, hU₁sq, smul_smul, inv_mul_cancel₀ h2, one_smul],
    by rw [Matrix.smul_mul, hU₁sq, smul_smul, inv_mul_cancel₀ h2, one_smul]⟩, rfl⟩
  have hU₂det : IsUnit U₂.det := (Matrix.isUnit_iff_isUnit_det U₂).mp ⟨⟨U₂, V₂,
    by rw [Matrix.mul_smul, hU₂W₂, smul_smul, inv_mul_cancel₀ h2, one_smul],
    by rw [Matrix.smul_mul, hW₂U₂, smul_smul, inv_mul_cancel₀ h2, one_smul]⟩, rfl⟩
  have hM := (mem_skewCentrosymSubspace M.1).mp M.2
  let A : Matrix (Fin n) (Fin n) F :=
    Matrix.of fun i j ↦ M.1 (evenSumEquiv n (.inl i)) (evenSumEquiv n (.inl j))
  let S : Matrix (Fin n) (Fin n) F :=
    Matrix.of fun i j ↦ M.1 (evenSumEquiv n (.inl i)) (evenSumEquiv n (.inr j.rev))
  have hN_eq : N = Matrix.fromBlocks A S (-S) (-A) := by
    ext (i | i) (j | j)
    · rfl
    · simp [N, M', S]
    · obtain ⟨_, _, h3, _⟩ := evenBlock_rels hM i.rev j
      have h2r := (evenBlock_rels hM i j).2.1
      simp only [N, M', Matrix.submatrix_apply, evenSwapRev_inr, evenSwapRev_inl,
        Matrix.fromBlocks_apply₂₁, Matrix.neg_apply, S, Matrix.of_apply]; rw [h3, ← h2r]
    · obtain ⟨_, _, _, h4⟩ := evenBlock_rels hM i.rev j.rev
      simp only [N, M', Matrix.submatrix_apply, evenSwapRev_inr, Matrix.fromBlocks_apply₂₂,
        Matrix.neg_apply, A, Matrix.of_apply, Fin.rev_rev] at h4 ⊢; exact h4
  have hX_eq : X = A - S := by ext i j; dsimp [X]; rw [skewCentrosymEvenEquiv_apply]; rfl
  have hXT_eq : Xᵀ = -(A + S) := by
    ext i j; obtain ⟨hA, hS, _, _⟩ := evenBlock_rels hM i j
    rw [Matrix.transpose_apply]; dsimp [X]; rw [skewCentrosymEvenEquiv_apply]
    simp [A, S, hA, hS]; ring
  have hconj : U₁ * N * U₂ = Matrix.fromBlocks ((2 : F) • X) 0 0 (-(2 : F) • Xᵀ) := by
    rw [hN_eq]
    have hUN : U₁ * Matrix.fromBlocks A S (-S) (-A) =
        Matrix.fromBlocks (A - S) (S - A) (A + S) (S + A) := by
      dsimp [U₁]; rw [Matrix.fromBlocks_multiply]
      congr 1 <;> ext i j <;> simp <;> ring
    rw [hUN]; dsimp [U₂]; rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_one, Matrix.mul_neg]
    congr 1
    · rw [hX_eq]; ext i j; simp; ring
    · ext i j; simp
    · ext i j; simp; ring
    · rw [hXT_eq]; ext i j; simp; ring
  have hrank_M : M.1.rank = (U₁ * N * U₂).rank := by
    rw [Matrix.rank_mul_eq_left_of_isUnit_det U₂ _ hU₂det,
      Matrix.rank_mul_eq_right_of_isUnit_det U₁ _ hU₁det]
    dsimp [N, M']
    rw [Matrix.rank_submatrix (M.1.submatrix (evenSumEquiv n) (evenSumEquiv n))
      (evenSwapRev n) (evenSwapRev n),
      Matrix.rank_submatrix M.1 (evenSumEquiv n) (evenSumEquiv n)]
  rw [hrank_M, hconj, rank_fromBlocks_zero₁₂_zero₂₁,
    Matrix.rank_smul_of_mem_nonZeroDivisors X (mem_nonZeroDivisors_of_ne_zero h2),
    Matrix.rank_smul_of_mem_nonZeroDivisors Xᵀ
      (mem_nonZeroDivisors_of_ne_zero (neg_ne_zero.mpr h2)),
    Matrix.rank_transpose, two_mul]

/-- Corank identity for `2n × 2n` skew centrosymmetric matrices:
`corank M.1 = 2 * corank (skewCentrosymEvenEquiv n h2 M)`. -/
theorem skewCentrosymEven_corank_eq (n : ℕ) {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    (M : skewCentrosymSubspace (2 * n) F) :
    corank M.1 = 2 * corank (skewCentrosymEvenEquiv n h2 M) := by
  have hr := skewCentrosymEven_rank_eq n h2 M
  have hle : (skewCentrosymEvenEquiv n h2 M).rank ≤ n := Matrix.rank_le_height _
  rw [corank_def, corank_def, hr]; omega

private def oddSumEquiv (n : ℕ) : Fin n ⊕ (Fin 1 ⊕ Fin n) ≃ Fin (2 * n + 1) :=
  (((Equiv.refl (Fin n)).sumCongr finSumFinEquiv).trans finSumFinEquiv).trans (finCongr (by omega))

private def oddAntidiag {n : ℕ} : Fin n ⊕ (Fin 1 ⊕ Fin n) → Fin n ⊕ (Fin 1 ⊕ Fin n)
  | .inl i => .inr (.inr i.rev) | .inr (.inl k) => .inr (.inl k) | .inr (.inr i) => .inl i.rev

private lemma rev_oddSumEquiv (n : ℕ) (x : Fin n ⊕ (Fin 1 ⊕ Fin n)) :
    (oddSumEquiv n x).rev = oddSumEquiv n (oddAntidiag x) := by
  apply Fin.ext
  rcases x with i | k | i
  · simp [oddSumEquiv, oddAntidiag, Fin.val_rev, finSumFinEquiv]; omega
  · obtain rfl : k = 0 := Subsingleton.elim k 0
    simp [oddSumEquiv, oddAntidiag, Fin.val_rev, finSumFinEquiv]; omega
  · simp [oddSumEquiv, oddAntidiag, Fin.val_rev, finSumFinEquiv]; omega

private def oddSwapRev (n : ℕ) : Fin n ⊕ (Fin 1 ⊕ Fin n) ≃ Fin n ⊕ (Fin 1 ⊕ Fin n) where
  toFun | .inl i => .inl i | .inr (.inl k) => .inr (.inl k) | .inr (.inr i) => .inr (.inr i.rev)
  invFun | .inl i => .inl i | .inr (.inl k) => .inr (.inl k) | .inr (.inr i) => .inr (.inr i.rev)
  left_inv x := by rcases x with i | k | i <;> simp
  right_inv x := by rcases x with i | k | i <;> simp

@[simp] private lemma oddSwapRev_inl (n : ℕ) (i : Fin n) : oddSwapRev n (.inl i) = .inl i := rfl
@[simp] private lemma oddSwapRev_inr_inl (n : ℕ) (k : Fin 1) :
    oddSwapRev n (.inr (.inl k)) = .inr (.inl k) := rfl
@[simp] private lemma oddSwapRev_inr_inr (n : ℕ) (i : Fin n) :
    oddSwapRev n (.inr (.inr i)) = .inr (.inr i.rev) := rfl

private def oddBlockMat {n : ℕ} {F : Type*} [Neg F] [Zero F]
    (A B : Matrix (Fin n) (Fin n) F) (u : Matrix (Fin n) (Fin 1) F) :
    Matrix (Fin n ⊕ (Fin 1 ⊕ Fin n)) (Fin n ⊕ (Fin 1 ⊕ Fin n)) F
  | .inl i, .inl j => A i j | .inl i, .inr (.inl k) => u i k | .inl i, .inr (.inr j) => B i j
  | .inr (.inl k), .inl j => -u j k | .inr (.inl _), .inr (.inl _) => 0
  | .inr (.inl k), .inr (.inr j) => u j.rev k | .inr (.inr i), .inl j => -B j i
  | .inr (.inr i), .inr (.inl k) => -u i.rev k | .inr (.inr i), .inr (.inr j) => -A i.rev j.rev

private lemma isSkewCentrosymmetric_oddBlockMat {n : ℕ} {F : Type*} [Ring F]
    {A B : Matrix (Fin n) (Fin n) F} (u : Matrix (Fin n) (Fin 1) F)
    (hA : ∀ i j, A i j = -A j i) (hB : ∀ i j, B i j = B j.rev i.rev) :
    IsSkewCentrosymmetric ((oddBlockMat A B u).reindex (oddSumEquiv n) (oddSumEquiv n)) := by
  rw [isSkewCentrosymmetric_def]
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
  · obtain ⟨a, rfl⟩ := (oddSumEquiv n).surjective i
    obtain ⟨b, rfl⟩ := (oddSumEquiv n).surjective j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
    rcases a with i | k | i <;> rcases b with j | l | j
    · simp only [oddBlockMat]; exact hA i j
    · simp [oddBlockMat]
    · simp [oddBlockMat]
    · simp [oddBlockMat]
    · simp [oddBlockMat]
    · simp [oddBlockMat]
    · simp [oddBlockMat]
    · simp [oddBlockMat]
    · simp only [oddBlockMat, neg_neg]; rw [hA i.rev j.rev]; simp
  · obtain ⟨a, rfl⟩ := (oddSumEquiv n).surjective i
    obtain ⟨b, rfl⟩ := (oddSumEquiv n).surjective j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, rev_oddSumEquiv,
      Equiv.symm_apply_apply]
    rcases a with i | k | i <;> rcases b with j | l | j
    · simp only [oddBlockMat, oddAntidiag]; rw [hA i j]; simp
    · simp [oddBlockMat, oddAntidiag]
    · simp only [oddBlockMat, oddAntidiag]; exact hB i j
    · simp [oddBlockMat, oddAntidiag]
    · simp [oddBlockMat, oddAntidiag]
    · simp [oddBlockMat, oddAntidiag]
    · simp only [oddBlockMat, oddAntidiag]; exact congrArg Neg.neg (hB j i)
    · simp [oddBlockMat, oddAntidiag]
    · simp only [oddBlockMat, oddAntidiag]; rw [hA i.rev j.rev]; simp

private lemma oddBlock_rels {n : ℕ} {F : Type*} [Field F]
    {M : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) F} (hM : IsSkewCentrosymmetric M) :
    (∀ i j, M (oddSumEquiv n (.inl j)) (oddSumEquiv n (.inl i)) =
        -M (oddSumEquiv n (.inl i)) (oddSumEquiv n (.inl j))) ∧
      (∀ i j, M (oddSumEquiv n (.inl j)) (oddSumEquiv n (.inr (.inr i.rev))) =
        M (oddSumEquiv n (.inl i)) (oddSumEquiv n (.inr (.inr j.rev)))) ∧
      (∀ k j, M (oddSumEquiv n (.inr (.inl k))) (oddSumEquiv n (.inl j)) =
        -M (oddSumEquiv n (.inl j)) (oddSumEquiv n (.inr (.inl k)))) ∧
      (∀ k j, M (oddSumEquiv n (.inr (.inl k))) (oddSumEquiv n (.inr (.inr j))) =
        M (oddSumEquiv n (.inl j.rev)) (oddSumEquiv n (.inr (.inl k)))) ∧
      (∀ i j, M (oddSumEquiv n (.inr (.inr i))) (oddSumEquiv n (.inl j)) =
        -M (oddSumEquiv n (.inl j)) (oddSumEquiv n (.inr (.inr i)))) ∧
      (∀ i l, M (oddSumEquiv n (.inr (.inr i))) (oddSumEquiv n (.inr (.inl l))) =
        -M (oddSumEquiv n (.inl i.rev)) (oddSumEquiv n (.inr (.inl l)))) ∧
      (∀ i j, M (oddSumEquiv n (.inr (.inr i))) (oddSumEquiv n (.inr (.inr j))) =
        -M (oddSumEquiv n (.inl i.rev)) (oddSumEquiv n (.inl j.rev))) := by
  refine ⟨fun _ _ ↦ hM.1 _ _, fun i j ↦ ?_, fun _ _ ↦ hM.1 _ _, fun k j ↦ ?_,
    fun _ _ ↦ hM.1 _ _, fun i l ↦ ?_, fun i j ↦ ?_⟩
  · simpa [rev_oddSumEquiv, oddAntidiag] using
      hM.2 (oddSumEquiv n (.inl j)) (oddSumEquiv n (.inr (.inr i.rev)))
  · simpa [rev_oddSumEquiv, oddAntidiag] using
      hM.2 (oddSumEquiv n (.inr (.inl k))) (oddSumEquiv n (.inr (.inr j)))
  · have ha := hM.2 (oddSumEquiv n (.inr (.inr i))) (oddSumEquiv n (.inr (.inl l)))
    simp only [rev_oddSumEquiv, oddAntidiag] at ha; rw [ha, hM.1]
  · have ha := hM.2 (oddSumEquiv n (.inr (.inr i))) (oddSumEquiv n (.inr (.inr j)))
    simp only [rev_oddSumEquiv, oddAntidiag] at ha; rw [ha, hM.1]

/-- Explicit `F`-linear equivalence from `(2n + 1) × (2n + 1)` skew centrosymmetric matrices over a
field `F` with `(2 : F) ≠ 0` to `n × (n + 1)` matrices over `F`. -/
noncomputable def skewCentrosymOddEquiv (n : ℕ) {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) :
    skewCentrosymSubspace (2 * n + 1) F ≃ₗ[F] Matrix (Fin n) (Fin (n + 1)) F where
  toFun M :=
    let A : Matrix (Fin n) (Fin n) F :=
      Matrix.of fun i j ↦ M.1 (oddSumEquiv n (.inl i)) (oddSumEquiv n (.inl j))
    let S : Matrix (Fin n) (Fin n) F :=
      Matrix.of fun i j ↦ M.1 (oddSumEquiv n (.inl i)) (oddSumEquiv n (.inr (.inr j.rev)))
    let u : Matrix (Fin n) (Fin 1) F :=
      Matrix.of fun i k ↦ M.1 (oddSumEquiv n (.inl i)) (oddSumEquiv n (.inr (.inl k)))
    (Matrix.fromCols (A + S) u).submatrix id finSumFinEquiv.symm
  invFun W :=
    let W₀ : Matrix (Fin n) (Fin n ⊕ Fin 1) F := W.submatrix id finSumFinEquiv
    let T : Matrix (Fin n) (Fin n) F := W₀.submatrix id Sum.inl
    let u : Matrix (Fin n) (Fin 1) F := W₀.submatrix id Sum.inr
    let A : Matrix (Fin n) (Fin n) F := (2 : F)⁻¹ • (T - Tᵀ)
    let B : Matrix (Fin n) (Fin n) F := ((2 : F)⁻¹ • (T + Tᵀ)).submatrix id Fin.rev
    ⟨(oddBlockMat A B u).reindex (oddSumEquiv n) (oddSumEquiv n),
      (mem_skewCentrosymSubspace _).mpr (isSkewCentrosymmetric_oddBlockMat u
        (fun i j ↦ by simp [A]; ring) (fun i j ↦ by simp [B]; ring))⟩
  map_add' _ _ := by
    ext i j; obtain ⟨c, rfl⟩ := finSumFinEquiv.surjective j
    rcases c with j | k
    · simp [Matrix.add_apply]; ring
    · simp [Matrix.add_apply]
  map_smul' _ _ := by
    ext i j; obtain ⟨c, rfl⟩ := finSumFinEquiv.surjective j
    rcases c with j | k
    · simp [Matrix.smul_apply]; ring
    · simp [Matrix.smul_apply]
  left_inv M := by
    ext i j; obtain ⟨a, rfl⟩ := (oddSumEquiv n).surjective i
    obtain ⟨b, rfl⟩ := (oddSumEquiv n).surjective j
    have hM := (mem_skewCentrosymSubspace M.1).mp M.2
    obtain ⟨rA, rB, r3, r4, r5, r6, r7⟩ := oddBlock_rels hM
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
    rcases a with i | k | i <;> rcases b with j | l | j
    · simp only [oddBlockMat, Matrix.smul_apply, Matrix.sub_apply, Matrix.transpose_apply,
        Matrix.submatrix_apply, id_eq, Equiv.symm_apply_apply, Matrix.fromCols_apply_inl,
        Matrix.add_apply, Matrix.of_apply, smul_eq_mul]
      rw [rA i j, rB i j]; field_simp [h2]; ring
    · simp [oddBlockMat]
    · simp only [oddBlockMat, Matrix.submatrix_apply, id_eq, Matrix.smul_apply, Matrix.add_apply,
        Matrix.transpose_apply, Equiv.symm_apply_apply, Matrix.fromCols_apply_inl,
        Matrix.of_apply, Fin.rev_rev, smul_eq_mul]
      have hrb := rB i j.rev; simp only [Fin.rev_rev] at hrb
      rw [rA i j.rev, hrb]; field_simp [h2]; ring
    · simp [oddBlockMat, r3 k j]
    · obtain rfl : k = l := Subsingleton.elim k l
      simpa [oddBlockMat] using (diag_eq_zero_of_isSkewCentrosymmetric h2 hM _).symm
    · simp [oddBlockMat, r4 k j]
    · simp only [oddBlockMat, Matrix.submatrix_apply, id_eq, Matrix.smul_apply, Matrix.add_apply,
        Matrix.transpose_apply, Equiv.symm_apply_apply, Matrix.fromCols_apply_inl,
        Matrix.of_apply, Fin.rev_rev, smul_eq_mul]
      have hrb := rB i.rev j; simp only [Fin.rev_rev] at hrb
      rw [r5 i j, rA j i.rev, ← hrb]; field_simp [h2]; ring
    · simp [oddBlockMat, r6 i l]
    · simp only [oddBlockMat, Matrix.smul_apply, Matrix.sub_apply, Matrix.transpose_apply,
        Matrix.submatrix_apply, id_eq, Equiv.symm_apply_apply, Matrix.fromCols_apply_inl,
        Matrix.add_apply, Matrix.of_apply, smul_eq_mul, Fin.rev_rev]
      have hrb := rB i.rev j.rev; simp only [Fin.rev_rev] at hrb
      rw [r7 i j, rA i.rev j.rev, hrb]; field_simp [h2]; ring
  right_inv W := by
    ext i j; obtain ⟨c, rfl⟩ := finSumFinEquiv.surjective j
    rcases c with j | k
    · simp only [Matrix.submatrix_apply, id_eq, Matrix.fromCols_apply_inl, Matrix.add_apply,
        Matrix.of_apply, Matrix.reindex_apply, Equiv.symm_apply_apply, oddBlockMat,
        Matrix.smul_apply, Matrix.sub_apply, Matrix.transpose_apply, Fin.rev_rev, smul_eq_mul]
      field_simp [h2]; ring
    · simp [oddBlockMat]

private lemma skewCentrosymOddEquiv_apply (n : ℕ) {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    (M : skewCentrosymSubspace (2 * n + 1) F) (i : Fin n) (j : Fin (n + 1)) :
    skewCentrosymOddEquiv n h2 M i j =
      (Matrix.fromCols
        (Matrix.of fun r s ↦ M.1 (oddSumEquiv n (.inl r)) (oddSumEquiv n (.inl s)) +
          M.1 (oddSumEquiv n (.inl r)) (oddSumEquiv n (.inr (.inr s.rev))))
        (Matrix.of fun r k ↦
          M.1 (oddSumEquiv n (.inl r)) (oddSumEquiv n (.inr (.inl k))))).submatrix
        id finSumFinEquiv.symm i j := rfl

private def oddL3 (n : ℕ) (F : Type*) [Ring F] :
    Matrix (Fin n ⊕ (Fin 1 ⊕ Fin n)) (Fin n ⊕ (Fin 1 ⊕ Fin n)) F :=
  Matrix.of fun a b ↦ match a, b with
    | .inl i, .inl j => if i = j then 1 else 0
    | .inl i, .inr (.inr j) => if i = j then 1 else 0
    | .inr (.inl k), .inr (.inl l) => if k = l then 1 else 0
    | .inr (.inr i), .inl j => if i = j then 1 else 0
    | .inr (.inr i), .inr (.inr j) => if i = j then -1 else 0
    | _, _ => 0

private def oddR3 (n : ℕ) (F : Type*) [Ring F] :
    Matrix (Fin n ⊕ (Fin 1 ⊕ Fin n)) (Fin n ⊕ (Fin 1 ⊕ Fin n)) F :=
  Matrix.of fun a b ↦ match a, b with
    | .inl i, .inl j => if i = j then 1 else 0
    | .inl i, .inr (.inr j) => if i = j then 1 else 0
    | .inr (.inl k), .inr (.inl l) => if k = l then 1 else 0
    | .inr (.inr i), .inl j => if i = j then -1 else 0
    | .inr (.inr i), .inr (.inr j) => if i = j then 1 else 0
    | _, _ => 0

/-- The rank of a `(2n + 1) × (2n + 1)` skew centrosymmetric matrix over a field with `(2 : F) ≠ 0`
is twice the rank of its `n × (n + 1)` image under `skewCentrosymOddEquiv`. -/
theorem skewCentrosymOdd_rank_eq (n : ℕ) {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    (M : skewCentrosymSubspace (2 * n + 1) F) :
    M.1.rank = 2 * (skewCentrosymOddEquiv n h2 M).rank := by
  let W := skewCentrosymOddEquiv n h2 M
  let M' : Matrix (Fin n ⊕ (Fin 1 ⊕ Fin n)) (Fin n ⊕ (Fin 1 ⊕ Fin n)) F :=
    M.1.submatrix (oddSumEquiv n) (oddSumEquiv n)
  let N : Matrix (Fin n ⊕ (Fin 1 ⊕ Fin n)) (Fin n ⊕ (Fin 1 ⊕ Fin n)) F :=
    M'.submatrix (oddSwapRev n) (oddSwapRev n)
  let L₃ := oddL3 n F; let R₃ := oddR3 n F
  let L₃' : Matrix (Fin n ⊕ (Fin 1 ⊕ Fin n)) (Fin n ⊕ (Fin 1 ⊕ Fin n)) F :=
    Matrix.of fun a b ↦ match a, b with
      | .inl i, .inl j => if i = j then (2 : F)⁻¹ else 0
      | .inl i, .inr (.inr j) => if i = j then (2 : F)⁻¹ else 0
      | .inr (.inl k), .inr (.inl l) => if k = l then 1 else 0
      | .inr (.inr i), .inl j => if i = j then (2 : F)⁻¹ else 0
      | .inr (.inr i), .inr (.inr j) => if i = j then -(2 : F)⁻¹ else 0
      | _, _ => 0
  let R₃' : Matrix (Fin n ⊕ (Fin 1 ⊕ Fin n)) (Fin n ⊕ (Fin 1 ⊕ Fin n)) F :=
    Matrix.of fun a b ↦ match a, b with
      | .inl i, .inl j => if i = j then (2 : F)⁻¹ else 0
      | .inl i, .inr (.inr j) => if i = j then -(2 : F)⁻¹ else 0
      | .inr (.inl k), .inr (.inl l) => if k = l then 1 else 0
      | .inr (.inr i), .inl j => if i = j then (2 : F)⁻¹ else 0
      | .inr (.inr i), .inr (.inr j) => if i = j then (2 : F)⁻¹ else 0
      | _, _ => 0
  have hhalf : (2 : F)⁻¹ + (2 : F)⁻¹ = 1 := by field_simp [h2]; ring
  have hLL' : L₃ * L₃' = 1 := by
    ext (i | k | i) (j | l | j) <;>
      (try obtain rfl : k = 0 := Subsingleton.elim _ _) <;>
      (try obtain rfl : l = 0 := Subsingleton.elim _ _) <;>
      simp [L₃, oddL3, L₃', Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply] <;>
      split_ifs <;> simp [hhalf]
  have hL'L : L₃' * L₃ = 1 := by
    ext (i | k | i) (j | l | j) <;>
      (try obtain rfl : k = 0 := Subsingleton.elim _ _) <;>
      (try obtain rfl : l = 0 := Subsingleton.elim _ _) <;>
      simp [L₃, oddL3, L₃', Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply] <;>
      split_ifs <;> simp [hhalf]
  have hRR' : R₃ * R₃' = 1 := by
    ext (i | k | i) (j | l | j) <;>
      (try obtain rfl : k = 0 := Subsingleton.elim _ _) <;>
      (try obtain rfl : l = 0 := Subsingleton.elim _ _) <;>
      simp [R₃, oddR3, R₃', Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply] <;>
      split_ifs <;> simp [hhalf]
  have hR'R : R₃' * R₃ = 1 := by
    ext (i | k | i) (j | l | j) <;>
      (try obtain rfl : k = 0 := Subsingleton.elim _ _) <;>
      (try obtain rfl : l = 0 := Subsingleton.elim _ _) <;>
      simp [R₃, oddR3, R₃', Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply] <;>
      split_ifs <;> simp [hhalf]
  have hLdet : IsUnit L₃.det := (Matrix.isUnit_iff_isUnit_det L₃).mp ⟨⟨L₃, L₃', hLL', hL'L⟩, rfl⟩
  have hRdet : IsUnit R₃.det := (Matrix.isUnit_iff_isUnit_det R₃).mp ⟨⟨R₃, R₃', hRR', hR'R⟩, rfl⟩
  have hM := (mem_skewCentrosymSubspace M.1).mp M.2
  obtain ⟨rA, rB, r3, r4, r5, r6, r7⟩ := oddBlock_rels hM
  let A : Matrix (Fin n) (Fin n) F :=
    Matrix.of fun i j ↦ M.1 (oddSumEquiv n (.inl i)) (oddSumEquiv n (.inl j))
  let S : Matrix (Fin n) (Fin n) F :=
    Matrix.of fun i j ↦ M.1 (oddSumEquiv n (.inl i)) (oddSumEquiv n (.inr (.inr j.rev)))
  let u : Matrix (Fin n) (Fin 1) F :=
    Matrix.of fun i k ↦ M.1 (oddSumEquiv n (.inl i)) (oddSumEquiv n (.inr (.inl k)))
  let W₀ : Matrix (Fin n) (Fin n ⊕ Fin 1) F := Matrix.fromCols (A + S) u
  have hW_eq : W = W₀.submatrix id finSumFinEquiv.symm := by
    ext i j; dsimp [W]; rw [skewCentrosymOddEquiv_apply]
    obtain ⟨c, rfl⟩ := finSumFinEquiv.surjective j
    rcases c with j | k <;> simp [W₀, A, S, u]
  have hN_11 (i j : Fin n) : N (.inl i) (.inl j) = A i j := rfl
  have hN_12 (i : Fin n) (k : Fin 1) : N (.inl i) (.inr (.inl k)) = u i k := rfl
  have hN_13 (i j : Fin n) : N (.inl i) (.inr (.inr j)) = S i j := by simp [N, M', S]
  have hN_21 (k : Fin 1) (j : Fin n) : N (.inr (.inl k)) (.inl j) = -u j k := by simp [N, M', u, r3]
  have hN_22 (k l : Fin 1) : N (.inr (.inl k)) (.inr (.inl l)) = 0 := by
    obtain rfl : k = l := Subsingleton.elim k l
    simpa [N, M'] using diag_eq_zero_of_isSkewCentrosymmetric h2 hM _
  have hN_23 (k : Fin 1) (j : Fin n) : N (.inr (.inl k)) (.inr (.inr j)) = u j k := by
    simpa [N, M', u] using r4 k j.rev
  have hN_31 (i j : Fin n) : N (.inr (.inr i)) (.inl j) = -S i j := by
    simp only [N, M', Matrix.submatrix_apply, oddSwapRev_inr_inr, oddSwapRev_inl, S,
      Matrix.of_apply]; rw [r5 i.rev j, ← rB i j]
  have hN_32 (i : Fin n) (k : Fin 1) : N (.inr (.inr i)) (.inr (.inl k)) = -u i k := by
    simpa [N, M', u] using r6 i.rev k
  have hN_33 (i j : Fin n) : N (.inr (.inr i)) (.inr (.inr j)) = -A i j := by
    simpa [N, M', A] using r7 i.rev j.rev
  let Y : Matrix (Fin n ⊕ Fin 1) (Fin n) F := (-(2 : F) • W₀)ᵀ
  let Z : Matrix (Fin n) (Fin 1 ⊕ Fin n) F :=
    ((2 : F) • W₀).submatrix (Equiv.refl (Fin n)) (Equiv.sumComm (Fin 1) (Fin n))
  have hLN (a b : Fin n ⊕ (Fin 1 ⊕ Fin n)) :
      (L₃ * N) a b = match a with
        | .inl i => N (.inl i) b + N (.inr (.inr i)) b
        | .inr (.inl k) => N (.inr (.inl k)) b
        | .inr (.inr i) => N (.inl i) b - N (.inr (.inr i)) b := by
    rcases a with i | k | i
    · simp [L₃, oddL3, Matrix.mul_apply, Fintype.sum_sum_type]
    · obtain rfl : k = 0 := Subsingleton.elim k 0
      simp [L₃, oddL3, Matrix.mul_apply, Fintype.sum_sum_type]
    · simp [L₃, oddL3, Matrix.mul_apply, Fintype.sum_sum_type, sub_eq_add_neg]
  have hLNR (a b : Fin n ⊕ (Fin 1 ⊕ Fin n)) :
      (L₃ * N * R₃) a b = match b with
        | .inl j => (L₃ * N) a (.inl j) - (L₃ * N) a (.inr (.inr j))
        | .inr (.inl l) => (L₃ * N) a (.inr (.inl l))
        | .inr (.inr j) => (L₃ * N) a (.inl j) + (L₃ * N) a (.inr (.inr j)) := by
    rcases b with j | l | j
    · simp [R₃, oddR3, Matrix.mul_apply, Fintype.sum_sum_type, sub_eq_add_neg]
    · obtain rfl : l = 0 := Subsingleton.elim l 0
      simp [R₃, oddR3, Matrix.mul_apply, Fintype.sum_sum_type]
    · simp [R₃, oddR3, Matrix.mul_apply, Fintype.sum_sum_type]
  have hconj :
      (L₃ * N * R₃).submatrix (Equiv.sumAssoc (Fin n) (Fin 1) (Fin n))
        (Equiv.refl (Fin n ⊕ (Fin 1 ⊕ Fin n))) = Matrix.fromBlocks Y 0 0 Z := by
    ext ((i | k) | i) (j | l | j)
    · simp only [Equiv.coe_refl, Matrix.submatrix_apply, Equiv.sumAssoc_apply_inl_inl, id_eq,
        Matrix.fromBlocks_apply₁₁, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul, W₀,
        Matrix.fromCols_apply_inl, Matrix.add_apply, Y]
      rw [hLNR]; dsimp only; rw [hLN, hLN]; dsimp only; rw [hN_11, hN_31, hN_13, hN_33]
      dsimp only [A, S]; simp only [Matrix.of_apply]; rw [rA i j, rB i j]; ring
    · simp [hLNR, hLN, hN_12, hN_32]
    · simp [hLNR, hLN, hN_11, hN_31, hN_13, hN_33]
    · simp [Y, W₀, Matrix.smul_apply, smul_eq_mul, hLNR, hLN, hN_21, hN_23]; ring
    · simp [hLNR, hLN, hN_22]
    · simp [hLNR, hLN, hN_21, hN_23]
    · simp [hLNR, hLN, hN_11, hN_31, hN_13, hN_33]; ring
    · simp [Z, W₀, Matrix.smul_apply, smul_eq_mul, hLNR, hLN, hN_12, hN_32]; ring
    · simp [Z, W₀, Matrix.smul_apply, smul_eq_mul, hLNR, hLN, hN_11, hN_31, hN_13, hN_33]; ring
  have hrank_M : M.1.rank =
      ((L₃ * N * R₃).submatrix (Equiv.sumAssoc (Fin n) (Fin 1) (Fin n))
        (Equiv.refl (Fin n ⊕ (Fin 1 ⊕ Fin n)))).rank := by
    rw [Matrix.rank_submatrix _ (Equiv.sumAssoc (Fin n) (Fin 1) (Fin n)) (Equiv.refl _),
      Matrix.rank_mul_eq_left_of_isUnit_det R₃ _ hRdet,
      Matrix.rank_mul_eq_right_of_isUnit_det L₃ _ hLdet]
    dsimp [N, M']
    rw [Matrix.rank_submatrix (M.1.submatrix (oddSumEquiv n) (oddSumEquiv n))
      (oddSwapRev n) (oddSwapRev n), Matrix.rank_submatrix M.1 (oddSumEquiv n) (oddSumEquiv n)]
  have hW_rank : W.rank = W₀.rank := by
    rw [hW_eq]; exact Matrix.rank_submatrix W₀ (Equiv.refl (Fin n)) finSumFinEquiv.symm
  have hY_rank : Y.rank = W₀.rank := by
    dsimp [Y]
    rw [Matrix.rank_smul_of_mem_nonZeroDivisors W₀ᵀ
      (mem_nonZeroDivisors_of_ne_zero (neg_ne_zero.mpr h2)), Matrix.rank_transpose]
  have hZ_rank : Z.rank = W₀.rank := by
    rw [show Z = ((2 : F) • W₀).submatrix (Equiv.refl (Fin n)) (Equiv.sumComm (Fin 1) (Fin n))
      from rfl,
      Matrix.rank_submatrix ((2 : F) • W₀) (Equiv.refl (Fin n)) (Equiv.sumComm (Fin 1) (Fin n)),
      Matrix.rank_smul_of_mem_nonZeroDivisors W₀ (mem_nonZeroDivisors_of_ne_zero h2)]
  rw [hrank_M, hconj, rank_fromBlocks_zero₁₂_zero₂₁, hY_rank, hZ_rank, ← hW_rank, two_mul]

/-- Corank identity for `(2n + 1) × (2n + 1)` skew centrosymmetric matrices:
`corank M.1 = 2 * corank (skewCentrosymOddEquiv n h2 M) + 1`. -/
theorem skewCentrosymOdd_corank_eq (n : ℕ) {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    (M : skewCentrosymSubspace (2 * n + 1) F) :
    corank M.1 = 2 * corank (skewCentrosymOddEquiv n h2 M) + 1 := by
  have hr := skewCentrosymOdd_rank_eq n h2 M
  have hle : (skewCentrosymOddEquiv n h2 M).rank ≤ n := Matrix.rank_le_height _
  rw [corank_def, corank_def, hr]; omega

/-- Over a field `F` with `(2 : F) ≠ 0`, every skew centrosymmetric matrix has even rank. -/
theorem even_rank_of_isSkewCentrosymmetric {r : ℕ} {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    {M : Matrix (Fin r) (Fin r) F} (hM : IsSkewCentrosymmetric M) : Even M.rank := by
  rcases Nat.even_or_odd' r with ⟨n, rfl | rfl⟩
  · rw [skewCentrosymEven_rank_eq n h2 ⟨M, hM⟩]; exact even_two_mul _
  · rw [skewCentrosymOdd_rank_eq n h2 ⟨M, hM⟩]; exact even_two_mul _

/-- Finset of all `r × r` skew centrosymmetric matrices over a finite field `F`. -/
noncomputable def skewCentrosymFinset (r : ℕ) (F : Type*) [Field F] [Fintype F] :
    Finset (Matrix (Fin r) (Fin r) F) := by
  classical
  exact Finset.univ.filter (fun M : Matrix (Fin r) (Fin r) F ↦ IsSkewCentrosymmetric M)

/-- Membership in `skewCentrosymFinset r F`. -/
@[simp, grind =] theorem mem_skewCentrosymFinset {r : ℕ} {F : Type*} [Field F] [Fintype F]
    (M : Matrix (Fin r) (Fin r) F) : M ∈ skewCentrosymFinset r F ↔ IsSkewCentrosymmetric M := by
  classical
  simp [skewCentrosymFinset]

/-- `skewCentrosymFinset r F` is nonempty (it always contains `0`). -/
theorem skewCentrosymFinset_nonempty (r : ℕ) (F : Type*) [Field F] [Fintype F] :
    (skewCentrosymFinset r F).Nonempty :=
  ⟨0, (mem_skewCentrosymFinset 0).mpr isSkewCentrosymmetric_zero⟩

/-- Uniform probability that an `r × r` skew centrosymmetric matrix over `F` has corank `d`. -/
@[expose] noncomputable def skewCentrosymCorankProb (r d : ℕ) (F : Type*) [Field F] [Fintype F] :
    ℝ :=
  (((skewCentrosymFinset r F).filter (fun M ↦ corank M = d)).card : ℝ) /
    ((skewCentrosymFinset r F).card : ℝ)

/-- Definitional characterization of `skewCentrosymCorankProb`. -/
theorem skewCentrosymCorankProb_def (r d : ℕ) (F : Type*) [Field F] [Fintype F] :
    skewCentrosymCorankProb r d F =
      (((skewCentrosymFinset r F).filter (fun M ↦ corank M = d)).card : ℝ) /
        ((skewCentrosymFinset r F).card : ℝ) := rfl

/-- For odd `q = Fintype.card F`, `skewCentrosymFinset (2 * n) F` has cardinality `q ^ (n * n)`. -/
theorem card_skewCentrosymFinset_even (n : ℕ) (F : Type*) [Field F] [Fintype F]
    (hq : Odd (Fintype.card F)) :
    (skewCentrosymFinset (2 * n) F).card = Fintype.card F ^ (n * n) := by
  have h2 := two_ne_zero_of_odd_card hq
  have hbij : (skewCentrosymFinset (2 * n) F).card =
      (Finset.univ : Finset (Matrix (Fin n) (Fin n) F)).card := by
    refine Finset.card_bij
      (fun M hM ↦ skewCentrosymEvenEquiv n h2 ⟨M, (mem_skewCentrosymFinset M).mp hM⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ heq ↦ congrArg Subtype.val ((skewCentrosymEvenEquiv n h2).injective heq))
      (fun X _ ↦ ⟨((skewCentrosymEvenEquiv n h2).symm X).1,
        (mem_skewCentrosymFinset _).mpr ((mem_skewCentrosymSubspace _).mp
          ((skewCentrosymEvenEquiv n h2).symm X).2),
        LinearEquiv.apply_symm_apply _ X⟩)
  have hcard : Fintype.card (Matrix (Fin n) (Fin n) F) = Fintype.card (Fin n → Fin n → F) :=
    Fintype.card_congr (Equiv.refl _)
  rw [hbij, Finset.card_univ, hcard]
  simp only [Fintype.card_fun, Fintype.card_fin, ← pow_mul]

/-- For odd `q = Fintype.card F`, `skewCentrosymFinset (2 * n + 1) F` has cardinality
`q ^ (n * (n + 1))`. -/
theorem card_skewCentrosymFinset_odd (n : ℕ) (F : Type*) [Field F] [Fintype F]
    (hq : Odd (Fintype.card F)) :
    (skewCentrosymFinset (2 * n + 1) F).card = Fintype.card F ^ (n * (n + 1)) := by
  have h2 := two_ne_zero_of_odd_card hq
  have hbij : (skewCentrosymFinset (2 * n + 1) F).card =
      (Finset.univ : Finset (Matrix (Fin n) (Fin (n + 1)) F)).card := by
    refine Finset.card_bij
      (fun M hM ↦ skewCentrosymOddEquiv n h2 ⟨M, (mem_skewCentrosymFinset M).mp hM⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ heq ↦ congrArg Subtype.val ((skewCentrosymOddEquiv n h2).injective heq))
      (fun W _ ↦ ⟨((skewCentrosymOddEquiv n h2).symm W).1,
        (mem_skewCentrosymFinset _).mpr ((mem_skewCentrosymSubspace _).mp
          ((skewCentrosymOddEquiv n h2).symm W).2),
        LinearEquiv.apply_symm_apply _ W⟩)
  have hcard :
      Fintype.card (Matrix (Fin n) (Fin (n + 1)) F) = Fintype.card (Fin n → Fin (n + 1) → F) :=
    Fintype.card_congr (Equiv.refl _)
  rw [hbij, Finset.card_univ, hcard]
  simp only [Fintype.card_fun, Fintype.card_fin, ← pow_mul, mul_comm]

/-- For odd `q`, `skewCentrosymCorankProb (2 * n) (2 * k) F = corankProb n 0 k F`. -/
theorem prob_corank_skewCentrosym_even (n k : ℕ) (F : Type*) [Field F] [Fintype F]
    (hq : Odd (Fintype.card F)) :
    skewCentrosymCorankProb (2 * n) (2 * k) F = corankProb n 0 k F := by
  have h2 := two_ne_zero_of_odd_card hq
  have hnum : ((skewCentrosymFinset (2 * n) F).filter (fun M ↦ corank M = 2 * k)).card =
      (Finset.univ.filter (fun X : Matrix (Fin n) (Fin (n + 0)) F ↦ corank X = k)).card := by
    refine Finset.card_bij
      (fun M hM ↦ skewCentrosymEvenEquiv n h2 ⟨M, (mem_skewCentrosymFinset M).mp
        (Finset.mem_filter.mp hM).1⟩)
      (fun M hM ↦ ?_)
      (fun _ _ _ _ heq ↦ congrArg Subtype.val ((skewCentrosymEvenEquiv n h2).injective heq))
      (fun X hX ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hM ⊢
      have hc := skewCentrosymEven_corank_eq n h2 ⟨M, (mem_skewCentrosymFinset M).mp hM.1⟩
      have hMk : corank M = 2 * k := hM.2
      change corank M = 2 * corank ((skewCentrosymEvenEquiv n h2) ⟨M, _⟩) at hc; omega
    · refine ⟨((skewCentrosymEvenEquiv n h2).symm X).1, ?_, LinearEquiv.apply_symm_apply _ X⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hX
      rw [Finset.mem_filter, mem_skewCentrosymFinset]
      refine ⟨(mem_skewCentrosymSubspace _).mp ((skewCentrosymEvenEquiv n h2).symm X).2, ?_⟩
      have hc := skewCentrosymEven_corank_eq n h2 ((skewCentrosymEvenEquiv n h2).symm X)
      rw [LinearEquiv.apply_symm_apply, hX] at hc; exact hc
  rw [skewCentrosymCorankProb_def, corankProb_def, hnum, card_skewCentrosymFinset_even n F hq]
  simp [Nat.add_zero]

/-- For odd `q`, `skewCentrosymCorankProb (2 * n + 1) (2 * k + 1) F = corankProb n 1 k F`. -/
theorem prob_corank_skewCentrosym_odd (n k : ℕ) (F : Type*) [Field F] [Fintype F]
    (hq : Odd (Fintype.card F)) :
    skewCentrosymCorankProb (2 * n + 1) (2 * k + 1) F = corankProb n 1 k F := by
  have h2 := two_ne_zero_of_odd_card hq
  have hnum : ((skewCentrosymFinset (2 * n + 1) F).filter (fun M ↦ corank M = 2 * k + 1)).card =
      (Finset.univ.filter (fun W : Matrix (Fin n) (Fin (n + 1)) F ↦ corank W = k)).card := by
    refine Finset.card_bij
      (fun M hM ↦ skewCentrosymOddEquiv n h2 ⟨M, (mem_skewCentrosymFinset M).mp
        (Finset.mem_filter.mp hM).1⟩)
      (fun M hM ↦ ?_)
      (fun _ _ _ _ heq ↦ congrArg Subtype.val ((skewCentrosymOddEquiv n h2).injective heq))
      (fun W hW ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hM ⊢
      have hc := skewCentrosymOdd_corank_eq n h2 ⟨M, (mem_skewCentrosymFinset M).mp hM.1⟩
      have hMk : corank M = 2 * k + 1 := hM.2
      change corank M = 2 * corank ((skewCentrosymOddEquiv n h2) ⟨M, _⟩) + 1 at hc; omega
    · refine ⟨((skewCentrosymOddEquiv n h2).symm W).1, ?_, LinearEquiv.apply_symm_apply _ W⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hW
      rw [Finset.mem_filter, mem_skewCentrosymFinset]
      refine ⟨(mem_skewCentrosymSubspace _).mp ((skewCentrosymOddEquiv n h2).symm W).2, ?_⟩
      have hc := skewCentrosymOdd_corank_eq n h2 ((skewCentrosymOddEquiv n h2).symm W)
      rw [LinearEquiv.apply_symm_apply, hW] at hc; exact hc
  rw [skewCentrosymCorankProb_def, corankProb_def, hnum, card_skewCentrosymFinset_odd n F hq]
  simp

/-- For odd `q`, odd coranks have probability `0` among `2n × 2n` skew centrosymmetric matrices. -/
theorem prob_corank_skewCentrosym_even_of_odd (n k : ℕ) (F : Type*) [Field F] [Fintype F]
    (hq : Odd (Fintype.card F)) : skewCentrosymCorankProb (2 * n) (2 * k + 1) F = 0 := by
  have h2 := two_ne_zero_of_odd_card hq; rw [skewCentrosymCorankProb_def]
  have hfilt : (skewCentrosymFinset (2 * n) F).filter (fun M ↦ corank M = 2 * k + 1) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro M hM; rw [Finset.mem_filter, mem_skewCentrosymFinset] at hM
    have hle : M.rank ≤ 2 * n := M.rank_le_height
    obtain ⟨t, ht⟩ := even_rank_of_isSkewCentrosymmetric h2 hM.1; rw [corank_def] at hM; omega
  simp [hfilt]

/-- For odd `q`, even coranks have probability `0` among `(2n + 1) × (2n + 1)` skew centrosymmetric
matrices. -/
theorem prob_corank_skewCentrosym_odd_of_even (n k : ℕ) (F : Type*) [Field F] [Fintype F]
    (hq : Odd (Fintype.card F)) : skewCentrosymCorankProb (2 * n + 1) (2 * k) F = 0 := by
  have h2 := two_ne_zero_of_odd_card hq; rw [skewCentrosymCorankProb_def]
  have hfilt : (skewCentrosymFinset (2 * n + 1) F).filter (fun M ↦ corank M = 2 * k) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro M hM; rw [Finset.mem_filter, mem_skewCentrosymFinset] at hM
    have hle : M.rank ≤ 2 * n + 1 := M.rank_le_height
    obtain ⟨t, ht⟩ := even_rank_of_isSkewCentrosymmetric h2 hM.1; rw [corank_def] at hM; omega
  simp [hfilt]

end SkewCentrosymmetric

/-! ### Section 4: Concrete Witnesses over `ZMod 3` -/

section Witnesses

/-- Over `ZMod 3`, the probability that a `2 × 2` skew centrosymmetric matrix has corank `0`
equals `2 / 3`. -/
theorem skewCentrosymCorankProb_two_zmod_three :
    skewCentrosymCorankProb 2 0 (ZMod 3) = 2 / 3 := by
  have hodd : Odd (Fintype.card (ZMod 3)) := by rw [ZMod.card]; decide
  have h := prob_corank_skewCentrosym_even 1 0 (ZMod 3) hodd
  rw [corankProb_eq_etaFin 1 0 0 (ZMod 3) (Nat.zero_le 1), ZMod.card] at h
  norm_num [ffEtaFin_def, Finset.prod_range_succ] at h; exact h

/-- Over `ZMod 3`, the probability that a `3 × 3` skew centrosymmetric matrix has corank `1`
equals `8 / 9`. -/
theorem skewCentrosymCorankProb_three_zmod_three :
    skewCentrosymCorankProb 3 1 (ZMod 3) = 8 / 9 := by
  have hodd : Odd (Fintype.card (ZMod 3)) := by rw [ZMod.card]; decide
  have h := prob_corank_skewCentrosym_odd 1 0 (ZMod 3) hodd
  rw [corankProb_eq_etaFin 1 1 0 (ZMod 3) (Nat.zero_le 1), ZMod.card] at h
  norm_num [ffEtaFin_def, Finset.prod_range_succ] at h; exact h

end Witnesses

end Papers.arxiv_2308_02232
