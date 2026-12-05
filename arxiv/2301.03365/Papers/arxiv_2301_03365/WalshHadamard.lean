module

/- Source paper attribution (adapted work): K. Mahesh Krishna (2023), "Localized Bounded Below
Approximate Schauder Frames are Finite Unions of Approximate Riesz Sequences", arXiv:2301.03365
(https://arxiv.org/abs/2301.03365v1). Copyright © 2023 K. Mahesh Krishna. Licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/, legal code at
https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (CC BY 4.0
Section 5). These Lean 4 formalizations and documentation are an AI-generated adaptation of the
original work, with no endorsement by the original author. -/

public import PaperLib.Analysis.SchauderFrame.Approximate

import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Blockwise Walsh–Hadamard Riesz Basis Counterexample

Constructs the explicit `(1 / 4, 9 / 4)`-Riesz basis `whBasis 𝕜` on `lp (fun _ : ℕ ↦ 𝕜) 2`
(`𝕜` with `[RCLike 𝕜]`) by perturbing the canonical orthonormal basis by `1 / 2` times a blockwise
`4^m × 4^m` Walsh–Hadamard involution on `[4^m, 2 * 4^m)` (`m ≥ 1`), and proves that its
Riesz-represented pair violates finite diagonal dominance (`whBasis_offDiag_pigeonhole_gt`,
`whBasis_not_isFiniteUnionOfDiagDominantPairs`). Proved strictly under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2301_03365

open Filter Set Topology NormedSpace InnerProductSpace
open scoped ENNReal NNReal InnerProductSpace lp

/-! ### 1. Binary Inner Product and Walsh–Hadamard Entries -/

/-- `k`-bit binary inner product `∑_{j < k} r_j t_j` of two natural numbers `r` and `t`. -/
def bitDot : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | k + 1, r, t => (r % 2) * (t % 2) + bitDot k (r / 2) (t / 2)

@[simp]
lemma bitDot_zero (r t : ℕ) : bitDot 0 r t = 0 := by rfl

lemma bitDot_succ (k r t : ℕ) :
    bitDot (k + 1) r t = (r % 2) * (t % 2) + bitDot k (r / 2) (t / 2) := by rfl

/-- Symmetry of the `k`-bit binary inner product `bitDot`. -/
lemma bitDot_comm (k r t : ℕ) : bitDot k r t = bitDot k t r := by
  induction k generalizing r t with
  | zero => rfl
  | succ k ih => simp [bitDot, Nat.mul_comm, ih]

/-- Entry `(-1) ^ bitDot k r t` of the unnormalized `2^k × 2^k` Walsh–Hadamard matrix. -/
def walshEntry (k r t : ℕ) : ℝ := (-1 : ℝ) ^ bitDot k r t

lemma walshEntry_def (k r t : ℕ) : walshEntry k r t = (-1 : ℝ) ^ bitDot k r t := by rfl

/-- Symmetry of `walshEntry`: `walshEntry k r t = walshEntry k t r`. -/
lemma walshEntry_comm (k r t : ℕ) : walshEntry k r t = walshEntry k t r := by
  simp [walshEntry, bitDot_comm]

/-- Every Walsh–Hadamard entry has unit absolute value `|walshEntry k r t| = 1`. -/
@[simp]
lemma abs_walshEntry (k r t : ℕ) : |walshEntry k r t| = 1 := by
  simp [walshEntry]

private lemma sum_range_two_mul {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ∑ t ∈ Finset.range (2 * n), f t = ∑ q ∈ Finset.range n, (f (2 * q) + f (2 * q + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, Finset.sum_range_succ]; abel

private lemma sum_walshEntry_mul :
    ∀ (k r₁ r₂ : ℕ), r₁ < 2 ^ k → r₂ < 2 ^ k →
      ∑ t ∈ Finset.range (2 ^ k), walshEntry k r₁ t * walshEntry k r₂ t =
        if r₁ = r₂ then (2 ^ k : ℝ) else 0 := by
  intro k
  induction k with
  | zero =>
    intro r₁ r₂ hr₁ hr₂
    obtain rfl : r₁ = 0 := by omega
    obtain rfl : r₂ = 0 := by omega
    simp [walshEntry, bitDot]
  | succ k ih =>
    intro r₁ r₂ hr₁ hr₂
    rw [pow_succ', sum_range_two_mul]
    have hcomb : (∑ q ∈ Finset.range (2 ^ k),
          (walshEntry (k + 1) r₁ (2 * q) * walshEntry (k + 1) r₂ (2 * q) +
            walshEntry (k + 1) r₁ (2 * q + 1) * walshEntry (k + 1) r₂ (2 * q + 1))) =
        (1 + (-1 : ℝ) ^ (r₁ % 2 + r₂ % 2)) *
          ∑ q ∈ Finset.range (2 ^ k), walshEntry k (r₁ / 2) q * walshEntry k (r₂ / 2) q := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      simp only [walshEntry, bitDot, show (2 * q) % 2 = 0 by omega, show (2 * q) / 2 = q by omega,
        show (2 * q + 1) % 2 = 1 by omega, show (2 * q + 1) / 2 = q by omega,
        mul_zero, zero_add, mul_one, pow_add]; ring
    rw [hcomb, ih (r₁ / 2) (r₂ / 2) (by omega) (by omega)]
    by_cases hmod : r₁ % 2 = r₂ % 2
    · have hp : (-1 : ℝ) ^ (r₁ % 2 + r₂ % 2) = 1 := by
        rcases Nat.mod_two_eq_zero_or_one r₁ with h1 | h1 <;> simp [h1, ← hmod]
      have hd : r₁ / 2 = r₂ / 2 ↔ r₁ = r₂ := ⟨fun _ ↦ by omega, fun he ↦ by rw [he]⟩
      simp only [hp, hd]; split_ifs <;> ring
    · have hp : (-1 : ℝ) ^ (r₁ % 2 + r₂ % 2) = -1 := by
        rcases Nat.mod_two_eq_zero_or_one r₁ with h1 | h1 <;>
          rcases Nat.mod_two_eq_zero_or_one r₂ with h2 | h2 <;> simp_all
      simp [hp, show r₁ ≠ r₂ from fun he ↦ hmod (by rw [he])]

private lemma sum_walshEntry_four {m r₁ r₂ : ℕ} (hr₁ : r₁ < 4 ^ m) (hr₂ : r₂ < 4 ^ m) :
    ∑ t ∈ Finset.range (4 ^ m), walshEntry (2 * m) r₁ t * walshEntry (2 * m) r₂ t =
      if r₁ = r₂ then (4 ^ m : ℝ) else 0 := by
  have h4 : (4 ^ m : ℕ) = 2 ^ (2 * m) := by rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
  have h4R : (2 : ℝ) ^ (2 * m) = (4 ^ m : ℝ) := by norm_cast; exact h4.symm
  rw [h4, sum_walshEntry_mul (2 * m) r₁ r₂ (h4 ▸ hr₁) (h4 ▸ hr₂), h4R]

/-! ### 2. Blockwise Walsh–Hadamard Operator on `ℓ²(ℕ, 𝕜)` -/

private lemma log_four_eq_of_mem_block {m r : ℕ} (hr : r < 4 ^ m) :
    Nat.log 4 (4 ^ m + r) = m :=
  (Nat.log_eq_iff (Or.inr (by norm_num))).mpr ⟨by omega, by rw [pow_succ']; omega⟩

private lemma block_disjoint {m₁ m₂ : ℕ} (h : m₁ ≠ m₂) :
    Disjoint (Finset.Ico (4 ^ m₁) (2 * 4 ^ m₁)) (Finset.Ico (4 ^ m₂) (2 * 4 ^ m₂)) := by
  wlog hlt : m₁ < m₂ generalizing m₁ m₂
  · exact (this h.symm (by omega)).symm
  rw [Finset.disjoint_left]; intro n h1 h2
  rcases Finset.mem_Ico.mp h1 with ⟨_, hb1⟩; rcases Finset.mem_Ico.mp h2 with ⟨ha2, _⟩
  have h1' : 2 * 4 ^ m₁ ≤ 4 ^ (m₁ + 1) := by rw [pow_succ']; omega
  have h2' : 4 ^ (m₁ + 1) ≤ 4 ^ m₂ := Nat.pow_le_pow_right (by norm_num) hlt
  omega

private lemma two_zpow_sq_mul_four_pow (m : ℕ) :
    ((2 : ℝ) ^ (-(m : ℤ))) ^ 2 * (4 ^ m : ℝ) = 1 := by
  rw [zpow_neg, zpow_natCast, inv_pow, ← pow_mul, mul_comm m 2,
    show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]; field_simp

private lemma four_pow_mul_two_zpow (m : ℕ) :
    (4 : ℝ) ^ m * (2 : ℝ) ^ (-(m : ℤ)) = (2 : ℝ) ^ m := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, zpow_neg, zpow_natCast,
    show 2 * m = m + m by ring, pow_add]; field_simp

private lemma two_zpow_le_half {m : ℕ} (hm : 1 ≤ m) : (2 : ℝ) ^ (-(m : ℤ)) ≤ 1 / 2 := by
  rw [zpow_neg, zpow_natCast, one_div]
  exact inv_anti₀ zero_lt_two (by simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hm)

private def whFun (𝕜 : Type*) [RCLike 𝕜] (x : ℕ → 𝕜) (n : ℕ) : 𝕜 :=
  let m := Nat.log 4 n
  if 1 ≤ m ∧ n < 2 * 4 ^ m then
    ((2 : ℝ) ^ (-(m : ℤ)) : 𝕜) *
      ∑ t ∈ Finset.range (4 ^ m), (walshEntry (2 * m) (n - 4 ^ m) t : 𝕜) * x (4 ^ m + t)
  else 0

private lemma whFun_add (𝕜 : Type*) [RCLike 𝕜] (x y : ℕ → 𝕜) (n : ℕ) :
    whFun 𝕜 (x + y) n = whFun 𝕜 x n + whFun 𝕜 y n := by
  dsimp only [whFun]; split_ifs
  · simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  · simp

private lemma whFun_smul (𝕜 : Type*) [RCLike 𝕜] (c : 𝕜) (x : ℕ → 𝕜) (n : ℕ) :
    whFun 𝕜 (c • x) n = c * whFun 𝕜 x n := by
  dsimp only [whFun]; split_ifs
  · simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · simp

private lemma whFun_block_apply (𝕜 : Type*) [RCLike 𝕜] (x : ℕ → 𝕜) {m r : ℕ}
    (hm : 1 ≤ m) (hr : r < 4 ^ m) :
    whFun 𝕜 x (4 ^ m + r) = ((2 : ℝ) ^ (-(m : ℤ)) : 𝕜) *
      ∑ t ∈ Finset.range (4 ^ m), (walshEntry (2 * m) r t : 𝕜) * x (4 ^ m + t) := by
  dsimp only [whFun]; rw [log_four_eq_of_mem_block hr]
  split_ifs with hc
  · simp only [Nat.add_sub_cancel_left]
  · exact absurd ⟨hm, by omega⟩ hc

private lemma whFun_sum_sq_block (𝕜 : Type*) [RCLike 𝕜] (x : ℕ → 𝕜) {m : ℕ} (hm : 1 ≤ m) :
    ∑ n ∈ Finset.Ico (4 ^ m) (2 * 4 ^ m), ‖whFun 𝕜 x n‖ ^ 2 =
      ∑ n ∈ Finset.Ico (4 ^ m) (2 * 4 ^ m), ‖x n‖ ^ 2 := by
  let M := 4 ^ m
  let R := Finset.range M
  let y : ℕ → 𝕜 := fun t ↦ x (M + t)
  have hshift (f : ℕ → ℝ) : ∑ n ∈ Finset.Ico M (2 * M), f n = ∑ r ∈ R, f (M + r) := by
    rw [Finset.sum_Ico_eq_sum_range, show 2 * M - M = M by omega]
  rw [hshift, hshift]
  have h1 : ∑ r ∈ R, ‖whFun 𝕜 x (M + r)‖ ^ 2 = ((2 : ℝ) ^ (-(m : ℤ))) ^ 2 *
      ∑ r ∈ R, ‖∑ t ∈ R, (walshEntry (2 * m) r t : 𝕜) * y t‖ ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [whFun_block_apply 𝕜 x hm (Finset.mem_range.mp hr), norm_mul, mul_pow, norm_zpow,
      RCLike.norm_ofReal, abs_of_pos zero_lt_two]
  have hparseval : (∑ r ∈ R, ‖∑ t ∈ R, (walshEntry (2 * m) r t : 𝕜) * y t‖ ^ 2) =
      (M : ℝ) * ∑ t ∈ R, ‖y t‖ ^ 2 := by
    have hsq (r : ℕ) : ‖∑ t ∈ R, (walshEntry (2 * m) r t : 𝕜) * y t‖ ^ 2 = RCLike.re
        (∑ t₁ ∈ R, ∑ t₂ ∈ R, (walshEntry (2 * m) r t₁ * walshEntry (2 * m) r t₂ : ℝ) •
          (starRingEnd 𝕜 (y t₁) * y t₂)) := by
      have hre (z : 𝕜) : ‖z‖ ^ 2 = RCLike.re (starRingEnd 𝕜 z * z) := by
        rw [RCLike.conj_mul]; norm_cast
      rw [hre, map_sum, Finset.sum_mul]
      refine congrArg RCLike.re (Finset.sum_congr rfl fun t₁ _ ↦ ?_)
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t₂ _ ↦ ?_
      simp only [map_mul, RCLike.conj_ofReal, Algebra.smul_def, RCLike.algebraMap_eq_ofReal]; ring
    simp_rw [hsq, ← map_sum]; rw [Finset.sum_comm]
    have hswap : (∑ t₁ ∈ R, ∑ r ∈ R, ∑ t₂ ∈ R,
          (walshEntry (2 * m) r t₁ * walshEntry (2 * m) r t₂ : ℝ) •
            (starRingEnd 𝕜 (y t₁) * y t₂)) =
        ∑ t ∈ R, (((M : ℝ) * ‖y t‖ ^ 2 : ℝ) : 𝕜) := by
      refine Finset.sum_congr rfl fun t₁ ht₁ ↦ ?_
      rw [Finset.sum_comm]
      have hsub : ∀ t₂ ∈ R, (∑ r ∈ R, (walshEntry (2 * m) r t₁ * walshEntry (2 * m) r t₂ : ℝ) •
            (starRingEnd 𝕜 (y t₁) * y t₂)) =
          if t₂ = t₁ then (((M : ℝ) * ‖y t₁‖ ^ 2 : ℝ) : 𝕜) else 0 := fun t₂ ht₂ ↦ by
        rw [← Finset.sum_smul, show (∑ r ∈ R, walshEntry (2 * m) r t₁ * walshEntry (2 * m) r t₂) =
            ∑ r ∈ R, walshEntry (2 * m) t₁ r * walshEntry (2 * m) t₂ r from
          Finset.sum_congr rfl fun r _ ↦ by rw [walshEntry_comm _ r t₁, walshEntry_comm _ r t₂],
          sum_walshEntry_four (Finset.mem_range.mp ht₁) (Finset.mem_range.mp ht₂)]
        by_cases he : t₁ = t₂
        · subst he; simp only [↓reduceIte, RCLike.conj_mul, Algebra.smul_def,
            RCLike.algebraMap_eq_ofReal]; push_cast [M]; rfl
        · simp [he, Ne.symm he]
      rw [Finset.sum_congr rfl hsub, Finset.sum_ite_eq', ite_eq_left_iff.mpr fun h ↦ absurd ht₁ h]
    rw [hswap, map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ RCLike.ofReal_re _
  rw [h1, hparseval, ← mul_assoc]
  simpa [M] using congrArg (· * ∑ t ∈ R, ‖y t‖ ^ 2) (two_zpow_sq_mul_four_pow m)

private lemma whFun_sum_range_le (𝕜 : Type*) [RCLike 𝕜] (x : lp (fun _ : ℕ ↦ 𝕜) 2) (N : ℕ) :
    ∑ n ∈ Finset.range N, ‖whFun 𝕜 x n‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  let S : Finset ℕ := (Finset.Ico 1 (N + 1)).biUnion fun m ↦ Finset.Ico (4 ^ m) (2 * 4 ^ m)
  let R : Finset ℕ := (Finset.range N).filter fun n ↦ 1 ≤ Nat.log 4 n ∧ n < 2 * 4 ^ Nat.log 4 n
  have hrange_eq : ∑ n ∈ Finset.range N, ‖whFun 𝕜 x n‖ ^ 2 = ∑ n ∈ R, ‖whFun 𝕜 x n‖ ^ 2 := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun n _ ↦ ?_
    by_cases hc : 1 ≤ Nat.log 4 n ∧ n < 2 * 4 ^ Nat.log 4 n <;> simp [whFun, hc]
  have hsub : R ⊆ S := fun n hn ↦ by
    rcases Finset.mem_filter.mp hn with ⟨hn_r, hcond⟩
    have := Finset.mem_range.mp hn_r; have := Nat.log_le_self 4 n
    exact Finset.mem_biUnion.mpr ⟨Nat.log 4 n, Finset.mem_Ico.mpr ⟨hcond.1, by omega⟩,
      Finset.mem_Ico.mpr ⟨Nat.pow_log_le_self 4 (by intro hz; subst hz; simp at hcond), hcond.2⟩⟩
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  have hsum_x : Summable (fun n : ℕ ↦ ‖x n‖ ^ 2) := by
    simpa [h2, Real.rpow_two] using (lp.memℓp x).summable (by rw [h2]; positivity)
  have htsum_x : (∑' n : ℕ, ‖x n‖ ^ 2) = ‖x‖ ^ 2 := by
    have hn := lp.norm_rpow_eq_tsum (p := 2) (by rw [h2]; positivity) x
    rw [h2] at hn; simpa [Real.rpow_two] using hn.symm
  calc ∑ n ∈ Finset.range N, ‖whFun 𝕜 x n‖ ^ 2 = ∑ n ∈ R, ‖whFun 𝕜 x n‖ ^ 2 := hrange_eq
    _ ≤ ∑ n ∈ S, ‖whFun 𝕜 x n‖ ^ 2 := Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
        sq_nonneg _
    _ = ∑ m ∈ Finset.Ico 1 (N + 1), ∑ n ∈ Finset.Ico (4 ^ m) (2 * 4 ^ m), ‖whFun 𝕜 x n‖ ^ 2 :=
        Finset.sum_biUnion fun _ _ _ _ h ↦ block_disjoint h
    _ = ∑ m ∈ Finset.Ico 1 (N + 1), ∑ n ∈ Finset.Ico (4 ^ m) (2 * 4 ^ m), ‖x n‖ ^ 2 :=
        Finset.sum_congr rfl fun _ hm ↦ whFun_sum_sq_block 𝕜 x (Finset.mem_Ico.mp hm).1
    _ = ∑ n ∈ S, ‖x n‖ ^ 2 := (Finset.sum_biUnion fun _ _ _ _ h ↦ block_disjoint h).symm
    _ ≤ ‖x‖ ^ 2 := (hsum_x.sum_le_tsum S fun _ _ ↦ sq_nonneg _).trans_eq htsum_x

private lemma whFun_memℓp (𝕜 : Type*) [RCLike 𝕜] (x : lp (fun _ : ℕ ↦ 𝕜) 2) :
    Memℓp (whFun 𝕜 x) 2 := memℓp_gen <| by
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  simpa [h2, Real.rpow_two] using
    summable_of_sum_range_le (fun _ ↦ sq_nonneg _) (whFun_sum_range_le 𝕜 x)

private noncomputable def whOp (𝕜 : Type*) [RCLike 𝕜] :
    lp (fun _ : ℕ ↦ 𝕜) 2 →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 2 :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨whFun 𝕜 x, whFun_memℓp 𝕜 x⟩
      map_add' := fun x y ↦ by ext n; exact whFun_add 𝕜 x y n
      map_smul' := fun c x ↦ by ext n; exact whFun_smul 𝕜 c x n } 1 fun x ↦ by
    rw [one_mul]; refine lp.norm_le_of_tsum_le (by norm_num) (norm_nonneg x) ?_
    have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
    rw [h2]; simp_rw [Real.rpow_two]
    exact (summable_of_sum_range_le (fun _ ↦ sq_nonneg _)
      (whFun_sum_range_le 𝕜 x)).tsum_le_of_sum_range_le (whFun_sum_range_le 𝕜 x)

private lemma norm_half_whOp_le (𝕜 : Type*) [RCLike 𝕜] (x : lp (fun _ : ℕ ↦ 𝕜) 2) :
    ‖(1 / 2 : 𝕜) • whOp 𝕜 x‖ ≤ (1 / 2 : ℝ) * ‖x‖ := by
  have h12 : ‖(1 / 2 : 𝕜)‖ = (1 / 2 : ℝ) := by
    rw [show (1 / 2 : 𝕜) = ((1 / 2 : ℝ) : 𝕜) by push_cast; ring,
      RCLike.norm_ofReal, abs_of_pos (by norm_num)]
  rw [norm_smul, h12]
  have hop := (whOp 𝕜).le_opNorm x
  have hle : ‖whOp 𝕜‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  nlinarith [norm_nonneg x]

private lemma lp_coe_finset_sum {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} (s : Finset ι)
    (g : ι → lp (fun _ : ℕ ↦ 𝕜) 2) (n : ℕ) :
    ((∑ i ∈ s, g i : lp (fun _ : ℕ ↦ 𝕜) 2) : ℕ → 𝕜) n = ∑ i ∈ s, (g i : ℕ → 𝕜) n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, lp.coeFn_add, Pi.add_apply, ih, Finset.sum_insert ha]

private lemma whOp_single_block (𝕜 : Type*) [RCLike 𝕜] {m r : ℕ} (hm : 1 ≤ m) (hr : r < 4 ^ m) :
    whOp 𝕜 (lp.single (2 : ℝ≥0∞) (4 ^ m + r) (1 : 𝕜)) =
      ∑ t ∈ Finset.range (4 ^ m),
        (((2 : ℝ) ^ (-(m : ℤ)) * walshEntry (2 * m) r t : ℝ) : 𝕜) •
          lp.single (2 : ℝ≥0∞) (4 ^ m + t) (1 : 𝕜) := by
  ext n; change whFun 𝕜 (lp.single (2 : ℝ≥0∞) (4 ^ m + r) (1 : 𝕜)) n = _; rw [lp_coe_finset_sum]
  by_cases hn : 4 ^ m ≤ n ∧ n < 2 * 4 ^ m
  · have ha : n - 4 ^ m < 4 ^ m := by omega
    rw [← Nat.add_sub_cancel' hn.1, whFun_block_apply 𝕜 _ hm ha]
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.single_apply, Pi.single_apply]
    rw [Finset.sum_eq_single r (fun _ _ htr ↦ by simp [htr])
        fun h ↦ absurd (Finset.mem_range.mpr hr) h,
      Finset.sum_eq_single (n - 4 ^ m) (fun _ _ hta ↦ by simp [hta.symm])
        fun h ↦ absurd (Finset.mem_range.mpr ha) h]
    simp only [↓reduceIte, mul_one, walshEntry_comm (2 * m) (n - 4 ^ m) r]; push_cast; ring
  · rw [Finset.sum_eq_zero fun t ht ↦ by
      have hne : n ≠ 4 ^ m + t := fun heq ↦ hn (by have := Finset.mem_range.mp ht; rw [heq]; omega)
      simp [lp.single_apply, hne]]
    dsimp only [whFun]
    split_ifs with hcond
    · rw [Finset.sum_eq_zero fun t ht ↦ ?_, mul_zero]
      have hne : 4 ^ Nat.log 4 n + t ≠ 4 ^ m + r := fun heq ↦ by
        have hlog : Nat.log 4 n = m := by
          rw [← log_four_eq_of_mem_block (Finset.mem_range.mp ht), heq, log_four_eq_of_mem_block hr]
        have hn0 : n ≠ 0 := by intro hz; subst hz; simp at hcond
        exact hn ⟨hlog ▸ Nat.pow_log_le_self 4 hn0, hlog ▸ hcond.2⟩
      simp [lp.single_apply, hne]
    · rfl

private noncomputable def whCLE (𝕜 : Type*) [RCLike 𝕜] :
    lp (fun _ : ℕ ↦ 𝕜) 2 ≃L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 2 := by
  let T : lp (fun _ : ℕ ↦ 𝕜) 2 →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 2 :=
    ContinuousLinearMap.id 𝕜 _ + (1 / 2 : 𝕜) • whOp 𝕜
  have hu : IsUnit T := ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map T
      (c := (⟨1 / 2, by norm_num⟩ : ℝ≥0)) (by exact_mod_cast (by norm_num : (0 : ℝ) < 1 / 2))
      fun x ↦ by
    have hinner : ‖⟪(1 / 2 : 𝕜) • whOp 𝕜 x, x⟫_𝕜‖ ≤ (1 / 2 : ℝ) * ‖x‖ ^ 2 :=
      (norm_inner_le_norm _ _).trans <| by
        nlinarith [norm_half_whOp_le 𝕜 x, norm_nonneg x]
    have hsub : ((‖x‖ ^ 2 : ℝ) : 𝕜) = ⟪T x, x⟫_𝕜 - ⟪(1 / 2 : 𝕜) • whOp 𝕜 x, x⟫_𝕜 := by
      simp [T, inner_add_left, inner_self_eq_norm_sq_to_K]
    have htri := norm_sub_le (⟪T x, x⟫_𝕜) (⟪(1 / 2 : 𝕜) • whOp 𝕜 x, x⟫_𝕜)
    rw [← hsub, RCLike.norm_ofReal, abs_of_nonneg (sq_nonneg ‖x‖)] at htri
    change ‖x‖ ^ 2 * (1 / 2 : ℝ) ≤ ‖⟪T x, x⟫_𝕜‖; linarith
  have hbij := ContinuousLinearMap.isUnit_iff_bijective.mp hu
  exact ContinuousLinearEquiv.ofBijective T (LinearMap.ker_eq_bot.mpr hbij.1)
    (LinearMap.range_eq_top.mpr hbij.2)

/-! ### 3. The Blockwise Walsh–Hadamard Riesz Basis and Its API -/

/-- Explicit `(1 / 4, 9 / 4)`-Riesz basis on `lp (fun _ : ℕ ↦ 𝕜) 2` constructed by perturbing the
canonical orthonormal basis by `1 / 2` times a blockwise `4^m × 4^m` Walsh–Hadamard involution on
the disjoint intervals `[4^m, 2 * 4^m)`. -/
noncomputable def whBasis (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) : lp (fun _ : ℕ ↦ 𝕜) 2 :=
  whCLE 𝕜 (lp.single (2 : ℝ≥0∞) n (1 : 𝕜))

private lemma whBasis_eq_add_half_whOp (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :
    whBasis 𝕜 n = lp.single (2 : ℝ≥0∞) n (1 : 𝕜) +
      (1 / 2 : 𝕜) • whOp 𝕜 (lp.single (2 : ℝ≥0∞) n (1 : 𝕜)) := rfl

/-- Outside the Walsh–Hadamard blocks `[4^m, 2 * 4^m)` (`m ≥ 1`), `whBasis 𝕜 n` equals the
canonical unit vector `lp.single 2 n 1`. -/
theorem whBasis_eq_single_of_not_block (𝕜 : Type*) [RCLike 𝕜] {n : ℕ}
    (hn : ¬ (1 ≤ Nat.log 4 n ∧ n < 2 * 4 ^ Nat.log 4 n)) :
    whBasis 𝕜 n = lp.single (2 : ℝ≥0∞) n (1 : 𝕜) := by
  rw [whBasis_eq_add_half_whOp]
  have hz : whOp 𝕜 (lp.single (2 : ℝ≥0∞) n (1 : 𝕜)) = 0 := by
    ext k; change whFun 𝕜 (lp.single (2 : ℝ≥0∞) n (1 : 𝕜)) k = 0; dsimp only [whFun]
    split_ifs with hcond
    · rw [Finset.sum_eq_zero fun t ht ↦ ?_, mul_zero]
      have hne : 4 ^ Nat.log 4 k + t ≠ n := fun heq ↦ hn (by
        have := Finset.mem_range.mp ht
        rw [← heq, log_four_eq_of_mem_block this]; exact ⟨hcond.1, by omega⟩)
      simp [lp.single_apply, hne]
    · rfl
  rw [hz, smul_zero, add_zero]

/-- At index `0`, `whBasis 𝕜 0` is the canonical unit vector `lp.single 2 0 1`. -/
@[simp]
theorem whBasis_zero (𝕜 : Type*) [RCLike 𝕜] : whBasis 𝕜 0 = lp.single (2 : ℝ≥0∞) 0 (1 : 𝕜) :=
  whBasis_eq_single_of_not_block 𝕜 (by simp)

/-- On block `[4^m, 2 * 4^m)` (`1 ≤ m`, `r < 4^m`), `whBasis 𝕜 (4^m + r)` perturbs the `r`-th
canonical basis vector by `1 / 2` times the normalized Walsh–Hadamard column. -/
theorem whBasis_block_apply (𝕜 : Type*) [RCLike 𝕜] {m r : ℕ} (hm : 1 ≤ m) (hr : r < 4 ^ m) :
    whBasis 𝕜 (4 ^ m + r) = lp.single (2 : ℝ≥0∞) (4 ^ m + r) (1 : 𝕜) +
      (1 / 2 : 𝕜) • ∑ t ∈ Finset.range (4 ^ m),
        (((2 : ℝ) ^ (-(m : ℤ)) * walshEntry (2 * m) r t : ℝ) : 𝕜) •
          lp.single (2 : ℝ≥0∞) (4 ^ m + t) (1 : 𝕜) := by
  rw [whBasis_eq_add_half_whOp, whOp_single_block 𝕜 hm hr]

/-- Definitional formula for `whBasis` across all `n : ℕ`. -/
theorem whBasis_def (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :
    whBasis 𝕜 n = lp.single (2 : ℝ≥0∞) n (1 : 𝕜) +
      if 1 ≤ Nat.log 4 n ∧ n < 2 * 4 ^ Nat.log 4 n then
        (1 / 2 : 𝕜) • ∑ t ∈ Finset.range (4 ^ Nat.log 4 n),
          (((2 : ℝ) ^ (-(Nat.log 4 n : ℤ)) *
            walshEntry (2 * Nat.log 4 n) (n - 4 ^ Nat.log 4 n) t : ℝ) : 𝕜) •
            lp.single (2 : ℝ≥0∞) (4 ^ Nat.log 4 n + t) (1 : 𝕜)
      else 0 := by
  by_cases h : 1 ≤ Nat.log 4 n ∧ n < 2 * 4 ^ Nat.log 4 n
  · have hge : 4 ^ Nat.log 4 n ≤ n := Nat.pow_log_le_self 4 (by intro hz; subst hz; simp at h)
    have hblk := whBasis_block_apply 𝕜 h.1 (by omega : n - 4 ^ Nat.log 4 n < 4 ^ Nat.log 4 n)
    rw [Nat.add_sub_cancel' hge] at hblk; simpa [h] using hblk
  · simp [h, whBasis_eq_single_of_not_block 𝕜 h]

/-- Coordinate evaluation of `whBasis 𝕜 n` at coordinate `k : ℕ`. -/
theorem whBasis_apply (𝕜 : Type*) [RCLike 𝕜] (n k : ℕ) :
    (whBasis 𝕜 n : ℕ → 𝕜) k = (if k = n then (1 : 𝕜) else 0) +
      if 1 ≤ Nat.log 4 n ∧ n < 2 * 4 ^ Nat.log 4 n then
        if Nat.log 4 k = Nat.log 4 n ∧ k < 2 * 4 ^ Nat.log 4 n then
          (1 / 2 : 𝕜) * (((2 : ℝ) ^ (-(Nat.log 4 n : ℤ)) *
            walshEntry (2 * Nat.log 4 n) (n - 4 ^ Nat.log 4 n) (k - 4 ^ Nat.log 4 n) : ℝ) : 𝕜)
        else 0
      else 0 := by
  rw [whBasis_def, lp.coeFn_add, Pi.add_apply, lp.single_apply, Pi.single_apply]
  congr 1; split_ifs with hn hk
  · rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp_coe_finset_sum]; congr 1
    have hge : 4 ^ Nat.log 4 n ≤ k := hk.1 ▸ Nat.pow_log_le_self 4
      (by intro hz; subst hz; simp [Nat.log_zero_right] at hk; omega)
    rw [Finset.sum_eq_single (k - 4 ^ Nat.log 4 n)
        (fun t _ htn ↦ by
          simp [lp.single_apply, show k ≠ 4 ^ Nat.log 4 n + t from fun he ↦ htn (by omega)])
        fun hrn ↦ absurd (Finset.mem_range.mpr (by omega)) hrn]
    simp [Nat.add_sub_cancel' hge]
  · rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp_coe_finset_sum,
      Finset.sum_eq_zero fun t ht ↦ ?_, mul_zero]
    have hne : k ≠ 4 ^ Nat.log 4 n + t := fun heq ↦ hk (by
      have := Finset.mem_range.mp ht; rw [heq, log_four_eq_of_mem_block this]; exact ⟨rfl,
        by omega⟩)
    simp [lp.coeFn_smul, Pi.smul_apply, lp.single_apply, hne]
  · simp

private lemma whCLE_norm_bounds (𝕜 : Type*) [RCLike 𝕜] (x : lp (fun _ : ℕ ↦ 𝕜) 2) :
    (1 / 4 : ℝ) * ‖x‖ ^ 2 ≤ ‖whCLE 𝕜 x‖ ^ 2 ∧ ‖whCLE 𝕜 x‖ ^ 2 ≤ (9 / 4 : ℝ) * ‖x‖ ^ 2 := by
  have happly : whCLE 𝕜 x = x + (1 / 2 : 𝕜) • whOp 𝕜 x := rfl
  have hhalf := norm_half_whOp_le 𝕜 x
  have hup : ‖whCLE 𝕜 x‖ ≤ (3 / 2 : ℝ) * ‖x‖ := (happly ▸ norm_add_le _ _).trans (by linarith)
  have hlow : (1 / 2 : ℝ) * ‖x‖ ≤ ‖whCLE 𝕜 x‖ := by
    have htri := norm_sub_le (whCLE 𝕜 x) ((1 / 2 : 𝕜) • whOp 𝕜 x)
    rw [show whCLE 𝕜 x - (1 / 2 : 𝕜) • whOp 𝕜 x = x by rw [happly, add_sub_cancel_right]] at htri
    linarith
  exact ⟨by nlinarith [norm_nonneg x], by nlinarith [norm_nonneg (whCLE 𝕜 x), norm_nonneg x]⟩

/-- Uniform squared-norm bounds `1 / 4 ≤ ‖whBasis 𝕜 n‖ ^ 2 ≤ 9 / 4` for every `n : ℕ`. -/
theorem whBasis_norm_sq_bounds (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :
    1 / 4 ≤ ‖whBasis 𝕜 n‖ ^ 2 ∧ ‖whBasis 𝕜 n‖ ^ 2 ≤ 9 / 4 := by
  simpa [whBasis, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)] using
    whCLE_norm_bounds 𝕜 (lp.single (2 : ℝ≥0∞) n (1 : 𝕜))

/-- `whBasis 𝕜` is a `(1 / 4, 9 / 4)`-Riesz basis of `lp (fun _ : ℕ ↦ 𝕜) 2`. -/
theorem whBasis_isRieszBasis (𝕜 : Type*) [RCLike 𝕜] :
    IsRieszBasis 𝕜 (whBasis 𝕜) (1 / 4) (9 / 4) := by
  have he_orth : Orthonormal 𝕜 (fun n : ℕ ↦ (lp.single (2 : ℝ≥0∞) n (1 : 𝕜) :
      lp (fun _ : ℕ ↦ 𝕜) 2)) :=
    ⟨fun _ ↦ by simp [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)], fun _ _ hne ↦ by
      dsimp only; rw [lp.inner_single_left, lp.single_apply, Pi.single_eq_of_ne hne]; simp⟩
  refine isRieszBasis_iff.mpr ⟨isRieszSequence_iff_finset.mpr ⟨by norm_num, by norm_num,
      fun s c ↦ ?_⟩, ?_⟩
  · rw [show ∑ n ∈ s, c n • whBasis 𝕜 n = whCLE 𝕜 (∑ n ∈ s, c n • lp.single (2 : ℝ≥0∞) n (1 : 𝕜))
        by simp [whBasis, map_sum, map_smul],
      ← show ‖∑ n ∈ s, c n • lp.single (2 : ℝ≥0∞) n (1 : 𝕜)‖ ^ 2 = ∑ n ∈ s, ‖c n‖ ^ 2 by
        simpa [LinearIsometry.toSpanSingleton_apply] using he_orth.orthogonalFamily.norm_sum c s]
    exact whCLE_norm_bounds 𝕜 _
  · rw [Submodule.dense_iff_topologicalClosure_eq_top, eq_top_iff]
    intro y _
    have hmap : HasSum (fun k : ℕ ↦ (whCLE 𝕜) (lp.single (2 : ℝ≥0∞) k ((whCLE 𝕜).symm y k))) y := by
      simpa [Function.comp_def, ContinuousLinearEquiv.apply_symm_apply] using
        (lp.hasSum_single (p := 2) (by norm_num) ((whCLE 𝕜).symm y)).map
          (whCLE 𝕜).toLinearMap (whCLE 𝕜).continuous
    exact mem_closure_of_tendsto hmap.tendsto_sum_nat (Filter.Eventually.of_forall fun _ ↦
      Submodule.sum_mem _ fun k _ ↦ by
        rw [show lp.single (2 : ℝ≥0∞) k ((whCLE 𝕜).symm y k) =
            ((whCLE 𝕜).symm y k) • (lp.single (2 : ℝ≥0∞) k (1 : 𝕜) : lp (fun _ : ℕ ↦ 𝕜) 2) by
          rw [← lp.single_smul, smul_eq_mul, mul_one], map_smul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩))

/-- The symmetric Riesz-represented pair `(whBasis 𝕜, fun n ↦ innerSL 𝕜 (whBasis 𝕜 n))` is an
unconditional approximate Schauder frame of `lp (fun _ : ℕ ↦ 𝕜) 2`. -/
theorem whBasis_isUnconditionalApproxSchauderFrame (𝕜 : Type*) [RCLike 𝕜] :
    IsUnconditionalApproxSchauderFrame 𝕜 (whBasis 𝕜) (fun n ↦ innerSL 𝕜 (whBasis 𝕜 n)) := by
  let T : lp (fun _ : ℕ ↦ 𝕜) 2 →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 2 := whCLE 𝕜
  let Tinv : lp (fun _ : ℕ ↦ 𝕜) 2 →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 2 := (whCLE 𝕜).symm
  have hTTinv : T.comp Tinv = ContinuousLinearMap.id 𝕜 _ := by ext y; simp [T, Tinv]
  have hTinvT : Tinv.comp T = ContinuousLinearMap.id 𝕜 _ := by ext y; simp [T, Tinv]
  let S : lp (fun _ : ℕ ↦ 𝕜) 2 ≃L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 2 :=
    { toLinearMap := (T.comp T.adjoint).toLinearMap
      invFun := Tinv.adjoint.comp Tinv
      left_inv := fun x ↦ by
        change (Tinv.adjoint.comp ((Tinv.comp T).comp T.adjoint)) x = x
        rw [hTinvT, ContinuousLinearMap.id_comp, ← ContinuousLinearMap.adjoint_comp, hTTinv,
          ContinuousLinearMap.adjoint_id]; rfl
      right_inv := fun x ↦ by
        change (T.comp ((T.adjoint.comp Tinv.adjoint).comp Tinv)) x = x
        rw [← ContinuousLinearMap.adjoint_comp, hTinvT, ContinuousLinearMap.adjoint_id,
          ContinuousLinearMap.id_comp]; simp [T, Tinv]
      continuous_toFun := (T.comp T.adjoint).continuous
      continuous_invFun := (Tinv.adjoint.comp Tinv).continuous }
  refine isUnconditionalApproxSchauderFrame_iff.mpr ⟨S, fun x ↦ ?_⟩
  refine ((lp.hasSum_single (p := 2) (by norm_num) (T.adjoint x)).map T.toLinearMap
    T.continuous).congr_fun fun n ↦ ?_
  have hin : innerSL 𝕜 (whBasis 𝕜 n) x = (T.adjoint x) n := by
    change ⟪T (lp.single (2 : ℝ≥0∞) n (1 : 𝕜)), x⟫_𝕜 = (T.adjoint x) n
    rw [← T.adjoint_inner_right, lp.inner_single_left]; simp
  rw [hin, whBasis, ← map_smul, ← lp.single_smul, smul_eq_mul, mul_one]; rfl

/-- The symmetric Riesz-represented pair `(whBasis 𝕜, fun n ↦ innerSL 𝕜 (whBasis 𝕜 n))` is bounded
below (`IsBoundedBelowPair`) with diagonal norms at least `1 / 4`. -/
theorem whBasis_isBoundedBelowPair (𝕜 : Type*) [RCLike 𝕜] :
    IsBoundedBelowPair 𝕜 (whBasis 𝕜) (fun n ↦ innerSL 𝕜 (whBasis 𝕜 n)) :=
  isBoundedBelowPair_iff.mpr ⟨1 / 4, by norm_num, fun n ↦ by
    rw [innerSL_apply_apply, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
      abs_of_nonneg (norm_nonneg _)]
    exact (whBasis_norm_sq_bounds 𝕜 n).1⟩

/-! ### 4. Block Gram Matrix and Failure of Finite Diagonal Dominance -/

private lemma inner_single_single {𝕜 : Type*} [RCLike 𝕜] (a b : ℕ) :
    ⟪(lp.single (2 : ℝ≥0∞) a (1 : 𝕜) : lp (fun _ : ℕ ↦ 𝕜) 2),
      (lp.single (2 : ℝ≥0∞) b (1 : 𝕜) : lp (fun _ : ℕ ↦ 𝕜) 2)⟫_𝕜 =
      if a = b then (1 : 𝕜) else 0 := by
  rw [lp.inner_single_left, lp.single_apply, Pi.single_apply]; simp

private lemma inner_single_sum_block {𝕜 : Type*} [RCLike 𝕜] {m a : ℕ} (ha : a < 4 ^ m)
    (c : ℕ → 𝕜) :
    ⟪(lp.single (2 : ℝ≥0∞) (4 ^ m + a) (1 : 𝕜) : lp (fun _ : ℕ ↦ 𝕜) 2),
      ∑ t ∈ Finset.range (4 ^ m), c t • lp.single (2 : ℝ≥0∞) (4 ^ m + t) (1 : 𝕜)⟫_𝕜 = c a := by
  rw [inner_sum]; simp_rw [inner_smul_right, inner_single_single]
  rw [Finset.sum_eq_single a (fun _ _ hta ↦ by simp [hta.symm])
    fun h ↦ absurd (Finset.mem_range.mpr ha) h]
  simp

/-- Exact Gram inner product of `whBasis 𝕜` within the `m`-th block `[4^m, 2 * 4^m)`. -/
theorem inner_whBasis_block (𝕜 : Type*) [RCLike 𝕜] {m r₁ r₂ : ℕ} (hm : 1 ≤ m)
    (hr₁ : r₁ < 4 ^ m) (hr₂ : r₂ < 4 ^ m) :
    ⟪whBasis 𝕜 (4 ^ m + r₁), whBasis 𝕜 (4 ^ m + r₂)⟫_𝕜 =
      ((if r₁ = r₂ then (5 / 4 : ℝ) else 0 : ℝ) : 𝕜) +
        (((2 : ℝ) ^ (-(m : ℤ)) * walshEntry (2 * m) r₁ r₂ : ℝ) : 𝕜) := by
  let e : ℕ → lp (fun _ : ℕ ↦ 𝕜) 2 := fun k ↦ lp.single (2 : ℝ≥0∞) k (1 : 𝕜)
  have hEU : ⟪e (4 ^ m + r₁), whOp 𝕜 (e (4 ^ m + r₂))⟫_𝕜 =
      (((2 : ℝ) ^ (-(m : ℤ)) * walshEntry (2 * m) r₁ r₂ : ℝ) : 𝕜) := by
    rw [whOp_single_block 𝕜 hm hr₂, inner_single_sum_block hr₁, walshEntry_comm (2 * m) r₂ r₁]
  have hUE : ⟪whOp 𝕜 (e (4 ^ m + r₁)), e (4 ^ m + r₂)⟫_𝕜 =
      (((2 : ℝ) ^ (-(m : ℤ)) * walshEntry (2 * m) r₁ r₂ : ℝ) : 𝕜) := by
    rw [← inner_conj_symm, whOp_single_block 𝕜 hm hr₁, inner_single_sum_block hr₂,
      RCLike.conj_ofReal]
  have hUU : ⟪whOp 𝕜 (e (4 ^ m + r₁)), whOp 𝕜 (e (4 ^ m + r₂))⟫_𝕜 =
      if r₁ = r₂ then (1 : 𝕜) else 0 := by
    rw [whOp_single_block 𝕜 hm hr₁, whOp_single_block 𝕜 hm hr₂, sum_inner]
    have hrow : ∀ t₁ ∈ Finset.range (4 ^ m),
        ⟪(((2 : ℝ) ^ (-(m : ℤ)) * walshEntry (2 * m) r₁ t₁ : ℝ) : 𝕜) • e (4 ^ m + t₁),
          ∑ t₂ ∈ Finset.range (4 ^ m),
            (((2 : ℝ) ^ (-(m : ℤ)) * walshEntry (2 * m) r₂ t₂ : ℝ) : 𝕜) • e (4 ^ m + t₂)⟫_𝕜 =
          ((((2 : ℝ) ^ (-(m : ℤ))) ^ 2 *
            (walshEntry (2 * m) r₁ t₁ * walshEntry (2 * m) r₂ t₁) : ℝ) : 𝕜) := fun t₁ ht₁ ↦ by
      rw [inner_smul_left, RCLike.conj_ofReal, inner_single_sum_block (Finset.mem_range.mp ht₁)]
      push_cast; ring
    rw [Finset.sum_congr rfl hrow, ← map_sum (algebraMap ℝ 𝕜), RCLike.algebraMap_eq_ofReal,
      ← Finset.mul_sum, sum_walshEntry_four hr₁ hr₂]
    split_ifs with he
    · rw [two_zpow_sq_mul_four_pow m, RCLike.ofReal_one]
    · simp
  rw [whBasis_eq_add_half_whOp, whBasis_eq_add_half_whOp, inner_add_left, inner_add_right,
    inner_add_right, inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
    inner_single_single, hEU, hUE, hUU,
    show starRingEnd 𝕜 (1 / 2 : 𝕜) = (1 / 2 : 𝕜) by
      rw [show (1 / 2 : 𝕜) = ((1 / 2 : ℝ) : 𝕜) by push_cast; ring, RCLike.conj_ofReal]]
  by_cases he : r₁ = r₂
  · subst he; simp only [↓reduceIte]; push_cast; ring
  · simp only [he, show 4 ^ m + r₁ ≠ 4 ^ m + r₂ by omega, ↓reduceIte, zero_add]; push_cast; ring

/-- Off-diagonal inner-product norm within the `m`-th block `[4^m, 2 * 4^m)` equals `2^(-m)`. -/
theorem norm_inner_whBasis_block_of_ne (𝕜 : Type*) [RCLike 𝕜] {m r₁ r₂ : ℕ} (hm : 1 ≤ m)
    (hr₁ : r₁ < 4 ^ m) (hr₂ : r₂ < 4 ^ m) (hne : r₁ ≠ r₂) :
    ‖⟪whBasis 𝕜 (4 ^ m + r₁), whBasis 𝕜 (4 ^ m + r₂)⟫_𝕜‖ = (2 : ℝ) ^ (-(m : ℤ)) := by
  rw [inner_whBasis_block 𝕜 hm hr₁ hr₂]
  simp only [hne, ↓reduceIte, RCLike.ofReal_zero, zero_add]
  rw [RCLike.norm_ofReal, abs_mul, abs_walshEntry, mul_one, abs_of_pos (zpow_pos zero_lt_two _)]

/-- Pigeonhole off-diagonal dominance failure: for every finite cover `ℕ = ⋃ j : Fin N, Q j`
(`N > 0`), there exist a part `j`, an index `i ∈ Q j`, and a finite subset
`F ⊆ {m ∈ Q j | m ≠ i}` whose off-diagonal inner-product norms strictly exceed `‖whBasis 𝕜 i‖ ^ 2`.
-/
theorem whBasis_offDiag_pigeonhole_gt (𝕜 : Type*) [RCLike 𝕜] (N : ℕ) (Q : Fin N → Set ℕ)
    (hN : 0 < N) (huniv : (⋃ j, Q j) = Set.univ) :
    ∃ j : Fin N, ∃ i ∈ Q j, ∃ F : Finset {m : ℕ // m ∈ Q j ∧ m ≠ i},
      ‖whBasis 𝕜 i‖ ^ 2 < ∑ m ∈ F, ‖⟪whBasis 𝕜 i, whBasis 𝕜 m.1⟫_𝕜‖ := by
  classical
  let m : ℕ := max 1 (4 * N)
  have hm : 1 ≤ m := le_max_left 1 (4 * N)
  have hm_bound : 4 * (N : ℝ) ≤ (2 : ℝ) ^ m := by
    exact_mod_cast (le_max_right 1 (4 * N)).trans (Nat.lt_two_pow_self (n := m)).le
  let B : Finset ℕ := Finset.Ico (4 ^ m) (2 * 4 ^ m)
  let Fj : Fin N → Finset ℕ := fun j ↦ B.filter (fun n ↦ n ∈ Q j)
  have hcard_sum : 4 ^ m ≤ ∑ j : Fin N, (Fj j).card := by
    have hcov : B ⊆ Finset.univ.biUnion Fj := fun n hn ↦ by
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (huniv ▸ Set.mem_univ n)
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_filter.mpr ⟨hn, hj⟩⟩
    exact (show B.card = 4 ^ m by simp [B, Nat.card_Ico]; omega) ▸
      (Finset.card_le_card hcov).trans Finset.card_biUnion_le
  have hex_j : ∃ j : Fin N, 4 ^ m ≤ N * (Fj j).card := by
    by_contra hlt; push Not at hlt
    have hsum_lt := Finset.sum_lt_sum (s := (Finset.univ : Finset (Fin N)))
      (fun j _ ↦ (hlt j).le) ⟨⟨0, hN⟩, Finset.mem_univ _, hlt ⟨0, hN⟩⟩
    rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul] at hsum_lt
    nlinarith
  obtain ⟨j, hj_card⟩ := hex_j
  have hFj_ne : (Fj j).Nonempty := by
    by_contra hne
    have : 0 < 4 ^ m := pow_pos (by norm_num) m
    rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, mul_zero] at hj_card; omega
  obtain ⟨i, hi_mem⟩ := hFj_ne
  rcases Finset.mem_filter.mp hi_mem with ⟨hiB, hiQ⟩
  rcases Finset.mem_Ico.mp hiB with ⟨hi_lo, hi_hi⟩
  let r₁ : ℕ := i - 4 ^ m
  have hr₁ : r₁ < 4 ^ m := by omega
  have hi_eq : 4 ^ m + r₁ = i := Nat.add_sub_cancel' hi_lo
  let s₀ : Finset ℕ := (Fj j).erase i
  let emb : {x : ℕ // x ∈ s₀} ↪ {m : ℕ // m ∈ Q j ∧ m ≠ i} :=
    ⟨fun x ↦ ⟨x.1, (Finset.mem_filter.mp (Finset.mem_erase.mp x.2).2).2,
        (Finset.mem_erase.mp x.2).1⟩,
      fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by injection h with h'; subst h'; rfl⟩
  refine ⟨j, i, hiQ, s₀.attach.map emb, ?_⟩
  have hsum_F : ∑ x ∈ s₀.attach.map emb, ‖⟪whBasis 𝕜 i, whBasis 𝕜 x.1⟫_𝕜‖ =
      (s₀.card : ℝ) * (2 : ℝ) ^ (-(m : ℤ)) := by
    simp only [Finset.sum_map, emb]
    calc ∑ x ∈ s₀.attach, ‖⟪whBasis 𝕜 i, whBasis 𝕜 x.1⟫_𝕜‖
        = ∑ x ∈ s₀.attach, (2 : ℝ) ^ (-(m : ℤ)) := Finset.sum_congr rfl fun x _ ↦ by
          rcases Finset.mem_erase.mp x.2 with ⟨hk_ne, hkF⟩
          rcases Finset.mem_Ico.mp (Finset.mem_filter.mp hkF).1 with ⟨hk_lo, hk_hi⟩
          rw [← hi_eq, ← Nat.add_sub_cancel' hk_lo]
          exact norm_inner_whBasis_block_of_ne 𝕜 hm hr₁ (by omega) (fun he ↦ hk_ne (by omega))
      _ = (s₀.card : ℝ) * (2 : ℝ) ^ (-(m : ℤ)) := by simp [s₀]
  have hs₀_card : (4 : ℝ) ^ m ≤ (N : ℝ) * ((s₀.card : ℝ) + 1) := by
    have hc : 4 ^ m ≤ N * (s₀.card + 1) := by
      simpa [s₀, Finset.card_erase_of_mem hi_mem,
        Nat.sub_add_cancel (Finset.card_pos.mpr ⟨i, hi_mem⟩)] using hj_card
    exact_mod_cast hc
  have hmul := mul_le_mul_of_nonneg_right hs₀_card (zpow_pos (zero_lt_two (α := ℝ)) (-(m : ℤ))).le
  rw [four_pow_mul_two_zpow m] at hmul
  nlinarith [Nat.cast_pos (α := ℝ).mpr hN, two_zpow_le_half hm, (whBasis_norm_sq_bounds 𝕜 i).2]

/-- The symmetric pair `(whBasis 𝕜, fun n ↦ innerSL 𝕜 (whBasis 𝕜 n))` fails
`IsFiniteUnionOfDiagDominantPairs`. -/
theorem whBasis_not_isFiniteUnionOfDiagDominantPairs (𝕜 : Type*) [RCLike 𝕜] :
    ¬ IsFiniteUnionOfDiagDominantPairs 𝕜 (whBasis 𝕜) (fun n ↦ innerSL 𝕜 (whBasis 𝕜 n)) := by
  intro hd
  obtain ⟨N, Q, hN, _, huniv, _, hparts⟩ := isFiniteUnionOfDiagDominantPairs_iff.mp hd
  obtain ⟨j, i, hiQ, F, hlt⟩ := whBasis_offDiag_pigeonhole_gt 𝕜 N Q hN huniv
  obtain ⟨hsum, c, hc, hcle⟩ := isDiagDominantPairOn_iff.mp (hparts j)
  have hle_tsum : (∑ m ∈ F, ‖⟪whBasis 𝕜 i, whBasis 𝕜 m.1⟫_𝕜‖) ≤
      ∑' m : {m : ℕ // m ∈ Q j ∧ m ≠ i}, ‖innerSL 𝕜 (whBasis 𝕜 i) (whBasis 𝕜 m.1)‖ := by
    simpa only [innerSL_apply_apply] using (hsum i hiQ).sum_le_tsum F fun _ _ ↦ norm_nonneg _
  have hci := hcle i hiQ
  rw [innerSL_apply_apply, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
    abs_of_nonneg (norm_nonneg _)] at hci
  linarith

end Papers.arxiv_2301_03365
