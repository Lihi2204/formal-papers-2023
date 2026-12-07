module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kunle Adegoke, Robert Frontczak, and
   Taras Goy, "Series and sums involving the floor function", arXiv:2303.15478 (v1),
   https://arxiv.org/abs/2303.15478. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import PaperLib.Data.Int.Lucas

import Papers.arxiv_2303_15478.FloorGenerating

/-!
# Linear Floor Binomial Sums and Generating Functions

This module formalizes the first part of Section 3 of Adegoke, Frontczak, and Goy
(`arXiv:2303.15478v1`, lines 613–832): ordinary generating functions of generalized and dual floor
binomial transforms over `[RCLike 𝕜]`, the linear floor-binomial sum identity
and its scalar corollaries, and Fibonacci and Lucas linear floor-binomial sums together with their
classical counterparts.

## Main declarations

* `hasSum_sum_range_choose_mul_pow_mul`, `tsum_sum_range_choose_mul_pow_mul`,
  `hasSum_sum_range_choose_mul_pow_mul_div`, `tsum_sum_range_choose_mul_pow_mul_div`,
  `hasSum_sum_range_choose_mul_pow_mul_nat_div`, `tsum_sum_range_choose_mul_pow_mul_nat_div`:
  binomial transform OGFs.
* `four_mul_sum_range_choose_mul_div_two_mul_pow`, `sum_range_choose_mul_div_two_mul_pow`,
  `sum_Icc_choose_mul_div_two_mul_pow`, `sum_Icc_choose_mul_div_two_cast`,
  `sum_Icc_choose_mul_div_two`, `sum_Icc_neg_one_pow_mul_choose_mul_div_two`,
  `sum_Icc_choose_mul_two_pow_mul_div_two`: Theorem 13 (Equation (23)) and
  scalar corollaries.
* `sum_Icc_choose_mul_div_two_mul_fib_add`, `sum_Icc_choose_mul_div_two_mul_lucas_add`,
  `sum_Icc_choose_mul_div_two_mul_fib_two_mul_add_of_odd`,
  `sum_Icc_choose_mul_div_two_mul_lucas_two_mul_add_of_odd`,
  `sum_range_choose_mul_div_two_mul_fib_two_mul_add_of_even`,
  `sum_range_choose_mul_div_two_mul_lucas_two_mul_add_of_even`,
  `sum_Icc_choose_mul_div_two_mul_fib_three_mul_add`,
  `sum_Icc_choose_mul_div_two_mul_lucas_three_mul_add`,
  `sum_Icc_choose_mul_div_two_mul_two_pow_mul_fib_add`,
  `sum_Icc_choose_mul_div_two_mul_two_pow_mul_lucas_add`,
  `sum_range_neg_one_zpow_mul_choose_mul_div_two_mul_fib`,
  `sum_range_neg_one_zpow_mul_choose_mul_div_two_mul_lucas`,
  `sum_range_choose_mul_fib_add`, `sum_range_choose_mul_lucas_add`,
  `sum_range_choose_mul_fib_two_mul_add`, `sum_range_choose_mul_lucas_two_mul_add`,
  `sum_range_choose_mul_two_pow_mul_fib_add`, `sum_range_choose_mul_two_pow_mul_lucas_add`,
  `sum_Icc_choose_mul_div_two_mul_fib_three_mul_add_int`,
  `sum_Icc_choose_mul_div_two_mul_lucas_three_mul_add_int`: Fibonacci and Lucas linear
  floor-binomial sums and classical counterparts.

## Source correspondence

* `main.tex` (`arXiv:2303.15478v1`), Section 3 (lines 613–832).

## Formalization Notes

None.
-/

public section

open PaperLib
open scoped goldenRatio

namespace Papers.arxiv_2303_15478

/-! ### Ordinary generating functions of generalized and floor binomial transforms -/

private theorem norm_div_one_sub_lt_one {𝕜 : Type*} [RCLike 𝕜] {b c z : 𝕜}
    (hbcz : ‖b * z‖ + ‖c * z‖ < 1) : ‖c * z‖ / (1 - ‖b * z‖) < 1 := by
  rw [div_lt_one (by linarith [norm_nonneg (c * z)])]; linarith

private theorem norm_c_div_one_sub_b_lt_one {𝕜 : Type*} [RCLike 𝕜] {b c z : 𝕜}
    (hbcz : ‖b * z‖ + ‖c * z‖ < 1) : ‖c * z / (1 - b * z)‖ < 1 := by
  have hle : 1 - ‖b * z‖ ≤ ‖(1 : 𝕜) - b * z‖ := by simpa using norm_sub_norm_le (1 : 𝕜) (b * z)
  rw [norm_div, div_lt_one (lt_of_lt_of_le (by linarith [norm_nonneg (c * z)]) hle)]; linarith

private theorem mul_pow_one_div_pow_succ {F : Type*} [Field F] (x y d : F) (j : ℕ) :
    x * y ^ j * (1 / d ^ (j + 1)) = 1 / d * (x * (y / d) ^ j) := by
  rw [pow_succ', div_pow, one_div, one_div, mul_inv, div_eq_mul_inv]; ring

/-- OGF of the generalized binomial transform `∑_{j = 0}^n binom(n, j) b^{n - j} c^j a_j`
(`HasSum` form). -/
theorem hasSum_sum_range_choose_mul_pow_mul {𝕜 : Type*} [RCLike 𝕜] {b c z S : 𝕜}
    (hbz : ‖b * z‖ < 1) {a : ℕ → 𝕜}
    (hsumm : Summable (fun j : ℕ ↦ ‖a j‖ * (‖c * z‖ / (1 - ‖b * z‖)) ^ j))
    (hS : HasSum (fun j : ℕ ↦ a j * (c * z / (1 - b * z)) ^ j) S) :
    HasSum (fun n : ℕ ↦
        (∑ j ∈ Finset.range (n + 1), (n.choose j : 𝕜) * b ^ (n - j) * c ^ j * a j) * z ^ n)
      (1 / (1 - b * z) * S) := by
  let g : ℕ × ℕ → 𝕜 := fun p ↦
    a p.1 * (c * z) ^ p.1 * (((p.2 + p.1).choose p.1 : 𝕜) * (b * z) ^ p.2)
  have hrow_norm : ∀ j : ℕ, HasSum (fun m : ℕ ↦ ‖g (j, m)‖)
      (1 / (1 - ‖b * z‖) * (‖a j‖ * (‖c * z‖ / (1 - ‖b * z‖)) ^ j)) := fun j ↦ by
    have hgeom := (hasSum_choose_mul_geometric_of_norm_lt_one j (r := ‖b * z‖)
      (by rwa [Real.norm_of_nonneg (norm_nonneg _)])).mul_left (‖a j‖ * ‖c * z‖ ^ j)
    rw [mul_pow_one_div_pow_succ] at hgeom
    exact hgeom.congr_fun fun m ↦ by simp only [g, norm_mul, norm_pow, norm_natCast]
  have hg_norm : Summable (fun p : ℕ × ℕ ↦ ‖g p‖) :=
    (summable_prod_of_nonneg fun _ ↦ norm_nonneg _).mpr ⟨fun j ↦ (hrow_norm j).summable,
      by simpa only [(hrow_norm _).tsum_eq] using hsumm.mul_left (1 / (1 - ‖b * z‖))⟩
  have hg_summ : Summable g := Summable.of_norm hg_norm
  have hrow : ∀ j : ℕ, HasSum (fun m : ℕ ↦ g (j, m))
      (1 / (1 - b * z) * (a j * (c * z / (1 - b * z)) ^ j)) := fun j ↦ by
    have hgeom := (hasSum_choose_mul_geometric_of_norm_lt_one j hbz).mul_left (a j * (c * z) ^ j)
    rwa [mul_pow_one_div_pow_succ] at hgeom
  have hg_hasSum : HasSum g (1 / (1 - b * z) * S) := hg_summ.hasSum_iff.mpr <| by
    rw [hg_summ.tsum_prod' fun j ↦ (hrow j).summable]; simp_rw [(hrow _).tsum_eq]
    exact (hS.mul_left (1 / (1 - b * z))).tsum_eq
  let h : ℕ × ℕ → 𝕜 := fun q ↦
    if q.2 ≤ q.1 then (q.1.choose q.2 : 𝕜) * b ^ (q.1 - q.2) * c ^ q.2 * a q.2 * z ^ q.1 else 0
  have hinj : Function.Injective (fun p : ℕ × ℕ ↦ (p.1 + p.2, p.1)) := by
    rintro ⟨j₁, m₁⟩ ⟨j₂, m₂⟩ heq; simp only [Prod.mk.injEq] at heq; ext <;> omega
  have hh_zero : ∀ q ∉ Set.range (fun p : ℕ × ℕ ↦ (p.1 + p.2, p.1)), h q = 0 := by
    rintro ⟨n, j⟩ hnot; dsimp [h]; split_ifs with hle
    · exact (hnot ⟨(j, n - j), Prod.ext (Nat.add_sub_of_le hle) rfl⟩).elim
    · rfl
  have hh_comp : (h ∘ fun p : ℕ × ℕ ↦ (p.1 + p.2, p.1)) = g := by
    ext ⟨j, m⟩; dsimp [Function.comp_def, h, g]
    rw [ite_eq_left_iff.mpr fun hlt ↦ (hlt (Nat.le_add_right j m)).elim,
      Nat.add_sub_cancel_left, add_comm j m, pow_add z m j, mul_pow b z m, mul_pow c z j]; ring
  have hh_hasSum : HasSum h (1 / (1 - b * z) * S) :=
    (hinj.hasSum_iff hh_zero).mp (hh_comp.symm ▸ hg_hasSum)
  have hh_norm : Summable (fun q : ℕ × ℕ ↦ ‖h q‖) :=
    (hinj.summable_iff fun q hq ↦ by rw [hh_zero q hq, norm_zero]).mp (hg_norm.congr fun p ↦ by
      change ‖g p‖ = ‖(h ∘ fun q : ℕ × ℕ ↦ (q.1 + q.2, q.1)) p‖; rw [hh_comp])
  have hh_row : ∀ n : ℕ, HasSum (fun j : ℕ ↦ h (n, j))
      ((∑ j ∈ Finset.range (n + 1), (n.choose j : 𝕜) * b ^ (n - j) * c ^ j * a j) * z ^ n) :=
    fun n ↦ by
      have hfin : HasSum (fun j : ℕ ↦ h (n, j)) (∑ j ∈ Finset.range (n + 1), h (n, j)) :=
        hasSum_sum_of_ne_finset_zero fun j hj ↦ by
          rw [Finset.mem_range] at hj; dsimp [h]
          exact ite_eq_right_iff.mpr fun hle ↦ (hj (by omega)).elim
      have hsum_eq : ∑ j ∈ Finset.range (n + 1), h (n, j) =
          (∑ j ∈ Finset.range (n + 1), (n.choose j : 𝕜) * b ^ (n - j) * c ^ j * a j) * z ^ n := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.mem_range] at hj; dsimp [h]
        exact ite_eq_left_iff.mpr fun hlt ↦ (hlt (by omega)).elim
      rwa [hsum_eq] at hfin
  have ⟨hrow_n_norm, hsum_n_norm⟩ :=
    (summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).mp hh_norm
  have hs_summ : Summable (fun n : ℕ ↦ ∑' j : ℕ, h (n, j)) :=
    Summable.of_norm_bounded hsum_n_norm fun n ↦ norm_tsum_le_tsum_norm (hrow_n_norm n)
  have htsum : ∑' n : ℕ,
      (∑ j ∈ Finset.range (n + 1), (n.choose j : 𝕜) * b ^ (n - j) * c ^ j * a j) * z ^ n =
      1 / (1 - b * z) * S := by
    rw [tsum_congr fun n ↦ (hh_row n).tsum_eq.symm,
      ← hh_hasSum.summable.tsum_prod' fun n ↦ (hh_row n).summable, hh_hasSum.tsum_eq]
  exact htsum ▸ (hs_summ.congr fun n ↦ (hh_row n).tsum_eq).hasSum

/-- OGF of the generalized binomial transform `∑_{j = 0}^n binom(n, j) b^{n - j} c^j a_j`
(`tsum` form). -/
theorem tsum_sum_range_choose_mul_pow_mul {𝕜 : Type*} [RCLike 𝕜] {b c z : 𝕜}
    (hbz : ‖b * z‖ < 1) {a : ℕ → 𝕜}
    (hsumm : Summable (fun j : ℕ ↦ ‖a j‖ * (‖c * z‖ / (1 - ‖b * z‖)) ^ j)) :
    ∑' n : ℕ,
        (∑ j ∈ Finset.range (n + 1), (n.choose j : 𝕜) * b ^ (n - j) * c ^ j * a j) * z ^ n =
      1 / (1 - b * z) * ∑' j : ℕ, a j * (c * z / (1 - b * z)) ^ j := by
  have hpos : 0 < 1 - ‖b * z‖ := sub_pos.mpr hbz
  have hF_summ : Summable (fun j : ℕ ↦ a j * (c * z / (1 - b * z)) ^ j) := by
    refine Summable.of_norm_bounded hsumm fun j ↦ ?_
    rw [norm_mul, norm_pow, norm_div]; gcongr; simpa using norm_sub_norm_le (1 : 𝕜) (b * z)
  exact (hasSum_sum_range_choose_mul_pow_mul hbz hsumm hF_summ.hasSum).tsum_eq

/-- OGF of the dual floor binomial transform `∑_{j = 0}^n binom(n, j) b^{n - j} c^j a_{⌊j / k⌋}`
(`HasSum` form). -/
theorem hasSum_sum_range_choose_mul_pow_mul_div {𝕜 : Type*} [RCLike 𝕜] {k : ℕ} (hk : 1 ≤ k)
    {b c z S : 𝕜} (hbcz : ‖b * z‖ + ‖c * z‖ < 1) {a : ℕ → 𝕜}
    (hsumm : Summable (fun q : ℕ ↦ ‖a q‖ * ((‖c * z‖ / (1 - ‖b * z‖)) ^ k) ^ q))
    (hS : HasSum (fun q : ℕ ↦ a q * ((c * z / (1 - b * z)) ^ k) ^ q) S) :
    HasSum (fun n : ℕ ↦
        (∑ j ∈ Finset.range (n + 1),
          (n.choose j : 𝕜) * b ^ (n - j) * c ^ j * a (j / k)) * z ^ n)
      ((1 - (c * z / (1 - b * z)) ^ k) / (1 - (b + c) * z) * S) := by
  have hbz : ‖b * z‖ < 1 := by linarith [norm_nonneg (c * z)]
  have hr_lt : ‖‖c * z‖ / (1 - ‖b * z‖)‖ < 1 := by
    rw [Real.norm_of_nonneg (div_nonneg (norm_nonneg _) (sub_nonneg.mpr hbz.le))]
    exact norm_div_one_sub_lt_one hbcz
  have hsumm_div : Summable (fun j : ℕ ↦ ‖a (j / k)‖ * (‖c * z‖ / (1 - ‖b * z‖)) ^ j) :=
    (summable_div_mul_pow_iff (𝕜 := ℝ) hk hr_lt (fun q ↦ ‖a q‖)).mpr hsumm
  have hmain := hasSum_sum_range_choose_mul_pow_mul hbz hsumm_div
    (hasSum_div_mul_pow hk (norm_c_div_one_sub_b_lt_one hbcz) hS)
  have hbz_ne : 1 - b * z ≠ 0 := sub_ne_zero.mpr fun h1 ↦ by simp [← h1] at hbz
  have hden : 1 - c * z / (1 - b * z) = (1 - (b + c) * z) / (1 - b * z) := by
    rw [one_sub_div hbz_ne]; congr 1; ring
  have hrhs : 1 / (1 - b * z) *
      ((1 - (c * z / (1 - b * z)) ^ k) / (1 - c * z / (1 - b * z)) * S) =
      (1 - (c * z / (1 - b * z)) ^ k) / (1 - (b + c) * z) * S := by
    rw [hden, div_div_eq_mul_div, ← mul_assoc, ← mul_div_assoc, one_div,
      mul_comm (1 - (c * z / (1 - b * z)) ^ k) (1 - b * z), inv_mul_cancel_left₀ hbz_ne]
  rwa [hrhs] at hmain

/-- OGF of the dual floor binomial transform `∑_{j = 0}^n binom(n, j) b^{n - j} c^j a_{⌊j / k⌋}`
(`tsum` form). -/
theorem tsum_sum_range_choose_mul_pow_mul_div {𝕜 : Type*} [RCLike 𝕜] {k : ℕ} (hk : 1 ≤ k)
    {b c z : 𝕜} (hbcz : ‖b * z‖ + ‖c * z‖ < 1) {a : ℕ → 𝕜}
    (hsumm : Summable (fun q : ℕ ↦ ‖a q‖ * ((‖c * z‖ / (1 - ‖b * z‖)) ^ k) ^ q)) :
    ∑' n : ℕ,
        (∑ j ∈ Finset.range (n + 1),
          (n.choose j : 𝕜) * b ^ (n - j) * c ^ j * a (j / k)) * z ^ n =
      (1 - (c * z / (1 - b * z)) ^ k) / (1 - (b + c) * z) *
        ∑' q : ℕ, a q * ((c * z / (1 - b * z)) ^ k) ^ q := by
  have hpos : 0 < 1 - ‖b * z‖ := by linarith [norm_nonneg (c * z)]
  have hF_summ : Summable (fun q : ℕ ↦ a q * ((c * z / (1 - b * z)) ^ k) ^ q) := by
    refine Summable.of_norm_bounded hsumm fun q ↦ ?_
    rw [norm_mul, norm_pow, norm_pow, norm_div]
    gcongr; simpa using norm_sub_norm_le (1 : 𝕜) (b * z)
  exact (hasSum_sum_range_choose_mul_pow_mul_div hk hbcz hsumm hF_summ.hasSum).tsum_eq

/-- OGF `(c z)^k / ((1 - (b + c) z) ((1 - b z)^k - (c z)^k))` of
`∑_{j = 0}^n binom(n, j) b^{n - j} c^j ⌊j / k⌋` (`HasSum` form). -/
theorem hasSum_sum_range_choose_mul_pow_mul_nat_div {𝕜 : Type*} [RCLike 𝕜] {k : ℕ}
    (hk : 1 ≤ k) {b c z : 𝕜} (hbcz : ‖b * z‖ + ‖c * z‖ < 1) :
    HasSum (fun n : ℕ ↦
        (∑ j ∈ Finset.range (n + 1),
          (n.choose j : 𝕜) * b ^ (n - j) * c ^ j * ((j / k : ℕ) : 𝕜)) * z ^ n)
      ((c * z) ^ k / ((1 - (b + c) * z) * ((1 - b * z) ^ k - (c * z) ^ k))) := by
  have hbz : ‖b * z‖ < 1 := by linarith [norm_nonneg (c * z)]
  set r : ℝ := (‖c * z‖ / (1 - ‖b * z‖)) ^ k
  have hr_lt : ‖r‖ < 1 := by
    rw [Real.norm_of_nonneg (pow_nonneg (div_nonneg (norm_nonneg _) (sub_nonneg.mpr hbz.le)) k)]
    exact pow_lt_one₀ (div_nonneg (norm_nonneg _) (sub_nonneg.mpr hbz.le))
      (norm_div_one_sub_lt_one hbcz) (by omega)
  have hsumm : Summable (fun q : ℕ ↦ ‖(q : 𝕜)‖ * r ^ q) :=
    (hasSum_descFactorial_mul_geometric_of_norm_lt_one 1 hr_lt).summable.congr fun q ↦ by simp
  set w : 𝕜 := (c * z / (1 - b * z)) ^ k
  have hw_lt : ‖w‖ < 1 := by
    dsimp [w]; rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) (norm_c_div_one_sub_b_lt_one hbcz) (by omega)
  have hS : HasSum (fun q : ℕ ↦ (q : 𝕜) * w ^ q) (w / (1 - w) ^ 2) := by
    simpa using hasSum_descFactorial_mul_geometric_of_norm_lt_one 1 hw_lt
  have hmain := hasSum_sum_range_choose_mul_pow_mul_div hk hbcz hsumm hS
  have hbz_ne : 1 - b * z ≠ 0 := sub_ne_zero.mpr fun h1 ↦ by simp [← h1] at hbz
  have hbzk_ne : (1 - b * z) ^ k ≠ 0 := pow_ne_zero k hbz_ne
  have hw1_ne : 1 - w ≠ 0 := sub_ne_zero.mpr fun h1 ↦ by simp [← h1] at hw_lt
  have hrhs : (1 - w) / (1 - (b + c) * z) * (w / (1 - w) ^ 2) =
      (c * z) ^ k / ((1 - (b + c) * z) * ((1 - b * z) ^ k - (c * z) ^ k)) := by
    rw [sq, ← div_div, div_mul_div_comm, mul_comm (1 - (b + c) * z) (1 - w),
      mul_div_mul_left _ _ hw1_ne, div_div, mul_comm (1 - w)]
    dsimp [w]; rw [div_pow, one_sub_div hbzk_ne, mul_div_assoc', div_div_div_cancel_right₀ hbzk_ne]
  rwa [hrhs] at hmain

/-- OGF `(c z)^k / ((1 - (b + c) z) ((1 - b z)^k - (c z)^k))` of
`∑_{j = 0}^n binom(n, j) b^{n - j} c^j ⌊j / k⌋` (`tsum` form). -/
theorem tsum_sum_range_choose_mul_pow_mul_nat_div {𝕜 : Type*} [RCLike 𝕜] {k : ℕ}
    (hk : 1 ≤ k) {b c z : 𝕜} (hbcz : ‖b * z‖ + ‖c * z‖ < 1) :
    ∑' n : ℕ,
        (∑ j ∈ Finset.range (n + 1),
          (n.choose j : 𝕜) * b ^ (n - j) * c ^ j * ((j / k : ℕ) : 𝕜)) * z ^ n =
      (c * z) ^ k / ((1 - (b + c) * z) * ((1 - b * z) ^ k - (c * z) ^ k)) :=
  (hasSum_sum_range_choose_mul_pow_mul_nat_div hk hbcz).tsum_eq

/-! ### Linear floor-binomial sum identity and scalar specializations -/

private theorem sum_Icc_one_eq_sum_range_of_zero {M : Type*} [AddCommMonoid M] (n : ℕ)
    {f : ℕ → M} (hf0 : f 0 = 0) :
    ∑ j ∈ Finset.Icc 1 n, f j = ∑ j ∈ Finset.range (n + 1), f j := by
  have hrange : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
    ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hrange, Finset.sum_insert (by simp), hf0, zero_add]

/-- Ring-valued linear floor-binomial sum identity multiplied by `4`. -/
theorem four_mul_sum_range_choose_mul_div_two_mul_pow {R : Type*} [CommRing R] (b c : R) (n : ℕ) :
    4 * ∑ j ∈ Finset.range (n + 1),
        (n.choose j : R) * ((j / 2 : ℕ) : R) * b ^ (n - j) * c ^ j =
      2 * c * (n : R) * (b + c) ^ (n - 1) - ((b + c) ^ n - (b - c) ^ n) := by
  rw [Finset.mul_sum]
  have hcongr : ∑ j ∈ Finset.range (n + 1),
      4 * ((n.choose j : R) * ((j / 2 : ℕ) : R) * b ^ (n - j) * c ^ j) =
      2 * (∑ j ∈ Finset.range (n + 1), (n.choose j : R) * (j : R) * b ^ (n - j) * c ^ j) -
        (∑ j ∈ Finset.range (n + 1), (n.choose j : R) * b ^ (n - j) * c ^ j) +
        ∑ j ∈ Finset.range (n + 1), (n.choose j : R) * b ^ (n - j) * (-c) ^ j := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h4 := four_mul_div_two_cast (R := R) j
    rw [neg_eq_neg_one_mul c, mul_pow]
    linear_combination (n.choose j : R) * b ^ (n - j) * c ^ j * h4
  rw [hcongr, sum_range_choose_mul_cast_mul_pow, sum_range_choose_mul_pow,
    sum_range_choose_mul_pow, ← sub_eq_add_neg]; ring

/-- Linear floor-binomial sum identity over `Finset.range (n + 1)` in any characteristic-zero
field. -/
theorem sum_range_choose_mul_div_two_mul_pow {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] (b c : 𝕜) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1),
        (n.choose j : 𝕜) * ((j / 2 : ℕ) : 𝕜) * b ^ (n - j) * c ^ j =
      c * (n : 𝕜) / 2 * (b + c) ^ (n - 1) - ((b + c) ^ n - (b - c) ^ n) / 4 := by
  apply mul_left_cancel₀ (by norm_num : (4 : 𝕜) ≠ 0)
  rw [four_mul_sum_range_choose_mul_div_two_mul_pow]; ring

/-- Fundamental linear floor-binomial sum identity in any characteristic-zero field, valid
unconditionally for all `b, c : 𝕜` and `n : ℕ`. -/
theorem sum_Icc_choose_mul_div_two_mul_pow {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] (b c : 𝕜) (n : ℕ) :
    ∑ j ∈ Finset.Icc 1 n, (n.choose j : 𝕜) * ((j / 2 : ℕ) : 𝕜) * b ^ (n - j) * c ^ j =
      c * (n : 𝕜) / 2 * (b + c) ^ (n - 1) - ((b + c) ^ n - (b - c) ^ n) / 4 := by
  rw [sum_Icc_one_eq_sum_range_of_zero n (by simp), sum_range_choose_mul_div_two_mul_pow]

/-- Specialization `b = c` of the linear floor-binomial sum for `1 ≤ n`. -/
theorem sum_Icc_choose_mul_div_two_cast {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] {n : ℕ} (hn : 1 ≤ n) :
    ∑ j ∈ Finset.Icc 1 n, (n.choose j : 𝕜) * ((j / 2 : ℕ) : 𝕜) =
      (2 : 𝕜) ^ ((n : ℤ) - 2) * ((n : 𝕜) - 1) := by
  have h := sum_Icc_choose_mul_div_two_mul_pow (1 : 𝕜) 1 n
  simp only [one_pow, mul_one, one_mul, sub_self] at h
  rw [h, zero_pow (by omega), sub_zero, show (1 : 𝕜) + 1 = 2 by norm_num]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [show ((1 + m : ℕ) : ℤ) - 2 = (m : ℤ) - 1 by omega, zpow_sub₀ (by norm_num : (2 : 𝕜) ≠ 0),
    zpow_natCast, zpow_one, show 1 + m - 1 = m by omega, pow_add (2 : 𝕜) 1 m, pow_one,
    Nat.cast_add, Nat.cast_one]; ring

/-- Natural-number identity `∑_{j = 1}^n binom(n, j) ⌊j / 2⌋ = 2^{n - 2} (n - 1)` for `2 ≤ n`. -/
theorem sum_Icc_choose_mul_div_two {n : ℕ} (hn : 2 ≤ n) :
    ∑ j ∈ Finset.Icc 1 n, n.choose j * (j / 2) = 2 ^ (n - 2) * (n - 1) := by
  apply Nat.cast_injective (R := ℚ); push_cast
  rw [sum_Icc_choose_mul_div_two_cast (𝕜 := ℚ) (by omega), Nat.cast_sub (by omega), Nat.cast_one,
    show ((n : ℤ) - 2) = ((n - 2 : ℕ) : ℤ) by omega, zpow_natCast]

/-- Alternating linear floor-binomial sum `∑_{j = 1}^n (-1)^j binom(n, j) ⌊j / 2⌋ = 2^{n - 2}`
in `ℤ` for `2 ≤ n`. -/
theorem sum_Icc_neg_one_pow_mul_choose_mul_div_two {n : ℕ} (hn : 2 ≤ n) :
    ∑ j ∈ Finset.Icc 1 n, (-1 : ℤ) ^ j * (n.choose j : ℤ) * ((j / 2 : ℕ) : ℤ) = 2 ^ (n - 2) := by
  have h4 := four_mul_sum_range_choose_mul_div_two_mul_pow (1 : ℤ) (-1) n
  rw [← sum_Icc_one_eq_sum_range_of_zero n (by simp)] at h4
  have hlhs : ∑ j ∈ Finset.Icc 1 n,
      (n.choose j : ℤ) * ((j / 2 : ℕ) : ℤ) * (1 : ℤ) ^ (n - j) * (-1 : ℤ) ^ j =
      ∑ j ∈ Finset.Icc 1 n, (-1 : ℤ) ^ j * (n.choose j : ℤ) * ((j / 2 : ℕ) : ℤ) :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  have h2pow : (2 : ℤ) ^ n = 4 * 2 ^ (n - 2) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn; rw [Nat.add_sub_cancel_left, pow_add]; ring
  rw [hlhs, show (1 : ℤ) + -1 = 0 by ring, show (1 : ℤ) - -1 = 2 by ring,
    zero_pow (by omega : n - 1 ≠ 0), zero_pow (by omega : n ≠ 0), h2pow] at h4; linarith

/-- Weighted linear floor-binomial sum
`∑_{j = 1}^n binom(n, j) 2^j ⌊j / 2⌋ = n 3^{n - 1} - (3^n - (-1)^n) / 4`. -/
theorem sum_Icc_choose_mul_two_pow_mul_div_two {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] (n : ℕ) :
    ∑ j ∈ Finset.Icc 1 n, (n.choose j : 𝕜) * (2 : 𝕜) ^ j * ((j / 2 : ℕ) : 𝕜) =
      (n : 𝕜) * (3 : 𝕜) ^ (n - 1) - ((3 : 𝕜) ^ n - (-1 : 𝕜) ^ n) / 4 := by
  have h := sum_Icc_choose_mul_div_two_mul_pow (1 : 𝕜) 2 n
  have hlhs : ∑ j ∈ Finset.Icc 1 n,
      (n.choose j : 𝕜) * ((j / 2 : ℕ) : 𝕜) * (1 : 𝕜) ^ (n - j) * (2 : 𝕜) ^ j =
      ∑ j ∈ Finset.Icc 1 n, (n.choose j : 𝕜) * (2 : 𝕜) ^ j * ((j / 2 : ℕ) : 𝕜) :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hlhs, show (1 : 𝕜) + 2 = 3 by norm_num, show (1 : 𝕜) - 2 = -1 by norm_num] at h
  rw [h]; ring

/-! ### Fibonacci and Lucas linear floor-binomial sums and classical counterparts -/

private theorem sqrt_five_pow (n : ℕ) : √((5 : ℝ) ^ n) = (√5) ^ n := by
  induction n with
  | zero => simp
  | succ k ih => rw [pow_succ, Real.sqrt_mul (by positivity), ih, pow_succ]

private theorem neg_one_zpow_golden_two_mul (q : ℤ) :
    (-1 : ℝ) ^ q + 1 * φ ^ (2 * q) = (Int.lucas q : ℝ) * φ ^ q ∧
      (-1 : ℝ) ^ q + 1 * ψ ^ (2 * q) = (Int.lucas q : ℝ) * ψ ^ q ∧
      (-1 : ℝ) ^ q - 1 * φ ^ (2 * q) = -(√5 * (Int.fib q : ℝ)) * φ ^ q ∧
      (-1 : ℝ) ^ q - 1 * ψ ^ (2 * q) = (√5 * (Int.fib q : ℝ)) * ψ ^ q := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [one_mul, ← Real.goldenRatio_mul_goldenConj, mul_zpow, two_mul,
      zpow_add₀ Real.goldenRatio_ne_zero, Real.coe_intLucas_eq]; ring
  · rw [one_mul, ← Real.goldenRatio_mul_goldenConj, mul_zpow, two_mul,
      zpow_add₀ Real.goldenConj_ne_zero, Real.coe_intLucas_eq]; ring
  · rw [one_mul, ← Real.goldenRatio_mul_goldenConj, mul_zpow, two_mul,
      zpow_add₀ Real.goldenRatio_ne_zero, Real.coe_intFib_eq,
      mul_div_cancel₀ _ (by positivity)]; ring
  · rw [one_mul, ← Real.goldenRatio_mul_goldenConj, mul_zpow, two_mul,
      zpow_add₀ Real.goldenConj_ne_zero, Real.coe_intFib_eq,
      mul_div_cancel₀ _ (by positivity)]; ring

private theorem one_add_golden_one :
    1 + 1 * φ ^ (1 : ℤ) = 1 * φ ^ (2 : ℤ) ∧ 1 + 1 * ψ ^ (1 : ℤ) = 1 * ψ ^ (2 : ℤ) ∧
      1 - 1 * φ ^ (1 : ℤ) = -1 * φ ^ (-1 : ℤ) ∧ 1 - 1 * ψ ^ (1 : ℤ) = -1 * ψ ^ (-1 : ℤ) := by
  refine ⟨by simp [Real.goldenRatio_sq]; ring, by simp [Real.goldenConj_sq]; ring, ?_, ?_⟩
  · simp only [zpow_one, zpow_neg_one]
    linarith [Real.goldenRatio_add_goldenConj, Real.inv_goldenRatio]
  · simp only [zpow_one, zpow_neg_one]
    linarith [Real.goldenRatio_add_goldenConj, Real.inv_goldenConj]

private theorem odd_golden_two_mul {p : ℤ} (hp : Odd p) :
    1 + 1 * φ ^ (2 * p) = (√5 * (Int.fib p : ℝ)) * φ ^ p ∧
      1 + 1 * ψ ^ (2 * p) = -(√5 * (Int.fib p : ℝ)) * ψ ^ p ∧
      1 - 1 * φ ^ (2 * p) = -(Int.lucas p : ℝ) * φ ^ p ∧
      1 - 1 * ψ ^ (2 * p) = -(Int.lucas p : ℝ) * ψ ^ p := by
  have hp_neg : (-1 : ℝ) ^ p = -1 := by
    obtain ⟨k, rfl⟩ := hp
    rw [zpow_add₀ (by norm_num), zpow_mul, show (-1 : ℝ) ^ (2 : ℤ) = 1 by norm_num, one_zpow,
      zpow_one, one_mul]
  have ⟨ha1, ha2, hs1, hs2⟩ := neg_one_zpow_golden_two_mul p
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private theorem one_add_two_mul_golden :
    1 + 2 * φ ^ (1 : ℤ) = (1 : ℝ) * φ ^ (3 : ℤ) ∧ 1 + 2 * ψ ^ (1 : ℤ) = (1 : ℝ) * ψ ^ (3 : ℤ) ∧
      1 - 2 * φ ^ (1 : ℤ) = -√5 * φ ^ (0 : ℤ) ∧ 1 - 2 * ψ ^ (1 : ℤ) = √5 * ψ ^ (0 : ℤ) := by
  have hs := Real.goldenRatio_add_goldenConj; have hd := Real.goldenRatio_sub_goldenConj
  have hφ2 := Real.goldenRatio_sq; have hψ2 := Real.goldenConj_sq
  refine ⟨?_, ?_, by simp; linarith, by simp; linarith⟩
  · simp only [zpow_one]; change 1 + 2 * φ = 1 * φ ^ (3 : ℕ)
    calc 1 + 2 * φ = φ * (φ + 1) := by linarith
      _ = φ * φ ^ 2 := by rw [← hφ2]
      _ = 1 * φ ^ 3 := by ring
  · simp only [zpow_one]; change 1 + 2 * ψ = 1 * ψ ^ (3 : ℕ)
    calc 1 + 2 * ψ = ψ * (ψ + 1) := by linarith
      _ = ψ * ψ ^ 2 := by rw [← hψ2]
      _ = 1 * ψ ^ 3 := by ring

private theorem one_add_golden_cube :
    1 + 1 * φ ^ (3 : ℤ) = 2 * φ ^ (2 : ℤ) ∧ 1 + 1 * ψ ^ (3 : ℤ) = 2 * ψ ^ (2 : ℤ) ∧
      1 - 1 * φ ^ (3 : ℤ) = -2 * φ ^ (1 : ℤ) ∧ 1 - 1 * ψ ^ (3 : ℤ) = -2 * ψ ^ (1 : ℤ) := by
  have ⟨h1, h2, _, _⟩ := one_add_two_mul_golden
  have hφ2 : φ ^ (2 : ℤ) = φ + 1 := Real.goldenRatio_sq
  have hψ2 : ψ ^ (2 : ℤ) = ψ + 1 := Real.goldenConj_sq
  simp only [zpow_one] at h1 h2 ⊢
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private theorem sum_range_choose_mul_fib_linear (d : ℝ) (k m : ℤ) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * d ^ j * (Int.fib (k * (j : ℤ) + m) : ℝ) =
      (φ ^ m * (1 + d * φ ^ k) ^ n - ψ ^ m * (1 + d * ψ ^ k) ^ n) / √5 := by
  rw [← sum_range_choose_mul_pow 1 (d * φ ^ k) n,
    ← sum_range_choose_mul_pow 1 (d * ψ ^ k) n, div_eq_mul_inv,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.coe_intFib_eq, div_eq_mul_inv, zpow_add₀ Real.goldenRatio_ne_zero,
    zpow_add₀ Real.goldenConj_ne_zero, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast,
    mul_pow, mul_pow, one_pow]; ring

private theorem sum_range_choose_mul_lucas_linear (d : ℝ) (k m : ℤ) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * d ^ j * (Int.lucas (k * (j : ℤ) + m) : ℝ) =
      φ ^ m * (1 + d * φ ^ k) ^ n + ψ ^ m * (1 + d * ψ ^ k) ^ n := by
  rw [← sum_range_choose_mul_pow 1 (d * φ ^ k) n,
    ← sum_range_choose_mul_pow 1 (d * ψ ^ k) n,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.coe_intLucas_eq, zpow_add₀ Real.goldenRatio_ne_zero, zpow_add₀ Real.goldenConj_ne_zero,
    zpow_mul, zpow_mul, zpow_natCast, zpow_natCast, mul_pow, mul_pow, one_pow]; ring

private theorem four_sqrt_five_mul_sum_range_fib_linear (b d : ℝ) (k m : ℤ) (n : ℕ) :
    4 * √5 * ∑ j ∈ Finset.range (n + 1),
        (n.choose j : ℝ) * ((j / 2 : ℕ) : ℝ) * b ^ (n - j) * d ^ j *
          (Int.fib (k * (j : ℤ) + m) : ℝ) =
      φ ^ m * (2 * (d * φ ^ k) * (n : ℝ) * (b + d * φ ^ k) ^ (n - 1) -
          ((b + d * φ ^ k) ^ n - (b - d * φ ^ k) ^ n)) -
        ψ ^ m * (2 * (d * ψ ^ k) * (n : ℝ) * (b + d * ψ ^ k) ^ (n - 1) -
          ((b + d * ψ ^ k) ^ n - (b - d * ψ ^ k) ^ n)) := by
  rw [← four_mul_sum_range_choose_mul_div_two_mul_pow b (d * φ ^ k) n,
    ← four_mul_sum_range_choose_mul_div_two_mul_pow b (d * ψ ^ k) n,
    Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.coe_intFib_eq, zpow_add₀ Real.goldenRatio_ne_zero, zpow_add₀ Real.goldenConj_ne_zero,
    zpow_mul, zpow_mul, zpow_natCast, zpow_natCast, mul_pow, mul_pow]
  have h5 : (√5 : ℝ) ≠ 0 := by positivity
  calc 4 * √5 * ((n.choose j : ℝ) * ((j / 2 : ℕ) : ℝ) * b ^ (n - j) * d ^ j *
        (((φ ^ k) ^ j * φ ^ m - (ψ ^ k) ^ j * ψ ^ m) / √5))
      = 4 * ((n.choose j : ℝ) * ((j / 2 : ℕ) : ℝ) * b ^ (n - j) * d ^ j *
        ((φ ^ k) ^ j * φ ^ m - (ψ ^ k) ^ j * ψ ^ m)) * (√5 / √5) := by ring
    _ = _ := by rw [div_self h5]; ring

private theorem four_mul_sum_range_lucas_linear (b d : ℝ) (k m : ℤ) (n : ℕ) :
    4 * ∑ j ∈ Finset.range (n + 1),
        (n.choose j : ℝ) * ((j / 2 : ℕ) : ℝ) * b ^ (n - j) * d ^ j *
          (Int.lucas (k * (j : ℤ) + m) : ℝ) =
      φ ^ m * (2 * (d * φ ^ k) * (n : ℝ) * (b + d * φ ^ k) ^ (n - 1) -
          ((b + d * φ ^ k) ^ n - (b - d * φ ^ k) ^ n)) +
        ψ ^ m * (2 * (d * ψ ^ k) * (n : ℝ) * (b + d * ψ ^ k) ^ (n - 1) -
          ((b + d * ψ ^ k) ^ n - (b - d * ψ ^ k) ^ n)) := by
  rw [← four_mul_sum_range_choose_mul_div_two_mul_pow b (d * φ ^ k) n,
    ← four_mul_sum_range_choose_mul_div_two_mul_pow b (d * ψ ^ k) n,
    Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.coe_intLucas_eq, zpow_add₀ Real.goldenRatio_ne_zero, zpow_add₀ Real.goldenConj_ne_zero,
    zpow_mul, zpow_mul, zpow_natCast, zpow_natCast, mul_pow, mul_pow]; ring

private theorem zpow_linear_step_eval {x : ℝ} (hx : x ≠ 0) (m u a b : ℤ) (d A B : ℝ) (n : ℕ) :
    x ^ m * (2 * (d * x ^ u) * (n : ℝ) * (A * x ^ a) ^ (n - 1) -
        ((A * x ^ a) ^ n - (B * x ^ b) ^ n)) =
      2 * d * (n : ℝ) * A ^ (n - 1) * x ^ (a * ((n : ℤ) - 1) + u + m) -
        A ^ n * x ^ (a * (n : ℤ) + m) + B ^ n * x ^ (b * (n : ℤ) + m) := by
  have han : x ^ m * (A * x ^ a) ^ n = A ^ n * x ^ (a * (n : ℤ) + m) := by
    rw [mul_pow, ← zpow_natCast (x ^ a) n, ← zpow_mul, mul_left_comm, ← zpow_add₀ hx, add_comm m]
  have hbn : x ^ m * (B * x ^ b) ^ n = B ^ n * x ^ (b * (n : ℤ) + m) := by
    rw [mul_pow, ← zpow_natCast (x ^ b) n, ← zpow_mul, mul_left_comm, ← zpow_add₀ hx, add_comm m]
  rcases n with _ | k
  · simp
  · have hak : x ^ m * x ^ u * (A * x ^ a) ^ k = A ^ k * x ^ (a * (k : ℤ) + u + m) := by
      rw [mul_pow, ← zpow_natCast (x ^ a) k, ← zpow_mul]
      have hx_eq : x ^ m * x ^ u * x ^ (a * (k : ℤ)) = x ^ (a * (k : ℤ) + u + m) := by
        rw [← zpow_add₀ hx, ← zpow_add₀ hx]; congr 1; ring
      linear_combination A ^ k * hx_eq
    rw [Nat.add_sub_cancel, show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by omega]
    linear_combination 2 * d * ((k + 1 : ℕ) : ℝ) * hak - han + hbn

private theorem fib_mul_sqrt_five (r : ℤ) : (Int.fib r : ℝ) * √5 = φ ^ r - ψ ^ r := by
  rw [Real.coe_intFib_eq, div_mul_cancel₀ _ (by positivity)]

/-- Fibonacci linear floor-binomial sum. -/
theorem sum_Icc_choose_mul_div_two_mul_fib_add (m : ℤ) (n : ℕ) :
    ∑ j ∈ Finset.Icc 1 n, (n.choose j : ℝ) * ((j / 2 : ℕ) : ℝ) * (Int.fib ((j : ℤ) + m) : ℝ) =
      (n : ℝ) / 2 * (Int.fib (2 * (n : ℤ) + m - 1) : ℝ) -
        1 / 4 * ((Int.fib (2 * (n : ℤ) + m) : ℝ) +
          (-1 : ℝ) ^ m * (Int.fib ((n : ℤ) - m) : ℝ)) := by
  rw [sum_Icc_one_eq_sum_range_of_zero n (by simp)]
  apply mul_left_cancel₀ (by positivity : (4 * √5 : ℝ) ≠ 0)
  have ⟨h1a, h1b, h2a, h2b⟩ := one_add_golden_one
  have hlin := four_sqrt_five_mul_sum_range_fib_linear 1 1 1 m n
  have hlhs : ∑ j ∈ Finset.range (n + 1),
      (n.choose j : ℝ) * ((j / 2 : ℕ) : ℝ) * (Int.fib ((j : ℤ) + m) : ℝ) =
      ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * ((j / 2 : ℕ) : ℝ) * 1 ^ (n - j) * 1 ^ j *
        (Int.fib (1 * (j : ℤ) + m) : ℝ) := Finset.sum_congr rfl fun _ _ ↦ by simp
  rw [hlhs, hlin, h1a, h1b, h2a, h2b, zpow_linear_step_eval Real.goldenRatio_ne_zero,
    zpow_linear_step_eval Real.goldenConj_ne_zero]
  simp only [one_pow, mul_one, show 2 * ((n : ℤ) - 1) + 1 + m = 2 * (n : ℤ) + m - 1 by ring,
    show -1 * (n : ℤ) + m = -((n : ℤ) - m) by ring]
  have hneg := fib_mul_sqrt_five (-((n : ℤ) - m)); rw [coe_fib_neg_zpow] at hneg
  have hsign : (-1 : ℝ) ^ n * (-1 : ℝ) ^ ((n : ℤ) - m - 1) = -((-1 : ℝ) ^ m) := by
    rw [← zpow_natCast (-1 : ℝ) n, ← zpow_add₀ (by norm_num),
      show (n : ℤ) + ((n : ℤ) - m - 1) = 2 * ((n : ℤ) - m) + m - 1 by ring,
      zpow_sub₀ (by norm_num), zpow_add₀ (by norm_num), zpow_mul,
      show (-1 : ℝ) ^ (2 : ℤ) = 1 by norm_num, one_zpow, one_mul, zpow_one]; ring
  linear_combination
    -2 * (n : ℝ) * fib_mul_sqrt_five (2 * (n : ℤ) + m - 1) +
    fib_mul_sqrt_five (2 * (n : ℤ) + m) - (-1 : ℝ) ^ n * hneg +
    (Int.fib ((n : ℤ) - m) : ℝ) * √5 * hsign

/-- Lucas linear floor-binomial sum. -/
theorem sum_Icc_choose_mul_div_two_mul_lucas_add (m : ℤ) (n : ℕ) :
    ∑ j ∈ Finset.Icc 1 n, (n.choose j : ℝ) * ((j / 2 : ℕ) : ℝ) * (Int.lucas ((j : ℤ) + m) : ℝ) =
      (n : ℝ) / 2 * (Int.lucas (2 * (n : ℤ) + m - 1) : ℝ) -
        1 / 4 * ((Int.lucas (2 * (n : ℤ) + m) : ℝ) -
          (-1 : ℝ) ^ m * (Int.lucas ((n : ℤ) - m) : ℝ)) := by
  rw [sum_Icc_one_eq_sum_range_of_zero n (by simp)]
  apply mul_left_cancel₀ (by norm_num : (4 : ℝ) ≠ 0)
  have ⟨h1a, h1b, h2a, h2b⟩ := one_add_golden_one
  have hlin := four_mul_sum_range_lucas_linear 1 1 1 m n
  have hlhs : ∑ j ∈ Finset.range (n + 1),
      (n.choose j : ℝ) * ((j / 2 : ℕ) : ℝ) * (Int.lucas ((j : ℤ) + m) : ℝ) =
      ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * ((j / 2 : ℕ) : ℝ) * 1 ^ (n - j) * 1 ^ j *
        (Int.lucas (1 * (j : ℤ) + m) : ℝ) := Finset.sum_congr rfl fun _ _ ↦ by simp
  rw [hlhs, hlin, h1a, h1b, h2a, h2b, zpow_linear_step_eval Real.goldenRatio_ne_zero,
    zpow_linear_step_eval Real.goldenConj_ne_zero]
  simp only [one_pow, mul_one, show 2 * ((n : ℤ) - 1) + 1 + m = 2 * (n : ℤ) + m - 1 by ring,
    show -1 * (n : ℤ) + m = -((n : ℤ) - m) by ring]
  have hneg := Real.coe_intLucas_eq (-((n : ℤ) - m)); rw [Int.coe_lucas_neg] at hneg
  have hsign : (-1 : ℝ) ^ n * (-1 : ℝ) ^ ((n : ℤ) - m) = (-1 : ℝ) ^ m := by
    rw [← zpow_natCast (-1 : ℝ) n, ← zpow_add₀ (by norm_num),
      show (n : ℤ) + ((n : ℤ) - m) = 2 * ((n : ℤ) - m) + m by ring,
      zpow_add₀ (by norm_num), zpow_mul, show (-1 : ℝ) ^ (2 : ℤ) = 1 by norm_num,
      one_zpow, one_mul]
  rw [Real.coe_intLucas_eq (2 * (n : ℤ) + m - 1), Real.coe_intLucas_eq (2 * (n : ℤ) + m)]
  linear_combination -(-1 : ℝ) ^ n * hneg + (Int.lucas ((n : ℤ) - m) : ℝ) * hsign

/-- Fibonacci linear floor-binomial sum with step `2p` for odd `p`. -/
theorem sum_Icc_choose_mul_div_two_mul_fib_two_mul_add_of_odd (m : ℤ) {p : ℤ} (hp : Odd p)
    (n : ℕ) :
    ∑ j ∈ Finset.Icc 1 n,
        (n.choose j : ℝ) * ((j / 2 : ℕ) : ℝ) * (Int.fib (2 * p * (j : ℤ) + m) : ℝ) =
      if Odd n then
        (n : ℝ) * √((5 : ℝ) ^ ((n : ℤ) - 1)) / 2 * (Int.fib p : ℝ) ^ (n - 1) *
            (Int.fib (p * ((n : ℤ) + 1) + m) : ℝ) -
          √((5 : ℝ) ^ ((n : ℤ) - 1)) / 4 * (Int.fib p : ℝ) ^ n *
            (Int.lucas (p * (n : ℤ) + m) : ℝ) -
          1 / 4 * (Int.lucas p : ℝ) ^ n * (Int.fib (p * (n : ℤ) + m) : ℝ)
      else
        (n : ℝ) * √((5 : ℝ) ^ ((n : ℤ) - 2)) / 2 * (Int.fib p : ℝ) ^ (n - 1) *
            (Int.lucas (p * ((n : ℤ) + 1) + m) : ℝ) -
          √((5 : ℝ) ^ n) / 4 * (Int.fib p : ℝ) ^ n * (Int.fib (p * (n : ℤ) + m) : ℝ) +
          1 / 4 * (Int.lucas p : ℝ) ^ n * (Int.fib (p * (n : ℤ) + m) : ℝ) := by
  rw [sum_Icc_one_eq_sum_range_of_zero n (by simp)]
  apply mul_left_cancel₀ (by positivity : (4 * √5 : ℝ) ≠ 0)
  have ⟨h1a, h1b, h2a, h2b⟩ := odd_golden_two_mul hp
  have hlin := four_sqrt_five_mul_sum_range_fib_linear 1 1 (2 * p) m n
  simp only [one_pow, mul_one] at hlin
  rw [hlin, h1a, h1b, h2a, h2b, zpow_linear_step_eval Real.goldenRatio_ne_zero,
    zpow_linear_step_eval Real.goldenConj_ne_zero,
    show p * ((n : ℤ) - 1) + 2 * p + m = p * ((n : ℤ) + 1) + m by ring]
  rcases n.even_or_odd' with ⟨k, rfl | rfl⟩
  · rw [ite_eq_right_iff.mpr fun h ↦ (Nat.not_odd_iff_even.mpr (even_two_mul k) h).elim]
    rcases k with _ | k
    · simp
    · rw [show (((2 * (k + 1) : ℕ) : ℤ) - 2) = ((2 * k : ℕ) : ℤ) by omega, zpow_natCast,
        sqrt_five_pow, sqrt_five_pow, show 2 * (k + 1) - 1 = 2 * k + 1 by omega,
        Odd.neg_pow ⟨k, rfl⟩ (√5 * (Int.fib p : ℝ)),
        (even_two_mul (k + 1)).neg_pow (√5 * (Int.fib p : ℝ)),
        (even_two_mul (k + 1)).neg_pow (Int.lucas p : ℝ),
        mul_pow √5 (Int.fib p : ℝ) (2 * k + 1), mul_pow √5 (Int.fib p : ℝ) (2 * (k + 1)),
        pow_succ (√5 : ℝ) (2 * k),
        Real.coe_intLucas_eq (p * (((2 * (k + 1) : ℕ) : ℤ) + 1) + m)]
      linear_combination
        ((√5 : ℝ) ^ (2 * (k + 1)) * (Int.fib p : ℝ) ^ (2 * (k + 1)) -
          (Int.lucas p : ℝ) ^ (2 * (k + 1))) *
          fib_mul_sqrt_five (p * ((2 * (k + 1) : ℕ) : ℤ) + m)
  · rw [ite_eq_left_iff.mpr fun h ↦ (h ⟨k, rfl⟩).elim,
      show (((2 * k + 1 : ℕ) : ℤ) - 1) = ((2 * k : ℕ) : ℤ) by omega, zpow_natCast, sqrt_five_pow,
      Nat.add_sub_cancel, (even_two_mul k).neg_pow (√5 * (Int.fib p : ℝ)),
      Odd.neg_pow ⟨k, rfl⟩ (√5 * (Int.fib p : ℝ)), Odd.neg_pow ⟨k, rfl⟩ (Int.lucas p : ℝ),
      mul_pow √5 (Int.fib p : ℝ) (2 * k), mul_pow √5 (Int.fib p : ℝ) (2 * k + 1),
      pow_succ (√5 : ℝ) (2 * k), Real.coe_intLucas_eq (p * ((2 * k + 1 : ℕ) : ℤ) + m)]
    linear_combination
      -2 * ((2 * k + 1 : ℕ) : ℝ) * (√5 : ℝ) ^ (2 * k) * (Int.fib p : ℝ) ^ (2 * k) *
        fib_mul_sqrt_five (p * (((2 * k + 1 : ℕ) : ℤ) + 1) + m) +
      (Int.lucas p : ℝ) ^ (2 * k + 1) * fib_mul_sqrt_five (p * ((2 * k + 1 : ℕ) : ℤ) + m)

/-- Lucas linear floor-binomial sum with step `2p` for odd `p`. -/
theorem sum_Icc_choose_mul_div_two_mul_lucas_two_mul_add_of_odd (m : ℤ) {p : ℤ} (hp : Odd p)
    (n : ℕ) :
    ∑ j ∈ Finset.Icc 1 n,
        (n.choose j : ℝ) * ((j / 2 : ℕ) : ℝ) * (Int.lucas (2 * p * (j : ℤ) + m) : ℝ) =
      if Odd n then
        (n : ℝ) * √((5 : ℝ) ^ ((n : ℤ) - 1)) / 2 * (Int.fib p : ℝ) ^ (n - 1) *
            (Int.lucas (p * ((n : ℤ) + 1) + m) : ℝ) -
          √((5 : ℝ) ^ (n + 1)) / 4 * (Int.fib p : ℝ) ^ n * (Int.fib (p * (n : ℤ) + m) : ℝ) -
          1 / 4 * (Int.lucas p : ℝ) ^ n * (Int.lucas (p * (n : ℤ) + m) : ℝ)
      else
        (n : ℝ) * √((5 : ℝ) ^ n) / 2 * (Int.fib p : ℝ) ^ (n - 1) *
            (Int.fib (p * ((n : ℤ) + 1) + m) : ℝ) -
          √((5 : ℝ) ^ n) / 4 * (Int.fib p : ℝ) ^ n * (Int.lucas (p * (n : ℤ) + m) : ℝ) +
          1 / 4 * (Int.lucas p : ℝ) ^ n * (Int.lucas (p * (n : ℤ) + m) : ℝ) := by
  rw [sum_Icc_one_eq_sum_range_of_zero n (by simp)]
  apply mul_left_cancel₀ (by norm_num : (4 : ℝ) ≠ 0)
  have ⟨h1a, h1b, h2a, h2b⟩ := odd_golden_two_mul hp
  have hlin := four_mul_sum_range_lucas_linear 1 1 (2 * p) m n
  simp only [one_pow, mul_one] at hlin
  rw [hlin, h1a, h1b, h2a, h2b, zpow_linear_step_eval Real.goldenRatio_ne_zero,
    zpow_linear_step_eval Real.goldenConj_ne_zero,
    show p * ((n : ℤ) - 1) + 2 * p + m = p * ((n : ℤ) + 1) + m by ring]
  rcases n.even_or_odd' with ⟨k, rfl | rfl⟩
  · rw [ite_eq_right_iff.mpr fun h ↦ (Nat.not_odd_iff_even.mpr (even_two_mul k) h).elim]
    rcases k with _ | k
    · simp
    · rw [sqrt_five_pow, show 2 * (k + 1) - 1 = 2 * k + 1 by omega,
        Odd.neg_pow ⟨k, rfl⟩ (√5 * (Int.fib p : ℝ)),
        (even_two_mul (k + 1)).neg_pow (√5 * (Int.fib p : ℝ)),
        (even_two_mul (k + 1)).neg_pow (Int.lucas p : ℝ),
        mul_pow √5 (Int.fib p : ℝ) (2 * k + 1), mul_pow √5 (Int.fib p : ℝ) (2 * (k + 1)),
        Real.coe_intLucas_eq (p * ((2 * (k + 1) : ℕ) : ℤ) + m),
        show 2 * (k + 1) = (2 * k + 1) + 1 by omega, pow_succ (√5 : ℝ) (2 * k + 1)]
      linear_combination
        -2 * ((2 * k + 1 + 1 : ℕ) : ℝ) * (√5 : ℝ) ^ (2 * k + 1) * (Int.fib p : ℝ) ^ (2 * k + 1) *
          fib_mul_sqrt_five (p * (((2 * k + 1 + 1 : ℕ) : ℤ) + 1) + m)
  · rw [ite_eq_left_iff.mpr fun h ↦ (h ⟨k, rfl⟩).elim,
      show (((2 * k + 1 : ℕ) : ℤ) - 1) = ((2 * k : ℕ) : ℤ) by omega, zpow_natCast, sqrt_five_pow,
      sqrt_five_pow, Nat.add_sub_cancel, (even_two_mul k).neg_pow (√5 * (Int.fib p : ℝ)),
      Odd.neg_pow ⟨k, rfl⟩ (√5 * (Int.fib p : ℝ)), Odd.neg_pow ⟨k, rfl⟩ (Int.lucas p : ℝ),
      mul_pow √5 (Int.fib p : ℝ) (2 * k), mul_pow √5 (Int.fib p : ℝ) (2 * k + 1),
      pow_succ (√5 : ℝ) (2 * k + 1), Real.coe_intLucas_eq (p * (((2 * k + 1 : ℕ) : ℤ) + 1) + m),
      Real.coe_intLucas_eq (p * ((2 * k + 1 : ℕ) : ℤ) + m)]
    linear_combination
      (√5 : ℝ) ^ (2 * k + 1) * (Int.fib p : ℝ) ^ (2 * k + 1) *
        fib_mul_sqrt_five (p * ((2 * k + 1 : ℕ) : ℤ) + m)

private theorem sum_range_neg_one_zpow_mul_reassoc (q : ℤ) (n : ℕ) (f : ℕ → ℝ) :
    ∑ j ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ (q * ((n : ℤ) - (j : ℤ))) * (n.choose j : ℝ) * ((j / 2 : ℕ) : ℝ) * f j =
      ∑ j ∈ Finset.range (n + 1),
        (n.choose j : ℝ) * ((j / 2 : ℕ) : ℝ) * ((-1 : ℝ) ^ q) ^ (n - j) * 1 ^ j * f j := by
  refine Finset.sum_congr rfl fun j hj ↦ ?_; rw [Finset.mem_range] at hj
  rw [show (n : ℤ) - (j : ℤ) = ((n - j : ℕ) : ℤ) by omega, zpow_mul, zpow_natCast, one_pow]; ring

/-- Alternating-sign Fibonacci linear floor-binomial sum. -/
theorem sum_range_neg_one_zpow_mul_choose_mul_div_two_mul_fib (m q : ℤ) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ (q * ((n : ℤ) - (j : ℤ))) * (n.choose j : ℝ) * ((j / 2 : ℕ) : ℝ) *
          (Int.fib (2 * q * (j : ℤ) + m) : ℝ) =
      if Even n then
        (n : ℝ) / 2 * (Int.fib (q * ((n : ℤ) + 1) + m) : ℝ) * (Int.lucas q : ℝ) ^ (n - 1) -
          1 / 4 * (Int.fib (q * (n : ℤ) + m) : ℝ) * (Int.lucas q : ℝ) ^ n +
          (5 : ℝ) ^ (n / 2) / 4 * (Int.fib (q * (n : ℤ) + m) : ℝ) * (Int.fib q : ℝ) ^ n
      else
        (n : ℝ) / 2 * (Int.fib (q * ((n : ℤ) + 1) + m) : ℝ) * (Int.lucas q : ℝ) ^ (n - 1) -
          1 / 4 * (Int.fib (q * (n : ℤ) + m) : ℝ) * (Int.lucas q : ℝ) ^ n -
          (5 : ℝ) ^ ((n - 1) / 2) / 4 * (Int.lucas (q * (n : ℤ) + m) : ℝ) *
            (Int.fib q : ℝ) ^ n := by
  have ⟨ha1, ha2, hs1, hs2⟩ := neg_one_zpow_golden_two_mul q
  rw [sum_range_neg_one_zpow_mul_reassoc]
  apply mul_left_cancel₀ (by positivity : (4 * √5 : ℝ) ≠ 0)
  rw [four_sqrt_five_mul_sum_range_fib_linear, ha1, ha2, hs1, hs2,
    zpow_linear_step_eval Real.goldenRatio_ne_zero, zpow_linear_step_eval Real.goldenConj_ne_zero,
    show q * ((n : ℤ) - 1) + 2 * q + m = q * ((n : ℤ) + 1) + m by ring]
  have h5sq : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by positivity)
  rcases n.even_or_odd' with ⟨k, rfl | rfl⟩
  · rw [ite_eq_left_iff.mpr fun h ↦ (h (even_two_mul k)).elim, show 2 * k / 2 = k by omega,
      (even_two_mul k).neg_pow, mul_pow, pow_mul (√5 : ℝ) 2 k, h5sq]
    linear_combination
      -2 * ((2 * k : ℕ) : ℝ) * (Int.lucas q : ℝ) ^ (2 * k - 1) *
        fib_mul_sqrt_five (q * (((2 * k : ℕ) : ℤ) + 1) + m) +
      ((Int.lucas q : ℝ) ^ (2 * k) - (5 : ℝ) ^ k * (Int.fib q : ℝ) ^ (2 * k)) *
        fib_mul_sqrt_five (q * ((2 * k : ℕ) : ℤ) + m)
  · rw [ite_eq_right_iff.mpr fun h ↦ (Nat.not_even_iff_odd.mpr ⟨k, rfl⟩ h).elim,
      Nat.add_sub_cancel, show 2 * k / 2 = k by omega, Odd.neg_pow ⟨k, rfl⟩, mul_pow,
      pow_succ (√5 : ℝ) (2 * k), pow_mul (√5 : ℝ) 2 k, h5sq,
      Real.coe_intLucas_eq (q * ((2 * k + 1 : ℕ) : ℤ) + m)]
    linear_combination
      -2 * ((2 * k + 1 : ℕ) : ℝ) * (Int.lucas q : ℝ) ^ (2 * k) *
        fib_mul_sqrt_five (q * (((2 * k + 1 : ℕ) : ℤ) + 1) + m) +
      (Int.lucas q : ℝ) ^ (2 * k + 1) * fib_mul_sqrt_five (q * ((2 * k + 1 : ℕ) : ℤ) + m)

/-- Alternating-sign Lucas linear floor-binomial sum. -/
theorem sum_range_neg_one_zpow_mul_choose_mul_div_two_mul_lucas (m q : ℤ) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ (q * ((n : ℤ) - (j : ℤ))) * (n.choose j : ℝ) * ((j / 2 : ℕ) : ℝ) *
          (Int.lucas (2 * q * (j : ℤ) + m) : ℝ) =
      if Even n then
        (n : ℝ) / 2 * (Int.lucas (q * ((n : ℤ) + 1) + m) : ℝ) * (Int.lucas q : ℝ) ^ (n - 1) -
          1 / 4 * (Int.lucas (q * (n : ℤ) + m) : ℝ) * (Int.lucas q : ℝ) ^ n +
          (5 : ℝ) ^ (n / 2) / 4 * (Int.lucas (q * (n : ℤ) + m) : ℝ) * (Int.fib q : ℝ) ^ n
      else
        (n : ℝ) / 2 * (Int.lucas (q * ((n : ℤ) + 1) + m) : ℝ) * (Int.lucas q : ℝ) ^ (n - 1) -
          1 / 4 * (Int.lucas (q * (n : ℤ) + m) : ℝ) * (Int.lucas q : ℝ) ^ n -
          (5 : ℝ) ^ ((n + 1) / 2) / 4 * (Int.fib (q * (n : ℤ) + m) : ℝ) *
            (Int.fib q : ℝ) ^ n := by
  have ⟨ha1, ha2, hs1, hs2⟩ := neg_one_zpow_golden_two_mul q
  rw [sum_range_neg_one_zpow_mul_reassoc]; apply mul_left_cancel₀ (by norm_num : (4 : ℝ) ≠ 0)
  rw [four_mul_sum_range_lucas_linear, ha1, ha2, hs1, hs2,
    zpow_linear_step_eval Real.goldenRatio_ne_zero, zpow_linear_step_eval Real.goldenConj_ne_zero,
    show q * ((n : ℤ) - 1) + 2 * q + m = q * ((n : ℤ) + 1) + m by ring]
  have h5sq : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by positivity)
  rcases n.even_or_odd' with ⟨k, rfl | rfl⟩
  · rw [ite_eq_left_iff.mpr fun h ↦ (h (even_two_mul k)).elim, show 2 * k / 2 = k by omega,
      (even_two_mul k).neg_pow, mul_pow, pow_mul (√5 : ℝ) 2 k, h5sq,
      Real.coe_intLucas_eq (q * (((2 * k : ℕ) : ℤ) + 1) + m),
      Real.coe_intLucas_eq (q * ((2 * k : ℕ) : ℤ) + m)]; ring
  · rw [ite_eq_right_iff.mpr fun h ↦ (Nat.not_even_iff_odd.mpr ⟨k, rfl⟩ h).elim,
      Nat.add_sub_cancel, show (2 * k + 1 + 1) / 2 = k + 1 by omega, Odd.neg_pow ⟨k, rfl⟩,
      mul_pow, pow_succ (√5 : ℝ) (2 * k), pow_mul (√5 : ℝ) 2 k, h5sq, pow_succ (5 : ℝ) k,
      Real.coe_intLucas_eq (q * (((2 * k + 1 : ℕ) : ℤ) + 1) + m),
      Real.coe_intLucas_eq (q * ((2 * k + 1 : ℕ) : ℤ) + m)]
    linear_combination
      (5 : ℝ) ^ k * √5 * (Int.fib q : ℝ) ^ (2 * k + 1) *
        fib_mul_sqrt_five (q * ((2 * k + 1 : ℕ) : ℤ) + m) -
      (5 : ℝ) ^ k * (Int.fib q : ℝ) ^ (2 * k + 1) *
        (Int.fib (q * ((2 * k + 1 : ℕ) : ℤ) + m) : ℝ) * h5sq

private theorem neg_one_zpow_mul_of_even {p : ℤ} (hp : Even p) (r : ℤ) :
    (-1 : ℝ) ^ (p * r) = 1 := by
  obtain ⟨k, rfl⟩ := hp
  rw [show (k + k) * r = 2 * (k * r) by ring, zpow_mul,
    show (-1 : ℝ) ^ (2 : ℤ) = 1 by norm_num, one_zpow]

/-- Fibonacci linear floor-binomial sum with step `2p` for even `p`. -/
theorem sum_range_choose_mul_div_two_mul_fib_two_mul_add_of_even (m : ℤ) {p : ℤ} (hp : Even p)
    (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1),
        (n.choose j : ℝ) * ((j / 2 : ℕ) : ℝ) * (Int.fib (2 * p * (j : ℤ) + m) : ℝ) =
      if Odd n then
        (n : ℝ) / 2 * (Int.lucas p : ℝ) ^ (n - 1) * (Int.fib (p * ((n : ℤ) + 1) + m) : ℝ) -
          1 / 4 * (Int.lucas p : ℝ) ^ n * (Int.fib (p * (n : ℤ) + m) : ℝ) -
          √((5 : ℝ) ^ ((n : ℤ) - 1)) / 4 * (Int.fib p : ℝ) ^ n *
            (Int.lucas (p * (n : ℤ) + m) : ℝ)
      else (n : ℝ) / 2 * (Int.lucas p : ℝ) ^ (n - 1) * (Int.fib (p * ((n : ℤ) + 1) + m) : ℝ) -
        1 / 4 * (Int.lucas p : ℝ) ^ n * (Int.fib (p * (n : ℤ) + m) : ℝ) +
        √((5 : ℝ) ^ n) / 4 * (Int.fib p : ℝ) ^ n * (Int.fib (p * (n : ℤ) + m) : ℝ) := by
  have hq := sum_range_neg_one_zpow_mul_choose_mul_div_two_mul_fib m p n
  simp only [neg_one_zpow_mul_of_even hp, one_mul] at hq; rw [hq]
  rcases n.even_or_odd' with ⟨k, rfl | rfl⟩
  · rw [ite_eq_left_iff.mpr fun h ↦ (h (even_two_mul k)).elim,
      ite_eq_right_iff.mpr fun h ↦ (Nat.not_odd_iff_even.mpr (even_two_mul k) h).elim,
      show 2 * k / 2 = k by omega, sqrt_five_pow, pow_mul (√5 : ℝ) 2 k,
      Real.sq_sqrt (by positivity)]; ring
  · rw [ite_eq_right_iff.mpr fun h ↦ (Nat.not_even_iff_odd.mpr ⟨k, rfl⟩ h).elim,
      ite_eq_left_iff.mpr fun h ↦ (h ⟨k, rfl⟩).elim, Nat.add_sub_cancel,
      show 2 * k / 2 = k by omega, show (((2 * k + 1 : ℕ) : ℤ) - 1) = ((2 * k : ℕ) : ℤ) by omega,
      zpow_natCast, sqrt_five_pow, pow_mul (√5 : ℝ) 2 k, Real.sq_sqrt (by positivity)]; ring

/-- Lucas linear floor-binomial sum with step `2p` for even `p`. -/
theorem sum_range_choose_mul_div_two_mul_lucas_two_mul_add_of_even (m : ℤ) {p : ℤ} (hp : Even p)
    (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1),
        (n.choose j : ℝ) * ((j / 2 : ℕ) : ℝ) * (Int.lucas (2 * p * (j : ℤ) + m) : ℝ) =
      if Odd n then
        (n : ℝ) / 2 * (Int.lucas p : ℝ) ^ (n - 1) * (Int.lucas (p * ((n : ℤ) + 1) + m) : ℝ) -
          1 / 4 * (Int.lucas p : ℝ) ^ n * (Int.lucas (p * (n : ℤ) + m) : ℝ) -
          √((5 : ℝ) ^ (n + 1)) / 4 * (Int.fib p : ℝ) ^ n * (Int.fib (p * (n : ℤ) + m) : ℝ)
      else (n : ℝ) / 2 * (Int.lucas p : ℝ) ^ (n - 1) * (Int.lucas (p * ((n : ℤ) + 1) + m) : ℝ) -
        1 / 4 * (Int.lucas p : ℝ) ^ n * (Int.lucas (p * (n : ℤ) + m) : ℝ) +
        √((5 : ℝ) ^ n) / 4 * (Int.fib p : ℝ) ^ n * (Int.lucas (p * (n : ℤ) + m) : ℝ) := by
  have hq := sum_range_neg_one_zpow_mul_choose_mul_div_two_mul_lucas m p n
  simp only [neg_one_zpow_mul_of_even hp, one_mul] at hq; rw [hq]
  rcases n.even_or_odd' with ⟨k, rfl | rfl⟩
  · rw [ite_eq_left_iff.mpr fun h ↦ (h (even_two_mul k)).elim,
      ite_eq_right_iff.mpr fun h ↦ (Nat.not_odd_iff_even.mpr (even_two_mul k) h).elim,
      show 2 * k / 2 = k by omega, sqrt_five_pow, pow_mul (√5 : ℝ) 2 k,
      Real.sq_sqrt (by positivity)]; ring
  · rw [ite_eq_right_iff.mpr fun h ↦ (Nat.not_even_iff_odd.mpr ⟨k, rfl⟩ h).elim,
      ite_eq_left_iff.mpr fun h ↦ (h ⟨k, rfl⟩).elim,
      show (2 * k + 1 + 1) / 2 = k + 1 by omega, show 2 * k + 1 + 1 = 2 * (k + 1) by omega,
      sqrt_five_pow, pow_mul (√5 : ℝ) 2 (k + 1), Real.sq_sqrt (by positivity)]; ring

/-- Fibonacci linear floor-binomial sum with step `3`. -/
theorem sum_Icc_choose_mul_div_two_mul_fib_three_mul_add (m : ℤ) (n : ℕ) :
    ∑ j ∈ Finset.Icc 1 n, (n.choose j : ℝ) * ((j / 2 : ℕ) : ℝ) * (Int.fib (3 * (j : ℤ) + m) : ℝ) =
      (2 : ℝ) ^ ((n : ℤ) - 2) * ((n : ℝ) * (Int.fib (2 * (n : ℤ) + m + 1) : ℝ) -
        (Int.fib (2 * (n : ℤ) + m) : ℝ) + (-1 : ℝ) ^ n * (Int.fib ((n : ℤ) + m) : ℝ)) := by
  rw [sum_Icc_one_eq_sum_range_of_zero n (by simp)]
  apply mul_left_cancel₀ (by positivity : (4 * √5 : ℝ) ≠ 0)
  have ⟨h1a, h1b, h2a, h2b⟩ := one_add_golden_cube
  have hlin := four_sqrt_five_mul_sum_range_fib_linear 1 1 3 m n
  simp only [one_pow, mul_one] at hlin
  rw [hlin, h1a, h1b, h2a, h2b, zpow_linear_step_eval Real.goldenRatio_ne_zero,
    zpow_linear_step_eval Real.goldenConj_ne_zero,
    show 2 * ((n : ℤ) - 1) + 3 + m = 2 * (n : ℤ) + m + 1 by ring,
    show 1 * (n : ℤ) + m = (n : ℤ) + m by ring,
    show (-2 : ℝ) ^ n = (-1 : ℝ) ^ n * (2 : ℝ) ^ n by rw [show (-2 : ℝ) = -1 * 2 by ring, mul_pow],
    show (2 : ℝ) ^ ((n : ℤ) - 2) = (2 : ℝ) ^ n / 4 by
      rw [zpow_sub₀ (by norm_num), zpow_natCast]; norm_num]
  have h2pow : 2 * 1 * (n : ℝ) * (2 : ℝ) ^ (n - 1) = (n : ℝ) * (2 : ℝ) ^ n := by
    rcases n with _ | k; · simp
    · rw [Nat.add_sub_cancel, pow_succ]; ring
  rw [h2pow]; linear_combination
    -(n : ℝ) * (2 : ℝ) ^ n * fib_mul_sqrt_five (2 * (n : ℤ) + m + 1) +
    (2 : ℝ) ^ n * fib_mul_sqrt_five (2 * (n : ℤ) + m) -
    (-1 : ℝ) ^ n * (2 : ℝ) ^ n * fib_mul_sqrt_five ((n : ℤ) + m)

/-- Lucas linear floor-binomial sum with step `3`. -/
theorem sum_Icc_choose_mul_div_two_mul_lucas_three_mul_add (m : ℤ) (n : ℕ) :
    ∑ j ∈ Finset.Icc 1 n,
        (n.choose j : ℝ) * ((j / 2 : ℕ) : ℝ) * (Int.lucas (3 * (j : ℤ) + m) : ℝ) =
      (2 : ℝ) ^ ((n : ℤ) - 2) * ((n : ℝ) * (Int.lucas (2 * (n : ℤ) + m + 1) : ℝ) -
        (Int.lucas (2 * (n : ℤ) + m) : ℝ) + (-1 : ℝ) ^ n * (Int.lucas ((n : ℤ) + m) : ℝ)) := by
  rw [sum_Icc_one_eq_sum_range_of_zero n (by simp)]
  apply mul_left_cancel₀ (by norm_num : (4 : ℝ) ≠ 0)
  have ⟨h1a, h1b, h2a, h2b⟩ := one_add_golden_cube
  have hlin := four_mul_sum_range_lucas_linear 1 1 3 m n; simp only [one_pow, mul_one] at hlin
  rw [hlin, h1a, h1b, h2a, h2b, zpow_linear_step_eval Real.goldenRatio_ne_zero,
    zpow_linear_step_eval Real.goldenConj_ne_zero,
    show 2 * ((n : ℤ) - 1) + 3 + m = 2 * (n : ℤ) + m + 1 by ring,
    show 1 * (n : ℤ) + m = (n : ℤ) + m by ring,
    show (-2 : ℝ) ^ n = (-1 : ℝ) ^ n * (2 : ℝ) ^ n by rw [show (-2 : ℝ) = -1 * 2 by ring, mul_pow],
    show (2 : ℝ) ^ ((n : ℤ) - 2) = (2 : ℝ) ^ n / 4 by
      rw [zpow_sub₀ (by norm_num), zpow_natCast]; norm_num]
  have h2pow : 2 * 1 * (n : ℝ) * (2 : ℝ) ^ (n - 1) = (n : ℝ) * (2 : ℝ) ^ n := by
    rcases n with _ | k; · simp
    · rw [Nat.add_sub_cancel, pow_succ]; ring
  rw [h2pow, Real.coe_intLucas_eq, Real.coe_intLucas_eq, Real.coe_intLucas_eq]; ring

/-- Powers-of-`2` weighted Fibonacci linear floor-binomial sum. -/
theorem sum_Icc_choose_mul_div_two_mul_two_pow_mul_fib_add (m : ℤ) (n : ℕ) :
    ∑ j ∈ Finset.Icc 1 n,
        (n.choose j : ℝ) * ((j / 2 : ℕ) : ℝ) * (2 : ℝ) ^ j * (Int.fib ((j : ℤ) + m) : ℝ) =
      if Even n then (n : ℝ) * (Int.fib (3 * (n : ℤ) + m - 2) : ℝ) -
        1 / 4 * (Int.fib (3 * (n : ℤ) + m) : ℝ) + (5 : ℝ) ^ (n / 2) / 4 * (Int.fib m : ℝ)
      else (n : ℝ) * (Int.fib (3 * (n : ℤ) + m - 2) : ℝ) -
        1 / 4 * (Int.fib (3 * (n : ℤ) + m) : ℝ) -
          (5 : ℝ) ^ ((n - 1) / 2) / 4 * (Int.lucas m : ℝ) := by
  rw [sum_Icc_one_eq_sum_range_of_zero n (by simp)]
  apply mul_left_cancel₀ (by positivity : (4 * √5 : ℝ) ≠ 0)
  have ⟨h1a, h1b, h2a, h2b⟩ := one_add_two_mul_golden
  have hlin := four_sqrt_five_mul_sum_range_fib_linear 1 2 1 m n
  simp only [one_pow, mul_one] at hlin
  have hlhs : ∑ j ∈ Finset.range (n + 1),
      (n.choose j : ℝ) * ((j / 2 : ℕ) : ℝ) * (2 : ℝ) ^ j * (Int.fib ((j : ℤ) + m) : ℝ) =
      ∑ j ∈ Finset.range (n + 1),
        (n.choose j : ℝ) * ((j / 2 : ℕ) : ℝ) * (2 : ℝ) ^ j * (Int.fib (1 * (j : ℤ) + m) : ℝ) :=
    Finset.sum_congr rfl fun _ _ ↦ by simp
  rw [hlhs, hlin, h1a, h1b, h2a, h2b, zpow_linear_step_eval Real.goldenRatio_ne_zero,
    zpow_linear_step_eval Real.goldenConj_ne_zero,
    show 3 * ((n : ℤ) - 1) + 1 + m = 3 * (n : ℤ) + m - 2 by ring]
  simp only [one_pow, mul_one, zero_mul, zero_add]
  have h5sq : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by positivity)
  rcases n.even_or_odd' with ⟨k, rfl | rfl⟩
  · rw [ite_eq_left_iff.mpr fun h ↦ (h (even_two_mul k)).elim, show 2 * k / 2 = k by omega,
      (even_two_mul k).neg_pow, pow_mul (√5 : ℝ) 2 k, h5sq]
    linear_combination
      -4 * ((2 * k : ℕ) : ℝ) * fib_mul_sqrt_five (3 * ((2 * k : ℕ) : ℤ) + m - 2) +
      fib_mul_sqrt_five (3 * ((2 * k : ℕ) : ℤ) + m) - (5 : ℝ) ^ k * fib_mul_sqrt_five m
  · rw [ite_eq_right_iff.mpr fun h ↦ (Nat.not_even_iff_odd.mpr ⟨k, rfl⟩ h).elim,
      Nat.add_sub_cancel, show 2 * k / 2 = k by omega, Odd.neg_pow ⟨k, rfl⟩,
      pow_succ (√5 : ℝ) (2 * k), pow_mul (√5 : ℝ) 2 k, h5sq, Real.coe_intLucas_eq m]
    linear_combination
      -4 * ((2 * k + 1 : ℕ) : ℝ) * fib_mul_sqrt_five (3 * ((2 * k + 1 : ℕ) : ℤ) + m - 2) +
      fib_mul_sqrt_five (3 * ((2 * k + 1 : ℕ) : ℤ) + m)

/-- Powers-of-`2` weighted Lucas linear floor-binomial sum. -/
theorem sum_Icc_choose_mul_div_two_mul_two_pow_mul_lucas_add (m : ℤ) (n : ℕ) :
    ∑ j ∈ Finset.Icc 1 n,
        (n.choose j : ℝ) * ((j / 2 : ℕ) : ℝ) * (2 : ℝ) ^ j * (Int.lucas ((j : ℤ) + m) : ℝ) =
      if Even n then (n : ℝ) * (Int.lucas (3 * (n : ℤ) + m - 2) : ℝ) -
        1 / 4 * (Int.lucas (3 * (n : ℤ) + m) : ℝ) + (5 : ℝ) ^ (n / 2) / 4 * (Int.lucas m : ℝ)
      else (n : ℝ) * (Int.lucas (3 * (n : ℤ) + m - 2) : ℝ) -
        1 / 4 * (Int.lucas (3 * (n : ℤ) + m) : ℝ) -
          (5 : ℝ) ^ ((n + 1) / 2) / 4 * (Int.fib m : ℝ) := by
  rw [sum_Icc_one_eq_sum_range_of_zero n (by simp)]
  apply mul_left_cancel₀ (by norm_num : (4 : ℝ) ≠ 0)
  have ⟨h1a, h1b, h2a, h2b⟩ := one_add_two_mul_golden
  have hlin := four_mul_sum_range_lucas_linear 1 2 1 m n; simp only [one_pow, mul_one] at hlin
  have hlhs : ∑ j ∈ Finset.range (n + 1),
      (n.choose j : ℝ) * ((j / 2 : ℕ) : ℝ) * (2 : ℝ) ^ j * (Int.lucas ((j : ℤ) + m) : ℝ) =
      ∑ j ∈ Finset.range (n + 1),
        (n.choose j : ℝ) * ((j / 2 : ℕ) : ℝ) * (2 : ℝ) ^ j *
          (Int.lucas (1 * (j : ℤ) + m) : ℝ) :=
    Finset.sum_congr rfl fun _ _ ↦ by simp
  rw [hlhs, hlin, h1a, h1b, h2a, h2b, zpow_linear_step_eval Real.goldenRatio_ne_zero,
    zpow_linear_step_eval Real.goldenConj_ne_zero,
    show 3 * ((n : ℤ) - 1) + 1 + m = 3 * (n : ℤ) + m - 2 by ring]
  simp only [one_pow, mul_one, zero_mul, zero_add]
  have h5sq : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by positivity)
  rcases n.even_or_odd' with ⟨k, rfl | rfl⟩
  · rw [ite_eq_left_iff.mpr fun h ↦ (h (even_two_mul k)).elim, show 2 * k / 2 = k by omega,
      (even_two_mul k).neg_pow, pow_mul (√5 : ℝ) 2 k, h5sq, Real.coe_intLucas_eq,
      Real.coe_intLucas_eq, Real.coe_intLucas_eq]; ring
  · rw [ite_eq_right_iff.mpr fun h ↦ (Nat.not_even_iff_odd.mpr ⟨k, rfl⟩ h).elim,
      show (2 * k + 1 + 1) / 2 = k + 1 by omega, Odd.neg_pow ⟨k, rfl⟩,
      pow_succ (√5 : ℝ) (2 * k), pow_mul (√5 : ℝ) 2 k, h5sq, pow_succ (5 : ℝ) k,
      Real.coe_intLucas_eq, Real.coe_intLucas_eq]
    linear_combination (5 : ℝ) ^ k * √5 * fib_mul_sqrt_five m -
      (5 : ℝ) ^ k * (Int.fib m : ℝ) * h5sq

/-- Classical Fibonacci binomial sum `∑_{j = 0}^n binom(n, j) F_{j + m} = F_{2n + m}` in `ℤ`. -/
theorem sum_range_choose_mul_fib_add (m : ℤ) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), (n.choose j : ℤ) * Int.fib ((j : ℤ) + m) =
      Int.fib (2 * (n : ℤ) + m) := by
  apply Int.cast_injective (α := ℝ); push_cast
  have h := sum_range_choose_mul_fib_linear 1 1 m n
  simp only [one_pow, mul_one, one_mul, zpow_one] at h
  rw [h, show 1 + φ = φ ^ 2 by linarith [Real.goldenRatio_sq],
    show 1 + ψ = ψ ^ 2 by linarith [Real.goldenConj_sq], Real.coe_intFib_eq,
    ← pow_mul, ← pow_mul, ← zpow_natCast φ (2 * n), ← zpow_natCast ψ (2 * n),
    ← zpow_add₀ Real.goldenRatio_ne_zero, ← zpow_add₀ Real.goldenConj_ne_zero,
    Nat.cast_mul, Nat.cast_ofNat, add_comm m]

/-- Classical Lucas binomial sum `∑_{j = 0}^n binom(n, j) L_{j + m} = L_{2n + m}` in `ℤ`. -/
theorem sum_range_choose_mul_lucas_add (m : ℤ) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), (n.choose j : ℤ) * Int.lucas ((j : ℤ) + m) =
      Int.lucas (2 * (n : ℤ) + m) := by
  apply Int.cast_injective (α := ℝ); push_cast
  have h := sum_range_choose_mul_lucas_linear 1 1 m n
  simp only [one_pow, mul_one, one_mul, zpow_one] at h
  rw [h, show 1 + φ = φ ^ 2 by linarith [Real.goldenRatio_sq],
    show 1 + ψ = ψ ^ 2 by linarith [Real.goldenConj_sq], Real.coe_intLucas_eq,
    ← pow_mul, ← pow_mul, ← zpow_natCast φ (2 * n), ← zpow_natCast ψ (2 * n),
    ← zpow_add₀ Real.goldenRatio_ne_zero, ← zpow_add₀ Real.goldenConj_ne_zero,
    Nat.cast_mul, Nat.cast_ofNat, add_comm m]

/-- Classical step-`2` Fibonacci binomial sum (`∑_{j = 0}^n binom(n, j) F_{2j + m}`) in `ℤ`. -/
theorem sum_range_choose_mul_fib_two_mul_add (m : ℤ) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), (n.choose j : ℤ) * Int.fib (2 * (j : ℤ) + m) =
      if Odd n then 5 ^ ((n - 1) / 2) * Int.lucas ((n : ℤ) + m)
      else 5 ^ (n / 2) * Int.fib ((n : ℤ) + m) := by
  apply Int.cast_injective (α := ℝ)
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast]
  have ⟨h1a, h1b, _, _⟩ := odd_golden_two_mul odd_one
  simp only [mul_one, one_mul, zpow_one, Int.fib_one, Int.cast_one] at h1a h1b
  have h := sum_range_choose_mul_fib_linear 1 2 m n
  simp only [one_pow, mul_one, one_mul] at h; rw [h, h1a, h1b]
  have h5sq : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by positivity)
  have hn_φ : φ ^ m * φ ^ n = φ ^ ((n : ℤ) + m) := by
    rw [← zpow_natCast φ n, ← zpow_add₀ Real.goldenRatio_ne_zero, add_comm]
  have hn_ψ : ψ ^ m * ψ ^ n = ψ ^ ((n : ℤ) + m) := by
    rw [← zpow_natCast ψ n, ← zpow_add₀ Real.goldenConj_ne_zero, add_comm]
  apply mul_left_cancel₀ (by positivity : (√5 : ℝ) ≠ 0); rw [mul_div_cancel₀ _ (by positivity)]
  rcases n.even_or_odd' with ⟨k, rfl | rfl⟩
  · rw [ite_eq_right_iff.mpr fun ho ↦ (Nat.not_odd_iff_even.mpr (even_two_mul k) ho).elim,
      show 2 * k / 2 = k by omega, Int.cast_mul, Int.cast_pow, Int.cast_ofNat,
      mul_pow (-√5) ψ (2 * k), (even_two_mul k).neg_pow √5, mul_pow √5 φ (2 * k),
      pow_mul (√5 : ℝ) 2 k, h5sq]
    linear_combination
      (5 : ℝ) ^ k * (hn_φ - hn_ψ) - (5 : ℝ) ^ k * fib_mul_sqrt_five (((2 * k : ℕ) : ℤ) + m)
  · rw [ite_eq_left_iff.mpr fun ho ↦ (ho ⟨k, rfl⟩).elim, Nat.add_sub_cancel,
      show 2 * k / 2 = k by omega, Int.cast_mul, Int.cast_pow, Int.cast_ofNat,
      mul_pow (-√5) ψ (2 * k + 1), Odd.neg_pow ⟨k, rfl⟩ √5, mul_pow √5 φ (2 * k + 1),
      pow_succ (√5 : ℝ) (2 * k), pow_mul (√5 : ℝ) 2 k, h5sq, Real.coe_intLucas_eq]
    linear_combination (5 : ℝ) ^ k * √5 * (hn_φ + hn_ψ)

/-- Classical step-`2` Lucas binomial sum (`∑_{j = 0}^n binom(n, j) L_{2j + m}`) in `ℤ`. -/
theorem sum_range_choose_mul_lucas_two_mul_add (m : ℤ) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), (n.choose j : ℤ) * Int.lucas (2 * (j : ℤ) + m) =
      if Odd n then 5 ^ ((n + 1) / 2) * Int.fib ((n : ℤ) + m)
      else 5 ^ (n / 2) * Int.lucas ((n : ℤ) + m) := by
  apply Int.cast_injective (α := ℝ)
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast]
  have ⟨h1a, h1b, _, _⟩ := odd_golden_two_mul odd_one
  simp only [mul_one, one_mul, zpow_one, Int.fib_one, Int.cast_one] at h1a h1b
  have h := sum_range_choose_mul_lucas_linear 1 2 m n
  simp only [one_pow, mul_one, one_mul] at h; rw [h, h1a, h1b]
  have h5sq : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by positivity)
  have hn_φ : φ ^ m * φ ^ n = φ ^ ((n : ℤ) + m) := by
    rw [← zpow_natCast φ n, ← zpow_add₀ Real.goldenRatio_ne_zero, add_comm]
  have hn_ψ : ψ ^ m * ψ ^ n = ψ ^ ((n : ℤ) + m) := by
    rw [← zpow_natCast ψ n, ← zpow_add₀ Real.goldenConj_ne_zero, add_comm]
  rcases n.even_or_odd' with ⟨k, rfl | rfl⟩
  · rw [ite_eq_right_iff.mpr fun ho ↦ (Nat.not_odd_iff_even.mpr (even_two_mul k) ho).elim,
      show 2 * k / 2 = k by omega, Int.cast_mul, Int.cast_pow, Int.cast_ofNat,
      mul_pow (-√5) ψ (2 * k), (even_two_mul k).neg_pow √5, mul_pow √5 φ (2 * k),
      pow_mul (√5 : ℝ) 2 k, h5sq, Real.coe_intLucas_eq]
    linear_combination (5 : ℝ) ^ k * (hn_φ + hn_ψ)
  · rw [ite_eq_left_iff.mpr fun ho ↦ (ho ⟨k, rfl⟩).elim,
      show (2 * k + 1 + 1) / 2 = k + 1 by omega, Int.cast_mul, Int.cast_pow, Int.cast_ofNat,
      mul_pow (-√5) ψ (2 * k + 1), Odd.neg_pow ⟨k, rfl⟩ √5, mul_pow √5 φ (2 * k + 1),
      pow_succ (√5 : ℝ) (2 * k), pow_mul (√5 : ℝ) 2 k, h5sq, pow_succ (5 : ℝ) k]
    linear_combination
      (5 : ℝ) ^ k * √5 * (hn_φ - hn_ψ) -
      (5 : ℝ) ^ k * √5 * fib_mul_sqrt_five (((2 * k + 1 : ℕ) : ℤ) + m) +
      (5 : ℝ) ^ k * (Int.fib (((2 * k + 1 : ℕ) : ℤ) + m) : ℝ) * h5sq

/-- Classical powers-of-`2` Fibonacci binomial sum `∑_{j = 0}^n binom(n, j) 2^j F_{j + m}`. -/
theorem sum_range_choose_mul_two_pow_mul_fib_add (m : ℤ) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), (n.choose j : ℤ) * 2 ^ j * Int.fib ((j : ℤ) + m) =
      Int.fib (3 * (n : ℤ) + m) := by
  apply Int.cast_injective (α := ℝ); push_cast
  have h := sum_range_choose_mul_fib_linear 2 1 m n
  simp only [one_mul, zpow_one] at h
  have ⟨h1a, h1b, _, _⟩ := one_add_two_mul_golden
  simp only [zpow_one, one_mul] at h1a h1b
  change 1 + 2 * φ = φ ^ (3 : ℕ) at h1a; change 1 + 2 * ψ = ψ ^ (3 : ℕ) at h1b
  rw [h, h1a, h1b, Real.coe_intFib_eq, ← pow_mul, ← pow_mul, ← zpow_natCast φ (3 * n),
    ← zpow_natCast ψ (3 * n), ← zpow_add₀ Real.goldenRatio_ne_zero,
    ← zpow_add₀ Real.goldenConj_ne_zero, Nat.cast_mul, Nat.cast_ofNat, add_comm m]

/-- Classical powers-of-`2` Lucas binomial sum `∑_{j = 0}^n binom(n, j) 2^j L_{j + m}`. -/
theorem sum_range_choose_mul_two_pow_mul_lucas_add (m : ℤ) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), (n.choose j : ℤ) * 2 ^ j * Int.lucas ((j : ℤ) + m) =
      Int.lucas (3 * (n : ℤ) + m) := by
  apply Int.cast_injective (α := ℝ); push_cast
  have h := sum_range_choose_mul_lucas_linear 2 1 m n
  simp only [one_mul, zpow_one] at h
  have ⟨h1a, h1b, _, _⟩ := one_add_two_mul_golden
  simp only [zpow_one, one_mul] at h1a h1b
  change 1 + 2 * φ = φ ^ (3 : ℕ) at h1a; change 1 + 2 * ψ = ψ ^ (3 : ℕ) at h1b
  rw [h, h1a, h1b, Real.coe_intLucas_eq, ← pow_mul, ← pow_mul, ← zpow_natCast φ (3 * n),
    ← zpow_natCast ψ (3 * n), ← zpow_add₀ Real.goldenRatio_ne_zero,
    ← zpow_add₀ Real.goldenConj_ne_zero, Nat.cast_mul, Nat.cast_ofNat, add_comm m]

/-- Integer-valued Fibonacci linear floor-binomial sum with step `3` for `2 ≤ n`. -/
theorem sum_Icc_choose_mul_div_two_mul_fib_three_mul_add_int (m : ℤ) {n : ℕ} (hn : 2 ≤ n) :
    ∑ j ∈ Finset.Icc 1 n, (n.choose j : ℤ) * ((j / 2 : ℕ) : ℤ) * Int.fib (3 * (j : ℤ) + m) =
      2 ^ (n - 2) * ((n : ℤ) * Int.fib (2 * (n : ℤ) + m + 1) -
        Int.fib (2 * (n : ℤ) + m) + (-1 : ℤ) ^ n * Int.fib ((n : ℤ) + m)) := by
  apply Int.cast_injective (α := ℝ)
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_sub, Int.cast_add, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_natCast]
  rw [sum_Icc_choose_mul_div_two_mul_fib_three_mul_add,
    show ((n : ℤ) - 2) = ((n - 2 : ℕ) : ℤ) by omega, zpow_natCast]

/-- Integer-valued Lucas linear floor-binomial sum with step `3` for `2 ≤ n`. -/
theorem sum_Icc_choose_mul_div_two_mul_lucas_three_mul_add_int (m : ℤ) {n : ℕ} (hn : 2 ≤ n) :
    ∑ j ∈ Finset.Icc 1 n, (n.choose j : ℤ) * ((j / 2 : ℕ) : ℤ) * Int.lucas (3 * (j : ℤ) + m) =
      2 ^ (n - 2) * ((n : ℤ) * Int.lucas (2 * (n : ℤ) + m + 1) -
        Int.lucas (2 * (n : ℤ) + m) + (-1 : ℤ) ^ n * Int.lucas ((n : ℤ) + m)) := by
  apply Int.cast_injective (α := ℝ)
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_sub, Int.cast_add, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_natCast]
  rw [sum_Icc_choose_mul_div_two_mul_lucas_three_mul_add,
    show ((n : ℤ) - 2) = ((n - 2 : ℕ) : ℤ) by omega, zpow_natCast]

end Papers.arxiv_2303_15478
