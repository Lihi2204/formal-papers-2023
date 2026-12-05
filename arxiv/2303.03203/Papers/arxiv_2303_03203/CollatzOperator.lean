/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincent Béhani, "Linear dynamics of an
   operator associated to the Collatz map", arXiv:2303.03203, https://arxiv.org/abs/2303.03203v1,
   DOI: https://doi.org/10.1090/proc/16627. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_03203.CollatzMap
public import Papers.arxiv_2303_03203.WeightedBergman

/-!
# The Collatz Operator $\mathcal{T}$ and Operator-Norm Formulas

Constructs the bounded Collatz operator $\mathcal{T}$ on $\mathcal{X}_\omega$, proves the
boundedness characterization and exact squared operator-norm formulas for $\mathcal{T}$ and its
iterates $\mathcal{T}^n$, and evaluates $\|\mathcal{T}\|^2 = 8/3$ on the classical Bergman
quotient space $\mathcal{X}$.

## Main declarations

All declarations lie in `namespace Papers.arxiv_2303_03203`:

* `IsCollatzBoundedWeight`, `isCollatzBoundedWeight_def`, `collatzCoeffAction`,
  `collatzCoeffAction_def`, `collatzIterCoeffAction`, `collatzIterCoeffAction_def`, `collatzOp`,
  `quotCoeff_collatzOp`, `collatzOp_quotMonomial`, `collatzOp_unique_of_eq_on_monomials`,
  `evalDisk_collatzOp`, `quotCoeff_collatzOp_pow`, `collatzOp_pow_quotMonomial`.
* `prop_norm_iff_isBounded_on_monomials`, `prop_norm_iff_isBounded`, `prop_norm_sq`,
  `prop_norm_pow_sq`.
* `isCollatzBoundedWeight_bergmanWeight`, `not_isCollatzBoundedWeight_four_pow`, `bergmanCollatzOp`,
  `bergmanCollatzOp_def`, `norm_bergmanCollatzOp_sq`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2303.03203`):
* Section 2, dense polynomial definition (lines 300--317) and Proposition
  (lines 319--579): `IsCollatzBoundedWeight`, `collatzOp`, `collatzOp_unique_of_eq_on_monomials`,
  `prop_norm_iff_isBounded_on_monomials`, `evalDisk_collatzOp`, `prop_norm_iff_isBounded`,
  `prop_norm_sq`, `prop_norm_pow_sq`, `bergmanCollatzOp`, `norm_bergmanCollatzOp_sq`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Metric Set Topology
open scoped ENNReal Real ComplexConjugate InnerProductSpace

namespace Papers.arxiv_2303_03203

/-! ### Section 1: Boundedness Predicate, Collatz Operator, and Operator-Norm Formulas -/

section CollatzOpDef

/-- Boundedness condition on `ω : ℕ → ℝ` characterizing boundedness of the Collatz operator on
`WeightedBergmanQuotient ω hω`. -/
def IsCollatzBoundedWeight (ω : ℕ → ℝ) : Prop :=
  BddAbove (Set.range fun m : {m : ℕ // 1 ≤ m} ↦ ω (6 * m.1) / ω (3 * m.1)) ∧
    BddAbove (Set.range fun m : {m : ℕ // 1 ≤ m} ↦ ω (6 * m.1 + 2) / ω (3 * m.1 + 1)) ∧
    BddAbove (Set.range fun m : {m : ℕ // 1 ≤ m} ↦
      (ω (6 * m.1 + 4) + ω (2 * m.1 + 1)) / ω (3 * m.1 + 2))

/-- Definitional expansion of `IsCollatzBoundedWeight`. -/
theorem isCollatzBoundedWeight_def (ω : ℕ → ℝ) :
    IsCollatzBoundedWeight ω ↔
      BddAbove (Set.range fun m : {m : ℕ // 1 ≤ m} ↦ ω (6 * m.1) / ω (3 * m.1)) ∧
        BddAbove (Set.range fun m : {m : ℕ // 1 ≤ m} ↦ ω (6 * m.1 + 2) / ω (3 * m.1 + 1)) ∧
        BddAbove (Set.range fun m : {m : ℕ // 1 ≤ m} ↦
          (ω (6 * m.1 + 4) + ω (2 * m.1 + 1)) / ω (3 * m.1 + 2)) := Iff.rfl

/-- Exact one-step Collatz action on coefficients of `f : WeightedBergmanQuotient ω hω`. -/
def collatzCoeffAction (ω : ℕ → ℝ) (hω : ∀ n, 0 < ω n) (f : WeightedBergmanQuotient ω hω)
    (k : ℕ) : ℂ :=
  if 3 ≤ k then ∑ j ∈ collatzPreimageOne k, quotCoeff ω hω f j else 0

/-- Definitional expansion of `collatzCoeffAction`. -/
theorem collatzCoeffAction_def (ω : ℕ → ℝ) (hω : ∀ n, 0 < ω n) (f : WeightedBergmanQuotient ω hω)
    (k : ℕ) :
    collatzCoeffAction ω hω f k =
      if 3 ≤ k then ∑ j ∈ collatzPreimageOne k, quotCoeff ω hω f j else 0 := by rfl

/-- Exact `n`-step iterated Collatz action on coefficients of `f : WeightedBergmanQuotient ω hω`. -/
def collatzIterCoeffAction (ω : ℕ → ℝ) (hω : ∀ n, 0 < ω n) (n : ℕ)
    (f : WeightedBergmanQuotient ω hω) (k : ℕ) : ℂ :=
  if 3 ≤ k then ∑ j ∈ collatzPreimage n k, quotCoeff ω hω f j else 0

/-- Definitional expansion of `collatzIterCoeffAction`. -/
theorem collatzIterCoeffAction_def (ω : ℕ → ℝ) (hω : ∀ n, 0 < ω n) (n : ℕ)
    (f : WeightedBergmanQuotient ω hω) (k : ℕ) :
    collatzIterCoeffAction ω hω n f k =
      if 3 ≤ k then ∑ j ∈ collatzPreimage n k, quotCoeff ω hω f j else 0 := by rfl

private lemma preimageOne_weight_sum_cases {ω : ℕ → ℝ} (k : ℕ) (hk : 3 ≤ k) :
    (∃ m : {m : ℕ // 1 ≤ m}, ∑ j ∈ collatzPreimageOne k, ω j / ω k = ω (6 * m.1) / ω (3 * m.1)) ∨
    (∃ m : {m : ℕ // 1 ≤ m},
      ∑ j ∈ collatzPreimageOne k, ω j / ω k = ω (6 * m.1 + 2) / ω (3 * m.1 + 1)) ∨
    (∃ m : {m : ℕ // 1 ≤ m}, ∑ j ∈ collatzPreimageOne k, ω j / ω k =
        (ω (6 * m.1 + 4) + ω (2 * m.1 + 1)) / ω (3 * m.1 + 2)) := by
  set q := k / 3; have hq : 1 ≤ q := by omega
  have hmod : 3 * q + k % 3 = k := Nat.div_add_mod k 3
  have hlt : k % 3 < 3 := Nat.mod_lt k (by norm_num)
  interval_cases h : k % 3
  · left; refine ⟨⟨q, hq⟩, ?_⟩
    change ∑ j ∈ collatzPreimageOne k, ω j / ω k = ω (6 * q) / ω (3 * q)
    rw [show k = 3 * q by omega, collatzPreimageOne_three_mul, Finset.sum_singleton]
  · right; left; refine ⟨⟨q, hq⟩, ?_⟩
    change ∑ j ∈ collatzPreimageOne k, ω j / ω k = ω (6 * q + 2) / ω (3 * q + 1)
    rw [show k = 3 * q + 1 by omega, collatzPreimageOne_three_mul_add_one, Finset.sum_singleton]
  · right; right; refine ⟨⟨q, hq⟩, ?_⟩
    change ∑ j ∈ collatzPreimageOne k, ω j / ω k = (ω (6 * q + 4) + ω (2 * q + 1)) / ω (3 * q + 2)
    rw [show k = 3 * q + 2 by omega, sum_collatzPreimageOne_three_mul_add_two, add_div]

private lemma isCollatzBoundedWeight_iff_bddAbove_preimageOne {ω : ℕ → ℝ} :
    IsCollatzBoundedWeight ω ↔
      BddAbove (Set.range fun k : {k : ℕ // 3 ≤ k} ↦
        ∑ j ∈ collatzPreimageOne k.1, ω j / ω k.1) := by
  constructor
  · rintro ⟨⟨M₀, hM₀⟩, ⟨M₁, hM₁⟩, ⟨M₂, hM₂⟩⟩; refine ⟨max M₀ (max M₁ M₂), ?_⟩
    rintro _ ⟨⟨k, hk⟩, rfl⟩; dsimp only
    rcases preimageOne_weight_sum_cases (ω := ω) k hk with ⟨m, heq⟩ | ⟨m, heq⟩ | ⟨m, heq⟩
    · rw [heq]; exact (hM₀ ⟨m, rfl⟩).trans (le_max_left _ _)
    · rw [heq]; exact (hM₁ ⟨m, rfl⟩).trans ((le_max_left _ _).trans (le_max_right _ _))
    · rw [heq]; exact (hM₂ ⟨m, rfl⟩).trans ((le_max_right _ _).trans (le_max_right _ _))
  · rintro ⟨M, hM⟩; refine ⟨⟨M, ?_⟩, ⟨M, ?_⟩, ⟨M, ?_⟩⟩
    · rintro _ ⟨⟨m, hm⟩, rfl⟩; simpa only [collatzPreimageOne_three_mul, Finset.sum_singleton]
        using hM ⟨⟨3 * m, by omega⟩, rfl⟩
    · rintro _ ⟨⟨m, hm⟩, rfl⟩
      simpa only [collatzPreimageOne_three_mul_add_one, Finset.sum_singleton] using
        hM ⟨⟨3 * m + 1, by omega⟩, rfl⟩
    · rintro _ ⟨⟨m, hm⟩, rfl⟩; simpa only [sum_collatzPreimageOne_three_mul_add_two, add_div]
        using hM ⟨⟨3 * m + 2, by omega⟩, rfl⟩

private lemma iSup_preimageOne_eq_max {ω : ℕ → ℝ} (hbdd : IsCollatzBoundedWeight ω) :
    (⨆ k : {k : ℕ // 3 ≤ k}, ∑ j ∈ collatzPreimageOne k.1, ω j / ω k.1) =
      max (⨆ m : {m : ℕ // 1 ≤ m}, ω (6 * m.1) / ω (3 * m.1))
        (max (⨆ m : {m : ℕ // 1 ≤ m}, ω (6 * m.1 + 2) / ω (3 * m.1 + 1))
          (⨆ m : {m : ℕ // 1 ≤ m}, (ω (6 * m.1 + 4) + ω (2 * m.1 + 1)) / ω (3 * m.1 + 2))) := by
  have : Nonempty {k : ℕ // 3 ≤ k} := ⟨⟨3, le_rfl⟩⟩
  have : Nonempty {m : ℕ // 1 ≤ m} := ⟨⟨1, le_rfl⟩⟩
  have hbK := isCollatzBoundedWeight_iff_bddAbove_preimageOne.mp hbdd
  rcases hbdd with ⟨hb₀, hb₁, hb₂⟩
  refine le_antisymm (ciSup_le fun ⟨k, hk⟩ ↦ ?_) (max_le (ciSup_le fun ⟨m, hm⟩ ↦ ?_)
    (max_le (ciSup_le fun ⟨m, hm⟩ ↦ ?_) (ciSup_le fun ⟨m, hm⟩ ↦ ?_)))
  · rcases preimageOne_weight_sum_cases (ω := ω) k hk with ⟨m, heq⟩ | ⟨m, heq⟩ | ⟨m, heq⟩
    · rw [heq]; exact (le_ciSup hb₀ m).trans (le_max_left _ _)
    · rw [heq]; exact (le_ciSup hb₁ m).trans ((le_max_left _ _).trans (le_max_right _ _))
    · rw [heq]; exact (le_ciSup hb₂ m).trans ((le_max_right _ _).trans (le_max_right _ _))
  · simpa only [collatzPreimageOne_three_mul, Finset.sum_singleton] using
      le_ciSup hbK ⟨3 * m, by omega⟩
  · simpa only [collatzPreimageOne_three_mul_add_one, Finset.sum_singleton] using
      le_ciSup hbK ⟨3 * m + 1, by omega⟩
  · simpa only [sum_collatzPreimageOne_three_mul_add_two, add_div] using
      le_ciSup hbK ⟨3 * m + 2, by omega⟩

private lemma summable_and_tsum_le_of_preimage_bound {ω : ℕ → ℝ} (hω : ∀ n, 0 < ω n)
    (f : WeightedBergmanQuotient ω hω) (n : ℕ) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ k : ℕ, 3 ≤ k → ∑ j ∈ collatzPreimage n k, ω j / ω k ≤ M) :
    Summable (fun k : ℕ ↦ ‖collatzIterCoeffAction ω hω n f k‖ ^ 2 / ω k) ∧
      ∑' k : ℕ, ‖collatzIterCoeffAction ω hω n f k‖ ^ 2 / ω k ≤ M * ‖f‖ ^ 2 := by
  classical
  have hcs : ∀ (s : Finset ℕ) (k : ℕ), ‖∑ j ∈ s, quotCoeff ω hω f j‖ ^ 2 / ω k ≤
      (∑ j ∈ s, ω j / ω k) * ∑ j ∈ s, ‖quotCoeff ω hω f j‖ ^ 2 / ω j := fun s k ↦ by
    have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun j ↦ Real.sqrt (ω j))
      (fun j ↦ ‖quotCoeff ω hω f j‖ / Real.sqrt (ω j))
    have h1 : ∑ j ∈ s, Real.sqrt (ω j) * (‖quotCoeff ω hω f j‖ / Real.sqrt (ω j)) =
        ∑ j ∈ s, ‖quotCoeff ω hω f j‖ :=
      Finset.sum_congr rfl fun j _ ↦ mul_div_cancel₀ _ (Real.sqrt_pos.mpr (hω j)).ne'
    have h2 : ∑ j ∈ s, Real.sqrt (ω j) ^ 2 = ∑ j ∈ s, ω j :=
      Finset.sum_congr rfl fun j _ ↦ Real.sq_sqrt (hω j).le
    have h3 : ∑ j ∈ s, (‖quotCoeff ω hω f j‖ / Real.sqrt (ω j)) ^ 2 =
        ∑ j ∈ s, ‖quotCoeff ω hω f j‖ ^ 2 / ω j :=
      Finset.sum_congr rfl fun j _ ↦ by rw [div_pow, Real.sq_sqrt (hω j).le]
    rw [h1, h2, h3] at h; rw [← Finset.sum_div, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right
      ((pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le s _) 2).trans h) (hω k).le
  have hpart : ∀ s : Finset ℕ,
      ∑ k ∈ s, ‖collatzIterCoeffAction ω hω n f k‖ ^ 2 / ω k ≤ M * ‖f‖ ^ 2 := fun s ↦ by
    have hdisj : ((s.filter (fun k ↦ 3 ≤ k) : Finset ℕ) : Set ℕ).PairwiseDisjoint
        (collatzPreimage n) := fun a ha b hb hne ↦
      disjoint_collatzPreimage (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2 hne
    have hfin : ∑ k ∈ s, (if 3 ≤ k then
        ∑ j ∈ collatzPreimage n k, ‖quotCoeff ω hω f j‖ ^ 2 / ω j else 0) ≤ ‖f‖ ^ 2 := by
      rw [← Finset.sum_filter, ← Finset.sum_biUnion hdisj, quot_norm_sq_eq_tsum ω hω f]
      exact (quot_summable_norm_sq_div ω hω f).sum_le_tsum _
        fun j _ ↦ div_nonneg (sq_nonneg _) (hω j).le
    calc ∑ k ∈ s, ‖collatzIterCoeffAction ω hω n f k‖ ^ 2 / ω k
        ≤ ∑ k ∈ s, M * (if 3 ≤ k then
            ∑ j ∈ collatzPreimage n k, ‖quotCoeff ω hω f j‖ ^ 2 / ω j else 0) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_; rw [collatzIterCoeffAction_def]; split_ifs with hk
          · exact (hcs _ k).trans (mul_le_mul_of_nonneg_right (hM k hk)
              (Finset.sum_nonneg fun _ _ ↦ div_nonneg (sq_nonneg _) (hω _).le))
          · simp
      _ = M * ∑ k ∈ s, (if 3 ≤ k then
            ∑ j ∈ collatzPreimage n k, ‖quotCoeff ω hω f j‖ ^ 2 / ω j else 0) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ M * ‖f‖ ^ 2 := mul_le_mul_of_nonneg_left hfin hM0
  have hsumm := summable_of_sum_le (fun k ↦ div_nonneg (sq_nonneg _) (hω k).le) hpart
  exact ⟨hsumm, hsumm.tsum_le_of_sum_le hpart⟩

private lemma collatzPreimage_one_eq (k : ℕ) : collatzPreimage 1 k = collatzPreimageOne k := by
  rw [collatzPreimage_succ, collatzPreimage_zero, Finset.singleton_biUnion]

private lemma summable_collatzCoeffAction {ω : ℕ → ℝ} (hω : ∀ n, 0 < ω n)
    (hbdd : IsCollatzBoundedWeight ω) (f : WeightedBergmanQuotient ω hω) :
    Summable fun k : ℕ ↦ ‖collatzCoeffAction ω hω f k‖ ^ 2 / ω k := by
  have : Nonempty {k : ℕ // 3 ≤ k} := ⟨⟨3, le_rfl⟩⟩
  have hbK := isCollatzBoundedWeight_iff_bddAbove_preimageOne.mp hbdd
  set M := ⨆ k : {k : ℕ // 3 ≤ k}, ∑ j ∈ collatzPreimageOne k.1, ω j / ω k.1
  have hM0 : 0 ≤ M := le_trans (Finset.sum_nonneg fun j _ ↦ div_nonneg (hω j).le (hω 3).le)
    (le_ciSup hbK ⟨3, le_rfl⟩)
  exact ((summable_and_tsum_le_of_preimage_bound hω f 1 hM0 fun k hk ↦ by
    rw [collatzPreimage_one_eq]; exact le_ciSup hbK ⟨k, hk⟩).1).congr fun k ↦ by
      simp [collatzIterCoeffAction_def, collatzCoeffAction_def]

/-- The bounded Collatz operator $\mathcal{T}$ on `WeightedBergmanQuotient ω hω`. -/
def collatzOp (ω : ℕ → ℝ) (hω : ∀ n, 0 < ω n) (hbdd : IsCollatzBoundedWeight ω) :
    WeightedBergmanQuotient ω hω →L[ℂ] WeightedBergmanQuotient ω hω := by
  have : Nonempty {k : ℕ // 3 ≤ k} := ⟨⟨3, le_rfl⟩⟩
  have hbK := isCollatzBoundedWeight_iff_bddAbove_preimageOne.mp hbdd
  set M := ⨆ k : {k : ℕ // 3 ≤ k}, ∑ j ∈ collatzPreimageOne k.1, ω j / ω k.1
  have hM0 : 0 ≤ M := le_trans (Finset.sum_nonneg fun j _ ↦ div_nonneg (hω j).le (hω 3).le)
    (le_ciSup hbK ⟨3, le_rfl⟩)
  refine LinearMap.mkContinuous
    { toFun := fun f ↦ quotOfSeq ω hω (collatzCoeffAction ω hω f)
        (summable_collatzCoeffAction hω hbdd f)
      map_add' := fun f g ↦ quot_ext_coeff ω hω fun k hk ↦ by
        simp [quotCoeff_quotOfSeq, hk, collatzCoeffAction_def, Finset.sum_add_distrib]
      map_smul' := fun c f ↦ quot_ext_coeff ω hω fun k hk ↦ by
        simp [quotCoeff_quotOfSeq, hk, collatzCoeffAction_def, Finset.mul_sum] }
    (Real.sqrt M) fun f ↦ ?_
  have hsq : ‖quotOfSeq ω hω (collatzCoeffAction ω hω f)
      (summable_collatzCoeffAction hω hbdd f)‖ ^ 2 ≤ (Real.sqrt M * ‖f‖) ^ 2 := by
    rw [quot_norm_sq_eq_tsum ω hω, mul_pow, Real.sq_sqrt hM0]
    have hts := (summable_and_tsum_le_of_preimage_bound hω f 1 hM0 fun k hk ↦ by
      rw [collatzPreimage_one_eq]; exact le_ciSup hbK ⟨k, hk⟩).2
    refine le_trans (le_of_eq (tsum_congr fun k ↦ ?_)) hts
    rw [quotCoeff_quotOfSeq, collatzIterCoeffAction_def, collatzCoeffAction_def,
      collatzPreimage_one_eq]; split_ifs <;> simp
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp hsq

/-- For `k ≥ 3`, `quotCoeff ω hω (collatzOp ω hω hbdd f) k` sums over `collatzPreimageOne k`. -/
@[simp, grind =]
theorem quotCoeff_collatzOp {ω : ℕ → ℝ} (hω : ∀ n, 0 < ω n) (hbdd : IsCollatzBoundedWeight ω)
    (f : WeightedBergmanQuotient ω hω) {k : ℕ} (hk : 3 ≤ k) :
    quotCoeff ω hω (collatzOp ω hω hbdd f) k = ∑ j ∈ collatzPreimageOne k, quotCoeff ω hω f j := by
  change quotCoeff ω hω (quotOfSeq ω hω (collatzCoeffAction ω hω f) _) k = _
  rw [quotCoeff_quotOfSeq, ite_eq_left hk, collatzCoeffAction_def, ite_eq_left hk]

/-- Action of `collatzOp` on `quotMonomial ω hω k` for `k ≥ 3`. -/
@[simp, grind =]
theorem collatzOp_quotMonomial {ω : ℕ → ℝ} (hω : ∀ n, 0 < ω n) (hbdd : IsCollatzBoundedWeight ω)
    {k : ℕ} (hk : 3 ≤ k) :
    collatzOp ω hω hbdd (quotMonomial ω hω k) =
      if 3 ≤ collatz k then quotMonomial ω hω (collatz k) else 0 := by
  refine quot_ext_coeff ω hω fun m hm ↦ ?_
  rw [quotCoeff_collatzOp hω hbdd _ hm]; split_ifs with hck
  · rw [quotCoeff_quotMonomial]
    by_cases hmeq : m = collatz k
    · rw [Finset.sum_eq_single k]
      · simp [quotCoeff_quotMonomial, hk, hck, hmeq]
      · intro j _ hjk; simp [quotCoeff_quotMonomial, hjk]
      · intro hk'; exact absurd ((mem_collatzPreimageOne_iff hm).mpr hmeq.symm) hk'
    · rw [Finset.sum_eq_zero]; · simp [hm, hmeq]
      · intro j hj
        have hjk : j ≠ k := fun h ↦ hmeq (((mem_collatzPreimageOne_iff hm).mp hj).symm.trans
          (congrArg collatz h))
        simp [quotCoeff_quotMonomial, hjk]
  · rw [quotCoeff_zero, Finset.sum_eq_zero]; intro j hj
    have hjk : j ≠ k := fun h ↦ hck (by rw [← h, (mem_collatzPreimageOne_iff hm).mp hj]; exact hm)
    simp [quotCoeff_quotMonomial, hjk]

/-- Two bounded operators on `WeightedBergmanQuotient ω hω` agreeing on `quotMonomial ω hω k`
for all `k ≥ 3` are equal. -/
theorem collatzOp_unique_of_eq_on_monomials {ω : ℕ → ℝ} (hω : ∀ n, 0 < ω n)
    {T₁ T₂ : WeightedBergmanQuotient ω hω →L[ℂ] WeightedBergmanQuotient ω hω}
    (h : ∀ k ≥ 3, T₁ (quotMonomial ω hω k) = T₂ (quotMonomial ω hω k)) : T₁ = T₂ := by
  refine ContinuousLinearMap.ext_on (dense_span_quotMonomial ω hω) fun x hx ↦ ?_
  obtain ⟨⟨k, hk⟩, rfl⟩ := hx
  exact h k hk

private lemma le_two_mul_collatz (j : ℕ) : j ≤ 2 * collatz j := by
  rcases Nat.even_or_odd' j with ⟨m, rfl | rfl⟩
  · rw [collatz_two_mul]
  · rw [collatz_two_mul_add_one]; omega

/-- Disk power-series formula for the Collatz operator on `Metric.ball (0 : ℂ) 1`. -/
theorem evalDisk_collatzOp {ω : ℕ → ℝ} (hω : ∀ n, 0 < ω n) (hA : IsDiskAnalyticWeight ω)
    (hbdd : IsCollatzBoundedWeight ω) (f : WeightedBergmanQuotient ω hω)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    WeightedBergmanSpace.evalDisk ω
      (quotientEquivOrthogonal ω hω (collatzOp ω hω hbdd f) : WeightedBergmanSpace ω) z =
      ∑' j : ℕ, if 3 ≤ collatz j then quotCoeff ω hω f j * z ^ collatz j else 0 := by
  let g : ℕ → ℂ := fun j ↦ if 3 ≤ collatz j then quotCoeff ω hω f j * z ^ collatz j else 0
  have hnorm_summ : Summable fun j : ℕ ↦ ‖g j‖ := by
    by_cases hz0 : z = 0
    · subst hz0
      refine summable_of_ne_finset_zero (s := ∅) fun j _ ↦ ?_
      dsimp only [g]; split_ifs with hc
      · simp [zero_pow (by omega : collatz j ≠ 0)]
      · simp
    · set r := Real.sqrt ‖z‖
      have hr0 : 0 < r := Real.sqrt_pos.mpr (norm_pos_iff.mpr hz0)
      have hr1 : r < 1 := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_lt_sqrt (norm_nonneg z) (mem_ball_zero_iff.mp hz)
      have hdom := ((quot_summable_norm_sq_div ω hω f).add
        ((isDiskAnalyticWeight_def ω).mp hA r ⟨hr0, hr1⟩)).div_const 2
      refine hdom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun j ↦ ?_
      dsimp only [g]; split_ifs with hc
      · rw [norm_mul, norm_pow]
        have hzr : ‖z‖ ^ collatz j = r ^ (2 * collatz j) := by
          have hsqz : ‖z‖ = r ^ 2 := (Real.sq_sqrt (norm_nonneg z)).symm
          rw [hsqz, ← pow_mul]
        have hpow : r ^ (2 * collatz j) ≤ r ^ j :=
          pow_le_pow_of_le_one hr0.le hr1.le (le_two_mul_collatz j)
        have hmul : ‖quotCoeff ω hω f j‖ * ‖z‖ ^ collatz j ≤ ‖quotCoeff ω hω f j‖ * r ^ j := by
          rw [hzr]; exact mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
        have hωpos : 0 < ω j := hω j
        have hspos : Real.sqrt (ω j) ≠ 0 := (Real.sqrt_pos.mpr hωpos).ne'
        have h1 : (‖quotCoeff ω hω f j‖ / Real.sqrt (ω j)) ^ 2 =
            ‖quotCoeff ω hω f j‖ ^ 2 / ω j := by
          rw [div_pow, Real.sq_sqrt hωpos.le]
        have h2 : (Real.sqrt (ω j) * r ^ j) ^ 2 = ω j * r ^ (2 * j) := by
          rw [mul_pow, Real.sq_sqrt hωpos.le, ← pow_mul, mul_comm j 2]
        have h3 : (‖quotCoeff ω hω f j‖ / Real.sqrt (ω j)) * (Real.sqrt (ω j) * r ^ j) =
            ‖quotCoeff ω hω f j‖ * r ^ j := by field_simp [hspos]
        have hsq := sq_nonneg (‖quotCoeff ω hω f j‖ / Real.sqrt (ω j) - Real.sqrt (ω j) * r ^ j)
        linarith [sub_sq (‖quotCoeff ω hω f j‖ / Real.sqrt (ω j)) (Real.sqrt (ω j) * r ^ j)]
      · rw [norm_zero]
        exact div_nonneg (add_nonneg (div_nonneg (sq_nonneg _) (hω j).le)
          (mul_nonneg (hω j).le (pow_nonneg hr0.le _))) (by norm_num)
  have hg : Summable g := hnorm_summ.of_norm
  rw [WeightedBergmanSpace.evalDisk_def, ← (hg.hasSum.tsum_fiberwise collatz).tsum_eq]
  refine tsum_congr fun k ↦ ?_
  rw [← quotCoeff_def]
  by_cases hk : 3 ≤ k
  · rw [quotCoeff_collatzOp hω hbdd f hk, Finset.sum_mul]
    let e : (collatz ⁻¹' {k}) ≃ collatzPreimageOne k :=
      { toFun := fun j ↦ ⟨j.1, (mem_collatzPreimageOne_iff hk).mpr j.2⟩
        invFun := fun j ↦ ⟨j.1, (mem_collatzPreimageOne_iff hk).mp j.2⟩
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun _ ↦ Subtype.ext rfl }
    have hts : ∑' (b : ↑(collatz ⁻¹' {k})), g b.1 = ∑ j ∈ collatzPreimageOne k, g j := by
      calc ∑' (b : ↑(collatz ⁻¹' {k})), g b.1
          = ∑' (j : collatzPreimageOne k), g j.1 := e.tsum_eq (fun j : collatzPreimageOne k ↦ g j.1)
        _ = ∑ j ∈ collatzPreimageOne k, g j := by
          rw [tsum_fintype, Finset.sum_coe_sort]
    rw [hts]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hcj : collatz j = k := (mem_collatzPreimageOne_iff hk).mp hj
    dsimp only [g]; rw [hcj, ite_eq_left hk]
  · rw [quotCoeff_lt_three ω hω _ (Nat.lt_of_not_ge hk), zero_mul]
    have hzero : ∀ j : collatz ⁻¹' {k}, g j.1 = 0 := fun j ↦ by
      dsimp only [g]; rw [j.2, ite_eq_right hk]
    simp_rw [hzero, tsum_zero]

/-- Coefficient formula for iterates `(collatzOp ω hω hbdd ^ n) f` at `k ≥ 3`. -/
@[simp, grind =]
theorem quotCoeff_collatzOp_pow {ω : ℕ → ℝ} (hω : ∀ n, 0 < ω n) (hbdd : IsCollatzBoundedWeight ω)
    (n : ℕ) (f : WeightedBergmanQuotient ω hω) {k : ℕ} (hk : 3 ≤ k) :
    quotCoeff ω hω ((collatzOp ω hω hbdd ^ n) f) k =
      ∑ j ∈ collatzPreimage n k, quotCoeff ω hω f j := by
  induction n generalizing f k with
  | zero => simp [collatzPreimage_zero]
  | succ n ih =>
    rw [pow_succ, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ih _ hk,
      collatzPreimage_succ, Finset.sum_biUnion]
    · exact Finset.sum_congr rfl fun u hu ↦
        quotCoeff_collatzOp hω hbdd f (three_le_of_mem_collatzPreimage hk hu)
    · intro a ha b hb hne
      simpa only [collatzPreimage_one_eq] using disjoint_collatzPreimage (n := 1)
        (three_le_of_mem_collatzPreimage hk ha) (three_le_of_mem_collatzPreimage hk hb) hne

/-- Action of `collatzOp ^ n` on `quotMonomial ω hω k` for `k ≥ 3`. -/
@[simp, grind =]
theorem collatzOp_pow_quotMonomial {ω : ℕ → ℝ} (hω : ∀ n, 0 < ω n)
    (hbdd : IsCollatzBoundedWeight ω) (n : ℕ) {k : ℕ} (hk : 3 ≤ k) :
    (collatzOp ω hω hbdd ^ n) (quotMonomial ω hω k) =
      if 3 ≤ collatz^[n] k then quotMonomial ω hω (collatz^[n] k) else 0 := by
  induction n with
  | zero => simp [hk]
  | succ n ih =>
    rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ih,
      Function.iterate_succ_apply']
    by_cases h1 : 3 ≤ collatz^[n] k
    · rw [ite_eq_left h1, collatzOp_quotMonomial hω hbdd h1]
    · have h2 : ¬ 3 ≤ collatz (collatz^[n] k) := fun h ↦
        h1 (three_le_of_three_le_collatz_iterate (n := 1) h)
      rw [ite_eq_right h1, ite_eq_right h2, map_zero]

private lemma preimage_test_vector_bound {ω : ℕ → ℝ} (hω : ∀ n, 0 < ω n)
    (T : WeightedBergmanQuotient ω hω →L[ℂ] WeightedBergmanQuotient ω hω) (n : ℕ)
    (hT : ∀ f, ∀ k ≥ 3, quotCoeff ω hω (T f) k = ∑ j ∈ collatzPreimage n k, quotCoeff ω hω f j)
    {k : ℕ} (hk : 3 ≤ k) :
    ∑ j ∈ collatzPreimage n k, ω j / ω k ≤ ‖T‖ ^ 2 := by
  classical
  let f : WeightedBergmanQuotient ω hω :=
    ∑ j ∈ collatzPreimage n k, ((ω j : ℂ)) • quotMonomial ω hω j
  have hcoeff_f : ∀ m : ℕ, quotCoeff ω hω f m =
      if m ∈ collatzPreimage n k then (ω m : ℂ) else 0 := fun m ↦ by
    have hsum : ∀ s : Finset ℕ,
        quotCoeff ω hω (∑ j ∈ s, ((ω j : ℂ)) • quotMonomial ω hω j) m =
          ∑ j ∈ s, (ω j : ℂ) * (if 3 ≤ m ∧ m = j then 1 else 0) := fun s ↦ by
      induction s using Finset.induction with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, quotCoeff_add, quotCoeff_smul,
          quotCoeff_quotMonomial, ih]
    rw [hsum]; split_ifs with hm
    · rw [Finset.sum_eq_single m]
      · simp [three_le_of_mem_collatzPreimage hk hm]
      · intro j _ hjm; simp [Ne.symm hjm]
      · intro hm'; exact absurd hm hm'
    · exact Finset.sum_eq_zero fun j hj ↦ by simp [show m ≠ j from fun h ↦ hm (h ▸ hj)]
  have hnorm_f : ‖f‖ ^ 2 = ∑ j ∈ collatzPreimage n k, ω j := by
    rw [quot_norm_sq_eq_tsum ω hω f, tsum_eq_sum (s := collatzPreimage n k)]
    · exact Finset.sum_congr rfl fun j hj ↦ by
        rw [hcoeff_f j, ite_eq_left hj, Complex.norm_of_nonneg (hω j).le, sq,
          mul_div_cancel_right₀ _ (hω j).ne']
    · intro m hm; simp [hcoeff_f m, hm]
  have hTf_k : quotCoeff ω hω (T f) k = ∑ j ∈ collatzPreimage n k, (ω j : ℂ) := by
    rw [hT f k hk]; exact Finset.sum_congr rfl fun j hj ↦ by rw [hcoeff_f j, ite_eq_left hj]
  have hnorm_Tf_ge : (∑ j ∈ collatzPreimage n k, ω j) ^ 2 / ω k ≤ ‖T f‖ ^ 2 := by
    rw [quot_norm_sq_eq_tsum ω hω (T f)]
    have hsingle := (quot_summable_norm_sq_div ω hω (T f)).le_tsum k
      fun m _ ↦ div_nonneg (sq_nonneg _) (hω m).le
    rw [hTf_k, ← Complex.ofReal_sum,
      Complex.norm_of_nonneg (Finset.sum_nonneg fun j _ ↦ (hω j).le)] at hsingle
    exact hsingle
  have hcomb : (∑ j ∈ collatzPreimage n k, ω j) ^ 2 / ω k ≤
      ‖T‖ ^ 2 * ∑ j ∈ collatzPreimage n k, ω j :=
    hnorm_Tf_ge.trans ((by rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm f) 2
      : ‖T f‖ ^ 2 ≤ ‖T‖ ^ 2 * ‖f‖ ^ 2).trans_eq (by rw [hnorm_f]))
  exact le_of_mul_le_mul_right
    (by rw [← Finset.sum_div, div_mul_eq_mul_div, ← sq]; exact hcomb)
    (Finset.sum_pos (fun j _ ↦ hω j) (collatzPreimage_nonempty hk))

/-- Boundedness characterization of the Collatz operator on `WeightedBergmanQuotient ω hω`. -/
theorem prop_norm_iff_isBounded {ω : ℕ → ℝ} (hω : ∀ n, 0 < ω n) :
    (∃ T : WeightedBergmanQuotient ω hω →L[ℂ] WeightedBergmanQuotient ω hω,
      ∀ f, ∀ k ≥ 3, quotCoeff ω hω (T f) k = ∑ j ∈ collatzPreimageOne k, quotCoeff ω hω f j) ↔
      IsCollatzBoundedWeight ω := by
  constructor
  · rintro ⟨T, hT⟩; rw [isCollatzBoundedWeight_iff_bddAbove_preimageOne]; refine ⟨‖T‖ ^ 2, ?_⟩
    rintro _ ⟨⟨k, hk⟩, rfl⟩
    simpa only [collatzPreimage_one_eq] using preimage_test_vector_bound hω T 1
      (fun f m hm ↦ by rw [collatzPreimage_one_eq]; exact hT f m hm) hk
  · intro hbdd; exact ⟨collatzOp ω hω hbdd, fun f _ hk ↦ quotCoeff_collatzOp hω hbdd f hk⟩

/-- Extending the monomial Collatz action from $\mathrm{span}\{\xi^k : k \ge 3\}$ to a bounded
operator on `WeightedBergmanQuotient ω hω` is equivalent to `IsCollatzBoundedWeight ω`. -/
theorem prop_norm_iff_isBounded_on_monomials {ω : ℕ → ℝ} (hω : ∀ n, 0 < ω n) :
    (∃ T : WeightedBergmanQuotient ω hω →L[ℂ] WeightedBergmanQuotient ω hω,
      ∀ k ≥ 3, T (quotMonomial ω hω k) =
        if 3 ≤ collatz k then quotMonomial ω hω (collatz k) else 0) ↔
      IsCollatzBoundedWeight ω := by
  constructor
  · rintro ⟨T, hT⟩
    refine (prop_norm_iff_isBounded hω).mp ⟨T, fun f k hk ↦ ?_⟩
    have heq : (quotCoeffCLM ω hω k).comp T =
        ∑ j ∈ collatzPreimageOne k, quotCoeffCLM ω hω j := by
      refine ContinuousLinearMap.ext_on (dense_span_quotMonomial ω hω) fun x hx ↦ ?_
      obtain ⟨⟨m, hm⟩, rfl⟩ := hx
      simp only [ContinuousLinearMap.comp_apply, sum_apply, quotCoeffCLM_apply, hT m hm]
      by_cases hmem : m ∈ collatzPreimageOne k
      · have hcm : collatz m = k := (mem_collatzPreimageOne_iff hk).mp hmem
        rw [hcm, ite_eq_left hk, quotCoeff_quotMonomial, Finset.sum_eq_single m]
        · rw [quotCoeff_quotMonomial]; simp [hk, hm]
        · intro j _ hjm; simp [quotCoeff_quotMonomial, hjm]
        · intro hm'; exact absurd hmem hm'
      · have hcm : collatz m ≠ k := fun h ↦ hmem ((mem_collatzPreimageOne_iff hk).mpr h)
        have hL : quotCoeff ω hω
            (if 3 ≤ collatz m then quotMonomial ω hω (collatz m) else 0) k = 0 := by
          split_ifs with h3
          · rw [quotCoeff_quotMonomial]; simp [Ne.symm hcm]
          · exact quotCoeff_zero ω hω k
        rw [hL, Finset.sum_eq_zero]
        intro j hj
        have hjm : j ≠ m := fun h ↦ hmem (h ▸ hj)
        simp [quotCoeff_quotMonomial, hjm]
    simpa only [ContinuousLinearMap.comp_apply, sum_apply,
      quotCoeffCLM_apply] using DFunLike.congr_fun heq f
  · intro hbdd
    exact ⟨collatzOp ω hω hbdd, fun _ hk ↦ collatzOp_quotMonomial hω hbdd hk⟩

/-- Exact squared operator norm of `collatzOp ω hω hbdd ^ n` for every `n : ℕ`. -/
theorem prop_norm_pow_sq {ω : ℕ → ℝ} (hω : ∀ n, 0 < ω n) (hbdd : IsCollatzBoundedWeight ω)
    (n : ℕ) :
    ‖collatzOp ω hω hbdd ^ n‖ ^ 2 =
      ⨆ k : {k : ℕ // 3 ≤ k}, ∑ j ∈ collatzPreimage n k.1, ω j / ω k.1 := by
  have : Nonempty {k : ℕ // 3 ≤ k} := ⟨⟨3, le_rfl⟩⟩
  have hle_norm : ∀ k : {k : ℕ // 3 ≤ k},
      ∑ j ∈ collatzPreimage n k.1, ω j / ω k.1 ≤ ‖collatzOp ω hω hbdd ^ n‖ ^ 2 := fun ⟨k, hk⟩ ↦
    preimage_test_vector_bound hω (collatzOp ω hω hbdd ^ n) n
      (fun f _ hm ↦ quotCoeff_collatzOp_pow hω hbdd n f hm) hk
  have hbdd_n : BddAbove (Set.range fun k : {k : ℕ // 3 ≤ k} ↦
      ∑ j ∈ collatzPreimage n k.1, ω j / ω k.1) :=
    ⟨‖collatzOp ω hω hbdd ^ n‖ ^ 2, by rintro _ ⟨k, rfl⟩; exact hle_norm k⟩
  set M := ⨆ k : {k : ℕ // 3 ≤ k}, ∑ j ∈ collatzPreimage n k.1, ω j / ω k.1
  have hM0 : 0 ≤ M := le_trans (Finset.sum_nonneg fun j _ ↦ div_nonneg (hω j).le (hω 3).le)
    (le_ciSup hbdd_n ⟨3, le_rfl⟩)
  refine le_antisymm ?_ (ciSup_le hle_norm)
  have hbound : ‖collatzOp ω hω hbdd ^ n‖ ≤ Real.sqrt M := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg M) fun f ↦ ?_
    have hsq : ‖(collatzOp ω hω hbdd ^ n) f‖ ^ 2 ≤ (Real.sqrt M * ‖f‖) ^ 2 := by
      rw [quot_norm_sq_eq_tsum ω hω, mul_pow, Real.sq_sqrt hM0]
      have hts := (summable_and_tsum_le_of_preimage_bound hω f n hM0 fun k hk ↦
        le_ciSup hbdd_n ⟨k, hk⟩).2
      refine le_trans (le_of_eq (tsum_congr fun k ↦ ?_)) hts
      rw [collatzIterCoeffAction_def]; split_ifs with hk
      · rw [quotCoeff_collatzOp_pow hω hbdd n f hk]
      · rw [quotCoeff_lt_three ω hω _ (Nat.lt_of_not_ge hk)]
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp hsq
  exact (pow_le_pow_left₀ (norm_nonneg _) hbound 2).trans_eq (Real.sq_sqrt hM0)

/-- Exact squared operator norm of `collatzOp ω hω hbdd` as the maximum of the three suprema. -/
theorem prop_norm_sq {ω : ℕ → ℝ} (hω : ∀ n, 0 < ω n) (hbdd : IsCollatzBoundedWeight ω) :
    ‖collatzOp ω hω hbdd‖ ^ 2 =
      max (⨆ m : {m : ℕ // 1 ≤ m}, ω (6 * m.1) / ω (3 * m.1))
        (max (⨆ m : {m : ℕ // 1 ≤ m}, ω (6 * m.1 + 2) / ω (3 * m.1 + 1))
          (⨆ m : {m : ℕ // 1 ≤ m},
            (ω (6 * m.1 + 4) + ω (2 * m.1 + 1)) / ω (3 * m.1 + 2))) := by
  have h1 := prop_norm_pow_sq hω hbdd 1
  simp only [pow_one, collatzPreimage_one_eq] at h1
  rw [h1, iSup_preimageOne_eq_max hbdd]

/-- The classical Bergman weight satisfies `IsCollatzBoundedWeight`. -/
theorem isCollatzBoundedWeight_bergmanWeight : IsCollatzBoundedWeight bergmanWeight := by
  refine ⟨⟨2, ?_⟩, ⟨2, ?_⟩, ⟨8 / 3, ?_⟩⟩ <;>
  · rintro _ ⟨⟨m, _⟩, rfl⟩
    simp only [bergmanWeight_def, ← add_div, div_div_div_cancel_right₀ Real.pi_pos.ne']
    rw [div_le_iff₀ (by positivity)]; push_cast; linarith

/-- The geometric weight `n ↦ 4 ^ n` does not satisfy `IsCollatzBoundedWeight`. -/
theorem not_isCollatzBoundedWeight_four_pow :
    ¬ IsCollatzBoundedWeight (fun n : ℕ ↦ (4 : ℝ) ^ n) := by
  intro h
  obtain ⟨M, hM⟩ := h.1
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (max M 1 + 1) (by norm_num : (1 : ℝ) < 64)
  have hm1 : 1 ≤ m := by
    by_contra! hm0
    have hm_zero : m = 0 := by omega
    subst hm_zero
    simp only [pow_zero] at hm
    linarith [le_max_right M 1]
  have hle : (64 : ℝ) ^ m ≤ M := by
    have hmem : (4 : ℝ) ^ (6 * m) / (4 : ℝ) ^ (3 * m) ≤ M :=
      hM ⟨⟨m, hm1⟩, rfl⟩
    have hpow : (4 : ℝ) ^ (6 * m) / (4 : ℝ) ^ (3 * m) = (64 : ℝ) ^ m := by
      have : 6 * m = 3 * m + 3 * m := by omega
      rw [this, pow_add, mul_div_cancel_right₀ _ (by positivity), pow_mul]
      norm_num
    linarith
  linarith [le_max_left M 1]

/-- The Collatz operator on the classical Bergman quotient space $\mathcal{X}$. -/
def bergmanCollatzOp :
    WeightedBergmanQuotient bergmanWeight bergmanWeight_pos →L[ℂ]
      WeightedBergmanQuotient bergmanWeight bergmanWeight_pos :=
  collatzOp bergmanWeight bergmanWeight_pos isCollatzBoundedWeight_bergmanWeight

/-- Definitional expansion of `bergmanCollatzOp`. -/
theorem bergmanCollatzOp_def :
    bergmanCollatzOp =
      collatzOp bergmanWeight bergmanWeight_pos isCollatzBoundedWeight_bergmanWeight := by rfl

/-- The squared norm of the Collatz operator on the classical Bergman quotient space is `8 / 3`. -/
theorem norm_bergmanCollatzOp_sq : ‖bergmanCollatzOp‖ ^ 2 = 8 / 3 := by
  have : Nonempty {m : ℕ // 1 ≤ m} := ⟨⟨1, le_rfl⟩⟩
  rw [bergmanCollatzOp_def, prop_norm_sq bergmanWeight_pos isCollatzBoundedWeight_bergmanWeight]
  have h1 : (⨆ m : {m : ℕ // 1 ≤ m}, bergmanWeight (6 * m.1) / bergmanWeight (3 * m.1)) ≤ 2 :=
    ciSup_le fun ⟨m, _⟩ ↦ by
      simp only [bergmanWeight_def, div_div_div_cancel_right₀ Real.pi_pos.ne']
      rw [div_le_iff₀ (by positivity)]; push_cast; linarith
  have h2 : (⨆ m : {m : ℕ // 1 ≤ m},
      bergmanWeight (6 * m.1 + 2) / bergmanWeight (3 * m.1 + 1)) ≤ 2 :=
    ciSup_le fun ⟨m, _⟩ ↦ by
      simp only [bergmanWeight_def, div_div_div_cancel_right₀ Real.pi_pos.ne']
      rw [div_le_iff₀ (by positivity)]; push_cast; linarith
  have h3_le : (⨆ m : {m : ℕ // 1 ≤ m},
      (bergmanWeight (6 * m.1 + 4) + bergmanWeight (2 * m.1 + 1)) /
        bergmanWeight (3 * m.1 + 2)) ≤ 8 / 3 :=
    ciSup_le fun ⟨m, _⟩ ↦ by
      simp only [bergmanWeight_def, ← add_div, div_div_div_cancel_right₀ Real.pi_pos.ne']
      rw [div_le_iff₀ (by positivity)]; push_cast; linarith
  have h3_ge : (8 / 3 : ℝ) ≤ ⨆ m : {m : ℕ // 1 ≤ m},
      (bergmanWeight (6 * m.1 + 4) + bergmanWeight (2 * m.1 + 1)) /
        bergmanWeight (3 * m.1 + 2) := by
    have h0 := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
    have hlim : Tendsto (fun m : ℕ ↦ ((8 : ℝ) + 7 * (1 / (m : ℝ))) /
        ((3 : ℝ) + 3 * (1 / (m : ℝ)))) atTop (𝓝 (8 / 3 : ℝ)) :=
      (by simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul h0) :
        Tendsto (fun m : ℕ ↦ (8 : ℝ) + 7 * (1 / (m : ℝ))) atTop (𝓝 8)).div
      (by simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul h0) :
        Tendsto (fun m : ℕ ↦ (3 : ℝ) + 3 * (1 / (m : ℝ))) atTop (𝓝 3)) (by norm_num)
    refine le_of_tendsto hlim ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with m hm
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    refine le_trans (le_of_eq ?_) (le_ciSup isCollatzBoundedWeight_bergmanWeight.2.2 ⟨m, hm⟩)
    simp only [bergmanWeight_def, ← add_div, div_div_div_cancel_right₀ Real.pi_pos.ne']
    push_cast; field_simp; ring
  rw [le_antisymm h3_le h3_ge, max_eq_right (h2.trans (by norm_num)),
    max_eq_right (h1.trans (by norm_num))]

end CollatzOpDef

end Papers.arxiv_2303_03203
