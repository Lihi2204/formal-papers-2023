module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrei Stan, "Role of partial functionals
   in the study of variational systems", arXiv:2311.15552 (v1),
   https://arxiv.org/abs/2311.15552v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Metzler
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Topology.UniformSpace.UniformConvergence

import PaperLib.Analysis.Variational.Ekeland
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Topology.Algebra.InfiniteSum.Real
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative
import TauCeti.Topology.MetricSpace.Ekeland

/-!
# Variational and Nonnegative Matrix Preliminaries for Partial Functionals

This module formalizes the metric/Banach variational preliminaries and the theory of entrywise
nonnegative matrices convergent to zero from `arXiv:2311.15552v1` under standard Lean axioms:

1. **Weak Ekeland variational principle and smooth Banach consequences**:
   - `ekeland_weak_ereal`: weak form of Ekeland's variational principle on a complete metric space
     for proper, bounded-below, lower semicontinuous `EReal`-valued functionals.
   - `ekeland_weak_real`: specialization to real-valued functionals on nonempty complete metric
     spaces.
   - `exists_approxInf_and_norm_fderiv_le`, `exists_approxSup_and_norm_fderiv_le`: existence of
     approximate infimum and approximate supremum points with Fréchet derivative norm at most `ε`
     on real Banach spaces.
2. **Entrywise nonnegative matrices convergent to zero and uniform vector iteration**:
   - `IsConvergentToZero`: power convergence `M ^ k → 0` as `k → ∞`, together with Neumann-series
     invertibility and infinite-sum representation (`inv_one_sub_eq_tsum_pow_of_isConvergentToZero`)
     and entrywise comparison monotonicity (`IsConvergentToZero.mono`).
   - `isConvergentToZero_iff_isUnit_one_sub_and_inv_nonneg`,
     `isConvergentToZero_iff_spectralRadius_lt_one`: Berman--Plemmons characterizations via
     nonnegative invertibility of `1 - M` and complex spectral radius `< 1`.
   - `isConvergentToZero_fin_two_iff`,
     `one_sub_diag_zero_sub_div_pos_of_isConvergentToZero`,
     `one_sub_diag_one_sub_div_pos_of_isConvergentToZero`: explicit `2 × 2` determinant-trace
     criterion and Schur-complement positivity bounds.
   - `isConvergentToZero_inv_one_sub_mul_of_add`: Varga regular-splitting convergence of
     `(1 - L)⁻¹ * U` when `L, U` are entrywise nonnegative and `L + U` converges to zero.
   - `tendstoUniformly_zero_of_le_mulVec_add_ge_one`, `tendstoUniformly_zero_of_le_mulVec_add`:
     parameter-uniform convergence `x_{k,p} → 0` for nonnegative vector sequences satisfying
     `x_{k,p} ≤ A *ᵥ x_{k-1,p} + y_{k,p}` with `A` convergent to zero and `y_{k,p} → 0` uniformly.

## Main declarations

- `Papers.arxiv_2311_15552.ekeland_weak_ereal`
- `Papers.arxiv_2311_15552.ekeland_weak_real`
- `Papers.arxiv_2311_15552.exists_approxInf_and_norm_fderiv_le`
- `Papers.arxiv_2311_15552.exists_approxSup_and_norm_fderiv_le`
- `Papers.arxiv_2311_15552.IsConvergentToZero`
- `Papers.arxiv_2311_15552.isConvergentToZero_iff_isUnit_one_sub_and_inv_nonneg`
- `Papers.arxiv_2311_15552.isConvergentToZero_iff_spectralRadius_lt_one`
- `Papers.arxiv_2311_15552.inv_one_sub_eq_tsum_pow_of_isConvergentToZero`
- `Papers.arxiv_2311_15552.IsConvergentToZero.mono`
- `Papers.arxiv_2311_15552.isConvergentToZero_fin_two_iff`
- `Papers.arxiv_2311_15552.isConvergentToZero_inv_one_sub_mul_of_add`
- `Papers.arxiv_2311_15552.tendstoUniformly_zero_of_le_mulVec_add_ge_one`
- `Papers.arxiv_2311_15552.tendstoUniformly_zero_of_le_mulVec_add`

## Source correspondence

Read against `elsarticle-template-harv.tex` (`arXiv:2311.15552v1`):

- Subsection 1.1, Lemma 1.1 (, lines 197--210):
  `ekeland_weak_ereal`, `ekeland_weak_real`, `exists_approxInf_and_norm_fderiv_le`,
  `exists_approxSup_and_norm_fderiv_le`.
- Subsection 1.3 (lines 237--241):
  `IsConvergentToZero`, `isConvergentToZero_def`, `isConvergentToZero_iff`,
  `isConvergentToZero_iff_isUnit_one_sub_and_inv_nonneg`,
  `isConvergentToZero_iff_spectralRadius_lt_one`,
  `inv_one_sub_eq_tsum_pow_of_isConvergentToZero`, `IsConvergentToZero.mono`,
  `isConvergentToZero_fin_two_iff`, `one_sub_diag_zero_sub_div_pos_of_isConvergentToZero`,
  `one_sub_diag_one_sub_div_pos_of_isConvergentToZero`,
  `isConvergentToZero_inv_one_sub_mul_of_add`.
- Subsection 1.3, Lemma 1.2 (, lines 242--259):
  `tendstoUniformly_zero_of_le_mulVec_add_ge_one`, `tendstoUniformly_zero_of_le_mulVec_add`.

## Formalization Notes

None.
-/

public section

open Filter Set Topology
open scoped ENNReal Matrix NNReal

namespace Papers.arxiv_2311_15552

/-! ### Weak Ekeland variational principle and Banach derivative bounds -/

section Ekeland

/-- **Weak Ekeland variational principle for proper extended-real functionals.** Let `X` be a
complete metric space and `Φ : X → EReal` be lower semicontinuous, bounded below by a real
constant, and proper (`∃ x₀, Φ x₀ < ⊤`). For every `ε > 0`, there exists `u_ε : X` such that
`Φ u_ε ≤ sInf (Set.range Φ) + ε` and `Φ u_ε ≤ Φ u + ε * dist u u_ε` for all `u : X`. -/
theorem ekeland_weak_ereal {X : Type*} [MetricSpace X] [CompleteSpace X] {Φ : X → EReal}
    (hΦ : LowerSemicontinuous Φ) (hbdd : ∃ b : ℝ, ∀ x : X, (b : EReal) ≤ Φ x)
    (hprop : ∃ x₀ : X, Φ x₀ < ⊤) {ε : ℝ} (hε : 0 < ε) :
    ∃ u_ε : X, Φ u_ε ≤ sInf (Set.range Φ) + (ε : EReal) ∧
      ∀ u : X, Φ u_ε ≤ Φ u + ((ε * dist u u_ε : ℝ) : EReal) := by
  obtain ⟨b, hb⟩ := hbdd
  obtain ⟨x₀, hx₀_top⟩ := hprop
  set m : EReal := sInf (range Φ)
  have hm_ge : (b : EReal) ≤ m := le_sInf (forall_mem_range.mpr hb)
  have hm_lt_top : m < ⊤ := (sInf_le (mem_range_self x₀)).trans_lt hx₀_top
  have hm_ne_bot : m ≠ ⊥ := (EReal.bot_lt_coe b).trans_le hm_ge |>.ne'
  have hm_eq : ((m.toReal : ℝ) : EReal) = m := EReal.coe_toReal hm_lt_top.ne hm_ne_bot
  have hm_lt : m < m + (ε : EReal) := by
    rw [← hm_eq, ← EReal.coe_add]
    exact EReal.coe_lt_coe_iff.mpr (lt_add_of_pos_right m.toReal hε)
  obtain ⟨_, ⟨x_ε, rfl⟩, hx_ε_lt⟩ := sInf_lt_iff.mp hm_lt
  have hx_ε_le : Φ x_ε ≤ m + (ε : EReal) := hx_ε_lt.le
  have hx_ε_top : Φ x_ε < ⊤ := by
    refine hx_ε_lt.trans_le ?_
    rw [← hm_eq, ← EReal.coe_add]
    exact le_top
  let S : Set X := {x : X | Φ x ≤ Φ x_ε}
  have hS_closed : IsClosed S := hΦ.isClosed_preimage (Φ x_ε)
  have : CompleteSpace S := hS_closed.isComplete.completeSpace_coe
  have hS_coe (s : S) : (((Φ s.1).toReal : ℝ) : EReal) = Φ s.1 := by
    refine EReal.coe_toReal ?_ ?_
    · exact (s.2.trans_lt hx_ε_top).ne
    · exact ((EReal.bot_lt_coe b).trans_le (hb s.1)).ne'
  let φ : S → ℝ := fun s ↦ (Φ s.1).toReal
  have hφ_lsc : LowerSemicontinuous φ := by
    rw [lowerSemicontinuous_iff_isOpen_preimage]
    intro a
    have hpre : φ ⁻¹' Ioi a = (fun s : S ↦ Φ s.1) ⁻¹' Ioi (a : EReal) := by
      ext s
      simp only [mem_preimage, mem_Ioi, φ]
      rw [← EReal.coe_lt_coe_iff, hS_coe s]
    rw [hpre]
    exact (hΦ.comp continuous_subtype_val).isOpen_preimage (a : EReal)
  have hφ_bdd : BddBelow (range φ) := by
    refine ⟨b, forall_mem_range.mpr fun s ↦ ?_⟩
    rw [← EReal.coe_le_coe_iff]
    exact (hb s.1).trans_eq (hS_coe s).symm
  have hx_ε_mem : x_ε ∈ S := by simp [S]
  obtain ⟨u_s, hle_s, hstrict_s⟩ :=
    hφ_lsc.exists_add_mul_dist_le_and_lt_add_mul_dist hφ_bdd hε ⟨x_ε, hx_ε_mem⟩
  have hu_le_xε : Φ u_s.1 ≤ Φ x_ε := u_s.2
  refine ⟨u_s.1, hu_le_xε.trans hx_ε_le, fun u ↦ ?_⟩
  have hdist_nonneg : (0 : EReal) ≤ ((ε * dist u u_s.1 : ℝ) : EReal) := by
    exact_mod_cast mul_nonneg hε.le dist_nonneg
  by_cases huS : u ∈ S
  · by_cases heq : (⟨u, huS⟩ : S) = u_s
    · have hu_eq : u = u_s.1 := congrArg Subtype.val heq
      subst hu_eq
      simp
    · have hlt := (hstrict_s ⟨u, huS⟩ heq).le
      rw [Subtype.dist_eq] at hlt
      have hcoe : (φ u_s : EReal) ≤ ((φ ⟨u, huS⟩ + ε * dist u u_s.1 : ℝ) : EReal) :=
        EReal.coe_le_coe_iff.mpr hlt
      rw [EReal.coe_add, hS_coe u_s, hS_coe ⟨u, huS⟩] at hcoe
      exact hcoe
  · have hgt : Φ x_ε < Φ u := not_le.mp huS
    have hu_le : Φ u_s.1 ≤ Φ u := hu_le_xε.trans hgt.le
    exact hu_le.trans (le_add_of_nonneg_right hdist_nonneg)

/-- **Weak Ekeland variational principle for real-valued functionals.** On a nonempty complete
metric space `X`, every lower semicontinuous bounded-below functional `Φ : X → ℝ` admits for each
`ε > 0` a point `u_ε : X` with `Φ u_ε ≤ (⨅ x, Φ x) + ε` and `Φ u_ε ≤ Φ u + ε * dist u u_ε` for all
`u : X`. -/
theorem ekeland_weak_real {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    {Φ : X → ℝ} (hΦ : LowerSemicontinuous Φ) (hbdd : BddBelow (Set.range Φ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ u_ε : X, Φ u_ε ≤ (⨅ x, Φ x) + ε ∧ ∀ u : X, Φ u_ε ≤ Φ u + ε * dist u u_ε := by
  obtain ⟨x₀, hx₀, -⟩ := TauCeti.exists_isApproxMin hbdd hε
  obtain ⟨u_ε, hle, hstrict⟩ := hΦ.exists_add_mul_dist_le_and_lt_add_mul_dist hbdd hε x₀
  have hnn : 0 ≤ ε * dist u_ε x₀ := mul_nonneg hε.le dist_nonneg
  refine ⟨u_ε, (by linarith : Φ u_ε ≤ Φ x₀).trans hx₀, fun u ↦ ?_⟩
  by_cases hu : u = u_ε
  · subst hu; simp
  · exact (hstrict u hu).le

/-- **Smooth Banach approximate-infimum principle.** For every everywhere Fréchet differentiable
bounded-below functional `Φ : E → ℝ` on a real Banach space `E` and every `ε > 0`, there exists
`u_ε : E` such that `Φ u_ε ≤ (⨅ u, Φ u) + ε` and `‖fderiv ℝ Φ u_ε‖ ≤ ε`. -/
theorem exists_approxInf_and_norm_fderiv_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {Φ : E → ℝ} (hΦ : Differentiable ℝ Φ)
    (hbdd : BddBelow (Set.range Φ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ u_ε : E, Φ u_ε ≤ (⨅ u, Φ u) + ε ∧ ‖fderiv ℝ Φ u_ε‖ ≤ ε := by
  obtain ⟨u_ε, hval, hdist⟩ := ekeland_weak_real hΦ.continuous.lowerSemicontinuous hbdd hε
  exact ⟨u_ε, hval,
    TauCeti.norm_fderiv_le_of_forall_ne_le_add_mul_dist (hΦ u_ε) hε.le fun z _ ↦ hdist z⟩

/-- **Smooth Banach approximate-supremum principle.** For every everywhere Fréchet differentiable
bounded-above functional `Φ : E → ℝ` on a real Banach space `E` and every `ε > 0`, there exists
`v_ε : E` such that `(⨆ u, Φ u) - ε ≤ Φ v_ε` and `‖fderiv ℝ Φ v_ε‖ ≤ ε`. -/
theorem exists_approxSup_and_norm_fderiv_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {Φ : E → ℝ} (hΦ : Differentiable ℝ Φ)
    (hbdd : BddAbove (Set.range Φ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ v_ε : E, (⨆ u, Φ u) - ε ≤ Φ v_ε ∧ ‖fderiv ℝ Φ v_ε‖ ≤ ε := by
  obtain ⟨B, hB⟩ := hbdd
  have hbdd_neg : BddBelow (Set.range (-Φ)) :=
    ⟨-B, forall_mem_range.mpr fun u ↦ neg_le_neg (hB (mem_range_self u))⟩
  obtain ⟨v_ε, hval, hdf⟩ := exists_approxInf_and_norm_fderiv_le hΦ.neg hbdd_neg hε
  simp only [Pi.neg_apply] at hval
  have hsup : ⨆ u, Φ u ≤ Φ v_ε + ε := by
    refine ciSup_le fun u ↦ ?_
    have hinf_le : (⨅ w : E, (-Φ) w) ≤ -Φ u := ciInf_le hbdd_neg u
    simp only [Pi.neg_apply] at hinf_le
    linarith
  rw [fderiv_neg, norm_neg] at hdf
  exact ⟨v_ε, by linarith, hdf⟩

end Ekeland

/-! ### Entrywise nonnegative matrices convergent to zero and Berman--Plemmons criteria -/

section ConvergentMatrices

/-- A real square matrix `M` is **convergent to zero** if its powers `M ^ k` tend to `0` as
`k → ∞`. -/
@[expose]
def IsConvergentToZero {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℝ) : Prop :=
  Filter.Tendsto (fun k : ℕ ↦ M ^ k) Filter.atTop (nhds 0)

/-- Definitional equality expanding `IsConvergentToZero M`. -/
theorem isConvergentToZero_def {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℝ) :
    IsConvergentToZero M = Filter.Tendsto (fun k : ℕ ↦ M ^ k) Filter.atTop (nhds 0) :=
  rfl

/-- Simp characterization of `IsConvergentToZero M` via `M ^ k → 0`. -/
@[simp, grind =]
theorem isConvergentToZero_iff {n : Type*} [Fintype n] [DecidableEq n] {M : Matrix n n ℝ} :
    IsConvergentToZero M ↔ Filter.Tendsto (fun k : ℕ ↦ M ^ k) Filter.atTop (nhds 0) :=
  Iff.rfl

/-- Entrywise characterization of `IsConvergentToZero`: `M ^ k → 0` if and only if every entry
`(M ^ k) i j` tends to `0` as `k → ∞`. -/
theorem isConvergentToZero_iff_forall_entry {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} :
    IsConvergentToZero M ↔
      ∀ i j : n, Filter.Tendsto (fun k : ℕ ↦ (M ^ k) i j) Filter.atTop (nhds 0) := by
  rw [isConvergentToZero_iff]
  refine ⟨fun h i j ↦ ?_, fun h ↦ tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ h i j⟩
  have hij := ((continuous_apply_apply i j).tendsto (0 : Matrix n n ℝ)).comp h
  rw [Matrix.zero_apply] at hij
  exact hij.congr fun _ ↦ rfl

/-- The zero matrix is convergent to zero. -/
theorem isConvergentToZero_zero {n : Type*} [Fintype n] [DecidableEq n] :
    IsConvergentToZero (0 : Matrix n n ℝ) := by
  rw [isConvergentToZero_iff]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  exact (zero_pow (Nat.one_le_iff_ne_zero.mp hk)).symm

private lemma pow_entry_le_of_entrywise_le {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℝ} (hA : A.IsEntrywiseNonneg) (hAB : ∀ i j, A i j ≤ B i j) :
    ∀ (k : ℕ) (i j : n), (A ^ k) i j ≤ (B ^ k) i j
  | 0, i, j => by simp
  | k + 1, i, j => by
      rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
      refine Finset.sum_le_sum fun l _ ↦ ?_
      have hAk_nn : 0 ≤ (A ^ k) i l := (hA.pow k) i l
      have hBk_nn : 0 ≤ (B ^ k) i l := hAk_nn.trans (pow_entry_le_of_entrywise_le hA hAB k i l)
      exact mul_le_mul (pow_entry_le_of_entrywise_le hA hAB k i l) (hAB l j) (hA l j) hBk_nn

/-- **Entrywise comparison monotonicity for `IsConvergentToZero`.** If `0 ≤ A ≤ B` entrywise and
`B` is convergent to zero, then `A` is convergent to zero. -/
theorem IsConvergentToZero.mono {n : Type*} [Fintype n] [DecidableEq n] {A B : Matrix n n ℝ}
    (hA : A.IsEntrywiseNonneg) (hAB : ∀ i j, A i j ≤ B i j) (hB : IsConvergentToZero B) :
    IsConvergentToZero A := by
  rw [isConvergentToZero_iff_forall_entry] at hB ⊢
  intro i j
  exact squeeze_zero (fun k ↦ (hA.pow k) i j) (fun k ↦ pow_entry_le_of_entrywise_le hA hAB k i j)
    (hB i j)

private lemma mul_one_sub_geom_sum {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℝ) :
    ∀ k : ℕ, (∑ i ∈ Finset.range k, M ^ i) * (1 - M) = 1 - M ^ k
  | 0 => by simp
  | k + 1 => by
      rw [Finset.sum_range_succ, add_mul, mul_one_sub_geom_sum M k, mul_sub, Matrix.mul_one,
        ← pow_succ]
      abel

private lemma one_sub_mul_geom_sum {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℝ) :
    ∀ k : ℕ, (1 - M) * (∑ i ∈ Finset.range k, M ^ i) = 1 - M ^ k
  | 0 => by simp
  | k + 1 => by
      rw [Finset.sum_range_succ, mul_add, one_sub_mul_geom_sum M k, sub_mul, Matrix.one_mul,
        ← pow_succ']
      abel

/-- If `M` is convergent to zero, then `1 - M` is a unit. -/
theorem IsConvergentToZero.isUnit_one_sub {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hconv : IsConvergentToZero M) : IsUnit (1 - M) := by
  open scoped Matrix.Norms.Operator in
  have hnorm : Tendsto (fun k : ℕ ↦ ‖M ^ k‖) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp hconv
  obtain ⟨N, hN⟩ := (hnorm.eventually (gt_mem_nhds zero_lt_one)).exists
  have hunitN : IsUnit (1 - M ^ N) := Matrix.isUnit_one_sub_of_norm_lt_one hN
  have hdet : IsUnit (1 - M ^ N).det := (Matrix.isUnit_iff_isUnit_det _).mp hunitN
  rw [← one_sub_mul_geom_sum M N, Matrix.det_mul] at hdet
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_of_mul_isUnit_left hdet)

/-- **Neumann series summability and `(1 - M)⁻¹` representation** for an entrywise nonnegative
matrix `M` convergent to zero. -/
theorem inv_one_sub_eq_tsum_pow_of_isConvergentToZero {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.IsEntrywiseNonneg) (hconv : IsConvergentToZero M) :
    Summable (fun k : ℕ ↦ M ^ k) ∧ (1 - M)⁻¹ = ∑' k : ℕ, M ^ k := by
  have hunit : IsUnit (1 - M) := hconv.isUnit_one_sub
  have hdet : IsUnit (1 - M).det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have hpart (k : ℕ) : ∑ i ∈ Finset.range k, M ^ i = (1 - M ^ k) * (1 - M)⁻¹ := by
    have hmul := congrArg (· * (1 - M)⁻¹) (mul_one_sub_geom_sum M k)
    simpa only [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one] using hmul
  have hlim : Tendsto (fun k : ℕ ↦ ∑ i ∈ Finset.range k, M ^ i) atTop (𝓝 ((1 - M)⁻¹)) := by
    have h1 : Tendsto (fun k : ℕ ↦ 1 - M ^ k) atTop (𝓝 (1 - (0 : Matrix n n ℝ))) :=
      tendsto_const_nhds.sub hconv
    have hcont : Continuous fun A : Matrix n n ℝ ↦ A * (1 - M)⁻¹ :=
      continuous_id.matrix_mul continuous_const
    have h2 : Tendsto (fun k : ℕ ↦ (1 - M ^ k) * (1 - M)⁻¹) atTop
        (𝓝 ((1 - (0 : Matrix n n ℝ)) * (1 - M)⁻¹)) := by
      simpa [Function.comp_def] using (hcont.tendsto (1 - 0)).comp h1
    rw [sub_zero, Matrix.one_mul] at h2
    exact h2.congr fun k ↦ (hpart k).symm
  have hinv_nn : ((1 - M)⁻¹).IsEntrywiseNonneg :=
    Matrix.isEntrywiseNonneg_of_tendsto hlim <|
      Eventually.of_forall fun k ↦ Matrix.isEntrywiseNonneg_sum fun i _ ↦ hM.pow i
  have hsum_entry (a b : n) : Summable (fun i : ℕ ↦ (M ^ i) a b) := by
    refine summable_of_sum_range_le (fun i ↦ (hM.pow i) a b) (c := (1 - M)⁻¹ a b) fun k ↦ ?_
    have heq := congrFun (congrFun (hpart k) a) b
    rw [Matrix.sum_apply] at heq
    have hprod_nn : 0 ≤ (M ^ k * (1 - M)⁻¹) a b := ((hM.pow k).mul hinv_nn) a b
    have hsub : ((1 - M ^ k) * (1 - M)⁻¹) a b = (1 - M)⁻¹ a b - (M ^ k * (1 - M)⁻¹) a b := by
      rw [sub_mul, Matrix.one_mul, Matrix.sub_apply]
    linarith
  have hsum_mat : Summable (fun i : ℕ ↦ M ^ i) :=
    Pi.summable.mpr fun a ↦ Pi.summable.mpr fun b ↦ hsum_entry a b
  have htsum_lim : Tendsto (fun k : ℕ ↦ ∑ i ∈ Finset.range k, M ^ i) atTop
      (𝓝 (∑' i : ℕ, M ^ i)) :=
    hsum_mat.hasSum.tendsto_sum_nat
  exact ⟨hsum_mat, tendsto_nhds_unique hlim htsum_lim⟩

/-- **Berman--Plemmons inverse-positivity characterization.** An entrywise nonnegative real square
matrix `M` is convergent to zero if and only if `1 - M` is invertible and `(1 - M)⁻¹` is entrywise
nonnegative. -/
theorem isConvergentToZero_iff_isUnit_one_sub_and_inv_nonneg {n : Type*} [Fintype n]
    [DecidableEq n] {M : Matrix n n ℝ} (hM : M.IsEntrywiseNonneg) :
    IsConvergentToZero M ↔ IsUnit (1 - M) ∧ ((1 - M)⁻¹).IsEntrywiseNonneg := by
  refine ⟨fun hconv ↦ ?_, fun ⟨hunit, hinv_nn⟩ ↦ ?_⟩
  · obtain ⟨hsum, hinv_eq⟩ := inv_one_sub_eq_tsum_pow_of_isConvergentToZero hM hconv
    exact ⟨hconv.isUnit_one_sub, hinv_eq ▸ Matrix.isEntrywiseNonneg_tsum hsum hM.pow⟩
  · have hdet : IsUnit (1 - M).det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
    rw [isConvergentToZero_iff_forall_entry]
    intro a b
    have hsum : Summable (fun i : ℕ ↦ (M ^ i) a b) := by
      refine summable_of_sum_range_le (fun i ↦ (hM.pow i) a b) (c := (1 - M)⁻¹ a b) fun k ↦ ?_
      have hmul := congrArg (· * (1 - M)⁻¹) (mul_one_sub_geom_sum M k)
      simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one] at hmul
      have heq := congrFun (congrFun hmul a) b
      rw [Matrix.sum_apply, sub_mul, Matrix.one_mul, Matrix.sub_apply] at heq
      have hprod_nn : 0 ≤ (M ^ k * (1 - M)⁻¹) a b := ((hM.pow k).mul hinv_nn) a b
      linarith
    exact hsum.tendsto_atTop_zero

private lemma map_ofReal_pow {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℝ) :
    ∀ k : ℕ, (M.map Complex.ofReal) ^ k = (M ^ k).map Complex.ofReal
  | 0 => by
      ext i j
      by_cases hij : i = j <;> simp [hij]
  | k + 1 => by
      rw [pow_succ, pow_succ, map_ofReal_pow M k]
      ext i j
      simp [Matrix.mul_apply]

private lemma linfty_opNNNorm_map_ofReal {n : Type*} [Fintype n] (A : Matrix n n ℝ) :
    (open scoped Matrix.Norms.Operator in ‖A.map Complex.ofReal‖₊) =
      (open scoped Matrix.Norms.Operator in ‖A‖₊) := by
  open scoped Matrix.Norms.Operator in
  simp [Matrix.linfty_opNNNorm_def]

private lemma pow_mulVec_smul {n : Type*} [Fintype n] [DecidableEq n] {M : Matrix n n ℝ}
    {v : n → ℝ} {r : ℝ} (hMv : M *ᵥ v = r • v) :
    ∀ k : ℕ, (M ^ k) *ᵥ v = (r ^ k) • v
  | 0 => by simp
  | k + 1 => by
      rw [pow_succ', ← Matrix.mulVec_mulVec, pow_mulVec_smul hMv k, Matrix.mulVec_smul, hMv,
        smul_smul, pow_succ]

private lemma tendsto_pow_zero_of_norm_pow_lt_one {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] {M : Matrix n n ℝ} {N : ℕ} (hN_pos : 0 < N)
    (hN_norm : (open scoped Matrix.Norms.Operator in ‖M ^ N‖) < 1) :
    IsConvergentToZero M := by
  open scoped Matrix.Norms.Operator in
  rw [isConvergentToZero_iff]
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  set r : ℝ := ‖M ^ N‖
  have hr_nn : 0 ≤ r := norm_nonneg (M ^ N)
  set C : ℝ := ∑ j ∈ Finset.range N, ‖M ^ j‖ + 1
  have hC_pos : 0 < C := by
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.range N, ‖M ^ j‖ := Finset.sum_nonneg fun j _ ↦ norm_nonneg _
    linarith
  have hbound (k : ℕ) : ‖M ^ k‖ ≤ C * r ^ (k / N) := by
    have hdiv : k = N * (k / N) + k % N := (Nat.div_add_mod k N).symm
    have hmod_mem : k % N ∈ Finset.range N := Finset.mem_range.mpr (Nat.mod_lt k hN_pos)
    have hrem_le : ‖M ^ (k % N)‖ ≤ C := by
      have hle_sum : ‖M ^ (k % N)‖ ≤ ∑ j ∈ Finset.range N, ‖M ^ j‖ :=
        Finset.single_le_sum (fun j _ ↦ norm_nonneg _) hmod_mem
      linarith
    have hMk : M ^ k = (M ^ N) ^ (k / N) * M ^ (k % N) := by
      conv_lhs => rw [hdiv]
      rw [pow_add, pow_mul]
    calc ‖M ^ k‖ = ‖(M ^ N) ^ (k / N) * M ^ (k % N)‖ := congrArg norm hMk
      _ ≤ ‖(M ^ N) ^ (k / N)‖ * ‖M ^ (k % N)‖ := norm_mul_le _ _
      _ ≤ r ^ (k / N) * C :=
        mul_le_mul (norm_pow_le (M ^ N) (k / N)) hrem_le (norm_nonneg _) (pow_nonneg hr_nn _)
      _ = C * r ^ (k / N) := mul_comm _ _
  have hdiv_atTop : Tendsto (fun k : ℕ ↦ k / N) atTop atTop :=
    tendsto_atTop.mpr fun b ↦ eventually_atTop.mpr
      ⟨N * b, fun k hk ↦ (Nat.le_div_iff_mul_le hN_pos).mpr (by linarith)⟩
  have hr_lim : Tendsto (fun k : ℕ ↦ C * r ^ (k / N)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hr_nn hN_norm).comp hdiv_atTop).const_mul C
  exact squeeze_zero (fun k ↦ norm_nonneg (M ^ k)) hbound hr_lim

/-- **Berman--Plemmons spectral-radius characterization.** An entrywise nonnegative real square
matrix `M` is convergent to zero if and only if the complex spectral radius of
`M.map Complex.ofReal` is strictly less than `1`. -/
theorem isConvergentToZero_iff_spectralRadius_lt_one {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.IsEntrywiseNonneg) :
    IsConvergentToZero M ↔ spectralRadius ℂ (M.map Complex.ofReal) < 1 := by
  rcases isEmpty_or_nonempty n with hempty | hne
  · refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
    · rw [Subsingleton.elim (M.map Complex.ofReal) 0, spectrum.spectralRadius_zero]
      exact zero_lt_one
    · rw [isConvergentToZero_iff]
      exact tendsto_const_nhds.congr fun k ↦ Subsingleton.elim 0 (M ^ k)
  · refine ⟨fun hconv ↦ ?_, fun hρ ↦ ?_⟩
    · obtain ⟨r, -, hρ_eq, v, -, hv_ne, hMv⟩ := Matrix.exists_mulVec_eq_smul_of_nonneg hM
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv_ne
      have hpow_lim : Tendsto (fun k : ℕ ↦ ((M ^ k) *ᵥ v) i₀) atTop (𝓝 0) := by
        have hcont : Continuous fun A : Matrix n n ℝ ↦ (A *ᵥ v) i₀ :=
          (continuous_apply i₀).comp (continuous_id.matrix_mulVec continuous_const)
        simpa [Function.comp_def] using (hcont.tendsto 0).comp hconv
      have hrk_v : Tendsto (fun k : ℕ ↦ r ^ k * v i₀) atTop (𝓝 0) :=
        hpow_lim.congr fun k ↦ by simp [pow_mulVec_smul hMv k]
      have hrk : Tendsto (fun k : ℕ ↦ r ^ k) atTop (𝓝 0) := by
        have hmul := hrk_v.mul_const (v i₀)⁻¹
        simpa [mul_assoc, mul_inv_cancel₀ hi₀] using hmul
      have hr_lt : r < 1 := by
        by_contra! hr_ge
        have h1_le : (1 : ℝ) ≤ 0 := ge_of_tendsto' hrk fun k ↦ one_le_pow₀ hr_ge
        linarith
      rw [hρ_eq]
      exact ENNReal.ofReal_lt_one.mpr hr_lt
    · open scoped Matrix.Norms.Operator in
      set Mc : Matrix n n ℂ := M.map Complex.ofReal
      have hgelf := spectrum.pow_nnNorm_pow_one_div_tendsto_nhds_spectralRadius Mc
      have hev := (hgelf.eventually (gt_mem_nhds hρ)).and (eventually_ge_atTop 1)
      obtain ⟨N, hN_rpow, hN_ge⟩ := hev.exists
      have hN_pos : 0 < N := Nat.succ_le_iff.mp hN_ge
      have hN_nnnorm : (‖Mc ^ N‖₊ : ℝ≥0∞) < 1 := by
        by_contra! hge
        have hle : (1 : ℝ≥0∞) ≤ (‖Mc ^ N‖₊ : ℝ≥0∞) ^ (1 / (N : ℝ)) := by
          have hexp_nn : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
          simpa using ENNReal.rpow_le_rpow hge hexp_nn
        exact not_lt_of_ge hle hN_rpow
      have hN_real : ‖M ^ N‖ < 1 := by
        have h1 : ‖Mc ^ N‖₊ < 1 := by exact_mod_cast hN_nnnorm
        rw [map_ofReal_pow M N, linfty_opNNNorm_map_ofReal] at h1
        exact_mod_cast h1
      exact tendsto_pow_zero_of_norm_pow_lt_one hN_pos hN_real

/-! ### Explicit `2 × 2` convergence criterion and Varga regular splitting -/

/-- **Explicit `2 × 2` convergence-to-zero criterion.** An entrywise nonnegative matrix
`M : Matrix (Fin 2) (Fin 2) ℝ` is convergent to zero if and only if `M 0 0 < 1`, `M 1 1 < 1`, and
`M 0 1 * M 1 0 < (1 - M 0 0) * (1 - M 1 1)`. -/
theorem isConvergentToZero_fin_two_iff {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : M.IsEntrywiseNonneg) :
    IsConvergentToZero M ↔
      M 0 0 < 1 ∧ M 1 1 < 1 ∧ M 0 1 * M 1 0 < (1 - M 0 0) * (1 - M 1 1) := by
  rw [isConvergentToZero_iff_isUnit_one_sub_and_inv_nonneg hM]
  set A : Matrix (Fin 2) (Fin 2) ℝ := 1 - M
  set d : ℝ := (1 - M 0 0) * (1 - M 1 1) - M 0 1 * M 1 0
  have hdet_eq : A.det = d := by
    rw [Matrix.det_fin_two]
    simp only [A, d, Matrix.sub_apply, Matrix.one_apply_eq]
    have h01 : (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 0 := Matrix.one_apply_ne (by decide)
    have h10 : (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 := Matrix.one_apply_ne (by decide)
    rw [h01, h10]
    ring
  let B : Matrix (Fin 2) (Fin 2) ℝ := d⁻¹ • Matrix.of ![![1 - M 1 1, M 0 1], ![M 1 0, 1 - M 0 0]]
  have hinv_eq (hd : d ≠ 0) : A⁻¹ = B := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, B, Matrix.mul_apply, Fin.sum_univ_two] <;>
      · field_simp [hd]; ring
  have h01_nn : 0 ≤ M 0 1 := hM 0 1
  have h10_nn : 0 ≤ M 1 0 := hM 1 0
  refine ⟨fun ⟨hunit, hinv_nn⟩ ↦ ?_, fun ⟨h00, h11, hdet_pos⟩ ↦ ?_⟩
  · have hd_ne : d ≠ 0 := by
      have hu := (Matrix.isUnit_iff_isUnit_det A).mp hunit
      rw [hdet_eq, isUnit_iff_ne_zero] at hu
      exact hu
    rw [hinv_eq hd_ne] at hinv_nn
    have hb00 : 0 ≤ d⁻¹ * (1 - M 1 1) := by simpa [B] using hinv_nn 0 0
    have hb01 : 0 ≤ d⁻¹ * M 0 1 := by simpa [B] using hinv_nn 0 1
    have hb11 : 0 ≤ d⁻¹ * (1 - M 0 0) := by simpa [B] using hinv_nn 1 1
    have hd_pos : 0 < d := by
      rcases lt_or_gt_of_ne hd_ne with hd_neg | hd_pos
      · have hdinv_neg : d⁻¹ < 0 := inv_lt_zero.mpr hd_neg
        have hm01_zero : M 0 1 = 0 := by nlinarith
        have h11_le : 1 - M 1 1 ≤ 0 := by nlinarith
        have h00_le : 1 - M 0 0 ≤ 0 := by nlinarith
        have hd_ge : 0 ≤ d := by
          simp only [d, hm01_zero, zero_mul, sub_zero]
          nlinarith
        linarith
      · exact hd_pos
    have hdinv_pos : 0 < d⁻¹ := inv_pos.mpr hd_pos
    have h00_le : 0 ≤ 1 - M 0 0 := by nlinarith
    have h11_le : 0 ≤ 1 - M 1 1 := by nlinarith
    have h00_ne : 1 - M 0 0 ≠ 0 := by
      intro h0
      have hd_le : d ≤ 0 := by simp only [d, h0, zero_mul, zero_sub]; nlinarith
      linarith
    have h11_ne : 1 - M 1 1 ≠ 0 := by
      intro h0
      have hd_le : d ≤ 0 := by simp only [d, h0, mul_zero, zero_sub]; nlinarith
      linarith
    exact ⟨by linarith [lt_of_le_of_ne h00_le h00_ne.symm],
      by linarith [lt_of_le_of_ne h11_le h11_ne.symm], by linarith⟩
  · have hd_pos : 0 < d := sub_pos.mpr hdet_pos
    have hunit : IsUnit A := by
      rw [Matrix.isUnit_iff_isUnit_det, hdet_eq, isUnit_iff_ne_zero]
      exact hd_pos.ne'
    refine ⟨hunit, ?_⟩
    rw [hinv_eq hd_pos.ne']
    have hdinv_nn : 0 ≤ d⁻¹ := inv_nonneg.mpr hd_pos.le
    intro i j
    fin_cases i <;> fin_cases j
    · simpa [B] using mul_nonneg hdinv_nn (by linarith)
    · simpa [B] using mul_nonneg hdinv_nn h01_nn
    · simpa [B] using mul_nonneg hdinv_nn h10_nn
    · simpa [B] using mul_nonneg hdinv_nn (by linarith)

/-- First Schur-complement positivity bound for an entrywise nonnegative `2 × 2` matrix `M`
convergent to zero: `0 < 1 - M 0 0 - M 0 1 * M 1 0 / (1 - M 1 1)`. -/
theorem one_sub_diag_zero_sub_div_pos_of_isConvergentToZero {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : M.IsEntrywiseNonneg) (hconv : IsConvergentToZero M) :
    0 < 1 - M 0 0 - M 0 1 * M 1 0 / (1 - M 1 1) := by
  obtain ⟨_, h11, hdet⟩ := (isConvergentToZero_fin_two_iff hM).mp hconv
  have h11_pos : 0 < 1 - M 1 1 := sub_pos.mpr h11
  have hdiv : M 0 1 * M 1 0 / (1 - M 1 1) < 1 - M 0 0 := (div_lt_iff₀ h11_pos).mpr hdet
  linarith

/-- Second Schur-complement positivity bound for an entrywise nonnegative `2 × 2` matrix `M`
convergent to zero: `0 < 1 - M 1 1 - M 0 1 * M 1 0 / (1 - M 0 0)`. -/
theorem one_sub_diag_one_sub_div_pos_of_isConvergentToZero {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : M.IsEntrywiseNonneg) (hconv : IsConvergentToZero M) :
    0 < 1 - M 1 1 - M 0 1 * M 1 0 / (1 - M 0 0) := by
  obtain ⟨h00, _, hdet⟩ := (isConvergentToZero_fin_two_iff hM).mp hconv
  have h00_pos : 0 < 1 - M 0 0 := sub_pos.mpr h00
  have hdiv : M 0 1 * M 1 0 / (1 - M 0 0) < 1 - M 1 1 :=
    (div_lt_iff₀ h00_pos).mpr (by linarith)
  linarith

/-- **Varga regular-splitting convergence lemma.** If `L, U : Matrix n n ℝ` are entrywise
nonnegative and `L + U` is convergent to zero, then `1 - L` is a unit with entrywise nonnegative
inverse, `(1 - L)⁻¹ * U` is entrywise nonnegative, and `(1 - L)⁻¹ * U` is convergent to zero. -/
theorem isConvergentToZero_inv_one_sub_mul_of_add {n : Type*} [Fintype n] [DecidableEq n]
    {L U : Matrix n n ℝ} (hL : L.IsEntrywiseNonneg) (hU : U.IsEntrywiseNonneg)
    (hLU : IsConvergentToZero (L + U)) :
    IsUnit (1 - L) ∧ ((1 - L)⁻¹).IsEntrywiseNonneg ∧
      ((1 - L)⁻¹ * U).IsEntrywiseNonneg ∧ IsConvergentToZero ((1 - L)⁻¹ * U) := by
  have hL_conv : IsConvergentToZero L :=
    hLU.mono hL fun i j ↦ le_add_of_nonneg_right (hU i j)
  obtain ⟨hA_unit, hA_inv_nn⟩ :=
    (isConvergentToZero_iff_isUnit_one_sub_and_inv_nonneg hL).mp hL_conv
  obtain ⟨hB_unit, hB_inv_nn⟩ :=
    (isConvergentToZero_iff_isUnit_one_sub_and_inv_nonneg (hL.add hU)).mp hLU
  have hAU_nn : ((1 - L)⁻¹ * U).IsEntrywiseNonneg := hA_inv_nn.mul hU
  refine ⟨hA_unit, hA_inv_nn, hAU_nn, ?_⟩
  rw [isConvergentToZero_iff_isUnit_one_sub_and_inv_nonneg hAU_nn]
  set A : Matrix n n ℝ := 1 - L
  set B : Matrix n n ℝ := 1 - (L + U)
  have hdetA : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA_unit
  have hdetB : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hB_unit
  have hU_eq : U = A - B := by simp only [A, B]; abel
  have h1_sub : 1 - A⁻¹ * U = A⁻¹ * B := by
    rw [hU_eq, mul_sub, Matrix.nonsing_inv_mul A hdetA]
    abel
  have hAinv_unit : IsUnit A⁻¹ :=
    ⟨⟨A⁻¹, A, Matrix.nonsing_inv_mul A hdetA, Matrix.mul_nonsing_inv A hdetA⟩, rfl⟩
  have hprod_unit : IsUnit (1 - A⁻¹ * U) := h1_sub ▸ hAinv_unit.mul hB_unit
  have hinv_prod : (1 - A⁻¹ * U)⁻¹ = 1 + B⁻¹ * U := by
    rw [h1_sub]
    have hright : (A⁻¹ * B) * (B⁻¹ * A) = 1 := by
      calc (A⁻¹ * B) * (B⁻¹ * A) = A⁻¹ * (B * B⁻¹) * A := by simp only [Matrix.mul_assoc]
        _ = A⁻¹ * A := by rw [Matrix.mul_nonsing_inv B hdetB, Matrix.mul_one]
        _ = 1 := Matrix.nonsing_inv_mul A hdetA
    rw [Matrix.inv_eq_right_inv hright]
    have hA_eq : A = B + U := by simp only [A, B]; abel
    rw [hA_eq, mul_add, Matrix.nonsing_inv_mul B hdetB]
  exact ⟨hprod_unit, hinv_prod ▸ Matrix.isEntrywiseNonneg_one.add (hB_inv_nn.mul hU)⟩

end ConvergentMatrices

/-! ### Uniform convergence of nonnegative vector iterations -/

section UniformVectorIteration

private lemma mulVec_mono_of_nonneg {n : Type*} [Fintype n] {M : Matrix n n ℝ}
    (hM : M.IsEntrywiseNonneg) {u v : n → ℝ} (huv : u ≤ v) :
    M *ᵥ u ≤ M *ᵥ v := by
  intro i
  rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
  exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (huv j) (hM i j)

private lemma iterate_le_mulVec_add {P n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsEntrywiseNonneg) {x y : ℕ → P → n → ℝ}
    (hrec : ∀ k ≥ 1, ∀ p, x k p ≤ A *ᵥ x (k - 1) p + y k p) :
    ∀ (m k : ℕ), m ≤ k → ∀ p : P,
      x k p ≤ (A ^ m) *ᵥ x (k - m) p + ∑ j ∈ Finset.range m, (A ^ j) *ᵥ y (k - j) p
  | 0, k, _, p => by simp
  | m + 1, k, hmk, p => by
      have hmk' : m ≤ k := Nat.le_of_succ_le hmk
      have hkm1 : 1 ≤ k - m := by omega
      have hstep := hrec (k - m) hkm1 p
      have hsub : k - m - 1 = k - (m + 1) := by omega
      rw [hsub] at hstep
      have hmon := mulVec_mono_of_nonneg (hA.pow m) hstep
      rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, ← pow_succ] at hmon
      calc x k p
          ≤ (A ^ m) *ᵥ x (k - m) p + ∑ j ∈ Finset.range m, (A ^ j) *ᵥ y (k - j) p :=
            iterate_le_mulVec_add hA hrec m k hmk' p
        _ ≤ ((A ^ (m + 1)) *ᵥ x (k - (m + 1)) p + (A ^ m) *ᵥ y (k - m) p) +
              ∑ j ∈ Finset.range m, (A ^ j) *ᵥ y (k - j) p :=
            add_le_add hmon le_rfl
        _ = (A ^ (m + 1)) *ᵥ x (k - (m + 1)) p +
              ∑ j ∈ Finset.range (m + 1), (A ^ j) *ᵥ y (k - j) p := by
            rw [Finset.sum_range_succ]
            abel

/-- **Uniform convergence of sublinear nonnegative vector iterations (`k ≥ 1`-bounded variant).**
Let `A : Matrix n n ℝ` be entrywise nonnegative and convergent to zero, and let
`x, y : ℕ → P → (n → ℝ)` satisfy `0 ≤ x k p i`, `0 ≤ y k p i`, and
`x k p ≤ A *ᵥ x (k - 1) p + y k p` for all `k ≥ 1`, `p : P`, and `i : n`. If `(x k p)_{k ≥ 1}` is
uniformly bounded across `k ≥ 1` and `p : P` and `y k → 0` uniformly in `p` as `k → ∞`, then
`x k → 0` uniformly in `p` as `k → ∞`. -/
theorem tendstoUniformly_zero_of_le_mulVec_add_ge_one {P n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsEntrywiseNonneg) (hconv : IsConvergentToZero A)
    {x y : ℕ → P → n → ℝ} (hx_nonneg : ∀ k ≥ 1, ∀ p i, 0 ≤ x k p i)
    (hy_nonneg : ∀ k ≥ 1, ∀ p i, 0 ≤ y k p i)
    (hrec : ∀ k ≥ 1, ∀ p, x k p ≤ A *ᵥ x (k - 1) p + y k p)
    (hx_bdd : ∃ C : ℝ, ∀ k ≥ 1, ∀ p i, x k p i ≤ C)
    (hy_lim : TendstoUniformly (fun k p ↦ y k p) 0 Filter.atTop) :
    TendstoUniformly (fun k p ↦ x k p) 0 Filter.atTop := by
  rw [Metric.tendstoUniformly_iff] at hy_lim ⊢
  intro ε hε
  obtain ⟨C₀, hC₀⟩ := hx_bdd
  set C : ℝ := max C₀ 1
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right C₀ 1)
  have hC_bdd : ∀ k ≥ 1, ∀ p i, x k p i ≤ C :=
    fun k hk p i ↦ (hC₀ k hk p i).trans (le_max_left C₀ 1)
  have hA_sum_lim : Tendsto (fun m : ℕ ↦ ∑ a : n, ∑ l : n, (A ^ m) a l) atTop (𝓝 0) := by
    have hsum_cont : Continuous fun M : Matrix n n ℝ ↦ ∑ a : n, ∑ l : n, M a l :=
      continuous_finsetSum Finset.univ fun a _ ↦
        continuous_finsetSum Finset.univ fun l _ ↦ continuous_apply_apply a l
    simpa [Function.comp_def] using (hsum_cont.tendsto 0).comp hconv
  have hAC_lim : Tendsto (fun m : ℕ ↦ (∑ a : n, ∑ l : n, (A ^ m) a l) * C) atTop (𝓝 0) := by
    simpa using hA_sum_lim.mul_const C
  obtain ⟨m, hm_lt⟩ := (hAC_lim.eventually (gt_mem_nhds (half_pos hε))).exists
  set M_sum : ℝ := ∑ j ∈ Finset.range m, ∑ a : n, ∑ l : n, (A ^ j) a l + 1
  have hM_sum_pos : 0 < M_sum := by
    have hnn : 0 ≤ ∑ j ∈ Finset.range m, ∑ a : n, ∑ l : n, (A ^ j) a l :=
      Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun a _ ↦
        Finset.sum_nonneg fun l _ ↦ (hA.pow j) a l
    linarith
  set δ : ℝ := (ε / 2) / M_sum
  have hδ_pos : 0 < δ := div_pos (half_pos hε) hM_sum_pos
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (hy_lim δ hδ_pos)
  refine eventually_atTop.mpr ⟨max (m + 1) (K₀ + m + 1), fun k hk p ↦ ?_⟩
  have hmk : m ≤ k := by omega
  have hkm1 : 1 ≤ k - m := by omega
  have hk1 : 1 ≤ k := by omega
  rw [Pi.zero_apply, dist_zero_left, pi_norm_lt_iff hε]
  intro i
  rw [Real.norm_of_nonneg (hx_nonneg k hk1 p i)]
  have hiter := iterate_le_mulVec_add hA hrec m k hmk p i
  rw [Pi.add_apply, Finset.sum_apply] at hiter
  have hterm1 : ((A ^ m) *ᵥ x (k - m) p) i < ε / 2 := by
    have hle1 : ((A ^ m) *ᵥ x (k - m) p) i ≤ (∑ l : n, (A ^ m) i l) * C := by
      rw [Matrix.mulVec, dotProduct, Finset.sum_mul]
      exact Finset.sum_le_sum fun l _ ↦
        mul_le_mul_of_nonneg_left (hC_bdd (k - m) hkm1 p l) ((hA.pow m) i l)
    have hle2 : ∑ l : n, (A ^ m) i l ≤ ∑ a : n, ∑ l : n, (A ^ m) a l :=
      Finset.single_le_sum (fun a _ ↦ Finset.sum_nonneg fun l _ ↦ (hA.pow m) a l)
        (Finset.mem_univ i)
    exact (hle1.trans (mul_le_mul_of_nonneg_right hle2 hC_pos.le)).trans_lt hm_lt
  have hterm2 : ∑ j ∈ Finset.range m, ((A ^ j) *ᵥ y (k - j) p) i ≤ ε / 2 := by
    have hle_sum : ∑ j ∈ Finset.range m, ((A ^ j) *ᵥ y (k - j) p) i ≤
        (∑ j ∈ Finset.range m, ∑ a : n, ∑ l : n, (A ^ j) a l) * δ := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hj_lt : j < m := Finset.mem_range.mp hj
      have hkj_K : K₀ ≤ k - j := by omega
      have hkj_1 : 1 ≤ k - j := by omega
      have hy_dist : ‖y (k - j) p‖ < δ := by
        simpa [Pi.zero_apply, dist_zero_left] using hK₀ (k - j) hkj_K p
      have hle_row : ((A ^ j) *ᵥ y (k - j) p) i ≤ (∑ l : n, (A ^ j) i l) * δ := by
        rw [Matrix.mulVec, dotProduct, Finset.sum_mul]
        refine Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_left ?_ ((hA.pow j) i l)
        have hyl_norm : ‖y (k - j) p l‖ ≤ ‖y (k - j) p‖ := norm_le_pi_norm (y (k - j) p) l
        rw [Real.norm_of_nonneg (hy_nonneg (k - j) hkj_1 p l)] at hyl_norm
        exact hyl_norm.trans hy_dist.le
      have hle_all : ∑ l : n, (A ^ j) i l ≤ ∑ a : n, ∑ l : n, (A ^ j) a l :=
        Finset.single_le_sum (fun a _ ↦ Finset.sum_nonneg fun l _ ↦ (hA.pow j) a l)
          (Finset.mem_univ i)
      exact hle_row.trans (mul_le_mul_of_nonneg_right hle_all hδ_pos.le)
    have hM_le : (∑ j ∈ Finset.range m, ∑ a : n, ∑ l : n, (A ^ j) a l) * δ ≤ M_sum * δ :=
      mul_le_mul_of_nonneg_right (by linarith) hδ_pos.le
    have hM_eq : M_sum * δ = ε / 2 := mul_div_cancel₀ (ε / 2) hM_sum_pos.ne'
    exact (hle_sum.trans hM_le).trans_eq hM_eq
  linarith

/-- **Uniform convergence of sublinear nonnegative vector iterations.** Let `A : Matrix n n ℝ` be
entrywise nonnegative and convergent to zero, and let `x, y : ℕ → P → (n → ℝ)` satisfy
`0 ≤ x k p i`, `0 ≤ y k p i`, `x k p ≤ A *ᵥ x (k - 1) p + y k p` (`k ≥ 1`), uniform boundedness
`∃ C, ∀ k p i, x k p i ≤ C`, and `y k → 0` uniformly in `p`. Then `x k → 0` uniformly in `p` as
`k → ∞`. -/
theorem tendstoUniformly_zero_of_le_mulVec_add {P n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsEntrywiseNonneg) (hconv : IsConvergentToZero A)
    {x y : ℕ → P → n → ℝ} (hx_nonneg : ∀ k p i, 0 ≤ x k p i)
    (hy_nonneg : ∀ k p i, 0 ≤ y k p i)
    (hrec : ∀ k ≥ 1, ∀ p, x k p ≤ A *ᵥ x (k - 1) p + y k p)
    (hx_bdd : ∃ C : ℝ, ∀ k p i, x k p i ≤ C)
    (hy_lim : TendstoUniformly (fun k p ↦ y k p) 0 Filter.atTop) :
    TendstoUniformly (fun k p ↦ x k p) 0 Filter.atTop := by
  obtain ⟨C, hC⟩ := hx_bdd
  exact tendstoUniformly_zero_of_le_mulVec_add_ge_one hA hconv
    (fun k _ p i ↦ hx_nonneg k p i) (fun k _ p i ↦ hy_nonneg k p i) hrec
    ⟨C, fun k _ p i ↦ hC k p i⟩ hy_lim

end UniformVectorIteration

/-! ### Concrete non-vacuity witness -/

section Witness

/-- Concrete strictly positive `2 × 2` matrix `![![1 / 2, 1 / 4], ![1 / 4, 1 / 2]]` witnessing
simultaneous entrywise nonnegativity, convergence to zero, invertibility of `1 - M` with
entrywise nonnegative inverse, and complex spectral radius strictly below `1`. -/
theorem exists_isEntrywiseNonneg_isConvergentToZero_fin_two :
    ∃ M : Matrix (Fin 2) (Fin 2) ℝ,
      (∀ i j, 0 < M i j) ∧ M.IsEntrywiseNonneg ∧ IsConvergentToZero M ∧
        IsUnit (1 - M) ∧ ((1 - M)⁻¹).IsEntrywiseNonneg ∧
        spectralRadius ℂ (M.map Complex.ofReal) < 1 := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 / 2 : ℝ), 1 / 4], ![1 / 4, 1 / 2]]
  have hpos : ∀ i j : Fin 2, 0 < M i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [M]
  have hnn : M.IsEntrywiseNonneg := fun i j ↦ (hpos i j).le
  have hconv : IsConvergentToZero M := by
    rw [isConvergentToZero_fin_two_iff hnn]
    norm_num [M]
  obtain ⟨hunit, hinv_nn⟩ :=
    (isConvergentToZero_iff_isUnit_one_sub_and_inv_nonneg hnn).mp hconv
  have hρ : spectralRadius ℂ (M.map Complex.ofReal) < 1 :=
    (isConvergentToZero_iff_spectralRadius_lt_one hnn).mp hconv
  exact ⟨M, hpos, hnn, hconv, hunit, hinv_nn, hρ⟩

end Witness

end Papers.arxiv_2311_15552
