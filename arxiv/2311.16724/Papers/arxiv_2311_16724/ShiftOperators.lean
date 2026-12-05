module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roman Drnovšek, "On commutators of
   idempotents", arXiv:2311.16724v1, https://arxiv.org/abs/2311.16724v1, DOI:
   https://doi.org/10.1080/03081087.2024.2368734. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Binomial
public import Papers.arxiv_2311_16724.BlockOperators
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Dual

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Logic.Equiv.Nat
import Mathlib.Topology.Algebra.Module.Equiv.Prod
import TauCeti.Analysis.Analytic.Binomial
import TauCeti.Analysis.Normed.Lp.Reindex
import TauCeti.Analysis.Normed.Module.Dual.Functoriality

/-!
# Unilateral shifts, binomial square roots, and parity block decompositions

This module supplies the operator-theoretic and sequence-space building blocks for Section 3 of
Roman Drnovšek, *On commutators of idempotents* (`arXiv:2311.16724`):

## Main declarations

* `Papers.arxiv_2311_16724.not_exists_sq_eq_of_finrank_ker` and
  `Papers.arxiv_2311_16724.not_exists_sq_eq_of_dual`: an operator `A` with
  `dim (ker A) = 1` and `dim (ker A²) = 2` admits no bounded square root, and likewise if its
  precomposition adjoint admits no square root.
* `Papers.arxiv_2311_16724.summable_norm_choose_one_half` and
  `Papers.arxiv_2311_16724.binomialSqrt`: absolute convergence of the binomial series
  `∑ |choose (1/2) n|` and construction of a commuting square root of `1 + T` in any complex
  Banach algebra whenever `‖T‖ ≤ 1`.
* `Papers.arxiv_2311_16724.lpForwardShift`, `Papers.arxiv_2311_16724.lpBackwardShift`,
  `Papers.arxiv_2311_16724.c0ForwardShift`, `Papers.arxiv_2311_16724.c0BackwardShift`:
  unilateral forward and backward shifts on `ℓ^p(ℕ, ℂ)` (`1 ≤ p ≤ ∞`) and `C₀(ℕ, ℂ)`.
* `Papers.arxiv_2311_16724.lpParityEquiv`, `Papers.arxiv_2311_16724.c0ParityEquiv`,
  `Papers.arxiv_2311_16724.diagOperator_commute_blockIdempotent`, and
  `Papers.arxiv_2311_16724.offDiagOperator_conj`: odd/even index decomposition and conjugation
  of the unilateral shifts into off-diagonal `2 × 2` block operators.

## Source correspondence

* `main.tex`, Section 3, lines 216–275 (Lemma 3.1 and
  block decompositions for Theorems 3.2 and 3.3).
-/

public section

open Filter Topology
open scoped ENNReal ZeroAtInfty

namespace Papers.arxiv_2311_16724

section SquareObstruction

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

private lemma ker_pow_four_eq_ker_of_ker_sq_eq {B : X →L[ℂ] X}
    (h : LinearMap.ker (B ^ 2).toLinearMap = LinearMap.ker B.toLinearMap) :
    LinearMap.ker (B ^ 4).toLinearMap = LinearMap.ker B.toLinearMap := by
  have h3 : LinearMap.ker (B ^ 3).toLinearMap = LinearMap.ker B.toLinearMap := by
    refine le_antisymm ?_ fun x hx ↦ ?_
    · intro x hx
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hx ⊢
      have hBx : B x ∈ LinearMap.ker (B ^ 2).toLinearMap := by
        simpa [pow_succ, ContinuousLinearMap.mul_def] using hx
      rw [h, LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hBx
      have hx2 : x ∈ LinearMap.ker (B ^ 2).toLinearMap := by
        simpa [sq, ContinuousLinearMap.mul_def] using hBx
      rwa [h, LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hx2
    · rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hx ⊢
      simp [pow_succ', ContinuousLinearMap.mul_def, hx]
  refine le_antisymm ?_ fun x hx ↦ ?_
  · intro x hx
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hx ⊢
    have hBx : B x ∈ LinearMap.ker (B ^ 3).toLinearMap := by
      simpa [pow_succ, ContinuousLinearMap.mul_def] using hx
    rw [h3, LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hBx
    have hx2 : x ∈ LinearMap.ker (B ^ 2).toLinearMap := by
      simpa [sq, ContinuousLinearMap.mul_def] using hBx
    rwa [h, LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hx2
  · rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hx ⊢
    simp [pow_succ', ContinuousLinearMap.mul_def, hx]

/-- An operator `A` satisfying `dim (ker A) = 1` and `dim (ker A²) = 2` has no bounded square
root. -/
theorem not_exists_sq_eq_of_finrank_ker {A : X →L[ℂ] X}
    (h1 : Module.finrank ℂ (LinearMap.ker A.toLinearMap) = 1)
    (h2 : Module.finrank ℂ (LinearMap.ker (A ^ 2).toLinearMap) = 2) :
    ¬ ∃ B : X →L[ℂ] X, B ^ 2 = A := by
  rintro ⟨B, rfl⟩
  have hle : LinearMap.ker B.toLinearMap ≤ LinearMap.ker (B ^ 2).toLinearMap := by
    intro x hx
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hx ⊢
    simp [sq, ContinuousLinearMap.mul_def, hx]
  have hfin : Module.Finite ℂ (LinearMap.ker (B ^ 2).toLinearMap) :=
    Module.finite_of_finrank_pos (h1 ▸ zero_lt_one)
  have hfinB : Module.Finite ℂ (LinearMap.ker B.toLinearMap) :=
    Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
  have hne : LinearMap.ker B.toLinearMap ≠ ⊥ := by
    intro hbot
    have hinjB : Function.Injective B.toLinearMap := LinearMap.ker_eq_bot.mp hbot
    have hinjB2 : Function.Injective (B ^ 2).toLinearMap := by
      simpa [sq] using hinjB.comp hinjB
    have hker2 : LinearMap.ker (B ^ 2).toLinearMap = ⊥ := LinearMap.ker_eq_bot.mpr hinjB2
    rw [hker2, finrank_bot] at h1
    omega
  have hpos : 0 < Module.finrank ℂ (LinearMap.ker B.toLinearMap) := by
    rw [Module.finrank_pos_iff]
    exact Submodule.nontrivial_iff_ne_bot.mpr hne
  have hle_fr : Module.finrank ℂ (LinearMap.ker B.toLinearMap) ≤ 1 := by
    simpa [h1] using Submodule.finrank_mono hle
  have hfrB : Module.finrank ℂ (LinearMap.ker B.toLinearMap) = 1 := by omega
  have hker_eq : LinearMap.ker B.toLinearMap = LinearMap.ker (B ^ 2).toLinearMap :=
    Submodule.eq_of_le_of_finrank_eq hle (by rw [hfrB, h1])
  have hker4 := ker_pow_four_eq_ker_of_ker_sq_eq hker_eq.symm
  have h4 : ((B ^ 2) ^ 2 : X →L[ℂ] X) = B ^ 4 := by rw [← pow_mul]
  rw [h4, hker4, hker_eq, h1] at h2
  omega

/-- Precomposition adjoint sends `B ^ 2 = A` to `(precomp ℂ B) ^ 2 = precomp ℂ A`. -/
theorem precomp_pow_two {A B : X →L[ℂ] X} (h : B ^ 2 = A) :
    (ContinuousLinearMap.precomp ℂ B : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) ^ 2 =
      ContinuousLinearMap.precomp ℂ A := by
  ext φ x
  have hBA : B (B x) = A x := by
    simpa [sq, ContinuousLinearMap.mul_def] using congrArg (fun T : X →L[ℂ] X ↦ T x) h
  simp [sq, ContinuousLinearMap.precomp_apply, hBA]

/-- If the precomposition adjoint of `A` has no square root, then neither does `A`. -/
theorem not_exists_sq_eq_of_dual {A : X →L[ℂ] X}
    (h : ¬ ∃ C : StrongDual ℂ X →L[ℂ] StrongDual ℂ X,
      C ^ 2 = ContinuousLinearMap.precomp ℂ A) :
    ¬ ∃ B : X →L[ℂ] X, B ^ 2 = A := by
  rintro ⟨B, hB⟩
  exact h ⟨ContinuousLinearMap.precomp ℂ B, precomp_pow_two hB⟩

end SquareObstruction

section BinomialSeries

private lemma multichoose_neg_half_zero : Ring.multichoose (-1 / 2 : ℝ) 0 = 1 :=
  Ring.multichoose_zero_right (-1 / 2 : ℝ)

private lemma multichoose_neg_half_neg (n : ℕ) (hn : 1 ≤ n) :
    Ring.multichoose (-1 / 2 : ℝ) n < 0 := by
  rcases Nat.exists_eq_add_of_le' hn with ⟨k, rfl⟩
  have hfac : ((k + 1).factorial : ℝ) * Ring.multichoose (-1 / 2 : ℝ) (k + 1) =
      (ascPochhammer ℕ (k + 1)).smeval (-1 / 2 : ℝ) := by
    simpa [Nat.cast_smul_eq_nsmul] using
      Ring.factorial_nsmul_multichoose_eq_ascPochhammer (-1 / 2 : ℝ) (k + 1)
  rw [Polynomial.ascPochhammer_smeval_eq_eval, ascPochhammer_succ_left,
    Polynomial.X_mul, Polynomial.eval_mul_X, Polynomial.eval_comp,
    Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one] at hfac
  have hpos : 0 < (ascPochhammer ℝ k).eval (-1 / 2 + 1 : ℝ) :=
    ascPochhammer_pos k (-1 / 2 + 1) (by norm_num)
  have hneg : (ascPochhammer ℝ k).eval (-1 / 2 + 1 : ℝ) * (-1 / 2 : ℝ) < 0 :=
    mul_neg_of_pos_of_neg hpos (by norm_num)
  have hfacpos : (0 : ℝ) < ((k + 1).factorial : ℝ) := by positivity
  rw [← hfac] at hneg
  nlinarith

private lemma norm_choose_one_half_eq (n : ℕ) (hn : 1 ≤ n) :
    ‖Ring.choose (1 / 2 : ℝ) n‖ = -Ring.multichoose (-1 / 2 : ℝ) n := by
  have hneg : Ring.choose (1 / 2 : ℝ) n =
      Int.negOnePow n • Ring.multichoose (-1 / 2 : ℝ) n := by
    have h1 : (1 / 2 : ℝ) = -(-1 / 2 : ℝ) := by ring
    rw [h1, Ring.choose_neg']
  rw [hneg, Real.norm_eq_abs, Units.smul_def, zsmul_eq_mul, abs_mul]
  have habs : |((Int.negOnePow n : ℤ) : ℝ)| = 1 := by
    exact_mod_cast Int.abs_negOnePow n
  rw [habs, one_mul, abs_of_neg (multichoose_neg_half_neg n hn)]

/-- The binomial coefficients `choose (1 / 2 : ℝ) n` are absolutely summable. -/
theorem summable_norm_choose_one_half :
    Summable (fun n : ℕ ↦ ‖Ring.choose (1 / 2 : ℝ) n‖) := by
  have hbound (N : ℕ) :
      ∑ n ∈ Finset.range N, ‖Ring.choose (1 / 2 : ℝ) n‖ ≤ 2 := by
    cases N with
    | zero => simp
    | succ M =>
      have hpartial (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
          ∑ n ∈ Finset.Ico 1 (M + 1), ‖Ring.choose (1 / 2 : ℝ) n‖ * x ^ n ≤ 1 := by
        have hsum : HasSum (fun n : ℕ ↦ Ring.multichoose (-1 / 2 : ℝ) n * x ^ n)
            (1 / (1 - x) ^ (-1 / 2 : ℝ)) :=
          TauCeti.hasSum_multichoose_mul_geometric_of_abs_lt_one
            (abs_lt.2 ⟨by linarith, hx1⟩)
        have hterm (n : ℕ) :
            n ∉ Finset.range (M + 1) → Ring.multichoose (-1 / 2 : ℝ) n * x ^ n ≤ 0 := by
          intro hn
          have hn1 : 1 ≤ n := by rw [Finset.mem_range, not_lt] at hn; omega
          exact mul_nonpos_of_nonpos_of_nonneg (multichoose_neg_half_neg n hn1).le
            (pow_nonneg hx0.le n)
        have hle_sum : 0 ≤ ∑ n ∈ Finset.range (M + 1), Ring.multichoose (-1 / 2 : ℝ) n * x ^ n := by
          have h0 : 0 ≤ 1 / (1 - x) ^ (-1 / 2 : ℝ) := by positivity
          have h1 : 1 / (1 - x) ^ (-1 / 2 : ℝ) ≤
              ∑ n ∈ Finset.range (M + 1), Ring.multichoose (-1 / 2 : ℝ) n * x ^ n := by
            have hrem := (Finset.hasSum_iff_compl (Finset.range (M + 1))).1 hsum
            have hnonpos : (∑' n : {k // k ∉ Finset.range (M + 1)},
                Ring.multichoose (-1 / 2 : ℝ) n.1 * x ^ n.1) ≤ 0 :=
              tsum_nonpos fun n ↦ hterm n.1 n.2
            linarith [hrem.tsum_eq]
          exact h0.trans h1
        have hsplit : ∑ n ∈ Finset.range (M + 1), Ring.multichoose (-1 / 2 : ℝ) n * x ^ n =
            1 - ∑ n ∈ Finset.Ico 1 (M + 1), ‖Ring.choose (1 / 2 : ℝ) n‖ * x ^ n := by
          rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos M)]
          simp only [pow_zero, mul_one, multichoose_neg_half_zero]
          have hcongr : ∑ n ∈ Finset.Ico 1 (M + 1), Ring.multichoose (-1 / 2 : ℝ) n * x ^ n =
              -∑ n ∈ Finset.Ico 1 (M + 1), ‖Ring.choose (1 / 2 : ℝ) n‖ * x ^ n := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun n hn ↦ ?_
            rw [Finset.mem_Ico] at hn
            rw [norm_choose_one_half_eq n hn.1]
            ring
          linarith
        linarith
      have hcont : Continuous (fun x : ℝ ↦
          ∑ n ∈ Finset.Ico 1 (M + 1), ‖Ring.choose (1 / 2 : ℝ) n‖ * x ^ n) :=
        continuous_finsetSum _ fun n _ ↦ continuous_const.mul (continuous_pow n)
      have hmem : (1 : ℝ) ∈ closure (Set.Ioo (0 : ℝ) 1) := by
        rw [closure_Ioo zero_ne_one]
        exact ⟨zero_le_one, le_rfl⟩
      have hsub : (fun x : ℝ ↦
          ∑ n ∈ Finset.Ico 1 (M + 1), ‖Ring.choose (1 / 2 : ℝ) n‖ * x ^ n) ''
          closure (Set.Ioo (0 : ℝ) 1) ⊆ Set.Iic 1 := by
        refine (image_closure_subset_closure_image hcont).trans ?_
        refine isClosed_Iic.closure_subset_iff.2 ?_
        rintro _ ⟨x, hx, rfl⟩
        exact hpartial x hx.1 hx.2
      have h1 : ∑ n ∈ Finset.Ico 1 (M + 1), ‖Ring.choose (1 / 2 : ℝ) n‖ * (1 : ℝ) ^ n ≤ 1 :=
        hsub ⟨1, hmem, rfl⟩
      simp only [one_pow, mul_one] at h1
      rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos M)]
      have hc0 : ‖Ring.choose (1 / 2 : ℝ) 0‖ = 1 := by simp
      linarith
  exact summable_of_sum_range_le (fun _ ↦ norm_nonneg _) hbound

/-- Absolute summability of the binomial series `(choose (1 / 2) n : ℂ) • T ^ n` for any element
`T` with `‖T‖ ≤ 1` in a complex normed ring. -/
theorem summable_norm_choose_one_half_smul_pow {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    {T : A} (hT : ‖T‖ ≤ 1) :
    Summable (fun n : ℕ ↦ ‖((Ring.choose (1 / 2 : ℝ) n : ℝ) : ℂ) • T ^ n‖) := by
  refine summable_norm_choose_one_half.mul_right (max 1 ‖(1 : A)‖) |>.of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  rw [norm_smul, Complex.norm_real]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  cases n with
  | zero => simp
  | succ k =>
    calc ‖T ^ (k + 1)‖ ≤ ‖T‖ ^ (k + 1) := norm_pow_le' T (Nat.succ_pos k)
      _ ≤ 1 ^ (k + 1) := pow_le_pow_left₀ (norm_nonneg _) hT _
      _ = 1 := one_pow _
      _ ≤ max 1 ‖(1 : A)‖ := le_max_left _ _

/-- The binomial square root `∑' n, (choose (1 / 2) n : ℂ) • T ^ n` of `1 + T` in a complex
Banach algebra when `‖T‖ ≤ 1`. -/
noncomputable def binomialSqrt {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] (T : A) : A :=
  ∑' n : ℕ, ((Ring.choose (1 / 2 : ℝ) n : ℝ) : ℂ) • T ^ n

/-- `binomialSqrt T` commutes with `T` whenever `‖T‖ ≤ 1`. -/
theorem commute_binomialSqrt {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    {T : A} (hT : ‖T‖ ≤ 1) :
    Commute (binomialSqrt T) T := by
  have hs : Summable (fun n : ℕ ↦ ((Ring.choose (1 / 2 : ℝ) n : ℝ) : ℂ) • T ^ n) :=
    (summable_norm_choose_one_half_smul_pow hT).of_norm
  rw [Commute, SemiconjBy, binomialSqrt, ← hs.tsum_mul_right, ← hs.tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, ← pow_succ, ← pow_succ']

/-- `(binomialSqrt T) ^ 2 = 1 + T` in any complex Banach algebra whenever `‖T‖ ≤ 1`. -/
theorem binomialSqrt_sq {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    {T : A} (hT : ‖T‖ ≤ 1) :
    binomialSqrt T ^ 2 = 1 + T := by
  have hsn : Summable (fun n : ℕ ↦ ‖((Ring.choose (1 / 2 : ℝ) n : ℝ) : ℂ) • T ^ n‖) :=
    summable_norm_choose_one_half_smul_pow hT
  rw [binomialSqrt, sq, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hsn hsn]
  have hterm (n : ℕ) :
      ∑ kl ∈ Finset.antidiagonal n,
        (((Ring.choose (1 / 2 : ℝ) kl.1 : ℝ) : ℂ) • T ^ kl.1) *
          (((Ring.choose (1 / 2 : ℝ) kl.2 : ℝ) : ℂ) • T ^ kl.2) =
        ((Ring.choose (1 : ℝ) n : ℝ) : ℂ) • T ^ n := by
    have hchu : (∑ kl ∈ Finset.antidiagonal n,
        Ring.choose (1 / 2 : ℝ) kl.1 * Ring.choose (1 / 2 : ℝ) kl.2) =
        Ring.choose (1 : ℝ) n := by
      have hcomm : Commute (1 / 2 : ℝ) (1 / 2 : ℝ) := Commute.all _ _
      have hadd := Ring.add_choose_eq n hcomm
      norm_num at hadd
      exact hadd.symm
    have hprod (kl : ℕ × ℕ) (hkl : kl ∈ Finset.antidiagonal n) :
        (((Ring.choose (1 / 2 : ℝ) kl.1 : ℝ) : ℂ) • T ^ kl.1) *
          (((Ring.choose (1 / 2 : ℝ) kl.2 : ℝ) : ℂ) • T ^ kl.2) =
          ((Ring.choose (1 / 2 : ℝ) kl.1 * Ring.choose (1 / 2 : ℝ) kl.2 : ℝ) : ℂ) • T ^ n := by
      rw [Finset.mem_antidiagonal] at hkl
      rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, ← pow_add, hkl]
      push_cast
      rw [mul_comm]
    calc
      ∑ kl ∈ Finset.antidiagonal n,
          (((Ring.choose (1 / 2 : ℝ) kl.1 : ℝ) : ℂ) • T ^ kl.1) *
            (((Ring.choose (1 / 2 : ℝ) kl.2 : ℝ) : ℂ) • T ^ kl.2)
          = ∑ kl ∈ Finset.antidiagonal n,
              ((Ring.choose (1 / 2 : ℝ) kl.1 * Ring.choose (1 / 2 : ℝ) kl.2 : ℝ) : ℂ) • T ^ n :=
            Finset.sum_congr rfl hprod
      _ = (∑ kl ∈ Finset.antidiagonal n,
            ((Ring.choose (1 / 2 : ℝ) kl.1 * Ring.choose (1 / 2 : ℝ) kl.2 : ℝ) : ℂ)) • T ^ n :=
          (Finset.sum_smul ..).symm
      _ = ((Ring.choose (1 : ℝ) n : ℝ) : ℂ) • T ^ n := by
          rw [← Complex.ofReal_sum, hchu]
  simp_rw [hterm]
  have hvanish : ∀ n ∉ ({0, 1} : Finset ℕ),
      (((Ring.choose (1 : ℝ) n : ℝ) : ℂ) • T ^ n) = 0 := by
    intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    have hnat : Ring.choose ((1 : ℕ) : ℝ) n = Nat.choose 1 n := Ring.choose_natCast 1 n
    have hch : Nat.choose 1 n = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp only [Nat.cast_one] at hnat
    rw [hnat, hch, Nat.cast_zero, Complex.ofReal_zero, zero_smul]
  rw [tsum_eq_sum hvanish, Finset.sum_pair (by norm_num)]
  simp

end BinomialSeries

section Shifts

private lemma injOn_sub_one : (Set.Ici (1 : ℕ)).InjOn (fun n ↦ n - 1) :=
  fun _ hi _ hj h ↦ tsub_inj_left hi hj h

private lemma injOn_add_one : (Set.univ : Set ℕ).InjOn (fun n ↦ n + 1) :=
  fun _ _ _ _ h ↦ Nat.succ_injective h

/-- Unilateral forward shift on `ℓ^p(ℕ, ℂ)` (`1 ≤ p ≤ ∞`): `(S x) 0 = 0`, `(S x) (n + 1) = x n`.
-/
noncomputable def lpForwardShift (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    lp (fun _ : ℕ ↦ ℂ) p →L[ℂ] lp (fun _ : ℕ ↦ ℂ) p :=
  LinearMap.mkContinuous
    { toFun x := ⟨(Set.Ici (1 : ℕ)).indicator (x ∘ fun n ↦ n - 1),
        (lp.memℓp x).indicator_comp injOn_sub_one⟩
      map_add' x y := by
        ext n
        change (Set.Ici (1 : ℕ)).indicator ((x + y : lp _ p) ∘ fun k ↦ k - 1) n =
          (Set.Ici (1 : ℕ)).indicator (x ∘ fun k ↦ k - 1) n +
            (Set.Ici (1 : ℕ)).indicator (y ∘ fun k ↦ k - 1) n
        by_cases hn : n ∈ Set.Ici (1 : ℕ) <;> simp [hn]; rfl
      map_smul' c x := by
        ext n
        by_cases hn : n ∈ Set.Ici (1 : ℕ) <;> simp [hn] }
    1 fun x ↦ by
      rw [one_mul]
      exact lp.norm_le_of_forall_eq_indicator_comp injOn_sub_one fun _ ↦ rfl

@[simp]
theorem lpForwardShift_apply_zero (p : ℝ≥0∞) [Fact (1 ≤ p)] (x : lp (fun _ : ℕ ↦ ℂ) p) :
    lpForwardShift p x 0 = 0 := by
  change (Set.Ici (1 : ℕ)).indicator (x ∘ fun n ↦ n - 1) 0 = 0
  simp

@[simp]
theorem lpForwardShift_apply_succ (p : ℝ≥0∞) [Fact (1 ≤ p)] (x : lp (fun _ : ℕ ↦ ℂ) p) (n : ℕ) :
    lpForwardShift p x (n + 1) = x n := by
  change (Set.Ici (1 : ℕ)).indicator (x ∘ fun k ↦ k - 1) (n + 1) = x n
  simp [Set.indicator_of_mem]

@[simp]
theorem lpForwardShift_single (p : ℝ≥0∞) [Fact (1 ≤ p)] (n : ℕ) (z : ℂ) :
    lpForwardShift p (lp.single p n z) = lp.single p (n + 1) z := by
  ext k
  cases k with
  | zero => simp [lp.single_apply]
  | succ k => simp [lp.single_apply, Pi.single_apply]

theorem norm_lpForwardShift_le (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ‖lpForwardShift p‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one fun x ↦ by
    rw [one_mul]
    exact lp.norm_le_of_forall_eq_indicator_comp injOn_sub_one fun _ ↦ rfl

/-- Unilateral backward shift on `ℓ^p(ℕ, ℂ)` (`1 ≤ p ≤ ∞`): `(B x) n = x (n + 1)`. -/
noncomputable def lpBackwardShift (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    lp (fun _ : ℕ ↦ ℂ) p →L[ℂ] lp (fun _ : ℕ ↦ ℂ) p :=
  LinearMap.mkContinuous
    { toFun x := ⟨(Set.univ : Set ℕ).indicator (x ∘ fun n ↦ n + 1),
        (lp.memℓp x).indicator_comp injOn_add_one⟩
      map_add' x y := by
        ext n
        change (Set.univ : Set ℕ).indicator ((x + y : lp _ p) ∘ fun k ↦ k + 1) n =
          (Set.univ : Set ℕ).indicator (x ∘ fun k ↦ k + 1) n +
            (Set.univ : Set ℕ).indicator (y ∘ fun k ↦ k + 1) n
        simp; rfl
      map_smul' c x := by ext n; simp }
    1 fun x ↦ by
      rw [one_mul]
      exact lp.norm_le_of_forall_eq_indicator_comp injOn_add_one fun _ ↦ rfl

@[simp]
theorem lpBackwardShift_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (x : lp (fun _ : ℕ ↦ ℂ) p) (n : ℕ) :
    lpBackwardShift p x n = x (n + 1) := by
  change (Set.univ : Set ℕ).indicator (x ∘ fun k ↦ k + 1) n = x (n + 1)
  simp [Set.indicator_of_mem]

@[simp]
theorem lpBackwardShift_single_zero (p : ℝ≥0∞) [Fact (1 ≤ p)] (z : ℂ) :
    lpBackwardShift p (lp.single p 0 z) = 0 := by
  ext n
  simp [lp.single_apply]

@[simp]
theorem lpBackwardShift_single_succ (p : ℝ≥0∞) [Fact (1 ≤ p)] (n : ℕ) (z : ℂ) :
    lpBackwardShift p (lp.single p (n + 1) z) = lp.single p n z := by
  ext k
  simp [lp.single_apply, Pi.single_apply]

theorem norm_lpBackwardShift_le (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ‖lpBackwardShift p‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one fun x ↦ by
    rw [one_mul]
    exact lp.norm_le_of_forall_eq_indicator_comp injOn_add_one fun _ ↦ rfl

/-- Unilateral forward shift on `C₀(ℕ, ℂ)`: `(S f) 0 = 0`, `(S f) (n + 1) = f n`. -/
noncomputable def c0ForwardShift : C₀(ℕ, ℂ) →L[ℂ] C₀(ℕ, ℂ) :=
  LinearMap.mkContinuous
    { toFun f := ZeroAtInftyContinuousMap.cons 0 f
      map_add' f g := by
        simpa [zero_add] using ZeroAtInftyContinuousMap.cons_add (0 : ℂ) 0 f g
      map_smul' c f := by
        simpa [smul_zero] using ZeroAtInftyContinuousMap.cons_smul c (0 : ℂ) f }
    1 fun f ↦ by simp

@[simp]
theorem c0ForwardShift_apply_zero (f : C₀(ℕ, ℂ)) : c0ForwardShift f 0 = 0 := by
  change ZeroAtInftyContinuousMap.cons 0 f 0 = 0
  simp

@[simp]
theorem c0ForwardShift_apply_succ (f : C₀(ℕ, ℂ)) (n : ℕ) : c0ForwardShift f (n + 1) = f n := by
  change ZeroAtInftyContinuousMap.cons 0 f (n + 1) = f n
  simp

@[simp]
theorem c0ForwardShift_single (n : ℕ) (z : ℂ) :
    c0ForwardShift (ZeroAtInftyContinuousMap.single n z) =
      ZeroAtInftyContinuousMap.single (n + 1) z := by
  ext k
  cases k with
  | zero => simp [ZeroAtInftyContinuousMap.single_apply]
  | succ k => simp [ZeroAtInftyContinuousMap.single_apply]

theorem norm_c0ForwardShift_le : ‖c0ForwardShift‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one (fun f ↦ by simp)

/-- Unilateral backward shift on `C₀(ℕ, ℂ)`: `(B f) n = f (n + 1)`. -/
noncomputable def c0BackwardShift : C₀(ℕ, ℂ) →L[ℂ] C₀(ℕ, ℂ) :=
  LinearMap.mkContinuous
    { toFun f := ZeroAtInftyContinuousMap.mkOfDiscrete (fun n ↦ f (n + 1))
        (f.tendsto_cofinite.comp (Nat.succ_injective.tendsto_cofinite))
      map_add' f g := by ext n; simp
      map_smul' c f := by ext n; simp }
    1 fun f ↦ by
      rw [one_mul]
      refine (ZeroAtInftyContinuousMap.norm_le (norm_nonneg f)).2 fun n ↦ ?_
      simpa using ZeroAtInftyContinuousMap.norm_coe_le_norm f (n + 1)

@[simp]
theorem c0BackwardShift_apply (f : C₀(ℕ, ℂ)) (n : ℕ) : c0BackwardShift f n = f (n + 1) := by
  change ZeroAtInftyContinuousMap.mkOfDiscrete (fun k ↦ f (k + 1)) _ n = f (n + 1)
  simp

@[simp]
theorem c0BackwardShift_single_zero (z : ℂ) :
    c0BackwardShift (ZeroAtInftyContinuousMap.single 0 z) = 0 := by
  ext n
  simp [ZeroAtInftyContinuousMap.single_apply]

@[simp]
theorem c0BackwardShift_single_succ (n : ℕ) (z : ℂ) :
    c0BackwardShift (ZeroAtInftyContinuousMap.single (n + 1) z) =
      ZeroAtInftyContinuousMap.single n z := by
  ext k
  simp [ZeroAtInftyContinuousMap.single_apply]

theorem norm_c0BackwardShift_le : ‖c0BackwardShift‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one (fun f ↦ by
    rw [one_mul]
    refine (ZeroAtInftyContinuousMap.norm_le (norm_nonneg f)).2 fun n ↦ ?_
    simpa using ZeroAtInftyContinuousMap.norm_coe_le_norm f (n + 1))

end Shifts

section BlockOperators

variable {X₁ X₂ : Type*} [NormedAddCommGroup X₁] [NormedSpace ℂ X₁]
  [NormedAddCommGroup X₂] [NormedSpace ℂ X₂]

@[simp]
theorem smul_offDiagOperator (μ : ℂ) (B : X₂ →L[ℂ] X₁) (C : X₁ →L[ℂ] X₂) :
    μ • offDiagOperator B C = offDiagOperator (μ • B) (μ • C) := by
  ext x <;> simp

theorem diagOperator_commute_blockIdempotent (A : X₁ →L[ℂ] X₁) (D : X₂ →L[ℂ] X₂) :
    Commute (diagOperator A D) (blockIdempotent X₁ X₂) := by
  ext x <;> simp [ContinuousLinearMap.mul_def]

theorem offDiagOperator_conj (U₁ : X₁ ≃L[ℂ] X₁) (U₂ : X₂ ≃L[ℂ] X₂)
    (B : X₂ →L[ℂ] X₁) (C : X₁ →L[ℂ] X₂) :
    (diagOperator (U₁ : X₁ →L[ℂ] X₁) (U₂ : X₂ →L[ℂ] X₂)).comp
      ((offDiagOperator B C).comp
        (diagOperator (U₁.symm : X₁ →L[ℂ] X₁) (U₂.symm : X₂ →L[ℂ] X₂))) =
      offDiagOperator
        ((U₁ : X₁ →L[ℂ] X₁).comp (B.comp (U₂.symm : X₂ →L[ℂ] X₂)))
        ((U₂ : X₂ →L[ℂ] X₂).comp (C.comp (U₁.symm : X₁ →L[ℂ] X₁))) := by
  ext x <;> simp

end BlockOperators

section ParityDecomposition

private lemma injOn_div_two_odd : ({k : ℕ | k % 2 = 1}).InjOn (fun k ↦ k / 2) := by
  rintro a ha b hb hab
  rw [Set.mem_ofPred_eq] at ha hb
  dsimp only at hab
  have ha' : a = 2 * (a / 2) + 1 := by simpa [ha] using (Nat.div_add_mod a 2).symm
  have hb' : b = 2 * (b / 2) + 1 := by simpa [hb] using (Nat.div_add_mod b 2).symm
  omega

private lemma injOn_div_two_even : ({k : ℕ | k % 2 = 0}).InjOn (fun k ↦ k / 2) := by
  rintro a ha b hb hab
  rw [Set.mem_ofPred_eq] at ha hb
  dsimp only at hab
  have ha' : a = 2 * (a / 2) := by simpa [ha] using (Nat.div_add_mod a 2).symm
  have hb' : b = 2 * (b / 2) := by simpa [hb] using (Nat.div_add_mod b 2).symm
  omega

private lemma injOn_two_mul_add_one : (Set.univ : Set ℕ).InjOn (fun n ↦ 2 * n + 1) := by
  intro a _ b _ h
  dsimp only at h
  omega

private lemma injOn_two_mul : (Set.univ : Set ℕ).InjOn (fun n ↦ 2 * n) := by
  intro a _ b _ h
  dsimp only at h
  omega

private lemma memℓp_parity_glue (p : ℝ≥0∞)
    (x₁ x₂ : lp (fun _ : ℕ ↦ ℂ) p) :
    Memℓp (fun k : ℕ ↦ if k % 2 = 1 then x₁ (k / 2) else x₂ (k / 2)) p := by
  have h1 : Memℓp ({k : ℕ | k % 2 = 1}.indicator (x₁ ∘ fun k ↦ k / 2)) p :=
    (lp.memℓp x₁).indicator_comp injOn_div_two_odd
  have h2 : Memℓp ({k : ℕ | k % 2 = 0}.indicator (x₂ ∘ fun k ↦ k / 2)) p :=
    (lp.memℓp x₂).indicator_comp injOn_div_two_even
  have hsum := h1.add h2
  have heq : ({k : ℕ | k % 2 = 1}.indicator (x₁ ∘ fun k ↦ k / 2) +
      {k : ℕ | k % 2 = 0}.indicator (x₂ ∘ fun k ↦ k / 2)) =
      (fun k : ℕ ↦ if k % 2 = 1 then x₁ (k / 2) else x₂ (k / 2)) := by
    ext k
    by_cases hk : k % 2 = 1
    · have hk0 : ¬(k % 2 = 0) := by omega
      simp [hk, Set.indicator_of_mem, Set.indicator_of_notMem]
    · have hk0 : k % 2 = 0 := by omega
      simp [Set.indicator_of_mem, Set.indicator_of_notMem, hk0]
  rwa [← heq]

/-- Parity decomposition of `ℓ^p(ℕ, ℂ)` into 0-based odd indices `2n + 1` (corresponding to
`e₂, e₄, ...`) and 0-based even indices `2n` (corresponding to `e₁, e₃, ...`). -/
noncomputable def lpParityEquiv (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    lp (fun _ : ℕ ↦ ℂ) p ≃L[ℂ] lp (fun _ : ℕ ↦ ℂ) p × lp (fun _ : ℕ ↦ ℂ) p :=
  let e : lp (fun _ : ℕ ↦ ℂ) p ≃ₗ[ℂ]
      lp (fun _ : ℕ ↦ ℂ) p × lp (fun _ : ℕ ↦ ℂ) p :=
    { toFun x :=
        (⟨(Set.univ : Set ℕ).indicator (x ∘ fun n ↦ 2 * n + 1),
            (lp.memℓp x).indicator_comp injOn_two_mul_add_one⟩,
          ⟨(Set.univ : Set ℕ).indicator (x ∘ fun n ↦ 2 * n),
            (lp.memℓp x).indicator_comp injOn_two_mul⟩)
      invFun p' := ⟨fun k ↦ if k % 2 = 1 then p'.1 (k / 2) else p'.2 (k / 2),
        memℓp_parity_glue p p'.1 p'.2⟩
      left_inv x := by
        ext k
        rcases Nat.even_or_odd k with ⟨n, rfl⟩ | ⟨n, rfl⟩
        · have hm : (n + n) % 2 = 0 := by omega
          have hd : (n + n) / 2 = n := by omega
          simp [hm, hd, two_mul, Set.indicator_of_mem]
        · have hm : (2 * n + 1) % 2 = 1 := by omega
          have hd : (2 * n + 1) / 2 = n := by omega
          simp [hm, hd, Set.indicator_of_mem]
      right_inv p' := by
        ext n
        · have hm : (2 * n + 1) % 2 = 1 := by omega
          have hd : (2 * n + 1) / 2 = n := by omega
          simp [hm, hd, Set.indicator_of_mem]
        · have hm : (2 * n) % 2 = 0 := by omega
          have hd : (2 * n) / 2 = n := by omega
          simp [hm, hd, Set.indicator_of_mem]
      map_add' x y := by
        ext n
        · change (Set.univ : Set ℕ).indicator ((x + y : lp _ p) ∘ fun k ↦ 2 * k + 1) n =
            (Set.univ : Set ℕ).indicator (x ∘ fun k ↦ 2 * k + 1) n +
              (Set.univ : Set ℕ).indicator (y ∘ fun k ↦ 2 * k + 1) n
          simp; rfl
        · change (Set.univ : Set ℕ).indicator ((x + y : lp _ p) ∘ fun k ↦ 2 * k) n =
            (Set.univ : Set ℕ).indicator (x ∘ fun k ↦ 2 * k) n +
              (Set.univ : Set ℕ).indicator (y ∘ fun k ↦ 2 * k) n
          simp; rfl
      map_smul' c x := by ext n <;> simp }
  e.toContinuousLinearEquivOfBounds 1 2
    (fun x ↦ by
      rw [one_mul, Prod.norm_def]
      refine max_le ?_ ?_
      · exact lp.norm_le_of_forall_eq_indicator_comp injOn_two_mul_add_one fun _ ↦ rfl
      · exact lp.norm_le_of_forall_eq_indicator_comp injOn_two_mul fun _ ↦ rfl)
    (fun p' ↦ by
      let y₁ : lp (fun _ : ℕ ↦ ℂ) p :=
        ⟨({k : ℕ | k % 2 = 1}).indicator (p'.1 ∘ fun k ↦ k / 2),
          (lp.memℓp p'.1).indicator_comp injOn_div_two_odd⟩
      let y₂ : lp (fun _ : ℕ ↦ ℂ) p :=
        ⟨({k : ℕ | k % 2 = 0}).indicator (p'.2 ∘ fun k ↦ k / 2),
          (lp.memℓp p'.2).indicator_comp injOn_div_two_even⟩
      have heq : e.symm p' = y₁ + y₂ := by
        ext k
        change (if k % 2 = 1 then p'.1 (k / 2) else p'.2 (k / 2)) = y₁ k + y₂ k
        by_cases hk : k % 2 = 1
        · have hk0 : ¬(k % 2 = 0) := by omega
          have hy1k : y₁ k = p'.1 (k / 2) := Set.indicator_of_mem (by simp [hk]) _
          have hy2k : y₂ k = 0 := Set.indicator_of_notMem (by simp [hk0]) _
          rw [ite_eq_left hk, hy1k, hy2k, add_zero]
        · have hk0 : k % 2 = 0 := by omega
          have hy1k : y₁ k = 0 := Set.indicator_of_notMem (by simp [hk]) _
          have hy2k : y₂ k = p'.2 (k / 2) := Set.indicator_of_mem (by simp [hk0]) _
          rw [ite_eq_right hk, hy1k, hy2k, zero_add]
      have hy₁ : ‖y₁‖ ≤ ‖p'.1‖ :=
        lp.norm_le_of_forall_eq_indicator_comp injOn_div_two_odd fun _ ↦ rfl
      have hy₂ : ‖y₂‖ ≤ ‖p'.2‖ :=
        lp.norm_le_of_forall_eq_indicator_comp injOn_div_two_even fun _ ↦ rfl
      calc ‖e.symm p'‖ = ‖y₁ + y₂‖ := congrArg norm heq
        _ ≤ ‖y₁‖ + ‖y₂‖ := norm_add_le _ _
        _ ≤ ‖p'.1‖ + ‖p'.2‖ := add_le_add hy₁ hy₂
        _ ≤ ‖p'‖ + ‖p'‖ := add_le_add (le_max_left _ _) (le_max_right _ _)
        _ = 2 * ‖p'‖ := by ring)

@[simp]
theorem lpParityEquiv_apply_fst (p : ℝ≥0∞) [Fact (1 ≤ p)] (x : lp (fun _ : ℕ ↦ ℂ) p) (n : ℕ) :
    (lpParityEquiv p x).1 n = x (2 * n + 1) := by
  change (Set.univ : Set ℕ).indicator (x ∘ fun k ↦ 2 * k + 1) n = x (2 * n + 1)
  simp [Set.indicator_of_mem]

@[simp]
theorem lpParityEquiv_apply_snd (p : ℝ≥0∞) [Fact (1 ≤ p)] (x : lp (fun _ : ℕ ↦ ℂ) p) (n : ℕ) :
    (lpParityEquiv p x).2 n = x (2 * n) := by
  change (Set.univ : Set ℕ).indicator (x ∘ fun k ↦ 2 * k) n = x (2 * n)
  simp [Set.indicator_of_mem]

@[simp]
theorem lpParityEquiv_symm_apply_odd (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (x₁ x₂ : lp (fun _ : ℕ ↦ ℂ) p) (n : ℕ) :
    (lpParityEquiv p).symm (x₁, x₂) (2 * n + 1) = x₁ n := by
  change (if (2 * n + 1) % 2 = 1 then x₁ ((2 * n + 1) / 2) else x₂ ((2 * n + 1) / 2)) = x₁ n
  have hmod : (2 * n + 1) % 2 = 1 := by omega
  have hdiv : (2 * n + 1) / 2 = n := by omega
  simp [hmod, hdiv]

@[simp]
theorem lpParityEquiv_symm_apply_even (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (x₁ x₂ : lp (fun _ : ℕ ↦ ℂ) p) (n : ℕ) :
    (lpParityEquiv p).symm (x₁, x₂) (2 * n) = x₂ n := by
  change (if (2 * n) % 2 = 1 then x₁ (2 * n / 2) else x₂ (2 * n / 2)) = x₂ n
  have hmod : (2 * n) % 2 = 0 := by omega
  have hdiv : (2 * n) / 2 = n := by omega
  simp [hmod, hdiv]

theorem lpParityEquiv_symm_single_left (p : ℝ≥0∞) [Fact (1 ≤ p)] (n : ℕ) (z : ℂ) :
    (lpParityEquiv p).symm (lp.single p n z, 0) = lp.single p (2 * n + 1) z := by
  ext k
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have h2 : m + m = 2 * m := by omega
    rw [h2, lpParityEquiv_symm_apply_even]
    simp [lp.single_apply, show 2 * m ≠ 2 * n + 1 by omega]
  · rw [lpParityEquiv_symm_apply_odd]
    simp [lp.single_apply, Pi.single_apply]

theorem lpParityEquiv_symm_single_right (p : ℝ≥0∞) [Fact (1 ≤ p)] (n : ℕ) (z : ℂ) :
    (lpParityEquiv p).symm (0, lp.single p n z) = lp.single p (2 * n) z := by
  ext k
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have h2 : m + m = 2 * m := by omega
    rw [h2, lpParityEquiv_symm_apply_even]
    simp [lp.single_apply, Pi.single_apply]
  · rw [lpParityEquiv_symm_apply_odd]
    simp [lp.single_apply, show 2 * m + 1 ≠ 2 * n by omega]

/-- Conjugation identity `S ~ [[0, I], [S, 0]]` on `ℓ^p(ℕ, ℂ)` (`1 ≤ p ≤ ∞`). -/
theorem lpParityEquiv_conj_forwardShift (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ((lpParityEquiv p : _ →L[ℂ] _).comp (lpForwardShift p)).comp
        ((lpParityEquiv p).symm : _ →L[ℂ] _) =
      offDiagOperator (ContinuousLinearMap.id ℂ _) (lpForwardShift p) := by
  refine ContinuousLinearMap.ext fun ⟨x₁, x₂⟩ ↦ Prod.ext ?_ ?_
  · ext n; simp
  · ext n
    cases n with
    | zero => simp
    | succ n =>
      have heq : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
      simp [heq]

/-- Conjugation identity `B ~ [[0, B], [I, 0]]` on `ℓ^p(ℕ, ℂ)` (`1 ≤ p ≤ ∞`). -/
theorem lpParityEquiv_conj_backwardShift (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ((lpParityEquiv p : _ →L[ℂ] _).comp (lpBackwardShift p)).comp
        ((lpParityEquiv p).symm : _ →L[ℂ] _) =
      offDiagOperator (lpBackwardShift p) (ContinuousLinearMap.id ℂ _) := by
  refine ContinuousLinearMap.ext fun ⟨x₁, x₂⟩ ↦ Prod.ext ?_ ?_
  · ext n; simp [show 2 * n + 1 + 1 = 2 * (n + 1) by omega]
  · ext n; simp

private def paritySumEquiv : ℕ ⊕ ℕ ≃ ℕ :=
  (Equiv.sumComm ℕ ℕ).trans Equiv.natSumNatEquivNat

private lemma paritySumEquiv_inl (n : ℕ) : paritySumEquiv (Sum.inl n) = 2 * n + 1 := by
  simp [paritySumEquiv]

private lemma paritySumEquiv_inr (n : ℕ) : paritySumEquiv (Sum.inr n) = 2 * n := by
  simp [paritySumEquiv]

/-- Parity decomposition of `C₀(ℕ, ℂ)` into 0-based odd indices `2n + 1` and 0-based even indices
`2n`. -/
noncomputable def c0ParityEquiv : C₀(ℕ, ℂ) ≃L[ℂ] C₀(ℕ, ℂ) × C₀(ℕ, ℂ) :=
  ((ZeroAtInftyContinuousMap.congrLeft ℂ ℂ
    paritySumEquiv.toHomeomorphOfDiscrete.symm).trans
    (ZeroAtInftyContinuousMap.sumEquiv ℂ ℂ)).toContinuousLinearEquiv

@[simp]
theorem c0ParityEquiv_apply_fst (f : C₀(ℕ, ℂ)) (n : ℕ) :
    (c0ParityEquiv f).1 n = f (2 * n + 1) := by
  simp [c0ParityEquiv, Equiv.toHomeomorphOfDiscrete, paritySumEquiv_inl]

@[simp]
theorem c0ParityEquiv_apply_snd (f : C₀(ℕ, ℂ)) (n : ℕ) :
    (c0ParityEquiv f).2 n = f (2 * n) := by
  simp [c0ParityEquiv, Equiv.toHomeomorphOfDiscrete, paritySumEquiv_inr]

@[simp]
theorem c0ParityEquiv_symm_apply_odd (f₁ f₂ : C₀(ℕ, ℂ)) (n : ℕ) :
    c0ParityEquiv.symm (f₁, f₂) (2 * n + 1) = f₁ n := by
  have heq : paritySumEquiv (Sum.inl n) = 2 * n + 1 := paritySumEquiv_inl n
  rw [← heq]
  simp [c0ParityEquiv, Equiv.toHomeomorphOfDiscrete]

@[simp]
theorem c0ParityEquiv_symm_apply_even (f₁ f₂ : C₀(ℕ, ℂ)) (n : ℕ) :
    c0ParityEquiv.symm (f₁, f₂) (2 * n) = f₂ n := by
  have heq : paritySumEquiv (Sum.inr n) = 2 * n := paritySumEquiv_inr n
  rw [← heq]
  simp [c0ParityEquiv, Equiv.toHomeomorphOfDiscrete]

theorem c0ParityEquiv_symm_single_left (n : ℕ) (z : ℂ) :
    c0ParityEquiv.symm (ZeroAtInftyContinuousMap.single n z, 0) =
      ZeroAtInftyContinuousMap.single (2 * n + 1) z := by
  ext k
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have h2 : m + m = 2 * m := by omega
    rw [h2, c0ParityEquiv_symm_apply_even]
    simp [ZeroAtInftyContinuousMap.single_apply, show 2 * m ≠ 2 * n + 1 by omega]
  · rw [c0ParityEquiv_symm_apply_odd]
    simp [ZeroAtInftyContinuousMap.single_apply]

theorem c0ParityEquiv_symm_single_right (n : ℕ) (z : ℂ) :
    c0ParityEquiv.symm (0, ZeroAtInftyContinuousMap.single n z) =
      ZeroAtInftyContinuousMap.single (2 * n) z := by
  ext k
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have h2 : m + m = 2 * m := by omega
    rw [h2, c0ParityEquiv_symm_apply_even]
    simp [ZeroAtInftyContinuousMap.single_apply]
  · rw [c0ParityEquiv_symm_apply_odd]
    simp [ZeroAtInftyContinuousMap.single_apply, show 2 * m + 1 ≠ 2 * n by omega]

/-- Conjugation identity `S ~ [[0, I], [S, 0]]` on `C₀(ℕ, ℂ)`. -/
theorem c0ParityEquiv_conj_forwardShift :
    ((c0ParityEquiv : _ →L[ℂ] _).comp c0ForwardShift).comp
        (c0ParityEquiv.symm : _ →L[ℂ] _) =
      offDiagOperator (ContinuousLinearMap.id ℂ _) c0ForwardShift := by
  refine ContinuousLinearMap.ext fun ⟨f₁, f₂⟩ ↦ Prod.ext ?_ ?_
  · ext n; simp
  · ext n
    cases n with
    | zero => simp
    | succ n =>
      have heq : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
      simp [heq]

/-- Conjugation identity `B ~ [[0, B], [I, 0]]` on `C₀(ℕ, ℂ)`. -/
theorem c0ParityEquiv_conj_backwardShift :
    ((c0ParityEquiv : _ →L[ℂ] _).comp c0BackwardShift).comp
        (c0ParityEquiv.symm : _ →L[ℂ] _) =
      offDiagOperator c0BackwardShift (ContinuousLinearMap.id ℂ _) := by
  refine ContinuousLinearMap.ext fun ⟨f₁, f₂⟩ ↦ Prod.ext ?_ ?_
  · ext n; simp [show 2 * n + 1 + 1 = 2 * (n + 1) by omega]
  · ext n; simp

end ParityDecomposition

end Papers.arxiv_2311_16724
