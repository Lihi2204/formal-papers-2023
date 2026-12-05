module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mitchell Rimerman, Nate Strawn, "Numerical
   Approximation of Andrews Plots with Optimal Spatial-Spectral Smoothing", arXiv:2304.13239,
   https://arxiv.org/abs/2304.13239. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_13239.SSQVEigenbasis

import Mathlib.Data.Finset.Sort

/-!
# Truncated Spatial-Spectral Operator `B_α^{(N)}`, Block Decomposition, and Eigenbasis

This module formalizes the finite-dimensional truncated tridiagonal operator `B_α^{(N)}` from
Section 3 (`numericalAndrews.tex:376-416`) of Rimerman and Strawn, *Numerical Approximation of
Andrews Plots with Optimal Spatial-Spectral Smoothing* (`arXiv:2304.13239`), using standard Lean
axioms:

1. **Truncated operator (`truncSSQVOp`)**: bounded self-adjoint linear operator on `ℓ²(ℤ; ℂ)`
   acting as `B_α` truncated to `|k| ≤ N` and vanishing for `|k| > N`, agreeing with
   `wholeLineSSQVOp α` in quadratic form on sequences supported in `|k| ≤ N`.
2. **Exact `(N + 1) ⊕ N` block decomposition (`truncSSQVOp_evenPad`, `truncSSQVOp_oddPad`,
   `truncSSQVOp_block_size_repair`)**: under `evenOddIsometry`, `truncSSQVOp α N` acts on the
   `(2N + 1)`-dimensional core `|k| ≤ N` as `B_α^E(N + 1) ⊕ B_α^O(N)` (dimensions `(N + 1) + N`),
   and we give a concrete `α = 1, N = 1` counterexample and repair to the proof of `Theorem 2`
   (`numericalAndrews.tex:406-409`), which wrote `B_δ^E(N) ⊕ B_δ^O(N)`.
3. **Sorted positive simple eigenvalues and lifted Sobolev eigenfunctions (`truncMergeTag`,
   `truncSSQVEigenvalue`, `truncSSQVEigenvector`, `truncSSQVEigenSobolev`,
   `truncSSQVOp_hermitian_unit_eigenvector_eq`)**: complete orthonormal eigenstructure of the
   nonzero spectrum of `truncSSQVOp α N` and its lifting to `AddCircle.Sobolev 1 1`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Topology
open scoped ENNReal InnerProductSpace LinearPMap Matrix Real

namespace Papers.arxiv_2304_13239

local instance instFactZeroLtOneTruncSSQV : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

section TruncatedOperator

private def truncSSQVFun (α : ℝ) (N : ℕ) (ψ : lp (fun _ : ℤ ↦ ℂ) 2) (k : ℤ) : ℂ :=
  if k.natAbs ≤ N then
    ((α * (k : ℝ) ^ 2 + 2 : ℝ) : ℂ) * ψ k -
      (if (k + 1).natAbs ≤ N then ψ (k + 1) else 0) -
      (if (k - 1).natAbs ≤ N then ψ (k - 1) else 0)
  else 0

private lemma truncSSQVFun_memℓp (α : ℝ) (N : ℕ) (ψ : lp (fun _ : ℤ ↦ ℂ) 2) :
    Memℓp (truncSSQVFun α N ψ) 2 := by
  refine memℓp_of_summable_norm_sq_int ?_
  refine summable_of_ne_finset_zero (s := Finset.Icc (-(N : ℤ)) (N : ℤ)) fun k hk ↦ ?_
  have hgt : ¬ k.natAbs ≤ N := by rw [Finset.mem_Icc] at hk; omega
  simp [truncSSQVFun, hgt]

private def truncSSQVLM (α : ℝ) (N : ℕ) : lp (fun _ : ℤ ↦ ℂ) 2 →ₗ[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 where
  toFun ψ := ⟨truncSSQVFun α N ψ, truncSSQVFun_memℓp α N ψ⟩
  map_add' φ ψ := by
    ext k
    change truncSSQVFun α N (φ + ψ) k = truncSSQVFun α N φ k + truncSSQVFun α N ψ k
    dsimp only [truncSSQVFun]
    split_ifs <;> simp <;> ring
  map_smul' c ψ := by
    ext k
    change truncSSQVFun α N (c • ψ) k = c * truncSSQVFun α N ψ k
    dsimp only [truncSSQVFun]
    split_ifs <;> simp <;> ring

private lemma truncSSQVLM_bound (α : ℝ) (N : ℕ) (ψ : lp (fun _ : ℤ ↦ ℂ) 2) :
    ‖truncSSQVLM α N ψ‖ ≤ (2 * (N : ℝ) + 1) * (|α| * (N : ℝ) ^ 2 + 4) * ‖ψ‖ := by
  let I : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
  let B : ℝ := |α| * (N : ℝ) ^ 2 + 4
  have hB0 : 0 ≤ B := by positivity
  have hcard : (I.card : ℝ) = 2 * (N : ℝ) + 1 := by
    dsimp only [I]
    rw [Int.card_Icc]
    have h : ((N : ℤ) + 1 - -(N : ℤ)).toNat = 2 * N + 1 := by omega
    rw [h]
    push_cast
    ring
  have hcoord : ∀ k : ℤ, ‖truncSSQVLM α N ψ k‖ ≤ if k ∈ I then B * ‖ψ‖ else 0 := fun k ↦ by
    change ‖truncSSQVFun α N ψ k‖ ≤ _
    dsimp only [truncSSQVFun]
    by_cases hk : k.natAbs ≤ N
    · have hkI : k ∈ I := by dsimp only [I]; rw [Finset.mem_Icc]; omega
      rw [ite_eq_left hk, ite_eq_left hkI]
      have hk_sq : (k : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 := by
        have hkN : |(k : ℝ)| ≤ (N : ℝ) := by
          have : k.natAbs ≤ N := hk
          have h1 : (k.natAbs : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr this
          simpa only [← Int.cast_abs, Nat.cast_natAbs] using h1
        have hsq := mul_self_le_mul_self (abs_nonneg (k : ℝ)) hkN
        simpa [sq_abs, ← sq] using hsq
      have hdiag : ‖((α * (k : ℝ) ^ 2 + 2 : ℝ) : ℂ)‖ ≤ |α| * (N : ℝ) ^ 2 + 2 := by
        rw [Complex.norm_real, Real.norm_eq_abs]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_of_nonneg (sq_nonneg (k : ℝ)), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        have h1 : |α| * (k : ℝ) ^ 2 ≤ |α| * (N : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left hk_sq (abs_nonneg α)
        linarith
      have hn0 : ‖ψ k‖ ≤ ‖ψ‖ := lp.norm_apply_le_norm (by norm_num) ψ k
      have hn1 : ‖if (k + 1).natAbs ≤ N then ψ (k + 1) else 0‖ ≤ ‖ψ‖ := by
        split_ifs
        · exact lp.norm_apply_le_norm (by norm_num) ψ (k + 1)
        · rw [norm_zero]; exact norm_nonneg ψ
      have hn2 : ‖if (k - 1).natAbs ≤ N then ψ (k - 1) else 0‖ ≤ ‖ψ‖ := by
        split_ifs
        · exact lp.norm_apply_le_norm (by norm_num) ψ (k - 1)
        · rw [norm_zero]; exact norm_nonneg ψ
      calc ‖((α * (k : ℝ) ^ 2 + 2 : ℝ) : ℂ) * ψ k -
              (if (k + 1).natAbs ≤ N then ψ (k + 1) else 0) -
              (if (k - 1).natAbs ≤ N then ψ (k - 1) else 0)‖
          ≤ ‖((α * (k : ℝ) ^ 2 + 2 : ℝ) : ℂ) * ψ k -
              (if (k + 1).natAbs ≤ N then ψ (k + 1) else 0)‖ +
              ‖if (k - 1).natAbs ≤ N then ψ (k - 1) else 0‖ := norm_sub_le _ _
        _ ≤ ‖((α * (k : ℝ) ^ 2 + 2 : ℝ) : ℂ) * ψ k‖ +
              ‖if (k + 1).natAbs ≤ N then ψ (k + 1) else 0‖ +
              ‖if (k - 1).natAbs ≤ N then ψ (k - 1) else 0‖ := by
            gcongr; exact norm_sub_le _ _
        _ ≤ (|α| * (N : ℝ) ^ 2 + 2) * ‖ψ‖ + ‖ψ‖ + ‖ψ‖ := by
            gcongr
            rw [norm_mul]
            exact mul_le_mul hdiag hn0 (norm_nonneg _) (by positivity)
        _ = B * ‖ψ‖ := by dsimp only [B]; ring
    · have hkI : k ∉ I := by dsimp only [I]; rw [Finset.mem_Icc]; omega
      rw [ite_eq_right hk, ite_eq_right hkI, norm_zero]
  have hsq : ‖truncSSQVLM α N ψ‖ ^ 2 ≤ ((2 * (N : ℝ) + 1) * B * ‖ψ‖) ^ 2 := by
    rw [lp_norm_sq_eq_tsum_int]
    have htsum : (∑' k : ℤ, ‖truncSSQVLM α N ψ k‖ ^ 2) =
        ∑ k ∈ I, ‖truncSSQVLM α N ψ k‖ ^ 2 := by
      refine tsum_eq_sum fun k hk ↦ ?_
      have h0 : ‖truncSSQVLM α N ψ k‖ ≤ 0 := by simpa [hk] using hcoord k
      rw [le_antisymm h0 (norm_nonneg _), sq, mul_zero]
    rw [htsum]
    have hsum_le : ∑ k ∈ I, ‖truncSSQVLM α N ψ k‖ ^ 2 ≤ ∑ _k ∈ I, (B * ‖ψ‖) ^ 2 := by
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hc := hcoord k
      rw [ite_eq_left hk] at hc
      exact pow_le_pow_left₀ (norm_nonneg _) hc 2
    rw [Finset.sum_const, nsmul_eq_mul, hcard] at hsum_le
    have h1 : (1 : ℝ) ≤ 2 * (N : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) N]
    have h2 : 2 * (N : ℝ) + 1 ≤ (2 * (N : ℝ) + 1) ^ 2 := by nlinarith
    calc ∑ k ∈ I, ‖truncSSQVLM α N ψ k‖ ^ 2
        ≤ (2 * (N : ℝ) + 1) * (B * ‖ψ‖) ^ 2 := hsum_le
      _ ≤ (2 * (N : ℝ) + 1) ^ 2 * (B * ‖ψ‖) ^ 2 :=
          mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
      _ = ((2 * (N : ℝ) + 1) * B * ‖ψ‖) ^ 2 := by ring
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- The truncated tridiagonal operator `B_α^{(N)}` on `ℓ²(ℤ; ℂ)` (`numericalAndrews.tex:377-382`),
acting as `B_α` truncated to `|k| ≤ N` and zero outside `|k| ≤ N`. -/
def truncSSQVOp (α : ℝ) (N : ℕ) : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 :=
  (truncSSQVLM α N).mkContinuous ((2 * (N : ℝ) + 1) * (|α| * (N : ℝ) ^ 2 + 4))
    (truncSSQVLM_bound α N)

@[simp]
theorem truncSSQVOp_apply (α : ℝ) (N : ℕ) (ψ : lp (fun _ : ℤ ↦ ℂ) 2) (k : ℤ) :
    truncSSQVOp α N ψ k =
      if k.natAbs ≤ N then
        ((α * (k : ℝ) ^ 2 + 2 : ℝ) : ℂ) * ψ k -
          (if (k + 1).natAbs ≤ N then ψ (k + 1) else 0) -
          (if (k - 1).natAbs ≤ N then ψ (k - 1) else 0)
      else 0 := by
  unfold truncSSQVOp truncSSQVLM truncSSQVFun; rfl

theorem truncSSQVOp_apply_eq_zero_of_gt (α : ℝ) (N : ℕ) {ψ : lp (fun _ : ℤ ↦ ℂ) 2}
    (hψ : ∀ k : ℤ, k.natAbs ≤ N → ψ k = 0) :
    truncSSQVOp α N ψ = 0 := by
  ext k
  rw [truncSSQVOp_apply, lp.coeFn_zero, Pi.zero_apply]
  split_ifs <;> simp_all

theorem inner_truncSSQVOp_symm (α : ℝ) (N : ℕ) (φ ψ : lp (fun _ : ℤ ↦ ℂ) 2) :
    ⟪truncSSQVOp α N φ, ψ⟫_ℂ = ⟪φ, truncSSQVOp α N ψ⟫_ℂ := by
  let I : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
  let I₁ : Finset ℤ := Finset.Icc (-(N : ℤ)) ((N : ℤ) - 1)
  let I₂ : Finset ℤ := Finset.Icc (-(N : ℤ) + 1) (N : ℤ)
  have hI : ∀ k : ℤ, k.natAbs ≤ N ↔ k ∈ I := fun k ↦ by
    dsimp only [I]; rw [Finset.mem_Icc]; omega
  have hI₁ : ∀ k : ℤ, k.natAbs ≤ N ∧ (k + 1).natAbs ≤ N ↔ k ∈ I₁ := fun k ↦ by
    dsimp only [I₁]; rw [Finset.mem_Icc]; omega
  have hI₂ : ∀ k : ℤ, k.natAbs ≤ N ∧ (k - 1).natAbs ≤ N ↔ k ∈ I₂ := fun k ↦ by
    dsimp only [I₂]; rw [Finset.mem_Icc]; omega
  have hreal : ∀ k : ℤ, star (((α * (k : ℝ) ^ 2 + 2 : ℝ) : ℂ)) = ((α * (k : ℝ) ^ 2 + 2 : ℝ) : ℂ) :=
    fun k ↦ Complex.conj_ofReal _
  have hL : ⟪truncSSQVOp α N φ, ψ⟫_ℂ =
      (∑ k ∈ I, ((α * (k : ℝ) ^ 2 + 2 : ℝ) : ℂ) * star (φ k) * ψ k) -
        (∑ k ∈ I₁, star (φ (k + 1)) * ψ k) -
        (∑ k ∈ I₂, star (φ (k - 1)) * ψ k) := by
    rw [lp.inner_eq_tsum, tsum_eq_sum (s := I) fun k hk ↦ by
      have hgt : ¬ k.natAbs ≤ N := fun h ↦ hk ((hI k).mp h)
      simp [truncSSQVOp_apply, hgt]]
    have hterm : ∀ k ∈ I, ⟪truncSSQVOp α N φ k, ψ k⟫_ℂ =
        ((α * (k : ℝ) ^ 2 + 2 : ℝ) : ℂ) * star (φ k) * ψ k -
          (if k ∈ I₁ then star (φ (k + 1)) * ψ k else 0) -
          (if k ∈ I₂ then star (φ (k - 1)) * ψ k else 0) := fun k hk ↦ by
      have hkN := (hI k).mpr hk
      rw [RCLike.inner_apply, truncSSQVOp_apply, ite_eq_left hkN, ← Complex.star_def]
      by_cases h1 : (k + 1).natAbs ≤ N <;> by_cases h2 : (k - 1).natAbs ≤ N
      · have m1 : k ∈ I₁ := (hI₁ k).mp ⟨hkN, h1⟩
        have m2 : k ∈ I₂ := (hI₂ k).mp ⟨hkN, h2⟩
        simp only [h1, h2, m1, m2, ↓reduceIte, star_sub, star_mul', hreal k]
        ring
      · have m1 : k ∈ I₁ := (hI₁ k).mp ⟨hkN, h1⟩
        have m2 : k ∉ I₂ := fun hm ↦ h2 ((hI₂ k).mpr hm).2
        simp only [h1, h2, m1, m2, ↓reduceIte, star_sub, star_mul', hreal k, star_zero]
        ring
      · have m1 : k ∉ I₁ := fun hm ↦ h1 ((hI₁ k).mpr hm).2
        have m2 : k ∈ I₂ := (hI₂ k).mp ⟨hkN, h2⟩
        simp only [h1, h2, m1, m2, ↓reduceIte, star_sub, star_mul', hreal k, star_zero]
        ring
      · have m1 : k ∉ I₁ := fun hm ↦ h1 ((hI₁ k).mpr hm).2
        have m2 : k ∉ I₂ := fun hm ↦ h2 ((hI₂ k).mpr hm).2
        simp only [h1, h2, m1, m2, ↓reduceIte, star_sub, star_mul', hreal k, star_zero]
        ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    have hs1 : (∑ k ∈ I, if k ∈ I₁ then star (φ (k + 1)) * ψ k else 0) =
        ∑ k ∈ I₁, star (φ (k + 1)) * ψ k := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter]
      have hsub : I₁ ⊆ I := fun k hk ↦ by
        dsimp only [I, I₁] at hk ⊢; rw [Finset.mem_Icc] at hk ⊢; omega
      rw [Finset.inter_eq_right.mpr hsub]
    have hs2 : (∑ k ∈ I, if k ∈ I₂ then star (φ (k - 1)) * ψ k else 0) =
        ∑ k ∈ I₂, star (φ (k - 1)) * ψ k := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter]
      have hsub : I₂ ⊆ I := fun k hk ↦ by
        dsimp only [I, I₂] at hk ⊢; rw [Finset.mem_Icc] at hk ⊢; omega
      rw [Finset.inter_eq_right.mpr hsub]
    rw [hs1, hs2]
  have hR : ⟪φ, truncSSQVOp α N ψ⟫_ℂ =
      (∑ k ∈ I, ((α * (k : ℝ) ^ 2 + 2 : ℝ) : ℂ) * star (φ k) * ψ k) -
        (∑ k ∈ I₁, star (φ k) * ψ (k + 1)) -
        (∑ k ∈ I₂, star (φ k) * ψ (k - 1)) := by
    rw [lp.inner_eq_tsum, tsum_eq_sum (s := I) fun k hk ↦ by
      have hgt : ¬ k.natAbs ≤ N := fun h ↦ hk ((hI k).mp h)
      simp [truncSSQVOp_apply, hgt]]
    have hterm : ∀ k ∈ I, ⟪φ k, truncSSQVOp α N ψ k⟫_ℂ =
        ((α * (k : ℝ) ^ 2 + 2 : ℝ) : ℂ) * star (φ k) * ψ k -
          (if k ∈ I₁ then star (φ k) * ψ (k + 1) else 0) -
          (if k ∈ I₂ then star (φ k) * ψ (k - 1) else 0) := fun k hk ↦ by
      have hkN := (hI k).mpr hk
      rw [RCLike.inner_apply, truncSSQVOp_apply, ite_eq_left hkN, ← Complex.star_def]
      by_cases h1 : (k + 1).natAbs ≤ N <;> by_cases h2 : (k - 1).natAbs ≤ N
      · have m1 : k ∈ I₁ := (hI₁ k).mp ⟨hkN, h1⟩
        have m2 : k ∈ I₂ := (hI₂ k).mp ⟨hkN, h2⟩
        simp only [h1, h2, m1, m2, ↓reduceIte]; ring
      · have m1 : k ∈ I₁ := (hI₁ k).mp ⟨hkN, h1⟩
        have m2 : k ∉ I₂ := fun hm ↦ h2 ((hI₂ k).mpr hm).2
        simp only [h1, h2, m1, m2, ↓reduceIte]; ring
      · have m1 : k ∉ I₁ := fun hm ↦ h1 ((hI₁ k).mpr hm).2
        have m2 : k ∈ I₂ := (hI₂ k).mp ⟨hkN, h2⟩
        simp only [h1, h2, m1, m2, ↓reduceIte]; ring
      · have m1 : k ∉ I₁ := fun hm ↦ h1 ((hI₁ k).mpr hm).2
        have m2 : k ∉ I₂ := fun hm ↦ h2 ((hI₂ k).mpr hm).2
        simp only [h1, h2, m1, m2, ↓reduceIte]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    have hs1 : (∑ k ∈ I, if k ∈ I₁ then star (φ k) * ψ (k + 1) else 0) =
        ∑ k ∈ I₁, star (φ k) * ψ (k + 1) := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter]
      have hsub : I₁ ⊆ I := fun k hk ↦ by
        dsimp only [I, I₁] at hk ⊢; rw [Finset.mem_Icc] at hk ⊢; omega
      rw [Finset.inter_eq_right.mpr hsub]
    have hs2 : (∑ k ∈ I, if k ∈ I₂ then star (φ k) * ψ (k - 1) else 0) =
        ∑ k ∈ I₂, star (φ k) * ψ (k - 1) := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter]
      have hsub : I₂ ⊆ I := fun k hk ↦ by
        dsimp only [I, I₂] at hk ⊢; rw [Finset.mem_Icc] at hk ⊢; omega
      rw [Finset.inter_eq_right.mpr hsub]
    rw [hs1, hs2]
  have hshift1 : (∑ k ∈ I₂, star (φ (k - 1)) * ψ k) = ∑ k ∈ I₁, star (φ k) * ψ (k + 1) := by
    refine Finset.sum_bij (fun k _ ↦ k - 1) (fun k hk ↦ ?_) (fun a _ b _ hab ↦ by omega)
      (fun k hk ↦ ⟨k + 1, ?_, by omega⟩) (fun k _ ↦ by simp only [sub_add_cancel])
    · dsimp only [I₁, I₂] at hk ⊢; rw [Finset.mem_Icc] at hk ⊢; omega
    · dsimp only [I₁, I₂] at hk ⊢; rw [Finset.mem_Icc] at hk ⊢; omega
  have hshift2 : (∑ k ∈ I₁, star (φ (k + 1)) * ψ k) = ∑ k ∈ I₂, star (φ k) * ψ (k - 1) := by
    refine Finset.sum_bij (fun k _ ↦ k + 1) (fun k hk ↦ ?_) (fun a _ b _ hab ↦ by omega)
      (fun k hk ↦ ⟨k - 1, ?_, by omega⟩) (fun k _ ↦ by simp only [add_sub_cancel_right])
    · dsimp only [I₁, I₂] at hk ⊢; rw [Finset.mem_Icc] at hk ⊢; omega
    · dsimp only [I₁, I₂] at hk ⊢; rw [Finset.mem_Icc] at hk ⊢; omega
  rw [hL, hR, hshift1, hshift2]
  ring

theorem isSelfAdjoint_truncSSQVOp (α : ℝ) (N : ℕ) : IsSelfAdjoint (truncSSQVOp α N) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  exact fun φ ψ ↦ inner_truncSSQVOp_symm α N φ ψ

theorem mem_wholeLineSSQVOp_domain_of_support (α : ℝ) (N : ℕ) {ψ : lp (fun _ : ℤ ↦ ℂ) 2}
    (hψ : ∀ k : ℤ, N < k.natAbs → ψ k = 0) :
    ψ ∈ (wholeLineSSQVOp α).domain := by
  rw [mem_wholeLineSSQVOp_domain_iff]
  refine memℓp_of_summable_norm_sq_int ?_
  refine summable_of_ne_finset_zero (s := Finset.Icc (-(N : ℤ)) (N : ℤ)) fun k hk ↦ ?_
  have hgt : N < k.natAbs := by rw [Finset.mem_Icc] at hk; omega
  simp [hψ k hgt]

theorem inner_wholeLineSSQVOp_eq_truncSSQVOp_of_support (α : ℝ) (N : ℕ)
    {φ ψ : lp (fun _ : ℤ ↦ ℂ) 2} (hφ : ∀ k : ℤ, N < k.natAbs → φ k = 0)
    (hψ : ∀ k : ℤ, N < k.natAbs → ψ k = 0) :
    ⟪φ, wholeLineSSQVOp α ⟨ψ, mem_wholeLineSSQVOp_domain_of_support α N hψ⟩⟫_ℂ =
      ⟪φ, truncSSQVOp α N ψ⟫_ℂ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun k ↦ ?_
  by_cases hk : k.natAbs ≤ N
  · have hwhole : wholeLineSSQVOp α ⟨ψ, mem_wholeLineSSQVOp_domain_of_support α N hψ⟩ k =
        truncSSQVOp α N ψ k := by
      rw [wholeLineSSQVOp_apply, truncSSQVOp_apply, ite_eq_left hk]
      have h1 : (if (k + 1).natAbs ≤ N then ψ (k + 1) else 0) = ψ (k + 1) := by
        split_ifs with hk1
        · rfl
        · exact (hψ (k + 1) (Nat.lt_of_not_ge hk1)).symm
      have h2 : (if (k - 1).natAbs ≤ N then ψ (k - 1) else 0) = ψ (k - 1) := by
        split_ifs with hk2
        · rfl
        · exact (hψ (k - 1) (Nat.lt_of_not_ge hk2)).symm
      rw [h1, h2]
      change -(ψ (k + 1)) + ((α * (k : ℝ) ^ 2 + 2 : ℝ) : ℂ) * ψ k - ψ (k - 1) = _
      ring
    rw [hwhole]
  · have hk_gt : N < k.natAbs := Nat.lt_of_not_ge hk
    simp [hφ k hk_gt]

theorem spatialSpectralQuadForm_eq_re_inner_truncSSQVOp_of_support {α : ℝ} (hα : 0 ≤ α) (N : ℕ)
    {f : AddCircle.Sobolev 1 1} (hf : ∀ k : ℤ, N < k.natAbs → f.coeff k = 0) :
    let ψ := fourierSeqCLM (AddCircle.Sobolev.inclusion (Nat.zero_le 1) f)
    spatialSpectralQuadForm α f = RCLike.re ⟪ψ, truncSSQVOp α N ψ⟫_ℂ := by
  intro ψ
  have hsupp : ∀ k : ℤ, N < k.natAbs → ψ k = 0 := fun k hk ↦ by
    simp only [ψ, fourierSeqCLM_apply, AddCircle.Sobolev.coeff_inclusion]
    exact hf k hk
  have hdom := mem_wholeLineSSQVOp_domain_of_support α N hsupp
  rw [(spatialSpectralQuadForm_eq_re_inner hα f hdom).2.2.1,
    inner_wholeLineSSQVOp_eq_truncSSQVOp_of_support α N hsupp hsupp]

end TruncatedOperator

section BlockDecomposition

private lemma pmap_congr_fun_trunc {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {T S : H →ₗ.[ℂ] H} (h : T = S) {x : H} (hx : x ∈ T.domain) (hx' : x ∈ S.domain) :
    T ⟨x, hx⟩ = S ⟨x, hx'⟩ := by
  subst h; rfl

private lemma maximalHalfLineJacobi_padFinVecToLp_lt {a b : ℕ → ℝ} {M : ℕ} (u : Fin M → ℝ)
    (hu : JacobiOperator.padFinVecToLp u ∈ (JacobiOperator.maximalHalfLineJacobi a b).domain)
    {n : ℕ} (hn : n < M) :
    JacobiOperator.maximalHalfLineJacobi a b ⟨JacobiOperator.padFinVecToLp u, hu⟩ n =
      ((JacobiOperator.finiteJacobiMatrix a b M *ᵥ u) ⟨n, hn⟩ : ℂ) := by
  rw [JacobiOperator.maximalHalfLineJacobi_apply, JacobiOperator.finiteJacobiMatrix_mulVec]
  cases n with
  | zero =>
    rw [JacobiOperator.halfLineFormalDiff_zero]
    have h0' : ¬ 0 < (0 : ℕ) := by omega
    rw [dite_eq_right h0', zero_add, JacobiOperator.padFinVecToLp_apply_lt u hn]
    by_cases h1 : 1 < M
    · rw [dite_eq_left h1, JacobiOperator.padFinVecToLp_apply_lt u h1]; push_cast; ring
    · rw [dite_eq_right h1, JacobiOperator.padFinVecToLp_apply_ge u (Nat.le_of_not_lt h1)]
      push_cast; ring
  | succ m =>
    rw [JacobiOperator.halfLineFormalDiff_succ]
    have hm_pos : 0 < m + 1 := Nat.succ_pos m
    rw [dite_eq_left hm_pos, JacobiOperator.padFinVecToLp_apply_lt u hn,
      JacobiOperator.padFinVecToLp_apply_lt u (Nat.lt_trans (Nat.lt_succ_self m) hn)]
    dsimp only [Fin.val_mk]
    have hsub : (⟨m + 1 - 1, Nat.lt_trans (Nat.sub_lt hm_pos Nat.one_pos) hn⟩ : Fin M) =
        ⟨m, Nat.lt_trans (Nat.lt_succ_self m) hn⟩ := Fin.ext (by simp)
    rw [hsub]
    simp only [Nat.add_sub_cancel]
    by_cases h2 : m + 1 + 1 < M
    · rw [dite_eq_left h2, JacobiOperator.padFinVecToLp_apply_lt u h2]; push_cast; ring
    · rw [dite_eq_right h2, JacobiOperator.padFinVecToLp_apply_ge u (Nat.le_of_not_lt h2)]
      push_cast; ring

theorem truncSSQVOp_evenPad (α : ℝ) (N : ℕ) (u : Fin (N + 1) → ℝ) :
    truncSSQVOp α N
        (evenOddIsometry.symm (WithLp.toLp 2 (JacobiOperator.padFinVecToLp u, 0))) =
      evenOddIsometry.symm (WithLp.toLp 2
        (JacobiOperator.padFinVecToLp (finiteEvenMat α (N + 1) *ᵥ u), 0)) := by
  let ψ : lp (fun _ : ℤ ↦ ℂ) 2 :=
    evenOddIsometry.symm (WithLp.toLp 2 (JacobiOperator.padFinVecToLp u, 0))
  have hsupp : ∀ k : ℤ, N < k.natAbs → ψ k = 0 := fun k hk ↦ by
    dsimp only [ψ]
    cases k with
    | ofNat n =>
      cases n with
      | zero => simp at hk
      | succ m =>
        rw [show Int.ofNat (m + 1) = ((m + 1 : ℕ) : ℤ) by rfl, evenOddIsometry_symm_nat_succ]
        have hm : N + 1 ≤ m + 1 := by simp at hk; omega
        simp [JacobiOperator.padFinVecToLp_apply_ge u hm]
    | negSucc m =>
      rw [show Int.negSucc m = -((m + 1 : ℕ) : ℤ) by rfl, evenOddIsometry_symm_neg_succ]
      have hm : N + 1 ≤ m + 1 := by simp at hk; omega
      simp [JacobiOperator.padFinVecToLp_apply_ge u hm]
  have hdom : ψ ∈ (wholeLineSSQVOp α).domain := mem_wholeLineSSQVOp_domain_of_support α N hsupp
  have hu_dom : JacobiOperator.padFinVecToLp u ∈ (opEven α).domain :=
    padFinVecToLp_mem_opEven_domain α u
  have hprod_dom : WithLp.toLp 2 (JacobiOperator.padFinVecToLp u, (0 : lp (fun _ : ℕ ↦ ℂ) 2)) ∈
      (prodDirectOp (opEven α) (opOdd α)).domain :=
    mem_prodDirectOp_domain.mpr ⟨hu_dom, (opOdd α).domain.zero_mem⟩
  have hwhole : (wholeLineSSQVOp α ⟨ψ, hdom⟩ : lp (fun _ : ℤ ↦ ℂ) 2) =
      evenOddIsometry.symm (WithLp.toLp 2
        (opEven α ⟨JacobiOperator.padFinVecToLp u, hu_dom⟩, 0)) := by
    have hdom' : ψ ∈ (LinearPMap.unitaryConj evenOddIsometry.symm
        (prodDirectOp (opEven α) (opOdd α))).domain := by
      simpa only [wholeLineSSQVOp_def] using hdom
    have huc := LinearPMap.unitaryConj_apply evenOddIsometry.symm
      (prodDirectOp (opEven α) (opOdd α)) ⟨ψ, hdom'⟩
    have hψ_sub : (⟨evenOddIsometry.symm.symm ψ,
        (LinearPMap.mem_unitaryConj_domain_iff (U := evenOddIsometry.symm)
          (A := prodDirectOp (opEven α) (opOdd α))).mp hdom'⟩ :
        (prodDirectOp (opEven α) (opOdd α)).domain) =
        ⟨WithLp.toLp 2 (JacobiOperator.padFinVecToLp u, 0), hprod_dom⟩ :=
      Subtype.ext (by simp [ψ])
    rw [pmap_congr_fun_trunc (wholeLineSSQVOp_def α) hdom hdom', huc, hψ_sub,
      prodDirectOp_apply_toLp ⟨_, hu_dom⟩ ⟨0, (opOdd α).domain.zero_mem⟩]
    have hz : (opOdd α ⟨0, (opOdd α).domain.zero_mem⟩ : lp (fun _ : ℕ ↦ ℂ) 2) = 0 :=
      (opOdd α).map_zero
    rw [hz]
  ext k
  by_cases hk : k.natAbs ≤ N
  · have htrunc_k : truncSSQVOp α N ψ k = wholeLineSSQVOp α ⟨ψ, hdom⟩ k := by
      rw [truncSSQVOp_apply, ite_eq_left hk, wholeLineSSQVOp_apply]
      have h1 : (if (k + 1).natAbs ≤ N then ψ (k + 1) else 0) = ψ (k + 1) := by
        split_ifs with hk1
        · rfl
        · exact (hsupp (k + 1) (Nat.lt_of_not_ge hk1)).symm
      have h2 : (if (k - 1).natAbs ≤ N then ψ (k - 1) else 0) = ψ (k - 1) := by
        split_ifs with hk2
        · rfl
        · exact (hsupp (k - 1) (Nat.lt_of_not_ge hk2)).symm
      rw [h1, h2]
      change _ = -(ψ (k + 1)) + ((α * (k : ℝ) ^ 2 + 2 : ℝ) : ℂ) * ψ k - ψ (k - 1)
      ring
    rw [show truncSSQVOp α N ψ k = (wholeLineSSQVOp α ⟨ψ, hdom⟩ : lp (fun _ : ℤ ↦ ℂ) 2) k from
      htrunc_k, hwhole]
    have heven_lt : ∀ {n : ℕ} (hn : n < N + 1),
        opEven α ⟨JacobiOperator.padFinVecToLp u, hu_dom⟩ n =
          JacobiOperator.padFinVecToLp (finiteEvenMat α (N + 1) *ᵥ u) n := fun {n} hn ↦ by
      rw [JacobiOperator.padFinVecToLp_apply_lt _ hn, finiteEvenMat_def]
      have hdom_raw : JacobiOperator.padFinVecToLp u ∈
          (JacobiOperator.maximalHalfLineJacobi jacobiAEven (jacobiBEven α)).domain := by
        simpa only [opEven_def] using hu_dom
      rw [pmap_congr_fun_trunc (opEven_def α) hu_dom hdom_raw]
      exact maximalHalfLineJacobi_padFinVecToLp_lt u hdom_raw hn
    cases k with
    | ofNat n =>
      cases n with
      | zero =>
        rw [show Int.ofNat 0 = (0 : ℤ) by rfl, evenOddIsometry_symm_zero,
          evenOddIsometry_symm_zero, WithLp.toLp_fst, WithLp.toLp_fst]
        exact heven_lt (Nat.zero_lt_succ N)
      | succ m =>
        rw [show Int.ofNat (m + 1) = ((m + 1 : ℕ) : ℤ) by rfl,
          evenOddIsometry_symm_nat_succ, evenOddIsometry_symm_nat_succ,
          WithLp.toLp_fst, WithLp.toLp_fst, WithLp.toLp_snd, WithLp.toLp_snd]
        have hm : m + 1 < N + 1 := by simp at hk; omega
        rw [heven_lt hm]
    | negSucc m =>
      rw [show Int.negSucc m = -((m + 1 : ℕ) : ℤ) by rfl,
        evenOddIsometry_symm_neg_succ, evenOddIsometry_symm_neg_succ,
        WithLp.toLp_fst, WithLp.toLp_fst, WithLp.toLp_snd, WithLp.toLp_snd]
      have hm : m + 1 < N + 1 := by simp at hk; omega
      rw [heven_lt hm]
  · rw [truncSSQVOp_apply, ite_eq_right hk]
    have hgt : N < k.natAbs := Nat.lt_of_not_ge hk
    cases k with
    | ofNat n =>
      cases n with
      | zero => simp at hgt
      | succ m =>
        rw [show Int.ofNat (m + 1) = ((m + 1 : ℕ) : ℤ) by rfl, evenOddIsometry_symm_nat_succ]
        have hm : N + 1 ≤ m + 1 := by simp at hgt; omega
        simp [JacobiOperator.padFinVecToLp_apply_ge _ hm]
    | negSucc m =>
      rw [show Int.negSucc m = -((m + 1 : ℕ) : ℤ) by rfl, evenOddIsometry_symm_neg_succ]
      have hm : N + 1 ≤ m + 1 := by simp at hgt; omega
      simp [JacobiOperator.padFinVecToLp_apply_ge _ hm]

theorem truncSSQVOp_oddPad (α : ℝ) (N : ℕ) (v : Fin N → ℝ) :
    truncSSQVOp α N
        (evenOddIsometry.symm (WithLp.toLp 2 (0, JacobiOperator.padFinVecToLp v))) =
      evenOddIsometry.symm (WithLp.toLp 2
        (0, JacobiOperator.padFinVecToLp (finiteOddMat α N *ᵥ v))) := by
  let ψ : lp (fun _ : ℤ ↦ ℂ) 2 :=
    evenOddIsometry.symm (WithLp.toLp 2 (0, JacobiOperator.padFinVecToLp v))
  have hsupp : ∀ k : ℤ, N < k.natAbs → ψ k = 0 := fun k hk ↦ by
    dsimp only [ψ]
    cases k with
    | ofNat n =>
      cases n with
      | zero => simp at hk
      | succ m =>
        rw [show Int.ofNat (m + 1) = ((m + 1 : ℕ) : ℤ) by rfl, evenOddIsometry_symm_nat_succ]
        have hm : N ≤ m := by simp at hk; omega
        simp [JacobiOperator.padFinVecToLp_apply_ge v hm]
    | negSucc m =>
      rw [show Int.negSucc m = -((m + 1 : ℕ) : ℤ) by rfl, evenOddIsometry_symm_neg_succ]
      have hm : N ≤ m := by simp at hk; omega
      simp [JacobiOperator.padFinVecToLp_apply_ge v hm]
  have hdom : ψ ∈ (wholeLineSSQVOp α).domain := mem_wholeLineSSQVOp_domain_of_support α N hsupp
  have hv_dom : JacobiOperator.padFinVecToLp v ∈ (opOdd α).domain :=
    padFinVecToLp_mem_opOdd_domain α v
  have hprod_dom : WithLp.toLp 2 ((0 : lp (fun _ : ℕ ↦ ℂ) 2), JacobiOperator.padFinVecToLp v) ∈
      (prodDirectOp (opEven α) (opOdd α)).domain :=
    mem_prodDirectOp_domain.mpr ⟨(opEven α).domain.zero_mem, hv_dom⟩
  have hwhole : (wholeLineSSQVOp α ⟨ψ, hdom⟩ : lp (fun _ : ℤ ↦ ℂ) 2) =
      evenOddIsometry.symm (WithLp.toLp 2
        (0, opOdd α ⟨JacobiOperator.padFinVecToLp v, hv_dom⟩)) := by
    have hdom' : ψ ∈ (LinearPMap.unitaryConj evenOddIsometry.symm
        (prodDirectOp (opEven α) (opOdd α))).domain := by
      simpa only [wholeLineSSQVOp_def] using hdom
    have huc := LinearPMap.unitaryConj_apply evenOddIsometry.symm
      (prodDirectOp (opEven α) (opOdd α)) ⟨ψ, hdom'⟩
    have hψ_sub : (⟨evenOddIsometry.symm.symm ψ,
        (LinearPMap.mem_unitaryConj_domain_iff (U := evenOddIsometry.symm)
          (A := prodDirectOp (opEven α) (opOdd α))).mp hdom'⟩ :
        (prodDirectOp (opEven α) (opOdd α)).domain) =
        ⟨WithLp.toLp 2 (0, JacobiOperator.padFinVecToLp v), hprod_dom⟩ :=
      Subtype.ext (by simp [ψ])
    rw [pmap_congr_fun_trunc (wholeLineSSQVOp_def α) hdom hdom', huc, hψ_sub,
      prodDirectOp_apply_toLp ⟨0, (opEven α).domain.zero_mem⟩ ⟨_, hv_dom⟩]
    have hz : (opEven α ⟨0, (opEven α).domain.zero_mem⟩ : lp (fun _ : ℕ ↦ ℂ) 2) = 0 :=
      (opEven α).map_zero
    rw [hz]
  ext k
  by_cases hk : k.natAbs ≤ N
  · have htrunc_k : truncSSQVOp α N ψ k = wholeLineSSQVOp α ⟨ψ, hdom⟩ k := by
      rw [truncSSQVOp_apply, ite_eq_left hk, wholeLineSSQVOp_apply]
      have h1 : (if (k + 1).natAbs ≤ N then ψ (k + 1) else 0) = ψ (k + 1) := by
        split_ifs with hk1
        · rfl
        · exact (hsupp (k + 1) (Nat.lt_of_not_ge hk1)).symm
      have h2 : (if (k - 1).natAbs ≤ N then ψ (k - 1) else 0) = ψ (k - 1) := by
        split_ifs with hk2
        · rfl
        · exact (hsupp (k - 1) (Nat.lt_of_not_ge hk2)).symm
      rw [h1, h2]
      change _ = -(ψ (k + 1)) + ((α * (k : ℝ) ^ 2 + 2 : ℝ) : ℂ) * ψ k - ψ (k - 1)
      ring
    rw [show truncSSQVOp α N ψ k = (wholeLineSSQVOp α ⟨ψ, hdom⟩ : lp (fun _ : ℤ ↦ ℂ) 2) k from
      htrunc_k, hwhole]
    have hodd_lt : ∀ {n : ℕ} (hn : n < N),
        opOdd α ⟨JacobiOperator.padFinVecToLp v, hv_dom⟩ n =
          JacobiOperator.padFinVecToLp (finiteOddMat α N *ᵥ v) n := fun {n} hn ↦ by
      rw [JacobiOperator.padFinVecToLp_apply_lt _ hn, finiteOddMat_def]
      have hdom_raw : JacobiOperator.padFinVecToLp v ∈
          (JacobiOperator.maximalHalfLineJacobi jacobiAOdd (jacobiBOdd α)).domain := by
        simpa only [opOdd_def] using hv_dom
      rw [pmap_congr_fun_trunc (opOdd_def α) hv_dom hdom_raw]
      exact maximalHalfLineJacobi_padFinVecToLp_lt v hdom_raw hn
    cases k with
    | ofNat n =>
      cases n with
      | zero =>
        rw [show Int.ofNat 0 = (0 : ℤ) by rfl, evenOddIsometry_symm_zero,
          evenOddIsometry_symm_zero]
        simp
      | succ m =>
        rw [show Int.ofNat (m + 1) = ((m + 1 : ℕ) : ℤ) by rfl,
          evenOddIsometry_symm_nat_succ, evenOddIsometry_symm_nat_succ,
          WithLp.toLp_fst, WithLp.toLp_fst, WithLp.toLp_snd, WithLp.toLp_snd]
        have hm : m < N := by simp at hk; omega
        rw [hodd_lt hm]
    | negSucc m =>
      rw [show Int.negSucc m = -((m + 1 : ℕ) : ℤ) by rfl,
        evenOddIsometry_symm_neg_succ, evenOddIsometry_symm_neg_succ,
        WithLp.toLp_fst, WithLp.toLp_fst, WithLp.toLp_snd, WithLp.toLp_snd]
      have hm : m < N := by simp at hk; omega
      rw [hodd_lt hm]
  · rw [truncSSQVOp_apply, ite_eq_right hk]
    have hgt : N < k.natAbs := Nat.lt_of_not_ge hk
    cases k with
    | ofNat n =>
      cases n with
      | zero => simp at hgt
      | succ m =>
        rw [show Int.ofNat (m + 1) = ((m + 1 : ℕ) : ℤ) by rfl, evenOddIsometry_symm_nat_succ]
        have hm : N ≤ m := by simp at hgt; omega
        simp [JacobiOperator.padFinVecToLp_apply_ge _ hm]
    | negSucc m =>
      rw [show Int.negSucc m = -((m + 1 : ℕ) : ℤ) by rfl, evenOddIsometry_symm_neg_succ]
      have hm : N ≤ m := by simp at hgt; omega
      simp [JacobiOperator.padFinVecToLp_apply_ge _ hm]

/-- **Block-Size Repair for the Proof of Theorem 2 (`numericalAndrews.tex:406-409`)**:
for `α = 1, N = 1`, `ψ₀ := e_{-1} + 2 e_0 + e_1 ≠ 0` is an exact eigenvector of `truncSSQVOp 1 1`
with eigenvalue `1` (`B_1^E(2) ⊕ B_1^O(1)` has dimension `3` and spectrum `{1, 3, 4}`), whereas
the matrix `B_1^E(1) ⊕ B_1^O(1)` written in the paper has dimension `2 ≠ 3`, trace `5 ≠ 8`, and
neither block has eigenvalue `1`. -/
theorem truncSSQVOp_block_size_repair :
    let ψ₀ : lp (fun _ : ℤ ↦ ℂ) 2 := lpZBasis (-1) + (2 : ℂ) • lpZBasis 0 + lpZBasis 1
    ψ₀ ≠ 0 ∧ truncSSQVOp 1 1 ψ₀ = (1 : ℂ) • ψ₀ ∧
      Fintype.card (Fin 1 ⊕ Fin 1) ≠ 2 * 1 + 1 ∧
      Matrix.trace (Matrix.fromBlocks (finiteEvenMat 1 1) 0 0 (finiteOddMat 1 1)) = 5 ∧
      Matrix.trace (Matrix.fromBlocks (finiteEvenMat 1 2) 0 0 (finiteOddMat 1 1)) = 8 ∧
      (∀ u : Fin 1 → ℝ, finiteEvenMat 1 1 *ᵥ u = (1 : ℝ) • u → u = 0) ∧
      (∀ v : Fin 1 → ℝ, finiteOddMat 1 1 *ᵥ v = (1 : ℝ) • v → v = 0) := by
  intro ψ₀
  have hψ₀_eval : ∀ k : ℤ, ψ₀ k =
      if k = -1 then 1 else if k = 0 then 2 else if k = 1 then 1 else 0 := fun k ↦ by
    have hsingle : ∀ j : ℤ, lpZBasis j k = if k = j then 1 else 0 := fun j ↦ by
      rw [lpZBasis_apply]
      change (lp.single (E := fun _ : ℤ ↦ ℂ) 2 j (1 : ℂ) : ℤ → ℂ) k = _
      rw [lp.coeFn_single]
      by_cases hkj : k = j
      · subst hkj; simp
      · simp [hkj]
    simp only [ψ₀, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      hsingle]
    split_ifs <;> first | omega | norm_num
  have hne0 : ψ₀ ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun z : lp (fun _ : ℤ ↦ ℂ) 2 ↦ z 0) h
    rw [hψ₀_eval 0] at h0
    norm_num at h0
  refine ⟨hne0, ?_, by decide, ?_, ?_, ?_, ?_⟩
  · ext k
    rw [truncSSQVOp_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, one_mul]
    have hcase : k = -1 ∨ k = 0 ∨ k = 1 ∨ ¬ k.natAbs ≤ 1 := by omega
    rcases hcase with rfl | rfl | rfl | hgt
    · rw [ite_eq_left (by decide : (-1 : ℤ).natAbs ≤ 1),
        ite_eq_left (by decide : ((-1 : ℤ) + 1).natAbs ≤ 1),
        ite_eq_right (by decide : ¬ ((-1 : ℤ) - 1).natAbs ≤ 1)]
      simp [hψ₀_eval]
    · rw [ite_eq_left (by decide : (0 : ℤ).natAbs ≤ 1),
        ite_eq_left (by decide : ((0 : ℤ) + 1).natAbs ≤ 1),
        ite_eq_left (by decide : ((0 : ℤ) - 1).natAbs ≤ 1)]
      simp [hψ₀_eval]; norm_num
    · rw [ite_eq_left (by decide : (1 : ℤ).natAbs ≤ 1),
        ite_eq_right (by decide : ¬ ((1 : ℤ) + 1).natAbs ≤ 1),
        ite_eq_left (by decide : ((1 : ℤ) - 1).natAbs ≤ 1)]
      simp [hψ₀_eval]
    · rw [ite_eq_right hgt, hψ₀_eval k]
      have hk1 : k ≠ -1 := by omega
      have hk0 : k ≠ 0 := by omega
      have hk2 : k ≠ 1 := by omega
      simp [hk1, hk0, hk2]
  · rw [Matrix.trace, Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_one]
    simp [Matrix.diag, finiteEvenMat_def, finiteOddMat_def,
      JacobiOperator.finiteJacobiMatrix_apply]
    norm_num
  · rw [Matrix.trace, Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_one]
    simp [Matrix.diag, finiteEvenMat_def, finiteOddMat_def,
      JacobiOperator.finiteJacobiMatrix_apply]
    norm_num
  · intro u hu
    ext i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    have h0 := congrFun hu 0
    rw [finiteEvenMat_def, JacobiOperator.finiteJacobiMatrix_mulVec] at h0
    simp at h0
    change u 0 = 0
    linarith
  · intro v hv
    ext i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    have h0 := congrFun hv 0
    rw [finiteOddMat_def, JacobiOperator.finiteJacobiMatrix_mulVec] at h0
    simp at h0
    change v 0 = 0
    linarith

end BlockDecomposition

section TruncatedEigenbasis

/-- Combined eigenvalue map on `Fin (N + 1) ⊕ Fin N` for `finiteEvenMat α (N + 1) ⊕
finiteOddMat α N`. -/
def truncSectorVal (α : ℝ) (N : ℕ) : Fin (N + 1) ⊕ Fin N → ℝ :=
  Sum.elim (fun j ↦ finiteEvenEigenvalue α (N + 1) j.1)
    (fun k ↦ finiteOddEigenvalue α N k.1)

theorem truncSectorVal_def (α : ℝ) (N : ℕ) :
    truncSectorVal α N = Sum.elim (fun j ↦ finiteEvenEigenvalue α (N + 1) j.1)
      (fun k ↦ finiteOddEigenvalue α N k.1) := by
  unfold truncSectorVal; rfl

theorem truncSectorVal_injective (α : ℝ) (N : ℕ) :
    Function.Injective (truncSectorVal α N) := by
  intro x y hxy
  cases x with
  | inl j₁ =>
    cases y with
    | inl j₂ =>
      exact congrArg Sum.inl ((strictMono_finiteEvenEigenvalue α (N + 1)).injective hxy)
    | inr k₂ =>
      exact False.elim (ne_finiteEvenEigenvalue_finiteOddEigenvalue α N j₁ k₂ hxy)
  | inr k₁ =>
    cases y with
    | inl j₂ =>
      exact False.elim (ne_finiteEvenEigenvalue_finiteOddEigenvalue α N j₂ k₁ hxy.symm)
    | inr k₂ =>
      exact congrArg Sum.inr ((strictMono_finiteOddEigenvalue α N).injective hxy)

private lemma card_image_truncSectorVal (α : ℝ) (N : ℕ) :
    (Finset.univ.image (truncSectorVal α N)).card = 2 * N + 1 := by
  rw [Finset.card_image_of_injective _ (truncSectorVal_injective α N), Finset.card_univ,
    Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  omega

private def truncSectorImageEquiv (α : ℝ) (N : ℕ) :
    Fin (N + 1) ⊕ Fin N ≃ (Finset.univ.image (truncSectorVal α N) : Finset ℝ) :=
  Equiv.ofBijective
    (fun x ↦ ⟨truncSectorVal α N x, Finset.mem_coe.mpr (Finset.mem_image_of_mem _
      (Finset.mem_univ x))⟩)
    ⟨fun x y h ↦ truncSectorVal_injective α N (congrArg Subtype.val h),
      fun y ↦ by
        obtain ⟨x, _, hx⟩ := Finset.mem_image.mp (Finset.mem_coe.mp y.2)
        exact ⟨x, Subtype.ext hx⟩⟩

/-- Canonical sorted equivalence `Fin (2 * N + 1) ≃ Fin (N + 1) ⊕ Fin N` ordering the combined
eigenvalues of `finiteEvenMat α (N + 1)` and `finiteOddMat α N`. -/
def truncMergeTag (α : ℝ) (N : ℕ) : Fin (2 * N + 1) ≃ Fin (N + 1) ⊕ Fin N :=
  ((Finset.univ.image (truncSectorVal α N)).orderIsoOfFin
    (card_image_truncSectorVal α N)).toEquiv.trans (truncSectorImageEquiv α N).symm

/-- The `m`-th ascending nonzero eigenvalue of `truncSSQVOp α N` (`0 ≤ m < 2N + 1`). -/
def truncSSQVEigenvalue (α : ℝ) (N : ℕ) (m : Fin (2 * N + 1)) : ℝ :=
  truncSectorVal α N (truncMergeTag α N m)

theorem truncSSQVEigenvalue_def (α : ℝ) (N : ℕ) (m : Fin (2 * N + 1)) :
    truncSSQVEigenvalue α N m = truncSectorVal α N (truncMergeTag α N m) := by
  unfold truncSSQVEigenvalue; rfl

private lemma truncSSQVEigenvalue_eq_orderIso (α : ℝ) (N : ℕ) (m : Fin (2 * N + 1)) :
    truncSSQVEigenvalue α N m =
      ((Finset.univ.image (truncSectorVal α N)).orderIsoOfFin
        (card_image_truncSectorVal α N) m : ℝ) := by
  rw [truncSSQVEigenvalue_def]
  exact congrArg Subtype.val ((truncSectorImageEquiv α N).apply_symm_apply
    ((Finset.univ.image (truncSectorVal α N)).orderIsoOfFin
      (card_image_truncSectorVal α N) m))

theorem strictMono_truncSSQVEigenvalue (α : ℝ) (N : ℕ) :
    StrictMono (truncSSQVEigenvalue α N) := fun m₁ m₂ hm ↦ by
  rw [truncSSQVEigenvalue_eq_orderIso, truncSSQVEigenvalue_eq_orderIso]
  exact ((Finset.univ.image (truncSectorVal α N)).orderIsoOfFin
    (card_image_truncSectorVal α N)).strictMono hm

theorem truncSSQVEigenvalue_pos {α : ℝ} (hα : 0 < α) (N : ℕ) (m : Fin (2 * N + 1)) :
    0 < truncSSQVEigenvalue α N m := by
  rw [truncSSQVEigenvalue_def, truncSectorVal_def]
  cases htag : truncMergeTag α N m with
  | inl j =>
    rw [Sum.elim_inl]
    exact lt_of_lt_of_le (sortedEigenvalue_opEven_pos hα j.1)
      ((finiteEvenEigenvalue_down_tendsto hα j.1).2.2 (N + 1) j.2)
  | inr k =>
    rw [Sum.elim_inr]
    exact lt_of_lt_of_le (sortedEigenvalue_opOdd_pos hα k.1)
      ((finiteOddEigenvalue_down_tendsto hα k.1).2.2 N k.2)

/-- Orthonormal Hermitian unit eigenvector of `truncSSQVOp α N` corresponding to
`truncSSQVEigenvalue α N m`. -/
def truncSSQVEigenvector (α : ℝ) (N : ℕ) (m : Fin (2 * N + 1)) : lp (fun _ : ℤ ↦ ℂ) 2 :=
  match truncMergeTag α N m with
  | Sum.inl j => evenOddIsometry.symm (WithLp.toLp 2
      (JacobiOperator.padFinVecToLp (finiteEvenEigenvector α (N + 1) j).ofLp, 0))
  | Sum.inr k => evenOddIsometry.symm (WithLp.toLp 2
      (0, JacobiOperator.padFinVecToLp (finiteOddEigenvector α N k).ofLp))

theorem truncSSQVEigenvector_inl {α : ℝ} {N : ℕ} {m : Fin (2 * N + 1)} {j : Fin (N + 1)}
    (hm : truncMergeTag α N m = Sum.inl j) :
    truncSSQVEigenvector α N m = evenOddIsometry.symm (WithLp.toLp 2
      (JacobiOperator.padFinVecToLp (finiteEvenEigenvector α (N + 1) j).ofLp, 0)) := by
  unfold truncSSQVEigenvector
  rw [hm]

theorem truncSSQVEigenvector_inr {α : ℝ} {N : ℕ} {m : Fin (2 * N + 1)} {k : Fin N}
    (hm : truncMergeTag α N m = Sum.inr k) :
    truncSSQVEigenvector α N m = evenOddIsometry.symm (WithLp.toLp 2
      (0, JacobiOperator.padFinVecToLp (finiteOddEigenvector α N k).ofLp)) := by
  unfold truncSSQVEigenvector
  rw [hm]

theorem orthonormal_truncSSQVEigenvector (α : ℝ) (N : ℕ) :
    Orthonormal ℂ (truncSSQVEigenvector α N) := by
  rw [orthonormal_iff_ite]
  intro m₁ m₂
  dsimp only [truncSSQVEigenvector]
  cases hm₁ : truncMergeTag α N m₁ with
  | inl j₁ =>
    cases hm₂ : truncMergeTag α N m₂ with
    | inl j₂ =>
      rw [evenOddIsometry.symm.inner_map_map, WithLp.prod_inner_apply]
      simp only [inner_zero_left, add_zero, JacobiOperator.inner_padFinVecToLp]
      have hdot := orthonormal_iff_ite.mp (orthonormal_finiteEvenEigenvector α (N + 1)) j₁ j₂
      have hd : (finiteEvenEigenvector α (N + 1) j₁).ofLp ⬝ᵥ
          (finiteEvenEigenvector α (N + 1) j₂).ofLp = if j₁ = j₂ then 1 else 0 := by
        simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using hdot
      rw [hd]
      by_cases h12 : m₁ = m₂
      · subst h12
        have hj : j₁ = j₂ := Sum.inl.inj (hm₁.symm.trans hm₂)
        simp [hj]
      · have hj : j₁ ≠ j₂ := fun h ↦ h12 ((truncMergeTag α N).injective (by rw [hm₁, hm₂, h]))
        simp [h12, hj]
    | inr k₂ =>
      have hne : m₁ ≠ m₂ := fun h ↦ by subst h; rw [hm₁] at hm₂; cases hm₂
      rw [evenOddIsometry.symm.inner_map_map, WithLp.prod_inner_apply]
      simp [hne]
  | inr k₁ =>
    cases hm₂ : truncMergeTag α N m₂ with
    | inl j₂ =>
      have hne : m₁ ≠ m₂ := fun h ↦ by subst h; rw [hm₁] at hm₂; cases hm₂
      rw [evenOddIsometry.symm.inner_map_map, WithLp.prod_inner_apply]
      simp [hne]
    | inr k₂ =>
      rw [evenOddIsometry.symm.inner_map_map, WithLp.prod_inner_apply]
      simp only [inner_zero_left, zero_add, JacobiOperator.inner_padFinVecToLp]
      have hdot := orthonormal_iff_ite.mp (orthonormal_finiteOddEigenvector α N) k₁ k₂
      have hd : (finiteOddEigenvector α N k₁).ofLp ⬝ᵥ
          (finiteOddEigenvector α N k₂).ofLp = if k₁ = k₂ then 1 else 0 := by
        simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using hdot
      rw [hd]
      by_cases h12 : m₁ = m₂
      · subst h12
        have hk : k₁ = k₂ := Sum.inr.inj (hm₁.symm.trans hm₂)
        simp [hk]
      · have hk : k₁ ≠ k₂ := fun h ↦ h12 ((truncMergeTag α N).injective (by rw [hm₁, hm₂, h]))
        simp [h12, hk]

theorem truncSSQVEigenvector_hermitian (α : ℝ) (N : ℕ) (m : Fin (2 * N + 1)) (k : ℤ) :
    truncSSQVEigenvector α N m (-k) = star (truncSSQVEigenvector α N m k) := by
  have hreal_pad : ∀ {M : ℕ} (v : Fin M → ℝ) (n : ℕ),
      (JacobiOperator.padFinVecToLp v n).im = 0 := fun {M} v n ↦ by
    by_cases hn : n < M
    · rw [JacobiOperator.padFinVecToLp_apply_lt v hn, Complex.ofReal_im]
    · rw [JacobiOperator.padFinVecToLp_apply_ge v (Nat.le_of_not_lt hn), Complex.zero_im]
  dsimp only [truncSSQVEigenvector]
  cases truncMergeTag α N m with
  | inl j => exact evenOddIsometry_symm_hermitian (hreal_pad _) (fun _ ↦ rfl) k
  | inr l => exact evenOddIsometry_symm_hermitian (fun _ ↦ rfl) (hreal_pad _) k

theorem truncSSQVEigenvector_support (α : ℝ) (N : ℕ) (m : Fin (2 * N + 1)) {k : ℤ}
    (hk : N < k.natAbs) :
    truncSSQVEigenvector α N m k = 0 := by
  dsimp only [truncSSQVEigenvector]
  cases truncMergeTag α N m with
  | inl j =>
    cases k with
    | ofNat n =>
      cases n with
      | zero => simp at hk
      | succ r =>
        rw [show Int.ofNat (r + 1) = ((r + 1 : ℕ) : ℤ) by rfl, evenOddIsometry_symm_nat_succ]
        have hr : N + 1 ≤ r + 1 := by simp at hk; omega
        simp [JacobiOperator.padFinVecToLp_apply_ge _ hr]
    | negSucc r =>
      rw [show Int.negSucc r = -((r + 1 : ℕ) : ℤ) by rfl, evenOddIsometry_symm_neg_succ]
      have hr : N + 1 ≤ r + 1 := by simp at hk; omega
      simp [JacobiOperator.padFinVecToLp_apply_ge _ hr]
  | inr l =>
    cases k with
    | ofNat n =>
      cases n with
      | zero => simp at hk
      | succ r =>
        rw [show Int.ofNat (r + 1) = ((r + 1 : ℕ) : ℤ) by rfl, evenOddIsometry_symm_nat_succ]
        have hr : N ≤ r := by simp at hk; omega
        simp [JacobiOperator.padFinVecToLp_apply_ge _ hr]
    | negSucc r =>
      rw [show Int.negSucc r = -((r + 1 : ℕ) : ℤ) by rfl, evenOddIsometry_symm_neg_succ]
      have hr : N ≤ r := by simp at hk; omega
      simp [JacobiOperator.padFinVecToLp_apply_ge _ hr]

theorem truncSSQVOp_eigenvector (α : ℝ) (N : ℕ) (m : Fin (2 * N + 1)) :
    truncSSQVOp α N (truncSSQVEigenvector α N m) =
      (truncSSQVEigenvalue α N m : ℂ) • truncSSQVEigenvector α N m := by
  rw [truncSSQVEigenvalue_def, truncSectorVal_def]
  dsimp only [truncSSQVEigenvector]
  cases hm : truncMergeTag α N m with
  | inl j =>
    rw [Sum.elim_inl, truncSSQVOp_evenPad, finiteEvenMat_mulVec_eigenvector,
      JacobiOperator.padFinVecToLp_smul]
    have hsmul : WithLp.toLp 2
        ((finiteEvenEigenvalue α (N + 1) j.1 : ℂ) •
          JacobiOperator.padFinVecToLp (finiteEvenEigenvector α (N + 1) j).ofLp,
          (0 : lp (fun _ : ℕ ↦ ℂ) 2)) =
        (finiteEvenEigenvalue α (N + 1) j.1 : ℂ) • WithLp.toLp 2
          (JacobiOperator.padFinVecToLp (finiteEvenEigenvector α (N + 1) j).ofLp,
            (0 : lp (fun _ : ℕ ↦ ℂ) 2)) := by
      apply WithLp.ofLp_injective 2
      simp only [WithLp.ofLp_smul, Prod.smul_mk, smul_zero]
    rw [hsmul, map_smul]
  | inr k =>
    rw [Sum.elim_inr, truncSSQVOp_oddPad, finiteOddMat_mulVec_eigenvector,
      JacobiOperator.padFinVecToLp_smul]
    have hsmul : WithLp.toLp 2
        ((0 : lp (fun _ : ℕ ↦ ℂ) 2),
          (finiteOddEigenvalue α N k.1 : ℂ) •
            JacobiOperator.padFinVecToLp (finiteOddEigenvector α N k).ofLp) =
        (finiteOddEigenvalue α N k.1 : ℂ) • WithLp.toLp 2
          ((0 : lp (fun _ : ℕ ↦ ℂ) 2),
            JacobiOperator.padFinVecToLp (finiteOddEigenvector α N k).ofLp) := by
      apply WithLp.ofLp_injective 2
      simp only [WithLp.ofLp_smul, Prod.smul_mk, smul_zero]
    rw [hsmul, map_smul]

/-- The `m`-th normalized real eigenfunction of `truncSSQVOp α N` lifted into
`AddCircle.Sobolev 1 1`. -/
def truncSSQVEigenSobolev {α : ℝ} (hα : 0 < α) (N : ℕ) (m : Fin (2 * N + 1)) :
    AddCircle.Sobolev 1 1 :=
  sobolevOfSSQVDomain hα (truncSSQVEigenvector α N m)
    (mem_wholeLineSSQVOp_domain_of_support α N fun _ hk ↦ truncSSQVEigenvector_support α N m hk)
    (truncSSQVEigenvector_hermitian α N m)

theorem truncSSQVEigenSobolev_coeff {α : ℝ} (hα : 0 < α) (N : ℕ) (m : Fin (2 * N + 1))
    (k : ℤ) :
    (truncSSQVEigenSobolev hα N m).coeff k = truncSSQVEigenvector α N m k :=
  sobolevOfSSQVDomain_coeff hα _ _ _ k

theorem fourierSeqCLM_truncSSQVEigenSobolev {α : ℝ} (hα : 0 < α) (N : ℕ) (m : Fin (2 * N + 1)) :
    fourierSeqCLM (AddCircle.Sobolev.inclusion (Nat.zero_le 1)
        (truncSSQVEigenSobolev hα N m)) =
      truncSSQVEigenvector α N m :=
  fourierSeqCLM_inclusion_sobolevOfSSQVDomain hα _ _ _

theorem orthonormal_toLp_truncSSQVEigenSobolev {α : ℝ} (hα : 0 < α) (N : ℕ) :
    Orthonormal ℝ (fun m : Fin (2 * N + 1) ↦
      AddCircle.Sobolev.toLp 1 1 (truncSSQVEigenSobolev hα N m)) := by
  rw [orthonormal_iff_ite]
  intro m₁ m₂
  rw [inner_toLp_sobolev_eq_re_lp, fourierSeqCLM_truncSSQVEigenSobolev,
    fourierSeqCLM_truncSSQVEigenSobolev,
    orthonormal_iff_ite.mp (orthonormal_truncSSQVEigenvector α N) m₁ m₂]
  split_ifs <;> simp

private lemma exists_eigenvalue_of_finiteJacobiMatrix_mulVec {a b : ℕ → ℝ} {M : ℕ}
    {μ : ℝ} {u : Fin M → ℝ} (hu_ne : u ≠ 0)
    (hu : JacobiOperator.finiteJacobiMatrix a b M *ᵥ u = μ • u) :
    ∃ j : Fin M, μ = JacobiOperator.finiteJacobiEigenvalue a b M j.1 := by
  obtain ⟨e, _, he_eig⟩ := JacobiOperator.exists_orthonormal_eigenbasis_finiteJacobiMatrix a b M
  by_contra! hne
  have hzero : ∀ j : Fin M, ⟪e j, WithLp.toLp 2 u⟫_ℝ = 0 := fun j ↦ by
    let ej := (e j).ofLp
    have hmatT : (JacobiOperator.finiteJacobiMatrix a b M)ᵀ =
        JacobiOperator.finiteJacobiMatrix a b M := by
      simpa using (JacobiOperator.isHermitian_finiteJacobiMatrix a b M).eq
    have hdot : ej ⬝ᵥ (JacobiOperator.finiteJacobiMatrix a b M *ᵥ u) =
        (JacobiOperator.finiteJacobiMatrix a b M *ᵥ ej) ⬝ᵥ u := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, hmatT]
    have h1 : ej ⬝ᵥ (JacobiOperator.finiteJacobiMatrix a b M *ᵥ u) = μ * (ej ⬝ᵥ u) := by
      rw [hu, dotProduct_smul, smul_eq_mul]
    have h2 : (JacobiOperator.finiteJacobiMatrix a b M *ᵥ ej) ⬝ᵥ u =
        JacobiOperator.finiteJacobiEigenvalue a b M j.1 * (ej ⬝ᵥ u) := by
      rw [he_eig j, smul_dotProduct, smul_eq_mul]
    have hmul : (JacobiOperator.finiteJacobiEigenvalue a b M j.1 - μ) * (ej ⬝ᵥ u) = 0 := by
      linarith
    have hinner : ⟪e j, WithLp.toLp 2 u⟫_ℝ = ej ⬝ᵥ u := by
      simp [ej, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    rw [hinner]
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr (Ne.symm (hne j)))
  have hu0 : WithLp.toLp 2 u = 0 := by
    rw [← e.sum_repr' (WithLp.toLp 2 u)]
    simp [hzero]
  exact hu_ne (congrArg WithLp.ofLp hu0)

/-- Every Hermitian unit eigenvector of `truncSSQVOp α N` with nonzero real eigenvalue `μ` equals
`± truncSSQVEigenvector α N m` for a unique index `m : Fin (2 * N + 1)` with
`μ = truncSSQVEigenvalue α N m`. -/
theorem truncSSQVOp_exists_eigenvalue_of_hermitian_unit_eigenvector {α : ℝ} (N : ℕ)
    {ψ : lp (fun _ : ℤ ↦ ℂ) 2} (hnorm : ‖ψ‖ = 1) (hherm : ∀ k : ℤ, ψ (-k) = star (ψ k))
    {μ : ℝ} (hμ : μ ≠ 0) (heig : truncSSQVOp α N ψ = (μ : ℂ) • ψ) :
    ∃ m : Fin (2 * N + 1), μ = truncSSQVEigenvalue α N m ∧
      (ψ = truncSSQVEigenvector α N m ∨ ψ = -truncSSQVEigenvector α N m) := by
  have hsupp : ∀ k : ℤ, N < k.natAbs → ψ k = 0 := fun k hk ↦ by
    have hrow := congrArg (fun z : lp (fun _ : ℤ ↦ ℂ) 2 ↦ z k) heig
    have hnot : ¬ k.natAbs ≤ N := Nat.not_le_of_gt hk
    rw [truncSSQVOp_apply, ite_eq_right hnot, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] at hrow
    exact (mul_eq_zero.mp hrow.symm).resolve_left (Complex.ofReal_ne_zero.mpr hμ)
  let u : Fin (N + 1) → ℝ := fun j ↦ ((evenOddIsometry ψ).fst j.1).re
  let v : Fin N → ℝ := fun k ↦ ((evenOddIsometry ψ).snd k.1).re
  have hE_im : ∀ n : ℕ, ((evenOddIsometry ψ).fst n).im = 0 := fun n ↦ by
    cases n with
    | zero =>
      rw [evenOddIsometry_fst_zero]
      have h0 := congrArg Complex.im (hherm 0)
      simp only [neg_zero, Complex.star_def, Complex.conj_im] at h0
      linarith
    | succ r =>
      rw [evenOddIsometry_fst_succ, hherm ((r + 1 : ℕ) : ℤ)]
      have him : (ψ ((r + 1 : ℕ) : ℤ) + star (ψ ((r + 1 : ℕ) : ℤ))).im = 0 := by
        simp [Complex.conj_im]
      rw [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, him]
      ring
  have hO_im : ∀ n : ℕ, ((evenOddIsometry ψ).snd n).im = 0 := fun n ↦ by
    rw [evenOddIsometry_snd, hherm ((n + 1 : ℕ) : ℤ)]
    have hre : (ψ ((n + 1 : ℕ) : ℤ) - star (ψ ((n + 1 : ℕ) : ℤ))).re = 0 := by
      simp [Complex.conj_re]
    rw [div_eq_mul_inv, ← Complex.ofReal_inv, mul_assoc, Complex.mul_im, Complex.I_re,
      Complex.I_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, hre]
    ring
  have hE_eq : (evenOddIsometry ψ).fst = JacobiOperator.padFinVecToLp u := by
    ext n
    by_cases hn : n < N + 1
    · rw [JacobiOperator.padFinVecToLp_apply_lt u hn]
      exact Complex.ext rfl (hE_im n)
    · rw [JacobiOperator.padFinVecToLp_apply_ge u (Nat.le_of_not_lt hn)]
      cases n with
      | zero => omega
      | succ r =>
        rw [evenOddIsometry_fst_succ]
        have hr : N < ((r + 1 : ℕ) : ℤ).natAbs := by simp; omega
        have hr' : N < (-((r + 1 : ℕ) : ℤ)).natAbs := by simp; omega
        rw [hsupp _ hr, hsupp _ hr', add_zero, zero_div]
  have hO_eq : (evenOddIsometry ψ).snd = JacobiOperator.padFinVecToLp v := by
    ext n
    by_cases hn : n < N
    · rw [JacobiOperator.padFinVecToLp_apply_lt v hn]
      exact Complex.ext rfl (hO_im n)
    · rw [JacobiOperator.padFinVecToLp_apply_ge v (Nat.le_of_not_lt hn), evenOddIsometry_snd]
      have hr : N < ((n + 1 : ℕ) : ℤ).natAbs := by simp; omega
      have hr' : N < (-((n + 1 : ℕ) : ℤ)).natAbs := by simp; omega
      rw [hsupp _ hr, hsupp _ hr', sub_self, mul_zero]
  let ψE : lp (fun _ : ℤ ↦ ℂ) 2 :=
    evenOddIsometry.symm (WithLp.toLp 2 (JacobiOperator.padFinVecToLp u, 0))
  let ψO : lp (fun _ : ℤ ↦ ℂ) 2 :=
    evenOddIsometry.symm (WithLp.toLp 2 (0, JacobiOperator.padFinVecToLp v))
  have hsplit : ψ = ψE + ψO := by
    refine evenOddIsometry.injective ?_
    apply WithLp.ofLp_injective 2
    rw [map_add, evenOddIsometry.apply_symm_apply, evenOddIsometry.apply_symm_apply]
    ext <;> simp [WithLp.ofLp_add, hE_eq, hO_eq]
  have hT_split : truncSSQVOp α N ψ =
      evenOddIsometry.symm (WithLp.toLp 2
        (JacobiOperator.padFinVecToLp (finiteEvenMat α (N + 1) *ᵥ u),
          JacobiOperator.padFinVecToLp (finiteOddMat α N *ᵥ v))) := by
    rw [hsplit, map_add, truncSSQVOp_evenPad, truncSSQVOp_oddPad, ← map_add]
    congr 1
    apply WithLp.ofLp_injective 2
    simp [WithLp.ofLp_add]
  have hsmul_split : (μ : ℂ) • ψ =
      evenOddIsometry.symm (WithLp.toLp 2
        (JacobiOperator.padFinVecToLp (μ • u), JacobiOperator.padFinVecToLp (μ • v))) := by
    refine evenOddIsometry.injective ?_
    have hev : evenOddIsometry ψ =
        WithLp.toLp 2 (JacobiOperator.padFinVecToLp u, JacobiOperator.padFinVecToLp v) :=
      WithLp.ofLp_injective 2 (Prod.ext hE_eq hO_eq)
    rw [evenOddIsometry.apply_symm_apply, map_smul, hev]
    apply WithLp.ofLp_injective 2
    simp only [WithLp.ofLp_smul, JacobiOperator.padFinVecToLp_smul, Prod.smul_mk]
  have heq_eo := evenOddIsometry.symm.injective (hT_split.symm.trans (heig.trans hsmul_split))
  have hu_eig : finiteEvenMat α (N + 1) *ᵥ u = μ • u := by
    have h1 := congrArg (fun w : WithLp 2 (lp (fun _ : ℕ ↦ ℂ) 2 × lp (fun _ : ℕ ↦ ℂ) 2) ↦
      w.fst) heq_eo
    ext j
    have h2 := congrArg Complex.re (congrArg (fun z : lp (fun _ : ℕ ↦ ℂ) 2 ↦ z j.1) h1)
    change (JacobiOperator.padFinVecToLp (finiteEvenMat α (N + 1) *ᵥ u) j.1).re =
      (JacobiOperator.padFinVecToLp (μ • u) j.1).re at h2
    rwa [JacobiOperator.padFinVecToLp_apply_lt _ j.2,
      JacobiOperator.padFinVecToLp_apply_lt _ j.2, Complex.ofReal_re, Complex.ofReal_re] at h2
  have hv_eig : finiteOddMat α N *ᵥ v = μ • v := by
    have h1 := congrArg (fun w : WithLp 2 (lp (fun _ : ℕ ↦ ℂ) 2 × lp (fun _ : ℕ ↦ ℂ) 2) ↦
      w.snd) heq_eo
    ext k
    have h2 := congrArg Complex.re (congrArg (fun z : lp (fun _ : ℕ ↦ ℂ) 2 ↦ z k.1) h1)
    change (JacobiOperator.padFinVecToLp (finiteOddMat α N *ᵥ v) k.1).re =
      (JacobiOperator.padFinVecToLp (μ • v) k.1).re at h2
    rwa [JacobiOperator.padFinVecToLp_apply_lt _ k.2,
      JacobiOperator.padFinVecToLp_apply_lt _ k.2, Complex.ofReal_re, Complex.ofReal_re] at h2
  have hnorm_split : ‖WithLp.toLp 2 u‖ ^ 2 + ‖WithLp.toLp 2 v‖ ^ 2 = 1 := by
    have h1 : ‖ψ‖ ^ 2 = ‖evenOddIsometry ψ‖ ^ 2 := by rw [evenOddIsometry.norm_map]
    rw [hnorm, one_pow, withLp_prod_norm_sq, hE_eq, hO_eq, JacobiOperator.norm_padFinVecToLp,
      JacobiOperator.norm_padFinVecToLp] at h1
    exact h1.symm
  have hpad0 : ∀ M : ℕ, JacobiOperator.padFinVecToLp (0 : Fin M → ℝ) = 0 := fun M ↦ by
    ext n
    by_cases hn : n < M
    · simp [JacobiOperator.padFinVecToLp_apply_lt _ hn]
    · simp [JacobiOperator.padFinVecToLp_apply_ge _ (Nat.le_of_not_lt hn)]
  have hpad_neg : ∀ {M : ℕ} (w : Fin M → ℝ),
      JacobiOperator.padFinVecToLp (-w) = -JacobiOperator.padFinVecToLp w := fun {M} w ↦ by
    simpa using JacobiOperator.padFinVecToLp_smul (-1 : ℝ) w
  have huv_ne : u ≠ 0 ∨ v ≠ 0 := by
    by_contra! hboth
    rcases hboth with ⟨hu0, hv0⟩
    simp [hu0, hv0] at hnorm_split
  rcases huv_ne with hu_ne | hv_ne
  · have hv0 : v = 0 := by
      by_contra hv_ne
      exact finiteEvenMat_ne_finiteOddMat_eigenvalue hu_ne hv_ne hu_eig hv_eig rfl
    have hu_norm : ‖WithLp.toLp 2 u‖ = 1 := by
      have hn : ‖WithLp.toLp 2 u‖ ^ 2 = 1 := by simpa [hv0] using hnorm_split
      nlinarith [norm_nonneg (WithLp.toLp 2 u)]
    have hu_eig' : JacobiOperator.finiteJacobiMatrix jacobiAEven (jacobiBEven α) (N + 1) *ᵥ u =
        μ • u := by
      simpa only [← finiteEvenMat_def] using hu_eig
    obtain ⟨j, hj⟩ := exists_eigenvalue_of_finiteJacobiMatrix_mulVec hu_ne hu_eig'
    have hlam : μ = finiteEvenEigenvalue α (N + 1) j.1 := by
      simpa only [finiteEvenEigenvalue_def] using hj
    have hvec_eig : JacobiOperator.finiteJacobiMatrix jacobiAEven (jacobiBEven α) (N + 1) *ᵥ
        (finiteEvenEigenvector α (N + 1) j).ofLp =
        μ • (finiteEvenEigenvector α (N + 1) j).ofLp := by
      rw [← finiteEvenMat_def, finiteEvenMat_mulVec_eigenvector, hlam]
    have hvec_ne : (finiteEvenEigenvector α (N + 1) j).ofLp ≠ 0 := by
      intro h0
      have hn := (orthonormal_finiteEvenEigenvector α (N + 1)).1 j
      have h0' : finiteEvenEigenvector α (N + 1) j = 0 := WithLp.ofLp_injective 2 h0
      rw [h0', norm_zero] at hn
      exact zero_ne_one hn
    obtain ⟨c, hc⟩ := JacobiOperator.finiteJacobiMatrix_eigenvector_collinear
      (fun i _ ↦ jacobiAEven_ne_zero i) hvec_eig hu_eig' hvec_ne
    have hcnorm : |c| = 1 := by
      have hc' : WithLp.toLp 2 u = c • finiteEvenEigenvector α (N + 1) j :=
        WithLp.ofLp_injective 2 hc
      have hn := congrArg norm hc'
      rw [hu_norm, norm_smul, Real.norm_eq_abs,
        (orthonormal_finiteEvenEigenvector α (N + 1)).1 j, mul_one] at hn
      exact hn.symm
    let m : Fin (2 * N + 1) := (truncMergeTag α N).symm (Sum.inl j)
    have hm : truncMergeTag α N m = Sum.inl j := (truncMergeTag α N).apply_symm_apply (Sum.inl j)
    refine ⟨m, ?_, ?_⟩
    · rw [truncSSQVEigenvalue_def, truncSectorVal_def, hm, Sum.elim_inl, hlam]
    · have hψ_eq : ψ = evenOddIsometry.symm (WithLp.toLp 2
          (JacobiOperator.padFinVecToLp u, 0)) := by
        rw [hsplit, show ψO = 0 by simp [ψO, hv0, hpad0], add_zero]
      rcases abs_eq zero_le_one |>.mp hcnorm with hc1 | hc1
      · left
        rw [truncSSQVEigenvector_inl hm, hψ_eq, hc, hc1, one_smul]
      · right
        rw [truncSSQVEigenvector_inl hm, hψ_eq, hc, hc1, neg_one_smul, hpad_neg]
        have hsmul : WithLp.toLp 2 (-JacobiOperator.padFinVecToLp
            (finiteEvenEigenvector α (N + 1) j).ofLp, (0 : lp (fun _ : ℕ ↦ ℂ) 2)) =
            -(WithLp.toLp 2 (JacobiOperator.padFinVecToLp
              (finiteEvenEigenvector α (N + 1) j).ofLp, (0 : lp (fun _ : ℕ ↦ ℂ) 2))) := by
          apply WithLp.ofLp_injective 2
          simp [WithLp.ofLp_neg]
        rw [hsmul, map_neg]
  · have hu0 : u = 0 := by
      by_contra hu_ne
      exact finiteEvenMat_ne_finiteOddMat_eigenvalue hu_ne hv_ne hu_eig hv_eig rfl
    have hv_norm : ‖WithLp.toLp 2 v‖ = 1 := by
      have hn : ‖WithLp.toLp 2 v‖ ^ 2 = 1 := by simpa [hu0] using hnorm_split
      nlinarith [norm_nonneg (WithLp.toLp 2 v)]
    have hv_eig' : JacobiOperator.finiteJacobiMatrix jacobiAOdd (jacobiBOdd α) N *ᵥ v =
        μ • v := by
      simpa only [← finiteOddMat_def] using hv_eig
    obtain ⟨k, hk⟩ := exists_eigenvalue_of_finiteJacobiMatrix_mulVec hv_ne hv_eig'
    have hlam : μ = finiteOddEigenvalue α N k.1 := by
      simpa only [finiteOddEigenvalue_def] using hk
    have hvec_eig : JacobiOperator.finiteJacobiMatrix jacobiAOdd (jacobiBOdd α) N *ᵥ
        (finiteOddEigenvector α N k).ofLp = μ • (finiteOddEigenvector α N k).ofLp := by
      rw [← finiteOddMat_def, finiteOddMat_mulVec_eigenvector, hlam]
    have hvec_ne : (finiteOddEigenvector α N k).ofLp ≠ 0 := by
      intro h0
      have hn := (orthonormal_finiteOddEigenvector α N).1 k
      have h0' : finiteOddEigenvector α N k = 0 := WithLp.ofLp_injective 2 h0
      rw [h0', norm_zero] at hn
      exact zero_ne_one hn
    obtain ⟨c, hc⟩ := JacobiOperator.finiteJacobiMatrix_eigenvector_collinear
      (fun i _ ↦ jacobiAOdd_ne_zero i) hvec_eig hv_eig' hvec_ne
    have hcnorm : |c| = 1 := by
      have hc' : WithLp.toLp 2 v = c • finiteOddEigenvector α N k :=
        WithLp.ofLp_injective 2 hc
      have hn := congrArg norm hc'
      rw [hv_norm, norm_smul, Real.norm_eq_abs,
        (orthonormal_finiteOddEigenvector α N).1 k, mul_one] at hn
      exact hn.symm
    let m : Fin (2 * N + 1) := (truncMergeTag α N).symm (Sum.inr k)
    have hm : truncMergeTag α N m = Sum.inr k := (truncMergeTag α N).apply_symm_apply (Sum.inr k)
    refine ⟨m, ?_, ?_⟩
    · rw [truncSSQVEigenvalue_def, truncSectorVal_def, hm, Sum.elim_inr, hlam]
    · have hψ_eq : ψ = evenOddIsometry.symm (WithLp.toLp 2
          (0, JacobiOperator.padFinVecToLp v)) := by
        rw [hsplit, show ψE = 0 by simp [ψE, hu0, hpad0], zero_add]
      rcases abs_eq zero_le_one |>.mp hcnorm with hc1 | hc1
      · left
        rw [truncSSQVEigenvector_inr hm, hψ_eq, hc, hc1, one_smul]
      · right
        rw [truncSSQVEigenvector_inr hm, hψ_eq, hc, hc1, neg_one_smul, hpad_neg]
        have hsmul : WithLp.toLp 2 ((0 : lp (fun _ : ℕ ↦ ℂ) 2),
            -JacobiOperator.padFinVecToLp (finiteOddEigenvector α N k).ofLp) =
            -(WithLp.toLp 2 ((0 : lp (fun _ : ℕ ↦ ℂ) 2),
              JacobiOperator.padFinVecToLp (finiteOddEigenvector α N k).ofLp)) := by
          apply WithLp.ofLp_injective 2
          simp [WithLp.ofLp_neg]
        rw [hsmul, map_neg]

theorem truncSSQVOp_hermitian_unit_eigenvector_eq {α : ℝ} (hα : 0 < α) (N : ℕ)
    {m : Fin (2 * N + 1)} {ψ : lp (fun _ : ℤ ↦ ℂ) 2} (hnorm : ‖ψ‖ = 1)
    (hherm : ∀ k : ℤ, ψ (-k) = star (ψ k))
    (heig : truncSSQVOp α N ψ = (truncSSQVEigenvalue α N m : ℂ) • ψ) :
    ψ = truncSSQVEigenvector α N m ∨ ψ = -truncSSQVEigenvector α N m := by
  obtain ⟨m', hm', hpm⟩ := truncSSQVOp_exists_eigenvalue_of_hermitian_unit_eigenvector N hnorm
    hherm (truncSSQVEigenvalue_pos hα N m).ne' heig
  have hm_eq : m = m' := (strictMono_truncSSQVEigenvalue α N).injective hm'
  subst hm_eq
  exact hpm

end TruncatedEigenbasis

end Papers.arxiv_2304_13239
