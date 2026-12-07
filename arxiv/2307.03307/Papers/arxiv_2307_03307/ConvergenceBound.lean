module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Caleb Ju, Serif Yesil, Mengyuan Sun,
   Chandra Chekuri, Edgar Solomonik, "Efficient parallel implementation of the multiplicative
   weight update method for graph-based linear programs", arXiv:2307.03307 (v3),
   https://arxiv.org/abs/2307.03307. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_03307.Convergence

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Positivity

/-!
# Iteration-Count Convergence Bound for Parallel MWU

This module proves the `Õ(ε⁻³)` iteration-count convergence bound (`mwuTrace_iter_bound`) of
`arXiv:2307.03307v3` (Ju, Yesil, Sun, Chekuri, and Solomonik) for both standard-step MWU
(`useLineSearch = false`, Algorithm 1) and bang-for-buck line-search MWU (`useLineSearch = true`,
Algorithm 2) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2307_03307.mwuTrace_iter_bound`
- `Papers.arxiv_2307_03307.mwuTrace_iter_bound_exists_le`

## Source correspondence

- `sample-authordraft.tex:1336-1340` (convergence theorem for Algorithms 1 and 2):
  `mwuTrace_iter_bound`, `mwuTrace_iter_bound_exists_le`.

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2307_03307

open scoped BigOperators Matrix

/-! ### 1. Elementary Log Bounds, Potentials, and Phase-Gradient Monotonicity -/

private lemma log_one_add_ge_eight_ninths {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 1 / 8) :
    (8 / 9) * u ≤ Real.log (1 + u) := by
  have h1u : 0 < 1 + u := by linarith
  have hlog : Real.log ((1 + u)⁻¹) ≤ (1 + u)⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr h1u)
  rw [Real.log_inv] at hlog
  have heq : 1 - (1 + u)⁻¹ = u / (1 + u) := by field_simp [h1u.ne']; ring
  have hdiv : u / (1 + u) ≤ Real.log (1 + u) := by linarith
  exact (show (8 / 9 : ℝ) * u ≤ u / (1 + u) by rw [le_div_iff₀ h1u]; nlinarith).trans hdiv

private lemma log_one_add_le_self {u : ℝ} (hu : 0 ≤ u) : Real.log (1 + u) ≤ u :=
  (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)

private lemma mwu_coord_ratio_lt {mP n : Type*} [Fintype mP] [Nonempty mP]
    [Fintype n] [Nonempty n] {P' : Matrix mP n ℝ} (hP' : ∀ j i, 0 ≤ P' j i)
    (hP'_col : ∀ i, ∃ j, 0 < P' j i) {ε' : ℝ} (hε' : 0 < ε')
    {x : n → ℝ} (hx_nn : ∀ i, 0 ≤ x i) (hx_ub : ∀ j, (P' *ᵥ x) j < 2) (i : n) :
    x i / mwuInit ε' P' i < 2 * (Fintype.card n : ℝ) / ε' := by
  have hne : (Finset.univ : Finset mP).Nonempty := Finset.univ_nonempty
  obtain ⟨j₀, _, hj₀⟩ := Finset.univ.exists_mem_eq_sup' hne (fun j ↦ |P' j i|)
  have hcol_eq : colInfNorm P' i = P' j₀ i := by
    rw [colInfNorm_def]
    simp only [hne, ↓reduceDIte, hj₀, abs_of_nonneg (hP' j₀ i)]
  have hmul_le : colInfNorm P' i * x i ≤ (P' *ᵥ x) j₀ := by
    rw [hcol_eq]
    exact Finset.single_le_sum (fun r _ ↦ mul_nonneg (hP' j₀ r) (hx_nn r)) (Finset.mem_univ i)
  have hmul_lt : colInfNorm P' i * x i < 2 := hmul_le.trans_lt (hx_ub j₀)
  have hci_pos : 0 < colInfNorm P' i := colInfNorm_pos_of_exists_pos (hP'_col i)
  have hn_pos : (0 : ℝ) < Fintype.card n := Nat.cast_pos.mpr Fintype.card_pos
  rw [mwuInit_apply, div_div_eq_mul_div, div_lt_div_iff₀ (by positivity) hε']
  have hprod : x i * ((Fintype.card n : ℝ) * colInfNorm P' i) < 2 * (Fintype.card n : ℝ) := by
    nlinarith
  nlinarith

private noncomputable def zpPot {mP n : Type*} [Fintype mP] [Fintype n]
    (η : ℝ) (P' : Matrix mP n ℝ) (x : n → ℝ) : ℝ :=
  ∑ j : mP, Real.exp (η * (P' *ᵥ x) j)

private noncomputable def zcPot {mC n : Type*} [Fintype n]
    (η : ℝ) (C : Matrix mC n ℝ) (S : Finset mC) (x : n → ℝ) : ℝ :=
  ∑ k ∈ S, Real.exp (-(η * (C *ᵥ x) k))

private lemma zpPot_pos {mP n : Type*} [Fintype mP] [Nonempty mP] [Fintype n]
    (η : ℝ) (P' : Matrix mP n ℝ) (x : n → ℝ) : 0 < zpPot η P' x :=
  Finset.sum_exp_pos Finset.univ_nonempty _

private lemma zcPot_pos {mC n : Type*} [Fintype n]
    (η : ℝ) (C : Matrix mC n ℝ) {S : Finset mC} (hS : S.Nonempty) (x : n → ℝ) :
    0 < zcPot η C S x :=
  Finset.sum_exp_pos hS _

private lemma zpPot_mono {mP n : Type*} [Fintype mP] [Fintype n]
    {η : ℝ} (hη : 0 ≤ η) {P' : Matrix mP n ℝ} (hP' : ∀ j i, 0 ≤ P' j i)
    {x₁ x₂ : n → ℝ} (hx : ∀ i, x₁ i ≤ x₂ i) :
    zpPot η P' x₁ ≤ zpPot η P' x₂ :=
  Finset.sum_le_sum fun j _ ↦ Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hx i) (hP' j i)) hη)

private lemma zcPot_antitone {mC n : Type*} [Fintype n]
    {η : ℝ} (hη : 0 ≤ η) {C : Matrix mC n ℝ} (hC : ∀ k i, 0 ≤ C k i)
    {S₁ S₂ : Finset mC} (hSub : S₂ ⊆ S₁) {x₁ x₂ : n → ℝ} (hx : ∀ i, x₁ i ≤ x₂ i) :
    zcPot η C S₂ x₂ ≤ zcPot η C S₁ x₁ := by
  refine (Finset.sum_le_sum fun k _ ↦ Real.exp_le_exp.mpr (neg_le_neg
    (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hx i) (hC k i)) hη))).trans ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg hSub fun _ _ _ ↦ Real.exp_nonneg _

private lemma zpPot_init_ge {mP n : Type*} [Fintype mP] [Fintype n]
    {η : ℝ} (hη : 0 ≤ η) {P' : Matrix mP n ℝ} (hP' : ∀ j i, 0 ≤ P' j i)
    {x : n → ℝ} (hx : ∀ i, 0 ≤ x i) : (Fintype.card mP : ℝ) ≤ zpPot η P' x :=
  calc (Fintype.card mP : ℝ) = ∑ _j : mP, (1 : ℝ) := by simp
    _ ≤ zpPot η P' x := Finset.sum_le_sum fun j _ ↦ Real.one_le_exp
        (mul_nonneg hη (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hP' j i) (hx i)))

private lemma zpPot_le_card_mul_exp {mP n : Type*} [Fintype mP] [Fintype n]
    {η : ℝ} (hη : 0 ≤ η) (P' : Matrix mP n ℝ) {x : n → ℝ} (hx_ub : ∀ j, (P' *ᵥ x) j ≤ 2) :
    zpPot η P' x ≤ (Fintype.card mP : ℝ) * Real.exp (2 * η) :=
  calc zpPot η P' x ≤ ∑ _j : mP, Real.exp (2 * η) :=
        Finset.sum_le_sum fun j _ ↦ Real.exp_le_exp.mpr (by nlinarith [hx_ub j])
    _ = (Fintype.card mP : ℝ) * Real.exp (2 * η) := by simp

private lemma zcPot_le_card {mC n : Type*} [Fintype mC] [Fintype n]
    {η : ℝ} (hη : 0 ≤ η) {C : Matrix mC n ℝ} (hC : ∀ k i, 0 ≤ C k i)
    (S : Finset mC) {x : n → ℝ} (hx : ∀ i, 0 ≤ x i) :
    zcPot η C S x ≤ (Fintype.card mC : ℝ) := by
  have h1 : zcPot η C S x ≤ ∑ _k ∈ S, (1 : ℝ) := Finset.sum_le_sum fun k _ ↦
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hη
      (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hC k i) (hx i))))
  have h2 : (∑ _k ∈ S, (1 : ℝ)) = (S.card : ℝ) := by simp
  have h3 : (S.card : ℝ) ≤ (Fintype.card mC : ℝ) := by exact_mod_cast Finset.card_le_univ S
  exact (h1.trans_eq h2).trans h3

private lemma exp_neg_lt_zcPot {mC n : Type*} [Fintype n]
    {η : ℝ} (hη : 0 < η) (C : Matrix mC n ℝ) {S : Finset mC} (hS : S.Nonempty)
    {x : n → ℝ} (hx_lt : ∀ k ∈ S, (C *ᵥ x) k < 1) :
    Real.exp (-η) < zcPot η C S x := by
  obtain ⟨k₀, hk₀⟩ := hS
  have hlt : Real.exp (-η) < Real.exp (-(η * (C *ᵥ x) k₀)) :=
    Real.exp_lt_exp.mpr (neg_lt_neg (by nlinarith [hx_lt k₀ hk₀]))
  refine hlt.trans_le ?_
  rw [zcPot]
  exact Finset.single_le_sum (fun k _ ↦ Real.exp_nonneg (-(η * (C *ᵥ x) k))) hk₀

private lemma packingGrad_nonneg {mP n : Type*} [Fintype mP] [Fintype n]
    (η : ℝ) {P' : Matrix mP n ℝ} (hP' : ∀ j i, 0 ≤ P' j i) (x : n → ℝ) (i : n) :
    0 ≤ packingGrad η P' (P' *ᵥ x) i := by
  rw [packingGrad_apply]
  exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hP' j i) (gradSmax_nonneg η _ j)

private lemma packingGrad_dot_xStar_le {mP n : Type*} [Fintype mP] [Nonempty mP] [Fintype n]
    (η : ℝ) (P' : Matrix mP n ℝ) (x : n → ℝ) {xStar : n → ℝ} {b : ℝ}
    (hxStar_P' : ∀ j, (P' *ᵥ xStar) j ≤ b) :
    packingGrad η P' (P' *ᵥ x) ⬝ᵥ xStar ≤ b := by
  have hswap : packingGrad η P' (P' *ᵥ x) ⬝ᵥ xStar =
      gradSmax η (P' *ᵥ x) ⬝ᵥ (P' *ᵥ xStar) := by
    rw [packingGrad_def, dotProduct_comm, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose, dotProduct_comm]
  rw [hswap]
  calc gradSmax η (P' *ᵥ x) ⬝ᵥ (P' *ᵥ xStar)
      ≤ ∑ j : mP, gradSmax η (P' *ᵥ x) j * b := Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_left (hxStar_P' j) (gradSmax_nonneg η _ j)
    _ = b := by rw [← Finset.sum_mul, sum_gradSmax, one_mul]

private lemma packingGrad_eq_sum_div {mP n : Type*} [Fintype mP] [Fintype n]
    (η : ℝ) (P' : Matrix mP n ℝ) (x : n → ℝ) (i : n) :
    packingGrad η P' (P' *ᵥ x) i =
      (∑ j : mP, P' j i * Real.exp (η * (P' *ᵥ x) j)) / zpPot η P' x := by
  rw [packingGrad_apply, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [gradSmax_apply, Finset.softmax_apply, mul_div_assoc]; rfl

private lemma coveringGradOn_eq_sum_div {mC n : Type*} [Fintype mC] [DecidableEq mC] [Fintype n]
    (S : Finset mC) (η : ℝ) (C : Matrix mC n ℝ) (x : n → ℝ) (i : n) :
    coveringGradOn S η C (C *ᵥ x) i =
      (∑ k ∈ S, C k i * Real.exp (-(η * (C *ᵥ x) k))) / zcPot η C S x := by
  rw [coveringGradOn_apply, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.softmax_apply, mul_div_assoc]; rfl

private lemma packingGrad_le_of_inPhase {mP n : Type*} [Fintype mP] [Nonempty mP] [Fintype n]
    {η : ℝ} (hη : 0 < η) {P' : Matrix mP n ℝ} (hP' : ∀ j i, 0 ≤ P' j i)
    {x₁ x₂ : n → ℝ} (hx : ∀ i, x₁ i ≤ x₂ i)
    (hzp : zpPot η P' x₂ ≤ (6 / 5) * zpPot η P' x₁) (i : n) :
    packingGrad η P' (P' *ᵥ x₁) i ≤ (6 / 5) * packingGrad η P' (P' *ᵥ x₂) i := by
  rw [packingGrad_eq_sum_div, packingGrad_eq_sum_div]
  have hz1 : 0 < zpPot η P' x₁ := zpPot_pos η P' x₁
  have hz2 : 0 < zpPot η P' x₂ := zpPot_pos η P' x₂
  have hnum_nn : 0 ≤ ∑ j : mP, P' j i * Real.exp (η * (P' *ᵥ x₂) j) :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hP' j i) (Real.exp_nonneg _)
  have hnum_le : ∑ j : mP, P' j i * Real.exp (η * (P' *ᵥ x₁) j) ≤
      ∑ j : mP, P' j i * Real.exp (η * (P' *ᵥ x₂) j) :=
    Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ ↦
        mul_le_mul_of_nonneg_left (hx r) (hP' j r)) hη.le)) (hP' j i)
  have hdiv1 := div_le_div_of_nonneg_right hnum_le hz1.le
  have hdiv2 : (∑ j : mP, P' j i * Real.exp (η * (P' *ᵥ x₂) j)) / zpPot η P' x₁ ≤
      (6 / 5) * ((∑ j : mP, P' j i * Real.exp (η * (P' *ᵥ x₂) j)) / zpPot η P' x₂) := by
    rw [← mul_div_assoc, div_le_div_iff₀ hz1 hz2]
    linarith [mul_le_mul_of_nonneg_left hzp hnum_nn]
  exact hdiv1.trans hdiv2

private lemma coveringGradOn_ge_of_inPhase {mC n : Type*} [Fintype mC] [DecidableEq mC]
    [Fintype n] {η : ℝ} (hη : 0 < η) {C : Matrix mC n ℝ} (hC : ∀ k i, 0 ≤ C k i)
    {S₁ S₂ : Finset mC} (hS₂ : S₂.Nonempty) (hSub : S₂ ⊆ S₁)
    {x₁ x₂ : n → ℝ} (hx : ∀ i, x₁ i ≤ x₂ i)
    (hzc : (5 / 6) * zcPot η C S₁ x₁ ≤ zcPot η C S₂ x₂) (i : n) :
    (5 / 6) * coveringGradOn S₂ η C (C *ᵥ x₂) i ≤ coveringGradOn S₁ η C (C *ᵥ x₁) i := by
  rw [coveringGradOn_eq_sum_div, coveringGradOn_eq_sum_div]
  have hz1 : 0 < zcPot η C S₁ x₁ := zcPot_pos η C (hS₂.mono hSub) x₁
  have hz2 : 0 < zcPot η C S₂ x₂ := zcPot_pos η C hS₂ x₂
  have hnum_nn : 0 ≤ ∑ k ∈ S₁, C k i * Real.exp (-(η * (C *ᵥ x₁) k)) :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (hC k i) (Real.exp_nonneg _)
  have hnum_le1 : ∑ k ∈ S₂, C k i * Real.exp (-(η * (C *ᵥ x₂) k)) ≤
      ∑ k ∈ S₂, C k i * Real.exp (-(η * (C *ᵥ x₁) k)) :=
    Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ ↦
        mul_le_mul_of_nonneg_left (hx r) (hC k r)) hη.le))) (hC k i)
  have hnum_le2 : ∑ k ∈ S₂, C k i * Real.exp (-(η * (C *ᵥ x₁) k)) ≤
      ∑ k ∈ S₁, C k i * Real.exp (-(η * (C *ᵥ x₁) k)) :=
    Finset.sum_le_sum_of_subset_of_nonneg hSub fun k _ _ ↦ mul_nonneg (hC k i) (Real.exp_nonneg _)
  have hdiv1 := div_le_div_of_nonneg_right (hnum_le1.trans hnum_le2) hz2.le
  have hdiv2 : (5 / 6) * ((∑ k ∈ S₁, C k i * Real.exp (-(η * (C *ᵥ x₁) k))) / zcPot η C S₂ x₂) ≤
      (∑ k ∈ S₁, C k i * Real.exp (-(η * (C *ᵥ x₁) k))) / zcPot η C S₁ x₁ := by
    rw [← mul_div_assoc, div_le_div_iff₀ hz2 hz1]
    linarith [mul_le_mul_of_nonneg_left hzc hnum_nn]
  exact (mul_le_mul_of_nonneg_left hdiv1 (by positivity)).trans hdiv2

private lemma large_step_gamma_ge {ι : Type*} {g₁ g₂ h₁ h₂ : ι → ℝ} {i : ι}
    (hg_le : g₁ i ≤ (6 / 5) * g₂ i) (hh_ge : (5 / 6) * h₂ i ≤ h₁ i)
    (hgam₂ : 1 / 2 < mwuGamma g₂ h₂ i) :
    7 / 25 ≤ mwuGamma g₁ h₁ i := by
  have hh₂_pos : 0 < h₂ i := by
    by_contra hle; rw [mwuGamma_of_nonpos (not_lt.mp hle)] at hgam₂; linarith
  rw [mwuGamma_of_pos hh₂_pos] at hgam₂
  have hsub_gt : 1 / 2 < 1 - g₂ i / h₂ i := (lt_max_iff.mp hgam₂).resolve_left (by norm_num)
  have hg₂_lt : g₂ i < (1 / 2) * h₂ i := (div_lt_iff₀ hh₂_pos).mp (by linarith)
  have hh₁_pos : 0 < h₁ i := by linarith
  have hg₁_lt : g₁ i < (18 / 25) * h₁ i := by linarith
  have hrat₁ : g₁ i / h₁ i < 18 / 25 := (div_lt_iff₀ hh₁_pos).mpr hg₁_lt
  rw [mwuGamma_of_pos hh₁_pos]
  exact le_trans (by linarith) (le_max_right 0 (1 - g₁ i / h₁ i))

private lemma small_step_potential_progress {mP mC n : Type*} [Fintype mP] [Nonempty mP]
    [Fintype mC] [DecidableEq mC] [Fintype n] {S : Finset mC} (hS : S.Nonempty)
    {η δ : ℝ} (hη : 2 < η) (hδ : 0 < δ)
    {P' : Matrix mP n ℝ} (hP' : ∀ j i, 0 ≤ P' j i) {C : Matrix mC n ℝ} (hC : ∀ k i, 0 ≤ C k i)
    {xStar : n → ℝ} (hxStar_nn : ∀ i, 0 ≤ xStar i)
    (hxStar_P' : ∀ j, (P' *ᵥ xStar) j ≤ (1 + δ)⁻¹) (hxStar_C : ∀ k, 1 ≤ (C *ᵥ xStar) k)
    {x x' : n → ℝ} (hx_pos : ∀ i, 0 < x i) {g_ref : n → ℝ} (hg_ref_nn : ∀ i, 0 ≤ g_ref i)
    (hstep_ge : ∀ i, (1 + (1 / (2 * η)) *
      mwuGamma (packingGrad η P' (P' *ᵥ x)) (coveringGradOn S η C (C *ᵥ x)) i) * x i ≤ x' i)
    (hgam_le : ∀ i,
      mwuGamma (packingGrad η P' (P' *ᵥ x)) (coveringGradOn S η C (C *ᵥ x)) i ≤ 1 / 2)
    (hg_cmp : ∀ i, packingGrad η P' (P' *ᵥ x) i ≤ (6 / 5) * g_ref i) :
    Real.log (1 + (5 / 27) * (δ / ((1 + δ) * η))) ≤
      ∑ i : n, (g_ref i * xStar i) * (Real.log (x' i) - Real.log (x i)) := by
  have hη_pos : 0 < η := by positivity
  set g := packingGrad η P' (P' *ᵥ x)
  set h := coveringGradOn S η C (C *ᵥ x)
  have hg_nn : ∀ i, 0 ≤ g i := packingGrad_nonneg η hP' x
  have hh_nn : ∀ i, 0 ≤ h i := fun i ↦ by
    change 0 ≤ coveringGradOn S η C (C *ᵥ x) i; rw [coveringGradOn_apply]
    exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hC k i) (Finset.softmax_nonneg _ _ k)
  have hg_dot : g ⬝ᵥ xStar ≤ (1 + δ)⁻¹ := packingGrad_dot_xStar_le η P' x hxStar_P'
  have hh_dot : 1 ≤ h ⬝ᵥ xStar := by
    have hswap : h ⬝ᵥ xStar = gradSminOn S η (C *ᵥ x) ⬝ᵥ (C *ᵥ xStar) := by
      rw [show h = coveringGradOn S η C (C *ᵥ x) from rfl, coveringGradOn_def, dotProduct_comm,
        Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
    rw [hswap]
    calc (1 : ℝ) = ∑ k ∈ S, gradSminOn S η (C *ᵥ x) k * 1 := by simp [sum_gradSminOn hS]
      _ ≤ ∑ k ∈ S, gradSminOn S η (C *ᵥ x) k * (C *ᵥ xStar) k := Finset.sum_le_sum fun k _ ↦
          mul_le_mul_of_nonneg_left (hxStar_C k) (gradSminOn_nonneg S η _ k)
      _ ≤ gradSminOn S η (C *ᵥ x) ⬝ᵥ (C *ᵥ xStar) := Finset.sum_le_univ_sum_of_nonneg fun k ↦ by
          by_cases hk : k ∈ S
          · exact mul_nonneg (gradSminOn_nonneg S η _ k) (zero_le_one.trans (hxStar_C k))
          · simp [hk]
  have hdiff_ge : δ / (1 + δ) ≤ ∑ i : n, (h i - g i) * xStar i := by
    have heq : ∑ i : n, (h i - g i) * xStar i = h ⬝ᵥ xStar - g ⬝ᵥ xStar := by
      simp only [dotProduct, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have h1δ : 1 - (1 + δ)⁻¹ = δ / (1 + δ) := by field_simp [(by linarith : 1 + δ ≠ 0)]; ring
    linarith
  have hterm_le : ∀ i : n, (h i - g i) * xStar i ≤
      (12 / 5) * ((g_ref i * xStar i) * mwuGamma g h i) := fun i ↦ by
    have hsub : h i - g i ≤ mwuGamma g h i * h i := sub_le_mwuGamma_mul (hg_nn i) (hh_nn i)
    have hh_le_2g : h i ≤ 2 * g i := by
      by_cases hhi : 0 < h i
      · have hgam := hgam_le i; rw [mwuGamma_of_pos hhi] at hgam
        have hhalf : 1 / 2 ≤ g i / h i := by
          linarith [(le_max_right 0 (1 - g i / h i)).trans hgam]
        have hmul := (le_div_iff₀ hhi).mp hhalf
        linarith
      · linarith [le_antisymm (not_lt.mp hhi) (hh_nn i), hg_nn i]
    have hm := mul_le_mul_of_nonneg_left (by linarith [hg_cmp i] : h i ≤ 2 * ((6 / 5) * g_ref i))
      (mwuGamma_nonneg g h i)
    have hm3 := mul_le_mul_of_nonneg_right (hsub.trans hm) (hxStar_nn i)
    linarith
  have hsum_gam : (5 / 12) * (δ / (1 + δ)) ≤ ∑ i : n, (g_ref i * xStar i) * mwuGamma g h i := by
    have hsum_le : ∑ i : n, (h i - g i) * xStar i ≤
        (12 / 5) * ∑ i : n, (g_ref i * xStar i) * mwuGamma g h i := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ ↦ hterm_le i
    linarith
  have hlog_step : ∀ i : n,
      (8 / 9) * ((1 / (2 * η)) * mwuGamma g h i) ≤ Real.log (x' i) - Real.log (x i) := fun i ↦ by
    set u := (1 / (2 * η)) * mwuGamma g h i
    have hu0 : 0 ≤ u := mul_nonneg (by positivity) (mwuGamma_nonneg g h i)
    have hu18 : u ≤ 1 / 8 := by
      have : 1 / (2 * η) < 1 / 4 :=
        (div_lt_div_iff₀ (by positivity) (by positivity)).mpr (by linarith)
      nlinarith [mwuGamma_nonneg g h i, hgam_le i]
    have hx'_pos : 0 < x' i := by nlinarith [hstep_ge i, hx_pos i]
    have hlog_rat := Real.log_le_log (by linarith) ((le_div_iff₀ (hx_pos i)).mpr (hstep_ge i))
    rw [Real.log_div hx'_pos.ne' (hx_pos i).ne'] at hlog_rat
    exact (log_one_add_ge_eight_ninths hu0 hu18).trans hlog_rat
  have hsum_log :
      (5 / 27) * (δ / ((1 + δ) * η)) ≤
        ∑ i : n, (g_ref i * xStar i) * (Real.log (x' i) - Real.log (x i)) := by
    calc (5 / 27) * (δ / ((1 + δ) * η))
        = ((8 / 9) * (1 / (2 * η))) * ((5 / 12) * (δ / (1 + δ))) := by
          field_simp [hη_pos.ne', (by linarith : 1 + δ ≠ 0)]; ring
      _ ≤ ((8 / 9) * (1 / (2 * η))) * ∑ i : n, (g_ref i * xStar i) * mwuGamma g h i :=
          mul_le_mul_of_nonneg_left hsum_gam (by positivity)
      _ = ∑ i : n, (g_ref i * xStar i) * ((8 / 9) * ((1 / (2 * η)) * mwuGamma g h i)) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ ≤ ∑ i : n, (g_ref i * xStar i) * (Real.log (x' i) - Real.log (x i)) := Finset.sum_le_sum
          fun i _ ↦ mul_le_mul_of_nonneg_left (hlog_step i)
            (mul_nonneg (hg_ref_nn i) (hxStar_nn i))
  exact (log_one_add_le_self (by positivity)).trans hsum_log

/-! ### 2. Trajectory Extraction, Per-Phase Step Bound, and Main Convergence Theorem -/

private lemma mwuTrace_empty_const {mP mC n : Type*} [Fintype mP] [Fintype mC] [DecidableEq mC]
    [Fintype n] (P : Matrix mP n ℝ) (C : Matrix mC n ℝ) (ε : ℝ) (useLineSearch : Bool)
    {t : ℕ} {x : n → ℝ} (ht : mwuTrace P C ε useLineSearch t = some (x, ∅)) :
    ∀ k : ℕ, mwuTrace P C ε useLineSearch (t + k) = some (x, ∅) := by
  intro k
  induction k with
  | zero => simpa using ht
  | succ k ih => rw [← Nat.add_assoc, mwuTrace_succ, ih]; dsimp only; rw [mwuStep_def]; simp

private lemma mwuStep_some_of_nonempty {mP mC n : Type*} [Fintype mP] [Fintype mC]
    [DecidableEq mC] [Fintype n] {P' : Matrix mP n ℝ} {C : Matrix mC n ℝ}
    {η ε' : ℝ} {useLineSearch : Bool} {x x' : n → ℝ} {S S' : Finset mC}
    (hS : S.Nonempty) (hS' : S'.Nonempty)
    (hstep : mwuStep P' C η ε' useLineSearch (x, S) = some (x', S')) :
    let y := P' *ᵥ x
    let z := C *ᵥ x
    let g := packingGrad η P' y
    let h := coveringGradOn S η C z
    let d := mwuDirection η g h x
    let α : ℝ := if useLineSearch then repairedStepSize S η y (P' *ᵥ d) z (C *ᵥ d) ε' else 1
    1 ≤ α ∧ x' = x + α • d ∧ S' = S.filter (fun k ↦ (C *ᵥ x') k < 1) := by
  classical
  rw [mwuStep_def] at hstep; simp only [hS, ↓reduceIte] at hstep
  set d := mwuDirection η (packingGrad η P' (P' *ᵥ x)) (coveringGradOn S η C (C *ᵥ x)) x
  set α : ℝ := if useLineSearch then
    repairedStepSize S η (P' *ᵥ x) (P' *ᵥ d) (C *ᵥ x) (C *ᵥ d) ε' else 1
  by_cases hd : ∃ i, d i ≠ 0
  · simp only [hd, ↓reduceIte] at hstep
    by_cases hbr : 1 ≤ α ∨ S.filter (fun k ↦ (C *ᵥ (x + α • d)) k < 1) = ∅
    · simp only [hbr, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hstep
      rcases hstep with ⟨hx', hSf⟩
      have hne : S.filter (fun k ↦ (C *ᵥ (x + α • d)) k < 1) ≠ ∅ := by
        rw [hSf]; exact hS'.ne_empty
      exact ⟨hbr.resolve_right hne, hx'.symm, by rw [← hx']; exact hSf.symm⟩
    · simp only [hbr, ↓reduceIte] at hstep; cases hstep
  · simp only [hd, ↓reduceIte] at hstep; cases hstep

private lemma largeSteps_interval_le {n : Type*} [Fintype n]
    {xOf : ℕ → n → ℝ} {η ε : ℝ} (hη : 0 < η)
    {t_a t_last : ℕ} (hle : t_a ≤ t_last) (i₀ : n)
    (hx_0 : 0 < xOf 0 i₀) (hx_a : xOf 0 i₀ ≤ xOf t_a i₀)
    (hstep : ∀ t, t_a ≤ t → t < t_last →
      (1 + 7 / (50 * η)) * xOf t i₀ ≤ xOf (t + 1) i₀)
    (hratio : xOf t_last i₀ / xOf 0 i₀ ≤ 8 * (Fintype.card n : ℝ) / ε) :
    t_last + 1 - t_a ≤
      ⌈Real.log (8 * (Fintype.card n : ℝ) / ε) / Real.log (1 + 7 / (50 * η))⌉₊ + 1 := by
  set K := t_last - t_a
  have ht_last : t_a + K = t_last := Nat.add_sub_of_le hle
  have hpow : ∀ k : ℕ, t_a + k ≤ t_last →
      (1 + 7 / (50 * η)) ^ k * xOf t_a i₀ ≤ xOf (t_a + k) i₀ := fun k hk ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 := hstep (t_a + k) (Nat.le_add_right t_a k) hk
      have h2 := mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hk))
        (by positivity : 0 ≤ 1 + 7 / (50 * η))
      calc (1 + 7 / (50 * η)) ^ (k + 1) * xOf t_a i₀
          = (1 + 7 / (50 * η)) * ((1 + 7 / (50 * η)) ^ k * xOf t_a i₀) := by ring
        _ ≤ xOf (t_a + (k + 1)) i₀ := by simpa [Nat.add_assoc] using h2.trans h1
  have hK := hpow K ht_last.le
  rw [ht_last] at hK
  have hKpow : (1 + 7 / (50 * η)) ^ K ≤ 8 * (Fintype.card n : ℝ) / ε :=
    ((le_div_iff₀ hx_0).mpr ((mul_le_mul_of_nonneg_left hx_a (by positivity)).trans hK)).trans
      hratio
  have hbase_gt : (1 : ℝ) < 1 + 7 / (50 * η) := by
    linarith [div_pos (by norm_num : (0 : ℝ) < 7) (by positivity : 0 < 50 * η)]
  have hlog_pow : (K : ℝ) * Real.log (1 + 7 / (50 * η)) ≤
      Real.log (8 * (Fintype.card n : ℝ) / ε) := by
    simpa [Real.log_pow] using Real.log_le_log (pow_pos (by linarith) K) hKpow
  have hK_le : K ≤ ⌈Real.log (8 * (Fintype.card n : ℝ) / ε) / Real.log (1 + 7 / (50 * η))⌉₊ := by
    exact_mod_cast ((le_div_iff₀ (Real.log_pos hbase_gt)).mpr hlog_pow).trans (Nat.le_ceil _)
  omega

private lemma smallSteps_interval_le {n : Type*} [Fintype n]
    {xOf : ℕ → n → ℝ} {v : n → ℝ} (hv_nn : ∀ i, 0 ≤ v i) (hv_sum : ∑ i : n, v i ≤ 1)
    {c_step : ℝ} (hc_pos : 0 < c_step)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) [Nonempty n]
    {u₀ t_max : ℕ} (hle : u₀ ≤ t_max)
    (hx_pos : ∀ t, u₀ ≤ t → t ≤ t_max → ∀ i, 0 < xOf t i)
    (hstep_log : ∀ t, u₀ ≤ t → t < t_max →
      Real.log (1 + c_step) ≤ ∑ i : n, v i * (Real.log (xOf (t + 1) i) - Real.log (xOf t i)))
    (hratio : ∀ i, xOf t_max i / xOf u₀ i ≤ 8 * (Fintype.card n : ℝ) / ε) :
    t_max + 1 - u₀ ≤
      ⌈Real.log (8 * (Fintype.card n : ℝ) / ε) / Real.log (1 + c_step)⌉₊ + 1 := by
  set K := t_max - u₀
  have ht_max : u₀ + K = t_max := Nat.add_sub_of_le hle
  have htele : ∀ k : ℕ, u₀ + k ≤ t_max →
      (k : ℝ) * Real.log (1 + c_step) ≤
        ∑ i : n, v i * (Real.log (xOf (u₀ + k) i) - Real.log (xOf u₀ i)) := fun k hk ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 := ih (Nat.le_of_succ_le hk)
      have h2 := hstep_log (u₀ + k) (Nat.le_add_right u₀ k) hk
      have hsum :
          (∑ i : n, v i * (Real.log (xOf (u₀ + k) i) - Real.log (xOf u₀ i))) +
            ∑ i : n, v i * (Real.log (xOf (u₀ + k + 1) i) - Real.log (xOf (u₀ + k) i)) =
            ∑ i : n, v i * (Real.log (xOf (u₀ + (k + 1)) i) - Real.log (xOf u₀ i)) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [Nat.add_assoc]; ring
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      linarith
  have hKlog := htele K ht_max.le
  rw [ht_max] at hKlog
  have h8n_ge : (1 : ℝ) ≤ 8 * (Fintype.card n : ℝ) / ε := by
    have hn1 : (1 : ℝ) ≤ Fintype.card n := by exact_mod_cast Fintype.card_pos (α := n)
    rw [le_div_iff₀ hε0]; nlinarith
  have hsum_ub : ∑ i : n, v i * (Real.log (xOf t_max i) - Real.log (xOf u₀ i)) ≤
      Real.log (8 * (Fintype.card n : ℝ) / ε) :=
    calc ∑ i : n, v i * (Real.log (xOf t_max i) - Real.log (xOf u₀ i))
        = ∑ i : n, v i * Real.log (xOf t_max i / xOf u₀ i) := Finset.sum_congr rfl fun i _ ↦ by
          rw [Real.log_div (hx_pos t_max hle le_rfl i).ne' (hx_pos u₀ le_rfl hle i).ne']
      _ ≤ ∑ i : n, v i * Real.log (8 * (Fintype.card n : ℝ) / ε) := Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (Real.log_le_log
            (div_pos (hx_pos t_max hle le_rfl i) (hx_pos u₀ le_rfl hle i)) (hratio i)) (hv_nn i)
      _ = (∑ i : n, v i) * Real.log (8 * (Fintype.card n : ℝ) / ε) := by rw [← Finset.sum_mul]
      _ ≤ 1 * Real.log (8 * (Fintype.card n : ℝ) / ε) :=
          mul_le_mul_of_nonneg_right hv_sum (Real.log_nonneg h8n_ge)
      _ = Real.log (8 * (Fintype.card n : ℝ) / ε) := one_mul _
  have hK_le : K ≤ ⌈Real.log (8 * (Fintype.card n : ℝ) / ε) / Real.log (1 + c_step)⌉₊ := by
    exact_mod_cast
      ((le_div_iff₀ (Real.log_pos (by linarith))).mpr (hKlog.trans hsum_ub)).trans (Nat.le_ceil _)
  omega

private lemma phase_count_contradiction {Zp Zc : ℕ → ℝ} {T Pc stepPerPhase : ℕ}
    (hstep_pos : 0 < stepPerPhase) (hT_eq : T = (Pc + 2) * stepPerPhase)
    (hZp_pos : ∀ t, 0 < Zp t) (hZc_pos : ∀ t ≤ T, 0 < Zc t)
    (hZp_mono : ∀ t₁ t₂, t₁ ≤ t₂ → t₂ ≤ T → Zp t₁ ≤ Zp t₂)
    (hZc_anti : ∀ t₁ t₂, t₁ ≤ t₂ → t₂ ≤ T → Zc t₂ ≤ Zc t₁)
    (hPhi_gap : Real.log (Zp T) - Real.log (Zc T) - (Real.log (Zp 0) - Real.log (Zc 0)) <
      (Pc : ℝ) * Real.log (6 / 5))
    (hphase_len : ∀ t_a t_max, t_a ≤ t_max → t_max < T →
      (∀ t, t_a ≤ t → t ≤ t_max → Zp t ≤ (6 / 5) * Zp t_a ∧ (5 / 6) * Zc t_a ≤ Zc t) →
      t_max + 1 - t_a ≤ stepPerPhase) : False := by
  classical
  let inPhase : ℕ → ℕ → Prop := fun t_a t ↦ Zp t ≤ (6 / 5) * Zp t_a ∧ (5 / 6) * Zc t_a ≤ Zc t
  let PhiPot : ℕ → ℝ := fun t ↦ Real.log (Zp t) - Real.log (Zc t)
  have hPhi_mono : ∀ t₁ t₂, t₁ ≤ t₂ → t₂ ≤ T → PhiPot t₁ ≤ PhiPot t₂ := fun t₁ t₂ hle ht₂ ↦
    sub_le_sub (Real.log_le_log (hZp_pos t₁) (hZp_mono t₁ t₂ hle ht₂))
      (Real.log_le_log (hZc_pos t₂ ht₂) (hZc_anti t₁ t₂ hle ht₂))
  let nextPhase : ℕ → ℕ := fun t_a ↦
    if h : ∃ t, t_a < t ∧ t ≤ T ∧ ¬ inPhase t_a t then Nat.find h else T
  let pStart : ℕ → ℕ := fun k ↦ nextPhase^[k] 0
  have hpStart_zero : pStart 0 = 0 := Function.iterate_zero_apply _ _
  have hpStart_succ : ∀ k, pStart (k + 1) = nextPhase (pStart k) :=
    fun k ↦ Function.iterate_succ_apply' nextPhase k 0
  have hpStart_le_T : ∀ k : ℕ, pStart k ≤ T := fun k ↦ by
    induction k with
    | zero => rw [hpStart_zero]; exact Nat.zero_le T
    | succ k _ =>
      rw [hpStart_succ]; dsimp only [nextPhase]
      split_ifs with h <;> [exact (Nat.find_spec h).2.1; exact le_rfl]
  have hpStart_mono : ∀ k : ℕ, pStart k ≤ pStart (k + 1) := fun k ↦ by
    rw [hpStart_succ]; dsimp only [nextPhase]
    split_ifs with h <;> [exact (Nat.find_spec h).1.le; exact hpStart_le_T k]
  have hpStart_T_stable : ∀ k m : ℕ, k ≤ m → pStart k = T → pStart m = T := fun k m hkm hk ↦ by
    have hm_le := hpStart_le_T m
    have hmono : pStart k ≤ pStart m := by
      rw [← Nat.add_sub_of_le hkm]; clear hkm hm_le
      induction m - k with
      | zero => exact le_rfl
      | succ d ih => exact ih.trans (hpStart_mono (k + d))
    omega
  have hpStart_step_bound : ∀ k : ℕ, pStart (k + 1) ≤ pStart k + stepPerPhase := fun k ↦ by
    by_cases hkT : pStart k = T
    · have := hpStart_T_stable k (k + 1) (Nat.le_succ k) hkT; omega
    · have hk_lt : pStart k < T := lt_of_le_of_ne (hpStart_le_T k) hkT
      have hself : inPhase (pStart k) (pStart k) :=
        ⟨by linarith [hZp_pos (pStart k)], by linarith [hZc_pos (pStart k) hk_lt.le]⟩
      rw [hpStart_succ]; dsimp only [nextPhase]
      split_ifs with h
      · have hspec := Nat.find_spec h
        have hin : ∀ t, pStart k ≤ t → t ≤ Nat.find h - 1 → inPhase (pStart k) t :=
          fun t ht1 ht2 ↦ by
            rcases eq_or_lt_of_le ht1 with rfl | hgt
            · exact hself
            · have hmin := Nat.find_min h (by omega : t < Nat.find h)
              push Not at hmin; exact hmin hgt (by omega)
        have hlen := hphase_len (pStart k) (Nat.find h - 1) (by have := hspec.1; omega)
          (by have := hspec.2.1; omega) hin
        have htb_gt := hspec.1; omega
      · push Not at h
        have hin : ∀ t, pStart k ≤ t → t ≤ T - 1 → inPhase (pStart k) t := fun t ht1 ht2 ↦ by
          rcases eq_or_lt_of_le ht1 with rfl | hgt
          · exact hself
          · exact h t hgt (by omega)
        have hlen := hphase_len (pStart k) (T - 1) (by omega) (by omega) hin
        omega
  have hpStart_le_mul : ∀ k : ℕ, pStart k ≤ k * stepPerPhase := fun k ↦ by
    induction k with
    | zero => simp [hpStart_zero]
    | succ k ih => have := hpStart_step_bound k; nlinarith
  have hpStart_hits_T : pStart (Pc + 1) = T := by
    by_contra hneT
    have hPhi_inc : ∀ k < Pc + 1,
        Real.log (6 / 5) < PhiPot (pStart (k + 1)) - PhiPot (pStart k) := fun k hk ↦ by
      have hstep_exists : ∃ t, pStart k < t ∧ t ≤ T ∧ ¬ inPhase (pStart k) t := by
        by_contra hno
        have hk1 : pStart (k + 1) = T := by
          rw [hpStart_succ]; dsimp only [nextPhase]; simp only [hno, ↓reduceDIte]
        exact hneT (hpStart_T_stable (k + 1) (Pc + 1) hk hk1)
      have hk1_eq : pStart (k + 1) = Nat.find hstep_exists := by
        rw [hpStart_succ]; dsimp only [nextPhase]; simp only [hstep_exists, ↓reduceDIte]
      have hspec := Nat.find_spec hstep_exists
      rw [← hk1_eq] at hspec
      have hkT := hpStart_le_T k
      have hk1T := hspec.2.1
      have hnot := hspec.2.2
      dsimp only [inPhase] at hnot; rw [not_and_or, not_le, not_le] at hnot
      have hPhi_eq : PhiPot (pStart (k + 1)) - PhiPot (pStart k) =
          (Real.log (Zp (pStart (k + 1))) - Real.log (Zp (pStart k))) +
            (Real.log (Zc (pStart k)) - Real.log (Zc (pStart (k + 1)))) := by
        dsimp only [PhiPot]; ring
      rcases hnot with hZp_big | hZc_small
      · have hlog := Real.log_lt_log (by norm_num : (0 : ℝ) < 6 / 5)
          ((lt_div_iff₀ (hZp_pos (pStart k))).mpr hZp_big)
        rw [Real.log_div (hZp_pos _).ne' (hZp_pos _).ne'] at hlog
        have hzc := sub_nonneg.mpr (Real.log_le_log (hZc_pos _ hk1T)
          (hZc_anti (pStart k) (pStart (k + 1)) (hpStart_mono k) hk1T))
        linarith
      · have hdiv : 6 / 5 < Zc (pStart k) / Zc (pStart (k + 1)) :=
          (lt_div_iff₀ (hZc_pos _ hk1T)).mpr (by linarith)
        have hlog := Real.log_lt_log (by norm_num : (0 : ℝ) < 6 / 5) hdiv
        rw [Real.log_div (hZc_pos _ hkT).ne' (hZc_pos _ hk1T).ne'] at hlog
        have hzp := sub_nonneg.mpr (Real.log_le_log (hZp_pos (pStart k))
          (hZp_mono (pStart k) (pStart (k + 1)) (hpStart_mono k) hk1T))
        linarith
    have htele : ∀ m : ℕ, m ≤ Pc + 1 → 0 < m →
        (m : ℝ) * Real.log (6 / 5) < PhiPot (pStart m) - PhiPot 0 := fun m hm hm_pos ↦ by
      induction m with
      | zero => cases hm_pos
      | succ m ih =>
        rcases Nat.eq_zero_or_pos m with rfl | hm'
        · simpa [hpStart_zero] using hPhi_inc 0 (Nat.succ_pos Pc)
        · have hm1 := ih (Nat.le_of_succ_le hm) hm'
          have hm2 := hPhi_inc m hm
          rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]; linarith
    have hPhi_bound : PhiPot (pStart (Pc + 1)) - PhiPot 0 ≤ PhiPot T - PhiPot 0 :=
      sub_le_sub_right (hPhi_mono (pStart (Pc + 1)) T (hpStart_le_T (Pc + 1)) le_rfl) _
    have hPc_lt : ((Pc + 1 : ℕ) : ℝ) * Real.log (6 / 5) < (Pc : ℝ) * Real.log (6 / 5) :=
      ((htele (Pc + 1) le_rfl (Nat.succ_pos Pc)).trans_le hPhi_bound).trans hPhi_gap
    have : Pc + 1 < Pc := by
      exact_mod_cast
        lt_of_mul_lt_mul_right hPc_lt (Real.log_pos (by norm_num : (1 : ℝ) < 6 / 5)).le
    omega
  have hT_le : T ≤ (Pc + 1) * stepPerPhase := hpStart_hits_T ▸ hpStart_le_mul (Pc + 1)
  nlinarith

/-- Convergence bound for both Algorithm 1 (`useLineSearch = false`) and Algorithm 2
(`useLineSearch = true`): on any feasible mixed packing and covering LP `(P, C)` (`P ≥ 0`, no
all-zero columns in `P`, `C ≥ 0`) with `0 < ε ≤ 1`, MWU returns a `(1 + ε)`-relative approximate
solution `x` (`IsMixedPCRelApprox P C ε x`) within
`mwuConvergeBound (Fintype.card mP) (Fintype.card mC) (Fintype.card n) ε` iterations. -/
theorem mwuTrace_iter_bound {mP mC n : Type*} [Fintype mP] [Nonempty mP]
    [Fintype mC] [DecidableEq mC] [Fintype n] [Nonempty n]
    {P : Matrix mP n ℝ} (hP : ∀ j i, 0 ≤ P j i) (hP_col : ∀ i, ∃ j, 0 < P j i)
    {C : Matrix mC n ℝ} (hC : ∀ k i, 0 ≤ C k i)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (useLineSearch : Bool)
    {xStar : n → ℝ} (hfeas : IsMixedPCFeasible P C xStar) :
    ∃ x : n → ℝ,
      mwuOutput P C ε useLineSearch
        (mwuConvergeBound (Fintype.card mP) (Fintype.card mC) (Fintype.card n) ε) = some x ∧
      IsMixedPCRelApprox P C ε x := by
  classical
  let T : ℕ := mwuConvergeBound (Fintype.card mP) (Fintype.card mC) (Fintype.card n) ε
  have hne : ∀ t : ℕ, mwuTrace P C ε useLineSearch t ≠ none := fun t ht ↦
    mwuOutput_infeasible_sound hP hP_col hC hε0 hε1 useLineSearch t ht ⟨xStar, hfeas⟩
  let stOf : ℕ → (n → ℝ) × Finset mC := fun t ↦
    (mwuTrace P C ε useLineSearch t).get (Option.isSome_iff_ne_none.mpr (hne t))
  let xOf : ℕ → n → ℝ := fun t ↦ (stOf t).1
  let SOf : ℕ → Finset mC := fun t ↦ (stOf t).2
  have htr_eq : ∀ t : ℕ, mwuTrace P C ε useLineSearch t = some (xOf t, SOf t) := fun t ↦
    (Option.some_get (Option.isSome_iff_ne_none.mpr (hne t))).symm
  by_cases hST : (SOf T).Nonempty
  · exfalso
    set P' := mwuScaledPacking ε P
    set ε' := mwuInternalEps ε
    set η := mwuEta (Fintype.card mP + Fintype.card mC) ε'
    set δ := mwuDelta ε
    have hδ_pos : 0 < δ := by change 0 < mwuDelta ε; rw [mwuDelta_def]; positivity
    have h1δ_pos : 0 < 1 + δ := by linarith
    have hε'_pos : 0 < ε' := by change 0 < mwuInternalEps ε; rw [mwuInternalEps_def]; positivity
    have hP' : ∀ j i, 0 ≤ P' j i := fun j i ↦ by
      rw [show P' = mwuScaledPacking ε P from rfl, mwuScaledPacking_def, Matrix.smul_apply,
        smul_eq_mul]
      exact mul_nonneg (inv_nonneg.mpr h1δ_pos.le) (hP j i)
    have hP'_col : ∀ i, ∃ j, 0 < P' j i := fun i ↦ by
      obtain ⟨j, hj⟩ := hP_col i
      refine ⟨j, ?_⟩
      rw [show P' = mwuScaledPacking ε P from rfl, mwuScaledPacking_def, Matrix.smul_apply,
        smul_eq_mul]
      exact mul_pos (inv_pos.mpr h1δ_pos) hj
    have hxStar_P' : ∀ j, (P' *ᵥ xStar) j ≤ (1 + δ)⁻¹ := fun j ↦ by
      rw [show P' = mwuScaledPacking ε P from rfl, mwuScaledPacking_def, Matrix.smul_mulVec,
        Pi.smul_apply, smul_eq_mul]
      exact mul_le_of_le_one_right (inv_nonneg.mpr h1δ_pos.le)
        ((isMixedPCFeasible_iff.mp hfeas).2.1 j)
    have hxStar_nn : ∀ i, 0 ≤ xStar i := (isMixedPCFeasible_iff.mp hfeas).1
    have hxStar_C : ∀ k, 1 ≤ (C *ᵥ xStar) k := (isMixedPCFeasible_iff.mp hfeas).2.2
    have hS_ne_all : ∀ t ≤ T, (SOf t).Nonempty := fun t ht ↦ by
      by_contra hempty
      have hSE : SOf t = ∅ := Finset.not_nonempty_iff_eq_empty.mp hempty
      have hT_emp := mwuTrace_empty_const P C ε useLineSearch
        (by rw [htr_eq t, hSE]) (T - t)
      rw [Nat.add_sub_of_le ht, htr_eq T] at hT_emp
      simp only [Option.some.injEq, Prod.mk.injEq] at hT_emp
      exact hST.ne_empty hT_emp.2
    have hS0_ne : (SOf 0).Nonempty := hS_ne_all 0 (Nat.zero_le T)
    have hmP_pos : 0 < Fintype.card mP := Fintype.card_pos
    have hmC_pos : 0 < Fintype.card mC := Fintype.card_pos_iff.mpr ⟨hS0_ne.choose⟩
    have hη_gt2 : 2 < η := mwuEta_gt_two hmP_pos hmC_pos hε0 hε1
    have hη_pos : 0 < η := zero_lt_two.trans hη_gt2
    have hx_inv : ∀ t : ℕ, (∀ i, mwuInit ε' P' i ≤ xOf t i) ∧
        (∀ k, k ∈ SOf t ↔ (C *ᵥ xOf t) k < 1) ∧
        (∀ j, (P' *ᵥ xOf t) j ≤ 1 + (3 / 10) * ε + ε / 20) := fun t ↦ by
      have hinv := mwuTrace_invariant hP hP_col hC hε0 hε1 useLineSearch t
      rw [htr_eq t] at hinv; exact ⟨hinv.1, hinv.2.1, hinv.2.2.2.1⟩
    have hx_pos : ∀ t : ℕ, ∀ i, 0 < xOf t i := fun t i ↦
      (mwuInit_pos hε'_pos hP'_col i).trans_le ((hx_inv t).1 i)
    have hx_nn : ∀ t : ℕ, ∀ i, 0 ≤ xOf t i := fun t i ↦ (hx_pos t i).le
    have hP'_lt2 : ∀ t : ℕ, ∀ j, (P' *ᵥ xOf t) j < 2 := fun t j ↦
      ((hx_inv t).2.2 j).trans_lt (by linarith)
    have hx0_eq : xOf 0 = mwuInit ε' P' := by
      have h0 := htr_eq 0; rw [mwuTrace_zero] at h0
      simp only [Option.some.injEq, Prod.mk.injEq] at h0; exact h0.1.symm
    have hratio_all : ∀ t : ℕ, ∀ i, xOf t i / xOf 0 i ≤ 8 * (Fintype.card n : ℝ) / ε :=
      fun t i ↦ by
      rw [hx0_eq]
      have hlt := mwu_coord_ratio_lt hP' hP'_col hε'_pos (hx_nn t) (hP'_lt2 t) i
      have h8eq : 2 * (Fintype.card n : ℝ) / ε' = 8 * (Fintype.card n : ℝ) / ε := by
        rw [show ε' = ε / 4 from mwuInternalEps_def ε]; field_simp [hε0.ne']; ring
      exact h8eq ▸ hlt.le
    let gOf : ℕ → n → ℝ := fun t ↦ packingGrad η P' (P' *ᵥ xOf t)
    let hOf : ℕ → n → ℝ := fun t ↦ coveringGradOn (SOf t) η C (C *ᵥ xOf t)
    let γOf : ℕ → n → ℝ := fun t ↦ mwuGamma (gOf t) (hOf t)
    have hstep_succ : ∀ t < T,
        (∀ i, (1 + (1 / (2 * η)) * γOf t i) * xOf t i ≤ xOf (t + 1) i) ∧
        (∀ i, xOf t i ≤ xOf (t + 1) i) ∧ SOf (t + 1) ⊆ SOf t := fun t ht ↦ by
      have hsucc := htr_eq (t + 1)
      rw [mwuTrace_succ, htr_eq t] at hsucc; dsimp only at hsucc
      obtain ⟨hα1, hx_next, hS_next⟩ := mwuStep_some_of_nonempty
        (hS_ne_all t ht.le) (hS_ne_all (t + 1) ht) hsucc
      set d := mwuDirection η (gOf t) (hOf t) (xOf t)
      set α : ℝ := if useLineSearch then
        repairedStepSize (SOf t) η (P' *ᵥ xOf t) (P' *ᵥ d) (C *ᵥ xOf t) (C *ᵥ d) ε' else 1
      have hd_nn : ∀ i, 0 ≤ d i := fun i ↦ mwuDirection_nonneg hη_pos (gOf t) (hOf t) (hx_nn t) i
      have hgrow : ∀ i, (1 + (1 / (2 * η)) * γOf t i) * xOf t i ≤ xOf (t + 1) i := fun i ↦ by
        rw [hx_next, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have h1 := add_le_add_right (mul_le_mul_of_nonneg_right hα1 (hd_nn i)) (xOf t i)
        have h2 : xOf t i + 1 * d i = (1 + (1 / (2 * η)) * γOf t i) * xOf t i := by
          rw [one_mul, show d i = mwuDirection η (gOf t) (hOf t) (xOf t) i from rfl,
            mwuDirection_apply]
          change xOf t i + (1 / (2 * η)) * γOf t i * xOf t i = _; ring
        exact h2.symm.trans_le h1
      have hx_le : ∀ i, xOf t i ≤ xOf (t + 1) i := fun i ↦ by
        rw [hx_next, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        exact le_add_of_nonneg_right (mul_nonneg (zero_le_one.trans hα1) (hd_nn i))
      exact ⟨hgrow, hx_le, by rw [hS_next]; exact Finset.filter_subset _ _⟩
    have hx_mono_add : ∀ t₁ k, t₁ + k ≤ T →
        (∀ i, xOf t₁ i ≤ xOf (t₁ + k) i) ∧ SOf (t₁ + k) ⊆ SOf t₁ := fun t₁ k ↦ by
      induction k with
      | zero => intro _; exact ⟨fun _ ↦ le_rfl, Finset.Subset.refl _⟩
      | succ k ih =>
        intro hkT
        obtain ⟨ihx, ihS⟩ := ih (Nat.le_of_succ_le hkT)
        obtain ⟨_, hx1, hS1⟩ := hstep_succ (t₁ + k) hkT
        exact ⟨fun i ↦ (ihx i).trans (hx1 i), hS1.trans ihS⟩
    have hx_mono : ∀ t₁ t₂, t₁ ≤ t₂ → t₂ ≤ T →
        (∀ i, xOf t₁ i ≤ xOf t₂ i) ∧ SOf t₂ ⊆ SOf t₁ := fun t₁ t₂ hle ht₂T ↦ by
      have hk : t₁ + (t₂ - t₁) = t₂ := Nat.add_sub_of_le hle
      rw [← hk] at ht₂T ⊢; exact hx_mono_add t₁ (t₂ - t₁) ht₂T
    let Zp : ℕ → ℝ := fun t ↦ zpPot η P' (xOf t)
    let Zc : ℕ → ℝ := fun t ↦ zcPot η C (SOf t) (xOf t)
    have hZp_pos : ∀ t, 0 < Zp t := fun t ↦ zpPot_pos η P' (xOf t)
    have hZc_pos : ∀ t ≤ T, 0 < Zc t := fun t ht ↦ zcPot_pos η C (hS_ne_all t ht) (xOf t)
    have hZp_mono : ∀ t₁ t₂, t₁ ≤ t₂ → t₂ ≤ T → Zp t₁ ≤ Zp t₂ := fun t₁ t₂ hle ht₂ ↦
      zpPot_mono hη_pos.le hP' (hx_mono t₁ t₂ hle ht₂).1
    have hZc_anti : ∀ t₁ t₂, t₁ ≤ t₂ → t₂ ≤ T → Zc t₂ ≤ Zc t₁ := fun t₁ t₂ hle ht₂ ↦
      let h := hx_mono t₁ t₂ hle ht₂; zcPot_antitone hη_pos.le hC h.2 h.1
    have hPhi_gap : Real.log (Zp T) - Real.log (Zc T) - (Real.log (Zp 0) - Real.log (Zc 0)) <
        2 * Real.log ((Fintype.card mP : ℝ) + (Fintype.card mC : ℝ)) + 3 * η := by
      have hmP_r : (0 : ℝ) < Fintype.card mP := Nat.cast_pos.mpr hmP_pos
      have hmC_r : (0 : ℝ) < Fintype.card mC := Nat.cast_pos.mpr hmC_pos
      have hlog_Zp : Real.log (Zp T) - Real.log (Zp 0) ≤ 2 * η := by
        have h1 := Real.log_le_log (hZp_pos T)
          (zpPot_le_card_mul_exp hη_pos.le P' (fun j ↦ (hP'_lt2 T j).le))
        have h2 := Real.log_le_log hmP_r (zpPot_init_ge hη_pos.le hP' (hx_nn 0))
        rw [Real.log_mul hmP_r.ne' (Real.exp_pos _).ne', Real.log_exp] at h1; linarith
      have hlog_Zc : Real.log (Zc 0) - Real.log (Zc T) < Real.log (Fintype.card mC : ℝ) + η := by
        have h1 := Real.log_le_log (hZc_pos 0 (Nat.zero_le T))
          (zcPot_le_card hη_pos.le hC (SOf 0) (hx_nn 0))
        have h2 := Real.log_lt_log (Real.exp_pos (-η))
          (exp_neg_lt_zcPot hη_pos C (hS_ne_all T le_rfl) (fun k hk ↦ ((hx_inv T).2.1 k).mp hk))
        rw [Real.log_exp] at h2; linarith
      have hm_ge2 : (2 : ℝ) ≤ (Fintype.card mP : ℝ) + (Fintype.card mC : ℝ) := by
        exact_mod_cast (by omega : 2 ≤ Fintype.card mP + Fintype.card mC)
      have hlogm_pos := Real.log_pos (by linarith : (1 : ℝ) < Fintype.card mP + Fintype.card mC)
      have hlogC_le := Real.log_le_log hmC_r
        (by linarith : (Fintype.card mC : ℝ) ≤ Fintype.card mP + Fintype.card mC)
      linarith
    let largePerPhase : ℕ :=
      ⌈Real.log (8 * (Fintype.card n : ℝ) / ε) / Real.log (1 + 7 / (50 * η))⌉₊ + 1
    let smallPerPhase : ℕ :=
      ⌈Real.log (8 * (Fintype.card n : ℝ) / ε) /
        Real.log (1 + (5 / 27) * (δ / ((1 + δ) * η)))⌉₊ + 1
    let stepPerPhase : ℕ := largePerPhase + smallPerPhase
    have hphase_len : ∀ t_a t_max, t_a ≤ t_max → t_max < T →
        (∀ t, t_a ≤ t → t ≤ t_max → Zp t ≤ (6 / 5) * Zp t_a ∧ (5 / 6) * Zc t_a ≤ Zc t) →
        t_max + 1 - t_a ≤ stepPerPhase := by
      intro t_a t_max hta_le htmax_lt hin
      have hgrad_cmp : ∀ t₁ t₂, t_a ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ t_max → ∀ i,
          gOf t₁ i ≤ (6 / 5) * gOf t₂ i ∧ (5 / 6) * hOf t₂ i ≤ hOf t₁ i :=
        fun t₁ t₂ h1 h12 h2 i ↦ by
          have hm12 := hx_mono t₁ t₂ h12 (h2.trans htmax_lt.le)
          have hzp12 : Zp t₂ ≤ (6 / 5) * Zp t₁ := (hin t₂ (h1.trans h12) h2).1.trans
            (mul_le_mul_of_nonneg_left (hZp_mono t_a t₁ h1 (h12.trans (h2.trans htmax_lt.le)))
              (by positivity))
          have hzc12 : (5 / 6) * Zc t₁ ≤ Zc t₂ := (mul_le_mul_of_nonneg_left
            (hZc_anti t_a t₁ h1 (h12.trans (h2.trans htmax_lt.le))) (by positivity)).trans
            (hin t₂ (h1.trans h12) h2).2
          exact ⟨packingGrad_le_of_inPhase hη_pos hP' hm12.1 hzp12 i,
            coveringGradOn_ge_of_inPhase hη_pos hC (hS_ne_all t₂ (h2.trans htmax_lt.le))
              hm12.2 hm12.1 hzc12 i⟩
      have hsmall_run : ∀ u₀, t_a ≤ u₀ → u₀ ≤ t_max →
          (∀ t, u₀ ≤ t → t ≤ t_max → ∀ i, γOf t i ≤ 1 / 2) →
          t_max + 1 - u₀ ≤ smallPerPhase := fun u₀ hau hut hgam_small ↦ by
        have hv_sum : ∑ i : n, gOf t_max i * xStar i ≤ 1 :=
          (packingGrad_dot_xStar_le η P' (xOf t_max) hxStar_P').trans
            (inv_le_one_iff₀.mpr (Or.inr (by linarith)))
        refine smallSteps_interval_le
          (fun i ↦ mul_nonneg (packingGrad_nonneg η hP' (xOf t_max) i) (hxStar_nn i)) hv_sum
          (by positivity) hε0 hε1 hut (fun t _ _ i ↦ hx_pos t i) (fun t hut_lo htt_lt ↦ ?_)
          (fun i ↦ ?_)
        · exact small_step_potential_progress (hS_ne_all t (htt_lt.trans htmax_lt).le) hη_gt2
            hδ_pos hP' hC hxStar_nn hxStar_P' hxStar_C (hx_pos t) (packingGrad_nonneg η hP' _)
            (hstep_succ t (htt_lt.trans htmax_lt)).1 (hgam_small t hut_lo htt_lt.le)
            (fun i ↦ (hgrad_cmp t t_max (hau.trans hut_lo) htt_lt.le le_rfl i).1)
        · have h0u := (hx_mono 0 u₀ (Nat.zero_le u₀) (hut.trans htmax_lt.le)).1 i
          exact (div_le_div_of_nonneg_left (hx_pos t_max i).le (hx_pos 0 i) h0u).trans
            (hratio_all t_max i)
      let largeSet : Finset ℕ := (Finset.Icc t_a t_max).filter fun t ↦ ∃ i : n, 1 / 2 < γOf t i
      by_cases hL_ne : largeSet.Nonempty
      · set t_last := largeSet.max' hL_ne
        have ht_mem := Finset.max'_mem largeSet hL_ne
        have hta_last := (Finset.mem_Icc.mp (Finset.mem_filter.mp ht_mem).1).1
        have hlast_max := (Finset.mem_Icc.mp (Finset.mem_filter.mp ht_mem).1).2
        obtain ⟨i₀, hi₀⟩ := (Finset.mem_filter.mp ht_mem).2
        have hl_step : ∀ t, t_a ≤ t → t < t_last →
            (1 + 7 / (50 * η)) * xOf t i₀ ≤ xOf (t + 1) i₀ := fun t ht1 ht2 ↦ by
          have hcmp := hgrad_cmp t t_last ht1 ht2.le hlast_max i₀
          have hg := large_step_gamma_ge hcmp.1 hcmp.2 hi₀
          have hmul := mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ 1 / (2 * η))
          have heq : (1 / (2 * η)) * (7 / 25) = 7 / (50 * η) := by ring
          have h2 : 1 + 7 / (50 * η) ≤ 1 + (1 / (2 * η)) * γOf t i₀ := by linarith
          exact (mul_le_mul_of_nonneg_right h2 (hx_nn t i₀)).trans
            ((hstep_succ t (ht2.trans (hlast_max.trans_lt htmax_lt))).1 i₀)
        have hxa_ge := (hx_mono 0 t_a (Nat.zero_le t_a)
          (hta_last.trans (hlast_max.trans htmax_lt.le))).1 i₀
        have hl_len := largeSteps_interval_le hη_pos hta_last i₀ (hx_pos 0 i₀) hxa_ge
          hl_step (hratio_all t_last i₀)
        by_cases hlt_max : t_last < t_max
        · have hs_len : t_max + 1 - (t_last + 1) ≤ smallPerPhase := by
            refine hsmall_run (t_last + 1) (Nat.le_trans hta_last (Nat.le_succ t_last)) hlt_max ?_
            intro t ht1 ht2 i; by_contra hgt
            have hle_last := Finset.le_max' largeSet t (Finset.mem_filter.mpr
              ⟨Finset.mem_Icc.mpr ⟨hta_last.trans (Nat.le_of_succ_le ht1), ht2⟩,
                ⟨i, not_le.mp hgt⟩⟩)
            omega
          omega
        · have heq_max : t_last = t_max := le_antisymm hlast_max (not_lt.mp hlt_max)
          rw [← heq_max]; omega
      · have hs_len : t_max + 1 - t_a ≤ smallPerPhase := by
          refine hsmall_run t_a le_rfl hta_le fun t ht1 ht2 i ↦ ?_
          by_contra hgt
          exact hL_ne ⟨t, Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨ht1, ht2⟩, ⟨i, not_le.mp hgt⟩⟩⟩
        omega
    set Pc : ℕ := ⌈(2 * Real.log ((Fintype.card mP : ℝ) + (Fintype.card mC : ℝ)) + 3 * η) /
      Real.log (6 / 5)⌉₊
    have hlog65_pos : 0 < Real.log (6 / 5) := Real.log_pos (by norm_num)
    have hPhi_lt_Pc : Real.log (Zp T) - Real.log (Zc T) - (Real.log (Zp 0) - Real.log (Zc 0)) <
        (Pc : ℝ) * Real.log (6 / 5) :=
      hPhi_gap.trans_le ((div_le_iff₀ hlog65_pos).mp (Nat.le_ceil _))
    have hT_eq : T = (Pc + 2) * stepPerPhase := by dsimp only [T]; rw [mwuConvergeBound_def]
    have hstep_pos : 0 < stepPerPhase := by
      dsimp only [stepPerPhase, largePerPhase, smallPerPhase]; omega
    exact phase_count_contradiction hstep_pos hT_eq hZp_pos hZc_pos hZp_mono hZc_anti
      hPhi_lt_Pc hphase_len
  · have hSE : SOf T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hST
    have hout : mwuOutput P C ε useLineSearch T = some (xOf T) := by
      rw [mwuOutput_def, htr_eq T]; simp [hSE]
    exact ⟨xOf T, hout, mwuOutput_sound hP hP_col hC hε0 hε1 useLineSearch T hout⟩

/-- Trajectory witness corollary of `mwuTrace_iter_bound`: there exists `t ≤ mwuConvergeBound ...`
at which `mwuTrace` terminates in `some (x, ∅)` with `IsMixedPCRelApprox P C ε x`. -/
theorem mwuTrace_iter_bound_exists_le {mP mC n : Type*} [Fintype mP] [Nonempty mP]
    [Fintype mC] [DecidableEq mC] [Fintype n] [Nonempty n]
    {P : Matrix mP n ℝ} (hP : ∀ j i, 0 ≤ P j i) (hP_col : ∀ i, ∃ j, 0 < P j i)
    {C : Matrix mC n ℝ} (hC : ∀ k i, 0 ≤ C k i)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (useLineSearch : Bool)
    {xStar : n → ℝ} (hfeas : IsMixedPCFeasible P C xStar) :
    ∃ t ≤ mwuConvergeBound (Fintype.card mP) (Fintype.card mC) (Fintype.card n) ε,
      ∃ x : n → ℝ,
        mwuTrace P C ε useLineSearch t = some (x, ∅) ∧
        IsMixedPCRelApprox P C ε x := by
  obtain ⟨x, hout, happrox⟩ := mwuTrace_iter_bound hP hP_col hC hε0 hε1 useLineSearch hfeas
  set T := mwuConvergeBound (Fintype.card mP) (Fintype.card mC) (Fintype.card n) ε
  refine ⟨T, le_rfl, x, ?_, happrox⟩
  rw [mwuOutput_def] at hout
  rcases htr : mwuTrace P C ε useLineSearch T with _ | ⟨x', S'⟩
  · simp [htr] at hout
  · rw [htr] at hout
    by_cases hS : S' = ∅
    · simp only [hS, ↓reduceIte, Option.some.injEq] at hout; rw [hout, hS]
    · simp [hS] at hout

end Papers.arxiv_2307_03307
