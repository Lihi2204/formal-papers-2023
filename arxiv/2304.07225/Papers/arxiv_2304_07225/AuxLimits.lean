/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: João Domingos, João Xavier, "Distributed
   detection of ARMA signals", arXiv:2304.07225 (v1), https://arxiv.org/abs/2304.07225. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_07225.Defs
public import Mathlib.LinearAlgebra.Matrix.Vec

import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Auxiliary Limit Lemmas for Running Consensus Detection

This module formalizes the two auxiliary limit lemmas of Section VI-A and their Appendix proofs
from João Domingos and João Xavier, *"Distributed detection of ARMA signals"*
(`arXiv:2304.07225v1`), together with the Kronecker-product closure of consensus
eigendecompositions used for the covariance matrix recursion.

## Main declarations

* `Papers.arxiv_2304_07225.tendsto_zero_of_le_mul_add`: contracting limsup lemma (Appendix).
* `Papers.arxiv_2304_07225.HasConsensusEigenDecomp.kronecker`: closure of
  `HasConsensusEigenDecomp` under `W ⊗ₖ W`.
* `Papers.arxiv_2304_07225.consensusRec`, `consensusRec_zero`, `consensusRec_succ`: vector
  consensus recursion $v(0) = u(0)$, $v(k + 1) = W v(k) + u(k + 1)$.
* `Papers.arxiv_2304_07225.lemma1_consensus_recursion`,
  `Papers.arxiv_2304_07225.lemma1_consensus_recursion_entry`: Lemma 1 asymptotic consensus limit.
* `Papers.arxiv_2304_07225.lemma2_gaussianQ_asymptotic_eventually`,
  `Papers.arxiv_2304_07225.lemma2_gaussianQ_asymptotic`: Lemma 2 logarithmic Gaussian tail limit.

## Source correspondence

* Appendix (contracting limsup sequence lemma): `tendsto_zero_of_le_mul_add`.
* Section VI-A (Kronecker covariance recursion eigendecomposition):
  `HasConsensusEigenDecomp.kronecker`.
* Section VI-A, Lemma 1 and Appendix proof of Lemma 1 (see `README.md` for indexing notes):
  `consensusRec`, `consensusRec_zero`, `consensusRec_succ`, `lemma1_consensus_recursion`,
  `lemma1_consensus_recursion_entry`.
* Section VI-A, Lemma 2 and Appendix proof of Lemma 2: `lemma2_gaussianQ_asymptotic_eventually`,
  `lemma2_gaussianQ_asymptotic`.
-/

public section

noncomputable section

open Filter Asymptotics Matrix ProbabilityTheory
open scoped Topology Kronecker

namespace Papers.arxiv_2304_07225

/-! ### 1. Contracting Limsup Sequence Lemma (Appendix) -/

/-- Elementary contracting-limsup lemma (Appendix): if a nonnegative sequence
$a : \mathbb{N} \to \mathbb{R}$ satisfies $a(0) \le b(0)$ and
$a(k + 1) \le r\,a(k) + b(k + 1)$ for all $k$ with $|r| < 1$ and $b(k) \to 0$, then
$a(k) \to 0$. -/
theorem tendsto_zero_of_le_mul_add {a b : ℕ → ℝ} {r : ℝ}
    (ha_nonneg : ∀ k, 0 ≤ a k) (ha0 : a 0 ≤ b 0)
    (ha_rec : ∀ k, a (k + 1) ≤ r * a k + b (k + 1)) (hr : |r| < 1)
    (hb : Tendsto b atTop (𝓝 0)) :
    Tendsto a atTop (𝓝 0) := by
  have hb_abs : Tendsto (fun k ↦ |b k|) atTop (𝓝 0) := by simpa using hb.abs
  obtain ⟨B, hB⟩ := hb_abs.bddAbove_range
  have hBk : ∀ k, |b k| ≤ B := fun k ↦ hB ⟨k, rfl⟩
  have hB_nonneg : 0 ≤ B := (abs_nonneg (b 0)).trans (hBk 0)
  have h1r_pos : 0 < 1 - |r| := sub_pos.mpr hr
  have ha_bound : ∀ k, a k ≤ B / (1 - |r|) := by
    intro k
    induction k with
    | zero =>
      refine ha0.trans ((le_abs_self (b 0)).trans ((hBk 0).trans ?_))
      rw [le_div_iff₀ h1r_pos]
      nlinarith [abs_nonneg r, hB_nonneg]
    | succ k ih =>
      calc
        a (k + 1) ≤ r * a k + b (k + 1) := ha_rec k
        _ ≤ |r| * a k + |b (k + 1)| :=
            add_le_add (mul_le_mul_of_nonneg_right (le_abs_self r) (ha_nonneg k))
              (le_abs_self (b (k + 1)))
        _ ≤ |r| * (B / (1 - |r|)) + B :=
            add_le_add (mul_le_mul_of_nonneg_left ih (abs_nonneg r)) (hBk (k + 1))
        _ = B / (1 - |r|) := by
            field_simp [h1r_pos.ne']
            ring
  have ha_bdd_le : (atTop : Filter ℕ).IsBoundedUnder (· ≤ ·) a :=
    isBoundedUnder_of ⟨B / (1 - |r|), ha_bound⟩
  have ha_bdd_ge : (atTop : Filter ℕ).IsBoundedUnder (· ≥ ·) a :=
    isBoundedUnder_of ⟨0, ha_nonneg⟩
  have hL_nonneg : 0 ≤ limsup a atTop :=
    le_limsup_of_frequently_le (Eventually.of_forall ha_nonneg).frequently ha_bdd_le
  have hb_shift : Tendsto (fun k ↦ |b (k + 1)|) atTop (𝓝 0) :=
    hb_abs.comp (tendsto_add_atTop_nat 1)
  have hra_bdd_le : (atTop : Filter ℕ).IsBoundedUnder (· ≤ ·) (fun k ↦ |r| * a k) :=
    isBoundedUnder_of ⟨|r| * (B / (1 - |r|)), fun k ↦
      mul_le_mul_of_nonneg_left (ha_bound k) (abs_nonneg r)⟩
  have hra_bdd_ge : (atTop : Filter ℕ).IsBoundedUnder (· ≥ ·) (fun k ↦ |r| * a k) :=
    isBoundedUnder_of ⟨0, fun k ↦ mul_nonneg (abs_nonneg r) (ha_nonneg k)⟩
  have hsum_bdd_le :
      (atTop : Filter ℕ).IsBoundedUnder (· ≤ ·) (fun k ↦ |r| * a k + |b (k + 1)|) :=
    isBoundedUnder_of ⟨|r| * (B / (1 - |r|)) + B, fun k ↦
      add_le_add (mul_le_mul_of_nonneg_left (ha_bound k) (abs_nonneg r)) (hBk (k + 1))⟩
  have ha1_bdd_ge : (atTop : Filter ℕ).IsBoundedUnder (· ≥ ·) (fun k ↦ a (k + 1)) :=
    isBoundedUnder_of ⟨0, fun k ↦ ha_nonneg (k + 1)⟩
  have hr_bdd_le : (atTop : Filter ℕ).IsBoundedUnder (· ≤ ·) (fun _ : ℕ ↦ |r|) :=
    isBoundedUnder_of ⟨|r|, fun _ ↦ le_rfl⟩
  have hL_le : limsup a atTop ≤ |r| * limsup a atTop := by
    calc
      limsup a atTop = limsup (fun k ↦ a (k + 1)) atTop := (limsup_nat_add a 1).symm
      _ ≤ limsup (fun k ↦ |r| * a k + |b (k + 1)|) atTop := by
          refine limsup_le_limsup (Eventually.of_forall fun k ↦ ?_)
            ha1_bdd_ge.isCoboundedUnder_le hsum_bdd_le
          exact (ha_rec k).trans (add_le_add
            (mul_le_mul_of_nonneg_right (le_abs_self r) (ha_nonneg k))
            (le_abs_self (b (k + 1))))
      _ ≤ limsup (fun k ↦ |r| * a k) atTop + limsup (fun k ↦ |b (k + 1)|) atTop :=
          limsup_add_le hra_bdd_ge hra_bdd_le
            hb_shift.isBoundedUnder_ge.isCoboundedUnder_le hb_shift.isBoundedUnder_le
      _ ≤ limsup (fun _ : ℕ ↦ |r|) atTop * limsup a atTop + 0 := by
          rw [hb_shift.limsup_eq]
          refine add_le_add_left ?_ _
          exact limsup_mul_le (Eventually.of_forall fun _ ↦ abs_nonneg r).frequently
            hr_bdd_le (Eventually.of_forall ha_nonneg) ha_bdd_le
      _ = |r| * limsup a atTop := by rw [limsup_const, add_zero]
  have hL_le_zero : limsup a atTop ≤ 0 := by nlinarith
  exact tendsto_of_le_liminf_of_limsup_le
    (le_liminf_of_le ha_bdd_le.isCoboundedUnder_ge (Eventually.of_forall ha_nonneg))
    hL_le_zero ha_bdd_le ha_bdd_ge

/-! ### 2. Kronecker Closure of Consensus Eigendecompositions (Section VI-A) -/

private lemma consensusUnitVec_prod {ι : Type*} [Fintype ι] (i₁ i₂ : ι) :
    Matrix.consensusUnitVec (ι × ι) (i₁, i₂) =
      Matrix.consensusUnitVec ι i₁ * Matrix.consensusUnitVec ι i₂ := by
  simp only [Matrix.consensusUnitVec_apply, Fintype.card_prod, Nat.cast_mul]
  rw [Real.sqrt_mul_self (Nat.cast_nonneg _), ← mul_inv,
    Real.mul_self_sqrt (Nat.cast_nonneg _)]

private def kronDisagreementBasis {ι : Type*} [Fintype ι]
    (S : Matrix ι (Fin (Fintype.card ι - 1)) ℝ) :
    Matrix (ι × ι)
      (Fin (Fintype.card ι - 1) ⊕ Fin (Fintype.card ι - 1) ⊕
        (Fin (Fintype.card ι - 1) × Fin (Fintype.card ι - 1))) ℝ :=
  Matrix.of fun p k ↦
    match k with
    | .inl j => Matrix.consensusUnitVec ι p.1 * S p.2 j
    | .inr (.inl j) => S p.1 j * Matrix.consensusUnitVec ι p.2
    | .inr (.inr j) => S p.1 j.1 * S p.2 j.2

private def kronDisagreementEig {n : ℕ} (d : Fin (n - 1) → ℝ) :
    Fin (n - 1) ⊕ Fin (n - 1) ⊕ (Fin (n - 1) × Fin (n - 1)) → ℝ
  | .inl j => d j
  | .inr (.inl j) => d j
  | .inr (.inr j) => d j.1 * d j.2

private lemma kronDisagreementEig_abs_lt_one {n : ℕ} {d : Fin (n - 1) → ℝ}
    (hd : ∀ j, |d j| < 1) (k : Fin (n - 1) ⊕ Fin (n - 1) ⊕ (Fin (n - 1) × Fin (n - 1))) :
    |kronDisagreementEig d k| < 1 := by
  rcases k with j | j | ⟨j₁, j₂⟩
  · exact hd j
  · exact hd j
  · rw [kronDisagreementEig, abs_mul]
    calc
      |d j₁| * |d j₂| ≤ |d j₁| * 1 := mul_le_mul_of_nonneg_left (hd j₂).le (abs_nonneg _)
      _ = |d j₁| := mul_one _
      _ < 1 := hd j₁

private lemma sum_prod_mul_mul {ι : Type*} [Fintype ι] (A B C D : ι → ℝ) :
    ∑ p : ι × ι, (A p.1 * B p.2) * (C p.1 * D p.2) =
      (∑ i₁ : ι, A i₁ * C i₁) * (∑ i₂ : ι, B i₂ * D i₂) := by
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i₂ _ ↦ by ring

private lemma kronDisagreementBasis_col_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι (Fin (Fintype.card ι - 1)) ℝ} (hS : Matrix.IsDisagreementBasis S)
    (k : Fin (Fintype.card ι - 1) ⊕ Fin (Fintype.card ι - 1) ⊕
      (Fin (Fintype.card ι - 1) × Fin (Fintype.card ι - 1))) :
    ∑ p : ι × ι, kronDisagreementBasis S p k = 0 := by
  rcases k with j | j | ⟨j₁, j₂⟩ <;>
    simp [kronDisagreementBasis, Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul,
      hS.col_sum_eq_zero]

private lemma kronDisagreementBasis_transpose_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {S : Matrix ι (Fin (Fintype.card ι - 1)) ℝ}
    (hS : Matrix.IsDisagreementBasis S) :
    (kronDisagreementBasis S)ᵀ * kronDisagreementBasis S = 1 := by
  let u := Matrix.consensusUnitVec ι
  have h11 : ∑ i : ι, u i * u i = 1 := by
    simpa [u, dotProduct] using Matrix.consensusUnitVec_dotProduct_self (ι := ι)
  have h1S : ∀ j, ∑ i : ι, u i * S i j = 0 := fun j ↦ by
    simpa [u, dotProduct] using hS.dotProduct_consensusUnitVec_col j
  have hS1 : ∀ j, ∑ i : ι, S i j * u i = 0 := fun j ↦ by
    simpa [mul_comm] using h1S j
  have hSS : ∀ j₁ j₂, ∑ i : ι, S i j₁ * S i j₂ =
      (1 : Matrix (Fin (Fintype.card ι - 1)) (Fin (Fintype.card ι - 1)) ℝ) j₁ j₂ := by
    intro j₁ j₂
    simpa [Matrix.mul_apply, Matrix.transpose_apply] using
      congrFun (congrFun hS.transpose_mul_self j₁) j₂
  ext k₁ k₂
  rw [Matrix.mul_apply]
  rcases k₁ with j₁ | j₁ | ⟨j₁, j₁'⟩ <;> rcases k₂ with j₂ | j₂ | ⟨j₂, j₂'⟩ <;>
    simp only [Matrix.transpose_apply, kronDisagreementBasis, Matrix.of_apply]
  · rw [sum_prod_mul_mul u (fun i ↦ S i j₁) u (fun i ↦ S i j₂), h11, one_mul, hSS]
    simp [Matrix.one_apply]
  · rw [sum_prod_mul_mul u (fun i ↦ S i j₁) (fun i ↦ S i j₂) u, h1S, zero_mul]
    simp
  · rw [sum_prod_mul_mul u (fun i ↦ S i j₁) (fun i ↦ S i j₂) (fun i ↦ S i j₂'), h1S, zero_mul]
    simp
  · rw [sum_prod_mul_mul (fun i ↦ S i j₁) u u (fun i ↦ S i j₂), hS1, zero_mul]
    simp
  · rw [sum_prod_mul_mul (fun i ↦ S i j₁) u (fun i ↦ S i j₂) u, h11, mul_one, hSS]
    simp [Matrix.one_apply]
  · rw [sum_prod_mul_mul (fun i ↦ S i j₁) u (fun i ↦ S i j₂) (fun i ↦ S i j₂'), h1S, mul_zero]
    simp
  · rw [sum_prod_mul_mul (fun i ↦ S i j₁) (fun i ↦ S i j₁') u (fun i ↦ S i j₂), hS1, zero_mul]
    simp
  · rw [sum_prod_mul_mul (fun i ↦ S i j₁) (fun i ↦ S i j₁') (fun i ↦ S i j₂) u, hS1, mul_zero]
    simp
  · rw [sum_prod_mul_mul (fun i ↦ S i j₁) (fun i ↦ S i j₁') (fun i ↦ S i j₂) (fun i ↦ S i j₂'),
      hSS, hSS]
    by_cases h1 : j₁ = j₂ <;> by_cases h2 : j₁' = j₂' <;> simp [Matrix.one_apply, h1, h2]

private lemma mul_diagonal_transpose_apply {α β : Type*} [Fintype β] [DecidableEq β]
    (A : Matrix α β ℝ) (w : β → ℝ) (p q : α) :
    (A * Matrix.diagonal w * Aᵀ) p q = ∑ k, A p k * w k * A q k := by
  rw [Matrix.mul_apply]
  simp [Matrix.mul_diagonal, Matrix.transpose_apply]

private lemma kronDisagreementBasis_mul_diagonal_transpose_apply {ι : Type*} [Fintype ι]
    (S : Matrix ι (Fin (Fintype.card ι - 1)) ℝ)
    (c : Fin (Fintype.card ι - 1) → ℝ) (i₁ i₂ i₁' i₂' : ι) :
    (kronDisagreementBasis S * Matrix.diagonal (kronDisagreementEig c) *
        (kronDisagreementBasis S)ᵀ) (i₁, i₂) (i₁', i₂') =
      (Matrix.consensusUnitVec ι i₁ * Matrix.consensusUnitVec ι i₁') *
          (S * Matrix.diagonal c * Sᵀ) i₂ i₂' +
        (S * Matrix.diagonal c * Sᵀ) i₁ i₁' *
          (Matrix.consensusUnitVec ι i₂ * Matrix.consensusUnitVec ι i₂') +
        (S * Matrix.diagonal c * Sᵀ) i₁ i₁' * (S * Matrix.diagonal c * Sᵀ) i₂ i₂' := by
  rw [mul_diagonal_transpose_apply, mul_diagonal_transpose_apply, mul_diagonal_transpose_apply]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, kronDisagreementBasis,
    kronDisagreementEig, Matrix.of_apply]
  rw [← add_assoc]
  congr 1
  · congr 1
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    · rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ by ring
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j₂ _ ↦ by ring

private lemma kronDisagreementBasis_mul_transpose {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι (Fin (Fintype.card ι - 1)) ℝ} (hS : Matrix.IsDisagreementBasis S) :
    kronDisagreementBasis S * (kronDisagreementBasis S)ᵀ = Matrix.consensusProjMatrix (ι × ι) := by
  ext ⟨i₁, i₂⟩ ⟨i₁', i₂'⟩
  have h1 : Matrix.diagonal (kronDisagreementEig (fun _ : Fin (Fintype.card ι - 1) ↦ (1 : ℝ))) =
      1 := by
    ext k₁ k₂
    rcases k₁ with j₁ | j₁ | ⟨j₁, j₁'⟩ <;> rcases k₂ with j₂ | j₂ | ⟨j₂, j₂'⟩ <;>
      simp [Matrix.diagonal, Matrix.one_apply, kronDisagreementEig]
  have h_apply := kronDisagreementBasis_mul_diagonal_transpose_apply S (fun _ ↦ 1) i₁ i₂ i₁' i₂'
  rw [h1, Matrix.mul_one, Matrix.diagonal_one, Matrix.mul_one, hS.mul_transpose] at h_apply
  rw [h_apply, Matrix.consensusProjMatrix_eq_one_sub_vecMulVec,
    Matrix.consensusProjMatrix_eq_one_sub_vecMulVec]
  simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.vecMulVec_apply,
    consensusUnitVec_prod, Prod.mk.injEq, ite_and]
  split_ifs <;> ring

/-- Kronecker-product closure of consensus eigendecomposition (Section VI-A):
if `W` has a consensus eigendecomposition, then so does `W ⊗ₖ W` on `ι × ι`. -/
theorem HasConsensusEigenDecomp.kronecker {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W : Matrix ι ι ℝ} (hW : HasConsensusEigenDecomp W) :
    HasConsensusEigenDecomp (W ⊗ₖ W) := by
  cases isEmpty_or_nonempty ι with
  | inl _ =>
    have hcard0 : Fintype.card (ι × ι) - 1 = 0 := by simp [Fintype.card_eq_zero]
    have hempty : IsEmpty (Fin (Fintype.card (ι × ι) - 1)) := hcard0 ▸ inferInstance
    rw [hasConsensusEigenDecomp_def]
    refine ⟨0, 0, ?_, fun j ↦ hempty.elim j, ?_⟩
    · rw [Matrix.isDisagreementBasis_def]
      refine ⟨fun j ↦ hempty.elim j, ?_, ?_⟩
      · ext j; exact hempty.elim j
      · ext p; exact isEmptyElim p.1
    · ext p; exact isEmptyElim p.1
  | inr _ =>
    rw [hasConsensusEigenDecomp_def] at hW ⊢
    obtain ⟨S, d, hS, hd, rfl⟩ := hW
    have hcard : Fintype.card (Fin (Fintype.card ι - 1) ⊕ Fin (Fintype.card ι - 1) ⊕
        (Fin (Fintype.card ι - 1) × Fin (Fintype.card ι - 1))) =
        Fintype.card (ι × ι) - 1 := by
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := ι))
      rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_prod, Fintype.card_prod,
        Fintype.card_fin, hm, Nat.succ_eq_add_one, Nat.add_sub_cancel]
      rw [show (m + 1) * (m + 1) = m * m + 2 * m + 1 by ring, Nat.add_sub_cancel]
      ring
    let e := Fintype.equivFinOfCardEq hcard
    refine ⟨(kronDisagreementBasis S).submatrix id e.symm, kronDisagreementEig d ∘ e.symm, ?_,
      fun j ↦ kronDisagreementEig_abs_lt_one hd (e.symm j), ?_⟩
    · rw [Matrix.isDisagreementBasis_def]
      refine ⟨fun j ↦ kronDisagreementBasis_col_sum hS (e.symm j), ?_, ?_⟩
      · ext j₁ j₂
        have hj := congrFun (congrFun (kronDisagreementBasis_transpose_mul_self hS)
          (e.symm j₁)) (e.symm j₂)
        simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply,
          Matrix.one_apply, e.symm.injective.eq_iff] using hj
      · ext p q
        have hpq := congrFun (congrFun (kronDisagreementBasis_mul_transpose hS) p) q
        rw [Matrix.mul_apply] at hpq ⊢
        simpa only [Matrix.submatrix_apply, id_eq, Matrix.transpose_apply] using
          (e.symm.sum_comp fun k ↦ kronDisagreementBasis S p k *
            kronDisagreementBasis S q k).trans hpq
    · ext ⟨i₁, i₂⟩ ⟨i₁', i₂'⟩
      have hdiag : ((kronDisagreementBasis S).submatrix id e.symm *
          Matrix.diagonal (kronDisagreementEig d ∘ e.symm) *
          ((kronDisagreementBasis S).submatrix id e.symm)ᵀ) (i₁, i₂) (i₁', i₂') =
          (kronDisagreementBasis S * Matrix.diagonal (kronDisagreementEig d) *
            (kronDisagreementBasis S)ᵀ) (i₁, i₂) (i₁', i₂') := by
        rw [mul_diagonal_transpose_apply, mul_diagonal_transpose_apply]
        simp only [Matrix.submatrix_apply, id_eq]
        exact e.symm.sum_comp fun k ↦ kronDisagreementBasis S (i₁, i₂) k *
          kronDisagreementEig d k * kronDisagreementBasis S (i₁', i₂') k
      rw [Matrix.add_apply, Matrix.vecMulVec_apply, hdiag,
        kronDisagreementBasis_mul_diagonal_transpose_apply, Matrix.kroneckerMap_apply,
        Matrix.add_apply, Matrix.add_apply, Matrix.vecMulVec_apply, Matrix.vecMulVec_apply,
        consensusUnitVec_prod, consensusUnitVec_prod]
      ring

/-! ### 3. Vector Consensus Recursion and Lemma 1 (Section VI-A, Lemma 1) -/

/-- Vector consensus recursion (Section VI-A, Lemma 1 / Appendix):
$v(0) = u(0)$ and $v(k + 1) = W v(k) + u(k + 1)$ for $k \in \mathbb{N}$
(corresponding to $v(-1) = 0$). -/
def consensusRec {ι : Type*} [Fintype ι] (W : Matrix ι ι ℝ) (u : ℕ → ι → ℝ) :
    ℕ → ι → ℝ
  | 0 => u 0
  | k + 1 => W *ᵥ consensusRec W u k + u (k + 1)

@[simp]
theorem consensusRec_zero {ι : Type*} [Fintype ι] (W : Matrix ι ι ℝ) (u : ℕ → ι → ℝ) :
    consensusRec W u 0 = u 0 := by rfl

@[simp]
theorem consensusRec_succ {ι : Type*} [Fintype ι] (W : Matrix ι ι ℝ) (u : ℕ → ι → ℝ)
    (k : ℕ) :
    consensusRec W u (k + 1) = W *ᵥ consensusRec W u k + u (k + 1) := by rfl

private lemma sum_consensusRec {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {W : Matrix ι ι ℝ} (hW : HasConsensusEigenDecomp W) (u : ℕ → ι → ℝ) (k : ℕ) :
    ∑ i, consensusRec W u k i = ∑ m ∈ Finset.range (k + 1), ∑ i, u m i := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1W : ∑ i, (W *ᵥ consensusRec W u k) i = ∑ i, consensusRec W u k i := by
      have hrow := hW.const_vecMul 1
      calc
        ∑ i, (W *ᵥ consensusRec W u k) i
            = (fun _ : ι ↦ (1 : ℝ)) ⬝ᵥ (W *ᵥ consensusRec W u k) := by simp [dotProduct]
        _ = ((fun _ : ι ↦ (1 : ℝ)) ᵥ* W) ⬝ᵥ consensusRec W u k := by
            rw [Matrix.dotProduct_mulVec]
        _ = (fun _ : ι ↦ (1 : ℝ)) ⬝ᵥ consensusRec W u k := by rw [hrow]
        _ = ∑ i, consensusRec W u k i := by simp [dotProduct]
    simp only [consensusRec_succ, Pi.add_apply, Finset.sum_add_distrib, h1W, ih,
      Finset.sum_range_succ]

private lemma transpose_mul_consensus_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι (Fin (Fintype.card ι - 1)) ℝ} (hS : Matrix.IsDisagreementBasis S)
    (d : Fin (Fintype.card ι - 1) → ℝ) (x : ι → ℝ) :
    Sᵀ *ᵥ ((Matrix.vecMulVec (Matrix.consensusUnitVec ι) (Matrix.consensusUnitVec ι) +
        S * Matrix.diagonal d * Sᵀ) *ᵥ x) =
      Matrix.diagonal d *ᵥ (Sᵀ *ᵥ x) := by
  rw [Matrix.add_mulVec, Matrix.mulVec_add, Matrix.vecMulVec_mulVec, op_smul_eq_smul,
    Matrix.mulVec_smul, hS.transpose_mulVec_consensusUnitVec, smul_zero, zero_add,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.mul_assoc Sᵀ, ← Matrix.mul_assoc Sᵀ,
    hS.transpose_mul_self, Matrix.one_mul]

private lemma tendsto_sum_div_timeScaling {s : ℕ → ℝ} {θ : ℝ} {reg : TimeScaling}
    (hsum : (fun k ↦ (∑ m ∈ Finset.range (k + 1), s m) - θ * reg.eval k) =o[atTop] reg.eval) :
    Tendsto (fun k ↦ (∑ m ∈ Finset.range (k + 1), s m) / reg.eval k) atTop (𝓝 θ) := by
  have hlim : Tendsto
      (fun k ↦ ((∑ m ∈ Finset.range (k + 1), s m) - θ * reg.eval k) / reg.eval k + θ)
      atTop (𝓝 (0 + θ)) :=
    (isLittleO_timeScaling_iff_tendsto_div.mp hsum).add_const θ
  rw [zero_add] at hlim
  refine hlim.congr fun k ↦ ?_
  have hf : reg.eval k ≠ 0 := (reg.eval_pos k).ne'
  field_simp [hf]
  ring

private lemma tendsto_term_div_timeScaling {s : ℕ → ℝ} {θ : ℝ} {reg : TimeScaling}
    (hsum : (fun k ↦ (∑ m ∈ Finset.range (k + 1), s m) - θ * reg.eval k) =o[atTop] reg.eval) :
    Tendsto (fun k ↦ s k / reg.eval k) atTop (𝓝 0) := by
  have hdiv := tendsto_sum_div_timeScaling hsum
  rw [← tendsto_add_atTop_iff_nat 1]
  have hdiv1 : Tendsto (fun k ↦ (∑ m ∈ Finset.range (k + 2), s m) / reg.eval (k + 1))
      atTop (𝓝 θ) := hdiv.comp (tendsto_add_atTop_nat 1)
  cases reg with
  | regimeA =>
    have hden : Tendsto (fun k : ℕ ↦ (k : ℝ) + 2) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have hratio : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) / ((k : ℝ) + 2)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) - 1 / ((k : ℝ) + 2)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hden)
      rw [sub_zero] at h1
      refine h1.congr fun k ↦ ?_
      have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
      field_simp [hk2]
      ring
    have hdiff := hdiv1.sub (hratio.mul hdiv)
    rw [one_mul, sub_self] at hdiff
    refine hdiff.congr fun k ↦ ?_
    simp only [TimeScaling.eval_regimeA, Nat.cast_add, Nat.cast_one,
      Finset.sum_range_succ (n := k + 1)]
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have hk2 : (k : ℝ) + 1 + 1 ≠ 0 := by positivity
    field_simp [hk1, hk2]
    ring
  | regimeB =>
    have hdiff := hdiv1.sub hdiv
    rw [sub_self] at hdiff
    refine hdiff.congr fun k ↦ ?_
    simp [TimeScaling.eval_regimeB, Finset.sum_range_succ]

private lemma tendsto_disagreement_coord_div {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {S : Matrix ι (Fin (Fintype.card ι - 1)) ℝ} (hS : Matrix.IsDisagreementBasis S)
    {d : Fin (Fintype.card ι - 1) → ℝ} (hd : ∀ j, |d j| < 1)
    {u : ℕ → ι → ℝ} {θ : ℝ} {reg : TimeScaling}
    (hu_nonneg : ∀ k i, 0 ≤ u k i)
    (hsum : (fun k ↦ (∑ m ∈ Finset.range (k + 1), ∑ i, u m i) - θ * reg.eval k) =o[atTop]
      reg.eval)
    (j : Fin (Fintype.card ι - 1)) :
    Tendsto
      (fun k ↦ (Sᵀ *ᵥ consensusRec (Matrix.vecMulVec (Matrix.consensusUnitVec ι)
        (Matrix.consensusUnitVec ι) + S * Matrix.diagonal d * Sᵀ) u k) j / reg.eval k)
      atTop (𝓝 0) := by
  let W := Matrix.vecMulVec (Matrix.consensusUnitVec ι) (Matrix.consensusUnitVec ι) +
    S * Matrix.diagonal d * Sᵀ
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i : ι ↦ |S i j|)
  have hM_le : ∀ i : ι, |S i j| ≤ M := fun i ↦ Finset.le_sup' (fun i ↦ |S i j|) (Finset.mem_univ i)
  have hu_bound : ∀ k, |(Sᵀ *ᵥ u k) j / reg.eval k| ≤ M * ((∑ i, u k i) / reg.eval k) := by
    intro k
    have hsum_le : |(Sᵀ *ᵥ u k) j| ≤ M * ∑ i, u k i := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      calc
        |∑ i, S i j * u k i| ≤ ∑ i, |S i j * u k i| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i, |S i j| * u k i :=
            Finset.sum_congr rfl fun i _ ↦ by rw [abs_mul, abs_of_nonneg (hu_nonneg k i)]
        _ ≤ ∑ i, M * u k i :=
            Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hM_le i) (hu_nonneg k i)
        _ = M * ∑ i, u k i := by rw [Finset.mul_sum]
    have hf_pos : 0 < reg.eval k := reg.eval_pos k
    rw [abs_div, abs_of_pos hf_pos, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hsum_le hf_pos.le
  have hb_lim : Tendsto (fun k ↦ M * ((∑ i, u k i) / reg.eval k)) atTop (𝓝 0) := by
    simpa [mul_zero] using tendsto_const_nhds.mul (tendsto_term_div_timeScaling hsum)
  have ha_lim : Tendsto (fun k ↦ |(Sᵀ *ᵥ consensusRec W u k) j / reg.eval k|) atTop (𝓝 0) := by
    refine tendsto_zero_of_le_mul_add (r := |d j|) (fun k ↦ abs_nonneg _) ?_ ?_
      (by simpa using hd j) hb_lim
    · simpa using hu_bound 0
    · intro k
      have hfk_pos : 0 < reg.eval k := reg.eval_pos k
      have hfk1_pos : 0 < reg.eval (k + 1) := reg.eval_pos (k + 1)
      have hmono : reg.eval k / reg.eval (k + 1) ≤ 1 :=
        (div_le_one hfk1_pos).mpr (reg.eval_mono (Nat.le_succ k))
      have hrec : (Sᵀ *ᵥ consensusRec W u (k + 1)) j =
          d j * (Sᵀ *ᵥ consensusRec W u k) j + (Sᵀ *ᵥ u (k + 1)) j := by
        rw [consensusRec_succ, Matrix.mulVec_add, Pi.add_apply,
          transpose_mul_consensus_mulVec hS d, Matrix.mulVec_diagonal]
      calc
        |(Sᵀ *ᵥ consensusRec W u (k + 1)) j / reg.eval (k + 1)|
            = |d j * (reg.eval k / reg.eval (k + 1)) *
                ((Sᵀ *ᵥ consensusRec W u k) j / reg.eval k) +
                (Sᵀ *ᵥ u (k + 1)) j / reg.eval (k + 1)| := by
                congr 1
                rw [hrec]
                field_simp [hfk_pos.ne', hfk1_pos.ne']
        _ ≤ |d j * (reg.eval k / reg.eval (k + 1)) *
                ((Sᵀ *ᵥ consensusRec W u k) j / reg.eval k)| +
              |(Sᵀ *ᵥ u (k + 1)) j / reg.eval (k + 1)| := abs_add_le _ _
        _ = |d j| * (reg.eval k / reg.eval (k + 1)) *
              |(Sᵀ *ᵥ consensusRec W u k) j / reg.eval k| +
              |(Sᵀ *ᵥ u (k + 1)) j / reg.eval (k + 1)| := by
              rw [abs_mul, abs_mul, abs_of_nonneg (div_nonneg hfk_pos.le hfk1_pos.le)]
        _ ≤ |d j| * 1 * |(Sᵀ *ᵥ consensusRec W u k) j / reg.eval k| +
              M * ((∑ i, u (k + 1) i) / reg.eval (k + 1)) :=
            add_le_add (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hmono (abs_nonneg (d j))) (abs_nonneg _))
              (hu_bound (k + 1))
        _ = |d j| * |(Sᵀ *ᵥ consensusRec W u k) j / reg.eval k| +
              M * ((∑ i, u (k + 1) i) / reg.eval (k + 1)) := by rw [mul_one]
  exact (tendsto_zero_iff_abs_tendsto_zero _).mpr ha_lim

/-- Asymptotic consensus limit for vector recursions (Section VI-A, Lemma 1): if $W$ admits a
consensus eigendecomposition (`HasConsensusEigenDecomp W`), $(u(k))_{k \ge 0}$ has nonnegative
entries, and $\sum_{m=0}^k \sum_i u_i(m) = \theta f(k) + o(f(k))$ for a time-scaling regime
$f \in \mathcal{F}$, then $v(k) / f(k) \to (\theta / |\iota|) \mathbf{1}$. -/
theorem lemma1_consensus_recursion {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {W : Matrix ι ι ℝ} {u : ℕ → ι → ℝ} {θ : ℝ} {reg : TimeScaling}
    (hW : HasConsensusEigenDecomp W) (hu_nonneg : ∀ k i, 0 ≤ u k i)
    (hsum : (fun k ↦ (∑ m ∈ Finset.range (k + 1), ∑ i, u m i) - θ * reg.eval k) =o[atTop]
      reg.eval) :
    Tendsto (fun k i ↦ consensusRec W u k i / reg.eval k) atTop
      (𝓝 (fun _ ↦ θ / Fintype.card ι)) := by
  have hW_copy := hW
  rw [hasConsensusEigenDecomp_def] at hW
  obtain ⟨S, d, hS, hd, rfl⟩ := hW
  have hcons : Tendsto
      (fun k ↦ (Matrix.consensusUnitVec ι ⬝ᵥ consensusRec
        (Matrix.vecMulVec (Matrix.consensusUnitVec ι) (Matrix.consensusUnitVec ι) +
          S * Matrix.diagonal d * Sᵀ) u k) / reg.eval k)
      atTop (𝓝 (θ / Real.sqrt (Fintype.card ι))) := by
    have hdiv := (tendsto_sum_div_timeScaling hsum).div_const (Real.sqrt (Fintype.card ι))
    refine hdiv.congr fun k ↦ ?_
    rw [Matrix.dotProduct_consensusUnitVec_eq_div, sum_consensusRec hW_copy]
    ring
  refine tendsto_pi_nhds.mpr fun i ↦ ?_
  have hcoord : (fun k ↦ consensusRec
      (Matrix.vecMulVec (Matrix.consensusUnitVec ι) (Matrix.consensusUnitVec ι) +
        S * Matrix.diagonal d * Sᵀ) u k i / reg.eval k) =
      (fun k ↦ ((Matrix.consensusUnitVec ι ⬝ᵥ consensusRec
        (Matrix.vecMulVec (Matrix.consensusUnitVec ι) (Matrix.consensusUnitVec ι) +
          S * Matrix.diagonal d * Sᵀ) u k) / reg.eval k) * Matrix.consensusUnitVec ι i +
        ∑ j, S i j * ((Sᵀ *ᵥ consensusRec
          (Matrix.vecMulVec (Matrix.consensusUnitVec ι) (Matrix.consensusUnitVec ι) +
            S * Matrix.diagonal d * Sᵀ) u k) j / reg.eval k)) := by
    ext k
    have hdecomp := congrFun (hS.eq_consensus_add_mulVec (consensusRec
      (Matrix.vecMulVec (Matrix.consensusUnitVec ι) (Matrix.consensusUnitVec ι) +
        S * Matrix.diagonal d * Sᵀ) u k)) i
    nth_rw 1 [hdecomp]
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_div, mul_div_right_comm]
    congr 1
    simp only [Matrix.mulVec, dotProduct, Finset.sum_div, mul_div_assoc]
  rw [hcoord]
  have h1 : Tendsto (fun k ↦ ((Matrix.consensusUnitVec ι ⬝ᵥ consensusRec
      (Matrix.vecMulVec (Matrix.consensusUnitVec ι) (Matrix.consensusUnitVec ι) +
        S * Matrix.diagonal d * Sᵀ) u k) / reg.eval k) * Matrix.consensusUnitVec ι i)
      atTop (𝓝 (θ / Fintype.card ι)) := by
    have hm := hcons.mul_const (Matrix.consensusUnitVec ι i)
    have htarget : θ / Real.sqrt (Fintype.card ι) * Matrix.consensusUnitVec ι i =
        θ / Fintype.card ι := by
      rw [Matrix.consensusUnitVec_apply, div_eq_mul_inv, mul_assoc, ← mul_inv,
        Real.mul_self_sqrt (Nat.cast_nonneg _), div_eq_mul_inv]
    rwa [htarget] at hm
  have h2 : Tendsto (fun k ↦ ∑ j, S i j * ((Sᵀ *ᵥ consensusRec
      (Matrix.vecMulVec (Matrix.consensusUnitVec ι) (Matrix.consensusUnitVec ι) +
        S * Matrix.diagonal d * Sᵀ) u k) j / reg.eval k))
      atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ fun j _ ↦
      (tendsto_const_nhds (x := S i j)).mul (tendsto_disagreement_coord_div hS hd hu_nonneg hsum j)
  simpa [add_zero] using h1.add h2

/-- Entrywise version of `lemma1_consensus_recursion` for a fixed coordinate `i : ι`. -/
theorem lemma1_consensus_recursion_entry {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {W : Matrix ι ι ℝ} {u : ℕ → ι → ℝ} {θ : ℝ} {reg : TimeScaling}
    (hW : HasConsensusEigenDecomp W) (hu_nonneg : ∀ k i, 0 ≤ u k i)
    (hsum : (fun k ↦ (∑ m ∈ Finset.range (k + 1), ∑ i, u m i) - θ * reg.eval k) =o[atTop]
      reg.eval)
    (i : ι) :
    Tendsto (fun k ↦ consensusRec W u k i / reg.eval k) atTop (𝓝 (θ / Fintype.card ι)) :=
  tendsto_pi_nhds.mp (lemma1_consensus_recursion hW hu_nonneg hsum) i

/-! ### 4. Logarithmic Gaussian Tail Asymptotic (Section VI-A, Lemma 2) -/

private lemma gaussianQ_two_sided_bound {t : ℝ} (ht : 0 < t) :
    t / (1 + t ^ 2) * Real.exp (-t ^ 2 / 2) < Real.sqrt (2 * Real.pi) * gaussianQ t ∧
      Real.sqrt (2 * Real.pi) * gaussianQ t < (1 / t) * Real.exp (-t ^ 2 / 2) := by
  have hsp : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hφ_pos : 0 < gaussianPDFReal 0 1 t := gaussianPDFReal_pos 0 1 t one_ne_zero
  have hφ_eq : gaussianPDFReal 0 1 t = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-t ^ 2 / 2) := by
    rw [TauCeti.Probability.gaussianPDFReal_zero_one, show -(t ^ 2 / 2) = -t ^ 2 / 2 by ring]
  have hsp_φ : Real.sqrt (2 * Real.pi) * gaussianPDFReal 0 1 t = Real.exp (-t ^ 2 / 2) := by
    rw [hφ_eq, ← mul_assoc, mul_inv_cancel₀ hsp.ne', one_mul]
  constructor
  · have hmr := mul_lt_mul_of_pos_right (div_add_one_lt_millsRatio t)
      (mul_pos hsp hφ_pos)
    have hlhs : t / (t ^ 2 + 1) * (Real.sqrt (2 * Real.pi) * gaussianPDFReal 0 1 t) =
        t / (1 + t ^ 2) * Real.exp (-t ^ 2 / 2) := by
      rw [hsp_φ, add_comm 1 (t ^ 2)]
    have hrhs : millsRatio t * (Real.sqrt (2 * Real.pi) * gaussianPDFReal 0 1 t) =
        Real.sqrt (2 * Real.pi) * gaussianQ t := by
      rw [gaussianQ_eq_millsRatio_mul_gaussianPDFReal t]
      ring
    linarith
  · have hg := mul_lt_mul_of_pos_left (mul_gaussianQ_lt_gaussianPDFReal t) hsp
    have hdiv := div_lt_div_of_pos_right hg ht
    have hlhs : Real.sqrt (2 * Real.pi) * (t * gaussianQ t) / t =
        Real.sqrt (2 * Real.pi) * gaussianQ t := by
      field_simp [ht.ne']
    have hrhs : Real.sqrt (2 * Real.pi) * gaussianPDFReal 0 1 t / t =
        (1 / t) * Real.exp (-t ^ 2 / 2) := by
      rw [hsp_φ]
      ring
    linarith

private lemma neg_log_gaussianQ_bounds {t : ℝ} (ht : 0 < t) :
    t ^ 2 / 2 + Real.log (Real.sqrt (2 * Real.pi)) + Real.log t < -Real.log (gaussianQ t) ∧
      -Real.log (gaussianQ t) <
        t ^ 2 / 2 + Real.log (Real.sqrt (2 * Real.pi)) + Real.log t + t⁻¹ ^ 2 := by
  obtain ⟨hl, hu⟩ := gaussianQ_two_sided_bound ht
  have hsp : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hq : 0 < gaussianQ t := gaussianQ_pos t
  have hlog_prod : Real.log (Real.sqrt (2 * Real.pi) * gaussianQ t) =
      Real.log (Real.sqrt (2 * Real.pi)) + Real.log (gaussianQ t) :=
    Real.log_mul hsp.ne' hq.ne'
  constructor
  · have hlt := Real.log_lt_log (mul_pos hsp hq) hu
    rw [hlog_prod, Real.log_mul (one_div_pos.mpr ht).ne' (Real.exp_pos _).ne',
      one_div, Real.log_inv, Real.log_exp] at hlt
    linarith
  · have hlt := Real.log_lt_log (mul_pos (div_pos ht (by positivity)) (Real.exp_pos _)) hl
    have hfrac : t / (1 + t ^ 2) = (t * (1 + t⁻¹ ^ 2))⁻¹ := by
      field_simp [ht.ne']
      ring
    have h1t : 1 + t⁻¹ ^ 2 ≠ 0 := ne_of_gt (by positivity)
    rw [hlog_prod, hfrac, Real.log_mul (inv_pos.mpr (by positivity)).ne' (Real.exp_pos _).ne',
      Real.log_inv, Real.log_mul ht.ne' h1t, Real.log_exp] at hlt
    have hlog1 : Real.log (1 + t⁻¹ ^ 2) ≤ t⁻¹ ^ 2 := by
      linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + t⁻¹ ^ 2)]
    linarith

private lemma lemma2_gaussianQ_asymptotic_aux {u v : ℕ → ℝ} {θ : ℝ}
    (hθ : 0 < θ) (hu_ev : ∀ᶠ k in atTop, 0 < u k) (hv_ev : ∀ᶠ k in atTop, 0 < v k)
    (hu : Tendsto u atTop (𝓝 θ)) (hv : Tendsto v atTop atTop) :
    Tendsto (fun k ↦ -Real.log (gaussianQ (u k * Real.sqrt (v k))) / v k)
      atTop (𝓝 (θ ^ 2 / 2)) := by
  let L : ℕ → ℝ := fun k ↦
    u k ^ 2 / 2 + (Real.log (Real.sqrt (2 * Real.pi)) + Real.log (u k)) / v k +
      (Real.log (v k) / v k) / 2
  let U : ℕ → ℝ := fun k ↦ L k + (u k ^ 2 * v k ^ 2)⁻¹
  have hlog_u : Tendsto (fun k ↦ Real.log (u k)) atTop (𝓝 (Real.log θ)) :=
    (Real.continuousAt_log hθ.ne').tendsto.comp hu
  have hterm1 : Tendsto (fun k ↦ u k ^ 2 / 2) atTop (𝓝 (θ ^ 2 / 2)) :=
    (hu.pow 2).div_const 2
  have hterm2 : Tendsto (fun k ↦ (Real.log (Real.sqrt (2 * Real.pi)) + Real.log (u k)) / v k)
      atTop (𝓝 0) :=
    (tendsto_const_nhds.add hlog_u).div_atTop hv
  have hterm3 : Tendsto (fun k ↦ (Real.log (v k) / v k) / 2) atTop (𝓝 0) := by
    have hlogv : Tendsto (fun k ↦ Real.log (v k) / v k) atTop (𝓝 0) :=
      ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp hv).congr
        (fun k ↦ by simp)
    simpa using hlogv.div_const 2
  have hL : Tendsto L atTop (𝓝 (θ ^ 2 / 2)) := by
    simpa [L, add_zero] using (hterm1.add hterm2).add hterm3
  have hU_tail : Tendsto (fun k ↦ (u k ^ 2 * v k ^ 2)⁻¹) atTop (𝓝 0) := by
    have hv2 : Tendsto (fun k ↦ v k ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hv
    exact ((hu.pow 2).pos_mul_atTop (sq_pos_of_pos hθ) hv2).inv_tendsto_atTop
  have hU : Tendsto U atTop (𝓝 (θ ^ 2 / 2)) := by
    simpa [U, add_zero] using hL.add hU_tail
  have hle_L : L ≤ᶠ[atTop] fun k ↦ -Real.log (gaussianQ (u k * Real.sqrt (v k))) / v k := by
    filter_upwards [hu_ev, hv_ev] with k huk hvk
    have ht_pos : 0 < u k * Real.sqrt (v k) := mul_pos huk (Real.sqrt_pos.mpr hvk)
    have hlow := div_lt_div_of_pos_right (neg_log_gaussianQ_bounds ht_pos).1 hvk
    have hrewrite :
        ((u k * Real.sqrt (v k)) ^ 2 / 2 + Real.log (Real.sqrt (2 * Real.pi)) +
          Real.log (u k * Real.sqrt (v k))) / v k = L k := by
      rw [mul_pow, Real.sq_sqrt hvk.le, Real.log_mul huk.ne' (Real.sqrt_pos.mpr hvk).ne',
        Real.log_sqrt hvk.le]
      dsimp only [L]
      field_simp [hvk.ne']
      ring
    linarith [hlow, hrewrite]
  have hle_U : (fun k ↦ -Real.log (gaussianQ (u k * Real.sqrt (v k))) / v k) ≤ᶠ[atTop] U := by
    filter_upwards [hu_ev, hv_ev] with k huk hvk
    have ht_pos : 0 < u k * Real.sqrt (v k) := mul_pos huk (Real.sqrt_pos.mpr hvk)
    have hhigh := div_lt_div_of_pos_right (neg_log_gaussianQ_bounds ht_pos).2 hvk
    have hrewrite :
        ((u k * Real.sqrt (v k)) ^ 2 / 2 + Real.log (Real.sqrt (2 * Real.pi)) +
          Real.log (u k * Real.sqrt (v k)) + (u k * Real.sqrt (v k))⁻¹ ^ 2) / v k = U k := by
      rw [mul_pow, Real.sq_sqrt hvk.le, Real.log_mul huk.ne' (Real.sqrt_pos.mpr hvk).ne',
        Real.log_sqrt hvk.le, inv_pow, mul_pow, Real.sq_sqrt hvk.le]
      dsimp only [U, L]
      field_simp [huk.ne', hvk.ne']
      ring
    linarith [hhigh, hrewrite]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hL hU hle_L hle_U

/-- Logarithmic asymptotic for the standard Gaussian tail (Section VI-A, Lemma 2): if
$u(k) \to \theta > 0$ and $v(k) \to +\infty$, then
$-\log Q(u(k)\sqrt{v(k)}) / v(k) \to \theta^2 / 2$ (without requiring global positivity of
$u$ and $v$ at early indices). -/
theorem lemma2_gaussianQ_asymptotic_eventually {u v : ℕ → ℝ} {θ : ℝ}
    (hθ : 0 < θ) (hu : Tendsto u atTop (𝓝 θ)) (hv : Tendsto v atTop atTop) :
    Tendsto (fun k ↦ -Real.log (gaussianQ (u k * Real.sqrt (v k))) / v k)
      atTop (𝓝 (θ ^ 2 / 2)) :=
  lemma2_gaussianQ_asymptotic_aux hθ (hu.eventually (eventually_gt_nhds hθ))
    (hv.eventually_gt_atTop 0) hu hv

/-- Logarithmic asymptotic for the standard Gaussian tail (Section VI-A, Lemma 2): if
$u(k) > 0$ and $v(k) > 0$ for all $k$, $u(k) \to \theta > 0$, and $v(k) \to +\infty$, then
$-\log Q(u(k)\sqrt{v(k)}) / v(k) \to \theta^2 / 2$. -/
theorem lemma2_gaussianQ_asymptotic {u v : ℕ → ℝ} {θ : ℝ}
    (hθ : 0 < θ) (hu_pos : ∀ k, 0 < u k) (hv_pos : ∀ k, 0 < v k)
    (hu : Tendsto u atTop (𝓝 θ)) (hv : Tendsto v atTop atTop) :
    Tendsto (fun k ↦ -Real.log (gaussianQ (u k * Real.sqrt (v k))) / v k)
      atTop (𝓝 (θ ^ 2 / 2)) :=
  lemma2_gaussianQ_asymptotic_aux hθ (Eventually.of_forall hu_pos)
    (Eventually.of_forall hv_pos) hu hv

end Papers.arxiv_2304_07225
