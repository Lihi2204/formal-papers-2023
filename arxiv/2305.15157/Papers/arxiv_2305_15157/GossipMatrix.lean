/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yifan Shi, Yingqi Liu, Yan Sun, Zihao Lin,
   Li Shen, Xueqian Wang, Dacheng Tao, "Towards More Suitable Personalization in Federated
   Learning via Decentralized Partial Model Training", arXiv:2305.15157 (v1),
   https://arxiv.org/abs/2305.15157v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.AcceleratedGossip.Basic
public import PaperLib.Optimization.FirstOrder.FastMix
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gossip Mixing Matrices and Spectral Contraction (Definition 1 & Lemma 1)

Formalizes Definition 1 and Lemma 1 (`\label{mi}`, cited from
Lian et al. 2017, Lemma 4) from `arXiv:2305.15157`: symmetric doubly-stochastic
gossip matrices on connected graphs with spectral bounds `I ⪰ W ≻ -I`, the spectral mixing
parameter `λ = max(|λ₂|, |λₘ|) < 1`, the operator-norm bound `‖W^t - P‖_op ≤ λ^t`, and concrete
two-agent gossip witnesses.
-/

public section

noncomputable section

open Matrix SimpleGraph Finset PaperLib
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2305_15157

section GossipMatrix

/-- Definition 1: a symmetric gossip/mixing matrix `W` on `m`
clients with connected communication graph `G`, satisfying `W_{i,j} ∈ [0, 1]`, graph sparsity,
symmetry, `W 1 = 1`, `null(I - W) = span{1}`, and `I ⪰ W ≻ -I`. -/
def IsPaperGossipMatrix {m : ℕ} (G : SimpleGraph (Fin m))
    (W : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  G.Connected ∧
    (∀ i j : Fin m, 0 ≤ W i j ∧ W i j ≤ 1) ∧
    (∀ i j : Fin m, i ≠ j → ¬ G.Adj i j → W i j = 0) ∧
    (∀ i j : Fin m, (i = j ∨ G.Adj i j) → 0 < W i j) ∧
    Optimization.IsGossipMatrix W ∧
    (∀ x : Fin m → ℝ, (1 - W) *ᵥ x = 0 → ∀ i j : Fin m, x i = x j) ∧
    (1 - W).PosSemidef ∧
    (1 + W).PosDef

theorem isPaperGossipMatrix_def {m : ℕ} (G : SimpleGraph (Fin m))
    (W : Matrix (Fin m) (Fin m) ℝ) :
    IsPaperGossipMatrix G W =
      (G.Connected ∧
        (∀ i j : Fin m, 0 ≤ W i j ∧ W i j ≤ 1) ∧
        (∀ i j : Fin m, i ≠ j → ¬ G.Adj i j → W i j = 0) ∧
        (∀ i j : Fin m, (i = j ∨ G.Adj i j) → 0 < W i j) ∧
        Optimization.IsGossipMatrix W ∧
        (∀ x : Fin m → ℝ, (1 - W) *ᵥ x = 0 → ∀ i j : Fin m, x i = x j) ∧
        (1 - W).PosSemidef ∧
        (1 + W).PosDef) := by
  rfl

@[simp]
theorem isPaperGossipMatrix_iff {m : ℕ} {G : SimpleGraph (Fin m)}
    {W : Matrix (Fin m) (Fin m) ℝ} :
    IsPaperGossipMatrix G W ↔
      G.Connected ∧
        (∀ i j : Fin m, 0 ≤ W i j ∧ W i j ≤ 1) ∧
        (∀ i j : Fin m, i ≠ j → ¬ G.Adj i j → W i j = 0) ∧
        (∀ i j : Fin m, (i = j ∨ G.Adj i j) → 0 < W i j) ∧
        Optimization.IsGossipMatrix W ∧
        (∀ x : Fin m → ℝ, (1 - W) *ᵥ x = 0 → ∀ i j : Fin m, x i = x j) ∧
        (1 - W).PosSemidef ∧
        (1 + W).PosDef :=
  Iff.rfl

namespace IsPaperGossipMatrix

variable {m : ℕ} {G : SimpleGraph (Fin m)} {W : Matrix (Fin m) (Fin m) ℝ}

theorem connected (h : IsPaperGossipMatrix G W) : G.Connected := h.1
theorem entry_nonneg (h : IsPaperGossipMatrix G W) (i j : Fin m) : 0 ≤ W i j := (h.2.1 i j).1
theorem entry_le_one (h : IsPaperGossipMatrix G W) (i j : Fin m) : W i j ≤ 1 := (h.2.1 i j).2
theorem graph_zero (h : IsPaperGossipMatrix G W) {i j : Fin m} (hne : i ≠ j)
    (hnadj : ¬ G.Adj i j) : W i j = 0 := h.2.2.1 i j hne hnadj
theorem graph_pos (h : IsPaperGossipMatrix G W) {i j : Fin m}
    (hadj : i = j ∨ G.Adj i j) : 0 < W i j := h.2.2.2.1 i j hadj
theorem isGossipMatrix (h : IsPaperGossipMatrix G W) : Optimization.IsGossipMatrix W := h.2.2.2.2.1
theorem isSymm (h : IsPaperGossipMatrix G W) : W.IsSymm := h.isGossipMatrix.isSymm
theorem isHermitian (h : IsPaperGossipMatrix G W) : W.IsHermitian := h.isGossipMatrix.isHermitian
theorem row_sum (h : IsPaperGossipMatrix G W) (i : Fin m) : ∑ j : Fin m, W i j = 1 :=
  h.isGossipMatrix.row_sum i
theorem col_sum (h : IsPaperGossipMatrix G W) (j : Fin m) : ∑ i : Fin m, W i j = 1 :=
  h.isGossipMatrix.col_sum j
theorem ker_one_sub (h : IsPaperGossipMatrix G W) {x : Fin m → ℝ}
    (hx : (1 - W) *ᵥ x = 0) (i j : Fin m) : x i = x j := h.2.2.2.2.2.1 x hx i j
theorem one_sub_posSemidef (h : IsPaperGossipMatrix G W) : (1 - W).PosSemidef := h.2.2.2.2.2.2.1
theorem one_add_posDef (h : IsPaperGossipMatrix G W) : (1 + W).PosDef := h.2.2.2.2.2.2.2

theorem isBalancedConsensus (h : IsPaperGossipMatrix G W) : W.IsBalancedConsensus := by
  rw [Matrix.isBalancedConsensus_iff_sum]
  exact ⟨h.row_sum, h.col_sum⟩

end IsPaperGossipMatrix

/-- The spectral mixing radius `λ := max(|λ₂(W)|, |λₘ(W)|)` from Definition 1 (`0` when `m ≤ 1`
or `W` is not Hermitian). -/
def spectralMixingParam {m : ℕ} (W : Matrix (Fin m) (Fin m) ℝ) : ℝ :=
  by
    classical
    exact if hW : W.IsHermitian then
      if hm : 1 < m then
        let c := Fintype.card (Fin m)
        max |hW.eigenvalues₀ ⟨1, by simpa [c] using hm⟩|
            |hW.eigenvalues₀ ⟨m - 1, by simpa [c] using Nat.sub_lt (by omega) zero_lt_one⟩|
      else 0
    else 0

theorem spectralMixingParam_def {m : ℕ} (W : Matrix (Fin m) (Fin m) ℝ) :
    spectralMixingParam W = by
      classical
      exact if hW : W.IsHermitian then
        if hm : 1 < m then
          let c := Fintype.card (Fin m)
          max |hW.eigenvalues₀ ⟨1, by simpa [c] using hm⟩|
              |hW.eigenvalues₀ ⟨m - 1, by simpa [c] using Nat.sub_lt (by omega) zero_lt_one⟩|
        else 0
      else 0 := by
  rfl

theorem spectralMixingParam_eq_of_isHermitian {m : ℕ} {W : Matrix (Fin m) (Fin m) ℝ}
    (hW : W.IsHermitian) (hm : 1 < m) :
    spectralMixingParam W =
      max |hW.eigenvalues₀ ⟨1, by simpa using hm⟩|
          |hW.eigenvalues₀ ⟨m - 1, by simpa using Nat.sub_lt (by omega) zero_lt_one⟩| := by
  classical
  simp only [spectralMixingParam_def]
  split_ifs
  rfl

theorem spectralMixingParam_eq_zero_of_le_one {m : ℕ} (W : Matrix (Fin m) (Fin m) ℝ)
    (hm : m ≤ 1) : spectralMixingParam W = 0 := by
  classical
  simp only [spectralMixingParam_def]
  split_ifs with hW hlt
  · omega
  · rfl
  · rfl

theorem spectralMixingParam_nonneg {m : ℕ} (W : Matrix (Fin m) (Fin m) ℝ) :
    0 ≤ spectralMixingParam W := by
  classical
  simp only [spectralMixingParam_def]
  split_ifs
  · exact le_max_of_le_left (abs_nonneg _)
  · exact le_rfl
  · exact le_rfl

/-- The spectral gap `1 - λ` of the gossip matrix `W` (Definition 1). -/
def spectralGap {m : ℕ} (W : Matrix (Fin m) (Fin m) ℝ) : ℝ :=
  1 - spectralMixingParam W

theorem spectralGap_def {m : ℕ} (W : Matrix (Fin m) (Fin m) ℝ) :
    spectralGap W = 1 - spectralMixingParam W := by
  rfl

end GossipMatrix

section SpectralProperties

variable {m : ℕ} [NeZero m] {G : SimpleGraph (Fin m)} {W : Matrix (Fin m) (Fin m) ℝ}

omit [NeZero m] in
private lemma dotProduct_mulVec_le_one_of_one_sub_posSemidef (h : IsPaperGossipMatrix G W)
    (v : Fin m → ℝ) : v ⬝ᵥ (W *ᵥ v) ≤ v ⬝ᵥ v := by
  have hnn := h.one_sub_posSemidef.dotProduct_mulVec_nonneg v
  simp only [star_trivial, sub_mulVec, one_mulVec, dotProduct_sub] at hnn
  linarith

omit [NeZero m] in
private lemma neg_dotProduct_lt_dotProduct_mulVec_of_one_add_posDef (h : IsPaperGossipMatrix G W)
    {v : Fin m → ℝ} (hv : v ≠ 0) : -(v ⬝ᵥ v) < v ⬝ᵥ (W *ᵥ v) := by
  have hpos := h.one_add_posDef.dotProduct_mulVec_pos hv
  simp only [star_trivial, add_mulVec, one_mulVec, dotProduct_add] at hpos
  linarith

omit [NeZero m] in
theorem IsPaperGossipMatrix.eigenvalues_le_one (h : IsPaperGossipMatrix G W) (a : Fin m) :
    h.isHermitian.eigenvalues a ≤ 1 := by
  let v := ⇑(h.isHermitian.eigenvectorBasis a)
  have hv_norm : v ⬝ᵥ v = 1 := by
    have hnorm := h.isHermitian.eigenvectorBasis.orthonormal.1 a
    rw [PiLp.norm_eq_of_L2] at hnorm
    have hsq : ∑ i : Fin m, (v i) ^ 2 = 1 := by
      have h1 : Real.sqrt (∑ i : Fin m, ‖v i‖ ^ 2) = 1 := hnorm
      have h2 := congrArg (fun x : ℝ ↦ x ^ 2) h1
      rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), one_pow] at h2
      simpa [Real.norm_eq_abs, sq_abs] using h2
    simpa [dotProduct, sq] using hsq
  have heig : W *ᵥ v = h.isHermitian.eigenvalues a • v := h.isHermitian.mulVec_eigenvectorBasis a
  have hle := dotProduct_mulVec_le_one_of_one_sub_posSemidef h v
  rw [heig, dotProduct_smul, smul_eq_mul, hv_norm, mul_one] at hle
  exact hle

omit [NeZero m] in
theorem IsPaperGossipMatrix.neg_one_lt_eigenvalues (h : IsPaperGossipMatrix G W) (a : Fin m) :
    -1 < h.isHermitian.eigenvalues a := by
  let v := ⇑(h.isHermitian.eigenvectorBasis a)
  have hv_norm : v ⬝ᵥ v = 1 := by
    have hnorm := h.isHermitian.eigenvectorBasis.orthonormal.1 a
    rw [PiLp.norm_eq_of_L2] at hnorm
    have hsq : ∑ i : Fin m, (v i) ^ 2 = 1 := by
      have h1 : Real.sqrt (∑ i : Fin m, ‖v i‖ ^ 2) = 1 := hnorm
      have h2 := congrArg (fun x : ℝ ↦ x ^ 2) h1
      rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), one_pow] at h2
      simpa [Real.norm_eq_abs, sq_abs] using h2
    simpa [dotProduct, sq] using hsq
  have hv_ne : v ≠ 0 := by
    intro h0
    rw [h0, zero_dotProduct] at hv_norm
    norm_num at hv_norm
  have heig : W *ᵥ v = h.isHermitian.eigenvalues a • v := h.isHermitian.mulVec_eigenvectorBasis a
  have hlt := neg_dotProduct_lt_dotProduct_mulVec_of_one_add_posDef h hv_ne
  rw [heig, dotProduct_smul, smul_eq_mul, hv_norm, mul_one] at hlt
  exact hlt

omit [NeZero m] in
private lemma eigenvectorBasis_const_of_eigenvalue_eq_one
    (h : IsPaperGossipMatrix G W) {a : Fin m} (ha : h.isHermitian.eigenvalues a = 1) :
    ∀ i j : Fin m,
      h.isHermitian.eigenvectorBasis a i = h.isHermitian.eigenvectorBasis a j := by
  let v := ⇑(h.isHermitian.eigenvectorBasis a)
  have heig : W *ᵥ v = v := by
    rw [h.isHermitian.mulVec_eigenvectorBasis a, ha, one_smul]
  have hker : (1 - W) *ᵥ v = 0 := by
    rw [sub_mulVec, one_mulVec, heig, sub_self]
  exact h.ker_one_sub hker

omit [NeZero m] in
private lemma eigenvalues_eq_eigenvalues₀ (hW : W.IsHermitian) (a : Fin m) :
    hW.eigenvalues a =
      hW.eigenvalues₀ ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin m)))).symm a) :=
  rfl

omit [NeZero m] in
private lemma eigenvalues_equiv_eq_eigenvalues₀ (hW : W.IsHermitian)
    (k : Fin (Fintype.card (Fin m))) :
    hW.eigenvalues ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin m)))) k) =
      hW.eigenvalues₀ k := by
  rw [eigenvalues_eq_eigenvalues₀, Equiv.symm_apply_apply]

theorem IsPaperGossipMatrix.eigenvalue_lt_one_of_ne_zero_index (h : IsPaperGossipMatrix G W)
    {k : Fin (Fintype.card (Fin m))} (hk : k.val ≠ 0) :
    h.isHermitian.eigenvalues₀ k < 1 := by
  classical
  let e : Fin (Fintype.card (Fin m)) ≃ Fin m :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin m)))
  let k0 : Fin (Fintype.card (Fin m)) := ⟨0, by simpa using Nat.pos_of_ne_zero (NeZero.ne m)⟩
  have hle : h.isHermitian.eigenvalues₀ k ≤ h.isHermitian.eigenvalues₀ k0 :=
    h.isHermitian.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (Nat.zero_le k.val))
  have hk0_le_one : h.isHermitian.eigenvalues₀ k0 ≤ 1 := by
    rw [← eigenvalues_equiv_eq_eigenvalues₀ h.isHermitian k0]
    exact h.eigenvalues_le_one (e k0)
  have hk_le_one : h.isHermitian.eigenvalues₀ k ≤ 1 := hle.trans hk0_le_one
  refine lt_of_le_of_ne hk_le_one fun hEq ↦ ?_
  have hk0_eq_one : h.isHermitian.eigenvalues₀ k0 = 1 := by linarith
  have hk_eig : h.isHermitian.eigenvalues (e k) = 1 := by
    rw [eigenvalues_equiv_eq_eigenvalues₀ h.isHermitian k]
    exact hEq
  have hk0_eig : h.isHermitian.eigenvalues (e k0) = 1 := by
    rw [eigenvalues_equiv_eq_eigenvalues₀ h.isHermitian k0]
    exact hk0_eq_one
  have hconst_k := eigenvectorBasis_const_of_eigenvalue_eq_one h hk_eig
  have hconst_k0 := eigenvectorBasis_const_of_eigenvalue_eq_one h hk0_eig
  have hne_a : e k ≠ e k0 := e.injective.ne (fun hkk ↦ hk (congrArg Fin.val hkk))
  have horth : ⟪h.isHermitian.eigenvectorBasis (e k),
      h.isHermitian.eigenvectorBasis (e k0)⟫_ℝ = 0 :=
    h.isHermitian.eigenvectorBasis.orthonormal.2 hne_a
  let i0 : Fin m := ⟨0, Nat.pos_of_ne_zero (NeZero.ne m)⟩
  have horth_val :
      (m : ℝ) * (h.isHermitian.eigenvectorBasis (e k) i0 *
        h.isHermitian.eigenvectorBasis (e k0) i0) = 0 := by
    rw [PiLp.inner_apply] at horth
    have hsum :
        ∑ i : Fin m, ⟪h.isHermitian.eigenvectorBasis (e k) i,
          h.isHermitian.eigenvectorBasis (e k0) i⟫_ℝ =
          (m : ℝ) * (h.isHermitian.eigenvectorBasis (e k) i0 *
            h.isHermitian.eigenvectorBasis (e k0) i0) := by
      have hterm : ∀ i : Fin m,
          ⟪h.isHermitian.eigenvectorBasis (e k) i,
            h.isHermitian.eigenvectorBasis (e k0) i⟫_ℝ =
            h.isHermitian.eigenvectorBasis (e k) i0 *
              h.isHermitian.eigenvectorBasis (e k0) i0 := fun i ↦ by
        simp only [RCLike.inner_apply, conj_trivial]
        rw [hconst_k i i0, hconst_k0 i i0, mul_comm]
      rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    linarith
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have hprod0 :
      h.isHermitian.eigenvectorBasis (e k) i0 *
        h.isHermitian.eigenvectorBasis (e k0) i0 = 0 :=
    (mul_eq_zero.mp horth_val).resolve_left hm_ne
  rcases mul_eq_zero.mp hprod0 with hzk | hzk0
  · have hzero : h.isHermitian.eigenvectorBasis (e k) = 0 := by
      ext i
      simpa [hconst_k i i0] using hzk
    have hnorm1 := h.isHermitian.eigenvectorBasis.orthonormal.1 (e k)
    rw [hzero, norm_zero] at hnorm1
    norm_num at hnorm1
  · have hzero : h.isHermitian.eigenvectorBasis (e k0) = 0 := by
      ext i
      simpa [hconst_k0 i i0] using hzk0
    have hnorm1 := h.isHermitian.eigenvectorBasis.orthonormal.1 (e k0)
    rw [hzero, norm_zero] at hnorm1
    norm_num at hnorm1

theorem IsPaperGossipMatrix.spectralMixingParam_lt_one (h : IsPaperGossipMatrix G W) :
    spectralMixingParam W < 1 := by
  classical
  by_cases hm : 1 < m
  · rw [spectralMixingParam_eq_of_isHermitian h.isHermitian hm]
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin m)))
    let k1 : Fin (Fintype.card (Fin m)) := ⟨1, by simpa using hm⟩
    let km : Fin (Fintype.card (Fin m)) :=
      ⟨m - 1, by simpa using Nat.sub_lt (by omega) zero_lt_one⟩
    refine max_lt (abs_lt.mpr ⟨?_, ?_⟩) (abs_lt.mpr ⟨?_, ?_⟩)
    · rw [← eigenvalues_equiv_eq_eigenvalues₀ h.isHermitian k1]
      exact h.neg_one_lt_eigenvalues (e k1)
    · exact h.eigenvalue_lt_one_of_ne_zero_index (by simp)
    · rw [← eigenvalues_equiv_eq_eigenvalues₀ h.isHermitian km]
      exact h.neg_one_lt_eigenvalues (e km)
    · exact h.eigenvalue_lt_one_of_ne_zero_index (by simp; omega)
  · rw [spectralMixingParam_eq_zero_of_le_one W (Nat.le_of_not_lt hm)]
    norm_num

theorem IsPaperGossipMatrix.spectralGap_pos (h : IsPaperGossipMatrix G W) :
    0 < spectralGap W :=
  sub_pos.mpr h.spectralMixingParam_lt_one

omit [NeZero m] in
theorem IsPaperGossipMatrix.spectralGap_le_one (_h : IsPaperGossipMatrix G W) :
    spectralGap W ≤ 1 := by
  rw [spectralGap_def]
  linarith [spectralMixingParam_nonneg W]

theorem IsPaperGossipMatrix.eigenvalues₀_zero_eq_one (h : IsPaperGossipMatrix G W) :
    h.isHermitian.eigenvalues₀ ⟨0, by simpa using Nat.pos_of_ne_zero (NeZero.ne m)⟩ = 1 := by
  have hgap : Optimization.secondEigenvalue W < 1 := by
    by_cases hm : 1 < m
    · rw [Optimization.secondEigenvalue_eq_of_isHermitian h.isHermitian hm]
      exact h.eigenvalue_lt_one_of_ne_zero_index (by simp)
    · rw [Optimization.secondEigenvalue_eq_zero_of_le_one W (Nat.le_of_not_lt hm)]
      norm_num
  exact h.isGossipMatrix.eigenvalues₀_zero_eq_one hgap

theorem IsPaperGossipMatrix.abs_eigenvalue_le_spectralMixingParam (h : IsPaperGossipMatrix G W)
    {a : Fin m}
    (ha : a ≠ Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin m)))
      ⟨0, by simpa using Nat.pos_of_ne_zero (NeZero.ne m)⟩) :
    |h.isHermitian.eigenvalues a| ≤ spectralMixingParam W := by
  classical
  let e : Fin (Fintype.card (Fin m)) ≃ Fin m :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin m)))
  let k := e.symm a
  have hk_ne0 : k.val ≠ 0 := fun hk0 ↦ ha (by
    have hk_eq : k = ⟨0, by simpa using Nat.pos_of_ne_zero (NeZero.ne m)⟩ := Fin.ext hk0
    simpa [k] using congrArg e hk_eq)
  have hm : 1 < m := by
    have hk_lt : k.val < m := by simpa [Fintype.card_fin] using k.isLt
    omega
  rw [spectralMixingParam_eq_of_isHermitian h.isHermitian hm]
  have hk1 : (1 : ℕ) ≤ k.val := Nat.succ_le_of_lt (Nat.pos_of_ne_zero hk_ne0)
  have hkm : k.val ≤ m - 1 := by
    have hk_lt : k.val < m := by simpa [Fintype.card_fin] using k.isLt
    omega
  let k1 : Fin (Fintype.card (Fin m)) := ⟨1, by simpa using hm⟩
  let km : Fin (Fintype.card (Fin m)) :=
    ⟨m - 1, by simpa using Nat.sub_lt (by omega) zero_lt_one⟩
  have heva : h.isHermitian.eigenvalues a = h.isHermitian.eigenvalues₀ k :=
    eigenvalues_eq_eigenvalues₀ h.isHermitian a
  have hle1 : h.isHermitian.eigenvalues a ≤ h.isHermitian.eigenvalues₀ k1 := by
    rw [heva]
    exact h.isHermitian.eigenvalues₀_antitone (Fin.mk_le_mk.mpr hk1)
  have hlem : h.isHermitian.eigenvalues₀ km ≤ h.isHermitian.eigenvalues a := by
    rw [heva]
    exact h.isHermitian.eigenvalues₀_antitone (Fin.mk_le_mk.mpr hkm)
  rw [abs_le]
  constructor
  · have h1 : -max |h.isHermitian.eigenvalues₀ k1| |h.isHermitian.eigenvalues₀ km| ≤
        -|h.isHermitian.eigenvalues₀ km| := neg_le_neg (le_max_right _ _)
    have h2 : -|h.isHermitian.eigenvalues₀ km| ≤ h.isHermitian.eigenvalues₀ km :=
      neg_abs_le _
    linarith
  · have h1 : h.isHermitian.eigenvalues₀ k1 ≤ |h.isHermitian.eigenvalues₀ k1| := le_abs_self _
    have h2 : |h.isHermitian.eigenvalues₀ k1| ≤
        max |h.isHermitian.eigenvalues₀ k1| |h.isHermitian.eigenvalues₀ km| := le_max_left _ _
    linarith

omit [NeZero m] in
private lemma mulVec_pow_eigenvectorBasis {W : Matrix (Fin m) (Fin m) ℝ}
    (hW : W.IsHermitian) (a : Fin m) (t : ℕ) :
    W ^ t *ᵥ ⇑(hW.eigenvectorBasis a) = (hW.eigenvalues a ^ t) • ⇑(hW.eigenvectorBasis a) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ, ← mulVec_mulVec, hW.mulVec_eigenvectorBasis a, mulVec_smul, ih, smul_smul,
      pow_succ']

private lemma eigenvectorBasis_a0_const (h : IsPaperGossipMatrix G W) :
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin m)))
    let a0 := e ⟨0, by simpa using Nat.pos_of_ne_zero (NeZero.ne m)⟩
    ∀ i j : Fin m, h.isHermitian.eigenvectorBasis a0 i = h.isHermitian.eigenvectorBasis a0 j := by
  intro e a0
  have ha0 : h.isHermitian.eigenvalues a0 = 1 := by
    rw [show a0 = e ⟨0, by simpa using Nat.pos_of_ne_zero (NeZero.ne m)⟩ from rfl,
      eigenvalues_equiv_eq_eigenvalues₀ h.isHermitian]
    exact h.eigenvalues₀_zero_eq_one
  exact eigenvectorBasis_const_of_eigenvalue_eq_one h ha0

private lemma completeConsensus_mulVec_eigenvectorBasis_a0 (h : IsPaperGossipMatrix G W) :
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin m)))
    let a0 := e ⟨0, by simpa using Nat.pos_of_ne_zero (NeZero.ne m)⟩
    Matrix.completeConsensus (Fin m) *ᵥ ⇑(h.isHermitian.eigenvectorBasis a0) =
      ⇑(h.isHermitian.eigenvectorBasis a0) := by
  intro e a0
  have hconst := eigenvectorBasis_a0_const h
  let i0 : Fin m := ⟨0, Nat.pos_of_ne_zero (NeZero.ne m)⟩
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.completeConsensus_apply, Fintype.card_fin]
  have hsum_j :
      ∑ j : Fin m, (m : ℝ)⁻¹ * (h.isHermitian.eigenvectorBasis a0).ofLp j =
        ∑ _j : Fin m, (m : ℝ)⁻¹ * (h.isHermitian.eigenvectorBasis a0).ofLp i0 :=
    Finset.sum_congr rfl fun j _ ↦ by rw [hconst j i0]
  rw [hsum_j, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc]
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  rw [mul_inv_cancel₀ hm_ne, one_mul, hconst i i0]

private lemma completeConsensus_mulVec_eigenvectorBasis_ne (h : IsPaperGossipMatrix G W)
    {a : Fin m}
    (ha : a ≠ Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin m)))
      ⟨0, by simpa using Nat.pos_of_ne_zero (NeZero.ne m)⟩) :
    Matrix.completeConsensus (Fin m) *ᵥ ⇑(h.isHermitian.eigenvectorBasis a) = 0 := by
  have hlt : h.isHermitian.eigenvalues a < 1 := by
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin m)))
    let k := e.symm a
    have hk_ne0 : k.val ≠ 0 := fun hk0 ↦ ha (by
      have hk_eq : k = ⟨0, by simpa using Nat.pos_of_ne_zero (NeZero.ne m)⟩ := Fin.ext hk0
      simpa [k] using congrArg e hk_eq)
    rw [eigenvalues_eq_eigenvalues₀ h.isHermitian a]
    exact h.eigenvalue_lt_one_of_ne_zero_index hk_ne0
  have hsum := h.isGossipMatrix.sum_eigenvectorBasis_eq_zero hlt
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.completeConsensus_apply, Pi.zero_apply]
  rw [← Finset.mul_sum, hsum, mul_zero]

/-- **Lemma 1 (`\label{mi}`, Lian et al. 2017 Lemma 4)**: For any `t : ℕ`, the spectral
operator norm of `W^t - P` (where `P = (1/m) 1 1ᵀ` is `Matrix.completeConsensus (Fin m)`)
is at most `(spectralMixingParam W) ^ t`. -/
theorem IsPaperGossipMatrix.norm_toEuclideanCLM_pow_sub_completeConsensus_le
    (h : IsPaperGossipMatrix G W) (t : ℕ) :
    ‖Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)
      (W ^ t - Matrix.completeConsensus (Fin m))‖ ≤ spectralMixingParam W ^ t := by
  classical
  have hlam_nn : 0 ≤ spectralMixingParam W := spectralMixingParam_nonneg W
  refine ContinuousLinearMap.opNorm_le_bound _ (pow_nonneg hlam_nn t) fun u ↦ ?_
  set b := h.isHermitian.eigenvectorBasis
  let e : Fin (Fintype.card (Fin m)) ≃ Fin m :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin m)))
  let a0 : Fin m := e ⟨0, by simpa using Nat.pos_of_ne_zero (NeZero.ne m)⟩
  let P := Matrix.completeConsensus (Fin m)
  let A := W ^ t - P
  have hA_symm : Aᵀ = A := by
    have hWt : (W ^ t)ᵀ = W ^ t := by
      rw [Matrix.transpose_pow, h.isSymm.eq]
    rw [Matrix.transpose_sub, hWt, Matrix.transpose_completeConsensus]
  have hAu_eq : ∀ a : Fin m,
      A *ᵥ ⇑(b a) = (if a = a0 then (0 : ℝ) else h.isHermitian.eigenvalues a ^ t) • ⇑(b a) := by
    intro a
    rw [sub_mulVec, mulVec_pow_eigenvectorBasis h.isHermitian a t]
    by_cases ha : a = a0
    · subst ha
      have ha0_eig : h.isHermitian.eigenvalues a0 = 1 := by
        rw [show a0 = e ⟨0, by simpa using Nat.pos_of_ne_zero (NeZero.ne m)⟩ from rfl,
          eigenvalues_equiv_eq_eigenvalues₀ h.isHermitian]
        exact h.eigenvalues₀_zero_eq_one
      have hP0 : P *ᵥ ⇑(b a0) = ⇑(b a0) := completeConsensus_mulVec_eigenvectorBasis_a0 h
      simp only [↓reduceIte, zero_smul]
      dsimp only [b] at hP0 ⊢
      rw [hP0, ha0_eig, one_pow, one_smul, sub_self]
    · have hPa : P *ᵥ ⇑(b a) = 0 := completeConsensus_mulVec_eigenvectorBasis_ne h ha
      simp only [ha, ↓reduceIte]
      dsimp only [b] at hPa ⊢
      rw [hPa, sub_zero]
  have hinner_Au : ∀ a : Fin m,
      ⟪b a, Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) A u⟫_ℝ =
        (if a = a0 then (0 : ℝ) else h.isHermitian.eigenvalues a ^ t) * ⟪b a, u⟫_ℝ := by
    intro a
    have hdot1 : ⟪b a, Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) A u⟫_ℝ =
        (b a).ofLp ⬝ᵥ (A *ᵥ u.ofLp) := by
      rw [PiLp.inner_apply, Matrix.toEuclideanCLM_toLp]
      simp [dotProduct, RCLike.inner_apply, conj_trivial, mul_comm]
    have hdot2 : (b a).ofLp ⬝ᵥ (A *ᵥ u.ofLp) = (A *ᵥ (b a).ofLp) ⬝ᵥ u.ofLp := by
      rw [dotProduct_mulVec, ← vecMul_transpose, hA_symm]
    have hdot3 : ⟪b a, u⟫_ℝ = (b a).ofLp ⬝ᵥ u.ofLp := by
      rw [PiLp.inner_apply]
      simp [dotProduct, RCLike.inner_apply, conj_trivial, mul_comm]
    rw [hdot1, hdot2, hAu_eq a, smul_dotProduct, smul_eq_mul, hdot3]
  have hsq : ‖Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) A u‖ ^ 2 ≤
      (spectralMixingParam W ^ t * ‖u‖) ^ 2 := by
    rw [mul_pow, ← b.sum_sq_norm_inner_right (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) A u),
      ← b.sum_sq_norm_inner_right u, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ ↦ ?_
    rw [hinner_Au a]
    simp only [Real.norm_eq_abs, sq_abs]
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    by_cases ha : a = a0
    · simp [ha, sq_nonneg]
    · simp only [ha, ↓reduceIte, ← pow_mul]
      have hlam_le := h.abs_eigenvalue_le_spectralMixingParam ha
      have hpow_le : |h.isHermitian.eigenvalues a| ^ t ≤ spectralMixingParam W ^ t :=
        pow_le_pow_left₀ (abs_nonneg _) hlam_le t
      rw [← abs_pow] at hpow_le
      have hsq_le : (h.isHermitian.eigenvalues a ^ t) ^ 2 ≤ (spectralMixingParam W ^ t) ^ 2 := by
        rw [← sq_abs (h.isHermitian.eigenvalues a ^ t)]
        exact pow_le_pow_left₀ (abs_nonneg _) hpow_le 2
      simpa [pow_mul] using hsq_le
  exact le_of_sq_le_sq hsq (mul_nonneg (pow_nonneg hlam_nn t) (norm_nonneg u))

omit [NeZero m] in
/-- Bridging identity: `Optimization.gossipAction` coincides with `Matrix.kronIdMap`. -/
theorem gossipAction_eq_kronIdMap {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : Matrix (Fin m) (Fin m) ℝ) (u : PiLp 2 (fun _ : Fin m ↦ E)) :
    Optimization.gossipAction A u = Matrix.kronIdMap A u := by
  ext i
  simp [Optimization.gossipAction_apply, Matrix.kronIdMap_apply]

/-- Hilbert-space version of Lemma 1: for any Hilbert space `E`, `t : ℕ`, and
vector `u ∈ PiLp 2 (fun _ : Fin m ↦ E)`, `‖(W^t - P) u‖ ≤ λ^t * ‖u‖`. -/
theorem IsPaperGossipMatrix.norm_gossipAction_pow_sub_completeConsensus_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (h : IsPaperGossipMatrix G W) (t : ℕ) (u : PiLp 2 (fun _ : Fin m ↦ E)) :
    ‖Optimization.gossipAction (W ^ t - Matrix.completeConsensus (Fin m)) u‖ ≤
      spectralMixingParam W ^ t * ‖u‖ := by
  rw [gossipAction_eq_kronIdMap]
  have h1 := Matrix.norm_kronIdMap_le_l2OpNorm_mul_norm
    (W ^ t - Matrix.completeConsensus (Fin m)) u
  have h2 := h.norm_toEuclideanCLM_pow_sub_completeConsensus_le t
  exact h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg u))

end SpectralProperties

section Witnesses

/-- Standard 2-client averaging gossip matrix `W = (1/2) * 1 1ᵀ`. -/
def twoClientAvgGossip : Matrix (Fin 2) (Fin 2) ℝ :=
  Optimization.twoNodeGossip 0

theorem twoClientAvgGossip_def :
    twoClientAvgGossip = Optimization.twoNodeGossip 0 := by
  rfl

@[simp]
theorem twoClientAvgGossip_apply (i j : Fin 2) :
    twoClientAvgGossip i j = (1 / 2 : ℝ) := by
  rw [twoClientAvgGossip_def, Optimization.twoNodeGossip_apply]
  split_ifs <;> norm_num

private lemma twoNodeGossip_posSemidef_one_sub (lam2 : ℝ) (h1 : lam2 ≤ 1) :
    (1 - Optimization.twoNodeGossip lam2).PosSemidef := by
  have hsymm : (1 - Optimization.twoNodeGossip lam2).IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_sub, conjTranspose_one,
      Matrix.conjTranspose_eq_transpose_of_trivial,
      (Optimization.isGossipMatrix_twoNodeGossip lam2).isSymm.eq]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hsymm fun v ↦ ?_
  have hcalc : v ⬝ᵥ ((1 - Optimization.twoNodeGossip lam2) *ᵥ v) =
      ((1 - lam2) / 2) * (v 0 - v 1) ^ 2 := by
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Optimization.twoNodeGossip_apply]
    ring
  simp only [star_trivial, hcalc]
  exact mul_nonneg (div_nonneg (sub_nonneg.mpr h1) zero_le_two) (sq_nonneg _)

private lemma twoNodeGossip_posDef_one_add (lam2 : ℝ) (hgt : -1 < lam2) :
    (1 + Optimization.twoNodeGossip lam2).PosDef := by
  have hsymm : (1 + Optimization.twoNodeGossip lam2).IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_add, conjTranspose_one,
      Matrix.conjTranspose_eq_transpose_of_trivial,
      (Optimization.isGossipMatrix_twoNodeGossip lam2).isSymm.eq]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun v hv ↦ ?_
  have hcalc : v ⬝ᵥ ((1 + Optimization.twoNodeGossip lam2) *ᵥ v) =
      (v 0 + v 1) ^ 2 + ((1 + lam2) / 2) * (v 0 - v 1) ^ 2 := by
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Optimization.twoNodeGossip_apply]
    ring
  simp only [star_trivial, hcalc]
  have h1 : 0 < (1 + lam2) / 2 := div_pos (by linarith) two_pos
  by_cases hsum : v 0 + v 1 = 0
  · have hdiff : v 0 - v 1 ≠ 0 := by
      intro hd
      apply hv
      ext i
      fin_cases i <;> simp <;> linarith
    have hsq : 0 < (v 0 - v 1) ^ 2 := sq_pos_of_ne_zero hdiff
    nlinarith
  · have hsq1 : 0 < (v 0 + v 1) ^ 2 := sq_pos_of_ne_zero hsum
    have hsq2 : 0 ≤ ((1 + lam2) / 2) * (v 0 - v 1) ^ 2 := mul_nonneg h1.le (sq_nonneg _)
    linarith

theorem isPaperGossipMatrix_twoNodeGossip {lam2 : ℝ} (hgt : -1 < lam2) (hlt : lam2 < 1) :
    IsPaperGossipMatrix (⊤ : SimpleGraph (Fin 2)) (Optimization.twoNodeGossip lam2) := by
  refine ⟨SimpleGraph.connected_top, ?_, ?_, ?_,
    Optimization.isGossipMatrix_twoNodeGossip lam2, ?_,
    twoNodeGossip_posSemidef_one_sub lam2 hlt.le,
    twoNodeGossip_posDef_one_add lam2 hgt⟩
  · intro i j
    rw [Optimization.twoNodeGossip_apply]
    split_ifs <;> constructor <;> linarith
  · intro i j hne hnadj
    exact False.elim (hnadj hne)
  · intro i j _
    exact Optimization.twoNodeGossip_pos hgt hlt i j
  · intro x hx i j
    have h0 := congrFun hx 0
    simp only [Pi.zero_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue] at h0
    have h0' : (1 - Optimization.twoNodeGossip lam2) 0 0 * x 0 +
        (1 - Optimization.twoNodeGossip lam2) 0 1 * x 1 = 0 := h0
    simp only [Matrix.sub_apply, Matrix.one_apply_eq,
      Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      Optimization.twoNodeGossip_apply, ↓reduceIte,
      show ¬ ((0 : Fin 2) = 1) by decide] at h0'
    have hneq : (1 - lam2) / 2 ≠ 0 := div_ne_zero (sub_ne_zero.mpr hlt.ne') two_ne_zero
    have hfac : ((1 - lam2) / 2) * (x 0 - x 1) = 0 := by linarith
    have hx01 : x 0 = x 1 := sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hneq)
    fin_cases i <;> fin_cases j <;> simp [hx01]

theorem isPaperGossipMatrix_twoClientAvgGossip :
    IsPaperGossipMatrix (⊤ : SimpleGraph (Fin 2)) twoClientAvgGossip := by
  rw [twoClientAvgGossip_def]
  exact isPaperGossipMatrix_twoNodeGossip (lam2 := 0) (by norm_num) (by norm_num)

theorem spectralMixingParam_twoNodeGossip {lam2 : ℝ} (h0 : 0 ≤ lam2) (hlt : lam2 < 1) :
    spectralMixingParam (Optimization.twoNodeGossip lam2) = lam2 := by
  have hgm := isPaperGossipMatrix_twoNodeGossip (lam2 := lam2) (by linarith) hlt
  have h2 : (1 : ℕ) < 2 := by norm_num
  rw [spectralMixingParam_eq_of_isHermitian hgm.isHermitian h2]
  have heig1 : hgm.isHermitian.eigenvalues₀ ⟨1, by simp⟩ = lam2 := by
    rw [← Optimization.secondEigenvalue_eq_of_isHermitian hgm.isHermitian h2]
    exact Optimization.secondEigenvalue_twoNodeGossip hlt.le
  simp only [Nat.add_one_sub_one] at *
  rw [heig1, max_self, abs_of_nonneg h0]

theorem spectralMixingParam_twoClientAvgGossip :
    spectralMixingParam twoClientAvgGossip = 0 := by
  rw [twoClientAvgGossip_def]
  exact spectralMixingParam_twoNodeGossip le_rfl one_pos

end Witnesses

end Papers.arxiv_2305_15157
