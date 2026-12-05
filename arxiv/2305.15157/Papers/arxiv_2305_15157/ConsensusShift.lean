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

public import Papers.arxiv_2305_15157.LocalUDrift

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Repaired Lemmas 5–6 and Finite-Horizon Consensus-Shift Elimination

Formalizes the exact telescoping expansion of `u^t - P u^t` in terms of `W^(t-j) - P` and local
updates `z^j - u^j`, proves repaired consensus-shift bounds for DFedAlt
and DFedSalt, and establishes the summed horizon bounds eliminating both
consensus disagreement `∑ D_t` and expected local-point gradient norms `∑ G_{0,t}` under
`12 K_u L_u η_u ≤ 1 - λ`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Finset TauCeti.Probability Matrix
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2305_15157

section AlgebraicGossipExpansion

private lemma geom_sum_le_inv {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (t : ℕ) :
    ∑ k ∈ Finset.range t, r ^ k ≤ (1 - r)⁻¹ := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hid : (1 - r) * ∑ k ∈ Finset.range t, r ^ k = 1 - r ^ t := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      ring
  have hle : (1 - r) * ∑ k ∈ Finset.range t, r ^ k ≤ 1 := by
    rw [hid]
    linarith [pow_nonneg hr0 t]
  calc ∑ k ∈ Finset.range t, r ^ k
      = (1 - r)⁻¹ * ((1 - r) * ∑ k ∈ Finset.range t, r ^ k) := by
          rw [← mul_assoc, inv_mul_cancel₀ h1r.ne', one_mul]
    _ ≤ (1 - r)⁻¹ * 1 := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr h1r.le)
    _ = (1 - r)⁻¹ := mul_one _

private lemma pow_sub_completeConsensus_mul {m : ℕ} {W : Matrix (Fin m) (Fin m) ℝ}
    (hWb : W.IsBalancedConsensus) (k : ℕ) :
    (W - Matrix.completeConsensus (Fin m)) * (W ^ k - Matrix.completeConsensus (Fin m)) =
      W ^ (k + 1) - Matrix.completeConsensus (Fin m) := by
  let P := Matrix.completeConsensus (Fin m)
  have hWP : W * P = P := hWb.mul_completeConsensus
  have hPWk : P * W ^ k = P := (hWb.pow k).completeConsensus_mul
  have hPP : P * P = P := Matrix.IsBalancedConsensus.completeConsensus.mul_completeConsensus
  rw [sub_mul, mul_sub, mul_sub, hWP, hPWk, hPP, ← pow_succ']
  abel

private lemma uVec_sub_consensus_eq_sum {m : ℕ} [NeZero m] {U : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] {V : Fin m → Type*} [∀ i, Sub (V i)] [∀ i, SMul ℝ (V i)]
    {Ωs : Fin m → Type*} {Ω : Type*} {useSAM : Bool} {ρ ηu ηv : ℝ} {Ku Kv : ℕ}
    {G : SimpleGraph (Fin m)} {W : Matrix (Fin m) (Fin m) ℝ}
    (hW : IsPaperGossipMatrix G W)
    (stocGradU : (i : Fin m) → U → V i → Ωs i → U)
    (stocGradV : (i : Fin m) → U → V i → Ωs i → V i)
    (u0 : Fin m → U) (hconst : ∀ i j : Fin m, u0 i = u0 j) (v0 : (i : Fin m) → V i)
    (ξ : ∀ idx : ℕ × Bool × ℕ × Fin m, Ω → Ωs idx.2.2.2) (t : ℕ) (ω : Ω) :
    let P := Matrix.completeConsensus (Fin m)
    let uVec := fun s ↦ WithLp.toLp 2 fun i : Fin m ↦
      dfedU useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ s i ω
    let zVec := fun s ↦ WithLp.toLp 2 fun i : Fin m ↦
      dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ s Ku i ω
    uVec t - Matrix.kronIdMap P (uVec t) =
      ∑ j ∈ Finset.range t, Matrix.kronIdMap (W ^ (t - j) - P) (zVec j - uVec j) := by
  intro P uVec zVec
  have hWb : W.IsBalancedConsensus := hW.isBalancedConsensus
  induction t with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, sub_eq_zero]
    ext i
    change dfedU useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ 0 i ω =
      (Matrix.kronIdMap (Matrix.completeConsensus (Fin m)) (uVec 0)) i
    rw [Matrix.kronIdMap_completeConsensus_apply, Fintype.card_fin]
    have hsum : ∑ j : Fin m, uVec 0 j = (m : ℝ) • u0 i := by
      calc ∑ j : Fin m, uVec 0 j
          = ∑ _j : Fin m, u0 i := Finset.sum_congr rfl fun j _ ↦ by
              simp [uVec, dfedU_zero, hconst j i]
        _ = m • u0 i := by rw [Finset.sum_const, Finset.card_fin]
        _ = (m : ℝ) • u0 i := (Nat.cast_smul_eq_nsmul ℝ m (u0 i)).symm
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
    rw [hsum, smul_smul, inv_mul_cancel₀ hm_ne, one_smul, dfedU_zero]
  | succ t ih =>
    have hu_next : uVec (t + 1) = Matrix.kronIdMap W (zVec t) := by
      ext i
      simp [uVec, zVec, Matrix.kronIdMap_apply, dfedU_succ]
    have hPu : Matrix.kronIdMap P (uVec (t + 1)) = Matrix.kronIdMap P (zVec t) := by
      rw [hu_next]
      exact Matrix.kronIdMap_completeConsensus_eq_of_isBalancedConsensus hWb (zVec t)
    have hsplit : uVec (t + 1) - Matrix.kronIdMap P (uVec (t + 1)) =
        Matrix.kronIdMap (W - P) (uVec t) + Matrix.kronIdMap (W - P) (zVec t - uVec t) := by
      rw [hPu, hu_next, ← LinearMap.sub_apply, ← Matrix.kronIdMap_sub, ← map_add]
      congr 1
      abel
    have hWPu : Matrix.kronIdMap (W - P) (uVec t) =
        Matrix.kronIdMap (W - P) (uVec t - Matrix.kronIdMap P (uVec t)) := by
      dsimp only [P]
      conv_lhs => rw [Matrix.kronIdMap_sub, LinearMap.sub_apply]
      exact (Matrix.kronIdMap_sub_completeConsensus_eq hWb (uVec t)).symm
    have hterm1 : Matrix.kronIdMap (W - P) (uVec t) =
        ∑ j ∈ Finset.range t,
          Matrix.kronIdMap (W ^ (t + 1 - j) - P) (zVec j - uVec j) := by
      rw [hWPu, ih, map_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjt : j < t := Finset.mem_range.mp hj
      have hexp : t + 1 - j = (t - j) + 1 := by omega
      rw [← LinearMap.comp_apply, ← Matrix.kronIdMap_mul, pow_sub_completeConsensus_mul hWb,
        hexp]
    have hterm2 : Matrix.kronIdMap (W - P) (zVec t - uVec t) =
        Matrix.kronIdMap (W ^ (t + 1 - t) - P) (zVec t - uVec t) := by
      rw [show t + 1 - t = 1 by omega, pow_one]
    rw [hsplit, hterm1, hterm2, Finset.sum_range_succ]

private lemma norm_uVec_sub_consensus_sq_le {m : ℕ} [NeZero m] {U : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] {V : Fin m → Type*} [∀ i, Sub (V i)] [∀ i, SMul ℝ (V i)]
    {Ωs : Fin m → Type*} {Ω : Type*} {useSAM : Bool} {ρ ηu ηv : ℝ} {Ku Kv : ℕ}
    {G : SimpleGraph (Fin m)} {W : Matrix (Fin m) (Fin m) ℝ}
    (hW : IsPaperGossipMatrix G W)
    (stocGradU : (i : Fin m) → U → V i → Ωs i → U)
    (stocGradV : (i : Fin m) → U → V i → Ωs i → V i)
    (u0 : Fin m → U) (hconst : ∀ i j : Fin m, u0 i = u0 j) (v0 : (i : Fin m) → V i)
    (ξ : ∀ idx : ℕ × Bool × ℕ × Fin m, Ω → Ωs idx.2.2.2) (t : ℕ) (ω : Ω) :
    let lam := spectralMixingParam W
    ∑ i : Fin m, ‖dfedU useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω -
        dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t ω‖ ^ 2 ≤
      (lam / (1 - lam)) * ∑ j ∈ Finset.range t, lam ^ (t - j) * ∑ i : Fin m,
        ‖dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ j Ku i ω -
          dfedU useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ j i ω‖ ^ 2 := by
  intro lam
  let P := Matrix.completeConsensus (Fin m)
  let uVec := fun s ↦ WithLp.toLp 2 fun i : Fin m ↦
    dfedU useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ s i ω
  let zVec := fun s ↦ WithLp.toLp 2 fun i : Fin m ↦
    dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ s Ku i ω
  have hL : ∑ i : Fin m, ‖dfedU useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω -
      dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t ω‖ ^ 2 =
      ‖uVec t - Matrix.kronIdMap P (uVec t)‖ ^ 2 := by
    rw [PiLp.norm_eq_of_L2, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hpi : Matrix.kronIdMap P (uVec t) i =
        dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t ω := by
      change Matrix.kronIdMap (Matrix.completeConsensus (Fin m)) (uVec t) i = _
      rw [Matrix.kronIdMap_completeConsensus_apply]
      simp [uVec, dfedUBar_def]
    change ‖uVec t i - dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t ω‖ ^ 2 =
      ‖(uVec t - Matrix.kronIdMap P (uVec t)) i‖ ^ 2
    rw [PiLp.sub_apply, hpi]
  have hR_norm : ∀ j, ‖zVec j - uVec j‖ ^ 2 = ∑ i : Fin m,
      ‖dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ j Ku i ω -
        dfedU useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ j i ω‖ ^ 2 := fun j ↦ by
    rw [PiLp.norm_eq_of_L2, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    rfl
  rw [hL]
  simp_rw [← hR_norm]
  have hlam0 : 0 ≤ lam := spectralMixingParam_nonneg W
  have hlam1 : lam < 1 := hW.spectralMixingParam_lt_one
  have hexp := uVec_sub_consensus_eq_sum (useSAM := useSAM) (ρ := ρ) (ηu := ηu) (ηv := ηv)
    (Ku := Ku) (Kv := Kv) hW stocGradU stocGradV u0 hconst v0 ξ t ω
  dsimp only at hexp
  have htri : ‖uVec t - Matrix.kronIdMap P (uVec t)‖ ≤
      ∑ j ∈ Finset.range t, lam ^ (t - j) * ‖zVec j - uVec j‖ := by
    rw [hexp]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    have h1 := Matrix.norm_kronIdMap_le_l2OpNorm_mul_norm (W ^ (t - j) - P) (zVec j - uVec j)
    have h2 := hW.norm_toEuclideanCLM_pow_sub_completeConsensus_le (t - j)
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
  have hsq : ‖uVec t - Matrix.kronIdMap P (uVec t)‖ ^ 2 ≤
      (∑ j ∈ Finset.range t, lam ^ (t - j) * ‖zVec j - uVec j‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hcs : (∑ j ∈ Finset.range t, lam ^ (t - j) * ‖zVec j - uVec j‖) ^ 2 ≤
      (∑ j ∈ Finset.range t, lam ^ (t - j)) *
        (∑ j ∈ Finset.range t, lam ^ (t - j) * ‖zVec j - uVec j‖ ^ 2) := by
    have hrew1 : ∑ j ∈ Finset.range t, lam ^ (t - j) * ‖zVec j - uVec j‖ =
        ∑ j ∈ Finset.range t,
          Real.sqrt (lam ^ (t - j)) * (Real.sqrt (lam ^ (t - j)) * ‖zVec j - uVec j‖) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← mul_assoc, Real.mul_self_sqrt (pow_nonneg hlam0 _)]
    have hcs0 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range t)
      (fun j ↦ Real.sqrt (lam ^ (t - j))) (fun j ↦ Real.sqrt (lam ^ (t - j)) * ‖zVec j - uVec j‖)
    have hrew2 : ∑ j ∈ Finset.range t, (Real.sqrt (lam ^ (t - j))) ^ 2 =
        ∑ j ∈ Finset.range t, lam ^ (t - j) :=
      Finset.sum_congr rfl fun j _ ↦ Real.sq_sqrt (pow_nonneg hlam0 _)
    have hrew3 : ∑ j ∈ Finset.range t, (Real.sqrt (lam ^ (t - j)) * ‖zVec j - uVec j‖) ^ 2 =
        ∑ j ∈ Finset.range t, lam ^ (t - j) * ‖zVec j - uVec j‖ ^ 2 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_pow, Real.sq_sqrt (pow_nonneg hlam0 _)]
    rw [hrew1]
    rwa [hrew2, hrew3] at hcs0
  have hgeom : ∑ j ∈ Finset.range t, lam ^ (t - j) ≤ lam / (1 - lam) := by
    have hfac : ∑ j ∈ Finset.range t, lam ^ (t - j) =
        lam * ∑ j ∈ Finset.range t, lam ^ (t - 1 - j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjt : j < t := Finset.mem_range.mp hj
      have hexp' : t - j = (t - 1 - j) + 1 := by omega
      rw [hexp', pow_succ']
    have href : ∑ j ∈ Finset.range t, lam ^ (t - 1 - j) = ∑ k ∈ Finset.range t, lam ^ k :=
      Finset.sum_range_reflect (fun k ↦ lam ^ k) t
    rw [hfac, href, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (geom_sum_le_inv hlam0 hlam1 t) hlam0
  have hrhs_nn : 0 ≤ ∑ j ∈ Finset.range t, lam ^ (t - j) * ‖zVec j - uVec j‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg (pow_nonneg hlam0 _) (sq_nonneg _)
  exact (hsq.trans hcs).trans (mul_le_mul_of_nonneg_right hgeom hrhs_nn)

end AlgebraicGossipExpansion

section RepairedLemmas5And6

variable {m : ℕ} {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [MeasurableSpace U] [BorelSpace U]
  {V : Fin m → Type*} [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
  [∀ i, CompleteSpace (V i)] [∀ i, MeasurableSpace (V i)] [∀ i, BorelSpace (V i)]
  {Ωs : Fin m → Type*} [∀ i, MeasurableSpace (Ωs i)] {Ω : Type*} [MeasurableSpace Ω]

private lemma avg_dfedU_sub_dfedUBar_sq_le_sum_local [NeZero m]
    {useSAM : Bool} {ρ ηu ηv : ℝ} {Ku Kv : ℕ}
    {G : SimpleGraph (Fin m)} {W : Matrix (Fin m) (Fin m) ℝ} {Lu Lv Luv Lvu σu σv : ℝ}
    {F : (i : Fin m) → U → V i → ℝ}
    {gradU : (i : Fin m) → U → V i → U} {gradV : (i : Fin m) → U → V i → V i}
    {stocGradU : (i : Fin m) → U → V i → Ωs i → U}
    {stocGradV : (i : Fin m) → U → V i → Ωs i → V i}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : (i : Fin m) → Measure (Ωs i)} [∀ i, IsProbabilityMeasure (μ i)]
    (hW : IsPaperGossipMatrix G W)
    (hSmooth : IsPartialSmooth Lu Lv Luv Lvu F gradU gradV)
    (hVar : IsBoundedStocGradVar σu σv gradU gradV stocGradU stocGradV μ)
    (hPer : useSAM = true → IsPerSampleUSmooth Lu stocGradU)
    (hGU_sm : ∀ i,
      StronglyMeasurable (fun p : (U × V i) × Ωs i ↦ stocGradU i p.1.1 p.1.2 p.2))
    (hGV_sm : ∀ i,
      StronglyMeasurable (fun p : (U × V i) × Ωs i ↦ stocGradV i p.1.1 p.1.2 p.2))
    (u0 : Fin m → U) (hconst : ∀ i j : Fin m, u0 i = u0 j) (v0 : (i : Fin m) → V i)
    {ξ : ∀ idx : ℕ × Bool × ℕ × Fin m, Ω → Ωs idx.2.2.2}
    (hξ_meas : ∀ idx, Measurable (ξ idx)) (hξ_map : ∀ idx, P.map (ξ idx) = μ idx.2.2.2)
    (hξ_indep : iIndepFun ξ P) (t : ℕ) :
    (m : ℝ)⁻¹ * ∑ i : Fin m,
        ∫ ω, ‖dfedU useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω -
          dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t ω‖ ^ 2 ∂P ≤
      (spectralMixingParam W / (1 - spectralMixingParam W)) *
        ∑ j ∈ Finset.range t, spectralMixingParam W ^ (t - j) * ((m : ℝ)⁻¹ * ∑ i : Fin m,
          ∫ ω, ‖dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ j Ku i ω -
            dfedU useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ j i ω‖ ^ 2 ∂P) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  let lam := spectralMixingParam W
  have hint_l : ∀ i : Fin m, Integrable (fun ω ↦
      ‖dfedU useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω -
        dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t ω‖ ^ 2) P := fun i ↦ by
    have hu := dfedU_memLp (useSAM := useSAM) (ρ := ρ) (ηu := ηu) (ηv := ηv)
      (Ku := Ku) (Kv := Kv) (W := W) hSmooth hVar hPer hGU_sm hGV_sm u0 v0 hξ_meas hξ_map
      hξ_indep t i
    have hub := dfedUBar_memLp (useSAM := useSAM) (ρ := ρ) (ηu := ηu) (ηv := ηv)
      (Ku := Ku) (Kv := Kv) (W := W) hSmooth hVar hPer hGU_sm hGV_sm u0 v0 hξ_meas hξ_map
      hξ_indep t
    exact (hu.sub hub).integrable_norm_pow (by norm_num)
  have hint_r_i : ∀ j (i : Fin m), Integrable (fun ω ↦
      ‖dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ j Ku i ω -
        dfedU useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ j i ω‖ ^ 2) P := fun j i ↦ by
    have hzl := dfedULocal_memLp (useSAM := useSAM) (ρ := ρ) (ηu := ηu) (ηv := ηv)
      (Ku := Ku) (Kv := Kv) (W := W) hSmooth hVar hPer hGU_sm hGV_sm u0 v0 hξ_meas hξ_map
      hξ_indep j Ku i
    have hu := dfedU_memLp (useSAM := useSAM) (ρ := ρ) (ηu := ηu) (ηv := ηv)
      (Ku := Ku) (Kv := Kv) (W := W) hSmooth hVar hPer hGU_sm hGV_sm u0 v0 hξ_meas hξ_map
      hξ_indep j i
    exact (hzl.sub hu).integrable_norm_pow (by norm_num)
  have hint_r_j : ∀ j, Integrable (fun ω ↦ lam ^ (t - j) * ∑ i : Fin m,
      ‖dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ j Ku i ω -
        dfedU useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ j i ω‖ ^ 2) P := fun j ↦
    (integrable_finsetSum Finset.univ fun i _ ↦ hint_r_i j i).const_mul _
  have hint_L : Integrable (fun ω ↦ ∑ i : Fin m,
      ‖dfedU useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω -
        dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t ω‖ ^ 2) P :=
    integrable_finsetSum Finset.univ fun i _ ↦ hint_l i
  have hint_R : Integrable (fun ω ↦ (lam / (1 - lam)) * ∑ j ∈ Finset.range t, lam ^ (t - j) *
      ∑ i : Fin m, ‖dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ j Ku i ω -
        dfedU useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ j i ω‖ ^ 2) P :=
    (integrable_finsetSum (Finset.range t) fun j _ ↦ hint_r_j j).const_mul _
  have hm_i := integral_mono hint_L hint_R (fun ω ↦ norm_uVec_sub_consensus_sq_le hW stocGradU
    stocGradV u0 hconst v0 ξ t ω)
  rw [integral_finsetSum Finset.univ fun i _ ↦ hint_l i, integral_const_mul,
    integral_finsetSum (Finset.range t) fun j _ ↦ hint_r_j j] at hm_i
  have hrew_r : ∑ j ∈ Finset.range t, ∫ ω, lam ^ (t - j) * ∑ i : Fin m,
      ‖dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ j Ku i ω -
        dfedU useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ j i ω‖ ^ 2 ∂P =
      ∑ j ∈ Finset.range t, lam ^ (t - j) * ∑ i : Fin m, ∫ ω,
        ‖dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ j Ku i ω -
          dfedU useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ j i ω‖ ^ 2 ∂P := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hint_r_i j i]
  rw [hrew_r] at hm_i
  have hmul := mul_le_mul_of_nonneg_left hm_i (inv_nonneg.mpr hm_pos.le)
  have hrhs_eq : (m : ℝ)⁻¹ * ((lam / (1 - lam)) * ∑ j ∈ Finset.range t, lam ^ (t - j) *
      ∑ i : Fin m, ∫ ω,
        ‖dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ j Ku i ω -
          dfedU useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ j i ω‖ ^ 2 ∂P) =
      (lam / (1 - lam)) * ∑ j ∈ Finset.range t, lam ^ (t - j) * ((m : ℝ)⁻¹ * ∑ i : Fin m,
        ∫ ω, ‖dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ j Ku i ω -
          dfedU useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ j i ω‖ ^ 2 ∂P) := by
    rw [mul_left_comm (m : ℝ)⁻¹ (lam / (1 - lam)), Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  exact hmul.trans_eq hrhs_eq

/-- **Repaired Lemma 5**: Consensus disagreement bound for DFedAlt
(`useSAM = false`) under consensus initialization `u0 i = u0 j` and `4 K_u L_u η_u ≤ 1`. Notice
the discounted history sum over rounds `j < t` (repairing `G_0(t)` in `09_appendix.tex:286`)
and the sharper `λ / (1 - λ) ≤ (1 - λ)⁻¹` mixing factor. -/
theorem avg_dfedU_sub_dfedUBar_sq_le_alt [NeZero m] {ρ ηu ηv : ℝ} {Ku Kv : ℕ}
    {G : SimpleGraph (Fin m)} {W : Matrix (Fin m) (Fin m) ℝ} {Lu Lv Luv Lvu σu σv δ : ℝ}
    {F : (i : Fin m) → U → V i → ℝ}
    {gradU : (i : Fin m) → U → V i → U} {gradV : (i : Fin m) → U → V i → V i}
    {stocGradU : (i : Fin m) → U → V i → Ωs i → U}
    {stocGradV : (i : Fin m) → U → V i → Ωs i → V i}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : (i : Fin m) → Measure (Ωs i)} [∀ i, IsProbabilityMeasure (μ i)]
    (hW : IsPaperGossipMatrix G W)
    (hSmooth : IsPartialSmooth Lu Lv Luv Lvu F gradU gradV)
    (hVar : IsBoundedStocGradVar σu σv gradU gradV stocGradU stocGradV μ)
    (hDiv : IsPartialGradDiversity δ gradU)
    (hGU_sm : ∀ i,
      StronglyMeasurable (fun p : (U × V i) × Ωs i ↦ stocGradU i p.1.1 p.1.2 p.2))
    (hGV_sm : ∀ i,
      StronglyMeasurable (fun p : (U × V i) × Ωs i ↦ stocGradV i p.1.1 p.1.2 p.2))
    (u0 : Fin m → U) (hconst : ∀ i j : Fin m, u0 i = u0 j) (v0 : (i : Fin m) → V i)
    {ξ : ∀ idx : ℕ × Bool × ℕ × Fin m, Ω → Ωs idx.2.2.2}
    (hξ_meas : ∀ idx, Measurable (ξ idx)) (hξ_map : ∀ idx, P.map (ξ idx) = μ idx.2.2.2)
    (hξ_indep : iIndepFun ξ P)
    (hKu : 1 ≤ Ku) (hηu : 0 ≤ ηu) (hstep : 4 * (Ku : ℝ) * Lu * ηu ≤ 1) (t : ℕ) :
    (m : ℝ)⁻¹ * ∑ i : Fin m,
        ∫ ω, ‖dfedU false ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω -
          dfedUBar false ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t ω‖ ^ 2 ∂P ≤
      (18 * ηu ^ 2 * (Ku : ℝ) ^ 2 * (spectralMixingParam W / (1 - spectralMixingParam W))) *
        ∑ j ∈ Finset.range t, spectralMixingParam W ^ (t - j) * (σu ^ 2 + δ ^ 2 +
          (m : ℝ)⁻¹ * ∑ i : Fin m,
            ∫ ω, ‖avgGradU gradU (dfedU false ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ j i ω)
              (fun k ↦ dfedV false ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (j + 1) k ω)‖ ^ 2
              ∂P) := by
  have hPer : (false : Bool) = true → IsPerSampleUSmooth Lu stocGradU := fun h ↦ by contradiction
  have h1 := avg_dfedU_sub_dfedUBar_sq_le_sum_local (useSAM := false) (ρ := ρ) (ηu := ηu)
    (ηv := ηv) (Ku := Ku) (Kv := Kv) hW hSmooth hVar hPer hGU_sm hGV_sm u0 hconst v0
    hξ_meas hξ_map hξ_indep t
  have hlam0 : 0 ≤ spectralMixingParam W := spectralMixingParam_nonneg W
  have h1lam : 0 < 1 - spectralMixingParam W := sub_pos.mpr hW.spectralMixingParam_lt_one
  have hfac_nn : 0 ≤ spectralMixingParam W / (1 - spectralMixingParam W) :=
    div_nonneg hlam0 h1lam.le
  have h2 : ∑ j ∈ Finset.range t, spectralMixingParam W ^ (t - j) * ((m : ℝ)⁻¹ * ∑ i : Fin m,
      ∫ ω, ‖dfedULocal false ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ j Ku i ω -
        dfedU false ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ j i ω‖ ^ 2 ∂P) ≤
      ∑ j ∈ Finset.range t, spectralMixingParam W ^ (t - j) *
        (18 * ηu ^ 2 * (Ku : ℝ) ^ 2 * (σu ^ 2 + δ ^ 2 + (m : ℝ)⁻¹ * ∑ i : Fin m,
          ∫ ω, ‖avgGradU gradU (dfedU false ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ j i ω)
            (fun k ↦ dfedV false ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (j + 1) k ω)‖ ^ 2
            ∂P)) := by
    refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (pow_nonneg hlam0 _)
    exact avg_dfedULocal_sub_dfedU_sq_le_alt hSmooth hVar hDiv hGU_sm hGV_sm u0 v0
      hξ_meas hξ_map hξ_indep hKu hηu hstep j le_rfl
  have hpull : (spectralMixingParam W / (1 - spectralMixingParam W)) *
      ∑ j ∈ Finset.range t, spectralMixingParam W ^ (t - j) *
        (18 * ηu ^ 2 * (Ku : ℝ) ^ 2 * (σu ^ 2 + δ ^ 2 + (m : ℝ)⁻¹ * ∑ i : Fin m,
          ∫ ω, ‖avgGradU gradU (dfedU false ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ j i ω)
            (fun k ↦ dfedV false ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (j + 1) k ω)‖ ^ 2
            ∂P)) =
      (18 * ηu ^ 2 * (Ku : ℝ) ^ 2 * (spectralMixingParam W / (1 - spectralMixingParam W))) *
        ∑ j ∈ Finset.range t, spectralMixingParam W ^ (t - j) * (σu ^ 2 + δ ^ 2 +
          (m : ℝ)⁻¹ * ∑ i : Fin m,
            ∫ ω, ‖avgGradU gradU (dfedU false ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ j i ω)
              (fun k ↦ dfedV false ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (j + 1) k ω)‖ ^ 2
              ∂P) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  exact h1.trans ((mul_le_mul_of_nonneg_left h2 hfac_nn).trans_eq hpull)

/-- **Repaired Lemma 6**: Consensus disagreement bound for DFedSalt
(`useSAM = true`) under consensus initialization `u0 i = u0 j`, `IsPerSampleUSmooth`, and
`6 K_u L_u η_u ≤ 1`. Repairs the missing `K_u` factor in `L_u^2 ρ^2`, missing consensus
initialization, missing stepsize cap, and `G_0(t)` indexing (`09_appendix.tex:323`). -/
theorem avg_dfedU_sub_dfedUBar_sq_le_salt [NeZero m] {ρ ηu ηv : ℝ} {Ku Kv : ℕ}
    {G : SimpleGraph (Fin m)} {W : Matrix (Fin m) (Fin m) ℝ} {Lu Lv Luv Lvu σu σv δ : ℝ}
    {F : (i : Fin m) → U → V i → ℝ}
    {gradU : (i : Fin m) → U → V i → U} {gradV : (i : Fin m) → U → V i → V i}
    {stocGradU : (i : Fin m) → U → V i → Ωs i → U}
    {stocGradV : (i : Fin m) → U → V i → Ωs i → V i}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : (i : Fin m) → Measure (Ωs i)} [∀ i, IsProbabilityMeasure (μ i)]
    (hW : IsPaperGossipMatrix G W)
    (hSmooth : IsPartialSmooth Lu Lv Luv Lvu F gradU gradV)
    (hVar : IsBoundedStocGradVar σu σv gradU gradV stocGradU stocGradV μ)
    (hDiv : IsPartialGradDiversity δ gradU)
    (hPer : IsPerSampleUSmooth Lu stocGradU)
    (hGU_sm : ∀ i,
      StronglyMeasurable (fun p : (U × V i) × Ωs i ↦ stocGradU i p.1.1 p.1.2 p.2))
    (hGV_sm : ∀ i,
      StronglyMeasurable (fun p : (U × V i) × Ωs i ↦ stocGradV i p.1.1 p.1.2 p.2))
    (u0 : Fin m → U) (hconst : ∀ i j : Fin m, u0 i = u0 j) (v0 : (i : Fin m) → V i)
    {ξ : ∀ idx : ℕ × Bool × ℕ × Fin m, Ω → Ωs idx.2.2.2}
    (hξ_meas : ∀ idx, Measurable (ξ idx)) (hξ_map : ∀ idx, P.map (ξ idx) = μ idx.2.2.2)
    (hξ_indep : iIndepFun ξ P)
    (hKu : 1 ≤ Ku) (hρ : 0 ≤ ρ) (hηu : 0 ≤ ηu) (hstep : 6 * (Ku : ℝ) * Lu * ηu ≤ 1)
    (t : ℕ) :
    (m : ℝ)⁻¹ * ∑ i : Fin m,
        ∫ ω, ‖dfedU true ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω -
          dfedUBar true ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t ω‖ ^ 2 ∂P ≤
      (18 * ηu ^ 2 * (Ku : ℝ) ^ 2 * (spectralMixingParam W / (1 - spectralMixingParam W))) *
        ∑ j ∈ Finset.range t, spectralMixingParam W ^ (t - j) *
          (Lu ^ 2 * ρ ^ 2 + σu ^ 2 + δ ^ 2 + (m : ℝ)⁻¹ * ∑ i : Fin m,
            ∫ ω, ‖avgGradU gradU (dfedU true ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ j i ω)
              (fun k ↦ dfedV true ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (j + 1) k ω)‖ ^ 2
              ∂P) := by
  have h1 := avg_dfedU_sub_dfedUBar_sq_le_sum_local (useSAM := true) (ρ := ρ) (ηu := ηu)
    (ηv := ηv) (Ku := Ku) (Kv := Kv) hW hSmooth hVar (fun _ ↦ hPer) hGU_sm hGV_sm u0 hconst v0
    hξ_meas hξ_map hξ_indep t
  have hlam0 : 0 ≤ spectralMixingParam W := spectralMixingParam_nonneg W
  have h1lam : 0 < 1 - spectralMixingParam W := sub_pos.mpr hW.spectralMixingParam_lt_one
  have hfac_nn : 0 ≤ spectralMixingParam W / (1 - spectralMixingParam W) :=
    div_nonneg hlam0 h1lam.le
  have h2 : ∑ j ∈ Finset.range t, spectralMixingParam W ^ (t - j) * ((m : ℝ)⁻¹ * ∑ i : Fin m,
      ∫ ω, ‖dfedULocal true ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ j Ku i ω -
        dfedU true ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ j i ω‖ ^ 2 ∂P) ≤
      ∑ j ∈ Finset.range t, spectralMixingParam W ^ (t - j) *
        (18 * ηu ^ 2 * (Ku : ℝ) ^ 2 * (Lu ^ 2 * ρ ^ 2 + σu ^ 2 + δ ^ 2 +
          (m : ℝ)⁻¹ * ∑ i : Fin m,
            ∫ ω, ‖avgGradU gradU (dfedU true ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ j i ω)
              (fun k ↦ dfedV true ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (j + 1) k ω)‖ ^ 2
              ∂P)) := by
    refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (pow_nonneg hlam0 _)
    exact avg_dfedULocal_sub_dfedU_sq_le_salt hSmooth hVar hDiv hPer hGU_sm hGV_sm u0 v0
      hξ_meas hξ_map hξ_indep hKu hρ hηu hstep j le_rfl
  have hpull : (spectralMixingParam W / (1 - spectralMixingParam W)) *
      ∑ j ∈ Finset.range t, spectralMixingParam W ^ (t - j) *
        (18 * ηu ^ 2 * (Ku : ℝ) ^ 2 * (Lu ^ 2 * ρ ^ 2 + σu ^ 2 + δ ^ 2 +
          (m : ℝ)⁻¹ * ∑ i : Fin m,
            ∫ ω, ‖avgGradU gradU (dfedU true ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ j i ω)
              (fun k ↦ dfedV true ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (j + 1) k ω)‖ ^ 2
              ∂P)) =
      (18 * ηu ^ 2 * (Ku : ℝ) ^ 2 * (spectralMixingParam W / (1 - spectralMixingParam W))) *
        ∑ j ∈ Finset.range t, spectralMixingParam W ^ (t - j) *
          (Lu ^ 2 * ρ ^ 2 + σu ^ 2 + δ ^ 2 + (m : ℝ)⁻¹ * ∑ i : Fin m,
            ∫ ω, ‖avgGradU gradU (dfedU true ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ j i ω)
              (fun k ↦ dfedV true ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (j + 1) k ω)‖ ^ 2
              ∂P) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  exact h1.trans ((mul_le_mul_of_nonneg_left h2 hfac_nn).trans_eq hpull)

/-- Unified round-`t` consensus disagreement bound for both `DFedAlt` and `DFedSalt`. -/
theorem avg_dfedU_sub_dfedUBar_sq_le [NeZero m] {useSAM : Bool} {ρ ηu ηv : ℝ} {Ku Kv : ℕ}
    {G : SimpleGraph (Fin m)} {W : Matrix (Fin m) (Fin m) ℝ} {Lu Lv Luv Lvu σu σv δ : ℝ}
    {F : (i : Fin m) → U → V i → ℝ}
    {gradU : (i : Fin m) → U → V i → U} {gradV : (i : Fin m) → U → V i → V i}
    {stocGradU : (i : Fin m) → U → V i → Ωs i → U}
    {stocGradV : (i : Fin m) → U → V i → Ωs i → V i}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : (i : Fin m) → Measure (Ωs i)} [∀ i, IsProbabilityMeasure (μ i)]
    (hW : IsPaperGossipMatrix G W)
    (hSmooth : IsPartialSmooth Lu Lv Luv Lvu F gradU gradV)
    (hVar : IsBoundedStocGradVar σu σv gradU gradV stocGradU stocGradV μ)
    (hDiv : IsPartialGradDiversity δ gradU)
    (hPer : useSAM = true → IsPerSampleUSmooth Lu stocGradU)
    (hGU_sm : ∀ i,
      StronglyMeasurable (fun p : (U × V i) × Ωs i ↦ stocGradU i p.1.1 p.1.2 p.2))
    (hGV_sm : ∀ i,
      StronglyMeasurable (fun p : (U × V i) × Ωs i ↦ stocGradV i p.1.1 p.1.2 p.2))
    (u0 : Fin m → U) (hconst : ∀ i j : Fin m, u0 i = u0 j) (v0 : (i : Fin m) → V i)
    {ξ : ∀ idx : ℕ × Bool × ℕ × Fin m, Ω → Ωs idx.2.2.2}
    (hξ_meas : ∀ idx, Measurable (ξ idx)) (hξ_map : ∀ idx, P.map (ξ idx) = μ idx.2.2.2)
    (hξ_indep : iIndepFun ξ P)
    (hKu : 1 ≤ Ku) (hρ : useSAM = true → 0 ≤ ρ) (hηu : 0 ≤ ηu)
    (hstep : 6 * (Ku : ℝ) * Lu * ηu ≤ 1) (t : ℕ) :
    (m : ℝ)⁻¹ * ∑ i : Fin m,
        ∫ ω, ‖dfedU useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω -
          dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t ω‖ ^ 2 ∂P ≤
      (18 * ηu ^ 2 * (Ku : ℝ) ^ 2 * (spectralMixingParam W / (1 - spectralMixingParam W))) *
        ∑ j ∈ Finset.range t, spectralMixingParam W ^ (t - j) *
          ((if useSAM then Lu ^ 2 * ρ ^ 2 else 0) + σu ^ 2 + δ ^ 2 + (m : ℝ)⁻¹ * ∑ i : Fin m,
            ∫ ω, ‖avgGradU gradU (dfedU useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ j i ω)
              (fun k ↦ dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (j + 1) k ω)‖ ^ 2
              ∂P) := by
  cases useSAM
  · have h4 : 4 * (Ku : ℝ) * Lu * ηu ≤ 1 := by
      have : 0 ≤ (Ku : ℝ) * Lu * ηu := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hSmooth.nonneg_Lu)
        hηu
      linarith only [hstep, this]
    simpa using avg_dfedU_sub_dfedUBar_sq_le_alt hW hSmooth hVar hDiv hGU_sm hGV_sm u0 hconst v0
      hξ_meas hξ_map hξ_indep hKu hηu h4 t
  · simpa using avg_dfedU_sub_dfedUBar_sq_le_salt hW hSmooth hVar hDiv (hPer rfl) hGU_sm hGV_sm
      u0 hconst v0 hξ_meas hξ_map hξ_indep hKu (hρ rfl) hηu hstep t

end RepairedLemmas5And6

section SummedConsensusElimination

variable {m : ℕ} {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [MeasurableSpace U] [BorelSpace U]
  {V : Fin m → Type*} [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
  [∀ i, CompleteSpace (V i)] [∀ i, MeasurableSpace (V i)] [∀ i, BorelSpace (V i)]
  {Ωs : Fin m → Type*} [∀ i, MeasurableSpace (Ωs i)] {Ω : Type*} [MeasurableSpace Ω]

private lemma sum_range_sum_range_pow_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    {f : ℕ → ℝ} (hf : ∀ j, 0 ≤ f j) (T : ℕ) :
    ∑ t ∈ Finset.range T, ∑ j ∈ Finset.range t, r ^ (t - j) * f j ≤
      (r / (1 - r)) * ∑ j ∈ Finset.range T, f j := by
  have hsplit : ∑ t ∈ Finset.range T, ∑ j ∈ Finset.range t, r ^ (t - j) * f j =
      ∑ t ∈ Finset.range T, ∑ j ∈ Finset.range T, if j < t then r ^ (t - j) * f j else 0 := by
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have htT : t < T := Finset.mem_range.mp ht
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hsplit, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  have hjT : j < T := Finset.mem_range.mp hj
  have hcol : ∑ t ∈ Finset.range T, (if j < t then r ^ (t - j) * f j else 0) =
      (∑ t ∈ Finset.Ico (j + 1) T, r ^ (t - j)) * f j := by
    rw [Finset.sum_mul, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext t
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  have hIco : ∑ t ∈ Finset.Ico (j + 1) T, r ^ (t - j) ≤ r / (1 - r) := by
    rw [Finset.sum_Ico_eq_sum_range]
    have hpow : ∑ k ∈ Finset.range (T - (j + 1)), r ^ (j + 1 + k - j) =
        r * ∑ k ∈ Finset.range (T - (j + 1)), r ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hexp : j + 1 + k - j = k + 1 := by omega
      rw [hexp, pow_succ']
    rw [hpow, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (geom_sum_le_inv hr0 hr1 _) hr0
  rw [hcol]
  exact mul_le_mul_of_nonneg_right hIco (hf j)

private lemma avg_gradU_at_client_sq_le [NeZero m]
    {useSAM : Bool} {ρ ηu ηv : ℝ} {Ku Kv : ℕ}
    {W : Matrix (Fin m) (Fin m) ℝ} {Lu Lv Luv Lvu σu σv : ℝ}
    {F : (i : Fin m) → U → V i → ℝ}
    {gradU : (i : Fin m) → U → V i → U} {gradV : (i : Fin m) → U → V i → V i}
    {stocGradU : (i : Fin m) → U → V i → Ωs i → U}
    {stocGradV : (i : Fin m) → U → V i → Ωs i → V i}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : (i : Fin m) → Measure (Ωs i)} [∀ i, IsProbabilityMeasure (μ i)]
    (hSmooth : IsPartialSmooth Lu Lv Luv Lvu F gradU gradV)
    (hVar : IsBoundedStocGradVar σu σv gradU gradV stocGradU stocGradV μ)
    (hPer : useSAM = true → IsPerSampleUSmooth Lu stocGradU)
    (hGU_sm : ∀ i,
      StronglyMeasurable (fun p : (U × V i) × Ωs i ↦ stocGradU i p.1.1 p.1.2 p.2))
    (hGV_sm : ∀ i,
      StronglyMeasurable (fun p : (U × V i) × Ωs i ↦ stocGradV i p.1.1 p.1.2 p.2))
    (u0 : Fin m → U) (v0 : (i : Fin m) → V i)
    {ξ : ∀ idx : ℕ × Bool × ℕ × Fin m, Ω → Ωs idx.2.2.2}
    (hξ_meas : ∀ idx, Measurable (ξ idx)) (hξ_map : ∀ idx, P.map (ξ idx) = μ idx.2.2.2)
    (hξ_indep : iIndepFun ξ P) (j : ℕ) :
    (m : ℝ)⁻¹ * ∑ i : Fin m,
        ∫ ω, ‖avgGradU gradU (dfedU useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ j i ω)
          (fun k ↦ dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (j + 1) k ω)‖ ^ 2
          ∂P ≤
      2 * Lu ^ 2 * ((m : ℝ)⁻¹ * ∑ i : Fin m,
        ∫ ω, ‖dfedU useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ j i ω -
          dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ j ω‖ ^ 2 ∂P) +
        2 * ∫ ω, ‖avgGradU gradU (dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ j ω)
          (fun k ↦ dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (j + 1) k ω)‖ ^ 2
          ∂P := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hub_L2 := dfedUBar_memLp (useSAM := useSAM) (ρ := ρ) (ηu := ηu) (ηv := ηv)
    (Ku := Ku) (Kv := Kv) (W := W) hSmooth hVar hPer hGU_sm hGV_sm u0 v0 hξ_meas hξ_map
    hξ_indep j
  have hv_L2 := fun k ↦ dfedV_memLp (useSAM := useSAM) (ρ := ρ) (ηu := ηu) (ηv := ηv)
    (Ku := Ku) (Kv := Kv) (W := W) hSmooth hVar hPer hGU_sm hGV_sm u0 v0 hξ_meas hξ_map
    hξ_indep (j + 1) k
  have hgBar_int : Integrable (fun ω ↦
      ‖avgGradU gradU (dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ j ω)
        (fun k ↦ dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (j + 1) k ω)‖ ^ 2)
      P :=
    (hSmooth.memLp_avgGradU hub_L2 hv_L2).integrable_norm_pow (by norm_num)
  have hclient : ∀ i : Fin m,
      ∫ ω, ‖avgGradU gradU (dfedU useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ j i ω)
        (fun k ↦ dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (j + 1) k ω)‖ ^ 2 ∂P ≤
      2 * Lu ^ 2 * ∫ ω, ‖dfedU useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ j i ω -
        dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ j ω‖ ^ 2 ∂P +
      2 * ∫ ω, ‖avgGradU gradU (dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ j ω)
        (fun k ↦ dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (j + 1) k ω)‖ ^ 2
        ∂P := fun i ↦ by
    have hu_L2 := dfedU_memLp (useSAM := useSAM) (ρ := ρ) (ηu := ηu) (ηv := ηv)
      (Ku := Ku) (Kv := Kv) (W := W) hSmooth hVar hPer hGU_sm hGV_sm u0 v0 hξ_meas hξ_map
      hξ_indep j i
    have hg_int : Integrable (fun ω ↦
        ‖avgGradU gradU (dfedU useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ j i ω)
          (fun k ↦ dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (j + 1) k ω)‖ ^ 2)
        P :=
      (hSmooth.memLp_avgGradU hu_L2 hv_L2).integrable_norm_pow (by norm_num)
    have hd_int : Integrable (fun ω ↦
        ‖dfedU useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ j i ω -
          dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ j ω‖ ^ 2) P :=
      (hu_L2.sub hub_L2).integrable_norm_pow (by norm_num)
    have hr_int : Integrable (fun ω ↦
        2 * Lu ^ 2 * ‖dfedU useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ j i ω -
          dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ j ω‖ ^ 2 +
        2 * ‖avgGradU gradU (dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ j ω)
          (fun k ↦ dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (j + 1) k ω)‖ ^ 2)
        P :=
      (hd_int.const_mul _).add (hgBar_int.const_mul _)
    have hpw : ∀ ω : Ω,
        ‖avgGradU gradU (dfedU useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ j i ω)
          (fun k ↦ dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (j + 1) k ω)‖ ^ 2 ≤
        2 * Lu ^ 2 * ‖dfedU useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ j i ω -
          dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ j ω‖ ^ 2 +
        2 * ‖avgGradU gradU (dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ j ω)
          (fun k ↦ dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (j + 1) k ω)‖ ^ 2 :=
      fun ω ↦ by
      let g_i := avgGradU gradU (dfedU useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ j i ω)
        (fun k ↦ dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (j + 1) k ω)
      let g_b := avgGradU gradU (dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ j ω)
        (fun k ↦ dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (j + 1) k ω)
      have hde : g_i = (g_i - g_b) + g_b := by abel
      have h2 := norm_add_sq_le_two (g_i - g_b) g_b
      rw [← hde] at h2
      have hlip : ‖g_i - g_b‖ ≤
          Lu * ‖dfedU useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ j i ω -
            dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ j ω‖ :=
        (hSmooth.hasLipschitzGrad_avgObj _).lipschitz _ _
      have hsq : ‖g_i - g_b‖ ^ 2 ≤
          (Lu * ‖dfedU useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ j i ω -
            dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ j ω‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hlip 2
      nlinarith only [h2, hsq]
    have hm_i := integral_mono hg_int hr_int hpw
    rw [integral_add (hd_int.const_mul _) (hgBar_int.const_mul _),
      integral_const_mul, integral_const_mul] at hm_i
    exact hm_i
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hclient i
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_fin,
    nsmul_eq_mul] at hsum
  have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hm_pos.le)
  have heq : (m : ℝ)⁻¹ * (2 * Lu ^ 2 * ∑ i : Fin m,
      ∫ ω, ‖dfedU useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ j i ω -
        dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ j ω‖ ^ 2 ∂P +
      (m : ℝ) * (2 * ∫ ω, ‖avgGradU gradU
        (dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ j ω)
        (fun k ↦ dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (j + 1) k ω)‖ ^ 2
        ∂P)) =
      2 * Lu ^ 2 * ((m : ℝ)⁻¹ * ∑ i : Fin m,
        ∫ ω, ‖dfedU useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ j i ω -
          dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ j ω‖ ^ 2 ∂P) +
        2 * ∫ ω, ‖avgGradU gradU (dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ j ω)
          (fun k ↦ dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (j + 1) k ω)‖ ^ 2
          ∂P := by
    field_simp [hm_pos.ne']
  exact hmul.trans_eq heq

/-- Combined finite-horizon consensus-shift and client-gradient bounds over `t ∈ Finset.range T`,
under `48 * K_u * L_u * η_u ≤ 1 - λ` (requiring only `12 * K_u * L_u * η_u ≤ 1 - λ` here). -/
theorem sum_consensus_shift_and_grad_sq_le [NeZero m]
    {useSAM : Bool} {ρ ηu ηv : ℝ} {Ku Kv : ℕ}
    {G : SimpleGraph (Fin m)} {W : Matrix (Fin m) (Fin m) ℝ} {Lu Lv Luv Lvu σu σv δ : ℝ}
    {F : (i : Fin m) → U → V i → ℝ}
    {gradU : (i : Fin m) → U → V i → U} {gradV : (i : Fin m) → U → V i → V i}
    {stocGradU : (i : Fin m) → U → V i → Ωs i → U}
    {stocGradV : (i : Fin m) → U → V i → Ωs i → V i}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : (i : Fin m) → Measure (Ωs i)} [∀ i, IsProbabilityMeasure (μ i)]
    (hW : IsPaperGossipMatrix G W)
    (hSmooth : IsPartialSmooth Lu Lv Luv Lvu F gradU gradV)
    (hVar : IsBoundedStocGradVar σu σv gradU gradV stocGradU stocGradV μ)
    (hDiv : IsPartialGradDiversity δ gradU)
    (hPer : useSAM = true → IsPerSampleUSmooth Lu stocGradU)
    (hGU_sm : ∀ i,
      StronglyMeasurable (fun p : (U × V i) × Ωs i ↦ stocGradU i p.1.1 p.1.2 p.2))
    (hGV_sm : ∀ i,
      StronglyMeasurable (fun p : (U × V i) × Ωs i ↦ stocGradV i p.1.1 p.1.2 p.2))
    (u0 : Fin m → U) (hconst : ∀ i j : Fin m, u0 i = u0 j) (v0 : (i : Fin m) → V i)
    {ξ : ∀ idx : ℕ × Bool × ℕ × Fin m, Ω → Ωs idx.2.2.2}
    (hξ_meas : ∀ idx, Measurable (ξ idx)) (hξ_map : ∀ idx, P.map (ξ idx) = μ idx.2.2.2)
    (hξ_indep : iIndepFun ξ P)
    (hKu : 1 ≤ Ku) (hρ : useSAM = true → 0 ≤ ρ) (hηu : 0 ≤ ηu)
    (hstep : 12 * (Ku : ℝ) * Lu * ηu ≤ 1 - spectralMixingParam W) (T : ℕ) :
    let lam := spectralMixingParam W
    let C_bias := (if useSAM then Lu ^ 2 * ρ ^ 2 else 0) + σu ^ 2 + δ ^ 2
    let D : ℕ → ℝ := fun t ↦ (m : ℝ)⁻¹ * ∑ i : Fin m,
      ∫ ω, ‖dfedU useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω -
        dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t ω‖ ^ 2 ∂P
    let G0 : ℕ → ℝ := fun t ↦ (m : ℝ)⁻¹ * ∑ i : Fin m,
      ∫ ω, ‖avgGradU gradU (dfedU useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω)
        (fun k ↦ dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) k ω)‖ ^ 2 ∂P
    let ΔuBar : ℕ → ℝ := fun t ↦
      ∫ ω, ‖avgGradU gradU (dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t ω)
        (fun k ↦ dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) k ω)‖ ^ 2 ∂P
    (∑ t ∈ Finset.range T, D t ≤
      (36 * ηu ^ 2 * (Ku : ℝ) ^ 2 / (1 - lam) ^ 2) *
        ((T : ℝ) * C_bias + 2 * ∑ t ∈ Finset.range T, ΔuBar t)) ∧
    (∑ t ∈ Finset.range T, G0 t ≤
      (T : ℝ) * C_bias + 3 * ∑ t ∈ Finset.range T, ΔuBar t) := by
  intro lam C_bias D G0 ΔuBar
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hlam0 : 0 ≤ lam := spectralMixingParam_nonneg W
  have h1lam : 0 < 1 - lam := sub_pos.mpr hW.spectralMixingParam_lt_one
  have h6 : 6 * (Ku : ℝ) * Lu * ηu ≤ 1 := by
    have hnn : 0 ≤ 6 * (Ku : ℝ) * Lu * ηu := by positivity [hSmooth.nonneg_Lu]
    linarith only [hstep, hlam0, hnn]
  have hC_nn : 0 ≤ C_bias := by
    dsimp only [C_bias]
    split_ifs <;> positivity
  have hD_nn : ∀ t, 0 ≤ D t := fun t ↦ mul_nonneg (inv_nonneg.mpr hm_pos.le)
    (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
  have hG0_nn : ∀ t, 0 ≤ G0 t := fun t ↦ mul_nonneg (inv_nonneg.mpr hm_pos.le)
    (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
  let α : ℝ := 18 * ηu ^ 2 * (Ku : ℝ) ^ 2 / (1 - lam) ^ 2
  have hα_nn : 0 ≤ α := by positivity
  have hD_sum_raw : ∑ t ∈ Finset.range T, D t ≤
      α * ((T : ℝ) * C_bias + ∑ j ∈ Finset.range T, G0 j) := by
    have hpt : ∀ t ∈ Finset.range T, D t ≤
        (18 * ηu ^ 2 * (Ku : ℝ) ^ 2 * (lam / (1 - lam))) *
          ∑ j ∈ Finset.range t, lam ^ (t - j) * (C_bias + G0 j) := fun t _ ↦ by
      simpa [D, G0, C_bias, add_assoc] using avg_dfedU_sub_dfedUBar_sq_le hW hSmooth hVar hDiv
        hPer hGU_sm hGV_sm u0 hconst v0 hξ_meas hξ_map hξ_indep hKu hρ hηu h6 t
    have hsum1 := Finset.sum_le_sum hpt
    conv_rhs at hsum1 => rw [← Finset.mul_sum]
    have hswap := sum_range_sum_range_pow_le hlam0 hW.spectralMixingParam_lt_one
      (f := fun j ↦ C_bias + G0 j) (fun j ↦ add_nonneg hC_nn (hG0_nn j)) T
    have hsum2 : (18 * ηu ^ 2 * (Ku : ℝ) ^ 2 * (lam / (1 - lam))) *
        ∑ t ∈ Finset.range T, ∑ j ∈ Finset.range t, lam ^ (t - j) * (C_bias + G0 j) ≤
        (18 * ηu ^ 2 * (Ku : ℝ) ^ 2 * (lam / (1 - lam))) *
          ((lam / (1 - lam)) * ∑ j ∈ Finset.range T, (C_bias + G0 j)) :=
      mul_le_mul_of_nonneg_left hswap (by positivity)
    have hlam_sq : lam ^ 2 ≤ 1 := by
      have hlam_le1 : lam ≤ 1 := hW.spectralMixingParam_lt_one.le
      nlinarith only [hlam0, hlam_le1]
    have hcoeff : 18 * ηu ^ 2 * (Ku : ℝ) ^ 2 * (lam / (1 - lam)) * (lam / (1 - lam)) ≤ α := by
      have heq : 18 * ηu ^ 2 * (Ku : ℝ) ^ 2 * (lam / (1 - lam)) * (lam / (1 - lam)) =
          α * lam ^ 2 := by
        dsimp only [α]
        field_simp [h1lam.ne']
      rw [heq]
      exact mul_le_of_le_one_right hα_nn hlam_sq
    have hrhs_nn : 0 ≤ ∑ j ∈ Finset.range T, (C_bias + G0 j) :=
      Finset.sum_nonneg fun j _ ↦ add_nonneg hC_nn (hG0_nn j)
    have hsum_eq : ∑ j ∈ Finset.range T, (C_bias + G0 j) =
        (T : ℝ) * C_bias + ∑ j ∈ Finset.range T, G0 j := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hstep3 := mul_le_mul_of_nonneg_right hcoeff hrhs_nn
    have h3 : (18 * ηu ^ 2 * (Ku : ℝ) ^ 2 * (lam / (1 - lam))) *
        ((lam / (1 - lam)) * ∑ j ∈ Finset.range T, (C_bias + G0 j)) ≤
        α * ((T : ℝ) * C_bias + ∑ j ∈ Finset.range T, G0 j) := by
      rw [← mul_assoc, ← hsum_eq]
      exact hstep3
    exact hsum1.trans (hsum2.trans h3)
  have hG0_sum : ∑ t ∈ Finset.range T, G0 t ≤
      2 * Lu ^ 2 * ∑ t ∈ Finset.range T, D t + 2 * ∑ t ∈ Finset.range T, ΔuBar t := by
    have hpt : ∀ j ∈ Finset.range T, G0 j ≤ 2 * Lu ^ 2 * D j + 2 * ΔuBar j := fun j _ ↦
      avg_gradU_at_client_sq_le hSmooth hVar hPer hGU_sm hGV_sm u0 v0 hξ_meas hξ_map hξ_indep j
    have hsum := Finset.sum_le_sum hpt
    simpa only [Finset.sum_add_distrib, ← Finset.mul_sum] using hsum
  have hα_Lu : 2 * α * Lu ^ 2 ≤ 1 / 4 := by
    have hnn : 0 ≤ 12 * (Ku : ℝ) * Lu * ηu := by positivity [hSmooth.nonneg_Lu]
    have hsq : (12 * (Ku : ℝ) * Lu * ηu) ^ 2 ≤ (1 - lam) ^ 2 := by
      nlinarith only [hnn, hstep, h1lam]
    have hdiv : ((12 * (Ku : ℝ) * Lu * ηu) ^ 2) / (1 - lam) ^ 2 ≤ 1 := by
      rwa [div_le_one (sq_pos_of_pos h1lam)]
    have heq : 2 * α * Lu ^ 2 =
        (1 / 4 : ℝ) * (((12 * (Ku : ℝ) * Lu * ηu) ^ 2) / (1 - lam) ^ 2) := by
      dsimp only [α]
      field_simp [h1lam.ne']
      ring
    linarith only [heq, hdiv]
  have hD_comb : ∑ t ∈ Finset.range T, D t ≤
      α * ((T : ℝ) * C_bias + 2 * ∑ t ∈ Finset.range T, ΔuBar t) +
        (2 * α * Lu ^ 2) * ∑ t ∈ Finset.range T, D t := by
    have hmul := mul_le_mul_of_nonneg_left
      (add_le_add (le_refl ((T : ℝ) * C_bias)) hG0_sum) hα_nn
    linarith only [hD_sum_raw, hmul]
  have hD_sum_nn : 0 ≤ ∑ t ∈ Finset.range T, D t := Finset.sum_nonneg fun t _ ↦ hD_nn t
  have hhalf_D : (2 * α * Lu ^ 2) * ∑ t ∈ Finset.range T, D t ≤
      (1 / 2 : ℝ) * ∑ t ∈ Finset.range T, D t :=
    mul_le_mul_of_nonneg_right (by linarith only [hα_Lu]) hD_sum_nn
  have hD_final : ∑ t ∈ Finset.range T, D t ≤
      (36 * ηu ^ 2 * (Ku : ℝ) ^ 2 / (1 - lam) ^ 2) *
        ((T : ℝ) * C_bias + 2 * ∑ t ∈ Finset.range T, ΔuBar t) := by
    have hD_half : ∑ t ∈ Finset.range T, D t ≤
        2 * (α * ((T : ℝ) * C_bias + 2 * ∑ t ∈ Finset.range T, ΔuBar t)) := by
      linarith only [hD_comb, hhalf_D]
    have h2α : 2 * α = 36 * ηu ^ 2 * (Ku : ℝ) ^ 2 / (1 - lam) ^ 2 := by
      dsimp only [α]
      ring
    exact hD_half.trans_eq (by rw [← mul_assoc, h2α])
  have hG0_final : ∑ t ∈ Finset.range T, G0 t ≤
      (T : ℝ) * C_bias + 3 * ∑ t ∈ Finset.range T, ΔuBar t := by
    have hmul : 2 * Lu ^ 2 * ∑ t ∈ Finset.range T, D t ≤
        (2 * Lu ^ 2 * (2 * α)) * ((T : ℝ) * C_bias + 2 * ∑ t ∈ Finset.range T, ΔuBar t) := by
      have h2α : 2 * α = 36 * ηu ^ 2 * (Ku : ℝ) ^ 2 / (1 - lam) ^ 2 := by
        dsimp only [α]
        ring
      rw [← h2α] at hD_final
      exact (mul_le_mul_of_nonneg_left hD_final (by positivity : 0 ≤ 2 * Lu ^ 2)).trans_eq
        (by ring)
    have hcoeff_le : 2 * Lu ^ 2 * (2 * α) ≤ 1 / 2 := by linarith only [hα_Lu]
    have hterm_nn : 0 ≤ (T : ℝ) * C_bias + 2 * ∑ t ∈ Finset.range T, ΔuBar t :=
      add_nonneg (mul_nonneg (Nat.cast_nonneg _) hC_nn)
        (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _))
    have hle1 : (2 * Lu ^ 2 * (2 * α)) * ((T : ℝ) * C_bias + 2 * ∑ t ∈ Finset.range T, ΔuBar t) ≤
        (1 / 2 : ℝ) * ((T : ℝ) * C_bias) + ∑ t ∈ Finset.range T, ΔuBar t := by
      calc (2 * Lu ^ 2 * (2 * α)) * ((T : ℝ) * C_bias + 2 * ∑ t ∈ Finset.range T, ΔuBar t)
          ≤ (1 / 2 : ℝ) * ((T : ℝ) * C_bias + 2 * ∑ t ∈ Finset.range T, ΔuBar t) :=
            mul_le_mul_of_nonneg_right hcoeff_le hterm_nn
        _ = (1 / 2 : ℝ) * ((T : ℝ) * C_bias) + ∑ t ∈ Finset.range T, ΔuBar t := by ring
    have hT_nn : 0 ≤ (T : ℝ) * C_bias := mul_nonneg (Nat.cast_nonneg _) hC_nn
    linarith only [hG0_sum, hmul, hle1, hT_nn]
  exact ⟨hD_final, hG0_final⟩

end SummedConsensusElimination

end Papers.arxiv_2305_15157
