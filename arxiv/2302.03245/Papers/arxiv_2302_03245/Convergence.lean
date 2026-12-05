module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qi Zhang, Rongxia Tang, Zhengan Yao, Jun
   Liang, "Two Parallel PageRank Algorithms via Improving Forward Push", arXiv:2302.03245 (v1),
   https://arxiv.org/abs/2302.03245. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_03245.Defs
public import PaperLib.LinearAlgebra.Matrix.PerronSensitivity
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Synchronous Forward Push Convergence Rate, Relative Error, and Work Analysis

Convergence rate, relative error, work (§3.3.1–§3.3.3), and synchronous dangling-mass (§3.4)
analysis for `arXiv:2302.03245v1` (`syncResidual`, `syncReserved`, `danglingActiveSet`,
`nonDanglingActiveSet`, `thresholdedSyncStep`, `sum_converged_le_card_mul`,
`activeNonDanglingRatio`, `iterWork`, `workRatio`, `totalWork`, `savedDanglingPushesIter`,
`savedDanglingPushesTotal`, and five errata counterexamples), under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2302_03245

open Finset Filter
open scoped Matrix Topology

private lemma tendsto_sum_finset {ι α : Type*} (s : Finset ι) {f : ι → α → ℝ} {g : ι → ℝ} {l :
    Filter α} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) : Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (𝓝 (∑
    i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert j t hjt ih =>
    simp_rw [Finset.sum_insert hjt]; exact (hf j (Finset.mem_insert_self j t)).add (ih fun i hi ↦
      hf i (Finset.mem_insert_of_mem hi))
/-! ### 1. Synchronous `(1 - c)`-reserved iteration model and finite-round DAG termination -/
section SynchronousIteration
theorem peeledSources_card_eq_univ_of_isAcyclic {V : Type*} [Fintype V] {D : Digraph V} (hD :
    D.IsAcyclic) : peeledSources D (Fintype.card V) = Set.univ := by
  ext v; simp only [Set.mem_univ, iff_true]
  obtain ⟨σ, hσ⟩ := Digraph.isAcyclic_iff_exists_equiv_fin.mp hD
  have hstep : ∀ n : ℕ, ∀ w : V, (σ w).val = n → w ∈ peeledSources D (n + 1) := fun n ↦ by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      rintro w rfl; rw [mem_peeledSources_succ_iff]; intro u huw
      exact peeledSources_mono D (Nat.succ_le_of_lt (hσ huw)) (ih (σ u).val (hσ huw) u rfl)
  exact peeledSources_mono D (Nat.succ_le_of_lt (σ v).isLt) (hstep (σ v).val v rfl)
/-- Finite set of vertices eliminated within `t` rounds of iterative source peeling. -/
noncomputable def peeledSourcesFinset {V : Type*} [Fintype V] (D : Digraph V) (t : ℕ) :
    Finset V := by classical exact Finset.univ.filter (· ∈ peeledSources D t)
theorem peeledSourcesFinset_def {V : Type*} [Fintype V] (D : Digraph V) (t : ℕ) [DecidablePred (·
    ∈ peeledSources D t)] : peeledSourcesFinset D t = Finset.univ.filter (· ∈ peeledSources D t)
    := by
  rw [peeledSourcesFinset]; congr
@[simp, grind =] theorem mem_peeledSourcesFinset_iff {V : Type*} [Fintype V] {D : Digraph V} {t :
    ℕ} {v : V} : v ∈ peeledSourcesFinset D t ↔ v ∈ peeledSources D t := by
  classical simp [peeledSourcesFinset_def]
@[simp] theorem peeledSourcesFinset_zero {V : Type*} [Fintype V] (D : Digraph V) :
    peeledSourcesFinset D 0 = ∅ := by ext v; simp
theorem peeledSourcesFinset_mono {V : Type*} [Fintype V] (D : Digraph V) : Monotone
    (peeledSourcesFinset D) := fun _ _ hab _ hv ↦
  mem_peeledSourcesFinset_iff.mpr (peeledSources_mono D hab (mem_peeledSourcesFinset_iff.mp hv))
variable {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V)
/-- Residual pushing mass vector `(c • P)^t *ᵥ 1` at synchronous Forward Push round `t`. -/
noncomputable def syncResidual (c : ℝ) (t : ℕ) : V → ℝ := (c • probTransMatrix D) ^ t *ᵥ (1 : V →
    ℝ)
theorem syncResidual_def (c : ℝ) (t : ℕ) :
    syncResidual D c t = (c • probTransMatrix D) ^ t *ᵥ (1 : V → ℝ) := by rfl
theorem syncResidual_apply (c : ℝ) (t : ℕ) (v : V) :
    syncResidual D c t v = (((c • probTransMatrix D) ^ t) *ᵥ (1 : V → ℝ)) v := by rfl
@[simp] theorem syncResidual_zero (c : ℝ) : syncResidual D c 0 = 1 := by simp [syncResidual_def]
@[simp] theorem syncResidual_succ (c : ℝ) (t : ℕ) : syncResidual D c (t + 1) = (c •
    probTransMatrix D) *ᵥ syncResidual D c t := by
  rw [syncResidual_def, syncResidual_def, pow_succ', Matrix.mulVec_mulVec]
/-- Reserved mass vector `∑_{r < t} (1 - c) • syncResidual D c r` accumulated before round `t`. -/
noncomputable def syncReserved (c : ℝ) (t : ℕ) : V → ℝ := ∑ r ∈ Finset.range t, (1 - c) •
    syncResidual D c r
theorem syncReserved_def (c : ℝ) (t : ℕ) :
    syncReserved D c t = ∑ r ∈ Finset.range t, (1 - c) • syncResidual D c r := by rfl
theorem syncReserved_apply (c : ℝ) (t : ℕ) (v : V) : syncReserved D c t v = ∑ r ∈ Finset.range t,
    (1 - c) * syncResidual D c r v := by
  simp [syncReserved_def, Finset.sum_apply]
@[simp] theorem syncReserved_zero (c : ℝ) : syncReserved D c 0 = 0 := by simp [syncReserved_def]
@[simp] theorem syncReserved_succ (c : ℝ) (t : ℕ) : syncReserved D c (t + 1) = syncReserved D c t
    + (1 - c) • syncResidual D c t := by
  rw [syncReserved_def, Finset.sum_range_succ, ← syncReserved_def]
theorem syncResidual_nonneg {c : ℝ} (hc0 : 0 ≤ c) (t : ℕ) (v : V) : 0 ≤ syncResidual D c t v := by
  induction t generalizing v with
  | zero => simp
  | succ s ih =>
    rw [syncResidual_succ, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
    exact mul_nonneg hc0 ((probTransMatrix_isColSubstochastic D).mulVec_nonneg ih v)
theorem syncReserved_nonneg {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (t : ℕ) (v : V) : 0 ≤ syncReserved
    D c t v := by
  induction t with
  | zero => simp
  | succ s ih =>
    rw [syncReserved_succ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg ih (mul_nonneg (sub_nonneg.mpr hc1) (syncResidual_nonneg D hc0 s v))
theorem l1Norm_syncResidual_zero (c : ℝ) :
    Matrix.l1Norm (syncResidual D c 0) = (Fintype.card V : ℝ) := by simp [Matrix.l1Norm_def]
private lemma sum_syncReserved_add_syncResidual_succ [DecidablePred D.IsSink] (c : ℝ) (t : ℕ) : ∑
    v : V, (syncReserved D c (t + 1) v + syncResidual D c (t + 1) v) = (∑ v : V, (syncReserved D c
    t v + syncResidual D c t v)) - c * ∑ v ∈ Finset.univ.filter D.IsSink, syncResidual D c t v :=
    by
  have hpart := (Finset.sum_filter_add_sum_filter_not Finset.univ D.IsSink (syncResidual D c
    t)).symm
  simp only [syncReserved_succ, syncResidual_succ, Matrix.smul_mulVec, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [sum_probTransMatrix_mulVec, hpart]; ring
private lemma syncReserved_add_syncResidual_nonneg {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (t : ℕ) (v
    : V) : 0 ≤ (syncReserved D c t + syncResidual D c t) v := add_nonneg (syncReserved_nonneg D
    hc0 hc1 t v) (syncResidual_nonneg D hc0 t v)
theorem l1Norm_syncReserved_add_syncResidual_le_card {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (t : ℕ) :
    Matrix.l1Norm (syncReserved D c t + syncResidual D c t) ≤ (Fintype.card V : ℝ) := by
  classical
  rw [Matrix.l1Norm_eq_sum_of_nonneg (syncReserved_add_syncResidual_nonneg D hc0 hc1 t)]
  induction t with
  | zero => simp
  | succ s ih =>
    simp only [Pi.add_apply] at ih ⊢; rw [sum_syncReserved_add_syncResidual_succ]
    linarith [mul_nonneg hc0 (Finset.sum_nonneg fun v (_ : v ∈ Finset.univ.filter D.IsSink) ↦
      syncResidual_nonneg D hc0 s v)]
theorem l1Norm_syncReserved_add_syncResidual_eq_card_of_forall_not_isSink (hns : ∀ v : V, ¬
    D.IsSink v) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (t : ℕ) : Matrix.l1Norm (syncReserved D c t +
    syncResidual D c t) = (Fintype.card V : ℝ) := by
  classical
  rw [Matrix.l1Norm_eq_sum_of_nonneg (syncReserved_add_syncResidual_nonneg D hc0 hc1 t)]
  induction t with
  | zero => simp
  | succ s ih =>
    simp only [Pi.add_apply] at ih ⊢
    have hemp : Finset.univ.filter D.IsSink = ∅ := by ext v; simp [hns v]
    rw [sum_syncReserved_add_syncResidual_succ, hemp, Finset.sum_empty, mul_zero, sub_zero, ih]
theorem l1Norm_syncReserved_mono {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    Monotone (fun t : ℕ ↦ Matrix.l1Norm (syncReserved D c t)) :=
  monotone_nat_of_le_succ fun t ↦ by
    rw [Matrix.l1Norm_eq_sum_of_nonneg (syncReserved_nonneg D hc0 hc1 t),
      Matrix.l1Norm_eq_sum_of_nonneg (syncReserved_nonneg D hc0 hc1 (t + 1))]
    simp only [syncReserved_succ, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib]
    exact le_add_of_nonneg_right <| Finset.sum_nonneg fun v _ ↦
      mul_nonneg (sub_nonneg.mpr hc1) (syncResidual_nonneg D hc0 t v)
theorem l1Norm_syncResidual_anti {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    Antitone (fun t : ℕ ↦ Matrix.l1Norm (syncResidual D c t)) :=
  antitone_nat_of_succ_le fun t ↦ by
    rw [Matrix.l1Norm_eq_sum_of_nonneg (syncResidual_nonneg D hc0 (t + 1)),
      Matrix.l1Norm_eq_sum_of_nonneg (syncResidual_nonneg D hc0 t)]
    simp only [syncResidual_succ, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, ←
      Finset.mul_sum]
    have hP := probTransMatrix_isColSubstochastic D
    have hnn := Finset.sum_nonneg fun v (_ : v ∈ Finset.univ) ↦
      hP.mulVec_nonneg (syncResidual_nonneg D hc0 t) v
    simpa using mul_le_mul hc1 (hP.sum_mulVec_le (syncResidual_nonneg D hc0 t)) hnn zero_le_one
theorem tendsto_syncResidual_atTop_zero {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) : Tendsto
    (syncResidual D c) atTop (𝓝 0) := by
  have hs := (hasSum_pow_smul_probTransMatrix_mulVec D hc0 hc1 (1 : V → ℝ)).tendsto_sum_nat
  have hfn : (fun n : ℕ ↦ (∑ r ∈ Finset.range (n + 1), (c • probTransMatrix D) ^ r *ᵥ (1 : V → ℝ))
    - ∑ r ∈ Finset.range n, (c • probTransMatrix D) ^ r *ᵥ (1 : V → ℝ)) = syncResidual D c := by
    ext n v; rw [Finset.sum_range_succ, add_sub_cancel_left, syncResidual_def]
  simpa only [Function.comp_def, sub_self, hfn] using (hs.comp (tendsto_add_atTop_nat 1)).sub hs
theorem tendsto_l1Norm_syncResidual_atTop_zero {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) : Tendsto (fun
    t : ℕ ↦ Matrix.l1Norm (syncResidual D c t)) atTop (𝓝 0) := by
  simp_rw [Matrix.l1Norm_def]
  have hpi := tendsto_pi_nhds.mp (tendsto_syncResidual_atTop_zero D hc0 hc1)
  simpa using tendsto_sum_finset Finset.univ fun i _ ↦ (hpi i).abs
theorem tendsto_syncReserved_atTop {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) : Tendsto (syncReserved D
    c) atTop (𝓝 ((1 - c) • (((1 : Matrix V V ℝ) - c • probTransMatrix D)⁻¹ *ᵥ (1 : V → ℝ)))) := by
  have hsum := ((hasSum_pow_smul_probTransMatrix_mulVec D hc0 hc1 (1 : V → ℝ)).const_smul (1 -
    c)).tendsto_sum_nat
  have hfn : (fun t : ℕ ↦ ∑ r ∈ Finset.range t, (1 - c) • ((c • probTransMatrix D) ^ r *ᵥ (1 : V →
    ℝ))) = syncReserved D c := by ext t v; simp [syncReserved_def, syncResidual_def]
  rwa [hfn] at hsum
theorem l1Norm_syncReserved_pos [Nonempty V] {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) {t : ℕ} (ht : 1 ≤
    t) : 0 < Matrix.l1Norm (syncReserved D c t) := by
  have h1 : 0 < Matrix.l1Norm (syncReserved D c 1) := by
    rw [syncReserved_succ, syncReserved_zero, zero_add, syncResidual_zero, Matrix.l1Norm_smul,
      abs_of_pos (sub_pos.mpr hc1), show Matrix.l1Norm (1 : V → ℝ) = Fintype.card V by
        simp [Matrix.l1Norm_def]]
    exact mul_pos (sub_pos.mpr hc1) (Nat.cast_pos.mpr Fintype.card_pos)
  exact h1.trans_le (l1Norm_syncReserved_mono D hc0 hc1.le ht)
theorem tendsto_normalized_syncReserved_atTop_pageRankVec [Nonempty V] {c : ℝ} (hc0 : 0 ≤ c) (hc1
    : c < 1) : Tendsto (fun t : ℕ ↦ (Matrix.l1Norm (syncReserved D c t))⁻¹ • syncReserved D c t)
    atTop (𝓝 (pageRankVec D c (uniformDist V))) := by
  let R : V → ℝ := ((1 : Matrix V V ℝ) - c • probTransMatrix D)⁻¹ *ᵥ (1 : V → ℝ)
  have hres := tendsto_syncReserved_atTop D hc0 hc1
  have hR_nn : ∀ i : V, 0 ≤ R i := fun i ↦ zero_le_one.trans
    (le_inv_one_sub_smul_probTransMatrix_mulVec D hc0 hc1 (fun _ ↦ zero_le_one) i)
  have hsumR_pos := sum_inv_one_sub_smul_probTransMatrix_mulVec_pos D hc0 hc1 (fun _ ↦
    zero_le_one) (by simp [Fintype.card_pos])
  have hl1 : ∑ i : V, |((1 - c) • R) i| = (1 - c) * ∑ i : V, R i := by
    rw [← Matrix.l1Norm_def, Matrix.l1Norm_smul, abs_of_pos (sub_pos.mpr hc1),
      Matrix.l1Norm_eq_sum_of_nonneg hR_nn]
  have hnorm_lim : Tendsto (fun t : ℕ ↦ Matrix.l1Norm (syncReserved D c t)) atTop (𝓝 ((1 - c) * ∑
    i : V, R i)) := by
    dsimp only [R] at hl1; simpa only [Matrix.l1Norm_def, hl1] using tendsto_sum_finset
      Finset.univ fun i _ ↦ ((tendsto_pi_nhds.mp hres) i).abs
  have htgt : ((1 - c) * ∑ i : V, R i)⁻¹ • ((1 - c) • R) = pageRankVec D c (uniformDist V) := by
    rw [pageRankVec_uniformDist_eq_inv_sum_smul_resolvent_one D hc0 hc1, smul_smul, mul_inv_rev,
      mul_assoc, inv_mul_cancel₀ (sub_ne_zero.mpr hc1.ne'), mul_one]
  dsimp only [R] at htgt
  exact htgt ▸ (hnorm_lim.inv₀ (mul_pos (sub_pos.mpr hc1) hsumR_pos).ne').smul hres
theorem syncResidual_eq_zero_of_mem_peeledSources (c : ℝ) {k : ℕ} {v : V} (hv : v ∈ peeledSources
    D k) {t : ℕ} (hkt : k ≤ t) : syncResidual D c t v = 0 := by
  induction k generalizing v t with
  | zero => simp at hv
  | succ k ih =>
    cases t with
    | zero => exact absurd hkt (Nat.not_succ_le_zero k)
    | succ t =>
      rw [syncResidual_succ, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, Matrix.mulVec,
        dotProduct]
      suffices ∑ u : V, probTransMatrix D v u * syncResidual D c t u = 0 by rw [this, mul_zero]
      refine Finset.sum_eq_zero fun u _ ↦ ?_
      by_cases huv : D.Adj u v
      · rw [ih (mem_peeledSources_succ_iff.mp hv u huv) (Nat.le_of_succ_le_succ hkt), mul_zero]
      · rw [probTransMatrix_apply_of_not_adj huv, zero_mul]
theorem syncReserved_eq_of_mem_peeledSources (c : ℝ) {k : ℕ} {v : V} (hv : v ∈ peeledSources D k)
    {t : ℕ} (hkt : k ≤ t) : syncReserved D c t v = syncReserved D c k v := by
  induction t, hkt using Nat.le_induction with
  | base => rfl
  | succ s hks ih =>
    rw [syncReserved_succ, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      syncResidual_eq_zero_of_mem_peeledSources D c hv hks, mul_zero, add_zero, ih]
theorem syncResidual_eq_zero_of_isAcyclic_of_card_le (hD : D.IsAcyclic) (c : ℝ) {t : ℕ} (ht :
    Fintype.card V ≤ t) : syncResidual D c t = 0 := by
  ext v; refine syncResidual_eq_zero_of_mem_peeledSources D c ?_ ht
  rw [peeledSources_card_eq_univ_of_isAcyclic hD]; trivial
theorem exists_le_card_syncResidual_eq_zero_of_isAcyclic (hD : D.IsAcyclic) (c : ℝ) : ∃ K ≤
    Fintype.card V, ∀ t ≥ K, syncResidual D c t = 0 := ⟨Fintype.card V, le_rfl, fun _ ht ↦
    syncResidual_eq_zero_of_isAcyclic_of_card_le D hD c ht⟩
end SynchronousIteration
/-! ### 2. Active partitions, contraction ratio, logarithmic bounds, and Counterexamples 1–2 -/
theorem sum_converged_le_card_mul {V : Type*} (U : Finset V) {r : V → ℝ} {ξ : ℝ} (hr : ∀ v ∈ U, r
    v ≤ ξ) : ∑ v ∈ U, r v ≤ (U.card : ℝ) * ξ := by
  simpa [nsmul_eq_mul] using Finset.sum_le_card_nsmul U r ξ hr
theorem sum_converged_lt_card_mul {V : Type*} {U : Finset V} (hU : U.Nonempty) {r : V → ℝ} {ξ : ℝ}
    (hr : ∀ v ∈ U, r v < ξ) : ∑ v ∈ U, r v < (U.card : ℝ) * ξ := by
  induction hU using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hr a (Finset.mem_singleton_self a)
  | cons a s _ _ ih =>
    rw [Finset.sum_cons, Finset.card_cons, Nat.cast_add, Nat.cast_one, add_comm (s.card : ℝ) 1,
      one_add_mul]
    exact add_lt_add (hr a (Finset.mem_cons_self a s)) (ih fun v hv ↦ hr v (Finset.mem_cons_of_mem
      hv))
theorem mul_pow_lt_iff_logb_lt {lam k n ξ : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) (hk : 0 < k)
    (hn : 0 < n) (hξ : 0 < ξ) (T : ℕ) : n * lam ^ T < k * ξ ↔ Real.logb lam ξ + Real.logb lam (k /
    n) < (T : ℝ) := by
  have hkn : 0 < k / n := div_pos hk hn
  rw [mul_comm n (lam ^ T), ← lt_div_iff₀ hn, show k * ξ / n = ξ * (k / n) by ring,
    ← Real.rpow_natCast, ← Real.logb_lt_iff_lt_rpow_of_base_lt_one hlam0 hlam1 (mul_pos hξ hkn),
    Real.logb_mul hξ.ne' hkn.ne']
theorem mul_pow_lt_iff_logb_sub_lt {lam n ξ : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) (hn : 0 < n)
    (hξ : 0 < ξ) (T : ℕ) : n * lam ^ T < ξ ↔ Real.logb lam ξ - Real.logb lam n < (T : ℝ) := by
  simpa [one_div, Real.logb_inv, sub_eq_add_neg] using mul_pow_lt_iff_logb_lt hlam0 hlam1
    zero_lt_one hn hξ T
section PartitionAndRate
variable {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V)
/-- One-step synchronous residual operator freezing mass on `U` and pushing outside `U`. -/
noncomputable def thresholdedSyncStep (c : ℝ) (U : Finset V) (r : V → ℝ) : V → ℝ := (fun v ↦ if v
    ∈ U then r v else 0) + (c • probTransMatrix D) *ᵥ (fun v ↦ if v ∈ U then 0 else r v)
theorem thresholdedSyncStep_def (c : ℝ) (U : Finset V) (r : V → ℝ) : thresholdedSyncStep D c U r =
    (fun v ↦ if v ∈ U then r v else 0) +
      (c • probTransMatrix D) *ᵥ (fun v ↦ if v ∈ U then 0 else r v) := by rfl
@[simp] theorem thresholdedSyncStep_apply (c : ℝ) (U : Finset V) (r : V → ℝ) (v : V) :
    thresholdedSyncStep D c U r v = (if v ∈ U then r v else 0) +
      ((c • probTransMatrix D) *ᵥ (fun u ↦ if u ∈ U then 0 else r u)) v := by rfl
theorem thresholdedSyncStep_nonneg {c : ℝ} (hc0 : 0 ≤ c) (U : Finset V) {r : V → ℝ} (hr : ∀ v : V,
    0 ≤ r v) (v : V) : 0 ≤ thresholdedSyncStep D c U r v := by
  rw [thresholdedSyncStep_apply, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
  have h1 : 0 ≤ (if v ∈ U then r v else 0) := by split_ifs; exacts [hr v, le_rfl]
  have h2 : ∀ u : V, 0 ≤ (if u ∈ U then 0 else r u) := fun u ↦ by split_ifs; exacts [le_rfl, hr u]
  exact add_nonneg h1 (mul_nonneg hc0 ((probTransMatrix_isColSubstochastic D).mulVec_nonneg h2 v))
theorem thresholdedSyncStep_eq_syncResidual_succ (c : ℝ) (U : Finset V) (t : ℕ) (hU : ∀ v ∈ U,
    syncResidual D c t v = 0) : thresholdedSyncStep D c U (syncResidual D c t) = syncResidual D c
    (t + 1) ∧ ∑ v ∈ U, syncResidual D c t v = 0 := by
  have hleft : (fun v ↦ if v ∈ U then syncResidual D c t v else 0) = 0 := by
    ext v; split_ifs with hv; exacts [hU v hv, rfl]
  have hright : (fun v ↦ if v ∈ U then 0 else syncResidual D c t v) = syncResidual D c t := by
    ext v; split_ifs with hv; exacts [(hU v hv).symm, rfl]
  exact ⟨by rw [thresholdedSyncStep_def, hleft, hright, zero_add, syncResidual_succ],
    Finset.sum_eq_zero hU⟩
@[simp] theorem thresholdedSyncStep_empty_syncResidual (c : ℝ) (t : ℕ) :
    thresholdedSyncStep D c ∅ (syncResidual D c t) = syncResidual D c (t + 1) :=
  (thresholdedSyncStep_eq_syncResidual_succ D c ∅ t fun _ hv ↦ by simp at hv).1
theorem thresholdedSyncStep_peeledSourcesFinset_syncResidual (c : ℝ) (t : ℕ) : thresholdedSyncStep
    D c (peeledSourcesFinset D t) (syncResidual D c t) = syncResidual D c (t + 1) :=
    (thresholdedSyncStep_eq_syncResidual_succ D c (peeledSourcesFinset D t) t fun _ hv ↦
    syncResidual_eq_zero_of_mem_peeledSources D c (mem_peeledSourcesFinset_iff.mp hv) le_rfl).1
theorem linftyVecNorm_syncResidual_lt_of_logb_sub_lt [Nonempty V] {c lam ξ : ℝ} (hlam0 : 0 < lam)
    (hlam1 : lam < 1) (hξ : 0 < ξ) (T : ℕ) (hl1 : Matrix.l1Norm (syncResidual D c T) ≤
    (Fintype.card V : ℝ) * lam ^ T) (hT : Real.logb lam ξ - Real.logb lam (Fintype.card V : ℝ) <
    (T : ℝ)) : Matrix.linftyVecNorm (syncResidual D c T) < ξ := by
  have hlinf : Matrix.linftyVecNorm (syncResidual D c T) ≤ Matrix.l1Norm (syncResidual D c T) :=
    by
    simpa only [Matrix.l1VecNorm_def, ← Matrix.l1Norm_def] using Matrix.linftyVecNorm_le_l1VecNorm
      (syncResidual D c T)
  exact (hlinf.trans hl1).trans_lt ((mul_pow_lt_iff_logb_sub_lt hlam0 hlam1 (Nat.cast_pos.mpr
    Fintype.card_pos) hξ T).mpr hT)
/-- Active dangling vertex subset `V_D \ U` outside a converged vertex set `U`. -/
noncomputable def danglingActiveSet (U : Finset V) : Finset V := by
  classical exact (Finset.univ.filter D.IsSink) \ U
theorem danglingActiveSet_def [DecidablePred D.IsSink] (U : Finset V) :
    danglingActiveSet D U = (Finset.univ.filter D.IsSink) \ U := by
  rw [danglingActiveSet]; congr
@[simp, grind =] theorem mem_danglingActiveSet_iff (U : Finset V) (v : V) :
    v ∈ danglingActiveSet D U ↔ D.IsSink v ∧ v ∉ U := by
  classical simp [danglingActiveSet_def]
/-- Active non-dangling vertex subset `(V \ U) \ V_D` outside a converged vertex set `U`. -/
noncomputable def nonDanglingActiveSet (U : Finset V) : Finset V := by
  classical exact (Finset.univ \ U) \ Finset.univ.filter D.IsSink
theorem nonDanglingActiveSet_def [DecidablePred D.IsSink] (U : Finset V) :
    nonDanglingActiveSet D U = (Finset.univ \ U) \ Finset.univ.filter D.IsSink := by
  rw [nonDanglingActiveSet]; congr
@[simp, grind =] theorem mem_nonDanglingActiveSet_iff (U : Finset V) (v : V) :
    v ∈ nonDanglingActiveSet D U ↔ v ∉ U ∧ ¬ D.IsSink v := by
  classical simp [nonDanglingActiveSet_def]
theorem disjoint_danglingActiveSet_nonDanglingActiveSet (U : Finset V) : Disjoint
    (danglingActiveSet D U) (nonDanglingActiveSet D U) := Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦
    ((mem_nonDanglingActiveSet_iff D U v).mp hv₂).2 ((mem_danglingActiveSet_iff D U v).mp hv₁).1
@[simp] theorem danglingActiveSet_union_nonDanglingActiveSet (U : Finset V) : danglingActiveSet D
    U ∪ nonDanglingActiveSet D U = Finset.univ \ U := by
  ext v; simp only [Finset.mem_union, mem_danglingActiveSet_iff, mem_nonDanglingActiveSet_iff,
    Finset.mem_sdiff, Finset.mem_univ, true_and]; by_cases hs : D.IsSink v <;> tauto
theorem l1Norm_eq_sum_converged_add_active (U : Finset V) {r : V → ℝ} (hr : ∀ v : V, 0 ≤ r v) :
    Matrix.l1Norm r = (∑ v ∈ U, r v) + (∑ v ∈ danglingActiveSet D U, r v) + ∑ v ∈
    nonDanglingActiveSet D U, r v := by
  rw [Matrix.l1Norm_eq_sum_of_nonneg hr, add_assoc, ← Finset.sum_union
    (disjoint_danglingActiveSet_nonDanglingActiveSet D U),
    danglingActiveSet_union_nonDanglingActiveSet, ← Finset.sum_union disjoint_sdiff_self_right,
    Finset.union_sdiff_of_subset (Finset.subset_univ U)]
theorem l1Norm_thresholdedSyncStep {c : ℝ} (hc0 : 0 ≤ c) (U : Finset V) {r : V → ℝ} (hr : ∀ v : V,
    0 ≤ r v) : Matrix.l1Norm (thresholdedSyncStep D c U r) = (∑ v ∈ U, r v) + c * ∑ v ∈
    nonDanglingActiveSet D U, r v := by
  classical
  rw [Matrix.l1Norm_eq_sum_of_nonneg (thresholdedSyncStep_nonneg D hc0 U hr)]
  simp only [thresholdedSyncStep_apply, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul,
    Finset.sum_add_distrib, ← Finset.mul_sum, sum_probTransMatrix_mulVec]
  congr 1
  · rw [← Finset.sum_filter]; congr 1; ext v; simp
  · congr 1; rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]; congr 1; ext v; simp [and_comm]
/-- Proportion of active residual mass residing on non-dangling vertices outside `U`. -/
noncomputable def activeNonDanglingRatio (U : Finset V) (r : V → ℝ) : ℝ := (∑ v ∈
    nonDanglingActiveSet D U, r v) / ∑ v ∈ Finset.univ \ U, r v
theorem activeNonDanglingRatio_def (U : Finset V) (r : V → ℝ) : activeNonDanglingRatio D U r =
    (∑ v ∈ nonDanglingActiveSet D U, r v) / ∑ v ∈ Finset.univ \ U, r v := by rfl
theorem activeNonDanglingRatio_eq_div_add (U : Finset V) (r : V → ℝ) : activeNonDanglingRatio D U
    r = (∑ v ∈ nonDanglingActiveSet D U, r v) / ((∑ v ∈ danglingActiveSet D U, r v) + ∑ v ∈
    nonDanglingActiveSet D U, r v) := by
  rw [activeNonDanglingRatio_def, ← danglingActiveSet_union_nonDanglingActiveSet D U,
    Finset.sum_union (disjoint_danglingActiveSet_nonDanglingActiveSet D U)]
theorem activeNonDanglingRatio_nonneg (U : Finset V) {r : V → ℝ} (hr : ∀ v : V, 0 ≤ r v) : 0 ≤
    activeNonDanglingRatio D U r := div_nonneg (Finset.sum_nonneg fun v _ ↦ hr v)
    (Finset.sum_nonneg fun v _ ↦ hr v)
theorem activeNonDanglingRatio_le_one (U : Finset V) {r : V → ℝ} (hr : ∀ v : V, 0 ≤ r v) :
    activeNonDanglingRatio D U r ≤ 1 := by
  classical rw [activeNonDanglingRatio_def, nonDanglingActiveSet_def]
  exact div_le_one_of_le₀ (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun v _ _ ↦
    hr v) (Finset.sum_nonneg fun v _ ↦ hr v)
theorem activeNonDanglingRatio_eq_one_sub (U : Finset V) {r : V → ℝ} (hpos : 0 < ∑ v ∈ Finset.univ
    \ U, r v) : activeNonDanglingRatio D U r = 1 - (∑ v ∈ danglingActiveSet D U, r v) / ∑ v ∈
    Finset.univ \ U, r v := by
  rw [activeNonDanglingRatio_def, eq_sub_iff_add_eq, ← add_div, add_comm, ← Finset.sum_union
    (disjoint_danglingActiveSet_nonDanglingActiveSet D U),
    danglingActiveSet_union_nonDanglingActiveSet, div_self hpos.ne']
theorem l1Norm_syncResidual_succ_eq_mul_activeNonDanglingRatio {c : ℝ} (hc0 : 0 ≤ c) (U : Finset
    V) (t : ℕ) (hU : ∀ v ∈ U, syncResidual D c t v = 0) : Matrix.l1Norm (syncResidual D c (t + 1))
    = c * activeNonDanglingRatio D U (syncResidual D c t) * Matrix.l1Norm (syncResidual D c t) :=
    by
  classical
  obtain ⟨hstep, hsumU⟩ := thresholdedSyncStep_eq_syncResidual_succ D c U t hU
  have hr_nn := syncResidual_nonneg D hc0 t
  have h : Matrix.l1Norm (syncResidual D c t) = ∑ v ∈ Finset.univ \ U, syncResidual D c t v := by
    rw [l1Norm_eq_sum_converged_add_active D U hr_nn, hsumU, zero_add, ← Finset.sum_union
      (disjoint_danglingActiveSet_nonDanglingActiveSet D U),
      danglingActiveSet_union_nonDanglingActiveSet]
  rw [← hstep, l1Norm_thresholdedSyncStep D hc0 U hr_nn, hsumU, zero_add, h,
    activeNonDanglingRatio_def]
  by_cases hden : ∑ v ∈ Finset.univ \ U, syncResidual D c t v = 0
  · have hsub : nonDanglingActiveSet D U ⊆ Finset.univ \ U := by
      rw [nonDanglingActiveSet_def]; exact Finset.sdiff_subset
    have hnum := le_antisymm (hden ▸ Finset.sum_le_sum_of_subset_of_nonneg hsub fun v _ _ ↦
      hr_nn v) (Finset.sum_nonneg fun v _ ↦ hr_nn v)
    simp [hden, hnum]
  · rw [mul_assoc, div_mul_cancel₀ _ hden]
theorem l1Norm_syncResidual_succ_div {c : ℝ} (hc0 : 0 ≤ c) (U : Finset V) (t : ℕ) (hU : ∀ v ∈ U,
    syncResidual D c t v = 0) (hpos : Matrix.l1Norm (syncResidual D c t) ≠ 0) : Matrix.l1Norm
    (syncResidual D c (t + 1)) / Matrix.l1Norm (syncResidual D c t) = c * activeNonDanglingRatio D
    U (syncResidual D c t) := by
  rw [l1Norm_syncResidual_succ_eq_mul_activeNonDanglingRatio D hc0 U t hU, mul_div_cancel_right₀ _
    hpos]
theorem inf'_inv_step_ratio_eq_inv_sup' {c : ℝ} (hc : 0 < c) {S : Finset ℕ} (hS : S.Nonempty) (U :
    ℕ → Finset V) (hU : ∀ t ∈ S, ∀ v ∈ U t, syncResidual D c t v = 0) (hα_pos : ∀ t ∈ S, 0 <
    activeNonDanglingRatio D (U t) (syncResidual D c t)) : S.inf' hS (fun t ↦ Matrix.l1Norm
    (syncResidual D c t) / Matrix.l1Norm (syncResidual D c (t + 1))) = (S.sup' hS (fun t ↦
    activeNonDanglingRatio D (U t) (syncResidual D c t)) * c)⁻¹ := by
  let f : ℕ → ℝ := fun t ↦ activeNonDanglingRatio D (U t) (syncResidual D c t)
  have hpoint : ∀ t ∈ S, Matrix.l1Norm (syncResidual D c t) /
      Matrix.l1Norm (syncResidual D c (t + 1)) = (f t * c)⁻¹ := fun t ht ↦ by
    have hft : 0 < f t := hα_pos t ht
    have hl1_ne : Matrix.l1Norm (syncResidual D c t) ≠ 0 := fun h0 ↦
      hft.ne' (by simp [f, Matrix.l1Norm_eq_zero.mp h0, activeNonDanglingRatio_def])
    rw [l1Norm_syncResidual_succ_eq_mul_activeNonDanglingRatio D hc.le (U t) t (hU t ht)]
    have hfc : f t * c ≠ 0 := (mul_pos hft hc).ne'
    dsimp only [f] at hfc ⊢; field_simp [hl1_ne, hfc]
  obtain ⟨t₀, ht₀, hsup₀⟩ := Finset.exists_mem_eq_sup' hS f
  refine le_antisymm ((Finset.inf'_le _ ht₀).trans_eq (by rw [hpoint t₀ ht₀, ← hsup₀]))
    (Finset.le_inf' hS _ fun t ht ↦ ?_)
  rw [hpoint t ht]; exact inv_anti₀ (mul_pos (hα_pos t ht) hc) (mul_le_mul_of_nonneg_right
    (Finset.le_sup' f ht) hc.le)
theorem l1Norm_syncResidual_eq_card_mul_prod {c : ℝ} (hc0 : 0 ≤ c) (U : ℕ → Finset V) (T : ℕ) (hU
    : ∀ t < T, ∀ v ∈ U t, syncResidual D c t v = 0) : Matrix.l1Norm (syncResidual D c T) =
    (Fintype.card V : ℝ) * ∏ t ∈ Finset.range T, (c * activeNonDanglingRatio D (U t) (syncResidual
    D c t)) := by
  induction T with
  | zero => rw [l1Norm_syncResidual_zero]; simp
  | succ s ih =>
    rw [l1Norm_syncResidual_succ_eq_mul_activeNonDanglingRatio D hc0 (U s) s (hU s
      (Nat.lt_succ_self s)), ih (fun t ht ↦ hU t (Nat.lt_succ_of_lt ht)), Finset.prod_range_succ];
      ring
theorem l1Norm_syncResidual_le_card_mul_pow {c α : ℝ} (hc0 : 0 ≤ c) (U : ℕ → Finset V) (T : ℕ) (hU
    : ∀ t < T, ∀ v ∈ U t, syncResidual D c t v = 0) (hα : ∀ t < T, activeNonDanglingRatio D (U t)
    (syncResidual D c t) ≤ α) : Matrix.l1Norm (syncResidual D c T) ≤ (Fintype.card V : ℝ) * (α *
    c) ^ T := by
  rw [l1Norm_syncResidual_eq_card_mul_prod D hc0 U T hU]
  have hp : ∀ k ≤ T, ∏ t ∈ Finset.range k,
      (c * activeNonDanglingRatio D (U t) (syncResidual D c t)) ≤ (α * c) ^ k := fun k ↦ by
    induction k with
    | zero => intro _; simp
    | succ m ih =>
      intro hmT; have hm : m < T := Nat.lt_of_succ_le hmT
      have hα0 := (activeNonDanglingRatio_nonneg D (U 0) (syncResidual_nonneg D hc0 0)).trans
        (hα 0 (Nat.zero_lt_of_lt hmT))
      rw [Finset.prod_range_succ, pow_succ]
      refine mul_le_mul (ih hm.le) ?_ (mul_nonneg hc0 (activeNonDanglingRatio_nonneg D (U m)
        (syncResidual_nonneg D hc0 m))) (pow_nonneg (mul_nonneg hα0 hc0) m)
      rw [mul_comm α c]; exact mul_le_mul_of_nonneg_left (hα m hm) hc0
  exact mul_le_mul_of_nonneg_left (hp T le_rfl) (Nat.cast_nonneg _)
theorem exists_mem_nonDanglingActiveSet_lt_of_l1Norm_lt {c ξ : ℝ} (hc0 : 0 ≤ c) (U : Finset V) (T
    : ℕ) (hlt : Matrix.l1Norm (syncResidual D c T) < (nonDanglingActiveSet D U).card * ξ) : ∃ v ∈
    nonDanglingActiveSet D U, syncResidual D c T v < ξ := by
  by_contra hall; push Not at hall
  have h1 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (nonDanglingActiveSet D U))
    fun v _ _ ↦ syncResidual_nonneg D hc0 T v
  have h2 := Finset.card_nsmul_le_sum (nonDanglingActiveSet D U) (syncResidual D c T) ξ hall
  rw [← Matrix.l1Norm_eq_sum_of_nonneg (syncResidual_nonneg D hc0 T)] at h1
  rw [nsmul_eq_mul] at h2; linarith
end PartitionAndRate
private lemma outDegree_finThreeWitness (v : Fin 3) : finThreeWitnessDigraph.outDegree v = ![1, 1,
    0] v := by
  fin_cases v <;> rw [finThreeWitnessDigraph.outDegree_eq_card_filter] <;> decide
private lemma probTransMatrix_finThreeWitness : probTransMatrix finThreeWitnessDigraph = Matrix.of
    ![![(0 : ℝ), 0, 0], ![1, 0, 0], ![0, 1, 0]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [probTransMatrix_apply, outDegree_finThreeWitness,
    graphAdjMatrix_apply]
private lemma syncResidual_finThreeWitness (c : ℝ) : syncResidual finThreeWitnessDigraph c 0 =
    ![1, 1, 1] ∧ syncResidual finThreeWitnessDigraph c 1 = ![0, c, c] ∧ syncResidual
    finThreeWitnessDigraph c 2 = ![0, 0, c ^ 2] ∧ ∀ t ≥ 3, syncResidual finThreeWitnessDigraph c t
    = 0 := by
  have h0 : syncResidual finThreeWitnessDigraph c 0 = ![1, 1, 1] := by ext i; fin_cases i <;> simp
  have h1 : syncResidual finThreeWitnessDigraph c 1 = ![0, c, c] := by
    rw [syncResidual_succ, h0, probTransMatrix_finThreeWitness]
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have h2 : syncResidual finThreeWitnessDigraph c 2 = ![0, 0, c ^ 2] := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, syncResidual_succ, h1, probTransMatrix_finThreeWitness]
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, sq]
  exact ⟨h0, h1, h2, fun t ht ↦ syncResidual_eq_zero_of_isAcyclic_of_card_le
    finThreeWitnessDigraph finThreeWitnessDigraph_properties.2.1 c (by simpa using ht)⟩
/-- Counterexample showing that omitting `t = 0` in `α = max_{t ≥ 1} α(t)` makes `n (α c)^T`
strictly smaller than `‖syncResidual D c T‖₁` on `finThreeWitnessDigraph` at `T = 1, 2`. -/
theorem counterexample_omitting_zero_in_max_alpha :
    (∀ t ≥ 1, activeNonDanglingRatio finThreeWitnessDigraph ∅ (syncResidual finThreeWitnessDigraph
    (1 / 2) t) ≤ 1 / 2) ∧ Matrix.l1Norm (syncResidual finThreeWitnessDigraph (1 / 2) 1) >
    (Fintype.card (Fin 3) : ℝ) * ((1 / 2 : ℝ) * (1 / 2)) ^ 1 ∧ Matrix.l1Norm (syncResidual
    finThreeWitnessDigraph (1 / 2) 2) > (Fintype.card (Fin 3) : ℝ) * ((1 / 2 : ℝ) * (1 / 2)) ^ 2
    := by
  obtain ⟨_, h1, h2, h3⟩ := syncResidual_finThreeWitness (1 / 2 : ℝ)
  have hset : nonDanglingActiveSet finThreeWitnessDigraph ∅ = {0, 1} := by
    ext v; simp only [mem_nonDanglingActiveSet_iff, finThreeWitnessDigraph.isSink_iff]
    revert v; decide
  refine ⟨fun t ht ↦ ?_, by rw [h1, Matrix.l1Norm_def, Fin.sum_univ_three]; norm_num,
    by rw [h2, Matrix.l1Norm_def, Fin.sum_univ_three]; norm_num⟩
  rcases eq_or_lt_of_le ht with rfl | ht1
  · rw [activeNonDanglingRatio_def, hset, h1]; norm_num [Fin.sum_univ_three]
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt ht1) with rfl | ht2
    · rw [activeNonDanglingRatio_def, hset, h2]; norm_num [Fin.sum_univ_three]
    · rw [h3 t (Nat.succ_le_of_lt ht2), activeNonDanglingRatio_def]; norm_num
/-- Loopless 3-vertex digraph with tail `0 → 1` feeding the 2-cycle `1 ↔ 2` and no sinks. -/
def finThreeTailCycleDigraph : Digraph (Fin 3) := ⟨fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨
    (u = 2 ∧ v = 1)⟩
theorem finThreeTailCycleDigraph_def : finThreeTailCycleDigraph =
    ⟨fun u v : Fin 3 ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)⟩ := by rfl
@[simp, grind =] theorem finThreeTailCycleDigraph_adj (u v : Fin 3) :
    finThreeTailCycleDigraph.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) := by rfl
/-- Decidable adjacency instance for `finThreeTailCycleDigraph`. -/
instance instDecidableRelFinThreeTailCycleDigraph : DecidableRel finThreeTailCycleDigraph.Adj :=
    fun u v ↦ inferInstanceAs (Decidable ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)))
theorem finThreeTailCycleDigraph_isLoopless : finThreeTailCycleDigraph.IsLoopless :=
  finThreeTailCycleDigraph.isLoopless_iff.mpr fun v ↦ by fin_cases v <;> decide
theorem finThreeTailCycleDigraph_not_isSink (v : Fin 3) : ¬ finThreeTailCycleDigraph.IsSink v :=
  by rw [finThreeTailCycleDigraph.isSink_iff]; revert v; decide
private lemma probTransMatrix_finThreeTailCycle : probTransMatrix finThreeTailCycleDigraph =
    Matrix.of ![![(0 : ℝ), 0, 0], ![1, 0, 1], ![0, 1, 0]] := by
  have hdeg : ∀ v : Fin 3, finThreeTailCycleDigraph.outDegree v = 1 := fun v ↦ by
    fin_cases v <;> rw [finThreeTailCycleDigraph.outDegree_eq_card_filter] <;> decide
  ext i j; fin_cases i <;> fin_cases j <;> simp [probTransMatrix_apply, hdeg,
    graphAdjMatrix_apply]
theorem activeNonDanglingRatio_finThreeTailCycle_empty {c : ℝ} (hc : 0 < c) (t : ℕ) :
    activeNonDanglingRatio finThreeTailCycleDigraph ∅ (syncResidual finThreeTailCycleDigraph c t) =
    1 ∧ Matrix.l1Norm (syncResidual finThreeTailCycleDigraph c t) = 3 * c ^ t := by
  classical
  have hset : nonDanglingActiveSet finThreeTailCycleDigraph ∅ = Finset.univ \ ∅ := by
    ext v; simp [finThreeTailCycleDigraph_not_isSink v]
  have hfilt : Finset.univ.filter (fun v ↦ ¬ finThreeTailCycleDigraph.IsSink v) = Finset.univ :=
    Finset.filter_true_of_mem fun v _ ↦ finThreeTailCycleDigraph_not_isSink v
  have hl1 : ∀ s : ℕ, Matrix.l1Norm (syncResidual finThreeTailCycleDigraph c s) = 3 * c ^ s :=
    fun s ↦ by
      induction s with
      | zero => rw [l1Norm_syncResidual_zero]; norm_num
      | succ k ih =>
        rw [Matrix.l1Norm_eq_sum_of_nonneg (syncResidual_nonneg _ hc.le (k + 1)),
          syncResidual_succ, Matrix.smul_mulVec]
        simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, sum_probTransMatrix_mulVec,
          hfilt, ← Matrix.l1Norm_eq_sum_of_nonneg (syncResidual_nonneg _ hc.le k), ih]; ring
  refine ⟨?_, hl1 t⟩; rw [activeNonDanglingRatio_def, hset, div_self]
  rw [Finset.sdiff_empty, ← Matrix.l1Norm_eq_sum_of_nonneg (syncResidual_nonneg _ hc.le t), hl1 t]
  positivity
/-- Counterexample showing that `n ∏_{t < T} (c α(t)) ≤ n λ^T < |V \ U(T) \ V_D| ξ` does not
imply `‖syncResidual D c T‖_∞ < ξ` (for `U(1) = ∅` or `U(1) = peeledSourcesFinset D 1`). -/
theorem counterexample_average_bound_not_linfty_converged :
    let D := finThreeTailCycleDigraph; let c : ℝ := 1 / 2; let ξ : ℝ := 4 / 5
    D.IsLoopless ∧ (Fintype.card (Fin 3) : ℝ) * ∏ t ∈ Finset.range 1, (c * activeNonDanglingRatio
      D ∅ (syncResidual D c t)) = (Fintype.card (Fin 3) : ℝ) * c ^ 1 ∧ (Fintype.card (Fin 3) : ℝ)
      * c ^ 1 < ((nonDanglingActiveSet D ∅).card : ℝ) * ξ ∧ (Fintype.card (Fin 3) : ℝ) * c ^ 1 <
      ((nonDanglingActiveSet D (peeledSourcesFinset D 1)).card : ℝ) * ξ ∧ Matrix.linftyVecNorm
      (syncResidual D c 1) > ξ := by
  intro D c ξ
  have hα0 := (activeNonDanglingRatio_finThreeTailCycle_empty (c := c) (by norm_num) 0).1
  have hr1 : syncResidual D c 1 = ![0, 1, 1 / 2] := by
    rw [syncResidual_succ, syncResidual_zero, probTransMatrix_finThreeTailCycle]
    ext i; fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_three, c]
  have hcard_emp : (nonDanglingActiveSet D ∅).card = 3 := by
    rw [show nonDanglingActiveSet D ∅ = Finset.univ by
      ext v; simp [D, finThreeTailCycleDigraph_not_isSink v]]; simp
  have hcard_peel : (nonDanglingActiveSet D (peeledSourcesFinset D 1)).card = 2 := by
    have hpeel : peeledSourcesFinset D 1 = {0} := by
      ext v; rw [mem_peeledSourcesFinset_iff, mem_peeledSources_one_iff, isUnreferencedVertex_iff,
        D.isSource_iff]; revert v; decide
    rw [hpeel, show nonDanglingActiveSet D {0} = {1, 2} by
      ext v; fin_cases v <;> simp [D, finThreeTailCycleDigraph_not_isSink]]; decide
  have hlinf : Matrix.linftyVecNorm (syncResidual D c 1) = 1 := by
    rw [Matrix.linftyVecNorm_eq_sup'_of_nonempty, hr1]
    refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ by fin_cases i <;> norm_num) ?_
    have hle := Finset.le_sup' (f := fun i : Fin 3 ↦ |(![(0 : ℝ), 1, 1 / 2] : Fin 3 → ℝ) i|)
      (Finset.mem_univ (1 : Fin 3))
    norm_num at hle; exact hle
  exact ⟨finThreeTailCycleDigraph_isLoopless,
    by rw [Finset.prod_range_one, hα0]; norm_num [c], by rw [hcard_emp]; norm_num [c, ξ],
    by rw [hcard_peel]; norm_num [c, ξ], by rw [hlinf]; norm_num [ξ]⟩
/-! ### 3. Relative error analysis under geometric residual decay and Counterexample 3 -/
section RelativeError
private lemma one_sub_mul_geom_sum (lam : ℝ) (t : ℕ) : (1 - lam) * ∑ j ∈ Finset.range t, lam ^ j =
    1 - lam ^ t := by
  induction t with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring
private lemma geom_sum_range_eq {lam : ℝ} (hlam : lam < 1) (t : ℕ) : ∑ j ∈ Finset.range t, lam ^ j
    = (1 - lam ^ t) / (1 - lam) := by
  rw [eq_div_iff (sub_ne_zero.mpr hlam.ne'), mul_comm, one_sub_mul_geom_sum]
private lemma pow_sub_pow_add_nonneg {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (T t : ℕ) : 0 ≤
    lam ^ T - lam ^ (T + t) := by
  rw [pow_add]; nlinarith [pow_nonneg hlam0 T, pow_le_one₀ hlam0 hlam1.le (n := t)]
private lemma reserved_increment_eq_sum {V : Type*} {I R : ℕ → V → ℝ} {c : ℝ} (hstep : ∀ k, I (k +
    1) = I k + (1 - c) • R k) (T : ℕ) : ∀ t : ℕ, I (T + t) - I T = ∑ j ∈ Finset.range t, (1 - c) •
    R (T + j)
  | 0 => by simp
  | t + 1 => by
    rw [← add_assoc, hstep (T + t), add_sub_right_comm, reserved_increment_eq_sum hstep T t,
      Finset.sum_range_succ]
theorem tendsto_geom_error_ratio {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (T : ℕ) : Tendsto
    (fun t : ℕ ↦ |lam ^ T - lam ^ (T + t)| / (1 - lam ^ (T + t))) atTop (𝓝 (lam ^ T)) := by
  have hpow0 : Tendsto (fun t : ℕ ↦ lam ^ (T + t)) atTop (𝓝 0) := by
    simpa [pow_add] using (tendsto_pow_atTop_nhds_zero_of_lt_one hlam0 hlam1).const_mul (lam ^ T)
  simpa [Pi.div_def, abs_of_nonneg (pow_nonneg hlam0 T)] using (((tendsto_const_nhds (x := lam ^
    T)).sub hpow0).abs).div ((tendsto_const_nhds (x := (1 : ℝ))).sub hpow0) (by norm_num)
variable {V : Type*} [Fintype V] {I R : ℕ → V → ℝ} {c lam : ℝ}
private lemma l1Norm_reserved_increment_eq (hc1 : c < 1) (hR_nn : ∀ k v, 0 ≤ R k v) (hstep : ∀ k,
    I (k + 1) = I k + (1 - c) • R k) (T t : ℕ) : Matrix.l1Norm (I (T + t) - I T) = (1 - c) * ∑ j ∈
    Finset.range t, Matrix.l1Norm (R (T + j)) := by
  rw [reserved_increment_eq_sum hstep T t]
  have hnn : ∀ v : V, 0 ≤ (∑ j ∈ Finset.range t, (1 - c) • R (T + j)) v := fun v ↦ by
    rw [Finset.sum_apply]
    exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (sub_pos.mpr hc1).le (hR_nn (T + j) v)
  rw [Matrix.l1Norm_eq_sum_of_nonneg hnn]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]; rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]; congr 1
  exact Finset.sum_congr rfl fun j _ ↦ (Matrix.l1Norm_eq_sum_of_nonneg (hR_nn (T + j))).symm
theorem l1Norm_sub_eq_of_geom_residual (hc1 : c < 1) (hlam1 : lam < 1) (hR_nn : ∀ k v, 0 ≤ R k v)
    (hstep : ∀ k, I (k + 1) = I k + (1 - c) • R k) (hR_eq : ∀ k, Matrix.l1Norm (R k) =
    (Fintype.card V : ℝ) * lam ^ k) (T t : ℕ) : Matrix.l1Norm (I (T + t) - I T) = (Fintype.card V
    : ℝ) * ((1 - c) / (1 - lam)) * (lam ^ T - lam ^ (T + t)) := by
  rw [l1Norm_reserved_increment_eq hc1 hR_nn hstep T t]
  have hsum : ∑ j ∈ Finset.range t, Matrix.l1Norm (R (T + j)) = (Fintype.card V : ℝ) * lam ^ T *
    ((1 - lam ^ t) / (1 - lam)) := by
    rw [Finset.sum_congr rfl fun j _ ↦ by rw [hR_eq (T + j), pow_add, ← mul_assoc],
      ← Finset.mul_sum, geom_sum_range_eq hlam1]
  rw [hsum, pow_add]; field_simp [sub_ne_zero.mpr hlam1.ne']
theorem l1Norm_sub_le_of_geom_residual_le (hlam0 : 0 ≤ lam) (hlam_c : lam ≤ c) (hc1 : c < 1)
    (hR_nn : ∀ k v, 0 ≤ R k v) (hstep : ∀ k, I (k + 1) = I k + (1 - c) • R k) (hR_le : ∀ k,
    Matrix.l1Norm (R k) ≤ (Fintype.card V : ℝ) * lam ^ k) (T t : ℕ) : Matrix.l1Norm (I (T + t) - I
    T) ≤ (1 - lam ^ t) * (Fintype.card V : ℝ) * lam ^ T ∧ (1 - lam ^ t) * (Fintype.card V : ℝ) *
    lam ^ T = (Fintype.card V : ℝ) * |lam ^ T - lam ^ (T + t)| := by
  have hlam1 : lam < 1 := hlam_c.trans_lt hc1
  refine ⟨?_, by rw [abs_of_nonneg (pow_sub_pow_add_nonneg hlam0 hlam1 T t), pow_add]; ring⟩
  rw [l1Norm_reserved_increment_eq hc1 hR_nn hstep T t]
  have hsum_le : ∑ j ∈ Finset.range t, Matrix.l1Norm (R (T + j)) ≤ (Fintype.card V : ℝ) * lam ^ T
    * ((1 - lam ^ t) / (1 - lam)) := by
    refine (Finset.sum_le_sum fun j _ ↦ ?_).trans_eq (by rw [← Finset.mul_sum, geom_sum_range_eq
      hlam1])
    simpa only [pow_add, mul_assoc] using hR_le (T + j)
  have hfrac_le : (1 - c) / (1 - lam) ≤ 1 := div_le_one_of_le₀ (by linarith) (sub_pos.mpr
    hlam1).le
  have hprod_nn : 0 ≤ (Fintype.card V : ℝ) * lam ^ T * (1 - lam ^ t) := mul_nonneg (mul_nonneg
    (Nat.cast_nonneg _) (pow_nonneg hlam0 T)) (sub_nonneg.mpr (pow_le_one₀ hlam0 hlam1.le))
  linarith [mul_le_mul_of_nonneg_left hsum_le (sub_pos.mpr hc1).le,
    mul_le_mul_of_nonneg_right hfrac_le hprod_nn,
    show (1 - c) * ((Fintype.card V : ℝ) * lam ^ T * ((1 - lam ^ t) / (1 - lam))) =
      ((1 - c) / (1 - lam)) * ((Fintype.card V : ℝ) * lam ^ T * (1 - lam ^ t)) by ring]
theorem relative_error_ratio_eq_of_geom_residual [Nonempty V] (hI0 : I 0 = 0) (hlam0 : 0 ≤ lam)
    (hlam1 : lam < 1) (hc1 : c < 1) (hR_nn : ∀ k v, 0 ≤ R k v) (hstep : ∀ k, I (k + 1) = I k + (1
    - c) • R k) (hR_eq : ∀ k, Matrix.l1Norm (R k) = (Fintype.card V : ℝ) * lam ^ k) (T t : ℕ) :
    Matrix.l1Norm (I (T + t) - I T) / Matrix.l1Norm (I (T + t)) =
      |lam ^ T - lam ^ (T + t)| / (1 - lam ^ (T + t)) := by
  have hnum := l1Norm_sub_eq_of_geom_residual hc1 hlam1 hR_nn hstep hR_eq T t
  have hden : Matrix.l1Norm (I (T + t)) = (Fintype.card V : ℝ) * ((1 - c) / (1 - lam)) * (1 - lam
    ^ (T + t)) := by
    simpa [hI0] using l1Norm_sub_eq_of_geom_residual hc1 hlam1 hR_nn hstep hR_eq 0 (T + t)
  have hK_pos : 0 < (Fintype.card V : ℝ) * ((1 - c) / (1 - lam)) := mul_pos (Nat.cast_pos.mpr
    Fintype.card_pos) (div_pos (sub_pos.mpr hc1) (sub_pos.mpr hlam1))
  rw [hnum, hden, mul_div_mul_left _ _ hK_pos.ne', abs_of_nonneg (pow_sub_pow_add_nonneg hlam0
    hlam1 T t)]
theorem tendsto_relative_error_of_geom_residual [Nonempty V] (hI0 : I 0 = 0) (hlam0 : 0 ≤ lam)
    (hlam1 : lam < 1) (hc1 : c < 1) (hR_nn : ∀ k v, 0 ≤ R k v) (hstep : ∀ k, I (k + 1) = I k + (1
    - c) • R k) (hR_eq : ∀ k, Matrix.l1Norm (R k) = (Fintype.card V : ℝ) * lam ^ k) (T : ℕ) :
    Tendsto (fun t : ℕ ↦ Matrix.l1Norm (I (T + t) - I T) / Matrix.l1Norm (I (T + t))) atTop (𝓝
    (lam ^ T)) := by
  simp_rw [relative_error_ratio_eq_of_geom_residual hI0 hlam0 hlam1 hc1 hR_nn hstep hR_eq]
  exact tendsto_geom_error_ratio hlam0 hlam1 T
theorem l1Norm_normalized_sub_le_two_mul_geom_ratio [Nonempty V] (hI0 : I 0 = 0) (hlam0 : 0 ≤ lam)
    (hlam1 : lam < 1) (hc1 : c < 1) (hR_nn : ∀ k v, 0 ≤ R k v) (hstep : ∀ k, I (k + 1) = I k + (1
    - c) • R k) (hR_eq : ∀ k, Matrix.l1Norm (R k) = (Fintype.card V : ℝ) * lam ^ k) {T : ℕ} (hT :
    1 ≤ T) (t : ℕ) : Matrix.l1Norm ((Matrix.l1Norm (I (T + t)))⁻¹ • I (T + t) - (Matrix.l1Norm (I
    T))⁻¹ • I T) ≤ 2 * (lam ^ T - lam ^ (T + t)) / (1 - lam ^ (T + t)) := by
  have hdiff_nn : ∀ k m v, 0 ≤ (I (k + m) - I k) v := fun k m v ↦ by
    rw [congr_fun (reserved_increment_eq_sum hstep k m) v, Finset.sum_apply]
    exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (sub_pos.mpr hc1).le (hR_nn (k + j) v)
  have hInonneg : ∀ m v, 0 ≤ I m v := fun m v ↦ by simpa [hI0] using hdiff_nn 0 m v
  let a := Matrix.l1Norm (I T); let b := Matrix.l1Norm (I (T + t))
  have ha_pos : 0 < a := by
    rw [show a = (Fintype.card V : ℝ) * ((1 - c) / (1 - lam)) * (1 - lam ^ T) by
      simpa [a, hI0] using l1Norm_sub_eq_of_geom_residual hc1 hlam1 hR_nn hstep hR_eq 0 T]
    have hpow_lt := (pow_le_pow_of_le_one hlam0 hlam1.le hT).trans_lt (by simpa using hlam1)
    exact mul_pos (mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (div_pos (sub_pos.mpr hc1)
      (sub_pos.mpr hlam1))) (sub_pos.mpr hpow_lt)
  have hb_sub_a : Matrix.l1Norm (I (T + t) - I T) = b - a := by
    rw [Matrix.l1Norm_eq_sum_of_nonneg (hdiff_nn T t)]
    simp only [Pi.sub_apply, Finset.sum_sub_distrib, ← Matrix.l1Norm_eq_sum_of_nonneg (hInonneg (T
      + t)), ← Matrix.l1Norm_eq_sum_of_nonneg (hInonneg T), a, b]
  have hab : a ≤ b := by linarith [Matrix.l1Norm_nonneg (I (T + t) - I T)]
  have hb_pos : 0 < b := ha_pos.trans_le hab
  have htri : Matrix.l1Norm (b⁻¹ • I (T + t) - a⁻¹ • I T) ≤ 2 * ((b - a) / b) := by
    rw [show b⁻¹ • I (T + t) - a⁻¹ • I T = b⁻¹ • (I (T + t) - I T) + (b⁻¹ - a⁻¹) • I T by
      ext v; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring]
    refine (Matrix.l1Norm_add_le _ _).trans_eq ?_
    rw [Matrix.l1Norm_smul, Matrix.l1Norm_smul, hb_sub_a, abs_of_pos (inv_pos.mpr hb_pos),
      abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (inv_anti₀ ha_pos hab))]
    field_simp [ha_pos.ne', hb_pos.ne']; ring
  have hrat := relative_error_ratio_eq_of_geom_residual hI0 hlam0 hlam1 hc1 hR_nn hstep hR_eq T t
  rw [hb_sub_a, abs_of_nonneg (pow_sub_pow_add_nonneg hlam0 hlam1 T t)] at hrat
  exact htri.trans_eq (by rw [hrat, mul_div_assoc])
end RelativeError
theorem not_tendsto_geom_error_ratio_of_pow_lt {lam ξ : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) {T
    : ℕ} (hlt : lam ^ T < ξ) : ¬ Tendsto (fun t : ℕ ↦ |lam ^ T - lam ^ (T + t)| / (1 - lam ^ (T +
    t))) atTop (𝓝 ξ) := fun hξ ↦ hlt.ne (tendsto_nhds_unique (tendsto_geom_error_ratio hlam0 hlam1
    T) hξ)
/-- Counterexample on `finThreeTailCycleDigraph` (`c = λ = 1 / 2`, `T = 2`, `ξ = 1 / 2 > 1 / 4`):
`‖syncResidual D c t‖₁ = 3 (1 / 2)^t` holds with equality, the unnormalized relative error tends
to `1 / 4` (equal to the middle limit `1 / 4`), and the middle limit is not `ξ = 1 / 2`. -/
theorem counterexample_relative_error_limit_eq_pow :
    let D := finThreeTailCycleDigraph; let c : ℝ := 1 / 2; let ξ : ℝ := 1 / 2
    (∀ t : ℕ, Matrix.l1Norm (syncResidual D c t) = 3 * c ^ t) ∧ (Fintype.card (Fin 3) : ℝ) * c ^ 2
      < (Fintype.card (Fin 3) : ℝ) * ξ ∧ Tendsto (fun t : ℕ ↦ Matrix.l1Norm (syncReserved D c (2 +
      t) - syncReserved D c 2) / Matrix.l1Norm (syncReserved D c (2 + t))) atTop (𝓝 (1 / 4 : ℝ)) ∧
      Tendsto (fun t : ℕ ↦ |c ^ 2 - c ^ (2 + t)| / (1 - c ^ (2 + t))) atTop (𝓝 (1 / 4 : ℝ)) ∧ ¬
      Tendsto (fun t : ℕ ↦ |c ^ 2 - c ^ (2 + t)| / (1 - c ^ (2 + t))) atTop (𝓝 ξ) := by
  classical
  intro D c ξ
  have hl1 : ∀ t : ℕ, Matrix.l1Norm (syncResidual D c t) = (Fintype.card (Fin 3) : ℝ) * c ^ t :=
    fun t ↦ by
      simpa using (activeNonDanglingRatio_finThreeTailCycle_empty (c := c) (by norm_num) t).2
  have hq : c ^ 2 = (1 / 4 : ℝ) := by norm_num [c]
  exact ⟨fun t ↦ by simpa using hl1 t, by norm_num [c, ξ],
    hq ▸ tendsto_relative_error_of_geom_residual (syncReserved_zero D c) (by norm_num) (by
      norm_num) (by norm_num) (syncResidual_nonneg D (by norm_num)) (syncReserved_succ D c) hl1 2,
      hq ▸ tendsto_geom_error_ratio (by norm_num) (by norm_num) 2,
    not_tendsto_geom_error_ratio_of_pow_lt (by norm_num) (by norm_num) (by norm_num [c, ξ])⟩
/-! ### 4. Computation amount, synchronous dangling-mass decomposition, and Counterexamples 4–5 -/
section WorkAndDangling
theorem mem_sources_not_isSink_and_ne_of_isSink {V : Type*} {D : Digraph V} {d u : V} (hd :
    D.IsSink d) (hud : D.Adj u d) : ¬ D.IsSink u ∧ u ≠ d := ⟨fun hu ↦ D.isSink_iff.mp hu d hud,
    fun h ↦ D.isSink_iff.mp hd d (h ▸ hud)⟩
variable {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V)
/-- Per-iteration arithmetic work `∑_{v ∈ V \ U} (outDegree v + 1)` outside converged set `U`. -/
noncomputable def iterWork (U : Finset V) : ℕ := ∑ v ∈ Finset.univ \ U, (D.outDegree v + 1)
theorem iterWork_def (U : Finset V) :
    iterWork D U = ∑ v ∈ Finset.univ \ U, (D.outDegree v + 1) := by rfl
@[simp] theorem iterWork_empty : iterWork D ∅ = D.arcCount + Fintype.card V := by
  rw [iterWork_def, Finset.sdiff_empty, Finset.sum_add_distrib, D.sum_outDegree_eq_arcCount]; simp
@[simp] theorem iterWork_univ : iterWork D Finset.univ = 0 := by simp [iterWork_def]
theorem iterWork_anti {U₁ U₂ : Finset V} (h : U₁ ⊆ U₂) : iterWork D U₂ ≤ iterWork D U₁ :=
    Finset.sum_le_sum_of_subset (Finset.sdiff_subset_sdiff Subset.rfl h)
theorem iterWork_antitone_of_monotone {U : ℕ → Finset V} (hU : Monotone U) : Antitone (fun t : ℕ ↦
    iterWork D (U t)) := fun _ _ hab ↦ iterWork_anti D (hU hab)
/-- Per-step work contraction ratio `iterWork D (U (t + 1)) / iterWork D (U t)`. -/
noncomputable def workRatio (U : ℕ → Finset V) (t : ℕ) : ℝ := (iterWork D (U (t + 1)) : ℝ) /
    (iterWork D (U t) : ℝ)
theorem workRatio_def (U : ℕ → Finset V) (t : ℕ) :
    workRatio D U t = (iterWork D (U (t + 1)) : ℝ) / (iterWork D (U t) : ℝ) := by rfl
theorem workRatio_nonneg (U : ℕ → Finset V) (t : ℕ) : 0 ≤ workRatio D U t := div_nonneg
    (Nat.cast_nonneg _) (Nat.cast_nonneg _)
theorem workRatio_le_one_of_monotone {U : ℕ → Finset V} (hU : Monotone U) (t : ℕ) : workRatio D U
    t ≤ 1 := by
  rw [workRatio_def]
  exact div_le_one_of_le₀ (Nat.cast_le.mpr (iterWork_anti D (hU (Nat.le_succ t))))
    (Nat.cast_nonneg _)
/-- Total arithmetic work `∑_{t=0}^T iterWork D (U t)` accumulated through round `T`. -/
noncomputable def totalWork (U : ℕ → Finset V) (T : ℕ) : ℕ := ∑ t ∈ Finset.range (T + 1), iterWork
    D (U t)
theorem totalWork_def (U : ℕ → Finset V) (T : ℕ) :
    totalWork D U T = ∑ t ∈ Finset.range (T + 1), iterWork D (U t) := by rfl
@[simp] theorem totalWork_zero (U : ℕ → Finset V) : totalWork D U 0 = iterWork D (U 0) := by
  simp [totalWork_def]
@[simp] theorem totalWork_succ (U : ℕ → Finset V) (T : ℕ) : totalWork D U (T + 1) = totalWork D U
    T + iterWork D (U (T + 1)) := by
  rw [totalWork_def, Finset.sum_range_succ, ← totalWork_def]
theorem sum_iterWork_le_geom {U : ℕ → Finset V} (hU0 : U 0 = ∅) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β <
    1) (T : ℕ) (hstep : ∀ t < T, (iterWork D (U (t + 1)) : ℝ) ≤ β * (iterWork D (U t) : ℝ)) : ∑ t
    ∈ Finset.range (T + 1), (iterWork D (U t) : ℝ) ≤ (D.arcCount + Fintype.card V : ℝ) * (1 - β ^
    (T + 1)) / (1 - β) := by
  have hbound : ∀ t ≤ T, (iterWork D (U t) : ℝ) ≤
      (D.arcCount + Fintype.card V : ℝ) * β ^ t := fun t ↦ by
    induction t with
    | zero => intro _; rw [hU0, iterWork_empty]; simp
    | succ k ih =>
      intro hkT; have hk : k < T := Nat.lt_of_succ_le hkT
      exact (hstep k hk).trans ((mul_le_mul_of_nonneg_left (ih hk.le) hβ0).trans_eq
        (by rw [pow_succ]; ring))
  refine (Finset.sum_le_sum fun t ht ↦ hbound t (Nat.lt_succ_iff.mp (Finset.mem_range.mp
    ht))).trans_eq ?_
  rw [← Finset.mul_sum, geom_sum_range_eq hβ1 (T + 1), mul_div_assoc]
theorem sum_iterWork_lt_div_one_sub [Nonempty V] {U : ℕ → Finset V} (hU0 : U 0 = ∅) {β : ℝ} (hβ0 :
    0 < β) (hβ1 : β < 1) (T : ℕ) (hstep : ∀ t < T, (iterWork D (U (t + 1)) : ℝ) ≤ β * (iterWork D
    (U t) : ℝ)) : ∑ t ∈ Finset.range (T + 1), (iterWork D (U t) : ℝ) < (D.arcCount + Fintype.card
    V : ℝ) / (1 - β) := by
  refine (sum_iterWork_le_geom D hU0 hβ0.le hβ1 T hstep).trans_lt ?_
  have hmn : 0 < (D.arcCount + Fintype.card V : ℝ) := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _)
    (Nat.cast_pos.mpr Fintype.card_pos)
  exact div_lt_div_of_pos_right (by nlinarith [pow_pos hβ0 (T + 1)]) (sub_pos.mpr hβ1)
section InNeighborDecomp
variable [DecidableRel D.Adj]
theorem syncResidual_succ_apply_eq_sum_inNeighbors (c : ℝ) (t : ℕ) (v : V) : syncResidual D c (t +
    1) v = ∑ u ∈ Finset.univ.filter (fun u ↦ D.Adj u v), (c / (D.outDegree u : ℝ)) * syncResidual
    D c t u := by
  rw [syncResidual_succ, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, Matrix.mulVec,
    dotProduct, Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  by_cases huv : D.Adj u v
  · rw [ite_eq_left_iff.mpr fun hn ↦ absurd huv hn, probTransMatrix_apply_of_adj huv]; ring
  · rw [ite_eq_right_iff.mpr fun ha ↦ absurd ha huv, probTransMatrix_apply_of_not_adj huv,
      zero_mul, mul_zero]
theorem sum_range_succ_syncResidual_eq (c : ℝ) (T : ℕ) (v : V) : ∑ t ∈ Finset.range (T + 1),
    syncResidual D c t v = 1 + ∑ u ∈ Finset.univ.filter (fun u ↦ D.Adj u v), (c / (D.outDegree u :
    ℝ)) * ∑ t ∈ Finset.range T, syncResidual D c t u := by
  rw [Finset.sum_range_succ', syncResidual_zero, Pi.one_apply, add_comm]; congr 1
  rw [Finset.sum_congr rfl fun t _ ↦ syncResidual_succ_apply_eq_sum_inNeighbors D c t v,
    Finset.sum_comm]; simp_rw [← Finset.mul_sum]
theorem tsum_syncResidual_eq {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) (v : V) : ∑' t : ℕ, syncResidual
    D c t v = 1 + ∑ u ∈ Finset.univ.filter (fun u ↦ D.Adj u v), (c / (D.outDegree u : ℝ)) * ∑' t :
    ℕ, syncResidual D c t u := by
  have hhas : ∀ w : V, HasSum (fun t : ℕ ↦ syncResidual D c t w)
      (∑' t : ℕ, syncResidual D c t w) := fun w ↦ by
    have hw := Pi.hasSum.mp (hasSum_pow_smul_probTransMatrix_mulVec D hc0 hc1 (1 : V → ℝ)) w
    simpa only [syncResidual_apply, hw.tsum_eq] using hw
  have hlhs := (hhas v).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hrhs := (tendsto_const_nhds (x := (1 : ℝ))).add <| tendsto_sum_finset (Finset.univ.filter
    fun u ↦ D.Adj u v) fun u _ ↦
      (hhas u).tendsto_sum_nat.const_mul (c / (D.outDegree u : ℝ))
  simp_rw [Function.comp_def, sum_range_succ_syncResidual_eq] at hlhs
  exact tendsto_nhds_unique hlhs hrhs
end InNeighborDecomp
/-- Number of dangling-target push operations saved in one round outside converged set `U`. -/
noncomputable def savedDanglingPushesIter (U : Finset V) : ℕ := ∑ v ∈ danglingActiveSet D U,
    D.inDegree v
theorem savedDanglingPushesIter_def (U : Finset V) :
    savedDanglingPushesIter D U = ∑ v ∈ danglingActiveSet D U, D.inDegree v := by rfl
@[simp] theorem savedDanglingPushesIter_empty [DecidablePred D.IsSink] :
    savedDanglingPushesIter D ∅ = ∑ v ∈ Finset.univ.filter D.IsSink, D.inDegree v := by
  simp [savedDanglingPushesIter_def, danglingActiveSet_def]
@[simp] theorem savedDanglingPushesIter_univ : savedDanglingPushesIter D Finset.univ = 0 := by
  classical simp [savedDanglingPushesIter_def, danglingActiveSet_def]
theorem savedDanglingPushesIter_anti {U₁ U₂ : Finset V} (h : U₁ ⊆ U₂) : savedDanglingPushesIter D
    U₂ ≤ savedDanglingPushesIter D U₁ := by
  classical
  simp only [savedDanglingPushesIter_def, danglingActiveSet_def]
  exact Finset.sum_le_sum_of_subset (Finset.sdiff_subset_sdiff Subset.rfl h)
/-- Total number of dangling-target push operations saved across rounds `0, ..., T`. -/
noncomputable def savedDanglingPushesTotal (U : ℕ → Finset V) (T : ℕ) : ℕ := ∑ t ∈ Finset.range (T
    + 1), savedDanglingPushesIter D (U t)
theorem savedDanglingPushesTotal_def (U : ℕ → Finset V) (T : ℕ) :
    savedDanglingPushesTotal D U T =
      ∑ t ∈ Finset.range (T + 1), savedDanglingPushesIter D (U t) := by rfl
@[simp] theorem savedDanglingPushesTotal_zero (U : ℕ → Finset V) : savedDanglingPushesTotal D U 0
    = savedDanglingPushesIter D (U 0) := by
  simp [savedDanglingPushesTotal_def]
@[simp] theorem savedDanglingPushesTotal_succ (U : ℕ → Finset V) (T : ℕ) :
    savedDanglingPushesTotal D U (T + 1) = savedDanglingPushesTotal D U T +
    savedDanglingPushesIter D (U (T + 1)) := by
  rw [savedDanglingPushesTotal_def, Finset.sum_range_succ, ← savedDanglingPushesTotal_def]
end WorkAndDangling
/-- Counterexample on `finThreeWitnessDigraph` (`U = peeledSourcesFinset D`, work `5, 3, 1, 0`):
at `T = 1` with `β = 3 / 5`, `∑_{t=0}^1 m(t) = 8 > 5 = (m + n)(1 - β^1)/(1 - β)`; at `T = 2` with
`β₁ = 1 / 3` (`t ≥ 1`), `∑_{t=0}^2 m(t) = 9 > 65 / 9 = (m + n)(1 - β₁^3)/(1 - β₁)`. -/
theorem counterexample_work_geom_exponent_and_index :
    let D := finThreeWitnessDigraph; let U := peeledSourcesFinset D
    U 0 = ∅ ∧ Monotone U ∧ iterWork D (U 0) = 5 ∧ iterWork D (U 1) = 3 ∧ iterWork D (U 2) = 1 ∧
      iterWork D (U 3) = 0 ∧ (∑ t ∈ Finset.range 2, (iterWork D (U t) : ℝ)) > (D.arcCount +
      Fintype.card (Fin 3) : ℝ) * (1 - (3 / 5 : ℝ) ^ 1) / (1 - 3 / 5) ∧ (∀ t ∈ Finset.Icc 1 2,
      workRatio D U t ≤ 1 / 3) ∧ (∑ t ∈ Finset.range 3, (iterWork D (U t) : ℝ)) > (D.arcCount +
      Fintype.card (Fin 3) : ℝ) * (1 - (1 / 3 : ℝ) ^ 3) / (1 - 1 / 3) := by
  intro D U; have harc : D.arcCount = 2 := by rw [D.arcCount_eq_card_filter]; decide
  have hU0 : U 0 = ∅ := peeledSourcesFinset_zero D
  have hU1 : U 1 = {0} := by
    ext v; rw [mem_peeledSourcesFinset_iff, mem_peeledSources_one_iff, isUnreferencedVertex_iff,
      D.isSource_iff]; revert v; decide
  have hU2 : U 2 = {0, 1} := by
    have hmem1 : ∀ u : Fin 3, u ∈ peeledSources D 1 ↔ u = 0 := fun u ↦ by
      rw [← mem_peeledSourcesFinset_iff]; change u ∈ U 1 ↔ u = 0; rw [hU1, Finset.mem_singleton]
    ext v; change v ∈ peeledSourcesFinset D (1 + 1) ↔ v ∈ ({0, 1} : Finset (Fin 3))
    simp only [mem_peeledSourcesFinset_iff, mem_peeledSources_succ_iff, hmem1]; revert v; decide
  have hU3 : U 3 = Finset.univ := by
    ext v; rw [mem_peeledSourcesFinset_iff]; simpa [Fintype.card_fin] using
      Set.eq_univ_iff_forall.mp (peeledSources_card_eq_univ_of_isAcyclic (D := D)
      finThreeWitnessDigraph_properties.2.1) v
  have hw0 : iterWork D (U 0) = 5 := by rw [hU0, iterWork_empty, harc]; decide
  have hw1 : iterWork D (U 1) = 3 := by
    rw [hU1, iterWork_def, show Finset.univ \ ({0} : Finset (Fin 3)) = {1, 2} by decide]
    simp [D, outDegree_finThreeWitness]
  have hw2 : iterWork D (U 2) = 1 := by
    rw [hU2, iterWork_def, show Finset.univ \ ({0, 1} : Finset (Fin 3)) = {2} by decide]
    simp [D, outDegree_finThreeWitness]
  have hw3 : iterWork D (U 3) = 0 := by rw [hU3, iterWork_univ]
  refine ⟨hU0, peeledSourcesFinset_mono D, hw0, hw1, hw2, hw3,
    by rw [Finset.sum_range_succ, Finset.sum_range_one, hw0, hw1, harc]; norm_num, fun t ht ↦ ?_,
    by rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, hw0, hw1, hw2,
      harc]; norm_num⟩
  rw [Finset.mem_Icc] at ht
  rcases (show t = 1 ∨ t = 2 by omega) with rfl | rfl <;> simp [workRatio_def, hw1, hw2, hw3]
/-- Counterexample on `finThreeWitnessDigraph` at dangling vertex `d = 2` (`D.IsSink 2`) with
`c = 1 / 2` and `T ≥ 2`: `∑_{t=0}^T syncResidual D c t 2 = 7 / 4`, whereas the unshifted incoming
sum without initial mass `+ 1` equals `3 / 4 ≠ 7 / 4`. -/
theorem counterexample_dangling_sum_missing_initial_one {T : ℕ} (hT : 2 ≤ T) :
    let D := finThreeWitnessDigraph; let c : ℝ := 1 / 2
    D.IsSink 2 ∧ (∑ t ∈ Finset.range (T + 1), syncResidual D c t 2 = 7 / 4) ∧ (∑ u ∈
      Finset.univ.filter (fun u ↦ D.Adj u 2), (c / (D.outDegree u : ℝ)) * ∑ t ∈ Finset.range (T +
      1), syncResidual D c t u = 3 / 4) ∧ (∑ t ∈ Finset.range (T + 1), syncResidual D c t 2 ≠ ∑ u
      ∈ Finset.univ.filter (fun u ↦ D.Adj u 2), (c / (D.outDegree u : ℝ)) * ∑ t ∈ Finset.range (T
      + 1), syncResidual D c t u) := by
  intro D c; obtain ⟨h0, h1, h2, h3⟩ := syncResidual_finThreeWitness c
  have hd2 : D.IsSink 2 := isDanglingVertex_iff.mp finThreeWitnessDigraph_properties.2.2.2.2.2.2.1
  have hsum_v : ∀ v : Fin 3, ∑ t ∈ Finset.range (T + 1), syncResidual D c t v =
      ∑ t ∈ Finset.range 3, syncResidual D c t v := fun v ↦
    (Finset.sum_subset (Finset.range_mono (by omega)) fun t _ ht3 ↦ by
      rw [h3 t (by simp only [Finset.mem_range, not_lt] at ht3; exact ht3), Pi.zero_apply]).symm
  have hlhs : ∑ t ∈ Finset.range (T + 1), syncResidual D c t 2 = 7 / 4 := by
    rw [hsum_v 2, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, h0, h1, h2]
    norm_num [c]
  have hrhs : ∑ u ∈ Finset.univ.filter (fun u ↦ D.Adj u 2), (c / (D.outDegree u : ℝ)) * ∑ t ∈
      Finset.range (T + 1), syncResidual D c t u = 3 / 4 := by
    rw [show Finset.univ.filter (fun u : Fin 3 ↦ D.Adj u 2) = {1} by decide, Finset.sum_singleton,
      outDegree_finThreeWitness, hsum_v 1, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one, h0, h1, h2]; norm_num [c]
  exact ⟨hd2, hlhs, hrhs, by rw [hlhs, hrhs]; norm_num⟩
end Papers.arxiv_2302_03245
