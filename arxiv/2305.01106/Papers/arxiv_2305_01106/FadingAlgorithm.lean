module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahdi Khojastehnia, Ioannis Lambadaris,
   Ramy H Gohary, Sergey Loyka, "Optimal Power Assignment for MIMO Channels Under Joint Total
   and Per-Group Power Constraints", arXiv:2305.01106 (v1), https://arxiv.org/abs/2305.01106v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.SchurConcave
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Papers.arxiv_2305_01106.Defs

import Mathlib.Analysis.Convex.Birkhoff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Convex.PermutationOrbit

/-!
# Algorithm 1, Majorization Lemma 2, and Schur-Concave Optimality

This module formalizes doubly stochastic block-averaging majorization, the active-to-inactive
power-transfer majorization inequality (Appendix C Lemma 2), the
iterative group-filtering optimal power assignment (Section IV Algorithm 1,
both in batch form `algoLoop` and in exact sequential `For`-loop form `algoLoopSeq`, with
order-independent confluence `algoLoopSeq_eq_inactiveGroups`), complete Regime A / Regime B
characterization, and general Schur-concave optimality under joint total power constraints (TPC)
and per-group power constraints (PGPC) on canonical `TauCeti.MajorizedBy` and
`TauCeti.IsSchurConcaveOn`, from Khojastehnia, Lambadaris, Gohary, and Loyka
(`arXiv:2305.01106v1`), under standard Lean axioms.

## Main declarations

* **Block-Averaging & Appendix C Lemma 2**:
  `majorizedBy_mulVec_of_mem_doublyStochastic`, `uniformPower`, `majorizedBy_uniformPower`,
  `AntennaGroupPartition.pooledBlock`, `AntennaGroupPartition.pooledMatrix`,
  `AntennaGroupPartition.pooledAvg`, `AntennaGroupPartition.majorizedBy_pooledAvg`,
  `perturbedVec`, `sum_perturbedVec_eq`, `majorizedBy_perturbedVec`,
  `majorizedBy_sorted_perturbedVec`.
* **Section IV Algorithm 1 (Batch & Sequential `For`-Loop) & Regimes**:
  `AntennaGroupPartition.groupAvgPower`, `AntennaGroupPartition.remAntennas`,
  `AntennaGroupPartition.remPower`, `AntennaGroupPartition.remAvgPower`,
  `AntennaGroupPartition.activeStepGroups`, `AntennaGroupPartition.remAvgPower_le_sdiff`,
  `AntennaGroupPartition.algoLoop`, `AntennaGroupPartition.inactiveGroups`,
  `AntennaGroupPartition.activeGroups`, `AntennaGroupPartition.fadingOPA`,
  `AntennaGroupPartition.fadingOptimalCov`,
  `AntennaGroupPartition.algoForStep`, `AntennaGroupPartition.algoForPass`,
  `AntennaGroupPartition.algoLoopSeq`, `AntennaGroupPartition.algoLoopSeq_eq_inactiveGroups`,
  `AntennaGroupPartition.algoLoopSeq_finRange_eq_inactiveGroups`,
  `AntennaGroupPartition.inactiveGroups_eq_empty_of_sum_le`,
  `AntennaGroupPartition.inactiveGroups_nonempty_iff`,
  `AntennaGroupPartition.fadingOPA_mem_feasiblePowerSet`,
  `AntennaGroupPartition.fadingOptimalCov_mem_feasibleCovSet`,
  `AntennaGroupPartition.fadingOPA_eq_uniform_of_le_groupAvgPower`.
* **General Schur-Concave Optimality (Appendix C & Special Cases 1–2)**:
  `AntennaGroupPartition.fadingOPAPerturbed`,
  `AntennaGroupPartition.majorizedBy_fadingOPA_fadingOPAPerturbed`,
  `isMaxOn_fadingOPA_of_isSchurConcaveOn_mono`,
  `isMaxOn_tpcPowerSet_uniformPower_of_isSchurConcaveOn_mono`,
  `isMaxOn_pgpcPowerSet_groupAvgPower_of_isSchurConcaveOn_mono`.

## Source correspondence

- Section IV Algorithm 1 (`\label{algorithm.OPA}`, lines 265–301):
  `AntennaGroupPartition.algoLoop`, `AntennaGroupPartition.algoForStep`,
  `AntennaGroupPartition.algoForPass`, `AntennaGroupPartition.algoLoopSeq`,
  `AntennaGroupPartition.algoLoopSeq_eq_inactiveGroups`, `AntennaGroupPartition.fadingOPA`.
- Section IV Special Cases 1 & 2 (`\label{eq.special1}`, lines 314–327):
  `AntennaGroupPartition.fadingOPA_eq_uniform_of_le_groupAvgPower`,
  `AntennaGroupPartition.fadingOPA_eq_groupAvgPower_of_sum_le`,
  `isMaxOn_tpcPowerSet_uniformPower_of_isSchurConcaveOn_mono`,
  `isMaxOn_pgpcPowerSet_groupAvgPower_of_isSchurConcaveOn_mono`.
- Appendix C Lemma 2 (`\label{lemma.majorization}`, lines 599–669):
  `majorizedBy_perturbedVec`, `majorizedBy_sorted_perturbedVec`,
  `AntennaGroupPartition.majorizedBy_fadingOPA_fadingOPAPerturbed`,
  `isMaxOn_fadingOPA_of_isSchurConcaveOn_mono`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for Section III errata.
-/

public section

noncomputable section

open Finset Function Matrix Set
open scoped BigOperators ComplexOrder Matrix

namespace Papers.arxiv_2305_01106

/-! ### 1. Doubly Stochastic Block-Averaging and Appendix C Lemma 2 -/

/-- Multiplying a real vector `v : Fin m → ℝ` by any doubly stochastic matrix `W` produces a
vector majorized by `v` (`W *ᵥ v ≺ v`). -/
theorem majorizedBy_mulVec_of_mem_doublyStochastic {m : ℕ}
    {W : Matrix (Fin m) (Fin m) ℝ} (hW : W ∈ doublyStochastic ℝ (Fin m)) (v : Fin m → ℝ) :
    TauCeti.MajorizedBy (W *ᵥ v) v := by
  have hmem : W *ᵥ v ∈ convexHull ℝ (Set.range fun σ : Equiv.Perm (Fin m) ↦ v ∘ σ) :=
    Matrix.mulVec_mem_convexHull_range_comp_perm hW v
  have hrange : (Set.range fun σ : Equiv.Perm (Fin m) ↦ v ∘ σ) =
      Set.range fun σ : Equiv.Perm (Fin m) ↦ TauCeti.decSort v ∘ σ := by
    ext u; simp only [Set.mem_range, TauCeti.decSort_eq_comp_sortDesc, Function.comp_assoc]
    exact ⟨fun ⟨σ, hσ⟩ ↦ ⟨(Tuple.sortDesc v).symm * σ, by ext i; simpa using congrFun hσ i⟩,
      fun ⟨σ, hσ⟩ ↦ ⟨Tuple.sortDesc v * σ, hσ⟩⟩
  rw [hrange, TauCeti.mem_convexHull_range_comp_perm_iff (TauCeti.decSort_antitone v)] at hmem
  rw [TauCeti.majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq, TauCeti.weaklySubmajorizedBy_iff]
  refine ⟨fun k ↦ ?_, by rw [hmem.2, TauCeti.sum_decSort]⟩
  rw [TauCeti.decSort_eq_comp_sortDesc (W *ᵥ v)]; exact hmem.1 k

/-- Uniform power allocation `p_i = P / m` across `m` transmit antennas. -/
def uniformPower (m : ℕ) (P : ℝ) : Fin m → ℝ := fun _ ↦ P / (m : ℝ)

theorem uniformPower_def (m : ℕ) (P : ℝ) : uniformPower m P = fun _ ↦ P / (m : ℝ) := by rfl

@[simp, grind =]
theorem uniformPower_apply (m : ℕ) (P : ℝ) (i : Fin m) :
    uniformPower m P i = P / (m : ℝ) := by rfl

theorem uniformPower_nonneg {m : ℕ} {P : ℝ} (hP : 0 ≤ P) (i : Fin m) :
    0 ≤ uniformPower m P i := div_nonneg hP (Nat.cast_nonneg m)

theorem sum_uniformPower {m : ℕ} (hm : 0 < m) (P : ℝ) :
    (∑ i : Fin m, uniformPower m P i) = P := by
  simp [uniformPower_apply, mul_div_cancel₀ P (Nat.cast_ne_zero.mpr hm.ne')]

theorem uniformPower_mono {m : ℕ} {P₁ P₂ : ℝ} (h : P₁ ≤ P₂) :
    uniformPower m P₁ ≤ uniformPower m P₂ := fun _ ↦
  div_le_div_of_nonneg_right h (Nat.cast_nonneg m)

/-- The uniform average vector `fun _ ↦ (∑ i, v i) / m` is majorized by `v`. -/
theorem majorizedBy_uniformPower {m : ℕ} (v : Fin m → ℝ) :
    TauCeti.MajorizedBy (uniformPower m (∑ i : Fin m, v i)) v := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [Subsingleton.elim (uniformPower 0 (∑ i : Fin 0, v i)) v]
    exact TauCeti.MajorizedBy.refl v
  · let W : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun _ _ ↦ (m : ℝ)⁻¹
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hW : W ∈ doublyStochastic ℝ (Fin m) := by
      rw [mem_doublyStochastic_iff_sum]
      exact ⟨fun _ _ ↦ inv_nonneg.mpr hm_pos.le,
        fun _ ↦ by simp [W, mul_inv_cancel₀ hm_pos.ne'],
        fun _ ↦ by simp [W, mul_inv_cancel₀ hm_pos.ne']⟩
    have hmul : W *ᵥ v = uniformPower m (∑ i : Fin m, v i) := by
      ext i; simp [W, mulVec, dotProduct, uniformPower_apply, ← Finset.mul_sum, div_eq_inv_mul]
    rw [← hmul]; exact majorizedBy_mulVec_of_mem_doublyStochastic hW v

namespace AntennaGroupPartition
variable {m s : ℕ} (cfg : AntennaGroupPartition m s)

theorem mem_biUnion_groups_iff {J : Finset (Fin s)} {i : Fin m} :
    i ∈ J.biUnion cfg.groups ↔ cfg.groupOf i ∈ J := by
  rw [Finset.mem_biUnion]
  exact ⟨fun ⟨j, hj, hi⟩ ↦ cfg.groupOf_eq_iff.mpr hi ▸ hj,
    fun h ↦ ⟨cfg.groupOf i, h, cfg.mem_groups_groupOf i⟩⟩

/-- The pooled block of antenna `i` with respect to a subset of pooled groups `J`: if `i` belongs
to a group in `J`, its block is the union `⋃_{j ∈ J} I(j)`; otherwise its block is its own group
`I(groupOf i)`. -/
def pooledBlock (J : Finset (Fin s)) (i : Fin m) : Finset (Fin m) :=
  if cfg.groupOf i ∈ J then J.biUnion cfg.groups else cfg.groups (cfg.groupOf i)

theorem mem_pooledBlock_iff (J : Finset (Fin s)) (i k : Fin m) :
    k ∈ cfg.pooledBlock J i ↔
      (cfg.groupOf i ∈ J ∧ cfg.groupOf k ∈ J) ∨ cfg.groupOf k = cfg.groupOf i := by
  dsimp only [pooledBlock]; split_ifs with hi
  · simp only [cfg.mem_biUnion_groups_iff, hi, true_and]
    exact ⟨Or.inl, fun h ↦ h.elim id fun hEq ↦ hEq.symm ▸ hi⟩
  · simp only [← cfg.groupOf_eq_iff, hi, false_and, false_or]

@[simp]
theorem mem_pooledBlock_self (J : Finset (Fin s)) (i : Fin m) :
    i ∈ cfg.pooledBlock J i := (cfg.mem_pooledBlock_iff J i i).mpr (Or.inr rfl)

theorem pooledBlock_nonempty (J : Finset (Fin s)) (i : Fin m) :
    (cfg.pooledBlock J i).Nonempty := ⟨i, cfg.mem_pooledBlock_self J i⟩

theorem pooledBlock_card_pos (J : Finset (Fin s)) (i : Fin m) :
    0 < (cfg.pooledBlock J i).card := (cfg.pooledBlock_nonempty J i).card_pos

theorem pooledBlock_card_cast_pos (J : Finset (Fin s)) (i : Fin m) :
    0 < ((cfg.pooledBlock J i).card : ℝ) := Nat.cast_pos.mpr (cfg.pooledBlock_card_pos J i)

theorem mem_pooledBlock_comm (J : Finset (Fin s)) (i k : Fin m) :
    k ∈ cfg.pooledBlock J i ↔ i ∈ cfg.pooledBlock J k := by
  rw [cfg.mem_pooledBlock_iff, cfg.mem_pooledBlock_iff]; tauto

theorem pooledBlock_eq_of_mem (J : Finset (Fin s)) {i k : Fin m}
    (hk : k ∈ cfg.pooledBlock J i) : cfg.pooledBlock J k = cfg.pooledBlock J i := by
  rcases (cfg.mem_pooledBlock_iff J i k).mp hk with ⟨hiJ, hkJ⟩ | hEq <;> simp [pooledBlock, *]

theorem mem_pooledBlock_iff_pooledBlock_eq (J : Finset (Fin s)) (i k : Fin m) :
    k ∈ cfg.pooledBlock J i ↔ cfg.pooledBlock J k = cfg.pooledBlock J i :=
  ⟨cfg.pooledBlock_eq_of_mem J, fun h ↦ h ▸ cfg.mem_pooledBlock_self J k⟩

/-- The doubly stochastic block-averaging matrix associated with `cfg.pooledBlock J`. -/
def pooledMatrix (J : Finset (Fin s)) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i k ↦
    if k ∈ cfg.pooledBlock J i then ((cfg.pooledBlock J i).card : ℝ)⁻¹ else 0

theorem pooledMatrix_symm (J : Finset (Fin s)) (i k : Fin m) :
    cfg.pooledMatrix J i k = cfg.pooledMatrix J k i := by
  dsimp only [pooledMatrix, Matrix.of_apply]; split_ifs with h h' h'
  · rw [cfg.pooledBlock_eq_of_mem J h]
  · exact absurd ((cfg.mem_pooledBlock_comm J i k).mp h) h'
  · exact absurd ((cfg.mem_pooledBlock_comm J i k).mpr h') h
  · rfl

theorem pooledMatrix_mem_doublyStochastic (J : Finset (Fin s)) :
    cfg.pooledMatrix J ∈ doublyStochastic ℝ (Fin m) := by
  have hrow : ∀ i : Fin m, ∑ k : Fin m, cfg.pooledMatrix J i k = 1 := fun i ↦ by
    dsimp only [pooledMatrix, Matrix.of_apply]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
      nsmul_eq_mul, mul_inv_cancel₀ (cfg.pooledBlock_card_cast_pos J i).ne']
  rw [mem_doublyStochastic_iff_sum]
  refine ⟨fun i k ↦ ?_, hrow, fun k ↦ by simp_rw [cfg.pooledMatrix_symm J _ k]; exact hrow k⟩
  dsimp only [pooledMatrix, Matrix.of_apply]; split_ifs
  · exact inv_nonneg.mpr (cfg.pooledBlock_card_cast_pos J i).le
  · exact le_rfl

/-- Block-averaged power allocation averaging `q` within each active group `u ∉ J` and across the
union of inactive groups `⋃_{j ∈ J} I(j)`. -/
def pooledAvg (J : Finset (Fin s)) (q : Fin m → ℝ) (i : Fin m) : ℝ :=
  (∑ k ∈ cfg.pooledBlock J i, q k) / ((cfg.pooledBlock J i).card : ℝ)

theorem pooledAvg_def (J : Finset (Fin s)) (q : Fin m → ℝ) (i : Fin m) :
    cfg.pooledAvg J q i =
      (∑ k ∈ cfg.pooledBlock J i, q k) / ((cfg.pooledBlock J i).card : ℝ) := by rfl

theorem pooledAvg_eq_mulVec (J : Finset (Fin s)) (q : Fin m → ℝ) :
    cfg.pooledAvg J q = cfg.pooledMatrix J *ᵥ q := by
  ext i
  simp only [pooledAvg_def, pooledMatrix, mulVec, dotProduct, Matrix.of_apply, ite_mul, zero_mul,
    ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.mul_sum,
    div_eq_inv_mul]

theorem pooledAvg_nonneg (J : Finset (Fin s)) {q : Fin m → ℝ} (hq : ∀ i, 0 ≤ q i) (i : Fin m) :
    0 ≤ cfg.pooledAvg J q i :=
  div_nonneg (Finset.sum_nonneg fun k _ ↦ hq k) (cfg.pooledBlock_card_cast_pos J i).le

/-- Block-averaging `q` across `cfg.pooledBlock J` produces a vector majorized by `q`. -/
theorem majorizedBy_pooledAvg (J : Finset (Fin s)) (q : Fin m → ℝ) :
    TauCeti.MajorizedBy (cfg.pooledAvg J q) q := by
  rw [cfg.pooledAvg_eq_mulVec]
  exact majorizedBy_mulVec_of_mem_doublyStochastic (cfg.pooledMatrix_mem_doublyStochastic J) q
end AntennaGroupPartition

/-- Active-to-inactive power transfer vector `x₂`: coordinates outside `I_inact` are reduced by
`ε i ≥ 0`, while the total transferred power `∑_{r ∉ I_inact} ε r` is distributed uniformly across
`I_inact`. -/
def perturbedVec {m : ℕ} (I_inact : Finset (Fin m)) (x : ℝ)
    (x₁ ε : Fin m → ℝ) (i : Fin m) : ℝ :=
  if i ∈ I_inact then x + (∑ r ∈ I_inactᶜ, ε r) / (I_inact.card : ℝ) else x₁ i - ε i

theorem perturbedVec_def {m : ℕ} (I_inact : Finset (Fin m)) (x : ℝ)
    (x₁ ε : Fin m → ℝ) (i : Fin m) :
    perturbedVec I_inact x x₁ ε i =
      if i ∈ I_inact then x + (∑ r ∈ I_inactᶜ, ε r) / (I_inact.card : ℝ)
      else x₁ i - ε i := by rfl

@[simp, grind =]
theorem perturbedVec_of_mem {m : ℕ} {I_inact : Finset (Fin m)} (x : ℝ)
    (x₁ ε : Fin m → ℝ) {i : Fin m} (hi : i ∈ I_inact) :
    perturbedVec I_inact x x₁ ε i = x + (∑ r ∈ I_inactᶜ, ε r) / (I_inact.card : ℝ) := by
  simp [perturbedVec_def, hi]

@[simp, grind =]
theorem perturbedVec_of_notMem {m : ℕ} {I_inact : Finset (Fin m)} (x : ℝ)
    (x₁ ε : Fin m → ℝ) {i : Fin m} (hi : i ∉ I_inact) :
    perturbedVec I_inact x x₁ ε i = x₁ i - ε i := by
  simp [perturbedVec_def, hi]

/-- Total-sum conservation for `perturbedVec`:
`∑ i, perturbedVec I_inact x x₁ ε i = ∑ i, x₁ i`. -/
theorem sum_perturbedVec_eq {m : ℕ} {I_inact : Finset (Fin m)} (h_ne : I_inact.Nonempty)
    {x : ℝ} {x₁ : Fin m → ℝ} (hx_inact : ∀ i ∈ I_inact, x₁ i = x) (ε : Fin m → ℝ) :
    (∑ i : Fin m, perturbedVec I_inact x x₁ ε i) = ∑ i : Fin m, x₁ i := by
  have hcard_pos : (0 : ℝ) < (I_inact.card : ℝ) := Nat.cast_pos.mpr h_ne.card_pos
  rw [← Finset.sum_add_sum_compl I_inact (perturbedVec I_inact x x₁ ε),
    ← Finset.sum_add_sum_compl I_inact x₁]
  have h1 : (∑ i ∈ I_inact, perturbedVec I_inact x x₁ ε i) =
      (∑ i ∈ I_inact, x₁ i) + ∑ r ∈ I_inactᶜ, ε r := by
    rw [Finset.sum_congr rfl fun i hi ↦ perturbedVec_of_mem x x₁ ε hi,
      Finset.sum_congr rfl hx_inact, Finset.sum_const, Finset.sum_const, nsmul_eq_mul,
      nsmul_eq_mul, mul_add, mul_div_cancel₀ _ hcard_pos.ne']
  have h2 : (∑ i ∈ I_inactᶜ, perturbedVec I_inact x x₁ ε i) =
      (∑ i ∈ I_inactᶜ, x₁ i) - ∑ r ∈ I_inactᶜ, ε r := by
    rw [Finset.sum_congr rfl fun i hi ↦ perturbedVec_of_notMem x x₁ ε (Finset.mem_compl.mp hi),
      Finset.sum_sub_distrib]
  linarith

private lemma card_filter_val_lt_eq {m n : ℕ} (hn : n ≤ m) :
    (Finset.univ.filter fun i : Fin m ↦ i.val < n).card = n := by
  have hbij : (Finset.univ.filter fun i : Fin m ↦ i.val < n) =
      Finset.univ.map (Fin.castLEEmb hn) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.castLEEmb_apply]
    exact ⟨fun hi ↦ ⟨⟨i, hi⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
  rw [hbij, Finset.card_map, Finset.card_fin]

/-- **Appendix C Lemma 2**: active-to-inactive power transfer
majorization. If `x₁` equals `x` on a nonempty inactive set `I_inact` and is at most `x` outside
`I_inact`, and `ε ≥ 0` outside `I_inact`, then `x₁` is majorized by
`perturbedVec I_inact x x₁ ε`. -/
theorem majorizedBy_perturbedVec {m : ℕ} {I_inact : Finset (Fin m)} (h_ne : I_inact.Nonempty)
    {x : ℝ} {x₁ ε : Fin m → ℝ} (hx_inact : ∀ i ∈ I_inact, x₁ i = x)
    (hx_act : ∀ i ∉ I_inact, x₁ i ≤ x) (hε : ∀ i ∉ I_inact, 0 ≤ ε i) :
    TauCeti.MajorizedBy x₁ (perturbedVec I_inact x x₁ ε) := by
  let x₂ := perturbedVec I_inact x x₁ ε
  have hx_all : ∀ i : Fin m, x₁ i ≤ x := fun i ↦
    if hi : i ∈ I_inact then (hx_inact i hi).le else hx_act i hi
  have hε_sum_nn : 0 ≤ ∑ r ∈ I_inactᶜ, ε r :=
    Finset.sum_nonneg fun r hr ↦ hε r (Finset.mem_compl.mp hr)
  have hq_pos : (0 : ℝ) < (I_inact.card : ℝ) := Nat.cast_pos.mpr h_ne.card_pos
  rw [TauCeti.majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq, TauCeti.weaklySubmajorizedBy_iff]
  refine ⟨fun k ↦ ?_, (sum_perturbedVec_eq h_ne hx_inact ε).symm⟩
  rw [← TauCeti.prefixSum_min k (TauCeti.decSort x₁),
    ← TauCeti.prefixSum_min k (TauCeti.decSort x₂)]
  set n := min k m
  let S : Finset (Fin m) :=
    (Finset.univ.filter fun i : Fin m ↦ i.val < n).map (Tuple.sortDesc x₁).toEmbedding
  have hS_card : S.card = n := by rw [Finset.card_map, card_filter_val_lt_eq (min_le_right k m)]
  have hpref_x₁ : TauCeti.prefixSum n (TauCeti.decSort x₁) = ∑ i ∈ S, x₁ i := by
    rw [TauCeti.prefixSum_def, Finset.sum_map]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [TauCeti.decSort_eq_comp_sortDesc]; rfl
  rw [hpref_x₁]
  rcases le_or_gt n I_inact.card with hnq | hqn
  · obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq hnq
    have hS_le : (∑ i ∈ S, x₁ i) ≤ (n : ℝ) * x := by
      calc (∑ i ∈ S, x₁ i) ≤ ∑ _ ∈ S, x := Finset.sum_le_sum fun i _ ↦ hx_all i
        _ = (n : ℝ) * x := by rw [Finset.sum_const, ← hS_card, nsmul_eq_mul]
    have hT_eq : (∑ i ∈ T, x₂ i) =
        (n : ℝ) * x + (n : ℝ) * ((∑ r ∈ I_inactᶜ, ε r) / (I_inact.card : ℝ)) := by
      rw [Finset.sum_congr rfl fun i hi ↦ perturbedVec_of_mem x x₁ ε (hT_sub hi),
        Finset.sum_const, hT_card, nsmul_eq_mul, mul_add]
    have hnx_le : (n : ℝ) * x ≤ ∑ i ∈ T, x₂ i := by
      rw [hT_eq]
      exact le_add_of_nonneg_right
        (mul_nonneg (Nat.cast_nonneg n) (div_nonneg hε_sum_nn hq_pos.le))
    exact (hS_le.trans hnx_le).trans
      (by simpa [hT_card] using TauCeti.sum_le_prefixSum_decSort x₂ T)
  · have h_sdiff_card : n - I_inact.card ≤ (S \ I_inact).card := by
      have h1 := Finset.card_sdiff_add_card_inter S I_inact
      have h2 : (S ∩ I_inact).card ≤ I_inact.card := Finset.card_le_card Finset.inter_subset_right
      omega
    obtain ⟨U, hU_sub, hU_card⟩ := Finset.exists_subset_card_eq h_sdiff_card
    have hU_compl : U ⊆ I_inactᶜ := fun i hi ↦
      Finset.mem_compl.mpr (Finset.mem_sdiff.mp (hU_sub hi)).2
    have hU_disj : Disjoint I_inact U := Finset.disjoint_left.mpr fun i hiI hiU ↦
      (Finset.mem_sdiff.mp (hU_sub hiU)).2 hiI
    let T : Finset (Fin m) := I_inact ∪ U
    have hT_card : T.card = n := by rw [Finset.card_union_of_disjoint hU_disj, hU_card]; omega
    have hS_bound : (∑ i ∈ S, x₁ i) ≤ (I_inact.card : ℝ) * x + ∑ i ∈ U, x₁ i := by
      have hU_sub_S : U ⊆ S := hU_sub.trans Finset.sdiff_subset
      rw [← Finset.sum_sdiff hU_sub_S]
      have hcard : (S \ U).card = I_inact.card := by
        have := Finset.card_sdiff_add_card_eq_card hU_sub_S; omega
      have h_rem_le : (∑ i ∈ S \ U, x₁ i) ≤ (I_inact.card : ℝ) * x := by
        calc (∑ i ∈ S \ U, x₁ i) ≤ ∑ _ ∈ S \ U, x := Finset.sum_le_sum fun i _ ↦ hx_all i
          _ = (I_inact.card : ℝ) * x := by rw [Finset.sum_const, nsmul_eq_mul, hcard]
      linarith
    have hT_sum : (∑ i ∈ T, x₂ i) =
        (I_inact.card : ℝ) * x + (∑ i ∈ U, x₁ i) + ∑ r ∈ I_inactᶜ \ U, ε r := by
      rw [Finset.sum_union hU_disj,
        Finset.sum_congr rfl fun i hi ↦ perturbedVec_of_mem x x₁ ε hi,
        Finset.sum_const, nsmul_eq_mul, mul_add, mul_div_cancel₀ _ hq_pos.ne',
        Finset.sum_congr rfl fun i hi ↦
          perturbedVec_of_notMem x x₁ ε (Finset.mem_compl.mp (hU_compl hi)),
        Finset.sum_sub_distrib, ← Finset.sum_sdiff hU_compl]
      ring
    have h_eps_rem : 0 ≤ ∑ r ∈ I_inactᶜ \ U, ε r :=
      Finset.sum_nonneg fun r hr ↦ hε r (Finset.mem_compl.mp (Finset.sdiff_subset hr))
    have hT_le_pref : (∑ i ∈ T, x₂ i) ≤ TauCeti.prefixSum n (TauCeti.decSort x₂) := by
      simpa [hT_card] using TauCeti.sum_le_prefixSum_decSort x₂ T
    linarith

/-- Sorted decreasing-order formulation of Appendix C Lemma 2,
where `x₁` is antitone and constant equal to `x` on the first `q` indices (`0 < q ≤ m`). -/
theorem majorizedBy_sorted_perturbedVec {m q : ℕ} (hq_pos : 0 < q) (hqm : q ≤ m)
    {x : ℝ} {x₁ ε : Fin m → ℝ} (hx₁_anti : Antitone x₁)
    (hx_first : ∀ i : Fin m, i.val < q → x₁ i = x)
    (hε : ∀ i : Fin m, q ≤ i.val → 0 ≤ ε i) :
    let I_inact : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ i.val < q
    TauCeti.MajorizedBy x₁ (perturbedVec I_inact x x₁ ε) ∧
      (∀ n ≤ q,
        TauCeti.prefixSum n x₁ = (n : ℝ) * x ∧
          (n : ℝ) * x + (n : ℝ) * ((∑ r ∈ I_inactᶜ, ε r) / (q : ℝ)) ≤
            TauCeti.prefixSum n (TauCeti.decSort (perturbedVec I_inact x x₁ ε))) ∧
      (∀ n, q < n → n ≤ m →
        TauCeti.prefixSum n x₁ ≤
          TauCeti.prefixSum n (TauCeti.decSort (perturbedVec I_inact x x₁ ε))) := by
  intro I_inact
  have hI_card : I_inact.card = q := card_filter_val_lt_eq hqm
  have hI_ne : I_inact.Nonempty := Finset.card_pos.mp (hI_card.symm ▸ hq_pos)
  have hx_inact : ∀ i ∈ I_inact, x₁ i = x := fun i hi ↦ hx_first i (Finset.mem_filter.mp hi).2
  have hx_act : ∀ i ∉ I_inact, x₁ i ≤ x := fun i _ ↦ by
    rw [← hx_first ⟨0, hq_pos.trans_le hqm⟩ hq_pos]
    exact hx₁_anti (Fin.le_def.mpr (Nat.zero_le _))
  have hε_act : ∀ i ∉ I_inact, 0 ≤ ε i := fun i hi ↦
    hε i (Nat.le_of_not_lt fun hlt ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩))
  have hmaj := majorizedBy_perturbedVec hI_ne hx_inact hx_act hε_act
  refine ⟨hmaj, fun n hnq ↦ ⟨?_, ?_⟩, fun n _ _ ↦ ?_⟩
  · rw [TauCeti.prefixSum_def,
      Finset.sum_congr rfl fun i hi ↦ hx_first i ((Finset.mem_filter.mp hi).2.trans_le hnq),
      Finset.sum_const, card_filter_val_lt_eq (hnq.trans hqm), nsmul_eq_mul]
  · let T : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ i.val < n
    have hT_sub : T ⊆ I_inact := fun i hi ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp hi).2.trans_le hnq⟩
    have hT_card : T.card = n := card_filter_val_lt_eq (hnq.trans hqm)
    have hT_sum : (∑ i ∈ T, perturbedVec I_inact x x₁ ε i) =
        (n : ℝ) * x + (n : ℝ) * ((∑ r ∈ I_inactᶜ, ε r) / (q : ℝ)) := by
      rw [Finset.sum_congr rfl fun i hi ↦ perturbedVec_of_mem x x₁ ε (hT_sub hi),
        Finset.sum_const, hT_card, hI_card, nsmul_eq_mul, mul_add]
    rw [← hT_sum]
    simpa [hT_card] using TauCeti.sum_le_prefixSum_decSort (perturbedVec I_inact x x₁ ε) T
  · have hpref :=
      (TauCeti.weaklySubmajorizedBy_iff.mp hmaj.weaklySubmajorizedBy) n
    rwa [TauCeti.decSort_eq_self_of_antitone hx₁_anti] at hpref

/-! ### 2. Section IV Algorithm 1 and Complete Regime Characterization -/

namespace AntennaGroupPartition
variable {m s : ℕ} (cfg : AntennaGroupPartition m s)

/-- Every antenna group `I(j)` has strictly positive cardinality `0 < |I(j)|`. -/
theorem groupCardPos (j : Fin s) : 0 < (cfg.groups j).card := (cfg.groups_nonempty j).card_pos

/-- Real cast of `groupCardPos`: `0 < (|I(j)| : ℝ)`. -/
theorem groupCardCastPos (j : Fin s) : 0 < ((cfg.groups j).card : ℝ) :=
  Nat.cast_pos.mpr (cfg.groupCardPos j)

/-- Per-antenna average group power budget `P_j / |I(j)|` for group `j`. -/
def groupAvgPower (j : Fin s) : ℝ := cfg.groupPower j / ((cfg.groups j).card : ℝ)

theorem groupAvgPower_def (j : Fin s) :
    cfg.groupAvgPower j = cfg.groupPower j / ((cfg.groups j).card : ℝ) := by rfl

theorem groupAvgPower_pos (j : Fin s) : 0 < cfg.groupAvgPower j :=
  div_pos (cfg.groupPower_pos j) (cfg.groupCardCastPos j)

theorem groupAvgPower_mul_card (j : Fin s) :
    cfg.groupAvgPower j * ((cfg.groups j).card : ℝ) = cfg.groupPower j :=
  div_mul_cancel₀ (cfg.groupPower j) (cfg.groupCardCastPos j).ne'

/-- Remaining antenna count `L(J) = ∑_{j ∈ J} |I(j)|` for a candidate subset of remaining
groups `J`. -/
def remAntennas (J : Finset (Fin s)) : ℕ := ∑ j ∈ J, (cfg.groups j).card

theorem remAntennas_def (J : Finset (Fin s)) :
    cfg.remAntennas J = ∑ j ∈ J, (cfg.groups j).card := by rfl

@[simp] theorem remAntennas_empty : cfg.remAntennas ∅ = 0 := by rfl
@[simp] theorem remAntennas_univ : cfg.remAntennas Finset.univ = m := cfg.sum_card_groups

theorem remAntennas_eq_card_biUnion (J : Finset (Fin s)) :
    cfg.remAntennas J = (J.biUnion cfg.groups).card := by
  rw [remAntennas_def, Finset.card_biUnion fun j₁ _ j₂ _ hne ↦ cfg.pairwise_disjoint hne]

theorem remAntennas_pos {J : Finset (Fin s)} (hJ : J.Nonempty) : 0 < cfg.remAntennas J :=
  Finset.sum_pos (fun j _ ↦ cfg.groupCardPos j) hJ

theorem remAntennas_cast_pos {J : Finset (Fin s)} (hJ : J.Nonempty) :
    0 < (cfg.remAntennas J : ℝ) := Nat.cast_pos.mpr (cfg.remAntennas_pos hJ)

/-- Step update identity for remaining antennas (`L ← L - ∑_{j ∈ A} |I(j)|`). -/
theorem remAntennas_sdiff {J A : Finset (Fin s)} (hA : A ⊆ J) :
    cfg.remAntennas (J \ A) = cfg.remAntennas J - ∑ j ∈ A, (cfg.groups j).card := by
  rw [remAntennas_def, remAntennas_def, ← Finset.sum_sdiff hA, Nat.add_sub_cancel]

theorem remAntennas_cast_sdiff {J A : Finset (Fin s)} (hA : A ⊆ J) :
    (cfg.remAntennas (J \ A) : ℝ) =
      (cfg.remAntennas J : ℝ) - ∑ j ∈ A, ((cfg.groups j).card : ℝ) := by
  have h := Finset.sum_sdiff (f := fun j : Fin s ↦ ((cfg.groups j).card : ℝ)) hA
  simp only [remAntennas_def, Nat.cast_sum] at h ⊢; linarith

/-- Remaining total power `P(J) = P_T - ∑_{j ∉ J} P_j` after removing the active groups `Jᶜ`. -/
def remPower (J : Finset (Fin s)) : ℝ := cfg.totalPower - ∑ j ∈ Jᶜ, cfg.groupPower j

theorem remPower_def (J : Finset (Fin s)) :
    cfg.remPower J = cfg.totalPower - ∑ j ∈ Jᶜ, cfg.groupPower j := by rfl

@[simp] theorem remPower_univ : cfg.remPower Finset.univ = cfg.totalPower := by simp [remPower_def]

@[simp] theorem remPower_empty :
    cfg.remPower ∅ = cfg.totalPower - ∑ j : Fin s, cfg.groupPower j := by simp [remPower_def]

/-- Step update identity for remaining total power (`P ← P - ∑_{j ∈ A} P_j`). -/
theorem remPower_sdiff {J A : Finset (Fin s)} (hA : A ⊆ J) :
    cfg.remPower (J \ A) = cfg.remPower J - ∑ j ∈ A, cfg.groupPower j := by
  have hcompl : (J \ A)ᶜ = Jᶜ ∪ A := by
    ext j; simp only [Finset.mem_compl, Finset.mem_sdiff, Finset.mem_union]; tauto
  have hdisj : Disjoint Jᶜ A :=
    Finset.disjoint_left.mpr fun j hjC hjA ↦ (Finset.mem_compl.mp hjC) (hA hjA)
  rw [remPower_def, remPower_def, hcompl, Finset.sum_union hdisj]; ring

/-- Remaining average power per antenna `P(J) / L(J)` across the remaining groups `J`. -/
def remAvgPower (J : Finset (Fin s)) : ℝ := cfg.remPower J / (cfg.remAntennas J : ℝ)

theorem remAvgPower_def (J : Finset (Fin s)) :
    cfg.remAvgPower J = cfg.remPower J / (cfg.remAntennas J : ℝ) := by rfl

@[simp] theorem remAvgPower_univ : cfg.remAvgPower Finset.univ = cfg.totalPower / (m : ℝ) := by
  simp [remAvgPower_def]

/-- Candidate groups in `J` whose average group power does not exceed `remAvgPower J`. -/
def activeStepGroups (J : Finset (Fin s)) : Finset (Fin s) :=
  J.filter fun j ↦ cfg.groupAvgPower j ≤ cfg.remAvgPower J

theorem activeStepGroups_subset (J : Finset (Fin s)) : cfg.activeStepGroups J ⊆ J :=
  Finset.filter_subset _ J

theorem mem_activeStepGroups_iff {J : Finset (Fin s)} {j : Fin s} :
    j ∈ cfg.activeStepGroups J ↔ j ∈ J ∧ cfg.groupAvgPower j ≤ cfg.remAvgPower J :=
  Finset.mem_filter

theorem card_sdiff_activeStepGroups_lt {J : Finset (Fin s)}
    (h : (cfg.activeStepGroups J).Nonempty) :
    (J \ cfg.activeStepGroups J).card < J.card := by
  obtain ⟨j, hj⟩ := h
  exact Finset.card_lt_card ⟨Finset.sdiff_subset, fun hsub ↦
    (Finset.mem_sdiff.mp (hsub (cfg.activeStepGroups_subset J hj))).2 hj⟩

/-- Removing any subset `A ⊆ cfg.activeStepGroups J` with `(J \ A).Nonempty` weakly increases
`remAvgPower`. -/
theorem remAvgPower_le_sdiff {J A : Finset (Fin s)} (hA : A ⊆ cfg.activeStepGroups J)
    (hJA : (J \ A).Nonempty) :
    cfg.remAvgPower J ≤ cfg.remAvgPower (J \ A) := by
  have hA_J : A ⊆ J := hA.trans (cfg.activeStepGroups_subset J)
  have hL : 0 < (cfg.remAntennas J : ℝ) := cfg.remAntennas_cast_pos (hJA.mono Finset.sdiff_subset)
  have hL_diff : 0 < (cfg.remAntennas (J \ A) : ℝ) := cfg.remAntennas_cast_pos hJA
  have hsum_A : (∑ j ∈ A, cfg.groupPower j) ≤
      cfg.remAvgPower J * ∑ j ∈ A, ((cfg.groups j).card : ℝ) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j hj ↦ ?_
    rw [← cfg.groupAvgPower_mul_card j]
    exact mul_le_mul_of_nonneg_right (cfg.mem_activeStepGroups_iff.mp (hA hj)).2
      (cfg.groupCardCastPos j).le
  have hP_eq : cfg.remPower J = cfg.remAvgPower J * (cfg.remAntennas J : ℝ) := by
    rw [cfg.remAvgPower_def J, div_mul_cancel₀ _ hL.ne']
  rw [cfg.remAvgPower_def (J \ A), le_div_iff₀ hL_diff, cfg.remAntennas_cast_sdiff hA_J,
    cfg.remPower_sdiff hA_J, mul_sub, ← hP_eq]; linarith

/-- Batch recursive group-filtering loop: iteratively removes `cfg.activeStepGroups J` until no
remaining group satisfies `P_j / |I(j)| ≤ P(J) / L(J)`. Proven confluent with the exact sequential
`For`-loop of Algorithm 1 in `algoLoopSeq_eq_inactiveGroups`. -/
def algoLoop (J : Finset (Fin s)) : Finset (Fin s) :=
  if h : (cfg.activeStepGroups J).Nonempty then
    have : (J \ cfg.activeStepGroups J).card < J.card := cfg.card_sdiff_activeStepGroups_lt h
    algoLoop (J \ cfg.activeStepGroups J)
  else J
termination_by J.card

theorem algoLoop_of_nonempty {J : Finset (Fin s)} (h : (cfg.activeStepGroups J).Nonempty) :
    cfg.algoLoop J = cfg.algoLoop (J \ cfg.activeStepGroups J) := by rw [algoLoop]; simp [h]

theorem algoLoop_of_not_nonempty {J : Finset (Fin s)} (h : ¬(cfg.activeStepGroups J).Nonempty) :
    cfg.algoLoop J = J := by rw [algoLoop]; simp [h]

theorem algoLoop_of_eq_empty {J : Finset (Fin s)} (h : cfg.activeStepGroups J = ∅) :
    cfg.algoLoop J = J := cfg.algoLoop_of_not_nonempty (by simp [h])

theorem algoLoop_subset (J : Finset (Fin s)) : cfg.algoLoop J ⊆ J := by
  by_cases h : (cfg.activeStepGroups J).Nonempty
  · have : (J \ cfg.activeStepGroups J).card < J.card := cfg.card_sdiff_activeStepGroups_lt h
    rw [cfg.algoLoop_of_nonempty h]
    exact (algoLoop_subset (J \ cfg.activeStepGroups J)).trans Finset.sdiff_subset
  · rw [cfg.algoLoop_of_not_nonempty h]
termination_by J.card

theorem activeStepGroups_algoLoop_eq_empty (J : Finset (Fin s)) :
    cfg.activeStepGroups (cfg.algoLoop J) = ∅ := by
  by_cases h : (cfg.activeStepGroups J).Nonempty
  · have : (J \ cfg.activeStepGroups J).card < J.card := cfg.card_sdiff_activeStepGroups_lt h
    rw [cfg.algoLoop_of_nonempty h]
    exact activeStepGroups_algoLoop_eq_empty (J \ cfg.activeStepGroups J)
  · rw [cfg.algoLoop_of_not_nonempty h]; exact Finset.not_nonempty_iff_eq_empty.mp h
termination_by J.card

/-- The terminal set of inactive PGPC group indices produced by Algorithm 1. -/
def inactiveGroups : Finset (Fin s) := cfg.algoLoop Finset.univ

/-- The terminal set of active PGPC group indices produced by Algorithm 1. -/
def activeGroups : Finset (Fin s) := cfg.inactiveGroupsᶜ

theorem activeStepGroups_inactiveGroups_eq_empty :
    cfg.activeStepGroups cfg.inactiveGroups = ∅ :=
  cfg.activeStepGroups_algoLoop_eq_empty Finset.univ

@[simp] theorem mem_activeGroups_iff {j : Fin s} :
    j ∈ cfg.activeGroups ↔ j ∉ cfg.inactiveGroups := Finset.mem_compl

theorem compl_inactiveGroups : cfg.inactiveGroupsᶜ = cfg.activeGroups := by rfl

@[simp] theorem compl_activeGroups : cfg.activeGroupsᶜ = cfg.inactiveGroups :=
  compl_compl cfg.inactiveGroups

/-- Optimal fading power assignment: antennas in active groups
`u ∉ inactiveGroups` receive their group average power `P_u / |I(u)|`, while antennas in inactive
groups `j ∈ inactiveGroups` share the residual power uniformly at
`remAvgPower inactiveGroups`. -/
def fadingOPA (i : Fin m) : ℝ :=
  if cfg.groupOf i ∈ cfg.inactiveGroups then cfg.remAvgPower cfg.inactiveGroups
  else cfg.groupAvgPower (cfg.groupOf i)

theorem fadingOPA_def (i : Fin m) :
    cfg.fadingOPA i =
      if cfg.groupOf i ∈ cfg.inactiveGroups then cfg.remAvgPower cfg.inactiveGroups
      else cfg.groupAvgPower (cfg.groupOf i) := by rfl

theorem fadingOPA_of_mem_inactiveGroups {j : Fin s} (hj : j ∈ cfg.inactiveGroups)
    {i : Fin m} (hi : i ∈ cfg.groups j) :
    cfg.fadingOPA i = cfg.remAvgPower cfg.inactiveGroups := by
  rw [fadingOPA_def, cfg.groupOf_eq_iff.mpr hi]; simp [hj]

theorem fadingOPA_of_mem_activeGroups {u : Fin s} (hu : u ∈ cfg.activeGroups)
    {i : Fin m} (hi : i ∈ cfg.groups u) :
    cfg.fadingOPA i = cfg.groupAvgPower u := by
  have hnot : u ∉ cfg.inactiveGroups := cfg.mem_activeGroups_iff.mp hu
  rw [fadingOPA_def, cfg.groupOf_eq_iff.mpr hi]; simp [hnot]

/-- Optimal diagonal transmit covariance matrix `R* = D(p_i*)`. -/
def fadingOptimalCov : Matrix (Fin m) (Fin m) ℂ := diagComplex cfg.fadingOPA

theorem fadingOptimalCov_def : cfg.fadingOptimalCov = diagComplex cfg.fadingOPA := by rfl

/-! #### Regime B (`∑ P_j ≤ P_T`, Inactive TPC / Special Case 2) -/

/-- When `∑_{j=1}^s P_j ≤ P_T`, every nonempty candidate set `J` has at least one active group
satisfying `P_j / |I(j)| ≤ P(J) / L(J)`. -/
theorem activeStepGroups_nonempty_of_sum_le
    (hsum : (∑ j : Fin s, cfg.groupPower j) ≤ cfg.totalPower)
    {J : Finset (Fin s)} (hJ : J.Nonempty) :
    (cfg.activeStepGroups J).Nonempty := by
  by_contra hnot; rw [Finset.not_nonempty_iff_eq_empty] at hnot
  have hlt : ∀ j ∈ J, cfg.remAvgPower J * ((cfg.groups j).card : ℝ) < cfg.groupPower j := by
    intro j hj
    have hj_not : j ∉ cfg.activeStepGroups J := by simp [hnot]
    have hgt : cfg.remAvgPower J < cfg.groupAvgPower j :=
      lt_of_not_ge fun hle ↦ hj_not (cfg.mem_activeStepGroups_iff.mpr ⟨hj, hle⟩)
    rw [← cfg.groupAvgPower_mul_card j]; exact mul_lt_mul_of_pos_right hgt (cfg.groupCardCastPos j)
  have hsum_lt := Finset.sum_lt_sum_of_nonempty hJ hlt
  have hL : 0 < (cfg.remAntennas J : ℝ) := cfg.remAntennas_cast_pos hJ
  have hP_eq : (∑ j ∈ J, cfg.remAvgPower J * ((cfg.groups j).card : ℝ)) = cfg.remPower J := by
    rw [← Finset.mul_sum, ← Nat.cast_sum, ← remAntennas_def, remAvgPower_def,
      div_mul_cancel₀ _ hL.ne']
  have htot_split := Finset.sum_add_sum_compl J cfg.groupPower
  rw [hP_eq, remPower_def] at hsum_lt; linarith

theorem algoLoop_eq_empty_of_sum_le
    (hsum : (∑ j : Fin s, cfg.groupPower j) ≤ cfg.totalPower) (J : Finset (Fin s)) :
    cfg.algoLoop J = ∅ := by
  rcases J.eq_empty_or_nonempty with rfl | hJ
  · exact cfg.algoLoop_of_eq_empty rfl
  · have hact := cfg.activeStepGroups_nonempty_of_sum_le hsum hJ
    have : (J \ cfg.activeStepGroups J).card < J.card := cfg.card_sdiff_activeStepGroups_lt hact
    rw [cfg.algoLoop_of_nonempty hact]
    exact algoLoop_eq_empty_of_sum_le hsum (J \ cfg.activeStepGroups J)
termination_by J.card

/-- When the total power budget is at least the sum of all per-group power budgets
(`∑_{j=1}^s P_j ≤ P_T`), every group constraint is active (`inactiveGroups = ∅`). -/
theorem inactiveGroups_eq_empty_of_sum_le
    (hsum : (∑ j : Fin s, cfg.groupPower j) ≤ cfg.totalPower) : cfg.inactiveGroups = ∅ :=
  cfg.algoLoop_eq_empty_of_sum_le hsum Finset.univ

theorem activeGroups_eq_univ_of_sum_le
    (hsum : (∑ j : Fin s, cfg.groupPower j) ≤ cfg.totalPower) : cfg.activeGroups = Finset.univ := by
  rw [activeGroups, cfg.inactiveGroups_eq_empty_of_sum_le hsum, Finset.compl_empty]

theorem fadingOPA_eq_groupAvgPower_of_sum_le
    (hsum : (∑ j : Fin s, cfg.groupPower j) ≤ cfg.totalPower) (i : Fin m) :
    cfg.fadingOPA i = cfg.groupAvgPower (cfg.groupOf i) := by
  rw [fadingOPA_def, cfg.inactiveGroups_eq_empty_of_sum_le hsum]; simp

/-! #### Regime A (`P_T < ∑ P_j`, Strictly Active TPC) -/

/-- When `P_T < ∑_{j=1}^s P_j`, no step of the filtering loop can exhaust all remaining groups:
for every nonempty `J`, `J \ cfg.activeStepGroups J` remains nonempty. -/
theorem sdiff_activeStepGroups_nonempty_of_lt
    (hlt : cfg.totalPower < ∑ j : Fin s, cfg.groupPower j)
    {J : Finset (Fin s)} (hJ : J.Nonempty) :
    (J \ cfg.activeStepGroups J).Nonempty := by
  by_contra hnot
  rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hnot
  have hsum_le : (∑ j ∈ J, cfg.groupPower j) ≤
      ∑ j ∈ J, cfg.remAvgPower J * ((cfg.groups j).card : ℝ) := by
    refine Finset.sum_le_sum fun j hj ↦ ?_
    rw [← cfg.groupAvgPower_mul_card j]
    exact mul_le_mul_of_nonneg_right (cfg.mem_activeStepGroups_iff.mp (hnot hj)).2
      (cfg.groupCardCastPos j).le
  have hL : 0 < (cfg.remAntennas J : ℝ) := cfg.remAntennas_cast_pos hJ
  have hP_eq : (∑ j ∈ J, cfg.remAvgPower J * ((cfg.groups j).card : ℝ)) = cfg.remPower J := by
    rw [← Finset.mul_sum, ← Nat.cast_sum, ← remAntennas_def, remAvgPower_def,
      div_mul_cancel₀ _ hL.ne']
  have htot_split := Finset.sum_add_sum_compl J cfg.groupPower
  rw [hP_eq, remPower_def] at hsum_le; linarith

private theorem algoLoop_invariant_of_lt
    (hlt : cfg.totalPower < ∑ j : Fin s, cfg.groupPower j)
    (J : Finset (Fin s)) (hJ : J.Nonempty)
    (hinv : ∀ u ∈ Jᶜ, cfg.groupAvgPower u ≤ cfg.remAvgPower J) :
    (cfg.algoLoop J).Nonempty ∧
      cfg.remAvgPower J ≤ cfg.remAvgPower (cfg.algoLoop J) ∧
      ∀ u ∈ (cfg.algoLoop J)ᶜ, cfg.groupAvgPower u ≤ cfg.remAvgPower (cfg.algoLoop J) := by
  by_cases hact : (cfg.activeStepGroups J).Nonempty
  · have : (J \ cfg.activeStepGroups J).card < J.card := cfg.card_sdiff_activeStepGroups_lt hact
    have hJA : (J \ cfg.activeStepGroups J).Nonempty :=
      cfg.sdiff_activeStepGroups_nonempty_of_lt hlt hJ
    have hstep_le : cfg.remAvgPower J ≤ cfg.remAvgPower (J \ cfg.activeStepGroups J) :=
      cfg.remAvgPower_le_sdiff Finset.Subset.rfl hJA
    have hinv' : ∀ u ∈ (J \ cfg.activeStepGroups J)ᶜ,
        cfg.groupAvgPower u ≤ cfg.remAvgPower (J \ cfg.activeStepGroups J) := by
      intro u hu; by_cases huJ : u ∈ J
      · have huA : u ∈ cfg.activeStepGroups J :=
          not_not.mp fun hnot ↦ (Finset.mem_compl.mp hu) (Finset.mem_sdiff.mpr ⟨huJ, hnot⟩)
        exact (cfg.mem_activeStepGroups_iff.mp huA).2.trans hstep_le
      · exact (hinv u (Finset.mem_compl.mpr huJ)).trans hstep_le
    obtain ⟨hne, hle_rec, hinv_rec⟩ :=
      algoLoop_invariant_of_lt hlt (J \ cfg.activeStepGroups J) hJA hinv'
    rw [cfg.algoLoop_of_nonempty hact]; exact ⟨hne, hstep_le.trans hle_rec, hinv_rec⟩
  · rw [cfg.algoLoop_of_not_nonempty hact]; exact ⟨hJ, le_rfl, hinv⟩
termination_by J.card

/-- **Regime A Nonemptiness of Inactive Groups**: when `P_T < ∑_{j=1}^s P_j`, Algorithm 1
terminates with at least one inactive group (`cfg.inactiveGroups.Nonempty`). -/
theorem inactiveGroups_nonempty_of_lt
    (hlt : cfg.totalPower < ∑ j : Fin s, cfg.groupPower j) : cfg.inactiveGroups.Nonempty := by
  have huniv : (Finset.univ : Finset (Fin s)).Nonempty := by
    by_contra hnot; rw [Finset.not_nonempty_iff_eq_empty] at hnot
    have h0 : (∑ j : Fin s, cfg.groupPower j) = 0 := by simp [hnot]
    linarith [cfg.totalPower_pos]
  exact (cfg.algoLoop_invariant_of_lt hlt Finset.univ huniv (by simp)).1

/-- `cfg.inactiveGroups` is nonempty if and only if `P_T < ∑_{j=1}^s P_j`. -/
theorem inactiveGroups_nonempty_iff :
    cfg.inactiveGroups.Nonempty ↔ cfg.totalPower < ∑ j : Fin s, cfg.groupPower j := by
  refine ⟨fun hne ↦ ?_, cfg.inactiveGroups_nonempty_of_lt⟩
  by_contra hnot; push Not at hnot
  rw [cfg.inactiveGroups_eq_empty_of_sum_le hnot] at hne; exact Finset.not_nonempty_empty hne

/-- In Regime A (`P_T < ∑_{j=1}^s P_j`), `P_T / m ≤ remAvgPower inactiveGroups`. -/
theorem totalPower_div_le_remAvgPower_inactiveGroups_of_lt
    (hlt : cfg.totalPower < ∑ j : Fin s, cfg.groupPower j) :
    cfg.totalPower / (m : ℝ) ≤ cfg.remAvgPower cfg.inactiveGroups := by
  have huniv := (cfg.inactiveGroups_nonempty_of_lt hlt).mono (Finset.subset_univ _)
  simpa [inactiveGroups] using (cfg.algoLoop_invariant_of_lt hlt Finset.univ huniv (by simp)).2.1

/-- When `P_T < ∑_{j=1}^s P_j`, every active group `u ∈ cfg.activeGroups` satisfies
`P_u / |I(u)| ≤ remAvgPower inactiveGroups`. -/
theorem groupAvgPower_le_of_mem_activeGroups
    (hlt : cfg.totalPower < ∑ j : Fin s, cfg.groupPower j)
    {u : Fin s} (hu : u ∈ cfg.activeGroups) :
    cfg.groupAvgPower u ≤ cfg.remAvgPower cfg.inactiveGroups := by
  have huniv := (cfg.inactiveGroups_nonempty_of_lt hlt).mono (Finset.subset_univ _)
  exact (cfg.algoLoop_invariant_of_lt hlt Finset.univ huniv (by simp)).2.2 u hu

/-- In Regime A (`P_T < ∑_{j=1}^s P_j`), `0 < remAvgPower inactiveGroups`. -/
theorem remAvgPower_inactiveGroups_pos
    (hlt : cfg.totalPower < ∑ j : Fin s, cfg.groupPower j) :
    0 < cfg.remAvgPower cfg.inactiveGroups := by
  rcases cfg.activeGroups.eq_empty_or_nonempty with hact_empty | ⟨u, hu⟩
  · have hinact_univ : cfg.inactiveGroups = Finset.univ := by
      rw [← cfg.compl_activeGroups, hact_empty, Finset.compl_empty]
    have hL := cfg.remAntennas_cast_pos (hinact_univ ▸ cfg.inactiveGroups_nonempty_of_lt hlt)
    rw [hinact_univ, remAvgPower_def, remPower_univ]; exact div_pos cfg.totalPower_pos hL
  · exact (cfg.groupAvgPower_pos u).trans_le (cfg.groupAvgPower_le_of_mem_activeGroups hlt hu)

/-- Every inactive group `j ∈ cfg.inactiveGroups` has `remAvgPower < groupAvgPower j`. -/
theorem remAvgPower_lt_of_mem_inactiveGroups {j : Fin s} (hj : j ∈ cfg.inactiveGroups) :
    cfg.remAvgPower cfg.inactiveGroups < cfg.groupAvgPower j := by
  have hnot : j ∉ cfg.activeStepGroups cfg.inactiveGroups := by
    simp [cfg.activeStepGroups_inactiveGroups_eq_empty]
  exact lt_of_not_ge fun hle ↦ hnot (cfg.mem_activeStepGroups_iff.mpr ⟨hj, hle⟩)

/-- In Regime A (`P_T < ∑_{j=1}^s P_j`), `fadingOPA i = min (P_{groupOf i}/|I|) (remAvgPower)`. -/
theorem fadingOPA_eq_min_of_lt
    (hlt : cfg.totalPower < ∑ j : Fin s, cfg.groupPower j) (i : Fin m) :
    cfg.fadingOPA i =
      min (cfg.groupAvgPower (cfg.groupOf i)) (cfg.remAvgPower cfg.inactiveGroups) := by
  rw [fadingOPA_def]; split_ifs with hi
  · exact (min_eq_right (cfg.remAvgPower_lt_of_mem_inactiveGroups hi).le).symm
  · exact (min_eq_left (cfg.groupAvgPower_le_of_mem_activeGroups hlt
      (cfg.mem_activeGroups_iff.mpr hi))).symm

/-- For every active group `u ∈ cfg.activeGroups`, `∑_{i ∈ I(u)} fadingOPA i = P_u`. -/
theorem sum_groups_fadingOPA_of_mem_activeGroups {u : Fin s} (hu : u ∈ cfg.activeGroups) :
    (∑ i ∈ cfg.groups u, cfg.fadingOPA i) = cfg.groupPower u := by
  rw [Finset.sum_congr rfl fun i hi ↦ cfg.fadingOPA_of_mem_activeGroups hu hi,
    Finset.sum_const, nsmul_eq_mul, mul_comm, cfg.groupAvgPower_mul_card]

/-- For every inactive group `j ∈ cfg.inactiveGroups`, `∑_{i ∈ I(j)} fadingOPA i < P_j`. -/
theorem sum_groups_fadingOPA_lt_of_mem_inactiveGroups {j : Fin s} (hj : j ∈ cfg.inactiveGroups) :
    (∑ i ∈ cfg.groups j, cfg.fadingOPA i) < cfg.groupPower j := by
  rw [Finset.sum_congr rfl fun i hi ↦ cfg.fadingOPA_of_mem_inactiveGroups hj hi,
    Finset.sum_const, nsmul_eq_mul, ← cfg.groupAvgPower_mul_card j, mul_comm]
  exact mul_lt_mul_of_pos_right (cfg.remAvgPower_lt_of_mem_inactiveGroups hj)
    (cfg.groupCardCastPos j)

/-- Antennas in active groups receive at most as much power as antennas in inactive groups. -/
theorem fadingOPA_active_le_inactive {u j : Fin s} (hu : u ∈ cfg.activeGroups)
    (hj : j ∈ cfg.inactiveGroups) {i₁ i₂ : Fin m}
    (hi₁ : i₁ ∈ cfg.groups u) (hi₂ : i₂ ∈ cfg.groups j) :
    cfg.fadingOPA i₁ ≤ cfg.fadingOPA i₂ := by
  have hlt : cfg.totalPower < ∑ k : Fin s, cfg.groupPower k :=
    cfg.inactiveGroups_nonempty_iff.mp ⟨j, hj⟩
  rw [cfg.fadingOPA_of_mem_activeGroups hu hi₁, cfg.fadingOPA_of_mem_inactiveGroups hj hi₂]
  exact cfg.groupAvgPower_le_of_mem_activeGroups hlt hu

/-- In Regime A (`P_T < ∑_{j=1}^s P_j`), `∑_{i=1}^m fadingOPA i = P_T`. -/
theorem sum_fadingOPA_eq_totalPower_of_lt
    (hlt : cfg.totalPower < ∑ j : Fin s, cfg.groupPower j) :
    (∑ i : Fin m, cfg.fadingOPA i) = cfg.totalPower := by
  have hL := cfg.remAntennas_cast_pos (cfg.inactiveGroups_nonempty_of_lt hlt)
  rw [← cfg.sum_biUnion_groups cfg.fadingOPA, ← Finset.sum_add_sum_compl cfg.inactiveGroups]
  have h_inact : (∑ j ∈ cfg.inactiveGroups, ∑ i ∈ cfg.groups j, cfg.fadingOPA i) =
      cfg.remPower cfg.inactiveGroups := by
    have hEach : ∀ j ∈ cfg.inactiveGroups,
        (∑ i ∈ cfg.groups j, cfg.fadingOPA i) =
          ((cfg.groups j).card : ℝ) * cfg.remAvgPower cfg.inactiveGroups := fun j hj ↦ by
      rw [Finset.sum_congr rfl fun i hi ↦ cfg.fadingOPA_of_mem_inactiveGroups hj hi,
        Finset.sum_const, nsmul_eq_mul]
    rw [Finset.sum_congr rfl hEach, ← Finset.sum_mul, ← Nat.cast_sum, ← remAntennas_def,
      remAvgPower_def, mul_div_cancel₀ _ hL.ne']
  have h_act : (∑ u ∈ cfg.inactiveGroupsᶜ, ∑ i ∈ cfg.groups u, cfg.fadingOPA i) =
      ∑ u ∈ cfg.inactiveGroupsᶜ, cfg.groupPower u :=
    Finset.sum_congr rfl fun u hu ↦ cfg.sum_groups_fadingOPA_of_mem_activeGroups hu
  rw [h_inact, h_act, remPower_def, sub_add_cancel]

/-- Every antenna receives strictly positive power under Algorithm 1 (`0 < fadingOPA i`). -/
theorem fadingOPA_pos (i : Fin m) : 0 < cfg.fadingOPA i := by
  rw [fadingOPA_def]; split_ifs with hi
  · exact cfg.remAvgPower_inactiveGroups_pos
      (cfg.inactiveGroups_nonempty_iff.mp ⟨cfg.groupOf i, hi⟩)
  · exact cfg.groupAvgPower_pos (cfg.groupOf i)

/-- Every antenna receives nonnegative power under Algorithm 1 (`0 ≤ fadingOPA i`). -/
theorem fadingOPA_nonneg (i : Fin m) : 0 ≤ cfg.fadingOPA i := (cfg.fadingOPA_pos i).le

/-- **Primal feasibility of Algorithm 1 (`fadingOPA ∈ feasiblePowerSet`)** in all regimes. -/
theorem fadingOPA_mem_feasiblePowerSet : cfg.fadingOPA ∈ cfg.feasiblePowerSet := by
  rw [cfg.mem_feasiblePowerSet_iff]
  refine ⟨cfg.fadingOPA_nonneg, ?_, fun j ↦ ?_⟩
  · rcases le_or_gt (∑ j : Fin s, cfg.groupPower j) cfg.totalPower with hsum | hlt
    · rw [← cfg.sum_biUnion_groups cfg.fadingOPA]
      have hact : ∀ j : Fin s, (∑ i ∈ cfg.groups j, cfg.fadingOPA i) = cfg.groupPower j :=
        fun j ↦ cfg.sum_groups_fadingOPA_of_mem_activeGroups
          (by rw [cfg.activeGroups_eq_univ_of_sum_le hsum]; exact Finset.mem_univ j)
      rw [Finset.sum_congr rfl fun j _ ↦ hact j]; exact hsum
    · exact (cfg.sum_fadingOPA_eq_totalPower_of_lt hlt).le
  · by_cases hj : j ∈ cfg.inactiveGroups
    · exact (cfg.sum_groups_fadingOPA_lt_of_mem_inactiveGroups hj).le
    · exact (cfg.sum_groups_fadingOPA_of_mem_activeGroups (cfg.mem_activeGroups_iff.mpr hj)).le

/-- **Covariance feasibility of Algorithm 1 (`fadingOptimalCov ∈ feasibleCovSet`)**. -/
theorem fadingOptimalCov_mem_feasibleCovSet : cfg.fadingOptimalCov ∈ cfg.feasibleCovSet := by
  rw [fadingOptimalCov_def, diagComplex_def]
  exact cfg.diagonal_mem_feasibleCovSet_iff.mpr cfg.fadingOPA_mem_feasiblePowerSet

/-- When `∀ j, P_T / m ≤ P_j / |I(j)|` (`0 < m`), `fadingOPA` assigns uniform power `P_T / m`
(Section IV Special Case 1). -/
theorem fadingOPA_eq_uniform_of_le_groupAvgPower (hm : 0 < m)
    (hle : ∀ j : Fin s, cfg.totalPower / (m : ℝ) ≤ cfg.groupAvgPower j) :
    cfg.fadingOPA = uniformPower m cfg.totalPower := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have h1 : ∀ j : Fin s,
      (cfg.totalPower / (m : ℝ)) * ((cfg.groups j).card : ℝ) ≤ cfg.groupPower j := fun j ↦ by
    rw [← cfg.groupAvgPower_mul_card j]
    exact mul_le_mul_of_nonneg_right (hle j) (cfg.groupCardCastPos j).le
  have hsum_ge : cfg.totalPower ≤ ∑ j : Fin s, cfg.groupPower j := by
    calc cfg.totalPower
        = (cfg.totalPower / (m : ℝ)) * ∑ j : Fin s, ((cfg.groups j).card : ℝ) := by
          rw [← Nat.cast_sum, cfg.sum_card_groups, div_mul_cancel₀ _ hm_pos.ne']
      _ = ∑ j : Fin s, (cfg.totalPower / (m : ℝ)) * ((cfg.groups j).card : ℝ) := Finset.mul_sum ..
      _ ≤ ∑ j : Fin s, cfg.groupPower j := Finset.sum_le_sum fun j _ ↦ h1 j
  rcases eq_or_lt_of_le hsum_ge with hEq | hlt
  · have hterm_eq : ∀ j ∈ (Finset.univ : Finset (Fin s)),
        (cfg.totalPower / (m : ℝ)) * ((cfg.groups j).card : ℝ) = cfg.groupPower j := by
      rw [← Finset.sum_eq_sum_iff_of_le fun j _ ↦ h1 j, ← Finset.mul_sum, ← Nat.cast_sum,
        cfg.sum_card_groups, div_mul_cancel₀ _ hm_pos.ne', hEq]
    ext i
    rw [cfg.fadingOPA_eq_groupAvgPower_of_sum_le hEq.symm.le, uniformPower_apply,
      groupAvgPower_def, ← hterm_eq (cfg.groupOf i) (Finset.mem_univ _),
      mul_div_cancel_right₀ _ (cfg.groupCardCastPos _).ne']
  · have hpoint : ∀ i ∈ (Finset.univ : Finset (Fin m)),
        uniformPower m cfg.totalPower i ≤ cfg.fadingOPA i := fun i _ ↦ by
      rw [cfg.fadingOPA_eq_min_of_lt hlt i, uniformPower_apply]
      exact le_min (hle (cfg.groupOf i))
        (cfg.totalPower_div_le_remAvgPower_inactiveGroups_of_lt hlt)
    have hsum_eq : (∑ i : Fin m, uniformPower m cfg.totalPower i) =
        ∑ i : Fin m, cfg.fadingOPA i := by
      rw [sum_uniformPower hm, cfg.sum_fadingOPA_eq_totalPower_of_lt hlt]
    ext i; exact ((Finset.sum_eq_sum_iff_of_le hpoint).mp hsum_eq i (Finset.mem_univ i)).symm

/-! ### 3. Sequential `For`-Loop Algorithm 1 and Confluence -/

/-- One sequential `If`-step inside the `For` loop of Algorithm 1 (`main.tex:275–287`):
if group `j` is still in `J` and `P_j / |I(j)| ≤ P(J) / L(J)`, immediately remove `j` from `J`
(updating `P ← P - P_j`, `L ← L - |I(j)|`, `I ← I \ I(j)`). -/
def algoForStep (J : Finset (Fin s)) (j : Fin s) : Finset (Fin s) :=
  if j ∈ J ∧ cfg.groupAvgPower j ≤ cfg.remAvgPower J then J.erase j else J

theorem algoForStep_subset (J : Finset (Fin s)) (j : Fin s) :
    cfg.algoForStep J j ⊆ J := by
  dsimp only [algoForStep]; split_ifs
  · exact Finset.erase_subset j J
  · exact Finset.Subset.rfl

/-- One full sequential `For`-loop sweep over a traversal list `order : List (Fin s)`. -/
def algoForPass (order : List (Fin s)) (J : Finset (Fin s)) : Finset (Fin s) :=
  order.foldl cfg.algoForStep J

theorem algoForPass_subset (order : List (Fin s)) (J : Finset (Fin s)) :
    cfg.algoForPass order J ⊆ J := by
  induction order generalizing J with
  | nil => exact Finset.Subset.rfl
  | cons a t ih => exact (ih (cfg.algoForStep J a)).trans (cfg.algoForStep_subset J a)

/-- Exact sequential `While`/`For` loop of Algorithm 1 (`main.tex:273–288`): repeatedly executes
`algoForPass order` as long as at least one active group is removed. -/
def algoLoopSeq (order : List (Fin s)) (J : Finset (Fin s)) : Finset (Fin s) :=
  if _h : (cfg.algoForPass order J).card < J.card then
    algoLoopSeq order (cfg.algoForPass order J)
  else J
termination_by J.card

/-- For any superset `J ⊇ cfg.inactiveGroups` in Regime A, the average remaining power satisfies
`remAvgPower J ≤ remAvgPower cfg.inactiveGroups`. -/
theorem remAvgPower_le_remAvgPower_inactiveGroups {J : Finset (Fin s)}
    (hsub : cfg.inactiveGroups ⊆ J) (hI_ne : cfg.inactiveGroups.Nonempty) :
    cfg.remAvgPower J ≤ cfg.remAvgPower cfg.inactiveGroups := by
  have hlt := cfg.inactiveGroups_nonempty_iff.mp hI_ne
  set A := J \ cfg.inactiveGroups
  have hA_J : A ⊆ J := Finset.sdiff_subset
  have hJA : J \ A = cfg.inactiveGroups := Finset.sdiff_sdiff_eq_self hsub
  have hL_I : 0 < (cfg.remAntennas cfg.inactiveGroups : ℝ) := cfg.remAntennas_cast_pos hI_ne
  have hL_J : 0 < (cfg.remAntennas J : ℝ) := cfg.remAntennas_cast_pos (hI_ne.mono hsub)
  have hP_I : cfg.remPower cfg.inactiveGroups =
      cfg.remAvgPower cfg.inactiveGroups * (cfg.remAntennas cfg.inactiveGroups : ℝ) := by
    rw [cfg.remAvgPower_def, div_mul_cancel₀ _ hL_I.ne']
  have hP_split : cfg.remPower J = cfg.remPower cfg.inactiveGroups + ∑ u ∈ A, cfg.groupPower u := by
    have h := cfg.remPower_sdiff hA_J; rw [hJA] at h; linarith
  have hL_split : (cfg.remAntennas J : ℝ) =
      (cfg.remAntennas cfg.inactiveGroups : ℝ) + ∑ u ∈ A, ((cfg.groups u).card : ℝ) := by
    have h := cfg.remAntennas_cast_sdiff hA_J; rw [hJA] at h; linarith
  have hsum_A : (∑ u ∈ A, cfg.groupPower u) ≤
      cfg.remAvgPower cfg.inactiveGroups * ∑ u ∈ A, ((cfg.groups u).card : ℝ) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun u hu ↦ ?_
    have hu_act : u ∈ cfg.activeGroups :=
      cfg.mem_activeGroups_iff.mpr (Finset.mem_sdiff.mp hu).2
    rw [← cfg.groupAvgPower_mul_card u]
    exact mul_le_mul_of_nonneg_right (cfg.groupAvgPower_le_of_mem_activeGroups hlt hu_act)
      (cfg.groupCardCastPos u).le
  rw [cfg.remAvgPower_def J, div_le_iff₀ hL_J, hP_split, hL_split, mul_add, ← hP_I]
  linarith

/-- A sequential `For` step never removes any truly inactive group in `cfg.inactiveGroups`. -/
theorem inactiveGroups_subset_algoForStep {J : Finset (Fin s)}
    (hsub : cfg.inactiveGroups ⊆ J) (j : Fin s) :
    cfg.inactiveGroups ⊆ cfg.algoForStep J j := by
  dsimp only [algoForStep]; split_ifs with h
  · intro k hk
    refine Finset.mem_erase.mpr ⟨?_, hsub hk⟩
    intro hkj; subst hkj
    have hle := cfg.remAvgPower_le_remAvgPower_inactiveGroups hsub ⟨k, hk⟩
    have hlt := cfg.remAvgPower_lt_of_mem_inactiveGroups hk
    linarith [h.2]
  · exact hsub

theorem inactiveGroups_subset_algoForPass (order : List (Fin s)) {J : Finset (Fin s)}
    (hsub : cfg.inactiveGroups ⊆ J) :
    cfg.inactiveGroups ⊆ cfg.algoForPass order J := by
  induction order generalizing J with
  | nil => exact hsub
  | cons a t ih => exact ih (cfg.inactiveGroups_subset_algoForStep hsub a)

theorem inactiveGroups_subset_algoLoopSeq (order : List (Fin s)) (J : Finset (Fin s))
    (hsub : cfg.inactiveGroups ⊆ J) :
    cfg.inactiveGroups ⊆ cfg.algoLoopSeq order J := by
  rw [algoLoopSeq]; split_ifs with h
  · exact inactiveGroups_subset_algoLoopSeq order (cfg.algoForPass order J)
      (cfg.inactiveGroups_subset_algoForPass order hsub)
  · exact hsub
termination_by J.card

private theorem card_algoForPass_lt_of_mem_activeStepGroups {l : List (Fin s)}
    {J : Finset (Fin s)} {j₀ : Fin s} (hj₀ : j₀ ∈ l) (hact : j₀ ∈ cfg.activeStepGroups J) :
    (cfg.algoForPass l J).card < J.card := by
  induction l generalizing J with
  | nil => cases hj₀
  | cons a t ih =>
    change (cfg.algoForPass t (cfg.algoForStep J a)).card < J.card
    by_cases hstep : cfg.algoForStep J a = J
    · rcases List.mem_cons.mp hj₀ with rfl | hj₀t
      · exfalso
        have hcond := cfg.mem_activeStepGroups_iff.mp hact
        have heq : cfg.algoForStep J j₀ = J.erase j₀ := by simp [algoForStep, hcond]
        have hlt : (J.erase j₀).card < J.card := Finset.card_erase_lt_of_mem hcond.1
        rw [← heq, hstep] at hlt
        exact lt_irrefl _ hlt
      · rw [hstep]; exact ih hj₀t hact
    · have hssub : cfg.algoForStep J a ⊂ J :=
        Finset.ssubset_iff_subset_ne.mpr ⟨cfg.algoForStep_subset J a, hstep⟩
      exact (Finset.card_le_card (cfg.algoForPass_subset t _)).trans_lt (Finset.card_lt_card hssub)

theorem activeStepGroups_algoLoopSeq_eq_empty (order : List (Fin s))
    (horder : ∀ j : Fin s, j ∈ order) (J : Finset (Fin s)) :
    cfg.activeStepGroups (cfg.algoLoopSeq order J) = ∅ := by
  rw [algoLoopSeq]; split_ifs with h
  · exact activeStepGroups_algoLoopSeq_eq_empty order horder (cfg.algoForPass order J)
  · by_contra hne
    obtain ⟨j₀, hj₀⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    exact h (cfg.card_algoForPass_lt_of_mem_activeStepGroups (horder j₀) hj₀)
termination_by J.card

/-- **Fixed-point uniqueness**: any superset `K ⊇ cfg.inactiveGroups` with no remaining active
groups (`activeStepGroups K = ∅`) must equal `cfg.inactiveGroups`. -/
theorem eq_inactiveGroups_of_subset_of_activeStepGroups_eq_empty {K : Finset (Fin s)}
    (hsub : cfg.inactiveGroups ⊆ K) (hempty : cfg.activeStepGroups K = ∅) :
    K = cfg.inactiveGroups := by
  rcases le_or_gt (∑ j : Fin s, cfg.groupPower j) cfg.totalPower with hsum | hlt
  · rw [cfg.inactiveGroups_eq_empty_of_sum_le hsum]
    by_contra hne
    obtain ⟨j, hj⟩ := cfg.activeStepGroups_nonempty_of_sum_le hsum
      (Finset.nonempty_iff_ne_empty.mpr hne)
    rw [hempty] at hj; exact Finset.notMem_empty j hj
  · by_contra hne
    have hI_ne : cfg.inactiveGroups.Nonempty := cfg.inactiveGroups_nonempty_of_lt hlt
    have hK_ne : K.Nonempty := hI_ne.mono hsub
    set A := K \ cfg.inactiveGroups
    have hA_ne : A.Nonempty := Finset.sdiff_nonempty.mpr fun hKI ↦
      hne (Finset.Subset.antisymm hKI hsub)
    have hA_K : A ⊆ K := Finset.sdiff_subset
    have hKA : K \ A = cfg.inactiveGroups := Finset.sdiff_sdiff_eq_self hsub
    have hK_lt : ∀ j ∈ K, cfg.remAvgPower K < cfg.groupAvgPower j := fun j hj ↦ by
      have hj_not : j ∉ cfg.activeStepGroups K := by simp [hempty]
      exact lt_of_not_ge fun hle ↦ hj_not (cfg.mem_activeStepGroups_iff.mpr ⟨hj, hle⟩)
    rcases hA_ne with ⟨u₀, hu₀⟩
    have hu₀_act : u₀ ∈ cfg.activeGroups :=
      cfg.mem_activeGroups_iff.mpr (Finset.mem_sdiff.mp hu₀).2
    have havg_lt : cfg.remAvgPower K < cfg.remAvgPower cfg.inactiveGroups :=
      (hK_lt u₀ (hA_K hu₀)).trans_le (cfg.groupAvgPower_le_of_mem_activeGroups hlt hu₀_act)
    have hsum_A : cfg.remAvgPower K * (∑ u ∈ A, ((cfg.groups u).card : ℝ)) <
        ∑ u ∈ A, cfg.groupPower u := by
      rw [Finset.mul_sum]
      refine Finset.sum_lt_sum_of_nonempty ⟨u₀, hu₀⟩ fun u hu ↦ ?_
      rw [← cfg.groupAvgPower_mul_card u]
      exact mul_lt_mul_of_pos_right (hK_lt u (hA_K hu)) (cfg.groupCardCastPos u)
    have hL_I : 0 < (cfg.remAntennas cfg.inactiveGroups : ℝ) := cfg.remAntennas_cast_pos hI_ne
    have hL_K : 0 < (cfg.remAntennas K : ℝ) := cfg.remAntennas_cast_pos hK_ne
    have hI_lt : cfg.remAvgPower K * (cfg.remAntennas cfg.inactiveGroups : ℝ) <
        cfg.remPower cfg.inactiveGroups := by
      have hP_I : cfg.remPower cfg.inactiveGroups =
          cfg.remAvgPower cfg.inactiveGroups * (cfg.remAntennas cfg.inactiveGroups : ℝ) := by
        rw [cfg.remAvgPower_def, div_mul_cancel₀ _ hL_I.ne']
      rw [hP_I]; exact mul_lt_mul_of_pos_right havg_lt hL_I
    have hP_split : cfg.remPower K = cfg.remPower cfg.inactiveGroups + ∑ u ∈ A, cfg.groupPower u :=
      by have h := cfg.remPower_sdiff hA_K; rw [hKA] at h; linarith
    have hL_split : (cfg.remAntennas K : ℝ) =
        (cfg.remAntennas cfg.inactiveGroups : ℝ) + ∑ u ∈ A, ((cfg.groups u).card : ℝ) := by
      have h := cfg.remAntennas_cast_sdiff hA_K; rw [hKA] at h; linarith
    have hP_K : cfg.remAvgPower K * (cfg.remAntennas K : ℝ) = cfg.remPower K := by
      rw [cfg.remAvgPower_def, div_mul_cancel₀ _ hL_K.ne']
    rw [hL_split, mul_add] at hP_K
    linarith

/-- **Order-Independent Confluence of Algorithm 1**: for EVERY
traversal order `order : List (Fin s)` covering all groups `Fin s`, the sequential `While`/`For`
loop `algoLoopSeq order Finset.univ` produces the exact same inactive group set as the batch loop
`cfg.inactiveGroups`. -/
theorem algoLoopSeq_eq_inactiveGroups (order : List (Fin s))
    (horder : ∀ j : Fin s, j ∈ order) :
    cfg.algoLoopSeq order Finset.univ = cfg.inactiveGroups :=
  cfg.eq_inactiveGroups_of_subset_of_activeStepGroups_eq_empty
    (cfg.inactiveGroups_subset_algoLoopSeq order Finset.univ (Finset.subset_univ _))
    (cfg.activeStepGroups_algoLoopSeq_eq_empty order horder Finset.univ)

/-- Confluence for canonical group order `List.finRange s` (`j = 1, …, s`). -/
theorem algoLoopSeq_finRange_eq_inactiveGroups :
    cfg.algoLoopSeq (List.finRange s) Finset.univ = cfg.inactiveGroups :=
  cfg.algoLoopSeq_eq_inactiveGroups (List.finRange s) (fun j ↦ List.mem_finRange j)

/-! ### 4. General Schur-Concave Optimality of Algorithm 1 (Appendix C) -/

/-- Perturbed group-uniform allocation `p**` transferring active-group slack `ε u` to the pooled
inactive groups. -/
def fadingOPAPerturbed (ε : Fin s → ℝ) (i : Fin m) : ℝ :=
  if cfg.groupOf i ∈ cfg.inactiveGroups then
    (cfg.totalPower - (∑ u ∈ cfg.activeGroups, cfg.groupPower u) +
      ∑ u ∈ cfg.activeGroups, ε u) / (cfg.remAntennas cfg.inactiveGroups : ℝ)
  else
    (cfg.groupPower (cfg.groupOf i) - ε (cfg.groupOf i)) /
      ((cfg.groups (cfg.groupOf i)).card : ℝ)

theorem fadingOPAPerturbed_def (ε : Fin s → ℝ) (i : Fin m) :
    cfg.fadingOPAPerturbed ε i =
      if cfg.groupOf i ∈ cfg.inactiveGroups then
        (cfg.totalPower - (∑ u ∈ cfg.activeGroups, cfg.groupPower u) +
          ∑ u ∈ cfg.activeGroups, ε u) / (cfg.remAntennas cfg.inactiveGroups : ℝ)
      else
        (cfg.groupPower (cfg.groupOf i) - ε (cfg.groupOf i)) /
          ((cfg.groups (cfg.groupOf i)).card : ℝ) := by rfl

/-- `cfg.fadingOPAPerturbed ε` coincides with `perturbedVec` on `inactiveGroups.biUnion groups`. -/
theorem fadingOPAPerturbed_eq_perturbedVec (ε : Fin s → ℝ) :
    cfg.fadingOPAPerturbed ε =
      perturbedVec (cfg.inactiveGroups.biUnion cfg.groups)
        (cfg.remAvgPower cfg.inactiveGroups) cfg.fadingOPA
        (fun i ↦ ε (cfg.groupOf i) / ((cfg.groups (cfg.groupOf i)).card : ℝ)) := by
  have hcompl_I : (cfg.inactiveGroups.biUnion cfg.groups)ᶜ =
      cfg.activeGroups.biUnion cfg.groups := by
    ext i; simp only [Finset.mem_compl, cfg.mem_biUnion_groups_iff, activeGroups]
  have hsum_eps :
      (∑ r ∈ (cfg.inactiveGroups.biUnion cfg.groups)ᶜ,
        ε (cfg.groupOf r) / ((cfg.groups (cfg.groupOf r)).card : ℝ)) =
      ∑ u ∈ cfg.activeGroups, ε u := by
    rw [hcompl_I, Finset.sum_biUnion fun j₁ _ j₂ _ hne ↦ cfg.pairwise_disjoint hne]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hconst : ∀ r ∈ cfg.groups u,
        ε (cfg.groupOf r) / ((cfg.groups (cfg.groupOf r)).card : ℝ) =
          ε u / ((cfg.groups u).card : ℝ) := fun r hr ↦ by rw [cfg.groupOf_eq_iff.mpr hr]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul,
      mul_div_cancel₀ _ (cfg.groupCardCastPos u).ne']
  have hcard_I : ((cfg.inactiveGroups.biUnion cfg.groups).card : ℝ) =
      (cfg.remAntennas cfg.inactiveGroups : ℝ) := by
    exact_mod_cast (cfg.remAntennas_eq_card_biUnion cfg.inactiveGroups).symm
  ext i; rw [fadingOPAPerturbed_def, perturbedVec_def]; split_ifs with hi hi_I hi_I
  · rw [hsum_eps, hcard_I, remAvgPower_def, remPower_def, cfg.compl_inactiveGroups, add_div]
  · exact absurd (cfg.mem_biUnion_groups_iff.mpr hi) hi_I
  · exact absurd (cfg.mem_biUnion_groups_iff.mp hi_I) hi
  · simp only [fadingOPA_def, hi, ↓reduceIte, groupAvgPower_def, sub_div]

/-- When `P_T < ∑_{j=1}^s P_j`, `cfg.fadingOPA` is majorized by `cfg.fadingOPAPerturbed ε` for any
nonnegative active-group slacks `ε u ≥ 0`. -/
theorem majorizedBy_fadingOPA_fadingOPAPerturbed
    (hlt : cfg.totalPower < ∑ j : Fin s, cfg.groupPower j)
    {ε : Fin s → ℝ} (hε : ∀ u ∈ cfg.activeGroups, 0 ≤ ε u) :
    TauCeti.MajorizedBy cfg.fadingOPA (cfg.fadingOPAPerturbed ε) := by
  obtain ⟨j₀, hj₀⟩ := cfg.inactiveGroups_nonempty_of_lt hlt
  obtain ⟨i₀, hi₀⟩ := cfg.groups_nonempty j₀
  have hI_ne : (cfg.inactiveGroups.biUnion cfg.groups).Nonempty :=
    ⟨i₀, Finset.mem_biUnion.mpr ⟨j₀, hj₀, hi₀⟩⟩
  rw [cfg.fadingOPAPerturbed_eq_perturbedVec ε]
  refine majorizedBy_perturbedVec hI_ne (fun i hi ↦ ?_) (fun i hi ↦ ?_) (fun i hi ↦ ?_)
  · have hi' : cfg.groupOf i ∈ cfg.inactiveGroups := cfg.mem_biUnion_groups_iff.mp hi
    simp [fadingOPA_def, hi']
  · have hi' : cfg.groupOf i ∉ cfg.inactiveGroups := fun h ↦ hi (cfg.mem_biUnion_groups_iff.mpr h)
    simp only [fadingOPA_def, hi', ↓reduceIte]
    exact cfg.groupAvgPower_le_of_mem_activeGroups hlt (cfg.mem_activeGroups_iff.mpr hi')
  · have hu : cfg.groupOf i ∈ cfg.activeGroups :=
      cfg.mem_activeGroups_iff.mpr fun h ↦ hi (cfg.mem_biUnion_groups_iff.mpr h)
    exact div_nonneg (hε _ hu) (cfg.groupCardCastPos _).le

end AntennaGroupPartition

/-- `cfg.fadingOPA` maximizes any nonnegative-orthant Schur-concave monotone objective `f` over
`cfg.feasiblePowerSet`. -/
theorem isMaxOn_fadingOPA_of_isSchurConcaveOn_mono {m s : ℕ}
    (cfg : AntennaGroupPartition m s) {f : (Fin m → ℝ) → ℝ}
    (hf_schur : TauCeti.IsSchurConcaveOn {p : Fin m → ℝ | ∀ i, 0 ≤ p i} f)
    (hf_mono : ∀ ⦃p q : Fin m → ℝ⦄, (∀ i, 0 ≤ p i) → p ≤ q → f p ≤ f q) :
    IsMaxOn f cfg.feasiblePowerSet cfg.fadingOPA := by
  have hf_sc := TauCeti.isSchurConcaveOn_iff.mp hf_schur
  intro q hq; change f q ≤ f cfg.fadingOPA
  rw [cfg.mem_feasiblePowerSet_iff] at hq
  rcases le_or_gt (∑ j : Fin s, cfg.groupPower j) cfg.totalPower with hsum | hlt
  · let q_avg := cfg.pooledAvg ∅ q
    have hq_avg_nn : ∀ i : Fin m, 0 ≤ q_avg i := cfg.pooledAvg_nonneg ∅ hq.1
    have h1 : f q ≤ f q_avg := hf_sc hq_avg_nn hq.1 (cfg.majorizedBy_pooledAvg ∅ q)
    have hle : q_avg ≤ cfg.fadingOPA := fun i ↦ by
      rw [cfg.fadingOPA_eq_groupAvgPower_of_sum_le hsum i, AntennaGroupPartition.groupAvgPower_def]
      dsimp only [q_avg, AntennaGroupPartition.pooledAvg, AntennaGroupPartition.pooledBlock]
      simp only [Finset.notMem_empty, ↓reduceIte]
      exact div_le_div_of_nonneg_right (hq.2.2 (cfg.groupOf i))
        (cfg.groupCardCastPos (cfg.groupOf i)).le
    exact h1.trans (hf_mono hq_avg_nn hle)
  · let J := cfg.inactiveGroups
    let q_avg := cfg.pooledAvg J q
    let ε : Fin s → ℝ := fun u ↦ cfg.groupPower u - ∑ k ∈ cfg.groups u, q k
    have hq_avg_nn : ∀ i : Fin m, 0 ≤ q_avg i := cfg.pooledAvg_nonneg J hq.1
    have h1 : f q ≤ f q_avg := hf_sc hq_avg_nn hq.1 (cfg.majorizedBy_pooledAvg J q)
    have hε_nn : ∀ u ∈ cfg.activeGroups, 0 ≤ ε u := fun u _ ↦ sub_nonneg.mpr (hq.2.2 u)
    have hle_pert : q_avg ≤ cfg.fadingOPAPerturbed ε := fun i ↦ by
      dsimp only [q_avg, AntennaGroupPartition.pooledAvg, AntennaGroupPartition.pooledBlock,
        AntennaGroupPartition.fadingOPAPerturbed, J]
      split_ifs with hi
      · have hcard : ((cfg.inactiveGroups.biUnion cfg.groups).card : ℝ) =
            (cfg.remAntennas cfg.inactiveGroups : ℝ) := by
          exact_mod_cast (cfg.remAntennas_eq_card_biUnion cfg.inactiveGroups).symm
        rw [hcard]
        refine div_le_div_of_nonneg_right ?_
          (cfg.remAntennas_cast_pos (cfg.inactiveGroups_nonempty_of_lt hlt)).le
        have htot_split : (∑ k : Fin m, q k) =
            (∑ k ∈ cfg.inactiveGroups.biUnion cfg.groups, q k) +
              ∑ u ∈ cfg.activeGroups, ∑ k ∈ cfg.groups u, q k := by
          rw [← cfg.sum_biUnion_groups q, ← Finset.sum_add_sum_compl cfg.inactiveGroups,
            Finset.sum_biUnion fun j₁ _ j₂ _ hne ↦ cfg.pairwise_disjoint hne,
            cfg.compl_inactiveGroups]
        have hact_sum : (∑ u ∈ cfg.activeGroups, ∑ k ∈ cfg.groups u, q k) =
            (∑ u ∈ cfg.activeGroups, cfg.groupPower u) - ∑ u ∈ cfg.activeGroups, ε u := by
          simp only [ε, Finset.sum_sub_distrib, sub_sub_cancel]
        linarith [hq.2.1]
      · dsimp only [ε]; rw [sub_sub_cancel]
    have hpert_nn : ∀ i : Fin m, 0 ≤ cfg.fadingOPAPerturbed ε i :=
      fun i ↦ (hq_avg_nn i).trans (hle_pert i)
    exact (h1.trans (hf_mono hq_avg_nn hle_pert)).trans
      (hf_sc cfg.fadingOPA_nonneg hpert_nn
        (cfg.majorizedBy_fadingOPA_fadingOPAPerturbed hlt hε_nn))

/-- Uniform power allocation `uniformPower m cfg.totalPower` maximizes any nonnegative-orthant
Schur-concave monotone objective `f` over `cfg.tpcPowerSet`. -/
theorem isMaxOn_tpcPowerSet_uniformPower_of_isSchurConcaveOn_mono {m s : ℕ}
    (cfg : AntennaGroupPartition m s) {f : (Fin m → ℝ) → ℝ}
    (hf_schur : TauCeti.IsSchurConcaveOn {p : Fin m → ℝ | ∀ i, 0 ≤ p i} f)
    (hf_mono : ∀ ⦃p q : Fin m → ℝ⦄, (∀ i, 0 ≤ p i) → p ≤ q → f p ≤ f q) :
    IsMaxOn f cfg.tpcPowerSet (uniformPower m cfg.totalPower) := by
  have hf_sc := TauCeti.isSchurConcaveOn_iff.mp hf_schur
  intro q hq; change f q ≤ f (uniformPower m cfg.totalPower)
  rw [cfg.mem_tpcPowerSet_iff] at hq
  have hunif_nn : ∀ i : Fin m, 0 ≤ uniformPower m (∑ k : Fin m, q k) i :=
    uniformPower_nonneg (Finset.sum_nonneg fun i _ ↦ hq.1 i)
  exact (hf_sc hunif_nn hq.1 (majorizedBy_uniformPower q)).trans
    (hf_mono hunif_nn (uniformPower_mono hq.2))

/-- Per-group uniform power allocation `fun i ↦ cfg.groupAvgPower (cfg.groupOf i)` maximizes any
nonnegative-orthant Schur-concave monotone objective `f` over `cfg.pgpcPowerSet`. -/
theorem isMaxOn_pgpcPowerSet_groupAvgPower_of_isSchurConcaveOn_mono {m s : ℕ}
    (cfg : AntennaGroupPartition m s) {f : (Fin m → ℝ) → ℝ}
    (hf_schur : TauCeti.IsSchurConcaveOn {p : Fin m → ℝ | ∀ i, 0 ≤ p i} f)
    (hf_mono : ∀ ⦃p q : Fin m → ℝ⦄, (∀ i, 0 ≤ p i) → p ≤ q → f p ≤ f q) :
    IsMaxOn f cfg.pgpcPowerSet (fun i ↦ cfg.groupAvgPower (cfg.groupOf i)) := by
  have hf_sc := TauCeti.isSchurConcaveOn_iff.mp hf_schur
  intro q hq; change f q ≤ f (fun i ↦ cfg.groupAvgPower (cfg.groupOf i))
  rw [cfg.mem_pgpcPowerSet_iff] at hq
  let q_avg := cfg.pooledAvg ∅ q
  have hq_avg_nn : ∀ i : Fin m, 0 ≤ q_avg i := cfg.pooledAvg_nonneg ∅ hq.1
  have hle : q_avg ≤ fun i ↦ cfg.groupAvgPower (cfg.groupOf i) := fun i ↦ by
    dsimp only [q_avg, AntennaGroupPartition.pooledAvg, AntennaGroupPartition.pooledBlock,
      AntennaGroupPartition.groupAvgPower]
    simp only [Finset.notMem_empty, ↓reduceIte]
    exact div_le_div_of_nonneg_right (hq.2 (cfg.groupOf i))
      (cfg.groupCardCastPos (cfg.groupOf i)).le
  exact (hf_sc hq_avg_nn hq.1 (cfg.majorizedBy_pooledAvg ∅ q)).trans (hf_mono hq_avg_nn hle)

end Papers.arxiv_2305_01106
