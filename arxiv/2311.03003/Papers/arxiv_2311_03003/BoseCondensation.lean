module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu. M. Poluektov, A. A. Soroka, "Quantum
   distribution functions in systems with an arbitrary number of particles", arXiv:2311.03003
   (v1), https://arxiv.org/abs/2311.03003. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_03003.BoseLowTemp
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Topology.Order.IntermediateValue

/-!
# Section 3 (Thermodynamics): Bose Condensation-Analog Temperature `T_B`

Formalizes the excited-state boundary capacity, high-temperature capacity limit, exact existence
and uniqueness criteria for the condensation-analog temperature `T_B`, the phase
transition across `T_B`, the constant/non-increasing degeneracy counterexample, and a two-level
`Fin 2` non-vacuity witness of `arXiv:2311.03003v1` under standard Lean axioms.

## Main declarations

* `boseExcAtBoundary`, `boseMaxExcCapacity`: excited-state particle capacity along the
  ground-state depletion boundary `μ_B(T) = ε₀ - T θ_{0, max}` and its `T → +∞` limit.
* `exists_boseCondensationTemp_iff`, `unique_boseCondensationTemp`: exact existence criterion
  `N < boseMaxExcCapacity` and uniqueness for the condensation-analog temperature `T_B`.
* `boseCondensation_phase_transition`: phase transition across `T_B` (strictly positive ground
  occupancy for `0 < T < T_B`, ground depletion for `T ≥ T_B`, and boundary equilibrium).
* `boseMaxExcCapacity_eq_zero_of_le`, `no_boseCondensationTemp_of_le_ground`: counterexample
  showing no condensation temperature `T_B` exists when excited degeneracies satisfy `z_j ≤ z₀`.
* `bosePhaseTransition_witness`: explicit `Fin 2` non-vacuity witness with `z = ![2, 4]`,
  `ε = ![0, 1]`, and `N = 1 / 2`.

## Source correspondence

* Excited-state boundary capacity and condensation-analog temperature `T_B` (`\label{33}`,
  `Q-distribution-functions_2.tex:530-547`):
  `boseExcAtBoundary`, `boseMaxExcCapacity`, `exists_boseCondensationTemp_iff`,
  `unique_boseCondensationTemp`, `boseCondensation_phase_transition`,
  `boseMaxExcCapacity_eq_zero_of_le`, `no_boseCondensationTemp_of_le_ground`,
  `bosePhaseTransition_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_03003

open Filter Real Set Topology

/-! ### Excited-state boundary capacity and condensation-analog temperature `T_B` -/

/-- Excited-state particle capacity at the ground-state depletion boundary
`μ_B(T) = ε j₀ - T * boseThetaMax (z j₀)`. -/
noncomputable def boseExcAtBoundary {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (ε z : ι → ℝ) (j₀ : ι) (T : ℝ) : ℝ :=
  ∑ j ∈ s.erase j₀, z j * boseExactDist (z j) (boseThetaMax (z j₀) + (ε j - ε j₀) / T)

/-- Definitional equality for `boseExcAtBoundary`. -/
theorem boseExcAtBoundary_def {ι : Type*} [DecidableEq ι] :
    @boseExcAtBoundary ι _ = fun s ε z j₀ T ↦
      ∑ j ∈ s.erase j₀, z j * boseExactDist (z j) (boseThetaMax (z j₀) + (ε j - ε j₀) / T) := by
  rfl

/-- Applied formula for `boseExcAtBoundary`. -/
@[simp] theorem boseExcAtBoundary_apply {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (ε z : ι → ℝ) (j₀ : ι) (T : ℝ) :
    boseExcAtBoundary s ε z j₀ T =
      ∑ j ∈ s.erase j₀, z j * boseExactDist (z j) (boseThetaMax (z j₀) + (ε j - ε j₀) / T) := by
  rfl

/-- High-temperature limiting capacity `∑_{j ≠ j₀} z_j * n(z_j, θ_{j₀ max})` of all excited
levels at the condensation boundary. -/
noncomputable def boseMaxExcCapacity {ι : Type*} [DecidableEq ι] (s : Finset ι) (z : ι → ℝ)
    (j₀ : ι) : ℝ :=
  ∑ j ∈ s.erase j₀, z j * boseExactDist (z j) (boseThetaMax (z j₀))

/-- Definitional equality for `boseMaxExcCapacity`. -/
theorem boseMaxExcCapacity_def {ι : Type*} [DecidableEq ι] :
    @boseMaxExcCapacity ι _ =
      fun s z j₀ ↦ ∑ j ∈ s.erase j₀, z j * boseExactDist (z j) (boseThetaMax (z j₀)) := by rfl

/-- Applied formula for `boseMaxExcCapacity`. -/
@[simp] theorem boseMaxExcCapacity_apply {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (z : ι → ℝ) (j₀ : ι) :
    boseMaxExcCapacity s z j₀ =
      ∑ j ∈ s.erase j₀, z j * boseExactDist (z j) (boseThetaMax (z j₀)) := by rfl

private theorem boseExcAtBoundary_monotoneOn {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (ε z : ι → ℝ) {j₀ : ι} (hground : ∀ j ∈ s, j ≠ j₀ → ε j₀ < ε j) (hz₀ : 1 < z j₀)
    (hz : ∀ j ∈ s, 0 < z j) :
    MonotoneOn (boseExcAtBoundary s ε z j₀) (Ioi 0) := by
  intro T₁ (hT₁ : 0 < T₁) T₂ (hT₂ : 0 < T₂) hle
  simp only [boseExcAtBoundary_apply]
  refine Finset.sum_le_sum fun j hj ↦
    mul_le_mul_of_nonneg_left ?_ (hz j (Finset.mem_of_mem_erase hj)).le
  have hgap : 0 < ε j - ε j₀ :=
    sub_pos.mpr (hground j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj))
  have hθ₂ : 0 < boseThetaMax (z j₀) + (ε j - ε j₀) / T₂ :=
    add_pos (boseThetaMax_pos hz₀) (div_pos hgap hT₂)
  have hθ_le : boseThetaMax (z j₀) + (ε j - ε j₀) / T₂ ≤
      boseThetaMax (z j₀) + (ε j - ε j₀) / T₁ :=
    add_le_add_right (div_le_div_of_nonneg_left hgap.le hT₁ hle) _
  by_cases hzk : 1 < z j
  · exact antitoneOn_boseExactDist hzk hθ₂ (hθ₂.trans_le hθ_le) hθ_le
  · simp [boseExactDist_eq_zero_of_le_one (not_lt.mp hzk)]

private theorem boseExcAtBoundary_strictMono_of_pos {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (ε z : ι → ℝ) {j₀ : ι} (hground : ∀ j ∈ s, j ≠ j₀ → ε j₀ < ε j) (hz₀ : 1 < z j₀)
    (hz : ∀ j ∈ s, 0 < z j) {T₁ T₂ : ℝ} (hT₁ : 0 < T₁) (hlt : T₁ < T₂)
    (hpos : 0 < boseExcAtBoundary s ε z j₀ T₁) :
    boseExcAtBoundary s ε z j₀ T₁ < boseExcAtBoundary s ε z j₀ T₂ := by
  have hT₂ : 0 < T₂ := hT₁.trans hlt
  rw [boseExcAtBoundary_apply] at hpos
  obtain ⟨j, hj, hjp⟩ := Finset.sum_pos_iff_of_nonneg
    (fun k hk ↦ mul_nonneg (hz k (Finset.mem_of_mem_erase hk)).le (boseExactDist_nonneg _ _))
    |>.mp hpos
  have hdist_pos : 0 < boseExactDist (z j) (boseThetaMax (z j₀) + (ε j - ε j₀) / T₁) :=
    pos_of_mul_pos_right hjp (hz j (Finset.mem_of_mem_erase hj)).le
  have hz1 : 1 < z j := by
    by_contra hle1
    rw [boseExactDist_eq_zero_of_le_one (not_lt.mp hle1)] at hdist_pos
    exact lt_irrefl 0 hdist_pos
  have hθ₁ := (boseExactDist_pos_iff hz1).mp hdist_pos
  have hgap : 0 < ε j - ε j₀ :=
    sub_pos.mpr (hground j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj))
  have hθ₂ : 0 < boseThetaMax (z j₀) + (ε j - ε j₀) / T₂ :=
    add_pos (boseThetaMax_pos hz₀) (div_pos hgap hT₂)
  have hθ_lt : boseThetaMax (z j₀) + (ε j - ε j₀) / T₂ <
      boseThetaMax (z j₀) + (ε j - ε j₀) / T₁ :=
    add_lt_add_right (div_lt_div_of_pos_left hgap hT₁ hlt) _
  have hstrict : boseExactDist (z j) (boseThetaMax (z j₀) + (ε j - ε j₀) / T₁) <
      boseExactDist (z j) (boseThetaMax (z j₀) + (ε j - ε j₀) / T₂) :=
    strictAntiOn_boseExactDist hz1 ⟨hθ₂, (hθ_lt.trans hθ₁.2).le⟩ ⟨hθ₁.1, hθ₁.2.le⟩ hθ_lt
  simp only [boseExcAtBoundary_apply]
  refine Finset.sum_lt_sum (fun k hk ↦ mul_le_mul_of_nonneg_left ?_
    (hz k (Finset.mem_of_mem_erase hk)).le)
    ⟨j, hj, mul_lt_mul_of_pos_left hstrict (hz j (Finset.mem_of_mem_erase hj))⟩
  have hkgap : 0 < ε k - ε j₀ :=
    sub_pos.mpr (hground k (Finset.mem_of_mem_erase hk) (Finset.ne_of_mem_erase hk))
  have hkθ₂ : 0 < boseThetaMax (z j₀) + (ε k - ε j₀) / T₂ :=
    add_pos (boseThetaMax_pos hz₀) (div_pos hkgap hT₂)
  have hkθ_le : boseThetaMax (z j₀) + (ε k - ε j₀) / T₂ ≤
      boseThetaMax (z j₀) + (ε k - ε j₀) / T₁ :=
    add_le_add_right (div_le_div_of_nonneg_left hkgap.le hT₁ hlt.le) _
  by_cases hzk : 1 < z k
  · exact antitoneOn_boseExactDist hzk hkθ₂ (hkθ₂.trans_le hkθ_le) hkθ_le
  · simp [boseExactDist_eq_zero_of_le_one (not_lt.mp hzk)]

private theorem boseExcAtBoundary_le_max {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (ε z : ι → ℝ) {j₀ : ι} (hground : ∀ j ∈ s, j ≠ j₀ → ε j₀ < ε j) (hz₀ : 1 < z j₀)
    (hz : ∀ j ∈ s, 0 < z j) {T : ℝ} (hT : 0 < T) :
    boseExcAtBoundary s ε z j₀ T ≤ boseMaxExcCapacity s z j₀ := by
  simp only [boseExcAtBoundary_apply, boseMaxExcCapacity_apply]
  refine Finset.sum_le_sum fun j hj ↦
    mul_le_mul_of_nonneg_left ?_ (hz j (Finset.mem_of_mem_erase hj)).le
  have hgap : 0 < ε j - ε j₀ :=
    sub_pos.mpr (hground j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj))
  have hθ0 : 0 < boseThetaMax (z j₀) := boseThetaMax_pos hz₀
  have hθ_le : boseThetaMax (z j₀) ≤ boseThetaMax (z j₀) + (ε j - ε j₀) / T :=
    le_add_of_nonneg_right (div_pos hgap hT).le
  by_cases hzk : 1 < z j
  · exact antitoneOn_boseExactDist hzk hθ0 (hθ0.trans_le hθ_le) hθ_le
  · simp [boseExactDist_eq_zero_of_le_one (not_lt.mp hzk)]

private theorem boseExcAtBoundary_lt_max_of_pos {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (ε z : ι → ℝ) {j₀ : ι} (hground : ∀ j ∈ s, j ≠ j₀ → ε j₀ < ε j) (hz₀ : 1 < z j₀)
    (hz : ∀ j ∈ s, 0 < z j) {T : ℝ} (hT : 0 < T)
    (hpos : 0 < boseExcAtBoundary s ε z j₀ T) :
    boseExcAtBoundary s ε z j₀ T < boseMaxExcCapacity s z j₀ := by
  rw [boseExcAtBoundary_apply] at hpos
  obtain ⟨j, hj, hjp⟩ := Finset.sum_pos_iff_of_nonneg
    (fun k hk ↦ mul_nonneg (hz k (Finset.mem_of_mem_erase hk)).le (boseExactDist_nonneg _ _))
    |>.mp hpos
  have hdist_pos : 0 < boseExactDist (z j) (boseThetaMax (z j₀) + (ε j - ε j₀) / T) :=
    pos_of_mul_pos_right hjp (hz j (Finset.mem_of_mem_erase hj)).le
  have hz1 : 1 < z j := by
    by_contra hle1
    rw [boseExactDist_eq_zero_of_le_one (not_lt.mp hle1)] at hdist_pos
    exact lt_irrefl 0 hdist_pos
  have hθ₁ := (boseExactDist_pos_iff hz1).mp hdist_pos
  have hgap : 0 < ε j - ε j₀ :=
    sub_pos.mpr (hground j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj))
  have hθ0 : 0 < boseThetaMax (z j₀) := boseThetaMax_pos hz₀
  have hθ_lt : boseThetaMax (z j₀) < boseThetaMax (z j₀) + (ε j - ε j₀) / T :=
    lt_add_of_pos_right _ (div_pos hgap hT)
  have hstrict : boseExactDist (z j) (boseThetaMax (z j₀) + (ε j - ε j₀) / T) <
      boseExactDist (z j) (boseThetaMax (z j₀)) :=
    strictAntiOn_boseExactDist hz1 ⟨hθ0, (hθ_lt.trans hθ₁.2).le⟩ ⟨hθ₁.1, hθ₁.2.le⟩ hθ_lt
  simp only [boseExcAtBoundary_apply, boseMaxExcCapacity_apply]
  refine Finset.sum_lt_sum (fun k hk ↦ mul_le_mul_of_nonneg_left ?_
    (hz k (Finset.mem_of_mem_erase hk)).le)
    ⟨j, hj, mul_lt_mul_of_pos_left hstrict (hz j (Finset.mem_of_mem_erase hj))⟩
  have hkgap : 0 < ε k - ε j₀ :=
    sub_pos.mpr (hground k (Finset.mem_of_mem_erase hk) (Finset.ne_of_mem_erase hk))
  have hkθ_le : boseThetaMax (z j₀) ≤ boseThetaMax (z j₀) + (ε k - ε j₀) / T :=
    le_add_of_nonneg_right (div_pos hkgap hT).le
  by_cases hzk : 1 < z k
  · exact antitoneOn_boseExactDist hzk hθ0 (hθ0.trans_le hkθ_le) hkθ_le
  · simp [boseExactDist_eq_zero_of_le_one (not_lt.mp hzk)]

private theorem continuousOn_boseExcAtBoundary {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (ε z : ι → ℝ) {j₀ : ι} (hground : ∀ j ∈ s, j ≠ j₀ → ε j₀ < ε j) (hz₀ : 1 < z j₀) :
    ContinuousOn (boseExcAtBoundary s ε z j₀) (Ioi 0) := by
  classical
  simp only [boseExcAtBoundary_def]
  have hgen : ∀ t : Finset ι, (∀ j ∈ t, ε j₀ < ε j) →
      ContinuousOn (fun T ↦ ∑ j ∈ t,
        z j * boseExactDist (z j) (boseThetaMax (z j₀) + (ε j - ε j₀) / T)) (Ioi 0) := by
    intro t ht
    revert ht
    induction t using Finset.induction_on with
    | empty => intro _; simp [continuousOn_const]
    | @insert a t ha ih =>
      intro ht
      simp only [Finset.sum_insert ha]
      refine ContinuousOn.add (ContinuousOn.mul continuousOn_const ?_)
        (ih fun j hj ↦ ht j (Finset.mem_insert_of_mem hj))
      refine (continuousOn_boseExactDist (z a)).comp
        (continuousOn_const.add
          (continuousOn_const.div continuousOn_id fun _ ht' ↦ ne_of_gt ht'))
        fun T (hT : 0 < T) ↦ ?_
      exact add_pos (boseThetaMax_pos hz₀)
        (div_pos (sub_pos.mpr (ht a (Finset.mem_insert_self a t))) hT)
  exact hgen (s.erase j₀) fun j hj ↦
    hground j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj)

private theorem tendsto_boseExcAtBoundary_atTop {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (ε z : ι → ℝ) {j₀ : ι} (hz₀ : 1 < z j₀) :
    Tendsto (boseExcAtBoundary s ε z j₀) atTop (𝓝 (boseMaxExcCapacity s z j₀)) := by
  classical
  simp only [boseExcAtBoundary_def, boseMaxExcCapacity_def]
  have hterm (j : ι) : Tendsto (fun T : ℝ ↦
      z j * boseExactDist (z j) (boseThetaMax (z j₀) + (ε j - ε j₀) / T)) atTop
      (𝓝 (z j * boseExactDist (z j) (boseThetaMax (z j₀)))) := by
    refine tendsto_const_nhds.mul ?_
    have hcont : ContinuousAt (boseExactDist (z j)) (boseThetaMax (z j₀)) :=
      (continuousOn_boseExactDist (z j)).continuousAt (Ioi_mem_nhds (boseThetaMax_pos hz₀))
    have hlim : Tendsto (fun T : ℝ ↦ boseThetaMax (z j₀) + (ε j - ε j₀) / T) atTop
        (𝓝 (boseThetaMax (z j₀))) := by
      simpa using tendsto_const_nhds.add
        ((tendsto_const_nhds (x := ε j - ε j₀)).div_atTop tendsto_id)
    exact hcont.tendsto.comp hlim
  induction (s.erase j₀) using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hterm a).add ih

/-- Exact existence criterion for the condensation-analog temperature `T_B`: `T_B > 0` solving
`boseExcAtBoundary s ε z j₀ T_B = N` exists iff `N < boseMaxExcCapacity s z j₀`. -/
theorem exists_boseCondensationTemp_iff {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (ε z : ι → ℝ) {j₀ : ι} (hground : ∀ j ∈ s, j ≠ j₀ → ε j₀ < ε j) (hz₀ : 1 < z j₀)
    (hz : ∀ j ∈ s, 0 < z j) {N : ℝ} (hN : 0 < N) :
    (∃ T_B > 0, boseExcAtBoundary s ε z j₀ T_B = N) ↔ N < boseMaxExcCapacity s z j₀ := by
  constructor
  · rintro ⟨T_B, hTB, hTB_eq⟩
    rw [← hTB_eq]
    exact boseExcAtBoundary_lt_max_of_pos s ε z hground hz₀ hz hTB (hTB_eq.symm ▸ hN)
  · intro hcap
    let T_lo : ℝ := if h : (s.erase j₀).Nonempty then
      (s.erase j₀).inf' h fun j ↦ (ε j - ε j₀) / max 1 (boseThetaMax (z j)) else 1
    have hT_lo : 0 < T_lo := by
      dsimp [T_lo]
      split_ifs with h
      · refine (Finset.lt_inf'_iff h).mpr fun j hj ↦ div_pos ?_ ?_
        · exact sub_pos.mpr (hground j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj))
        · exact lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      · exact zero_lt_one
    have hg_lo : boseExcAtBoundary s ε z j₀ T_lo = 0 := by
      rw [boseExcAtBoundary_apply]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hnon : (s.erase j₀).Nonempty := ⟨j, hj⟩
      have hle : T_lo ≤ (ε j - ε j₀) / max 1 (boseThetaMax (z j)) := by
        dsimp [T_lo]; rw [dite_eq_left hnon]; exact Finset.inf'_le _ hj
      have hm_pos : 0 < max 1 (boseThetaMax (z j)) :=
        lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      have hmul : T_lo * max 1 (boseThetaMax (z j)) ≤ ε j - ε j₀ := (le_div_iff₀ hm_pos).mp hle
      have hdiv : max 1 (boseThetaMax (z j)) ≤ (ε j - ε j₀) / T_lo :=
        (le_div_iff₀' hT_lo).mpr hmul
      have hθ : boseThetaMax (z j) ≤ boseThetaMax (z j₀) + (ε j - ε j₀) / T_lo := by
        linarith [boseThetaMax_pos hz₀, le_max_right (1 : ℝ) (boseThetaMax (z j))]
      rw [boseExactDist_eq_zero_of_boseThetaMax_le (z j) hθ, mul_zero]
    obtain ⟨T_hi, hThi_gt, hThi_lo⟩ :=
      (((tendsto_boseExcAtBoundary_atTop s ε z hz₀).eventually (eventually_gt_nhds hcap)).and
        (eventually_gt_atTop T_lo)).exists
    obtain ⟨T_B, hTB_mem, hTB_eq⟩ := intermediate_value_Icc hThi_lo.le
      ((continuousOn_boseExcAtBoundary s ε z hground hz₀).mono fun _ hx ↦ hT_lo.trans_le hx.1)
      ⟨hg_lo.le.trans hN.le, hThi_gt.le⟩
    exact ⟨T_B, hT_lo.trans_le hTB_mem.1, hTB_eq⟩

/-- Uniqueness of the condensation-analog temperature `T_B > 0` for `N > 0`. -/
theorem unique_boseCondensationTemp {ι : Type*} [DecidableEq ι] (s : Finset ι) (ε z : ι → ℝ)
    {j₀ : ι} (hground : ∀ j ∈ s, j ≠ j₀ → ε j₀ < ε j) (hz₀ : 1 < z j₀) (hz : ∀ j ∈ s, 0 < z j)
    {N T₁ T₂ : ℝ} (hN : 0 < N) (hT₁ : 0 < T₁) (hT₂ : 0 < T₂)
    (h₁ : boseExcAtBoundary s ε z j₀ T₁ = N) (h₂ : boseExcAtBoundary s ε z j₀ T₂ = N) :
    T₁ = T₂ := by
  rcases lt_trichotomy T₁ T₂ with hlt | rfl | hgt
  · have := boseExcAtBoundary_strictMono_of_pos s ε z hground hz₀ hz hT₁ hlt (h₁.symm ▸ hN)
    linarith
  · rfl
  · have := boseExcAtBoundary_strictMono_of_pos s ε z hground hz₀ hz hT₂ hgt (h₂.symm ▸ hN)
    linarith

/-- Phase transition at the condensation-analog temperature `T_B`: ground occupancy is strictly
positive for `0 < T < T_B`, vanishes at and above `T_B`, and at `T_B` the equilibrium active
excited levels satisfy `θ_j(n_j(T_B)) - θ_{1,max} = (ε_j - ε_1) / T_B`. -/
theorem boseCondensation_phase_transition {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (ε z : ι → ℝ) {j₀ : ι} (hj₀ : j₀ ∈ s) (hground : ∀ j ∈ s, j ≠ j₀ → ε j₀ < ε j)
    (hz₀ : 1 < z j₀) (hz : ∀ j ∈ s, 0 < z j) {N T_B : ℝ} (hN : 0 < N) (hTB : 0 < T_B)
    (hTB_eq : boseExcAtBoundary s ε z j₀ T_B = N) :
    (boseFixedChemPot s ε z N T_B = ε j₀ - T_B * boseThetaMax (z j₀) ∧
        boseEqDist z ε T_B (boseFixedChemPot s ε z N T_B) j₀ = 0 ∧
        ∑ j ∈ s.erase j₀, z j * boseEqDist z ε T_B (boseFixedChemPot s ε z N T_B) j = N ∧
        ∀ j ∈ s.erase j₀, 0 < boseEqDist z ε T_B (boseFixedChemPot s ε z N T_B) j →
          boseGammaTheta (z j) (boseEqDist z ε T_B (boseFixedChemPot s ε z N T_B) j) -
            boseThetaMax (z j₀) = (ε j - ε j₀) / T_B) ∧
      (∀ T ∈ Ioo 0 T_B,
        ε j₀ - T * boseThetaMax (z j₀) < boseFixedChemPot s ε z N T ∧
          0 < z j₀ * boseEqDist z ε T (boseFixedChemPot s ε z N T) j₀) ∧
      (∀ T ≥ T_B,
        boseFixedChemPot s ε z N T ≤ ε j₀ - T * boseThetaMax (z j₀) ∧
          z j₀ * boseEqDist z ε T (boseFixedChemPot s ε z N T) j₀ = 0) := by
  have hmin : ∀ j ∈ s, ε j₀ ≤ ε j := fun j hj ↦
    (eq_or_ne j j₀).elim (fun h ↦ h ▸ le_rfl) fun h ↦ (hground j hj h).le
  have hθm0 : 0 < boseThetaMax (z j₀) := boseThetaMax_pos hz₀
  have hboundary_eq : ∀ {T : ℝ}, 0 < T →
      boseEqParticles s ε z T (ε j₀ - T * boseThetaMax (z j₀)) =
        boseExcAtBoundary s ε z j₀ T := by
    intro T hT
    rw [boseEqParticles_apply, ← Finset.add_sum_erase s _ hj₀, boseExcAtBoundary_apply]
    have h0 :
        z j₀ * boseExactDist (z j₀) ((ε j₀ - (ε j₀ - T * boseThetaMax (z j₀))) / T) = 0 := by
      rw [show (ε j₀ - (ε j₀ - T * boseThetaMax (z j₀))) / T = boseThetaMax (z j₀) by
        field_simp [hT.ne']; ring, boseExactDist_eq_zero_of_boseThetaMax_le _ le_rfl, mul_zero]
    rw [h0, zero_add]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show (ε j - (ε j₀ - T * boseThetaMax (z j₀))) / T =
      boseThetaMax (z j₀) + (ε j - ε j₀) / T by field_simp [hT.ne']; ring]
  let μ_B : ℝ := ε j₀ - T_B * boseThetaMax (z j₀)
  have hμB_lt : μ_B < ε j₀ := by nlinarith
  have hμB_tot : boseEqParticles s ε z T_B μ_B = N := (hboundary_eq hTB).trans hTB_eq
  have hμB_eq : boseFixedChemPot s ε z N T_B = μ_B :=
    (boseFixedChemPot_unique s ε z hj₀ hmin hz hN hTB hμB_lt hμB_tot).symm
  refine ⟨⟨hμB_eq, ?_, ?_, ?_⟩, fun T ⟨hT0, hTTB⟩ ↦ ?_, fun T hTB_le ↦ ?_⟩
  · rw [hμB_eq, boseEqDist_apply, show (ε j₀ - μ_B) / T_B = boseThetaMax (z j₀) by
      dsimp [μ_B]; field_simp [hTB.ne']; ring,
      boseExactDist_eq_zero_of_boseThetaMax_le _ le_rfl]
  · rw [hμB_eq]
    simpa [boseEqDist_apply, show ∀ j, (ε j - μ_B) / T_B =
      boseThetaMax (z j₀) + (ε j - ε j₀) / T_B by
        intro j; dsimp [μ_B]; field_simp [hTB.ne']; ring] using hTB_eq
  · intro j hj hpos
    rw [hμB_eq, boseEqDist_apply] at hpos ⊢
    have hz1 : 1 < z j := by
      by_contra hle1
      rw [boseExactDist_eq_zero_of_le_one (not_lt.mp hle1)] at hpos
      exact lt_irrefl 0 hpos
    obtain ⟨hθj0, hθjm⟩ := (boseExactDist_pos_iff hz1).mp hpos
    rw [boseGammaTheta_boseExactDist hz1 hθj0 hθjm, show (ε j - μ_B) / T_B =
      boseThetaMax (z j₀) + (ε j - ε j₀) / T_B by dsimp [μ_B]; field_simp [hTB.ne']; ring]
    ring
  · let μstar : ℝ := ε j₀ - T * boseThetaMax (z j₀)
    have hμstar : μstar < ε j₀ := by nlinarith
    have hlt_N : boseEqParticles s ε z T μstar < N := by
      rw [hboundary_eq hT0, ← hTB_eq]
      by_cases hg0 : 0 < boseExcAtBoundary s ε z j₀ T
      · exact boseExcAtBoundary_strictMono_of_pos s ε z hground hz₀ hz hT0 hTTB hg0
      · have heq0 : boseExcAtBoundary s ε z j₀ T = 0 := by
          have hnonneg : 0 ≤ boseExcAtBoundary s ε z j₀ T := Finset.sum_nonneg fun j hj ↦
            mul_nonneg (hz j (Finset.mem_of_mem_erase hj)).le (boseExactDist_nonneg _ _)
          linarith [not_lt.mp hg0]
        linarith
    obtain ⟨hμ_lt, hμ_eq⟩ := boseFixedChemPot_spec s ε z hj₀ hmin hz₀ hz hN hT0
    have hμ_gt : μstar < boseFixedChemPot s ε z N T := by
      by_contra hle
      have hmono := boseEqParticles_monotoneOn s ε z hmin hz hT0 hμ_lt hμstar (not_lt.mp hle)
      linarith
    have hθ_pos : 0 < (ε j₀ - boseFixedChemPot s ε z N T) / T :=
      div_pos (sub_pos.mpr hμ_lt) hT0
    have hθ_lt : (ε j₀ - boseFixedChemPot s ε z N T) / T < boseThetaMax (z j₀) := by
      have h1 : ε j₀ - boseFixedChemPot s ε z N T < T * boseThetaMax (z j₀) := by
        dsimp [μstar] at hμ_gt; linarith
      exact (div_lt_iff₀ hT0).mpr (by linarith)
    refine ⟨hμ_gt, mul_pos (hz j₀ hj₀) ?_⟩
    rw [boseEqDist_apply]
    exact (boseExactDist_pos_iff hz₀).mpr ⟨hθ_pos, hθ_lt⟩
  · have hT0 : 0 < T := hTB.trans_le hTB_le
    let μstar : ℝ := ε j₀ - T * boseThetaMax (z j₀)
    have hμstar : μstar < ε j₀ := by nlinarith
    have hge_N : N ≤ boseEqParticles s ε z T μstar := by
      rw [hboundary_eq hT0, ← hTB_eq]
      exact boseExcAtBoundary_monotoneOn s ε z hground hz₀ hz hTB hT0 hTB_le
    obtain ⟨hμ_lt, hμ_eq⟩ := boseFixedChemPot_spec s ε z hj₀ hmin hz₀ hz hN hT0
    have hμ_le : boseFixedChemPot s ε z N T ≤ μstar := by
      by_contra hgt
      have hlt := not_le.mp hgt
      have hstrict := boseEqParticles_strictMono_of_pos s ε z hmin hz hT0 hμ_lt hlt
        (hN.trans_le hge_N)
      linarith
    have hθ_ge : boseThetaMax (z j₀) ≤ (ε j₀ - boseFixedChemPot s ε z N T) / T := by
      have h1 : T * boseThetaMax (z j₀) ≤ ε j₀ - boseFixedChemPot s ε z N T := by
        dsimp [μstar] at hμ_le; linarith
      exact (le_div_iff₀' hT0).mpr h1
    refine ⟨hμ_le, ?_⟩
    rw [boseEqDist_apply, boseExactDist_eq_zero_of_boseThetaMax_le (z j₀) hθ_ge, mul_zero]

/-- When no excited state has degeneracy exceeding the ground level
(`∀ j ∈ s.erase j₀, z j ≤ z j₀`), the maximum excited capacity vanishes. -/
theorem boseMaxExcCapacity_eq_zero_of_le {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (z : ι → ℝ) {j₀ : ι} (hz_le : ∀ j ∈ s.erase j₀, z j ≤ z j₀) :
    boseMaxExcCapacity s z j₀ = 0 := by
  rw [boseMaxExcCapacity_apply]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  by_cases hzj : 1 < z j
  · have hθ : boseThetaMax (z j) ≤ boseThetaMax (z j₀) := by
      rw [boseThetaMax_apply, boseThetaMax_apply]
      have hd := (strictMonoOn_digamma).monotoneOn (by linarith : (0 : ℝ) < z j)
        (by linarith [hz_le j hj] : (0 : ℝ) < z j₀) (hz_le j hj)
      linarith
    rw [boseExactDist_eq_zero_of_boseThetaMax_le (z j) hθ, mul_zero]
  · rw [boseExactDist_eq_zero_of_le_one (not_lt.mp hzj), mul_zero]

/-- Constant-degeneracy (and non-increasing degeneracy) counterexample: if `z j ≤ z j₀` for all
excited levels, no condensation temperature `T_B` exists for any `N > 0` and the ground level
remains positively occupied for all `T > 0`. -/
theorem no_boseCondensationTemp_of_le_ground {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (ε z : ι → ℝ) {j₀ : ι} (hj₀ : j₀ ∈ s) (hground : ∀ j ∈ s, j ≠ j₀ → ε j₀ < ε j)
    (hz₀ : 1 < z j₀) (hz : ∀ j ∈ s, 0 < z j) {N : ℝ} (hN : 0 < N)
    (hz_le : ∀ j ∈ s.erase j₀, z j ≤ z j₀) :
    (¬ ∃ T_B > 0, boseExcAtBoundary s ε z j₀ T_B = N) ∧
      ∀ T > 0, 0 < z j₀ * boseEqDist z ε T (boseFixedChemPot s ε z N T) j₀ := by
  have hcap : boseMaxExcCapacity s z j₀ = 0 := boseMaxExcCapacity_eq_zero_of_le s z hz_le
  refine ⟨?_, fun T hT ↦ ?_⟩
  · rw [exists_boseCondensationTemp_iff s ε z hground hz₀ hz hN, hcap]
    exact not_lt_of_ge hN.le
  · have hmin : ∀ j ∈ s, ε j₀ ≤ ε j := fun j hj ↦
      (eq_or_ne j j₀).elim (fun h ↦ h ▸ le_rfl) fun h ↦ (hground j hj h).le
    let μstar : ℝ := ε j₀ - T * boseThetaMax (z j₀)
    have hμstar : μstar < ε j₀ := by nlinarith [boseThetaMax_pos hz₀]
    have htot_star : boseEqParticles s ε z T μstar = 0 := by
      rw [boseEqParticles_apply, ← Finset.add_sum_erase s _ hj₀]
      have h0 : z j₀ * boseExactDist (z j₀) ((ε j₀ - μstar) / T) = 0 := by
        rw [show (ε j₀ - μstar) / T = boseThetaMax (z j₀) by
          dsimp [μstar]; field_simp [hT.ne']; ring,
          boseExactDist_eq_zero_of_boseThetaMax_le _ le_rfl, mul_zero]
      have hrest : ∑ j ∈ s.erase j₀, z j * boseExactDist (z j) ((ε j - μstar) / T) = 0 := by
        have hle := boseExcAtBoundary_le_max s ε z hground hz₀ hz hT
        rw [hcap] at hle
        have heq : ∑ j ∈ s.erase j₀, z j * boseExactDist (z j) ((ε j - μstar) / T) =
            boseExcAtBoundary s ε z j₀ T := by
          rw [boseExcAtBoundary_apply]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [show (ε j - μstar) / T = boseThetaMax (z j₀) + (ε j - ε j₀) / T by
            dsimp [μstar]; field_simp [hT.ne']; ring]
        have hnonneg : 0 ≤ boseExcAtBoundary s ε z j₀ T := Finset.sum_nonneg fun j hj ↦
          mul_nonneg (hz j (Finset.mem_of_mem_erase hj)).le (boseExactDist_nonneg _ _)
        linarith
      linarith
    obtain ⟨hμ_lt, hμ_eq⟩ := boseFixedChemPot_spec s ε z hj₀ hmin hz₀ hz hN hT
    have hμ_gt : μstar < boseFixedChemPot s ε z N T := by
      by_contra hle
      have hmono := boseEqParticles_monotoneOn s ε z hmin hz hT hμ_lt hμstar (not_lt.mp hle)
      linarith
    refine mul_pos (hz j₀ hj₀) ?_
    rw [boseEqDist_apply]
    refine (boseExactDist_pos_iff hz₀).mpr ⟨div_pos (sub_pos.mpr hμ_lt) hT, ?_⟩
    exact (div_lt_iff₀ hT).mpr (by dsimp [μstar] at hμ_gt; linarith)

/-- Concrete non-vacuity witness on `Fin 2` (`z = ![2, 4]`, `ε = ![0, 1]`, `N = 1/2`),
satisfying `N < boseMaxExcCapacity` and exhibiting both onset temperature `T₁ = 6/7` and
condensation-analog temperature `T_B > T₁`. -/
theorem bosePhaseTransition_witness :
    let s : Finset (Fin 2) := Finset.univ
    let z : Fin 2 → ℝ := ![2, 4]
    let ε : Fin 2 → ℝ := ![0, 1]
    let N : ℝ := 1 / 2
    N < boseMaxExcCapacity s z 0 ∧
      (∀ T ∈ Ioc (0 : ℝ) (boseOnsetTemp ε z 0 1 N),
        boseFixedChemPot s ε z N T = -T * boseGammaTheta 2 (1 / 4) ∧
          boseEqDist z ε T (boseFixedChemPot s ε z N T) 1 = 0) ∧
      (∀ T > boseOnsetTemp ε z 0 1 N,
        2 * boseEqDist z ε T (boseFixedChemPot s ε z N T) 0 < N) ∧
      (∃! T_B : ℝ, 0 < T_B ∧ boseExcAtBoundary s ε z 0 T_B = N ∧
        boseOnsetTemp ε z 0 1 N < T_B) := by
  intro s z ε N
  have hground : ∀ j ∈ s, j ≠ 0 → ε 0 < ε j := fun j _ hj ↦ by
    fin_cases j
    · exact absurd rfl hj
    · norm_num [ε]
  have hz₀ : 1 < z 0 := by norm_num [z]
  have hz : ∀ j ∈ s, 0 < z j := fun j _ ↦ by fin_cases j <;> norm_num [z]
  have hN : 0 < N := by norm_num [N]
  have hθmax2 : boseThetaMax (z 0) = 1 := by
    have h := boseThetaMax_nat (z := 2) (by omega)
    simpa [z] using h
  have hθmax4 : boseThetaMax (z 1) = 11 / 6 := by
    have h := boseThetaMax_nat (z := 4) (by omega)
    norm_num [Finset.sum_Icc_succ_top] at h
    simpa [z] using h
  have hgt_quarter : (1 / 4 : ℝ) < boseExactDist 4 1 := by
    have hgam : boseGammaTheta 4 (1 / 4) = 13 / 12 := by
      have h := boseGammaTheta_nat (z := 4) (by omega) (n := 1 / 4) (by norm_num)
      rw [boseGammaTheta_apply]
      norm_num [Finset.sum_Icc_succ_top] at h ⊢
      exact h
    have h13 : boseExactDist 4 (13 / 12) = 1 / 4 := by
      rw [← hgam]
      exact boseExactDist_boseGammaTheta (by norm_num) (by norm_num)
    have hθm4 : boseThetaMax 4 = 11 / 6 := by simpa [z] using hθmax4
    rw [← h13]
    exact strictAntiOn_boseExactDist (by norm_num) ⟨by norm_num, by linarith [hθm4]⟩
      ⟨by norm_num, by linarith [hθm4]⟩ (by norm_num)
  have hcap : N < boseMaxExcCapacity s z 0 := by
    have herase : s.erase 0 = {1} := by decide
    rw [boseMaxExcCapacity_apply, herase, Finset.sum_singleton, hθmax2]
    have hz1 : z 1 = 4 := by norm_num [z]
    rw [hz1]
    dsimp only [N]
    linarith [hgt_quarter]
  have hθ₀_eq : boseGammaTheta (z 0) (N / z 0) = 2 / 3 := by
    have h := boseGammaTheta_nat (z := 2) (by omega) (n := 1 / 4) (by norm_num)
    norm_num [Finset.sum_Icc_succ_top] at h
    have hz0_eq : z 0 = 2 := by norm_num [z]
    have hN_eq : N / z 0 = 1 / 4 := by norm_num [N, z]
    rw [hN_eq, hz0_eq, boseGammaTheta_apply]
    norm_num
    exact h
  have hθ₁ : boseGammaTheta (z 0) (N / z 0) < boseThetaMax (z 1) := by linarith [hθ₀_eq, hθmax4]
  have hmin₁ : ∀ j ∈ s.erase 0, boseGammaTheta (z 0) (N / z 0) < boseThetaMax (z j) →
      boseOnsetTemp ε z 0 1 N ≤
        (ε j - ε 0) / (boseThetaMax (z j) - boseGammaTheta (z 0) (N / z 0)) := by
    intro j hj _
    have hj1 : j = 1 := by
      have herase : s.erase 0 = {1} := by decide
      rw [herase, Finset.mem_singleton] at hj; exact hj
    subst hj1
    rw [boseOnsetTemp_apply]
  have hbelow := boseOnsetTemp_below s ε z (Finset.mem_univ 0) hground hz₀ hz hN
    (by decide : (1 : Fin 2) ∈ s.erase 0) hθ₁ hmin₁
  refine ⟨hcap, fun T hT ↦ ?_, fun T hT ↦ ?_, ?_⟩
  · obtain ⟨hμ, _, hexc⟩ := hbelow.2 T hT
    refine ⟨?_, hexc 1 (by decide)⟩
    have hε0 : ε 0 = 0 := by norm_num [ε]
    have hz0_eq : z 0 = 2 := by norm_num [z]
    have hN_eq : N / z 0 = 1 / 4 := by norm_num [N, z]
    rw [hε0, hN_eq, hz0_eq, zero_sub] at hμ
    rw [hμ]
    ring
  · have ha := boseOnsetTemp_above s ε z (Finset.mem_univ 0) hground hz₀ hz hN
      (by decide : (1 : Fin 2) ∈ s.erase 0) hθ₁ hT
    simpa [z] using ha.2.1
  · obtain ⟨T_B, hTB_pos, hTB_eq⟩ :=
      (exists_boseCondensationTemp_iff s ε z hground hz₀ hz hN).mpr hcap
    have hT₁_lt_TB : boseOnsetTemp ε z 0 1 N < T_B := by
      have hT₁_pos : 0 < boseOnsetTemp ε z 0 1 N := by
        refine boseOnsetTemp_pos ε z (hground 1 (Finset.mem_univ 1) (by decide)) hθ₁
      have hocc1 : 0 < z 0 * boseEqDist z ε (boseOnsetTemp ε z 0 1 N)
          (boseFixedChemPot s ε z N (boseOnsetTemp ε z 0 1 N)) 0 := by
        have hocc := (hbelow.2 _ ⟨hT₁_pos, le_rfl⟩).2.1
        rw [hocc, mul_div_cancel₀ _ (by norm_num [z] : z 0 ≠ 0)]
        exact hN
      have hpt := boseCondensation_phase_transition s ε z (Finset.mem_univ 0) hground hz₀ hz hN
        hTB_pos hTB_eq
      by_contra hle
      have hzero := (hpt.2.2 _ (not_lt.mp hle)).2
      linarith
    refine ⟨T_B, ⟨hTB_pos, hTB_eq, hT₁_lt_TB⟩, fun T' ⟨hT'0, hT'eq, _⟩ ↦
      unique_boseCondensationTemp s ε z hground hz₀ hz hN hT'0 hTB_pos hT'eq hTB_eq⟩

end Papers.arxiv_2311_03003
