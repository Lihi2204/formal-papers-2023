module

/- Source paper attribution (adapted work):
   Adapted from: Lukas Schoug, "Scaling properties of a random Yule tree embedded in R^D",
   arXiv:2312.05182, https://arxiv.org/abs/2312.05182. Copyright (c) 2023 Lukas Schoug,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5). Modifications: AI-generated Lean 4 formalization adapted from the preprint;
   no endorsement by the original author is implied.
-/

public import Papers.arxiv_2312_05182.Branch

import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen

/-!
# Approximate Branch Radius Bounds and Convergence to Zero in Probability

This module formalizes Eq. (3.1) and Lemma 3.4 of Lukas Schoug, *Scaling properties of a random
Yule tree embedded
in $\mathbb{R}^{\mathfrak{D}}$* (`arXiv:2312.05182`, `random_tree_mprf_revised.tex`, revised
2024-06-24), building on `Papers.arxiv_2312_05182.Branch`.

## Main declarations

### Approximate radius bounds (Eq. (3.1))
* `Papers.arxiv_2312_05182.approxBranchRadius`: `max_{j ≤ k} ‖approxBranchVec tSeq νSeq j ω‖`.
* `Papers.arxiv_2312_05182.approxBranchCoordRadius`:
  `max_{j ≤ k} |approxBranchProj tSeq νSeq n j ω|`.
* `Papers.arxiv_2312_05182.approxBranchCoordRadius_le_approxBranchRadius`:
  `max_n approxBranchCoordRadius ... n k ω ≤ approxBranchRadius ... k ω`.
* `Papers.arxiv_2312_05182.approxBranchRadius_le_sum`:
  `approxBranchRadius ... k ω ≤ ∑ n, approxBranchCoordRadius ... n k ω`.

### Measurability, Hausdorff identification, and Lemma 3.4
* `Papers.arxiv_2312_05182.hausdorffDist_branchRange_zero_singleton`:
  `Metric.hausdorffDist (branchRange tSeq νSeq 0 t) {0} = sSup (norm '' branchRange tSeq νSeq 0 t)`.
* `Papers.arxiv_2312_05182.measurable_branchProcess`,
  `Papers.arxiv_2312_05182.measurable_sSup_norm_branchRange`:
  Borel measurability of `branchProcess` at fixed `s` and of the maximum norm over `[0, t]`.
* `Papers.arxiv_2312_05182.tendsto_measureReal_sSup_norm_branchRange_atTop`,
  `Papers.arxiv_2312_05182.tendsto_measureReal_lt_sSup_norm_branchRange_atTop`,
  `Papers.arxiv_2312_05182.tendsto_measureReal_hausdorffDist_branchRange_atTop`: convergence of
  the
  branch range to `{0}` in probability in maximum norm and Hausdorff distance as `lam → ∞`
  (Lemma 3.4).

## Source correspondence

* Section 3, Equation `\label{eq:radius_bound_approximate_branch}` and
  Lemma `\label{lem:branch_to_zero}` of
  `random_tree_mprf_revised.tex`.

## Formalization notes

* Proof of Lemma 3.4 (lines 298 and 302): the displayed Kolmogorov maximal inequality bounds omit
  the square on `ε` in the denominator (`Var(X_k^n) / ε^2`), which does not affect the
  `O(lam^{-1/2})` decay for fixed `ε > 0`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology BigOperators

namespace Papers.arxiv_2312_05182

/-! ### 1. Approximate Radius Bounds (Eq. (3.1)) -/

section RadiusBounds

/-- Approximate branch radius `R_X(k) = max_{j ≤ k} ‖X_j‖`. -/
def approxBranchRadius {Ω : Type*} {D : ℕ} (tSeq : ℕ → Ω → ℝ)
    (νSeq : ℕ → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin D)) 1)
    (k : ℕ) (ω : Ω) : ℝ :=
  (Finset.range (k + 1)).sup' Finset.nonempty_range_add_one
    fun j ↦ ‖approxBranchVec tSeq νSeq j ω‖

lemma approxBranchRadius_def {Ω : Type*} {D : ℕ} (tSeq : ℕ → Ω → ℝ)
    (νSeq : ℕ → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin D)) 1)
    (k : ℕ) (ω : Ω) :
    approxBranchRadius tSeq νSeq k ω =
      (Finset.range (k + 1)).sup' Finset.nonempty_range_add_one
        fun j ↦ ‖approxBranchVec tSeq νSeq j ω‖ :=
  rfl

/-- Approximate coordinate radius `R_X^n(k) = max_{j ≤ k} |X_j^n|`. -/
def approxBranchCoordRadius {Ω : Type*} {D : ℕ} (tSeq : ℕ → Ω → ℝ)
    (νSeq : ℕ → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin D)) 1)
    (n : Fin D) (k : ℕ) (ω : Ω) : ℝ :=
  (Finset.range (k + 1)).sup' Finset.nonempty_range_add_one
    fun j ↦ |approxBranchProj tSeq νSeq n j ω|

lemma approxBranchCoordRadius_def {Ω : Type*} {D : ℕ} (tSeq : ℕ → Ω → ℝ)
    (νSeq : ℕ → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin D)) 1)
    (n : Fin D) (k : ℕ) (ω : Ω) :
    approxBranchCoordRadius tSeq νSeq n k ω =
      (Finset.range (k + 1)).sup' Finset.nonempty_range_add_one
        fun j ↦ |approxBranchProj tSeq νSeq n j ω| :=
  rfl

lemma approxBranchCoordRadius_nonneg {Ω : Type*} {D : ℕ} (tSeq : ℕ → Ω → ℝ)
    (νSeq : ℕ → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin D)) 1)
    (n : Fin D) (k : ℕ) (ω : Ω) :
    0 ≤ approxBranchCoordRadius tSeq νSeq n k ω := by
  rw [approxBranchCoordRadius_def]
  exact Finset.le_sup'_of_le _ (Finset.mem_range.2 (Nat.succ_pos k)) (abs_nonneg _)

/-- **Equation (3.1), lower bound:**
`max_{1 ≤ n ≤ D} R_X^n(k) ≤ R_X(k)`. -/
theorem approxBranchCoordRadius_le_approxBranchRadius {Ω : Type*} {D : ℕ} [NeZero D]
    (tSeq : ℕ → Ω → ℝ) (νSeq : ℕ → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin D)) 1)
    (k : ℕ) (ω : Ω) :
    (Finset.univ.sup' Finset.univ_nonempty fun n : Fin D ↦
        approxBranchCoordRadius tSeq νSeq n k ω) ≤
      approxBranchRadius tSeq νSeq k ω := by
  refine Finset.sup'_le _ _ fun n _ ↦ ?_
  refine Finset.sup'_le _ _ fun j hj ↦ ?_
  have hle : |approxBranchProj tSeq νSeq n j ω| ≤ ‖approxBranchVec tSeq νSeq j ω‖ := by
    simpa [approxBranchProj_def, Real.norm_eq_abs] using
      PiLp.norm_apply_le (approxBranchVec tSeq νSeq j ω) n
  exact hle.trans (Finset.le_sup' (fun m ↦ ‖approxBranchVec tSeq νSeq m ω‖) hj)

/-- **Equation (3.1), upper bound:**
`R_X(k) ≤ ∑_{n=1}^D R_X^n(k)`. -/
theorem approxBranchRadius_le_sum {Ω : Type*} {D : ℕ}
    (tSeq : ℕ → Ω → ℝ) (νSeq : ℕ → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin D)) 1)
    (k : ℕ) (ω : Ω) :
    approxBranchRadius tSeq νSeq k ω ≤
      ∑ n : Fin D, approxBranchCoordRadius tSeq νSeq n k ω := by
  refine Finset.sup'_le _ _ fun j hj ↦ ?_
  have hnorm_le : ‖approxBranchVec tSeq νSeq j ω‖ ≤
      ∑ n : Fin D, |approxBranchProj tSeq νSeq n j ω| := by
    rw [EuclideanSpace.norm_eq]
    refine Real.sqrt_le_iff.2 ⟨Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, ?_⟩
    have hnonneg : ∀ n : Fin D, 0 ≤ |approxBranchProj tSeq νSeq n j ω| := fun _ ↦ abs_nonneg _
    have hsum_sq : ∑ n : Fin D, ‖(approxBranchVec tSeq νSeq j ω) n‖ ^ 2 ≤
        (∑ n : Fin D, |approxBranchProj tSeq νSeq n j ω|) ^ 2 := by
      simpa [approxBranchProj_def, Real.norm_eq_abs] using
        Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
          (f := fun n : Fin D ↦ |approxBranchProj tSeq νSeq n j ω|) (fun n _ ↦ hnonneg n)
    exact hsum_sq
  exact hnorm_le.trans (Finset.sum_le_sum fun n _ ↦
    Finset.le_sup' (fun m ↦ |approxBranchProj tSeq νSeq n m ω|) hj)

end RadiusBounds

/-! ### 2. Measurability, Hausdorff Distance, and Lemma 3.4 -/

section BranchConvergence

private lemma branchProcess_mem_segment_of_jumpCount_eq
    {D : ℕ} (tSeq : ℕ → ℝ) (νSeq : ℕ → Metric.sphere (0 : EuclideanSpace ℝ (Fin D)) 1)
    (ht_pos : ∀ i, 0 < tSeq i)
    (htend : Tendsto (fun n ↦ ∑ i ∈ Finset.range n, Real.toNNReal (tSeq i)) atTop atTop)
    {s : ℝ} (hs : 0 ≤ s) :
    let n := branchJumpCount tSeq s
    let v_prev : EuclideanSpace ℝ (Fin D) :=
      ∑ i ∈ Finset.range n, tSeq i • (νSeq i : EuclideanSpace ℝ (Fin D))
    let v_next : EuclideanSpace ℝ (Fin D) :=
      ∑ i ∈ Finset.range (n + 1), tSeq i • (νSeq i : EuclideanSpace ℝ (Fin D))
    ∃ θ ∈ Set.Icc (0 : ℝ) 1,
      branchProcess tSeq νSeq s = (1 - θ) • v_prev + θ • v_next ∧
        ‖branchProcess tSeq νSeq s‖ ≤ max ‖v_prev‖ ‖v_next‖ := by
  intro n v_prev v_next
  set t_prev : ℝ := ∑ i ∈ Finset.range n, tSeq i
  set t_next : ℝ := ∑ i ∈ Finset.range (n + 1), tSeq i
  have hmax : ∀ i, max 0 (tSeq i) = tSeq i := fun i ↦ max_eq_right (ht_pos i).le
  have hbounds := (branchJumpCount_eq_iff_of_tendsto htend (t := s) (n := n)).1 rfl
  simp_rw [hmax, max_eq_right hs] at hbounds
  have hdiff_pos : 0 < tSeq n := ht_pos n
  have h_prev_le : t_prev ≤ s := hbounds.1
  have h_lt_next : s < t_next := hbounds.2
  have ht_next_eq : t_next = t_prev + tSeq n := by
    simp [t_next, t_prev, Finset.sum_range_succ]
  set θ : ℝ := (s - t_prev) / tSeq n
  have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.2 h_prev_le) hdiff_pos.le
  have hθ1 : θ ≤ 1 := (div_le_one hdiff_pos).2 (by linarith [ht_next_eq, h_lt_next])
  have hv_next_eq : v_next = v_prev + tSeq n • (νSeq n : EuclideanSpace ℝ (Fin D)) := by
    simp [v_next, v_prev, Finset.sum_range_succ]
  have hproc : branchProcess tSeq νSeq s = (1 - θ) • v_prev + θ • v_next := by
    rw [branchProcess_def]
    simp_rw [hmax, max_eq_right hs]
    have hmul : θ * tSeq n = s - t_prev := div_mul_cancel₀ _ hdiff_pos.ne'
    calc
      (∑ i ∈ Finset.range n, tSeq i • (νSeq i : EuclideanSpace ℝ (Fin D))) +
          (s - ∑ i ∈ Finset.range n, tSeq i) • (νSeq n : EuclideanSpace ℝ (Fin D))
        = v_prev + (s - t_prev) • (νSeq n : EuclideanSpace ℝ (Fin D)) := rfl
      _ = v_prev + θ • (tSeq n • (νSeq n : EuclideanSpace ℝ (Fin D))) := by
          rw [smul_smul, hmul]
      _ = (1 - θ) • v_prev + θ • (v_prev + tSeq n • (νSeq n : EuclideanSpace ℝ (Fin D))) := by
          rw [smul_add, sub_smul, one_smul]
          abel
      _ = (1 - θ) • v_prev + θ • v_next := by rw [← hv_next_eq]
  have hnorm : ‖branchProcess tSeq νSeq s‖ ≤ max ‖v_prev‖ ‖v_next‖ := by
    rw [hproc]
    calc
      ‖(1 - θ) • v_prev + θ • v_next‖
        ≤ ‖(1 - θ) • v_prev‖ + ‖θ • v_next‖ := norm_add_le _ _
      _ = (1 - θ) * ‖v_prev‖ + θ * ‖v_next‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hθ1),
            Real.norm_of_nonneg hθ0]
      _ ≤ (1 - θ) * max ‖v_prev‖ ‖v_next‖ + θ * max ‖v_prev‖ ‖v_next‖ := by
          gcongr
          · exact le_max_left _ _
          · exact le_max_right _ _
      _ = max ‖v_prev‖ ‖v_next‖ := by ring
  exact ⟨θ, ⟨hθ0, hθ1⟩, hproc, hnorm⟩

private lemma branchProcess_norm_le_approxBranchRadius_of_jumpCount_le
    {Ω : Type*} {D : ℕ} (tSeq : ℕ → Ω → ℝ)
    (νSeq : ℕ → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin D)) 1)
    {ω : Ω} (ht_pos : ∀ i, 0 < tSeq i ω)
    (htend : Tendsto (fun n ↦ ∑ i ∈ Finset.range n, Real.toNNReal (tSeq i ω)) atTop atTop)
    {t : ℝ} {k : ℕ} (hk : branchJumpCount (fun i ↦ tSeq i ω) t ≤ k)
    {s : ℝ} (hs : s ∈ Set.Icc 0 t) :
    ‖branchProcess (fun i ↦ tSeq i ω) (fun i ↦ νSeq i ω) s‖ ≤
      approxBranchRadius tSeq νSeq k ω := by
  have hns : branchJumpCount (fun i ↦ tSeq i ω) s ≤ k :=
    (branchJumpCount_mono hs.2).trans hk
  obtain ⟨_, _, _, hnorm⟩ :=
    branchProcess_mem_segment_of_jumpCount_eq (fun i ↦ tSeq i ω) (fun i ↦ νSeq i ω)
      ht_pos htend hs.1
  set n := branchJumpCount (fun i ↦ tSeq i ω) s with hn_def
  have hprev_le :
      ‖∑ i ∈ Finset.range n, tSeq i ω • (νSeq i ω : EuclideanSpace ℝ (Fin D))‖ ≤
        approxBranchRadius tSeq νSeq k ω := by
    rcases eq_or_ne n 0 with hn0 | hn_ne
    · simp only [hn0, Finset.range_zero, Finset.sum_empty, norm_zero]
      exact (norm_nonneg _).trans
        (Finset.le_sup' (fun j ↦ ‖approxBranchVec tSeq νSeq j ω‖)
          (Finset.mem_range.2 (Nat.succ_pos k)))
    · obtain ⟨m, hm_eq⟩ := Nat.exists_eq_succ_of_ne_zero hn_ne
      have hm_lt : m < k + 1 := by
        rw [hm_eq] at hns
        omega
      rw [hm_eq]
      exact Finset.le_sup' (fun j ↦ ‖approxBranchVec tSeq νSeq j ω‖) (Finset.mem_range.2 hm_lt)
  have hnext_le :
      ‖∑ i ∈ Finset.range (n + 1), tSeq i ω • (νSeq i ω : EuclideanSpace ℝ (Fin D))‖ ≤
        approxBranchRadius tSeq νSeq k ω :=
    Finset.le_sup' (fun j ↦ ‖approxBranchVec tSeq νSeq j ω‖)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hns))
  exact hnorm.trans (max_le hprev_le hnext_le)

lemma bddAbove_norm_branchRange {D : ℕ} (tSeq : ℕ → ℝ)
    (νSeq : ℕ → Metric.sphere (0 : EuclideanSpace ℝ (Fin D)) 1) {t : ℝ} :
    BddAbove (norm '' branchRange tSeq νSeq 0 t) := by
  rw [branchRange_def]
  refine ⟨max 0 t, ?_⟩
  rintro _ ⟨x, ⟨s, hs, rfl⟩, rfl⟩
  rcases le_total 0 s with hs0 | hs0
  · exact (norm_branchProcess_le tSeq νSeq hs0).trans (hs.2.trans (le_max_right 0 t))
  · rw [branchProcess_of_nonpos tSeq νSeq hs0, norm_zero]
    exact le_max_left 0 t

lemma nonempty_branchRange {D : ℕ} (tSeq : ℕ → ℝ)
    (νSeq : ℕ → Metric.sphere (0 : EuclideanSpace ℝ (Fin D)) 1) {t : ℝ} (ht : 0 ≤ t) :
    (branchRange tSeq νSeq 0 t).Nonempty := by
  rw [branchRange_def]
  exact ⟨branchProcess tSeq νSeq 0, 0, ⟨le_rfl, ht⟩, rfl⟩

lemma zero_mem_branchRange {D : ℕ} (tSeq : ℕ → ℝ)
    (νSeq : ℕ → Metric.sphere (0 : EuclideanSpace ℝ (Fin D)) 1) {t : ℝ} (ht : 0 ≤ t) :
    (0 : EuclideanSpace ℝ (Fin D)) ∈ branchRange tSeq νSeq 0 t := by
  rw [branchRange_def, ← branchProcess_zero tSeq νSeq]
  exact ⟨0, ⟨le_rfl, ht⟩, rfl⟩

lemma sSup_norm_branchRange_nonneg {D : ℕ} (tSeq : ℕ → ℝ)
    (νSeq : ℕ → Metric.sphere (0 : EuclideanSpace ℝ (Fin D)) 1) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ sSup (norm '' branchRange tSeq νSeq 0 t) := by
  have h0 : (0 : ℝ) ∈ norm '' branchRange tSeq νSeq 0 t :=
    ⟨0, zero_mem_branchRange tSeq νSeq ht, norm_zero⟩
  exact le_csSup (bddAbove_norm_branchRange tSeq νSeq) h0

/-- Exact identification of the Hausdorff distance `hausdorffDist (branchRange ... 0 t) {0}` with
`sSup (norm '' branchRange ... 0 t)` for `t ≥ 0`. -/
theorem hausdorffDist_branchRange_zero_singleton {D : ℕ} (tSeq : ℕ → ℝ)
    (νSeq : ℕ → Metric.sphere (0 : EuclideanSpace ℝ (Fin D)) 1) {t : ℝ} (ht : 0 ≤ t) :
    Metric.hausdorffDist (branchRange tSeq νSeq 0 t) {0} =
      sSup (norm '' branchRange tSeq νSeq 0 t) := by
  set S := branchRange tSeq νSeq 0 t
  have hS_ne : S.Nonempty := nonempty_branchRange tSeq νSeq ht
  have hS_bdd : Bornology.IsBounded S := by
    rw [show S = branchProcess tSeq νSeq '' Set.Icc 0 t from branchRange_def tSeq νSeq 0 t]
    exact (isCompact_Icc.image (continuous_branchProcess tSeq νSeq)).isBounded
  have hfin : Metric.hausdorffEDist S {0} ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hS_ne (Set.singleton_nonempty 0)
      hS_bdd Bornology.isBounded_singleton
  apply le_antisymm
  · refine Metric.hausdorffDist_le_of_mem_dist (sSup_norm_branchRange_nonneg tSeq νSeq ht) ?_ ?_
    · intro x hx
      refine ⟨0, rfl, ?_⟩
      rw [dist_zero_right]
      exact le_csSup (bddAbove_norm_branchRange tSeq νSeq) ⟨x, hx, rfl⟩
    · intro y hy
      rw [Set.mem_singleton_iff.1 hy]
      refine ⟨0, zero_mem_branchRange tSeq νSeq ht, ?_⟩
      simpa using sSup_norm_branchRange_nonneg tSeq νSeq ht
  · apply csSup_le (hS_ne.image norm)
    rintro _ ⟨x, hx, rfl⟩
    have hinf := Metric.infDist_le_hausdorffDist_of_mem hx hfin
    simpa [Metric.infDist_singleton, dist_zero_right] using hinf

/-- Measurability of the branch trajectory `ω ↦ branchProcess (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) s`
at each deterministic time `s : ℝ`. -/
theorem measurable_branchProcess {D : ℕ} (s : ℝ) :
    Measurable (fun ω : BranchSampleSpace D ↦
      branchProcess (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) s) := by
  let N : BranchSampleSpace D → ℕ := fun ω ↦ branchJumpCount (fun i ↦ (ω i).1) s
  have hN_meas : Measurable N := by
    have heq : N = TauCeti.Probability.renewalCountNat
        (fun i (ω : BranchSampleSpace D) ↦ Real.toNNReal (ω i).1) (Real.toNNReal s) := by
      ext ω
      exact branchJumpCount_eq_renewalCountNat (fun i ω' ↦ (ω' i).1) s ω
    rw [heq]
    exact TauCeti.Probability.measurable_renewalCountNat
      (fun i ↦ measurable_real_toNNReal.comp (measurable_fst.comp (measurable_pi_apply i)))
      (Real.toNNReal s)
  let G : ℕ → BranchSampleSpace D → EuclideanSpace ℝ (Fin D) := fun n ω ↦
    ∑ i ∈ Finset.range n, max 0 (ω i).1 • ((ω i).2 : EuclideanSpace ℝ (Fin D)) +
      (max 0 s - ∑ i ∈ Finset.range n, max 0 (ω i).1) • ((ω n).2 : EuclideanSpace ℝ (Fin D))
  have hG_meas (n : ℕ) : Measurable (G n) := by
    refine Measurable.add ?_ ?_
    · refine Finset.measurable_fun_sum _ fun i _ ↦ ?_
      exact (measurable_const.max (measurable_fst.comp (measurable_pi_apply i))).smul
        (measurable_subtype_coe.comp (measurable_snd.comp
          (measurable_pi_apply (X := fun _ : ℕ ↦
            ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin D)) 1) i)))
    · refine ((measurable_const (a := max 0 s)).sub ?_).smul
        (measurable_subtype_coe.comp (measurable_snd.comp
          (measurable_pi_apply (X := fun _ : ℕ ↦
            ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin D)) 1) n)))
      exact Finset.measurable_fun_sum _ fun i _ ↦
        measurable_const.max (measurable_fst.comp (measurable_pi_apply i))
  have hG_eq : (fun ω : BranchSampleSpace D ↦
        branchProcess (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) s) =
      fun ω ↦ G (N ω) ω := by
    funext ω
    exact branchProcess_def (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) s
  rw [hG_eq]
  intro U hU
  have hpre : (fun ω : BranchSampleSpace D ↦ G (N ω) ω) ⁻¹' U =
      ⋃ n : ℕ, (N ⁻¹' {n}) ∩ (G n ⁻¹' U) := by
    ext ω
    simp
  change MeasurableSet ((fun ω : BranchSampleSpace D ↦ G (N ω) ω) ⁻¹' U)
  rw [hpre]
  exact MeasurableSet.iUnion fun n ↦ (hN_meas (measurableSet_singleton n)).inter (hG_meas n hU)

/-- Borel measurability of the maximum norm `sSup (norm '' branchRange ... 0 t)` on
`BranchSampleSpace D` for `t ≥ 0`. -/
theorem measurable_sSup_norm_branchRange {D : ℕ} {t : ℝ} (ht : 0 ≤ t) :
    Measurable (fun ω : BranchSampleSpace D ↦
      sSup (norm '' branchRange (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) 0 t)) := by
  let clamp (q : ℚ) : ℝ := min t (max 0 (q : ℝ))
  have hclamp_mem (q : ℚ) : clamp q ∈ Set.Icc 0 t :=
    ⟨le_min ht (le_max_left 0 _), min_le_left t _⟩
  have heq : (fun ω : BranchSampleSpace D ↦
        sSup (norm '' branchRange (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) 0 t)) =
      fun ω : BranchSampleSpace D ↦
        ⨆ q : ℚ, ‖branchProcess (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) (clamp q)‖ := by
    ext ω
    set f : ℝ → ℝ := fun s ↦ ‖branchProcess (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) s‖
    have h_bdd_rat : BddAbove (Set.range fun q : ℚ ↦ f (clamp q)) := by
      refine ⟨t, ?_⟩
      rintro _ ⟨q, rfl⟩
      exact (norm_branchProcess_le _ _ (hclamp_mem q).1).trans (hclamp_mem q).2
    apply le_antisymm
    · apply csSup_le ((nonempty_branchRange _ _ ht).image norm)
      rintro _ ⟨x, hx, rfl⟩
      rw [branchRange_def] at hx
      rcases hx with ⟨s, hs, rfl⟩
      change f s ≤ ⨆ q : ℚ, f (clamp q)
      refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_
      have hlip_f : ∀ u v, |f u - f v| ≤ |u - v| := by
        intro u v
        have h1 := abs_norm_sub_norm_le
          (branchProcess (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) u)
          (branchProcess (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) v)
        have h2 := (lipschitzWith_branchProcess
          (fun i ↦ (ω i).1) (fun i ↦ (ω i).2)).dist_le_mul u v
        rw [NNReal.coe_one, one_mul, dist_eq_norm, Real.dist_eq] at h2
        exact h1.trans h2
      obtain ⟨q, hq_gt, hq_lt⟩ := exists_rat_btwn (lt_add_of_pos_right s hδ)
      have hdist : |s - clamp q| < δ := by
        have h1 : s ≤ clamp q := le_min hs.2 (le_max_of_le_right hq_gt.le)
        have h2 : clamp q < s + δ := by
          rcases le_total 0 (q : ℝ) with hq0 | hq0
          · calc clamp q ≤ max 0 (q : ℝ) := min_le_right _ _
              _ = (q : ℝ) := max_eq_right hq0
              _ < s + δ := hq_lt
          · calc clamp q ≤ max 0 (q : ℝ) := min_le_right _ _
              _ = 0 := max_eq_left hq0
              _ ≤ s := hs.1
              _ < s + δ := lt_add_of_pos_right s hδ
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h1)]
        linarith
      have hf_diff : f s - f (clamp q) < δ :=
        (le_abs_self _).trans_lt ((hlip_f s (clamp q)).trans_lt hdist)
      have hle_sup : f (clamp q) ≤ ⨆ r : ℚ, f (clamp r) := le_ciSup h_bdd_rat q
      linarith
    · refine ciSup_le fun q ↦ ?_
      exact le_csSup (bddAbove_norm_branchRange _ _)
        ⟨branchProcess _ _ (clamp q), by rw [branchRange_def]; exact ⟨clamp q, hclamp_mem q, rfl⟩,
          rfl⟩
  rw [heq]
  exact Measurable.iSup fun q ↦ continuous_norm.measurable.comp (measurable_branchProcess (clamp q))

private lemma doob_coord_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {D : ℕ} [NeZero D] {tSeq : ℕ → Ω → ℝ}
    {νSeq : ℕ → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin D)) 1}
    {lam : ℝ} (hlam : 0 < lam)
    (ht_meas : ∀ i, Measurable (tSeq i)) (hν_meas : ∀ i, Measurable (νSeq i))
    (hp_indep : iIndepFun (fun i ω ↦ (tSeq i ω, νSeq i ω)) P)
    (ht_indep_ν : ∀ i, IndepFun (tSeq i) (νSeq i) P)
    (ht_law : ∀ i, HasLaw (tSeq i) (expMeasure lam) P)
    (hν_law : ∀ i,
      HasLaw (νSeq i) (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin D))) P)
    (n : Fin D) (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    P.real {ω | δ ≤ approxBranchCoordRadius tSeq νSeq n k ω} ≤
      (2 * ((k : ℝ) + 1) / lam ^ 2) / δ ^ 2 := by
  have : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  have : IsProbabilityMeasure P := (ht_law 0).isProbabilityMeasure
  let ℱ := branchFiltration tSeq νSeq ht_meas hν_meas
  let X : ℕ → Ω → ℝ := approxBranchProj tSeq νSeq n
  have hM : Martingale X ℱ P :=
    martingale_approxBranchProj hlam ht_meas hν_meas hp_indep ht_indep_ν ht_law hν_law n
  have hsq_mem (j : ℕ) : MemLp (X j) 2 P :=
    memLp_approxBranchProj hlam ht_law hν_law n j
  have hsub_sq : Submartingale (fun j ω ↦ (X j ω) ^ 2) ℱ P := by
    refine ⟨fun j ↦ (hM.stronglyAdapted j).pow 2, fun i j hij ↦ ?_,
      fun j ↦ (hsq_mem j).integrable_sq⟩
    have hcvx : ConvexOn ℝ Set.univ (fun x : ℝ ↦ x ^ 2) := Even.convexOn_pow (by decide)
    have hjen := hcvx.map_condExp_le_univ (ℱ.le i) (continuous_pow 2).lowerSemicontinuous
      (hM.integrable j) ((hsq_mem j).integrable_sq)
    filter_upwards [hjen, hM.condExp_ae_eq hij] with ω hω1 hω2
    change X i ω ^ 2 ≤ P[fun ω' ↦ X j ω' ^ 2 | ℱ i] ω
    rw [show (fun ω' ↦ X j ω' ^ 2) = (fun x : ℝ ↦ x ^ 2) ∘ X j from rfl, ← hω2]; exact hω1
  let εnn : ℝ≥0 := ⟨δ ^ 2, sq_nonneg δ⟩
  have hmax := maximal_ineq hsub_sq (fun _ _ ↦ sq_nonneg _) (ε := εnn) k
  have hset : {ω | δ ≤ approxBranchCoordRadius tSeq νSeq n k ω} ⊆
      {ω | (εnn : ℝ) ≤
        (Finset.range (k + 1)).sup' Finset.nonempty_range_add_one fun j ↦ (X j ω) ^ 2} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, approxBranchCoordRadius_def, Finset.le_sup'_iff] at hω ⊢
    obtain ⟨j, hj, hjδ⟩ := hω
    refine ⟨j, hj, ?_⟩
    have hsq : δ ^ 2 ≤ |X j ω| ^ 2 := pow_le_pow_left₀ hδ.le hjδ 2
    rw [sq_abs] at hsq
    exact hsq
  have h_enn : (εnn : ℝ≥0∞) *
      P {ω | (εnn : ℝ) ≤
        (Finset.range (k + 1)).sup' Finset.nonempty_range_add_one fun j ↦ (X j ω) ^ 2} ≤
      ENNReal.ofReal (∫ ω, (X k ω) ^ 2 ∂P) :=
    hmax.trans (ENNReal.ofReal_le_ofReal (setIntegral_le_integral ((hsq_mem k).integrable_sq)
      (Eventually.of_forall fun _ ↦ sq_nonneg _)))
  have h_real : δ ^ 2 * P.real {ω | δ ≤ approxBranchCoordRadius tSeq νSeq n k ω} ≤
      ∫ ω, (X k ω) ^ 2 ∂P := by
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h_enn
    rw [ENNReal.toReal_mul, ENNReal.coe_toReal, ← measureReal_def,
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)] at h1
    change δ ^ 2 * P.real _ ≤ _ at h1
    exact (mul_le_mul_of_nonneg_left (measureReal_mono hset (measure_ne_top P _))
      (sq_nonneg δ)).trans h1
  have hint_sq : ∫ ω, (X k ω) ^ 2 ∂P = Var[X k; P] := by
    have hmean := integral_approxBranchProj_eq_zero hlam ht_indep_ν ht_law hν_law n k
    simpa using (variance_of_integral_eq_zero (hsq_mem k).aemeasurable hmean).symm
  have hvar := variance_approxBranchProj_le hlam hp_indep ht_indep_ν ht_law hν_law n k
  have hbound : δ ^ 2 * P.real {ω | δ ≤ approxBranchCoordRadius tSeq νSeq n k ω} ≤
      2 * ((k : ℝ) + 1) / lam ^ 2 := by linarith [h_real, hint_sq, hvar]
  exact (le_div_iff₀ (sq_pos_of_pos hδ)).2 (by linarith)

private lemma branchRange_norm_tail_le {D : ℕ} [NeZero D] {lam : ℝ} (hlam : 0 < lam)
    {t : ℝ} (ht : 0 ≤ t) {ε : ℝ} (hε : 0 < ε) (k : ℕ) :
    (branchMeasure D lam).real {ω : BranchSampleSpace D |
        ε ≤ sSup (norm '' branchRange (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) 0 t)} ≤
      2 * (D : ℝ) ^ 3 * ((k : ℝ) + 1) / (ε * lam) ^ 2 +
        (poissonMeasure (Real.toNNReal (lam * t))).real {m : ℕ | k < m} := by
  have : IsProbabilityMeasure (branchMeasure D lam) :=
    isProbabilityMeasure_branchMeasure D hlam
  let tSeq : ℕ → BranchSampleSpace D → ℝ := fun i ω ↦ (ω i).1
  let νSeq : ℕ → BranchSampleSpace D → Metric.sphere (0 : EuclideanSpace ℝ (Fin D)) 1 :=
    fun i ω ↦ (ω i).2
  have ht_meas : ∀ i, Measurable (tSeq i) := fun i ↦ measurable_fst.comp (measurable_pi_apply i)
  have hν_meas : ∀ i, Measurable (νSeq i) := fun i ↦ measurable_snd.comp (measurable_pi_apply i)
  have hp_indep := iIndepFun_branchMeasure D hlam
  have ht_indep_ν := indepFun_fst_snd_branchMeasure D hlam
  have ht_law := hasLaw_fst_branchMeasure D hlam
  have hν_law := hasLaw_snd_branchMeasure D hlam
  have hae_pos : ∀ᵐ ω ∂branchMeasure D lam, ∀ i, 0 < tSeq i ω :=
    ae_all_iff.2 fun i ↦ TauCeti.Probability.ae_pos_of_hasLaw_expMeasure (ht_law i)
  have ht_indep : iIndepFun tSeq (branchMeasure D lam) :=
    hp_indep.comp (fun _ p ↦ p.1) (fun _ ↦ measurable_fst)
  have hT_indep : iIndepFun (fun i ω ↦ Real.toNNReal (tSeq i ω)) (branchMeasure D lam) :=
    ht_indep.comp (fun _ ↦ Real.toNNReal) (fun _ ↦ measurable_real_toNNReal)
  have hT_law : ∀ i, HasLaw (fun ω ↦ ((Real.toNNReal (tSeq i ω) : ℝ≥0) : ℝ))
      (expMeasure (Real.toNNReal lam : ℝ≥0)) (branchMeasure D lam) := by
    intro i
    rw [Real.coe_toNNReal lam hlam.le]
    refine (ht_law i).congr ?_
    filter_upwards [TauCeti.Probability.ae_pos_of_hasLaw_expMeasure (ht_law i)] with ω hω
    exact Real.coe_toNNReal _ hω.le
  have hae_tend := TauCeti.Probability.ae_tendsto_arrival_atTop_of_expMeasure hT_indep hT_law
  let Good : Set (BranchSampleSpace D) :=
    {ω | (∀ i, 0 < tSeq i ω) ∧
      Tendsto (fun n ↦ ∑ i ∈ Finset.range n, Real.toNNReal (tSeq i ω)) atTop atTop}
  have hGood : ∀ᵐ ω ∂branchMeasure D lam, ω ∈ Good := by
    filter_upwards [hae_pos, hae_tend] with ω h1 h2
    exact ⟨h1, by simpa [TauCeti.Probability.arrival_def] using h2⟩
  let E : Set (BranchSampleSpace D) :=
    {ω | ε ≤ sSup (norm '' branchRange (fun i ↦ tSeq i ω) (fun i ↦ νSeq i ω) 0 t)}
  let E_R : Set (BranchSampleSpace D) := {ω | ε ≤ approxBranchRadius tSeq νSeq k ω}
  let E_N : Set (BranchSampleSpace D) := {ω | k < branchJumpCount (fun i ↦ tSeq i ω) t}
  have hE_sub : E ∩ Good ⊆ E_R ∪ E_N := by
    rintro ω ⟨hEω, hposω, htendω⟩
    by_cases hN : branchJumpCount (fun i ↦ tSeq i ω) t ≤ k
    · left
      have hsSup_le : sSup (norm '' branchRange (fun i ↦ tSeq i ω) (fun i ↦ νSeq i ω) 0 t) ≤
          approxBranchRadius tSeq νSeq k ω := by
        apply csSup_le ((nonempty_branchRange _ _ ht).image norm)
        rintro _ ⟨x, hx, rfl⟩
        rw [branchRange_def] at hx
        rcases hx with ⟨s, hs, rfl⟩
        exact branchProcess_norm_le_approxBranchRadius_of_jumpCount_le tSeq νSeq hposω htendω
          hN hs
      exact hEω.trans hsSup_le
    · right
      exact Nat.lt_of_not_le hN
  have hE_meas : (branchMeasure D lam).real E ≤
      (branchMeasure D lam).real E_R + (branchMeasure D lam).real E_N := by
    have hEq : E =ᵐ[branchMeasure D lam] (E ∩ Good : Set (BranchSampleSpace D)) := by
      filter_upwards [hGood] with ω hω
      simp [hω]
    rw [measureReal_congr hEq]
    exact (measureReal_mono hE_sub).trans (measureReal_union_le _ _)
  have hER_sub : E_R ⊆ ⋃ n : Fin D, {ω | ε / D ≤ approxBranchCoordRadius tSeq νSeq n k ω} := by
    intro ω hω
    have hD_pos : (0 : ℝ) < D := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne D)
    have hsum := hω.trans (approxBranchRadius_le_sum tSeq νSeq k ω)
    by_contra hnone
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le] at hnone
    have hlt : ∑ n : Fin D, approxBranchCoordRadius tSeq νSeq n k ω < ∑ _n : Fin D, (ε / D) :=
      Finset.sum_lt_sum (fun n _ ↦ (hnone n).le)
        ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne D)⟩, Finset.mem_univ _, hnone _⟩
    have hsum_eq : ∑ _n : Fin D, (ε / D) = ε := by
      simp [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hD_pos.ne']
    linarith
  have hER_bound :
      (branchMeasure D lam).real E_R ≤ 2 * (D : ℝ) ^ 3 * ((k : ℝ) + 1) / (ε * lam) ^ 2 := by
    have hD_pos : (0 : ℝ) < D := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne D)
    have hδ_pos : 0 < ε / D := div_pos hε hD_pos
    have h_uni : (branchMeasure D lam).real E_R ≤
        ∑ n : Fin D,
          (branchMeasure D lam).real {ω | ε / D ≤ approxBranchCoordRadius tSeq νSeq n k ω} :=
      (measureReal_mono hER_sub).trans (measureReal_iUnion_fintype_le _)
    have h_each (n : Fin D) :
        (branchMeasure D lam).real {ω | ε / D ≤ approxBranchCoordRadius tSeq νSeq n k ω} ≤
          (2 * ((k : ℝ) + 1) / lam ^ 2) / (ε / D) ^ 2 :=
      doob_coord_bound hlam ht_meas hν_meas hp_indep ht_indep_ν ht_law hν_law n k hδ_pos
    calc
      (branchMeasure D lam).real E_R
        ≤ ∑ _n : Fin D, ((2 * ((k : ℝ) + 1) / lam ^ 2) / (ε / D) ^ 2) :=
          h_uni.trans (Finset.sum_le_sum fun n _ ↦ h_each n)
      _ = (D : ℝ) * ((2 * ((k : ℝ) + 1) / lam ^ 2) / (ε / D) ^ 2) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ = 2 * (D : ℝ) ^ 3 * ((k : ℝ) + 1) / (ε * lam) ^ 2 := by
          field_simp [hD_pos.ne', hε.ne', hlam.ne']
  have hEN_eq : (branchMeasure D lam).real E_N =
      (poissonMeasure (Real.toNNReal (lam * t))).real {m : ℕ | k < m} := by
    have hlaw_N := hasLaw_branchJumpCount_branchMeasure D hlam ht
    exact hlaw_N.measureReal_eq (p := fun m : ℕ ↦ k < m) .of_discrete
  linarith

/-- **Lemma 3.4(1):**
for any `[NeZero D]`, `0 < t`, and `0 < ε`, the maximum norm of `branchRange ... 0 t` converges
to `0` in probability as `lam → ∞` (`ε ≤ sSup ...` form). -/
theorem tendsto_measureReal_sSup_norm_branchRange_atTop (D : ℕ) [NeZero D]
    {t : ℝ} (ht : 0 < t) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun lam : ℝ ↦ (branchMeasure D lam).real {ω : BranchSampleSpace D |
        ε ≤ sSup (norm '' branchRange (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) 0 t)})
      atTop (𝓝 0) := by
  let p (lam : ℝ) : ℝ := (branchMeasure D lam).real {ω : BranchSampleSpace D |
    ε ≤ sSup (norm '' branchRange (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) 0 t)}
  have hp_nonneg (lam : ℝ) : 0 ≤ p lam := measureReal_nonneg
  let k_of (lam : ℝ) : ℕ := ⌈(lam * t) ^ (3 / 2 : ℝ)⌉₊
  let ub (lam : ℝ) : ℝ :=
    2 * (D : ℝ) ^ 3 * ((k_of lam : ℝ) + 1) / (ε * lam) ^ 2 +
      (poissonMeasure (Real.toNNReal (lam * t))).real {m : ℕ | k_of lam < m}
  have hub_tend : Tendsto ub atTop (𝓝 0) := by
    have h1 : Tendsto (fun lam : ℝ ↦ 2 * (D : ℝ) ^ 3 * ((k_of lam : ℝ) + 1) / (ε * lam) ^ 2)
        atTop (𝓝 0) := by
      have h_le : ∀ᶠ lam : ℝ in atTop,
          2 * (D : ℝ) ^ 3 * ((k_of lam : ℝ) + 1) / (ε * lam) ^ 2 ≤
            2 * (D : ℝ) ^ 3 / ε ^ 2 *
              (t ^ (3 / 2 : ℝ) * lam ^ (-(1 / 2 : ℝ)) + 2 * lam ^ (-2 : ℝ)) := by
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with lam hlam
        have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one hlam
        have hk_le : (k_of lam : ℝ) < (lam * t) ^ (3 / 2 : ℝ) + 1 :=
          Nat.ceil_lt_add_one (by positivity)
        have hk_le2 : (k_of lam : ℝ) + 1 ≤ (lam * t) ^ (3 / 2 : ℝ) + 2 := by linarith
        have hpow_mul : (lam * t) ^ (3 / 2 : ℝ) = t ^ (3 / 2 : ℝ) * lam ^ (3 / 2 : ℝ) := by
          rw [Real.mul_rpow hlam_pos.le ht.le, mul_comm]
        have hsplit1 : lam ^ (3 / 2 : ℝ) / lam ^ 2 = lam ^ (-(1 / 2 : ℝ)) := by
          rw [← Real.rpow_natCast lam 2, ← Real.rpow_sub hlam_pos]
          norm_num
        have hsplit2 : (1 : ℝ) / lam ^ 2 = lam ^ (-2 : ℝ) := by
          rw [one_div, ← Real.rpow_natCast lam 2, Real.rpow_neg hlam_pos.le]
          norm_num
        calc
          2 * (D : ℝ) ^ 3 * ((k_of lam : ℝ) + 1) / (ε * lam) ^ 2
            ≤ 2 * (D : ℝ) ^ 3 * ((lam * t) ^ (3 / 2 : ℝ) + 2) / (ε * lam) ^ 2 := by
              gcongr
          _ = 2 * (D : ℝ) ^ 3 / ε ^ 2 * (t ^ (3 / 2 : ℝ) * (lam ^ (3 / 2 : ℝ) / lam ^ 2) +
                2 * (1 / lam ^ 2)) := by
              rw [hpow_mul, mul_pow]
              ring
          _ = 2 * (D : ℝ) ^ 3 / ε ^ 2 *
                (t ^ (3 / 2 : ℝ) * lam ^ (-(1 / 2 : ℝ)) + 2 * lam ^ (-2 : ℝ)) := by
              rw [hsplit1, hsplit2]
      have h_lim : Tendsto (fun lam : ℝ ↦
          2 * (D : ℝ) ^ 3 / ε ^ 2 *
            (t ^ (3 / 2 : ℝ) * lam ^ (-(1 / 2 : ℝ)) + 2 * lam ^ (-2 : ℝ)))
          atTop (𝓝 0) := by
        have ht1 : Tendsto (fun lam : ℝ ↦ lam ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) :=
          tendsto_rpow_neg_atTop (by norm_num)
        have ht2 : Tendsto (fun lam : ℝ ↦ lam ^ (-2 : ℝ)) atTop (𝓝 0) :=
          tendsto_rpow_neg_atTop (by norm_num)
        simpa using tendsto_const_nhds.mul
          ((tendsto_const_nhds.mul ht1).add (tendsto_const_nhds.mul ht2))
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_lim
        (Eventually.of_forall fun _ ↦ by positivity) h_le
    have h2 : Tendsto (fun lam : ℝ ↦
        (poissonMeasure (Real.toNNReal (lam * t))).real {m : ℕ | k_of lam < m})
        atTop (𝓝 0) := by
      have h_le2 : ∀ᶠ lam : ℝ in atTop,
          (poissonMeasure (Real.toNNReal (lam * t))).real {m : ℕ | k_of lam < m} ≤
            t⁻¹ * lam ^ (-1 : ℝ) := by
        filter_upwards [eventually_ge_atTop (4 / t)] with lam hlam
        have hlamt_ge : 4 ≤ lam * t := by
          have := mul_le_mul_of_nonneg_right hlam ht.le
          rwa [div_mul_cancel₀ _ ht.ne'] at this
        have hlamt_pos : 0 < lam * t := by linarith
        have hlam_pos : 0 < lam := pos_of_mul_pos_left hlamt_pos ht.le
        have hpow_gt : 2 * (lam * t) ≤ (lam * t) ^ (3 / 2 : ℝ) := by
          have hsq : 2 ≤ (lam * t) ^ (1 / 2 : ℝ) := by
            rw [← Real.sqrt_eq_rpow]; exact Real.le_sqrt_of_sq_le (by linarith)
          calc 2 * (lam * t) ≤ (lam * t) ^ (1 / 2 : ℝ) * (lam * t) := by gcongr
            _ = (lam * t) ^ (3 / 2 : ℝ) := by
              conv_rhs =>
                rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.rpow_add hlamt_pos,
                  Real.rpow_one]
        have hk_ge : (lam * t) ^ (3 / 2 : ℝ) ≤ (k_of lam : ℝ) := Nat.le_ceil _
        have hdiff_ge : lam * t ≤ (lam * t) ^ (3 / 2 : ℝ) - lam * t := by linarith
        have hdiff_pos : 0 < (lam * t) ^ (3 / 2 : ℝ) - lam * t := by linarith
        let r : ℝ≥0 := Real.toNNReal (lam * t)
        have hr_coe : (r : ℝ) = lam * t := Real.coe_toNNReal _ hlamt_pos.le
        have hsub : {m : ℕ | k_of lam < m} ⊆
            {m : ℕ | (lam * t) ^ (3 / 2 : ℝ) - lam * t ≤ |(m : ℝ) - (r : ℝ)|} := by
          intro m hm
          simp only [Set.mem_ofPred_eq] at hm ⊢
          have hm_gt : (lam * t) ^ (3 / 2 : ℝ) < (m : ℝ) := hk_ge.trans_lt (Nat.cast_lt.mpr hm)
          rw [hr_coe, abs_of_nonneg (by linarith)]; linarith
        have hmem : MemLp (fun m : ℕ ↦ (m : ℝ)) 2 (poissonMeasure r) := by
          simpa using
            (memLp_map_measure_iff aestronglyMeasurable_id Measurable.of_discrete.aemeasurable).1
              (TauCeti.Probability.memLp_id_map_cast_poissonMeasure r 2)
        have hcheb_r := meas_ge_le_variance_div_sq hmem hdiff_pos
        rw [TauCeti.Probability.integral_natCast_poissonMeasure r,
          TauCeti.Probability.variance_natCast_poissonMeasure r, hr_coe] at hcheb_r
        have htoReal : (poissonMeasure r).real
            {m : ℕ | (lam * t) ^ (3 / 2 : ℝ) - lam * t ≤ |(m : ℝ) - lam * t|} ≤
            (lam * t) / ((lam * t) ^ (3 / 2 : ℝ) - lam * t) ^ 2 := by
          have h' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb_r
          rwa [← measureReal_def,
            ENNReal.toReal_ofReal (div_nonneg hlamt_pos.le (sq_nonneg _))] at h'
        calc (poissonMeasure (Real.toNNReal (lam * t))).real {m : ℕ | k_of lam < m}
            ≤ (poissonMeasure r).real
                {m : ℕ | (lam * t) ^ (3 / 2 : ℝ) - lam * t ≤ |(m : ℝ) - (r : ℝ)|} :=
              measureReal_mono hsub
          _ = (poissonMeasure r).real
                {m : ℕ | (lam * t) ^ (3 / 2 : ℝ) - lam * t ≤ |(m : ℝ) - lam * t|} := by
              simp [hr_coe]
          _ ≤ (lam * t) / ((lam * t) ^ (3 / 2 : ℝ) - lam * t) ^ 2 := htoReal
          _ ≤ (lam * t) / (lam * t) ^ 2 := by gcongr
          _ = t⁻¹ * lam ^ (-1 : ℝ) := by
              rw [Real.rpow_neg_one]; field_simp [hlam_pos.ne', ht.ne']
      have h_lim2 : Tendsto (fun lam : ℝ ↦ t⁻¹ * lam ^ (-1 : ℝ)) atTop (𝓝 0) := by
        simpa using tendsto_const_nhds.mul (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1))
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_lim2
        (Eventually.of_forall fun _ ↦ measureReal_nonneg) h_le2
    simpa only [add_zero] using h1.add h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub_tend
    (Eventually.of_forall hp_nonneg) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
  exact branchRange_norm_tail_le hlam ht.le hε (k_of lam)

/-- **Lemma 3.4(1), strict threshold form:**
for any `[NeZero D]`, `0 < t`, and `0 < ε`,
`(branchMeasure D lam).real {ω | ε < sSup (norm '' branchRange ... 0 t)} → 0` as `lam → ∞`. -/
theorem tendsto_measureReal_lt_sSup_norm_branchRange_atTop (D : ℕ) [NeZero D]
    {t : ℝ} (ht : 0 < t) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun lam : ℝ ↦ (branchMeasure D lam).real {ω : BranchSampleSpace D |
        ε < sSup (norm '' branchRange (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) 0 t)})
      atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_measureReal_sSup_norm_branchRange_atTop D ht hε)
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
  have : IsProbabilityMeasure (branchMeasure D lam) := isProbabilityMeasure_branchMeasure D hlam
  exact measureReal_mono fun _ (hω : ε < sSup _) ↦ hω.le

/-- **Lemma 3.4(2):**
for any `[NeZero D]`, `0 < t`, and `0 < ε`, the Hausdorff distance from `branchRange ... 0 t`
to `{(0 : EuclideanSpace ℝ (Fin D))}` converges to `0` in probability as `lam → ∞`. -/
theorem tendsto_measureReal_hausdorffDist_branchRange_atTop (D : ℕ) [NeZero D]
    {t : ℝ} (ht : 0 < t) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun lam : ℝ ↦ (branchMeasure D lam).real {ω : BranchSampleSpace D |
        ε < Metric.hausdorffDist (branchRange (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) 0 t) {0}})
      atTop (𝓝 0) := by
  have heq : (fun lam : ℝ ↦ (branchMeasure D lam).real {ω : BranchSampleSpace D |
        ε < Metric.hausdorffDist (branchRange (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) 0 t) {0}}) =
      fun lam : ℝ ↦ (branchMeasure D lam).real {ω : BranchSampleSpace D |
        ε < sSup (norm '' branchRange (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) 0 t)} := by
    ext lam; congr 1; ext ω; simp [hausdorffDist_branchRange_zero_singleton _ _ ht.le]
  rw [heq]
  exact tendsto_measureReal_lt_sSup_norm_branchRange_atTop D ht hε

end BranchConvergence

end Papers.arxiv_2312_05182

