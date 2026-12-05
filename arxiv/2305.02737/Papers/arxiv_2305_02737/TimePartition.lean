module

/- Source paper attribution (adapted work):
Creators: Gil Marques, Marco Martins Afonso, Sílvio Gama.
Title: Tracking Point Vortices and Circulations via Advected Passive Particles: an Estimation
Approach.
Source: arXiv:2305.02737 (v1), https://arxiv.org/abs/2305.02737v1 (arXiv math.OC, 2023-05-04).
Copyright: Copyright © 2023 Gil Marques, Marco Martins Afonso, Sílvio Gama.
License: Creative Commons Attribution 4.0 International (CC BY 4.0),
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (see
Section 5).
Modifications: Adapted in this AI-generated Lean 4 formalization; modifications were made, and
no endorsement by the authors is implied. -/

public import Papers.arxiv_2305_02737.Defs

/-!
# Autocorrelation Partitioning and Trajectory Subproblems

Formalization of Section 4.2 (, lines 165–230 of
`root.tex`) of Marques, Martins Afonso, and Gama
(`arXiv:2305.02737v1`), covering:

1. **Autocorrelation cutoff and `min` vs. `max` counterexample** (line 173 & Algorithm 2,
   ): `Papers.arxiv_2305_02737.IsDecorrelationCutoff`,
   `Papers.arxiv_2305_02737.isDecorrelationCutoff_iff`,
   `Papers.arxiv_2305_02737.IsDecorrelationCutoff.mono_tau`,
   `Papers.arxiv_2305_02737.IsDecorrelationCutoff.mono_alpha`,
   `Papers.arxiv_2305_02737.isDecorrelationCutoff_sup'`,
   `Papers.arxiv_2305_02737.isDecorrelationCutoff_inf'_exists`,
   `Papers.arxiv_2305_02737.exists_min_decorrelation_counterexample`.
2. **Interval partition and Algorithm 2 loop mismatch** (line 175 & lines 223–228):
   `Papers.arxiv_2305_02737.one_le_partitionCount`,
   `Papers.arxiv_2305_02737.partitionCount_bounds`,
   `Papers.arxiv_2305_02737.partitionInterval_nonempty`,
   `Papers.arxiv_2305_02737.partitionInterval_subset`,
   `Papers.arxiv_2305_02737.iUnion_partitionInterval_eq`,
   `Papers.arxiv_2305_02737.partitionInterval_handoff_mem`,
   `Papers.arxiv_2305_02737.algTraj_loop_mismatch_counterexample`.
3. **Trajectory subproblems (, , lines 177–209) and
   witness**:
   `Papers.arxiv_2305_02737.sampleTime_mul_eq_add_mul`,
   `Papers.arxiv_2305_02737.subproblemObjective_nonneg`,
   `Papers.arxiv_2305_02737.subproblemObjective_eq_zero_iff`,
   `Papers.arxiv_2305_02737.subproblemObjectiveOn_nonneg`,
   `Papers.arxiv_2305_02737.IsSubproblemFeasible.kirchhoff`, `.passive`, `.init`, `.mono`,
   `Papers.arxiv_2305_02737.isSubproblemFeasible_of_isProblemFeasible`,
   `Papers.arxiv_2305_02737.isSubproblemFeasible_partitionInterval_of_isProblemFeasible`,
   `Papers.arxiv_2305_02737.subproblemObjective_eq_zero_of_exact`,
   `Papers.arxiv_2305_02737.IsSubproblemMinimizer.feasible`, `.le_of_feasible`,
   `Papers.arxiv_2305_02737.isSubproblemMinimizer_of_exact`,
   `Papers.arxiv_2305_02737.trackingObjective_le_sum_subproblemObjective`,
   `Papers.arxiv_2305_02737.trackingObjective_le_sum_subproblemObjectiveOn`,
   `Papers.arxiv_2305_02737.isSubproblemMinimizer_twoVortexPair`,
   `Papers.arxiv_2305_02737.exists_nontrivial_isSubproblemMinimizer_twoVortexPair`.

## Formalization Notes

* In Algorithm 2 (, line 221 of `root.tex`,
  `arXiv:2305.02737v1`), taking `τ ← min_{1 ≤ p ≤ N_p} {τ_p}` only guarantees `|ρ_p(t)| ≤ α`
  (`t > τ`) for at least one particle (`isDecorrelationCutoff_inf'_exists`), whereas line 173
  requires `∀ p` and needs `τ ← max_{1 ≤ p ≤ N_p} {τ_p}` (`isDecorrelationCutoff_sup'`,
  `exists_min_decorrelation_counterexample`).
* In Algorithm 2 (lines 223–228), initializing `j ← 1` and looping `j ≤ n` over Eq. (6)
  disagrees with the 0-based indexing `j = 0, ..., n - 2` for Eq. (6)
  and `j = n - 1` for Eq. (7) on lines 175–207, omitting `P_0` containing
  `t₀` when `2 ≤ n` and evaluating `P_n` strictly past `t_f`
  (`algTraj_loop_mismatch_counterexample`).
-/

public section

noncomputable section

namespace Papers.arxiv_2305_02737

open TauCeti.PDE
open Set

/-! ### 1. Autocorrelation cutoff, interval partition, and Algorithm 2 discrepancies -/

section AutocorrelationAndPartition

/-- Autocorrelation cutoff predicate: `ρ` stays bounded in absolute value by `α` for all lag times
`t > τ`. -/
def IsDecorrelationCutoff (ρ : ℝ → ℝ) (α τ : ℝ) : Prop :=
  ∀ t : ℝ, τ < t → |ρ t| ≤ α

/-- Pointwise characterization of `IsDecorrelationCutoff`. -/
@[simp, grind =]
theorem isDecorrelationCutoff_iff {ρ : ℝ → ℝ} {α τ : ℝ} :
    IsDecorrelationCutoff ρ α τ ↔ ∀ t : ℝ, τ < t → |ρ t| ≤ α :=
  Iff.rfl

/-- Increasing the lag cutoff `τ₁ ≤ τ₂` preserves `IsDecorrelationCutoff`. -/
theorem IsDecorrelationCutoff.mono_tau {ρ : ℝ → ℝ} {α τ₁ τ₂ : ℝ}
    (h : IsDecorrelationCutoff ρ α τ₁) (hτ : τ₁ ≤ τ₂) :
    IsDecorrelationCutoff ρ α τ₂ :=
  fun t ht ↦ h t (lt_of_le_of_lt hτ ht)

/-- Increasing the amplitude threshold `α₁ ≤ α₂` preserves `IsDecorrelationCutoff`. -/
theorem IsDecorrelationCutoff.mono_alpha {ρ : ℝ → ℝ} {α₁ α₂ τ : ℝ}
    (h : IsDecorrelationCutoff ρ α₁ τ) (hα : α₁ ≤ α₂) :
    IsDecorrelationCutoff ρ α₂ τ :=
  fun t ht ↦ (h t ht).trans hα

/-- Taking the maximum `τ_max := Finset.univ.sup' Finset.univ_nonempty τ_p` of per-particle
decorrelation times satisfies the joint condition `∀ p, IsDecorrelationCutoff (ρ p) α τ_max`. -/
theorem isDecorrelationCutoff_sup' {N_p : ℕ} [NeZero N_p]
    {ρ : Fin N_p → ℝ → ℝ} {α : ℝ} {τ_p : Fin N_p → ℝ}
    (h : ∀ p : Fin N_p, IsDecorrelationCutoff (ρ p) α (τ_p p)) :
    ∀ p : Fin N_p,
      IsDecorrelationCutoff (ρ p) α (Finset.univ.sup' Finset.univ_nonempty τ_p) :=
  fun p ↦ (h p).mono_tau (Finset.le_sup' τ_p (Finset.mem_univ p))

/-- Taking the minimum `τ_min := Finset.univ.inf' Finset.univ_nonempty τ_p` of per-particle
decorrelation times only guarantees `IsDecorrelationCutoff (ρ p) α τ_min` for at least one particle
`p`. -/
theorem isDecorrelationCutoff_inf'_exists {N_p : ℕ} [NeZero N_p]
    {ρ : Fin N_p → ℝ → ℝ} {α : ℝ} {τ_p : Fin N_p → ℝ}
    (h : ∀ p : Fin N_p, IsDecorrelationCutoff (ρ p) α (τ_p p)) :
    ∃ p : Fin N_p,
      IsDecorrelationCutoff (ρ p) α (Finset.univ.inf' Finset.univ_nonempty τ_p) := by
  obtain ⟨p, _, hp⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty τ_p
  exact ⟨p, hp ▸ h p⟩

/-- Counterexample showing that `min` over per-particle decorrelation times fails the joint cutoff
condition `∀ p, IsDecorrelationCutoff (ρ p) α τ`: for `ρ₀(t) = exp(-t)` and `ρ₁(t) = exp(-t / 10)`
with cutoff `α = exp(-1) ∈ (0, 1)` and cutoffs `τ₀ = 1`, `τ₁ = 10`, `min 1 10 = 1` violates the
bound at `t = 2`, whereas `max 1 10 = 10` satisfies it for all particles. -/
theorem exists_min_decorrelation_counterexample :
    ∃ (ρ : Fin 2 → ℝ → ℝ) (α : ℝ) (τ_p : Fin 2 → ℝ),
      α ∈ Set.Ioo (0 : ℝ) 1 ∧
      (∀ p : Fin 2, ρ p 0 = 1 ∧ ∀ t : ℝ, 0 ≤ t → |ρ p t| ≤ 1) ∧
      τ_p 0 = 1 ∧ τ_p 1 = 10 ∧
      (∀ p : Fin 2, IsDecorrelationCutoff (ρ p) α (τ_p p)) ∧
      Finset.univ.inf' Finset.univ_nonempty τ_p = 1 ∧
      Finset.univ.sup' Finset.univ_nonempty τ_p = 10 ∧
      ((1 : ℝ) < 2 ∧ α < |ρ 1 2|) ∧
      ¬ (∀ p : Fin 2,
          IsDecorrelationCutoff (ρ p) α (Finset.univ.inf' Finset.univ_nonempty τ_p)) ∧
      (∀ p : Fin 2,
        IsDecorrelationCutoff (ρ p) α (Finset.univ.sup' Finset.univ_nonempty τ_p)) := by
  let ρ : Fin 2 → ℝ → ℝ := fun p t ↦ if p = 0 then Real.exp (-t) else Real.exp (-t / 10)
  let α : ℝ := Real.exp (-1)
  let τ_p : Fin 2 → ℝ := fun p ↦ if p = 0 then 1 else 10
  have hα : α ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨Real.exp_pos (-1), by simp [α]⟩
  have hnorm : ∀ p : Fin 2, ρ p 0 = 1 ∧ ∀ t : ℝ, 0 ≤ t → |ρ p t| ≤ 1 := fun p ↦ by
    fin_cases p
    · refine ⟨by simp [ρ], fun t ht ↦ ?_⟩
      dsimp [ρ]
      rw [abs_of_pos (Real.exp_pos (-t))]
      exact Real.exp_le_one_iff.mpr (by linarith)
    · refine ⟨by simp [ρ], fun t ht ↦ ?_⟩
      dsimp [ρ]
      rw [abs_of_pos (Real.exp_pos (-t / 10))]
      exact Real.exp_le_one_iff.mpr (by linarith)
  have hcut : ∀ p : Fin 2, IsDecorrelationCutoff (ρ p) α (τ_p p) := fun p t ht ↦ by
    fin_cases p
    · dsimp [ρ, α, τ_p] at ht ⊢
      rw [abs_of_pos (Real.exp_pos (-t))]
      exact Real.exp_le_exp.mpr (by linarith)
    · dsimp [ρ, α, τ_p] at ht ⊢
      rw [abs_of_pos (Real.exp_pos (-t / 10))]
      exact Real.exp_le_exp.mpr (by linarith)
  have hinf : Finset.univ.inf' Finset.univ_nonempty τ_p = 1 := by
    refine le_antisymm (Finset.inf'_le τ_p (Finset.mem_univ (0 : Fin 2))) ?_
    refine (Finset.le_inf'_iff Finset.univ_nonempty τ_p).mpr fun p _ ↦ ?_
    fin_cases p <;> norm_num [τ_p]
  have hsup : Finset.univ.sup' Finset.univ_nonempty τ_p = 10 := by
    refine le_antisymm ?_ (Finset.le_sup' τ_p (Finset.mem_univ (1 : Fin 2)))
    refine (Finset.sup'_le_iff Finset.univ_nonempty τ_p).mpr fun p _ ↦ ?_
    fin_cases p <;> norm_num [τ_p]
  have hwit : (1 : ℝ) < 2 ∧ α < |ρ 1 2| := by
    refine ⟨by norm_num, ?_⟩
    dsimp [ρ, α]
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_lt_exp.mpr (by norm_num)
  have hfail : ¬ (∀ p : Fin 2,
      IsDecorrelationCutoff (ρ p) α (Finset.univ.inf' Finset.univ_nonempty τ_p)) := by
    intro hall
    have h1 := hall 1 2 (by rw [hinf]; exact hwit.1)
    linarith [hwit.2]
  exact ⟨ρ, α, τ_p, hα, hnorm, rfl, rfl, hcut, hinf, hsup, hwit, hfail,
    isDecorrelationCutoff_sup' hcut⟩

/-- For `t₀ < t_f` and `0 < τ`, the partition has at least one subinterval
(`1 ≤ partitionCount t₀ t_f τ`). -/
theorem one_le_partitionCount {t₀ t_f τ : ℝ} (ht : t₀ < t_f) (hτ : 0 < τ) :
    1 ≤ partitionCount t₀ t_f τ := by
  rw [partitionCount_def]
  have hpos : (0 : ℝ) < (t_f - t₀) / τ := div_pos (sub_pos.mpr ht) hτ
  have hceil : (0 : ℤ) < ⌈(t_f - t₀) / τ⌉ := Int.lt_ceil.mpr (by simpa using hpos)
  omega

/-- Exact ceiling bracketing for `partitionCount`: when `t₀ < t_f` and `0 < τ`,
`((n - 1 : ℕ) : ℝ) * τ < t_f - t₀ ≤ (n : ℝ) * τ`. -/
theorem partitionCount_bounds {t₀ t_f τ : ℝ} (ht : t₀ < t_f) (hτ : 0 < τ) :
    ((partitionCount t₀ t_f τ - 1 : ℕ) : ℝ) * τ < t_f - t₀ ∧
      t_f - t₀ ≤ (partitionCount t₀ t_f τ : ℝ) * τ := by
  have h1 : 1 ≤ partitionCount t₀ t_f τ := one_le_partitionCount ht hτ
  have hpos : (0 : ℝ) < (t_f - t₀) / τ := div_pos (sub_pos.mpr ht) hτ
  have hnonneg : (0 : ℤ) ≤ ⌈(t_f - t₀) / τ⌉ := Int.ceil_nonneg hpos.le
  have hcast : (partitionCount t₀ t_f τ : ℝ) = (⌈(t_f - t₀) / τ⌉ : ℝ) := by
    rw [partitionCount_def]
    exact_mod_cast Int.toNat_of_nonneg hnonneg
  have hsub : ((partitionCount t₀ t_f τ - 1 : ℕ) : ℝ) =
      (partitionCount t₀ t_f τ : ℝ) - 1 := by
    rw [Nat.cast_sub h1, Nat.cast_one]
  refine ⟨?_, ?_⟩
  · have hlt : (⌈(t_f - t₀) / τ⌉ : ℝ) - 1 < (t_f - t₀) / τ := by
      linarith [Int.ceil_lt_add_one ((t_f - t₀) / τ)]
    rw [hsub, hcast]
    exact (lt_div_iff₀ hτ).mp hlt
  · have hle : (t_f - t₀) / τ ≤ (⌈(t_f - t₀) / τ⌉ : ℝ) := Int.le_ceil ((t_f - t₀) / τ)
    rw [hcast]
    exact (div_le_iff₀ hτ).mp hle

/-- Every subinterval `partitionInterval t₀ t_f τ (partitionCount t₀ t_f τ) j` is nonempty when
`t₀ < t_f` and `0 < τ`. -/
theorem partitionInterval_nonempty {t₀ t_f τ : ℝ} (ht : t₀ < t_f) (hτ : 0 < τ) (j : ℕ) :
    (partitionInterval t₀ t_f τ (partitionCount t₀ t_f τ) j).Nonempty := by
  rw [partitionInterval_def]
  split_ifs with hj
  · exact Set.nonempty_Icc.mpr (by push_cast; nlinarith)
  · exact Set.nonempty_Icc.mpr (by linarith [(partitionCount_bounds ht hτ).1])

/-- Every subinterval `partitionInterval t₀ t_f τ (partitionCount t₀ t_f τ) j` lies inside
`Set.Icc t₀ t_f` when `t₀ < t_f` and `0 < τ`. -/
theorem partitionInterval_subset {t₀ t_f τ : ℝ} (ht : t₀ < t_f) (hτ : 0 < τ) (j : ℕ) :
    partitionInterval t₀ t_f τ (partitionCount t₀ t_f τ) j ⊆ Set.Icc t₀ t_f := by
  rw [partitionInterval_def]
  have hbounds := partitionCount_bounds ht hτ
  split_ifs with hj
  · refine Set.Icc_subset_Icc (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hτ.le)) ?_
    have hj_le : ((j + 1 : ℕ) : ℝ) ≤ ((partitionCount t₀ t_f τ - 1 : ℕ) : ℝ) :=
      Nat.cast_le.mpr (Nat.le_pred_of_lt hj)
    have hmul : ((j + 1 : ℕ) : ℝ) * τ ≤ ((partitionCount t₀ t_f τ - 1 : ℕ) : ℝ) * τ :=
      mul_le_mul_of_nonneg_right hj_le hτ.le
    linarith
  · exact Set.Icc_subset_Icc (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hτ.le)) le_rfl

/-- The `partitionCount t₀ t_f τ` subintervals cover `Set.Icc t₀ t_f` exactly. -/
theorem iUnion_partitionInterval_eq {t₀ t_f τ : ℝ} (ht : t₀ < t_f) (hτ : 0 < τ) :
    (⋃ j : Fin (partitionCount t₀ t_f τ),
        partitionInterval t₀ t_f τ (partitionCount t₀ t_f τ) j) = Set.Icc t₀ t_f := by
  refine Set.Subset.antisymm (Set.iUnion_subset fun j ↦ partitionInterval_subset ht hτ j) ?_
  intro t ht_mem
  have h1 : 1 ≤ partitionCount t₀ t_f τ := one_le_partitionCount ht hτ
  by_cases hlast : t₀ + ((partitionCount t₀ t_f τ - 1 : ℕ) : ℝ) * τ ≤ t
  · refine Set.mem_iUnion.mpr ⟨⟨partitionCount t₀ t_f τ - 1, Nat.sub_lt h1 one_pos⟩, ?_⟩
    rw [partitionInterval_def]
    split_ifs with hlt
    · exfalso; dsimp at hlt; omega
    · exact ⟨hlast, ht_mem.2⟩
  · push Not at hlast
    let k : ℕ := Nat.floor ((t - t₀) / τ)
    have hk_nonneg : 0 ≤ (t - t₀) / τ := div_nonneg (sub_nonneg.mpr ht_mem.1) hτ.le
    have hk_le : (k : ℝ) ≤ (t - t₀) / τ := Nat.floor_le hk_nonneg
    have hk_lt : (t - t₀) / τ < (k : ℝ) + 1 := Nat.lt_floor_add_one ((t - t₀) / τ)
    have hlow : t₀ + (k : ℝ) * τ ≤ t := by linarith [(le_div_iff₀ hτ).mp hk_le]
    have hhigh : t ≤ t₀ + ((k + 1 : ℕ) : ℝ) * τ := by
      push_cast
      linarith [(div_lt_iff₀ hτ).mp hk_lt]
    have hk_real : (k : ℝ) * τ < ((partitionCount t₀ t_f τ - 1 : ℕ) : ℝ) * τ := by linarith
    have hk_nat : k < partitionCount t₀ t_f τ - 1 := by
      exact_mod_cast lt_of_mul_lt_mul_right hk_real hτ.le
    refine Set.mem_iUnion.mpr ⟨⟨k, by omega⟩, ?_⟩
    rw [partitionInterval_def]
    split_ifs with hlt
    · exact ⟨hlow, hhigh⟩
    · exfalso; dsimp at hlt; omega

/-- Adjacent subintervals `P_j` and `P_{j+1}` (`j + 1 < partitionCount t₀ t_f τ`) share the handoff
time `t₀ + ((j + 1 : ℕ) : ℝ) * τ`. -/
theorem partitionInterval_handoff_mem {t₀ t_f τ : ℝ} (ht : t₀ < t_f) (hτ : 0 < τ)
    {j : ℕ} (hj : j + 1 < partitionCount t₀ t_f τ) :
    t₀ + ((j + 1 : ℕ) : ℝ) * τ ∈
        partitionInterval t₀ t_f τ (partitionCount t₀ t_f τ) j ∧
      t₀ + ((j + 1 : ℕ) : ℝ) * τ ∈
        partitionInterval t₀ t_f τ (partitionCount t₀ t_f τ) (j + 1) := by
  have hj_mem : t₀ + ((j + 1 : ℕ) : ℝ) * τ ∈
      partitionInterval t₀ t_f τ (partitionCount t₀ t_f τ) j := by
    rw [partitionInterval_def]
    split_ifs
    exact ⟨by push_cast; nlinarith, le_rfl⟩
  have hsucc_mem : t₀ + ((j + 1 : ℕ) : ℝ) * τ ∈
      partitionInterval t₀ t_f τ (partitionCount t₀ t_f τ) (j + 1) := by
    rw [partitionInterval_def]
    split_ifs with hj1
    · exact ⟨le_rfl, by push_cast; nlinarith⟩
    · have heq : j + 1 = partitionCount t₀ t_f τ - 1 := by omega
      rw [heq]
      exact ⟨le_rfl, by linarith [(partitionCount_bounds ht hτ).1]⟩
  exact ⟨hj_mem, hsucc_mem⟩

/-- Interval-partition boundary and coverage mismatch for 1-based loop indexing (`j = 1, ..., n`
instead of `0, ..., n - 1`): for any `t₀ < t_f` and `0 < τ` (`n := partitionCount t₀ t_f τ`), the
`j = n` interval `[t₀ + n * τ, t₀ + (n + 1) * τ]` has right endpoint strictly past `t_f` (hence
outside `[t₀, t_f]`), and whenever `τ < t_f - t₀` (`2 ≤ n`), `t₀` lies in `P_0` but in none of the
intervals for `j ≥ 1`. -/
theorem algTraj_loop_mismatch_counterexample {t₀ t_f τ : ℝ} (ht : t₀ < t_f) (hτ : 0 < τ) :
    t_f < t₀ + ((partitionCount t₀ t_f τ + 1 : ℕ) : ℝ) * τ ∧
      t₀ + ((partitionCount t₀ t_f τ + 1 : ℕ) : ℝ) * τ ∉ Set.Icc t₀ t_f ∧
      (τ < t_f - t₀ →
        2 ≤ partitionCount t₀ t_f τ ∧
          t₀ ∈ partitionInterval t₀ t_f τ (partitionCount t₀ t_f τ) 0 ∧
          ∀ j : ℕ, 1 ≤ j →
            t₀ ∉ Set.Icc (t₀ + (j : ℝ) * τ) (t₀ + ((j + 1 : ℕ) : ℝ) * τ) ∧
              t₀ ∉ partitionInterval t₀ t_f τ (partitionCount t₀ t_f τ) j) := by
  have hright : t_f < t₀ + ((partitionCount t₀ t_f τ + 1 : ℕ) : ℝ) * τ := by
    have hupper := (partitionCount_bounds ht hτ).2
    push_cast
    linarith
  refine ⟨hright, fun hmem ↦ not_lt_of_ge hmem.2 hright, fun hlt ↦ ?_⟩
  have hn2 : 2 ≤ partitionCount t₀ t_f τ := by
    rw [partitionCount_def]
    have hgt1 : (1 : ℝ) < (t_f - t₀) / τ := (one_lt_div hτ).mpr hlt
    have hceil2 : (2 : ℤ) ≤ ⌈(t_f - t₀) / τ⌉ := by
      have : (1 : ℤ) < ⌈(t_f - t₀) / τ⌉ := Int.lt_ceil.mpr (by simpa using hgt1)
      omega
    omega
  have hp0 : t₀ ∈ partitionInterval t₀ t_f τ (partitionCount t₀ t_f τ) 0 := by
    rw [partitionInterval_def]
    split_ifs with h0
    · exact ⟨by simp, by simp [hτ.le]⟩
    · omega
  refine ⟨hn2, hp0, fun j hj ↦ ?_⟩
  have hnot_icc : t₀ ∉ Set.Icc (t₀ + (j : ℝ) * τ) (t₀ + ((j + 1 : ℕ) : ℝ) * τ) := by
    intro hmem
    have hj_real : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    linarith [hmem.1, mul_pos (lt_of_lt_of_le zero_lt_one hj_real) hτ]
  refine ⟨hnot_icc, ?_⟩
  rw [partitionInterval_def]
  split_ifs with hjn
  · exact hnot_icc
  · intro hmem
    have hpred_real : (1 : ℝ) ≤ ((partitionCount t₀ t_f τ - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 1 ≤ partitionCount t₀ t_f τ - 1)
    linarith [hmem.1, mul_pos (lt_of_lt_of_le zero_lt_one hpred_real) hτ]

end AutocorrelationAndPartition

/-! ### 2. Subproblem decomposition, optimality, and objective domination -/

section SubproblemDecomposition

/-- When `τ = k_τ * h`, the sample instant `sampleTime t₀ h (j * k_τ)` coincides with the
partition node `t₀ + j * τ`. -/
theorem sampleTime_mul_eq_add_mul {t₀ h τ : ℝ} {j k_τ : ℕ} (hτ : τ = (k_τ : ℝ) * h) :
    sampleTime t₀ h (j * k_τ) = t₀ + (j : ℝ) * τ := by
  rw [sampleTime_apply, Nat.cast_mul, hτ]
  ring

/-- The subproblem least-squares objective `subproblemObjective` is always nonnegative. -/
theorem subproblemObjective_nonneg (t₀ h : ℝ) (kStart kEnd N_p : ℕ)
    (z_obs : ℕ → Fin N_p → ℂ) (z_tilde : ℝ → Fin N_p → ℂ) :
    0 ≤ subproblemObjective t₀ h kStart kEnd N_p z_obs z_tilde := by
  rw [subproblemObjective_def]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- `subproblemObjective` vanishes if and only if the model trajectory matches every observation at
all sampling indices `k ∈ [kStart, kEnd]`. -/
theorem subproblemObjective_eq_zero_iff (t₀ h : ℝ) (kStart kEnd N_p : ℕ)
    (z_obs : ℕ → Fin N_p → ℂ) (z_tilde : ℝ → Fin N_p → ℂ) :
    subproblemObjective t₀ h kStart kEnd N_p z_obs z_tilde = 0 ↔
      ∀ k : ℕ, kStart ≤ k → k ≤ kEnd → ∀ p : Fin N_p,
        z_tilde (sampleTime t₀ h k) p = z_obs k p := by
  rw [subproblemObjective_def, Finset.sum_eq_zero_iff_of_nonneg
    (fun k _ ↦ Finset.sum_nonneg fun p _ ↦ sq_nonneg _)]
  refine ⟨fun hk_sum k hk1 hk2 p ↦ ?_, fun hmatch k hk ↦ Finset.sum_eq_zero fun p _ ↦ ?_⟩
  · have hp_sq := (Finset.sum_eq_zero_iff_of_nonneg (fun q _ ↦ sq_nonneg _)).mp
      (hk_sum k (Finset.mem_Icc.mpr ⟨hk1, hk2⟩)) p (Finset.mem_univ p)
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hp_sq))
  · obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
    rw [hmatch k hk1 hk2 p, sub_self, norm_zero, sq_eq_zero_iff]

/-- The subinterval-restricted least-squares objective `subproblemObjectiveOn` is always
nonnegative. -/
theorem subproblemObjectiveOn_nonneg (P_j : Set ℝ) (t₀ h : ℝ) (N_t N_p : ℕ)
    (z_obs : ℕ → Fin N_p → ℂ) (z_tilde : ℝ → Fin N_p → ℂ) :
    0 ≤ subproblemObjectiveOn P_j t₀ h N_t N_p z_obs z_tilde := by
  rw [subproblemObjectiveOn_def]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Extracts the Kirchhoff point-vortex trajectory condition from `IsSubproblemFeasible`. -/
theorem IsSubproblemFeasible.kirchhoff {P_j : Set ℝ} {t_start : ℝ} {N_v N_p : ℕ}
    {z_p_start : Fin N_p → ℂ} {Γ : Fin N_v → ℝ} {z_v : ℝ → Fin N_v → ℂ}
    {z_tilde : ℝ → Fin N_p → ℂ}
    (h : IsSubproblemFeasible P_j t_start N_v N_p z_p_start Γ z_v z_tilde) :
    IsKirchhoffVortexTrajectoryOn Γ P_j z_v :=
  (isSubproblemFeasible_iff.mp h).1

/-- Extracts the advected passive-particle trajectory condition from `IsSubproblemFeasible`. -/
theorem IsSubproblemFeasible.passive {P_j : Set ℝ} {t_start : ℝ} {N_v N_p : ℕ}
    {z_p_start : Fin N_p → ℂ} {Γ : Fin N_v → ℝ} {z_v : ℝ → Fin N_v → ℂ}
    {z_tilde : ℝ → Fin N_p → ℂ}
    (h : IsSubproblemFeasible P_j t_start N_v N_p z_p_start Γ z_v z_tilde) :
    IsPassiveParticleTrajectoryOn Γ z_v P_j z_tilde :=
  (isSubproblemFeasible_iff.mp h).2.1

/-- Extracts the subinterval initial particle condition from `IsSubproblemFeasible`. -/
theorem IsSubproblemFeasible.init {P_j : Set ℝ} {t_start : ℝ} {N_v N_p : ℕ}
    {z_p_start : Fin N_p → ℂ} {Γ : Fin N_v → ℝ} {z_v : ℝ → Fin N_v → ℂ}
    {z_tilde : ℝ → Fin N_p → ℂ}
    (h : IsSubproblemFeasible P_j t_start N_v N_p z_p_start Γ z_v z_tilde) :
    z_tilde t_start = z_p_start :=
  (isSubproblemFeasible_iff.mp h).2.2

/-- Restricting `IsSubproblemFeasible` to any subset `P_j' ⊆ P_j` preserves feasibility. -/
theorem IsSubproblemFeasible.mono {P_j' P_j : Set ℝ} {t_start : ℝ} {N_v N_p : ℕ}
    {z_p_start : Fin N_p → ℂ} {Γ : Fin N_v → ℝ} {z_v : ℝ → Fin N_v → ℂ}
    {z_tilde : ℝ → Fin N_p → ℂ}
    (h : IsSubproblemFeasible P_j t_start N_v N_p z_p_start Γ z_v z_tilde) (hP : P_j' ⊆ P_j) :
    IsSubproblemFeasible P_j' t_start N_v N_p z_p_start Γ z_v z_tilde := by
  obtain ⟨hcoll, hderiv⟩ := isPassiveParticleTrajectoryOn_iff.mp h.passive
  exact isSubproblemFeasible_iff.mpr
    ⟨h.kirchhoff.mono hP,
      isPassiveParticleTrajectoryOn_iff.mpr
        ⟨fun t ht p v ↦ hcoll t (hP ht) p v, fun t ht p ↦ (hderiv t (hP ht) p).mono hP⟩,
      h.init⟩

/-- Any globally feasible trajectory `(Γ, z_v, z_tilde)` on `[t₀, t_f]` restricts to a feasible
subproblem trajectory on every subinterval `P_j ⊆ Set.Icc t₀ t_f` with initial particle state
`z_tilde t_start`. -/
theorem isSubproblemFeasible_of_isProblemFeasible {t₀ t_f t_start : ℝ} {P_j : Set ℝ}
    {N_v N_p : ℕ} {z_p0 : Fin N_p → ℂ} {Γ : Fin N_v → ℝ}
    {z_v : ℝ → Fin N_v → ℂ} {z_tilde : ℝ → Fin N_p → ℂ}
    (hfeas : IsProblemFeasible t₀ t_f N_v N_p z_p0 Γ z_v z_tilde)
    (hP : P_j ⊆ Set.Icc t₀ t_f) :
    IsSubproblemFeasible P_j t_start N_v N_p (z_tilde t_start) Γ z_v z_tilde := by
  obtain ⟨hkirch, hpass, _⟩ := isProblemFeasible_iff.mp hfeas
  obtain ⟨hcoll, hderiv⟩ := isPassiveParticleTrajectoryOn_iff.mp hpass
  exact isSubproblemFeasible_iff.mpr
    ⟨hkirch.mono hP,
      isPassiveParticleTrajectoryOn_iff.mpr
        ⟨fun t ht p v ↦ hcoll t (hP ht) p v, fun t ht p ↦ (hderiv t (hP ht) p).mono hP⟩,
      rfl⟩

/-- Any globally feasible trajectory `(Γ, z_v, z_tilde)` on `[t₀, t_f]` restricts to a feasible
subproblem trajectory on each partition subinterval `partitionInterval t₀ t_f τ n j`
(`t₀ < t_f`, `0 < τ`). -/
theorem isSubproblemFeasible_partitionInterval_of_isProblemFeasible
    {t₀ t_f τ t_start : ℝ} (ht : t₀ < t_f) (hτ : 0 < τ) (j : ℕ)
    {N_v N_p : ℕ} {z_p0 : Fin N_p → ℂ} {Γ : Fin N_v → ℝ}
    {z_v : ℝ → Fin N_v → ℂ} {z_tilde : ℝ → Fin N_p → ℂ}
    (hfeas : IsProblemFeasible t₀ t_f N_v N_p z_p0 Γ z_v z_tilde) :
    IsSubproblemFeasible (partitionInterval t₀ t_f τ (partitionCount t₀ t_f τ) j)
      t_start N_v N_p (z_tilde t_start) Γ z_v z_tilde :=
  isSubproblemFeasible_of_isProblemFeasible hfeas (partitionInterval_subset ht hτ j)

/-- An exact observation match on all indices `k ∈ [kStart, kEnd]` gives zero `subproblemObjective`.
-/
theorem subproblemObjective_eq_zero_of_exact {t₀ h : ℝ} {kStart kEnd N_p : ℕ}
    {z_obs : ℕ → Fin N_p → ℂ} {z_tilde : ℝ → Fin N_p → ℂ}
    (hobs : ∀ k : ℕ, kStart ≤ k → k ≤ kEnd → ∀ p : Fin N_p,
      z_tilde (sampleTime t₀ h k) p = z_obs k p) :
    subproblemObjective t₀ h kStart kEnd N_p z_obs z_tilde = 0 :=
  (subproblemObjective_eq_zero_iff t₀ h kStart kEnd N_p z_obs z_tilde).mpr hobs

/-- Extracts subproblem feasibility from `IsSubproblemMinimizer`. -/
theorem IsSubproblemMinimizer.feasible {P_j : Set ℝ} {t_start t₀ h : ℝ}
    {kStart kEnd N_v N_p : ℕ} {z_p_start : Fin N_p → ℂ} {z_obs : ℕ → Fin N_p → ℂ}
    {Γ : Fin N_v → ℝ} {z_v : ℝ → Fin N_v → ℂ} {z_tilde : ℝ → Fin N_p → ℂ}
    (hmin : IsSubproblemMinimizer P_j t_start t₀ h kStart kEnd N_v N_p z_p_start z_obs
      Γ z_v z_tilde) :
    IsSubproblemFeasible P_j t_start N_v N_p z_p_start Γ z_v z_tilde :=
  (isSubproblemMinimizer_iff.mp hmin).1

/-- Objective inequality comparing a subproblem minimizer against any feasible candidate. -/
theorem IsSubproblemMinimizer.le_of_feasible {P_j : Set ℝ} {t_start t₀ h : ℝ}
    {kStart kEnd N_v N_p : ℕ} {z_p_start : Fin N_p → ℂ} {z_obs : ℕ → Fin N_p → ℂ}
    {Γ : Fin N_v → ℝ} {z_v z_v' : ℝ → Fin N_v → ℂ} {z_tilde z_tilde' : ℝ → Fin N_p → ℂ}
    (hmin : IsSubproblemMinimizer P_j t_start t₀ h kStart kEnd N_v N_p z_p_start z_obs
      Γ z_v z_tilde)
    (hfeas : IsSubproblemFeasible P_j t_start N_v N_p z_p_start Γ z_v' z_tilde') :
    subproblemObjective t₀ h kStart kEnd N_p z_obs z_tilde ≤
      subproblemObjective t₀ h kStart kEnd N_p z_obs z_tilde' :=
  (isSubproblemMinimizer_iff.mp hmin).2 z_v' z_tilde' hfeas

/-- Any feasible subproblem trajectory whose particle trajectory matches `z_obs` at all sampling
indices `k ∈ [kStart, kEnd]` has zero `subproblemObjective` and is therefore a global subproblem
minimizer (`IsSubproblemMinimizer`). -/
theorem isSubproblemMinimizer_of_exact {P_j : Set ℝ} {t_start t₀ h : ℝ}
    {kStart kEnd N_v N_p : ℕ} {z_p_start : Fin N_p → ℂ} {z_obs : ℕ → Fin N_p → ℂ}
    {Γ : Fin N_v → ℝ} {z_v : ℝ → Fin N_v → ℂ} {z_tilde : ℝ → Fin N_p → ℂ}
    (hfeas : IsSubproblemFeasible P_j t_start N_v N_p z_p_start Γ z_v z_tilde)
    (hobs : ∀ k : ℕ, kStart ≤ k → k ≤ kEnd → ∀ p : Fin N_p,
      z_tilde (sampleTime t₀ h k) p = z_obs k p) :
    IsSubproblemMinimizer P_j t_start t₀ h kStart kEnd N_v N_p z_p_start z_obs Γ z_v z_tilde := by
  refine isSubproblemMinimizer_iff.mpr ⟨hfeas, fun _ z_tilde' _ ↦ ?_⟩
  rw [subproblemObjective_eq_zero_of_exact hobs]
  exact subproblemObjective_nonneg t₀ h kStart kEnd N_p z_obs z_tilde'

private lemma sum_biUnion_le_sum {ι α : Type*} [DecidableEq α]
    (s : Finset ι) (g : ι → Finset α) {f : α → ℝ} (hf : ∀ a, 0 ≤ f a) :
    ∑ a ∈ s.biUnion g, f a ≤ ∑ i ∈ s, ∑ a ∈ g i, f a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    have huni : ∑ a ∈ g i ∪ s.biUnion g, f a ≤
        (∑ a ∈ g i, f a) + ∑ a ∈ s.biUnion g, f a := by
      have hdisj : Disjoint (g i) (s.biUnion g \ g i) :=
        Finset.disjoint_left.mpr fun _ ha hb ↦ (Finset.mem_sdiff.mp hb).2 ha
      have hunion_split : ∑ a ∈ g i ∪ s.biUnion g, f a =
          (∑ a ∈ g i, f a) + ∑ a ∈ s.biUnion g \ g i, f a := by
        rw [← Finset.sum_union hdisj, Finset.union_sdiff_self_eq_union]
      rw [hunion_split]
      exact add_le_add le_rfl
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.sdiff_subset (t := g i)) fun _ _ _ ↦ hf _)
    exact huni.trans (by gcongr)

/-- The full tracking objective `trackingObjective t₀ h N_t N_p z_obs z_tilde` is bounded above by
the sum of the `n` subproblem objectives `subproblemObjective` across the partition indices
`[j * k_τ, (j + 1) * k_τ]` (`j < n - 1`) and `[(n - 1) * k_τ, N_t - 1]`. -/
theorem trackingObjective_le_sum_subproblemObjective
    (t₀ h : ℝ) {n N_t k_τ N_p : ℕ}
    (hn : 1 ≤ n) (hNt : 1 ≤ N_t) (hlast : (n - 1) * k_τ ≤ N_t - 1)
    (z_obs : ℕ → Fin N_p → ℂ) (z_tilde : ℝ → Fin N_p → ℂ) :
    trackingObjective t₀ h N_t N_p z_obs z_tilde ≤
      (∑ j : Fin (n - 1),
        subproblemObjective t₀ h ((j : ℕ) * k_τ) (((j : ℕ) + 1) * k_τ) N_p z_obs z_tilde) +
        subproblemObjective t₀ h ((n - 1) * k_τ) (N_t - 1) N_p z_obs z_tilde := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
  simp only [Nat.succ_sub_one] at hlast ⊢
  let term : ℕ → ℝ := fun k ↦ ∑ p : Fin N_p, ‖z_tilde (sampleTime t₀ h k) p - z_obs k p‖ ^ 2
  have hterm_nonneg : ∀ k : ℕ, 0 ≤ term k := fun _ ↦
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have htrack : trackingObjective t₀ h N_t N_p z_obs z_tilde =
      ∑ k ∈ Finset.Icc 0 (N_t - 1), term k := by
    rw [trackingObjective_def, Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ term k) N_t]
    congr 1
    ext k
    simp only [Finset.mem_range, Finset.mem_Icc, zero_le, true_and]
    omega
  have hsplit : Finset.Icc 0 (N_t - 1) =
      Finset.Ico 0 (m * k_τ) ∪ Finset.Icc (m * k_τ) (N_t - 1) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico, zero_le, true_and]
    omega
  have hdisj : Disjoint (Finset.Ico 0 (m * k_τ)) (Finset.Icc (m * k_τ) (N_t - 1)) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_Ico] at hk1
    simp only [Finset.mem_Icc] at hk2
    omega
  have hhead_sub : Finset.Ico 0 (m * k_τ) ⊆
      Finset.univ.biUnion fun j : Fin m ↦
        Finset.Icc ((j : ℕ) * k_τ) (((j : ℕ) + 1) * k_τ) := by
    intro k hk
    simp only [Finset.mem_Ico, zero_le, true_and] at hk
    have hk_tau : 0 < k_τ := by
      by_contra h0
      have hk0 : k_τ = 0 := by omega
      rw [hk0, mul_zero] at hk
      omega
    have hj_lt : k / k_τ < m := by
      rw [Nat.div_lt_iff_lt_mul hk_tau]
      exact hk
    refine Finset.mem_biUnion.mpr ⟨⟨k / k_τ, hj_lt⟩, Finset.mem_univ _, Finset.mem_Icc.mpr ⟨?_, ?_⟩⟩
    · exact Nat.div_mul_le_self k k_τ
    · dsimp
      rw [mul_comm]
      exact (Nat.lt_mul_div_succ k hk_tau).le
  rw [htrack, hsplit, Finset.sum_union hdisj]
  have hhead_le : ∑ k ∈ Finset.Ico 0 (m * k_τ), term k ≤
      ∑ j : Fin m,
        subproblemObjective t₀ h ((j : ℕ) * k_τ) (((j : ℕ) + 1) * k_τ) N_p z_obs z_tilde := by
    calc ∑ k ∈ Finset.Ico 0 (m * k_τ), term k
        ≤ ∑ k ∈ Finset.univ.biUnion (fun j : Fin m ↦
            Finset.Icc ((j : ℕ) * k_τ) (((j : ℕ) + 1) * k_τ)), term k :=
          Finset.sum_le_sum_of_subset_of_nonneg hhead_sub fun _ _ _ ↦ hterm_nonneg _
      _ ≤ ∑ j : Fin m,
            ∑ k ∈ Finset.Icc ((j : ℕ) * k_τ) (((j : ℕ) + 1) * k_τ), term k :=
          sum_biUnion_le_sum Finset.univ _ hterm_nonneg
      _ = ∑ j : Fin m,
            subproblemObjective t₀ h ((j : ℕ) * k_τ) (((j : ℕ) + 1) * k_τ) N_p z_obs z_tilde := by
          simp_rw [subproblemObjective_def]
          rfl
  exact add_le_add hhead_le
    (subproblemObjective_def t₀ h (m * k_τ) (N_t - 1) N_p z_obs z_tilde).ge

/-- General non-commensurate subinterval objective domination: for arbitrary `t₀ < t_f`, `0 < τ`,
and `0 ≤ h` with all sample times `t₀ + h * k` (`k < N_t`) lying in `[t₀, t_f]`, `trackingObjective`
is bounded above by the sum of `subproblemObjectiveOn` over all `partitionCount t₀ t_f τ`
partition subintervals. -/
theorem trackingObjective_le_sum_subproblemObjectiveOn
    {t₀ t_f h τ : ℝ} (ht : t₀ < t_f) (hτ : 0 < τ) (hh : 0 ≤ h)
    {N_t N_p : ℕ} (hbound : t₀ + h * ((N_t - 1 : ℕ) : ℝ) ≤ t_f)
    (z_obs : ℕ → Fin N_p → ℂ) (z_tilde : ℝ → Fin N_p → ℂ) :
    trackingObjective t₀ h N_t N_p z_obs z_tilde ≤
      ∑ j : Fin (partitionCount t₀ t_f τ),
        subproblemObjectiveOn
          (partitionInterval t₀ t_f τ (partitionCount t₀ t_f τ) j)
          t₀ h N_t N_p z_obs z_tilde := by
  let n : ℕ := partitionCount t₀ t_f τ
  let P : Fin n → Set ℝ := fun j ↦ partitionInterval t₀ t_f τ n j
  let g : Fin n → Finset (Fin N_t) := fun j ↦
    @Finset.filter (Fin N_t) (fun k : Fin N_t ↦ sampleTime t₀ h k ∈ P j)
      (fun _ ↦ Classical.propDecidable _) Finset.univ
  let term : Fin N_t → ℝ := fun k ↦
    ∑ p : Fin N_p, ‖z_tilde (sampleTime t₀ h k) p - z_obs k p‖ ^ 2
  have hterm_nonneg : ∀ k : Fin N_t, 0 ≤ term k := fun _ ↦
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsub : (Finset.univ : Finset (Fin N_t)) ⊆ Finset.univ.biUnion g := by
    intro k _
    have hk_le_pred : (k : ℕ) ≤ N_t - 1 := Nat.le_pred_of_lt k.isLt
    have hk_real : ((k : ℕ) : ℝ) ≤ ((N_t - 1 : ℕ) : ℝ) := Nat.cast_le.mpr hk_le_pred
    have hsample_mem : sampleTime t₀ h k ∈ Set.Icc t₀ t_f := by
      rw [sampleTime_apply]
      refine ⟨le_add_of_nonneg_right (mul_nonneg hh (Nat.cast_nonneg _)), ?_⟩
      have hmul : h * ((k : ℕ) : ℝ) ≤ h * ((N_t - 1 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left hk_real hh
      linarith
    rw [← iUnion_partitionInterval_eq ht hτ, Set.mem_iUnion] at hsample_mem
    obtain ⟨j, hj⟩ := hsample_mem
    refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, ?_⟩
    exact (@Finset.mem_filter (Fin N_t) (fun m : Fin N_t ↦ sampleTime t₀ h m ∈ P j)
      (fun _ ↦ Classical.propDecidable _) Finset.univ k).mpr ⟨Finset.mem_univ k, hj⟩
  calc trackingObjective t₀ h N_t N_p z_obs z_tilde
      = ∑ k : Fin N_t, term k := trackingObjective_def t₀ h N_t N_p z_obs z_tilde
    _ ≤ ∑ k ∈ Finset.univ.biUnion g, term k :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ hterm_nonneg _
    _ ≤ ∑ j : Fin n, ∑ k ∈ g j, term k :=
        sum_biUnion_le_sum Finset.univ g hterm_nonneg
    _ = ∑ j : Fin n, subproblemObjectiveOn (P j) t₀ h N_t N_p z_obs z_tilde := by
        simp_rw [subproblemObjectiveOn_def]
        rfl

private lemma passive_zero_twoVortexPair (γ : ℝ) {R : ℝ} (hR : 0 < R) (J : Set ℝ) :
    IsPassiveParticleTrajectoryOn (fun _ : Fin 2 ↦ γ) (twoVortexPair γ R) J
      (fun _ (_ : Fin 1) ↦ 0) := by
  rw [isPassiveParticleTrajectoryOn_iff]
  refine ⟨fun t _ _ v ↦ ?_, fun t _ _ ↦ ?_⟩
  · have hne0 : circleMap 0 R (γ / (4 * Real.pi * R ^ 2) * t) ≠ 0 := by
      simpa using circleMap_ne_center (c := 0) hR.ne' (θ := γ / (4 * Real.pi * R ^ 2) * t)
    fin_cases v
    · simpa [twoVortexPair_apply_zero] using hne0.symm
    · simpa [twoVortexPair_apply_one] using (neg_ne_zero.mpr hne0).symm
  · have hvel : passiveParticleVelocity (fun _ : Fin 2 ↦ γ) (twoVortexPair γ R t) 0 = 0 := by
      simp only [passiveParticleVelocity_apply, Fin.sum_univ_two, twoVortexPair_apply_zero,
        twoVortexPair_apply_one, zero_sub, planarBiotSavartKernel_neg, smul_neg, neg_neg,
        neg_add_cancel]
    rw [hvel]
    exact hasDerivWithinAt_const t J (0 : ℂ)

/-- Concrete analytical subproblem minimizer on `twoVortexPair`: for any time subinterval `P_j`,
two equal-circulation antipodal vortices `(γ, γ)` orbiting at radius `R > 0` with a stationary
passive particle observed at `0` yield a zero-residual feasible subproblem minimizer. -/
theorem isSubproblemMinimizer_twoVortexPair (P_j : Set ℝ) (t_start t₀ h γ : ℝ)
    {R : ℝ} (hR : 0 < R) (kStart kEnd : ℕ) :
    IsSubproblemMinimizer P_j t_start t₀ h kStart kEnd 2 1
      (fun _ ↦ 0) (fun _ _ ↦ 0) (fun _ ↦ γ) (twoVortexPair γ R) (fun _ _ ↦ 0) := by
  refine isSubproblemMinimizer_of_exact ?_ (fun _ _ _ _ ↦ rfl)
  exact isSubproblemFeasible_iff.mpr
    ⟨(isKirchhoffVortexTrajectoryOn_twoVortexPair γ hR).mono (Set.subset_univ _),
      passive_zero_twoVortexPair γ hR P_j, rfl⟩

/-- Non-degenerate subproblem minimizer witness with nonzero circulations and non-stationary
vortex motion on `twoVortexPair`. -/
theorem exists_nontrivial_isSubproblemMinimizer_twoVortexPair
    (P_j : Set ℝ) (t_start t₀ h : ℝ) (kStart kEnd : ℕ)
    {γ R : ℝ} (hγ : γ ≠ 0) (hR : 0 < R) :
    ∃ (Γ : Fin 2 → ℝ) (z_v : ℝ → Fin 2 → ℂ) (z_tilde : ℝ → Fin 1 → ℂ),
      IsSubproblemMinimizer P_j t_start t₀ h kStart kEnd 2 1
        (fun _ ↦ 0) (fun _ _ ↦ 0) Γ z_v z_tilde ∧
      subproblemObjective t₀ h kStart kEnd 1 (fun _ _ ↦ 0) z_tilde = 0 ∧
      (∀ v : Fin 2, Γ v ≠ 0) ∧
      ∃ t : ℝ, z_v t ≠ z_v 0 := by
  refine ⟨fun _ ↦ γ, twoVortexPair γ R, fun _ _ ↦ 0,
    isSubproblemMinimizer_twoVortexPair P_j t_start t₀ h γ hR kStart kEnd,
    subproblemObjective_eq_zero_of_exact (fun _ _ _ _ ↦ rfl),
    fun _ ↦ hγ, twoVortexPair_ne_of_ne_zero hγ hR⟩

end SubproblemDecomposition

end Papers.arxiv_2305_02737

end
