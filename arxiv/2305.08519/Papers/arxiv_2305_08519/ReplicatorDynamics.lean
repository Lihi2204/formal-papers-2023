module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Beretta, A. Torcinovich, M. Pelillo, "On
   generalized KKT points for the Motzkin-Straus program", arXiv:2305.08519 (v2),
   https://arxiv.org/abs/2305.08519, DOI: https://doi.org/10.1007/s10898-024-01457-2. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2305_08519.MotzkinStraus

import PaperLib.Analysis.AnalyticOMinimality.SemialgebraicLojasiewicz.GradientInequality
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.Morse.Convergence
import TauCeti.Analysis.Calculus.Morse.GradientFlow
import TauCeti.Analysis.Calculus.Morse.Lojasiewicz
import TauCeti.Dynamics.Flow.OfLipschitz
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Basic

/-!
# Continuous-Time Replicator Dynamics for Parametric Motzkin–Straus Programs

Formalizes Section 9 of `arXiv:2305.08519v2` (*On Generalized KKT Points for the Motzkin-Straus
Program* by Beretta, Torcinovich, and Pelillo) under standard Lean axioms:

1. **Replicator trajectories and stationarity (`Papers.arxiv_2305_08519`)**:
   `IsReplicatorTrajectory`, `IsReplicatorStationary`, `IsStationaryTrajectory`, and constant-curve
   characterizations (`isReplicatorTrajectory_const_iff`, `isReplicatorStationary_iff`).
2. **Stationarity and perturbation rigidity**:
   `isReplicatorStationary_msMatrix_iff` identifying stationary points of `msMatrix G c` with
   `gkktSet G c`, and the non-null parameter perturbation corollary
   `not_isReplicatorStationary_of_ne_of_not_isCharVec`.
3. **Support invariance, ODE uniqueness, and Lyapunov monotonicity**:
   `suppFinset_eq_of_isReplicatorTrajectory`,
   `isStationaryTrajectory_of_replicatorField_eq_zero_Ici`,
   `isStationaryTrajectory_of_replicatorField_eq_zero_univ`,
   `hasDerivAt_msObj_of_isReplicatorTrajectory`, `strictMonoOn_msObj_of_isReplicatorTrajectory`, and
   `strictMono_msObj_of_isReplicatorTrajectory`.
4. **Convergence and KKT optimality, existence, and witness**:
   `replicator_solver_spec` and `replicator_solver_spec_univ` proved via the sphere lift and the
   semialgebraic Łojasiewicz gradient inequality, global trajectory existence
   `exists_replicatorTrajectory_of_mem_stdSimplexVec`, and the concrete interior witness
   `replicator_solver_witness`.

## Main declarations

* `Papers.arxiv_2305_08519.IsReplicatorTrajectory`,
  `Papers.arxiv_2305_08519.IsReplicatorStationary`,
  `Papers.arxiv_2305_08519.IsStationaryTrajectory`.
* `Papers.arxiv_2305_08519.isReplicatorStationary_msMatrix_iff`,
  `Papers.arxiv_2305_08519.not_isReplicatorStationary_of_ne_of_not_isCharVec`.
* `Papers.arxiv_2305_08519.suppFinset_eq_of_isReplicatorTrajectory`,
  `Papers.arxiv_2305_08519.isStationaryTrajectory_of_replicatorField_eq_zero_Ici`,
  `Papers.arxiv_2305_08519.isStationaryTrajectory_of_replicatorField_eq_zero_univ`.
* `Papers.arxiv_2305_08519.hasDerivAt_msObj_of_isReplicatorTrajectory`,
  `Papers.arxiv_2305_08519.strictMonoOn_msObj_of_isReplicatorTrajectory`,
  `Papers.arxiv_2305_08519.strictMono_msObj_of_isReplicatorTrajectory`.
* `Papers.arxiv_2305_08519.replicator_solver_spec`,
  `Papers.arxiv_2305_08519.replicator_solver_spec_univ`,
  `Papers.arxiv_2305_08519.exists_replicatorTrajectory_of_mem_stdSimplexVec`,
  `Papers.arxiv_2305_08519.replicator_solver_witness`.

## Source correspondence

Corresponds to `0_main.tex` (`\label{sec:rd}`, lines 998–1032):
* `\label{eq:rd_cont}`: `IsReplicatorTrajectory`, `IsReplicatorStationary`,
  `IsStationaryTrajectory`.
* `\label{thm:replicator}`: `isReplicatorStationary_msMatrix_iff`,
  `not_isReplicatorStationary_of_ne_of_not_isCharVec`.
* `\label{thm:solver}`: `hasDerivAt_msObj_of_isReplicatorTrajectory`,
  `strictMonoOn_msObj_of_isReplicatorTrajectory`, `strictMono_msObj_of_isReplicatorTrajectory`,
  `replicator_solver_spec`, `replicator_solver_spec_univ`,
  `exists_replicatorTrajectory_of_mem_stdSimplexVec`, `replicator_solver_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_08519

open SimpleGraph Function Filter Set Topology MeasureTheory
open scoped Finset Matrix Gradient RealInnerProductSpace Interval NNReal

/-! ### 1. Replicator Trajectories and Stationary Points -/

section ReplicatorDefs

/-- A trajectory `x : ℝ → V → ℝ` solves the continuous-time replicator ODE `\label{eq:rd_cont}`
with payoff matrix `M` on `s : Set ℝ` if `x t ∈ stdSimplexVec V` and
`HasDerivAt (fun τ ↦ x τ i) (replicatorField M (x t) i) t` for all `t ∈ s` and `i : V`. -/
@[expose] def IsReplicatorTrajectory {V : Type*} [Fintype V] (M : Matrix V V ℝ)
    (x : ℝ → V → ℝ) (s : Set ℝ) : Prop :=
  (∀ t ∈ s, x t ∈ stdSimplexVec V) ∧
    ∀ t ∈ s, ∀ i : V, HasDerivAt (fun τ ↦ x τ i) (replicatorField M (x t) i) t

theorem isReplicatorTrajectory_def {V : Type*} [Fintype V] (M : Matrix V V ℝ)
    (x : ℝ → V → ℝ) (s : Set ℝ) :
    IsReplicatorTrajectory M x s =
      ((∀ t ∈ s, x t ∈ stdSimplexVec V) ∧
        ∀ t ∈ s, ∀ i : V, HasDerivAt (fun τ ↦ x τ i) (replicatorField M (x t) i) t) :=
  rfl

@[simp, grind =]
theorem isReplicatorTrajectory_iff {V : Type*} [Fintype V] {M : Matrix V V ℝ}
    {x : ℝ → V → ℝ} {s : Set ℝ} :
    IsReplicatorTrajectory M x s ↔
      (∀ t ∈ s, x t ∈ stdSimplexVec V) ∧
        ∀ t ∈ s, ∀ i : V, HasDerivAt (fun τ ↦ x τ i) (replicatorField M (x t) i) t :=
  Iff.rfl

/-- A point `z : V → ℝ` is stationary for the replicator dynamics with payoff matrix `M` if
`z ∈ stdSimplexVec V` and the constant curve `fun _ ↦ z` is a global replicator trajectory. -/
@[expose] def IsReplicatorStationary {V : Type*} [Fintype V] (M : Matrix V V ℝ)
    (z : V → ℝ) : Prop :=
  z ∈ stdSimplexVec V ∧ IsReplicatorTrajectory M (fun _ ↦ z) Set.univ

theorem isReplicatorStationary_def {V : Type*} [Fintype V] (M : Matrix V V ℝ) (z : V → ℝ) :
    IsReplicatorStationary M z =
      (z ∈ stdSimplexVec V ∧ IsReplicatorTrajectory M (fun _ ↦ z) Set.univ) :=
  rfl

/-- A trajectory `x : ℝ → V → ℝ` is stationary on `s : Set ℝ` if it takes a constant value on
`s`. -/
@[expose] def IsStationaryTrajectory {V : Type*} (x : ℝ → V → ℝ) (s : Set ℝ) : Prop :=
  ∃ z : V → ℝ, ∀ t ∈ s, x t = z

theorem isStationaryTrajectory_def {V : Type*} (x : ℝ → V → ℝ) (s : Set ℝ) :
    IsStationaryTrajectory x s = ∃ z : V → ℝ, ∀ t ∈ s, x t = z :=
  rfl

@[simp, grind =]
theorem isStationaryTrajectory_iff {V : Type*} {x : ℝ → V → ℝ} {s : Set ℝ} :
    IsStationaryTrajectory x s ↔ ∃ z : V → ℝ, ∀ t ∈ s, x t = z :=
  Iff.rfl

theorem isStationaryTrajectory_const {V : Type*} (z : V → ℝ) (s : Set ℝ) :
    IsStationaryTrajectory (fun _ ↦ z) s :=
  ⟨z, fun _ _ ↦ rfl⟩

theorem IsStationaryTrajectory.mono {V : Type*} {x : ℝ → V → ℝ} {s₁ s₂ : Set ℝ}
    (hsub : s₁ ⊆ s₂) (hx : IsStationaryTrajectory x s₂) :
    IsStationaryTrajectory x s₁ :=
  let ⟨z, hz⟩ := hx
  ⟨z, fun t ht ↦ hz t (hsub ht)⟩

theorem IsReplicatorTrajectory.mem_stdSimplexVec {V : Type*} [Fintype V] {M : Matrix V V ℝ}
    {x : ℝ → V → ℝ} {s : Set ℝ} (hx : IsReplicatorTrajectory M x s) {t : ℝ} (ht : t ∈ s) :
    x t ∈ stdSimplexVec V :=
  hx.1 t ht

theorem IsReplicatorTrajectory.hasDerivAt {V : Type*} [Fintype V] {M : Matrix V V ℝ}
    {x : ℝ → V → ℝ} {s : Set ℝ} (hx : IsReplicatorTrajectory M x s) {t : ℝ} (ht : t ∈ s)
    (i : V) :
    HasDerivAt (fun τ ↦ x τ i) (replicatorField M (x t) i) t :=
  hx.2 t ht i

theorem IsReplicatorTrajectory.hasDerivAt_vec {V : Type*} [Fintype V] {M : Matrix V V ℝ}
    {x : ℝ → V → ℝ} {s : Set ℝ} (hx : IsReplicatorTrajectory M x s) {t : ℝ} (ht : t ∈ s) :
    HasDerivAt x (replicatorField M (x t)) t :=
  hasDerivAt_pi.mpr (hx.2 t ht)

theorem IsReplicatorTrajectory.continuousOn {V : Type*} [Fintype V] {M : Matrix V V ℝ}
    {x : ℝ → V → ℝ} {s : Set ℝ} (hx : IsReplicatorTrajectory M x s) :
    ContinuousOn x s :=
  fun _ ht ↦ (hx.hasDerivAt_vec ht).continuousAt.continuousWithinAt

theorem IsReplicatorTrajectory.mono {V : Type*} [Fintype V] {M : Matrix V V ℝ}
    {x : ℝ → V → ℝ} {s₁ s₂ : Set ℝ} (hsub : s₁ ⊆ s₂)
    (hx : IsReplicatorTrajectory M x s₂) :
    IsReplicatorTrajectory M x s₁ :=
  ⟨fun t ht ↦ hx.1 t (hsub ht), fun t ht ↦ hx.2 t (hsub ht)⟩

theorem isReplicatorTrajectory_const_iff {V : Type*} [Fintype V] {M : Matrix V V ℝ}
    {z : V → ℝ} {s : Set ℝ} (hs : s.Nonempty) :
    IsReplicatorTrajectory M (fun _ ↦ z) s ↔
      z ∈ stdSimplexVec V ∧ replicatorField M z = 0 := by
  constructor
  · intro h
    obtain ⟨t₀, ht₀⟩ := hs
    refine ⟨h.1 t₀ ht₀, funext fun i ↦ ?_⟩
    exact (h.2 t₀ ht₀ i).unique (hasDerivAt_const t₀ (z i))
  · rintro ⟨hz, h0⟩
    refine ⟨fun _ _ ↦ hz, fun t _ i ↦ ?_⟩
    rw [h0, Pi.zero_apply]
    exact hasDerivAt_const t (z i)

theorem isReplicatorTrajectory_const_univ_iff {V : Type*} [Fintype V] {M : Matrix V V ℝ}
    {z : V → ℝ} :
    IsReplicatorTrajectory M (fun _ ↦ z) Set.univ ↔
      z ∈ stdSimplexVec V ∧ replicatorField M z = 0 :=
  isReplicatorTrajectory_const_iff Set.univ_nonempty

@[simp, grind =]
theorem isReplicatorStationary_iff {V : Type*} [Fintype V] {M : Matrix V V ℝ} {z : V → ℝ} :
    IsReplicatorStationary M z ↔ z ∈ stdSimplexVec V ∧ replicatorField M z = 0 := by
  rw [isReplicatorStationary_def, isReplicatorTrajectory_const_univ_iff]
  exact and_self_left

end ReplicatorDefs

/-! ### 2. Stationarity Characterization and Perturbation Rigidity -/

section Stationarity

/-- **Theorem 6**: `x : V → ℝ` is stationary for the continuous-time
replicator dynamics with payoff matrix `msMatrix G c` if and only if `x ∈ gkktSet G c`. -/
theorem isReplicatorStationary_msMatrix_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {c : ℝ} {x : V → ℝ} :
    IsReplicatorStationary (msMatrix G c) x ↔ x ∈ gkktSet G c := by
  rw [isReplicatorStationary_iff]
  constructor
  · rintro ⟨hx, h0⟩
    exact (replicatorField_msMatrix_eq_zero_iff G hx).mp h0
  · intro hx
    have hstd := mem_stdSimplexVec_of_mem_gkktSet G hx
    exact ⟨hstd, (replicatorField_msMatrix_eq_zero_iff G hstd).mpr hx⟩

/-- **Perturbation non-stationarity** (`0_main.tex:1014-1015`): if `x` is not a characteristic
vector and is stationary for `msMatrix G c₁`, then `x` is not stationary for `msMatrix G c₂` for
any `c₂ ≠ c₁`. -/
theorem not_isReplicatorStationary_of_ne_of_not_isCharVec {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {c₁ c₂ : ℝ} (hc : c₁ ≠ c₂) {x : V → ℝ}
    (hnchar : ¬ IsCharVec x) (hx : IsReplicatorStationary (msMatrix G c₁) x) :
    ¬ IsReplicatorStationary (msMatrix G c₂) x := by
  rw [isReplicatorStationary_msMatrix_iff] at hx ⊢
  exact fun hx₂ ↦ hc (eq_of_mem_gkktSet_of_not_isCharVec G hnchar hx hx₂)

end Stationarity

/-! ### 3. Support Invariance and ODE Uniqueness on `stdSimplexVec V` -/

section SupportAndUniqueness

/-- **Support invariance**: along any forward replicator trajectory `x` on `Set.Ici 0`, the support
`suppFinset (x t)` is constant and equals `suppFinset (x 0)`. -/
theorem suppFinset_eq_of_isReplicatorTrajectory {V : Type*} [Fintype V]
    {M : Matrix V V ℝ} {x : ℝ → V → ℝ}
    (hx : IsReplicatorTrajectory M x (Set.Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    suppFinset (x t) = suppFinset (x 0) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rfl
  ext i
  rw [mem_suppFinset_iff, mem_suppFinset_iff]
  let a : ℝ → ℝ := fun s ↦ (M *ᵥ x s) i - quadFormObj M (x s)
  have hx_cont : ContinuousOn x (Set.Ici 0) := hx.continuousOn
  have ha_cont : ContinuousOn a (Set.Ici 0) := by
    have hmul : ContinuousOn (fun s ↦ (M *ᵥ x s) i) (Set.Ici 0) := by
      simp only [Matrix.mulVec, dotProduct]
      fun_prop
    exact hmul.sub ((continuous_quadFormObj M).comp_continuousOn hx_cont)
  have ha_int : IntervalIntegrable a volume 0 t :=
    (ha_cont.mono (by rw [Set.uIcc_of_le ht]; exact Set.Icc_subset_Ici_self)).intervalIntegrable
  let A : ℝ → ℝ := fun τ ↦ ∫ s in (0 : ℝ)..τ, a s
  have hA_cont : ContinuousOn A (Set.Icc 0 t) := by
    have h0mem : (0 : ℝ) ∈ [[0, t]] := Set.left_mem_uIcc
    simpa [Set.uIcc_of_le ht] using intervalIntegral.continuousOn_primitive_interval' ha_int h0mem
  let g : ℝ → ℝ := fun τ ↦ x τ i * Real.exp (- A τ)
  have hg_cont : ContinuousOn g (Set.Icc 0 t) :=
    ((continuous_apply i).comp_continuousOn
      (hx_cont.mono Set.Icc_subset_Ici_self)).mul
      (Real.continuous_exp.comp_continuousOn hA_cont.neg)
  have hg_deriv : ∀ τ ∈ Set.Ioo 0 t, HasDerivAt g 0 τ := by
    intro τ hτ
    have hτ_uIcc : τ ∈ [[0, t]] := Set.uIcc_of_le ht ▸ Set.Ioo_subset_Icc_self hτ
    have ha_int_τ : IntervalIntegrable a volume 0 τ :=
      ha_int.mono_set (Set.uIcc_subset_uIcc_left hτ_uIcc)
    have ha_at : ContinuousAt a τ :=
      ha_cont.continuousAt (mem_nhds_iff.mpr ⟨Set.Ioi 0, Set.Ioi_subset_Ici_self, isOpen_Ioi, hτ.1⟩)
    have hmeas : StronglyMeasurableAtFilter a (𝓝 τ) volume :=
      (ha_cont.mono Set.Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi τ hτ.1
    have hA_deriv : HasDerivAt A (a τ) τ :=
      intervalIntegral.integral_hasDerivAt_right ha_int_τ hmeas ha_at
    have hx_deriv : HasDerivAt (fun r ↦ x r i) (x τ i * a τ) τ := by
      simpa [replicatorField_apply, a] using hx.2 τ hτ.1.le i
    have hexp_deriv : HasDerivAt (fun r ↦ Real.exp (- A r)) (Real.exp (- A τ) * (- a τ)) τ :=
      hA_deriv.neg.exp
    convert hx_deriv.mul hexp_deriv using 1
    ring
  obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope g (fun _ ↦ (0 : ℝ)) ht_pos hg_cont hg_deriv
  have hgt_eq : g t = g 0 := by
    have hnum : (g t - g 0) / (t - 0) = 0 := hc.symm
    have hsub0 : g t - g 0 = 0 :=
      (div_eq_zero_iff.mp hnum).resolve_right (sub_ne_zero.mpr ht_pos.ne')
    linarith
  have hg0 : g 0 = x 0 i := by simp [g, A]
  have hgt : g t = x t i * Real.exp (- A t) := rfl
  rw [hgt, hg0] at hgt_eq
  constructor
  · intro hxt h0
    rw [h0] at hgt_eq
    exact hxt ((mul_eq_zero.mp hgt_eq).resolve_right (Real.exp_ne_zero _))
  · intro hx0 hxt
    rw [hxt, zero_mul] at hgt_eq
    exact hx0 hgt_eq.symm

private lemma lipschitzOnWith_replicatorField_stdSimplexVec {V : Type*} [Fintype V]
    (M : Matrix V V ℝ) :
    ∃ K : ℝ≥0, LipschitzOnWith K (replicatorField M) (stdSimplexVec V) := by
  let S_M : ℝ := ∑ i : V, ∑ j : V, |M i j|
  have hS_M : 0 ≤ S_M := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  let K0 : ℝ := 5 * S_M
  have hK0 : 0 ≤ K0 := by positivity
  refine ⟨Real.toNNReal K0, ?_⟩
  rw [lipschitzOnWith_iff_dist_le_mul, Real.coe_toNNReal K0 hK0]
  intro x hx y hy
  rw [dist_pi_le_iff (mul_nonneg hK0 dist_nonneg)]
  intro i
  have hx_nonneg : ∀ j, 0 ≤ x j := nonneg_of_mem_stdSimplexVec hx
  have hx_le_one : ∀ j, x j ≤ 1 := le_one_of_mem_stdSimplexVec hx
  have hy_nonneg : ∀ j, 0 ≤ y j := nonneg_of_mem_stdSimplexVec hy
  have hy_le_one : ∀ j, y j ≤ 1 := le_one_of_mem_stdSimplexVec hy
  have hrow : ∑ j : V, |M i j| ≤ S_M :=
    Finset.single_le_sum (fun j _ ↦ Finset.sum_nonneg fun k _ ↦ abs_nonneg (M j k))
      (Finset.mem_univ i)
  have hmul_diff : |(M *ᵥ x) i - (M *ᵥ y) i| ≤ S_M * dist x y := by
    calc |(M *ᵥ x) i - (M *ᵥ y) i|
        = |∑ j : V, M i j * (x j - y j)| := by
          simp only [Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib, mul_sub]
      _ ≤ ∑ j : V, |M i j * (x j - y j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : V, |M i j| * dist x y := Finset.sum_le_sum fun j _ ↦ by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (dist_le_pi_dist x y j) (abs_nonneg _)
      _ = (∑ j : V, |M i j|) * dist x y := (Finset.sum_mul _ _ _).symm
      _ ≤ S_M * dist x y := mul_le_mul_of_nonneg_right hrow dist_nonneg
  have hquad_diff : |quadFormObj M x - quadFormObj M y| ≤ 2 * S_M * dist x y := by
    have hsum : quadFormObj M x - quadFormObj M y =
        ∑ r : V, ∑ s : V, M r s * ((x r - y r) * x s + y r * (x s - y s)) := by
      simp only [quadFormObj_apply, dotProduct, Matrix.mulVec, Finset.mul_sum]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      ring
    calc |quadFormObj M x - quadFormObj M y|
        ≤ ∑ r : V, ∑ s : V, |M r s * ((x r - y r) * x s + y r * (x s - y s))| := by
          rw [hsum]
          exact (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun r _ ↦ Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ r : V, ∑ s : V, |M r s| * (2 * dist x y) := by
          refine Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun s _ ↦ ?_
          rw [abs_mul]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          have hxr : |x r - y r| ≤ dist x y := dist_le_pi_dist x y r
          have hxs : |x s - y s| ≤ dist x y := dist_le_pi_dist x y s
          have h1 : |(x r - y r) * x s| ≤ dist x y := by
            rw [abs_mul, abs_of_nonneg (hx_nonneg s)]
            exact (mul_le_of_le_one_right (abs_nonneg _) (hx_le_one s)).trans hxr
          have h2 : |y r * (x s - y s)| ≤ dist x y := by
            rw [abs_mul, abs_of_nonneg (hy_nonneg r)]
            exact (mul_le_of_le_one_left (abs_nonneg _) (hy_le_one r)).trans hxs
          linarith [abs_add_le ((x r - y r) * x s) (y r * (x s - y s))]
      _ = 2 * S_M * dist x y := by
          simp only [← Finset.sum_mul, S_M]; ring
  have hmul_bd : |(M *ᵥ x) i| ≤ S_M := by
    calc |(M *ᵥ x) i| = |∑ j : V, M i j * x j| := rfl
      _ ≤ ∑ j : V, |M i j * x j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : V, |M i j| := Finset.sum_le_sum fun j _ ↦ by
          rw [abs_mul, abs_of_nonneg (hx_nonneg j)]
          exact mul_le_of_le_one_right (abs_nonneg _) (hx_le_one j)
      _ ≤ S_M := hrow
  have hquad_bd : |quadFormObj M x| ≤ S_M := by
    calc |quadFormObj M x| = |∑ r : V, ∑ s : V, M r s * (x r * x s)| := by
          simp [quadFormObj_apply, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_left_comm]
      _ ≤ ∑ r : V, ∑ s : V, |M r s * (x r * x s)| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ r : V, ∑ s : V, |M r s| := Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun s _ ↦ by
          rw [abs_mul, abs_of_nonneg (mul_nonneg (hx_nonneg r) (hx_nonneg s))]
          exact mul_le_of_le_one_right (abs_nonneg _)
            ((mul_le_of_le_one_right (hx_nonneg r) (hx_le_one s)).trans (hx_le_one r))
      _ = S_M := rfl
  have hA_bd : |(M *ᵥ x) i - quadFormObj M x| ≤ 2 * S_M := by
    linarith [abs_sub ((M *ᵥ x) i) (quadFormObj M x)]
  have hAB_diff :
      |((M *ᵥ x) i - quadFormObj M x) - ((M *ᵥ y) i - quadFormObj M y)| ≤ 3 * S_M * dist x y := by
    have hsplit : ((M *ᵥ x) i - quadFormObj M x) - ((M *ᵥ y) i - quadFormObj M y) =
        ((M *ᵥ x) i - (M *ᵥ y) i) - (quadFormObj M x - quadFormObj M y) := by ring
    rw [hsplit]
    linarith [abs_sub ((M *ᵥ x) i - (M *ᵥ y) i) (quadFormObj M x - quadFormObj M y)]
  rw [Real.dist_eq, replicatorField_apply, replicatorField_apply]
  have hrep : x i * ((M *ᵥ x) i - quadFormObj M x) - y i * ((M *ᵥ y) i - quadFormObj M y) =
      (x i - y i) * ((M *ᵥ x) i - quadFormObj M x) +
        y i * (((M *ᵥ x) i - quadFormObj M x) - ((M *ᵥ y) i - quadFormObj M y)) := by ring
  rw [hrep]
  have h1 : |(x i - y i) * ((M *ᵥ x) i - quadFormObj M x)| ≤ 2 * S_M * dist x y := by
    rw [abs_mul]
    calc |x i - y i| * |(M *ᵥ x) i - quadFormObj M x|
        ≤ dist x y * (2 * S_M) :=
          mul_le_mul (dist_le_pi_dist x y i) hA_bd (abs_nonneg _) dist_nonneg
      _ = 2 * S_M * dist x y := by ring
  have h2 : |y i * (((M *ᵥ x) i - quadFormObj M x) - ((M *ᵥ y) i - quadFormObj M y))| ≤
      3 * S_M * dist x y := by
    rw [abs_mul, abs_of_nonneg (hy_nonneg i)]
    calc y i * |((M *ᵥ x) i - quadFormObj M x) - ((M *ᵥ y) i - quadFormObj M y)|
        ≤ 1 * (3 * S_M * dist x y) :=
          mul_le_mul (hy_le_one i) hAB_diff (abs_nonneg _) zero_le_one
      _ = 3 * S_M * dist x y := one_mul _
  calc |((x i - y i) * ((M *ᵥ x) i - quadFormObj M x)) +
          y i * (((M *ᵥ x) i - quadFormObj M x) - ((M *ᵥ y) i - quadFormObj M y))|
      ≤ |(x i - y i) * ((M *ᵥ x) i - quadFormObj M x)| +
          |y i * (((M *ᵥ x) i - quadFormObj M x) - ((M *ᵥ y) i - quadFormObj M y))| :=
        abs_add_le _ _
    _ ≤ 2 * S_M * dist x y + 3 * S_M * dist x y := add_le_add h1 h2
    _ = K0 * dist x y := by simp only [K0]; ring

private lemma eq_of_replicatorTrajectory_of_zero_forward {V : Type*} [Fintype V]
    {M : Matrix V V ℝ} {x : ℝ → V → ℝ} {s : Set ℝ}
    (hx : IsReplicatorTrajectory M x s) {t₀ t : ℝ} (ht₀t : t₀ ≤ t) (hsub : Set.Icc t₀ t ⊆ s)
    (h0 : replicatorField M (x t₀) = 0) :
    x t = x t₀ := by
  obtain ⟨K, hK⟩ := lipschitzOnWith_replicatorField_stdSimplexVec M
  have hdist := dist_le_of_trajectories_ODE_of_mem
    (v := fun _ ↦ replicatorField M) (s := fun _ ↦ stdSimplexVec V) (K := K) (δ := 0)
    (fun _ _ ↦ hK)
    (hx.continuousOn.mono hsub)
    (fun τ hτ ↦ (hx.hasDerivAt_vec (hsub (Set.Ico_subset_Icc_self hτ))).hasDerivWithinAt)
    (fun τ hτ ↦ hx.1 τ (hsub (Set.Ico_subset_Icc_self hτ)))
    continuousOn_const
    (fun τ _ ↦ by simpa [h0] using hasDerivWithinAt_const τ (Set.Ici τ) (x t₀))
    (fun _ _ ↦ hx.1 t₀ (hsub (Set.left_mem_Icc.mpr ht₀t)))
    (by simp)
    t (Set.right_mem_Icc.mpr ht₀t)
  rw [zero_mul, dist_le_zero] at hdist
  exact hdist

private lemma eq_of_replicatorTrajectory_of_zero_backward {V : Type*} [Fintype V]
    {M : Matrix V V ℝ} {x : ℝ → V → ℝ} {s : Set ℝ}
    (hx : IsReplicatorTrajectory M x s) {t t₀ : ℝ} (htt₀ : t ≤ t₀) (hsub : Set.Icc t t₀ ⊆ s)
    (h0 : replicatorField M (x t₀) = 0) :
    x t = x t₀ := by
  obtain ⟨K, hK⟩ := lipschitzOnWith_replicatorField_stdSimplexVec M
  have hKneg : LipschitzOnWith K (fun z ↦ -replicatorField M z) (stdSimplexVec V) := by
    intro a ha b hb
    simpa [edist_neg_neg] using hK ha hb
  let f : ℝ → V → ℝ := fun τ ↦ x (t₀ - τ)
  have hf_sub : ∀ τ ∈ Set.Icc 0 (t₀ - t), t₀ - τ ∈ s := fun τ hτ ↦
    hsub ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
  have hf_cont : ContinuousOn f (Set.Icc 0 (t₀ - t)) :=
    (hx.continuousOn.mono hsub).comp (continuous_const.sub continuous_id).continuousOn
      fun τ hτ ↦ ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
  have hf_deriv : ∀ τ ∈ Set.Ico 0 (t₀ - t),
      HasDerivWithinAt f (-replicatorField M (f τ)) (Set.Ici τ) τ := by
    intro τ hτ
    have hmem : t₀ - τ ∈ s := hf_sub τ (Set.Ico_subset_Icc_self hτ)
    have hrev : HasDerivAt (fun r : ℝ ↦ t₀ - r) (-1) τ := by
      simpa [sub_eq_add_neg] using (hasDerivAt_id τ).neg.const_add t₀
    have hcoord : ∀ i : V, HasDerivAt (fun r ↦ f r i) ((-replicatorField M (f τ)) i) τ :=
      fun i ↦ (((hx.2 (t₀ - τ) hmem i).comp τ hrev).congr_deriv (by simp [f])).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)
    exact (hasDerivAt_pi.mpr hcoord).hasDerivWithinAt
  have hdist := dist_le_of_trajectories_ODE_of_mem
    (v := fun _ z ↦ -replicatorField M z) (s := fun _ ↦ stdSimplexVec V) (K := K) (δ := 0)
    (fun _ _ ↦ hKneg)
    hf_cont
    hf_deriv
    (fun τ hτ ↦ hx.1 (t₀ - τ) (hf_sub τ (Set.Ico_subset_Icc_self hτ)))
    continuousOn_const
    (fun τ _ ↦ by simpa [h0] using hasDerivWithinAt_const τ (Set.Ici τ) (x t₀))
    (fun _ _ ↦ hx.1 t₀ (hsub (Set.right_mem_Icc.mpr htt₀)))
    (by simp [f])
    (t₀ - t) (Set.right_mem_Icc.mpr (sub_nonneg.mpr htt₀))
  rw [zero_mul, dist_le_zero] at hdist
  simpa [f] using hdist

/-- **Forward ODE uniqueness at stationary points**: if `x` is a replicator trajectory on
`Set.Ici 0` and `replicatorField M (x t₀) = 0` for some `t₀ ≥ 0`, then `x t = x t₀` for all
`t ≥ 0`. -/
theorem eq_of_isReplicatorTrajectory_of_replicatorField_eq_zero_Ici {V : Type*} [Fintype V]
    {M : Matrix V V ℝ} {x : ℝ → V → ℝ}
    (hx : IsReplicatorTrajectory M x (Set.Ici 0)) {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (h0 : replicatorField M (x t₀) = 0) {t : ℝ} (ht : 0 ≤ t) :
    x t = x t₀ := by
  rcases le_total t₀ t with hle | hle
  · exact eq_of_replicatorTrajectory_of_zero_forward hx hle
      (fun _ hτ ↦ ht₀.trans hτ.1) h0
  · exact eq_of_replicatorTrajectory_of_zero_backward hx hle
      (fun _ hτ ↦ ht.trans hτ.1) h0

/-- **Forward stationarity from a zero of the vector field**: if `x` is a replicator trajectory
on `Set.Ici 0` and `replicatorField M (x t₀) = 0` for some `t₀ ≥ 0`, then `x` is stationary on
`Set.Ici 0`. -/
theorem isStationaryTrajectory_of_replicatorField_eq_zero_Ici {V : Type*} [Fintype V]
    {M : Matrix V V ℝ} {x : ℝ → V → ℝ}
    (hx : IsReplicatorTrajectory M x (Set.Ici 0)) {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (h0 : replicatorField M (x t₀) = 0) :
    IsStationaryTrajectory x (Set.Ici 0) :=
  ⟨x t₀, fun _ ht ↦ eq_of_isReplicatorTrajectory_of_replicatorField_eq_zero_Ici hx ht₀ h0 ht⟩

/-- **Global ODE uniqueness at stationary points**: if `x` is a replicator trajectory on
`Set.univ` and `replicatorField M (x t₀) = 0` for some `t₀ : ℝ`, then `x t = x t₀` for all
`t : ℝ`. -/
theorem eq_of_isReplicatorTrajectory_of_replicatorField_eq_zero_univ {V : Type*} [Fintype V]
    {M : Matrix V V ℝ} {x : ℝ → V → ℝ}
    (hx : IsReplicatorTrajectory M x Set.univ) {t₀ : ℝ}
    (h0 : replicatorField M (x t₀) = 0) (t : ℝ) :
    x t = x t₀ := by
  rcases le_total t₀ t with hle | hle
  · exact eq_of_replicatorTrajectory_of_zero_forward hx hle (Set.subset_univ _) h0
  · exact eq_of_replicatorTrajectory_of_zero_backward hx hle (Set.subset_univ _) h0

/-- **Global stationarity from a zero of the vector field**: if `x` is a replicator trajectory on
`Set.univ` and `replicatorField M (x t₀) = 0` for some `t₀ : ℝ`, then `x` is stationary on
`Set.univ`. -/
theorem isStationaryTrajectory_of_replicatorField_eq_zero_univ {V : Type*} [Fintype V]
    {M : Matrix V V ℝ} {x : ℝ → V → ℝ}
    (hx : IsReplicatorTrajectory M x Set.univ) {t₀ : ℝ}
    (h0 : replicatorField M (x t₀) = 0) :
    IsStationaryTrajectory x Set.univ :=
  ⟨x t₀, fun t _ ↦ eq_of_isReplicatorTrajectory_of_replicatorField_eq_zero_univ hx h0 t⟩

end SupportAndUniqueness

/-! ### 4. Directional Derivative and Strict Lyapunov Monotonicity -/

section LyapunovMonotonicity

/-- **Payoff-variance derivative along replicator trajectories**: along a trajectory `x` of
`msMatrix G c`, the time derivative of `msObj G c (x t)` is
`2 * ∑ i, x t i * ((msMatrix G c *ᵥ x t) i - msObj G c (x t)) ^ 2`. -/
theorem hasDerivAt_msObj_of_isReplicatorTrajectory {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {c : ℝ} {x : ℝ → V → ℝ} {s : Set ℝ}
    (hx : IsReplicatorTrajectory (msMatrix G c) x s) {t : ℝ} (ht : t ∈ s) :
    HasDerivAt (fun τ ↦ msObj G c (x τ))
      (2 * ∑ i, x t i * ((msMatrix G c *ᵥ x t) i - msObj G c (x t)) ^ 2) t := by
  have hfun : msObj G c = quadFormObj (msMatrix G c) := funext (msObj_def G c)
  have hfd : HasFDerivAt (msObj G c) (fderiv ℝ (msObj G c) (x t)) (x t) := by
    have hq := hasFDerivAt_quadFormObj (isSymm_msMatrix G c) (x t)
    rw [hfun, hq.fderiv]
    exact hq
  have hcomp := hfd.comp_hasDerivAt t (hx.hasDerivAt_vec ht)
  simpa only [Function.comp_def, fderiv_msObj_replicatorField G (hx.1 t ht)] using hcomp

private lemma replicatorField_msMatrix_eq_zero_of_variance_le_zero {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {c : ℝ} {x : V → ℝ}
    (hx : x ∈ stdSimplexVec V)
    (hle : 2 * ∑ i, x i * ((msMatrix G c *ᵥ x) i - msObj G c x) ^ 2 ≤ 0) :
    replicatorField (msMatrix G c) x = 0 := by
  have hterm_nn : ∀ i : V, 0 ≤ x i * ((msMatrix G c *ᵥ x) i - msObj G c x) ^ 2 := fun i ↦
    mul_nonneg (nonneg_of_mem_stdSimplexVec hx i) (sq_nonneg _)
  have hsum_nn : 0 ≤ ∑ i, x i * ((msMatrix G c *ᵥ x) i - msObj G c x) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ hterm_nn i
  have hsum_eq : ∑ i, x i * ((msMatrix G c *ᵥ x) i - msObj G c x) ^ 2 = 0 := by linarith
  have hterm_eq : ∀ i : V, x i * ((msMatrix G c *ᵥ x) i - msObj G c x) ^ 2 = 0 :=
    fun i ↦ (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ hterm_nn j)).mp hsum_eq i
      (Finset.mem_univ i)
  ext i
  rw [replicatorField_apply, ← msObj_def G]
  rcases mul_eq_zero.mp (hterm_eq i) with hxi | hsq
  · simp [hxi]
  · simp [sq_eq_zero_iff.mp hsq]

/-- **Strict Lyapunov monotonicity on `[0, ∞)`** (`\label{thm:solver}`, part (a)): along any
non-stationary replicator trajectory for `msMatrix G c` on `Set.Ici 0`, `t ↦ msObj G c (x t)` is
strictly increasing on `Set.Ici 0`. -/
theorem strictMonoOn_msObj_of_isReplicatorTrajectory {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {c : ℝ} {x : ℝ → V → ℝ}
    (hx : IsReplicatorTrajectory (msMatrix G c) x (Set.Ici 0))
    (hnstat : ¬ IsStationaryTrajectory x (Set.Ici 0)) :
    StrictMonoOn (fun t ↦ msObj G c (x t)) (Set.Ici 0) := by
  apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici (0 : ℝ))
  · exact (continuous_msObj G c).comp_continuousOn hx.continuousOn
  · intro t ht
    exact (hasDerivAt_msObj_of_isReplicatorTrajectory G hx (interior_subset ht)).hasDerivWithinAt
  · intro t ht
    have ht0 : t ∈ Set.Ici (0 : ℝ) := interior_subset ht
    by_contra! hle
    have h0 := replicatorField_msMatrix_eq_zero_of_variance_le_zero G (hx.1 t ht0) hle
    exact hnstat (isStationaryTrajectory_of_replicatorField_eq_zero_Ici hx ht0 h0)

/-- **Global strict Lyapunov monotonicity**: along any non-stationary global replicator trajectory
for `msMatrix G c` on `Set.univ`, `t ↦ msObj G c (x t)` is strictly increasing on `ℝ`. -/
theorem strictMono_msObj_of_isReplicatorTrajectory {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {c : ℝ} {x : ℝ → V → ℝ}
    (hx : IsReplicatorTrajectory (msMatrix G c) x Set.univ)
    (hnstat : ¬ IsStationaryTrajectory x Set.univ) :
    StrictMono (fun t ↦ msObj G c (x t)) := by
  apply strictMono_of_hasDerivAt_pos
  · intro t
    exact hasDerivAt_msObj_of_isReplicatorTrajectory G hx (Set.mem_univ t)
  · intro t
    by_contra! hle
    have h0 := replicatorField_msMatrix_eq_zero_of_variance_le_zero G (hx.1 t (Set.mem_univ t)) hle
    exact hnstat (isStationaryTrajectory_of_replicatorField_eq_zero_univ hx h0)

end LyapunovMonotonicity

/-! ### 5. Convergence and KKT Optimality via Sphere Lift and Łojasiewicz Inequality -/

section SolverConvergence

section SpherePotential

private noncomputable def spherePotential {k : ℕ} (M_S : Matrix (Fin k) (Fin k) ℝ)
    (u : EuclideanSpace ℝ (Fin k)) : ℝ :=
  - (∑ r : Fin k, ∑ s : Fin k, M_S r s * u r ^ 2 * u s ^ 2) / (2 * (∑ r : Fin k, u r ^ 2) ^ 2)

private noncomputable def spherePotentialGrad {k : ℕ} (M_S : Matrix (Fin k) (Fin k) ℝ)
    (u : EuclideanSpace ℝ (Fin k)) : EuclideanSpace ℝ (Fin k) :=
  let D : ℝ := ∑ r : Fin k, u r ^ 2
  let N : ℝ := ∑ r : Fin k, ∑ s : Fin k, M_S r s * u r ^ 2 * u s ^ 2
  WithLp.toLp 2 fun j : Fin k ↦
    - (2 / D ^ 3) * u j * (D * (∑ s : Fin k, M_S j s * u s ^ 2) - N)

private lemma continuousOn_spherePotentialGrad {k : ℕ} (M_S : Matrix (Fin k) (Fin k) ℝ) :
    ContinuousOn (spherePotentialGrad M_S)
      {u : EuclideanSpace ℝ (Fin k) | 2 < ∑ r : Fin k, u r ^ 2} := by
  let U : Set (EuclideanSpace ℝ (Fin k)) := {u | 2 < ∑ r : Fin k, u r ^ 2}
  have hD_cont : Continuous fun u : EuclideanSpace ℝ (Fin k) ↦ ∑ r : Fin k, u r ^ 2 := by
    fun_prop
  have hN_cont : Continuous fun u : EuclideanSpace ℝ (Fin k) ↦
      ∑ r : Fin k, ∑ s : Fin k, M_S r s * u r ^ 2 * u s ^ 2 := by
    fun_prop
  have hcomp : ContinuousOn (fun u : EuclideanSpace ℝ (Fin k) ↦
      fun j : Fin k ↦ spherePotentialGrad M_S u j) U := by
    rw [continuousOn_pi]
    intro j
    refine ContinuousOn.congr (f := fun u : EuclideanSpace ℝ (Fin k) ↦
        - (2 / (∑ r : Fin k, u r ^ 2) ^ 3) * u j *
          ((∑ r : Fin k, u r ^ 2) * (∑ s : Fin k, M_S j s * u s ^ 2) -
            (∑ r : Fin k, ∑ s : Fin k, M_S r s * u r ^ 2 * u s ^ 2))) ?_ (fun _ _ ↦ rfl)
    refine (((continuousOn_const.div (hD_cont.continuousOn.pow 3) ?_).neg.mul
      (PiLp.continuous_apply 2 (fun _ : Fin k ↦ ℝ) j).continuousOn).mul
      ((hD_cont.continuousOn.mul (by fun_prop)).sub hN_cont.continuousOn))
    intro u hu
    have hD_pos : 0 < ∑ r : Fin k, u r ^ 2 := by
      linarith [show (2 : ℝ) < ∑ r : Fin k, u r ^ 2 from hu]
    exact (pow_pos hD_pos 3).ne'
  exact ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k ↦ ℝ)).symm.continuous.comp_continuousOn
    hcomp).congr (fun _ _ ↦ rfl)

private lemma hasGradientAt_spherePotential {k : ℕ} {M_S : Matrix (Fin k) (Fin k) ℝ}
    (hM_S : M_S.IsSymm) {u : EuclideanSpace ℝ (Fin k)}
    (hu : 2 < ∑ r : Fin k, u r ^ 2) :
    HasGradientAt (spherePotential M_S) (spherePotentialGrad M_S u) u := by
  let P : Fin k → EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ :=
    fun r ↦ PiLp.proj 2 (fun _ : Fin k ↦ ℝ) r
  have hP_sq : ∀ r : Fin k,
      HasFDerivAt (fun w : EuclideanSpace ℝ (Fin k) ↦ w r ^ 2) ((2 * u r) • P r) u := by
    intro r
    exact ((P r).hasFDerivAt.mul (P r).hasFDerivAt).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun w ↦ by simp [P, sq])
      |>.congr_fderiv (by ext h; simp [P]; ring)
  let D : EuclideanSpace ℝ (Fin k) → ℝ := fun w ↦ ∑ r : Fin k, w r ^ 2
  let D' : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ := ∑ r : Fin k, (2 * u r) • P r
  have hD : HasFDerivAt D D' u := HasFDerivAt.fun_sum fun r _ ↦ hP_sq r
  let N : EuclideanSpace ℝ (Fin k) → ℝ :=
    fun w ↦ ∑ r : Fin k, ∑ s : Fin k, M_S r s * w r ^ 2 * w s ^ 2
  let N' : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ :=
    ∑ r : Fin k, ∑ s : Fin k,
      M_S r s • (u r ^ 2 • ((2 * u s) • P s) + u s ^ 2 • ((2 * u r) • P r))
  have hN : HasFDerivAt N N' u := by
    have hterm : ∀ r s : Fin k, HasFDerivAt
        (fun w : EuclideanSpace ℝ (Fin k) ↦ M_S r s * w r ^ 2 * w s ^ 2)
        (M_S r s • (u r ^ 2 • ((2 * u s) • P s) + u s ^ 2 • ((2 * u r) • P r))) u := by
      intro r s
      exact (((hP_sq r).mul (hP_sq s)).const_mul (M_S r s)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun w ↦ by simp [mul_assoc])
    exact HasFDerivAt.fun_sum fun r _ ↦ HasFDerivAt.fun_sum fun s _ ↦ hterm r s
  have hD_pos : 0 < D u := by linarith
  let Q : EuclideanSpace ℝ (Fin k) → ℝ := fun w ↦ 2 * D w ^ 2
  let Q' : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ := (4 * D u) • D'
  have hQ : HasFDerivAt Q Q' u := by
    have hsq := hD.mul hD
    have h2 : HasFDerivAt (fun w ↦ 2 * (D w * D w)) ((2 : ℝ) • (D u • D' + D u • D')) u :=
      hsq.const_mul 2
    refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ by simp [Q, sq])
      |>.congr_fderiv ?_
    ext h; simp [Q']; ring
  have hQ_ne : Q u ≠ 0 := by positivity
  have hQinv : HasFDerivAt (fun w ↦ (Q w)⁻¹) ((-(Q u ^ 2)⁻¹) • Q') u :=
    (hasDerivAt_inv hQ_ne).comp_hasFDerivAt u hQ
  have hdiv : HasFDerivAt (fun w ↦ - N w / Q w)
      ((-N u) • ((-(Q u ^ 2)⁻¹) • Q') + (Q u)⁻¹ • (-N')) u :=
    (hN.neg.mul hQinv).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun w ↦ (div_eq_mul_inv _ _).symm)
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (hdiv.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ by
    simp [spherePotential, N, Q, D, neg_div])).congr_fderiv ?_
  ext h
  have hN'_eval : N' h = 4 * ∑ j : Fin k, (u j * ∑ s : Fin k, M_S j s * u s ^ 2) * h j := by
    have hsymm : ∀ r s : Fin k, M_S s r = M_S r s := fun r s ↦ congrFun (congrFun hM_S r) s
    simp only [N', sum_apply, smul_apply, add_apply, P, PiLp.proj_apply, smul_eq_mul]
    calc ∑ r : Fin k, ∑ s : Fin k,
          M_S r s * (u r ^ 2 * (2 * u s * h s) + u s ^ 2 * (2 * u r * h r))
        = (∑ r : Fin k, ∑ s : Fin k, M_S r s * (u r ^ 2 * (2 * u s * h s))) +
            (∑ r : Fin k, ∑ s : Fin k, M_S r s * (u s ^ 2 * (2 * u r * h r))) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun r _ ↦ by simp only [mul_add, Finset.sum_add_distrib]
      _ = (∑ s : Fin k, (2 * u s * ∑ r : Fin k, M_S s r * u r ^ 2) * h s) +
            (∑ r : Fin k, (2 * u r * ∑ s : Fin k, M_S r s * u s ^ 2) * h r) := by
          congr 1
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            simp only [hsymm, Finset.mul_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun r _ ↦ by ring
          · refine Finset.sum_congr rfl fun r _ ↦ ?_
            simp only [Finset.mul_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun s _ ↦ by ring
      _ = 4 * ∑ j : Fin k, (u j * ∑ s : Fin k, M_S j s * u s ^ 2) * h j := by
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hD'_eval : D' h = 2 * ∑ j : Fin k, u j * h j := by
    simp only [D', sum_apply, smul_apply, P, PiLp.proj_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply]
  simp only [add_apply, neg_apply, smul_apply, smul_eq_mul, RCLike.inner_apply, conj_trivial,
    spherePotentialGrad]
  rw [hN'_eval]
  have hQ'_eval : Q' h = 8 * D u * ∑ j : Fin k, u j * h j := by
    simp only [Q', smul_apply, smul_eq_mul, hD'_eval]; ring
  rw [hQ'_eval]
  have hsum_combine :
      (-N u) * (-((Q u ^ 2)⁻¹) * (8 * D u * ∑ j : Fin k, u j * h j)) +
          (Q u)⁻¹ * (-(4 * ∑ j : Fin k, (u j * ∑ s : Fin k, M_S j s * u s ^ 2) * h j)) =
        ∑ j : Fin k, h j * (- (2 / D u ^ 3) * u j *
          (D u * (∑ s : Fin k, M_S j s * u s ^ 2) - N u)) := by
    have hD_ne : D u ≠ 0 := hD_pos.ne'
    have hQ_eq : Q u = 2 * D u ^ 2 := rfl
    rw [hQ_eq]
    have hfactor : ∀ j : Fin k,
        h j * (- (2 / D u ^ 3) * u j * (D u * (∑ s : Fin k, M_S j s * u s ^ 2) - N u)) =
          (-N u) * (-((2 * D u ^ 2) ^ 2)⁻¹ * (8 * D u * (u j * h j))) +
            (2 * D u ^ 2)⁻¹ * (-4 * ((u j * ∑ s : Fin k, M_S j s * u s ^ 2) * h j)) := by
      intro j; field_simp; ring
    simp_rw [hfactor]
    rw [Finset.sum_add_distrib]
    simp only [← Finset.mul_sum]
    ring
  exact hsum_combine

private lemma isSemialgebraic_graph_spherePotential {k : ℕ} (M_S : Matrix (Fin k) (Fin k) ℝ) :
    TauCeti.IsSemialgebraic {z : Fin (k + 1) → ℝ |
      WithLp.toLp 2 (Fin.init z) ∈
          {u : EuclideanSpace ℝ (Fin k) | 2 < ∑ r : Fin k, u r ^ 2} ∧
        z (Fin.last k) = spherePotential M_S (WithLp.toLp 2 (Fin.init z))} := by
  let P_D : MvPolynomial (Fin (k + 1)) ℝ :=
    ∑ r : Fin k, (MvPolynomial.X r.castSucc) ^ 2
  let P_N : MvPolynomial (Fin (k + 1)) ℝ :=
    ∑ r : Fin k, ∑ s : Fin k,
      MvPolynomial.C (M_S r s) * (MvPolynomial.X r.castSucc) ^ 2 *
        (MvPolynomial.X s.castSucc) ^ 2
  let P_eq : MvPolynomial (Fin (k + 1)) ℝ :=
    2 * P_D ^ 2 * MvPolynomial.X (Fin.last k) + P_N
  have h1 : TauCeti.IsSemialgebraic
      {z : Fin (k + 1) → ℝ | MvPolynomial.eval z (MvPolynomial.C 2) < MvPolynomial.eval z P_D} :=
    TauCeti.isSemialgebraic_eval_lt _ _
  have h2 : TauCeti.IsSemialgebraic
      {z : Fin (k + 1) → ℝ | MvPolynomial.eval z P_eq = MvPolynomial.eval z 0} :=
    TauCeti.isSemialgebraic_eval_eq _ _
  have hset :
      {z : Fin (k + 1) → ℝ |
        WithLp.toLp 2 (Fin.init z) ∈
            {u : EuclideanSpace ℝ (Fin k) | 2 < ∑ r : Fin k, u r ^ 2} ∧
          z (Fin.last k) = spherePotential M_S (WithLp.toLp 2 (Fin.init z))} =
        ({z : Fin (k + 1) → ℝ | MvPolynomial.eval z (MvPolynomial.C 2) < MvPolynomial.eval z P_D} ∩
          {z : Fin (k + 1) → ℝ | MvPolynomial.eval z P_eq = MvPolynomial.eval z 0}) := by
    ext z
    have hD_val : MvPolynomial.eval z P_D = ∑ r : Fin k, z r.castSucc ^ 2 := by
      simp [P_D]
    have hN_val : MvPolynomial.eval z P_N =
        ∑ r : Fin k, ∑ s : Fin k, M_S r s * z r.castSucc ^ 2 * z s.castSucc ^ 2 := by
      simp [P_N]
    have hinit : ∀ r : Fin k, Fin.init z r = z r.castSucc := fun _ ↦ rfl
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, MvPolynomial.eval_C, map_zero]
    rw [hD_val]
    refine and_congr_right fun hlt ↦ ?_
    have hD_pos : 0 < ∑ r : Fin k, z r.castSucc ^ 2 := by
      simp only [hinit] at hlt
      linarith
    have hden_ne : 2 * (∑ r : Fin k, z r.castSucc ^ 2) ^ 2 ≠ 0 := by positivity
    simp only [P_eq, map_add, map_mul, map_pow, map_ofNat, MvPolynomial.eval_X, hD_val, hN_val,
      spherePotential, hinit]
    rw [eq_div_iff hden_ne]
    constructor
    · intro h; linarith
    · intro h; linarith
  rw [hset]
  exact h1.inter h2

end SpherePotential

private lemma replicator_converges_and_gkkt_aux {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {c : ℝ} {x : ℝ → V → ℝ}
    (hx : IsReplicatorTrajectory (msMatrix G c) x (Set.Ici 0)) :
    ∃ z : V → ℝ, Filter.Tendsto x Filter.atTop (𝓝 z) ∧ z ∈ gkktSet G c ∧
      (x 0 ∈ simplexRelInt (Finset.univ : Finset V) → z ∈ kktSet G c) := by
  let S : Finset V := suppFinset (x 0)
  have hS_ne : S.Nonempty :=
    suppFinset_nonempty_of_mem_stdSimplexVec (hx.1 0 (Set.mem_Ici.mpr le_rfl))
  let k : ℕ := S.card
  have hk_pos : 0 < k := hS_ne.card_pos
  let e : ↥S ≃ Fin k := Finset.equivFin S
  let M_S : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun r s ↦ msMatrix G c (e.symm r).1 (e.symm s).1
  have hM_S_symm : M_S.IsSymm := by
    ext r s; exact congrFun (congrFun (isSymm_msMatrix G c) (e.symm r).1) (e.symm s).1
  have hsupp_eq : ∀ {t : ℝ}, 0 ≤ t → suppFinset (x t) = S :=
    fun ht ↦ suppFinset_eq_of_isReplicatorTrajectory hx ht
  have hx_S_pos : ∀ {t : ℝ}, 0 ≤ t → ∀ j : Fin k, 0 < x t (e.symm j).1 := by
    intro t ht j
    have hmem : (e.symm j).1 ∈ suppFinset (x t) := (hsupp_eq ht).symm ▸ (e.symm j).2
    exact (mem_suppFinset_iff_pos_of_mem_stdSimplexVec (hx.1 t ht)).mp hmem
  have hx_S_sum : ∀ {t : ℝ}, 0 ≤ t → ∑ j : Fin k, x t (e.symm j).1 = 1 := by
    intro t ht
    have h1 : ∑ j : Fin k, x t (e.symm j).1 = ∑ u : ↥S, x t u.1 :=
      Fintype.sum_equiv e.symm (fun j ↦ x t (e.symm j).1) (fun u ↦ x t u.1) fun _ ↦ rfl
    rw [h1, Finset.sum_coe_sort S (fun v ↦ x t v), ← hsupp_eq ht]
    exact sum_suppFinset_eq_one_of_mem_stdSimplexVec (hx.1 t ht)
  have hmul_S : ∀ {w : V → ℝ}, suppFinset w ⊆ S → ∀ r : Fin k,
      (M_S *ᵥ fun s ↦ w (e.symm s).1) r = (msMatrix G c *ᵥ w) (e.symm r).1 := by
    intro w hw r
    have h1 : ∑ s : Fin k, M_S r s * w (e.symm s).1 =
        ∑ u : ↥S, msMatrix G c (e.symm r).1 u.1 * w u.1 :=
      Fintype.sum_equiv e.symm (fun s ↦ M_S r s * w (e.symm s).1)
        (fun u ↦ msMatrix G c (e.symm r).1 u.1 * w u.1) fun _ ↦ rfl
    calc (M_S *ᵥ fun s ↦ w (e.symm s).1) r
        = ∑ u : ↥S, msMatrix G c (e.symm r).1 u.1 * w u.1 := h1
      _ = ∑ v ∈ S, msMatrix G c (e.symm r).1 v * w v :=
          Finset.sum_coe_sort S (fun v ↦ msMatrix G c (e.symm r).1 v * w v)
      _ = ∑ v : V, msMatrix G c (e.symm r).1 v * w v :=
          Finset.sum_subset (Finset.subset_univ S) fun v _ hvS ↦ by
            simp [notMem_suppFinset_iff.mp fun hv ↦ hvS (hw hv)]
      _ = (msMatrix G c *ᵥ w) (e.symm r).1 := rfl
  have hquad_S : ∀ {w : V → ℝ}, suppFinset w ⊆ S →
      (∑ r : Fin k, ∑ s : Fin k, M_S r s * w (e.symm r).1 * w (e.symm s).1) =
        msObj G c w := by
    intro w hw
    calc ∑ r : Fin k, ∑ s : Fin k, M_S r s * w (e.symm r).1 * w (e.symm s).1
        = ∑ r : Fin k, w (e.symm r).1 * (M_S *ᵥ fun s ↦ w (e.symm s).1) r := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
          exact Finset.sum_congr rfl fun s _ ↦ by ring
      _ = ∑ r : Fin k, w (e.symm r).1 * (msMatrix G c *ᵥ w) (e.symm r).1 :=
          Finset.sum_congr rfl fun r _ ↦ by rw [hmul_S hw r]
      _ = ∑ u : ↥S, w u.1 * (msMatrix G c *ᵥ w) u.1 :=
          Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl
      _ = ∑ v ∈ S, w v * (msMatrix G c *ᵥ w) v :=
          Finset.sum_coe_sort S (fun v ↦ w v * (msMatrix G c *ᵥ w) v)
      _ = ∑ v : V, w v * (msMatrix G c *ᵥ w) v :=
          Finset.sum_subset (Finset.subset_univ S) fun v _ hvS ↦ by
            simp [notMem_suppFinset_iff.mp fun hv ↦ hvS (hw hv)]
      _ = msObj G c w := rfl
  let y : ℝ → EuclideanSpace ℝ (Fin k) :=
    fun t ↦ WithLp.toLp 2 fun j : Fin k ↦ 2 * Real.sqrt (x t (e.symm j).1)
  let U : Set (EuclideanSpace ℝ (Fin k)) := {u | 2 < ∑ r : Fin k, u r ^ 2}
  have hU_open : IsOpen U := isOpen_lt continuous_const (by fun_prop)
  let φ : EuclideanSpace ℝ (Fin k) → ℝ := spherePotential M_S
  have hy_sphere : ∀ t ∈ Set.Ici (0 : ℝ), y t ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 2 := by
    intro t ht
    rw [Metric.mem_sphere, dist_zero_right]
    have hsq : ‖y t‖ ^ 2 = 4 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      calc ∑ j : Fin k, (2 * Real.sqrt (x t (e.symm j).1)) ^ 2
          = ∑ j : Fin k, 4 * x t (e.symm j).1 := Finset.sum_congr rfl fun j _ ↦ by
            rw [mul_pow, Real.sq_sqrt (nonneg_of_mem_stdSimplexVec (hx.1 t ht) _)]; ring
        _ = 4 * ∑ j : Fin k, x t (e.symm j).1 := (Finset.mul_sum _ _ _).symm
        _ = 4 := by rw [hx_S_sum ht, mul_one]
    nlinarith [norm_nonneg (y t)]
  have hK_sub_U : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 2 ⊆ U := by
    intro u hu
    rw [Metric.mem_sphere, dist_zero_right] at hu
    have hsum : ∑ r : Fin k, u r ^ 2 = 4 := by
      rw [← EuclideanSpace.real_norm_sq_eq, hu]; norm_num
    change 2 < ∑ r : Fin k, u r ^ 2
    linarith
  have hy_U : ∀ t ∈ Set.Ici (0 : ℝ), y t ∈ U := fun t ht ↦ hK_sub_U (hy_sphere t ht)
  have hdiff_U : ∀ u ∈ U, DifferentiableAt ℝ φ u :=
    fun u hu ↦ (hasGradientAt_spherePotential hM_S_symm hu).differentiableAt
  have hgrad_U : ContinuousOn (∇ φ) U :=
    (continuousOn_spherePotentialGrad M_S).congr fun u hu ↦
      (hasGradientAt_spherePotential hM_S_symm hu).gradient
  have hy_deriv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt y (-∇ φ (y t)) t := by
    intro t ht
    have ht_U : y t ∈ U := hy_U t ht
    have hgrad_eq : ∇ φ (y t) = spherePotentialGrad M_S (y t) :=
      (hasGradientAt_spherePotential hM_S_symm ht_U).gradient
    have hD_yt : ∑ r : Fin k, y t r ^ 2 = 4 := by
      have hsp := hy_sphere t ht
      rw [Metric.mem_sphere, dist_zero_right] at hsp
      rw [← EuclideanSpace.real_norm_sq_eq, hsp]; norm_num
    have h_coord : ∀ j : Fin k, HasDerivAt (fun τ ↦ y τ j) ((-∇ φ (y t)) j) t := by
      intro j
      have hpos : 0 < x t (e.symm j).1 := hx_S_pos ht j
      have hxd := hx.2 t ht (e.symm j).1
      have hsqd : HasDerivAt (fun τ ↦ 2 * Real.sqrt (x τ (e.symm j).1))
          (2 * (replicatorField (msMatrix G c) (x t) (e.symm j).1 /
            (2 * Real.sqrt (x t (e.symm j).1)))) t :=
        ((hxd.sqrt hpos.ne').const_mul 2).congr_deriv (by field_simp)
      refine hsqd.congr_deriv ?_
      rw [PiLp.neg_apply, hgrad_eq]
      change 2 * (replicatorField (msMatrix G c) (x t) (e.symm j).1 /
          (2 * Real.sqrt (x t (e.symm j).1))) =
        - (- (2 / (∑ r : Fin k, y t r ^ 2) ^ 3) * y t j *
          ((∑ r : Fin k, y t r ^ 2) * (∑ s : Fin k, M_S j s * y t s ^ 2) -
            (∑ r : Fin k, ∑ s : Fin k, M_S r s * y t r ^ 2 * y t s ^ 2)))
      have hy_sq : ∀ r : Fin k, y t r ^ 2 = 4 * x t (e.symm r).1 := fun r ↦ by
        change (2 * Real.sqrt (x t (e.symm r).1)) ^ 2 = 4 * x t (e.symm r).1
        rw [mul_pow, Real.sq_sqrt (hx_S_pos ht r).le]; ring
      have hsum_j : ∑ s : Fin k, M_S j s * y t s ^ 2 = 4 * (msMatrix G c *ᵥ x t) (e.symm j).1 := by
        simp_rw [hy_sq]
        rw [← hmul_S (hsupp_eq ht).subset j]
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
        exact Finset.sum_congr rfl fun s _ ↦ by ring
      have hN_yt : ∑ r : Fin k, ∑ s : Fin k, M_S r s * y t r ^ 2 * y t s ^ 2 =
          16 * msObj G c (x t) := by
        simp_rw [hy_sq, ← hquad_S (hsupp_eq ht).subset, Finset.mul_sum]
        exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
      rw [hD_yt, hsum_j, hN_yt, replicatorField_apply, ← msObj_def G]
      have hsqrt_ne : Real.sqrt (x t (e.symm j).1) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      have hsq_x : Real.sqrt (x t (e.symm j).1) ^ 2 = x t (e.symm j).1 := Real.sq_sqrt hpos.le
      change 2 * (x t (e.symm j).1 * ((msMatrix G c *ᵥ x t) (e.symm j).1 - msObj G c (x t)) /
          (2 * Real.sqrt (x t (e.symm j).1))) =
        - (- (2 / 4 ^ 3) * (2 * Real.sqrt (x t (e.symm j).1)) *
          (4 * (4 * (msMatrix G c *ᵥ x t) (e.symm j).1) - 16 * msObj G c (x t)))
      calc 2 * (x t (e.symm j).1 * ((msMatrix G c *ᵥ x t) (e.symm j).1 - msObj G c (x t)) /
            (2 * Real.sqrt (x t (e.symm j).1)))
          = 2 * (Real.sqrt (x t (e.symm j).1) ^ 2 *
              ((msMatrix G c *ᵥ x t) (e.symm j).1 - msObj G c (x t)) /
              (2 * Real.sqrt (x t (e.symm j).1))) := by rw [hsq_x]
        _ = - (- (2 / 4 ^ 3) * (2 * Real.sqrt (x t (e.symm j).1)) *
              (4 * (4 * (msMatrix G c *ᵥ x t) (e.symm j).1) - 16 * msObj G c (x t))) := by
            field_simp [hsqrt_ne]; ring
    exact ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k ↦ ℝ)).symm.hasFDerivAt.comp_hasDerivAt
      t (hasDerivAt_pi.mpr h_coord)).congr_deriv (by ext j; rfl)
  have hy_curve : IsIntegralCurveOn y (fun _ u ↦ -∇ φ u) (Set.Ici 0) :=
    fun t ht ↦ (hy_deriv t ht).hasDerivWithinAt
  have hK_comp : IsCompact (Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 2) :=
    isCompact_sphere 0 2
  obtain ⟨b, hb_lim⟩ := hy_curve.exists_tendsto_comp_atTop hK_comp hy_sphere
    fun u hu ↦ hdiff_U u (hK_sub_U hu)
  have hanti : AntitoneOn (fun t ↦ φ (y t)) (Set.Ici 0) :=
    hy_curve.antitoneOn_comp_neg_gradient (convex_Ici 0) fun t ht ↦ hdiff_U _ (hy_U t ht)
  have hb_le : ∀ t ∈ Set.Ici (0 : ℝ), b ≤ φ (y t) := by
    intro t ht
    refine le_of_tendsto hb_lim ?_
    filter_upwards [eventually_ge_atTop t] with τ hτ
    exact hanti ht (ht.trans hτ) hτ
  have hclus_ex : ∃ y_star ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 2,
      MapClusterPt y_star Filter.atTop y := by
    refine hK_comp.exists_clusterPt ?_
    rw [Filter.le_principal_iff]
    exact (eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ hy_sphere t ht
  obtain ⟨y_star, hy_star_K, hy_star_clus⟩ := hclus_ex
  have hy_star_U : y_star ∈ U := hK_sub_U hy_star_K
  have hφ_y_star : φ y_star = b := by
    have hcont : ContinuousAt φ y_star := (hdiff_U y_star hy_star_U).continuousAt
    have hclus_φ : ClusterPt (φ y_star) (Filter.map (fun t ↦ φ (y t)) Filter.atTop) :=
      hy_star_clus.map hcont (tendsto_id)
    exact eq_of_nhds_neBot (hclus_φ.mono hb_lim)
  obtain ⟨q, hq_half, hloj⟩ :=
    EuclideanSpace.hasLocalLojasiewiczGradientAt_of_isSemialgebraic hU_open hdiff_U
      (isSemialgebraic_graph_spherePotential M_S) hy_star_U
  obtain ⟨_, C, hC_pos, δ_orig, hδ_orig_pos, hloj_bd⟩ := hloj
  obtain ⟨r_U, hr_U_pos, hr_U_sub⟩ := Metric.mem_nhds_iff.mp (hU_open.mem_nhds hy_star_U)
  let δ : ℝ := min δ_orig r_U
  have hδ_pos : 0 < δ := lt_min hδ_orig_pos hr_U_pos
  have hδ_sub_orig : Metric.ball y_star δ ⊆ Metric.ball y_star δ_orig :=
    Metric.ball_subset_ball (min_le_left _ _)
  have hδ_sub_U : Metric.ball y_star δ ⊆ U :=
    (Metric.ball_subset_ball (min_le_right _ _)).trans hr_U_sub
  let θ : ℝ := q
  have hθ_lt : θ < 1 := hq_half.2
  have h1mθ_pos : 0 < 1 - θ := sub_pos.mpr hθ_lt
  let c_loj : ℝ := C⁻¹
  have hc_loj_pos : 0 < c_loj := inv_pos.mpr hC_pos
  have hbound_lim : Tendsto (fun t ↦ (φ (y t) - b) ^ (1 - θ) / (c_loj * (1 - θ)))
      Filter.atTop (𝓝 0) := by
    have h0 : Tendsto (fun t ↦ φ (y t) - b) Filter.atTop (𝓝 0) := by
      simpa using hb_lim.sub_const b
    have hrpow := ((Real.continuousAt_rpow_const 0 (1 - θ) (Or.inr h1mθ_pos.le)).tendsto.comp h0)
      |>.div_const (c_loj * (1 - θ))
    simpa [Function.comp_def, Real.zero_rpow h1mθ_pos.ne'] using hrpow
  have hfreq : ∃ᶠ t in Filter.atTop, y t ∈ Metric.ball y_star (δ / 2) :=
    (mapClusterPt_iff_frequently.mp hy_star_clus) _ (Metric.ball_mem_nhds y_star (half_pos hδ_pos))
  have hev : ∀ᶠ t in Filter.atTop, 0 ≤ t ∧
      (φ (y t) - b) ^ (1 - θ) / (c_loj * (1 - θ)) < δ / 2 :=
    (eventually_ge_atTop 0).and (hbound_lim.eventually (gt_mem_nhds (half_pos hδ_pos)))
  obtain ⟨t₀, ⟨ht₀_nonneg, ht₀_bound⟩, ht₀_ball⟩ := (hev.and_frequently hfreq).exists
  have htrap : ∀ t ∈ Set.Ici t₀, y t ∈ Metric.ball y_star δ := by
    by_contra! hnot
    obtain ⟨t₁, ht₁_ge, ht₁_out⟩ := hnot
    let S_exit : Set ℝ := {t : ℝ | t₀ ≤ t ∧ δ ≤ dist (y t) y_star}
    have hS_exit_ne : S_exit.Nonempty :=
      ⟨t₁, ht₁_ge, not_lt.mp (by simpa [Metric.mem_ball] using ht₁_out)⟩
    have hS_exit_bdd : BddBelow S_exit := ⟨t₀, fun _ h ↦ h.1⟩
    have hS_exit_closed : IsClosed S_exit := by
      have hcont_dist : ContinuousOn (fun t ↦ dist (y t) y_star) (Set.Ici t₀) :=
        continuous_dist.comp_continuousOn
          ((hy_curve.continuousOn.mono (Set.Ici_subset_Ici.mpr ht₀_nonneg)).prodMk
            continuousOn_const)
      change IsClosed (Set.Ici t₀ ∩ (fun t ↦ dist (y t) y_star) ⁻¹' Set.Ici δ)
      exact hcont_dist.preimage_isClosed_of_isClosed isClosed_Ici isClosed_Ici
    set T : ℝ := sInf S_exit
    have hT_mem : T ∈ S_exit := hS_exit_closed.csInf_mem hS_exit_ne hS_exit_bdd
    have ht₀_lt_T : t₀ < T := by
      refine lt_of_le_of_ne hT_mem.1 fun hEq ↦ ?_
      have hdist_lt : dist (y t₀) y_star < δ :=
        (Metric.mem_ball.mp ht₀_ball).trans (half_lt_self hδ_pos)
      have hdist_ge : δ ≤ dist (y t₀) y_star := hEq ▸ hT_mem.2
      linarith
    have hIco_ball : ∀ t ∈ Set.Ico t₀ T, y t ∈ Metric.ball y_star δ := by
      intro t ht
      rw [Metric.mem_ball]
      by_contra! hge
      exact notMem_of_lt_csInf ht.2 hS_exit_bdd ⟨ht.1, hge⟩
    have hIcc_sub : Set.Icc t₀ T ⊆ Set.Ici 0 := fun _ ht ↦ ht₀_nonneg.trans ht.1
    have hL_Ico : ∀ t ∈ Set.Ico t₀ T, c_loj * (φ (y t) - b) ^ θ ≤ ‖∇ φ (y t)‖ := by
      intro t ht
      have hball : y t ∈ Metric.ball y_star δ_orig := hδ_sub_orig (hIco_ball t ht)
      have hbd := hloj_bd (y t) hball
      have hsub_nn : 0 ≤ φ (y t) - b := sub_nonneg.mpr (hb_le t (ht₀_nonneg.trans ht.1))
      rw [hφ_y_star, abs_of_nonneg hsub_nn] at hbd
      calc c_loj * (φ (y t) - b) ^ θ
          ≤ C⁻¹ * (C * ‖∇ φ (y t)‖) := mul_le_mul_of_nonneg_left hbd hc_loj_pos.le
        _ = ‖∇ φ (y t)‖ := by field_simp [hC_pos.ne']
    have hnorm_le := (hy_curve.mono hIcc_sub).norm_sub_le_of_lojasiewicz ht₀_lt_T.le
      (fun t ht ↦ hdiff_U _ (hy_U t (hIcc_sub ht))) hc_loj_pos hθ_lt
      (fun t ht ↦ hb_le t (hIcc_sub ht)) hL_Ico
    have hrem_nn : 0 ≤ (φ (y T) - b) ^ (1 - θ) :=
      Real.rpow_nonneg (sub_nonneg.mpr (hb_le T (ht₀_nonneg.trans hT_mem.1))) _
    have hdisp : dist (y T) (y t₀) < δ / 2 := by
      rw [dist_eq_norm]
      calc ‖y T - y t₀‖
          ≤ ((φ (y t₀) - b) ^ (1 - θ) - (φ (y T) - b) ^ (1 - θ)) / (c_loj * (1 - θ)) := hnorm_le
        _ ≤ (φ (y t₀) - b) ^ (1 - θ) / (c_loj * (1 - θ)) := by
            gcongr; exact sub_le_self _ hrem_nn
        _ < δ / 2 := ht₀_bound
    have htri : dist (y T) y_star ≤ dist (y T) (y t₀) + dist (y t₀) y_star := dist_triangle _ _ _
    have hlt_δ : dist (y T) y_star < δ := by
      linarith [Metric.mem_ball.mp ht₀_ball]
    linarith [hT_mem.2]
  have hy_sub_Ici : Set.Ici t₀ ⊆ Set.Ici 0 := fun _ ht ↦ ht₀_nonneg.trans ht
  have hL_Ici : ∀ t ∈ Set.Ici t₀, c_loj * (φ (y t) - b) ^ θ ≤ ‖∇ φ (y t)‖ := by
    intro t ht
    have hbd := hloj_bd (y t) (hδ_sub_orig (htrap t ht))
    have hsub_nn : 0 ≤ φ (y t) - b := sub_nonneg.mpr (hb_le t (ht₀_nonneg.trans ht))
    rw [hφ_y_star, abs_of_nonneg hsub_nn] at hbd
    calc c_loj * (φ (y t) - b) ^ θ
        ≤ C⁻¹ * (C * ‖∇ φ (y t)‖) := mul_le_mul_of_nonneg_left hbd hc_loj_pos.le
      _ = ‖∇ φ (y t)‖ := by field_simp [hC_pos.ne']
  obtain ⟨p, hp_lim, _⟩ := (hy_curve.mono hy_sub_Ici).exists_tendsto_atTop_of_lojasiewicz
    (fun t ht ↦ hdiff_U _ (hy_U t (hy_sub_Ici ht))) hc_loj_pos hθ_lt
    (fun t ht ↦ hb_le t (hy_sub_Ici ht)) hL_Ici
  have hp_sphere : p ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 2 := by
    refine Metric.isClosed_sphere.mem_of_tendsto hp_lim ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact hy_sphere t ht
  have hp_U : p ∈ U := hK_sub_U hp_sphere
  have hgrad_p : ∇ φ p = 0 := (hy_curve.mono hy_sub_Ici).gradient_eq_zero_of_tendsto
    (fun t ht ↦ hdiff_U _ (hy_U t (hy_sub_Ici ht))) (fun t ht ↦ hb_le t (hy_sub_Ici ht))
    hp_lim (hgrad_U.continuousAt (hU_open.mem_nhds hp_U))
  let z : V → ℝ := fun i ↦ if hi : i ∈ S then (p (e ⟨i, hi⟩)) ^ 2 / 4 else 0
  have hz_tendsto : Filter.Tendsto x Filter.atTop (𝓝 z) := by
    rw [tendsto_pi_nhds]
    intro i
    by_cases hi : i ∈ S
    · have hp_j : Tendsto (fun t ↦ y t (e ⟨i, hi⟩)) Filter.atTop (𝓝 (p (e ⟨i, hi⟩))) :=
        ((PiLp.continuous_apply 2 (fun _ : Fin k ↦ ℝ) (e ⟨i, hi⟩)).tendsto p).comp hp_lim
      have hpow : Tendsto (fun t ↦ (y t (e ⟨i, hi⟩)) ^ 2 / 4) Filter.atTop
          (𝓝 ((p (e ⟨i, hi⟩)) ^ 2 / 4)) := (hp_j.pow 2).div_const 4
      have hz_eq : z i = (p (e ⟨i, hi⟩)) ^ 2 / 4 := dite_eq_left hi
      rw [hz_eq]
      refine Filter.Tendsto.congr' ?_ hpow
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      change (2 * Real.sqrt (x t (e.symm (e ⟨i, hi⟩)).1)) ^ 2 / 4 = x t i
      have hsymm_eq : (e.symm (e ⟨i, hi⟩)).1 = i := congrArg Subtype.val (e.symm_apply_apply _)
      rw [hsymm_eq, mul_pow, Real.sq_sqrt (nonneg_of_mem_stdSimplexVec (hx.1 t ht) i)]
      ring
    · have hz_eq : z i = 0 := dite_eq_right hi
      rw [hz_eq]
      refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      have hnot : i ∉ suppFinset (x t) := (hsupp_eq ht).symm ▸ hi
      exact (notMem_suppFinset_iff.mp hnot).symm
  have hz_std : z ∈ stdSimplexVec V := by
    refine (isClosed_stdSimplexVec V).mem_of_tendsto hz_tendsto ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact hx.1 t ht
  have hz_supp : suppFinset z ⊆ S := by
    intro i hiS
    by_contra hi
    have hz0 : z i = 0 := dite_eq_right hi
    exact mem_suppFinset_iff.mp hiS hz0
  have hz_gkkt : z ∈ gkktSet G c := by
    rw [mem_gkktSet_iff_of_mem_stdSimplexVec G hz_std]
    have hD_p : ∑ r : Fin k, p r ^ 2 = 4 := by
      rw [Metric.mem_sphere, dist_zero_right] at hp_sphere
      rw [← EuclideanSpace.real_norm_sq_eq, hp_sphere]; norm_num
    have hp_sq : ∀ r : Fin k, p r ^ 2 = 4 * z (e.symm r).1 := fun r ↦ by
      have hrS : (e.symm r).1 ∈ S := (e.symm r).2
      have he_eq : e ⟨(e.symm r).1, hrS⟩ = r := e.apply_symm_apply r
      change p r ^ 2 = 4 * if hi : (e.symm r).1 ∈ S then (p (e ⟨(e.symm r).1, hi⟩)) ^ 2 / 4 else 0
      rw [dite_eq_left hrS, he_eq]; ring
    have hN_p : ∑ r : Fin k, ∑ s : Fin k, M_S r s * p r ^ 2 * p s ^ 2 = 16 * msObj G c z := by
      simp_rw [hp_sq, ← hquad_S hz_supp, Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
    intro i hi_supp
    have hiS : i ∈ S := hz_supp hi_supp
    let j : Fin k := e ⟨i, hiS⟩
    have hj_eq : (e.symm j).1 = i := congrArg Subtype.val (e.symm_apply_apply _)
    have hpj_ne : p j ≠ 0 := by
      intro hp0
      have hz0 : z i = 0 := by simp [z, hiS, j, hp0]
      exact mem_suppFinset_iff.mp hi_supp hz0
    have hgpj : spherePotentialGrad M_S p j = 0 := by
      have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin k) ↦ u j) hgrad_p
      rw [(hasGradientAt_spherePotential hM_S_symm hp_U).gradient] at h0
      exact h0
    have hsum_j : ∑ s : Fin k, M_S j s * p s ^ 2 = 4 * (msMatrix G c *ᵥ z) i := by
      simp_rw [hp_sq]
      rw [← hj_eq, ← hmul_S hz_supp j]
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ ↦ by ring
    change - (2 / (∑ r : Fin k, p r ^ 2) ^ 3) * p j *
        ((∑ r : Fin k, p r ^ 2) * (∑ s : Fin k, M_S j s * p s ^ 2) -
          (∑ r : Fin k, ∑ s : Fin k, M_S r s * p r ^ 2 * p s ^ 2)) = 0 at hgpj
    rw [hD_p, hsum_j, hN_p] at hgpj
    have hfac : - (2 / (4 : ℝ) ^ 3) * p j ≠ 0 := mul_ne_zero (by norm_num) hpj_ne
    have hdiff0 : 4 * (4 * (msMatrix G c *ᵥ z) i) - 16 * msObj G c z = 0 :=
      (mul_eq_zero.mp hgpj).resolve_left hfac
    linarith
  refine ⟨z, hz_tendsto, hz_gkkt, fun hrel ↦ ?_⟩
  rw [mem_kktSet_iff_of_mem_stdSimplexVec G hz_std]
  refine ⟨(mem_gkktSet_iff_of_mem_stdSimplexVec G hz_std).mp hz_gkkt, fun i hi_not ↦ ?_⟩
  by_contra! hlt
  let δ_gap : ℝ := ((msMatrix G c *ᵥ z) i - msObj G c z) / 2
  have hδ_gap_pos : 0 < δ_gap := half_pos (sub_pos.mpr hlt)
  have hcont_diff : Continuous fun w : V → ℝ ↦ (msMatrix G c *ᵥ w) i - msObj G c w := by
    have hmul_c : Continuous fun w : V → ℝ ↦ (msMatrix G c *ᵥ w) i := by
      simp only [Matrix.mulVec, dotProduct]
      fun_prop
    exact hmul_c.sub (continuous_msObj G c)
  have hlim_diff : Tendsto (fun t ↦ (msMatrix G c *ᵥ x t) i - msObj G c (x t)) Filter.atTop
      (𝓝 ((msMatrix G c *ᵥ z) i - msObj G c z)) :=
    (hcont_diff.tendsto z).comp hz_tendsto
  obtain ⟨T, hT⟩ := eventually_atTop.mp ((eventually_ge_atTop (0 : ℝ)).and
    (hlim_diff.eventually (lt_mem_nhds (half_lt_self (sub_pos.mpr hlt)))))
  have hT_nonneg : 0 ≤ T := (hT T le_rfl).1
  have hS_univ : S = Finset.univ := (mem_simplexRelInt_iff.mp hrel).2
  have hx_pos_all : ∀ t ≥ 0, 0 < x t i := fun t ht ↦ by
    have hi_supp_t : i ∈ suppFinset (x t) := by
      rw [hsupp_eq ht, hS_univ]; exact Finset.mem_univ i
    exact (mem_suppFinset_iff_pos_of_mem_stdSimplexVec (hx.1 t ht)).mp hi_supp_t
  have hx_mono : MonotoneOn (fun t ↦ x t i) (Set.Ici T) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici T)
    · exact ((continuous_apply i).comp_continuousOn hx.continuousOn).mono
        fun _ ht ↦ hT_nonneg.trans ht
    · intro t ht
      exact (hx.2 t (hT_nonneg.trans (interior_subset ht)) i).hasDerivWithinAt
    · intro t ht
      have htT : T ≤ t := interior_subset ht
      have ht0 : 0 ≤ t := hT_nonneg.trans htT
      have hmul_pos : 0 < (msMatrix G c *ᵥ x t) i - msObj G c (x t) :=
        hδ_gap_pos.trans (hT t htT).2
      rw [replicatorField_apply, ← msObj_def G]
      exact (mul_pos (hx_pos_all t ht0) hmul_pos).le
  have hxT_le_z : x T i ≤ z i := by
    refine ge_of_tendsto (((continuous_apply i).tendsto z).comp hz_tendsto) ?_
    filter_upwards [eventually_ge_atTop T] with t ht
    exact hx_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  have hz_pos : 0 < z i := (hx_pos_all T hT_nonneg).trans_le hxT_le_z
  exact hi_not (mem_suppFinset_iff.mpr hz_pos.ne')

/-- **Theorem 7** (`\label{thm:solver}`, forward trajectory): for any non-stationary replicator
trajectory `x` for `msMatrix G c` on `Set.Ici 0`, `t ↦ msObj G c (x t)` is strictly increasing on
`Set.Ici 0`, `x t` converges as `t → +∞` to some `z ∈ gkktSet G c`, and if
`x 0 ∈ simplexRelInt Finset.univ` then `z ∈ kktSet G c`. -/
theorem replicator_solver_spec {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {c : ℝ} {x : ℝ → V → ℝ}
    (hx : IsReplicatorTrajectory (msMatrix G c) x (Set.Ici 0))
    (hnstat : ¬ IsStationaryTrajectory x (Set.Ici 0)) :
    StrictMonoOn (fun t ↦ msObj G c (x t)) (Set.Ici 0) ∧
      ∃ z : V → ℝ, Filter.Tendsto x Filter.atTop (𝓝 z) ∧ z ∈ gkktSet G c ∧
        (x 0 ∈ simplexRelInt (Finset.univ : Finset V) → z ∈ kktSet G c) :=
  ⟨strictMonoOn_msObj_of_isReplicatorTrajectory G hx hnstat,
    replicator_converges_and_gkkt_aux G hx⟩

/-- **Theorem 7 (`Set.univ` variant)**: for any non-stationary global replicator trajectory `x` for
`msMatrix G c` on `Set.univ`, `t ↦ msObj G c (x t)` is strictly increasing on `ℝ`, `x t` converges
as `t → +∞` to some `z ∈ gkktSet G c`, and if `x 0 ∈ simplexRelInt Finset.univ` then
`z ∈ kktSet G c`. -/
theorem replicator_solver_spec_univ {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {c : ℝ} {x : ℝ → V → ℝ}
    (hx : IsReplicatorTrajectory (msMatrix G c) x Set.univ)
    (hnstat : ¬ IsStationaryTrajectory x Set.univ) :
    StrictMono (fun t ↦ msObj G c (x t)) ∧
      ∃ z : V → ℝ, Filter.Tendsto x Filter.atTop (𝓝 z) ∧ z ∈ gkktSet G c ∧
        (x 0 ∈ simplexRelInt (Finset.univ : Finset V) → z ∈ kktSet G c) :=
  ⟨strictMono_msObj_of_isReplicatorTrajectory G hx hnstat,
    replicator_converges_and_gkkt_aux G (hx.mono (Set.subset_univ _))⟩

end SolverConvergence

/-! ### 6. Global Trajectory Existence and Concrete Non-Vacuity Witness -/

section GlobalExistenceAndWitness

private noncomputable def simplexExpVec {k : ℕ} (p₀ : Fin k → ℝ)
    (u : EuclideanSpace ℝ (Fin k)) : EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 fun j : Fin k ↦
    p₀ j * Real.exp (u j) / ∑ r : Fin k, p₀ r * Real.exp (u r)

private lemma lipschitzWith_simplexExpVec {k : ℕ} (hk : 0 < k) {p₀ : Fin k → ℝ}
    (hp₀ : ∀ j, 0 < p₀ j) : LipschitzWith 1 (simplexExpVec p₀) := by
  have : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp hk
  have hhas : ∀ u : EuclideanSpace ℝ (Fin k),
      ∃ L : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k),
        HasFDerivAt (simplexExpVec p₀) L u ∧ ‖L‖ ≤ 1 := by
    intro u
    let D : ℝ := ∑ r : Fin k, p₀ r * Real.exp (u r)
    have hD_pos : 0 < D :=
      Finset.sum_pos (fun r _ ↦ mul_pos (hp₀ r) (Real.exp_pos _)) Finset.univ_nonempty
    let q : Fin k → ℝ := fun j ↦ p₀ j * Real.exp (u j) / D
    have hq_nn : ∀ j, 0 ≤ q j := fun j ↦
      div_nonneg (mul_nonneg (hp₀ j).le (Real.exp_pos _).le) hD_pos.le
    have hq_sum : ∑ j : Fin k, q j = 1 := by
      simp only [q, ← Finset.sum_div]; exact div_self hD_pos.ne'
    have hq_le1 : ∀ j, q j ≤ 1 := fun j ↦
      (Finset.single_le_sum (fun r _ ↦ hq_nn r) (Finset.mem_univ j)).trans_eq hq_sum
    let P : Fin k → EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ :=
      fun r ↦ PiLp.proj 2 (fun _ : Fin k ↦ ℝ) r
    have hterm : ∀ r : Fin k, HasFDerivAt
        (fun w : EuclideanSpace ℝ (Fin k) ↦ p₀ r * Real.exp (w r))
        ((p₀ r * Real.exp (u r)) • P r) u := fun r ↦ by
      have hexp := ((Real.hasDerivAt_exp (u r)).comp_hasFDerivAt u (P r).hasFDerivAt).const_mul
        (p₀ r)
      exact (hexp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ by simp [P])
        ).congr_fderiv (by ext v; simp [P]; ring)
    have hD_fd : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin k) ↦ ∑ r : Fin k, p₀ r * Real.exp (w r))
        (∑ r : Fin k, (p₀ r * Real.exp (u r)) • P r) u :=
      HasFDerivAt.fun_sum fun r _ ↦ hterm r
    have hD_inv : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin k) ↦
        (∑ r : Fin k, p₀ r * Real.exp (w r))⁻¹)
        ((-(D ^ 2)⁻¹) • ∑ r : Fin k, (p₀ r * Real.exp (u r)) • P r) u :=
      (hasDerivAt_inv hD_pos.ne').comp_hasFDerivAt u hD_fd
    let Lcoord : Fin k → EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ :=
      fun j ↦ q j • (P j - ∑ r : Fin k, q r • P r)
    have hcoord : ∀ j : Fin k,
        HasFDerivAt (fun w : EuclideanSpace ℝ (Fin k) ↦ simplexExpVec p₀ w j) (Lcoord j) u := by
      intro j
      refine (((hterm j).mul hD_inv).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun w ↦ by simp [simplexExpVec, div_eq_mul_inv])).congr_fderiv
        ?_
      ext v
      simp only [Lcoord, smul_apply, sub_apply, add_apply, sum_apply, P, PiLp.proj_apply,
        smul_eq_mul, q, D]
      have hD_ne : (∑ r : Fin k, p₀ r * Real.exp (u r)) ≠ 0 := hD_pos.ne'
      have hsum_div : ∑ r : Fin k, p₀ r * Real.exp (u r) /
          (∑ x : Fin k, p₀ x * Real.exp (u x)) * v r =
          (∑ r : Fin k, p₀ r * Real.exp (u r) * v r) / ∑ x : Fin k, p₀ x * Real.exp (u x) := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun r _ ↦ by ring
      rw [hsum_div]; field_simp [hD_ne]; ring
    let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k ↦ ℝ)).symm
    let L : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k) :=
      e.toContinuousLinearMap.comp (ContinuousLinearMap.pi Lcoord)
    refine ⟨L, (e.hasFDerivAt.comp u (hasFDerivAt_pi.mpr hcoord)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl), ?_⟩
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
      EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    set m : ℝ := ∑ r : Fin k, q r * v r
    have hLv : ∀ j : Fin k, L v j = q j * (v j - m) := fun j ↦ by simp [L, e, Lcoord, P, m]
    have hvar : ∑ j : Fin k, q j * (v j - m) ^ 2 = (∑ j : Fin k, q j * v j ^ 2) - m ^ 2 := by
      have hexp : ∀ j : Fin k, q j * (v j - m) ^ 2 =
          q j * v j ^ 2 - 2 * m * (q j * v j) + m ^ 2 * q j := fun j ↦ by ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hq_sum]
      simp only [m]; ring
    calc ∑ j : Fin k, (L v j) ^ 2
        = ∑ j : Fin k, q j ^ 2 * (v j - m) ^ 2 :=
          Finset.sum_congr rfl fun j _ ↦ by rw [hLv j, mul_pow]
      _ ≤ ∑ j : Fin k, q j * (v j - m) ^ 2 := Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_right (by nlinarith [hq_nn j, hq_le1 j]) (sq_nonneg _)
      _ = (∑ j : Fin k, q j * v j ^ 2) - m ^ 2 := hvar
      _ ≤ ∑ j : Fin k, q j * v j ^ 2 := sub_le_self _ (sq_nonneg m)
      _ ≤ ∑ j : Fin k, v j ^ 2 :=
          Finset.sum_le_sum fun j _ ↦ mul_le_of_le_one_left (sq_nonneg (v j)) (hq_le1 j)
  refine lipschitzWith_of_nnNorm_fderiv_le
    (fun u ↦ (hhas u).choose_spec.1.differentiableAt) fun u ↦ ?_
  rw [(hhas u).choose_spec.1.fderiv]; exact_mod_cast (hhas u).choose_spec.2

/-- **Global replicator trajectory existence**: for any matrix `M : Matrix V V ℝ` and initial point
`x₀ ∈ stdSimplexVec V`, there exists a global replicator trajectory `x : ℝ → V → ℝ` on `Set.univ`
with `x 0 = x₀`. -/
theorem exists_replicatorTrajectory_matrix_of_mem_stdSimplexVec {V : Type*} [Fintype V]
    (M : Matrix V V ℝ) {x₀ : V → ℝ} (hx₀ : x₀ ∈ stdSimplexVec V) :
    ∃ x : ℝ → V → ℝ, x 0 = x₀ ∧ IsReplicatorTrajectory M x Set.univ := by
  let S : Finset V := suppFinset x₀
  have hS_ne : S.Nonempty := suppFinset_nonempty_of_mem_stdSimplexVec hx₀
  let k : ℕ := S.card; let e : ↥S ≃ Fin k := Finset.equivFin S
  let p₀ : Fin k → ℝ := fun j ↦ x₀ (e.symm j).1
  have hp₀_pos : ∀ j : Fin k, 0 < p₀ j := fun j ↦
    (mem_suppFinset_iff_pos_of_mem_stdSimplexVec hx₀).mp (e.symm j).2
  have hp₀_sum : ∑ j : Fin k, p₀ j = 1 := by
    have h1 : ∑ j : Fin k, x₀ (e.symm j).1 = ∑ u : ↥S, x₀ u.1 :=
      Fintype.sum_equiv e.symm (fun j ↦ x₀ (e.symm j).1) (fun u ↦ x₀ u.1) fun _ ↦ rfl
    rw [show (∑ j : Fin k, p₀ j) = ∑ j : Fin k, x₀ (e.symm j).1 from rfl, h1,
      Finset.sum_coe_sort S x₀]
    exact sum_suppFinset_eq_one_of_mem_stdSimplexVec hx₀
  let M_S : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun r s ↦ M (e.symm r).1 (e.symm s).1
  let matCLM : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun w ↦ WithLp.toLp 2 (M_S *ᵥ fun j ↦ w j)
        map_add' := fun a b ↦ by
          ext j
          change (M_S *ᵥ fun s ↦ a s + b s) j = (M_S *ᵥ fun s ↦ a s) j + (M_S *ᵥ fun s ↦ b s) j
          simp only [Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib]
        map_smul' := fun r a ↦ by
          ext j
          change (M_S *ᵥ fun s ↦ r * a s) j = r * (M_S *ᵥ fun s ↦ a s) j
          simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
          exact Finset.sum_congr rfl fun s _ ↦ by ring }
  let v : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) :=
    fun u ↦ matCLM (simplexExpVec p₀ u)
  have hv : LipschitzWith (‖matCLM‖₊ * 1) v :=
    matCLM.lipschitzWith.comp (lipschitzWith_simplexExpVec hS_ne.card_pos hp₀_pos)
  let u : ℝ → EuclideanSpace ℝ (Fin k) := fun t ↦ TauCeti.flowOfLipschitz v hv t 0
  classical
  let x : ℝ → V → ℝ := fun t i ↦
    if hi : i ∈ S then simplexExpVec p₀ (u t) (e ⟨i, hi⟩) else 0
  refine ⟨x, ?_, ?_, ?_⟩
  · ext i
    by_cases hi : i ∈ S
    · have hu0 : u 0 = 0 := Flow.map_zero_apply (TauCeti.flowOfLipschitz v hv) 0
      simp only [x, dite_eq_left hi, hu0]
      change p₀ (e ⟨i, hi⟩) * Real.exp 0 / ∑ r : Fin k, p₀ r * Real.exp 0 = x₀ i
      simp only [Real.exp_zero, mul_one, hp₀_sum, div_one, p₀]; rw [e.symm_apply_apply]
    · simp only [x, dite_eq_right hi]; exact (notMem_suppFinset_iff.mp hi).symm
  · intro t _
    rw [mem_stdSimplexVec_iff]
    refine ⟨fun i ↦ ?_, ?_⟩
    · by_cases hi : i ∈ S
      · simp only [x, dite_eq_left hi]
        exact div_nonneg (mul_nonneg (hp₀_pos _).le (Real.exp_pos _).le)
          (Finset.sum_nonneg fun r _ ↦ mul_nonneg (hp₀_pos r).le (Real.exp_pos _).le)
      · simp only [x, dite_eq_right hi, le_rfl]
    · have hne : (∑ r : Fin k, p₀ r * Real.exp (u t r)) ≠ 0 :=
        (Finset.sum_pos (fun r _ ↦ mul_pos (hp₀_pos r) (Real.exp_pos _))
          (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hS_ne.card_pos))).ne'
      calc ∑ i : V, x t i = ∑ i ∈ S, x t i :=
            (Finset.sum_subset (Finset.subset_univ S) fun i _ hi ↦ by simp [x, hi]).symm
        _ = ∑ w : ↥S, simplexExpVec p₀ (u t) (e w) := by
            rw [← Finset.sum_coe_sort S (fun i ↦ x t i)]
            exact Finset.sum_congr rfl fun w _ ↦ dite_eq_left w.2
        _ = ∑ j : Fin k, simplexExpVec p₀ (u t) j :=
            Fintype.sum_equiv e _ _ fun _ ↦ rfl
        _ = 1 := by
            change ∑ j : Fin k, p₀ j * Real.exp (u t j) / _ = 1
            rw [← Finset.sum_div, div_self hne]
  · intro t _ i
    by_cases hi : i ∈ S
    · let j : Fin k := e ⟨i, hi⟩
      have hi_eq : (e.symm j).1 = i := congrArg Subtype.val (e.symm_apply_apply _)
      have hxt_eq : (fun τ ↦ x τ i) =
          fun τ ↦ p₀ j * Real.exp (u τ j) / ∑ r : Fin k, p₀ r * Real.exp (u τ r) :=
        funext fun τ ↦ by simp only [x, dite_eq_left hi, j, simplexExpVec]
      have hu_deriv : ∀ r : Fin k, HasDerivAt (fun τ ↦ u τ r) ((v (u t)) r) t := fun r ↦
        (PiLp.proj 2 (fun _ : Fin k ↦ ℝ) r).hasFDerivAt.comp_hasDerivAt t
          (TauCeti.hasDerivAt_flowOfLipschitz hv 0 t)
      have hexp_term : ∀ r : Fin k, HasDerivAt (fun τ ↦ p₀ r * Real.exp (u τ r))
          (p₀ r * Real.exp (u t r) * (v (u t)) r) t := fun r ↦ by
        simpa [mul_assoc] using ((hu_deriv r).exp).const_mul (p₀ r)
      have hden_pos : 0 < ∑ r : Fin k, p₀ r * Real.exp (u t r) :=
        Finset.sum_pos (fun r _ ↦ mul_pos (hp₀_pos r) (Real.exp_pos _))
          (Finset.univ_nonempty_iff.mpr ⟨j⟩)
      rw [hxt_eq]
      refine ((hexp_term j).div (HasDerivAt.fun_sum fun r _ ↦ hexp_term r)
        hden_pos.ne').congr_deriv ?_
      have hv_eq : ∀ r : Fin k, (v (u t)) r = (M *ᵥ x t) (e.symm r).1 := fun r ↦ by
        have h1 : (v (u t)) r = ∑ s : Fin k, M_S r s * simplexExpVec p₀ (u t) s := rfl
        have h2 : ∑ s : Fin k, M_S r s * simplexExpVec p₀ (u t) s =
            ∑ w : ↥S, M (e.symm r).1 w.1 * x t w.1 :=
          Fintype.sum_equiv e.symm _ _ fun s ↦ by
            simp [M_S, x, dite_eq_left (e.symm s).2, e.apply_symm_apply s]
        rw [h1, h2, Finset.sum_coe_sort S (fun w ↦ M (e.symm r).1 w * x t w)]
        exact Finset.sum_subset (Finset.subset_univ S) fun w _ hwS ↦ by simp [x, hwS]
      have hquad_eq :
          ∑ r : Fin k, simplexExpVec p₀ (u t) r * (v (u t)) r = quadFormObj M (x t) := by
        have h1 : ∑ r : Fin k, simplexExpVec p₀ (u t) r * (v (u t)) r =
            ∑ w : ↥S, x t w.1 * (M *ᵥ x t) w.1 :=
          Fintype.sum_equiv e.symm _ _ fun r ↦ by
            simp [x, dite_eq_left (e.symm r).2, e.apply_symm_apply r, hv_eq r]
        rw [h1, Finset.sum_coe_sort S (fun w ↦ x t w * (M *ᵥ x t) w)]
        exact Finset.sum_subset (Finset.subset_univ S) fun w _ hwS ↦ by simp [x, hwS]
      set D0 : ℝ := ∑ r : Fin k, p₀ r * Real.exp (u t r)
      have hD0_ne : D0 ≠ 0 := hden_pos.ne'
      have hsum_split :
          ∑ r : Fin k, p₀ r * Real.exp (u t r) * (v (u t)) r = D0 * quadFormObj M (x t) := by
        have hnum : (∑ r : Fin k, p₀ r * Real.exp (u t r) * (v (u t)) r) / D0 =
            quadFormObj M (x t) := by
          rw [Finset.sum_div, ← hquad_eq]
          exact Finset.sum_congr rfl fun r _ ↦ by
            change p₀ r * Real.exp (u t r) * (v (u t)) r / D0 =
              p₀ r * Real.exp (u t r) / D0 * (v (u t)) r
            ring
        rw [← hnum]; field_simp [hD0_ne]
      have hxt_i_eq : x t i = p₀ j * Real.exp (u t j) / D0 := congrFun hxt_eq t
      have hv_j_eq : (v (u t)) j = (M *ᵥ x t) i := by rw [hv_eq j, hi_eq]
      rw [replicatorField_apply, hxt_i_eq, ← hv_j_eq]
      change (p₀ j * Real.exp (u t j) * (v (u t)) j * D0 -
          p₀ j * Real.exp (u t j) * ∑ r : Fin k, p₀ r * Real.exp (u t r) * (v (u t)) r) /
          D0 ^ 2 = p₀ j * Real.exp (u t j) / D0 * ((v (u t)) j - quadFormObj M (x t))
      rw [hsum_split]; field_simp [hD0_ne]
    · have hx_zero : (fun τ ↦ x τ i) = fun _ ↦ 0 := funext fun τ ↦ dite_eq_right hi
      have hr0 : replicatorField M (x t) i = 0 := by simp [x, hi]
      rw [hx_zero, hr0]; exact hasDerivAt_const t 0

/-- **Global replicator trajectory existence for `msMatrix G c`**: for any initial point
`x₀ ∈ stdSimplexVec V`, there exists a global replicator trajectory `x : ℝ → V → ℝ` on `Set.univ`
for `msMatrix G c` with `x 0 = x₀`. -/
theorem exists_replicatorTrajectory_of_mem_stdSimplexVec {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {c : ℝ} {x₀ : V → ℝ}
    (hx₀ : x₀ ∈ stdSimplexVec V) :
    ∃ x : ℝ → V → ℝ, x 0 = x₀ ∧ IsReplicatorTrajectory (msMatrix G c) x Set.univ :=
  exists_replicatorTrajectory_matrix_of_mem_stdSimplexVec (msMatrix G c) hx₀

/-- **Joint non-vacuity witness for Theorem 7**: on `⊤ : SimpleGraph (Fin 2)` at `c = 0` starting
from `x₀ = ![1 / 4, 3 / 4] ∈ simplexRelInt Finset.univ`, there exists a global non-stationary
replicator trajectory `x` with `x 0 = x₀` satisfying strict monotonicity of `msObj` and convergence
to a KKT point `z ∈ kktSet (⊤ : SimpleGraph (Fin 2)) 0`. -/
theorem replicator_solver_witness :
    let G : SimpleGraph (Fin 2) := ⊤
    let x₀ : Fin 2 → ℝ := ![1 / 4, 3 / 4]
    ∃ x : ℝ → Fin 2 → ℝ,
      x 0 = x₀ ∧
      x₀ ∈ simplexRelInt (Finset.univ : Finset (Fin 2)) ∧
      IsReplicatorTrajectory (msMatrix G 0) x Set.univ ∧
      ¬ IsStationaryTrajectory x (Set.Ici 0) ∧
      StrictMonoOn (fun t ↦ msObj G 0 (x t)) (Set.Ici 0) ∧
      ∃ z : Fin 2 → ℝ, Filter.Tendsto x Filter.atTop (𝓝 z) ∧ z ∈ gkktSet G 0 ∧
        z ∈ kktSet G 0 := by
  intro G x₀
  have hx₀_std : x₀ ∈ stdSimplexVec (Fin 2) := mem_stdSimplexVec_iff.mpr
    ⟨fun i ↦ by fin_cases i <;> norm_num [x₀], by simp [Fin.sum_univ_two, x₀]; norm_num⟩
  have hx₀_rel : x₀ ∈ simplexRelInt (Finset.univ : Finset (Fin 2)) :=
    mem_simplexRelInt_univ_iff.mpr ⟨hx₀_std, fun i ↦ by fin_cases i <;> norm_num [x₀]⟩
  have hx₀_not_gkkt : x₀ ∉ gkktSet G 0 := fun hmem ↦ by
    have hmul := (mem_gkktSet_iff_of_mem_stdSimplexVec G hx₀_std).mp hmem
    have hm0 := hmul 0 (by rw [mem_suppFinset_iff]; norm_num [x₀])
    have hm1 := hmul 1 (by rw [mem_suppFinset_iff]; norm_num [x₀])
    have hval0 : (msMatrix G 0 *ᵥ x₀) 0 = 3 / 4 := by
      simp [G, Matrix.mulVec, dotProduct, Fin.sum_univ_two, msMatrix_apply, x₀]
    have hval1 : (msMatrix G 0 *ᵥ x₀) 1 = 1 / 4 := by
      simp [G, Matrix.mulVec, dotProduct, Fin.sum_univ_two, msMatrix_apply, x₀]
    linarith
  obtain ⟨x, hx0, hx_traj⟩ := exists_replicatorTrajectory_of_mem_stdSimplexVec G hx₀_std
  have hnstat : ¬ IsStationaryTrajectory x (Set.Ici 0) := by
    rintro ⟨z, hz⟩
    have hx_eq_z : x 0 = z := hz 0 (Set.mem_Ici.mpr le_rfl)
    have hderiv0 : ∀ i : Fin 2, HasDerivWithinAt (fun τ ↦ x τ i) 0 (Set.Ici 0) 0 := fun i ↦
      (hasDerivWithinAt_const (0 : ℝ) (Set.Ici 0) (z i)).congr
        (fun τ hτ ↦ congrFun (hz τ hτ) i) (congrFun hx_eq_z i)
    have hfield0 : replicatorField (msMatrix G 0) (x 0) = 0 := by
      ext i
      have hd1 := (hx_traj.2 0 (Set.mem_univ 0) i).hasDerivWithinAt (s := Set.Ici 0)
      exact (hd1.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
        ((hderiv0 i).derivWithin (uniqueDiffWithinAt_Ici 0))
    rw [hx0, replicatorField_msMatrix_eq_zero_iff G hx₀_std] at hfield0
    exact hx₀_not_gkkt hfield0
  obtain ⟨hmono, z, hz_lim, hz_gkkt, hz_kkt⟩ :=
    replicator_solver_spec G (hx_traj.mono (Set.subset_univ _)) hnstat
  exact ⟨x, hx0, hx₀_rel, hx_traj, hnstat, hmono, z, hz_lim, hz_gkkt, hz_kkt (by rwa [hx0])⟩

end GlobalExistenceAndWitness

end Papers.arxiv_2305_08519
