module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicola Mimmo, Matteo Zanzi,
   "High-Performance Motorbike Lean Angle Estimation", arXiv:2302.06265,
   https://arxiv.org/abs/2302.06265. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2302_06265.PreFilter
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Set.Card

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Piecewise-Quadratic GNSS Reconstructor, Lap Counters, and Continuity of $\hat{\chi}(t)$

Lean 4 formalization of the piecewise-quadratic GNSS velocity/acceleration reconstructor
`\eqref{eq:hat_v_vdot}`, the negative-real-axis trigger sets $\mathcal{T}^\pm$ and lap counters
$N_+(t), N_-(t)$ (`\eqref{eq:LapCounter}`), two counterexamples refuting the literal unguarded
global $C^1$ claim of Lemma 2 (`\label{lemma:ContinuityHatChi}`), and the repaired $C^1$
continuity theorems wired directly to `lapCountPlus` and `lapCountMinus` from Nicola Mimmo and
Matteo Zanzi, *High-Performance Motorbike Lean Angle Estimation* (`arXiv:2302.06265`).

## Main declarations

- **Piecewise-quadratic GNSS reconstructor (`\eqref{eq:hat_v_vdot}`)**:
  `Papers.«arxiv-2302.06265».gnssReconstructVel`,
  `Papers.«arxiv-2302.06265».gnssReconstructVelDot`,
  `Papers.«arxiv-2302.06265».gnssReconstructVel_apply_eq_gnssPoly`,
  `Papers.«arxiv-2302.06265».hasDerivAt_gnssReconstructVel`,
  `Papers.«arxiv-2302.06265».contDiffOn_gnssReconstructVel`.
- **Negative-real-axis trigger sets $\mathcal{T}^\pm$ and lap counters $N_+, N_-$**:
  `Papers.«arxiv-2302.06265».lapTriggerPlus`, `Papers.«arxiv-2302.06265».lapTriggerMinus`,
  `Papers.«arxiv-2302.06265».lapCountPlus`, `Papers.«arxiv-2302.06265».lapCountMinus`,
  `Papers.«arxiv-2302.06265».finite_lapTriggers_on_Icc`,
  `Papers.«arxiv-2302.06265».finite_lapTriggers_gnssReconstructVel`.
- **Literal Lemma 2 disproofs & repaired wired $C^1$ theorems**:
  `Papers.«arxiv-2302.06265».not_lemma2_sampleJump`,
  `Papers.«arxiv-2302.06265».not_lemma2_tangentialCrossing`,
  `Papers.«arxiv-2302.06265».contDiffOn_continuousCourse_lapCount_of_finiteTriggers`,
  `Papers.«arxiv-2302.06265».contDiffOn_continuousCourse_lapCount`,
  `Papers.«arxiv-2302.06265».contDiffOn_continuousCourse_gnssReconstructVel_on_interval`.

## Source correspondence

- Section 3.2.1 (`\eqref{eq:hat_v_vdot}`, lines 491–526) & Section 4.1.2 (`\eqref{eq:hatv_hatvdot}`,
  line 715): `gnssReconstructVel`, `gnssReconstructVelDot`, `hasDerivAt_gnssReconstructVel`.
- Section 3.2.2 (`\label{sec:hatchi}`, `\eqref{eq:fchi_new2}`, `Lemma \ref{lemma:ContinuityHatChi}`,
  lines 561–595) & Appendix A.3–A.4 (`\eqref{eq:LapCounter}`, `\label{sec:ProofContinuityHatChi}`,
  lines 1296–1345): `lapTriggerPlus`, `lapTriggerMinus`, `lapCountPlus`, `lapCountMinus`,
  `not_lemma2_sampleJump`, `not_lemma2_tangentialCrossing`,
  `contDiffOn_continuousCourse_lapCount`,
  `contDiffOn_continuousCourse_gnssReconstructVel_on_interval`.

## Formalization Notes

- Section 3.2.2 Lemma 2 (`\label{lemma:ContinuityHatChi}`, lines 561–595) & Appendix A.4
  (lines 1334–1345): literal Lemma 2 states unconditionally that
  $\hat{\chi}(t) = f_\chi(\hat{v}(t), N_+(t), N_-(t)) \in \mathcal{C}^1$ for the piecewise-quadratic
  reconstructor `\eqref{eq:hat_v_vdot}` and `\mathcal{T}^\pm`-triggered lap counters. This fails in
  two ways even when horizontal speed is bounded away from zero: (i) `\hat{v}(t)` generally has
  jump discontinuities at sample instants $t = k\tau$ (`not_lemma2_sampleJump`), and (ii) crossings
  of the negative real axis with $\hat{\dot{v}}_y(t_\star) = 0$ bypass $\mathcal{T}^\pm$ so
  $N_\pm$ never trigger while `atan2` jumps by $2\pi$ (`not_lemma2_tangentialCrossing`). Under
  non-vanishing planar speed, non-degenerate crossings ($\hat{\dot{v}}_y(t_\star) \ne 0$ when
  $\hat{v}_y(t_\star) = 0$, $\hat{v}_x(t_\star) < 0$), and $C^1$ regularity of
  $(\hat{v}_x, \hat{v}_y)$ (e.g., on each open inter-sample interval $(k\tau, (k+1)\tau)$),
  `continuousCourse` wired to `lapCountPlus`/`lapCountMinus` is genuinely $C^1$.
-/

public section

namespace Papers.arxiv_2302_06265

noncomputable section

open scoped Matrix Topology

/-! ### Piecewise-quadratic GNSS velocity and acceleration reconstructor -/

/-- Piecewise-quadratic GNSS velocity reconstructor `\eqref{eq:hat_v_vdot}`:
$\hat{v}(t) = \hat{c}_{2k}(t - k\tau)^2 + \hat{c}_{1k}(t - k\tau) + \hat{c}_{0k}$ with
$k = \lfloor t / \tau \rfloor$. -/
def gnssReconstructVel (τ : ℝ) (cHat : ℤ → Fin 3 × Fin 3 → ℝ) (t : ℝ) : Fin 3 → ℝ :=
  let k : ℤ := Int.floor (t / τ);
  let tTilde : ℝ := t - (k : ℝ) * τ;
  fun j => (gnssBasisMat tTilde *ᵥ cHat k) (0, j)

theorem gnssReconstructVel_def (τ : ℝ) (cHat : ℤ → Fin 3 × Fin 3 → ℝ) (t : ℝ) :
    gnssReconstructVel τ cHat t =
      let k : ℤ := Int.floor (t / τ);
      let tTilde : ℝ := t - (k : ℝ) * τ;
      fun j => (gnssBasisMat tTilde *ᵥ cHat k) (0, j) := by
  unfold gnssReconstructVel; rfl

@[simp]
theorem gnssReconstructVel_apply (τ : ℝ) (cHat : ℤ → Fin 3 × Fin 3 → ℝ) (t : ℝ) (j : Fin 3) :
    gnssReconstructVel τ cHat t j =
      (gnssBasisMat (t - (Int.floor (t / τ) : ℝ) * τ) *ᵥ cHat (Int.floor (t / τ))) (0, j) := by
  unfold gnssReconstructVel; rfl

/-- Piecewise-linear GNSS acceleration reconstructor `\eqref{eq:hat_v_vdot}`:
$\hat{\dot{v}}(t) = 2\hat{c}_{2k}(t - k\tau) + \hat{c}_{1k}$ with $k = \lfloor t / \tau \rfloor$. -/
def gnssReconstructVelDot (τ : ℝ) (cHat : ℤ → Fin 3 × Fin 3 → ℝ) (t : ℝ) : Fin 3 → ℝ :=
  let k : ℤ := Int.floor (t / τ);
  let tTilde : ℝ := t - (k : ℝ) * τ;
  fun j => (gnssBasisMat tTilde *ᵥ cHat k) (1, j)

theorem gnssReconstructVelDot_def (τ : ℝ) (cHat : ℤ → Fin 3 × Fin 3 → ℝ) (t : ℝ) :
    gnssReconstructVelDot τ cHat t =
      let k : ℤ := Int.floor (t / τ);
      let tTilde : ℝ := t - (k : ℝ) * τ;
      fun j => (gnssBasisMat tTilde *ᵥ cHat k) (1, j) := by
  unfold gnssReconstructVelDot; rfl

@[simp]
theorem gnssReconstructVelDot_apply (τ : ℝ) (cHat : ℤ → Fin 3 × Fin 3 → ℝ) (t : ℝ) (j : Fin 3) :
    gnssReconstructVelDot τ cHat t j =
      (gnssBasisMat (t - (Int.floor (t / τ) : ℝ) * τ) *ᵥ cHat (Int.floor (t / τ))) (1, j) := by
  unfold gnssReconstructVelDot; rfl

private lemma basisMat_row0_mulVec (tTilde : ℝ) (c : Fin 3 × Fin 3 → ℝ) (j : Fin 3) :
    (gnssBasisMat tTilde *ᵥ c) (0, j) =
      tTilde ^ 2 * c (0, j) + tTilde * c (1, j) + c (2, j) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three,
    gnssBasisMat_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero]
  fin_cases j <;> simp

private lemma basisMat_row1_mulVec (tTilde : ℝ) (c : Fin 3 × Fin 3 → ℝ) (j : Fin 3) :
    (gnssBasisMat tTilde *ᵥ c) (1, j) =
      2 * tTilde * c (0, j) + c (1, j) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three,
    gnssBasisMat_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero]
  fin_cases j <;> simp

theorem gnssReconstructVel_apply_eq_gnssPoly (τ : ℝ) (cHat : ℤ → Fin 3 × Fin 3 → ℝ) (t : ℝ)
    (j : Fin 3) :
    gnssReconstructVel τ cHat t j =
      gnssPoly (fun i => cHat (Int.floor (t / τ)) (0, i))
        (fun i => cHat (Int.floor (t / τ)) (1, i))
        (fun i => cHat (Int.floor (t / τ)) (2, i)) (t - (Int.floor (t / τ) : ℝ) * τ) j := by
  rw [gnssReconstructVel_apply, basisMat_row0_mulVec, gnssPoly_apply]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]

private lemma floor_div_eq_of_mem_Ico {τ t : ℝ} (hτ : 0 < τ) {k : ℤ}
    (ht : t ∈ Set.Ico ((k : ℝ) * τ) (((k : ℝ) + 1) * τ)) :
    Int.floor (t / τ) = k := by
  rw [Int.floor_eq_iff]
  exact ⟨(le_div_iff₀ hτ).mpr ht.1, (div_lt_iff₀ hτ).mpr ht.2⟩

/-- On each open sample interval $(k\tau, (k+1)\tau)$ ($\tau > 0$), `gnssReconstructVel` is
differentiable with exact derivative `gnssReconstructVelDot`. -/
theorem hasDerivAt_gnssReconstructVel {τ : ℝ} (hτ : 0 < τ) (cHat : ℤ → Fin 3 × Fin 3 → ℝ)
    {k : ℤ} {t : ℝ} (ht : t ∈ Set.Ioo ((k : ℝ) * τ) (((k : ℝ) + 1) * τ)) :
    HasDerivAt (gnssReconstructVel τ cHat) (gnssReconstructVelDot τ cHat t) t := by
  have hk_eq : ∀ s ∈ Set.Ioo ((k : ℝ) * τ) (((k : ℝ) + 1) * τ),
      gnssReconstructVel τ cHat s = fun j =>
        (s - (k : ℝ) * τ) ^ 2 * cHat k (0, j) + (s - (k : ℝ) * τ) * cHat k (1, j) +
          cHat k (2, j) := by
    intro s hs
    ext j
    have hfl := floor_div_eq_of_mem_Ico hτ ⟨hs.1.le, hs.2⟩
    rw [gnssReconstructVel_apply, hfl, basisMat_row0_mulVec]
  have hpi : HasDerivAt (fun s (j : Fin 3) =>
      (s - (k : ℝ) * τ) ^ 2 * cHat k (0, j) + (s - (k : ℝ) * τ) * cHat k (1, j) +
        cHat k (2, j)) (gnssReconstructVelDot τ cHat t) t := by
    rw [hasDerivAt_pi]
    intro j
    have hs_sub : HasDerivAt (fun s : ℝ => s - (k : ℝ) * τ) 1 t :=
      (hasDerivAt_id' t).sub_const ((k : ℝ) * τ)
    have hsq : HasDerivAt (fun s : ℝ => (s - (k : ℝ) * τ) ^ 2) (2 * (t - (k : ℝ) * τ)) t := by
      simpa using hs_sub.fun_pow 2
    have hderiv := ((hsq.mul_const (cHat k (0, j))).add
      (hs_sub.mul_const (cHat k (1, j)))).add (hasDerivAt_const t (cHat k (2, j)))
    refine hderiv.congr_deriv ?_
    have hfl : Int.floor (t / τ) = k := floor_div_eq_of_mem_Ico hτ ⟨ht.1.le, ht.2⟩
    rw [gnssReconstructVelDot_apply, hfl, basisMat_row1_mulVec]
    ring
  exact hpi.congr_of_eventuallyEq
    (Filter.eventuallyEq_iff_exists_mem.mpr ⟨Set.Ioo ((k : ℝ) * τ) (((k : ℝ) + 1) * τ),
      isOpen_Ioo.mem_nhds ht, hk_eq⟩)

/-- Each component of `gnssReconstructVel` is $C^1$ (in fact polynomial) on every open sample
interval $(k\tau, (k+1)\tau)$ for $\tau > 0$. -/
theorem contDiffOn_gnssReconstructVel {τ : ℝ} (hτ : 0 < τ) (cHat : ℤ → Fin 3 × Fin 3 → ℝ)
    (k : ℤ) (j : Fin 3) :
    ContDiffOn ℝ 1 (fun t => gnssReconstructVel τ cHat t j)
      (Set.Ioo ((k : ℝ) * τ) (((k : ℝ) + 1) * τ)) := by
  have hpoly : ContDiffOn ℝ 1 (fun s : ℝ =>
      (s - (k : ℝ) * τ) ^ 2 * cHat k (0, j) + (s - (k : ℝ) * τ) * cHat k (1, j) +
        cHat k (2, j)) (Set.Ioo ((k : ℝ) * τ) (((k : ℝ) + 1) * τ)) := by
    fun_prop
  refine hpoly.congr fun s hs => ?_
  have hfl := floor_div_eq_of_mem_Ico hτ ⟨hs.1.le, hs.2⟩
  rw [gnssReconstructVel_apply, hfl, basisMat_row0_mulVec]

/-! ### Negative-real-axis trigger sets and lap counters (`\eqref{eq:LapCounter}`) -/

/-- Downward negative-real-axis crossing trigger set
$\mathcal{T}^+ = \{t \ge 0 \mid v_y(t) = 0,\; \dot{v}_y(t) < 0,\; v_x(t) < 0\}$ (Appendix A.3). -/
def lapTriggerPlus (vx vy vyDot : ℝ → ℝ) : Set ℝ :=
  {t | 0 ≤ t ∧ vy t = 0 ∧ vyDot t < 0 ∧ vx t < 0}

@[simp]
theorem lapTriggerPlus_mem (vx vy vyDot : ℝ → ℝ) (t : ℝ) :
    t ∈ lapTriggerPlus vx vy vyDot ↔ 0 ≤ t ∧ vy t = 0 ∧ vyDot t < 0 ∧ vx t < 0 :=
  Iff.rfl

/-- Upward negative-real-axis crossing trigger set
$\mathcal{T}^- = \{t \ge 0 \mid v_y(t) = 0,\; \dot{v}_y(t) > 0,\; v_x(t) < 0\}$ (Appendix A.3). -/
def lapTriggerMinus (vx vy vyDot : ℝ → ℝ) : Set ℝ :=
  {t | 0 ≤ t ∧ vy t = 0 ∧ 0 < vyDot t ∧ vx t < 0}

@[simp]
theorem lapTriggerMinus_mem (vx vy vyDot : ℝ → ℝ) (t : ℝ) :
    t ∈ lapTriggerMinus vx vy vyDot ↔ 0 ≤ t ∧ vy t = 0 ∧ 0 < vyDot t ∧ vx t < 0 :=
  Iff.rfl

theorem disjoint_lapTriggerPlus_lapTriggerMinus (vx vy vyDot : ℝ → ℝ) :
    Disjoint (lapTriggerPlus vx vy vyDot) (lapTriggerMinus vx vy vyDot) :=
  Set.disjoint_left.mpr fun _ h1 h2 => lt_asymm h1.2.2.1 h2.2.2.1

/-- Lap counter $N_+(t)$ counting downward negative-real-axis crossings in $[0, t) \cap
\mathcal{T}^+$. (Because `Complex.arg ⟨v_x, 0⟩ = +π` at $v_y = 0, v_x < 0$, the $+2\pi$ increment
takes effect for $t > t_\star$.) -/
def lapCountPlus (vx vy vyDot : ℝ → ℝ) (t : ℝ) : ℕ :=
  ({s ∈ lapTriggerPlus vx vy vyDot | s < t}).ncard

theorem lapCountPlus_def (vx vy vyDot : ℝ → ℝ) (t : ℝ) :
    lapCountPlus vx vy vyDot t = ({s ∈ lapTriggerPlus vx vy vyDot | s < t}).ncard := by
  unfold lapCountPlus; rfl

/-- Lap counter $N_-(t)$ counting upward negative-real-axis crossings in $[0, t] \cap
\mathcal{T}^-$. (Because `Complex.arg ⟨v_x, 0⟩ = +π` at $v_y = 0, v_x < 0$, the $-2\pi$ increment
takes effect starting at $t \ge t_\star$ so $+π - 2π = -π$ matches the left limit.) -/
def lapCountMinus (vx vy vyDot : ℝ → ℝ) (t : ℝ) : ℕ :=
  ({s ∈ lapTriggerMinus vx vy vyDot | s ≤ t}).ncard

theorem lapCountMinus_def (vx vy vyDot : ℝ → ℝ) (t : ℝ) :
    lapCountMinus vx vy vyDot t = ({s ∈ lapTriggerMinus vx vy vyDot | s ≤ t}).ncard := by
  unfold lapCountMinus; rfl

/-- Finiteness of $\mathcal{T}^\pm \cap [a, b]$ for any $C^1$ planar trajectory with
non-vanishing horizontal velocity $(v_x, v_y) \ne (0, 0)$ and non-degenerate negative-real-axis
crossings ($v_y(t) = 0 \wedge v_x(t) < 0 \implies \dot{v}_y(t) \ne 0$). -/
theorem finite_lapTriggers_on_Icc {a b : ℝ} {vx vy vyDot : ℝ → ℝ}
    (hvx : ContinuousOn vx (Set.Icc a b)) (_hvy : ContinuousOn vy (Set.Icc a b))
    (hderiv : ∀ t ∈ Set.Icc a b, HasDerivAt vy (vyDot t) t)
    (hnz : ∀ t ∈ Set.Icc a b, vx t ≠ 0 ∨ vy t ≠ 0)
    (hcross : ∀ t ∈ Set.Icc a b, vy t = 0 → vx t < 0 → vyDot t ≠ 0) :
    (lapTriggerPlus vx vy vyDot ∩ Set.Icc a b).Finite ∧
      (lapTriggerMinus vx vy vyDot ∩ Set.Icc a b).Finite := by
  let Z : Set ℝ := {t ∈ Set.Icc a b | vy t = 0 ∧ vx t < 0}
  have hZ_fin : Z.Finite := by
    by_contra hinf
    obtain ⟨t₀, ht₀, hacc⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf isCompact_Icc
      (fun _ ht => ht.1)
    have hfq : ∃ᶠ y in 𝓝 t₀, y ≠ t₀ ∧ y ∈ Z := accPt_iff_frequently.mp hacc
    have hvy0 : vy t₀ = 0 := by
      by_contra hne
      have hev : ∀ᶠ y in 𝓝 t₀, vy y ≠ 0 :=
        (hderiv t₀ ht₀).continuousAt.eventually_ne hne
      rcases (hfq.and_eventually hev).exists with ⟨y, ⟨_, hyZ⟩, hy_ne⟩
      exact hy_ne hyZ.2.1
    have hvx_le : vx t₀ ≤ 0 := by
      by_contra hgt
      rw [not_le] at hgt
      have hev_within : ∀ᶠ y in 𝓝[Set.Icc a b] t₀, 0 < vx y :=
        (hvx t₀ ht₀).eventually (Ioi_mem_nhds hgt)
      rw [eventually_nhdsWithin_iff] at hev_within
      rcases (hfq.and_eventually hev_within).exists with ⟨y, ⟨_, hyZ⟩, hy_pos⟩
      exact lt_asymm (hy_pos hyZ.1) hyZ.2.2
    have hvx_neg : vx t₀ < 0 := lt_of_le_of_ne hvx_le ((hnz t₀ ht₀).resolve_right (by simp [hvy0]))
    have hdot_ne : vyDot t₀ ≠ 0 := hcross t₀ ht₀ hvy0 hvx_neg
    have hslope : Filter.Tendsto (slope vy t₀) (𝓝[≠] t₀) (𝓝 (vyDot t₀)) :=
      hasDerivAt_iff_tendsto_slope.mp (hderiv t₀ ht₀)
    have hev_slope : ∀ᶠ y in 𝓝[≠] t₀, slope vy t₀ y ≠ 0 := hslope.eventually_ne hdot_ne
    rw [eventually_nhdsWithin_iff] at hev_slope
    rcases (hfq.and_eventually hev_slope).exists with ⟨y, ⟨hy_ne, hyZ⟩, hy_slope⟩
    apply hy_slope hy_ne
    simp [slope, hyZ.2.1, hvy0]
  refine ⟨hZ_fin.subset ?_, hZ_fin.subset ?_⟩
  · intro t ht; exact ⟨ht.2, ht.1.2.1, ht.1.2.2.2⟩
  · intro t ht; exact ⟨ht.2, ht.1.2.1, ht.1.2.2.2⟩

private lemma finite_quadratic_roots (a₂ a₁ a₀ : ℝ) (hne : a₂ ≠ 0 ∨ a₁ ≠ 0 ∨ a₀ ≠ 0) :
    {x : ℝ | a₂ * x ^ 2 + a₁ * x + a₀ = 0}.Finite := by
  by_cases ha₂ : a₂ = 0
  · subst ha₂
    by_cases ha₁ : a₁ = 0
    · subst ha₁
      have ha₀ : a₀ ≠ 0 := by
        rcases hne with h | h | h
        · exact absurd rfl h
        · exact absurd rfl h
        · exact h
      have hsub : {x : ℝ | 0 * x ^ 2 + 0 * x + a₀ = 0} = ∅ := by
        ext x; simp [ha₀]
      rw [hsub]; exact Set.finite_empty
    · have hsub : {x : ℝ | 0 * x ^ 2 + a₁ * x + a₀ = 0} ⊆ {-a₀ / a₁} := fun x hx => by
        rw [Set.mem_ofPred_eq] at hx
        simp only [zero_mul, zero_add] at hx
        rw [Set.mem_singleton_iff, eq_div_iff ha₁]
        linarith
      exact (Set.finite_singleton (-a₀ / a₁)).subset hsub
  · let disc : ℝ := a₁ ^ 2 - 4 * a₂ * a₀
    by_cases hdisc : disc < 0
    · have hsub : {x : ℝ | a₂ * x ^ 2 + a₁ * x + a₀ = 0} = ∅ := by
        ext x
        rw [Set.mem_ofPred_eq]
        simp only [Set.mem_empty_iff_false, iff_false]
        intro hx
        have hsq : (2 * a₂ * x + a₁) ^ 2 = disc := by dsimp [disc]; linear_combination 4 * a₂ * hx
        linarith [sq_nonneg (2 * a₂ * x + a₁)]
      rw [hsub]; exact Set.finite_empty
    · rw [not_lt] at hdisc
      let r₁ : ℝ := (Real.sqrt disc - a₁) / (2 * a₂)
      let r₂ : ℝ := (-Real.sqrt disc - a₁) / (2 * a₂)
      have hsub : {x : ℝ | a₂ * x ^ 2 + a₁ * x + a₀ = 0} ⊆ {r₁, r₂} := fun x hx => by
        rw [Set.mem_ofPred_eq] at hx
        have hsq : (2 * a₂ * x + a₁) ^ 2 = (Real.sqrt disc) ^ 2 := by
          rw [Real.sq_sqrt hdisc]; dsimp [disc]; linear_combination 4 * a₂ * hx
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
        · left; dsimp [r₁]; rw [eq_div_iff (mul_ne_zero two_ne_zero ha₂)]; linarith
        · right; rw [Set.mem_singleton_iff]
          dsimp [r₂]; rw [eq_div_iff (mul_ne_zero two_ne_zero ha₂)]; linarith
      exact ((Set.finite_singleton r₂).insert r₁).subset hsub

/-- Unconditional trigger-set finiteness on every bounded interval $(-\infty, b]$ for the
piecewise-quadratic GNSS reconstructor `\eqref{eq:hat_v_vdot}` ($\tau > 0$): on each sample
window $[m\tau, (m+1)\tau)$, $\hat{v}_y$ either vanishes identically (forcing $\hat{\dot{v}}_y = 0$,
hence zero triggers) or has at most two roots. -/
theorem finite_lapTriggers_gnssReconstructVel {τ : ℝ} (hτ : 0 < τ)
    (cHat : ℤ → Fin 3 × Fin 3 → ℝ) (b : ℝ) :
    let vx := fun t => gnssReconstructVel τ cHat t 0
    let vy := fun t => gnssReconstructVel τ cHat t 1
    let vyDot := fun t => gnssReconstructVelDot τ cHat t 1
    (lapTriggerPlus vx vy vyDot ∩ Set.Iic b).Finite ∧
      (lapTriggerMinus vx vy vyDot ∩ Set.Iic b).Finite := by
  intro vx vy vyDot
  have hIco_fin : ∀ m : ℕ,
      {t ∈ Set.Ico ((m : ℝ) * τ) (((m : ℝ) + 1) * τ) | vy t = 0 ∧ vyDot t ≠ 0}.Finite := by
    intro m
    let a₂ := cHat m (0, 1)
    let a₁ := cHat m (1, 1)
    let a₀ := cHat m (2, 1)
    by_cases hzero : a₂ = 0 ∧ a₁ = 0 ∧ a₀ = 0
    · have hemp : {t ∈ Set.Ico ((m : ℝ) * τ) (((m : ℝ) + 1) * τ) |
          vy t = 0 ∧ vyDot t ≠ 0} = ∅ := by
        ext t
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨ht, _, hdot⟩
        have hfl := floor_div_eq_of_mem_Ico hτ (k := (m : ℤ)) (by simpa using ht)
        apply hdot
        simp [vyDot, gnssReconstructVelDot_apply, hfl, basisMat_row1_mulVec, a₂, a₁, hzero.1,
          hzero.2.1]
      rw [hemp]; exact Set.finite_empty
    · have hne : a₂ ≠ 0 ∨ a₁ ≠ 0 ∨ a₀ ≠ 0 := by
        by_contra hall; push Not at hall; exact hzero hall
      have hroots : {x : ℝ | a₂ * x ^ 2 + a₁ * x + a₀ = 0}.Finite :=
        finite_quadratic_roots a₂ a₁ a₀ hne
      have himg : ((fun x => x + (m : ℝ) * τ) ''
          {x : ℝ | a₂ * x ^ 2 + a₁ * x + a₀ = 0}).Finite := hroots.image _
      refine himg.subset fun t ⟨ht, hvy0, _⟩ => ?_
      have hfl := floor_div_eq_of_mem_Ico hτ (k := (m : ℤ)) (by simpa using ht)
      refine ⟨t - (m : ℝ) * τ, ?_, sub_add_cancel _ _⟩
      simp only [vy, gnssReconstructVel_apply, hfl, basisMat_row0_mulVec] at hvy0
      push_cast at hvy0
      simp only [Set.mem_ofPred_eq]
      dsimp only [a₂, a₁, a₀]
      rw [← hvy0]
      ring
  let N : ℕ := Nat.floor (max 0 b / τ) + 1
  have hcover : ∀ {t : ℝ}, 0 ≤ t → t ≤ b →
      ∃ m ∈ Finset.range N, t ∈ Set.Ico ((m : ℝ) * τ) (((m : ℝ) + 1) * τ) := by
    intro t ht0 htb
    have htτ : 0 ≤ t / τ := div_nonneg ht0 hτ.le
    let m : ℕ := Nat.floor (t / τ)
    have hm_lt : m < N := by
      dsimp [m, N]
      have hle : Nat.floor (t / τ) ≤ Nat.floor (max 0 b / τ) :=
        Nat.floor_mono (div_le_div_of_nonneg_right (htb.trans (le_max_right _ _)) hτ.le)
      omega
    refine ⟨m, Finset.mem_range.mpr hm_lt, ?_⟩
    exact ⟨(le_div_iff₀ hτ).mp (Nat.floor_le htτ), (div_lt_iff₀ hτ).mp (Nat.lt_floor_add_one _)⟩
  have hU_fin : (⋃ m ∈ (Finset.range N : Set ℕ),
      {t ∈ Set.Ico ((m : ℝ) * τ) (((m : ℝ) + 1) * τ) | vy t = 0 ∧ vyDot t ≠ 0}).Finite :=
    (Finset.finite_toSet _).biUnion fun m _ => hIco_fin m
  refine ⟨hU_fin.subset ?_, hU_fin.subset ?_⟩
  · intro t ⟨htT, htb⟩
    obtain ⟨m, hm, htIco⟩ := hcover htT.1 htb
    exact Set.mem_biUnion hm ⟨htIco, htT.2.1, htT.2.2.1.ne⟩
  · intro t ⟨htT, htb⟩
    obtain ⟨m, hm, htIco⟩ := hcover htT.1 htb
    exact Set.mem_biUnion hm ⟨htIco, htT.2.1, htT.2.2.1.ne'⟩

/-! ### Counterexamples refuting literal Lemma 2 (`\label{lemma:ContinuityHatChi}`) -/

/-- Counterexample 1 to literal Lemma 2 (sample-boundary discontinuity): even when the horizontal
speed $\|\hat{v}_{xy}(t)\|_2 \equiv 1$ satisfies Assumption `hyp:Speed` and $\mathcal{T}^\pm =
\emptyset$ ($N_+ = N_- \equiv 0$), the piecewise-quadratic GNSS reconstructor
`\eqref{eq:hat_v_vdot}` jumps at sample time $t = \tau = 1$, making $\hat{\chi}(t)$ discontinuous
at $t = 1$. -/
theorem not_lemma2_sampleJump :
    let τ : ℝ := 1
    let cHat : ℤ → Fin 3 × Fin 3 → ℝ := fun k p =>
      if k = 0 ∧ p = (2, 0) then 1 else if k = 1 ∧ p = (2, 1) then 1 else 0
    let vHat := gnssReconstructVel τ cHat
    let vDotHat := gnssReconstructVelDot τ cHat
    let vx := fun t => vHat t 0
    let vy := fun t => vHat t 1
    let vyDot := fun t => vDotHat t 1
    let χHat := fun t => continuousCourse (vHat t) (lapCountPlus vx vy vyDot t)
      (lapCountMinus vx vy vyDot t)
    (∀ t ∈ Set.Ico (0 : ℝ) 2, (vHat t 0) ^ 2 + (vHat t 1) ^ 2 = 1) ∧
      lapTriggerPlus vx vy vyDot = ∅ ∧ lapTriggerMinus vx vy vyDot = ∅ ∧
      (∀ t ∈ Set.Ico (0 : ℝ) 1, χHat t = 0) ∧
      (∀ t ∈ Set.Ico (1 : ℝ) 2, χHat t = Real.pi / 2) ∧
      ¬ ContinuousAt χHat 1 ∧ ¬ ContDiffOn ℝ 1 χHat (Set.Ici 0) := by
  intro τ cHat vHat vDotHat vx vy vyDot χHat
  have hv_0 : ∀ t ∈ Set.Ico (0 : ℝ) 1, vHat t = ![1, 0, 0] := fun t ht => by
    have hfl : Int.floor (t / τ) = 0 := floor_div_eq_of_mem_Ico zero_lt_one (k := (0 : ℤ))
      (by simpa [τ] using ht)
    ext j; fin_cases j <;>
      simp [vHat, gnssReconstructVel_apply, hfl, basisMat_row0_mulVec, cHat]
  have hv_1 : ∀ t ∈ Set.Ico (1 : ℝ) 2, vHat t = ![0, 1, 0] := fun t ht => by
    have hfl : Int.floor (t / τ) = 1 := floor_div_eq_of_mem_Ico zero_lt_one (k := (1 : ℤ))
      (by simpa [τ, one_add_one_eq_two] using ht)
    ext j; fin_cases j <;>
      simp [vHat, gnssReconstructVel_apply, hfl, basisMat_row0_mulVec, cHat]
  have hspeed : ∀ t ∈ Set.Ico (0 : ℝ) 2, (vHat t 0) ^ 2 + (vHat t 1) ^ 2 = 1 := fun t ht => by
    rcases lt_or_ge t 1 with ht1 | ht1
    · simp [hv_0 t ⟨ht.1, ht1⟩]
    · simp [hv_1 t ⟨ht1, ht.2⟩]
  have hdot_zero : ∀ t, vyDot t = 0 := fun t => by
    simp [vyDot, vDotHat, gnssReconstructVelDot_apply, basisMat_row1_mulVec, cHat]
  have hTp : lapTriggerPlus vx vy vyDot = ∅ := by
    ext t; simp [hdot_zero t]
  have hTm : lapTriggerMinus vx vy vyDot = ∅ := by
    ext t; simp [hdot_zero t]
  have hNp : ∀ t, lapCountPlus vx vy vyDot t = 0 := fun t => by
    simp [lapCountPlus_def, hTp]
  have hNm : ∀ t, lapCountMinus vx vy vyDot t = 0 := fun t => by
    simp [lapCountMinus_def, hTm]
  have hχ_0 : ∀ t ∈ Set.Ico (0 : ℝ) 1, χHat t = 0 := fun t ht => by
    simp only [χHat, continuousCourse_apply, hNp, hNm, hv_0 t ht, Nat.cast_zero, sub_self, mul_zero,
      add_zero, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h1 : (⟨1, 0⟩ : ℂ) = 1 := rfl
    rw [h1, Complex.arg_one]
  have hχ_1 : ∀ t ∈ Set.Ico (1 : ℝ) 2, χHat t = Real.pi / 2 := fun t ht => by
    simp only [χHat, continuousCourse_apply, hNp, hNm, hv_1 t ht, Nat.cast_zero, sub_self, mul_zero,
      add_zero, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hi : (⟨0, 1⟩ : ℂ) = Complex.I := rfl
    rw [hi, Complex.arg_I]
  have hnot_cont : ¬ ContinuousAt χHat 1 := by
    intro hcont
    have htend : Filter.Tendsto χHat (𝓝[<] 1) (𝓝 (χHat 1)) :=
      hcont.tendsto.mono_left nhdsWithin_le_nhds
    have hev : χHat =ᶠ[𝓝[<] 1] fun _ => (0 : ℝ) := by
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
      exact hχ_0 t ⟨ht.1.le, ht.2⟩
    have hlim0 : Filter.Tendsto χHat (𝓝[<] 1) (𝓝 0) := tendsto_const_nhds.congr' hev.symm
    have heq0 : χHat 1 = 0 := tendsto_nhds_unique htend hlim0
    have hpi2 : χHat 1 = Real.pi / 2 := hχ_1 1 ⟨le_rfl, one_lt_two⟩
    linarith [Real.pi_pos]
  have hnot_cd : ¬ ContDiffOn ℝ 1 χHat (Set.Ici 0) := fun hcd =>
    hnot_cont (hcd.continuousOn.continuousAt (Ici_mem_nhds zero_lt_one))
  exact ⟨hspeed, hTp, hTm, hχ_0, hχ_1, hnot_cont, hnot_cd⟩

/-- Counterexample 2 to literal Lemma 2 (tangential / zero-derivative negative-real-axis crossing):
even on a single reconstructor interval $(0, 2)$ ($\tau = 2$, $v_x \equiv -1$,
$v_y(t) = -(t - 1)^2$) or a globally $C^\infty$ cubic crossing ($v_x \equiv -1$,
$v_y(t) = -(t - 1)^3$), $\dot{v}_y(1) = 0$ prevents $\mathcal{T}^\pm$ from triggering
($\mathcal{T}^+ = \mathcal{T}^- = \emptyset$, $N_+ = N_- \equiv 0$), while $\hat{\chi}(t)$
still jumps across the branch cut at $t = 1$. -/
theorem not_lemma2_tangentialCrossing :
    (let τ : ℝ := 2
     let cHat : ℤ → Fin 3 × Fin 3 → ℝ := fun _ p =>
       if p = (2, 0) then -1 else if p = (0, 1) then -1 else
         if p = (1, 1) then 2 else if p = (2, 1) then -1 else 0
     let vHat := gnssReconstructVel τ cHat
     let vDotHat := gnssReconstructVelDot τ cHat
     let vx := fun t => vHat t 0
     let vy := fun t => vHat t 1
     let vyDot := fun t => vDotHat t 1
     let χHat := fun t => continuousCourse (vHat t) (lapCountPlus vx vy vyDot t)
       (lapCountMinus vx vy vyDot t)
     lapTriggerPlus vx vy vyDot = ∅ ∧ lapTriggerMinus vx vy vyDot = ∅ ∧
       ¬ ContinuousAt χHat 1 ∧ ¬ ContDiffOn ℝ 1 χHat (Set.Ioo 0 2)) ∧
    (let vx : ℝ → ℝ := fun _ => -1
     let vy : ℝ → ℝ := fun t => -(t - 1) ^ 3
     let vyDot : ℝ → ℝ := fun t => -3 * (t - 1) ^ 2
     let χHat := fun t => continuousCourse ![vx t, vy t, 0] (lapCountPlus vx vy vyDot t)
       (lapCountMinus vx vy vyDot t)
     (ContDiff ℝ ⊤ vx ∧ ContDiff ℝ ⊤ vy ∧ ∀ t, HasDerivAt vy (vyDot t) t) ∧
       lapTriggerPlus vx vy vyDot = ∅ ∧ lapTriggerMinus vx vy vyDot = ∅ ∧
       ¬ ContinuousAt χHat 1 ∧ ¬ ContDiffOn ℝ 1 χHat (Set.Ici 0)) := by
  refine ⟨?_, ?_⟩
  · intro τ cHat vHat vDotHat vx vy vyDot χHat
    have hfl_eq : ∀ t ∈ Set.Ico (0 : ℝ) 2, Int.floor (t / τ) = 0 := fun t ht =>
      floor_div_eq_of_mem_Ico two_pos (by simpa [τ] using ht)
    have hvy_quad : ∀ t ∈ Set.Ico (0 : ℝ) 2, vy t = -(t - 1) ^ 2 ∧ vx t = -1 ∧
        vyDot t = -2 * (t - 1) := fun t ht => by
      have hfl := hfl_eq t ht
      refine ⟨?_, ?_, ?_⟩
      · simp [vy, vHat, gnssReconstructVel_apply, hfl, basisMat_row0_mulVec, cHat]; ring
      · simp [vx, vHat, gnssReconstructVel_apply, basisMat_row0_mulVec, cHat]
      · simp [vyDot, vDotHat, gnssReconstructVelDot_apply, hfl, basisMat_row1_mulVec, cHat]; ring
    have hdot_eq0 : ∀ t, 0 ≤ t → vy t = 0 → vyDot t = 0 := fun t _ hvy0 => by
      let k : ℤ := Int.floor (t / τ)
      have hvy_k : vy t = -(t - (k : ℝ) * τ - 1) ^ 2 := by
        simp only [vy, vHat, gnssReconstructVel_apply, basisMat_row0_mulVec, k, cHat]
        norm_num; ring
      have hvyDot_k : vyDot t = -2 * (t - (k : ℝ) * τ - 1) := by
        simp only [vyDot, vDotHat, gnssReconstructVelDot_apply, basisMat_row1_mulVec, k, cHat]
        norm_num; ring
      rw [hvy_k, neg_eq_zero, sq_eq_zero_iff] at hvy0
      rw [hvyDot_k, hvy0, mul_zero]
    have hTp : lapTriggerPlus vx vy vyDot = ∅ := by
      ext t; simp only [lapTriggerPlus_mem, Set.mem_empty_iff_false, iff_false]
      rintro ⟨ht0, hvy0, hlt, _⟩
      exact (hdot_eq0 t ht0 hvy0 ▸ hlt).false
    have hTm : lapTriggerMinus vx vy vyDot = ∅ := by
      ext t; simp only [lapTriggerMinus_mem, Set.mem_empty_iff_false, iff_false]
      rintro ⟨ht0, hvy0, hgt, _⟩
      exact (hdot_eq0 t ht0 hvy0 ▸ hgt).false
    have hNp : ∀ t, lapCountPlus vx vy vyDot t = 0 := fun t => by simp [lapCountPlus_def, hTp]
    have hNm : ∀ t, lapCountMinus vx vy vyDot t = 0 := fun t => by simp [lapCountMinus_def, hTm]
    have hχ1 : χHat 1 = Real.pi := by
      have hval := hvy_quad 1 ⟨zero_le_one, one_lt_two⟩
      have hvx1 : vHat 1 0 = -1 := hval.2.1
      have hvy1 : vHat 1 1 = 0 := by simpa using hval.1
      simp only [χHat, continuousCourse_apply, hNp, hNm, Nat.cast_zero, sub_self, mul_zero,
        add_zero, hvx1, hvy1]
      exact Complex.arg_ofReal_of_neg (by norm_num)
    have hχ_lt0 : ∀ t ∈ Set.Ioo (1 : ℝ) 2, χHat t < 0 := fun t ht => by
      have hval := hvy_quad t ⟨by linarith [ht.1], ht.2⟩
      have hvy_neg : vHat t 1 < 0 := by
        change vy t < 0; rw [hval.1]; exact neg_lt_zero.mpr (sq_pos_of_pos (sub_pos.mpr ht.1))
      simp only [χHat, continuousCourse_apply, hNp, hNm, Nat.cast_zero, sub_self, mul_zero,
        add_zero]
      exact Complex.arg_neg_iff.mpr hvy_neg
    have hnot_cont : ¬ ContinuousAt χHat 1 := by
      intro hcont
      have htend : Filter.Tendsto χHat (𝓝[>] 1) (𝓝 (χHat 1)) :=
        hcont.tendsto.mono_left nhdsWithin_le_nhds
      have hev : ∀ᶠ t in 𝓝[>] 1, χHat t ≤ 0 := by
        filter_upwards [Ioo_mem_nhdsGT one_lt_two] with t ht
        exact (hχ_lt0 t ht).le
      have hle : χHat 1 ≤ 0 := le_of_tendsto htend hev
      linarith [hχ1, Real.pi_pos]
    have hnot_cd : ¬ ContDiffOn ℝ 1 χHat (Set.Ioo 0 2) := fun hcd =>
      hnot_cont (hcd.continuousOn.continuousAt (isOpen_Ioo.mem_nhds ⟨zero_lt_one, one_lt_two⟩))
    exact ⟨hTp, hTm, hnot_cont, hnot_cd⟩
  · intro vx vy vyDot χHat
    have hvx_cd : ContDiff ℝ ⊤ vx := contDiff_const
    have hvy_cd : ContDiff ℝ ⊤ vy := by fun_prop
    have hderiv : ∀ t, HasDerivAt vy (vyDot t) t := fun t => by
      have hs : HasDerivAt (fun s : ℝ => s - 1) 1 t := (hasDerivAt_id' t).sub_const 1
      simpa [vy, vyDot] using ((hs.fun_pow 3).fun_neg).congr_deriv (by ring)
    have hdot0 : ∀ t, vy t = 0 → vyDot t = 0 := fun t hvy0 => by
      dsimp [vy] at hvy0
      rw [neg_eq_zero, pow_eq_zero_iff (by norm_num)] at hvy0
      simp [vyDot, hvy0]
    have hTp : lapTriggerPlus vx vy vyDot = ∅ := by
      ext t; simp only [lapTriggerPlus_mem, Set.mem_empty_iff_false, iff_false]
      rintro ⟨_, hvy0, hlt, _⟩
      exact (hdot0 t hvy0 ▸ hlt).false
    have hTm : lapTriggerMinus vx vy vyDot = ∅ := by
      ext t; simp only [lapTriggerMinus_mem, Set.mem_empty_iff_false, iff_false]
      rintro ⟨_, hvy0, hgt, _⟩
      exact (hdot0 t hvy0 ▸ hgt).false
    have hNp : ∀ t, lapCountPlus vx vy vyDot t = 0 := fun t => by simp [lapCountPlus_def, hTp]
    have hNm : ∀ t, lapCountMinus vx vy vyDot t = 0 := fun t => by simp [lapCountMinus_def, hTm]
    have hχ1 : χHat 1 = Real.pi := by
      simp only [χHat, continuousCourse_apply, hNp, hNm, Nat.cast_zero, sub_self, mul_zero,
        add_zero, Matrix.cons_val_zero, Matrix.cons_val_one, vx, vy]
      norm_num
      exact Complex.arg_ofReal_of_neg (by norm_num)
    have hχ_lt0 : ∀ t > (1 : ℝ), χHat t < 0 := fun t ht => by
      have hvy_neg : vy t < 0 := neg_lt_zero.mpr (pow_pos (sub_pos.mpr ht) 3)
      simp only [χHat, continuousCourse_apply, hNp, hNm, Nat.cast_zero, sub_self, mul_zero,
        add_zero, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact Complex.arg_neg_iff.mpr hvy_neg
    have hnot_cont : ¬ ContinuousAt χHat 1 := by
      intro hcont
      have htend : Filter.Tendsto χHat (𝓝[>] 1) (𝓝 (χHat 1)) :=
        hcont.tendsto.mono_left nhdsWithin_le_nhds
      have hev : ∀ᶠ t in 𝓝[>] 1, χHat t ≤ 0 := by
        filter_upwards [self_mem_nhdsWithin] with t ht
        exact (hχ_lt0 t ht).le
      have hle : χHat 1 ≤ 0 := le_of_tendsto htend hev
      linarith [hχ1, Real.pi_pos]
    have hnot_cd : ¬ ContDiffOn ℝ 1 χHat (Set.Ici 0) := fun hcd =>
      hnot_cont (hcd.continuousOn.continuousAt (Ici_mem_nhds zero_lt_one))
    exact ⟨⟨hvx_cd, hvy_cd, hderiv⟩, hTp, hTm, hnot_cont, hnot_cd⟩

/-! ### Wired $C^1$ continuity with the actual $\mathcal{T}^\pm$ lap counters -/

private lemma exists_ball_avoiding_finite {F : Set ℝ} (hF : F.Finite) (tStar : ℝ) :
    ∃ ε > 0, ∀ s ∈ Metric.ball tStar ε, s ∈ F → s = tStar := by
  have hF' : (F \ {tStar}).Finite := hF.subset Set.sdiff_subset
  have hmem : (F \ {tStar})ᶜ ∈ 𝓝 tStar := hF'.isClosed.isOpen_compl.mem_nhds (by simp)
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp hmem
  refine ⟨ε, hε, fun s hs hF_s => ?_⟩
  by_contra hne
  exact (hsub hs) ⟨hF_s, hne⟩

private lemma exists_ball_sign_change_of_neg {f : ℝ → ℝ} {f' tStar : ℝ}
    (hd : HasDerivAt f f' tStar) (hf0 : f tStar = 0) (hf' : f' < 0) :
    ∃ ε > 0, (∀ t ∈ Set.Ioo (tStar - ε) tStar, 0 < f t) ∧
      (∀ t ∈ Set.Ioo tStar (tStar + ε), f t < 0) := by
  have hslope : Filter.Tendsto (slope f tStar) (𝓝[≠] tStar) (𝓝 f') :=
    hasDerivAt_iff_tendsto_slope.mp hd
  have hev : ∀ᶠ t in 𝓝[≠] tStar, slope f tStar t < 0 := hslope.eventually (Iio_mem_nhds hf')
  rw [eventually_nhdsWithin_iff] at hev
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp hev
  refine ⟨ε, hε, fun t ht => ?_, fun t ht => ?_⟩
  · have hball : t ∈ Metric.ball tStar ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith [ht.2])]; linarith [ht.1]
    have hlt := hsub hball ht.2.ne
    rw [slope_def_field, hf0, sub_zero] at hlt
    have hden : t - tStar < 0 := sub_neg.mpr ht.2
    by_contra hle; push Not at hle
    exact hlt.not_ge (div_nonneg_of_nonpos hle hden.le)
  · have hball : t ∈ Metric.ball tStar ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith [ht.1])]; linarith [ht.2]
    have hlt := hsub hball ht.1.ne'
    rw [slope_def_field, hf0, sub_zero] at hlt
    have hden : 0 < t - tStar := sub_pos.mpr ht.1
    by_contra hle; push Not at hle
    exact hlt.not_ge (div_nonneg hle hden.le)

private lemma exists_ball_sign_change_of_pos {f : ℝ → ℝ} {f' tStar : ℝ}
    (hd : HasDerivAt f f' tStar) (hf0 : f tStar = 0) (hf' : 0 < f') :
    ∃ ε > 0, (∀ t ∈ Set.Ioo (tStar - ε) tStar, f t < 0) ∧
      (∀ t ∈ Set.Ioo tStar (tStar + ε), 0 < f t) := by
  obtain ⟨ε, hε, hpos, hneg⟩ :=
    exists_ball_sign_change_of_neg hd.neg (by simp [hf0]) (neg_lt_zero.mpr hf')
  exact ⟨ε, hε, fun t ht => neg_pos.mp (hpos t ht), fun t ht => neg_lt_zero.mp (hneg t ht)⟩

private lemma lapCountPlus_eq_const_on {vx vy vyDot : ℝ → ℝ} {a b : ℝ}
    (havoid : ∀ s ∈ Set.Ioo a b, s ∉ lapTriggerPlus vx vy vyDot) :
    ∀ t ∈ Set.Ioo a b,
      lapCountPlus vx vy vyDot t = ({s ∈ lapTriggerPlus vx vy vyDot | s ≤ a}).ncard := by
  intro t ht
  rw [lapCountPlus_def]
  congr 1
  ext s
  simp only [Set.mem_ofPred_eq]
  refine ⟨fun ⟨hs, hst⟩ => ⟨hs, ?_⟩, fun ⟨hs, hsa⟩ => ⟨hs, hsa.trans_lt ht.1⟩⟩
  by_contra hgt
  rw [not_le] at hgt
  exact havoid s ⟨hgt, hst.trans ht.2⟩ hs

private lemma lapCountMinus_eq_const_on {vx vy vyDot : ℝ → ℝ} {a b : ℝ}
    (havoid : ∀ s ∈ Set.Ioo a b, s ∉ lapTriggerMinus vx vy vyDot) :
    ∀ t ∈ Set.Ioo a b,
      lapCountMinus vx vy vyDot t = ({s ∈ lapTriggerMinus vx vy vyDot | s ≤ a}).ncard := by
  intro t ht
  rw [lapCountMinus_def]
  congr 1
  ext s
  simp only [Set.mem_ofPred_eq]
  refine ⟨fun ⟨hs, hst⟩ => ⟨hs, ?_⟩, fun ⟨hs, hsa⟩ => ⟨hs, hsa.trans ht.1.le⟩⟩
  by_contra hgt
  rw [not_le] at hgt
  exact havoid s ⟨hgt, hst.trans_lt ht.2⟩ hs

private lemma lapCountPlus_step_on {vx vy vyDot : ℝ → ℝ} {a b tStar : ℝ}
    (htStar : tStar ∈ Set.Ioo a b) (hT : tStar ∈ lapTriggerPlus vx vy vyDot)
    (hfin : ({s ∈ lapTriggerPlus vx vy vyDot | s ≤ a}).Finite)
    (havoid : ∀ s ∈ Set.Ioo a b, s ∈ lapTriggerPlus vx vy vyDot → s = tStar) :
    ∀ t ∈ Set.Ioo a b,
      lapCountPlus vx vy vyDot t =
        ({s ∈ lapTriggerPlus vx vy vyDot | s ≤ a}).ncard + if t ≤ tStar then 0 else 1 := by
  intro t ht
  rw [lapCountPlus_def]
  set S₀ : Set ℝ := {s ∈ lapTriggerPlus vx vy vyDot | s ≤ a}
  by_cases hle : t ≤ tStar
  · simp only [hle, ↓reduceIte, add_zero]
    congr 1
    ext s
    simp only [Set.mem_ofPred_eq, S₀]
    refine ⟨fun ⟨hs, hst⟩ => ⟨hs, ?_⟩, fun ⟨hs, hsa⟩ => ⟨hs, hsa.trans_lt ht.1⟩⟩
    by_contra hgt
    rw [not_le] at hgt
    have heq := havoid s ⟨hgt, hst.trans ht.2⟩ hs
    linarith
  · simp only [hle, ↓reduceIte]
    have hlt : tStar < t := lt_of_not_ge hle
    have hset : {s ∈ lapTriggerPlus vx vy vyDot | s < t} = insert tStar S₀ := by
      ext s
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, S₀]
      constructor
      · rintro ⟨hs, hst⟩
        rcases le_or_gt s a with hsa | hsa
        · right; exact ⟨hs, hsa⟩
        · left; exact havoid s ⟨hsa, hst.trans ht.2⟩ hs
      · rintro (rfl | ⟨hs, hsa⟩)
        · exact ⟨hT, hlt⟩
        · exact ⟨hs, hsa.trans_lt ht.1⟩
    have hnot : tStar ∉ S₀ := fun h => absurd htStar.1 h.2.not_gt
    rw [hset, Set.ncard_insert_of_notMem hnot hfin]

private lemma lapCountMinus_step_on {vx vy vyDot : ℝ → ℝ} {a b tStar : ℝ}
    (htStar : tStar ∈ Set.Ioo a b) (hT : tStar ∈ lapTriggerMinus vx vy vyDot)
    (hfin : ({s ∈ lapTriggerMinus vx vy vyDot | s ≤ a}).Finite)
    (havoid : ∀ s ∈ Set.Ioo a b, s ∈ lapTriggerMinus vx vy vyDot → s = tStar) :
    ∀ t ∈ Set.Ioo a b,
      lapCountMinus vx vy vyDot t =
        ({s ∈ lapTriggerMinus vx vy vyDot | s ≤ a}).ncard + if t < tStar then 0 else 1 := by
  intro t ht
  rw [lapCountMinus_def]
  set S₀ : Set ℝ := {s ∈ lapTriggerMinus vx vy vyDot | s ≤ a}
  by_cases hlt : t < tStar
  · simp only [hlt, ↓reduceIte, add_zero]
    congr 1
    ext s
    simp only [Set.mem_ofPred_eq, S₀]
    refine ⟨fun ⟨hs, hst⟩ => ⟨hs, ?_⟩, fun ⟨hs, hsa⟩ => ⟨hs, hsa.trans ht.1.le⟩⟩
    by_contra hgt
    rw [not_le] at hgt
    have heq := havoid s ⟨hgt, hst.trans_lt ht.2⟩ hs
    linarith
  · simp only [hlt, ↓reduceIte]
    have hle : tStar ≤ t := le_of_not_gt hlt
    have hset : {s ∈ lapTriggerMinus vx vy vyDot | s ≤ t} = insert tStar S₀ := by
      ext s
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, S₀]
      constructor
      · rintro ⟨hs, hst⟩
        rcases le_or_gt s a with hsa | hsa
        · right; exact ⟨hs, hsa⟩
        · left; exact havoid s ⟨hsa, hst.trans_lt ht.2⟩ hs
      · rintro (rfl | ⟨hs, hsa⟩)
        · exact ⟨hT, hle⟩
        · exact ⟨hs, hsa.trans ht.1.le⟩
    have hnot : tStar ∉ S₀ := fun h => absurd htStar.1 h.2.not_gt
    rw [hset, Set.ncard_insert_of_notMem hnot hfin]

/-- General wired $C^1$ theorem for `continuousCourse` fed by the literal `lapTriggerPlus` /
`lapTriggerMinus` lap counters on any open subset $U \subseteq (0, \infty)$: whenever
$(v_x, v_y) \in C^1(U)$, $\mathcal{T}^\pm \cap (-\infty, b]$ is finite on bounded horizons,
$(v_x, v_y) \ne (0, 0)$ on $U$, and every negative-real-axis crossing is non-degenerate
($\dot{v}_y(t) \ne 0$), the compensated course angle $\hat{\chi}(t)$ is $C^1(U)$. -/
theorem contDiffOn_continuousCourse_lapCount_of_finiteTriggers {U : Set ℝ} (hU : IsOpen U)
    (hUpos : U ⊆ Set.Ioi 0) {vx vy vyDot : ℝ → ℝ}
    (hvx : ContDiffOn ℝ 1 vx U) (hvy : ContDiffOn ℝ 1 vy U)
    (hderiv : ∀ t ∈ U, HasDerivAt vy (vyDot t) t)
    (hfinPlus : ∀ b ≥ 0, (lapTriggerPlus vx vy vyDot ∩ Set.Iic b).Finite)
    (hfinMinus : ∀ b ≥ 0, (lapTriggerMinus vx vy vyDot ∩ Set.Iic b).Finite)
    (hnz : ∀ t ∈ U, vx t ≠ 0 ∨ vy t ≠ 0)
    (hcross : ∀ t ∈ U, vy t = 0 → vx t < 0 → vyDot t ≠ 0) :
    ContDiffOn ℝ 1
      (fun t => continuousCourse ![vx t, vy t, 0]
        (lapCountPlus vx vy vyDot t) (lapCountMinus vx vy vyDot t)) U := by
  intro tStar htStar
  have htStar_pos : 0 < tStar := hUpos htStar
  obtain ⟨ε₀, hε₀, hball_U⟩ := Metric.isOpen_iff.mp hU tStar htStar
  have hfinP := hfinPlus (tStar + 1) (by linarith)
  have hfinM := hfinMinus (tStar + 1) (by linarith)
  obtain ⟨ε₁, hε₁, hball_P⟩ := exists_ball_avoiding_finite hfinP tStar
  obtain ⟨ε₂, hε₂, hball_M⟩ := exists_ball_avoiding_finite hfinM tStar
  let ε : ℝ := min (min ε₀ (min ε₁ ε₂)) (min tStar 1 / 2)
  have hε_pos : 0 < ε := lt_min (lt_min hε₀ (lt_min hε₁ hε₂)) (by positivity)
  have hε_0 : ε ≤ ε₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hε_1 : ε ≤ ε₁ := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε_2 : ε ≤ ε₂ := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hε_half : ε ≤ 1 / 2 := (min_le_right _ _).trans
    (div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two)
  have hIoo_U : Set.Ioo (tStar - ε) (tStar + ε) ⊆ U := fun s hs =>
    hball_U (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2])
  have hIoo_le : ∀ s ∈ Set.Ioo (tStar - ε) (tStar + ε), s ≤ tStar + 1 := fun s hs => by
    linarith [hs.2, hε_half]
  by_cases haxis : vy tStar = 0 ∧ vx tStar < 0
  · have hdot_ne := hcross tStar htStar haxis.1 haxis.2
    rcases lt_or_gt_of_ne hdot_ne with hdot_neg | hdot_pos
    · have hT_star : tStar ∈ lapTriggerPlus vx vy vyDot :=
        ⟨htStar_pos.le, haxis.1, hdot_neg, haxis.2⟩
      obtain ⟨δ, hδ_pos, hpos_side, hneg_side⟩ :=
        exists_ball_sign_change_of_neg (hderiv tStar htStar) haxis.1 hdot_neg
      let η : ℝ := min ε δ
      have hη_pos : 0 < η := lt_min hε_pos hδ_pos
      have hη_ε : η ≤ ε := min_le_left _ _
      have hη_δ : η ≤ δ := min_le_right _ _
      let I : Set ℝ := Set.Ioo (tStar - η) (tStar + η)
      have hI_sub_ε : I ⊆ Set.Ioo (tStar - ε) (tStar + ε) := fun s hs =>
        ⟨by linarith [hs.1, hη_ε], by linarith [hs.2, hη_ε]⟩
      have hI_sub_U : I ⊆ U := hI_sub_ε.trans hIoo_U
      have havoid_P : ∀ s ∈ I, s ∈ lapTriggerPlus vx vy vyDot → s = tStar := fun s hs hP =>
        hball_P s (Metric.mem_ball.mpr (by
          rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2, hη_ε, hε_1]))
          ⟨hP, hIoo_le s (hI_sub_ε hs)⟩
      have havoid_M : ∀ s ∈ I, s ∉ lapTriggerMinus vx vy vyDot := fun s hs hM => by
        have hs_eq := hball_M s (Metric.mem_ball.mpr (by
          rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2, hη_ε, hε_2]))
          ⟨hM, hIoo_le s (hI_sub_ε hs)⟩
        subst hs_eq
        exact lt_asymm hdot_neg hM.2.2.1
      have hfin_P_η : ({s ∈ lapTriggerPlus vx vy vyDot | s ≤ tStar - η}).Finite :=
        hfinP.subset fun s ⟨hs, hle⟩ => ⟨hs, hle.trans (by linarith [hη_pos])⟩
      have hstep_P := lapCountPlus_step_on (a := tStar - η) (b := tStar + η)
        ⟨by linarith, by linarith⟩ hT_star hfin_P_η havoid_P
      have hconst_M := lapCountMinus_eq_const_on (a := tStar - η) (b := tStar + η) havoid_M
      have hlem2 := (lemma_continuityHatChi isOpen_Ioo (hvx.mono hI_sub_U) (hvy.mono hI_sub_U)
        (tStar := tStar) ⟨by linarith, by linarith⟩ haxis.2 haxis.1
        (fun t ht hlt => hpos_side t ⟨by linarith [ht.1, hη_δ], hlt⟩)
        (fun t ht hgt => hneg_side t ⟨hgt, by linarith [ht.2, hη_δ]⟩)).2
      let cP := ({s ∈ lapTriggerPlus vx vy vyDot | s ≤ tStar - η}).ncard
      let cM := ({s ∈ lapTriggerMinus vx vy vyDot | s ≤ tStar - η}).ncard
      have hcd_shift : ContDiffAt ℝ 1 (fun t =>
          (Complex.arg ⟨vx t, vy t⟩ + if t ≤ tStar then 0 else 2 * Real.pi) +
            2 * Real.pi * ((cP : ℝ) - (cM : ℝ))) tStar := hlem2.add contDiffAt_const
      refine (hcd_shift.congr_of_eventuallyEq (Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨I, isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩, fun t ht => ?_⟩)).contDiffWithinAt
      rw [continuousCourse_apply, hstep_P t ht, hconst_M t ht]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      dsimp only [cP, cM]
      push_cast
      split_ifs
      · ring
      · ring
    · have hT_star : tStar ∈ lapTriggerMinus vx vy vyDot :=
        ⟨htStar_pos.le, haxis.1, hdot_pos, haxis.2⟩
      obtain ⟨δ, hδ_pos, hneg_side, hpos_side⟩ :=
        exists_ball_sign_change_of_pos (hderiv tStar htStar) haxis.1 hdot_pos
      let η : ℝ := min ε δ
      have hη_pos : 0 < η := lt_min hε_pos hδ_pos
      have hη_ε : η ≤ ε := min_le_left _ _
      have hη_δ : η ≤ δ := min_le_right _ _
      let I : Set ℝ := Set.Ioo (tStar - η) (tStar + η)
      have hI_sub_ε : I ⊆ Set.Ioo (tStar - ε) (tStar + ε) := fun s hs =>
        ⟨by linarith [hs.1, hη_ε], by linarith [hs.2, hη_ε]⟩
      have hI_sub_U : I ⊆ U := hI_sub_ε.trans hIoo_U
      have havoid_M : ∀ s ∈ I, s ∈ lapTriggerMinus vx vy vyDot → s = tStar := fun s hs hM =>
        hball_M s (Metric.mem_ball.mpr (by
          rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2, hη_ε, hε_2]))
          ⟨hM, hIoo_le s (hI_sub_ε hs)⟩
      have havoid_P : ∀ s ∈ I, s ∉ lapTriggerPlus vx vy vyDot := fun s hs hP => by
        have hs_eq := hball_P s (Metric.mem_ball.mpr (by
          rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2, hη_ε, hε_1]))
          ⟨hP, hIoo_le s (hI_sub_ε hs)⟩
        subst hs_eq
        exact lt_asymm hdot_pos hP.2.2.1
      have hfin_M_η : ({s ∈ lapTriggerMinus vx vy vyDot | s ≤ tStar - η}).Finite :=
        hfinM.subset fun s ⟨hs, hle⟩ => ⟨hs, hle.trans (by linarith [hη_pos])⟩
      have hstep_M := lapCountMinus_step_on (a := tStar - η) (b := tStar + η)
        ⟨by linarith, by linarith⟩ hT_star hfin_M_η havoid_M
      have hconst_P := lapCountPlus_eq_const_on (a := tStar - η) (b := tStar + η) havoid_P
      have hlem2 := (lemma_continuityHatChi_neg isOpen_Ioo (hvx.mono hI_sub_U) (hvy.mono hI_sub_U)
        (tStar := tStar) ⟨by linarith, by linarith⟩ haxis.2 haxis.1
        (fun t ht hlt => hneg_side t ⟨by linarith [ht.1, hη_δ], hlt⟩)
        (fun t ht hgt => hpos_side t ⟨hgt, by linarith [ht.2, hη_δ]⟩)).2
      let cP := ({s ∈ lapTriggerPlus vx vy vyDot | s ≤ tStar - η}).ncard
      let cM := ({s ∈ lapTriggerMinus vx vy vyDot | s ≤ tStar - η}).ncard
      have hcd_shift : ContDiffAt ℝ 1 (fun t =>
          (Complex.arg ⟨vx t, vy t⟩ + if t < tStar then 0 else -(2 * Real.pi)) +
            2 * Real.pi * ((cP : ℝ) - (cM : ℝ))) tStar := hlem2.add contDiffAt_const
      refine (hcd_shift.congr_of_eventuallyEq (Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨I, isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩, fun t ht => ?_⟩)).contDiffWithinAt
      rw [continuousCourse_apply, hconst_P t ht, hstep_M t ht]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      dsimp only [cP, cM]
      push_cast
      split_ifs
      · ring
      · ring
  · have hslit_star : (⟨vx tStar, vy tStar⟩ : ℂ) ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff]
      rcases hnz tStar htStar with hvx_ne | hvy_ne
      · rcases lt_or_gt_of_ne hvx_ne with hvx_neg | hvx_pos
        · right; intro h0; exact haxis ⟨h0, hvx_neg⟩
        · left; exact hvx_pos
      · right; exact hvy_ne
    have hz_cont : ContinuousAt (fun t => (⟨vx t, vy t⟩ : ℂ)) tStar := by
      have hcx : ContinuousAt vx tStar := hvx.continuousOn.continuousAt (hU.mem_nhds htStar)
      have hcy : ContinuousAt vy tStar := hvy.continuousOn.continuousAt (hU.mem_nhds htStar)
      exact (Complex.equivRealProdCLM.symm.continuous.continuousAt.comp (hcx.prodMk hcy)).congr
        (Filter.Eventually.of_forall fun t => Complex.ext (by simp) (by simp))
    have hnb_slit : ∀ᶠ t in 𝓝 tStar, (⟨vx t, vy t⟩ : ℂ) ∈ Complex.slitPlane :=
      hz_cont.preimage_mem_nhds (Complex.isOpen_slitPlane.mem_nhds hslit_star)
    obtain ⟨δ, hδ_pos, hball_slit⟩ := Metric.mem_nhds_iff.mp hnb_slit
    let η : ℝ := min ε δ
    have hη_pos : 0 < η := lt_min hε_pos hδ_pos
    have hη_ε : η ≤ ε := min_le_left _ _
    have hη_δ : η ≤ δ := min_le_right _ _
    let I : Set ℝ := Set.Ioo (tStar - η) (tStar + η)
    have hI_sub_ε : I ⊆ Set.Ioo (tStar - ε) (tStar + ε) := fun s hs =>
      ⟨by linarith [hs.1, hη_ε], by linarith [hs.2, hη_ε]⟩
    have hI_sub_U : I ⊆ U := hI_sub_ε.trans hIoo_U
    have havoid_P : ∀ s ∈ I, s ∉ lapTriggerPlus vx vy vyDot := fun s hs hP => by
      have hball_s : s ∈ Metric.ball tStar δ := Metric.mem_ball.mpr (by
        rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2, hη_δ])
      have hslit_s : (⟨vx s, vy s⟩ : ℂ) ∈ Complex.slitPlane := hball_slit hball_s
      rw [Complex.mem_slitPlane_iff] at hslit_s
      rcases hslit_s with hre | him
      · exact lt_asymm hre hP.2.2.2
      · exact him hP.2.1
    have havoid_M : ∀ s ∈ I, s ∉ lapTriggerMinus vx vy vyDot := fun s hs hM => by
      have hball_s : s ∈ Metric.ball tStar δ := Metric.mem_ball.mpr (by
        rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2, hη_δ])
      have hslit_s : (⟨vx s, vy s⟩ : ℂ) ∈ Complex.slitPlane := hball_slit hball_s
      rw [Complex.mem_slitPlane_iff] at hslit_s
      rcases hslit_s with hre | him
      · exact lt_asymm hre hM.2.2.2
      · exact him hM.2.1
    have hconst_P := lapCountPlus_eq_const_on (a := tStar - η) (b := tStar + η) havoid_P
    have hconst_M := lapCountMinus_eq_const_on (a := tStar - η) (b := tStar + η) havoid_M
    let cP := ({s ∈ lapTriggerPlus vx vy vyDot | s ≤ tStar - η}).ncard
    let cM := ({s ∈ lapTriggerMinus vx vy vyDot | s ≤ tStar - η}).ncard
    have hslit_cd := lemma_continuityHatChi_slit isOpen_Ioo (hvx.mono hI_sub_U) (hvy.mono hI_sub_U)
      cP cM
    have htStar_slit : tStar ∈ {t ∈ I | (⟨vx t, vy t⟩ : ℂ) ∈ Complex.slitPlane} :=
      ⟨⟨by linarith, by linarith⟩, hslit_star⟩
    have hI_slit_open : IsOpen {t ∈ I | (⟨vx t, vy t⟩ : ℂ) ∈ Complex.slitPlane} := by
      have hz_I : ContinuousOn (fun t => (⟨vx t, vy t⟩ : ℂ)) I := by
        have hx := (hvx.mono hI_sub_U).continuousOn
        have hy := (hvy.mono hI_sub_U).continuousOn
        exact (Complex.equivRealProdCLM.symm.continuous.comp_continuousOn
          (hx.prodMk hy)).congr fun t _ => Complex.ext (by simp) (by simp)
      exact hz_I.isOpen_inter_preimage isOpen_Ioo Complex.isOpen_slitPlane
    have hcd_at := hslit_cd.contDiffAt (hI_slit_open.mem_nhds htStar_slit)
    refine (hcd_at.congr_of_eventuallyEq (Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨I, isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩, fun t ht => ?_⟩)).contDiffWithinAt
    simp only [continuousCourse_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      hconst_P t ht, hconst_M t ht]
    dsimp only [cP, cM]

/-- Repaired Lemma 2 (global $C^1$ continuity on $(0, \infty)$ for $C^1$ velocities): when
$v_x, v_y \in C^1([0, \infty))$ satisfy non-vanishing planar speed $(v_x, v_y) \ne (0, 0)$ and
non-degenerate negative-real-axis crossings ($v_y(t) = 0 \wedge v_x(t) < 0 \implies \dot{v}_y(t)
\ne 0$), `continuousCourse` wired to the actual $\mathcal{T}^\pm$ counters `lapCountPlus` and
`lapCountMinus` is $C^1$ on any open $U \subseteq (0, \infty)$ with trigger finiteness proved
automatically from compactness and `hasDerivAt_iff_tendsto_slope`. -/
theorem contDiffOn_continuousCourse_lapCount {U : Set ℝ} (hU : IsOpen U) (hUpos : U ⊆ Set.Ioi 0)
    {vx vy vyDot : ℝ → ℝ}
    (hvx_cont : ContinuousOn vx (Set.Ici 0)) (hvy_cont : ContinuousOn vy (Set.Ici 0))
    (hvx : ContDiffOn ℝ 1 vx U) (hvy : ContDiffOn ℝ 1 vy U)
    (hderiv_ici : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt vy (vyDot t) t)
    (hnz_ici : ∀ t ∈ Set.Ici (0 : ℝ), vx t ≠ 0 ∨ vy t ≠ 0)
    (hcross_ici : ∀ t ∈ Set.Ici (0 : ℝ), vy t = 0 → vx t < 0 → vyDot t ≠ 0) :
    ContDiffOn ℝ 1
      (fun t => continuousCourse ![vx t, vy t, 0]
        (lapCountPlus vx vy vyDot t) (lapCountMinus vx vy vyDot t)) U := by
  have hfin : ∀ b ≥ (0 : ℝ), (lapTriggerPlus vx vy vyDot ∩ Set.Iic b).Finite ∧
      (lapTriggerMinus vx vy vyDot ∩ Set.Iic b).Finite := fun b hb => by
    have hsub : Set.Icc 0 b ⊆ Set.Ici (0 : ℝ) := Set.Icc_subset_Ici_self
    obtain ⟨hP, hM⟩ := finite_lapTriggers_on_Icc (hvx_cont.mono hsub) (hvy_cont.mono hsub)
      (fun t ht => hderiv_ici t (hsub ht)) (fun t ht => hnz_ici t (hsub ht))
      (fun t ht => hcross_ici t (hsub ht))
    refine ⟨hP.subset fun t ⟨hT, htb⟩ => ⟨hT, hT.1, htb⟩,
      hM.subset fun t ⟨hT, htb⟩ => ⟨hT, hT.1, htb⟩⟩
  exact contDiffOn_continuousCourse_lapCount_of_finiteTriggers hU hUpos hvx hvy
    (fun t ht => hderiv_ici t (hUpos ht).le) (fun b hb => (hfin b hb).1)
    (fun b hb => (hfin b hb).2) (fun t ht => hnz_ici t (hUpos ht).le)
    (fun t ht => hcross_ici t (hUpos ht).le)

/-- Repaired Lemma 2 on each inter-sample window $(k\tau, (k+1)\tau)$ ($k \in \mathbb{N}$,
$\tau > 0$) for the literal GNSS reconstructor `gnssReconstructVel` and
`lapCountPlus`/`lapCountMinus`: provided $(\hat{v}_x, \hat{v}_y) \ne (0, 0)$ and negative-real-axis
crossings on $(k\tau, (k+1)\tau)$ have $\hat{\dot{v}}_y(t) \ne 0$, the lap-counter compensated
course angle $\hat{\chi}(t)$ is $C^1$ on $(k\tau, (k+1)\tau)$. -/
theorem contDiffOn_continuousCourse_gnssReconstructVel_on_interval {τ : ℝ} (hτ : 0 < τ)
    (cHat : ℤ → Fin 3 × Fin 3 → ℝ) (k : ℕ)
    (hnz : ∀ t ∈ Set.Ioo ((k : ℝ) * τ) (((k : ℝ) + 1) * τ),
      gnssReconstructVel τ cHat t 0 ≠ 0 ∨ gnssReconstructVel τ cHat t 1 ≠ 0)
    (hcross : ∀ t ∈ Set.Ioo ((k : ℝ) * τ) (((k : ℝ) + 1) * τ),
      gnssReconstructVel τ cHat t 1 = 0 → gnssReconstructVel τ cHat t 0 < 0 →
        gnssReconstructVelDot τ cHat t 1 ≠ 0) :
    let vx := fun t => gnssReconstructVel τ cHat t 0
    let vy := fun t => gnssReconstructVel τ cHat t 1
    let vyDot := fun t => gnssReconstructVelDot τ cHat t 1
    ContDiffOn ℝ 1
      (fun t => continuousCourse (gnssReconstructVel τ cHat t)
        (lapCountPlus vx vy vyDot t) (lapCountMinus vx vy vyDot t))
      (Set.Ioo ((k : ℝ) * τ) (((k : ℝ) + 1) * τ)) := by
  intro vx vy vyDot
  let U : Set ℝ := Set.Ioo ((k : ℝ) * τ) (((k : ℝ) + 1) * τ)
  have hUpos : U ⊆ Set.Ioi 0 := fun t ht =>
    lt_of_le_of_lt (mul_nonneg (Nat.cast_nonneg k) hτ.le) ht.1
  have hvx : ContDiffOn ℝ 1 vx U := by
    simpa [vx, U] using contDiffOn_gnssReconstructVel hτ cHat (k : ℤ) 0
  have hvy : ContDiffOn ℝ 1 vy U := by
    simpa [vy, U] using contDiffOn_gnssReconstructVel hτ cHat (k : ℤ) 1
  have hderiv : ∀ t ∈ U, HasDerivAt vy (vyDot t) t := fun t ht => by
    have hd := hasDerivAt_gnssReconstructVel hτ cHat (k := (k : ℤ)) (by simpa [U] using ht)
    exact (hasDerivAt_pi.mp hd) 1
  have hcd := contDiffOn_continuousCourse_lapCount_of_finiteTriggers isOpen_Ioo hUpos hvx hvy
    hderiv (fun b _ => (finite_lapTriggers_gnssReconstructVel hτ cHat b).1)
    (fun b _ => (finite_lapTriggers_gnssReconstructVel hτ cHat b).2) hnz hcross
  refine hcd.congr fun t _ => ?_
  simp only [continuousCourse_apply, Matrix.cons_val_zero, Matrix.cons_val_one, vx, vy]

end

end Papers.arxiv_2302_06265

end
