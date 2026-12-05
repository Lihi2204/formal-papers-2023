module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christoph Börgers, Bruce Boghosian, Natasa
   Dragovic, Anna Haensch, "A blue sky bifurcation in the dynamics of political candidates",
   arXiv:2302.07993 (v2), https://arxiv.org/abs/2302.07993. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.AutonomousFlow
public import Papers.arxiv_2302_07993.AbstentionCalculus
public import Papers.arxiv_2302_07993.Densities
public import Papers.arxiv_2302_07993.Model

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Single-Candidate Abstention ODE and Stopped Limits

This module formalizes the one-dimensional fixed-right-candidate dynamics from Section 5.2 of
`arXiv:2302.07993v2` (`BBDH.tex`) under standard Lean axioms:

1. **Vector field regularity and bounds**: `C¹` continuity (`contDiffOn_oneCandidateField`) and
   global uniform bound (`exists_bound_oneCandidateField`) of
   `oneCandidateField f α γ r₀ ℓ = α * ∂S_L/∂ℓ(ℓ, r₀)` on `(-∞, r₀)`.
2. **Maximal open-interval solutions and finite-time hitting**: `oneCandidateSolInterval`,
   `oneCandidateMaxSol`, and `oneCandidateMaxSol_tendsto_right_of_bddAbove` (`ℓ(t) → r₀` as
   `t → (sSup J)⁻` whenever `J` is bounded above).
3. **Stopped trajectory and asymptotic limit**: `stoppedTrajectory1D` and
   `stoppedLimit1D` (`ℓ_∞ = min(lim_{t → ∞} ℓ(t), r₀)`), monotonicity on `[0, ∞)`
   (`oneCandidate_monotone_of_Ici`), equilibrium characterization at interior limits
   (`partialVoteShareLeft_stoppedLimit1D_eq_zero_of_tendsto`), boundary convergence under strictly
   positive drift (`stoppedLimit1D_eq_right_of_forall_pos`), and upper/two-sided barrier trapping
   (`oneCandidate_lt_of_nonpos_at`, `oneCandidate_mem_Icc_of_nonneg_nonpos`).

## Main declarations

- `Papers.«arxiv-2302.07993».oneCandidateField`,
  `Papers.«arxiv-2302.07993».oneCandidateSolInterval`,
  `Papers.«arxiv-2302.07993».oneCandidateMaxSol`,
  `Papers.«arxiv-2302.07993».stoppedTrajectory1D`,
  `Papers.«arxiv-2302.07993».stoppedLimit1D`
- `Papers.«arxiv-2302.07993».oneCandidateMaxSol_tendsto_right_of_bddAbove`
- `Papers.«arxiv-2302.07993».oneCandidate_monotone_of_Ici`,
  `Papers.«arxiv-2302.07993».partialVoteShareLeft_stoppedLimit1D_eq_zero_of_tendsto`
- `Papers.«arxiv-2302.07993».stoppedLimit1D_eq_right_of_forall_pos`,
  `Papers.«arxiv-2302.07993».oneCandidate_lt_of_nonpos_at`,
  `Papers.«arxiv-2302.07993».oneCandidate_mem_Icc_of_nonneg_nonpos`

## Source correspondence

- `BBDH.tex` (`arXiv:2302.07993v2`, submitted 2023-02-15,
  updated 2023-10-23):
  - Section 5.2 (`\label{eq:one_ODE}`, stopped limit $\ell_\infty = \min(\lim_{t\to\infty}\ell(t),
    1)$): `oneCandidateField`, `oneCandidateSolInterval`, `oneCandidateMaxSol`,
    `stoppedTrajectory1D`, `stoppedLimit1D`, `oneCandidateMaxSol_tendsto_right_of_bddAbove`,
    `oneCandidate_monotone_of_Ici`, `partialVoteShareLeft_stoppedLimit1D_eq_zero_of_tendsto`,
    `stoppedLimit1D_eq_right_of_forall_pos`, `oneCandidate_lt_of_nonpos_at`,
    `oneCandidate_mem_Icc_of_nonneg_nonpos`

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2302_07993

open Filter MeasureTheory Metric Set Topology
open scoped Pointwise Topology

/-! ### 0. Scalar Autonomous ODE Helpers -/

/-- A `C¹` scalar autonomous ODE solution cannot cross an equilibrium point `e` where `v e = 0`. -/
lemma scalarODE_ne_eq_of_field_eq_zero {U : Set ℝ} (hU : IsOpen U) {v : ℝ → ℝ}
    (hv : ContDiffOn ℝ 1 v U) {e : ℝ} (heU : e ∈ U) (hve : v e = 0)
    {J : Set ℝ} (hJ_open : IsOpen J) (hJ_ord : J.OrdConnected) (h0J : (0 : ℝ) ∈ J)
    {x : ℝ → ℝ} (hx0 : x 0 ≠ e) (hx : ∀ t ∈ J, x t ∈ U ∧ HasDerivAt x (v (x t)) t) :
    ∀ t ∈ J, x t ≠ e := by
  intro t ht heq
  let J_shift : Set ℝ := (fun s : ℝ ↦ t + s) ⁻¹' J
  have hJ_shift_open : IsOpen J_shift := hJ_open.preimage (continuous_const.add continuous_id)
  have hJ_shift_ord : J_shift.OrdConnected :=
    hJ_ord.preimage_mono (fun _ _ h ↦ by linarith)
  have h0_shift : (0 : ℝ) ∈ J_shift := by simpa [J_shift] using ht
  obtain ⟨_, _, -, -, -, -, -, huniq, -, -⟩ := ODE.exists_maximalSolutionOn_open hU hv heU
  have ha := (huniq J_shift (fun s ↦ x (t + s)) hJ_shift_open hJ_shift_ord h0_shift
    (by simp [heq]) (fun s hs ↦ by
      have hts : t + s ∈ J := hs
      have hd : HasDerivAt (fun τ ↦ x (t + τ)) (v (x (t + s)) * 1) s :=
        (hx (t + s) hts).2.comp s ((hasDerivAt_id s).const_add t)
      exact ⟨(hx (t + s) hts).1, by simpa only [mul_one] using hd⟩)).2
  have hb := (huniq J_shift (fun _ ↦ e) hJ_shift_open hJ_shift_ord h0_shift rfl
    (fun _ _ ↦ ⟨heU, by simpa [hve] using hasDerivAt_const _ e⟩)).2
  have hneg_mem : -t ∈ J_shift := by change t + -t ∈ J; simpa using h0J
  have h0_eq := (ha.trans hb.symm) hneg_mem
  simp only [add_neg_cancel] at h0_eq
  exact hx0 h0_eq

/-- Strict upper barrier trapping for a scalar autonomous ODE at a point `b` with `v b < 0`. -/
lemma scalarODE_lt_barrier_of_field_neg {U : Set ℝ} {v : ℝ → ℝ} {b : ℝ}
    (hvb : v b < 0) {J : Set ℝ} (hJ_ord : J.OrdConnected) (h0J : (0 : ℝ) ∈ J)
    {x : ℝ → ℝ} (hx0 : x 0 < b) (hx : ∀ t ∈ J, x t ∈ U ∧ HasDerivAt x (v (x t)) t) :
    ∀ t ∈ J ∩ Ici 0, x t < b := by
  intro t ht
  by_contra hge
  push Not at hge
  have hIcc_J : Icc 0 t ⊆ J := fun s hs ↦ hJ_ord.out h0J ht.1 hs
  have hcont : ContinuousOn x (Icc 0 t) := fun s hs ↦
    (hx s (hIcc_J hs)).2.continuousAt.continuousWithinAt
  let S : Set ℝ := {s ∈ Icc 0 t | b ≤ x s}
  have hS_closed : IsClosed S := hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  let tstar : ℝ := sInf S
  have hmem : tstar ∈ S := hS_closed.csInf_mem ⟨t, ⟨ht.2, le_rfl⟩, hge⟩ ⟨0, fun _ hs ↦ hs.1.1⟩
  have htstar_pos : 0 < tstar := lt_of_le_of_ne hmem.1.1 fun h ↦ by linarith [h ▸ hmem.2]
  have hlt_before : ∀ s ∈ Ico 0 tstar, x s < b := fun s hs ↦ by
    by_contra hge_s
    exact (not_le_of_gt hs.2)
      (csInf_le ⟨0, fun _ h ↦ h.1.1⟩ ⟨⟨hs.1, hs.2.le.trans hmem.1.2⟩, not_lt.mp hge_s⟩)
  have htend_tstar : Tendsto x (𝓝[<] tstar) (𝓝 (x tstar)) :=
    (hx tstar (hIcc_J hmem.1)).2.continuousAt.continuousWithinAt.tendsto
  have hle_b : x tstar ≤ b :=
    le_of_tendsto htend_tstar (mem_of_superset (Ioo_mem_nhdsLT htstar_pos)
      fun s hs ↦ (hlt_before s ⟨hs.1.le, hs.2⟩).le)
  have heq_b : x tstar = b := le_antisymm hle_b hmem.2
  have hd_b : HasDerivAt x (v b) tstar := by
    have hd := (hx tstar (hIcc_J hmem.1)).2
    rwa [heq_b] at hd
  have hslope : Tendsto (slope x tstar) (𝓝[<] tstar) (𝓝 (v b)) :=
    (hasDerivAt_iff_tendsto_slope.mp hd_b).mono_left
      (nhdsWithin_mono tstar fun (_ : ℝ) (hr : _ < tstar) ↦ ne_of_lt hr)
  obtain ⟨s, hs_neg, hs_Ioo⟩ :=
    ((hslope.eventually (Iio_mem_nhds hvb)).and (Ioo_mem_nhdsLT htstar_pos)).exists
  have hs_lt_b : x s < b := hlt_before s ⟨hs_Ioo.1.le, hs_Ioo.2⟩
  rw [slope_def_field, heq_b] at hs_neg
  have hpos_slope : 0 < (x s - b) / (s - tstar) :=
    div_pos_of_neg_of_neg (sub_neg.mpr hs_lt_b) (sub_neg.mpr hs_Ioo.2)
  linarith

/-- Strict lower barrier trapping for a scalar autonomous ODE at a point `a` with `0 < v a`. -/
lemma scalarODE_gt_barrier_of_field_pos {U : Set ℝ} {v : ℝ → ℝ} {a : ℝ}
    (hva : 0 < v a) {J : Set ℝ} (hJ_ord : J.OrdConnected) (h0J : (0 : ℝ) ∈ J)
    {x : ℝ → ℝ} (hx0 : a < x 0) (hx : ∀ t ∈ J, x t ∈ U ∧ HasDerivAt x (v (x t)) t) :
    ∀ t ∈ J ∩ Ici 0, a < x t := by
  intro t ht
  by_contra hle
  push Not at hle
  have hIcc_J : Icc 0 t ⊆ J := fun s hs ↦ hJ_ord.out h0J ht.1 hs
  have hcont : ContinuousOn x (Icc 0 t) := fun s hs ↦
    (hx s (hIcc_J hs)).2.continuousAt.continuousWithinAt
  let S : Set ℝ := {s ∈ Icc 0 t | x s ≤ a}
  have hS_closed : IsClosed S := hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  let tstar : ℝ := sInf S
  have hmem : tstar ∈ S := hS_closed.csInf_mem ⟨t, ⟨ht.2, le_rfl⟩, hle⟩ ⟨0, fun _ hs ↦ hs.1.1⟩
  have htstar_pos : 0 < tstar := lt_of_le_of_ne hmem.1.1 fun h ↦ by linarith [h ▸ hmem.2]
  have hgt_before : ∀ s ∈ Ico 0 tstar, a < x s := fun s hs ↦ by
    by_contra hle_s
    exact (not_le_of_gt hs.2)
      (csInf_le ⟨0, fun _ h ↦ h.1.1⟩ ⟨⟨hs.1, hs.2.le.trans hmem.1.2⟩, not_lt.mp hle_s⟩)
  have htend_tstar : Tendsto x (𝓝[<] tstar) (𝓝 (x tstar)) :=
    (hx tstar (hIcc_J hmem.1)).2.continuousAt.continuousWithinAt.tendsto
  have hge_a : a ≤ x tstar :=
    ge_of_tendsto htend_tstar (mem_of_superset (Ioo_mem_nhdsLT htstar_pos)
      fun s hs ↦ (hgt_before s ⟨hs.1.le, hs.2⟩).le)
  have heq_a : x tstar = a := le_antisymm hmem.2 hge_a
  have hd_a : HasDerivAt x (v a) tstar := by
    have hd := (hx tstar (hIcc_J hmem.1)).2
    rwa [heq_a] at hd
  have hslope : Tendsto (slope x tstar) (𝓝[<] tstar) (𝓝 (v a)) :=
    (hasDerivAt_iff_tendsto_slope.mp hd_a).mono_left
      (nhdsWithin_mono tstar fun (_ : ℝ) (hr : _ < tstar) ↦ ne_of_lt hr)
  obtain ⟨s, hs_pos, hs_Ioo⟩ :=
    ((hslope.eventually (Ioi_mem_nhds hva)).and (Ioo_mem_nhdsLT htstar_pos)).exists
  have hs_gt_a : a < x s := hgt_before s ⟨hs_Ioo.1.le, hs_Ioo.2⟩
  rw [slope_def_field, heq_a] at hs_pos
  have hneg_slope : (x s - a) / (s - tstar) < 0 :=
    div_neg_of_pos_of_neg (sub_pos.mpr hs_gt_a) (sub_neg.mpr hs_Ioo.2)
  linarith

/-- Any monotone bounded function on `[0, ∞)` converges as `t → ∞`. -/
lemma scalarODE_tendsto_of_monotoneOn_Ici {x : ℝ → ℝ} (hm : MonotoneOn x (Ici 0))
    {B : ℝ} (hB : ∀ t ≥ 0, x t ≤ B) :
    ∃ L : ℝ, Tendsto x atTop (𝓝 L) := by
  let g : {t : ℝ // 0 ≤ t} → ℝ := fun t ↦ x t.1
  have hg_mono : Monotone g := fun u v huv ↦ hm u.2 v.2 huv
  have hg_bdd : BddAbove (range g) := ⟨B, by rintro _ ⟨t, rfl⟩; exact hB t.1 t.2⟩
  refine ⟨⨆ t : {t : ℝ // 0 ≤ t}, g t, ?_⟩
  have htend_sub := tendsto_atTop_ciSup hg_mono hg_bdd
  rw [Metric.tendsto_nhds] at htend_sub ⊢
  intro ε hε
  obtain ⟨M, hM⟩ := eventually_atTop.mp (htend_sub ε hε)
  refine eventually_atTop.mpr ⟨max M.1 0, fun t ht ↦ ?_⟩
  exact hM ⟨t, le_trans (le_max_right _ _) ht⟩
    (Subtype.mk_le_mk.mpr (le_trans (le_max_left _ _) ht))

/-- Any antitone bounded-below function on `[0, ∞)` converges as `t → ∞`. -/
lemma scalarODE_tendsto_of_antitoneOn_Ici {x : ℝ → ℝ} (ha : AntitoneOn x (Ici 0))
    {A : ℝ} (hA : ∀ t ≥ 0, A ≤ x t) :
    ∃ L : ℝ, Tendsto x atTop (𝓝 L) := by
  let g : {t : ℝ // 0 ≤ t} → ℝ := fun t ↦ x t.1
  have hg_anti : Antitone g := fun u v huv ↦ ha u.2 v.2 huv
  have hg_bdd : BddBelow (range g) := ⟨A, by rintro _ ⟨t, rfl⟩; exact hA t.1 t.2⟩
  refine ⟨⨅ t : {t : ℝ // 0 ≤ t}, g t, ?_⟩
  have htend_sub := tendsto_atTop_ciInf hg_anti hg_bdd
  rw [Metric.tendsto_nhds] at htend_sub ⊢
  intro ε hε
  obtain ⟨M, hM⟩ := eventually_atTop.mp (htend_sub ε hε)
  refine eventually_atTop.mpr ⟨max M.1 0, fun t ht ↦ ?_⟩
  exact hM ⟨t, le_trans (le_max_right _ _) ht⟩
    (Subtype.mk_le_mk.mpr (le_trans (le_max_left _ _) ht))

/-- If a solution `x` of `x' = v(x)` converges to `L` as `t → ∞` and `v` is continuous at `L`,
then `v L = 0`. -/
lemma scalarODE_field_eq_zero_of_tendsto {v x : ℝ → ℝ} {L : ℝ}
    (hv_cont : ContinuousAt v L) (hx : ∀ t > 0, HasDerivAt x (v (x t)) t)
    (htend : Tendsto x atTop (𝓝 L)) :
    v L = 0 := by
  have hdiff_lim : Tendsto (fun n : ℕ ↦ x ((n : ℝ) + 2) - x ((n : ℝ) + 1)) atTop (𝓝 0) := by
    have h1 := htend.comp
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ))))
    have h2 := htend.comp
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
    simpa only [Function.comp_apply, sub_self] using h1.sub h2
  have hmvt : ∀ n : ℕ, ∃ c ∈ Ioo ((n : ℝ) + 1) ((n : ℝ) + 2),
      v (x c) = x ((n : ℝ) + 2) - x ((n : ℝ) + 1) := by
    intro n
    have hlt : (n : ℝ) + 1 < (n : ℝ) + 2 := by linarith
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope x (fun t ↦ v (x t)) hlt
      (fun t ht ↦ (hx t (by
        linarith [ht.1, Nat.cast_nonneg (α := ℝ) n])).continuousAt.continuousWithinAt)
      (fun t ht ↦ hx t (by linarith [ht.1, Nat.cast_nonneg (α := ℝ) n]))
    refine ⟨c, hc, ?_⟩
    rw [hslope, show ((n : ℝ) + 2) - ((n : ℝ) + 1) = 1 by ring, div_one]
  choose c hc_mem hc_eq using hmvt
  have hc_top : Tendsto c atTop atTop :=
    tendsto_atTop_mono (fun n ↦ (hc_mem n).1.le)
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
  have hv_lim : Tendsto (fun n : ℕ ↦ v (x (c n))) atTop (𝓝 (v L)) :=
    (hv_cont.tendsto.comp htend).comp hc_top
  have hv_zero : Tendsto (fun n : ℕ ↦ v (x (c n))) atTop (𝓝 0) :=
    hdiff_lim.congr fun n ↦ (hc_eq n).symm
  exact tendsto_nhds_unique hv_lim hv_zero

/-! ### 1. 1D Fixed-Right-Candidate ODE -/

/-- Autonomous scalar vector field `ℓ ↦ α * ∂S_L/∂ℓ(ℓ, r₀)` for the left candidate with fixed
right-wing candidate position `r₀` and exponential loyalty kernel. -/
noncomputable def oneCandidateField (f : PositiveC1Density) (α γ r₀ ℓ : ℝ) : ℝ :=
  α * partialVoteShareLeft f.pdf expKernel γ ℓ r₀

/-- Definitional unfolding of `oneCandidateField`. -/
theorem oneCandidateField_def (f : PositiveC1Density) (α γ r₀ : ℝ) :
    oneCandidateField f α γ r₀ =
      fun ℓ ↦ α * partialVoteShareLeft f.pdf expKernel γ ℓ r₀ := by
  rfl

/-- Pointwise evaluation of `oneCandidateField`. -/
@[simp, grind =] theorem oneCandidateField_apply (f : PositiveC1Density) (α γ r₀ ℓ : ℝ) :
    oneCandidateField f α γ r₀ ℓ =
      α * partialVoteShareLeft f.pdf expKernel γ ℓ r₀ := by
  rfl

/-- Continuous differentiability (`C¹`) of `oneCandidateField f α γ r₀` on `(-∞, r₀)` for
`γ > 0`. -/
theorem contDiffOn_oneCandidateField (f : PositiveC1Density) (α : ℝ) {γ : ℝ} (hγ : 0 < γ)
    (r₀ : ℝ) :
    ContDiffOn ℝ 1 (oneCandidateField f α γ r₀) (Iio r₀) := by
  rw [oneCandidateField_def, expKernel_def]
  exact contDiffOn_const.mul (contDiffOn_partialVoteShareLeft_exp_left f hγ r₀)

/-- Global uniform bound on `|oneCandidateField f α γ r₀ ℓ|` for `γ > 0`. -/
theorem exists_bound_oneCandidateField (f : PositiveC1Density) (α : ℝ) {γ : ℝ} (hγ : 0 < γ)
    (r₀ : ℝ) :
    ∃ B > 0, ∀ ℓ : ℝ, |oneCandidateField f α γ r₀ ℓ| ≤ B := by
  obtain ⟨B₀, hB₀pos, hB₀⟩ := exists_bound_partialVoteShareLeft f expLoyaltyKernel hγ
  refine ⟨(|α| + 1) * B₀, by positivity, fun ℓ ↦ ?_⟩
  rw [oneCandidateField_apply, abs_mul]
  have h1 : |partialVoteShareLeft f.pdf expKernel γ ℓ r₀| ≤ B₀ := by
    simpa only [expLoyaltyKernel_kernel] using hB₀ ℓ r₀
  calc |α| * |partialVoteShareLeft f.pdf expKernel γ ℓ r₀|
      ≤ |α| * B₀ := mul_le_mul_of_nonneg_left h1 (abs_nonneg α)
    _ ≤ (|α| + 1) * B₀ := mul_le_mul_of_nonneg_right (by linarith) hB₀pos.le

private lemma exists_oneCandidateMaxSol (f : PositiveC1Density) (α : ℝ) {γ : ℝ} (hγ : 0 < γ)
    {ℓ₀ r₀ : ℝ} (hℓ₀ : ℓ₀ < r₀) :
    ∃ (J : Set ℝ) (ℓ : ℝ → ℝ),
      IsOpen J ∧ J.OrdConnected ∧ (0 : ℝ) ∈ J ∧ ℓ 0 = ℓ₀ ∧
      (∀ t ∈ J, ℓ t < r₀ ∧ HasDerivAt ℓ (oneCandidateField f α γ r₀ (ℓ t)) t) ∧
      (∀ (I : Set ℝ) (δ : ℝ → ℝ), IsOpen I → I.OrdConnected → (0 : ℝ) ∈ I → δ 0 = ℓ₀ →
        (∀ t ∈ I, δ t < r₀ ∧ HasDerivAt δ (oneCandidateField f α γ r₀ (δ t)) t) →
        I ⊆ J ∧ EqOn δ ℓ I) ∧
      (∀ (T : ℝ) (δ : ℝ → ℝ), 0 < T → δ 0 = ℓ₀ →
        (∀ t ∈ Ico 0 T,
          δ t < r₀ ∧ HasDerivWithinAt δ (oneCandidateField f α γ r₀ (δ t)) (Ici 0) t) →
        Ico 0 T ⊆ J ∧ EqOn δ ℓ (Ico 0 T)) ∧
      (BddAbove J → ∀ K : Set ℝ, IsCompact K → K ⊆ Iio r₀ → ∀ᶠ t in 𝓝[<] (sSup J), ℓ t ∉ K) :=
  ODE.exists_maximalSolutionOn_open isOpen_Iio (contDiffOn_oneCandidateField f α hγ r₀) hℓ₀

/-- Maximal open existence interval containing `0` for the 1D fixed-right-candidate ODE
`ℓ'(t) = α * ∂S_L/∂ℓ(ℓ(t), r₀)` starting at `ℓ(0) = ℓ₀ < r₀`. -/
noncomputable def oneCandidateSolInterval (f : PositiveC1Density) (α γ r₀ ℓ₀ : ℝ) : Set ℝ := by
  classical
  exact if h : 0 < γ ∧ ℓ₀ < r₀ then
    (exists_oneCandidateMaxSol f α h.1 h.2).choose
  else univ

/-- Maximal open-interval solution `ℓ : ℝ → ℝ` of the 1D fixed-right-candidate ODE
`ℓ'(t) = α * ∂S_L/∂ℓ(ℓ(t), r₀)` starting at `ℓ(0) = ℓ₀ < r₀`. -/
noncomputable def oneCandidateMaxSol (f : PositiveC1Density) (α γ r₀ ℓ₀ : ℝ) : ℝ → ℝ := by
  classical
  exact if h : 0 < γ ∧ ℓ₀ < r₀ then
    (exists_oneCandidateMaxSol f α h.1 h.2).choose_spec.choose
  else fun _ ↦ ℓ₀

private lemma oneCandidateSolInterval_of_pos (f : PositiveC1Density) (α : ℝ)
    {γ : ℝ} (hγ : 0 < γ) {ℓ₀ r₀ : ℝ} (hℓ₀ : ℓ₀ < r₀) :
    oneCandidateSolInterval f α γ r₀ ℓ₀ =
      (exists_oneCandidateMaxSol f α hγ hℓ₀).choose := by
  classical
  dsimp only [oneCandidateSolInterval]
  split_ifs with hp
  · rfl
  · exact absurd ⟨hγ, hℓ₀⟩ hp

private lemma oneCandidateMaxSol_of_pos (f : PositiveC1Density) (α : ℝ)
    {γ : ℝ} (hγ : 0 < γ) {ℓ₀ r₀ : ℝ} (hℓ₀ : ℓ₀ < r₀) :
    oneCandidateMaxSol f α γ r₀ ℓ₀ =
      (exists_oneCandidateMaxSol f α hγ hℓ₀).choose_spec.choose := by
  classical
  dsimp only [oneCandidateMaxSol]
  split_ifs with hp
  · rfl
  · exact absurd ⟨hγ, hℓ₀⟩ hp

/-- `oneCandidateSolInterval` is open. -/
lemma oneCandidateSolInterval_isOpen (f : PositiveC1Density) (α γ r₀ ℓ₀ : ℝ) :
    IsOpen (oneCandidateSolInterval f α γ r₀ ℓ₀) := by
  classical
  dsimp only [oneCandidateSolInterval]
  split_ifs with h
  · exact (exists_oneCandidateMaxSol f α h.1 h.2).choose_spec.choose_spec.1
  · exact isOpen_univ

/-- `oneCandidateSolInterval` is order-connected. -/
lemma oneCandidateSolInterval_ordConnected (f : PositiveC1Density) (α γ r₀ ℓ₀ : ℝ) :
    (oneCandidateSolInterval f α γ r₀ ℓ₀).OrdConnected := by
  classical
  dsimp only [oneCandidateSolInterval]
  split_ifs with h
  · exact (exists_oneCandidateMaxSol f α h.1 h.2).choose_spec.choose_spec.2.1
  · exact ordConnected_univ

/-- `0` lies in `oneCandidateSolInterval`. -/
lemma zero_mem_oneCandidateSolInterval (f : PositiveC1Density) (α γ r₀ ℓ₀ : ℝ) :
    (0 : ℝ) ∈ oneCandidateSolInterval f α γ r₀ ℓ₀ := by
  classical
  dsimp only [oneCandidateSolInterval]
  split_ifs with h
  · exact (exists_oneCandidateMaxSol f α h.1 h.2).choose_spec.choose_spec.2.2.1
  · exact mem_univ 0

/-- Initial condition `oneCandidateMaxSol f α γ r₀ ℓ₀ 0 = ℓ₀`. -/
@[simp] lemma oneCandidateMaxSol_zero (f : PositiveC1Density) (α γ r₀ ℓ₀ : ℝ) :
    oneCandidateMaxSol f α γ r₀ ℓ₀ 0 = ℓ₀ := by
  classical
  dsimp only [oneCandidateMaxSol]
  split_ifs with h
  · exact (exists_oneCandidateMaxSol f α h.1 h.2).choose_spec.choose_spec.2.2.2.1
  · rfl

/-- Domain invariance `oneCandidateMaxSol f α γ r₀ ℓ₀ t < r₀` on `oneCandidateSolInterval`. -/
lemma oneCandidateMaxSol_lt (f : PositiveC1Density) (α : ℝ) {γ : ℝ} (hγ : 0 < γ)
    {ℓ₀ r₀ : ℝ} (hℓ₀ : ℓ₀ < r₀) {t : ℝ} (ht : t ∈ oneCandidateSolInterval f α γ r₀ ℓ₀) :
    oneCandidateMaxSol f α γ r₀ ℓ₀ t < r₀ := by
  rw [oneCandidateSolInterval_of_pos f α hγ hℓ₀] at ht
  rw [oneCandidateMaxSol_of_pos f α hγ hℓ₀]
  exact ((exists_oneCandidateMaxSol f α hγ hℓ₀).choose_spec.choose_spec.2.2.2.2.1 t ht).1

/-- Pointwise derivative `HasDerivAt` along `oneCandidateMaxSol` on `oneCandidateSolInterval`. -/
lemma oneCandidateMaxSol_hasDerivAt (f : PositiveC1Density) (α : ℝ) {γ : ℝ} (hγ : 0 < γ)
    {ℓ₀ r₀ : ℝ} (hℓ₀ : ℓ₀ < r₀) {t : ℝ} (ht : t ∈ oneCandidateSolInterval f α γ r₀ ℓ₀) :
    HasDerivAt (oneCandidateMaxSol f α γ r₀ ℓ₀)
      (oneCandidateField f α γ r₀ (oneCandidateMaxSol f α γ r₀ ℓ₀ t)) t := by
  rw [oneCandidateSolInterval_of_pos f α hγ hℓ₀] at ht
  rw [oneCandidateMaxSol_of_pos f α hγ hℓ₀]
  exact ((exists_oneCandidateMaxSol f α hγ hℓ₀).choose_spec.choose_spec.2.2.2.2.1 t ht).2

/-- Maximality and uniqueness of `oneCandidateMaxSol` among open-interval solutions. -/
lemma oneCandidateMaxSol_eqOn_open (f : PositiveC1Density) (α : ℝ) {γ : ℝ} (hγ : 0 < γ)
    {ℓ₀ r₀ : ℝ} (hℓ₀ : ℓ₀ < r₀) {I : Set ℝ} {δ : ℝ → ℝ} (hI_open : IsOpen I)
    (hI_ord : I.OrdConnected) (h0I : (0 : ℝ) ∈ I) (hδ0 : δ 0 = ℓ₀)
    (hδ : ∀ t ∈ I, δ t < r₀ ∧ HasDerivAt δ (oneCandidateField f α γ r₀ (δ t)) t) :
    I ⊆ oneCandidateSolInterval f α γ r₀ ℓ₀ ∧
      EqOn δ (oneCandidateMaxSol f α γ r₀ ℓ₀) I := by
  rw [oneCandidateSolInterval_of_pos f α hγ hℓ₀, oneCandidateMaxSol_of_pos f α hγ hℓ₀]
  exact (exists_oneCandidateMaxSol f α hγ hℓ₀).choose_spec.choose_spec.2.2.2.2.2.1
    I δ hI_open hI_ord h0I hδ0 hδ

/-- Forward uniqueness of `oneCandidateMaxSol` on `[0, T)`. -/
lemma oneCandidateMaxSol_eqOn_Ico (f : PositiveC1Density) (α : ℝ) {γ : ℝ} (hγ : 0 < γ)
    {ℓ₀ r₀ : ℝ} (hℓ₀ : ℓ₀ < r₀) {T : ℝ} {δ : ℝ → ℝ} (hT : 0 < T) (hδ0 : δ 0 = ℓ₀)
    (hδ : ∀ t ∈ Ico 0 T,
      δ t < r₀ ∧ HasDerivWithinAt δ (oneCandidateField f α γ r₀ (δ t)) (Ici 0) t) :
    Ico 0 T ⊆ oneCandidateSolInterval f α γ r₀ ℓ₀ ∧
      EqOn δ (oneCandidateMaxSol f α γ r₀ ℓ₀) (Ico 0 T) := by
  rw [oneCandidateSolInterval_of_pos f α hγ hℓ₀, oneCandidateMaxSol_of_pos f α hγ hℓ₀]
  exact (exists_oneCandidateMaxSol f α hγ hℓ₀).choose_spec.choose_spec.2.2.2.2.2.2.1
    T δ hT hδ0 hδ

/-- Compact escape on `(-∞, r₀)` at any finite right endpoint `sSup J`. -/
lemma oneCandidateMaxSol_escape (f : PositiveC1Density) (α : ℝ) {γ : ℝ} (hγ : 0 < γ)
    {ℓ₀ r₀ : ℝ} (hℓ₀ : ℓ₀ < r₀)
    (hbdd : BddAbove (oneCandidateSolInterval f α γ r₀ ℓ₀)) {K : Set ℝ}
    (hK : IsCompact K) (hKU : K ⊆ Iio r₀) :
    ∀ᶠ t in 𝓝[<] (sSup (oneCandidateSolInterval f α γ r₀ ℓ₀)),
      oneCandidateMaxSol f α γ r₀ ℓ₀ t ∉ K := by
  rw [oneCandidateSolInterval_of_pos f α hγ hℓ₀] at hbdd ⊢
  rw [oneCandidateMaxSol_of_pos f α hγ hℓ₀]
  exact (exists_oneCandidateMaxSol f α hγ hℓ₀).choose_spec.choose_spec.2.2.2.2.2.2.2
    hbdd K hK hKU

/-- When `J := oneCandidateSolInterval f α γ r₀ ℓ₀` is bounded above, `0 < sSup J` and
`[0, sSup J) ⊆ J`. -/
lemma Ico_sSup_subset_oneCandidateSolInterval (f : PositiveC1Density) (α γ r₀ ℓ₀ : ℝ)
    (hbdd : BddAbove (oneCandidateSolInterval f α γ r₀ ℓ₀)) :
    0 < sSup (oneCandidateSolInterval f α γ r₀ ℓ₀) ∧
      Ico 0 (sSup (oneCandidateSolInterval f α γ r₀ ℓ₀)) ⊆
        oneCandidateSolInterval f α γ r₀ ℓ₀ := by
  set J := oneCandidateSolInterval f α γ r₀ ℓ₀
  have h0J : (0 : ℝ) ∈ J := zero_mem_oneCandidateSolInterval f α γ r₀ ℓ₀
  have hlub : IsLUB J (sSup J) := isLUB_csSup ⟨0, h0J⟩ hbdd
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (oneCandidateSolInterval_isOpen f α γ r₀ ℓ₀) 0 h0J
  rw [Real.ball_eq_Ioo, zero_sub, zero_add] at hball
  have hT_pos : 0 < sSup J :=
    lt_of_lt_of_le (half_pos hε) (hlub.1 (hball ⟨by linarith, by linarith⟩))
  refine ⟨hT_pos, fun t ht ↦ ?_⟩
  obtain ⟨s, hs, hts, -⟩ := hlub.exists_between ht.2
  exact (oneCandidateSolInterval_ordConnected f α γ r₀ ℓ₀).out h0J hs ⟨ht.1, hts.le⟩

/-- If the maximal existence interval `J` of the 1D fixed-right-candidate ODE is bounded above,
then `ℓ(t) → r₀` as `t → (sSup J)⁻`. -/
theorem oneCandidateMaxSol_tendsto_right_of_bddAbove (f : PositiveC1Density) (α : ℝ)
    {γ : ℝ} (hγ : 0 < γ) {ℓ₀ r₀ : ℝ} (hℓ₀ : ℓ₀ < r₀)
    (hbdd : BddAbove (oneCandidateSolInterval f α γ r₀ ℓ₀)) :
    Tendsto (oneCandidateMaxSol f α γ r₀ ℓ₀)
      (𝓝[<] (sSup (oneCandidateSolInterval f α γ r₀ ℓ₀))) (𝓝 r₀) := by
  set J := oneCandidateSolInterval f α γ r₀ ℓ₀
  set ℓ := oneCandidateMaxSol f α γ r₀ ℓ₀
  obtain ⟨hT_pos, hIco_sub⟩ := Ico_sSup_subset_oneCandidateSolInterval f α γ r₀ ℓ₀ hbdd
  obtain ⟨B, hBpos, hB⟩ := exists_bound_oneCandidateField f α hγ r₀
  have hlower : ∀ t ∈ Ico 0 (sSup J), ℓ₀ - B * sSup J ≤ ℓ t := by
    intro t ht
    have hIcc : Icc 0 t ⊆ J := fun s hs ↦ hIco_sub ⟨hs.1, hs.2.trans_lt ht.2⟩
    have hlip := (convex_Icc (0 : ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := ℓ) (f' := fun s ↦ oneCandidateField f α γ r₀ (ℓ s))
      (fun s hs ↦ (oneCandidateMaxSol_hasDerivAt f α hγ hℓ₀ (hIcc hs)).hasDerivWithinAt)
      (fun s _ ↦ by simpa [Real.norm_eq_abs] using hB (ℓ s))
      ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩
    have h0 : ℓ 0 = ℓ₀ := oneCandidateMaxSol_zero f α γ r₀ ℓ₀
    rw [h0, Real.norm_eq_abs, sub_zero, Real.norm_of_nonneg ht.1] at hlip
    have habs : |ℓ t - ℓ₀| ≤ B * sSup J :=
      hlip.trans (mul_le_mul_of_nonneg_left ht.2.le hBpos.le)
    linarith [(abs_le.mp habs).1]
  rw [Metric.tendsto_nhds]
  intro ε hε
  let K : Set ℝ := Icc (ℓ₀ - B * sSup J) (r₀ - ε / 2)
  have hKU : K ⊆ Iio r₀ := fun x hx ↦ lt_of_le_of_lt hx.2 (by linarith)
  have hesc := oneCandidateMaxSol_escape f α hγ hℓ₀ hbdd isCompact_Icc hKU
  filter_upwards [Ioo_mem_nhdsLT hT_pos, hesc] with t ht_Ioo ht_notK
  have ht_mem : t ∈ Ico 0 (sSup J) := ⟨ht_Ioo.1.le, ht_Ioo.2⟩
  have hlt_r₀ : ℓ t < r₀ := oneCandidateMaxSol_lt f α hγ hℓ₀ (hIco_sub ht_mem)
  have hgt_hi : r₀ - ε / 2 < ℓ t := by
    by_contra hle
    exact ht_notK ⟨hlower t ht_mem, not_lt.mp hle⟩
  rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hlt_r₀)]
  linarith

/-- Stopped 1D trajectory on `[0, ∞)`, freezing at `r₀` at the hitting time `sSup J` when `J`
fails to contain `[0, ∞)`. -/
noncomputable def stoppedTrajectory1D (f : PositiveC1Density) (α γ r₀ ℓ₀ t : ℝ) : ℝ := by
  classical
  exact if Ici (0 : ℝ) ⊆ oneCandidateSolInterval f α γ r₀ ℓ₀ then
    oneCandidateMaxSol f α γ r₀ ℓ₀ t
  else if t < sSup (oneCandidateSolInterval f α γ r₀ ℓ₀) then
    oneCandidateMaxSol f α γ r₀ ℓ₀ t
  else r₀

/-- Definitional unfolding of `stoppedTrajectory1D`. -/
theorem stoppedTrajectory1D_def (f : PositiveC1Density) (α γ r₀ ℓ₀ : ℝ) :
    stoppedTrajectory1D f α γ r₀ ℓ₀ = fun t ↦ by
      classical
      exact if Ici (0 : ℝ) ⊆ oneCandidateSolInterval f α γ r₀ ℓ₀ then
        oneCandidateMaxSol f α γ r₀ ℓ₀ t
      else if t < sSup (oneCandidateSolInterval f α γ r₀ ℓ₀) then
        oneCandidateMaxSol f α γ r₀ ℓ₀ t
      else r₀ := by
  rfl

/-- Pointwise evaluation of `stoppedTrajectory1D`. -/
@[simp, grind =] theorem stoppedTrajectory1D_apply (f : PositiveC1Density) (α γ r₀ ℓ₀ t : ℝ) :
    stoppedTrajectory1D f α γ r₀ ℓ₀ t = by
      classical
      exact if Ici (0 : ℝ) ⊆ oneCandidateSolInterval f α γ r₀ ℓ₀ then
        oneCandidateMaxSol f α γ r₀ ℓ₀ t
      else if t < sSup (oneCandidateSolInterval f α γ r₀ ℓ₀) then
        oneCandidateMaxSol f α γ r₀ ℓ₀ t
      else r₀ := by
  rfl

/-- Initial value `stoppedTrajectory1D f α γ r₀ ℓ₀ 0 = ℓ₀`. -/
lemma stoppedTrajectory1D_zero (f : PositiveC1Density) (α γ r₀ ℓ₀ : ℝ) :
    stoppedTrajectory1D f α γ r₀ ℓ₀ 0 = ℓ₀ := by
  classical
  rw [stoppedTrajectory1D_apply]
  split_ifs with hIci h0
  · exact oneCandidateMaxSol_zero f α γ r₀ ℓ₀
  · exact oneCandidateMaxSol_zero f α γ r₀ ℓ₀
  · exfalso
    have hbdd : BddAbove (oneCandidateSolInterval f α γ r₀ ℓ₀) := by
      by_contra hunb
      apply hIci
      intro t ht
      obtain ⟨s, hs, hts⟩ := not_bddAbove_iff.mp hunb t
      exact (oneCandidateSolInterval_ordConnected f α γ r₀ ℓ₀).out
        (zero_mem_oneCandidateSolInterval f α γ r₀ ℓ₀) hs ⟨ht, hts.le⟩
    exact h0 (Ico_sSup_subset_oneCandidateSolInterval f α γ r₀ ℓ₀ hbdd).1

/-- Upper bound `stoppedTrajectory1D f α γ r₀ ℓ₀ t ≤ r₀` for all `t ≥ 0` when `γ > 0` and
`ℓ₀ < r₀`. -/
lemma stoppedTrajectory1D_le_right (f : PositiveC1Density) (α : ℝ) {γ : ℝ} (hγ : 0 < γ)
    {ℓ₀ r₀ : ℝ} (hℓ₀ : ℓ₀ < r₀) {t : ℝ} (ht : 0 ≤ t) :
    stoppedTrajectory1D f α γ r₀ ℓ₀ t ≤ r₀ := by
  classical
  rw [stoppedTrajectory1D_apply]
  split_ifs with hIci hlt
  · exact (oneCandidateMaxSol_lt f α hγ hℓ₀ (hIci ht)).le
  · have hbdd : BddAbove (oneCandidateSolInterval f α γ r₀ ℓ₀) := by
      by_contra hunb
      apply hIci
      intro s hs
      obtain ⟨u, hu, hsu⟩ := not_bddAbove_iff.mp hunb s
      exact (oneCandidateSolInterval_ordConnected f α γ r₀ ℓ₀).out
        (zero_mem_oneCandidateSolInterval f α γ r₀ ℓ₀) hu ⟨hs, hsu.le⟩
    have hIco := (Ico_sSup_subset_oneCandidateSolInterval f α γ r₀ ℓ₀ hbdd).2
    exact (oneCandidateMaxSol_lt f α hγ hℓ₀ (hIco ⟨ht, hlt⟩)).le
  · exact le_rfl

/-- Stopped asymptotic position `ℓ_∞ = min(lim_{t → ∞} ℓ(t), r₀)` of the left candidate for
fixed right candidate `r₀`. -/
noncomputable def stoppedLimit1D (f : PositiveC1Density) (α γ r₀ ℓ₀ : ℝ) : ℝ := by
  classical
  exact if Ici (0 : ℝ) ⊆ oneCandidateSolInterval f α γ r₀ ℓ₀ then
    Filter.limUnder Filter.atTop (oneCandidateMaxSol f α γ r₀ ℓ₀)
  else r₀

/-- Definitional unfolding of `stoppedLimit1D`. -/
theorem stoppedLimit1D_def (f : PositiveC1Density) (α γ r₀ ℓ₀ : ℝ) :
    stoppedLimit1D f α γ r₀ ℓ₀ = by
      classical
      exact if Ici (0 : ℝ) ⊆ oneCandidateSolInterval f α γ r₀ ℓ₀ then
        Filter.limUnder Filter.atTop (oneCandidateMaxSol f α γ r₀ ℓ₀)
      else r₀ := by
  rfl

/-- Pointwise evaluation of `stoppedLimit1D`. -/
@[simp, grind =] theorem stoppedLimit1D_apply (f : PositiveC1Density) (α γ r₀ ℓ₀ : ℝ) :
    stoppedLimit1D f α γ r₀ ℓ₀ = by
      classical
      exact if Ici (0 : ℝ) ⊆ oneCandidateSolInterval f α γ r₀ ℓ₀ then
        Filter.limUnder Filter.atTop (oneCandidateMaxSol f α γ r₀ ℓ₀)
      else r₀ := by
  rfl

/-- Any `C¹` autonomous scalar ODE solution on `[0, ∞)` staying in `Iio r₀` is either
monotone increasing or antitone decreasing on `[0, ∞)`. -/
theorem oneCandidate_monotone_of_Ici (f : PositiveC1Density) (α : ℝ) {γ : ℝ} (hγ : 0 < γ)
    {ℓ₀ r₀ : ℝ} (hℓ₀ : ℓ₀ < r₀)
    (hIci : Ici (0 : ℝ) ⊆ oneCandidateSolInterval f α γ r₀ ℓ₀) :
    MonotoneOn (oneCandidateMaxSol f α γ r₀ ℓ₀) (Ici 0) ∨
      AntitoneOn (oneCandidateMaxSol f α γ r₀ ℓ₀) (Ici 0) := by
  set ℓ := oneCandidateMaxSol f α γ r₀ ℓ₀
  set v := oneCandidateField f α γ r₀
  have hv : ContDiffOn ℝ 1 v (Iio r₀) := contDiffOn_oneCandidateField f α hγ r₀
  have hℓ_sol : ∀ t ∈ Ici (0 : ℝ), ℓ t ∈ Iio r₀ ∧ HasDerivAt ℓ (v (ℓ t)) t := fun t ht ↦
    ⟨oneCandidateMaxSol_lt f α hγ hℓ₀ (hIci ht), oneCandidateMaxSol_hasDerivAt f α hγ hℓ₀ (hIci ht)⟩
  by_cases hzero : ∃ t₁ ∈ Ici (0 : ℝ), v (ℓ t₁) = 0
  · obtain ⟨t₁, ht₁, hv0⟩ := hzero
    have hconst_fwd : ∀ s ≥ 0, ℓ (t₁ + s) = ℓ t₁ := by
      have heq := ODE.eqOn_Ici_of_contDiffOn_open isOpen_Iio hv
        (γ₁ := fun s ↦ ℓ (t₁ + s)) (γ₂ := fun _ ↦ ℓ t₁)
        (fun s hs ↦ by
          have hts : t₁ + s ∈ Ici (0 : ℝ) := add_nonneg ht₁ hs
          have hd : HasDerivAt (fun τ ↦ ℓ (t₁ + τ)) (v (ℓ (t₁ + s)) * 1) s :=
            (hℓ_sol (t₁ + s) hts).2.comp s ((hasDerivAt_id s).const_add t₁)
          have hd' : HasDerivAt (fun τ ↦ ℓ (t₁ + τ)) (v (ℓ (t₁ + s))) s := by
            simpa only [mul_one] using hd
          exact ⟨(hℓ_sol (t₁ + s) hts).1, hd'.hasDerivWithinAt⟩)
        (fun _ _ ↦ ⟨(hℓ_sol t₁ ht₁).1, by
          simpa [hv0] using (hasDerivAt_const _ (ℓ t₁)).hasDerivWithinAt⟩)
        (by simp)
      intro s hs
      exact heq hs
    have hconst_bwd : ∀ s ∈ Icc 0 t₁, ℓ (t₁ - s) = ℓ t₁ := by
      by_cases h0_eq : t₁ = 0
      · intro s hs
        have hs0 : s = 0 := by linarith [hs.1, hs.2, h0_eq]
        simp [hs0]
      · have ht₁_pos : 0 < t₁ := lt_of_le_of_ne ht₁ (Ne.symm h0_eq)
        obtain ⟨_, _, -, -, -, -, -, -, huniq_Ico, -⟩ :=
          ODE.exists_maximalSolutionOn_open isOpen_Iio hv.neg (hℓ_sol t₁ ht₁).1
        have ha := (huniq_Ico t₁ (fun s ↦ ℓ (t₁ - s)) ht₁_pos (by simp)
          (fun s hs ↦ by
            have hts : t₁ - s ∈ Ici (0 : ℝ) := sub_nonneg.mpr hs.2.le
            have hd : HasDerivAt (fun τ ↦ ℓ (t₁ - τ)) (v (ℓ (t₁ - s)) * -1) s :=
              (hℓ_sol (t₁ - s) hts).2.comp s ((hasDerivAt_id s).const_sub t₁)
            have hd' : HasDerivAt (fun τ ↦ ℓ (t₁ - τ)) (-v (ℓ (t₁ - s))) s := by
              simpa only [mul_neg, mul_one] using hd
            exact ⟨(hℓ_sol (t₁ - s) hts).1, hd'.hasDerivWithinAt⟩)).2
        have hb := (huniq_Ico t₁ (fun _ ↦ ℓ t₁) ht₁_pos rfl
          (fun _ _ ↦ ⟨(hℓ_sol t₁ ht₁).1, by
            simpa [hv0] using (hasDerivAt_const _ (ℓ t₁)).hasDerivWithinAt⟩)).2
        have hbwd_Ico : EqOn (fun s ↦ ℓ (t₁ - s)) (fun _ ↦ ℓ t₁) (Ico 0 t₁) := ha.trans hb.symm
        intro s hs
        rcases eq_or_lt_of_le hs.2 with hs_eq | hslt
        · rw [hs_eq]
          have hcont : ContinuousAt (fun τ ↦ ℓ (t₁ - τ)) t₁ :=
            ((hℓ_sol (t₁ - t₁) (by simp)).2.continuousAt).comp
              ((continuous_const.sub continuous_id).continuousAt)
          have htend1 : Tendsto (fun τ ↦ ℓ (t₁ - τ)) (𝓝[<] t₁) (𝓝 (ℓ 0)) := by
            simpa using hcont.continuousWithinAt.tendsto
          have htend2 : Tendsto (fun τ ↦ ℓ (t₁ - τ)) (𝓝[<] t₁) (𝓝 (ℓ t₁)) :=
            tendsto_const_nhds.congr' (mem_of_superset (Ioo_mem_nhdsLT ht₁_pos)
              fun τ hτ ↦ (hbwd_Ico ⟨hτ.1.le, hτ.2⟩).symm)
          simpa using tendsto_nhds_unique htend1 htend2
        · exact hbwd_Ico ⟨hs.1, hslt⟩
    have hconst_all : ∀ t ≥ 0, ℓ t = ℓ₀ := by
      have hℓt₁ : ℓ t₁ = ℓ₀ := by
        have h0 : ℓ 0 = ℓ₀ := oneCandidateMaxSol_zero f α γ r₀ ℓ₀
        simpa [h0] using (hconst_bwd t₁ ⟨ht₁, le_rfl⟩).symm
      intro t ht
      rcases le_total t t₁ with hle | hge
      · have heq := hconst_bwd (t₁ - t) ⟨sub_nonneg.mpr hle, sub_le_self t₁ ht⟩
        rw [sub_sub_cancel, hℓt₁] at heq
        exact heq
      · have heq := hconst_fwd (t - t₁) (sub_nonneg.mpr hge)
        rw [add_sub_cancel, hℓt₁] at heq
        exact heq
    left
    intro a ha b hb _
    rw [hconst_all a ha, hconst_all b hb]
  · push Not at hzero
    have hcont_v : ContinuousOn (fun t ↦ v (ℓ t)) (Ici 0) :=
      hv.continuousOn.comp (fun t ht ↦ (hℓ_sol t ht).2.continuousAt.continuousWithinAt)
        (fun t ht ↦ (hℓ_sol t ht).1)
    rcases lt_or_gt_of_ne (hzero 0 le_rfl) with hneg0 | hpos0
    · right
      have hneg : ∀ t ∈ Ici (0 : ℝ), v (ℓ t) ≤ 0 := by
        intro t ht
        by_contra hpos
        push Not at hpos
        obtain ⟨c, hc, hvc⟩ := intermediate_value_Icc ht (hcont_v.mono Icc_subset_Ici_self)
          ⟨hneg0.le, hpos.le⟩
        exact hzero c (Icc_subset_Ici_self hc) hvc
      exact antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
        (fun t ht ↦ (hℓ_sol t ht).2.continuousAt.continuousWithinAt)
        (fun t ht ↦ (hℓ_sol t (interior_subset ht)).2.hasDerivWithinAt)
        (fun t ht ↦ hneg t (interior_subset ht))
    · left
      have hpos : ∀ t ∈ Ici (0 : ℝ), 0 ≤ v (ℓ t) := by
        intro t ht
        by_contra hneg
        push Not at hneg
        obtain ⟨c, hc, hvc⟩ := intermediate_value_Icc' ht (hcont_v.mono Icc_subset_Ici_self)
          ⟨hneg.le, hpos0.le⟩
        exact hzero c (Icc_subset_Ici_self hc) hvc
      exact monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
        (fun t ht ↦ (hℓ_sol t ht).2.continuousAt.continuousWithinAt)
        (fun t ht ↦ (hℓ_sol t (interior_subset ht)).2.hasDerivWithinAt)
        (fun t ht ↦ hpos t (interior_subset ht))

private lemma partialVoteShareLeft_eq_zero_of_tendsto_solution (f : PositiveC1Density)
    {α γ r₀ L : ℝ} (hα : 0 < α) (hγ : 0 < γ) {ℓ : ℝ → ℝ}
    (hℓ : ∀ t > 0, HasDerivAt ℓ (α * partialVoteShareLeft f.pdf expKernel γ (ℓ t) r₀) t)
    (htend : Tendsto ℓ atTop (𝓝 L)) :
    partialVoteShareLeft f.pdf expKernel γ L r₀ = 0 := by
  let v : ℝ → ℝ := fun x ↦ α * partialVoteShareLeft f.pdf expKernel γ x r₀
  have hv_cont : Continuous v := by
    have hcont2 := continuous_partialVoteShareLeft f expLoyaltyKernel hγ
    have h1 : Continuous (fun x : ℝ ↦ partialVoteShareLeft f.pdf expKernel γ x r₀) :=
      (hcont2.comp (continuous_id.prodMk (continuous_const (y := r₀)))).congr fun x ↦ by simp
    exact continuous_const.mul h1
  have hvL : v L = 0 :=
    scalarODE_field_eq_zero_of_tendsto hv_cont.continuousAt hℓ htend
  exact (mul_eq_zero.mp hvL).resolve_left hα.ne'

/-- Whenever `oneCandidateMaxSol` exists on `[0, ∞)` (`α > 0`, `γ > 0`, `ℓ₀ < r₀`) and
converges to `L` as `t → ∞`, `L` is an equilibrium (`∂S_L/∂ℓ(L, r₀) = 0`). -/
theorem partialVoteShareLeft_stoppedLimit1D_eq_zero_of_tendsto (f : PositiveC1Density)
    {α γ r₀ ℓ₀ L : ℝ} (hα : 0 < α) (hγ : 0 < γ) (hℓ₀ : ℓ₀ < r₀)
    (hIci : Ici (0 : ℝ) ⊆ oneCandidateSolInterval f α γ r₀ ℓ₀)
    (htend : Tendsto (oneCandidateMaxSol f α γ r₀ ℓ₀) atTop (𝓝 L)) :
    partialVoteShareLeft f.pdf expKernel γ (stoppedLimit1D f α γ r₀ ℓ₀) r₀ = 0 := by
  have hlim : stoppedLimit1D f α γ r₀ ℓ₀ = L := by
    rw [stoppedLimit1D_apply]
    split_ifs
    exact htend.limUnder_eq
  rw [hlim]
  exact partialVoteShareLeft_eq_zero_of_tendsto_solution f hα hγ
    (fun t ht ↦ oneCandidateMaxSol_hasDerivAt f α hγ hℓ₀ (hIci ht.le)) htend

/-- If `∂S_L/∂ℓ(x, r₀) > 0` for all `x ∈ [ℓ₀, r₀]` (`α > 0`, `γ > 0`, `ℓ₀ < r₀`), then the
stopped limit equals `r₀`. -/
theorem stoppedLimit1D_eq_right_of_forall_pos (f : PositiveC1Density) {α γ r₀ ℓ₀ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hℓ₀ : ℓ₀ < r₀)
    (hpos : ∀ x ∈ Icc ℓ₀ r₀, 0 < partialVoteShareLeft f.pdf expKernel γ x r₀) :
    stoppedLimit1D f α γ r₀ ℓ₀ = r₀ := by
  by_cases hIci : Ici (0 : ℝ) ⊆ oneCandidateSolInterval f α γ r₀ ℓ₀
  · exfalso
    have hderiv0 : 0 < deriv (oneCandidateMaxSol f α γ r₀ ℓ₀) 0 := by
      rw [(oneCandidateMaxSol_hasDerivAt f α hγ hℓ₀ (hIci le_rfl)).deriv,
        oneCandidateMaxSol_zero, oneCandidateField_apply]
      exact mul_pos hα (hpos ℓ₀ ⟨le_rfl, hℓ₀.le⟩)
    set ℓ := oneCandidateMaxSol f α γ r₀ ℓ₀
    have hℓ0 : ℓ 0 = ℓ₀ := oneCandidateMaxSol_zero f α γ r₀ ℓ₀
    have hmono : MonotoneOn ℓ (Ici 0) := by
      rcases oneCandidate_monotone_of_Ici f α hγ hℓ₀ hIci with hm | ha
      · exact hm
      · exfalso
        have hsub : Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ := fun _ hr ↦ ne_of_gt (mem_Ioi.mp hr)
        have hd0_at : HasDerivAt ℓ (deriv ℓ 0) 0 := by
          rw [(oneCandidateMaxSol_hasDerivAt f α hγ hℓ₀ (hIci le_rfl)).deriv]
          exact oneCandidateMaxSol_hasDerivAt f α hγ hℓ₀ (hIci le_rfl)
        have hslope : Tendsto (slope ℓ 0) (𝓝[>] 0) (𝓝 (deriv ℓ 0)) :=
          (hasDerivAt_iff_tendsto_slope.mp hd0_at).mono_left (nhdsWithin_mono 0 hsub)
        obtain ⟨t, ht_pos_slope, ht_Ioo⟩ :=
          ((hslope.eventually (Ioi_mem_nhds hderiv0)).and (Ioo_mem_nhdsGT zero_lt_one)).exists
        have hle : ℓ t ≤ ℓ 0 := ha le_rfl ht_Ioo.1.le ht_Ioo.1.le
        have hslope_le : slope ℓ 0 t ≤ 0 := by
          rw [slope_def_field]
          exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) (sub_nonneg.mpr ht_Ioo.1.le)
        linarith
    have hlower : ∀ t ≥ 0, ℓ₀ ≤ ℓ t := fun t ht ↦ by
      have h := hmono le_rfl ht ht
      rwa [hℓ0] at h
    have hupper : ∀ t ≥ 0, ℓ t ≤ r₀ := fun t ht ↦
      (oneCandidateMaxSol_lt f α hγ hℓ₀ (hIci ht)).le
    obtain ⟨L, htend⟩ := scalarODE_tendsto_of_monotoneOn_Ici hmono hupper
    have hL_ge : ℓ₀ ≤ L := ge_of_tendsto htend (eventually_atTop.mpr ⟨0, hlower⟩)
    have hL_le : L ≤ r₀ := le_of_tendsto htend (eventually_atTop.mpr ⟨0, hupper⟩)
    have hzero := partialVoteShareLeft_eq_zero_of_tendsto_solution f hα hγ
      (fun t ht ↦ oneCandidateMaxSol_hasDerivAt f α hγ hℓ₀ (hIci ht.le)) htend
    exact (hpos L ⟨hL_ge, hL_le⟩).ne' hzero
  · rw [stoppedLimit1D_apply]
    split_ifs
    rfl

/-- Upper barrier trapping: if `b ∈ (ℓ₀, r₀)` satisfies `∂S_L/∂ℓ(b, r₀) ≤ 0` (`α > 0`, `γ > 0`),
then `oneCandidateMaxSol` exists for all `t ≥ 0` and stays strictly below `b`. -/
theorem oneCandidate_lt_of_nonpos_at (f : PositiveC1Density) {α γ r₀ ℓ₀ b : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hb : b ∈ Ioo ℓ₀ r₀)
    (hb_nonpos : partialVoteShareLeft f.pdf expKernel γ b r₀ ≤ 0) :
    Ici (0 : ℝ) ⊆ oneCandidateSolInterval f α γ r₀ ℓ₀ ∧
      ∀ t ≥ 0, oneCandidateMaxSol f α γ r₀ ℓ₀ t < b := by
  have hℓ₀ : ℓ₀ < r₀ := hb.1.trans hb.2
  set J := oneCandidateSolInterval f α γ r₀ ℓ₀
  set ℓ := oneCandidateMaxSol f α γ r₀ ℓ₀
  have hinit0 : ℓ 0 = ℓ₀ := oneCandidateMaxSol_zero f α γ r₀ ℓ₀
  have hsol_J : ∀ t ∈ J, ℓ t ∈ Iio r₀ ∧ HasDerivAt ℓ (oneCandidateField f α γ r₀ (ℓ t)) t :=
    fun t ht ↦ ⟨oneCandidateMaxSol_lt f α hγ hℓ₀ ht, oneCandidateMaxSol_hasDerivAt f α hγ hℓ₀ ht⟩
  have hlt_on_J : ∀ t ∈ J ∩ Ici 0, ℓ t < b := by
    rcases eq_or_lt_of_le hb_nonpos with hb_eq | hb_lt
    · have hne : ∀ t ∈ J, ℓ t ≠ b := scalarODE_ne_eq_of_field_eq_zero isOpen_Iio
        (contDiffOn_oneCandidateField f α hγ r₀) hb.2
        (by simp only [oneCandidateField_apply, hb_eq, mul_zero])
        (oneCandidateSolInterval_isOpen f α γ r₀ ℓ₀)
        (oneCandidateSolInterval_ordConnected f α γ r₀ ℓ₀)
        (zero_mem_oneCandidateSolInterval f α γ r₀ ℓ₀)
        (by rw [hinit0]; exact hb.1.ne) hsol_J
      intro t ht
      by_contra hge
      push Not at hge
      have hIcc_J : Icc 0 t ⊆ J := fun s hs ↦
        (oneCandidateSolInterval_ordConnected f α γ r₀ ℓ₀).out
          (zero_mem_oneCandidateSolInterval f α γ r₀ ℓ₀) ht.1 hs
      have hcont : ContinuousOn ℓ (Icc 0 t) := fun s hs ↦
        (oneCandidateMaxSol_hasDerivAt f α hγ hℓ₀ (hIcc_J hs)).continuousAt.continuousWithinAt
      obtain ⟨c, hc, hcb⟩ := intermediate_value_Icc ht.2 hcont
        ⟨by rw [hinit0]; exact hb.1.le, hge⟩
      exact hne c (hIcc_J hc) hcb
    · exact scalarODE_lt_barrier_of_field_neg (U := Iio r₀) (v := oneCandidateField f α γ r₀)
        (x := ℓ) (mul_neg_of_pos_of_neg hα hb_lt)
        (oneCandidateSolInterval_ordConnected f α γ r₀ ℓ₀)
        (zero_mem_oneCandidateSolInterval f α γ r₀ ℓ₀)
        (by rw [hinit0]; exact hb.1) hsol_J
  have hIci_sub : Ici (0 : ℝ) ⊆ J := by
    have hunb : ¬ BddAbove J := by
      intro hbdd
      obtain ⟨hT_pos, hIco_sub⟩ := Ico_sSup_subset_oneCandidateSolInterval f α γ r₀ ℓ₀ hbdd
      obtain ⟨B, hBpos, hB⟩ := exists_bound_oneCandidateField f α hγ r₀
      let K : Set ℝ := Icc (ℓ₀ - B * sSup J) b
      have hKU : K ⊆ Iio r₀ := fun x hx ↦ lt_of_le_of_lt hx.2 hb.2
      have hesc := oneCandidateMaxSol_escape f α hγ hℓ₀ hbdd isCompact_Icc hKU
      obtain ⟨t, ht_Ioo, ht_notK⟩ :=
        (Filter.Eventually.and (Ioo_mem_nhdsLT hT_pos) hesc).exists
      have ht_mem : t ∈ Ico 0 (sSup J) := ⟨ht_Ioo.1.le, ht_Ioo.2⟩
      have hIcc : Icc 0 t ⊆ J := fun s hs ↦ hIco_sub ⟨hs.1, hs.2.trans_lt ht_mem.2⟩
      have hlip := (convex_Icc (0 : ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := ℓ) (f' := fun s ↦ oneCandidateField f α γ r₀ (ℓ s))
        (fun s hs ↦ (oneCandidateMaxSol_hasDerivAt f α hγ hℓ₀ (hIcc hs)).hasDerivWithinAt)
        (fun s _ ↦ by simpa [Real.norm_eq_abs] using hB (ℓ s))
        ⟨le_rfl, ht_mem.1⟩ ⟨ht_mem.1, le_rfl⟩
      rw [hinit0, Real.norm_eq_abs, sub_zero, Real.norm_of_nonneg ht_mem.1] at hlip
      have hlow : ℓ₀ - B * sSup J ≤ ℓ t := by
        have habs : |ℓ t - ℓ₀| ≤ B * sSup J :=
          hlip.trans (mul_le_mul_of_nonneg_left ht_mem.2.le hBpos.le)
        linarith [(abs_le.mp habs).1]
      exact ht_notK ⟨hlow, (hlt_on_J t ⟨hIco_sub ht_mem, ht_mem.1⟩).le⟩
    intro t ht
    obtain ⟨s, hs, hts⟩ := not_bddAbove_iff.mp hunb t
    exact (oneCandidateSolInterval_ordConnected f α γ r₀ ℓ₀).out
      (zero_mem_oneCandidateSolInterval f α γ r₀ ℓ₀) hs ⟨ht, hts.le⟩
  exact ⟨hIci_sub, fun t ht ↦ hlt_on_J t ⟨hIci_sub ht, ht⟩⟩

private lemma oneCandidate_ge_of_nonneg_at (f : PositiveC1Density) {α γ r₀ ℓ₀ a : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (ha : a < ℓ₀) (hℓ₀ : ℓ₀ < r₀)
    (ha_nonneg : 0 ≤ partialVoteShareLeft f.pdf expKernel γ a r₀) :
    ∀ t ∈ oneCandidateSolInterval f α γ r₀ ℓ₀ ∩ Ici 0,
      a ≤ oneCandidateMaxSol f α γ r₀ ℓ₀ t := by
  set J := oneCandidateSolInterval f α γ r₀ ℓ₀
  set ℓ := oneCandidateMaxSol f α γ r₀ ℓ₀
  have hinit0 : ℓ 0 = ℓ₀ := oneCandidateMaxSol_zero f α γ r₀ ℓ₀
  have ha_lt_r₀ : a < r₀ := ha.trans hℓ₀
  have hsol_J : ∀ t ∈ J, ℓ t ∈ Iio r₀ ∧ HasDerivAt ℓ (oneCandidateField f α γ r₀ (ℓ t)) t :=
    fun t ht ↦ ⟨oneCandidateMaxSol_lt f α hγ hℓ₀ ht, oneCandidateMaxSol_hasDerivAt f α hγ hℓ₀ ht⟩
  rcases eq_or_lt_of_le ha_nonneg with ha_eq | ha_pos
  · have hne : ∀ t ∈ J, ℓ t ≠ a := scalarODE_ne_eq_of_field_eq_zero isOpen_Iio
      (contDiffOn_oneCandidateField f α hγ r₀) ha_lt_r₀
      (by simp only [oneCandidateField_apply, ← ha_eq, mul_zero])
      (oneCandidateSolInterval_isOpen f α γ r₀ ℓ₀)
      (oneCandidateSolInterval_ordConnected f α γ r₀ ℓ₀)
      (zero_mem_oneCandidateSolInterval f α γ r₀ ℓ₀)
      (by rw [hinit0]; exact ha.ne') hsol_J
    intro t ht
    by_contra hlt
    push Not at hlt
    have hIcc_J : Icc 0 t ⊆ J := fun s hs ↦
      (oneCandidateSolInterval_ordConnected f α γ r₀ ℓ₀).out
        (zero_mem_oneCandidateSolInterval f α γ r₀ ℓ₀) ht.1 hs
    have hcont : ContinuousOn ℓ (Icc 0 t) := fun s hs ↦
      (oneCandidateMaxSol_hasDerivAt f α hγ hℓ₀ (hIcc_J hs)).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hca⟩ := intermediate_value_Icc' ht.2 hcont
      ⟨hlt.le, by rw [hinit0]; exact ha.le⟩
    exact hne c (hIcc_J hc) hca
  · exact fun t ht ↦ (scalarODE_gt_barrier_of_field_pos (U := Iio r₀)
      (v := oneCandidateField f α γ r₀) (x := ℓ) (mul_pos hα ha_pos)
      (oneCandidateSolInterval_ordConnected f α γ r₀ ℓ₀)
      (zero_mem_oneCandidateSolInterval f α γ r₀ ℓ₀)
      (by rw [hinit0]; exact ha) hsol_J t ht).le

/-- Two-sided equilibrium trapping: if `a ≤ ℓ₀ < b < r₀` with `∂S_L/∂ℓ(a, r₀) ≥ 0` and
`∂S_L/∂ℓ(b, r₀) ≤ 0` (`α > 0`, `γ > 0`), then `oneCandidateMaxSol` exists for all `t ≥ 0`,
remains inside `[a, b]`, converges to `stoppedLimit1D f α γ r₀ ℓ₀ ∈ [a, b]`, and satisfies
`∂S_L/∂ℓ(stoppedLimit1D f α γ r₀ ℓ₀, r₀) = 0`. -/
theorem oneCandidate_mem_Icc_of_nonneg_nonpos (f : PositiveC1Density) {α γ r₀ ℓ₀ a b : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (ha_le : a ≤ ℓ₀) (hb_gt : ℓ₀ < b) (hb_lt : b < r₀)
    (ha_nonneg : 0 ≤ partialVoteShareLeft f.pdf expKernel γ a r₀)
    (hb_nonpos : partialVoteShareLeft f.pdf expKernel γ b r₀ ≤ 0) :
    Ici (0 : ℝ) ⊆ oneCandidateSolInterval f α γ r₀ ℓ₀ ∧
      (∀ t ≥ 0, oneCandidateMaxSol f α γ r₀ ℓ₀ t ∈ Icc a b) ∧
      Tendsto (oneCandidateMaxSol f α γ r₀ ℓ₀) atTop (𝓝 (stoppedLimit1D f α γ r₀ ℓ₀)) ∧
      stoppedLimit1D f α γ r₀ ℓ₀ ∈ Icc a b ∧
      partialVoteShareLeft f.pdf expKernel γ (stoppedLimit1D f α γ r₀ ℓ₀) r₀ = 0 := by
  have hℓ₀ : ℓ₀ < r₀ := hb_gt.trans hb_lt
  obtain ⟨hIci, hlt_b⟩ := oneCandidate_lt_of_nonpos_at f hα hγ ⟨hb_gt, hb_lt⟩ hb_nonpos
  have hge_a : ∀ t ≥ 0, a ≤ oneCandidateMaxSol f α γ r₀ ℓ₀ t := by
    rcases eq_or_lt_of_le ha_le with rfl | ha_lt
    · intro t ht
      rcases eq_or_lt_of_le ha_nonneg with ha0 | hapos
      · have hconst := (oneCandidateMaxSol_eqOn_Ico f α hγ hℓ₀ (by linarith : 0 < t + 1) rfl
          (fun _ _ ↦ ⟨hℓ₀, by
            simp only [oneCandidateField_apply, ← ha0, mul_zero]
            exact (hasDerivAt_const _ a).hasDerivWithinAt⟩)).2
        exact (hconst ⟨ht, by linarith⟩).le
      · rcases oneCandidate_monotone_of_Ici f α hγ hℓ₀ hIci with hm | ha
        · have h := hm le_rfl ht ht
          rwa [oneCandidateMaxSol_zero] at h
        · exfalso
          have hsub : Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ := fun _ hr ↦ ne_of_gt (mem_Ioi.mp hr)
          have hd0 : 0 < deriv (oneCandidateMaxSol f α γ r₀ a) 0 := by
            rw [(oneCandidateMaxSol_hasDerivAt f α hγ hℓ₀ (hIci le_rfl)).deriv,
              oneCandidateMaxSol_zero, oneCandidateField_apply]
            exact mul_pos hα hapos
          have hd0_at : HasDerivAt (oneCandidateMaxSol f α γ r₀ a)
              (deriv (oneCandidateMaxSol f α γ r₀ a) 0) 0 := by
            rw [(oneCandidateMaxSol_hasDerivAt f α hγ hℓ₀ (hIci le_rfl)).deriv]
            exact oneCandidateMaxSol_hasDerivAt f α hγ hℓ₀ (hIci le_rfl)
          have hslope : Tendsto (slope (oneCandidateMaxSol f α γ r₀ a) 0) (𝓝[>] 0)
              (𝓝 (deriv (oneCandidateMaxSol f α γ r₀ a) 0)) :=
            (hasDerivAt_iff_tendsto_slope.mp hd0_at).mono_left (nhdsWithin_mono 0 hsub)
          obtain ⟨s, hs_pos, hs_Ioo⟩ :=
            ((hslope.eventually (Ioi_mem_nhds hd0)).and (Ioo_mem_nhdsGT zero_lt_one)).exists
          have hs_le := ha le_rfl hs_Ioo.1.le hs_Ioo.1.le
          simp only [oneCandidateMaxSol_zero] at hs_le
          rw [slope_def_field, oneCandidateMaxSol_zero, sub_zero] at hs_pos
          have hle0 : (oneCandidateMaxSol f α γ r₀ a s - a) / s ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs_le) hs_Ioo.1.le
          linarith
    · exact fun t ht ↦ oneCandidate_ge_of_nonneg_at f hα hγ ha_lt hℓ₀ ha_nonneg t ⟨hIci ht, ht⟩
  have hmem : ∀ t ≥ 0, oneCandidateMaxSol f α γ r₀ ℓ₀ t ∈ Icc a b := fun t ht ↦
    ⟨hge_a t ht, (hlt_b t ht).le⟩
  set ℓ := oneCandidateMaxSol f α γ r₀ ℓ₀
  have hexists_lim : ∃ L : ℝ, Tendsto ℓ atTop (𝓝 L) := by
    rcases oneCandidate_monotone_of_Ici f α hγ hℓ₀ hIci with hm | ha
    · exact scalarODE_tendsto_of_monotoneOn_Ici hm fun t ht ↦ (hmem t ht).2
    · exact scalarODE_tendsto_of_antitoneOn_Ici ha fun t ht ↦ (hmem t ht).1
  obtain ⟨L, hL⟩ := hexists_lim
  have hlim_eq : stoppedLimit1D f α γ r₀ ℓ₀ = L := by
    rw [stoppedLimit1D_apply]
    split_ifs
    exact hL.limUnder_eq
  have htend_stopped : Tendsto ℓ atTop (𝓝 (stoppedLimit1D f α γ r₀ ℓ₀)) := hlim_eq ▸ hL
  have hL_mem : stoppedLimit1D f α γ r₀ ℓ₀ ∈ Icc a b :=
    isClosed_Icc.mem_of_tendsto htend_stopped (eventually_atTop.mpr ⟨0, fun t ht ↦ hmem t ht⟩)
  have hL_zero := partialVoteShareLeft_stoppedLimit1D_eq_zero_of_tendsto f hα hγ hℓ₀ hIci
    htend_stopped
  exact ⟨hIci, hmem, htend_stopped, hL_mem, hL_zero⟩

end Papers.arxiv_2302_07993
