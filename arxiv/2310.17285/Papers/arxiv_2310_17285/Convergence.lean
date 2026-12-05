module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alberto De Marchi, "Mixed-integer linearity in nonlinear optimization: a trust region approach",
arXiv:2310.17285 (v1), https://arxiv.org/abs/2310.17285. Original paper copyright (c) 2023 Alberto
De Marchi, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import «Papers».arxiv_2310_17285.BoundedRadius

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Topology.Sequences

/-!
# Global Convergence and Finite Termination of SMIL (`arXiv:2310.17285v1`)

This module formalizes the main global convergence theorem and finite $\varepsilon$-critical
termination corollary from Section 3.2 of Alberto De Marchi, *Mixed-integer linearity in nonlinear
optimization: a trust region approach* (`arXiv:2310.17285v1`), verified under standard Lean axioms:

- Objective lower-boundedness dichotomy along SMIL trajectories
  (`IsSMILTrajectory.tendsto_critMeasure_zero_of_bddBelow_range`,
  `IsSMILTrajectory.tendsto_atBot_or_tendsto_critMeasure_zero`) and subsequential criticality
  whenever accepted radii stay bounded away from zero (`isCritical_of_subseq_bounded_radius`).
- Trajectory-specific global convergence under the reset trust-region radius update rule in
  `\eqref{eq:TRupdate}` (`convergence_to_critical_of_reset`), the three-way outcome classification
  `IsSMILResetOutcome` with pairwise disjointness (`isSMILOutcome_pairwise_disjoint`) and
  unconditional existence (`exists_smil_reset_outcome`), and unconditional criticality of convergent
  sequences in the purely continuous case `I = ∅` (`convergence_to_critical_of_isEmpty_tendsto`)
  for Theorem `\label{thm:convergence2critical}`.
- Nonexistence of infinite trajectories and finite $\varepsilon$-critical termination for any
  $\varepsilon > 0$ when $f$ is bounded below over $\mathcal{X}$
  (`not_exists_infinite_eps_trajectory`, `exists_finite_eps_critical_of_bddBelow`).
- Non-degenerate joint-hypothesis witnesses for finite terminating runs and infinite reset-rule
  trajectories (`nonvacuity_smil_finite_run`, `nonvacuity_smil_reset_trajectory`).

## Main declarations

- `Papers.«arxiv-2310.17285».IsSMILTrajectory.tendsto_critMeasure_zero_of_bddBelow_range`,
  `Papers.«arxiv-2310.17285».IsSMILTrajectory.tendsto_atBot_or_tendsto_critMeasure_zero`,
  `Papers.«arxiv-2310.17285».isCritical_of_subseq_bounded_radius`.
- `Papers.«arxiv-2310.17285».IsSMILResetOutcome`,
  `Papers.«arxiv-2310.17285».isSMILResetOutcome_def`,
  `Papers.«arxiv-2310.17285».isSMILOutcome_pairwise_disjoint`,
  `Papers.«arxiv-2310.17285».convergence_to_critical_of_reset`,
  `Papers.«arxiv-2310.17285».exists_smil_reset_outcome`,
  `Papers.«arxiv-2310.17285».convergence_to_critical_of_isEmpty_tendsto`.
- `Papers.«arxiv-2310.17285».not_exists_infinite_eps_trajectory`,
  `Papers.«arxiv-2310.17285».exists_finite_eps_critical_of_bddBelow`.
- `Papers.«arxiv-2310.17285».nonvacuity_smil_finite_run`,
  `Papers.«arxiv-2310.17285».nonvacuity_smil_reset_trajectory`.

## Source correspondence

Corresponds to `manuscript.tex` (`arXiv:2310.17285v1`),
Section 3.2:
- Theorem `\label{thm:convergence2critical}` (`manuscript.tex:877-891`):
  `isCritical_of_subseq_bounded_radius`, `IsSMILResetOutcome`, `isSMILOutcome_pairwise_disjoint`,
  `convergence_to_critical_of_reset`, `exists_smil_reset_outcome`,
  `convergence_to_critical_of_isEmpty_tendsto`.
- Finite $\varepsilon$-critical termination corollary (`manuscript.tex:943-945`):
  `not_exists_infinite_eps_trajectory`, `exists_finite_eps_critical_of_bddBelow`.

## Formalization notes

Unqualified Theorem `\label{thm:convergence2critical}`(iii) fails under the three-branch update
rule in `\eqref{eq:TRupdate}` without a positive reset floor (see
`counterexample_noncritical_bounded_radius_and_convergence` in `ErrataCounterexamples.lean`).
Under the reset radius update rule in `\eqref{eq:TRupdate}`, `convergence_to_critical_of_reset`
and `exists_smil_reset_outcome` establish the full unconditional theorem with criticality of every
accumulation point, and `convergence_to_critical_of_isEmpty_tendsto` covers convergent sequences
under either update rule when `I = ∅`. See `Papers/arxiv-2310.17285/README.md`
(`## Formalization Notes`) for full details.
-/

public section

open Filter Set
open scoped BigOperators InnerProductSpace NNReal Topology

namespace Papers.arxiv_2310_17285

/-! ### Global convergence to critical points (`thm:convergence2critical`) -/

section GlobalConvergence

variable {n : ℕ} {I : Finset (Fin n)}

private lemma antitone_tendsto_atTop_atBot_of_not_bddBelow
    {m : ℕ → ℝ} (hm : Antitone m) (hnot : ¬ BddBelow (Set.range m)) :
    Tendsto m atTop atBot := by
  rw [Filter.tendsto_atTop_atBot]
  intro b
  have hex : ∃ k : ℕ, m k ≤ b := by
    by_contra h
    push Not at h
    exact hnot ⟨b, by rintro _ ⟨k, rfl⟩; exact (h k).le⟩
  obtain ⟨K, hK⟩ := hex
  exact ⟨K, fun k hk ↦ (hm hk).trans hK⟩

/-- When `BddBelow (Set.range (fun k ↦ f (x k)))` along an `IsSMILTrajectory`, the merit and
objective sequences converge to a common finite limit `fstar` and `Ψ k → 0`. -/
theorem IsSMILTrajectory.tendsto_critMeasure_zero_of_bddBelow_range
    {p : PLNorm n I} {X : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {ϱ κ κm ε : ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {m Δinit Δacc Ψ a : ℕ → ℝ}
    (hϱ : 0 < ϱ) (hκm0 : 0 < κm) (hκm1 : κm ≤ 1)
    (htraj : IsSMILTrajectory p X f ϱ κ κm ε x m Δinit Δacc Ψ a)
    (hbdd_range : BddBelow (Set.range (fun k ↦ f (x k)))) :
    (∃ fstar : ℝ, Tendsto m atTop (𝓝 fstar) ∧
      Tendsto (fun k ↦ f (x k)) atTop (𝓝 fstar)) ∧
      Summable Ψ ∧ Tendsto Ψ atTop (𝓝 0) := by
  obtain ⟨L, hL⟩ := hbdd_range
  have hL_m : ∀ k : ℕ, L ≤ m k := fun k ↦
    le_trans (hL ⟨k, rfl⟩) (htraj.obj_le_merit hϱ hκm0 hκm1 k)
  have hbdd_m : BddBelow (Set.range m) := ⟨L, by rintro _ ⟨k, rfl⟩; exact hL_m k⟩
  let fstar : ℝ := ⨅ k, m k
  have hm_tendsto : Tendsto m atTop (𝓝 fstar) :=
    tendsto_atTop_ciInf (htraj.antitone_merit hϱ hκm0 hκm1) hbdd_m
  have hm_succ_tendsto : Tendsto (fun k ↦ m (k + 1)) atTop (𝓝 fstar) :=
    hm_tendsto.comp (tendsto_add_atTop_nat 1)
  have hf_succ_eq : (fun k ↦ f (x (k + 1))) = fun k ↦ (m (k + 1) - (1 - κm) * m k) / κm := by
    funext k
    have hmnext := (htraj.2.2.2 k).2.2.2.2.2.2.1
    field_simp [hκm0.ne']
    linarith
  have hf_succ_tendsto : Tendsto (fun k ↦ f (x (k + 1))) atTop (𝓝 fstar) := by
    rw [hf_succ_eq]
    have hlim :
        Tendsto (fun k ↦ (m (k + 1) - (1 - κm) * m k) / κm) atTop
          (𝓝 ((fstar - (1 - κm) * fstar) / κm)) :=
      (hm_succ_tendsto.sub (hm_tendsto.const_mul (1 - κm))).div_const κm
    have hsimp : (fstar - (1 - κm) * fstar) / κm = fstar := by
      field_simp [hκm0.ne']
      ring
    rwa [hsimp] at hlim
  have hfstar_le : ∀ k : ℕ, fstar ≤ m k := fun k ↦ ciInf_le hbdd_m k
  have hκmϱ : 0 < κm * ϱ := mul_pos hκm0 hϱ
  have hpartial : ∀ N : ℕ, ∑ k ∈ Finset.range N, Ψ k ≤ (m 0 - fstar) / (κm * ϱ) := by
    intro N
    rw [le_div_iff₀' hκmϱ]
    calc (κm * ϱ) * ∑ k ∈ Finset.range N, Ψ k
        = ∑ k ∈ Finset.range N, κm * ϱ * Ψ k := Finset.mul_sum _ _ _
      _ ≤ ∑ k ∈ Finset.range N, (m k - m (k + 1)) := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            linarith [(htraj.merit_sandwich hϱ hκm0 hκm1 k).2]
      _ = m 0 - m N := Finset.sum_range_sub' m N
      _ ≤ m 0 - fstar := by linarith [hfstar_le N]
  have hsum : Summable Ψ := summable_of_sum_range_le htraj.critMeasure_nonneg hpartial
  exact ⟨⟨fstar, hm_tendsto, (tendsto_add_atTop_iff_nat 1).mp hf_succ_tendsto⟩,
    hsum, hsum.tendsto_atTop_zero⟩

/-- Dichotomy for any `IsSMILTrajectory`: either `f (x k) → -∞` (`atBot`), or `m` and `f (x k)`
converge to a common finite limit `fstar` and `Ψ k → 0`. -/
theorem IsSMILTrajectory.tendsto_atBot_or_tendsto_critMeasure_zero
    {p : PLNorm n I} {X : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {ϱ κ κm ε : ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {m Δinit Δacc Ψ a : ℕ → ℝ}
    (hϱ : 0 < ϱ) (hκm0 : 0 < κm) (hκm1 : κm ≤ 1)
    (htraj : IsSMILTrajectory p X f ϱ κ κm ε x m Δinit Δacc Ψ a) :
    Tendsto (fun k ↦ f (x k)) atTop atBot ∨
      ((∃ fstar : ℝ, Tendsto m atTop (𝓝 fstar) ∧
        Tendsto (fun k ↦ f (x k)) atTop (𝓝 fstar)) ∧
        Summable Ψ ∧ Tendsto Ψ atTop (𝓝 0)) := by
  by_cases hbdd_range : BddBelow (Set.range (fun k ↦ f (x k)))
  · exact Or.inr (htraj.tendsto_critMeasure_zero_of_bddBelow_range hϱ hκm0 hκm1 hbdd_range)
  · left
    have hnot_m : ¬ BddBelow (Set.range m) := by
      rintro ⟨L, hL⟩
      let B : ℝ := min L ((L - (1 - κm) * m 0) / κm)
      refine hbdd_range ⟨B, ?_⟩
      rintro _ ⟨k, rfl⟩
      cases k with
      | zero =>
        have h0 : L ≤ m 0 := @hL (m 0) ⟨0, rfl⟩
        have hm0 : m 0 = f (x 0) := htraj.2.1
        dsimp only
        rw [← hm0]
        exact (min_le_left _ _).trans h0
      | succ k =>
        have hmk1 : L ≤ m (k + 1) := @hL (m (k + 1)) ⟨k + 1, rfl⟩
        have hmk_le : m k ≤ m 0 := (htraj.antitone_merit hϱ hκm0 hκm1) (Nat.zero_le k)
        have hmnext : m (k + 1) = (1 - κm) * m k + κm * f (x (k + 1)) :=
          (htraj.2.2.2 k).2.2.2.2.2.2.1
        have h1m : 0 ≤ 1 - κm := sub_nonneg.mpr hκm1
        have hnum : L - (1 - κm) * m 0 ≤ κm * f (x (k + 1)) := by
          nlinarith
        have hdiv : (L - (1 - κm) * m 0) / κm ≤ f (x (k + 1)) :=
          (div_le_iff₀' hκm0).mpr hnum
        exact (min_le_right _ _).trans hdiv
    have hm_bot : Tendsto m atTop atBot :=
      antitone_tendsto_atTop_atBot_of_not_bddBelow (htraj.antitone_merit hϱ hκm0 hκm1) hnot_m
    rw [Filter.tendsto_atTop_atBot] at hm_bot ⊢
    intro b
    obtain ⟨K, hK⟩ := hm_bot b
    exact ⟨K, fun k hk ↦ (htraj.obj_le_merit hϱ hκm0 hκm1 k).trans (hK k hk)⟩

/-- If `Ψ k → 0` along an `IsSMILTrajectory` and a subsequence `x ∘ φ` converges to `xinf` with
accepted radii `Δacc ∘ φ` bounded below by a positive constant, then `xinf` is feasible and
critical. -/
theorem isCritical_of_subseq_bounded_radius
    {Pbar : Set (EuclideanSpace ℝ (Fin n))}
    (hPbar_closed : IsClosed Pbar) (hPbar_conv : Convex ℝ Pbar)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hC1 : IsC1LocLipGrad f)
    (hlin : IsLinearInIntVars I f) (hbdd : HasBoundedIntVars I (mixedIntSet Pbar I))
    {p : PLNorm n I} {ϱ κ κm ε : ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {m Δinit Δacc Ψ a : ℕ → ℝ}
    (htraj : IsSMILTrajectory p (mixedIntSet Pbar I) f ϱ κ κm ε x m Δinit Δacc Ψ a)
    (hΨ_zero : Tendsto Ψ atTop (𝓝 0))
    {xinf : EuclideanSpace ℝ (Fin n)} {φ : ℕ → ℕ}
    (hφ_mono : StrictMono φ) (hφ_tendsto : Tendsto (x ∘ φ) atTop (𝓝 xinf))
    (hΔlb : ∃ Δlb > 0, ∀ j : ℕ, Δlb ≤ Δacc (φ j)) :
    xinf ∈ mixedIntSet Pbar I ∧ IsCritical p (mixedIntSet Pbar I) f xinf := by
  let X := mixedIntSet Pbar I
  have hx_phi_mem : ∀ j : ℕ, x (φ j) ∈ X := fun j ↦ htraj.mem_feasible (φ j)
  have hxinf_mem : xinf ∈ X :=
    (isClosed_mixedIntSet hPbar_closed I).mem_of_tendsto hφ_tendsto
      (Filter.Eventually.of_forall hx_phi_mem)
  refine ⟨hxinf_mem, ?_⟩
  obtain ⟨Δlb, hΔlb_pos, hΔlb⟩ := hΔlb
  by_contra hnc
  obtain ⟨δinf, c_crit, M, r, hδinf_pos, hc_crit_pos, _, hr_pos, hlow⟩ :=
    exists_local_critMeasure_lower_bound hPbar_closed hPbar_conv hC1 hlin hbdd p hxinf_mem hnc
  let δstar : ℝ := min Δlb δinf
  have hδstar_pos : 0 < δstar := lt_min hΔlb_pos hδinf_pos
  have hM_tendsto : Tendsto (fun j ↦ M * ‖x (φ j) - xinf‖) atTop (𝓝 0) := by
    simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hφ_tendsto).const_mul M
  have hM_ev : ∀ᶠ j : ℕ in atTop, M * ‖x (φ j) - xinf‖ ≤ δstar := by
    filter_upwards [hM_tendsto.eventually (gt_mem_nhds hδstar_pos)] with j hj
    exact hj.le
  have hev : ∀ᶠ j : ℕ in atTop,
      x (φ j) ∈ Metric.ball xinf r ∧ M * ‖x (φ j) - xinf‖ ≤ δstar :=
    (hφ_tendsto.eventually (Metric.ball_mem_nhds xinf hr_pos)).and hM_ev
  obtain ⟨J, hJ⟩ := eventually_atTop.mp hev
  have hΨφ_tendsto : Tendsto (fun j ↦ Ψ (φ j)) atTop (𝓝 0) :=
    hΨ_zero.comp hφ_mono.tendsto_atTop
  have hε_pos : 0 < c_crit * δstar := mul_pos hc_crit_pos hδstar_pos
  obtain ⟨J₂, hJ₂⟩ := eventually_atTop.mp (hΨφ_tendsto.eventually (gt_mem_nhds hε_pos))
  let j := max J J₂
  have hj1 := hJ j (le_max_left J J₂)
  have hj2 := hJ₂ j (le_max_right J J₂)
  have hcrit_j : c_crit * δstar ≤ critMeasure p X f (x (φ j)) δstar :=
    hlow (x (φ j)) ⟨hx_phi_mem j, hj1.1⟩ δstar hj1.2 (min_le_right _ _)
  have hmono_j : critMeasure p X f (x (φ j)) δstar ≤ Ψ (φ j) := by
    obtain ⟨_, hsol_j, hΨ_j, _, _, _, _, _⟩ := htraj.2.2.2 (φ j)
    have hcm_eq := ((isSubproblemSol_iff_critMeasure_eq hPbar_closed hbdd).mp hsol_j).2
    have hle_rad : δstar ≤ Δacc (φ j) := (min_le_left _ _).trans (hΔlb j)
    have hmono := critMeasure_mono hPbar_closed hbdd p f (hx_phi_mem j) hδstar_pos.le hle_rad
    linarith
  linarith

/-- The three mutually exclusive convergence outcomes of Algorithm 1 (`\label{alg:SMIL}`) with
`ε = 0` under the reset trust-region radius update rule (`Δinit (k + 1) ∈ [Δmin, Δmax]`) starting
from `x₀ ∈ X` with `0 < Δ₀` in Theorem `\label{thm:convergence2critical}`:
- `(i)` An infinite reset-rule SMIL trajectory with `lim_{k → ∞} f(x^k) = -∞`;
- `(ii)` Finite termination under the reset rule (`Δinit (k + 1) ∈ [Δmin, Δmax]` for all `k < K`)
  at a critical point with `ΨK = 0`, `IsDeltaCritical`, and `IsCritical`;
- `(iii)` An infinite reset-rule SMIL trajectory with `Antitone m`, `lim_{k → ∞} Ψ_k = 0`,
  `m k → fstar` and `f (x k) → fstar`, and every accumulation point `xinf` (`MapClusterPt`) is
  unconditionally feasible (`xinf ∈ X`) and critical (`IsCritical p X f xinf`). -/
@[expose] def IsSMILResetOutcome (p : PLNorm n I) (X : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (ϱ κ κm : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (Δ₀ Δmin Δmax : ℝ) : Prop :=
  (∃ (x : ℕ → EuclideanSpace ℝ (Fin n)) (m Δinit Δacc Ψ a : ℕ → ℝ),
    x 0 = x₀ ∧ Δinit 0 = Δ₀ ∧
    IsSMILAlgTrajectory p X f ϱ κ κm 0 x m Δinit Δacc Ψ a ∧
    (∀ k : ℕ, Δinit (k + 1) ∈ Set.Icc Δmin Δmax) ∧
    Tendsto (fun k ↦ f (x k)) atTop atBot) ∨
  (∃ (K : ℕ) (x : ℕ → EuclideanSpace ℝ (Fin n)) (m Δinit Δacc Ψ a : ℕ → ℝ)
      (ΔK : ℝ) (xtrial : EuclideanSpace ℝ (Fin n)) (ΨK : ℝ),
    IsSMILFiniteRun p X f ϱ κ κm 0 x₀ Δ₀ K x m Δinit Δacc Ψ a ΔK xtrial ΨK ∧
    (∀ k < K, Δinit (k + 1) ∈ Set.Icc Δmin Δmax) ∧
    ΨK = 0 ∧ IsDeltaCritical p X f ΔK (x K) ∧ IsCritical p X f (x K)) ∨
  (∃ (x : ℕ → EuclideanSpace ℝ (Fin n)) (m Δinit Δacc Ψ a : ℕ → ℝ),
    x 0 = x₀ ∧ Δinit 0 = Δ₀ ∧
    IsSMILAlgTrajectory p X f ϱ κ κm 0 x m Δinit Δacc Ψ a ∧
    (∀ k : ℕ, Δinit (k + 1) ∈ Set.Icc Δmin Δmax) ∧
    Antitone m ∧
    Tendsto Ψ atTop (𝓝 0) ∧
    (∃ fstar : ℝ, Tendsto m atTop (𝓝 fstar) ∧
      Tendsto (fun k ↦ f (x k)) atTop (𝓝 fstar)) ∧
    ∀ xinf : EuclideanSpace ℝ (Fin n), MapClusterPt xinf atTop x →
      xinf ∈ X ∧ IsCritical p X f xinf)

/-- Definitional unfolding of `IsSMILResetOutcome`. -/
theorem isSMILResetOutcome_def (p : PLNorm n I) (X : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (ϱ κ κm : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (Δ₀ Δmin Δmax : ℝ) :
    IsSMILResetOutcome p X f ϱ κ κm x₀ Δ₀ Δmin Δmax ↔
      (∃ (x : ℕ → EuclideanSpace ℝ (Fin n)) (m Δinit Δacc Ψ a : ℕ → ℝ),
        x 0 = x₀ ∧ Δinit 0 = Δ₀ ∧
        IsSMILAlgTrajectory p X f ϱ κ κm 0 x m Δinit Δacc Ψ a ∧
        (∀ k : ℕ, Δinit (k + 1) ∈ Set.Icc Δmin Δmax) ∧
        Tendsto (fun k ↦ f (x k)) atTop atBot) ∨
      (∃ (K : ℕ) (x : ℕ → EuclideanSpace ℝ (Fin n)) (m Δinit Δacc Ψ a : ℕ → ℝ)
          (ΔK : ℝ) (xtrial : EuclideanSpace ℝ (Fin n)) (ΨK : ℝ),
        IsSMILFiniteRun p X f ϱ κ κm 0 x₀ Δ₀ K x m Δinit Δacc Ψ a ΔK xtrial ΨK ∧
        (∀ k < K, Δinit (k + 1) ∈ Set.Icc Δmin Δmax) ∧
        ΨK = 0 ∧ IsDeltaCritical p X f ΔK (x K) ∧ IsCritical p X f (x K)) ∨
      (∃ (x : ℕ → EuclideanSpace ℝ (Fin n)) (m Δinit Δacc Ψ a : ℕ → ℝ),
        x 0 = x₀ ∧ Δinit 0 = Δ₀ ∧
        IsSMILAlgTrajectory p X f ϱ κ κm 0 x m Δinit Δacc Ψ a ∧
        (∀ k : ℕ, Δinit (k + 1) ∈ Set.Icc Δmin Δmax) ∧
        Antitone m ∧
        Tendsto Ψ atTop (𝓝 0) ∧
        (∃ fstar : ℝ, Tendsto m atTop (𝓝 fstar) ∧
          Tendsto (fun k ↦ f (x k)) atTop (𝓝 fstar)) ∧
        ∀ xinf : EuclideanSpace ℝ (Fin n), MapClusterPt xinf atTop x →
          xinf ∈ X ∧ IsCritical p X f xinf) := Iff.rfl

/-- Mutual exclusivity of the three outcomes in `IsSMILResetOutcome`
(`thm:convergence2critical`):
- outcomes `(i)` and `(iii)` are strictly disjoint on any trajectory `x`, and
- an infinite trajectory with `ε = 0` cannot coexist with termination at the accepted radius
  `Δacc K` of any outer step `K`. -/
theorem isSMILOutcome_pairwise_disjoint
    {p : PLNorm n I} {X : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {ϱ κ κm : ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {m Δinit Δacc Ψ a : ℕ → ℝ} :
    (¬ (Tendsto (fun k ↦ f (x k)) atTop atBot ∧
        Tendsto Ψ atTop (𝓝 0) ∧
        ∃ fstar : ℝ, Tendsto m atTop (𝓝 fstar) ∧
          Tendsto (fun k ↦ f (x k)) atTop (𝓝 fstar))) ∧
      (IsSMILTrajectory p X f ϱ κ κm 0 x m Δinit Δacc Ψ a →
        ∀ (K : ℕ) (xtrial : EuclideanSpace ℝ (Fin n)) (ΨK : ℝ),
          ¬ IsTerminationStep p X f 0 (x K) (Δacc K) xtrial ΨK) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨hbot, _, fstar, _, hnhds⟩
    exact not_tendsto_nhds_of_tendsto_atBot hbot fstar hnhds
  · intro htraj K xtrial ΨK ⟨hsol, hΨ_eq, hΨ_le⟩
    obtain ⟨_, hsol_K, hΨ_K, _, hpos_K, _, _, _⟩ := htraj.2.2.2 K
    obtain ⟨hx_trial, hmin_trial⟩ := hsol
    obtain ⟨hx_K, hmin_K⟩ := hsol_K
    have hinner_eq :
        ⟪gradient f (x K), x K - xtrial⟫_ℝ = ⟪gradient f (x K), x K - x (K + 1)⟫_ℝ := by
      have h1 := hmin_trial (x (K + 1)) hx_K
      have h2 := hmin_K xtrial hx_trial
      rw [inner_sub_right, inner_sub_right]
      linarith
    linarith [hΨ_eq, hΨ_le, hΨ_K, hpos_K]

/-- Theorem `\label{thm:convergence2critical}` (trajectory-specific form under the reset radius
update rule `IsResetRadiusRule`):
1. Every finite terminating run `IsSMILFiniteRun` with `ε = 0` terminates with `ΨK = 0` at a
   critical point (`IsDeltaCritical` and `IsCritical`);
2. Every infinite Algorithm 1 trajectory `IsSMILAlgTrajectory` with `ε = 0` satisfying
   `IsResetRadiusRule Δinit` satisfies either `f (x k) → -∞` (`atBot`) or `Antitone m`,
   `Ψ k → 0`, `m k → fstar` and `f (x k) → fstar`, and every accumulation point `xinf`
   (`MapClusterPt xinf atTop x`) is feasible and critical. -/
theorem convergence_to_critical_of_reset
    {Pbar : Set (EuclideanSpace ℝ (Fin n))}
    (hPbar_closed : IsClosed Pbar) (hPbar_conv : Convex ℝ Pbar)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hC1 : IsC1LocLipGrad f)
    (hlin : IsLinearInIntVars I f) (hbdd : HasBoundedIntVars I (mixedIntSet Pbar I))
    {p : PLNorm n I} {ϱ κ κm : ℝ}
    (hϱ0 : 0 < ϱ) (hκ0 : 0 < κ) (hκ1 : κ < 1)
    (hκm0 : 0 < κm) (hκm1 : κm ≤ 1)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ mixedIntSet Pbar I)
    {Δ₀ : ℝ} (hΔ₀ : 0 < Δ₀) :
    (∀ {K : ℕ} {x : ℕ → EuclideanSpace ℝ (Fin n)} {m Δinit Δacc Ψ a : ℕ → ℝ}
        {ΔK : ℝ} {xtrial : EuclideanSpace ℝ (Fin n)} {ΨK : ℝ},
      IsSMILFiniteRun p (mixedIntSet Pbar I) f ϱ κ κm 0 x₀ Δ₀ K x m Δinit Δacc Ψ a
          ΔK xtrial ΨK →
        ΨK = 0 ∧ IsDeltaCritical p (mixedIntSet Pbar I) f ΔK (x K) ∧
          IsCritical p (mixedIntSet Pbar I) f (x K)) ∧
    (∀ {x : ℕ → EuclideanSpace ℝ (Fin n)} {m Δinit Δacc Ψ a : ℕ → ℝ},
      IsSMILAlgTrajectory p (mixedIntSet Pbar I) f ϱ κ κm 0 x m Δinit Δacc Ψ a →
      IsResetRadiusRule Δinit →
        Tendsto (fun k ↦ f (x k)) atTop atBot ∨
          (Antitone m ∧
            Tendsto Ψ atTop (𝓝 0) ∧
            (∃ fstar : ℝ, Tendsto m atTop (𝓝 fstar) ∧
              Tendsto (fun k ↦ f (x k)) atTop (𝓝 fstar)) ∧
            ∀ xinf : EuclideanSpace ℝ (Fin n), MapClusterPt xinf atTop x →
              xinf ∈ mixedIntSet Pbar I ∧ IsCritical p (mixedIntSet Pbar I) f xinf)) := by
  let X := mixedIntSet Pbar I
  refine ⟨?_, ?_⟩
  · intro K x m Δinit Δacc Ψ a ΔK xtrial ΨK hrun
    obtain ⟨hx0, _, _, hΔ0, _, hpref, _, ⟨j, hΔK_eq, _⟩, _, hsol, hΨ_eq, hΨ_le⟩ := hrun
    have hxK : x K ∈ X := by
      cases K with
      | zero => exact hx0 ▸ hx₀
      | succ k => exact (hpref k (Nat.lt_succ_self k)).2.1.1.1
    have hΔinit_pos : ∀ k ≤ K, 0 < Δinit k := by
      intro k hk
      induction k with
      | zero => exact hΔ0 ▸ hΔ₀
      | succ k ih =>
        have hstep := hpref k (Nat.lt_of_succ_le hk)
        obtain ⟨⟨r, hacc_eq⟩, _, _, _, _, _, _, hupd⟩ := hstep
        have hacc_pos : 0 < Δacc k :=
          hacc_eq ▸ mul_pos (pow_pos hκ0 r) (ih (Nat.le_of_succ_le hk))
        exact hupd.pos hκ0 hacc_pos
    have hΔK : 0 < ΔK := hΔK_eq ▸ mul_pos (pow_pos hκ0 j) (hΔinit_pos K le_rfl)
    have hcrit_eq := ((isSubproblemSol_iff_critMeasure_eq hPbar_closed hbdd).mp hsol).2
    have hcrit_zero : critMeasure p X f (x K) ΔK = 0 :=
      le_antisymm (hcrit_eq ▸ hΨ_eq ▸ hΨ_le)
        (critMeasure_nonneg hPbar_closed hbdd p f hxK hΔK.le)
    have hΨK_zero : ΨK = 0 := by rw [hΨ_eq, hcrit_eq, hcrit_zero]
    have hdcrit : IsDeltaCritical p X f ΔK (x K) := ⟨hxK, hΔK, hcrit_zero⟩
    exact ⟨hΨK_zero, hdcrit, ⟨ΔK, hΔK, hdcrit⟩⟩
  · intro x m Δinit Δacc Ψ a htraj hreset
    have htraj₀ := htraj.isSMILTrajectory
    rcases htraj₀.tendsto_atBot_or_tendsto_critMeasure_zero hϱ0 hκm0 hκm1 with
      hbot | ⟨hfstar, _, hΨ_zero⟩
    · exact Or.inl hbot
    · refine Or.inr ⟨htraj₀.antitone_merit hϱ0 hκm0 hκm1, hΨ_zero, hfstar, ?_⟩
      intro xinf hcl
      obtain ⟨φ, hφ_mono, hφ_tendsto⟩ := hcl.tendsto_subseq
      have hxinf_mem : xinf ∈ X :=
        (isClosed_mixedIntSet hPbar_closed I).mem_of_tendsto hφ_tendsto
          (Filter.Eventually.of_forall fun j ↦ htraj₀.mem_feasible (φ j))
      refine ⟨hxinf_mem, ?_⟩
      by_contra hnc
      have hΔlb := exists_subseq_bounded_radius_of_reset hPbar_closed hPbar_conv hC1 hlin hbdd
        hϱ0 hκ0 hκ1 hκm0 hκm1 hxinf_mem hnc htraj hreset hφ_mono hφ_tendsto
      exact hnc (isCritical_of_subseq_bounded_radius hPbar_closed hPbar_conv hC1 hlin hbdd
        htraj₀ hΨ_zero hφ_mono hφ_tendsto hΔlb).2

private lemma exists_finiteRun_or_algTrajectory_of_reset
    {Pbar : Set (EuclideanSpace ℝ (Fin n))}
    (hPbar_closed : IsClosed Pbar) (hPbar_conv : Convex ℝ Pbar)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hC1 : IsC1LocLipGrad f)
    (hlin : IsLinearInIntVars I f) (hbdd : HasBoundedIntVars I (mixedIntSet Pbar I))
    {p : PLNorm n I} {ϱ κ κm ε : ℝ}
    (hϱ0 : 0 < ϱ) (hϱ1 : ϱ < 1) (hκ0 : 0 < κ) (hκ1 : κ < 1)
    (hκm0 : 0 < κm) (hκm1 : κm ≤ 1) (hε : 0 ≤ ε)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ mixedIntSet Pbar I)
    {Δ₀ Δmin Δmax : ℝ} (hΔ₀ : 0 < Δ₀) (hΔmin : 0 < Δmin) (hΔmin_le : Δmin ≤ Δmax) :
    (∃ (K : ℕ) (x : ℕ → EuclideanSpace ℝ (Fin n)) (m Δinit Δacc Ψ a : ℕ → ℝ)
        (ΔK : ℝ) (xtrial : EuclideanSpace ℝ (Fin n)) (ΨK : ℝ),
      IsSMILFiniteRun p (mixedIntSet Pbar I) f ϱ κ κm ε x₀ Δ₀ K x m Δinit Δacc Ψ a
        ΔK xtrial ΨK ∧
      ∀ k < K, Δinit (k + 1) ∈ Set.Icc Δmin Δmax) ∨
    (∃ (x : ℕ → EuclideanSpace ℝ (Fin n)) (m Δinit Δacc Ψ a : ℕ → ℝ),
      x 0 = x₀ ∧ Δinit 0 = Δ₀ ∧
      IsSMILAlgTrajectory p (mixedIntSet Pbar I) f ϱ κ κm ε x m Δinit Δacc Ψ a ∧
      ∀ k : ℕ, Δinit (k + 1) ∈ Set.Icc Δmin Δmax) := by
  classical
  let X := mixedIntSet Pbar I
  by_cases hfin : ∃ (K : ℕ) (x : ℕ → EuclideanSpace ℝ (Fin n)) (m Δinit Δacc Ψ a : ℕ → ℝ)
      (ΔK : ℝ) (xtrial : EuclideanSpace ℝ (Fin n)) (ΨK : ℝ),
      IsSMILFiniteRun p X f ϱ κ κm ε x₀ Δ₀ K x m Δinit Δacc Ψ a ΔK xtrial ΨK ∧
      ∀ k < K, Δinit (k + 1) ∈ Set.Icc Δmin Δmax
  · exact Or.inl hfin
  · right
    let StepCond (xk : EuclideanSpace ℝ (Fin n)) (mk Δk : ℝ)
        (xnext : EuclideanSpace ℝ (Fin n)) (mnext Δacck Ψk ak Δnext : ℝ) : Prop :=
      IsAcceptedStep p X f ϱ κ κm ε xk mk Δk xnext mnext Δacck Ψk ak Δnext ∧
        (∃ j : ℕ, Δacck = κ ^ j * Δk ∧
          ∀ i < j, ∃ xtrial Ψtrial atrial,
            IsBacktrackStep p X f ϱ κ ε xk mk (κ ^ i * Δk)
              xtrial Ψtrial atrial (κ ^ (i + 1) * Δk)) ∧
        Δnext ∈ Set.Icc Δmin Δmax
    let StepOut := EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ × ℝ × ℝ
    have hnext_of_prefix :
        ∀ (k : ℕ) (x : ℕ → EuclideanSpace ℝ (Fin n)) (m Δinit Δacc Ψ a : ℕ → ℝ),
          (x 0 = x₀ ∧ m 0 = f x₀ ∧ Δinit 0 = Δ₀ ∧
            ∀ i < k, StepCond (x i) (m i) (Δinit i) (x (i + 1)) (m (i + 1))
              (Δacc i) (Ψ i) (a i) (Δinit (i + 1))) →
          ∃ out : StepOut,
            StepCond (x k) (m k) (Δinit k) out.1 out.2.1 out.2.2.1 out.2.2.2.1
              out.2.2.2.2.1 out.2.2.2.2.2 := by
      intro k x m Δinit Δacc Ψ a ⟨hx0, hm0, hΔ0, hpref⟩
      have hΔk : 0 < Δinit k := by
        cases k with
        | zero => exact hΔ0 ▸ hΔ₀
        | succ k => exact hΔmin.trans_le (hpref k (Nat.lt_succ_self k)).2.2.1
      have hxk : x k ∈ X := by
        cases k with
        | zero => exact hx0 ▸ hx₀
        | succ k => exact (hpref k (Nat.lt_succ_self k)).1.2.1.1.1
      have hmk : f (x k) ≤ m k := by
        cases k with
        | zero => rw [hm0, hx0]
        | succ k =>
          have hstep := (hpref k (Nat.lt_succ_self k)).1
          have hΨ_nn := hstep.critMeasure_nonneg (by
            cases k with
            | zero => exact hx0 ▸ hx₀
            | succ k => exact (hpref k (by omega)).1.2.1.1.1)
          exact (merit_ge_obj_of_acceptedStep hϱ0 hκm0 hκm1 hΨ_nn hstep).2
      let P : ℕ → Prop := fun j ↦
        critMeasure p X f (x k) (κ ^ j * Δinit k) ≤ ε ∨
          ∃ xnext : EuclideanSpace ℝ (Fin n),
            IsSubproblemSol p X f (x k) (κ ^ j * Δinit k) xnext ∧
              ϱ * ⟪gradient f (x k), x k - xnext⟫_ℝ ≤ m k - f xnext
      have hexP : ∃ j : ℕ, P j := by
        obtain ⟨j, hj⟩ := exists_backtrack_stop_forall_sol hPbar_closed hPbar_conv hC1 hlin hbdd
          hϱ1 hκ0 hκ1 hε hxk hmk hΔk
        refine ⟨j, ?_⟩
        rcases hj with hterm | hall
        · exact Or.inl hterm
        · have hΔj_pos : 0 < κ ^ j * Δinit k := mul_pos (pow_pos hκ0 j) hΔk
          obtain ⟨xnext, hsol⟩ := exists_isSubproblemSol hPbar_closed hbdd p f hxk hΔj_pos.le
          exact Or.inr ⟨xnext, hsol, hall xnext hsol⟩
      let j₀ : ℕ := Nat.find hexP
      have hj₀ : P j₀ := Nat.find_spec hexP
      have hbt : ∀ i < j₀, ∃ xtrial Ψtrial atrial,
          IsBacktrackStep p X f ϱ κ ε (x k) (m k) (κ ^ i * Δinit k)
            xtrial Ψtrial atrial (κ ^ (i + 1) * Δinit k) := by
        intro i hi
        have hnot : ¬ P i := Nat.find_min hexP hi
        have hcrit_gt : ε < critMeasure p X f (x k) (κ ^ i * Δinit k) :=
          lt_of_not_ge fun hle ↦ hnot (Or.inl hle)
        have hΔi_pos : 0 < κ ^ i * Δinit k := mul_pos (pow_pos hκ0 i) hΔk
        obtain ⟨xtrial, hsol_i⟩ := exists_isSubproblemSol hPbar_closed hbdd p f hxk hΔi_pos.le
        have hΨ_eq := ((isSubproblemSol_iff_critMeasure_eq hPbar_closed hbdd).mp hsol_i).2
        have hrej : m k - f xtrial < ϱ * ⟪gradient f (x k), x k - xtrial⟫_ℝ :=
          lt_of_not_ge fun hge ↦ hnot (Or.inr ⟨xtrial, hsol_i, hge⟩)
        refine ⟨xtrial, ⟪gradient f (x k), x k - xtrial⟫_ℝ, m k - f xtrial, hsol_i, rfl, rfl,
          hΨ_eq.symm ▸ hcrit_gt, hrej, ?_⟩
        rw [pow_succ', mul_assoc]
      by_cases hterm : critMeasure p X f (x k) (κ ^ j₀ * Δinit k) ≤ ε
      · exfalso
        have hΔj_pos : 0 < κ ^ j₀ * Δinit k := mul_pos (pow_pos hκ0 j₀) hΔk
        obtain ⟨xtrial, hsol⟩ := exists_isSubproblemSol hPbar_closed hbdd p f hxk hΔj_pos.le
        have hΨ_eq := ((isSubproblemSol_iff_critMeasure_eq hPbar_closed hbdd).mp hsol).2
        have hrun : IsSMILFiniteRun p X f ϱ κ κm ε x₀ Δ₀ k x m Δinit Δacc Ψ a
            (κ ^ j₀ * Δinit k) xtrial ⟪gradient f (x k), x k - xtrial⟫_ℝ :=
          ⟨hx0, hx₀, hm0, hΔ0, hΔ₀, fun i hi ↦ (hpref i hi).1, fun i hi ↦ (hpref i hi).2.1,
            ⟨j₀, rfl, hbt⟩, hΔj_pos, hsol, rfl, hΨ_eq ▸ hterm⟩
        exact hfin ⟨k, x, m, Δinit, Δacc, Ψ, a, κ ^ j₀ * Δinit k, xtrial,
          ⟪gradient f (x k), x k - xtrial⟫_ℝ, hrun, fun i hi ↦ (hpref i hi).2.2⟩
      · have hcrit_gt : ε < critMeasure p X f (x k) (κ ^ j₀ * Δinit k) := lt_of_not_ge hterm
        obtain ⟨xnext, hsol, hsuff⟩ := hj₀.resolve_left hterm
        have hΨ_eq := ((isSubproblemSol_iff_critMeasure_eq hPbar_closed hbdd).mp hsol).2
        let Ψk : ℝ := ⟪gradient f (x k), x k - xnext⟫_ℝ
        let ak : ℝ := m k - f xnext
        let mnext : ℝ := (1 - κm) * m k + κm * f xnext
        have hmem_Icc : Δmin ∈ Set.Icc Δmin Δmax := Set.left_mem_Icc.mpr hΔmin_le
        have hΨ_gt : ε < Ψk := by dsimp only [Ψk]; rw [hΨ_eq]; exact hcrit_gt
        refine ⟨⟨xnext, mnext, κ ^ j₀ * Δinit k, Ψk, ak, Δmin⟩, ?_, ⟨j₀, rfl, hbt⟩, hmem_Icc⟩
        exact ⟨⟨j₀, rfl⟩, hsol, rfl, rfl, hΨ_gt, hsuff, rfl,
          Or.inr ⟨Δmin, Δmax, hΔmin, hΔmin_le, hmem_Icc⟩⟩
    let Pref (k : ℕ) := {t : (ℕ → EuclideanSpace ℝ (Fin n)) × (ℕ → ℝ) × (ℕ → ℝ) ×
      (ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℝ) //
      t.1 0 = x₀ ∧ t.2.1 0 = f x₀ ∧ t.2.2.1 0 = Δ₀ ∧
      ∀ i < k, StepCond (t.1 i) (t.2.1 i) (t.2.2.1 i) (t.1 (i + 1)) (t.2.1 (i + 1))
        (t.2.2.2.1 i) (t.2.2.2.2.1 i) (t.2.2.2.2.2 i) (t.2.2.1 (i + 1))}
    let hp0 : Pref 0 :=
      ⟨⟨fun _ ↦ x₀, fun _ ↦ f x₀, fun _ ↦ Δ₀, fun _ ↦ Δ₀, fun _ ↦ 0, fun _ ↦ 0⟩,
        rfl, rfl, rfl, fun _ hi ↦ absurd hi (Nat.not_lt_zero _)⟩
    let hstep_pref : ∀ k : ℕ, Pref k → Pref (k + 1) := fun k pk ↦
      let hex := hnext_of_prefix k pk.1.1 pk.1.2.1 pk.1.2.2.1 pk.1.2.2.2.1 pk.1.2.2.2.2.1
        pk.1.2.2.2.2.2 pk.2
      let out := Classical.choose hex
      ⟨⟨Function.update pk.1.1 (k + 1) out.1,
        Function.update pk.1.2.1 (k + 1) out.2.1,
        Function.update pk.1.2.2.1 (k + 1) out.2.2.2.2.2,
        Function.update pk.1.2.2.2.1 k out.2.2.1,
        Function.update pk.1.2.2.2.2.1 k out.2.2.2.1,
        Function.update pk.1.2.2.2.2.2 k out.2.2.2.2.1⟩, by
        have hcond : StepCond (pk.1.1 k) (pk.1.2.1 k) (pk.1.2.2.1 k)
            out.1 out.2.1 out.2.2.1 out.2.2.2.1 out.2.2.2.2.1 out.2.2.2.2.2 :=
          Classical.choose_spec hex
        refine ⟨?_, ?_, ?_, ?_⟩
        · simp [pk.2.1]
        · simp [pk.2.2.1]
        · simp [pk.2.2.2.1]
        · intro i hi
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
          · have hne1 : i ≠ k + 1 := by omega
            have hne2 : i + 1 ≠ k + 1 := by omega
            have hne3 : i ≠ k := by omega
            simpa [hne1, hne2, hne3] using pk.2.2.2.2 i hlt
          · have hne1 : i ≠ i + 1 := by omega
            simpa [hne1] using hcond⟩
    let seq : ∀ k : ℕ, Pref k := Nat.rec hp0 hstep_pref
    let x : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ (seq k).1.1 k
    let m : ℕ → ℝ := fun k ↦ (seq k).1.2.1 k
    let Δinit : ℕ → ℝ := fun k ↦ (seq k).1.2.2.1 k
    let Δacc : ℕ → ℝ := fun k ↦ (seq (k + 1)).1.2.2.2.1 k
    let Ψ : ℕ → ℝ := fun k ↦ (seq (k + 1)).1.2.2.2.2.1 k
    let a : ℕ → ℝ := fun k ↦ (seq (k + 1)).1.2.2.2.2.2 k
    have hstep_all : ∀ k : ℕ, StepCond (x k) (m k) (Δinit k) (x (k + 1)) (m (k + 1))
        (Δacc k) (Ψ k) (a k) (Δinit (k + 1)) := by
      intro k
      have hstep_k := (seq (k + 1)).2.2.2.2 k (Nat.lt_succ_self k)
      have hne : k ≠ k + 1 := by omega
      have h1 : (seq (k + 1)).1.1 k = (seq k).1.1 k := Function.update_of_ne hne _ _
      have h2 : (seq (k + 1)).1.2.1 k = (seq k).1.2.1 k := Function.update_of_ne hne _ _
      have h3 : (seq (k + 1)).1.2.2.1 k = (seq k).1.2.2.1 k := Function.update_of_ne hne _ _
      simpa [x, m, Δinit, Δacc, Ψ, a, h1, h2, h3] using hstep_k
    have hreset : ∀ k : ℕ, Δinit (k + 1) ∈ Set.Icc Δmin Δmax := fun k ↦ (hstep_all k).2.2
    refine ⟨x, m, Δinit, Δacc, Ψ, a, rfl, rfl, ?_, hreset⟩
    refine ⟨⟨hx₀, rfl, hΔ₀, fun k ↦ (hstep_all k).1⟩, fun k ↦ (hstep_all k).2.1,
      ϱ, (ϱ + 1) / 2, Δmin, Δmax, le_rfl, by linarith, by linarith, hΔmin, hΔmin_le,
      fun k ↦ Or.inr (hreset k)⟩

/-- Theorem `\label{thm:convergence2critical}` (existence of a reset-rule outcome): from any
feasible initial iterate `x₀ ∈ mixedIntSet Pbar I` with `0 < Δ₀` and positive reset bounds
`0 < Δmin ≤ Δmax`, Algorithm 1 with `ε = 0` and reset radius updates satisfies
`IsSMILResetOutcome p (mixedIntSet Pbar I) f ϱ κ κm x₀ Δ₀ Δmin Δmax`. -/
theorem exists_smil_reset_outcome
    {Pbar : Set (EuclideanSpace ℝ (Fin n))}
    (hPbar_closed : IsClosed Pbar) (hPbar_conv : Convex ℝ Pbar)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hC1 : IsC1LocLipGrad f)
    (hlin : IsLinearInIntVars I f) (hbdd : HasBoundedIntVars I (mixedIntSet Pbar I))
    {p : PLNorm n I} {ϱ κ κm : ℝ}
    (hϱ0 : 0 < ϱ) (hϱ1 : ϱ < 1) (hκ0 : 0 < κ) (hκ1 : κ < 1)
    (hκm0 : 0 < κm) (hκm1 : κm ≤ 1)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ mixedIntSet Pbar I)
    {Δ₀ Δmin Δmax : ℝ} (hΔ₀ : 0 < Δ₀) (hΔmin : 0 < Δmin) (hΔmin_le : Δmin ≤ Δmax) :
    IsSMILResetOutcome p (mixedIntSet Pbar I) f ϱ κ κm x₀ Δ₀ Δmin Δmax := by
  have hconv := convergence_to_critical_of_reset (p := p) hPbar_closed hPbar_conv hC1 hlin hbdd
    hϱ0 hκ0 hκ1 hκm0 hκm1 hx₀ hΔ₀
  rcases exists_finiteRun_or_algTrajectory_of_reset (p := p) hPbar_closed hPbar_conv hC1 hlin hbdd
      hϱ0 hϱ1 hκ0 hκ1 hκm0 hκm1 le_rfl hx₀ hΔ₀ hΔmin hΔmin_le with
    ⟨K, x, m, Δinit, Δacc, Ψ, a, ΔK, xtrial, ΨK, hrun, hreset_fin⟩ |
    ⟨x, m, Δinit, Δacc, Ψ, a, hx0, hΔ0, htraj, hreset⟩
  · obtain ⟨hΨK, hdcrit, hcrit⟩ := hconv.1 hrun
    exact Or.inr (Or.inl ⟨K, x, m, Δinit, Δacc, Ψ, a, ΔK, xtrial, ΨK, hrun, hreset_fin,
      hΨK, hdcrit, hcrit⟩)
  · rcases hconv.2 htraj ⟨Δmin, Δmax, hΔmin, hΔmin_le, hreset⟩ with
      hbot | ⟨hm_anti, hΨ_zero, hfstar, hcrit_cl⟩
    · exact Or.inl ⟨x, m, Δinit, Δacc, Ψ, a, hx0, hΔ0, htraj, hreset, hbot⟩
    · exact Or.inr (Or.inr ⟨x, m, Δinit, Δacc, Ψ, a, hx0, hΔ0, htraj, hreset,
        hm_anti, hΨ_zero, hfstar, hcrit_cl⟩)

/-- Unqualified Theorem `\label{thm:convergence2critical}`(iii) for convergent trajectories in the
purely continuous case `I = ∅` under either radius update rule in `\eqref{eq:TRupdate}`: if an
infinite Algorithm 1 trajectory `x` with `ε = 0` converges to `xinf`, then `xinf` is feasible and
critical. -/
theorem convergence_to_critical_of_isEmpty_tendsto
    {Pbar : Set (EuclideanSpace ℝ (Fin n))}
    (hPbar_closed : IsClosed Pbar) (hPbar_conv : Convex ℝ Pbar)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hC1 : IsC1LocLipGrad f)
    {p : PLNorm n (∅ : Finset (Fin n))} {ϱ κ κm : ℝ}
    (hϱ0 : 0 < ϱ) (hκ0 : 0 < κ) (hκ1 : κ < 1)
    (hκm0 : 0 < κm) (hκm1 : κm ≤ 1)
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {m Δinit Δacc Ψ a : ℕ → ℝ}
    (htraj : IsSMILAlgTrajectory p (mixedIntSet Pbar ∅) f ϱ κ κm 0 x m Δinit Δacc Ψ a)
    {xinf : EuclideanSpace ℝ (Fin n)} (hxtend : Tendsto x atTop (𝓝 xinf)) :
    xinf ∈ mixedIntSet Pbar ∅ ∧ IsCritical p (mixedIntSet Pbar ∅) f xinf := by
  let X := mixedIntSet Pbar (∅ : Finset (Fin n))
  have hlin : IsLinearInIntVars (∅ : Finset (Fin n)) f :=
    ⟨f, 0, fun y ↦ by rw [realPart_empty], intPart_empty 0, fun y ↦ by simp⟩
  have hbdd : HasBoundedIntVars (∅ : Finset (Fin n)) X := by
    refine (Bornology.isBounded_singleton (x := (0 : EuclideanSpace ℝ (Fin n)))).subset ?_
    rintro _ ⟨y, _, rfl⟩
    exact Set.mem_singleton_iff.mpr (intPart_empty y)
  have htraj₀ := htraj.isSMILTrajectory
  have hxinf_mem : xinf ∈ X :=
    (isClosed_mixedIntSet hPbar_closed ∅).mem_of_tendsto hxtend
      (Filter.Eventually.of_forall htraj₀.mem_feasible)
  have hf_tendsto : Tendsto (fun k ↦ f (x k)) atTop (𝓝 (f xinf)) :=
    (hC1.continuous.tendsto xinf).comp hxtend
  have hΨ_zero : Tendsto Ψ atTop (𝓝 0) := by
    rcases htraj₀.tendsto_atBot_or_tendsto_critMeasure_zero hϱ0 hκm0 hκm1 with
      hbot | ⟨_, _, hΨ_zero⟩
    · exact absurd hf_tendsto (not_tendsto_nhds_of_tendsto_atBot hbot (f xinf))
    · exact hΨ_zero
  refine ⟨hxinf_mem, ?_⟩
  by_contra hnc
  obtain ⟨w₀, hw₀, heq₀, _⟩ :=
    exists_mem_critMeasure_eq hPbar_closed hbdd p f hxinf_mem zero_le_one
  obtain ⟨δinf, c_crit, r, hδinf_pos, hc_crit_pos, hr_pos, hlow⟩ :=
    exists_local_critMeasure_lower_bound_of_same_intPart hPbar_closed hPbar_conv hC1 hbdd p
      hxinf_mem hnc ⟨2, two_pos, w₀, by simpa using hw₀, by simpa using heq₀.symm, by simp⟩
  obtain ⟨_, hmin_bt, ϱ₁, ϱ₂, Δmin, Δmax, hϱ_le₁, hϱ₁_lt₂, hϱ₂_lt₁, hΔmin_pos, _, hupd⟩ := htraj
  let S : Set (EuclideanSpace ℝ (Fin n)) := X ∩ plClosedBall p xinf (1 + δinf)
  have hS_comp : IsCompact S :=
    isCompact_mixedIntSet_inter_plClosedBall hPbar_closed hbdd p xinf (1 + δinf)
  obtain ⟨Linf, hLinf_pos, hTaylor⟩ := exists_pos_partialLip_bound hC1 hlin hS_comp.isBounded
  obtain ⟨cPL, hcPL_pos, hcPL⟩ := p.exists_pos_realInfNorm_le
  obtain ⟨Cp, hCp_pos, hCp⟩ := p.exists_pos_le_norm
  let Δthresh : ℝ := min δinf ((2 * (1 - ϱ₁) / cPL ^ 2) * (c_crit / Linf))
  have hΔthresh_pos : 0 < Δthresh :=
    radiusThreshold_pos hδinf_pos hϱ₁_lt₂ hϱ₂_lt₁ hcPL_pos hc_crit_pos hLinf_pos
  have hCp_tendsto : Tendsto (fun k ↦ Cp * ‖x k - xinf‖) atTop (𝓝 0) := by
    simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hxtend).const_mul Cp
  have hev : ∀ᶠ k : ℕ in atTop, x k ∈ Metric.ball xinf r ∧ Cp * ‖x k - xinf‖ < 1 :=
    (hxtend.eventually (Metric.ball_mem_nhds xinf hr_pos)).and
      (hCp_tendsto.eventually (gt_mem_nhds zero_lt_one))
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp hev
  have hstep_good : ∀ (k : ℕ) {Δ : ℝ} {w : EuclideanSpace ℝ (Fin n)},
      K₀ ≤ k → 0 < Δ → Δ ≤ Δthresh →
      IsSubproblemSol p X f (x k) Δ w →
      ϱ₁ * ⟪gradient f (x k), x k - w⟫_ℝ ≤ m k - f w ∧
        ϱ * ⟪gradient f (x k), x k - w⟫_ℝ ≤ m k - f w := by
    intro k Δ w hk hΔ_pos hΔ_le hsol
    obtain ⟨hx_ball, hCp_lt⟩ := hK₀ k hk
    have hxk_p : p (x k - xinf) ≤ 1 := (hCp (x k - xinf)).trans hCp_lt.le
    have hxk_S : x k ∈ S := ⟨htraj₀.mem_feasible k, by
      rw [mem_plClosedBall_iff]; linarith⟩
    have hball_S : ∀ y ∈ X ∩ plClosedBall p (x k) Δ, y ∈ S := by
      intro y hy
      refine ⟨hy.1, ?_⟩
      rw [mem_plClosedBall_iff]
      have hsplit : y - xinf = (y - x k) + (x k - xinf) := by abel
      calc p (y - xinf) ≤ p (y - x k) + p (x k - xinf) := by rw [hsplit]; exact p.add_le _ _
        _ ≤ Δ + 1 := by linarith [mem_plClosedBall_iff.mp hy.2]
        _ ≤ 1 + δinf := by linarith [hΔ_le.trans (min_le_left _ _)]
    exact accept_of_critMeasure_ge hPbar_closed hbdd hϱ_le₁ (lt_trans hϱ₁_lt₂ hϱ₂_lt₁)
      hLinf_pos hcPL_pos hc_crit_pos hcPL hTaylor hxk_S
      (htraj₀.obj_le_merit hϱ0 hκm0 hκm1 k) hΔ_pos hball_S
      (hlow (x k) ⟨htraj₀.mem_feasible k, hx_ball⟩ Δ hΔ_pos.le (hΔ_le.trans (min_le_left _ _)))
      (hΔ_le.trans (min_le_right _ _)) hsol
  have hacc_not_tiny : ∀ k : ℕ, K₀ ≤ k → min (Δinit k) (κ * Δthresh) ≤ Δacc k := by
    intro k hk
    obtain ⟨j, hacc_eq, hbt⟩ := hmin_bt k
    cases j with
    | zero =>
      rw [hacc_eq, pow_zero, one_mul]
      exact min_le_left _ _
    | succ j =>
      obtain ⟨xprev, Ψprev, aprev, hsol_prev, hΨ_prev, ha_prev, _, hrej_prev, _⟩ :=
        hbt j (Nat.lt_succ_self j)
      have hΔprev_pos : 0 < κ ^ j * Δinit k :=
        mul_pos (pow_pos hκ0 j) (htraj₀.deltaInit_pos hκ0 k)
      have hgt : Δthresh < κ ^ j * Δinit k := by
        by_contra hle
        push Not at hle
        have hgood := hstep_good k hk hΔprev_pos hle hsol_prev
        rw [← hΨ_prev, ← ha_prev] at hgood
        linarith [hgood.2]
      have hmul : κ * Δthresh ≤ Δacc k := by
        rw [hacc_eq, pow_succ', mul_assoc]
        exact mul_le_mul_of_nonneg_left hgt.le hκ0.le
      exact (min_le_right _ _).trans hmul
  let B_unif : ℝ := min (Δacc K₀) (min Δmin (κ * Δthresh))
  have hBunif_pos : 0 < B_unif :=
    lt_min (htraj₀.deltaAcc_pos hκ0 K₀) (lt_min hΔmin_pos (mul_pos hκ0 hΔthresh_pos))
  have htail : ∀ t : ℕ, B_unif ≤ Δacc (K₀ + t) := by
    intro t
    induction t with
    | zero => simp [B_unif]
    | succ t ih =>
      have hk : K₀ ≤ K₀ + t := Nat.le_add_right K₀ t
      have hinit_ge : B_unif ≤ Δinit (K₀ + t + 1) := by
        rcases hupd (K₀ + t) with ⟨_, _, _, hbr⟩ | hreset
        · rcases hbr with ⟨hρ_lt, hΔ_eq⟩ | ⟨_, _, hΔ_eq⟩ | ⟨_, hΔ_eq⟩
          · have hgt : Δthresh < Δacc (K₀ + t) := by
              by_contra hle
              push Not at hle
              obtain ⟨_, hsol_k, hΨ_k, ha_k, hε_k, _, _, _⟩ := htraj₀.2.2.2 (K₀ + t)
              have hgood := hstep_good (K₀ + t) hk (htraj₀.deltaAcc_pos hκ0 (K₀ + t)) hle hsol_k
              rw [← hΨ_k, ← ha_k] at hgood
              have hρ_ge : ϱ₁ ≤ a (K₀ + t) / Ψ (K₀ + t) := (le_div_iff₀ hε_k).mpr hgood.1
              linarith
            have hmul : κ * Δthresh ≤ Δinit (K₀ + t + 1) := by
              rw [hΔ_eq]
              exact mul_le_mul_of_nonneg_left hgt.le hκ0.le
            exact ((min_le_right _ _).trans (min_le_right _ _)).trans hmul
          · rw [hΔ_eq]; exact ih
          · rw [hΔ_eq]
            have hle_div : Δacc (K₀ + t) ≤ Δacc (K₀ + t) / κ :=
              (le_div_iff₀ hκ0).mpr (by nlinarith [htraj₀.deltaAcc_pos hκ0 (K₀ + t)])
            exact ih.trans hle_div
        · exact ((min_le_right _ _).trans (min_le_left _ _)).trans hreset.1
      have hstep_ge := hacc_not_tiny (K₀ + t + 1) (by omega)
      have hBunif_le_k : B_unif ≤ κ * Δthresh :=
        (min_le_right _ _).trans (min_le_right _ _)
      exact (le_min hinit_ge hBunif_le_k).trans hstep_ge
  let φ : ℕ → ℕ := fun j ↦ K₀ + j
  have hφ_mono : StrictMono φ := fun i j hij ↦ by dsimp [φ]; omega
  have hφ_tendsto : Tendsto (x ∘ φ) atTop (𝓝 xinf) :=
    hxtend.comp hφ_mono.tendsto_atTop
  exact hnc (isCritical_of_subseq_bounded_radius hPbar_closed hPbar_conv hC1 hlin hbdd
    htraj₀ hΨ_zero hφ_mono hφ_tendsto ⟨B_unif, hBunif_pos, htail⟩).2

end GlobalConvergence

/-! ### Finite $\varepsilon$-critical termination (`manuscript.tex:943-945`) -/

section FiniteTermination

variable {n : ℕ} {I : Finset (Fin n)}

/-- Nonexistence of an infinite `IsSMILTrajectory` for any `ε > 0` when `BddBelow (f '' X)`:
since `IsSMILTrajectory.tendsto_critMeasure_zero` yields `Ψ k → 0`, the strict acceptance
condition `ε < Ψ k` cannot hold for all `k : ℕ`. -/
theorem not_exists_infinite_eps_trajectory
    {p : PLNorm n I} {X : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {ϱ κ κm ε : ℝ}
    (hϱ : 0 < ϱ) (hκm0 : 0 < κm) (hκm1 : κm ≤ 1) (hε : 0 < ε)
    (hbdd : BddBelow (f '' X)) :
    ¬ ∃ (x : ℕ → EuclideanSpace ℝ (Fin n)) (m Δinit Δacc Ψ a : ℕ → ℝ),
      IsSMILTrajectory p X f ϱ κ κm ε x m Δinit Δacc Ψ a := by
  rintro ⟨x, m, Δinit, Δacc, Ψ, a, htraj⟩
  have hΨ_zero := htraj.tendsto_critMeasure_zero hϱ hκm0 hκm1 hbdd
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hΨ_zero.eventually (gt_mem_nhds hε))
  have hacc_K := (htraj.2.2.2 K).2.2.2.2.1
  linarith [hK K le_rfl]

/-- Finite $\varepsilon$-critical termination corollary (`manuscript.tex:943-945`): under closedness
and convexity of `Pbar`, `IsC1LocLipGrad f`, `IsLinearInIntVars I f`,
`HasBoundedIntVars I (mixedIntSet Pbar I)`, and `BddBelow (f '' mixedIntSet Pbar I)`, for any
`ε > 0`, any initial feasible point `x₀ ∈ mixedIntSet Pbar I` with initial radius `Δ₀ > 0`, and
any fixed reset bounds `0 < Δmin ≤ Δmax`, Algorithm 1 terminates in finitely many outer iterations
`K` (with minimal backtracking at every step and `Δinit (k + 1) ∈ Set.Icc Δmin Δmax` for all
`k < K`) at an `IsEpsDeltaCritical` (hence `IsEpsCritical`) point `x K`. -/
theorem exists_finite_eps_critical_of_bddBelow
    {Pbar : Set (EuclideanSpace ℝ (Fin n))}
    (hPbar_closed : IsClosed Pbar) (hPbar_conv : Convex ℝ Pbar)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hC1 : IsC1LocLipGrad f)
    (hlin : IsLinearInIntVars I f) (hbdd : HasBoundedIntVars I (mixedIntSet Pbar I))
    {p : PLNorm n I} {ϱ κ κm ε : ℝ}
    (hϱ0 : 0 < ϱ) (hϱ1 : ϱ < 1) (hκ0 : 0 < κ) (hκ1 : κ < 1)
    (hκm0 : 0 < κm) (hκm1 : κm ≤ 1) (hε : 0 < ε)
    (hbdd_obj : BddBelow (f '' mixedIntSet Pbar I))
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ mixedIntSet Pbar I)
    {Δ₀ Δmin Δmax : ℝ} (hΔ₀ : 0 < Δ₀) (hΔmin : 0 < Δmin) (hΔmin_le : Δmin ≤ Δmax) :
    ∃ (K : ℕ) (x : ℕ → EuclideanSpace ℝ (Fin n)) (m Δinit Δacc Ψ a : ℕ → ℝ)
      (ΔK : ℝ) (xtrial : EuclideanSpace ℝ (Fin n)) (ΨK : ℝ),
      IsSMILFiniteRun p (mixedIntSet Pbar I) f ϱ κ κm ε x₀ Δ₀ K x m Δinit Δacc Ψ a ΔK xtrial ΨK ∧
        (∀ k < K, Δinit (k + 1) ∈ Set.Icc Δmin Δmax) ∧
        IsEpsDeltaCritical p (mixedIntSet Pbar I) f ε ΔK (x K) ∧
        IsEpsCritical p (mixedIntSet Pbar I) f ε (x K) := by
  rcases exists_finiteRun_or_algTrajectory_of_reset (p := p) hPbar_closed hPbar_conv hC1 hlin hbdd
      hϱ0 hϱ1 hκ0 hκ1 hκm0 hκm1 hε.le hx₀ hΔ₀ hΔmin hΔmin_le with
    ⟨K, x, m, Δinit, Δacc, Ψ, a, ΔK, xtrial, ΨK, hrun, hreset⟩ |
    ⟨x, m, Δinit, Δacc, Ψ, a, _, _, htraj, _⟩
  · have hxK : x K ∈ mixedIntSet Pbar I := hrun.mem_feasible le_rfl
    have ⟨_, _, _, _, _, _, _, _, hΔK, hterm⟩ := hrun
    have heps_dcrit : IsEpsDeltaCritical p (mixedIntSet Pbar I) f ε ΔK (x K) :=
      hterm.isEpsDeltaCritical hPbar_closed hbdd hxK hε hΔK
    exact ⟨K, x, m, Δinit, Δacc, Ψ, a, ΔK, xtrial, ΨK, hrun, hreset, heps_dcrit,
      ⟨ΔK, hΔK, heps_dcrit⟩⟩
  · exact absurd ⟨x, m, Δinit, Δacc, Ψ, a, htraj.isSMILTrajectory⟩
      (not_exists_infinite_eps_trajectory hϱ0 hκm0 hκm1 hε hbdd_obj)

end FiniteTermination

/-! ### Non-vacuity witnesses on canonical mixed-integer polyhedra -/

section NonVacuity

private lemma isConvexPolyhedron_coord_ge_zero (i : Fin 2) :
    TauCeti.IsConvexPolyhedron {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x i} := by
  let g : EuclideanSpace ℝ (Fin 2) →ᴬ[ℝ] ℝ :=
    (-(EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)).toContinuousAffineMap
  have heq : {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x i} = {x | g x ≤ 0} := by ext x; simp [g]
  rw [heq]; exact TauCeti.isConvexPolyhedron_setOf_le g

private lemma isConvexPolyhedron_coord_le_one (i : Fin 2) :
    TauCeti.IsConvexPolyhedron {x : EuclideanSpace ℝ (Fin 2) | x i ≤ 1} := by
  let g : EuclideanSpace ℝ (Fin 2) →ᴬ[ℝ] ℝ :=
    ⟨(EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).toAffineMap -
        AffineMap.const ℝ (EuclideanSpace ℝ (Fin 2)) (1 : ℝ),
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous.sub continuous_const⟩
  have heq : {x : EuclideanSpace ℝ (Fin 2) | x i ≤ 1} = {x | g x ≤ 0} := by
    ext x; change x i ≤ 1 ↔ x i - 1 ≤ 0; constructor <;> intro h <;> linarith
  rw [heq]; exact TauCeti.isConvexPolyhedron_setOf_le g

private lemma hasBoundedIntVars_of_coord1_Icc {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS : ∀ y ∈ S, 0 ≤ y 1 ∧ y 1 ≤ 1) : HasBoundedIntVars ({1} : Finset (Fin 2)) S := by
  rw [hasBoundedIntVars_def, Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨1, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  refine (norm_le_l1Norm _).trans ?_
  rw [l1Norm_def, Fin.sum_univ_two]
  have h0 : |intPart ({1} : Finset (Fin 2)) y 0| = 0 := by simp
  have h1 : |intPart ({1} : Finset (Fin 2)) y 1| ≤ 1 := by
    simp only [intPart_apply, Finset.mem_singleton, ↓reduceIte, abs_le]
    exact ⟨by linarith [(hS y hy).1], (hS y hy).2⟩
  linarith

/-- Unconditional non-degenerate witness for `IsSMILFiniteRun` and
`convergence_to_critical_of_reset` on `[0, 1] × {0, 1} ⊂ ℝ²` (`I = {1}`, `f(x) = x₀² + x₁`): all
standing hypotheses (`TauCeti.IsConvexPolyhedron`, `(A1)`–`(A3)`) hold, and SMIL executes one
accepted step from `(1/2, 0)` to `(0, 0)` before terminating with `Ψ₁ = 0` at `(0, 0)`. -/
theorem nonvacuity_smil_finite_run :
    let I : Finset (Fin 2) := {1}
    let Pbar : Set (EuclideanSpace ℝ (Fin 2)) := {x | 0 ≤ x 0 ∧ x 0 ≤ 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1}
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (x 0) ^ 2 + x 1
    let p : PLNorm 2 I := plNormLInf 2 I
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 0]
    TauCeti.IsConvexPolyhedron Pbar ∧ IsC1LocLipGrad f ∧ IsLinearInIntVars I f ∧
      HasBoundedIntVars I (mixedIntSet Pbar I) ∧
      ∃ (x : ℕ → EuclideanSpace ℝ (Fin 2)) (m Δinit Δacc Ψ a : ℕ → ℝ)
        (ΔK : ℝ) (xtrial : EuclideanSpace ℝ (Fin 2)) (ΨK : ℝ),
        IsSMILFiniteRun p (mixedIntSet Pbar I) f (1 / 2) (1 / 2) 1 0 x₀ (1 / 2)
          1 x m Δinit Δacc Ψ a ΔK xtrial ΨK ∧
          ΨK = 0 ∧ IsCritical p (mixedIntSet Pbar I) f (x 1) := by
  let I : Finset (Fin 2) := {1}
  let Pbar : Set (EuclideanSpace ℝ (Fin 2)) := {x | 0 ≤ x 0 ∧ x 0 ≤ 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1}
  let X := mixedIntSet Pbar I
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (x 0) ^ 2 + x 1
  let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ WithLp.toLp 2 ![2 * x 0, 1]
  let p : PLNorm 2 I := plNormLInf 2 I
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 0]
  let x₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
  have hpoly : TauCeti.IsConvexPolyhedron Pbar := by
    have heq : Pbar = ({x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0} ∩
        {x : EuclideanSpace ℝ (Fin 2) | x 0 ≤ 1}) ∩
        ({x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 1} ∩
        {x : EuclideanSpace ℝ (Fin 2) | x 1 ≤ 1}) := by
      ext x; simp only [Pbar, Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto
    rw [heq]
    exact ((isConvexPolyhedron_coord_ge_zero 0).inter (isConvexPolyhedron_coord_le_one 0)).inter
      ((isConvexPolyhedron_coord_ge_zero 1).inter (isConvexPolyhedron_coord_le_one 1))
  have hfd : ∀ x : EuclideanSpace ℝ (Fin 2),
      HasFDerivAt f (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (g x)) x := by
    intro x
    have h0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 0) ^ 2)
        (((2 : ℝ) * x 0) • (EuclideanSpace.proj (0 : Fin 2) :
          EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) x := by
      simpa [Nat.cast_ofNat] using
        (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt.pow 2
    have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1)
        (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) x :=
      (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
    refine (h0.add h1).congr_fderiv ?_
    ext v
    simp only [g, InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_two,
      FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one]
    change 2 * x 0 * v 0 + v 1 = v 0 * (2 * x 0) + v 1 * 1
    ring
  have hgrad : ∀ x, gradient f x = g x := fun x ↦ by
    rw [(hfd x).hasGradientAt.gradient, LinearIsometryEquiv.symm_apply_apply]
  have hlip : LocallyLipschitz g := by
    refine (LipschitzWith.of_dist_le_mul (K := 2) fun u v ↦ ?_).locallyLipschitz
    have hdist : dist (g u) (g v) = 2 * |u 0 - v 0| := by
      rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp only [g, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, sub_self,
        norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
        Real.norm_eq_abs, sq_abs]
      rw [Real.sqrt_sq_eq_abs, show 2 * u 0 - 2 * v 0 = 2 * (u 0 - v 0) by ring,
        abs_mul, show |(2 : ℝ)| = 2 by norm_num]
    have hcoord : |u 0 - v 0| ≤ dist u v := by
      rw [dist_eq_norm]
      simpa [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (u - v) 0
    rw [hdist]
    push_cast
    linarith
  have hC1 : IsC1LocLipGrad f := by
    have hcont : Continuous
        (fun x ↦ InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (g x)) :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).continuous.comp hlip.continuous
    refine ⟨contDiff_one_iff_hasFDerivAt.mpr ⟨_, hcont, hfd⟩, ?_⟩
    rw [show gradient f = g from funext hgrad]
    exact hlip
  have hlin : IsLinearInIntVars I f := by
    refine ⟨fun x ↦ (x 0) ^ 2, WithLp.toLp 2 ![0, 1], fun x ↦ ?_, ?_, fun x ↦ ?_⟩
    · simp [I]
    · ext i; fin_cases i <;> simp [I]
    · simp only [f, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
  have hbdd : HasBoundedIntVars I X :=
    hasBoundedIntVars_of_coord1_Icc fun _ hy ↦ ⟨hy.1.2.2.1, hy.1.2.2.2⟩
  have hx₀_mem : x₀ ∈ X :=
    ⟨⟨by norm_num [x₀], by norm_num [x₀], by norm_num [x₀], by norm_num [x₀]⟩, fun i hi ↦ by
      simp only [I, Finset.mem_singleton] at hi; subst hi; exact ⟨0, by simp [x₀]⟩⟩
  have hx₁_mem : x₁ ∈ X :=
    ⟨⟨by norm_num [x₁], by norm_num [x₁], by norm_num [x₁], by norm_num [x₁]⟩, fun i hi ↦ by
      simp only [I, Finset.mem_singleton] at hi; subst hi; exact ⟨0, by simp [x₁]⟩⟩
  let x : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ if k = 0 then x₀ else x₁
  let m : ℕ → ℝ := fun k ↦ if k = 0 then 1 / 4 else 0
  let Δinit : ℕ → ℝ := fun _ ↦ 1 / 2
  let Δacc : ℕ → ℝ := fun _ ↦ 1 / 2
  let Ψ : ℕ → ℝ := fun _ ↦ 1 / 2
  let a : ℕ → ℝ := fun _ ↦ 1 / 4
  have hsol0 : IsSubproblemSol p X f x₀ (1 / 2) x₁ := by
    refine ⟨⟨hx₁_mem, ?_⟩, fun w hw ↦ ?_⟩
    · rw [mem_plClosedBall_iff, plNormLInf_apply, realInfNorm_le_iff (by norm_num)]
      intro i hi; fin_cases i
      · change |(x₁ - x₀) 0| ≤ 1 / 2; simp [x₀, x₁]
      · exact absurd (by simp [I]) hi
    · rw [hgrad, PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [g, x₀, x₁, RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      linarith [hw.1.1.1, hw.1.1.2.2.1]
  have hsol1 : IsSubproblemSol p X f x₁ (1 / 2) x₁ := by
    refine ⟨⟨hx₁_mem, self_mem_plClosedBall (by norm_num)⟩, fun w hw ↦ ?_⟩
    rw [hgrad, PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [g, x₁, RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith [hw.1.1.2.2.1]
  have hrun : IsSMILFiniteRun p X f (1 / 2) (1 / 2) 1 0 x₀ (1 / 2) 1 x m Δinit Δacc Ψ a
      (1 / 2) x₁ 0 := by
    refine ⟨rfl, hx₀_mem, by simp [m, f, x₀]; norm_num, rfl, by norm_num, ?_,
      fun _ _ ↦ ⟨0, by simp [Δacc, Δinit], fun i hi ↦ absurd hi (Nat.not_lt_zero i)⟩,
      ⟨0, by simp [Δinit], fun i hi ↦ absurd hi (Nat.not_lt_zero i)⟩, by norm_num,
      ⟨by simpa [x] using hsol1, by simp [x], le_rfl⟩⟩
    intro k hk
    have hk0 : k = 0 := by omega
    subst hk0
    refine ⟨⟨0, by simp [Δacc, Δinit]⟩, by simpa [x, Δacc] using hsol0, ?_, by simp [a, m, f, x,
      x₁],
      by norm_num [Ψ], by norm_num [Ψ, a], by simp [m, f, x, x₁],
      Or.inr ⟨1 / 2, 1 / 2, by norm_num, le_rfl, Set.left_mem_Icc.mpr le_rfl⟩⟩
    rw [hgrad, PiLp.inner_apply, Fin.sum_univ_two]
    simp [Ψ, g, x, x₀, x₁]
  have hconv := (convergence_to_critical_of_reset (p := p) hpoly.isClosed hpoly.convex hC1 hlin hbdd
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl hx₀_mem
    (by norm_num : (0 : ℝ) < 1 / 2)).1 hrun
  exact ⟨hpoly, hC1, hlin, hbdd, x, m, Δinit, Δacc, Ψ, a, 1 / 2, x₁, 0, hrun, hconv.1, hconv.2.2⟩

/-- Unconditional non-degenerate witness for an infinite reset-rule Algorithm 1 trajectory
(`IsSMILAlgTrajectory` + `IsResetRadiusRule`) on `[0, ∞) × {0, 1} ⊂ ℝ²` (`I = {1}`,
`f(x) = -x₀ - x₁`): all standing hypotheses (`TauCeti.IsConvexPolyhedron`, `(A1)`–`(A3)`) hold
and the trajectory `x k = (k, 1)` realizes outcome `(i)` with constant reset radius `Δinit k = 1`.
-/
theorem nonvacuity_smil_reset_trajectory :
    let I : Finset (Fin 2) := {1}
    let Pbar : Set (EuclideanSpace ℝ (Fin 2)) := {x | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1}
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ -x 0 - x 1
    let p : PLNorm 2 I := plNormLInf 2 I
    TauCeti.IsConvexPolyhedron Pbar ∧
      IsC1LocLipGrad f ∧
      IsLinearInIntVars I f ∧
      HasBoundedIntVars I (mixedIntSet Pbar I) ∧
      ∃ (x : ℕ → EuclideanSpace ℝ (Fin 2)) (m Δinit Δacc Ψ a : ℕ → ℝ),
        IsSMILAlgTrajectory p (mixedIntSet Pbar I) f (1 / 2) (1 / 2) 1 0 x m Δinit Δacc Ψ a ∧
          IsResetRadiusRule Δinit := by
  let I : Finset (Fin 2) := {1}
  let Pbar : Set (EuclideanSpace ℝ (Fin 2)) := {x | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1}
  let X := mixedIntSet Pbar I
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ -x 0 - x 1
  let g : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, -1]
  let p : PLNorm 2 I := plNormLInf 2 I
  have hpoly : TauCeti.IsConvexPolyhedron Pbar := by
    have heq : Pbar = {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0} ∩
        ({x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 1} ∩
          {x : EuclideanSpace ℝ (Fin 2) | x 1 ≤ 1}) := by
      ext x; simp only [Pbar, Set.mem_inter_iff, Set.mem_ofPred_eq]
    rw [heq]
    exact (isConvexPolyhedron_coord_ge_zero 0).inter
      ((isConvexPolyhedron_coord_ge_zero 1).inter (isConvexPolyhedron_coord_le_one 1))
  have hfd : ∀ x : EuclideanSpace ℝ (Fin 2),
      HasFDerivAt f (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) g) x := by
    intro x
    have h0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ -y 0)
        (-(EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) x :=
      (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt.neg
    have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1)
        (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) x :=
      (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
    refine (h0.sub h1).congr_fderiv ?_
    ext v
    simp only [g, InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_two,
      FunLike.coe_sub, FunLike.coe_neg, Pi.sub_apply, Pi.neg_apply, RCLike.inner_apply,
      conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one]
    change -v 0 - v 1 = v 0 * -1 + v 1 * -1
    ring
  have hgrad : ∀ x, gradient f x = g := fun x ↦ by
    rw [(hfd x).hasGradientAt.gradient, LinearIsometryEquiv.symm_apply_apply]
  have hC1 : IsC1LocLipGrad f := by
    refine ⟨contDiff_one_iff_hasFDerivAt.mpr ⟨_, continuous_const, hfd⟩, ?_⟩
    rw [show gradient f = fun _ ↦ g from funext hgrad]
    exact (LipschitzWith.const g).locallyLipschitz
  have hlin : IsLinearInIntVars I f := by
    refine ⟨fun x ↦ -x 0, WithLp.toLp 2 ![0, -1], fun x ↦ by simp [I],
      by ext i; fin_cases i <;> simp [I], fun x ↦ ?_⟩
    simp only [f, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hbdd : HasBoundedIntVars I X :=
    hasBoundedIntVars_of_coord1_Icc fun _ hy ↦ ⟨hy.1.2.1, hy.1.2.2⟩
  let x : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ WithLp.toLp 2 ![(k : ℝ), 1]
  let m : ℕ → ℝ := fun k ↦ -(k : ℝ) - 1
  let Δ : ℕ → ℝ := fun _ ↦ 1
  let Ψ : ℕ → ℝ := fun _ ↦ 1
  let a : ℕ → ℝ := fun _ ↦ 1
  have hx_mem : ∀ k : ℕ, x k ∈ X := fun k ↦
    ⟨⟨Nat.cast_nonneg k, by norm_num [x], by norm_num [x]⟩, fun i hi ↦ by
      simp only [I, Finset.mem_singleton] at hi; subst hi; exact ⟨1, by simp [x]⟩⟩
  have hsol : ∀ k : ℕ, IsSubproblemSol p X f (x k) 1 (x (k + 1)) := by
    intro k
    refine ⟨⟨hx_mem (k + 1), ?_⟩, fun w ⟨hwX, hwB⟩ ↦ ?_⟩
    · rw [mem_plClosedBall_iff, plNormLInf_apply, realInfNorm_le_iff zero_le_one]
      intro i hi; fin_cases i
      · change |(x (k + 1) - x k) 0| ≤ 1
        simp only [x, PiLp.sub_apply, Matrix.cons_val_zero, Nat.cast_add, Nat.cast_one]
        norm_num
      · exact absurd (by simp [I]) hi
    · rw [mem_plClosedBall_iff, plNormLInf_apply, realInfNorm_le_iff zero_le_one] at hwB
      have hw0_ub : w 0 ≤ (k : ℝ) + 1 := by
        have h1 : |w 0 - (k : ℝ)| ≤ 1 := by simpa [x] using hwB 0 (by simp [I])
        linarith [(abs_le.mp h1).2]
      rw [hgrad, PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [g, x, RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one,
        Nat.cast_add, Nat.cast_one]
      linarith [hwX.1.2.2]
  have hstep : ∀ k : ℕ, IsAcceptedStep p X f (1 / 2) (1 / 2) 1 0
      (x k) (m k) (Δ k) (x (k + 1)) (m (k + 1)) (Δ k) (Ψ k) (a k) (Δ (k + 1)) := by
    intro k
    refine ⟨⟨0, by simp [Δ]⟩, hsol k, ?_, ?_, by norm_num [Ψ], by norm_num [Ψ, a], ?_,
      Or.inr ⟨1, 1, one_pos, le_rfl, Set.left_mem_Icc.mpr le_rfl⟩⟩
    · rw [hgrad, PiLp.inner_apply, Fin.sum_univ_two]
      simp only [Ψ, g, x, PiLp.sub_apply, RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero,
        Matrix.cons_val_one, Nat.cast_add, Nat.cast_one]; ring
    · simp only [a, m, f, x, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_add, Nat.cast_one]
      ring
    · simp only [m, f, x, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_add, Nat.cast_one]
      ring
  have htraj : IsSMILAlgTrajectory p X f (1 / 2) (1 / 2) 1 0 x m Δ Δ Ψ a :=
    ⟨⟨hx_mem 0, by simp [m, f, x], one_pos, hstep⟩,
      fun _ ↦ ⟨0, by simp [Δ], fun i hi ↦ absurd hi (Nat.not_lt_zero i)⟩,
      1 / 2, 3 / 4, 1, 1, le_rfl, by norm_num, by norm_num, one_pos, le_rfl,
      fun _ ↦ Or.inr (Set.left_mem_Icc.mpr le_rfl)⟩
  exact ⟨hpoly, hC1, hlin, hbdd, x, m, Δ, Δ, Ψ, a, htraj,
    ⟨1, 1, one_pos, le_rfl, fun _ ↦ Set.left_mem_Icc.mpr le_rfl⟩⟩

end NonVacuity

end Papers.arxiv_2310_17285
