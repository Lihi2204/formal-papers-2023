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

/-!
# Two-Candidate Abstention ODE, Stopped Limits, and Rescaling Invariance

This module formalizes the two-candidate abstention dynamics and parameter-space analysis from
Sections 4.2 and 5.3–5.4 of `arXiv:2302.07993v2` (`BBDH.tex`) under
standard Lean axioms:

1. **Vector field regularity and bounds**: `C¹` regularity (`contDiffOn_abstentionField`) and
   global uniform norm bound (`exists_bound_abstentionField`) of
   `abstentionField f α β γ (ℓ, r) = (α * ∂S_L/∂ℓ(ℓ, r), β * ∂S_R/∂r(ℓ, r))` on `{(ℓ, r) | ℓ < r}`
   for `expKernel` (`abstentionEquilibrium_of_tendsto` holds for arbitrary `LoyaltyKernel`).
2. **Maximal open-interval solutions and coalescence**: `twoCandidateInterval`,
   `twoCandidateMaxSol`, and `exists_tendsto_twoCandidateMaxSol_nhdsLT` (any finite-time exit from
   `{ℓ < r}` converges to the diagonal `ℓ_∞ = r_∞`).
3. **Frozen trajectory and asymptotic limits**: `stoppedTrajectory2D`, `twoCandidateEllInfty`,
   `twoCandidateRInfty`, `twoCandidateQInfty` (`q_∞ = r_∞ - ℓ_∞`), vanishing gap under finite-time
   coalescence (`twoCandidateQInfty_eq_zero_of_not_Ici`), and reduced ratio function
   `reducedTwoCandidateQInfty` for `(ℓ₀, r₀) = (-3/2, 3/2)`.
4. **Time-rescaling invariance and interior equilibria**: invariance of maximal solutions and
   asymptotic limits under `(α, β) ↦ (c * α, c * β)` for `c > 0` (`twoCandidateMaxSol_rescale`,
   `stoppedTrajectory2D_rescale`, `twoCandidateEllInfty_rescale`, `twoCandidateRInfty_rescale`,
   `twoCandidateQInfty_rescale`, `twoCandidateQInfty_eq_reduced`), and the parameter-free
   equilibrium system `∂S_L/∂ℓ(ℓ_∞, r_∞) = 0`, `∂S_R/∂r(ℓ_∞, r_∞) = 0` whenever `q_∞ > 0`
   (`abstentionEquilibrium_of_tendsto`, `twoCandidate_equilibrium_of_qInfty_pos`).

## Main declarations

- `Papers.«arxiv-2302.07993».abstentionField`,
  `Papers.«arxiv-2302.07993».twoCandidateInterval`,
  `Papers.«arxiv-2302.07993».twoCandidateMaxSol`,
  `Papers.«arxiv-2302.07993».stoppedTrajectory2D`
- `Papers.«arxiv-2302.07993».twoCandidateEllInfty`,
  `Papers.«arxiv-2302.07993».twoCandidateRInfty`,
  `Papers.«arxiv-2302.07993».twoCandidateQInfty`,
  `Papers.«arxiv-2302.07993».reducedTwoCandidateQInfty`
- `Papers.«arxiv-2302.07993».twoCandidateMaxSol_rescale`,
  `Papers.«arxiv-2302.07993».twoCandidateQInfty_rescale`,
  `Papers.«arxiv-2302.07993».twoCandidateQInfty_eq_reduced`
- `Papers.«arxiv-2302.07993».abstentionEquilibrium_of_tendsto`,
  `Papers.«arxiv-2302.07993».twoCandidate_equilibrium_of_qInfty_pos`

## Source correspondence

- `BBDH.tex` (`arXiv:2302.07993v2`, submitted 2023-02-15,
  updated 2023-10-23):
  - Section 4.2 (`\label{eq:ODE1}`, `\label{eq:ODE2}`) and Section 5.3–5.4 (`\label{fig:Q_INFTY}`,
    frozen limits $\ell_\infty, r_\infty, q_\infty$, time-rescaling invariance, interior
    equilibrium system): `abstentionField`, `twoCandidateInterval`, `twoCandidateMaxSol`,
    `stoppedTrajectory2D`, `twoCandidateEllInfty`, `twoCandidateRInfty`, `twoCandidateQInfty`,
    `reducedTwoCandidateQInfty`, `twoCandidateQInfty_eq_zero_of_not_Ici`,
    `twoCandidateMaxSol_rescale`, `stoppedTrajectory2D_rescale`, `twoCandidateEllInfty_rescale`,
    `twoCandidateRInfty_rescale`, `twoCandidateQInfty_rescale`, `twoCandidateQInfty_eq_reduced`,
    `abstentionEquilibrium_of_tendsto`, `twoCandidate_equilibrium_of_qInfty_pos`

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2302_07993

open Filter MeasureTheory Metric Set Topology
open scoped Pointwise Topology

/-- Autonomous planar vector field `(ℓ, r) ↦ (α * ∂S_L/∂ℓ(ℓ, r), β * ∂S_R/∂r(ℓ, r))` governing
two-candidate dynamics with voter abstentions and exponential loyalty kernel. -/
noncomputable def abstentionField (f : PositiveC1Density) (α β γ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (α * partialVoteShareLeft f.pdf expKernel γ p.1 p.2,
    β * partialVoteShareRight f.pdf expKernel γ p.1 p.2)

/-- Definitional unfolding of `abstentionField`. -/
theorem abstentionField_def (f : PositiveC1Density) (α β γ : ℝ) :
    abstentionField f α β γ =
      fun p ↦ (α * partialVoteShareLeft f.pdf expKernel γ p.1 p.2,
        β * partialVoteShareRight f.pdf expKernel γ p.1 p.2) := by
  rfl

/-- Componentwise evaluation of `abstentionField`. -/
@[simp, grind =] theorem abstentionField_apply (f : PositiveC1Density) (α β γ : ℝ) (p : ℝ × ℝ) :
    abstentionField f α β γ p =
      (α * partialVoteShareLeft f.pdf expKernel γ p.1 p.2,
        β * partialVoteShareRight f.pdf expKernel γ p.1 p.2) := by
  rfl

/-- The open half-plane `{(ℓ, r) | ℓ < r}`. -/
private lemma isOpen_leftLtRight : IsOpen {p : ℝ × ℝ | p.1 < p.2} :=
  isOpen_lt continuous_fst continuous_snd

/-- Continuous differentiability (`C¹`) of `abstentionField f α β γ` on `{(ℓ, r) | ℓ < r}` for
`γ > 0`. -/
theorem contDiffOn_abstentionField (f : PositiveC1Density) (α β : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    ContDiffOn ℝ 1 (abstentionField f α β γ) {p : ℝ × ℝ | p.1 < p.2} := by
  rw [abstentionField_def, expKernel_def]
  exact (contDiffOn_const.mul (contDiffOn_partialVoteShareLeft_exp f hγ)).prodMk
    (contDiffOn_const.mul (contDiffOn_partialVoteShareRight_exp f hγ))

/-- Global uniform norm bound on `abstentionField f α β γ` for `γ > 0`. -/
theorem exists_bound_abstentionField (f : PositiveC1Density) (α β : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    ∃ B > 0, ∀ p : ℝ × ℝ, ‖abstentionField f α β γ p‖ ≤ B := by
  obtain ⟨B₁, hB₁pos, hB₁⟩ := exists_bound_partialVoteShareLeft f expLoyaltyKernel hγ
  obtain ⟨B₂, hB₂pos, hB₂⟩ := exists_bound_partialVoteShareRight f expLoyaltyKernel hγ
  let B : ℝ := (|α| + |β| + 1) * (B₁ + B₂)
  refine ⟨B, by positivity, fun p ↦ ?_⟩
  rw [abstentionField_apply, Prod.norm_def]
  have hL : |partialVoteShareLeft f.pdf expKernel γ p.1 p.2| ≤ B₁ := by
    simpa only [expLoyaltyKernel_kernel] using hB₁ p.1 p.2
  have hR : |partialVoteShareRight f.pdf expKernel γ p.1 p.2| ≤ B₂ := by
    simpa only [expLoyaltyKernel_kernel] using hB₂ p.1 p.2
  refine max_le ?_ ?_
  · rw [Real.norm_eq_abs, abs_mul]
    calc |α| * |partialVoteShareLeft f.pdf expKernel γ p.1 p.2|
        ≤ |α| * B₁ := mul_le_mul_of_nonneg_left hL (abs_nonneg α)
      _ ≤ B := by dsimp only [B]; nlinarith [abs_nonneg α, abs_nonneg β]
  · rw [Real.norm_eq_abs, abs_mul]
    calc |β| * |partialVoteShareRight f.pdf expKernel γ p.1 p.2|
        ≤ |β| * B₂ := mul_le_mul_of_nonneg_left hR (abs_nonneg β)
      _ ≤ B := by dsimp only [B]; nlinarith [abs_nonneg α, abs_nonneg β]

private lemma exists_twoCandidateMaxSol (f : PositiveC1Density) (α β : ℝ) {γ : ℝ} (hγ : 0 < γ)
    {ℓ₀ r₀ : ℝ} (hℓ₀ : ℓ₀ < r₀) :
    ∃ (J : Set ℝ) (traj : ℝ → ℝ × ℝ),
      IsOpen J ∧ J.OrdConnected ∧ (0 : ℝ) ∈ J ∧ traj 0 = (ℓ₀, r₀) ∧
      (∀ t ∈ J, (traj t).1 < (traj t).2 ∧ HasDerivAt traj (abstentionField f α β γ (traj t)) t) ∧
      (∀ (I : Set ℝ) (δ : ℝ → ℝ × ℝ), IsOpen I → I.OrdConnected → (0 : ℝ) ∈ I →
        δ 0 = (ℓ₀, r₀) →
        (∀ t ∈ I, (δ t).1 < (δ t).2 ∧ HasDerivAt δ (abstentionField f α β γ (δ t)) t) →
        I ⊆ J ∧ EqOn δ traj I) ∧
      (∀ (T : ℝ) (δ : ℝ → ℝ × ℝ), 0 < T → δ 0 = (ℓ₀, r₀) →
        (∀ t ∈ Ico 0 T, (δ t).1 < (δ t).2 ∧
          HasDerivWithinAt δ (abstentionField f α β γ (δ t)) (Ici 0) t) →
        Ico 0 T ⊆ J ∧ EqOn δ traj (Ico 0 T)) ∧
      (BddAbove J → ∀ K : Set (ℝ × ℝ), IsCompact K → K ⊆ {p : ℝ × ℝ | p.1 < p.2} →
        ∀ᶠ t in 𝓝[<] (sSup J), traj t ∉ K) :=
  ODE.exists_maximalSolutionOn_open isOpen_leftLtRight (contDiffOn_abstentionField f α β hγ) hℓ₀

/-- Maximal open existence interval containing `0` for the 2D two-candidate abstention ODE
starting at `(ℓ₀, r₀)` with `ℓ₀ < r₀`. -/
noncomputable def twoCandidateInterval (f : PositiveC1Density) (α β γ ℓ₀ r₀ : ℝ) : Set ℝ := by
  classical
  exact if h : 0 < γ ∧ ℓ₀ < r₀ then
    (exists_twoCandidateMaxSol f α β h.1 h.2).choose
  else univ

/-- Maximal open-interval solution `t ↦ (ℓ(t), r(t))` of the 2D two-candidate abstention ODE
starting at `(ℓ₀, r₀)` with `ℓ₀ < r₀`. -/
noncomputable def twoCandidateMaxSol (f : PositiveC1Density) (α β γ ℓ₀ r₀ : ℝ) :
    ℝ → ℝ × ℝ := by
  classical
  exact if h : 0 < γ ∧ ℓ₀ < r₀ then
    (exists_twoCandidateMaxSol f α β h.1 h.2).choose_spec.choose
  else fun _ ↦ (ℓ₀, r₀)

private lemma twoCandidateInterval_of_pos (f : PositiveC1Density) (α β : ℝ)
    {γ : ℝ} (hγ : 0 < γ) {ℓ₀ r₀ : ℝ} (hℓ₀ : ℓ₀ < r₀) :
    twoCandidateInterval f α β γ ℓ₀ r₀ =
      (exists_twoCandidateMaxSol f α β hγ hℓ₀).choose := by
  classical
  dsimp only [twoCandidateInterval]
  split_ifs with hp
  · rfl
  · exact absurd ⟨hγ, hℓ₀⟩ hp

private lemma twoCandidateMaxSol_of_pos (f : PositiveC1Density) (α β : ℝ)
    {γ : ℝ} (hγ : 0 < γ) {ℓ₀ r₀ : ℝ} (hℓ₀ : ℓ₀ < r₀) :
    twoCandidateMaxSol f α β γ ℓ₀ r₀ =
      (exists_twoCandidateMaxSol f α β hγ hℓ₀).choose_spec.choose := by
  classical
  dsimp only [twoCandidateMaxSol]
  split_ifs with hp
  · rfl
  · exact absurd ⟨hγ, hℓ₀⟩ hp

/-- `twoCandidateInterval` is open. -/
lemma twoCandidateInterval_isOpen (f : PositiveC1Density) (α β γ ℓ₀ r₀ : ℝ) :
    IsOpen (twoCandidateInterval f α β γ ℓ₀ r₀) := by
  classical
  dsimp only [twoCandidateInterval]
  split_ifs with h
  · exact (exists_twoCandidateMaxSol f α β h.1 h.2).choose_spec.choose_spec.1
  · exact isOpen_univ

/-- `twoCandidateInterval` is order-connected. -/
lemma twoCandidateInterval_ordConnected (f : PositiveC1Density) (α β γ ℓ₀ r₀ : ℝ) :
    (twoCandidateInterval f α β γ ℓ₀ r₀).OrdConnected := by
  classical
  dsimp only [twoCandidateInterval]
  split_ifs with h
  · exact (exists_twoCandidateMaxSol f α β h.1 h.2).choose_spec.choose_spec.2.1
  · exact ordConnected_univ

/-- `0` lies in `twoCandidateInterval`. -/
lemma zero_mem_twoCandidateInterval (f : PositiveC1Density) (α β γ ℓ₀ r₀ : ℝ) :
    (0 : ℝ) ∈ twoCandidateInterval f α β γ ℓ₀ r₀ := by
  classical
  dsimp only [twoCandidateInterval]
  split_ifs with h
  · exact (exists_twoCandidateMaxSol f α β h.1 h.2).choose_spec.choose_spec.2.2.1
  · exact mem_univ 0

/-- Initial condition `twoCandidateMaxSol f α β γ ℓ₀ r₀ 0 = (ℓ₀, r₀)`. -/
@[simp] lemma twoCandidateMaxSol_zero (f : PositiveC1Density) (α β γ ℓ₀ r₀ : ℝ) :
    twoCandidateMaxSol f α β γ ℓ₀ r₀ 0 = (ℓ₀, r₀) := by
  classical
  dsimp only [twoCandidateMaxSol]
  split_ifs with h
  · exact (exists_twoCandidateMaxSol f α β h.1 h.2).choose_spec.choose_spec.2.2.2.1
  · rfl

/-- Domain invariance `(twoCandidateMaxSol f α β γ ℓ₀ r₀ t).1 <`
`(twoCandidateMaxSol f α β γ ℓ₀ r₀ t).2` on `twoCandidateInterval`. -/
lemma twoCandidateMaxSol_lt (f : PositiveC1Density) (α β : ℝ) {γ : ℝ} (hγ : 0 < γ)
    {ℓ₀ r₀ : ℝ} (hℓ₀ : ℓ₀ < r₀) {t : ℝ}
    (ht : t ∈ twoCandidateInterval f α β γ ℓ₀ r₀) :
    (twoCandidateMaxSol f α β γ ℓ₀ r₀ t).1 < (twoCandidateMaxSol f α β γ ℓ₀ r₀ t).2 := by
  rw [twoCandidateInterval_of_pos f α β hγ hℓ₀] at ht
  rw [twoCandidateMaxSol_of_pos f α β hγ hℓ₀]
  exact ((exists_twoCandidateMaxSol f α β hγ hℓ₀).choose_spec.choose_spec.2.2.2.2.1 t ht).1

/-- Pointwise derivative `HasDerivAt` along `twoCandidateMaxSol` on `twoCandidateInterval`. -/
lemma twoCandidateMaxSol_hasDerivAt (f : PositiveC1Density) (α β : ℝ) {γ : ℝ} (hγ : 0 < γ)
    {ℓ₀ r₀ : ℝ} (hℓ₀ : ℓ₀ < r₀) {t : ℝ} (ht : t ∈ twoCandidateInterval f α β γ ℓ₀ r₀) :
    HasDerivAt (twoCandidateMaxSol f α β γ ℓ₀ r₀)
      (abstentionField f α β γ (twoCandidateMaxSol f α β γ ℓ₀ r₀ t)) t := by
  rw [twoCandidateInterval_of_pos f α β hγ hℓ₀] at ht
  rw [twoCandidateMaxSol_of_pos f α β hγ hℓ₀]
  exact ((exists_twoCandidateMaxSol f α β hγ hℓ₀).choose_spec.choose_spec.2.2.2.2.1 t ht).2

/-- Left component derivative along `twoCandidateMaxSol` on `twoCandidateInterval`. -/
lemma twoCandidateMaxSol_hasDerivAt_left (f : PositiveC1Density) (α β : ℝ) {γ : ℝ} (hγ : 0 < γ)
    {ℓ₀ r₀ : ℝ} (hℓ₀ : ℓ₀ < r₀) {t : ℝ} (ht : t ∈ twoCandidateInterval f α β γ ℓ₀ r₀) :
    HasDerivAt (fun s ↦ (twoCandidateMaxSol f α β γ ℓ₀ r₀ s).1)
      (α * partialVoteShareLeft f.pdf expKernel γ
        (twoCandidateMaxSol f α β γ ℓ₀ r₀ t).1 (twoCandidateMaxSol f α β γ ℓ₀ r₀ t).2) t :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
    (twoCandidateMaxSol_hasDerivAt f α β hγ hℓ₀ ht)

/-- Right component derivative along `twoCandidateMaxSol` on `twoCandidateInterval`. -/
lemma twoCandidateMaxSol_hasDerivAt_right (f : PositiveC1Density) (α β : ℝ) {γ : ℝ} (hγ : 0 < γ)
    {ℓ₀ r₀ : ℝ} (hℓ₀ : ℓ₀ < r₀) {t : ℝ} (ht : t ∈ twoCandidateInterval f α β γ ℓ₀ r₀) :
    HasDerivAt (fun s ↦ (twoCandidateMaxSol f α β γ ℓ₀ r₀ s).2)
      (β * partialVoteShareRight f.pdf expKernel γ
        (twoCandidateMaxSol f α β γ ℓ₀ r₀ t).1 (twoCandidateMaxSol f α β γ ℓ₀ r₀ t).2) t :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
    (twoCandidateMaxSol_hasDerivAt f α β hγ hℓ₀ ht)

/-- Maximality and uniqueness of `twoCandidateMaxSol` among open-interval solutions. -/
lemma twoCandidateMaxSol_eqOn_open (f : PositiveC1Density) (α β : ℝ) {γ : ℝ} (hγ : 0 < γ)
    {ℓ₀ r₀ : ℝ} (hℓ₀ : ℓ₀ < r₀) {I : Set ℝ} {δ : ℝ → ℝ × ℝ} (hI_open : IsOpen I)
    (hI_ord : I.OrdConnected) (h0I : (0 : ℝ) ∈ I) (hδ0 : δ 0 = (ℓ₀, r₀))
    (hδ : ∀ t ∈ I, (δ t).1 < (δ t).2 ∧ HasDerivAt δ (abstentionField f α β γ (δ t)) t) :
    I ⊆ twoCandidateInterval f α β γ ℓ₀ r₀ ∧
      EqOn δ (twoCandidateMaxSol f α β γ ℓ₀ r₀) I := by
  rw [twoCandidateInterval_of_pos f α β hγ hℓ₀, twoCandidateMaxSol_of_pos f α β hγ hℓ₀]
  exact (exists_twoCandidateMaxSol f α β hγ hℓ₀).choose_spec.choose_spec.2.2.2.2.2.1
    I δ hI_open hI_ord h0I hδ0 hδ

/-- Forward uniqueness of `twoCandidateMaxSol` on `[0, T)`. -/
lemma twoCandidateMaxSol_eqOn_Ico (f : PositiveC1Density) (α β : ℝ) {γ : ℝ} (hγ : 0 < γ)
    {ℓ₀ r₀ : ℝ} (hℓ₀ : ℓ₀ < r₀) {T : ℝ} {δ : ℝ → ℝ × ℝ} (hT : 0 < T) (hδ0 : δ 0 = (ℓ₀, r₀))
    (hδ : ∀ t ∈ Ico 0 T,
      (δ t).1 < (δ t).2 ∧ HasDerivWithinAt δ (abstentionField f α β γ (δ t)) (Ici 0) t) :
    Ico 0 T ⊆ twoCandidateInterval f α β γ ℓ₀ r₀ ∧
      EqOn δ (twoCandidateMaxSol f α β γ ℓ₀ r₀) (Ico 0 T) := by
  rw [twoCandidateInterval_of_pos f α β hγ hℓ₀, twoCandidateMaxSol_of_pos f α β hγ hℓ₀]
  exact (exists_twoCandidateMaxSol f α β hγ hℓ₀).choose_spec.choose_spec.2.2.2.2.2.2.1
    T δ hT hδ0 hδ

/-- Compact escape from `{(ℓ, r) | ℓ < r}` at any finite right endpoint `sSup J`. -/
lemma twoCandidateMaxSol_escape (f : PositiveC1Density) (α β : ℝ) {γ : ℝ} (hγ : 0 < γ)
    {ℓ₀ r₀ : ℝ} (hℓ₀ : ℓ₀ < r₀)
    (hbdd : BddAbove (twoCandidateInterval f α β γ ℓ₀ r₀)) {K : Set (ℝ × ℝ)}
    (hK : IsCompact K) (hKU : K ⊆ {p : ℝ × ℝ | p.1 < p.2}) :
    ∀ᶠ t in 𝓝[<] (sSup (twoCandidateInterval f α β γ ℓ₀ r₀)),
      twoCandidateMaxSol f α β γ ℓ₀ r₀ t ∉ K := by
  rw [twoCandidateInterval_of_pos f α β hγ hℓ₀] at hbdd ⊢
  rw [twoCandidateMaxSol_of_pos f α β hγ hℓ₀]
  exact (exists_twoCandidateMaxSol f α β hγ hℓ₀).choose_spec.choose_spec.2.2.2.2.2.2.2
    hbdd K hK hKU

/-- When `J := twoCandidateInterval f α β γ ℓ₀ r₀` is bounded above, `0 < sSup J` and
`[0, sSup J) ⊆ J`. -/
lemma Ico_sSup_subset_twoCandidateInterval (f : PositiveC1Density) (α β γ ℓ₀ r₀ : ℝ)
    (hbdd : BddAbove (twoCandidateInterval f α β γ ℓ₀ r₀)) :
    0 < sSup (twoCandidateInterval f α β γ ℓ₀ r₀) ∧
      Ico 0 (sSup (twoCandidateInterval f α β γ ℓ₀ r₀)) ⊆
        twoCandidateInterval f α β γ ℓ₀ r₀ := by
  set J := twoCandidateInterval f α β γ ℓ₀ r₀
  have h0J : (0 : ℝ) ∈ J := zero_mem_twoCandidateInterval f α β γ ℓ₀ r₀
  have hlub : IsLUB J (sSup J) := isLUB_csSup ⟨0, h0J⟩ hbdd
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (twoCandidateInterval_isOpen f α β γ ℓ₀ r₀) 0 h0J
  rw [Real.ball_eq_Ioo, zero_sub, zero_add] at hball
  have hT_pos : 0 < sSup J :=
    lt_of_lt_of_le (half_pos hε) (hlub.1 (hball ⟨by linarith, by linarith⟩))
  refine ⟨hT_pos, fun t ht ↦ ?_⟩
  obtain ⟨s, hs, hts, -⟩ := hlub.exists_between ht.2
  exact (twoCandidateInterval_ordConnected f α β γ ℓ₀ r₀).out h0J hs ⟨ht.1, hts.le⟩

/-- When `twoCandidateInterval` is bounded above (`γ > 0`, `ℓ₀ < r₀`), uniform boundedness of
`abstentionField` implies `twoCandidateMaxSol` is Lipschitz on `[0, sSup J)` and hence converges
as `t → (sSup J)⁻` to a limit point on the diagonal `ℓ_∞ = r_∞`. -/
theorem exists_tendsto_twoCandidateMaxSol_nhdsLT (f : PositiveC1Density) (α β : ℝ)
    {γ : ℝ} (hγ : 0 < γ) {ℓ₀ r₀ : ℝ} (hℓ₀ : ℓ₀ < r₀)
    (hbdd : BddAbove (twoCandidateInterval f α β γ ℓ₀ r₀)) :
    ∃ pInf : ℝ × ℝ,
      Tendsto (twoCandidateMaxSol f α β γ ℓ₀ r₀)
        (𝓝[<] (sSup (twoCandidateInterval f α β γ ℓ₀ r₀))) (𝓝 pInf) ∧
      pInf.1 = pInf.2 := by
  set J := twoCandidateInterval f α β γ ℓ₀ r₀
  set traj := twoCandidateMaxSol f α β γ ℓ₀ r₀
  obtain ⟨hT_pos, hIco_sub⟩ := Ico_sSup_subset_twoCandidateInterval f α β γ ℓ₀ r₀ hbdd
  obtain ⟨B, hBpos, hB⟩ := exists_bound_abstentionField f α β hγ
  have hlip : ∀ s t : ℝ, s ∈ Ico 0 (sSup J) → t ∈ Ico 0 (sSup J) →
      dist (traj s) (traj t) ≤ B * |s - t| := by
    suffices hle : ∀ s t : ℝ, s ∈ Ico 0 (sSup J) → t ∈ Ico 0 (sSup J) → s ≤ t →
        dist (traj s) (traj t) ≤ B * |s - t| by
      intro s t hs ht
      rcases le_total s t with hst | hts
      · exact hle s t hs ht hst
      · rw [dist_comm, abs_sub_comm]
        exact hle t s ht hs hts
    intro s t hs ht hst
    have hIcc : Icc s t ⊆ J := fun u hu ↦ hIco_sub ⟨hs.1.trans hu.1, hu.2.trans_lt ht.2⟩
    have hm := (convex_Icc s t).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := traj) (f' := fun u ↦ abstentionField f α β γ (traj u))
      (fun u hu ↦ (twoCandidateMaxSol_hasDerivAt f α β hγ hℓ₀ (hIcc hu)).hasDerivWithinAt)
      (fun u _ ↦ hB (traj u))
      ⟨le_rfl, hst⟩ ⟨hst, le_rfl⟩
    rw [dist_comm, dist_eq_norm]
    rw [Real.norm_eq_abs, abs_sub_comm] at hm
    exact hm
  have hcauchy : Cauchy (Filter.map traj (𝓝[<] (sSup J))) := by
    rw [Metric.cauchy_iff]
    refine ⟨inferInstance, fun ε hε ↦ ?_⟩
    let δ : ℝ := min (sSup J / 2) (ε / (2 * B))
    have hδ_pos : 0 < δ := lt_min (half_pos hT_pos) (by positivity)
    refine ⟨traj '' Ioo (sSup J - δ) (sSup J),
      image_mem_map (Ioo_mem_nhdsLT (sub_lt_self (sSup J) hδ_pos)), ?_⟩
    rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
    have hs_mem : s ∈ Ico 0 (sSup J) :=
      ⟨by linarith [hs.1, min_le_left (sSup J / 2) (ε / (2 * B))], hs.2⟩
    have ht_mem : t ∈ Ico 0 (sSup J) :=
      ⟨by linarith [ht.1, min_le_left (sSup J / 2) (ε / (2 * B))], ht.2⟩
    have hst_abs : |s - t| ≤ δ := by
      rw [abs_le]
      constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
    calc dist (traj s) (traj t) ≤ B * |s - t| := hlip s t hs_mem ht_mem
      _ ≤ B * δ := mul_le_mul_of_nonneg_left hst_abs hBpos.le
      _ ≤ B * (ε / (2 * B)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hBpos.le
      _ = ε / 2 := by field_simp [hBpos.ne']
      _ < ε := half_lt_self hε
  obtain ⟨pInf, hpInf_le⟩ := CompleteSpace.complete hcauchy
  have hpInf : Tendsto traj (𝓝[<] (sSup J)) (𝓝 pInf) := hpInf_le
  refine ⟨pInf, hpInf, ?_⟩
  have hle_diag : pInf.1 ≤ pInf.2 := by
    have htend1 : Tendsto (fun t ↦ (traj t).1) (𝓝[<] (sSup J)) (𝓝 pInf.1) :=
      continuous_fst.continuousAt.tendsto.comp hpInf
    have htend2 : Tendsto (fun t ↦ (traj t).2) (𝓝[<] (sSup J)) (𝓝 pInf.2) :=
      continuous_snd.continuousAt.tendsto.comp hpInf
    exact le_of_tendsto_of_tendsto htend1 htend2
      (mem_of_superset (Ioo_mem_nhdsLT hT_pos) fun t ht ↦
        (twoCandidateMaxSol_lt f α β hγ hℓ₀ (hIco_sub ⟨ht.1.le, ht.2⟩)).le)
  rcases eq_or_lt_of_le hle_diag with heq | hlt_diag
  · exact heq
  · exfalso
    let K : Set (ℝ × ℝ) := closedBall pInf ((pInf.2 - pInf.1) / 4)
    have hKU : K ⊆ {p : ℝ × ℝ | p.1 < p.2} := by
      intro p hp
      rw [mem_closedBall, dist_eq_norm, Prod.norm_def] at hp
      have h1 : |p.1 - pInf.1| ≤ (pInf.2 - pInf.1) / 4 := (le_max_left _ _).trans hp
      have h2 : |p.2 - pInf.2| ≤ (pInf.2 - pInf.1) / 4 := (le_max_right _ _).trans hp
      change p.1 < p.2
      linarith [(abs_le.mp h1).2, (abs_le.mp h2).1]
    have hesc := twoCandidateMaxSol_escape f α β hγ hℓ₀ hbdd (isCompact_closedBall _ _) hKU
    have hrad : 0 < (pInf.2 - pInf.1) / 4 := by linarith [hlt_diag]
    have hmem_ball := hpInf.eventually (Metric.ball_mem_nhds pInf hrad)
    obtain ⟨t, ht_in, ht_out⟩ := (Filter.Eventually.and hmem_ball hesc).exists
    exact ht_out (Metric.ball_subset_closedBall ht_in)

/-- Frozen 2D trajectory on `[0, ∞)`, remaining equal to `twoCandidateMaxSol` prior to any
coalescence time `sSup J` and freezing at `lim_{t → (sSup J)⁻} traj(t)` once the candidates meet. -/
noncomputable def stoppedTrajectory2D (f : PositiveC1Density) (α β γ ℓ₀ r₀ t : ℝ) : ℝ × ℝ := by
  classical
  exact if Ici (0 : ℝ) ⊆ twoCandidateInterval f α β γ ℓ₀ r₀ then
    twoCandidateMaxSol f α β γ ℓ₀ r₀ t
  else if t < sSup (twoCandidateInterval f α β γ ℓ₀ r₀) then
    twoCandidateMaxSol f α β γ ℓ₀ r₀ t
  else Filter.limUnder (𝓝[<] (sSup (twoCandidateInterval f α β γ ℓ₀ r₀)))
    (twoCandidateMaxSol f α β γ ℓ₀ r₀)

/-- Definitional unfolding of `stoppedTrajectory2D`. -/
theorem stoppedTrajectory2D_def (f : PositiveC1Density) (α β γ ℓ₀ r₀ : ℝ) :
    stoppedTrajectory2D f α β γ ℓ₀ r₀ = fun t ↦ by
      classical
      exact if Ici (0 : ℝ) ⊆ twoCandidateInterval f α β γ ℓ₀ r₀ then
        twoCandidateMaxSol f α β γ ℓ₀ r₀ t
      else if t < sSup (twoCandidateInterval f α β γ ℓ₀ r₀) then
        twoCandidateMaxSol f α β γ ℓ₀ r₀ t
      else Filter.limUnder (𝓝[<] (sSup (twoCandidateInterval f α β γ ℓ₀ r₀)))
        (twoCandidateMaxSol f α β γ ℓ₀ r₀) := by
  rfl

/-- Pointwise evaluation of `stoppedTrajectory2D`. -/
@[simp, grind =] theorem stoppedTrajectory2D_apply (f : PositiveC1Density) (α β γ ℓ₀ r₀ t : ℝ) :
    stoppedTrajectory2D f α β γ ℓ₀ r₀ t = by
      classical
      exact if Ici (0 : ℝ) ⊆ twoCandidateInterval f α β γ ℓ₀ r₀ then
        twoCandidateMaxSol f α β γ ℓ₀ r₀ t
      else if t < sSup (twoCandidateInterval f α β γ ℓ₀ r₀) then
        twoCandidateMaxSol f α β γ ℓ₀ r₀ t
      else Filter.limUnder (𝓝[<] (sSup (twoCandidateInterval f α β γ ℓ₀ r₀)))
        (twoCandidateMaxSol f α β γ ℓ₀ r₀) := by
  rfl

/-- Initial value `stoppedTrajectory2D f α β γ ℓ₀ r₀ 0 = (ℓ₀, r₀)`. -/
lemma stoppedTrajectory2D_zero (f : PositiveC1Density) (α β γ ℓ₀ r₀ : ℝ) :
    stoppedTrajectory2D f α β γ ℓ₀ r₀ 0 = (ℓ₀, r₀) := by
  classical
  rw [stoppedTrajectory2D_apply]
  split_ifs with hIci h0
  · exact twoCandidateMaxSol_zero f α β γ ℓ₀ r₀
  · exact twoCandidateMaxSol_zero f α β γ ℓ₀ r₀
  · exfalso
    have hbdd : BddAbove (twoCandidateInterval f α β γ ℓ₀ r₀) := by
      by_contra hunb
      apply hIci
      intro t ht
      obtain ⟨s, hs, hts⟩ := not_bddAbove_iff.mp hunb t
      exact (twoCandidateInterval_ordConnected f α β γ ℓ₀ r₀).out
        (zero_mem_twoCandidateInterval f α β γ ℓ₀ r₀) hs ⟨ht, hts.le⟩
    exact h0 (Ico_sSup_subset_twoCandidateInterval f α β γ ℓ₀ r₀ hbdd).1

/-- Asymptotic left-candidate position `ℓ_∞ = lim_{t → ∞} ℓ(t)` of the frozen 2D abstention
dynamics. -/
noncomputable def twoCandidateEllInfty (f : PositiveC1Density) (α β γ ℓ₀ r₀ : ℝ) : ℝ :=
  (Filter.limUnder Filter.atTop (stoppedTrajectory2D f α β γ ℓ₀ r₀)).1

/-- Definitional unfolding of `twoCandidateEllInfty`. -/
theorem twoCandidateEllInfty_def (f : PositiveC1Density) (α β γ ℓ₀ r₀ : ℝ) :
    twoCandidateEllInfty f α β γ ℓ₀ r₀ =
      (Filter.limUnder Filter.atTop (stoppedTrajectory2D f α β γ ℓ₀ r₀)).1 := by
  rfl

/-- Pointwise evaluation of `twoCandidateEllInfty`. -/
@[simp, grind =] theorem twoCandidateEllInfty_apply (f : PositiveC1Density) (α β γ ℓ₀ r₀ : ℝ) :
    twoCandidateEllInfty f α β γ ℓ₀ r₀ =
      (Filter.limUnder Filter.atTop (stoppedTrajectory2D f α β γ ℓ₀ r₀)).1 := by
  rfl

/-- Asymptotic right-candidate position `r_∞ = lim_{t → ∞} r(t)` of the frozen 2D abstention
dynamics. -/
noncomputable def twoCandidateRInfty (f : PositiveC1Density) (α β γ ℓ₀ r₀ : ℝ) : ℝ :=
  (Filter.limUnder Filter.atTop (stoppedTrajectory2D f α β γ ℓ₀ r₀)).2

/-- Definitional unfolding of `twoCandidateRInfty`. -/
theorem twoCandidateRInfty_def (f : PositiveC1Density) (α β γ ℓ₀ r₀ : ℝ) :
    twoCandidateRInfty f α β γ ℓ₀ r₀ =
      (Filter.limUnder Filter.atTop (stoppedTrajectory2D f α β γ ℓ₀ r₀)).2 := by
  rfl

/-- Pointwise evaluation of `twoCandidateRInfty`. -/
@[simp, grind =] theorem twoCandidateRInfty_apply (f : PositiveC1Density) (α β γ ℓ₀ r₀ : ℝ) :
    twoCandidateRInfty f α β γ ℓ₀ r₀ =
      (Filter.limUnder Filter.atTop (stoppedTrajectory2D f α β γ ℓ₀ r₀)).2 := by
  rfl

/-- Asymptotic ideological gap `q_∞ = r_∞ - ℓ_∞` of the frozen 2D abstention dynamics. -/
noncomputable def twoCandidateQInfty (f : PositiveC1Density) (α β γ ℓ₀ r₀ : ℝ) : ℝ :=
  twoCandidateRInfty f α β γ ℓ₀ r₀ - twoCandidateEllInfty f α β γ ℓ₀ r₀

/-- Definitional unfolding of `twoCandidateQInfty`. -/
theorem twoCandidateQInfty_def (f : PositiveC1Density) (α β γ ℓ₀ r₀ : ℝ) :
    twoCandidateQInfty f α β γ ℓ₀ r₀ =
      twoCandidateRInfty f α β γ ℓ₀ r₀ - twoCandidateEllInfty f α β γ ℓ₀ r₀ := by
  rfl

/-- Pointwise evaluation of `twoCandidateQInfty`. -/
@[simp, grind =] theorem twoCandidateQInfty_apply (f : PositiveC1Density) (α β γ ℓ₀ r₀ : ℝ) :
    twoCandidateQInfty f α β γ ℓ₀ r₀ =
      twoCandidateRInfty f α β γ ℓ₀ r₀ - twoCandidateEllInfty f α β γ ℓ₀ r₀ := by
  rfl

/-- Reduced asymptotic ideological gap `q_∞(β / α, γ)` normalized to `α = 1` and canonical symmetric
initial positions `(ℓ₀, r₀) = (-3/2, 3/2)` (`\label{fig:Q_INFTY}`). -/
noncomputable def reducedTwoCandidateQInfty (f : PositiveC1Density) (ratio γ : ℝ) : ℝ :=
  twoCandidateQInfty f 1 ratio γ (-(3 / 2 : ℝ)) (3 / 2 : ℝ)

/-- Definitional unfolding of `reducedTwoCandidateQInfty`. -/
theorem reducedTwoCandidateQInfty_def (f : PositiveC1Density) (ratio γ : ℝ) :
    reducedTwoCandidateQInfty f ratio γ =
      twoCandidateQInfty f 1 ratio γ (-(3 / 2 : ℝ)) (3 / 2 : ℝ) := by
  rfl

/-- Pointwise evaluation of `reducedTwoCandidateQInfty`. -/
@[simp, grind =] theorem reducedTwoCandidateQInfty_apply (f : PositiveC1Density) (ratio γ : ℝ) :
    reducedTwoCandidateQInfty f ratio γ =
      twoCandidateQInfty f 1 ratio γ (-(3 / 2 : ℝ)) (3 / 2 : ℝ) := by
  rfl

/-- When the maximal existence interval of the 2D abstention ODE fails to contain `[0, ∞)`
(`γ > 0`, `ℓ₀ < r₀`), the candidates coalesce at `sSup J` and `q_∞ = 0`. -/
theorem twoCandidateQInfty_eq_zero_of_not_Ici (f : PositiveC1Density) (α β : ℝ)
    {γ : ℝ} (hγ : 0 < γ) {ℓ₀ r₀ : ℝ} (hℓ₀ : ℓ₀ < r₀)
    (hnot : ¬ (Ici (0 : ℝ) ⊆ twoCandidateInterval f α β γ ℓ₀ r₀)) :
    twoCandidateQInfty f α β γ ℓ₀ r₀ = 0 := by
  set J := twoCandidateInterval f α β γ ℓ₀ r₀
  set traj := twoCandidateMaxSol f α β γ ℓ₀ r₀
  have hbdd : BddAbove J := by
    by_contra hunb
    apply hnot
    intro t ht
    obtain ⟨s, hs, hts⟩ := not_bddAbove_iff.mp hunb t
    exact (twoCandidateInterval_ordConnected f α β γ ℓ₀ r₀).out
      (zero_mem_twoCandidateInterval f α β γ ℓ₀ r₀) hs ⟨ht, hts.le⟩
  obtain ⟨pInf, hpInf, hdiag⟩ := exists_tendsto_twoCandidateMaxSol_nhdsLT f α β hγ hℓ₀ hbdd
  have hlim_eq : Filter.limUnder (𝓝[<] (sSup J)) traj = pInf := hpInf.limUnder_eq
  have hev : stoppedTrajectory2D f α β γ ℓ₀ r₀ =ᶠ[atTop] fun _ ↦ pInf := by
    refine eventually_atTop.mpr ⟨sSup J, fun t ht ↦ ?_⟩
    rw [stoppedTrajectory2D_apply]
    split_ifs with h1 h2
    · exact absurd h1 hnot
    · exact absurd h2 (not_lt.mpr ht)
    · exact hlim_eq
  have htend_stopped : Tendsto (stoppedTrajectory2D f α β γ ℓ₀ r₀) atTop (𝓝 pInf) :=
    tendsto_const_nhds.congr' hev.symm
  rw [twoCandidateQInfty_apply, twoCandidateRInfty_apply, twoCandidateEllInfty_apply,
    htend_stopped.limUnder_eq, hdiag, sub_self]

/-- **Time-rescaling covariance of the 2D abstention ODE**: scaling `(α, β)` by `c > 0`
rescales the maximal existence interval by `c⁻¹` and time-rescales the maximal solution as
`t ↦ traj (c * t)`. -/
theorem twoCandidateMaxSol_rescale (f : PositiveC1Density) (α β : ℝ) {γ c : ℝ}
    (hγ : 0 < γ) (hc : 0 < c) {ℓ₀ r₀ : ℝ} (hℓ₀ : ℓ₀ < r₀) :
    twoCandidateInterval f (c * α) (c * β) γ ℓ₀ r₀ =
        (fun t : ℝ ↦ c * t) ⁻¹' twoCandidateInterval f α β γ ℓ₀ r₀ ∧
      EqOn (twoCandidateMaxSol f (c * α) (c * β) γ ℓ₀ r₀)
        (fun t ↦ twoCandidateMaxSol f α β γ ℓ₀ r₀ (c * t))
        (twoCandidateInterval f (c * α) (c * β) γ ℓ₀ r₀) := by
  set J := twoCandidateInterval f α β γ ℓ₀ r₀
  set traj := twoCandidateMaxSol f α β γ ℓ₀ r₀
  set J' := twoCandidateInterval f (c * α) (c * β) γ ℓ₀ r₀
  set traj' := twoCandidateMaxSol f (c * α) (c * β) γ ℓ₀ r₀
  let I₁ : Set ℝ := (fun t : ℝ ↦ c * t) ⁻¹' J
  let δ₁ : ℝ → ℝ × ℝ := fun t ↦ traj (c * t)
  have hI₁_open : IsOpen I₁ :=
    (twoCandidateInterval_isOpen f α β γ ℓ₀ r₀).preimage (continuous_const.mul continuous_id)
  have hI₁_ord : I₁.OrdConnected :=
    (twoCandidateInterval_ordConnected f α β γ ℓ₀ r₀).preimage_mono
      (fun _ _ h ↦ mul_le_mul_of_nonneg_left h hc.le)
  have h0I₁ : (0 : ℝ) ∈ I₁ := by
    change c * 0 ∈ J
    rw [mul_zero]
    exact zero_mem_twoCandidateInterval f α β γ ℓ₀ r₀
  have hδ₁_init : δ₁ 0 = (ℓ₀, r₀) := by
    dsimp only [δ₁]
    rw [mul_zero]
    exact twoCandidateMaxSol_zero f α β γ ℓ₀ r₀
  have hδ₁_sol : ∀ t ∈ I₁,
      (δ₁ t).1 < (δ₁ t).2 ∧ HasDerivAt δ₁ (abstentionField f (c * α) (c * β) γ (δ₁ t)) t := by
    intro t ht
    have hct : c * t ∈ J := ht
    refine ⟨twoCandidateMaxSol_lt f α β hγ hℓ₀ hct, ?_⟩
    have hd_mul : HasDerivAt (fun s : ℝ ↦ c * s) c t := by
      simpa using (hasDerivAt_id t).const_mul c
    have hd : HasDerivAt (fun τ ↦ traj (c * τ))
        (c • abstentionField f α β γ (traj (c * t))) t :=
      (twoCandidateMaxSol_hasDerivAt f α β hγ hℓ₀ hct).scomp t hd_mul
    refine hd.congr_deriv ?_
    ext <;> simp [δ₁, abstentionField_apply] <;> ring
  obtain ⟨hI₁_sub, heq₁⟩ := twoCandidateMaxSol_eqOn_open f (c * α) (c * β) hγ hℓ₀
    hI₁_open hI₁_ord h0I₁ hδ₁_init hδ₁_sol
  let I₂ : Set ℝ := (fun s : ℝ ↦ c⁻¹ * s) ⁻¹' J'
  let δ₂ : ℝ → ℝ × ℝ := fun s ↦ traj' (c⁻¹ * s)
  have hI₂_open : IsOpen I₂ :=
    (twoCandidateInterval_isOpen f (c * α) (c * β) γ ℓ₀ r₀).preimage
      (continuous_const.mul continuous_id)
  have hI₂_ord : I₂.OrdConnected :=
    (twoCandidateInterval_ordConnected f (c * α) (c * β) γ ℓ₀ r₀).preimage_mono
      (fun _ _ h ↦ mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hc.le))
  have h0I₂ : (0 : ℝ) ∈ I₂ := by
    change c⁻¹ * 0 ∈ J'
    rw [mul_zero]
    exact zero_mem_twoCandidateInterval f (c * α) (c * β) γ ℓ₀ r₀
  have hδ₂_init : δ₂ 0 = (ℓ₀, r₀) := by
    dsimp only [δ₂]
    rw [mul_zero]
    exact twoCandidateMaxSol_zero f (c * α) (c * β) γ ℓ₀ r₀
  have hδ₂_sol : ∀ s ∈ I₂,
      (δ₂ s).1 < (δ₂ s).2 ∧ HasDerivAt δ₂ (abstentionField f α β γ (δ₂ s)) s := by
    intro s hs
    have hcs : c⁻¹ * s ∈ J' := hs
    refine ⟨twoCandidateMaxSol_lt f (c * α) (c * β) hγ hℓ₀ hcs, ?_⟩
    have hd_mul : HasDerivAt (fun τ : ℝ ↦ c⁻¹ * τ) c⁻¹ s := by
      simpa using (hasDerivAt_id s).const_mul c⁻¹
    have hd : HasDerivAt (fun τ ↦ traj' (c⁻¹ * τ))
        (c⁻¹ • abstentionField f (c * α) (c * β) γ (traj' (c⁻¹ * s))) s :=
      (twoCandidateMaxSol_hasDerivAt f (c * α) (c * β) hγ hℓ₀ hcs).scomp s hd_mul
    refine hd.congr_deriv ?_
    ext <;> simp [δ₂, abstentionField_apply] <;> field_simp [hc.ne']
  obtain ⟨hI₂_sub, -⟩ := twoCandidateMaxSol_eqOn_open f α β hγ hℓ₀
    hI₂_open hI₂_ord h0I₂ hδ₂_init hδ₂_sol
  have hJ'_eq : J' = I₁ := by
    apply Subset.antisymm _ hI₁_sub
    intro t ht
    have hct : c * t ∈ I₂ := by
      change c⁻¹ * (c * t) ∈ J'
      rwa [inv_mul_cancel_left₀ hc.ne']
    exact hI₂_sub hct
  refine ⟨hJ'_eq, fun t ht ↦ ?_⟩
  exact (heq₁ (hJ'_eq ▸ ht)).symm

private lemma stoppedTrajectory2D_of_Ici (f : PositiveC1Density) (α β γ ℓ₀ r₀ t : ℝ)
    (hIci : Ici (0 : ℝ) ⊆ twoCandidateInterval f α β γ ℓ₀ r₀) :
    stoppedTrajectory2D f α β γ ℓ₀ r₀ t = twoCandidateMaxSol f α β γ ℓ₀ r₀ t := by
  classical
  rw [stoppedTrajectory2D_apply]
  split_ifs
  rfl

private lemma stoppedTrajectory2D_of_lt (f : PositiveC1Density) (α β γ ℓ₀ r₀ t : ℝ)
    (hnot : ¬ (Ici (0 : ℝ) ⊆ twoCandidateInterval f α β γ ℓ₀ r₀))
    (hlt : t < sSup (twoCandidateInterval f α β γ ℓ₀ r₀)) :
    stoppedTrajectory2D f α β γ ℓ₀ r₀ t = twoCandidateMaxSol f α β γ ℓ₀ r₀ t := by
  classical
  rw [stoppedTrajectory2D_apply]
  split_ifs
  rfl

private lemma stoppedTrajectory2D_of_ge (f : PositiveC1Density) (α β γ ℓ₀ r₀ t : ℝ)
    (hnot : ¬ (Ici (0 : ℝ) ⊆ twoCandidateInterval f α β γ ℓ₀ r₀))
    (hge : ¬ (t < sSup (twoCandidateInterval f α β γ ℓ₀ r₀))) :
    stoppedTrajectory2D f α β γ ℓ₀ r₀ t =
      Filter.limUnder (𝓝[<] (sSup (twoCandidateInterval f α β γ ℓ₀ r₀)))
        (twoCandidateMaxSol f α β γ ℓ₀ r₀) := by
  classical
  rw [stoppedTrajectory2D_apply]
  split_ifs
  rfl

/-- **Time-rescaling invariance of the frozen 2D trajectory**: for `c > 0`, `γ > 0`, and
`ℓ₀ < r₀`, `stoppedTrajectory2D f (c * α) (c * β) γ ℓ₀ r₀ t =
stoppedTrajectory2D f α β γ ℓ₀ r₀ (c * t)` for all `t ≥ 0`. -/
theorem stoppedTrajectory2D_rescale (f : PositiveC1Density) (α β : ℝ) {γ c : ℝ}
    (hγ : 0 < γ) (hc : 0 < c) {ℓ₀ r₀ : ℝ} (hℓ₀ : ℓ₀ < r₀) {t : ℝ} (ht : 0 ≤ t) :
    stoppedTrajectory2D f (c * α) (c * β) γ ℓ₀ r₀ t =
      stoppedTrajectory2D f α β γ ℓ₀ r₀ (c * t) := by
  set J := twoCandidateInterval f α β γ ℓ₀ r₀
  set traj := twoCandidateMaxSol f α β γ ℓ₀ r₀
  set J' := twoCandidateInterval f (c * α) (c * β) γ ℓ₀ r₀
  set traj' := twoCandidateMaxSol f (c * α) (c * β) γ ℓ₀ r₀
  have hres := twoCandidateMaxSol_rescale f α β hγ hc hℓ₀
  have hJ'_eq : J' = (fun τ : ℝ ↦ c * τ) ⁻¹' J := hres.1
  have heq : EqOn traj' (fun τ ↦ traj (c * τ)) J' := hres.2
  have hIci_iff : Ici (0 : ℝ) ⊆ J' ↔ Ici (0 : ℝ) ⊆ J := by
    rw [hJ'_eq]
    constructor
    · intro h s hs
      have hcs : c⁻¹ * s ∈ (fun τ : ℝ ↦ c * τ) ⁻¹' J := h (mul_nonneg (inv_nonneg.mpr hc.le) hs)
      change c * (c⁻¹ * s) ∈ J at hcs
      rwa [mul_inv_cancel_left₀ hc.ne'] at hcs
    · intro h τ hτ
      exact h (mul_nonneg hc.le hτ)
  by_cases hIci : Ici (0 : ℝ) ⊆ J
  · have hIci' : Ici (0 : ℝ) ⊆ J' := hIci_iff.mpr hIci
    rw [stoppedTrajectory2D_of_Ici f (c * α) (c * β) γ ℓ₀ r₀ t hIci',
      stoppedTrajectory2D_of_Ici f α β γ ℓ₀ r₀ (c * t) hIci]
    exact heq (hIci' ht)
  · have hIci' : ¬ (Ici (0 : ℝ) ⊆ J') := fun h ↦ hIci (hIci_iff.mp h)
    have hbdd : BddAbove J := by
      by_contra hunb
      apply hIci
      intro s hs
      obtain ⟨u, hu, hsu⟩ := not_bddAbove_iff.mp hunb s
      exact (twoCandidateInterval_ordConnected f α β γ ℓ₀ r₀).out
        (zero_mem_twoCandidateInterval f α β γ ℓ₀ r₀) hu ⟨hs, hsu.le⟩
    have hbdd' : BddAbove J' := by
      rw [hJ'_eq]
      obtain ⟨M, hM⟩ := hbdd
      refine ⟨c⁻¹ * M, fun τ hτ ↦ ?_⟩
      exact (le_inv_mul_iff₀ hc).mpr (hM hτ)
    have hsSup_eq : c * sSup J' = sSup J := by
      have hsmul : J' = c⁻¹ • J := by
        ext τ
        rw [hJ'_eq, mem_preimage, mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero hc.ne'),
          inv_inv, smul_eq_mul]
      rw [hsmul, Real.sSup_smul_of_nonneg (inv_nonneg.mpr hc.le), smul_eq_mul,
        mul_inv_cancel_left₀ hc.ne']
    have hlt_iff : t < sSup J' ↔ c * t < sSup J := by
      rw [← hsSup_eq]
      exact (mul_lt_mul_iff_right₀ hc).symm
    by_cases hlt : t < sSup J'
    · rw [stoppedTrajectory2D_of_lt f (c * α) (c * β) γ ℓ₀ r₀ t hIci' hlt,
        stoppedTrajectory2D_of_lt f α β γ ℓ₀ r₀ (c * t) hIci (hlt_iff.mp hlt)]
      have hct_mem : c * t ∈ J := (Ico_sSup_subset_twoCandidateInterval f α β γ ℓ₀ r₀ hbdd).2
        ⟨mul_nonneg hc.le ht, hlt_iff.mp hlt⟩
      have ht_mem : t ∈ J' := by
        rw [hJ'_eq]
        exact hct_mem
      exact heq ht_mem
    · have hnot_ct : ¬ (c * t < sSup J) := fun h ↦ hlt (hlt_iff.mpr h)
      rw [stoppedTrajectory2D_of_ge f (c * α) (c * β) γ ℓ₀ r₀ t hIci' hlt,
        stoppedTrajectory2D_of_ge f α β γ ℓ₀ r₀ (c * t) hIci hnot_ct]
      obtain ⟨pInf, hpInf, -⟩ := exists_tendsto_twoCandidateMaxSol_nhdsLT f α β hγ hℓ₀ hbdd
      have hmul_tend : Tendsto (fun τ : ℝ ↦ c * τ) (𝓝[<] (sSup J')) (𝓝[<] (sSup J)) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · have hc_tend : Tendsto (fun τ : ℝ ↦ c * τ) (𝓝[<] (sSup J')) (𝓝 (c * sSup J')) :=
            (continuous_const.mul continuous_id).continuousAt.continuousWithinAt.tendsto
          rwa [hsSup_eq] at hc_tend
        · filter_upwards [self_mem_nhdsWithin] with τ (hτ : τ < sSup J')
          change c * τ < sSup J
          rw [← hsSup_eq]
          exact mul_lt_mul_of_pos_left hτ hc
      have hp'_tend : Tendsto traj' (𝓝[<] (sSup J')) (𝓝 pInf) := by
        have hcomp := hpInf.comp hmul_tend
        have hT'_pos :=
          (Ico_sSup_subset_twoCandidateInterval f (c * α) (c * β) γ ℓ₀ r₀ hbdd').1
        refine hcomp.congr' ?_
        filter_upwards [Ioo_mem_nhdsLT hT'_pos] with τ hτ
        exact (heq ((Ico_sSup_subset_twoCandidateInterval f (c * α) (c * β) γ ℓ₀ r₀ hbdd').2
          ⟨hτ.1.le, hτ.2⟩)).symm
      exact hp'_tend.limUnder_eq.trans hpInf.limUnder_eq.symm

private lemma map_const_mul_atTop_eq {c : ℝ} (hc : 0 < c) :
    Filter.map (fun t : ℝ ↦ c * t) atTop = atTop := by
  apply le_antisymm
  · exact tendsto_id.const_mul_atTop hc
  · intro s hs
    rw [mem_map, mem_atTop_sets] at hs
    rw [mem_atTop_sets]
    obtain ⟨B, hB⟩ := hs
    refine ⟨c * B, fun t ht ↦ ?_⟩
    have hge : B ≤ c⁻¹ * t := by
      have := mul_le_mul_of_nonneg_left ht (inv_nonneg.mpr hc.le)
      rwa [inv_mul_cancel_left₀ hc.ne'] at this
    have hct := hB (c⁻¹ * t) hge
    change c * (c⁻¹ * t) ∈ s at hct
    rwa [mul_inv_cancel_left₀ hc.ne'] at hct

/-- **Time-rescaling invariance of `ℓ_∞`**: replacing `(α, β)` by `(c * α, c * β)` with `c > 0`
leaves `twoCandidateEllInfty` unchanged (`γ > 0`, `ℓ₀ < r₀`). -/
theorem twoCandidateEllInfty_rescale (f : PositiveC1Density) (α β : ℝ) {γ c : ℝ}
    (hγ : 0 < γ) (hc : 0 < c) {ℓ₀ r₀ : ℝ} (hℓ₀ : ℓ₀ < r₀) :
    twoCandidateEllInfty f (c * α) (c * β) γ ℓ₀ r₀ =
      twoCandidateEllInfty f α β γ ℓ₀ r₀ := by
  have hev : stoppedTrajectory2D f (c * α) (c * β) γ ℓ₀ r₀ =ᶠ[atTop]
      fun t ↦ stoppedTrajectory2D f α β γ ℓ₀ r₀ (c * t) :=
    eventually_atTop.mpr ⟨0, fun t ht ↦ stoppedTrajectory2D_rescale f α β hγ hc hℓ₀ ht⟩
  have hmap : Filter.map (stoppedTrajectory2D f (c * α) (c * β) γ ℓ₀ r₀) atTop =
      Filter.map (stoppedTrajectory2D f α β γ ℓ₀ r₀) atTop := by
    rw [Filter.map_congr hev]
    change Filter.map ((stoppedTrajectory2D f α β γ ℓ₀ r₀) ∘ (fun t : ℝ ↦ c * t)) atTop = _
    rw [← Filter.map_map, map_const_mul_atTop_eq hc]
  simp only [twoCandidateEllInfty_apply, Filter.limUnder, hmap]

/-- **Time-rescaling invariance of `r_∞`**: replacing `(α, β)` by `(c * α, c * β)` with `c > 0`
leaves `twoCandidateRInfty` unchanged (`γ > 0`, `ℓ₀ < r₀`). -/
theorem twoCandidateRInfty_rescale (f : PositiveC1Density) (α β : ℝ) {γ c : ℝ}
    (hγ : 0 < γ) (hc : 0 < c) {ℓ₀ r₀ : ℝ} (hℓ₀ : ℓ₀ < r₀) :
    twoCandidateRInfty f (c * α) (c * β) γ ℓ₀ r₀ =
      twoCandidateRInfty f α β γ ℓ₀ r₀ := by
  have hev : stoppedTrajectory2D f (c * α) (c * β) γ ℓ₀ r₀ =ᶠ[atTop]
      fun t ↦ stoppedTrajectory2D f α β γ ℓ₀ r₀ (c * t) :=
    eventually_atTop.mpr ⟨0, fun t ht ↦ stoppedTrajectory2D_rescale f α β hγ hc hℓ₀ ht⟩
  have hmap : Filter.map (stoppedTrajectory2D f (c * α) (c * β) γ ℓ₀ r₀) atTop =
      Filter.map (stoppedTrajectory2D f α β γ ℓ₀ r₀) atTop := by
    rw [Filter.map_congr hev]
    change Filter.map ((stoppedTrajectory2D f α β γ ℓ₀ r₀) ∘ (fun t : ℝ ↦ c * t)) atTop = _
    rw [← Filter.map_map, map_const_mul_atTop_eq hc]
  simp only [twoCandidateRInfty_apply, Filter.limUnder, hmap]

/-- **Time-rescaling invariance of `q_∞ = r_∞ - ℓ_∞`**: replacing `(α, β)` by `(c * α, c * β)`
with `c > 0` leaves `twoCandidateQInfty` unchanged (`γ > 0`, `ℓ₀ < r₀`). -/
theorem twoCandidateQInfty_rescale (f : PositiveC1Density) (α β : ℝ) {γ c : ℝ}
    (hγ : 0 < γ) (hc : 0 < c) {ℓ₀ r₀ : ℝ} (hℓ₀ : ℓ₀ < r₀) :
    twoCandidateQInfty f (c * α) (c * β) γ ℓ₀ r₀ =
      twoCandidateQInfty f α β γ ℓ₀ r₀ := by
  rw [twoCandidateQInfty_apply, twoCandidateQInfty_apply,
    twoCandidateRInfty_rescale f α β hγ hc hℓ₀,
    twoCandidateEllInfty_rescale f α β hγ hc hℓ₀]

/-- For `α > 0` and `γ > 0`, `q_∞` at `(ℓ₀, r₀) = (-3/2, 3/2)` depends on `(α, β)` only through the
ratio `β / α`. -/
theorem twoCandidateQInfty_eq_reduced (f : PositiveC1Density) {α : ℝ} (hα : 0 < α) (β : ℝ)
    {γ : ℝ} (hγ : 0 < γ) :
    twoCandidateQInfty f α β γ (-(3 / 2 : ℝ)) (3 / 2 : ℝ) =
      reducedTwoCandidateQInfty f (β / α) γ := by
  have h := twoCandidateQInfty_rescale f 1 (β / α) hγ hα (by norm_num : -(3 / 2 : ℝ) < 3 / 2)
  rw [mul_one, mul_div_cancel₀ _ hα.ne'] at h
  exact h

/-- **Equilibrium characterization for any global abstention trajectory**: if `(ℓ, r)` solves the
2D abstention ODE on `[0, ∞)` with `α > 0`, `β > 0`, `γ > 0` for any `LoyaltyKernel` `g`, and
`(ℓ(t), r(t)) → (ℓInf, rInf)` as `t → ∞`, then `(ℓInf, rInf)` solves the parameter-free
equilibrium system `∂S_L/∂ℓ(ℓInf, rInf) = 0` and `∂S_R/∂r(ℓInf, rInf) = 0`. -/
theorem abstentionEquilibrium_of_tendsto (f : PositiveC1Density) (g : LoyaltyKernel)
    {α β γ ℓInf rInf : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) {ℓ r : ℝ → ℝ}
    (hsol : ∀ t ≥ 0,
      HasDerivAt ℓ (α * partialVoteShareLeft f.pdf g.kernel γ (ℓ t) (r t)) t ∧
      HasDerivAt r (β * partialVoteShareRight f.pdf g.kernel γ (ℓ t) (r t)) t)
    (htendL : Tendsto ℓ atTop (𝓝 ℓInf)) (htendR : Tendsto r atTop (𝓝 rInf)) :
    partialVoteShareLeft f.pdf g.kernel γ ℓInf rInf = 0 ∧
      partialVoteShareRight f.pdf g.kernel γ ℓInf rInf = 0 := by
  have htendP : Tendsto (fun t ↦ (ℓ t, r t)) atTop (𝓝 (ℓInf, rInf)) := htendL.prodMk_nhds htendR
  let vL : ℝ × ℝ → ℝ := fun p ↦ α * partialVoteShareLeft f.pdf g.kernel γ p.1 p.2
  let vR : ℝ × ℝ → ℝ := fun p ↦ β * partialVoteShareRight f.pdf g.kernel γ p.1 p.2
  have hvL_cont : Continuous vL := continuous_const.mul (continuous_partialVoteShareLeft f g hγ)
  have hvR_cont : Continuous vR := continuous_const.mul (continuous_partialVoteShareRight f g hγ)
  have hL_eq : partialVoteShareLeft f.pdf g.kernel γ ℓInf rInf = 0 := by
    have hdiff_lim : Tendsto (fun n : ℕ ↦ ℓ ((n : ℝ) + 2) - ℓ ((n : ℝ) + 1)) atTop (𝓝 0) := by
      have h1 :=
        htendL.comp (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ))))
      have h2 :=
        htendL.comp (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
      simpa only [Function.comp_apply, sub_self] using h1.sub h2
    have hmvt : ∀ n : ℕ, ∃ c ∈ Ioo ((n : ℝ) + 1) ((n : ℝ) + 2),
        vL (ℓ c, r c) = ℓ ((n : ℝ) + 2) - ℓ ((n : ℝ) + 1) := by
      intro n
      have hlt : (n : ℝ) + 1 < (n : ℝ) + 2 := by linarith
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope ℓ (fun t ↦ vL (ℓ t, r t)) hlt
        (fun t ht ↦ (hsol t (by
          linarith [ht.1, Nat.cast_nonneg (α := ℝ) n])).1.continuousAt.continuousWithinAt)
        (fun t ht ↦ (hsol t (by linarith [ht.1, Nat.cast_nonneg (α := ℝ) n])).1)
      refine ⟨c, hc, ?_⟩
      rw [hslope, show ((n : ℝ) + 2) - ((n : ℝ) + 1) = 1 by ring, div_one]
    choose c hc_mem hc_eq using hmvt
    have hc_top : Tendsto c atTop atTop :=
      tendsto_atTop_mono (fun n ↦ (hc_mem n).1.le)
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
    have hvc_lim : Tendsto (fun n : ℕ ↦ vL (ℓ (c n), r (c n))) atTop (𝓝 (vL (ℓInf, rInf))) :=
      (hvL_cont.continuousAt.tendsto.comp htendP).comp hc_top
    have hvc_zero : Tendsto (fun n : ℕ ↦ vL (ℓ (c n), r (c n))) atTop (𝓝 0) :=
      hdiff_lim.congr fun n ↦ (hc_eq n).symm
    have hv0 : vL (ℓInf, rInf) = 0 := tendsto_nhds_unique hvc_lim hvc_zero
    exact (mul_eq_zero.mp hv0).resolve_left hα.ne'
  have hR_eq : partialVoteShareRight f.pdf g.kernel γ ℓInf rInf = 0 := by
    have hdiff_lim : Tendsto (fun n : ℕ ↦ r ((n : ℝ) + 2) - r ((n : ℝ) + 1)) atTop (𝓝 0) := by
      have h1 :=
        htendR.comp (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ))))
      have h2 :=
        htendR.comp (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
      simpa only [Function.comp_apply, sub_self] using h1.sub h2
    have hmvt : ∀ n : ℕ, ∃ c ∈ Ioo ((n : ℝ) + 1) ((n : ℝ) + 2),
        vR (ℓ c, r c) = r ((n : ℝ) + 2) - r ((n : ℝ) + 1) := by
      intro n
      have hlt : (n : ℝ) + 1 < (n : ℝ) + 2 := by linarith
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope r (fun t ↦ vR (ℓ t, r t)) hlt
        (fun t ht ↦ (hsol t (by
          linarith [ht.1, Nat.cast_nonneg (α := ℝ) n])).2.continuousAt.continuousWithinAt)
        (fun t ht ↦ (hsol t (by linarith [ht.1, Nat.cast_nonneg (α := ℝ) n])).2)
      refine ⟨c, hc, ?_⟩
      rw [hslope, show ((n : ℝ) + 2) - ((n : ℝ) + 1) = 1 by ring, div_one]
    choose c hc_mem hc_eq using hmvt
    have hc_top : Tendsto c atTop atTop :=
      tendsto_atTop_mono (fun n ↦ (hc_mem n).1.le)
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
    have hvc_lim : Tendsto (fun n : ℕ ↦ vR (ℓ (c n), r (c n))) atTop (𝓝 (vR (ℓInf, rInf))) :=
      (hvR_cont.continuousAt.tendsto.comp htendP).comp hc_top
    have hvc_zero : Tendsto (fun n : ℕ ↦ vR (ℓ (c n), r (c n))) atTop (𝓝 0) :=
      hdiff_lim.congr fun n ↦ (hc_eq n).symm
    have hv0 : vR (ℓInf, rInf) = 0 := tendsto_nhds_unique hvc_lim hvc_zero
    exact (mul_eq_zero.mp hv0).resolve_left hβ.ne'
  exact ⟨hL_eq, hR_eq⟩

/-- **Non-coalescence equilibrium theorem for `twoCandidateMaxSol`**: if `q_∞ > 0` (`α > 0`,
`β > 0`, `γ > 0`, `ℓ₀ < r₀`) and the frozen 2D trajectory converges as `t → ∞`, then the
maximal solution exists for all `t ≥ 0` (`[0, ∞) ⊆ twoCandidateInterval`) and its limit
`(ℓ_∞, r_∞)` solves `∂S_L/∂ℓ(ℓ_∞, r_∞) = 0` and `∂S_R/∂r(ℓ_∞, r_∞) = 0`. -/
theorem twoCandidate_equilibrium_of_qInfty_pos (f : PositiveC1Density) {α β γ ℓ₀ r₀ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hℓ₀ : ℓ₀ < r₀)
    {pInf : ℝ × ℝ} (htend : Tendsto (stoppedTrajectory2D f α β γ ℓ₀ r₀) atTop (𝓝 pInf))
    (hq : 0 < twoCandidateQInfty f α β γ ℓ₀ r₀) :
    Ici (0 : ℝ) ⊆ twoCandidateInterval f α β γ ℓ₀ r₀ ∧
      partialVoteShareLeft f.pdf expKernel γ
        (twoCandidateEllInfty f α β γ ℓ₀ r₀) (twoCandidateRInfty f α β γ ℓ₀ r₀) = 0 ∧
      partialVoteShareRight f.pdf expKernel γ
        (twoCandidateEllInfty f α β γ ℓ₀ r₀) (twoCandidateRInfty f α β γ ℓ₀ r₀) = 0 := by
  have hIci : Ici (0 : ℝ) ⊆ twoCandidateInterval f α β γ ℓ₀ r₀ := by
    by_contra hnot
    linarith [twoCandidateQInfty_eq_zero_of_not_Ici f α β hγ hℓ₀ hnot]
  have hlim_eq : Filter.limUnder Filter.atTop (stoppedTrajectory2D f α β γ ℓ₀ r₀) = pInf :=
    htend.limUnder_eq
  have hℓ_lim : twoCandidateEllInfty f α β γ ℓ₀ r₀ = pInf.1 := by
    rw [twoCandidateEllInfty_apply, hlim_eq]
  have hr_lim : twoCandidateRInfty f α β γ ℓ₀ r₀ = pInf.2 := by
    rw [twoCandidateRInfty_apply, hlim_eq]
  have hev : twoCandidateMaxSol f α β γ ℓ₀ r₀ =ᶠ[atTop] stoppedTrajectory2D f α β γ ℓ₀ r₀ := by
    refine eventually_atTop.mpr ⟨0, fun t ht ↦ ?_⟩
    rw [stoppedTrajectory2D_apply]
    split_ifs
    rfl
  have htend_traj : Tendsto (twoCandidateMaxSol f α β γ ℓ₀ r₀) atTop (𝓝 pInf) :=
    htend.congr' hev.symm
  have htendL : Tendsto (fun t ↦ (twoCandidateMaxSol f α β γ ℓ₀ r₀ t).1) atTop (𝓝 pInf.1) :=
    continuous_fst.continuousAt.tendsto.comp htend_traj
  have htendR : Tendsto (fun t ↦ (twoCandidateMaxSol f α β γ ℓ₀ r₀ t).2) atTop (𝓝 pInf.2) :=
    continuous_snd.continuousAt.tendsto.comp htend_traj
  have heq := abstentionEquilibrium_of_tendsto f expLoyaltyKernel hα hβ hγ
    (fun t ht ↦ ⟨by simpa only [expLoyaltyKernel_kernel] using
        twoCandidateMaxSol_hasDerivAt_left f α β hγ hℓ₀ (hIci ht),
      by simpa only [expLoyaltyKernel_kernel] using
        twoCandidateMaxSol_hasDerivAt_right f α β hγ hℓ₀ (hIci ht)⟩)
    htendL htendR
  simp only [expLoyaltyKernel_kernel] at heq
  rw [hℓ_lim, hr_lim]
  exact ⟨hIci, heq.1, heq.2⟩

end Papers.arxiv_2302_07993
