module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pham Duy Khanh, Boris S. Mordukhovich, Dat
   Ba Tran, "General Derivative-Free Optimization Methods under Global and Local Lipschitz
   Continuity of Gradients", arXiv:2311.16850, https://arxiv.org/abs/2311.16850v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2311_16850/README.md.
-/

public import Papers.arxiv_2311_16850.Approximations

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Section 5: General Derivative-Free Method with Backtracking Stepsize (DFB)

Formalization of Section 5 ("General Derivative-Free Methods for C^{1,1} Functions", lines
551–834) of *General Derivative-Free Optimization Methods under Global and Local Lipschitz
Continuity of Gradients* (`arXiv:2311.16850`) under standard Lean axioms, using
`EuclideanSpace ℝ (Fin n)` and Hilbert gradients `∇ f x`:

1. **DFB parameters and algorithm specification**: `DFBParams` bundling objective `f` in `IsC11 f`,
   local gradient approximation `G` satisfying `IsLocalGradApprox f G`, initial point `x₀`, initial
   sampling radius `δ₀ > 0`, initial Lipschitz proxy `C₀ > 0`, reduction factors `θ ∈ (0, 1)`,
   `μ > 2`, `η > 1`, line-search parameters `β ∈ (0, 1/2)`, `γ ∈ (0, 1)`, `τBar > 0`, initial
   stepsize bound `tMin₀ ∈ (0, τBar)`, and sequence `ν : ℕ → ℝ` with `ν k ≥ 0` and `ν k → 0`.
   Existence and minimality of `dfbStepIndex`, backtracking line search `dfbBacktrackSteps`, and
   constructive trajectory `dfbRun` (`DFBRun`).
2. **Uniform Armijo backtracking lemma**: `exists_pos_armijo_of_isC11_bounded` showing that on any
   nonempty bounded set `Ω` there exists `tBar > 0` such that
   `f (x - t • g) ≤ f x - β * t * ‖g‖ ^ 2` for all `x ∈ Ω`, `2 * ‖g - ∇ f x‖ ≤ ‖g‖`, and
   `t ∈ (0, tBar]`.
3. **Finite progress and global subsequential convergence**:
   - `DFBRun.exists_pos_tau`: if `∇ f (x K) ≠ 0`, then `∃ N ≥ K, 0 < τ N`.
   - `DFBRun.tendsto_atBot_or_cluster_stationary`: assuming `∇ f (x k) ≠ 0` for all `k`, either
     `f (x k) → -∞`, or every cluster point is stationary (`∇ f xBar = 0`), bounded trajectories
     have a nonempty compact connected set of cluster points, and any isolated cluster point is the
     full limit of `x k`.
4. **Bounded-trajectory stabilization and Łojasiewicz convergence rates**:
   - `DFBRun.eventually_C_and_tMin_eq`: for bounded iterates, `C_k` and `t_k^{\min}` stabilize in
     finitely many iterations.
   - `DFBRun.tendsto_of_kl_of_bounded` and `DFBRun.rates_of_kl_exponent_of_bounded`: global
     convergence `x k → xBar`, R-linear convergence for `q ∈ (0, 1/2]`, and polynomial rate
     `O(k ^ (-((1 - q) / (2 * q - 1))))` for `q ∈ (1/2, 1)`.
5. **Non-vacuous benchmark instantiation**: explicit `DFBParams` and `DFBRun` on the separating
   non-globally-Lipschitz `C^{1,1}` quartic objective `z ↦ (1 / 4) * ‖z‖ ^ 4` with
   `forwardFiniteDiff`.

## Main declarations

- `DFBParams`, `DFBState`, `DFBRun`, `dfbStepIndex`, `dfbBacktrackSteps`, `dfbNextState`, `dfbRun`.
- `exists_pos_armijo_of_isC11_bounded`: uniform Armijo stepsize lemma.
- `DFBRun.exists_pos_tau`: finite progress.
- `DFBRun.tendsto_atBot_or_cluster_stationary`: global convergence.
- `DFBRun.eventually_C_and_tMin_eq`, `DFBRun.tendsto_of_kl_of_bounded`,
  `DFBRun.rates_of_kl_exponent_of_bounded`: KL convergence and rates.
- `quarticNorm_dfbParams_forward`, `quarticNorm_dfbRun_forward`: non-vacuous benchmark witness.

## Source correspondence

Read against `main.tex` (lines 551–834):

- Algorithm `\hlabel{GDF C11}` (lines 555–578): `DFBParams`, `dfbStepIndex`, `dfbBacktrackSteps`,
  `dfbNextState`, `dfbRun`, `DFBRun`.
- Remark `\label{Remark C11}` (lines 580–604): `exists_dfbStepIndex`, `dfbStepIndex_spec`,
  `dfbStepIndex_minimal`.
- Lemma `\label{lemm t uniform}` (lines 607–639): `exists_pos_armijo_of_isC11_bounded`.
- Proposition `\label{prop finite}` (lines 642–683): `DFBRun.exists_pos_tau`.
- Theorem `\label{theo c11}` (lines 685–767): `DFBRun.tendsto_atBot_or_cluster_stationary`.
- Theorem `\label{KL GDF C11}` (lines 769–833): `DFBRun.eventually_C_and_tMin_eq`,
  `DFBRun.tendsto_of_kl_of_bounded`, `DFBRun.rates_of_kl_exponent_of_bounded`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set
open scoped Gradient InnerProductSpace RealInnerProductSpace Topology

namespace Papers.arxiv_2311_16850

/-! ### 1. Algorithm DFB parameters, index selection, and backtracking line search -/

section DFBAlgorithm

/-- Parameters and objective specification for Algorithm DFB. -/
structure DFBParams (n : ℕ) where
  /-- Objective function `f : ℝ^n → ℝ`. -/
  f : EuclideanSpace ℝ (Fin n) → ℝ
  /-- Proof that `f` is locally Lipschitz-gradient (`C^{1,1}`). -/
  hf : IsC11 f
  /-- Gradient approximation oracle `G : ℝ^n × (0, ∞) → ℝ^n`. -/
  G : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)
  /-- Proof that `G` is a local gradient approximation of `f`. -/
  hG : IsLocalGradApprox f G
  /-- Initial iterate `x₀`. -/
  x₀ : EuclideanSpace ℝ (Fin n)
  /-- Initial finite-difference / approximation scale `δ₀ > 0`. -/
  δ₀ : ℝ
  hδ₀ : 0 < δ₀
  /-- Initial curvature estimate `C₀ > 0`. -/
  C₀ : ℝ
  hC₀ : 0 < C₀
  /-- Scale shrinking factor `θ ∈ (0, 1)`. -/
  θ : ℝ
  hθ : θ ∈ Set.Ioo 0 1
  /-- Relative error factor `μ > 2`. -/
  μ : ℝ
  hμ : 2 < μ
  /-- Curvature growth factor `η > 1`. -/
  η : ℝ
  hη : 1 < η
  /-- Armijo sufficient-decrease factor `β ∈ (0, 1/2)`. -/
  β : ℝ
  hβ : β ∈ Set.Ioo 0 (1 / 2)
  /-- Backtracking shrinking factor `γ ∈ (0, 1)`. -/
  γ : ℝ
  hγ : γ ∈ Set.Ioo 0 1
  /-- Initial Armijo trial stepsize `τBar > 0`. -/
  τBar : ℝ
  hτBar : 0 < τBar
  /-- Initial minimum acceptable Armijo stepsize `tMin₀ ∈ (0, τBar)`. -/
  tMin₀ : ℝ
  htMin₀ : tMin₀ ∈ Set.Ioo 0 τBar
  /-- Perturbation / forcing sequence `ν k → 0` (`ν k ≥ 0`). -/
  ν : ℕ → ℝ
  hν_nn : ∀ k, 0 ≤ ν k
  hν_lim : Filter.Tendsto ν Filter.atTop (𝓝 0)

/-- Existence of a nonnegative integer `i` with `μ * C * θ^i * δ < ‖G x (min (θ^i * δ) νk)‖`
whenever `∇ f x ≠ 0`, `G` is a local gradient approximation of `∇ f`, `δ > 0`, `θ ∈ (0, 1)`,
and `νk > 0`. -/
theorem exists_dfbStepIndex {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {G : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    (hG : IsLocalGradApprox f G) {x : EuclideanSpace ℝ (Fin n)} (hgrad : ∇ f x ≠ 0)
    {δ C μ θ νk : ℝ} (hδ : 0 < δ) (hθ : θ ∈ Set.Ioo 0 1) (hν : 0 < νk) :
    ∃ i : ℕ, μ * C * θ ^ i * δ < ‖G x (min (θ ^ i * δ) νk)‖ := by
  by_contra hnone
  push Not at hnone
  obtain ⟨C_g, hC_g, hbound⟩ := hG {x} Bornology.isBounded_singleton (max δ νk)
    (lt_max_of_lt_left hδ)
  have hθ_pow_tendsto : Filter.Tendsto (fun i : ℕ ↦ θ ^ i) Filter.atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hθ.1.le hθ.2
  have hnorm_G_tendsto :
      Filter.Tendsto (fun i : ℕ ↦ ‖G x (min (θ ^ i * δ) νk)‖) Filter.atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ norm_nonneg _) hnone ?_
    simpa [mul_zero, zero_mul] using ((tendsto_const_nhds (x := μ * C)).mul hθ_pow_tendsto).mul
      (tendsto_const_nhds (x := δ))
  have hdiff_tendsto :
      Filter.Tendsto (fun i : ℕ ↦ ‖G x (min (θ ^ i * δ) νk) - ∇ f x‖) Filter.atTop (𝓝 0) := by
    refine squeeze_zero (g := fun i : ℕ ↦ C_g * (θ ^ i * δ)) (fun _ ↦ norm_nonneg _)
      (fun i ↦ ?_) ?_
    · have hmin_pos : 0 < min (θ ^ i * δ) νk := lt_min (mul_pos (pow_pos hθ.1 i) hδ) hν
      have hmin_le : min (θ ^ i * δ) νk ≤ max δ νk :=
        (min_le_right _ _).trans (le_max_right _ _)
      exact (hbound x rfl (min (θ ^ i * δ) νk) ⟨hmin_pos, hmin_le⟩).trans
        (mul_le_mul_of_nonneg_left (min_le_left _ _) hC_g.le)
    · simpa [mul_zero] using (tendsto_const_nhds (x := C_g)).mul (hθ_pow_tendsto.mul
        (tendsto_const_nhds (x := δ)))
  have hgrad_le : ∀ i : ℕ,
      ‖∇ f x‖ ≤ ‖G x (min (θ ^ i * δ) νk) - ∇ f x‖ + ‖G x (min (θ ^ i * δ) νk)‖ := fun i ↦ by
    calc ‖∇ f x‖ = ‖G x (min (θ ^ i * δ) νk) - (G x (min (θ ^ i * δ) νk) - ∇ f x)‖ := by simp
      _ ≤ ‖G x (min (θ ^ i * δ) νk)‖ + ‖G x (min (θ ^ i * δ) νk) - ∇ f x‖ := norm_sub_le _ _
      _ = ‖G x (min (θ ^ i * δ) νk) - ∇ f x‖ + ‖G x (min (θ ^ i * δ) νk)‖ := add_comm _ _
  have hlim_sum : Filter.Tendsto
      (fun i : ℕ ↦ ‖G x (min (θ ^ i * δ) νk) - ∇ f x‖ + ‖G x (min (θ ^ i * δ) νk)‖)
      Filter.atTop (𝓝 0) := by
    simpa only [add_zero] using hdiff_tendsto.add hnorm_G_tendsto
  have hnorm_zero : ‖∇ f x‖ ≤ 0 :=
    ge_of_tendsto hlim_sum (Eventually.of_forall hgrad_le)
  exact hgrad (norm_eq_zero.mp (le_antisymm hnorm_zero (norm_nonneg _)))

/-- Smallest nonnegative integer `i` with `μ * C * θ^i * δ < ‖G x (min (θ^i * δ) νk)‖`,
returning `0` if no such integer exists (impossible when `∇ f x ≠ 0` and `νk > 0`). -/
noncomputable def dfbStepIndex {n : ℕ}
    (G : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (δ C μ θ νk : ℝ) : ℕ :=
  let _ := Classical.propDecidable
  if h : ∃ i : ℕ, μ * C * θ ^ i * δ < ‖G x (min (θ ^ i * δ) νk)‖ then Nat.find h else 0

/-- Specification of `dfbStepIndex`. -/
lemma dfbStepIndex_spec {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {G : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    (hG : IsLocalGradApprox f G) {x : EuclideanSpace ℝ (Fin n)} (hgrad : ∇ f x ≠ 0)
    {δ C μ θ νk : ℝ} (hδ : 0 < δ) (hθ : θ ∈ Set.Ioo 0 1) (hν : 0 < νk) :
    μ * C * θ ^ (dfbStepIndex G x δ C μ θ νk) * δ <
      ‖G x (min (θ ^ (dfbStepIndex G x δ C μ θ νk) * δ) νk)‖ := by
  classical
  have hex : ∃ i : ℕ, μ * C * θ ^ i * δ < ‖G x (min (θ ^ i * δ) νk)‖ :=
    exists_dfbStepIndex hG hgrad hδ hθ hν
  rw [dfbStepIndex]
  split_ifs
  exact Nat.find_spec hex

/-- Minimality of `dfbStepIndex`. -/
lemma dfbStepIndex_minimal {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {G : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    (hG : IsLocalGradApprox f G) {x : EuclideanSpace ℝ (Fin n)} (hgrad : ∇ f x ≠ 0)
    {δ C μ θ νk : ℝ} (hδ : 0 < δ) (hθ : θ ∈ Set.Ioo 0 1) (hν : 0 < νk)
    {j : ℕ} (hj : j < dfbStepIndex G x δ C μ θ νk) :
    ‖G x (min (θ ^ j * δ) νk)‖ ≤ μ * C * θ ^ j * δ := by
  classical
  have hex : ∃ i : ℕ, μ * C * θ ^ i * δ < ‖G x (min (θ ^ i * δ) νk)‖ :=
    exists_dfbStepIndex hG hgrad hδ hθ hν
  rw [dfbStepIndex] at hj
  split_ifs at hj
  exact not_lt.mp (Nat.find_min hex hj)

/-- Finite termination of the Armijo backtracking loop in Step 2 of Algorithm DFB: since
`γ ∈ (0, 1)` and `tMin > 0`, `τBar * γ ^ j < tMin` for sufficiently large `j : ℕ`. -/
lemma exists_backtrack_exit (τBar γ tMin : ℝ) (hγ : γ ∈ Set.Ioo 0 1) (htMin : 0 < tMin) :
    ∃ j : ℕ, τBar * γ ^ j < tMin := by
  have hlim : Filter.Tendsto (fun j : ℕ ↦ τBar * γ ^ j) Filter.atTop (𝓝 0) := by
    simpa [mul_zero] using (tendsto_const_nhds (x := τBar)).mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one hγ.1.le hγ.2)
  obtain ⟨j, hj⟩ := eventually_atTop.mp (hlim (Iio_mem_nhds htMin))
  exact ⟨j, hj j le_rfl⟩

/-- Smallest nonnegative integer `j` such that either Armijo sufficient decrease holds at
`t = τBar * γ ^ j` or `τBar * γ ^ j < tMin`. -/
noncomputable def dfbBacktrackCount {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x g : EuclideanSpace ℝ (Fin n)) (β τBar γ tMin : ℝ) : ℕ :=
  let _ := Classical.propDecidable
  if h : ∃ j : ℕ, f (x - (τBar * γ ^ j) • g) ≤ f x - β * (τBar * γ ^ j) * ‖g‖ ^ 2 ∨
      τBar * γ ^ j < tMin
  then Nat.find h else 0

/-- Trial stepsize `t_k` produced by Step 2 of Algorithm DFB. -/
noncomputable def dfbBacktrackStepsize {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x g : EuclideanSpace ℝ (Fin n)) (β τBar γ tMin : ℝ) : ℝ :=
  τBar * γ ^ (dfbBacktrackCount f x g β τBar γ tMin)

lemma dfbBacktrackStepsize_le_tauBar {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x g : EuclideanSpace ℝ (Fin n)) (β τBar γ tMin : ℝ)
    (hτ : 0 < τBar) (hγ : γ ∈ Set.Ioo 0 1) :
    dfbBacktrackStepsize f x g β τBar γ tMin ≤ τBar := by
  rw [dfbBacktrackStepsize]
  exact mul_le_of_le_one_right hτ.le (pow_le_one₀ hγ.1.le hγ.2.le)

lemma dfbBacktrackStepsize_pos {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x g : EuclideanSpace ℝ (Fin n)) (β τBar γ tMin : ℝ)
    (hτ : 0 < τBar) (hγ : γ ∈ Set.Ioo 0 1) :
    0 < dfbBacktrackStepsize f x g β τBar γ tMin :=
  mul_pos hτ (pow_pos hγ.1 _)

lemma dfbBacktrackStepsize_spec {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x g : EuclideanSpace ℝ (Fin n)) {β τBar γ tMin : ℝ}
    (hγ : γ ∈ Set.Ioo 0 1) (htMin : 0 < tMin) :
    let t := dfbBacktrackStepsize f x g β τBar γ tMin
    (f (x - t • g) ≤ f x - β * t * ‖g‖ ^ 2 ∧ tMin ≤ t ∨ t < tMin) ∧
    ∀ j < dfbBacktrackCount f x g β τBar γ tMin,
      f x - β * (τBar * γ ^ j) * ‖g‖ ^ 2 < f (x - (τBar * γ ^ j) • g) ∧
      tMin ≤ τBar * γ ^ j := by
  classical
  have hex_raw := exists_backtrack_exit τBar γ tMin hγ htMin
  have hex : ∃ j : ℕ, f (x - (τBar * γ ^ j) • g) ≤ f x - β * (τBar * γ ^ j) * ‖g‖ ^ 2 ∨
      τBar * γ ^ j < tMin :=
    let ⟨j, hj⟩ := hex_raw; ⟨j, Or.inr hj⟩
  let P : ℕ → Prop := fun j ↦ f (x - (τBar * γ ^ j) • g) ≤ f x - β * (τBar * γ ^ j) * ‖g‖ ^ 2 ∨
    τBar * γ ^ j < tMin
  have hspec := @Nat.find_spec P (Classical.decPred P) hex
  have hcnt : dfbBacktrackCount f x g β τBar γ tMin =
      @Nat.find P (Classical.decPred P) hex := by
    rw [dfbBacktrackCount]
    split_ifs
    congr
  rw [← hcnt] at hspec
  refine ⟨?_, fun j hj ↦ ?_⟩
  · by_cases hlt : dfbBacktrackStepsize f x g β τBar γ tMin < tMin
    · exact Or.inr hlt
    · left
      rw [dfbBacktrackStepsize] at hlt ⊢
      rcases hspec with hdec | hbad
      · exact ⟨hdec, not_lt.mp hlt⟩
      · exact absurd hbad hlt
  · rw [hcnt] at hj
    have hnot := @Nat.find_min P (Classical.decPred P) hex j hj
    exact ⟨not_le.mp (fun h ↦ hnot (Or.inl h)), not_lt.mp (fun h ↦ hnot (Or.inr h))⟩

/-- Step state of Algorithm DFB at iteration `k`: `(x k, δ k, C k, tMin k)`. -/
structure DFBState (n : ℕ) where
  /-- Current iterate `x_k`. -/
  x : EuclideanSpace ℝ (Fin n)
  /-- Current finite-difference scale `δ_k`. -/
  δ : ℝ
  /-- Current curvature estimate `C_k`. -/
  C : ℝ
  /-- Current minimum acceptable Armijo stepsize `t_k^{\min}`. -/
  tMin : ℝ

/-- Constructive next state for Algorithm DFB from state `s` at iteration `k`. -/
noncomputable def dfbNextState {n : ℕ} (p : DFBParams n) (k : ℕ) (s : DFBState n) : DFBState n :=
  let i := dfbStepIndex p.G s.x s.δ s.C p.μ p.θ (p.ν k)
  let δNext := p.θ ^ i * s.δ
  let g := p.G s.x (min δNext (p.ν k))
  let t := dfbBacktrackStepsize p.f s.x g p.β p.τBar p.γ s.tMin
  let _ := Classical.propDecidable
  if s.tMin ≤ t then ⟨s.x - t • g, δNext, s.C, s.tMin⟩
  else ⟨s.x, δNext, p.η * s.C, p.γ * s.tMin⟩

/-- Constructive state sequence for Algorithm DFB. -/
noncomputable def dfbStateSeq {n : ℕ} (p : DFBParams n) : ℕ → DFBState n
  | 0 => ⟨p.x₀, p.δ₀, p.C₀, p.tMin₀⟩
  | k + 1 => dfbNextState p k (dfbStateSeq p k)

/-- Trajectory generated by Algorithm DFB. -/
structure DFBRun {n : ℕ} (p : DFBParams n) where
  /-- Sequence of iterates `x_k`. -/
  x : ℕ → EuclideanSpace ℝ (Fin n)
  /-- Sequence of gradient-approximation scales `δ_k`. -/
  δ : ℕ → ℝ
  /-- Sequence of adaptive curvature estimates `C_k`. -/
  Cseq : ℕ → ℝ
  /-- Sequence of minimum acceptable Armijo stepsizes `t_k^{\min}`. -/
  tMin : ℕ → ℝ
  /-- Sequence of backtracking trial stepsizes `t_k`. -/
  t : ℕ → ℝ
  /-- Sequence of accepted stepsizes `τ_k` (`t_k` if `t_k ≥ t_k^{\min}`, `0` otherwise). -/
  τ : ℕ → ℝ
  /-- Sequence of gradient approximations `g_k`. -/
  g : ℕ → EuclideanSpace ℝ (Fin n)
  /-- Sequence of Step-1 acceptance exponents `i_k`. -/
  idx : ℕ → ℕ
  /-- Sequence of Step-2 Armijo backtracking counts `j_k`. -/
  backtrackIdx : ℕ → ℕ
  hx₀ : x 0 = p.x₀
  hδ₀ : δ 0 = p.δ₀
  hC₀ : Cseq 0 = p.C₀
  htMin₀ : tMin 0 = p.tMin₀
  hδ_pos : ∀ k, 0 < δ k
  hC_pos : ∀ k, 0 < Cseq k
  htMin_pos : ∀ k, 0 < tMin k
  hδ_succ : ∀ k, δ (k + 1) = p.θ ^ (idx k) * δ k
  hg_eq : ∀ k, g k = p.G (x k) (min (δ (k + 1)) (p.ν k))
  hidx_spec : ∀ k, ∇ p.f (x k) ≠ 0 → 0 < p.ν k → p.μ * Cseq k * δ (k + 1) < ‖g k‖
  hidx_min : ∀ k, ∇ p.f (x k) ≠ 0 → 0 < p.ν k → ∀ j < idx k,
    ‖p.G (x k) (min (p.θ ^ j * δ k) (p.ν k))‖ ≤ p.μ * Cseq k * p.θ ^ j * δ k
  ht_eq : ∀ k, t k = p.τBar * p.γ ^ (backtrackIdx k)
  ht_spec : ∀ k,
    (p.f (x k - t k • g k) ≤ p.f (x k) - p.β * t k * ‖g k‖ ^ 2 ∧ tMin k ≤ t k ∨
      t k < tMin k) ∧
    ∀ j < backtrackIdx k,
      p.f (x k) - p.β * (p.τBar * p.γ ^ j) * ‖g k‖ ^ 2 <
        p.f (x k - (p.τBar * p.γ ^ j) • g k) ∧ tMin k ≤ p.τBar * p.γ ^ j
  hupdate : ∀ k,
    (tMin k ≤ t k → τ k = t k ∧ Cseq (k + 1) = Cseq k ∧ tMin (k + 1) = tMin k) ∧
    (t k < tMin k → τ k = 0 ∧ Cseq (k + 1) = p.η * Cseq k ∧ tMin (k + 1) = p.γ * tMin k)
  hx_succ : ∀ k, x (k + 1) = x k - τ k • g k

lemma dfbStateSeq_pos {n : ℕ} (p : DFBParams n) (k : ℕ) :
    0 < (dfbStateSeq p k).δ ∧ 0 < (dfbStateSeq p k).C ∧ 0 < (dfbStateSeq p k).tMin := by
  induction k with
  | zero => exact ⟨p.hδ₀, p.hC₀, p.htMin₀.1⟩
  | succ k ih =>
    dsimp [dfbStateSeq, dfbNextState]
    split_ifs
    · exact ⟨mul_pos (pow_pos p.hθ.1 _) ih.1, ih.2.1, ih.2.2⟩
    · exact ⟨mul_pos (pow_pos p.hθ.1 _) ih.1, mul_pos (by linarith [p.hη]) ih.2.1,
        mul_pos p.hγ.1 ih.2.2⟩

/-- Construct the canonical `DFBRun p` directly from `p : DFBParams n`. -/
noncomputable def dfbRun {n : ℕ} (p : DFBParams n) : DFBRun p where
  x k := (dfbStateSeq p k).x
  δ k := (dfbStateSeq p k).δ
  Cseq k := (dfbStateSeq p k).C
  tMin k := (dfbStateSeq p k).tMin
  idx k := dfbStepIndex p.G (dfbStateSeq p k).x (dfbStateSeq p k).δ (dfbStateSeq p k).C
    p.μ p.θ (p.ν k)
  g k :=
    let s := dfbStateSeq p k
    p.G s.x (min (p.θ ^ (dfbStepIndex p.G s.x s.δ s.C p.μ p.θ (p.ν k)) * s.δ) (p.ν k))
  backtrackIdx k :=
    let s := dfbStateSeq p k
    let δNext := p.θ ^ (dfbStepIndex p.G s.x s.δ s.C p.μ p.θ (p.ν k)) * s.δ
    let gk := p.G s.x (min δNext (p.ν k))
    dfbBacktrackCount p.f s.x gk p.β p.τBar p.γ s.tMin
  t k :=
    let s := dfbStateSeq p k
    let δNext := p.θ ^ (dfbStepIndex p.G s.x s.δ s.C p.μ p.θ (p.ν k)) * s.δ
    let gk := p.G s.x (min δNext (p.ν k))
    dfbBacktrackStepsize p.f s.x gk p.β p.τBar p.γ s.tMin
  τ k :=
    let s := dfbStateSeq p k
    let δNext := p.θ ^ (dfbStepIndex p.G s.x s.δ s.C p.μ p.θ (p.ν k)) * s.δ
    let gk := p.G s.x (min δNext (p.ν k))
    let tk := dfbBacktrackStepsize p.f s.x gk p.β p.τBar p.γ s.tMin
    let _ := Classical.propDecidable
    if s.tMin ≤ tk then tk else 0
  hx₀ := rfl
  hδ₀ := rfl
  hC₀ := rfl
  htMin₀ := rfl
  hδ_pos k := (dfbStateSeq_pos p k).1
  hC_pos k := (dfbStateSeq_pos p k).2.1
  htMin_pos k := (dfbStateSeq_pos p k).2.2
  hδ_succ k := by dsimp [dfbStateSeq, dfbNextState]; split_ifs <;> rfl
  hg_eq k := by dsimp [dfbStateSeq, dfbNextState]; split_ifs <;> rfl
  hidx_spec k hgrad hν := by
    have hpos := dfbStateSeq_pos p k
    have hsp := dfbStepIndex_spec (C := (dfbStateSeq p k).C) (μ := p.μ) p.hG hgrad hpos.1
      p.hθ hν
    have hδ_eq : (dfbStateSeq p (k + 1)).δ =
        p.θ ^ dfbStepIndex p.G (dfbStateSeq p k).x (dfbStateSeq p k).δ (dfbStateSeq p k).C
            p.μ p.θ (p.ν k) * (dfbStateSeq p k).δ := by
      dsimp [dfbStateSeq, dfbNextState]; split_ifs <;> rfl
    dsimp only
    rw [hδ_eq]
    calc p.μ * (dfbStateSeq p k).C *
          (p.θ ^ dfbStepIndex p.G (dfbStateSeq p k).x (dfbStateSeq p k).δ
              (dfbStateSeq p k).C p.μ p.θ (p.ν k) * (dfbStateSeq p k).δ)
        = p.μ * (dfbStateSeq p k).C *
          p.θ ^ dfbStepIndex p.G (dfbStateSeq p k).x (dfbStateSeq p k).δ
              (dfbStateSeq p k).C p.μ p.θ (p.ν k) * (dfbStateSeq p k).δ := by ring
      _ < _ := hsp
  hidx_min k hgrad hν j hj := by
    have hpos := dfbStateSeq_pos p k
    exact dfbStepIndex_minimal (C := (dfbStateSeq p k).C) (μ := p.μ) p.hG hgrad hpos.1
      p.hθ hν hj
  ht_eq _ := rfl
  ht_spec k :=
    dfbBacktrackStepsize_spec p.f _ _ p.hγ (dfbStateSeq_pos p k).2.2
  hupdate k := by
    dsimp [dfbStateSeq, dfbNextState]
    split_ifs with h
    · exact ⟨fun _ ↦ ⟨rfl, rfl, rfl⟩, fun hlt ↦ absurd h hlt.not_ge⟩
    · exact ⟨fun hle ↦ absurd hle h, fun _ ↦ ⟨rfl, rfl, rfl⟩⟩
  hx_succ k := by
    dsimp [dfbStateSeq, dfbNextState]
    split_ifs <;> simp [zero_smul]

end DFBAlgorithm

/-! ### 2. Uniform Armijo backtracking lemma and finite progress -/

section DFBLemmas

/-- **Uniform Armijo backtracking lemma**: if `IsC11 f`, `β ∈ (0, 1/2)`,
and `Ω` is a nonempty bounded subset of `EuclideanSpace ℝ (Fin n)`, then there exists `tBar > 0`
such that `f (x - t • g) ≤ f x - β * t * ‖g‖ ^ 2` for all `x ∈ Ω`, all `g` with
`2 * ‖g - ∇ f x‖ ≤ ‖g‖`, and all `t ∈ (0, tBar]`. -/
theorem exists_pos_armijo_of_isC11_bounded {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsC11 f) {β : ℝ} (hβ : β ∈ Set.Ioo 0 (1 / 2))
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : Bornology.IsBounded Ω) :
    ∃ tBar > 0, ∀ x ∈ Ω, ∀ g : EuclideanSpace ℝ (Fin n),
      2 * ‖g - ∇ f x‖ ≤ ‖g‖ → ∀ t ∈ Set.Ioc 0 tBar,
        f (x - t • g) ≤ f x - β * t * ‖g‖ ^ 2 := by
  obtain ⟨r0, hr0⟩ := hΩ.subset_closedBall 0
  let r : ℝ := max r0 1
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hsub_ball : Ω ⊆ Metric.closedBall 0 r :=
    hr0.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
  have hcompact_r : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r) :=
    isCompact_closedBall 0 r
  have hcont_norm : Continuous (fun x ↦ ‖∇ f x‖) := hf.continuous_gradient.norm
  obtain ⟨xMax, _, hxMax⟩ := hcompact_r.exists_isMaxOn
    ⟨0, Metric.mem_closedBall_self hr_pos.le⟩ hcont_norm.continuousOn
  let r' : ℝ := max ‖∇ f xMax‖ 1
  have hr'_pos : 0 < r' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let R : ℝ := r + 2 * r'
  obtain ⟨L, hL, hLip⟩ := hf.2 (Metric.closedBall 0 R) (isCompact_closedBall 0 R)
  let tBar : ℝ := (1 / 2 : ℝ) * min 1 ((1 - 2 * β) / L)
  have htBar_pos : 0 < tBar := by
    have h1 : 0 < (1 - 2 * β) / L := div_pos (by linarith [hβ.2]) hL
    have h2 : 0 < min 1 ((1 - 2 * β) / L) := lt_min zero_lt_one h1
    positivity
  refine ⟨tBar, htBar_pos, fun x hx g hg t ht ↦ ?_⟩
  have htBar_lt1 : tBar < 1 := by
    have hle1 : min 1 ((1 - 2 * β) / L) ≤ 1 := min_le_left _ _
    dsimp [tBar]; linarith
  have htBar_ltL : tBar < (1 - 2 * β) / L := by
    have hleL : min 1 ((1 - 2 * β) / L) ≤ (1 - 2 * β) / L := min_le_right _ _
    have hposL : 0 < (1 - 2 * β) / L := div_pos (by linarith [hβ.2]) hL
    have hpos_m : 0 < min 1 ((1 - 2 * β) / L) := lt_min zero_lt_one hposL
    dsimp [tBar]; linarith
  have hinner : (1 / 2 : ℝ) * ‖g‖ ^ 2 ≤ ⟪∇ f x, g⟫_ℝ := by
    have hsplit : ⟪∇ f x, g⟫_ℝ = ⟪∇ f x - g, g⟫_ℝ + ‖g‖ ^ 2 := by
      rw [inner_sub_left, real_inner_self_eq_norm_sq]; ring
    have hcs : -(‖g - ∇ f x‖ * ‖g‖) ≤ ⟪∇ f x - g, g⟫_ℝ := by
      have h := abs_real_inner_le_norm (∇ f x - g) g
      rw [norm_sub_rev] at h
      linarith [(abs_le.mp h).1]
    have hmul : ‖g - ∇ f x‖ * ‖g‖ ≤ (1 / 2 : ℝ) * ‖g‖ ^ 2 := by
      have h1 : ‖g - ∇ f x‖ ≤ (1 / 2 : ℝ) * ‖g‖ := by linarith
      calc ‖g - ∇ f x‖ * ‖g‖ ≤ ((1 / 2 : ℝ) * ‖g‖) * ‖g‖ :=
            mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
        _ = (1 / 2 : ℝ) * ‖g‖ ^ 2 := by ring
    linarith
  have hnorm_g_le : (1 / 2 : ℝ) * ‖g‖ ≤ ‖∇ f x‖ := by
    have htri : ‖g‖ ≤ ‖∇ f x‖ + ‖g - ∇ f x‖ := by
      simpa [add_sub_cancel] using norm_add_le (∇ f x) (g - ∇ f x)
    linarith [hg, htri]
  have hx_cb : x ∈ Metric.closedBall 0 r := hsub_ball hx
  have hnorm_grad_le : ‖∇ f x‖ ≤ r' :=
    (hxMax hx_cb).trans (le_max_left _ _)
  have htg_lt : t * ‖g‖ < 2 * r' := by
    have htg1 : t * ‖g‖ ≤ tBar * (2 * ‖∇ f x‖) := by
      have h1 : ‖g‖ ≤ 2 * ‖∇ f x‖ := by linarith
      exact mul_le_mul ht.2 h1 (norm_nonneg _) htBar_pos.le
    have htg2 : tBar * (2 * ‖∇ f x‖) ≤ tBar * (2 * r') :=
      mul_le_mul_of_nonneg_left (by linarith) htBar_pos.le
    have htg3 : tBar * (2 * r') < 1 * (2 * r') :=
      mul_lt_mul_of_pos_right htBar_lt1 (by positivity)
    linarith
  have hx_cbR : x ∈ Metric.closedBall 0 R :=
    Metric.closedBall_subset_closedBall (by linarith : r ≤ R) hx_cb
  have hxtg_cbR : x - t • g ∈ Metric.closedBall 0 R := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hx_norm : ‖x‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hx_cb
    calc ‖x - t • g‖ ≤ ‖x‖ + ‖t • g‖ := norm_sub_le _ _
      _ = ‖x‖ + t * ‖g‖ := by rw [norm_smul, Real.norm_of_nonneg ht.1.le]
      _ ≤ r + 2 * r' := by linarith
  have hseg : segment ℝ x (x - t • g) ⊆ Metric.closedBall 0 R :=
    (convex_closedBall 0 R).segment_subset hx_cbR hxtg_cbR
  have hquad := sub_le_inner_gradient_add_half_mul_norm_sq (x := x) (y := x - t • g) hL
    (fun z _ ↦ (hf.1.differentiable one_ne_zero) z)
    (fun u hu v hv ↦ hLip u (hseg hu) v (hseg hv))
  have hdiff_x : (x - t • g) - x = (-t) • g := by rw [neg_smul]; abel
  rw [hdiff_x, inner_smul_right, norm_smul, norm_neg, Real.norm_of_nonneg ht.1.le] at hquad
  have hLt_le : L * t ≤ 1 - 2 * β := by
    have h1 : L * t ≤ L * tBar := mul_le_mul_of_nonneg_left ht.2 hL.le
    have h2 : L * tBar < L * ((1 - 2 * β) / L) := mul_lt_mul_of_pos_left htBar_ltL hL
    have h3 : L * ((1 - 2 * β) / L) = 1 - 2 * β := mul_div_cancel₀ _ hL.ne'
    linarith
  have hrem : -(t * ‖g‖ ^ 2 / 2) + L / 2 * (t * ‖g‖) ^ 2 ≤ -(β * t * ‖g‖ ^ 2) := by
    have heq1 : -(t * ‖g‖ ^ 2 / 2) + L / 2 * (t * ‖g‖) ^ 2 + β * t * ‖g‖ ^ 2 =
        t * ‖g‖ ^ 2 * (2 * β - 1 + L * t) / 2 := by ring
    have hnonpos : t * ‖g‖ ^ 2 * (2 * β - 1 + L * t) / 2 ≤ 0 := by
      have hfac1 : 0 ≤ t * ‖g‖ ^ 2 := mul_nonneg ht.1.le (sq_nonneg _)
      have hfac2 : 2 * β - 1 + L * t ≤ 0 := by linarith
      nlinarith
    linarith
  have h1 : (-t) * ⟪∇ f x, g⟫_ℝ ≤ -(t * ‖g‖ ^ 2 / 2) := by nlinarith [ht.1]
  linarith

/-- **Finite progress of Algorithm DFB**: if `∇ f (x K) ≠ 0` and
`0 < ν k` for all `k ≥ K`, then there exists `N ≥ K` with `0 < τ N`. -/
theorem DFBRun.exists_pos_tau {n : ℕ} {p : DFBParams n} (run : DFBRun p)
    {K : ℕ} (hgradK : ∇ p.f (run.x K) ≠ 0) (hν_pos : ∀ k ≥ K, 0 < p.ν k) :
    ∃ N ≥ K, 0 < run.τ N := by
  by_contra hnone
  push Not at hnone
  have hτ_zero : ∀ k ≥ K, run.τ k = 0 := fun k hk ↦ by
    have hle := hnone k hk
    have hge : 0 ≤ run.τ k := by
      by_cases ht : run.tMin k ≤ run.t k
      · rw [(run.hupdate k).1 ht |>.1]; exact (run.htMin_pos k).le.trans ht
      · push Not at ht; rw [(run.hupdate k).2 ht |>.1]
    exact le_antisymm hle hge
  have hx_eq : ∀ k ≥ K, run.x k = run.x K := fun k hk ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    induction m with
    | zero => simp
    | succ m ih =>
      rw [← Nat.add_assoc, run.hx_succ (K + m), hτ_zero (K + m) (Nat.le_add_right K m),
        zero_smul, sub_zero, ih (Nat.le_add_right K m)]
  have htMin_step : ∀ k ≥ K, run.tMin (k + 1) = p.γ * run.tMin k := fun k hk ↦ by
    have hτ0 := hτ_zero k hk
    by_cases ht : run.tMin k ≤ run.t k
    · have hteq := (run.hupdate k).1 ht |>.1
      have hpos : 0 < run.t k := (run.htMin_pos k).trans_le ht
      linarith
    · push Not at ht
      exact (run.hupdate k).2 ht |>.2.2
  have htMin_geom : ∀ m : ℕ, run.tMin (K + m) = run.tMin K * p.γ ^ m := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [← Nat.add_assoc, htMin_step (K + m) (Nat.le_add_right K m), ih, pow_succ]
      ring
  have htMin_lim : Filter.Tendsto (fun m : ℕ ↦ run.tMin (K + m)) Filter.atTop (𝓝 0) := by
    have hpow : Filter.Tendsto (fun m : ℕ ↦ p.γ ^ m) Filter.atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one p.hγ.1.le p.hγ.2
    simpa [htMin_geom, mul_zero] using (tendsto_const_nhds (x := run.tMin K)).mul hpow
  obtain ⟨C, hC, hbound⟩ := p.hG {run.x K} Bornology.isBounded_singleton 1 zero_lt_one
  obtain ⟨tBar, htBar, harmijo⟩ := exists_pos_armijo_of_isC11_bounded p.hf p.hβ
    (Ω := {run.x K}) Bornology.isBounded_singleton
  have hnorm_pos : 0 < ‖∇ p.f (run.x K)‖ := norm_pos_iff.mpr hgradK
  let boundν : ℝ := min 1 (‖∇ p.f (run.x K)‖ / (3 * C))
  have hboundν_pos : 0 < boundν := lt_min zero_lt_one (by positivity)
  have hν_tail : Filter.Tendsto (fun m : ℕ ↦ p.ν (K + m)) Filter.atTop (𝓝 0) := by
    have h1 := (tendsto_add_atTop_iff_nat K).mpr p.hν_lim
    simpa only [Nat.add_comm] using h1
  obtain ⟨m₁, hm₁⟩ := eventually_atTop.mp (hν_tail (Iio_mem_nhds hboundν_pos))
  obtain ⟨m₂, hm₂⟩ := eventually_atTop.mp (htMin_lim (Iio_mem_nhds (mul_pos p.hγ.1 htBar)))
  let N : ℕ := K + max m₁ m₂
  have hN_ge : K ≤ N := Nat.le_add_right K _
  have hxN : run.x N = run.x K := hx_eq N hN_ge
  have hνN_pos : 0 < p.ν N := hν_pos N hN_ge
  have hνN_lt : p.ν N < boundν := hm₁ (max m₁ m₂) (le_max_left _ _)
  have htMinN_lt : run.tMin N < p.γ * tBar := hm₂ (max m₁ m₂) (le_max_right _ _)
  have herr : ‖run.g N - ∇ p.f (run.x N)‖ ≤ (1 / 3 : ℝ) * ‖∇ p.f (run.x N)‖ := by
    have hmin_pos : 0 < min (run.δ (N + 1)) (p.ν N) := lt_min (run.hδ_pos (N + 1)) hνN_pos
    have hmin_le : min (run.δ (N + 1)) (p.ν N) ≤ 1 :=
      (min_le_right _ _).trans (hνN_lt.le.trans (min_le_left _ _))
    have h1 := hbound (run.x N) (by rw [hxN]; rfl) (min (run.δ (N + 1)) (p.ν N))
      ⟨hmin_pos, hmin_le⟩
    have h2 : C * min (run.δ (N + 1)) (p.ν N) ≤ C * p.ν N :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) hC.le
    have h3 : C * p.ν N ≤ C * (‖∇ p.f (run.x K)‖ / (3 * C)) :=
      mul_le_mul_of_nonneg_left (hνN_lt.le.trans (min_le_right _ _)) hC.le
    have h4 : C * (‖∇ p.f (run.x K)‖ / (3 * C)) = (1 / 3 : ℝ) * ‖∇ p.f (run.x K)‖ := by
      field_simp [hC.ne']
    rw [run.hg_eq N]
    calc ‖p.G (run.x N) (min (run.δ (N + 1)) (p.ν N)) - ∇ p.f (run.x N)‖
        ≤ C * min (run.δ (N + 1)) (p.ν N) := h1
      _ ≤ C * p.ν N := h2
      _ ≤ (1 / 3 : ℝ) * ‖∇ p.f (run.x K)‖ := h3.trans_eq h4
      _ = (1 / 3 : ℝ) * ‖∇ p.f (run.x N)‖ := by rw [hxN]
  have h2err : 2 * ‖run.g N - ∇ p.f (run.x N)‖ ≤ ‖run.g N‖ := by
    have htri : ‖∇ p.f (run.x N)‖ ≤ ‖run.g N‖ + ‖run.g N - ∇ p.f (run.x N)‖ := by
      simpa [sub_sub_cancel] using norm_sub_le (run.g N) (run.g N - ∇ p.f (run.x N))
    linarith [herr, htri]
  have harmN : ∀ t ∈ Set.Ioc 0 tBar,
      p.f (run.x N - t • run.g N) ≤ p.f (run.x N) - p.β * t * ‖run.g N‖ ^ 2 :=
    harmijo (run.x N) (by rw [hxN]; rfl) (run.g N) h2err
  have hnot_lt_min : ¬ (run.t N < run.tMin N) := by
    intro hlt
    have hbt_spec := (run.ht_spec N).2
    by_cases hbt0 : run.backtrackIdx N = 0
    · rw [run.ht_eq N, hbt0, pow_zero, mul_one] at hlt
      exact absurd hlt (not_lt.mpr (p.htMin₀.2.le.trans' (by
        have hdec : ∀ k : ℕ, run.tMin k ≤ run.tMin 0 := fun k ↦ by
          induction k with
          | zero => rfl
          | succ k ih =>
            by_cases htk : run.tMin k ≤ run.t k
            · rw [(run.hupdate k).1 htk |>.2.2]; exact ih
            · push Not at htk; rw [(run.hupdate k).2 htk |>.2.2]
              exact (mul_le_of_le_one_left (run.htMin_pos k).le p.hγ.2.le).trans ih
        exact (hdec N).trans_eq run.htMin₀)))
    · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hbt0
      have hj_lt : j < run.backtrackIdx N := by omega
      have hfail := (hbt_spec j hj_lt).1
      have hprev_eq : p.τBar * p.γ ^ j = run.t N / p.γ := by
        rw [run.ht_eq N, hj, pow_succ]
        field_simp [p.hγ.1.ne']
      have ht_pos : 0 < run.t N := by rw [run.ht_eq N]; exact mul_pos p.hτBar (pow_pos p.hγ.1 _)
      have ht_le_tBar : run.t N ≤ tBar := by
        have htMin_lt_tBar : run.tMin N < tBar := by
          have : p.γ * tBar < tBar := mul_lt_of_lt_one_left htBar p.hγ.2
          linarith
        linarith
      have hprev_le_tBar : p.τBar * p.γ ^ j ≤ tBar := by
        rw [hprev_eq, div_le_iff₀ p.hγ.1]
        linarith
      have hprev_pos : 0 < p.τBar * p.γ ^ j := mul_pos p.hτBar (pow_pos p.hγ.1 _)
      have hgood := harmN (p.τBar * p.γ ^ j) ⟨hprev_pos, hprev_le_tBar⟩
      linarith
  have hge_min : run.tMin N ≤ run.t N := not_lt.mp hnot_lt_min
  have hτN_pos : 0 < run.τ N := by
    rw [(run.hupdate N).1 hge_min |>.1]
    exact (run.htMin_pos N).trans_le hge_min
  linarith [hτ_zero N hN_ge]

end DFBLemmas

/-! ### 3. Global subsequential convergence of DFB -/

section DFBGlobalConvergence

/-- **DFB Global Subsequential Convergence Theorem**:
assuming `∇ f (x k) ≠ 0` and `0 < ν k` for all `k`, either `f (x k) → -∞`, or:
(i) every cluster point of `x` is stationary (`∇ f xBar = 0`),
(ii) if `x` is bounded, its set of cluster points is nonempty, compact, and connected,
(iii) if `xBar` is an isolated cluster point of `x`, then `x k → xBar`. -/
theorem DFBRun.tendsto_atBot_or_cluster_stationary {n : ℕ} {p : DFBParams n} (run : DFBRun p)
    (hgrad : ∀ k, ∇ p.f (run.x k) ≠ 0) (hν_pos : ∀ k, 0 < p.ν k) :
    Filter.Tendsto (fun k ↦ p.f (run.x k)) Filter.atTop Filter.atBot ∨
      ((∀ xBar, MapClusterPt xBar Filter.atTop run.x → ∇ p.f xBar = 0) ∧
       (Bornology.IsBounded (Set.range run.x) →
         let S := Optimization.clusterSet run.x
         S.Nonempty ∧ IsCompact S ∧ IsConnected S) ∧
       (∀ xBar, xBar ∈ Optimization.clusterSet run.x →
         (∃ U ∈ 𝓝 xBar, U ∩ Optimization.clusterSet run.x ⊆ {xBar}) →
         Filter.Tendsto run.x Filter.atTop (𝓝 xBar))) := by
  by_cases hbot : Filter.Tendsto (fun k ↦ p.f (run.x k)) Filter.atTop Filter.atBot
  · exact Or.inl hbot
  · right
    have hstep_dec : ∀ k : ℕ,
        p.β * run.τ k * ‖run.g k‖ ^ 2 ≤ p.f (run.x k) - p.f (run.x (k + 1)) := fun k ↦ by
      by_cases ht : run.tMin k ≤ run.t k
      · have hu := (run.hupdate k).1 ht
        have hspec := (run.ht_spec k).1
        rcases hspec with ⟨hdec, _⟩ | hlt
        · rw [run.hx_succ k, hu.1]; linarith
        · exact absurd ht hlt.not_ge
      · push Not at ht
        have hu := (run.hupdate k).2 ht
        rw [run.hx_succ k, hu.1, zero_smul, sub_zero, sub_self, mul_zero, zero_mul]
    have hτ_nn : ∀ k : ℕ, 0 ≤ run.τ k := fun k ↦ by
      by_cases ht : run.tMin k ≤ run.t k
      · rw [(run.hupdate k).1 ht |>.1]; exact (run.htMin_pos k).le.trans ht
      · push Not at ht; rw [(run.hupdate k).2 ht |>.1]
    have hτ_le_τBar : ∀ k : ℕ, run.τ k ≤ p.τBar := fun k ↦ by
      by_cases ht : run.tMin k ≤ run.t k
      · rw [(run.hupdate k).1 ht |>.1, run.ht_eq k]
        exact mul_le_of_le_one_right p.hτBar.le (pow_le_one₀ p.hγ.1.le p.hγ.2.le)
      · push Not at ht; rw [(run.hupdate k).2 ht |>.1]; exact p.hτBar.le
    have hanti : ∀ j k : ℕ, j ≤ k → p.f (run.x k) ≤ p.f (run.x j) := fun j k hjk ↦ by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hjk
      induction m with
      | zero => simp
      | succ m ih =>
        have h0 : 0 ≤ p.β * run.τ (j + m) * ‖run.g (j + m)‖ ^ 2 :=
          mul_nonneg (mul_nonneg p.hβ.1.le (hτ_nn _)) (sq_nonneg _)
        calc p.f (run.x (j + (m + 1))) = p.f (run.x (j + m + 1)) := by rw [Nat.add_assoc]
          _ ≤ p.f (run.x (j + m)) := by linarith [hstep_dec (j + m)]
          _ ≤ p.f (run.x j) := ih (Nat.le_add_right j m)
    have hbdd_below : ∃ B : ℝ, ∀ k : ℕ, B ≤ p.f (run.x k) := by
      by_contra hnot_bdd
      push Not at hnot_bdd
      apply hbot
      rw [Filter.tendsto_atTop_atBot]
      intro b
      obtain ⟨k₀, hk₀⟩ := hnot_bdd b
      exact ⟨k₀, fun k hk ↦ (hanti k₀ k hk).trans hk₀.le⟩
    obtain ⟨B, hB⟩ := hbdd_below
    have hsum_τg2 : Summable (fun k : ℕ ↦ run.τ k * ‖run.g k‖ ^ 2) := by
      refine summable_of_sum_range_le (c := (p.f (run.x 0) - B) / p.β)
        (fun k ↦ mul_nonneg (hτ_nn k) (sq_nonneg _)) fun m ↦ ?_
      have htele : ∑ k ∈ Finset.range m, p.β * run.τ k * ‖run.g k‖ ^ 2 ≤
          p.f (run.x 0) - p.f (run.x m) := by
        induction m with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ]
          linarith [hstep_dec m]
      have h1 : p.β * ∑ k ∈ Finset.range m, run.τ k * ‖run.g k‖ ^ 2 ≤ p.f (run.x 0) - B := by
        rw [Finset.mul_sum]
        calc ∑ k ∈ Finset.range m, p.β * (run.τ k * ‖run.g k‖ ^ 2)
            = ∑ k ∈ Finset.range m, p.β * run.τ k * ‖run.g k‖ ^ 2 := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_; ring
          _ ≤ p.f (run.x 0) - p.f (run.x m) := htele
          _ ≤ p.f (run.x 0) - B := sub_le_sub_left (hB m) _
      rwa [le_div_iff₀ p.hβ.1, mul_comm]
    have hsum_g_dx : Summable (fun k : ℕ ↦ ‖run.x (k + 1) - run.x k‖ * ‖run.g k‖) := by
      refine hsum_τg2.of_nonneg_of_le (fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
        fun k ↦ ?_
      have hdx : ‖run.x (k + 1) - run.x k‖ = run.τ k * ‖run.g k‖ := by
        rw [run.hx_succ k, sub_sub_cancel_left, norm_neg, norm_smul,
          Real.norm_of_nonneg (hτ_nn k)]
      rw [hdx]; ring_nf; exact le_rfl
    have hsum_dx2 : Summable (fun k : ℕ ↦ ‖run.x (k + 1) - run.x k‖ ^ 2) := by
      refine (hsum_τg2.mul_left p.τBar).of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun k ↦ ?_
      have hdx : ‖run.x (k + 1) - run.x k‖ = run.τ k * ‖run.g k‖ := by
        rw [run.hx_succ k, sub_sub_cancel_left, norm_neg, norm_smul,
          Real.norm_of_nonneg (hτ_nn k)]
      rw [hdx, mul_pow]
      calc run.τ k ^ 2 * ‖run.g k‖ ^ 2
          = run.τ k * (run.τ k * ‖run.g k‖ ^ 2) := by ring
        _ ≤ p.τBar * (run.τ k * ‖run.g k‖ ^ 2) :=
            mul_le_mul_of_nonneg_right (hτ_le_τBar k) (mul_nonneg (hτ_nn k) (sq_nonneg _))
    have hdx_lim : Filter.Tendsto (fun k : ℕ ↦ ‖run.x (k + 1) - run.x k‖) Filter.atTop (𝓝 0) := by
      have hsq := hsum_dx2.tendsto_atTop_zero
      have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
      have hfun : ((fun t : ℝ ↦ Real.sqrt t) ∘ fun k ↦ ‖run.x (k + 1) - run.x k‖ ^ 2) =
          fun k ↦ ‖run.x (k + 1) - run.x k‖ := by
        ext k; simp [Real.sqrt_sq (norm_nonneg _)]
      simpa only [hfun, Real.sqrt_zero] using hsqrt
    have hg_zero_cluster : MapClusterPt (0 : EuclideanSpace ℝ (Fin n)) Filter.atTop run.g := by
      rw [mapClusterPt_iff_frequently]
      by_contra hnot_cl
      push Not at hnot_cl
      rcases hnot_cl with ⟨U, hU, hnot_freq⟩
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
      have hev_not : ∀ᶠ k in Filter.atTop, run.g k ∉ U := hnot_freq
      obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp hev_not
      have hg_ge : ∀ k ≥ K₁, ε ≤ ‖run.g k‖ := fun k hk ↦ by
        by_contra hlt; push Not at hlt
        exact hK₁ k hk (hball (by simpa [Metric.mem_ball, dist_zero_right] using hlt))
      have hsum_τ : Summable (fun k : ℕ ↦ run.τ (k + K₁)) := by
        refine ((hsum_τg2.comp_injective (add_left_injective K₁)).div_const (ε ^ 2)).of_nonneg_of_le
          (fun k ↦ hτ_nn (k + K₁)) fun k ↦ ?_
        have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
        rw [le_div_iff₀ hε2]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hε.le (hg_ge _ (Nat.le_add_left K₁ k)) 2)
          (hτ_nn _)
      have hτ_lim : Filter.Tendsto run.τ Filter.atTop (𝓝 0) :=
        (tendsto_add_atTop_iff_nat K₁).mp (by
          simpa [Nat.add_comm] using hsum_τ.tendsto_atTop_zero)
      have hsum_dx : Summable (fun k : ℕ ↦ ‖run.x (k + 1) - run.x k‖) := by
        have hbound_k : ∀ k ≥ K₁, ‖run.x (k + 1) - run.x k‖ ≤
            (1 / ε) * (‖run.x (k + 1) - run.x k‖ * ‖run.g k‖) := fun k hk ↦ by
          have h1 : 1 ≤ ‖run.g k‖ / ε := (one_le_div hε).mpr (hg_ge k hk)
          calc ‖run.x (k + 1) - run.x k‖
              = ‖run.x (k + 1) - run.x k‖ * 1 := (mul_one _).symm
            _ ≤ ‖run.x (k + 1) - run.x k‖ * (‖run.g k‖ / ε) :=
                mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
            _ = (1 / ε) * (‖run.x (k + 1) - run.x k‖ * ‖run.g k‖) := by ring
        rw [← summable_nat_add_iff K₁]
        refine ((hsum_g_dx.comp_injective (add_left_injective K₁)).mul_left (1 / ε)).of_nonneg_of_le
          (fun _ ↦ norm_nonneg _) fun k ↦ hbound_k (k + K₁) (Nat.le_add_left K₁ k)
      have hcauchy : CauchySeq run.x :=
        cauchySeq_of_summable_dist (by
          refine hsum_dx.congr fun k ↦ ?_
          rw [dist_comm, dist_eq_norm])
      obtain ⟨xLim, hxLim⟩ := cauchySeq_tendsto_of_complete hcauchy
      obtain ⟨C_g, hC_g, hbound_g⟩ := p.hG (Metric.closedBall xLim 1)
        (Metric.isBounded_closedBall) 1 zero_lt_one
      have hx_cb : ∀ᶠ k in Filter.atTop, run.x k ∈ Metric.closedBall xLim 1 :=
        hxLim (Metric.closedBall_mem_nhds xLim zero_lt_one)
      have hν_lt1 : ∀ᶠ k in Filter.atTop, p.ν k ≤ 1 := p.hν_lim (Iic_mem_nhds zero_lt_one)
      have herr_lim : Filter.Tendsto (fun k ↦ ‖run.g k - ∇ p.f (run.x k)‖) Filter.atTop (𝓝 0) := by
        have hbound_ev : ∀ᶠ k in Filter.atTop, ‖run.g k - ∇ p.f (run.x k)‖ ≤ C_g * p.ν k := by
          filter_upwards [hx_cb, hν_lt1] with k hk_cb hk_ν
          have hmin_pos : 0 < min (run.δ (k + 1)) (p.ν k) := lt_min (run.hδ_pos _) (hν_pos _)
          have hmin_le : min (run.δ (k + 1)) (p.ν k) ≤ 1 := (min_le_right _ _).trans hk_ν
          rw [run.hg_eq k]
          exact (hbound_g (run.x k) hk_cb (min (run.δ (k + 1)) (p.ν k))
            ⟨hmin_pos, hmin_le⟩).trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hC_g.le)
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_
          (Eventually.of_forall fun _ ↦ norm_nonneg _) hbound_ev
        simpa [mul_zero] using (tendsto_const_nhds (x := C_g)).mul p.hν_lim
      have hnot_stat : ∇ p.f xLim ≠ 0 := by
        intro hzero
        have hgrad_lim : Filter.Tendsto (fun k ↦ ∇ p.f (run.x k)) Filter.atTop (𝓝 0) :=
          hzero ▸ (p.hf.continuous_gradient.tendsto xLim).comp hxLim
        have hg_lim : Filter.Tendsto run.g Filter.atTop (𝓝 0) := by
          have hnorm_lim : Filter.Tendsto (fun k ↦ ‖run.g k‖) Filter.atTop (𝓝 0) := by
            refine squeeze_zero (g := fun k ↦ ‖run.g k - ∇ p.f (run.x k)‖ + ‖∇ p.f (run.x k)‖)
              (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) ?_
            · calc ‖run.g k‖ = ‖(run.g k - ∇ p.f (run.x k)) + ∇ p.f (run.x k)‖ := by simp
                _ ≤ ‖run.g k - ∇ p.f (run.x k)‖ + ‖∇ p.f (run.x k)‖ := norm_add_le _ _
            · simpa only [add_zero] using
                herr_lim.add (tendsto_zero_iff_norm_tendsto_zero.mp hgrad_lim)
          exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm_lim
        obtain ⟨K₂, hK₂⟩ := eventually_atTop.mp (hg_lim (Metric.ball_mem_nhds 0 hε))
        have hlt := hK₂ (max K₁ K₂) (le_max_right _ _)
        rw [Metric.mem_ball, dist_zero_right] at hlt
        linarith [hg_ge (max K₁ K₂) (le_max_left _ _)]
      have hg_lim : Filter.Tendsto run.g Filter.atTop (𝓝 (∇ p.f xLim)) := by
        have hgrad_lim : Filter.Tendsto (fun k ↦ ∇ p.f (run.x k)) Filter.atTop (𝓝 (∇ p.f xLim)) :=
          (p.hf.continuous_gradient.tendsto xLim).comp hxLim
        have hdiff_lim : Filter.Tendsto (fun k ↦ run.g k - ∇ p.f (run.x k)) Filter.atTop (𝓝 0) :=
          tendsto_zero_iff_norm_tendsto_zero.mpr herr_lim
        simpa using hdiff_lim.add hgrad_lim
      have h2err_ev : ∀ᶠ k in Filter.atTop, 2 * ‖run.g k - ∇ p.f (run.x k)‖ ≤ ‖run.g k‖ := by
        have hnorm_g_lim : Filter.Tendsto (fun k ↦ ‖run.g k‖) Filter.atTop (𝓝 ‖∇ p.f xLim‖) :=
          hg_lim.norm
        have hpos_g : 0 < ‖∇ p.f xLim‖ := norm_pos_iff.mpr hnot_stat
        have h1 : ∀ᶠ k in Filter.atTop, ‖∇ p.f xLim‖ / 2 ≤ ‖run.g k‖ :=
          hnorm_g_lim (Ici_mem_nhds (by linarith))
        have h2 : ∀ᶠ k in Filter.atTop, 2 * ‖run.g k - ∇ p.f (run.x k)‖ ≤ ‖∇ p.f xLim‖ / 2 :=
          (tendsto_const_nhds.mul herr_lim) (Iic_mem_nhds (by linarith [mul_zero (2 : ℝ)]))
        filter_upwards [h1, h2] with k hk1 hk2
        linarith
      obtain ⟨tBar, htBar, harmijo⟩ := exists_pos_armijo_of_isC11_bounded p.hf p.hβ
        (Metric.isBounded_closedBall)
      have hτ_lt_ev : ∀ᶠ k in Filter.atTop, run.τ k < min p.τBar (p.γ * tBar) :=
        hτ_lim (Iio_mem_nhds (lt_min p.hτBar (mul_pos p.hγ.1 htBar)))
      obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (hx_cb.and (h2err_ev.and hτ_lt_ev))
      obtain ⟨k, hk_ge, hk_τ_pos⟩ := run.exists_pos_tau (hgrad M₀) (fun j _ ↦ hν_pos j)
      have hrec := hM₀ k hk_ge
      have htk_eq : run.t k = run.τ k := by
        by_cases ht : run.tMin k ≤ run.t k
        · exact ((run.hupdate k).1 ht).1.symm
        · push Not at ht
          have h0 := (run.hupdate k).2 ht |>.1
          linarith
      have hbt_pos : 0 < run.backtrackIdx k := by
        by_contra h0
        have hbt0 : run.backtrackIdx k = 0 := Nat.eq_zero_of_not_pos h0
        have hteq : run.t k = p.τBar := by rw [run.ht_eq k, hbt0, pow_zero, mul_one]
        have hlt_tau : run.τ k < p.τBar := hrec.2.2.trans_le (min_le_left _ _)
        linarith
      obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hbt_pos.ne'
      have hfail := (run.ht_spec k).2 j (by omega) |>.1
      have hprev_eq : p.τBar * p.γ ^ j = run.τ k / p.γ := by
        rw [← htk_eq, run.ht_eq k, hj, pow_succ]
        field_simp [p.hγ.1.ne']
      rw [hprev_eq] at hfail
      have hprev_pos : 0 < run.τ k / p.γ := div_pos hk_τ_pos p.hγ.1
      have hprev_le : run.τ k / p.γ ≤ tBar := by
        rw [div_le_iff₀ p.hγ.1]
        have hlt_gt : run.τ k < p.γ * tBar := hrec.2.2.trans_le (min_le_right _ _)
        linarith
      have hgood := harmijo (run.x k) hrec.1 (run.g k) hrec.2.1 (run.τ k / p.γ)
        ⟨hprev_pos, hprev_le⟩
      linarith
    have hstat : ∀ xBar, MapClusterPt xBar Filter.atTop run.x → ∇ p.f xBar = 0 := by
      intro xBar hxBar
      obtain ⟨J, hJ_inf, hJ_x, hJ_g⟩ :=
        exists_infinite_tendsto_of_summable_norm_sub_mul hsum_g_dx hxBar hg_zero_cluster
      have hF_ne : (Filter.atTop ⊓ Filter.principal J).NeBot := by
        rw [Filter.inf_principal_neBot_iff]
        intro s hs
        rw [Filter.mem_atTop_sets] at hs
        rcases hs with ⟨a, ha⟩
        obtain ⟨b, hbJ, hba⟩ := hJ_inf.exists_gt a
        exact ⟨b, ha b hba.le, hbJ⟩
      obtain ⟨C_g, hC_g, hbound⟩ := p.hG (Metric.closedBall xBar 1)
        (Metric.isBounded_closedBall) 1 zero_lt_one
      have hx_cb : ∀ᶠ k in Filter.atTop ⊓ Filter.principal J,
          run.x k ∈ Metric.closedBall xBar 1 :=
        hJ_x (Metric.closedBall_mem_nhds xBar zero_lt_one)
      have hν_lim_J : Filter.Tendsto p.ν (Filter.atTop ⊓ Filter.principal J) (𝓝 0) :=
        p.hν_lim.mono_left inf_le_left
      have hν_lt1 : ∀ᶠ k in Filter.atTop ⊓ Filter.principal J, p.ν k ≤ 1 :=
        hν_lim_J (Iic_mem_nhds zero_lt_one)
      have hdiff_g : Filter.Tendsto (fun k ↦ ‖run.g k - ∇ p.f (run.x k)‖)
          (Filter.atTop ⊓ Filter.principal J) (𝓝 0) := by
        have hbound_ev : ∀ᶠ k in Filter.atTop ⊓ Filter.principal J,
            ‖run.g k - ∇ p.f (run.x k)‖ ≤ C_g * p.ν k := by
          filter_upwards [hx_cb, hν_lt1] with k hk_cb hk_ν
          have hmin_pos : 0 < min (run.δ (k + 1)) (p.ν k) := lt_min (run.hδ_pos _) (hν_pos _)
          have hmin_le : min (run.δ (k + 1)) (p.ν k) ≤ 1 := (min_le_right _ _).trans hk_ν
          rw [run.hg_eq k]
          exact (hbound (run.x k) hk_cb (min (run.δ (k + 1)) (p.ν k))
            ⟨hmin_pos, hmin_le⟩).trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hC_g.le)
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_
          (Eventually.of_forall fun _ ↦ norm_nonneg _) hbound_ev
        simpa [mul_zero] using (tendsto_const_nhds (x := C_g)).mul hν_lim_J
      have hgrad_J0 : Filter.Tendsto (fun k ↦ ∇ p.f (run.x k))
          (Filter.atTop ⊓ Filter.principal J) (𝓝 0) := by
        have hnorm : Filter.Tendsto (fun k ↦ ‖∇ p.f (run.x k)‖)
            (Filter.atTop ⊓ Filter.principal J) (𝓝 0) := by
          refine squeeze_zero (g := fun k ↦ ‖run.g k - ∇ p.f (run.x k)‖ + ‖run.g k‖)
            (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) ?_
          · calc ‖∇ p.f (run.x k)‖ = ‖run.g k - (run.g k - ∇ p.f (run.x k))‖ := by simp
              _ ≤ ‖run.g k‖ + ‖run.g k - ∇ p.f (run.x k)‖ := norm_sub_le _ _
              _ = _ := add_comm _ _
          · simpa only [add_zero] using hdiff_g.add (tendsto_zero_iff_norm_tendsto_zero.mp hJ_g)
        exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm
      have hgrad_Jbar : Filter.Tendsto (fun k ↦ ∇ p.f (run.x k))
          (Filter.atTop ⊓ Filter.principal J) (𝓝 (∇ p.f xBar)) :=
        (p.hf.continuous_gradient.tendsto xBar).comp hJ_x
      exact tendsto_nhds_unique hgrad_Jbar hgrad_J0
    refine ⟨hstat, ?_, ?_⟩
    · intro hbdd
      exact ostrowski_clusterSet_nonempty_compact_connected hdx_lim hbdd
    · intro xBar hxBar hisol
      exact ostrowski_tendsto_of_isolated_clusterPt hdx_lim hxBar hisol

end DFBGlobalConvergence

/-! ### 4. Bounded-trajectory stabilization and Łojasiewicz convergence -/

section DFBKLConvergence

/-- Monotonicity of `Cseq` and anti-monotonicity of `tMin` in `DFBRun`. -/
lemma DFBRun.C_mono_tMin_anti {n : ℕ} {p : DFBParams n} (run : DFBRun p) (k : ℕ) :
    run.Cseq k ≤ run.Cseq (k + 1) ∧ run.tMin (k + 1) ≤ run.tMin k := by
  by_cases ht : run.tMin k ≤ run.t k
  · have hu := (run.hupdate k).1 ht
    rw [hu.2.1, hu.2.2]; exact ⟨le_rfl, le_rfl⟩
  · push Not at ht
    have hu := (run.hupdate k).2 ht
    rw [hu.2.1, hu.2.2]
    exact ⟨by nlinarith [p.hη, run.hC_pos k],
      mul_le_of_le_one_left (run.htMin_pos k).le p.hγ.2.le⟩

/-- **Finite stabilization of `C_k` and `t_k^{\min}` for bounded DFB trajectories**:
if `∇ f (x k) ≠ 0`, `0 < ν k`, and `Set.range x` is bounded, then
`Cseq` and `tMin` stabilize in finitely many steps. -/
theorem DFBRun.eventually_C_and_tMin_eq {n : ℕ} {p : DFBParams n} (run : DFBRun p)
    (hgrad : ∀ k, ∇ p.f (run.x k) ≠ 0) (hν_pos : ∀ k, 0 < p.ν k)
    (hbdd : Bornology.IsBounded (Set.range run.x)) :
    ∃ N : ℕ, ∀ k ≥ N, run.Cseq k = run.Cseq N ∧ run.tMin k = run.tMin N ∧ 0 < run.τ k := by
  classical
  obtain ⟨C_g, hC_g, hbound_g⟩ := p.hG (Set.range run.x) hbdd p.δ₀ p.hδ₀
  obtain ⟨tBar, htBar, harmijo⟩ := exists_pos_armijo_of_isC11_bounded p.hf p.hβ hbdd
  have hδ_le : ∀ k : ℕ, run.δ k ≤ p.δ₀ := fun k ↦ by
    induction k with
    | zero => exact run.hδ₀.le
    | succ k ih =>
      rw [run.hδ_succ k]
      exact (mul_le_of_le_one_left (run.hδ_pos k).le (pow_le_one₀ p.hθ.1.le p.hθ.2.le)).trans ih
  by_contra hnot
  push Not at hnot
  have htMin_stab : ∃ N₀ : ℕ, ∀ k ≥ N₀, run.tMin k = run.tMin N₀ := by
    by_contra hnot_min
    push Not at hnot_min
    have hfail_inf : ∀ M : ℕ, ∃ k ≥ M, run.t k < run.tMin k := fun M ↦ by
      by_contra hall
      push Not at hall
      have hconst : ∀ k ≥ M, run.tMin k = run.tMin M := fun k hk ↦ by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
        induction m with
        | zero => simp
        | succ m ih =>
          have hge := hall (M + m) (Nat.le_add_right M m)
          rw [← Nat.add_assoc, (run.hupdate (M + m)).1 hge |>.2.2, ih (Nat.le_add_right M m)]
      obtain ⟨k, hk, hne⟩ := hnot_min M
      exact hne (hconst k hk)
    have htMin_lim : Filter.Tendsto run.tMin Filter.atTop (𝓝 0) := by
      have hcount : ∀ t : ℕ, ∃ k : ℕ, run.tMin k ≤ p.tMin₀ * p.γ ^ t := fun t ↦ by
        induction t with
        | zero => exact ⟨0, by rw [pow_zero, mul_one, run.htMin₀]⟩
        | succ t ih =>
          obtain ⟨k₀, hk₀⟩ := ih
          obtain ⟨k, hk_ge, hk_lt⟩ := hfail_inf k₀
          refine ⟨k + 1, ?_⟩
          have hle : run.tMin k ≤ run.tMin k₀ := by
            obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk_ge
            clear hk_lt hk₀ hfail_inf hnot_min
            induction d with
            | zero => simp
            | succ d ihd =>
              have hstep_m := (run.C_mono_tMin_anti (k₀ + d)).2
              rw [← Nat.add_assoc]
              exact hstep_m.trans (ihd (Nat.le_add_right k₀ d))
          rw [(run.hupdate k).2 hk_lt |>.2.2, pow_succ]
          calc p.γ * run.tMin k ≤ p.γ * run.tMin k₀ := mul_le_mul_of_nonneg_left hle p.hγ.1.le
            _ ≤ p.γ * (p.tMin₀ * p.γ ^ t) := mul_le_mul_of_nonneg_left hk₀ p.hγ.1.le
            _ = p.tMin₀ * (p.γ ^ t * p.γ) := by ring
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hpow : Filter.Tendsto (fun t : ℕ ↦ p.tMin₀ * p.γ ^ t) Filter.atTop (𝓝 0) := by
        simpa [mul_zero] using (tendsto_const_nhds (x := p.tMin₀)).mul
          (tendsto_pow_atTop_nhds_zero_of_lt_one p.hγ.1.le p.hγ.2)
      obtain ⟨t, ht⟩ := eventually_atTop.mp (hpow (Iio_mem_nhds hε))
      obtain ⟨k₀, hk₀⟩ := hcount t
      refine ⟨k₀, fun k hk ↦ ?_⟩
      have hle : run.tMin k ≤ run.tMin k₀ := by
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
        clear hk₀ ht hcount hfail_inf hnot_min
        induction d with
        | zero => simp
        | succ d ihd =>
          have hstep_m := (run.C_mono_tMin_anti (k₀ + d)).2
          rw [← Nat.add_assoc]
          exact hstep_m.trans (ihd (Nat.le_add_right k₀ d))
      have hpos : 0 < run.tMin k := run.htMin_pos k
      rw [Real.dist_eq, sub_zero, abs_of_pos hpos]
      exact (hle.trans hk₀).trans_lt (ht t le_rfl)
    have hC_unbounded : ∀ B : ℝ, ∃ k₀ : ℕ, ∀ k ≥ k₀, B < run.Cseq k := fun B ↦ by
      have hcount : ∀ t : ℕ, ∃ k : ℕ, p.C₀ * p.η ^ t ≤ run.Cseq k := fun t ↦ by
        induction t with
        | zero => exact ⟨0, by rw [pow_zero, mul_one, run.hC₀]⟩
        | succ t ih =>
          obtain ⟨k₀, hk₀⟩ := ih
          obtain ⟨k, hk_ge, hk_lt⟩ := hfail_inf k₀
          refine ⟨k + 1, ?_⟩
          have hle : run.Cseq k₀ ≤ run.Cseq k := by
            obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk_ge
            clear hk_lt hk₀ hfail_inf hnot_min htMin_lim
            induction d with
            | zero => simp
            | succ d ihd =>
              exact (ihd (Nat.le_add_right k₀ d)).trans
                (by rw [← Nat.add_assoc]; exact (run.C_mono_tMin_anti (k₀ + d)).1)
          rw [(run.hupdate k).2 hk_lt |>.2.1, pow_succ]
          calc p.C₀ * (p.η ^ t * p.η) = p.η * (p.C₀ * p.η ^ t) := by ring
            _ ≤ p.η * run.Cseq k₀ := mul_le_mul_of_nonneg_left hk₀ (by linarith [p.hη])
            _ ≤ p.η * run.Cseq k := mul_le_mul_of_nonneg_left hle (by linarith [p.hη])
      have hpow : Filter.Tendsto (fun t : ℕ ↦ p.C₀ * p.η ^ t) Filter.atTop Filter.atTop :=
        Filter.Tendsto.const_mul_atTop p.hC₀ (tendsto_pow_atTop_atTop_of_one_lt p.hη)
      obtain ⟨t, ht⟩ := eventually_atTop.mp ((Filter.tendsto_atTop.mp hpow) (B + 1))
      obtain ⟨k₀, hk₀⟩ := hcount t
      refine ⟨k₀, fun k hk ↦ ?_⟩
      have hle : run.Cseq k₀ ≤ run.Cseq k := by
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
        clear hk₀ ht hcount hfail_inf hnot_min htMin_lim
        induction d with
        | zero => simp
        | succ d ihd =>
          exact (ihd (Nat.le_add_right k₀ d)).trans
            (by rw [← Nat.add_assoc]; exact (run.C_mono_tMin_anti (k₀ + d)).1)
      linarith [ht t le_rfl]
    obtain ⟨K₁, hK₁⟩ := hC_unbounded (2 * C_g / p.μ)
    obtain ⟨K₂, hK₂⟩ := eventually_atTop.mp (htMin_lim (Iio_mem_nhds (mul_pos p.hγ.1 htBar)))
    obtain ⟨k, hk_ge, hfail_k⟩ := hfail_inf (max K₁ K₂)
    have hk_K₁ : K₁ ≤ k := (le_max_left _ _).trans hk_ge
    have hk_K₂ : K₂ ≤ k := (le_max_right _ _).trans hk_ge
    have hCk_gt : 2 * C_g / p.μ < run.Cseq k := hK₁ k hk_K₁
    have htMin_lt : run.tMin k < p.γ * tBar := hK₂ k hk_K₂
    have hspec := run.hidx_spec k (hgrad k) (hν_pos k)
    have herr : 2 * ‖run.g k - ∇ p.f (run.x k)‖ ≤ ‖run.g k‖ := by
      have hmin_pos : 0 < min (run.δ (k + 1)) (p.ν k) := lt_min (run.hδ_pos _) (hν_pos k)
      have hmin_le : min (run.δ (k + 1)) (p.ν k) ≤ p.δ₀ := (min_le_left _ _).trans (hδ_le _)
      have h1 := hbound_g (run.x k) ⟨k, rfl⟩ (min (run.δ (k + 1)) (p.ν k)) ⟨hmin_pos, hmin_le⟩
      have h2 : C_g * min (run.δ (k + 1)) (p.ν k) ≤ C_g * run.δ (k + 1) :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) hC_g.le
      have h3 : 2 * (C_g * run.δ (k + 1)) ≤ p.μ * run.Cseq k * run.δ (k + 1) := by
        have hmul : 2 * C_g < p.μ * run.Cseq k := by
          have hμ_pos : 0 < p.μ := by linarith [p.hμ]
          rw [div_lt_iff₀ hμ_pos] at hCk_gt
          linarith
        have hnn : 0 ≤ run.δ (k + 1) := (run.hδ_pos _).le
        nlinarith
      rw [run.hg_eq k]
      calc 2 * ‖p.G (run.x k) (min (run.δ (k + 1)) (p.ν k)) - ∇ p.f (run.x k)‖
          ≤ 2 * (C_g * min (run.δ (k + 1)) (p.ν k)) := mul_le_mul_of_nonneg_left h1 two_pos.le
        _ ≤ 2 * (C_g * run.δ (k + 1)) := mul_le_mul_of_nonneg_left h2 two_pos.le
        _ ≤ p.μ * run.Cseq k * run.δ (k + 1) := h3
        _ ≤ ‖p.G (run.x k) (min (run.δ (k + 1)) (p.ν k))‖ := by rw [← run.hg_eq k]; exact hspec.le
    have hnot_bt0 : 0 < run.backtrackIdx k := by
      by_contra h0
      have hbt0 : run.backtrackIdx k = 0 := Nat.eq_zero_of_not_pos h0
      have hteq : run.t k = p.τBar := by rw [run.ht_eq k, hbt0, pow_zero, mul_one]
      have hmin_le0 : run.tMin k ≤ p.τBar := by
        have hanti : ∀ m : ℕ, run.tMin m ≤ run.tMin 0 := fun m ↦ by
          induction m with
          | zero => rfl
          | succ m ihm => exact (run.C_mono_tMin_anti m).2.trans ihm
        exact (hanti k).trans (by rw [run.htMin₀]; exact p.htMin₀.2.le)
      linarith
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hnot_bt0.ne'
    have hbt_fail := ((run.ht_spec k).2 j (by omega)).1
    have hprev_eq : p.τBar * p.γ ^ j = run.t k / p.γ := by
      rw [run.ht_eq k, hj, pow_succ]; field_simp [p.hγ.1.ne']
    rw [hprev_eq] at hbt_fail
    have hprev_pos : 0 < run.t k / p.γ :=
      div_pos (by rw [run.ht_eq k]; exact mul_pos p.hτBar (pow_pos p.hγ.1 _)) p.hγ.1
    have hprev_le : run.t k / p.γ ≤ tBar := by
      rw [div_le_iff₀ p.hγ.1]; linarith
    have hgood := harmijo (run.x k) ⟨k, rfl⟩ (run.g k) herr (run.t k / p.γ) ⟨hprev_pos, hprev_le⟩
    linarith
  obtain ⟨N, hN⟩ := htMin_stab
  obtain ⟨k, hk, hbad⟩ := hnot N
  have ht_ge : run.tMin k ≤ run.t k := by
    by_contra hlt; push Not at hlt
    have hnext := (run.hupdate k).2 hlt |>.2.2
    have heq1 := hN (k + 1) (by omega)
    have heq0 := hN k hk
    rw [heq1, heq0] at hnext
    have hne : run.tMin N ≠ p.γ * run.tMin N := by nlinarith [run.htMin_pos N, p.hγ.2]
    exact hne hnext
  have hC_const : run.Cseq k = run.Cseq N := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    clear hbad ht_ge
    induction m with
    | zero => simp
    | succ m ih =>
      have hk_m : run.tMin (N + m) ≤ run.t (N + m) := by
        by_contra hlt; push Not at hlt
        have hnext := (run.hupdate (N + m)).2 hlt |>.2.2
        have heq1 := hN (N + m + 1) (by omega)
        have heq0 := hN (N + m) (by omega)
        rw [heq1, heq0] at hnext
        have hne : run.tMin N ≠ p.γ * run.tMin N := by nlinarith [run.htMin_pos N, p.hγ.2]
        exact hne hnext
      rw [← Nat.add_assoc, (run.hupdate (N + m)).1 hk_m |>.2.1, ih (Nat.le_add_right N m)]
  have hτ_pos : 0 < run.τ k := by
    rw [(run.hupdate k).1 ht_ge |>.1]
    exact (run.htMin_pos k).trans_le ht_ge
  linarith [hbad hC_const (hN k hk)]

private lemma dfbRun_linesearch_data {n : ℕ} {p : DFBParams n} (run : DFBRun p)
    (hgrad : ∀ k, ∇ p.f (run.x k) ≠ 0) (hν_pos : ∀ k, 0 < p.ν k)
    (hbdd : Bornology.IsBounded (Set.range run.x)) :
    ∃ N : ℕ,
      let C_N := run.Cseq N
      let tMin_N := run.tMin N
      ∃ C_g > 0,
        let α : ℝ := 1 + C_g / (p.μ * C_N)
        let d : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ -run.g k
        0 < α ∧ 0 < p.β ∧ 0 < tMin_N ∧
        (∀ k, 0 ≤ run.τ k) ∧
        (∀ k ≥ N, run.x (k + 1) = run.x k + run.τ k • d k) ∧
        (∀ k ≥ N, p.β * run.τ k * ‖d k‖ ^ 2 ≤ p.f (run.x k) - p.f (run.x (k + 1))) ∧
        (∀ k ≥ N, ‖∇ p.f (run.x k)‖ ≤ α * ‖d k‖) ∧
        (∀ k ≥ N, tMin_N ≤ run.τ k) ∧
        (∀ k ≥ N, run.x (k + 1) ≠ run.x k) := by
  obtain ⟨N, hN⟩ := run.eventually_C_and_tMin_eq hgrad hν_pos hbdd
  obtain ⟨C_g, hC_g, hbound_g⟩ := p.hG (Set.range run.x) hbdd p.δ₀ p.hδ₀
  have hδ_le : ∀ k : ℕ, run.δ k ≤ p.δ₀ := fun k ↦ by
    induction k with
    | zero => exact run.hδ₀.le
    | succ k ih =>
      rw [run.hδ_succ k]
      exact (mul_le_of_le_one_left (run.hδ_pos k).le (pow_le_one₀ p.hθ.1.le p.hθ.2.le)).trans ih
  refine ⟨N, C_g, hC_g, ?_⟩
  have hCN_pos : 0 < run.Cseq N := run.hC_pos N
  have hμ_pos : 0 < p.μ := by linarith [p.hμ]
  have htMin_pos : 0 < run.tMin N := run.htMin_pos N
  refine ⟨add_pos zero_lt_one (div_pos hC_g (mul_pos hμ_pos hCN_pos)), p.hβ.1, htMin_pos,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    by_cases ht : run.tMin k ≤ run.t k
    · rw [(run.hupdate k).1 ht |>.1]; exact (run.htMin_pos k).le.trans ht
    · push Not at ht; rw [(run.hupdate k).2 ht |>.1]
  · intro k _
    rw [run.hx_succ k, smul_neg, sub_eq_add_neg]
  · intro k hk
    have hτ_pos := (hN k hk).2.2
    have htk_ge : run.tMin k ≤ run.t k := by
      by_contra hlt; push Not at hlt
      have h0 := (run.hupdate k).2 hlt |>.1
      linarith
    have hspec := (run.ht_spec k).1
    rcases hspec with ⟨hdec, _⟩ | hlt
    · rw [norm_neg, run.hx_succ k, (run.hupdate k).1 htk_ge |>.1]; linarith
    · exact absurd htk_ge hlt.not_ge
  · intro k hk
    dsimp only
    rw [norm_neg]
    have hC_eq := (hN k hk).1
    have hspec := run.hidx_spec k (hgrad k) (hν_pos k)
    rw [hC_eq] at hspec
    have hmin_pos : 0 < min (run.δ (k + 1)) (p.ν k) := lt_min (run.hδ_pos _) (hν_pos k)
    have hmin_le : min (run.δ (k + 1)) (p.ν k) ≤ p.δ₀ := (min_le_left _ _).trans (hδ_le _)
    have herr : ‖run.g k - ∇ p.f (run.x k)‖ ≤ C_g * run.δ (k + 1) := by
      rw [run.hg_eq k]
      exact (hbound_g (run.x k) ⟨k, rfl⟩ (min (run.δ (k + 1)) (p.ν k))
        ⟨hmin_pos, hmin_le⟩).trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hC_g.le)
    have hδ_le_g : run.δ (k + 1) ≤ ‖run.g k‖ / (p.μ * run.Cseq N) := by
      rw [le_div_iff₀ (mul_pos hμ_pos hCN_pos), mul_comm]
      exact hspec.le
    calc ‖∇ p.f (run.x k)‖ = ‖run.g k - (run.g k - ∇ p.f (run.x k))‖ := by simp
      _ ≤ ‖run.g k‖ + ‖run.g k - ∇ p.f (run.x k)‖ := norm_sub_le _ _
      _ ≤ ‖run.g k‖ + C_g * run.δ (k + 1) := add_le_add le_rfl herr
      _ ≤ ‖run.g k‖ + C_g * (‖run.g k‖ / (p.μ * run.Cseq N)) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hδ_le_g hC_g.le)
      _ = (1 + C_g / (p.μ * run.Cseq N)) * ‖run.g k‖ := by ring
  · intro k hk
    have hτ_pos := (hN k hk).2.2
    have htk_ge : run.tMin k ≤ run.t k := by
      by_contra hlt; push Not at hlt
      have h0 := (run.hupdate k).2 hlt |>.1
      linarith
    rw [(run.hupdate k).1 htk_ge |>.1, ← (hN k hk).2.1]
    exact htk_ge
  · intro k hk heq
    have hτ_pos := (hN k hk).2.2
    rw [run.hx_succ k, sub_eq_self, smul_eq_zero] at heq
    rcases heq with hτ0 | hg0
    · exact absurd hτ0 hτ_pos.ne'
    · have hspec := run.hidx_spec k (hgrad k) (hν_pos k)
      rw [hg0, norm_zero] at hspec
      have hpos : 0 < p.μ * run.Cseq k * run.δ (k + 1) :=
        mul_pos (mul_pos hμ_pos (run.hC_pos k)) (run.hδ_pos (k + 1))
      linarith

/-- **DFB Global Convergence Theorem under KL**:
assuming `∇ f (x k) ≠ 0`, `0 < ν k`, `Set.range x` is bounded, and `xBar` is a cluster point of
`x` at which `f` satisfies `HasKLPropertyAt f xBar`, the full sequence `x k` converges to `xBar`. -/
theorem DFBRun.tendsto_of_kl_of_bounded {n : ℕ} {p : DFBParams n} (run : DFBRun p)
    (hgrad : ∀ k, ∇ p.f (run.x k) ≠ 0) (hν_pos : ∀ k, 0 < p.ν k)
    (hbdd : Bornology.IsBounded (Set.range run.x)) {xBar : EuclideanSpace ℝ (Fin n)}
    (hacc : MapClusterPt xBar Filter.atTop run.x) (hKL : HasKLPropertyAt p.f xBar) :
    Filter.Tendsto run.x Filter.atTop (𝓝 xBar) := by
  obtain ⟨N, C_g, hC_g, hα, hβ, htMin_pos, hτ_nn, hstep, hdec, hgrad_b, hτ_low, _⟩ :=
    dfbRun_linesearch_data run hgrad hν_pos hbdd
  let d : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ -run.g k
  let xTail : ℕ → EuclideanSpace ℝ (Fin n) := fun m ↦ run.x (m + N)
  let τTail : ℕ → ℝ := fun m ↦ run.τ (m + N)
  let dTail : ℕ → EuclideanSpace ℝ (Fin n) := fun m ↦ d (m + N)
  have hstep_tail : ∀ m, xTail (m + 1) = xTail m + τTail m • dTail m := fun m ↦ by
    simpa only [xTail, τTail, dTail, Nat.add_assoc, Nat.add_comm 1 N] using
      hstep (m + N) (Nat.le_add_left N m)
  have hdec_tail : ∀ᶠ m in Filter.atTop,
      p.β * τTail m * ‖dTail m‖ ^ 2 ≤ p.f (xTail m) - p.f (xTail (m + 1)) :=
    Filter.Eventually.of_forall fun m ↦ by
      simpa only [xTail, τTail, dTail, Nat.add_assoc, Nat.add_comm 1 N] using
        hdec (m + N) (Nat.le_add_left N m)
  have hgrad_tail : ∀ᶠ m in Filter.atTop,
      ‖∇ p.f (xTail m)‖ ≤ (1 + C_g / (p.μ * run.Cseq N)) * ‖dTail m‖ :=
    Filter.Eventually.of_forall fun m ↦ by
      simpa only [xTail, dTail] using hgrad_b (m + N) (Nat.le_add_left N m)
  have hτ_tail_low : ∃ τBar > 0, ∀ᶠ m in Filter.atTop, τBar ≤ τTail m :=
    ⟨run.tMin N, htMin_pos, Filter.Eventually.of_forall fun m ↦
      hτ_low (m + N) (Nat.le_add_left N m)⟩
  have hdesc := descent_conditions_of_linesearch hα hβ (fun m ↦ hτ_nn (m + N)) hstep_tail
    hdec_tail hgrad_tail hτ_tail_low
  have hacc_tail : MapClusterPt xBar Filter.atTop xTail := by
    rw [mapClusterPt_iff_frequently]
    intro s hs
    have hfreq : ∃ᶠ k in Filter.atTop, run.x k ∈ s := hacc.frequently hs
    rw [Filter.frequently_atTop] at hfreq ⊢
    intro M
    obtain ⟨k, hk_ge, hk_mem⟩ := hfreq (M + N)
    refine ⟨k - N, by omega, ?_⟩
    simpa [xTail, Nat.sub_add_cancel (by omega : N ≤ k)] using hk_mem
  have hlim_tail : Filter.Tendsto xTail Filter.atTop (𝓝 xBar) :=
    tendsto_of_kl_descent p.hf.1 (div_pos hβ hα) hdesc.1 hdesc.2 hacc_tail hKL
  exact (tendsto_add_atTop_iff_nat N).mp hlim_tail

/-- **DFB Convergence Rates under KL Exponent**:
assuming `∇ f (x k) ≠ 0`, `0 < ν k`, `Set.range x` is bounded, and `xBar` is a cluster point
at which `f` satisfies `HasKLExponentAt f xBar M q`, the iterates `x k`, gradients `∇ f (x k)`,
and function values `f (x k)` achieve R-linear convergence when `q ∈ (0, 1/2]` and polynomial
rates `O(k ^ (-((1 - q) / (2 * q - 1))))` / `O(k ^ (-((2 - 2 * q) / (2 * q - 1))))` when
`q ∈ (1/2, 1)`. -/
theorem DFBRun.rates_of_kl_exponent_of_bounded {n : ℕ} {p : DFBParams n} (run : DFBRun p)
    (hgrad : ∀ k, ∇ p.f (run.x k) ≠ 0) (hν_pos : ∀ k, 0 < p.ν k)
    (hbdd : Bornology.IsBounded (Set.range run.x)) {xBar : EuclideanSpace ℝ (Fin n)} {M q : ℝ}
    (hacc : MapClusterPt xBar Filter.atTop run.x) (hKL : HasKLExponentAt p.f xBar M q) :
    Filter.Tendsto run.x Filter.atTop (𝓝 xBar) ∧
      (q ∈ Set.Ioc 0 (1 / 2) →
        Optimization.ConvergesRLinearlyTo run.x xBar ∧
        Optimization.ConvergesRLinearlyTo (fun k ↦ ∇ p.f (run.x k)) 0 ∧
        Optimization.ConvergesRLinearlyTo (fun k ↦ p.f (run.x k)) (p.f xBar)) ∧
      (q ∈ Set.Ioo (1 / 2) 1 →
        (fun k : ℕ ↦ ‖run.x k - xBar‖) =O[Filter.atTop]
          (fun k : ℕ ↦ (k : ℝ) ^ (-((1 - q) / (2 * q - 1)))) ∧
        (fun k : ℕ ↦ ‖∇ p.f (run.x k)‖) =O[Filter.atTop]
          (fun k : ℕ ↦ (k : ℝ) ^ (-((1 - q) / (2 * q - 1)))) ∧
        (fun k : ℕ ↦ p.f (run.x k) - p.f xBar) =O[Filter.atTop]
          (fun k : ℕ ↦ (k : ℝ) ^ (-((2 - 2 * q) / (2 * q - 1))))) := by
  obtain ⟨N, C_g, hC_g, hα, hβ, htMin_pos, hτ_nn, hstep, hdec, hgrad_b, hτ_low, hne⟩ :=
    dfbRun_linesearch_data run hgrad hν_pos hbdd
  let d : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ -run.g k
  let xTail : ℕ → EuclideanSpace ℝ (Fin n) := fun m ↦ run.x (m + N)
  let τTail : ℕ → ℝ := fun m ↦ run.τ (m + N)
  let dTail : ℕ → EuclideanSpace ℝ (Fin n) := fun m ↦ d (m + N)
  have hstep_tail : ∀ m, xTail (m + 1) = xTail m + τTail m • dTail m := fun m ↦ by
    simpa only [xTail, τTail, dTail, Nat.add_assoc, Nat.add_comm 1 N] using
      hstep (m + N) (Nat.le_add_left N m)
  have hne_tail : ∀ᶠ m in Filter.atTop, xTail (m + 1) ≠ xTail m :=
    Filter.Eventually.of_forall fun m ↦ by
      simpa only [xTail, Nat.add_assoc, Nat.add_comm 1 N] using hne (m + N) (Nat.le_add_left N m)
  have hdec_tail : ∀ᶠ m in Filter.atTop,
      p.β * τTail m * ‖dTail m‖ ^ 2 ≤ p.f (xTail m) - p.f (xTail (m + 1)) :=
    Filter.Eventually.of_forall fun m ↦ by
      simpa only [xTail, τTail, dTail, Nat.add_assoc, Nat.add_comm 1 N] using
        hdec (m + N) (Nat.le_add_left N m)
  have hgrad_tail : ∀ᶠ m in Filter.atTop,
      ‖∇ p.f (xTail m)‖ ≤ (1 + C_g / (p.μ * run.Cseq N)) * ‖dTail m‖ :=
    Filter.Eventually.of_forall fun m ↦ by
      simpa only [xTail, dTail] using hgrad_b (m + N) (Nat.le_add_left N m)
  have hτ_tail_low : ∃ τBar > 0, ∀ᶠ m in Filter.atTop, τBar ≤ τTail m :=
    ⟨run.tMin N, htMin_pos, Filter.Eventually.of_forall fun m ↦
      hτ_low (m + N) (Nat.le_add_left N m)⟩
  have hacc_tail : MapClusterPt xBar Filter.atTop xTail := by
    rw [mapClusterPt_iff_frequently]
    intro s hs
    have hfreq : ∃ᶠ k in Filter.atTop, run.x k ∈ s := hacc.frequently hs
    rw [Filter.frequently_atTop] at hfreq ⊢
    intro m₀
    obtain ⟨k, hk_ge, hk_mem⟩ := hfreq (m₀ + N)
    refine ⟨k - N, by omega, ?_⟩
    simpa [xTail, Nat.sub_add_cancel (by omega : N ≤ k)] using hk_mem
  have hrate_tail := convergence_rate_of_kl_exponent p.hf.1 (fun m ↦ hτ_nn (m + N))
    hstep_tail hne_tail hα hβ hdec_tail hgrad_tail hτ_tail_low hacc_tail hKL
  have hx : Filter.Tendsto run.x Filter.atTop (𝓝 xBar) :=
    (tendsto_add_atTop_iff_nat N).mp hrate_tail.1
  have hgrad_stat : ∇ p.f xBar = 0 := by
    rcases run.tendsto_atBot_or_cluster_stationary hgrad hν_pos with hbot | hcl
    · exfalso
      have hf_lim : Filter.Tendsto (fun k ↦ p.f (run.x k)) Filter.atTop (𝓝 (p.f xBar)) :=
        (p.hf.1.continuous.tendsto xBar).comp hx
      exact not_tendsto_nhds_of_tendsto_atBot hbot (p.f xBar) hf_lim
    · exact hcl.1 xBar hacc
  have hanti : ∀ k ≥ N, p.f (run.x (k + 1)) ≤ p.f (run.x k) := fun k hk ↦ by
    have hd := hdec k hk
    have h0 : 0 ≤ p.β * run.τ k * ‖d k‖ ^ 2 :=
      mul_nonneg (mul_nonneg p.hβ.1.le (hτ_nn k)) (sq_nonneg _)
    linarith
  have hf_lim : Filter.Tendsto (fun k ↦ p.f (run.x k)) Filter.atTop (𝓝 (p.f xBar)) :=
    (p.hf.1.continuous.tendsto xBar).comp hx
  have hf_ge : ∀ᶠ k in Filter.atTop, p.f xBar ≤ p.f (run.x k) := by
    refine eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩
    have hanti_from : ∀ m : ℕ, p.f (run.x (k + m)) ≤ p.f (run.x k) := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        calc p.f (run.x (k + (m + 1))) = p.f (run.x (k + m + 1)) := by rw [Nat.add_assoc]
          _ ≤ p.f (run.x (k + m)) := hanti (k + m) (hk.trans (Nat.le_add_right k m))
          _ ≤ p.f (run.x k) := ih
    have hle : ∀ᶠ m in Filter.atTop, p.f (run.x m) ≤ p.f (run.x k) :=
      eventually_atTop.mpr ⟨k, fun m hm ↦ by
        obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm; exact hanti_from j⟩
    exact le_of_tendsto hf_lim hle
  have hlin_shift : q ∈ Set.Ioc 0 (1 / 2) → Optimization.ConvergesRLinearlyTo run.x xBar := by
    intro hq
    rcases hrate_tail.2.1 hq with ⟨μ, hμ, C, hC, m₀, hm₀⟩
    have hCpos : 0 < C * μ ^ (- (N : ℤ)) := mul_pos hC (zpow_pos hμ.1 _)
    refine ⟨μ, hμ, C * μ ^ (- (N : ℤ)), hCpos, m₀ + N, fun k hk ↦ ?_⟩
    have hm := hm₀ (k - N) (by omega)
    dsimp [xTail] at hm
    rw [Nat.sub_add_cancel (by omega : N ≤ k)] at hm
    have hpow : μ ^ (k - N) = μ ^ (-(N : ℤ)) * μ ^ k := by
      have hk_ge : N ≤ k := by omega
      rw [← zpow_natCast μ (k - N), ← zpow_natCast μ k, ← zpow_add₀ hμ.1.ne']
      congr 1; omega
    calc dist (run.x k) xBar ≤ C * μ ^ (k - N) := hm
      _ = (C * μ ^ (-(N : ℤ))) * μ ^ k := by rw [hpow]; ring
  have hpoly_shift : q ∈ Set.Ioo (1 / 2) 1 →
      (fun k : ℕ ↦ ‖run.x k - xBar‖) =O[Filter.atTop]
        (fun k : ℕ ↦ (k : ℝ) ^ (-((1 - q) / (2 * q - 1)))) := by
    intro hq
    have hO := hrate_tail.2.2 hq
    rw [Asymptotics.isBigO_iff] at hO ⊢
    rcases hO with ⟨c, hc⟩
    rw [eventually_atTop] at hc
    rcases hc with ⟨m₀, hm₀⟩
    let pExp : ℝ := (1 - q) / (2 * q - 1)
    have hpExp : 0 < pExp := div_pos (sub_pos.mpr hq.2) (by linarith [hq.1])
    refine ⟨max c 0 * 2 ^ pExp, eventually_atTop.mpr ⟨max (m₀ + N) (2 * N + 1), fun k hk ↦ ?_⟩⟩
    have hm_ge : m₀ ≤ k - N := by omega
    have hk_half : (k : ℝ) / 2 ≤ ((k - N : ℕ) : ℝ) := by
      have hk_ge2N : 2 * N ≤ k := by omega
      have hcast : ((k - N : ℕ) : ℝ) = (k : ℝ) - N := Nat.cast_sub (by omega)
      have hk_real : (2 * N : ℝ) ≤ k := by exact_mod_cast hk_ge2N
      linarith
    have hm_pos : 0 < ((k - N : ℕ) : ℝ) := by
      have : 0 < k - N := by omega
      exact Nat.cast_pos.mpr this
    have hk_pos : (0 : ℝ) < k := by
      have : 0 < k := by omega
      exact Nat.cast_pos.mpr this
    have hbd := hm₀ (k - N) hm_ge
    dsimp [xTail] at hbd
    rw [Nat.sub_add_cancel (by omega : N ≤ k)] at hbd
    change |‖run.x k - xBar‖| ≤ c * |((k - N : ℕ) : ℝ) ^ (-pExp)| at hbd
    rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (Real.rpow_nonneg hm_pos.le _)] at hbd
    have hrpow_le : ((k - N : ℕ) : ℝ) ^ (-pExp) ≤ 2 ^ pExp * (k : ℝ) ^ (-pExp) := by
      rw [Real.rpow_neg hm_pos.le, Real.rpow_neg hk_pos.le]
      have h1 : ((k : ℝ) / 2) ^ pExp ≤ ((k - N : ℕ) : ℝ) ^ pExp :=
        Real.rpow_le_rpow (by positivity) hk_half hpExp.le
      have h2 : (((k - N : ℕ) : ℝ) ^ pExp)⁻¹ ≤ (((k : ℝ) / 2) ^ pExp)⁻¹ :=
        inv_anti₀ (Real.rpow_pos_of_pos (by positivity) pExp) h1
      have h3 : ((k : ℝ) / 2) ^ pExp = (k : ℝ) ^ pExp / 2 ^ pExp :=
        Real.div_rpow hk_pos.le zero_le_two pExp
      rw [h3, inv_div] at h2
      linarith [show (2 : ℝ) ^ pExp / (k : ℝ) ^ pExp = 2 ^ pExp * ((k : ℝ) ^ pExp)⁻¹ by ring]
    change |‖run.x k - xBar‖| ≤ max c 0 * 2 ^ pExp * |(k : ℝ) ^ (-pExp)|
    rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (Real.rpow_nonneg hk_pos.le _)]
    calc ‖run.x k - xBar‖ ≤ c * ((k - N : ℕ) : ℝ) ^ (-pExp) := hbd
      _ ≤ max c 0 * ((k - N : ℕ) : ℝ) ^ (-pExp) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hm_pos.le _)
      _ ≤ max c 0 * (2 ^ pExp * (k : ℝ) ^ (-pExp)) :=
          mul_le_mul_of_nonneg_left hrpow_le (le_max_right _ _)
      _ = (max c 0 * 2 ^ pExp) * (k : ℝ) ^ (-pExp) := by ring
  obtain ⟨L_loc, hL_loc, hLip_loc⟩ :=
    p.hf.2 (Metric.closedBall xBar 1) (isCompact_closedBall xBar 1)
  have htr := rates_of_lipschitz_gradient_at_stationary hL_loc zero_lt_one
    (fun z _ ↦ p.hf.differentiable z)
    (fun u hu v hv ↦ hLip_loc u (Metric.mem_closedBall.mpr (Metric.mem_ball.mp hu).le)
      v (Metric.mem_closedBall.mpr (Metric.mem_ball.mp hv).le))
    hgrad_stat hx hf_ge hlin_shift hpoly_shift
  exact ⟨hx, htr.1, htr.2⟩

end DFBKLConvergence

/-! ### 5. Non-vacuous benchmark instantiation on the quartic objective -/

section DFBBenchmark

/-- Valid `DFBParams` configuration on the separating non-globally-Lipschitz `C^{1,1}` quartic
objective `z ↦ (1 / 4) * ‖z‖ ^ 4` using `forwardFiniteDiff`. -/
noncomputable def quarticNorm_dfbParams_forward {n : ℕ} (hn : 0 < n)
    (x₀ : EuclideanSpace ℝ (Fin n)) : DFBParams n where
  f := fun z ↦ (1 / 4 : ℝ) * ‖z‖ ^ 4
  hf := (quarticNorm_isC11_not_isC11With hn).1
  G := forwardFiniteDiff (fun z ↦ (1 / 4 : ℝ) * ‖z‖ ^ 4)
  hG := isLocalGradApprox_forwardFiniteDiff (quarticNorm_isC11_not_isC11With hn).1
  x₀ := x₀
  δ₀ := 1
  hδ₀ := zero_lt_one
  C₀ := 1
  hC₀ := zero_lt_one
  θ := 1 / 2
  hθ := ⟨by norm_num, by norm_num⟩
  μ := 3
  hμ := by norm_num
  η := 2
  hη := by norm_num
  β := 1 / 4
  hβ := ⟨by norm_num, by norm_num⟩
  γ := 1 / 2
  hγ := ⟨by norm_num, by norm_num⟩
  τBar := 1
  hτBar := zero_lt_one
  tMin₀ := 1 / 2
  htMin₀ := ⟨by norm_num, by norm_num⟩
  ν k := (1 / 2 : ℝ) ^ (k + 1)
  hν_nn k := by positivity
  hν_lim := by
    have hpow : Filter.Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) Filter.atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hlim : Filter.Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ))
        Filter.atTop (𝓝 0) := by
      simpa [zero_mul] using hpow.mul_const (1 / 2 : ℝ)
    simpa [pow_succ] using hlim

/-- Canonical `DFBRun` for `quarticNorm_dfbParams_forward`. -/
noncomputable def quarticNorm_dfbRun_forward {n : ℕ} (hn : 0 < n)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    DFBRun (quarticNorm_dfbParams_forward hn x₀) :=
  dfbRun (quarticNorm_dfbParams_forward hn x₀)

end DFBBenchmark

end Papers.arxiv_2311_16850
