module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dionis Totsila, Konstantinos
   Chatzilygeroudis, Denis Hadjivelichkov, Valerio Modugno, Ioannis Hatzilygeroudis, Dimitrios
   Kanoulas, "End-to-End Stable Imitation Learning via Autonomous Neural Dynamic Policies",
   arXiv:2305.12886 (v1), https://arxiv.org/abs/2305.12886. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import PaperLib.Analysis.ODE.CompactExit
public import PaperLib.Analysis.ODE.LyapunovComparison
public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2305_12886.ProblemFormulation

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Calculus.FDeriv.Norm

/-!
# Lyapunov Stability Analysis of Autonomous Neural Dynamic Policies

This module develops the continuous-time Lyapunov stability, global trajectory existence, and
global exponential convergence theory for Autonomous Neural Dynamic Policies (ANDPs), corresponding
to Section 4 (Theorem 1, `\label{eq:ds_theorem}`, precondition `\label{eq:precond}`) and
Section 5.1 of Totsila et al.,
*"End-to-End Stable Imitation Learning via Autonomous Neural Dynamic Policies"*
(`arXiv:2305.12886v1`).

As documented in `Papers/arxiv-2305.12886/README.md` (`## Formalization Notes`) and proved in
`Papers/arxiv-2305.12886/Counterexamples.lean`, literal pointwise weight positivity `w_i(x) > 0`
without a uniform lower bound on `∑_i w_i(x)` (or weight continuity and bounded `x_nc`) does not
preclude integrable weight decay, nor does positive semidefiniteness (`psd`) suffice.

This module establishes the sharp repaired stability theorems and trajectory existence witnesses:

1. **Uniformly positive weighted dissipation (`andp_exponentially_stable_of_weighted_sum_ge`,
   `andp_asymptotically_stable_of_weighted_sum_ge`,
   `andp_asymptotically_stable_of_simplex_weights`)**: for `0 < N`, `(A_i + A_iᵀ).PosDef`,
   `w_i(x) ≥ 0`, and `∑_i w_i(x) ≥ c > 0` (e.g. `c = 1` for softmax weights), `x_c(t)` converges
   exponentially to `x_c^*` uniformly over arbitrary `x_nc(t)`.
2. **Piecewise-smooth switching and impulsive perturbation stability
   (`andp_piecewise_exponentially_stable`, `andp_impulsive_exponentially_stable`)**: across
   monotone switching schedules (`t = 1s`, Section 5.1 Fig. 3) and finite impulsive state jumps
   (`t = 0s, 5s`, Section 5.1 Fig. 4), ANDP trajectories converge exponentially to `x_c^*`.
3. **Continuous positive weights with bounded `x_nc`
   (`andp_asymptotically_stable_of_continuous_bounded_noncontrollable`,
   `andp_autonomous_asymptotically_stable`)**: under `w_i(x) > 0`, continuity of `w_i`, and
   boundedness of `x_nc(t)` (including autonomous constant `x_nc`), every trajectory is Lyapunov
   stable and converges exponentially to `x_c^*`.
4. **Global ODE trajectory existence (`exists_andpTrajectory_of_contDiff`,
   `exists_andpPiecewiseTrajectory_of_two_modes`,
   `exists_andpImpulsiveTrajectory_of_two_impulses`)**: for `C^1` nonnegative weights and
   `(A_i + A_iᵀ).PosDef`, quadratic Lyapunov trapping (`ODE.exists_globalForwardODESol`) yields
   global forward solutions on `[0, ∞)`, two-mode switching trajectories, and discontinuous
   two-impulse trajectories.

## Main declarations

* `Papers.«arxiv-2305.12886».IsAndpTrajectory`,
  `Papers.«arxiv-2305.12886».IsAndpPiecewiseTrajectory`,
  `Papers.«arxiv-2305.12886».IsImpulsiveAndpTrajectory`,
  `Papers.«arxiv-2305.12886».IsLyapunovStable`,
  `Papers.«arxiv-2305.12886».IsAsymptoticallyStable`,
  `Papers.«arxiv-2305.12886».IsExponentiallyStable`.
* `Papers.«arxiv-2305.12886».exists_pos_inner_toEuclideanCLM`,
  `Papers.«arxiv-2305.12886».andpField_inner_neg_le`,
  `Papers.«arxiv-2305.12886».hasDerivWithinAt_norm_sq_sub_attractor`.
* `Papers.«arxiv-2305.12886».andp_exponentially_stable_of_weighted_sum_ge`,
  `Papers.«arxiv-2305.12886».andp_asymptotically_stable_of_weighted_sum_ge`,
  `Papers.«arxiv-2305.12886».andp_asymptotically_stable_of_simplex_weights`,
  `Papers.«arxiv-2305.12886».andp_piecewise_exponentially_stable`,
  `Papers.«arxiv-2305.12886».andp_impulsive_exponentially_stable`,
  `Papers.«arxiv-2305.12886».andp_asymptotically_stable_of_continuous_bounded_noncontrollable`,
  `Papers.«arxiv-2305.12886».andp_autonomous_asymptotically_stable`.
* `Papers.«arxiv-2305.12886».exists_andpTrajectory_of_contDiff`,
  `Papers.«arxiv-2305.12886».exists_andpPiecewiseTrajectory_of_two_modes`,
  `Papers.«arxiv-2305.12886».exists_andpImpulsiveTrajectory_of_two_impulses`.

## Source correspondence

* Section 4 (`\label{sec:andps}`, Theorem 1 `\label{eq:ds_theorem}`, Eq. `\label{eq:precond}`) and
  Section 5.1 (Figs. 3–4 switching and impulsive perturbations): all declarations in this module.

## Formalization notes

See `Papers/arxiv-2305.12886/README.md` (`## Formalization Notes`, Item 1) for the statement
discrepancy in Theorem 1 of `arXiv:2305.12886v1`.
-/

@[expose] public section

namespace Papers.arxiv_2305_12886

open Filter Metric Set Topology
open scoped InnerProductSpace Matrix RealInnerProductSpace

/-! ### 1. Trajectory and Stability Definitions -/

section StabilityDefs

/-- A controllable-state trajectory `xc : ℝ → EuclideanSpace ℝ (Fin d_c)` follows the ANDP
policy `P` along a non-controllable trajectory `xnc : ℝ → EuclideanSpace ℝ (Fin d_nc)` on
`[0, ∞)` if `xc` has right-hand derivative `P.field (xc t, xnc t)` at every `t ≥ 0`. -/
def IsAndpTrajectory {N d_c d_nc : ℕ} (P : AndpPolicy N d_c d_nc)
    (xc : ℝ → EuclideanSpace ℝ (Fin d_c)) (xnc : ℝ → EuclideanSpace ℝ (Fin d_nc)) : Prop :=
  ContinuousOn xc (Ici (0 : ℝ)) ∧
    ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt xc (P.field (xc t, xnc t)) (Ici t) t

lemma isAndpTrajectory_def {N d_c d_nc : ℕ} (P : AndpPolicy N d_c d_nc)
    (xc : ℝ → EuclideanSpace ℝ (Fin d_c)) (xnc : ℝ → EuclideanSpace ℝ (Fin d_nc)) :
    IsAndpTrajectory P xc xnc =
      (ContinuousOn xc (Ici (0 : ℝ)) ∧
        ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt xc (P.field (xc t, xnc t)) (Ici t) t) := rfl

/-- Any globally differentiable trajectory satisfying `HasDerivAt xc (P.field (xc t, xnc t)) t`
for all `t ≥ 0` is an ANDP trajectory in the sense of `IsAndpTrajectory`. -/
theorem IsAndpTrajectory.of_hasDerivAt {N d_c d_nc : ℕ} {P : AndpPolicy N d_c d_nc}
    {xc : ℝ → EuclideanSpace ℝ (Fin d_c)} {xnc : ℝ → EuclideanSpace ℝ (Fin d_nc)}
    (h : ∀ t ≥ 0, HasDerivAt xc (P.field (xc t, xnc t)) t) :
    IsAndpTrajectory P xc xnc :=
  ⟨fun t ht ↦ (h t ht).continuousAt.continuousWithinAt, fun t ht ↦ (h t ht).hasDerivWithinAt⟩

/-- Every `IsAndpTrajectory` is continuous on `[0, ∞)`. -/
theorem IsAndpTrajectory.continuousOn {N d_c d_nc : ℕ} {P : AndpPolicy N d_c d_nc}
    {xc : ℝ → EuclideanSpace ℝ (Fin d_c)} {xnc : ℝ → EuclideanSpace ℝ (Fin d_nc)}
    (h : IsAndpTrajectory P xc xnc) :
    ContinuousOn xc (Ici (0 : ℝ)) :=
  h.1

/-- Piecewise-smooth ANDP trajectory across an arbitrary switching schedule `sched : ℕ → ℝ`:
`xc` is continuous on `[sched 0, ∞)` and satisfies the ANDP right-derivative equation on each
half-open interval `[sched k, sched (k + 1))`. -/
def IsAndpPiecewiseTrajectory {N d_c d_nc : ℕ} (P : AndpPolicy N d_c d_nc)
    (sched : ℕ → ℝ) (xc : ℝ → EuclideanSpace ℝ (Fin d_c))
    (xnc : ℝ → EuclideanSpace ℝ (Fin d_nc)) : Prop :=
  ContinuousOn xc (Ici (sched 0)) ∧
    ∀ k : ℕ, ∀ s ∈ Ico (sched k) (sched (k + 1)),
      HasDerivWithinAt xc (P.field (xc s, xnc s)) (Ici s) s

/-- Impulsive ANDP trajectory across impulse times `impulses : Fin (m + 1) → ℝ`:
`xc` is continuous and right-differentiable along `P.field` on each inter-impulse interval
`[impulses k, impulses (k + 1))` and on `[impulses (Fin.last m), ∞)`, allowing discontinuous state
jumps at every impulse time `impulses k`. -/
def IsImpulsiveAndpTrajectory {N d_c d_nc m : ℕ} (P : AndpPolicy N d_c d_nc)
    (impulses : Fin (m + 1) → ℝ) (xc : ℝ → EuclideanSpace ℝ (Fin d_c))
    (xnc : ℝ → EuclideanSpace ℝ (Fin d_nc)) : Prop :=
  (∀ k : Fin m,
    ContinuousOn xc (Ico (impulses k.castSucc) (impulses k.succ)) ∧
      ∀ s ∈ Ico (impulses k.castSucc) (impulses k.succ),
        HasDerivWithinAt xc (P.field (xc s, xnc s)) (Ici s) s) ∧
    ContinuousOn xc (Ici (impulses (Fin.last m))) ∧
    ∀ s ∈ Ici (impulses (Fin.last m)),
      HasDerivWithinAt xc (P.field (xc s, xnc s)) (Ici s) s

lemma isImpulsiveAndpTrajectory_def {N d_c d_nc m : ℕ} (P : AndpPolicy N d_c d_nc)
    (impulses : Fin (m + 1) → ℝ) (xc : ℝ → EuclideanSpace ℝ (Fin d_c))
    (xnc : ℝ → EuclideanSpace ℝ (Fin d_nc)) :
    IsImpulsiveAndpTrajectory P impulses xc xnc =
      ((∀ k : Fin m,
        ContinuousOn xc (Ico (impulses k.castSucc) (impulses k.succ)) ∧
          ∀ s ∈ Ico (impulses k.castSucc) (impulses k.succ),
            HasDerivWithinAt xc (P.field (xc s, xnc s)) (Ici s) s) ∧
        ContinuousOn xc (Ici (impulses (Fin.last m))) ∧
        ∀ s ∈ Ici (impulses (Fin.last m)),
          HasDerivWithinAt xc (P.field (xc s, xnc s)) (Ici s) s) := rfl

/-- Classical Lyapunov stability of an equilibrium `xStar` with respect to a trajectory family
`Traj`: for every `ε > 0`, there exists `δ > 0` such that `‖xc 0 - xStar‖ < δ` implies
`‖xc t - xStar‖ < ε` for all `t ≥ 0`. -/
def IsLyapunovStable {d_c : ℕ} (xStar : EuclideanSpace ℝ (Fin d_c))
    (Traj : (ℝ → EuclideanSpace ℝ (Fin d_c)) → Prop) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ xc, Traj xc → ‖xc 0 - xStar‖ < δ → ∀ t ≥ 0, ‖xc t - xStar‖ < ε

/-- Global asymptotic stability of `xStar` for a trajectory family `Traj`: `xStar` is Lyapunov
stable and every trajectory `xc` in `Traj` converges to `xStar` as `t → +∞`. -/
def IsAsymptoticallyStable {d_c : ℕ} (xStar : EuclideanSpace ℝ (Fin d_c))
    (Traj : (ℝ → EuclideanSpace ℝ (Fin d_c)) → Prop) : Prop :=
  IsLyapunovStable xStar Traj ∧ ∀ xc, Traj xc → Tendsto xc atTop (𝓝 xStar)

/-- Global exponential stability of `xStar` at rate `rate > 0`: every trajectory `xc` in `Traj`
satisfies `‖xc t - xStar‖ ≤ exp (-rate * t) * ‖xc 0 - xStar‖` for all `t ≥ 0`. -/
def IsExponentiallyStable {d_c : ℕ} (xStar : EuclideanSpace ℝ (Fin d_c)) (rate : ℝ)
    (Traj : (ℝ → EuclideanSpace ℝ (Fin d_c)) → Prop) : Prop :=
  0 < rate ∧ ∀ xc, Traj xc → ∀ t ≥ 0, ‖xc t - xStar‖ ≤ Real.exp (-rate * t) * ‖xc 0 - xStar‖

private lemma tendsto_norm_sub_attractor_of_exp_bound {d_c : ℕ}
    {xc : ℝ → EuclideanSpace ℝ (Fin d_c)} {xStar : EuclideanSpace ℝ (Fin d_c)}
    (a : ℝ) {rate : ℝ} (hrate : 0 < rate)
    (hbound : ∀ t ≥ a, ‖xc t - xStar‖ ≤ Real.exp (-rate * (t - a)) * ‖xc a - xStar‖) :
    Tendsto xc atTop (𝓝 xStar) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-rate * (t - a))) atTop (𝓝 0) := by
    simpa only [neg_mul, Function.comp_def, sub_eq_add_neg, id_eq] using
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
        ((tendsto_atTop_add_const_right atTop (-a) tendsto_id).const_mul_atTop hrate))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [zero_mul] using hexp.mul_const ‖xc a - xStar‖)
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [eventually_ge_atTop a] with t ht
  exact hbound t ht

/-- Global exponential stability implies global asymptotic stability. -/
theorem IsExponentiallyStable.isAsymptoticallyStable {d_c : ℕ}
    {xStar : EuclideanSpace ℝ (Fin d_c)} {rate : ℝ}
    {Traj : (ℝ → EuclideanSpace ℝ (Fin d_c)) → Prop}
    (hexp : IsExponentiallyStable xStar rate Traj) :
    IsAsymptoticallyStable xStar Traj := by
  refine ⟨fun ε hε ↦ ⟨ε, hε, fun xc hxc hδ t ht ↦ ?_⟩,
    fun xc hxc ↦ tendsto_norm_sub_attractor_of_exp_bound 0 hexp.1 (by simpa using hexp.2 xc hxc)⟩
  have hexp_le : Real.exp (-rate * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hexp.1])
  calc ‖xc t - xStar‖ ≤ Real.exp (-rate * t) * ‖xc 0 - xStar‖ := hexp.2 xc hxc t ht
    _ ≤ 1 * ‖xc 0 - xStar‖ := mul_le_mul_of_nonneg_right hexp_le (norm_nonneg _)
    _ < ε := by simpa using hδ

end StabilityDefs

/-! ### 2. Spectral Coercivity and Quadratic Lyapunov Dissipation -/

section SpectralCoercivity

/-- Every real positive-definite matrix `M : Matrix (Fin d) (Fin d) ℝ` satisfies a uniform
quadratic lower bound
`μ * ‖v‖ ^ 2 ≤ ⟪v, Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) M v⟫_ℝ` for some `μ > 0`. -/
theorem exists_pos_inner_toEuclideanCLM {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosDef) :
    ∃ μ > 0, ∀ v : EuclideanSpace ℝ (Fin d),
      μ * ‖v‖ ^ 2 ≤ ⟪v, Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) M v⟫_ℝ := by
  cases d with
  | zero =>
      refine ⟨1, zero_lt_one, fun v ↦ ?_⟩
      simp [Subsingleton.elim v 0]
  | succ k =>
      let hHerm : M.IsHermitian := hM.1
      let ev : Fin (k + 1) → ℝ := hHerm.eigenvalues
      let b := hHerm.eigenvectorBasis
      have hev_pos : ∀ i : Fin (k + 1), 0 < ev i := fun i ↦ by
        have hne : (b i).ofLp ≠ 0 :=
          fun h ↦ b.orthonormal.ne_zero i (WithLp.ofLp_injective 2 h)
        have hpos : 0 < (b i).ofLp ⬝ᵥ (M *ᵥ (b i).ofLp) := hM.dotProduct_mulVec_pos hne
        have heig : ev i = (b i).ofLp ⬝ᵥ (M *ᵥ (b i).ofLp) := by
          simpa [ev, b, star_trivial] using hHerm.eigenvalues_eq i
        linarith
      let μ := Finset.univ.inf' Finset.univ_nonempty ev
      refine ⟨μ, (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hev_pos i, fun v ↦ ?_⟩
      have hbi : ∀ i : Fin (k + 1),
          Matrix.toEuclideanCLM (n := Fin (k + 1)) (𝕜 := ℝ) M (b i) = ev i • b i := fun i ↦
        WithLp.ofLp_injective 2 <| by
          simpa [Matrix.ofLp_toEuclideanCLM, ev, b] using hHerm.mulVec_eigenvectorBasis i
      have hMv : Matrix.toEuclideanCLM (n := Fin (k + 1)) (𝕜 := ℝ) M v =
          ∑ i : Fin (k + 1), (ev i * b.repr v i) • b i := by
        conv_lhs => rw [← b.repr.symm_apply_apply v, ← b.sum_repr_symm (b.repr v)]
        rw [map_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, hbi i, smul_smul, mul_comm]
      have hquad : ⟪v, Matrix.toEuclideanCLM (n := Fin (k + 1)) (𝕜 := ℝ) M v⟫_ℝ =
          ∑ i : Fin (k + 1), ev i * (b.repr v i) ^ 2 := by
        rw [hMv, inner_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [inner_smul_right, real_inner_comm, OrthonormalBasis.repr_apply_apply]; ring
      have hnorm : ‖v‖ ^ 2 = ∑ i : Fin (k + 1), (b.repr v i) ^ 2 := by
        rw [← b.repr.norm_map v, EuclideanSpace.real_norm_sq_eq]
      rw [hquad, hnorm, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_right (Finset.inf'_le ev (Finset.mem_univ i)) (sq_nonneg _)

/-- Exact quadratic Lyapunov dissipation identity and lower bound for the ANDP field: if each
symmetric part `A_i + A_iᵀ` is positive definite with coercivity constant `2 * α_i > 0` and
`w_i(x) ≥ 0`, then
`⟪x.1 - P.attractor, P.field x⟫_ℝ ≤ -(∑ i, α_i * w_i(x)) * ‖x.1 - P.attractor‖ ^ 2`. -/
theorem andpField_inner_neg_le {N d_c d_nc : ℕ} (P : AndpPolicy N d_c d_nc)
    (α : Fin N → ℝ)
    (hα : ∀ (i : Fin N) (v : EuclideanSpace ℝ (Fin d_c)),
      2 * α i * ‖v‖ ^ 2 ≤
        ⟪v, Matrix.toEuclideanCLM (n := Fin d_c) (𝕜 := ℝ) (P.matrices i + (P.matrices i)ᵀ) v⟫_ℝ)
    {x : StateSplit d_c d_nc} (hw : ∀ i : Fin N, 0 ≤ P.weights i x) :
    ⟪x.1 - P.attractor, P.field x⟫_ℝ ≤
      -(∑ i : Fin N, α i * P.weights i x) * ‖x.1 - P.attractor‖ ^ 2 := by
  let e : EuclideanSpace ℝ (Fin d_c) := x.1 - P.attractor
  change ⟪e, P.field x⟫_ℝ ≤ -(∑ i : Fin N, α i * P.weights i x) * ‖e‖ ^ 2
  have he : P.attractor - x.1 = -e := by simp [e]
  have hid : ⟪e, P.field x⟫_ℝ =
      -∑ i : Fin N, P.weights i x *
        ⟪e, Matrix.toEuclideanCLM (n := Fin d_c) (𝕜 := ℝ) (P.matrices i) e⟫_ℝ := by
    rw [P.field_def, inner_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [he, map_neg, smul_neg, inner_neg_right, inner_smul_right]
  rw [hid, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun i _ ↦ neg_le_neg ?_
  have htwo := two_mul_inner_toEuclideanCLM (P.matrices i) e
  have hi : α i * ‖e‖ ^ 2 ≤
      ⟪e, Matrix.toEuclideanCLM (n := Fin d_c) (𝕜 := ℝ) (P.matrices i) e⟫_ℝ := by
    linarith [hα i e]
  calc α i * P.weights i x * ‖e‖ ^ 2
      = P.weights i x * (α i * ‖e‖ ^ 2) := by ring
    _ ≤ P.weights i x * ⟪e, Matrix.toEuclideanCLM (n := Fin d_c) (𝕜 := ℝ) (P.matrices i) e⟫_ℝ :=
        mul_le_mul_of_nonneg_left hi (hw i)

private lemma andpField_inner_nonpos {N d_c d_nc : ℕ} (P : AndpPolicy N d_c d_nc)
    (hA : ∀ i : Fin N, (P.matrices i + (P.matrices i)ᵀ).PosDef)
    (hw_nonneg : ∀ (i : Fin N) (x : StateSplit d_c d_nc), 0 ≤ P.weights i x)
    (x : StateSplit d_c d_nc) :
    ⟪x.1 - P.attractor, P.field x⟫_ℝ ≤ 0 := by
  choose μ hμ_pos hμ_le using fun i ↦ exists_pos_inner_toEuclideanCLM (hA i)
  have hdiss := andpField_inner_neg_le P (fun i ↦ μ i / 2)
    (fun i v ↦ by simpa [mul_div_cancel₀ _ (two_ne_zero' ℝ)] using hμ_le i v)
    (fun i ↦ hw_nonneg i x)
  have hsum_nn : 0 ≤ ∑ i : Fin N, (μ i / 2) * P.weights i x :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (div_pos (hμ_pos i) zero_lt_two).le (hw_nonneg i x)
  nlinarith [mul_nonneg hsum_nn (sq_nonneg ‖x.1 - P.attractor‖)]

private lemma exists_rate_andpField_le_of_weighted_sum_ge {N d_c d_nc : ℕ} (hN : 0 < N)
    (P : AndpPolicy N d_c d_nc)
    (hA : ∀ i : Fin N, (P.matrices i + (P.matrices i)ᵀ).PosDef)
    (hw_nonneg : ∀ (i : Fin N) (x : StateSplit d_c d_nc), 0 ≤ P.weights i x)
    {c : ℝ} (hc : 0 < c) (hw_sum : ∀ x : StateSplit d_c d_nc, c ≤ ∑ i : Fin N, P.weights i x) :
    ∃ rate > 0, ∀ x : StateSplit d_c d_nc,
      2 * ⟪x.1 - P.attractor, P.field x⟫_ℝ ≤ -(2 * rate) * ‖x.1 - P.attractor‖ ^ 2 := by
  choose μ hμ_pos hμ_le using fun i ↦ exists_pos_inner_toEuclideanCLM (hA i)
  let hNne : Finset.Nonempty (Finset.univ : Finset (Fin N)) := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  let μMin : ℝ := Finset.univ.inf' hNne μ
  have hμMin_pos : 0 < μMin := (Finset.lt_inf'_iff hNne).mpr fun i _ ↦ hμ_pos i
  refine ⟨c * μMin / 2, by positivity, fun x ↦ ?_⟩
  have hdiss := andpField_inner_neg_le P (fun i ↦ μ i / 2)
    (fun i v ↦ by simpa [mul_div_cancel₀ _ (two_ne_zero' ℝ)] using hμ_le i v)
    (fun i ↦ hw_nonneg i x)
  have hsum_le : c * (μMin / 2) ≤ ∑ i : Fin N, (μ i / 2) * P.weights i x := by
    calc c * (μMin / 2) ≤ (∑ i : Fin N, P.weights i x) * (μMin / 2) :=
          mul_le_mul_of_nonneg_right (hw_sum x) (div_nonneg hμMin_pos.le zero_le_two)
      _ = ∑ i : Fin N, (μMin / 2) * P.weights i x := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      _ ≤ ∑ i : Fin N, (μ i / 2) * P.weights i x :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (Finset.inf'_le μ (Finset.mem_univ i)) zero_le_two)
            (hw_nonneg i x)
  rw [show 2 * (c * μMin / 2) = c * μMin by ring]
  nlinarith

/-- Derivative of the quadratic Lyapunov function `V(t) = ‖xc t - P.attractor‖ ^ 2` along any
pointwise right-differentiable ANDP step. -/
theorem hasDerivWithinAt_norm_sq_sub_attractor {N d_c d_nc : ℕ} (P : AndpPolicy N d_c d_nc)
    {xc : ℝ → EuclideanSpace ℝ (Fin d_c)} {xnc : ℝ → EuclideanSpace ℝ (Fin d_nc)} {s : ℝ}
    (hs : HasDerivWithinAt xc (P.field (xc s, xnc s)) (Ici s) s) :
    HasDerivWithinAt (fun u ↦ ‖xc u - P.attractor‖ ^ 2)
      (2 * ⟪xc s - P.attractor, P.field (xc s, xnc s)⟫_ℝ) (Ici s) s :=
  ODE.hasDerivWithinAt_norm_sq (hs.sub_const P.attractor)

private lemma norm_sub_attractor_le_exp_of_deriv_Ici {N d_c d_nc : ℕ}
    (P : AndpPolicy N d_c d_nc) {xc : ℝ → EuclideanSpace ℝ (Fin d_c)}
    {xnc : ℝ → EuclideanSpace ℝ (Fin d_nc)} {a : ℝ}
    (hcont : ContinuousOn xc (Ici a))
    (hderiv : ∀ s ∈ Ici a, HasDerivWithinAt xc (P.field (xc s, xnc s)) (Ici s) s)
    (rate : ℝ)
    (hdec : ∀ s ≥ a,
      2 * ⟪xc s - P.attractor, P.field (xc s, xnc s)⟫_ℝ ≤
        -(2 * rate) * ‖xc s - P.attractor‖ ^ 2)
    {t : ℝ} (ht : a ≤ t) :
    ‖xc t - P.attractor‖ ≤ Real.exp (-rate * (t - a)) * ‖xc a - P.attractor‖ := by
  have hV_le := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul
    ((hcont.sub continuousOn_const).norm.pow 2)
    (fun s hs ↦ hasDerivWithinAt_norm_sq_sub_attractor P (hderiv s hs)) hdec ht
  refine le_of_sq_le_sq ?_ (by positivity)
  have hexp_sq : (Real.exp (-rate * (t - a)) * ‖xc a - P.attractor‖) ^ 2 =
      ‖xc a - P.attractor‖ ^ 2 * Real.exp (-(2 * rate) * (t - a)) := by
    rw [mul_pow, ← Real.exp_nat_mul]; ring_nf
  exact hV_le.trans_eq hexp_sq.symm

private lemma norm_sub_attractor_le_exp_of_deriv {N d_c d_nc : ℕ} (P : AndpPolicy N d_c d_nc)
    {xc : ℝ → EuclideanSpace ℝ (Fin d_c)} {xnc : ℝ → EuclideanSpace ℝ (Fin d_nc)}
    (hxc : IsAndpTrajectory P xc xnc) (rate : ℝ)
    (hdec : ∀ s ≥ 0,
      2 * ⟪xc s - P.attractor, P.field (xc s, xnc s)⟫_ℝ ≤ -(2 * rate) * ‖xc s - P.attractor‖ ^ 2)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖xc t - P.attractor‖ ≤ Real.exp (-rate * t) * ‖xc 0 - P.attractor‖ := by
  simpa using norm_sub_attractor_le_exp_of_deriv_Ici P hxc.1 hxc.2 rate hdec ht

end SpectralCoercivity

/-! ### 3. Repaired Global Exponential and Asymptotic Stability Theorems -/

section RepairedTheorems

/-- **Repaired Theorem 1 (Uniformly Lower-Bounded Weighted Dissipation)**:
Let `P` be an ANDP with `0 < N` elementary systems whose symmetric parts `A_i + A_iᵀ` are
positive definite. If the weights `w_i(x)` are nonnegative and their sum is uniformly bounded
below by `c > 0` across `ℝ^{d_c} × ℝ^{d_nc}`, then `P` is globally exponentially stable to
`P.attractor` uniformly over every (possibly time-varying, discontinuous, or unbounded)
non-controllable trajectory `xnc`. -/
theorem andp_exponentially_stable_of_weighted_sum_ge {N d_c d_nc : ℕ} (hN : 0 < N)
    (P : AndpPolicy N d_c d_nc)
    (hA : ∀ i : Fin N, (P.matrices i + (P.matrices i)ᵀ).PosDef)
    (hw_nonneg : ∀ (i : Fin N) (x : StateSplit d_c d_nc), 0 ≤ P.weights i x)
    {c : ℝ} (hc : 0 < c) (hw_sum : ∀ x : StateSplit d_c d_nc, c ≤ ∑ i : Fin N, P.weights i x) :
    ∃ rate > 0, ∀ xnc : ℝ → EuclideanSpace ℝ (Fin d_nc),
      IsExponentiallyStable P.attractor rate (IsAndpTrajectory P · xnc) := by
  obtain ⟨rate, hrate_pos, hdec⟩ :=
    exists_rate_andpField_le_of_weighted_sum_ge hN P hA hw_nonneg hc hw_sum
  exact ⟨rate, hrate_pos, fun xnc ↦ ⟨hrate_pos, fun xc hxc t ht ↦
    norm_sub_attractor_le_exp_of_deriv P hxc rate (fun s _ ↦ hdec (xc s, xnc s)) ht⟩⟩

/-- **Repaired Theorem 1 (Asymptotic Stability Corollary under Uniformly Positive Weight Sum)**:
under the hypotheses of `andp_exponentially_stable_of_weighted_sum_ge`, `P.attractor` is globally
asymptotically stable for `IsAndpTrajectory P · xnc` for every non-controllable trajectory `xnc`.
-/
theorem andp_asymptotically_stable_of_weighted_sum_ge {N d_c d_nc : ℕ} (hN : 0 < N)
    (P : AndpPolicy N d_c d_nc)
    (hA : ∀ i : Fin N, (P.matrices i + (P.matrices i)ᵀ).PosDef)
    (hw_nonneg : ∀ (i : Fin N) (x : StateSplit d_c d_nc), 0 ≤ P.weights i x)
    {c : ℝ} (hc : 0 < c) (hw_sum : ∀ x : StateSplit d_c d_nc, c ≤ ∑ i : Fin N, P.weights i x)
    (xnc : ℝ → EuclideanSpace ℝ (Fin d_nc)) :
    IsAsymptoticallyStable P.attractor (IsAndpTrajectory P · xnc) := by
  obtain ⟨_, _, hrate⟩ :=
    andp_exponentially_stable_of_weighted_sum_ge hN P hA hw_nonneg hc hw_sum
  exact (hrate xnc).isAsymptoticallyStable

/-- **Probability-Simplex / Softmax Specialization**: whenever `0 < N`, `(P.matrices i +
(P.matrices i)ᵀ).PosDef`, and the weights `x ↦ (fun i ↦ P.weights i x)` lie on the probability
simplex `Finset.univ.IsSimplexWeightOn` (e.g., produced by a softmax output layer), `P` is
globally asymptotically (and exponentially) stable to `P.attractor` for every non-controllable
trajectory `xnc`. -/
theorem andp_asymptotically_stable_of_simplex_weights {N d_c d_nc : ℕ} (hN : 0 < N)
    (P : AndpPolicy N d_c d_nc)
    (hA : ∀ i : Fin N, (P.matrices i + (P.matrices i)ᵀ).PosDef)
    (hw : ∀ x : StateSplit d_c d_nc, Finset.univ.IsSimplexWeightOn (fun i ↦ P.weights i x))
    (xnc : ℝ → EuclideanSpace ℝ (Fin d_nc)) :
    IsAsymptoticallyStable P.attractor (IsAndpTrajectory P · xnc) :=
  andp_asymptotically_stable_of_weighted_sum_ge hN P hA
    (fun i x ↦ (hw x).1 i (Finset.mem_univ i)) zero_lt_one (fun x ↦ (hw x).2.ge) xnc

/-- **Piecewise-Smooth Switching Stability**: across any monotone switching schedule
`sched : ℕ → ℝ` with `sched 0 = 0` and `Tendsto sched atTop atTop` (modeling discrete switches in
the non-controllable state `xnc`, such as switching task images mid-trajectory), every
piecewise-smooth ANDP trajectory satisfies
`‖xc t - P.attractor‖ ≤ exp (-rate * t) * ‖xc 0 - P.attractor‖` and converges to `P.attractor`. -/
theorem andp_piecewise_exponentially_stable {N d_c d_nc : ℕ} (hN : 0 < N)
    (P : AndpPolicy N d_c d_nc)
    (hA : ∀ i : Fin N, (P.matrices i + (P.matrices i)ᵀ).PosDef)
    (hw_nonneg : ∀ (i : Fin N) (x : StateSplit d_c d_nc), 0 ≤ P.weights i x)
    {c : ℝ} (hc : 0 < c) (hw_sum : ∀ x : StateSplit d_c d_nc, c ≤ ∑ i : Fin N, P.weights i x) :
    ∃ rate > 0, ∀ (sched : ℕ → ℝ), Monotone sched → Tendsto sched atTop atTop → sched 0 = 0 →
      ∀ (xnc : ℝ → EuclideanSpace ℝ (Fin d_nc)) (xc : ℝ → EuclideanSpace ℝ (Fin d_c)),
        IsAndpPiecewiseTrajectory P sched xc xnc →
        (∀ t ≥ 0, ‖xc t - P.attractor‖ ≤ Real.exp (-rate * t) * ‖xc 0 - P.attractor‖) ∧
          Tendsto xc atTop (𝓝 P.attractor) := by
  obtain ⟨rate, hrate_pos, hdec_pt⟩ :=
    exists_rate_andpField_le_of_weighted_sum_ge hN P hA hw_nonneg hc hw_sum
  refine ⟨rate, hrate_pos, fun sched hmono htop h0 xnc xc hxc ↦ ?_⟩
  have hV_cont : ContinuousOn (fun u ↦ ‖xc u - P.attractor‖ ^ 2) (Ici (0 : ℝ)) :=
    ((by simpa [h0] using hxc.1 : ContinuousOn xc (Ici 0)).sub continuousOn_const).norm.pow 2
  have hbound : ∀ t ≥ 0, ‖xc t - P.attractor‖ ≤ Real.exp (-rate * t) * ‖xc 0 - P.attractor‖ := by
    intro t ht
    have hV_le := ODE.piecewise_le_mul_exp_of_hasDerivWithinAt hmono htop h0 hV_cont
      (fun k s hs ↦ hasDerivWithinAt_norm_sq_sub_attractor P (hxc.2 k s hs))
      (fun _ s _ ↦ hdec_pt (xc s, xnc s)) ht
    rw [sub_zero] at hV_le
    refine le_of_sq_le_sq ?_ (by positivity)
    have hexp_sq : (Real.exp (-rate * t) * ‖xc 0 - P.attractor‖) ^ 2 =
        ‖xc 0 - P.attractor‖ ^ 2 * Real.exp (-(2 * rate * t)) := by
      rw [mul_pow, ← Real.exp_nat_mul]; ring_nf
    exact hV_le.trans_eq hexp_sq.symm
  exact ⟨hbound, tendsto_norm_sub_attractor_of_exp_bound 0 hrate_pos (by simpa using hbound)⟩

/-- **Impulsive External Force-Perturbation Stability**: across any finite sequence of external
impulsive perturbations at times `impulses : Fin (m + 1) → ℝ` (such as `t = 0s` and `t = 5s` in
Section 5.1, Fig. 4), every impulsive ANDP trajectory decays exponentially after the final impulse
`impulses (Fin.last m)` and converges globally to `P.attractor`. -/
theorem andp_impulsive_exponentially_stable {N d_c d_nc : ℕ} (hN : 0 < N)
    (P : AndpPolicy N d_c d_nc)
    (hA : ∀ i : Fin N, (P.matrices i + (P.matrices i)ᵀ).PosDef)
    (hw_nonneg : ∀ (i : Fin N) (x : StateSplit d_c d_nc), 0 ≤ P.weights i x)
    {c : ℝ} (hc : 0 < c) (hw_sum : ∀ x : StateSplit d_c d_nc, c ≤ ∑ i : Fin N, P.weights i x) :
    ∃ rate > 0, ∀ (m : ℕ) (impulses : Fin (m + 1) → ℝ)
      (xnc : ℝ → EuclideanSpace ℝ (Fin d_nc)) (xc : ℝ → EuclideanSpace ℝ (Fin d_c)),
      IsImpulsiveAndpTrajectory P impulses xc xnc →
      (∀ t ≥ impulses (Fin.last m),
        ‖xc t - P.attractor‖ ≤
          Real.exp (-rate * (t - impulses (Fin.last m))) *
            ‖xc (impulses (Fin.last m)) - P.attractor‖) ∧
        Tendsto xc atTop (𝓝 P.attractor) := by
  obtain ⟨rate, hrate_pos, hdec⟩ :=
    exists_rate_andpField_le_of_weighted_sum_ge hN P hA hw_nonneg hc hw_sum
  refine ⟨rate, hrate_pos, fun m impulses xnc xc hxc ↦ ?_⟩
  have hbound : ∀ t ≥ impulses (Fin.last m),
      ‖xc t - P.attractor‖ ≤
        Real.exp (-rate * (t - impulses (Fin.last m))) *
          ‖xc (impulses (Fin.last m)) - P.attractor‖ :=
    fun _ ht ↦ norm_sub_attractor_le_exp_of_deriv_Ici P hxc.2.1 hxc.2.2 rate
      (fun s _ ↦ hdec (xc s, xnc s)) ht
  exact ⟨hbound, tendsto_norm_sub_attractor_of_exp_bound (impulses (Fin.last m)) hrate_pos hbound⟩

/-- **Repaired Theorem 1 (Pointwise Positive Continuous Weights with Bounded Non-Controllable
State)**: under the paper's exact pointwise positivity condition `∀ i x, 0 < P.weights i x`
together with continuity of `P.weights` and boundedness of `xnc` on `[0, ∞)`, every trajectory
is Lyapunov stable (with `‖xc t - P.attractor‖ ≤ ‖xc 0 - P.attractor‖`) and converges
exponentially to `P.attractor`. -/
theorem andp_asymptotically_stable_of_continuous_bounded_noncontrollable {N d_c d_nc : ℕ}
    (hN : 0 < N) (P : AndpPolicy N d_c d_nc)
    (hA : ∀ i : Fin N, (P.matrices i + (P.matrices i)ᵀ).PosDef)
    (hw_cont : ∀ i : Fin N, Continuous (P.weights i))
    (hw_pos : ∀ (i : Fin N) (x : StateSplit d_c d_nc), 0 < P.weights i x)
    (xnc : ℝ → EuclideanSpace ℝ (Fin d_nc))
    (hxnc_bdd : Bornology.IsBounded (range fun t : Ici (0 : ℝ) ↦ xnc t)) :
    IsAsymptoticallyStable P.attractor (IsAndpTrajectory P · xnc) := by
  choose μ hμ_pos hμ_le using fun i ↦ exists_pos_inner_toEuclideanCLM (hA i)
  let i₀ : Fin N := ⟨0, hN⟩
  have hmono_traj : ∀ xc, IsAndpTrajectory P xc xnc →
      ∀ t ≥ 0, ‖xc t - P.attractor‖ ≤ ‖xc 0 - P.attractor‖ := fun xc hxc t ht ↦ by
    simpa using norm_sub_attractor_le_exp_of_deriv P hxc 0 (fun s _ ↦ by
      have hnp := andpField_inner_nonpos P hA (fun i x ↦ (hw_pos i x).le) (xc s, xnc s)
      dsimp only at hnp; linarith) ht
  refine ⟨fun ε hε ↦ ⟨ε, hε, fun xc hxc hδ t ht ↦ (hmono_traj xc hxc t ht).trans_lt hδ⟩,
    fun xc hxc ↦ ?_⟩
  let K₁ : Set (EuclideanSpace ℝ (Fin d_c)) := closedBall P.attractor ‖xc 0 - P.attractor‖
  let K₂ : Set (EuclideanSpace ℝ (Fin d_nc)) := closure (range fun t : Ici (0 : ℝ) ↦ xnc t)
  have hK_ne : (K₁ ×ˢ K₂).Nonempty :=
    ⟨(P.attractor, xnc 0), mem_closedBall_self (norm_nonneg _),
      subset_closure ⟨⟨0, le_rfl⟩, rfl⟩⟩
  obtain ⟨xmin, _, hxmin_min⟩ :=
    ((isCompact_closedBall _ _).prod hxnc_bdd.isCompact_closure).exists_isMinOn
      hK_ne (hw_cont i₀).continuousOn
  let rate : ℝ := P.weights i₀ xmin * μ i₀ / 2
  have hrate_pos : 0 < rate := div_pos (mul_pos (hw_pos i₀ xmin) (hμ_pos i₀)) zero_lt_two
  have hdec : ∀ s ≥ 0,
      2 * ⟪xc s - P.attractor, P.field (xc s, xnc s)⟫_ℝ ≤
        -(2 * rate) * ‖xc s - P.attractor‖ ^ 2 := by
    intro s hs
    have hw_s : P.weights i₀ xmin ≤ P.weights i₀ (xc s, xnc s) := hxmin_min
      ⟨by simpa [K₁, mem_closedBall, dist_eq_norm] using hmono_traj xc hxc s hs,
        subset_closure ⟨⟨s, hs⟩, rfl⟩⟩
    have hdiss := andpField_inner_neg_le P (fun i ↦ μ i / 2)
      (fun i v ↦ by simpa [mul_div_cancel₀ _ (two_ne_zero' ℝ)] using hμ_le i v)
      (fun i ↦ (hw_pos i (xc s, xnc s)).le)
    have hsingle : rate ≤ ∑ i : Fin N, (μ i / 2) * P.weights i (xc s, xnc s) := by
      calc rate = (μ i₀ / 2) * P.weights i₀ xmin := by dsimp [rate]; ring
        _ ≤ (μ i₀ / 2) * P.weights i₀ (xc s, xnc s) :=
            mul_le_mul_of_nonneg_left hw_s (div_pos (hμ_pos i₀) zero_lt_two).le
        _ ≤ ∑ i : Fin N, (μ i / 2) * P.weights i (xc s, xnc s) :=
            Finset.single_le_sum
              (fun i _ ↦
                mul_nonneg (div_pos (hμ_pos i) zero_lt_two).le (hw_pos i (xc s, xnc s)).le)
              (Finset.mem_univ i₀)
    have hprod := mul_le_mul_of_nonneg_right hsingle (sq_nonneg ‖xc s - P.attractor‖)
    dsimp only at hdiss; linarith
  refine tendsto_norm_sub_attractor_of_exp_bound 0 hrate_pos fun t ht ↦ ?_
  simpa using norm_sub_attractor_le_exp_of_deriv P hxc rate hdec ht

/-- **Autonomous ANDP Asymptotic Stability**: when the non-controllable state `xnc₀` is constant,
every ANDP with `0 < N`, `(A_i + A_iᵀ).PosDef`, and continuous positive weights `w_i(x) > 0`
is globally asymptotically stable to `P.attractor`. -/
theorem andp_autonomous_asymptotically_stable {N d_c d_nc : ℕ} (hN : 0 < N)
    (P : AndpPolicy N d_c d_nc)
    (hA : ∀ i : Fin N, (P.matrices i + (P.matrices i)ᵀ).PosDef)
    (hw_cont : ∀ i : Fin N, Continuous (P.weights i))
    (hw_pos : ∀ (i : Fin N) (x : StateSplit d_c d_nc), 0 < P.weights i x)
    (xnc₀ : EuclideanSpace ℝ (Fin d_nc)) :
    IsAsymptoticallyStable P.attractor (IsAndpTrajectory P · (fun _ ↦ xnc₀)) :=
  andp_asymptotically_stable_of_continuous_bounded_noncontrollable hN P hA hw_cont hw_pos
    (fun _ ↦ xnc₀) (Bornology.isBounded_singleton.subset Set.range_const_subset)

end RepairedTheorems

/-! ### 4. Global ODE Trajectory Existence and Non-Vacuity Witnesses -/

section TrajectoryExistence

private lemma hasDerivWithinAt_ite_lt_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {t₁ s : ℝ} (hs : s < t₁) (x₁ x₂ : ℝ → E) {d : E}
    (hx₁ : HasDerivWithinAt x₁ d (Ici s) s) :
    HasDerivWithinAt (fun t ↦ if t < t₁ then x₁ t else x₂ (t - t₁)) d (Ici s) s := by
  refine hx₁.congr_of_eventuallyEq ?_ (ite_eq_left hs)
  filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hs)] with u hu
  exact ite_eq_left hu

private lemma hasDerivWithinAt_ite_lt_right {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {t₁ s : ℝ} (hs : t₁ ≤ s) (x₁ x₂ : ℝ → E) {d : E}
    (hx₂ : HasDerivWithinAt x₂ d (Ici (s - t₁)) (s - t₁)) :
    HasDerivWithinAt (fun t ↦ if t < t₁ then x₁ t else x₂ (t - t₁)) d (Ici s) s := by
  have hmaps : MapsTo (fun u : ℝ ↦ u - t₁) (Ici s) (Ici (s - t₁)) :=
    fun _ hu ↦ sub_le_sub_right hu t₁
  have hcomp : HasDerivWithinAt (fun u : ℝ ↦ x₂ (u - t₁)) d (Ici s) s := by
    simpa only [one_smul, Function.comp_def] using
      hx₂.scomp s ((hasDerivAt_id' s).sub_const t₁).hasDerivWithinAt hmaps
  exact hcomp.congr
    (fun _ hu ↦ ite_eq_right (not_lt.mpr (hs.trans hu)))
    (ite_eq_right (not_lt.mpr hs))

private lemma continuousOn_ite_lt_Ici {E : Type*} [TopologicalSpace E]
    {t₁ a : ℝ} (ha : t₁ ≤ a) (x₁ x₂ : ℝ → E) (hx₂ : ContinuousOn x₂ (Ici (a - t₁))) :
    ContinuousOn (fun t ↦ if t < t₁ then x₁ t else x₂ (t - t₁)) (Ici a) := by
  have hcomp : ContinuousOn (fun t : ℝ ↦ x₂ (t - t₁)) (Ici a) :=
    hx₂.comp (continuous_id.sub continuous_const).continuousOn
      (fun _ hu ↦ sub_le_sub_right hu t₁)
  exact hcomp.congr fun _ hu ↦ ite_eq_right (not_lt.mpr (ha.trans hu))

/-- **Global Forward Trajectory Existence**: for any ANDP policy `P` with `(A_i + A_iᵀ).PosDef`
and `C^1` nonnegative weights `w_i`, any constant non-controllable input `xnc₀`, and any initial
controllable state `xc₀`, there exists a global forward ANDP trajectory `xc` starting at `xc₀`
that is classically differentiable (`HasDerivAt`) at all `t > 0`. -/
theorem exists_andpTrajectory_of_contDiff {N d_c d_nc : ℕ} (P : AndpPolicy N d_c d_nc)
    (hA : ∀ i : Fin N, (P.matrices i + (P.matrices i)ᵀ).PosDef)
    (hw_nonneg : ∀ (i : Fin N) (x : StateSplit d_c d_nc), 0 ≤ P.weights i x)
    (hw_c1 : ∀ i : Fin N, ContDiff ℝ 1 (P.weights i))
    (xnc₀ : EuclideanSpace ℝ (Fin d_nc)) (xc₀ : EuclideanSpace ℝ (Fin d_c)) :
    ∃ xc : ℝ → EuclideanSpace ℝ (Fin d_c),
      xc 0 = xc₀ ∧
      (∀ t > 0, HasDerivAt xc (P.field (xc t, xnc₀)) t) ∧
      IsAndpTrajectory P xc (fun _ ↦ xnc₀) := by
  let v : EuclideanSpace ℝ (Fin d_c) → EuclideanSpace ℝ (Fin d_c) := fun z ↦ P.field (z, xnc₀)
  have hv_lip : LocallyLipschitzOn Set.univ v :=
    ((P.contDiff_field hw_c1).comp
      (contDiff_id.prodMk contDiff_const)).contDiffOn.locallyLipschitzOn convex_univ
  have hsub : {z ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin d_c))) |
      ‖z - P.attractor‖ ^ 2 ≤ ‖xc₀ - P.attractor‖ ^ 2} ⊆
      Metric.closedBall P.attractor ‖xc₀ - P.attractor‖ := fun z hz ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact le_of_sq_le_sq hz.2 (norm_nonneg _)
  have hdot : ∀ z ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin d_c))),
      ((2 : ℕ) • innerSL ℝ (z - P.attractor)) (v z) ≤ 0 := by
    intro z _
    have hnp := andpField_inner_nonpos P hA hw_nonneg (z, xnc₀)
    dsimp only [v] at hnp ⊢
    simp only [smul_apply, innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat]
    linarith
  obtain ⟨xc, hx, _, _, _⟩ := ODE.exists_globalForwardODESol_of_lyapunov_hasFDerivAt
    isOpen_univ hv_lip (isCompact_closedBall _ _) (Set.subset_univ _) (Set.mem_univ xc₀) hsub
    (fun z _ ↦ TauCeti.hasFDerivAt_norm_sq_sub P.attractor z) hdot
  exact ⟨xc, hx.apply_zero, fun t ht ↦ hx.hasDerivAt ht,
    ⟨hx.continuousOn, fun t ht ↦ hx.hasDerivWithinAt_Ici ht⟩⟩

/-- **Two-Mode Switching Trajectory Existence**: for any switching time `t₁ > 0`, two
non-controllable inputs `xnc₁, xnc₂`, and any monotone schedule `sched : ℕ → ℝ` with
`sched 0 = 0` and `sched 1 = t₁`, there exists a continuous piecewise-smooth ANDP trajectory
starting at `xc₀` under the abrupt switch `fun t ↦ if t < t₁ then xnc₁ else xnc₂`. -/
theorem exists_andpPiecewiseTrajectory_of_two_modes {N d_c d_nc : ℕ}
    (P : AndpPolicy N d_c d_nc)
    (hA : ∀ i : Fin N, (P.matrices i + (P.matrices i)ᵀ).PosDef)
    (hw_nonneg : ∀ (i : Fin N) (x : StateSplit d_c d_nc), 0 ≤ P.weights i x)
    (hw_c1 : ∀ i : Fin N, ContDiff ℝ 1 (P.weights i))
    {t₁ : ℝ} (ht₁ : 0 < t₁) (xnc₁ xnc₂ : EuclideanSpace ℝ (Fin d_nc))
    (sched : ℕ → ℝ) (hmono : Monotone sched) (h0 : sched 0 = 0) (h1 : sched 1 = t₁)
    (xc₀ : EuclideanSpace ℝ (Fin d_c)) :
    ∃ xc : ℝ → EuclideanSpace ℝ (Fin d_c),
      xc 0 = xc₀ ∧
      IsAndpPiecewiseTrajectory P sched xc (fun t ↦ if t < t₁ then xnc₁ else xnc₂) := by
  obtain ⟨x₁, hx₁_0, _, hx₁_traj⟩ :=
    exists_andpTrajectory_of_contDiff P hA hw_nonneg hw_c1 xnc₁ xc₀
  obtain ⟨x₂, hx₂_0, _, hx₂_traj⟩ :=
    exists_andpTrajectory_of_contDiff P hA hw_nonneg hw_c1 xnc₂ (x₁ t₁)
  let xc : ℝ → EuclideanSpace ℝ (Fin d_c) := fun t ↦ if t < t₁ then x₁ t else x₂ (t - t₁)
  refine ⟨xc, by simp [xc, ht₁, hx₁_0], ?_, ?_⟩
  · rw [h0]
    refine ContinuousOn.if (fun a ha ↦ ?_) (hx₁_traj.continuousOn.mono inter_subset_left) ?_
    · have ha_eq : a = t₁ := by
        have hlt : {t : ℝ | t < t₁} = Iio t₁ := rfl
        simpa [hlt, frontier_Iio] using ha.2
      subst ha_eq; simp [hx₂_0]
    · rw [show {t : ℝ | ¬ t < t₁} = Ici t₁ by ext; simp, isClosed_Ici.closure_eq]
      exact hx₂_traj.continuousOn.comp (continuous_id.sub continuous_const).continuousOn
        fun _ ht ↦ sub_nonneg.mpr ht.2
  · intro k
    rcases k with _ | m <;> intro s hs
    · rw [h0, h1] at hs
      simpa only [xc, ite_eq_left hs.2] using
        hasDerivWithinAt_ite_lt_left hs.2 x₁ x₂ (hx₁_traj.2 s hs.1)
    · have hts : t₁ ≤ s := (h1 ▸ hmono (Nat.succ_pos m)).trans hs.1
      simpa only [xc, ite_eq_right (not_lt.mpr hts)] using
        hasDerivWithinAt_ite_lt_right hts x₁ x₂ (hx₂_traj.2 (s - t₁) (sub_nonneg.mpr hts))

/-- **Two-Impulse Discontinuous Trajectory Existence**: for any impulse time `t₁ > 0`
(`impulses := ![0, t₁]`), constant non-controllable input `xnc₀`, initial state `xc₀`, and
impulse displacement `Δx`, there exists an impulsive ANDP trajectory `xc` starting at `xc₀` that
coincides with the unperturbed trajectory `x₁` on `[0, t₁)` and jumps to `x₁ t₁ + Δx` at
`t₁`. -/
theorem exists_andpImpulsiveTrajectory_of_two_impulses {N d_c d_nc : ℕ}
    (P : AndpPolicy N d_c d_nc)
    (hA : ∀ i : Fin N, (P.matrices i + (P.matrices i)ᵀ).PosDef)
    (hw_nonneg : ∀ (i : Fin N) (x : StateSplit d_c d_nc), 0 ≤ P.weights i x)
    (hw_c1 : ∀ i : Fin N, ContDiff ℝ 1 (P.weights i))
    {t₁ : ℝ} (ht₁ : 0 < t₁) (xnc₀ : EuclideanSpace ℝ (Fin d_nc))
    (xc₀ Δx : EuclideanSpace ℝ (Fin d_c)) :
    ∃ xc : ℝ → EuclideanSpace ℝ (Fin d_c),
      xc 0 = xc₀ ∧
      IsImpulsiveAndpTrajectory P ![0, t₁] xc (fun _ ↦ xnc₀) ∧
      ∃ x₁ : ℝ → EuclideanSpace ℝ (Fin d_c),
        x₁ 0 = xc₀ ∧
        IsAndpTrajectory P x₁ (fun _ ↦ xnc₀) ∧
        EqOn xc x₁ (Ico 0 t₁) ∧
        xc t₁ = x₁ t₁ + Δx := by
  obtain ⟨x₁, hx₁_0, _, hx₁_traj⟩ :=
    exists_andpTrajectory_of_contDiff P hA hw_nonneg hw_c1 xnc₀ xc₀
  obtain ⟨x₂, hx₂_0, _, hx₂_traj⟩ :=
    exists_andpTrajectory_of_contDiff P hA hw_nonneg hw_c1 xnc₀ (x₁ t₁ + Δx)
  let xc : ℝ → EuclideanSpace ℝ (Fin d_c) := fun t ↦ if t < t₁ then x₁ t else x₂ (t - t₁)
  have hi0 : (![0, t₁] : Fin 2 → ℝ) 0 = 0 := rfl
  have hi1 : (![0, t₁] : Fin 2 → ℝ) 1 = t₁ := rfl
  refine ⟨xc, by simp [xc, ht₁, hx₁_0], ⟨?_, ?_, ?_⟩,
    x₁, hx₁_0, hx₁_traj, fun _ ht ↦ ite_eq_left ht.2, by simp [xc, hx₂_0]⟩
  · rw [Fin.forall_fin_one, show (0 : Fin 1).castSucc = 0 from rfl,
      show (0 : Fin 1).succ = 1 from rfl, hi0, hi1]
    refine ⟨(hx₁_traj.continuousOn.mono Ico_subset_Ici_self).congr fun _ ht ↦ ite_eq_left ht.2,
      fun s hs ↦ ?_⟩
    simpa only [xc, ite_eq_left hs.2] using
      hasDerivWithinAt_ite_lt_left hs.2 x₁ x₂ (hx₁_traj.2 s hs.1)
  · rw [show Fin.last 1 = (1 : Fin 2) from rfl, hi1]
    exact continuousOn_ite_lt_Ici le_rfl x₁ x₂
      (by simpa only [sub_self] using hx₂_traj.continuousOn)
  · rw [show Fin.last 1 = (1 : Fin 2) from rfl, hi1]
    intro s hs
    simpa only [xc, ite_eq_right (not_lt.mpr hs)] using
      hasDerivWithinAt_ite_lt_right hs x₁ x₂ (hx₂_traj.2 (s - t₁) (sub_nonneg.mpr hs))

end TrajectoryExistence

end Papers.arxiv_2305_12886
