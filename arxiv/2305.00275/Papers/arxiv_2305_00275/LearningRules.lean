module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pei Zhang, Yanli Wang, Zhennan Zhou,
   "A spectral method for a Fokker-Planck equation in neuroscience with applications in neural
   networks with learning rules", arXiv:2305.00275 (v1, 2023-04-29),
   https://arxiv.org/abs/2305.00275v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.LeastSquares
public import Papers.arxiv_2305_00275.TrialVariational

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# NNLIF Model with Learning Rules and Spectral-Godunov Fully Discrete Scheme

Formalization of Section 4 (`NNLIF_lr.tex`) of Pei Zhang, Yanli Wang, and Zhennan Zhou,
*A spectral method for a Fokker-Planck equation in neuroscience with applications in neural
networks with learning rules* (`arXiv:2305.00275v1`), proved under standard Lean axioms:

- Weight-structured NNLIF drift, subnetwork and total firing rates, synaptic-weight marginal
  density `H(w, t)`, and exact invariance `H(w, t) = H(w, 0)` in the absence of learning rules
  (Eqs. (4.1)–(4.4), `NNLIF_lr.tex` lines 8–31).
- Generalized Hebbian learning rule `Φ(N(w), N̄) = N̄ N(w) K(w)` and the chain-rule equivalence
  between the unscaled Fokker-Planck-Hebbian equation and its `t ↦ t / ε` rescaled multiscale
  boundary value problem (Eqs. (4.5)–(4.7), `NNLIF_lr.tex` lines 35–53).
- Spectral-Godunov fully discrete scheme on `[V_min, V_F] × [W_min, W_max] × [0, T_max]`:
  `v`-wise `W_N` expansion, initial `L²` least-squares characterization via
  `MeasureTheory.IsL2LeastSquaresCoeff`, discrete subnetwork/total firing rates, Godunov numerical
  flux in `w`, variational-to-matrix equivalence, discrete `w`-conservation, joint `(v, w)` mass
  conservation when `1 ∈ V_N`, and the `ε → 0⁺` asymptotic-preserving quasi-stationary limit
  (Eqs. (4.8)–(4.20), `NNLIF_lr.tex` lines 65–144).

## Main declarations

- `Papers.arxiv_2305_00275.structuredDrift`, `Papers.arxiv_2305_00275.subnetworkFiringRate`,
  `Papers.arxiv_2305_00275.totalFiringRate`, `Papers.arxiv_2305_00275.truncTotalFiringRate`,
  `Papers.arxiv_2305_00275.weightMarginalHalfLine`, `Papers.arxiv_2305_00275.weightMarginal`.
- `Papers.arxiv_2305_00275.IsStructuredNoLearningSlice`,
  `Papers.arxiv_2305_00275.timeDeriv_weightMarginal_eq_zero`,
  `Papers.arxiv_2305_00275.weightMarginal_const_of_no_learning`.
- `Papers.arxiv_2305_00275.hebbianRule`, `Papers.arxiv_2305_00275.timeRescale`,
  `Papers.arxiv_2305_00275.rescaledLearningPDE_iff`.

## Source correspondence

- `NNLIF_lr.tex`:
  - Eqs. (4.1)–(4.4) (`\label{eq:problem3}`, lines 8–31): `structuredDrift`,
    `subnetworkFiringRate`, `totalFiringRate`, `truncTotalFiringRate`, `weightMarginalHalfLine`,
    `weightMarginal`, `IsStructuredNoLearningSlice`, `timeDeriv_weightMarginal_eq_zero`,
    `weightMarginal_const_of_no_learning`.
  - Eqs. (4.5)–(4.7) (`\label{eq:problem40}`, lines 35–53):
    `hebbianRule`, `timeRescale`, `deriv_timeRescale`, `rescaledLearningPDE_iff`,
    `timeRescale_bvp_conditions_iff`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_00275

open MeasureTheory Set Filter Topology

/-! ### Section 4.1: Weight-Structured NNLIF Model and Hebbian Learning Rule -/

/-- Weight-structured NNLIF drift coefficient `h(w, N̄) = -v + I + w * σ(N̄)` (Eq. (4.1),
`NNLIF_lr.tex` line 9), combining leaky voltage relaxation `-v`, external input `I(w, t)`, and
synaptic weight `w` coupled to total network activity response `σ(N̄)`. -/
def structuredDrift (I_val w sigmaBarN v : ℝ) : ℝ :=
  -v + I_val + w * sigmaBarN

lemma structuredDrift_def (I_val w sigmaBarN v : ℝ) :
    structuredDrift I_val w sigmaBarN v = -v + I_val + w * sigmaBarN := by
  rfl

@[simp]
lemma structuredDrift_zero_input (b N v : ℝ) :
    structuredDrift 0 b N v = driftCoeff b N v := by
  rw [structuredDrift_def, driftCoeff_def]
  ring

/-- Subnetwork firing rate `N(w, t) = -a ∂_v p(V_F^-, w, t)` at synaptic weight `w` and time `t`
(Eq. (4.3), `NNLIF_lr.tex` line 23). -/
def subnetworkFiringRate (V_F : ℝ) (a : ℝ) (p : ℝ → ℝ → ℝ → ℝ) (w t : ℝ) : ℝ :=
  -a * derivWithin (fun v ↦ p v w t) (Iic V_F) V_F

lemma subnetworkFiringRate_def (V_F a : ℝ) (p : ℝ → ℝ → ℝ → ℝ) (w t : ℝ) :
    subnetworkFiringRate V_F a p w t = -a * derivWithin (fun v ↦ p v w t) (Iic V_F) V_F := by
  rfl

/-- Whole-line total network activity `N̄(t) = ∫_{-∞}^{+∞} N(w, t) dw` (Eq. (4.3),
`NNLIF_lr.tex` line 23). -/
def totalFiringRate (N_sub : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ w : ℝ, N_sub w t

lemma totalFiringRate_def (N_sub : ℝ → ℝ → ℝ) (t : ℝ) :
    totalFiringRate N_sub t = ∫ w : ℝ, N_sub w t := by
  rfl

/-- Truncated total network activity `∫_{W_min}^{W_max} N(w, t) dw` on `[W_min, W_max]`
(Eq. (4.3) restricted to the computational weight domain). -/
def truncTotalFiringRate (W_min W_max : ℝ) (N_sub : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ w in W_min..W_max, N_sub w t

lemma truncTotalFiringRate_def (W_min W_max : ℝ) (N_sub : ℝ → ℝ → ℝ) (t : ℝ) :
    truncTotalFiringRate W_min W_max N_sub t = ∫ w in W_min..W_max, N_sub w t := by
  rfl

/-- Half-line synaptic-weight marginal probability density `H(w, t) = ∫_{-∞}^{V_F} p(v, w, t) dv`
(Eq. (4.4), `NNLIF_lr.tex` line 27). -/
def weightMarginalHalfLine (V_F : ℝ) (p : ℝ → ℝ → ℝ → ℝ) (w t : ℝ) : ℝ :=
  ∫ v in Iic V_F, p v w t

lemma weightMarginalHalfLine_def (V_F : ℝ) (p : ℝ → ℝ → ℝ → ℝ) (w t : ℝ) :
    weightMarginalHalfLine V_F p w t = ∫ v in Iic V_F, p v w t := by
  rfl

/-- Truncated synaptic-weight marginal probability density `H(w, t) = ∫_{V_min}^{V_F} p(v, w, t) dv`
on `[V_min, V_F]` (Eq. (4.4) on the truncated voltage interval). -/
def weightMarginal (V_min V_F : ℝ) (p : ℝ → ℝ → ℝ → ℝ) (w t : ℝ) : ℝ :=
  ∫ v in V_min..V_F, p v w t

lemma weightMarginal_def (V_min V_F : ℝ) (p : ℝ → ℝ → ℝ → ℝ) (w t : ℝ) :
    weightMarginal V_min V_F p w t = ∫ v in V_min..V_F, p v w t := by
  rfl

/-- Classical weight-`w` slice solution of the truncated Fokker-Planck boundary value problem
without learning rules (Eq. (4.2), `NNLIF_lr.tex` lines 13–18, truncated to
`[V_min, V_F]` with homogeneous left Neumann condition `∂_v p(V_min, w, t) = 0`, absorbing
Dirichlet boundary conditions `p(V_min, w, t) = p(V_F, w, t) = 0`, continuity across `V_R`, and
reset derivative jump `∂_v p(V_R^-, w, t) = ∂_v p(V_R^+, w, t) + N(w, t) / a(t)`). -/
structure IsStructuredNoLearningSlice (V_min V_R V_F T : ℝ) (I_ext : ℝ → ℝ → ℝ)
    (sigma_fn : ℝ → ℝ) (N_bar a : ℝ → ℝ) (p₀ : ℝ → ℝ → ℝ) (p : ℝ → ℝ → ℝ → ℝ)
    (w : ℝ) : Prop where
  /-- Strict positivity `a(t) > 0` of the voltage diffusion coefficient on `(0, T]`. -/
  pos_diffusion : ∀ t ∈ Ioc 0 T, 0 < a t
  /-- Space-time continuity of `(v, t) ↦ p(v, w, t)` on `[V_min, V_F] × [0, T]`, ensuring
  continuity across `V_R` (`p(V_R^-, w, t) = p(V_R^+, w, t)`). -/
  continuousOn_domain :
    ContinuousOn (fun vt : ℝ × ℝ ↦ p vt.1 w vt.2) (Icc V_min V_F ×ˢ Icc 0 T)
  /-- Piecewise `C^{1,2}` space-time regularity away from `V_R` with continuous one-sided voltage
  derivatives up to `V_R^-` and `V_R^+`. -/
  reg : PiecewiseSpaceTimeReg V_min V_R V_F T (fun v t ↦ p v w t)
  /-- Fokker-Planck PDE Eq. (4.2) on the left voltage branch `[V_min, V_R)` for `t ∈ (0, T]`. -/
  pde_left : ∀ t ∈ Ioc 0 T, ∀ v ∈ Ico V_min V_R,
    derivWithin (fun s ↦ p v w s) (Ioc 0 T) t +
      derivWithin (fun u ↦ structuredDrift (I_ext w t) w (sigma_fn (N_bar t)) u * p u w t)
        (Ico V_min V_R) v -
      a t * derivWithin (derivWithin (fun u ↦ p u w t) (Ico V_min V_R)) (Ico V_min V_R) v = 0
  /-- Fokker-Planck PDE Eq. (4.2) on the right voltage branch `(V_R, V_F]` for `t ∈ (0, T]`. -/
  pde_right : ∀ t ∈ Ioc 0 T, ∀ v ∈ Ioc V_R V_F,
    derivWithin (fun s ↦ p v w s) (Ioc 0 T) t +
      derivWithin (fun u ↦ structuredDrift (I_ext w t) w (sigma_fn (N_bar t)) u * p u w t)
        (Ioc V_R V_F) v -
      a t * derivWithin (derivWithin (fun u ↦ p u w t) (Ioc V_R V_F)) (Ioc V_R V_F) v = 0
  /-- Homogeneous Dirichlet boundary condition at `V_min` for `t ∈ (0, T]`. -/
  bc_V_min : ∀ t ∈ Ioc 0 T, p V_min w t = 0
  /-- Absorbing Dirichlet boundary condition at `V_F` for `t ∈ (0, T]`. -/
  bc_V_F : ∀ t ∈ Ioc 0 T, p V_F w t = 0
  /-- Homogeneous left-boundary Neumann flux condition `∂_v p(V_min, w, t) = 0` on `(0, T]`. -/
  left_neumann : SatisfiesLeftNeumann V_min V_R T (fun v t ↦ p v w t)
  /-- Reset derivative jump `∂_v p(V_R^-, w, t) = ∂_v p(V_R^+, w, t) + N(w, t) / a(t)` at `V_R`. -/
  deriv_jump_V_R : ∀ t ∈ Ioc 0 T,
    derivWithin (fun v ↦ p v w t) (Iio V_R) V_R =
      derivWithin (fun v ↦ p v w t) (Ioi V_R) V_R + subnetworkFiringRate V_F (a t) p w t / a t
  /-- Initial condition `p(v, w, 0) = p⁰(v, w)` away from `V_R`. -/
  init : ∀ v ∈ Ico V_min V_R ∪ Ioc V_R V_F, p v w 0 = p₀ v w

private lemma derivWithin_Icc_eq_of_nhdsWithin {α β T : ℝ} {q : ℝ → ℝ → ℝ} {t v₀ : ℝ} {s' : Set ℝ}
    (hq_c1 : ContDiffOn ℝ 1 (Function.uncurry q) (Icc α β ×ˢ Ioc 0 T))
    (ht : t ∈ Ioc 0 T) (hv₀ : v₀ ∈ Icc α β) (hs' : ∀ᶠ u in 𝓝[s'] v₀, u ∈ Icc α β)
    (hu : UniqueDiffWithinAt ℝ s' v₀) :
    derivWithin (fun u ↦ q u t) (Icc α β) v₀ = derivWithin (fun u ↦ q u t) s' v₀ := by
  have hd : DifferentiableWithinAt ℝ (Function.uncurry q) (Icc α β ×ˢ Ioc 0 T) (v₀, t) :=
    (hq_c1.differentiableOn one_ne_zero) (v₀, t) ⟨hv₀, ht⟩
  have hline : DifferentiableWithinAt ℝ (fun u : ℝ ↦ (u, t)) (Icc α β) v₀ :=
    (differentiableAt_id.prodMk (differentiableAt_const t)).differentiableWithinAt
  have hmap : MapsTo (fun u : ℝ ↦ (u, t)) (Icc α β) (Icc α β ×ˢ Ioc 0 T) :=
    fun _ hu' ↦ Set.mk_mem_prod hu' ht
  have hdiff : DifferentiableWithinAt ℝ (fun u ↦ q u t) (Icc α β) v₀ := by
    change DifferentiableWithinAt ℝ (Function.uncurry q ∘ fun u : ℝ ↦ (u, t)) (Icc α β) v₀
    exact hd.comp v₀ hline hmap
  exact ((hdiff.hasDerivWithinAt.mono_of_mem_nhdsWithin hs').derivWithin hu).symm

private lemma integral_pde_branch_eq_flux_sub {α β T I_val w sigmaBarN a_val : ℝ}
    (hαβ : α < β) {q : ℝ → ℝ → ℝ} {t : ℝ} (ht : t ∈ Ioc 0 T) {s : Set ℝ}
    (hs_open : Ioo α β ⊆ s) (hq_c1 : ContDiffOn ℝ 1 (Function.uncurry q) (Icc α β ×ˢ Ioc 0 T))
    (hdq_c1 : ContDiffOn ℝ 1 (fun vt : ℝ × ℝ ↦ derivWithin (fun u ↦ q u vt.2) (Icc α β) vt.1)
      (Icc α β ×ˢ Ioc 0 T))
    (hq_c2 : ContDiffOn ℝ 2 (fun u ↦ q u t) s)
    (hpde : ∀ v ∈ s, derivWithin (fun τ ↦ q v τ) (Ioc 0 T) t +
      derivWithin (fun u ↦ structuredDrift I_val w sigmaBarN u * q u t) s v -
      a_val * derivWithin (derivWithin (fun u ↦ q u t) s) s v = 0) :
    IntervalIntegrable (fun v ↦ derivWithin (fun τ ↦ q v τ) (Ioc 0 T) t) volume α β ∧
      (∫ v in α..β, derivWithin (fun τ ↦ q v τ) (Ioc 0 T) t) =
        (structuredDrift I_val w sigmaBarN α * q α t -
          a_val * derivWithin (fun u ↦ q u t) (Icc α β) α) -
        (structuredDrift I_val w sigmaBarN β * q β t -
          a_val * derivWithin (fun u ↦ q u t) (Icc α β) β) := by
  let S : Set (ℝ × ℝ) := Icc α β ×ˢ Ioc 0 T
  have huS : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hαβ).prod (uniqueDiffOn_Ioc 0 T)
  let dq : ℝ → ℝ := fun v ↦ derivWithin (fun u ↦ q u t) (Icc α β) v
  let F : ℝ → ℝ := fun v ↦ structuredDrift I_val w sigmaBarN v * q v t - a_val * dq v
  let gt : ℝ → ℝ := fun v ↦ derivWithin (fun τ ↦ q v τ) (Ioc 0 T) t
  have hslice_mem : MapsTo (fun v : ℝ ↦ (v, t)) (Icc α β) S := fun _ hv ↦ ⟨hv, ht⟩
  have hq_cont : ContinuousOn (fun v ↦ q v t) (Icc α β) :=
    hq_c1.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn hslice_mem
  have hdq_cont : ContinuousOn dq (Icc α β) :=
    hdq_c1.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn hslice_mem
  have hdrift_cont : Continuous (structuredDrift I_val w sigmaBarN) := by
    have heq : structuredDrift I_val w sigmaBarN = fun v ↦ -v + I_val + w * sigmaBarN :=
      funext (structuredDrift_def I_val w sigmaBarN)
    rw [heq]
    fun_prop
  have hF_cont : ContinuousOn F (Icc α β) :=
    (hdrift_cont.continuousOn.mul hq_cont).sub (continuousOn_const.mul hdq_cont)
  have hgt_eq : ∀ v ∈ Icc α β, gt v = fderivWithin ℝ (Function.uncurry q) S (v, t) (0, 1) := by
    intro v hv
    have hf : HasFDerivWithinAt (Function.uncurry q)
        (fderivWithin ℝ (Function.uncurry q) S (v, t)) S (v, t) :=
      (hq_c1.differentiableOn one_ne_zero (v, t) ⟨hv, ht⟩).hasFDerivWithinAt
    have hcomp : HasDerivWithinAt (fun τ : ℝ ↦ (v, τ)) ((0 : ℝ), (1 : ℝ)) (Ioc 0 T) t :=
      (((hasFDerivAt_const v t).prodMk (hasFDerivAt_id t)).hasDerivAt).hasDerivWithinAt
    exact (hf.comp_hasDerivWithinAt t hcomp fun τ hτ ↦ ⟨hv, hτ⟩).derivWithin
      (uniqueDiffOn_Ioc 0 T t ht)
  have hgt_cont : ContinuousOn gt (Icc α β) := by
    refine ContinuousOn.congr ?_ hgt_eq
    have hfd := (hq_c1.continuousOn_fderivWithin huS le_rfl).comp
      (continuous_id.prodMk continuous_const).continuousOn hslice_mem
    exact (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).continuous.comp_continuousOn hfd
  have hgt_int : IntervalIntegrable gt volume α β :=
    hgt_cont.intervalIntegrable_of_Icc hαβ.le
  have hF_deriv : ∀ v ∈ Ioo α β, HasDerivAt F (-gt v) v := by
    intro v hv
    have hs_nhds : s ∈ 𝓝 v := Filter.mem_of_superset (isOpen_Ioo.mem_nhds hv) hs_open
    have hq_c2_at : ContDiffAt ℝ 2 (fun u ↦ q u t) v := hq_c2.contDiffAt hs_nhds
    have hq_diff : DifferentiableAt ℝ (fun u ↦ q u t) v :=
      hq_c2_at.differentiableAt (by decide)
    have hdq_diff : DifferentiableAt ℝ (deriv (fun u ↦ q u t)) v :=
      (hq_c2_at.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero
    have hdq_ev : dq =ᶠ[𝓝 v] deriv (fun u ↦ q u t) := by
      filter_upwards [isOpen_Ioo.mem_nhds hv] with u hu
      exact derivWithin_of_mem_nhds (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hu)
        Ioo_subset_Icc_self)
    have hdq_s_ev : derivWithin (fun u ↦ q u t) s =ᶠ[𝓝 v] deriv (fun u ↦ q u t) := by
      filter_upwards [isOpen_Ioo.mem_nhds hv] with u hu
      exact derivWithin_of_mem_nhds (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hu) hs_open)
    have hd1 : HasDerivAt (fun u ↦ structuredDrift I_val w sigmaBarN u * q u t)
        (derivWithin (fun u ↦ structuredDrift I_val w sigmaBarN u * q u t) s v) v := by
      have hdrift_diff : DifferentiableAt ℝ (structuredDrift I_val w sigmaBarN) v := by
        have heq : structuredDrift I_val w sigmaBarN = fun u ↦ -u + I_val + w * sigmaBarN :=
          funext (structuredDrift_def I_val w sigmaBarN)
        rw [heq]
        fun_prop
      have hd_prod : DifferentiableAt ℝ
          (fun u ↦ structuredDrift I_val w sigmaBarN u * q u t) v :=
        hdrift_diff.mul hq_diff
      rw [derivWithin_of_mem_nhds hs_nhds]
      exact hd_prod.hasDerivAt
    have hd2 : HasDerivAt dq (derivWithin (derivWithin (fun u ↦ q u t) s) s v) v := by
      rw [derivWithin_of_mem_nhds hs_nhds, hdq_s_ev.deriv_eq]
      exact hdq_diff.hasDerivAt.congr_of_eventuallyEq hdq_ev
    have hpde_v := hpde v (hs_open hv)
    refine (hd1.sub (hd2.const_mul a_val)).congr_deriv ?_
    dsimp only [gt]
    linarith
  have hint_neg := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hαβ.le hF_cont hF_deriv
    hgt_int.neg
  rw [intervalIntegral.integral_neg] at hint_neg
  exact ⟨hgt_int, by dsimp only [gt, F, dq] at hint_neg ⊢; linarith⟩

/-- Vanishing integrated time derivative `∫_{V_min}^{V_F} ∂_t p(v, w, t) dv = 0` for any solution
of the no-learning Fokker-Planck slice problem Eq. (4.2) (`NNLIF_lr.tex` line 31), proved by
integrating across `[V_min, V_R]` and `[V_R, V_F]` and cancelling the boundary and reset fluxes. -/
theorem timeDeriv_weightMarginal_eq_zero {V_min V_R V_F T : ℝ} (hL : V_min < V_R) (hR : V_R < V_F)
    {I_ext : ℝ → ℝ → ℝ} {sigma_fn : ℝ → ℝ} {N_bar a : ℝ → ℝ} {p₀ : ℝ → ℝ → ℝ}
    {p : ℝ → ℝ → ℝ → ℝ} {w t : ℝ}
    (hslice : IsStructuredNoLearningSlice V_min V_R V_F T I_ext sigma_fn N_bar a p₀ p w)
    (ht : t ∈ Ioc 0 T) :
    (∫ v in V_min..V_F, derivWithin (fun s ↦ p v w s) (Ioc 0 T) t) = 0 := by
  obtain ⟨hIntL, hIL⟩ := integral_pde_branch_eq_flux_sub hL ht Ioo_subset_Ico_self
    hslice.reg.contDiffOn_left hslice.reg.contDiffOn_deriv_left
    (hslice.reg.contDiffOn_space_left t ht) (hslice.pde_left t ht)
  obtain ⟨hIntR, hIR⟩ := integral_pde_branch_eq_flux_sub hR ht Ioo_subset_Ioc_self
    hslice.reg.contDiffOn_right hslice.reg.contDiffOn_deriv_right
    (hslice.reg.contDiffOn_space_right t ht) (hslice.pde_right t ht)
  have hdL_min : derivWithin (fun u ↦ p u w t) (Icc V_min V_R) V_min = 0 := by
    rw [derivWithin_Icc_eq_of_nhdsWithin hslice.reg.contDiffOn_left ht ⟨le_rfl, hL.le⟩
      (eventually_nhdsWithin_of_forall fun _ hu ↦ Ico_subset_Icc_self hu)
      (uniqueDiffOn_Ico V_min V_R V_min ⟨le_rfl, hL⟩)]
    exact (satisfiesLeftNeumann_def V_min V_R T (fun v t ↦ p v w t)).1 hslice.left_neumann t ht
  have hdL_R : derivWithin (fun u ↦ p u w t) (Icc V_min V_R) V_R =
      derivWithin (fun u ↦ p u w t) (Iio V_R) V_R :=
    derivWithin_Icc_eq_of_nhdsWithin hslice.reg.contDiffOn_left ht ⟨hL.le, le_rfl⟩
      (by rw [eventually_nhdsWithin_iff]; filter_upwards [Ioi_mem_nhds hL] with u hu1 hu2
          exact ⟨hu1.le, hu2.le⟩)
      (uniqueDiffWithinAt_Iio V_R)
  have hdR_R : derivWithin (fun u ↦ p u w t) (Icc V_R V_F) V_R =
      derivWithin (fun u ↦ p u w t) (Ioi V_R) V_R :=
    derivWithin_Icc_eq_of_nhdsWithin hslice.reg.contDiffOn_right ht ⟨le_rfl, hR.le⟩
      (by rw [eventually_nhdsWithin_iff]; filter_upwards [Iio_mem_nhds hR] with u hu1 hu2
          exact ⟨hu2.le, hu1.le⟩)
      (uniqueDiffWithinAt_Ioi V_R)
  have hdR_F : derivWithin (fun u ↦ p u w t) (Icc V_R V_F) V_F =
      derivWithin (fun u ↦ p u w t) (Iic V_F) V_F :=
    derivWithin_Icc_eq_of_nhdsWithin hslice.reg.contDiffOn_right ht ⟨hR.le, le_rfl⟩
      (by rw [eventually_nhdsWithin_iff]; filter_upwards [Ioi_mem_nhds hR] with u hu1 hu2
          exact ⟨hu1.le, hu2⟩)
      (uniqueDiffWithinAt_Iic V_F)
  have ha_ne : a t ≠ 0 := (hslice.pos_diffusion t ht).ne'
  have hjump := hslice.deriv_jump_V_R t ht
  have hN_mul : a t * (subnetworkFiringRate V_F (a t) p w t / a t) =
      -a t * derivWithin (fun u ↦ p u w t) (Iic V_F) V_F := by
    rw [mul_div_cancel₀ _ ha_ne, subnetworkFiringRate_def]
  rw [← intervalIntegral.integral_add_adjacent_intervals hIntL hIntR, hIL, hIR,
    hslice.bc_V_min t ht, hslice.bc_V_F t ht, hdL_min, hdL_R, hdR_R, hdR_F, hjump]
  linarith [hN_mul]

private lemma continuousOn_intervalIntegral_slice {α β T : ℝ} (hαβ : α ≤ β) {q : ℝ → ℝ → ℝ}
    (hcont : ContinuousOn (Function.uncurry q) (Icc α β ×ˢ Icc 0 T)) :
    ContinuousOn (fun s ↦ ∫ v in α..β, q v s) (Icc 0 T) := by
  by_cases hT : 0 ≤ T
  · have huc := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hcont
    rw [Metric.uniformContinuousOn_iff] at huc
    rw [Metric.continuousOn_iff]
    intro s₀ hs₀ ε hε
    let L : ℝ := β - α + 1
    have hL_pos : 0 < L := by dsimp only [L]; linarith
    obtain ⟨δ, hδ, hdist⟩ := huc (ε / (2 * L)) (div_pos hε (by positivity))
    refine ⟨δ, hδ, fun s hs hss₀ ↦ ?_⟩
    have hint_s : IntervalIntegrable (fun v ↦ q v s) volume α β :=
      (hcont.comp (continuous_id.prodMk continuous_const).continuousOn
        fun v hv ↦ ⟨hv, hs⟩).intervalIntegrable_of_Icc hαβ
    have hint_s₀ : IntervalIntegrable (fun v ↦ q v s₀) volume α β :=
      (hcont.comp (continuous_id.prodMk continuous_const).continuousOn
        fun v hv ↦ ⟨hv, hs₀⟩).intervalIntegrable_of_Icc hαβ
    rw [Real.dist_eq, ← intervalIntegral.integral_sub hint_s hint_s₀]
    have hbound : ∀ v ∈ Ioc α β, ‖q v s - q v s₀‖ ≤ ε / (2 * L) := by
      intro v hv
      have hprod : dist (v, s) (v, s₀) < δ := by simpa [Prod.dist_eq, hδ] using hss₀
      exact (hdist (v, s) ⟨Ioc_subset_Icc_self hv, hs⟩ (v, s₀) ⟨Ioc_subset_Icc_self hv, hs₀⟩
        hprod).le
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / (2 * L))
      (fun v hv ↦ hbound v (by rwa [uIoc_of_le hαβ] at hv))
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hαβ)] at hle
    have hlt : ε / (2 * L) * (β - α) < ε := by
      have h1 : ε / (2 * L) * (β - α) ≤ ε / (2 * L) * L :=
        mul_le_mul_of_nonneg_left (by dsimp only [L]; linarith) (by positivity)
      have h2 : ε / (2 * L) * L = ε / 2 := by field_simp [hL_pos.ne']
      linarith
    exact lt_of_le_of_lt hle hlt
  · have hemp : Icc (0 : ℝ) T = ∅ := Icc_eq_empty hT
    rw [hemp]
    exact continuousOn_empty _

private lemma hasDerivAt_branch_integral {α β T : ℝ} (hαβ : α < β) {q : ℝ → ℝ → ℝ}
    (hq_c1 : ContDiffOn ℝ 1 (Function.uncurry q) (Icc α β ×ˢ Ioc 0 T))
    {s : ℝ} (hs : s ∈ Ioo 0 T) :
    HasDerivAt (fun τ ↦ ∫ v in α..β, q v τ)
      (∫ v in α..β, derivWithin (fun τ ↦ q v τ) (Ioc 0 T) s) s := by
  let f : ℝ → ℝ → ℝ := fun τ v ↦ q v τ
  have hf_c1 : ContDiffOn ℝ 1 (Function.uncurry f) (Ioo 0 T ×ˢ uIcc α β) := by
    rw [uIcc_of_le hαβ.le]
    have hswap : Function.uncurry f = Function.uncurry q ∘ fun p : ℝ × ℝ ↦ (p.2, p.1) := by
      ext ⟨τ, v⟩; rfl
    rw [hswap]
    exact hq_c1.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn
      fun ⟨τ, v⟩ ⟨hτ, hv⟩ ↦ ⟨hv, Ioo_subset_Ioc_self hτ⟩
  have hfd := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume)
    (isOpen_Ioo.mem_nhds hs) hf_c1
  let S : Set (ℝ × ℝ) := Icc α β ×ˢ Ioc 0 T
  have huS : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hαβ).prod (uniqueDiffOn_Ioc 0 T)
  have hslice_mem : MapsTo (fun v : ℝ ↦ (v, s)) (Icc α β) S :=
    fun _ hv ↦ ⟨hv, Ioo_subset_Ioc_self hs⟩
  have hfd_eq : ∀ v ∈ Icc α β,
      fderiv ℝ (fun τ ↦ q v τ) s =
        (fderivWithin ℝ (Function.uncurry q) S (v, s)).comp (ContinuousLinearMap.inr ℝ ℝ ℝ) := by
    intro v hv
    have hd : HasFDerivWithinAt (Function.uncurry q)
        (fderivWithin ℝ (Function.uncurry q) S (v, s)) S (v, s) :=
      (hq_c1.differentiableOn one_ne_zero (v, s) ⟨hv, Ioo_subset_Ioc_self hs⟩).hasFDerivWithinAt
    have hline : HasFDerivWithinAt (fun τ : ℝ ↦ (v, τ))
        (ContinuousLinearMap.inr ℝ ℝ ℝ) (Ioo 0 T) s :=
      ((hasFDerivAt_const v s).prodMk (hasFDerivAt_id s)).hasFDerivWithinAt
    have hcomp : HasFDerivWithinAt (fun τ ↦ q v τ)
        ((fderivWithin ℝ (Function.uncurry q) S (v, s)).comp (ContinuousLinearMap.inr ℝ ℝ ℝ))
        (Ioo 0 T) s :=
      hd.comp s hline fun τ hτ ↦ ⟨hv, Ioo_subset_Ioc_self hτ⟩
    exact (hcomp.hasFDerivAt (isOpen_Ioo.mem_nhds hs)).fderiv
  have hInt_fd : IntervalIntegrable (fun v ↦ fderiv ℝ (fun τ ↦ q v τ) s) volume α β := by
    have hcont_fd : ContinuousOn
        (fun v ↦ (fderivWithin ℝ (Function.uncurry q) S (v, s)).comp
          (ContinuousLinearMap.inr ℝ ℝ ℝ))
        (Icc α β) :=
      (ContinuousLinearMap.precomp ℝ (ContinuousLinearMap.inr ℝ ℝ ℝ)).continuous.comp_continuousOn
        ((hq_c1.continuousOn_fderivWithin huS le_rfl).comp
          (continuous_id.prodMk continuous_const).continuousOn hslice_mem)
    exact (hcont_fd.congr fun v hv ↦ hfd_eq v hv).intervalIntegrable_of_Icc hαβ.le
  have hderiv : HasDerivAt (fun τ ↦ ∫ v in α..β, q v τ)
      (∫ v in α..β, fderiv ℝ (fun τ ↦ q v τ) s 1) s := by
    have h1 := hfd.hasDerivAt
    rw [intervalIntegral.integral_of_le hαβ.le,
      ContinuousLinearMap.integral_apply (hInt_fd.1) 1,
      ← intervalIntegral.integral_of_le hαβ.le] at h1
    exact h1
  refine hderiv.congr_deriv (intervalIntegral.integral_congr fun v hv ↦ ?_)
  rw [uIcc_of_le hαβ.le] at hv
  rw [fderiv_apply_one_eq_deriv,
    derivWithin_of_mem_nhds (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hs) Ioo_subset_Ioc_self)]

/-- Time-independence `H(w, t) = H(w, 0)` of the synaptic-weight marginal density `H(w, t)` on
`[0, T]` in the absence of learning rules (`NNLIF_lr.tex` line 31). -/
theorem weightMarginal_const_of_no_learning {V_min V_R V_F T : ℝ} (hL : V_min < V_R)
    (hR : V_R < V_F) {I_ext : ℝ → ℝ → ℝ} {sigma_fn : ℝ → ℝ} {N_bar a : ℝ → ℝ}
    {p₀ : ℝ → ℝ → ℝ} {p : ℝ → ℝ → ℝ → ℝ} {w t : ℝ}
    (hslice : IsStructuredNoLearningSlice V_min V_R V_F T I_ext sigma_fn N_bar a p₀ p w)
    (ht : t ∈ Icc 0 T) :
    weightMarginal V_min V_F p w t = weightMarginal V_min V_F p w 0 := by
  have hV : V_min < V_F := hL.trans hR
  rcases ht.1.eq_or_lt with rfl | ht_pos
  · rfl
  · have h0T : 0 < T := ht_pos.trans_le ht.2
    have hcont_H : ContinuousOn (weightMarginal V_min V_F p w) (Icc 0 T) := by
      have heq : weightMarginal V_min V_F p w = fun s ↦ ∫ v in V_min..V_F, p v w s :=
        funext (weightMarginal_def V_min V_F p w)
      rw [heq]
      exact continuousOn_intervalIntegral_slice hV.le hslice.continuousOn_domain
    have hderiv_H : ∀ s ∈ Ioo 0 T,
        HasDerivWithinAt (weightMarginal V_min V_F p w) 0 (Ioo 0 T) s := by
      intro s hs
      have hL_der := hasDerivAt_branch_integral hL hslice.reg.contDiffOn_left hs
      have hR_der := hasDerivAt_branch_integral hR hslice.reg.contDiffOn_right hs
      have hsum_der := hL_der.add hR_der
      have hev : (fun τ ↦ (∫ v in V_min..V_R, p v w τ) + ∫ v in V_R..V_F, p v w τ) =ᶠ[𝓝 s]
          weightMarginal V_min V_F p w := by
        filter_upwards [isOpen_Ioo.mem_nhds hs] with τ hτ
        have hτ_cc : τ ∈ Icc 0 T := Ioo_subset_Icc_self hτ
        have hcont_v : ContinuousOn (fun v ↦ p v w τ) (Icc V_min V_F) :=
          hslice.continuousOn_domain.comp (continuous_id.prodMk continuous_const).continuousOn
            fun _ hv ↦ ⟨hv, hτ_cc⟩
        rw [weightMarginal_def, ← intervalIntegral.integral_add_adjacent_intervals
          ((hcont_v.mono (Icc_subset_Icc le_rfl hR.le)).intervalIntegrable_of_Icc hL.le)
          ((hcont_v.mono (Icc_subset_Icc hL.le le_rfl)).intervalIntegrable_of_Icc hR.le)]
      have hH_at : HasDerivAt (weightMarginal V_min V_F p w) 0 s := by
        refine (hsum_der.congr_of_eventuallyEq hev.symm).congr_deriv ?_
        have hts := Ioo_subset_Ioc_self hs
        obtain ⟨hIntL, _⟩ := integral_pde_branch_eq_flux_sub hL hts Ioo_subset_Ico_self
          hslice.reg.contDiffOn_left hslice.reg.contDiffOn_deriv_left
          (hslice.reg.contDiffOn_space_left s hts) (hslice.pde_left s hts)
        obtain ⟨hIntR, _⟩ := integral_pde_branch_eq_flux_sub hR hts Ioo_subset_Ioc_self
          hslice.reg.contDiffOn_right hslice.reg.contDiffOn_deriv_right
          (hslice.reg.contDiffOn_space_right s hts) (hslice.pde_right s hts)
        rw [intervalIntegral.integral_add_adjacent_intervals hIntL hIntR,
          timeDeriv_weightMarginal_eq_zero hL hR hslice hts]
      exact hH_at.hasDerivWithinAt
    let mid : ℝ := T / 2
    have hmid : mid ∈ Ioo 0 T := ⟨half_pos h0T, half_lt_self h0T⟩
    have heq_Ioo : EqOn (weightMarginal V_min V_F p w)
        (fun _ ↦ weightMarginal V_min V_F p w mid) (Ioo 0 T) := by
      intro s hs
      have hbound := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := weightMarginal V_min V_F p w) (s := Ioo 0 T) (C := 0)
        hderiv_H (fun _ _ ↦ by simp) (convex_Ioo 0 T) hmid hs
      simp only [zero_mul, norm_le_zero_iff, sub_eq_zero] at hbound
      exact hbound
    have hclosed : IsClosed
        (Icc 0 T ∩ (weightMarginal V_min V_F p w) ⁻¹' {weightMarginal V_min V_F p w mid}) :=
      hcont_H.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
    have hsub : closure (Ioo 0 T) ⊆
        Icc 0 T ∩ (weightMarginal V_min V_F p w) ⁻¹' {weightMarginal V_min V_F p w mid} :=
      hclosed.closure_subset_iff.2 fun s hs ↦ ⟨Ioo_subset_Icc_self hs, heq_Ioo hs⟩
    rw [closure_Ioo h0T.ne] at hsub
    exact (hsub ht).2.trans (hsub (left_mem_Icc.2 h0T.le)).2.symm

/-! ### Generalized Hebbian Learning Rule and `t ↦ t / ε` Time Rescaling -/

/-- Generalized Hebbian learning rule `Φ(N(w), N̄) = N̄ * N(w) * K(w)` (Eq. (4.5),
`NNLIF_lr.tex` line 36), where `K(w)` is the learning strength at synaptic weight `w`. -/
def hebbianRule (N_bar N_w K_w : ℝ) : ℝ :=
  N_bar * N_w * K_w

lemma hebbianRule_def (N_bar N_w K_w : ℝ) :
    hebbianRule N_bar N_w K_w = N_bar * N_w * K_w := by
  rfl

/-- Slow-time rescaling `p_fast(v, w, t) = p_slow(v, w, t / ε)` corresponding to `t ↦ t / ε`
(`NNLIF_lr.tex` line 43). -/
def timeRescale (ε : ℝ) (p_slow : ℝ → ℝ → ℝ → ℝ) (v w t : ℝ) : ℝ :=
  p_slow v w (t / ε)

lemma timeRescale_def (ε : ℝ) (p_slow : ℝ → ℝ → ℝ → ℝ) (v w t : ℝ) :
    timeRescale ε p_slow v w t = p_slow v w (t / ε) := by
  rfl

@[simp]
lemma subnetworkFiringRate_timeRescale (V_F a ε : ℝ) (p_slow : ℝ → ℝ → ℝ → ℝ) (w t : ℝ) :
    subnetworkFiringRate V_F a (timeRescale ε p_slow) w t =
      subnetworkFiringRate V_F a p_slow w (t / ε) := by
  rfl

@[simp]
lemma weightMarginal_timeRescale (V_min V_F ε : ℝ) (p_slow : ℝ → ℝ → ℝ → ℝ) (w t : ℝ) :
    weightMarginal V_min V_F (timeRescale ε p_slow) w t =
      weightMarginal V_min V_F p_slow w (t / ε) := by
  rfl

/-- Time-derivative chain rule `∂_t (p_slow(v, w, t / ε)) = (1 / ε) ∂_s p_slow(v, w, t / ε)` under
`timeRescale ε`. -/
theorem deriv_timeRescale {ε : ℝ} (p_slow : ℝ → ℝ → ℝ → ℝ) (v w t : ℝ)
    (hp : DifferentiableAt ℝ (fun s ↦ p_slow v w s) (t / ε)) :
    deriv (fun τ ↦ timeRescale ε p_slow v w τ) t =
      (1 / ε) * deriv (fun s ↦ p_slow v w s) (t / ε) := by
  have hd : HasDerivAt (fun τ : ℝ ↦ τ / ε) (1 / ε) t := by
    simpa using (hasDerivAt_id t).div_const ε
  have hcomp : HasDerivAt (fun τ : ℝ ↦ p_slow v w (τ / ε))
      (deriv (fun s ↦ p_slow v w s) (t / ε) * (1 / ε)) t :=
    hp.hasDerivAt.comp t hd
  simpa [timeRescale_def, mul_comm] using hcomp.deriv

/-- Chain-rule equivalence between the rescaled Fokker-Planck-Hebbian PDE Eq. (4.7)
(`\label{eq:problem4}`, `NNLIF_lr.tex` lines 45–49) satisfied by `p_fast = timeRescale ε p_slow` at
`(v, w, t)` and the unscaled Fokker-Planck-Hebbian PDE Eq. (4.6) (`\label{eq:problem40}`, line 41
away from `V_R`) satisfied by `p_slow` at `(v, w, t / ε)` for `ε > 0`. -/
theorem rescaledLearningPDE_iff {ε : ℝ} (hε : 0 < ε) (a N_bar : ℝ) (N_w K : ℝ → ℝ)
    (I_ext : ℝ → ℝ → ℝ) (sigma_fn : ℝ → ℝ) (p_slow : ℝ → ℝ → ℝ → ℝ) (v w t : ℝ)
    (hp : DifferentiableAt ℝ (fun s ↦ p_slow v w s) (t / ε)) :
    let p_fast := timeRescale ε p_slow
    deriv (fun τ ↦ p_fast v w τ) t = (1 / ε) * deriv (fun s ↦ p_slow v w s) (t / ε) ∧
      ((deriv (fun τ ↦ p_fast v w τ) t +
          deriv (fun ω ↦ (hebbianRule N_bar (N_w ω) (K ω) - ω) * p_fast v ω t) w =
        (1 / ε) * (a * deriv (deriv (fun u ↦ p_fast u w t)) v -
          deriv (fun u ↦ structuredDrift (I_ext w t) w (sigma_fn N_bar) u * p_fast u w t) v)) ↔
      (deriv (fun s ↦ p_slow v w s) (t / ε) +
        deriv (fun u ↦ structuredDrift (I_ext w t) w (sigma_fn N_bar) u * p_slow u w (t / ε)) v +
        ε * deriv (fun ω ↦ (hebbianRule N_bar (N_w ω) (K ω) - ω) * p_slow v ω (t / ε)) w -
        a * deriv (deriv (fun u ↦ p_slow u w (t / ε))) v = 0)) := by
  intro p_fast
  have hdt := deriv_timeRescale p_slow v w t hp
  refine ⟨hdt, ?_⟩
  change (deriv (fun τ ↦ timeRescale ε p_slow v w τ) t +
      deriv (fun ω ↦ (hebbianRule N_bar (N_w ω) (K ω) - ω) * p_slow v ω (t / ε)) w =
    (1 / ε) * (a * deriv (deriv (fun u ↦ p_slow u w (t / ε))) v -
      deriv (fun u ↦ structuredDrift (I_ext w t) w (sigma_fn N_bar) u * p_slow u w (t / ε)) v)) ↔ _
  rw [hdt]
  have hε_ne : ε ≠ 0 := hε.ne'
  constructor <;> intro h
  · have hmul := congr_arg (ε * ·) h
    field_simp [hε_ne] at hmul
    linarith
  · field_simp [hε_ne]
    linarith

/-- One-to-one preservation of voltage continuity at `V_R`, absorbing Dirichlet boundary conditions
at `V_min` and `V_F`, and the reset derivative jump at `V_R` across `t > 0` under `timeRescale ε`
(`ε > 0`, Eq. (4.7), `NNLIF_lr.tex` lines 50–52). -/
theorem timeRescale_bvp_conditions_iff {ε : ℝ} (hε : 0 < ε) (V_min V_R V_F a : ℝ)
    (p_slow : ℝ → ℝ → ℝ → ℝ) (w : ℝ) :
    ((∀ t > 0, ContinuousAt (fun v ↦ timeRescale ε p_slow v w t) V_R) ↔
      (∀ s > 0, ContinuousAt (fun v ↦ p_slow v w s) V_R)) ∧
    ((∀ t > 0, timeRescale ε p_slow V_min w t = 0 ∧ timeRescale ε p_slow V_F w t = 0) ↔
      (∀ s > 0, p_slow V_min w s = 0 ∧ p_slow V_F w s = 0)) ∧
    ((∀ t > 0, derivWithin (fun v ↦ timeRescale ε p_slow v w t) (Iio V_R) V_R =
        derivWithin (fun v ↦ timeRescale ε p_slow v w t) (Ioi V_R) V_R +
          subnetworkFiringRate V_F a (timeRescale ε p_slow) w t / a) ↔
      (∀ s > 0, derivWithin (fun v ↦ p_slow v w s) (Iio V_R) V_R =
        derivWithin (fun v ↦ p_slow v w s) (Ioi V_R) V_R +
          subnetworkFiringRate V_F a p_slow w s / a)) := by
  have hbij : ∀ P : ℝ → Prop, (∀ t > 0, P (t / ε)) ↔ (∀ s > 0, P s) := fun P ↦
    ⟨fun h s hs ↦ by simpa [mul_div_cancel_left₀ s hε.ne'] using h (ε * s) (mul_pos hε hs),
     fun h t ht ↦ h (t / ε) (div_pos ht hε)⟩
  refine ⟨hbij fun s ↦ ContinuousAt (fun v ↦ p_slow v w s) V_R,
    hbij fun s ↦ p_slow V_min w s = 0 ∧ p_slow V_F w s = 0, ?_⟩
  simpa only [timeRescale_def, subnetworkFiringRate_timeRescale] using
    hbij fun s ↦ derivWithin (fun v ↦ p_slow v w s) (Iio V_R) V_R =
      derivWithin (fun v ↦ p_slow v w s) (Ioi V_R) V_R +
        subnetworkFiringRate V_F a p_slow w s / a

end Papers.arxiv_2305_00275

end
