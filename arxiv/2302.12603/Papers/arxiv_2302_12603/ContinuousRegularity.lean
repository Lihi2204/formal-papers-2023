module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Backes, Davor Dragičević, Xiao Tang,
   "Parameterized shadowing for nonautonomous dynamics", arXiv:2302.12603,
   https://arxiv.org/abs/2302.12603, DOI: https://doi.org/10.1016/j.jmaa.2023.127584. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_12603.ContinuousShadowing
public import Papers.arxiv_2302_12603.ResidualJets

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic

/-!
# Parameterized $C^k$ Regularity of Continuous-Time Shadowed Trajectories

This module formalizes the $C^k$ parameter dependence of continuous-time shadowed solutions
$x_\lambda(t)$ for nonautonomous semilinear ODEs $x'(t) = A(t) x(t) + f_\lambda(t, x(t))$ on
arbitrary real Banach spaces $X$ and $E$ (without finite-dimensionality or separability
assumptions), establishing joint $C^k$ smoothness of the shadowing operator $\mathcal{T}_\lambda$,
explicit Green-integral formulas for its partial Fréchet derivatives, the Faà di Bruno difference
estimate, the constant-pseudo-trajectory specialization, and parameterized $C^k$ Hyers–Ulam
stability under exponential dichotomy.

## Main declarations

- `Papers.arxiv_2302_12603.contDiffOn_uncurry_odeShadowingOp`: joint $C^k$ regularity of
  $(\lambda, z) \mapsto \mathcal{T}_\lambda z$ on $S \times (\mathbb{R} \to_b X)$.
- `Papers.arxiv_2302_12603.iteratedFDeriv_odeShadowingOp_snd_apply`,
  `Papers.arxiv_2302_12603.exists_isOpen_isPartialContDiffOnSnd_odeShadowingOp`: explicit state
  derivative integral formula (`\eqref{high-deriva}`) and partial $C^k$ regularity in $z$
  (`\label{lem: diff T z}`).
- `Papers.arxiv_2302_12603.norm_iteratedFDeriv_odeComp_sub_le`,
  `Papers.arxiv_2302_12603.exists_norm_iteratedFDeriv_odeComp_sub_le`,
  `Papers.arxiv_2302_12603.norm_iteratedFDeriv_odeComp_sub_le_top`: Faà di Bruno parameter
  derivative difference bounds (`\label{estimate-high-deriva}`).
- `Papers.arxiv_2302_12603.iteratedFDeriv_odeShadowingOp_fst_apply`,
  `Papers.arxiv_2302_12603.exists_isOpen_isPartialContDiffOnFst_odeShadowingOp`: explicit
  parameter derivative integral formula (`\eqref{high-deriva-zeta}`) and partial $C^k$ regularity
  in $\lambda$ (`\label{lem-diff T lambda}`).
- `Papers.arxiv_2302_12603.contDiffOn_odeShadowingFixedPoint`,
  `Papers.arxiv_2302_12603.contDiffOn_odeShadowedSol`,
  `Papers.arxiv_2302_12603.odeShadowedSol_spec_and_contDiffOn`: $C^k$ regularity of the fixed
  point $\lambda \mapsto z_\lambda$ and shadowed solution $\lambda \mapsto x_\lambda(t)$
  (`\label{thm-diff}`).
- `Papers.arxiv_2302_12603.odePseDerivatives_and_locBound_of_const_y`,
  `Papers.arxiv_2302_12603.exists_ball_odePseDerivatives_of_const_y`,
  `Papers.arxiv_2302_12603.contDiffOn_odeShadowedSol_of_const_y`: constant-pseudo-trajectory
  specialization (`main.tex` lines 267–269).
- `Papers.arxiv_2302_12603.contDiffOn_odeShadowedSol_of_exponentialDichotomy`: parameterized
  $C^k$ Hyers–Ulam stability under exponential dichotomy (`\label{cor: exp dich continuous}`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2302.12603`) Section 3.1
(`\label{thm-diff}`, Remark lines 267–269, `\label{lem: diff T z}`, `\label{lem-diff T lambda}`,
`\label{estimate-high-deriva}`) and Section 3.2 (`\label{cor: exp dich continuous}`).

## Formalization notes

See `README.md#formalization-notes`: (1) in `\label{estimate-high-deriva}`, the Lipschitz
factor $\|z\|_\infty$ holds for $1 \le i \le k$ (`norm_iteratedFDeriv_odeComp_sub_le`), whereas at
the top order $i = k + 1$ the $C^{k+1}$ hypothesis yields a $(1 + \|z\|_\infty)$ bound
(`norm_iteratedFDeriv_odeComp_sub_le_top`); (2) in the constant-$y_\lambda$ remark (`main.tex`
lines 267–269), condition `\eqref{bounded-deriva-f}` ($2 \le i \le k + 1$) implies global
`\eqref{pse-derivatives}` for $2 \le i \le k + 1$ and, together with `\eqref{pse}`, implies local
`\eqref{pse-derivatives}` for $1 \le i \le k + 1$ on balls
(`exists_ball_odePseDerivatives_of_const_y`), so `contDiffOn_odeShadowedSol_of_const_y` holds
unconditionally on any open $S$. All main results (`\label{lem-diff T lambda}`,
`\label{thm-diff}`, `\label{cor: exp dich continuous}`) hold unconditionally under their exact
source hypotheses.
-/

public section
noncomputable section

namespace Papers.arxiv_2302_12603

open BoundedContinuousFunction Filter Function MeasureTheory Set
open scoped ContDiff NNReal Topology

/-! ### 1. Strong measurability and Green-integral multilinear lifting -/

section PrivateHelpers

private lemma stronglyMeasurable_iteratedFDeriv_apply {Z₁ Z₂ : Type*}
    [NormedAddCommGroup Z₁] [NormedSpace ℝ Z₁] [NormedAddCommGroup Z₂] [NormedSpace ℝ Z₂]
    {U : Set Z₁} (hU : IsOpen U) {Φ : ℝ → Z₁ → Z₂} {N : ℕ}
    (hΦ_cd : ∀ s : ℝ, ContDiffOn ℝ (N : ℕ∞) (Φ s) U)
    (hΦ_meas : ∀ p ∈ U, StronglyMeasurable (fun s : ℝ ↦ Φ s p)) :
    ∀ m ≤ N, ∀ p ∈ U, ∀ v : Fin m → Z₁,
      StronglyMeasurable (fun s : ℝ ↦ iteratedFDeriv ℝ m (Φ s) p v) := by
  intro m; induction m with
  | zero => intro _ p hp v; simpa only [iteratedFDeriv_zero_apply] using hΦ_meas p hp
  | succ m ih =>
    intro hm p hp v
    have hc : Continuous (fun r : ℝ ↦ p + r • v 0) :=
      continuous_const.add (continuous_id.smul continuous_const)
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
      ((hc.continuousAt (x := (0 : ℝ))).preimage_mem_nhds (hU.mem_nhds (by simpa using hp)))
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt δ⁻¹
    let r : ℕ → ℝ := fun n ↦ ((n : ℝ) + (N₀ : ℝ) + 1)⁻¹
    have hr_pos : ∀ n : ℕ, 0 < r n := fun n ↦ inv_pos.mpr (by positivity)
    have hr_mem : ∀ n : ℕ, p + r n • v 0 ∈ U := fun n ↦ hball <| by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg (hr_pos n).le]
      exact inv_lt_of_inv_lt₀ hδ (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
    have hr_tend0 : Tendsto r atTop (𝓝 0) := by
      have hlin : Tendsto (fun n : ℕ ↦ (n : ℝ) + ((N₀ : ℝ) + 1)) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      simpa only [Function.comp_def, r, add_assoc] using tendsto_inv_atTop_zero.comp hlin
    have hr_nhdsNe : Tendsto r atTop (𝓝[≠] (0 : ℝ)) := tendsto_nhdsWithin_iff.mpr
      ⟨hr_tend0, Eventually.of_forall fun n ↦ mem_compl_singleton_iff.mpr (hr_pos n).ne'⟩
    let g : ℕ → ℝ → Z₂ := fun n s ↦ (r n)⁻¹ •
      (iteratedFDeriv ℝ m (Φ s) (p + r n • v 0) (Fin.tail v) -
        iteratedFDeriv ℝ m (Φ s) p (Fin.tail v))
    have hg_meas : ∀ n : ℕ, StronglyMeasurable (g n) := fun n ↦
      ((ih (by omega) _ (hr_mem n) (Fin.tail v)).sub
        (ih (by omega) p hp (Fin.tail v))).const_smul (r n)⁻¹
    refine stronglyMeasurable_of_tendsto atTop hg_meas (tendsto_pi_nhds.mpr fun s ↦ ?_)
    let ev_tail : (Z₁ [×m]→L[ℝ] Z₂) →L[ℝ] Z₂ :=
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin m ↦ Z₁) Z₂ (Fin.tail v)
    have hdiff_m : DifferentiableAt ℝ (iteratedFDeriv ℝ m (Φ s)) p :=
      ((hΦ_cd s).contDiffAt (hU.mem_nhds hp)).differentiableAt_iteratedFDeriv (by norm_cast)
    have hline : HasDerivAt (fun t : ℝ ↦ p + t • v 0) ((1 : ℝ) • v 0) 0 :=
      ((hasDerivAt_id (0 : ℝ)).smul_const (v 0)).const_add p
    have hd1 : HasFDerivAt (fun x : Z₁ ↦ ev_tail (iteratedFDeriv ℝ m (Φ s) x))
        (ev_tail.comp (fderiv ℝ (iteratedFDeriv ℝ m (Φ s)) p)) (p + (0 : ℝ) • v 0) := by
      rw [zero_smul, add_zero]; exact ev_tail.hasFDerivAt.comp p hdiff_m.hasFDerivAt
    have hcomp : HasDerivAt (fun t : ℝ ↦ ev_tail (iteratedFDeriv ℝ m (Φ s) (p + t • v 0)))
        (iteratedFDeriv ℝ (m + 1) (Φ s) p v) 0 := by
      refine (hd1.comp_hasDerivAt (0 : ℝ) hline).congr_deriv ?_
      rw [one_smul, ← Fin.cons_self_tail v, iteratedFDeriv_succ_apply_left]; rfl
    simpa [Function.comp_def, g, ev_tail] using
      (hasDerivAt_iff_tendsto_slope_zero.mp hcomp).comp hr_nhdsNe

private lemma norm_evalCLM_le_one {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (s : ℝ) :
    ‖BoundedContinuousFunction.evalCLM ℝ (α := ℝ) (β := X) s‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by
    simpa [one_mul] using z.norm_coe_le_norm s

private lemma loc_bdd_of_eps_add_c {X : Type*} [NormedAddCommGroup X] {c ε : ℝ → ℝ}
    (hc_cont : Continuous c) (hε_cont : Continuous ε) {g : ℝ → X} {C_g : ℝ}
    (hg_bd : ∀ s : ℝ, ‖g s‖ ≤ C_g * (ε s + c s)) (a b : ℝ) :
    ∃ K : ℝ, ∀ s ∈ uIcc a b, ‖g s‖ ≤ K := by
  obtain ⟨K, hK⟩ := (isCompact_uIcc (a := a) (b := b)).exists_bound_of_continuousOn
    (continuous_const.mul (hε_cont.add hc_cont) : Continuous fun s ↦ C_g * (ε s + c s)).continuousOn
  exact ⟨K, fun s hs ↦ (hg_bd s).trans ((le_abs_self _).trans (hK s hs))⟩

private lemma hasFDerivWithinAt_of_norm_sub_sq_le {Z₁ Z₂ : Type*}
    [NormedAddCommGroup Z₁] [NormedSpace ℝ Z₁] [NormedAddCommGroup Z₂] [NormedSpace ℝ Z₂]
    {U : Set Z₁} {g : Z₁ → Z₂} {L' : Z₁ →L[ℝ] Z₂} {p : Z₁} {B : ℝ}
    (hbd : ∀ q ∈ U, ‖g q - g p - L' (q - p)‖ ≤ B * ‖q - p‖ ^ 2) :
    HasFDerivWithinAt g L' U p := by
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc; set B₁ := max B 0 + 1
  have hB₁_pos : 0 < B₁ := by positivity
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds p (div_pos hc hB₁_pos))] with q hqU hqB
  have hqp_lt : ‖q - p‖ < c / B₁ := by simpa [Metric.mem_ball, dist_eq_norm] using hqB
  calc ‖g q - g p - L' (q - p)‖
      ≤ B * ‖q - p‖ ^ 2 := hbd q hqU
    _ ≤ B₁ * ‖q - p‖ ^ 2 :=
        mul_le_mul_of_nonneg_right ((le_max_left B 0).trans (by linarith)) (sq_nonneg _)
    _ = (B₁ * ‖q - p‖) * ‖q - p‖ := by ring
    _ ≤ c * ‖q - p‖ := mul_le_mul_of_nonneg_right
        ((mul_lt_mul_of_pos_left hqp_lt hB₁_pos).le.trans_eq (mul_div_cancel₀ c hB₁_pos.ne'))
        (norm_nonneg _)

private lemma contDiffOn_jointPointwiseResidual {E X Y : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {S : Set E} {A₀ : X →L[ℝ] X} {F : E × X → X} {y₀ w₀ : E → X} {ev : Y →L[ℝ] X} {N : ℕ}
    (hF_cd : ContDiffOn ℝ (N : ℕ∞) F (S ×ˢ univ))
    (hy₀_cd : ContDiffOn ℝ (N : ℕ∞) y₀ S) (hw₀_cd : ContDiffOn ℝ (N : ℕ∞) w₀ S) :
    ContDiffOn ℝ (N : ℕ∞) (jointPointwiseResidual A₀ F y₀ w₀ ev) (S ×ˢ univ) := by
  have hy_fst : ContDiffOn ℝ (N : ℕ∞) (fun p : E × Y ↦ y₀ p.1) (S ×ˢ univ) :=
    hy₀_cd.comp (ContinuousLinearMap.fst ℝ E Y).contDiff.contDiffOn fun _ hp ↦ hp.1
  have hw_fst : ContDiffOn ℝ (N : ℕ∞) (fun p : E × Y ↦ w₀ p.1) (S ×ˢ univ) :=
    hw₀_cd.comp (ContinuousLinearMap.fst ℝ E Y).contDiff.contDiffOn fun _ hp ↦ hp.1
  have harg : ContDiffOn ℝ (N : ℕ∞) (fun p : E × Y ↦ (p.1, y₀ p.1 + ev p.2)) (S ×ˢ univ) :=
    (ContinuousLinearMap.fst ℝ E Y).contDiff.contDiffOn.prodMk
      (hy_fst.add (ev.comp (ContinuousLinearMap.snd ℝ E Y)).contDiff.contDiffOn)
  exact (((A₀.contDiff.comp_contDiffOn hy_fst).add
    (hF_cd.comp harg fun _ hp ↦ ⟨hp.1, mem_univ _⟩)).sub hw_fst).congr fun p _ ↦ by
      simp [jointPointwiseResidual_apply]

private lemma iteratedFDeriv_pse_residual_eq {E X : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {S : Set E} (hS : IsOpen S) {A₀ : X →L[ℝ] X} {F : E × X → X} {y₀ w₀ : E → X} {k i : ℕ}
    (hi : i ≤ k + 1) (hF_cd : ContDiffOn ℝ ((k + 1 : ℕ) : ℕ∞) F (S ×ˢ univ))
    (hy₀_cd : ContDiffOn ℝ ((k + 1 : ℕ) : ℕ∞) y₀ S)
    (hw₀_cd : ContDiffOn ℝ ((k + 1 : ℕ) : ℕ∞) w₀ S) {lam : E} (hlam : lam ∈ S) :
    iteratedFDeriv ℝ i (fun μ ↦ w₀ μ - A₀ (y₀ μ) - F (μ, y₀ μ)) lam =
      iteratedFDeriv ℝ i w₀ lam -
        A₀.compContinuousMultilinearMap (iteratedFDeriv ℝ i y₀ lam) -
        iteratedFDeriv ℝ i (fun μ ↦ F (μ, y₀ μ)) lam := by
  have hy_at : ContDiffAt ℝ (i : ℕ∞) y₀ lam :=
    (hy₀_cd.contDiffAt (hS.mem_nhds hlam)).of_le (by norm_cast)
  have hw_at : ContDiffAt ℝ (i : ℕ∞) w₀ lam :=
    (hw₀_cd.contDiffAt (hS.mem_nhds hlam)).of_le (by norm_cast)
  have hAy_at : ContDiffAt ℝ (i : ℕ∞) (fun μ ↦ A₀ (y₀ μ)) lam :=
    A₀.contDiff.contDiffAt.comp lam hy_at
  have hFy_at : ContDiffAt ℝ (i : ℕ∞) (fun μ ↦ F (μ, y₀ μ)) lam :=
    ((hF_cd.contDiffAt ((hS.prod isOpen_univ).mem_nhds ⟨hlam, mem_univ _⟩)).of_le
      (by norm_cast)).comp lam (contDiffAt_id.prodMk hy_at)
  have h1 := iteratedFDeriv_sub_apply (f := fun μ ↦ w₀ μ - A₀ (y₀ μ))
    (g := fun μ ↦ F (μ, y₀ μ)) (hw_at.sub hAy_at) hFy_at
  have h2 := iteratedFDeriv_sub_apply (f := w₀) (g := fun μ ↦ A₀ (y₀ μ)) hw_at hAy_at
  have h3 := A₀.iteratedFDeriv_comp_left hy_at (le_rfl : (i : ℕ∞ω) ≤ (i : ℕ∞))
  change iteratedFDeriv ℝ i (fun μ ↦ w₀ μ - A₀ (y₀ μ) - F (μ, y₀ μ)) lam = _ at h1
  change iteratedFDeriv ℝ i (fun μ ↦ w₀ μ - A₀ (y₀ μ)) lam = _ at h2
  change iteratedFDeriv ℝ i (fun μ ↦ A₀ (y₀ μ)) lam = _ at h3
  rw [h1, h2, h3]

section CompleteLift
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

private lemma integrable_and_norm_odeGreenIntegral_le_of_eps_add_c
    {A P : ℝ → X →L[ℝ] X} {c ε : ℝ → ℝ} (hA : Continuous A) (hP : Continuous P)
    (hc_int : ∀ t : ℝ, Integrable (fun s ↦ c s * ‖odeGreenKernel A P t s‖))
    (hq_bdd : BddAbove (Set.range fun t : ℝ ↦ ∫ s, c s * ‖odeGreenKernel A P t s‖))
    (hε_int : ∀ t : ℝ, Integrable (fun s ↦ ε s * ‖odeGreenKernel A P t s‖))
    (hL_bdd : BddAbove (Set.range fun t : ℝ ↦ ∫ s, ε s * ‖odeGreenKernel A P t s‖))
    {g : ℝ → X} (hg_meas : StronglyMeasurable g) {C_g : ℝ} (hCg : 0 ≤ C_g)
    (hg_bd : ∀ s : ℝ, ‖g s‖ ≤ C_g * (ε s + c s)) (t : ℝ) :
    Integrable (fun s ↦ odeGreenKernel A P t s (g s)) ∧
      ‖odeGreenIntegral A P g t‖ ≤ C_g * (odeErrorConst A P ε + odeContractionConst A P c) := by
  have hw_eq : (fun s ↦ C_g * (ε s + c s) * ‖odeGreenKernel A P t s‖) =
      fun s ↦ C_g * (ε s * ‖odeGreenKernel A P t s‖ + c s * ‖odeGreenKernel A P t s‖) :=
    funext fun s ↦ by ring
  have hw_int : Integrable (fun s ↦ C_g * (ε s + c s) * ‖odeGreenKernel A P t s‖) := by
    rw [hw_eq]; exact ((hε_int t).add (hc_int t)).const_mul C_g
  obtain ⟨hg_int, hnorm⟩ := integrable_odeGreenKernel_apply hA hP hg_meas hg_bd hw_int
  refine ⟨hg_int, hnorm.trans ?_⟩
  rw [hw_eq, integral_const_mul, integral_add (hε_int t) (hc_int t)]
  exact mul_le_mul_of_nonneg_left (add_le_add (le_ciSup hL_bdd t) (le_ciSup hq_bdd t)) hCg

private def liftGreenMultilinear {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {A P : ℝ → X →L[ℝ] X} {c ε : ℝ → ℝ} (hA : Continuous A) (hP : Continuous P)
    (hc_cont : Continuous c)
    (hc_int : ∀ t : ℝ, Integrable (fun s ↦ c s * ‖odeGreenKernel A P t s‖))
    (hq_bdd : BddAbove (Set.range fun t : ℝ ↦ ∫ s, c s * ‖odeGreenKernel A P t s‖))
    (hε_cont : Continuous ε)
    (hε_int : ∀ t : ℝ, Integrable (fun s ↦ ε s * ‖odeGreenKernel A P t s‖))
    (hL_bdd : BddAbove (Set.range fun t : ℝ ↦ ∫ s, ε s * ‖odeGreenKernel A P t s‖))
    {m : ℕ} (Ψ : ℝ → Z [×m]→L[ℝ] X)
    (hΨ_meas : ∀ v : Fin m → Z, StronglyMeasurable (fun s ↦ Ψ s v))
    {C_Ψ : ℝ} (hC_Ψ : 0 ≤ C_Ψ) (hΨ_bd : ∀ s : ℝ, ‖Ψ s‖ ≤ C_Ψ * (ε s + c s)) :
    Z [×m]→L[ℝ] (ℝ →ᵇ X) := by
  have hv_bd : ∀ (v : Fin m → Z) (s : ℝ), ‖Ψ s v‖ ≤ (C_Ψ * ∏ r, ‖v r‖) * (ε s + c s) := fun v s ↦
    ((Ψ s).le_opNorm v).trans ((mul_le_mul_of_nonneg_right (hΨ_bd s)
      (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)).trans_eq (by ring))
  have hv_int := fun (v : Fin m → Z) (t : ℝ) ↦
    integrable_and_norm_odeGreenIntegral_le_of_eps_add_c hA hP hc_int hq_bdd hε_int hL_bdd
      (hΨ_meas v) (mul_nonneg hC_Ψ (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)) (hv_bd v) t
  let toFun : (Fin m → Z) → (ℝ →ᵇ X) := fun v ↦
    odeGreenIntegralBCF hA hP (hΨ_meas v) (loc_bdd_of_eps_add_c hc_cont hε_cont (hv_bd v))
      (fun t ↦ (hv_int v t).1) (fun t ↦ (hv_int v t).2)
  let M_raw : MultilinearMap (RingHom.id ℝ) (fun _ : Fin m ↦ Z) (ℝ →ᵇ X) :=
    { toFun := toFun
      map_update_add' := by
        intro dec v idx x₁ x₂; ext t; simp only [toFun, odeGreenIntegralBCF_apply, add_apply]
        have hcongr : (fun s ↦ Ψ s (@Function.update _ _ dec v idx (x₁ + x₂))) =
            (fun s ↦ Ψ s (@Function.update _ _ dec v idx x₁)) +
              fun s ↦ Ψ s (@Function.update _ _ dec v idx x₂) :=
          funext fun s ↦ (Ψ s).toMultilinearMap.map_update_add' v idx x₁ x₂
        rw [hcongr]; exact odeGreenIntegral_add (hv_int _ t).1 (hv_int _ t).1
      map_update_smul' := by
        intro dec v idx r x; ext t; simp only [toFun, odeGreenIntegralBCF_apply]
        have hcongr : (fun s ↦ Ψ s (@Function.update _ _ dec v idx (r • x))) =
            r • fun s ↦ Ψ s (@Function.update _ _ dec v idx x) :=
          funext fun s ↦ (Ψ s).toMultilinearMap.map_update_smul' v idx r x
        rw [hcongr]; exact odeGreenIntegral_smul r _ t }
  exact M_raw.mkContinuous (C_Ψ * (odeErrorConst A P ε + odeContractionConst A P c)) fun v ↦ by
    change ‖toFun v‖ ≤ _; exact (norm_odeGreenIntegralBCF_le _ _ _ _ _ _).trans_eq (by ring)

private lemma liftGreenMultilinear_apply {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {A P : ℝ → X →L[ℝ] X} {c ε : ℝ → ℝ} (hA : Continuous A) (hP : Continuous P)
    (hc_cont : Continuous c)
    (hc_int : ∀ t : ℝ, Integrable (fun s ↦ c s * ‖odeGreenKernel A P t s‖))
    (hq_bdd : BddAbove (Set.range fun t : ℝ ↦ ∫ s, c s * ‖odeGreenKernel A P t s‖))
    (hε_cont : Continuous ε)
    (hε_int : ∀ t : ℝ, Integrable (fun s ↦ ε s * ‖odeGreenKernel A P t s‖))
    (hL_bdd : BddAbove (Set.range fun t : ℝ ↦ ∫ s, ε s * ‖odeGreenKernel A P t s‖))
    {m : ℕ} (Ψ : ℝ → Z [×m]→L[ℝ] X)
    (hΨ_meas : ∀ v : Fin m → Z, StronglyMeasurable (fun s ↦ Ψ s v))
    {C_Ψ : ℝ} (hC_Ψ : 0 ≤ C_Ψ) (hΨ_bd : ∀ s : ℝ, ‖Ψ s‖ ≤ C_Ψ * (ε s + c s))
    (v : Fin m → Z) (t : ℝ) :
    liftGreenMultilinear hA hP hc_cont hc_int hq_bdd hε_cont hε_int hL_bdd
        Ψ hΨ_meas hC_Ψ hΨ_bd v t = odeGreenIntegral A P (fun s ↦ Ψ s v) t := rfl
end CompleteLift
end PrivateHelpers

/-! ### 2. Joint and partial $C^k$ regularity of $\mathcal{T}$ and main smoothness theorem -/

section WithSmoothHyps

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  {S : Set E} (hS : IsOpen S) {k : ℕ} (hk : 1 ≤ k) {C₀ : ℝ} (hC₀ : 0 < C₀)
  {A P : ℝ → X →L[ℝ] X} {f : E → ℝ × X → X} {c ε : ℝ → ℝ} {y : E → ℝ → X}
  (hA : Continuous A) (hP : Continuous P) (hf_cont : ∀ lam ∈ S, Continuous (f lam))
  (hc_cont : Continuous c) (hc_nonneg : ∀ s : ℝ, 0 ≤ c s)
  (hf_lip : ∀ lam ∈ S, ∀ s : ℝ, ∀ x₁ x₂ : X, ‖f lam (s, x₁) - f lam (s, x₂)‖ ≤ c s * ‖x₁ - x₂‖)
  (hc_int : ∀ t : ℝ, Integrable (fun s ↦ c s * ‖odeGreenKernel A P t s‖))
  (hq_bdd : BddAbove (Set.range fun t : ℝ ↦ ∫ s, c s * ‖odeGreenKernel A P t s‖))
  (hε_cont : Continuous ε) (hε_pos : ∀ s : ℝ, 0 < ε s)
  (hε_int : ∀ t : ℝ, Integrable (fun s ↦ ε s * ‖odeGreenKernel A P t s‖))
  (hL_bdd : BddAbove (Set.range fun t : ℝ ↦ ∫ s, ε s * ‖odeGreenKernel A P t s‖))
  (hy_pse : ∀ lam ∈ S, ∀ s : ℝ, ‖deriv (y lam) s - A s (y lam s) - f lam (s, y lam s)‖ ≤ ε s)
  (hf_cd : ∀ t : ℝ, ContDiffOn ℝ ((k + 1 : ℕ) : ℕ∞)
    (fun p : E × X ↦ f p.1 (t, p.2)) (S ×ˢ univ))
  (hf_bd : ∀ i j : ℕ, 2 ≤ i → i ≤ k + 1 → j ≤ i → ∀ lam ∈ S, ∀ t : ℝ, ∀ x : X,
    ‖mixedPartialFDeriv (i - j) j (fun p : E × X ↦ f p.1 (t, p.2)) lam x‖ ≤ C₀ * ε t)
  (hy_lam_cd : ∀ t : ℝ, ContDiffOn ℝ ((k + 1 : ℕ) : ℕ∞) (fun lam ↦ y lam t) S)
  (hy'_lam_cd : ∀ t : ℝ, ContDiffOn ℝ ((k + 1 : ℕ) : ℕ∞) (fun lam ↦ deriv (y lam) t) S)
  (hpse_deriv : ∀ i : ℕ, 1 ≤ i → i ≤ k + 1 → ∀ t : ℝ, ∀ lam ∈ S,
    ‖iteratedFDeriv ℝ i (fun μ ↦ deriv (y μ) t) lam -
        (A t).compContinuousMultilinearMap (iteratedFDeriv ℝ i (fun μ ↦ y μ t) lam) -
        iteratedFDeriv ℝ i (fun μ ↦ f μ (t, y μ t)) lam‖ ≤ C₀ * ε t)
  (hy_loc_bd : ∀ lam₀ ∈ S, ∃ M > 1, ∃ S₀ ∈ 𝓝 lam₀, ∀ lam ∈ S₀, ∀ i : ℕ, 1 ≤ i → i ≤ k + 1 →
    ∀ t : ℝ, ‖iteratedFDeriv ℝ i (fun μ ↦ y μ t) lam‖ ≤ M)

section WithDiff
variable (hy_diff : ∀ lam ∈ S, Differentiable ℝ (y lam))
include hS hk hC₀ hA hP hf_cont hc_cont hc_nonneg hf_lip hc_int hq_bdd hε_cont hε_pos hε_int
  hL_bdd hy_pse hf_cd hf_bd hy_lam_cd hy'_lam_cd hpse_deriv hy_loc_bd hy_diff

private lemma exists_local_hasFTaylorSeriesUpToOn_odeShadowingOp
    (lam₀ : E) (hlam₀ : lam₀ ∈ S) (z₀ : ℝ →ᵇ X) :
    ∃ (U_loc : Set (E × (ℝ →ᵇ X)))
      (P_T : E × (ℝ →ᵇ X) → FormalMultilinearSeries ℝ (E × (ℝ →ᵇ X)) (ℝ →ᵇ X)),
      IsOpen U_loc ∧ (lam₀, z₀) ∈ U_loc ∧ U_loc ⊆ S ×ˢ univ ∧
        HasFTaylorSeriesUpToOn (k : ℕ∞) (Function.uncurry (odeShadowingOp A P f y)) P_T U_loc ∧
        ∀ m ≤ k, ∀ p ∈ U_loc, ∀ (v : Fin m → E × (ℝ →ᵇ X)) (t : ℝ),
          P_T p m v t = odeGreenIntegral A P
            (fun s ↦ iteratedFDeriv ℝ m
              (jointPointwiseResidual (A s) (fun q : E × X ↦ f q.1 (s, q.2))
                (fun μ ↦ y μ s) (fun μ ↦ deriv (y μ) s)
                (BoundedContinuousFunction.evalCLM ℝ s)) p v) t := by
  obtain ⟨M, hM, S₀, hS₀_nhds, hS₀_bd⟩ := hy_loc_bd lam₀ hlam₀
  obtain ⟨δ, hδ, hB_sub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem (hS.mem_nhds hlam₀) hS₀_nhds)
  let B_E : Set E := Metric.ball lam₀ δ
  have hBE_S : B_E ⊆ S := fun lam hlam ↦ (hB_sub hlam).1
  have hBE_S₀ : B_E ⊆ S₀ := fun lam hlam ↦ (hB_sub hlam).2
  let U_loc : Set (E × (ℝ →ᵇ X)) := B_E ×ˢ Metric.ball z₀ 1
  have hU_open : IsOpen U_loc := Metric.isOpen_ball.prod Metric.isOpen_ball
  have hU_conv : Convex ℝ U_loc := (convex_ball lam₀ δ).prod (convex_ball z₀ 1)
  have hp₀_mem : (lam₀, z₀) ∈ U_loc := ⟨Metric.mem_ball_self hδ, Metric.mem_ball_self zero_lt_one⟩
  have hU_sub : U_loc ⊆ S ×ˢ univ := fun p hp ↦ ⟨hBE_S hp.1, mem_univ _⟩
  let M_pt : ℝ → E × (ℝ →ᵇ X) → X := fun s ↦
    jointPointwiseResidual (A s) (fun q : E × X ↦ f q.1 (s, q.2))
      (fun μ ↦ y μ s) (fun μ ↦ deriv (y μ) s) (BoundedContinuousFunction.evalCLM ℝ s)
  let K_jet : ℝ := jointResidualFactor C₀ M (‖z₀‖ + 1) k
  have hK_nonneg : 0 ≤ K_jet := jointResidualFactor_nonneg hC₀.le hM.le (by positivity) k
  have hLq_nonneg : 0 ≤ odeErrorConst A P ε + odeContractionConst A P c :=
    add_nonneg ((integral_nonneg fun s ↦ mul_nonneg (hε_pos s).le (norm_nonneg _)).trans
      (le_ciSup hL_bdd 0))
      ((integral_nonneg fun s ↦ mul_nonneg (hc_nonneg s) (norm_nonneg _)).trans
      (le_ciSup hq_bdd 0))
  have hjet : ∀ s : ℝ, ContDiffOn ℝ ((k + 1 : ℕ) : ℕ∞) (M_pt s) (S ×ˢ univ) ∧
      ∀ m ≤ k + 1, ∀ p ∈ U_loc, ‖iteratedFDeriv ℝ m (M_pt s) p‖ ≤ K_jet * (ε s + c s) := fun s ↦
    contDiffOn_and_norm_iteratedFDeriv_jointPointwiseResidual_le hS hBE_S
      (norm_evalCLM_le_one s) hk hC₀.le (hε_pos s).le (hc_nonneg s) hM.le zero_le_one z₀
      (hf_cd s) (fun lam hlam ↦ hf_lip lam (hBE_S hlam) s)
      (fun m l hm2 hm_le hl lam hlam x ↦ hf_bd m l hm2 hm_le hl lam (hBE_S hlam) s x)
      (hy_lam_cd s) (hy'_lam_cd s)
      (fun lam hlam j hj1 hj_le ↦ hS₀_bd lam (hBE_S₀ hlam) j hj1 hj_le s)
      (fun lam hlam ↦ hy_pse lam (hBE_S hlam) s)
      (fun lam hlam j hj1 hj_le ↦ by
        rw [iteratedFDeriv_pse_residual_eq hS hj_le (hf_cd s) (hy_lam_cd s) (hy'_lam_cd s)
          (hBE_S hlam)]
        exact hpse_deriv j hj1 hj_le s lam (hBE_S hlam))
  have hM_meas0 : ∀ p ∈ S ×ˢ (univ : Set (ℝ →ᵇ X)), StronglyMeasurable (fun s ↦ M_pt s p) := by
    rintro ⟨lam, z⟩ ⟨hlam, -⟩; have hy_cont := (hy_diff lam hlam).continuous
    have hM_eq : (fun s ↦ M_pt s (lam, z)) =
        fun s ↦ A s (y lam s) + f lam (s, y lam s + z s) - deriv (y lam) s :=
      funext fun s ↦ by simp [M_pt]
    rw [hM_eq]; exact (((hA.clm_apply hy_cont).add ((hf_cont lam hlam).comp
      (continuous_id.prodMk (hy_cont.add z.continuous)))).stronglyMeasurable).sub
      (stronglyMeasurable_deriv (y lam))
  have hM_meas := stronglyMeasurable_iteratedFDeriv_apply (hS.prod isOpen_univ)
    (fun s ↦ (hjet s).1) hM_meas0
  let P_T : E × (ℝ →ᵇ X) → FormalMultilinearSeries ℝ (E × (ℝ →ᵇ X)) (ℝ →ᵇ X) := fun p m ↦ by
    classical
    exact if h : p ∈ U_loc ∧ m ≤ k + 1 then
      liftGreenMultilinear hA hP hc_cont hc_int hq_bdd hε_cont hε_int hL_bdd
        (fun s ↦ iteratedFDeriv ℝ m (M_pt s) p)
        (hM_meas m h.2 p (hU_sub h.1)) hK_nonneg (fun s ↦ (hjet s).2 m h.2 p h.1)
    else 0
  have hPT_eval : ∀ {p : E × (ℝ →ᵇ X)} (hp : p ∈ U_loc) {m : ℕ} (hm : m ≤ k + 1)
      (v : Fin m → E × (ℝ →ᵇ X)) (t : ℝ),
      P_T p m v t = odeGreenIntegral A P (fun s ↦ iteratedFDeriv ℝ m (M_pt s) p v) t := by
    intro p hp m hm v t
    have hPT_eq : P_T p m = liftGreenMultilinear hA hP hc_cont hc_int hq_bdd
        hε_cont hε_int hL_bdd (fun s ↦ iteratedFDeriv ℝ m (M_pt s) p)
        (hM_meas m hm p (hU_sub hp)) hK_nonneg (fun s ↦ (hjet s).2 m hm p hp) := by
      dsimp only [P_T]; split_ifs with h
      · rfl
      · exact absurd ⟨hp, hm⟩ h
    rw [hPT_eq]; exact liftGreenMultilinear_apply hA hP hc_cont hc_int hq_bdd hε_cont
      hε_int hL_bdd _ _ _ _ v t
  have hPT_int : ∀ {p : E × (ℝ →ᵇ X)} (hp : p ∈ U_loc) {m : ℕ} (hm : m ≤ k + 1)
      (v : Fin m → E × (ℝ →ᵇ X)) (t : ℝ),
      Integrable (fun s ↦ odeGreenKernel A P t s (iteratedFDeriv ℝ m (M_pt s) p v)) := by
    intro p hp m hm v t
    have hprod0 : 0 ≤ ∏ r : Fin m, ‖v r‖ := Finset.prod_nonneg fun _ _ ↦ norm_nonneg _
    refine (integrable_and_norm_odeGreenIntegral_le_of_eps_add_c hA hP hc_int hq_bdd hε_int hL_bdd
      (hM_meas m hm p (hU_sub hp) v) (mul_nonneg hK_nonneg hprod0) (fun s ↦ ?_) t).1
    exact ((iteratedFDeriv ℝ m (M_pt s) p).le_opNorm v).trans
      ((mul_le_mul_of_nonneg_right ((hjet s).2 m hm p hp) hprod0).trans_eq (by ring))
  refine ⟨U_loc, P_T, hU_open, hp₀_mem, hU_sub, ⟨?_, ?_, ?_⟩,
    fun m hm p hp v t ↦ hPT_eval hp (by omega) v t⟩
  · rintro ⟨lam, z⟩ hp; have hlamS : lam ∈ S := (hU_sub hp).1; ext t
    change P_T (lam, z) 0 0 t = odeShadowingOp A P f y lam z t
    rw [hPT_eval hp (Nat.zero_le _), odeShadowingOp_apply hA hP (hf_cont lam hlamS) hc_cont
      hc_nonneg (hf_lip lam hlamS) hc_int hq_bdd hε_cont hε_int hL_bdd (hy_diff lam hlamS)
      (hy_pse lam hlamS) z t, odeShadowingOpFun_apply]
    congr 1; ext s; simp [M_pt]
  · intro m hm_lt p hp
    have hm_lt_nat : m < k := by exact_mod_cast hm_lt
    have hm1 : m + 1 ≤ k + 1 := by omega
    have hm2 : 2 + m ≤ k + 1 := by omega
    refine hasFDerivWithinAt_of_norm_sub_sq_le
      (B := K_jet * (odeErrorConst A P ε + odeContractionConst A P c)) fun q hq ↦ ?_
    refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v ↦ ?_
    have hprod0 : 0 ≤ ∏ r : Fin m, ‖v r‖ := Finset.prod_nonneg fun _ _ ↦ norm_nonneg _
    have hb0 : 0 ≤ K_jet * (odeErrorConst A P ε + odeContractionConst A P c) *
        ‖q - p‖ ^ 2 * ∏ r, ‖v r‖ := by positivity
    refine (BoundedContinuousFunction.norm_le hb0).mpr fun t ↦ ?_
    simp only [sub_apply, ContinuousMultilinearMap.curryLeft_apply]
    have hint12 : Integrable (fun s ↦ odeGreenKernel A P t s
        (((fun s ↦ iteratedFDeriv ℝ m (M_pt s) q v) -
          fun s ↦ iteratedFDeriv ℝ m (M_pt s) p v) s)) :=
      ((hPT_int hq (by omega) v t).sub (hPT_int hp (by omega) v t)).congr
        (Eventually.of_forall fun s ↦ by simp [Pi.sub_apply, map_sub])
    rw [hPT_eval hq (by omega) v t, hPT_eval hp (by omega) v t,
      hPT_eval hp hm1 (Fin.cons (q - p) v) t,
      ← odeGreenIntegral_sub (hPT_int hq (by omega) v t) (hPT_int hp (by omega) v t),
      ← odeGreenIntegral_sub hint12 (hPT_int hp hm1 (Fin.cons (q - p) v) t)]
    let Δ : ℝ → X := fun s ↦ iteratedFDeriv ℝ m (M_pt s) q v -
      iteratedFDeriv ℝ m (M_pt s) p v -
      iteratedFDeriv ℝ (m + 1) (M_pt s) p (Fin.cons (q - p) v)
    have hΔ_meas : StronglyMeasurable Δ :=
      ((hM_meas m (by omega) q (hU_sub hq) v).sub (hM_meas m (by omega) p (hU_sub hp) v)).sub
        (hM_meas (m + 1) hm1 p (hU_sub hp) (Fin.cons (q - p) v))
    have hΔ_bd : ∀ s : ℝ, ‖Δ s‖ ≤ (K_jet * ‖q - p‖ ^ 2 * ∏ r, ‖v r‖) * (ε s + c s) := fun s ↦ by
      have hΦ_c2 : ContDiffOn ℝ (2 : ℕ∞) (iteratedFDeriv ℝ m (M_pt s)) U_loc := fun x hx ↦
        (((hjet s).1.contDiffAt ((hS.prod isOpen_univ).mem_nhds (hU_sub hx))).iteratedFDeriv_right
          (m := ((2 : ℕ) : ℕ∞ω)) (by
            change ((2 : ℕ) : ℕ∞ω) + (m : ℕ∞ω) ≤ ((k + 1 : ℕ) : ℕ∞ω)
            exact_mod_cast hm2)).contDiffWithinAt
      have hΦ_bd2 : ∀ x ∈ U_loc,
          ‖iteratedFDeriv ℝ 2 (iteratedFDeriv ℝ m (M_pt s)) x‖ ≤ K_jet * (ε s + c s) :=
        fun x hx ↦ by
          rw [TauCeti.norm_iteratedFDeriv_iteratedFDeriv]; exact (hjet s).2 (2 + m) hm2 x hx
      have hrem := norm_sub_fderiv_le_of_norm_iteratedFDeriv_two_le hU_open hU_conv
        hΦ_c2 hΦ_bd2 hp hq
      have hΔ_eq : Δ s = (iteratedFDeriv ℝ m (M_pt s) q - iteratedFDeriv ℝ m (M_pt s) p -
          fderiv ℝ (iteratedFDeriv ℝ m (M_pt s)) p (q - p)) v := by
        simp [Δ, iteratedFDeriv_succ_apply_left]
      rw [hΔ_eq]; exact (ContinuousMultilinearMap.le_opNorm _ v).trans
        ((mul_le_mul_of_nonneg_right hrem hprod0).trans_eq (by ring))
    exact (integrable_and_norm_odeGreenIntegral_le_of_eps_add_c hA hP hc_int hq_bdd hε_int hL_bdd
      hΔ_meas (by positivity) hΔ_bd t).2.trans_eq (by ring)
  · intro m hm_le
    have hm_le_nat : m ≤ k := by exact_mod_cast hm_le
    have hm1 : 1 + m ≤ k + 1 := by omega
    refine (LipschitzOnWith.of_dist_le_mul
      (K := Real.toNNReal (K_jet * (odeErrorConst A P ε + odeContractionConst A P c)))
      fun q hq p hp ↦ ?_).continuousOn
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (mul_nonneg hK_nonneg hLq_nonneg)]
    refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v ↦ ?_
    have hprod0 : 0 ≤ ∏ r : Fin m, ‖v r‖ := Finset.prod_nonneg fun _ _ ↦ norm_nonneg _
    have hb0 : 0 ≤ K_jet * (odeErrorConst A P ε + odeContractionConst A P c) *
        ‖q - p‖ * ∏ r, ‖v r‖ := by positivity
    refine (BoundedContinuousFunction.norm_le hb0).mpr fun t ↦ ?_
    simp only [sub_apply]
    rw [hPT_eval hq (by omega) v t, hPT_eval hp (by omega) v t,
      ← odeGreenIntegral_sub (hPT_int hq (by omega) v t) (hPT_int hp (by omega) v t)]
    let Δ₁ : ℝ → X := fun s ↦ iteratedFDeriv ℝ m (M_pt s) q v - iteratedFDeriv ℝ m (M_pt s) p v
    have hΔ₁_meas : StronglyMeasurable Δ₁ :=
      (hM_meas m (by omega) q (hU_sub hq) v).sub (hM_meas m (by omega) p (hU_sub hp) v)
    have hΔ₁_bd : ∀ s : ℝ, ‖Δ₁ s‖ ≤ (K_jet * ‖q - p‖ * ∏ r, ‖v r‖) * (ε s + c s) := fun s ↦ by
      have hdiff_on : ∀ x ∈ U_loc, DifferentiableAt ℝ (iteratedFDeriv ℝ m (M_pt s)) x :=
        fun x hx ↦ (((hjet s).1).contDiffAt
          ((hS.prod isOpen_univ).mem_nhds (hU_sub hx))).differentiableAt_iteratedFDeriv
          (by norm_cast; omega)
      have hbd1 : ∀ x ∈ U_loc,
          ‖fderiv ℝ (iteratedFDeriv ℝ m (M_pt s)) x‖ ≤ K_jet * (ε s + c s) := fun x hx ↦ by
        rw [← norm_iteratedFDeriv_one, TauCeti.norm_iteratedFDeriv_iteratedFDeriv]
        exact (hjet s).2 (1 + m) hm1 x hx
      have hmv := hU_conv.norm_image_sub_le_of_norm_fderiv_le hdiff_on hbd1 hp hq
      change ‖(iteratedFDeriv ℝ m (M_pt s) q - iteratedFDeriv ℝ m (M_pt s) p) v‖ ≤ _
      exact (ContinuousMultilinearMap.le_opNorm _ v).trans
        ((mul_le_mul_of_nonneg_right hmv hprod0).trans_eq (by ring))
    exact (integrable_and_norm_odeGreenIntegral_le_of_eps_add_c hA hP hc_int hq_bdd hε_int hL_bdd
      hΔ₁_meas (by positivity) hΔ₁_bd t).2.trans_eq (by ring)

/-- Joint $C^k$ regularity of the uncurried shadowing operator
$(\lambda, z) \mapsto \mathcal{T}_\lambda z$ on $S \times (\mathbb{R} \to_b X)$. -/
theorem contDiffOn_uncurry_odeShadowingOp :
    ContDiffOn ℝ (k : ℕ∞) (Function.uncurry (odeShadowingOp A P f y)) (S ×ˢ univ) := by
  rintro ⟨lam₀, z₀⟩ ⟨hlam₀, -⟩ m hm
  obtain ⟨U_loc, P_T, hU_open, hp₀_mem, -, hp_taylor, -⟩ :=
    exists_local_hasFTaylorSeriesUpToOn_odeShadowingOp hS hk hC₀ hA hP hf_cont hc_cont hc_nonneg
      hf_lip hc_int hq_bdd hε_cont hε_pos hε_int hL_bdd hy_pse hf_cd hf_bd hy_lam_cd
      hy'_lam_cd hpse_deriv hy_loc_bd hy_diff lam₀ hlam₀ z₀
  exact ⟨U_loc, mem_nhdsWithin_of_mem_nhds (hU_open.mem_nhds hp₀_mem), P_T,
    hp_taylor.of_le (mod_cast hm)⟩

/-- Explicit Green-integral representation of the $i$-th state partial Fréchet derivative
$\frac{\partial^i}{\partial z^i} \mathcal{T}_\lambda z$ for $1 \le i \le k$
(`\eqref{high-deriva}`). -/
theorem iteratedFDeriv_odeShadowingOp_snd_apply {i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ k)
    {lam : E} (hlam : lam ∈ S) (z : ℝ →ᵇ X) (η : Fin i → ℝ →ᵇ X) (t : ℝ) :
    iteratedFDeriv ℝ i (odeShadowingOp A P f y lam) z η t =
      ∫ τ, odeGreenKernel A P t τ
        (iteratedFDeriv ℝ i (fun x : X ↦ f lam (τ, x)) (y lam τ + z τ) (fun r ↦ η r τ)) := by
  have hT_cd := contDiffOn_uncurry_odeShadowingOp hS hk hC₀ hA hP hf_cont hc_cont hc_nonneg
    hf_lip hc_int hq_bdd hε_cont hε_pos hε_int hL_bdd hy_pse hf_cd hf_bd hy_lam_cd
    hy'_lam_cd hpse_deriv hy_loc_bd hy_diff
  obtain ⟨U_loc, P_T, hU_open, hp_mem, -, hp_taylor, hPT_eval⟩ :=
    exists_local_hasFTaylorSeriesUpToOn_odeShadowingOp hS hk hC₀ hA hP hf_cont hc_cont hc_nonneg
      hf_lip hc_int hq_bdd hε_cont hε_pos hε_int hL_bdd hy_pse hf_cd hf_bd hy_lam_cd
      hy'_lam_cd hpse_deriv hy_loc_bd hy_diff lam hlam z
  have hT_at : ContDiffAt ℝ (i : ℕ∞) (Function.uncurry (odeShadowingOp A P f y)) (lam, z) :=
    (hT_cd.contDiffAt ((hS.prod isOpen_univ).mem_nhds ⟨hlam, mem_univ z⟩)).of_le (by norm_cast)
  have hslice := DFunLike.congr_fun (iteratedFDeriv_slice_snd (p := (lam, z)) hT_at) η
  change iteratedFDeriv ℝ i (odeShadowingOp A P f y lam) z η = _ at hslice
  have hPT_eq_iter : P_T (lam, z) i =
      iteratedFDeriv ℝ i (Function.uncurry (odeShadowingOp A P f y)) (lam, z) := by
    rw [hp_taylor.eq_iteratedFDerivWithin_of_uniqueDiffOn (mod_cast hik)
      hU_open.uniqueDiffOn hp_mem, iteratedFDerivWithin_of_isOpen i hU_open hp_mem]
  rw [hslice, ← hPT_eq_iter, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    hPT_eval i hik (lam, z) hp_mem _ t, odeGreenIntegral_def]
  congr 1; ext τ; congr 1
  let M_τ : E × (ℝ →ᵇ X) → X := jointPointwiseResidual (A τ) (fun q : E × X ↦ f q.1 (τ, q.2))
    (fun μ ↦ y μ τ) (fun μ ↦ deriv (y μ) τ) (BoundedContinuousFunction.evalCLM ℝ τ)
  have hM_cd := contDiffOn_jointPointwiseResidual (A₀ := A τ)
    (ev := BoundedContinuousFunction.evalCLM ℝ τ) (hf_cd τ) (hy_lam_cd τ) (hy'_lam_cd τ)
  have hM_at : ContDiffAt ℝ (i : ℕ∞) M_τ (lam, z) :=
    (hM_cd.contDiffAt ((hS.prod isOpen_univ).mem_nhds ⟨hlam, mem_univ z⟩)).of_le
      (by norm_cast; omega)
  have hM_slice := DFunLike.congr_fun (iteratedFDeriv_slice_snd (p := (lam, z)) hM_at) η
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply] at hM_slice
  rw [← hM_slice]
  let ev_τ : (ℝ →ᵇ X) →L[ℝ] X := BoundedContinuousFunction.evalCLM ℝ τ
  let g_τ : X → X := fun x ↦ f lam (τ, y lam τ + x)
  have hg_cd : ContDiff ℝ ((k + 1 : ℕ) : ℕ∞) g_τ :=
    (hf_cd τ).comp_contDiff (contDiff_const.prodMk (contDiff_const.add contDiff_id))
      fun x ↦ ⟨hlam, mem_univ _⟩
  have hconst_add : (fun w : ℝ →ᵇ X ↦ M_τ (lam, w)) =
      (g_τ ∘ ev_τ) + fun _ ↦ A τ (y lam τ) - deriv (y lam) τ := by
    ext w
    simp only [M_τ, jointPointwiseResidual_apply, g_τ, ev_τ, Function.comp_apply, Pi.add_apply,
      BoundedContinuousFunction.evalCLM_apply]
    abel
  rw [hconst_add, iteratedFDeriv_add_apply (f := g_τ ∘ ev_τ)
    (g := fun _ ↦ A τ (y lam τ) - deriv (y lam) τ)
    ((hg_cd.comp ev_τ.contDiff).contDiffAt.of_le (by norm_cast; omega)) contDiffAt_const,
    iteratedFDeriv_const_of_ne (by omega), Pi.zero_apply, add_zero,
    ev_τ.iteratedFDeriv_comp_right hg_cd z (by norm_cast; omega),
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  have hshift := iteratedFDeriv_comp_add_left (𝕜 := ℝ) (f := fun x : X ↦ f lam (τ, x)) i
    (y lam τ) (ev_τ z)
  change iteratedFDeriv ℝ i g_τ (ev_τ z) = _ at hshift
  rw [hshift]; rfl

/-- Explicit Green-integral representation of the $i$-th parameter partial Fréchet derivative
$\frac{\partial^i}{\partial \lambda^i} \mathcal{T}_\lambda z$ for $i \le k$
(`\eqref{high-deriva-zeta}`). -/
theorem iteratedFDeriv_odeShadowingOp_fst_apply {i : ℕ} (hik : i ≤ k)
    {lam : E} (hlam : lam ∈ S) (z : ℝ →ᵇ X) (μ : Fin i → E) (t : ℝ) :
    iteratedFDeriv ℝ i (fun ν ↦ odeShadowingOp A P f y ν z) lam μ t =
      ∫ τ, odeGreenKernel A P t τ
        (((A τ).compContinuousMultilinearMap (iteratedFDeriv ℝ i (fun ν ↦ y ν τ) lam) +
            iteratedFDeriv ℝ i (fun ν ↦ f ν (τ, y ν τ + z τ)) lam -
            iteratedFDeriv ℝ i (fun ν ↦ deriv (y ν) τ) lam) μ) := by
  have hT_cd := contDiffOn_uncurry_odeShadowingOp hS hk hC₀ hA hP hf_cont hc_cont hc_nonneg
    hf_lip hc_int hq_bdd hε_cont hε_pos hε_int hL_bdd hy_pse hf_cd hf_bd hy_lam_cd
    hy'_lam_cd hpse_deriv hy_loc_bd hy_diff
  obtain ⟨U_loc, P_T, hU_open, hp_mem, -, hp_taylor, hPT_eval⟩ :=
    exists_local_hasFTaylorSeriesUpToOn_odeShadowingOp hS hk hC₀ hA hP hf_cont hc_cont hc_nonneg
      hf_lip hc_int hq_bdd hε_cont hε_pos hε_int hL_bdd hy_pse hf_cd hf_bd hy_lam_cd
      hy'_lam_cd hpse_deriv hy_loc_bd hy_diff lam hlam z
  have hT_at : ContDiffAt ℝ (i : ℕ∞) (Function.uncurry (odeShadowingOp A P f y)) (lam, z) :=
    (hT_cd.contDiffAt ((hS.prod isOpen_univ).mem_nhds ⟨hlam, mem_univ z⟩)).of_le (by norm_cast)
  have hslice := DFunLike.congr_fun (iteratedFDeriv_slice_fst (p := (lam, z)) hT_at) μ
  change iteratedFDeriv ℝ i (fun ν ↦ odeShadowingOp A P f y ν z) lam μ = _ at hslice
  have hPT_eq_iter : P_T (lam, z) i =
      iteratedFDeriv ℝ i (Function.uncurry (odeShadowingOp A P f y)) (lam, z) := by
    rw [hp_taylor.eq_iteratedFDerivWithin_of_uniqueDiffOn (mod_cast hik)
      hU_open.uniqueDiffOn hp_mem, iteratedFDerivWithin_of_isOpen i hU_open hp_mem]
  rw [hslice, ← hPT_eq_iter, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    hPT_eval i hik (lam, z) hp_mem _ t, odeGreenIntegral_def]
  congr 1; ext τ; congr 1
  let M_τ : E × (ℝ →ᵇ X) → X := jointPointwiseResidual (A τ) (fun q : E × X ↦ f q.1 (τ, q.2))
    (fun ν ↦ y ν τ) (fun ν ↦ deriv (y ν) τ) (BoundedContinuousFunction.evalCLM ℝ τ)
  have hM_cd := contDiffOn_jointPointwiseResidual (A₀ := A τ)
    (ev := BoundedContinuousFunction.evalCLM ℝ τ) (hf_cd τ) (hy_lam_cd τ) (hy'_lam_cd τ)
  have hM_at : ContDiffAt ℝ (i : ℕ∞) M_τ (lam, z) :=
    (hM_cd.contDiffAt ((hS.prod isOpen_univ).mem_nhds ⟨hlam, mem_univ z⟩)).of_le
      (by norm_cast; omega)
  have hM_slice := DFunLike.congr_fun (iteratedFDeriv_slice_fst (p := (lam, z)) hM_at) μ
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply] at hM_slice
  rw [← hM_slice]; congr 1
  have hy_at : ContDiffAt ℝ (i : ℕ∞) (fun ν ↦ y ν τ) lam :=
    ((hy_lam_cd τ).contDiffAt (hS.mem_nhds hlam)).of_le (by norm_cast; omega)
  have hy'_at : ContDiffAt ℝ (i : ℕ∞) (fun ν ↦ deriv (y ν) τ) lam :=
    ((hy'_lam_cd τ).contDiffAt (hS.mem_nhds hlam)).of_le (by norm_cast; omega)
  have hAy_at : ContDiffAt ℝ (i : ℕ∞) (fun ν ↦ A τ (y ν τ)) lam :=
    (A τ).contDiff.contDiffAt.comp lam hy_at
  have hfy_at : ContDiffAt ℝ (i : ℕ∞) (fun ν ↦ f ν (τ, y ν τ + z τ)) lam :=
    (((hf_cd τ).contDiffAt ((hS.prod isOpen_univ).mem_nhds ⟨hlam, mem_univ _⟩)).of_le
      (by norm_cast; omega)).comp lam (contDiffAt_id.prodMk (hy_at.add contDiffAt_const))
  have hM_eq : (fun ν ↦ M_τ (ν, z)) =
      (fun ν ↦ A τ (y ν τ) + f ν (τ, y ν τ + z τ)) - fun ν ↦ deriv (y ν) τ :=
    funext fun ν ↦ by simp [M_τ]
  have h1 := iteratedFDeriv_sub_apply
    (f := fun ν ↦ A τ (y ν τ) + f ν (τ, y ν τ + z τ))
    (g := fun ν ↦ deriv (y ν) τ) (hAy_at.add hfy_at) hy'_at
  have h2 := iteratedFDeriv_add_apply
    (f := fun ν ↦ A τ (y ν τ)) (g := fun ν ↦ f ν (τ, y ν τ + z τ)) hAy_at hfy_at
  have h3 := (A τ).iteratedFDeriv_comp_left hy_at (le_rfl : (i : ℕ∞ω) ≤ (i : ℕ∞))
  change iteratedFDeriv ℝ i (fun ν ↦ A τ (y ν τ) + f ν (τ, y ν τ + z τ)) lam = _ at h2
  change iteratedFDeriv ℝ i (fun ν ↦ A τ (y ν τ)) lam = _ at h3
  rw [hM_eq, h1, h2, h3]

section FixedPointDiff
variable [CompleteSpace E] (hq : odeContractionConst A P c < 1)
include hq

/-- Banach-space $C^k$ regularity of $\lambda \mapsto z_\lambda \in \mathbb{R} \to_b X$ on $S$ for
differentiable pseudo-trajectories $y_\lambda$. -/
theorem contDiffOn_odeShadowingFixedPoint_of_differentiable :
    ContDiffOn ℝ (k : ℕ∞) (odeShadowingFixedPoint A P f y) S := by
  have hT_ck := contDiffOn_uncurry_odeShadowingOp hS hk hC₀ hA hP hf_cont hc_cont hc_nonneg
    hf_lip hc_int hq_bdd hε_cont hε_pos hε_int hL_bdd hy_pse hf_cd hf_bd
    hy_lam_cd hy'_lam_cd hpse_deriv hy_loc_bd hy_diff
  refine contDiffOn_fixedPoint_of_contracting hS (hS.prod isOpen_univ)
    (odeContractionConst_nonneg hc_nonneg hq_bdd) hq (fun p hp ↦ ⟨hp.1, mem_univ _⟩)
    (fun lam hlam ↦ (odeShadowingFixedPoint_spec hA hP (hf_cont lam hlam) hc_cont hc_nonneg
      (hf_lip lam hlam) hc_int hq_bdd hε_cont hε_int hL_bdd (hy_diff lam hlam)
      (hy_pse lam hlam) hq hε_pos).1)
    (fun lam hlam w₁ w₂ ↦ norm_odeShadowingOp_sub_le hA hP (hf_cont lam hlam) hc_cont hc_nonneg
      (hf_lip lam hlam) hc_int hq_bdd hε_cont hε_int hL_bdd (hy_diff lam hlam)
      (hy_pse lam hlam) w₁ w₂) hT_ck

/-- Pointwise $C^k$ regularity of $\lambda \mapsto x_\lambda(t)$ on $S$ for differentiable
pseudo-trajectories $y_\lambda$. -/
theorem contDiffOn_odeShadowedSol_of_differentiable (t : ℝ) :
    ContDiffOn ℝ (k : ℕ∞) (fun lam ↦ odeShadowedSol A P f y lam t) S := by
  have hz_ck := contDiffOn_odeShadowingFixedPoint_of_differentiable hS hk hC₀ hA hP hf_cont
    hc_cont hc_nonneg hf_lip hc_int hq_bdd hε_cont hε_pos hε_int hL_bdd hy_pse
    hf_cd hf_bd hy_lam_cd hy'_lam_cd hpse_deriv hy_loc_bd hy_diff hq
  exact ((hy_lam_cd t).of_le (by norm_cast; omega)).add
    (((BoundedContinuousFunction.evalCLM ℝ t).contDiff.comp_contDiffOn hz_ck).congr fun _ _ ↦ rfl)
end FixedPointDiff
end WithDiff

section WithC1
variable (hy_c1 : ∀ lam ∈ S, ContDiff ℝ 1 (y lam))
include hS hk hC₀ hA hP hf_cont hc_cont hc_nonneg hf_lip hc_int hq_bdd hε_cont hε_pos hε_int
  hL_bdd hy_pse hf_cd hf_bd hy_lam_cd hy'_lam_cd hpse_deriv hy_loc_bd hy_c1

/-- Partial $C^k$ regularity of $z \mapsto \mathcal{T}_\lambda z$ on an open neighborhood $W$ of
$\mathcal{S} = \{(\lambda, z_{\bar\lambda}) : \lambda, \bar\lambda \in S\}$
(`\label{lem: diff T z}`). -/
theorem exists_isOpen_isPartialContDiffOnSnd_odeShadowingOp :
    ∃ W : Set (E × (ℝ →ᵇ X)), IsOpen W ∧
      {p : E × (ℝ →ᵇ X) | p.1 ∈ S ∧ ∃ lam' ∈ S, p.2 = odeShadowingFixedPoint A P f y lam'} ⊆ W ∧
      ContDiffOn ℝ (k : ℕ∞) (Function.uncurry (odeShadowingOp A P f y)) W ∧
      IsPartialContDiffOnSnd k (Function.uncurry (odeShadowingOp A P f y)) W := by
  have hcd := contDiffOn_uncurry_odeShadowingOp hS hk hC₀ hA hP hf_cont hc_cont hc_nonneg
    hf_lip hc_int hq_bdd hε_cont hε_pos hε_int hL_bdd hy_pse hf_cd hf_bd hy_lam_cd hy'_lam_cd
    hpse_deriv hy_loc_bd (fun lam hlam ↦ (hy_c1 lam hlam).differentiable one_ne_zero)
  exact ⟨S ×ˢ univ, hS.prod isOpen_univ, fun p hp ↦ ⟨hp.1, mem_univ _⟩, hcd,
    isPartialContDiffOnSnd_of_contDiffOn (hS.prod isOpen_univ) hcd⟩

/-- Partial $C^k$ regularity of $\lambda \mapsto \mathcal{T}_\lambda z$ on an open neighborhood $W$
of $\mathcal{S} = \{(\lambda, z_{\bar\lambda}) : \lambda, \bar\lambda \in S\}$
(`\label{lem-diff T lambda}`). -/
theorem exists_isOpen_isPartialContDiffOnFst_odeShadowingOp :
    ∃ W : Set (E × (ℝ →ᵇ X)), IsOpen W ∧
      {p : E × (ℝ →ᵇ X) | p.1 ∈ S ∧ ∃ lam' ∈ S, p.2 = odeShadowingFixedPoint A P f y lam'} ⊆ W ∧
      ContDiffOn ℝ (k : ℕ∞) (Function.uncurry (odeShadowingOp A P f y)) W ∧
      IsPartialContDiffOnFst k (Function.uncurry (odeShadowingOp A P f y)) W := by
  have hcd := contDiffOn_uncurry_odeShadowingOp hS hk hC₀ hA hP hf_cont hc_cont hc_nonneg
    hf_lip hc_int hq_bdd hε_cont hε_pos hε_int hL_bdd hy_pse hf_cd hf_bd hy_lam_cd hy'_lam_cd
    hpse_deriv hy_loc_bd (fun lam hlam ↦ (hy_c1 lam hlam).differentiable one_ne_zero)
  exact ⟨S ×ˢ univ, hS.prod isOpen_univ, fun p hp ↦ ⟨hp.1, mem_univ _⟩, hcd,
    isPartialContDiffOnFst_of_contDiffOn (hS.prod isOpen_univ) hcd⟩

section MainC1
variable [CompleteSpace E] (hq : odeContractionConst A P c < 1)
include hq

/-- Banach-space $C^k$ regularity of $\lambda \mapsto z_\lambda \in \mathbb{R} \to_b X$ on $S$
(`main.tex` line 271). -/
theorem contDiffOn_odeShadowingFixedPoint :
    ContDiffOn ℝ (k : ℕ∞) (odeShadowingFixedPoint A P f y) S :=
  contDiffOn_odeShadowingFixedPoint_of_differentiable hS hk hC₀ hA hP hf_cont hc_cont hc_nonneg
    hf_lip hc_int hq_bdd hε_cont hε_pos hε_int hL_bdd hy_pse hf_cd hf_bd hy_lam_cd hy'_lam_cd
    hpse_deriv hy_loc_bd (fun lam hlam ↦ (hy_c1 lam hlam).differentiable one_ne_zero) hq

/-- Parameterized $C^k$ regularity of continuous-time shadowed solutions
$\lambda \mapsto x_\lambda(t)$ on $S$ (`\label{thm-diff}`). -/
theorem contDiffOn_odeShadowedSol (t : ℝ) :
    ContDiffOn ℝ (k : ℕ∞) (fun lam ↦ odeShadowedSol A P f y lam t) S :=
  contDiffOn_odeShadowedSol_of_differentiable hS hk hC₀ hA hP hf_cont hc_cont hc_nonneg
    hf_lip hc_int hq_bdd hε_cont hε_pos hε_int hL_bdd hy_pse hf_cd hf_bd hy_lam_cd hy'_lam_cd
    hpse_deriv hy_loc_bd (fun lam hlam ↦ (hy_c1 lam hlam).differentiable one_ne_zero) hq t

/-- Combined unique-shadowing and $C^k$ parameter-regularity statement (`\label{PR}` and
`\label{thm-diff}`). -/
theorem odeShadowedSol_spec_and_contDiffOn (hlin : HasNoNonzeroBoundedLinearODESol A) :
    (∀ lam ∈ S, IsSemilinearODESol A (f lam) (odeShadowedSol A P f y lam) ∧
      (∀ t : ℝ, ‖odeShadowedSol A P f y lam t - y lam t‖ ≤
        odeErrorConst A P ε / (1 - odeContractionConst A P c)) ∧
      ∀ x : ℝ → X, IsSemilinearODESol A (f lam) x →
        Bornology.IsBounded (Set.range fun t ↦ x t - y lam t) →
          x = odeShadowedSol A P f y lam) ∧
      ∀ t : ℝ, ContDiffOn ℝ (k : ℕ∞) (fun lam ↦ odeShadowedSol A P f y lam t) S :=
  ⟨fun lam hlam ↦ odeShadowedSol_spec lam hA hP (hf_cont lam hlam) hc_cont hc_nonneg
      (hf_lip lam hlam) hlin hc_int hq_bdd hq hε_cont hε_pos hε_int hL_bdd (hy_c1 lam hlam)
      (hy_pse lam hlam),
    contDiffOn_odeShadowedSol hS hk hC₀ hA hP hf_cont hc_cont hc_nonneg hf_lip hc_int hq_bdd
      hε_cont hε_pos hε_int hL_bdd hy_pse hf_cd hf_bd hy_lam_cd hy'_lam_cd
      hpse_deriv hy_loc_bd hy_c1 hq⟩
end MainC1
end WithC1
end WithSmoothHyps

/-! ### 3. Faà di Bruno parameter derivative difference estimates -/

section HighDerivEstimate
variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Pointwise Faà di Bruno parameter derivative difference bound on $\mathbb{R} \to_b X$ for orders
$1 \le i \le k$ (`\label{estimate-high-deriva}`). -/
theorem norm_iteratedFDeriv_odeComp_sub_le {S : Set E} (hS : IsOpen S)
    {f : E → ℝ × X → X} {y : E → ℝ → X} {ε : ℝ → ℝ} {k i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ k)
    {lam : E} (hlam : lam ∈ S) {C₀ M : ℝ} (hC₀ : 0 < C₀) (hε_pos : ∀ s : ℝ, 0 < ε s) (hM : 1 < M)
    (hf_cd : ∀ t : ℝ, ContDiffOn ℝ ((k + 1 : ℕ) : ℕ∞)
      (fun p : E × X ↦ f p.1 (t, p.2)) (S ×ˢ univ))
    (hf_bd : ∀ m l : ℕ, 2 ≤ m → m ≤ k + 1 → l ≤ m → ∀ t : ℝ, ∀ x : X,
      ‖mixedPartialFDeriv (m - l) l (fun p : E × X ↦ f p.1 (t, p.2)) lam x‖ ≤ C₀ * ε t)
    (hy_lam_cd : ∀ t : ℝ, ContDiffOn ℝ ((k + 1 : ℕ) : ℕ∞) (fun ν ↦ y ν t) S)
    (hy_bd : ∀ j : ℕ, 1 ≤ j → j ≤ k + 1 → ∀ t : ℝ,
      ‖iteratedFDeriv ℝ j (fun ν ↦ y ν t) lam‖ ≤ M) (z : ℝ →ᵇ X) (τ : ℝ) :
    ‖iteratedFDeriv ℝ i (fun ν ↦ f ν (τ, y ν τ + z τ)) lam -
        iteratedFDeriv ℝ i (fun ν ↦ f ν (τ, y ν τ)) lam‖ ≤
      C₀ * ε τ * highDerivConst i * M ^ i * ‖z‖ := by
  have hpt := norm_iteratedFDeriv_comp_add_sub_le hS hi1 hlam (mul_nonneg hC₀.le (hε_pos τ).le)
    hM.le ((hf_cd τ).of_le (by norm_cast; omega))
    (fun m l hm2 hm_le hl x ↦ hf_bd m l hm2 (by omega) hl τ x)
    (((hy_lam_cd τ).contDiffAt (hS.mem_nhds hlam)).of_le (by norm_cast; omega))
    (fun j hj1 hj_le ↦ hy_bd j hj1 (by omega) τ) (z τ)
  have hpos : 0 ≤ C₀ * ε τ * highDerivConst i * M ^ i :=
    mul_nonneg (mul_nonneg (mul_nonneg hC₀.le (hε_pos τ).le) (highDerivConst_pos i).le)
      (pow_nonneg (zero_le_one.trans hM.le) i)
  exact hpt.trans (mul_le_mul_of_nonneg_left (z.norm_coe_le_norm τ) hpos)

/-- Neighborhood form of `\label{estimate-high-deriva}` around $\lambda_* \in S$ for orders
$1 \le i \le k$ (in particular $2 \le i \le k$). -/
theorem exists_norm_iteratedFDeriv_odeComp_sub_le {S : Set E} (hS : IsOpen S)
    {f : E → ℝ × X → X} {y : E → ℝ → X} {ε : ℝ → ℝ} {k i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ k)
    {lamStar : E} (hlamStar : lamStar ∈ S) {C₀ M : ℝ} (hC₀ : 0 < C₀)
    (hε_pos : ∀ s : ℝ, 0 < ε s) (hM : 1 < M) {S₀ : Set E} (hS₀ : S₀ ∈ 𝓝 lamStar)
    (hf_cd : ∀ t : ℝ, ContDiffOn ℝ ((k + 1 : ℕ) : ℕ∞)
      (fun p : E × X ↦ f p.1 (t, p.2)) (S ×ˢ univ))
    (hf_bd : ∀ m l : ℕ, 2 ≤ m → m ≤ k + 1 → l ≤ m → ∀ lam ∈ S, ∀ t : ℝ, ∀ x : X,
      ‖mixedPartialFDeriv (m - l) l (fun p : E × X ↦ f p.1 (t, p.2)) lam x‖ ≤ C₀ * ε t)
    (hy_lam_cd : ∀ t : ℝ, ContDiffOn ℝ ((k + 1 : ℕ) : ℕ∞) (fun ν ↦ y ν t) S)
    (hy_bd : ∀ lam ∈ S₀, ∀ j : ℕ, 1 ≤ j → j ≤ k + 1 → ∀ t : ℝ,
      ‖iteratedFDeriv ℝ j (fun ν ↦ y ν t) lam‖ ≤ M) :
    ∃ N > 0, ∃ U₀ ∈ 𝓝 (0 : E), ∀ μ ∈ U₀, ∀ (z : ℝ →ᵇ X) (τ : ℝ),
      ‖iteratedFDeriv ℝ i (fun ν ↦ f ν (τ, y ν τ + z τ)) (lamStar + μ) -
          iteratedFDeriv ℝ i (fun ν ↦ f ν (τ, y ν τ)) (lamStar + μ)‖ ≤
        C₀ * ε τ * N * M ^ i * ‖z‖ := by
  have hU₀_nhds : (fun μ : E ↦ lamStar + μ) ⁻¹' (S ∩ S₀) ∈ 𝓝 (0 : E) :=
    (continuousAt_const.add continuousAt_id).preimage_mem_nhds
      (Filter.inter_mem (hS.mem_nhds (by simpa using hlamStar)) (by simpa using hS₀))
  refine ⟨highDerivConst i, highDerivConst_pos i, (fun μ : E ↦ lamStar + μ) ⁻¹' (S ∩ S₀),
    hU₀_nhds, fun μ ⟨hμS, hμS₀⟩ z τ ↦ norm_iteratedFDeriv_odeComp_sub_le hS hi1 hik hμS hC₀
      hε_pos hM hf_cd (fun m l hm2 hm_le hl t x ↦ hf_bd m l hm2 hm_le hl (lamStar + μ) hμS t x)
      hy_lam_cd (hy_bd (lamStar + μ) hμS₀) z τ⟩

/-- Top-order ($i = k + 1$, $1 \le k$) Faà di Bruno boundedness estimate on $\mathbb{R} \to_b X$,
giving the sharp $(1 + \|z\|_\infty)$ factor under $C^{k+1}$ regularity of $f_\lambda$
(see `README.md#formalization-notes`). -/
theorem norm_iteratedFDeriv_odeComp_sub_le_top {S : Set E} (hS : IsOpen S)
    {f : E → ℝ × X → X} {y : E → ℝ → X} {ε : ℝ → ℝ} {k : ℕ} (hk : 1 ≤ k)
    {lam : E} (hlam : lam ∈ S) {C₀ M : ℝ} (hC₀ : 0 < C₀) (hε_pos : ∀ s : ℝ, 0 < ε s) (hM : 1 < M)
    (hf_cd : ∀ t : ℝ, ContDiffOn ℝ ((k + 1 : ℕ) : ℕ∞)
      (fun p : E × X ↦ f p.1 (t, p.2)) (S ×ˢ univ))
    (hf_bd : ∀ m l : ℕ, 2 ≤ m → m ≤ k + 1 → l ≤ m → ∀ t : ℝ, ∀ x : X,
      ‖mixedPartialFDeriv (m - l) l (fun p : E × X ↦ f p.1 (t, p.2)) lam x‖ ≤ C₀ * ε t)
    (hy_lam_cd : ∀ t : ℝ, ContDiffOn ℝ ((k + 1 : ℕ) : ℕ∞) (fun ν ↦ y ν t) S)
    (hy_bd : ∀ j : ℕ, 1 ≤ j → j ≤ k + 1 → ∀ t : ℝ,
      ‖iteratedFDeriv ℝ j (fun ν ↦ y ν t) lam‖ ≤ M) (z : ℝ →ᵇ X) (τ : ℝ) :
    ‖iteratedFDeriv ℝ (k + 1) (fun ν ↦ f ν (τ, y ν τ + z τ)) lam -
        iteratedFDeriv ℝ (k + 1) (fun ν ↦ f ν (τ, y ν τ)) lam‖ ≤
      C₀ * ε τ * highDerivConst (k + 1) * M ^ (k + 1) * (1 + ‖z‖) := by
  have hpt := norm_iteratedFDeriv_comp_add_sub_le_of_top hS (by omega) hlam
    (mul_nonneg hC₀.le (hε_pos τ).le) hM.le (hf_cd τ)
    (fun m l hm2 hm_le hl x ↦ hf_bd m l hm2 hm_le hl τ x)
    ((hy_lam_cd τ).contDiffAt (hS.mem_nhds hlam)) (fun j hj1 hj_le ↦ hy_bd j hj1 hj_le τ) (z τ)
  have hpos : 0 ≤ C₀ * ε τ * highDerivConst (k + 1) * M ^ (k + 1) :=
    mul_nonneg (mul_nonneg (mul_nonneg hC₀.le (hε_pos τ).le) (highDerivConst_pos (k + 1)).le)
      (pow_nonneg (zero_le_one.trans hM.le) (k + 1))
  exact hpt.trans (mul_le_mul_of_nonneg_left (by linarith [z.norm_coe_le_norm τ]) hpos)

end HighDerivEstimate

/-! ### 4. Constant-$y_\lambda$ remark and parameterized $C^k$ Hyers–Ulam stability -/

section ConstPseudoTrajectory

/-- Constant-pseudo-trajectory specialization (`main.tex` lines 267–269): when $y_\lambda = y_0$ is
independent of $\lambda$ on open $S$ and `\eqref{bounded-deriva-f}` holds, smoothness in $\lambda$,
condition `\eqref{condi-bound-deri-y-lambda}`, and `\eqref{pse-derivatives}` for all
$2 \le i \le k + 1$ hold automatically, and `\eqref{pse-derivatives}` holds for all
$1 \le i \le k + 1$ whenever $\|D_\lambda f_\lambda(t, y_0(t))\| \le C_0 \varepsilon(t)$. -/
theorem odePseDerivatives_and_locBound_of_const_y
    {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {S : Set E} (hS : IsOpen S) {k : ℕ} {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    {A : ℝ → X →L[ℝ] X} {f : E → ℝ × X → X} {ε : ℝ → ℝ} (hε_nonneg : ∀ t : ℝ, 0 ≤ ε t)
    {y : E → ℝ → X} {y₀ : ℝ → X} (hy_const : ∀ lam ∈ S, y lam = y₀)
    (hf_cd : ∀ t : ℝ, ContDiffOn ℝ ((k + 1 : ℕ) : ℕ∞)
      (fun p : E × X ↦ f p.1 (t, p.2)) (S ×ˢ univ))
    (hf_bd : ∀ i j : ℕ, 2 ≤ i → i ≤ k + 1 → j ≤ i → ∀ lam ∈ S, ∀ t : ℝ, ∀ x : X,
      ‖mixedPartialFDeriv (i - j) j (fun p : E × X ↦ f p.1 (t, p.2)) lam x‖ ≤ C₀ * ε t) :
    (∀ t : ℝ, ContDiffOn ℝ ((k + 1 : ℕ) : ℕ∞) (fun lam ↦ y lam t) S) ∧
      (∀ t : ℝ, ContDiffOn ℝ ((k + 1 : ℕ) : ℕ∞) (fun lam ↦ deriv (y lam) t) S) ∧
      (∀ lam₀ ∈ S, ∃ M > 1, ∃ S₀ ∈ 𝓝 lam₀, ∀ lam ∈ S₀, ∀ i : ℕ, 1 ≤ i → i ≤ k + 1 →
        ∀ t : ℝ, ‖iteratedFDeriv ℝ i (fun μ ↦ y μ t) lam‖ ≤ M) ∧
      (∀ i : ℕ, 2 ≤ i → i ≤ k + 1 → ∀ t : ℝ, ∀ lam ∈ S,
        ‖iteratedFDeriv ℝ i (fun μ ↦ deriv (y μ) t) lam -
            (A t).compContinuousMultilinearMap (iteratedFDeriv ℝ i (fun μ ↦ y μ t) lam) -
            iteratedFDeriv ℝ i (fun μ ↦ f μ (t, y μ t)) lam‖ ≤ C₀ * ε t) ∧
      ((∀ t : ℝ, ∀ lam ∈ S, ‖fderiv ℝ (fun μ ↦ f μ (t, y₀ t)) lam‖ ≤ C₀ * ε t) →
        ∀ i : ℕ, 1 ≤ i → i ≤ k + 1 → ∀ t : ℝ, ∀ lam ∈ S,
          ‖iteratedFDeriv ℝ i (fun μ ↦ deriv (y μ) t) lam -
              (A t).compContinuousMultilinearMap (iteratedFDeriv ℝ i (fun μ ↦ y μ t) lam) -
              iteratedFDeriv ℝ i (fun μ ↦ f μ (t, y μ t)) lam‖ ≤ C₀ * ε t) := by
  have hy_eq : ∀ (t : ℝ) (lam : E), lam ∈ S → (fun μ ↦ y μ t) =ᶠ[𝓝 lam] fun _ ↦ y₀ t :=
    fun t lam hlam ↦ Filter.eventuallyEq_of_mem (hS.mem_nhds hlam) fun μ hμ ↦
      congrFun (hy_const μ hμ) t
  have hy'_eq : ∀ (t : ℝ) (lam : E), lam ∈ S →
      (fun μ ↦ deriv (y μ) t) =ᶠ[𝓝 lam] fun _ ↦ deriv y₀ t :=
    fun t lam hlam ↦ Filter.eventuallyEq_of_mem (hS.mem_nhds hlam) fun μ hμ ↦ by rw [hy_const μ hμ]
  have hfy_eq : ∀ (t : ℝ) (lam : E), lam ∈ S →
      (fun μ ↦ f μ (t, y μ t)) =ᶠ[𝓝 lam] fun μ ↦ f μ (t, y₀ t) :=
    fun t lam hlam ↦ Filter.eventuallyEq_of_mem (hS.mem_nhds hlam) fun μ hμ ↦ by
      rw [congrFun (hy_const μ hμ) t]
  have hy_zero : ∀ {i : ℕ}, 1 ≤ i → ∀ (t : ℝ) (lam : E), lam ∈ S →
      iteratedFDeriv ℝ i (fun μ ↦ y μ t) lam = 0 := fun hi t lam hlam ↦ by
    rw [((hy_eq t lam hlam).iteratedFDeriv (𝕜 := ℝ) _).self_of_nhds,
      iteratedFDeriv_const_of_ne (by omega)]; rfl
  have hy'_zero : ∀ {i : ℕ}, 1 ≤ i → ∀ (t : ℝ) (lam : E), lam ∈ S →
      iteratedFDeriv ℝ i (fun μ ↦ deriv (y μ) t) lam = 0 := fun hi t lam hlam ↦ by
    rw [((hy'_eq t lam hlam).iteratedFDeriv (𝕜 := ℝ) _).self_of_nhds,
      iteratedFDeriv_const_of_ne (by omega)]; rfl
  have hA_zero : ∀ {i : ℕ} (t : ℝ),
      (A t).compContinuousMultilinearMap (0 : E [×i]→L[ℝ] X) = 0 :=
    fun t ↦ ContinuousMultilinearMap.ext fun _ ↦ by simp
  have hge2 : ∀ i : ℕ, 2 ≤ i → i ≤ k + 1 → ∀ t : ℝ, ∀ lam ∈ S,
      ‖iteratedFDeriv ℝ i (fun μ ↦ deriv (y μ) t) lam -
          (A t).compContinuousMultilinearMap (iteratedFDeriv ℝ i (fun μ ↦ y μ t) lam) -
          iteratedFDeriv ℝ i (fun μ ↦ f μ (t, y μ t)) lam‖ ≤ C₀ * ε t := by
    intro i hi2 hik t lam hlam
    rw [hy'_zero (by omega) t lam hlam, hy_zero (by omega) t lam hlam, hA_zero t, sub_zero,
      zero_sub, norm_neg, ((hfy_eq t lam hlam).iteratedFDeriv (𝕜 := ℝ) i).self_of_nhds]
    refine ContinuousMultilinearMap.opNorm_le_bound (mul_nonneg hC₀ (hε_nonneg t)) fun u ↦ ?_
    have hfy0_at : ContDiffAt ℝ (i : ℕ∞) (fun μ ↦ f μ (t, y₀ t)) lam :=
      (((hf_cd t).contDiffAt ((hS.prod isOpen_univ).mem_nhds ⟨hlam, mem_univ _⟩)).of_le
        (by norm_cast)).comp lam (contDiffAt_id.prodMk contDiffAt_const)
    let L0 : X →L[ℝ] (X [×0]→L[ℝ] X) :=
      (continuousMultilinearCurryFin0 ℝ X X).symm.toContinuousLinearEquiv.toContinuousLinearMap
    have hmix_eq : iteratedFDeriv ℝ i (fun μ ↦ f μ (t, y₀ t)) lam u =
        mixedPartialFDeriv i 0 (fun p : E × X ↦ f p.1 (t, p.2)) lam (y₀ t) u 0 := by
      rw [mixedPartialFDeriv_def]
      have h0 : (fun μ ↦ iteratedFDeriv ℝ 0 (fun x ↦ f μ (t, x)) (y₀ t)) =
          L0 ∘ fun μ ↦ f μ (t, y₀ t) := by ext μ v; simp [L0]
      rw [h0, L0.iteratedFDeriv_comp_left hfy0_at (le_rfl : (i : ℕ∞ω) ≤ (i : ℕ∞))]; simp [L0]
    rw [hmix_eq]
    calc ‖mixedPartialFDeriv i 0 (fun p : E × X ↦ f p.1 (t, p.2)) lam (y₀ t) u 0‖
        ≤ ‖mixedPartialFDeriv i 0 (fun p : E × X ↦ f p.1 (t, p.2)) lam (y₀ t) u‖ *
            ∏ _r : Fin 0, ‖(0 : Fin 0 → X) _r‖ := ContinuousMultilinearMap.le_opNorm _ 0
      _ = ‖mixedPartialFDeriv i 0 (fun p : E × X ↦ f p.1 (t, p.2)) lam (y₀ t) u‖ := by simp
      _ ≤ ‖mixedPartialFDeriv i 0 (fun p : E × X ↦ f p.1 (t, p.2)) lam (y₀ t)‖ * ∏ r, ‖u r‖ :=
          ContinuousMultilinearMap.le_opNorm _ u
      _ ≤ (C₀ * ε t) * ∏ r, ‖u r‖ := mul_le_mul_of_nonneg_right
          (by simpa using hf_bd i 0 hi2 hik (Nat.zero_le i) lam hlam t (y₀ t))
          (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
  refine ⟨fun t ↦ contDiffOn_const.congr fun lam hlam ↦ congrFun (hy_const lam hlam) t,
    fun t ↦ contDiffOn_const.congr fun lam hlam ↦ by rw [hy_const lam hlam],
    fun lam₀ hlam₀ ↦ ⟨2, one_lt_two, S, hS.mem_nhds hlam₀, fun lam hlam i hi1 _ t ↦ by
      rw [hy_zero hi1 t lam hlam, norm_zero]; norm_num⟩,
    hge2, fun hf1 i hi1 hik t lam hlam ↦ ?_⟩
  rcases eq_or_ne i 1 with rfl | hi_ne1
  · rw [hy'_zero le_rfl t lam hlam, hy_zero le_rfl t lam hlam, hA_zero t, sub_zero, zero_sub,
      norm_neg, ((hfy_eq t lam hlam).iteratedFDeriv (𝕜 := ℝ) 1).self_of_nhds,
      norm_iteratedFDeriv_one]; exact hf1 t lam hlam
  · exact hge2 i (by omega) hik t lam hlam
/-- Local parameter-derivative residual bound on balls for a constant pseudo-trajectory
$y_\lambda = y_0$: whenever $y_0$ satisfies the pseudo-trajectory bound on open $S$ and $f_\lambda$
has second- and higher-order mixed partial bounds up to order $k + 1$, every $\lambda_0 \in S$
admits an open ball $B(\lambda_0, r) \subseteq S$ and constant $C_1 \ge C_0$ on which the
parameter-derivative residual bound holds for all orders $1 \le i \le k + 1$. -/
theorem exists_ball_odePseDerivatives_of_const_y
    {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {S : Set E} (hS : IsOpen S) {k : ℕ} (hk : 1 ≤ k) {C₀ : ℝ} (hC₀ : 0 < C₀)
    {A : ℝ → X →L[ℝ] X} {f : E → ℝ × X → X} {ε : ℝ → ℝ} (hε_pos : ∀ t : ℝ, 0 < ε t)
    {y : E → ℝ → X} {y₀ : ℝ → X} (hy_const : ∀ lam ∈ S, y lam = y₀)
    (hy_pse : ∀ lam ∈ S, ∀ s : ℝ, ‖deriv y₀ s - A s (y₀ s) - f lam (s, y₀ s)‖ ≤ ε s)
    (hf_cd : ∀ t : ℝ, ContDiffOn ℝ ((k + 1 : ℕ) : ℕ∞)
      (fun p : E × X ↦ f p.1 (t, p.2)) (S ×ˢ univ))
    (hf_bd : ∀ i j : ℕ, 2 ≤ i → i ≤ k + 1 → j ≤ i → ∀ lam ∈ S, ∀ t : ℝ, ∀ x : X,
      ‖mixedPartialFDeriv (i - j) j (fun p : E × X ↦ f p.1 (t, p.2)) lam x‖ ≤ C₀ * ε t)
    {lam₀ : E} (hlam₀ : lam₀ ∈ S) :
    ∃ r > 0, ∃ C₁ > 0, Metric.ball lam₀ r ⊆ S ∧ C₀ ≤ C₁ ∧
      ∀ i : ℕ, 1 ≤ i → i ≤ k + 1 → ∀ t : ℝ, ∀ lam ∈ Metric.ball lam₀ r,
        ‖iteratedFDeriv ℝ i (fun μ ↦ deriv (y μ) t) lam -
            (A t).compContinuousMultilinearMap (iteratedFDeriv ℝ i (fun μ ↦ y μ t) lam) -
            iteratedFDeriv ℝ i (fun μ ↦ f μ (t, y μ t)) lam‖ ≤ C₁ * ε t := by
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.isOpen_iff.mp hS lam₀ hlam₀
  let r : ℝ := r₂ / 2
  have hr : 0 < r := half_pos hr₂
  have hU_sub : Metric.ball lam₀ (2 * r) ⊆ S := by
    rwa [mul_div_cancel₀ r₂ two_ne_zero]
  have hB_sub : Metric.ball lam₀ r ⊆ S :=
    (Metric.ball_subset_ball (by linarith)).trans hU_sub
  let C₁ : ℝ := C₀ + 4 / r + C₀ * r / 2
  have hC₁ : 0 < C₁ := by positivity
  have hC₀_le : C₀ ≤ C₁ := by
    have : 0 ≤ 4 / r + C₀ * r / 2 := by positivity
    dsimp [C₁]; linarith
  have hf1_B : ∀ t : ℝ, ∀ lam ∈ Metric.ball lam₀ r,
      ‖fderiv ℝ (fun μ ↦ f μ (t, y₀ t)) lam‖ ≤ C₁ * ε t := by
    intro t lam hlamB
    let ψ : E → X := fun μ ↦ f μ (t, y₀ t)
    let U : Set E := Metric.ball lam₀ (2 * r)
    have hψ_cd : ContDiffOn ℝ (2 : ℕ∞) ψ U :=
      ((hf_cd t).of_le (by norm_cast; omega)).comp (contDiffOn_id.prodMk contDiffOn_const)
        fun μ hμ ↦ ⟨hU_sub hμ, mem_univ _⟩
    have hψ_bd2 : ∀ μ ∈ U, ‖iteratedFDeriv ℝ 2 ψ μ‖ ≤ C₀ * ε t := by
      intro μ hμ
      have hμS : μ ∈ S := hU_sub hμ
      refine ContinuousMultilinearMap.opNorm_le_bound (mul_nonneg hC₀.le (hε_pos t).le) fun u ↦ ?_
      have hψ_at : ContDiffAt ℝ (2 : ℕ∞) ψ μ :=
        hψ_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hμ)
      let L0 : X →L[ℝ] (X [×0]→L[ℝ] X) :=
        (continuousMultilinearCurryFin0 ℝ X X).symm.toContinuousLinearEquiv.toContinuousLinearMap
      have hmix_eq : iteratedFDeriv ℝ 2 ψ μ u =
          mixedPartialFDeriv 2 0 (fun p : E × X ↦ f p.1 (t, p.2)) μ (y₀ t) u 0 := by
        rw [mixedPartialFDeriv_def]
        have h0 : (fun ν ↦ iteratedFDeriv ℝ 0 (fun x ↦ f ν (t, x)) (y₀ t)) = L0 ∘ ψ := by
          ext ν v; simp [L0, ψ]
        rw [h0, L0.iteratedFDeriv_comp_left hψ_at (le_rfl : (2 : ℕ∞ω) ≤ (2 : ℕ∞))]; simp [L0]
      rw [hmix_eq]
      calc ‖mixedPartialFDeriv 2 0 (fun p : E × X ↦ f p.1 (t, p.2)) μ (y₀ t) u 0‖
          ≤ ‖mixedPartialFDeriv 2 0 (fun p : E × X ↦ f p.1 (t, p.2)) μ (y₀ t) u‖ *
              ∏ _r : Fin 0, ‖(0 : Fin 0 → X) _r‖ := ContinuousMultilinearMap.le_opNorm _ 0
        _ = ‖mixedPartialFDeriv 2 0 (fun p : E × X ↦ f p.1 (t, p.2)) μ (y₀ t) u‖ := by simp
        _ ≤ ‖mixedPartialFDeriv 2 0 (fun p : E × X ↦ f p.1 (t, p.2)) μ (y₀ t)‖ * ∏ idx, ‖u idx‖ :=
            ContinuousMultilinearMap.le_opNorm _ u
        _ ≤ (C₀ * ε t) * ∏ idx, ‖u idx‖ := mul_le_mul_of_nonneg_right
            (by simpa using hf_bd 2 0 le_rfl (by omega) zero_le_two μ hμS t (y₀ t))
            (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC₁.le (hε_pos t).le) fun v ↦ ?_
    by_cases hv : v = 0
    · subst hv; simp
    · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      let w : E := ((r / 2) / ‖v‖) • v
      have hw_norm : ‖w‖ = r / 2 := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hv_pos.ne']
      have hlamU : lam ∈ U := Metric.ball_subset_ball (by linarith) hlamB
      have hqwU : lam + w ∈ U := by
        have hd : ‖lam - lam₀‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hlamB
        rw [Metric.mem_ball, dist_eq_norm]
        calc ‖lam + w - lam₀‖ = ‖(lam - lam₀) + w‖ := by congr 1; abel
          _ ≤ ‖lam - lam₀‖ + ‖w‖ := norm_add_le _ _
          _ < r + r / 2 := by linarith
          _ < 2 * r := by linarith
      have hquad := norm_sub_fderiv_le_of_norm_iteratedFDeriv_two_le Metric.isOpen_ball
        (convex_ball lam₀ (2 * r)) hψ_cd hψ_bd2 hlamU hqwU
      rw [add_sub_cancel_left, hw_norm] at hquad
      have hdiff_ψ : ‖ψ (lam + w) - ψ lam‖ ≤ 2 * ε t := by
        have h1 := hy_pse lam (hU_sub hlamU) t
        have h2 := hy_pse (lam + w) (hU_sub hqwU) t
        have heq : ψ (lam + w) - ψ lam =
            (deriv y₀ t - A t (y₀ t) - ψ lam) - (deriv y₀ t - A t (y₀ t) - ψ (lam + w)) := by
          simp only [ψ]; abel
        rw [heq]; exact (norm_sub_le _ _).trans (by linarith)
      have hfw : ‖fderiv ℝ ψ lam w‖ ≤ (2 + C₀ * r ^ 2 / 4) * ε t := by
        have heq : fderiv ℝ ψ lam w =
            (ψ (lam + w) - ψ lam) - (ψ (lam + w) - ψ lam - fderiv ℝ ψ lam w) := by abel
        rw [heq]; refine (norm_sub_le _ _).trans ?_; nlinarith
      have hv_eq : v = (2 * ‖v‖ / r) • w := by
        dsimp [w]; rw [smul_smul, show 2 * ‖v‖ / r * (r / 2 / ‖v‖) = 1 by field_simp, one_smul]
      calc ‖fderiv ℝ ψ lam v‖ = ‖fderiv ℝ ψ lam ((2 * ‖v‖ / r) • w)‖ := by rw [← hv_eq]
        _ = (2 * ‖v‖ / r) * ‖fderiv ℝ ψ lam w‖ := by
            rw [ContinuousLinearMap.map_smul, norm_smul, Real.norm_of_nonneg (by positivity)]
        _ ≤ (2 * ‖v‖ / r) * ((2 + C₀ * r ^ 2 / 4) * ε t) :=
            mul_le_mul_of_nonneg_left hfw (by positivity)
        _ = (4 / r + C₀ * r / 2) * ε t * ‖v‖ := by field_simp; ring
        _ ≤ C₁ * ε t * ‖v‖ := by
            have : 0 ≤ C₀ * ε t * ‖v‖ :=
              mul_nonneg (mul_nonneg hC₀.le (hε_pos t).le) (norm_nonneg v)
            dsimp [C₁]; linarith
  obtain ⟨-, -, -, -, hpse_all⟩ := odePseDerivatives_and_locBound_of_const_y (A := A)
    Metric.isOpen_ball hC₁.le (fun s ↦ (hε_pos s).le) (fun lam hlam ↦ hy_const lam (hB_sub hlam))
    (fun τ ↦ (hf_cd τ).mono fun _ hp ↦ ⟨hB_sub hp.1, hp.2⟩)
    (fun i j hi2 hik hji lam hlam τ x ↦ (hf_bd i j hi2 hik hji lam (hB_sub hlam) τ x).trans
      (mul_le_mul_of_nonneg_right hC₀_le (hε_pos τ).le))
  exact ⟨r, hr, C₁, hC₁, hB_sub, hC₀_le, hpse_all hf1_B⟩
end ConstPseudoTrajectory

section DichotomyAndConstCorollaries
variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- $C^k$ regularity of $\lambda \mapsto x_\lambda(t)$ on $S$ for a parameter-independent
pseudo-trajectory $y_\lambda = y_0$. -/
theorem contDiffOn_odeShadowedSol_of_const_y
    {S : Set E} (hS : IsOpen S) {k : ℕ} (hk : 1 ≤ k) {C₀ : ℝ} (hC₀ : 0 < C₀)
    {A P : ℝ → X →L[ℝ] X} {f : E → ℝ × X → X} {c ε : ℝ → ℝ} {y : E → ℝ → X} {y₀ : ℝ → X}
    (hy_const : ∀ lam ∈ S, y lam = y₀) (hA : Continuous A) (hP : Continuous P)
    (hf_cont : ∀ lam ∈ S, Continuous (f lam)) (hc_cont : Continuous c)
    (hc_nonneg : ∀ s : ℝ, 0 ≤ c s)
    (hf_lip : ∀ lam ∈ S, ∀ s : ℝ, ∀ x₁ x₂ : X, ‖f lam (s, x₁) - f lam (s, x₂)‖ ≤ c s * ‖x₁ - x₂‖)
    (hc_int : ∀ t : ℝ, Integrable (fun s ↦ c s * ‖odeGreenKernel A P t s‖))
    (hq_bdd : BddAbove (Set.range fun t : ℝ ↦ ∫ s, c s * ‖odeGreenKernel A P t s‖))
    (hq : odeContractionConst A P c < 1) (hε_cont : Continuous ε) (hε_pos : ∀ s : ℝ, 0 < ε s)
    (hε_int : ∀ t : ℝ, Integrable (fun s ↦ ε s * ‖odeGreenKernel A P t s‖))
    (hL_bdd : BddAbove (Set.range fun t : ℝ ↦ ∫ s, ε s * ‖odeGreenKernel A P t s‖))
    (hy₀_diff : Differentiable ℝ y₀)
    (hy_pse : ∀ lam ∈ S, ∀ s : ℝ, ‖deriv y₀ s - A s (y₀ s) - f lam (s, y₀ s)‖ ≤ ε s)
    (hf_cd : ∀ t : ℝ, ContDiffOn ℝ ((k + 1 : ℕ) : ℕ∞)
      (fun p : E × X ↦ f p.1 (t, p.2)) (S ×ˢ univ))
    (hf_bd : ∀ i j : ℕ, 2 ≤ i → i ≤ k + 1 → j ≤ i → ∀ lam ∈ S, ∀ t : ℝ, ∀ x : X,
      ‖mixedPartialFDeriv (i - j) j (fun p : E × X ↦ f p.1 (t, p.2)) lam x‖ ≤ C₀ * ε t)
    (t : ℝ) :
    ContDiffOn ℝ (k : ℕ∞) (fun lam ↦ odeShadowedSol A P f y lam t) S := by
  intro lam₀ hlam₀
  obtain ⟨r, hr, C₁, hC₁, hB_sub, hC₀_le, hpse_B⟩ :=
    exists_ball_odePseDerivatives_of_const_y hS hk hC₀ hε_pos hy_const hy_pse hf_cd hf_bd hlam₀
  obtain ⟨hy_lam_cd, hy'_lam_cd, hy_loc_bd, -, -⟩ :=
    odePseDerivatives_and_locBound_of_const_y (A := A) Metric.isOpen_ball hC₁.le
      (fun s ↦ (hε_pos s).le) (fun lam hlam ↦ hy_const lam (hB_sub hlam))
      (fun τ ↦ (hf_cd τ).mono fun _ hp ↦ ⟨hB_sub hp.1, hp.2⟩)
      (fun i j hi2 hik hji lam hlam τ x ↦ (hf_bd i j hi2 hik hji lam (hB_sub hlam) τ x).trans
        (mul_le_mul_of_nonneg_right hC₀_le (hε_pos τ).le))
  have hcd_B : ContDiffOn ℝ (k : ℕ∞) (fun lam ↦ odeShadowedSol A P f y lam t)
      (Metric.ball lam₀ r) :=
    contDiffOn_odeShadowedSol_of_differentiable Metric.isOpen_ball hk hC₁ hA hP
      (fun lam hlam ↦ hf_cont lam (hB_sub hlam)) hc_cont hc_nonneg
      (fun lam hlam ↦ hf_lip lam (hB_sub hlam)) hc_int hq_bdd hε_cont hε_pos hε_int hL_bdd
      (fun lam hlam s ↦ by rw [hy_const lam (hB_sub hlam)]; exact hy_pse lam (hB_sub hlam) s)
      (fun τ ↦ (hf_cd τ).mono fun _ hp ↦ ⟨hB_sub hp.1, hp.2⟩)
      (fun i j hi2 hik hji lam hlam τ x ↦ (hf_bd i j hi2 hik hji lam (hB_sub hlam) τ x).trans
        (mul_le_mul_of_nonneg_right hC₀_le (hε_pos τ).le))
      hy_lam_cd hy'_lam_cd hpse_B hy_loc_bd
      (fun lam hlam ↦ by rw [hy_const lam (hB_sub hlam)]; exact hy₀_diff) hq t
  exact (hcd_B.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))).contDiffWithinAt

/-- Parameterized $C^k$ Hyers–Ulam stability under exponential dichotomy
(`\label{cor: exp dich continuous}`). -/
theorem contDiffOn_odeShadowedSol_of_exponentialDichotomy
    {S : Set E} (hS : IsOpen S) {k : ℕ} (hk : 1 ≤ k) {D ρ c₀ ε₀ C₀ : ℝ}
    {A P : ℝ → X →L[ℝ] X} {f : E → ℝ × X → X} {y : E → ℝ → X}
    (hA : Continuous A) (hdich : HasODEExponentialDichotomy A P D ρ)
    (hf_cont : ∀ lam ∈ S, Continuous (f lam)) (hc_nonneg : 0 ≤ c₀)
    (hf_lip : ∀ lam ∈ S, ∀ s : ℝ, ∀ x₁ x₂ : X, ‖f lam (s, x₁) - f lam (s, x₂)‖ ≤ c₀ * ‖x₁ - x₂‖)
    (hq : 2 * c₀ * D / ρ < 1) (hε : 0 < ε₀) (hy_diff : ∀ lam ∈ S, Differentiable ℝ (y lam))
    (hy_pse : ∀ lam ∈ S, ∀ s : ℝ, ‖deriv (y lam) s - A s (y lam s) - f lam (s, y lam s)‖ ≤ ε₀)
    (hC₀ : 0 < C₀)
    (hf_cd : ∀ t : ℝ, ContDiffOn ℝ ((k + 1 : ℕ) : ℕ∞)
      (fun p : E × X ↦ f p.1 (t, p.2)) (S ×ˢ univ))
    (hf_bd : ∀ i j : ℕ, 2 ≤ i → i ≤ k + 1 → j ≤ i → ∀ lam ∈ S, ∀ t : ℝ, ∀ x : X,
      ‖mixedPartialFDeriv (i - j) j (fun p : E × X ↦ f p.1 (t, p.2)) lam x‖ ≤ C₀)
    (hy_lam_cd : ∀ t : ℝ, ContDiffOn ℝ ((k + 1 : ℕ) : ℕ∞) (fun lam ↦ y lam t) S)
    (hy'_lam_cd : ∀ t : ℝ, ContDiffOn ℝ ((k + 1 : ℕ) : ℕ∞) (fun lam ↦ deriv (y lam) t) S)
    (hpse_deriv : ∀ i : ℕ, 1 ≤ i → i ≤ k + 1 → ∀ t : ℝ, ∀ lam ∈ S,
      ‖iteratedFDeriv ℝ i (fun μ ↦ deriv (y μ) t) lam -
          (A t).compContinuousMultilinearMap (iteratedFDeriv ℝ i (fun μ ↦ y μ t) lam) -
          iteratedFDeriv ℝ i (fun μ ↦ f μ (t, y μ t)) lam‖ ≤ C₀)
    (hy_loc_bd : ∀ lam₀ ∈ S, ∃ M > 1, ∃ S₀ ∈ 𝓝 lam₀, ∀ lam ∈ S₀, ∀ i : ℕ, 1 ≤ i → i ≤ k + 1 →
      ∀ t : ℝ, ‖iteratedFDeriv ℝ i (fun μ ↦ y μ t) lam‖ ≤ M) (t : ℝ) :
    ContDiffOn ℝ (k : ℕ∞) (fun lam ↦ odeShadowedSol A P f y lam t) S := by
  have hP := hdich.continuous_proj hA; have hintG := hdich.integral_norm_odeGreenKernel_le hA
  have hc_le : ∀ τ : ℝ, ∫ s, c₀ * ‖odeGreenKernel A P τ s‖ ≤ 2 * c₀ * D / ρ := fun τ ↦ by
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (hintG τ).2 hc_nonneg).trans_eq (by ring)
  have hε_le : ∀ τ : ℝ, ∫ s, ε₀ * ‖odeGreenKernel A P τ s‖ ≤ 2 * ε₀ * D / ρ := fun τ ↦ by
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (hintG τ).2 hε.le).trans_eq (by ring)
  have hq_bdd : BddAbove (Set.range fun τ : ℝ ↦ ∫ s, c₀ * ‖odeGreenKernel A P τ s‖) :=
    ⟨_, by rintro _ ⟨τ, rfl⟩; exact hc_le τ⟩
  have hL_bdd : BddAbove (Set.range fun τ : ℝ ↦ ∫ s, ε₀ * ‖odeGreenKernel A P τ s‖) :=
    ⟨_, by rintro _ ⟨τ, rfl⟩; exact hε_le τ⟩
  have hq_lt : odeContractionConst A P (fun _ ↦ c₀) < 1 := (ciSup_le hc_le).trans_lt hq
  have hC'_mul : (C₀ / ε₀) * ε₀ = C₀ := div_mul_cancel₀ C₀ hε.ne'
  exact contDiffOn_odeShadowedSol_of_differentiable hS hk (div_pos hC₀ hε) hA hP hf_cont
    continuous_const (fun _ ↦ hc_nonneg) hf_lip (fun τ ↦ (hintG τ).1.const_mul c₀)
    hq_bdd continuous_const (fun _ ↦ hε) (fun τ ↦ (hintG τ).1.const_mul ε₀) hL_bdd hy_pse hf_cd
    (fun i j hi2 hik hji lam hlam τ x ↦ (hf_bd i j hi2 hik hji lam hlam τ x).trans_eq hC'_mul.symm)
    hy_lam_cd hy'_lam_cd
    (fun i hi1 hik τ lam hlam ↦ (hpse_deriv i hi1 hik τ lam hlam).trans_eq hC'_mul.symm)
    hy_loc_bd hy_diff hq_lt t

end DichotomyAndConstCorollaries

end Papers.arxiv_2302_12603
end
