module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Avena, Rajat Subhra Hazra, Nandan
   Malhotra, "Limiting Spectra of inhomogeneous random graphs", arXiv:2312.02805 (v1),
   https://arxiv.org/abs/2312.02805. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_02805.KhorunzhyGlobal
public import Papers.arxiv_2312_02805.MomentMethod

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Complex.Conformal.Vitali

/-!
# Resolvent Method: Banach Concentration, Theorem 2.7, and Moore–Osgood Derivative Limit

Proves Proposition 4.7 (`\label{pap1-Banachconcentration}`), Theorem 2.7
(`\label{pap1-Resolventtheorem}`), and Proposition 4.8 (`\label{pap1-MooreOsgoodstep}`) of
`arXiv:2312.02805v1` on the entire open upper half-plane `{z : ℂ | 0 < z.im}` under standard Lean
axioms, together with a finite-matrix counterexample to the literal missing `i` factor in
`∂_u G_N(0, z)`.

## Main declarations

* `Papers.«arxiv-2312.02805».tendsto_meanWeightedResolventElem_apply`,
  `Papers.«arxiv-2312.02805».tendsto_meanWeightedResolventElem_uniform`,
  `Papers.«arxiv-2312.02805».prop_banachConcentration`: Proposition 4.7
  (`\label{pap1-Banachconcentration}`).
* `Papers.«arxiv-2312.02805».tendsto_mean_resolventFunctionalG_apply`,
  `Papers.«arxiv-2312.02805».tendsto_mean_resolventFunctionalG_uniform`,
  `Papers.«arxiv-2312.02805».theorem_analyticResolventFunctional`: Theorem 2.7
  (`\label{pap1-Resolventtheorem}`, Eqs. (2.8)–(2.10)).
* `Papers.«arxiv-2312.02805».norm_mean_resolventFunctionalG_sub_one_div_sub_trace_le`,
  `Papers.«arxiv-2312.02805».hasDerivAt_mean_resolventFunctionalG_zero`,
  `Papers.«arxiv-2312.02805».tendsto_mean_resolventTransform_sparseScaledAdj`,
  `Papers.«arxiv-2312.02805».hasDerivWithinAt_constKhorunzhyOp_khorunzhyFixedPoint_zero`:
  Proposition 4.8 (`\label{pap1-MooreOsgoodstep}`) with the exact `i` factor.
* `Papers.«arxiv-2312.02805».resolventFunctionalG_deriv_missing_I_counterexample`: refutes
  `main.tex:615, 2133` literal `∂_u G_N(0, z) = S_{A_N}(z)`.

## Source correspondence & errata

`main.tex` (`arXiv:2312.02805v1`), Section 2.2 & Section 4.4–4.5:
* Proposition 4.7 (`\label{pap1-Banachconcentration}`), Theorem 2.7
  (`\label{pap1-Resolventtheorem}`), and Proposition 4.8 (`\label{pap1-MooreOsgoodstep}`).
* `resolventFunctionalG_deriv_missing_I_counterexample`: `main.tex:615, 2133` writes
  `∂_u G_N(0, z) = tr(R_{A_N}(z))` without the imaginary unit `i`.
-/

public section

noncomputable section

open Complex Filter Matrix MeasureTheory Metric ProbabilityTheory Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal Real

namespace Papers.arxiv_2312_02805

private lemma prob_ier_res {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : ∀ N, Measure (Ω N)} {M : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℝ} {ε : ℕ → ℝ}
    {f : ℝ → ℝ → ℝ} {w : ℕ → ℕ → ℝ} (hM : IsIERAdjacencyEnsemble P M ε f w) (N : ℕ) :
    IsProbabilityMeasure (P N) :=
  (isSymmetricBernoulliMatrix_def (P N) (M N) _ ▸ hM.symmBernoulli N).1

/-! ### Section 1: Proposition 4.7 (`\label{pap1-Banachconcentration}`) -/

/-- Pointwise convergence of `E[g_N](p, z)` to `khorunzhyFixedPoint f μ_w lam z p` for every
`z ∈ ℂ⁺` and every IER ensemble satisfying Assumptions A.2–A.4 (`Proposition 4.7`). -/
theorem tendsto_meanWeightedResolventElem_apply {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : ∀ N, Measure (Ω N)} {M : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℝ}
    {ε : ℕ → ℝ} {lam : ℝ} {f : ℝ → ℝ → ℝ} {w : ℕ → ℕ → ℝ} {μ_w : ProbabilityMeasure ℝ}
    (hf : IsLipschitzIERKernel f) (hε : IsSparseScaling ε lam)
    (hw : HasLimitingWeightLaw w μ_w) (hM : IsIERAdjacencyEnsemble P M ε f w)
    {z : ℂ} (hz : 0 < z.im) (p : ℝ≥0 × ℝ≥0) :
    Tendsto (fun N : ℕ ↦ meanWeightedResolventElem P M lam f hf.isIERKernel w
      (hasLimitingWeightLaw_def w μ_w ▸ hw).1 (fun n ω ↦ (hM.symmBernoulli n).isSymm ω) N hz p)
      atTop (𝓝 (khorunzhyFixedPoint f μ_w lam z p)) := by
  have hlam : 0 < lam := (isSparseScaling_def ε lam ▸ hε).1
  have hμ : (μ_w : Measure ℝ) (Set.Iio 0) = 0 := (hasLimitingWeightLaw_def w μ_w ▸ hw).2.1
  have hw_nn := (hasLimitingWeightLaw_def w μ_w ▸ hw).1
  obtain ⟨C_f, hCf, hf_bdd⟩ := hf.isIERKernel.exists_pos_bound
  let Ω : Set ℂ := {z' : ℂ | 0 < z'.im}
  let η₀ : ℝ := khorunzhyImThreshold lam C_f (2 * C_f)
  let A : Set ℂ := {z' : ℂ | η₀ < z'.im}
  let z₀ : ℂ := ((η₀ + 1 : ℝ) : ℂ) * Complex.I
  have hη₀ : 0 ≤ η₀ := by dsimp [η₀]; rw [khorunzhyImThreshold_def]; positivity
  have hAΩ : A ⊆ Ω := fun _ hwA ↦ lt_of_le_of_lt hη₀ hwA
  have hz₀_mem : z₀ ∈ Ω := by simp [Ω, z₀]; linarith
  have hz₀_acc : AccPt z₀ (𝓟 A) := by
    rw [accPt_iff_frequently_nhdsNE]
    have hA_nhds : A ∈ 𝓝 z₀ := (isOpen_lt continuous_const Complex.continuous_im).mem_nhds
      (show η₀ < z₀.im by simp [z₀])
    have hA_ev : ∀ᶠ z' in 𝓝[≠] z₀, z' ∈ A := mem_nhdsWithin_of_mem_nhds hA_nhds
    exact hA_ev.frequently
  let F : ℕ → ℂ → ℂ := fun N z' ↦
    if hz'_im : 0 < z'.im then
      meanWeightedResolventElem P M lam f hf.isIERKernel w hw_nn
        (fun n ω ↦ (hM.symmBernoulli n).isSymm ω) N hz'_im p
    else 0
  have hF : ∀ N : ℕ, DifferentiableOn ℂ (F N) Ω := fun N ↦
    differentiableOn_meanWeightedResolventElem hf.isIERKernel hw_nn hM N p
  have hb : TauCeti.IsLocallyBoundedOn F Ω :=
    TauCeti.isLocallyBoundedOn_of_forall_norm_le fun N z' hz'_im ↦ by
      have hz'' : 0 < z'.im := hz'_im
      simpa [F, dite_eq_left_of_eq_true (eq_true hz'')] using
        norm_meanWeightedResolventElem_apply_le hf.isIERKernel hCf.le hf_bdd hw_nn hM N hz'' p
  have hpoint : ∀ z' ∈ A, Tendsto (fun N : ℕ ↦ F N z') atTop
      (𝓝 (khorunzhyFixedPoint f μ_w lam z' p)) := fun z' hz'A ↦ by
    have hz'_ge : η₀ ≤ z'.im := le_of_lt hz'A
    have hz'' : 0 < z'.im := hAΩ hz'A
    have hfp_ball : khorunzhyFixedPoint f μ_w lam z' ∈ Metric.closedBall (0 : WeightedContSpace)
        (2 * C_f) := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (norm_khorunzhyFixedPoint_le hf hμ hlam hCf.le hf_bdd hz'').trans (by linarith)
    have hfp_fix := khorunzhyOp_khorunzhyFixedPoint hf hμ hlam hz''
    have htend := tendsto_meanWeightedResolventElem_highIm hf hε hw hM hCf.le hf_bdd hz'_ge
      (khorunzhyFixedPoint f μ_w lam z') hfp_ball hfp_fix
    have hcomp := ((evalWeightedCLM p).continuous.tendsto _).comp htend
    simpa [F, dite_eq_left_of_eq_true (eq_true hz''), Function.comp_def] using hcomp
  obtain ⟨g, hg_diff, hg_conv⟩ := TauCeti.vitali
    (isOpen_lt continuous_const Complex.continuous_im) (convex_halfSpace_im_gt 0).isPreconnected
    hF hb hAΩ hz₀_mem hz₀_acc fun z' hz'A ↦ ⟨_, hpoint z' hz'A⟩
  have hU_open : IsOpen Ω := isOpen_lt continuous_const Complex.continuous_im
  have heq : g z = khorunzhyFixedPoint f μ_w lam z p := by
    refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (hg_diff.analyticOnNhd hU_open)
      ((differentiableOn_khorunzhyFixedPoint hf hμ hlam p).analyticOnNhd hU_open)
      (convex_halfSpace_im_gt 0).isPreconnected hz₀_mem ?_ hz
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds
      (show η₀ < z₀.im by simp [z₀])] with z' hz'A
    exact tendsto_nhds_unique (hg_conv.tendsto_at (hAΩ hz'A)) (hpoint z' hz'A)
  simpa [F, dite_eq_left_of_eq_true (eq_true hz), heq] using hg_conv.tendsto_at hz

/-- Uniform convergence of `E[g_N](x, u, z)` to `khorunzhyFixedPoint f μ_w lam z (x, u)` over
`u ∈ [0, U]` for every `z ∈ ℂ⁺` and `x ≥ 0` (`Proposition 4.7`). -/
theorem tendsto_meanWeightedResolventElem_uniform {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : ∀ N, Measure (Ω N)} {M : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℝ}
    {ε : ℕ → ℝ} {lam : ℝ} {f : ℝ → ℝ → ℝ} {w : ℕ → ℕ → ℝ} {μ_w : ProbabilityMeasure ℝ}
    (hf : IsLipschitzIERKernel f) (hε : IsSparseScaling ε lam)
    (hw : HasLimitingWeightLaw w μ_w) (hM : IsIERAdjacencyEnsemble P M ε f w)
    {z : ℂ} (hz : 0 < z.im) (x : ℝ≥0) {U : ℝ} (hU : 0 ≤ U) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N in atTop, ∀ u : ℝ≥0, (u : ℝ) ≤ U →
      ‖meanWeightedResolventElem P M lam f hf.isIERKernel w
          (hasLimitingWeightLaw_def w μ_w ▸ hw).1 (fun n ω ↦ (hM.symmBernoulli n).isSymm ω)
          N hz (x, u) -
        khorunzhyFixedPoint f μ_w lam z (x, u)‖ < δ := by
  have hlam : 0 < lam := (isSparseScaling_def ε lam ▸ hε).1
  have hμ : (μ_w : Measure ℝ) (Set.Iio 0) = 0 := (hasLimitingWeightLaw_def w μ_w ▸ hw).2.1
  have hw_nn := (hasLimitingWeightLaw_def w μ_w ▸ hw).1
  obtain ⟨C_f, hCf, hf_bdd⟩ := hf.isIERKernel.exists_pos_bound
  obtain ⟨C_L, _, hf_lip⟩ := hf.exists_lipschitz
  rcases hU.eq_or_lt with rfl | hU_pos
  · have ht := (tendsto_meanWeightedResolventElem_apply hf hε hw hM hz (x, 0)).eventually
      (Metric.ball_mem_nhds _ hδ)
    refine ht.mono fun N hN u hu ↦ ?_
    have hu0 : u = 0 := NNReal.coe_injective (le_antisymm hu u.coe_nonneg)
    simpa [hu0, dist_eq_norm] using hN
  · let L : ℝ := C_f / z.im + 1
    have hL : 0 < L := by positivity
    let K : ℕ := Nat.ceil (3 * L * U / δ) + 1
    have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
    have hstep_lt : (C_f / z.im) * (U / (K : ℝ)) < δ / 3 := by
      have hceil : 3 * L * U / δ < (K : ℝ) := by
        have h1 := Nat.le_ceil (3 * L * U / δ)
        have h2 : (Nat.ceil (3 * L * U / δ) : ℝ) < (K : ℝ) := by exact_mod_cast Nat.lt_succ_self _
        linarith
      have hKU : U / (K : ℝ) < δ / (3 * L) := by
        rw [div_lt_div_iff₀ hK_pos (by positivity)]
        have h3 : (3 * L * U / δ) * δ = 3 * L * U := by field_simp [hδ.ne']
        nlinarith [mul_lt_mul_of_pos_right hceil hδ]
      calc (C_f / z.im) * (U / (K : ℝ))
          ≤ L * (U / (K : ℝ)) := mul_le_mul_of_nonneg_right (by dsimp [L]; linarith) (by positivity)
        _ < L * (δ / (3 * L)) := mul_lt_mul_of_pos_left hKU hL
        _ = δ / 3 := by field_simp [hL.ne']
    let uGrid : ℕ → ℝ≥0 := fun k ↦ ⟨(k : ℝ) * U / (K : ℝ), by positivity⟩
    have hev_grid : ∀ᶠ N in atTop, ∀ k ∈ Finset.range (K + 1),
        ‖meanWeightedResolventElem P M lam f hf.isIERKernel w hw_nn
            (fun n ω ↦ (hM.symmBernoulli n).isSymm ω) N hz (x, uGrid k) -
          khorunzhyFixedPoint f μ_w lam z (x, uGrid k)‖ < δ / 3 := by
      rw [Filter.eventually_all_finset]
      intro k _
      simpa only [dist_eq_norm] using
        (tendsto_meanWeightedResolventElem_apply hf hε hw hM hz (x, uGrid k)).eventually
          (Metric.ball_mem_nhds _ (show (0 : ℝ) < δ / 3 by positivity))
    refine hev_grid.mono fun N hN u hu ↦ ?_
    let k : ℕ := Nat.floor ((u : ℝ) * (K : ℝ) / U)
    have hk_le : k ≤ K := Nat.floor_le_of_le (by
      rw [div_le_iff₀ hU_pos]
      exact (mul_le_mul_of_nonneg_right hu hK_pos.le).trans_eq (mul_comm U (K : ℝ)))
    have hk_mem : k ∈ Finset.range (K + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk_le)
    have hk_lo : (k : ℝ) ≤ (u : ℝ) * (K : ℝ) / U := Nat.floor_le (by positivity)
    have hk_hi : (u : ℝ) * (K : ℝ) / U < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    have hdiff_u : |(u : ℝ) - (uGrid k : ℝ)| ≤ U / (K : ℝ) := by
      have hu_grid_coe : (uGrid k : ℝ) = (k : ℝ) * U / (K : ℝ) := rfl
      have h0 : 0 ≤ (u : ℝ) - (uGrid k : ℝ) := by
        rw [hu_grid_coe, sub_nonneg, div_le_iff₀ hK_pos]
        exact (mul_le_mul_of_nonneg_right hk_lo hU_pos.le).trans_eq (by
          field_simp [hU_pos.ne'])
      have h1 : (u : ℝ) - (uGrid k : ℝ) < U / (K : ℝ) := by
        rw [hu_grid_coe]
        have hm := mul_lt_mul_of_pos_right hk_hi hU_pos
        rw [div_mul_cancel₀ _ hU_pos.ne'] at hm
        have hdiv := (div_lt_div_iff_of_pos_right hK_pos).mpr hm
        rw [mul_div_cancel_right₀ _ hK_pos.ne'] at hdiv
        linarith [show ((k : ℝ) + 1) * U / (K : ℝ) = (k : ℝ) * U / (K : ℝ) + U / (K : ℝ) by ring]
      rw [abs_of_nonneg h0]; exact h1.le
    have h1 := (norm_meanWeightedResolventElem_sub_u_le (lam := lam) hf.isIERKernel hCf.le hf_bdd
      hw_nn hM N hz x u (uGrid k)).trans (mul_le_mul_of_nonneg_left hdiff_u (by positivity))
      |>.trans_lt hstep_lt
    have h2 := hN k hk_mem
    have h3 : ‖khorunzhyFixedPoint f μ_w lam z (x, uGrid k) -
        khorunzhyFixedPoint f μ_w lam z (x, u)‖ < δ / 3 := by
      have hfp := norm_khorunzhyFixedPoint_sub_le hf hμ hlam hCf.le hf_bdd hf_lip hz x x
        (uGrid k) u
      rw [sub_self, abs_zero, mul_zero, zero_add, abs_sub_comm] at hfp
      exact (hfp.trans (mul_le_mul_of_nonneg_left hdiff_u (by positivity))).trans_lt hstep_lt
    have htri := norm_sub_le_norm_sub_add_norm_sub
      (meanWeightedResolventElem P M lam f hf.isIERKernel w hw_nn
        (fun n ω ↦ (hM.symmBernoulli n).isSymm ω) N hz (x, u))
      (meanWeightedResolventElem P M lam f hf.isIERKernel w hw_nn
        (fun n ω ↦ (hM.symmBernoulli n).isSymm ω) N hz (x, uGrid k))
      (khorunzhyFixedPoint f μ_w lam z (x, u))
    have htri2 := norm_sub_le_norm_sub_add_norm_sub
      (meanWeightedResolventElem P M lam f hf.isIERKernel w hw_nn
        (fun n ω ↦ (hM.symmBernoulli n).isSymm ω) N hz (x, uGrid k))
      (khorunzhyFixedPoint f μ_w lam z (x, uGrid k))
      (khorunzhyFixedPoint f μ_w lam z (x, u))
    linarith

/-- Uniform convergence on `[0, 1]` of `E[g_N](x, u, z)` to `φ*(x, u)` (`Proposition 4.7`). -/
theorem tendsto_meanWeightedResolventElem_uniform_Icc_zero_one {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)}
    {M : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℝ} {ε : ℕ → ℝ} {lam : ℝ}
    {f : ℝ → ℝ → ℝ} {w : ℕ → ℕ → ℝ} {μ_w : ProbabilityMeasure ℝ}
    (hf : IsLipschitzIERKernel f) (hε : IsSparseScaling ε lam)
    (hw : HasLimitingWeightLaw w μ_w) (hM : IsIERAdjacencyEnsemble P M ε f w)
    {z : ℂ} (hz : 0 < z.im) (x : ℝ≥0) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N in atTop, ∀ u : ℝ≥0, (u : ℝ) ≤ 1 →
      ‖meanWeightedResolventElem P M lam f hf.isIERKernel w
          (hasLimitingWeightLaw_def w μ_w ▸ hw).1 (fun n ω ↦ (hM.symmBernoulli n).isSymm ω)
          N hz (x, u) -
        khorunzhyFixedPoint f μ_w lam z (x, u)‖ < δ :=
  tendsto_meanWeightedResolventElem_uniform hf hε hw hM hz x zero_le_one hδ

/-- **Proposition 4.7 (`\label{pap1-Banachconcentration}`)**: global upper-half-plane uniform
convergence of `E[g_N]` on `u ∈ [0, 1]` together with `L²` Banach concentration of `g_N` and
`G_tilde_N`. -/
theorem prop_banachConcentration {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : ∀ N, Measure (Ω N)} {M : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℝ}
    {ε : ℕ → ℝ} {lam : ℝ} {f : ℝ → ℝ → ℝ} {w : ℕ → ℕ → ℝ} {μ_w : ProbabilityMeasure ℝ}
    (hf : IsLipschitzIERKernel f) (hε : IsSparseScaling ε lam)
    (hw : HasLimitingWeightLaw w μ_w) (hM : IsIERAdjacencyEnsemble P M ε f w)
    {z : ℂ} (hz : 0 < z.im) :
    (∀ (x : ℝ≥0) {δ : ℝ}, 0 < δ → ∀ᶠ N in atTop, ∀ u : ℝ≥0, (u : ℝ) ≤ 1 →
      ‖meanWeightedResolventElem P M lam f hf.isIERKernel w
          (hasLimitingWeightLaw_def w μ_w ▸ hw).1 (fun n ω ↦ (hM.symmBernoulli n).isSymm ω)
          N hz (x, u) -
        khorunzhyFixedPoint f μ_w lam z (x, u)‖ < δ) ∧
    Tendsto (fun N ↦ ∫ ω, ‖weightedResolventElem f hf.isIERKernel w
          ((hasLimitingWeightLaw_def w μ_w ▸ hw).1 (N + 1))
          (sparseScaledAdj lam (M (N + 1) ω)) (hM.isSymm_sparseScaledAdj lam (N + 1) ω) hz -
        ∫ ω', weightedResolventElem f hf.isIERKernel w
          ((hasLimitingWeightLaw_def w μ_w ▸ hw).1 (N + 1))
          (sparseScaledAdj lam (M (N + 1) ω')) (hM.isSymm_sparseScaledAdj lam (N + 1) ω') hz
          ∂(P (N + 1))‖ ^ 2 ∂(P (N + 1))) atTop (𝓝 0) ∧
    Tendsto (fun N ↦ ∫ ω, ‖constResolventElem (sparseScaledAdj lam (M (N + 1) ω))
          (hM.isSymm_sparseScaledAdj lam (N + 1) ω) hz -
        ∫ ω', constResolventElem (sparseScaledAdj lam (M (N + 1) ω'))
          (hM.isSymm_sparseScaledAdj lam (N + 1) ω') hz ∂(P (N + 1))‖ ^ 2 ∂(P (N + 1)))
      atTop (𝓝 0) :=
  ⟨fun x {_δ} hδ ↦ tendsto_meanWeightedResolventElem_uniform_Icc_zero_one hf hε hw hM hz x hδ,
    tendsto_sq_norm_weightedResolventElem_sub_expectation hf hε hw hM hz,
    tendsto_sq_norm_constResolventElem_sub_expectation hf.isIERKernel hε
      (hasLimitingWeightLaw_def w μ_w ▸ hw).1 hM hz⟩

/-! ### Section 2: Theorem 2.7 (`\label{pap1-Resolventtheorem}`) -/

private lemma tendsto_constKhorunzhyOp_meanWeighted_khorunzhyFixedPoint {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)}
    {M : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℝ} {ε : ℕ → ℝ} {lam : ℝ}
    {f : ℝ → ℝ → ℝ} {w : ℕ → ℕ → ℝ} {μ_w : ProbabilityMeasure ℝ}
    (hf : IsLipschitzIERKernel f) (hε : IsSparseScaling ε lam)
    (hw : HasLimitingWeightLaw w μ_w) (hM : IsIERAdjacencyEnsemble P M ε f w)
    {z : ℂ} (hz : 0 < z.im) (x u : ℝ≥0) :
    Tendsto (fun N : ℕ ↦ constKhorunzhyOp f μ_w lam z
        (meanWeightedResolventElem P M lam f hf.isIERKernel w
          (hasLimitingWeightLaw_def w μ_w ▸ hw).1 (fun n ω ↦ (hM.symmBernoulli n).isSymm ω) N hz)
        (x, u))
      atTop (𝓝 (constKhorunzhyOp f μ_w lam z (khorunzhyFixedPoint f μ_w lam z) (x, u))) := by
  have hlam : 0 < lam := (isSparseScaling_def ε lam ▸ hε).1
  have hμ : (μ_w : Measure ℝ) (Set.Iio 0) = 0 := (hasLimitingWeightLaw_def w μ_w ▸ hw).2.1
  have hw_nn := (hasLimitingWeightLaw_def w μ_w ▸ hw).1
  obtain ⟨C_f, hCf, hf_bdd⟩ := hf.isIERKernel.exists_pos_bound
  simp_rw [constKhorunzhyOp_apply hlam hz hμ hf.isIERKernel.continuousOn hCf.le
    (fun _ _ hx hy ↦ ⟨hf.isIERKernel.nonneg hx hy, hf_bdd hx hy⟩) _ x u]
  refine tendsto_const_nhds.sub ?_
  have hae : ∀ᵐ y ∂(μ_w : Measure ℝ), 0 ≤ y := ae_iff.mpr (by convert hμ using 2; ext y; simp)
  have hbj : Continuous (Real.besselJ 1) := by simpa using Real.continuous_besselJ_int 1
  have hmeas_bessel_v (φ : WeightedContSpace) (y : ℝ) :
      AEStronglyMeasurable (fun v : ℝ ↦
        ((Real.besselJ 1 (2 * Real.sqrt ((u : ℝ) * v)) / Real.sqrt v : ℝ) : ℂ) *
          Complex.exp (Complex.I * (v : ℂ) * z) *
          Complex.exp ((lam : ℂ) * φ (Real.toNNReal y, Real.toNNReal (v / lam))))
        (volume.restrict (Set.Ioi 0)) :=
    ((ContinuousOn.mul (ContinuousOn.mul (Complex.continuous_ofReal.comp_continuousOn
      (ContinuousOn.div ((hbj.comp (continuous_const.mul (Real.continuous_sqrt.comp
        (continuous_const.mul continuous_id)))).continuousOn) Real.continuous_sqrt.continuousOn
        fun v hv ↦ (Real.sqrt_pos.mpr hv).ne')) (by fun_prop))
      (Complex.continuous_exp.comp (continuous_const.mul (φ.continuous_toFun.comp
        (continuous_const.prodMk (continuous_real_toNNReal.comp
          (continuous_id.div_const lam)))))).continuousOn)).aestronglyMeasurable
      measurableSet_Ioi
  have hpt_bessel : ∀ᵐ y ∂(μ_w : Measure ℝ), Tendsto (fun N : ℕ ↦
      (Real.exp (-lam * degreeFn f μ_w y) : ℂ) *
        besselTransform z (fun v ↦ Complex.exp ((lam : ℂ) *
          meanWeightedResolventElem P M lam f hf.isIERKernel w hw_nn
            (fun n ω ↦ (hM.symmBernoulli n).isSymm ω) N hz
            (Real.toNNReal y, Real.toNNReal (v / lam)))) (u : ℝ)) atTop
      (𝓝 ((Real.exp (-lam * degreeFn f μ_w y) : ℂ) *
        besselTransform z (fun v ↦ Complex.exp ((lam : ℂ) *
          khorunzhyFixedPoint f μ_w lam z
            (Real.toNNReal y, Real.toNNReal (v / lam)))) (u : ℝ))) := by
    filter_upwards [hae] with y _
    simp_rw [besselTransform_def]
    refine tendsto_const_nhds.mul (tendsto_const_nhds.mul ?_)
    refine tendsto_integral_of_dominated_convergence
      (fun v ↦ (Real.sqrt v)⁻¹ * Real.exp (-z.im * v) * Real.exp (lam * C_f))
      (fun N ↦ hmeas_bessel_v _ y) ((integral_inv_sqrt_exp_neg_le hz).1.mul_const _)
      (fun N ↦ by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
        refine (norm_besselKernel_mul_le hz (u : ℝ) v hv _).trans (mul_le_mul_of_nonneg_left ?_
          (by positivity))
        rw [Complex.norm_exp]
        exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans (by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam.le]
          exact mul_le_mul_of_nonneg_left (norm_meanWeightedResolventElem_apply_le hf.isIERKernel
            hCf.le hf_bdd hw_nn hM N hz _) hlam.le)))
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with v _
          exact tendsto_const_nhds.mul (Complex.continuous_exp.tendsto _ |>.comp
            (tendsto_const_nhds.mul (tendsto_meanWeightedResolventElem_apply hf hε hw hM hz _))))
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ (u : ℝ) * Real.exp (lam * C_f) / z.im)
    (fun N ↦ (integrable_constKhorunzhy_integrand hlam hz hμ hf.isIERKernel.continuousOn hCf.le
      (fun _ _ hx hy ↦ ⟨hf.isIERKernel.nonneg hx hy, hf_bdd hx hy⟩) _ u).aestronglyMeasurable)
    (integrable_const _) (fun N ↦ by
      filter_upwards [hae] with y hy
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      have hexp1 : Real.exp (-lam * degreeFn f μ_w y) ≤ 1 := Real.exp_le_one_iff.mpr (by
        nlinarith [degreeFn_nonneg hμ (fun _ _ hx hy' ↦ hf.isIERKernel.nonneg hx hy') hy])
      exact (mul_le_mul hexp1 (norm_besselTransform_le hz (Filter.Eventually.of_forall fun v ↦ by
        rw [Complex.norm_exp]
        exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans (by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam.le]
          exact mul_le_mul_of_nonneg_left (norm_meanWeightedResolventElem_apply_le hf.isIERKernel
            hCf.le hf_bdd hw_nn hM N hz _) hlam.le))) u.coe_nonneg)
        (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
    hpt_bessel

/-- Pointwise convergence `E[G_N(u, z)] → constKhorunzhyOp f μ_w lam z (khorunzhyFixedPoint ...)`
at `(0, u)` for every `z ∈ ℂ⁺` and `u ≥ 0` (`Theorem 2.7`, Eq. `(2.8)`). -/
theorem tendsto_mean_resolventFunctionalG_apply {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : ∀ N, Measure (Ω N)} {M : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℝ}
    {ε : ℕ → ℝ} {lam : ℝ} {f : ℝ → ℝ → ℝ} {w : ℕ → ℕ → ℝ} {μ_w : ProbabilityMeasure ℝ}
    (hf : IsLipschitzIERKernel f) (hε : IsSparseScaling ε lam)
    (hw : HasLimitingWeightLaw w μ_w) (hM : IsIERAdjacencyEnsemble P M ε f w)
    {z : ℂ} (hz : 0 < z.im) (u : ℝ≥0) :
    Tendsto (fun N : ℕ ↦
      ∫ ω, resolventFunctionalG (sparseScaledAdj lam (M (N + 1) ω)) (u : ℝ) z ∂(P (N + 1)))
      atTop (𝓝 (constKhorunzhyOp f μ_w lam z (khorunzhyFixedPoint f μ_w lam z) (0, u))) := by
  have hres := tendsto_norm_meanConstResolventElem_sub_constKhorunzhyOp hf hε hw hM hz
  have hdiff0 : Tendsto (fun N : ℕ ↦
      (∫ ω, resolventFunctionalG (sparseScaledAdj lam (M (N + 1) ω)) (u : ℝ) z ∂(P (N + 1))) -
        constKhorunzhyOp f μ_w lam z (meanWeightedResolventElem P M lam f hf.isIERKernel w
          (hasLimitingWeightLaw_def w μ_w ▸ hw).1 (fun n ω ↦ (hM.symmBernoulli n).isSymm ω) N hz)
          (0, u)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_)
      (by simpa using hres.const_mul (Real.sqrt (1 + (u : ℝ))))
    have heval := ((meanConstResolventElem P M lam (fun n ω ↦ (hM.symmBernoulli n).isSymm ω) N hz -
      constKhorunzhyOp f μ_w lam z (meanWeightedResolventElem P M lam f hf.isIERKernel w
        (hasLimitingWeightLaw_def w μ_w ▸ hw).1 (fun n ω ↦ (hM.symmBernoulli n).isSymm ω) N hz))
      |>.norm_apply_le 0 u).trans_eq (mul_comm _ _)
    simpa only [WeightedContSpace.sub_apply,
      meanConstResolventElem_apply hM N hz (0, u)] using heval
  have hlim := tendsto_constKhorunzhyOp_meanWeighted_khorunzhyFixedPoint hf hε hw hM hz 0 u
  simpa using hdiff0.add hlim

/-- Uniform-in-`N` `u`-Lipschitz bound `‖E[G_N(u₁, z)] - E[G_N(u₂, z)]‖ ≤ z.im⁻¹ * |u₁ - u₂|`
for nonnegative `u₁, u₂`. -/
theorem norm_mean_resolventFunctionalG_sub_le {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : ∀ N, Measure (Ω N)} {M : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℝ}
    {ε : ℕ → ℝ} {lam : ℝ} {f : ℝ → ℝ → ℝ} {w : ℕ → ℕ → ℝ}
    (hM : IsIERAdjacencyEnsemble P M ε f w) (N : ℕ) {z : ℂ} (hz : 0 < z.im)
    {u₁ u₂ : ℝ} (hu₁ : 0 ≤ u₁) (hu₂ : 0 ≤ u₂) :
    ‖(∫ ω, resolventFunctionalG (sparseScaledAdj lam (M (N + 1) ω)) u₁ z ∂(P (N + 1))) -
      (∫ ω, resolventFunctionalG (sparseScaledAdj lam (M (N + 1) ω)) u₂ z ∂(P (N + 1)))‖ ≤
      z.im⁻¹ * |u₁ - u₂| := by
  have hP := prob_ier_res hM (N + 1)
  have hint (u : ℝ) : Integrable (fun ω ↦
      resolventFunctionalG (sparseScaledAdj lam (M (N + 1) ω)) u z) (P (N + 1)) :=
    integrable_of_symmBernoulli (hM.symmBernoulli (N + 1)) fun B ↦
      resolventFunctionalG (sparseScaledAdj lam B.1) u z
  rw [← integral_sub (hint u₁) (hint u₂)]
  refine (norm_integral_le_of_norm_le (integrable_const (z.im⁻¹ * |u₁ - u₂|))
    (Filter.Eventually.of_forall fun ω ↦ ?_)).trans_eq (by simp)
  set A := sparseScaledAdj lam (M (N + 1) ω)
  have hA : A.IsSymm := isSymm_sparseScaledAdj lam ((hM.symmBernoulli (N + 1)).isSymm ω)
  have hn_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  rw [resolventFunctionalG_apply, resolventFunctionalG_apply, ← mul_sub, norm_mul, norm_inv,
    Complex.norm_natCast, ← Finset.sum_sub_distrib]
  have hterm (k : Fin (N + 1)) :
      ‖Complex.exp (Complex.I * (u₁ : ℂ) * matResolvent A z k k) -
        Complex.exp (Complex.I * (u₂ : ℂ) * matResolvent A z k k)‖ ≤ z.im⁻¹ * |u₁ - u₂| :=
    (norm_exp_I_mul_sub_exp_I_mul_le hu₁ hu₂ (im_matResolvent_self_pos hA hz k).le).trans
      (mul_le_mul_of_nonneg_right (norm_matResolvent_apply_le hA hz k k) (abs_nonneg _))
  exact (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ ↦
    hterm k).trans_eq (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]))) (inv_nonneg.mpr hn_pos.le)).trans_eq (by field_simp [hn_pos.ne'])

/-- Uniform convergence on `[0, U]` (hence `(0, 1]`) of `E[G_N(u, z)]` to the Bessel–Khorunzhy
limiting integral (`Theorem 2.7`, Eq. `(2.8)`). -/
theorem tendsto_mean_resolventFunctionalG_uniform {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : ∀ N, Measure (Ω N)} {M : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℝ}
    {ε : ℕ → ℝ} {lam : ℝ} {f : ℝ → ℝ → ℝ} {w : ℕ → ℕ → ℝ} {μ_w : ProbabilityMeasure ℝ}
    (hf : IsLipschitzIERKernel f) (hε : IsSparseScaling ε lam)
    (hw : HasLimitingWeightLaw w μ_w) (hM : IsIERAdjacencyEnsemble P M ε f w)
    {z : ℂ} (hz : 0 < z.im) {U : ℝ} (hU : 0 ≤ U) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N in atTop, ∀ u : ℝ≥0, (u : ℝ) ≤ U →
      ‖(∫ ω, resolventFunctionalG (sparseScaledAdj lam (M (N + 1) ω)) (u : ℝ) z ∂(P (N + 1))) -
        constKhorunzhyOp f μ_w lam z (khorunzhyFixedPoint f μ_w lam z) (0, u)‖ < δ := by
  rcases hU.eq_or_lt with rfl | hU_pos
  · exact ((tendsto_mean_resolventFunctionalG_apply hf hε hw hM hz 0).eventually
      (Metric.ball_mem_nhds _ hδ)).mono fun N hN u hu ↦ by
        have hu0 : u = 0 := NNReal.coe_injective (le_antisymm hu u.coe_nonneg)
        simpa [hu0, dist_eq_norm] using hN
  · let L : ℝ := z.im⁻¹ + 1
    have hL : 0 < L := by positivity
    let K : ℕ := Nat.ceil (3 * L * U / δ) + 1
    have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
    have hstep_lt : z.im⁻¹ * (U / (K : ℝ)) < δ / 3 := by
      have hceil : 3 * L * U / δ < (K : ℝ) := by
        have h1 := Nat.le_ceil (3 * L * U / δ)
        have h2 : (Nat.ceil (3 * L * U / δ) : ℝ) < (K : ℝ) := by exact_mod_cast Nat.lt_succ_self _
        linarith
      have hKU : U / (K : ℝ) < δ / (3 * L) := by
        rw [div_lt_div_iff₀ hK_pos (by positivity)]
        have h3 : (3 * L * U / δ) * δ = 3 * L * U := by field_simp [hδ.ne']
        nlinarith [mul_lt_mul_of_pos_right hceil hδ]
      calc z.im⁻¹ * (U / (K : ℝ))
          ≤ L * (U / (K : ℝ)) := mul_le_mul_of_nonneg_right (by dsimp [L]; linarith) (by positivity)
        _ < L * (δ / (3 * L)) := mul_lt_mul_of_pos_left hKU hL
        _ = δ / 3 := by field_simp [hL.ne']
    let uGrid : ℕ → ℝ≥0 := fun k ↦ ⟨(k : ℝ) * U / (K : ℝ), by positivity⟩
    have hev_grid : ∀ᶠ N in atTop, ∀ k ∈ Finset.range (K + 1),
        ‖(∫ ω, resolventFunctionalG (sparseScaledAdj lam (M (N + 1) ω)) (uGrid k : ℝ) z
            ∂(P (N + 1))) -
          constKhorunzhyOp f μ_w lam z (khorunzhyFixedPoint f μ_w lam z) (0, uGrid k)‖ < δ / 3 := by
      rw [Filter.eventually_all_finset]
      intro k _
      simpa only [dist_eq_norm] using
        (tendsto_mean_resolventFunctionalG_apply hf hε hw hM hz (uGrid k)).eventually
          (Metric.ball_mem_nhds _ (show (0 : ℝ) < δ / 3 by positivity))
    refine hev_grid.mono fun N hN u hu ↦ ?_
    let k : ℕ := Nat.floor ((u : ℝ) * (K : ℝ) / U)
    have hk_le : k ≤ K := Nat.floor_le_of_le (by
      rw [div_le_iff₀ hU_pos]
      exact (mul_le_mul_of_nonneg_right hu hK_pos.le).trans_eq (mul_comm U (K : ℝ)))
    have hk_mem : k ∈ Finset.range (K + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk_le)
    have hk_lo : (k : ℝ) ≤ (u : ℝ) * (K : ℝ) / U := Nat.floor_le (by positivity)
    have hk_hi : (u : ℝ) * (K : ℝ) / U < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    have hdiff_u : |(u : ℝ) - (uGrid k : ℝ)| ≤ U / (K : ℝ) := by
      have hu_grid_coe : (uGrid k : ℝ) = (k : ℝ) * U / (K : ℝ) := rfl
      have h0 : 0 ≤ (u : ℝ) - (uGrid k : ℝ) := by
        rw [hu_grid_coe, sub_nonneg, div_le_iff₀ hK_pos]
        exact (mul_le_mul_of_nonneg_right hk_lo hU_pos.le).trans_eq (by
          field_simp [hU_pos.ne'])
      have h1 : (u : ℝ) - (uGrid k : ℝ) < U / (K : ℝ) := by
        rw [hu_grid_coe]
        have hm := mul_lt_mul_of_pos_right hk_hi hU_pos
        rw [div_mul_cancel₀ _ hU_pos.ne'] at hm
        have hdiv := (div_lt_div_iff_of_pos_right hK_pos).mpr hm
        rw [mul_div_cancel_right₀ _ hK_pos.ne'] at hdiv
        linarith [show ((k : ℝ) + 1) * U / (K : ℝ) = (k : ℝ) * U / (K : ℝ) + U / (K : ℝ) by ring]
      rw [abs_of_nonneg h0]; exact h1.le
    have h1 : ‖(∫ ω, resolventFunctionalG (sparseScaledAdj lam (M (N + 1) ω)) (u : ℝ) z
          ∂(P (N + 1))) -
        (∫ ω, resolventFunctionalG (sparseScaledAdj lam (M (N + 1) ω)) (uGrid k : ℝ) z
          ∂(P (N + 1)))‖ < δ / 3 :=
      (norm_mean_resolventFunctionalG_sub_le hM N hz u.coe_nonneg (uGrid k).coe_nonneg).trans
        (mul_le_mul_of_nonneg_left hdiff_u (by positivity)) |>.trans_lt hstep_lt
    have h2 := hN k hk_mem
    have hlim_lip : ‖constKhorunzhyOp f μ_w lam z (khorunzhyFixedPoint f μ_w lam z) (0, uGrid k) -
        constKhorunzhyOp f μ_w lam z (khorunzhyFixedPoint f μ_w lam z) (0, u)‖ ≤
        z.im⁻¹ * |(uGrid k : ℝ) - (u : ℝ)| := by
      refine le_of_tendsto ((tendsto_mean_resolventFunctionalG_apply hf hε hw hM hz (uGrid k)).sub
        (tendsto_mean_resolventFunctionalG_apply hf hε hw hM hz u)).norm
        (Eventually.of_forall fun n ↦ norm_mean_resolventFunctionalG_sub_le hM n hz
          (uGrid k).coe_nonneg u.coe_nonneg)
    have h3 : ‖constKhorunzhyOp f μ_w lam z (khorunzhyFixedPoint f μ_w lam z) (0, uGrid k) -
        constKhorunzhyOp f μ_w lam z (khorunzhyFixedPoint f μ_w lam z) (0, u)‖ < δ / 3 := by
      rw [abs_sub_comm] at hlim_lip
      exact (hlim_lip.trans (mul_le_mul_of_nonneg_left hdiff_u (by positivity))).trans_lt hstep_lt
    have htri := norm_sub_le_norm_sub_add_norm_sub
      (∫ ω, resolventFunctionalG (sparseScaledAdj lam (M (N + 1) ω)) (u : ℝ) z ∂(P (N + 1)))
      (∫ ω, resolventFunctionalG (sparseScaledAdj lam (M (N + 1) ω)) (uGrid k : ℝ) z ∂(P (N + 1)))
      (constKhorunzhyOp f μ_w lam z (khorunzhyFixedPoint f μ_w lam z) (0, u))
    have htri2 := norm_sub_le_norm_sub_add_norm_sub
      (∫ ω, resolventFunctionalG (sparseScaledAdj lam (M (N + 1) ω)) (uGrid k : ℝ) z ∂(P (N + 1)))
      (constKhorunzhyOp f μ_w lam z (khorunzhyFixedPoint f μ_w lam z) (0, uGrid k))
      (constKhorunzhyOp f μ_w lam z (khorunzhyFixedPoint f μ_w lam z) (0, u))
    linarith

/-- **Theorem 2.7 (`\label{pap1-Resolventtheorem}`, Eqs. `(2.8)`–`(2.10)`)**: for every `z ∈ ℂ⁺`,
the unique holomorphic fixed-point family `φ* = khorunzhyFixedPoint f μ_w lam` satisfies the
Khorunzhy fixed-point equation `(2.9)` on all `ℂ⁺`, `E[G_N(u, z)]` converges uniformly on
`u ∈ [0, 1]` to Eq. `(2.8)`, and `Var[G_N(u, z)] → 0`. -/
theorem theorem_analyticResolventFunctional {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : ∀ N, Measure (Ω N)} {M : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℝ}
    {ε : ℕ → ℝ} {lam : ℝ} {f : ℝ → ℝ → ℝ} {w : ℕ → ℕ → ℝ} {μ_w : ProbabilityMeasure ℝ}
    (hf : IsLipschitzIERKernel f) (hε : IsSparseScaling ε lam)
    (hw : HasLimitingWeightLaw w μ_w) (hM : IsIERAdjacencyEnsemble P M ε f w) :
    let φstar : ℂ → WeightedContSpace := khorunzhyFixedPoint f μ_w lam
    (∀ p : ℝ≥0 × ℝ≥0, DifferentiableOn ℂ (fun z ↦ φstar z p) {z : ℂ | 0 < z.im}) ∧
    (∀ z : ℂ, 0 < z.im → khorunzhyOp f μ_w lam z (φstar z) = φstar z) ∧
    (∀ φ : ℂ → WeightedContSpace,
      (∀ z : ℂ, 0 < z.im → khorunzhyOp f μ_w lam z (φ z) = φ z) →
      (∀ p : ℝ≥0 × ℝ≥0, DifferentiableOn ℂ (fun z ↦ φ z p) {z : ℂ | 0 < z.im}) →
      (∃ η > 0, ∃ R ≥ 0, ∀ z : ℂ, η ≤ z.im → ‖φ z‖ ≤ R) →
      ∀ z : ℂ, 0 < z.im → φ z = φstar z) ∧
    (∀ {z : ℂ}, 0 < z.im → ∀ {δ : ℝ}, 0 < δ → ∀ᶠ N in atTop, ∀ u : ℝ≥0, (u : ℝ) ≤ 1 →
      ‖(∫ ω, resolventFunctionalG (sparseScaledAdj lam (M (N + 1) ω)) (u : ℝ) z ∂(P (N + 1))) -
        constKhorunzhyOp f μ_w lam z (φstar z) (0, u)‖ < δ) ∧
    (∀ {z : ℂ}, 0 < z.im → ∀ (u : ℝ), 0 ≤ u →
      Tendsto (fun N : ℕ ↦
        ∫ ω, ‖resolventFunctionalG (sparseScaledAdj lam (M (N + 1) ω)) u z -
          ∫ ω', resolventFunctionalG (sparseScaledAdj lam (M (N + 1) ω')) u z ∂(P (N + 1))‖ ^ 2
          ∂(P (N + 1))) atTop (𝓝 0)) := by
  have hlam : 0 < lam := (isSparseScaling_def ε lam ▸ hε).1
  have hμ : (μ_w : Measure ℝ) (Set.Iio 0) = 0 := (hasLimitingWeightLaw_def w μ_w ▸ hw).2.1
  exact ⟨fun p ↦ differentiableOn_khorunzhyFixedPoint hf hμ hlam p,
    fun z hz ↦ khorunzhyOp_khorunzhyFixedPoint hf hμ hlam hz,
    fun φ hfix hhol hbdd ↦ eq_khorunzhyFixedPoint_of_differentiableOn hf hμ hlam hfix hhol hbdd,
    fun {_z} hz {_δ} hδ ↦ tendsto_mean_resolventFunctionalG_uniform hf hε hw hM hz zero_le_one hδ,
    fun {_z} hz u hu ↦ tendsto_variance_resolventFunctionalG hf.isIERKernel hε
      (hasLimitingWeightLaw_def w μ_w ▸ hw).1 hM hu hz⟩

/-! ### Section 3: Proposition 4.8 (`\label{pap1-MooreOsgoodstep}`) and derivative identity -/

/-- Quantitative Taylor difference-quotient bound for `E[G_N(u, z)]` at `u = 0`:
`‖(E[G_N(u, z)] - 1) / u - i * E[S_{A_N}(z)]‖ ≤ u / z.im^2` for `u > 0`. -/
theorem norm_mean_resolventFunctionalG_sub_one_div_sub_trace_le {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)}
    {M : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℝ} {ε : ℕ → ℝ} {lam : ℝ}
    {f : ℝ → ℝ → ℝ} {w : ℕ → ℕ → ℝ} (hM : IsIERAdjacencyEnsemble P M ε f w)
    (N : ℕ) {z : ℂ} (hz : 0 < z.im) {u : ℝ} (hu : 0 < u) :
    ‖((∫ ω, resolventFunctionalG (sparseScaledAdj lam (M (N + 1) ω)) u z ∂(P (N + 1))) - 1) /
        (u : ℂ) -
      Complex.I * ∫ ω, resolventTransform
        ((sparseScaledAdj lam (M (N + 1) ω)).spectralMeasure
          (hM.isHermitian_sparseScaledAdj lam (N + 1) ω) : Measure ℝ) z ∂(P (N + 1))‖ ≤
      u / z.im ^ 2 := by
  have hP := prob_ier_res hM (N + 1)
  have huC : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
  have hint_G : Integrable (fun ω ↦
      resolventFunctionalG (sparseScaledAdj lam (M (N + 1) ω)) u z) (P (N + 1)) :=
    integrable_of_symmBernoulli (hM.symmBernoulli (N + 1)) fun B ↦
      resolventFunctionalG (sparseScaledAdj lam B.1) u z
  have hint_S : Integrable (fun ω ↦ resolventTransform
      ((sparseScaledAdj lam (M (N + 1) ω)).spectralMeasure
        (hM.isHermitian_sparseScaledAdj lam (N + 1) ω) : Measure ℝ) z) (P (N + 1)) :=
    (integrable_of_symmBernoulli (hM.symmBernoulli (N + 1)) fun B ↦
      ((N + 1 : ℕ) : ℂ)⁻¹ * (matResolvent (sparseScaledAdj lam B.1) z).trace).congr
      (Filter.Eventually.of_forall fun ω ↦ (resolventTransform_spectralMeasure_eq_normalized_trace
        _ (isSymm_sparseScaledAdj lam ((hM.symmBernoulli (N + 1)).isSymm ω)) hz).symm)
  have hnum_sub : (∫ ω, resolventFunctionalG (sparseScaledAdj lam (M (N + 1) ω)) u z
      ∂(P (N + 1))) - 1 =
      ∫ ω, (resolventFunctionalG (sparseScaledAdj lam (M (N + 1) ω)) u z - 1) ∂(P (N + 1)) := by
    rw [integral_sub hint_G (integrable_const 1), integral_const, Complex.real_smul,
      probReal_univ, Complex.ofReal_one, one_mul]
  have hdiff_eq : ((∫ ω, resolventFunctionalG (sparseScaledAdj lam (M (N + 1) ω)) u z
      ∂(P (N + 1))) - 1) / (u : ℂ) -
      Complex.I * ∫ ω, resolventTransform
        ((sparseScaledAdj lam (M (N + 1) ω)).spectralMeasure
          (hM.isHermitian_sparseScaledAdj lam (N + 1) ω) : Measure ℝ) z ∂(P (N + 1)) =
      (u : ℂ)⁻¹ * ∫ ω, (resolventFunctionalG (sparseScaledAdj lam (M (N + 1) ω)) u z - 1 -
        (u : ℂ) * (Complex.I * resolventTransform
          ((sparseScaledAdj lam (M (N + 1) ω)).spectralMeasure
            (hM.isHermitian_sparseScaledAdj lam (N + 1) ω) : Measure ℝ) z)) ∂(P (N + 1)) := by
    symm
    have hsub1 : ∫ ω, (resolventFunctionalG (sparseScaledAdj lam (M (N + 1) ω)) u z - 1 -
        (u : ℂ) * (Complex.I * resolventTransform
          ((sparseScaledAdj lam (M (N + 1) ω)).spectralMeasure
            (hM.isHermitian_sparseScaledAdj lam (N + 1) ω) : Measure ℝ) z)) ∂(P (N + 1)) =
        ∫ ω, (resolventFunctionalG (sparseScaledAdj lam (M (N + 1) ω)) u z - 1) ∂(P (N + 1)) -
        (u : ℂ) * (Complex.I * ∫ ω, resolventTransform
          ((sparseScaledAdj lam (M (N + 1) ω)).spectralMeasure
            (hM.isHermitian_sparseScaledAdj lam (N + 1) ω) : Measure ℝ) z ∂(P (N + 1))) := by
      have hsub := integral_sub (hint_G.sub (integrable_const 1))
        ((hint_S.const_mul Complex.I).const_mul (u : ℂ))
      simpa only [Pi.sub_apply, integral_const_mul] using hsub
    rw [hsub1, mul_sub, ← mul_assoc, inv_mul_cancel₀ huC, one_mul, ← div_eq_inv_mul, ← hnum_sub]
  have hn_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  have hn_ne : ((N + 1 : ℕ) : ℝ) ≠ 0 := hn_pos.ne'
  have hnC : (((N + 1 : ℕ) : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)
  have hpt (ω : Ω (N + 1)) : ‖resolventFunctionalG (sparseScaledAdj lam (M (N + 1) ω)) u z - 1 -
      (u : ℂ) * (Complex.I * resolventTransform
        ((sparseScaledAdj lam (M (N + 1) ω)).spectralMeasure
          (hM.isHermitian_sparseScaledAdj lam (N + 1) ω) : Measure ℝ) z)‖ ≤ u ^ 2 / z.im ^ 2 := by
    set A := sparseScaledAdj lam (M (N + 1) ω)
    have hA : A.IsSymm := isSymm_sparseScaledAdj lam ((hM.symmBernoulli (N + 1)).isSymm ω)
    have htr : resolventTransform
        (A.spectralMeasure (hM.isHermitian_sparseScaledAdj lam (N + 1) ω) : Measure ℝ) z =
        (((N + 1 : ℕ) : ℂ))⁻¹ * ∑ k : Fin (N + 1), matResolvent A z k k := by
      have heq := resolventTransform_spectralMeasure_eq_normalized_trace A hA hz
      simpa [Matrix.trace, Matrix.diag_apply] using heq
    rw [resolventFunctionalG_apply, htr]
    have h1N : (1 : ℂ) = (((N + 1 : ℕ) : ℂ))⁻¹ * ∑ _k : Fin (N + 1), (1 : ℂ) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
        inv_mul_cancel₀ hnC]
    have hcomb : (((N + 1 : ℕ) : ℂ))⁻¹ * ∑ k : Fin (N + 1),
          Complex.exp (Complex.I * (u : ℂ) * matResolvent A z k k) - 1 -
        (u : ℂ) * (Complex.I * ((((N + 1 : ℕ) : ℂ))⁻¹ * ∑ k : Fin (N + 1), matResolvent A z k k)) =
        (((N + 1 : ℕ) : ℂ))⁻¹ * ∑ k : Fin (N + 1),
          (Complex.exp (Complex.I * (u : ℂ) * matResolvent A z k k) - 1 -
            Complex.I * (u : ℂ) * matResolvent A z k k) := by
      conv_lhs => rw [h1N]
      rw [← mul_sub, ← Finset.sum_sub_distrib,
        show (u : ℂ) * (Complex.I * ((((N + 1 : ℕ) : ℂ))⁻¹ *
            ∑ k : Fin (N + 1), matResolvent A z k k)) =
          (((N + 1 : ℕ) : ℂ))⁻¹ * ∑ k : Fin (N + 1), Complex.I * (u : ℂ) * matResolvent A z k k by
          rw [← Finset.mul_sum]; ring,
        ← mul_sub, ← Finset.sum_sub_distrib]
    rw [hcomb, norm_mul, norm_inv, Complex.norm_natCast]
    have hterm (k : Fin (N + 1)) : ‖Complex.exp (Complex.I * (u : ℂ) * matResolvent A z k k) - 1 -
        Complex.I * (u : ℂ) * matResolvent A z k k‖ ≤ u ^ 2 / z.im ^ 2 := by
      have hre : (Complex.I * (u : ℂ) * matResolvent A z k k).re ≤ 0 := by
        rw [Complex.mul_re, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im]
        nlinarith [im_matResolvent_self_pos hA hz k]
      rw [sub_sub]
      refine (norm_exp_sub_one_sub_le_sq_of_re_nonpos hre).trans ?_
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg hu.le, mul_pow, div_eq_mul_inv, ← inv_pow]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (norm_matResolvent_apply_le hA hz k k) 2) (sq_nonneg u)
    exact (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ ↦
      hterm k).trans_eq (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]))) (inv_nonneg.mpr hn_pos.le)).trans_eq (by field_simp [hn_ne])
  rw [hdiff_eq, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hu.le]
  have hint_norm := norm_integral_le_of_norm_le
    (integrable_const (u ^ 2 / z.im ^ 2) (μ := P (N + 1))) (Filter.Eventually.of_forall hpt)
  rw [integral_const, smul_eq_mul, probReal_univ, one_mul] at hint_norm
  refine (mul_le_mul_of_nonneg_left hint_norm (by positivity)).trans_eq ?_
  field_simp [hu.ne', hz.ne']

/-- Exact derivative of `u ↦ E[G_N(u, z)]` at `u = 0` for every finite `N`: equals
`i * E[S_{A_N}(z)]`. -/
theorem hasDerivAt_mean_resolventFunctionalG_zero {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : ∀ N, Measure (Ω N)} {M : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℝ}
    {ε : ℕ → ℝ} {lam : ℝ} {f : ℝ → ℝ → ℝ} {w : ℕ → ℕ → ℝ}
    (hM : IsIERAdjacencyEnsemble P M ε f w) (N : ℕ) {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt (fun u : ℝ ↦
      ∫ ω, resolventFunctionalG (sparseScaledAdj lam (M (N + 1) ω)) u z ∂(P (N + 1)))
      (Complex.I * ∫ ω, resolventTransform
        ((sparseScaledAdj lam (M (N + 1) ω)).spectralMeasure
          (hM.isHermitian_sparseScaledAdj lam (N + 1) ω) : Measure ℝ) z ∂(P (N + 1))) 0 := by
  have hP := prob_ier_res hM (N + 1)
  let probVec : Fin (N + 1) → Fin (N + 1) → ℝ :=
    fun i j ↦ ierEdgeProb (ε (N + 1)) f (w (N + 1)) i.val j.val
  let P_can : Measure (canonicalBernoulliSpace (N + 1)) := canonicalBernoulliMeasure probVec
  have hint_eq (u : ℝ) :
      ∫ ω, resolventFunctionalG (sparseScaledAdj lam (M (N + 1) ω)) u z ∂(P (N + 1)) =
      ∑ σ : canonicalBernoulliSpace (N + 1), (P_can.real {σ} : ℂ) *
        resolventFunctionalG (sparseScaledAdj lam (canonicalBernoulliMatrix (N + 1) σ)) u z := by
    rw [integral_eq_canonicalBernoulli (E := ℂ) (hM.symmBernoulli (N + 1))
        (fun B ↦ resolventFunctionalG (sparseScaledAdj lam B.1) u z),
      integral_fintype Integrable.of_finite]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Complex.real_smul]
  have hS_eq :
      Complex.I * ∫ ω, resolventTransform
        ((sparseScaledAdj lam (M (N + 1) ω)).spectralMeasure
          (hM.isHermitian_sparseScaledAdj lam (N + 1) ω) : Measure ℝ) z ∂(P (N + 1)) =
      ∑ σ : canonicalBernoulliSpace (N + 1), (P_can.real {σ} : ℂ) * (Complex.I *
        resolventTransform
          ((sparseScaledAdj lam (canonicalBernoulliMatrix (N + 1) σ)).spectralMeasure
            (isHermitian_of_isSymm (isSymm_sparseScaledAdj lam
              ((isSymmetricBernoulliMatrix_canonical
                ((isSymmetricBernoulliMatrix_def (P (N + 1)) (M (N + 1)) probVec ▸
                  hM.symmBernoulli (N + 1)).2.1)).isSymm σ))) : Measure ℝ) z) := by
    have heq := integral_eq_canonicalBernoulli (E := ℂ) (hM.symmBernoulli (N + 1))
      (fun B ↦ ((N + 1 : ℕ) : ℂ)⁻¹ * (matResolvent (sparseScaledAdj lam B.1) z).trace)
    have hL : ∫ ω, resolventTransform ((sparseScaledAdj lam (M (N + 1) ω)).spectralMeasure
          (hM.isHermitian_sparseScaledAdj lam (N + 1) ω) : Measure ℝ) z ∂(P (N + 1)) =
        ∫ ω, ((N + 1 : ℕ) : ℂ)⁻¹ *
          (matResolvent (sparseScaledAdj lam (M (N + 1) ω)) z).trace ∂(P (N + 1)) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
      exact resolventTransform_spectralMeasure_eq_normalized_trace _
        (isSymm_sparseScaledAdj lam ((hM.symmBernoulli (N + 1)).isSymm ω)) hz
    rw [hL, heq, integral_fintype Integrable.of_finite, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have hσ_symm : (sparseScaledAdj lam (canonicalBernoulliMatrix (N + 1) σ)).IsSymm :=
      isSymm_sparseScaledAdj lam ((isSymmetricBernoulliMatrix_canonical
        ((isSymmetricBernoulliMatrix_def (P (N + 1)) (M (N + 1)) probVec ▸
          hM.symmBernoulli (N + 1)).2.1)).isSymm σ)
    rw [← resolventTransform_spectralMeasure_eq_normalized_trace _ hσ_symm hz, Complex.real_smul]
    ring
  rw [show (fun u : ℝ ↦ ∫ ω, resolventFunctionalG (sparseScaledAdj lam (M (N + 1) ω)) u z
      ∂(P (N + 1))) = fun u : ℝ ↦ ∑ σ : canonicalBernoulliSpace (N + 1), (P_can.real {σ} : ℂ) *
      resolventFunctionalG (sparseScaledAdj lam (canonicalBernoulliMatrix (N + 1) σ)) u z from
      funext hint_eq,
    hS_eq]
  refine HasDerivAt.fun_sum fun σ _ ↦ ?_
  have hσ_symm : (sparseScaledAdj lam (canonicalBernoulliMatrix (N + 1) σ)).IsSymm :=
    isSymm_sparseScaledAdj lam ((isSymmetricBernoulliMatrix_canonical
      ((isSymmetricBernoulliMatrix_def (P (N + 1)) (M (N + 1)) probVec ▸
        hM.symmBernoulli (N + 1)).2.1)).isSymm σ)
  exact (hasDerivAt_resolventFunctionalG_zero _ hσ_symm hz).const_mul (P_can.real {σ} : ℂ)

/-- Convergence of expected Stieltjes transforms `E[S_{A_N}(z)] → S_{μ_λ}(z)` for every `z ∈ ℂ⁺`
from Theorem 2.6(a) and uniform boundedness `‖S_{A_N}(z)‖ ≤ z.im⁻¹`. -/
theorem tendsto_mean_resolventTransform_sparseScaledAdj {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)}
    {M : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℝ} {ε : ℕ → ℝ} {lam : ℝ}
    (hε : IsSparseScaling ε lam) {f : ℝ → ℝ → ℝ} (hf : IsIERKernel f)
    {w : ℕ → ℕ → ℝ} {μ_w : ProbabilityMeasure ℝ} (hw : HasLimitingWeightLaw w μ_w)
    (hM : IsIERAdjacencyEnsemble P M ε f w) {z : ℂ} (hz : 0 < z.im) :
    Tendsto (fun N : ℕ ↦ ∫ ω, resolventTransform
      ((sparseScaledAdj lam (M (N + 1) ω)).spectralMeasure
        (hM.isHermitian_sparseScaledAdj lam (N + 1) ω) : Measure ℝ) z ∂(P (N + 1)))
      atTop (𝓝 (resolventTransform (sparseLSD f μ_w lam : Measure ℝ) z)) := by
  have (n : ℕ) : IsProbabilityMeasure (P (n + 1)) := prob_ier_res hM (n + 1)
  have hweak := tendstoSpectralDistributionInProb_sparseScaledAdj hε hf hw hM
  have hinprob : ∀ {δ : ℝ}, 0 < δ → Tendsto (fun N : ℕ ↦ (P (N + 1)).real {ω : Ω (N + 1) |
      δ ≤ ‖resolventTransform ((sparseScaledAdj lam (M (N + 1) ω)).spectralMeasure
          (hM.isHermitian_sparseScaledAdj lam (N + 1) ω) : Measure ℝ) z -
        resolventTransform (sparseLSD f μ_w lam : Measure ℝ) z‖}) atTop (𝓝 0) :=
    fun {δ} hδ ↦ (tendstoSpectralDistributionInProb_iff_resolventTransform_inProb
      (fun N ω ↦ hM.isHermitian_sparseScaledAdj lam (N + 1) ω)).mp hweak z hz hδ
  rw [Metric.tendsto_nhds]; intro δ hδ
  have hev := (hinprob (half_pos hδ)).eventually (gt_mem_nhds
    (show (0 : ℝ) < δ * z.im / 4 by positivity))
  refine hev.mono fun N hN ↦ ?_
  have hP := prob_ier_res hM (N + 1)
  have hint_S : Integrable (fun ω ↦ resolventTransform
      ((sparseScaledAdj lam (M (N + 1) ω)).spectralMeasure
        (hM.isHermitian_sparseScaledAdj lam (N + 1) ω) : Measure ℝ) z) (P (N + 1)) :=
    (integrable_of_symmBernoulli (hM.symmBernoulli (N + 1)) fun B ↦
      ((N + 1 : ℕ) : ℂ)⁻¹ * (matResolvent (sparseScaledAdj lam B.1) z).trace).congr
      (Filter.Eventually.of_forall fun ω ↦ (resolventTransform_spectralMeasure_eq_normalized_trace
        _ (isSymm_sparseScaledAdj lam ((hM.symmBernoulli (N + 1)).isSymm ω)) hz).symm)
  let D : Ω (N + 1) → ℂ := fun ω ↦ resolventTransform
    ((sparseScaledAdj lam (M (N + 1) ω)).spectralMeasure
      (hM.isHermitian_sparseScaledAdj lam (N + 1) ω) : Measure ℝ) z -
    resolventTransform (sparseLSD f μ_w lam : Measure ℝ) z
  let E : Set (Ω (N + 1)) := {ω : Ω (N + 1) | δ / 2 ≤ ‖D ω‖}
  have hD_bnd (ω : Ω (N + 1)) : ‖D ω‖ ≤ 2 * z.im⁻¹ := by
    have h1 : ‖resolventTransform ((sparseScaledAdj lam (M (N + 1) ω)).spectralMeasure
        (hM.isHermitian_sparseScaledAdj lam (N + 1) ω) : Measure ℝ) z‖ ≤ z.im⁻¹ := by
      simpa [abs_of_pos hz] using MeasureTheory.norm_resolventTransform_le
        (μ := ((sparseScaledAdj lam (M (N + 1) ω)).spectralMeasure
          (hM.isHermitian_sparseScaledAdj lam (N + 1) ω) : Measure ℝ)) hz.ne'
    have h2 : ‖resolventTransform (sparseLSD f μ_w lam : Measure ℝ) z‖ ≤ z.im⁻¹ := by
      simpa [abs_of_pos hz] using MeasureTheory.norm_resolventTransform_le
        (μ := (sparseLSD f μ_w lam : Measure ℝ)) hz.ne'
    exact (norm_sub_le _ _).trans (by linarith)
  have hD_int : Integrable D (P (N + 1)) := hint_S.sub (integrable_const _)
  let Dm := hD_int.aestronglyMeasurable.mk D
  have hDm_ae : D =ᵐ[P (N + 1)] Dm := hD_int.aestronglyMeasurable.ae_eq_mk
  let E' : Set (Ω (N + 1)) := {ω : Ω (N + 1) | δ / 2 ≤ ‖Dm ω‖}
  have hE'_meas : MeasurableSet E' := measurableSet_le measurable_const
    hD_int.aestronglyMeasurable.stronglyMeasurable_mk.measurable.norm
  have hE_eq : (P (N + 1)).real E' = (P (N + 1)).real E := by
    have hae : (E' : Set (Ω (N + 1))) =ᵐ[P (N + 1)] E :=
      (hDm_ae.mono fun ω hω ↦ by simp [E, E', hω]).set_eq
    exact congrArg ENNReal.toReal (measure_congr hae)
  have hD_pt : ∀ᵐ ω ∂(P (N + 1)), ‖D ω‖ ≤ δ / 2 + E'.indicator (fun _ ↦ 2 * z.im⁻¹) ω := by
    filter_upwards [hDm_ae] with ω hω
    by_cases hmem : ω ∈ E'
    · rw [Set.indicator_of_mem hmem]
      exact (hD_bnd ω).trans (by linarith)
    · rw [Set.indicator_of_notMem hmem]
      have hlt : ‖Dm ω‖ < δ / 2 := not_le.mp fun hle ↦ hmem hle
      rw [hω, add_zero]; exact hlt.le
  have hind_int : Integrable (fun ω ↦ δ / 2 + E'.indicator (fun _ ↦ 2 * z.im⁻¹) ω) (P (N + 1)) :=
    (integrable_const _).add ((integrable_const _).indicator hE'_meas)
  rw [dist_eq_norm, show (∫ ω, resolventTransform
        ((sparseScaledAdj lam (M (N + 1) ω)).spectralMeasure
          (hM.isHermitian_sparseScaledAdj lam (N + 1) ω) : Measure ℝ) z ∂(P (N + 1))) -
      resolventTransform (sparseLSD f μ_w lam : Measure ℝ) z = ∫ ω, D ω ∂(P (N + 1)) by
      dsimp [D]; rw [integral_sub hint_S (integrable_const _), integral_const, probReal_univ,
        one_smul]]
  have hnorm_le : ‖∫ ω, D ω ∂(P (N + 1))‖ ≤
      ∫ ω, (δ / 2 + E'.indicator (fun _ ↦ 2 * z.im⁻¹) ω) ∂(P (N + 1)) :=
    (norm_integral_le_integral_norm D).trans (integral_mono_ae hD_int.norm hind_int hD_pt)
  rw [integral_add (integrable_const _) ((integrable_const _).indicator hE'_meas),
    integral_const, smul_eq_mul, probReal_univ, one_mul,
    integral_indicator hE'_meas, setIntegral_const, smul_eq_mul, hE_eq] at hnorm_le
  have htail : (P (N + 1)).real E * (2 * z.im⁻¹) < δ / 2 := by
    have h1 := mul_lt_mul_of_pos_right hN (show (0 : ℝ) < 2 * z.im⁻¹ by positivity)
    exact h1.trans_eq (by field_simp [hz.ne']; ring)
  linarith

/-- **Proposition 4.8 (`\label{pap1-MooreOsgoodstep}`, finite-`N` derivative limit)**:
`lim_{N→∞} ∂_u E[G_N(u, z)]|_{u=0} = i * S_{μ_λ}(z)`. -/
theorem tendsto_hasDerivAt_mean_resolventFunctionalG_zero {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)}
    {M : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℝ} {ε : ℕ → ℝ} {lam : ℝ}
    (hε : IsSparseScaling ε lam) {f : ℝ → ℝ → ℝ} (hf : IsIERKernel f)
    {w : ℕ → ℕ → ℝ} {μ_w : ProbabilityMeasure ℝ} (hw : HasLimitingWeightLaw w μ_w)
    (hM : IsIERAdjacencyEnsemble P M ε f w) {z : ℂ} (hz : 0 < z.im) :
    Tendsto (fun N : ℕ ↦ Complex.I * ∫ ω, resolventTransform
      ((sparseScaledAdj lam (M (N + 1) ω)).spectralMeasure
        (hM.isHermitian_sparseScaledAdj lam (N + 1) ω) : Measure ℝ) z ∂(P (N + 1)))
      atTop (𝓝 (Complex.I * resolventTransform (sparseLSD f μ_w lam : Measure ℝ) z)) :=
  (tendsto_mean_resolventTransform_sparseScaledAdj hε hf hw hM hz).const_mul Complex.I

/-- **Proposition 4.8 (`\label{pap1-MooreOsgoodstep}`, limiting right derivative)**:
for any `IsLipschitzIERKernel f`, `μ_w` supported on `[0, ∞)`, `lam > 0`, and `z ∈ ℂ⁺`, the
limiting function `u ↦ constKhorunzhyOp f μ_w lam z (khorunzhyFixedPoint f μ_w lam z) (0, u)`
has right derivative at `u = 0` equal to `i * S_{μ_λ}(z)`, matching the `N → ∞` limit of
`∂_u E[G_N(u, z)]|_{u=0}`. -/
theorem hasDerivWithinAt_constKhorunzhyOp_khorunzhyFixedPoint_zero {f : ℝ → ℝ → ℝ}
    {μ_w : ProbabilityMeasure ℝ} {lam : ℝ} (hf : IsLipschitzIERKernel f)
    (hμ : (μ_w : Measure ℝ) (Set.Iio 0) = 0) (hlam : 0 < lam) {z : ℂ} (hz : 0 < z.im) :
    HasDerivWithinAt (fun u : ℝ ↦
      constKhorunzhyOp f μ_w lam z (khorunzhyFixedPoint f μ_w lam z) (0, Real.toNNReal u))
      (Complex.I * resolventTransform (sparseLSD f μ_w lam : Measure ℝ) z) (Set.Ici 0) 0 := by
  let w := quantileWeightArray μ_w
  have hw : HasLimitingWeightLaw w μ_w := hasLimitingWeightLaw_quantileWeightArray hμ
  let ε : ℕ → ℝ := fun N ↦ if N = 0 then 0 else min (lam / (N : ℝ)) 1
  have hε : IsSparseScaling ε lam := by
    rw [isSparseScaling_def]
    refine ⟨hlam, fun N ↦ ?_, ?_⟩
    · cases N with
      | zero => simp [ε]
      | succ n =>
        simp only [ε, Nat.succ_ne_zero, ↓reduceIte]
        exact le_min (by positivity) zero_le_one
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (Nat.ceil lam + 1)] with N hN
    have hN0 : N ≠ 0 := by omega
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    have hdiv_le : lam / (N : ℝ) ≤ 1 := (div_le_one hN_pos).mpr
      ((Nat.le_ceil lam).trans (by exact_mod_cast (by omega : Nat.ceil lam ≤ N)))
    simp only [ε, hN0, ↓reduceIte, min_eq_left hdiv_le]; field_simp [hN_pos.ne']
  let P : ∀ N, Measure (canonicalBernoulliSpace N) :=
    fun N ↦ canonicalBernoulliMeasure fun i j : Fin N ↦ ierEdgeProb (ε N) f (w N) i.val j.val
  have hM : IsIERAdjacencyEnsemble P canonicalBernoulliMatrix ε f w :=
    isIERAdjacencyEnsemble_canonical hf.isIERKernel fun N i ↦ quantileWeightArray_nonneg μ_w N i.val
  obtain ⟨C_f, hCf, hf_bdd⟩ := hf.isIERKernel.exists_pos_bound
  have h0 : constKhorunzhyOp f μ_w lam z (khorunzhyFixedPoint f μ_w lam z) (0, 0) = 1 := by
    rw [constKhorunzhyOp_apply hlam hz hμ hf.isIERKernel.continuousOn hCf.le
      (fun _ _ hx hy ↦ ⟨hf.isIERKernel.nonneg hx hy, hf_bdd hx hy⟩)]
    simp [besselTransform_def]
  have hlim_le {u : ℝ} (hu : 0 < u) :
      ‖(constKhorunzhyOp f μ_w lam z (khorunzhyFixedPoint f μ_w lam z) (0, Real.toNNReal u) - 1) /
          (u : ℂ) -
        Complex.I * resolventTransform (sparseLSD f μ_w lam : Measure ℝ) z‖ ≤ u / z.im ^ 2 := by
    have hnum : Tendsto (fun N : ℕ ↦
        ((∫ ω, resolventFunctionalG (sparseScaledAdj lam (canonicalBernoulliMatrix (N + 1) ω))
            u z ∂(P (N + 1))) - 1) / (u : ℂ) -
          Complex.I * ∫ ω, resolventTransform
            ((sparseScaledAdj lam (canonicalBernoulliMatrix (N + 1) ω)).spectralMeasure
              (hM.isHermitian_sparseScaledAdj lam (N + 1) ω) : Measure ℝ) z ∂(P (N + 1)))
        atTop (𝓝 ((constKhorunzhyOp f μ_w lam z (khorunzhyFixedPoint f μ_w lam z)
            (0, Real.toNNReal u) - 1) / (u : ℂ) -
          Complex.I * resolventTransform (sparseLSD f μ_w lam : Measure ℝ) z)) := by
      have hG := tendsto_mean_resolventFunctionalG_apply hf hε hw hM hz (Real.toNNReal u)
      rw [Real.coe_toNNReal u hu.le] at hG
      exact ((hG.sub_const 1).div_const (u : ℂ)).sub
        (tendsto_hasDerivAt_mean_resolventFunctionalG_zero hε hf.isIERKernel hw hM hz)
    exact le_of_tendsto hnum.norm (Eventually.of_forall fun N ↦
      norm_mean_resolventFunctionalG_sub_one_div_sub_trace_le hM N hz hu)
  rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhds]; intro δ hδ
  have hmem : Set.Ioo (0 : ℝ) (δ * z.im ^ 2) ∈ 𝓝[Set.Ici 0 \ {0}] (0 : ℝ) := by
    rw [show Set.Ici (0 : ℝ) \ {0} = Set.Ioi (0 : ℝ) by ext t; simp [lt_iff_le_and_ne, ne_comm]]
    exact Ioo_mem_nhdsGT (by positivity)
  filter_upwards [hmem] with u hu
  have hupos : 0 < u := hu.1
  rw [dist_eq_norm, slope_def_module, sub_zero, Real.toNNReal_zero, h0, Complex.real_smul,
    Complex.ofReal_inv, inv_mul_eq_div]
  exact (hlim_le hupos).trans_lt ((div_lt_iff₀ (sq_pos_of_pos hz)).mpr hu.2)

/-- Counterexample showing the literal statement `∂_u G_N(0, z) = tr(R_{A_N}(z))` in
`main.tex:615, 2133` omits the imaginary unit `i`: for `N = 1`, `A = 0`, and `z = i`,
`S_A(i) = i` whereas `∂_u G_1(0, i) = -1 ≠ i`. -/
theorem resolventFunctionalG_deriv_missing_I_counterexample :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 0
    have hA : A.IsSymm := Matrix.isSymm_zero
    let S := resolventTransform (A.spectralMeasure (isHermitian_of_isSymm hA) : Measure ℝ)
      Complex.I
    HasDerivAt (fun u : ℝ ↦ resolventFunctionalG A u Complex.I) (-1 : ℂ) 0 ∧
      S = Complex.I ∧ (-1 : ℂ) ≠ S := by
  intro A hA S
  have heq := resolventTransform_spectralMeasure_eq_normalized_trace A hA
    (by simp : (0 : ℝ) < Complex.I.im)
  have hm : matResolvent A Complex.I = Matrix.diagonal fun _ : Fin 1 ↦ Complex.I := by
    rw [matResolvent_def]
    exact Matrix.inv_eq_right_inv (by ext i j; fin_cases i; fin_cases j; simp [A])
  have htr : S = Complex.I := by
    simp only [S, heq, hm, Matrix.trace_diagonal, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      Nat.cast_one, inv_one, one_mul]
  have hd := hasDerivAt_resolventFunctionalG_zero A hA (by simp : (0 : ℝ) < Complex.I.im)
  change HasDerivAt (fun u : ℝ ↦ resolventFunctionalG A u Complex.I) (Complex.I * S) 0 at hd
  rw [htr, Complex.I_mul_I] at hd
  exact ⟨hd, htr, by rw [htr]; intro h; simpa using congrArg Complex.im h⟩

end Papers.arxiv_2312_02805

end
