module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shutian Liu, Quanyan Zhu, "On the Impact of
   Gaslighting on Partially Observed Stochastic Control", arXiv:2304.01134,
   https://arxiv.org/abs/2304.01134. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_01134.StackelbergEquilibrium

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Benchmark Equilibrium Witnesses for Gaslighting Stackelberg Games

This module constructs genuine, non-degenerate one-dimensional Cauchy benchmark stochastic control
systems (`eqBenchmarkSys` on the compact interval `closedBall 0 1` and `eqBenchmarkDiscSys` on the
3-point compact action set `{-1, 0, 1}`) with non-constant drift, observation map, running cost,
terminal costs, and stealthiness penalty, demonstrating joint satisfiability of
`IsFeedbackEpsStackelberg` and `IsFeedbackPolicyEpsStackelberg`.

## Main declarations

* `Papers.arxiv_2304_01134.eqBenchmarkSys`,
  `Papers.arxiv_2304_01134.eqBenchmarkProblem`:
  non-degenerate 1D Cauchy control system and gaslighter problem over `Metric.closedBall 0 1`.
* `Papers.arxiv_2304_01134.eqBenchmark_feedbackEpsStackelberg_exists`:
  existence of an `IsFeedbackEpsStackelberg` equilibrium on `eqBenchmarkSys`.
* `Papers.arxiv_2304_01134.eqBenchmarkDiscSys`,
  `Papers.arxiv_2304_01134.eqBenchmarkDisc_policyEpsStackelberg_exists`:
  existence of an admissible `L¹`-measurable `InfoStatePolicy` inhabiting
  `IsFeedbackPolicyEpsStackelberg`.

## Source correspondence

* Section IV-B in `gaslighting.tex` (arXiv:2304.01134v1):
  intended-domain witnesses for `\eqref{eq:DP eq DM}`, `\eqref{eq:DP eq gaslighter}`,
  `\eqref{eq:reaction set}`, and Theorem `\ref{thm:stackelberg}`.

## Formalization Notes

None for this module.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal BigOperators Topology

namespace Papers.arxiv_2304_01134

noncomputable section

/-- Embeds a scalar `r : ℝ` into `EuclideanSpace ℝ (Fin 1)` for benchmark witnesses. -/
def eqVec (r : ℝ) : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ r)

@[simp]
lemma eqVec_apply (r : ℝ) (i : Fin 1) : eqVec r i = r := rfl

private def eqEuclid1Equiv : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)

private lemma eqVolumePreserving : MeasurePreserving eqEuclid1Equiv volume volume :=
  (volume_preserving_funUnique (Fin 1) ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1))

/-- Standard Cauchy density `y ↦ (π * (1 + y^2))⁻¹`, strictly positive everywhere on `ℝ`. -/
def eqCauchyDensity : ℝ → ℝ := fun y ↦ (Real.pi * (1 + y ^ 2))⁻¹

lemma eqCauchyDensity_pos (y : ℝ) : 0 < eqCauchyDensity y := by
  dsimp [eqCauchyDensity]; positivity

lemma eqCauchyDensity_nonneg (y : ℝ) : 0 ≤ eqCauchyDensity y :=
  (eqCauchyDensity_pos y).le

lemma eqCauchyDensity_le (y : ℝ) : eqCauchyDensity y ≤ Real.pi⁻¹ := by
  dsimp [eqCauchyDensity]; rw [mul_inv_rev, mul_comm]
  have h1 : (1 + y ^ 2)⁻¹ ≤ (1 : ℝ) := inv_le_one_of_one_le₀ (by linarith [sq_nonneg y])
  simpa using mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr Real.pi_pos.le)

lemma eqCauchyDensity_measurable : Measurable eqCauchyDensity :=
  (Continuous.inv₀ (continuous_const.mul (continuous_const.add (continuous_pow 2)))
    fun y ↦ mul_ne_zero Real.pi_ne_zero (ne_of_gt (by positivity : 0 < 1 + y ^ 2))).measurable

lemma isProbDensity_eqCauchyDensity : IsProbDensity eqCauchyDensity := by
  have heq : eqCauchyDensity = fun y ↦ Real.pi⁻¹ * (1 + y ^ 2)⁻¹ := by
    ext y; simp [eqCauchyDensity, mul_inv_rev, mul_comm]
  refine ⟨eqCauchyDensity_nonneg, eqCauchyDensity_measurable,
    heq ▸ integrable_inv_one_add_sq.const_mul Real.pi⁻¹, ?_⟩
  rw [heq, integral_const_mul, integral_univ_inv_one_add_sq, inv_mul_cancel₀ Real.pi_ne_zero]

lemma isProbDensity_eqCauchyVec :
    IsProbDensity (fun x : EuclideanSpace ℝ (Fin 1) ↦ eqCauchyDensity (x 0)) := by
  refine ⟨fun x ↦ eqCauchyDensity_nonneg (x 0),
    eqCauchyDensity_measurable.comp (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable,
    ?_, ?_⟩
  · have heq : (fun x : EuclideanSpace ℝ (Fin 1) ↦ eqCauchyDensity (x 0)) =
        eqCauchyDensity ∘ eqEuclid1Equiv := rfl
    rw [heq, eqVolumePreserving.integrable_comp_emb eqEuclid1Equiv.measurableEmbedding]
    exact isProbDensity_eqCauchyDensity.integrable
  · have heq : (fun x : EuclideanSpace ℝ (Fin 1) ↦ eqCauchyDensity (x 0)) =
        eqCauchyDensity ∘ eqEuclid1Equiv := rfl
    rw [heq]; exact (eqVolumePreserving.integral_comp eqEuclid1Equiv.measurableEmbedding
      eqCauchyDensity).trans isProbDensity_eqCauchyDensity.integral_eq_one

/-- Non-degenerate 1D Cauchy benchmark control system (`K = 1`) with non-constant drift,
observation map, running cost, terminal cost, and compact interval control set `closedBall 0 1`. -/
def eqBenchmarkSys : ControlSystem 1 1 1 where
  b := fun x u ↦ (1 / 2 : ℝ) • x + u
  h := fun x ↦ x 0
  L := fun x u ↦ (min ‖x‖ 1) ^ 2 + (min ‖u‖ 1) ^ 2
  Φ := fun z ↦ (min ‖z‖ 1) ^ 2
  μ := 1
  ρ := fun x ↦ eqCauchyDensity (x 0)
  ψ := fun w ↦ eqCauchyDensity (w 0)
  φ := eqCauchyDensity
  U := fun _ ↦ Metric.closedBall 0 1

/-- Non-degenerate gaslighter problem `(Γ, H)` on `eqBenchmarkSys` with non-constant terminal cost
`Γ z = -(min ‖z‖ 1)^2` and stealth design penalty `H(φ') = ∫ φ * |φ/φ' - 1|`. -/
def eqBenchmarkProblem : GaslighterProblem 1 where
  Γ := fun z ↦ -((min ‖z‖ 1) ^ 2)
  H := fun φ' ↦ ∫ y, eqCauchyDensity y * obsInvDeviation φ' eqCauchyDensity y

lemma isControlSystem_eqBenchmarkSys : IsControlSystem eqBenchmarkSys := by
  refine ⟨zero_lt_one, isProbDensity_eqCauchyVec, isProbDensity_eqCauchyVec,
    isProbDensity_eqCauchyDensity, fun _ ↦ isCompact_closedBall 0 1, ?_, ?_, ?_, ?_⟩
  · have hc : Continuous (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
        (1 / 2 : ℝ) • p.1 + p.2) :=
      ((continuous_const : Continuous fun _ : EuclideanSpace ℝ (Fin 1) ×
        EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ)).smul continuous_fst).add continuous_snd
    exact hc.measurable
  · exact (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable
  · have hc : Continuous (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
        (min ‖p.1‖ 1) ^ 2 + (min ‖p.2‖ 1) ^ 2) :=
      (((continuous_norm.comp continuous_fst).min continuous_const).pow 2).add
        (((continuous_norm.comp continuous_snd).min continuous_const).pow 2)
    exact hc.measurable
  · exact (((continuous_norm.min continuous_const).pow 2)).measurable

lemma isGaslighterProblem_eqBenchmarkProblem :
    IsGaslighterProblem eqBenchmarkSys eqBenchmarkProblem := by
  refine ⟨(((continuous_norm.min continuous_const).pow 2).neg).measurable,
    fun φ' _ ↦ integral_nonneg fun y ↦ mul_nonneg (eqCauchyDensity_nonneg y) (abs_nonneg _), ?_⟩
  rw [eqBenchmarkProblem]; simp only [eqBenchmarkSys]
  rw [show (fun y ↦ eqCauchyDensity y * obsInvDeviation eqCauchyDensity eqCauchyDensity y) =
      fun _ ↦ (0 : ℝ) from funext fun y ↦ by simp [obsInvDeviation_def], integral_zero]

private lemma eqBenchmark_maj_self :
    ∀ _ : Fin 1, ∃ g : ℝ → ℝ, ∃ C : ℝ,
      (∀ y, 0 ≤ g y) ∧ Integrable g volume ∧ 0 ≤ C ∧
        ∀ y, eqBenchmarkSys.φ y * (eqCauchyDensity y)⁻¹ ≤ g y + C := fun _ ↦
  ⟨fun _ ↦ 0, 1, fun _ ↦ le_rfl, integrable_zero _ _ _, zero_le_one, fun y ↦ by
    dsimp [eqBenchmarkSys]
    rw [mul_inv_cancel₀ (eqCauchyDensity_pos y).ne', zero_add]⟩

/-- Benchmark inhabitation of `IsFeedbackEpsStackelberg` on the infinite compact action set
`Metric.closedBall 0 1` with non-constant dynamics, observation, costs, and `ε ≡ 1`. -/
theorem eqBenchmark_feedbackEpsStackelberg_exists :
    ∃ uoBar : Fin 1 → EuclideanSpace ℝ (Fin 1),
      IsFeedbackEpsStackelberg eqBenchmarkSys eqBenchmarkProblem.Γ eqBenchmarkProblem.H
        (fun _ ↦ 1) (fun _ ↦ eqCauchyDensity) uoBar (fun _ ↦ eqBenchmarkSys.ρ) := by
  have hsys := isControlSystem_eqBenchmarkSys
  have hb : ∀ ξ, Continuous (eqBenchmarkSys.b ξ) := fun _ ↦ continuous_const.add continuous_id
  have hL : ∀ ξ, Continuous (eqBenchmarkSys.L ξ) := fun _ ↦
    continuous_const.add ((continuous_norm.min continuous_const).pow 2)
  have hl : ∀ x v, Real.exp (eqBenchmarkSys.μ * eqBenchmarkSys.L x v) ≤ Real.exp 2 := fun x v ↦ by
    dsimp [eqBenchmarkSys]; rw [one_mul]; refine Real.exp_le_exp.mpr ?_
    have h1 : (min ‖x‖ 1) ^ 2 ≤ 1 := by
      have : 0 ≤ min ‖x‖ 1 := le_min (norm_nonneg _) zero_le_one
      nlinarith [min_le_right ‖x‖ 1]
    have h2 : (min ‖v‖ 1) ^ 2 ≤ 1 := by
      have : 0 ≤ min ‖v‖ 1 := le_min (norm_nonneg _) zero_le_one
      nlinarith [min_le_right ‖v‖ 1]
    linarith
  have heΦ : ∀ z, Real.exp (eqBenchmarkSys.μ * eqBenchmarkSys.Φ z) ≤ Real.exp 1 := fun z ↦ by
    dsimp [eqBenchmarkSys]; rw [one_mul]; refine Real.exp_le_exp.mpr ?_
    have : 0 ≤ min ‖z‖ 1 := le_min (norm_nonneg _) zero_le_one
    nlinarith [min_le_right ‖z‖ 1]
  have hφHat : ∀ v, eqBenchmarkSys.φ v ≤ Real.pi⁻¹ := fun v ↦ by
    dsimp [eqBenchmarkSys]; exact eqCauchyDensity_le v
  have hne := responseSet_nonempty eqBenchmarkSys (fun _ ↦ eqCauchyDensity) (fun _ ↦ 0) hsys
    (fun _ ↦ eqCauchyDensity_nonneg) (fun _ ↦ eqCauchyDensity_measurable)
    hφHat hl heΦ eqBenchmark_maj_self hb hL 0
    ⟨0, Metric.mem_closedBall_self zero_le_one⟩ hsys.2.1.measurable hsys.2.1.integrable
  rcases hne with ⟨uStar, huStar_mem, huStar_min⟩
  let uoBar : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ uStar
  have hut : uoBar 0 ∈ responseSet eqBenchmarkSys (fun _ ↦ eqCauchyDensity) uoBar 0
      eqBenchmarkSys.ρ := by
    refine ⟨huStar_mem, fun u hu ↦ ?_⟩
    have hupd0 : Function.update (fun _ : Fin 1 ↦ (0 : EuclideanSpace ℝ (Fin 1))) 0 uStar =
        uoBar := by
      ext i; fin_cases i; simp [uoBar]
    have hupd : ∀ v, Function.update uoBar 0 v = Function.update (fun _ : Fin 1 ↦ 0) 0 v :=
      fun v ↦ by ext i; fin_cases i; simp
    simpa [hupd0, hupd] using huStar_min u hu
  refine ⟨uoBar, fun _ ↦ zero_lt_one, fun _ ↦ isProbDensity_eqCauchyDensity,
    fun k ↦ by fin_cases k; exact huStar_mem, fun k ↦ by fin_cases k; exact hut,
    fun k φo_k utilde_k x hφo_k _ ↦ ?_⟩
  have hk0 : k = 0 := Subsingleton.elim k 0
  subst hk0
  change leaderContinuationW eqBenchmarkSys eqBenchmarkProblem.Γ eqBenchmarkProblem.H
      (fun _ ↦ eqCauchyDensity) uoBar 0 x ≤
    leaderContinuationW eqBenchmarkSys eqBenchmarkProblem.Γ eqBenchmarkProblem.H
      (Function.update (fun _ ↦ eqCauchyDensity) 0 φo_k)
      (Function.update uoBar 0 utilde_k) 0 x + 1
  have hle1 : leaderContinuationW eqBenchmarkSys eqBenchmarkProblem.Γ eqBenchmarkProblem.H
      (fun _ ↦ eqCauchyDensity) uoBar 0 x ≤ 1 := by
    rw [leaderContinuationW_step (hk := zero_lt_one)]
    have hH0 : eqBenchmarkProblem.H eqCauchyDensity = 0 :=
      isGaslighterProblem_eqBenchmarkProblem.2.2
    rw [hH0, zero_add]
    have h_int_le : ∀ w, leaderContinuationW eqBenchmarkSys eqBenchmarkProblem.Γ
        eqBenchmarkProblem.H (fun _ ↦ eqCauchyDensity) uoBar 1
          (eqBenchmarkSys.b x (uoBar 0) + w) ≤ 1 := fun w ↦ by
      rw [leaderContinuationW_K]; dsimp [eqBenchmarkSys, eqBenchmarkProblem]
      rw [one_mul, Real.exp_le_one_iff]; exact neg_nonpos.mpr (sq_nonneg _)
    have h_int_eq : ∀ w, leaderContinuationW eqBenchmarkSys eqBenchmarkProblem.Γ
        eqBenchmarkProblem.H (fun _ ↦ eqCauchyDensity) uoBar 1
          (eqBenchmarkSys.b x (uoBar 0) + w) =
        Real.exp (-((min ‖eqBenchmarkSys.b x (uoBar 0) + w‖ 1) ^ 2)) := fun w ↦ by
      rw [leaderContinuationW_K]; simp [eqBenchmarkSys, eqBenchmarkProblem]
    have hm_w : Measurable (fun w ↦ eqBenchmarkSys.ψ w *
        leaderContinuationW eqBenchmarkSys eqBenchmarkProblem.Γ eqBenchmarkProblem.H
          (fun _ ↦ eqCauchyDensity) uoBar 1 (eqBenchmarkSys.b x (uoBar 0) + w)) := by
      simp_rw [h_int_eq]
      exact hsys.2.2.1.measurable.mul (Real.continuous_exp.comp
        ((((continuous_norm.comp (continuous_const.add continuous_id)).min
          continuous_const).pow 2).neg)).measurable
    have hi_w : Integrable (fun w ↦ eqBenchmarkSys.ψ w *
        leaderContinuationW eqBenchmarkSys eqBenchmarkProblem.Γ eqBenchmarkProblem.H
          (fun _ ↦ eqCauchyDensity) uoBar 1 (eqBenchmarkSys.b x (uoBar 0) + w)) volume :=
      (hsys.2.2.1.integrable.const_mul 1).mono hm_w.aestronglyMeasurable (ae_of_all _ fun w ↦ by
        have hw_pos : 0 ≤ leaderContinuationW eqBenchmarkSys eqBenchmarkProblem.Γ
            eqBenchmarkProblem.H (fun _ ↦ eqCauchyDensity) uoBar 1
              (eqBenchmarkSys.b x (uoBar 0) + w) := by
          rw [leaderContinuationW_K]; exact (Real.exp_pos _).le
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hsys.2.2.1.nonneg w),
          abs_of_nonneg hw_pos, Real.norm_of_nonneg (mul_nonneg zero_le_one (hsys.2.2.1.nonneg w)),
          one_mul, mul_comm]
        exact (mul_le_mul_of_nonneg_right (h_int_le w) (hsys.2.2.1.nonneg w)).trans_eq
          (one_mul (eqBenchmarkSys.ψ w)))
    calc
      ∫ w, eqBenchmarkSys.ψ w * leaderContinuationW eqBenchmarkSys eqBenchmarkProblem.Γ
          eqBenchmarkProblem.H (fun _ ↦ eqCauchyDensity) uoBar (0 + 1)
            (eqBenchmarkSys.b x (uoBar 0) + w)
        ≤ ∫ w, eqBenchmarkSys.ψ w * 1 :=
          integral_mono hi_w (hsys.2.2.1.integrable.mul_const 1) fun w ↦
            mul_le_mul_of_nonneg_left (h_int_le w) (hsys.2.2.1.nonneg w)
      _ = 1 := by simp [hsys.2.2.1.integral_eq_one]
  have hge0 : 0 ≤ leaderContinuationW eqBenchmarkSys eqBenchmarkProblem.Γ eqBenchmarkProblem.H
      (Function.update (fun _ ↦ eqCauchyDensity) 0 φo_k)
      (Function.update uoBar 0 utilde_k) 0 x := by
    rw [leaderContinuationW_step (hk := zero_lt_one)]
    refine add_nonneg ?_ (integral_nonneg fun w ↦ mul_nonneg (hsys.2.2.1.nonneg w) ?_)
    · simpa [Function.update_self] using isGaslighterProblem_eqBenchmarkProblem.2.1 φo_k hφo_k
    · change 0 ≤ leaderContinuationW eqBenchmarkSys eqBenchmarkProblem.Γ eqBenchmarkProblem.H
        (Function.update (fun _ ↦ eqCauchyDensity) 0 φo_k)
        (Function.update uoBar 0 utilde_k) 1 _
      rw [leaderContinuationW_K]; exact (Real.exp_pos _).le
  linarith

/-- Non-degenerate 1D Cauchy benchmark with finite compact action set `{-1, 0, 1}` witnessing
an admissible `L¹`-measurable best-response policy inhabiting `IsFeedbackPolicyEpsStackelberg`. -/
def eqBenchmarkDiscSys : ControlSystem 1 1 1 where
  b := eqBenchmarkSys.b
  h := eqBenchmarkSys.h
  L := eqBenchmarkSys.L
  Φ := eqBenchmarkSys.Φ
  μ := eqBenchmarkSys.μ
  ρ := eqBenchmarkSys.ρ
  ψ := eqBenchmarkSys.ψ
  φ := eqBenchmarkSys.φ
  U := fun _ ↦ ({eqVec (-1), eqVec 0, eqVec 1} : Set (EuclideanSpace ℝ (Fin 1)))

lemma isControlSystem_eqBenchmarkDiscSys : IsControlSystem eqBenchmarkDiscSys := by
  have hbase := isControlSystem_eqBenchmarkSys
  refine ⟨hbase.1, hbase.2.1, hbase.2.2.1, hbase.2.2.2.1, fun _ ↦ ?_, hbase.2.2.2.2.2.1,
    hbase.2.2.2.2.2.2.1, hbase.2.2.2.2.2.2.2.1, hbase.2.2.2.2.2.2.2.2⟩
  change IsCompact ({eqVec (-1), eqVec 0, eqVec 1} : Set (EuclideanSpace ℝ (Fin 1)))
  exact (isCompact_singleton.insert _).insert _

/-- Benchmark inhabitation of `IsFeedbackPolicyEpsStackelberg` with a genuine `L¹`-measurable
information-state best-response policy over the 3-action compact set `{-1, 0, 1}`. -/
theorem eqBenchmarkDisc_policyEpsStackelberg_exists :
    ∃ πBar : InfoStatePolicy 1 1 1,
      IsFeedbackPolicyEpsStackelberg eqBenchmarkDiscSys eqBenchmarkProblem.Γ
        eqBenchmarkProblem.H (fun _ ↦ 1) (fun _ ↦ eqCauchyDensity) πBar := by
  classical
  have hsys := isControlSystem_eqBenchmarkDiscSys
  let φo0 : GaslightingEffort 1 := fun _ ↦ eqCauchyDensity
  let u0 : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  let vL1 : EuclideanSpace ℝ (Fin 1) → (EuclideanSpace ℝ (Fin 1) →₁[volume] ℝ) → ℝ :=
    fun c τ ↦ dmContinuationV eqBenchmarkDiscSys φo0 (Function.update u0 0 c) 0 τ
  let F : Fin 1 → (EuclideanSpace ℝ (Fin 1) →₁[volume] ℝ) → EuclideanSpace ℝ (Fin 1) :=
    fun _ τ ↦
      if vL1 (eqVec (-1)) τ ≤ vL1 (eqVec 0) τ ∧ vL1 (eqVec (-1)) τ ≤ vL1 (eqVec 1) τ then
        eqVec (-1)
      else if vL1 (eqVec 0) τ ≤ vL1 (eqVec 1) τ then eqVec 0
      else eqVec 1
  let πBar : InfoStatePolicy 1 1 1 := fun _ σ ↦
    if hσ : Integrable σ volume then F 0 (hσ.toL1 σ) else eqVec 0
  have hl : ∀ x v, Real.exp (eqBenchmarkDiscSys.μ * eqBenchmarkDiscSys.L x v) ≤ Real.exp 2 :=
    fun x v ↦ by
      dsimp [eqBenchmarkDiscSys, eqBenchmarkSys]; rw [one_mul]; refine Real.exp_le_exp.mpr ?_
      have h1 : (min ‖x‖ 1) ^ 2 ≤ 1 := by
        have : 0 ≤ min ‖x‖ 1 := le_min (norm_nonneg _) zero_le_one
        nlinarith [min_le_right ‖x‖ 1]
      have h2 : (min ‖v‖ 1) ^ 2 ≤ 1 := by
        have : 0 ≤ min ‖v‖ 1 := le_min (norm_nonneg _) zero_le_one
        nlinarith [min_le_right ‖v‖ 1]
      linarith
  have heΦ : ∀ z, Real.exp (eqBenchmarkDiscSys.μ * eqBenchmarkDiscSys.Φ z) ≤ Real.exp 1 :=
    fun z ↦ by
      dsimp [eqBenchmarkDiscSys, eqBenchmarkSys]; rw [one_mul]; refine Real.exp_le_exp.mpr ?_
      have : 0 ≤ min ‖z‖ 1 := le_min (norm_nonneg _) zero_le_one
      nlinarith [min_le_right ‖z‖ 1]
  have hφHat : ∀ v, eqBenchmarkDiscSys.φ v ≤ Real.pi⁻¹ := fun v ↦ by
    dsimp [eqBenchmarkDiscSys, eqBenchmarkSys]; exact eqCauchyDensity_le v
  have hM_nn : 0 ≤ (1 + ∑ _ : Fin 1, (Real.pi⁻¹ * (∫ _ : ℝ, (0 : ℝ)) + 1) * Real.exp 2) ^ 1 *
      Real.exp 1 := by positivity
  have hv_cont : ∀ c, Continuous (vL1 c) := fun c ↦ by
    refine (LipschitzWith.of_dist_le_mul (K := ⟨_, hM_nn⟩) fun τ₁ τ₂ ↦ ?_).continuous
    have h := dmContinuationV_lipschitz_sigma eqBenchmarkDiscSys φo0 (Function.update u0 0 c)
      hsys (fun _ ↦ eqCauchyDensity_nonneg) (fun _ ↦ eqCauchyDensity_measurable)
      hφHat hl heΦ (fun _ _ ↦ le_rfl)
      (fun _ ↦ integrable_zero _ _ _) (fun _ ↦ zero_le_one)
      (fun _ y ↦ by dsimp [eqBenchmarkDiscSys, eqBenchmarkSys]; rw [mul_inv_cancel₀
        (eqCauchyDensity_pos y).ne', zero_add])
      0 (L1.measurable_coeFn τ₁) (L1.integrable_coeFn τ₁)
      (L1.measurable_coeFn τ₂) (L1.integrable_coeFn τ₂)
    rwa [infoStateDist_def, ← l1Dist_eq_integral, l1Dist_eq_dist, ← Real.dist_eq] at h
  have hF_meas : ∀ k, @Measurable _ _ (borel _) _ (F k) := fun _ ↦ by
    have hclosed : ∀ s : Set (EuclideanSpace ℝ (Fin 1) →₁[volume] ℝ),
        IsClosed s → MeasurableSet[borel _] s := fun s hs ↦ by
      rw [← compl_compl s]
      exact MeasurableSet.compl (@MeasurableSpace.measurableSet_generateFrom _ _ _ hs.isOpen_compl)
    have hm_ite : ∀ (p : (EuclideanSpace ℝ (Fin 1) →₁[volume] ℝ) → Prop) [DecidablePred p]
        (g₁ g₂ : (EuclideanSpace ℝ (Fin 1) →₁[volume] ℝ) → EuclideanSpace ℝ (Fin 1)),
        MeasurableSet[borel _] {τ | p τ} → Measurable[borel _] g₁ → Measurable[borel _] g₂ →
        Measurable[borel _] (fun τ ↦ if p τ then g₁ τ else g₂ τ) :=
      fun p _ g₁ g₂ hs hg₁ hg₂ t ht ↦ by
        rw [show (fun τ ↦ if p τ then g₁ τ else g₂ τ) ⁻¹' t =
            ({τ | p τ} ∩ g₁ ⁻¹' t) ∪ ({τ | p τ}ᶜ ∩ g₂ ⁻¹' t) by
          ext τ; by_cases h : p τ <;> simp [h]]
        exact (hs.inter (hg₁ ht)).union (hs.compl.inter (hg₂ ht))
    have hm1 : MeasurableSet[borel _]
        {τ | vL1 (eqVec (-1)) τ ≤ vL1 (eqVec 0) τ ∧ vL1 (eqVec (-1)) τ ≤ vL1 (eqVec 1) τ} :=
      (hclosed _ (isClosed_le (hv_cont _) (hv_cont _))).inter
        (hclosed _ (isClosed_le (hv_cont _) (hv_cont _)))
    have hm2 : MeasurableSet[borel _] {τ | vL1 (eqVec 0) τ ≤ vL1 (eqVec 1) τ} :=
      hclosed _ (isClosed_le (hv_cont _) (hv_cont _))
    have hm_c : ∀ c : EuclideanSpace ℝ (Fin 1),
        Measurable[borel _] (fun _ : EuclideanSpace ℝ (Fin 1) →₁[volume] ℝ ↦ c) :=
      fun c t _ ↦ by by_cases h : c ∈ t <;> simp [h, MeasurableSet.empty, MeasurableSet.univ]
    exact hm_ite _ _ _ hm1 (hm_c (eqVec (-1)))
      (hm_ite _ _ _ hm2 (hm_c (eqVec 0)) (hm_c (eqVec 1)))
  have hπ_mem : ∀ k σ, πBar k σ ∈ eqBenchmarkDiscSys.U k := fun k σ ↦ by
    dsimp [πBar, eqBenchmarkDiscSys]
    split_ifs with hσ
    · dsimp [F]; split_ifs <;> simp
    · simp
  have hπ_adm : IsAdmissibleInfoPolicy eqBenchmarkDiscSys πBar :=
    ⟨hπ_mem, F, hF_meas, fun k σ hσ ↦ by
      have hk0 : k = 0 := Subsingleton.elim k 0
      subst hk0; dsimp [πBar]; split_ifs with h
      · rfl
      · exact absurd hσ h⟩
  have hV_eq_vL1 : ∀ c (σ : EuclideanSpace ℝ (Fin 1) → ℝ) (hσ_m : Measurable σ)
      (hσ_i : Integrable σ volume),
      ∫ y, eqBenchmarkDiscSys.φ y * dmFeedbackV eqBenchmarkDiscSys φo0 πBar 1
          (gaslightUpdate eqBenchmarkDiscSys eqCauchyDensity c y σ) =
        vL1 c (hσ_i.toL1 σ) := fun c σ hσ_m hσ_i ↦ by
    have hfb : ∀ τ, dmFeedbackV eqBenchmarkDiscSys φo0 πBar 1 τ =
        dmContinuationV eqBenchmarkDiscSys φo0 (Function.update u0 0 c) 1 τ := fun τ ↦ by
      rw [dmFeedbackV_K, dmContinuationV_K]
    simp_rw [hfb]
    have hstep : ∫ y, eqBenchmarkDiscSys.φ y *
        dmContinuationV eqBenchmarkDiscSys φo0 (Function.update u0 0 c) 1
          (gaslightUpdate eqBenchmarkDiscSys eqCauchyDensity c y σ) =
        dmContinuationV eqBenchmarkDiscSys φo0 (Function.update u0 0 c) 0 σ := by
      have hup := dmContinuationV_update_step eqBenchmarkDiscSys φo0 (Function.update u0 0 c)
        (0 : Fin 1) c σ
      simp only [Fin.val_zero, zero_add, Function.update_idem] at hup
      exact hup.symm
    rw [hstep, show vL1 c (hσ_i.toL1 σ) =
      dmContinuationV eqBenchmarkDiscSys φo0 (Function.update u0 0 c) 0 (hσ_i.toL1 σ) from rfl]
    have hdist0 : infoStateDist σ (hσ_i.toL1 σ) = 0 := by
      rw [infoStateDist_def]; refine integral_eq_zero_of_ae ?_
      filter_upwards [hσ_i.coeFn_toL1] with z hz; simp [hz.symm]
    have hlip := dmContinuationV_lipschitz_sigma eqBenchmarkDiscSys φo0 (Function.update u0 0 c)
      hsys (fun _ ↦ eqCauchyDensity_nonneg) (fun _ ↦ eqCauchyDensity_measurable)
      hφHat hl heΦ (fun _ _ ↦ le_rfl)
      (fun _ ↦ integrable_zero _ _ _) (fun _ ↦ zero_le_one)
      (fun _ y ↦ by dsimp [eqBenchmarkDiscSys, eqBenchmarkSys]; rw [mul_inv_cancel₀
        (eqCauchyDensity_pos y).ne', zero_add])
      0 hσ_m hσ_i (L1.measurable_coeFn (hσ_i.toL1 σ)) (L1.integrable_coeFn (hσ_i.toL1 σ))
    rw [hdist0, mul_zero] at hlip; exact sub_eq_zero.mp (abs_nonpos_iff.mp hlip)
  refine ⟨πBar, fun _ ↦ zero_lt_one, fun _ ↦ isProbDensity_eqCauchyDensity, hπ_adm,
    fun k x σ hσ_m hσ_i ↦ ?_⟩
  have hk0 : k = 0 := Subsingleton.elim k 0
  subst hk0
  refine ⟨⟨hπ_mem 0 σ, fun u hu ↦ ?_⟩, fun φo_k utilde_k hφo_k _ ↦ ?_⟩
  · change ∫ y, eqBenchmarkDiscSys.φ y * dmFeedbackV eqBenchmarkDiscSys φo0 πBar 1
        (gaslightUpdate eqBenchmarkDiscSys eqCauchyDensity (πBar 0 σ) y σ) ≤
      ∫ y, eqBenchmarkDiscSys.φ y * dmFeedbackV eqBenchmarkDiscSys φo0 πBar 1
        (gaslightUpdate eqBenchmarkDiscSys eqCauchyDensity u y σ)
    rw [hV_eq_vL1 _ σ hσ_m hσ_i, hV_eq_vL1 _ σ hσ_m hσ_i]
    have hpi : πBar 0 σ = F 0 (hσ_i.toL1 σ) := by
      dsimp [πBar]; split_ifs with h
      · rfl
      · exact absurd hσ_i h
    rw [hpi]; dsimp [F]
    rcases (by simpa [eqBenchmarkDiscSys] using hu :
        u = eqVec (-1) ∨ u = eqVec 0 ∨ u = eqVec 1) with rfl | rfl | rfl <;>
      · by_cases h10 : vL1 (eqVec (-1)) (hσ_i.toL1 σ) ≤ vL1 (eqVec 0) (hσ_i.toL1 σ) <;>
          by_cases h12 : vL1 (eqVec (-1)) (hσ_i.toL1 σ) ≤ vL1 (eqVec 1) (hσ_i.toL1 σ) <;>
          by_cases h02 : vL1 (eqVec 0) (hσ_i.toL1 σ) ≤ vL1 (eqVec 1) (hσ_i.toL1 σ) <;>
          simp [h10, h12, h02] <;> linarith
  · change leaderFeedbackW eqBenchmarkDiscSys eqBenchmarkProblem.Γ eqBenchmarkProblem.H
        φo0 πBar 0 x σ ≤
      leaderFeedbackStepW eqBenchmarkDiscSys eqBenchmarkProblem.Γ eqBenchmarkProblem.H
        φo0 πBar 0 φo_k utilde_k x σ + 1
    have hle1 : leaderFeedbackW eqBenchmarkDiscSys eqBenchmarkProblem.Γ eqBenchmarkProblem.H
        φo0 πBar 0 x σ ≤ 1 := by
      rw [leaderFeedbackW_step (hk := zero_lt_one)]
      have hH0 : eqBenchmarkProblem.H (φo0 0) = 0 :=
        isGaslighterProblem_eqBenchmarkProblem.2.2
      rw [hH0, zero_add]
      have h_eq : ∀ w, ∫ y, eqBenchmarkDiscSys.φ (y - eqBenchmarkDiscSys.h x) *
          leaderFeedbackW eqBenchmarkDiscSys eqBenchmarkProblem.Γ eqBenchmarkProblem.H
            φo0 πBar 1 (eqBenchmarkDiscSys.b x (πBar 0 σ) + w)
              (gaslightUpdate eqBenchmarkDiscSys (φo0 0) (πBar 0 σ) y σ) =
          Real.exp (-((min ‖eqBenchmarkDiscSys.b x (πBar 0 σ) + w‖ 1) ^ 2)) := fun w ↦ by
        have h_const : ∀ y, leaderFeedbackW eqBenchmarkDiscSys eqBenchmarkProblem.Γ
            eqBenchmarkProblem.H φo0 πBar 1 (eqBenchmarkDiscSys.b x (πBar 0 σ) + w)
              (gaslightUpdate eqBenchmarkDiscSys (φo0 0) (πBar 0 σ) y σ) =
            Real.exp (-((min ‖eqBenchmarkDiscSys.b x (πBar 0 σ) + w‖ 1) ^ 2)) := fun y ↦ by
          rw [leaderFeedbackW_K]; simp [eqBenchmarkDiscSys, eqBenchmarkSys, eqBenchmarkProblem]
        simp_rw [h_const, integral_mul_const, integral_phi_shift_eq_one hsys x, one_mul]
      change ∫ w, eqBenchmarkDiscSys.ψ w * ∫ y, eqBenchmarkDiscSys.φ (y - eqBenchmarkDiscSys.h x) *
          leaderFeedbackW eqBenchmarkDiscSys eqBenchmarkProblem.Γ eqBenchmarkProblem.H
            φo0 πBar 1 (eqBenchmarkDiscSys.b x (πBar 0 σ) + w)
              (gaslightUpdate eqBenchmarkDiscSys (φo0 0) (πBar 0 σ) y σ) ≤ 1
      simp_rw [h_eq]
      have hm_w : Measurable (fun w ↦ eqBenchmarkDiscSys.ψ w *
          Real.exp (-((min ‖eqBenchmarkDiscSys.b x (πBar 0 σ) + w‖ 1) ^ 2))) :=
        hsys.2.2.1.measurable.mul (Real.continuous_exp.comp
          ((((continuous_norm.comp (continuous_const.add
            continuous_id)).min continuous_const).pow 2).neg)).measurable
      have hi_w : Integrable (fun w ↦ eqBenchmarkDiscSys.ψ w *
          Real.exp (-((min ‖eqBenchmarkDiscSys.b x (πBar 0 σ) + w‖ 1) ^ 2))) volume :=
        (hsys.2.2.1.integrable.const_mul 1).mono hm_w.aestronglyMeasurable (ae_of_all _ fun w ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hsys.2.2.1.nonneg w),
            abs_of_nonneg (Real.exp_pos _).le,
            Real.norm_of_nonneg (mul_nonneg zero_le_one (hsys.2.2.1.nonneg w)), one_mul]
          exact (mul_le_mul_of_nonneg_left
            (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _)))
            (hsys.2.2.1.nonneg w)).trans_eq (mul_one (eqBenchmarkDiscSys.ψ w)))
      calc
        ∫ w, eqBenchmarkDiscSys.ψ w *
            Real.exp (-((min ‖eqBenchmarkDiscSys.b x (πBar 0 σ) + w‖ 1) ^ 2))
          ≤ ∫ w, eqBenchmarkDiscSys.ψ w * 1 :=
            integral_mono hi_w (hsys.2.2.1.integrable.mul_const 1) fun w ↦
              mul_le_mul_of_nonneg_left
                (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _)))
                (hsys.2.2.1.nonneg w)
        _ = 1 := by rw [integral_mul_const, hsys.2.2.1.integral_eq_one, one_mul]
    have hge0 : 0 ≤ leaderFeedbackStepW eqBenchmarkDiscSys eqBenchmarkProblem.Γ
        eqBenchmarkProblem.H φo0 πBar 0 φo_k utilde_k x σ := by
      change 0 ≤ eqBenchmarkProblem.H φo_k + ∫ w, eqBenchmarkDiscSys.ψ w *
          ∫ y, eqBenchmarkDiscSys.φ (y - eqBenchmarkDiscSys.h x) *
            leaderFeedbackW eqBenchmarkDiscSys eqBenchmarkProblem.Γ eqBenchmarkProblem.H
              φo0 πBar (0 + 1) (eqBenchmarkDiscSys.b x utilde_k + w)
              (gaslightUpdate eqBenchmarkDiscSys φo_k utilde_k y σ)
      refine add_nonneg (isGaslighterProblem_eqBenchmarkProblem.2.1 φo_k hφo_k)
        (integral_nonneg fun w ↦ mul_nonneg (hsys.2.2.1.nonneg w)
          (integral_nonneg fun y ↦ mul_nonneg (hsys.2.2.2.1.nonneg _) ?_))
      change 0 ≤ leaderFeedbackW eqBenchmarkDiscSys eqBenchmarkProblem.Γ eqBenchmarkProblem.H
        φo0 πBar 1 _ _
      rw [leaderFeedbackW_K]; exact (Real.exp_pos _).le
    linarith

end

end Papers.arxiv_2304_01134
