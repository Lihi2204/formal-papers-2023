module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Giacomo Albi and Federica Ferrarese, "Kinetic description of swarming dynamics with topological
interaction and transient leaders", arXiv:2307.12044 (2023), https://arxiv.org/abs/2307.12044.
Original paper copyright (c) 2023 Giacomo Albi and Federica Ferrarese, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2307_12044/README.md. -/

public import PaperLib.Analysis.PDE.IncompressibleFluid
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2307_12044.Defs
public import Papers.arxiv_2307_12044.KineticBoltzmann
public import Papers.arxiv_2307_12044.LeaderTransition
public import Papers.arxiv_2307_12044.TopologicalRadius
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.Deriv.Second
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.Distribution.TestFunction.Divergence
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.Topology.Algebra.Module.Trace

/-!
# Grazing-Collision Mean-Field Limit and Pure-Alignment PDE (`arXiv:2307.12044`)

Formalization of Section 3.3 (`sec:kinetic_model_1`, eqs. `eq:scaling`–`eq:boltz_strong_g`)
and the pure-alignment kinetic PDE of Section 4.2 (`eq:boltzmann_ali`) from Giacomo Albi and
Federica Ferrarese, *Kinetic description of swarming dynamics with topological interaction and
transient leaders* (`AF_arxiv.tex`, `arXiv:2307.12044`):
phase-space pairing, mean-field drift and weak collision operator, second-order velocity Taylor
and grazing-collision convergence, velocity-space divergence integration by parts, strong and
weak mean-field PDEs, total-density equation, mass conservation, pure-alignment specialization,
and concrete 2D non-vacuity witnesses. Source discrepancies: None.
-/

public section

namespace Papers.arxiv_2307_12044

open Filter MeasureTheory
open scoped Distributions RealInnerProductSpace Topology

local notation:max "Vel " d:max => EuclideanSpace ℝ (Fin d)
local notation:max "Phase " d:max => EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)
local notation "BallS(" x ", " r ")" => SProd.sprod (Metric.closedBall x r) Set.univ

/-! ### Phase-space inner product and mean-field collision drift -/

section MeanFieldDefs
variable {d nSrc : ℕ}

/-- Phase-space $L^2$ pairing `∫ p, h p * φ p` on position-velocity space. -/
noncomputable def phaseSpaceInner (h φ : Phase d → ℝ) : ℝ := ∫ p, h p * φ p
/-- Unfolding lemma for `phaseSpaceInner`. -/
theorem phaseSpaceInner_def (h φ : Phase d → ℝ) :
    phaseSpaceInner h φ = ∫ p, h p * φ p := by rfl
/-- Symmetry of `phaseSpaceInner`. -/
theorem phaseSpaceInner_symm (h φ : Phase d → ℝ) :
    phaseSpaceInner h φ = phaseSpaceInner φ h := by simp_rw [phaseSpaceInner_def, mul_comm]
@[simp, grind =] theorem phaseSpaceInner_zero_left (φ : Phase d → ℝ) :
    phaseSpaceInner (0 : Phase d → ℝ) φ = 0 := by simp [phaseSpaceInner_def]
@[simp, grind =] theorem phaseSpaceInner_zero_right (h : Phase d → ℝ) :
    phaseSpaceInner h (0 : Phase d → ℝ) = 0 := by simp [phaseSpaceInner_def]
/-- Left negation homogeneity of `phaseSpaceInner`. -/
theorem phaseSpaceInner_neg_left (h φ : Phase d → ℝ) :
    phaseSpaceInner (-h) φ = -phaseSpaceInner h φ := by simp [phaseSpaceInner_def, integral_neg]
/-- Left additivity of `phaseSpaceInner` for integrable pairings. -/
theorem phaseSpaceInner_add_left {h₁ h₂ φ : Phase d → ℝ}
    (hh₁ : Integrable (fun p ↦ h₁ p * φ p)) (hh₂ : Integrable (fun p ↦ h₂ p * φ p)) :
    phaseSpaceInner (h₁ + h₂) φ = phaseSpaceInner h₁ φ + phaseSpaceInner h₂ φ := by
  simp only [phaseSpaceInner_def, Pi.add_apply, add_mul]; exact integral_add hh₁ hh₂

/-- Mean-field topological interaction drift vector in velocity space. -/
noncomputable def meanFieldDrift (P : SwarmParams d nSrc) (rStar : Vel d → ℝ)
    (f : Fin 2 → Phase d → ℝ) (lam : Fin 2) (p : Phase d) : Vel d :=
  ∑ lS : Fin 2, ∫ q in BallS(p.1, rStar p.1), f lS q • binaryKernel P lam p.1 q.1 p.2 q.2
/-- Unfolding lemma for `meanFieldDrift`. -/
theorem meanFieldDrift_def (P : SwarmParams d nSrc) (rStar : Vel d → ℝ)
    (f : Fin 2 → Phase d → ℝ) (lam : Fin 2) (p : Phase d) : meanFieldDrift P rStar f lam p =
      ∑ lS : Fin 2, ∫ q in BallS(p.1, rStar p.1),
        f lS q • binaryKernel P lam p.1 q.1 p.2 q.2 := by rfl
@[simp, grind =] theorem meanFieldDrift_zero_density (P : SwarmParams d nSrc)
    (rStar : Vel d → ℝ) (lam : Fin 2) (p : Phase d) :
    meanFieldDrift P rStar (fun _ _ ↦ 0) lam p = 0 := by simp [meanFieldDrift_def]
/-- Rewrites `meanFieldDrift` using `totalDensity` summed over both agent labels. -/
theorem meanFieldDrift_eq_totalDensity (P : SwarmParams d nSrc) (rStar : Vel d → ℝ)
    {f : Fin 2 → Phase d → ℝ} (lam : Fin 2) (p : Phase d) (hInt : ∀ lamStar : Fin 2, IntegrableOn
      (fun q ↦ f lamStar q • binaryKernel P lam p.1 q.1 p.2 q.2) BallS(p.1, rStar p.1)) :
    meanFieldDrift P rStar f lam p = ∫ q in BallS(p.1, rStar p.1),
      totalDensity f q • binaryKernel P lam p.1 q.1 p.2 q.2 := by
  rw [meanFieldDrift_def, Fin.sum_univ_two, ← integral_add (hInt 0) (hInt 1)]
  exact setIntegral_congr_fun (measurableSet_closedBall.prod MeasurableSet.univ)
    fun q _ ↦ by rw [totalDensity_apply, add_smul]

/-- Weak mean-field collision operator tested against `ψ`. -/
noncomputable def meanFieldWeakCollisionOp (P : SwarmParams d nSrc) (rStar : Vel d → ℝ)
    (f : Fin 2 → Phase d → ℝ) (ψ : Phase d → ℝ) (lam : Fin 2) : ℝ :=
  ∫ p, f lam p * ⟪gradient (fun v ↦ ψ (p.1, v)) p.2, meanFieldDrift P rStar f lam p⟫
/-- Unfolding lemma for `meanFieldWeakCollisionOp`. -/
theorem meanFieldWeakCollisionOp_def (P : SwarmParams d nSrc) (rStar : Vel d → ℝ)
    (f : Fin 2 → Phase d → ℝ) (ψ : Phase d → ℝ) (lam : Fin 2) :
    meanFieldWeakCollisionOp P rStar f ψ lam = ∫ p, f lam p *
      ⟪gradient (fun v ↦ ψ (p.1, v)) p.2, meanFieldDrift P rStar f lam p⟫ := by rfl
/-- Weak mean-field collision operator vanishes on constant test functions. -/
theorem meanFieldWeakCollisionOp_const (P : SwarmParams d nSrc) (rStar : Vel d → ℝ)
    (f : Fin 2 → Phase d → ℝ) (lam : Fin 2) (c : ℝ) :
    meanFieldWeakCollisionOp P rStar f (fun _ ↦ c) lam = 0 := by
  simp [meanFieldWeakCollisionOp_def]

private lemma meanFieldWeakCollisionOp_eq_iterated_ae (P : SwarmParams d nSrc)
    (rStar : Vel d → ℝ) {f : Fin 2 → Phase d → ℝ} {ψ : Phase d → ℝ} (lam : Fin 2)
    (hDrift : ∀ lS : Fin 2, ∀ᵐ p : Phase d, f lam p ≠ 0 → IntegrableOn
      (fun q ↦ f lS q • binaryKernel P lam p.1 q.1 p.2 q.2) BallS(p.1, rStar p.1))
    (hOuter : ∀ lS : Fin 2, Integrable (fun p : Phase d ↦ ∫ q in BallS(p.1, rStar p.1),
      ⟪gradient (fun v ↦ ψ (p.1, v)) p.2, binaryKernel P lam p.1 q.1 p.2 q.2⟫ *
        f lam p * f lS q)) : meanFieldWeakCollisionOp P rStar f ψ lam =
      ∑ lS : Fin 2, ∫ p, ∫ q in BallS(p.1, rStar p.1), ⟪gradient (fun v ↦ ψ (p.1, v)) p.2,
        binaryKernel P lam p.1 q.1 p.2 q.2⟫ * f lam p * f lS q := by
  rw [meanFieldWeakCollisionOp_def, Fin.sum_univ_two, ← integral_add (hOuter 0) (hOuter 1)]
  refine integral_congr_ae ?_; filter_upwards [hDrift 0, hDrift 1] with p hp0 hp1
  by_cases hfp : f lam p = 0
  · simp [hfp]
  · rw [meanFieldDrift_def, Fin.sum_univ_two, inner_add_right, mul_add]
    have step (lS : Fin 2) (hI : IntegrableOn (fun q ↦ f lS q •
        binaryKernel P lam p.1 q.1 p.2 q.2) BallS(p.1, rStar p.1)) : f lam p *
        ⟪gradient (fun v ↦ ψ (p.1, v)) p.2, ∫ q in BallS(p.1, rStar p.1),
          f lS q • binaryKernel P lam p.1 q.1 p.2 q.2⟫ = ∫ q in BallS(p.1, rStar p.1),
        ⟪gradient (fun v ↦ ψ (p.1, v)) p.2, binaryKernel P lam p.1 q.1 p.2 q.2⟫ *
          f lam p * f lS q := by
      have hc := ((innerSL ℝ (gradient (fun v ↦ ψ (p.1, v)) p.2)).integral_comp_comm hI).symm
      simp only [innerSL_apply_apply] at hc; rw [hc, ← integral_const_mul]
      exact setIntegral_congr_fun (measurableSet_closedBall.prod MeasurableSet.univ)
        fun q _ ↦ by rw [real_inner_smul_right]; ring
    rw [step 0 (hp0 hfp), step 1 (hp1 hfp)]

/-- Iterated integral form of `meanFieldWeakCollisionOp`. -/
theorem meanFieldWeakCollisionOp_eq_iterated (P : SwarmParams d nSrc) (rStar : Vel d → ℝ)
    {f : Fin 2 → Phase d → ℝ} {ψ : Phase d → ℝ} (lam : Fin 2)
    (hDrift : ∀ lamStar : Fin 2, ∀ p : Phase d, IntegrableOn
      (fun q ↦ f lamStar q • binaryKernel P lam p.1 q.1 p.2 q.2) BallS(p.1, rStar p.1))
    (hOuter : ∀ lamStar : Fin 2, Integrable (fun p : Phase d ↦ ∫ q in BallS(p.1, rStar p.1),
      ⟪gradient (fun v ↦ ψ (p.1, v)) p.2, binaryKernel P lam p.1 q.1 p.2 q.2⟫ *
        f lam p * f lamStar q)) : meanFieldWeakCollisionOp P rStar f ψ lam =
      ∑ lamStar : Fin 2, ∫ p, ∫ q in BallS(p.1, rStar p.1), ⟪gradient (fun v ↦ ψ (p.1, v)) p.2,
        binaryKernel P lam p.1 q.1 p.2 q.2⟫ * f lam p * f lamStar q :=
  meanFieldWeakCollisionOp_eq_iterated_ae P rStar lam
    (fun lS ↦ Eventually.of_forall fun p _ ↦ hDrift lS p) hOuter

/-- Remainder between the grazing-scaled weak Povzner–Boltzmann operator and the mean-field
weak collision operator. -/
noncomputable def grazingRemainder (P : SwarmParams d nSrc) (ε : ℝ) (rStar : Vel d → ℝ)
    (f : Fin 2 → Phase d → ℝ) (ψ : Phase d → ℝ) (lam : Fin 2) : ℝ :=
  povznerBoltzmannWeakOp P ε (1 / ε) rStar f ψ lam - meanFieldWeakCollisionOp P rStar f ψ lam
/-- Unfolding lemma for `grazingRemainder`. -/
theorem grazingRemainder_def (P : SwarmParams d nSrc) (ε : ℝ) (rStar : Vel d → ℝ)
    (f : Fin 2 → Phase d → ℝ) (ψ : Phase d → ℝ) (lam : Fin 2) :
    grazingRemainder P ε rStar f ψ lam =
      povznerBoltzmannWeakOp P ε (1 / ε) rStar f ψ lam -
        meanFieldWeakCollisionOp P rStar f ψ lam := by rfl
/-- Decomposition of `povznerBoltzmannWeakOp` into the mean-field limit and `grazingRemainder`. -/
theorem povznerBoltzmannWeakOp_grazing_split (P : SwarmParams d nSrc) (ε : ℝ)
    (rStar : Vel d → ℝ) (f : Fin 2 → Phase d → ℝ) (ψ : Phase d → ℝ) (lam : Fin 2) :
    povznerBoltzmannWeakOp P ε (1 / ε) rStar f ψ lam =
      meanFieldWeakCollisionOp P rStar f ψ lam + grazingRemainder P ε rStar f ψ lam := by
  rw [grazingRemainder_def]; ring
end MeanFieldDefs

/-! ### Second-order Taylor expansion in velocity and rigorous grazing limit -/

private lemma aesm_ballS_indicator {d : ℕ} {rStar : Vel d → ℝ} (hrStar : Measurable rStar)
    {g h : Phase d × Phase d → ℝ} (hg : AEStronglyMeasurable g volume)
    (hIn : ∀ pq, pq.2 ∈ BallS(pq.1.1, rStar pq.1.1) → g pq = h pq)
    (hOut : ∀ pq, pq.2 ∉ BallS(pq.1.1, rStar pq.1.1) → h pq = 0) :
    AEStronglyMeasurable h volume := by
  have hm : MeasurableSet {pq : Phase d × Phase d | pq.2 ∈ BallS(pq.1.1, rStar pq.1.1)} := by
    change MeasurableSet {pq : Phase d × Phase d | dist pq.2.1 pq.1.1 ≤ rStar pq.1.1 ∧ True}
    simp only [and_true]
    exact measurableSet_le (measurable_snd.fst.dist measurable_fst.fst)
      (hrStar.comp measurable_fst.fst)
  refine (hg.indicator hm).congr (Eventually.of_forall fun pq ↦ ?_)
  by_cases hmem : pq.2 ∈ BallS(pq.1.1, rStar pq.1.1)
  · rw [Set.indicator_of_mem (s := {pq : Phase d × Phase d |
        pq.2 ∈ BallS(pq.1.1, rStar pq.1.1)}) hmem]; exact hIn pq hmem
  · rw [Set.indicator_of_notMem (s := {pq : Phase d × Phase d |
        pq.2 ∈ BallS(pq.1.1, rStar pq.1.1)}) hmem]; exact (hOut pq hmem).symm

section TaylorAndGrazing
variable {d nSrc : ℕ}

/-- First-degree Taylor theorem with Lagrange remainder in velocity space. -/
theorem lagrange_taylor_vel_deg1 {g : Vel d → ℝ} (hg : ContDiff ℝ 2 g) (v w : Vel d) :
    ∃ γ ∈ Set.Ioo (0 : ℝ) 1, g (v + w) - g v - ⟪gradient g v, w⟫ =
      (1 / 2) * iteratedDeriv 2 (fun t : ℝ ↦ g (v + t • w)) γ := by
  let φ : ℝ → ℝ := fun t ↦ g (v + t • w)
  have hφ : ContDiff ℝ 2 φ := hg.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  obtain ⟨γ, hγ, hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (f := φ)
    (x₀ := (0 : ℝ)) (x := (1 : ℝ)) (n := 1) zero_ne_one hφ.contDiffOn
  rw [Set.uIoo_of_lt zero_lt_one] at hγ
  have hd1 : iteratedDerivWithin 1 φ (Set.uIcc (0 : ℝ) 1) 0 = ⟪gradient g v, w⟫ := by
    rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedFDerivWithin_eq_iteratedFDeriv
      (uniqueDiffOn_uIcc zero_ne_one) (hφ.of_le (by norm_num)).contDiffAt Set.left_mem_uIcc,
      ← iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_one]
    have hg0 : HasFDerivAt g (InnerProductSpace.toDual ℝ (Vel d) (gradient g v))
        (v + (0 : ℝ) • w) := by
      rw [zero_smul, add_zero]; exact (hg.differentiable (by norm_num) v).hasGradientAt.hasFDerivAt
    have hline : HasDerivAt (fun t : ℝ ↦ v + t • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add v
    change deriv (g ∘ fun t ↦ v + t • w) 0 = _
    simpa [InnerProductSpace.toDual_apply_apply] using (hg0.comp_hasDerivAt 0 hline).deriv
  have hpoly : taylorWithinEval φ 1 (Set.uIcc (0 : ℝ) 1) 0 1 = g v + ⟪gradient g v, w⟫ := by
    simp only [taylorWithinEval_succ, taylor_within_zero_eval, Nat.factorial, Nat.cast_one,
      mul_one, sub_zero, smul_eq_mul, hd1, φ, zero_smul, add_zero]; ring
  rw [hpoly] at hrem; refine ⟨γ, hγ, ?_⟩
  rw [show g (v + w) - g v - ⟪gradient g v, w⟫ = φ 1 - (g v + ⟪gradient g v, w⟫) by
      simp [φ]; ring, hrem, show ((Nat.factorial (1 + 1) : ℕ) : ℝ) = 2 by norm_num,
    sub_zero, one_pow, mul_one, div_eq_inv_mul]; ring

/-- Quadratic bound on first-order velocity Taylor remainder from a uniform bound on `D² g`. -/
theorem abs_taylor_vel_deg1_le {g : Vel d → ℝ} {C₂ : ℝ} (hg : ContDiff ℝ 2 g)
    (hC₂ : ∀ y, ‖fderiv ℝ (fun u ↦ fderiv ℝ g u) y‖ ≤ C₂) (v w : Vel d) :
    |g (v + w) - g v - ⟪gradient g v, w⟫| ≤ (C₂ / 2) * ‖w‖ ^ 2 := by
  obtain ⟨γ, _, hrem⟩ := lagrange_taylor_vel_deg1 hg v w
  have hid : iteratedDeriv 2 (fun t : ℝ ↦ g (v + t • w)) γ =
      fderiv ℝ (fderiv ℝ g) (v + γ • w) w w := by
    have h := TauCeti.iteratedDeriv_two_comp (f := g) (γ := fun t : ℝ ↦ v + t • w) (t := γ)
      hg.contDiffAt (contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const))
    rw [TauCeti.deriv_const_add_smul, TauCeti.iteratedDeriv_two_const_add_smul, Pi.zero_apply,
      map_zero, add_zero] at h; exact h
  rw [hrem, hid, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), ← Real.norm_eq_abs]
  have h1 := ContinuousLinearMap.le_opNorm (fderiv ℝ (fderiv ℝ g) (v + γ • w) w) w
  have h2 := (ContinuousLinearMap.le_opNorm (fderiv ℝ (fderiv ℝ g) (v + γ • w)) w).trans
    (mul_le_mul_of_nonneg_right (hC₂ _) (norm_nonneg w))
  exact (mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg w)))
    (by norm_num)).trans_eq (by ring)

private lemma measurable_binaryKernel (P : SwarmParams d nSrc) (lam : Fin 2) : Measurable
    (fun pq : Phase d × Phase d ↦ binaryKernel P lam pq.1.1 pq.2.1 pq.1.2 pq.2.2) := by
  have hrep : Measurable (fun xx : Vel d × Vel d ↦ repulsionForce P.cRep xx.1 xx.2) := by
    have hdx : Measurable (fun xx : Vel d × Vel d ↦ xx.2 - xx.1) :=
      measurable_snd.sub measurable_fst
    simp_rw [repulsionForce_def]
    exact (measurable_const.div ((continuous_pow 2).measurable.comp
      (continuous_norm.measurable.comp hdx))).smul hdx
  have hsrc : Measurable (fun x : Vel d ↦ sourceForce P.cSrc P.rBar P.eps P.sources x) := by
    simp_rw [sourceForce_def, perceptionSigmoid_def]
    refine (Finset.measurable_sum Finset.univ fun k _ ↦ ?_).const_smul P.cSrc
    have hsub : Measurable (fun x : Vel d ↦ P.sources k - x) := measurable_const.sub measurable_id
    have hn := continuous_norm.measurable.comp hsub
    exact (((measurable_const.add (Real.continuous_exp.measurable.comp
      ((hn.sub measurable_const).div_const P.eps))).inv).div hn).smul hsub
  have hctr : Measurable (fun x : Vel d ↦ centreForce P.cCtr P.rUnder P.eps P.xCenter x) := by
    simp_rw [centreForce_def, perceptionSigmoid_def]
    have hsub : Measurable (fun x : Vel d ↦ P.xCenter - x) := measurable_const.sub measurable_id
    have hn := continuous_norm.measurable.comp hsub
    exact ((measurable_const.mul (measurable_const.sub (measurable_const.add
      (Real.continuous_exp.measurable.comp
        ((hn.sub measurable_const).div_const P.eps))).inv)).div hn).smul hsub
  have hself : Measurable (fun pq : Phase d × Phase d ↦ selfPropulsion P.cV P.s pq.1.2) :=
    (contDiff_selfPropulsion P.cV P.s (d := d)).continuous.measurable.comp measurable_fst.snd
  simp_rw [binaryKernel_def, alignmentForce_def, attractionForce_def]
  exact ((hrep.comp (measurable_fst.fst.prodMk measurable_snd.fst)).add
    ((((measurable_snd.snd.sub measurable_fst.snd).const_smul P.cAli).add
      ((measurable_snd.fst.sub measurable_fst.fst).const_smul P.cAtt)).const_smul
      (1 - labelIndicator lam))).add ((((hsrc.comp measurable_fst.fst).add
        (hctr.comp measurable_fst.fst)).add hself).const_smul (labelIndicator lam))

private lemma fderiv_slice_right {ψ : Phase d → ℝ} (hψ : ContDiff ℝ 1 ψ) (p : Phase d) :
    fderiv ℝ (fun v ↦ ψ (p.1, v)) p.2 =
      (fderiv ℝ ψ p).comp (ContinuousLinearMap.inr ℝ (Vel d) (Vel d)) :=
  ((hψ.differentiable one_ne_zero p).hasFDerivAt.comp p.2
    (hasFDerivAt_prodMk_right p.1 p.2)).fderiv

private lemma exists_slice_bounds_of_hasCompactSupport {ψ : Phase d → ℝ}
    (hψ : ContDiff ℝ 2 ψ) (hsupp : HasCompactSupport ψ) : ∃ (C₁ C₂ : ℝ),
      (∀ p : Phase d, ‖gradient (fun v ↦ ψ (p.1, v)) p.2‖ ≤ C₁) ∧
      (∀ p : Phase d, ‖fderiv ℝ (fun u ↦ fderiv ℝ (fun v ↦ ψ (p.1, v)) u) p.2‖ ≤ C₂) := by
  obtain ⟨C₁, hC₁⟩ := (hψ.continuous_fderiv (by norm_num)).norm.bddAbove_range_of_hasCompactSupport
    ((hsupp.fderiv (𝕜 := ℝ)).comp_left norm_zero)
  obtain ⟨C₂, hC₂⟩ := ((hψ.fderiv_right (m := 1) (by norm_num)).continuous_fderiv
    one_ne_zero).norm.bddAbove_range_of_hasCompactSupport
    (((hsupp.fderiv (𝕜 := ℝ)).fderiv (𝕜 := ℝ)).comp_left norm_zero)
  refine ⟨C₁, C₂, fun p ↦ ?_, fun p ↦ ?_⟩
  · rw [gradient, LinearIsometryEquiv.norm_map, fderiv_slice_right (hψ.of_le (by norm_num)) p]
    have hinr : ‖ContinuousLinearMap.inr ℝ (Vel d) (Vel d)‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ by simp [Prod.norm_def]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hinr).trans (hC₁ ⟨p, rfl⟩))
  · have hnn : 0 ≤ C₂ := (norm_nonneg _).trans (hC₂ ⟨p, rfl⟩)
    refine ContinuousLinearMap.opNorm_le_bound _ hnn fun w₁ ↦
      ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hnn (norm_nonneg w₁)) fun w₂ ↦ ?_
    rw [TauCeti.fderiv_fderiv_slice_right_apply (hψ.contDiffAt.of_le le_rfl)]
    have h1 := ContinuousLinearMap.le_opNorm (fderiv ℝ (fderiv ℝ ψ) p ((0 : Vel d), w₁))
      ((0 : Vel d), w₂)
    have h2 := ContinuousLinearMap.le_opNorm (fderiv ℝ (fderiv ℝ ψ) p) ((0 : Vel d), w₁)
    have hn (w : Vel d) : ‖((0 : Vel d), w)‖ = ‖w‖ := by simp [Prod.norm_def]
    exact (h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))).trans
      (by rw [hn w₁, hn w₂]; gcongr; exact hC₂ ⟨p, rfl⟩)

private lemma abs_slice_sub_le {ψ : Phase d → ℝ} {C₁ : ℝ} (hψ : ContDiff ℝ 1 ψ)
    (hC₁ : ∀ p : Phase d, ‖gradient (fun v ↦ ψ (p.1, v)) p.2‖ ≤ C₁)
    (p : Phase d) (w : Vel d) : |ψ (p.1, p.2 + w) - ψ p| ≤ C₁ * ‖w‖ := by
  have hmvt := convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun u _ ↦ (hψ.comp (contDiff_const.prodMk contDiff_id)).differentiable one_ne_zero u)
    (fun u _ ↦ by rw [← toDual_gradient, LinearIsometryEquiv.norm_map]; exact hC₁ (p.1, u))
    (Set.mem_univ p.2) (Set.mem_univ (p.2 + w))
  rwa [Real.norm_eq_abs, add_sub_cancel_left] at hmvt

private lemma abs_grazing_sub_le {g F : Vel d} {a b d₁ d₂ ε B : ℝ} (hε : 0 < ε)
    (hB : |a - b - ⟪g, ε • F⟫| ≤ B) :
    |(1 / ε) * (a - b) * d₁ * d₂ - ⟪g, F⟫ * d₁ * d₂| ≤ (1 / ε) * B * |d₁| * |d₂| := by
  rw [show (1 / ε) * (a - b) * d₁ * d₂ - ⟪g, F⟫ * d₁ * d₂ =
      (1 / ε) * (a - b - ⟪g, ε • F⟫) * d₁ * d₂ by rw [real_inner_smul_right]; field_simp [hε.ne'],
    abs_mul, abs_mul, abs_mul, abs_of_pos (one_div_pos.mpr hε)]; gcongr

private lemma integrable_ballS_prod_mul (P : SwarmParams d nSrc) (rStar : Vel d → ℝ)
    (f : Fin 2 → Phase d → ℝ) (lam lamStar : Fin 2) {C : ℝ} {G : Phase d × Phase d → ℝ}
    (hrStar : Measurable rStar) (hf_meas : ∀ l : Fin 2, AEStronglyMeasurable (f l))
    (hG_meas : AEStronglyMeasurable G volume)
    (hG_bd : ∀ pq : Phase d × Phase d,
      |G pq| ≤ C * ‖binaryKernel P lam pq.1.1 pq.2.1 pq.1.2 pq.2.2‖)
    (hInt : Integrable (fun pq : Phase d × Phase d ↦ BallS(pq.1.1, rStar pq.1.1).indicator
      (fun q ↦ |f lam pq.1| * |f lamStar q| * ‖binaryKernel P lam pq.1.1 q.1 pq.1.2 q.2‖)
      pq.2)) : Integrable (fun pq : Phase d × Phase d ↦ BallS(pq.1.1, rStar pq.1.1).indicator
      (fun q ↦ G (pq.1, q) * f lam pq.1 * f lamStar q) pq.2) := by
  have hm2 : AEStronglyMeasurable (fun pq : Phase d × Phase d ↦ f lam pq.1) volume :=
    (hf_meas lam).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
  have hm3 : AEStronglyMeasurable (fun pq : Phase d × Phase d ↦ f lamStar pq.2) volume :=
    (hf_meas lamStar).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
  have hMeas : AEStronglyMeasurable (fun pq : Phase d × Phase d ↦
      BallS(pq.1.1, rStar pq.1.1).indicator (fun q ↦ G (pq.1, q) * f lam pq.1 * f lamStar q)
        pq.2) volume := aesm_ballS_indicator hrStar ((hG_meas.mul hm2).mul hm3)
    (fun pq hmem ↦ by rw [Set.indicator_of_mem hmem]; rfl)
    (fun pq hmem ↦ by rw [Set.indicator_of_notMem hmem])
  refine (hInt.const_mul C).mono' hMeas (Eventually.of_forall fun pq ↦ ?_)
  by_cases hmem : pq.2 ∈ BallS(pq.1.1, rStar pq.1.1)
  · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem, Real.norm_eq_abs, abs_mul, abs_mul]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hG_bd pq) (abs_nonneg _))
      (abs_nonneg _)).trans_eq (by ring)
  · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem, norm_zero, mul_zero]

private noncomputable def grazingM (P : SwarmParams d nSrc) (rStar : Vel d → ℝ)
    (f : Fin 2 → Phase d → ℝ) (ψ : Phase d → ℝ) (lam lamStar : Fin 2)
    (pq : Phase d × Phase d) : ℝ :=
  BallS(pq.1.1, rStar pq.1.1).indicator (fun q ↦ ⟪gradient (fun v ↦ ψ (pq.1.1, v)) pq.1.2,
    binaryKernel P lam pq.1.1 q.1 pq.1.2 q.2⟫ * f lam pq.1 * f lamStar q) pq.2

private noncomputable def grazingW (P : SwarmParams d nSrc) (rStar : Vel d → ℝ)
    (f : Fin 2 → Phase d → ℝ) (ψ : Phase d → ℝ) (lam lamStar : Fin 2) (ε : ℝ)
    (pq : Phase d × Phase d) : ℝ :=
  BallS(pq.1.1, rStar pq.1.1).indicator (fun q ↦ (1 / ε) *
    (ψ (pq.1.1, binaryPostVel P ε lam pq.1.1 q.1 pq.1.2 q.2) - ψ pq.1) *
    f lam pq.1 * f lamStar q) pq.2

private lemma grazing_term_tendsto_zero (P : SwarmParams d nSrc) (rStar : Vel d → ℝ)
    (f : Fin 2 → Phase d → ℝ) (ψ : Phase d → ℝ) (lam lamStar : Fin 2) {C₁ C₂ : ℝ}
    (hψ : ContDiff ℝ 2 ψ) (hC₁ : ∀ p : Phase d, ‖gradient (fun v ↦ ψ (p.1, v)) p.2‖ ≤ C₁)
    (hC₂ : ∀ p : Phase d, ‖fderiv ℝ (fun u ↦ fderiv ℝ (fun v ↦ ψ (p.1, v)) u) p.2‖ ≤ C₂)
    (hInt : Integrable (fun pq : Phase d × Phase d ↦ BallS(pq.1.1, rStar pq.1.1).indicator
      (fun q ↦ |f lam pq.1| * |f lamStar q| * ‖binaryKernel P lam pq.1.1 q.1 pq.1.2 q.2‖)
      pq.2)) (hMInt : Integrable (grazingM P rStar f ψ lam lamStar))
    (hWInt : ∀ ε : ℝ, 0 < ε → Integrable (grazingW P rStar f ψ lam lamStar ε)) :
    Tendsto (fun ε : ℝ ↦ ∫ pq : Phase d × Phase d,
      (grazingW P rStar f ψ lam lamStar ε pq - grazingM P rStar f ψ lam lamStar pq))
      (𝓝[>] 0) (𝓝 0) := by
  rw [show (𝓝 (0 : ℝ)) = 𝓝 (∫ _ : Phase d × Phase d, (0 : ℝ)) by simp]
  refine tendsto_integral_filter_of_dominated_convergence (fun pq ↦ 2 * C₁ *
      BallS(pq.1.1, rStar pq.1.1).indicator (fun q ↦ |f lam pq.1| * |f lamStar q| *
        ‖binaryKernel P lam pq.1.1 q.1 pq.1.2 q.2‖) pq.2)
    (by filter_upwards [self_mem_nhdsWithin] with ε hε
        exact (hWInt ε hε).aestronglyMeasurable.sub hMInt.aestronglyMeasurable)
    ?_ (hInt.const_mul (2 * C₁)) ?_
  · filter_upwards [self_mem_nhdsWithin] with ε hε; refine Eventually.of_forall fun pq ↦ ?_
    dsimp only [grazingW, grazingM]
    by_cases hmem : pq.2 ∈ BallS(pq.1.1, rStar pq.1.1)
    · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem, Set.indicator_of_mem hmem,
        Real.norm_eq_abs, binaryPostVel_def]
      let Fpq := binaryKernel P lam pq.1.1 pq.2.1 pq.1.2 pq.2.2
      have h1 := abs_slice_sub_le (hψ.of_le (by norm_num)) hC₁ pq.1 (ε • Fpq)
      have h2 := (abs_real_inner_le_norm (gradient (fun v ↦ ψ (pq.1.1, v)) pq.1.2)
        (ε • Fpq)).trans (mul_le_mul_of_nonneg_right (hC₁ pq.1) (norm_nonneg _))
      rw [norm_smul, Real.norm_of_nonneg hε.le] at h1 h2
      have hmvt : |ψ (pq.1.1, pq.1.2 + ε • Fpq) - ψ pq.1 -
          ⟪gradient (fun v ↦ ψ (pq.1.1, v)) pq.1.2, ε • Fpq⟫| ≤ 2 * C₁ * (ε * ‖Fpq‖) :=
        (abs_sub _ _).trans (by linarith)
      exact (abs_grazing_sub_le hε hmvt).trans_eq (by dsimp [Fpq]; field_simp [hε.ne'])
    · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem,
        Set.indicator_of_notMem hmem, sub_self, norm_zero, mul_zero]
  · refine Eventually.of_forall fun pq ↦ ?_
    by_cases hmem : pq.2 ∈ BallS(pq.1.1, rStar pq.1.1)
    · let Fpq := binaryKernel P lam pq.1.1 pq.2.1 pq.1.2 pq.2.2
      let K : ℝ := (C₂ / 2) * ‖Fpq‖ ^ 2 * |f lam pq.1| * |f lamStar pq.2|
      have h_abs : ∀ ε ∈ Set.Ioi (0 : ℝ),
          |grazingW P rStar f ψ lam lamStar ε pq - grazingM P rStar f ψ lam lamStar pq| ≤
            K * ε := fun ε hε ↦ by
        dsimp only [grazingW, grazingM]
        rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem, binaryPostVel_def]
        have htay := abs_taylor_vel_deg1_le (hψ.comp (contDiff_const.prodMk contDiff_id))
          (fun y ↦ hC₂ (pq.1.1, y)) pq.1.2 (ε • Fpq)
        rw [norm_smul, Real.norm_of_nonneg hε.le, mul_pow] at htay
        exact (abs_grazing_sub_le hε htay).trans_eq (by dsimp [K]; field_simp [hε.ne'])
      have hlim : Tendsto (fun ε : ℝ ↦ K * ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have h0 : Tendsto (fun ε : ℝ ↦ K * ε) (𝓝 (0 : ℝ)) (𝓝 (K * 0)) :=
          tendsto_const_nhds.mul tendsto_id
        rw [mul_zero] at h0; exact h0.mono_left nhdsWithin_le_nhds
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa only [neg_zero] using hlim.neg)
        hlim (by filter_upwards [self_mem_nhdsWithin] with ε hε; exact (abs_le.mp (h_abs ε hε)).1)
        (by filter_upwards [self_mem_nhdsWithin] with ε hε; exact (abs_le.mp (h_abs ε hε)).2)
    · simp only [grazingW, grazingM, Set.indicator_of_notMem hmem, sub_self, tendsto_const_nhds]

/-- Rigorous grazing-collision remainder convergence under global derivative bounds and
$L^1$ kernel integrability. -/
theorem tendsto_grazingRemainder_zero_of_bounds (P : SwarmParams d nSrc) (rStar : Vel d → ℝ)
    (f : Fin 2 → Phase d → ℝ) (ψ : Phase d → ℝ) (lam : Fin 2) {C₁ C₂ : ℝ}
    (hψ : ContDiff ℝ 2 ψ) (hrStar : Measurable rStar)
    (hf_meas : ∀ l : Fin 2, AEStronglyMeasurable (f l))
    (hC₁ : ∀ p : Phase d, ‖gradient (fun v ↦ ψ (p.1, v)) p.2‖ ≤ C₁)
    (hC₂ : ∀ p : Phase d, ‖fderiv ℝ (fun u ↦ fderiv ℝ (fun v ↦ ψ (p.1, v)) u) p.2‖ ≤ C₂)
    (hInt : ∀ lamStar : Fin 2, Integrable (fun pq : Phase d × Phase d ↦
      BallS(pq.1.1, rStar pq.1.1).indicator
        (fun q ↦ |f lam pq.1| * |f lamStar q| * ‖binaryKernel P lam pq.1.1 q.1 pq.1.2 q.2‖)
        pq.2)) :
    Tendsto (fun ε ↦ grazingRemainder P ε rStar f ψ lam) (𝓝[>] 0) (𝓝 0) := by
  have hKernMeas := measurable_binaryKernel P lam
  have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by norm_num)
  have hMInt : ∀ lamStar : Fin 2, Integrable (grazingM P rStar f ψ lam lamStar) := fun lS ↦ by
    have hgc : Continuous (fun p : Phase d ↦ gradient (fun v ↦ ψ (p.1, v)) p.2) := by
      rw [show (fun p : Phase d ↦ gradient (fun v ↦ ψ (p.1, v)) p.2) = fun p ↦
          (InnerProductSpace.toDual ℝ (Vel d)).symm ((fderiv ℝ ψ p).comp
            (ContinuousLinearMap.inr ℝ (Vel d) (Vel d))) from
          funext fun p ↦ by rw [gradient, fderiv_slice_right hψ1 p]]
      exact (InnerProductSpace.toDual ℝ (Vel d)).symm.continuous.comp
        ((hψ1.continuous_fderiv one_ne_zero).clm_comp_const _)
    have hg_am : AEStronglyMeasurable (fun pq : Phase d × Phase d ↦
        gradient (fun v ↦ ψ (pq.1.1, v)) pq.1.2) volume :=
      (hgc.comp continuous_fst).aestronglyMeasurable
    have hk_am : AEStronglyMeasurable
        (fun pq : Phase d × Phase d ↦ binaryKernel P lam pq.1.1 pq.2.1 pq.1.2 pq.2.2) volume :=
      hKernMeas.aestronglyMeasurable
    exact integrable_ballS_prod_mul P rStar f lam lS hrStar hf_meas
      (AEStronglyMeasurable.inner (𝕜 := ℝ) hg_am hk_am) (fun pq ↦ (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (hC₁ pq.1) (norm_nonneg _))) (hInt lS)
  have hDrift : ∀ lS : Fin 2, ∀ᵐ p : Phase d, f lam p ≠ 0 → IntegrableOn
      (fun q ↦ f lS q • binaryKernel P lam p.1 q.1 p.2 q.2) BallS(p.1, rStar p.1) := by
    intro lS; filter_upwards [(hInt lS).prod_right_ae] with p hp hfp
    have hPos : 0 < |f lam p| := abs_pos.mpr hfp
    have hsub : IntegrableOn (fun q ↦ |f lS q| * ‖binaryKernel P lam p.1 q.1 p.2 q.2‖)
        BallS(p.1, rStar p.1) := by
      rw [← integrable_indicator_iff (measurableSet_closedBall.prod MeasurableSet.univ)]
      refine (hp.const_mul |f lam p|⁻¹).congr (Eventually.of_forall fun q ↦ ?_)
      by_cases hmem : q ∈ BallS(p.1, rStar p.1)
      · simp only [Set.indicator_of_mem hmem]; field_simp [hPos.ne']
      · simp only [Set.indicator_of_notMem hmem, mul_zero]
    exact hsub.mono' ((hf_meas lS).restrict.smul (hKernMeas.comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
      (Eventually.of_forall fun q ↦ by rw [norm_smul, Real.norm_eq_abs])
  have hMF := meanFieldWeakCollisionOp_eq_iterated_ae P rStar lam hDrift fun lS ↦
    (hMInt lS).integral_prod_left.congr (Eventually.of_forall fun p ↦ by
      dsimp only [grazingM]
      exact integral_indicator (measurableSet_closedBall.prod MeasurableSet.univ))
  have hWInt : ∀ lamStar : Fin 2, ∀ ε : ℝ, 0 < ε →
      Integrable (grazingW P rStar f ψ lam lamStar ε) := fun lS ε hε ↦ by
    have hpost : Measurable (fun pq : Phase d × Phase d ↦
        (pq.1.1, binaryPostVel P ε lam pq.1.1 pq.2.1 pq.1.2 pq.2.2)) := by
      simp_rw [binaryPostVel_def]
      exact measurable_fst.fst.prodMk (measurable_fst.snd.add (hKernMeas.const_smul ε))
    have hm1 : Measurable (fun pq : Phase d × Phase d ↦ (1 / ε) *
        (ψ (pq.1.1, binaryPostVel P ε lam pq.1.1 pq.2.1 pq.1.2 pq.2.2) - ψ pq.1)) :=
      ((hψ.continuous.measurable.comp hpost).sub
        (hψ.continuous.measurable.comp measurable_fst)).const_mul (1 / ε)
    refine integrable_ballS_prod_mul P rStar f lam lS hrStar hf_meas hm1.aestronglyMeasurable
      (C := C₁) (fun pq ↦ ?_) (hInt lS)
    rw [binaryPostVel_def, abs_mul, abs_of_pos (one_div_pos.mpr hε)]
    have hmvt := abs_slice_sub_le hψ1 hC₁ pq.1 (ε • binaryKernel P lam pq.1.1 pq.2.1 pq.1.2 pq.2.2)
    rw [norm_smul, Real.norm_of_nonneg hε.le] at hmvt
    exact (mul_le_mul_of_nonneg_left hmvt (by positivity)).trans_eq (by field_simp [hε.ne'])
  have hsum : Tendsto (fun ε ↦ ∑ lamStar : Fin 2, ∫ pq : Phase d × Phase d,
      (grazingW P rStar f ψ lam lamStar ε pq - grazingM P rStar f ψ lam lamStar pq))
      (𝓝[>] 0) (𝓝 0) := by
    have h01 := (grazing_term_tendsto_zero P rStar f ψ lam 0 hψ hC₁ hC₂ (hInt 0) (hMInt 0)
      (hWInt 0)).add (grazing_term_tendsto_zero P rStar f ψ lam 1 hψ hC₁ hC₂ (hInt 1) (hMInt 1)
      (hWInt 1))
    rw [add_zero] at h01; simpa only [Fin.sum_univ_two] using h01
  refine hsum.congr' ?_; filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [grazingRemainder_def, povznerBoltzmannWeakOp_def, hMF, Fin.sum_univ_two, Fin.sum_univ_two]
  have hSplit (lS : Fin 2) : (1 / ε) * ∫ p, ∫ q in BallS(p.1, rStar p.1),
      (ψ (p.1, binaryPostVel P ε lam p.1 q.1 p.2 q.2) - ψ p) * f lam p * f lS q =
      ∫ pq : Phase d × Phase d, grazingW P rStar f ψ lam lS ε pq := by
    rw [← integral_const_mul, Measure.volume_eq_prod (Phase d) (Phase d),
      integral_prod _ (hWInt lS ε hε)]
    refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_); dsimp only
    rw [← integral_const_mul,
      ← integral_indicator (measurableSet_closedBall.prod MeasurableSet.univ)]
    refine integral_congr_ae (Eventually.of_forall fun q ↦ ?_); dsimp only [grazingW]
    by_cases hmem : q ∈ BallS(p.1, rStar p.1) <;> simp [hmem, mul_assoc]
  have hMSplit (lS : Fin 2) : (∫ p, ∫ q in BallS(p.1, rStar p.1),
      ⟪gradient (fun v ↦ ψ (p.1, v)) p.2, binaryKernel P lam p.1 q.1 p.2 q.2⟫ *
        f lam p * f lS q) = ∫ pq : Phase d × Phase d, grazingM P rStar f ψ lam lS pq := by
    rw [Measure.volume_eq_prod (Phase d) (Phase d), integral_prod _ (hMInt lS)]
    refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_); dsimp only [grazingM]
    exact (integral_indicator (measurableSet_closedBall.prod MeasurableSet.univ)).symm
  rw [mul_add, hSplit 0, hSplit 1, Fin.sum_univ_two, hMSplit 0, hMSplit 1, add_sub_add_comm,
    ← integral_sub (hWInt 0 ε hε) (hMInt 0), ← integral_sub (hWInt 1 ε hε) (hMInt 1)]

/-- Rigorous grazing-collision remainder convergence for compactly supported $C^2$ test
functions under $L^1$ kernel integrability. -/
theorem tendsto_grazingRemainder_zero (P : SwarmParams d nSrc) (rStar : Vel d → ℝ)
    (f : Fin 2 → Phase d → ℝ) (ψ : Phase d → ℝ) (lam : Fin 2)
    (hψ : ContDiff ℝ 2 ψ) (hsupp : HasCompactSupport ψ) (hrStar : Measurable rStar)
    (hf_meas : ∀ l : Fin 2, AEStronglyMeasurable (f l))
    (hInt : ∀ lamStar : Fin 2, Integrable (fun pq : Phase d × Phase d ↦
      BallS(pq.1.1, rStar pq.1.1).indicator
        (fun q ↦ |f lam pq.1| * |f lamStar q| * ‖binaryKernel P lam pq.1.1 q.1 pq.1.2 q.2‖)
        pq.2)) : Tendsto (fun ε ↦ grazingRemainder P ε rStar f ψ lam) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C₁, C₂, hC₁, hC₂⟩ := exists_slice_bounds_of_hasCompactSupport hψ hsupp
  exact tendsto_grazingRemainder_zero_of_bounds P rStar f ψ lam hψ hrStar hf_meas hC₁ hC₂ hInt

/-- Rigorous grazing-collision convergence of the scaled weak Povzner–Boltzmann operator to
the weak mean-field collision operator. -/
theorem tendsto_povznerBoltzmannWeakOp_grazing (P : SwarmParams d nSrc) (rStar : Vel d → ℝ)
    (f : Fin 2 → Phase d → ℝ) (ψ : Phase d → ℝ) (lam : Fin 2)
    (hψ : ContDiff ℝ 2 ψ) (hsupp : HasCompactSupport ψ) (hrStar : Measurable rStar)
    (hf_meas : ∀ l : Fin 2, AEStronglyMeasurable (f l))
    (hInt : ∀ lamStar : Fin 2, Integrable (fun pq : Phase d × Phase d ↦
      BallS(pq.1.1, rStar pq.1.1).indicator
        (fun q ↦ |f lam pq.1| * |f lamStar q| * ‖binaryKernel P lam pq.1.1 q.1 pq.1.2 q.2‖)
        pq.2)) : Tendsto (fun ε ↦ povznerBoltzmannWeakOp P ε (1 / ε) rStar f ψ lam) (𝓝[>] 0)
      (𝓝 (meanFieldWeakCollisionOp P rStar f ψ lam)) := by
  have hrem := tendsto_grazingRemainder_zero P rStar f ψ lam hψ hsupp hrStar hf_meas hInt
  simpa only [povznerBoltzmannWeakOp_grazing_split, add_zero] using tendsto_const_nhds.add hrem

/-- Corollary of `tendsto_povznerBoltzmannWeakOp_grazing` under $L^1 \cap L^2$ kernel
integrability. -/
theorem tendsto_povznerBoltzmannWeakOp_grazing_of_add_sq (P : SwarmParams d nSrc)
    (rStar : Vel d → ℝ) (f : Fin 2 → Phase d → ℝ) (ψ : Phase d → ℝ) (lam : Fin 2)
    (hψ : ContDiff ℝ 2 ψ) (hsupp : HasCompactSupport ψ) (hrStar : Measurable rStar)
    (hf_meas : ∀ l : Fin 2, AEStronglyMeasurable (f l))
    (hInt : ∀ lamStar : Fin 2, Integrable (fun pq : Phase d × Phase d ↦
      BallS(pq.1.1, rStar pq.1.1).indicator (fun q ↦ |f lam pq.1| * |f lamStar q| *
        (‖binaryKernel P lam pq.1.1 q.1 pq.1.2 q.2‖ +
          ‖binaryKernel P lam pq.1.1 q.1 pq.1.2 q.2‖ ^ 2)) pq.2)) :
    Tendsto (fun ε ↦ povznerBoltzmannWeakOp P ε (1 / ε) rStar f ψ lam) (𝓝[>] 0)
      (𝓝 (meanFieldWeakCollisionOp P rStar f ψ lam)) := by
  refine tendsto_povznerBoltzmannWeakOp_grazing P rStar f ψ lam hψ hsupp hrStar hf_meas
    fun lamStar ↦ (hInt lamStar).mono' ?_ (Eventually.of_forall fun pq ↦ ?_)
  · have hm1 : AEStronglyMeasurable (fun pq : Phase d × Phase d ↦ |f lam pq.1|) volume :=
      (hf_meas lam).norm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
    have hm2 : AEStronglyMeasurable (fun pq : Phase d × Phase d ↦ |f lamStar pq.2|) volume :=
      (hf_meas lamStar).norm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
    have hm3 : AEStronglyMeasurable (fun pq : Phase d × Phase d ↦
        ‖binaryKernel P lam pq.1.1 pq.2.1 pq.1.2 pq.2.2‖) volume :=
      (measurable_binaryKernel P lam).norm.aestronglyMeasurable
    exact aesm_ballS_indicator hrStar ((hm1.mul hm2).mul hm3)
      (fun pq hmem ↦ by rw [Set.indicator_of_mem hmem]; rfl)
      (fun pq hmem ↦ by rw [Set.indicator_of_notMem hmem])
  · by_cases hmem : pq.2 ∈ BallS(pq.1.1, rStar pq.1.1)
    · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem, Real.norm_of_nonneg (by positivity)]
      nlinarith [sq_nonneg ‖binaryKernel P lam pq.1.1 pq.2.1 pq.1.2 pq.2.2‖,
        mul_nonneg (abs_nonneg (f lam pq.1)) (abs_nonneg (f lamStar pq.2))]
    · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem, norm_zero]
end TaylorAndGrazing

/-! ### Velocity-space divergence integration by parts -/

section VelocityDivergenceIBP
variable {d nSrc : ℕ}

private lemma integral_pointwiseDiv_eq_zero_of_hasCompactSupport {Z : Vel d → Vel d}
    (hZ : ContDiff ℝ 1 Z) (hZcs : HasCompactSupport Z) :
    ∫ v, TauCeti.PDE.pointwiseDiv Z v = 0 := by
  have hint : Integrable (fderiv ℝ Z) volume :=
    (hZ.continuous_fderiv one_ne_zero).integrable_of_hasCompactSupport (hZcs.fderiv (𝕜 := ℝ))
  simpa [TauCeti.PDE.pointwiseDiv_apply, TauCeti.traceCLM_apply,
    TauCeti.integral_fderiv_eq_zero_of_hasCompactSupport hZ hZcs] using
    (TauCeti.traceCLM ℝ (Vel d)).integral_comp_comm hint

/-- Integration by parts in velocity space against a compactly supported $C^1$ test function. -/
theorem integral_inner_gradient_eq_neg_pointwiseDiv_of_hasCompactSupport {U : Vel d → Vel d}
    {φ : Vel d → ℝ} (hU : ContDiff ℝ 1 U) (hφ : ContDiff ℝ 1 φ) (hsupp : HasCompactSupport φ) :
    ∫ v, ⟪gradient φ v, U v⟫ = -∫ v, TauCeti.PDE.pointwiseDiv U v * φ v := by
  have h0 : ∫ v, TauCeti.PDE.pointwiseDiv (fun w ↦ φ w • U w) v = 0 :=
    integral_pointwiseDiv_eq_zero_of_hasCompactSupport (hφ.smul hU) hsupp.smul_right
  have hEq (v : Vel d) : TauCeti.PDE.pointwiseDiv (fun w ↦ φ w • U w) v =
      ⟪gradient φ v, U v⟫ + TauCeti.PDE.pointwiseDiv U v * φ v := by
    rw [TauCeti.PDE.pointwiseDiv_apply, TauCeti.PDE.pointwiseDiv_apply, TauCeti.trace_fderiv_smul
      (hφ.differentiable one_ne_zero v) (hU.differentiable one_ne_zero v), inner_gradient_left]
    ring
  have hGradCont : Continuous (gradient φ) := by
    rw [show gradient φ = fun v ↦ (InnerProductSpace.toDual ℝ (Vel d)).symm (fderiv ℝ φ v) from
      funext fun v ↦ (InnerProductSpace.toDual ℝ (Vel d)).injective (by simp)]
    exact (InnerProductSpace.toDual ℝ (Vel d)).symm.continuous.comp
      (hφ.continuous_fderiv one_ne_zero)
  have hInt1 : Integrable (fun v ↦ ⟪gradient φ v, U v⟫) :=
    (hGradCont.inner hU.continuous).integrable_of_hasCompactSupport
      ((hsupp.fderiv (𝕜 := ℝ)).mono' fun v hv ↦ subset_tsupport (fderiv ℝ φ)
        (Function.mem_support.mpr fun h0 ↦
          (Function.mem_support.mp hv) (by rw [inner_gradient_left, h0, zero_apply])))
  have hDivCont : Continuous (TauCeti.PDE.pointwiseDiv U) := by
    rw [show TauCeti.PDE.pointwiseDiv U = fun v ↦ TauCeti.traceCLM ℝ (Vel d) (fderiv ℝ U v) from
      funext fun v ↦ by rw [TauCeti.PDE.pointwiseDiv_apply, TauCeti.traceCLM_apply]]
    exact (TauCeti.traceCLM ℝ (Vel d)).continuous.comp (hU.continuous_fderiv one_ne_zero)
  have hInt2 : Integrable (fun v ↦ TauCeti.PDE.pointwiseDiv U v * φ v) :=
    (hDivCont.mul hφ.continuous).integrable_of_hasCompactSupport hsupp.mul_left
  simp_rw [hEq] at h0; rw [integral_add hInt1 hInt2] at h0; linarith

/-- Test-function version of velocity-space divergence integration by parts via
`TauCeti.HasWeakFDerivOn.integral_inner_gradient_eq_neg_integral_smul_trace`. -/
theorem integral_inner_gradient_eq_neg_pointwiseDiv_testFunction {U : Vel d → Vel d}
    (hU : ContDiff ℝ 1 U) (φ : 𝓓((⊤ : TopologicalSpace.Opens (Vel d)), ℝ)) :
    ∫ v, ⟪gradient (φ : Vel d → ℝ) v, U v⟫ =
      -∫ v, TauCeti.PDE.pointwiseDiv U v * (φ : Vel d → ℝ) v := by
  have hweak := TauCeti.hasWeakFDerivOn_of_differentiableOn (E := Vel d) (F := Vel d)
    (μ := volume) (Ω := (⊤ : TopologicalSpace.Opens (Vel d))) (u := U)
    ((hU.continuous_fderiv one_ne_zero).locallyIntegrable.locallyIntegrableOn _)
    fun v _ ↦ hU.differentiable one_ne_zero v
  rw [hweak.integral_inner_gradient_eq_neg_integral_smul_trace φ]
  congr 1; refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
  simp only [smul_eq_mul, mul_comm, TauCeti.PDE.pointwiseDiv_apply]

/-- Divergence integration by parts for `meanFieldWeakCollisionOp`. -/
theorem meanFieldWeakCollisionOp_eq_neg_div (P : SwarmParams d nSrc) (rStar : Vel d → ℝ)
    (f : Fin 2 → Phase d → ℝ) {ψ : Phase d → ℝ} (lam : Fin 2)
    (hψ : ContDiff ℝ 1 ψ) (hsupp : HasCompactSupport ψ)
    (hFlux : ∀ x, ContDiff ℝ 1 (fun v ↦ f lam (x, v) • meanFieldDrift P rStar f lam (x, v)))
    (hIntL : Integrable (fun p : Phase d ↦
      f lam p * ⟪gradient (fun v ↦ ψ (p.1, v)) p.2, meanFieldDrift P rStar f lam p⟫))
    (hIntR : Integrable (fun p : Phase d ↦ TauCeti.PDE.pointwiseDiv
      (fun v ↦ f lam (p.1, v) • meanFieldDrift P rStar f lam (p.1, v)) p.2 * ψ p)) :
    meanFieldWeakCollisionOp P rStar f ψ lam = -phaseSpaceInner (fun p ↦ TauCeti.PDE.pointwiseDiv
      (fun v ↦ f lam (p.1, v) • meanFieldDrift P rStar f lam (p.1, v)) p.2) ψ := by
  rw [meanFieldWeakCollisionOp_def, phaseSpaceInner_def, Measure.volume_eq_prod (Vel d) (Vel d),
    integral_prod _ hIntL, integral_prod _ hIntR, ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  have h1 := integral_inner_gradient_eq_neg_pointwiseDiv_of_hasCompactSupport (hFlux x)
    (φ := fun v ↦ ψ (x, v)) (hψ.comp (contDiff_const.prodMk contDiff_id))
    (HasCompactSupport.of_support_subset_isCompact (hsupp.isCompact.image continuous_snd)
      fun v hv ↦ ⟨(x, v), subset_tsupport ψ (Function.mem_support.mp hv), rfl⟩)
  simp only [real_inner_smul_right] at h1; exact h1
end VelocityDivergenceIBP

/-! ### Mean-field PDE solutions, total density equation, mass conservation, and alignment -/

section MeanFieldPDE
variable {d nSrc : ℕ}

section Predicates
variable (P : SwarmParams d nSrc) (rStar : ℝ → Vel d → ℝ) (πFL πLF : ℝ → Phase d → ℝ)
  (f : ℝ → Fin 2 → Phase d → ℝ)

/-- Weak solution predicate for the mean-field kinetic swarming equation. -/
def IsMeanFieldWeakSolution (ψ : Phase d → ℝ) : Prop :=
  ∀ lam t, phaseSpaceInner (fun p ↦ deriv (fun s ↦ f s lam p) t +
    fderiv ℝ (fun y ↦ f t lam (y, p.2)) p.1 p.2 - transitionOp (πFL t) (πLF t) (f t) lam p) ψ =
    meanFieldWeakCollisionOp P (rStar t) (f t) ψ lam
/-- Unfolding characterization for `IsMeanFieldWeakSolution`. -/
theorem isMeanFieldWeakSolution_def (ψ : Phase d → ℝ) :
    IsMeanFieldWeakSolution P rStar πFL πLF f ψ ↔ ∀ lam t, phaseSpaceInner
      (fun p ↦ deriv (fun s ↦ f s lam p) t + fderiv ℝ (fun y ↦ f t lam (y, p.2)) p.1 p.2 -
        transitionOp (πFL t) (πLF t) (f t) lam p) ψ =
      meanFieldWeakCollisionOp P (rStar t) (f t) ψ lam := by rfl

/-- Strong solution predicate for the mean-field kinetic swarming equation. -/
def IsMeanFieldSolution : Prop :=
  ∀ lam t x v, HasDerivAt (fun s ↦ f s lam (x, v)) (-(fderiv ℝ (fun y ↦ f t lam (y, v)) x v) +
    transitionOp (πFL t) (πLF t) (f t) lam (x, v) - TauCeti.PDE.pointwiseDiv
      (fun u ↦ f t lam (x, u) • meanFieldDrift P (rStar t) (f t) lam (x, u)) v) t
/-- Unfolding characterization for `IsMeanFieldSolution`. -/
theorem isMeanFieldSolution_def : IsMeanFieldSolution P rStar πFL πLF f ↔
    ∀ lam t x v, HasDerivAt (fun s ↦ f s lam (x, v)) (-(fderiv ℝ (fun y ↦ f t lam (y, v)) x v) +
      transitionOp (πFL t) (πLF t) (f t) lam (x, v) - TauCeti.PDE.pointwiseDiv
        (fun u ↦ f t lam (x, u) • meanFieldDrift P (rStar t) (f t) lam (x, u)) v) t := by rfl

/-- Strong solution predicate for the total-density mean-field PDE. -/
def IsTotalDensityMeanFieldSolution : Prop :=
  ∀ t x v, HasDerivAt (fun s ↦ totalDensity (f s) (x, v))
    (-(fderiv ℝ (fun y ↦ totalDensity (f t) (y, v)) x v) - TauCeti.PDE.pointwiseDiv
      (fun u ↦ ∑ lam : Fin 2, f t lam (x, u) • ∫ q in BallS(x, rStar t x),
        totalDensity (f t) q • binaryKernel P lam x q.1 u q.2) v) t
/-- Unfolding characterization for `IsTotalDensityMeanFieldSolution`. -/
theorem isTotalDensityMeanFieldSolution_def : IsTotalDensityMeanFieldSolution P rStar f ↔
    ∀ t x v, HasDerivAt (fun s ↦ totalDensity (f s) (x, v))
      (-(fderiv ℝ (fun y ↦ totalDensity (f t) (y, v)) x v) - TauCeti.PDE.pointwiseDiv
        (fun u ↦ ∑ lam : Fin 2, f t lam (x, u) • ∫ q in BallS(x, rStar t x),
          totalDensity (f t) q • binaryKernel P lam x q.1 u q.2) v) t := by rfl

/-- Strong solution predicate for the pure-alignment kinetic PDE without transport or label
switching. -/
def IsPureAlignmentMeanFieldSolution (rStar : ℝ → Vel d → ℝ) (f : ℝ → Phase d → ℝ) : Prop :=
  ∀ t x v, HasDerivAt (fun s ↦ f s (x, v)) (-TauCeti.PDE.pointwiseDiv
    (fun u ↦ f t (x, u) • ∫ q in BallS(x, rStar t x), f t q • (q.2 - u)) v) t
/-- Unfolding characterization for `IsPureAlignmentMeanFieldSolution`. -/
theorem isPureAlignmentMeanFieldSolution_def (rStar : ℝ → Vel d → ℝ) (f : ℝ → Phase d → ℝ) :
    IsPureAlignmentMeanFieldSolution rStar f ↔ ∀ t x v, HasDerivAt (fun s ↦ f s (x, v))
      (-TauCeti.PDE.pointwiseDiv (fun u ↦ f t (x, u) •
        ∫ q in BallS(x, rStar t x), f t q • (q.2 - u)) v) t := by rfl

alias isMeanFieldWeakSolution_iff := isMeanFieldWeakSolution_def
alias isMeanFieldSolution_iff := isMeanFieldSolution_def
alias isTotalDensityMeanFieldSolution_iff := isTotalDensityMeanFieldSolution_def
alias isPureAlignmentMeanFieldSolution_iff := isPureAlignmentMeanFieldSolution_def
end Predicates

/-- Strong mean-field solutions are weak mean-field solutions against compactly supported $C^1$
test functions. -/
theorem isMeanFieldWeakSolution_of_isMeanFieldSolution (P : SwarmParams d nSrc)
    (rStar : ℝ → Vel d → ℝ) (πFL πLF : ℝ → Phase d → ℝ) (f : ℝ → Fin 2 → Phase d → ℝ)
    (hSol : IsMeanFieldSolution P rStar πFL πLF f) {ψ : Phase d → ℝ}
    (hψ : ContDiff ℝ 1 ψ) (hsupp : HasCompactSupport ψ)
    (hFlux : ∀ t lam x, ContDiff ℝ 1
      (fun v ↦ f t lam (x, v) • meanFieldDrift P (rStar t) (f t) lam (x, v)))
    (hIntL : ∀ t lam, Integrable (fun p : Phase d ↦
      f t lam p * ⟪gradient (fun v ↦ ψ (p.1, v)) p.2, meanFieldDrift P (rStar t) (f t) lam p⟫))
    (hIntR : ∀ t lam, Integrable (fun p : Phase d ↦ TauCeti.PDE.pointwiseDiv
      (fun v ↦ f t lam (p.1, v) • meanFieldDrift P (rStar t) (f t) lam (p.1, v)) p.2 * ψ p)) :
    IsMeanFieldWeakSolution P rStar πFL πLF f ψ := by
  intro lam t
  have hpt : (fun p : Phase d ↦ deriv (fun s ↦ f s lam p) t +
      fderiv ℝ (fun y ↦ f t lam (y, p.2)) p.1 p.2 - transitionOp (πFL t) (πLF t) (f t) lam p) =
      -(fun p : Phase d ↦ TauCeti.PDE.pointwiseDiv (fun v ↦
        f t lam (p.1, v) • meanFieldDrift P (rStar t) (f t) lam (p.1, v)) p.2) := funext fun p ↦ by
    have hd := (hSol lam t p.1 p.2).deriv; dsimp only [Pi.neg_apply]; linarith
  rw [hpt, phaseSpaceInner_neg_left, ← meanFieldWeakCollisionOp_eq_neg_div P (rStar t) (f t) lam
    hψ hsupp (hFlux t lam) (hIntL t lam) (hIntR t lam)]

/-- Summing the strong mean-field system over both labels cancels the transition operator and
yields the total-density PDE. -/
theorem isTotalDensityMeanFieldSolution_of_isMeanFieldSolution (P : SwarmParams d nSrc)
    (rStar : ℝ → Vel d → ℝ) (πFL πLF : ℝ → Phase d → ℝ) (f : ℝ → Fin 2 → Phase d → ℝ)
    (hSol : IsMeanFieldSolution P rStar πFL πLF f)
    (hxDiff : ∀ t lam x v, DifferentiableAt ℝ (fun y ↦ f t lam (y, v)) x)
    (hvDiff : ∀ t lam x v, DifferentiableAt ℝ
      (fun u ↦ f t lam (x, u) • meanFieldDrift P (rStar t) (f t) lam (x, u)) v)
    (hDriftInt : ∀ t lam x u lamStar, IntegrableOn
      (fun q ↦ f t lamStar q • binaryKernel P lam x q.1 u q.2) BallS(x, rStar t x)) :
    IsTotalDensityMeanFieldSolution P rStar f := by
  intro t x v
  have hsum : HasDerivAt (fun s ↦ totalDensity (f s) (x, v)) _ t :=
    ((hSol 0 t x v).add (hSol 1 t x v)).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by simp only [Pi.add_apply, totalDensity_apply])
  have hx : fderiv ℝ (fun y ↦ totalDensity (f t) (y, v)) x =
      fderiv ℝ (fun y ↦ f t 0 (y, v)) x + fderiv ℝ (fun y ↦ f t 1 (y, v)) x := by
    simp_rw [totalDensity_apply]; exact fderiv_fun_add (hxDiff t 0 x v) (hxDiff t 1 x v)
  have hsumF : (fun u ↦ f t 0 (x, u) • meanFieldDrift P (rStar t) (f t) 0 (x, u)) +
      (fun u ↦ f t 1 (x, u) • meanFieldDrift P (rStar t) (f t) 1 (x, u)) = fun u ↦ ∑ lam : Fin 2,
        f t lam (x, u) • ∫ q in BallS(x, rStar t x), totalDensity (f t) q •
          binaryKernel P lam x q.1 u q.2 := funext fun u ↦ by
    simp only [Pi.add_apply, Fin.sum_univ_two,
      meanFieldDrift_eq_totalDensity P (rStar t) _ (x, u) (hDriftInt t _ x u)]
  have hv : TauCeti.PDE.pointwiseDiv (fun u ↦ f t 0 (x, u) • meanFieldDrift P (rStar t) (f t) 0
        (x, u)) v + TauCeti.PDE.pointwiseDiv (fun u ↦ f t 1 (x, u) • meanFieldDrift P (rStar t)
        (f t) 1 (x, u)) v = TauCeti.PDE.pointwiseDiv (fun u ↦ ∑ lam : Fin 2, f t lam (x, u) •
        ∫ q in BallS(x, rStar t x), totalDensity (f t) q • binaryKernel P lam x q.1 u q.2) v := by
    rw [TauCeti.PDE.pointwiseDiv_apply, TauCeti.PDE.pointwiseDiv_apply,
      TauCeti.PDE.pointwiseDiv_apply, ← map_add, ← ContinuousLinearMap.toLinearMap_add,
      ← fderiv_add (hvDiff t 0 x v) (hvDiff t 1 x v), hsumF]
  refine hsum.congr_deriv ?_; rw [hx, add_apply, ← hv]
  linarith [transitionOp_zero_add_one (πFL t) (πLF t) (f t) (x, v)]

private lemma integrable_and_integral_fderiv_fst_eq_zero {g : Phase d → ℝ}
    (hg : ContDiff ℝ 1 g) (hsupp : HasCompactSupport g) :
    Integrable (fun p : Phase d ↦ fderiv ℝ (fun y ↦ g (y, p.2)) p.1 p.2) ∧
      ∫ p : Phase d, fderiv ℝ (fun y ↦ g (y, p.2)) p.1 p.2 = 0 := by
  have hint : Integrable (fun p : Phase d ↦ fderiv ℝ (fun y ↦ g (y, p.2)) p.1 p.2) := by
    rw [show (fun p : Phase d ↦ fderiv ℝ (fun y ↦ g (y, p.2)) p.1 p.2) =
        fun p : Phase d ↦ fderiv ℝ g p (p.2, 0) from funext fun p ↦ by
      have hp : HasFDerivAt (fun y : Vel d ↦ (y, p.2)) ((ContinuousLinearMap.id ℝ _).prod 0) p.1 :=
        (hasFDerivAt_id (𝕜 := ℝ) p.1).prodMk (hasFDerivAt_const (𝕜 := ℝ) p.2 p.1)
      change (fderiv ℝ (g ∘ fun y ↦ (y, p.2)) p.1) p.2 = (fderiv ℝ g p) (p.2, 0)
      rw [((hg.differentiable one_ne_zero p).hasFDerivAt.comp p.1 hp).fderiv]; simp]
    exact ((hg.continuous_fderiv one_ne_zero).clm_apply (continuous_snd.prodMk
      continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hsupp fun p hp ↦ by
        by_contra hn
        exact (Function.mem_support.mp hp) (by rw [fderiv_of_notMem_tsupport ℝ hn, zero_apply]))
  refine ⟨hint, ?_⟩
  rw [Measure.volume_eq_prod (Vel d) (Vel d)] at hint ⊢; rw [integral_prod_symm _ hint]
  exact integral_eq_zero_of_ae (Eventually.of_forall fun v ↦
    TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport
      (hg.comp (contDiff_id.prodMk contDiff_const)) (HasCompactSupport.of_support_subset_isCompact
        (hsupp.image continuous_fst) fun y hy ↦
          ⟨(y, v), subset_tsupport g (Function.mem_support.mp hy), rfl⟩) v)

/-- Total mass conservation at time `t` along strong solutions of the mean-field kinetic
equation. -/
theorem hasDerivAt_totalMass_eq_zero_of_meanField (P : SwarmParams d nSrc) (rStar : ℝ → Vel d → ℝ)
    (πFL πLF : ℝ → Phase d → ℝ) (f : ℝ → Fin 2 → Phase d → ℝ)
    (hSol : IsMeanFieldSolution P rStar πFL πLF f) (t : ℝ) (hC1 : ∀ lam, ContDiff ℝ 1 (f t lam))
    (hSupp : ∀ lam, HasCompactSupport (f t lam))
    (hFluxC1 : ∀ lam x, ContDiff ℝ 1
      (fun u ↦ f t lam (x, u) • meanFieldDrift P (rStar t) (f t) lam (x, u)))
    (hFluxInt : ∀ lam, Integrable (fun p : Phase d ↦ TauCeti.PDE.pointwiseDiv
      (fun u ↦ f t lam (p.1, u) • meanFieldDrift P (rStar t) (f t) lam (p.1, u)) p.2))
    (hMeas : ∀ lam, ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (f s lam))
    (hTransInt : ∀ lam, Integrable (transitionOp (πFL t) (πLF t) (f t) lam))
    (hBound : ∀ lam, ∃ (s₀ : Set ℝ) (bound : Phase d → ℝ), s₀ ∈ 𝓝 t ∧ Integrable bound ∧
      ∀ s ∈ s₀, ∀ p, ‖-(fderiv ℝ (fun y ↦ f s lam (y, p.2)) p.1 p.2) +
        transitionOp (πFL s) (πLF s) (f s) lam p - TauCeti.PDE.pointwiseDiv
          (fun u ↦ f s lam (p.1, u) • meanFieldDrift P (rStar s) (f s) lam (p.1, u)) p.2‖ ≤
        bound p) : HasDerivAt (fun s ↦ labelMass (f s) 0 + labelMass (f s) 1) 0 t := by
  have hMass : ∀ lam : Fin 2, HasDerivAt (fun s ↦ labelMass (f s) lam)
      (∫ p, transitionOp (πFL t) (πLF t) (f t) lam p) t := fun lam ↦ by
    obtain ⟨s₀, bound, hs₀, hboundInt, hboundLe⟩ := hBound lam
    obtain ⟨hFdInt, hFd0⟩ := integrable_and_integral_fderiv_fst_eq_zero (hC1 lam) (hSupp lam)
    have hDiv0 : ∫ p : Phase d, TauCeti.PDE.pointwiseDiv (fun u ↦
        f t lam (p.1, u) • meanFieldDrift P (rStar t) (f t) lam (p.1, u)) p.2 = 0 := by
      rw [Measure.volume_eq_prod (Vel d) (Vel d), integral_prod _ (hFluxInt lam)]
      exact integral_eq_zero_of_ae (Eventually.of_forall fun x ↦
        integral_pointwiseDiv_eq_zero_of_hasCompactSupport (hFluxC1 lam x)
          (HasCompactSupport.of_support_subset_isCompact ((hSupp lam).isCompact.image
            continuous_snd) fun u hu ↦ ⟨(x, u), subset_tsupport (f t lam)
              (Function.mem_support.mpr fun h0 ↦ (Function.mem_support.mp hu) (by simp [h0])),
              rfl⟩))
    have hsumI : ∫ p, (-(fderiv ℝ (fun y ↦ f t lam (y, p.2)) p.1 p.2) +
        transitionOp (πFL t) (πLF t) (f t) lam p - TauCeti.PDE.pointwiseDiv
          (fun u ↦ f t lam (p.1, u) • meanFieldDrift P (rStar t) (f t) lam (p.1, u)) p.2) =
        ∫ p, transitionOp (πFL t) (πLF t) (f t) lam p := by
      have h1 := integral_sub (hFdInt.neg.add (hTransInt lam)) (hFluxInt lam)
      have h2 := integral_add hFdInt.neg (hTransInt lam)
      simp only [Pi.add_apply, Pi.neg_apply] at h1 h2
      rw [h1, h2, integral_neg, hFd0, hDiv0, neg_zero, zero_add, sub_zero]
    rw [← hsumI]
    simpa only [labelMass_def] using (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs₀
      (hMeas lam) ((hC1 lam).continuous.integrable_of_hasCompactSupport (hSupp lam))
      ((hFdInt.neg.add (hTransInt lam)).sub (hFluxInt lam)).aestronglyMeasurable
      (Eventually.of_forall fun p s hs ↦ hboundLe s hs p) hboundInt
      (Eventually.of_forall fun p s _ ↦ hSol lam s p.1 p.2)).2
  have hsum := (hMass 0).add (hMass 1); rwa [integral_transitionOp_zero_add_one] at hsum

/-- Global total mass conservation along strong solutions of the mean-field kinetic equation. -/
theorem totalMass_eq_init_of_meanField (P : SwarmParams d nSrc) (rStar : ℝ → Vel d → ℝ)
    (πFL πLF : ℝ → Phase d → ℝ) (f : ℝ → Fin 2 → Phase d → ℝ)
    (hSol : IsMeanFieldSolution P rStar πFL πLF f) (hC1 : ∀ t lam, ContDiff ℝ 1 (f t lam))
    (hSupp : ∀ t lam, HasCompactSupport (f t lam)) (hFluxC1 : ∀ t lam x, ContDiff ℝ 1
      (fun u ↦ f t lam (x, u) • meanFieldDrift P (rStar t) (f t) lam (x, u)))
    (hFluxInt : ∀ t lam, Integrable (fun p : Phase d ↦ TauCeti.PDE.pointwiseDiv
      (fun u ↦ f t lam (p.1, u) • meanFieldDrift P (rStar t) (f t) lam (p.1, u)) p.2))
    (hMeas : ∀ t lam, ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (f s lam))
    (hTransInt : ∀ t lam, Integrable (transitionOp (πFL t) (πLF t) (f t) lam))
    (hBound : ∀ t lam, ∃ (s₀ : Set ℝ) (bound : Phase d → ℝ), s₀ ∈ 𝓝 t ∧ Integrable bound ∧
      ∀ s ∈ s₀, ∀ p, ‖-(fderiv ℝ (fun y ↦ f s lam (y, p.2)) p.1 p.2) +
        transitionOp (πFL s) (πLF s) (f s) lam p - TauCeti.PDE.pointwiseDiv
          (fun u ↦ f s lam (p.1, u) • meanFieldDrift P (rStar s) (f s) lam (p.1, u)) p.2‖ ≤
        bound p) (t : ℝ) :
    labelMass (f t) 0 + labelMass (f t) 1 = labelMass (f 0) 0 + labelMass (f 0) 1 := by
  have hd : ∀ s, HasDerivAt (fun u ↦ labelMass (f u) 0 + labelMass (f u) 1) 0 s := fun s ↦
    hasDerivAt_totalMass_eq_zero_of_meanField P rStar πFL πLF f hSol s (hC1 s) (hSupp s)
      (hFluxC1 s) (hFluxInt s) (hMeas s) (hTransInt s) (hBound s)
  exact is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt) (fun s ↦ (hd s).deriv) t 0

/-- Specialization of a strong mean-field solution with pure alignment (`cRep = cAtt = 0`,
`cAli = 1`), no spatial transport, no label switching, and single active follower label to the
pure-alignment kinetic equation. -/
theorem isPureAlignmentMeanField_of_isMeanFieldSolution (P : SwarmParams d nSrc)
    (rStar : ℝ → Vel d → ℝ) (πFL πLF : ℝ → Phase d → ℝ) (f : ℝ → Fin 2 → Phase d → ℝ)
    (hSol : IsMeanFieldSolution P rStar πFL πLF f)
    (hcRep : P.cRep = 0) (hcAtt : P.cAtt = 0) (hcAli : P.cAli = 1) (hSingle : ∀ t q, f t 1 q = 0)
    (hHomog : ∀ t x v, fderiv ℝ (fun y ↦ f t 0 (y, v)) x v = 0)
    (hTrans : ∀ t x v, transitionOp (πFL t) (πLF t) (f t) 0 (x, v) = 0) :
    IsPureAlignmentMeanFieldSolution rStar (fun t p ↦ f t 0 p) := by
  intro t x v; have h0 := hSol 0 t x v
  have hKern : ∀ xStar u vStar : Vel d, binaryKernel P 0 x xStar u vStar = vStar - u :=
    fun _ _ _ ↦ by
      rw [binaryKernel_zero, repulsionForce_def, hcRep, alignmentForce_def, hcAli,
        attractionForce_def, hcAtt]; simp
  have hDrift : ∀ u : Vel d, meanFieldDrift P (rStar t) (f t) 0 (x, u) =
      ∫ q in BallS(x, rStar t x), f t 0 q • (q.2 - u) := fun u ↦ by
    rw [meanFieldDrift_def, Fin.sum_univ_two]; simp_rw [hKern, hSingle t]; simp
  simp_rw [hDrift, hHomog t x v, hTrans t x v, neg_zero, zero_add, zero_sub] at h0; exact h0
end MeanFieldPDE

/-! ### Non-vacuity witnesses -/

section Witnesses

/-- Concrete nonzero spatially-inhomogeneous free-transport witness of `IsMeanFieldSolution` for
zero-force parameters and symmetric detailed-balance transition rates `πFL = πLF = 1`. -/
theorem isMeanFieldSolution_freeTransport_witness {d nSrc : ℕ} (rStar : ℝ → Vel d → ℝ) :
    let P0 : SwarmParams d nSrc :=
      { cRep := 0, cAli := 0, cAtt := 0, cV := 0, s := 0, cSrc := 0, cCtr := 0,
        rBar := 1, rUnder := 1, eps := 1, sources := fun _ ↦ 0, xCenter := 0 }
    let f : ℝ → Fin 2 → Phase d → ℝ := fun t _ p ↦ Real.exp (-‖p.1 - t • p.2‖ ^ 2 - ‖p.2‖ ^ 2)
    IsMeanFieldSolution P0 rStar (fun _ _ ↦ 1) (fun _ _ ↦ 1) f ∧
      ∀ lam t, f t lam (0, 0) = 1 := by
  intro P0 f; refine ⟨fun lam t x v ↦ ?_, fun _ _ ↦ by simp [f]⟩
  have hKern : ∀ x' xStar v' vStar : Vel d, binaryKernel P0 lam x' xStar v' vStar = 0 :=
    fun _ _ _ _ ↦ by fin_cases lam <;> simp [P0, repulsionForce_def, alignmentForce_def,
      attractionForce_def, sourceForce_def, centreForce_def, selfPropulsion_def]
  have hDiv : TauCeti.PDE.pointwiseDiv (fun u ↦
      f t lam (x, u) • meanFieldDrift P0 (rStar t) (f t) lam (x, u)) v = 0 := by
    simp_rw [show ∀ u, meanFieldDrift P0 (rStar t) (f t) lam (x, u) = 0 from fun u ↦ by
      simp [meanFieldDrift_def, hKern], smul_zero]; exact TauCeti.PDE.pointwiseDiv_zero v
  have hTrans : transitionOp (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ)) (f t) lam (x, v) = 0 := by
    fin_cases lam <;> simp [f]
  have hfx : fderiv ℝ (fun y ↦ f t lam (y, v)) x v = (-2 * ⟪x - t • v, v⟫) * f t lam (x, v) := by
    have hnorm : HasFDerivAt (fun y : Vel d ↦ -‖y - t • v‖ ^ 2 - ‖v‖ ^ 2)
        ((-2 : ℝ) • innerSL ℝ (x - t • v)) x := by
      refine ((((hasStrictFDerivAt_norm_sq (x - t • v)).hasFDerivAt.comp x
        ((hasFDerivAt_id x).sub_const (t • v))).neg).sub_const (‖v‖ ^ 2)).congr_fderiv
        (ContinuousLinearMap.ext fun h ↦ by simp [innerSL_apply_apply])
    rw [hnorm.exp.fderiv]; simp only [smul_apply, smul_eq_mul, innerSL_apply_apply, f]; ring
  have hdt : HasDerivAt (fun s ↦ f s lam (x, v)) ((2 * ⟪x - t • v, v⟫) * f t lam (x, v)) t := by
    have hnsq : HasDerivAt (fun s : ℝ ↦ -‖x - s • v‖ ^ 2 - ‖v‖ ^ 2) (2 * ⟪x - t • v, v⟫) t := by
      refine ((((hasStrictFDerivAt_norm_sq (x - t • v)).hasFDerivAt.comp_hasDerivAt t
        (by simpa using ((hasDerivAt_id t).smul_const v).const_sub x)).neg).sub_const
        (‖v‖ ^ 2)).congr_deriv ?_
      simp only [smul_apply, nsmul_eq_mul, innerSL_apply_apply, inner_neg_right, real_inner_comm]
      ring
    exact hnsq.exp.congr_deriv (by simp only [f]; ring)
  rw [hfx, hTrans, hDiv, add_zero, sub_zero]; exact hdt.congr_deriv (by ring)

private lemma integrable_closedBall_inv_norm_sub_four :
    let B₁ : Set (Vel 2) := Metric.closedBall 0 1
    let K : Set (Phase 2 × Phase 2) := (B₁ ×ˢ B₁) ×ˢ (B₁ ×ˢ B₁)
    Integrable (K.indicator (fun p : Phase 2 × Phase 2 ↦ ‖p.2.1 - p.1.1‖⁻¹)) := by
  intro B₁ K
  have hBm : MeasurableSet (B₁ ×ˢ B₁) := measurableSet_closedBall.prod measurableSet_closedBall
  have hg_m : Measurable (K.indicator (fun p : Phase 2 × Phase 2 ↦ ‖p.2.1 - p.1.1‖⁻¹)) :=
    ((continuous_norm.measurable.comp (measurable_snd.fst.sub measurable_fst.fst)).inv).indicator
      (hBm.prod hBm)
  let C : ℝ := 2 * volume.real (Metric.ball (0 : Vel 2) 1) * Metric.diam B₁
  have hBall : ∀ x : Vel 2, (∫⁻ xStar : Vel 2, ‖(B₁ ×ˢ B₁).indicator
      (fun p ↦ ‖p.2 - p.1‖⁻¹) (x, xStar)‖ₑ) ≤ B₁.indicator (fun _ ↦ ENNReal.ofReal C) x := by
    intro x; by_cases hx : x ∈ B₁
    · rw [Set.indicator_of_mem hx]
      have hle : (∫⁻ y : Vel 2, ‖(B₁ ×ˢ B₁).indicator (fun p ↦ ‖p.2 - p.1‖⁻¹) (x, y)‖ₑ) ≤
          ∫⁻ y in B₁, ‖x - y‖ₑ ^ (1 - (Module.finrank ℝ (Vel 2) : ℝ)) := by
        rw [← lintegral_indicator measurableSet_closedBall]; refine lintegral_mono fun y ↦ ?_
        by_cases hy : y ∈ B₁
        · by_cases hneq : x = y
          · subst hneq
            rw [Set.indicator_of_mem (Set.mk_mem_prod hx hy), sub_self, norm_zero, inv_zero,
              eNorm_zero]
            exact zero_le
          · have hp : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hneq)
            rw [Set.indicator_of_mem (⟨hx, hy⟩ : (x, y) ∈ B₁ ×ˢ B₁), Set.indicator_of_mem hy,
              Real.eNorm_eq_ofReal_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
              norm_sub_rev, finrank_euclideanSpace_fin]
            norm_num; rw [← Real.rpow_neg_one, ← ENNReal.ofReal_rpow_of_pos hp, ofReal_norm]
        · simp [hy]
      exact hle.trans (by simpa [C, finrank_euclideanSpace_fin] using
        TauCeti.lintegral_enorm_sub_rpow_le_of_mem (mu := volume) Metric.isBounded_closedBall hx)
    · simp [Set.indicator_of_notMem, hx]
  refine ⟨hg_m.aestronglyMeasurable, lt_of_le_of_lt ?_ (ENNReal.mul_lt_top
    (((isCompact_closedBall (0 : Vel 2) 1).prod (isCompact_closedBall (0 : Vel 2) 1)).measure_lt_top
      (μ := (volume : Measure (Phase 2))))
    (ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := C))
      (measure_closedBall_lt_top (μ := (volume : Measure (Vel 2))) (x := 0) (r := 1))))⟩
  rw [Measure.volume_eq_prod (Phase 2) (Phase 2), lintegral_prod _ hg_m.eNorm.aemeasurable]
  calc ∫⁻ p : Phase 2, ∫⁻ q : Phase 2, ‖K.indicator (fun p ↦ ‖p.2.1 - p.1.1‖⁻¹) (p, q)‖ₑ
      ≤ ∫⁻ p : Phase 2, (B₁ ×ˢ B₁).indicator (fun _ ↦ ENNReal.ofReal C * volume B₁) p := by
        refine lintegral_mono fun p ↦ ?_
        by_cases hp : p ∈ B₁ ×ˢ B₁
        · have hgp : AEMeasurable (fun q : Phase 2 ↦
              ‖K.indicator (fun p ↦ ‖p.2.1 - p.1.1‖⁻¹) (p, q)‖ₑ) volume :=
            (hg_m.comp (measurable_const.prodMk measurable_id)).eNorm.aemeasurable
          rw [Set.indicator_of_mem hp, Measure.volume_eq_prod (Vel 2) (Vel 2), lintegral_prod _ hgp]
          have hinner (x₂ : Vel 2) :
              (∫⁻ v₂ : Vel 2, ‖K.indicator (fun p ↦ ‖p.2.1 - p.1.1‖⁻¹) (p, (x₂, v₂))‖ₑ) =
              ‖(B₁ ×ˢ B₁).indicator (fun r ↦ ‖r.2 - r.1‖⁻¹) (p.1, x₂)‖ₑ * volume B₁ := by
            rw [show (fun v₂ : Vel 2 ↦ ‖K.indicator (fun p ↦ ‖p.2.1 - p.1.1‖⁻¹) (p, (x₂, v₂))‖ₑ) =
                B₁.indicator (fun _ ↦ ‖(B₁ ×ˢ B₁).indicator (fun r ↦ ‖r.2 - r.1‖⁻¹)
                  (p.1, x₂)‖ₑ) from funext fun v₂ ↦ by
                by_cases hx₂ : x₂ ∈ B₁ <;> by_cases hv₂ : v₂ ∈ B₁ <;>
                  simp [K, hp, hp.1, hx₂, hv₂],
              lintegral_indicator measurableSet_closedBall, setLIntegral_const]
          simp_rw [hinner]
          have hr_meas : Measurable (fun x : Vel 2 ↦
              ‖(B₁ ×ˢ B₁).indicator (fun r ↦ ‖r.2 - r.1‖⁻¹) (p.1, x)‖ₑ) :=
            ((((continuous_norm.measurable.comp
              (measurable_snd.sub measurable_fst)).inv).indicator hBm).comp
              (measurable_const.prodMk measurable_id)).eNorm
          rw [lintegral_mul_const _ hr_meas]
          exact mul_le_mul_left ((hBall p.1).trans_eq (Set.indicator_of_mem hp.1 _)) _
        · have h0 (q : Phase 2) : K.indicator (fun p ↦ ‖p.2.1 - p.1.1‖⁻¹) (p, q) = 0 :=
            Set.indicator_of_notMem (s := K) (fun h : (p, q) ∈ K ↦ hp h.1) _
          simp [h0]
    _ = volume (B₁ ×ˢ B₁) * (ENNReal.ofReal C * volume B₁) := by
        rw [lintegral_indicator hBm, setLIntegral_const, mul_comm]

private lemma norm_binaryKernel_params2D_le (lam : Fin 2) {x₁ x₂ v₁ v₂ : Vel 2}
    (hx₁ : ‖x₁‖ ≤ 1) (hv₁ : ‖v₁‖ ≤ 1) (hx₂ : ‖x₂‖ ≤ 1) (hv₂ : ‖v₂‖ ≤ 1) :
    ‖binaryKernel params2D lam x₁ x₂ v₁ v₂‖ ≤ 100 * ‖x₂ - x₁‖⁻¹ + 80 := by
  have hrep : ‖repulsionForce params2D.cRep x₁ x₂‖ = 100 * ‖x₂ - x₁‖⁻¹ := by
    rw [norm_repulsionForce_of_nonneg (by simp [params2D_def]),
      show params2D.cRep = 100 by simp [params2D_def], div_eq_mul_inv]
  fin_cases lam
  · have hali : ‖alignmentForce params2D.cAli v₁ v₂‖ ≤ 24 := by
      rw [alignmentForce_def, norm_smul, Real.norm_of_nonneg (by simp [params2D_def]),
        show params2D.cAli = 12 by simp [params2D_def]]; linarith [norm_sub_le v₂ v₁]
    have hatt : ‖attractionForce params2D.cAtt x₁ x₂‖ ≤ 2 := by
      rw [attractionForce_def, norm_smul, Real.norm_of_nonneg (by simp [params2D_def]; norm_num),
        show params2D.cAtt = 0.7 by simp [params2D_def]]; linarith [norm_sub_le x₂ x₁]
    change ‖binaryKernel params2D 0 x₁ x₂ v₁ v₂‖ ≤ 100 * ‖x₂ - x₁‖⁻¹ + 80; rw [binaryKernel_zero]
    refine (norm_add_le _ _).trans ((add_le_add le_rfl (norm_add_le _ _)).trans ?_); linarith
  · have hsrc : ‖sourceForce params2D.cSrc params2D.rBar params2D.eps params2D.sources x₁‖ ≤
        1.5 := (norm_sourceForce_le (by simp [params2D_def]; norm_num) _ _ _ _).trans
      (by simp [params2D_def]; norm_num)
    have hctr : ‖centreForce params2D.cCtr params2D.rUnder params2D.eps params2D.xCenter x₁‖ ≤
        0.75 := (norm_centreForce_le (by simp [params2D_def]; norm_num) _ _ _ _).trans
      (by simp [params2D_def])
    have hself : ‖selfPropulsion params2D.cV params2D.s v₁‖ ≤ 50 := by
      rw [selfPropulsion_def, norm_smul, Real.norm_eq_abs, show params2D.cV = 5 by
        simp [params2D_def], show params2D.s = 10 by simp [params2D_def]]
      have hsq : ‖v₁‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg v₁]
      rw [abs_of_nonneg (by linarith)]; nlinarith [norm_nonneg v₁]
    change ‖binaryKernel params2D 1 x₁ x₂ v₁ v₂‖ ≤ 100 * ‖x₂ - x₁‖⁻¹ + 80; rw [binaryKernel_one]
    refine (norm_add_le _ _).trans ((add_le_add le_rfl (norm_add_le _ _)).trans ?_)
    refine (add_le_add le_rfl (add_le_add (norm_add_le _ _) le_rfl)).trans ?_; linarith

/-- Concrete 2D non-vacuity witness for `tendsto_povznerBoltzmannWeakOp_grazing` and
`integral_inner_gradient_eq_neg_pointwiseDiv_of_hasCompactSupport` on `params2D`,
`uniformDiskDensity`, `kineticTopologicalRadius uniformDiskDensity 0 (1 / 4)`, a smooth compactly
supported product bump test function `ψ`, and the nonzero velocity field `id`. -/
theorem grazing_and_ibp_params2D_witness :
    let b : ContDiffBump (0 : Vel 2) := ⟨1, 2, zero_lt_one, one_lt_two⟩
    let ψ : Phase 2 → ℝ := fun p ↦ b p.1 * b p.2
    let r0 := kineticTopologicalRadius uniformDiskDensity 0 (1 / 4)
    ψ (0, 0) = 1 ∧ r0 = 1 / 2 ∧
      (∀ lam : Fin 2, Tendsto (fun ε ↦ povznerBoltzmannWeakOp params2D ε (1 / ε) (fun _ ↦ r0)
        uniformDiskDensity ψ lam) (𝓝[>] 0)
        (𝓝 (meanFieldWeakCollisionOp params2D (fun _ ↦ r0) uniformDiskDensity ψ lam))) ∧
      ((id : Vel 2 → Vel 2) ≠ 0 ∧ ∫ v, ⟪gradient (fun u ↦ ψ (0, u)) v, id v⟫ =
        -∫ v, TauCeti.PDE.pointwiseDiv (id : Vel 2 → Vel 2) v * ψ (0, v)) := by
  intro b ψ r0
  have hψ00 : ψ (0, 0) = 1 := by
    dsimp [ψ]; rw [b.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one), mul_one]
  have hψ2 : ContDiff ℝ 2 ψ := ((b.contDiff (n := (2 : ℕ∞))).comp contDiff_fst).mul
    ((b.contDiff (n := (2 : ℕ∞))).comp contDiff_snd)
  have hψ_supp : HasCompactSupport ψ := HasCompactSupport.of_support_subset_isCompact
    ((isCompact_closedBall (0 : Vel 2) 2).prod (isCompact_closedBall (0 : Vel 2) 2)) fun p hp ↦ by
      by_contra hn; simp only [Set.mem_prod, not_and_or, Metric.mem_closedBall, not_le] at hn
      rcases hn with hx | hv
      · exact Function.mem_support.mp hp (by dsimp only [ψ]; rw [b.zero_of_le_dist hx.le, zero_mul])
      · exact Function.mem_support.mp hp (by dsimp only [ψ]; rw [b.zero_of_le_dist hv.le, mul_zero])
  have hibp := integral_inner_gradient_eq_neg_pointwiseDiv_of_hasCompactSupport
    (contDiff_id (E := Vel 2)) ((hψ2.of_le (by norm_num)).comp (contDiff_const.prodMk contDiff_id))
    (HasCompactSupport.of_support_subset_isCompact (hψ_supp.isCompact.image continuous_snd)
      fun v hv ↦ ⟨(0, v), subset_tsupport ψ (Function.mem_support.mp hv), rfl⟩)
  have hid_ne : (id : Vel 2 → Vel 2) ≠ 0 := fun h ↦ by
    simpa using congrArg (fun v : Vel 2 ↦ v 0) (congrFun h (EuclideanSpace.single 0 (1 : ℝ)))
  refine ⟨hψ00, kineticTopologicalRadius_uniformDiskDensity_witness.1, fun lam ↦ ?_, hid_ne, hibp⟩
  let B₁ : Set (Vel 2) := Metric.closedBall 0 1
  have hBm : MeasurableSet (B₁ ×ˢ B₁) := measurableSet_closedBall.prod measurableSet_closedBall
  have hudm : ∀ l, AEStronglyMeasurable (uniformDiskDensity l) := fun l ↦ by
    rw [uniformDiskDensity_def l]; exact (measurable_const.indicator hBm).aestronglyMeasurable
  refine tendsto_povznerBoltzmannWeakOp_grazing params2D (fun _ ↦ r0) uniformDiskDensity ψ lam
    hψ2 hψ_supp measurable_const hudm fun lamStar ↦ ?_
  let K : Set (Phase 2 × Phase 2) := (B₁ ×ˢ B₁) ×ˢ (B₁ ×ˢ B₁)
  have hKc : IsCompact K := ((isCompact_closedBall (0 : Vel 2) 1).prod
    (isCompact_closedBall 0 1)).prod ((isCompact_closedBall (0 : Vel 2) 1).prod
      (isCompact_closedBall 0 1))
  let c : ℝ := 1 / (2 * Real.pi ^ 2)
  have hDom : Integrable (fun pq : Phase 2 × Phase 2 ↦ (c ^ 2 * 100) *
      K.indicator (fun p ↦ ‖p.2.1 - p.1.1‖⁻¹) pq + (c ^ 2 * 80) * K.indicator (fun _ ↦ 1) pq) :=
    (integrable_closedBall_inv_norm_sub_four.const_mul (c ^ 2 * 100)).add
      (((integrableOn_const (hs := hKc.measure_lt_top.ne) (hC := eNorm_ne_top)).integrable_indicator
        (hBm.prod hBm)).const_mul (c ^ 2 * 80))
  have hm1 : AEStronglyMeasurable (fun pq : Phase 2 × Phase 2 ↦ |uniformDiskDensity lam pq.1|)
      volume := ((hudm lam).norm.congr (Eventually.of_forall fun _ ↦
    Real.norm_eq_abs _)).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
  have hm2 : AEStronglyMeasurable (fun pq : Phase 2 × Phase 2 ↦
      |uniformDiskDensity lamStar pq.2|) volume := ((hudm lamStar).norm.congr
    (Eventually.of_forall fun _ ↦ Real.norm_eq_abs _)).comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_snd
  have hm3 : AEStronglyMeasurable (fun pq : Phase 2 × Phase 2 ↦
      ‖binaryKernel params2D lam pq.1.1 pq.2.1 pq.1.2 pq.2.2‖) volume :=
    (measurable_binaryKernel params2D lam).norm.aestronglyMeasurable
  refine hDom.mono' (aesm_ballS_indicator measurable_const ((hm1.mul hm2).mul hm3)
    (fun pq hmem ↦ by rw [Set.indicator_of_mem hmem]; rfl)
    (fun pq hmem ↦ by rw [Set.indicator_of_notMem hmem])) (Eventually.of_forall fun pq ↦ ?_)
  by_cases hpqK : pq ∈ K
  · have huf1 : |uniformDiskDensity lam pq.1| = c := by
      rw [uniformDiskDensity_apply, Set.indicator_of_mem hpqK.1, abs_of_nonneg (by positivity)]
    have huf2 : |uniformDiskDensity lamStar pq.2| = c := by
      rw [uniformDiskDensity_apply, Set.indicator_of_mem hpqK.2, abs_of_nonneg (by positivity)]
    have hKb := norm_binaryKernel_params2D_le lam
      (by simpa [B₁, Metric.mem_closedBall, dist_zero_right] using hpqK.1.1)
      (by simpa [B₁, Metric.mem_closedBall, dist_zero_right] using hpqK.1.2)
      (by simpa [B₁, Metric.mem_closedBall, dist_zero_right] using hpqK.2.1)
      (by simpa [B₁, Metric.mem_closedBall, dist_zero_right] using hpqK.2.2)
    rw [Set.indicator_of_mem hpqK, Set.indicator_of_mem hpqK]
    by_cases hmem : pq.2 ∈ BallS(pq.1.1, r0)
    · rw [Set.indicator_of_mem hmem, Real.norm_of_nonneg (by positivity), huf1, huf2]
      calc c * c * ‖binaryKernel params2D lam pq.1.1 pq.2.1 pq.1.2 pq.2.2‖
          ≤ c * c * (100 * ‖pq.2.1 - pq.1.1‖⁻¹ + 80) := by gcongr
        _ = c ^ 2 * 100 * ‖pq.2.1 - pq.1.1‖⁻¹ + c ^ 2 * 80 * 1 := by ring
    · rw [Set.indicator_of_notMem hmem, norm_zero]
      positivity
  · rw [Set.indicator_of_notMem hpqK, Set.indicator_of_notMem hpqK, mul_zero, mul_zero, add_zero]
    have h0 : (BallS(pq.1.1, r0).indicator (fun q ↦ |uniformDiskDensity lam pq.1| *
        |uniformDiskDensity lamStar q| * ‖binaryKernel params2D lam pq.1.1 q.1 pq.1.2 q.2‖)
        pq.2) = 0 := by
      by_cases hmem : pq.2 ∈ BallS(pq.1.1, r0)
      · rw [Set.indicator_of_mem hmem]; rcases not_and_or.mp hpqK with hB | hB
        · rw [uniformDiskDensity_apply lam pq.1, Set.indicator_of_notMem hB,
            abs_zero, zero_mul, zero_mul]
        · rw [uniformDiskDensity_apply lamStar pq.2, Set.indicator_of_notMem hB,
            abs_zero, mul_zero, zero_mul]
      · exact Set.indicator_of_notMem hmem _
    rw [h0, norm_zero]
end Witnesses

end Papers.arxiv_2307_12044
