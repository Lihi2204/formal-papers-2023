module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryo Ikehata, "Some attempts on $L^{2}$
   boundedness for 1-D wave equations with time variable coeffecients", arXiv:2309.05986v1,
   https://arxiv.org/abs/2309.05986v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.TimeVarWave.FourierODE
public import Papers.arxiv_2309_05986.Problem

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Global Well-Posedness, Finite Speed of Propagation, and Zero-Moment Equivalence

Formalizes the global strong and classical well-posedness, light-cone uniqueness, finite speed of
propagation with bound `a_m`, and zero-velocity-moment equivalence `v₁ ∈ L²(ℝ) ↔ ∫ u₁ = 0` from
Section 1 of Ryo Ikehata (`arXiv:2309.05986v1`).

## Main declarations

* `Papers.arxiv_2309_05986.waveSol`,
  `Papers.arxiv_2309_05986.isClassicalWaveSolution_waveSol`,
  `Papers.arxiv_2309_05986.isStrongWaveSolution_waveSol`
* `Papers.arxiv_2309_05986.gronwall_of_hasDerivAt_le`
* `Papers.arxiv_2309_05986.eq_on_nonneg_of_isClassicalWaveSolution`,
  `Papers.arxiv_2309_05986.waveSol_eq_zero_of_abs_gt`,
  `Papers.arxiv_2309_05986.support_waveSol_subset`
* `Papers.arxiv_2309_05986.memLp_spatialAntideriv_iff_integral_eq_zero`,
  `Papers.arxiv_2309_05986.isTestFunction_spatialAntideriv_of_integral_eq_zero`,
  `Papers.arxiv_2309_05986.memLp_spatialAntideriv_of_odd`

## Source correspondence

* `main.tex`: Section 1 (unique strong solution and finite speed of
  propagation with speed `a_m > 0`, Remark 1.1 on odd initial velocity, and lines 193–201 on the
  equivalence of `v₁ ∈ L²(ℝ)` and vanishing zero-order moment `∫ u₁ = 0`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2309_05986

open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Interval

/-! ### 1. Differential Grönwall Lemma and Canonical Global Solution -/

/-- One-sided differential Grönwall lemma on `[0, T]`: if `E` is continuous on `[0, T]` and
satisfies `E'(s) ≤ K * E(s)` on `(0, T)`, then `E(t) ≤ E(0) * exp(K * t)` for `t ∈ [0, T]`. -/
theorem gronwall_of_hasDerivAt_le {E E' : ℝ → ℝ} {T K : ℝ} (hE_cont : ContinuousOn E (Icc 0 T))
    (hE_deriv : ∀ s ∈ Ioo 0 T, HasDerivAt E (E' s) s)
    (hE_bound : ∀ s ∈ Ioo 0 T, E' s ≤ K * E s) {t : ℝ} (ht : t ∈ Icc 0 T) :
    E t ≤ E 0 * Real.exp (K * t) := by
  let g : ℝ → ℝ := fun s ↦ Real.exp (-K * s) * E s
  let g' : ℝ → ℝ := fun s ↦ -K * Real.exp (-K * s) * E s + Real.exp (-K * s) * E' s
  have hg_anti : AntitoneOn g (Icc 0 T) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := g') (convex_Icc 0 T)
      ((by fun_prop : Continuous fun s ↦ Real.exp (-K * s)).continuousOn.mul hE_cont)
      (fun s hs ↦ ?_) (fun s hs ↦ ?_)
    · rw [interior_Icc] at hs
      have hd1 : HasDerivAt (fun r ↦ Real.exp (-K * r)) (-K * Real.exp (-K * s)) s := by
        simpa [mul_comm] using (((hasDerivAt_id s).const_mul (-K)).exp)
      have hmul_d : HasDerivAt g (g' s) s :=
        (hd1.mul (hE_deriv s hs)).congr_deriv (by dsimp only [g'])
      exact hmul_d.hasDerivWithinAt (s := interior (Icc 0 T))
    · rw [interior_Icc] at hs
      have hsub : E' s - K * E s ≤ 0 := sub_nonpos.mpr (hE_bound s hs)
      have hexp : 0 < Real.exp (-K * s) := Real.exp_pos _
      dsimp only [g']
      calc -K * Real.exp (-K * s) * E s + Real.exp (-K * s) * E' s
          = Real.exp (-K * s) * (E' s - K * E s) := by ring
        _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hexp.le hsub
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
  have hle : g t ≤ g 0 := hg_anti h0 ht ht.1
  dsimp only [g] at hle
  rw [mul_zero, Real.exp_zero, one_mul] at hle
  have hmul := mul_le_mul_of_nonneg_left hle (Real.exp_pos (K * t)).le
  rw [← mul_assoc, ← Real.exp_add, show K * t + -K * t = 0 by ring, Real.exp_zero, one_mul,
    mul_comm] at hmul
  exact hmul

/-- Canonical global solution `u(t, x)` to `u_{tt} - a(t)² u_{xx} = 0` with initial data `(u₀, u₁)`
obtained by extending `a` smoothly to `ℝ` and applying spatial Fourier synthesis. -/
def waveSol (a : ℝ → ℝ) (u₀ u₁ : ℝ → ℝ) (t x : ℝ) : ℝ :=
  TimeVarWave.fourierWaveSynth (TimeVarWave.extendPosWaveSpeed a) u₀ u₁ t x

/-- Defining equality for `waveSol`. -/
theorem waveSol_def (a : ℝ → ℝ) (u₀ u₁ : ℝ → ℝ) (t x : ℝ) :
    waveSol a u₀ u₁ t x =
      TimeVarWave.fourierWaveSynth (TimeVarWave.extendPosWaveSpeed a) u₀ u₁ t x := rfl

/-- Spatial smoothness `x ↦ waveSol a u₀ u₁ t x ∈ C^∞(ℝ)` for every `t : ℝ`. -/
theorem contDiff_waveSol_space {a : ℝ → ℝ} (ha : ContDiffOn ℝ 1 a (Ici 0))
    (ha_pos : ∀ t ≥ 0, 0 < a t) {u₀ u₁ : ℝ → ℝ} (hu₀ : IsTestFunction u₀)
    (hu₁ : IsTestFunction u₁) (t : ℝ) : ContDiff ℝ ∞ (waveSol a u₀ u₁ t) :=
  TimeVarWave.contDiff_fourierWaveSynth_space (TimeVarWave.contDiff_extendPosWaveSpeed ha ha_pos)
    (TimeVarWave.extendPosWaveSpeed_pos ha_pos) hu₀.contDiff hu₀.hasCompactSupport
    hu₁.contDiff hu₁.hasCompactSupport t

/-- Under `a ∈ C¹([0, ∞))`, `a > 0`, and `u₀, u₁ ∈ C₀^∞(ℝ)`, `waveSol a u₀ u₁` is a classical
`C²` solution to `u_{tt} - a(t)² u_{xx} = 0` with initial data `(u₀, u₁)`. -/
theorem isClassicalWaveSolution_waveSol {a : ℝ → ℝ} (ha : ContDiffOn ℝ 1 a (Ici 0))
    (ha_pos : ∀ t ≥ 0, 0 < a t) {u₀ u₁ : ℝ → ℝ} (hu₀ : IsTestFunction u₀)
    (hu₁ : IsTestFunction u₁) : IsClassicalWaveSolution a u₀ u₁ (waveSol a u₀ u₁) := by
  have hae := TimeVarWave.contDiff_extendPosWaveSpeed ha ha_pos
  have hap := TimeVarWave.extendPosWaveSpeed_pos ha_pos
  refine ⟨TimeVarWave.contDiff_fourierWaveSynth hae hap hu₀.contDiff hu₀.hasCompactSupport
      hu₁.contDiff hu₁.hasCompactSupport,
    fun t ht x ↦ ?_,
    fun x ↦ TimeVarWave.fourierWaveSynth_zero hu₀.contDiff hu₀.hasCompactSupport x,
    fun x ↦ TimeVarWave.deriv_fourierWaveSynth_zero hae hap hu₀.contDiff hu₀.hasCompactSupport
      hu₁.contDiff hu₁.hasCompactSupport x⟩
  have hpde := TimeVarWave.fourierWaveSynth_wave_pde hae hap hu₀.contDiff hu₀.hasCompactSupport
    hu₁.contDiff hu₁.hasCompactSupport t x
  rwa [TimeVarWave.extendPosWaveSpeed_of_nonneg a ht.le] at hpde

/-- Under `a ∈ C¹([0, ∞))`, `a > 0`, and `u₀, u₁ ∈ C₀^∞(ℝ)`, `waveSol a u₀ u₁` is a strong
Sobolev solution `C([0, ∞); H²(ℝ)) ∩ C¹([0, ∞); H¹(ℝ)) ∩ C²([0, ∞); L²(ℝ))`. -/
theorem isStrongWaveSolution_waveSol {a : ℝ → ℝ} (ha : ContDiffOn ℝ 1 a (Ici 0))
    (ha_pos : ∀ t ≥ 0, 0 < a t) {u₀ u₁ : ℝ → ℝ} (hu₀ : IsTestFunction u₀)
    (hu₁ : IsTestFunction u₁) : IsStrongWaveSolution a u₀ u₁ (waveSol a u₀ u₁) := by
  have hae := TimeVarWave.contDiff_extendPosWaveSpeed ha ha_pos
  have hap := TimeVarWave.extendPosWaveSpeed_pos ha_pos
  let h0 : ∀ k ≤ 2, ∀ t ≥ 0, MemLp (iteratedDeriv k (waveSol a u₀ u₁ t)) 2 volume :=
    fun k _ t _ ↦ TimeVarWave.memLp_iteratedDeriv_fourierWaveSynth hae hap
      hu₀.contDiff hu₀.hasCompactSupport hu₁.contDiff hu₁.hasCompactSupport k t
  let h1 : ∀ k ≤ 1, ∀ t ≥ 0,
      MemLp (iteratedDeriv k (fun x ↦ deriv (fun s ↦ waveSol a u₀ u₁ s x) t)) 2 volume :=
    fun k _ t _ ↦ TimeVarWave.memLp_iteratedDeriv_deriv_fourierWaveSynth hae hap
      hu₀.contDiff hu₀.hasCompactSupport hu₁.contDiff hu₁.hasCompactSupport k t
  let h2 : ∀ t ≥ 0,
      MemLp (fun x ↦ deriv (fun s ↦ deriv (fun r ↦ waveSol a u₀ u₁ r x) s) t) 2 volume :=
    fun t _ ↦ TimeVarWave.memLp_iteratedDeriv_deriv_deriv_fourierWaveSynth hae hap
      hu₀.contDiff hu₀.hasCompactSupport hu₁.contDiff hu₁.hasCompactSupport 0 t
  refine ⟨h0, h1, h2, fun k hk ↦ ?_, fun k hk ↦ ?_, ?_, fun k hk t ht ↦ ?_, fun t ht ↦ ?_,
    fun t ht ↦ ?_,
    fun x ↦ TimeVarWave.fourierWaveSynth_zero hu₀.contDiff hu₀.hasCompactSupport x,
    fun x ↦ TimeVarWave.deriv_fourierWaveSynth_zero hae hap hu₀.contDiff hu₀.hasCompactSupport
      hu₁.contDiff hu₁.hasCompactSupport x⟩
  · exact (TimeVarWave.continuous_toLp_iteratedDeriv_fourierWaveSynth hae hap
      hu₀.contDiff hu₀.hasCompactSupport hu₁.contDiff hu₁.hasCompactSupport k).continuousOn.congr
      fun t ht ↦ dite_eq_left ht
  · exact (TimeVarWave.continuous_toLp_iteratedDeriv_deriv_fourierWaveSynth hae hap
      hu₀.contDiff hu₀.hasCompactSupport hu₁.contDiff hu₁.hasCompactSupport k).continuousOn.congr
      fun t ht ↦ dite_eq_left ht
  · have hc := TimeVarWave.continuous_toLp_iteratedDeriv_deriv_deriv_fourierWaveSynth hae hap
      hu₀.contDiff hu₀.hasCompactSupport hu₁.contDiff hu₁.hasCompactSupport 0
    refine hc.continuousOn.congr fun t ht ↦ ?_
    rw [dite_eq_left (mem_Ici.mp ht)]
    exact MemLp.toLp_congr _ _ (Eventually.of_forall fun _ ↦ rfl)
  · have hd := (TimeVarWave.hasDerivAt_toLp_iteratedDeriv_fourierWaveSynth hae hap
      hu₀.contDiff hu₀.hasCompactSupport hu₁.contDiff hu₁.hasCompactSupport k t).hasDerivWithinAt
      (s := Ici 0)
    exact hd.congr (fun s hs ↦ dite_eq_left hs) (dite_eq_left ht)
  · have hd := (TimeVarWave.hasDerivAt_toLp_iteratedDeriv_deriv_fourierWaveSynth hae hap
      hu₀.contDiff hu₀.hasCompactSupport hu₁.contDiff hu₁.hasCompactSupport 0 t).hasDerivWithinAt
      (s := Ici 0)
    refine (hd.congr_deriv ?_).congr (fun s hs ↦ dite_eq_left hs) (dite_eq_left ht)
    exact MemLp.toLp_congr _ _ (Eventually.of_forall fun _ ↦ rfl)
  · rw [← MemLp.toLp_const_smul, ← MemLp.toLp_sub, Lp.ext_iff]
    refine (MemLp.coeFn_toLp _).trans (EventuallyEq.trans (Eventually.of_forall fun x ↦ ?_)
      (Lp.coeFn_zero ℝ 2 volume).symm)
    have hpde := TimeVarWave.fourierWaveSynth_wave_pde hae hap hu₀.contDiff hu₀.hasCompactSupport
      hu₁.contDiff hu₁.hasCompactSupport t x
    rw [TimeVarWave.extendPosWaveSpeed_of_nonneg a ht.le] at hpde
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, iteratedDeriv_succ, iteratedDeriv_zero,
      Pi.zero_apply]
    exact hpde

/-! ### 2. Backward Light-Cone Energy Estimate, Uniqueness, and Finite Speed -/

section LightCone

private lemma hasDerivAt_fst_of_contDiff_two {u : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ 2 (Function.uncurry u)) (t x : ℝ) :
    HasDerivAt (fun s ↦ u s x) (fderiv ℝ (Function.uncurry u) (t, x) (1, 0)) t := by
  have hd : HasDerivAt (fun s : ℝ ↦ (s, x)) (1, 0) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  exact ((hu.differentiable two_ne_zero (t, x)).hasFDerivAt.comp_hasDerivAt t hd)

private lemma hasDerivAt_snd_of_contDiff_two {u : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ 2 (Function.uncurry u)) (t x : ℝ) :
    HasDerivAt (u t) (fderiv ℝ (Function.uncurry u) (t, x) (0, 1)) x := by
  have hd : HasDerivAt (fun y : ℝ ↦ (t, y)) (0, 1) x :=
    (hasDerivAt_const x t).prodMk (hasDerivAt_id x)
  exact ((hu.differentiable two_ne_zero (t, x)).hasFDerivAt.comp_hasDerivAt x hd)

private lemma hasFDerivAt_partial_dir {u : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ 2 (Function.uncurry u)) (v : ℝ × ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry u) q v)
      ((fderiv ℝ (fderiv ℝ (Function.uncurry u)) p).flip v) p := by
  have hu' : ContDiff ℝ ((1 : ℕ) + 1 : ℕ) (Function.uncurry u) := by simpa using hu
  rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_fderiv] at hu'
  have hf2 : DifferentiableAt ℝ (fderiv ℝ (Function.uncurry u)) p :=
    hu'.2.2.differentiable one_ne_zero p
  simpa using (hf2.hasFDerivAt.clm_apply (hasFDerivAt_const v p))

private lemma hasDerivAt_ut_time {u : ℝ → ℝ → ℝ} (hu : ContDiff ℝ 2 (Function.uncurry u))
    (t x : ℝ) : HasDerivAt (fun s ↦ deriv (fun r ↦ u r x) s)
      (fderiv ℝ (fderiv ℝ (Function.uncurry u)) (t, x) (1, 0) (1, 0)) t := by
  rw [show (fun s ↦ deriv (fun r ↦ u r x) s) =
      fun s ↦ fderiv ℝ (Function.uncurry u) (s, x) (1, 0) from
    funext fun s ↦ (hasDerivAt_fst_of_contDiff_two hu s x).deriv]
  have hd : HasDerivAt (fun s : ℝ ↦ (s, x)) (1, 0) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  exact (hasFDerivAt_partial_dir hu (1, 0) (t, x)).comp_hasDerivAt t hd

private lemma hasDerivAt_ux_space {u : ℝ → ℝ → ℝ} (hu : ContDiff ℝ 2 (Function.uncurry u))
    (t x : ℝ) : HasDerivAt (deriv (u t))
      (fderiv ℝ (fderiv ℝ (Function.uncurry u)) (t, x) (0, 1) (0, 1)) x := by
  rw [show deriv (u t) = fun y ↦ fderiv ℝ (Function.uncurry u) (t, y) (0, 1) from
    funext fun y ↦ (hasDerivAt_snd_of_contDiff_two hu t y).deriv]
  have hd : HasDerivAt (fun y : ℝ ↦ (t, y)) (0, 1) x :=
    (hasDerivAt_const x t).prodMk (hasDerivAt_id x)
  exact (hasFDerivAt_partial_dir hu (0, 1) (t, x)).comp_hasDerivAt x hd

private lemma continuous_sndFDeriv_apply {u : ℝ → ℝ → ℝ} (hu : ContDiff ℝ 2 (Function.uncurry u))
    (v w : ℝ × ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ fderiv ℝ (fderiv ℝ (Function.uncurry u)) p v w) := by
  have hu' : ContDiff ℝ ((1 : ℕ) + 1) (Function.uncurry u) := hu
  rw [contDiff_succ_iff_fderiv] at hu'
  let D2 : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ := fderiv ℝ (fderiv ℝ (Function.uncurry u))
  have hD2 : Continuous D2 := hu'.2.2.continuous_fderiv one_ne_zero
  have hv : Continuous (fun _ : ℝ × ℝ ↦ v) := continuous_const
  have hw : Continuous (fun _ : ℝ × ℝ ↦ w) := continuous_const
  have h1 : Continuous (fun p : ℝ × ℝ ↦ D2 p v) := hD2.clm_apply hv
  exact h1.clm_apply hw

private noncomputable def coneEnergy (aT : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (x₀ : ℝ) (R : ℝ → ℝ)
    (s : ℝ) : ℝ :=
  R s * ∫ θ in (-1 : ℝ)..(1 : ℝ),
    2⁻¹ * (deriv (fun r ↦ u r (x₀ + R s * θ)) s ^ 2 + aT s ^ 2 * deriv (u s) (x₀ + R s * θ) ^ 2)

private lemma coneEnergy_hasDerivAt {aT c : ℝ → ℝ} (haT : ContDiff ℝ 1 aT)
    (hc_cont : Continuous c) {u : ℝ → ℝ → ℝ} (hu : ContDiff ℝ 2 (Function.uncurry u))
    (hpde : ∀ s ≥ 0, ∀ x : ℝ,
      fderiv ℝ (fderiv ℝ (Function.uncurry u)) (s, x) (1, 0) (1, 0) =
        aT s ^ 2 * fderiv ℝ (fderiv ℝ (Function.uncurry u)) (s, x) (0, 1) (0, 1))
    {t₀ x₀ R₀ : ℝ} (_ht₀ : 0 < t₀) :
    let R : ℝ → ℝ := fun r ↦ R₀ + ∫ s in r..t₀, c s
    let g : ℝ → ℝ → ℝ := fun s θ ↦
      2⁻¹ * (deriv (fun r ↦ u r (x₀ + R s * θ)) s ^ 2 + aT s ^ 2 * deriv (u s) (x₀ + R s * θ) ^ 2)
    let g' : ℝ → ℝ → ℝ := fun s θ ↦
      aT s * deriv aT s * deriv (u s) (x₀ + R s * θ) ^ 2 +
        aT s ^ 2 * (deriv (fun r ↦ u r (x₀ + R s * θ)) s *
          fderiv ℝ (fderiv ℝ (Function.uncurry u)) (s, x₀ + R s * θ) (0, 1) (0, 1) +
          deriv (u s) (x₀ + R s * θ) *
          fderiv ℝ (fderiv ℝ (Function.uncurry u)) (s, x₀ + R s * θ) (0, 1) (1, 0)) +
        (-c s * θ) * (deriv (fun r ↦ u r (x₀ + R s * θ)) s *
          fderiv ℝ (fderiv ℝ (Function.uncurry u)) (s, x₀ + R s * θ) (0, 1) (1, 0) +
          aT s ^ 2 * deriv (u s) (x₀ + R s * θ) *
          fderiv ℝ (fderiv ℝ (Function.uncurry u)) (s, x₀ + R s * θ) (0, 1) (0, 1))
    ContinuousOn (coneEnergy aT u x₀ R) (Icc 0 t₀) ∧
      ∀ s ∈ Ioo 0 t₀, HasDerivAt (coneEnergy aT u x₀ R)
        ((-c s) * (∫ θ in (-1 : ℝ)..(1 : ℝ), g s θ) +
          R s * ∫ θ in (-1 : ℝ)..(1 : ℝ), g' s θ) s := by
  intro R g g'
  have hu' : ContDiff ℝ ((1 : ℕ) + 1 : ℕ) (Function.uncurry u) := by simpa using hu
  rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_fderiv] at hu'
  have hut_c : Continuous (fun p : ℝ × ℝ ↦ deriv (fun s ↦ u s p.2) p.1) := by
    rw [show (fun p : ℝ × ℝ ↦ deriv (fun s ↦ u s p.2) p.1) =
        fun p ↦ fderiv ℝ (Function.uncurry u) p (1, 0) from
      funext fun p ↦ (hasDerivAt_fst_of_contDiff_two hu p.1 p.2).deriv]
    exact hu'.2.2.continuous.clm_apply
      (continuous_const : Continuous (fun _ : ℝ × ℝ ↦ ((1 : ℝ), (0 : ℝ))))
  have hux_c : Continuous (fun p : ℝ × ℝ ↦ deriv (u p.1) p.2) := by
    rw [show (fun p : ℝ × ℝ ↦ deriv (u p.1) p.2) =
        fun p ↦ fderiv ℝ (Function.uncurry u) p (0, 1) from
      funext fun p ↦ (hasDerivAt_snd_of_contDiff_two hu p.1 p.2).deriv]
    exact hu'.2.2.continuous.clm_apply
      (continuous_const : Continuous (fun _ : ℝ × ℝ ↦ ((0 : ℝ), (1 : ℝ))))
  have hR_deriv (s : ℝ) : HasDerivAt R (-c s) s := by
    have h1 := (intervalIntegral.integral_hasDerivAt_right
      (hc_cont.intervalIntegrable t₀ s)
      (hc_cont.stronglyMeasurableAtFilter _ _) hc_cont.continuousAt).neg
    refine (h1.const_add R₀).congr_of_eventuallyEq (Eventually.of_forall fun r ↦ ?_)
    dsimp only [R]; rw [intervalIntegral.integral_symm]; simp only [Pi.neg_apply]
  have hR_cont : Continuous R := continuous_iff_continuousAt.mpr fun s ↦ (hR_deriv s).continuousAt
  have hmap : Continuous (fun p : ℝ × ℝ ↦ (p.1, x₀ + R p.1 * p.2)) :=
    continuous_fst.prodMk (continuous_const.add ((hR_cont.comp continuous_fst).mul continuous_snd))
  have hg_cont : Continuous (uncurry g) :=
    (continuous_const.mul (((hut_c.pow 2).add ((haT.continuous.comp continuous_fst).pow 2 |>.mul
      (hux_c.pow 2))))).comp hmap
  have hg'_cont : Continuous (uncurry g') := by
    have ha_c : Continuous aT := haT.continuous
    have ha_der_c : Continuous (deriv aT) := haT.continuous_deriv le_rfl
    have hc1 := continuous_sndFDeriv_apply hu (0, 1) (0, 1)
    have hc2 := continuous_sndFDeriv_apply hu (0, 1) (1, 0)
    let hut_f : ℝ × ℝ → ℝ := fun p ↦ deriv (fun r ↦ u r (x₀ + R p.1 * p.2)) p.1
    let hux_f : ℝ × ℝ → ℝ := fun p ↦ deriv (u p.1) (x₀ + R p.1 * p.2)
    let hc1_f : ℝ × ℝ → ℝ := fun p ↦
      fderiv ℝ (fderiv ℝ (Function.uncurry u)) (p.1, x₀ + R p.1 * p.2) (0, 1) (0, 1)
    let hc2_f : ℝ × ℝ → ℝ := fun p ↦
      fderiv ℝ (fderiv ℝ (Function.uncurry u)) (p.1, x₀ + R p.1 * p.2) (0, 1) (1, 0)
    have hut_p : Continuous hut_f := hut_c.comp hmap
    have hux_p : Continuous hux_f := hux_c.comp hmap
    have hc1_p : Continuous hc1_f := hc1.comp hmap
    have hc2_p : Continuous hc2_f := hc2.comp hmap
    change Continuous (fun p : ℝ × ℝ ↦
      aT p.1 * deriv aT p.1 * hux_f p ^ 2 +
        aT p.1 ^ 2 * (hut_f p * hc1_f p + hux_f p * hc2_f p) +
        (-c p.1 * p.2) * (hut_f p * hc2_f p + aT p.1 ^ 2 * hux_f p * hc1_f p))
    fun_prop
  have hg_hasDeriv (s : ℝ) (hs : 0 ≤ s) (θ : ℝ) : HasDerivAt (fun r ↦ g r θ) (g' s θ) s := by
    let x : ℝ → ℝ := fun r ↦ x₀ + R r * θ
    have hx_d (r : ℝ) : HasDerivAt x (-c r * θ) r := by
      convert ((hR_deriv r).mul_const θ).const_add x₀ using 1
    let ut_val : ℝ → ℝ := fun r ↦ fderiv ℝ (Function.uncurry u) (r, x r) (1, 0)
    let ux_val : ℝ → ℝ := fun r ↦ fderiv ℝ (Function.uncurry u) (r, x r) (0, 1)
    have hlin : ((1 : ℝ), -c s * θ) = (1 : ℝ) • ((1, 0) : ℝ × ℝ) +
        (-c s * θ) • ((0, 1) : ℝ × ℝ) := by ext <;> simp
    have hut_d : HasDerivAt ut_val
        (fderiv ℝ (fderiv ℝ (Function.uncurry u)) (s, x s) (1, 0) (1, 0) +
          (-c s * θ) * fderiv ℝ (fderiv ℝ (Function.uncurry u)) (s, x s) (0, 1) (1, 0)) s := by
      have hp : HasDerivAt (fun r ↦ (r, x r)) (1, -c s * θ) s := (hasDerivAt_id s).prodMk (hx_d s)
      have hc1 := (hasFDerivAt_partial_dir hu (1, 0) (s, x s)).comp_hasDerivAt s hp
      change HasDerivAt ((fun q : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry u) q (1, 0)) ∘
        (fun r ↦ (r, x r))) _ s
      convert hc1 using 1
      simp only [hlin, map_add, map_smul, ContinuousLinearMap.flip_apply, smul_eq_mul]
      ring
    have hux_d : HasDerivAt ux_val
        (fderiv ℝ (fderiv ℝ (Function.uncurry u)) (s, x s) (1, 0) (0, 1) +
          (-c s * θ) * fderiv ℝ (fderiv ℝ (Function.uncurry u)) (s, x s) (0, 1) (0, 1)) s := by
      have hp : HasDerivAt (fun r ↦ (r, x r)) (1, -c s * θ) s := (hasDerivAt_id s).prodMk (hx_d s)
      have hc1 := (hasFDerivAt_partial_dir hu (0, 1) (s, x s)).comp_hasDerivAt s hp
      change HasDerivAt ((fun q : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry u) q (0, 1)) ∘
        (fun r ↦ (r, x r))) _ s
      convert hc1 using 1
      simp only [hlin, map_add, map_smul, ContinuousLinearMap.flip_apply, smul_eq_mul]
      ring
    have ha_d := (haT.differentiable one_ne_zero s).hasDerivAt
    have htot :=
      (((hut_d.mul hut_d).add ((ha_d.mul ha_d).mul (hux_d.mul hux_d))).const_mul (2⁻¹ : ℝ))
    refine htot.congr_of_eventuallyEq (Eventually.of_forall fun r ↦ ?_) |>.congr_deriv ?_
    · dsimp only [g, ut_val, ux_val, x, Pi.add_apply, Pi.mul_apply]
      rw [(hasDerivAt_fst_of_contDiff_two hu r (x₀ + R r * θ)).deriv,
        (hasDerivAt_snd_of_contDiff_two hu r (x₀ + R r * θ)).deriv, sq, sq, sq]
    · have hsymm : fderiv ℝ (fderiv ℝ (Function.uncurry u)) (s, x s) (1, 0) (0, 1) =
          fderiv ℝ (fderiv ℝ (Function.uncurry u)) (s, x s) (0, 1) (1, 0) :=
        (hu.contDiffAt.isSymmSndFDerivAt (by simp)) (1, 0) (0, 1)
      have hpde_s := hpde s hs (x s)
      dsimp only [g', ut_val, ux_val, x, Pi.mul_apply]
      rw [(hasDerivAt_fst_of_contDiff_two hu s (x₀ + R s * θ)).deriv,
        (hasDerivAt_snd_of_contDiff_two hu s (x₀ + R s * θ)).deriv]
      dsimp only [x] at hpde_s hsymm
      rw [hpde_s, hsymm]; ring
  refine ⟨?_, ?_⟩
  · refine (hR_cont.mul (continuous_iff_continuousAt.mpr fun s ↦ ?_)).continuousOn
    simp_rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    let T := |s| + 1
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := -T) (b := T) |>.prod
      (isCompact_Icc (a := (-1 : ℝ)) (b := 1))).exists_bound_of_continuousOn hg_cont.continuousOn
    refine (continuousOn_of_dominated (bound := fun _ ↦ max B 0)
      (fun r _ ↦ (hg_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (fun r hr ↦ ae_restrict_mem measurableSet_Ioc |>.mono fun θ hθ ↦
        (hB (r, θ) ⟨hr, ⟨hθ.1.le, hθ.2⟩⟩).trans (le_max_left _ _))
      (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      (ae_of_all _ fun θ ↦ (hg_cont.comp (continuous_id.prodMk continuous_const)).continuousOn)
      |>.continuousAt (Icc_mem_nhds (by linarith [neg_le_abs s]) (by linarith [le_abs_self s])))
  · intro s hs
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := t₀) |>.prod
      (isCompact_Icc (a := (-1 : ℝ)) (b := 1))).exists_bound_of_continuousOn hg'_cont.continuousOn
    have hint := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Ioo_mem_nhds hs.1 hs.2)
      (Eventually.of_forall fun r ↦
        (hg_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      ((hg_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable (-1) 1)
      (hg'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      (ae_of_all _ fun θ hθ r hr ↦ by
        rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hθ
        exact (hB (r, θ) ⟨Ioo_subset_Icc_self hr, ⟨hθ.1.le, hθ.2⟩⟩).trans (le_max_left B 0))
      (intervalIntegrable_const (μ := volume) (a := (-1 : ℝ)) (b := 1) (c := max B 0))
      (ae_of_all _ fun θ _ r hr ↦ hg_hasDeriv r hr.1.le θ)).2
    exact (hR_deriv s).mul hint

private lemma coneEnergy_integrand_bound {aT : ℝ → ℝ} (haT_pos : ∀ s : ℝ, 0 < aT s)
    {u : ℝ → ℝ → ℝ} (hu : ContDiff ℝ 2 (Function.uncurry u))
    {x₀ Rs cs α_0 M_0 : ℝ} (hRs : 0 < Rs) (hα0 : 0 < α_0)
    (s : ℝ) (ha_ge : α_0 ≤ aT s) (hcs' : aT s ≤ cs) (hM0 : |deriv aT s| ≤ M_0) :
    let g : ℝ → ℝ := fun θ ↦
      2⁻¹ * (deriv (fun r ↦ u r (x₀ + Rs * θ)) s ^ 2 + aT s ^ 2 * deriv (u s) (x₀ + Rs * θ) ^ 2)
    let g' : ℝ → ℝ := fun θ ↦
      aT s * deriv aT s * deriv (u s) (x₀ + Rs * θ) ^ 2 +
        aT s ^ 2 * (deriv (fun r ↦ u r (x₀ + Rs * θ)) s *
          fderiv ℝ (fderiv ℝ (Function.uncurry u)) (s, x₀ + Rs * θ) (0, 1) (0, 1) +
          deriv (u s) (x₀ + Rs * θ) *
          fderiv ℝ (fderiv ℝ (Function.uncurry u)) (s, x₀ + Rs * θ) (0, 1) (1, 0)) +
        (-cs * θ) * (deriv (fun r ↦ u r (x₀ + Rs * θ)) s *
          fderiv ℝ (fderiv ℝ (Function.uncurry u)) (s, x₀ + Rs * θ) (0, 1) (1, 0) +
          aT s ^ 2 * deriv (u s) (x₀ + Rs * θ) *
          fderiv ℝ (fderiv ℝ (Function.uncurry u)) (s, x₀ + Rs * θ) (0, 1) (0, 1))
    (-cs) * (∫ θ in (-1 : ℝ)..(1 : ℝ), g θ) + Rs * ∫ θ in (-1 : ℝ)..(1 : ℝ), g' θ ≤
      (2 * max M_0 0 / α_0) * (Rs * ∫ θ in (-1 : ℝ)..(1 : ℝ), g θ) := by
  intro g g'
  let x_of : ℝ → ℝ := fun θ ↦ x₀ + Rs * θ
  have hx_of_d (θ : ℝ) : HasDerivAt x_of Rs θ := by
    simpa [x_of] using ((hasDerivAt_id θ).const_mul Rs).const_add x₀
  let ut_θ : ℝ → ℝ := fun θ ↦ deriv (fun r ↦ u r (x_of θ)) s
  let ux_θ : ℝ → ℝ := fun θ ↦ deriv (u s) (x_of θ)
  have hlin0 : ((0 : ℝ), Rs) = Rs • ((0, 1) : ℝ × ℝ) := by ext <;> simp
  have hut_θ_d (θ : ℝ) : HasDerivAt ut_θ
      (Rs * fderiv ℝ (fderiv ℝ (Function.uncurry u)) (s, x_of θ) (0, 1) (1, 0)) θ := by
    have hfn : ut_θ = (fun q : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry u) q (1, 0)) ∘
        (fun θ ↦ (s, x_of θ)) :=
      funext fun θ ↦ (hasDerivAt_fst_of_contDiff_two hu s (x_of θ)).deriv
    rw [hfn]
    have hp : HasDerivAt (fun θ ↦ (s, x_of θ)) (0, Rs) θ :=
      (hasDerivAt_const θ s).prodMk (hx_of_d θ)
    have hc1 := (hasFDerivAt_partial_dir hu (1, 0) (s, x_of θ)).comp_hasDerivAt θ hp
    convert hc1 using 1
    rw [hlin0, map_smul, ContinuousLinearMap.flip_apply]
    simp only [smul_eq_mul]
  have hux_θ_d (θ : ℝ) : HasDerivAt ux_θ
      (Rs * fderiv ℝ (fderiv ℝ (Function.uncurry u)) (s, x_of θ) (0, 1) (0, 1)) θ := by
    have hfn : ux_θ = (fun q : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry u) q (0, 1)) ∘
        (fun θ ↦ (s, x_of θ)) :=
      funext fun θ ↦ (hasDerivAt_snd_of_contDiff_two hu s (x_of θ)).deriv
    rw [hfn]
    have hp : HasDerivAt (fun θ ↦ (s, x_of θ)) (0, Rs) θ :=
      (hasDerivAt_const θ s).prodMk (hx_of_d θ)
    have hc1 := (hasFDerivAt_partial_dir hu (0, 1) (s, x_of θ)).comp_hasDerivAt θ hp
    convert hc1 using 1
    rw [hlin0, map_smul, ContinuousLinearMap.flip_apply]
    simp only [smul_eq_mul]
  have hut_c : Continuous ut_θ := continuous_iff_continuousAt.mpr fun θ ↦ (hut_θ_d θ).continuousAt
  have hux_c : Continuous ux_θ := continuous_iff_continuousAt.mpr fun θ ↦ (hux_θ_d θ).continuousAt
  have hx_c : Continuous x_of := continuous_iff_continuousAt.mpr fun θ ↦ (hx_of_d θ).continuousAt
  have hg_c : Continuous g := by
    change Continuous (fun θ ↦ 2⁻¹ * (ut_θ θ ^ 2 + aT s ^ 2 * ux_θ θ ^ 2))
    fun_prop
  have hc1_c : Continuous (fun θ ↦
      fderiv ℝ (fderiv ℝ (Function.uncurry u)) (s, x_of θ) (0, 1) (1, 0)) :=
    (continuous_sndFDeriv_apply hu (0, 1) (1, 0)).comp (continuous_const.prodMk hx_c)
  have hc2_c : Continuous (fun θ ↦
      fderiv ℝ (fderiv ℝ (Function.uncurry u)) (s, x_of θ) (0, 1) (0, 1)) :=
    (continuous_sndFDeriv_apply hu (0, 1) (0, 1)).comp (continuous_const.prodMk hx_c)
  have hg'_c : Continuous g' := by
    change Continuous (fun θ ↦ aT s * deriv aT s * ux_θ θ ^ 2 +
      aT s ^ 2 * (ut_θ θ * fderiv ℝ (fderiv ℝ (Function.uncurry u)) (s, x_of θ) (0, 1) (0, 1) +
        ux_θ θ * fderiv ℝ (fderiv ℝ (Function.uncurry u)) (s, x_of θ) (0, 1) (1, 0)) +
      (-cs * θ) * (ut_θ θ * fderiv ℝ (fderiv ℝ (Function.uncurry u)) (s, x_of θ) (0, 1) (1, 0) +
        aT s ^ 2 * ux_θ θ * fderiv ℝ (fderiv ℝ (Function.uncurry u)) (s, x_of θ) (0, 1) (0, 1)))
    fun_prop
  let φ₁ : ℝ → ℝ := fun θ ↦ (-cs * θ) * g θ
  let φ₁' : ℝ → ℝ := fun θ ↦ (-cs) * g θ +
    Rs * ((-cs * θ) * (ut_θ θ *
      fderiv ℝ (fderiv ℝ (Function.uncurry u)) (s, x_of θ) (0, 1) (1, 0) +
      aT s ^ 2 * ux_θ θ *
      fderiv ℝ (fderiv ℝ (Function.uncurry u)) (s, x_of θ) (0, 1) (0, 1)))
  have hφ₁_d (θ : ℝ) : HasDerivAt φ₁ (φ₁' θ) θ := by
    have hgθ : HasDerivAt g
        (Rs * (ut_θ θ * fderiv ℝ (fderiv ℝ (Function.uncurry u)) (s, x_of θ) (0, 1) (1, 0) +
          aT s ^ 2 * ux_θ θ *
          fderiv ℝ (fderiv ℝ (Function.uncurry u)) (s, x_of θ) (0, 1) (0, 1))) θ := by
      convert (((hut_θ_d θ).mul (hut_θ_d θ)).add
        (((hux_θ_d θ).mul (hux_θ_d θ)).const_mul (aT s ^ 2))).const_mul (2⁻¹ : ℝ) using 1
      · ext θ'; simp only [g, ut_θ, ux_θ, x_of, Pi.mul_apply, Pi.add_apply]; ring
      · ring
    exact (((hasDerivAt_id θ).const_mul (-cs)).mul hgθ).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by simp [φ₁]) |>.congr_deriv
        (by dsimp only [φ₁']; simp only [id_eq]; ring)
  let φ₂ : ℝ → ℝ := fun θ ↦ aT s ^ 2 * ut_θ θ * ux_θ θ
  let φ₂' : ℝ → ℝ := fun θ ↦ Rs * (aT s ^ 2 * (ut_θ θ *
    fderiv ℝ (fderiv ℝ (Function.uncurry u)) (s, x_of θ) (0, 1) (0, 1) +
    ux_θ θ * fderiv ℝ (fderiv ℝ (Function.uncurry u)) (s, x_of θ) (0, 1) (1, 0)))
  have hφ₂_d (θ : ℝ) : HasDerivAt φ₂ (φ₂' θ) θ :=
    (((hut_θ_d θ).const_mul (aT s ^ 2)).mul (hux_θ_d θ)).congr_deriv (by dsimp only [φ₂']; ring)
  have hφ₁'_c : Continuous φ₁' := by dsimp only [φ₁']; fun_prop
  have hφ₂'_c : Continuous φ₂' := by dsimp only [φ₂']; fun_prop
  have hftc1 : ∫ θ in (-1 : ℝ)..(1 : ℝ), φ₁' θ = (-cs) * (g 1 + g (-1)) := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ hφ₁_d θ)
      (hφ₁'_c.intervalIntegrable (-1) 1)
    rw [h]; dsimp only [φ₁]; ring
  have hftc2 : ∫ θ in (-1 : ℝ)..(1 : ℝ), φ₂' θ =
      aT s ^ 2 * (ut_θ 1 * ux_θ 1 - ut_θ (-1) * ux_θ (-1)) := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ hφ₂_d θ)
      (hφ₂'_c.intervalIntegrable (-1) 1)
    rw [h]; dsimp only [φ₂]; ring
  have hsplit : (-cs) * (∫ θ in (-1 : ℝ)..(1 : ℝ), g θ) +
      Rs * ∫ θ in (-1 : ℝ)..(1 : ℝ), g' θ =
      (∫ θ in (-1 : ℝ)..(1 : ℝ), φ₁' θ) + (∫ θ in (-1 : ℝ)..(1 : ℝ), φ₂' θ) +
      Rs * ∫ θ in (-1 : ℝ)..(1 : ℝ), aT s * deriv aT s * ux_θ θ ^ 2 := by
    have hi_ux : IntervalIntegrable (fun θ ↦ aT s * deriv aT s * ux_θ θ ^ 2) volume (-1) 1 :=
      (continuous_const.mul (hux_c.pow 2)).intervalIntegrable (-1) 1
    rw [← intervalIntegral.integral_const_mul (r := -cs),
      ← intervalIntegral.integral_const_mul (r := Rs),
      ← intervalIntegral.integral_add ((hg_c.intervalIntegrable (-1) 1).const_mul _)
        ((hg'_c.intervalIntegrable (-1) 1).const_mul _),
      ← intervalIntegral.integral_const_mul (r := Rs)]
    have hphi1_int : IntervalIntegrable φ₁' volume (-1) 1 := hφ₁'_c.intervalIntegrable (-1) 1
    have hphi2_int : IntervalIntegrable φ₂' volume (-1) 1 := hφ₂'_c.intervalIntegrable (-1) 1
    rw [← intervalIntegral.integral_add hphi1_int hphi2_int,
      ← intervalIntegral.integral_add (hphi1_int.add hphi2_int) (hi_ux.const_mul Rs)]
    exact intervalIntegral.integral_congr fun θ _ ↦ by
      dsimp only [φ₁', φ₂', g', ut_θ, ux_θ, x_of]; ring
  have has_pos : 0 < aT s := haT_pos s
  have hbdry_nonpos :
      (∫ θ in (-1 : ℝ)..(1 : ℝ), φ₁' θ) + (∫ θ in (-1 : ℝ)..(1 : ℝ), φ₂' θ) ≤ 0 := by
    rw [hftc1, hftc2]
    have hid : (-cs) * (g 1 + g (-1)) +
        aT s ^ 2 * (ut_θ 1 * ux_θ 1 - ut_θ (-1) * ux_θ (-1)) =
        -2⁻¹ * (cs - aT s) * ((ut_θ 1 ^ 2 + aT s ^ 2 * ux_θ 1 ^ 2) +
          (ut_θ (-1) ^ 2 + aT s ^ 2 * ux_θ (-1) ^ 2)) -
        2⁻¹ * aT s * ((ut_θ 1 - aT s * ux_θ 1) ^ 2 + (ut_θ (-1) + aT s * ux_θ (-1)) ^ 2) := by
      dsimp only [g, ut_θ, ux_θ, x_of]; ring
    rw [hid]
    have h1 : 0 ≤ 2⁻¹ * (cs - aT s) * ((ut_θ 1 ^ 2 + aT s ^ 2 * ux_θ 1 ^ 2) +
        (ut_θ (-1) ^ 2 + aT s ^ 2 * ux_θ (-1) ^ 2)) := by
      have : 0 ≤ cs - aT s := sub_nonneg.mpr hcs'
      positivity
    have h2 : 0 ≤ 2⁻¹ * aT s * ((ut_θ 1 - aT s * ux_θ 1) ^ 2 +
        (ut_θ (-1) + aT s * ux_θ (-1)) ^ 2) := by positivity
    linarith
  have hmax_nn : 0 ≤ 2 * max M_0 0 := mul_nonneg zero_le_two (le_max_right M_0 0)
  have hpt : ∀ θ ∈ Icc (-1 : ℝ) 1,
      aT s * deriv aT s * ux_θ θ ^ 2 ≤ (2 * max M_0 0 / α_0) * g θ := by
    intro θ _
    have hd_le : deriv aT s ≤ max M_0 0 := (le_abs_self _).trans (hM0.trans (le_max_left _ _))
    have h1 : aT s * deriv aT s * ux_θ θ ^ 2 ≤ aT s * max M_0 0 * ux_θ θ ^ 2 := by gcongr
    have h2 : aT s * max M_0 0 * ux_θ θ ^ 2 =
        (2 * max M_0 0 / aT s) * (2⁻¹ * (aT s ^ 2 * ux_θ θ ^ 2)) := by field_simp
    have h3 : (2 * max M_0 0 / aT s) * (2⁻¹ * (aT s ^ 2 * ux_θ θ ^ 2)) ≤
        (2 * max M_0 0 / α_0) * g θ := by
      refine mul_le_mul (div_le_div₀ hmax_nn le_rfl hα0 ha_ge) ?_ (by positivity) (by positivity)
      dsimp only [g, ut_θ, ux_θ, x_of]
      nlinarith [sq_nonneg (deriv (fun r ↦ u r (x₀ + Rs * θ)) s)]
    exact h1.trans (h2.trans_le h3)
  have hint_le : ∫ θ in (-1 : ℝ)..(1 : ℝ), aT s * deriv aT s * ux_θ θ ^ 2 ≤
      ∫ θ in (-1 : ℝ)..(1 : ℝ), (2 * max M_0 0 / α_0) * g θ :=
    intervalIntegral.integral_mono_on (by norm_num)
      ((continuous_const.mul (hux_c.pow 2)).intervalIntegrable (-1) 1)
      ((hg_c.const_mul _).intervalIntegrable (-1) 1) hpt
  rw [intervalIntegral.integral_const_mul (r := 2 * max M_0 0 / α_0)] at hint_le
  have hmul := mul_le_mul_of_nonneg_left hint_le hRs.le
  rw [hsplit]; linarith

private lemma cone_vanish_of_init_zero {a : ℝ → ℝ} (ha : ContDiffOn ℝ 1 a (Ici 0))
    (ha_pos : ∀ t ≥ 0, 0 < a t) {u : ℝ → ℝ → ℝ} (hu : ContDiff ℝ 2 (Function.uncurry u))
    (hpde : ∀ t > 0, ∀ x : ℝ,
      deriv (fun s ↦ deriv (fun r ↦ u r x) s) t - a t ^ 2 * deriv (deriv (u t)) x = 0)
    {t₀ x₀ R₀ : ℝ} (ht₀ : 0 < t₀) (hR₀ : 0 < R₀) {c : ℝ → ℝ} (hc_cont : Continuous c)
    (hc_ge : ∀ t ≥ 0, a t ≤ c t)
    (hinit : ∀ x ∈ Icc (x₀ - (R₀ + ∫ s in (0 : ℝ)..t₀, c s))
      (x₀ + (R₀ + ∫ s in (0 : ℝ)..t₀, c s)),
      u 0 x = 0 ∧ deriv (fun s ↦ u s x) 0 = 0 ∧ deriv (u 0) x = 0) :
    u t₀ x₀ = 0 ∧ deriv (fun s ↦ u s x₀) t₀ = 0 ∧ deriv (u t₀) x₀ = 0 := by
  let aT := TimeVarWave.extendPosWaveSpeed a
  have haT : ContDiff ℝ 1 aT := TimeVarWave.contDiff_extendPosWaveSpeed ha ha_pos
  have haT_pos : ∀ s : ℝ, 0 < aT s := TimeVarWave.extendPosWaveSpeed_pos ha_pos
  have hpde_all : ∀ s ≥ 0, ∀ x : ℝ,
      fderiv ℝ (fderiv ℝ (Function.uncurry u)) (s, x) (1, 0) (1, 0) =
        aT s ^ 2 * fderiv ℝ (fderiv ℝ (Function.uncurry u)) (s, x) (0, 1) (0, 1) := by
    intro s hs x
    have hcont_eq : Continuous (fun r : ℝ ↦
        fderiv ℝ (fderiv ℝ (Function.uncurry u)) (r, x) (1, 0) (1, 0) -
          aT r ^ 2 * fderiv ℝ (fderiv ℝ (Function.uncurry u)) (r, x) (0, 1) (0, 1)) :=
      ((continuous_sndFDeriv_apply hu (1, 0) (1, 0)).comp
        (continuous_id.prodMk continuous_const)).sub
        ((haT.continuous.pow 2).mul ((continuous_sndFDeriv_apply hu (0, 1) (0, 1)).comp
          (continuous_id.prodMk continuous_const)))
    have hpos_eq : ∀ r ∈ Ioi (0 : ℝ),
        fderiv ℝ (fderiv ℝ (Function.uncurry u)) (r, x) (1, 0) (1, 0) -
          aT r ^ 2 * fderiv ℝ (fderiv ℝ (Function.uncurry u)) (r, x) (0, 1) (0, 1) = 0 := by
      intro r hr
      have h1 := hpde r hr x
      rw [(hasDerivAt_ut_time hu r x).deriv, (hasDerivAt_ux_space hu r x).deriv] at h1
      simpa only [aT, TimeVarWave.extendPosWaveSpeed_of_nonneg a (le_of_lt hr)] using h1
    have hcl : s ∈ closure (Ioi (0 : ℝ)) := by rw [closure_Ioi]; exact hs
    have hclosed : IsClosed {r : ℝ |
        fderiv ℝ (fderiv ℝ (Function.uncurry u)) (r, x) (1, 0) (1, 0) -
          aT r ^ 2 * fderiv ℝ (fderiv ℝ (Function.uncurry u)) (r, x) (0, 1) (0, 1) = 0} :=
      isClosed_eq hcont_eq continuous_const
    exact sub_eq_zero.mp (hclosed.closure_subset_iff.mpr (fun r hr ↦ hpos_eq r hr) hcl)
  obtain ⟨t_m, _, hmin⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := t₀)).exists_isMinOn
    ⟨0, le_rfl, ht₀.le⟩ haT.continuous.continuousOn
  obtain ⟨M_0, hM0⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := t₀)).exists_bound_of_continuousOn
    (haT.continuous_deriv le_rfl).continuousOn
  let R : ℝ → ℝ := fun r ↦ R₀ + ∫ s in r..t₀, c s
  have hR_pos (s : ℝ) (hs : s ∈ Icc 0 t₀) : 0 < R s := by
    have hnn : 0 ≤ ∫ r in s..t₀, c r :=
      intervalIntegral.integral_nonneg hs.2 fun r hr ↦ (haT_pos r).le.trans
        (by dsimp only [aT]; rw [TimeVarWave.extendPosWaveSpeed_of_nonneg a (hs.1.trans hr.1)]
            exact hc_ge r (hs.1.trans hr.1))
    dsimp only [R]; linarith
  obtain ⟨hE_cont, hE_deriv⟩ := coneEnergy_hasDerivAt (x₀ := x₀) haT hc_cont hu hpde_all ht₀
  have hE0 : coneEnergy aT u x₀ R 0 = 0 := by
    dsimp only [coneEnergy]
    have h0 : ∫ θ in (-1 : ℝ)..(1 : ℝ),
        2⁻¹ * (deriv (fun r ↦ u r (x₀ + R 0 * θ)) 0 ^ 2 +
          aT 0 ^ 2 * deriv (u 0) (x₀ + R 0 * θ) ^ 2) = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun θ hθ ↦ ?_,
        intervalIntegral.integral_zero]
      rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hθ
      have hmem : x₀ + R 0 * θ ∈ Icc (x₀ - (R₀ + ∫ s in (0 : ℝ)..t₀, c s))
          (x₀ + (R₀ + ∫ s in (0 : ℝ)..t₀, c s)) := by
        have hR0p : 0 < R 0 := hR_pos 0 ⟨le_rfl, ht₀.le⟩
        dsimp only [R] at hR0p ⊢
        constructor <;> nlinarith [hθ.1, hθ.2]
      obtain ⟨_, hut0, hux0⟩ := hinit _ hmem
      rw [hut0, hux0]; ring
    rw [h0, mul_zero]
  have hE_zero (t : ℝ) (ht : t ∈ Icc 0 t₀) : coneEnergy aT u x₀ R t = 0 := by
    have hle := gronwall_of_hasDerivAt_le hE_cont hE_deriv
      (fun s hs ↦ by
        have hs_cc := Ioo_subset_Icc_self hs
        have hM0' : |deriv aT s| ≤ M_0 := by simpa [Real.norm_eq_abs] using hM0 s hs_cc
        have hcs' : aT s ≤ c s := by
          dsimp only [aT]; rw [TimeVarWave.extendPosWaveSpeed_of_nonneg a hs_cc.1]
          exact hc_ge s hs_cc.1
        exact coneEnergy_integrand_bound haT_pos hu (hR_pos s hs_cc) (haT_pos t_m)
          s (hmin hs_cc) hcs' hM0') ht
    rw [hE0, zero_mul] at hle
    have hnn : 0 ≤ coneEnergy aT u x₀ R t := mul_nonneg (hR_pos t ht).le
      (intervalIntegral.integral_nonneg (by norm_num) fun θ _ ↦ by positivity)
    exact le_antisymm hle hnn
  have h0_at_t (t : ℝ) (ht : t ∈ Icc 0 t₀) :
      deriv (fun s ↦ u s x₀) t = 0 ∧ deriv (u t) x₀ = 0 := by
    have hEz := hE_zero t ht
    dsimp only [coneEnergy] at hEz
    have hint_z := (mul_eq_zero.mp hEz).resolve_left (hR_pos t ht).ne'
    let phi : ℝ → ℝ := fun θ ↦
      2⁻¹ * (deriv (fun r ↦ u r (x₀ + R t * θ)) t ^ 2 + aT t ^ 2 * deriv (u t) (x₀ + R t * θ) ^ 2)
    have hcont_t : Continuous phi := by
      have hut_c : Continuous (fun θ : ℝ ↦ deriv (fun r ↦ u r (x₀ + R t * θ)) t) := by
        rw [show (fun θ : ℝ ↦ deriv (fun r ↦ u r (x₀ + R t * θ)) t) =
            fun θ ↦ fderiv ℝ (Function.uncurry u) (t, x₀ + R t * θ) (1, 0) from
          funext fun θ ↦ (hasDerivAt_fst_of_contDiff_two hu t (x₀ + R t * θ)).deriv]
        exact ((hu.continuous_fderiv two_ne_zero).clm_apply continuous_const).comp
          (continuous_const.prodMk (continuous_const.add (continuous_const.mul continuous_id)))
      have hux_c : Continuous (fun θ : ℝ ↦ deriv (u t) (x₀ + R t * θ)) := by
        rw [show (fun θ : ℝ ↦ deriv (u t) (x₀ + R t * θ)) =
            fun θ ↦ fderiv ℝ (Function.uncurry u) (t, x₀ + R t * θ) (0, 1) from
          funext fun θ ↦ (hasDerivAt_snd_of_contDiff_two hu t (x₀ + R t * θ)).deriv]
        exact ((hu.continuous_fderiv two_ne_zero).clm_apply continuous_const).comp
          (continuous_const.prodMk (continuous_const.add (continuous_const.mul continuous_id)))
      exact continuous_const.mul ((hut_c.pow 2).add (continuous_const.mul (hux_c.pow 2)))
    rw [intervalIntegral.integral_of_le (by norm_num)] at hint_z
    have hae : phi =ᵐ[volume.restrict (Ioc (-1 : ℝ) 1)] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun θ ↦ by dsimp only [phi]; positivity)
        hcont_t.integrableOn_Ioc).mp hint_z
    have hg0 : phi 0 = 0 := by
      by_contra hne
      have hpos : 0 < phi 0 := lt_of_le_of_ne (by dsimp only [phi]; positivity) (Ne.symm hne)
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (hcont_t.continuousAt (x := (0 : ℝ)))
        (phi 0 / 2) (half_pos hpos)
      let ε := min δ (1 / 2)
      have hε : 0 < ε := lt_min hδ_pos (by norm_num)
      have hopen : IsOpen {θ : ℝ | phi θ ≠ 0} := isOpen_ne_fun hcont_t continuous_const
      have hsub : Ioo (-ε) ε ⊆ {θ : ℝ | phi θ ≠ 0} ∩ Ioc (-1 : ℝ) 1 := by
        intro θ hθ
        have hθ_abs : |θ| < δ := (abs_lt.mpr hθ).trans_le (min_le_left _ _)
        have hθ_half : |θ| < 1 / 2 := (abs_lt.mpr hθ).trans_le (min_le_right _ _)
        refine ⟨?_, ⟨by linarith [(abs_lt.mp hθ_half).1], by linarith [(abs_lt.mp hθ_half).2]⟩⟩
        have hd := hδ (x := θ) (by simpa [Real.dist_eq] using hθ_abs)
        rw [Real.dist_eq, abs_sub_lt_iff] at hd
        intro h0; rw [h0] at hd; linarith
      have hmeas0 : volume.restrict (Ioc (-1 : ℝ) 1) {θ | phi θ ≠ 0} = 0 := ae_iff.mp hae
      rw [Measure.restrict_apply hopen.measurableSet] at hmeas0
      have hpos_m : 0 < volume (Ioo (-ε) ε) := by
        rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (by linarith)
      exact hpos_m.ne' (le_antisymm ((measure_mono hsub).trans hmeas0.le) bot_le)
    dsimp only [phi] at hg0
    rw [mul_zero, add_zero] at hg0
    have h1 : deriv (fun s ↦ u s x₀) t ^ 2 + aT t ^ 2 * deriv (u t) x₀ ^ 2 = 0 := by linarith
    have hut_z : deriv (fun s ↦ u s x₀) t = 0 := by
      nlinarith [sq_nonneg (deriv (u t) x₀), sq_nonneg (aT t)]
    have hux_z : deriv (u t) x₀ = 0 := by
      have ha2 : 0 < aT t ^ 2 := sq_pos_of_pos (haT_pos t)
      rw [hut_z, sq, zero_mul, zero_add] at h1
      exact sq_eq_zero_iff.mp ((mul_eq_zero.mp h1).resolve_left ha2.ne')
    exact ⟨hut_z, hux_z⟩
  have hu_t0 : u t₀ x₀ = 0 := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ hasDerivAt_fst_of_contDiff_two hu s x₀)
      ((by
        have h_ut_cont : Continuous (fun s : ℝ ↦ deriv (fun r ↦ u r x₀) s) :=
          continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_ut_time hu s x₀).continuousAt
        have h_eq : (fun s : ℝ ↦ fderiv ℝ (Function.uncurry u) (s, x₀) (1, 0)) =
            fun s ↦ deriv (fun r ↦ u r x₀) s :=
          funext fun s ↦ (hasDerivAt_fst_of_contDiff_two hu s x₀).deriv.symm
        rwa [h_eq] :
          Continuous (fun s : ℝ ↦ fderiv ℝ (Function.uncurry u) (s, x₀) (1, 0))).intervalIntegrable
        0 t₀)
    have hint0 : ∫ s in (0 : ℝ)..t₀, fderiv ℝ (Function.uncurry u) (s, x₀) (1, 0) = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun s hs ↦ ?_,
        intervalIntegral.integral_zero]
      rw [uIcc_of_le ht₀.le] at hs
      rw [← (hasDerivAt_fst_of_contDiff_two hu s x₀).deriv]
      exact (h0_at_t s hs).1
    rw [hint0] at hftc
    have hmem0 : x₀ ∈ Icc (x₀ - (R₀ + ∫ s in (0 : ℝ)..t₀, c s))
        (x₀ + (R₀ + ∫ s in (0 : ℝ)..t₀, c s)) := by
      have hR0p : 0 < R 0 := hR_pos 0 ⟨le_rfl, ht₀.le⟩
      dsimp only [R] at hR0p ⊢; constructor <;> linarith
    obtain ⟨hu0, _, _⟩ := hinit x₀ hmem0
    linarith [hftc]
  exact ⟨hu_t0, h0_at_t t₀ ⟨ht₀.le, le_rfl⟩⟩

/-- Uniqueness of classical `C²` solutions on `[0, ∞) × ℝ`: any two classical solutions with the
same initial data `(u₀, u₁)` coincide for all `t ≥ 0` and `x : ℝ`. -/
theorem eq_on_nonneg_of_isClassicalWaveSolution {a : ℝ → ℝ} (ha : ContDiffOn ℝ 1 a (Ici 0))
    (ha_pos : ∀ t ≥ 0, 0 < a t) {u₀ u₁ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}
    (hu : IsClassicalWaveSolution a u₀ u₁ u) (hv : IsClassicalWaveSolution a u₀ u₁ v)
    {t : ℝ} (ht : 0 ≤ t) (x : ℝ) : u t x = v t x := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [hu.2.2.1 x, hv.2.2.1 x]
  · let w : ℝ → ℝ → ℝ := fun s y ↦ u s y - v s y
    have hw_c2 : ContDiff ℝ 2 (Function.uncurry w) := hu.1.sub hv.1
    have hw_pde : ∀ s > 0, ∀ y : ℝ,
        deriv (fun r ↦ deriv (fun q ↦ w q y) r) s - a s ^ 2 * deriv (deriv (w s)) y = 0 := by
      intro s hs y
      have hd1 (y' : ℝ) : deriv (fun q ↦ w q y') =
          fun r ↦ deriv (fun q ↦ u q y') r - deriv (fun q ↦ v q y') r :=
        funext fun r ↦ deriv_sub ((hasDerivAt_fst_of_contDiff_two hu.1 r y').differentiableAt)
          ((hasDerivAt_fst_of_contDiff_two hv.1 r y').differentiableAt)
      have hd2 : deriv (fun r ↦ deriv (fun q ↦ w q y) r) s =
          deriv (fun r ↦ deriv (fun q ↦ u q y) r) s -
            deriv (fun r ↦ deriv (fun q ↦ v q y) r) s := by
        rw [hd1 y]
        exact deriv_sub ((hasDerivAt_ut_time hu.1 s y).differentiableAt)
          ((hasDerivAt_ut_time hv.1 s y).differentiableAt)
      have hx1 : deriv (w s) = fun y' ↦ deriv (u s) y' - deriv (v s) y' :=
        funext fun y' ↦ deriv_sub ((hasDerivAt_snd_of_contDiff_two hu.1 s y').differentiableAt)
          ((hasDerivAt_snd_of_contDiff_two hv.1 s y').differentiableAt)
      have hx2 : deriv (deriv (w s)) y = deriv (deriv (u s)) y - deriv (deriv (v s)) y := by
        rw [hx1]
        exact deriv_sub ((hasDerivAt_ux_space hu.1 s y).differentiableAt)
          ((hasDerivAt_ux_space hv.1 s y).differentiableAt)
      rw [hd2, hx2]
      linarith [hu.2.1 s hs y, hv.2.1 s hs y]
    have hw_init : ∀ y : ℝ, w 0 y = 0 ∧ deriv (fun s ↦ w s y) 0 = 0 ∧ deriv (w 0) y = 0 := by
      intro y
      refine ⟨sub_eq_zero.mpr ((hu.2.2.1 y).trans (hv.2.2.1 y).symm), ?_, ?_⟩
      · change deriv ((fun s ↦ u s y) - (fun s ↦ v s y)) 0 = 0
        rw [deriv_sub ((hasDerivAt_fst_of_contDiff_two hu.1 0 y).differentiableAt)
          ((hasDerivAt_fst_of_contDiff_two hv.1 0 y).differentiableAt), hu.2.2.2 y, hv.2.2.2 y,
          sub_self]
      · change deriv (u 0 - v 0) y = 0
        rw [deriv_sub ((hasDerivAt_snd_of_contDiff_two hu.1 0 y).differentiableAt)
          ((hasDerivAt_snd_of_contDiff_two hv.1 0 y).differentiableAt),
          show u 0 = u₀ from funext hu.2.2.1, show v 0 = u₀ from funext hv.2.2.1, sub_self]
    have hae := TimeVarWave.contDiff_extendPosWaveSpeed ha ha_pos
    have hvan := cone_vanish_of_init_zero (x₀ := x) ha ha_pos hw_c2 hw_pde ht_pos zero_lt_one
      hae.continuous (fun s hs ↦ by rw [TimeVarWave.extendPosWaveSpeed_of_nonneg a hs])
      (fun y _ ↦ hw_init y)
    exact sub_eq_zero.mp hvan.1

/-- Any classical solution agrees with `waveSol a u₀ u₁` on `[0, ∞) × ℝ`. -/
theorem eq_waveSol_of_isClassicalWaveSolution {a : ℝ → ℝ} (ha : ContDiffOn ℝ 1 a (Ici 0))
    (ha_pos : ∀ t ≥ 0, 0 < a t) {u₀ u₁ : ℝ → ℝ} (hu₀ : IsTestFunction u₀)
    (hu₁ : IsTestFunction u₁) {u : ℝ → ℝ → ℝ} (hu : IsClassicalWaveSolution a u₀ u₁ u)
    {t : ℝ} (ht : 0 ≤ t) (x : ℝ) : u t x = waveSol a u₀ u₁ t x :=
  eq_on_nonneg_of_isClassicalWaveSolution ha ha_pos hu
    (isClassicalWaveSolution_waveSol ha ha_pos hu₀ hu₁) ht x

/-- Finite speed of propagation (Section 1): if `support u₀ ∪ support u₁ ⊆ [-L, L]`, then for all
`t ≥ 0` and `|x| > L + ∫_0^t a(s) ds`, `waveSol a u₀ u₁` and its first partials vanish. -/
theorem waveSol_eq_zero_of_abs_gt {a : ℝ → ℝ} (ha : ContDiffOn ℝ 1 a (Ici 0))
    (ha_pos : ∀ t ≥ 0, 0 < a t) {u₀ u₁ : ℝ → ℝ} (hu₀ : IsTestFunction u₀)
    (hu₁ : IsTestFunction u₁) {L : ℝ} (hsupp₀ : support u₀ ⊆ Icc (-L) L)
    (hsupp₁ : support u₁ ⊆ Icc (-L) L) {t x : ℝ} (ht : 0 ≤ t)
    (hx : L + ∫ s in (0 : ℝ)..t, a s < |x|) :
    waveSol a u₀ u₁ t x = 0 ∧ deriv (fun s ↦ waveSol a u₀ u₁ s x) t = 0 ∧
      deriv (waveSol a u₀ u₁ t) x = 0 := by
  have hcl := isClassicalWaveSolution_waveSol ha ha_pos hu₀ hu₁
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp only [intervalIntegral.integral_same, add_zero] at hx
    have hx_not : x ∉ Icc (-L) L := fun h ↦ by linarith [abs_le.mpr ⟨h.1, h.2⟩]
    have hu0 : u₀ x = 0 := by by_contra h; exact hx_not (hsupp₀ (mem_support.mpr h))
    have hu1 : u₁ x = 0 := by by_contra h; exact hx_not (hsupp₁ (mem_support.mpr h))
    refine ⟨(hcl.2.2.1 x).trans hu0, (hcl.2.2.2 x).trans hu1, ?_⟩
    rw [show waveSol a u₀ u₁ 0 = u₀ from funext hcl.2.2.1]
    have hev : u₀ =ᶠ[𝓝 x] (fun _ : ℝ ↦ (0 : ℝ)) := Filter.eventually_of_mem
      (isOpen_compl_iff.mpr isClosed_Icc |>.mem_nhds hx_not) fun y hy ↦ by
        by_contra h; exact hy (hsupp₀ (mem_support.mpr h))
    rw [hev.deriv_eq, deriv_const]
  · let aT := TimeVarWave.extendPosWaveSpeed a
    have haT := TimeVarWave.contDiff_extendPosWaveSpeed ha ha_pos
    have hint_eq : ∫ s in (0 : ℝ)..t, aT s = ∫ s in (0 : ℝ)..t, a s :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le ht_pos.le] at hs
        exact TimeVarWave.extendPosWaveSpeed_of_nonneg a hs.1
    let R₀ := (|x| - (L + ∫ s in (0 : ℝ)..t, a s)) / 2
    have hR₀ : 0 < R₀ := by dsimp only [R₀]; linarith
    refine cone_vanish_of_init_zero (x₀ := x) ha ha_pos hcl.1 hcl.2.1 ht_pos hR₀ haT.continuous
      (fun s hs ↦ by rw [TimeVarWave.extendPosWaveSpeed_of_nonneg a hs]) fun y hy ↦ ?_
    have hy_not : y ∉ Icc (-L) L := by
      rw [hint_eq] at hy
      rcases le_or_gt 0 x with hx_nn | hx_neg
      · have hx' : L + ∫ s in (0 : ℝ)..t, a s < x := by rwa [abs_of_nonneg hx_nn] at hx
        have hR0' : R₀ = (x - (L + ∫ s in (0 : ℝ)..t, a s)) / 2 := by
          dsimp only [R₀]; rw [abs_of_nonneg hx_nn]
        intro h; linarith [hy.1, h.2]
      · have hx' : L + ∫ s in (0 : ℝ)..t, a s < -x := by rwa [abs_of_neg hx_neg] at hx
        have hR0' : R₀ = (-x - (L + ∫ s in (0 : ℝ)..t, a s)) / 2 := by
          dsimp only [R₀]; rw [abs_of_neg hx_neg]
        intro h; linarith [hy.2, h.1]
    have hy0 : u₀ y = 0 := by by_contra h; exact hy_not (hsupp₀ (mem_support.mpr h))
    have hy1 : u₁ y = 0 := by by_contra h; exact hy_not (hsupp₁ (mem_support.mpr h))
    refine ⟨(hcl.2.2.1 y).trans hy0, (hcl.2.2.2 y).trans hy1, ?_⟩
    rw [show waveSol a u₀ u₁ 0 = u₀ from funext hcl.2.2.1]
    have hev : u₀ =ᶠ[𝓝 y] (fun _ : ℝ ↦ (0 : ℝ)) := Filter.eventually_of_mem
      (isOpen_compl_iff.mpr isClosed_Icc |>.mem_nhds hy_not) fun z hz ↦ by
        by_contra h; exact hz (hsupp₀ (mem_support.mpr h))
    rw [hev.deriv_eq, deriv_const]

/-- Under **(A.1)** (`a_m := waveSpeedSup a < ∞`), `waveSol a u₀ u₁` propagates with uniform
finite speed `a_m`: `support (waveSol a u₀ u₁ t) ⊆ [-L - a_m t, L + a_m t]` for all `t ≥ 0`. -/
theorem support_waveSol_subset {a : ℝ → ℝ} (ha : WaveSpeedA1 a) {u₀ u₁ : ℝ → ℝ}
    (hu₀ : IsTestFunction u₀) (hu₁ : IsTestFunction u₁) {L : ℝ}
    (hsupp₀ : support u₀ ⊆ Icc (-L) L) (hsupp₁ : support u₁ ⊆ Icc (-L) L) {t : ℝ} (ht : 0 ≤ t) :
    support (waveSol a u₀ u₁ t) ⊆ Icc (-L - waveSpeedSup a * t) (L + waveSpeedSup a * t) := by
  intro x hx
  have hint_le : ∫ s in (0 : ℝ)..t, a s ≤ waveSpeedSup a * t := by
    have h1 := intervalIntegral.integral_mono_on (μ := volume) ht
      ((ha.1.continuousOn.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc ht)
      intervalIntegrable_const fun s hs ↦ le_waveSpeedSup ha hs.1
    simpa [smul_eq_mul, mul_comm] using h1
  have habs : |x| ≤ L + ∫ s in (0 : ℝ)..t, a s := by
    by_contra hgt
    have hgt' : L + ∫ s in (0 : ℝ)..t, a s < |x| := not_le.mp hgt
    exact mem_support.mp hx (waveSol_eq_zero_of_abs_gt ha.1 ha.2.1 hu₀ hu₁ hsupp₀ hsupp₁ ht hgt').1
  have habs' := abs_le.mp (habs.trans (add_le_add_right hint_le L))
  exact ⟨by linarith [habs'.1], by linarith [habs'.2]⟩

end LightCone

/-! ### 3. Zero-Velocity-Moment Equivalence and Odd Initial Velocity -/

/-- For `u₁ ∈ C₀^∞(ℝ)`, `v₁ ∈ L²(ℝ)` holds if and only if the zero-order velocity moment
`∫ x, u₁(x) dx` vanishes (Section 1, lines 193–201). -/
theorem memLp_spatialAntideriv_iff_integral_eq_zero {u₁ : ℝ → ℝ} (hu₁ : IsTestFunction u₁) :
    MemLp (spatialAntideriv u₁) 2 volume ↔ ∫ x : ℝ, u₁ x = 0 := by
  obtain ⟨L, hL, hsupp⟩ := hu₁.exists_support_subset_Icc
  have hconst : ∀ x > 2 * L, spatialAntideriv u₁ x = ∫ y : ℝ, u₁ y := by
    intro x hx
    rw [spatialAntideriv_eq_intervalIntegral hu₁.integrable hsupp (a := -(L + 1)) (by linarith),
      intervalIntegral.integral_of_le (by linarith)]
    refine setIntegral_eq_integral_of_forall_compl_eq_zero (f := u₁) fun y hy ↦ ?_
    by_contra hy0
    have hm := hsupp (mem_support.mpr hy0)
    exact hy ⟨by linarith [hm.1], by linarith [hm.2]⟩
  constructor
  · intro hv₁
    by_contra hc0
    have hnot : ¬Integrable (fun _ : ℝ ↦ (∫ y : ℝ, u₁ y) ^ 2) (volume.restrict (Ioi (2 * L))) := by
      rw [integrable_const_iff, isFiniteMeasure_iff, Measure.restrict_apply_univ]
      rintro (h0 | htop)
      · exact hc0 (sq_eq_zero_iff.mp h0)
      · simp [Real.volume_Ioi] at htop
    have hint_sq : IntegrableOn (fun x : ℝ ↦ spatialAntideriv u₁ x ^ 2) (Ioi (2 * L)) volume :=
      ((memLp_two_iff_integrable_sq hv₁.aestronglyMeasurable).mp hv₁).integrableOn
    refine hnot (hint_sq.congr_fun (fun x hx ↦ ?_) measurableSet_Ioi)
    dsimp only; rw [hconst x hx]
  · intro hc0
    have hsupp_v : support (spatialAntideriv u₁) ⊆ Icc (-(2 * L + 1)) (2 * L + 1) := by
      intro x hx
      by_contra hnot
      have hcases : x < -(2 * L + 1) ∨ 2 * L + 1 < x := by
        by_contra h
        push Not at h
        exact hnot ⟨h.1, h.2⟩
      rcases hcases with hlt | hgt
      · exact mem_support.mp hx (spatialAntideriv_eq_zero_of_lt hsupp (by linarith))
      · exact mem_support.mp hx ((hconst x (by linarith)).trans hc0)
    have hcomp : HasCompactSupport (spatialAntideriv u₁) :=
      HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsupp_v
    exact (contDiff_spatialAntideriv hu₁).continuous.memLp_of_hasCompactSupport hcomp

/-- When `u₁ ∈ C₀^∞(ℝ)` has vanishing zero-order moment `∫ u₁ = 0`, `v₁ ∈ C₀^∞(ℝ)` and
`lim_{x → ∞} v₁(x) = 0` (Section 1, line 199). -/
theorem isTestFunction_spatialAntideriv_of_integral_eq_zero {u₁ : ℝ → ℝ} (hu₁ : IsTestFunction u₁)
    (hc0 : ∫ x : ℝ, u₁ x = 0) :
    IsTestFunction (spatialAntideriv u₁) ∧ Tendsto (spatialAntideriv u₁) atTop (𝓝 0) := by
  obtain ⟨L, hL, hsupp⟩ := hu₁.exists_support_subset_Icc
  have hsupp_v : support (spatialAntideriv u₁) ⊆ Icc (-(L + 1)) (L + 1) := by
    intro x hx
    by_contra hnot
    have hcases : x < -(L + 1) ∨ L + 1 < x := by
      by_contra h; push Not at h; exact hnot ⟨h.1, h.2⟩
    rcases hcases with hlt | hgt
    · exact mem_support.mp hx (spatialAntideriv_eq_zero_of_lt hsupp (by linarith))
    · have hval : spatialAntideriv u₁ x = 0 := by
        rw [spatialAntideriv_eq_intervalIntegral hu₁.integrable hsupp (a := -(L + 1)) (by linarith),
          intervalIntegral.integral_of_le (by linarith),
          setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
            by_contra hy0; have hm := hsupp (mem_support.mpr hy0)
            exact hy ⟨by linarith [hm.1], by linarith [hm.2]⟩]
        exact hc0
      exact mem_support.mp hx hval
  have hcomp : HasCompactSupport (spatialAntideriv u₁) :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsupp_v
  refine ⟨⟨contDiff_spatialAntideriv hu₁, hcomp⟩, ?_⟩
  refine tendsto_atTop_of_eventually_const (i₀ := L + 2) fun x hx ↦ ?_
  by_contra hne
  have hm := hsupp_v (mem_support.mpr hne)
  linarith [hm.2]

/-- Remark 1.1: If `u₁ ∈ C₀^∞(ℝ)` is odd about the origin (`∀ x, u₁ (-x) = -u₁ x`), then
`∫ u₁ = 0`, `v₁ ∈ C₀^∞(ℝ)`, and `v₁ ∈ L²(ℝ)`. -/
theorem memLp_spatialAntideriv_of_odd {u₁ : ℝ → ℝ} (hu₁ : IsTestFunction u₁)
    (hodd : ∀ x : ℝ, u₁ (-x) = -u₁ x) :
    ∫ x : ℝ, u₁ x = 0 ∧ IsTestFunction (spatialAntideriv u₁) ∧
      MemLp (spatialAntideriv u₁) 2 volume := by
  have hint0 : ∫ x : ℝ, u₁ x = 0 := by
    obtain ⟨L, hL, hsupp⟩ := hu₁.exists_support_subset_Icc
    have hint1 : ∫ x : ℝ, u₁ x = ∫ x in (-(L + 1))..(L + 1), u₁ x := by
      rw [intervalIntegral.integral_of_le (by linarith)]
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ ?_).symm
      by_contra hy0; have hm := hsupp (mem_support.mpr hy0)
      exact hy ⟨by linarith [hm.1], by linarith [hm.2]⟩
    have hint2 : ∫ x : ℝ, u₁ (-x) = ∫ x in (-(L + 1))..(L + 1), u₁ (-x) := by
      rw [intervalIntegral.integral_of_le (by linarith)]
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ ?_).symm
      by_contra hy0; have hm := hsupp (mem_support.mpr hy0)
      exact hy ⟨by linarith [hm.2], by linarith [hm.1]⟩
    have hneg : ∫ x : ℝ, u₁ (-x) = ∫ x : ℝ, u₁ x := by
      rw [hint2, hint1, intervalIntegral.integral_comp_neg]
      simp only [neg_neg]
    simp_rw [hodd, integral_neg] at hneg
    linarith
  exact ⟨hint0, (isTestFunction_spatialAntideriv_of_integral_eq_zero hu₁ hint0).1,
    (memLp_spatialAntideriv_iff_integral_eq_zero hu₁).mpr hint0⟩

end Papers.arxiv_2309_05986
