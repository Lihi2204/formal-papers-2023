module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Scott Pesme, Nicolas Flammarion,
   "Saddle-to-Saddle Dynamics in Diagonal Linear Networks", arXiv:2304.00488 (v1),
   https://arxiv.org/abs/2304.00488. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_00488.Setup
public import Papers.arxiv_2304_00488.ConstrainedMin
public import Papers.arxiv_2304_00488.GradientFlowMirror
public import Papers.arxiv_2304_00488.MirrorFlowBounds
public import Papers.arxiv_2304_00488.PathLengthBound

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.Gradient

/-!
# Arc-Length Reparametrization, Slowed Mirror Flow, and Potential Gradient Asymptotics

This module formalizes the arc-length time reparametrization of the accelerated gradient flow
(`Sections/rescaled.tex`, `Appendix/appendix.tex` §E) and Lemma 3 (`app:lemma:behaviour_nablaphia`)
from Scott Pesme and Nicolas Flammarion, *Saddle-to-Saddle Dynamics in Diagonal Linear Networks*
(`arXiv:2304.00488v1`) under standard Lean axioms:

1. **Arc-length time change `arcTime`** (`τ^α(t) = t + ∫₀^t ‖d/ds β̃_s^α‖ ds`), strict
   monotonicity, `1`-expansivity, differentiability, and bijectivity on `[0, ∞)`.
2. **Inverse clock `slowTime` (`t̂^α`) and slowed iterates `slowBeta` (`β̂^α`)**: `1`-Lipschitz
   regularity, speed conservation `d/dτ t̂^α(τ) + ‖d/dτ β̂^α(τ)‖ = 1` for `τ > 0`, explicit
   velocity formula (`app:eq:ode_betaa_hat_norm`), integral mirror equation (`eq:ode_betaa_hat`),
   arc-length identity, and path-length / time lower bounds.
3. **Lemma 3 (`app:lemma:behaviour_nablaphia`)**: limit behavior of `∇φ̃_α(β^α)` as `α → 0⁺`
   and `β^α → β`, characterizing limits inside `∂‖β‖₁`.

## Source correspondence

- `Sections/rescaled.tex` (lines 4–9) & `Appendix/appendix.tex` §E (`eq:ode_betaa_hat`,
  `app:eq:ode_betaa_hat_norm`, lines 503–586).
- `Appendix/appendix.tex` §F, Lemma 3 (`app:lemma:behaviour_nablaphia`, lines 777–800).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Finset Matrix MeasureTheory Metric Set Topology Real
open scoped BigOperators ContDiff InnerProductSpace NNReal

namespace Papers.arxiv_2304_00488

/-! ### 1. Continuous Speed Integrand and Arc-Length Time Map `arcTime` -/

/-- Continuous speed `2 ln(1/α) ‖√((β̃_t^α)^2 + α^4) ⊙ ∇L(β̃_t^α)‖` of `accelBeta` on `[0, ∞)`. -/
def accelSpeed {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (α t : ℝ) : ℝ :=
  2 * Real.log (1 / α) *
    ‖hadamard (WithLp.toLp 2 fun i : Fin d ↦ √(accelBeta X y α t i ^ 2 + α ^ 4))
      (quadGrad X y (accelBeta X y α t))‖

/-- Definitional equality for `accelSpeed`. -/
theorem accelSpeed_def {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (α t : ℝ) :
    accelSpeed X y α t =
      2 * Real.log (1 / α) *
        ‖hadamard (WithLp.toLp 2 fun i : Fin d ↦ √(accelBeta X y α t i ^ 2 + α ^ 4))
          (quadGrad X y (accelBeta X y α t))‖ := rfl

/-- Nonnegativity of `accelSpeed X y α t` for `α ∈ (0, 1)`. -/
theorem accelSpeed_nonneg {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) {α : ℝ} (hα : α ∈ Set.Ioo 0 1) (t : ℝ) :
    0 ≤ accelSpeed X y α t :=
  mul_nonneg (mul_nonneg zero_le_two (Real.log_pos (one_lt_one_div hα.1 hα.2)).le)
    (norm_nonneg _)

private lemma continuous_quadGrad_arc {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : Continuous (quadGrad X y) := by
  have hg : Continuous (gradient (quadLoss X y)) :=
    ((analyticOnNhd_quadLoss X y).contDiff (n := ∞)).continuous_gradient (by simp)
  exact hg.congr fun β ↦ gradient_quadLoss X y β

/-- Continuity of `accelSpeed X y α` on `[0, ∞)` for `α ∈ (0, 1)`. -/
theorem continuousOn_accelSpeed {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    ContinuousOn (accelSpeed X y α) (Set.Ici 0) := by
  have hβ := continuousOn_accelBeta X y hα
  have hgrad := continuous_quadGrad_arc X y
  have hcoord : ∀ i : Fin d, ContinuousOn
      (fun t ↦ √(accelBeta X y α t i ^ 2 + α ^ 4) * quadGrad X y (accelBeta X y α t) i)
      (Set.Ici 0) := fun i ↦ by
    have hβi : ContinuousOn (fun t ↦ accelBeta X y α t i) (Set.Ici 0) :=
      (PiLp.continuous_apply 2 (fun _ ↦ ℝ) i).comp_continuousOn hβ
    have hgi : ContinuousOn (fun t ↦ quadGrad X y (accelBeta X y α t) i) (Set.Ici 0) :=
      ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) i).comp hgrad).comp_continuousOn hβ
    exact ((hβi.pow 2).add continuousOn_const).sqrt.mul hgi
  have hvec : ContinuousOn
      (fun t ↦ hadamard (WithLp.toLp 2 fun i : Fin d ↦ √(accelBeta X y α t i ^ 2 + α ^ 4))
        (quadGrad X y (accelBeta X y α t))) (Set.Ici 0) :=
    (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp_continuousOn (continuousOn_pi.2 hcoord)
  exact continuousOn_const.mul hvec.norm

/-- For `α ∈ (0, 1)` and `t > 0`, `‖d/dt accelBeta X y α t‖` equals `accelSpeed X y α t`. -/
theorem norm_deriv_accelBeta_eq_accelSpeed {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) {α t : ℝ} (hα : α ∈ Set.Ioo 0 1) (ht : 0 < t) :
    ‖deriv (accelBeta X y α) t‖ = accelSpeed X y α t := by
  have hL : 0 ≤ Real.log (1 / α) := (Real.log_pos (one_lt_one_div hα.1 hα.2)).le
  rw [(hasDerivAt_accelBeta X y hα ht).deriv, norm_smul, Real.norm_of_nonpos (by linarith)]
  dsimp [accelSpeed]
  ring

/-- Arc-length clock reparametrization `τ^α(t) = t + ∫₀^t ‖d/ds β̃_s^α‖ ds`. -/
def arcTime {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin n))
    (α t : ℝ) : ℝ :=
  t + ∫ s in (0 : ℝ)..t, ‖deriv (accelBeta X y α) s‖

/-- Definitional equality for `arcTime`. -/
theorem arcTime_def {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin n))
    (α t : ℝ) :
    arcTime X y α t = t + ∫ s in (0 : ℝ)..t, ‖deriv (accelBeta X y α) s‖ := rfl

@[simp] theorem arcTime_zero {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (α : ℝ) :
    arcTime X y α 0 = 0 := by
  simp [arcTime]

/-- Representation of `arcTime X y α t` via the continuous integrand `accelSpeed` for `t ≥ 0`. -/
theorem arcTime_eq_integral_accelSpeed {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) {α t : ℝ} (hα : α ∈ Set.Ioo 0 1) (ht : 0 ≤ t) :
    arcTime X y α t = t + ∫ s in (0 : ℝ)..t, accelSpeed X y α s := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp [arcTime]
  · rw [arcTime_def, intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le ht,
      ← MeasureTheory.restrict_Ioo_eq_restrict_Ioc]
    congr 1
    exact setIntegral_congr_fun measurableSet_Ioo fun s hs ↦
      norm_deriv_accelBeta_eq_accelSpeed X y hα hs.1

/-- Increment formula `arcTime t₂ - arcTime t₁ = (t₂ - t₁) + ∫_{t₁}^{t₂} accelSpeed` for
`0 ≤ t₁ ≤ t₂`. -/
theorem arcTime_sub_eq {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) {α t₁ t₂ : ℝ} (hα : α ∈ Set.Ioo 0 1)
    (ht₁ : 0 ≤ t₁) (hle : t₁ ≤ t₂) :
    arcTime X y α t₂ - arcTime X y α t₁ =
      (t₂ - t₁) + ∫ s in t₁..t₂, accelSpeed X y α s := by
  have ht₂ : 0 ≤ t₂ := ht₁.trans hle
  rw [arcTime_eq_integral_accelSpeed X y hα ht₂, arcTime_eq_integral_accelSpeed X y hα ht₁]
  have hcont := continuousOn_accelSpeed X y hα
  have hcont1 : ContinuousOn (accelSpeed X y α) (Set.Icc 0 t₁) :=
    hcont.mono Set.Icc_subset_Ici_self
  have hcont2 : ContinuousOn (accelSpeed X y α) (Set.Icc t₁ t₂) :=
    hcont.mono (Set.Icc_subset_Ici_self.trans (Set.Ici_subset_Ici.2 ht₁))
  have hint1 : IntervalIntegrable (accelSpeed X y α) volume 0 t₁ :=
    hcont1.intervalIntegrable_of_Icc ht₁
  have hint2 : IntervalIntegrable (accelSpeed X y α) volume t₁ t₂ :=
    hcont2.intervalIntegrable_of_Icc hle
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
  linarith

/-- Lower bound `t₂ - t₁ ≤ arcTime t₂ - arcTime t₁` for `0 ≤ t₁ ≤ t₂`. -/
theorem sub_le_arcTime_sub {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) {α t₁ t₂ : ℝ} (hα : α ∈ Set.Ioo 0 1)
    (ht₁ : 0 ≤ t₁) (hle : t₁ ≤ t₂) :
    t₂ - t₁ ≤ arcTime X y α t₂ - arcTime X y α t₁ := by
  rw [arcTime_sub_eq X y hα ht₁ hle]
  have hnn : 0 ≤ ∫ s in t₁..t₂, accelSpeed X y α s :=
    intervalIntegral.integral_nonneg hle fun s _ ↦ accelSpeed_nonneg X y hα s
  linarith

/-- Lower bound `t ≤ arcTime X y α t` for `t ≥ 0` and `α ∈ (0, 1)`. -/
theorem le_arcTime {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin n))
    {α t : ℝ} (hα : α ∈ Set.Ioo 0 1) (ht : 0 ≤ t) :
    t ≤ arcTime X y α t := by
  simpa using sub_le_arcTime_sub X y hα le_rfl ht

/-- Strict monotonicity of `arcTime X y α` on `[0, ∞)` for `α ∈ (0, 1)`. -/
theorem strictMonoOn_arcTime {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    StrictMonoOn (arcTime X y α) (Set.Ici 0) := by
  intro t₁ ht₁ t₂ _ hlt
  linarith [sub_le_arcTime_sub X y hα ht₁ hlt.le]

/-- Continuity of `arcTime X y α` on `[0, ∞)` for `α ∈ (0, 1)`. -/
theorem continuousOn_arcTime {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    ContinuousOn (arcTime X y α) (Set.Ici 0) := by
  intro t ht
  have ht_nn : 0 ≤ t := ht
  have hcont_Icc : ContinuousOn (accelSpeed X y α) (Set.Icc 0 (t + 1)) :=
    (continuousOn_accelSpeed X y hα).mono Set.Icc_subset_Ici_self
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_Icc
  have hM_nn : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, by linarith⟩)
  let K : ℝ≥0 := ⟨1 + M, by positivity⟩
  have hlip : LipschitzOnWith K (arcTime X y α) (Set.Icc 0 (t + 1)) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro u hu v hv
    change dist (arcTime X y α u) (arcTime X y α v) ≤ (1 + M) * dist u v
    rw [Real.dist_eq, Real.dist_eq]
    have hstep : ∀ a ∈ Set.Icc 0 (t + 1), ∀ b ∈ Set.Icc 0 (t + 1), a ≤ b →
        arcTime X y α b - arcTime X y α a ≤ (1 + M) * (b - a) := by
      intro a ha b hb hab
      rw [arcTime_sub_eq X y hα ha.1 hab]
      have hint_ab : IntervalIntegrable (accelSpeed X y α) volume a b :=
        (hcont_Icc.mono (Set.Icc_subset_Icc ha.1 hb.2)).intervalIntegrable_of_Icc hab
      have hle_M : ∫ s in a..b, accelSpeed X y α s ≤ ∫ _ in a..b, M := by
        refine intervalIntegral.integral_mono_on hab hint_ab intervalIntegrable_const fun s hs ↦ ?_
        have hs' : s ∈ Set.Icc 0 (t + 1) := ⟨ha.1.trans hs.1, hs.2.trans hb.2⟩
        exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hM s hs')
      rw [intervalIntegral.integral_const, smul_eq_mul] at hle_M
      nlinarith
    rcases le_total u v with huv | hvu
    · have hmono := (strictMonoOn_arcTime X y hα).monotoneOn hu.1 hv.1 huv
      rw [abs_sub_comm, abs_sub_comm u v, abs_of_nonneg (sub_nonneg.2 hmono),
        abs_of_nonneg (sub_nonneg.2 huv)]
      exact hstep u hu v hv huv
    · have hmono := (strictMonoOn_arcTime X y hα).monotoneOn hv.1 hu.1 hvu
      rw [abs_of_nonneg (sub_nonneg.2 hmono), abs_of_nonneg (sub_nonneg.2 hvu)]
      exact hstep v hv u hu hvu
  have hmem : Set.Icc 0 (t + 1) ∈ 𝓝[Set.Ici 0] t := by
    rw [← Set.Ici_inter_Iic]
    exact inter_mem_nhdsWithin (Set.Ici 0) (Iic_mem_nhds (by linarith))
  exact (hlip.continuousOn t ⟨ht_nn, by linarith⟩).mono_of_mem_nhdsWithin hmem

/-- Derivative `d/dt arcTime X y α t = 1 + accelSpeed X y α t` for `t > 0` and `α ∈ (0, 1)`. -/
theorem hasDerivAt_arcTime {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) {α t : ℝ} (hα : α ∈ Set.Ioo 0 1) (ht : 0 < t) :
    HasDerivAt (arcTime X y α) (1 + accelSpeed X y α t) t := by
  have hcont := continuousOn_accelSpeed X y hα
  have hcont_t : ContinuousOn (accelSpeed X y α) (Set.Icc 0 t) :=
    hcont.mono Set.Icc_subset_Ici_self
  have hI : HasDerivAt (fun u ↦ u + ∫ s in (0 : ℝ)..u, accelSpeed X y α s)
      (1 + accelSpeed X y α t) t := by
    have h1 := hasDerivAt_id t
    have hint_t : IntervalIntegrable (accelSpeed X y α) volume 0 t :=
      hcont_t.intervalIntegrable_of_Icc ht.le
    have hmeas : StronglyMeasurableAtFilter (accelSpeed X y α) (𝓝 t) := by
      refine ⟨Set.Ioi 0, Ioi_mem_nhds ht, ?_⟩
      exact (hcont.mono Set.Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
    have hcat : ContinuousAt (accelSpeed X y α) t := hcont.continuousAt (Ici_mem_nhds ht)
    exact h1.add (intervalIntegral.integral_hasDerivAt_right hint_t hmeas hcat)
  refine hI.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with u hu
  exact arcTime_eq_integral_accelSpeed X y hα (le_of_lt hu)

/-- Divergence `arcTime X y α t → ∞` as `t → ∞` for `α ∈ (0, 1)`. -/
theorem tendsto_arcTime_atTop {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    Tendsto (arcTime X y α) atTop atTop :=
  tendsto_atTop_mono' atTop (eventually_ge_atTop 0 |>.mono fun _ ht ↦ le_arcTime X y hα ht)
    tendsto_id

/-! ### 2. Inverse Clock `slowTime` (`t̂^α`) and Slowed Iterates `slowBeta` (`β̂^α`) -/

/-- Inverse time `t̂^α(τ) = (τ^α)⁻¹(τ)` for `τ ≥ 0`, extended by `0` on `τ ≤ 0`. -/
def slowTime {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin n))
    (α τ : ℝ) : ℝ :=
  if τ ≤ 0 then 0 else sInf {t : ℝ | 0 ≤ t ∧ τ ≤ arcTime X y α t}

/-- Definitional equality for `slowTime`. -/
theorem slowTime_def {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin n))
    (α τ : ℝ) :
    slowTime X y α τ = if τ ≤ 0 then 0 else sInf {t : ℝ | 0 ≤ t ∧ τ ≤ arcTime X y α t} := rfl

@[simp] theorem slowTime_zero {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (α : ℝ) : slowTime X y α 0 = 0 := by
  simp [slowTime]

/-- Nonnegativity `0 ≤ slowTime X y α τ` for all `α, τ ∈ ℝ`. -/
theorem slowTime_nonneg {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin n))
    (α τ : ℝ) : 0 ≤ slowTime X y α τ := by
  dsimp [slowTime]
  split_ifs
  · exact le_rfl
  · exact Real.sInf_nonneg fun _ h ↦ h.1

/-- Right-inverse identity `arcTime X y α (slowTime X y α τ) = τ` for `τ ≥ 0` and `α ∈ (0, 1)`. -/
theorem arcTime_slowTime {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin n))
    {α τ : ℝ} (hα : α ∈ Set.Ioo 0 1) (hτ : 0 ≤ τ) :
    arcTime X y α (slowTime X y α τ) = τ := by
  rcases eq_or_lt_of_le hτ with rfl | hτ_pos
  · simp
  · let S : Set ℝ := {t : ℝ | 0 ≤ t ∧ τ ≤ arcTime X y α t}
    have hτ_mem : τ ∈ S := ⟨hτ_pos.le, le_arcTime X y hα hτ_pos.le⟩
    have hS_ne : S.Nonempty := ⟨τ, hτ_mem⟩
    have hS_bdd : BddBelow S := ⟨0, fun _ h ↦ h.1⟩
    have hS_closed : IsClosed S := by
      have hcont : ContinuousOn (arcTime X y α) (Set.Ici 0) := continuousOn_arcTime X y hα
      have hpre : S = (Set.Ici 0) ∩ (Set.Ici 0 ∩ arcTime X y α ⁻¹' Set.Ici τ) := by
        ext t; simp [S]
      rw [hpre]
      exact isClosed_Ici.inter (hcont.preimage_isClosed_of_isClosed isClosed_Ici isClosed_Ici)
    have ht_mem : sInf S ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
    have ht_eq : slowTime X y α τ = sInf S := by
      rw [slowTime_def, ite_eq_right (not_le.2 hτ_pos)]
    rw [ht_eq]
    refine le_antisymm ?_ ht_mem.2
    by_contra! hgt
    have hpos_t : 0 < sInf S := by
      by_contra! h0
      have h0eq : sInf S = 0 := le_antisymm h0 ht_mem.1
      rw [h0eq, arcTime_zero] at hgt
      linarith
    have hcat : ContinuousAt (arcTime X y α) (sInf S) :=
      (continuousOn_arcTime X y hα).continuousAt (Ici_mem_nhds hpos_t)
    have hev := hcat.eventually (Ioi_mem_nhds hgt)
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhds_iff.1 hev
    let t₁ := max 0 (sInf S - min (δ / 2) (sInf S / 2))
    have ht₁_mem : t₁ ∈ Metric.ball (sInf S) δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have hsub : sInf S - t₁ = min (δ / 2) (sInf S / 2) := by
        dsimp [t₁]
        rw [max_eq_right (sub_nonneg.2 ((min_le_right _ _).trans (half_le_self ht_mem.1)))]
        ring
      have hmin_pos : 0 < min (δ / 2) (sInf S / 2) := lt_min (half_pos hδ_pos) (half_pos hpos_t)
      have hmin_lt : min (δ / 2) (sInf S / 2) < δ :=
        (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
      exact ⟨by linarith, by linarith⟩
    have ht₁_S : t₁ ∈ S := ⟨le_max_left _ _, le_of_lt (hδ_ball ht₁_mem)⟩
    have ht₁_lt : t₁ < sInf S := by
      have hmin_pos : 0 < min (δ / 2) (sInf S / 2) := lt_min (half_pos hδ_pos) (half_pos hpos_t)
      exact max_lt hpos_t (sub_lt_self _ hmin_pos)
    exact (csInf_le hS_bdd ht₁_S).not_gt ht₁_lt

/-- Left-inverse identity `slowTime X y α (arcTime X y α t) = t` for `t ≥ 0` and `α ∈ (0, 1)`. -/
theorem slowTime_arcTime {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin n))
    {α t : ℝ} (hα : α ∈ Set.Ioo 0 1) (ht : 0 ≤ t) :
    slowTime X y α (arcTime X y α t) = t := by
  have hτ_nn : 0 ≤ arcTime X y α t := ht.trans (le_arcTime X y hα ht)
  exact (strictMonoOn_arcTime X y hα).injOn (slowTime_nonneg X y α _) ht
    (arcTime_slowTime X y hα hτ_nn)

/-- Strict positivity `0 < slowTime X y α τ` for `τ > 0` and `α ∈ (0, 1)`. -/
theorem slowTime_pos_of_pos {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin n))
    {α τ : ℝ} (hα : α ∈ Set.Ioo 0 1) (hτ : 0 < τ) :
    0 < slowTime X y α τ := by
  refine lt_of_le_of_ne (slowTime_nonneg X y α τ) ?_
  intro h0
  have h := arcTime_slowTime X y hα hτ.le
  rw [← h0, arcTime_zero] at h
  linarith

/-- Upper bound `slowTime X y α τ ≤ τ` for `τ ≥ 0` and `α ∈ (0, 1)`. -/
theorem slowTime_le_self {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin n))
    {α τ : ℝ} (hα : α ∈ Set.Ioo 0 1) (hτ : 0 ≤ τ) :
    slowTime X y α τ ≤ τ := by
  calc slowTime X y α τ ≤ arcTime X y α (slowTime X y α τ) :=
        le_arcTime X y hα (slowTime_nonneg X y α τ)
    _ = τ := arcTime_slowTime X y hα hτ

/-- Strict monotonicity of `slowTime X y α` on `[0, ∞)` for `α ∈ (0, 1)`. -/
theorem strictMonoOn_slowTime {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    StrictMonoOn (slowTime X y α) (Set.Ici 0) := by
  intro τ₁ hτ₁ τ₂ hτ₂ hlt
  by_contra! hle
  have h1 := (strictMonoOn_arcTime X y hα).monotoneOn
    (slowTime_nonneg X y α τ₂) (slowTime_nonneg X y α τ₁) hle
  rw [arcTime_slowTime X y hα hτ₂, arcTime_slowTime X y hα hτ₁] at h1
  linarith

/-- Non-expansiveness `slowTime τ₂ - slowTime τ₁ ≤ τ₂ - τ₁` for `0 ≤ τ₁ ≤ τ₂`. -/
theorem sub_le_sub_slowTime {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) {α τ₁ τ₂ : ℝ} (hα : α ∈ Set.Ioo 0 1)
    (hτ₁ : 0 ≤ τ₁) (hle : τ₁ ≤ τ₂) :
    slowTime X y α τ₂ - slowTime X y α τ₁ ≤ τ₂ - τ₁ := by
  have hτ₂ : 0 ≤ τ₂ := hτ₁.trans hle
  have ht_le : slowTime X y α τ₁ ≤ slowTime X y α τ₂ :=
    (strictMonoOn_slowTime X y hα).monotoneOn hτ₁ hτ₂ hle
  have hsub := sub_le_arcTime_sub X y hα (slowTime_nonneg X y α τ₁) ht_le
  rwa [arcTime_slowTime X y hα hτ₂, arcTime_slowTime X y hα hτ₁] at hsub

/-- `1`-Lipschitz regularity of `slowTime X y α` on `[0, ∞)` for `α ∈ (0, 1)`. -/
theorem lipschitzOnWith_slowTime {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    LipschitzOnWith 1 (slowTime X y α) (Set.Ici 0) := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro a ha b hb
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
  rcases le_total a b with hab | hba
  · have hmono := (strictMonoOn_slowTime X y hα).monotoneOn ha hb hab
    rw [abs_sub_comm, abs_sub_comm a b, abs_of_nonneg (sub_nonneg.2 hmono),
      abs_of_nonneg (sub_nonneg.2 hab)]
    exact sub_le_sub_slowTime X y hα ha hab
  · have hmono := (strictMonoOn_slowTime X y hα).monotoneOn hb ha hba
    rw [abs_of_nonneg (sub_nonneg.2 hmono), abs_of_nonneg (sub_nonneg.2 hba)]
    exact sub_le_sub_slowTime X y hα hb hba

/-- Continuity of `slowTime X y α` on `[0, ∞)` for `α ∈ (0, 1)`. -/
theorem continuousOn_slowTime {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    ContinuousOn (slowTime X y α) (Set.Ici 0) :=
  (lipschitzOnWith_slowTime X y hα).continuousOn

/-- Derivative `d/dτ slowTime X y α τ = (1 + accelSpeed X y α (slowTime X y α τ))⁻¹` for `τ > 0`. -/
theorem hasDerivAt_slowTime {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) {α τ : ℝ} (hα : α ∈ Set.Ioo 0 1) (hτ : 0 < τ) :
    HasDerivAt (slowTime X y α) (1 + accelSpeed X y α (slowTime X y α τ))⁻¹ τ := by
  have ht_pos : 0 < slowTime X y α τ := slowTime_pos_of_pos X y hα hτ
  have hf := hasDerivAt_arcTime X y hα ht_pos
  have hf_ne : 1 + accelSpeed X y α (slowTime X y α τ) ≠ 0 := by
    linarith [accelSpeed_nonneg X y hα (slowTime X y α τ)]
  have hg : ContinuousAt (slowTime X y α) τ :=
    (continuousOn_slowTime X y hα).continuousAt (Ici_mem_nhds hτ)
  have hfg : ∀ᶠ s in 𝓝 τ, arcTime X y α (slowTime X y α s) = s := by
    filter_upwards [Ioi_mem_nhds hτ] with s hs
    exact arcTime_slowTime X y hα (le_of_lt hs)
  exact hf.of_local_left_inverse hg hf_ne hfg

/-- Slowed-down prediction iterates `β̂^α(τ) = β̃^α(t̂^α(τ))`. -/
def slowBeta {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin n))
    (α τ : ℝ) : EuclideanSpace ℝ (Fin d) :=
  accelBeta X y α (slowTime X y α τ)

/-- Definitional equality for `slowBeta`. -/
theorem slowBeta_def {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin n))
    (α τ : ℝ) :
    slowBeta X y α τ = accelBeta X y α (slowTime X y α τ) := rfl

@[simp] theorem slowBeta_zero {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (α : ℝ) : slowBeta X y α 0 = 0 := by
  simp [slowBeta]

/-- Continuity of `slowBeta X y α` on `[0, ∞)` for `α ∈ (0, 1)`. -/
theorem continuousOn_slowBeta {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    ContinuousOn (slowBeta X y α) (Set.Ici 0) :=
  (continuousOn_accelBeta X y hα).comp (continuousOn_slowTime X y hα)
    fun τ _ ↦ slowTime_nonneg X y α τ

/-- Explicit velocity formula for `slowBeta X y α` at `τ > 0` for `α ∈ (0, 1)`. -/
theorem hasDerivAt_slowBeta {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) {α τ : ℝ} (hα : α ∈ Set.Ioo 0 1) (hτ : 0 < τ) :
    HasDerivAt (slowBeta X y α)
      (-((2 * Real.log (1 / α))⁻¹ +
          ‖hadamard (WithLp.toLp 2 fun i : Fin d ↦ √(slowBeta X y α τ i ^ 2 + α ^ 4))
            (quadGrad X y (slowBeta X y α τ))‖)⁻¹ •
        hadamard (WithLp.toLp 2 fun i : Fin d ↦ √(slowBeta X y α τ i ^ 2 + α ^ 4))
          (quadGrad X y (slowBeta X y α τ))) τ := by
  have ht_pos : 0 < slowTime X y α τ := slowTime_pos_of_pos X y hα hτ
  have hb := hasDerivAt_accelBeta X y hα ht_pos
  have ht := hasDerivAt_slowTime X y hα hτ
  have hcomp := hb.scomp τ ht
  refine hcomp.congr_deriv ?_
  have hL_pos : 0 < Real.log (1 / α) := Real.log_pos (one_lt_one_div hα.1 hα.2)
  set r := hadamard (WithLp.toLp 2 fun i : Fin d ↦ √(slowBeta X y α τ i ^ 2 + α ^ 4))
    (quadGrad X y (slowBeta X y α τ))
  change (1 + accelSpeed X y α (slowTime X y α τ))⁻¹ •
      ((-2 * Real.log (1 / α)) • r) = _
  rw [accelSpeed_def]
  change (1 + 2 * Real.log (1 / α) * ‖r‖)⁻¹ • ((-2 * Real.log (1 / α)) • r) = _
  rw [smul_smul]
  congr 1
  have hden1 : 1 + 2 * Real.log (1 / α) * ‖r‖ ≠ 0 := by positivity
  have hden2 : (2 * Real.log (1 / α))⁻¹ + ‖r‖ ≠ 0 := by positivity
  field_simp [hL_pos.ne', hden1, hden2]

/-- Unit total speed identity `d/dτ t̂^α(τ) + ‖d/dτ β̂^α(τ)‖ = 1` for `τ > 0` and `α ∈ (0, 1)`. -/
theorem deriv_slowTime_add_norm_deriv_slowBeta_eq_one {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) {α τ : ℝ} (hα : α ∈ Set.Ioo 0 1) (hτ : 0 < τ) :
    deriv (slowTime X y α) τ + ‖deriv (slowBeta X y α) τ‖ = 1 := by
  have hdt := hasDerivAt_slowTime X y hα hτ
  have hdb := hasDerivAt_slowBeta X y hα hτ
  have hL_pos : 0 < Real.log (1 / α) := Real.log_pos (one_lt_one_div hα.1 hα.2)
  set r := hadamard (WithLp.toLp 2 fun i : Fin d ↦ √(slowBeta X y α τ i ^ 2 + α ^ 4))
    (quadGrad X y (slowBeta X y α τ))
  rw [hdt.deriv, hdb.deriv, norm_smul, norm_neg, Real.norm_of_nonneg (by positivity)]
  rw [accelSpeed_def]
  change (1 + 2 * Real.log (1 / α) * ‖r‖)⁻¹ +
      ((2 * Real.log (1 / α))⁻¹ + ‖r‖)⁻¹ * ‖r‖ = 1
  have hden1 : 1 + 2 * Real.log (1 / α) * ‖r‖ ≠ 0 := by positivity
  have hden2 : (2 * Real.log (1 / α))⁻¹ + ‖r‖ ≠ 0 := by positivity
  field_simp [hL_pos.ne', hden1, hden2]

/-- Nonnegativity `0 ≤ deriv (slowTime X y α) τ` for `τ > 0` and `α ∈ (0, 1)`. -/
theorem deriv_slowTime_nonneg {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) {α τ : ℝ} (hα : α ∈ Set.Ioo 0 1) (hτ : 0 < τ) :
    0 ≤ deriv (slowTime X y α) τ := by
  rw [(hasDerivAt_slowTime X y hα hτ).deriv]
  exact inv_nonneg.2 (by linarith [accelSpeed_nonneg X y hα (slowTime X y α τ)])

/-- Upper bound `deriv (slowTime X y α) τ ≤ 1` for `τ > 0` and `α ∈ (0, 1)`. -/
theorem deriv_slowTime_le_one {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) {α τ : ℝ} (hα : α ∈ Set.Ioo 0 1) (hτ : 0 < τ) :
    deriv (slowTime X y α) τ ≤ 1 := by
  linarith [deriv_slowTime_add_norm_deriv_slowBeta_eq_one X y hα hτ,
    norm_nonneg (deriv (slowBeta X y α) τ)]

/-- Uniform speed bound `‖deriv (slowBeta X y α) τ‖ ≤ 1` for `τ > 0` and `α ∈ (0, 1)`. -/
theorem norm_deriv_slowBeta_le_one {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) {α τ : ℝ} (hα : α ∈ Set.Ioo 0 1) (hτ : 0 < τ) :
    ‖deriv (slowBeta X y α) τ‖ ≤ 1 := by
  linarith [deriv_slowTime_add_norm_deriv_slowBeta_eq_one X y hα hτ,
    deriv_slowTime_nonneg X y hα hτ]

/-- Joint increment bound `(t̂^α(τ₂) - t̂^α(τ₁)) + ‖β̂^α(τ₂) - β̂^α(τ₁)‖ ≤ τ₂ - τ₁` for
`0 ≤ τ₁ ≤ τ₂` and `α ∈ (0, 1)`. -/
theorem slowTime_sub_add_norm_slowBeta_sub_le {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) {α τ₁ τ₂ : ℝ} (hα : α ∈ Set.Ioo 0 1)
    (hτ₁ : 0 ≤ τ₁) (hle : τ₁ ≤ τ₂) :
    (slowTime X y α τ₂ - slowTime X y α τ₁) + ‖slowBeta X y α τ₂ - slowBeta X y α τ₁‖ ≤
      τ₂ - τ₁ := by
  rcases eq_or_lt_of_le hle with rfl | hlt
  · simp
  · have hpos_case : ∀ a b : ℝ, 0 < a → a ≤ b →
        (slowTime X y α b - slowTime X y α a) + ‖slowBeta X y α b - slowBeta X y α a‖ ≤
          b - a := by
      intro a b ha_pos hab
      have hsub_Ici : Set.Icc a b ⊆ Set.Ici 0 :=
        Set.Icc_subset_Ici_self.trans (Set.Ici_subset_Ici.2 ha_pos.le)
      have hcont_t : ContinuousOn (slowTime X y α) (Set.Icc a b) :=
        (continuousOn_slowTime X y hα).mono hsub_Ici
      have hcont_b : ContinuousOn (slowBeta X y α) (Set.Icc a b) :=
        (continuousOn_slowBeta X y hα).mono hsub_Ici
      have hdt_eq : ∀ s ∈ Set.Icc a b,
          deriv (slowTime X y α) s = (1 + accelSpeed X y α (slowTime X y α s))⁻¹ :=
        fun s hs ↦ (hasDerivAt_slowTime X y hα (lt_of_lt_of_le ha_pos hs.1)).deriv
      have hcont_dt : ContinuousOn (deriv (slowTime X y α)) (Set.Icc a b) := by
        have hsum : ContinuousOn (fun s ↦ 1 + accelSpeed X y α (slowTime X y α s))
            (Set.Icc a b) :=
          continuousOn_const.add ((continuousOn_accelSpeed X y hα).comp hcont_t
            fun s _ ↦ slowTime_nonneg X y α s)
        refine (ContinuousOn.inv₀ hsum fun s _ ↦ ?_).congr hdt_eq
        linarith [accelSpeed_nonneg X y hα (slowTime X y α s)]
      have hftc_t : ∫ s in a..b, deriv (slowTime X y α) s =
          slowTime X y α b - slowTime X y α a :=
        intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab hcont_t
          (fun s hs ↦ (hasDerivAt_slowTime X y hα (lt_trans ha_pos hs.1)).hasDerivWithinAt
            |>.congr_deriv (hdt_eq s (Set.Ioo_subset_Icc_self hs)).symm)
          (hcont_dt.intervalIntegrable_of_Icc hab)
      have hnb_eq : ∀ s ∈ Set.Icc a b,
          ‖deriv (slowBeta X y α) s‖ = 1 - deriv (slowTime X y α) s := fun s hs ↦ by
        linarith [deriv_slowTime_add_norm_deriv_slowBeta_eq_one X y hα
          (lt_of_lt_of_le ha_pos hs.1)]
      have hcont_nb : ContinuousOn (fun s ↦ ‖deriv (slowBeta X y α) s‖) (Set.Icc a b) :=
        (continuousOn_const.sub hcont_dt).congr hnb_eq
      have hdb_eq : ∀ s ∈ Set.Icc a b,
          deriv (slowBeta X y α) s =
            -((2 * Real.log (1 / α))⁻¹ +
                ‖hadamard (WithLp.toLp 2 fun i : Fin d ↦ √(slowBeta X y α s i ^ 2 + α ^ 4))
                  (quadGrad X y (slowBeta X y α s))‖)⁻¹ •
              hadamard (WithLp.toLp 2 fun i : Fin d ↦ √(slowBeta X y α s i ^ 2 + α ^ 4))
                (quadGrad X y (slowBeta X y α s)) :=
        fun s hs ↦ (hasDerivAt_slowBeta X y hα (lt_of_lt_of_le ha_pos hs.1)).deriv
      have hcont_db : ContinuousOn (deriv (slowBeta X y α)) (Set.Icc a b) := by
        have hL_pos : 0 < Real.log (1 / α) := Real.log_pos (one_lt_one_div hα.1 hα.2)
        have hgrad := continuous_quadGrad_arc X y
        have hcoord : ∀ i : Fin d, ContinuousOn
            (fun s ↦ √(slowBeta X y α s i ^ 2 + α ^ 4) * quadGrad X y (slowBeta X y α s) i)
            (Set.Icc a b) := fun i ↦ by
          have hbi := (PiLp.continuous_apply 2 (fun _ ↦ ℝ) i).comp_continuousOn hcont_b
          have hgi := ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) i).comp hgrad).comp_continuousOn hcont_b
          exact ((hbi.pow 2).add continuousOn_const).sqrt.mul hgi
        have hvec : ContinuousOn
            (fun s ↦ hadamard (WithLp.toLp 2 fun i : Fin d ↦ √(slowBeta X y α s i ^ 2 + α ^ 4))
              (quadGrad X y (slowBeta X y α s))) (Set.Icc a b) :=
          (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp_continuousOn
            (continuousOn_pi.2 hcoord)
        have hden : ContinuousOn
            (fun s ↦ (2 * Real.log (1 / α))⁻¹ +
              ‖hadamard (WithLp.toLp 2 fun i : Fin d ↦ √(slowBeta X y α s i ^ 2 + α ^ 4))
                (quadGrad X y (slowBeta X y α s))‖) (Set.Icc a b) :=
          continuousOn_const.add hvec.norm
        have hinv : ContinuousOn
            (fun s ↦ ((2 * Real.log (1 / α))⁻¹ +
              ‖hadamard (WithLp.toLp 2 fun i : Fin d ↦ √(slowBeta X y α s i ^ 2 + α ^ 4))
                (quadGrad X y (slowBeta X y α s))‖)⁻¹) (Set.Icc a b) :=
          ContinuousOn.inv₀ hden fun s _ ↦ by positivity
        exact (hinv.neg.smul hvec).congr hdb_eq
      have hftc_b : ∫ s in a..b, deriv (slowBeta X y α) s =
          slowBeta X y α b - slowBeta X y α a :=
        intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab hcont_b
          (fun s hs ↦ (hasDerivAt_slowBeta X y hα (lt_trans ha_pos hs.1)).hasDerivWithinAt
            |>.congr_deriv (hdb_eq s (Set.Ioo_subset_Icc_self hs)).symm)
          (hcont_db.intervalIntegrable_of_Icc hab)
      have hnorm_b : ‖slowBeta X y α b - slowBeta X y α a‖ ≤
          ∫ s in a..b, ‖deriv (slowBeta X y α) s‖ := by
        rw [← hftc_b]
        exact intervalIntegral.norm_integral_le_integral_norm hab
      have hsum_int : (∫ s in a..b, deriv (slowTime X y α) s) +
          (∫ s in a..b, ‖deriv (slowBeta X y α) s‖) = b - a := by
        rw [← intervalIntegral.integral_add (hcont_dt.intervalIntegrable_of_Icc hab)
          (hcont_nb.intervalIntegrable_of_Icc hab)]
        have h1 : Set.EqOn (fun s ↦ deriv (slowTime X y α) s + ‖deriv (slowBeta X y α) s‖)
            (fun _ ↦ (1 : ℝ)) (Set.uIcc a b) := fun s hs ↦ by
          rw [Set.uIcc_of_le hab] at hs
          exact deriv_slowTime_add_norm_deriv_slowBeta_eq_one X y hα (lt_of_lt_of_le ha_pos hs.1)
        rw [intervalIntegral.integral_congr h1, intervalIntegral.integral_const, smul_eq_mul,
          mul_one]
      linarith
    rcases eq_or_lt_of_le hτ₁ with rfl | hτ₁_pos
    · have hlim_t : Tendsto (slowTime X y α) (𝓝[>] 0) (𝓝 (slowTime X y α 0)) :=
        ((continuousOn_slowTime X y hα) 0 le_rfl).mono_left
          (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)
      have hlim_b : Tendsto (slowBeta X y α) (𝓝[>] 0) (𝓝 (slowBeta X y α 0)) :=
        ((continuousOn_slowBeta X y hα) 0 le_rfl).mono_left
          (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)
      have hlim_lhs : Tendsto
          (fun a ↦ (slowTime X y α τ₂ - slowTime X y α a) +
            ‖slowBeta X y α τ₂ - slowBeta X y α a‖)
          (𝓝[>] 0)
          (𝓝 ((slowTime X y α τ₂ - slowTime X y α 0) +
            ‖slowBeta X y α τ₂ - slowBeta X y α 0‖)) :=
        (tendsto_const_nhds.sub hlim_t).add (tendsto_const_nhds.sub hlim_b).norm
      have hlim_rhs : Tendsto (fun a : ℝ ↦ τ₂ - a) (𝓝[>] 0) (𝓝 (τ₂ - 0)) :=
        tendsto_const_nhds.sub (continuous_id.continuousWithinAt)
      refine le_of_tendsto_of_tendsto hlim_lhs hlim_rhs ?_
      filter_upwards [Ioo_mem_nhdsGT hlt] with a ha
      exact hpos_case a τ₂ ha.1 ha.2.le
    · exact hpos_case τ₁ τ₂ hτ₁_pos hle

/-- `1`-Lipschitz regularity of `slowBeta X y α` on `[0, ∞)` for `α ∈ (0, 1)`. -/
theorem lipschitzOnWith_slowBeta {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    LipschitzOnWith 1 (slowBeta X y α) (Set.Ici 0) := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro a ha b hb
  rw [NNReal.coe_one, one_mul, dist_eq_norm, Real.dist_eq]
  rcases le_total a b with hab | hba
  · have hmono := (strictMonoOn_slowTime X y hα).monotoneOn ha hb hab
    have hsum := slowTime_sub_add_norm_slowBeta_sub_le X y hα ha hab
    rw [norm_sub_rev, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hab)]
    linarith
  · have hmono := (strictMonoOn_slowTime X y hα).monotoneOn hb ha hba
    have hsum := slowTime_sub_add_norm_slowBeta_sub_le X y hα hb hba
    rw [abs_of_nonneg (sub_nonneg.2 hba)]
    linarith

/-- Vanishing of `slowTime X y α τ` for `τ ≤ 0`. -/
theorem slowTime_eq_zero_of_nonpos {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (α : ℝ) {τ : ℝ} (hτ : τ ≤ 0) :
    slowTime X y α τ = 0 := by
  rw [slowTime_def, ite_eq_left hτ]

/-- Vanishing of `slowBeta X y α τ` for `τ ≤ 0`. -/
theorem slowBeta_eq_zero_of_nonpos {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (α : ℝ) {τ : ℝ} (hτ : τ ≤ 0) :
    slowBeta X y α τ = 0 := by
  rw [slowBeta_def, slowTime_eq_zero_of_nonpos X y α hτ, accelBeta_zero]

/-- Global `1`-Lipschitz regularity of `slowTime X y α` on `ℝ` for `α ∈ (0, 1)`. -/
theorem lipschitzWith_slowTime {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    LipschitzWith 1 (slowTime X y α) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro a b
  rw [NNReal.coe_one, one_mul]
  rcases le_total 0 a with ha | ha
  · rcases le_total 0 b with hb | hb
    · simpa using (lipschitzOnWith_iff_dist_le_mul.1 (lipschitzOnWith_slowTime X y hα)) a ha b hb
    · rw [slowTime_eq_zero_of_nonpos X y α hb, Real.dist_eq, sub_zero,
        abs_of_nonneg (slowTime_nonneg X y α a), Real.dist_eq, abs_of_nonneg (by linarith)]
      linarith [slowTime_le_self X y hα ha]
  · rcases le_total 0 b with hb | hb
    · rw [slowTime_eq_zero_of_nonpos X y α ha, Real.dist_eq, zero_sub, abs_neg,
        abs_of_nonneg (slowTime_nonneg X y α b), Real.dist_eq, abs_sub_comm,
        abs_of_nonneg (by linarith)]
      linarith [slowTime_le_self X y hα hb]
    · rw [slowTime_eq_zero_of_nonpos X y α ha, slowTime_eq_zero_of_nonpos X y α hb, dist_self]
      exact dist_nonneg

/-- Global `1`-Lipschitz regularity of `slowBeta X y α` on `ℝ` for `α ∈ (0, 1)`. -/
theorem lipschitzWith_slowBeta {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    LipschitzWith 1 (slowBeta X y α) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro a b
  rw [NNReal.coe_one, one_mul]
  have hlip := lipschitzOnWith_iff_dist_le_mul.1 (lipschitzOnWith_slowBeta X y hα)
  rcases le_total 0 a with ha | ha
  · rcases le_total 0 b with hb | hb
    · simpa using hlip a ha b hb
    · have h0 := hlip a ha 0 le_rfl
      rw [slowBeta_zero, NNReal.coe_one, one_mul, dist_zero_right, Real.dist_eq, sub_zero,
        abs_of_nonneg ha] at h0
      rw [slowBeta_eq_zero_of_nonpos X y α hb, dist_zero_right, Real.dist_eq,
        abs_of_nonneg (by linarith)]
      linarith
  · rcases le_total 0 b with hb | hb
    · have h0 := hlip b hb 0 le_rfl
      rw [slowBeta_zero, NNReal.coe_one, one_mul, dist_zero_right, Real.dist_eq, sub_zero,
        abs_of_nonneg hb] at h0
      rw [slowBeta_eq_zero_of_nonpos X y α ha, dist_zero_left, Real.dist_eq, abs_sub_comm,
        abs_of_nonneg (by linarith)]
      linarith
    · rw [slowBeta_eq_zero_of_nonpos X y α ha, slowBeta_eq_zero_of_nonpos X y α hb, dist_self]
      exact dist_nonneg

/-- Composition identity `slowBeta X y α (arcTime X y α t) = accelBeta X y α t` for `t ≥ 0`. -/
theorem slowBeta_arcTime {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) {α t : ℝ} (hα : α ∈ Set.Ioo 0 1) (ht : 0 ≤ t) :
    slowBeta X y α (arcTime X y α t) = accelBeta X y α t := by
  rw [slowBeta_def, slowTime_arcTime X y hα ht]

/-- Slowed integral mirror equation: for `α ∈ (0, 1)` and `τ ≥ 0`,
`∇φ̃_α(β̂^α_τ) = - ∫₀^τ (d/ds t̂^α_s) • ∇L(β̂^α_s) ds`. -/
theorem gradRescaledHypEntropy_slowBeta_eq_neg_integral {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) {α τ : ℝ} (hα : α ∈ Set.Ioo 0 1) (hτ : 0 ≤ τ) :
    gradRescaledHypEntropy d α (slowBeta X y α τ) =
      -∫ s in (0 : ℝ)..τ, deriv (slowTime X y α) s • quadGrad X y (slowBeta X y α s) := by
  rcases eq_or_lt_of_le hτ with rfl | hτ_pos
  · simp
  · let F : ℝ → EuclideanSpace ℝ (Fin d) :=
      fun s ↦ gradRescaledHypEntropy d α (slowBeta X y α s)
    let G : ℝ → EuclideanSpace ℝ (Fin d) :=
      fun s ↦ -((1 + accelSpeed X y α (slowTime X y α s))⁻¹ • quadGrad X y (slowBeta X y α s))
    have hcont_F : ContinuousOn F (Set.Icc 0 τ) := by
      have hsb : ContinuousOn (slowBeta X y α) (Set.Icc 0 τ) :=
        (continuousOn_slowBeta X y hα).mono Set.Icc_subset_Ici_self
      have hcoord : ∀ i : Fin d, ContinuousOn (fun s ↦ F s i) (Set.Icc 0 τ) := fun i ↦ by
        have hbi := (PiLp.continuous_apply 2 (fun _ ↦ ℝ) i).comp_continuousOn hsb
        have hexpr : (fun s ↦ F s i) =
            fun s ↦ (2 * Real.log (1 / α))⁻¹ * Real.arsinh (slowBeta X y α s i / α ^ 2) :=
          funext fun s ↦ gradRescaledHypEntropy_apply d α (slowBeta X y α s) i
        rw [hexpr]
        exact continuousOn_const.mul ((hbi.div_const (α ^ 2)).arsinh)
      exact (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp_continuousOn
        (continuousOn_pi.2 hcoord)
    have hcont_G : ContinuousOn G (Set.Icc 0 τ) := by
      have hst : ContinuousOn (slowTime X y α) (Set.Icc 0 τ) :=
        (continuousOn_slowTime X y hα).mono Set.Icc_subset_Ici_self
      have hsb : ContinuousOn (slowBeta X y α) (Set.Icc 0 τ) :=
        (continuousOn_slowBeta X y hα).mono Set.Icc_subset_Ici_self
      have hden : ContinuousOn (fun s ↦ 1 + accelSpeed X y α (slowTime X y α s))
          (Set.Icc 0 τ) :=
        continuousOn_const.add ((continuousOn_accelSpeed X y hα).comp hst
          fun s _ ↦ slowTime_nonneg X y α s)
      have hinv : ContinuousOn (fun s ↦ (1 + accelSpeed X y α (slowTime X y α s))⁻¹)
          (Set.Icc 0 τ) :=
        ContinuousOn.inv₀ hden fun s _ ↦ by linarith [accelSpeed_nonneg X y hα (slowTime X y α s)]
      exact (hinv.smul ((continuous_quadGrad_arc X y).comp_continuousOn hsb)).neg
    have hderiv_FG : ∀ s ∈ Set.Ioo 0 τ, HasDerivAt F (G s) s := fun s hs ↦ by
      have ht_pos : 0 < slowTime X y α s := slowTime_pos_of_pos X y hα hs.1
      have h1 := hasDerivAt_gradRescaledHypEntropy_accelBeta X y hα ht_pos
      have h2 := hasDerivAt_slowTime X y hα hs.1
      have hcomp := h1.scomp s h2
      simpa only [Function.comp_def, F, G, slowBeta_def, smul_neg] using hcomp
    have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hτ
      hcont_F (fun s hs ↦ (hderiv_FG s hs).hasDerivWithinAt)
      (hcont_G.intervalIntegrable_of_Icc hτ)
    have hF0 : F 0 = 0 := by simp [F]
    rw [hF0, sub_zero] at hftc
    have hcongr : ∫ s in (0 : ℝ)..τ, G s =
        -∫ s in (0 : ℝ)..τ, deriv (slowTime X y α) s • quadGrad X y (slowBeta X y α s) := by
      rw [← intervalIntegral.integral_neg, intervalIntegral.integral_of_le hτ,
        intervalIntegral.integral_of_le hτ, ← MeasureTheory.restrict_Ioo_eq_restrict_Ioc]
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      dsimp only [G]
      rw [(hasDerivAt_slowTime X y hα hs.1).deriv]
    change F τ = _
    rw [← hftc, hcongr]

/-- Arc-length partition on `[τ₁, τ₂]`:
`(t̂^α_{τ₂} - t̂^α_{τ₁}) + ∫_{τ₁}^{τ₂} ‖d/ds β̂^α_s‖ ds = τ₂ - τ₁` and
`∫_{τ₁}^{τ₂} ‖d/ds β̂^α_s‖ ds = ∫_{t̂^α_{τ₁}}^{t̂^α_{τ₂}} ‖d/du β̃^α_u‖ du`. -/
theorem slowTime_sub_add_integral_norm_deriv_slowBeta {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) {α τ₁ τ₂ : ℝ} (hα : α ∈ Set.Ioo 0 1)
    (hτ₁ : 0 ≤ τ₁) (hle : τ₁ ≤ τ₂) :
    (slowTime X y α τ₂ - slowTime X y α τ₁) +
        (∫ s in τ₁..τ₂, ‖deriv (slowBeta X y α) s‖) = τ₂ - τ₁ ∧
      (∫ s in τ₁..τ₂, ‖deriv (slowBeta X y α) s‖) =
        ∫ u in (slowTime X y α τ₁)..(slowTime X y α τ₂), ‖deriv (accelBeta X y α) u‖ := by
  have hτ₂ : 0 ≤ τ₂ := hτ₁.trans hle
  rcases eq_or_lt_of_le hle with rfl | hlt
  · simp
  · have hst : ContinuousOn (slowTime X y α) (Set.Icc τ₁ τ₂) :=
      (continuousOn_slowTime X y hα).mono
        (Set.Icc_subset_Ici_self.trans (Set.Ici_subset_Ici.2 hτ₁))
    have hden : ContinuousOn (fun s ↦ 1 + accelSpeed X y α (slowTime X y α s))
        (Set.Icc τ₁ τ₂) :=
      continuousOn_const.add ((continuousOn_accelSpeed X y hα).comp hst
        fun s _ ↦ slowTime_nonneg X y α s)
    let g_t : ℝ → ℝ := fun s ↦ (1 + accelSpeed X y α (slowTime X y α s))⁻¹
    have hcont_gt : ContinuousOn g_t (Set.Icc τ₁ τ₂) :=
      ContinuousOn.inv₀ hden fun s _ ↦ by linarith [accelSpeed_nonneg X y hα (slowTime X y α s)]
    let f_rhs : ℝ → ℝ := fun s ↦ 1 - g_t s
    have hcont_rhs : ContinuousOn f_rhs (Set.Icc τ₁ τ₂) := continuousOn_const.sub hcont_gt
    have hcongr_nb : ∫ s in τ₁..τ₂, ‖deriv (slowBeta X y α) s‖ = ∫ s in τ₁..τ₂, f_rhs s := by
      rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle,
        ← MeasureTheory.restrict_Ioo_eq_restrict_Ioc]
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      have hs_pos : 0 < s := lt_of_le_of_lt hτ₁ hs.1
      have h1 := deriv_slowTime_add_norm_deriv_slowBeta_eq_one X y hα hs_pos
      rw [(hasDerivAt_slowTime X y hα hs_pos).deriv] at h1
      dsimp only [f_rhs, g_t]
      linarith
    have hftc_t : ∫ s in τ₁..τ₂, g_t s = slowTime X y α τ₂ - slowTime X y α τ₁ :=
      intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hle hst
        (fun s hs ↦ (hasDerivAt_slowTime X y hα (lt_of_le_of_lt hτ₁ hs.1)).hasDerivWithinAt)
        (hcont_gt.intervalIntegrable_of_Icc hle)
    have hpart1 : (slowTime X y α τ₂ - slowTime X y α τ₁) +
        (∫ s in τ₁..τ₂, ‖deriv (slowBeta X y α) s‖) = τ₂ - τ₁ := by
      rw [hcongr_nb]
      have hsub_int : ∫ s in τ₁..τ₂, f_rhs s = (τ₂ - τ₁) - ∫ s in τ₁..τ₂, g_t s := by
        dsimp only [f_rhs]
        rw [intervalIntegral.integral_sub intervalIntegrable_const
          (hcont_gt.intervalIntegrable_of_Icc hle), intervalIntegral.integral_const,
          smul_eq_mul, mul_one]
      rw [hsub_int, hftc_t]
      ring
    have ht_le : slowTime X y α τ₁ ≤ slowTime X y α τ₂ :=
      (strictMonoOn_slowTime X y hα).monotoneOn hτ₁ hτ₂ hle
    have harc := arcTime_sub_eq X y hα (slowTime_nonneg X y α τ₁) ht_le
    rw [arcTime_slowTime X y hα hτ₂, arcTime_slowTime X y hα hτ₁] at harc
    have hacc_eq : ∫ u in (slowTime X y α τ₁)..(slowTime X y α τ₂), accelSpeed X y α u =
        ∫ u in (slowTime X y α τ₁)..(slowTime X y α τ₂), ‖deriv (accelBeta X y α) u‖ := by
      rcases eq_or_lt_of_le ht_le with heq_t | hlt_t
      · rw [heq_t]; simp
      · rw [intervalIntegral.integral_of_le ht_le, intervalIntegral.integral_of_le ht_le,
          ← MeasureTheory.restrict_Ioo_eq_restrict_Ioc]
        exact setIntegral_congr_fun measurableSet_Ioo fun u hu ↦
          (norm_deriv_accelBeta_eq_accelSpeed X y hα
            (lt_of_le_of_lt (slowTime_nonneg X y α τ₁) hu.1)).symm
    rw [hacc_eq] at harc
    exact ⟨hpart1, by linarith⟩

/-- Uniform upper bound `arcTime X y α t ≤ t + C`, lower bound `τ - C ≤ slowTime X y α τ`, and
`L¹` path-length bound on `slowBeta` under `GeneralPosition X`. -/
theorem exists_bound_arcTime_and_slowTime {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    (hgp : GeneralPosition X) (y : EuclideanSpace ℝ (Fin n)) :
    ∃ C > (0 : ℝ), ∀ α ∈ Set.Ioo 0 (alphaBound X y),
      (∀ t ≥ (0 : ℝ), arcTime X y α t ≤ t + C) ∧
      (∀ τ ≥ (0 : ℝ), τ - C ≤ slowTime X y α τ) ∧
      (∀ T ≥ (0 : ℝ), ∫ s in (0 : ℝ)..T, ‖deriv (slowBeta X y α) s‖ ≤ C) := by
  obtain ⟨C, hC_pos, hbd⟩ := exists_bound_integral_norm_deriv_accelBeta hgp y
  refine ⟨C, hC_pos, fun α hα ↦ ?_⟩
  have hα_ioo : α ∈ Set.Ioo 0 1 := ⟨hα.1, hα.2.trans_le (alphaBound_le_one X y)⟩
  obtain ⟨_, hacc_bd, _⟩ := hbd α hα
  have harc_le : ∀ t ≥ (0 : ℝ), arcTime X y α t ≤ t + C := fun t ht ↦ by
    rw [arcTime_def]
    linarith [hacc_bd t ht]
  have hslow_ge : ∀ τ ≥ (0 : ℝ), τ - C ≤ slowTime X y α τ := fun τ hτ ↦ by
    have h := harc_le (slowTime X y α τ) (slowTime_nonneg X y α τ)
    rw [arcTime_slowTime X y hα_ioo hτ] at h
    linarith
  have hsb_bd : ∀ T ≥ (0 : ℝ), ∫ s in (0 : ℝ)..T, ‖deriv (slowBeta X y α) s‖ ≤ C := fun T hT ↦ by
    have hpart := (slowTime_sub_add_integral_norm_deriv_slowBeta X y hα_ioo le_rfl hT).2
    rw [slowTime_zero] at hpart
    rw [hpart]
    exact hacc_bd (slowTime X y α T) (slowTime_nonneg X y α T)
  exact ⟨harc_le, hslow_ge, hsb_bd⟩

/-! ### 3. Asymptotics of `∇φ̃_α` (`app:lemma:behaviour_nablaphia`) -/

private lemma arsinh_div_log_upper {B α x : ℝ} (hB : 1 ≤ B) (hα : α ∈ Set.Ioo 0 1)
    (hx_le : x ≤ B) :
    (2 * Real.log (1 / α))⁻¹ * Real.arsinh (x / α ^ 2) ≤
      1 + Real.log (3 * B) / (2 * Real.log (1 / α)) := by
  have hL_pos : 0 < Real.log (1 / α) := Real.log_pos (one_lt_one_div hα.1 hα.2)
  have hinv_pos : 0 < 1 / α := one_div_pos.2 hα.1
  have hα2_pos : 0 < α ^ 2 := sq_pos_of_pos hα.1
  have hα2_lt1 : α ^ 2 < 1 := by nlinarith [hα.1, hα.2]
  have hu_le : x / α ^ 2 ≤ B / α ^ 2 := div_le_div_of_nonneg_right hx_le hα2_pos.le
  have hars_mono : Real.arsinh (x / α ^ 2) ≤ Real.arsinh (B / α ^ 2) :=
    Real.arsinh_le_arsinh.2 hu_le
  have hars_B : Real.arsinh (B / α ^ 2) = Real.log (B / α ^ 2 + √(1 + (B / α ^ 2) ^ 2)) := rfl
  rw [hars_B] at hars_mono
  have hsqrt_le : √(1 + (B / α ^ 2) ^ 2) ≤ B / α ^ 2 + 1 := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have hpos : 0 ≤ B / α ^ 2 := by positivity
    nlinarith
  have hsum_le : B / α ^ 2 + √(1 + (B / α ^ 2) ^ 2) ≤ 3 * B / α ^ 2 := by
    have h1 : 1 ≤ B / α ^ 2 := by
      rw [le_div_iff₀ hα2_pos]
      nlinarith
    have h3 : 3 * B / α ^ 2 = 3 * (B / α ^ 2) := mul_div_assoc 3 B (α ^ 2)
    linarith
  have hsum_pos : 0 < B / α ^ 2 + √(1 + (B / α ^ 2) ^ 2) := by positivity
  have hlog_le : Real.log (B / α ^ 2 + √(1 + (B / α ^ 2) ^ 2)) ≤
      Real.log (3 * B) + 2 * Real.log (1 / α) := by
    calc Real.log (B / α ^ 2 + √(1 + (B / α ^ 2) ^ 2))
        ≤ Real.log (3 * B / α ^ 2) := Real.log_le_log hsum_pos hsum_le
      _ = Real.log (3 * B * (1 / α) ^ 2) := by
          congr 1; field_simp [hα.1.ne']
      _ = Real.log (3 * B) + Real.log ((1 / α) ^ 2) :=
          Real.log_mul (by positivity) (by positivity)
      _ = Real.log (3 * B) + 2 * Real.log (1 / α) := by rw [Real.log_pow]; ring
  have htot := hars_mono.trans hlog_le
  have hdiv := mul_le_mul_of_nonneg_left htot (inv_nonneg.2 (mul_pos zero_lt_two hL_pos).le)
  refine hdiv.trans_eq ?_
  field_simp [hL_pos.ne']
  ring

private lemma arsinh_div_log_lower {c α x : ℝ} (hc : 0 < c) (hα : α ∈ Set.Ioo 0 1)
    (hx_ge : c ≤ x) :
    1 + Real.log c / (2 * Real.log (1 / α)) ≤
      (2 * Real.log (1 / α))⁻¹ * Real.arsinh (x / α ^ 2) := by
  have hL_pos : 0 < Real.log (1 / α) := Real.log_pos (one_lt_one_div hα.1 hα.2)
  have hinv_pos : 0 < 1 / α := one_div_pos.2 hα.1
  have hα2_pos : 0 < α ^ 2 := sq_pos_of_pos hα.1
  have hars_ge : Real.arsinh (c / α ^ 2) ≤ Real.arsinh (x / α ^ 2) :=
    Real.arsinh_le_arsinh.2 (div_le_div_of_nonneg_right hx_ge hα2_pos.le)
  have hars_c : Real.arsinh (c / α ^ 2) = Real.log (c / α ^ 2 + √(1 + (c / α ^ 2) ^ 2)) := rfl
  rw [hars_c] at hars_ge
  have hlog_ge : Real.log c + 2 * Real.log (1 / α) ≤
      Real.log (c / α ^ 2 + √(1 + (c / α ^ 2) ^ 2)) := by
    calc Real.log c + 2 * Real.log (1 / α)
        = Real.log c + Real.log ((1 / α) ^ 2) := by rw [Real.log_pow]; ring
      _ = Real.log (c * (1 / α) ^ 2) := (Real.log_mul hc.ne' (by positivity)).symm
      _ = Real.log (c / α ^ 2) := by congr 1; field_simp [hα.1.ne']
      _ ≤ Real.log (c / α ^ 2 + √(1 + (c / α ^ 2) ^ 2)) :=
          Real.log_le_log (by positivity) (le_add_of_nonneg_right (Real.sqrt_nonneg _))
  have htot := hlog_ge.trans hars_ge
  have hdiv := mul_le_mul_of_nonneg_left htot (inv_nonneg.2 (mul_pos zero_lt_two hL_pos).le)
  refine (le_of_eq ?_).trans hdiv
  field_simp [hL_pos.ne']
  ring

private lemma tendsto_const_div_two_log_inv {ι : Type*} {l : Filter ι} {α : ι → ℝ}
    (hα : Tendsto α l (𝓝[>] 0)) (K : ℝ) :
    Tendsto (fun m ↦ K / (2 * Real.log (1 / α m))) l (𝓝 0) := by
  have hinv : Tendsto (fun m ↦ 1 / α m) l atTop :=
    (tendsto_inv_nhdsGT_zero.comp hα).congr fun m ↦ (one_div (α m)).symm
  have hlog : Tendsto (fun m ↦ Real.log (1 / α m)) l atTop :=
    Real.tendsto_log_atTop.comp hinv
  have h2log : Tendsto (fun m ↦ 2 * Real.log (1 / α m)) l atTop :=
    Tendsto.const_mul_atTop zero_lt_two hlog
  have hinv2 : Tendsto (fun m ↦ (2 * Real.log (1 / α m))⁻¹) l (𝓝 0) :=
    tendsto_inv_atTop_zero.comp h2log
  simpa only [div_eq_mul_inv, mul_zero] using tendsto_const_nhds.mul hinv2

/-- Positive-coordinate limit of the rescaled hyperbolic entropy gradient: if `α_m → 0⁺`,
`β_m → β`, and `0 < β i`, then `[∇φ̃_{α_m}(β_m)]_i → 1`. -/
theorem tendsto_gradRescaledHypEntropy_pos {d : ℕ} {ι : Type*} {l : Filter ι}
    {α : ι → ℝ} {βseq : ι → EuclideanSpace ℝ (Fin d)} {β : EuclideanSpace ℝ (Fin d)}
    (hα : Tendsto α l (𝓝[>] 0)) (hβ : Tendsto βseq l (𝓝 β)) {i : Fin d} (hi : 0 < β i) :
    Tendsto (fun m ↦ gradRescaledHypEntropy d (α m) (βseq m) i) l (𝓝 1) := by
  have hβi : Tendsto (fun m ↦ βseq m i) l (𝓝 (β i)) :=
    ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) i).tendsto β).comp hβ
  let c : ℝ := β i / 2
  let B : ℝ := max 1 (2 * β i)
  have hc_pos : 0 < c := half_pos hi
  have hB_ge1 : 1 ≤ B := le_max_left 1 _
  have hev_α : ∀ᶠ m in l, α m ∈ Set.Ioo 0 1 :=
    hα.eventually (Ioo_mem_nhdsGT zero_lt_one)
  have hev_β : ∀ᶠ m in l, c ≤ βseq m i ∧ βseq m i ≤ B := by
    have h1 : ∀ᶠ m in l, c < βseq m i := hβi.eventually (Ioi_mem_nhds (half_lt_self hi))
    have h2 : ∀ᶠ m in l, βseq m i < 2 * β i := hβi.eventually (Iio_mem_nhds (by linarith))
    filter_upwards [h1, h2] with m hm1 hm2
    exact ⟨hm1.le, hm2.le.trans (le_max_right 1 _)⟩
  have hlow_lim : Tendsto (fun m ↦ 1 + Real.log c / (2 * Real.log (1 / α m))) l (𝓝 1) := by
    simpa using tendsto_const_nhds.add (tendsto_const_div_two_log_inv hα (Real.log c))
  have hhigh_lim : Tendsto (fun m ↦ 1 + Real.log (3 * B) / (2 * Real.log (1 / α m))) l (𝓝 1) := by
    simpa using tendsto_const_nhds.add (tendsto_const_div_two_log_inv hα (Real.log (3 * B)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim hhigh_lim ?_ ?_
  · filter_upwards [hev_α, hev_β] with m hmα hmβ
    rw [gradRescaledHypEntropy_apply]
    exact arsinh_div_log_lower hc_pos hmα hmβ.1
  · filter_upwards [hev_α, hev_β] with m hmα hmβ
    rw [gradRescaledHypEntropy_apply]
    exact arsinh_div_log_upper hB_ge1 hmα hmβ.2

/-- Negative-coordinate limit of the rescaled hyperbolic entropy gradient: if `α_m → 0⁺`,
`β_m → β`, and `β i < 0`, then `[∇φ̃_{α_m}(β_m)]_i → -1`. -/
theorem tendsto_gradRescaledHypEntropy_neg {d : ℕ} {ι : Type*} {l : Filter ι}
    {α : ι → ℝ} {βseq : ι → EuclideanSpace ℝ (Fin d)} {β : EuclideanSpace ℝ (Fin d)}
    (hα : Tendsto α l (𝓝[>] 0)) (hβ : Tendsto βseq l (𝓝 β)) {i : Fin d} (hi : β i < 0) :
    Tendsto (fun m ↦ gradRescaledHypEntropy d (α m) (βseq m) i) l (𝓝 (-1)) := by
  have hneg_pos : 0 < (-β) i := by simp [hi]
  have hpos := tendsto_gradRescaledHypEntropy_pos hα hβ.neg hneg_pos
  have heq : (fun m ↦ gradRescaledHypEntropy d (α m) (βseq m) i) =
      fun m ↦ -gradRescaledHypEntropy d (α m) (-βseq m) i := by
    ext m
    simp only [gradRescaledHypEntropy_apply, PiLp.neg_apply, neg_div, Real.arsinh_neg]
    ring
  rw [heq]
  exact hpos.neg

/-- Subdifferential limit of the rescaled hyperbolic entropy gradient: if `α_m → 0⁺`,
`β_m → β`, and `∇φ̃_{α_m}(β_m) → η` along a nontrivial filter `l`, then `η i = 1` when
`0 < β i`, `η i = -1` when `β i < 0`, `η i ∈ (-1, 1) → β i = 0`, `β i = 0 → η i ∈ [-1, 1]`,
and `η ∈ ∂‖β‖₁`. -/
theorem tendsto_gradRescaledHypEntropy_subdifferential {d : ℕ} {ι : Type*} {l : Filter ι}
    [l.NeBot] {α : ι → ℝ} {βseq : ι → EuclideanSpace ℝ (Fin d)}
    {β η : EuclideanSpace ℝ (Fin d)}
    (hα : Tendsto α l (𝓝[>] 0)) (hβ : Tendsto βseq l (𝓝 β))
    (hη : Tendsto (fun m ↦ gradRescaledHypEntropy d (α m) (βseq m)) l (𝓝 η)) :
    (∀ i : Fin d, 0 < β i → η i = 1) ∧
    (∀ i : Fin d, β i < 0 → η i = -1) ∧
    (∀ i : Fin d, η i ∈ Set.Ioo (-1 : ℝ) 1 → β i = 0) ∧
    (∀ i : Fin d, β i = 0 → η i ∈ Set.Icc (-1 : ℝ) 1) ∧
    η ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d)))
      (fun x ↦ (EuclideanSpace.l1Norm x : EReal)) β := by
  have hη_coord : ∀ i : Fin d,
      Tendsto (fun m ↦ gradRescaledHypEntropy d (α m) (βseq m) i) l (𝓝 (η i)) := fun i ↦
    ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) i).tendsto η).comp hη
  have hpos_eq : ∀ i : Fin d, 0 < β i → η i = 1 := fun i hi ↦
    tendsto_nhds_unique (hη_coord i) (tendsto_gradRescaledHypEntropy_pos hα hβ hi)
  have hneg_eq : ∀ i : Fin d, β i < 0 → η i = -1 := fun i hi ↦
    tendsto_nhds_unique (hη_coord i) (tendsto_gradRescaledHypEntropy_neg hα hβ hi)
  have hioo_zero : ∀ i : Fin d, η i ∈ Set.Ioo (-1 : ℝ) 1 → β i = 0 := fun i hmem ↦ by
    rcases lt_trichotomy (β i) 0 with hlt | heq | hgt
    · linarith [hneg_eq i hlt, hmem.1]
    · exact heq
    · linarith [hpos_eq i hgt, hmem.2]
  have hzero_icc : ∀ i : Fin d, β i = 0 → η i ∈ Set.Icc (-1 : ℝ) 1 := fun i hi0 ↦ by
    have hβi : Tendsto (fun m ↦ |βseq m i|) l (𝓝 0) := by
      simpa [hi0] using (((PiLp.continuous_apply 2 (fun _ ↦ ℝ) i).tendsto β).comp hβ).abs
    have hev_α : ∀ᶠ m in l, α m ∈ Set.Ioo 0 1 :=
      hα.eventually (Ioo_mem_nhdsGT zero_lt_one)
    have hev_abs : ∀ᶠ m in l, |βseq m i| ≤ 1 :=
      (hβi.eventually (Iio_mem_nhds zero_lt_one)).mono fun _ h ↦ h.le
    have hub_lim : Tendsto (fun m ↦ 1 + Real.log (3 * 1) / (2 * Real.log (1 / α m))) l (𝓝 1) := by
      simpa using tendsto_const_nhds.add (tendsto_const_div_two_log_inv hα (Real.log (3 * 1)))
    have habs_tend : Tendsto (fun m ↦ |gradRescaledHypEntropy d (α m) (βseq m) i|) l (𝓝 |η i|) :=
      (hη_coord i).abs
    have habs_le : |η i| ≤ 1 := by
      refine le_of_tendsto_of_tendsto habs_tend hub_lim ?_
      filter_upwards [hev_α, hev_abs] with m hmα hmabs
      have hL_pos : 0 < Real.log (1 / α m) := Real.log_pos (one_lt_one_div hmα.1 hmα.2)
      have habs_eq : |gradRescaledHypEntropy d (α m) (βseq m) i| =
          (2 * Real.log (1 / α m))⁻¹ * Real.arsinh (|βseq m i| / α m ^ 2) := by
        rw [gradRescaledHypEntropy_apply, abs_mul,
          abs_of_nonneg (inv_nonneg.2 (mul_pos zero_lt_two hL_pos).le)]
        congr 1
        rcases le_total 0 (βseq m i) with hnn | hnp
        · have hars_nn : 0 ≤ Real.arsinh (βseq m i / α m ^ 2) :=
            Real.arsinh_nonneg_iff.2 (div_nonneg hnn (sq_nonneg _))
          rw [abs_of_nonneg hars_nn, abs_of_nonneg hnn]
        · have hneg_div : βseq m i / α m ^ 2 = -((-βseq m i) / α m ^ 2) := by ring
          have hars_nn : 0 ≤ Real.arsinh ((-βseq m i) / α m ^ 2) :=
            Real.arsinh_nonneg_iff.2 (div_nonneg (neg_nonneg.2 hnp) (sq_nonneg _))
          rw [hneg_div, Real.arsinh_neg, abs_neg, abs_of_nonneg hars_nn, abs_of_nonpos hnp]
      rw [habs_eq]
      exact arsinh_div_log_upper le_rfl hmα hmabs
    exact abs_le.1 habs_le
  have hall_icc : ∀ i : Fin d, η i ∈ Set.Icc (-1 : ℝ) 1 := fun i ↦ by
    rcases lt_trichotomy (β i) 0 with hlt | heq | hgt
    · rw [hneg_eq i hlt]; exact ⟨le_rfl, by norm_num⟩
    · exact hzero_icc i heq
    · rw [hpos_eq i hgt]; exact ⟨by norm_num, le_rfl⟩
  have hsub : η ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d)))
      (fun x ↦ (EuclideanSpace.l1Norm x : EReal)) β := by
    rw [subdifferential_l1Norm_iff]
    intro i
    refine ⟨hall_icc i, hpos_eq i, hneg_eq i, ?_, ?_, hioo_zero i⟩
    · intro h1; by_contra hlt; push Not at hlt; linarith [hneg_eq i hlt, h1]
    · intro hm1; by_contra hgt; push Not at hgt; linarith [hpos_eq i hgt, hm1]
  exact ⟨hpos_eq, hneg_eq, hioo_zero, hzero_icc, hsub⟩

end Papers.arxiv_2304_00488
