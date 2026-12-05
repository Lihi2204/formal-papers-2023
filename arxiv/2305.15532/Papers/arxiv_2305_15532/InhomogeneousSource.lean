module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto de A. Capistrano-Filho, Boumediène
   Chentouf, Victor H. Gonzalez Martinez, Juan Ricardo Muñoz, "On the boundary stabilization of
   the KdV-KdV system with time-dependent delay", arXiv:2305.15532 (arXiv:2305.15532v1),
   https://arxiv.org/abs/2305.15532, DOI: https://doi.org/10.1016/j.nonrwa2024.104122. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2305.15532/README.md.
-/

public import Papers.arxiv_2305_15532.KatoSmoothing

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Extend
import Mathlib.Topology.DenseEmbedding
import TauCeti.Analysis.Sobolev.W1p.Interval.Trace
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Inhomogeneous Linear KdV--KdV Delay Problem with `L¹(0, T; X₀)` Source Terms

This module formalizes Theorem 2.5 (`\label{th:APsou}`, `\label{eq:KK+Sou}`, `\label{eq:APsou1}`)
from Capistrano-Filho, Chentouf, Gonzalez Martinez, and Muñoz (`arXiv:2305.15532v1`), proved under
standard Lean axioms (building on the evolution family from `CauchyWellPosedness`, the `GraphSpace`
Sobolev lift and classical energy/Morawetz bounds from `LinearTraces`, and the Bourgain-space
framework from `KatoSmoothing`).

## Main declarations

* `kdvSourceMildSol`: Duhamel mild trajectory `u ∈ C([0, T], PhaseSpace L)` for the forced linear
  KdV--KdV delay system `\label{eq:KK+Sou}` with initial value `u₀ : PhaseSpace L` and source
  `f ∈ L¹(0, T; X₀)`.
* `kdvSourceConst`: explicit positive constant depending only on `(α, β, d, τ 0, L, T)` for
  the forced energy, trace, and Kato-smoothing estimates `\label{eq:APsou1}`.
* `kdvSourceBourgainL`, `kdvSourceBourgainSol`, `kdvSourceTracesL`, `kdvSourceTraces`: continuous
  linear extensions of the forced Bourgain-space trajectory `(η, ω) ∈ BourgainSpace L T` and
  boundary traces `(η_x(·, L), z(·, 1)) ∈ [L²(0, T)]²`.
* `kdvSourceBourgainSol_contPart_apply`, `kdvSourceBourgainSol_h1Part_mem_h01`,
  `norm_kdvSourceMildSol_le`, `kdvSourceMildSol_norm_le`, `kdvSourceTraces_norm_sq_le`,
  `kdvSourceBourgainSol_norm_le`, `kdvSourceBourgainSol_h1Part_norm_le`,
  `kdv_inhomogeneous_wellPosed`: agreement with Duhamel mild solutions, a.e. `[H₀¹(0, L)]²`
  regularity, classical uniqueness, and all estimates of `\label{eq:APsou1}` (Theorem 2.5).

## Source correspondence

* `KdV-KdV-Boundary-time-dep-delay.tex` (`arXiv:2305.15532v1`):
  * Theorem 2.5 (`\label{th:APsou}`, eq. `\label{eq:KK+Sou}`, eq. `\label{eq:APsou1}`, lines
    647--718): `kdvSourceMildSol`, `kdvSourceBourgainSol`, `kdvSourceTraces`,
    `kdv_inhomogeneous_wellPosed`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped Distributions ENNReal InnerProductSpace Interval Topology

namespace Papers.arxiv_2305_15532

private def phaseFstL (L : ℝ) : PhaseSpace L →L[ℝ] PairL2 L :=
  (ContinuousLinearMap.fst ℝ (PairL2 L) DelayL2).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ (PairL2 L) DelayL2).toContinuousLinearMap

private def pairFstL (L : ℝ) : PairL2 L →L[ℝ] SpatialL2 L :=
  (ContinuousLinearMap.fst ℝ (SpatialL2 L) (SpatialL2 L)).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ (SpatialL2 L) (SpatialL2 L)).toContinuousLinearMap

private def pairSndL (L : ℝ) : PairL2 L →L[ℝ] SpatialL2 L :=
  (ContinuousLinearMap.snd ℝ (SpatialL2 L) (SpatialL2 L)).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ (SpatialL2 L) (SpatialL2 L)).toContinuousLinearMap

private def embedSpatialL (L : ℝ) : PairL2 L →L[ℝ] PhaseSpace L :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (PairL2 L) DelayL2).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inl ℝ (PairL2 L) DelayL2)

private lemma integrable_Ioo_of_cont {a b : ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b)) :
    Integrable f (volume.restrict (Ioo a b)) := hf.integrableOn_Icc.mono_set Ioo_subset_Icc_self

private lemma integrableOn_Icc_of_Lp {E : Type*} [NormedAddCommGroup E]
    {T : ℝ} (f : Lp E 1 (volume.restrict (Ioo (0 : ℝ) T))) :
    IntegrableOn f (Icc (0 : ℝ) T) volume := by
  rw [IntegrableOn, ← restrict_Ioo_eq_restrict_Icc]; exact memLp_one_iff_integrable.mp (Lp.memLp f)

private lemma aestronglyMeasurable_kdvEvol_apply {L M d α β T : ℝ} {τ : ℝ → ℝ}
    (hL : 0 < L) (hτ : IsAdmissibleDelay M d τ) (hgain : IsFeedbackGain α β d) (hT : 0 < T)
    {φ : ℝ → PhaseSpace L} (hφ : IntegrableOn φ (Icc (0 : ℝ) T) volume)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    AEStronglyMeasurable (fun s ↦ kdvEvolutionFamily hL hτ hgain t s (φ s))
      (volume.restrict (Ioc (0 : ℝ) t)) := by
  have hW :=
    (exists_isKatoEvolutionFamily_kdvEvolutionFamily hL hτ hgain hT).choose_spec.choose_spec
  have hφ_meas : AEStronglyMeasurable φ (volume.restrict (Ioc (0 : ℝ) t)) :=
    (hφ.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2))).aestronglyMeasurable
  let g := hφ_meas.mk φ; obtain ⟨fs, hfs_tend⟩ := hφ_meas.stronglyMeasurable_mk
  have hfs_meas : ∀ n : ℕ,
      AEStronglyMeasurable (fun s ↦ kdvEvolutionFamily hL hτ hgain t s (fs n s))
      (volume.restrict (Ioc (0 : ℝ) t)) := fun n ↦ by
    have hcont : ∀ y : PhaseSpace L,
        AEStronglyMeasurable (fun s ↦ kdvEvolutionFamily hL hτ hgain t s y)
          (volume.restrict (Ioc (0 : ℝ) t)) := fun y ↦
      ((hW.strong_continuousOn y).comp (continuous_const.prodMk continuous_id).continuousOn
        fun _ (hs : _ ∈ Icc (0 : ℝ) t) ↦ ⟨hs.1, hs.2, ht.2⟩
        ).aestronglyMeasurable_of_subset_isCompact isCompact_Icc measurableSet_Ioc
        Ioc_subset_Icc_self
    classical
    have hsum : (fun s ↦ kdvEvolutionFamily hL hτ hgain t s (fs n s)) =
        ∑ y ∈ (fs n).range, (fs n ⁻¹' {y}).indicator
          (fun r ↦ kdvEvolutionFamily hL hτ hgain t r y) := by
      ext s; rw [Finset.sum_apply, Finset.sum_eq_single (fs n s)]
      · simp
      · intro y _ hy; simp [Set.indicator, hy.symm]
      · intro hnot; exact absurd (SimpleFunc.mem_range_self (fs n) s) hnot
    rw [hsum]; exact Finset.aestronglyMeasurable_sum _ fun y _ ↦
      (hcont y).indicator ((fs n).measurableSet_preimage {y})
  exact (aestronglyMeasurable_of_tendsto_ae atTop hfs_meas (ae_of_all _ fun s ↦
    ((kdvEvolutionFamily hL hτ hgain t s).continuous.tendsto (g s)).comp (hfs_tend s))).congr
    (hφ_meas.ae_eq_mk.mono fun s hs ↦ congrArg (kdvEvolutionFamily hL hτ hgain t s) hs.symm)

private lemma integrableOn_kdvEvol_apply {L M d α β T : ℝ} {τ : ℝ → ℝ}
    (hL : 0 < L) (hτ : IsAdmissibleDelay M d τ) (hgain : IsFeedbackGain α β d) (hT : 0 < T)
    {φ : ℝ → PhaseSpace L} (hφ : IntegrableOn φ (Icc (0 : ℝ) T) volume)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    IntegrableOn (fun s ↦ kdvEvolutionFamily hL hτ hgain t s (φ s)) (Ioc (0 : ℝ) t) volume := by
  let hW := exists_isKatoEvolutionFamily_kdvEvolutionFamily hL hτ hgain hT
  have hWf := hW.choose_spec.choose_spec
  refine (((hφ.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2))).norm).const_mul
    (hW.choose * Real.exp (|hW.choose_spec.choose| * T))).mono'
      (aestronglyMeasurable_kdvEvol_apply hL hτ hgain hT hφ ht) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  exact ((kdvEvolutionFamily hL hτ hgain t s).le_opNorm (φ s)).trans <|
    mul_le_mul_of_nonneg_right (hWf.norm_le_exp_abs hs.1.le hs.2 ht.2) (norm_nonneg (φ s))

/-! ### Section 1: Duhamel Mild Solution and Boundedness on `PhaseSpace L × L¹(0, T; X₀)` -/

/-- Duhamel mild trajectory `t ↦ W(t, 0) u₀ + ∫_0^t W(t, s) (f s, 0) ds` on `[0, T]` for the
inhomogeneous linear KdV--KdV delay system (`\label{eq:KK+Sou}`) with `u₀ : PhaseSpace L` and
`f : L¹(0, T; X₀)`. -/
def kdvSourceMildSol {L M d α β T : ℝ} {τ : ℝ → ℝ}
    (hL : 0 < L) (hτ : IsAdmissibleDelay M d τ) (hgain : IsFeedbackGain α β d) (hT : 0 < T)
    (u₀ : PhaseSpace L) (f : Lp (PairL2 L) 1 (volume.restrict (Ioo (0 : ℝ) T))) :
    C(Icc (0 : ℝ) T, PhaseSpace L) :=
  let hW := (exists_isKatoEvolutionFamily_kdvEvolutionFamily hL hτ hgain hT).choose_spec.choose_spec
  let forc : ℝ → PhaseSpace L := fun t ↦ WithLp.toLp 2 (f t, 0)
  have hforc : IntegrableOn forc (Icc (0 : ℝ) T) volume :=
    (embedSpatialL L).integrable_comp (integrableOn_Icc_of_Lp f)
  ⟨fun t ↦ LinearEvolution.duhamelEvolution (kdvEvolutionFamily hL hτ hgain) u₀ forc t.1,
    (LinearEvolution.continuousOn_duhamelEvolution hW u₀ hforc).comp_continuous
      continuous_subtype_val fun t ↦ t.2⟩

theorem kdvSourceMildSol_apply {L M d α β T : ℝ} {τ : ℝ → ℝ}
    (hL : 0 < L) (hτ : IsAdmissibleDelay M d τ) (hgain : IsFeedbackGain α β d) (hT : 0 < T)
    (u₀ : PhaseSpace L) (f : Lp (PairL2 L) 1 (volume.restrict (Ioo (0 : ℝ) T)))
    (t : Icc (0 : ℝ) T) :
    kdvSourceMildSol hL hτ hgain hT u₀ f t = LinearEvolution.duhamelEvolution
      (kdvEvolutionFamily hL hτ hgain) u₀ (fun s ↦ WithLp.toLp 2 (f s, 0)) t.1 := by rfl

@[simp]
theorem kdvSourceMildSol_zero {L M d α β T : ℝ} {τ : ℝ → ℝ}
    (hL : 0 < L) (hτ : IsAdmissibleDelay M d τ) (hgain : IsFeedbackGain α β d) (hT : 0 < T)
    (u₀ : PhaseSpace L) (f : Lp (PairL2 L) 1 (volume.restrict (Ioo (0 : ℝ) T))) :
    kdvSourceMildSol hL hτ hgain hT u₀ f ⟨0, left_mem_Icc.mpr hT.le⟩ = u₀ := by
  rw [kdvSourceMildSol_apply, LinearEvolution.duhamelEvolution_zero,
    kdvEvolutionFamily_diag hL hτ hgain le_rfl, ContinuousLinearMap.id_apply]

@[simp]
theorem kdvSourceMildSol_zero_forcing {L M d α β T : ℝ} {τ : ℝ → ℝ}
    (hL : 0 < L) (hτ : IsAdmissibleDelay M d τ) (hgain : IsFeedbackGain α β d) (hT : 0 < T)
    (u₀ : PhaseSpace L) (t : Icc (0 : ℝ) T) :
    kdvSourceMildSol hL hτ hgain hT u₀ 0 t = kdvLinearMildSol hL hτ hgain u₀ t.1 := by
  have hz : ((0 : Lp (PairL2 L) 1 (volume.restrict (Ioo (0 : ℝ) T))) : ℝ → PairL2 L) =ᵐ[
      volume.restrict (Icc (0 : ℝ) T)] 0 := by
    rw [← restrict_Ioo_eq_restrict_Icc]; exact Lp.coeFn_zero (PairL2 L) 1 _
  rw [kdvSourceMildSol_apply, LinearEvolution.duhamelEvolution_def, kdvLinearMildSol_def]
  have hint0 : ∫ s in Ioc (0 : ℝ) t.1, kdvEvolutionFamily hL hτ hgain t.1 s (WithLp.toLp 2
      ((0 : Lp (PairL2 L) 1 (volume.restrict (Ioo (0 : ℝ) T))) s, 0)) = 0 := by
    have hae : (fun s ↦ kdvEvolutionFamily hL hτ hgain t.1 s (WithLp.toLp 2
        ((0 : Lp (PairL2 L) 1 (volume.restrict (Ioo (0 : ℝ) T))) s, 0))) =ᵐ[
          volume.restrict (Ioc (0 : ℝ) t.1)] fun _ ↦ 0 := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset
        (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right t.2.2)) hz] with s hs
      simp only [Pi.zero_apply] at hs ⊢; rw [hs]; exact map_zero _
    rw [integral_congr_ae hae, integral_zero]
  rw [hint0, add_zero]

private lemma kdvSourceMildSol_lin {L M d α β T : ℝ} {τ : ℝ → ℝ}
    (hL : 0 < L) (hτ : IsAdmissibleDelay M d τ) (hgain : IsFeedbackGain α β d) (hT : 0 < T) :
    (∀ (u₁ u₂ : PhaseSpace L) (f₁ f₂ : Lp (PairL2 L) 1 (volume.restrict (Ioo (0 : ℝ) T))),
      kdvSourceMildSol hL hτ hgain hT (u₁ + u₂) (f₁ + f₂) =
        kdvSourceMildSol hL hτ hgain hT u₁ f₁ + kdvSourceMildSol hL hτ hgain hT u₂ f₂) ∧
    (∀ (c : ℝ) (u₀ : PhaseSpace L) (f : Lp (PairL2 L) 1 (volume.restrict (Ioo (0 : ℝ) T))),
      kdvSourceMildSol hL hτ hgain hT (c • u₀) (c • f) =
        c • kdvSourceMildSol hL hτ hgain hT u₀ f) := by
  refine ⟨fun u₁ u₂ f₁ f₂ ↦ ?_, fun c u₀ f ↦ ?_⟩ <;> ext1 t <;>
    simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, kdvSourceMildSol_apply,
      LinearEvolution.duhamelEvolution_def]
  · have hp1 := (embedSpatialL L).integrable_comp (integrableOn_Icc_of_Lp f₁)
    have hp2 := (embedSpatialL L).integrable_comp (integrableOn_Icc_of_Lp f₂)
    have hae : (fun s ↦ kdvEvolutionFamily hL hτ hgain t.1 s (WithLp.toLp 2 ((f₁ + f₂) s, 0))) =ᵐ[
        volume.restrict (Ioc (0 : ℝ) t.1)]
        fun s ↦ kdvEvolutionFamily hL hτ hgain t.1 s (WithLp.toLp 2 (f₁ s, 0)) +
          kdvEvolutionFamily hL hτ hgain t.1 s (WithLp.toLp 2 (f₂ s, 0)) := by
      have hlp : ((f₁ + f₂ : Lp (PairL2 L) 1 (volume.restrict (Ioo (0 : ℝ) T))) : ℝ → PairL2 L) =ᵐ[
          volume.restrict (Icc (0 : ℝ) T)] ⇑f₁ + ⇑f₂ := by
        rw [← restrict_Ioo_eq_restrict_Icc]; exact Lp.coeFn_add f₁ f₂
      filter_upwards [ae_restrict_of_ae_restrict_of_subset
        (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right t.2.2)) hlp] with s hs
      rw [show WithLp.toLp 2 ((f₁ + f₂) s, (0 : DelayL2)) = WithLp.toLp 2 (f₁ s, (0 : DelayL2)) +
        WithLp.toLp 2 (f₂ s, (0 : DelayL2)) from
          WithLp.ofLp_injective 2 <| Prod.ext hs (add_zero 0).symm, map_add]
    have hi1 : IntegrableOn (fun s ↦ kdvEvolutionFamily hL hτ hgain t.1 s (WithLp.toLp 2 (f₁ s, 0)))
        (Ioc (0 : ℝ) t.1) volume := integrableOn_kdvEvol_apply hL hτ hgain hT hp1 t.2
    have hi2 : IntegrableOn (fun s ↦ kdvEvolutionFamily hL hτ hgain t.1 s (WithLp.toLp 2 (f₂ s, 0)))
        (Ioc (0 : ℝ) t.1) volume := integrableOn_kdvEvol_apply hL hτ hgain hT hp2 t.2
    rw [integral_congr_ae hae, integral_add hi1 hi2, map_add]; abel
  · have hae : (fun s ↦ kdvEvolutionFamily hL hτ hgain t.1 s (WithLp.toLp 2 ((c • f) s, 0))) =ᵐ[
        volume.restrict (Ioc (0 : ℝ) t.1)]
        fun s ↦ c • kdvEvolutionFamily hL hτ hgain t.1 s (WithLp.toLp 2 (f s, 0)) := by
      have hlp : ((c • f : Lp (PairL2 L) 1 (volume.restrict (Ioo (0 : ℝ) T))) : ℝ → PairL2 L) =ᵐ[
          volume.restrict (Icc (0 : ℝ) T)] c • ⇑f := by
        rw [← restrict_Ioo_eq_restrict_Icc]; exact Lp.coeFn_smul c f
      filter_upwards [ae_restrict_of_ae_restrict_of_subset
        (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right t.2.2)) hlp] with s hs
      rw [show WithLp.toLp 2 ((c • f) s, (0 : DelayL2)) = c • WithLp.toLp 2 (f s, (0 : DelayL2))
        from WithLp.ofLp_injective 2 <| Prod.ext hs (smul_zero c).symm, map_smul]
    rw [integral_congr_ae hae, integral_smul, map_smul, smul_add]

private def kdvSourceMildContL {L M d α β T : ℝ} {τ : ℝ → ℝ}
    (hL : 0 < L) (hτ : IsAdmissibleDelay M d τ) (hgain : IsFeedbackGain α β d) (hT : 0 < T) :
    (PhaseSpace L × Lp (PairL2 L) 1 (volume.restrict (Ioo (0 : ℝ) T))) →L[ℝ]
      C(Icc (0 : ℝ) T, PhaseSpace L) :=
  let hW := exists_isKatoEvolutionFamily_kdvEvolutionFamily hL hτ hgain hT
  let hWf := hW.choose_spec.choose_spec
  let B : ℝ := 2 * (hW.choose * Real.exp (|hW.choose_spec.choose| * T))
  have hB : 0 ≤ B := mul_nonneg zero_le_two <|
    mul_nonneg (zero_le_one.trans hWf.one_le_const) (Real.exp_nonneg _)
  LinearMap.mkContinuous
    { toFun := fun p ↦ kdvSourceMildSol hL hτ hgain hT p.1 p.2
      map_add' := fun p q ↦ (kdvSourceMildSol_lin hL hτ hgain hT).1 p.1 q.1 p.2 q.2
      map_smul' := fun c p ↦ (kdvSourceMildSol_lin hL hτ hgain hT).2 c p.1 p.2 }
    B fun p ↦ (ContinuousMap.norm_le _ (mul_nonneg hB (norm_nonneg p))).mpr fun t ↦ by
      change ‖kdvSourceMildSol hL hτ hgain hT p.1 p.2 t‖ ≤ B * ‖p‖; rw [kdvSourceMildSol_apply]
      have hforc : IntegrableOn (fun s ↦ WithLp.toLp 2 (p.2 s, (0 : DelayL2)))
          (Icc (0 : ℝ) T) volume := (embedSpatialL L).integrable_comp (integrableOn_Icc_of_Lp p.2)
      have hnd := LinearEvolution.norm_duhamelEvolution_le hWf p.1 hforc t.2
      have hnorm_int : ∫ s in Ioc (0 : ℝ) t.1, ‖(WithLp.toLp 2 (p.2 s, (0 : DelayL2)) :
          PhaseSpace L)‖ ≤ ‖p.2‖ := by
        have heq_f : ∀ s, ‖(WithLp.toLp 2 (p.2 s, (0 : DelayL2)) : PhaseSpace L)‖ = ‖p.2 s‖ :=
          fun s ↦ (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
            rw [WithLp.prod_norm_sq_eq_of_L2]; simp
        simp_rw [heq_f]
        have hsub_int : ∫ s in Ioc (0 : ℝ) t.1, ‖p.2 s‖ ≤ ∫ s in Ioc (0 : ℝ) T, ‖p.2 s‖ :=
          setIntegral_mono_set ((integrableOn_Icc_of_Lp p.2).mono_set Ioc_subset_Icc_self).norm
            (Eventually.of_forall fun _ ↦ norm_nonneg _)
            (Eventually.of_forall (Ioc_subset_Ioc_right t.2.2))
        exact hsub_int.trans_eq (by rw [integral_Ioc_eq_integral_Ioo, L1.norm_eq_integral_norm])
      have hCw_nn : 0 ≤ hW.choose * Real.exp (|hW.choose_spec.choose| * T) :=
        mul_nonneg (zero_le_one.trans hWf.one_le_const) (Real.exp_nonneg _)
      have hp1 : ‖p.1‖ ≤ ‖p‖ := le_max_left _ _; have hp2 : ‖p.2‖ ≤ ‖p‖ := le_max_right _ _
      have hsum : ‖p.1‖ + ∫ s in Ioc (0 : ℝ) t.1, ‖(WithLp.toLp 2 (p.2 s, (0 : DelayL2)) :
          PhaseSpace L)‖ ≤ 2 * ‖p‖ := by linarith only [hp1, hp2, hnorm_int]
      exact hnd.trans <| (mul_le_mul_of_nonneg_left hsum hCw_nn).trans_eq (by dsimp [B]; ring)

private def kdvSourceContPartL {L M d α β T : ℝ} {τ : ℝ → ℝ}
    (hL : 0 < L) (hτ : IsAdmissibleDelay M d τ) (hgain : IsFeedbackGain α β d) (hT : 0 < T) :
    (PhaseSpace L × Lp (PairL2 L) 1 (volume.restrict (Ioo (0 : ℝ) T))) →L[ℝ]
      C(Icc (0 : ℝ) T, PairL2 L) :=
  let compFst : C(Icc (0 : ℝ) T, PhaseSpace L) →L[ℝ] C(Icc (0 : ℝ) T, PairL2 L) :=
    LinearMap.mkContinuous
      { toFun := fun g ↦ ⟨fun t ↦ (g t).fst, (phaseFstL L).continuous.comp g.continuous⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      1 fun g ↦ (ContinuousMap.norm_le _ (by positivity)).mpr fun t ↦ by
        change ‖(g t).fst‖ ≤ 1 * ‖g‖
        have h1 : ‖(g t).fst‖ ≤ ‖g t‖ := le_of_sq_le_sq
          (by rw [WithLp.prod_norm_sq_eq_of_L2 (g t)]; nlinarith [sq_nonneg ‖(g t).snd‖])
          (norm_nonneg _)
        exact h1.trans (by simpa using g.norm_coe_le_norm t)
  compFst.comp (kdvSourceMildContL hL hτ hgain hT)

/-! ### Section 2: Dense Classical Subspace and Smooth Forcing Approximation -/

private lemma dense_image_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) {s : Set X} (hs : Dense s) : Dense (e '' s) := fun y ↦
  image_closure_subset_closure_image e.continuous ⟨e.symm y, hs (e.symm y), e.apply_symm_apply y⟩

private lemma dense_range_testFunctionLp_two (Omega : Opens ℝ) :
    Dense (Set.range (TauCeti.testFunctionLp (mu := volume) (Omega := Omega) 2)) := by
  let S : Set (TauCeti.W1p volume Omega 2) := Set.range (TauCeti.W1p.ofTestFunctionₗ volume Omega 2)
  have h0 : Dense (Set.range (TauCeti.W1p0.valueL (mu := volume) (Omega := Omega) (p := 2))) :=
    TauCeti.W1p0.denseRange_valueL_two
  have himg_cl : Set.range (TauCeti.W1p0.valueL (mu := volume) (Omega := Omega) (p := 2)) =
      TauCeti.W1p.valueL '' closure S := by
    rw [← TauCeti.coe_w1p0Submodule]; ext f; refine ⟨?_, ?_⟩
    · rintro ⟨u, rfl⟩
      exact ⟨u.1, u.2, (TauCeti.W1p.valueL_apply u.1).trans (TauCeti.W1p0.valueL_apply u).symm⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨⟨w, hw⟩, (TauCeti.W1p0.valueL_apply ⟨w, hw⟩).trans (TauCeti.W1p.valueL_apply w).symm⟩
  have himg_S : TauCeti.W1p.valueL '' S =
      Set.range (TauCeti.testFunctionLp (mu := volume) (Omega := Omega) 2) := by
    ext f; simp only [S, Set.mem_image, Set.mem_range, exists_exists_eq_and,
      TauCeti.W1p.valueL_apply, TauCeti.W1p.value_ofTestFunctionₗ]
  have hsub : Set.range (TauCeti.W1p0.valueL (mu := volume) (Omega := Omega) (p := 2)) ⊆
      closure (Set.range (TauCeti.testFunctionLp (mu := volume) (Omega := Omega) 2)) := by
    rw [himg_cl, ← himg_S]; exact image_closure_subset_closure_image TauCeti.W1p.valueL.continuous
  exact dense_closure.mp (h0.mono hsub)

private lemma exists_spatialH3_zero_traces_of_testFunction {L : ℝ} (hL : 0 < L)
    (phi : 𝓓(⟨Ioo (0 : ℝ) L, isOpen_Ioo⟩, ℝ)) :
    ∃ η : SpatialH3 L, h3ValueL η = TauCeti.testFunctionLp 2 phi ∧
      h3ToH1L η ∈ SpatialH01Submodule L ∧ h3DerivTrace0 hL η = 0 ∧ h3DerivTraceL hL η = 0 := by
  obtain ⟨η, hrep0, hrep1, _, _⟩ :=
    exists_spatialH3_of_contDiffOn hL ((phi.contDiff.of_le (by simp)).contDiffOn)
  have hev0 : (phi : ℝ → ℝ) =ᶠ[𝓝 (0 : ℝ)] 0 :=
    notMem_tsupport_iff_eventuallyEq.mp fun h ↦ by have := phi.tsupport_subset h; simp at this
  have hevL : (phi : ℝ → ℝ) =ᶠ[𝓝 L] 0 :=
    notMem_tsupport_iff_eventuallyEq.mp fun h ↦ by have := phi.tsupport_subset h; simp at this
  have hval : h3ValueL η = TauCeti.testFunctionLp 2 phi := by
    apply Lp.ext
    have hae_rep := TauCeti.W1p.value_ae_eq_intervalRepresentativeL hL (h3ToH1L η)
    rw [value_h3ToH1L] at hae_rep
    filter_upwards [hae_rep, TauCeti.testFunctionLp_apply_ae (mu := volume) 2 phi,
      ae_restrict_mem measurableSet_Ioo] with x hx1 hx2 hx_mem
    rw [hx1, hx2, ← h3Rep0L_apply, hrep0 (projIcc 0 L hL.le x),
      projIcc_of_mem hL.le (Ioo_subset_Icc_self hx_mem)]
  refine ⟨η, hval, (h3ToH1L_mem_h01_iff hL η).mpr ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [h3Trace0_apply, hrep0]; exact hev0.eq_of_nhds
  · rw [h3TraceL_apply, hrep0]; exact hevL.eq_of_nhds
  · rw [h3DerivTrace0_apply, hrep1]
    exact ((hasDerivWithinAt_const (0 : ℝ) (Icc (0 : ℝ) L) (0 : ℝ)).congr_of_eventuallyEq
      (hev0.filter_mono nhdsWithin_le_nhds) hev0.eq_of_nhds).derivWithin
      (uniqueDiffOn_Icc hL 0 (left_mem_Icc.mpr hL.le))
  · rw [h3DerivTraceL_apply, hrep1]
    exact ((hasDerivWithinAt_const L (Icc (0 : ℝ) L) (0 : ℝ)).congr_of_eventuallyEq
      (hevL.filter_mono nhdsWithin_le_nhds) hevL.eq_of_nhds).derivWithin
      (uniqueDiffOn_Icc hL L (right_mem_Icc.mpr hL.le))

private lemma mem_kdvDelayDomain_of_testFunctions {L : ℝ} (hL : 0 < L) (α β : ℝ)
    (φ₁ φ₂ : 𝓓(⟨Ioo (0 : ℝ) L, isOpen_Ioo⟩, ℝ)) :
    (WithLp.toLp 2 (WithLp.toLp 2
        (TauCeti.testFunctionLp 2 φ₁, TauCeti.testFunctionLp 2 φ₂),
        (0 : DelayL2)) : PhaseSpace L) ∈ kdvDelayDomain hL α β := by
  obtain ⟨η, hη_val, hη_0, hη_d0, hη_dL⟩ := exists_spatialH3_zero_traces_of_testFunction hL φ₁
  obtain ⟨ω, hω_val, hω_0, _, hω_dL⟩ := exists_spatialH3_zero_traces_of_testFunction hL φ₂
  rw [mem_kdvDelayDomain_iff]
  refine ⟨η, ω, 0, hη_val, hω_val, map_zero _, hη_0, hω_0, hη_d0, ?_, ?_⟩ <;> simp [hη_dL, hω_dL]

private lemma dense_pairL2_domain_lifts {L : ℝ} (hL : 0 < L) (α β : ℝ) :
    Dense {v : PairL2 L | (WithLp.toLp 2 (v, (0 : DelayL2)) : PhaseSpace L) ∈
      kdvDelayDomain hL α β} := by
  let ΩL : Opens ℝ := ⟨Ioo (0 : ℝ) L, isOpen_Ioo⟩
  let ePair := (WithLp.prodContinuousLinearEquiv 2 ℝ (SpatialL2 L) (SpatialL2 L)).symm
  refine (dense_image_homeomorph ePair.toHomeomorph
    ((dense_range_testFunctionLp_two ΩL).prod (dense_range_testFunctionLp_two ΩL))).mono ?_
  rintro _ ⟨⟨_, _⟩, ⟨⟨φ₁, rfl⟩, ⟨φ₂, rfl⟩⟩, rfl⟩
  exact mem_kdvDelayDomain_of_testFunctions hL α β φ₁ φ₂

private def sourceSmoothForcingSubmodule {L M d α β : ℝ} {τ : ℝ → ℝ}
    (hL : 0 < L) (_hτ : IsAdmissibleDelay M d τ) (_hgain : IsFeedbackGain α β d) {T : ℝ}
    (hT : 0 < T) : Submodule ℝ (Lp (PairL2 L) 1 (volume.restrict (Ioo (0 : ℝ) T))) where
  carrier := {f | ∃ g : C(Icc (0 : ℝ) T,
      LinearEvolution.GraphSpace (kdvDelayOpFamily hL α β τ 0)),
    (∀ t : Icc (0 : ℝ) T, (LinearEvolution.graphInclL _ (g t)).snd = 0) ∧
    (f : ℝ → PairL2 L) =ᵐ[volume.restrict (Ioo (0 : ℝ) T)]
      fun t ↦ (LinearEvolution.graphInclL _ (g (projIcc 0 T hT.le t))).fst}
  zero_mem' := ⟨0, fun _ ↦ rfl, by
    filter_upwards [Lp.coeFn_zero (PairL2 L) 1 (volume.restrict (Ioo (0 : ℝ) T))] with t ht
    rw [ht]; rfl⟩
  add_mem' := by
    rintro f₁ f₂ ⟨g₁, hg1_snd, hg1_ae⟩ ⟨g₂, hg2_snd, hg2_ae⟩
    refine ⟨g₁ + g₂, fun t ↦ ?_, ?_⟩
    · change (LinearEvolution.graphInclL _ (g₁ t + g₂ t)).snd = 0
      rw [map_add, WithLp.add_snd, hg1_snd t, hg2_snd t, add_zero]
    · filter_upwards [Lp.coeFn_add f₁ f₂, hg1_ae, hg2_ae] with t hadd h1 h2
      rw [hadd, Pi.add_apply, h1, h2]
      change _ = (LinearEvolution.graphInclL _ (g₁ _ + g₂ _)).fst; rw [map_add, WithLp.add_fst]
  smul_mem' := by
    rintro c f ⟨g, hg_snd, hg_ae⟩
    refine ⟨c • g, fun t ↦ ?_, ?_⟩
    · change (LinearEvolution.graphInclL _ (c • g t)).snd = 0
      rw [map_smul, WithLp.smul_snd, hg_snd t, smul_zero]
    · filter_upwards [Lp.coeFn_smul c f, hg_ae] with t hsm h1
      rw [hsm, Pi.smul_apply, h1]
      change _ = (LinearEvolution.graphInclL _ (c • g _)).fst; rw [map_smul, WithLp.smul_fst]

private lemma dense_sourceSmoothForcingSubmodule {L M d α β T : ℝ} {τ : ℝ → ℝ}
    (hL : 0 < L) (hτ : IsAdmissibleDelay M d τ) (hgain : IsFeedbackGain α β d) (hT : 0 < T) :
    Dense (sourceSmoothForcingSubmodule hL hτ hgain hT :
      Set (Lp (PairL2 L) 1 (volume.restrict (Ioo (0 : ℝ) T)))) := by
  let μT := volume.restrict (Ioo (0 : ℝ) T)
  have : IsFiniteMeasure μT :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  let D := sourceSmoothForcingSubmodule hL hτ hgain hT
  have hcl : D.topologicalClosure = ⊤ := by
    rw [eq_top_iff]; intro f _
    have hind : ∀ u : Lp.simpleFunc (PairL2 L) 1 μT,
        (u : Lp (PairL2 L) 1 μT) ∈ D.topologicalClosure :=
      Lp.simpleFunc.induction (by norm_num) ENNReal.coe_ne_top (fun v s hs hμs ↦ by
        rw [Lp.simpleFunc.coe_indicatorConst, ← SetLike.mem_coe,
          Submodule.topologicalClosure_coe, Metric.mem_closure_iff]
        intro ε hε; let c1 : ℝ := μT.real s + 1
        have hc1_pos : 0 < c1 := by dsimp [c1]; positivity
        obtain ⟨w, hw_dom, hw_dist⟩ :=
          Metric.mem_closure_iff.mp (dense_pairL2_domain_lifts hL α β v)
            ((ε / 2) / c1) (div_pos (half_pos hε) hc1_pos)
        rw [dist_eq_norm] at hw_dist
        have hw_mem_A : (WithLp.toLp 2 (w, (0 : DelayL2)) : PhaseSpace L) ∈
            (kdvDelayOpFamily hL α β τ 0).domain := by rw [kdvDelayOpFamily_domain]; exact hw_dom
        let zw : LinearEvolution.GraphSpace (kdvDelayOpFamily hL α β τ 0) := ⟨⟨_, hw_mem_A⟩⟩
        have hzw_eq : LinearEvolution.graphInclL _ zw = WithLp.toLp 2 (w, (0 : DelayL2)) := rfl
        have hint_ind : Integrable (s.indicator (fun _ ↦ (1 : ℝ))) μT :=
          (memLp_indicator_const 1 hs.nullMeasurableSet 1 (.inr hμs.ne)).integrable le_rfl
        let η : ℝ := (ε / 2) / (‖w‖ + 1)
        obtain ⟨ψ, hψ_int, _⟩ := hint_ind.exists_boundedContinuous_integral_sub_le
          (div_pos (half_pos hε) (by positivity : 0 < ‖w‖ + 1))
        let g : C(Icc (0 : ℝ) T, LinearEvolution.GraphSpace (kdvDelayOpFamily hL α β τ 0)) :=
          ⟨fun t ↦ ψ t.1 • zw, (ψ.continuous.comp continuous_subtype_val).smul continuous_const⟩
        have hf0_int : Integrable (fun t ↦ ψ t • w) μT :=
          Integrable.of_bound ((ψ.continuous.aestronglyMeasurable).smul aestronglyMeasurable_const)
            (‖ψ‖ * ‖w‖) (Eventually.of_forall fun t ↦ (norm_smul _ _).trans_le <|
              mul_le_mul_of_nonneg_right (ψ.norm_coe_le_norm t) (norm_nonneg w))
        let f₀ : Lp (PairL2 L) 1 μT := (memLp_one_iff_integrable.mpr hf0_int).toLp (fun t ↦ ψ t • w)
        have hf₀_mem : f₀ ∈ D := ⟨g, fun t ↦ by
          change (LinearEvolution.graphInclL _ (ψ t.1 • zw)).snd = 0
          rw [map_smul, WithLp.smul_snd, hzw_eq]; simp,
          by filter_upwards [(memLp_one_iff_integrable.mpr hf0_int).coeFn_toLp,
               ae_restrict_mem measurableSet_Ioo] with t ht hmem
             rw [ht]
             change ψ t • w = (LinearEvolution.graphInclL _ (ψ (projIcc 0 T hT.le t).1 • zw)).fst
             rw [projIcc_of_mem hT.le (Ioo_subset_Icc_self hmem), map_smul,
               WithLp.smul_fst, hzw_eq]; rfl⟩
        have h1 : ‖indicatorConstLp 1 hs hμs.ne v - indicatorConstLp 1 hs hμs.ne w‖ < ε / 2 := by
          rw [indicatorConstLp_sub]; refine norm_indicatorConstLp_le.trans_lt ?_
          norm_num [ENNReal.toReal_one]
          have hlt : ‖v - w‖ * c1 < ((ε / 2) / c1) * c1 := mul_lt_mul_of_pos_right hw_dist hc1_pos
          rw [div_mul_cancel₀ _ hc1_pos.ne'] at hlt
          exact (mul_le_mul_of_nonneg_left (by dsimp [c1]; linarith) (norm_nonneg _)).trans_lt hlt
        have h2 : ‖indicatorConstLp 1 hs hμs.ne w - f₀‖ < ε / 2 := by
          rw [L1.norm_eq_integral_norm]
          have hcongr : ∫ t, ‖(indicatorConstLp 1 hs hμs.ne w - f₀) t‖ ∂μT =
              ∫ t, |s.indicator (fun _ ↦ (1 : ℝ)) t - ψ t| * ‖w‖ ∂μT := by
            refine integral_congr_ae ?_
            filter_upwards [Lp.coeFn_sub (indicatorConstLp 1 hs hμs.ne w) f₀,
              indicatorConstLp_coeFn (μ := μT) (p := 1) (hs := hs) (hμs := hμs.ne) (c := w),
              (memLp_one_iff_integrable.mpr hf0_int).coeFn_toLp] with t hsub hind hψ
            rw [hsub, Pi.sub_apply, hind, hψ]
            by_cases hts : t ∈ s
            · rw [Set.indicator_of_mem hts, Set.indicator_of_mem hts,
                show w - ψ t • w = (1 - ψ t) • w from by rw [sub_smul, one_smul],
                norm_smul, Real.norm_eq_abs]
            · rw [Set.indicator_of_notMem hts, Set.indicator_of_notMem hts, zero_sub, zero_sub,
                norm_neg, norm_smul, Real.norm_eq_abs, abs_neg]
          rw [hcongr, integral_mul_const]
          have hlt_w : η * ‖w‖ < ε / 2 := by
            dsimp [η]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith [half_pos hε]
          exact (mul_le_mul_of_nonneg_right (by simpa only [Real.norm_eq_abs] using hψ_int)
            (norm_nonneg w)).trans_lt hlt_w
        refine ⟨f₀, hf₀_mem, ?_⟩; rw [dist_eq_norm]
        exact (norm_sub_le_norm_sub_add_norm_sub _ (indicatorConstLp 1 hs hμs.ne w) _).trans_lt
          (add_lt_add h1 h2 |>.trans_eq (add_halves ε)))
        (fun _ _ _ _ _ pf pg ↦ D.topologicalClosure.add_mem pf pg)
    exact (Lp.simpleFunc.denseRange (by norm_num)).induction_on f
      D.isClosed_topologicalClosure fun u ↦ hind u
  intro f; simpa only [Submodule.topologicalClosure_coe] using
    (show f ∈ (D.topologicalClosure : Set _) by rw [hcl]; trivial)

private def sourceClassicalSubmodule {L M d α β : ℝ} {τ : ℝ → ℝ}
    (hL : 0 < L) (hτ : IsAdmissibleDelay M d τ) (hgain : IsFeedbackGain α β d) {T : ℝ}
    (hT : 0 < T) : Submodule ℝ (PhaseSpace L × Lp (PairL2 L) 1 (volume.restrict (Ioo (0 : ℝ) T))) :=
  (kdvDelayDomain hL α β).prod (sourceSmoothForcingSubmodule hL hτ hgain hT)

private lemma denseRange_sourceClassicalSubmodule {L M d α β T : ℝ} {τ : ℝ → ℝ}
    (hL : 0 < L) (hτ : IsAdmissibleDelay M d τ) (hgain : IsFeedbackGain α β d) (hT : 0 < T) :
    DenseRange (sourceClassicalSubmodule hL hτ hgain hT).subtypeL := by
  rw [DenseRange, Submodule.coe_subtypeL, Submodule.coe_subtype, Subtype.range_val]
  exact (dense_kdvDelayDomain hL α β).prod (dense_sourceSmoothForcingSubmodule hL hτ hgain hT)

private lemma isUniformInducing_sourceClassicalSubmodule {L M d α β T : ℝ} {τ : ℝ → ℝ}
    (hL : 0 < L) (hτ : IsAdmissibleDelay M d τ) (hgain : IsFeedbackGain α β d) (hT : 0 < T) :
    IsUniformInducing (sourceClassicalSubmodule hL hτ hgain hT).subtypeL :=
  isometry_subtype_coe.isUniformInducing

/-! ### Section 3: Explicit Inhomogeneous Constant and Classical A Priori Estimates -/

/-- Explicit positive constant `C(α, β, d, τ₀, L, T)` in the inhomogeneous linear a priori
estimates `\label{eq:APsou1}` (Theorem 2.5), valid for all feedback gains `(α, β, d)` satisfying
`IsFeedbackGain α β d` (including `β = 0`). -/
def kdvSourceConst (α β d τ₀ L T : ℝ) : ℝ :=
  let c₀ : ℝ := min (1 / 2 : ℝ) (effGain α β * τ₀ / 2)
  let c₁ : ℝ := max (1 / 2 : ℝ) (effGain α β * τ₀ / 2)
  let g : ℝ := effTraceGap α β d
  let A₀ : ℝ := max (2 * c₁ / c₀) (1 / c₀ ^ 2)
  let A_tr : ℝ := max (2 * c₁ / g) (1 / (g * c₀))
  let A_d : ℝ := (2 / 3 : ℝ) * ((2 * L + T / 2) * A₀ + (α ^ 2 + 1 / 2) * L * A_tr + L)
  max ((Real.sqrt T + 1) * (Real.sqrt A₀ + Real.sqrt A_d)) (Real.sqrt A_tr)

theorem kdvSourceConst_def (α β d τ₀ L T : ℝ) :
    kdvSourceConst α β d τ₀ L T =
      let c₀ : ℝ := min (1 / 2 : ℝ) (effGain α β * τ₀ / 2)
      let c₁ : ℝ := max (1 / 2 : ℝ) (effGain α β * τ₀ / 2)
      let g : ℝ := effTraceGap α β d
      let A₀ : ℝ := max (2 * c₁ / c₀) (1 / c₀ ^ 2)
      let A_tr : ℝ := max (2 * c₁ / g) (1 / (g * c₀))
      let A_d : ℝ := (2 / 3 : ℝ) * ((2 * L + T / 2) * A₀ + (α ^ 2 + 1 / 2) * L * A_tr + L)
      max ((Real.sqrt T + 1) * (Real.sqrt A₀ + Real.sqrt A_d)) (Real.sqrt A_tr) := by rfl

/-- Strict positivity of `kdvSourceConst` for `0 < L`, `0 < T`, `0 < τ₀`, and
`IsFeedbackGain α β d`. -/
theorem kdvSourceConst_pos {α β d τ₀ L T : ℝ} (_hL : 0 < L) (_hT : 0 < T) (hτ₀ : 0 < τ₀)
    (hgain : IsFeedbackGain α β d) : 0 < kdvSourceConst α β d τ₀ L T := by
  rw [kdvSourceConst_def]; dsimp only
  set c₀ := min (1 / 2 : ℝ) (effGain α β * τ₀ / 2)
  set A₀ := max (2 * max (1 / 2 : ℝ) (effGain α β * τ₀ / 2) / c₀) (1 / c₀ ^ 2)
  have hc₀ : 0 < c₀ := lt_min (by norm_num) (by have := effGain_pos hgain; positivity)
  have h1 : 0 < Real.sqrt A₀ :=
    Real.sqrt_pos.mpr (lt_of_lt_of_le (by positivity) (le_max_right _ _))
  have h2 : 0 ≤ Real.sqrt ((2 / 3 : ℝ) * ((2 * L + T / 2) * A₀ + (α ^ 2 + 1 / 2) * L *
      max (2 * max (1 / 2 : ℝ) (effGain α β * τ₀ / 2) / effTraceGap α β d)
        (1 / (effTraceGap α β d * c₀)) + L)) := Real.sqrt_nonneg _
  have h3 : 1 ≤ Real.sqrt T + 1 := le_add_of_nonneg_left (Real.sqrt_nonneg T)
  exact lt_of_lt_of_le (by nlinarith) (le_max_left _ _)

private lemma kdvSourceConst_bounds {α β d τ₀ L T : ℝ}
    (_hL : 0 < L) (_hT : 0 < T) (hτ₀ : 0 < τ₀) (hgain : IsFeedbackGain α β d) :
    let c₀ : ℝ := min (1 / 2 : ℝ) (effGain α β * τ₀ / 2)
    let c₁ : ℝ := max (1 / 2 : ℝ) (effGain α β * τ₀ / 2)
    let g : ℝ := effTraceGap α β d
    let A₀ : ℝ := max (2 * c₁ / c₀) (1 / c₀ ^ 2)
    let A_tr : ℝ := max (2 * c₁ / g) (1 / (g * c₀))
    let A_d : ℝ := (2 / 3 : ℝ) * ((2 * L + T / 2) * A₀ + (α ^ 2 + 1 / 2) * L * A_tr + L)
    Real.sqrt A₀ + Real.sqrt A_d ≤ kdvSourceConst α β d τ₀ L T ∧
      A_tr ≤ (kdvSourceConst α β d τ₀ L T) ^ 2 := by
  intro c₀ c₁ g A₀ A_tr A_d
  have hc₀ : 0 < c₀ := lt_min (by norm_num) (by have := effGain_pos hgain; positivity)
  have hg : 0 < g := effTraceGap_pos hgain
  have hAtr_nn : 0 ≤ A_tr := le_trans (by positivity) (le_max_right _ _)
  refine ⟨?_, ?_⟩
  · rw [kdvSourceConst_def]; exact (le_mul_of_one_le_left (by positivity)
      (le_add_of_nonneg_left (Real.sqrt_nonneg T))).trans (le_max_left _ _)
  · have hs : Real.sqrt A_tr ≤ kdvSourceConst α β d τ₀ L T := by
      rw [kdvSourceConst_def]; exact le_max_right _ _
    simpa only [Real.sq_sqrt hAtr_nn] using pow_le_pow_left₀ (Real.sqrt_nonneg _) hs 2

private lemma source_apriori_scalar_bounds {L α β d τ₀ T M_u p1 p2 I_tr I_der : ℝ}
    (hL : 0 < L) (hT : 0 < T) (hτ₀ : 0 < τ₀) (hgain : IsFeedbackGain α β d)
    (_hMu_nn : 0 ≤ M_u) (hp1_nn : 0 ≤ p1) (hp2_nn : 0 ≤ p2)
    (hMu_raw : min (1 / 2 : ℝ) (effGain α β * τ₀ / 2) * M_u ^ 2 ≤
      max (1 / 2 : ℝ) (effGain α β * τ₀ / 2) * p1 ^ 2 + M_u * p2)
    (hItr_raw : effTraceGap α β d * I_tr ≤
      max (1 / 2 : ℝ) (effGain α β * τ₀ / 2) * p1 ^ 2 + M_u * p2)
    (hIder_raw : (3 / 2 : ℝ) * I_der ≤
      (2 * L + T / 2) * M_u ^ 2 + (α ^ 2 + 1 / 2) * L * I_tr + L * p2 ^ 2) :
    let c₀ : ℝ := min (1 / 2 : ℝ) (effGain α β * τ₀ / 2)
    let c₁ : ℝ := max (1 / 2 : ℝ) (effGain α β * τ₀ / 2)
    let gGap : ℝ := effTraceGap α β d
    let A₀ : ℝ := max (2 * c₁ / c₀) (1 / c₀ ^ 2)
    let A_tr : ℝ := max (2 * c₁ / gGap) (1 / (gGap * c₀))
    let A_d : ℝ := (2 / 3 : ℝ) * ((2 * L + T / 2) * A₀ + (α ^ 2 + 1 / 2) * L * A_tr + L)
    M_u ≤ Real.sqrt A₀ * (p1 + p2) ∧
      I_tr ≤ (kdvSourceConst α β d τ₀ L T) ^ 2 * (p1 ^ 2 + p2 ^ 2) ∧
      I_der ≤ A_d * (p1 ^ 2 + p2 ^ 2) := by
  intro c₀ c₁ gGap A₀ A_tr A_d
  have hc₀_pos : 0 < c₀ := lt_min (by norm_num) (by have := effGain_pos hgain; positivity)
  have hgGap_pos : 0 < gGap := effTraceGap_pos hgain
  have hA₀_pos : 0 < A₀ := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hyoung : M_u * p2 ≤ (c₀ / 2) * M_u ^ 2 + (1 / (2 * c₀)) * p2 ^ 2 := by
    have hsq : 0 ≤ (c₀ * M_u - p2) ^ 2 := sq_nonneg _
    have h3 : (2 * c₀) * ((c₀ / 2) * M_u ^ 2 + (1 / (2 * c₀)) * p2 ^ 2) =
        c₀ ^ 2 * M_u ^ 2 + p2 ^ 2 := by field_simp [hc₀_pos.ne']
    exact le_of_mul_le_mul_left (by rw [h3]; nlinarith only [hsq]) (by linarith only [hc₀_pos])
  have hMu_half : (c₀ / 2) * M_u ^ 2 ≤ c₁ * p1 ^ 2 + (1 / (2 * c₀)) * p2 ^ 2 := by
    change c₀ * M_u ^ 2 ≤ c₁ * p1 ^ 2 + M_u * p2 at hMu_raw; linarith only [hMu_raw, hyoung]
  have h1c₀ : (1 / c₀) * p2 ^ 2 = 2 * ((1 / (2 * c₀)) * p2 ^ 2) := by field_simp [hc₀_pos.ne']
  have hc₀_A1 : 2 * c₁ ≤ c₀ * A₀ := by
    have h := mul_le_mul_of_nonneg_left (le_max_left (2 * c₁ / c₀) (1 / c₀ ^ 2)) hc₀_pos.le
    rwa [mul_div_cancel₀ _ hc₀_pos.ne'] at h
  have hc₀_A2 : 1 / c₀ ≤ c₀ * A₀ := by
    have h := mul_le_mul_of_nonneg_left (le_max_right (2 * c₁ / c₀) (1 / c₀ ^ 2)) hc₀_pos.le
    have hsq : c₀ * (1 / c₀ ^ 2) = 1 / c₀ := by field_simp [hc₀_pos.ne']
    rwa [hsq] at h
  have hMu_sq_bd : M_u ^ 2 ≤ A₀ * (p1 ^ 2 + p2 ^ 2) := by
    have hmul2 : c₀ * M_u ^ 2 ≤ 2 * c₁ * p1 ^ 2 + (1 / c₀) * p2 ^ 2 := by
      linarith only [hMu_half, h1c₀]
    exact le_of_mul_le_mul_left (by
      rw [show c₀ * (A₀ * (p1 ^ 2 + p2 ^ 2)) = (c₀ * A₀) * p1 ^ 2 + (c₀ * A₀) * p2 ^ 2 by ring]
      nlinarith only [hmul2, hc₀_A1, hc₀_A2, sq_nonneg p1, sq_nonneg p2]) hc₀_pos
  have htr_sq_bd : I_tr ≤ A_tr * (p1 ^ 2 + p2 ^ 2) := by
    change gGap * I_tr ≤ c₁ * p1 ^ 2 + M_u * p2 at hItr_raw
    have hgap_le : gGap * I_tr ≤ 2 * c₁ * p1 ^ 2 + (1 / c₀) * p2 ^ 2 := by
      linarith only [hItr_raw, hyoung, hMu_half, h1c₀]
    have hg1 : 2 * c₁ ≤ gGap * A_tr := by
      have h := mul_le_mul_of_nonneg_left (le_max_left (2 * c₁ / gGap) (1 / (gGap * c₀)))
        hgGap_pos.le
      rwa [mul_div_cancel₀ _ hgGap_pos.ne'] at h
    have hg2 : 1 / c₀ ≤ gGap * A_tr := by
      have h := mul_le_mul_of_nonneg_left (le_max_right (2 * c₁ / gGap) (1 / (gGap * c₀)))
        hgGap_pos.le
      have hsq : gGap * (1 / (gGap * c₀)) = 1 / c₀ := by field_simp [hgGap_pos.ne', hc₀_pos.ne']
      rwa [hsq] at h
    exact le_of_mul_le_mul_left (by
      rw [show gGap * (A_tr * (p1 ^ 2 + p2 ^ 2)) =
        (gGap * A_tr) * p1 ^ 2 + (gGap * A_tr) * p2 ^ 2 by ring]
      nlinarith only [hgap_le, hg1, hg2, sq_nonneg p1, sq_nonneg p2]) hgGap_pos
  have hMu_bd : M_u ≤ Real.sqrt A₀ * (p1 + p2) := by
    refine le_of_sq_le_sq ?_ (by positivity); rw [mul_pow, Real.sq_sqrt hA₀_pos.le]
    exact hMu_sq_bd.trans (mul_le_mul_of_nonneg_left (by nlinarith only [hp1_nn, hp2_nn])
      hA₀_pos.le)
  have htr_bd : I_tr ≤ (kdvSourceConst α β d τ₀ L T) ^ 2 * (p1 ^ 2 + p2 ^ 2) :=
    htr_sq_bd.trans (mul_le_mul_of_nonneg_right
      (kdvSourceConst_bounds hL hT hτ₀ hgain).2 (by positivity))
  have hder_bd : I_der ≤ A_d * (p1 ^ 2 + p2 ^ 2) := by
    have htr_m : (α ^ 2 + 1 / 2) * L * I_tr ≤ (α ^ 2 + 1 / 2) * L * A_tr * (p1 ^ 2 + p2 ^ 2) :=
      (mul_le_mul_of_nonneg_left htr_sq_bd (by positivity)).trans_eq (by ring)
    have hMu_m : (2 * L + T / 2) * M_u ^ 2 ≤ (2 * L + T / 2) * A₀ * (p1 ^ 2 + p2 ^ 2) :=
      (mul_le_mul_of_nonneg_left hMu_sq_bd (by positivity)).trans_eq (by ring)
    have hL_m : L * p2 ^ 2 ≤ L * (p1 ^ 2 + p2 ^ 2) := by nlinarith only [sq_nonneg p1, hL.le]
    have h32 : (3 / 2 : ℝ) * I_der ≤
        ((2 * L + T / 2) * A₀ + (α ^ 2 + 1 / 2) * L * A_tr + L) * (p1 ^ 2 + p2 ^ 2) := by
      linarith only [hIder_raw, htr_m, hMu_m, hL_m]
    dsimp [A_d]; linarith only [h32]
  exact ⟨hMu_bd, htr_bd, hder_bd⟩

private lemma pairL2_fst_norm_le {L : ℝ} (v : PhaseSpace L) : ‖v.fst‖ ≤ ‖v‖ :=
  le_of_sq_le_sq
    (by rw [WithLp.prod_norm_sq_eq_of_L2 v]; nlinarith [sq_nonneg ‖v.snd‖]) (norm_nonneg _)

private lemma spatial_pair_comp_norm_le {L : ℝ} (v : PairL2 L) :
    ‖v.fst‖ ≤ ‖v‖ ∧ ‖v.snd‖ ≤ ‖v‖ :=
  ⟨le_of_sq_le_sq (by rw [WithLp.prod_norm_sq_eq_of_L2 v]; nlinarith [sq_nonneg ‖v.snd‖])
      (norm_nonneg _),
   le_of_sq_le_sq (by rw [WithLp.prod_norm_sq_eq_of_L2 v]; nlinarith [sq_nonneg ‖v.fst‖])
      (norm_nonneg _)⟩

private lemma morawetz_forcing_integral_le {L T M_u fNorm : ℝ} (hL : 0 < L) (_hT : 0 < T)
    (_hMu : 0 ≤ M_u) {u : ℝ → PhaseSpace L} {f_cont : ℝ → PairL2 L}
    (hu_cont : ContinuousOn u (Icc 0 T)) (hf_cont : Continuous f_cont)
    (hfst_le_Mu : ∀ s ∈ Icc (0 : ℝ) T, ‖(u s).fst‖ ≤ M_u)
    (hf_norm : ∫ t in Ioo (0 : ℝ) T, ‖f_cont t‖ = fNorm) :
    ∫ t in Ioo (0 : ℝ) T, (⟪(f_cont t).fst, coordMulL2L L (u t).fst.snd⟫_ℝ +
      ⟪(f_cont t).snd, coordMulL2L L (u t).fst.fst⟫_ℝ) ≤ L * (M_u ^ 2 + fNorm ^ 2) := by
  let u1c := ((coordMulL2L L).comp ((pairFstL L).comp (phaseFstL L))).continuous.comp_continuousOn
    hu_cont
  let u2c := ((coordMulL2L L).comp ((pairSndL L).comp (phaseFstL L))).continuous.comp_continuousOn
    hu_cont
  have hif : Integrable (fun t ↦ ⟪(f_cont t).fst, coordMulL2L L (u t).fst.snd⟫_ℝ +
      ⟪(f_cont t).snd, coordMulL2L L (u t).fst.fst⟫_ℝ) (volume.restrict (Ioo (0 : ℝ) T)) :=
    integrable_Ioo_of_cont
      ((((pairFstL L).continuous.comp_continuousOn hf_cont.continuousOn).inner u2c).add
        (((pairSndL L).continuous.comp_continuousOn hf_cont.continuousOn).inner u1c))
  have hmono := integral_mono_ae hif
      ((integrable_Ioo_of_cont hf_cont.continuousOn.norm).const_mul (2 * L * M_u)) <| by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    obtain ⟨huf0, hus0⟩ := spatial_pair_comp_norm_le (u t).fst
    obtain ⟨hff, hfs⟩ := spatial_pair_comp_norm_le (f_cont t)
    have hMu_f := hfst_le_Mu t (Ioo_subset_Icc_self ht)
    have hm1 : ‖coordMulL2L L (u t).fst.snd‖ ≤ L * M_u :=
      (norm_coordMulL2L_le L _).trans <| by
        rw [abs_of_nonneg hL.le]; exact mul_le_mul_of_nonneg_left (hus0.trans hMu_f) hL.le
    have hm2 : ‖coordMulL2L L (u t).fst.fst‖ ≤ L * M_u :=
      (norm_coordMulL2L_le L _).trans <| by
        rw [abs_of_nonneg hL.le]; exact mul_le_mul_of_nonneg_left (huf0.trans hMu_f) hL.le
    have t1 : ⟪(f_cont t).fst, coordMulL2L L (u t).fst.snd⟫_ℝ ≤ L * M_u * ‖f_cont t‖ :=
      (real_inner_le_norm _ _).trans <|
        (mul_le_mul hff hm1 (norm_nonneg _) (norm_nonneg _)).trans_eq (by ring)
    have t2 : ⟪(f_cont t).snd, coordMulL2L L (u t).fst.fst⟫_ℝ ≤ L * M_u * ‖f_cont t‖ :=
      (real_inner_le_norm _ _).trans <|
        (mul_le_mul hfs hm2 (norm_nonneg _) (norm_nonneg _)).trans_eq (by ring)
    linarith only [t1, t2]
  rw [integral_const_mul, hf_norm] at hmono
  exact hmono.trans (by nlinarith only [sq_nonneg (M_u - fNorm), hL.le])

private lemma classical_source_estimates {L M d α β T : ℝ} {τ : ℝ → ℝ}
    (hL : 0 < L) (hτ : IsAdmissibleDelay M d τ) (hgain : IsFeedbackGain α β d) (hT : 0 < T)
    {p : PhaseSpace L × Lp (PairL2 L) 1 (volume.restrict (Ioo (0 : ℝ) T))}
    (hp : p ∈ sourceClassicalSubmodule hL hτ hgain hT) :
    ∃ uz : ℝ → LinearEvolution.GraphSpace (kdvDelayOpFamily hL α β τ 0),
      ContinuousOn uz (Icc (0 : ℝ) T) ∧
      (∀ t (ht : t ∈ Icc (0 : ℝ) T),
        LinearEvolution.graphInclL _ (uz t) = kdvSourceMildSol hL hτ hgain hT p.1 p.2 ⟨t, ht⟩) ∧
      (∀ t : Icc (0 : ℝ) T, ‖kdvSourceMildSol hL hτ hgain hT p.1 p.2 t‖ ≤
        Real.sqrt (max (2 * max (1 / 2 : ℝ) (effGain α β * τ 0 / 2) /
          min (1 / 2 : ℝ) (effGain α β * τ 0 / 2))
          (1 / (min (1 / 2 : ℝ) (effGain α β * τ 0 / 2)) ^ 2)) * (‖p.1‖ + ‖p.2‖)) ∧
      (∫ t in Ioo (0 : ℝ) T,
          ((graphEtaDerivTraceL hL hτ hgain (uz t)) ^ 2 +
            (graphDelayTrace1L hL hτ hgain (uz t)) ^ 2) ≤
        (kdvSourceConst α β d (τ 0) L T) ^ 2 * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)) ∧
      (∫ t in Ioo (0 : ℝ) T, ‖pairH1DerivL L (graphPairH1L hL hτ hgain (uz t))‖ ^ 2 ≤
        (2 / 3 : ℝ) * ((2 * L + T / 2) * max (2 * max (1 / 2 : ℝ) (effGain α β * τ 0 / 2) /
            min (1 / 2 : ℝ) (effGain α β * τ 0 / 2))
            (1 / (min (1 / 2 : ℝ) (effGain α β * τ 0 / 2)) ^ 2) +
          (α ^ 2 + 1 / 2) * L * max (2 * max (1 / 2 : ℝ) (effGain α β * τ 0 / 2) /
              effTraceGap α β d)
            (1 / (effTraceGap α β d * min (1 / 2 : ℝ) (effGain α β * τ 0 / 2))) + L) *
          (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)) := by
  rcases hp with ⟨hp1, g, hg_snd, hg_ae⟩
  let z₀ : LinearEvolution.GraphSpace (kdvDelayOpFamily hL α β τ 0) :=
    ⟨⟨p.1, by rwa [kdvDelayOpFamily_domain]⟩⟩
  let g_ext := fun t ↦ g (projIcc 0 T hT.le t)
  let f_cont : ℝ → PairL2 L := fun t ↦ (LinearEvolution.graphInclL _ (g_ext t)).fst
  let forc_cont : ℝ → PhaseSpace L := fun t ↦ LinearEvolution.graphInclL _ (g_ext t)
  have hg_cont : Continuous g_ext := g.continuous.comp continuous_projIcc
  have hf_cont_all : Continuous f_cont :=
    ((phaseFstL L).comp (LinearEvolution.graphInclL _)).continuous.comp hg_cont
  have hforc_eq : ∀ t, forc_cont t = WithLp.toLp 2 (f_cont t, (0 : DelayL2)) := fun t ↦
    WithLp.ofLp_injective 2 <| Prod.ext rfl (hg_snd (projIcc 0 T hT.le t))
  have hW :=
    (exists_isKatoEvolutionFamily_kdvEvolutionFamily hL hτ hgain hT).choose_spec.choose_spec
  obtain ⟨_, uz, huz_cont, huz_eq, _, _, hu_deriv⟩ :=
    LinearEvolution.isNonautClassicalSolutionOn_duhamelEvolution hW
      (hasLipschitzGeneratorDeriv_kdvDelayOpFamily hL hτ hgain hT) hT.le z₀ hg_cont.continuousOn
  let u : ℝ → PhaseSpace L :=
    LinearEvolution.duhamelEvolution (kdvEvolutionFamily hL hτ hgain) p.1 forc_cont
  have hu_mild : ∀ t (ht : t ∈ Icc (0 : ℝ) T),
      u t = kdvSourceMildSol hL hτ hgain hT p.1 p.2 ⟨t, ht⟩ := fun t ht ↦ by
    dsimp only [u]
    rw [kdvSourceMildSol_apply, LinearEvolution.duhamelEvolution_def,
      LinearEvolution.duhamelEvolution_def]
    congr 1; refine integral_congr_ae ?_
    have hae_T : (fun s ↦ forc_cont s) =ᵐ[volume.restrict (Ioc (0 : ℝ) T)]
        fun s ↦ WithLp.toLp 2 (p.2 s, (0 : DelayL2)) := by
      rw [restrict_Ioo_eq_restrict_Ioc.symm]
      filter_upwards [hg_ae] with s hs; rw [hforc_eq s, hs]
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right ht.2) hae_T]
      with s hs; rw [hs]
  have hdu : ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt u
      (LinearEvolution.operatorOnGraphL (isClosed_kdvDelayOpFamily hL hτ hgain 0)
        (isClosed_kdvDelayOpFamily hL hτ hgain t)
        (kdvDelayOpFamily_domain_eq hL α β τ t) (uz t) + WithLp.toLp 2 (f_cont t, 0))
      (Icc (0 : ℝ) T) t := fun t ht ↦ by
    obtain ⟨hd, hu'_eq⟩ := hu_deriv t ht
    rw [← hforc_eq t, ← hu'_eq]; exact hd
  set M_u : ℝ := ‖kdvSourceMildSol hL hτ hgain hT p.1 p.2‖
  have hM_u_nn : 0 ≤ M_u := norm_nonneg _
  have hf_norm_eq : ∫ t in Ioo (0 : ℝ) T, ‖f_cont t‖ = ‖p.2‖ := by
    rw [L1.norm_eq_integral_norm]
    exact integral_congr_ae (hg_ae.mono fun t ht ↦ by dsimp only [f_cont, g_ext]; rw [ht])
  have hint_f_cont : Integrable (fun t ↦ ‖f_cont t‖) (volume.restrict (Ioo (0 : ℝ) T)) :=
    integrable_Ioo_of_cont hf_cont_all.continuousOn.norm
  have hfst_le_Mu : ∀ s ∈ Icc (0 : ℝ) T, ‖(u s).fst‖ ≤ M_u := fun s hs ↦
    (pairL2_fst_norm_le _).trans <| by
      rw [hu_mild s hs]; exact (kdvSourceMildSol hL hτ hgain hT p.1 p.2).norm_coe_le_norm ⟨s, hs⟩
  have hu_cont : ContinuousOn u (Icc 0 T) :=
    ((LinearEvolution.graphInclL _).continuous.comp_continuousOn huz_cont).congr
      fun t ht ↦ (huz_eq t ht).symm
  have hint_uf : ∀ s ∈ Icc (0 : ℝ) T,
      ∫ t in Ioo (0 : ℝ) s, ⟪(u t).fst, f_cont t⟫_ℝ ≤ M_u * ‖p.2‖ := fun s hs ↦ by
    have h1 := integrable_Ioo_of_cont <| (((phaseFstL L).continuous.comp_continuousOn
      (hu_cont.mono (Icc_subset_Icc_right hs.2))).inner
      (hf_cont_all.continuousOn.mono (Icc_subset_Icc_right hs.2)))
    have h2 := (hint_f_cont.mono_measure
      (Measure.restrict_mono (Ioo_subset_Ioo_right hs.2) le_rfl)).const_mul M_u
    have hmono := integral_mono_ae h1 h2 <| by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact (real_inner_le_norm _ _).trans <|
        mul_le_mul_of_nonneg_right (hfst_le_Mu t ⟨ht.1.le, ht.2.le.trans hs.2⟩) (norm_nonneg _)
    rw [integral_const_mul] at hmono
    have hsub := setIntegral_mono_set hint_f_cont (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Eventually.of_forall (Ioo_subset_Ioo_right hs.2))
    rw [hf_norm_eq] at hsub; exact hmono.trans (mul_le_mul_of_nonneg_left hsub hM_u_nn)
  set c₀ := min (1 / 2 : ℝ) (effGain α β * τ 0 / 2)
  set c₁ := max (1 / 2 : ℝ) (effGain α β * τ 0 / 2)
  set gGap := effTraceGap α β d
  have hc₀_pos : 0 < c₀ :=
    lt_min (by norm_num) (by have := effGain_pos hgain; have := hτ.tau_zero_pos; positivity)
  have hgGap_pos : 0 < gGap := effTraceGap_pos hgain
  set a : ℝ → ℝ := fun t ↦ graphEtaDerivTraceL hL hτ hgain (uz t)
  set b : ℝ → ℝ := fun t ↦ graphDelayTrace1L hL hτ hgain (uz t)
  have hu0_eq : u 0 = p.1 := by
    rw [hu_mild 0 ⟨le_rfl, hT.le⟩]; exact kdvSourceMildSol_zero hL hτ hgain hT p.1 p.2
  have heff_all : ∀ s ∈ Icc (0 : ℝ) T,
      effEnergy α β (τ s) (u s) + gGap * ∫ t in Ioo (0 : ℝ) s, (a t ^ 2 + b t ^ 2) ≤
        c₁ * ‖p.1‖ ^ 2 + M_u * ‖p.2‖ := fun s hs ↦ by
    have h := classical_effEnergy_trace_bound hL hτ hgain huz_cont huz_eq
      hf_cont_all.continuousOn hdu hs
    change effEnergy α β (τ s) (u s) + gGap * ∫ t in Ioo (0 : ℝ) s, (a t ^ 2 + b t ^ 2) ≤
        effEnergy α β (τ 0) (u 0) + ∫ t in Ioo (0 : ℝ) s, ⟪(u t).fst, f_cont t⟫_ℝ at h
    rw [hu0_eq] at h; linarith [effEnergy_zero_le_norm_sq α β (τ 0) p.1, hint_uf s hs]
  have hMu_raw : c₀ * M_u ^ 2 ≤ c₁ * ‖p.1‖ ^ 2 + M_u * ‖p.2‖ := by
    let R : ℝ := Real.sqrt ((c₁ * ‖p.1‖ ^ 2 + M_u * ‖p.2‖) / c₀)
    have hpos_num : 0 ≤ c₁ * ‖p.1‖ ^ 2 + M_u * ‖p.2‖ := by
      have : 0 ≤ c₁ := by positivity
      positivity
    have hMu_le_R : M_u ≤ R := (ContinuousMap.norm_le _ (Real.sqrt_nonneg _)).mpr fun s ↦ by
      rw [← hu_mild s.1 s.2]
      have htr_nn : 0 ≤ gGap * ∫ t in Ioo (0 : ℝ) s.1, (a t ^ 2 + b t ^ 2) :=
        mul_nonneg hgGap_pos.le (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ by positivity)
      have hdiv_le : ‖u s.1‖ ^ 2 ≤ R ^ 2 := by
        rw [Real.sq_sqrt (div_nonneg hpos_num hc₀_pos.le), le_div_iff₀ hc₀_pos]
        linarith only [heff_all s.1 s.2, htr_nn, (effEnergy_bounds hτ hgain s.2.1 (u s.1)).1]
      exact le_of_sq_le_sq hdiv_le (Real.sqrt_nonneg _)
    have hMu_sq_le : M_u ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ hM_u_nn hMu_le_R 2
    rw [Real.sq_sqrt (div_nonneg hpos_num hc₀_pos.le), le_div_iff₀ hc₀_pos] at hMu_sq_le
    linarith only [hMu_sq_le]
  have hItr_raw : gGap * ∫ t in Ioo (0 : ℝ) T, (a t ^ 2 + b t ^ 2) ≤
      c₁ * ‖p.1‖ ^ 2 + M_u * ‖p.2‖ := by
    have hET_nn : 0 ≤ effEnergy α β (τ T) (u T) := by
      rw [effEnergy_def]; have := effGain_pos hgain; have := hτ.tau_pos hT.le; positivity
    linarith only [heff_all T ⟨hT.le, le_rfl⟩, hET_nn]
  have hIder_raw : (3 / 2 : ℝ) *
      ∫ t in Ioo (0 : ℝ) T, ‖pairH1DerivL L (graphPairH1L hL hτ hgain (uz t))‖ ^ 2 ≤
      (2 * L + T / 2) * M_u ^ 2 +
        (α ^ 2 + 1 / 2) * L * (∫ t in Ioo (0 : ℝ) T, (a t ^ 2 + b t ^ 2)) + L * ‖p.2‖ ^ 2 := by
    have hmor := classical_morawetz_kato_bound hL hτ hgain hT (u := u) (f := f_cont)
      huz_cont huz_eq hf_cont_all.continuousOn hdu
    have hendT : |⟪(u T).fst.fst, coordMulL2L L (u T).fst.snd⟫_ℝ| ≤ (L / 2) * M_u ^ 2 :=
      (morawetz_abs_le hL.le (u T).fst).trans <| mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (hfst_le_Mu T ⟨hT.le, le_rfl⟩) 2) (by positivity)
    have hend0 : |⟪(u 0).fst.fst, coordMulL2L L (u 0).fst.snd⟫_ℝ| ≤ (L / 2) * M_u ^ 2 :=
      (morawetz_abs_le hL.le (u 0).fst).trans <| mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (hfst_le_Mu 0 ⟨le_rfl, hT.le⟩) 2) (by positivity)
    have hkin_T : (1 / 2 : ℝ) * ∫ t in Ioo (0 : ℝ) T, ‖(u t).fst‖ ^ 2 ≤ (T / 2) * M_u ^ 2 := by
      have hi_u : Integrable (fun t ↦ ‖(u t).fst‖ ^ 2) (volume.restrict (Ioo (0 : ℝ) T)) :=
        integrable_Ioo_of_cont ((((phaseFstL L).continuous.comp_continuousOn hu_cont).norm).pow 2)
      have hfin : volume (Ioo (0 : ℝ) T) ≠ ⊤ := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
      have hmono := integral_mono_ae hi_u (integrableOn_const (C := M_u ^ 2) hfin) <| by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        exact pow_le_pow_left₀ (norm_nonneg _) (hfst_le_Mu t (Ioo_subset_Icc_self ht)) 2
      rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioo, sub_zero,
        ENNReal.toReal_ofReal hT.le] at hmono
      linarith only [hmono]
    have hforc_mor := morawetz_forcing_integral_le hL hT hM_u_nn hu_cont hf_cont_all
      hfst_le_Mu hf_norm_eq
    change (3 / 2 : ℝ) * _ ≤ ((_ + _ + _) + (α ^ 2 + 1 / 2) * L *
      (∫ t in Ioo (0 : ℝ) T, (a t ^ 2 + b t ^ 2))) + _ at hmor
    linarith only [hmor, hendT, hend0, hkin_T, hforc_mor]
  obtain ⟨hMu_bd, htr_bd, hder_bd⟩ := source_apriori_scalar_bounds hL hT hτ.tau_zero_pos hgain
    hM_u_nn (norm_nonneg _) (norm_nonneg _) hMu_raw hItr_raw hIder_raw
  refine ⟨uz, huz_cont, fun t ht ↦ (huz_eq t ht).trans (hu_mild t ht),
    fun t ↦ ((kdvSourceMildSol hL hτ hgain hT p.1 p.2).norm_coe_le_norm t).trans hMu_bd,
    htr_bd, hder_bd⟩

/-! ### Section 4: Continuous Linear Extension and Theorem 2.5 (`\label{th:APsou}`) -/

private noncomputable def classicalSourceCurve {L M d α β T : ℝ} {τ : ℝ → ℝ}
    (hL : 0 < L) (hτ : IsAdmissibleDelay M d τ) (hgain : IsFeedbackGain α β d) (hT : 0 < T)
    (x : sourceClassicalSubmodule hL hτ hgain hT) :
    ℝ → LinearEvolution.GraphSpace (kdvDelayOpFamily hL α β τ 0) :=
  (classical_source_estimates hL hτ hgain hT x.2).choose

private lemma classicalSourceCurve_spec {L M d α β T : ℝ} {τ : ℝ → ℝ}
    (hL : 0 < L) (hτ : IsAdmissibleDelay M d τ) (hgain : IsFeedbackGain α β d) (hT : 0 < T)
    (x : sourceClassicalSubmodule hL hτ hgain hT) :
    ContinuousOn (classicalSourceCurve hL hτ hgain hT x) (Icc (0 : ℝ) T) ∧
      ∀ t (ht : t ∈ Icc (0 : ℝ) T),
        LinearEvolution.graphInclL _ (classicalSourceCurve hL hτ hgain hT x t) =
          kdvSourceMildSol hL hτ hgain hT x.1.1 x.1.2 ⟨t, ht⟩ :=
  ⟨(classical_source_estimates hL hτ hgain hT x.2).choose_spec.1,
    (classical_source_estimates hL hτ hgain hT x.2).choose_spec.2.1⟩

private lemma classicalSourceCurve_eq_of_incl {L M d α β T : ℝ} {τ : ℝ → ℝ}
    (hL : 0 < L) (hτ : IsAdmissibleDelay M d τ) (hgain : IsFeedbackGain α β d) (hT : 0 < T)
    (x : sourceClassicalSubmodule hL hτ hgain hT)
    {uz : ℝ → LinearEvolution.GraphSpace (kdvDelayOpFamily hL α β τ 0)}
    (huz : ∀ t (ht : t ∈ Icc (0 : ℝ) T),
      LinearEvolution.graphInclL _ (uz t) = kdvSourceMildSol hL hτ hgain hT x.1.1 x.1.2 ⟨t, ht⟩)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) : classicalSourceCurve hL hτ hgain hT x t = uz t :=
  LinearEvolution.graphInclL_injective _ <|
    ((classicalSourceCurve_spec hL hτ hgain hT x).2 t ht).trans (huz t ht).symm

private lemma memLp_classicalSourceCurve_comp {L M d α β T : ℝ} {τ : ℝ → ℝ}
    (hL : 0 < L) (hτ : IsAdmissibleDelay M d τ) (hgain : IsFeedbackGain α β d) (hT : 0 < T)
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (Lmap : LinearEvolution.GraphSpace (kdvDelayOpFamily hL α β τ 0) →L[ℝ] Y)
    (x : sourceClassicalSubmodule hL hτ hgain hT) :
    MemLp (fun t ↦ Lmap (classicalSourceCurve hL hτ hgain hT x t)) 2
      (volume.restrict (Ioo (0 : ℝ) T)) :=
  (Lmap.continuous.comp_continuousOn
    (classicalSourceCurve_spec hL hτ hgain hT x).1).memLp_restrict_of_subset_isCompact
    isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2

private lemma integral_sq_lp_classicalSourceCurve {L M d α β T : ℝ} {τ : ℝ → ℝ}
    (hL : 0 < L) (hτ : IsAdmissibleDelay M d τ) (hgain : IsFeedbackGain α β d) (hT : 0 < T)
    (Lmap : LinearEvolution.GraphSpace (kdvDelayOpFamily hL α β τ 0) →L[ℝ] ℝ)
    (x : sourceClassicalSubmodule hL hτ hgain hT)
    {uz : ℝ → LinearEvolution.GraphSpace (kdvDelayOpFamily hL α β τ 0)}
    (huz_eq : ∀ t (ht : t ∈ Icc (0 : ℝ) T),
      LinearEvolution.graphInclL _ (uz t) = kdvSourceMildSol hL hτ hgain hT x.1.1 x.1.2 ⟨t, ht⟩) :
    ‖(memLp_classicalSourceCurve_comp hL hτ hgain hT Lmap x).toLp _‖ ^ 2 =
      ∫ t in Ioo (0 : ℝ) T, (Lmap (uz t)) ^ 2 := by
  rw [← Lp.integral_norm_sq_eq_norm_sq]; refine integral_congr_ae ?_
  filter_upwards [(memLp_classicalSourceCurve_comp hL hτ hgain hT Lmap x).coeFn_toLp,
    ae_restrict_mem measurableSet_Ioo] with t ht hmem
  rw [ht, classicalSourceCurve_eq_of_incl hL hτ hgain hT x huz_eq (Ioo_subset_Icc_self hmem),
    Real.norm_eq_abs, sq_abs]

private def domainSourceBourgainVal {L M d α β T : ℝ} {τ : ℝ → ℝ}
    (hL : 0 < L) (hτ : IsAdmissibleDelay M d τ) (hgain : IsFeedbackGain α β d) (hT : 0 < T)
    (x : sourceClassicalSubmodule hL hτ hgain hT) : BourgainSpace L T where
  contPart := kdvSourceContPartL hL hτ hgain hT x.1
  h1Part := (memLp_classicalSourceCurve_comp hL hτ hgain hT (graphPairH1L hL hτ hgain) x).toLp _
  compat := by
    filter_upwards [(memLp_classicalSourceCurve_comp hL hτ hgain hT
      (graphPairH1L hL hτ hgain) x).coeFn_toLp, ae_restrict_mem measurableSet_Ioo] with t ht hmem
    exact ⟨Ioo_subset_Icc_self hmem, by
      rw [ht, pairH1ValueL_graphPairH1L, (classicalSourceCurve_spec hL hτ hgain hT x).2 t _]; rfl⟩

private lemma domainSourceBourgainVal_norm_le {L M d α β T : ℝ} {τ : ℝ → ℝ}
    (hL : 0 < L) (hτ : IsAdmissibleDelay M d τ) (hgain : IsFeedbackGain α β d) (hT : 0 < T)
    (x : sourceClassicalSubmodule hL hτ hgain hT) :
    ‖domainSourceBourgainVal hL hτ hgain hT x‖ ≤
      kdvSourceConst α β d (τ 0) L T * (‖x.1.1‖ + ‖x.1.2‖) := by
  rw [BourgainSpace.norm_eq, BourgainSpace.derivPart_def]
  obtain ⟨uz, _, huz_eq, hmild, _, hmor⟩ := classical_source_estimates hL hτ hgain hT x.2
  set c₀ := min (1 / 2 : ℝ) (effGain α β * τ 0 / 2)
  set c₁ := max (1 / 2 : ℝ) (effGain α β * τ 0 / 2)
  set gGap := effTraceGap α β d
  set A₀ := max (2 * c₁ / c₀) (1 / c₀ ^ 2)
  set A_tr := max (2 * c₁ / gGap) (1 / (gGap * c₀))
  set A_d := (2 / 3 : ℝ) * ((2 * L + T / 2) * A₀ + (α ^ 2 + 1 / 2) * L * A_tr + L)
  have hc₀ : 0 < c₀ :=
    lt_min (by norm_num) (by have := effGain_pos hgain; have := hτ.tau_zero_pos; positivity)
  have hgGap : 0 < gGap := effTraceGap_pos hgain
  have hAd_nn : 0 ≤ A_d := by dsimp [A_d]; positivity
  have hcont_le : ‖(domainSourceBourgainVal hL hτ hgain hT x).contPart‖ ≤
      Real.sqrt A₀ * (‖x.1.1‖ + ‖x.1.2‖) :=
    (ContinuousMap.norm_le _ (by positivity)).mpr fun t ↦ (pairL2_fst_norm_le _).trans (hmild t)
  have hderiv_sq : ‖(pairH1DerivL L).compLpL 2 (volume.restrict (Ioo (0 : ℝ) T))
      (domainSourceBourgainVal hL hτ hgain hT x).h1Part‖ ^ 2 ≤
      (Real.sqrt A_d * (‖x.1.1‖ + ‖x.1.2‖)) ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq, mul_pow, Real.sq_sqrt hAd_nn]
    have hcongr : ∫ t in Ioo (0 : ℝ) T,
        ‖((pairH1DerivL L).compLpL 2 (volume.restrict (Ioo (0 : ℝ) T))
          (domainSourceBourgainVal hL hτ hgain hT x).h1Part) t‖ ^ 2 =
        ∫ t in Ioo (0 : ℝ) T, ‖pairH1DerivL L (graphPairH1L hL hτ hgain (uz t))‖ ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [ContinuousLinearMap.coeFn_compLpL (pairH1DerivL L)
          (domainSourceBourgainVal hL hτ hgain hT x).h1Part,
        (memLp_classicalSourceCurve_comp hL hτ hgain hT (graphPairH1L hL hτ hgain) x).coeFn_toLp,
        ae_restrict_mem measurableSet_Ioo] with t h1 h2 hmem
      rw [h1]
      change ‖pairH1DerivL L (((memLp_classicalSourceCurve_comp _ _ _ _ _ x).toLp _) t)‖ ^ 2 = _
      rw [h2, classicalSourceCurve_eq_of_incl hL hτ hgain hT x huz_eq (Ioo_subset_Icc_self hmem)]
    rw [hcongr]
    exact hmor.trans (mul_le_mul_of_nonneg_left
      (by nlinarith [norm_nonneg x.1.1, norm_nonneg x.1.2]) hAd_nn)
  change ‖(domainSourceBourgainVal hL hτ hgain hT x).contPart‖ + _ ≤ _
  exact (add_le_add hcont_le (le_of_sq_le_sq hderiv_sq (by positivity))).trans <|
    (by ring : _ = (Real.sqrt A₀ + Real.sqrt A_d) * (‖x.1.1‖ + ‖x.1.2‖)).le.trans
      (mul_le_mul_of_nonneg_right (kdvSourceConst_bounds hL hT hτ.tau_zero_pos hgain).1
        (by positivity))

private def domainSourceBourgainL {L M d α β T : ℝ} {τ : ℝ → ℝ}
    (hL : 0 < L) (hτ : IsAdmissibleDelay M d τ) (hgain : IsFeedbackGain α β d) (hT : 0 < T) :
    sourceClassicalSubmodule hL hτ hgain hT →L[ℝ] BourgainSpace L T :=
  LinearMap.mkContinuous
    { toFun := domainSourceBourgainVal hL hτ hgain hT
      map_add' := fun x y ↦ BourgainSpace.ext_contPart (map_add _ x.1 y.1)
      map_smul' := fun c x ↦ BourgainSpace.ext_contPart (map_smul _ c x.1) }
    (2 * kdvSourceConst α β d (τ 0) L T) fun x ↦ by
      have hx1 : ‖x.1.1‖ ≤ ‖x‖ := le_max_left _ _; have hx2 : ‖x.1.2‖ ≤ ‖x‖ := le_max_right _ _
      have hsum : ‖x.1.1‖ + ‖x.1.2‖ ≤ 2 * ‖x‖ := by linarith only [hx1, hx2]
      exact (domainSourceBourgainVal_norm_le hL hτ hgain hT x).trans <|
        (mul_le_mul_of_nonneg_left hsum
          (kdvSourceConst_pos hL hT hτ.tau_zero_pos hgain).le).trans_eq (by ring)

private lemma classicalSourceCurve_lin {L M d α β T : ℝ} {τ : ℝ → ℝ}
    (hL : 0 < L) (hτ : IsAdmissibleDelay M d τ) (hgain : IsFeedbackGain α β d) (hT : 0 < T) :
    (∀ (x y : sourceClassicalSubmodule hL hτ hgain hT) (t : ℝ), t ∈ Icc (0 : ℝ) T →
      classicalSourceCurve hL hτ hgain hT (x + y) t =
        classicalSourceCurve hL hτ hgain hT x t + classicalSourceCurve hL hτ hgain hT y t) ∧
    (∀ (c : ℝ) (x : sourceClassicalSubmodule hL hτ hgain hT) (t : ℝ), t ∈ Icc (0 : ℝ) T →
      classicalSourceCurve hL hτ hgain hT (c • x) t =
        c • classicalSourceCurve hL hτ hgain hT x t) := by
  refine ⟨fun x y t ht ↦ ?_, fun c x t ht ↦ ?_⟩ <;> apply LinearEvolution.graphInclL_injective
  · rw [(classicalSourceCurve_spec hL hτ hgain hT (x + y)).2 t ht, map_add,
      (classicalSourceCurve_spec hL hτ hgain hT x).2 t ht,
      (classicalSourceCurve_spec hL hτ hgain hT y).2 t ht]
    change kdvSourceMildSol hL hτ hgain hT (x.1.1 + y.1.1) (x.1.2 + y.1.2) ⟨t, ht⟩ = _
    rw [(kdvSourceMildSol_lin hL hτ hgain hT).1]; rfl
  · rw [(classicalSourceCurve_spec hL hτ hgain hT (c • x)).2 t ht, map_smul,
      (classicalSourceCurve_spec hL hτ hgain hT x).2 t ht]
    change kdvSourceMildSol hL hτ hgain hT (c • x.1.1) (c • x.1.2) ⟨t, ht⟩ = _
    rw [(kdvSourceMildSol_lin hL hτ hgain hT).2]; rfl

private def domainSourceTracesVal {L M d α β T : ℝ} {τ : ℝ → ℝ}
    (hL : 0 < L) (hτ : IsAdmissibleDelay M d τ) (hgain : IsFeedbackGain α β d) (hT : 0 < T)
    (x : sourceClassicalSubmodule hL hτ hgain hT) :
    WithLp 2 (Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) T)) ×
      Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) T))) :=
  WithLp.toLp 2
    ((memLp_classicalSourceCurve_comp hL hτ hgain hT (graphEtaDerivTraceL hL hτ hgain) x).toLp _,
      (memLp_classicalSourceCurve_comp hL hτ hgain hT (graphDelayTrace1L hL hτ hgain) x).toLp _)

private lemma domainSourceTracesVal_norm_sq_le {L M d α β T : ℝ} {τ : ℝ → ℝ}
    (hL : 0 < L) (hτ : IsAdmissibleDelay M d τ) (hgain : IsFeedbackGain α β d) (hT : 0 < T)
    (x : sourceClassicalSubmodule hL hτ hgain hT) :
    ‖domainSourceTracesVal hL hτ hgain hT x‖ ^ 2 ≤
      (kdvSourceConst α β d (τ 0) L T) ^ 2 * (‖x.1.1‖ ^ 2 + ‖x.1.2‖ ^ 2) := by
  obtain ⟨uz, huz_cont, huz_eq, _, htr, _⟩ := classical_source_estimates hL hτ hgain hT x.2
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖(memLp_classicalSourceCurve_comp hL hτ hgain hT
      (graphEtaDerivTraceL hL hτ hgain) x).toLp _‖ ^ 2 +
    ‖(memLp_classicalSourceCurve_comp hL hτ hgain hT
      (graphDelayTrace1L hL hτ hgain) x).toLp _‖ ^ 2 ≤ _
  have ha_i : Integrable (fun t ↦ (graphEtaDerivTraceL hL hτ hgain (uz t)) ^ 2)
      (volume.restrict (Ioo (0 : ℝ) T)) := integrable_Ioo_of_cont <|
    ((graphEtaDerivTraceL hL hτ hgain).continuous.comp_continuousOn huz_cont).pow 2
  have hb_i : Integrable (fun t ↦ (graphDelayTrace1L hL hτ hgain (uz t)) ^ 2)
      (volume.restrict (Ioo (0 : ℝ) T)) := integrable_Ioo_of_cont <|
    ((graphDelayTrace1L hL hτ hgain).continuous.comp_continuousOn huz_cont).pow 2
  rw [integral_sq_lp_classicalSourceCurve hL hτ hgain hT _ x huz_eq,
    integral_sq_lp_classicalSourceCurve hL hτ hgain hT _ x huz_eq, ← integral_add ha_i hb_i]
  exact htr

private def trCompL {L M d α β T : ℝ} {τ : ℝ → ℝ}
    (hL : 0 < L) (hτ : IsAdmissibleDelay M d τ) (hgain : IsFeedbackGain α β d) (hT : 0 < T)
    (Lmap : LinearEvolution.GraphSpace (kdvDelayOpFamily hL α β τ 0) →L[ℝ] ℝ) :
    sourceClassicalSubmodule hL hτ hgain hT →ₗ[ℝ] Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) T)) where
  toFun x := (memLp_classicalSourceCurve_comp hL hτ hgain hT Lmap x).toLp _
  map_add' x y := by
    apply Lp.ext
    filter_upwards [(memLp_classicalSourceCurve_comp hL hτ hgain hT Lmap (x + y)).coeFn_toLp,
      Lp.coeFn_add ((memLp_classicalSourceCurve_comp hL hτ hgain hT Lmap x).toLp _)
        ((memLp_classicalSourceCurve_comp hL hτ hgain hT Lmap y).toLp _),
      (memLp_classicalSourceCurve_comp hL hτ hgain hT Lmap x).coeFn_toLp,
      (memLp_classicalSourceCurve_comp hL hτ hgain hT Lmap y).coeFn_toLp,
      ae_restrict_mem measurableSet_Ioo] with t hxy hadd' hx hy hm
    rw [hxy, hadd', Pi.add_apply, hx, hy,
      (classicalSourceCurve_lin hL hτ hgain hT).1 x y t (Ioo_subset_Icc_self hm), map_add]
  map_smul' c x := by
    apply Lp.ext
    filter_upwards [(memLp_classicalSourceCurve_comp hL hτ hgain hT Lmap (c • x)).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_classicalSourceCurve_comp hL hτ hgain hT Lmap x).toLp _),
      (memLp_classicalSourceCurve_comp hL hτ hgain hT Lmap x).coeFn_toLp,
      ae_restrict_mem measurableSet_Ioo] with t hcx hsm' hx hm
    rw [RingHom.id_apply, hcx, hsm', Pi.smul_apply, smul_eq_mul, hx,
      (classicalSourceCurve_lin hL hτ hgain hT).2 c x t (Ioo_subset_Icc_self hm), map_smul,
      smul_eq_mul]

private def domainSourceTracesL {L M d α β T : ℝ} {τ : ℝ → ℝ}
    (hL : 0 < L) (hτ : IsAdmissibleDelay M d τ) (hgain : IsFeedbackGain α β d) (hT : 0 < T) :
    sourceClassicalSubmodule hL hτ hgain hT →L[ℝ]
      WithLp 2 (Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) T)) ×
        Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) T))) :=
  let tr1 := trCompL hL hτ hgain hT (graphEtaDerivTraceL hL hτ hgain)
  let tr2 := trCompL hL hτ hgain hT (graphDelayTrace1L hL hτ hgain)
  LinearMap.mkContinuous
    { toFun := domainSourceTracesVal hL hτ hgain hT
      map_add' := fun x y ↦ WithLp.ofLp_injective 2 <| Prod.ext (tr1.map_add x y) (tr2.map_add x y)
      map_smul' := fun c x ↦
        WithLp.ofLp_injective 2 <| Prod.ext (tr1.map_smul c x) (tr2.map_smul c x) }
    (Real.sqrt 2 * kdvSourceConst α β d (τ 0) L T) fun x ↦ by
      have hC_nn := (kdvSourceConst_pos hL hT hτ.tau_zero_pos hgain).le
      refine le_of_sq_le_sq ?_ (mul_nonneg (mul_nonneg (Real.sqrt_nonneg 2) hC_nn) (norm_nonneg x))
      have hx1 : ‖x.1.1‖ ^ 2 ≤ ‖x‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) 2
      have hx2 : ‖x.1.2‖ ^ 2 ≤ ‖x‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) 2
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
      have hmul : (kdvSourceConst α β d (τ 0) L T) ^ 2 * (‖x.1.1‖ ^ 2 + ‖x.1.2‖ ^ 2) ≤
          (kdvSourceConst α β d (τ 0) L T) ^ 2 * (2 * ‖x‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
      exact (domainSourceTracesVal_norm_sq_le hL hτ hgain hT x).trans (hmul.trans_eq (by ring))

/-- Continuous linear inhomogeneous Bourgain-space solution operator
`(u₀, f) ↦ (η, ω) ∈ BourgainSpace L T` (`0 < T`) for Theorem 2.5 (`\label{th:APsou}`). -/
def kdvSourceBourgainL {L M d α β T : ℝ} {τ : ℝ → ℝ}
    (hL : 0 < L) (hτ : IsAdmissibleDelay M d τ) (hgain : IsFeedbackGain α β d) (hT : 0 < T) :
    (PhaseSpace L × Lp (PairL2 L) 1 (volume.restrict (Ioo (0 : ℝ) T))) →L[ℝ] BourgainSpace L T :=
  have : Fact (0 < T) := ⟨hT⟩
  (domainSourceBourgainL hL hτ hgain hT).extend (sourceClassicalSubmodule hL hτ hgain hT).subtypeL

/-- Spatial Bourgain-space trajectory `(η, ω) ∈ BourgainSpace L T` solving the inhomogeneous linear
KdV--KdV delay system `\label{eq:KK+Sou}` for initial data `u₀ : PhaseSpace L` and source
`f : L¹(0, T; X₀)`. -/
def kdvSourceBourgainSol {L M d α β T : ℝ} {τ : ℝ → ℝ}
    (hL : 0 < L) (hτ : IsAdmissibleDelay M d τ) (hgain : IsFeedbackGain α β d) (hT : 0 < T)
    (u₀ : PhaseSpace L) (f : Lp (PairL2 L) 1 (volume.restrict (Ioo (0 : ℝ) T))) :
    BourgainSpace L T :=
  kdvSourceBourgainL hL hτ hgain hT (u₀, f)

theorem kdvSourceBourgainSol_def {L M d α β T : ℝ} {τ : ℝ → ℝ}
    (hL : 0 < L) (hτ : IsAdmissibleDelay M d τ) (hgain : IsFeedbackGain α β d) (hT : 0 < T)
    (u₀ : PhaseSpace L) (f : Lp (PairL2 L) 1 (volume.restrict (Ioo (0 : ℝ) T))) :
    kdvSourceBourgainSol hL hτ hgain hT u₀ f = kdvSourceBourgainL hL hτ hgain hT (u₀, f) := by rfl

/-- Linearity of `kdvSourceBourgainSol` under differences `(u₁ - u₂, f₁ - f₂)`. -/
theorem kdvSourceBourgainSol_sub {L M d α β T : ℝ} {τ : ℝ → ℝ}
    (hL : 0 < L) (hτ : IsAdmissibleDelay M d τ) (hgain : IsFeedbackGain α β d) (hT : 0 < T)
    (u₁ u₂ : PhaseSpace L) (f₁ f₂ : Lp (PairL2 L) 1 (volume.restrict (Ioo (0 : ℝ) T))) :
    kdvSourceBourgainSol hL hτ hgain hT u₁ f₁ - kdvSourceBourgainSol hL hτ hgain hT u₂ f₂ =
      kdvSourceBourgainSol hL hτ hgain hT (u₁ - u₂) (f₁ - f₂) := by
  simp only [kdvSourceBourgainSol_def, ← map_sub]; rfl

/-- Continuous linear inhomogeneous boundary-trace operator
`(u₀, f) ↦ (η_x(·, L), z(·, 1)) ∈ [L²(0, T)]²`. -/
def kdvSourceTracesL {L M d α β T : ℝ} {τ : ℝ → ℝ}
    (hL : 0 < L) (hτ : IsAdmissibleDelay M d τ) (hgain : IsFeedbackGain α β d) (hT : 0 < T) :
    (PhaseSpace L × Lp (PairL2 L) 1 (volume.restrict (Ioo (0 : ℝ) T))) →L[ℝ]
      WithLp 2 (Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) T)) ×
        Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) T))) :=
  (domainSourceTracesL hL hτ hgain hT).extend (sourceClassicalSubmodule hL hτ hgain hT).subtypeL

/-- Boundary trace pair `(η_x(·, L), z(·, 1)) ∈ [L²(0, T)]²` for the inhomogeneous linear KdV--KdV
delay system `\label{eq:KK+Sou}`. -/
def kdvSourceTraces {L M d α β T : ℝ} {τ : ℝ → ℝ}
    (hL : 0 < L) (hτ : IsAdmissibleDelay M d τ) (hgain : IsFeedbackGain α β d) (hT : 0 < T)
    (u₀ : PhaseSpace L) (f : Lp (PairL2 L) 1 (volume.restrict (Ioo (0 : ℝ) T))) :
    WithLp 2 (Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) T)) ×
      Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) T))) :=
  kdvSourceTracesL hL hτ hgain hT (u₀, f)

theorem kdvSourceTraces_def {L M d α β T : ℝ} {τ : ℝ → ℝ}
    (hL : 0 < L) (hτ : IsAdmissibleDelay M d τ) (hgain : IsFeedbackGain α β d) (hT : 0 < T)
    (u₀ : PhaseSpace L) (f : Lp (PairL2 L) 1 (volume.restrict (Ioo (0 : ℝ) T))) :
    kdvSourceTraces hL hτ hgain hT u₀ f = kdvSourceTracesL hL hτ hgain hT (u₀, f) := by rfl

/-- For all `u₀ : PhaseSpace L`, `f : L¹(0, T; X₀)`, and `t ∈ [0, T]`, `contPart` of
`kdvSourceBourgainSol hL hτ hgain hT u₀ f` agrees with `(kdvSourceMildSol ... u₀ f t).fst`. -/
@[simp]
theorem kdvSourceBourgainSol_contPart_apply {L M d α β T : ℝ} {τ : ℝ → ℝ}
    (hL : 0 < L) (hτ : IsAdmissibleDelay M d τ) (hgain : IsFeedbackGain α β d) (hT : 0 < T)
    (u₀ : PhaseSpace L) (f : Lp (PairL2 L) 1 (volume.restrict (Ioo (0 : ℝ) T)))
    (t : Icc (0 : ℝ) T) :
    (kdvSourceBourgainSol hL hτ hgain hT u₀ f).contPart t =
      (kdvSourceMildSol hL hτ hgain hT u₀ f t).fst := by
  have : Fact (0 < T) := ⟨hT⟩
  have hcont : Continuous
      fun p : PhaseSpace L × Lp (PairL2 L) 1 (volume.restrict (Ioo (0 : ℝ) T)) ↦
        (kdvSourceBourgainL hL hτ hgain hT p).contPart := by
    simp_rw [← bourgainContPartL_apply]
    exact ((bourgainContPartL L T).comp (kdvSourceBourgainL hL hτ hgain hT)).continuous
  have hEq : (kdvSourceBourgainL hL hτ hgain hT (u₀, f)).contPart =
      kdvSourceContPartL hL hτ hgain hT (u₀, f) := by
    refine (denseRange_sourceClassicalSubmodule hL hτ hgain hT).induction_on (u₀, f)
      (isClosed_eq hcont (kdvSourceContPartL hL hτ hgain hT).continuous) fun x ↦ ?_
    unfold kdvSourceBourgainL
    rw [ContinuousLinearMap.extend_eq _ (denseRange_sourceClassicalSubmodule hL hτ hgain hT)
      (isUniformInducing_sourceClassicalSubmodule hL hτ hgain hT)]; rfl
  exact congrArg (fun g : C(Icc (0 : ℝ) T, PairL2 L) ↦ g t) hEq

/-- For every `u₀ : PhaseSpace L` and `f : L¹(0, T; X₀)`, `h1Part t` of
`kdvSourceBourgainSol hL hτ hgain hT u₀ f` belongs almost everywhere on `(0, T)` to
`[H₀¹(0, L)]²`. -/
theorem kdvSourceBourgainSol_h1Part_mem_h01 {L M d α β T : ℝ} {τ : ℝ → ℝ}
    (hL : 0 < L) (hτ : IsAdmissibleDelay M d τ) (hgain : IsFeedbackGain α β d) (hT : 0 < T)
    (u₀ : PhaseSpace L) (f : Lp (PairL2 L) 1 (volume.restrict (Ioo (0 : ℝ) T))) :
    ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      ((kdvSourceBourgainSol hL hτ hgain hT u₀ f).h1Part t).fst ∈ SpatialH01Submodule L ∧
        ((kdvSourceBourgainSol hL hτ hgain hT u₀ f).h1Part t).snd ∈ SpatialH01Submodule L := by
  have : Fact (0 < T) := ⟨hT⟩
  let μT := volume.restrict (Ioo (0 : ℝ) T)
  let trPairL : PairH1 L →L[ℝ] (ℝ × ℝ) × (ℝ × ℝ) :=
    ((TauCeti.W1p.intervalTraceL hL).prodMap (TauCeti.W1p.intervalTraceL hL)).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ (SpatialH1 L) (SpatialH1 L)).toContinuousLinearMap
  have hcont_tr : Continuous
      fun p : PhaseSpace L × Lp (PairL2 L) 1 μT ↦
        trPairL.compLpL 2 μT (kdvSourceBourgainL hL hτ hgain hT p).h1Part := by
    simp_rw [← bourgainH1PartL_apply hT.le]
    exact (((trPairL.compLpL 2 μT).comp
      ((bourgainH1PartL hT.le).comp (kdvSourceBourgainL hL hτ hgain hT)))).continuous
  have hvanish : trPairL.compLpL 2 μT (kdvSourceBourgainL hL hτ hgain hT (u₀, f)).h1Part = 0 := by
    refine (denseRange_sourceClassicalSubmodule hL hτ hgain hT).induction_on (u₀, f)
      (isClosed_eq hcont_tr continuous_const) fun x ↦ ?_
    simp only [Submodule.subtypeL_apply]
    have hx_eq :
        kdvSourceBourgainL hL hτ hgain hT x.1 = domainSourceBourgainL hL hτ hgain hT x := by
      unfold kdvSourceBourgainL
      exact ContinuousLinearMap.extend_eq _ (denseRange_sourceClassicalSubmodule hL hτ hgain hT)
        (isUniformInducing_sourceClassicalSubmodule hL hτ hgain hT) x
    have hae : ((kdvSourceBourgainL hL hτ hgain hT x.1).h1Part : ℝ → PairH1 L) =ᵐ[μT]
        fun t ↦ graphPairH1L hL hτ hgain (classicalSourceCurve hL hτ hgain hT x t) := by
      rw [hx_eq]; dsimp [domainSourceBourgainL, domainSourceBourgainVal]
      exact (memLp_classicalSourceCurve_comp hL hτ hgain hT (graphPairH1L hL hτ hgain) x).coeFn_toLp
    apply Lp.ext
    filter_upwards [ContinuousLinearMap.coeFn_compLpL trPairL
      (kdvSourceBourgainL hL hτ hgain hT x.1).h1Part, hae,
      Lp.coeFn_zero ((ℝ × ℝ) × (ℝ × ℝ)) 2 μT] with t hcomp hpt hz
    rw [hcomp, hpt, hz, Pi.zero_apply]
    obtain ⟨h0η, h0ω, _, _, _⟩ :=
      graphLift_boundary_conditions hL hτ hgain (classicalSourceCurve hL hτ hgain hT x t)
    change (TauCeti.W1p.intervalTraceL hL (graphPairH1L hL hτ hgain _).fst,
      TauCeti.W1p.intervalTraceL hL (graphPairH1L hL hτ hgain _).snd) = (0, 0)
    rw [graphPairH1L_fst, graphPairH1L_snd]
    exact Prod.ext
      ((TauCeti.W1p.mem_w1p0Submodule_iff_intervalTraceL_eq_zero (by norm_num) hL _).mp h0η)
      ((TauCeti.W1p.mem_w1p0Submodule_iff_intervalTraceL_eq_zero (by norm_num) hL _).mp h0ω)
  have hae0 : (trPairL.compLpL 2 μT (kdvSourceBourgainL hL hτ hgain hT (u₀, f)).h1Part :
      ℝ → (ℝ × ℝ) × (ℝ × ℝ)) =ᵐ[μT] 0 := hvanish ▸ Lp.coeFn_zero _ 2 μT
  filter_upwards [ContinuousLinearMap.coeFn_compLpL trPairL
    (kdvSourceBourgainL hL hτ hgain hT (u₀, f)).h1Part, hae0] with t hcomp hz
  rw [hcomp, Pi.zero_apply] at hz; rw [kdvSourceBourgainSol_def]
  exact ⟨(TauCeti.W1p.mem_w1p0Submodule_iff_intervalTraceL_eq_zero (by norm_num) hL _).mpr
      (congrArg Prod.fst hz),
    (TauCeti.W1p.mem_w1p0Submodule_iff_intervalTraceL_eq_zero (by norm_num) hL _).mpr
      (congrArg Prod.snd hz)⟩

/-- **Theorem 2.5 (`\label{eq:APsou1}` part 1)**: `C([0, T], H)` energy estimate
`‖kdvSourceMildSol ... u₀ f‖ ≤ kdvSourceConst α β d (τ 0) L T * (‖u₀‖ + ‖f‖)`. -/
theorem norm_kdvSourceMildSol_le {L M d α β T : ℝ} {τ : ℝ → ℝ}
    (hL : 0 < L) (hτ : IsAdmissibleDelay M d τ) (hgain : IsFeedbackGain α β d) (hT : 0 < T)
    (u₀ : PhaseSpace L) (f : Lp (PairL2 L) 1 (volume.restrict (Ioo (0 : ℝ) T))) :
    ‖kdvSourceMildSol hL hτ hgain hT u₀ f‖ ≤ kdvSourceConst α β d (τ 0) L T * (‖u₀‖ + ‖f‖) := by
  let P := PhaseSpace L × Lp (PairL2 L) 1 (volume.restrict (Ioo (0 : ℝ) T))
  change (fun p : P ↦ ‖kdvSourceMildContL hL hτ hgain hT p‖ ≤
    kdvSourceConst α β d (τ 0) L T * (‖p.1‖ + ‖p.2‖)) (u₀, f)
  refine (denseRange_sourceClassicalSubmodule hL hτ hgain hT).induction_on (u₀, f)
    (isClosed_le (kdvSourceMildContL hL hτ hgain hT).continuous.norm
      (continuous_const.mul (continuous_fst.norm.add continuous_snd.norm))) fun x ↦ ?_
  obtain ⟨_, _, _, hmild, _, _⟩ := classical_source_estimates hL hτ hgain hT x.2
  refine (ContinuousMap.norm_le _ (mul_nonneg (kdvSourceConst_pos hL hT hτ.tau_zero_pos hgain).le
    (add_nonneg (norm_nonneg _) (norm_nonneg _)))).mpr fun t ↦ (hmild t).trans ?_
  have hle : Real.sqrt (max (2 * max (1 / 2 : ℝ) (effGain α β * τ 0 / 2) /
      min (1 / 2 : ℝ) (effGain α β * τ 0 / 2))
      (1 / (min (1 / 2 : ℝ) (effGain α β * τ 0 / 2)) ^ 2)) ≤ kdvSourceConst α β d (τ 0) L T :=
    (le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans
      (kdvSourceConst_bounds hL hT hτ.tau_zero_pos hgain).1
  exact mul_le_mul_of_nonneg_right hle (add_nonneg (norm_nonneg _) (norm_nonneg _))

/-- Pointwise form of `\label{eq:APsou1}` part 1 for all `t ∈ [0, T]`. -/
theorem kdvSourceMildSol_norm_le {L M d α β T : ℝ} {τ : ℝ → ℝ}
    (hL : 0 < L) (hτ : IsAdmissibleDelay M d τ) (hgain : IsFeedbackGain α β d) (hT : 0 < T)
    (u₀ : PhaseSpace L) (f : Lp (PairL2 L) 1 (volume.restrict (Ioo (0 : ℝ) T)))
    (t : Icc (0 : ℝ) T) :
    ‖kdvSourceMildSol hL hτ hgain hT u₀ f t‖ ≤
      kdvSourceConst α β d (τ 0) L T * (‖u₀‖ + ‖f‖) :=
  ((kdvSourceMildSol hL hτ hgain hT u₀ f).norm_coe_le_norm t).trans
    (norm_kdvSourceMildSol_le hL hτ hgain hT u₀ f)

/-- **Theorem 2.5 (`\label{eq:APsou1}` part 2)**: boundary trace `[L²(0, T)]²` estimate
`‖kdvSourceTraces ... u₀ f‖ ^ 2 ≤ (kdvSourceConst α β d (τ 0) L T) ^ 2 * (‖u₀‖ ^ 2 + ‖f‖ ^ 2)`. -/
theorem kdvSourceTraces_norm_sq_le {L M d α β T : ℝ} {τ : ℝ → ℝ}
    (hL : 0 < L) (hτ : IsAdmissibleDelay M d τ) (hgain : IsFeedbackGain α β d) (hT : 0 < T)
    (u₀ : PhaseSpace L) (f : Lp (PairL2 L) 1 (volume.restrict (Ioo (0 : ℝ) T))) :
    ‖kdvSourceTraces hL hτ hgain hT u₀ f‖ ^ 2 ≤
      (kdvSourceConst α β d (τ 0) L T) ^ 2 * (‖u₀‖ ^ 2 + ‖f‖ ^ 2) := by
  let P := PhaseSpace L × Lp (PairL2 L) 1 (volume.restrict (Ioo (0 : ℝ) T))
  rw [kdvSourceTraces_def]
  change (fun p : P ↦ ‖kdvSourceTracesL hL hτ hgain hT p‖ ^ 2 ≤
    (kdvSourceConst α β d (τ 0) L T) ^ 2 * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)) (u₀, f)
  refine (denseRange_sourceClassicalSubmodule hL hτ hgain hT).induction_on (u₀, f)
    (isClosed_le ((continuous_pow 2).comp (kdvSourceTracesL hL hτ hgain hT).continuous.norm)
      (continuous_const.mul (((continuous_pow 2).comp continuous_fst.norm).add
        ((continuous_pow 2).comp continuous_snd.norm)))) fun x ↦ ?_
  have hx_eq : kdvSourceTracesL hL hτ hgain hT x.1 = domainSourceTracesL hL hτ hgain hT x := by
    unfold kdvSourceTracesL
    exact ContinuousLinearMap.extend_eq _ (denseRange_sourceClassicalSubmodule hL hτ hgain hT)
      (isUniformInducing_sourceClassicalSubmodule hL hτ hgain hT) x
  rw [Submodule.subtypeL_apply]; dsimp only; rw [hx_eq]
  exact domainSourceTracesVal_norm_sq_le hL hτ hgain hT x

/-- **Theorem 2.5 (Bourgain-space bound)**:
`‖kdvSourceBourgainSol ... u₀ f‖ ≤ kdvSourceConst α β d (τ 0) L T * (‖u₀‖ + ‖f‖)`. -/
theorem kdvSourceBourgainSol_norm_le {L M d α β T : ℝ} {τ : ℝ → ℝ}
    (hL : 0 < L) (hτ : IsAdmissibleDelay M d τ) (hgain : IsFeedbackGain α β d) (hT : 0 < T)
    (u₀ : PhaseSpace L) (f : Lp (PairL2 L) 1 (volume.restrict (Ioo (0 : ℝ) T))) :
    ‖kdvSourceBourgainSol hL hτ hgain hT u₀ f‖ ≤
      kdvSourceConst α β d (τ 0) L T * (‖u₀‖ + ‖f‖) := by
  have : Fact (0 < T) := ⟨hT⟩
  let P := PhaseSpace L × Lp (PairL2 L) 1 (volume.restrict (Ioo (0 : ℝ) T))
  rw [kdvSourceBourgainSol_def]
  change (fun p : P ↦ ‖kdvSourceBourgainL hL hτ hgain hT p‖ ≤
    kdvSourceConst α β d (τ 0) L T * (‖p.1‖ + ‖p.2‖)) (u₀, f)
  refine (denseRange_sourceClassicalSubmodule hL hτ hgain hT).induction_on (u₀, f)
    (isClosed_le (kdvSourceBourgainL hL hτ hgain hT).continuous.norm
      (continuous_const.mul (continuous_fst.norm.add continuous_snd.norm))) fun x ↦ ?_
  have hx_eq : kdvSourceBourgainL hL hτ hgain hT x.1 = domainSourceBourgainL hL hτ hgain hT x := by
    unfold kdvSourceBourgainL
    exact ContinuousLinearMap.extend_eq _ (denseRange_sourceClassicalSubmodule hL hτ hgain hT)
      (isUniformInducing_sourceClassicalSubmodule hL hτ hgain hT) x
  rw [Submodule.subtypeL_apply]; dsimp only; rw [hx_eq]
  exact domainSourceBourgainVal_norm_le hL hτ hgain hT x

/-- **Theorem 2.5 (`\label{eq:APsou1}` part 3)**: `L²(0, T; [H¹(0, L)]²)` bound
`‖(kdvSourceBourgainSol ... u₀ f).h1Part‖ ≤ (√T + 1) * C * (‖u₀‖ + ‖f‖)`. -/
theorem kdvSourceBourgainSol_h1Part_norm_le {L M d α β T : ℝ} {τ : ℝ → ℝ}
    (hL : 0 < L) (hτ : IsAdmissibleDelay M d τ) (hgain : IsFeedbackGain α β d) (hT : 0 < T)
    (u₀ : PhaseSpace L) (f : Lp (PairL2 L) 1 (volume.restrict (Ioo (0 : ℝ) T))) :
    ‖(kdvSourceBourgainSol hL hτ hgain hT u₀ f).h1Part‖ ≤
      (Real.sqrt T + 1) * kdvSourceConst α β d (τ 0) L T * (‖u₀‖ + ‖f‖) := by
  calc ‖(kdvSourceBourgainSol hL hτ hgain hT u₀ f).h1Part‖
      ≤ (Real.sqrt T + 1) * ‖kdvSourceBourgainSol hL hτ hgain hT u₀ f‖ :=
        BourgainSpace.norm_h1Part_le hT.le _
    _ ≤ (Real.sqrt T + 1) * (kdvSourceConst α β d (τ 0) L T * (‖u₀‖ + ‖f‖)) :=
        mul_le_mul_of_nonneg_left (kdvSourceBourgainSol_norm_le hL hτ hgain hT u₀ f) (by positivity)
    _ = (Real.sqrt T + 1) * kdvSourceConst α β d (τ 0) L T * (‖u₀‖ + ‖f‖) := by ring

/-- **Theorem 2.5 (`\label{th:APsou}`, `\label{eq:KK+Sou}`, `\label{eq:APsou1}`)**:
under `0 < L`, `0 < T`, `IsAdmissibleDelay M d τ`, and `IsFeedbackGain α β d` (including `β = 0`),
for every initial state `u₀ : PhaseSpace L` and source term `f : L¹(0, T; X₀)`:
1. The Duhamel mild trajectory `u := kdvSourceMildSol hL hτ hgain hT u₀ f ∈ C([0, T], PhaseSpace L)`
   satisfies `u 0 = u₀`, agrees with `contPart` of `kdvSourceBourgainSol hL hτ hgain hT u₀ f` on
   `[0, T]`, has `h1Part t ∈ [H₀¹(0, L)]²` a.e. on `(0, T)`, and uniquely captures any classical
   solution `v` with continuous forcing `g` matching `f` a.e. on `(0, T)`.
2. All three estimates of `\label{eq:APsou1}` hold with explicit positive constant
   `C := kdvSourceConst α β d (τ 0) L T`. -/
theorem kdv_inhomogeneous_wellPosed {L M d α β T : ℝ} {τ : ℝ → ℝ}
    (hL : 0 < L) (hτ : IsAdmissibleDelay M d τ) (hgain : IsFeedbackGain α β d) (hT : 0 < T)
    (u₀ : PhaseSpace L) (f : Lp (PairL2 L) 1 (volume.restrict (Ioo (0 : ℝ) T))) :
    let u := kdvSourceMildSol hL hτ hgain hT u₀ f
    let w := kdvSourceBourgainSol hL hτ hgain hT u₀ f
    let tr := kdvSourceTraces hL hτ hgain hT u₀ f
    let C := kdvSourceConst α β d (τ 0) L T
    0 < C ∧ u ⟨0, left_mem_Icc.mpr hT.le⟩ = u₀ ∧
    (∀ t : Icc (0 : ℝ) T, w.contPart t = (u t).fst) ∧
    (∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      (w.h1Part t).fst ∈ SpatialH01Submodule L ∧ (w.h1Part t).snd ∈ SpatialH01Submodule L) ∧
    (∀ (v : ℝ → PhaseSpace L) (g : ℝ → PairL2 L),
      ContinuousOn g (Icc (0 : ℝ) T) → (g =ᵐ[volume.restrict (Ioo (0 : ℝ) T)] f) →
      LinearEvolution.IsNonautClassicalSolutionOn T (kdvDelayOpFamily hL α β τ)
        (isClosed_kdvDelayOpFamily hL hτ hgain 0)
        (fun t _ ↦ isClosed_kdvDelayOpFamily hL hτ hgain t)
        (fun t _ ↦ kdvDelayOpFamily_domain_eq hL α β τ t) u₀
        (fun t ↦ WithLp.toLp 2 (g t, (0 : DelayL2))) v →
      ∀ t : Icc (0 : ℝ) T, v t.1 = u t) ∧
    ‖u‖ ≤ C * (‖u₀‖ + ‖f‖) ∧ ‖tr‖ ^ 2 ≤ C ^ 2 * (‖u₀‖ ^ 2 + ‖f‖ ^ 2) ∧
    ‖w‖ ≤ C * (‖u₀‖ + ‖f‖) ∧ ‖w.h1Part‖ ≤ (Real.sqrt T + 1) * C * (‖u₀‖ + ‖f‖) := by
  refine ⟨kdvSourceConst_pos hL hT hτ.tau_zero_pos hgain,
    kdvSourceMildSol_zero hL hτ hgain hT u₀ f,
    kdvSourceBourgainSol_contPart_apply hL hτ hgain hT u₀ f,
    kdvSourceBourgainSol_h1Part_mem_h01 hL hτ hgain hT u₀ f, ?_,
    norm_kdvSourceMildSol_le hL hτ hgain hT u₀ f, kdvSourceTraces_norm_sq_le hL hτ hgain hT u₀ f,
    kdvSourceBourgainSol_norm_le hL hτ hgain hT u₀ f,
    kdvSourceBourgainSol_h1Part_norm_le hL hτ hgain hT u₀ f⟩
  intro v g hg_cont hg_ae hv t
  have hW :=
    (exists_isKatoEvolutionFamily_kdvEvolutionFamily hL hτ hgain hT).choose_spec.choose_spec
  have hforc_cont : ContinuousOn (fun s ↦ WithLp.toLp 2 (g s, (0 : DelayL2)) : ℝ → PhaseSpace L)
      (Icc (0 : ℝ) T) := (embedSpatialL L).continuous.comp_continuousOn hg_cont
  rw [hv.eqOn_duhamelEvolution hW hforc_cont t.2, kdvSourceMildSol_apply,
    LinearEvolution.duhamelEvolution_def, LinearEvolution.duhamelEvolution_def]
  congr 1; refine integral_congr_ae ?_
  have hae_T : (fun s ↦ (WithLp.toLp 2 (g s, (0 : DelayL2)) : PhaseSpace L)) =ᵐ[
      volume.restrict (Ioc (0 : ℝ) T)] fun s ↦ WithLp.toLp 2 (f s, (0 : DelayL2)) := by
    rw [← restrict_Ioo_eq_restrict_Ioc]; filter_upwards [hg_ae] with s hs; rw [hs]
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right t.2.2) hae_T]
    with s hs; rw [hs]

end Papers.arxiv_2305_15532

end
