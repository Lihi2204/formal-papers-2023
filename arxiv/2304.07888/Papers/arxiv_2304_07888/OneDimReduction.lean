module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenxiong Chen, Lingwei Ma, "Gibbons'
   conjecture for entire solutions of master equations", arXiv:2304.07888 (v1),
   https://arxiv.org/abs/2304.07888, DOI: https://doi.org/10.1142/s0219199724500305. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.FractionalHeatOperator
public import Papers.arxiv_2304_07888.ExteriorDensity

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.PDE.HeatKernel.Basic

/-!
# One-Dimensional Stationary Reduction for the Fractional Heat Master Operator

This module formalizes the dimension-reduction theorem for `FractionalHeat.masterOperator` on
cylindrical profiles `(x, t) ↦ g (lastCoord x)` in `ℝ^n × ℝ` (`[NeZero n]`) when `g` belongs
only to the weighted space `TauCeti.RealFracSobolev.MemWeightedLs (E := ℝ) s g` (allowing
polynomial/power-law growth at infinity), together with even-integrand reduction helpers used in
Section 1 and Section 4 of `arXiv:2304.07888v1`, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2304_07888.memSlowlyIncreasing_lastCoord_of_memWeightedLs`:
  lifts `g ∈ MemWeightedLs (E := ℝ) s g` (`s > 0`) to `FractionalHeat.MemSlowlyIncreasing s`
  for `(x, t) ↦ g (lastCoord x)` in any nonzero dimension `n`.
* `Papers.arxiv_2304_07888.masterOperator_lastCoord_eq_oneD`:
  reduces `FractionalHeat.masterOperator s (fun p ↦ g (lastCoord p.1)) (x, t)` to the
  one-dimensional operator `FractionalHeat.masterOperator (E := ℝ) s (fun q ↦ g q.1)
  (lastCoord x, t)`.
* `Papers.arxiv_2304_07888.integral_univ_even_eq_two_mul_Ioi`:
  symmetrizes Lebesgue integrals of even functions `ℝ → ℝ` onto `Set.Ioi 0`.

## Source correspondence

* Stationary 1D reduction in Remark 1.5 and Corollary 1.5: `main.tex:575-606`.
-/

public section

namespace Papers.arxiv_2304_07888

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

noncomputable section

private theorem splitCoords_succ_eq {m : ℕ} (z' : EuclideanSpace ℝ (Fin m)) (zn : ℝ) :
    splitCoords (n := m + 1) z' zn =
      (WithLp.equiv 2 _).symm
        ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) (Fin.last m)).symm
          (zn, WithLp.equiv 2 _ z')) := by
  ext i
  rw [splitCoords_apply]
  change (if h : i.1 < m + 1 - 1 then z' ⟨i.1, h⟩ else zn) =
    (Fin.insertNth (α := fun _ : Fin (m + 1) ↦ ℝ) (Fin.last m) zn
      (WithLp.equiv 2 _ z')) i
  by_cases hi : i.1 < m
  · have hi' : i.1 < m + 1 - 1 := by omega
    rw [dite_eq_left hi']
    let j : Fin m := ⟨i.1, hi⟩
    have hj : (Fin.last m).succAbove j = i := by
      ext
      simp [Fin.succAbove, Fin.lt_def, j, hi]
    conv_rhs => rw [← hj, Fin.insertNth_apply_succAbove]
    rfl
  · have hilast : i = Fin.last m := by
      ext
      simp only [Fin.val_last]
      omega
    have hi' : ¬ i.1 < m + 1 - 1 := by omega
    rw [dite_eq_right hi']
    conv_rhs => rw [hilast, Fin.insertNth_apply_same]

private theorem heatKernel_splitCoords {m : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (z' : EuclideanSpace ℝ (Fin m)) (zn : ℝ) :
    TauCeti.heatKernel δ (splitCoords (n := m + 1) z' zn) =
      TauCeti.heatKernel δ zn * TauCeti.heatKernel δ z' := by
  rw [TauCeti.heatKernel_apply, TauCeti.heatKernel_apply, TauCeti.heatKernel_apply,
    finrank_euclideanSpace_fin, finrank_euclideanSpace_fin, Module.finrank_self,
    norm_splitCoords_sq, Real.norm_eq_abs, sq_abs]
  norm_num only
  have h4pi : 0 < 4 * Real.pi * δ := by positivity
  have hpow : (4 * Real.pi * δ) ^ (-((m + 1 : ℕ) : ℝ) / 2) =
      (4 * Real.pi * δ) ^ (-(1 : ℝ) / 2) * (4 * Real.pi * δ) ^ (-(m : ℝ) / 2) := by
    rw [← Real.rpow_add h4pi]
    congr 1
    push_cast
    ring
  have hexp : Real.exp (-(‖z'‖ ^ 2 + zn ^ 2) / (4 * δ)) =
      Real.exp (-zn ^ 2 / (4 * δ)) * Real.exp (-‖z'‖ ^ 2 / (4 * δ)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hpow, hexp]
  ring

private def coordSplitEquiv (m : ℕ) :
    EuclideanSpace ℝ (Fin (m + 1)) ≃ᵐ ℝ × EuclideanSpace ℝ (Fin m) :=
  (((MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ)).symm).trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) (Fin.last m))).trans
    ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin m → ℝ)))

private theorem measurePreserving_coordSplitEquiv (m : ℕ) :
    MeasurePreserving (coordSplitEquiv m) volume volume :=
  (((MeasurePreserving.id volume).prod
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin m)).symm).comp
    (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ)
      (Fin.last m))).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (m + 1)))

private theorem coordSplitEquiv_symm_apply (m : ℕ) (q : ℝ × EuclideanSpace ℝ (Fin m)) :
    (coordSplitEquiv m).symm q = splitCoords (n := m + 1) q.2 q.1 := by
  change (WithLp.equiv 2 _).symm
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) (Fin.last m)).symm
      (q.1, WithLp.equiv 2 _ q.2)) = splitCoords (n := m + 1) q.2 q.1
  exact (splitCoords_succ_eq q.2 q.1).symm

private theorem coordSplitEquiv_apply (m : ℕ) (x : EuclideanSpace ℝ (Fin (m + 1))) :
    coordSplitEquiv m x = (lastCoord x, initCoords x) := by
  apply (coordSplitEquiv m).symm.injective
  rw [MeasurableEquiv.symm_apply_apply, coordSplitEquiv_symm_apply,
    splitCoords_initCoords_lastCoord]

private theorem rpow_div_one_add_rpow_shift_le {m : ℕ} {α : ℝ} (hα : 0 < α) {δ : ℝ}
    (hδ : 0 < δ) :
    δ ^ ((m : ℝ) / 2) / (1 + δ ^ ((m : ℝ) / 2 + α)) ≤ 2 / (1 + δ ^ α) := by
  have hm : (0 : ℝ) ≤ (m : ℝ) / 2 := by positivity
  have hden1 : 0 < 1 + δ ^ ((m : ℝ) / 2 + α) := by
    have := Real.rpow_nonneg hδ.le ((m : ℝ) / 2 + α)
    linarith
  have hden2 : 0 < 1 + δ ^ α := by
    have := Real.rpow_nonneg hδ.le α
    linarith
  rw [div_le_div_iff₀ hden1 hden2]
  have hmul : δ ^ ((m : ℝ) / 2) * (1 + δ ^ α) =
      δ ^ ((m : ℝ) / 2) + δ ^ ((m : ℝ) / 2 + α) := by
    rw [mul_add, mul_one, ← Real.rpow_add hδ]
  rw [hmul]
  by_cases h1 : δ ≤ 1
  · have ha : δ ^ ((m : ℝ) / 2) ≤ 1 := Real.rpow_le_one hδ.le h1 hm
    have hb : δ ^ ((m : ℝ) / 2 + α) ≤ 1 := Real.rpow_le_one hδ.le h1 (by linarith)
    nlinarith [Real.rpow_nonneg hδ.le ((m : ℝ) / 2 + α)]
  · push Not at h1
    have ha : δ ^ ((m : ℝ) / 2) ≤ δ ^ ((m : ℝ) / 2 + α) :=
      Real.rpow_le_rpow_of_exponent_le h1.le (by linarith)
    linarith

private theorem setLIntegral_subLeft_Iio_here (t : ℝ) (f : ℝ → ℝ≥0∞) :
    (∫⁻ τ in Set.Iio t, f (t - τ)) = ∫⁻ δ in Set.Ioi 0, f δ := by
  let φ : ℝ ≃ₜ ℝ := (Homeomorph.neg ℝ).trans (Homeomorph.addRight t)
  have hφ : ∀ τ : ℝ, φ τ = t - τ := fun τ ↦ by
    change (Homeomorph.addRight t) ((Homeomorph.neg ℝ) τ) = t - τ
    simp [Homeomorph.addRight, Homeomorph.neg, sub_eq_add_neg, add_comm]
  have hmp0 : MeasurePreserving φ volume volume :=
    (measurePreserving_add_right volume t).comp (Measure.measurePreserving_neg volume)
  have hpre : φ ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio t := by
    ext τ; simp [hφ, sub_pos]
  have hmp : MeasurePreserving φ (volume.restrict (Set.Iio t))
      (volume.restrict (Set.Ioi (0 : ℝ))) :=
    hpre ▸ hmp0.restrict_preimage measurableSet_Ioi
  rw [← hmp.lintegral_comp_emb φ.measurableEmbedding f]
  exact setLIntegral_congr_fun measurableSet_Iio fun τ _ ↦ congrArg f (hφ τ).symm

/-- Lifting `g ∈ MemWeightedLs (E := ℝ) s g` (`s > 0`) to `FractionalHeat.MemSlowlyIncreasing s`
for the cylindrical profile `(x, t) ↦ g (lastCoord x)` in any nonzero dimension `n`. -/
theorem memSlowlyIncreasing_lastCoord_of_memWeightedLs {n : ℕ} [NeZero n] {s : ℝ}
    (hs : 0 < s) {g : ℝ → ℝ} (hg : TauCeti.RealFracSobolev.MemWeightedLs (E := ℝ) s g) :
    FractionalHeat.MemSlowlyIncreasing s
      (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ g (lastCoord p.1)) := by
  rcases n with _ | m
  · exact absurd rfl (NeZero.ne 0)
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let E' := EuclideanSpace ℝ (Fin m)
  let e : E ≃ᵐ ℝ × E' := coordSplitEquiv m
  have hmp_e : MeasurePreserving e volume volume := measurePreserving_coordSplitEquiv m
  let Φ : E × ℝ ≃ᵐ (ℝ × E') × ℝ := e.prodCongr (MeasurableEquiv.refl ℝ)
  have hmp_Φ : MeasurePreserving Φ volume volume := hmp_e.prod (MeasurePreserving.id volume)
  have hloc : LocallyIntegrable (fun p : E × ℝ ↦ g (lastCoord p.1)) volume := by
    refine locallyIntegrable_iff.mpr fun K hK ↦ ?_
    obtain ⟨R₀, hKR₀⟩ := hK.isBounded.subset_closedBall (0 : E × ℝ)
    set R : ℝ := max R₀ 0
    let B : Set ((ℝ × E') × ℝ) :=
      (Set.Icc (-R) R ×ˢ Metric.closedBall (0 : E') R) ×ˢ Set.Icc (-R) R
    have hK_sub : K ⊆ Φ ⁻¹' B := by
      rintro ⟨x, τ⟩ hmem
      have hdist : dist (x, τ) (0 : E × ℝ) ≤ R :=
        (Metric.mem_closedBall.mp (hKR₀ hmem)).trans (le_max_left R₀ 0)
      have hx_le : ‖x‖ ≤ R := (le_max_left ‖x‖ ‖τ‖).trans (by
        simpa [Prod.dist_eq, dist_zero_right] using hdist)
      have hτ_le : |τ| ≤ R := (le_max_right ‖x‖ ‖τ‖).trans (by
        simpa [Prod.dist_eq, dist_zero_right, Real.norm_eq_abs] using hdist)
      have hlast : lastCoord x ∈ Set.Icc (-R) R :=
        abs_le.mp ((norm_lastCoord_le x).trans hx_le)
      have hinit : initCoords x ∈ Metric.closedBall (0 : E') R := by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact (norm_initCoords_le x).trans hx_le
      have hτ_icc : τ ∈ Set.Icc (-R) R := abs_le.mp hτ_le
      have hΦx : Φ (x, τ) = ((lastCoord x, initCoords x), τ) :=
        Prod.ext (coordSplitEquiv_apply m x) rfl
      rw [Set.mem_preimage, hΦx]
      exact ⟨⟨hlast, hinit⟩, hτ_icc⟩
    have hg_loc : LocallyIntegrable g volume := hg.locallyIntegrable hs
    have hint_g : IntegrableOn g (Set.Icc (-R) R) volume :=
      locallyIntegrable_iff.mp hg_loc _ isCompact_Icc
    have hint_E' : IntegrableOn (fun _ : E' ↦ (1 : ℝ)) (Metric.closedBall (0 : E') R) volume :=
      integrableOn_const measure_closedBall_lt_top.ne
    have hint_prod1 : IntegrableOn (fun q : ℝ × E' ↦ g q.1 * (1 : ℝ))
        (Set.Icc (-R) R ×ˢ Metric.closedBall (0 : E') R) volume := by
      rw [IntegrableOn, show (volume : Measure (ℝ × E')) = volume.prod volume from rfl,
        ← Measure.prod_restrict]
      exact hint_g.mul_prod hint_E'
    have hint_R : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Icc (-R) R) volume :=
      integrableOn_const (by simp)
    have hint_prod2 : IntegrableOn (fun q : (ℝ × E') × ℝ ↦ (g q.1.1 * (1 : ℝ)) * (1 : ℝ))
        B volume := by
      rw [IntegrableOn, show (volume : Measure ((ℝ × E') × ℝ)) = volume.prod volume from rfl,
        ← Measure.prod_restrict]
      exact hint_prod1.mul_prod hint_R
    have hcomp := (hmp_Φ.integrableOn_comp_preimage Φ.measurableEmbedding).mpr hint_prod2
    refine (hcomp.mono_set hK_sub).congr_fun (fun p _ ↦ ?_) hK.isClosed.measurableSet
    change (g (Φ p).1.1 * 1) * 1 = g (lastCoord p.1)
    have hΦp : Φ p = ((lastCoord p.1, initCoords p.1), p.2) :=
      Prod.ext (coordSplitEquiv_apply m p.1) rfl
    rw [hΦp]
    ring
  rw [FractionalHeat.memSlowlyIncreasing_iff_lintegral]
  refine ⟨hloc, fun t ↦ ?_⟩
  have h1d : FractionalHeat.MemSlowlyIncreasing (E := ℝ) s (fun q : ℝ × ℝ ↦ g q.1) :=
    FractionalHeat.memSlowlyIncreasing_of_memWeightedLs hs hg
  have h1d_lin : ∫⁻ δ in Set.Ioi (0 : ℝ), ∫⁻ zn : ℝ, ENNReal.ofReal
      (|g zn| * Real.exp (-zn ^ 2 / (4 * δ)) / (1 + δ ^ ((1 : ℝ) / 2 + 1 + s))) < ⊤ := by
    have ht0 := (FractionalHeat.memSlowlyIncreasing_iff_lintegral (E := ℝ) s
      (fun q : ℝ × ℝ ↦ g q.1)).mp h1d |>.2 0
    rw [Module.finrank_self, Nat.cast_one] at ht0
    have hcongr0 :
        (∫⁻ τ in Set.Iio (0 : ℝ), ∫⁻ zn : ℝ, ENNReal.ofReal
          (|g zn| * Real.exp (-‖zn‖ ^ 2 / (4 * (0 - τ))) /
            (1 + (0 - τ) ^ ((1 : ℝ) / 2 + 1 + s)))) =
        ∫⁻ τ in Set.Iio (0 : ℝ), ∫⁻ zn : ℝ, ENNReal.ofReal
          (|g zn| * Real.exp (-zn ^ 2 / (4 * (0 - τ))) /
            (1 + (0 - τ) ^ ((1 : ℝ) / 2 + 1 + s))) := by
      refine setLIntegral_congr_fun measurableSet_Iio fun τ _ ↦ lintegral_congr fun zn ↦ ?_
      rw [Real.norm_eq_abs, sq_abs]
    have hsub := setLIntegral_subLeft_Iio_here 0
      (fun δ : ℝ ↦ ∫⁻ zn : ℝ, ENNReal.ofReal
        (|g zn| * Real.exp (-zn ^ 2 / (4 * δ)) / (1 + δ ^ ((1 : ℝ) / 2 + 1 + s))))
    rwa [hcongr0, hsub] at ht0
  rw [finrank_euclideanSpace_fin]
  have hshift :
      (∫⁻ τ in Set.Iio t, ∫⁻ x : E, ENNReal.ofReal
        (|g (lastCoord x)| * Real.exp (-‖x‖ ^ 2 / (4 * (t - τ))) /
          (1 + (t - τ) ^ (((m + 1 : ℕ) : ℝ) / 2 + 1 + s)))) =
      ∫⁻ δ in Set.Ioi (0 : ℝ), ∫⁻ x : E, ENNReal.ofReal
        (|g (lastCoord x)| * Real.exp (-‖x‖ ^ 2 / (4 * δ)) /
          (1 + δ ^ (((m + 1 : ℕ) : ℝ) / 2 + 1 + s))) :=
    setLIntegral_subLeft_Iio_here t
      (fun δ : ℝ ↦ ∫⁻ x : E, ENNReal.ofReal
        (|g (lastCoord x)| * Real.exp (-‖x‖ ^ 2 / (4 * δ)) /
          (1 + δ ^ (((m + 1 : ℕ) : ℝ) / 2 + 1 + s))))
  rw [hshift]
  let C : ℝ := 2 * (4 * Real.pi) ^ ((m : ℝ) / 2)
  have hC_nn : 0 ≤ C := by positivity
  have hslice_le : ∀ δ ∈ Set.Ioi (0 : ℝ),
      (∫⁻ x : E, ENNReal.ofReal (|g (lastCoord x)| * Real.exp (-‖x‖ ^ 2 / (4 * δ)) /
        (1 + δ ^ (((m + 1 : ℕ) : ℝ) / 2 + 1 + s)))) ≤
      ENNReal.ofReal C * ∫⁻ zn : ℝ, ENNReal.ofReal
        (|g zn| * Real.exp (-zn ^ 2 / (4 * δ)) / (1 + δ ^ ((1 : ℝ) / 2 + 1 + s))) := by
    intro δ hδ
    have hδ_pos : 0 < δ := mem_Ioi.mp hδ
    have hcomp_eq := hmp_e.symm.lintegral_comp_emb e.symm.measurableEmbedding
      (fun x : E ↦ ENNReal.ofReal (|g (lastCoord x)| * Real.exp (-‖x‖ ^ 2 / (4 * δ)) /
        (1 + δ ^ (((m + 1 : ℕ) : ℝ) / 2 + 1 + s))))
    rw [← hcomp_eq]
    have hrew : (fun q : ℝ × E' ↦ ENNReal.ofReal
        (|g (lastCoord (e.symm q))| * Real.exp (-‖e.symm q‖ ^ 2 / (4 * δ)) /
          (1 + δ ^ (((m + 1 : ℕ) : ℝ) / 2 + 1 + s)))) =
        fun q : ℝ × E' ↦
          ENNReal.ofReal (|g q.1| * Real.exp (-q.1 ^ 2 / (4 * δ)) /
            (1 + δ ^ (((m + 1 : ℕ) : ℝ) / 2 + 1 + s))) *
          ENNReal.ofReal (Real.exp (-‖q.2‖ ^ 2 / (4 * δ))) := by
      ext ⟨zn, z'⟩
      rw [coordSplitEquiv_symm_apply, lastCoord_splitCoords, norm_splitCoords_sq,
        show -(‖z'‖ ^ 2 + zn ^ 2) / (4 * δ) = -zn ^ 2 / (4 * δ) + -‖z'‖ ^ 2 / (4 * δ) by ring,
        Real.exp_add, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring
    rw [hrew]
    have hmeas1 : AEMeasurable (fun zn : ℝ ↦ ENNReal.ofReal
        (|g zn| * Real.exp (-zn ^ 2 / (4 * δ)) /
          (1 + δ ^ (((m + 1 : ℕ) : ℝ) / 2 + 1 + s)))) volume := by
      have hcont_w : Continuous (fun zn : ℝ ↦
          Real.exp (-zn ^ 2 / (4 * δ)) / (1 + δ ^ (((m + 1 : ℕ) : ℝ) / 2 + 1 + s))) :=
        (Real.continuous_exp.comp ((continuous_id.pow 2).neg.div_const (4 * δ))).div_const _
      have hmul : AEStronglyMeasurable (fun zn : ℝ ↦ |g zn| * (Real.exp (-zn ^ 2 / (4 * δ)) /
          (1 + δ ^ (((m + 1 : ℕ) : ℝ) / 2 + 1 + s)))) volume :=
        hg.aestronglyMeasurable.norm.mul hcont_w.aestronglyMeasurable
      exact ENNReal.measurable_ofReal.comp_aemeasurable
        (hmul.congr (Filter.Eventually.of_forall fun zn ↦
          (mul_div_assoc _ _ _).symm)).aemeasurable
    have hmeas2 : AEMeasurable (fun z' : E' ↦ ENNReal.ofReal (Real.exp (-‖z'‖ ^ 2 / (4 * δ))))
        volume :=
      (ENNReal.measurable_ofReal.comp
        (Real.continuous_exp.comp
          ((continuous_norm.pow 2).neg.div_const (4 * δ))).measurable).aemeasurable
    have hprod_eq : (∫⁻ q : ℝ × E',
        ENNReal.ofReal (|g q.1| * Real.exp (-q.1 ^ 2 / (4 * δ)) /
          (1 + δ ^ (((m + 1 : ℕ) : ℝ) / 2 + 1 + s))) *
        ENNReal.ofReal (Real.exp (-‖q.2‖ ^ 2 / (4 * δ)))) =
        (∫⁻ zn : ℝ, ENNReal.ofReal (|g zn| * Real.exp (-zn ^ 2 / (4 * δ)) /
          (1 + δ ^ (((m + 1 : ℕ) : ℝ) / 2 + 1 + s)))) *
        (∫⁻ z' : E', ENNReal.ofReal (Real.exp (-‖z'‖ ^ 2 / (4 * δ)))) := by
      rw [show (volume : Measure (ℝ × E')) = volume.prod volume from rfl,
        lintegral_prod_mul hmeas1 hmeas2]
    rw [hprod_eq]
    have hint_z' : (∫⁻ z' : E', ENNReal.ofReal (Real.exp (-‖z'‖ ^ 2 / (4 * δ)))) =
        ENNReal.ofReal ((4 * Real.pi * δ) ^ ((m : ℝ) / 2)) := by
      have h4pi_pos : 0 < 4 * Real.pi * δ := by positivity
      have hkern_eq : (fun z' : E' ↦ Real.exp (-‖z'‖ ^ 2 / (4 * δ))) =
          fun z' : E' ↦ (4 * Real.pi * δ) ^ ((m : ℝ) / 2) * TauCeti.heatKernel δ z' := by
        ext z'
        rw [TauCeti.heatKernel_apply, finrank_euclideanSpace_fin, ← mul_assoc,
          ← Real.rpow_add h4pi_pos, show (m : ℝ) / 2 + -(m : ℝ) / 2 = 0 by ring,
          Real.rpow_zero, one_mul]
      have hint_b : Integrable (fun z' : E' ↦ Real.exp (-‖z'‖ ^ 2 / (4 * δ))) volume := by
        rw [hkern_eq]
        exact (TauCeti.integrable_heatKernel hδ_pos).const_mul _
      have hval_b : ∫ z' : E', Real.exp (-‖z'‖ ^ 2 / (4 * δ)) =
          (4 * Real.pi * δ) ^ ((m : ℝ) / 2) := by
        rw [hkern_eq, integral_const_mul, TauCeti.integral_heatKernel hδ_pos, mul_one]
      rw [← hval_b, ofReal_integral_eq_lintegral_ofReal hint_b
        (Filter.Eventually.of_forall fun z' ↦ Real.exp_nonneg _)]
    have hmeas1_rhs : AEMeasurable (fun zn : ℝ ↦ ENNReal.ofReal
        (|g zn| * Real.exp (-zn ^ 2 / (4 * δ)) /
          (1 + δ ^ ((1 : ℝ) / 2 + 1 + s)))) volume := by
      have hcont_w : Continuous (fun zn : ℝ ↦
          Real.exp (-zn ^ 2 / (4 * δ)) / (1 + δ ^ ((1 : ℝ) / 2 + 1 + s))) :=
        (Real.continuous_exp.comp ((continuous_id.pow 2).neg.div_const (4 * δ))).div_const _
      have hmul : AEStronglyMeasurable (fun zn : ℝ ↦ |g zn| * (Real.exp (-zn ^ 2 / (4 * δ)) /
          (1 + δ ^ ((1 : ℝ) / 2 + 1 + s)))) volume :=
        hg.aestronglyMeasurable.norm.mul hcont_w.aestronglyMeasurable
      exact ENNReal.measurable_ofReal.comp_aemeasurable
        (hmul.congr (Filter.Eventually.of_forall fun zn ↦
          (mul_div_assoc _ _ _).symm)).aemeasurable
    rw [hint_z', mul_comm, ← lintegral_const_mul'' _ hmeas1,
      ← lintegral_const_mul'' _ hmeas1_rhs]
    refine lintegral_mono fun zn ↦ ?_
    rw [mul_comm, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hC_nn]
    refine ENNReal.ofReal_le_ofReal ?_
    have h4pi : (4 * Real.pi * δ) ^ ((m : ℝ) / 2) =
        (4 * Real.pi) ^ ((m : ℝ) / 2) * δ ^ ((m : ℝ) / 2) :=
      Real.mul_rpow (by positivity) hδ_pos.le
    have hpow_m : (((m + 1 : ℕ) : ℝ) / 2 + 1 + s) = (m : ℝ) / 2 + ((1 : ℝ) / 2 + 1 + s) := by
      push_cast; ring
    have hcmp := rpow_div_one_add_rpow_shift_le (m := m) (α := (1 : ℝ) / 2 + 1 + s)
      (by linarith) hδ_pos
    have hnum_nn : 0 ≤ |g zn| * Real.exp (-zn ^ 2 / (4 * δ)) := by positivity
    calc
      |g zn| * Real.exp (-zn ^ 2 / (4 * δ)) / (1 + δ ^ (((m + 1 : ℕ) : ℝ) / 2 + 1 + s)) *
          (4 * Real.pi * δ) ^ ((m : ℝ) / 2)
        = (|g zn| * Real.exp (-zn ^ 2 / (4 * δ))) * (4 * Real.pi) ^ ((m : ℝ) / 2) *
            (δ ^ ((m : ℝ) / 2) / (1 + δ ^ ((m : ℝ) / 2 + ((1 : ℝ) / 2 + 1 + s)))) := by
          rw [h4pi, hpow_m]; ring
      _ ≤ (|g zn| * Real.exp (-zn ^ 2 / (4 * δ))) * (4 * Real.pi) ^ ((m : ℝ) / 2) *
            (2 / (1 + δ ^ ((1 : ℝ) / 2 + 1 + s))) := by
          gcongr
      _ = C * (|g zn| * Real.exp (-zn ^ 2 / (4 * δ)) / (1 + δ ^ ((1 : ℝ) / 2 + 1 + s))) := by
          simp only [C]; ring
  calc
    ∫⁻ δ in Set.Ioi (0 : ℝ), ∫⁻ x : E, ENNReal.ofReal
        (|g (lastCoord x)| * Real.exp (-‖x‖ ^ 2 / (4 * δ)) /
          (1 + δ ^ (((m + 1 : ℕ) : ℝ) / 2 + 1 + s)))
      ≤ ∫⁻ δ in Set.Ioi (0 : ℝ), ENNReal.ofReal C * ∫⁻ zn : ℝ, ENNReal.ofReal
          (|g zn| * Real.exp (-zn ^ 2 / (4 * δ)) / (1 + δ ^ ((1 : ℝ) / 2 + 1 + s))) :=
        setLIntegral_mono_ae' measurableSet_Ioi (Filter.Eventually.of_forall hslice_le)
    _ = ENNReal.ofReal C * ∫⁻ δ in Set.Ioi (0 : ℝ), ∫⁻ zn : ℝ, ENNReal.ofReal
          (|g zn| * Real.exp (-zn ^ 2 / (4 * δ)) / (1 + δ ^ ((1 : ℝ) / 2 + 1 + s))) :=
        lintegral_const_mul' _ _ (ENNReal.ofReal_ne_top)
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top h1d_lin

private theorem rpow_mul_exp_neg_sq_div_le {β δ : ℝ} (hβ : 0 ≤ β) (hδ : 0 < δ) (z : ℝ) :
    |z| ^ β * Real.exp (-z ^ 2 / (4 * δ)) ≤ 1 + (4 * δ) ^ Nat.ceil (β / 2) *
      (Nat.ceil (β / 2)).factorial := by
  by_cases hz : |z| ≤ 1
  · have h1 : |z| ^ β ≤ 1 := Real.rpow_le_one (abs_nonneg z) hz hβ
    have h2 : Real.exp (-z ^ 2 / (4 * δ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg z))
        (by positivity))
    have hnn : 0 ≤ (4 * δ) ^ Nat.ceil (β / 2) * ((Nat.ceil (β / 2)).factorial : ℝ) := by
      positivity
    nlinarith [Real.exp_nonneg (-z ^ 2 / (4 * δ))]
  · push Not at hz
    set k : ℕ := Nat.ceil (β / 2)
    have hβk : β ≤ 2 * (k : ℝ) := by linarith [Nat.le_ceil (β / 2)]
    have hzk : |z| ^ β ≤ (z ^ 2) ^ k := by
      calc |z| ^ β ≤ |z| ^ (2 * (k : ℝ)) := Real.rpow_le_rpow_of_exponent_le hz.le hβk
        _ = (|z| ^ (2 : ℝ)) ^ (k : ℝ) := Real.rpow_mul (abs_nonneg z) 2 k
        _ = (z ^ 2) ^ k := by simp [sq_abs]
    set u : ℝ := z ^ 2 / (4 * δ)
    have hu : 0 ≤ u := by positivity
    have hz2 : z ^ 2 = 4 * δ * u := by simp only [u]; field_simp [hδ.ne']
    have huk : u ^ k * Real.exp (-u) ≤ k.factorial := by
      have hfac_pos : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos k)
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos u)]
      exact (div_le_iff₀ hfac_pos).mp (Real.pow_div_factorial_le_exp u hu k) |>.trans_eq
        (mul_comm _ _)
    have hneg_u : -z ^ 2 / (4 * δ) = -u := by simp only [u]; ring
    calc |z| ^ β * Real.exp (-z ^ 2 / (4 * δ))
        ≤ (z ^ 2) ^ k * Real.exp (-u) := by
          rw [hneg_u]; exact mul_le_mul_of_nonneg_right hzk (Real.exp_nonneg _)
      _ = (4 * δ) ^ k * (u ^ k * Real.exp (-u)) := by rw [hz2, mul_pow]; ring
      _ ≤ (4 * δ) ^ k * k.factorial := mul_le_mul_of_nonneg_left huk (by positivity)
      _ ≤ 1 + (4 * δ) ^ k * k.factorial := by linarith

private theorem integrable_add_mul_masterKernel_oneD {s : ℝ} (hs : 0 < s) {g : ℝ → ℝ}
    (hg : TauCeti.RealFracSobolev.MemWeightedLs (E := ℝ) s g) (x₀ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    Integrable (fun zn : ℝ ↦
      g (x₀ + zn) * FractionalHeat.masterKernel (E := ℝ) s δ zn) volume := by
  set β : ℝ := 1 + 2 * s
  have hβ : 0 ≤ β := by positivity
  set C₀ : ℝ := 1 + (4 * δ) ^ Nat.ceil (β / 2) * (Nat.ceil (β / 2)).factorial
  set M : ℝ := (1 + (2 : ℝ) ^ β * (C₀ + |x₀| ^ β)) / δ ^ ((1 : ℝ) / 2 + 1 + s)
  have hM_nn : 0 ≤ M := by positivity
  have hpow_le : ∀ y : ℝ,
      (1 + |y| ^ β) * Real.exp (-(y - x₀) ^ 2 / (4 * δ)) ≤
        1 + (2 : ℝ) ^ β * (C₀ + |x₀| ^ β) := fun y ↦ by
    have htri : |y| ≤ 2 * max |y - x₀| |x₀| := by
      have : |y| = |(y - x₀) + x₀| := by ring_nf
      rw [this]
      calc |(y - x₀) + x₀| ≤ |y - x₀| + |x₀| := abs_add_le _ _
        _ ≤ max |y - x₀| |x₀| + max |y - x₀| |x₀| :=
            add_le_add (le_max_left _ _) (le_max_right _ _)
        _ = 2 * max |y - x₀| |x₀| := by ring
    have hy_pow : |y| ^ β ≤ (2 : ℝ) ^ β * (|y - x₀| ^ β + |x₀| ^ β) := by
      calc |y| ^ β ≤ (2 * max |y - x₀| |x₀|) ^ β :=
            Real.rpow_le_rpow (abs_nonneg y) htri hβ
        _ = (2 : ℝ) ^ β * (max |y - x₀| |x₀|) ^ β :=
            Real.mul_rpow zero_le_two (le_max_of_le_right (abs_nonneg x₀))
        _ ≤ (2 : ℝ) ^ β * (|y - x₀| ^ β + |x₀| ^ β) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rcases le_total |y - x₀| |x₀| with h | h
            · rw [max_eq_right h]; linarith [Real.rpow_nonneg (abs_nonneg (y - x₀)) β]
            · rw [max_eq_left h]; linarith [Real.rpow_nonneg (abs_nonneg x₀) β]
    have hexp1 : Real.exp (-(y - x₀) ^ 2 / (4 * δ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
        (by positivity))
    have hterm1 : |y - x₀| ^ β * Real.exp (-(y - x₀) ^ 2 / (4 * δ)) ≤ C₀ :=
      rpow_mul_exp_neg_sq_div_le hβ hδ (y - x₀)
    have hterm2 : |x₀| ^ β * Real.exp (-(y - x₀) ^ 2 / (4 * δ)) ≤ |x₀| ^ β :=
      mul_le_of_le_one_right (Real.rpow_nonneg (abs_nonneg x₀) β) hexp1
    calc (1 + |y| ^ β) * Real.exp (-(y - x₀) ^ 2 / (4 * δ))
        ≤ (1 + (2 : ℝ) ^ β * (|y - x₀| ^ β + |x₀| ^ β)) * Real.exp (-(y - x₀) ^ 2 / (4 * δ)) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _)
      _ = 1 * Real.exp (-(y - x₀) ^ 2 / (4 * δ)) +
            (2 : ℝ) ^ β * (|y - x₀| ^ β * Real.exp (-(y - x₀) ^ 2 / (4 * δ)) +
              |x₀| ^ β * Real.exp (-(y - x₀) ^ 2 / (4 * δ))) := by ring
      _ ≤ 1 + (2 : ℝ) ^ β * (C₀ + |x₀| ^ β) := by
          have := mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2)
            (by positivity : 0 ≤ (2 : ℝ) ^ β)
          linarith
  have hy_int : Integrable (fun y : ℝ ↦
      g y * FractionalHeat.masterKernel (E := ℝ) s δ (y - x₀)) volume := by
    have hmeas : AEStronglyMeasurable
        (fun y : ℝ ↦ g y * FractionalHeat.masterKernel (E := ℝ) s δ (y - x₀)) volume :=
      hg.aestronglyMeasurable.mul
        ((FractionalHeat.continuous_masterKernel (E := ℝ) s δ).comp
          (continuous_id.sub continuous_const)).aestronglyMeasurable
    have hw_int := (hg.integrable_weighted.norm.const_mul M)
    refine hw_int.mono' hmeas (Filter.Eventually.of_forall fun y ↦ ?_)
    rw [FractionalHeat.masterKernel_apply, Module.finrank_self, Nat.cast_one]
    simp only [Real.norm_eq_abs, sq_abs, abs_mul, abs_div]
    rw [abs_of_pos (Real.exp_pos _), abs_of_pos (Real.rpow_pos_of_pos hδ _),
      abs_of_pos (by positivity : 0 < 1 + |y| ^ ((1 : ℝ) + 2 * s)),
      show (1 : ℝ) + 2 * s = β by rfl]
    have hden_pos : 0 < δ ^ ((1 : ℝ) / 2 + 1 + s) := Real.rpow_pos_of_pos hδ _
    have hpow_y := hpow_le y
    calc |g y| * (Real.exp (-(y - x₀) ^ 2 / (4 * δ)) / δ ^ ((1 : ℝ) / 2 + 1 + s))
        = (|g y| / (1 + |y| ^ β)) *
            ((1 + |y| ^ β) * Real.exp (-(y - x₀) ^ 2 / (4 * δ)) / δ ^ ((1 : ℝ) / 2 + 1 + s)) := by
          have hne : 1 + |y| ^ β ≠ 0 := by positivity
          field_simp [hne, hden_pos.ne']
      _ ≤ (|g y| / (1 + |y| ^ β)) * M := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact div_le_div_of_nonneg_right hpow_y hden_pos.le
      _ = M * (|g y| / (1 + |y| ^ β)) := by ring
  have hcomp := (measurePreserving_add_left volume x₀).integrable_comp_of_integrable hy_int
  refine hcomp.congr (Filter.Eventually.of_forall fun zn ↦ ?_)
  simp [add_sub_cancel_left]

/-- General one-dimensional stationary reduction for `FractionalHeat.masterOperator`: for any
`g ∈ TauCeti.RealFracSobolev.MemWeightedLs (E := ℝ) s g` (`0 < s < 1`, `s < α`) that is locally
parabolically Hölder of order `α` on `U` (resp. `U₁`),
`masterOperator s (fun p ↦ g (lastCoord p.1))` at `(x, t) ∈ U` equals the one-dimensional
`masterOperator (E := ℝ) s (fun q ↦ g q.1)` at `(lastCoord x, t) ∈ U₁`. -/
theorem masterOperator_lastCoord_eq_oneD {n : ℕ} [NeZero n] {s α : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (hα : s < α) {g : ℝ → ℝ}
    (hg : TauCeti.RealFracSobolev.MemWeightedLs (E := ℝ) s g)
    {U : Set (EuclideanSpace ℝ (Fin n) × ℝ)} {U₁ : Set (ℝ × ℝ)}
    (hE_loc : ParabolicHolder.IsLocalParabolicHolder α U
      (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ g (lastCoord p.1)))
    (h1_loc : ParabolicHolder.IsLocalParabolicHolder α U₁ (fun q : ℝ × ℝ ↦ g q.1))
    {x : EuclideanSpace ℝ (Fin n)} {t : ℝ} (hpU : (x, t) ∈ U) (hpU₁ : (lastCoord x, t) ∈ U₁) :
    FractionalHeat.masterOperator s
        (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ g (lastCoord p.1)) (x, t) =
      FractionalHeat.masterOperator (E := ℝ) s (fun q : ℝ × ℝ ↦ g q.1) (lastCoord x, t) := by
  rcases n with _ | m
  · exact absurd rfl (NeZero.ne 0)
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let E' := EuclideanSpace ℝ (Fin m)
  let u : E × ℝ → ℝ := fun p ↦ g (lastCoord p.1)
  let u₁ : ℝ × ℝ → ℝ := fun q ↦ g q.1
  have hu_slow : FractionalHeat.MemSlowlyIncreasing s u :=
    memSlowlyIncreasing_lastCoord_of_memWeightedLs hs₀ hg
  have hu₁_slow : FractionalHeat.MemSlowlyIncreasing s u₁ :=
    FractionalHeat.memSlowlyIncreasing_of_memWeightedLs hs₀ hg
  rw [FractionalHeat.masterOperator_eq_symm_integral hs₀ hs₁ hα hE_loc hu_slow hpU,
    FractionalHeat.masterOperator_eq_symm_integral (E := ℝ) hs₀ hs₁ hα h1_loc hu₁_slow hpU₁]
  have hprodE : (volume : Measure E).prod (volume.restrict (Set.Iio t)) =
      (volume : Measure (E × ℝ)).restrict (Set.univ ×ˢ Set.Iio t) := by
    change (volume : Measure E).prod (volume.restrict (Set.Iio t)) =
      ((volume : Measure E).prod volume).restrict (Set.univ ×ˢ Set.Iio t)
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  have hprod1 : (volume : Measure ℝ).prod (volume.restrict (Set.Iio t)) =
      (volume : Measure (ℝ × ℝ)).restrict (Set.univ ×ˢ Set.Iio t) := by
    change (volume : Measure ℝ).prod (volume.restrict (Set.Iio t)) =
      ((volume : Measure ℝ).prod volume).restrict (Set.univ ×ˢ Set.Iio t)
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  have hjointE : Integrable
      (fun q : E × ℝ ↦ ((2 * u (x, t) - u (x + q.1, q.2) - u (x - q.1, q.2)) / 2) *
        FractionalHeat.masterKernel s (t - q.2) q.1)
      ((volume : Measure E).prod (volume.restrict (Set.Iio t))) :=
    hprodE ▸ FractionalHeat.integrableOn_symm_masterKernel hs₀ hs₁ hα hE_loc hu_slow hpU
  have hjoint1 : Integrable
      (fun q : ℝ × ℝ ↦ ((2 * u₁ (lastCoord x, t) - u₁ (lastCoord x + q.1, q.2) -
        u₁ (lastCoord x - q.1, q.2)) / 2) * FractionalHeat.masterKernel s (t - q.2) q.1)
      ((volume : Measure ℝ).prod (volume.restrict (Set.Iio t))) :=
    hprod1 ▸ FractionalHeat.integrableOn_symm_masterKernel (E := ℝ) hs₀ hs₁ hα
      h1_loc hu₁_slow hpU₁
  have hfubE := hprodE ▸ integral_prod_symm _ hjointE
  have hfub1 := hprod1 ▸ integral_prod_symm _ hjoint1
  change FractionalHeat.masterConst (Module.finrank ℝ E) s *
      ∫ q : E × ℝ in Set.univ ×ˢ Set.Iio t,
        ((2 * u (x, t) - u (x + q.1, q.2) - u (x - q.1, q.2)) / 2) *
          FractionalHeat.masterKernel s (t - q.2) q.1 =
    FractionalHeat.masterConst (Module.finrank ℝ ℝ) s *
      ∫ q : ℝ × ℝ in Set.univ ×ˢ Set.Iio t,
        ((2 * u₁ (lastCoord x, t) - u₁ (lastCoord x + q.1, q.2) -
          u₁ (lastCoord x - q.1, q.2)) / 2) *
          FractionalHeat.masterKernel s (t - q.2) q.1
  rw [hfubE, hfub1, ← integral_const_mul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Iio fun τ hτ ↦ ?_
  have hδ : 0 < t - τ := sub_pos.mpr (mem_Iio.mp hτ)
  let x₀ : ℝ := lastCoord x
  let diff1 : ℝ → ℝ := fun zn ↦ (2 * g x₀ - g (x₀ + zn) - g (x₀ - zn)) / 2
  have hlhs_eq : FractionalHeat.masterConst (Module.finrank ℝ E) s *
        ∫ z : E, ((2 * u (x, t) - u (x + z, τ) - u (x - z, τ)) / 2) *
          FractionalHeat.masterKernel (E := E) s (t - τ) z =
      ∫ z : E, diff1 (lastCoord z) * (FractionalHeat.masterConst (Module.finrank ℝ E) s *
        FractionalHeat.masterKernel (E := E) s (t - τ) z) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only [u, diff1, x₀]
    rw [lastCoord_add, lastCoord_sub]
    ring
  rw [hlhs_eq]
  let e : E ≃ᵐ ℝ × E' := coordSplitEquiv m
  have hmp : MeasurePreserving e volume volume := measurePreserving_coordSplitEquiv m
  let Fprod : ℝ × E' → ℝ := fun q ↦
    (diff1 q.1 * (FractionalHeat.masterConst (Module.finrank ℝ ℝ) s *
      FractionalHeat.masterKernel (E := ℝ) s (t - τ) q.1)) *
      TauCeti.heatKernel (t - τ) q.2
  have hF_comp : (fun q : ℝ × E' ↦
      diff1 (lastCoord (e.symm q)) * (FractionalHeat.masterConst (Module.finrank ℝ E) s *
        FractionalHeat.masterKernel (E := E) s (t - τ) (e.symm q))) = Fprod := by
    ext ⟨zn, z'⟩
    dsimp only [Fprod]
    rw [coordSplitEquiv_symm_apply, lastCoord_splitCoords,
      FractionalHeat.masterConst_mul_masterKernel_eq hδ, heatKernel_splitCoords hδ,
      FractionalHeat.masterConst_mul_masterKernel_eq hδ]
    ring
  have hint_pos : Integrable (fun zn : ℝ ↦
      g (x₀ + zn) * FractionalHeat.masterKernel (E := ℝ) s (t - τ) zn) volume :=
    integrable_add_mul_masterKernel_oneD hs₀ hg x₀ hδ
  have hint_neg : Integrable (fun zn : ℝ ↦
      g (x₀ - zn) * FractionalHeat.masterKernel (E := ℝ) s (t - τ) zn) volume := by
    have hcomp :=
      (Measure.measurePreserving_neg (volume : Measure ℝ)).integrable_comp_of_integrable hint_pos
    refine hcomp.congr (Filter.Eventually.of_forall fun zn ↦ ?_)
    simp [sub_eq_add_neg, FractionalHeat.masterKernel_neg]
  have hint_const : Integrable (fun zn : ℝ ↦
      (2 * g x₀) * FractionalHeat.masterKernel (E := ℝ) s (t - τ) zn) volume :=
    (FractionalHeat.integrable_masterKernel (E := ℝ) s hδ).const_mul (2 * g x₀)
  have hint_1d : Integrable (fun zn : ℝ ↦
      diff1 zn * (FractionalHeat.masterConst (Module.finrank ℝ ℝ) s *
        FractionalHeat.masterKernel (E := ℝ) s (t - τ) zn)) volume := by
    have heq : (fun zn : ℝ ↦ diff1 zn * (FractionalHeat.masterConst (Module.finrank ℝ ℝ) s *
        FractionalHeat.masterKernel (E := ℝ) s (t - τ) zn)) =
        fun zn : ℝ ↦ (FractionalHeat.masterConst (Module.finrank ℝ ℝ) s / 2) *
          (2 * g x₀ * FractionalHeat.masterKernel (E := ℝ) s (t - τ) zn -
            g (x₀ + zn) * FractionalHeat.masterKernel (E := ℝ) s (t - τ) zn -
            g (x₀ - zn) * FractionalHeat.masterKernel (E := ℝ) s (t - τ) zn) := by
      ext zn; simp only [diff1]; ring
    rw [heq]
    exact ((hint_const.sub hint_pos).sub hint_neg).const_mul _
  have hprod_int : Integrable Fprod ((volume : Measure ℝ).prod (volume : Measure E')) :=
    hint_1d.mul_prod (TauCeti.integrable_heatKernel hδ)
  have htrans : (∫ z : E, diff1 (lastCoord z) *
        (FractionalHeat.masterConst (Module.finrank ℝ E) s *
          FractionalHeat.masterKernel (E := E) s (t - τ) z)) =
      ∫ q : ℝ × E', Fprod q := by
    rw [← hF_comp, ← hmp.symm.integral_comp e.symm.measurableEmbedding]
  change _ = _
  rw [htrans, show (volume : Measure (ℝ × E')) = (volume : Measure ℝ).prod volume from rfl,
    integral_prod _ hprod_int]
  simp_rw [Fprod, integral_const_mul, TauCeti.integral_heatKernel hδ, mul_one]
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun zn ↦ ?_)
  simp only [u₁, diff1, x₀]; ring

/-- Symmetrization of the full-line Lebesgue integral of an even function `h : ℝ → ℝ` onto
`Set.Ioi 0`. -/
theorem integral_univ_even_eq_two_mul_Ioi {h : ℝ → ℝ}
    (heven : ∀ z : ℝ, h (-z) = h z) (hint : IntegrableOn h (Set.Ioi 0) volume) :
    ∫ z : ℝ, h z = 2 * ∫ z in Set.Ioi (0 : ℝ), h z := by
  have hmp_neg : MeasurePreserving (fun z : ℝ ↦ -z) (volume.restrict (Set.Iio 0))
      (volume.restrict (Set.Ioi 0)) := by
    have hpre : (fun z : ℝ ↦ -z) ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio (0 : ℝ) := by ext z; simp
    exact hpre ▸ (Measure.measurePreserving_neg volume).restrict_preimage measurableSet_Ioi
  have hIic : ∫ z in Set.Iic (0 : ℝ), h z = ∫ z in Set.Ioi (0 : ℝ), h z := by
    rw [← setIntegral_congr_set Iio_ae_eq_Iic,
      ← hmp_neg.integral_comp (MeasurableEquiv.neg ℝ).measurableEmbedding h]
    exact setIntegral_congr_fun measurableSet_Iio fun z _ ↦ (heven z).symm
  have hint_Iic : IntegrableOn h (Set.Iic 0) volume := by
    have hIio : IntegrableOn h (Set.Iio 0) volume :=
      ((hmp_neg.integrable_comp_emb (MeasurableEquiv.neg ℝ).measurableEmbedding).mpr
        hint).congr (.of_forall fun z ↦ heven z)
    rwa [IntegrableOn, ← Measure.restrict_congr_set Iio_ae_eq_Iic]
  rw [← setIntegral_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)),
    setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hint_Iic hint,
    hIic, two_mul]

end

end Papers.arxiv_2304_07888
