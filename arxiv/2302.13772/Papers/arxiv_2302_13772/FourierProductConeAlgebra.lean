module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heiko Gimperlein, Michael Oberguggenberger,
   "Solutions to semilinear wave equations of very low regularity", arXiv:2302.13772,
   https://arxiv.org/abs/2302.13772, DOI: https://doi.org/10.1016/j.jde.2024.06.019. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_13772.ProductEstimates

import PaperLib.Analysis.Calculus.MixedPartialCalculus
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Calculus.ContDiff.Convolution
import TauCeti.Analysis.Distribution.LinearEquiv
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.Convolution
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Distribution.Support
import TauCeti.Analysis.Distribution.TemperateGrowth
import TauCeti.Analysis.Distribution.TemperedDistribution.TestFunction
import TauCeti.Analysis.Distribution.TensorProduct

/-!
# Acute-Cone Tempered Convolution and Fourier Product Algebra

Formalization of Remark `\ref{rem:FourierProduct}`(a)
(`main.tex`, Section 3, lines 287–291) of
Gimperlein–Oberguggenberger, *"Solutions to semilinear wave equations of very low regularity"*
(`arXiv:2302.13772v2`), using standard Lean axioms:

* `acuteCone_coercivity`, `coneCutoff`, `coneTemperedConv`, `coneTemperedFourierProduct`, and
  `rem_fourierProduct_a_coneAlgebra`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2302_13772

open Complex Filter FourierTransform LineDeriv MeasureTheory Metric Set TopologicalSpace Topology
open scoped BesselPotentialSpace ContDiff Convolution Distributions ENNReal FourierTransform NNReal
  RealInnerProductSpace SchwartzMap

/-! ### Part 1: Acute-cone tempered convolution and algebra `𝒮'_Γ(E)` (Remark 3(a)) -/

section AcuteConeAlgebra

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Acute-cone coercivity**: for any closed, acute, convex cone `Γ` in a finite-dimensional real
inner product space `E`, there exists `c > 0` such that `c * (‖x‖ + ‖y‖) ≤ ‖x + y‖` for all
`x, y ∈ Γ`. -/
theorem acuteCone_coercivity {Γ : ProperCone ℝ E} (hΓ : IsAcuteCone Γ) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ (Γ : Set E), ∀ y ∈ (Γ : Set E), c * (‖x‖ + ‖y‖) ≤ ‖x + y‖ := by
  let K : Set (E × E) := {p | p.1 ∈ (Γ : Set E) ∧ p.2 ∈ (Γ : Set E) ∧ ‖p.1‖ + ‖p.2‖ = 1}
  have hK_cl : IsClosed K := by
    have h1 : IsClosed {p : E × E | p.1 ∈ (Γ : Set E)} := Γ.isClosed.preimage continuous_fst
    have h2 : IsClosed {p : E × E | p.2 ∈ (Γ : Set E)} := Γ.isClosed.preimage continuous_snd
    have h3 : IsClosed {p : E × E | ‖p.1‖ + ‖p.2‖ = 1} :=
      isClosed_eq ((continuous_norm.comp continuous_fst).add (continuous_norm.comp continuous_snd))
        continuous_const
    simpa only [K, Set.ofPred_and] using h1.inter (h2.inter h3)
  have hK_cpt : IsCompact K := Metric.isCompact_of_isClosed_isBounded hK_cl
    ((Metric.isBounded_iff_subset_closedBall (0 : E × E)).mpr ⟨1, fun p hp ↦ by
      rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
      exact max_le (by linarith [hp.2.2, norm_nonneg p.2]) (by linarith [hp.2.2, norm_nonneg p.1])⟩)
  have hmk : ∀ {x y : E}, x ∈ (Γ : Set E) → y ∈ (Γ : Set E) → 0 < ‖x‖ + ‖y‖ →
      ((‖x‖ + ‖y‖)⁻¹ • x, (‖x‖ + ‖y‖)⁻¹ • y) ∈ K := fun hx hy hpos ↦
    ⟨Γ.smul_mem hx (inv_nonneg.mpr hpos.le), Γ.smul_mem hy (inv_nonneg.mpr hpos.le), by
      simp only [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
      rw [← mul_add, inv_mul_cancel₀ hpos.ne']⟩
  rcases K.eq_empty_or_nonempty with hK_empty | hK_ne
  · refine ⟨1, zero_lt_one, fun x hx y hy ↦ ?_⟩
    have hr0 : ‖x‖ + ‖y‖ = 0 := by
      by_contra hne
      exact hK_empty.subset (hmk hx hy (lt_of_le_of_ne (by positivity) (Ne.symm hne)))
    rw [hr0, mul_zero]; exact norm_nonneg _
  · obtain ⟨p₀, hp₀, hmin⟩ := hK_cpt.exists_isMinOn hK_ne
      (continuous_norm.comp (continuous_fst.add continuous_snd)).continuousOn
    have hc_pos : 0 < ‖p₀.1 + p₀.2‖ := norm_pos_iff.mpr fun hsum0 ↦ by
      have h1 : p₀.1 = 0 := hΓ p₀.1 hp₀.1 (eq_neg_of_add_eq_zero_right hsum0 ▸ hp₀.2.1)
      have h2 : p₀.2 = 0 := by simpa [h1] using hsum0
      linarith [hp₀.2.2, show ‖p₀.1‖ + ‖p₀.2‖ = 0 by simp [h1, h2]]
    refine ⟨‖p₀.1 + p₀.2‖, hc_pos, fun x hx y hy ↦ ?_⟩
    by_cases hr0 : ‖x‖ + ‖y‖ = 0
    · rw [hr0, mul_zero]; exact norm_nonneg _
    · have hpos : 0 < ‖x‖ + ‖y‖ := lt_of_le_of_ne (by positivity) (Ne.symm hr0)
      have hle : ‖p₀.1 + p₀.2‖ ≤ (‖x‖ + ‖y‖)⁻¹ * ‖x + y‖ := by
        simpa [← smul_add, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)] using
          hmin (hmk hx hy hpos)
      have hmul := mul_le_mul_of_nonneg_right hle hpos.le
      rwa [mul_comm ((‖x‖ + ‖y‖)⁻¹), mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one] at hmul

theorem acuteCone_coercivity_thickening {Γ : ProperCone ℝ E} (hΓ : IsAcuteCone Γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y : E,
      Metric.infDist x (Γ : Set E) ≤ 1 → Metric.infDist y (Γ : Set E) ≤ 1 →
        ‖x‖ + ‖y‖ ≤ C * (1 + ‖x + y‖) := by
  obtain ⟨c, hc, hcoerc⟩ := acuteCone_coercivity hΓ
  have hne : ((Γ : Set E)).Nonempty := ⟨0, Γ.zero_mem⟩
  refine ⟨(2 + 2 * c + 1) / c, by positivity, fun x y hx hy ↦ ?_⟩
  obtain ⟨x', hx', hxx'⟩ := Metric.exists_mem_closure_infDist_eq_dist hne x
  obtain ⟨y', hy', hyy'⟩ := Metric.exists_mem_closure_infDist_eq_dist hne y
  rw [Γ.isClosed.closure_eq] at hx' hy'
  have hdx : ‖x - x'‖ ≤ 1 := by rwa [← dist_eq_norm, ← hxx']
  have hdy : ‖y - y'‖ ≤ 1 := by rwa [← dist_eq_norm, ← hyy']
  have hnx : ‖x‖ ≤ ‖x'‖ + 1 := by
    simpa [sub_add_cancel] using (norm_add_le (x - x') x').trans (by linarith)
  have hny : ‖y‖ ≤ ‖y'‖ + 1 := by
    simpa [sub_add_cancel] using (norm_add_le (y - y') y').trans (by linarith)
  have hsum : ‖x' + y'‖ ≤ ‖x + y‖ + 2 := by
    rw [show x' + y' = (x + y) - (x - x') - (y - y') by abel]
    linarith [norm_sub_le ((x + y) - (x - x')) (y - y'), norm_sub_le (x + y) (x - x')]
  rw [div_mul_eq_mul_div, le_div_iff₀ hc]
  nlinarith [hcoerc x' hx' y' hy', norm_nonneg (x + y)]

variable [MeasurableSpace E] [BorelSpace E]

private def coneCutoffBump (F : Type*) [NormedAddCommGroup F] :
    ContDiffBump (0 : F) :=
  ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩

/-- Smooth cutoff `ψ_Γ : E → ℝ` equal to `1` on `{x | infDist x Γ < 1 / 2}`, supported in
`{x | infDist x Γ ≤ 1}`, with uniformly bounded derivatives of all orders. -/
def coneCutoff (Γ : ProperCone ℝ E) : E → ℝ :=
  Set.indicator {x : E | Metric.infDist x (Γ : Set E) ≤ 3 / 4} (1 : E → ℝ) ⋆[
    ContinuousLinearMap.lsmul ℝ ℝ, (volume : Measure E)]
    (coneCutoffBump E).normed (volume : Measure E)

private theorem coneCutoff_eq_left (Γ : ProperCone ℝ E) :
    coneCutoff Γ = (coneCutoffBump E).normed (volume : Measure E) ⋆[
        ContinuousLinearMap.lsmul ℝ ℝ, (volume : Measure E)]
      Set.indicator {x : E | Metric.infDist x (Γ : Set E) ≤ 3 / 4} (1 : E → ℝ) := by
  ext x; unfold coneCutoff
  conv_lhs => rw [show (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ) =
    (ContinuousLinearMap.lsmul ℝ ℝ).flip by ext; simp]
  rw [convolution_flip]

private theorem locallyIntegrable_coneIndicator (Γ : ProperCone ℝ E) :
    LocallyIntegrable
      (Set.indicator {x : E | Metric.infDist x (Γ : Set E) ≤ 3 / 4} (1 : E → ℝ)) volume :=
  (locallyIntegrable_const (1 : ℝ)).indicator
    (isClosed_le (Metric.continuous_infDist_pt (Γ : Set E)) continuous_const).measurableSet

theorem coneCutoff_contDiff (Γ : ProperCone ℝ E) : ContDiff ℝ ∞ (coneCutoff Γ) :=
  (coneCutoffBump E).hasCompactSupport_normed.contDiff_convolution_right
    (ContinuousLinearMap.lsmul ℝ ℝ) (locallyIntegrable_coneIndicator Γ)
    ((coneCutoffBump E).contDiff_normed (μ := volume))

theorem coneCutoff_iteratedFDeriv_bdd (Γ : ProperCone ℝ E) (n : ℕ) :
    ∃ C : ℝ, ∀ x : E, ‖iteratedFDeriv ℝ n (coneCutoff Γ) x‖ ≤ C := by
  let ρ := (coneCutoffBump E).normed (volume : Measure E)
  let g := Set.indicator {x : E | Metric.infDist x (Γ : Set E) ≤ 3 / 4} (1 : E → ℝ)
  let L := (ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin n ↦ E) ℝ ℝ).comp
    (ContinuousLinearMap.lsmul ℝ ℝ)
  have hder : iteratedFDeriv ℝ n (coneCutoff Γ) = g ⋆[L, volume] iteratedFDeriv ℝ n ρ :=
    (coneCutoffBump E).hasCompactSupport_normed.iteratedFDeriv_convolution_right
      (ContinuousLinearMap.lsmul ℝ ℝ) (locallyIntegrable_coneIndicator Γ)
      ((coneCutoffBump E).contDiff_normed (μ := volume)) (mod_cast le_top)
  let fρ := iteratedFDeriv ℝ n ρ
  have hfρ_int : Integrable (fun y : E ↦ ‖fρ y‖) volume :=
    ((((coneCutoffBump E).contDiff_normed (μ := volume)).continuous_iteratedFDeriv
      (mod_cast le_top)).integrable_of_hasCompactSupport
      ((coneCutoffBump E).hasCompactSupport_normed.iteratedFDeriv n)).norm
  refine ⟨∫ y : E, ‖fρ y‖, fun x ↦ ?_⟩
  rw [hder, convolution_def]
  refine (norm_integral_le_integral_norm _).trans
    ((integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
      (hfρ_int.comp_sub_left x) (Filter.Eventually.of_forall fun t ↦ ?_)).trans_eq
      (integral_sub_left_eq_self (fun y ↦ ‖fρ y‖) volume x))
  change ‖L (g t) (fρ (x - t))‖ ≤ ‖fρ (x - t)‖
  rw [show L (g t) (fρ (x - t)) = g t • fρ (x - t) by ext; simp [L], norm_smul]
  have hgt : ‖g t‖ ≤ 1 := by
    by_cases ht : t ∈ {y : E | Metric.infDist y (Γ : Set E) ≤ 3 / 4} <;> simp [g, ht]
  simpa using mul_le_mul_of_nonneg_right hgt (norm_nonneg (fρ (x - t)))

theorem coneCutoff_hasTemperateGrowth (Γ : ProperCone ℝ E) :
    (coneCutoff Γ).HasTemperateGrowth :=
  Function.HasTemperateGrowth.of_norm_iteratedFDeriv_le (coneCutoff_contDiff Γ)
    (coneCutoff_iteratedFDeriv_bdd Γ)

theorem coneCutoff_complex_hasTemperateGrowth (Γ : ProperCone ℝ E) :
    (fun x : E ↦ (coneCutoff Γ x : ℂ)).HasTemperateGrowth :=
  Complex.hasTemperateGrowth_ofReal.comp (coneCutoff_hasTemperateGrowth Γ)

theorem coneCutoff_eq_one_of_infDist_lt (Γ : ProperCone ℝ E) {x : E}
    (hx : Metric.infDist x (Γ : Set E) < 1 / 2) : coneCutoff Γ x = 1 := by
  rw [coneCutoff_eq_left]
  let S : Set E := {z : E | Metric.infDist z (Γ : Set E) ≤ 3 / 4}
  have hxS : x ∈ S := by change Metric.infDist x (Γ : Set E) ≤ 3 / 4; linarith
  have hball : ∀ y ∈ Metric.ball x (coneCutoffBump E).rOut,
      Set.indicator S (1 : E → ℝ) y = Set.indicator S (1 : E → ℝ) x := fun y hy ↦ by
    have hdist : dist y x < 1 / 4 := by simpa [coneCutoffBump] using hy
    have hyS : y ∈ S := by
      change Metric.infDist y (Γ : Set E) ≤ 3 / 4
      linarith [Metric.infDist_le_infDist_add_dist (x := y) (y := x) (s := (Γ : Set E))]
    rw [Set.indicator_of_mem hyS, Set.indicator_of_mem hxS]; rfl
  rw [(coneCutoffBump E).normed_convolution_eq_right hball, Set.indicator_of_mem hxS]; rfl

theorem coneCutoff_eq_zero_of_one_lt_infDist (Γ : ProperCone ℝ E) {x : E}
    (hx : 1 < Metric.infDist x (Γ : Set E)) : coneCutoff Γ x = 0 := by
  rw [coneCutoff_eq_left]
  let S : Set E := {z : E | Metric.infDist z (Γ : Set E) ≤ 3 / 4}
  have hxS : x ∉ S := by change ¬ Metric.infDist x (Γ : Set E) ≤ 3 / 4; linarith
  have hball : ∀ y ∈ Metric.ball x (coneCutoffBump E).rOut,
      Set.indicator S (1 : E → ℝ) y = Set.indicator S (1 : E → ℝ) x := fun y hy ↦ by
    have hdist : dist x y < 1 / 4 := by rw [dist_comm]; simpa [coneCutoffBump] using hy
    have hyS : y ∉ S := by
      change ¬ Metric.infDist y (Γ : Set E) ≤ 3 / 4
      linarith [Metric.infDist_le_infDist_add_dist (x := x) (y := y) (s := (Γ : Set E))]
    rw [Set.indicator_of_notMem hyS, Set.indicator_of_notMem hxS]
  rw [(coneCutoffBump E).normed_convolution_eq_right hball, Set.indicator_of_notMem hxS]

theorem tsupport_coneCutoff_subset (Γ : ProperCone ℝ E) :
    tsupport (coneCutoff Γ) ⊆ {x : E | Metric.infDist x (Γ : Set E) ≤ 1} :=
  closure_minimal (fun _ hx ↦ by
    by_contra hgt; exact hx (coneCutoff_eq_zero_of_one_lt_infDist Γ (lt_of_not_ge hgt)))
    (isClosed_le (Metric.continuous_infDist_pt (Γ : Set E)) continuous_const)

theorem coneCutoff_eventuallyEq_one (Γ : ProperCone ℝ E) :
    coneCutoff Γ =ᶠ[𝓝ˢ (Γ : Set E)] 1 :=
  Filter.eventually_iff_exists_mem.mpr ⟨{x : E | Metric.infDist x (Γ : Set E) < 1 / 2},
    (isOpen_lt (Metric.continuous_infDist_pt (Γ : Set E)) continuous_const).mem_nhdsSet.mpr
      fun _ hx ↦ by
        change Metric.infDist _ (Γ : Set E) < 1 / 2
        rw [Metric.infDist_zero_of_mem hx]; norm_num,
    fun _ hx ↦ coneCutoff_eq_one_of_infDist_lt Γ hx⟩

/-! #### Translation, smooth cone-slice pairing, and `coneTemperedConv` -/

private theorem pow_le_const_mul_one_add_pow {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : a ≤ b + c) (k : ℕ) :
    a ^ k ≤ (2 * (1 + c)) ^ k * (1 + b ^ k) := by
  by_cases hb1 : b ≤ 1
  · calc a ^ k ≤ (1 + c) ^ k := by gcongr; linarith
      _ ≤ (2 * (1 + c)) ^ k := by gcongr; linarith
      _ ≤ (2 * (1 + c)) ^ k * (1 + b ^ k) :=
          le_mul_of_one_le_right (by positivity) (by linarith [pow_nonneg hb k])
  · push Not at hb1
    have hle : a ≤ 2 * (1 + c) * b := by nlinarith
    calc a ^ k ≤ (2 * (1 + c) * b) ^ k := by gcongr
      _ = (2 * (1 + c)) ^ k * b ^ k := mul_pow _ _ k
      _ ≤ (2 * (1 + c)) ^ k * (1 + b ^ k) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)

private theorem coneCutoff_complex_iteratedFDeriv_bdd (Γ : ProperCone ℝ E) (j : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : E, ‖iteratedFDeriv ℝ j (fun z : E ↦ (coneCutoff Γ z : ℂ)) x‖ ≤ B := by
  obtain ⟨B, hBj⟩ := coneCutoff_iteratedFDeriv_bdd Γ j
  refine ⟨max B 0, le_max_right _ _, fun x ↦ ?_⟩
  have hcomp : iteratedFDeriv ℝ j (fun z : E ↦ (coneCutoff Γ z : ℂ)) x =
      Complex.ofRealCLM.compContinuousMultilinearMap (iteratedFDeriv ℝ j (coneCutoff Γ) x) :=
    Complex.ofRealCLM.iteratedFDeriv_comp_left (coneCutoff_contDiff Γ).contDiffAt (mod_cast le_top)
  rw [hcomp]
  have h1 : ‖Complex.ofRealCLM‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun _ ↦ by simp
  exact (Complex.ofRealCLM.norm_compContinuousMultilinearMap_le _).trans
    ((mul_le_mul h1 (hBj x) (norm_nonneg _) zero_le_one).trans (by linarith [le_max_left B 0]))

private def schwartzTranslate (y : E) (φ : 𝓢(E, ℂ)) : 𝓢(E, ℂ) where
  toFun x := φ (x + y)
  smooth' := (φ.smooth ⊤).comp (contDiff_id.add contDiff_const)
  decay' k n := by
    refine ⟨(2 * (1 + ‖y‖)) ^ k *
      (SchwartzMap.seminorm ℂ 0 n φ + SchwartzMap.seminorm ℂ k n φ), fun x ↦ ?_⟩
    rw [iteratedFDeriv_comp_add_right n y x]
    have hpow := pow_le_const_mul_one_add_pow (norm_nonneg x) (norm_nonneg (x + y)) (norm_nonneg y)
      (by simpa [add_sub_cancel_right] using norm_sub_le (x + y) y) k
    have hs0 : ‖iteratedFDeriv ℝ n φ (x + y)‖ ≤ SchwartzMap.seminorm ℂ 0 n φ := by
      simpa using SchwartzMap.le_seminorm ℂ 0 n φ (x + y)
    have hsk := SchwartzMap.le_seminorm ℂ k n φ (x + y)
    calc ‖x‖ ^ k * ‖iteratedFDeriv ℝ n φ (x + y)‖
        ≤ (2 * (1 + ‖y‖)) ^ k * (1 + ‖x + y‖ ^ k) * ‖iteratedFDeriv ℝ n φ (x + y)‖ :=
          mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
      _ = (2 * (1 + ‖y‖)) ^ k *
          (‖iteratedFDeriv ℝ n φ (x + y)‖ + ‖x + y‖ ^ k * ‖iteratedFDeriv ℝ n φ (x + y)‖) := by
          ring
      _ ≤ _ := by gcongr

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem schwartzTranslate_apply (y : E) (φ : 𝓢(E, ℂ)) (x : E) :
    schwartzTranslate y φ x = φ (x + y) := rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem iteratedFDeriv_schwartzTranslate (y : E) (φ : 𝓢(E, ℂ)) (n : ℕ) (x : E) :
    iteratedFDeriv ℝ n (schwartzTranslate y φ) x = iteratedFDeriv ℝ n φ (x + y) :=
  iteratedFDeriv_comp_add_right n y x

private def schwartzIterDeriv : ∀ {m : ℕ}, (Fin m → E) → 𝓢(E, ℂ) → 𝓢(E, ℂ)
  | 0, _, φ => φ
  | _ + 1, v, φ => (∂_{v 0} (schwartzIterDeriv (Fin.tail v) φ) : 𝓢(E, ℂ))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem iteratedFDeriv_lineDerivOp_apply (w : E) (φ : 𝓢(E, ℂ)) (n : ℕ) (x : E)
    (u : Fin n → E) :
    iteratedFDeriv ℝ n ((∂_{w} φ : 𝓢(E, ℂ)) : E → ℂ) x u =
      iteratedFDeriv ℝ (n + 1) φ x (Fin.snoc u w) := by
  have heq : ((∂_{w} φ : 𝓢(E, ℂ)) : E → ℂ) =
      (ContinuousLinearMap.apply ℝ ℂ w) ∘ (fderiv ℝ (φ : E → ℂ)) := by
    ext z; exact SchwartzMap.lineDerivOp_apply_eq_fderiv w φ z
  have hfd_smooth : ContDiff ℝ ∞ (fderiv ℝ (φ : E → ℂ)) :=
    (φ.smooth ⊤).fderiv_right (by simp)
  rw [heq, ContinuousLinearMap.iteratedFDeriv_comp_left _ hfd_smooth.contDiffAt (mod_cast le_top)]
  simp only [ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
    ContinuousLinearMap.apply_apply, iteratedFDeriv_succ_apply_right, Fin.init_snoc, Fin.snoc_last]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem norm_iteratedFDeriv_lineDerivOp_le (w : E) (φ : 𝓢(E, ℂ)) (n : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ n ((∂_{w} φ : 𝓢(E, ℂ)) : E → ℂ) x‖ ≤
      ‖w‖ * ‖iteratedFDeriv ℝ (n + 1) φ x‖ := by
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun u ↦ ?_
  rw [iteratedFDeriv_lineDerivOp_apply]
  refine ((iteratedFDeriv ℝ (n + 1) φ x).le_opNorm (Fin.snoc u w)).trans_eq ?_
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]; ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem norm_iteratedFDeriv_schwartzIterDeriv_le :
    ∀ {m : ℕ} (v : Fin m → E) (φ : 𝓢(E, ℂ)) (n : ℕ) (x : E),
      ‖iteratedFDeriv ℝ n (schwartzIterDeriv v φ) x‖ ≤
        (∏ i : Fin m, ‖v i‖) * ‖iteratedFDeriv ℝ (n + m) φ x‖
  | 0, _, φ, n, x => by simp [schwartzIterDeriv]
  | m + 1, v, φ, n, x => by
    calc ‖iteratedFDeriv ℝ n ((∂_{v 0} (schwartzIterDeriv (Fin.tail v) φ) : 𝓢(E, ℂ)) : E → ℂ) x‖
        ≤ ‖v 0‖ * ‖iteratedFDeriv ℝ (n + 1) (schwartzIterDeriv (Fin.tail v) φ) x‖ :=
          norm_iteratedFDeriv_lineDerivOp_le (v 0) _ n x
      _ ≤ ‖v 0‖ * ((∏ i : Fin m, ‖Fin.tail v i‖) * ‖iteratedFDeriv ℝ ((n + 1) + m) φ x‖) :=
          mul_le_mul_of_nonneg_left
            (norm_iteratedFDeriv_schwartzIterDeriv_le (Fin.tail v) φ (n + 1) x) (norm_nonneg _)
      _ = (∏ i : Fin (m + 1), ‖v i‖) * ‖iteratedFDeriv ℝ (n + (m + 1)) φ x‖ := by
          have hadd : (n + 1) + m = n + (m + 1) := by omega
          rw [hadd, Fin.prod_univ_succ]; simp [Fin.tail, mul_assoc]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem seminorm_translate_taylor_le (φ : 𝓢(E, ℂ)) (y h : E) (hh : ‖h‖ ≤ 1) (k n : ℕ) :
    SchwartzMap.seminorm ℂ k n
        (schwartzTranslate (y + h) φ - schwartzTranslate y φ -
          schwartzTranslate y (∂_{h} φ : 𝓢(E, ℂ))) ≤
      (2 * (2 + ‖y‖)) ^ k *
        (SchwartzMap.seminorm ℂ 0 (n + 2) φ + SchwartzMap.seminorm ℂ k (n + 2) φ) * ‖h‖ ^ 2 := by
  refine SchwartzMap.seminorm_le_bound ℂ k n _ (by positivity) fun x ↦ ?_
  let f₁ := schwartzTranslate (y + h) φ
  let f₂ := schwartzTranslate y φ
  let f₃ := schwartzTranslate y (∂_{h} φ : 𝓢(E, ℂ))
  have hdiff_eq : iteratedFDeriv ℝ n (⇑(f₁ - f₂ - f₃)) x =
      iteratedFDeriv ℝ n φ (x + y + h) - iteratedFDeriv ℝ n φ (x + y) -
        iteratedFDeriv ℝ n ((∂_{h} φ : 𝓢(E, ℂ)) : E → ℂ) (x + y) := by
    rw [show (⇑(f₁ - f₂ - f₃) : E → ℂ) = ⇑(f₁ - f₂) - ⇑f₃ from rfl,
      iteratedFDeriv_sub_apply ((f₁ - f₂).smooth n).contDiffAt (f₃.smooth n).contDiffAt,
      show (⇑(f₁ - f₂) : E → ℂ) = ⇑f₁ - ⇑f₂ from rfl,
      iteratedFDeriv_sub_apply (f₁.smooth n).contDiffAt (f₂.smooth n).contDiffAt]
    simp only [f₁, f₂, f₃, iteratedFDeriv_schwartzTranslate, add_assoc]
  rw [hdiff_eq]
  let M : ℝ := (2 * (2 + ‖y‖)) ^ k *
    (SchwartzMap.seminorm ℂ 0 (n + 2) φ + SchwartzMap.seminorm ℂ k (n + 2) φ)
  have hbound_seg : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      ‖x‖ ^ k * ‖iteratedFDeriv ℝ (n + 2) φ (x + y + u • h)‖ ≤ M := fun u hu ↦ by
    have hu_le : ‖u • h‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg hu.1]; nlinarith [hu.2, norm_nonneg h]
    have hnx : ‖x‖ ≤ ‖x + y + u • h‖ + (1 + ‖y‖) := by
      conv_lhs => rw [show x = (x + y + u • h) - y - u • h by abel]
      linarith [norm_sub_le ((x + y + u • h) - y) (u • h), norm_sub_le (x + y + u • h) y]
    have hpow := pow_le_const_mul_one_add_pow (norm_nonneg x) (norm_nonneg (x + y + u • h))
      (by positivity) hnx k
    rw [show 1 + (1 + ‖y‖) = 2 + ‖y‖ by ring] at hpow
    have hs0 : ‖iteratedFDeriv ℝ (n + 2) φ (x + y + u • h)‖ ≤
        SchwartzMap.seminorm ℂ 0 (n + 2) φ := by
      simpa using SchwartzMap.le_seminorm ℂ 0 (n + 2) φ (x + y + u • h)
    have hsk := SchwartzMap.le_seminorm ℂ k (n + 2) φ (x + y + u • h)
    calc ‖x‖ ^ k * ‖iteratedFDeriv ℝ (n + 2) φ (x + y + u • h)‖
        ≤ (2 * (2 + ‖y‖)) ^ k * (‖iteratedFDeriv ℝ (n + 2) φ (x + y + u • h)‖ +
            ‖x + y + u • h‖ ^ k * ‖iteratedFDeriv ℝ (n + 2) φ (x + y + u • h)‖) := by
          have := mul_le_mul_of_nonneg_right hpow (norm_nonneg (iteratedFDeriv ℝ (n + 2) φ (x + y +
            u • h)))
          linarith
      _ ≤ M := by dsimp [M]; gcongr
  have hderiv : ∀ (r : ℕ) (w : Fin r → E) (t : ℝ),
      HasDerivAt (fun s : ℝ ↦ iteratedFDeriv ℝ r (φ : E → ℂ) (x + y + s • h) w)
        (iteratedFDeriv ℝ (r + 1) (φ : E → ℂ) (x + y + t • h) (Fin.cons h w)) t := fun r w t ↦ by
    have hpath : HasDerivAt (fun s : ℝ ↦ x + y + s • h) h t := by
      simpa using ((hasDerivAt_id t).smul_const h).const_add (x + y)
    have hsm : ContDiff ℝ ∞ (iteratedFDeriv ℝ r (φ : E → ℂ)) :=
      (φ.smooth ⊤).iteratedFDeriv_right (by simp)
    have h1 := (hsm.differentiable (by simp) (x + y + t • h)).hasFDerivAt.comp_hasDerivAt t hpath
    rw [iteratedFDeriv_succ_apply_left, Fin.cons_zero, Fin.tail_cons]
    exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin r ↦ E) ℂ w).hasFDerivAt.comp_hasDerivAt
      t h1
  let B : ℝ := sSup ((fun u : ℝ ↦ ‖iteratedFDeriv ℝ (n + 2) φ (x + y + u • h)‖) '' Set.Icc 0 1)
  have hB_le : ∀ u ∈ Set.Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ (n + 2) φ (x + y + u • h)‖ ≤ B :=
    fun u hu ↦ le_csSup ((isCompact_Icc.image ((((φ.smooth ⊤).continuous_iteratedFDeriv
      (mod_cast le_top)).comp
      (continuous_const.add (continuous_id.smul continuous_const))).norm)).bddAbove)
      ⟨u, hu, rfl⟩
  have hB_nn : 0 ≤ B := le_trans (norm_nonneg _) (hB_le 0 ⟨le_rfl, zero_le_one⟩)
  have hxB : ‖x‖ ^ k * B ≤ M := by
    by_cases hx0 : ‖x‖ ^ k = 0
    · rw [hx0, zero_mul]; dsimp [M]; positivity
    · have hpos : 0 < ‖x‖ ^ k := lt_of_le_of_ne (by positivity) (Ne.symm hx0)
      rw [mul_comm, ← le_div_iff₀ hpos]
      refine csSup_le (Set.Nonempty.image _ ⟨0, le_rfl, zero_le_one⟩) ?_
      rintro _ ⟨u, hu, rfl⟩; rw [le_div_iff₀ hpos, mul_comm]; exact hbound_seg u hu
  have hnorm_le : ‖iteratedFDeriv ℝ n φ (x + y + h) - iteratedFDeriv ℝ n φ (x + y) -
      iteratedFDeriv ℝ n ((∂_{h} φ : 𝓢(E, ℂ)) : E → ℂ) (x + y)‖ ≤ B * ‖h‖ ^ 2 := by
    refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun u ↦ ?_
    have hsymm : iteratedFDeriv ℝ n ((∂_{h} φ : 𝓢(E, ℂ)) : E → ℂ) (x + y) u =
        iteratedFDeriv ℝ (n + 1) (φ : E → ℂ) (x + y) (Fin.cons h u) := by
      rw [iteratedFDeriv_lineDerivOp_apply]
      have hperm : (Fin.cons h u) ∘ finRotate (n + 1) = Fin.snoc u h := by
        ext i; refine Fin.lastCases (by simp) (fun j ↦ ?_) i
        simp [Function.comp_apply, show finRotate (n + 1) j.castSucc =
          j.succ from Fin.ext (by simp),
          Fin.snoc_castSucc]
      rw [← hperm]
      exact ContDiff.iteratedFDeriv_comp_perm (φ.smooth (n + 1 : ℕ)).contDiffAt
        (Fin.cons h u) (finRotate (n + 1))
    let c₀ := iteratedFDeriv ℝ (n + 1) (φ : E → ℂ) (x + y) (Fin.cons h u)
    have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun t : ℝ ↦ iteratedFDeriv ℝ n (φ : E → ℂ) (x + y + t • h) u - t • c₀)
      (f' := fun t : ℝ ↦ iteratedFDeriv ℝ (n + 1) (φ : E → ℂ) (x + y + t • h) (Fin.cons h u) - c₀)
      (C := B * ‖h‖ ^ 2 * ∏ i : Fin n, ‖u i‖)
      (fun t _ ↦
        ((hderiv n u t).sub (by simpa using (hasDerivAt_id t).smul_const c₀)).hasDerivWithinAt)
      (fun t ht ↦ by
        let w2 : Fin (n + 2) → E := Fin.cons h (Fin.cons h u)
        have hψ := (convex_Icc (0 : ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := fun s ↦ iteratedFDeriv ℝ (n + 1) (φ : E → ℂ) (x + y + s • h) (Fin.cons h u))
          (f' := fun s ↦ iteratedFDeriv ℝ (n + 2) (φ : E → ℂ) (x + y + s • h) w2)
          (C := B * ‖h‖ ^ 2 * ∏ i : Fin n, ‖u i‖)
          (fun s _ ↦ (hderiv (n + 1) (Fin.cons h u) s).hasDerivWithinAt)
          (fun s hs ↦ by
            have hle := (iteratedFDeriv ℝ (n + 2) (φ : E → ℂ) (x + y + s • h)).le_opNorm w2
            rw [show ∏ i : Fin (n + 2), ‖w2 i‖ = ‖h‖ ^ 2 * ∏ i : Fin n, ‖u i‖ by
              simp [w2, Fin.prod_univ_succ]; ring] at hle
            have hprod_nn : 0 ≤ ‖h‖ ^ 2 * ∏ i : Fin n, ‖u i‖ :=
              mul_nonneg (sq_nonneg _) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
            exact hle.trans (by nlinarith [hB_le s ⟨hs.1, hs.2.trans ht.2⟩]))
          (Set.left_mem_Icc.mpr ht.1) (Set.right_mem_Icc.mpr ht.1)
        simp only [zero_smul, add_zero, sub_zero] at hψ
        have ht1 : ‖t‖ ≤ 1 := by rw [Real.norm_of_nonneg ht.1]; exact ht.2
        exact hψ.trans ((mul_le_mul_of_nonneg_left ht1 (mul_nonneg (mul_nonneg hB_nn (sq_nonneg _))
          (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))).trans_eq (mul_one _)))
      (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
    simp only [one_smul, zero_smul, add_zero, sub_zero] at hmvt
    simpa [c₀, hsymm, sub_right_comm] using hmvt
  calc ‖x‖ ^ k * ‖iteratedFDeriv ℝ n φ (x + y + h) - iteratedFDeriv ℝ n φ (x + y) -
        iteratedFDeriv ℝ n ((∂_{h} φ : 𝓢(E, ℂ)) : E → ℂ) (x + y)‖
      ≤ ‖x‖ ^ k * (B * ‖h‖ ^ 2) := mul_le_mul_of_nonneg_left hnorm_le (by positivity)
    _ ≤ M * ‖h‖ ^ 2 := by nlinarith [sq_nonneg ‖h‖]
    _ = _ := rfl

private def coneSlice (Γ : ProperCone ℝ E) (φ : 𝓢(E, ℂ)) (y : E) : 𝓢(E, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (fun x : E ↦ (coneCutoff Γ x : ℂ)) (schwartzTranslate y φ)

private theorem coneSlice_apply (Γ : ProperCone ℝ E) (φ : 𝓢(E, ℂ)) (y x : E) :
    coneSlice Γ φ y x = (coneCutoff Γ x : ℂ) * φ (x + y) := by
  simpa [coneSlice, schwartzTranslate_apply] using
    SchwartzMap.smulLeftCLM_apply_apply (coneCutoff_complex_hasTemperateGrowth Γ)
      (schwartzTranslate y φ) x

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem exists_seminorm_bound_tempered (S : 𝓢'(E, ℂ)) :
    ∃ (s : Finset (ℕ × ℕ)) (C : ℝ), 0 ≤ C ∧
      ∀ g : 𝓢(E, ℂ), ‖S g‖ ≤ C * (s.sup (schwartzSeminormFamily ℂ E ℂ)) g := by
  obtain ⟨s, C, -, hC⟩ := Seminorm.bound_of_continuous (schwartz_withSeminorms ℂ E ℂ)
    ((normSeminorm ℂ ℂ).comp S.toLinearMap) (continuous_norm.comp S.continuous)
  exact ⟨s, (C : ℝ), C.coe_nonneg, fun g ↦ Seminorm.le_def.mp hC g⟩

private theorem hasFDerivAt_coneSlice_pairing (Γ : ProperCone ℝ E) (S : 𝓢'(E, ℂ)) (φ : 𝓢(E, ℂ))
    (y : E) :
    HasFDerivAt (fun z : E ↦ S (coneSlice Γ φ z))
      (LinearMap.toContinuousLinearMap
        ({ toFun := fun w : E ↦ S (coneSlice Γ (∂_{w} φ : 𝓢(E, ℂ)) y)
           map_add' := fun w₁ w₂ ↦ by
             rw [show coneSlice Γ (∂_{w₁ + w₂} φ : 𝓢(E, ℂ)) y =
               coneSlice Γ (∂_{w₁} φ : 𝓢(E, ℂ)) y + coneSlice Γ (∂_{w₂} φ : 𝓢(E, ℂ)) y by
               ext x; simp [coneSlice_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv, mul_add],
               map_add]
           map_smul' := fun (c : ℝ) w ↦ by
             rw [show coneSlice Γ (∂_{c • w} φ : 𝓢(E, ℂ)) y =
               (c : ℂ) • coneSlice Γ (∂_{w} φ : 𝓢(E, ℂ)) y by
               ext x; simp [coneSlice_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv,
                 Complex.real_smul]; ring, map_smul]
             simp [Complex.real_smul] } : E →ₗ[ℝ] ℂ)) y := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  let S' : 𝓢'(E, ℂ) := ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) 𝓢(E, ℂ) ℂ
    (S.comp (SchwartzMap.smulLeftCLM ℂ (fun x : E ↦ (coneCutoff Γ x : ℂ))))
  obtain ⟨s, CS, hCS, hS'⟩ := exists_seminorm_bound_tempered S'
  let term : ℕ × ℕ → ℝ := fun q ↦ (2 * (2 + ‖y‖)) ^ q.1 *
    (SchwartzMap.seminorm ℂ 0 (q.2 + 2) φ + SchwartzMap.seminorm ℂ q.1 (q.2 + 2) φ)
  refine Asymptotics.IsBigO.trans_isLittleO (g := fun h : E ↦ ‖h‖ ^ 2) ?_ ?_
  · rw [Asymptotics.isBigO_iff]; refine ⟨CS * ∑ p ∈ s, term p, ?_⟩
    filter_upwards [Metric.closedBall_mem_nhds (0 : E) zero_lt_one] with h hh
    have hh1 : ‖h‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hh
    rw [Real.norm_of_nonneg (sq_nonneg ‖h‖)]
    let δh : 𝓢(E, ℂ) :=
      schwartzTranslate (y + h) φ - schwartzTranslate y φ - schwartzTranslate y (∂_{h} φ : 𝓢(E, ℂ))
    change ‖S (coneSlice Γ φ (y + h)) - S (coneSlice Γ φ y) -
      S (coneSlice Γ (∂_{h} φ : 𝓢(E, ℂ)) y)‖ ≤ _
    rw [show S (coneSlice Γ φ (y + h)) - S (coneSlice Γ φ y) -
      S (coneSlice Γ (∂_{h} φ : 𝓢(E, ℂ)) y) = S' δh by
        change _ = S (SchwartzMap.smulLeftCLM ℂ (fun x ↦ (coneCutoff Γ x : ℂ)) δh)
        simp only [coneSlice, δh, map_sub]]
    have hsup : (s.sup (schwartzSeminormFamily ℂ E ℂ)) δh ≤ (∑ p ∈ s, term p) * ‖h‖ ^ 2 :=
      Seminorm.finset_sup_apply_le (by positivity) fun p hp ↦
        (seminorm_translate_taylor_le φ y h hh1 p.1 p.2).trans (mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (f := term) (fun _ _ ↦ by dsimp [term]; positivity) hp)
          (sq_nonneg ‖h‖))
    exact (hS' δh).trans ((mul_le_mul_of_nonneg_left hsup hCS).trans_eq (by ring))
  · rw [Asymptotics.isLittleO_iff]; intro c hc
    filter_upwards [Metric.ball_mem_nhds (0 : E) hc] with h hh
    have hnorm : ‖h‖ < c := by simpa [Metric.mem_ball, dist_zero_right] using hh
    rw [Real.norm_of_nonneg (sq_nonneg ‖h‖)]; nlinarith [norm_nonneg h]

private theorem contDiff_and_iteratedFDeriv_coneSlice_pairing (Γ : ProperCone ℝ E)
    (S : 𝓢'(E, ℂ)) :
    ∀ (m : ℕ) (φ : 𝓢(E, ℂ)), ContDiff ℝ m (fun y : E ↦ S (coneSlice Γ φ y)) ∧
      ∀ (y : E) (v : Fin m → E),
        iteratedFDeriv ℝ m (fun z : E ↦ S (coneSlice Γ φ z)) y v =
          S (coneSlice Γ (schwartzIterDeriv v φ) y) := by
  intro m; induction m with
  | zero =>
    intro φ
    exact ⟨contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun y ↦
      (hasFDerivAt_coneSlice_pairing Γ S φ y).continuousAt), fun _ _ ↦ by
      simp [iteratedFDeriv_zero_apply, schwartzIterDeriv]⟩
  | succ m ih =>
    intro φ
    have hfd : ∀ y w, fderiv ℝ (fun z : E ↦ S (coneSlice Γ φ z)) y w =
        S (coneSlice Γ (∂_{w} φ : 𝓢(E, ℂ)) y) := fun y w ↦ by
      rw [(hasFDerivAt_coneSlice_pairing Γ S φ y).fderiv]; rfl
    have hcont : ContDiff ℝ (m + 1 : ℕ) (fun y : E ↦ S (coneSlice Γ φ y)) := by
      rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_fderiv]
      refine ⟨fun y ↦ (hasFDerivAt_coneSlice_pairing Γ S φ y).differentiableAt,
        fun h ↦ by simp at h, ?_⟩
      let b := stdOrthonormalBasis ℝ E
      have hdecomp : fderiv ℝ (fun z : E ↦ S (coneSlice Γ φ z)) =
          fun y ↦ ∑ i, (innerSL ℝ (b i)).smulRight (S (coneSlice Γ (∂_{b i} φ : 𝓢(E, ℂ)) y)) := by
        ext y w; rw [FunLike.coe_sum, Finset.sum_apply, hfd y w]
        conv_lhs => rw [(b.sum_repr' w).symm]
        rw [← hfd y, map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul, hfd y (b i)]; simp [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
      rw [hdecomp]
      refine ContDiff.sum fun i _ ↦ ?_
      exact (LinearMap.toContinuousLinearMap
        ({ toFun := fun c : ℂ ↦ (innerSL ℝ (b i)).smulRight c
           map_add' := fun _ _ ↦ by ext; simp [smul_add]
           map_smul' := fun _ _ ↦ by ext; simp; ring } : ℂ →ₗ[ℝ] (E →L[ℝ] ℂ))).contDiff.comp
        (ih (∂_{b i} φ : 𝓢(E, ℂ))).1
    refine ⟨hcont, fun y v ↦ ?_⟩
    rw [iteratedFDeriv_succ_apply_left]
    have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ m (fun u ↦ S (coneSlice Γ φ u))) y :=
      (hcont.iteratedFDeriv_right (m := 1) (by norm_cast; omega)).differentiable (by simp) y
    have heval := congrFun (congrArg DFunLike.coe (fderiv_comp y
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin m ↦ E) ℂ (Fin.tail v)).differentiableAt
      hdiff)) (v 0)
    have hfun_eq : ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin m ↦ E) ℂ (Fin.tail v)) ∘
        iteratedFDeriv ℝ m (fun u ↦ S (coneSlice Γ φ u))) =
        fun z ↦ S (coneSlice Γ (schwartzIterDeriv (Fin.tail v) φ) z) :=
      funext fun z ↦ (ih φ).2 z (Fin.tail v)
    rw [hfun_eq, ContinuousLinearMap.comp_apply, ContinuousLinearMap.fderiv] at heval
    simp only [ContinuousMultilinearMap.apply_apply] at heval
    rw [← heval, (hasFDerivAt_coneSlice_pairing Γ S (schwartzIterDeriv (Fin.tail v) φ) y).fderiv]
    rfl

private theorem exists_coneSlice_coercive_seminorm_bound {Γ : ProperCone ℝ E} (hΓ : IsAcuteCone Γ)
    (k p n m : ℕ) :
    ∃ (s : Finset (ℕ × ℕ)) (C : ℝ), 0 ≤ C ∧
      ∀ (φ : 𝓢(E, ℂ)) (y : E) (v : Fin m → E), Metric.infDist y (Γ : Set E) ≤ 1 →
        SchwartzMap.seminorm ℂ p n (coneSlice Γ (schwartzIterDeriv v φ) y) ≤
          C * ((1 + ‖y‖) ^ k)⁻¹ * (∏ j : Fin m, ‖v j‖) *
            (s.sup (schwartzSeminormFamily ℂ E ℂ)) φ := by
  obtain ⟨C₀, hC₀_pos, hcoerc⟩ := acuteCone_coercivity_thickening hΓ
  choose B hB_nn hB_le using coneCutoff_complex_iteratedFDeriv_bdd Γ
  let s : Finset (ℕ × ℕ) :=
    (Finset.range (n + 1)).biUnion fun j ↦ {(0, (n - j) + m), (k + p, (n - j) + m)}
  let C : ℝ := 2 * (4 * (C₀ + 1)) ^ (k + p) * ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * B j
  have hC_nn : 0 ≤ C := mul_nonneg (by positivity)
    (Finset.sum_nonneg fun j _ ↦ mul_nonneg (Nat.cast_nonneg _) (hB_nn j))
  refine ⟨s, C, hC_nn, fun φ y v hy ↦ ?_⟩
  have hpos : 0 < (1 + ‖y‖) ^ k := by positivity
  refine SchwartzMap.seminorm_le_bound ℂ p n _
    (mul_nonneg (mul_nonneg (mul_nonneg hC_nn (by positivity))
      (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)) (apply_nonneg _ _)) fun x ↦ ?_
  rw [show (C * ((1 + ‖y‖) ^ k)⁻¹ * ∏ j, ‖v j‖) * (s.sup (schwartzSeminormFamily ℂ E ℂ)) φ =
      (C * ((∏ j, ‖v j‖) * (s.sup (schwartzSeminormFamily ℂ E ℂ)) φ)) * ((1 + ‖y‖) ^ k)⁻¹ by ring,
    le_mul_inv_iff₀ hpos, mul_comm _ ((1 + ‖y‖) ^ k)]
  by_cases hx : Metric.infDist x (Γ : Set E) ≤ 1
  · rw [show (coneSlice Γ (schwartzIterDeriv v φ) y : E → ℂ) =
        fun z ↦ (coneCutoff Γ z : ℂ) * (schwartzTranslate y (schwartzIterDeriv v φ)) z from
      funext fun z ↦ SchwartzMap.smulLeftCLM_apply_apply
        (coneCutoff_complex_hasTemperateGrowth Γ) _ z]
    have hleib := norm_iteratedFDeriv_mul_le
      (f := fun z : E ↦ (coneCutoff Γ z : ℂ))
      (g := (schwartzTranslate y (schwartzIterDeriv v φ) : E → ℂ))
      (Complex.ofRealCLM.contDiff.comp (coneCutoff_contDiff Γ))
      ((schwartzTranslate y (schwartzIterDeriv v φ)).smooth ⊤) (x := x) (n := n)
      (mod_cast le_top)
    have hxy_pow : (1 + ‖y‖) ^ k * ‖x‖ ^ p ≤
        (4 * (C₀ + 1)) ^ (k + p) * (1 + ‖x + y‖ ^ (k + p)) := by
      have hsum := hcoerc x y hx hy
      have hle1 : (1 + ‖y‖) ^ k * ‖x‖ ^ p ≤ ((C₀ + 1) * (1 + ‖x + y‖)) ^ (k + p) := by
        rw [pow_add]
        exact mul_le_mul (pow_le_pow_left₀ (by positivity)
            (by nlinarith [norm_nonneg x, norm_nonneg (x + y)]) k)
          (pow_le_pow_left₀ (norm_nonneg x) (by nlinarith [norm_nonneg y, norm_nonneg (x + y)]) p)
          (by positivity) (by positivity)
      have h1p := pow_le_const_mul_one_add_pow (a := 1 + ‖x + y‖) (b := ‖x + y‖) (c := 1)
        (by positivity) (norm_nonneg _) zero_le_one (by linarith) (k + p)
      calc (1 + ‖y‖) ^ k * ‖x‖ ^ p ≤ (C₀ + 1) ^ (k + p) * (1 + ‖x + y‖) ^ (k + p) := by
            rwa [← mul_pow]
        _ ≤ (C₀ + 1) ^ (k + p) * ((2 * (1 + 1)) ^ (k + p) * (1 + ‖x + y‖ ^ (k + p))) :=
            mul_le_mul_of_nonneg_left h1p (by positivity)
        _ = (4 * (C₀ + 1)) ^ (k + p) * (1 + ‖x + y‖ ^ (k + p)) := by
            rw [show (2 * (1 + 1) : ℝ) = 4 by norm_num, ← mul_assoc, ← mul_pow, mul_comm (C₀ + 1) 4]
    calc (1 + ‖y‖) ^ k * (‖x‖ ^ p *
          ‖iteratedFDeriv ℝ n (fun z : E ↦ (coneCutoff Γ z : ℂ) *
            schwartzTranslate y (schwartzIterDeriv v φ) z) x‖)
        ≤ ((1 + ‖y‖) ^ k * ‖x‖ ^ p) * ∑ j ∈ Finset.range (n + 1),
            (n.choose j : ℝ) * ‖iteratedFDeriv ℝ j (fun z : E ↦ (coneCutoff Γ z : ℂ)) x‖ *
              ‖iteratedFDeriv ℝ (n - j) (schwartzTranslate y (schwartzIterDeriv v φ)) x‖ := by
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left hleib (by positivity)
      _ ≤ ((4 * (C₀ + 1)) ^ (k + p) * (1 + ‖x + y‖ ^ (k + p))) * ∑ j ∈ Finset.range (n + 1),
            (n.choose j : ℝ) * B j *
              ((∏ r : Fin m, ‖v r‖) * ‖iteratedFDeriv ℝ ((n - j) + m) φ (x + y)‖) := by
          refine mul_le_mul hxy_pow (Finset.sum_le_sum fun j _ ↦ ?_)
            (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
          rw [iteratedFDeriv_schwartzTranslate]
          exact mul_le_mul (mul_le_mul_of_nonneg_left (hB_le j x) (Nat.cast_nonneg _))
            (norm_iteratedFDeriv_schwartzIterDeriv_le v φ (n - j) (x + y))
            (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (hB_nn j))
      _ = (4 * (C₀ + 1)) ^ (k + p) * (∏ r : Fin m, ‖v r‖) * ∑ j ∈ Finset.range (n + 1),
            (n.choose j : ℝ) * B j *
              (‖iteratedFDeriv ℝ ((n - j) + m) φ (x + y)‖ +
                ‖x + y‖ ^ (k + p) * ‖iteratedFDeriv ℝ ((n - j) + m) φ (x + y)‖) := by
          rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ (4 * (C₀ + 1)) ^ (k + p) * (∏ r : Fin m, ‖v r‖) * ∑ j ∈ Finset.range (n + 1),
            (n.choose j : ℝ) * B j * (2 * (s.sup (schwartzSeminormFamily ℂ E ℂ)) φ) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj ↦ ?_)
            (mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))
          have hmem0 : (0, (n - j) + m) ∈ s := Finset.mem_biUnion.mpr ⟨j, hj, by simp⟩
          have hmemkp : (k + p, (n - j) + m) ∈ s := Finset.mem_biUnion.mpr ⟨j, hj, by simp⟩
          have h0 : ‖iteratedFDeriv ℝ ((n - j) + m) φ (x + y)‖ ≤
              (s.sup (schwartzSeminormFamily ℂ E ℂ)) φ :=
            (by simpa using SchwartzMap.le_seminorm ℂ 0 ((n - j) + m) φ (x + y) :
              _ ≤ SchwartzMap.seminorm ℂ 0 ((n - j) + m) φ).trans
              (Seminorm.le_def.mp (Finset.le_sup (f := schwartzSeminormFamily ℂ E ℂ) hmem0) φ)
          have hkp : ‖x + y‖ ^ (k + p) * ‖iteratedFDeriv ℝ ((n - j) + m) φ (x + y)‖ ≤
              (s.sup (schwartzSeminormFamily ℂ E ℂ)) φ :=
            (SchwartzMap.le_seminorm ℂ (k + p) ((n - j) + m) φ (x + y)).trans
              (Seminorm.le_def.mp (Finset.le_sup (f := schwartzSeminormFamily ℂ E ℂ) hmemkp) φ)
          exact mul_le_mul_of_nonneg_left (by linarith)
            (mul_nonneg (Nat.cast_nonneg _) (hB_nn j))
      _ = C * ((∏ r : Fin m, ‖v r‖) * (s.sup (schwartzSeminormFamily ℂ E ℂ)) φ) := by
          rw [← Finset.sum_mul]; dsimp [C]; ring
  · have hev : (coneSlice Γ (schwartzIterDeriv v φ) y : E → ℂ) =ᶠ[𝓝 x] 0 := by
      filter_upwards [(isOpen_lt continuous_const
        (Metric.continuous_infDist_pt (Γ : Set E))).mem_nhds (lt_of_not_ge hx)] with z hz
      rw [coneSlice_apply, coneCutoff_eq_zero_of_one_lt_infDist Γ hz]; simp
    have hz0 : iteratedFDeriv ℝ n (coneSlice Γ (schwartzIterDeriv v φ) y : E → ℂ) x = 0 :=
      (hev.iteratedFDeriv ℝ n).eq_of_nhds.trans (by cases n <;> simp)
    rw [hz0, norm_zero, mul_zero, mul_zero]
    exact mul_nonneg hC_nn (mul_nonneg (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
      (apply_nonneg _ _))

private theorem exists_coneConvRight_seminorm_bound {Γ : ProperCone ℝ E} (hΓ : IsAcuteCone Γ)
    (S : 𝓢'(E, ℂ)) (k m : ℕ) :
    ∃ (s : Finset (ℕ × ℕ)) (C : ℝ), 0 ≤ C ∧
      ∀ (φ : 𝓢(E, ℂ)) (y : E),
        ‖y‖ ^ k * ‖iteratedFDeriv ℝ m
          (fun z : E ↦ (coneCutoff Γ z : ℂ) * S (coneSlice Γ φ z)) y‖ ≤
          C * (s.sup (schwartzSeminormFamily ℂ E ℂ)) φ := by
  obtain ⟨sS, CS, hCS, hS⟩ := exists_seminorm_bound_tempered S
  choose B hB_nn hB_le using coneCutoff_complex_iteratedFDeriv_bdd Γ
  let s_pair : ℕ → ℕ × ℕ → Finset (ℕ × ℕ) := fun j p ↦
    (exists_coneSlice_coercive_seminorm_bound hΓ k p.1 p.2 (m - j)).choose
  let C_pair : ℕ → ℕ × ℕ → ℝ := fun j p ↦
    (exists_coneSlice_coercive_seminorm_bound hΓ k p.1 p.2 (m - j)).choose_spec.choose
  let s : Finset (ℕ × ℕ) := (Finset.range (m + 1)).biUnion fun j ↦ sS.biUnion fun p ↦ s_pair j p
  let C : ℝ := ∑ j ∈ Finset.range (m + 1),
    (m.choose j : ℝ) * B j * (CS * ∑ p ∈ sS, C_pair j p)
  have hC_pair_nn : ∀ j p, 0 ≤ C_pair j p := fun j p ↦
    (exists_coneSlice_coercive_seminorm_bound hΓ k p.1 p.2 (m - j)).choose_spec.choose_spec.1
  have hC_nn : 0 ≤ C := Finset.sum_nonneg fun j _ ↦ mul_nonneg
    (mul_nonneg (Nat.cast_nonneg _) (hB_nn j))
    (mul_nonneg hCS (Finset.sum_nonneg fun p _ ↦ hC_pair_nn j p))
  refine ⟨s, C, hC_nn, fun φ y ↦ ?_⟩
  by_cases hy : Metric.infDist y (Γ : Set E) ≤ 1
  · have hleib := norm_iteratedFDeriv_mul_le
      (f := fun z : E ↦ (coneCutoff Γ z : ℂ)) (g := fun z : E ↦ S (coneSlice Γ φ z))
      (Complex.ofRealCLM.contDiff.comp (coneCutoff_contDiff Γ))
      (contDiff_infty.mpr fun r ↦ (contDiff_and_iteratedFDeriv_coneSlice_pairing Γ S r φ).1)
      (x := y) (n := m) (mod_cast le_top)
    have hpos : 0 < (1 + ‖y‖) ^ k := by positivity
    have hinner : ∀ j ∈ Finset.range (m + 1),
        ‖y‖ ^ k * ‖iteratedFDeriv ℝ (m - j) (fun z : E ↦ S (coneSlice Γ φ z)) y‖ ≤
          (CS * ∑ p ∈ sS, C_pair j p) * (s.sup (schwartzSeminormFamily ℂ E ℂ)) φ := fun j hj ↦ by
      have hderiv_le : ‖iteratedFDeriv ℝ (m - j) (fun z : E ↦ S (coneSlice Γ φ z)) y‖ ≤
          (CS * ∑ p ∈ sS, C_pair j p) * ((1 + ‖y‖) ^ k)⁻¹ *
            (s.sup (schwartzSeminormFamily ℂ E ℂ)) φ := by
        refine ContinuousMultilinearMap.opNorm_le_bound
          (mul_nonneg (mul_nonneg (mul_nonneg hCS (Finset.sum_nonneg fun p _ ↦ hC_pair_nn j p))
            (by positivity)) (apply_nonneg _ _)) fun v ↦ ?_
        rw [(contDiff_and_iteratedFDeriv_coneSlice_pairing Γ S (m - j) φ).2 y v]
        have hsup_le : (sS.sup (schwartzSeminormFamily ℂ E ℂ))
            (coneSlice Γ (schwartzIterDeriv v φ) y) ≤
            (∑ p ∈ sS, C_pair j p) * ((1 + ‖y‖) ^ k)⁻¹ * (∏ r : Fin (m - j), ‖v r‖) *
              (s.sup (schwartzSeminormFamily ℂ E ℂ)) φ := by
          refine Seminorm.finset_sup_apply_le (mul_nonneg (mul_nonneg
            (mul_nonneg (Finset.sum_nonneg fun q _ ↦ hC_pair_nn j q) (by positivity))
            (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)) (apply_nonneg _ _)) fun p hp ↦ ?_
          have hsub : s_pair j p ⊆ s := fun q hq ↦
            Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_biUnion.mpr ⟨p, hp, hq⟩⟩
          exact ((exists_coneSlice_coercive_seminorm_bound hΓ k p.1 p.2
            (m - j)).choose_spec.choose_spec.2 φ y v hy).trans (mul_le_mul
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (Finset.single_le_sum (fun q _ ↦ hC_pair_nn j q) hp) (by positivity))
              (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))
            (Seminorm.le_def.mp (Finset.sup_mono hsub) φ)
            (apply_nonneg _ _) (mul_nonneg (mul_nonneg (Finset.sum_nonneg fun q _ ↦ hC_pair_nn j q)
              (by positivity)) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)))
        exact (hS _).trans ((mul_le_mul_of_nonneg_left hsup_le hCS).trans_eq (by ring))
      calc ‖y‖ ^ k * ‖iteratedFDeriv ℝ (m - j) (fun z : E ↦ S (coneSlice Γ φ z)) y‖
          ≤ (1 + ‖y‖) ^ k * ((CS * ∑ p ∈ sS, C_pair j p) * ((1 + ‖y‖) ^ k)⁻¹ *
              (s.sup (schwartzSeminormFamily ℂ E ℂ)) φ) :=
            mul_le_mul (pow_le_pow_left₀ (norm_nonneg y) (by linarith) k) hderiv_le
              (norm_nonneg _) (by positivity)
        _ = (CS * ∑ p ∈ sS, C_pair j p) * (s.sup (schwartzSeminormFamily ℂ E ℂ)) φ := by
            field_simp [hpos.ne']
    calc ‖y‖ ^ k * ‖iteratedFDeriv ℝ m
            (fun z : E ↦ (coneCutoff Γ z : ℂ) * S (coneSlice Γ φ z)) y‖
        ≤ ∑ j ∈ Finset.range (m + 1),
            (m.choose j : ℝ) * ‖iteratedFDeriv ℝ j (fun z : E ↦ (coneCutoff Γ z : ℂ)) y‖ *
              (‖y‖ ^ k * ‖iteratedFDeriv ℝ (m - j) (fun z : E ↦ S (coneSlice Γ φ z)) y‖) := by
          refine (mul_le_mul_of_nonneg_left hleib (by positivity)).trans_eq ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * B j *
            ((CS * ∑ p ∈ sS, C_pair j p) * (s.sup (schwartzSeminormFamily ℂ E ℂ)) φ) :=
          Finset.sum_le_sum fun j hj ↦
            mul_le_mul (mul_le_mul_of_nonneg_left (hB_le j y) (Nat.cast_nonneg _))
              (hinner j hj) (by positivity) (mul_nonneg (Nat.cast_nonneg _) (hB_nn j))
      _ = C * (s.sup (schwartzSeminormFamily ℂ E ℂ)) φ := by
          dsimp [C]; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
  · have hev : (fun z : E ↦ (coneCutoff Γ z : ℂ) * S (coneSlice Γ φ z)) =ᶠ[𝓝 y] 0 := by
      filter_upwards [(isOpen_lt continuous_const
        (Metric.continuous_infDist_pt (Γ : Set E))).mem_nhds (lt_of_not_ge hy)] with z hz
      simp [coneCutoff_eq_zero_of_one_lt_infDist Γ hz]
    have hz0 : iteratedFDeriv ℝ m
        (fun z : E ↦ (coneCutoff Γ z : ℂ) * S (coneSlice Γ φ z)) y = 0 :=
      (hev.iteratedFDeriv ℝ m).eq_of_nhds.trans (by cases m <;> simp)
    rw [hz0, norm_zero, mul_zero]
    exact mul_nonneg hC_nn (apply_nonneg _ _)

/-- Continuous linear map `φ ↦ (y ↦ ψ_Γ(y) S(x ↦ ψ_Γ(x) φ(x + y)))` on `𝓢(E, ℂ)`. -/
def coneConvRightCLM {Γ : ProperCone ℝ E} (hΓ : IsAcuteCone Γ) (S : 𝓢'(E, ℂ)) :
    𝓢(E, ℂ) →L[ℂ] 𝓢(E, ℂ) :=
  let L : 𝓢(E, ℂ) →ₗ[ℂ] 𝓢(E, ℂ) :=
    { toFun := fun φ ↦
        { toFun := fun y ↦ (coneCutoff Γ y : ℂ) * S (coneSlice Γ φ y)
          smooth' := (Complex.ofRealCLM.contDiff.comp (coneCutoff_contDiff Γ)).mul
            (contDiff_infty.mpr fun m ↦ (contDiff_and_iteratedFDeriv_coneSlice_pairing Γ S m φ).1)
          decay' := fun k m ↦ by
            obtain ⟨s, C, -, hC⟩ := exists_coneConvRight_seminorm_bound hΓ S k m
            exact ⟨C * (s.sup (schwartzSeminormFamily ℂ E ℂ)) φ, fun y ↦ hC φ y⟩ }
      map_add' := fun φ ψ ↦ by
        ext y
        have h : coneSlice Γ (φ + ψ) y = coneSlice Γ φ y + coneSlice Γ ψ y := by
          ext x; simp [coneSlice_apply, mul_add]
        change (coneCutoff Γ y : ℂ) * S (coneSlice Γ (φ + ψ) y) =
          (coneCutoff Γ y : ℂ) * S (coneSlice Γ φ y) + (coneCutoff Γ y : ℂ) * S (coneSlice Γ ψ y)
        rw [h, map_add, mul_add]
      map_smul' := fun c φ ↦ by
        ext y
        have h : coneSlice Γ (c • φ) y = c • coneSlice Γ φ y := by
          ext x; simp [coneSlice_apply]; ring
        change (coneCutoff Γ y : ℂ) * S (coneSlice Γ (c • φ) y) =
          c * ((coneCutoff Γ y : ℂ) * S (coneSlice Γ φ y))
        rw [h, map_smul, smul_eq_mul]; ring }
  ⟨L, WithSeminorms.continuous_of_isBounded (schwartz_withSeminorms ℂ E ℂ)
    (schwartz_withSeminorms ℂ E ℂ) L fun ⟨k, m⟩ ↦ by
      obtain ⟨s, C, hC_nn, hC⟩ := exists_coneConvRight_seminorm_bound hΓ S k m
      exact ⟨s, ⟨C, hC_nn⟩, fun φ ↦ SchwartzMap.seminorm_le_bound ℂ k m _
        (mul_nonneg hC_nn (apply_nonneg _ _)) fun y ↦ hC φ y⟩⟩

private theorem coneConvRightCLM_apply {Γ : ProperCone ℝ E} (hΓ : IsAcuteCone Γ) (S : 𝓢'(E, ℂ))
    (φ : 𝓢(E, ℂ)) (y : E) :
    coneConvRightCLM hΓ S φ y = (coneCutoff Γ y : ℂ) * S (coneSlice Γ φ y) := rfl

/-- **Vladimirov acute-cone tempered convolution** (`Remark \ref{rem:FourierProduct}`(a)):
`⟨S * T, φ⟩ = T (y ↦ ψ_Γ(y) S(x ↦ ψ_Γ(x) φ(x + y)))`. -/
def coneTemperedConv {Γ : ProperCone ℝ E} (hΓ : IsAcuteCone Γ) (S T : 𝓢'(E, ℂ)) : 𝓢'(E, ℂ) :=
  ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) 𝓢(E, ℂ) ℂ
    (T.comp (coneConvRightCLM hΓ S))

@[simp]
theorem coneTemperedConv_apply {Γ : ProperCone ℝ E} (hΓ : IsAcuteCone Γ) (S T : 𝓢'(E, ℂ))
    (φ : 𝓢(E, ℂ)) :
    coneTemperedConv hΓ S T φ = T (coneConvRightCLM hΓ S φ) := by
  dsimp [coneTemperedConv]; rfl

/-- **Acute-cone Fourier product** on `𝒮'_Γ(E)` (`Remark \ref{rem:FourierProduct}`(a)):
`u · v = 𝓕⁻¹ (𝓕 u * 𝓕 v)`. -/
def coneTemperedFourierProduct {Γ : ProperCone ℝ E} (hΓ : IsAcuteCone Γ)
    (u v : 𝓢'(E, ℂ)) : 𝓢'(E, ℂ) :=
  FourierTransform.fourierInv (coneTemperedConv hΓ (FourierTransform.fourier u)
    (FourierTransform.fourier v))

theorem coneTemperedFourierProduct_def {Γ : ProperCone ℝ E} (hΓ : IsAcuteCone Γ)
    (u v : 𝓢'(E, ℂ)) :
    coneTemperedFourierProduct hΓ u v =
      FourierTransform.fourierInv (coneTemperedConv hΓ (FourierTransform.fourier u)
        (FourierTransform.fourier v)) := by
  dsimp [coneTemperedFourierProduct]

/-! #### Algebraic, support, continuity, and compatibility properties of `coneTemperedConv` -/

omit [MeasurableSpace E] [BorelSpace E] in
/-- Fubini symmetry of `S` and `T` on any compactly supported real test function on `E × E`. -/
private theorem tempered_fubini_compact (S T : 𝓢'(E, ℂ)) (Φ : 𝓓((⊤ : Opens (E × E)), ℝ)) :
    let S' := TemperedDistribution.toDistribution (⊤ : Opens E) S
    let T' := TemperedDistribution.toDistribution (⊤ : Opens E) T
    let sw : (E × E) ≃L[ℝ] (E × E) := ContinuousLinearEquiv.prodComm ℝ E E
    S (TestFunction.toSchwartzMapCLM ℝ
        (T'.partialPairing (Ω := (⊤ : Opens E)) (by simp) Φ)) =
      T (TestFunction.toSchwartzMapCLM ℝ (S'.partialPairing (Ω := (⊤ : Opens E)) (by simp)
        (sw.transportTestFunction (Ω := (⊤ : Opens (E × E))) (mapsTo_univ _ _) Φ))) := by
  intro S' T' sw
  have htop : ((⊤ : Opens (E × E)) : Set (E × E)) =
      ((⊤ : Opens E) : Set E) ×ˢ ((⊤ : Opens E) : Set E) := by simp
  have hmap : Set.MapsTo sw ((⊤ : Opens (E × E)) : Set (E × E))
      ((⊤ : Opens (E × E)) : Set (E × E)) := mapsTo_univ _ _
  have heq : S'.tensorProduct T' htop.subset =
      Distribution.transportCLM sw hmap (T'.tensorProduct S' htop.subset) := by
    refine Distribution.tensorProduct_eq S' T' htop fun φ ψ ↦ ?_
    rw [Distribution.transportCLM_apply]
    have hsw : sw.transportTestFunction (Ω := (⊤ : Opens (E × E))) hmap
        (TestFunction.prodSMulCLM ψ htop.symm.subset φ) =
        TestFunction.prodSMulCLM φ htop.symm.subset ψ := by
      ext ⟨y, x⟩
      rw [ContinuousLinearEquiv.transportTestFunction_apply]
      simp [sw, TestFunction.prodSMulCLM_apply, mul_comm]
    rw [hsw, Distribution.tensorProduct_prodSMulCLM, mul_comm]
  have hΦ := congrFun (congrArg DFunLike.coe heq) Φ
  rw [Distribution.tensorProduct_apply, Distribution.transportCLM_apply,
    Distribution.tensorProduct_apply] at hΦ
  dsimp only [S', T'] at hΦ
  rw [Distribution.complexPairing_toDistribution, Distribution.complexPairing_toDistribution] at hΦ
  exact hΦ

omit [MeasurableSpace E] [BorelSpace E] in
private theorem tempered_fubini_compact_complex (S T : 𝓢'(E, ℂ)) {G : E × E → ℂ}
    (hGs : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    {fL fR : 𝓢(E, ℂ)} {gL gR : E → 𝓢(E, ℂ)}
    (hgL : ∀ y x, gL y x = G (y, x)) (hgR : ∀ x y, gR x y = G (y, x))
    (hfL : ∀ y : E, fL y = T (gL y)) (hfR : ∀ x : E, fR x = S (gR x)) :
    S fL = T fR := by
  let sw : (E × E) ≃L[ℝ] (E × E) := ContinuousLinearEquiv.prodComm ℝ E E
  have hmap : Set.MapsTo sw ((⊤ : Opens (E × E)) : Set (E × E))
      ((⊤ : Opens (E × E)) : Set (E × E)) := mapsTo_univ _ _
  let GRe : 𝓓((⊤ : Opens (E × E)), ℝ) :=
    ⟨Complex.reCLM ∘ G, Complex.reCLM.contDiff.comp hGs,
      hGc.comp_left Complex.zero_re, fun _ _ ↦ trivial⟩
  let GIm : 𝓓((⊤ : Opens (E × E)), ℝ) :=
    ⟨Complex.imCLM ∘ G, Complex.imCLM.contDiff.comp hGs,
      hGc.comp_left Complex.zero_im, fun _ _ ↦ trivial⟩
  have hdecomp : ∀ (U : 𝓢'(E, ℂ)) (f : 𝓢(E, ℂ)) (g : E → 𝓢(E, ℂ))
      (FRe FIm : 𝓓((⊤ : Opens (E × E)), ℝ)),
      (∀ y, f y = U (g y)) → (∀ y x, g y x = (FRe (y, x) : ℂ) + Complex.I * (FIm (y, x) : ℂ)) →
      f = TestFunction.toSchwartzMapCLM ℝ
          ((TemperedDistribution.toDistribution (⊤ : Opens E) U).partialPairing
            (Ω := (⊤ : Opens E)) (by simp) FRe) +
        Complex.I • TestFunction.toSchwartzMapCLM ℝ
          ((TemperedDistribution.toDistribution (⊤ : Opens E) U).partialPairing
            (Ω := (⊤ : Opens E)) (by simp) FIm) := by
    intro U f g FRe FIm hf hg; ext y
    rw [hf y, add_apply, smul_apply, TestFunction.toSchwartzMapCLM_apply,
      TestFunction.toSchwartzMapCLM_apply, Distribution.partialPairing_apply,
      Distribution.partialPairing_apply, TemperedDistribution.toDistribution_apply,
      TemperedDistribution.toDistribution_apply, ← map_smul, ← map_add]
    congr 1; ext x
    simp [hg y x]
  have hL := hdecomp T fL gL GRe GIm hfL fun y x ↦ by
    rw [hgL y x, mul_comm Complex.I]; exact (Complex.re_add_im _).symm
  have hR := hdecomp S fR gR (sw.transportTestFunction (Ω := ⊤) hmap GRe)
    (sw.transportTestFunction (Ω := ⊤) hmap GIm) hfR fun x y ↦ by
      rw [hgR x y, ContinuousLinearEquiv.transportTestFunction_apply,
        ContinuousLinearEquiv.transportTestFunction_apply, mul_comm Complex.I]
      exact (Complex.re_add_im _).symm
  rw [hL, hR, map_add, map_smul, map_add, map_smul,
    tempered_fubini_compact S T GRe, tempered_fubini_compact S T GIm]

private theorem hasCompactSupport_coneProd {Γ : ProperCone ℝ E} (hΓ : IsAcuteCone Γ)
    {φ : E → ℝ} (hφc : HasCompactSupport φ) :
    HasCompactSupport (fun p : E × E ↦
      (coneCutoff Γ p.1 : ℂ) * ((coneCutoff Γ p.2 : ℂ) * (φ (p.1 + p.2) : ℂ))) := by
  obtain ⟨C₀, hC₀, hcoerc⟩ := acuteCone_coercivity_thickening hΓ
  obtain ⟨R, hR⟩ := hφc.isBounded.subset_closedBall (0 : E)
  let M : ℝ := C₀ * (1 + max R 0)
  refine HasCompactSupport.of_support_subset_isCompact
    ((isCompact_closedBall (0 : E) M).prod (isCompact_closedBall (0 : E) M)) fun ⟨x, y⟩ hne ↦ ?_
  have hx1 : Metric.infDist x (Γ : Set E) ≤ 1 := by
    by_contra h; exact hne (by simp [coneCutoff_eq_zero_of_one_lt_infDist Γ (lt_of_not_ge h)])
  have hy1 : Metric.infDist y (Γ : Set E) ≤ 1 := by
    by_contra h; exact hne (by simp [coneCutoff_eq_zero_of_one_lt_infDist Γ (lt_of_not_ge h)])
  have hxy : ‖x + y‖ ≤ max R 0 := by
    have hd := hR (subset_tsupport φ (fun (h0 : φ (x + y) = 0) ↦ hne (by simp [h0])))
    rw [Metric.mem_closedBall, dist_zero_right] at hd; exact hd.trans (le_max_left R 0)
  have hsum : ‖x‖ + ‖y‖ ≤ M := (hcoerc x y hx1 hy1).trans (by dsimp [M]; nlinarith)
  exact ⟨by rw [Metric.mem_closedBall, dist_zero_right]; linarith [norm_nonneg y],
    by rw [Metric.mem_closedBall, dist_zero_right]; linarith [norm_nonneg x]⟩

/-- **Commutativity** of `coneTemperedConv` for all `S, T ∈ 𝓢'(E, ℂ)`. -/
theorem coneTemperedConv_comm {Γ : ProperCone ℝ E} (hΓ : IsAcuteCone Γ) (S T : 𝓢'(E, ℂ)) :
    coneTemperedConv hΓ S T = coneTemperedConv hΓ T S := by
  refine TemperedDistribution.ext_real fun φ hφc ↦ ?_
  let φC : 𝓢(E, ℂ) := φ.postcompCLM Complex.ofRealCLM
  have hGs : ContDiff ℝ ∞ (fun p : E × E ↦
      (coneCutoff Γ p.1 : ℂ) * ((coneCutoff Γ p.2 : ℂ) * (φ (p.1 + p.2) : ℂ))) :=
    ((Complex.ofRealCLM.contDiff.comp (coneCutoff_contDiff Γ)).comp contDiff_fst).mul
      (((Complex.ofRealCLM.contDiff.comp (coneCutoff_contDiff Γ)).comp contDiff_snd).mul
        ((Complex.ofRealCLM.contDiff.comp (φ.smooth ⊤)).comp (contDiff_fst.add contDiff_snd)))
  rw [coneTemperedConv_apply, coneTemperedConv_apply]
  refine tempered_fubini_compact_complex T S hGs (hasCompactSupport_coneProd hΓ hφc)
    (gL := fun y ↦ (coneCutoff Γ y : ℂ) • coneSlice Γ φC y)
    (gR := fun x ↦ (coneCutoff Γ x : ℂ) • coneSlice Γ φC x)
    (fun y x ↦ by simp [coneSlice_apply, φC, add_comm x y])
    (fun x y ↦ by simp only [smul_apply, coneSlice_apply, φC, SchwartzMap.postcompCLM_apply,
      Complex.ofRealCLM_apply, smul_eq_mul]; ring)
    (fun y ↦ by rw [coneConvRightCLM_apply, map_smul, smul_eq_mul])
    (fun x ↦ by rw [coneConvRightCLM_apply, map_smul, smul_eq_mul])

/-- Support preservation: if `dsupport S ⊆ Γ` and `dsupport T ⊆ Γ`, then
`dsupport (coneTemperedConv hΓ S T) ⊆ Γ`. -/
theorem dsupport_coneTemperedConv_subset {Γ : ProperCone ℝ E} (hΓ : IsAcuteCone Γ)
    {S T : 𝓢'(E, ℂ)}
    (hS : Distribution.dsupport S ⊆ (Γ : Set E))
    (hT : Distribution.dsupport T ⊆ (Γ : Set E)) :
    Distribution.dsupport (coneTemperedConv hΓ S T) ⊆ (Γ : Set E) := by
  rw [← Set.disjoint_compl_left_iff_subset,
    ← tempered_isVanishingOn_iff_disjoint_dsupport _ Γ.isClosed.isOpen_compl,
    tempered_isVanishingOn_iff_toDistribution]
  intro φ hφ
  rw [TemperedDistribution.toDistribution_apply, coneTemperedConv_apply]
  change T (coneConvRightCLM hΓ S (toSchwartzComplex φ)) = 0
  rcases (tsupport (φ : E → ℝ)).eq_empty_or_nonempty with hempty | hne
  · have hφ0 : toSchwartzComplex φ = 0 := by
      ext x
      simp [image_eq_zero_of_notMem_tsupport (by rw [hempty]; exact Set.notMem_empty x)]
    rw [hφ0, map_zero, map_zero]
  · obtain ⟨z₀, hz₀, hmin⟩ := φ.hasCompactSupport.exists_isMinOn hne
      (Metric.continuous_infDist_pt (Γ : Set E)).continuousOn
    have hΓne : ((Γ : Set E)).Nonempty := ⟨0, Γ.zero_mem⟩
    set δ := Metric.infDist z₀ (Γ : Set E)
    have hδ_pos : 0 < δ := (Metric.infDist_pos_iff_notMem_closure (x := z₀) hΓne).mp
      (by rw [Γ.isClosed.closure_eq]; exact hφ hz₀)
    have hopen : IsOpen {z : E | Metric.infDist z (Γ : Set E) < δ / 2} :=
      isOpen_lt (Metric.continuous_infDist_pt (Γ : Set E)) continuous_const
    refine tempered_apply_eq_zero_of_disjoint_dsupport
      (Set.disjoint_left.mpr fun y hy_supp hyT ↦ (notMem_tsupport_iff_eventuallyEq.mpr ?_) hy_supp)
    filter_upwards [hopen.mem_nhds (show Metric.infDist y (Γ : Set E) < δ / 2 by
      rw [Metric.infDist_zero_of_mem (hT hyT)]; positivity)] with w hw
    rw [coneConvRightCLM_apply]
    have hSw : S (coneSlice Γ (toSchwartzComplex φ) w) = 0 := by
      refine tempered_apply_eq_zero_of_disjoint_dsupport
        (Set.disjoint_left.mpr fun x hx_supp hxS ↦
          (notMem_tsupport_iff_eventuallyEq.mpr ?_) hx_supp)
      filter_upwards [hopen.mem_nhds (show Metric.infDist x (Γ : Set E) < δ / 2 by
        rw [Metric.infDist_zero_of_mem (hS hxS)]; positivity)] with u hu
      rw [coneSlice_apply, toSchwartzComplex_apply]
      have hnot : u + w ∉ tsupport (φ : E → ℝ) := fun hmem ↦ by
        obtain ⟨u', hu', huu'⟩ := Metric.exists_mem_closure_infDist_eq_dist hΓne u
        obtain ⟨w', hw', hww'⟩ := Metric.exists_mem_closure_infDist_eq_dist hΓne w
        rw [Γ.isClosed.closure_eq] at hu' hw'
        have htri : dist (u + w) (u' + w') ≤ dist u u' + dist w w' := by
          simpa [dist_eq_norm, add_sub_add_comm] using norm_add_le (u - u') (w - w')
        have hge : δ ≤ Metric.infDist (u + w) (Γ : Set E) := hmin hmem
        have hle : Metric.infDist (u + w) (Γ : Set E) ≤ dist (u + w) (u' + w') :=
          Metric.infDist_le_dist_of_mem (Γ.add_mem hu' hw')
        linarith [show dist u u' < δ / 2 by rw [← huu']; exact hu,
          show dist w w' < δ / 2 by rw [← hww']; exact hw]
      simp [image_eq_zero_of_notMem_tsupport hnot]
    rw [hSw, mul_zero]; rfl

/-- **Associativity** of `coneTemperedConv` on distributions supported in `Γ`. -/
theorem coneTemperedConv_assoc {Γ : ProperCone ℝ E} (hΓ : IsAcuteCone Γ)
    {R S T : 𝓢'(E, ℂ)}
    (hR : Distribution.dsupport R ⊆ (Γ : Set E))
    (hS : Distribution.dsupport S ⊆ (Γ : Set E))
    (hT : Distribution.dsupport T ⊆ (Γ : Set E)) :
    coneTemperedConv hΓ (coneTemperedConv hΓ R S) T =
      coneTemperedConv hΓ R (coneTemperedConv hΓ S T) := by
  refine TemperedDistribution.ext_real fun φ hφc ↦ ?_
  have hΓne : ((Γ : Set E)).Nonempty := ⟨0, Γ.zero_mem⟩
  let φC : 𝓢(E, ℂ) := φ.postcompCLM Complex.ofRealCLM
  have hstep : ∀ (A B : 𝓢'(E, ℂ)),
      Distribution.dsupport A ⊆ (Γ : Set E) → Distribution.dsupport B ⊆ (Γ : Set E) →
      ∀ z : E, coneConvRightCLM hΓ (coneTemperedConv hΓ A B) φC z =
        (coneCutoff Γ z : ℂ) * B (coneConvRightCLM hΓ A (schwartzTranslate z φC)) := by
    intro A B hA hB z
    rw [coneConvRightCLM_apply, coneTemperedConv_apply]; congr 1
    have hopen : IsOpen {y : E | Metric.infDist y (Γ : Set E) < 1 / 4} :=
      isOpen_lt (Metric.continuous_infDist_pt (Γ : Set E)) continuous_const
    have hnhds : ∀ {U : 𝓢'(E, ℂ)}, Distribution.dsupport U ⊆ (Γ : Set E) →
        {y : E | Metric.infDist y (Γ : Set E) < 1 / 4} ∈ 𝓝ˢ (Distribution.dsupport U) := fun hU ↦
      hopen.mem_nhdsSet.mpr fun y hy ↦ by
        change Metric.infDist y (Γ : Set E) < 1 / 4
        rw [Metric.infDist_zero_of_mem (hU hy)]; norm_num
    refine tempered_apply_eq_apply_of_eventuallyEq
      (Filter.eventually_iff_exists_mem.mpr ⟨_, hnhds hB, fun y hy ↦ ?_⟩)
    simp only [coneConvRightCLM_apply]; congr 1
    refine tempered_apply_eq_apply_of_eventuallyEq
      (Filter.eventually_iff_exists_mem.mpr ⟨_, hnhds hA, fun x hx ↦ ?_⟩)
    simp only [coneSlice_apply, schwartzTranslate_apply, add_assoc]
    obtain ⟨x', hx', hxx'⟩ := Metric.exists_mem_closure_infDist_eq_dist hΓne x
    obtain ⟨y', hy', hyy'⟩ := Metric.exists_mem_closure_infDist_eq_dist hΓne y
    rw [Γ.isClosed.closure_eq] at hx' hy'
    have hxy_lt : Metric.infDist (x + y) (Γ : Set E) < 1 / 2 := by
      have htri : dist (x + y) (x' + y') ≤ dist x x' + dist y y' := by
        simpa [dist_eq_norm, add_sub_add_comm] using norm_add_le (x - x') (y - y')
      have hle : Metric.infDist (x + y) (Γ : Set E) ≤ dist (x + y) (x' + y') :=
        Metric.infDist_le_dist_of_mem (Γ.add_mem hx' hy')
      linarith [show dist x x' < 1 / 4 by rw [← hxx']; exact hx,
        show dist y y' < 1 / 4 by rw [← hyy']; exact hy]
    rw [coneCutoff_eq_one_of_infDist_lt Γ hxy_lt]; simp
  let G : E × E → ℂ := fun p ↦
    (coneCutoff Γ p.1 : ℂ) * ((coneCutoff Γ p.2 : ℂ) * S (coneSlice Γ φC (p.1 + p.2)))
  have hGs : ContDiff ℝ ∞ G :=
    ((Complex.ofRealCLM.contDiff.comp (coneCutoff_contDiff Γ)).comp contDiff_fst).mul
      (((Complex.ofRealCLM.contDiff.comp (coneCutoff_contDiff Γ)).comp contDiff_snd).mul
        ((contDiff_infty.mpr fun m ↦
          (contDiff_and_iteratedFDeriv_coneSlice_pairing Γ S m φC).1).comp
          (contDiff_fst.add contDiff_snd)))
  have hGc : HasCompactSupport G := by
    obtain ⟨R₀, hR₀⟩ := hφc.isBounded.subset_closedBall (0 : E)
    obtain ⟨c, hc, hco⟩ := acuteCone_coercivity hΓ
    let M : ℝ := (4 + 3 * c + max R₀ 0) / min (c * c) c + 2
    refine HasCompactSupport.of_support_subset_isCompact
      ((isCompact_closedBall (0 : E) M).prod (isCompact_closedBall (0 : E) M)) fun ⟨x, z⟩ hne ↦ ?_
    have hinf : ∀ w, coneCutoff Γ w ≠ 0 → Metric.infDist w (Γ : Set E) ≤ 1 := fun w hw ↦ by
      by_contra h; exact hw (coneCutoff_eq_zero_of_one_lt_infDist Γ (lt_of_not_ge h))
    have hx1 := hinf x (fun h0 ↦ hne (by simp [G, h0]))
    have hz1 := hinf z (fun h0 ↦ hne (by simp [G, h0]))
    have hex_y : ∃ y : E, Metric.infDist y (Γ : Set E) ≤ 1 ∧ ‖y + (x + z)‖ ≤ max R₀ 0 := by
      by_contra hno; push Not at hno
      have hzero : coneSlice Γ φC (x + z) = 0 := by
        ext y; rw [coneSlice_apply, zero_apply]
        by_cases hy1 : Metric.infDist y (Γ : Set E) ≤ 1
        · have hnot : y + (x + z) ∉ tsupport (φ : E → ℝ) := fun hmem ↦ by
            have hd := hR₀ hmem; rw [Metric.mem_closedBall, dist_zero_right] at hd
            linarith [hno y hy1, le_max_left R₀ 0]
          simp [φC, image_eq_zero_of_notMem_tsupport hnot]
        · simp [coneCutoff_eq_zero_of_one_lt_infDist Γ (lt_of_not_ge hy1)]
      exact hne (by simp [G, hzero])
    obtain ⟨y, hy1, hxyz⟩ := hex_y
    obtain ⟨x', hx', hxx'⟩ := Metric.exists_mem_closure_infDist_eq_dist hΓne x
    obtain ⟨y', hy', hyy'⟩ := Metric.exists_mem_closure_infDist_eq_dist hΓne y
    obtain ⟨z', hz', hzz'⟩ := Metric.exists_mem_closure_infDist_eq_dist hΓne z
    rw [Γ.isClosed.closure_eq] at hx' hy' hz'
    have hdx : ‖x - x'‖ ≤ 1 := by rwa [← dist_eq_norm, ← hxx']
    have hdy : ‖y - y'‖ ≤ 1 := by rwa [← dist_eq_norm, ← hyy']
    have hdz : ‖z - z'‖ ≤ 1 := by rwa [← dist_eq_norm, ← hzz']
    have hsum' : ‖y' + x' + z'‖ ≤ max R₀ 0 + 3 := by
      rw [show y' + x' + z' = (y + (x + z)) - (y - y') - (x - x') - (z - z') by abel]
      linarith [norm_sub_le ((y + (x + z)) - (y - y') - (x - x')) (z - z'),
        norm_sub_le ((y + (x + z)) - (y - y')) (x - x'), norm_sub_le (y + (x + z)) (y - y')]
    have hc1 := hco (y' + x') (Γ.add_mem hy' hx') z' hz'
    have hc2 := hco y' hy' x' hx'
    have hxz_le : ‖x'‖ + ‖z'‖ ≤ (4 + 3 * c + max R₀ 0) / min (c * c) c := by
      rw [le_div_iff₀ (lt_min (mul_pos hc hc) hc)]
      have := mul_le_mul_of_nonneg_right (min_le_left (c * c) c) (norm_nonneg x')
      have := mul_le_mul_of_nonneg_right (min_le_right (c * c) c) (norm_nonneg z')
      nlinarith [norm_nonneg y']
    have hnx : ‖x‖ ≤ ‖x'‖ + 1 := by
      simpa [sub_add_cancel] using (norm_add_le (x - x') x').trans (by linarith)
    have hnz : ‖z‖ ≤ ‖z'‖ + 1 := by
      simpa [sub_add_cancel] using (norm_add_le (z - z') z').trans (by linarith)
    exact ⟨by rw [Metric.mem_closedBall, dist_zero_right]; dsimp [M]; linarith [norm_nonneg z'],
      by rw [Metric.mem_closedBall, dist_zero_right]; dsimp [M]; linarith [norm_nonneg x']⟩
  rw [coneTemperedConv_comm hΓ R (coneTemperedConv hΓ S T), coneTemperedConv_apply,
    coneTemperedConv_apply]
  refine (tempered_fubini_compact_complex R T hGs hGc
    (gL := fun x ↦ (coneCutoff Γ x : ℂ) • coneConvRightCLM hΓ S (schwartzTranslate x φC))
    (gR := fun z ↦ (coneCutoff Γ z : ℂ) • coneConvRightCLM hΓ S (schwartzTranslate z φC))
    (fun x z ↦ by
      have hsl : coneSlice Γ (schwartzTranslate x φC) z = coneSlice Γ φC (x + z) := by
        ext y; simp [coneSlice_apply, schwartzTranslate_apply, add_comm x z, add_assoc]
      simp [coneConvRightCLM_apply, hsl, G])
    (fun z x ↦ by
      have hsl : coneSlice Γ (schwartzTranslate z φC) x = coneSlice Γ φC (x + z) := by
        ext y; simp [coneSlice_apply, schwartzTranslate_apply, add_assoc]
      simp only [smul_apply, coneConvRightCLM_apply, hsl, smul_eq_mul]; dsimp [G]; ring)
    (fun x ↦ by rw [hstep S T hS hT x, map_smul, smul_eq_mul])
    (fun z ↦ by
      rw [hstep R S hR hS z, map_smul, smul_eq_mul]
      have hcomm := congrFun (congrArg DFunLike.coe (coneTemperedConv_comm hΓ R S))
        (schwartzTranslate z φC)
      simp only [coneTemperedConv_apply] at hcomm; rw [hcomm])).symm

/-- Separate continuity of `coneTemperedConv` in the second argument. -/
theorem continuous_coneTemperedConv_right {Γ : ProperCone ℝ E} (hΓ : IsAcuteCone Γ)
    (S : 𝓢'(E, ℂ)) :
    Continuous (fun T : 𝓢'(E, ℂ) ↦ coneTemperedConv hΓ S T) :=
  PointwiseConvergenceCLM.continuous_of_continuous_eval fun φ ↦
    (PointwiseConvergenceCLM.evalCLM (RingHom.id ℂ) ℂ (coneConvRightCLM hΓ S φ)).continuous

/-- Separate continuity of `coneTemperedConv` in the first argument. -/
theorem continuous_coneTemperedConv_left {Γ : ProperCone ℝ E} (hΓ : IsAcuteCone Γ)
    (T : 𝓢'(E, ℂ)) :
    Continuous (fun S : 𝓢'(E, ℂ) ↦ coneTemperedConv hΓ S T) := by
  simpa [coneTemperedConv_comm hΓ _ T] using continuous_coneTemperedConv_right hΓ T

/-- Compatibility: `coneTemperedFourierProduct` agrees with `HasFourierProduct` whenever the
latter holds on `ConeTemperedDistribution Γ`. -/
theorem coneTemperedFourierProduct_eq_of_hasFourierProduct {Γ : ProperCone ℝ E}
    (hΓ : IsAcuteCone Γ) {u v w : 𝓢'(E, ℂ)}
    (hu : u ∈ ConeTemperedDistribution Γ) (hv : v ∈ ConeTemperedDistribution Γ)
    (hprod : HasFourierProduct u v w) :
    coneTemperedFourierProduct hΓ u v = w := by
  obtain ⟨fu, fv, fw, hfu, hfv, hfw, h𝓕u, h𝓕v, hconv, h𝓕w⟩ := hprod
  apply (fourierEquiv ℂ (𝓢'(E, ℂ))).injective
  change FourierTransform.fourier (coneTemperedFourierProduct hΓ u v) = FourierTransform.fourier w
  rw [coneTemperedFourierProduct_def, FourierInvPair.fourier_fourierInv_eq, h𝓕u, h𝓕v, h𝓕w]
  have hae_zero : ∀ {g : E → ℂ} (hg : IsPolyLocInt g),
      Distribution.dsupport (temperedOfPolyLocInt g hg) ⊆ (Γ : Set E) →
      ∀ᵐ x ∂volume, x ∉ (Γ : Set E) → g x = 0 := fun hg hsupp ↦
    Γ.isClosed.isOpen_compl.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hg.locallyIntegrable.locallyIntegrableOn (Γ : Set E)ᶜ) fun ψ hψ hψc hψ_supp ↦ by
        let ψs : 𝓢(E, ℂ) := (hψc.comp_left rfl).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hψ)
        have hsupp_eq : Function.support (ψs : E → ℂ) = Function.support ψ := by ext x; simp [ψs]
        have hvan := tempered_isVanishingOn_of_dsupport_subset hsupp Subset.rfl ψs
          (by simpa [tsupport, hsupp_eq] using hψ_supp)
        rw [temperedOfPolyLocInt_apply] at hvan
        exact (integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
          simp [ψs, Complex.real_smul])).trans hvan
  have hfu0 := hae_zero hfu (h𝓕u ▸ hu)
  have hfv0 := hae_zero hfv (h𝓕v ▸ hv)
  refine TemperedDistribution.ext_real fun φ hφc ↦ ?_
  let φC : 𝓢(E, ℂ) := φ.postcompCLM Complex.ofRealCLM
  rw [coneTemperedConv_apply, temperedOfPolyLocInt_apply, temperedOfPolyLocInt_apply]
  obtain ⟨c, hc, hco⟩ := acuteCone_coercivity hΓ
  obtain ⟨R, hR⟩ := hφc.isBounded.subset_closedBall (0 : E)
  let M : ℝ := max R 0 / c
  have hprod_int : Integrable (fun p : E × E ↦ (φ (p.1 + p.2) : ℂ) * (fu p.1 * fv p.2))
      (volume.prod volume) := by
    let g1 := Set.indicator (Metric.closedBall (0 : E) M) (fun x ↦ ‖fu x‖)
    let g2 := Set.indicator (Metric.closedBall (0 : E) M) (fun y ↦ ‖fv y‖)
    have hg1 : Integrable g1 volume := (integrable_indicator_iff measurableSet_closedBall).mpr
      (hfu.locallyIntegrable.integrableOn_isCompact (isCompact_closedBall 0 M)).norm
    have hg2 : Integrable g2 volume := (integrable_indicator_iff measurableSet_closedBall).mpr
      (hfv.locallyIntegrable.integrableOn_isCompact (isCompact_closedBall 0 M)).norm
    refine ((hg1.mul_prod hg2).const_mul (SchwartzMap.seminorm ℂ 0 0 φC)).mono'
      (((Complex.continuous_ofReal.comp
          (φ.continuous.comp (continuous_fst.add continuous_snd))).aestronglyMeasurable).mul
        ((hfu.1.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul
          (hfv.1.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd))) ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hfu0,
      Measure.quasiMeasurePreserving_snd.ae hfv0] with ⟨x, y⟩ hx0 hy0
    have hnn : 0 ≤ SchwartzMap.seminorm ℂ 0 0 φC * (g1 x * g2 y) :=
      mul_nonneg (apply_nonneg _ _) (mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ norm_nonneg _) _)
        (Set.indicator_nonneg (fun _ _ ↦ norm_nonneg _) _))
    by_cases hxy : x + y ∈ tsupport (φ : E → ℝ)
    · by_cases hxΓ : x ∈ (Γ : Set E)
      · by_cases hyΓ : y ∈ (Γ : Set E)
        · have hd := hR hxy; rw [Metric.mem_closedBall, dist_zero_right] at hd
          have hsum : ‖x‖ + ‖y‖ ≤ M := by
            dsimp [M]; rw [le_div_iff₀ hc]; linarith [hco x hxΓ y hyΓ, le_max_left R 0]
          have hxm : x ∈ Metric.closedBall (0 : E) M := by
            rw [Metric.mem_closedBall, dist_zero_right]; linarith [norm_nonneg y]
          have hym : y ∈ Metric.closedBall (0 : E) M := by
            rw [Metric.mem_closedBall, dist_zero_right]; linarith [norm_nonneg x]
          simp only [g1, g2, Set.indicator_of_mem hxm, Set.indicator_of_mem hym, norm_mul]
          exact mul_le_mul_of_nonneg_right
            (by simpa [φC] using SchwartzMap.le_seminorm ℂ 0 0 φC (x + y)) (by positivity)
        · simpa [hy0 hyΓ] using hnn
      · simpa [hx0 hxΓ] using hnn
    · simpa [image_eq_zero_of_notMem_tsupport hxy] using hnn
  have hLHS : (∫ y : E, coneConvRightCLM hΓ (temperedOfPolyLocInt fu hfu) φC y * fv y) =
      ∫ y : E, ∫ x : E, (φ (x + y) : ℂ) * (fu x * fv y) := by
    refine integral_congr_ae ?_
    filter_upwards [hfv0] with y hy0
    by_cases hyΓ : y ∈ (Γ : Set E)
    · rw [coneConvRightCLM_apply, coneCutoff_eq_one_of_infDist_lt Γ
        (by rw [Metric.infDist_zero_of_mem hyΓ]; norm_num), Complex.ofReal_one, one_mul,
        temperedOfPolyLocInt_apply, ← integral_mul_const]
      refine integral_congr_ae ?_
      filter_upwards [hfu0] with x hx0
      by_cases hxΓ : x ∈ (Γ : Set E)
      · rw [coneSlice_apply, coneCutoff_eq_one_of_infDist_lt Γ
          (by rw [Metric.infDist_zero_of_mem hxΓ]; norm_num), Complex.ofReal_one, one_mul]
        simp [φC, mul_assoc]
      · simp [hx0 hxΓ]
    · simp [hy0 hyΓ]
  rw [hLHS]
  have hshift : (∫ y : E, ∫ x : E, (φ (x + y) : ℂ) * (fu x * fv y)) =
      ∫ y : E, ∫ ξ : E, (φ ξ : ℂ) * (fu (ξ - y) * fv y) :=
    integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by
      simpa [add_sub_cancel_right] using
        integral_add_right_eq_self (fun ξ : E ↦ (φ ξ : ℂ) * (fu (ξ - y) * fv y)) y)
  have hprod_int' : Integrable (fun p : E × E ↦ (φ p.2 : ℂ) * (fu (p.2 - p.1) * fv p.1))
      (volume.prod volume) := by
    let e : E × E ≃ᵐ E × E :=
      ⟨⟨fun p ↦ (p.2 - p.1, p.1), fun q ↦ (q.2, q.1 + q.2), fun _ ↦ by simp, fun _ ↦ by simp⟩,
        (measurable_snd.sub measurable_fst).prodMk measurable_fst,
        measurable_snd.prodMk (measurable_fst.add measurable_snd)⟩
    have hmp : MeasurePreserving e (volume.prod volume) (volume.prod volume) := by
      refine ⟨e.measurable, ?_⟩; ext s hs
      rw [Measure.map_apply e.measurable hs, Measure.prod_apply (e.measurable hs)]
      have h1 : ∀ y : E, volume (Prod.mk y ⁻¹' (e ⁻¹' s)) =
          volume (Prod.mk y ⁻¹' (Prod.swap ⁻¹' s)) := fun y ↦ by
        rw [show Prod.mk y ⁻¹' (e ⁻¹' s) = (fun ξ ↦ ξ - y) ⁻¹' (Prod.mk y ⁻¹' (Prod.swap ⁻¹' s))
          by ext ξ; simp [e]]
        exact (measurePreserving_sub_right volume y).measure_preimage
          ((measurable_swap.comp measurable_prodMk_left) hs).nullMeasurableSet
      simp_rw [h1]
      rw [← Measure.prod_apply (measurable_swap hs), ← Measure.map_apply measurable_swap hs,
        Measure.prod_swap]
    simpa [e, Function.comp_def, sub_add_cancel] using
      (hmp.integrable_comp_emb e.measurableEmbedding).mpr hprod_int
  rw [hshift, integral_integral_swap hprod_int']
  refine integral_congr_ae ?_
  filter_upwards [hconv] with ξ hξ
  rw [integral_const_mul, ← hξ.2]; rfl

/-- **Remark `\ref{rem:FourierProduct}`(a)** (`arXiv:2302.13772`, Section 3, lines 287–291,
Vladimirov I.5.6): for any closed, acute, convex cone `Γ : ProperCone ℝ E`,
`coneTemperedFourierProduct hΓ` turns `ConeTemperedDistribution Γ` (`𝒮'_Γ(E)`) into a
separately continuous, commutative, associative `ℂ`-algebra extending `fourierProduct`. -/
theorem rem_fourierProduct_a_coneAlgebra {Γ : ProperCone ℝ E} (hΓ : IsAcuteCone Γ) :
    (∀ u ∈ ConeTemperedDistribution Γ, ∀ v ∈ ConeTemperedDistribution Γ,
      coneTemperedFourierProduct hΓ u v ∈ ConeTemperedDistribution Γ) ∧
    (∀ u₁ u₂ v : 𝓢'(E, ℂ),
      coneTemperedFourierProduct hΓ (u₁ + u₂) v =
        coneTemperedFourierProduct hΓ u₁ v + coneTemperedFourierProduct hΓ u₂ v) ∧
    (∀ u v₁ v₂ : 𝓢'(E, ℂ),
      coneTemperedFourierProduct hΓ u (v₁ + v₂) =
        coneTemperedFourierProduct hΓ u v₁ + coneTemperedFourierProduct hΓ u v₂) ∧
    (∀ (c : ℂ) (u v : 𝓢'(E, ℂ)),
      coneTemperedFourierProduct hΓ (c • u) v = c • coneTemperedFourierProduct hΓ u v ∧
      coneTemperedFourierProduct hΓ u (c • v) = c • coneTemperedFourierProduct hΓ u v) ∧
    (∀ u v : 𝓢'(E, ℂ),
      coneTemperedFourierProduct hΓ u v = coneTemperedFourierProduct hΓ v u) ∧
    (∀ u ∈ ConeTemperedDistribution Γ, ∀ v ∈ ConeTemperedDistribution Γ,
      ∀ w ∈ ConeTemperedDistribution Γ,
      coneTemperedFourierProduct hΓ (coneTemperedFourierProduct hΓ u v) w =
        coneTemperedFourierProduct hΓ u (coneTemperedFourierProduct hΓ v w)) ∧
    (∀ v : 𝓢'(E, ℂ), Continuous (fun u : 𝓢'(E, ℂ) ↦ coneTemperedFourierProduct hΓ u v)) ∧
    (∀ u : 𝓢'(E, ℂ), Continuous (fun v : 𝓢'(E, ℂ) ↦ coneTemperedFourierProduct hΓ u v)) ∧
    (∀ u ∈ ConeTemperedDistribution Γ, ∀ v ∈ ConeTemperedDistribution Γ, ∀ w : 𝓢'(E, ℂ),
      HasFourierProduct u v w → coneTemperedFourierProduct hΓ u v = w) :=
  ⟨fun _ hu _ hv ↦ by
      rw [mem_coneTemperedDistribution_iff, coneTemperedFourierProduct_def,
        FourierInvPair.fourier_fourierInv_eq]
      exact dsupport_coneTemperedConv_subset hΓ hu hv,
    fun u₁ u₂ v ↦ by
      simp only [coneTemperedFourierProduct_def, FourierTransform.fourier_add,
        ← FourierTransform.fourierInv_add]
      congr 1; ext φ
      rw [coneTemperedConv_comm hΓ _ (FourierTransform.fourier v),
        coneTemperedConv_comm hΓ (FourierTransform.fourier u₁),
        coneTemperedConv_comm hΓ (FourierTransform.fourier u₂)]
      simp only [coneTemperedConv_apply, add_apply],
    fun _ _ _ ↦ by
      simp only [coneTemperedFourierProduct_def, FourierTransform.fourier_add,
        ← FourierTransform.fourierInv_add]; congr 1,
    fun c u v ↦ ⟨by
      simp only [coneTemperedFourierProduct_def, FourierTransform.fourier_smul,
        ← FourierTransform.fourierInv_smul]
      congr 1; ext φ
      rw [coneTemperedConv_comm hΓ _ (FourierTransform.fourier v),
        coneTemperedConv_comm hΓ (FourierTransform.fourier u)]
      simp only [coneTemperedConv_apply, smul_apply], by
      simp only [coneTemperedFourierProduct_def, FourierTransform.fourier_smul,
        ← FourierTransform.fourierInv_smul]; congr 1⟩,
    fun _ _ ↦ by simp only [coneTemperedFourierProduct_def, coneTemperedConv_comm hΓ],
    fun _ hu _ hv _ hw ↦ by
      simp only [coneTemperedFourierProduct_def, FourierInvPair.fourier_fourierInv_eq]
      congr 1; exact coneTemperedConv_assoc hΓ hu hv hw,
    fun v ↦ (fourierInvCLM ℂ (𝓢'(E, ℂ))).continuous.comp
      ((continuous_coneTemperedConv_left hΓ (FourierTransform.fourier v)).comp
        (fourierCLM ℂ (𝓢'(E, ℂ))).continuous),
    fun u ↦ (fourierInvCLM ℂ (𝓢'(E, ℂ))).continuous.comp
      ((continuous_coneTemperedConv_right hΓ (FourierTransform.fourier u)).comp
        (fourierCLM ℂ (𝓢'(E, ℂ))).continuous),
    fun _ hu _ hv _ hprod ↦ coneTemperedFourierProduct_eq_of_hasFourierProduct hΓ hu hv hprod⟩

end AcuteConeAlgebra

end Papers.arxiv_2302_13772
