module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donatas Surgailis, "Scaling transition for
   singular linear random fields on $\mathbb{Z}^2$: spectral approach", arXiv:2301.02015,
   https://arxiv.org/abs/2301.02015. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2301.02015/README.md.
-/

public import Papers.arxiv_2301_02015.HyperbolicScaling
public import Papers.arxiv_2301_02015.LRNDScaling
public import Papers.arxiv_2301_02015.LongRangeDependence
public import Papers.arxiv_2301_02015.NegativeDependence
public import Papers.arxiv_2301_02015.Realization

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2301_02015.RadialIntegrability

/-!
# Joint Non-Vacuity Witnesses and Remarks 3–4

Verifies joint non-vacuity of Theorems 1–4 (`thmGaussLRD`, `thmGaussND`, `thmGaussLRND`,
`farimaLM`) on explicit spectral densities realized via `canonicalLinearRandomField2D`, and
formalizes Remarks 3–4 (`\label{remedge}`, `\eqref{Sphi}`, `\label{remincong}`) in Donatas
Surgailis, *Scaling transition for singular linear random fields on $\mathbb{Z}^2$: spectral
approach* (`arXiv:2301.02015`).

## Main declarations
- `integrableOn_piBox_of_le_anisoRadial_inv`, `anisoRadial_ge_min_of_delta_lt`: reusable domain
  integrability and off-origin lower-bound helpers for singular spectral witnesses.
- `nonvacuity_thmGaussLRD`, `nonvacuity_thmGaussND`, `nonvacuity_thmGaussLRND`,
  `nonvacuity_farimaLM`: non-degenerate canonical witnesses satisfying all joint hypotheses and
  conclusions of Theorems 1–4.
- `scaledTestIntegral`, `scaledTestIntegral_rect_decomp`,
  `scaledTestIntegral_eq_partialSum_of_nat`, `scaledTestIntegral_eq_partialSum_snapped`:
  test-function integral scheme `\eqref{Sphi}` and exact sliver relation to `\eqref{Sgamma}`
  (Remark 3, `\label{remedge}`).
- `remIncong`: identification of the spectral dependence axis with a coordinate axis under
  `AssumptionFLRD` with $\upsilon_1 \ne \upsilon_2$ (Remark 4, `\label{remincong}`).

## Source correspondence
- `arxiv_surgailis_2023_01.tex`: Theorems 1–4, Remark 3
  (`\label{remedge}`, `\eqref{Sphi}`), Remark 4 (`\label{remincong}`).

## Formalization notes
- None.
-/

public section

namespace Papers.arxiv_2301_02015

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

local instance instIsProbabilityMeasureCanonicalGaussWitness :
    IsProbabilityMeasure canonicalGaussMeasure :=
  isProbabilityMeasure_canonicalGaussMeasure

local instance instIsProbabilityMeasureFbsWitness {H₁ H₂ : ℝ}
    (hH₁0 : 0 ≤ H₁) (hH₁1 : H₁ ≤ 1) (hH₂0 : 0 ≤ H₂) (hH₂1 : H₂ ≤ 1) :
    IsProbabilityMeasure (fractionalBrownianSheetLaw hH₁0 hH₁1 hH₂0 hH₂1) := by
  rw [fractionalBrownianSheetLaw_def]
  exact inferInstanceAs (IsProbabilityMeasure (gaussianProcessLaw 0 _ _))

local instance instIsProbabilityMeasureSpectralWitness {g : ℝ × ℝ → ℝ}
    (hg_nonneg : ∀ u : ℝ × ℝ, 0 ≤ g u)
    (hg_int : Integrable (fun u : ℝ × ℝ ↦ (1 + u.1 ^ 2)⁻¹ * (1 + u.2 ^ 2)⁻¹ * g u) volume) :
    IsProbabilityMeasure (spectralGaussianLaw hg_nonneg hg_int) := by
  rw [spectralGaussianLaw_def]
  exact inferInstanceAs (IsProbabilityMeasure (gaussianProcessLaw 0 _ _))

section WitnessHelpers

/-- Any measurable nonnegative function on $\Pi^2$ dominated by $\rho(\mathbf{u})^{-1}$ with
$\Upsilon > 1$ is integrable on $\Pi^2$. -/
theorem integrableOn_piBox_of_le_anisoRadial_inv {v₁ v₂ : ℝ} (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hup : 1 < anisoOrder v₁ v₂) {f : ℝ × ℝ → ℝ}
    (hf_meas : AEStronglyMeasurable f (volume.restrict piBox)) (hf_nn : ∀ u, 0 ≤ f u)
    (hf_le : ∀ u ∈ piBox, f u ≤ (anisoRadial v₁ v₂ u)⁻¹) :
    IntegrableOn f piBox volume := by
  have hbase := integrable_anisoRadial_inv_mul_sinc_bound hv₁ hv₂ hup
  let C : ℝ := (1 + Real.pi ^ 2) ^ 2
  have hC : 0 < C := by positivity
  refine ((hbase.integrableOn (s := piBox)).const_mul C).mono' hf_meas ?_
  filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with u hu
  have hu' : u ∈ piBox := hu
  rw [mem_piBox_iff] at hu'
  have h1 : 1 + u.1 ^ 2 ≤ 1 + Real.pi ^ 2 := by nlinarith [hu'.1.1, hu'.1.2]
  have h2 : 1 + u.2 ^ 2 ≤ 1 + Real.pi ^ 2 := by nlinarith [hu'.2.1, hu'.2.2]
  have hi1 : (1 + Real.pi ^ 2)⁻¹ ≤ (1 + u.1 ^ 2)⁻¹ :=
    inv_anti₀ (by positivity) h1
  have hi2 : (1 + Real.pi ^ 2)⁻¹ ≤ (1 + u.2 ^ 2)⁻¹ :=
    inv_anti₀ (by positivity) h2
  have hmul : ((1 + Real.pi ^ 2)⁻¹ * (1 + Real.pi ^ 2)⁻¹) ≤
      (1 + u.1 ^ 2)⁻¹ * (1 + u.2 ^ 2)⁻¹ :=
    mul_le_mul hi1 hi2 (by positivity) (by positivity)
  have hρ_nn : 0 ≤ (anisoRadial v₁ v₂ u)⁻¹ :=
    inv_nonneg.mpr (anisoRadial_nonneg v₁ v₂ u)
  rw [Real.norm_of_nonneg (hf_nn u)]
  calc f u ≤ (anisoRadial v₁ v₂ u)⁻¹ := hf_le u hu'
    _ = C * ((1 + Real.pi ^ 2)⁻¹ * (1 + Real.pi ^ 2)⁻¹ * (anisoRadial v₁ v₂ u)⁻¹) := by
        dsimp only [C]; field_simp
    _ ≤ C * ((1 + u.1 ^ 2)⁻¹ * (1 + u.2 ^ 2)⁻¹ * (anisoRadial v₁ v₂ u)⁻¹) := by
        gcongr

/-- Lower bound for $\rho(\mathbf{u})$ outside $\{|\mathbf{u}| \le \delta\}$. -/
theorem anisoRadial_ge_min_of_delta_lt {v₁ v₂ delta : ℝ} (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hdelta : 0 < delta) {u : ℝ × ℝ} (hu : delta < l1Norm2 u) :
    min ((delta / 2) ^ v₁) ((delta / 2) ^ v₂) ≤ anisoRadial v₁ v₂ u := by
  rw [l1Norm2_def] at hu
  rw [anisoRadial_def]
  by_cases h1 : delta / 2 ≤ |u.1|
  · exact (min_le_left _ _).trans
      ((Real.rpow_le_rpow (by positivity) h1 hv₁.le).trans
        (le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) _)))
  · have h2 : delta / 2 ≤ |u.2| := by linarith
    exact (min_le_right _ _).trans
      ((Real.rpow_le_rpow (by positivity) h2 hv₂.le).trans
        (le_add_of_nonneg_left (Real.rpow_nonneg (abs_nonneg _) _)))

end WitnessHelpers

section NonVacuityWitnesses

private lemma anisoRadial_continuous (v₁ v₂ : ℝ) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) :
    Continuous (anisoRadial v₁ v₂) := by
  have h : anisoRadial v₁ v₂ = fun x : ℝ × ℝ ↦ |x.1| ^ v₁ + |x.2| ^ v₂ :=
    funext (anisoRadial_def _ _)
  rw [h]
  exact ((continuous_abs.comp continuous_fst).rpow_const fun _ ↦ Or.inr hv₁.le).add
    ((continuous_abs.comp continuous_snd).rpow_const fun _ ↦ Or.inr hv₂.le)

/-- Joint non-vacuity witness for Theorem 1 (`thmGaussLRD`) with $\upsilon_1 = 1/2$,
$\upsilon_2 = 2$, $L \equiv 1$, and $f(\mathbf{u}) = (|u_1|^{1/2} + |u_2|^2)^{-1}$. -/
theorem nonvacuity_thmGaussLRD :
    let v₁ : ℝ := 1 / 2
    let v₂ : ℝ := 2
    let L : ℝ × ℝ → ℝ := fun _ ↦ 1
    let f : ℝ × ℝ → ℝ := fun u ↦ (anisoRadial v₁ v₂ u)⁻¹
    ∃ (hf_nn : ∀ u, 0 ≤ f u) (hf_int : IntegrableOn f piBox volume)
      (hf_even : ∀ u ∈ piBox, f (-u.1, -u.2) = f u),
      let X := canonicalLinearRandomField2D f hf_nn hf_int hf_even
      ∃ hF : AssumptionFLRD v₁ v₂ L X.f,
        let hHp1_0 := le_trans (by norm_num : (0 : ℝ) ≤ 1 / 2) (lrdHp1_pos_half_lt hF.v₁_pos).le
        let hHp1_1 := lrdHp1_le_one v₁
        let hHp2_0 := le_trans (by norm_num : (0 : ℝ) ≤ 1 / 2) (lrdHp2_ge_half (v₁ := v₁) hF.v₂_pos)
        let hHp2_1 := (lrdHp2_lt_one hF.v₁_pos hF.v₂_pos hF.upsilon_gt_one).le
        let hHm1_0 := le_trans (by norm_num : (0 : ℝ) ≤ 1 / 2) (lrdHm1_ge_half (v₂ := v₂) hF.v₁_pos)
        let hHm1_1 := (lrdHm1_lt_one hF.v₁_pos hF.v₂_pos hF.upsilon_gt_one).le
        let hHm2_0 := le_trans (by norm_num : (0 : ℝ) ≤ 1 / 2) (lrdHm2_pos_half_lt hF.v₂_pos).le
        let hHm2_1 := lrdHm2_le_one v₂
        v₁ ≠ v₂ ∧
        (∀ gamma : ℝ, v₁ / v₂ < gamma →
          IsNontrivialRF (fun x ω ↦ Real.sqrt (lrdKappaPlusSq v₁ v₂ gamma L) * ω x)
            (fractionalBrownianSheetLaw hHp1_0 hHp1_1 hHp2_0 hHp2_1) ∧
          TendstoFDD
            (fun lam x ω ↦ (lrdNorm v₁ v₂ gamma lam)⁻¹ * partialSum X.X lam gamma x ω)
            canonicalGaussMeasure
            (fun x ω ↦ Real.sqrt (lrdKappaPlusSq v₁ v₂ gamma L) * ω x)
            (fractionalBrownianSheetLaw hHp1_0 hHp1_1 hHp2_0 hHp2_1)) ∧
        (∀ gamma : ℝ, 0 < gamma → gamma < v₁ / v₂ →
          IsNontrivialRF (fun x ω ↦ Real.sqrt (lrdKappaMinusSq v₁ v₂ gamma L) * ω x)
            (fractionalBrownianSheetLaw hHm1_0 hHm1_1 hHm2_0 hHm2_1) ∧
          TendstoFDD
            (fun lam x ω ↦ (lrdNorm v₁ v₂ gamma lam)⁻¹ * partialSum X.X lam gamma x ω)
            canonicalGaussMeasure
            (fun x ω ↦ Real.sqrt (lrdKappaMinusSq v₁ v₂ gamma L) * ω x)
            (fractionalBrownianSheetLaw hHm1_0 hHm1_1 hHm2_0 hHm2_1)) ∧
        (IsNontrivialRF (fun x ω ↦ ω x)
          (spectralGaussianLaw (lrdSpectralWeight_nonneg hF)
            (integrable_lrdSpectralWeight_sinc_bound hF)) ∧
          TendstoFDD
            (fun lam x ω ↦ (lrdNorm v₁ v₂ (v₁ / v₂) lam)⁻¹ *
              partialSum X.X lam (v₁ / v₂) x ω)
            canonicalGaussMeasure (fun x ω ↦ ω x)
            (spectralGaussianLaw (lrdSpectralWeight_nonneg hF)
              (integrable_lrdSpectralWeight_sinc_bound hF))) ∧
        ExhibitsScalingTransition canonicalGaussMeasure X.X := by
  intro v₁ v₂ L f
  have hv₁ : (0 : ℝ) < v₁ := by norm_num [v₁]
  have hv₂ : (0 : ℝ) < v₂ := by norm_num [v₂]
  have hup : 1 < anisoOrder v₁ v₂ := by norm_num [anisoOrder_def, v₁, v₂]
  have hf_nn : ∀ u, 0 ≤ f u := fun u ↦ inv_nonneg.mpr (anisoRadial_nonneg v₁ v₂ u)
  have hf_meas : AEStronglyMeasurable f (volume.restrict piBox) :=
    (anisoRadial_continuous v₁ v₂ hv₁ hv₂).measurable.inv.aestronglyMeasurable
  have hf_int : IntegrableOn f piBox volume :=
    integrableOn_piBox_of_le_anisoRadial_inv hv₁ hv₂ hup hf_meas hf_nn fun _ _ ↦ le_rfl
  have hf_even : ∀ u ∈ piBox, f (-u.1, -u.2) = f u := fun u _ ↦ by
    simp [f, anisoRadial_def, abs_neg]
  refine ⟨hf_nn, hf_int, hf_even, ?_⟩
  let X := canonicalLinearRandomField2D f hf_nn hf_int hf_even
  have hF : AssumptionFLRD v₁ v₂ L X.f :=
    { v₁_pos := hv₁
      v₂_pos := hv₂
      upsilon_gt_one := hup
      cont_L := continuousOn_const
      pos_L := fun _ _ ↦ zero_lt_one
      even_L := fun _ ↦ rfl
      inv_L := fun _ _ _ _ ↦ rfl
      asymp_f := tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun x hx ↦ by
        have hρ := (anisoRadial_pos_of_ne_zero hv₁ hv₂ hx).ne'
        simp [X, canonicalLinearRandomField2D_f, f, L, inv_mul_cancel₀ hρ])
      bdd_away := fun delta hdelta ↦ by
        let c := min ((delta / 2) ^ v₁) ((delta / 2) ^ v₂)
        have hc : 0 < c := lt_min (by positivity) (by positivity)
        refine ⟨c⁻¹, fun x _ hx ↦ ?_⟩
        simpa [X, canonicalLinearRandomField2D_f, f] using
          inv_anti₀ hc (anisoRadial_ge_min_of_delta_lt hv₁ hv₂ hdelta hx) }
  exact ⟨hF, by norm_num [v₁, v₂], thmGaussLRD X hF⟩

/-- Joint non-vacuity witness for Theorem 2 (`thmGaussND`) with $\upsilon_1 = 1/2$,
$\upsilon_2 = 3/2$, $L \equiv 1$, and $f(\mathbf{u}) = |u_1|^{1/2} + |u_2|^{3/2}$. -/
theorem nonvacuity_thmGaussND :
    let v₁ : ℝ := 1 / 2
    let v₂ : ℝ := 3 / 2
    let L : ℝ × ℝ → ℝ := fun _ ↦ 1
    let f : ℝ × ℝ → ℝ := anisoRadial v₁ v₂
    ∃ (hf_nn : ∀ u, 0 ≤ f u) (hf_int : IntegrableOn f piBox volume)
      (hf_even : ∀ u ∈ piBox, f (-u.1, -u.2) = f u),
      let X := canonicalLinearRandomField2D f hf_nn hf_int hf_even
      ∃ _ : AssumptionFND v₁ v₂ L X.f,
        v₁ < 1 ∧ 1 < v₂ ∧ ExhibitsScalingTransition canonicalGaussMeasure X.X := by
  intro v₁ v₂ L f
  have hv₁ : (0 : ℝ) < v₁ := by norm_num [v₁]
  have hv₂ : (0 : ℝ) < v₂ := by norm_num [v₂]
  have hf_nn : ∀ u, 0 ≤ f u := anisoRadial_nonneg v₁ v₂
  have hf_cont : Continuous f := anisoRadial_continuous v₁ v₂ hv₁ hv₂
  have hf_int : IntegrableOn f piBox volume :=
    hf_cont.continuousOn.integrableOn_compact
      (by rw [piBox_def]; exact isCompact_Icc.prod isCompact_Icc)
  have hf_even : ∀ u ∈ piBox, f (-u.1, -u.2) = f u := fun u _ ↦ by
    simp [f, anisoRadial_def, abs_neg]
  refine ⟨hf_nn, hf_int, hf_even, ?_⟩
  let X := canonicalLinearRandomField2D f hf_nn hf_int hf_even
  have hF : AssumptionFND v₁ v₂ L X.f :=
    { v₁_pos := hv₁
      v₂_pos := hv₂
      cont_f := by simpa only [X, canonicalLinearRandomField2D_f] using hf_cont.continuousOn
      cont_L := continuousOn_const
      pos_L := fun _ _ ↦ zero_lt_one
      even_L := fun _ ↦ rfl
      inv_L := fun _ _ _ _ ↦ rfl
      asymp_f := tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun x hx ↦ by
        have hρ := (anisoRadial_pos_of_ne_zero hv₁ hv₂ hx).ne'
        simp [X, canonicalLinearRandomField2D_f, f, L, div_self hρ]) }
  exact ⟨hF, by norm_num [v₁], by norm_num [v₂], exhibitsScalingTransition_of_FND X hF⟩

/-- Concrete LRND angular weight $L(\mathbf{u}) = (|u_2| / \rho(\mathbf{u})^{1/\upsilon_2})^\mu$
and spectral density $f(\mathbf{u}) = L(\mathbf{u}) / \rho(\mathbf{u})$ for Theorem 3 witnesses. -/
noncomputable def witnessLRNDL (v₁ v₂ mu : ℝ) (u : ℝ × ℝ) : ℝ :=
  (|u.2| / (anisoRadial v₁ v₂ u) ^ (1 / v₂)) ^ mu

/-- Explicit evaluation of `witnessLRNDL`. -/
theorem witnessLRNDL_def (v₁ v₂ mu : ℝ) (u : ℝ × ℝ) :
    witnessLRNDL v₁ v₂ mu u = (|u.2| / (anisoRadial v₁ v₂ u) ^ (1 / v₂)) ^ mu := by
  unfold witnessLRNDL; rfl

/-- Generalized invariance of `witnessLRNDL` on $\mathbb{R}^2_0$. -/
theorem isGeneralizedInvariant_witnessLRNDL {v₁ v₂ mu : ℝ} (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) :
    IsGeneralizedInvariant v₁ v₂ (witnessLRNDL v₁ v₂ mu) := fun lam hlam x hx ↦ by
  simp only [witnessLRNDL_def]
  have hsc := anisoRadial_scaling hv₁ hv₂ hlam x
  have hrp : 0 < lam ^ (1 / v₂) := Real.rpow_pos_of_pos hlam _
  rw [hsc, abs_mul, abs_of_pos hrp, Real.mul_rpow hlam.le (anisoRadial_nonneg v₁ v₂ x),
    mul_div_mul_left _ _ hrp.ne']

/-- Pointwise bound $0 \le \mathrm{witnessLRNDL} \le 1$ when $0 < \upsilon_2$ and $0 \le \mu$. -/
theorem witnessLRNDL_le_one {v₁ v₂ mu : ℝ} (hv₂ : 0 < v₂) (hmu : 0 ≤ mu) (u : ℝ × ℝ) :
    witnessLRNDL v₁ v₂ mu u ≤ 1 := by
  rw [witnessLRNDL_def]
  have hρ_nn : 0 ≤ anisoRadial v₁ v₂ u := anisoRadial_nonneg v₁ v₂ u
  have hpow_le : |u.2| ^ v₂ ≤ anisoRadial v₁ v₂ u := by
    rw [anisoRadial_def]
    exact le_add_of_nonneg_left (Real.rpow_nonneg (abs_nonneg _) _)
  have hnum_le : |u.2| ≤ (anisoRadial v₁ v₂ u) ^ (1 / v₂) := by
    calc |u.2| = (|u.2| ^ v₂) ^ (1 / v₂) := by
          rw [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hv₂.ne', Real.rpow_one]
      _ ≤ (anisoRadial v₁ v₂ u) ^ (1 / v₂) :=
          Real.rpow_le_rpow (by positivity) hpow_le (by positivity)
  have hfrac_le : |u.2| / (anisoRadial v₁ v₂ u) ^ (1 / v₂) ≤ 1 := by
    rcases eq_or_lt_of_le (Real.rpow_nonneg hρ_nn (1 / v₂)) with h0 | hpos
    · rw [← h0, div_zero]; exact zero_le_one
    · exact (div_le_one hpos).mpr hnum_le
  exact Real.rpow_le_one (div_nonneg (abs_nonneg _) (Real.rpow_nonneg hρ_nn _)) hfrac_le hmu

/-- Concrete LRND spectral density $L(\mathbf{u}) / \rho(\mathbf{u})$ from `witnessLRNDL`. -/
noncomputable def witnessLRNDF (v₁ v₂ mu : ℝ) (u : ℝ × ℝ) : ℝ :=
  witnessLRNDL v₁ v₂ mu u / anisoRadial v₁ v₂ u

/-- Explicit evaluation of `witnessLRNDF`. -/
theorem witnessLRNDF_def (v₁ v₂ mu : ℝ) (u : ℝ × ℝ) :
    witnessLRNDF v₁ v₂ mu u = witnessLRNDL v₁ v₂ mu u / anisoRadial v₁ v₂ u := by
  unfold witnessLRNDF; rfl

/-- `witnessLRNDL` and `witnessLRNDF` satisfy `AssumptionFLRND2` and the off-origin axis-decay
bound whenever $\upsilon_1, \upsilon_2 > 0$, $\Upsilon > 1$, $\mu \in (0, 1)$, and $\ell = 1$. -/
theorem assumptionFLRND2_witnessLRND {v₁ v₂ mu : ℝ} (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hup : 1 < anisoOrder v₁ v₂) (hmu0 : 0 < mu) (hmu1 : mu < 1) :
    AssumptionFLRND2 v₁ v₂ mu 1 (witnessLRNDL v₁ v₂ mu) (witnessLRNDF v₁ v₂ mu) ∧
    (∀ delta : ℝ, 0 < delta → ∃ M : ℝ,
      ∀ u ∈ piBox, delta < l1Norm2 u → witnessLRNDF v₁ v₂ mu u ≤ M * |u.2| ^ mu) := by
  have hρ_cont : Continuous (anisoRadial v₁ v₂) := anisoRadial_continuous v₁ v₂ hv₁ hv₂
  have hcont_L : ContinuousOn (witnessLRNDL v₁ v₂ mu) {x : ℝ × ℝ | x ≠ (0, 0)} := by
    have hfun : witnessLRNDL v₁ v₂ mu = fun x : ℝ × ℝ ↦
        (|x.2| / (anisoRadial v₁ v₂ x) ^ (1 / v₂)) ^ mu :=
      funext (witnessLRNDL_def v₁ v₂ mu)
    rw [hfun]
    have hbase : ContinuousOn (fun x : ℝ × ℝ ↦ |x.2| / (anisoRadial v₁ v₂ x) ^ (1 / v₂))
        {x : ℝ × ℝ | x ≠ (0, 0)} :=
      (continuous_abs.comp continuous_snd).continuousOn.div
        (hρ_cont.continuousOn.rpow_const fun x _ ↦ Or.inr (by positivity))
        fun x hx ↦ (Real.rpow_pos_of_pos (anisoRadial_pos_of_ne_zero hv₁ hv₂ hx) _).ne'
    exact hbase.rpow_const fun _ _ ↦ Or.inr hmu0.le
  have hpos_L : ∀ x : ℝ × ℝ, x.2 ≠ 0 → 0 < witnessLRNDL v₁ v₂ mu x := fun x hx2 ↦ by
    have hx_ne : x ≠ (0, 0) := fun h0 ↦ hx2 (congrArg Prod.snd h0)
    rw [witnessLRNDL_def]
    exact Real.rpow_pos_of_pos (div_pos (abs_pos.mpr hx2)
      (Real.rpow_pos_of_pos (anisoRadial_pos_of_ne_zero hv₁ hv₂ hx_ne) _)) _
  refine ⟨{
    v₁_pos := hv₁
    v₂_pos := hv₂
    upsilon_gt_one := hup
    mu_pos := hmu0
    mu_lt_one := hmu1
    ell_pos := zero_lt_one
    cont_L := hcont_L
    nonneg_L := fun x _ ↦ by
      rw [witnessLRNDL_def]
      exact Real.rpow_nonneg (div_nonneg (abs_nonneg _)
        (Real.rpow_nonneg (anisoRadial_nonneg v₁ v₂ x) _)) _
    pos_L_off_axis := hpos_L
    even_L := fun x ↦ by simp [witnessLRNDL_def, anisoRadial_def, abs_neg]
    inv_L := isGeneralizedInvariant_witnessLRNDL hv₁ hv₂
    asymp_L_axis := tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun x hx2 ↦ by
      have hpos : 0 < witnessLRNDL v₁ v₂ mu x := hpos_L x hx2
      dsimp only
      rw [witnessLRNDL_def, one_mul, div_self (by simpa only [witnessLRNDL_def] using hpos.ne')])
    asymp_f := tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun x hx2 ↦ by
      have hx_ne : x ≠ (0, 0) := fun h0 ↦ hx2 (congrArg Prod.snd h0)
      have hρ := (anisoRadial_pos_of_ne_zero hv₁ hv₂ hx_ne).ne'
      have hL := (hpos_L x hx2).ne'
      dsimp only
      rw [witnessLRNDF_def, div_mul_cancel₀ _ hρ, div_self hL])
    bdd_away := fun delta hdelta ↦ by
      let c := min ((delta / 2) ^ v₁) ((delta / 2) ^ v₂)
      have hc : 0 < c := lt_min (by positivity) (by positivity)
      refine ⟨c⁻¹, fun x _ hx ↦ ?_⟩
      have hx_ge := anisoRadial_ge_min_of_delta_lt hv₁ hv₂ hdelta hx
      have hL_le := witnessLRNDL_le_one (v₁ := v₁) hv₂ hmu0.le x
      rw [witnessLRNDF_def, div_eq_mul_inv]
      exact (mul_le_of_le_one_left (inv_nonneg.mpr (anisoRadial_nonneg v₁ v₂ x)) hL_le).trans
        (inv_anti₀ hc hx_ge) }, fun delta hdelta ↦ ?_⟩
  let c := min ((delta / 2) ^ v₁) ((delta / 2) ^ v₂)
  have hc : 0 < c := lt_min (by positivity) (by positivity)
  refine ⟨c ^ (-(1 + mu / v₂)), fun u _ hu ↦ ?_⟩
  have hρ_ge := anisoRadial_ge_min_of_delta_lt hv₁ hv₂ hdelta hu
  have hρ_pos : 0 < anisoRadial v₁ v₂ u := lt_of_lt_of_le hc hρ_ge
  rw [witnessLRNDF_def, witnessLRNDL_def,
    Real.div_rpow (abs_nonneg _) (Real.rpow_nonneg hρ_pos.le _), div_div,
    ← Real.rpow_mul hρ_pos.le, ← Real.rpow_add_one hρ_pos.ne']
  have hexp : 1 / v₂ * mu + 1 = 1 + mu / v₂ := by ring
  rw [hexp, div_eq_mul_inv, ← Real.rpow_neg hρ_pos.le, mul_comm]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_nonpos hc hρ_ge (by linarith [div_pos hmu0 hv₂]))
    (Real.rpow_nonneg (abs_nonneg _) _)

/-- Joint non-vacuity witness for Theorem 3 (`thmGaussLRND`) with $\upsilon_1 = 1/2$,
$\upsilon_2 = 2$, $\mu = 1/2$, and $\ell = 1$. -/
theorem nonvacuity_thmGaussLRND :
    let v₁ : ℝ := 1 / 2
    let v₂ : ℝ := 2
    let mu : ℝ := 1 / 2
    let ell : ℝ := 1
    let L := witnessLRNDL v₁ v₂ mu
    let f := witnessLRNDF v₁ v₂ mu
    ∃ (hf_nn : ∀ u, 0 ≤ f u) (hf_int : IntegrableOn f piBox volume)
      (hf_even : ∀ u ∈ piBox, f (-u.1, -u.2) = f u),
      let X := canonicalLinearRandomField2D f hf_nn hf_int hf_even
      ∃ (_ : AssumptionFLRND2 v₁ v₂ mu ell L X.f),
        v₁ ≠ 1 ∧ v₂ ≠ 1 ∧ v₁ + mu * v₁ / v₂ ≠ 1 ∧
        (∀ delta : ℝ, 0 < delta → ∃ M : ℝ,
          ∀ u ∈ piBox, delta < l1Norm2 u → X.f u ≤ M * |u.2| ^ mu) ∧
        ExhibitsScalingTransition canonicalGaussMeasure X.X := by
  intro v₁ v₂ mu ell L f
  have hv₁ : (0 : ℝ) < v₁ := by norm_num [v₁]
  have hv₂ : (0 : ℝ) < v₂ := by norm_num [v₂]
  have hup : 1 < anisoOrder v₁ v₂ := by norm_num [anisoOrder_def, v₁, v₂]
  have hmu0 : (0 : ℝ) < mu := by norm_num [mu]
  have hmu1 : mu < 1 := by norm_num [mu]
  obtain ⟨hF, hf_axis⟩ := assumptionFLRND2_witnessLRND hv₁ hv₂ hup hmu0 hmu1
  have hf_nn : ∀ u, 0 ≤ f u := fun u ↦ div_nonneg
    (Real.rpow_nonneg (div_nonneg (abs_nonneg _)
      (Real.rpow_nonneg (anisoRadial_nonneg v₁ v₂ u) _)) _)
    (anisoRadial_nonneg v₁ v₂ u)
  have hf_meas : AEStronglyMeasurable f (volume.restrict piBox) := by
    have hmL : Measurable (witnessLRNDL v₁ v₂ mu) :=
      ((continuous_abs.comp continuous_snd).measurable.div
        ((anisoRadial_continuous v₁ v₂ hv₁ hv₂).measurable.pow_const _)).pow_const _
    exact (hmL.div (anisoRadial_continuous v₁ v₂ hv₁ hv₂).measurable).aestronglyMeasurable
  have hf_int : IntegrableOn f piBox volume :=
    integrableOn_piBox_of_le_anisoRadial_inv hv₁ hv₂ hup hf_meas hf_nn fun u _ ↦ by
      dsimp only [f]
      rw [witnessLRNDF_def, div_eq_mul_inv]
      exact mul_le_of_le_one_left (inv_nonneg.mpr (anisoRadial_nonneg v₁ v₂ u))
        (witnessLRNDL_le_one hv₂ hmu0.le u)
  have hf_even : ∀ u ∈ piBox, f (-u.1, -u.2) = f u := fun u _ ↦ by
    dsimp only [f]
    simp [witnessLRNDF_def, witnessLRNDL_def, anisoRadial_def, abs_neg]
  refine ⟨hf_nn, hf_int, hf_even, ?_⟩
  let X := canonicalLinearRandomField2D f hf_nn hf_int hf_even
  have hF' : AssumptionFLRND2 v₁ v₂ mu ell L X.f := by
    simpa only [X, canonicalLinearRandomField2D_f] using hF
  have hf_axis' : ∀ delta : ℝ, 0 < delta → ∃ M : ℝ,
      ∀ u ∈ piBox, delta < l1Norm2 u → X.f u ≤ M * |u.2| ^ mu := by
    simpa only [X, canonicalLinearRandomField2D_f] using hf_axis
  exact ⟨hF', by norm_num [v₁], by norm_num [v₂], by norm_num [v₁, v₂, mu], hf_axis',
    exhibitsScalingTransition_of_FLRND2 X hF' (by norm_num [v₁]) (by norm_num [v₂])
      (by norm_num [v₁, v₂, mu]) hf_axis'⟩

/-- Joint non-vacuity witness for Theorem 4 (`farimaLM`) with $\upsilon_1 = 1/3$,
$\upsilon_2 = 1/2$, $L \equiv 1$, and $f(\mathbf{u}) = |u_1|^{-1/3} |u_2|^{-1/2}$. -/
theorem nonvacuity_farimaLM :
    let v₁ : ℝ := 1 / 3
    let v₂ : ℝ := 1 / 2
    let L : ℝ × ℝ → ℝ := fun _ ↦ 1
    let f : ℝ × ℝ → ℝ := fun u ↦ |u.1| ^ (-v₁) * |u.2| ^ (-v₂)
    ∃ (hf_nn : ∀ u, 0 ≤ f u) (hf_int : IntegrableOn f piBox volume)
      (hf_even : ∀ u ∈ piBox, f (-u.1, -u.2) = f u),
      let X := canonicalLinearRandomField2D f hf_nn hf_int hf_even
      ∃ _ : AssumptionFHyp v₁ v₂ L X.f, ¬ ExhibitsScalingTransition canonicalGaussMeasure X.X := by
  intro v₁ v₂ L f
  have hf_nn : ∀ u, 0 ≤ f u := fun u ↦
    mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _)
  have hint1 : ∀ r : ℝ, -1 < r →
      IntegrableOn (fun t : ℝ ↦ |t| ^ r) (Set.Icc (-Real.pi) Real.pi) volume := fun r hr ↦ by
    have hpos : IntegrableOn (fun t : ℝ ↦ |t| ^ r) (Set.Ioc 0 Real.pi) volume :=
      (intervalIntegral.intervalIntegrable_rpow' hr (a := 0) (b := Real.pi)).1.congr_fun
        (fun t ht ↦ by rw [abs_of_pos ht.1]) measurableSet_Ioc
    have hneg : IntegrableOn (fun t : ℝ ↦ |t| ^ r) (Set.Ioc (-Real.pi) 0) volume := by
      have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Set.Ico 0 Real.pi = Set.Ioc (-Real.pi) 0 := by
        ext t; simp only [Set.mem_preimage, Set.mem_Ico, Set.mem_Ioc]
        constructor <;> rintro ⟨a, b⟩ <;> exact ⟨by linarith, by linarith⟩
      have hm := (Measure.measurePreserving_neg volume).integrableOn_comp_preimage
        (MeasurableEquiv.neg ℝ).measurableEmbedding
        (f := fun t : ℝ ↦ |t| ^ r) (s := Set.Ico 0 Real.pi)
      rw [hpre] at hm
      exact (hm.mpr (hpos.congr_set_ae (Ico_ae_eq_Ioc (μ := volume)))).congr_fun
        (fun t _ ↦ abs_neg t ▸ rfl) measurableSet_Ioc
    have hsplit : Set.Ioc (-Real.pi) Real.pi = Set.Ioc (-Real.pi) 0 ∪ Set.Ioc 0 Real.pi := by
      ext t; simp only [Set.mem_Ioc, Set.mem_union]
      exact ⟨fun ⟨a, b⟩ ↦ by rcases le_or_gt t 0 with h | h <;> [left; right] <;> exact ⟨‹_›, ‹_›⟩,
        fun h ↦ h.elim (fun ⟨a, b⟩ ↦ ⟨a, b.trans Real.pi_pos.le⟩)
          (fun ⟨a, b⟩ ↦ ⟨by linarith [Real.pi_pos], b⟩)⟩
    exact (hsplit ▸ hneg.union hpos).congr_set_ae (Ioc_ae_eq_Icc (μ := volume)).symm
  have hf_int : IntegrableOn f piBox volume := by
    rw [piBox_def, IntegrableOn, Measure.volume_eq_prod,
      ← Measure.prod_restrict (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))]
    exact (hint1 (-v₁) (by norm_num [v₁])).mul_prod (hint1 (-v₂) (by norm_num [v₂]))
  have hf_even : ∀ u ∈ piBox, f (-u.1, -u.2) = f u := fun u _ ↦ by simp [f, abs_neg]
  refine ⟨hf_nn, hf_int, hf_even, ?_⟩
  let X := canonicalLinearRandomField2D f hf_nn hf_int hf_even
  have hF : AssumptionFHyp v₁ v₂ L X.f :=
    { v₁_gt_neg_one := by norm_num [v₁]
      v₁_lt_one := by norm_num [v₁]
      v₁_ne_zero := by norm_num [v₁]
      v₂_gt_neg_one := by norm_num [v₂]
      v₂_lt_one := by norm_num [v₂]
      v₂_ne_zero := by norm_num [v₂]
      cont_L := continuousOn_const
      pos_L := fun _ _ ↦ zero_lt_one
      even_L := fun _ ↦ rfl
      inv_L := fun _ _ _ _ ↦ rfl
      asymp_f := tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun x ⟨hx1, hx2⟩ ↦ by
        have h1 : |x.1| ^ (-v₁) ≠ 0 := (Real.rpow_pos_of_pos (abs_pos.mpr hx1) _).ne'
        have h2 : |x.2| ^ (-v₂) ≠ 0 := (Real.rpow_pos_of_pos (abs_pos.mpr hx2) _).ne'
        simp [X, canonicalLinearRandomField2D_f, f, L, one_mul, div_self (mul_ne_zero h1 h2)])
      bdd_axes := fun _ _ ↦ ⟨1, fun x _ _ _ _ ↦ by
        simp [X, canonicalLinearRandomField2D_f, f, one_mul]⟩ }
  exact ⟨hF, not_exhibitsScalingTransition_of_FHyp X hF⟩

end NonVacuityWitnesses

section Remarks3And4

/-- Rescaled test-function integral scheme `\eqref{Sphi}` in Remark 3 (`\label{remedge}`):
$S_{\lambda,\gamma}(\phi) := \int_{\mathbb{R}^2} \phi(\lambda^{-\Gamma} \mathbf{t})
X(\lceil \mathbf{t} \rceil) \, \mathrm{d}\mathbf{t}$. -/
noncomputable def scaledTestIntegral {Ω : Type*} (X : (ℤ × ℤ) → Ω → ℝ)
    (lam gamma : ℝ) (φ : ℝ × ℝ → ℝ) (ω : Ω) : ℝ :=
  ∫ t : ℝ × ℝ, φ (lam⁻¹ * t.1, lam ^ (-gamma) * t.2) * X (⌈t.1⌉, ⌈t.2⌉) ω

/-- Definitional unfolding of `scaledTestIntegral`. -/
theorem scaledTestIntegral_def {Ω : Type*} (X : (ℤ × ℤ) → Ω → ℝ)
    (lam gamma : ℝ) (φ : ℝ × ℝ → ℝ) (ω : Ω) :
    scaledTestIntegral X lam gamma φ ω =
      ∫ t : ℝ × ℝ, φ (lam⁻¹ * t.1, lam ^ (-gamma) * t.2) * X (⌈t.1⌉, ⌈t.2⌉) ω := by
  unfold scaledTestIntegral; rfl

private lemma ioc_zero_decomp (b : ℝ) (hb : 0 ≤ b) :
    Set.Ioc 0 b = (⋃ k ∈ Finset.Icc (1 : ℤ) ⌊b⌋, Set.Ioc ((k : ℝ) - 1) (k : ℝ)) ∪
      Set.Ioc (⌊b⌋ : ℝ) b := by
  have hb_fl_nn : (0 : ℤ) ≤ ⌊b⌋ := Int.floor_nonneg.mpr hb
  ext t
  simp only [Set.mem_Ioc, Set.mem_union, Set.mem_iUnion, Finset.mem_Icc, exists_prop]
  constructor
  · rintro ⟨ht0, htb⟩
    by_cases hle : t ≤ (⌊b⌋ : ℝ)
    · left
      refine ⟨⌈t⌉, ⟨by
        by_contra! h
        have hle0 : (⌈t⌉ : ℝ) ≤ 0 := by exact_mod_cast (by omega : ⌈t⌉ ≤ 0)
        linarith [Int.le_ceil t], Int.ceil_le.mpr hle⟩, ?_, Int.le_ceil t⟩
      linarith [Int.ceil_lt_add_one t]
    · right
      exact ⟨lt_of_not_ge hle, htb⟩
  · rintro (⟨k, ⟨hk1, hk2⟩, htk1, htk2⟩ | ⟨htf, htb⟩)
    · refine ⟨?_, htk2.trans (le_trans (by exact_mod_cast hk2) (Int.floor_le b))⟩
      have hk1' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      linarith
    · refine ⟨lt_of_le_of_lt ?_ htf, htb⟩
      exact_mod_cast hb_fl_nn

private lemma pairwiseDisjoint_ioc_unit (n : ℤ) :
    (Finset.Icc (1 : ℤ) n : Set ℤ).PairwiseDisjoint
      (fun k : ℤ ↦ Set.Ioc ((k : ℝ) - 1) (k : ℝ)) := by
  intro k₁ _ k₂ _ hne
  dsimp only [Function.onFun]
  rw [Set.disjoint_left]
  intro t ht1 ht2
  have h1 : ⌈t⌉ = k₁ := Int.ceil_eq_iff.mpr ⟨ht1.1, ht1.2⟩
  have h2 : ⌈t⌉ = k₂ := Int.ceil_eq_iff.mpr ⟨ht2.1, ht2.2⟩
  exact hne (h1.symm.trans h2)

private lemma setIntegral_ioc_unit_prod {Ω : Type*} (X : (ℤ × ℤ) → Ω → ℝ) (ω : Ω)
    (k₁ k₂ : ℤ) :
    ∫ t in Set.Ioc ((k₁ : ℝ) - 1) (k₁ : ℝ) ×ˢ Set.Ioc ((k₂ : ℝ) - 1) (k₂ : ℝ),
        X (⌈t.1⌉, ⌈t.2⌉) ω =
      X (k₁, k₂) ω := by
  have hcongr : ∀ t ∈ Set.Ioc ((k₁ : ℝ) - 1) (k₁ : ℝ) ×ˢ Set.Ioc ((k₂ : ℝ) - 1) (k₂ : ℝ),
      X (⌈t.1⌉, ⌈t.2⌉) ω = X (k₁, k₂) ω := fun t ht ↦ by
    rw [Int.ceil_eq_iff.mpr ⟨ht.1.1, ht.1.2⟩, Int.ceil_eq_iff.mpr ⟨ht.2.1, ht.2.2⟩]
  rw [setIntegral_congr_fun (measurableSet_Ioc.prod measurableSet_Ioc) hcongr,
    setIntegral_const, smul_eq_mul, measureReal_def]
  have hvol : (volume (Set.Ioc ((k₁ : ℝ) - 1) (k₁ : ℝ) ×ˢ Set.Ioc ((k₂ : ℝ) - 1) (k₂ : ℝ))).toReal =
      1 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioc,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith),
      ENNReal.toReal_ofReal (by linarith)]
    ring
  rw [hvol, one_mul]

private lemma setIntegral_ioc_unit_rem_prod {Ω : Type*} (X : (ℤ × ℤ) → Ω → ℝ) (ω : Ω)
    (k₁ : ℤ) (b₂ : ℝ) :
    ∫ t in Set.Ioc ((k₁ : ℝ) - 1) (k₁ : ℝ) ×ˢ Set.Ioc (⌊b₂⌋ : ℝ) b₂,
        X (⌈t.1⌉, ⌈t.2⌉) ω =
      max (b₂ - ⌊b₂⌋) 0 * X (k₁, ⌊b₂⌋ + 1) ω := by
  by_cases hlt : (⌊b₂⌋ : ℝ) < b₂
  · have hcongr : ∀ t ∈ Set.Ioc ((k₁ : ℝ) - 1) (k₁ : ℝ) ×ˢ Set.Ioc (⌊b₂⌋ : ℝ) b₂,
        X (⌈t.1⌉, ⌈t.2⌉) ω = X (k₁, ⌊b₂⌋ + 1) ω := fun t ht ↦ by
      have hc1 : ⌈t.1⌉ = k₁ := Int.ceil_eq_iff.mpr ⟨ht.1.1, ht.1.2⟩
      have hc2 : ⌈t.2⌉ = ⌊b₂⌋ + 1 := Int.ceil_eq_iff.mpr
        ⟨by push_cast; linarith [ht.2.1], by push_cast; linarith [ht.2.2, Int.lt_floor_add_one b₂]⟩
      rw [hc1, hc2]
    rw [setIntegral_congr_fun (measurableSet_Ioc.prod measurableSet_Ioc) hcongr,
      setIntegral_const, smul_eq_mul, measureReal_def]
    have hvol : (volume (Set.Ioc ((k₁ : ℝ) - 1) (k₁ : ℝ) ×ˢ Set.Ioc (⌊b₂⌋ : ℝ) b₂)).toReal =
        max (b₂ - ⌊b₂⌋) 0 := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioc,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith),
        ENNReal.toReal_ofReal (by linarith), max_eq_left (by linarith)]
      ring
    rw [hvol]
  · have hle : b₂ ≤ (⌊b₂⌋ : ℝ) := not_lt.mp hlt
    have hemp : Set.Ioc (⌊b₂⌋ : ℝ) b₂ = ∅ := Set.Ioc_eq_empty_of_le hle
    have hle' : b₂ - (⌊b₂⌋ : ℝ) ≤ 0 := sub_nonpos.mpr hle
    rw [hemp, Set.prod_empty, setIntegral_empty, max_eq_right hle', zero_mul]

private lemma setIntegral_ioc_rem_unit_prod {Ω : Type*} (X : (ℤ × ℤ) → Ω → ℝ) (ω : Ω)
    (b₁ : ℝ) (k₂ : ℤ) :
    ∫ t in Set.Ioc (⌊b₁⌋ : ℝ) b₁ ×ˢ Set.Ioc ((k₂ : ℝ) - 1) (k₂ : ℝ),
        X (⌈t.1⌉, ⌈t.2⌉) ω =
      max (b₁ - ⌊b₁⌋) 0 * X (⌊b₁⌋ + 1, k₂) ω := by
  by_cases hlt : (⌊b₁⌋ : ℝ) < b₁
  · have hcongr : ∀ t ∈ Set.Ioc (⌊b₁⌋ : ℝ) b₁ ×ˢ Set.Ioc ((k₂ : ℝ) - 1) (k₂ : ℝ),
        X (⌈t.1⌉, ⌈t.2⌉) ω = X (⌊b₁⌋ + 1, k₂) ω := fun t ht ↦ by
      have hc1 : ⌈t.1⌉ = ⌊b₁⌋ + 1 := Int.ceil_eq_iff.mpr
        ⟨by push_cast; linarith [ht.1.1], by push_cast; linarith [ht.1.2, Int.lt_floor_add_one b₁]⟩
      have hc2 : ⌈t.2⌉ = k₂ := Int.ceil_eq_iff.mpr ⟨ht.2.1, ht.2.2⟩
      rw [hc1, hc2]
    rw [setIntegral_congr_fun (measurableSet_Ioc.prod measurableSet_Ioc) hcongr,
      setIntegral_const, smul_eq_mul, measureReal_def]
    have hvol : (volume (Set.Ioc (⌊b₁⌋ : ℝ) b₁ ×ˢ Set.Ioc ((k₂ : ℝ) - 1) (k₂ : ℝ))).toReal =
        max (b₁ - ⌊b₁⌋) 0 := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioc,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith),
        ENNReal.toReal_ofReal (by linarith), max_eq_left (by linarith)]
      ring
    rw [hvol]
  · have hle : b₁ ≤ (⌊b₁⌋ : ℝ) := not_lt.mp hlt
    have hemp : Set.Ioc (⌊b₁⌋ : ℝ) b₁ = ∅ := Set.Ioc_eq_empty_of_le hle
    have hle' : b₁ - (⌊b₁⌋ : ℝ) ≤ 0 := sub_nonpos.mpr hle
    rw [hemp, Set.empty_prod, setIntegral_empty, max_eq_right hle', zero_mul]

private lemma setIntegral_ioc_rem_rem_prod {Ω : Type*} (X : (ℤ × ℤ) → Ω → ℝ) (ω : Ω)
    (b₁ b₂ : ℝ) :
    ∫ t in Set.Ioc (⌊b₁⌋ : ℝ) b₁ ×ˢ Set.Ioc (⌊b₂⌋ : ℝ) b₂,
        X (⌈t.1⌉, ⌈t.2⌉) ω =
      (b₁ - ⌊b₁⌋) * (b₂ - ⌊b₂⌋) * X (⌊b₁⌋ + 1, ⌊b₂⌋ + 1) ω := by
  have hb1 : (0 : ℝ) ≤ b₁ - ⌊b₁⌋ := sub_nonneg.mpr (Int.floor_le b₁)
  have hb2 : (0 : ℝ) ≤ b₂ - ⌊b₂⌋ := sub_nonneg.mpr (Int.floor_le b₂)
  by_cases h1 : (⌊b₁⌋ : ℝ) < b₁ <;> by_cases h2 : (⌊b₂⌋ : ℝ) < b₂
  · have hcongr : ∀ t ∈ Set.Ioc (⌊b₁⌋ : ℝ) b₁ ×ˢ Set.Ioc (⌊b₂⌋ : ℝ) b₂,
        X (⌈t.1⌉, ⌈t.2⌉) ω = X (⌊b₁⌋ + 1, ⌊b₂⌋ + 1) ω := fun t ht ↦ by
      have hc1 : ⌈t.1⌉ = ⌊b₁⌋ + 1 := Int.ceil_eq_iff.mpr
        ⟨by push_cast; linarith [ht.1.1], by push_cast; linarith [ht.1.2, Int.lt_floor_add_one b₁]⟩
      have hc2 : ⌈t.2⌉ = ⌊b₂⌋ + 1 := Int.ceil_eq_iff.mpr
        ⟨by push_cast; linarith [ht.2.1], by push_cast; linarith [ht.2.2, Int.lt_floor_add_one b₂]⟩
      rw [hc1, hc2]
    rw [setIntegral_congr_fun (measurableSet_Ioc.prod measurableSet_Ioc) hcongr,
      setIntegral_const, smul_eq_mul, measureReal_def]
    have hvol : (volume (Set.Ioc (⌊b₁⌋ : ℝ) b₁ ×ˢ Set.Ioc (⌊b₂⌋ : ℝ) b₂)).toReal =
        (b₁ - ⌊b₁⌋) * (b₂ - ⌊b₂⌋) := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioc,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal hb1, ENNReal.toReal_ofReal hb2]
    rw [hvol]
  · have hb2' : b₂ - (⌊b₂⌋ : ℝ) = 0 :=
      sub_eq_zero.mpr (le_antisymm (not_lt.mp h2) (Int.floor_le b₂))
    rw [Set.Ioc_eq_empty_of_le (not_lt.mp h2), Set.prod_empty, setIntegral_empty, hb2',
      mul_zero, zero_mul]
  · have hb1' : b₁ - (⌊b₁⌋ : ℝ) = 0 :=
      sub_eq_zero.mpr (le_antisymm (not_lt.mp h1) (Int.floor_le b₁))
    rw [Set.Ioc_eq_empty_of_le (not_lt.mp h1), Set.empty_prod, setIntegral_empty, hb1',
      zero_mul, zero_mul]
  · have hb1' : b₁ - (⌊b₁⌋ : ℝ) = 0 :=
      sub_eq_zero.mpr (le_antisymm (not_lt.mp h1) (Int.floor_le b₁))
    rw [Set.Ioc_eq_empty_of_le (not_lt.mp h1), Set.empty_prod, setIntegral_empty, hb1',
      zero_mul, zero_mul]

/-- Exact finite decomposition of the rectangular test-function integral `\eqref{Sphi}` for
$\phi = \mathbf{1}_{]\mathbf{0}, \mathbf{x}]}$ into the discrete partial sum `\eqref{Sgamma}` plus
fractional boundary slivers (Remark 3, `\label{remedge}`). -/
theorem scaledTestIntegral_rect_decomp {Ω : Type*} (X : (ℤ × ℤ) → Ω → ℝ)
    {lam gamma : ℝ} (hlam : 0 < lam) (x : PosQuad) (ω : Ω) :
    let φ : ℝ × ℝ → ℝ := (Set.Ioc (0 : ℝ) x.1.1 ×ˢ Set.Ioc (0 : ℝ) x.1.2).indicator 1
    let b₁ := lam * x.1.1
    let b₂ := lam ^ gamma * x.1.2
    scaledTestIntegral X lam gamma φ ω =
      partialSum X lam gamma x ω +
      (b₂ - ⌊b₂⌋) * ∑ k₁ ∈ intInterval1To b₁, X (k₁, ⌊b₂⌋ + 1) ω +
      (b₁ - ⌊b₁⌋) * ∑ k₂ ∈ intInterval1To b₂, X (⌊b₁⌋ + 1, k₂) ω +
      (b₁ - ⌊b₁⌋) * (b₂ - ⌊b₂⌋) * X (⌊b₁⌋ + 1, ⌊b₂⌋ + 1) ω := by
  intro φ b₁ b₂
  have hb₁ : 0 ≤ b₁ := (mul_pos hlam x.2.1).le
  have hb₂ : 0 ≤ b₂ := (mul_pos (Real.rpow_pos_of_pos hlam gamma) x.2.2).le
  have hpre : (fun t : ℝ × ℝ ↦ (lam⁻¹ * t.1, lam ^ (-gamma) * t.2)) ⁻¹'
      (Set.Ioc (0 : ℝ) x.1.1 ×ˢ Set.Ioc (0 : ℝ) x.1.2) =
      Set.Ioc (0 : ℝ) b₁ ×ˢ Set.Ioc (0 : ℝ) b₂ := by
    ext t
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_Ioc, b₁, b₂]
    have hlg : 0 < lam ^ gamma := Real.rpow_pos_of_pos hlam gamma
    constructor <;> rintro ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩
    · rw [Real.rpow_neg hlam.le] at h2a h2b
      exact ⟨⟨(mul_pos_iff_of_pos_left (inv_pos.mpr hlam)).mp h1a,
          (inv_mul_le_iff₀ hlam).mp h1b⟩,
        ⟨(mul_pos_iff_of_pos_left (inv_pos.mpr hlg)).mp h2a,
          (inv_mul_le_iff₀ hlg).mp h2b⟩⟩
    · rw [Real.rpow_neg hlam.le]
      exact ⟨⟨mul_pos (inv_pos.mpr hlam) h1a, (inv_mul_le_iff₀ hlam).mpr h1b⟩,
        ⟨mul_pos (inv_pos.mpr hlg) h2a, (inv_mul_le_iff₀ hlg).mpr h2b⟩⟩
  have hfun_eq : (fun t : ℝ × ℝ ↦ φ (lam⁻¹ * t.1, lam ^ (-gamma) * t.2) * X (⌈t.1⌉, ⌈t.2⌉) ω) =
      (Set.Ioc (0 : ℝ) b₁ ×ˢ Set.Ioc (0 : ℝ) b₂).indicator (fun t ↦ X (⌈t.1⌉, ⌈t.2⌉) ω) := by
    ext t
    dsimp only [φ]
    by_cases ht : t ∈ Set.Ioc (0 : ℝ) b₁ ×ˢ Set.Ioc (0 : ℝ) b₂
    · have ht' : (lam⁻¹ * t.1, lam ^ (-gamma) * t.2) ∈
          Set.Ioc (0 : ℝ) x.1.1 ×ˢ Set.Ioc (0 : ℝ) x.1.2 := by
        simpa only [← hpre, Set.mem_preimage] using ht
      simp [ht, ht']
    · have ht' : (lam⁻¹ * t.1, lam ^ (-gamma) * t.2) ∉
          Set.Ioc (0 : ℝ) x.1.1 ×ˢ Set.Ioc (0 : ℝ) x.1.2 := by
        simpa only [← hpre, Set.mem_preimage] using ht
      simp [ht, ht']
  rw [scaledTestIntegral_def, hfun_eq,
    integral_indicator (measurableSet_Ioc.prod measurableSet_Ioc)]
  let U₁ : Set ℝ := ⋃ k₁ ∈ Finset.Icc (1 : ℤ) ⌊b₁⌋, Set.Ioc ((k₁ : ℝ) - 1) (k₁ : ℝ)
  let U₂ : Set ℝ := ⋃ k₂ ∈ Finset.Icc (1 : ℤ) ⌊b₂⌋, Set.Ioc ((k₂ : ℝ) - 1) (k₂ : ℝ)
  let R₁ : Set ℝ := Set.Ioc (⌊b₁⌋ : ℝ) b₁
  let R₂ : Set ℝ := Set.Ioc (⌊b₂⌋ : ℝ) b₂
  have hU₁_meas : MeasurableSet U₁ :=
    Finset.measurableSet_biUnion _ fun _ _ ↦ measurableSet_Ioc
  have hU₂_meas : MeasurableSet U₂ :=
    Finset.measurableSet_biUnion _ fun _ _ ↦ measurableSet_Ioc
  have hdisj₁ : Disjoint U₁ R₁ := by
    rw [Set.disjoint_left]
    intro t htU htR
    simp only [U₁, Set.mem_iUnion, Finset.mem_Icc, exists_prop] at htU
    rcases htU with ⟨k, ⟨_, hk2⟩, _, htk⟩
    have : (k : ℝ) ≤ (⌊b₁⌋ : ℝ) := by exact_mod_cast hk2
    linarith [htR.1]
  have hdisj₂ : Disjoint U₂ R₂ := by
    rw [Set.disjoint_left]
    intro t htU htR
    simp only [U₂, Set.mem_iUnion, Finset.mem_Icc, exists_prop] at htU
    rcases htU with ⟨k, ⟨_, hk2⟩, _, htk⟩
    have : (k : ℝ) ≤ (⌊b₂⌋ : ℝ) := by exact_mod_cast hk2
    linarith [htR.1]
  have hU₁U₂_int : IntegrableOn (fun t : ℝ × ℝ ↦ X (⌈t.1⌉, ⌈t.2⌉) ω) (U₁ ×ˢ U₂) volume := by
    have hpre_eq : U₁ ×ˢ U₂ =
        ⋃ p ∈ intInterval1To b₁ ×ˢ intInterval1To b₂,
          Set.Ioc ((p.1 : ℝ) - 1) (p.1 : ℝ) ×ˢ Set.Ioc ((p.2 : ℝ) - 1) (p.2 : ℝ) := by
      ext t
      simp only [U₁, U₂, intInterval1To_def, Set.mem_prod, Set.mem_iUnion, Finset.mem_product,
        Finset.mem_Icc, exists_prop]
      exact ⟨fun ⟨⟨k₁, hk1, ht1⟩, ⟨k₂, hk2, ht2⟩⟩ ↦ ⟨(k₁, k₂), ⟨hk1, hk2⟩, ht1, ht2⟩,
        fun ⟨p, ⟨hp1, hp2⟩, ht1, ht2⟩ ↦ ⟨⟨p.1, hp1, ht1⟩, ⟨p.2, hp2, ht2⟩⟩⟩
    rw [hpre_eq]
    refine integrableOn_finset_iUnion.mpr fun p _ ↦ ?_
    have hvol : volume (Set.Ioc ((p.1 : ℝ) - 1) (p.1 : ℝ) ×ˢ
        Set.Ioc ((p.2 : ℝ) - 1) (p.2 : ℝ)) < ∞ := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioc]
      exact ENNReal.mul_lt_top (by simp) (by simp)
    have hc : IntegrableOn (fun _ : ℝ × ℝ ↦ X (p.1, p.2) ω)
        (Set.Ioc ((p.1 : ℝ) - 1) (p.1 : ℝ) ×ˢ Set.Ioc ((p.2 : ℝ) - 1) (p.2 : ℝ)) volume :=
      integrableOn_const hvol.ne
    exact hc.congr_fun
      (fun t ht ↦ by rw [Int.ceil_eq_iff.mpr ⟨ht.1.1, ht.1.2⟩,
        Int.ceil_eq_iff.mpr ⟨ht.2.1, ht.2.2⟩]) (measurableSet_Ioc.prod measurableSet_Ioc)
  have hU₁R₂_int : IntegrableOn (fun t : ℝ × ℝ ↦ X (⌈t.1⌉, ⌈t.2⌉) ω) (U₁ ×ˢ R₂) volume := by
    have hpre_eq : U₁ ×ˢ R₂ =
        ⋃ k₁ ∈ intInterval1To b₁, Set.Ioc ((k₁ : ℝ) - 1) (k₁ : ℝ) ×ˢ R₂ := by
      ext t
      simp only [U₁, intInterval1To_def, Set.mem_prod, Set.mem_iUnion, Finset.mem_Icc, exists_prop]
      exact ⟨fun ⟨⟨k₁, hk1, ht1⟩, ht2⟩ ↦ ⟨k₁, hk1, ht1, ht2⟩,
        fun ⟨k₁, hk1, ht1, ht2⟩ ↦ ⟨⟨k₁, hk1, ht1⟩, ht2⟩⟩
    rw [hpre_eq]
    refine integrableOn_finset_iUnion.mpr fun k₁ _ ↦ ?_
    have hvol : volume (Set.Ioc ((k₁ : ℝ) - 1) (k₁ : ℝ) ×ˢ R₂) < ∞ := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioc]
      exact ENNReal.mul_lt_top (by simp) (by simp)
    by_cases hlt : (⌊b₂⌋ : ℝ) < b₂
    · have hc : IntegrableOn (fun _ : ℝ × ℝ ↦ X (k₁, ⌊b₂⌋ + 1) ω)
          (Set.Ioc ((k₁ : ℝ) - 1) (k₁ : ℝ) ×ˢ R₂) volume := integrableOn_const hvol.ne
      exact hc.congr_fun
        (fun t ht ↦ by
          dsimp only [R₂] at ht
          have hc1 : ⌈t.1⌉ = k₁ := Int.ceil_eq_iff.mpr ⟨ht.1.1, ht.1.2⟩
          have hc2 : ⌈t.2⌉ = ⌊b₂⌋ + 1 := Int.ceil_eq_iff.mpr
            ⟨by push_cast; linarith [ht.2.1],
              by push_cast; linarith [ht.2.2, Int.lt_floor_add_one b₂]⟩
          rw [hc1, hc2])
        (measurableSet_Ioc.prod measurableSet_Ioc)
    · rw [show R₂ = ∅ from Set.Ioc_eq_empty_of_le (not_lt.mp hlt), Set.prod_empty]
      exact integrableOn_empty
  have hR₁U₂_int : IntegrableOn (fun t : ℝ × ℝ ↦ X (⌈t.1⌉, ⌈t.2⌉) ω) (R₁ ×ˢ U₂) volume := by
    have hpre_eq : R₁ ×ˢ U₂ =
        ⋃ k₂ ∈ intInterval1To b₂, R₁ ×ˢ Set.Ioc ((k₂ : ℝ) - 1) (k₂ : ℝ) := by
      ext t
      simp only [U₂, intInterval1To_def, Set.mem_prod, Set.mem_iUnion, Finset.mem_Icc, exists_prop]
      exact ⟨fun ⟨ht1, ⟨k₂, hk2, ht2⟩⟩ ↦ ⟨k₂, hk2, ht1, ht2⟩,
        fun ⟨k₂, hk2, ht1, ht2⟩ ↦ ⟨ht1, ⟨k₂, hk2, ht2⟩⟩⟩
    rw [hpre_eq]
    refine integrableOn_finset_iUnion.mpr fun k₂ _ ↦ ?_
    have hvol : volume (R₁ ×ˢ Set.Ioc ((k₂ : ℝ) - 1) (k₂ : ℝ)) < ∞ := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioc]
      exact ENNReal.mul_lt_top (by simp) (by simp)
    by_cases hlt : (⌊b₁⌋ : ℝ) < b₁
    · have hc : IntegrableOn (fun _ : ℝ × ℝ ↦ X (⌊b₁⌋ + 1, k₂) ω)
          (R₁ ×ˢ Set.Ioc ((k₂ : ℝ) - 1) (k₂ : ℝ)) volume := integrableOn_const hvol.ne
      exact hc.congr_fun
        (fun t ht ↦ by
          dsimp only [R₁] at ht
          have hc1 : ⌈t.1⌉ = ⌊b₁⌋ + 1 := Int.ceil_eq_iff.mpr
            ⟨by push_cast; linarith [ht.1.1],
              by push_cast; linarith [ht.1.2, Int.lt_floor_add_one b₁]⟩
          have hc2 : ⌈t.2⌉ = k₂ := Int.ceil_eq_iff.mpr ⟨ht.2.1, ht.2.2⟩
          rw [hc1, hc2])
        (measurableSet_Ioc.prod measurableSet_Ioc)
    · rw [show R₁ = ∅ from Set.Ioc_eq_empty_of_le (not_lt.mp hlt), Set.empty_prod]
      exact integrableOn_empty
  have hR₁R₂_int : IntegrableOn (fun t : ℝ × ℝ ↦ X (⌈t.1⌉, ⌈t.2⌉) ω) (R₁ ×ˢ R₂) volume := by
    by_cases h1 : (⌊b₁⌋ : ℝ) < b₁ <;> by_cases h2 : (⌊b₂⌋ : ℝ) < b₂
    · have hvol : volume (R₁ ×ˢ R₂) < ∞ := by
        rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioc]
        exact ENNReal.mul_lt_top (by simp) (by simp)
      have hc : IntegrableOn (fun _ : ℝ × ℝ ↦ X (⌊b₁⌋ + 1, ⌊b₂⌋ + 1) ω)
          (R₁ ×ˢ R₂) volume := integrableOn_const hvol.ne
      exact hc.congr_fun
        (fun t ht ↦ by
          dsimp only [R₁, R₂] at ht
          have hc1 : ⌈t.1⌉ = ⌊b₁⌋ + 1 := Int.ceil_eq_iff.mpr
            ⟨by push_cast; linarith [ht.1.1],
              by push_cast; linarith [ht.1.2, Int.lt_floor_add_one b₁]⟩
          have hc2 : ⌈t.2⌉ = ⌊b₂⌋ + 1 := Int.ceil_eq_iff.mpr
            ⟨by push_cast; linarith [ht.2.1],
              by push_cast; linarith [ht.2.2, Int.lt_floor_add_one b₂]⟩
          rw [hc1, hc2])
        (measurableSet_Ioc.prod measurableSet_Ioc)
    · rw [show R₂ = ∅ from Set.Ioc_eq_empty_of_le (not_lt.mp h2), Set.prod_empty]
      exact integrableOn_empty
    · rw [show R₁ = ∅ from Set.Ioc_eq_empty_of_le (not_lt.mp h1), Set.empty_prod]
      exact integrableOn_empty
    · rw [show R₁ = ∅ from Set.Ioc_eq_empty_of_le (not_lt.mp h1), Set.empty_prod]
      exact integrableOn_empty
  have hsplit_top : Set.Ioc (0 : ℝ) b₁ ×ˢ Set.Ioc (0 : ℝ) b₂ =
      ((U₁ ×ˢ U₂) ∪ (U₁ ×ˢ R₂)) ∪ ((R₁ ×ˢ U₂) ∪ (R₁ ×ˢ R₂)) := by
    rw [ioc_zero_decomp b₁ hb₁, ioc_zero_decomp b₂ hb₂, Set.union_prod, Set.prod_union,
      Set.prod_union]
  have hd_top : Disjoint (U₁ ×ˢ U₂ ∪ U₁ ×ˢ R₂) (R₁ ×ˢ U₂ ∪ R₁ ×ˢ R₂) :=
    Set.disjoint_left.mpr fun t htL htR ↦
      Set.disjoint_left.mp hdisj₁ (htL.elim (fun h ↦ h.1) (fun h ↦ h.1))
        (htR.elim (fun h ↦ h.1) (fun h ↦ h.1))
  have hd_u1 : Disjoint (U₁ ×ˢ U₂) (U₁ ×ˢ R₂) :=
    Set.disjoint_left.mpr fun t ht1 ht2 ↦ Set.disjoint_left.mp hdisj₂ ht1.2 ht2.2
  have hd_r1 : Disjoint (R₁ ×ˢ U₂) (R₁ ×ˢ R₂) :=
    Set.disjoint_left.mpr fun t ht1 ht2 ↦ Set.disjoint_left.mp hdisj₂ ht1.2 ht2.2
  rw [hsplit_top, setIntegral_union hd_top
      ((measurableSet_Ioc.prod hU₂_meas).union (measurableSet_Ioc.prod measurableSet_Ioc))
      (hU₁U₂_int.union hU₁R₂_int) (hR₁U₂_int.union hR₁R₂_int),
    setIntegral_union hd_u1 (hU₁_meas.prod measurableSet_Ioc) hU₁U₂_int hU₁R₂_int,
    setIntegral_union hd_r1 (measurableSet_Ioc.prod measurableSet_Ioc) hR₁U₂_int hR₁R₂_int]
  have hterm1 : ∫ t in U₁ ×ˢ U₂, X (⌈t.1⌉, ⌈t.2⌉) ω = partialSum X lam gamma x ω := by
    have hpre_eq : U₁ ×ˢ U₂ =
        ⋃ p ∈ rectIndexSet b₁ b₂,
          Set.Ioc ((p.1 : ℝ) - 1) (p.1 : ℝ) ×ˢ Set.Ioc ((p.2 : ℝ) - 1) (p.2 : ℝ) := by
      ext t
      simp only [U₁, U₂, rectIndexSet_def, intInterval1To_def, Set.mem_prod, Set.mem_iUnion,
        Finset.mem_product, Finset.mem_Icc, exists_prop]
      exact ⟨fun ⟨⟨k₁, hk1, ht1⟩, ⟨k₂, hk2, ht2⟩⟩ ↦ ⟨(k₁, k₂), ⟨hk1, hk2⟩, ht1, ht2⟩,
        fun ⟨p, ⟨hp1, hp2⟩, ht1, ht2⟩ ↦ ⟨⟨p.1, hp1, ht1⟩, ⟨p.2, hp2, ht2⟩⟩⟩
    have hpd : (rectIndexSet b₁ b₂ : Set (ℤ × ℤ)).PairwiseDisjoint
        (fun p : ℤ × ℤ ↦
          Set.Ioc ((p.1 : ℝ) - 1) (p.1 : ℝ) ×ˢ Set.Ioc ((p.2 : ℝ) - 1) (p.2 : ℝ)) := by
      intro p₁ _ p₂ _ hne
      dsimp only [Function.onFun]
      rw [Set.disjoint_left]
      intro t ht1 ht2
      have h1 : (⌈t.1⌉, ⌈t.2⌉) = p₁ := Prod.ext
        (Int.ceil_eq_iff.mpr ⟨ht1.1.1, ht1.1.2⟩) (Int.ceil_eq_iff.mpr ⟨ht1.2.1, ht1.2.2⟩)
      have h2 : (⌈t.1⌉, ⌈t.2⌉) = p₂ := Prod.ext
        (Int.ceil_eq_iff.mpr ⟨ht2.1.1, ht2.1.2⟩) (Int.ceil_eq_iff.mpr ⟨ht2.2.1, ht2.2.2⟩)
      exact hne (h1.symm.trans h2)
    rw [hpre_eq, integral_biUnion_finset _ (fun _ _ ↦ measurableSet_Ioc.prod measurableSet_Ioc) hpd
      (fun p hp ↦ hU₁U₂_int.mono_set (fun t ht ↦ by
        have hp' : p ∈ rectIndexSet b₁ b₂ := hp
        rw [rectIndexSet_def, Finset.mem_product, intInterval1To_def, intInterval1To_def] at hp'
        exact ⟨Set.mem_biUnion hp'.1 ht.1, Set.mem_biUnion hp'.2 ht.2⟩))]
    rw [partialSum_def]
    refine Finset.sum_congr rfl fun p _ ↦ setIntegral_ioc_unit_prod X ω p.1 p.2
  have hterm2 : ∫ t in U₁ ×ˢ R₂, X (⌈t.1⌉, ⌈t.2⌉) ω =
      (b₂ - ⌊b₂⌋) * ∑ k₁ ∈ intInterval1To b₁, X (k₁, ⌊b₂⌋ + 1) ω := by
    have hpre_eq : U₁ ×ˢ R₂ =
        ⋃ k₁ ∈ intInterval1To b₁, Set.Ioc ((k₁ : ℝ) - 1) (k₁ : ℝ) ×ˢ R₂ := by
      ext t
      simp only [U₁, intInterval1To_def, Set.mem_prod, Set.mem_iUnion, Finset.mem_Icc, exists_prop]
      exact ⟨fun ⟨⟨k₁, hk1, ht1⟩, ht2⟩ ↦ ⟨k₁, hk1, ht1, ht2⟩,
        fun ⟨k₁, hk1, ht1, ht2⟩ ↦ ⟨⟨k₁, hk1, ht1⟩, ht2⟩⟩
    have hpd : (intInterval1To b₁ : Set ℤ).PairwiseDisjoint
        (fun k₁ : ℤ ↦ Set.Ioc ((k₁ : ℝ) - 1) (k₁ : ℝ) ×ˢ R₂) := by
      intro k₁ h1 k₂ h2 hne
      dsimp only [Function.onFun]
      refine Set.disjoint_left.mpr fun t ht1 ht2 ↦ ?_
      have hd := Set.disjoint_left.mp (pairwiseDisjoint_ioc_unit ⌊b₁⌋
        (by simpa [intInterval1To_def] using h1) (by simpa [intInterval1To_def] using h2) hne)
      exact hd ht1.1 ht2.1
    rw [hpre_eq, integral_biUnion_finset _ (fun _ _ ↦ measurableSet_Ioc.prod measurableSet_Ioc) hpd
      (fun k₁ hk₁ ↦ hU₁R₂_int.mono_set (fun t ht ↦ by
        rw [intInterval1To_def] at hk₁
        exact ⟨Set.mem_biUnion hk₁ ht.1, ht.2⟩))]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
    rw [setIntegral_ioc_unit_rem_prod, max_eq_left (sub_nonneg.mpr (Int.floor_le b₂))]
  have hterm3 : ∫ t in R₁ ×ˢ U₂, X (⌈t.1⌉, ⌈t.2⌉) ω =
      (b₁ - ⌊b₁⌋) * ∑ k₂ ∈ intInterval1To b₂, X (⌊b₁⌋ + 1, k₂) ω := by
    have hpre_eq : R₁ ×ˢ U₂ =
        ⋃ k₂ ∈ intInterval1To b₂, R₁ ×ˢ Set.Ioc ((k₂ : ℝ) - 1) (k₂ : ℝ) := by
      ext t
      simp only [U₂, intInterval1To_def, Set.mem_prod, Set.mem_iUnion, Finset.mem_Icc, exists_prop]
      exact ⟨fun ⟨ht1, ⟨k₂, hk2, ht2⟩⟩ ↦ ⟨k₂, hk2, ht1, ht2⟩,
        fun ⟨k₂, hk2, ht1, ht2⟩ ↦ ⟨ht1, ⟨k₂, hk2, ht2⟩⟩⟩
    have hpd : (intInterval1To b₂ : Set ℤ).PairwiseDisjoint
        (fun k₂ : ℤ ↦ R₁ ×ˢ Set.Ioc ((k₂ : ℝ) - 1) (k₂ : ℝ)) := by
      intro k₁ h1 k₂ h2 hne
      dsimp only [Function.onFun]
      refine Set.disjoint_left.mpr fun t ht1 ht2 ↦ ?_
      have hd := Set.disjoint_left.mp (pairwiseDisjoint_ioc_unit ⌊b₂⌋
        (by simpa [intInterval1To_def] using h1) (by simpa [intInterval1To_def] using h2) hne)
      exact hd ht1.2 ht2.2
    rw [hpre_eq, integral_biUnion_finset _ (fun _ _ ↦ measurableSet_Ioc.prod measurableSet_Ioc) hpd
      (fun k₂ hk₂ ↦ hR₁U₂_int.mono_set (fun t ht ↦ by
        rw [intInterval1To_def] at hk₂
        exact ⟨ht.1, Set.mem_biUnion hk₂ ht.2⟩))]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
    rw [setIntegral_ioc_rem_unit_prod, max_eq_left (sub_nonneg.mpr (Int.floor_le b₁))]
  have hterm4 : ∫ t in R₁ ×ˢ R₂, X (⌈t.1⌉, ⌈t.2⌉) ω =
      (b₁ - ⌊b₁⌋) * (b₂ - ⌊b₂⌋) * X (⌊b₁⌋ + 1, ⌊b₂⌋ + 1) ω :=
    setIntegral_ioc_rem_rem_prod X ω b₁ b₂
  rw [hterm1, hterm2, hterm3, hterm4]
  ring

/-- When $\lambda x_1, \lambda^\gamma x_2 \in \mathbb{N}$, the integral `\eqref{Sphi}` for
$\phi = \mathbf{1}_{]\mathbf{0}, \mathbf{x}]}$ agrees identically with `partialSum`
`\eqref{Sgamma}` (Remark 3, `\label{remedge}`). -/
theorem scaledTestIntegral_eq_partialSum_of_nat {Ω : Type*} (X : (ℤ × ℤ) → Ω → ℝ)
    {lam gamma : ℝ} (hlam : 0 < lam) (x : PosQuad) (ω : Ω)
    (h1 : ∃ n₁ : ℕ, lam * x.1.1 = n₁) (h2 : ∃ n₂ : ℕ, lam ^ gamma * x.1.2 = n₂) :
    let φ : ℝ × ℝ → ℝ := (Set.Ioc (0 : ℝ) x.1.1 ×ˢ Set.Ioc (0 : ℝ) x.1.2).indicator 1
    scaledTestIntegral X lam gamma φ ω = partialSum X lam gamma x ω := by
  intro φ
  rcases h1 with ⟨n₁, hn1⟩
  rcases h2 with ⟨n₂, hn2⟩
  have hf1 : (⌊lam * x.1.1⌋ : ℝ) = lam * x.1.1 := by rw [hn1]; norm_cast; exact Int.floor_natCast n₁
  have hf2 : (⌊lam ^ gamma * x.1.2⌋ : ℝ) = lam ^ gamma * x.1.2 := by
    rw [hn2]; norm_cast; exact Int.floor_natCast n₂
  rw [scaledTestIntegral_rect_decomp X hlam x ω]
  simp [hf1, hf2]

/-- For every $\lambda > 0$, $\gamma > 0$, and $\mathbf{x} \in \mathbb{R}^2_+$, `partialSum`
`\eqref{Sgamma}` equals `scaledTestIntegral` `\eqref{Sphi}` for the grid-aligned indicator
$\phi_\lambda(\mathbf{t}) = \mathbf{1}_{]0, \lfloor \lambda x_1 \rfloor / \lambda] \times
]0, \lfloor \lambda^\gamma x_2 \rfloor / \lambda^\gamma]}(\mathbf{t})$ (Remark 3). -/
theorem scaledTestIntegral_eq_partialSum_snapped {Ω : Type*} (X : (ℤ × ℤ) → Ω → ℝ)
    {lam gamma : ℝ} (hlam : 0 < lam) (x : PosQuad) (ω : Ω) :
    let n₁ : ℝ := ⌊lam * x.1.1⌋
    let n₂ : ℝ := ⌊lam ^ gamma * x.1.2⌋
    let φ : ℝ × ℝ → ℝ :=
      (Set.Ioc (0 : ℝ) (n₁ / lam) ×ˢ Set.Ioc (0 : ℝ) (n₂ / lam ^ gamma)).indicator 1
    scaledTestIntegral X lam gamma φ ω = partialSum X lam gamma x ω := by
  intro n₁ n₂ φ
  have hb₁ : 0 ≤ lam * x.1.1 := (mul_pos hlam x.2.1).le
  have hb₂ : 0 ≤ lam ^ gamma * x.1.2 := (mul_pos (Real.rpow_pos_of_pos hlam gamma) x.2.2).le
  have hm₁ : ⌊n₁ / lam * lam⌋ = ⌊lam * x.1.1⌋ := by
    rw [div_mul_cancel₀ _ hlam.ne']
    exact Int.floor_intCast _
  have hm₂ : ⌊n₂ / lam ^ gamma * lam ^ gamma⌋ = ⌊lam ^ gamma * x.1.2⌋ := by
    rw [div_mul_cancel₀ _ (Real.rpow_pos_of_pos hlam gamma).ne']
    exact Int.floor_intCast _
  have hpre : (fun t : ℝ × ℝ ↦ (lam⁻¹ * t.1, lam ^ (-gamma) * t.2)) ⁻¹'
      (Set.Ioc (0 : ℝ) (n₁ / lam) ×ˢ Set.Ioc (0 : ℝ) (n₂ / lam ^ gamma)) =
      Set.Ioc (0 : ℝ) n₁ ×ˢ Set.Ioc (0 : ℝ) n₂ := by
    ext t
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_Ioc]
    have hlg : 0 < lam ^ gamma := Real.rpow_pos_of_pos hlam gamma
    constructor <;> rintro ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩
    · rw [Real.rpow_neg hlam.le] at h2a h2b
      refine ⟨⟨(mul_pos_iff_of_pos_left (inv_pos.mpr hlam)).mp h1a, ?_⟩,
        ⟨(mul_pos_iff_of_pos_left (inv_pos.mpr hlg)).mp h2a, ?_⟩⟩
      · simpa only [mul_div_cancel₀ _ hlam.ne'] using (inv_mul_le_iff₀ hlam).mp h1b
      · simpa only [mul_div_cancel₀ _ hlg.ne'] using (inv_mul_le_iff₀ hlg).mp h2b
    · rw [Real.rpow_neg hlam.le]
      refine ⟨⟨mul_pos (inv_pos.mpr hlam) h1a, ?_⟩, ⟨mul_pos (inv_pos.mpr hlg) h2a, ?_⟩⟩
      · exact (inv_mul_le_iff₀ hlam).mpr (by simpa only [mul_div_cancel₀ _ hlam.ne'] using h1b)
      · exact (inv_mul_le_iff₀ hlg).mpr (by simpa only [mul_div_cancel₀ _ hlg.ne'] using h2b)
  have hfun_eq : (fun t : ℝ × ℝ ↦ φ (lam⁻¹ * t.1, lam ^ (-gamma) * t.2) * X (⌈t.1⌉, ⌈t.2⌉) ω) =
      (Set.Ioc (0 : ℝ) n₁ ×ˢ Set.Ioc (0 : ℝ) n₂).indicator (fun t ↦ X (⌈t.1⌉, ⌈t.2⌉) ω) := by
    ext t
    dsimp only [φ]
    by_cases ht : t ∈ Set.Ioc (0 : ℝ) n₁ ×ˢ Set.Ioc (0 : ℝ) n₂
    · have ht' : (lam⁻¹ * t.1, lam ^ (-gamma) * t.2) ∈
          Set.Ioc (0 : ℝ) (n₁ / lam) ×ˢ Set.Ioc (0 : ℝ) (n₂ / lam ^ gamma) := by
        simpa only [← hpre, Set.mem_preimage] using ht
      simp [ht, ht']
    · have ht' : (lam⁻¹ * t.1, lam ^ (-gamma) * t.2) ∉
          Set.Ioc (0 : ℝ) (n₁ / lam) ×ˢ Set.Ioc (0 : ℝ) (n₂ / lam ^ gamma) := by
        simpa only [← hpre, Set.mem_preimage] using ht
      simp [ht, ht']
  rw [scaledTestIntegral_def, hfun_eq,
    integral_indicator (measurableSet_Ioc.prod measurableSet_Ioc)]
  have hdecomp1 : Set.Ioc (0 : ℝ) n₁ =
      ⋃ k₁ ∈ intInterval1To (lam * x.1.1), Set.Ioc ((k₁ : ℝ) - 1) (k₁ : ℝ) := by
    have h0 : (0 : ℝ) ≤ n₁ := Int.cast_nonneg (Int.floor_nonneg.mpr hb₁)
    have h := ioc_zero_decomp n₁ h0
    have hfl : ⌊n₁⌋ = ⌊lam * x.1.1⌋ := Int.floor_intCast _
    rw [hfl, Set.Ioc_self, Set.union_empty] at h
    simpa only [intInterval1To_def] using h
  have hdecomp2 : Set.Ioc (0 : ℝ) n₂ =
      ⋃ k₂ ∈ intInterval1To (lam ^ gamma * x.1.2), Set.Ioc ((k₂ : ℝ) - 1) (k₂ : ℝ) := by
    have h0 : (0 : ℝ) ≤ n₂ := Int.cast_nonneg (Int.floor_nonneg.mpr hb₂)
    have h := ioc_zero_decomp n₂ h0
    have hfl : ⌊n₂⌋ = ⌊lam ^ gamma * x.1.2⌋ := Int.floor_intCast _
    rw [hfl, Set.Ioc_self, Set.union_empty] at h
    simpa only [intInterval1To_def] using h
  have hprod_eq : Set.Ioc (0 : ℝ) n₁ ×ˢ Set.Ioc (0 : ℝ) n₂ =
      ⋃ p ∈ rectIndexSet (lam * x.1.1) (lam ^ gamma * x.1.2),
        Set.Ioc ((p.1 : ℝ) - 1) (p.1 : ℝ) ×ˢ Set.Ioc ((p.2 : ℝ) - 1) (p.2 : ℝ) := by
    rw [hdecomp1, hdecomp2]
    ext t
    simp only [rectIndexSet_def, Set.mem_prod, Set.mem_iUnion, Finset.mem_product, exists_prop]
    exact ⟨fun ⟨⟨k₁, hk1, ht1⟩, ⟨k₂, hk2, ht2⟩⟩ ↦ ⟨(k₁, k₂), ⟨hk1, hk2⟩, ht1, ht2⟩,
      fun ⟨p, ⟨hp1, hp2⟩, ht1, ht2⟩ ↦ ⟨⟨p.1, hp1, ht1⟩, ⟨p.2, hp2, ht2⟩⟩⟩
  have hpd : (rectIndexSet (lam * x.1.1) (lam ^ gamma * x.1.2) : Set (ℤ × ℤ)).PairwiseDisjoint
      (fun p : ℤ × ℤ ↦
        Set.Ioc ((p.1 : ℝ) - 1) (p.1 : ℝ) ×ˢ Set.Ioc ((p.2 : ℝ) - 1) (p.2 : ℝ)) := by
    intro p₁ _ p₂ _ hne
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    intro t ht1 ht2
    have h1 : (⌈t.1⌉, ⌈t.2⌉) = p₁ := Prod.ext
      (Int.ceil_eq_iff.mpr ⟨ht1.1.1, ht1.1.2⟩) (Int.ceil_eq_iff.mpr ⟨ht1.2.1, ht1.2.2⟩)
    have h2 : (⌈t.1⌉, ⌈t.2⌉) = p₂ := Prod.ext
      (Int.ceil_eq_iff.mpr ⟨ht2.1.1, ht2.1.2⟩) (Int.ceil_eq_iff.mpr ⟨ht2.2.1, ht2.2.2⟩)
    exact hne (h1.symm.trans h2)
  rw [hprod_eq, integral_biUnion_finset _ (fun _ _ ↦ measurableSet_Ioc.prod measurableSet_Ioc) hpd
    (fun p _ ↦ by
      have hvol : volume (Set.Ioc ((p.1 : ℝ) - 1) (p.1 : ℝ) ×ˢ
          Set.Ioc ((p.2 : ℝ) - 1) (p.2 : ℝ)) < ∞ := by
        rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioc]
        exact ENNReal.mul_lt_top (by simp) (by simp)
      have hc : IntegrableOn (fun _ : ℝ × ℝ ↦ X (p.1, p.2) ω)
          (Set.Ioc ((p.1 : ℝ) - 1) (p.1 : ℝ) ×ˢ Set.Ioc ((p.2 : ℝ) - 1) (p.2 : ℝ)) volume :=
        integrableOn_const hvol.ne
      exact hc.congr_fun
        (fun t ht ↦ by rw [Int.ceil_eq_iff.mpr ⟨ht.1.1, ht.1.2⟩,
          Int.ceil_eq_iff.mpr ⟨ht.2.1, ht.2.2⟩])
        (measurableSet_Ioc.prod measurableSet_Ioc)), partialSum_def]
  exact Finset.sum_congr rfl fun p _ ↦ setIntegral_ioc_unit_prod X ω p.1 p.2

/-- Remark 4 (`\label{remincong}`): under `AssumptionFLRD` with $\upsilon_1 \ne \upsilon_2$, the
fastest small-frequency growth direction (the spectral dependence axis) coincides with one of the
coordinate axes:
- if $\upsilon_1 < \upsilon_2$, then $r^{\upsilon_2} f(0, r) \to L(0, 1) > 0$ as $r \to 0^+$, while
  $f(r e_1, r e_2) / f(0, r) \to 0$ along every ray $\mathbf{e} = (e_1, e_2)$ with $e_1 \ne 0$;
- if $\upsilon_2 < \upsilon_1$, then $r^{\upsilon_1} f(r, 0) \to L(1, 0) > 0$ as $r \to 0^+$, while
  $f(r e_1, r e_2) / f(r, 0) \to 0$ along every ray $\mathbf{e} = (e_1, e_2)$ with $e_2 \ne 0$. -/
theorem remIncong {v₁ v₂ : ℝ} {L f : ℝ × ℝ → ℝ} (hF : AssumptionFLRD v₁ v₂ L f) :
    (v₁ < v₂ →
      Tendsto (fun r : ℝ ↦ r ^ v₂ * f (0, r)) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (L (0, 1))) ∧
      ∀ e : ℝ × ℝ, e.1 ≠ 0 →
        Tendsto (fun r : ℝ ↦ f (r * e.1, r * e.2) / f (0, r))
          (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0)) ∧
    (v₂ < v₁ →
      Tendsto (fun r : ℝ ↦ r ^ v₁ * f (r, 0)) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (L (1, 0))) ∧
      ∀ e : ℝ × ℝ, e.2 ≠ 0 →
        Tendsto (fun r : ℝ ↦ f (r * e.1, r * e.2) / f (r, 0))
          (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0)) := by
  have hdir : ∀ {w₁ w₂ : ℝ} {Lw fw : ℝ × ℝ → ℝ}, AssumptionFLRD w₁ w₂ Lw fw → w₁ < w₂ →
      Tendsto (fun r : ℝ ↦ r ^ w₂ * fw (0, r)) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (Lw (0, 1))) ∧
      ∀ e : ℝ × ℝ, e.1 ≠ 0 →
        Tendsto (fun r : ℝ ↦ fw (r * e.1, r * e.2) / fw (0, r))
          (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
    intro w₁ w₂ Lw fw hFw hw
    have hL01 : 0 < Lw (0, 1) := hFw.pos_L (0, 1) (by simp)
    have hL_0r : ∀ r : ℝ, 0 < r → Lw (0, r) = Lw (0, 1) := fun r hr ↦ by
      have hsc := hFw.inv_L (r ^ (-w₂)) (Real.rpow_pos_of_pos hr _) (0, r)
        (fun h0 ↦ hr.ne' (congrArg Prod.snd h0))
      rw [mul_zero, ← Real.rpow_mul hr.le, neg_mul, one_div, mul_inv_cancel₀ hFw.v₂_pos.ne',
        Real.rpow_neg_one, inv_mul_cancel₀ hr.ne'] at hsc
      exact hsc.symm
    have h_axis : Tendsto (fun r : ℝ ↦ r ^ w₂ * fw (0, r))
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (Lw (0, 1))) := by
      have h0r_lim : Tendsto (fun r : ℝ ↦ ((0 : ℝ), r))
          (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin (0, 0) {x : ℝ × ℝ | x ≠ (0, 0)}) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (((tendsto_const_nhds.prodMk tendsto_id).mono_left nhdsWithin_le_nhds).trans_eq
            nhds_prod_eq.symm)
          (eventually_nhdsWithin_of_forall fun r hr h0 ↦ hr.ne' (congrArg Prod.snd h0))
      have hlim := (hFw.asymp_f.comp h0r_lim).mul_const (Lw (0, 1))
      rw [one_mul] at hlim
      refine hlim.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
      have hρ : anisoRadial w₁ w₂ (0, r) = r ^ w₂ := by
        simp [anisoRadial_apply, Real.zero_rpow hFw.v₁_pos.ne', abs_of_pos hr]
      dsimp only [Function.comp_apply]
      rw [hρ, hL_0r r hr]
      field_simp [hL01.ne', (Real.rpow_pos_of_pos hr w₂).ne']
    refine ⟨h_axis, fun e he1 ↦ ?_⟩
    obtain ⟨M_L, _, hL_bd⟩ :=
      IsGeneralizedInvariant.bdd_of_continuousOn hFw.inv_L hFw.cont_L hFw.v₁_pos hFw.v₂_pos
    have hre_lim : Tendsto (fun r : ℝ ↦ (r * e.1, r * e.2))
        (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin (0, 0) {x : ℝ × ℝ | x ≠ (0, 0)}) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((((continuous_id.mul continuous_const).prodMk
          (continuous_id.mul continuous_const)).continuousAt (x := (0 : ℝ))).tendsto.mono_left
          nhdsWithin_le_nhds |>.trans_eq (by simp))
        (eventually_nhdsWithin_of_forall fun r (hr : 0 < r) h0 ↦
          he1 (mul_eq_zero.mp (congrArg Prod.fst h0) |>.resolve_left hr.ne'))
    have h_ev_ray : ∀ᶠ r : ℝ in nhdsWithin 0 (Set.Ioi 0),
        |fw (r * e.1, r * e.2)| ≤ 2 * M_L / (|e.1| ^ w₁ * r ^ w₁) := by
      have hlt2 := (hFw.asymp_f.comp hre_lim).eventually
        (eventually_lt_nhds (by norm_num : (1 : ℝ) < 2))
      have hgt0 := (hFw.asymp_f.comp hre_lim).eventually
        (eventually_gt_nhds (by norm_num : (0 : ℝ) < 1))
      filter_upwards [self_mem_nhdsWithin, hlt2, hgt0] with r (hr : 0 < r) hlt hgt
      have hxe_ne : (r * e.1, r * e.2) ≠ (0, 0) := fun h0 ↦
        he1 (mul_eq_zero.mp (congrArg Prod.fst h0) |>.resolve_left hr.ne')
      have hL_pos := hFw.pos_L _ hxe_ne
      have hρ_pos := anisoRadial_pos_of_ne_zero hFw.v₁_pos hFw.v₂_pos hxe_ne
      have hf_nn : 0 ≤ fw (r * e.1, r * e.2) := by
        have hgt' : 0 < fw (r * e.1, r * e.2) * anisoRadial w₁ w₂ (r * e.1, r * e.2) /
            Lw (r * e.1, r * e.2) := hgt
        have hmul_pos : 0 < fw (r * e.1, r * e.2) * anisoRadial w₁ w₂ (r * e.1, r * e.2) := by
          simpa using (lt_div_iff₀ hL_pos).mp hgt'
        exact ((mul_pos_iff_of_pos_right hρ_pos).mp hmul_pos).le
      have hf_le1 : fw (r * e.1, r * e.2) * anisoRadial w₁ w₂ (r * e.1, r * e.2) ≤
          2 * Lw (r * e.1, r * e.2) := ((div_lt_iff₀ hL_pos).mp hlt).le
      have hρ_ge : |e.1| ^ w₁ * r ^ w₁ ≤ anisoRadial w₁ w₂ (r * e.1, r * e.2) := by
        rw [anisoRadial_apply, abs_mul, abs_of_pos hr,
          Real.mul_rpow hr.le (abs_nonneg _), mul_comm]
        exact le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) _)
      have hL_le : Lw (r * e.1, r * e.2) ≤ M_L := (le_abs_self _).trans (hL_bd _ hxe_ne)
      rw [abs_of_nonneg hf_nn, le_div_iff₀ (mul_pos (Real.rpow_pos_of_pos (abs_pos.mpr he1) _)
        (Real.rpow_pos_of_pos hr _))]
      calc fw (r * e.1, r * e.2) * (|e.1| ^ w₁ * r ^ w₁)
          ≤ fw (r * e.1, r * e.2) * anisoRadial w₁ w₂ (r * e.1, r * e.2) :=
            mul_le_mul_of_nonneg_left hρ_ge hf_nn
        _ ≤ 2 * Lw (r * e.1, r * e.2) := hf_le1
        _ ≤ 2 * M_L := by gcongr
    have h_ev_norm : ∀ᶠ r : ℝ in nhdsWithin 0 (Set.Ioi 0),
        ‖fw (r * e.1, r * e.2) / fw (0, r)‖ ≤
          (4 * M_L / (Lw (0, 1) * |e.1| ^ w₁)) * r ^ (w₂ - w₁) := by
      filter_upwards [self_mem_nhdsWithin, h_ev_ray,
        (h_axis.eventually (eventually_gt_nhds (half_lt_self hL01)))] with r (hr : 0 < r) hray hax
      have hr1 : 0 < r ^ w₁ := Real.rpow_pos_of_pos hr w₁
      have hr2 : 0 < r ^ w₂ := Real.rpow_pos_of_pos hr w₂
      have hf0_pos : 0 < fw (0, r) :=
        pos_of_mul_pos_right ((half_pos hL01).trans hax) hr2.le
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hf0_pos]
      have hdiv_le : (fw (0, r))⁻¹ ≤ 2 * r ^ w₂ / Lw (0, 1) := by
        rw [← one_div, div_le_iff₀ hf0_pos]
        calc 1 = (Lw (0, 1) / 2) * (2 / Lw (0, 1)) := by field_simp [hL01.ne']
          _ ≤ (r ^ w₂ * fw (0, r)) * (2 / Lw (0, 1)) := by gcongr
          _ = 2 * r ^ w₂ / Lw (0, 1) * fw (0, r) := by ring
      have he1_pos : 0 < |e.1| ^ w₁ := Real.rpow_pos_of_pos (abs_pos.mpr he1) w₁
      calc |fw (r * e.1, r * e.2)| / fw (0, r)
          = |fw (r * e.1, r * e.2)| * (fw (0, r))⁻¹ := div_eq_mul_inv _ _
        _ ≤ (2 * M_L / (|e.1| ^ w₁ * r ^ w₁)) * (2 * r ^ w₂ / Lw (0, 1)) :=
            mul_le_mul hray hdiv_le (inv_nonneg.mpr hf0_pos.le) (by positivity)
        _ = (4 * M_L / (Lw (0, 1) * |e.1| ^ w₁)) * (r ^ w₂ * (r ^ w₁)⁻¹) := by
            field_simp [he1_pos.ne', hr1.ne', hL01.ne']
            norm_num
        _ = (4 * M_L / (Lw (0, 1) * |e.1| ^ w₁)) * r ^ (w₂ - w₁) := by
            rw [← Real.rpow_neg hr.le, ← Real.rpow_add hr, sub_eq_add_neg]
    have hr_tend : Tendsto (fun r : ℝ ↦ (4 * M_L / (Lw (0, 1) * |e.1| ^ w₁)) * r ^ (w₂ - w₁))
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
      have h0 : Tendsto (fun r : ℝ ↦ r ^ (w₂ - w₁)) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
        have hc := ((Real.continuous_rpow_const (sub_nonneg.mpr hw.le)).tendsto 0).mono_left
          (nhdsWithin_le_nhds : nhdsWithin (0 : ℝ) (Set.Ioi 0) ≤ 𝓝 0)
        simpa [Real.zero_rpow (sub_pos.mpr hw).ne'] using hc
      simpa using h0.const_mul (4 * M_L / (Lw (0, 1) * |e.1| ^ w₁))
    exact tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds hr_tend (.of_forall fun _ ↦ norm_nonneg _) h_ev_norm)
  refine ⟨fun hlt ↦ hdir hF hlt, fun hlt ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hdir hF.swap hlt
  refine ⟨by simpa using h1, fun e he2 ↦ ?_⟩
  simpa only [Prod.swap_prod_mk, Prod.fst_swap, Prod.snd_swap] using h2 e.swap he2

end Remarks3And4

end Papers.arxiv_2301_02015
