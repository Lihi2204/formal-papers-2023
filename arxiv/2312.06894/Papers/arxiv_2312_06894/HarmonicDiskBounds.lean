module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miloš Arsenović, Jelena Gajić,
   "Schwarz-Pick Lemma for $(\alpha, \beta)$-Harmonic Functions in the Unit Disc",
   arXiv:2312.06894, https://arxiv.org/abs/2312.06894. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_06894.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Papers.arxiv_2312_06894.DiskSchwarzPick
import Papers.arxiv_2312_06894.OriginSchwarzPick
import Papers.arxiv_2312_06894.PoissonRepresentation

/-!
# Disk Schwarz–Pick Bounds for $\alpha$-Harmonic, $T_\alpha$-Harmonic, and Harmonic Functions

This module formalizes the remaining boundary-value-representation Schwarz–Pick bounds of
`arXiv:2312.06894` (`main.tex`) under standard Lean axioms:

* `theorem_LI`, `theorem_LI_unitDisk`: `Theorem \ref{Teorem LI}` (`main.tex:144-149`), the
  Schwarz–Pick estimate for `\alpha`-harmonic functions (`\alpha > -1`) continuous on the closed
  unit disc `\overline{\mathbb{D}}`.
* `remark1_tAlpha_repr_and_origin`, `remark1_tAlpha_unitDisk`: `Remark \ref{remark1}`
  (`main.tex:468-471`), `L^\infty`-Poisson representation and sharp origin derivative bound for
  bounded `T_\alpha`-harmonic functions on `\mathbb{D}`.
* `tAlpha_schwarzPick`: the Chen–Vuorinen `T_\alpha`-harmonic disk Schwarz–Pick bound
  (`main.tex:518-523`).
* `colonna_schwarzPick`, `colonna_schwarzPick_unitDisk`: Colonna's Schwarz–Pick lemma for
  bounded complex-valued harmonic functions on `\mathbb{D}` (`main.tex:138-140`), proved via
  Möbius precomposition and `remark1_tAlpha_repr_and_origin` at `\alpha = 0`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2312.06894`):
* Section 1 (`main.tex:138-140`): `colonna_schwarzPick`, `colonna_schwarzPick_unitDisk`.
* Section 1 (`main.tex:144-149`): `theorem_LI`, `theorem_LI_unitDisk`.
* Section 3 (`main.tex:468-471`): `remark1_tAlpha_repr_and_origin`, `remark1_tAlpha_unitDisk`.
* Section 3 (`main.tex:518-523`): `tAlpha_schwarzPick`.

## Formalization Notes

None in the declarations of this module.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal Real

namespace Papers.arxiv_2312_06894

/-! ### Private Auxiliary Helpers -/

private lemma fderiv_eq_of_eqOn_openUnitDisk {f g : ℂ → ℂ}
    (heq : ∀ w ∈ openUnitDisk, f w = g w) {z : ℂ} (hz : z ∈ openUnitDisk) :
    fderiv ℝ f z = fderiv ℝ g z :=
  Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ)
    (Filter.eventually_of_mem (isOpen_openUnitDisk.mem_nhds hz) heq)

private lemma memLp_top_of_continuousOn_closedBall {f : ℂ → ℂ}
    (hcont : ContinuousOn f (Metric.closedBall 0 1)) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ z ∈ Metric.closedBall 0 1, ‖f z‖ ≤ M) :
    MemLp f ⊤ unitCircleMeasure ∧ (eLpNorm f ⊤ unitCircleMeasure).toReal ≤ M := by
  have : IsProbabilityMeasure unitCircleMeasure := isProbabilityMeasure_unitCircleMeasure
  have hsub : unitCircleSet ⊆ Metric.closedBall (0 : ℂ) 1 := fun ζ hζ ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, mem_unitCircleSet_iff.mp hζ]
  have hmeas : AEStronglyMeasurable f unitCircleMeasure :=
    Complex.aestronglyMeasurable_unitCircleMeasure_iff.mpr
      ((hcont.mono hsub).comp_continuous Complex.continuous_unitCircleParam
        Complex.unitCircleParam_mem_unitCircleSet).aestronglyMeasurable
  have hae : ∀ᵐ ζ ∂unitCircleMeasure, ‖f ζ‖ ≤ M :=
    ae_mem_unitCircleSet.mono fun ζ hζ ↦ hM ζ (hsub hζ)
  refine ⟨MemLp.of_bound hmeas M hae, ?_⟩
  have hle : eLpNorm f ⊤ unitCircleMeasure ≤ ENNReal.ofReal M := by
    simpa [Real.eNorm_of_nonneg hM0] using
      (eLpNorm_le_of_ae_bound (p := ⊤) hmeas hae)
  simpa [ENNReal.toReal_ofReal hM0] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hle

private lemma norm_le_one_on_closedBall_of_mapsTo_openUnitDisk {f : ℂ → ℂ}
    (hcont : ContinuousOn f (Metric.closedBall 0 1))
    (hfD : ∀ z ∈ openUnitDisk, f z ∈ openUnitDisk) :
    ∀ z ∈ Metric.closedBall (0 : ℂ) 1, ‖f z‖ ≤ 1 := by
  intro w hw
  have hw1 : ‖w‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
  have hlim : Tendsto (fun t : ℝ ↦ (t : ℂ) * w) (𝓝[<] 1) (𝓝[Metric.closedBall 0 1] w) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : Continuous (fun t : ℝ ↦ (t : ℂ) * w) :=
        Complex.continuous_ofReal.mul continuous_const
      simpa using (hc.continuousAt (x := 1)).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with t ht
      rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg ht.1.le]
      exact (mul_le_of_le_one_right ht.1.le hw1).trans ht.2.le
  have htend : Tendsto (fun t : ℝ ↦ ‖f ((t : ℂ) * w)‖) (𝓝[<] 1) (𝓝 ‖f w‖) :=
    ((hcont w hw).norm.tendsto).comp hlim
  refine le_of_tendsto htend ?_
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with t ht
  have hmem : (t : ℂ) * w ∈ openUnitDisk := by
    rw [mem_openUnitDisk_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
    exact lt_of_le_of_lt (mul_le_of_le_one_right ht.1.le hw1) ht.2
  exact (mem_openUnitDisk_iff.mp (hfD _ hmem)).le

private lemma tAlpha_repr_of_norm_le {α : ℝ} (hα : -1 < α) {f : ℂ → ℂ}
    (hf : IsTAlphaHarmonic α f) {M : ℝ} (hM0 : 0 ≤ M)
    (hf_bd : ∀ z ∈ openUnitDisk, ‖f z‖ ≤ M) :
    ∃ φ : ℂ → ℂ, MemLp φ ⊤ unitCircleMeasure ∧
      eLpNorm φ ⊤ unitCircleMeasure ≤ ENNReal.ofReal M ∧
      (eLpNorm φ ⊤ unitCircleMeasure).toReal ≤ M ∧
      ∀ z ∈ openUnitDisk,
        f z = alphaBetaPoissonIntegral ((α / 2 : ℝ) : ℂ) ((α / 2 : ℝ) : ℂ) φ z := by
  have hlt : alphaBetaHardyNorm ⊤ f < ⊤ :=
    alphaBetaHardyNorm_top_lt_top_iff.mpr ⟨M, hM0, hf_bd⟩
  have hle : alphaBetaHardyNorm ⊤ f ≤ ENNReal.ofReal M :=
    (alphaBetaHardyNorm_top_le_iff hM0).mpr hf_bd
  have hu : IsInAlphaBetaHardySpace ((α / 2 : ℝ) : ℂ) ((α / 2 : ℝ) : ℂ) ⊤ f :=
    isInAlphaBetaHardySpace_iff.mpr ⟨isTAlphaHarmonic_iff.mp hf, le_top, hlt⟩
  obtain ⟨φ, hφ_lp, hφ_le, hφ_eq⟩ :=
    theorem_ReprLp_exists_and_norm_le (isAdmissibleParams_half_real hα) (p := ⊤) (by simp) hu
  have hφ_ofReal : eLpNorm φ ⊤ unitCircleMeasure ≤ ENNReal.ofReal M := hφ_le.trans hle
  have hφ_toReal : (eLpNorm φ ⊤ unitCircleMeasure).toReal ≤ M := by
    simpa [ENNReal.toReal_ofReal hM0] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hφ_ofReal
  exact ⟨φ, hφ_lp, hφ_ofReal, hφ_toReal, hφ_eq⟩

/-! ### `Theorem \ref{Teorem LI}` (`main.tex:144-149`) -/

/-- **`Theorem \ref{Teorem LI}` (`main.tex:144-146`)**: for `\alpha > -1`, if `f` is
`\alpha`-harmonic on `\mathbb{D}`, continuous on `\overline{\mathbb{D}}`, and bounded by
`M` on `\overline{\mathbb{D}}`, then for every `z \in \mathbb{D}`,
`\|Df(z)\| \le M(\alpha + 2) \frac{\Gamma(\alpha + 1)}{\Gamma^2(\alpha/2 + 1)}
\frac{1}{1 - |z|} \le 2M(\alpha + 2) \frac{\Gamma(\alpha + 1)}{\Gamma^2(\alpha/2 + 1)}
\frac{1}{1 - |z|^2}`. -/
theorem theorem_LI {α : ℝ} (hα : -1 < α) {f : ℂ → ℂ}
    (hcont : ContinuousOn f (Metric.closedBall 0 1)) (hf : IsAlphaHarmonic α f)
    {M : ℝ} (hM : ∀ z ∈ Metric.closedBall 0 1, ‖f z‖ ≤ M)
    {z : ℂ} (hz : z ∈ openUnitDisk) :
    ‖fderiv ℝ f z‖ ≤
        M * (α + 2) * (Real.Gamma (α + 1) / Real.Gamma (α / 2 + 1) ^ 2) *
          (1 / (1 - ‖z‖)) ∧
      M * (α + 2) * (Real.Gamma (α + 1) / Real.Gamma (α / 2 + 1) ^ 2) *
          (1 / (1 - ‖z‖)) ≤
        2 * M * (α + 2) * (Real.Gamma (α + 1) / Real.Gamma (α / 2 + 1) ^ 2) *
          (1 / (1 - ‖z‖ ^ 2)) := by
  have hM0 : 0 ≤ M := (norm_nonneg (f 0)).trans (hM 0 (Metric.mem_closedBall_self zero_le_one))
  have hz1 : ‖z‖ < 1 := mem_openUnitDisk_iff.mp hz
  have h1z_pos : 0 < 1 - ‖z‖ := sub_pos.mpr hz1
  have h1pz_pos : 0 < 1 + ‖z‖ := by linarith [norm_nonneg z]
  have h1r_pos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hrepr := alphaBetaPoissonIntegral_eq_of_continuousOn_closedBall
    (isAdmissibleParams_zero_real hα) (isAlphaHarmonic_iff.mp hf) hcont
  obtain ⟨hf_lp, hf_toReal⟩ := memLp_top_of_continuousOn_closedBall hcont hM0 hM
  have hbase := theorem_Dfzp_of_one_lt (by simpa using hα : -1 < (0 : ℂ).re + (α : ℂ).re)
    (p := ⊤) (q := 1) (by simp) inferInstance hf_lp hz
  rw [fderiv_eq_of_eqOn_openUnitDisk hrepr hz]
  rw [alphaBetaNormConst_zero_real hα, norm_one, one_mul] at hbase
  simp only [zero_im, ofReal_im, sub_self, abs_zero, mul_zero, Real.exp_zero, one_mul,
    ENNReal.toReal_one, one_mul, div_one, Real.rpow_one, ↓reduceIte, add_zero, zero_re,
    ofReal_re, zero_add, zero_mul, norm_zero, norm_one] at hbase
  have harg1 : α + 2 - 1 = α + 1 := by ring
  have harg2 : (α + 2) / 2 = α / 2 + 1 := by ring
  rw [harg1, harg2] at hbase
  have hα1_norm : ‖(α : ℂ) + 1‖ = α + 1 := by
    rw [show (α : ℂ) + 1 = ((α + 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)]
  have hαz_norm : ‖(α : ℂ) * z‖ = |α| * ‖z‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hα_abs_le : |α| ≤ α + 2 := by
    rcases le_or_gt 0 α with h0 | h0
    · rw [abs_of_nonneg h0]; linarith
    · rw [abs_of_neg h0]; linarith
  have hnum_le : 1 + ‖(α : ℂ) + 1‖ + ‖(α : ℂ) * z‖ ≤ (α + 2) * (1 + ‖z‖) := by
    rw [hα1_norm, hαz_norm]
    have hmul : |α| * ‖z‖ ≤ (α + 2) * ‖z‖ := mul_le_mul_of_nonneg_right hα_abs_le (norm_nonneg z)
    linarith
  have hG_nn : 0 ≤ Real.Gamma (α + 1) / Real.Gamma (α / 2 + 1) ^ 2 :=
    div_nonneg (Real.Gamma_pos_of_pos (by linarith)).le (sq_nonneg _)
  have hquot : (1 + ‖z‖) / (1 - ‖z‖ ^ 2) = 1 / (1 - ‖z‖) := by
    rw [show 1 - ‖z‖ ^ 2 = (1 - ‖z‖) * (1 + ‖z‖) by ring]
    field_simp [h1z_pos.ne', h1pz_pos.ne']
  have hfirst : ‖fderiv ℝ (alphaBetaPoissonIntegral 0 (α : ℂ) f) z‖ ≤
      M * (α + 2) * (Real.Gamma (α + 1) / Real.Gamma (α / 2 + 1) ^ 2) * (1 / (1 - ‖z‖)) := by
    refine hbase.trans ?_
    calc Real.Gamma (α + 1) / Real.Gamma (α / 2 + 1) ^ 2 *
          ((1 + ‖(α : ℂ) + 1‖ + ‖(α : ℂ) * z‖) / (1 - ‖z‖ ^ 2)) *
          (eLpNorm f ⊤ unitCircleMeasure).toReal
        ≤ Real.Gamma (α + 1) / Real.Gamma (α / 2 + 1) ^ 2 *
            (((α + 2) * (1 + ‖z‖)) / (1 - ‖z‖ ^ 2)) * M :=
          mul_le_mul
            (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hnum_le h1r_pos.le) hG_nn)
            hf_toReal ENNReal.toReal_nonneg
            (mul_nonneg hG_nn (div_nonneg (mul_nonneg (by linarith) h1pz_pos.le) h1r_pos.le))
      _ = M * (α + 2) * (Real.Gamma (α + 1) / Real.Gamma (α / 2 + 1) ^ 2) *
            ((1 + ‖z‖) / (1 - ‖z‖ ^ 2)) := by ring
      _ = M * (α + 2) * (Real.Gamma (α + 1) / Real.Gamma (α / 2 + 1) ^ 2) *
            (1 / (1 - ‖z‖)) := by rw [hquot]
  have hsecond :
      M * (α + 2) * (Real.Gamma (α + 1) / Real.Gamma (α / 2 + 1) ^ 2) * (1 / (1 - ‖z‖)) ≤
        2 * M * (α + 2) * (Real.Gamma (α + 1) / Real.Gamma (α / 2 + 1) ^ 2) *
          (1 / (1 - ‖z‖ ^ 2)) := by
    have hcoeff_nn : 0 ≤ M * (α + 2) * (Real.Gamma (α + 1) / Real.Gamma (α / 2 + 1) ^ 2) :=
      mul_nonneg (mul_nonneg hM0 (by linarith)) hG_nn
    have h1_le_2 : 1 / (1 - ‖z‖) ≤ 2 * (1 / (1 - ‖z‖ ^ 2)) := by
      rw [← hquot, mul_one_div]
      exact div_le_div_of_nonneg_right (by linarith) h1r_pos.le
    calc M * (α + 2) * (Real.Gamma (α + 1) / Real.Gamma (α / 2 + 1) ^ 2) * (1 / (1 - ‖z‖))
        ≤ M * (α + 2) * (Real.Gamma (α + 1) / Real.Gamma (α / 2 + 1) ^ 2) *
            (2 * (1 / (1 - ‖z‖ ^ 2))) := mul_le_mul_of_nonneg_left h1_le_2 hcoeff_nn
      _ = 2 * M * (α + 2) * (Real.Gamma (α + 1) / Real.Gamma (α / 2 + 1) ^ 2) *
            (1 / (1 - ‖z‖ ^ 2)) := by ring
  exact ⟨hfirst, hsecond⟩

/-- **`Theorem \ref{Teorem LI}` (self-map specialization, `main.tex:147-149`)**: if `f` is
`\alpha`-harmonic on `\mathbb{D}`, continuous on `\overline{\mathbb{D}}`, and maps `\mathbb{D}`
into `\mathbb{D}`, then `\|Df(z)\| \le
2(\alpha + 2) \frac{\Gamma(\alpha + 1)}{\Gamma^2(\alpha/2 + 1)} \frac{1}{1 - |z|^2}`
for all `z \in \mathbb{D}`. -/
theorem theorem_LI_unitDisk {α : ℝ} (hα : -1 < α) {f : ℂ → ℂ}
    (hcont : ContinuousOn f (Metric.closedBall 0 1)) (hf : IsAlphaHarmonic α f)
    (hfD : ∀ z ∈ openUnitDisk, f z ∈ openUnitDisk)
    {z : ℂ} (hz : z ∈ openUnitDisk) :
    ‖fderiv ℝ f z‖ ≤
      2 * (α + 2) * (Real.Gamma (α + 1) / Real.Gamma (α / 2 + 1) ^ 2) *
        (1 / (1 - ‖z‖ ^ 2)) := by
  have hM := norm_le_one_on_closedBall_of_mapsTo_openUnitDisk hcont hfD
  have h := theorem_LI hα hcont hf hM hz
  simpa only [one_mul, mul_one] using h.1.trans h.2

/-! ### `Remark \ref{remark1}` Bounded-Disk `T_\alpha`-Harmonic Corollary (`main.tex:468-471`) -/

/-- **`Remark \ref{remark1}` (`main.tex:468-471`)**: every `T_\alpha`-harmonic function
`(\alpha > -1)` bounded by `1` on `\mathbb{D}` admits a boundary representation
`f = P_{\alpha/2,\alpha/2}[\varphi]` with `\|\varphi\|_\infty \le 1` and satisfies the origin
estimate `\|Df(0)\| \le \frac{2(\alpha+2)}{\pi}\frac{\Gamma^2(\alpha/2+1)}{\Gamma(\alpha+1)}`. -/
theorem remark1_tAlpha_repr_and_origin {α : ℝ} (hα : -1 < α) {f : ℂ → ℂ}
    (hf : IsTAlphaHarmonic α f) (hf_bd : ∀ z ∈ openUnitDisk, ‖f z‖ ≤ 1) :
    (∃ φ : ℂ → ℂ, MemLp φ ⊤ unitCircleMeasure ∧ eLpNorm φ ⊤ unitCircleMeasure ≤ 1 ∧
        ∀ z ∈ openUnitDisk,
          f z = alphaBetaPoissonIntegral ((α / 2 : ℝ) : ℂ) ((α / 2 : ℝ) : ℂ) φ z) ∧
      ‖fderiv ℝ f 0‖ ≤
        (2 * (α + 2) / π) * (Real.Gamma (α / 2 + 1) ^ 2 / Real.Gamma (α + 1)) := by
  obtain ⟨φ, hφ_lp, hφ_ofReal, hφ_toReal, hφ_eq⟩ := tAlpha_repr_of_norm_le hα hf zero_le_one hf_bd
  have hφ_le_one : eLpNorm φ ⊤ unitCircleMeasure ≤ 1 := by simpa using hφ_ofReal
  have hz0 : (0 : ℂ) ∈ openUnitDisk := mem_openUnitDisk_iff.mpr (by norm_num)
  have horig := remark1_tAlpha_poisson hα hφ_lp
  rw [← fderiv_eq_of_eqOn_openUnitDisk hφ_eq hz0] at horig
  have hC_nn : 0 ≤ (2 * (α + 2) / π) * (Real.Gamma (α / 2 + 1) ^ 2 / Real.Gamma (α + 1)) :=
    mul_nonneg (div_nonneg (by linarith) Real.pi_pos.le)
      (div_nonneg (sq_nonneg _) (Real.Gamma_pos_of_pos (by linarith)).le)
  refine ⟨⟨φ, hφ_lp, hφ_le_one, hφ_eq⟩, horig.trans ?_⟩
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hφ_toReal hC_nn

/-- **`Remark \ref{remark1}` (self-map specialization, `main.tex:468-471`)**: specializing
`remark1_tAlpha_repr_and_origin` to `T_\alpha`-harmonic maps `f : \mathbb{D} \to \mathbb{D}`. -/
theorem remark1_tAlpha_unitDisk {α : ℝ} (hα : -1 < α) {f : ℂ → ℂ}
    (hf : IsTAlphaHarmonic α f) (hfD : ∀ z ∈ openUnitDisk, f z ∈ openUnitDisk) :
    (∃ φ : ℂ → ℂ, MemLp φ ⊤ unitCircleMeasure ∧ eLpNorm φ ⊤ unitCircleMeasure ≤ 1 ∧
        ∀ z ∈ openUnitDisk,
          f z = alphaBetaPoissonIntegral ((α / 2 : ℝ) : ℂ) ((α / 2 : ℝ) : ℂ) φ z) ∧
      ‖fderiv ℝ f 0‖ ≤
        (2 * (α + 2) / π) * (Real.Gamma (α / 2 + 1) ^ 2 / Real.Gamma (α + 1)) :=
  remark1_tAlpha_repr_and_origin hα hf fun z hz ↦ (mem_openUnitDisk_iff.mp (hfD z hz)).le

/-! ### Chen–Vuorinen `T_\alpha`-Harmonic Disk Schwarz–Pick Bound (`main.tex:518-523`) -/

/-- **Chen–Vuorinen `T_\alpha`-harmonic Schwarz–Pick lemma (`main.tex:518-523`)**: for
`\alpha > -1`, if `f` is `T_\alpha`-harmonic on `\mathbb{D}` and `\|f(z)\| \le M` for all
`z \in \mathbb{D}`, then `\|Df(z)\| \le \frac{2 + \alpha + |\alpha z|}{1 - |z|^2} M`. -/
theorem tAlpha_schwarzPick {α : ℝ} (hα : -1 < α) {f : ℂ → ℂ}
    (hf : IsTAlphaHarmonic α f) {M : ℝ}
    (hf_bd : ∀ z ∈ openUnitDisk, ‖f z‖ ≤ M) {z : ℂ} (hz : z ∈ openUnitDisk) :
    ‖fderiv ℝ f z‖ ≤ ((2 + α + ‖(α : ℂ) * z‖) / (1 - ‖z‖ ^ 2)) * M := by
  have hM0 : 0 ≤ M := (norm_nonneg (f 0)).trans (hf_bd 0 (mem_openUnitDisk_iff.mpr (by norm_num)))
  have hz1 : ‖z‖ < 1 := mem_openUnitDisk_iff.mp hz
  have h1r_pos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  obtain ⟨φ, hφ_lp, _, hφ_toReal, hφ_eq⟩ := tAlpha_repr_of_norm_le hα hf hM0 hf_bd
  have hre : -1 < ((α / 2 : ℝ) : ℂ).re + ((α / 2 : ℝ) : ℂ).re := by
    simp only [ofReal_re]; linarith
  have hbase := theorem_Dfzp_of_one_lt hre (p := ⊤) (q := 1) (by simp) inferInstance hφ_lp hz
  rw [← fderiv_eq_of_eqOn_openUnitDisk hφ_eq hz] at hbase
  have hG1_ne : Real.Gamma (α + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hG2_ne : Real.Gamma (α / 2 + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hc_norm : ‖alphaBetaNormConst ((α / 2 : ℝ) : ℂ) ((α / 2 : ℝ) : ℂ)‖ =
      Real.Gamma (α / 2 + 1) ^ 2 / Real.Gamma (α + 1) := by
    rw [alphaBetaNormConst_diag_real, show 2 * (α / 2) + 1 = α + 1 by ring, Complex.norm_real]
    exact Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (Real.Gamma_pos_of_pos (by linarith)).le)
  have hG_cancel :
      (Real.Gamma (α / 2 + 1) ^ 2 / Real.Gamma (α + 1)) *
        (Real.Gamma (α + 1) / Real.Gamma (α / 2 + 1) ^ 2) = 1 := by
    rw [div_mul_div_comm, mul_comm (Real.Gamma (α / 2 + 1) ^ 2),
      div_self (mul_ne_zero hG1_ne (pow_ne_zero 2 hG2_ne))]
  have hhalf_norm : ‖((α / 2 : ℝ) : ℂ) + 1‖ = α / 2 + 1 := by
    rw [show ((α / 2 : ℝ) : ℂ) + 1 = ((α / 2 + 1 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hhalf_z : ‖((α / 2 : ℝ) : ℂ) * z‖ + ‖((α / 2 : ℝ) : ℂ) * z‖ = ‖(α : ℂ) * z‖ := by
    rw [show ((α / 2 : ℝ) : ℂ) * z = ((2⁻¹ : ℝ) : ℂ) * ((α : ℂ) * z) by push_cast; ring,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    ring
  simp only [ofReal_im, sub_self, abs_zero, mul_zero, Real.exp_zero, mul_one,
    ENNReal.toReal_one, one_mul, div_one, Real.rpow_one, ↓reduceIte, add_zero, ofReal_re] at hbase
  rw [hc_norm, show α / 2 + α / 2 + 2 - 1 = α + 1 by ring,
    show (α / 2 + α / 2 + 2) / 2 = α / 2 + 1 by ring, hG_cancel, one_mul] at hbase
  have hnum : ‖((α / 2 : ℝ) : ℂ) + 1‖ + ‖((α / 2 : ℝ) : ℂ) + 1‖ +
      ‖((α / 2 : ℝ) : ℂ) * z‖ + ‖((α / 2 : ℝ) : ℂ) * z‖ = 2 + α + ‖(α : ℂ) * z‖ := by
    rw [hhalf_norm, add_assoc (α / 2 + 1 + (α / 2 + 1)), hhalf_z]; ring
  rw [hnum] at hbase
  have hfac_nn : 0 ≤ (2 + α + ‖(α : ℂ) * z‖) / (1 - ‖z‖ ^ 2) :=
    div_nonneg (by linarith [norm_nonneg ((α : ℂ) * z)]) h1r_pos.le
  exact hbase.trans (mul_le_mul_of_nonneg_left hφ_toReal hfac_nn)

/-! ### Colonna's Schwarz–Pick Lemma (`main.tex:138-140`) -/

private def mobiusDisk (z w : ℂ) : ℂ :=
  (w + z) / (1 + star z * w)

private lemma norm_sq_mobius_den_sub_num (z w : ℂ) :
    ‖1 + star z * w‖ ^ 2 - ‖w + z‖ ^ 2 = (1 - ‖z‖ ^ 2) * (1 - ‖w‖ ^ 2) := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, add_re, add_im, mul_re, mul_im, one_re, one_im,
    star_def, conj_re, conj_im]
  ring

private lemma mobiusDisk_den_ne_zero {z w : ℂ} (hz : z ∈ openUnitDisk)
    (hw : w ∈ openUnitDisk) : 1 + star z * w ≠ 0 := by
  have hz1 : ‖z‖ < 1 := mem_openUnitDisk_iff.mp hz
  have hw1 : ‖w‖ < 1 := mem_openUnitDisk_iff.mp hw
  have hpos : 0 < (1 - ‖z‖ ^ 2) * (1 - ‖w‖ ^ 2) :=
    mul_pos (by nlinarith [norm_nonneg z]) (by nlinarith [norm_nonneg w])
  have hdiff : 0 < ‖1 + star z * w‖ ^ 2 - ‖w + z‖ ^ 2 := by
    rwa [norm_sq_mobius_den_sub_num]
  have hsq : 0 < ‖1 + star z * w‖ ^ 2 := by linarith [sq_nonneg ‖w + z‖]
  exact norm_ne_zero_iff.mp (by intro h0; rw [h0, sq, mul_zero] at hsq; exact lt_irrefl 0 hsq)

private lemma mobiusDisk_mem_openUnitDisk {z w : ℂ} (hz : z ∈ openUnitDisk)
    (hw : w ∈ openUnitDisk) : mobiusDisk z w ∈ openUnitDisk := by
  have hz1 : ‖z‖ < 1 := mem_openUnitDisk_iff.mp hz
  have hw1 : ‖w‖ < 1 := mem_openUnitDisk_iff.mp hw
  have hpos : 0 < (1 - ‖z‖ ^ 2) * (1 - ‖w‖ ^ 2) :=
    mul_pos (by nlinarith [norm_nonneg z]) (by nlinarith [norm_nonneg w])
  have hsq : ‖w + z‖ ^ 2 < ‖1 + star z * w‖ ^ 2 := by
    linarith [norm_sq_mobius_den_sub_num z w]
  have hlt : ‖w + z‖ < ‖1 + star z * w‖ := by
    nlinarith [norm_nonneg (w + z), norm_nonneg (1 + star z * w)]
  rw [mem_openUnitDisk_iff, mobiusDisk, norm_div]
  exact (div_lt_one (norm_pos_iff.mpr (mobiusDisk_den_ne_zero hz hw))).mpr hlt

private lemma hasDerivAt_mobiusDisk {z w : ℂ} (hz : z ∈ openUnitDisk) (hw : w ∈ openUnitDisk) :
    HasDerivAt (mobiusDisk z) (((1 - ‖z‖ ^ 2 : ℝ) : ℂ) / (1 + star z * w) ^ 2) w := by
  have hnum : HasDerivAt (fun y : ℂ ↦ y + z) 1 w := (hasDerivAt_id w).add_const z
  have hden : HasDerivAt (fun y : ℂ ↦ 1 + star z * y) (star z) w := by
    simpa using ((hasDerivAt_id w).const_mul (star z)).const_add (1 : ℂ)
  have hdiv := hnum.div hden (mobiusDisk_den_ne_zero hz hw)
  have hzz : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [← Complex.normSq_eq_norm_sq]; change z * starRingEnd ℂ z = _; rw [Complex.mul_conj]
  refine hdiv.congr_deriv ?_
  have htop : 1 * (1 + star z * w) - (w + z) * star z = ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [ofReal_sub, ofReal_one]; linear_combination -hzz
  rw [htop]

private lemma contDiffOn_mobiusDisk {z : ℂ} (hz : z ∈ openUnitDisk) :
    ContDiffOn ℝ 2 (mobiusDisk z) openUnitDisk := by
  have hnum : ContDiffOn ℂ 2 (fun w : ℂ ↦ w + z) openUnitDisk :=
    (contDiff_id.add contDiff_const).contDiffOn
  have hden : ContDiffOn ℂ 2 (fun w : ℂ ↦ 1 + star z * w) openUnitDisk :=
    (contDiff_const.add (contDiff_const.mul contDiff_id)).contDiffOn
  exact (hnum.div hden fun _ hw ↦ mobiusDisk_den_ne_zero hz hw).restrict_scalars ℝ

private lemma planarWirtingerDeriv_mul {u v : ℂ → ℂ} {w : ℂ}
    (hu : DifferentiableAt ℝ u w) (hv : DifferentiableAt ℝ v w) :
    planarWirtingerDeriv (fun y ↦ u y * v y) w =
      planarWirtingerDeriv u w * v w + u w * planarWirtingerDeriv v w := by
  have hmul : fderiv ℝ (fun y ↦ u y * v y) w = u w • fderiv ℝ v w + v w • fderiv ℝ u w :=
    (hu.hasFDerivAt.mul hv.hasFDerivAt).fderiv
  rw [planarWirtingerDeriv_eq_fderiv, planarWirtingerDeriv_eq_fderiv,
    planarWirtingerDeriv_eq_fderiv, hmul]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

private lemma isAlphaBetaHarmonic_zero_zero_comp_mobius {f : ℂ → ℂ}
    (hf : IsAlphaBetaHarmonic 0 0 f) {z : ℂ} (hz : z ∈ openUnitDisk) :
    IsAlphaBetaHarmonic 0 0 (f ∘ mobiusDisk z) := by
  have hm_maps : MapsTo (mobiusDisk z) openUnitDisk openUnitDisk :=
    fun _ hw ↦ mobiusDisk_mem_openUnitDisk hz hw
  have hm_c2 : ContDiffOn ℝ 2 (mobiusDisk z) openUnitDisk := contDiffOn_mobiusDisk hz
  refine isAlphaBetaHarmonic_iff.mpr ⟨hf.contDiffOn.comp hm_c2 hm_maps, fun w hw ↦ ?_⟩
  have hlap_f : ∀ y ∈ openUnitDisk,
      planarWirtingerDeriv (planarWirtingerDerivBar f) y = 0 := fun y hy ↦ by
    have hy1 : ‖y‖ < 1 := mem_openUnitDisk_iff.mp hy
    have h1r : ((1 - ‖y‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
      ofReal_ne_zero.mpr (by nlinarith [norm_nonneg y])
    have h0 := hf.laplacian_eq_zero hy
    rw [alphaBetaLaplacian_apply] at h0
    simp only [zero_mul, add_zero, sub_zero] at h0
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left h1r)).resolve_left h1r
  have hbar_ev : planarWirtingerDerivBar (f ∘ mobiusDisk z) =ᶠ[𝓝 w]
      fun y ↦ planarWirtingerDerivBar f (mobiusDisk z y) * star (deriv (mobiusDisk z) y) := by
    filter_upwards [isOpen_openUnitDisk.mem_nhds hw] with y hy
    have hf_dy : DifferentiableAt ℝ f (mobiusDisk z y) :=
      (hf.contDiffAt (hm_maps hy)).differentiableAt (by norm_num)
    have hm_dy : DifferentiableAt ℂ (mobiusDisk z) y :=
      (hasDerivAt_mobiusDisk hz hy).differentiableAt
    rw [planarWirtingerDerivBar_comp hf_dy (hm_dy.restrictScalars ℝ),
      planarWirtingerDerivBar_of_differentiableAt hm_dy,
      planarWirtingerDeriv_of_differentiableAt hm_dy, mul_zero, zero_add]
    rfl
  have hdm_ev : deriv (mobiusDisk z) =ᶠ[𝓝 w]
      fun y ↦ ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) / (1 + star z * y) ^ 2 := by
    filter_upwards [isOpen_openUnitDisk.mem_nhds hw] with y hy
    exact (hasDerivAt_mobiusDisk hz hy).deriv
  have hdm_diff : DifferentiableAt ℂ (deriv (mobiusDisk z)) w := by
    refine DifferentiableAt.congr_of_eventuallyEq ?_ hdm_ev
    exact (differentiableAt_const _).div
      (((differentiableAt_const _).add ((differentiableAt_const _).mul differentiableAt_id)).pow 2)
      (pow_ne_zero 2 (mobiusDisk_den_ne_zero hz hw))
  have hm_dw : DifferentiableAt ℂ (mobiusDisk z) w :=
    (hasDerivAt_mobiusDisk hz hw).differentiableAt
  have hbar_f_dw : DifferentiableAt ℝ (planarWirtingerDerivBar f) (mobiusDisk z w) :=
    (contDiffAt_planarWirtingerDerivBar (hf.contDiffAt (hm_maps hw))
      (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt one_ne_zero
  have hu_diff : DifferentiableAt ℝ (fun y ↦ planarWirtingerDerivBar f (mobiusDisk z y)) w :=
    hbar_f_dw.comp w (hm_dw.restrictScalars ℝ)
  have hconj_diff : DifferentiableAt ℝ (conj : ℂ → ℂ) (deriv (mobiusDisk z) w) :=
    Complex.conjCLE.differentiableAt
  have hv_diff : DifferentiableAt ℝ (fun y ↦ star (deriv (mobiusDisk z) y)) w :=
    hconj_diff.comp w (hdm_diff.restrictScalars ℝ)
  have hdu : planarWirtingerDeriv (fun y ↦ planarWirtingerDerivBar f (mobiusDisk z y)) w = 0 := by
    change planarWirtingerDeriv (planarWirtingerDerivBar f ∘ mobiusDisk z) w = 0
    rw [planarWirtingerDeriv_comp hbar_f_dw (hm_dw.restrictScalars ℝ),
      hlap_f (mobiusDisk z w) (hm_maps hw), planarWirtingerDerivBar_of_differentiableAt hm_dw]
    simp
  have hdv : planarWirtingerDeriv (fun y ↦ star (deriv (mobiusDisk z) y)) w = 0 := by
    change planarWirtingerDeriv (conj ∘ deriv (mobiusDisk z)) w = 0
    rw [planarWirtingerDeriv_comp hconj_diff (hdm_diff.restrictScalars ℝ),
      planarWirtingerDeriv_conj, planarWirtingerDerivBar_of_differentiableAt hdm_diff]
    simp
  have hmixed : planarWirtingerDeriv (planarWirtingerDerivBar (f ∘ mobiusDisk z)) w = 0 := by
    rw [hbar_ev.planarWirtingerDeriv, planarWirtingerDeriv_mul hu_diff hv_diff, hdu, hdv]
    ring
  rw [alphaBetaLaplacian_apply, hmixed]
  simp

/-- **Colonna's Schwarz–Pick lemma (`main.tex:138-140`)**: if `f` is complex-valued harmonic
on `\mathbb{D}` with `\|f(z)\| \le 1` for all `z \in \mathbb{D}`, then for every
`z \in \mathbb{D}`, `\|Df(z)\| \le \frac{4}{\pi} \frac{1}{1 - |z|^2}`. -/
theorem colonna_schwarzPick {f : ℂ → ℂ} (hf : IsAlphaBetaHarmonic 0 0 f)
    (hf_bd : ∀ z ∈ openUnitDisk, ‖f z‖ ≤ 1) {z : ℂ} (hz : z ∈ openUnitDisk) :
    ‖fderiv ℝ f z‖ ≤ (4 / π) * (1 / (1 - ‖z‖ ^ 2)) := by
  have hz1 : ‖z‖ < 1 := mem_openUnitDisk_iff.mp hz
  have h1r_pos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hg_harm : IsTAlphaHarmonic 0 (f ∘ mobiusDisk z) := by
    rw [isTAlphaHarmonic_iff, zero_div, ofReal_zero]
    exact isAlphaBetaHarmonic_zero_zero_comp_mobius hf hz
  have hg_bd : ∀ w ∈ openUnitDisk, ‖(f ∘ mobiusDisk z) w‖ ≤ 1 :=
    fun w hw ↦ hf_bd (mobiusDisk z w) (mobiusDisk_mem_openUnitDisk hz hw)
  have horig := (remark1_tAlpha_repr_and_origin (α := 0) (by norm_num) hg_harm hg_bd).2
  norm_num [Real.Gamma_one] at horig
  have hm0_eq : mobiusDisk z 0 = z := by simp [mobiusDisk]
  have hm0_deriv : HasDerivAt (mobiusDisk z) ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) 0 := by
    have h0 : (0 : ℂ) ∈ openUnitDisk := mem_openUnitDisk_iff.mpr (by norm_num)
    simpa using hasDerivAt_mobiusDisk hz h0
  have hm0_fderiv : fderiv ℝ (mobiusDisk z) 0 = (1 - ‖z‖ ^ 2) • ContinuousLinearMap.id ℝ ℂ := by
    ext v
    rw [(hm0_deriv.hasFDerivAt.restrictScalars ℝ).fderiv]
    simp [Complex.real_smul, mul_comm]
  have hf_diff : DifferentiableAt ℝ f (mobiusDisk z 0) := by
    rw [hm0_eq]; exact (hf.contDiffAt hz).differentiableAt (by norm_num)
  have hm_diff : DifferentiableAt ℝ (mobiusDisk z) 0 := hm0_deriv.differentiableAt.restrictScalars ℝ
  have hcomp : fderiv ℝ (f ∘ mobiusDisk z) 0 = (1 - ‖z‖ ^ 2) • fderiv ℝ f z := by
    rw [fderiv_comp 0 hf_diff hm_diff, hm0_eq, hm0_fderiv, ContinuousLinearMap.comp_smul,
      ContinuousLinearMap.comp_id]
  rw [hcomp, norm_smul, Real.norm_of_nonneg h1r_pos.le] at horig
  calc ‖fderiv ℝ f z‖
      = ((1 - ‖z‖ ^ 2) * ‖fderiv ℝ f z‖) * (1 / (1 - ‖z‖ ^ 2)) := by
        field_simp [h1r_pos.ne']
    _ ≤ (4 / π) * (1 / (1 - ‖z‖ ^ 2)) :=
        mul_le_mul_of_nonneg_right horig (div_nonneg zero_le_one h1r_pos.le)

/-- **Colonna's Schwarz–Pick lemma (self-map specialization, `main.tex:138-140`)**: if `f` is
complex-valued harmonic on `\mathbb{D}` and maps `\mathbb{D}` into `\mathbb{D}`, then
`\|Df(z)\| \le \frac{4}{\pi} \frac{1}{1 - |z|^2}` for all `z \in \mathbb{D}`. -/
theorem colonna_schwarzPick_unitDisk {f : ℂ → ℂ} (hf : IsAlphaBetaHarmonic 0 0 f)
    (hfD : ∀ z ∈ openUnitDisk, f z ∈ openUnitDisk) {z : ℂ} (hz : z ∈ openUnitDisk) :
    ‖fderiv ℝ f z‖ ≤ (4 / π) * (1 / (1 - ‖z‖ ^ 2)) :=
  colonna_schwarzPick hf (fun w hw ↦ (mem_openUnitDisk_iff.mp (hfD w hw)).le) hz

end Papers.arxiv_2312_06894

end
