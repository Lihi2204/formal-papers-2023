module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adel Khalfallah, Miodrag Mateljević,
   "Estimates of partial derivatives for harmonic functions on the unit disc", arXiv:2302.09623,
   https://arxiv.org/abs/2302.09623v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_09623.RieszProjection
import PaperLib.Analysis.Complex.DiskSpace.RadialDensity
import Mathlib.Analysis.Complex.Harmonic.MeanValue
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Harmonic-Conjugate $L^p$ Bounds, Boundary Representation, and Hilbert Transform Boundedness

This module establishes the consequences of M. Riesz's theorem in Section 1 and Section 1.1 of
Adel Khalfallah and Miodrag Mateljević, *Estimates of partial derivatives for harmonic functions
on the unit disc* (`arXiv:2302.09623v1`):

* Equivalent harmonic-conjugate inequality $\|u + i \tilde{u}\|_p \le B_p \|u\|_p$ on
  $h^p(\mathbb{D})$ for $1 < p < \infty$ (`main.tex:459-461`).
* Analytic Hardy boundary representation for $1 \le p \le \infty$ and harmonic Hardy boundary
  representation $h^p(\mathbb{D}) \leftrightarrow P[L^p(\mathbb{T})]$ for $1 < p \le \infty$
  (`main.tex:379-381`).
* Boundedness of the circular Hilbert transform $H : L^p(\mathbb{T}) \to L^p(\mathbb{T})$ for
  $1 < p < \infty$ (`main.tex:471`).
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real ComplexConjugate

namespace Papers.arxiv_2302_09623

local instance instProbUnitCircleHB :
    IsProbabilityMeasure Complex.unitCircleMeasure :=
  Complex.isProbabilityMeasure_unitCircleMeasure

/-- Point-evaluation bound $\|u(0)\| \le \|u\|_p$ for every harmonic $u \in h^p(\mathbb{D})$
($1 \le p \le \infty$). -/
theorem norm_zero_le_hardyNorm {p : ℝ≥0∞} {u : ℂ → ℂ} (hu : MemHarmonicHardy p u) :
    ‖u 0‖ ≤ hardyNorm p u := by
  rw [memHarmonicHardy_iff] at hu
  rcases hu with ⟨hp1, hharm, hfin⟩
  by_cases htop : p = ⊤
  · subst htop
    rw [hardyNorm_def, ← ENNReal.ofReal_le_iff_le_toReal hfin.ne, ofReal_norm,
      eNorm_eq_nnNorm, hardyENorm_top]
    exact le_iSup (fun z : ball (0 : ℂ) 1 ↦ (‖u z.1‖₊ : ℝ≥0∞))
      ⟨0, mem_ball_self zero_lt_one⟩
  · have hmv : Real.circleAverage u 0 (1 / 2) = u 0 := by
      refine InnerProductSpace.HarmonicOnNhd.circleAverage_eq ?_
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      exact hharm.mono (closedBall_subset_ball (by norm_num))
    have havg : u 0 = ∫ w, u (((1 / 2 : ℝ) : ℂ) * w) ∂Complex.unitCircleMeasure := by
      rw [← hmv, Real.circleAverage_def, Complex.integral_unitCircleMeasure_eq]
      congr 1
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      simp [circleMap, Complex.unitCircleParam_def, mul_comm Complex.I]
    have hslice_mem := memLp_radial_slice_of_continuousOn (p := p) hharm.continuousOn
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    have hslice_int := hslice_mem.integrable hp1
    have h1 : ‖u 0‖ ≤ ∫ w, ‖u (((1 / 2 : ℝ) : ℂ) * w)‖ ∂Complex.unitCircleMeasure := by
      rw [havg]
      exact norm_integral_le_integral_norm _
    have h2 : ENNReal.ofReal (∫ w, ‖u (((1 / 2 : ℝ) : ℂ) * w)‖ ∂Complex.unitCircleMeasure) ≤
        hardyENorm p u := by
      rw [ofReal_integral_norm_eq_lintegral_eNorm hslice_int,
        ← eLpNorm_one_eq_lintegral_eNorm hslice_int.aestronglyMeasurable,
        hardyENorm_of_ne_top htop]
      exact (eLpNorm_le_eLpNorm_of_exponent_le hp1).trans
        (le_iSup (fun r : Ioo (0 : ℝ) 1 ↦
          eLpNorm (fun w ↦ u ((r.1 : ℂ) * w)) p Complex.unitCircleMeasure)
          ⟨1 / 2, by norm_num⟩)
    rw [hardyNorm_def]
    exact h1.trans ((ENNReal.ofReal_le_iff_le_toReal hfin.ne).mp h2)

/-- Equivalent harmonic-conjugate form of M. Riesz's theorem (`main.tex:459-461`): for every
$p \in (1, \infty)$, there exists $B_p > 0$ such that for every $u \in h^p(\mathbb{D})$,
$P_+(u) \in H^p(\mathbb{D})$, $\tilde{u} \in h^p(\mathbb{D})$,
$u + i \tilde{u} \in H^p(\mathbb{D})$, and $\|u + i \tilde{u}\|_p \le B_p \|u\|_p$. -/
theorem riesz_harmonicConjugate_bound {p : ℝ≥0∞} (hp1 : 1 < p) (hptop : p < ⊤) :
    ∃ B : ℝ, 0 < B ∧ ∀ u : ℂ → ℂ, MemHarmonicHardy p u →
      MemAnalyticHardy p (rieszProjection u) ∧
        MemHarmonicHardy p (harmonicConjugate u) ∧
        MemAnalyticHardy p (fun z ↦ u z + Complex.I * harmonicConjugate u z) ∧
        hardyNorm p (fun z ↦ u z + Complex.I * harmonicConjugate u z) ≤ B * hardyNorm p u := by
  obtain ⟨A, hA_pos, hA⟩ := rieszProjection_theorem hp1 hptop
  set B : ℝ := 2 * A + 1
  have hB_pos : 0 < B := by positivity
  refine ⟨B, hB_pos, fun u hu ↦ ?_⟩
  have hu_iff := memHarmonicHardy_iff.mp hu
  rcases hu_iff with ⟨hp_ge1, hharm, hfin⟩
  have hproj_enorm : hardyENorm p (rieszProjection u) ≤ ENNReal.ofReal A * hardyENorm p u := by
    rw [hardyENorm_of_ne_top hptop.ne]
    refine iSup_le fun ⟨s, hs0, hs1⟩ ↦ ?_
    set ρ : ℝ := Real.sqrt s
    have hρ0 : 0 < ρ := Real.sqrt_pos.mpr hs0
    have hρ1 : ρ < 1 := by
      dsimp [ρ]
      rw [Real.sqrt_lt' zero_lt_one, one_pow]
      exact hs1
    have hρ_sq : ρ * ρ = s := Real.mul_self_sqrt hs0.le
    let u_ρ : ℂ → ℂ := fun z ↦ u ((ρ : ℂ) * z)
    have hu_ρ_mem : MemLp u_ρ p Complex.unitCircleMeasure :=
      memLp_radial_slice_of_continuousOn hharm.continuousOn hρ0.le hρ1
    have hu_ρ_harm : InnerProductSpace.HarmonicOnNhd u_ρ (ball (0 : ℂ) 1) := by
      have hh := Complex.analyticOnNhd_harmonicAnalyticPart hharm
      have hg := Complex.analyticOnNhd_harmonicCoanalyticPart hharm
      have hh_dil : AnalyticOnNhd ℂ
          (fun z ↦ Complex.harmonicAnalyticPart u ((ρ : ℂ) * z)) (ball (0 : ℂ) 1) :=
        hh.comp (analyticOnNhd_const.mul analyticOnNhd_id) fun z hz ↦ by
          rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hρ0.le]
          exact (mul_le_of_le_one_right hρ0.le (mem_ball_zero_iff.mp hz).le).trans_lt hρ1
      have hg_dil : AnalyticOnNhd ℂ (fun z ↦ Complex.harmonicCoanalyticPart u ((ρ : ℂ) * z))
          (ball (0 : ℂ) 1) :=
        hg.comp (analyticOnNhd_const.mul analyticOnNhd_id) fun z hz ↦ by
          rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hρ0.le]
          exact (mul_le_of_le_one_right hρ0.le (mem_ball_zero_iff.mp hz).le).trans_lt hρ1
      have hsum := Complex.harmonicOnNhd_add_conj_of_analyticOnNhd hh_dil hg_dil
      intro z hz
      refine (InnerProductSpace.harmonicAt_congr_nhds ?_).mp (hsum z hz)
      filter_upwards [isOpen_ball.mem_nhds hz] with ζ hζ
      have hζ_ρ : (ρ : ℂ) * ζ ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hρ0.le]
        exact (mul_le_of_le_one_right hρ0.le (mem_ball_zero_iff.mp hζ).le).trans_lt hρ1
      exact Complex.harmonicAnalyticPart_add_conj_harmonicCoanalyticPart hharm hζ_ρ
    have hu_ρ_cont : ContinuousOn u_ρ (closedBall (0 : ℂ) 1) :=
      hharm.continuousOn.comp (continuous_const.mul continuous_id).continuousOn fun z hz ↦ by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hρ0.le]
        exact (mul_le_of_le_one_right hρ0.le (mem_closedBall_zero_iff.mp hz)).trans_lt hρ1
    have hu_ρ_eq_P : ∀ z ∈ ball (0 : ℂ) 1, u_ρ z = Complex.complexPoissonIntegral u_ρ z :=
      fun z hz ↦ eq_complexPoissonIntegral_of_harmonicOnNhd_of_continuousOn
        hu_ρ_harm hu_ρ_cont (ball_subset_closedBall hz)
    have hproj_dil : ∀ z ∈ ball (0 : ℂ) 1,
        rieszProjection u ((ρ : ℂ) * z) = boundaryRieszProj u_ρ z := by
      intro z hz
      have hmap_ball : ∀ ζ ∈ ball (0 : ℂ) 1, (ρ : ℂ) * ζ ∈ ball (0 : ℂ) 1 := fun ζ hζ ↦ by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hρ0.le]
        exact (mul_le_of_le_one_right hρ0.le (mem_ball_zero_iff.mp hζ).le).trans_lt hρ1
      have hdil_diff : DifferentiableOn ℂ (fun ζ : ℂ ↦ (ρ : ℂ) * ζ) (ball (0 : ℂ) 1) :=
        differentiableOn_id.const_mul (ρ : ℂ)
      have h1 : rieszProjection u_ρ z = rieszProjection u ((ρ : ℂ) * z) := by
        rw [rieszProjection_def]
        exact Complex.harmonicAnalyticPart_eq_of_add_conj
          ((differentiableOn_rieszProjection hharm).comp hdil_diff hmap_ball)
          ((Complex.differentiableOn_harmonicCoanalyticPart hharm).comp hdil_diff hmap_ball)
          (by simp)
          (fun ζ hζ ↦ by
            dsimp only [Function.comp_apply, u_ρ]
            rw [rieszProjection_def]
            exact (Complex.harmonicAnalyticPart_add_conj_harmonicCoanalyticPart hharm
              (hmap_ball ζ hζ)).symm) hz
      have h2 : rieszProjection u_ρ z = rieszProjection (Complex.complexPoissonIntegral u_ρ) z := by
        rw [rieszProjection_def]
        exact Complex.harmonicAnalyticPart_eq_of_add_conj
          (differentiableOn_rieszProjection (harmonicOnNhd_complexPoissonIntegral_of_integrable
            (hu_ρ_mem.integrable hp_ge1)))
          (Complex.differentiableOn_harmonicCoanalyticPart
            (harmonicOnNhd_complexPoissonIntegral_of_integrable (hu_ρ_mem.integrable hp_ge1)))
          (Complex.harmonicCoanalyticPart_zero _)
          (fun ζ hζ ↦ by
            rw [rieszProjection_def]
            exact (hu_ρ_eq_P ζ hζ).trans
              (Complex.harmonicAnalyticPart_add_conj_harmonicCoanalyticPart
                (harmonicOnNhd_complexPoissonIntegral_of_integrable
                  (hu_ρ_mem.integrable hp_ge1)) hζ).symm) hz
      rw [← h1, h2, rieszProjection_complexPoissonIntegral (hu_ρ_mem.integrable hp_ge1) hz]
    have hae_slice : (fun w ↦ rieszProjection u ((s : ℂ) * w)) =ᵐ[Complex.unitCircleMeasure]
        fun w ↦ boundaryRieszProj u_ρ ((ρ : ℂ) * w) := by
      filter_upwards [Complex.ae_mem_unitCircleSet] with w hw
      rw [Complex.unitCircleSet_def] at hw
      have hz_ρ : (ρ : ℂ) * w ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_mul, mem_sphere_zero_iff_norm.mp hw, mul_one,
          Complex.norm_of_nonneg hρ0.le]
        exact hρ1
      rw [← hproj_dil _ hz_ρ, ← mul_assoc, ← Complex.ofReal_mul, hρ_sq]
    rw [eLpNorm_congr_ae hae_slice]
    obtain ⟨hC_an, hC_norm⟩ := hA u_ρ hu_ρ_mem
    have hslice_le_hardy : eLpNorm (fun w ↦ boundaryRieszProj u_ρ ((ρ : ℂ) * w))
        p Complex.unitCircleMeasure ≤ hardyENorm p (boundaryRieszProj u_ρ) := by
      rw [hardyENorm_of_ne_top hptop.ne]
      exact le_iSup (fun r : Ioo (0 : ℝ) 1 ↦
        eLpNorm (fun w ↦ boundaryRieszProj u_ρ ((r.1 : ℂ) * w)) p Complex.unitCircleMeasure)
        ⟨ρ, hρ0, hρ1⟩
    have hhardy_le : hardyENorm p (boundaryRieszProj u_ρ) ≤
        ENNReal.ofReal A * eLpNorm u_ρ p Complex.unitCircleMeasure := by
      rw [← ENNReal.ofReal_toReal (memAnalyticHardy_iff.mp hC_an).2.2.ne,
        ← hardyNorm_def]
      refine (ENNReal.ofReal_le_ofReal hC_norm).trans_eq ?_
      rw [ENNReal.ofReal_mul hA_pos.le, circleLpNorm_def,
        ENNReal.ofReal_toReal hu_ρ_mem.eLpNorm_ne_top]
    have hu_ρ_le : eLpNorm u_ρ p Complex.unitCircleMeasure ≤ hardyENorm p u := by
      rw [hardyENorm_of_ne_top hptop.ne]
      exact le_iSup (fun r : Ioo (0 : ℝ) 1 ↦
        eLpNorm (fun w ↦ u ((r.1 : ℂ) * w)) p Complex.unitCircleMeasure) ⟨ρ, hρ0, hρ1⟩
    exact hslice_le_hardy.trans (hhardy_le.trans (mul_le_mul_right hu_ρ_le _))
  have hproj_fin : hardyENorm p (rieszProjection u) < ⊤ :=
    hproj_enorm.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin)
  have hproj_mem : MemAnalyticHardy p (rieszProjection u) := by
    rw [memAnalyticHardy_iff]
    exact ⟨hp_ge1, differentiableOn_rieszProjection hharm, hproj_fin⟩
  have hsum_enorm : hardyENorm p (fun z ↦ u z + Complex.I * harmonicConjugate u z) ≤
      ENNReal.ofReal B * hardyENorm p u := by
    rw [hardyENorm_of_ne_top hptop.ne]
    refine iSup_le fun r ↦ ?_
    have hae_rel : (fun w ↦ u ((r.1 : ℂ) * w) +
          Complex.I * harmonicConjugate u ((r.1 : ℂ) * w)) =ᵐ[Complex.unitCircleMeasure]
        (fun _ ↦ -u 0) + (2 : ℂ) • (fun w ↦ rieszProjection u ((r.1 : ℂ) * w)) := by
      filter_upwards with w
      exact add_I_mul_harmonicConjugate u ((r.1 : ℂ) * w)
    rw [eLpNorm_congr_ae hae_rel]
    have htri := eLpNorm_add_le
      (f := fun _ : ℂ ↦ -u 0)
      (g := (2 : ℂ) • fun w ↦ rieszProjection u ((r.1 : ℂ) * w))
      (μ := Complex.unitCircleMeasure) hp_ge1
    have hc_u0 : eLpNorm (fun _ : ℂ ↦ -u 0) p Complex.unitCircleMeasure ≤ hardyENorm p u := by
      have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
      rw [eLpNorm_const _ hp0 (IsProbabilityMeasure.ne_zero _), measure_univ, ENNReal.one_rpow,
        mul_one, ← ofReal_norm, norm_neg, ← ENNReal.ofReal_toReal hfin.ne, ← hardyNorm_def]
      exact ENNReal.ofReal_le_ofReal (norm_zero_le_hardyNorm hu)
    have h2_proj : eLpNorm ((2 : ℂ) • fun w ↦ rieszProjection u ((r.1 : ℂ) * w))
        p Complex.unitCircleMeasure ≤ ENNReal.ofReal (2 * A) * hardyENorm p u := by
      rw [eLpNorm_const_smul, ← ofReal_norm, Complex.norm_ofNat,
        ENNReal.ofReal_mul zero_le_two, mul_assoc]
      refine mul_le_mul_right ?_ _
      refine le_trans ?_ hproj_enorm
      rw [hardyENorm_of_ne_top hptop.ne]
      exact le_iSup (fun s : Ioo (0 : ℝ) 1 ↦
        eLpNorm (fun w ↦ rieszProjection u ((s.1 : ℂ) * w)) p Complex.unitCircleMeasure) r
    calc
      eLpNorm ((fun _ : ℂ ↦ -u 0) + (2 : ℂ) • fun w ↦ rieszProjection u ((r.1 : ℂ) * w))
          p Complex.unitCircleMeasure
          ≤ hardyENorm p u + ENNReal.ofReal (2 * A) * hardyENorm p u :=
            htri.trans (add_le_add hc_u0 h2_proj)
      _ = ENNReal.ofReal B * hardyENorm p u := by
            dsimp [B]
            rw [ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_one]
            ring
  have hsum_fin : hardyENorm p (fun z ↦ u z + Complex.I * harmonicConjugate u z) < ⊤ :=
    hsum_enorm.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin)
  have hsum_diff : DifferentiableOn ℂ
      (fun z ↦ u z + Complex.I * harmonicConjugate u z) (ball (0 : ℂ) 1) := by
    have heq : EqOn (fun z ↦ u z + Complex.I * harmonicConjugate u z)
        (fun z ↦ -u 0 + 2 * rieszProjection u z) (ball (0 : ℂ) 1) :=
      fun z _ ↦ add_I_mul_harmonicConjugate u z
    exact ((differentiableOn_const (-u 0)).add
      ((differentiableOn_rieszProjection hharm).const_mul 2)).congr fun z hz ↦ heq hz
  have hsum_mem : MemAnalyticHardy p (fun z ↦ u z + Complex.I * harmonicConjugate u z) := by
    rw [memAnalyticHardy_iff]
    exact ⟨hp_ge1, hsum_diff, hsum_fin⟩
  have hconj_fin : hardyENorm p (harmonicConjugate u) < ⊤ := by
    rw [hardyENorm_of_ne_top hptop.ne]
    refine lt_of_le_of_lt
      (b := hardyENorm p (fun z ↦ u z + Complex.I * harmonicConjugate u z) + hardyENorm p u)
      (iSup_le fun r ↦ ?_) (ENNReal.add_lt_top.mpr ⟨hsum_fin, hfin⟩)
    have hae_c : (fun w ↦ harmonicConjugate u ((r.1 : ℂ) * w)) =ᵐ[Complex.unitCircleMeasure]
        (-Complex.I) • ((fun w ↦ u ((r.1 : ℂ) * w) +
          Complex.I * harmonicConjugate u ((r.1 : ℂ) * w)) -
          fun w ↦ u ((r.1 : ℂ) * w)) := by
      filter_upwards with w
      dsimp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      calc
        harmonicConjugate u ((r.1 : ℂ) * w)
            = (-Complex.I * Complex.I) * harmonicConjugate u ((r.1 : ℂ) * w) := by
              rw [neg_mul, Complex.I_mul_I, neg_neg, one_mul]
        _ = -Complex.I * (u ((r.1 : ℂ) * w) +
              Complex.I * harmonicConjugate u ((r.1 : ℂ) * w) - u ((r.1 : ℂ) * w)) := by ring
    rw [eLpNorm_congr_ae hae_c, eLpNorm_const_smul, ← ofReal_norm, norm_neg, Complex.norm_I,
      ENNReal.ofReal_one, one_mul]
    refine (eLpNorm_sub_le hp_ge1).trans (add_le_add ?_ ?_)
    · rw [hardyENorm_of_ne_top hptop.ne]
      exact le_iSup (fun s : Ioo (0 : ℝ) 1 ↦
        eLpNorm (fun w ↦ u ((s.1 : ℂ) * w) + Complex.I * harmonicConjugate u ((s.1 : ℂ) * w))
          p Complex.unitCircleMeasure) r
    · rw [hardyENorm_of_ne_top hptop.ne]
      exact le_iSup (fun s : Ioo (0 : ℝ) 1 ↦
        eLpNorm (fun w ↦ u ((s.1 : ℂ) * w)) p Complex.unitCircleMeasure) r
  have hconj_mem : MemHarmonicHardy p (harmonicConjugate u) := by
    rw [memHarmonicHardy_iff]
    exact ⟨hp_ge1, harmonicOnNhd_harmonicConjugate hharm, hconj_fin⟩
  have hsum_norm : hardyNorm p (fun z ↦ u z + Complex.I * harmonicConjugate u z) ≤
      B * hardyNorm p u := by
    rw [hardyNorm_def, hardyNorm_def, ← ENNReal.toReal_ofReal hB_pos.le, ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin.ne) hsum_enorm
  exact ⟨hproj_mem, hconj_mem, hsum_mem, hsum_norm⟩

/-- Analytic Hardy boundary representation ($1 \le p \le \infty$): every $g \in H^p(\mathbb{D})$
admits a boundary function $\phi \in L^p(\mathbb{T})$ such that $g(z) = P[\phi](z)$ for all
$z \in \mathbb{D}$. -/
theorem exists_complexPoissonIntegral_of_memAnalyticHardy {p : ℝ≥0∞} {g : ℂ → ℂ}
    (hg : MemAnalyticHardy p g) :
    ∃ φ : ℂ → ℂ, MemLp φ p Complex.unitCircleMeasure ∧
      ∀ z ∈ ball (0 : ℂ) 1, g z = Complex.complexPoissonIntegral φ z := by
  have hg_iff := memAnalyticHardy_iff.mp hg
  rcases hg_iff with ⟨hp1, hdiff, hfin⟩
  by_cases htop : p = ⊤
  · subst htop
    have hg2 : MemAnalyticHardy 2 g := by
      rw [memAnalyticHardy_iff]
      refine ⟨one_le_two, hdiff, ?_⟩
      rw [hardyENorm_of_ne_top (by norm_num)]
      refine lt_of_le_of_lt (b := ENNReal.ofReal (hardyNorm ⊤ g)) (iSup_le fun r ↦ ?_)
        ENNReal.ofReal_lt_top
      refine (eLpNorm_le_of_ae_bound
        (memLp_radial_slice_of_continuousOn (p := 2) hdiff.continuousOn
          r.2.1.le r.2.2).aestronglyMeasurable (C := hardyNorm ⊤ g) ?_).trans_eq (by simp)
      filter_upwards [Complex.ae_mem_unitCircleSet] with w hw
      rw [Complex.unitCircleSet_def] at hw
      have hz : (r.1 : ℂ) * w ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_mul, mem_sphere_zero_iff_norm.mp hw, mul_one,
          Complex.norm_of_nonneg r.2.1.le]
        exact r.2.2
      rw [hardyNorm_def, ← ENNReal.ofReal_le_iff_le_toReal hfin.ne,
        ofReal_norm, eNorm_eq_nnNorm, hardyENorm_top]
      exact le_iSup (fun ζ : ball (0 : ℂ) 1 ↦ (‖g ζ.1‖₊ : ℝ≥0∞)) ⟨(r.1 : ℂ) * w, hz⟩
    have hq2_eq : ENNReal.ofReal 2 = (2 : ℝ≥0∞) := ENNReal.ofReal_ofNat 2
    let _ : Fact ((1 : ℝ) ≤ 2) := ⟨one_le_two⟩
    obtain ⟨_, hbd2⟩ := (memAnalyticHardy_ofReal_iff_satisfiesHardyBound one_le_two).mp
      (hq2_eq.symm ▸ hg2)
    let G : Complex.DiskHardySpace 2 := Complex.DiskHardySpace.mkOfDifferentiableOn g hdiff hbd2
    let bv := Complex.DiskHardySpace.boundaryLp 2 G
    let φ : ℂ → ℂ := fun w ↦
      (bv : AddCircle (1 : ℝ) → ℂ) (invToUnitCircle w)
    have hvol : PolydiscHardyCore.unitCircleMeasure = (volume : Measure UnitAddCircle) := by
      rw [PolydiscHardyCore.unitCircleMeasure_def]
      simp [AddCircle.volume_eq_smul_haarAddCircle]
    have hφ_mem2 : MemLp φ 2 Complex.unitCircleMeasure := by
      rw [← hq2_eq, memLp_unitCircleMeasure_iff_unitAddCircle]
      simp_rw [φ, invToUnitCircle_toUnitCircle]
      rw [← hvol]
      exact Lp.memLp bv
    have hφ_int : Integrable φ Complex.unitCircleMeasure := hφ_mem2.integrable one_le_two
    have hg_eq_P : ∀ z ∈ ball (0 : ℂ) 1, g z = Complex.complexPoissonIntegral φ z := by
      intro z hz
      have hG_z : G z = g z := Complex.DiskHardySpace.mkOfDifferentiableOn_apply_of_mem _ _ hz
      rw [← hG_z]
      have hL : Tendsto (fun r : ℝ ↦ G ((r : ℂ) * z)) (𝓝[<] (1 : ℝ)) (𝓝 (G z)) := by
        have hc : Continuous (fun r : ℝ ↦ (r : ℂ) * z) :=
          Complex.continuous_ofReal.mul continuous_const
        have h1 : Tendsto (fun r : ℝ ↦ (r : ℂ) * z) (𝓝 (1 : ℝ)) (𝓝 z) := by
          have ht := hc.tendsto 1
          rwa [Complex.ofReal_one, one_mul] at ht
        exact ((G.analyticAt hz).continuousAt.tendsto.comp h1).mono_left nhdsWithin_le_nhds
      have hK_cont := continuous_poissonKernel_toUnitCircle hz
      obtain ⟨MK, hMK⟩ := isCompact_univ.exists_bound_of_continuousOn hK_cont.continuousOn
      let uFn := fun r : ℝ ↦
        if hr : r ∈ Ico (0 : ℝ) 1 then
          Complex.DiskHardySpace.radialSliceLp 2 r hr.1 hr.2 G
        else 0
      have hR : Tendsto
          (fun r : ℝ ↦ ∫ s : UnitAddCircle,
            (poissonKernel 0 z (toUnitCircle s) : ℂ) *
              (uFn r : AddCircle (1 : ℝ) → ℂ) s)
          (𝓝[<] (1 : ℝ))
          (𝓝 (∫ s : UnitAddCircle,
            (poissonKernel 0 z (toUnitCircle s) : ℂ) *
              (bv : AddCircle (1 : ℝ) → ℂ) s)) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (Eventually.of_forall fun r ↦ ?_)
          (by simpa only [mul_zero] using (tendsto_iff_norm_sub_tendsto_zero.mp
            (Complex.DiskHardySpace.tendsto_radialSliceLp_boundaryLp 2 G)).const_mul MK)
        have hm_v : ∀ v : Lp ℂ (ENNReal.ofReal 2) PolydiscHardyCore.unitCircleMeasure,
            Integrable (fun s : UnitAddCircle ↦
              (poissonKernel 0 z (toUnitCircle s) : ℂ) * (v : AddCircle (1 : ℝ) → ℂ) s) volume :=
          fun v ↦ by
            have hv_int : Integrable (v : AddCircle (1 : ℝ) → ℂ) volume := by
              rw [← hvol]
              exact (Lp.memLp v).integrable (by rw [hq2_eq]; exact one_le_two)
            refine (hv_int.norm.const_mul MK).mono'
              ((Complex.continuous_ofReal.comp hK_cont).aestronglyMeasurable.fun_mul
                hv_int.aestronglyMeasurable)
              (Eventually.of_forall fun s ↦ ?_)
            rw [norm_mul, Complex.norm_real]
            exact mul_le_mul_of_nonneg_right (hMK s (mem_univ s)) (norm_nonneg _)
        rw [← integral_sub (hm_v (uFn r)) (hm_v bv)]
        have hv_sub_int : Integrable (fun s : UnitAddCircle ↦
            ((uFn r - bv : Lp ℂ (ENNReal.ofReal 2) PolydiscHardyCore.unitCircleMeasure) :
              AddCircle (1 : ℝ) → ℂ) s) volume := by
          rw [← hvol]
          exact (Lp.memLp _).integrable (by rw [hq2_eq]; exact one_le_two)
        calc
          ‖∫ s : UnitAddCircle,
              ((poissonKernel 0 z (toUnitCircle s) : ℂ) * (uFn r : AddCircle (1 : ℝ) → ℂ) s -
                (poissonKernel 0 z (toUnitCircle s) : ℂ) * (bv : AddCircle (1 : ℝ) → ℂ) s)‖
              ≤ MK * ∫ s : UnitAddCircle,
                  ‖((uFn r - bv : Lp ℂ _ _) : AddCircle (1 : ℝ) → ℂ) s‖ := by
                refine (norm_integral_le_integral_norm _).trans ?_
                rw [← integral_const_mul]
                refine integral_mono_ae ((hm_v (uFn r)).sub (hm_v bv)).norm
                  (hv_sub_int.norm.const_mul MK) ?_
                have hcoe_sub : ((uFn r - bv : Lp ℂ _ _) : AddCircle (1 : ℝ) → ℂ) =ᵐ[volume]
                    (uFn r : AddCircle (1 : ℝ) → ℂ) - (bv : AddCircle (1 : ℝ) → ℂ) := by
                  rw [← hvol]
                  exact Lp.coeFn_sub (uFn r) bv
                filter_upwards [hcoe_sub] with s hs
                rw [← mul_sub, norm_mul, Complex.norm_real, hs, Pi.sub_apply]
                exact mul_le_mul_of_nonneg_right (hMK s (mem_univ s)) (norm_nonneg _)
          _ ≤ MK * ‖uFn r - bv‖ := by
                refine mul_le_mul_of_nonneg_left ?_
                  ((norm_nonneg _).trans (hMK 0 (mem_univ 0)))
                rw [Lp.norm_def, ← hvol]
                have he1 : ∫ s : UnitAddCircle,
                    ‖((uFn r - bv : Lp ℂ _ _) : AddCircle (1 : ℝ) → ℂ) s‖
                      ∂PolydiscHardyCore.unitCircleMeasure =
                    (eLpNorm (uFn r - bv : Lp ℂ _ _) 1
                      PolydiscHardyCore.unitCircleMeasure).toReal := by
                  have hsub_int := (Lp.memLp (uFn r - bv)).integrable
                    (by rw [hq2_eq]; exact one_le_two)
                  rw [eLpNorm_one_eq_lintegral_eNorm hsub_int.aestronglyMeasurable,
                    ← ofReal_integral_norm_eq_lintegral_eNorm hsub_int,
                    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
                rw [he1]
                exact ENNReal.toReal_mono (Lp.memLp _).eLpNorm_ne_top
                  (eLpNorm_le_eLpNorm_of_exponent_le (by rw [hq2_eq]; exact one_le_two))
      have hEq_lim : Complex.complexPoissonIntegral φ z =
          ∫ s : UnitAddCircle,
            (poissonKernel 0 z (toUnitCircle s) : ℂ) * (bv : AddCircle (1 : ℝ) → ℂ) s := by
        rw [complexPoissonIntegral_eq_integral_unitCircleMeasure hφ_int hz,
          integral_unitCircleMeasure_eq_unitAddCircle]
        refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
        dsimp only [φ]
        rw [unitPoissonKernel_mul_conj (toUnitCircle_mem_sphere s), invToUnitCircle_toUnitCircle]
      rw [hEq_lim]
      refine tendsto_nhds_unique hL (hR.congr' ?_)
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
      symm
      dsimp only [uFn]
      simp only [hr0.le, hr1, mem_Ico, and_self, ↓reduceDIte]
      have hslice_ae : (Complex.DiskHardySpace.radialSliceLp 2 r hr0.le hr1 G :
          AddCircle (1 : ℝ) → ℂ) =ᵐ[volume]
          fun s : UnitAddCircle ↦ G ((r : ℂ) * toUnitCircle s) := by
        let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
        rw [← hvol]
        refine (Complex.DiskHardySpace.radialSliceLp_ae_eq r hr0.le hr1 G).mono fun s hs ↦ ?_
        rw [hs]
        dsimp only
        rw [PolydiscHardyCore.circleChar_def, fourier_apply, one_zsmul, ← toUnitCircle_def]
      have hcongr_r : ∫ s : UnitAddCircle,
          (poissonKernel 0 z (toUnitCircle s) : ℂ) *
            (Complex.DiskHardySpace.radialSliceLp 2 r hr0.le hr1 G : AddCircle (1 : ℝ) → ℂ) s =
          ∫ s : UnitAddCircle,
            (poissonKernel 0 z (toUnitCircle s) : ℂ) * G ((r : ℂ) * toUnitCircle s) :=
        integral_congr_ae (hslice_ae.mono fun s hs ↦ by dsimp only; rw [hs])
      rw [hcongr_r]
      have hdil_an : AnalyticOnNhd ℂ (fun ζ ↦ G ((r : ℂ) * ζ)) (ball (0 : ℂ) 1) :=
        (G.differentiableOn.analyticOnNhd isOpen_ball).comp
          (analyticOnNhd_const.mul analyticOnNhd_id) fun ζ hζ ↦ by
            rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr0.le]
            exact (mul_le_of_le_one_right hr0.le (mem_ball_zero_iff.mp hζ).le).trans_lt hr1
      have hdil_harm : InnerProductSpace.HarmonicOnNhd
          (fun ζ ↦ G ((r : ℂ) * ζ)) (ball (0 : ℂ) 1) := by
        simpa using Complex.harmonicOnNhd_add_conj_of_analyticOnNhd hdil_an
          (analyticOnNhd_const (v := (0 : ℂ)))
      have hdil_cont : ContinuousOn (fun ζ ↦ G ((r : ℂ) * ζ)) (closedBall (0 : ℂ) 1) :=
        G.continuousOn.comp (continuous_const.mul continuous_id).continuousOn fun ζ hζ ↦ by
          rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr0.le]
          exact (mul_le_of_le_one_right hr0.le (mem_closedBall_zero_iff.mp hζ)).trans_lt hr1
      have heq_P := eq_complexPoissonIntegral_of_harmonicOnNhd_of_continuousOn
        hdil_harm hdil_cont (ball_subset_closedBall hz)
      have hint_dil : Integrable (fun w ↦ G ((r : ℂ) * w)) Complex.unitCircleMeasure :=
        (memLp_radial_slice_of_continuousOn (p := 1) G.continuousOn hr0.le hr1).integrable le_rfl
      rw [heq_P, complexPoissonIntegral_eq_integral_unitCircleMeasure hint_dil hz,
        integral_unitCircleMeasure_eq_unitAddCircle]
      refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
      dsimp only
      rw [unitPoissonKernel_mul_conj (toUnitCircle_mem_sphere s)]
    have hφ_mem_top : MemLp φ ⊤ Complex.unitCircleMeasure := by
      refine MemLp.of_bound hφ_int.aestronglyMeasurable (hardyNorm ⊤ g) ?_
      filter_upwards [ae_tendsto_complexPoissonIntegral_radial hφ_int,
        Complex.ae_mem_unitCircleSet] with w hlim hw
      rw [Complex.unitCircleSet_def] at hw
      refine le_of_tendsto (continuous_norm.continuousAt.tendsto.comp hlim) ?_
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
      have hz : (r : ℂ) * w ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_mul, mem_sphere_zero_iff_norm.mp hw, mul_one,
          Complex.norm_of_nonneg hr0.le]
        exact hr1
      dsimp only [Function.comp_apply]
      rw [← hg_eq_P _ hz, hardyNorm_def, ← ENNReal.ofReal_le_iff_le_toReal hfin.ne,
        ofReal_norm, eNorm_eq_nnNorm, hardyENorm_top]
      exact le_iSup (fun ζ : ball (0 : ℂ) 1 ↦ (‖g ζ.1‖₊ : ℝ≥0∞)) ⟨(r : ℂ) * w, hz⟩
    exact ⟨φ, hφ_mem_top, hg_eq_P⟩
  · set q : ℝ := p.toReal
    have hp_eq : ENNReal.ofReal q = p := ENNReal.ofReal_toReal htop
    have hq1 : 1 ≤ q := by simpa using ENNReal.toReal_mono htop hp1
    let _ : Fact (1 ≤ q) := ⟨hq1⟩
    obtain ⟨_, hbd⟩ := (memAnalyticHardy_ofReal_iff_satisfiesHardyBound hq1).mp (hp_eq.symm ▸ hg)
    let G : Complex.DiskHardySpace q := Complex.DiskHardySpace.mkOfDifferentiableOn g hdiff hbd
    let bv := Complex.DiskHardySpace.boundaryLp q G
    let φ : ℂ → ℂ := fun w ↦ (bv : AddCircle (1 : ℝ) → ℂ) (invToUnitCircle w)
    have hvol : PolydiscHardyCore.unitCircleMeasure = (volume : Measure UnitAddCircle) := by
      rw [PolydiscHardyCore.unitCircleMeasure_def]
      simp [AddCircle.volume_eq_smul_haarAddCircle]
    have hφ_mem : MemLp φ p Complex.unitCircleMeasure := by
      rw [← hp_eq, memLp_unitCircleMeasure_iff_unitAddCircle]
      simp_rw [φ, invToUnitCircle_toUnitCircle]
      rw [← hvol]
      exact Lp.memLp bv
    have hφ_int : Integrable φ Complex.unitCircleMeasure := hφ_mem.integrable hp1
    refine ⟨φ, hφ_mem, fun z hz ↦ ?_⟩
    have hG_z : G z = g z := Complex.DiskHardySpace.mkOfDifferentiableOn_apply_of_mem _ _ hz
    rw [← hG_z]
    have hL : Tendsto (fun r : ℝ ↦ G ((r : ℂ) * z)) (𝓝[<] (1 : ℝ)) (𝓝 (G z)) := by
      have hc : Continuous (fun r : ℝ ↦ (r : ℂ) * z) :=
        Complex.continuous_ofReal.mul continuous_const
      have h1 : Tendsto (fun r : ℝ ↦ (r : ℂ) * z) (𝓝 (1 : ℝ)) (𝓝 z) := by
        have ht := hc.tendsto 1
        rwa [Complex.ofReal_one, one_mul] at ht
      exact ((G.analyticAt hz).continuousAt.tendsto.comp h1).mono_left nhdsWithin_le_nhds
    have hK_cont := continuous_poissonKernel_toUnitCircle hz
    obtain ⟨MK, hMK⟩ := isCompact_univ.exists_bound_of_continuousOn hK_cont.continuousOn
    let uFn := fun r : ℝ ↦
      if hr : r ∈ Ico (0 : ℝ) 1 then
        Complex.DiskHardySpace.radialSliceLp q r hr.1 hr.2 G
      else 0
    have hR : Tendsto
        (fun r : ℝ ↦ ∫ s : UnitAddCircle,
          (poissonKernel 0 z (toUnitCircle s) : ℂ) *
            (uFn r : AddCircle (1 : ℝ) → ℂ) s)
        (𝓝[<] (1 : ℝ))
        (𝓝 (∫ s : UnitAddCircle,
          (poissonKernel 0 z (toUnitCircle s) : ℂ) *
            (bv : AddCircle (1 : ℝ) → ℂ) s)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (Eventually.of_forall fun r ↦ ?_)
        (by simpa only [mul_zero] using (tendsto_iff_norm_sub_tendsto_zero.mp
          (Complex.DiskHardySpace.tendsto_radialSliceLp_boundaryLp q G)).const_mul MK)
      have hm_v : ∀ v : Lp ℂ (ENNReal.ofReal q) PolydiscHardyCore.unitCircleMeasure,
          Integrable (fun s : UnitAddCircle ↦
            (poissonKernel 0 z (toUnitCircle s) : ℂ) * (v : AddCircle (1 : ℝ) → ℂ) s) volume :=
        fun v ↦ by
          have hv_int : Integrable (v : AddCircle (1 : ℝ) → ℂ) volume := by
            rw [← hvol]
            exact (Lp.memLp v).integrable (by rw [hp_eq]; exact hp1)
          refine (hv_int.norm.const_mul MK).mono'
            ((Complex.continuous_ofReal.comp hK_cont).aestronglyMeasurable.fun_mul
              hv_int.aestronglyMeasurable)
            (Eventually.of_forall fun s ↦ ?_)
          rw [norm_mul, Complex.norm_real]
          exact mul_le_mul_of_nonneg_right (hMK s (mem_univ s)) (norm_nonneg _)
      rw [← integral_sub (hm_v (uFn r)) (hm_v bv)]
      have hv_sub_int : Integrable (fun s : UnitAddCircle ↦
          ((uFn r - bv : Lp ℂ (ENNReal.ofReal q) PolydiscHardyCore.unitCircleMeasure) :
            AddCircle (1 : ℝ) → ℂ) s) volume := by
        rw [← hvol]
        exact (Lp.memLp _).integrable (by rw [hp_eq]; exact hp1)
      calc
        ‖∫ s : UnitAddCircle,
            ((poissonKernel 0 z (toUnitCircle s) : ℂ) * (uFn r : AddCircle (1 : ℝ) → ℂ) s -
              (poissonKernel 0 z (toUnitCircle s) : ℂ) * (bv : AddCircle (1 : ℝ) → ℂ) s)‖
            ≤ MK * ∫ s : UnitAddCircle,
                ‖((uFn r - bv : Lp ℂ _ _) : AddCircle (1 : ℝ) → ℂ) s‖ := by
              refine (norm_integral_le_integral_norm _).trans ?_
              rw [← integral_const_mul]
              refine integral_mono_ae ((hm_v (uFn r)).sub (hm_v bv)).norm
                (hv_sub_int.norm.const_mul MK) ?_
              have hcoe_sub : ((uFn r - bv : Lp ℂ _ _) : AddCircle (1 : ℝ) → ℂ) =ᵐ[volume]
                  (uFn r : AddCircle (1 : ℝ) → ℂ) - (bv : AddCircle (1 : ℝ) → ℂ) := by
                rw [← hvol]
                exact Lp.coeFn_sub (uFn r) bv
              filter_upwards [hcoe_sub] with s hs
              rw [← mul_sub, norm_mul, Complex.norm_real, hs, Pi.sub_apply]
              exact mul_le_mul_of_nonneg_right (hMK s (mem_univ s)) (norm_nonneg _)
        _ ≤ MK * ‖uFn r - bv‖ := by
              refine mul_le_mul_of_nonneg_left ?_
                ((norm_nonneg _).trans (hMK 0 (mem_univ 0)))
              rw [Lp.norm_def, ← hvol]
              have he1 : ∫ s : UnitAddCircle,
                  ‖((uFn r - bv : Lp ℂ _ _) : AddCircle (1 : ℝ) → ℂ) s‖
                    ∂PolydiscHardyCore.unitCircleMeasure =
                  (eLpNorm (uFn r - bv : Lp ℂ _ _) 1
                    PolydiscHardyCore.unitCircleMeasure).toReal := by
                have hsub_int := (Lp.memLp (uFn r - bv)).integrable
                  (by rw [hp_eq]; exact hp1)
                rw [eLpNorm_one_eq_lintegral_eNorm hsub_int.aestronglyMeasurable,
                  ← ofReal_integral_norm_eq_lintegral_eNorm hsub_int,
                  ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
              rw [he1]
              exact ENNReal.toReal_mono (Lp.memLp _).eLpNorm_ne_top
                (eLpNorm_le_eLpNorm_of_exponent_le (by rw [hp_eq]; exact hp1))
    have hEq_lim : Complex.complexPoissonIntegral φ z =
        ∫ s : UnitAddCircle,
          (poissonKernel 0 z (toUnitCircle s) : ℂ) * (bv : AddCircle (1 : ℝ) → ℂ) s := by
      rw [complexPoissonIntegral_eq_integral_unitCircleMeasure hφ_int hz,
        integral_unitCircleMeasure_eq_unitAddCircle]
      refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
      dsimp only [φ]
      rw [unitPoissonKernel_mul_conj (toUnitCircle_mem_sphere s), invToUnitCircle_toUnitCircle]
    rw [hEq_lim]
    refine tendsto_nhds_unique hL (hR.congr' ?_)
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
    symm
    dsimp only [uFn]
    simp only [hr0.le, hr1, mem_Ico, and_self, ↓reduceDIte]
    have hslice_ae : (Complex.DiskHardySpace.radialSliceLp q r hr0.le hr1 G :
        AddCircle (1 : ℝ) → ℂ) =ᵐ[volume]
        fun s : UnitAddCircle ↦ G ((r : ℂ) * toUnitCircle s) := by
      let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
      rw [← hvol]
      refine (Complex.DiskHardySpace.radialSliceLp_ae_eq r hr0.le hr1 G).mono fun s hs ↦ ?_
      rw [hs]
      dsimp only
      rw [PolydiscHardyCore.circleChar_def, fourier_apply, one_zsmul, ← toUnitCircle_def]
    have hcongr_r : ∫ s : UnitAddCircle,
        (poissonKernel 0 z (toUnitCircle s) : ℂ) *
          (Complex.DiskHardySpace.radialSliceLp q r hr0.le hr1 G : AddCircle (1 : ℝ) → ℂ) s =
        ∫ s : UnitAddCircle,
          (poissonKernel 0 z (toUnitCircle s) : ℂ) * G ((r : ℂ) * toUnitCircle s) :=
      integral_congr_ae (hslice_ae.mono fun s hs ↦ by dsimp only; rw [hs])
    rw [hcongr_r]
    have hdil_an : AnalyticOnNhd ℂ (fun ζ ↦ G ((r : ℂ) * ζ)) (ball (0 : ℂ) 1) :=
      (G.differentiableOn.analyticOnNhd isOpen_ball).comp
        (analyticOnNhd_const.mul analyticOnNhd_id) fun ζ hζ ↦ by
          rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr0.le]
          exact (mul_le_of_le_one_right hr0.le (mem_ball_zero_iff.mp hζ).le).trans_lt hr1
    have hdil_harm : InnerProductSpace.HarmonicOnNhd
        (fun ζ ↦ G ((r : ℂ) * ζ)) (ball (0 : ℂ) 1) := by
      simpa using Complex.harmonicOnNhd_add_conj_of_analyticOnNhd hdil_an
        (analyticOnNhd_const (v := (0 : ℂ)))
    have hdil_cont : ContinuousOn (fun ζ ↦ G ((r : ℂ) * ζ)) (closedBall (0 : ℂ) 1) :=
      G.continuousOn.comp (continuous_const.mul continuous_id).continuousOn fun ζ hζ ↦ by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr0.le]
        exact (mul_le_of_le_one_right hr0.le (mem_closedBall_zero_iff.mp hζ)).trans_lt hr1
    have heq_P := eq_complexPoissonIntegral_of_harmonicOnNhd_of_continuousOn
      hdil_harm hdil_cont (ball_subset_closedBall hz)
    have hint_dil : Integrable (fun w ↦ G ((r : ℂ) * w)) Complex.unitCircleMeasure :=
      (memLp_radial_slice_of_continuousOn (p := 1) G.continuousOn hr0.le hr1).integrable le_rfl
    rw [heq_P, complexPoissonIntegral_eq_integral_unitCircleMeasure hint_dil hz,
      integral_unitCircleMeasure_eq_unitAddCircle]
    refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
    dsimp only
    rw [unitPoissonKernel_mul_conj (toUnitCircle_mem_sphere s)]

/-- Characterization $h^p(\mathbb{D}) \leftrightarrow P[L^p(\mathbb{T})]$ for $1 < p \le \infty$
(`main.tex:379-381`): a function $f$ on $\mathbb{D}$ belongs to $h^p(\mathbb{D})$ if and only if
$f = P[\phi]$ on $\mathbb{D}$ for some $\phi \in L^p(\mathbb{T})$. -/
theorem memHarmonicHardy_iff_exists_complexPoissonIntegral {p : ℝ≥0∞} (hp : 1 < p) {f : ℂ → ℂ} :
    MemHarmonicHardy p f ↔
      ∃ φ : ℂ → ℂ, MemLp φ p Complex.unitCircleMeasure ∧
        ∀ z ∈ ball (0 : ℂ) 1, f z = Complex.complexPoissonIntegral φ z := by
  refine ⟨fun hf ↦ ?_, fun ⟨φ, hφ, heq⟩ ↦
    (memHarmonicHardy_congr_ball heq).mpr (memHarmonicHardy_complexPoissonIntegral hp.le hφ)⟩
  have hconj_cont : Continuous (conj : ℂ → ℂ) := (Complex.conjCLE : ℂ →L[ℝ] ℂ).continuous
  have hf_iff := memHarmonicHardy_iff.mp hf
  rcases hf_iff with ⟨hp1, hharm, hfin⟩
  by_cases htop : p = ⊤
  · subst htop
    have hf2 : MemHarmonicHardy 2 f := by
      rw [memHarmonicHardy_iff]
      refine ⟨one_le_two, hharm, ?_⟩
      rw [hardyENorm_of_ne_top (by norm_num)]
      refine lt_of_le_of_lt (b := ENNReal.ofReal (hardyNorm ⊤ f)) (iSup_le fun r ↦ ?_)
        ENNReal.ofReal_lt_top
      refine (eLpNorm_le_of_ae_bound
        (memLp_radial_slice_of_continuousOn (p := 2) hharm.continuousOn
          r.2.1.le r.2.2).aestronglyMeasurable (C := hardyNorm ⊤ f) ?_).trans_eq (by simp)
      filter_upwards [Complex.ae_mem_unitCircleSet] with w hw
      rw [Complex.unitCircleSet_def] at hw
      have hz : (r.1 : ℂ) * w ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_mul, mem_sphere_zero_iff_norm.mp hw, mul_one,
          Complex.norm_of_nonneg r.2.1.le]
        exact r.2.2
      rw [hardyNorm_def, ← ENNReal.ofReal_le_iff_le_toReal hfin.ne,
        ofReal_norm, eNorm_eq_nnNorm, hardyENorm_top]
      exact le_iSup (fun ζ : ball (0 : ℂ) 1 ↦ (‖f ζ.1‖₊ : ℝ≥0∞)) ⟨(r.1 : ℂ) * w, hz⟩
    obtain ⟨B2, _, hB2⟩ := riesz_harmonicConjugate_bound (p := 2) (by norm_num) (by norm_num)
    have hf_bar2 : MemHarmonicHardy 2 (fun z ↦ conj (f z)) := by
      rw [memHarmonicHardy_iff]
      have hbar_harm : InnerProductSpace.HarmonicOnNhd (fun z ↦ conj (f z)) (ball (0 : ℂ) 1) := by
        have hsum := Complex.harmonicOnNhd_add_conj_of_analyticOnNhd
          (Complex.analyticOnNhd_harmonicCoanalyticPart hharm)
          (Complex.analyticOnNhd_harmonicAnalyticPart hharm)
        intro z hz
        refine (InnerProductSpace.harmonicAt_congr_nhds ?_).mp (hsum z hz)
        filter_upwards [isOpen_ball.mem_nhds hz] with w hw
        have hd := Complex.harmonicAnalyticPart_add_conj_harmonicCoanalyticPart hharm hw
        calc
          Complex.harmonicCoanalyticPart f w + conj (Complex.harmonicAnalyticPart f w)
              = conj (Complex.harmonicAnalyticPart f w +
                  conj (Complex.harmonicCoanalyticPart f w)) := by
            simp [add_comm]
          _ = conj (f w) := by rw [hd]
      have heq_norm : hardyENorm 2 (fun z ↦ conj (f z)) = hardyENorm 2 f := by
        rw [hardyENorm_of_ne_top (by norm_num), hardyENorm_of_ne_top (by norm_num)]
        refine iSup_congr fun r ↦ ?_
        have hm := (memLp_radial_slice_of_continuousOn (p := 2) hharm.continuousOn
          r.2.1.le r.2.2).aestronglyMeasurable
        have hmc := (memLp_radial_slice_of_continuousOn (p := 2) hbar_harm.continuousOn
          r.2.1.le r.2.2).aestronglyMeasurable
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero (by norm_num) hmc,
          eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero (by norm_num) hm]
        congr 1
        exact lintegral_congr fun w ↦ by simp [eNorm_eq_nnNorm]
      exact ⟨one_le_two, hbar_harm, heq_norm ▸ (memHarmonicHardy_iff.mp hf2).2.2⟩
    have hg1 := (hB2 f hf2).1
    have hbar_proj := (hB2 (fun z ↦ conj (f z)) hf_bar2).1
    have hco_eq : EqOn (Complex.harmonicCoanalyticPart f)
        (fun z ↦ rieszProjection (fun w ↦ conj (f w)) z - conj (f 0)) (ball (0 : ℂ) 1) := by
      have hbar_d : ∀ ζ ∈ ball (0 : ℂ) 1, conj (f ζ) =
          (Complex.harmonicCoanalyticPart f ζ + conj (f 0)) +
            conj (rieszProjection f ζ - f 0) := fun ζ hζ ↦ by
        have hd := Complex.harmonicAnalyticPart_add_conj_harmonicCoanalyticPart hharm hζ
        calc
          conj (f ζ) = conj (Complex.harmonicAnalyticPart f ζ +
              conj (Complex.harmonicCoanalyticPart f ζ)) := by rw [← hd]
          _ = (Complex.harmonicCoanalyticPart f ζ + conj (f 0)) +
                conj (rieszProjection f ζ - f 0) := by
              simp [rieszProjection_def]; ring
      intro z hz
      have hp_eq_bar : rieszProjection (fun w ↦ conj (f w)) z =
          Complex.harmonicCoanalyticPart f z + conj (f 0) := by
        rw [rieszProjection_def]
        exact Complex.harmonicAnalyticPart_eq_of_add_conj
          ((Complex.differentiableOn_harmonicCoanalyticPart hharm).add
            (differentiableOn_const (conj (f 0))))
          ((differentiableOn_rieszProjection hharm).sub (differentiableOn_const (f 0)))
          (by dsimp only [Pi.sub_apply]; rw [rieszProjection_zero_pt, sub_self]) hbar_d hz
      dsimp only
      rw [hp_eq_bar, add_sub_cancel_right]
    have hg2 : MemAnalyticHardy 2 (Complex.harmonicCoanalyticPart f) := by
      rw [memAnalyticHardy_congr_ball hco_eq, memAnalyticHardy_iff]
      have hb_iff := memAnalyticHardy_iff.mp hbar_proj
      refine ⟨one_le_two, hb_iff.2.1.sub (differentiableOn_const _), ?_⟩
      rw [hardyENorm_of_ne_top (by norm_num)]
      refine lt_of_le_of_lt
        (b := hardyENorm 2 (rieszProjection (fun w ↦ conj (f w))) +
          ENNReal.ofReal ‖conj (f 0)‖) (iSup_le fun r ↦ ?_)
        (ENNReal.add_lt_top.mpr ⟨hb_iff.2.2, ENNReal.ofReal_lt_top⟩)
      refine (eLpNorm_sub_le one_le_two).trans (add_le_add ?_ ?_)
      · rw [hardyENorm_of_ne_top (by norm_num)]
        exact le_iSup (fun s : Ioo (0 : ℝ) 1 ↦
          eLpNorm (fun w ↦ rieszProjection (fun ζ ↦ conj (f ζ)) ((s.1 : ℂ) * w)) 2
            Complex.unitCircleMeasure) r
      · rw [eLpNorm_const _ two_ne_zero (IsProbabilityMeasure.ne_zero _)]
        simp [ofReal_norm]
    obtain ⟨φ₁, hφ₁, hEq₁⟩ := exists_complexPoissonIntegral_of_memAnalyticHardy hg1
    obtain ⟨φ₂, hφ₂, hEq₂⟩ := exists_complexPoissonIntegral_of_memAnalyticHardy hg2
    let φ : ℂ → ℂ := fun w ↦ φ₁ w + conj (φ₂ w)
    have hφ₁_int := hφ₁.integrable one_le_two
    have hφ₂_int := hφ₂.integrable one_le_two
    have hφ₂c_int : Integrable (fun w ↦ conj (φ₂ w)) Complex.unitCircleMeasure :=
      (Complex.conjCLE : ℂ →L[ℝ] ℂ).integrable_comp hφ₂_int
    have hφ_int : Integrable φ Complex.unitCircleMeasure := hφ₁_int.fun_add hφ₂c_int
    have hf_eq_P : ∀ z ∈ ball (0 : ℂ) 1, f z = Complex.complexPoissonIntegral φ z := by
      intro z hz
      have hd := (Complex.harmonicAnalyticPart_add_conj_harmonicCoanalyticPart hharm hz).symm
      rw [hd, ← rieszProjection_def, hEq₁ z hz, hEq₂ z hz,
        complexPoissonIntegral_add hφ₁_int hφ₂c_int hz]
      congr 1
      rw [complexPoissonIntegral_eq_integral_unitCircleMeasure hφ₂_int hz,
        complexPoissonIntegral_eq_integral_unitCircleMeasure hφ₂c_int hz]
      have hint_P : Integrable (fun w ↦ (unitPoissonKernel (z * conj w) : ℂ) * φ₂ w)
          Complex.unitCircleMeasure := by
        rw [integrable_unitCircleMeasure_iff_unitAddCircle]
        have hc := continuous_poissonKernel_toUnitCircle hz
        obtain ⟨MK, hMK⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
        have hg := integrable_unitCircleMeasure_iff_unitAddCircle.mp hφ₂_int
        refine (hg.norm.const_mul MK).mono'
          (((Complex.continuous_ofReal.comp hc).congr fun s ↦ by
              simp only [Function.comp_apply,
                unitPoissonKernel_mul_conj (toUnitCircle_mem_sphere s)])
                |>.aestronglyMeasurable.mul hg.aestronglyMeasurable)
          (Eventually.of_forall fun s ↦ ?_)
        rw [unitPoissonKernel_mul_conj (toUnitCircle_mem_sphere s), norm_mul, Complex.norm_real]
        exact mul_le_mul_of_nonneg_right (hMK s (mem_univ s)) (norm_nonneg _)
      have hcomm := ((Complex.conjCLE : ℂ →L[ℝ] ℂ).integral_comp_comm hint_P).symm
      dsimp only [Function.comp_def, ContinuousLinearEquiv.coe_coe,
        Complex.conjCLE_apply] at hcomm
      rw [hcomm]
      exact integral_congr_ae (Eventually.of_forall fun w ↦ by simp)
    have hφ_top : MemLp φ ⊤ Complex.unitCircleMeasure := by
      refine MemLp.of_bound hφ_int.aestronglyMeasurable (hardyNorm ⊤ f) ?_
      filter_upwards [ae_tendsto_complexPoissonIntegral_radial hφ_int,
        Complex.ae_mem_unitCircleSet] with w hlim hw
      rw [Complex.unitCircleSet_def] at hw
      refine le_of_tendsto (continuous_norm.continuousAt.tendsto.comp hlim) ?_
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
      have hz : (r : ℂ) * w ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_mul, mem_sphere_zero_iff_norm.mp hw, mul_one,
          Complex.norm_of_nonneg hr0.le]
        exact hr1
      dsimp only [Function.comp_apply]
      rw [← hf_eq_P _ hz, hardyNorm_def, ← ENNReal.ofReal_le_iff_le_toReal hfin.ne,
        ofReal_norm, eNorm_eq_nnNorm, hardyENorm_top]
      exact le_iSup (fun ζ : ball (0 : ℂ) 1 ↦ (‖f ζ.1‖₊ : ℝ≥0∞)) ⟨(r : ℂ) * w, hz⟩
    exact ⟨φ, hφ_top, hf_eq_P⟩
  · have hptop : p < ⊤ := lt_top_iff_ne_top.mpr htop
    obtain ⟨B, _, hB⟩ := riesz_harmonicConjugate_bound hp hptop
    have hbar_harm : InnerProductSpace.HarmonicOnNhd (fun z ↦ conj (f z)) (ball (0 : ℂ) 1) := by
      have hsum := Complex.harmonicOnNhd_add_conj_of_analyticOnNhd
        (Complex.analyticOnNhd_harmonicCoanalyticPart hharm)
        (Complex.analyticOnNhd_harmonicAnalyticPart hharm)
      intro z hz
      refine (InnerProductSpace.harmonicAt_congr_nhds ?_).mp (hsum z hz)
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw
      have hd := Complex.harmonicAnalyticPart_add_conj_harmonicCoanalyticPart hharm hw
      calc
        Complex.harmonicCoanalyticPart f w + conj (Complex.harmonicAnalyticPart f w)
            = conj (Complex.harmonicAnalyticPart f w + conj (Complex.harmonicCoanalyticPart f w)) :=
          by simp [add_comm]
        _ = conj (f w) := by rw [hd]
    have hf_bar : MemHarmonicHardy p (fun z ↦ conj (f z)) := by
      rw [memHarmonicHardy_iff]
      have heq_norm : hardyENorm p (fun z ↦ conj (f z)) = hardyENorm p f := by
        rw [hardyENorm_of_ne_top htop, hardyENorm_of_ne_top htop]
        refine iSup_congr fun r ↦ ?_
        have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
        have hm := (memLp_radial_slice_of_continuousOn (p := p) hharm.continuousOn
          r.2.1.le r.2.2).aestronglyMeasurable
        have hmc := (memLp_radial_slice_of_continuousOn (p := p) hbar_harm.continuousOn
          r.2.1.le r.2.2).aestronglyMeasurable
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 htop hmc,
          eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 htop hm]
        congr 1
        exact lintegral_congr fun w ↦ by simp [eNorm_eq_nnNorm]
      exact ⟨hp1, hbar_harm, heq_norm ▸ hfin⟩
    have hg1 := (hB f hf).1
    have hbar_proj := (hB (fun z ↦ conj (f z)) hf_bar).1
    have hco_eq : EqOn (Complex.harmonicCoanalyticPart f)
        (fun z ↦ rieszProjection (fun w ↦ conj (f w)) z - conj (f 0)) (ball (0 : ℂ) 1) := by
      have hbar_d : ∀ ζ ∈ ball (0 : ℂ) 1, conj (f ζ) =
          (Complex.harmonicCoanalyticPart f ζ + conj (f 0)) +
            conj (rieszProjection f ζ - f 0) := fun ζ hζ ↦ by
        have hd := Complex.harmonicAnalyticPart_add_conj_harmonicCoanalyticPart hharm hζ
        calc
          conj (f ζ) = conj (Complex.harmonicAnalyticPart f ζ +
              conj (Complex.harmonicCoanalyticPart f ζ)) := by rw [← hd]
          _ = (Complex.harmonicCoanalyticPart f ζ + conj (f 0)) +
                conj (rieszProjection f ζ - f 0) := by
              simp [rieszProjection_def]; ring
      intro z hz
      have hp_eq_bar : rieszProjection (fun w ↦ conj (f w)) z =
          Complex.harmonicCoanalyticPart f z + conj (f 0) := by
        rw [rieszProjection_def]
        exact Complex.harmonicAnalyticPart_eq_of_add_conj
          ((Complex.differentiableOn_harmonicCoanalyticPart hharm).add
            (differentiableOn_const (conj (f 0))))
          ((differentiableOn_rieszProjection hharm).sub (differentiableOn_const (f 0)))
          (by dsimp only [Pi.sub_apply]; rw [rieszProjection_zero_pt, sub_self]) hbar_d hz
      dsimp only
      rw [hp_eq_bar, add_sub_cancel_right]
    have hg2 : MemAnalyticHardy p (Complex.harmonicCoanalyticPart f) := by
      rw [memAnalyticHardy_congr_ball hco_eq, memAnalyticHardy_iff]
      have hb_iff := memAnalyticHardy_iff.mp hbar_proj
      refine ⟨hp1, hb_iff.2.1.sub (differentiableOn_const _), ?_⟩
      rw [hardyENorm_of_ne_top htop]
      refine lt_of_le_of_lt
        (b := hardyENorm p (rieszProjection (fun w ↦ conj (f w))) +
          ENNReal.ofReal ‖conj (f 0)‖) (iSup_le fun r ↦ ?_)
        (ENNReal.add_lt_top.mpr ⟨hb_iff.2.2, ENNReal.ofReal_lt_top⟩)
      refine (eLpNorm_sub_le hp1).trans (add_le_add ?_ ?_)
      · rw [hardyENorm_of_ne_top htop]
        exact le_iSup (fun s : Ioo (0 : ℝ) 1 ↦
          eLpNorm (fun w ↦ rieszProjection (fun ζ ↦ conj (f ζ)) ((s.1 : ℂ) * w)) p
            Complex.unitCircleMeasure) r
      · rw [eLpNorm_const _ (zero_lt_one.trans hp).ne' (IsProbabilityMeasure.ne_zero _)]
        simp [ofReal_norm]
    obtain ⟨φ₁, hφ₁, hEq₁⟩ := exists_complexPoissonIntegral_of_memAnalyticHardy hg1
    obtain ⟨φ₂, hφ₂, hEq₂⟩ := exists_complexPoissonIntegral_of_memAnalyticHardy hg2
    let φ : ℂ → ℂ := fun w ↦ φ₁ w + conj (φ₂ w)
    have hφ₂c_mem : MemLp (fun w ↦ conj (φ₂ w)) p Complex.unitCircleMeasure := by
      refine MemLp.mono' hφ₂.norm (hconj_cont.comp_aestronglyMeasurable hφ₂.aestronglyMeasurable)
        (Eventually.of_forall fun w ↦ by rw [RCLike.norm_conj])
    have hφ_mem : MemLp φ p Complex.unitCircleMeasure := by
      change MemLp (φ₁ + fun w ↦ conj (φ₂ w)) p Complex.unitCircleMeasure
      exact hφ₁.add hφ₂c_mem
    have hφ₁_int := hφ₁.integrable hp1
    have hφ₂_int := hφ₂.integrable hp1
    have hφ₂c_int := hφ₂c_mem.integrable hp1
    refine ⟨φ, hφ_mem, fun z hz ↦ ?_⟩
    have hd := (Complex.harmonicAnalyticPart_add_conj_harmonicCoanalyticPart hharm hz).symm
    rw [hd, ← rieszProjection_def, hEq₁ z hz, hEq₂ z hz,
      complexPoissonIntegral_add hφ₁_int hφ₂c_int hz]
    congr 1
    rw [complexPoissonIntegral_eq_integral_unitCircleMeasure hφ₂_int hz,
      complexPoissonIntegral_eq_integral_unitCircleMeasure hφ₂c_int hz]
    have hint_P : Integrable (fun w ↦ (unitPoissonKernel (z * conj w) : ℂ) * φ₂ w)
        Complex.unitCircleMeasure := by
      rw [integrable_unitCircleMeasure_iff_unitAddCircle]
      have hc := continuous_poissonKernel_toUnitCircle hz
      obtain ⟨MK, hMK⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
      have hg := integrable_unitCircleMeasure_iff_unitAddCircle.mp hφ₂_int
      refine (hg.norm.const_mul MK).mono'
        (((Complex.continuous_ofReal.comp hc).congr fun s ↦ by
            simp only [Function.comp_apply,
              unitPoissonKernel_mul_conj (toUnitCircle_mem_sphere s)])
              |>.aestronglyMeasurable.mul hg.aestronglyMeasurable)
        (Eventually.of_forall fun s ↦ ?_)
      rw [unitPoissonKernel_mul_conj (toUnitCircle_mem_sphere s), norm_mul, Complex.norm_real]
      exact mul_le_mul_of_nonneg_right (hMK s (mem_univ s)) (norm_nonneg _)
    have hcomm := ((Complex.conjCLE : ℂ →L[ℝ] ℂ).integral_comp_comm hint_P).symm
    dsimp only [Function.comp_def, ContinuousLinearEquiv.coe_coe,
      Complex.conjCLE_apply] at hcomm
    rw [hcomm]
    exact integral_congr_ae (Eventually.of_forall fun w ↦ by simp)

/-- Boundedness of the circular Hilbert transform $H : L^p(\mathbb{T}) \to L^p(\mathbb{T})$ for
$1 < p < \infty$ (`main.tex:471`). -/
theorem circleHilbertTransform_lp_bounded {p : ℝ≥0∞} (hp1 : 1 < p) (hptop : p < ⊤) :
    ∃ C : ℝ, 0 < C ∧ ∀ φ : ℂ → ℂ, MemLp φ p Complex.unitCircleMeasure →
      MemLp (circleHilbertTransform φ) p Complex.unitCircleMeasure ∧
        circleLpNorm p (circleHilbertTransform φ) ≤ C * circleLpNorm p φ := by
  obtain ⟨B, hB_pos, hB⟩ := riesz_harmonicConjugate_bound hp1 hptop
  set C : ℝ := B + 1
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun φ hφ ↦ ?_⟩
  have hφ_int : Integrable φ Complex.unitCircleMeasure := hφ.integrable hp1.le
  have hP_mem := memHarmonicHardy_complexPoissonIntegral hp1.le hφ
  obtain ⟨_, _, _, hsum_norm⟩ := hB (Complex.complexPoissonIntegral φ) hP_mem
  rw [hardyNorm_complexPoissonIntegral hp1.le hφ] at hsum_norm
  set q : ℝ := p.toReal
  have hq1 : 1 < q := by
    rw [← ENNReal.ofReal_lt_ofReal_iff_of_nonneg zero_le_one, ENNReal.ofReal_toReal hptop.ne,
      ENNReal.ofReal_one]
    exact hp1
  have hq0 : 0 < q := zero_lt_one.trans hq1
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hQ_enorm : hardyENorm p (conjPoissonIntegral φ) ≤
      ENNReal.ofReal C * eLpNorm φ p Complex.unitCircleMeasure := by
    have heq_Q : EqOn (conjPoissonIntegral φ)
        (harmonicConjugate (Complex.complexPoissonIntegral φ)) (ball (0 : ℂ) 1) :=
      fun z hz ↦ (harmonicConjugate_complexPoissonIntegral hφ_int hz).symm
    rw [hardyENorm_congr_ball heq_Q, hardyENorm_of_ne_top hptop.ne]
    refine iSup_le fun r ↦ ?_
    have hae_c : (fun w ↦ harmonicConjugate (Complex.complexPoissonIntegral φ) ((r.1 : ℂ) * w)) =ᵐ[
        Complex.unitCircleMeasure]
        (-Complex.I) • ((fun w ↦ Complex.complexPoissonIntegral φ ((r.1 : ℂ) * w) +
          Complex.I * harmonicConjugate (Complex.complexPoissonIntegral φ) ((r.1 : ℂ) * w)) -
          fun w ↦ Complex.complexPoissonIntegral φ ((r.1 : ℂ) * w)) := by
      filter_upwards with w
      dsimp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      calc
        harmonicConjugate (Complex.complexPoissonIntegral φ) ((r.1 : ℂ) * w)
            = (-Complex.I * Complex.I) *
                harmonicConjugate (Complex.complexPoissonIntegral φ) ((r.1 : ℂ) * w) := by
              rw [neg_mul, Complex.I_mul_I, neg_neg, one_mul]
        _ = -Complex.I * (Complex.complexPoissonIntegral φ ((r.1 : ℂ) * w) +
              Complex.I * harmonicConjugate (Complex.complexPoissonIntegral φ) ((r.1 : ℂ) * w) -
              Complex.complexPoissonIntegral φ ((r.1 : ℂ) * w)) := by ring
    rw [eLpNorm_congr_ae hae_c, eLpNorm_const_smul, ← ofReal_norm, norm_neg, Complex.norm_I,
      ENNReal.ofReal_one, one_mul]
    have hsum_an := (hB (Complex.complexPoissonIntegral φ) hP_mem).2.2.1
    have h1 : eLpNorm (fun w ↦ Complex.complexPoissonIntegral φ ((r.1 : ℂ) * w) +
          Complex.I * harmonicConjugate (Complex.complexPoissonIntegral φ) ((r.1 : ℂ) * w))
        p Complex.unitCircleMeasure ≤ ENNReal.ofReal B * eLpNorm φ p Complex.unitCircleMeasure := by
      refine (le_iSup (fun s : Ioo (0 : ℝ) 1 ↦ eLpNorm (fun w ↦
        Complex.complexPoissonIntegral φ ((s.1 : ℂ) * w) +
          Complex.I * harmonicConjugate (Complex.complexPoissonIntegral φ) ((s.1 : ℂ) * w))
        p Complex.unitCircleMeasure) r).trans ?_
      rw [← hardyENorm_of_ne_top (f := fun z ↦ Complex.complexPoissonIntegral φ z +
          Complex.I * harmonicConjugate (Complex.complexPoissonIntegral φ) z) hptop.ne,
        ← ENNReal.ofReal_toReal (memAnalyticHardy_iff.mp hsum_an).2.2.ne, ← hardyNorm_def]
      exact (ENNReal.ofReal_le_ofReal hsum_norm).trans_eq (by
        rw [ENNReal.ofReal_mul hB_pos.le, circleLpNorm_def,
          ENNReal.ofReal_toReal hφ.eLpNorm_ne_top])
    have h2 := eLpNorm_radial_complexPoissonIntegral_le hp1.le hφ r.2.1.le r.2.2
    calc
      eLpNorm ((fun w ↦ Complex.complexPoissonIntegral φ ((r.1 : ℂ) * w) +
            Complex.I * harmonicConjugate (Complex.complexPoissonIntegral φ) ((r.1 : ℂ) * w)) -
          fun w ↦ Complex.complexPoissonIntegral φ ((r.1 : ℂ) * w))
          p Complex.unitCircleMeasure
          ≤ ENNReal.ofReal B * eLpNorm φ p Complex.unitCircleMeasure +
              eLpNorm φ p Complex.unitCircleMeasure :=
            (eLpNorm_sub_le hp1.le).trans (add_le_add h1 h2)
      _ = ENNReal.ofReal C * eLpNorm φ p Complex.unitCircleMeasure := by
            dsimp [C]
            rw [ENNReal.ofReal_add hB_pos.le zero_le_one, ENNReal.ofReal_one]
            ring
  have hH_meas := aestronglyMeasurable_circleHilbertTransform hφ_int
  have hH_enorm : eLpNorm (circleHilbertTransform φ) p Complex.unitCircleMeasure ≤
      hardyENorm p (conjPoissonIntegral φ) := by
    let rad : ℕ → ℝ := fun n ↦ 1 - (1 : ℝ) / ((n : ℝ) + 2)
    have hrad_mem : ∀ n : ℕ, rad n ∈ Ioo (0 : ℝ) 1 := fun n ↦ by
      dsimp [rad]
      have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hgt : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      exact ⟨sub_pos.mpr ((div_lt_one hpos).mpr hgt), sub_lt_self 1 (by positivity)⟩
    have hrad_lim : Tendsto rad atTop (𝓝[<] (1 : ℝ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n ↦ (hrad_mem n).2⟩
      have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [rad] using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
    have hQ_cont : ContinuousOn (conjPoissonIntegral φ) (ball (0 : ℂ) 1) :=
      (harmonicOnNhd_harmonicConjugate
        (harmonicOnNhd_complexPoissonIntegral_of_integrable hφ_int)).continuousOn.congr
        fun z hz ↦ (harmonicConjugate_complexPoissonIntegral hφ_int hz).symm
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop.ne hH_meas,
      hardyENorm_of_ne_top hptop.ne]
    set S := ⨆ r : Ioo (0 : ℝ) 1,
      eLpNorm (fun w ↦ conjPoissonIntegral φ ((r.1 : ℂ) * w)) p Complex.unitCircleMeasure
    have hfn_meas : ∀ n : ℕ, AEMeasurable
        (fun w : ℂ ↦ ‖conjPoissonIntegral φ ((rad n : ℂ) * w)‖ₑ ^ q)
        Complex.unitCircleMeasure := fun n ↦
      (memLp_radial_slice_of_continuousOn (p := p) hQ_cont
        (hrad_mem n).1.le (hrad_mem n).2).aestronglyMeasurable.eNorm.pow_const q
    have hfatou := lintegral_liminf_le' (u := atTop) hfn_meas
    have hae_eq : ∀ᵐ w ∂Complex.unitCircleMeasure,
        ‖circleHilbertTransform φ w‖ₑ ^ q = liminf
          (fun n : ℕ ↦ ‖conjPoissonIntegral φ ((rad n : ℂ) * w)‖ₑ ^ q) atTop := by
      filter_upwards [ae_tendsto_conjPoissonIntegral_radial hφ_int] with w hlim
      have htend : Tendsto
          (fun n : ℕ ↦ ‖conjPoissonIntegral φ ((rad n : ℂ) * w)‖ₑ ^ q)
          atTop (𝓝 (‖circleHilbertTransform φ w‖ₑ ^ q)) := by
        have h1 : Tendsto
            (fun n : ℕ ↦ ENNReal.ofReal (‖conjPoissonIntegral φ ((rad n : ℂ) * w)‖ ^ q))
            atTop (𝓝 (ENNReal.ofReal (‖circleHilbertTransform φ w‖ ^ q))) :=
          (ENNReal.continuous_ofReal.tendsto _).comp
            (((Real.continuous_rpow_const hq0.le).tendsto _).comp
              (continuous_norm.continuousAt.tendsto.comp (hlim.comp hrad_lim)))
        simp_rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq0.le, ofReal_norm] at h1
        exact h1
      exact htend.liminf_eq.symm
    have hbound : ∀ n : ℕ,
        ∫⁻ w, ‖conjPoissonIntegral φ ((rad n : ℂ) * w)‖ₑ ^ q ∂Complex.unitCircleMeasure ≤ S ^ q :=
      fun n ↦ by
        have hslice : eLpNorm (fun w ↦ conjPoissonIntegral φ ((rad n : ℂ) * w))
            p Complex.unitCircleMeasure ≤ S :=
          le_iSup (fun r : Ioo (0 : ℝ) 1 ↦
            eLpNorm (fun w ↦ conjPoissonIntegral φ ((r.1 : ℂ) * w)) p Complex.unitCircleMeasure)
            ⟨rad n, hrad_mem n⟩
        have hmem_n := memLp_radial_slice_of_continuousOn (p := p) hQ_cont
          (hrad_mem n).1.le (hrad_mem n).2
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop.ne hmem_n.aestronglyMeasurable]
          at hslice
        have hpow := ENNReal.rpow_le_rpow hslice hq0.le
        rwa [← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one] at hpow
    have hlin_le : ∫⁻ w, ‖circleHilbertTransform φ w‖ₑ ^ q ∂Complex.unitCircleMeasure ≤ S ^ q :=
      (lintegral_congr_ae hae_eq).trans_le
        (hfatou.trans (liminf_le_of_frequently_le'
          (Eventually.frequently (Eventually.of_forall hbound))))
    calc
      (∫⁻ w, ‖circleHilbertTransform φ w‖ₑ ^ q ∂Complex.unitCircleMeasure) ^ (1 / q)
          ≤ (S ^ q) ^ (1 / q) := ENNReal.rpow_le_rpow hlin_le (by positivity)
      _ = S := by rw [← ENNReal.rpow_mul, mul_one_div_cancel hq0.ne', ENNReal.rpow_one]
  have htot := hH_enorm.trans hQ_enorm
  have hH_mem : MemLp (circleHilbertTransform φ) p Complex.unitCircleMeasure :=
    htot.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hφ.eLpNorm_lt_top)
  refine ⟨hH_mem, ?_⟩
  rw [circleLpNorm_def, circleLpNorm_def, ← ENNReal.toReal_ofReal hC_pos.le, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hφ.eLpNorm_ne_top) htot

end Papers.arxiv_2302_09623
