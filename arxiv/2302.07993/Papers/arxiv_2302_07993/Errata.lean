module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christoph Börgers, Bruce Boghosian, Natasa
   Dragovic, Anna Haensch, "A blue sky bifurcation in the dynamics of political candidates",
   arXiv:2302.07993 (v2), https://arxiv.org/abs/2302.07993. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_07993.Densities
public import Papers.arxiv_2302_07993.MedianAndHotelling
public import Papers.arxiv_2302_07993.LowLoyaltyAsymptotics

import Papers.arxiv_2302_07993.AbstentionCalculus
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Formalization Notes: Compiling Counterexamples and Sharp Repairs

This module records and verifies compiling counterexamples (on genuine `VoterDensity` and
`LoyaltyKernel` carriers satisfying all standing assumptions of Section 2.1 and Section 4.2 of
`arXiv:2302.07993v2`, `BBDH.tex`) together with sharp repaired
statements for two over-broad claims in `BBDH.tex`:

1. **Section 3.2 (lines 201–203, Hotelling linearity vs. constant midpoint)**:
   `BBDH.tex` asserts that under equations `(\ref{dell})` and `(\ref{dr})`, *"$\ell$ and $r$
   are linear functions of $t$ if and only if $(\ell+r)/2$ is constant, and this in turn is the
   case if and only if $\alpha=\beta$"*. While $(\ell+r)/2$ is constant iff $\alpha = \beta$ for
   every strictly positive $C^1$ density, linearity (affineness) of $\ell(t)$ and $r(t)$ does
   **not** imply $(\ell+r)/2$ is constant or $\alpha = \beta$ when $f$ has a flat plateau.
   `erratum_hotelling_linear_midpoint_const_counterexample` constructs a smooth, strictly
   positive, even `VoterDensity` constant on $[-1, 1]$ with $\alpha = 2 \ne 1 = \beta$ that
   produces exact affine trajectories $\ell(t), r(t)$ on $[0, T]$ with strictly increasing
   midpoint $(\ell(t)+r(t))/2$. `erratum_hotelling_linear_iff_repair` states the sharp equivalence
   under the missing non-constancy hypothesis (`hotelling_affine_iff_of_not_locally_const`).
2. **Section 4.4 (Proposition `\ref{prop:SL_shadows_f}`,
   equation `(\ref{eq:S_L_prime_asymptotics})`, lines 443–454, derivative asymptotic equivalence
   at critical points)**:
   `BBDH.tex` states for all fixed $\ell < r$ that $\frac{\partial S_L}{\partial \ell}(\ell, r)
   \sim 2\gamma f'(\ell)$ as $\gamma \to 0^+$. When $f'(\ell) = 0$, the right-hand side is
   identically $0$, whereas `erratum_lowLoyalty_deriv_critical_point_counterexample` and
   `erratum_lowLoyalty_deriv_not_isEquivalent` prove that for `unimodalVoterDensity`,
   `expLoyaltyKernel`, and $(\ell, r) = (0, 1)$, we have $2\gamma f'(0) = 0$ while
   $\partial S_L / \partial \ell (0, 1) < 0$ for every $\gamma \in (0, 1/4]$, refuting `~[𝓝[>] 0]`.
   `erratum_lowLoyalty_deriv_repair` states the sharp dichotomy: `~[𝓝[>] 0]` holds when
   $f'(\ell) \ne 0$, while `=o[𝓝[>] 0] (fun γ ↦ γ)` holds when $f'(\ell) = 0$.

## Main declarations

- `Papers.«arxiv-2302.07993».plateauVoterDensity`
- `Papers.«arxiv-2302.07993».erratum_hotelling_linear_midpoint_const_counterexample`
- `Papers.«arxiv-2302.07993».erratum_hotelling_linear_iff_repair`
- `Papers.«arxiv-2302.07993».erratum_lowLoyalty_deriv_critical_point_counterexample`
- `Papers.«arxiv-2302.07993».erratum_lowLoyalty_deriv_not_isEquivalent`
- `Papers.«arxiv-2302.07993».erratum_lowLoyalty_deriv_repair`

## Source correspondence

- `BBDH.tex` (`arXiv:2302.07993v2`, submitted 2023-02-15,
  updated 2023-10-23):
  - Section 3.2 (lines 201–203): `plateauVoterDensity`,
    `erratum_hotelling_linear_midpoint_const_counterexample`, `erratum_hotelling_linear_iff_repair`
  - Section 4.4 (`\label{prop:SL_shadows_f}`, `\label{eq:S_L_prime_asymptotics}`, lines 443–454):
    `erratum_lowLoyalty_deriv_critical_point_counterexample`,
    `erratum_lowLoyalty_deriv_not_isEquivalent`, `erratum_lowLoyalty_deriv_repair`

## Formalization notes

- Two over-broad claims in `arXiv:2302.07993v2` (`BBDH.tex` Section 3.2 and Section 4.4),
  documented with compiling counterexamples and sharp repairs in this module and in
  `Papers/arxiv-2302.07993/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2302_07993

open Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped Asymptotics ContDiff NNReal Topology

/-! ### 1. Formalization Note 1: Smooth Plateau Voter Density and Hotelling Linearity -/

private noncomputable def plateauBump : ContDiffBump (0 : ℝ) where
  rIn := 1
  rOut := 2
  rIn_pos := zero_lt_one
  rIn_lt_rOut := one_lt_two

private noncomputable def unnormPlateauPDF (x : ℝ) : ℝ :=
  plateauBump x + (1 - plateauBump x) * Real.exp (-x ^ 2)

private lemma unnormPlateauPDF_eq_one {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    unnormPlateauPDF x = 1 := by
  have hmem : x ∈ Metric.closedBall (0 : ℝ) plateauBump.rIn := by
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le]
    exact hx
  have hb : plateauBump x = 1 := plateauBump.one_of_mem_closedBall hmem
  simp [unnormPlateauPDF, hb]

private lemma unnormPlateauPDF_pos (x : ℝ) : 0 < unnormPlateauPDF x := by
  have h0 : 0 ≤ plateauBump x := plateauBump.nonneg
  have h1 : plateauBump x ≤ 1 := plateauBump.le_one
  have he : 0 < Real.exp (-x ^ 2) := Real.exp_pos _
  rcases eq_or_lt_of_le h1 with heq | hlt
  · simp [unnormPlateauPDF, heq]
  · dsimp only [unnormPlateauPDF]
    have hpos2 : 0 < (1 - plateauBump x) * Real.exp (-x ^ 2) := mul_pos (by linarith) he
    linarith

private lemma unnormPlateauPDF_neg (x : ℝ) : unnormPlateauPDF (-x) = unnormPlateauPDF x := by
  simp only [unnormPlateauPDF, plateauBump.neg, neg_sq]

private lemma contDiff_unnormPlateauPDF : ContDiff ℝ 1 unnormPlateauPDF := by
  have hb0 : ContDiff ℝ (1 : ℕ∞) (⇑plateauBump) := plateauBump.contDiff
  have hb : ContDiff ℝ 1 (⇑plateauBump) := hb0
  have hexp : ContDiff ℝ 1 (fun x : ℝ ↦ Real.exp (-x ^ 2)) :=
    Real.contDiff_exp.comp (contDiff_id.pow 2).neg
  exact hb.add ((contDiff_const.sub hb).mul hexp)

private lemma unnormPlateauPDF_eq_exp_of_two_le {x : ℝ} (hx : 2 ≤ |x|) :
    unnormPlateauPDF x = Real.exp (-x ^ 2) := by
  have hd : plateauBump.rOut ≤ dist x (0 : ℝ) := by
    rw [Real.dist_eq, sub_zero]
    exact hx
  have hb : plateauBump x = 0 := plateauBump.zero_of_le_dist hd
  simp [unnormPlateauPDF, hb]

private lemma exp_neg_sq_eq_gaussian (x : ℝ) :
    Real.exp (-x ^ 2) = Real.sqrt Real.pi * ProbabilityTheory.gaussianPDFReal 0 (1 / 2) x := by
  rw [ProbabilityTheory.gaussianPDFReal_def]
  have hv : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
  have hsqrt : Real.sqrt (2 * Real.pi * ((1 / 2 : ℝ≥0) : ℝ)) = Real.sqrt Real.pi := by
    rw [hv, show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring]
  have hsqrt_ne : Real.sqrt Real.pi ≠ 0 := by positivity
  rw [hsqrt, hv]
  dsimp only
  have hexp : -(x - 0) ^ 2 / (2 * (1 / 2 : ℝ)) = -x ^ 2 := by ring
  rw [hexp]
  field_simp [hsqrt_ne]

private lemma integrable_exp_neg_sq : Integrable (fun x : ℝ ↦ Real.exp (-x ^ 2)) volume := by
  have hfun : (fun x : ℝ ↦ Real.exp (-x ^ 2)) =
      fun x : ℝ ↦ Real.sqrt Real.pi * ProbabilityTheory.gaussianPDFReal 0 (1 / 2) x :=
    funext exp_neg_sq_eq_gaussian
  rw [hfun]
  exact (ProbabilityTheory.integrable_gaussianPDFReal 0 (1 / 2)).const_mul _

private lemma integrable_unnormPlateauPDF : Integrable unnormPlateauPDF volume := by
  refine (integrable_exp_neg_sq.const_mul (Real.exp 5)).mono'
    contDiff_unnormPlateauPDF.continuous.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (unnormPlateauPDF_pos x).le]
  by_cases hx : 2 ≤ |x|
  · rw [unnormPlateauPDF_eq_exp_of_two_le hx]
    have he5 : 1 ≤ Real.exp 5 := Real.one_le_exp (by norm_num)
    nlinarith [Real.exp_pos (-x ^ 2)]
  · push Not at hx
    have hsq : x ^ 2 ≤ 4 := by
      have habs : |x| ^ 2 ≤ 2 ^ 2 := sq_le_sq' (by linarith [abs_nonneg x]) hx.le
      rw [sq_abs] at habs
      linarith
    have hle2 : unnormPlateauPDF x ≤ 2 := by
      have h0 : 0 ≤ plateauBump x := plateauBump.nonneg
      have h1 : plateauBump x ≤ 1 := plateauBump.le_one
      have he : Real.exp (-x ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])
      dsimp only [unnormPlateauPDF]
      nlinarith
    have he5_pos : (2 : ℝ) ≤ Real.exp 5 * Real.exp (-x ^ 2) := by
      have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have harg : (1 : ℝ) ≤ 5 - x ^ 2 := by linarith
      have h5 : (2 : ℝ) ≤ Real.exp (5 - x ^ 2) := he1.trans (Real.exp_le_exp.mpr harg)
      rw [show (5 : ℝ) - x ^ 2 = 5 + -x ^ 2 by ring, Real.exp_add] at h5
      exact h5
    exact hle2.trans he5_pos

private lemma unnormPlateauPDF_bounded : ∃ M : ℝ, ∀ x : ℝ, |unnormPlateauPDF x| ≤ M := by
  refine ⟨2, fun x ↦ ?_⟩
  rw [abs_of_pos (unnormPlateauPDF_pos x)]
  have h0 : 0 ≤ plateauBump x := plateauBump.nonneg
  have h1 : plateauBump x ≤ 1 := plateauBump.le_one
  have he : Real.exp (-x ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])
  dsimp only [unnormPlateauPDF]
  nlinarith

private lemma deriv_unnormPlateauPDF_bounded :
    ∃ M' : ℝ, ∀ x : ℝ, |deriv unnormPlateauPDF x| ≤ M' := by
  have hcont_d : Continuous (deriv unnormPlateauPDF) :=
    contDiff_unnormPlateauPDF.continuous_deriv le_rfl
  have hcomp : IsCompact (Icc (-2 : ℝ) 2) := isCompact_Icc
  obtain ⟨M₀, hM₀⟩ := hcomp.exists_bound_of_continuousOn hcont_d.continuousOn
  refine ⟨max M₀ 2, fun x ↦ ?_⟩
  by_cases hx : x ∈ Icc (-2 : ℝ) 2
  · have hle : |deriv unnormPlateauPDF x| ≤ M₀ := by
      simpa [Real.norm_eq_abs] using hM₀ x hx
    exact hle.trans (le_max_left _ _)
  · rw [mem_Icc, not_and_or, not_le, not_le] at hx
    have hgt2 : 2 < |x| := by
      rcases hx with hlt | hgt
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; exact hgt
    have hev : unnormPlateauPDF =ᶠ[𝓝 x] fun y ↦ Real.exp (-y ^ 2) := by
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hgt2] with y hy
      exact unnormPlateauPDF_eq_exp_of_two_le hy.le
    have hd_eq : deriv unnormPlateauPDF x = -2 * x * Real.exp (-x ^ 2) := by
      rw [hev.deriv_eq]
      have hq : HasDerivAt (fun y : ℝ ↦ -y ^ 2) (-2 * x) x := by
        convert ((hasDerivAt_id' x).pow 2).neg using 1
        ring
      rw [(hq.exp).deriv]
      ring
    rw [hd_eq, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num),
      abs_of_pos (Real.exp_pos _)]
    have h1 : |x| ≤ x ^ 2 + 1 := by nlinarith [sq_nonneg (|x| - 1), sq_abs x]
    have h2 : x ^ 2 + 1 ≤ Real.exp (x ^ 2) := Real.add_one_le_exp _
    have hprod : |x| * Real.exp (-x ^ 2) ≤ 1 := by
      calc |x| * Real.exp (-x ^ 2)
          ≤ Real.exp (x ^ 2) * Real.exp (-x ^ 2) :=
            mul_le_mul_of_nonneg_right (h1.trans h2) (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add, show x ^ 2 + -x ^ 2 = 0 by ring, Real.exp_zero]
    exact (by linarith : 2 * |x| * Real.exp (-x ^ 2) ≤ 2).trans (le_max_right _ _)

private noncomputable def plateauNorm : ℝ := ∫ x, unnormPlateauPDF x

private lemma plateauNorm_pos : 0 < plateauNorm := by
  have hseg : ∫ x in Ioo (-1 : ℝ) 1, unnormPlateauPDF x = 2 := by
    rw [setIntegral_congr_fun measurableSet_Ioo
      (fun _ hx ↦ unnormPlateauPDF_eq_one (Ioo_subset_Icc_self hx))]
    rw [integral_const]
    simp
    norm_num
  have hle := setIntegral_le_integral (s := Ioo (-1 : ℝ) 1) integrable_unnormPlateauPDF
    (Eventually.of_forall fun x ↦ (unnormPlateauPDF_pos x).le)
  dsimp only [plateauNorm]
  linarith

/-- Normalized smooth positive even probability density with median $0$ that is identically
constant (`= plateauPDF 0`) on $[-1, 1]$. -/
noncomputable def plateauPDF (x : ℝ) : ℝ := unnormPlateauPDF x / plateauNorm

/-- `plateauPDF` packaged as a genuine `VoterDensity` satisfying all standing assumptions of
Section 2.1 of `arXiv:2302.07993v2`. -/
noncomputable def plateauVoterDensity : VoterDensity where
  pdf := plateauPDF
  contDiff := contDiff_unnormPlateauPDF.div_const plateauNorm
  pos x := div_pos (unnormPlateauPDF_pos x) plateauNorm_pos
  bounded := by
    obtain ⟨M, hM⟩ := unnormPlateauPDF_bounded
    refine ⟨M / plateauNorm, fun x ↦ ?_⟩
    rw [plateauPDF, abs_div, abs_of_pos plateauNorm_pos]
    exact div_le_div_of_nonneg_right (hM x) plateauNorm_pos.le
  deriv_bounded := by
    obtain ⟨M', hM'⟩ := deriv_unnormPlateauPDF_bounded
    refine ⟨M' / plateauNorm, fun x ↦ ?_⟩
    have hfun : plateauPDF = fun y ↦ unnormPlateauPDF y / plateauNorm := rfl
    rw [hfun, deriv_div_const, abs_div, abs_of_pos plateauNorm_pos]
    exact div_le_div_of_nonneg_right (hM' x) plateauNorm_pos.le
  isProbabilityDensity := by
    refine ⟨fun x ↦ div_nonneg (unnormPlateauPDF_pos x).le plateauNorm_pos.le,
      integrable_unnormPlateauPDF.div_const plateauNorm, ?_⟩
    have hfun : plateauPDF = fun y ↦ unnormPlateauPDF y / plateauNorm := rfl
    rw [hfun, integral_div]
    exact div_self plateauNorm_pos.ne'
  median_zero := by
    have hint : Integrable plateauPDF volume :=
      integrable_unnormPlateauPDF.div_const plateauNorm
    have h1 : ∫ x, plateauPDF x = 1 := by
      have hfun : plateauPDF = fun y ↦ unnormPlateauPDF y / plateauNorm := rfl
      rw [hfun, integral_div]
      exact div_self plateauNorm_pos.ne'
    have heven : ∀ x, plateauPDF (-x) = plateauPDF x := fun x ↦ by
      simp [plateauPDF, unnormPlateauPDF_neg]
    have hcomp : ∫ x in Ioi (0 : ℝ), plateauPDF x = ∫ x in Iic (0 : ℝ), plateauPDF x := by
      calc ∫ x in Ioi (0 : ℝ), plateauPDF x
          = ∫ x in Ioi (0 : ℝ), plateauPDF (-x) := by simp_rw [heven]
        _ = ∫ x in Iic (0 : ℝ), plateauPDF x := by
            simpa only [neg_zero] using integral_comp_neg_Ioi (0 : ℝ) plateauPDF
    have hsum := intervalIntegral.integral_Iic_add_Ioi hint.integrableOn hint.integrableOn
      (b := (0 : ℝ))
    linarith

/-- The underlying density function of `plateauVoterDensity` is `plateauPDF`. -/
@[simp] lemma plateauVoterDensity_pdf : plateauVoterDensity.pdf = plateauPDF := by rfl

/-- `plateauPDF` is identically constant on `[-1, 1]`. -/
lemma plateauPDF_eq_on_Icc {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    plateauPDF x = plateauPDF 0 := by
  simp only [plateauPDF, unnormPlateauPDF_eq_one hx,
    unnormPlateauPDF_eq_one (by constructor <;> norm_num : (0 : ℝ) ∈ Icc (-1 : ℝ) 1)]

private lemma hasDerivAt_prodMk {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun t ↦ (f t, g t)) (f', g') x :=
  hf.prodMk hg

/-- **Counterexample to `BBDH.tex` Section 3.2 (lines 201–203)**:
Under all standing assumptions of Section 2.1 (`f : VoterDensity`), with $\alpha = 2 > 0$,
$\beta = 1 > 0$ ($\alpha \ne \beta$), and initial positions $\ell(0) = -1/2 < 1/2 = r(0)$, the
unique global Hotelling solution `(ℓ, r)` on `[0, ∞)` satisfies `ℓ t < r t` on `[0, Z/2]` and is
**exact affine (linear)** on `[0, Z/2]`, yet the midpoint `(ℓ(t) + r(t))/2` is **not** constant on
`[0, Z/2]` and $\alpha \ne \beta$. -/
theorem erratum_hotelling_linear_midpoint_const_counterexample :
    ∃ (f : VoterDensity) (α β T : ℝ) (ℓ r : ℝ → ℝ),
      0 < α ∧ 0 < β ∧ 0 < T ∧
      ℓ 0 < r 0 ∧
      IsHotellingSolution f.toPositiveC1Density α β ℓ r ∧
      (∀ t ∈ Icc 0 T, ℓ t < r t) ∧
      (∃ c₁ d₁ c₂ d₂ : ℝ, ∀ t ∈ Icc 0 T, ℓ t = c₁ * t + d₁ ∧ r t = c₂ * t + d₂) ∧
      ¬ (∀ t ∈ Icc 0 T, (ℓ t + r t) / 2 = (ℓ 0 + r 0) / 2) ∧
      α ≠ β := by
  obtain ⟨ℓ, r, hℓ0, hr0, hsol, huniq⟩ := existsUnique_hotelling_trajectory
    plateauVoterDensity.toPositiveC1Density 2 1 (-(1 / 2 : ℝ)) (1 / 2 : ℝ)
  let c : ℝ := plateauNorm⁻¹
  have hc : 0 < c := inv_pos.mpr plateauNorm_pos
  let T : ℝ := plateauNorm / 2
  have hT : 0 < T := half_pos plateauNorm_pos
  let ℓ_aff : ℝ → ℝ := fun t ↦ -(1 / 2 : ℝ) + c * t
  let r_aff : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) - (c / 2) * t
  have hagree : ∀ t ∈ Icc 0 T, ℓ t = ℓ_aff t ∧ r t = r_aff t := by
    have hmid_in : ∀ t ∈ Icc 0 T, (ℓ_aff t + r_aff t) / 2 ∈ Icc (-1 : ℝ) 1 := by
      intro t ht
      have hct : c * t ≤ 1 / 2 := by
        have ht2 : t ≤ plateauNorm / 2 := ht.2
        dsimp only [c]
        rw [inv_mul_le_iff₀ plateauNorm_pos]
        linarith
      dsimp only [ℓ_aff, r_aff]
      constructor <;> nlinarith [ht.1]
    have hf_const : ∀ t ∈ Icc 0 T,
        plateauVoterDensity.toPositiveC1Density.pdf ((ℓ_aff t + r_aff t) / 2) = c := by
      intro t ht
      change unnormPlateauPDF ((ℓ_aff t + r_aff t) / 2) / plateauNorm = plateauNorm⁻¹
      rw [unnormPlateauPDF_eq_one (hmid_in t ht), one_div]
    have hd_aff : ∀ t ∈ Icc 0 T,
        HasDerivAt ℓ_aff (2 / 2 *
          plateauVoterDensity.toPositiveC1Density.pdf ((ℓ_aff t + r_aff t) / 2)) t ∧
        HasDerivAt r_aff (-1 / 2 *
          plateauVoterDensity.toPositiveC1Density.pdf ((ℓ_aff t + r_aff t) / 2)) t := by
      intro t ht
      rw [hf_const t ht]
      refine ⟨?_, ?_⟩
      · have hd : HasDerivAt ℓ_aff (0 + c * 1) t :=
          (hasDerivAt_const t (-(1 / 2 : ℝ))).add ((hasDerivAt_id t).const_mul c)
        convert hd using 1
        ring
      · have hd : HasDerivAt r_aff (0 - (c / 2) * 1) t :=
          (hasDerivAt_const t (1 / 2 : ℝ)).sub ((hasDerivAt_id t).const_mul (c / 2))
        convert hd using 1
        ring
    let v := hotellingField plateauVoterDensity.toPositiveC1Density 2 1
    have hv : ContDiffOn ℝ 1 v univ :=
      (contDiff_hotellingField plateauVoterDensity.toPositiveC1Density 2 1).contDiffOn
    obtain ⟨_, _, -, -, -, -, -, -, huniq_Ico, -⟩ :=
      ODE.exists_maximalSolutionOn_open isOpen_univ hv
        (mem_univ (-(1 / 2 : ℝ), (1 / 2 : ℝ)))
    have h1 := (huniq_Ico T (fun s ↦ (ℓ_aff s, r_aff s)) hT
      (by simp [ℓ_aff, r_aff]) (fun s hs ↦ ⟨mem_univ _, by
        dsimp only [v]
        rw [hotellingField_apply]
        exact (hasDerivAt_prodMk (hd_aff s (Ico_subset_Icc_self hs)).1
          (hd_aff s (Ico_subset_Icc_self hs)).2).hasDerivWithinAt⟩)).2
    have h2 := (huniq_Ico T (fun s ↦ (ℓ s, r s)) hT
      (Prod.ext hℓ0 hr0) (fun s hs ↦ ⟨mem_univ _, by
        dsimp only [v]
        rw [hotellingField_apply]
        exact (hasDerivAt_prodMk (hsol.hasDerivAt_left hs.1)
          (hsol.hasDerivAt_right hs.1)).hasDerivWithinAt⟩)).2
    have heq_Ico : EqOn (fun s ↦ (ℓ_aff s, r_aff s)) (fun s ↦ (ℓ s, r s)) (Ico 0 T) :=
      h1.trans h2.symm
    intro t ht
    rcases eq_or_lt_of_le ht.2 with ht_eq | ht_lt
    · rw [ht_eq]
      have hcont1 : ContinuousAt (fun s ↦ (ℓ_aff s, r_aff s)) T :=
        (hasDerivAt_prodMk (hd_aff T ⟨hT.le, le_rfl⟩).1
          (hd_aff T ⟨hT.le, le_rfl⟩).2).continuousAt
      have hcont2 : ContinuousAt (fun s ↦ (ℓ s, r s)) T :=
        (hasDerivAt_prodMk (hsol.hasDerivAt_left hT.le)
          (hsol.hasDerivAt_right hT.le)).continuousAt
      have ht1 : Tendsto (fun s ↦ (ℓ_aff s, r_aff s)) (𝓝[<] T) (𝓝 (ℓ_aff T, r_aff T)) :=
        hcont1.continuousWithinAt.tendsto
      have ht2 : Tendsto (fun s ↦ (ℓ_aff s, r_aff s)) (𝓝[<] T) (𝓝 (ℓ T, r T)) :=
        hcont2.continuousWithinAt.tendsto.congr'
          (mem_of_superset (Ioo_mem_nhdsLT hT) fun s hs ↦ (heq_Ico ⟨hs.1.le, hs.2⟩).symm)
      have hp := tendsto_nhds_unique ht1 ht2
      exact ⟨(congrArg Prod.fst hp).symm, (congrArg Prod.snd hp).symm⟩
    · have hp := heq_Ico ⟨ht.1, ht_lt⟩
      exact ⟨(congrArg Prod.fst hp).symm, (congrArg Prod.snd hp).symm⟩
  refine ⟨plateauVoterDensity, 2, 1, T, ℓ, r, by norm_num, by norm_num, hT,
    by linarith, hsol, ?_, ?_, ?_, by norm_num⟩
  · intro t ht
    rw [(hagree t ht).1, (hagree t ht).2]
    have hct : c * t ≤ 1 / 2 := by
      have ht2 : t ≤ plateauNorm / 2 := ht.2
      dsimp only [c]
      rw [inv_mul_le_iff₀ plateauNorm_pos]
      linarith
    dsimp only [ℓ_aff, r_aff]
    nlinarith [ht.1]
  · refine ⟨c, -(1 / 2 : ℝ), -(c / 2), 1 / 2, fun t ht ↦ ?_⟩
    rw [(hagree t ht).1, (hagree t ht).2]
    exact ⟨by dsimp [ℓ_aff]; ring, by dsimp [r_aff]; ring⟩
  · intro hconst
    have hT_eq := hconst T ⟨hT.le, le_rfl⟩
    rw [(hagree T ⟨hT.le, le_rfl⟩).1, (hagree T ⟨hT.le, le_rfl⟩).2, hℓ0, hr0] at hT_eq
    dsimp only [ℓ_aff, r_aff] at hT_eq
    nlinarith

/-- **Sharp repair of `BBDH.tex` Section 3.2 (lines 201–203)**:
When $f$ is not constant on any nondegenerate open interval (in particular for
`unimodalVoterDensity`), affineness of $\ell$ and $r$ on $[0, T]$ holds if and only if
$(\ell + r)/2$ is constant on $[0, T]$, which in turn holds if and only if $\alpha = \beta$. -/
theorem erratum_hotelling_linear_iff_repair {f : PositiveC1Density}
    (hnlc : ∀ a b : ℝ, a < b → ¬ ∃ c : ℝ, ∀ x ∈ Ioo a b, f.pdf x = c)
    {α β T : ℝ} (hT : 0 < T) {ℓ r : ℝ → ℝ}
    (hsol : IsHotellingSolution f α β ℓ r) :
    ((∃ c₁ d₁ c₂ d₂ : ℝ, ∀ t ∈ Icc 0 T, ℓ t = c₁ * t + d₁ ∧ r t = c₂ * t + d₂) ↔
      (∀ t ∈ Icc 0 T, (ℓ t + r t) / 2 = (ℓ 0 + r 0) / 2)) ∧
    ((∀ t ∈ Icc 0 T, (ℓ t + r t) / 2 = (ℓ 0 + r 0) / 2) ↔ α = β) :=
  hotelling_affine_iff_of_not_locally_const hsol hT hnlc

/-! ### 2. Formalization Note 2: Low-Loyalty Derivative Asymptotics at Critical Points -/

private lemma integral_odd_symm_eq_zero {φ : ℝ → ℝ} (_hcont : Continuous φ)
    (hodd : ∀ x : ℝ, φ (-x) = -φ x) (a : ℝ) :
    ∫ x in (-a)..a, φ x = 0 := by
  have hcomp : ∫ x in (-a)..a, φ (-x) = ∫ x in (-a)..a, φ x := by
    simpa only [neg_neg] using intervalIntegral.integral_comp_neg (a := -a) (b := a) φ
  have hneg : ∫ x in (-a)..a, φ (-x) = -(∫ x in (-a)..a, φ x) := by
    simp_rw [hodd]
    exact intervalIntegral.integral_neg
  linarith

private lemma deriv_unimodalPDF_neg (x : ℝ) :
    deriv unimodalPDF (-x) = -deriv unimodalPDF x := by
  rw [deriv_unimodalPDF_eq, deriv_unimodalPDF_eq, unimodalPDF_neg]
  ring

private lemma integrableOn_Iic_neg_half_exp_div {γ : ℝ} (hγ : 0 < γ) :
    IntegrableOn (fun x : ℝ ↦ Real.exp (x / γ)) (Iic (-(1 / 2 : ℝ))) volume := by
  have hIci : IntegrableOn (fun z : ℝ ↦ Real.exp (-z / γ)) (Ici (0 : ℝ)) volume := by
    refine LoyaltyKernel.integrableOn_Ici_of_isBigO _
      (Real.continuous_exp.comp (continuous_id.neg.div_const γ)).continuousOn
      (Asymptotics.isBigO_iff.mpr ⟨2 * γ ^ 2, eventually_atTop.mpr ⟨γ, fun z hz ↦ ?_⟩⟩)
    have hz_pos : 0 < z := lt_of_lt_of_le hγ hz
    have hpow := Real.pow_div_factorial_le_exp (z / γ) (by positivity) 2
    have hsq : (z / γ) ^ 2 / 2 ≤ Real.exp (z / γ) := by
      simpa [Nat.factorial] using hpow
    rw [Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.norm_of_nonneg (Real.rpow_nonneg hz_pos.le _),
      neg_div, Real.exp_neg, Real.rpow_neg hz_pos.le,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hinv : (Real.exp (z / γ))⁻¹ ≤ ((z / γ) ^ 2 / 2)⁻¹ :=
      inv_anti₀ (by positivity) hsq
    calc (Real.exp (z / γ))⁻¹
        ≤ ((z / γ) ^ 2 / 2)⁻¹ := hinv
      _ = 2 * γ ^ 2 * (z ^ 2)⁻¹ := by
          field_simp [hγ.ne', hz_pos.ne']
  have hIic0 : IntegrableOn (fun x : ℝ ↦ Real.exp (x / γ)) (Iic (0 : ℝ)) volume := by
    have hneg := hIci.comp_neg
    rw [Set.neg_Ici, neg_zero] at hneg
    refine hneg.congr_fun (fun x _ ↦ ?_) measurableSet_Iic
    dsimp only [Function.comp_def]
    rw [neg_neg]
  exact hIic0.mono_set (Iic_subset_Iic.mpr (by norm_num))

private lemma integral_Iic_neg_half_exp_div {γ : ℝ} (hγ : 0 < γ) :
    ∫ x in Iic (-(1 / 2 : ℝ)), Real.exp (x / γ) = γ * Real.exp (-(1 / (2 * γ))) := by
  have hderiv : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ γ * Real.exp (t / γ)) (Real.exp (x / γ)) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ ↦ t / γ) (1 / γ) x := (hasDerivAt_id' x).div_const γ
    have h2 : HasDerivAt (fun t : ℝ ↦ γ * Real.exp (t / γ))
        (γ * (Real.exp (x / γ) * (1 / γ))) x := (h1.exp).const_mul γ
    convert h2 using 1
    field_simp [hγ.ne']
  have htend : Tendsto (fun t : ℝ ↦ γ * Real.exp (t / γ)) atBot (𝓝 0) := by
    have hdiv : Tendsto (fun t : ℝ ↦ t / γ) atBot atBot :=
      tendsto_id.atBot_div_const hγ
    have hexp : Tendsto (fun t : ℝ ↦ Real.exp (t / γ)) atBot (𝓝 0) :=
      Real.tendsto_exp_atBot.comp hdiv
    simpa only [mul_zero] using hexp.const_mul γ
  have hres := integral_Iic_of_hasDerivAt_of_tendsto'
    (fun x _ ↦ hderiv x) (integrableOn_Iic_neg_half_exp_div hγ) htend (a := -(1 / 2 : ℝ))
  rw [hres, sub_zero]
  congr 1
  field_simp [hγ.ne']

/-- **Counterexample to `BBDH.tex` Section 4.4 (`\label{eq:S_L_prime_asymptotics}`,
lines 443–454)**:
For `unimodalVoterDensity`, `expLoyaltyKernel`, and $(\ell, r) = (0, 1)$ ($\ell < r$), we have
$f'(0) = 0$ so $2\gamma f'(0) = 0$ for all $\gamma$, whereas
$\partial S_L / \partial \ell (0, 1) < 0$ for every $\gamma \in (0, 1/4]$. Thus
$\partial S_L / \partial \ell (0, 1) \sim 2\gamma f'(0)$ fails at the critical point $\ell = 0$. -/
theorem erratum_lowLoyalty_deriv_critical_point_counterexample :
    (∀ γ : ℝ, 2 * γ * deriv unimodalPDF 0 = 0) ∧
      ∀ γ ∈ Ioc (0 : ℝ) (1 / 4 : ℝ),
        partialVoteShareLeft unimodalPDF expKernel γ 0 1 < 0 := by
  refine ⟨fun γ ↦ by rw [deriv_unimodalPDF_eq]; simp, fun γ hγ ↦ ?_⟩
  have hγ_pos : 0 < γ := hγ.1
  have hγ_le : γ ≤ 1 / 4 := hγ.2
  rw [partialVoteShareLeft_apply]
  simp only [zero_add, sub_zero, abs_one]
  have hfull : Integrable (fun x ↦ deriv unimodalPDF x * expKernel (|0 - x| / γ)) volume := by
    have h1 := integrable_deriv_mul_scaled_abs_left
      unimodalVoterDensity.toPositiveC1Density expLoyaltyKernel hγ_pos 0
    simpa [expLoyaltyKernel_scaled] using h1
  have hsplit :
      ∫ x in Iic (1 / 2 : ℝ), deriv unimodalPDF x * expKernel (|0 - x| / γ) =
        (∫ x in Iic (-(1 / 2 : ℝ)), deriv unimodalPDF x * expKernel (|0 - x| / γ)) +
          ∫ x in (-(1 / 2 : ℝ))..(1 / 2 : ℝ),
            deriv unimodalPDF x * expKernel (|0 - x| / γ) := by
    have h := intervalIntegral.integral_Iic_sub_Iic hfull.integrableOn hfull.integrableOn
      (a := -(1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
    linarith
  have hodd_part :
      ∫ x in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), deriv unimodalPDF x * expKernel (|0 - x| / γ) = 0 := by
    refine integral_odd_symm_eq_zero ?_ ?_ (1 / 2 : ℝ)
    · exact continuous_deriv_unimodalPDF.mul
        (continuous_expKernel.comp ((continuous_const.sub continuous_id).abs.div_const γ))
    · intro x
      simp only [zero_sub, abs_neg, deriv_unimodalPDF_neg, neg_mul]
  have hleft_le :
      ∫ x in Iic (-(1 / 2 : ℝ)), deriv unimodalPDF x * expKernel (|0 - x| / γ) ≤
        (Real.sqrt (2 * Real.pi))⁻¹ * (γ * Real.exp (-(1 / (2 * γ)))) := by
    let c₀ : ℝ := (Real.sqrt (2 * Real.pi))⁻¹
    have hc₀_pos : 0 < c₀ := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
    have hpt : ∀ x ∈ Iic (-(1 / 2 : ℝ)),
        deriv unimodalPDF x * expKernel (|0 - x| / γ) ≤ c₀ * Real.exp (x / γ) := by
      intro x hx
      have hx_neg : x < 0 := lt_of_le_of_lt hx (by norm_num)
      have habs_x : |0 - x| / γ = -(x / γ) := by
        rw [zero_sub, abs_neg, abs_of_neg hx_neg]
        ring
      rw [habs_x, expKernel_apply, neg_neg]
      have hd_le : deriv unimodalPDF x ≤ c₀ := (abs_le.mp (abs_deriv_unimodalPDF_le x)).2
      exact mul_le_mul_of_nonneg_right hd_le (Real.exp_pos _).le
    have hint_rhs : IntegrableOn (fun x : ℝ ↦ c₀ * Real.exp (x / γ)) (Iic (-(1 / 2 : ℝ))) volume :=
      (integrableOn_Iic_neg_half_exp_div hγ_pos).const_mul c₀
    calc ∫ x in Iic (-(1 / 2 : ℝ)), deriv unimodalPDF x * expKernel (|0 - x| / γ)
        ≤ ∫ x in Iic (-(1 / 2 : ℝ)), c₀ * Real.exp (x / γ) :=
          setIntegral_mono_on hfull.integrableOn hint_rhs measurableSet_Iic hpt
      _ = c₀ * ∫ x in Iic (-(1 / 2 : ℝ)), Real.exp (x / γ) := integral_const_mul _ _
      _ = c₀ * (γ * Real.exp (-(1 / (2 * γ)))) := by rw [integral_Iic_neg_half_exp_div hγ_pos]
  have hbdry_ge :
      (7 / 16 : ℝ) * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / (2 * γ))) ≤
        (1 / 2 : ℝ) * unimodalPDF (1 / 2 : ℝ) * expKernel (1 / (2 * γ)) := by
    rw [unimodalPDF_eq, expKernel_apply]
    have hexp_half : (7 / 8 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ) ^ 2 / 2) := by
      have h1 : (7 / 8 : ℝ) ≤ Real.exp (-(1 / 8 : ℝ)) := by
        linarith [Real.add_one_le_exp (-(1 / 8 : ℝ))]
      convert h1 using 2
      ring
    have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
    have h1 : (7 / 16 : ℝ) * (Real.sqrt (2 * Real.pi))⁻¹ ≤
        (1 / 2 : ℝ) * (Real.exp (-(1 / 2 : ℝ) ^ 2 / 2) / Real.sqrt (2 * Real.pi)) := by
      rw [div_eq_mul_inv (Real.exp _), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr hsqrt_pos.le)
    exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
  have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hdiff_neg :
      (Real.sqrt (2 * Real.pi))⁻¹ * (γ * Real.exp (-(1 / (2 * γ)))) <
        (7 / 16 : ℝ) * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / (2 * γ))) := by
    have hfactor : 0 < (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / (2 * γ))) :=
      mul_pos (inv_pos.mpr hsqrt_pos) (Real.exp_pos _)
    have hrew1 :
        (Real.sqrt (2 * Real.pi))⁻¹ * (γ * Real.exp (-(1 / (2 * γ)))) =
          γ * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / (2 * γ)))) := by ring
    have hrew2 :
        (7 / 16 : ℝ) * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / (2 * γ))) =
          (7 / 16 : ℝ) * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / (2 * γ)))) := by ring
    rw [hrew1, hrew2]
    exact mul_lt_mul_of_pos_right (by linarith) hfactor
  linarith

/-- Explicit negation of `BBDH.tex` Section 4.4 (`\label{eq:S_L_prime_asymptotics}`,
lines 443–454): for `unimodalVoterDensity`, `expLoyaltyKernel`, and $(\ell, r) = (0, 1)$,
the asymptotic equivalence $\partial S_L / \partial \ell (0, 1) \sim 2\gamma f'(0)$ as
$\gamma \to 0^+$ fails. -/
theorem erratum_lowLoyalty_deriv_not_isEquivalent :
    ¬ ((fun γ : ℝ ↦ partialVoteShareLeft unimodalPDF expKernel γ 0 1) ~[𝓝[>] 0]
        (fun γ ↦ 2 * γ * deriv unimodalPDF 0)) := by
  intro heq
  have hbound := heq.isLittleO.bound zero_lt_one
  obtain ⟨γ, hγ_le, hγ_Ioc⟩ :=
    (hbound.and (Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4))).exists
  have hzero := erratum_lowLoyalty_deriv_critical_point_counterexample.1 γ
  have hneg := erratum_lowLoyalty_deriv_critical_point_counterexample.2 γ hγ_Ioc
  change |partialVoteShareLeft unimodalPDF expKernel γ 0 1 - 2 * γ * deriv unimodalPDF 0| ≤
    1 * |2 * γ * deriv unimodalPDF 0| at hγ_le
  rw [hzero, sub_zero, abs_zero, mul_zero] at hγ_le
  linarith [abs_nonneg (partialVoteShareLeft unimodalPDF expKernel γ 0 1), abs_of_neg hneg]

/-- **Sharp repair of `BBDH.tex` Section 4.4 (`\label{eq:S_L_prime_asymptotics}`,
lines 443–454)**:
For fixed $\ell < r$:
1. When $f'(\ell) \ne 0$, $\partial S_L / \partial \ell (\ell, r) \sim 2\gamma f'(\ell)$ as
   $\gamma \to 0^+$.
2. When $f'(\ell) = 0$, $\partial S_L / \partial \ell (\ell, r) = o(\gamma)$ as $\gamma \to 0^+$. -/
theorem erratum_lowLoyalty_deriv_repair (f : PositiveC1Density) (g : LoyaltyKernel)
    {ℓ r : ℝ} (hℓr : ℓ < r) :
    (deriv f.pdf ℓ ≠ 0 →
      (fun γ : ℝ ↦ partialVoteShareLeft f.pdf g.kernel γ ℓ r)
        ~[𝓝[>] 0] (fun γ ↦ 2 * γ * deriv f.pdf ℓ)) ∧
    (deriv f.pdf ℓ = 0 →
      (fun γ : ℝ ↦ partialVoteShareLeft f.pdf g.kernel γ ℓ r) =o[𝓝[>] 0] (fun γ ↦ γ)) :=
  ⟨fun hne ↦ isEquivalent_partialVoteShareLeft_of_deriv_ne_zero f g hℓr hne,
   fun heq ↦ partialVoteShareLeft_isLittleO_of_deriv_eq_zero f g hℓr heq⟩

end Papers.arxiv_2302_07993
