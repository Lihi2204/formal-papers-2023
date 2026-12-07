module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Chopin, Francesca R. Crucinio, Anna
   Korba, "A connection between Tempering and Entropic Mirror Descent", arXiv:2310.11914 (v3),
   https://arxiv.org/abs/2310.11914. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2310_11914.Defs
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.InformationTheory.KullbackLeibler.ChangeOfReference

/-!
# Mirror Descent on Measures and Convergence Rate Analysis

Formalization of Section 2, Appendix A, and Appendix C of *A connection between Tempering and
Entropic Mirror Descent* (`arXiv:2310.11914v3`) under standard Lean axioms: first-variation
uniqueness (`def:first_var`), negative-entropy Bregman divergence and `l = L = 1` relative
smoothness/strong convexity (`eq:entropy`), dual updates and Fisher-Rao discretization
(`eq:dual_iter`, `eq:md`, `eq:md_temp`, `sec:fisher_rao`), Lemma 1 (`lem:three-point`), one-step
descent inequalities (`eq:conv_smooth_new`–`eq:inequality_for_recursion`), Appendix A.1–A.3 rate
recursions, Proposition 1 (`prop:rate_md`), and counterexamples to the two compiled-source
discrepancies in `README.md#formalization-notes` (`exists_product_index_typo_violation`,
`not_antitone_stepWeight_unitInterval`).
-/

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2310_11914

public section

section FirstVariationUniqueness

variable {α : Type*} [MeasurableSpace α]

/-- Adding a constant `c` preserves the first variation on any family `C` of finite measures with
the same total mass as `ν` (in particular, probability measures). -/
theorem hasFirstVariationOn_add_const {F : Measure α → ℝ} {C : Set (Measure α)}
    {ν : Measure α} [IsFiniteMeasure ν] {g : α → ℝ}
    (hfin : ∀ μ ∈ C, IsFiniteMeasure μ) (hmass : ∀ μ ∈ C, μ.real Set.univ = ν.real Set.univ)
    (hgν : Integrable g ν) (hgC : ∀ μ ∈ C, Integrable g μ)
    (hF : HasFirstVariationOn F C ν g) (c : ℝ) :
    HasFirstVariationOn F C ν (fun x ↦ g x + c) := by
  rw [hasFirstVariationOn_iff] at hF ⊢; intro μ hμ
  have : IsFiniteMeasure μ := hfin μ hμ
  have hdiff : (∫ x, (g x + c) ∂μ) - (∫ x, (g x + c) ∂ν) = (∫ x, g x ∂μ) - ∫ x, g x ∂ν := by
    rw [integral_add (hgC μ hμ) (integrable_const c), integral_add hgν (integrable_const c),
      integral_const, integral_const, smul_eq_mul, smul_eq_mul, hmass μ hμ]; ring
  rw [hdiff]; exact hF μ hμ

/-- If `C` contains all Dirac measures, any two integrable first variations of `F` at `ν` on `C`
differ by the constant `∫ y, (g₁ y - g₂ y) ∂ν`. -/
theorem hasFirstVariationOn_sub_eq_integral [MeasurableSingletonClass α]
    {F : Measure α → ℝ} {C : Set (Measure α)} {ν : Measure α} {g₁ g₂ : α → ℝ}
    (hdirac : ∀ x : α, Measure.dirac x ∈ C)
    (h₁ : HasFirstVariationOn F C ν g₁) (h₂ : HasFirstVariationOn F C ν g₂)
    (hg₁ : Integrable g₁ ν) (hg₂ : Integrable g₂ ν) (x : α) :
    g₁ x - g₂ x = ∫ y, (g₁ y - g₂ y) ∂ν := by
  rw [hasFirstVariationOn_iff] at h₁ h₂
  have heq := (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _
    (h₁ (Measure.dirac x) (hdirac x)) (h₂ (Measure.dirac x) (hdirac x))
  rw [integral_dirac, integral_dirac] at heq; rw [integral_sub hg₁ hg₂]; linarith

end FirstVariationUniqueness

section NegativeEntropyAndKL

variable {α : Type*} [MeasurableSpace α]

/-- The Bregman divergence of negative entropy `negEntropy ref` equals the KL divergence. -/
theorem bregmanDivOn_negEntropy_eq_toReal_klDiv {ref ν μ : Measure α}
    [SigmaFinite ref] [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    (hνμ : ν ≪ μ) (hνref : ν ≪ ref)
    (h_int_ν : Integrable (llr ν ref) ν) (h_int_μ : Integrable (llr μ ref) ν) :
    bregmanDivOn (negEntropy ref) (fun x ↦ llr μ ref x) ν μ =
      (InformationTheory.klDiv ν μ).toReal := by
  rw [bregmanDivOn_apply, negEntropy_apply, negEntropy_apply]
  have hae : llr ν μ =ᵐ[ν] fun x ↦ llr ν ref x - llr μ ref x := by
    filter_upwards [TauCeti.llr_add_llr hνμ hνref] with x hx; exact eq_sub_of_add_eq hx
  rw [InformationTheory.toReal_klDiv_of_measure_eq hνμ (by simp),
    integral_congr_ae hae, integral_sub h_int_ν h_int_μ]; ring

/-- The Bregman divergence of `μ ↦ (klDiv μ π).toReal` with first variation `llr μ π` also equals
the KL divergence `(klDiv ν μ).toReal`. -/
theorem bregmanDivOn_klDiv_eq_toReal_klDiv {π ν μ : Measure α}
    [IsProbabilityMeasure π] [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    (hνμ : ν ≪ μ) (hνπ : ν ≪ π) (hμπ : μ ≪ π)
    (h_int_ν : Integrable (llr ν π) ν) (h_int_μ : Integrable (llr μ π) ν) :
    bregmanDivOn (fun m ↦ (InformationTheory.klDiv m π).toReal) (fun x ↦ llr μ π x) ν μ =
      (InformationTheory.klDiv ν μ).toReal := by
  rw [bregmanDivOn_apply, InformationTheory.toReal_klDiv_of_measure_eq hνπ (by simp),
    InformationTheory.toReal_klDiv_of_measure_eq hμπ (by simp),
    InformationTheory.toReal_klDiv_of_measure_eq hνμ (by simp)]
  have hae : llr ν μ =ᵐ[ν] fun x ↦ llr ν π x - llr μ π x := by
    filter_upwards [TauCeti.llr_add_llr hνμ hνπ] with x hx; exact eq_sub_of_add_eq hx
  rw [integral_congr_ae hae, integral_sub h_int_ν h_int_μ]; ring

/-- The reverse KL objective `μ ↦ (klDiv μ π).toReal` is `1`-smooth relative to negative entropy
on mutually absolutely continuous probability measures with integrable log-ratios (`L = 1`). -/
theorem isRelativelySmoothOn_klDiv_negEntropy {ref π : Measure α}
    [SigmaFinite ref] [IsProbabilityMeasure π] {C : Set (Measure α)}
    (hprob : ∀ μ ∈ C, IsProbabilityMeasure μ) (hac_ref : ∀ μ ∈ C, μ ≪ ref)
    (hac_π : ∀ μ ∈ C, μ ≪ π) (hac_mut : ∀ ν ∈ C, ∀ μ ∈ C, ν ≪ μ)
    (hint_ref : ∀ ν ∈ C, ∀ μ ∈ C, Integrable (llr μ ref) ν)
    (hint_π : ∀ ν ∈ C, ∀ μ ∈ C, Integrable (llr μ π) ν) :
    IsRelativelySmoothOn (fun μ ↦ (InformationTheory.klDiv μ π).toReal)
      (negEntropy ref) (fun μ x ↦ llr μ π x) (fun μ x ↦ llr μ ref x) C 1 := by
  rw [isRelativelySmoothOn_iff]; intro ν hν μ hμ
  have := hprob ν hν; have := hprob μ hμ
  rw [one_mul, bregmanDivOn_klDiv_eq_toReal_klDiv (hac_mut ν hν μ hμ) (hac_π ν hν) (hac_π μ hμ)
      (hint_π ν hν ν hν) (hint_π ν hν μ hμ),
    bregmanDivOn_negEntropy_eq_toReal_klDiv (hac_mut ν hν μ hμ) (hac_ref ν hν)
      (hint_ref ν hν ν hν) (hint_ref ν hν μ hμ)]

/-- The reverse KL objective `μ ↦ (klDiv μ π).toReal` is `1`-strongly convex relative to negative
entropy on mutually absolutely continuous probability measures with integrable log-ratios
(`l = 1`). -/
theorem isRelativelyStronglyConvexOn_klDiv_negEntropy {ref π : Measure α}
    [SigmaFinite ref] [IsProbabilityMeasure π] {C : Set (Measure α)}
    (hprob : ∀ μ ∈ C, IsProbabilityMeasure μ) (hac_ref : ∀ μ ∈ C, μ ≪ ref)
    (hac_π : ∀ μ ∈ C, μ ≪ π) (hac_mut : ∀ ν ∈ C, ∀ μ ∈ C, ν ≪ μ)
    (hint_ref : ∀ ν ∈ C, ∀ μ ∈ C, Integrable (llr μ ref) ν)
    (hint_π : ∀ ν ∈ C, ∀ μ ∈ C, Integrable (llr μ π) ν) :
    IsRelativelyStronglyConvexOn (fun μ ↦ (InformationTheory.klDiv μ π).toReal)
      (negEntropy ref) (fun μ x ↦ llr μ π x) (fun μ x ↦ llr μ ref x) C 1 := by
  rw [isRelativelyStronglyConvexOn_iff]; intro ν hν μ hμ
  have := hprob ν hν; have := hprob μ hμ
  rw [one_mul, bregmanDivOn_klDiv_eq_toReal_klDiv (hac_mut ν hν μ hμ) (hac_π ν hν) (hac_π μ hμ)
      (hint_π ν hν ν hν) (hint_π ν hν μ hμ),
    bregmanDivOn_negEntropy_eq_toReal_klDiv (hac_mut ν hν μ hμ) (hac_ref ν hν)
      (hint_ref ν hν ν hν) (hint_ref ν hν μ hμ)]

end NegativeEntropyAndKL

section DualIterAndFisherRao

variable {α : Type*}

private theorem ae_rnDeriv_toReal_pos [MeasurableSpace α] {μ ref : Measure α}
    [SigmaFinite μ] [SigmaFinite ref] (h : μ ≪ ref) :
    ∀ᵐ x ∂μ, 0 < (μ.rnDeriv ref x).toReal := by
  filter_upwards [Measure.rnDeriv_pos h, h (Measure.rnDeriv_lt_top μ ref)] with x hp ht
  exact ENNReal.toReal_pos hp.ne' ht.ne

/-- Exponentiating the dual mirror descent update `llr μNext ref - llr μCurr ref = -γ * g - c`
recovers the multiplicative entropic mirror descent update `μNext ∝ μCurr * exp(-γ * g)`. -/
theorem dual_iter_rnDeriv_toReal [MeasurableSpace α] {ref μCurr μNext : Measure α}
    {g : α → ℝ} {γ c : ℝ} {x : α}
    (hCurr : 0 < (μCurr.rnDeriv ref x).toReal) (hNext : 0 < (μNext.rnDeriv ref x).toReal)
    (hdual : llr μNext ref x - llr μCurr ref x = -γ * g x - c) :
    (μNext.rnDeriv ref x).toReal =
      Real.exp (-c) * ((μCurr.rnDeriv ref x).toReal * Real.exp (-γ * g x)) := by
  have hlog : Real.log (μNext.rnDeriv ref x).toReal =
      Real.log (μCurr.rnDeriv ref x).toReal + (-γ * g x) + (-c) := by
    simp only [llr_def] at hdual; linarith
  rw [← Real.exp_log hNext, hlog, Real.exp_add, Real.exp_add, Real.exp_log hCurr]; ring

/-- Pointwise KL specialization of the dual mirror descent update: when `gradF μCurr = llr μCurr π`
(as `llr μCurr ref - llr π ref`), the density updates via `μNext ∝ μCurr^(1 - γ) * π^γ`. -/
theorem dual_iter_kl_rnDeriv_toReal [MeasurableSpace α] {ref π μCurr μNext : Measure α}
    {γ c : ℝ} {x : α}
    (hCurr : 0 < (μCurr.rnDeriv ref x).toReal) (hNext : 0 < (μNext.rnDeriv ref x).toReal)
    (hπ : 0 < (π.rnDeriv ref x).toReal)
    (hdual : llr μNext ref x - llr μCurr ref x = -γ * (llr μCurr ref x - llr π ref x) - c) :
    (μNext.rnDeriv ref x).toReal =
      Real.exp (-c) * (μCurr.rnDeriv ref x).toReal ^ (1 - γ) * (π.rnDeriv ref x).toReal ^ γ := by
  have hlog : Real.log (μNext.rnDeriv ref x).toReal = -c +
      (Real.log (μCurr.rnDeriv ref x).toReal * (1 - γ) +
        Real.log (π.rnDeriv ref x).toReal * γ) := by
    simp only [llr_def] at hdual; linarith
  rw [← Real.exp_log hNext, hlog, Real.exp_add, Real.exp_add,
    ← Real.rpow_def_of_pos hCurr, ← Real.rpow_def_of_pos hπ]; ring

/-- Almost-everywhere KL specialization of the dual mirror descent update using `gradF μ = llr μ π`
directly via the log-likelihood ratio chain rule. -/
theorem dual_iter_kl_rnDeriv_toReal_ae [MeasurableSpace α] {ref π μCurr μNext : Measure α}
    [SigmaFinite ref] [SigmaFinite π] [SigmaFinite μCurr] [SigmaFinite μNext] {γ c : ℝ}
    (hCurr_π : μCurr ≪ π) (hCurr_ref : μCurr ≪ ref) (hπ_ref : π ≪ ref)
    (hCurr_Next : μCurr ≪ μNext) (hNext_ref : μNext ≪ ref)
    (hdual : ∀ᵐ x ∂μCurr, llr μNext ref x - llr μCurr ref x = -γ * llr μCurr π x - c) :
    ∀ᵐ x ∂μCurr, (μNext.rnDeriv ref x).toReal =
      Real.exp (-c) * (μCurr.rnDeriv ref x).toReal ^ (1 - γ) * (π.rnDeriv ref x).toReal ^ γ := by
  filter_upwards [ae_rnDeriv_toReal_pos hCurr_ref, hCurr_Next (ae_rnDeriv_toReal_pos hNext_ref),
    hCurr_π (ae_rnDeriv_toReal_pos hπ_ref), TauCeti.llr_add_llr hCurr_π hCurr_ref, hdual]
    with x hC hN hP hchain hd
  rw [eq_sub_of_add_eq hchain] at hd; exact dual_iter_kl_rnDeriv_toReal hC hN hP hd

/-- Converse: the multiplicative KL entropic mirror descent update `μNext ∝ μCurr^(1 - γ) * π^γ`
satisfies the dual log-ratio update with constant `c = -log Z` a.e. w.r.t. any dominated `ν`. -/
theorem dual_iter_of_kl_rnDeriv_toReal_ae [MeasurableSpace α] {ref π μCurr μNext ν : Measure α}
    [SigmaFinite ref] [SigmaFinite π] [SigmaFinite μCurr] {γ Z : ℝ}
    (hZ : 0 < Z) (hν_Curr : ν ≪ μCurr) (hν_π : ν ≪ π)
    (hCurr_π : μCurr ≪ π) (hCurr_ref : μCurr ≪ ref) (hπ_ref : π ≪ ref)
    (hstep : ∀ᵐ x ∂ref, (μNext.rnDeriv ref x).toReal =
      Z * (μCurr.rnDeriv ref x).toReal ^ (1 - γ) * (π.rnDeriv ref x).toReal ^ γ) :
    ∀ᵐ x ∂ν, llr μNext ref x - llr μCurr ref x = -γ * llr μCurr π x - (-Real.log Z) := by
  filter_upwards [(hν_π.trans hπ_ref) hstep, hν_Curr (ae_rnDeriv_toReal_pos hCurr_ref),
    hν_π (ae_rnDeriv_toReal_pos hπ_ref), hν_Curr (TauCeti.llr_add_llr hCurr_π hCurr_ref)]
    with x hs hC hP hc
  have hpowC : 0 < (μCurr.rnDeriv ref x).toReal ^ (1 - γ) := Real.rpow_pos_of_pos hC _
  have hpowP : 0 < (π.rnDeriv ref x).toReal ^ γ := Real.rpow_pos_of_pos hP _
  rw [eq_sub_of_add_eq hc]; simp only [llr_def]
  rw [hs, Real.log_mul (mul_pos hZ hpowC).ne' hpowP.ne', Real.log_mul hZ.ne' hpowC.ne',
    Real.log_rpow hC, Real.log_rpow hP]; ring

/-- Continuous-time Fisher-Rao logarithmic flow identity: `∂_t μ_t = -μ_t g` implies
`∂_t log(μ_t) = -g` wherever `μ_t > 0`. -/
theorem fisherRao_log_deriv {μ : ℝ → α → ℝ} {g : α → ℝ} {t₀ : ℝ} {x : α}
    (hpos : 0 < μ t₀ x) (hderiv : HasDerivAt (fun t ↦ μ t x) (-(μ t₀ x) * g x) t₀) :
    HasDerivAt (fun t ↦ Real.log (μ t x)) (-g x) t₀ := by
  have h := hderiv.log hpos.ne'
  rwa [show -(μ t₀ x) * g x / μ t₀ x = -g x by field_simp [hpos.ne']] at h

/-- Forward Euler discretization of the Fisher-Rao flow: for positive densities,
`log(μNext x) - log(μCurr x) = -γ * g x` iff `μNext x = μCurr x * exp(-γ * g x)`. -/
theorem fisherRao_euler_iff {μCurr μNext g : α → ℝ} {γ : ℝ} {x : α}
    (hCurr : 0 < μCurr x) (hNext : 0 < μNext x) :
    Real.log (μNext x) - Real.log (μCurr x) = -γ * g x ↔
      μNext x = μCurr x * Real.exp (-γ * g x) := by
  constructor
  · intro h
    rw [← Real.exp_log hNext, show Real.log (μNext x) = Real.log (μCurr x) + (-γ * g x) by
      linarith, Real.exp_add, Real.exp_log hCurr]
  · intro h; rw [h, Real.log_mul hCurr.ne' (Real.exp_pos _).ne', Real.log_exp]; ring

end DualIterAndFisherRao

section ThreePointInequality

variable {α : Type*} [MeasurableSpace α]

/-- Three-point Bregman identity for a functional `φ` and first-variation field `gradφ`. -/
theorem bregmanDivOn_three_point_eq (φ : Measure α → ℝ) {gradφ : Measure α → α → ℝ}
    {μ barν ν : Measure α} (h_bν : Integrable (gradφ barν) ν) (h_μν : Integrable (gradφ μ) ν)
    (h_bb : Integrable (gradφ barν) barν) (h_μb : Integrable (gradφ μ) barν) :
    bregmanDivOn φ (gradφ μ) ν μ =
      bregmanDivOn φ (gradφ barν) ν barν + bregmanDivOn φ (gradφ μ) barν μ +
      (∫ x, (gradφ barν x - gradφ μ x) ∂ν - ∫ x, (gradφ barν x - gradφ μ x) ∂barν) := by
  rw [bregmanDivOn_apply, bregmanDivOn_apply, bregmanDivOn_apply,
    integral_sub h_bν h_μν, integral_sub h_bb h_μb]; ring

private theorem integral_convex_comb {f : α → ℝ} {μ₁ μ₂ : Measure α} {ε : ℝ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (h₁ : Integrable f μ₁) (h₂ : Integrable f μ₂) :
    ∫ x, f x ∂(ENNReal.ofReal (1 - ε) • μ₁ + ENNReal.ofReal ε • μ₂) =
      (1 - ε) * ∫ x, f x ∂μ₁ + ε * ∫ x, f x ∂μ₂ := by
  rw [integral_add_measure (h₁.smul_measure ENNReal.ofReal_ne_top)
    (h₂.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
    smul_eq_mul, smul_eq_mul, ENNReal.toReal_ofReal (by linarith [hε.2]),
    ENNReal.toReal_ofReal hε.1.le]

/-- First-order variational optimality inequality for a minimizer `barν` of `G(·) + B_φ(· | μ)`
on a convex segment in `C`, assuming `G` is convex along the segment and `φ` admits first
variation `gradφ barν` at `barν`. -/
theorem variational_optimality_of_minimizer {φ G : Measure α → ℝ} {gradφ : Measure α → α → ℝ}
    {C : Set (Measure α)} {μ barν ν : Measure α} (hν : ν ∈ C)
    (hC : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (1 - ε) • barν + ENNReal.ofReal ε • ν ∈ C)
    (hG : ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      G (ENNReal.ofReal (1 - ε) • barν + ENNReal.ofReal ε • ν) ≤ (1 - ε) * G barν + ε * G ν)
    (hmin : ∀ m ∈ C,
      G barν + bregmanDivOn φ (gradφ μ) barν μ ≤ G m + bregmanDivOn φ (gradφ μ) m μ)
    (hφ : HasFirstVariationOn φ C barν (gradφ barν))
    (h_bν : Integrable (gradφ barν) ν) (h_μν : Integrable (gradφ μ) ν)
    (h_bb : Integrable (gradφ barν) barν) (h_μb : Integrable (gradφ μ) barν) :
    0 ≤ G ν - G barν +
      (∫ x, (gradφ barν x - gradφ μ x) ∂ν - ∫ x, (gradφ barν x - gradφ μ x) ∂barν) := by
  rw [hasFirstVariationOn_iff] at hφ
  set f : ℝ → ℝ := fun ε ↦ φ (ENNReal.ofReal (1 - ε) • barν + ENNReal.ofReal ε • ν)
  have hslope : Tendsto (fun ε : ℝ ↦ ε⁻¹ * (f ε - φ barν)) (𝓝[>] 0)
      (𝓝 (∫ x, gradφ barν x ∂ν - ∫ x, gradφ barν x ∂barν)) := by
    have hs := hasDerivWithinAt_iff_tendsto_slope.mp (hφ ν hν)
    rw [show Set.Ici (0 : ℝ) \ {0} = Set.Ioi 0 by ext x; simp] at hs
    simpa [f, funext (slope_def_field f 0), div_eq_inv_mul] using hs
  have hbound : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      -(G ν - G barν) + (∫ x, gradφ μ x ∂ν - ∫ x, gradφ μ x ∂barν) ≤ ε⁻¹ * (f ε - φ barν) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
    have hm := hmin _ (hC ε hε)
    rw [bregmanDivOn_apply, bregmanDivOn_apply, integral_convex_comb hε h_μb h_μν] at hm
    have hGm := hG ε hε
    have hinv := mul_le_mul_of_nonneg_left (show ε * (-(G ν - G barν) +
        (∫ x, gradφ μ x ∂ν - ∫ x, gradφ μ x ∂barν)) ≤ f ε - φ barν by linarith)
      (inv_nonneg.mpr hε.1.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hε.1.ne', one_mul] at hinv
  have hlim := ge_of_tendsto hslope hbound
  rw [integral_sub h_bν h_μν, integral_sub h_bb h_μb]; linarith

/-- Three-point inequality from the variational optimality condition. -/
theorem three_point_ineq_of_variational {φ G : Measure α → ℝ} {gradφ : Measure α → α → ℝ}
    {C : Set (Measure α)} {μ barν : Measure α}
    (h_b : ∀ ν ∈ C, Integrable (gradφ barν) ν) (h_μ : ∀ ν ∈ C, Integrable (gradφ μ) ν)
    (h_bb : Integrable (gradφ barν) barν) (h_μb : Integrable (gradφ μ) barν)
    (hvar : ∀ ν ∈ C, 0 ≤ G ν - G barν +
      (∫ x, (gradφ barν x - gradφ μ x) ∂ν - ∫ x, (gradφ barν x - gradφ μ x) ∂barν))
    {ν : Measure α} (hν : ν ∈ C) :
    G barν + bregmanDivOn φ (gradφ μ) barν μ + bregmanDivOn φ (gradφ barν) ν barν ≤
      G ν + bregmanDivOn φ (gradφ μ) ν μ := by
  have := bregmanDivOn_three_point_eq φ (h_b ν hν) (h_μ ν hν) h_bb h_μb
  have := hvar ν hν; linarith

/-- Lemma 1 (Three-point inequality, `lem:three-point`): if `barν` minimizes `G(·) + B_φ(· | μ)`
on `C`, `G` is convex along the segment from `barν` to `ν` in `C`, and `φ` admits first variation
`gradφ barν` at `barν`, then `G(barν) + B_φ(barν | μ) + B_φ(ν | barν) ≤ G(ν) + B_φ(ν | μ)`. -/
theorem three_point_ineq {φ G : Measure α → ℝ} {gradφ : Measure α → α → ℝ}
    {C : Set (Measure α)} {μ barν ν : Measure α} (hν : ν ∈ C)
    (hC : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (1 - ε) • barν + ENNReal.ofReal ε • ν ∈ C)
    (hG : ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      G (ENNReal.ofReal (1 - ε) • barν + ENNReal.ofReal ε • ν) ≤ (1 - ε) * G barν + ε * G ν)
    (hmin : ∀ m ∈ C,
      G barν + bregmanDivOn φ (gradφ μ) barν μ ≤ G m + bregmanDivOn φ (gradφ μ) m μ)
    (hφ : HasFirstVariationOn φ C barν (gradφ barν))
    (h_bν : Integrable (gradφ barν) ν) (h_μν : Integrable (gradφ μ) ν)
    (h_bb : Integrable (gradφ barν) barν) (h_μb : Integrable (gradφ μ) barν) :
    G barν + bregmanDivOn φ (gradφ μ) barν μ + bregmanDivOn φ (gradφ barν) ν barν ≤
      G ν + bregmanDivOn φ (gradφ μ) ν μ := by
  have := variational_optimality_of_minimizer hν hC hG hmin hφ h_bν h_μν h_bb h_μb
  have := bregmanDivOn_three_point_eq φ h_bν h_μν h_bb h_μb; linarith

/-- Direct proximal specialization of Lemma 1 for `G_n(ν) = γ * ⟨gradF μCurr, ν - μCurr⟩` at a
mirror descent step `IsMirrorDescentStep`. -/
theorem three_point_ineq_mirrorDescentStep {F φ : Measure α → ℝ}
    {gradF gradφ : Measure α → α → ℝ} {C : Set (Measure α)} {γ : ℝ}
    {μCurr μNext ν : Measure α} (hγ : 0 < γ) (hν : ν ∈ C)
    (hstep : IsMirrorDescentStep F φ gradF gradφ C γ μCurr μNext)
    (hC : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (1 - ε) • μNext + ENNReal.ofReal ε • ν ∈ C)
    (hφ : HasFirstVariationOn φ C μNext (gradφ μNext))
    (hF_next : Integrable (gradF μCurr) μNext) (hF_ν : Integrable (gradF μCurr) ν)
    (hφ_next_ν : Integrable (gradφ μNext) ν) (hφ_curr_ν : Integrable (gradφ μCurr) ν)
    (hφ_next_next : Integrable (gradφ μNext) μNext)
    (hφ_curr_next : Integrable (gradφ μCurr) μNext) :
    (∫ x, gradF μCurr x ∂μNext - ∫ x, gradF μCurr x ∂μCurr) +
      γ⁻¹ * bregmanDivOn φ (gradφ μCurr) μNext μCurr ≤
    (∫ x, gradF μCurr x ∂ν - ∫ x, gradF μCurr x ∂μCurr) +
      γ⁻¹ * bregmanDivOn φ (gradφ μCurr) ν μCurr -
      γ⁻¹ * bregmanDivOn φ (gradφ μNext) ν μNext := by
  rw [isMirrorDescentStep_iff] at hstep
  let G : Measure α → ℝ := fun m ↦ γ * (∫ x, gradF μCurr x ∂m - ∫ x, gradF μCurr x ∂μCurr)
  have hG : ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      G (ENNReal.ofReal (1 - ε) • μNext + ENNReal.ofReal ε • ν) ≤ (1 - ε) * G μNext + ε * G ν :=
    fun ε hε ↦ le_of_eq <| by simp only [G, integral_convex_comb hε hF_next hF_ν]; ring
  have hmin : ∀ m ∈ C, G μNext + bregmanDivOn φ (gradφ μCurr) μNext μCurr ≤
      G m + bregmanDivOn φ (gradφ μCurr) m μCurr := fun m hm ↦ by
    have hs := mul_le_mul_of_nonneg_left (hstep.2 m hm) hγ.le
    have hsc : ∀ u : Measure α, γ * (F μCurr + (∫ x, gradF μCurr x ∂u - ∫ x, gradF μCurr x ∂μCurr) +
        γ⁻¹ * bregmanDivOn φ (gradφ μCurr) u μCurr) =
        γ * F μCurr + G u + bregmanDivOn φ (gradφ μCurr) u μCurr := fun u ↦ by
      simp only [G]; field_simp [hγ.ne']
    rw [hsc μNext, hsc m] at hs; linarith
  have hdiv := mul_le_mul_of_nonneg_left
    (three_point_ineq hν hC hG hmin hφ hφ_next_ν hφ_curr_ν hφ_next_next hφ_curr_next)
    (inv_nonneg.mpr hγ.le)
  have hγinv : ∀ u : Measure α, γ⁻¹ * G u = ∫ x, gradF μCurr x ∂u - ∫ x, gradF μCurr x ∂μCurr :=
    fun u ↦ by simp only [G]; field_simp [hγ.ne']
  rw [mul_add, mul_add, mul_add, hγinv μNext, hγinv ν] at hdiv; linarith

/-- Exact proximal three-point identity for a dual mirror descent step
`gradφ μNext - gradφ μCurr = -γ * gradF μCurr - c` on equal-mass finite measures. -/
theorem three_point_prox_of_dual_iter {φ : Measure α → ℝ} {gradF gradφ : Measure α → α → ℝ}
    {γ c : ℝ} {μCurr μNext ν : Measure α} [IsFiniteMeasure μNext] [IsFiniteMeasure ν]
    (hγ : 0 < γ) (hmass : ν.real Set.univ = μNext.real Set.univ)
    (hdual_ν : ∀ᵐ x ∂ν, gradφ μNext x - gradφ μCurr x = -γ * gradF μCurr x - c)
    (hdual_next : ∀ᵐ x ∂μNext, gradφ μNext x - gradφ μCurr x = -γ * gradF μCurr x - c)
    (hF_ν : Integrable (gradF μCurr) ν) (hF_next : Integrable (gradF μCurr) μNext)
    (hφ_next_ν : Integrable (gradφ μNext) ν) (hφ_curr_ν : Integrable (gradφ μCurr) ν)
    (hφ_next_next : Integrable (gradφ μNext) μNext)
    (hφ_curr_next : Integrable (gradφ μCurr) μNext) :
    (∫ x, gradF μCurr x ∂μNext - ∫ x, gradF μCurr x ∂μCurr) +
      γ⁻¹ * bregmanDivOn φ (gradφ μCurr) μNext μCurr =
    (∫ x, gradF μCurr x ∂ν - ∫ x, gradF μCurr x ∂μCurr) +
      γ⁻¹ * bregmanDivOn φ (gradφ μCurr) ν μCurr -
      γ⁻¹ * bregmanDivOn φ (gradφ μNext) ν μNext := by
  have hid := bregmanDivOn_three_point_eq φ hφ_next_ν hφ_curr_ν hφ_next_next hφ_curr_next
  rw [integral_congr_ae hdual_ν, integral_sub (hF_ν.const_mul (-γ)) (integrable_const c),
    integral_const_mul, integral_const, smul_eq_mul, integral_congr_ae hdual_next,
    integral_sub (hF_next.const_mul (-γ)) (integrable_const c), integral_const_mul,
    integral_const, smul_eq_mul, hmass] at hid
  refine mul_left_cancel₀ hγ.ne' ?_; field_simp [hγ.ne']; linarith

end ThreePointInequality

section StepDescentInequalities

variable {α : Type*} [MeasurableSpace α]
variable {F φ : Measure α → ℝ} {gradF gradφ : Measure α → α → ℝ} {C : Set (Measure α)}

/-- Relative smoothness upper bound with step size `0 < γ`, `γ * L ≤ 1` (`eq:conv_smooth_new`). -/
theorem step_smooth_bound {L γ : ℝ} {μCurr μNext : Measure α}
    (hSmooth : IsRelativelySmoothOn F φ gradF gradφ C L) (hCurr : μCurr ∈ C) (hNext : μNext ∈ C)
    (hγ : 0 < γ) (hγL : γ * L ≤ 1) (hB : 0 ≤ bregmanDivOn φ (gradφ μCurr) μNext μCurr) :
    F μNext ≤ F μCurr + (∫ x, gradF μCurr x ∂μNext - ∫ x, gradF μCurr x ∂μCurr) +
      γ⁻¹ * bregmanDivOn φ (gradφ μCurr) μNext μCurr := by
  rw [isRelativelySmoothOn_iff] at hSmooth
  have h1 := hSmooth μNext hNext μCurr hCurr; rw [bregmanDivOn_apply (φ := F)] at h1
  have hL : L ≤ γ⁻¹ := by
    have := mul_le_mul_of_nonneg_left hγL (inv_nonneg.mpr hγ.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hγ.ne', one_mul, mul_one] at this
  have := mul_le_mul_of_nonneg_right hL hB; linarith

/-- Combining relative smoothness with the proximal three-point inequality
(`eq:conv_3point_new`). -/
theorem step_three_point_descent {L γ : ℝ} {μCurr μNext ν : Measure α}
    (hSmooth : IsRelativelySmoothOn F φ gradF gradφ C L) (hCurr : μCurr ∈ C) (hNext : μNext ∈ C)
    (hγ : 0 < γ) (hγL : γ * L ≤ 1) (hB : 0 ≤ bregmanDivOn φ (gradφ μCurr) μNext μCurr)
    (h3pt : (∫ x, gradF μCurr x ∂μNext - ∫ x, gradF μCurr x ∂μCurr) +
        γ⁻¹ * bregmanDivOn φ (gradφ μCurr) μNext μCurr ≤
      (∫ x, gradF μCurr x ∂ν - ∫ x, gradF μCurr x ∂μCurr) +
        γ⁻¹ * bregmanDivOn φ (gradφ μCurr) ν μCurr -
        γ⁻¹ * bregmanDivOn φ (gradφ μNext) ν μNext) :
    F μNext ≤ F μCurr + (∫ x, gradF μCurr x ∂ν - ∫ x, gradF μCurr x ∂μCurr) +
      γ⁻¹ * bregmanDivOn φ (gradφ μCurr) ν μCurr -
      γ⁻¹ * bregmanDivOn φ (gradφ μNext) ν μNext := by
  have := step_smooth_bound hSmooth hCurr hNext hγ hγL hB; linarith

/-- Setting `ν = μCurr` in `eq:conv_3point_new` yields Bregman descent (`eq:kl_decreasing`). -/
theorem step_descent_self {γ : ℝ} {μCurr μNext : Measure α}
    (h3 : F μNext ≤ F μCurr + (∫ x, gradF μCurr x ∂μCurr - ∫ x, gradF μCurr x ∂μCurr) +
      γ⁻¹ * bregmanDivOn φ (gradφ μCurr) μCurr μCurr -
      γ⁻¹ * bregmanDivOn φ (gradφ μNext) μCurr μNext) :
    F μNext ≤ F μCurr - γ⁻¹ * bregmanDivOn φ (gradφ μNext) μCurr μNext := by
  rw [bregmanDivOn_self] at h3; linarith

/-- Objective monotonicity `F μNext ≤ F μCurr` from `eq:kl_decreasing` when the reverse Bregman
divergence is nonnegative. -/
theorem step_decreasing {γ : ℝ} {μCurr μNext : Measure α} (hγ : 0 < γ)
    (hBrev : 0 ≤ bregmanDivOn φ (gradφ μNext) μCurr μNext)
    (hself : F μNext ≤ F μCurr - γ⁻¹ * bregmanDivOn φ (gradφ μNext) μCurr μNext) :
    F μNext ≤ F μCurr := by
  have := mul_nonneg (inv_nonneg.mpr hγ.le) hBrev; linarith

/-- Combining `eq:conv_3point_new` with relative `l`-strong convexity (`eq:conv_strcvx_new`). -/
theorem step_strongly_convex_descent {l γ : ℝ} {μCurr μNext ν : Measure α}
    (hStrCvx : IsRelativelyStronglyConvexOn F φ gradF gradφ C l) (hCurr : μCurr ∈ C) (hν : ν ∈ C)
    (h3 : F μNext ≤ F μCurr + (∫ x, gradF μCurr x ∂ν - ∫ x, gradF μCurr x ∂μCurr) +
      γ⁻¹ * bregmanDivOn φ (gradφ μCurr) ν μCurr -
      γ⁻¹ * bregmanDivOn φ (gradφ μNext) ν μNext) :
    F μNext ≤ F ν + (γ⁻¹ - l) * bregmanDivOn φ (gradφ μCurr) ν μCurr -
      γ⁻¹ * bregmanDivOn φ (gradφ μNext) ν μNext := by
  rw [isRelativelyStronglyConvexOn_iff] at hStrCvx
  have h2 := hStrCvx ν hν μCurr hCurr; rw [bregmanDivOn_apply (φ := F)] at h2; linarith

/-- Rescaled one-step recursion inequality (`eq:inequality_for_recursion`). -/
theorem step_recursion_ineq {l γ : ℝ} {μCurr μNext ν : Measure α} (hγ : 0 < γ) (hγl : γ * l < 1)
    (hstr : F μNext ≤ F ν + (γ⁻¹ - l) * bregmanDivOn φ (gradφ μCurr) ν μCurr -
      γ⁻¹ * bregmanDivOn φ (gradφ μNext) ν μNext) :
    (1 - γ * l)⁻¹ * F μNext ≤ (1 - γ * l)⁻¹ * F ν +
      γ⁻¹ * bregmanDivOn φ (gradφ μCurr) ν μCurr -
      γ⁻¹ * (1 - γ * l)⁻¹ * bregmanDivOn φ (gradφ μNext) ν μNext := by
  have hpos : 0 < 1 - γ * l := sub_pos.mpr hγl
  have hmul := mul_le_mul_of_nonneg_left hstr (inv_nonneg.mpr hpos.le)
  have hcalc : (1 - γ * l)⁻¹ * (F ν + (γ⁻¹ - l) * bregmanDivOn φ (gradφ μCurr) ν μCurr -
        γ⁻¹ * bregmanDivOn φ (gradφ μNext) ν μNext) =
      (1 - γ * l)⁻¹ * F ν + γ⁻¹ * bregmanDivOn φ (gradφ μCurr) ν μCurr -
        γ⁻¹ * (1 - γ * l)⁻¹ * bregmanDivOn φ (gradφ μNext) ν μNext := by
    field_simp [hγ.ne', hpos.ne']
  linarith

private theorem step_md_both {l L γ : ℝ} {μCurr μNext ν : Measure α}
    (hSmooth : IsRelativelySmoothOn F φ gradF gradφ C L)
    (hStrCvx : IsRelativelyStronglyConvexOn F φ gradF gradφ C l)
    (hCurr : μCurr ∈ C) (hNext : μNext ∈ C) (hν : ν ∈ C) (hγ : 0 < γ) (hγL : γ * L ≤ 1)
    (hγl : γ * l < 1) (hB : ∀ m₁ ∈ C, ∀ m₂ ∈ C, 0 ≤ bregmanDivOn φ (gradφ m₂) m₁ m₂)
    (hC : ∀ m₁ ∈ C, ∀ m₂ ∈ C, ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      ENNReal.ofReal (1 - ε) • m₁ + ENNReal.ofReal ε • m₂ ∈ C)
    (hstep : IsMirrorDescentStep F φ gradF gradφ C γ μCurr μNext)
    (hφ : HasFirstVariationOn φ C μNext (gradφ μNext))
    (hF_int : ∀ m₁ ∈ C, ∀ m₂ ∈ C, Integrable (gradF m₁) m₂)
    (hφ_int : ∀ m₁ ∈ C, ∀ m₂ ∈ C, Integrable (gradφ m₁) m₂) :
    F μNext ≤ F μCurr ∧
      (1 - γ * l)⁻¹ * F μNext ≤ (1 - γ * l)⁻¹ * F ν +
        γ⁻¹ * bregmanDivOn φ (gradφ μCurr) ν μCurr -
        γ⁻¹ * (1 - γ * l)⁻¹ * bregmanDivOn φ (gradφ μNext) ν μNext := by
  have hdesc : ∀ u ∈ C, F μNext ≤ F μCurr + (∫ x, gradF μCurr x ∂u - ∫ x, gradF μCurr x ∂μCurr) +
      γ⁻¹ * bregmanDivOn φ (gradφ μCurr) u μCurr -
      γ⁻¹ * bregmanDivOn φ (gradφ μNext) u μNext := fun u hu ↦
    step_three_point_descent hSmooth hCurr hNext hγ hγL (hB _ hNext _ hCurr)
      (three_point_ineq_mirrorDescentStep hγ hu hstep (hC _ hNext _ hu) hφ
        (hF_int _ hCurr _ hNext) (hF_int _ hCurr _ hu) (hφ_int _ hNext _ hu)
        (hφ_int _ hCurr _ hu) (hφ_int _ hNext _ hNext) (hφ_int _ hCurr _ hNext))
  exact ⟨step_decreasing hγ (hB _ hCurr _ hNext) (step_descent_self (hdesc μCurr hCurr)),
    step_recursion_ineq hγ hγl (step_strongly_convex_descent hStrCvx hCurr hν (hdesc ν hν))⟩

private theorem antitone_of_step_le (f : ℕ → ℝ) {n : ℕ}
    (hstep : ∀ k < n, f (k + 1) ≤ f k) {k : ℕ} (hk : k ≤ n) : f n ≤ f k := by
  induction n with
  | zero => cases Nat.le_zero.mp hk; exact le_rfl
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le hk with rfl | hlt; · exact le_rfl
    exact (hstep m (Nat.lt_succ_self m)).trans
      (ih (fun j hj ↦ hstep j (Nat.lt_succ_of_lt hj)) (Nat.lt_succ_iff.mp hlt))

private theorem telescoping_rate_of_recursion (f B γ w : ℕ → ℝ) {l c : ℝ} {n : ℕ}
    (hn : 1 ≤ n) (hw1 : w 1 = (1 - γ 1 * l)⁻¹) (hw_pos : ∀ k ∈ Finset.Icc 1 n, 0 < w k)
    (hγpos : ∀ k ∈ Finset.Icc 1 n, 0 < γ k) (hγl : ∀ k ∈ Finset.Icc 1 n, γ k * l < 1)
    (hBn : 0 ≤ B n) (hdec : ∀ k < n, f (k + 1) ≤ f k)
    (hbridge : ∀ m, 1 ≤ m → m < n →
      w (m + 1) * (1 - γ (m + 1) * l) * (γ (m + 1))⁻¹ * B m ≤ w m * (γ m)⁻¹ * B m)
    (hrec : ∀ k < n, (1 - γ (k + 1) * l)⁻¹ * f (k + 1) ≤ (1 - γ (k + 1) * l)⁻¹ * c +
      (γ (k + 1))⁻¹ * B k - (γ (k + 1))⁻¹ * (1 - γ (k + 1) * l)⁻¹ * B (k + 1)) :
    f n - c ≤ ((∑ k ∈ Finset.Icc 1 n, w k)⁻¹ / γ 1) * B 0 := by
  have hind : ∀ m, 1 ≤ m → m ≤ n → ∑ k ∈ Finset.Icc 1 m, w k * f k ≤
      ∑ k ∈ Finset.Icc 1 m, w k * c + (γ 1)⁻¹ * B 0 - w m * (γ m)⁻¹ * B m := fun m hm1 hmn ↦ by
    induction m with
    | zero => omega
    | succ j ih =>
      rcases eq_or_ne j 0 with rfl | hj
      · have := hrec 0 (by omega); simp only [Finset.Icc_self, Finset.sum_singleton, hw1]; linarith
      · have hih := ih (by omega) (Nat.le_of_lt hmn)
        have h1j : 0 < 1 - γ (j + 1) * l :=
          sub_pos.mpr (hγl (j + 1) (Finset.mem_Icc.mpr ⟨by omega, hmn⟩))
        have hstep := mul_le_mul_of_nonneg_left (hrec j (by omega))
          (mul_pos (hw_pos (j + 1) (Finset.mem_Icc.mpr ⟨by omega, hmn⟩)) h1j).le
        have hs : ∀ x, (w (j + 1) * (1 - γ (j + 1) * l)) * ((1 - γ (j + 1) * l)⁻¹ * x) =
            w (j + 1) * x := fun x ↦ by field_simp [h1j.ne']
        have hsB : (w (j + 1) * (1 - γ (j + 1) * l)) *
            ((γ (j + 1))⁻¹ * (1 - γ (j + 1) * l)⁻¹ * B (j + 1)) =
            w (j + 1) * (γ (j + 1))⁻¹ * B (j + 1) := by field_simp [h1j.ne']
        have hbr := hbridge j (by omega) (by omega)
        rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega)]
        rw [hs (f (j + 1)), mul_sub, mul_add, hs c, hsB] at hstep; linarith
  have hbase := hind n hn le_rfl
  have hS : 0 < ∑ k ∈ Finset.Icc 1 n, w k :=
    Finset.sum_pos hw_pos ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩⟩
  have hfn : (∑ k ∈ Finset.Icc 1 n, w k) * f n ≤ ∑ k ∈ Finset.Icc 1 n, w k * f k := by
    rw [Finset.sum_mul]; exact Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left
      (antitone_of_step_le f hdec (Finset.mem_Icc.mp hk).2) (hw_pos k hk).le
  have htail : 0 ≤ w n * (γ n)⁻¹ * B n := mul_nonneg (mul_nonneg
    (hw_pos n (Finset.mem_Icc.mpr ⟨hn, le_rfl⟩)).le
    (inv_nonneg.mpr (hγpos n (Finset.mem_Icc.mpr ⟨hn, le_rfl⟩)).le)) hBn
  have hc : ∑ k ∈ Finset.Icc 1 n, w k * c = (∑ k ∈ Finset.Icc 1 n, w k) * c :=
    (Finset.sum_mul _ _ _).symm
  have hdiv := mul_le_mul_of_nonneg_left (show (∑ k ∈ Finset.Icc 1 n, w k) * (f n - c) ≤
    (γ 1)⁻¹ * B 0 by linarith) (inv_nonneg.mpr hS.le)
  rw [← mul_assoc, inv_mul_cancel₀ hS.ne', one_mul] at hdiv; rw [div_eq_mul_inv]; linarith

end StepDescentInequalities

section DecreasingAndConstantStepSize

/-- Counterexample witnessing that `s ↦ s⁻¹ * (1 - s * l)⁻¹ ^ n` is not monotone increasing on
`(0, 1 / l)`: for `n = 1`, `l = 1`, `γ₂ = 1/10 ≤ 1/5 = γ₁`, the weight at `γ₂` strictly exceeds
the weight at `γ₁` (refuting the unrestricted monotonicity claim in Appendix A.1). -/
theorem not_antitone_stepWeight_unitInterval :
    ∃ (n : ℕ) (l γ₁ γ₂ : ℝ), 1 ≤ n ∧ 0 < l ∧ 0 < γ₂ ∧ γ₂ ≤ γ₁ ∧ γ₁ * l < 1 ∧
      γ₁⁻¹ * (1 - γ₁ * l)⁻¹ ^ n < γ₂⁻¹ * (1 - γ₂ * l)⁻¹ ^ n := by
  refine ⟨1, 1, 1 / 5, 1 / 10, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

/-- Sharp monotonicity lemma for Appendix A.1: on `[1 / ((n + 1) * l), 1 / l)`, the step weight
`s ↦ s⁻¹ * (1 - s * l)⁻¹ ^ n` is monotone increasing. -/
theorem stepWeight_mono_of_ge {n : ℕ} {l s₁ s₂ : ℝ}
    (hl : 0 < l) (hlow : 1 / ((n + 1 : ℝ) * l) ≤ s₂) (hle : s₂ ≤ s₁) (hhi : s₁ * l < 1) :
    s₂⁻¹ * (1 - s₂ * l)⁻¹ ^ n ≤ s₁⁻¹ * (1 - s₁ * l)⁻¹ ^ n := by
  have hs₁_pos : 0 < s₁ := lt_of_lt_of_le (lt_of_lt_of_le (by positivity) hlow) hle
  have h1s₁ : 0 < 1 - s₁ * l := sub_pos.mpr hhi
  cases n with
  | zero =>
    have h2 := mul_le_mul_of_nonneg_right (by simpa using hlow.trans hle : 1 / l ≤ s₁) hl.le
    rw [one_div_mul_cancel hl.ne'] at h2; linarith
  | succ m =>
    let g : ℝ → ℝ := fun s ↦ s * (1 - s * l) ^ (m + 1)
    have hderiv : ∀ s : ℝ, HasDerivAt g
        ((1 - s * l) ^ m * (1 - ((m + 1 : ℕ) + 1 : ℝ) * l * s)) s := fun s ↦ by
      have hlin : HasDerivAt (fun t : ℝ ↦ 1 - t * l) (-l) s := by
        simpa using ((hasDerivAt_id' s).mul_const l).const_sub (1 : ℝ)
      convert (hasDerivAt_id' s).mul (hlin.fun_pow (m + 1)) using 1
      simp only [Nat.add_sub_cancel]; push_cast; ring
    have hanti : AntitoneOn g (Set.Icc s₂ s₁) := antitoneOn_of_deriv_nonpos (convex_Icc s₂ s₁)
      (continuous_iff_continuousAt.mpr fun s ↦ (hderiv s).continuousAt).continuousOn
      (fun s _ ↦ (hderiv s).differentiableAt.differentiableWithinAt) fun s hs ↦ by
        have hsIcc : s ∈ Set.Icc s₂ s₁ := interior_subset hs; rw [(hderiv s).deriv]
        have hpos : (0 : ℝ) < ((m + 1 : ℕ) + 1 : ℝ) * l := by positivity
        have hmul := mul_le_mul_of_nonneg_left (show 1 / (((m + 1 : ℕ) + 1 : ℝ) * l) ≤ s by
          simpa [Nat.cast_add, Nat.cast_one] using hlow.trans hsIcc.1) hpos.le
        rw [mul_one_div_cancel hpos.ne'] at hmul
        exact mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (by nlinarith [hsIcc.2]) m) (by linarith)
    simpa [g, mul_inv, inv_pow, mul_comm] using
      inv_anti₀ (mul_pos hs₁_pos (pow_pos h1s₁ (m + 1))) (hanti ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle)

/-- Constant-step rate upper bound `rateCoeffDecreasing l (fun _ ↦ γ₀) n ≤ (1 - γ₀ * l)^n`. -/
theorem rateCoeffDecreasing_const_le {l γ₀ : ℝ} {n : ℕ} (hn : 1 ≤ n) (hγl : γ₀ * l < 1) :
    rateCoeffDecreasing l (fun _ ↦ γ₀) n ≤ (1 - γ₀ * l) ^ n := by
  rw [rateCoeffDecreasing_apply]
  have h1 : 0 < 1 - γ₀ * l := sub_pos.mpr hγl
  have hterm : (1 - γ₀ * l)⁻¹ ^ n ≤ ∑ k ∈ Finset.Icc 1 n, (1 - γ₀ * l)⁻¹ ^ k :=
    Finset.single_le_sum (fun k _ ↦ pow_nonneg (inv_nonneg.mpr h1.le) k)
      (Finset.mem_Icc.mpr ⟨hn, le_rfl⟩)
  simpa [inv_pow] using inv_anti₀ (pow_pos (inv_pos.mpr h1) n) hterm

variable {α : Type*} [MeasurableSpace α]
variable {F φ : Measure α → ℝ} {gradF gradφ : Measure α → α → ℝ} {C : Set (Measure α)}

/-- Appendix A.1 convergence bound for constant step sizes `γ₀ > 0` with `γ₀ * L ≤ 1` and
`γ₀ * l < 1`. -/
theorem mirrorDescent_rate_const_step {l L γ₀ : ℝ} {μ : ℕ → Measure α} {ν : Measure α} {n : ℕ}
    (hn : 1 ≤ n) (hγ₀ : 0 < γ₀) (hγL : γ₀ * L ≤ 1) (hγl : γ₀ * l < 1)
    (hSmooth : IsRelativelySmoothOn F φ gradF gradφ C L)
    (hStrCvx : IsRelativelyStronglyConvexOn F φ gradF gradφ C l)
    (hν : ν ∈ C) (hμC : ∀ k ≤ n, μ k ∈ C)
    (hB_nonneg : ∀ m₁ ∈ C, ∀ m₂ ∈ C, 0 ≤ bregmanDivOn φ (gradφ m₂) m₁ m₂)
    (hC_conv : ∀ m₁ ∈ C, ∀ m₂ ∈ C, ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      ENNReal.ofReal (1 - ε) • m₁ + ENNReal.ofReal ε • m₂ ∈ C)
    (hstep : ∀ k < n, IsMirrorDescentStep F φ gradF gradφ C γ₀ (μ k) (μ (k + 1)))
    (hφ_var : ∀ k < n, HasFirstVariationOn φ C (μ (k + 1)) (gradφ (μ (k + 1))))
    (hF_int : ∀ m₁ ∈ C, ∀ m₂ ∈ C, Integrable (gradF m₁) m₂)
    (hφ_int : ∀ m₁ ∈ C, ∀ m₂ ∈ C, Integrable (gradφ m₁) m₂) :
    F (μ n) - F ν ≤
      (rateCoeffDecreasing l (fun _ ↦ γ₀) n / γ₀) * bregmanDivOn φ (gradφ (μ 0)) ν (μ 0) := by
  have hboth : ∀ k < n, _ := fun k hk ↦ step_md_both hSmooth hStrCvx (hμC k hk.le) (hμC (k + 1) hk)
    hν hγ₀ hγL hγl hB_nonneg hC_conv (hstep k hk) (hφ_var k hk) hF_int hφ_int
  have h1 : 1 - γ₀ * l ≠ 0 := (sub_pos.mpr hγl).ne'
  rw [rateCoeffDecreasing_apply]
  exact telescoping_rate_of_recursion (fun k ↦ F (μ k))
    (fun k ↦ bregmanDivOn φ (gradφ (μ k)) ν (μ k)) (fun _ ↦ γ₀) (fun k ↦ (1 - γ₀ * l)⁻¹ ^ k)
    hn (pow_one _) (fun k _ ↦ pow_pos (inv_pos.mpr (sub_pos.mpr hγl)) k) (fun _ _ ↦ hγ₀)
    (fun _ _ ↦ hγl) (hB_nonneg ν hν (μ n) (hμC n le_rfl)) (fun k hk ↦ (hboth k hk).1)
    (fun m _ _ ↦ le_of_eq <| by rw [pow_succ]; field_simp [h1]) (fun k hk ↦ (hboth k hk).2)

/-- Repaired Appendix A.1 convergence bound for nonincreasing step sizes satisfying the sharp
lower bound `1 / ((k + 1) * l) ≤ γ (k + 1) ≤ γ k` and `γ 1 * l < 1`. -/
theorem mirrorDescent_rate_decreasing_step {l L : ℝ} {γ : ℕ → ℝ} {μ : ℕ → Measure α}
    {ν : Measure α} {n : ℕ} (hn : 1 ≤ n) (hl : 0 < l) (hγ1_pos : 0 < γ 1) (hγ1_l : γ 1 * l < 1)
    (hγL : ∀ k ∈ Finset.Icc 1 n, γ k * L ≤ 1)
    (hγ_dec : ∀ k, 1 ≤ k → k < n → γ (k + 1) ≤ γ k)
    (hγ_low : ∀ k, 1 ≤ k → k < n → 1 / ((k + 1 : ℝ) * l) ≤ γ (k + 1))
    (hSmooth : IsRelativelySmoothOn F φ gradF gradφ C L)
    (hStrCvx : IsRelativelyStronglyConvexOn F φ gradF gradφ C l)
    (hν : ν ∈ C) (hμC : ∀ k ≤ n, μ k ∈ C)
    (hB_nonneg : ∀ m₁ ∈ C, ∀ m₂ ∈ C, 0 ≤ bregmanDivOn φ (gradφ m₂) m₁ m₂)
    (hC_conv : ∀ m₁ ∈ C, ∀ m₂ ∈ C, ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      ENNReal.ofReal (1 - ε) • m₁ + ENNReal.ofReal ε • m₂ ∈ C)
    (hstep : ∀ k < n, IsMirrorDescentStep F φ gradF gradφ C (γ (k + 1)) (μ k) (μ (k + 1)))
    (hφ_var : ∀ k < n, HasFirstVariationOn φ C (μ (k + 1)) (gradφ (μ (k + 1))))
    (hF_int : ∀ m₁ ∈ C, ∀ m₂ ∈ C, Integrable (gradF m₁) m₂)
    (hφ_int : ∀ m₁ ∈ C, ∀ m₂ ∈ C, Integrable (gradφ m₁) m₂) :
    F (μ n) - F ν ≤
      (rateCoeffDecreasing l γ n / γ 1) * bregmanDivOn φ (gradφ (μ 0)) ν (μ 0) := by
  have hγ_le_one : ∀ k, 1 ≤ k → k ≤ n → γ k ≤ γ 1 := fun k hk1 hkn ↦ by
    induction k with
    | zero => omega
    | succ m ih =>
      rcases eq_or_ne m 0 with rfl | hm; · exact le_rfl
      exact (hγ_dec m (by omega) hkn).trans (ih (by omega) (Nat.le_of_lt hkn))
  have hγ_pos : ∀ k ∈ Finset.Icc 1 n, 0 < γ k := fun k hk ↦ by
    rcases eq_or_lt_of_le (Finset.mem_Icc.mp hk).1 with rfl | hgt; · exact hγ1_pos
    have hlow := hγ_low (k - 1) (by omega) (by have := (Finset.mem_Icc.mp hk).2; omega)
    rw [show k - 1 + 1 = k by omega] at hlow; exact lt_of_lt_of_le (by positivity) hlow
  have hγ_l : ∀ k ∈ Finset.Icc 1 n, γ k * l < 1 := fun k hk ↦ lt_of_le_of_lt
    (mul_le_mul_of_nonneg_right (hγ_le_one k (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2)
      hl.le) hγ1_l
  have hboth : ∀ k < n, _ := fun k hk ↦
    have hk1 : k + 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega, hk⟩
    step_md_both hSmooth hStrCvx (hμC k hk.le) (hμC (k + 1) hk) hν (hγ_pos (k + 1) hk1)
      (hγL (k + 1) hk1) (hγ_l (k + 1) hk1) hB_nonneg hC_conv (hstep k hk) (hφ_var k hk)
      hF_int hφ_int
  rw [rateCoeffDecreasing_apply]
  exact telescoping_rate_of_recursion (fun k ↦ F (μ k))
    (fun k ↦ bregmanDivOn φ (gradφ (μ k)) ν (μ k)) γ (fun k ↦ (1 - γ k * l)⁻¹ ^ k)
    hn (pow_one _) (fun k hk ↦ pow_pos (inv_pos.mpr (sub_pos.mpr (hγ_l k hk))) k)
    hγ_pos hγ_l (hB_nonneg ν hν (μ n) (hμC n le_rfl)) (fun k hk ↦ (hboth k hk).1)
    (fun m hm1 hmn ↦ by
      have h1m : 1 - γ (m + 1) * l ≠ 0 :=
        (sub_pos.mpr (hγ_l (m + 1) (Finset.mem_Icc.mpr ⟨by omega, hmn⟩))).ne'
      have hw := mul_le_mul_of_nonneg_right (stepWeight_mono_of_ge hl (hγ_low m hm1 hmn)
        (hγ_dec m hm1 hmn) (hγ_l m (Finset.mem_Icc.mpr ⟨hm1, hmn.le⟩)))
        (hB_nonneg ν hν (μ m) (hμC m hmn.le))
      rw [show (1 - γ (m + 1) * l)⁻¹ ^ (m + 1) * (1 - γ (m + 1) * l) * (γ (m + 1))⁻¹ =
        (γ (m + 1))⁻¹ * (1 - γ (m + 1) * l)⁻¹ ^ m by rw [pow_succ]; field_simp [h1m]]
      linarith)
    (fun k hk ↦ (hboth k hk).2)

end DecreasingAndConstantStepSize

section GeneralStepSizeAndProp1

/-- Counterexample witnessing the product-index typo in `eq:rate_md` (`main_arxiv.tex:193`):
placing `γ k / γ 1` inside `∏ i ∈ Icc 1 k` violates `C_n ≤ ∏ (1 - γ_k)` at
`n = 2, γ 1 = 1/2, γ 2 = 1/8`. -/
theorem exists_product_index_typo_violation :
    ∃ (n : ℕ) (γ : ℕ → ℝ), 1 ≤ n ∧ (∀ k ∈ Finset.Icc 1 n, 0 < γ k ∧ γ k < 1) ∧
      ∏ k ∈ Finset.Icc 1 n, (1 - γ k) <
        (∑ k ∈ Finset.Icc 1 n, ∏ i ∈ Finset.Icc 1 k, (γ k / γ 1) / (1 - γ i))⁻¹ := by
  refine ⟨2, fun k ↦ if k = 1 then 1 / 2 else 1 / 8, by norm_num, ?_, ?_⟩
  · intro k hk
    rcases (show k = 1 ∨ k = 2 by simp only [Finset.mem_Icc] at hk; omega) with rfl | rfl <;>
      norm_num
  · have h12 : Finset.Icc 1 2 = {1, 2} := by decide
    simp [h12]; norm_num

/-- Appendix A.3 upper bound (`eq:rate_bound1`): for `l = 1` and `0 < γ k < 1`,
`rateCoeffGeneral 1 γ n ≤ ∏ k ∈ Finset.Icc 1 n, (1 - γ k)`. -/
theorem rateCoeffGeneral_le_prod {γ : ℕ → ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hγ : ∀ k ∈ Finset.Icc 1 n, 0 < γ k ∧ γ k < 1) :
    rateCoeffGeneral 1 γ n ≤ ∏ k ∈ Finset.Icc 1 n, (1 - γ k) := by
  have hsum_ge : ∏ k ∈ Finset.Icc 1 n, (1 - γ k)⁻¹ ≤
      ∑ k ∈ Finset.Icc 1 n, (γ k / γ 1) * ∏ i ∈ Finset.Icc 1 k, (1 - γ i)⁻¹ := by
    induction n with
    | zero => omega
    | succ m ih =>
      rcases eq_or_ne m 0 with rfl | hm
      · simp [div_self (hγ 1 (by simp)).1.ne']
      · have hsub : ∀ k ∈ Finset.Icc 1 m, k ∈ Finset.Icc 1 (m + 1) := fun k hk ↦
          Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, Nat.le_succ_of_le (Finset.mem_Icc.mp hk).2⟩
        have hih := ih (by omega) fun k hk ↦ hγ k (hsub k hk)
        have hγ1 := hγ 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
        have hγm1 := hγ (m + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
        set P : ℝ := ∏ k ∈ Finset.Icc 1 m, (1 - γ k)⁻¹
        have hP : 0 ≤ P := Finset.prod_nonneg fun k hk ↦
          inv_nonneg.mpr (sub_pos.mpr (hγ k (hsub k hk)).2).le
        have h1m : 0 < 1 - γ (m + 1) := sub_pos.mpr hγm1.2
        have hterm := mul_le_mul_of_nonneg_right
          (show γ (m + 1) ≤ γ (m + 1) / γ 1 by rw [le_div_iff₀ hγ1.1]; nlinarith [hγ1.2, hγm1.1])
          (mul_nonneg hP (inv_nonneg.mpr h1m.le))
        have halg : P * (1 - γ (m + 1))⁻¹ = P + γ (m + 1) * (P * (1 - γ (m + 1))⁻¹) := by
          field_simp [h1m.ne']; ring
        rw [Finset.prod_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega),
          Finset.prod_Icc_succ_top (by omega)]; linarith
  rw [rateCoeffGeneral_apply]
  simpa [mul_one, Finset.prod_inv_distrib] using inv_anti₀
    (Finset.prod_pos fun k hk ↦ inv_pos.mpr (sub_pos.mpr (hγ k hk).2)) hsum_ge

variable {α : Type*} [MeasurableSpace α]
variable {F φ : Measure α → ℝ} {gradF gradφ : Measure α → α → ℝ} {C : Set (Measure α)}

private theorem general_rate_of_recursion {l : ℝ} {γ : ℕ → ℝ} {μ : ℕ → Measure α} {ν : Measure α}
    {n : ℕ} (hn : 1 ≤ n) (hγpos : ∀ k ∈ Finset.Icc 1 n, 0 < γ k)
    (hγl : ∀ k ∈ Finset.Icc 1 n, γ k * l < 1)
    (hBn : 0 ≤ bregmanDivOn φ (gradφ (μ n)) ν (μ n)) (hdec : ∀ k < n, F (μ (k + 1)) ≤ F (μ k))
    (hrec : ∀ k < n, (1 - γ (k + 1) * l)⁻¹ * F (μ (k + 1)) ≤ (1 - γ (k + 1) * l)⁻¹ * F ν +
      (γ (k + 1))⁻¹ * bregmanDivOn φ (gradφ (μ k)) ν (μ k) -
      (γ (k + 1))⁻¹ * (1 - γ (k + 1) * l)⁻¹ *
        bregmanDivOn φ (gradφ (μ (k + 1))) ν (μ (k + 1))) :
    F (μ n) - F ν ≤ (rateCoeffGeneral l γ n / γ 1) * bregmanDivOn φ (gradφ (μ 0)) ν (μ 0) := by
  have hγ1 : 0 < γ 1 := hγpos 1 (Finset.mem_Icc.mpr ⟨le_rfl, hn⟩)
  rw [rateCoeffGeneral_apply]
  exact telescoping_rate_of_recursion (fun k ↦ F (μ k))
    (fun k ↦ bregmanDivOn φ (gradφ (μ k)) ν (μ k)) γ
    (fun k ↦ (γ k / γ 1) * ∏ i ∈ Finset.Icc 1 k, (1 - γ i * l)⁻¹)
    hn (by simp [div_self hγ1.ne'])
    (fun k hk ↦ mul_pos (div_pos (hγpos k hk) hγ1) (Finset.prod_pos fun i hi ↦ inv_pos.mpr
      (sub_pos.mpr (hγl i (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1,
        (Finset.mem_Icc.mp hi).2.trans (Finset.mem_Icc.mp hk).2⟩)))))
    hγpos hγl hBn hdec
    (fun m hm1 hmn ↦ le_of_eq <| by
      have hγm := (hγpos m (Finset.mem_Icc.mpr ⟨hm1, hmn.le⟩)).ne'
      have hγm1 := (hγpos (m + 1) (Finset.mem_Icc.mpr ⟨by omega, hmn⟩)).ne'
      have h1m1 := (sub_pos.mpr (hγl (m + 1) (Finset.mem_Icc.mpr ⟨by omega, hmn⟩))).ne'
      rw [Finset.prod_Icc_succ_top (f := fun i ↦ (1 - γ i * l)⁻¹) (by omega)]
      set P : ℝ := ∏ i ∈ Finset.Icc 1 m, (1 - γ i * l)⁻¹
      field_simp [hγ1.ne', hγm, hγm1, h1m1]) hrec

/-- Appendix A.2 convergence rate for mirror descent with arbitrary varying step sizes
`0 < γ k`, `γ k * L ≤ 1`, and `γ k * l < 1`. -/
theorem mirrorDescent_rate_general {l L : ℝ} {γ : ℕ → ℝ} {μ : ℕ → Measure α} {ν : Measure α}
    {n : ℕ} (hn : 1 ≤ n) (hγpos : ∀ k ∈ Finset.Icc 1 n, 0 < γ k)
    (hγL : ∀ k ∈ Finset.Icc 1 n, γ k * L ≤ 1) (hγl : ∀ k ∈ Finset.Icc 1 n, γ k * l < 1)
    (hSmooth : IsRelativelySmoothOn F φ gradF gradφ C L)
    (hStrCvx : IsRelativelyStronglyConvexOn F φ gradF gradφ C l)
    (hν : ν ∈ C) (hμC : ∀ k ≤ n, μ k ∈ C)
    (hB_nonneg : ∀ m₁ ∈ C, ∀ m₂ ∈ C, 0 ≤ bregmanDivOn φ (gradφ m₂) m₁ m₂)
    (hC_conv : ∀ m₁ ∈ C, ∀ m₂ ∈ C, ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      ENNReal.ofReal (1 - ε) • m₁ + ENNReal.ofReal ε • m₂ ∈ C)
    (hstep : ∀ k < n, IsMirrorDescentStep F φ gradF gradφ C (γ (k + 1)) (μ k) (μ (k + 1)))
    (hφ_var : ∀ k < n, HasFirstVariationOn φ C (μ (k + 1)) (gradφ (μ (k + 1))))
    (hF_int : ∀ m₁ ∈ C, ∀ m₂ ∈ C, Integrable (gradF m₁) m₂)
    (hφ_int : ∀ m₁ ∈ C, ∀ m₂ ∈ C, Integrable (gradφ m₁) m₂) :
    F (μ n) - F ν ≤
      (rateCoeffGeneral l γ n / γ 1) * bregmanDivOn φ (gradφ (μ 0)) ν (μ 0) := by
  have hboth : ∀ k < n, _ := fun k hk ↦
    have hk1 : k + 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega, hk⟩
    step_md_both hSmooth hStrCvx (hμC k hk.le) (hμC (k + 1) hk) hν (hγpos (k + 1) hk1)
      (hγL (k + 1) hk1) (hγl (k + 1) hk1) hB_nonneg hC_conv (hstep k hk) (hφ_var k hk)
      hF_int hφ_int
  exact general_rate_of_recursion hn hγpos hγl (hB_nonneg ν hν (μ n) (hμC n le_rfl))
    (fun k hk ↦ (hboth k hk).1) (fun k hk ↦ (hboth k hk).2)

variable {ref π : Measure α} [SigmaFinite ref] [IsProbabilityMeasure π] {μ : ℕ → Measure α} {n : ℕ}

/-- Proposition 1 (`prop:rate_md`, `eq:rate_md`): convergence rate of entropic mirror descent
iterates `μ_{k+1} ∝ μ_k^(1 - γ_{k+1}) * π^(γ_{k+1})` on `F(μ) = (klDiv μ π).toReal`. -/
theorem prop_rate_md {γ : ℕ → ℝ} (hn : 1 ≤ n) (hγ : ∀ k ∈ Finset.Icc 1 n, 0 < γ k ∧ γ k < 1)
    (hprob : ∀ k ≤ n, IsProbabilityMeasure (μ k)) (hπ_ref : π ≪ ref)
    (hμ_π : ∀ k ≤ n, μ k ≪ π) (hπ_μ : ∀ k ≤ n, π ≪ μ k)
    (hint_ref : ∀ m₁ m₂, (m₁ = π ∨ ∃ k ≤ n, m₁ = μ k) → (m₂ = π ∨ ∃ k ≤ n, m₂ = μ k) →
      Integrable (llr m₁ ref) m₂)
    (hstep : ∀ k < n, ∃ Z : ℝ, 0 < Z ∧ ∀ᵐ x ∂ref, ((μ (k + 1)).rnDeriv ref x).toReal =
      Z * ((μ k).rnDeriv ref x).toReal ^ (1 - γ (k + 1)) *
        (π.rnDeriv ref x).toReal ^ γ (k + 1)) :
    (InformationTheory.klDiv (μ n) π).toReal ≤
      (rateCoeffGeneral 1 γ n / γ 1) * (InformationTheory.klDiv π (μ 0)).toReal := by
  let C : Set (Measure α) := {m | m = π ∨ ∃ k ≤ n, m = μ k}
  let F : Measure α → ℝ := fun m ↦ (InformationTheory.klDiv m π).toReal
  have hπC : π ∈ C := Or.inl rfl
  have hμC : ∀ k ≤ n, μ k ∈ C := fun k hk ↦ Or.inr ⟨k, hk, rfl⟩
  have hC_prob : ∀ m ∈ C, IsProbabilityMeasure m :=
    fun _ h ↦ h.elim (· ▸ inferInstance) fun ⟨k, hk, he⟩ ↦ he ▸ hprob k hk
  have hC_π : ∀ m ∈ C, m ≪ π := fun _ h ↦ h.elim (· ▸ .rfl) fun ⟨k, hk, he⟩ ↦ he ▸ hμ_π k hk
  have hπ_C : ∀ m ∈ C, π ≪ m := fun _ h ↦ h.elim (· ▸ .rfl) fun ⟨k, hk, he⟩ ↦ he ▸ hπ_μ k hk
  have hC_ref : ∀ m ∈ C, m ≪ ref := fun m hm ↦ (hC_π m hm).trans hπ_ref
  have hC_mut : ∀ m₁ ∈ C, ∀ m₂ ∈ C, m₁ ≪ m₂ := fun m₁ hm₁ m₂ hm₂ ↦ (hC_π m₁ hm₁).trans (hπ_C m₂ hm₂)
  have hC_int_π : ∀ m₁ ∈ C, ∀ m₂ ∈ C, Integrable (llr m₂ π) m₁ := fun m₁ hm₁ m₂ hm₂ ↦ by
    have := hC_prob m₁ hm₁; have := hC_prob m₂ hm₂
    refine ((hint_ref m₂ m₁ hm₂ hm₁).sub (hint_ref π m₁ hπC hm₁)).congr ?_
    filter_upwards [hC_mut m₁ hm₁ m₂ hm₂ (TauCeti.llr_add_llr (hC_π m₂ hm₂) (hC_ref m₂ hm₂))]
      with x hx; exact (eq_sub_of_add_eq hx).symm
  have hSmooth := isRelativelySmoothOn_klDiv_negEntropy hC_prob hC_ref hC_π hC_mut
    (fun m₁ hm₁ m₂ hm₂ ↦ hint_ref m₂ m₁ hm₂ hm₁) hC_int_π
  have hStrCvx := isRelativelyStronglyConvexOn_klDiv_negEntropy hC_prob hC_ref hC_π hC_mut
    (fun m₁ hm₁ m₂ hm₂ ↦ hint_ref m₂ m₁ hm₂ hm₁) hC_int_π
  have hB_eq : ∀ m₁ ∈ C, ∀ m₂ ∈ C, bregmanDivOn (negEntropy ref) (fun x ↦ llr m₂ ref x) m₁ m₂ =
      (InformationTheory.klDiv m₁ m₂).toReal := fun m₁ hm₁ m₂ hm₂ ↦ by
    have := hC_prob m₁ hm₁; have := hC_prob m₂ hm₂
    exact bregmanDivOn_negEntropy_eq_toReal_klDiv (hC_mut m₁ hm₁ m₂ hm₂) (hC_ref m₁ hm₁)
      (hint_ref m₁ m₁ hm₁ hm₁) (hint_ref m₂ m₁ hm₂ hm₁)
  have hB_nn : ∀ m₁ ∈ C, ∀ m₂ ∈ C,
      0 ≤ bregmanDivOn (negEntropy ref) (fun x ↦ llr m₂ ref x) m₁ m₂ :=
    fun m₁ hm₁ m₂ hm₂ ↦ by rw [hB_eq m₁ hm₁ m₂ hm₂]; exact ENNReal.toReal_nonneg
  have hdesc : ∀ k < n, ∀ ν ∈ C, F (μ (k + 1)) ≤ F (μ k) +
      (∫ x, llr (μ k) π x ∂ν - ∫ x, llr (μ k) π x ∂μ k) +
      (γ (k + 1))⁻¹ * bregmanDivOn (negEntropy ref) (fun x ↦ llr (μ k) ref x) ν (μ k) -
      (γ (k + 1))⁻¹ * bregmanDivOn (negEntropy ref) (fun x ↦ llr (μ (k + 1)) ref x) ν (μ (k + 1)) :=
    fun k hk ν hν ↦ by
      obtain ⟨Z, hZ, hZs⟩ := hstep k hk
      have := hprob k hk.le; have := hprob (k + 1) hk; have := hC_prob ν hν
      have hk1 : k + 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega, hk⟩
      exact step_three_point_descent hSmooth (hμC k hk.le) (hμC (k + 1) hk) (hγ (k + 1) hk1).1
        (by linarith [(hγ (k + 1) hk1).2]) (hB_nn _ (hμC (k + 1) hk) _ (hμC k hk.le))
        (three_point_prox_of_dual_iter (φ := negEntropy ref) (gradF := fun m x ↦ llr m π x)
          (gradφ := fun m x ↦ llr m ref x) (hγ (k + 1) hk1).1 (by simp)
          (dual_iter_of_kl_rnDeriv_toReal_ae hZ (hC_mut ν hν (μ k) (hμC k hk.le)) (hC_π ν hν)
            (hμ_π k hk.le) (hC_ref (μ k) (hμC k hk.le)) hπ_ref hZs)
          (dual_iter_of_kl_rnDeriv_toReal_ae hZ (hC_mut (μ (k + 1)) (hμC (k + 1) hk) (μ k)
            (hμC k hk.le)) (hμ_π (k + 1) hk) (hμ_π k hk.le) (hC_ref (μ k) (hμC k hk.le)) hπ_ref hZs)
          (hC_int_π ν hν (μ k) (hμC k hk.le))
          (hC_int_π (μ (k + 1)) (hμC (k + 1) hk) (μ k) (hμC k hk.le))
          (hint_ref (μ (k + 1)) ν (hμC (k + 1) hk) hν) (hint_ref (μ k) ν (hμC k hk.le) hν)
          (hint_ref (μ (k + 1)) (μ (k + 1)) (hμC (k + 1) hk) (hμC (k + 1) hk))
          (hint_ref (μ k) (μ (k + 1)) (hμC k hk.le) (hμC (k + 1) hk))).le
  have hrate := general_rate_of_recursion (F := F) (φ := negEntropy ref)
    (gradφ := fun m x ↦ llr m ref x) (l := 1) (γ := γ) (μ := μ) (ν := π)
    hn (fun k hk ↦ (hγ k hk).1) (fun k hk ↦ by simpa using (hγ k hk).2)
    (hB_nn π hπC (μ n) (hμC n le_rfl))
    (fun k hk ↦ step_decreasing (F := F) (φ := negEntropy ref) (gradφ := fun m x ↦ llr m ref x)
      (hγ (k + 1) (Finset.mem_Icc.mpr ⟨by omega, hk⟩)).1
      (hB_nn (μ k) (hμC k hk.le) (μ (k + 1)) (hμC (k + 1) hk))
      (step_descent_self (F := F) (φ := negEntropy ref) (gradF := fun m x ↦ llr m π x)
        (gradφ := fun m x ↦ llr m ref x) (hdesc k hk (μ k) (hμC k hk.le))))
    (fun k hk ↦
      have hk1 : k + 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega, hk⟩
      step_recursion_ineq (F := F) (hγ (k + 1) hk1).1 (by simpa using (hγ (k + 1) hk1).2)
        (step_strongly_convex_descent hStrCvx (hμC k hk.le) hπC (hdesc k hk π hπC)))
  rw [hB_eq π hπC (μ 0) (hμC 0 (Nat.zero_le n)), show F π = 0 by simp [F], sub_zero] at hrate
  exact hrate

/-- Proposition 1 product upper bound (`eq:rate_KL_upper_bound`):
`(klDiv (μ n) π).toReal ≤ (γ 1)⁻¹ * (∏ k ∈ Icc 1 n, (1 - γ k)) * (klDiv π (μ 0)).toReal`. -/
theorem prop_rate_md_upper_bound {γ : ℕ → ℝ} (hn : 1 ≤ n)
    (hγ : ∀ k ∈ Finset.Icc 1 n, 0 < γ k ∧ γ k < 1)
    (hprob : ∀ k ≤ n, IsProbabilityMeasure (μ k)) (hπ_ref : π ≪ ref)
    (hμ_π : ∀ k ≤ n, μ k ≪ π) (hπ_μ : ∀ k ≤ n, π ≪ μ k)
    (hint_ref : ∀ m₁ m₂, (m₁ = π ∨ ∃ k ≤ n, m₁ = μ k) → (m₂ = π ∨ ∃ k ≤ n, m₂ = μ k) →
      Integrable (llr m₁ ref) m₂)
    (hstep : ∀ k < n, ∃ Z : ℝ, 0 < Z ∧ ∀ᵐ x ∂ref, ((μ (k + 1)).rnDeriv ref x).toReal =
      Z * ((μ k).rnDeriv ref x).toReal ^ (1 - γ (k + 1)) *
        (π.rnDeriv ref x).toReal ^ γ (k + 1)) :
    (InformationTheory.klDiv (μ n) π).toReal ≤
      (γ 1)⁻¹ * (∏ k ∈ Finset.Icc 1 n, (1 - γ k)) * (InformationTheory.klDiv π (μ 0)).toReal := by
  refine (prop_rate_md hn hγ hprob hπ_ref hμ_π hπ_μ hint_ref hstep).trans
    (mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg)
  rw [div_eq_mul_inv, mul_comm]
  exact mul_le_mul_of_nonneg_left (rateCoeffGeneral_le_prod hn hγ)
    (inv_nonneg.mpr (hγ 1 (Finset.mem_Icc.mpr ⟨le_rfl, hn⟩)).1.le)

/-- Constant step-size specialization of Proposition 1 (`main_arxiv.tex:216`):
for constant `γ₀ ∈ (0, 1)`,
`(klDiv (μ n) π).toReal ≤ γ₀⁻¹ * (1 - γ₀) ^ n * (klDiv π (μ 0)).toReal`. -/
theorem prop_rate_md_const_step {γ₀ : ℝ} (hn : 1 ≤ n) (hγ₀_pos : 0 < γ₀) (hγ₀_lt : γ₀ < 1)
    (hprob : ∀ k ≤ n, IsProbabilityMeasure (μ k)) (hπ_ref : π ≪ ref)
    (hμ_π : ∀ k ≤ n, μ k ≪ π) (hπ_μ : ∀ k ≤ n, π ≪ μ k)
    (hint_ref : ∀ m₁ m₂, (m₁ = π ∨ ∃ k ≤ n, m₁ = μ k) → (m₂ = π ∨ ∃ k ≤ n, m₂ = μ k) →
      Integrable (llr m₁ ref) m₂)
    (hstep : ∀ k < n, ∃ Z : ℝ, 0 < Z ∧ ∀ᵐ x ∂ref, ((μ (k + 1)).rnDeriv ref x).toReal =
      Z * ((μ k).rnDeriv ref x).toReal ^ (1 - γ₀) * (π.rnDeriv ref x).toReal ^ γ₀) :
    (InformationTheory.klDiv (μ n) π).toReal ≤
      γ₀⁻¹ * (1 - γ₀) ^ n * (InformationTheory.klDiv π (μ 0)).toReal := by
  simpa [Finset.prod_const, Nat.card_Icc] using prop_rate_md_upper_bound (γ := fun _ ↦ γ₀)
    hn (fun _ _ ↦ ⟨hγ₀_pos, hγ₀_lt⟩) hprob hπ_ref hμ_π hπ_μ hint_ref hstep

end GeneralStepSizeAndProp1

end

end Papers.arxiv_2310_11914
