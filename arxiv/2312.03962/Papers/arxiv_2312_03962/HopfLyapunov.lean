module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter H. Baxendale, "Lyapunov exponents and
   shear-induced chaos for a Hopf bifurcation with additive noise", arXiv:2312.03962,
   https://arxiv.org/abs/2312.03962, DOI: https://doi.org/10.1007/s00440-024-01301-4. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Diffusion.NoncompactAdjoint
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Papers.arxiv_2312_03962.HopfUniqueness
public import Papers.arxiv_2312_03962.UpperBoundJ

import PaperLib.Probability.GaussianTail.SzarekWerner

/-!
# Canonical Top Lyapunov Exponent, Symmetries, Scaling, and Negative-`μ` Asymptotics

This module defines the canonical stationary probability measure
`Papers.«arxiv-2312.03962».hopfInvariantMeasure`
and Furstenberg–Khasminskii top Lyapunov exponent `Papers.«arxiv-2312.03962».hopfLyapunov` for the
projective-polar
stochastic Hopf diffusion studied by Baxendale (`arXiv:2312.03962`), and proves:

1. **Reflection symmetry and Proposition 3.1 space-time scaling**: evenness under `b ↦ -b`,
   two-parameter space-time scaling `\eqref{scale}`, unit-nonlinearity reduction `\eqref{scale2}`,
   and unit-`|μ|` reduction `\eqref{scale3}`.
2. **Upper-bound stability criterion (Section 2.1)**: lifts `UpperBoundJ` to
   `Papers.«arxiv-2312.03962».hopfLyapunov` , establishing `\eqref{lam J}` and Proposition 2.1
   (`\ref{prop Jhat}`).
3. **Negative-`μ` small-noise asymptotics (Section 3.3)**: proves
   `(∫ r² dν_{(μ, a, σ)}) / (σ² / (-μ)) → 1` and `|λ(μ, a, b, σ) - μ| ≤ K σ²` as `σ → 0⁺`.
4. **Appendix B counterexample**: proves `∫ L_r(log r) dν_{(μ, a, σ)} = -σ² / Z ≠ 0`, showing that
   `∫ L F dν = 0` fails for observables failing to vanish at `r = 0`.

## Main declarations

* `Papers.«arxiv-2312.03962».hopfInvariantMeasure` ,
  `Papers.«arxiv-2312.03962».isHopfInvariantProbMeasure_hopfInvariantMeasure` ,
  `Papers.«arxiv-2312.03962».eq_hopfInvariantMeasure` ,
  `Papers.«arxiv-2312.03962».isProbabilityMeasure_hopfInvariantMeasure` ,
  `Papers.«arxiv-2312.03962».isOpenPosMeasure_hopfInvariantMeasure` ,
  `Papers.«arxiv-2312.03962».map_fst_hopfInvariantMeasure` :
  canonical stationary measure on `Set.Ioi (0 : ℝ) × AddCircle Real.pi`.
* `Papers.«arxiv-2312.03962».hopfLyapunov`, `Papers.«arxiv-2312.03962».hopfLyapunov_def`,
  `Papers.«arxiv-2312.03962».hopfLyapunov_eq_integral_of_isHopfInvariantProbMeasure` : canonical
  Furstenberg–
  Khasminskii top Lyapunov exponent.
* `Papers.«arxiv-2312.03962».map_hopfReflPolar_hopfInvariantMeasure` ,
  `Papers.«arxiv-2312.03962».hopfLyapunov_neg_b` ,
  `Papers.«arxiv-2312.03962».hopfScaleMap`, `Papers.«arxiv-2312.03962».hopfScaleMap_def`,
  `Papers.«arxiv-2312.03962».map_hopfScaleMap_hopfInvariantMeasure` ,
  `Papers.«arxiv-2312.03962».hopfLyapunov_scale` ,
  `Papers.«arxiv-2312.03962».hopfLyapunov_scale_unit` ,
  `Papers.«arxiv-2312.03962».hopfLyapunov_scale_abs_mu` ,
  `Papers.«arxiv-2312.03962».hopfLyapunov_scale_abs_mu_unit` : reflection symmetry and Proposition
  3.1 space-time
  scaling.
* `Papers.«arxiv-2312.03962».hopfLyapunov_lt_hopfJ` ,
  `Papers.«arxiv-2312.03962».hopfLyapunov_neg_of_abs_le_mul_hopfJhat` ,
  `Papers.«arxiv-2312.03962».hopfLyapunov_neg_of_le_mul_hopfJhat` ,
  `Papers.«arxiv-2312.03962».exists_pos_forall_hopfLyapunov_neg` :
  Section 2.1 stability criterion.
* `Papers.«arxiv-2312.03962».tendsto_integral_sq_radialMeasure_div_sigma_sq_of_neg_mu`,
  `Papers.«arxiv-2312.03962».exists_K_abs_hopfLyapunov_sub_mu_le_of_neg_mu`,
  `Papers.«arxiv-2312.03962».integral_hopfRadialGenerator_log_ne_zero` : Section 3.3 `μ < 0`
  small-noise
  asymptotics and Appendix B `log r` counterexample.

## Source correspondence

* Section 1.1 (`\eqref{lam khas}`, `\eqref{b}`) ↔ `Papers.«arxiv-2312.03962».hopfInvariantMeasure`,
  `Papers.«arxiv-2312.03962».hopfLyapunov`, `Papers.«arxiv-2312.03962».hopfLyapunov_neg_b`.
* Section 2.1 (`\eqref{lam J}`, Proposition `\ref{prop Jhat}` ) ↔
  `Papers.«arxiv-2312.03962».hopfLyapunov_lt_hopfJ` ,
  `Papers.«arxiv-2312.03962».hopfLyapunov_neg_of_abs_le_mul_hopfJhat`,
  `Papers.«arxiv-2312.03962».hopfLyapunov_neg_of_le_mul_hopfJhat` ,
  `Papers.«arxiv-2312.03962».exists_pos_forall_hopfLyapunov_neg` .
* Section 3.1 (Proposition `\ref{prop scale}`, `\eqref{scale}`, `\eqref{scale2}`, `\eqref{scale3}`)
  ↔ `Papers.«arxiv-2312.03962».hopfLyapunov_scale` ,
  `Papers.«arxiv-2312.03962».hopfLyapunov_scale_unit` ,
  `Papers.«arxiv-2312.03962».hopfLyapunov_scale_abs_mu` ,
  `Papers.«arxiv-2312.03962».hopfLyapunov_scale_abs_mu_unit` .
* Section 3.3 (Remark following Theorem `\ref{thm sigma0}` for `μ < 0`) ↔
  `Papers.«arxiv-2312.03962».tendsto_integral_sq_radialMeasure_div_sigma_sq_of_neg_mu`,
  `Papers.«arxiv-2312.03962».exists_K_abs_hopfLyapunov_sub_mu_le_of_neg_mu`.
* Appendix B (`\label{sec LF}`, `F(r) = log r` counterexample) ↔
  `Papers.«arxiv-2312.03962».integral_hopfRadialGenerator_log_ne_zero`.

## Formalization notes

* In the proof of Proposition `\ref{prop scale}` (`StocHopf_Bax.tex`, line 276), the parameter
  choice specializing `\eqref{scale}` to `\eqref{scale2}` is printed as `A = σ √a` instead of
  `A = 1 / (σ √a)` (with `B = √(A a)`); the theorem statement `\eqref{scale2}` itself is exact and
  is proved in `Papers.«arxiv-2312.03962».hopfLyapunov_scale_unit`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal

namespace Papers.arxiv_2312_03962

/-! ### Part 1: Canonical `hopfInvariantMeasure`, `hopfLyapunov`, symmetries, and scaling -/

/-- The canonical invariant probability measure `ν̃_{(μ, a, b, σ)}` of `hopfGenerator` on
`Set.Ioi (0 : ℝ) × AddCircle Real.pi` (totalized to `0` outside the stationary parameter regime
`0 < σ ∧ (0 < a ∨ a = 0 ∧ μ < 0)`). -/
def hopfInvariantMeasure (μ a b σ : ℝ) : Measure (Set.Ioi (0 : ℝ) × AddCircle Real.pi) := by
  classical
  exact if h : 0 < σ ∧ (0 < a ∨ a = 0 ∧ μ < 0) then
    (exists_isHopfInvariantProbMeasure (b := b) h.1 h.2).choose
  else 0

/-- Definitional characterization of `hopfInvariantMeasure` in the stationary regime. -/
theorem isHopfInvariantProbMeasure_hopfInvariantMeasure {μ a b σ : ℝ} (hσ : 0 < σ)
    (ha : 0 < a ∨ a = 0 ∧ μ < 0) :
    IsHopfInvariantProbMeasure μ a b σ (hopfInvariantMeasure μ a b σ) := by
  classical
  have h : 0 < σ ∧ (0 < a ∨ a = 0 ∧ μ < 0) := ⟨hσ, ha⟩
  rw [hopfInvariantMeasure, dite_eq_left_of_eq_true (eq_true h)]
  exact (exists_isHopfInvariantProbMeasure (b := b) h.1 h.2).choose_spec

/-- Uniqueness identification with `hopfInvariantMeasure`. -/
theorem eq_hopfInvariantMeasure {μ a b σ : ℝ} (hσ : 0 < σ) (ha : 0 < a ∨ a = 0 ∧ μ < 0)
    {ν : Measure (Set.Ioi (0 : ℝ) × AddCircle Real.pi)}
    (hν : IsHopfInvariantProbMeasure μ a b σ ν) :
    ν = hopfInvariantMeasure μ a b σ :=
  eq_of_isHopfInvariantProbMeasure hσ ha hν
    (isHopfInvariantProbMeasure_hopfInvariantMeasure hσ ha)

/-- `hopfInvariantMeasure μ a b σ` is a probability measure in the stationary regime. -/
theorem isProbabilityMeasure_hopfInvariantMeasure {μ a b σ : ℝ} (hσ : 0 < σ)
    (ha : 0 < a ∨ a = 0 ∧ μ < 0) : IsProbabilityMeasure (hopfInvariantMeasure μ a b σ) :=
  (isHopfInvariantProbMeasure_hopfInvariantMeasure hσ ha).isProbabilityMeasure

/-- `hopfInvariantMeasure μ a b σ` is open-positive in the stationary regime. -/
theorem isOpenPosMeasure_hopfInvariantMeasure {μ a b σ : ℝ} (hσ : 0 < σ)
    (ha : 0 < a ∨ a = 0 ∧ μ < 0) : (hopfInvariantMeasure μ a b σ).IsOpenPosMeasure :=
  isOpenPosMeasure_of_isHopfInvariantProbMeasure hσ.ne'
    (isHopfInvariantProbMeasure_hopfInvariantMeasure hσ ha)

/-- Radial marginal of `hopfInvariantMeasure μ a b σ` equals `radialMeasure μ a σ`. -/
@[simp, grind =] theorem map_fst_hopfInvariantMeasure {μ a b σ : ℝ} (hσ : 0 < σ)
    (ha : 0 < a ∨ a = 0 ∧ μ < 0) :
    Measure.map Prod.fst (hopfInvariantMeasure μ a b σ) = radialMeasure μ a σ :=
  map_fst_eq_radialMeasure_of_isHopfInvariantProbMeasure hσ ha
    (isHopfInvariantProbMeasure_hopfInvariantMeasure hσ ha)

/-- The canonical Furstenberg–Khasminskii top Lyapunov exponent
`λ(μ, a, b, σ) = ∫ Q(r, ψ) dν̃_{(μ, a, b, σ)}(r, ψ)`. -/
def hopfLyapunov (μ a b σ : ℝ) : ℝ :=
  ∫ p, hopfQ μ a b p ∂(hopfInvariantMeasure μ a b σ)

/-- Definitional expansion of `hopfLyapunov`. -/
theorem hopfLyapunov_def (μ a b σ : ℝ) :
    hopfLyapunov μ a b σ = ∫ p, hopfQ μ a b p ∂(hopfInvariantMeasure μ a b σ) := rfl

/-- Evaluation of `hopfLyapunov` against any invariant probability measure of `hopfGenerator`. -/
theorem hopfLyapunov_eq_integral_of_isHopfInvariantProbMeasure {μ a b σ : ℝ} (hσ : 0 < σ)
    (ha : 0 < a ∨ a = 0 ∧ μ < 0) {ν : Measure (Set.Ioi (0 : ℝ) × AddCircle Real.pi)}
    (hν : IsHopfInvariantProbMeasure μ a b σ ν) :
    hopfLyapunov μ a b σ = ∫ p, hopfQ μ a b p ∂ν := by
  rw [hopfLyapunov_def, eq_hopfInvariantMeasure hσ ha hν]

/-- Reflection symmetry of the invariant measure under `b ↦ -b` and `ψ ↦ -ψ`. -/
theorem map_hopfReflPolar_hopfInvariantMeasure {μ a b σ : ℝ} (hσ : 0 < σ)
    (ha : 0 < a ∨ a = 0 ∧ μ < 0) :
    Measure.map hopfReflPolar (hopfInvariantMeasure μ a b σ) = hopfInvariantMeasure μ a (-b) σ := by
  have hcont : Continuous hopfReflPolar :=
    continuous_fst.prodMk (continuous_neg.comp continuous_snd)
  have _ : IsProbabilityMeasure (hopfInvariantMeasure μ a b σ) :=
    isProbabilityMeasure_hopfInvariantMeasure hσ ha
  refine eq_hopfInvariantMeasure hσ ha ⟨(Measure.isProbabilityMeasure_map_iff
    hcont.measurable.aemeasurable).mpr inferInstance, fun φ hφ hsupp ↦ ?_⟩
  have hcomp_sm : IsHopfSmooth 2 (φ ∘ hopfReflPolar) := by
    rw [isHopfSmooth_iff] at hφ ⊢
    have hmap : ContDiffOn ℝ 2 (fun q : ℝ × ℝ ↦ (q.1, -q.2)) (Set.Ioi (0 : ℝ) ×ˢ Set.univ) :=
      contDiff_fst.contDiffOn.prodMk contDiff_snd.neg.contDiffOn
    refine (hφ.comp hmap (fun q hq ↦ ⟨hq.1, trivial⟩)).congr fun q hq ↦ ?_
    have hr : 0 < q.1 := hq.1
    change (if hr' : 0 < q.1 then φ (⟨q.1, hr'⟩, -(q.2 : AddCircle Real.pi)) else 0) =
      if hr' : 0 < q.1 then φ (⟨q.1, hr'⟩, ((-q.2 : ℝ) : AddCircle Real.pi)) else 0
    simp only [QuotientAddGroup.mk_neg]
  have hcomp_supp : HasCompactSupport (φ ∘ hopfReflPolar) := by
    let e : (Set.Ioi (0 : ℝ) × AddCircle Real.pi) ≃ₜ (Set.Ioi (0 : ℝ) × AddCircle Real.pi) :=
      { toFun := hopfReflPolar, invFun := hopfReflPolar
        left_inv := hopfReflPolar_hopfReflPolar, right_inv := hopfReflPolar_hopfReflPolar
        continuous_toFun := hcont, continuous_invFun := hcont }
    exact hsupp.comp_homeomorph e
  rw [integral_map hcont.measurable.aemeasurable
    (hφ.continuous_hopfGenerator μ a (-b) σ).aestronglyMeasurable]
  have hgen := funext fun p ↦ (hopfGenerator_comp_hopfReflPolar μ a (-b) σ φ p)
  simp only [neg_neg] at hgen
  rw [show (fun p ↦ hopfGenerator μ a (-b) σ φ (hopfReflPolar p)) =
      hopfGenerator μ a b σ (φ ∘ hopfReflPolar) from hgen.symm]
  exact (isHopfInvariantProbMeasure_hopfInvariantMeasure hσ ha).integral_hopfGenerator_eq_zero
    hcomp_sm hcomp_supp

/-- Evenness of `hopfLyapunov` in the shear parameter `b`:
`λ(μ, a, -b, σ) = λ(μ, a, b, σ)` for `0 < σ` and `0 < a ∨ a = 0 ∧ μ < 0`. -/
@[simp, grind =] theorem hopfLyapunov_neg_b {μ a b σ : ℝ} (hσ : 0 < σ)
    (ha : 0 < a ∨ a = 0 ∧ μ < 0) :
    hopfLyapunov μ a (-b) σ = hopfLyapunov μ a b σ := by
  have hcont : Continuous hopfReflPolar :=
    continuous_fst.prodMk (continuous_neg.comp continuous_snd)
  rw [hopfLyapunov_def, hopfLyapunov_def, ← map_hopfReflPolar_hopfInvariantMeasure hσ ha,
    integral_map hcont.measurable.aemeasurable (continuous_hopfQ μ a (-b)).aestronglyMeasurable]
  refine integral_congr_ae (.of_forall fun p ↦ ?_)
  exact hopfQ_neg_b_neg_psi μ a b p.1 p.2

/-- Radial scaling homeomorphism `(r, ψ) ↦ (B r, ψ)` on `Set.Ioi (0 : ℝ) × AddCircle Real.pi`
for `0 < B`. -/
def hopfScaleMap {B : ℝ} (hB : 0 < B) (p : Set.Ioi (0 : ℝ) × AddCircle Real.pi) :
    Set.Ioi (0 : ℝ) × AddCircle Real.pi :=
  (⟨B * p.1.1, mul_pos hB p.1.2⟩, p.2)

/-- Definitional expansion of `hopfScaleMap`. -/
theorem hopfScaleMap_def {B : ℝ} (hB : 0 < B) (p : Set.Ioi (0 : ℝ) × AddCircle Real.pi) :
    hopfScaleMap hB p = (⟨B * p.1.1, mul_pos hB p.1.2⟩, p.2) := rfl

private lemma continuous_hopfScaleMap {B : ℝ} (hB : 0 < B) : Continuous (hopfScaleMap hB) :=
  ((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).subtype_mk _).prodMk
    continuous_snd

private lemma hopfGenerator_comp_hopfScaleMap (μ a b σ : ℝ) {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (φ : Set.Ioi (0 : ℝ) × AddCircle Real.pi → ℝ) (p : Set.Ioi (0 : ℝ) × AddCircle Real.pi) :
    hopfGenerator (A * μ) (A * a / B ^ 2) (A * b / B ^ 2) (Real.sqrt A * B * σ) φ
        (hopfScaleMap hB p) =
      A * hopfGenerator μ a b σ (φ ∘ hopfScaleMap hB) p := by
  have hr : 0 < p.1.1 := p.1.2
  let g : ℝ → ℝ := fun s ↦ if hs : 0 < s then φ (⟨s, hs⟩, p.2) else 0
  have hfn : (fun r : ℝ ↦ if hr' : 0 < r then (φ ∘ hopfScaleMap hB) (⟨r, hr'⟩, p.2) else 0) =
      fun r ↦ g (B * r) := by
    ext r; dsimp only [Function.comp_apply, hopfScaleMap, g]
    by_cases hr' : 0 < r
    · rw [dite_eq_left_of_eq_true (eq_true hr'), dite_eq_left_of_eq_true (eq_true (mul_pos hB hr'))]
    · have hnb : ¬ 0 < B * r := fun h ↦ hr' (pos_of_mul_pos_right h hB.le)
      rw [dite_eq_right_of_eq_false (eq_false hr'), dite_eq_right_of_eq_false (eq_false hnb)]
  have hr1 : partialR (φ ∘ hopfScaleMap hB) p = B * partialR φ (hopfScaleMap hB p) := by
    rw [partialR_def, partialR_def, hfn, deriv_comp_mul_left B g p.1.1, smul_eq_mul]; rfl
  have hr2 : partialRR (φ ∘ hopfScaleMap hB) p = B ^ 2 * partialRR φ (hopfScaleMap hB p) := by
    rw [partialRR_eq_deriv_deriv, partialRR_eq_deriv_deriv, hfn]
    have h1 : deriv (fun r ↦ g (B * r)) = fun r ↦ B * deriv g (B * r) :=
      funext fun r ↦ by rw [deriv_comp_mul_left B g r, smul_eq_mul]
    rw [h1, deriv_const_mul_field, deriv_comp_mul_left B (deriv g) p.1.1, smul_eq_mul]
    dsimp only [hopfScaleMap, g]; ring
  have hp1 : partialPsi (φ ∘ hopfScaleMap hB) p = partialPsi φ (hopfScaleMap hB p) := rfl
  have hp2 : partialPsiPsi (φ ∘ hopfScaleMap hB) p = partialPsiPsi φ (hopfScaleMap hB p) := rfl
  have hPsiDrift : hopfPsiDrift (A * a / B ^ 2) (A * b / B ^ 2) (hopfScaleMap hB p) =
      A * hopfPsiDrift a b p := by
    obtain ⟨r, ψ⟩ := p
    induction ψ using Quotient.inductionOn' with
    | h θ =>
      change hopfPsiDrift (A * a / B ^ 2) (A * b / B ^ 2)
          (⟨B * r.1, mul_pos hB r.2⟩, (θ : AddCircle Real.pi)) =
        A * hopfPsiDrift a b (r, (θ : AddCircle Real.pi))
      rw [hopfPsiDrift_mk, hopfPsiDrift_mk]; field_simp [hB.ne']
  rw [hopfGenerator_apply, hopfGenerator_apply, hopfGenR_apply, hopfGenR_apply,
    hopfGenPsi_apply, hopfGenPsi_apply, hr1, hr2, hp1, hp2, hPsiDrift,
    hopfRadialDrift_apply, hopfRadialDrift_apply]
  dsimp only [hopfScaleMap]
  simp_rw [mul_pow, Real.sq_sqrt hA.le]
  field_simp [hB.ne', hr.ne']

/-- Pushforward of `hopfInvariantMeasure` under radial scaling `hopfScaleMap hB` (`0 < A, B`). -/
theorem map_hopfScaleMap_hopfInvariantMeasure {μ a b σ A B : ℝ} (hσ : 0 < σ)
    (ha : 0 < a ∨ a = 0 ∧ μ < 0) (hA : 0 < A) (hB : 0 < B) :
    Measure.map (hopfScaleMap hB) (hopfInvariantMeasure μ a b σ) =
      hopfInvariantMeasure (A * μ) (A * a / B ^ 2) (A * b / B ^ 2) (Real.sqrt A * B * σ) := by
  have hσ' : 0 < Real.sqrt A * B * σ := by positivity
  have ha' : 0 < A * a / B ^ 2 ∨ A * a / B ^ 2 = 0 ∧ A * μ < 0 := by
    rcases ha with h | ⟨rfl, hμ⟩
    · exact Or.inl (by positivity)
    · exact Or.inr ⟨by simp, mul_neg_of_pos_of_neg hA hμ⟩
  have _ : IsProbabilityMeasure (hopfInvariantMeasure μ a b σ) :=
    isProbabilityMeasure_hopfInvariantMeasure hσ ha
  refine eq_hopfInvariantMeasure hσ' ha' ⟨(Measure.isProbabilityMeasure_map_iff
    (continuous_hopfScaleMap hB).measurable.aemeasurable).mpr inferInstance, fun φ hφ hsupp ↦ ?_⟩
  have hcomp_sm : IsHopfSmooth 2 (φ ∘ hopfScaleMap hB) := by
    rw [isHopfSmooth_iff] at hφ ⊢
    have hmap : ContDiffOn ℝ 2 (fun q : ℝ × ℝ ↦ (B * q.1, q.2)) (Set.Ioi (0 : ℝ) ×ˢ Set.univ) :=
      (contDiffOn_const.mul contDiff_fst.contDiffOn).prodMk contDiff_snd.contDiffOn
    refine (hφ.comp hmap (fun q hq ↦ ⟨mul_pos hB hq.1, trivial⟩)).congr fun q hq ↦ ?_
    have hr : 0 < q.1 := hq.1
    change (if hr' : 0 < q.1 then φ (⟨B * q.1, mul_pos hB hr'⟩, (q.2 : AddCircle Real.pi)) else 0) =
      if hr' : 0 < B * q.1 then φ (⟨B * q.1, hr'⟩, (q.2 : AddCircle Real.pi)) else 0
    rw [dite_eq_left_of_eq_true (eq_true hr), dite_eq_left_of_eq_true (eq_true (mul_pos hB hr))]
  have hcomp_supp : HasCompactSupport (φ ∘ hopfScaleMap hB) := by
    let e : (Set.Ioi (0 : ℝ) × AddCircle Real.pi) ≃ₜ (Set.Ioi (0 : ℝ) × AddCircle Real.pi) :=
      { toFun := hopfScaleMap hB
        invFun := hopfScaleMap (inv_pos.mpr hB)
        left_inv := fun p ↦ Prod.ext (Subtype.ext (inv_mul_cancel_left₀ hB.ne' p.1.1)) rfl
        right_inv := fun p ↦ Prod.ext (Subtype.ext (mul_inv_cancel_left₀ hB.ne' p.1.1)) rfl
        continuous_toFun := continuous_hopfScaleMap hB
        continuous_invFun := continuous_hopfScaleMap (inv_pos.mpr hB) }
    exact hsupp.comp_homeomorph e
  rw [integral_map (continuous_hopfScaleMap hB).measurable.aemeasurable
    (hφ.continuous_hopfGenerator _ _ _ _).aestronglyMeasurable]
  simp_rw [hopfGenerator_comp_hopfScaleMap μ a b σ hA hB φ]
  rw [integral_const_mul,
    (isHopfInvariantProbMeasure_hopfInvariantMeasure hσ ha).integral_hopfGenerator_eq_zero
      hcomp_sm hcomp_supp, mul_zero]

/-- Two-parameter space-time scaling of `hopfLyapunov`: for all `0 < A`, `0 < B`,
`0 < σ`, and `0 < a ∨ a = 0 ∧ μ < 0`,
`λ(A μ, A a / B², A b / B², √A B σ) = A λ(μ, a, b, σ)`. -/
theorem hopfLyapunov_scale {μ a b σ A B : ℝ} (hσ : 0 < σ) (ha : 0 < a ∨ a = 0 ∧ μ < 0)
    (hA : 0 < A) (hB : 0 < B) :
    hopfLyapunov (A * μ) (A * a / B ^ 2) (A * b / B ^ 2) (Real.sqrt A * B * σ) =
      A * hopfLyapunov μ a b σ := by
  rw [hopfLyapunov_def, hopfLyapunov_def, ← map_hopfScaleMap_hopfInvariantMeasure hσ ha hA hB,
    integral_map (continuous_hopfScaleMap hB).measurable.aemeasurable
      (continuous_hopfQ _ _ _).aestronglyMeasurable, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun ⟨r, ψ⟩ ↦ ?_)
  induction ψ using Quotient.inductionOn' with
  | h θ =>
    change hopfQ (A * μ) (A * a / B ^ 2) (A * b / B ^ 2)
        (⟨B * r.1, mul_pos hB r.2⟩, (θ : AddCircle Real.pi)) =
      A * hopfQ μ a b (r, (θ : AddCircle Real.pi))
    rw [hopfQ_mk, hopfQ_mk]; field_simp [hB.ne']

/-- Reduction of `hopfLyapunov` to unit nonlinearity and unit noise: for `0 < a` and
`0 < σ`, `λ(μ, a, b, σ) = σ √a · λ(μ / (σ √a), 1, b / a, 1)`. -/
theorem hopfLyapunov_scale_unit {μ a b σ : ℝ} (ha : 0 < a) (hσ : 0 < σ) :
    hopfLyapunov μ a b σ =
      σ * Real.sqrt a * hopfLyapunov (μ / (σ * Real.sqrt a)) 1 (b / a) 1 := by
  have hA : 0 < 1 / (σ * Real.sqrt a) := by positivity
  have hB : 0 < Real.sqrt (Real.sqrt a / σ) := by positivity
  have h := hopfLyapunov_scale (μ := μ) (b := b) hσ (Or.inl ha) hA hB
  have hB2 : Real.sqrt (Real.sqrt a / σ) ^ 2 = Real.sqrt a / σ := Real.sq_sqrt (by positivity)
  have h1 : 1 / (σ * Real.sqrt a) * μ = μ / (σ * Real.sqrt a) := by ring
  have h2 : 1 / (σ * Real.sqrt a) * a / Real.sqrt (Real.sqrt a / σ) ^ 2 = 1 := by
    rw [hB2]; field_simp [hσ.ne', (Real.sqrt_pos.mpr ha).ne']; rw [Real.sq_sqrt ha.le]
  have h3 : 1 / (σ * Real.sqrt a) * b / Real.sqrt (Real.sqrt a / σ) ^ 2 = b / a := by
    rw [hB2]; field_simp [hσ.ne', ha.ne', (Real.sqrt_pos.mpr ha).ne']
    rw [Real.sq_sqrt ha.le]; ring
  have h4 : Real.sqrt (1 / (σ * Real.sqrt a)) * Real.sqrt (Real.sqrt a / σ) * σ = 1 := by
    rw [← Real.sqrt_mul hA.le]
    have hprod : 1 / (σ * Real.sqrt a) * (Real.sqrt a / σ) = (σ⁻¹) ^ 2 := by
      field_simp [hσ.ne', (Real.sqrt_pos.mpr ha).ne']
    rw [hprod, Real.sqrt_sq (inv_nonneg.mpr hσ.le), inv_mul_cancel₀ hσ.ne']
  rw [h1, h2, h3, h4] at h
  have hne : σ * Real.sqrt a ≠ 0 := by positivity
  calc hopfLyapunov μ a b σ
      = (σ * Real.sqrt a) * ((1 / (σ * Real.sqrt a)) * hopfLyapunov μ a b σ) := by
        field_simp [hne]
    _ = σ * Real.sqrt a * hopfLyapunov (μ / (σ * Real.sqrt a)) 1 (b / a) 1 := by rw [← h]

/-- Reduction of `hopfLyapunov` to `|μ| = 1`: for `μ ≠ 0`, `0 < σ`, and
`0 < a ∨ a = 0 ∧ μ < 0`, `λ(μ, a, b, σ) = |μ| · λ(μ / |μ|, a, b, σ / |μ|)`. -/
theorem hopfLyapunov_scale_abs_mu {μ a b σ : ℝ} (hμ : μ ≠ 0) (hσ : 0 < σ)
    (ha : 0 < a ∨ a = 0 ∧ μ < 0) :
    hopfLyapunov μ a b σ = |μ| * hopfLyapunov (μ / |μ|) a b (σ / |μ|) := by
  have hne : |μ| ≠ 0 := abs_ne_zero.mpr hμ
  have hA : 0 < 1 / |μ| := by positivity
  have hB : 0 < Real.sqrt (1 / |μ|) := by positivity
  have h := hopfLyapunov_scale (μ := μ) (b := b) hσ ha hA hB
  have hB2 : Real.sqrt (1 / |μ|) ^ 2 = 1 / |μ| := Real.sq_sqrt hA.le
  have h1 : 1 / |μ| * μ = μ / |μ| := by ring
  have h2 : 1 / |μ| * a / Real.sqrt (1 / |μ|) ^ 2 = a := by
    rw [hB2]; field_simp [hne]
  have h3 : 1 / |μ| * b / Real.sqrt (1 / |μ|) ^ 2 = b := by
    rw [hB2]; field_simp [hne]
  have h4 : Real.sqrt (1 / |μ|) * Real.sqrt (1 / |μ|) * σ = σ / |μ| := by
    rw [Real.mul_self_sqrt hA.le]; ring
  rw [h1, h2, h3, h4] at h
  calc hopfLyapunov μ a b σ = |μ| * ((1 / |μ|) * hopfLyapunov μ a b σ) := by field_simp [hne]
    _ = |μ| * hopfLyapunov (μ / |μ|) a b (σ / |μ|) := by rw [← h]

/-- Combined reduction of `hopfLyapunov` to `|μ| = 1` and `a = 1`: for `μ ≠ 0`, `0 < a`,
and `0 < σ`, `λ(μ, a, b, σ) = |μ| · λ(μ / |μ|, 1, b / a, σ √a / |μ|)`. -/
theorem hopfLyapunov_scale_abs_mu_unit {μ a b σ : ℝ} (hμ : μ ≠ 0) (ha : 0 < a) (hσ : 0 < σ) :
    hopfLyapunov μ a b σ =
      |μ| * hopfLyapunov (μ / |μ|) 1 (b / a) (σ * Real.sqrt a / |μ|) := by
  have hA : 0 < 1 / |μ| := by positivity
  have hB : 0 < Real.sqrt (a / |μ|) := by positivity
  have h := hopfLyapunov_scale (μ := μ) (b := b) hσ (Or.inl ha) hA hB
  have hB2 : Real.sqrt (a / |μ|) ^ 2 = a / |μ| := Real.sq_sqrt (by positivity)
  have h1 : 1 / |μ| * μ = μ / |μ| := by ring
  have h2 : 1 / |μ| * a / Real.sqrt (a / |μ|) ^ 2 = 1 := by
    rw [hB2]; field_simp [abs_ne_zero.mpr hμ, ha.ne']
  have h3 : 1 / |μ| * b / Real.sqrt (a / |μ|) ^ 2 = b / a := by
    rw [hB2]; field_simp [abs_ne_zero.mpr hμ, ha.ne']
  have h4 : Real.sqrt (1 / |μ|) * Real.sqrt (a / |μ|) * σ = σ * Real.sqrt a / |μ| := by
    rw [← Real.sqrt_mul hA.le, show 1 / |μ| * (a / |μ|) = a / |μ| ^ 2 by ring,
      Real.sqrt_div ha.le, Real.sqrt_sq (abs_nonneg μ)]; ring
  rw [h1, h2, h3, h4] at h
  have hne : |μ| ≠ 0 := abs_ne_zero.mpr hμ
  calc hopfLyapunov μ a b σ = |μ| * ((1 / |μ|) * hopfLyapunov μ a b σ) := by field_simp [hne]
    _ = |μ| * hopfLyapunov (μ / |μ|) 1 (b / a) (σ * Real.sqrt a / |μ|) := by rw [← h]

/-! ### Part 2: Stability criterion, `μ < 0` asymptotics, and Appendix B counterexample -/

/-- Strict dimensionless upper bound on `hopfLyapunov`:
`λ(μ, a, b, σ) < √(2 a σ²) · J(μ / √(2 a σ²), b / a)` for all `0 < a` and `0 < σ`. -/
theorem hopfLyapunov_lt_hopfJ (μ : ℝ) {a : ℝ} (b : ℝ) {σ : ℝ} (ha : 0 < a) (hσ : 0 < σ) :
    hopfLyapunov μ a b σ <
      Real.sqrt (2 * a * σ ^ 2) * hopfJ (μ / Real.sqrt (2 * a * σ ^ 2)) (b / a) := by
  have _ : IsProbabilityMeasure (hopfInvariantMeasure μ a b σ) :=
    isProbabilityMeasure_hopfInvariantMeasure hσ (Or.inl ha)
  have _ : (hopfInvariantMeasure μ a b σ).IsOpenPosMeasure :=
    isOpenPosMeasure_hopfInvariantMeasure hσ (Or.inl ha)
  rw [hopfLyapunov_def]
  exact integral_hopfQ_lt_hopfJ μ b ha hσ (map_fst_hopfInvariantMeasure hσ (Or.inl ha))

/-- Symmetric stability criterion for `hopfLyapunov`: if `0 < a`, `0 < σ`, and
`|b| ≤ a · Ĵ(μ / √(2 a σ²))`, then `hopfLyapunov μ a b σ < 0`. -/
theorem hopfLyapunov_neg_of_abs_le_mul_hopfJhat (μ : ℝ) {a : ℝ} (b : ℝ) {σ : ℝ}
    (ha : 0 < a) (hσ : 0 < σ)
    (hb : |b| ≤ a * hopfJhat (μ / Real.sqrt (2 * a * σ ^ 2))) :
    hopfLyapunov μ a b σ < 0 := by
  have _ : IsProbabilityMeasure (hopfInvariantMeasure μ a b σ) :=
    isProbabilityMeasure_hopfInvariantMeasure hσ (Or.inl ha)
  have _ : (hopfInvariantMeasure μ a b σ).IsOpenPosMeasure :=
    isOpenPosMeasure_hopfInvariantMeasure hσ (Or.inl ha)
  rw [hopfLyapunov_def]
  exact integral_hopfQ_neg_of_abs_le_mul_hopfJhat μ b ha hσ
    (map_fst_hopfInvariantMeasure hσ (Or.inl ha)) hb

/-- Nonnegative-shear stability criterion for `hopfLyapunov`: if `0 < a`, `0 < σ`, and
`0 ≤ b ≤ a · Ĵ(μ / √(2 a σ²))`, then `hopfLyapunov μ a b σ < 0`. -/
theorem hopfLyapunov_neg_of_le_mul_hopfJhat (μ : ℝ) {a b σ : ℝ} (ha : 0 < a) (hσ : 0 < σ)
    (hb0 : 0 ≤ b) (hb : b ≤ a * hopfJhat (μ / Real.sqrt (2 * a * σ ^ 2))) :
    hopfLyapunov μ a b σ < 0 :=
  hopfLyapunov_neg_of_abs_le_mul_hopfJhat μ b ha hσ (by rwa [abs_of_nonneg hb0])

/-- For all `μ : ℝ`, `0 < a`, `0 < σ`, there exists `b₀ > 0` such that `hopfLyapunov μ a b σ < 0`
for all `|b| ≤ b₀`. -/
theorem exists_pos_forall_hopfLyapunov_neg (μ : ℝ) {a σ : ℝ} (ha : 0 < a) (hσ : 0 < σ) :
    ∃ b₀ > 0, ∀ b : ℝ, |b| ≤ b₀ → hopfLyapunov μ a b σ < 0 :=
  ⟨a * hopfJhat (μ / Real.sqrt (2 * a * σ ^ 2)), mul_pos ha (hopfJhat_pos _),
    fun b hb ↦ hopfLyapunov_neg_of_abs_le_mul_hopfJhat μ b ha hσ hb⟩

/-- Small-noise radial second-moment asymptotics for `μ < 0` and `0 < a`: as `σ → 0⁺`,
`(∫ r² dν_{(μ, a, σ)}) / (σ² / (-μ)) → 1`. -/
theorem tendsto_integral_sq_radialMeasure_div_sigma_sq_of_neg_mu {μ a : ℝ}
    (hμ : μ < 0) (ha : 0 < a) :
    Tendsto (fun σ : ℝ ↦ (∫ r : Set.Ioi (0 : ℝ), r.1 ^ 2 ∂(radialMeasure μ a σ)) / (σ ^ 2 / (-μ)))
      (𝓝[>] 0) (𝓝 1) := by
  have hneg_pos : 0 < -μ := neg_pos.mpr hμ
  let x : ℝ → ℝ := fun σ ↦ (-μ) / (σ * Real.sqrt a)
  have hx_tendsto : Tendsto x (𝓝[>] 0) atTop := by
    have hprod_nhds : Tendsto (fun σ : ℝ ↦ σ * Real.sqrt a) (𝓝[>] 0) (𝓝 0) := by
      have h0 : Tendsto (fun σ : ℝ ↦ σ * Real.sqrt a) (𝓝 0) (𝓝 (0 * Real.sqrt a)) :=
        (continuous_id.mul continuous_const).tendsto 0
      rw [zero_mul] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    have hprod : Tendsto (fun σ : ℝ ↦ σ * Real.sqrt a) (𝓝[>] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hprod_nhds
        (by filter_upwards [self_mem_nhdsWithin] with σ (hσ : 0 < σ)
            exact mul_pos hσ (Real.sqrt_pos.mpr ha))
    exact ((tendsto_inv_nhdsGT_zero.comp hprod).const_mul_atTop hneg_pos).congr fun σ ↦ by
      dsimp only [x, Function.comp_apply]; ring
  have hid : ∀ σ : ℝ, 0 < σ →
      (∫ r : Set.Ioi (0 : ℝ), r.1 ^ 2 ∂(radialMeasure μ a σ)) / (σ ^ 2 / (-μ)) =
        x σ ^ 2 * ((x σ * ProbabilityTheory.millsRatio (x σ))⁻¹ - 1) := fun σ hσ ↦ by
    have hx_pos : 0 < x σ := by dsimp only [x]; positivity
    have hsq := integral_sq_radialMeasure μ ha hσ
    have harg : -μ / Real.sqrt (2 * a * σ ^ 2) = x σ / Real.sqrt 2 := by
      dsimp only [x]
      rw [show 2 * a * σ ^ 2 = 2 * (σ * Real.sqrt a) ^ 2 by
            rw [mul_pow, Real.sq_sqrt ha.le]; ring,
        Real.sqrt_mul zero_le_two, Real.sqrt_sq (by positivity)]; ring
    have herfc : TauCeti.Real.erfc (x σ / Real.sqrt 2) =
        2 * ProbabilityTheory.millsRatio (x σ) * ProbabilityTheory.gaussianPDFReal 0 1 (x σ) := by
      have hq := ProbabilityTheory.gaussianQ_eq_erfc_div_two (x σ)
      have hm := ProbabilityTheory.gaussianQ_eq_millsRatio_mul_gaussianPDFReal (x σ)
      linarith
    have hφ : ProbabilityTheory.gaussianPDFReal 0 1 (x σ) =
        (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x σ) ^ 2 / 2) := by
      rw [TauCeti.Probability.gaussianPDFReal_zero_one, neg_div]
    have hexp_eq : -μ ^ 2 / (2 * a * σ ^ 2) = -(x σ) ^ 2 / 2 := by
      dsimp only [x]; rw [div_pow, mul_pow, Real.sq_sqrt ha.le]; ring
    have hsq_rw : (∫ r : Set.Ioi (0 : ℝ), r.1 ^ 2 ∂(radialMeasure μ a σ)) =
        (σ ^ 2 / (-μ)) * (x σ ^ 2 * ((x σ * ProbabilityTheory.millsRatio (x σ))⁻¹ - 1)) := by
      rw [hsq, harg, herfc, hφ, hexp_eq]
      have hM_ne : ProbabilityTheory.millsRatio (x σ) ≠ 0 := ProbabilityTheory.millsRatio_ne_zero _
      have hexp_ne : Real.exp (-(x σ) ^ 2 / 2) ≠ 0 := Real.exp_ne_zero _
      have hs_eq : Real.sqrt (2 * σ ^ 2 / (Real.pi * a)) * Real.sqrt (2 * Real.pi) =
          2 * σ / Real.sqrt a := by
        rw [← Real.sqrt_mul (by positivity),
          show 2 * σ ^ 2 / (Real.pi * a) * (2 * Real.pi) = (2 * σ / Real.sqrt a) ^ 2 by
            rw [div_pow, mul_pow, Real.sq_sqrt ha.le]; field_simp [Real.pi_pos.ne', ha.ne'],
          Real.sqrt_sq (by positivity)]
      have hterm : Real.sqrt (2 * σ ^ 2 / (Real.pi * a)) * Real.exp (-(x σ) ^ 2 / 2) /
            (2 * ProbabilityTheory.millsRatio (x σ) *
              ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x σ) ^ 2 / 2))) =
          σ / (Real.sqrt a * ProbabilityTheory.millsRatio (x σ)) := by
        have h2pi : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
        field_simp [hM_ne, hexp_ne, h2pi, (Real.sqrt_pos.mpr ha).ne']
        have := congrArg (· * Real.sqrt a) hs_eq
        rw [div_mul_cancel₀ _ (Real.sqrt_pos.mpr ha).ne'] at this
        linarith
      rw [hterm]
      dsimp only [x]
      have hne_s : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
      have hne_m : μ ≠ 0 := hμ.ne
      set M : ℝ := ProbabilityTheory.millsRatio (-μ / (σ * Real.sqrt a))
      have hne_M : M ≠ 0 := hM_ne
      have ha_sq : Real.sqrt a * Real.sqrt a = a := Real.mul_self_sqrt ha.le
      rw [div_pow, mul_pow, Real.sq_sqrt ha.le]
      field_simp [hσ.ne', hne_m, ha.ne', hne_s, hne_M]
      rw [← ha_sq, Real.sqrt_mul_self (Real.sqrt_nonneg a)]; ring
    rw [hsq_rw, mul_div_cancel_left₀ _ (by positivity)]
  have hlim_t : Tendsto (fun t : ℝ ↦ t ^ 2 * ((t * ProbabilityTheory.millsRatio t)⁻¹ - 1))
      atTop (𝓝 1) := by
    have hlo_lim : Tendsto (fun t : ℝ ↦ 2 * t / (Real.sqrt (t ^ 2 + 8) + t)) atTop (𝓝 1) := by
      have heq : (fun t : ℝ ↦ 2 * t / (Real.sqrt (t ^ 2 + 8) + t)) =ᶠ[atTop]
          fun t ↦ 2 / (Real.sqrt (1 + 8 / t ^ 2) + 1) := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        have hsq : Real.sqrt (t ^ 2 + 8) = t * Real.sqrt (1 + 8 / t ^ 2) := by
          rw [show t ^ 2 + 8 = t ^ 2 * (1 + 8 / t ^ 2) by field_simp [ht.ne'],
            Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht.le]
        rw [hsq]; field_simp [ht.ne']
      refine Tendsto.congr' heq.symm ?_
      have h8 : Tendsto (fun t : ℝ ↦ 8 / t ^ 2) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
      have h18 : Tendsto (fun t : ℝ ↦ 1 + 8 / t ^ 2) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add h8
      have hsq : Tendsto (fun t : ℝ ↦ Real.sqrt (1 + 8 / t ^ 2)) atTop (𝓝 1) := by
        simpa [Real.sqrt_one] using h18.sqrt
      have hden : Tendsto (fun t : ℝ ↦ Real.sqrt (1 + 8 / t ^ 2) + 1) atTop (𝓝 2) := by
        simpa [show (1 : ℝ) + 1 = 2 by norm_num] using hsq.add (tendsto_const_nhds (x := (1 : ℝ)))
      have hdiv : Tendsto (fun t : ℝ ↦ 2 * (Real.sqrt (1 + 8 / t ^ 2) + 1)⁻¹) atTop (𝓝 1) := by
        simpa [mul_inv_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0)] using
          (hden.inv₀ (by norm_num)).const_mul 2
      exact hdiv.congr fun t ↦ (div_eq_mul_inv 2 _).symm
    have hhi_lim : Tendsto (fun t : ℝ ↦ 2 * t / (Real.sqrt (t ^ 2 + 4) + t)) atTop (𝓝 1) := by
      have heq : (fun t : ℝ ↦ 2 * t / (Real.sqrt (t ^ 2 + 4) + t)) =ᶠ[atTop]
          fun t ↦ 2 / (Real.sqrt (1 + 4 / t ^ 2) + 1) := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        have hsq : Real.sqrt (t ^ 2 + 4) = t * Real.sqrt (1 + 4 / t ^ 2) := by
          rw [show t ^ 2 + 4 = t ^ 2 * (1 + 4 / t ^ 2) by field_simp [ht.ne'],
            Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht.le]
        rw [hsq]; field_simp [ht.ne']
      refine Tendsto.congr' heq.symm ?_
      have h4 : Tendsto (fun t : ℝ ↦ 4 / t ^ 2) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
      have h14 : Tendsto (fun t : ℝ ↦ 1 + 4 / t ^ 2) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add h4
      have hsq : Tendsto (fun t : ℝ ↦ Real.sqrt (1 + 4 / t ^ 2)) atTop (𝓝 1) := by
        simpa [Real.sqrt_one] using h14.sqrt
      have hden : Tendsto (fun t : ℝ ↦ Real.sqrt (1 + 4 / t ^ 2) + 1) atTop (𝓝 2) := by
        simpa [show (1 : ℝ) + 1 = 2 by norm_num] using hsq.add (tendsto_const_nhds (x := (1 : ℝ)))
      have hdiv : Tendsto (fun t : ℝ ↦ 2 * (Real.sqrt (1 + 4 / t ^ 2) + 1)⁻¹) atTop (𝓝 1) := by
        simpa [mul_inv_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0)] using
          (hden.inv₀ (by norm_num)).const_mul 2
      exact hdiv.congr fun t ↦ (div_eq_mul_inv 2 _).symm
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have hsw := ProbabilityTheory.millsRatio_lt_szarekWerner (x := t) (by linarith)
      have hM_pos : 0 < ProbabilityTheory.millsRatio t := ProbabilityTheory.millsRatio_pos t
      have hden_pos : 0 < 3 * t + Real.sqrt (t ^ 2 + 8) := by positivity
      have hinv : (3 * t + Real.sqrt (t ^ 2 + 8)) / 4 < (ProbabilityTheory.millsRatio t)⁻¹ := by
        rw [div_lt_iff₀ (by norm_num), lt_inv_mul_iff₀ hM_pos]
        linarith [(lt_div_iff₀ hden_pos).mp hsw]
      have hrat : Real.sqrt (t ^ 2 + 8) - t = 8 / (Real.sqrt (t ^ 2 + 8) + t) := by
        have hpos : 0 < Real.sqrt (t ^ 2 + 8) + t := by positivity
        rw [eq_div_iff hpos.ne']
        nlinarith [Real.sq_sqrt (show 0 ≤ t ^ 2 + 8 by positivity)]
      have hdiff : 2 / (Real.sqrt (t ^ 2 + 8) + t) < (ProbabilityTheory.millsRatio t)⁻¹ - t := by
        have : (3 * t + Real.sqrt (t ^ 2 + 8)) / 4 - t = (Real.sqrt (t ^ 2 + 8) - t) / 4 := by ring
        have : (Real.sqrt (t ^ 2 + 8) - t) / 4 = 2 / (Real.sqrt (t ^ 2 + 8) + t) := by
          rw [hrat]; ring
        linarith
      have hsub : 2 / (t * (Real.sqrt (t ^ 2 + 8) + t)) <
          (t * ProbabilityTheory.millsRatio t)⁻¹ - 1 := by
        rw [mul_inv, show (t⁻¹ * (ProbabilityTheory.millsRatio t)⁻¹ - 1) =
            ((ProbabilityTheory.millsRatio t)⁻¹ - t) / t by field_simp [ht.ne']]
        rw [show 2 / (t * (Real.sqrt (t ^ 2 + 8) + t)) =
            (2 / (Real.sqrt (t ^ 2 + 8) + t)) / t by
              field_simp [ht.ne', show Real.sqrt (t ^ 2 + 8) + t ≠ 0 by positivity]]
        exact div_lt_div_of_pos_right hdiff ht
      have hmul := mul_lt_mul_of_pos_left hsub (sq_pos_of_pos ht)
      exact (le_of_lt hmul).trans_eq' (by
        field_simp [ht.ne', show Real.sqrt (t ^ 2 + 8) + t ≠ 0 by positivity])
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have hbirn := ProbabilityTheory.two_div_sqrt_add_lt_millsRatio t
      have hM_pos : 0 < ProbabilityTheory.millsRatio t := ProbabilityTheory.millsRatio_pos t
      have hden_pos : 0 < Real.sqrt (t ^ 2 + 4) + t := by positivity
      have hinv : (ProbabilityTheory.millsRatio t)⁻¹ < (Real.sqrt (t ^ 2 + 4) + t) / 2 := by
        rw [inv_lt_iff_one_lt_mul₀' hM_pos]
        have h1 : 2 < ProbabilityTheory.millsRatio t * (Real.sqrt (t ^ 2 + 4) + t) :=
          (div_lt_iff₀ hden_pos).mp hbirn
        linarith
      have hrat : Real.sqrt (t ^ 2 + 4) - t = 4 / (Real.sqrt (t ^ 2 + 4) + t) := by
        rw [eq_div_iff hden_pos.ne']
        nlinarith [Real.sq_sqrt (show 0 ≤ t ^ 2 + 4 by positivity)]
      have hdiff : (ProbabilityTheory.millsRatio t)⁻¹ - t < 2 / (Real.sqrt (t ^ 2 + 4) + t) := by
        have : (Real.sqrt (t ^ 2 + 4) + t) / 2 - t = (Real.sqrt (t ^ 2 + 4) - t) / 2 := by ring
        have : (Real.sqrt (t ^ 2 + 4) - t) / 2 = 2 / (Real.sqrt (t ^ 2 + 4) + t) := by
          rw [hrat]; ring
        linarith
      have hsub : (t * ProbabilityTheory.millsRatio t)⁻¹ - 1 <
          2 / (t * (Real.sqrt (t ^ 2 + 4) + t)) := by
        rw [mul_inv, show (t⁻¹ * (ProbabilityTheory.millsRatio t)⁻¹ - 1) =
            ((ProbabilityTheory.millsRatio t)⁻¹ - t) / t by field_simp [ht.ne'],
          show 2 / (t * (Real.sqrt (t ^ 2 + 4) + t)) =
            (2 / (Real.sqrt (t ^ 2 + 4) + t)) / t by field_simp [ht.ne', hden_pos.ne']]
        exact div_lt_div_of_pos_right hdiff ht
      have hmul := mul_lt_mul_of_pos_left hsub (sq_pos_of_pos ht)
      exact (le_of_lt hmul).trans_eq (by field_simp [ht.ne', hden_pos.ne'])
  refine (hlim_t.comp hx_tendsto).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with σ (hσ : 0 < σ)
  exact (hid σ hσ).symm

/-- Small-noise Lyapunov asymptotics for `μ < 0`, `0 < a`, and arbitrary `b : ℝ`: there exist
`K > 0` and `σ₀ > 0` such that `|hopfLyapunov μ a b σ - μ| ≤ K * σ ^ 2` for all `0 < σ ≤ σ₀`. -/
theorem exists_K_abs_hopfLyapunov_sub_mu_le_of_neg_mu {μ a : ℝ} (b : ℝ)
    (hμ : μ < 0) (ha : 0 < a) :
    ∃ K > 0, ∃ σ₀ > 0, ∀ σ : ℝ, 0 < σ → σ ≤ σ₀ → |hopfLyapunov μ a b σ - μ| ≤ K * σ ^ 2 := by
  have hneg_pos : 0 < -μ := neg_pos.mpr hμ
  have htend := tendsto_integral_sq_radialMeasure_div_sigma_sq_of_neg_mu hμ ha
  have hev : {σ : ℝ | (∫ r : Set.Ioi (0 : ℝ), r.1 ^ 2 ∂(radialMeasure μ a σ)) /
      (σ ^ 2 / (-μ)) < 2} ∈ 𝓝[>] 0 :=
    htend.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2))
  rw [Metric.mem_nhdsWithin_iff] at hev
  obtain ⟨δ, hδ_pos, hδ⟩ := hev
  let C : ℝ := 2 * a + Real.sqrt (a ^ 2 + b ^ 2)
  have hC_pos : 0 < C := by positivity
  refine ⟨2 * C / (-μ), by positivity, δ / 2, half_pos hδ_pos, fun σ hσ hσ_le ↦ ?_⟩
  have hσ_mem : σ ∈ Metric.ball 0 δ ∩ Set.Ioi 0 :=
    ⟨by rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg hσ.le]; linarith, hσ⟩
  have hsq_le : (∫ r : Set.Ioi (0 : ℝ), r.1 ^ 2 ∂(radialMeasure μ a σ)) ≤ 2 * (σ ^ 2 / (-μ)) :=
    (div_le_iff₀ (by positivity)).mp (le_of_lt (hδ hσ_mem))
  have _ : IsProbabilityMeasure (hopfInvariantMeasure μ a b σ) :=
    isProbabilityMeasure_hopfInvariantMeasure hσ (Or.inl ha)
  have hfst : Measure.map Prod.fst (hopfInvariantMeasure μ a b σ) = radialMeasure μ a σ :=
    map_fst_hopfInvariantMeasure hσ (Or.inl ha)
  have hintQ : Integrable (hopfQ μ a b) (hopfInvariantMeasure μ a b σ) :=
    integrable_hopfQ_of_map_fst_eq_radialMeasure μ b hσ (Or.inl ha) hfst
  have hsub_eq : hopfLyapunov μ a b σ - μ =
      ∫ p, (hopfQ μ a b p - μ) ∂(hopfInvariantMeasure μ a b σ) := by
    rw [hopfLyapunov_def, integral_sub hintQ (integrable_const μ), integral_const,
      probReal_univ, one_smul]
  have hrad_int : Integrable (fun p : Set.Ioi (0 : ℝ) × AddCircle Real.pi ↦ C * p.1.1 ^ 2)
      (hopfInvariantMeasure μ a b σ) := by
    have h1 := (integrable_sq_radialMeasure μ ha hσ).const_mul C
    rw [← hfst] at h1
    exact (integrable_map_measure h1.1 measurable_fst.aemeasurable).mp h1
  have hpt : ∀ p : Set.Ioi (0 : ℝ) × AddCircle Real.pi, |hopfQ μ a b p - μ| ≤ C * p.1.1 ^ 2 := by
    intro p; rw [abs_le]
    have hhi := hopfQ_le μ a b p; have hlo := hopfQ_ge μ a b p
    dsimp only [C]; constructor <;> nlinarith [sq_nonneg p.1.1]
  have hpush_sq : (∫ p, p.1.1 ^ 2 ∂(hopfInvariantMeasure μ a b σ)) =
      ∫ r : Set.Ioi (0 : ℝ), r.1 ^ 2 ∂(radialMeasure μ a σ) := by
    rw [← hfst]
    exact (integral_map measurable_fst.aemeasurable
      (f := fun r : Set.Ioi (0 : ℝ) ↦ r.1 ^ 2)
      ((continuous_subtype_val.pow 2).aestronglyMeasurable)).symm
  calc |hopfLyapunov μ a b σ - μ|
      = |∫ p, (hopfQ μ a b p - μ) ∂(hopfInvariantMeasure μ a b σ)| := by rw [hsub_eq]
    _ ≤ ∫ p, |hopfQ μ a b p - μ| ∂(hopfInvariantMeasure μ a b σ) := abs_integral_le_integral_abs
    _ ≤ ∫ p, C * p.1.1 ^ 2 ∂(hopfInvariantMeasure μ a b σ) :=
        integral_mono (hintQ.sub (integrable_const μ)).abs hrad_int hpt
    _ = C * ∫ r : Set.Ioi (0 : ℝ), r.1 ^ 2 ∂(radialMeasure μ a σ) := by
        rw [integral_const_mul, hpush_sq]
    _ ≤ C * (2 * (σ ^ 2 / (-μ))) := mul_le_mul_of_nonneg_left hsq_le hC_pos.le
    _ = (2 * C / (-μ)) * σ ^ 2 := by ring

/-- Counterexample showing `∫ L_r F dν = 0` can fail for functions unbounded near `r = 0`:
for `0 < σ` and `0 < a ∨ a = 0 ∧ μ < 0`, applying the radial diffusion generator `L_r` to
`F(r) = log r` yields `L_r(log r) = μ - a r²`, which is integrable under `radialMeasure μ a σ` yet
has strictly negative integral `-(σ ^ 2 / radialNormConst μ a σ) ≠ 0`. -/
theorem integral_hopfRadialGenerator_log_ne_zero {μ a σ : ℝ} (hσ : 0 < σ)
    (ha : 0 < a ∨ a = 0 ∧ μ < 0) :
    (∫ r : Set.Ioi (0 : ℝ),
      diffusionGenerator (hopfRadialDrift μ a σ) (fun _ ↦ σ ^ 2) Real.log r.1
        ∂(radialMeasure μ a σ)) = -(σ ^ 2 / radialNormConst μ a σ) ∧
    (∫ r : Set.Ioi (0 : ℝ),
      diffusionGenerator (hopfRadialDrift μ a σ) (fun _ ↦ σ ^ 2) Real.log r.1
        ∂(radialMeasure μ a σ)) ≠ 0 := by
  have hgen : ∀ r : Set.Ioi (0 : ℝ),
      diffusionGenerator (hopfRadialDrift μ a σ) (fun _ ↦ σ ^ 2) Real.log r.1 =
        μ - a * r.1 ^ 2 := fun r ↦ by
    have hr : 0 < r.1 := r.2
    have hd1 : deriv Real.log r.1 = r.1⁻¹ := (Real.hasDerivAt_log hr.ne').deriv
    have hd2 : deriv (deriv Real.log) r.1 = -(r.1 ^ 2)⁻¹ := by
      have hev : deriv Real.log =ᶠ[𝓝 r.1] Inv.inv := by
        filter_upwards [isOpen_Ioi.mem_nhds hr] with s (hs : 0 < s)
        exact (Real.hasDerivAt_log hs.ne').deriv
      rw [hev.deriv_eq, (hasDerivAt_inv hr.ne').deriv]
    rw [diffusionGenerator_apply, hd1, hd2, hopfRadialDrift_apply]
    field_simp [hr.ne']; ring
  have hZ_pos : 0 < radialNormConst μ a σ := radialNormConst_pos_of_nonneg_a hσ ha
  have heq_val : (∫ r : Set.Ioi (0 : ℝ),
        diffusionGenerator (hopfRadialDrift μ a σ) (fun _ ↦ σ ^ 2) Real.log r.1
          ∂(radialMeasure μ a σ)) = -(σ ^ 2 / radialNormConst μ a σ) := by
    simp_rw [hgen]
    rw [integral_radialMeasure_eq μ a σ (fun r ↦ μ - a * r ^ 2)]
    let Φ : ℝ → ℝ := fun r ↦
      (σ ^ 2 / radialNormConst μ a σ) *
        Real.exp ((μ / σ ^ 2) * r ^ 2 - (a / (2 * σ ^ 2)) * r ^ 4)
    have hderiv : ∀ r ∈ Set.Ici (0 : ℝ), HasDerivAt Φ
        ((μ - a * r ^ 2) *
          ((2 * r * Real.exp ((μ / σ ^ 2) * r ^ 2 - (a / (2 * σ ^ 2)) * r ^ 4)) /
            radialNormConst μ a σ)) r := fun r _ ↦ by
      have hexp : HasDerivAt (fun s : ℝ ↦ (μ / σ ^ 2) * s ^ 2 - (a / (2 * σ ^ 2)) * s ^ 4)
          ((μ / σ ^ 2) * (2 * r) - (a / (2 * σ ^ 2)) * (4 * r ^ 3)) r := by
        have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * r) r := by
          simpa using hasDerivAt_pow 2 r
        have h4 : HasDerivAt (fun s : ℝ ↦ s ^ 4) (4 * r ^ 3) r := by
          simpa using hasDerivAt_pow 4 r
        exact (h2.const_mul _).sub (h4.const_mul _)
      convert (hexp.exp.const_mul (σ ^ 2 / radialNormConst μ a σ)) using 1
      field_simp [hσ.ne', hZ_pos.ne']; ring
    have hcongr : (∫ r in Set.Ioi (0 : ℝ), (μ - a * r ^ 2) * radialDensity μ a σ r) =
        ∫ r in Set.Ioi (0 : ℝ), (μ - a * r ^ 2) *
          ((2 * r * Real.exp ((μ / σ ^ 2) * r ^ 2 - (a / (2 * σ ^ 2)) * r ^ 4)) /
            radialNormConst μ a σ) :=
      setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ by
        rw [radialDensity_def, radialUnnorm_of_pos μ a σ hr]
    rw [hcongr]
    have hint_f : IntegrableOn (fun r : ℝ ↦ (μ - a * r ^ 2) *
        ((2 * r * Real.exp ((μ / σ ^ 2) * r ^ 2 - (a / (2 * σ ^ 2)) * r ^ 4)) /
          radialNormConst μ a σ)) (Set.Ioi (0 : ℝ)) := by
      have _ : IsProbabilityMeasure (radialMeasure μ a σ) :=
        isProbabilityMeasure_radialMeasure_of_nonneg_a hσ ha
      have h1 : Integrable (fun r : Set.Ioi (0 : ℝ) ↦ μ - a * r.1 ^ 2) (radialMeasure μ a σ) :=
        (integrable_const μ).sub ((integrable_sq_radialMeasure_of_nonneg_a hσ ha).const_mul a)
      have h2 := (integrable_radialMeasure_iff (f := fun r : ℝ ↦ μ - a * r ^ 2)).mp h1
      refine h2.congr_fun (fun r (hr : 0 < r) ↦ ?_) measurableSet_Ioi
      dsimp only [smul_eq_mul]
      rw [radialDensity_def, radialUnnorm_of_pos μ a σ hr]; ring
    have hΦ_top : Tendsto Φ atTop (𝓝 0) := by
      have harg : Tendsto (fun r : ℝ ↦ (μ / σ ^ 2) * r ^ 2 - (a / (2 * σ ^ 2)) * r ^ 4)
          atTop atBot := by
        rcases ha with ha_pos | ⟨rfl, hμ_neg⟩
        · have heq : (fun r : ℝ ↦ (μ / σ ^ 2) * r ^ 2 - (a / (2 * σ ^ 2)) * r ^ 4) =
              fun r ↦ -(r ^ 2 * ((a / (2 * σ ^ 2)) * r ^ 2 - μ / σ ^ 2)) := by ext r; ring
          rw [heq]; refine tendsto_neg_atTop_atBot.comp ?_
          have hp2 : Tendsto (fun r : ℝ ↦ r ^ 2) atTop atTop :=
            tendsto_pow_atTop (by norm_num : 2 ≠ 0)
          exact hp2.atTop_mul_atTop₀
            ((hp2.const_mul_atTop (by positivity)).atTop_add tendsto_const_nhds)
        · have heq : (fun r : ℝ ↦ (μ / σ ^ 2) * r ^ 2 - (0 / (2 * σ ^ 2)) * r ^ 4) =
              fun r ↦ -((-μ / σ ^ 2) * r ^ 2) := by ext r; ring
          rw [heq]; exact tendsto_neg_atTop_atBot.comp
            ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).const_mul_atTop
              (div_pos (neg_pos.mpr hμ_neg) (sq_pos_of_pos hσ)))
      simpa [Φ] using (Real.tendsto_exp_atBot.comp harg).const_mul (σ ^ 2 / radialNormConst μ a σ)
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint_f hΦ_top
    simpa [Φ] using hftc
  exact ⟨heq_val, by rw [heq_val]; exact neg_ne_zero.mpr (div_pos (sq_pos_of_pos hσ) hZ_pos).ne'⟩

/-! ### Multiplicative-noise exponential gauge shift and Appendix B stopped-Lyapunov criterion -/

/-- Exponential gauge shift for linearized tangent trajectories: setting `V t = e^{-μ t} • U t`
gives `(log ‖U t‖) / t = μ + (log ‖V t‖) / t` whenever `t ≠ 0` and `U t ≠ 0`. -/
theorem mul_exp_neg_log_norm_div_eq (μ : ℝ) (U : ℝ → EuclideanSpace ℝ (Fin 2)) {t : ℝ}
    (ht : t ≠ 0) (hU : U t ≠ 0) :
    Real.exp (-μ * t) • U t ≠ 0 ∧
      Real.log ‖U t‖ / t = μ + Real.log ‖Real.exp (-μ * t) • U t‖ / t := by
  set V : EuclideanSpace ℝ (Fin 2) := Real.exp (-μ * t) • U t
  have hV_ne : V ≠ 0 := smul_ne_zero (Real.exp_ne_zero _) hU
  have hUV : U t = Real.exp (μ * t) • V := by
    dsimp only [V]; rw [smul_smul, ← Real.exp_add]; simp
  have hnorm : ‖U t‖ = Real.exp (μ * t) * ‖V‖ := by
    rw [hUV, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
  have hlog : Real.log ‖U t‖ = μ * t + Real.log ‖V‖ := by
    rw [hnorm, Real.log_mul (Real.exp_ne_zero _) (norm_ne_zero_iff.mpr hV_ne), Real.log_exp]
  exact ⟨hV_ne, by rw [hlog, add_div, mul_div_cancel_right₀ μ ht]⟩

/-- Equivalence of top Lyapunov exponent convergence under the exponential gauge transformation
`V t = e^{-μ t} • U t`: if `U t ≠ 0` eventually as `t → ∞`, then `(log ‖U t‖) / t → μ - μ_c` if and
only if `(log ‖e^{-μ t} • U t‖) / t → -μ_c`. -/
theorem tendsto_div_log_norm_iff_exp_gauge (μ μ_c : ℝ) (U : ℝ → EuclideanSpace ℝ (Fin 2))
    (hU : ∀ᶠ t in atTop, U t ≠ 0) :
    Tendsto (fun t ↦ Real.log ‖U t‖ / t) atTop (𝓝 (μ - μ_c)) ↔
      Tendsto (fun t ↦ Real.log ‖Real.exp (-μ * t) • U t‖ / t) atTop (𝓝 (-μ_c)) := by
  have hev : (fun t ↦ Real.log ‖U t‖ / t) =ᶠ[atTop]
      fun t ↦ μ + Real.log ‖Real.exp (-μ * t) • U t‖ / t := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), hU] with t ht hUt
    exact (mul_exp_neg_log_norm_div_eq μ U ht.ne' hUt).2
  constructor
  · intro h
    have h' := (h.congr' hev).sub_const μ
    simpa [sub_eq_add_neg, add_assoc] using h'
  · intro h
    have h' := h.const_add μ
    rw [← sub_eq_add_neg] at h'
    exact h'.congr' hev.symm

/-- Non-compact stopped-Lyapunov generator-adjoint vanishing on `(0, ∞) × AddCircle π` for
`hopfGenerator μ a b σ`: if `(P, X)` preserves a finite measure `m` on `(0, t]` (`t > 0`),
`F, hopfGenerator μ a b σ F ∈ L¹(m)`, and `V > 0` satisfies `hopfGenerator μ a b σ V ≤ k V` and
`|F y| / V y → 0` as `|F y| → ∞` along a non-explosive stopping sequence `δ`, then
`∫ hopfGenerator μ a b σ F dm = 0`. -/
theorem integral_hopfGenerator_eq_zero_of_stopped_lyapunov {Ω : Type*} [MeasurableSpace Ω]
    {μ a b σ k t : ℝ} {P : ProbabilityTheory.Kernel (Set.Ioi (0 : ℝ) × AddCircle Real.pi) Ω}
    [ProbabilityTheory.IsMarkovKernel P]
    {m : Measure (Set.Ioi (0 : ℝ) × AddCircle Real.pi)} [IsFiniteMeasure m]
    {X : ℝ → Ω → Set.Ioi (0 : ℝ) × AddCircle Real.pi}
    {F V : Set.Ioi (0 : ℝ) × AddCircle Real.pi → ℝ}
    {δ : (Set.Ioi (0 : ℝ) × AddCircle Real.pi) → ℕ → Ω → ℝ}
    (ht : 0 < t) (hX_meas : Measurable (Function.uncurry X))
    (hm_inv : ∀ s ∈ Set.Ioc 0 t, (P ∘ₘ m).map (X s) = m)
    (hF_meas : Measurable F) (hF : Integrable F m)
    (hLF : Integrable (hopfGenerator μ a b σ F) m)
    (hV_pos : ∀ y, 0 < V y) (hLV : ∀ y, hopfGenerator μ a b σ V y ≤ k * V y)
    (h_ratio : Tendsto (fun y ↦ |F y| / V y) (Filter.comap (fun y ↦ |F y|) atTop) (𝓝 0))
    (h_stopped : ∀ᵐ x ∂m,
      (∀ n, AEMeasurable (δ x n) (P x)) ∧
      (∀ n, ∫ z, F (X (min t (δ x n z)) z) ∂(P x) - F x =
        ∫ z, (∫ s in Set.Ioc 0 (min t (δ x n z)), hopfGenerator μ a b σ F (X s z)) ∂(P x)) ∧
      (∀ n, Integrable (fun z ↦ V (X (min t (δ x n z)) z)) (P x)) ∧
      (∀ n, Integrable (fun z ↦ Real.exp (-k * min t (δ x n z)) *
        V (X (min t (δ x n z)) z)) (P x)) ∧
      (∀ n, ∫ z, Real.exp (-k * min t (δ x n z)) * V (X (min t (δ x n z)) z) ∂(P x) - V x ≤
        ∫ z, (∫ s in Set.Ioc 0 (min t (δ x n z)),
          Real.exp (-k * s) * (hopfGenerator μ a b σ V (X s z) - k * V (X s z))) ∂(P x)) ∧
      (∀ n, ∀ᵐ z ∂(P x), 0 ≤ δ x n z) ∧
      (∀ᵐ z ∂(P x), Tendsto (fun n ↦ min t (δ x n z)) atTop (𝓝 t)) ∧
      (∀ᵐ z ∂(P x), Tendsto (fun n ↦ F (X (min t (δ x n z)) z)) atTop (𝓝 (F (X t z))))) :
    ∫ p, hopfGenerator μ a b σ F p ∂m = 0 :=
  ProbabilityTheory.integral_eq_zero_of_stopped_supermartingale_lyapunov
    ht hX_meas hm_inv hF_meas hF hLF hV_pos hLV h_ratio h_stopped

/-- Smooth radial Lyapunov profile `V(r) = 1 + (r - 1) * smoothTransition (r - 1)` equal to `1` on
`(-∞, 1]` and `r` on `[2, ∞)`. -/
def hopfAdjointLyapunovV (r : ℝ) : ℝ :=
  1 + (r - 1) * Real.smoothTransition (r - 1)

/-- Projective-polar pullback `(r, ψ) ↦ hopfAdjointLyapunovV r` on `(0, ∞) × AddCircle π`. -/
def hopfAdjointLyapunovVpolar (p : Set.Ioi (0 : ℝ) × AddCircle Real.pi) : ℝ :=
  hopfAdjointLyapunovV p.1.1

/-- Global `C^∞` smoothness of `hopfAdjointLyapunovV`. -/
theorem contDiff_hopfAdjointLyapunovV : ContDiff ℝ ∞ hopfAdjointLyapunovV :=
  contDiff_const.add ((contDiff_id.sub contDiff_const).mul
    (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)))

/-- Global `IsHopfSmooth ∞` regularity of `hopfAdjointLyapunovVpolar`. -/
theorem isHopfSmooth_hopfAdjointLyapunovVpolar : IsHopfSmooth ∞ hopfAdjointLyapunovVpolar :=
  isHopfSmooth_fst_comp contDiff_hopfAdjointLyapunovV.contDiffOn

/-- On `(-∞, 1]`, `hopfAdjointLyapunovV r = 1`. -/
theorem hopfAdjointLyapunovV_of_le_one {r : ℝ} (hr : r ≤ 1) : hopfAdjointLyapunovV r = 1 := by
  rw [hopfAdjointLyapunovV, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero, add_zero]

/-- On `[2, ∞)`, `hopfAdjointLyapunovV r = r`. -/
theorem hopfAdjointLyapunovV_of_two_le {r : ℝ} (hr : 2 ≤ r) : hopfAdjointLyapunovV r = r := by
  rw [hopfAdjointLyapunovV, Real.smoothTransition.one_of_one_le (by linarith), mul_one]; ring

/-- Uniform lower bound `1 ≤ hopfAdjointLyapunovV r` for all `r : ℝ`. -/
theorem one_le_hopfAdjointLyapunovV (r : ℝ) : 1 ≤ hopfAdjointLyapunovV r := by
  by_cases hr : r ≤ 1
  · rw [hopfAdjointLyapunovV_of_le_one hr]
  · push Not at hr
    dsimp only [hopfAdjointLyapunovV]
    linarith [mul_nonneg (sub_nonneg.mpr hr.le) (Real.smoothTransition.nonneg (r - 1))]

/-- Strict positivity `0 < hopfAdjointLyapunovV r` for all `r : ℝ`. -/
theorem hopfAdjointLyapunovV_pos (r : ℝ) : 0 < hopfAdjointLyapunovV r :=
  lt_of_lt_of_le zero_lt_one (one_le_hopfAdjointLyapunovV r)

private lemma hopfAdjointLyapunovV_le_two_add_sq (r : ℝ) :
    hopfAdjointLyapunovV r ≤ 2 + r ^ 2 := by
  by_cases hr : r ≤ 1
  · rw [hopfAdjointLyapunovV_of_le_one hr]; nlinarith [sq_nonneg r]
  · push Not at hr
    have hle : (r - 1) * Real.smoothTransition (r - 1) ≤ r - 1 :=
      mul_le_of_le_one_right (by linarith) (Real.smoothTransition.le_one (r - 1))
    dsimp only [hopfAdjointLyapunovV]
    nlinarith [sq_nonneg (r - 1)]

/-- Integrability of `hopfAdjointLyapunovVpolar` with respect to `hopfInvariantMeasure μ a b σ`
for `0 < σ` and `0 < a ∨ a = 0 ∧ μ < 0`. -/
theorem integrable_hopfAdjointLyapunovVpolar {μ a : ℝ} (b : ℝ) {σ : ℝ}
    (hσ : 0 < σ) (ha : 0 < a ∨ a = 0 ∧ μ < 0) :
    Integrable hopfAdjointLyapunovVpolar (hopfInvariantMeasure μ a b σ) := by
  have hprob : IsProbabilityMeasure (hopfInvariantMeasure μ a b σ) :=
    isProbabilityMeasure_hopfInvariantMeasure hσ ha
  have hfst : Measure.map Prod.fst (hopfInvariantMeasure μ a b σ) = radialMeasure μ a σ :=
    map_fst_hopfInvariantMeasure hσ ha
  have hsq_rad : Integrable (fun r : Set.Ioi (0 : ℝ) ↦ r.1 ^ 2) (radialMeasure μ a σ) :=
    integrable_sq_radialMeasure_of_nonneg_a hσ ha
  have hsq_nu : Integrable (fun p : Set.Ioi (0 : ℝ) × AddCircle Real.pi ↦ p.1.1 ^ 2)
      (hopfInvariantMeasure μ a b σ) := by
    rw [← hfst] at hsq_rad
    exact (integrable_map_measure hsq_rad.1 measurable_fst.aemeasurable).mp hsq_rad
  have hcont : Continuous hopfAdjointLyapunovVpolar :=
    (isHopfSmooth_hopfAdjointLyapunovVpolar.of_le (m := 0) (by simp)).continuous
  refine ((integrable_const (2 : ℝ)).fun_add hsq_nu).mono' hcont.aestronglyMeasurable
    (ae_of_all _ fun p ↦ ?_)
  dsimp only [hopfAdjointLyapunovVpolar]
  rw [Real.norm_of_nonneg (hopfAdjointLyapunovV_pos p.1.1).le]
  exact hopfAdjointLyapunovV_le_two_add_sq p.1.1

/-- Linear generator bound `hopfGenerator μ a b σ hopfAdjointLyapunovVpolar p ≤ k * V(p)` across
`(0, ∞) × AddCircle π` whenever `0 ≤ a`. -/
theorem exists_bound_hopfGenerator_hopfAdjointLyapunovVpolar (μ : ℝ) {a : ℝ} (b σ : ℝ)
    (ha : 0 ≤ a) :
    ∃ k : ℝ, ∀ p : Set.Ioi (0 : ℝ) × AddCircle Real.pi,
      hopfGenerator μ a b σ hopfAdjointLyapunovVpolar p ≤ k * hopfAdjointLyapunovVpolar p := by
  let g : ℝ → ℝ :=
    ProbabilityTheory.diffusionGenerator (hopfRadialDrift μ a σ) (fun _ ↦ σ ^ 2)
      hopfAdjointLyapunovV
  have hd1_cont : Continuous (deriv hopfAdjointLyapunovV) :=
    (contDiff_hopfAdjointLyapunovV.of_le (m := 1) (by simp)).continuous_deriv le_rfl
  have hd2_cont : Continuous (deriv (deriv hopfAdjointLyapunovV)) := by
    have hc2 : ContDiff ℝ 2 hopfAdjointLyapunovV :=
      contDiff_hopfAdjointLyapunovV.of_le (m := 2) (by simp)
    exact (((contDiff_succ_iff_deriv (n := 1)).mp hc2).2.2).continuous_deriv le_rfl
  have hg_cont : ContinuousOn g (Set.Icc 1 2) := by
    have hdr_cont : ContinuousOn (hopfRadialDrift μ a σ) (Set.Icc 1 2) := by
      intro r hr
      have hr_ne : 2 * r ≠ 0 := by linarith [hr.1]
      exact (((continuous_const.mul continuous_id).sub
        (continuous_const.mul (continuous_id.pow 3))).continuousAt.add
        (continuous_const.continuousAt.div
          (continuous_const.mul continuous_id).continuousAt hr_ne)).continuousWithinAt
    exact (hdr_cont.mul hd1_cont.continuousOn).add
      (continuousOn_const.mul hd2_cont.continuousOn)
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont
  let k : ℝ := max B 0 + (|μ| + σ ^ 2 / 2)
  have hk_nn : 0 ≤ k := by positivity
  refine ⟨k, fun p ↦ ?_⟩
  have hgen_eq : hopfGenerator μ a b σ hopfAdjointLyapunovVpolar p = g p.1.1 :=
    hopfGenerator_fst_comp μ a b σ hopfAdjointLyapunovV p
  rw [hgen_eq]
  set r := p.1.1
  have hr_pos : 0 < r := p.1.2
  have hV_ge1 : 1 ≤ hopfAdjointLyapunovV r := one_le_hopfAdjointLyapunovV r
  have hV_nn : 0 ≤ hopfAdjointLyapunovV r := (hopfAdjointLyapunovV_pos r).le
  by_cases hr1 : r < 1
  · have hev : hopfAdjointLyapunovV =ᶠ[𝓝 r] fun _ ↦ 1 := by
      filter_upwards [Iio_mem_nhds hr1] with s (hs : s < 1)
      exact hopfAdjointLyapunovV_of_le_one hs.le
    have hg0 : g r = 0 := by
      dsimp only [g, ProbabilityTheory.diffusionGenerator_apply]
      rw [hev.deriv_eq, hev.deriv.deriv_eq]; simp
    rw [hg0]; exact mul_nonneg hk_nn hV_nn
  · by_cases hr2 : r ≤ 2
    · have hmem : r ∈ Set.Icc (1 : ℝ) 2 := ⟨not_lt.mp hr1, hr2⟩
      have hgle : g r ≤ max B 0 :=
        (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hB r hmem).trans (le_max_left B 0))
      have hk_ge_max : max B 0 ≤ k := by dsimp [k]; linarith [abs_nonneg μ, sq_nonneg σ]
      calc g r ≤ max B 0 := hgle
        _ ≤ max B 0 * hopfAdjointLyapunovV r := le_mul_of_one_le_right (le_max_right B 0) hV_ge1
        _ ≤ k * hopfAdjointLyapunovV r := mul_le_mul_of_nonneg_right hk_ge_max hV_nn
    · push Not at hr2
      have hev : hopfAdjointLyapunovV =ᶠ[𝓝 r] fun s : ℝ ↦ s := by
        filter_upwards [Ioi_mem_nhds hr2] with s (hs : 2 < s)
        exact hopfAdjointLyapunovV_of_two_le hs.le
      have hgid : g r = μ * r - a * r ^ 3 + σ ^ 2 / (2 * r) := by
        dsimp only [g, ProbabilityTheory.diffusionGenerator_apply]
        rw [hev.deriv_eq, hev.deriv.deriv_eq, deriv_id'', deriv_const, hopfRadialDrift_apply]
        ring
      have hVr : hopfAdjointLyapunovVpolar p = r := hopfAdjointLyapunovV_of_two_le hr2.le
      have hr_sq : 1 ≤ r * r := by nlinarith [hr2]
      have hinv : σ ^ 2 / (2 * r) ≤ (σ ^ 2 / 2) * r := by
        rw [div_le_iff₀ (by positivity)]
        linarith [mul_le_mul_of_nonneg_right hr_sq (sq_nonneg σ)]
      have har3 : 0 ≤ a * r ^ 3 := by positivity
      have hmu_r : μ * r ≤ |μ| * r := mul_le_mul_of_nonneg_right (le_abs_self μ) hr_pos.le
      rw [hgid, hVr]
      have hk_ge : |μ| + σ ^ 2 / 2 ≤ k := by dsimp [k]; linarith [le_max_right B 0]
      nlinarith

end Papers.arxiv_2312_03962

end
