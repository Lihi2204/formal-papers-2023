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

public import Papers.arxiv_2312_03962.HopfGenerator
public import Papers.arxiv_2312_03962.RescaledShearAlgebra

import PaperLib.Probability.Diffusion.NoncompactAdjoint
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Polar–Riccati First-Step Adjoint Method for the Stochastic Hopf Bifurcation

This module bridges the Riccati–tangent and rescaled-shear algebraic engine of
`Papers.«arxiv-2312.03962».RiccatiAlgebra` with the projective-polar diffusion generator
`Papers.«arxiv-2312.03962».hopfGenerator` and invariant measure predicate
`Papers.«arxiv-2312.03962».IsHopfInvariantProbMeasure` of
`Papers.«arxiv-2312.03962».HopfGenerator` on `(0, ∞) × AddCircle π`, establishing the first-step
polar–Riccati adjoint reduction of Baxendale (`arXiv:2312.03962`, Section 6.2):

1. **Smooth polar–Riccati first adjoint function and pointwise bound (Section 6.2)**:
   `Papers.«arxiv-2312.03962».hopfAdjointFpolar` , `Papers.«arxiv-2312.03962».hopfShearPhiPolar` ,
   `Papers.«arxiv-2312.03962».hopfShearWeightPolar` ,
   and `Papers.«arxiv-2312.03962».imkellerPhiPolar` extend `F(r, tan ψ)` , `Φ(tan ψ / A(r))` ,
   `1 / (1 + w²)` , and
   `Φ_ζ(tan ψ / A(r))` smoothly across the Riccati coordinate pole `ψ = π / 2`, extending the
   pointwise error estimate (`\ref{prop QLF}`) everywhere on `(0, ∞) × AddCircle π`.
2. **Non-compact generator-adjoint vanishing and first-step reduction (`\ref{cor QLF}` / `\ref{cor
   lam}`)**: `Papers.«arxiv-2312.03962».integral_hopfGenerator_hopfAdjointFpolar_eq_zero` proves
   `∫ L F dν = 0` via
   the cutoff-commutator identity with double-ended smooth radial cutoffs, yielding
   `Papers.«arxiv-2312.03962».abs_integral_hopfQ_sub_shearPhi_add_weight_le`.

## Main declarations

* `Papers.«arxiv-2312.03962».addCircle_pi_rel_cos_sin` ,
  `Papers.«arxiv-2312.03962».sq_mul_cos_add_sin_pos` ,
  `Papers.«arxiv-2312.03962».integrable_fst_of_map_fst` ,
  `Papers.«arxiv-2312.03962».integral_fst_of_map_fst` ,
  `Papers.«arxiv-2312.03962».contDiffOn_hopfScaleA_cos_sin` ,
  `Papers.«arxiv-2312.03962».hopf_le_zero_of_cos_ne_zero`,
  `Papers.«arxiv-2312.03962».integral_rpow_two_thirds_le_one_add_sq`,
  `Papers.«arxiv-2312.03962».hasCompactSupport_of_fst_subset_Icc` : reusable projective-polar
  trigonometry,
  radial-marginal integration, density-away-from-pole extension, and compact-support helpers.
* `Papers.«arxiv-2312.03962».hopfAdjointFpolar` , `Papers.«arxiv-2312.03962».hopfShearPhiPolar` ,
  `Papers.«arxiv-2312.03962».hopfShearWeightPolar` ,
  `Papers.«arxiv-2312.03962».imkellerPhiPolar`,
  `Papers.«arxiv-2312.03962».abs_hopfQ_sub_hopfGenerator_hopfAdjointFpolar_le_abs`,
  `Papers.«arxiv-2312.03962».abs_hopfQ_sub_hopfGenerator_hopfAdjointFpolar_le`.
* `Papers.«arxiv-2312.03962».integral_hopfGenerator_hopfAdjointFpolar_eq_zero`,
  `Papers.«arxiv-2312.03962».integral_hopfGenerator_hopfAdjointFpolar_eq_zero_of_map_fst`,
  `Papers.«arxiv-2312.03962».integrable_rpow_two_thirds_mul_hopfShearPhiPolar_of_map_fst`,
  `Papers.«arxiv-2312.03962».integrable_sq_mul_hopfShearWeightPolar_of_map_fst`,
  `Papers.«arxiv-2312.03962».abs_integral_hopfQ_sub_shearPhi_add_weight_le`.

## Source correspondence

* Section `\ref{sec first adj}`, `\eqref{F}`, Proposition `\ref{prop QLF}` (Proposition 6.1) ↔
  `Papers.«arxiv-2312.03962».hopfAdjointFpolar` ,
  `Papers.«arxiv-2312.03962».abs_hopfQ_sub_hopfGenerator_hopfAdjointFpolar_le` .
* Corollary `\ref{cor QLF}` (Corollary 6.1), Corollary `\ref{cor lam}` (Corollary 6.2,
  `\eqref{lam est2}` ) ↔
  `Papers.«arxiv-2312.03962».integral_hopfGenerator_hopfAdjointFpolar_eq_zero_of_map_fst` ,
  `Papers.«arxiv-2312.03962».abs_integral_hopfQ_sub_shearPhi_add_weight_le`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ContDiff ENNReal

namespace Papers.arxiv_2312_03962

/-! ### Part 1: Polar–Riccati first adjoint function and all-angle shear observables -/

private lemma neg_one_zpow_sq (k : ℤ) : ((-1 : ℝ) ^ k) ^ 2 = 1 := by
  rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]; simp

/-- Joint `(-1)^k` sign transformation of `cos` and `sin` across `AddSubgroup.zmultiples π`. -/
theorem addCircle_pi_rel_cos_sin {θ₁ θ₂ : ℝ}
    (hrel : QuotientAddGroup.leftRel (AddSubgroup.zmultiples Real.pi) θ₁ θ₂) :
    ∃ k : ℤ, Real.cos θ₂ = (-1 : ℝ) ^ k * Real.cos θ₁ ∧
      Real.sin θ₂ = (-1 : ℝ) ^ k * Real.sin θ₁ := by
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.leftRel_apply.mp hrel)
  have hθ₂ : θ₂ = θ₁ + k * Real.pi := by
    linarith [show (k : ℝ) * Real.pi = -θ₁ + θ₂ by simpa [zsmul_eq_mul] using hk]
  exact ⟨k, hθ₂ ▸ Real.cos_add_int_mul_pi θ₁ k, hθ₂ ▸ Real.sin_add_int_mul_pi θ₁ k⟩

/-- Strict positivity `0 < (A cos θ)² + sin² θ` for `0 < A` and all `θ : ℝ`. -/
theorem sq_mul_cos_add_sin_pos {A : ℝ} (hA : 0 < A) (θ : ℝ) :
    0 < (A * Real.cos θ) ^ 2 + Real.sin θ ^ 2 := by
  by_cases hc : Real.cos θ = 0
  · have hs : Real.sin θ ^ 2 = 1 := by nlinarith [Real.sin_sq_add_cos_sq θ]
    rw [hs]; positivity
  · have : 0 < (A * Real.cos θ) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero hA.ne' hc)
    positivity

/-- Pullback integrability of `p ↦ f p.1` from `Measure.map Prod.fst ν = m`. -/
theorem integrable_fst_of_map_fst {ν : Measure (Set.Ioi (0 : ℝ) × AddCircle Real.pi)}
    {m : Measure (Set.Ioi (0 : ℝ))} (hfst : Measure.map Prod.fst ν = m)
    {f : Set.Ioi (0 : ℝ) → ℝ} (hf : Integrable f m) :
    Integrable (fun p : Set.Ioi (0 : ℝ) × AddCircle Real.pi ↦ f p.1) ν := by
  rw [← hfst] at hf; exact (integrable_map_measure hf.1 measurable_fst.aemeasurable).mp hf

/-- Reduction of `∫ p, f p.1 ∂ν` to the radial marginal `m` when `Measure.map Prod.fst ν = m`. -/
theorem integral_fst_of_map_fst {ν : Measure (Set.Ioi (0 : ℝ) × AddCircle Real.pi)}
    {m : Measure (Set.Ioi (0 : ℝ))} (hfst : Measure.map Prod.fst ν = m)
    {f : Set.Ioi (0 : ℝ) → ℝ} (hf : Integrable f m) :
    (∫ p : Set.Ioi (0 : ℝ) × AddCircle Real.pi, f p.1 ∂ν) =
      ∫ r : Set.Ioi (0 : ℝ), f r ∂m := by
  rw [← hfst] at hf ⊢; exact (integral_map measurable_fst.aemeasurable hf.1).symm

/-- Smoothness (`C^∞`) of `(r, θ) ↦ hopfScaleA b σ r * cos θ` and `(r, θ) ↦ sin θ` on
`(0, ∞) × ℝ`. -/
theorem contDiffOn_hopfScaleA_cos_sin (b σ : ℝ) :
    ContDiffOn ℝ ∞ (fun q : ℝ × ℝ ↦ hopfScaleA b σ q.1 * Real.cos q.2) (Set.Ioi 0 ×ˢ Set.univ) ∧
      ContDiffOn ℝ ∞ (fun q : ℝ × ℝ ↦ Real.sin q.2) (Set.Ioi 0 ×ˢ Set.univ) :=
  ⟨((contDiffOn_hopfScaleA b σ).comp
        (contDiffOn_fst : ContDiffOn ℝ ∞ Prod.fst (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ)))
        fun _q hq ↦ hq.1).mul
      (Real.contDiff_cos.comp_contDiffOn contDiffOn_snd),
    Real.contDiff_sin.comp_contDiffOn contDiffOn_snd⟩

/-- Well-definedness of `hopfAdjointFpolar` under `π`-periodicity of `cos²`. -/
theorem hopfAdjointFpolar_wellDefined (b σ r : ℝ) :
    ∀ θ₁ θ₂ : ℝ, QuotientAddGroup.leftRel (AddSubgroup.zmultiples Real.pi) θ₁ θ₂ →
      -(1 / 2) * Real.log (1 + hopfScaleA b σ r ^ 2 * Real.cos θ₁ ^ 2) =
        -(1 / 2) * Real.log (1 + hopfScaleA b σ r ^ 2 * Real.cos θ₂ ^ 2) := by
  intro θ₁ θ₂ hrel; obtain ⟨k, hcos, _⟩ := addCircle_pi_rel_cos_sin hrel
  rw [hcos, mul_pow, neg_one_zpow_sq k, one_mul]

/-- Smooth polar form `F(r, ψ) = -(1 / 2) log (1 + A(r)² cos² ψ)` of the first Riccati adjoint
function on `(0, ∞) × AddCircle π`. -/
def hopfAdjointFpolar (b σ : ℝ) (p : Set.Ioi (0 : ℝ) × AddCircle Real.pi) : ℝ :=
  Quotient.liftOn' p.2
    (fun θ ↦ -(1 / 2) * Real.log (1 + hopfScaleA b σ p.1.1 ^ 2 * Real.cos θ ^ 2))
    (fun _ _ hrel ↦ hopfAdjointFpolar_wellDefined b σ p.1.1 _ _ hrel)

/-- Definitional expansion of `hopfAdjointFpolar`. -/
theorem hopfAdjointFpolar_def (b σ : ℝ) (p : Set.Ioi (0 : ℝ) × AddCircle Real.pi) :
    hopfAdjointFpolar b σ p = Quotient.liftOn' p.2
      (fun θ ↦ -(1 / 2) * Real.log (1 + hopfScaleA b σ p.1.1 ^ 2 * Real.cos θ ^ 2))
      (fun _ _ hrel ↦ hopfAdjointFpolar_wellDefined b σ p.1.1 _ _ hrel) := rfl

/-- Evaluation of `hopfAdjointFpolar` at `(r, (θ : AddCircle π))`. -/
@[simp, grind =]
theorem hopfAdjointFpolar_mk (b σ : ℝ) (r : Set.Ioi (0 : ℝ)) (θ : ℝ) :
    hopfAdjointFpolar b σ (r, (θ : AddCircle Real.pi)) =
      -(1 / 2) * Real.log (1 + hopfScaleA b σ r.1 ^ 2 * Real.cos θ ^ 2) := rfl

/-- Nonpositivity `hopfAdjointFpolar b σ p ≤ 0`. -/
theorem hopfAdjointFpolar_nonpos (b σ : ℝ) (p : Set.Ioi (0 : ℝ) × AddCircle Real.pi) :
    hopfAdjointFpolar b σ p ≤ 0 := by
  obtain ⟨r, ψ⟩ := p; induction ψ using Quotient.inductionOn' with
  | h θ =>
    change -(1 / 2) * Real.log (1 + hopfScaleA b σ r.1 ^ 2 * Real.cos θ ^ 2) ≤ 0
    have hlog := Real.log_nonneg (show 1 ≤ 1 + hopfScaleA b σ r.1 ^ 2 * Real.cos θ ^ 2 by
      linarith [mul_nonneg (sq_nonneg (hopfScaleA b σ r.1)) (sq_nonneg (Real.cos θ))])
    linarith

/-- Logarithmic bound `|hopfAdjointFpolar b σ p| ≤ (1 / 2) log (1 + A(r)²)` everywhere. -/
theorem abs_hopfAdjointFpolar_le_log (b σ : ℝ) (p : Set.Ioi (0 : ℝ) × AddCircle Real.pi) :
    |hopfAdjointFpolar b σ p| ≤ (1 / 2) * Real.log (1 + hopfScaleA b σ p.1.1 ^ 2) := by
  obtain ⟨r, ψ⟩ := p; induction ψ using Quotient.inductionOn' with
  | h θ =>
    change |-(1 / 2) * Real.log (1 + hopfScaleA b σ r.1 ^ 2 * Real.cos θ ^ 2)| ≤
      (1 / 2) * Real.log (1 + hopfScaleA b σ r.1 ^ 2)
    have hcos_le : Real.cos θ ^ 2 ≤ 1 := Real.cos_sq_le_one θ
    have hle : 1 + hopfScaleA b σ r.1 ^ 2 * Real.cos θ ^ 2 ≤ 1 + hopfScaleA b σ r.1 ^ 2 := by
      nlinarith [sq_nonneg (hopfScaleA b σ r.1)]
    have hlog := Real.log_le_log (by positivity) hle
    have hlog_nn : 0 ≤ Real.log (1 + hopfScaleA b σ r.1 ^ 2 * Real.cos θ ^ 2) :=
      Real.log_nonneg (by linarith [sq_nonneg (hopfScaleA b σ r.1 * Real.cos θ)])
    rw [abs_of_nonpos (by linarith)]; linarith

/-- Explicit radial bound `|hopfAdjointFpolar b σ p| ≤ (1 / 2) log (1 + (2 b / σ²)^{2/3} r^{8/3})`
for `0 ≤ b`. -/
theorem abs_hopfAdjointFpolar_le {b : ℝ} (hb : 0 ≤ b) (σ : ℝ)
    (p : Set.Ioi (0 : ℝ) × AddCircle Real.pi) :
    |hopfAdjointFpolar b σ p| ≤
      (1 / 2) * Real.log (1 + (2 * b / σ ^ 2) ^ ((2 : ℝ) / 3) * p.1.1 ^ ((8 : ℝ) / 3)) := by
  refine (abs_hopfAdjointFpolar_le_log b σ p).trans_eq ?_
  rw [hopfScaleA_eq_mul_rpow hb σ p.1.2.le, mul_pow,
    ← Real.rpow_natCast ((2 * b / σ ^ 2) ^ ((1 : ℝ) / 3)) 2, ← Real.rpow_mul (by positivity),
    ← Real.rpow_natCast (p.1.1 ^ ((4 : ℝ) / 3)) 2, ← Real.rpow_mul p.1.2.le]
  norm_num

/-- Smoothness (`IsHopfSmooth ∞`) of `hopfAdjointFpolar b σ` on `(0, ∞) × AddCircle π`. -/
theorem isHopfSmooth_hopfAdjointFpolar (b σ : ℝ) : IsHopfSmooth ∞ (hopfAdjointFpolar b σ) := by
  have hu := (contDiffOn_hopfScaleA_cos_sin b σ).1
  have hsmooth : ContDiffOn ℝ ∞
      (fun q : ℝ × ℝ ↦ -(1 / 2) * Real.log (1 + (hopfScaleA b σ q.1 * Real.cos q.2) ^ 2))
      (Set.Ioi 0 ×ˢ Set.univ) :=
    contDiffOn_const.mul ((contDiffOn_const.add (hu.pow 2)).log fun _ _ ↦ by positivity)
  exact hsmooth.congr fun q hq ↦ by
    have hr : 0 < q.1 := hq.1
    rw [dite_eq_left_of_eq_true (eq_true hr), hopfAdjointFpolar_mk]; ring_nf

/-- Agreement `hopfAdjointFpolar b σ (⟨r, hr⟩, θ) = hopfAdjointFz b σ r (tan θ)` when `cos θ ≠ 0`.
-/
theorem hopfAdjointFpolar_mk_eq_hopfAdjointFz (b σ : ℝ) {r θ : ℝ} (hr : 0 < r)
    (hθ : Real.cos θ ≠ 0) :
    hopfAdjointFpolar b σ (⟨r, hr⟩, (θ : AddCircle Real.pi)) = hopfAdjointFz b σ r (Real.tan θ) :=
      by
  rw [hopfAdjointFpolar_mk, hopfAdjointFz_def, hopfAdjointFzConst_tan _ hθ]

/-- Agreement `hopfGenerator μ a b σ (hopfAdjointFpolar b σ) (⟨r, hr⟩, θ) = hopfLrz ...` when
`cos θ ≠ 0`. -/
theorem hopfGenerator_hopfAdjointFpolar_mk_eq (μ a b σ : ℝ) {r θ : ℝ} (hr : 0 < r)
    (hθ : Real.cos θ ≠ 0) :
    hopfGenerator μ a b σ (hopfAdjointFpolar b σ) (⟨r, hr⟩, (θ : AddCircle Real.pi)) =
      hopfLrz μ a b σ (hopfAdjointFz b σ) r (Real.tan θ) := by
  have hFr_ev : (fun r' : ℝ ↦ if hr' : 0 < r' then
      hopfAdjointFpolar b σ (⟨r', hr'⟩, (θ : AddCircle Real.pi)) else 0) =ᶠ[𝓝 r]
      fun r' ↦ hopfAdjointFz b σ r' (Real.tan θ) := by
    filter_upwards [isOpen_Ioi.mem_nhds hr] with r' (hr' : 0 < r')
    rw [dite_eq_left_of_eq_true (eq_true hr'), hopfAdjointFpolar_mk_eq_hopfAdjointFz b σ hr' hθ]
  have hFθ_ev : (fun θ' : ℝ ↦ hopfAdjointFpolar b σ (⟨r, hr⟩, (θ' : AddCircle Real.pi))) =ᶠ[𝓝 θ]
      fun θ' ↦ hopfAdjointFz b σ r (Real.tan θ') := by
    filter_upwards [(isOpen_ne.preimage Real.continuous_cos).mem_nhds hθ] with θ' hθ'
    exact hopfAdjointFpolar_mk_eq_hopfAdjointFz b σ hr hθ'
  have hF_cd : ContDiffAt ℝ 2 (Function.uncurry (hopfAdjointFz b σ)) (r, Real.tan θ) :=
    ((contDiffOn_hopfAdjointFz b σ).contDiffAt
      ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨show r ∈ Set.Ioi 0 from hr,
          trivial⟩)).of_le (by simp)
  rw [hopfGenerator_apply, hopfGenR_apply, hopfGenPsi_apply, hopfRadialDrift_apply, hopfPsiDrift_mk,
    partialR_def, partialRR_eq_deriv_deriv, partialPsi_mk, partialPsiPsi_mk,
    hFr_ev.deriv_eq, hFr_ev.deriv.deriv_eq, hFθ_ev.deriv_eq, hFθ_ev.deriv.deriv_eq]
  simpa using hopfLrz_eq_polar_tan μ a b σ r hθ hF_cd

/-- Well-definedness of `hopfShearPhiPolar` modulo `π`. -/
theorem hopfShearPhiPolar_wellDefined (b σ r : ℝ) :
    ∀ θ₁ θ₂ : ℝ, QuotientAddGroup.leftRel (AddSubgroup.zmultiples Real.pi) θ₁ θ₂ →
      (let A := hopfScaleA b σ r; let u := A * Real.cos θ₁; let v := Real.sin θ₁
       (u * v) / (u ^ 2 + v ^ 2) - (v ^ 2 * (u ^ 2 - v ^ 2)) / (2 * (u ^ 2 + v ^ 2) ^ 2)) =
      (let A := hopfScaleA b σ r; let u := A * Real.cos θ₂; let v := Real.sin θ₂
       (u * v) / (u ^ 2 + v ^ 2) - (v ^ 2 * (u ^ 2 - v ^ 2)) / (2 * (u ^ 2 + v ^ 2) ^ 2)) := by
  intro θ₁ θ₂ hrel; obtain ⟨k, hcos, hsin⟩ := addCircle_pi_rel_cos_sin hrel
  have hk2 := neg_one_zpow_sq k
  dsimp only
  rw [show (hopfScaleA b σ r * Real.cos θ₂) ^ 2 = (hopfScaleA b σ r * Real.cos θ₁) ^ 2 by
      rw [hcos]; linear_combination (hopfScaleA b σ r * Real.cos θ₁) ^ 2 * hk2,
    show Real.sin θ₂ ^ 2 = Real.sin θ₁ ^ 2 by rw [hsin]; linear_combination Real.sin θ₁ ^ 2 * hk2,
    show (hopfScaleA b σ r * Real.cos θ₂) * Real.sin θ₂ =
      (hopfScaleA b σ r * Real.cos θ₁) * Real.sin θ₁ by
      rw [hcos, hsin]; linear_combination (hopfScaleA b σ r * Real.cos θ₁ * Real.sin θ₁) * hk2]

/-- Smooth all-angle pullback of `shearPhi (tan ψ / A(r))` onto `(0, ∞) × AddCircle π`. -/
def hopfShearPhiPolar (b σ : ℝ) (p : Set.Ioi (0 : ℝ) × AddCircle Real.pi) : ℝ :=
  Quotient.liftOn' p.2
    (fun θ ↦ let A := hopfScaleA b σ p.1.1; let u := A * Real.cos θ; let v := Real.sin θ
      (u * v) / (u ^ 2 + v ^ 2) - (v ^ 2 * (u ^ 2 - v ^ 2)) / (2 * (u ^ 2 + v ^ 2) ^ 2))
    (fun _ _ hrel ↦ hopfShearPhiPolar_wellDefined b σ p.1.1 _ _ hrel)

/-- Definitional expansion of `hopfShearPhiPolar`. -/
theorem hopfShearPhiPolar_def (b σ : ℝ) (p : Set.Ioi (0 : ℝ) × AddCircle Real.pi) :
    hopfShearPhiPolar b σ p = Quotient.liftOn' p.2
      (fun θ ↦ let A := hopfScaleA b σ p.1.1; let u := A * Real.cos θ; let v := Real.sin θ
        (u * v) / (u ^ 2 + v ^ 2) - (v ^ 2 * (u ^ 2 - v ^ 2)) / (2 * (u ^ 2 + v ^ 2) ^ 2))
      (fun _ _ hrel ↦ hopfShearPhiPolar_wellDefined b σ p.1.1 _ _ hrel) := rfl

/-- Evaluation of `hopfShearPhiPolar` at `(r, (θ : AddCircle π))`. -/
@[simp, grind =]
theorem hopfShearPhiPolar_mk (b σ : ℝ) (r : Set.Ioi (0 : ℝ)) (θ : ℝ) :
    hopfShearPhiPolar b σ (r, (θ : AddCircle Real.pi)) =
      let A := hopfScaleA b σ r.1; let u := A * Real.cos θ; let v := Real.sin θ
      (u * v) / (u ^ 2 + v ^ 2) - (v ^ 2 * (u ^ 2 - v ^ 2)) / (2 * (u ^ 2 + v ^ 2) ^ 2) := rfl

/-- Uniform bound `|hopfShearPhiPolar b σ p| ≤ 1` everywhere on `(0, ∞) × AddCircle π`. -/
theorem abs_hopfShearPhiPolar_le_one (b σ : ℝ) (p : Set.Ioi (0 : ℝ) × AddCircle Real.pi) :
    |hopfShearPhiPolar b σ p| ≤ 1 := by
  obtain ⟨r, ψ⟩ := p; induction ψ using Quotient.inductionOn' with
  | h θ =>
    change |let A := hopfScaleA b σ r.1; let u := A * Real.cos θ; let v := Real.sin θ
      (u * v) / (u ^ 2 + v ^ 2) - (v ^ 2 * (u ^ 2 - v ^ 2)) / (2 * (u ^ 2 + v ^ 2) ^ 2)| ≤ 1
    dsimp only; set u := hopfScaleA b σ r.1 * Real.cos θ; set v := Real.sin θ; set d :=
      u ^ 2 + v ^ 2
    by_cases hd : d = 0
    · have hu : u = 0 := by nlinarith [sq_nonneg u, sq_nonneg v]
      have hv : v = 0 := by nlinarith [sq_nonneg u, sq_nonneg v]
      simp [hu, hv]
    · have hd_pos : 0 < d := lt_of_le_of_ne (by positivity) (Ne.symm hd)
      have h1 : |u * v / d| ≤ 1 / 2 := by
        rw [abs_div, abs_of_pos hd_pos, div_le_iff₀ hd_pos]
        nlinarith [sq_nonneg (|u| - |v|), sq_abs u, sq_abs v, abs_mul u v]
      have h2 : |v ^ 2 * (u ^ 2 - v ^ 2) / (2 * d ^ 2)| ≤ 1 / 2 := by
        have hd2_pos : 0 < 2 * d ^ 2 := mul_pos zero_lt_two (sq_pos_of_pos hd_pos)
        rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg v), abs_of_pos hd2_pos]
        have hdiff : |u ^ 2 - v ^ 2| ≤ d := (abs_sub _ _).trans_eq (by
          rw [abs_of_nonneg (sq_nonneg u), abs_of_nonneg (sq_nonneg v)])
        have hv2 : v ^ 2 ≤ d := by dsimp [d]; linarith [sq_nonneg u]
        calc v ^ 2 * |u ^ 2 - v ^ 2| / (2 * d ^ 2)
            ≤ (d * d) / (2 * d ^ 2) :=
              div_le_div_of_nonneg_right (mul_le_mul hv2 hdiff (abs_nonneg _) hd_pos.le) hd2_pos.le
          _ = 1 / 2 := by field_simp [hd_pos.ne']
      exact (abs_sub _ _).trans (by linarith)

/-- Agreement `hopfShearPhiPolar b σ (⟨r, hr⟩, θ) = shearPhi (tan θ / A(r))` when `cos θ ≠ 0`. -/
theorem hopfShearPhiPolar_mk_of_cos_ne_zero {b σ r θ : ℝ} (hb : 0 < b) (hσ : 0 < σ)
    (hr : 0 < r) (hθ : Real.cos θ ≠ 0) :
    hopfShearPhiPolar b σ (⟨r, hr⟩, (θ : AddCircle Real.pi)) =
      shearPhi (Real.tan θ / hopfScaleA b σ r) := by
  rw [hopfShearPhiPolar_mk, shearPhi_apply, Real.tan_eq_sin_div_cos]
  set A := hopfScaleA b σ r
  have hA : A ≠ 0 := (hopfScaleA_pos hb hσ hr).ne'
  have hden : (A * Real.cos θ) ^ 2 + Real.sin θ ^ 2 ≠ 0 :=
    (sq_mul_cos_add_sin_pos (hopfScaleA_pos hb hσ hr) θ).ne'
  have hden2 : 1 + (Real.sin θ / Real.cos θ / A) ^ 2 ≠ 0 := by positivity
  field_simp [hA, hθ, hden, hden2]

/-- Smoothness (`IsHopfSmooth ∞`) of `hopfShearPhiPolar b σ` for `0 < b`, `0 < σ`. -/
theorem isHopfSmooth_hopfShearPhiPolar {b σ : ℝ} (hb : 0 < b) (hσ : 0 < σ) :
    IsHopfSmooth ∞ (hopfShearPhiPolar b σ) := by
  obtain ⟨hu, hsin⟩ := contDiffOn_hopfScaleA_cos_sin b σ
  have hden := (hu.pow 2).add (hsin.pow 2)
  have hden_ne : ∀ q ∈ Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ),
      (hopfScaleA b σ q.1 * Real.cos q.2) ^ 2 + Real.sin q.2 ^ 2 ≠ 0 := fun q hq ↦
    (sq_mul_cos_add_sin_pos (hopfScaleA_pos hb hσ hq.1) q.2).ne'
  have ht1 := (hu.mul hsin).div hden hden_ne
  have ht2 := ((hsin.pow 2).mul ((hu.pow 2).sub (hsin.pow 2))).div
    (contDiffOn_const.mul (hden.pow 2)) fun q hq ↦
      mul_ne_zero two_ne_zero (pow_ne_zero 2 (hden_ne q hq))
  exact (ht1.sub ht2).congr fun q hq ↦ by
    have hr : 0 < q.1 := hq.1; simp [dite_eq_left_of_eq_true (eq_true hr), hopfShearPhiPolar_mk]

/-- Continuity of `hopfShearPhiPolar` on `(0, ∞) × AddCircle π` (`0 < b`, `0 < σ`). -/
@[continuity, fun_prop]
theorem continuous_hopfShearPhiPolar {b σ : ℝ} (hb : 0 < b) (hσ : 0 < σ) :
    Continuous (hopfShearPhiPolar b σ) := (isHopfSmooth_hopfShearPhiPolar hb hσ).continuous

/-- Well-definedness of `hopfShearWeightPolar` modulo `π`. -/
theorem hopfShearWeightPolar_wellDefined (b σ r : ℝ) :
    ∀ θ₁ θ₂ : ℝ, QuotientAddGroup.leftRel (AddSubgroup.zmultiples Real.pi) θ₁ θ₂ →
      (hopfScaleA b σ r * Real.cos θ₁) ^ 2 /
        ((hopfScaleA b σ r * Real.cos θ₁) ^ 2 + Real.sin θ₁ ^ 2) =
      (hopfScaleA b σ r * Real.cos θ₂) ^ 2 /
        ((hopfScaleA b σ r * Real.cos θ₂) ^ 2 + Real.sin θ₂ ^ 2) := by
  intro θ₁ θ₂ hrel; obtain ⟨k, hcos, hsin⟩ := addCircle_pi_rel_cos_sin hrel
  have hk2 := neg_one_zpow_sq k
  rw [show (hopfScaleA b σ r * Real.cos θ₂) ^ 2 = (hopfScaleA b σ r * Real.cos θ₁) ^ 2 by
      rw [hcos]; linear_combination (hopfScaleA b σ r * Real.cos θ₁) ^ 2 * hk2,
    show Real.sin θ₂ ^ 2 = Real.sin θ₁ ^ 2 by rw [hsin]; linear_combination Real.sin θ₁ ^ 2 * hk2]

/-- Smooth all-angle pullback of `1 / (1 + (tan ψ / A(r))²)` onto `(0, ∞) × AddCircle π`. -/
def hopfShearWeightPolar (b σ : ℝ) (p : Set.Ioi (0 : ℝ) × AddCircle Real.pi) : ℝ :=
  Quotient.liftOn' p.2
    (fun θ ↦ (hopfScaleA b σ p.1.1 * Real.cos θ) ^ 2 /
      ((hopfScaleA b σ p.1.1 * Real.cos θ) ^ 2 + Real.sin θ ^ 2))
    (fun _ _ hrel ↦ hopfShearWeightPolar_wellDefined b σ p.1.1 _ _ hrel)

/-- Definitional expansion of `hopfShearWeightPolar`. -/
theorem hopfShearWeightPolar_def (b σ : ℝ) (p : Set.Ioi (0 : ℝ) × AddCircle Real.pi) :
    hopfShearWeightPolar b σ p = Quotient.liftOn' p.2
      (fun θ ↦ (hopfScaleA b σ p.1.1 * Real.cos θ) ^ 2 /
        ((hopfScaleA b σ p.1.1 * Real.cos θ) ^ 2 + Real.sin θ ^ 2))
      (fun _ _ hrel ↦ hopfShearWeightPolar_wellDefined b σ p.1.1 _ _ hrel) := rfl

/-- Evaluation of `hopfShearWeightPolar` at `(r, (θ : AddCircle π))`. -/
@[simp, grind =]
theorem hopfShearWeightPolar_mk (b σ : ℝ) (r : Set.Ioi (0 : ℝ)) (θ : ℝ) :
    hopfShearWeightPolar b σ (r, (θ : AddCircle Real.pi)) =
      (hopfScaleA b σ r.1 * Real.cos θ) ^ 2 /
        ((hopfScaleA b σ r.1 * Real.cos θ) ^ 2 + Real.sin θ ^ 2) := rfl

/-- Nonnegativity `0 ≤ hopfShearWeightPolar b σ p`. -/
theorem hopfShearWeightPolar_nonneg (b σ : ℝ) (p : Set.Ioi (0 : ℝ) × AddCircle Real.pi) :
    0 ≤ hopfShearWeightPolar b σ p := by
  obtain ⟨r, ψ⟩ := p; induction ψ using Quotient.inductionOn' with
  | h θ =>
    change 0 ≤ (hopfScaleA b σ r.1 * Real.cos θ) ^ 2 /
      ((hopfScaleA b σ r.1 * Real.cos θ) ^ 2 + Real.sin θ ^ 2)
    positivity

/-- Upper bound `hopfShearWeightPolar b σ p ≤ 1`. -/
theorem hopfShearWeightPolar_le_one (b σ : ℝ) (p : Set.Ioi (0 : ℝ) × AddCircle Real.pi) :
    hopfShearWeightPolar b σ p ≤ 1 := by
  obtain ⟨r, ψ⟩ := p; induction ψ using Quotient.inductionOn' with
  | h θ =>
    change (hopfScaleA b σ r.1 * Real.cos θ) ^ 2 /
      ((hopfScaleA b σ r.1 * Real.cos θ) ^ 2 + Real.sin θ ^ 2) ≤ 1
    by_cases hd : (hopfScaleA b σ r.1 * Real.cos θ) ^ 2 + Real.sin θ ^ 2 = 0
    · simp [hd]
    · exact (div_le_one (lt_of_le_of_ne (by positivity) (Ne.symm hd))).mpr
        (le_add_of_nonneg_right (sq_nonneg _))

/-- Agreement `hopfShearWeightPolar b σ (⟨r, hr⟩, θ) = 1 / (1 + (tan θ / A(r))²)` when
`cos θ ≠ 0`. -/
theorem hopfShearWeightPolar_mk_of_cos_ne_zero {b σ r θ : ℝ} (hb : 0 < b) (hσ : 0 < σ)
    (hr : 0 < r) (hθ : Real.cos θ ≠ 0) :
    hopfShearWeightPolar b σ (⟨r, hr⟩, (θ : AddCircle Real.pi)) =
      1 / (1 + (Real.tan θ / hopfScaleA b σ r) ^ 2) := by
  rw [hopfShearWeightPolar_mk, Real.tan_eq_sin_div_cos]
  set A := hopfScaleA b σ r
  have hA : A ≠ 0 := (hopfScaleA_pos hb hσ hr).ne'
  have hden : (A * Real.cos θ) ^ 2 + Real.sin θ ^ 2 ≠ 0 :=
    (sq_mul_cos_add_sin_pos (hopfScaleA_pos hb hσ hr) θ).ne'
  have hden2 : 1 + (Real.sin θ / Real.cos θ / A) ^ 2 ≠ 0 := by positivity
  field_simp [hA, hθ, hden, hden2]

/-- Smoothness (`IsHopfSmooth ∞`) of `hopfShearWeightPolar b σ` for `0 < b`, `0 < σ`. -/
theorem isHopfSmooth_hopfShearWeightPolar {b σ : ℝ} (hb : 0 < b) (hσ : 0 < σ) :
    IsHopfSmooth ∞ (hopfShearWeightPolar b σ) := by
  obtain ⟨hu, hsin⟩ := contDiffOn_hopfScaleA_cos_sin b σ
  have hq := (hu.pow 2).div ((hu.pow 2).add (hsin.pow 2)) fun q hq ↦
    (sq_mul_cos_add_sin_pos (hopfScaleA_pos hb hσ hq.1) q.2).ne'
  exact hq.congr fun q hq ↦ by
    have hr : 0 < q.1 := hq.1; simp [dite_eq_left_of_eq_true (eq_true hr), hopfShearWeightPolar_mk]

/-- Continuity of `hopfShearWeightPolar` on `(0, ∞) × AddCircle π` (`0 < b`, `0 < σ`). -/
@[continuity, fun_prop]
theorem continuous_hopfShearWeightPolar {b σ : ℝ} (hb : 0 < b) (hσ : 0 < σ) :
    Continuous (hopfShearWeightPolar b σ) := (isHopfSmooth_hopfShearWeightPolar hb hσ).continuous

/-- Smooth all-angle pullback of `imkellerPhi ζ (tan ψ / A(r))` onto `(0, ∞) × AddCircle π`. -/
def imkellerPhiPolar (ζ b σ : ℝ) (p : Set.Ioi (0 : ℝ) × AddCircle Real.pi) : ℝ :=
  ζ ^ ((1 : ℝ) / 3) * hopfShearPhiPolar b σ p - hopfShearWeightPolar b σ p

/-- Definitional expansion of `imkellerPhiPolar`. -/
theorem imkellerPhiPolar_def (ζ b σ : ℝ) (p : Set.Ioi (0 : ℝ) × AddCircle Real.pi) :
    imkellerPhiPolar ζ b σ p =
      ζ ^ ((1 : ℝ) / 3) * hopfShearPhiPolar b σ p - hopfShearWeightPolar b σ p := rfl

/-- Pointwise evaluation of `imkellerPhiPolar`. -/
@[simp, grind =]
theorem imkellerPhiPolar_apply (ζ b σ : ℝ) (p : Set.Ioi (0 : ℝ) × AddCircle Real.pi) :
    imkellerPhiPolar ζ b σ p =
      ζ ^ ((1 : ℝ) / 3) * hopfShearPhiPolar b σ p - hopfShearWeightPolar b σ p := rfl

/-- Uniform bound `|imkellerPhiPolar ζ b σ p| ≤ ζ^{1/3} + 1` for `0 ≤ ζ`. -/
theorem abs_imkellerPhiPolar_le {ζ : ℝ} (hζ : 0 ≤ ζ) (b σ : ℝ)
    (p : Set.Ioi (0 : ℝ) × AddCircle Real.pi) :
    |imkellerPhiPolar ζ b σ p| ≤ ζ ^ ((1 : ℝ) / 3) + 1 := by
  rw [imkellerPhiPolar_apply]
  have h1 : |ζ ^ ((1 : ℝ) / 3) * hopfShearPhiPolar b σ p| ≤ ζ ^ ((1 : ℝ) / 3) := by
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hζ _)]
    exact mul_le_of_le_one_right (Real.rpow_nonneg hζ _) (abs_hopfShearPhiPolar_le_one b σ p)
  have h2 : |hopfShearWeightPolar b σ p| ≤ 1 := by
    rw [abs_of_nonneg (hopfShearWeightPolar_nonneg b σ p)]
    exact hopfShearWeightPolar_le_one b σ p
  exact (abs_sub _ _).trans (add_le_add h1 h2)

/-- Agreement `imkellerPhiPolar ζ b σ (⟨r, hr⟩, θ) = imkellerPhi ζ (tan θ / A(r))` when
`cos θ ≠ 0`. -/
theorem imkellerPhiPolar_mk_of_cos_ne_zero (ζ : ℝ) {b σ r θ : ℝ} (hb : 0 < b) (hσ : 0 < σ)
    (hr : 0 < r) (hθ : Real.cos θ ≠ 0) :
    imkellerPhiPolar ζ b σ (⟨r, hr⟩, (θ : AddCircle Real.pi)) =
      imkellerPhi ζ (Real.tan θ / hopfScaleA b σ r) := by
  rw [imkellerPhiPolar_apply, imkellerPhi_apply, hopfShearPhiPolar_mk_of_cos_ne_zero hb hσ hr hθ,
    hopfShearWeightPolar_mk_of_cos_ne_zero hb hσ hr hθ]

/-- Continuity of `imkellerPhiPolar` on `(0, ∞) × AddCircle π` (`0 < b`, `0 < σ`). -/
@[continuity, fun_prop]
theorem continuous_imkellerPhiPolar (ζ : ℝ) {b σ : ℝ} (hb : 0 < b) (hσ : 0 < σ) :
    Continuous (imkellerPhiPolar ζ b σ) :=
  (continuous_const.mul (continuous_hopfShearPhiPolar hb hσ)).sub
    (continuous_hopfShearWeightPolar hb hσ)

/-- Extension of `f ≤ 0` on `(0, ∞) × AddCircle π` by continuity from the dense open locus
`cos θ ≠ 0`. -/
theorem hopf_le_zero_of_cos_ne_zero {f : Set.Ioi (0 : ℝ) × AddCircle Real.pi → ℝ}
    (hf : Continuous f)
    (hcos : ∀ (r : Set.Ioi (0 : ℝ)) (θ : ℝ), Real.cos θ ≠ 0 →
      f (r, (θ : AddCircle Real.pi)) ≤ 0) :
    ∀ p, f p ≤ 0 := by
  intro ⟨r, ψ⟩; induction ψ using Quotient.inductionOn' with
  | h θ =>
    by_cases hθ : Real.cos θ = 0
    · have hsin : Real.sin θ ≠ 0 := fun hs ↦ by nlinarith [Real.sin_sq_add_cos_sq θ]
      let seq : ℕ → Set.Ioi (0 : ℝ) × AddCircle Real.pi :=
        fun n ↦ (r, ((θ + 1 / ((n : ℝ) + 2) : ℝ) : AddCircle Real.pi))
      have hlim : Tendsto seq atTop (𝓝 (r, (θ : AddCircle Real.pi))) := by
        refine tendsto_const_nhds.prodMk_nhds
          (((QuotientAddGroup.continuous_mk :
            Continuous fun x : ℝ ↦ (x : AddCircle Real.pi)).tendsto θ).comp ?_)
        simpa using (tendsto_const_nhds (x := θ)).add
          ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
            ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (2 : ℝ)))))
      refine le_of_tendsto (hf.continuousAt.tendsto.comp hlim) (Eventually.of_forall fun n ↦ ?_)
      refine hcos r (θ + 1 / ((n : ℝ) + 2)) ?_
      rw [Real.cos_add, hθ, zero_mul, zero_sub, neg_ne_zero]
      have ht_lt : (1 : ℝ) / ((n : ℝ) + 2) < Real.pi := by
        have hle : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / 2 :=
          one_div_le_one_div_of_le (by norm_num) (by linarith)
        linarith [Real.two_le_pi]
      exact mul_ne_zero hsin (Real.sin_pos_of_pos_of_lt_pi (by positivity) ht_lt).ne'
    · exact hcos r θ hθ

/-- Elementary `1 + r²` upper bound `∫ r^{2/3} d(radialMeasure μ a σ) ≤ 1 + C_sq` whenever
`∫ r² d(radialMeasure μ a σ) ≤ C_sq`. -/
theorem integral_rpow_two_thirds_le_one_add_sq {μ a σ C_sq : ℝ}
    (hσ : 0 < σ) (ha_rec : 0 < a ∨ a = 0 ∧ μ < 0)
    (hCsq : (∫ r : Set.Ioi (0 : ℝ), r.1 ^ 2 ∂(radialMeasure μ a σ)) ≤ C_sq) :
    (∫ r : Set.Ioi (0 : ℝ), r.1 ^ ((2 : ℝ) / 3) ∂(radialMeasure μ a σ)) ≤ 1 + C_sq := by
  let _ : IsProbabilityMeasure (radialMeasure μ a σ) :=
    isProbabilityMeasure_radialMeasure_of_nonneg_a hσ ha_rec
  have hr2_rad := integrable_sq_radialMeasure_of_nonneg_a hσ ha_rec
  have hr23_rad := integrable_rpow_radialMeasure_of_nonneg_a (μ := μ) hσ ha_rec
    (by norm_num : -(2 : ℝ) < (2 : ℝ) / 3)
  have hm : (∫ r : Set.Ioi (0 : ℝ), r.1 ^ ((2 : ℝ) / 3) ∂(radialMeasure μ a σ)) ≤
      ∫ r : Set.Ioi (0 : ℝ), (1 + r.1 ^ 2) ∂(radialMeasure μ a σ) := by
    refine integral_mono hr23_rad ((integrable_const 1).add hr2_rad) fun r ↦ ?_
    by_cases hr1 : r.1 ≤ 1
    · linarith [Real.rpow_le_one r.2.le hr1 (by positivity : (0 : ℝ) ≤ 2 / 3), sq_nonneg r.1]
    · have hle : r.1 ^ ((2 : ℝ) / 3) ≤ r.1 ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (le_of_not_ge hr1) (by norm_num)
      rw [Real.rpow_two] at hle; linarith
  have heq : (∫ r : Set.Ioi (0 : ℝ), (1 + r.1 ^ 2) ∂(radialMeasure μ a σ)) =
      1 + ∫ r : Set.Ioi (0 : ℝ), r.1 ^ 2 ∂(radialMeasure μ a σ) := by
    rw [integral_add (integrable_const 1) hr2_rad, integral_const, probReal_univ, one_smul]
  linarith

/-- Unrestricted-`a` global polar first-step adjoint error bound on `(0, ∞) × AddCircle π`. -/
theorem abs_hopfQ_sub_hopfGenerator_hopfAdjointFpolar_le_abs (μ a : ℝ) {b σ : ℝ}
    (hb : 0 < b) (hσ : 0 < σ) (p : Set.Ioi (0 : ℝ) × AddCircle Real.pi) :
    |hopfQ μ a b p - hopfGenerator μ a b σ (hopfAdjointFpolar b σ) p -
        (2 * b * σ * p.1.1) ^ ((2 : ℝ) / 3) * hopfShearPhiPolar b σ p +
        2 * a * p.1.1 ^ 2 * hopfShearWeightPolar b σ p| ≤
      59 * σ * (2 * b * σ) ^ ((1 : ℝ) / 3) / (36 * p.1.1 ^ ((2 : ℝ) / 3)) +
        |a| * σ * p.1.1 ^ ((2 : ℝ) / 3) / (2 * b * σ) ^ ((1 : ℝ) / 3) +
        (7 / 3) * |μ - a * p.1.1 ^ 2| := by
  have hr_cont : Continuous (fun q : Set.Ioi (0 : ℝ) × AddCircle Real.pi ↦ q.1.1) :=
    continuous_subtype_val.comp continuous_fst
  have hrpow1 : Continuous (fun q : Set.Ioi (0 : ℝ) × AddCircle Real.pi ↦
      (2 * b * σ * q.1.1) ^ ((2 : ℝ) / 3)) :=
    (continuous_const.mul hr_cont).rpow_const fun _ ↦ Or.inr (by positivity)
  have hrpow2 : Continuous (fun q : Set.Ioi (0 : ℝ) × AddCircle Real.pi ↦ q.1.1 ^ ((2 : ℝ) / 3)) :=
    hr_cont.rpow_const fun _ ↦ Or.inr (by positivity)
  have hgen_cont :=
    ((isHopfSmooth_hopfAdjointFpolar b σ).of_le (by simp)).continuous_hopfGenerator μ a b σ
  have h36 : ∀ q : Set.Ioi (0 : ℝ) × AddCircle Real.pi, 36 * q.1.1 ^ ((2 : ℝ) / 3) ≠ 0 :=
    fun q ↦ mul_ne_zero (by norm_num) (Real.rpow_pos_of_pos q.1.2 _).ne'
  have hcont : Continuous (fun q : Set.Ioi (0 : ℝ) × AddCircle Real.pi ↦
      |hopfQ μ a b q - hopfGenerator μ a b σ (hopfAdjointFpolar b σ) q -
          (2 * b * σ * q.1.1) ^ ((2 : ℝ) / 3) * hopfShearPhiPolar b σ q +
          2 * a * q.1.1 ^ 2 * hopfShearWeightPolar b σ q| -
        (59 * σ * (2 * b * σ) ^ ((1 : ℝ) / 3) / (36 * q.1.1 ^ ((2 : ℝ) / 3)) +
          |a| * σ * q.1.1 ^ ((2 : ℝ) / 3) / (2 * b * σ) ^ ((1 : ℝ) / 3) +
          (7 / 3) * |μ - a * q.1.1 ^ 2|)) := by
    have hPhi := continuous_hopfShearPhiPolar hb hσ
    have hW := continuous_hopfShearWeightPolar hb hσ
    have hQ := continuous_hopfQ μ a b
    fun_prop (disch := assumption)
  refine sub_nonpos.mp (hopf_le_zero_of_cos_ne_zero hcont (fun r θ hθ ↦ ?_) p)
  have hr_pos : 0 < r.1 := r.2
  rw [sub_nonpos, show r = (⟨r.1, hr_pos⟩ : Set.Ioi (0 : ℝ)) from Subtype.ext rfl,
    hopfQ_eq_hopfQz_tan μ a b hr_pos hθ, hopfGenerator_hopfAdjointFpolar_mk_eq μ a b σ hr_pos hθ,
    hopfShearPhiPolar_mk_of_cos_ne_zero hb hσ hr_pos hθ,
    hopfShearWeightPolar_mk_of_cos_ne_zero hb hσ hr_pos hθ,
    show 2 * a * r.1 ^ 2 * (1 / (1 + (Real.tan θ / hopfScaleA b σ r.1) ^ 2)) =
      2 * a * r.1 ^ 2 / (1 + (Real.tan θ / hopfScaleA b σ r.1) ^ 2) by ring]
  exact abs_hopfQz_sub_hopfLrz_hopfAdjointFz_le_abs μ a hb hσ hr_pos (Real.tan θ)

/-- Global polar first-step adjoint error bound on `(0, ∞) × AddCircle π` for `0 ≤ a`, `0 < b`,
and `0 < σ`. -/
theorem abs_hopfQ_sub_hopfGenerator_hopfAdjointFpolar_le (μ : ℝ) {a b σ : ℝ}
    (ha : 0 ≤ a) (hb : 0 < b) (hσ : 0 < σ) (p : Set.Ioi (0 : ℝ) × AddCircle Real.pi) :
    |hopfQ μ a b p - hopfGenerator μ a b σ (hopfAdjointFpolar b σ) p -
        (2 * b * σ * p.1.1) ^ ((2 : ℝ) / 3) * hopfShearPhiPolar b σ p +
        2 * a * p.1.1 ^ 2 * hopfShearWeightPolar b σ p| ≤
      59 * σ * (2 * b * σ) ^ ((1 : ℝ) / 3) / (36 * p.1.1 ^ ((2 : ℝ) / 3)) +
        a * σ * p.1.1 ^ ((2 : ℝ) / 3) / (2 * b * σ) ^ ((1 : ℝ) / 3) +
        (7 / 3) * |μ - a * p.1.1 ^ 2| := by
  simpa only [abs_of_nonneg ha] using
    abs_hopfQ_sub_hopfGenerator_hopfAdjointFpolar_le_abs μ a hb hσ p

/-! ### Part 2: Non-compact generator-adjoint vanishing and Corollary `cor lam` -/

private lemma exists_smoothTransition_deriv_bounds :
    ∃ M₁ M₂ : ℝ, 0 ≤ M₁ ∧ 0 ≤ M₂ ∧ (∀ x : ℝ, |deriv Real.smoothTransition x| ≤ M₁) ∧
      (∀ x : ℝ, |deriv (deriv Real.smoothTransition) x| ≤ M₂) := by
  have hc2 : ContDiff ℝ 2 Real.smoothTransition := Real.smoothTransition.contDiff (n := 2)
  have hd1_cont : Continuous (deriv Real.smoothTransition) := hc2.continuous_deriv (by norm_num)
  have hd2_cont : Continuous (deriv (deriv Real.smoothTransition)) :=
    ((contDiff_succ_iff_deriv.mp
      (show ContDiff ℝ ((1 : ℕ∞ω) + 1) Real.smoothTransition from hc2)).2.2).continuous_deriv le_rfl
  obtain ⟨B₁, hB₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hd1_cont.continuousOn (s := Set.Icc (0 : ℝ) 1))
  obtain ⟨B₂, hB₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hd2_cont.continuousOn (s := Set.Icc (0 : ℝ) 1))
  have hzero : ∀ x ∉ Set.Icc (0 : ℝ) 1,
      deriv Real.smoothTransition x = 0 ∧ deriv (deriv Real.smoothTransition) x = 0 := by
    intro x hx; rcases not_and_or.mp hx with hlt | hgt
    · have hev : Real.smoothTransition =ᶠ[𝓝 x] 0 := by
        filter_upwards [Iio_mem_nhds (not_le.mp hlt)] with y hy using
          Real.smoothTransition.zero_of_nonpos hy.le
      exact ⟨by rw [hev.deriv_eq]; simp, by rw [hev.deriv.deriv_eq]; simp⟩
    · have hev : Real.smoothTransition =ᶠ[𝓝 x] 1 := by
        filter_upwards [Ioi_mem_nhds (not_le.mp hgt)] with y hy using
          Real.smoothTransition.one_of_one_le hy.le
      exact ⟨by rw [hev.deriv_eq]; simp, by rw [hev.deriv.deriv_eq]; simp⟩
  refine ⟨max 0 B₁, max 0 B₂, le_max_left _ _, le_max_left _ _, fun x ↦ ?_, fun x ↦ ?_⟩
  · by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
    · exact (Real.norm_eq_abs _ ▸ hB₁ x hx).trans (le_max_right 0 B₁)
    · rw [(hzero x hx).1, abs_zero]; positivity
  · by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
    · exact (Real.norm_eq_abs _ ▸ hB₂ x hx).trans (le_max_right 0 B₂)
    · rw [(hzero x hx).2, abs_zero]; positivity

private lemma abs_partialR_hopfAdjointFpolar_le {b σ : ℝ} (hb : 0 < b)
    (p : Set.Ioi (0 : ℝ) × AddCircle Real.pi) :
    |partialR (hopfAdjointFpolar b σ) p| ≤ 4 / (3 * p.1.1) ∧
      |partialR (hopfAdjointFpolar b σ) p| ≤ (4 / 3) * hopfScaleA b σ p.1.1 ^ 2 / p.1.1 := by
  obtain ⟨r, ψ⟩ := p; induction ψ using Quotient.inductionOn' with
  | h θ =>
    have hr : 0 < r.1 := r.2
    have hev : (fun r' : ℝ ↦ if hr' : 0 < r' then
        hopfAdjointFpolar b σ (⟨r', hr'⟩, (θ : AddCircle Real.pi)) else 0) =ᶠ[𝓝 r.1]
        fun r' ↦ -(1 / 2) * Real.log (1 + hopfScaleA b σ r' ^ 2 * Real.cos θ ^ 2) := by
      filter_upwards [isOpen_Ioi.mem_nhds hr] with r' (hr' : 0 < r')
      rw [dite_eq_left_of_eq_true (eq_true hr'), hopfAdjointFpolar_mk]
    have hA : HasDerivAt (hopfScaleA b σ) ((4 / 3) * hopfScaleA b σ r.1 / r.1) r.1 := by
      have heq : hopfScaleA b σ =ᶠ[𝓝 r.1]
          fun r' ↦ (2 * b / σ ^ 2) ^ ((1 : ℝ) / 3) * r' ^ ((4 : ℝ) / 3) := by
        filter_upwards [isOpen_Ioi.mem_nhds hr] with r' (hr' : 0 < r')
          using hopfScaleA_eq_mul_rpow hb.le σ hr'.le
      refine (((Real.hasDerivAt_rpow_const (p := (4 : ℝ) / 3) (Or.inl hr.ne')).const_mul
        ((2 * b / σ ^ 2) ^ ((1 : ℝ) / 3))).congr_of_eventuallyEq heq).congr_deriv ?_
      rw [hopfScaleA_eq_mul_rpow hb.le σ hr.le, Real.rpow_sub hr, Real.rpow_one]; ring
    have harg : HasDerivAt (fun r' ↦ 1 + hopfScaleA b σ r' ^ 2 * Real.cos θ ^ 2)
        (2 * hopfScaleA b σ r.1 * ((4 / 3) * hopfScaleA b σ r.1 / r.1) * Real.cos θ ^ 2) r.1 := by
      simpa using ((hA.pow 2).mul_const (Real.cos θ ^ 2)).const_add 1
    have hhd : HasDerivAt (fun r' ↦
      -(1 / 2) * Real.log (1 + hopfScaleA b σ r' ^ 2 * Real.cos θ ^ 2))
        (-(4 / 3) * (hopfScaleA b σ r.1 ^ 2 * Real.cos θ ^ 2) /
          (r.1 * (1 + hopfScaleA b σ r.1 ^ 2 * Real.cos θ ^ 2))) r.1 := by
      refine ((harg.log (by positivity)).const_mul (-(1 / 2))).congr_deriv ?_
      have hd : 1 + hopfScaleA b σ r.1 ^ 2 * Real.cos θ ^ 2 ≠ 0 := by positivity
      field_simp [hr.ne', hd]
    change |partialR (hopfAdjointFpolar b σ) (r, (θ : AddCircle Real.pi))| ≤ _ ∧ _
    rw [partialR_def, hev.deriv_eq, hhd.deriv]
    set u := hopfScaleA b σ r.1 ^ 2 * Real.cos θ ^ 2
    have hu_nn : 0 ≤ u := by positivity
    rw [abs_div, show -(4 / 3) * u = -((4 / 3) * u) by ring, abs_neg,
      abs_of_nonneg (by positivity : 0 ≤ (4 / 3) * u),
      abs_of_pos (by positivity : 0 < r.1 * (1 + u))]
    refine ⟨?_, ?_⟩
    · calc (4 / 3) * u / (r.1 * (1 + u))
          ≤ (4 / 3) * (1 + u) / (r.1 * (1 + u)) := by gcongr; linarith
        _ = 4 / (3 * r.1) := by
            have h1u : 1 + u ≠ 0 := by positivity
            field_simp [h1u, hr.ne']
    · have hu_le : u ≤ hopfScaleA b σ r.1 ^ 2 := by
        dsimp [u]; nlinarith [Real.cos_sq_le_one θ, sq_nonneg (hopfScaleA b σ r.1)]
      calc (4 / 3) * u / (r.1 * (1 + u))
          ≤ (4 / 3) * hopfScaleA b σ r.1 ^ 2 / (r.1 * 1) :=
            div_le_div₀ (by positivity) (by gcongr) (by positivity) (by nlinarith)
        _ = (4 / 3) * hopfScaleA b σ r.1 ^ 2 / r.1 := by ring

private lemma rpow_le_one_add_cube {r γ : ℝ} (hr : 0 < r) (hγ0 : 0 ≤ γ) (hγ3 : γ ≤ 3) :
    r ^ γ ≤ 1 + r ^ 3 := by
  by_cases hr1 : r ≤ 1
  · linarith [Real.rpow_le_one hr.le hr1 hγ0, pow_nonneg hr.le 3]
  · have h2 := Real.rpow_le_rpow_of_exponent_le (le_of_not_ge hr1) hγ3
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h2; linarith

private lemma radialExhaustion_prop (n : ℕ) :
    let h : ℝ → ℝ := fun r ↦
      Real.smoothTransition (((n : ℝ) + 2) * r - 1) * Real.smoothTransition (2 - r / ((n : ℝ) + 2))
    ContDiff ℝ ∞ h ∧ tsupport h ⊆ Set.Icc (1 / ((n : ℝ) + 2)) (2 * ((n : ℝ) + 2)) ∧
    (∀ r, 0 ≤ h r ∧ h r ≤ 1) ∧
    (∀ r, 2 / ((n : ℝ) + 2) < r → r < (n : ℝ) + 2 → h =ᶠ[𝓝 r] fun _ ↦ 1) := by
  dsimp only; set N : ℝ := (n : ℝ) + 2
  have hN_pos : 0 < N := by dsimp [N]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hsm : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))
  refine ⟨(hsm.comp ((contDiff_const.mul (contDiff_id : ContDiff ℝ ∞ id)).sub contDiff_const)).mul
    (hsm.comp (contDiff_const.sub ((contDiff_id : ContDiff ℝ ∞ id).div_const N))), ?_, fun r ↦ ?_,
    fun r hr1 hr2 ↦ ?_⟩
  · refine closure_minimal (fun r hr ↦ ?_) isClosed_Icc
    by_contra hnot; apply Function.mem_support.mp hr
    rcases not_and_or.mp hnot with hlt | hgt
    · have ha : N * r - 1 ≤ 0 := by
        have := mul_le_mul_of_nonneg_left (not_le.mp hlt).le hN_pos.le
        rw [mul_one_div_cancel hN_pos.ne'] at this; linarith
      rw [Real.smoothTransition.zero_of_nonpos ha, zero_mul]
    · have ha : 2 - r / N ≤ 0 := by
        have := div_le_div_of_nonneg_right (not_le.mp hgt).le hN_pos.le
        rw [mul_div_cancel_right₀ 2 hN_pos.ne'] at this; linarith
      rw [Real.smoothTransition.zero_of_nonpos ha, mul_zero]
  · exact ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
      (mul_le_of_le_one_right (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one
        _)).trans
        (Real.smoothTransition.le_one _)⟩
  · filter_upwards [isOpen_Ioo.mem_nhds ⟨hr1, hr2⟩] with s ⟨hs1, hs2⟩
    have ha1 : 1 ≤ N * s - 1 := by
      have := mul_le_mul_of_nonneg_left hs1.le hN_pos.le
      rw [mul_div_cancel₀ 2 hN_pos.ne'] at this; linarith
    have ha2 : 1 ≤ 2 - s / N := by
      have :=
        div_le_div_of_nonneg_right hs2.le hN_pos.le; rw [div_self hN_pos.ne'] at this; linarith
    rw [Real.smoothTransition.one_of_one_le ha1, Real.smoothTransition.one_of_one_le ha2, mul_one]

private lemma smoothTransition_linear_derivs (a b r M₁ M₂ : ℝ)
    (hM₁ : ∀ x, |deriv Real.smoothTransition x| ≤ M₁)
    (hM₂ : ∀ x, |deriv (deriv Real.smoothTransition) x| ≤ M₂) :
    |deriv (fun s ↦ Real.smoothTransition (a * s + b)) r| ≤ |a| * M₁ ∧
      |deriv (deriv (fun s ↦ Real.smoothTransition (a * s + b))) r| ≤ a ^ 2 * M₂ := by
  have hc2 : ContDiff ℝ 2 Real.smoothTransition := Real.smoothTransition.contDiff (n := 2)
  have hsm : Differentiable ℝ Real.smoothTransition := hc2.differentiable (by norm_num)
  have hd_sm : Differentiable ℝ (deriv Real.smoothTransition) :=
    ((contDiff_succ_iff_deriv.mp
      (show ContDiff ℝ ((1 : ℕ∞ω) +
          1) Real.smoothTransition from hc2)).2.2).differentiable one_ne_zero
  have ha_ev : ∀ s, HasDerivAt (fun t : ℝ ↦ a * t + b) a s := fun s ↦ by
    simpa using ((hasDerivAt_id' s).const_mul a).add_const b
  have h1 : ∀ s, HasDerivAt (fun t ↦ Real.smoothTransition (a * t + b))
      (a * deriv Real.smoothTransition (a * s + b)) s := fun s ↦ by
    have hc := (hsm (a * s + b)).hasDerivAt.comp s (ha_ev s)
    simpa [Function.comp_def, mul_comm] using hc
  have hderiv_eq : deriv (fun s ↦ Real.smoothTransition (a * s + b)) =
      fun s ↦ a * deriv Real.smoothTransition (a * s + b) := funext fun s ↦ (h1 s).deriv
  have h2 : HasDerivAt (fun s ↦ a * deriv Real.smoothTransition (a * s + b))
      (a ^ 2 * deriv (deriv Real.smoothTransition) (a * r + b)) r := by
    refine (((hd_sm (a * r + b)).hasDerivAt.comp r (ha_ev r)).const_mul a).congr_deriv ?_
    ring
  rw [(h1 r).deriv, hderiv_eq, h2.deriv, abs_mul, abs_mul, abs_sq]
  exact ⟨mul_le_mul_of_nonneg_left (hM₁ (a * r + b)) (abs_nonneg a),
    mul_le_mul_of_nonneg_left (hM₂ (a * r + b)) (sq_nonneg a)⟩

private lemma radialExhaustion_deriv_bounds (M₁ M₂ : ℝ) (hM₁_nn : 0 ≤ M₁) (hM₂_nn : 0 ≤ M₂)
    (hM₁ : ∀ x, |deriv Real.smoothTransition x| ≤ M₁)
    (hM₂ : ∀ x, |deriv (deriv Real.smoothTransition) x| ≤ M₂) (n : ℕ) {r : ℝ} (hr : 0 < r) :
    let h : ℝ → ℝ := fun s ↦
      Real.smoothTransition (((n : ℝ) + 2) * s - 1) * Real.smoothTransition (2 - s / ((n : ℝ) + 2))
    |deriv h r| ≤ 2 * M₁ / r ∧ |deriv (deriv h) r| ≤ 4 * M₂ / r ^ 2 := by
  dsimp only; set N : ℝ := (n : ℝ) + 2
  have hN : 2 ≤ N := by dsimp [N]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hN_pos : 0 < N := by linarith
  by_cases hr1 : r ≤ 1
  · have hev : (fun s ↦
    Real.smoothTransition (N * s - 1) * Real.smoothTransition (2 - s / N)) =ᶠ[𝓝 r]
        fun s ↦ Real.smoothTransition (N * s + (-1)) := by
      filter_upwards [Iio_mem_nhds (show r < N by linarith)] with s (hs : s < N)
      have ha : 1 ≤ 2 - s / N := by
        have :=
          div_le_div_of_nonneg_right hs.le hN_pos.le; rw [div_self hN_pos.ne'] at this; linarith
      rw [Real.smoothTransition.one_of_one_le ha, mul_one, sub_eq_add_neg]
    rw [hev.deriv_eq, hev.deriv.deriv_eq]
    by_cases hle : r ≤ 2 / N
    · have hN_le : N ≤ 2 / r :=
        (le_div_iff₀ hr).mpr (by rw [mul_comm]; exact (le_div_iff₀ hN_pos).mp hle)
      obtain ⟨hd1, hd2⟩ := smoothTransition_linear_derivs N (-1) r M₁ M₂ hM₁ hM₂
      rw [abs_of_pos hN_pos] at hd1
      exact ⟨hd1.trans ((mul_le_mul_of_nonneg_right hN_le hM₁_nn).trans_eq (by ring)),
        hd2.trans ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hN_pos.le hN_le 2) hM₂_nn).trans_eq
          (by ring))⟩
    · have hev1 : (fun s ↦ Real.smoothTransition (N * s + (-1))) =ᶠ[𝓝 r] 1 := by
        filter_upwards [Ioi_mem_nhds (not_le.mp hle)] with s (hs : 2 / N < s)
        have := mul_le_mul_of_nonneg_left hs.le hN_pos.le
        rw [mul_div_cancel₀ 2 hN_pos.ne'] at this
        exact Real.smoothTransition.one_of_one_le (by linarith)
      rw [hev1.deriv_eq, hev1.deriv.deriv_eq]
      simp only [deriv_one, Pi.zero_apply, abs_zero, deriv_zero]
      exact ⟨by positivity, by positivity⟩
  · push Not at hr1
    have hev : (fun s ↦
      Real.smoothTransition (N * s - 1) * Real.smoothTransition (2 - s / N)) =ᶠ[𝓝 r]
        fun s ↦ Real.smoothTransition (-(1 / N) * s + 2) := by
      filter_upwards [Ioi_mem_nhds hr1] with s (hs : 1 < s)
      rw [Real.smoothTransition.one_of_one_le (by nlinarith), one_mul,
        show -(1 / N) * s + 2 = 2 - s / N by ring]
    rw [hev.deriv_eq, hev.deriv.deriv_eq]
    by_cases hge2 : 2 * N < r
    · have hev0 : (fun s ↦ Real.smoothTransition (-(1 / N) * s + 2)) =ᶠ[𝓝 r] 0 := by
        filter_upwards [Ioi_mem_nhds hge2] with s (hs : 2 * N < s)
        have hle0 : -(1 / N) * s + 2 ≤ 0 := by
          have := div_le_div_of_nonneg_right hs.le hN_pos.le
          rw [mul_div_cancel_right₀ 2 hN_pos.ne'] at this
          linarith [show -(1 / N) * s = -(s / N) by ring]
        exact Real.smoothTransition.zero_of_nonpos hle0
      rw [hev0.deriv_eq, hev0.deriv.deriv_eq]
      simp only [deriv_zero, Pi.zero_apply, abs_zero]
      exact ⟨by positivity, by positivity⟩
    · push Not at hge2
      by_cases hge : N ≤ r
      · have hinv_le : 1 / N ≤ 2 / r :=
          (div_le_div_iff₀ hN_pos hr).mpr (by linarith)
        obtain ⟨hd1, hd2⟩ := smoothTransition_linear_derivs (-(1 / N)) 2 r M₁ M₂ hM₁ hM₂
        rw [abs_neg, abs_of_pos (one_div_pos.mpr hN_pos)] at hd1
        rw [neg_sq] at hd2
        exact ⟨hd1.trans ((mul_le_mul_of_nonneg_right hinv_le hM₁_nn).trans_eq (by ring)),
          hd2.trans ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hinv_le 2)
            hM₂_nn).trans_eq (by ring))⟩
      · have hev1 : (fun s ↦ Real.smoothTransition (-(1 / N) * s + 2)) =ᶠ[𝓝 r] 1 := by
          filter_upwards [Iio_mem_nhds (not_le.mp hge)] with s (hs : s < N)
          have := div_le_div_of_nonneg_right hs.le hN_pos.le; rw [div_self hN_pos.ne'] at this
          have h_neg : -(1 / N) * s = -(s / N) := by ring
          exact Real.smoothTransition.one_of_one_le (by linarith)
        rw [hev1.deriv_eq, hev1.deriv.deriv_eq]
        simp only [deriv_one, Pi.zero_apply, abs_zero, deriv_zero]
        exact ⟨by positivity, by positivity⟩

private lemma abs_hopfRadialDrift_le_gen {μ a σ r : ℝ} (hr : 0 < r) :
    |hopfRadialDrift μ a σ r| ≤ (|μ| + |a| + σ ^ 2 / 2) * (1 / r + r ^ 3) := by
  rw [hopfRadialDrift_apply]
  have htri1 := abs_add_le (μ * r - a * r ^ 3) (σ ^ 2 / (2 * r))
  have htri2 := abs_sub (μ * r) (a * r ^ 3)
  have h1 : |μ * r - a * r ^ 3 + σ ^ 2 / (2 * r)| ≤
      |μ| * r + |a| * r ^ 3 + σ ^ 2 / (2 * r) := by
    rw [abs_div, abs_of_nonneg (sq_nonneg σ), abs_of_pos (mul_pos zero_lt_two hr)] at htri1
    rw [abs_mul, abs_mul, abs_pow, abs_of_pos hr] at htri2
    linarith
  have hsum_r : r ≤ 1 / r + r ^ 3 := by
    by_cases hr1 : r ≤ 1
    · have hr_inv : r ≤ 1 / r := (le_div_iff₀ hr).mpr (by nlinarith)
      linarith [pow_nonneg hr.le 3]
    · have hr2 : 1 ≤ r ^ 2 := by nlinarith
      have hr3 : r ≤ r ^ 3 := by nlinarith
      linarith [one_div_pos.mpr hr]
  have hle1 : |μ| * r ≤ |μ| * (1 / r + r ^ 3) := mul_le_mul_of_nonneg_left hsum_r (abs_nonneg μ)
  have hle2 : |a| * r ^ 3 ≤ |a| * (1 / r + r ^ 3) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (abs_nonneg a)
  have hle3 : σ ^ 2 / (2 * r) ≤ (σ ^ 2 / 2) * (1 / r + r ^ 3) := by
    rw [show σ ^ 2 / (2 * r) = (σ ^ 2 / 2) * (1 / r) by ring]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)
  linarith

private lemma abs_hopfAdjointFpolar_comm_le_of_le_one {μ a b σ M₁ M₂ : ℝ} (hb : 0 < b)
    (hM₁_nn : 0 ≤ M₁) (hM₂_nn : 0 ≤ M₂) {g : ℝ → ℝ}
    (p : Set.Ioi (0 : ℝ) × AddCircle Real.pi) (hr1 : p.1.1 ≤ 1)
    (hd1 : |deriv g p.1.1| ≤ 2 * M₁ / p.1.1)
    (hd2 : |deriv (deriv g) p.1.1| ≤ 4 * M₂ / p.1.1 ^ 2) :
    let k_sc : ℝ := (2 * b / σ ^ 2) ^ ((1 : ℝ) / 3)
    let C_low : ℝ := 2 * M₁ * (|μ| + |a| + σ ^ 2 / 2) + 2 * σ ^ 2 * M₂
    |hopfAdjointFpolar b σ p * (hopfRadialDrift μ a σ p.1.1 * deriv g p.1.1 +
        (σ ^ 2 / 2) * deriv (deriv g) p.1.1)| +
      |σ ^ 2 * deriv g p.1.1 * partialR (hopfAdjointFpolar b σ) p| ≤
      k_sc ^ 2 * C_low + (8 / 3) * σ ^ 2 * M₁ * k_sc ^ 2 := by
  dsimp only
  set r := p.1.1; set k_sc := (2 * b / σ ^ 2) ^ ((1 : ℝ) / 3)
  set C_low := 2 * M₁ * (|μ| + |a| + σ ^ 2 / 2) + 2 * σ ^ 2 * M₂
  have hr : 0 < r := p.1.2
  have hk2 : (2 * b / σ ^ 2) ^ ((2 : ℝ) / 3) = k_sc ^ 2 := by
    dsimp [k_sc]
    rw [← Real.rpow_two ((2 * b / σ ^ 2) ^ ((1 : ℝ) / 3)), ← Real.rpow_mul (by positivity)]
    norm_num
  have hF_bd : |hopfAdjointFpolar b σ p| ≤ (1 / 2) * k_sc ^ 2 * r ^ ((8 : ℝ) / 3) := by
    refine (abs_hopfAdjointFpolar_le hb.le σ p).trans ?_; rw [hk2]
    linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + k_sc ^ 2 * r ^ ((8 : ℝ) / 3))]
  have hLχ_bd : |hopfRadialDrift μ a σ r * deriv g r + (σ ^ 2 / 2) * deriv (deriv g) r| ≤
      2 * C_low / r ^ 2 := by
    have hr2 : r ^ 2 ≤ 1 := by nlinarith
    have hr3_le : r ^ 3 ≤ 1 / r := (le_div_iff₀ hr).mpr (by nlinarith [sq_nonneg r])
    have hsum_le : 1 / r + r ^ 3 ≤ 2 * (1 / r) := by linarith
    have hdr : |hopfRadialDrift μ a σ r| ≤ 2 * (|μ| + |a| + σ ^ 2 / 2) / r :=
      (abs_hopfRadialDrift_le_gen hr).trans (by
        rw [show 2 * (|μ| + |a| + σ ^ 2 / 2) / r =
            (|μ| + |a| + σ ^ 2 / 2) * (2 * (1 / r)) by ring]
        exact mul_le_mul_of_nonneg_left hsum_le (by positivity))
    have ht1 : |hopfRadialDrift μ a σ r * deriv g r| ≤
        4 * M₁ * (|μ| + |a| + σ ^ 2 / 2) / r ^ 2 := by
      rw [abs_mul]; exact (mul_le_mul hdr hd1 (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have ht2 : |(σ ^ 2 / 2) * deriv (deriv g) r| ≤ 2 * σ ^ 2 * M₂ / r ^ 2 := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      exact (mul_le_mul_of_nonneg_left hd2 (by positivity)).trans_eq (by ring)
    have hsum_ht : 4 * M₁ * (|μ| + |a| + σ ^ 2 / 2) / r ^ 2 + 2 * σ ^ 2 * M₂ / r ^ 2 ≤
        2 * C_low / r ^ 2 := by
      dsimp [C_low]
      rw [show 2 * (2 * M₁ * (|μ| + |a| + σ ^ 2 / 2) + 2 * σ ^ 2 * M₂) / r ^ 2 =
        4 * M₁ * (|μ| + |a| + σ ^ 2 / 2) / r ^ 2 + 4 * σ ^ 2 * M₂ / r ^ 2 by ring]
      gcongr; norm_num
    exact (abs_add_le _ _).trans ((add_le_add ht1 ht2).trans hsum_ht)
  have hF_term : |hopfAdjointFpolar b σ p *
      (hopfRadialDrift μ a σ r * deriv g r + (σ ^ 2 / 2) * deriv (deriv g) r)| ≤
      k_sc ^ 2 * C_low := by
    rw [abs_mul]
    have hm := mul_le_mul hF_bd hLχ_bd (abs_nonneg _) (by positivity)
    have hr83 : r ^ ((8 : ℝ) / 3) / r ^ 2 = r ^ ((2 : ℝ) / 3) := by
      rw [← Real.rpow_two r, ← Real.rpow_sub hr]; norm_num
    rw [show (1 / 2) * k_sc ^ 2 * r ^ ((8 : ℝ) / 3) * (2 * C_low / r ^ 2) =
        (k_sc ^ 2 * C_low) * (r ^ ((8 : ℝ) / 3) / r ^ 2) by ring, hr83] at hm
    exact hm.trans (mul_le_of_le_one_right (by positivity)
      (Real.rpow_le_one hr.le hr1 (by positivity)))
  have hpr_bd : |partialR (hopfAdjointFpolar b σ) p| ≤ (4 / 3) * k_sc ^ 2 * r ^ ((5 : ℝ) / 3) := by
    refine (abs_partialR_hopfAdjointFpolar_le (σ := σ) hb p).2.trans_eq ?_
    have hA2 : hopfScaleA b σ r ^ 2 = k_sc ^ 2 * r ^ ((8 : ℝ) / 3) := by
      rw [hopfScaleA_eq_mul_rpow hb.le σ hr.le, mul_pow,
        ← Real.rpow_natCast (r ^ ((4 : ℝ) / 3)) 2, ← Real.rpow_mul hr.le]
      dsimp [k_sc]; norm_num
    have hr53 : r ^ ((8 : ℝ) / 3) / r = r ^ ((5 : ℝ) / 3) := by
      nth_rw 2 [← Real.rpow_one r]; rw [← Real.rpow_sub hr]; norm_num
    rw [hA2, mul_div_assoc, mul_div_assoc, hr53]; ring
  have hΓ_term : |σ ^ 2 * deriv g r * partialR (hopfAdjointFpolar b σ) p| ≤
      (8 / 3) * σ ^ 2 * M₁ * k_sc ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg σ)]
    have hm := mul_le_mul (mul_le_mul_of_nonneg_left hd1 (sq_nonneg σ)) hpr_bd
      (abs_nonneg _) (by positivity)
    have hr53_div : r ^ ((5 : ℝ) / 3) / r = r ^ ((2 : ℝ) / 3) := by
      nth_rw 2 [← Real.rpow_one r]; rw [← Real.rpow_sub hr]; norm_num
    rw [show σ ^ 2 * (2 * M₁ / r) * ((4 / 3) * k_sc ^ 2 * r ^ ((5 : ℝ) / 3)) =
        ((8 / 3) * σ ^ 2 * M₁ * k_sc ^ 2) * (r ^ ((5 : ℝ) / 3) / r) by ring, hr53_div] at hm
    exact hm.trans (mul_le_of_le_one_right (by positivity)
      (Real.rpow_le_one hr.le hr1 (by positivity)))
  exact add_le_add hF_term hΓ_term

private lemma abs_hopfAdjointFpolar_comm_le_of_one_lt {μ a b σ M₁ M₂ : ℝ} (hb : 0 < b)
    (hM₁_nn : 0 ≤ M₁) (hM₂_nn : 0 ≤ M₂) {g : ℝ → ℝ}
    (p : Set.Ioi (0 : ℝ) × AddCircle Real.pi) (hr1 : 1 < p.1.1)
    (hd1 : |deriv g p.1.1| ≤ 2 * M₁ / p.1.1)
    (hd2 : |deriv (deriv g) p.1.1| ≤ 4 * M₂ / p.1.1 ^ 2) :
    let k_sc : ℝ := (2 * b / σ ^ 2) ^ ((1 : ℝ) / 3)
    let C_low : ℝ := 2 * M₁ * (|μ| + |a| + σ ^ 2 / 2) + 2 * σ ^ 2 * M₂
    |hopfAdjointFpolar b σ p * (hopfRadialDrift μ a σ p.1.1 * deriv g p.1.1 +
        (σ ^ 2 / 2) * deriv (deriv g) p.1.1)| +
      |σ ^ 2 * deriv g p.1.1 * partialR (hopfAdjointFpolar b σ) p| ≤
      3 * (1 + k_sc ^ 2) * C_low * p.1.1 ^ 3 + (8 / 3) * σ ^ 2 * M₁ := by
  dsimp only
  set r := p.1.1; set k_sc := (2 * b / σ ^ 2) ^ ((1 : ℝ) / 3)
  set C_low := 2 * M₁ * (|μ| + |a| + σ ^ 2 / 2) + 2 * σ ^ 2 * M₂
  have hr : 0 < r := p.1.2
  have hr_sq : 1 ≤ r ^ 2 := by nlinarith
  have hr_qd : 1 ≤ r ^ 4 := by nlinarith
  have hk2 : (2 * b / σ ^ 2) ^ ((2 : ℝ) / 3) = k_sc ^ 2 := by
    dsimp [k_sc]
    rw [← Real.rpow_two ((2 * b / σ ^ 2) ^ ((1 : ℝ) / 3)), ← Real.rpow_mul (by positivity)]
    norm_num
  have hF_bd : |hopfAdjointFpolar b σ p| ≤ (3 / 2) * (1 + k_sc ^ 2) * r ^ ((8 : ℝ) / 9) := by
    refine (abs_hopfAdjointFpolar_le hb.le σ p).trans ?_; rw [hk2]
    have ht : 0 < (1 + k_sc ^ 2 * r ^ ((8 : ℝ) / 3)) ^ ((1 : ℝ) / 3) :=
      Real.rpow_pos_of_pos (by positivity) _
    have hlog : Real.log (1 + k_sc ^ 2 * r ^ ((8 : ℝ) / 3)) ≤
        3 * (1 + k_sc ^ 2 * r ^ ((8 : ℝ) / 3)) ^ ((1 : ℝ) / 3) := by
      have hl : Real.log (1 + k_sc ^ 2 * r ^ ((8 : ℝ) / 3)) =
          3 * Real.log ((1 + k_sc ^ 2 * r ^ ((8 : ℝ) / 3)) ^ ((1 : ℝ) / 3)) := by
        rw [← Real.log_rpow ht, ← Real.rpow_mul (by positivity)]; norm_num
      linarith [Real.log_le_sub_one_of_pos ht]
    have h1_le : 1 ≤ r ^ ((8 : ℝ) / 3) := Real.one_le_rpow hr1.le (by positivity)
    have hpow_le : (1 + k_sc ^ 2 * r ^ ((8 : ℝ) / 3)) ^ ((1 : ℝ) / 3) ≤
        (1 + k_sc ^ 2) * r ^ ((8 : ℝ) / 9) := by
      calc (1 + k_sc ^ 2 * r ^ ((8 : ℝ) / 3)) ^ ((1 : ℝ) / 3)
          ≤ ((1 + k_sc ^ 2) * r ^ ((8 : ℝ) / 3)) ^ ((1 : ℝ) / 3) :=
            Real.rpow_le_rpow (by positivity) (by nlinarith) (by positivity)
        _ = (1 + k_sc ^ 2) ^ ((1 : ℝ) / 3) * r ^ ((8 : ℝ) / 9) := by
            rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hr.le]; norm_num
        _ ≤ (1 + k_sc ^ 2) * r ^ ((8 : ℝ) / 9) := by
            gcongr; exact Real.rpow_le_self_of_one_le (by linarith [sq_nonneg k_sc]) (by norm_num)
    linarith
  have hLχ_bd : |hopfRadialDrift μ a σ r * deriv g r + (σ ^ 2 / 2) * deriv (deriv g) r| ≤
      2 * C_low * r ^ 2 := by
    have hinv3 : 1 / r ≤ r ^ 3 := (div_le_iff₀ hr).mpr (by linear_combination hr_qd)
    have hsum_le : 1 / r + r ^ 3 ≤ 2 * r ^ 3 := by linarith
    have hdr : |hopfRadialDrift μ a σ r| ≤ 2 * (|μ| + |a| + σ ^ 2 / 2) * r ^ 3 :=
      (abs_hopfRadialDrift_le_gen hr).trans (by
        rw [show 2 * (|μ| + |a| + σ ^ 2 / 2) * r ^ 3 =
            (|μ| + |a| + σ ^ 2 / 2) * (2 * r ^ 3) by ring]
        exact mul_le_mul_of_nonneg_left hsum_le (by positivity))
    have ht1 : |hopfRadialDrift μ a σ r * deriv g r| ≤
        4 * M₁ * (|μ| + |a| + σ ^ 2 / 2) * r ^ 2 := by
      rw [abs_mul]; exact (mul_le_mul hdr hd1 (abs_nonneg _) (by positivity)).trans_eq
        (by field_simp [hr.ne']; ring)
    have hinv2 : 1 / r ^ 2 ≤ r ^ 2 :=
      (div_le_iff₀ (sq_pos_of_pos hr)).mpr (by linear_combination hr_qd)
    have ht2 : |(σ ^ 2 / 2) * deriv (deriv g) r| ≤ 2 * σ ^ 2 * M₂ * r ^ 2 := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      exact ((mul_le_mul_of_nonneg_left hd2 (by positivity : 0 ≤ σ ^ 2 / 2)).trans_eq
        (by ring)).trans (mul_le_mul_of_nonneg_left hinv2 (by positivity))
    have hsum_ht : 4 * M₁ * (|μ| + |a| + σ ^ 2 / 2) * r ^ 2 + 2 * σ ^ 2 * M₂ * r ^ 2 ≤
        2 * C_low * r ^ 2 := by
      dsimp [C_low]
      rw [show 2 * (2 * M₁ * (|μ| + |a| + σ ^ 2 / 2) + 2 * σ ^ 2 * M₂) * r ^ 2 =
        4 * M₁ * (|μ| + |a| + σ ^ 2 / 2) * r ^ 2 + 4 * σ ^ 2 * M₂ * r ^ 2 by ring]
      gcongr; norm_num
    exact (abs_add_le _ _).trans ((add_le_add ht1 ht2).trans hsum_ht)
  have hF_term : |hopfAdjointFpolar b σ p *
      (hopfRadialDrift μ a σ r * deriv g r + (σ ^ 2 / 2) * deriv (deriv g) r)| ≤
      3 * (1 + k_sc ^ 2) * C_low * r ^ 3 := by
    rw [abs_mul]
    have hm := mul_le_mul hF_bd hLχ_bd (abs_nonneg _) (by positivity)
    have hp_eq : r ^ ((8 : ℝ) / 9) * r ^ 2 = r ^ ((26 : ℝ) / 9) := by
      rw [← Real.rpow_two r, ← Real.rpow_add hr]; norm_num
    have hp_le : r ^ ((26 : ℝ) / 9) ≤ r ^ 3 := by
      simpa [Real.rpow_natCast] using
        Real.rpow_le_rpow_of_exponent_le hr1.le (by norm_num : (26 : ℝ) / 9 ≤ 3)
    rw [show (3 / 2) * (1 + k_sc ^ 2) * r ^ ((8 : ℝ) / 9) * (2 * C_low * r ^ 2) =
        (3 * (1 + k_sc ^ 2) * C_low) * (r ^ ((8 : ℝ) / 9) * r ^ 2) by ring, hp_eq] at hm
    exact hm.trans ((mul_le_mul_of_nonneg_left hp_le (by positivity)).trans_eq (by ring))
  have hΓ_term : |σ ^ 2 * deriv g r * partialR (hopfAdjointFpolar b σ) p| ≤
      (8 / 3) * σ ^ 2 * M₁ := by
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg σ)]
    have hpr1 := (abs_partialR_hopfAdjointFpolar_le (σ := σ) hb p).1
    have hm := mul_le_mul (mul_le_mul_of_nonneg_left hd1 (sq_nonneg σ)) hpr1
      (abs_nonneg _) (by positivity)
    have hinv2 : 1 / r ^ 2 ≤ 1 := (div_le_one (sq_pos_of_pos hr)).mpr hr_sq
    rw [show σ ^ 2 * (2 * M₁ / r) * (4 / (3 * r)) =
        ((8 / 3) * σ ^ 2 * M₁) * (1 / r ^ 2) by ring] at hm
    exact hm.trans (mul_le_of_le_one_right (by positivity) hinv2)
  exact add_le_add hF_term hΓ_term

private lemma abs_hopfAdjointFpolar_comm_le {μ a b σ : ℝ} (hb : 0 < b)
    {M₁ M₂ : ℝ} (hM₁_nn : 0 ≤ M₁) (hM₂_nn : 0 ≤ M₂)
    {g : ℝ → ℝ} (p : Set.Ioi (0 : ℝ) × AddCircle Real.pi)
    (hd1 : |deriv g p.1.1| ≤ 2 * M₁ / p.1.1)
    (hd2 : |deriv (deriv g) p.1.1| ≤ 4 * M₂ / p.1.1 ^ 2) :
    let k_sc : ℝ := (2 * b / σ ^ 2) ^ ((1 : ℝ) / 3)
    let C_low : ℝ := 2 * M₁ * (|μ| + |a| + σ ^ 2 / 2) + 2 * σ ^ 2 * M₂
    let C_tot : ℝ := k_sc ^ 2 * C_low + (8 / 3) * σ ^ 2 * M₁ * k_sc ^ 2 +
      3 * (1 + k_sc ^ 2) * C_low + (8 / 3) * σ ^ 2 * M₁
    |hopfAdjointFpolar b σ p * (hopfRadialDrift μ a σ p.1.1 * deriv g p.1.1 +
        (σ ^ 2 / 2) * deriv (deriv g) p.1.1) +
      σ ^ 2 * deriv g p.1.1 * partialR (hopfAdjointFpolar b σ) p| ≤ C_tot * (1 + p.1.1 ^ 3) := by
  dsimp only
  set r := p.1.1; set k_sc := (2 * b / σ ^ 2) ^ ((1 : ℝ) / 3)
  set C_low := 2 * M₁ * (|μ| + |a| + σ ^ 2 / 2) + 2 * σ ^ 2 * M₂
  set C_dom1 := k_sc ^ 2 * C_low + (8 / 3) * σ ^ 2 * M₁ * k_sc ^ 2
  set C_dom2 := 3 * (1 + k_sc ^ 2) * C_low + (8 / 3) * σ ^ 2 * M₁
  have hr : 0 < r := p.1.2
  have htri := abs_add_le
    (hopfAdjointFpolar b σ p * (hopfRadialDrift μ a σ r * deriv g r +
        (σ ^ 2 / 2) * deriv (deriv g) r))
    (σ ^ 2 * deriv g r * partialR (hopfAdjointFpolar b σ) p)
  have htot_eq : C_dom1 + C_dom2 = k_sc ^ 2 * C_low + (8 / 3) * σ ^ 2 * M₁ * k_sc ^ 2 +
      3 * (1 + k_sc ^ 2) * C_low + (8 / 3) * σ ^ 2 * M₁ := by
    dsimp only [C_dom1, C_dom2]; ring
  rw [← htot_eq, add_mul]
  by_cases hr1 : r ≤ 1
  · have hle := abs_hopfAdjointFpolar_comm_le_of_le_one (μ := μ) (a := a) (σ := σ) hb hM₁_nn
      hM₂_nn p hr1 hd1 hd2
    dsimp only at hle
    have h1 : C_dom1 ≤ C_dom1 * (1 + r ^ 3) :=
      le_mul_of_one_le_right (by positivity) (by linarith [pow_nonneg hr.le 3])
    have h2 : 0 ≤ C_dom2 * (1 + r ^ 3) := by positivity
    exact htri.trans (hle.trans (by dsimp only [C_dom1, k_sc, C_low, r] at h1 ⊢; linarith))
  · push Not at hr1
    have hle := abs_hopfAdjointFpolar_comm_le_of_one_lt (μ := μ) (a := a) (σ := σ) hb hM₁_nn
      hM₂_nn p hr1 hd1 hd2
    dsimp only at hle
    have h_a1 : 3 * (1 + k_sc ^ 2) * C_low * r ^ 3 ≤
        3 * (1 + k_sc ^ 2) * C_low * (1 + r ^ 3) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h_a2 : (8 / 3) * σ ^ 2 * M₁ ≤ (8 / 3) * σ ^ 2 * M₁ * (1 + r ^ 3) :=
      le_mul_of_one_le_right (by positivity) (by linarith [pow_nonneg hr.le 3])
    have h_a : 3 * (1 + k_sc ^ 2) * C_low * r ^ 3 + (8 / 3) * σ ^ 2 * M₁ ≤
        C_dom2 * (1 + r ^ 3) := by
      dsimp [C_dom2]; rw [add_mul]; linarith
    have h_b : 0 ≤ C_dom1 * (1 + r ^ 3) := by positivity
    exact htri.trans (hle.trans (by dsimp only [k_sc, C_low, r] at h_a ⊢; linarith))

/-- Compact support on `(0, ∞) × AddCircle π` whenever `f p ≠ 0 → p.1.1 ∈ [κ₁, κ₂]` with
`0 < κ₁`. -/
theorem hasCompactSupport_of_fst_subset_Icc {κ₁ κ₂ : ℝ} (hκ₁ : 0 < κ₁)
    (f : Set.Ioi (0 : ℝ) × AddCircle Real.pi → ℝ) (hf : ∀ p, f p ≠ 0 → p.1.1 ∈ Set.Icc κ₁ κ₂) :
    HasCompactSupport f := by
  let K : Set (Set.Ioi (0 : ℝ)) := Subtype.val ⁻¹' Set.Icc κ₁ κ₂
  have hK : IsCompact K := by
    have heq : K = (fun x : Set.Icc κ₁ κ₂ ↦
        (⟨x.1, lt_of_lt_of_le hκ₁ x.2.1⟩ : Set.Ioi (0 : ℝ))) '' Set.univ := by
      ext r; exact ⟨fun hr ↦ ⟨⟨r.1, hr⟩, trivial, rfl⟩, fun ⟨x, _, hx⟩ ↦ hx ▸ x.2⟩
    rw [heq]; exact isCompact_univ.image (Continuous.subtype_mk continuous_subtype_val _)
  exact HasCompactSupport.of_support_subset_isCompact (hK.prod isCompact_univ)
    fun p hp ↦ ⟨hf p (Function.mem_support.mp hp), trivial⟩

/-- Integrability and vanishing of `∫ hopfGenerator μ a b σ (hopfAdjointFpolar b σ) dν` for any
invariant probability measure `ν` on `(0, ∞) × AddCircle π` with finite `r^{-2/3}` and `r³`
moments (`0 < b`, `0 < σ`). -/
theorem integral_hopfGenerator_hopfAdjointFpolar_eq_zero {μ a b σ : ℝ} (hb : 0 < b) (hσ : 0 < σ)
    {ν : Measure (Set.Ioi (0 : ℝ) × AddCircle Real.pi)}
    (hν : IsHopfInvariantProbMeasure μ a b σ ν)
    (hint_neg : Integrable (fun p : Set.Ioi (0 : ℝ) × AddCircle Real.pi ↦ p.1.1 ^ (-(2 : ℝ) / 3)) ν)
    (hint_cube : Integrable (fun p : Set.Ioi (0 : ℝ) × AddCircle Real.pi ↦ p.1.1 ^ 3) ν) :
    Integrable (hopfGenerator μ a b σ (hopfAdjointFpolar b σ)) ν ∧
      ∫ p, hopfGenerator μ a b σ (hopfAdjointFpolar b σ) p ∂ν = 0 := by
  let _ : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  let F := hopfAdjointFpolar b σ
  have hF_smooth : IsHopfSmooth 2 F := (isHopfSmooth_hopfAdjointFpolar b σ).of_le (by simp)
  have hLF_cont : Continuous (hopfGenerator μ a b σ F) := hF_smooth.continuous_hopfGenerator μ a b σ
  have hint_const : Integrable (fun _ : Set.Ioi (0 : ℝ) × AddCircle Real.pi ↦ (1 : ℝ)) ν :=
    integrable_const 1
  have hint_r23 : Integrable (fun p : Set.Ioi (0 : ℝ) × AddCircle Real.pi ↦
    p.1.1 ^ ((2 : ℝ) / 3)) ν :=
    (hint_const.add hint_cube).mono'
      ((continuous_subtype_val.comp continuous_fst).rpow_const fun _ ↦
        Or.inr (by positivity)).aestronglyMeasurable
      (ae_of_all _ fun p ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg p.1.2.le _)]
        exact rpow_le_one_add_cube p.1.2 (by norm_num) (by norm_num))
  have hint_sq : Integrable (fun p : Set.Ioi (0 : ℝ) × AddCircle Real.pi ↦ p.1.1 ^ 2) ν :=
    (hint_const.add hint_cube).mono'
      ((continuous_subtype_val.comp continuous_fst).pow 2).aestronglyMeasurable
      (ae_of_all _ fun p ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg p.1.1), ← Real.rpow_two p.1.1]
        exact rpow_le_one_add_cube (γ := 2) p.1.2 (by norm_num) (by norm_num))
  have hLF_int : Integrable (hopfGenerator μ a b σ F) ν := by
    let cQ : ℝ := 2 * |a| + Real.sqrt (a ^ 2 + b ^ 2)
    let c23 : ℝ := (2 * b * σ) ^ ((2 : ℝ) / 3) + |a| * σ / (2 * b * σ) ^ ((1 : ℝ) / 3)
    let c_neg : ℝ := 59 * σ * (2 * b * σ) ^ ((1 : ℝ) / 3) / 36
    let c_sq : ℝ := cQ + 2 * |a| + (7 / 3) * |a|
    let c_0 : ℝ := |μ| + (7 / 3) * |μ|
    have hdom : Integrable (fun p : Set.Ioi (0 : ℝ) × AddCircle Real.pi ↦
        c_0 + c_neg * p.1.1 ^ (-(2 : ℝ) / 3) + c23 * p.1.1 ^ ((2 : ℝ) / 3) + c_sq * p.1.1 ^ 2) ν :=
      (((integrable_const c_0).add (hint_neg.const_mul c_neg)).add (hint_r23.const_mul c23)).add
        (hint_sq.const_mul c_sq)
    refine hdom.mono' hLF_cont.aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_eq_abs]
    have hp_pos : 0 < p.1.1 := p.1.2
    have herr := abs_hopfQ_sub_hopfGenerator_hopfAdjointFpolar_le_abs μ a hb hσ p
    have hQ : |hopfQ μ a b p| ≤ |μ| + cQ * p.1.1 ^ 2 := by
      have hlo := hopfQ_ge μ a b p; have hhi := hopfQ_le μ a b p
      rw [abs_le]; constructor <;>
        nlinarith [le_abs_self μ, neg_abs_le μ, le_abs_self a, neg_abs_le a, sq_nonneg p.1.1]
    have hPhi : |(2 * b * σ * p.1.1) ^ ((2 : ℝ) / 3) * hopfShearPhiPolar b σ p| ≤
        (2 * b * σ) ^ ((2 : ℝ) / 3) * p.1.1 ^ ((2 : ℝ) / 3) := by
      have h1 : 0 ≤ (2 * b * σ) ^ ((2 : ℝ) / 3) := Real.rpow_nonneg (by positivity) _
      have h2 : 0 ≤ p.1.1 ^ ((2 : ℝ) / 3) := Real.rpow_nonneg hp_pos.le _
      rw [abs_mul, Real.mul_rpow (by positivity) hp_pos.le, abs_of_nonneg (mul_nonneg h1 h2)]
      exact mul_le_of_le_one_right (mul_nonneg h1 h2) (abs_hopfShearPhiPolar_le_one b σ p)
    have hW : |2 * a * p.1.1 ^ 2 * hopfShearWeightPolar b σ p| ≤ 2 * |a| * p.1.1 ^ 2 := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos zero_lt_two, abs_of_nonneg (sq_nonneg p.1.1),
        abs_of_nonneg (hopfShearWeightPolar_nonneg b σ p)]
      exact mul_le_of_le_one_right (by positivity) (hopfShearWeightPolar_le_one b σ p)
    have hmu : |μ - a * p.1.1 ^ 2| ≤ |μ| + |a| * p.1.1 ^ 2 :=
      (abs_sub μ (a * p.1.1 ^ 2)).trans_eq (by rw [abs_mul, abs_of_nonneg (sq_nonneg p.1.1)])
    have hsplit : hopfGenerator μ a b σ F p =
        hopfQ μ a b p - (2 * b * σ * p.1.1) ^ ((2 : ℝ) / 3) * hopfShearPhiPolar b σ p +
          2 * a * p.1.1 ^ 2 * hopfShearWeightPolar b σ p -
          (hopfQ μ a b p - hopfGenerator μ a b σ F p -
            (2 * b * σ * p.1.1) ^ ((2 : ℝ) / 3) * hopfShearPhiPolar b σ p +
            2 * a * p.1.1 ^ 2 * hopfShearWeightPolar b σ p) := by ring
    rw [hsplit]
    have htri1 := abs_sub
      (hopfQ μ a b p - (2 * b * σ * p.1.1) ^ ((2 : ℝ) / 3) * hopfShearPhiPolar b σ p +
        2 * a * p.1.1 ^ 2 * hopfShearWeightPolar b σ p)
      (hopfQ μ a b p - hopfGenerator μ a b σ F p -
        (2 * b * σ * p.1.1) ^ ((2 : ℝ) / 3) * hopfShearPhiPolar b σ p +
        2 * a * p.1.1 ^ 2 * hopfShearWeightPolar b σ p)
    have htri2 := abs_add_le
      (hopfQ μ a b p - (2 * b * σ * p.1.1) ^ ((2 : ℝ) / 3) * hopfShearPhiPolar b σ p)
      (2 * a * p.1.1 ^ 2 * hopfShearWeightPolar b σ p)
    have htri3 := abs_sub (hopfQ μ a b p)
      ((2 * b * σ * p.1.1) ^ ((2 : ℝ) / 3) * hopfShearPhiPolar b σ p)
    have hrpow_id1 : 59 * σ * (2 * b * σ) ^ ((1 : ℝ) / 3) / (36 * p.1.1 ^ ((2 : ℝ) / 3)) =
        c_neg * p.1.1 ^ (-(2 : ℝ) / 3) := by
      rw [show -(2 : ℝ) / 3 = -((2 : ℝ) / 3) by ring, Real.rpow_neg hp_pos.le]; dsimp [c_neg]; ring
    have hrpow_id2 : |a| * σ * p.1.1 ^ ((2 : ℝ) / 3) / (2 * b * σ) ^ ((1 : ℝ) / 3) =
        (|a| * σ / (2 * b * σ) ^ ((1 : ℝ) / 3)) * p.1.1 ^ ((2 : ℝ) / 3) := by ring
    dsimp only [c_0, c23, c_sq]; linarith
  refine ⟨hLF_int, ?_⟩
  let h_rad : ℕ → ℝ → ℝ := fun n r ↦
    Real.smoothTransition (((n : ℝ) + 2) * r - 1) * Real.smoothTransition (2 - r / ((n : ℝ) + 2))
  let χ : ℕ → Set.Ioi (0 : ℝ) × AddCircle Real.pi → ℝ := fun n p ↦ h_rad n p.1.1
  have hχ_ev_one : ∀ r : ℝ, 0 < r → ∃ N : ℕ, ∀ n ≥ N, h_rad n =ᶠ[𝓝 r] fun _ ↦ 1 := by
    intro r hr; obtain ⟨N₁, hN₁⟩ := exists_nat_gt (2 / r); obtain ⟨N₂, hN₂⟩ := exists_nat_gt r
    refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
    have hn1 : 2 / r < (n : ℝ) + 2 :=
      lt_of_lt_of_le hN₁ (by exact_mod_cast le_trans (le_max_left N₁ N₂) (hn.trans (Nat.le_add_right
        n 2)))
    have hn2 : r < (n : ℝ) + 2 :=
      lt_of_lt_of_le hN₂ (by exact_mod_cast le_trans (le_max_right N₁ N₂) (hn.trans
        (Nat.le_add_right n 2)))
    exact (radialExhaustion_prop n).2.2.2 r
      ((div_lt_iff₀ (by positivity)).mpr (by linarith [(div_lt_iff₀ hr).mp hn1])) hn2
  have hχ_smooth : ∀ n, IsHopfSmooth 2 (χ n) := fun n ↦
    isHopfSmooth_fst_comp ((radialExhaustion_prop n).1.contDiffOn.of_le (by simp))
  have hχ_supp : ∀ n, HasCompactSupport (χ n) := fun n ↦
    hasCompactSupport_of_fst_subset_Icc (by positivity) (χ n) fun p hp ↦
      (radialExhaustion_prop n).2.1 (subset_tsupport _ fun hz ↦ hp (by dsimp only [χ]; exact hz))
  have hLχF_int : ∀ n, Integrable (hopfGenerator μ a b σ (χ n * F)) ν := fun n ↦
    (((hχ_smooth n).mul hF_smooth).continuous_hopfGenerator μ a b σ).integrable_of_hasCompactSupport
      (HasCompactSupport.hopfGenerator μ a b σ (hχ_supp n).mul_right)
  have h_core : ∀ n, ∫ p, hopfGenerator μ a b σ (χ n * F) p ∂ν = 0 := fun n ↦
    hν.integral_hopfGenerator_eq_zero ((hχ_smooth n).mul hF_smooth) (hχ_supp n).mul_right
  have hχ_meas : ∀ n, AEStronglyMeasurable (χ n) ν := fun n ↦
    (hχ_smooth n).continuous.aestronglyMeasurable
  have hχ_bound : ∃ M : ℝ, ∀ n, ∀ᵐ p ∂ν, |χ n p| ≤ M := ⟨1, fun n ↦ ae_of_all _ fun p ↦ by
    obtain ⟨h0, h1⟩ := (radialExhaustion_prop n).2.2.1 p.1.1
    exact (abs_of_nonneg h0).symm ▸ h1⟩
  have hχ_lim : ∀ᵐ p ∂ν, Tendsto (fun n ↦ χ n p) atTop (𝓝 1) := ae_of_all _ fun p ↦ by
    obtain ⟨N, hN⟩ := hχ_ev_one p.1.1 p.1.2
    exact tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn ↦
      (hN n hn).self_of_nhds.symm⟩)
  obtain ⟨M₁, M₂, hM₁_nn, hM₂_nn, hM₁, hM₂⟩ := exists_smoothTransition_deriv_bounds
  let k_sc : ℝ := (2 * b / σ ^ 2) ^ ((1 : ℝ) / 3)
  let C_low : ℝ := 2 * M₁ * (|μ| + |a| + σ ^ 2 / 2) + 2 * σ ^ 2 * M₂
  let C_tot : ℝ := k_sc ^ 2 * C_low + (8 / 3) * σ ^ 2 * M₁ * k_sc ^ 2 +
    3 * (1 + k_sc ^ 2) * C_low + (8 / 3) * σ ^ 2 * M₁
  let dom : Set.Ioi (0 : ℝ) × AddCircle Real.pi → ℝ := fun p ↦ C_tot * (1 + p.1.1 ^ 3)
  have hdom_int : Integrable dom ν := (hint_const.add hint_cube).const_mul C_tot
  have hcomm_eq : ∀ n p, hopfGenerator μ a b σ (χ n * F) p - χ n p * hopfGenerator μ a b σ F p =
      F p * (hopfRadialDrift μ a σ p.1.1 * deriv (h_rad n) p.1.1 +
        (σ ^ 2 / 2) * deriv (deriv (h_rad n)) p.1.1) +
      σ ^ 2 * deriv (h_rad n) p.1.1 * partialR F p := fun n p ↦ by
    have h1 : (1 / 2 : ℝ) * (hopfGenerator μ a b σ (χ n * F) p -
        χ n p * hopfGenerator μ a b σ F p -
        F p * hopfGenerator μ a b σ (χ n) p) =
        bilinearCarreDuChamp (hopfGenerator μ a b σ) (χ n) F p := by
      rw [bilinearCarreDuChamp_apply]
    rw [bilinearCarreDuChamp_hopfGenerator μ a b σ (hχ_smooth n) hF_smooth p,
      hopfGenerator_fst_comp, diffusionGenerator_apply, partialPsi_fst_comp,
          partialR_fst_comp] at h1
    linarith
  have hcomm_tend : Tendsto (fun n ↦ ∫ p, (hopfGenerator μ a b σ (χ n * F) p -
      χ n p * hopfGenerator μ a b σ F p) ∂ν) atTop (𝓝 0) := by
    have hz_int : (0 : ℝ) = ∫ _ : Set.Ioi (0 : ℝ) × AddCircle Real.pi, (0 : ℝ) ∂ν := by simp
    conv_rhs => rw [hz_int]
    refine tendsto_integral_of_dominated_convergence dom
      (fun n ↦ (hLχF_int n).1.sub ((hχ_meas n).mul hLF_int.1)) hdom_int (fun n ↦ ae_of_all _ fun p ↦
        ?_)
      (ae_of_all _ fun p ↦ ?_)
    · rw [Real.norm_eq_abs, hcomm_eq n p]
      obtain ⟨hd1, hd2⟩ := radialExhaustion_deriv_bounds M₁ M₂ hM₁_nn hM₂_nn hM₁ hM₂ n p.1.2
      exact abs_hopfAdjointFpolar_comm_le hb hM₁_nn hM₂_nn p hd1 hd2
    · obtain ⟨N, hN⟩ := hχ_ev_one p.1.1 p.1.2
      refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
      have hev := hN n hn
      have hd1 : deriv (h_rad n) p.1.1 = 0 := by rw [hev.deriv_eq]; simp
      have hd2 : deriv (deriv (h_rad n)) p.1.1 = 0 := by rw [hev.deriv.deriv_eq]; simp
      dsimp only; rw [hcomm_eq n p, hd1, hd2]; ring
  exact ProbabilityTheory.integral_eq_zero_of_cutoff_commutator hLF_int hLχF_int h_core hχ_meas
    hχ_bound hχ_lim hcomm_tend

/-- Vanishing of `∫ hopfGenerator μ a b σ (hopfAdjointFpolar b σ) dν` whenever `ν` is an invariant
probability measure whose radial marginal is `radialMeasure μ a σ` (`0 < b`, `0 < σ`, and
`0 < a ∨ a = 0 ∧ μ < 0`). -/
theorem integral_hopfGenerator_hopfAdjointFpolar_eq_zero_of_map_fst {μ a b σ : ℝ}
    (hb : 0 < b) (hσ : 0 < σ) (ha_rec : 0 < a ∨ a = 0 ∧ μ < 0)
    {ν : Measure (Set.Ioi (0 : ℝ) × AddCircle Real.pi)}
    (hν : IsHopfInvariantProbMeasure μ a b σ ν)
    (hfst : Measure.map Prod.fst ν = radialMeasure μ a σ) :
    Integrable (hopfGenerator μ a b σ (hopfAdjointFpolar b σ)) ν ∧
      ∫ p, hopfGenerator μ a b σ (hopfAdjointFpolar b σ) p ∂ν = 0 := by
  have hint_neg : Integrable (fun p : Set.Ioi (0 : ℝ) × AddCircle Real.pi ↦
    p.1.1 ^ (-(2 : ℝ) / 3)) ν :=
    integrable_fst_of_map_fst hfst
      (integrable_rpow_radialMeasure_of_nonneg_a (μ := μ) hσ ha_rec (by norm_num))
  have hint_cube_r : Integrable (fun r : Set.Ioi (0 : ℝ) ↦ r.1 ^ (3 : ℕ)) (radialMeasure μ a σ) :=
    (integrable_rpow_radialMeasure_of_nonneg_a (μ := μ) (γ := 3) hσ ha_rec (by norm_num)).congr
      (ae_of_all _ fun r ↦ by simp)
  have hint_cube : Integrable (fun p : Set.Ioi (0 : ℝ) × AddCircle Real.pi ↦ p.1.1 ^ 3) ν :=
    integrable_fst_of_map_fst hfst hint_cube_r
  exact integral_hopfGenerator_hopfAdjointFpolar_eq_zero hb hσ hν hint_neg hint_cube

/-- Integrability of `p ↦ p.1.1^{2/3} * hopfShearPhiPolar b σ p` under any measure with radial
marginal `radialMeasure μ a σ`. -/
theorem integrable_rpow_two_thirds_mul_hopfShearPhiPolar_of_map_fst {μ a b σ : ℝ}
    (hb : 0 < b) (hσ : 0 < σ) (ha_rec : 0 < a ∨ a = 0 ∧ μ < 0)
    {ν : Measure (Set.Ioi (0 : ℝ) × AddCircle Real.pi)}
    (hfst : Measure.map Prod.fst ν = radialMeasure μ a σ) :
    Integrable (fun p : Set.Ioi (0 : ℝ) × AddCircle Real.pi ↦
      p.1.1 ^ ((2 : ℝ) / 3) * hopfShearPhiPolar b σ p) ν := by
  have hr23 := integrable_fst_of_map_fst hfst
    (integrable_rpow_radialMeasure_of_nonneg_a hσ ha_rec (by norm_num : -(2 : ℝ) < (2 : ℝ) / 3))
  refine hr23.mono'
    ((((continuous_subtype_val.comp continuous_fst).rpow_const fun _ ↦ Or.inr (by positivity)).mul
      (continuous_hopfShearPhiPolar hb hσ)).aestronglyMeasurable) (ae_of_all _ fun p ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg p.1.2.le _)]
  exact mul_le_of_le_one_right (Real.rpow_nonneg p.1.2.le _) (abs_hopfShearPhiPolar_le_one b σ p)

/-- Integrability of `p ↦ p.1.1² * hopfShearWeightPolar b σ p` under any measure with radial
marginal `radialMeasure μ a σ`. -/
theorem integrable_sq_mul_hopfShearWeightPolar_of_map_fst {μ a b σ : ℝ}
    (hb : 0 < b) (hσ : 0 < σ) (ha_rec : 0 < a ∨ a = 0 ∧ μ < 0)
    {ν : Measure (Set.Ioi (0 : ℝ) × AddCircle Real.pi)}
    (hfst : Measure.map Prod.fst ν = radialMeasure μ a σ) :
    Integrable (fun p : Set.Ioi (0 : ℝ) × AddCircle Real.pi ↦
      p.1.1 ^ 2 * hopfShearWeightPolar b σ p) ν := by
  have hr2 := integrable_fst_of_map_fst hfst (integrable_sq_radialMeasure_of_nonneg_a hσ ha_rec)
  refine hr2.mono'
    ((((continuous_subtype_val.comp continuous_fst).pow 2).mul
      (continuous_hopfShearWeightPolar hb hσ)).aestronglyMeasurable) (ae_of_all _ fun p ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg p.1.1),
    abs_of_nonneg (hopfShearWeightPolar_nonneg b σ p)]
  exact mul_le_of_le_one_right (sq_nonneg p.1.1) (hopfShearWeightPolar_le_one b σ p)

/-- First-step polar–Riccati adjoint integral estimate for any invariant probability measure `ν`
on `(0, ∞) × AddCircle π` with radial marginal `radialMeasure μ a σ`. -/
theorem abs_integral_hopfQ_sub_shearPhi_add_weight_le {μ a b σ : ℝ}
    (ha : 0 ≤ a) (hb : 0 < b) (hσ : 0 < σ) (ha_rec : 0 < a ∨ a = 0 ∧ μ < 0)
    {ν : Measure (Set.Ioi (0 : ℝ) × AddCircle Real.pi)}
    (hν : IsHopfInvariantProbMeasure μ a b σ ν)
    (hfst : Measure.map Prod.fst ν = radialMeasure μ a σ) :
    |(∫ p, hopfQ μ a b p ∂ν) -
        (2 * b * σ) ^ ((2 : ℝ) / 3) *
          (∫ p, p.1.1 ^ ((2 : ℝ) / 3) * hopfShearPhiPolar b σ p ∂ν) +
        2 * a * (∫ p, p.1.1 ^ 2 * hopfShearWeightPolar b σ p ∂ν)| ≤
      (59 * σ * (2 * b * σ) ^ ((1 : ℝ) / 3) / 36) *
          (∫ r : Set.Ioi (0 : ℝ), r.1 ^ (-(2 : ℝ) / 3) ∂(radialMeasure μ a σ)) +
        (a * σ / (2 * b * σ) ^ ((1 : ℝ) / 3)) *
          (∫ r : Set.Ioi (0 : ℝ), r.1 ^ ((2 : ℝ) / 3) ∂(radialMeasure μ a σ)) +
        (7 / 3) * (∫ r : Set.Ioi (0 : ℝ), |μ - a * r.1 ^ 2| ∂(radialMeasure μ a σ)) := by
  let _ : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  let _ : IsProbabilityMeasure (radialMeasure μ a σ) :=
    isProbabilityMeasure_radialMeasure_of_nonneg_a hσ ha_rec
  have hQ_int := integrable_hopfQ_of_map_fst_eq_radialMeasure μ b hσ ha_rec hfst
  obtain ⟨hLF_int, hLF_zero⟩ :=
    integral_hopfGenerator_hopfAdjointFpolar_eq_zero_of_map_fst hb hσ ha_rec hν hfst
  have hPhi_int := integrable_rpow_two_thirds_mul_hopfShearPhiPolar_of_map_fst hb hσ ha_rec hfst
  have hW_int := integrable_sq_mul_hopfShearWeightPolar_of_map_fst hb hσ ha_rec hfst
  have hneg_rad :=
    integrable_rpow_radialMeasure_of_nonneg_a hσ ha_rec (by norm_num : -(2 : ℝ) < -(2 : ℝ) / 3)
  have h23_rad :=
    integrable_rpow_radialMeasure_of_nonneg_a hσ ha_rec (by norm_num : -(2 : ℝ) < (2 : ℝ) / 3)
  have hdiff_rad : Integrable (fun r : Set.Ioi (0 : ℝ) ↦ |μ - a * r.1 ^ 2|) (radialMeasure μ a σ) :=
    ((integrable_const μ).sub ((integrable_sq_radialMeasure_of_nonneg_a hσ ha_rec).const_mul a)).abs
  have hPhi_int' : Integrable (fun p : Set.Ioi (0 : ℝ) × AddCircle Real.pi ↦
      (2 * b * σ * p.1.1) ^ ((2 : ℝ) / 3) * hopfShearPhiPolar b σ p) ν :=
    (hPhi_int.const_mul ((2 * b * σ) ^ ((2 : ℝ) / 3))).congr
      (ae_of_all _ fun p ↦ by dsimp only; rw [Real.mul_rpow (by positivity) p.1.2.le]; ring)
  have hW_int' : Integrable (fun p : Set.Ioi (0 : ℝ) × AddCircle Real.pi ↦
      2 * a * p.1.1 ^ 2 * hopfShearWeightPolar b σ p) ν :=
    (hW_int.const_mul (2 * a)).congr (ae_of_all _ fun _ ↦ by dsimp only; ring)
  let errF : Set.Ioi (0 : ℝ) × AddCircle Real.pi → ℝ := fun p ↦
    hopfQ μ a b p - hopfGenerator μ a b σ (hopfAdjointFpolar b σ) p -
      (2 * b * σ * p.1.1) ^ ((2 : ℝ) / 3) * hopfShearPhiPolar b σ p +
      2 * a * p.1.1 ^ 2 * hopfShearWeightPolar b σ p
  have herr_int : Integrable errF ν := ((hQ_int.sub hLF_int).sub hPhi_int').add hW_int'
  have hlhs_eq : (∫ p, errF p ∂ν) =
      (∫ p, hopfQ μ a b p ∂ν) -
        (2 * b * σ) ^ ((2 : ℝ) / 3) *
          (∫ p, p.1.1 ^ ((2 : ℝ) / 3) * hopfShearPhiPolar b σ p ∂ν) +
        2 * a * (∫ p, p.1.1 ^ 2 * hopfShearWeightPolar b σ p ∂ν) := by
    have hPhi_eq : (∫ p, (2 * b * σ * p.1.1) ^ ((2 : ℝ) / 3) * hopfShearPhiPolar b σ p ∂ν) =
        (2 * b * σ) ^ ((2 : ℝ) / 3) * (∫ p, p.1.1 ^ ((2 : ℝ) / 3) * hopfShearPhiPolar b σ p ∂ν) :=
          by
      rw [← integral_const_mul]; exact integral_congr_ae (ae_of_all _ fun p ↦ by
        dsimp only; rw [Real.mul_rpow (by positivity) p.1.2.le]; ring)
    have hW_eq : (∫ p, 2 * a * p.1.1 ^ 2 * hopfShearWeightPolar b σ p ∂ν) =
        2 * a * (∫ p, p.1.1 ^ 2 * hopfShearWeightPolar b σ p ∂ν) := by
      rw [← integral_const_mul]; exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)
    have h1 := integral_add ((hQ_int.sub hLF_int).sub hPhi_int') hW_int'
    have h2 := integral_sub (hQ_int.sub hLF_int) hPhi_int'
    have h3 := integral_sub hQ_int hLF_int
    simp only [Pi.sub_apply] at h1 h2 h3
    dsimp only [errF]; linarith
  let c1 : ℝ := 59 * σ * (2 * b * σ) ^ ((1 : ℝ) / 3) / 36
  let c2 : ℝ := a * σ / (2 * b * σ) ^ ((1 : ℝ) / 3)
  let rhs_rad : Set.Ioi (0 : ℝ) → ℝ := fun r ↦
    c1 * r.1 ^ (-(2 : ℝ) / 3) + c2 * r.1 ^ ((2 : ℝ) / 3) + (7 / 3) * |μ - a * r.1 ^ 2|
  have hrhs_rad_int : Integrable rhs_rad (radialMeasure μ a σ) :=
    ((hneg_rad.const_mul c1).add (h23_rad.const_mul c2)).add (hdiff_rad.const_mul (7 / 3))
  have hmono : (∫ p, |errF p| ∂ν) ≤ ∫ p, rhs_rad p.1 ∂ν := by
    refine integral_mono herr_int.abs (integrable_fst_of_map_fst hfst hrhs_rad_int) fun p ↦ ?_
    refine (abs_hopfQ_sub_hopfGenerator_hopfAdjointFpolar_le μ ha hb hσ p).trans_eq ?_
    dsimp [rhs_rad, c1, c2]; rw [show -(2 : ℝ) / 3 =
        -((2 : ℝ) / 3) by ring, Real.rpow_neg p.1.2.le]; ring
  have hrhs_eq : (∫ p, rhs_rad p.1 ∂ν) =
      c1 * (∫ r : Set.Ioi (0 : ℝ), r.1 ^ (-(2 : ℝ) / 3) ∂(radialMeasure μ a σ)) +
        c2 * (∫ r : Set.Ioi (0 : ℝ), r.1 ^ ((2 : ℝ) / 3) ∂(radialMeasure μ a σ)) +
        (7 / 3) * (∫ r : Set.Ioi (0 : ℝ), |μ - a * r.1 ^ 2| ∂(radialMeasure μ a σ)) := by
    rw [integral_fst_of_map_fst hfst hrhs_rad_int]
    have ha1 := integral_add ((hneg_rad.const_mul c1).add (h23_rad.const_mul c2))
      (hdiff_rad.const_mul (7 / 3))
    have ha2 := integral_add (hneg_rad.const_mul c1) (h23_rad.const_mul c2)
    simp only [Pi.add_apply, integral_const_mul] at ha1 ha2
    dsimp only [rhs_rad]; linarith
  rw [← hlhs_eq]; exact (abs_integral_le_integral_abs).trans (hmono.trans_eq hrhs_eq)


end Papers.arxiv_2312_03962

end
