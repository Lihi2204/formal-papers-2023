module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Le Gong, Shiying Li, Naqib Sad Pathan,
   Mohammad Shifat-E-Rabbi, Gustavo K. Rohde, Abu Hasnat Mohammad Rubaiyat, Sumati Thareja, "The
   Radon Signed Cumulative Distribution Transform and its applications in classification of
   Signed Images", arXiv:2307.15339 (v1), https://arxiv.org/abs/2307.15339. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.MeasureTheory.Function.L2Space
public import Papers.arxiv_2307_15339.Scdt

/-!
# One-Dimensional Signed Wasserstein Metric and Hilbert Isometry

This module formalizes Definition 2.4 (eq. (2.19)) and
Lemma 2.5 from Section 2.5 of `arXiv:2307.15339v1` under standard Lean
axioms:

1. **Signed Wasserstein metric**: `unsignedWassersteinSq`, `signedWassersteinDistSq`, and
   `signedWassersteinDist` (`D_S`), together with nonnegativity, symmetry, triangle inequality,
   and definiteness up to Lebesgue-a.e. equality.
2. **SCDT Hilbert isometry**: `ScdtSliceHilbert` (`L²(μ_r) × ℝ`), `ScdtHilbert`
   (`(L²(μ_r) × ℝ)²`), `cdtToLp`, `toScdtHilbert`, integral isometry
   `signedWassersteinDist_sq_eq_integral` and `signedWassersteinDist_sq_eq_weighted_integral`,
   and Hilbert norm isometry `signedWassersteinDist_eq_norm_sub`.

## Main declarations

- `Papers.«arxiv-2307.15339».unsignedWassersteinSq`,
  `Papers.«arxiv-2307.15339».signedWassersteinDistSq`,
  `Papers.«arxiv-2307.15339».signedWassersteinDist`
- `Papers.«arxiv-2307.15339».ScdtSliceHilbert`, `Papers.«arxiv-2307.15339».ScdtHilbert`,
  `Papers.«arxiv-2307.15339».toScdtHilbert`
- `Papers.«arxiv-2307.15339».signedWassersteinDist_sq_eq_integral`,
  `Papers.«arxiv-2307.15339».signedWassersteinDist_sq_eq_weighted_integral`,
  `Papers.«arxiv-2307.15339».signedWassersteinDist_eq_norm_sub`,
  `Papers.«arxiv-2307.15339».signedWassersteinDist_triangle`,
  `Papers.«arxiv-2307.15339».signedWassersteinDist_eq_zero_iff`

## Source correspondence

- `arXiv:2307.15339v1`, Section 2.5 (`main.tex:547–579`): Definition 2.4
  (eq. (2.19)) and Lemma 2.5.

-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2307_15339

section SignedWassersteinAndHilbert

/-- Unsigned Wasserstein-2 discrepancy `D_{W^2}^2(p, q) = W_2^2(μ_p, μ_q) + (∫ p - ∫ q)^2`
between two nonnegative densities `p, q : ℝ → ℝ` (with `Measure.dirac 0` convention at zero
mass). -/
@[nolint defsWithUnderscore]
noncomputable def unsignedWassersteinSq (p q : ℝ → ℝ) : ℝ :=
  (TauCeti.wassersteinEDist 2 (normDensityMeasure p) (normDensityMeasure q)).toReal ^ 2 +
    ((∫ u : ℝ, p u) - ∫ u : ℝ, q u) ^ 2

/-- Definitional unfolding of `unsignedWassersteinSq`. -/
theorem unsignedWassersteinSq_def (p q : ℝ → ℝ) :
    unsignedWassersteinSq p q =
      (TauCeti.wassersteinEDist 2 (normDensityMeasure p) (normDensityMeasure q)).toReal ^ 2 +
        ((∫ u : ℝ, p u) - ∫ u : ℝ, q u) ^ 2 := by rfl

/-- Squared Signed Wasserstein distance `D_S^2(s₁, s₂) = D_{W^2}^2(s₁⁺, s₂⁺) + D_{W^2}^2(s₁⁻, s₂⁻)`
(Definition 2.4, eq. (2.19)). -/
@[nolint defsWithUnderscore]
noncomputable def signedWassersteinDistSq (s₁ s₂ : ℝ → ℝ) : ℝ :=
  unsignedWassersteinSq (posPart s₁) (posPart s₂) +
    unsignedWassersteinSq (negPart s₁) (negPart s₂)

/-- Definitional unfolding of `signedWassersteinDistSq`. -/
theorem signedWassersteinDistSq_def (s₁ s₂ : ℝ → ℝ) :
    signedWassersteinDistSq s₁ s₂ =
      unsignedWassersteinSq (posPart s₁) (posPart s₂) +
        unsignedWassersteinSq (negPart s₁) (negPart s₂) := by rfl

/-- Signed Wasserstein distance `D_S(s₁, s₂)` between two 1D signed signals
(eq. (2.19)). -/
@[nolint defsWithUnderscore]
noncomputable def signedWassersteinDist (s₁ s₂ : ℝ → ℝ) : ℝ :=
  Real.sqrt (signedWassersteinDistSq s₁ s₂)

/-- Definitional unfolding of `signedWassersteinDist`. -/
theorem signedWassersteinDist_def (s₁ s₂ : ℝ → ℝ) :
    signedWassersteinDist s₁ s₂ = Real.sqrt (signedWassersteinDistSq s₁ s₂) := by rfl

/-- Nonnegativity of `signedWassersteinDistSq s₁ s₂`. -/
theorem signedWassersteinDistSq_nonneg (s₁ s₂ : ℝ → ℝ) : 0 ≤ signedWassersteinDistSq s₁ s₂ := by
  rw [signedWassersteinDistSq_def, unsignedWassersteinSq_def, unsignedWassersteinSq_def]
  positivity

/-- Nonnegativity of `signedWassersteinDist s₁ s₂`. -/
theorem signedWassersteinDist_nonneg (s₁ s₂ : ℝ → ℝ) : 0 ≤ signedWassersteinDist s₁ s₂ :=
  Real.sqrt_nonneg _

/-- Squared Signed Wasserstein identity for `signedWassersteinDist`. -/
theorem sq_signedWassersteinDist (s₁ s₂ : ℝ → ℝ) :
    signedWassersteinDist s₁ s₂ ^ 2 = signedWassersteinDistSq s₁ s₂ :=
  Real.sq_sqrt (signedWassersteinDistSq_nonneg s₁ s₂)

/-- Single-sign component Hilbert space `L²(μ_r) × ℝ` with Euclidean product `ℓ²` norm. -/
@[nolint defsWithUnderscore]
abbrev ScdtSliceHilbert (r : ℝ → ℝ) := WithLp 2 (Lp ℝ 2 (normDensityMeasure r) × ℝ)

/-- Target Hilbert space `(L²(μ_r) × ℝ)²` for the 1D SCDT isometric embedding. -/
@[nolint defsWithUnderscore]
abbrev ScdtHilbert (r : ℝ → ℝ) := WithLp 2 (ScdtSliceHilbert r × ScdtSliceHilbert r)

/-- Canonical `L²(μ_r)` embedding of `cdt1D p r` (defaulting to `0` when outside `MemLp 2`). -/
@[nolint defsWithUnderscore]
noncomputable def cdtToLp (p r : ℝ → ℝ) : Lp ℝ 2 (normDensityMeasure r) := by
  classical
  exact if h : MemLp (cdt1D p r) 2 (normDensityMeasure r) then h.toLp (cdt1D p r) else 0

/-- When `cdt1D p r` lies in `L²(μ_r)`, `cdtToLp p r` equals `MemLp.toLp`. -/
theorem cdtToLp_eq_toLp_of_memLp {p r : ℝ → ℝ}
    (h : MemLp (cdt1D p r) 2 (normDensityMeasure r)) :
    cdtToLp p r = h.toLp (cdt1D p r) := by
  unfold cdtToLp
  classical
  split_ifs with h'
  · rfl
  · exact absurd h h'

/-- When `cdt1D p r` does not lie in `L²(μ_r)`, `cdtToLp p r` equals `0`. -/
theorem cdtToLp_eq_zero {p r : ℝ → ℝ}
    (h : ¬ MemLp (cdt1D p r) 2 (normDensityMeasure r)) :
    cdtToLp p r = 0 := by
  unfold cdtToLp
  classical
  split_ifs with h'
  · exact absurd h' h
  · rfl

/-- On signals with finite second moment, `cdtToLp p r` coincides with `MemLp.toLp`. -/
theorem cdtToLp_eq_toLp {p r : ℝ → ℝ} (hp_nonneg : ∀ t, 0 ≤ p t) (hp_int : Integrable p)
    (hp_mom : Integrable (fun t : ℝ ↦ p t * t ^ 2)) (hr_nonneg : ∀ t, 0 ≤ r t)
    (hr_int : Integrable r) (hr_pos : 0 < ∫ u : ℝ, r u) :
    cdtToLp p r =
      (memLp_cdt1D_two hp_nonneg hp_int hp_mom hr_nonneg hr_int hr_pos).toLp (cdt1D p r) :=
  cdtToLp_eq_toLp_of_memLp (memLp_cdt1D_two hp_nonneg hp_int hp_mom hr_nonneg hr_int hr_pos)

private lemma norm_sq_cdtToLp_sub {p₁ p₂ r : ℝ → ℝ}
    (hp₁_nonneg : ∀ t, 0 ≤ p₁ t) (hp₁_int : Integrable p₁)
    (hp₁_mom : Integrable (fun t : ℝ ↦ p₁ t * t ^ 2))
    (hp₂_nonneg : ∀ t, 0 ≤ p₂ t) (hp₂_int : Integrable p₂)
    (hp₂_mom : Integrable (fun t : ℝ ↦ p₂ t * t ^ 2))
    (hr_nonneg : ∀ t, 0 ≤ r t) (hr_int : Integrable r) (hr_pos : 0 < ∫ u : ℝ, r u) :
    ‖cdtToLp p₁ r - cdtToLp p₂ r‖ ^ 2 =
      ∫ x : ℝ, (cdt1D p₁ r x - cdt1D p₂ r x) ^ 2 ∂(normDensityMeasure r) := by
  have hm1 := memLp_cdt1D_two hp₁_nonneg hp₁_int hp₁_mom hr_nonneg hr_int hr_pos
  have hm2 := memLp_cdt1D_two hp₂_nonneg hp₂_int hp₂_mom hr_nonneg hr_int hr_pos
  rw [cdtToLp_eq_toLp hp₁_nonneg hp₁_int hp₁_mom hr_nonneg hr_int hr_pos,
    cdtToLp_eq_toLp hp₂_nonneg hp₂_int hp₂_mom hr_nonneg hr_int hr_pos,
    ← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (hm1.toLp (cdt1D p₁ r)) (hm2.toLp (cdt1D p₂ r)),
    hm1.coeFn_toLp, hm2.coeFn_toLp] with x hsub h1 h2
  rw [hsub, Pi.sub_apply, h1, h2, inner_self_eq_norm_sq_to_K, RCLike.ofReal_real_eq_id, id_eq,
    Real.norm_eq_abs, sq_abs]

/-- Embedding of a 1D signal `s : ℝ → ℝ` into the Hilbert space `ScdtHilbert r`. -/
@[nolint defsWithUnderscore]
noncomputable def toScdtHilbert (r s : ℝ → ℝ) : ScdtHilbert r :=
  WithLp.toLp 2
    (WithLp.toLp 2 (cdtToLp (posPart s) r, ∫ u : ℝ, posPart s u),
     WithLp.toLp 2 (cdtToLp (negPart s) r, ∫ u : ℝ, negPart s u))

/-- Definitional unfolding of `toScdtHilbert`. -/
theorem toScdtHilbert_def (r s : ℝ → ℝ) :
    toScdtHilbert r s =
      WithLp.toLp 2
        (WithLp.toLp 2 (cdtToLp (posPart s) r, ∫ u : ℝ, posPart s u),
         WithLp.toLp 2 (cdtToLp (negPart s) r, ∫ u : ℝ, negPart s u)) := by rfl

/-- Exact integral isometry for 1D SCDT (Lemma `isometry`, `main.tex:573–576`):
`D_S^2(s₁, s₂) = ‖(s₁⁺)⋆ - (s₂⁺)⋆‖_{L²(μ_r)}^2 + (‖s₁⁺‖₁ - ‖s₂⁺‖₁)^2 +
‖(s₁⁻)⋆ - (s₂⁻)⋆‖_{L²(μ_r)}^2 + (‖s₁⁻‖₁ - ‖s₂⁻‖₁)^2`. -/
theorem signedWassersteinDist_sq_eq_integral {r s₁ s₂ : ℝ → ℝ}
    (hr_nonneg : ∀ t, 0 ≤ r t) (hr_int : Integrable r) (hr_pos : 0 < ∫ u : ℝ, r u)
    (hs₁ : Integrable s₁ volume) (hs₁_mom : Integrable (fun t : ℝ ↦ |s₁ t| * t ^ 2) volume)
    (hs₂ : Integrable s₂ volume) (hs₂_mom : Integrable (fun t : ℝ ↦ |s₂ t| * t ^ 2) volume) :
    signedWassersteinDist s₁ s₂ ^ 2 =
      ((∫ x : ℝ, ((scdtTransform r s₁).posCdt x - (scdtTransform r s₂).posCdt x) ^ 2
          ∂(normDensityMeasure r)) +
        ((scdtTransform r s₁).posNorm - (scdtTransform r s₂).posNorm) ^ 2) +
      ((∫ x : ℝ, ((scdtTransform r s₁).negCdt x - (scdtTransform r s₂).negCdt x) ^ 2
          ∂(normDensityMeasure r)) +
        ((scdtTransform r s₁).negNorm - (scdtTransform r s₂).negNorm) ^ 2) := by
  rw [sq_signedWassersteinDist, signedWassersteinDistSq_def, unsignedWassersteinSq_def,
    unsignedWassersteinSq_def,
    wassersteinEDist_sq_eq_integral_cdt1D (posPart_nonneg s₁) (integrable_posPart hs₁)
      (integrable_mul_sq_posPart hs₁ hs₁_mom) (posPart_nonneg s₂) (integrable_posPart hs₂)
      (integrable_mul_sq_posPart hs₂ hs₂_mom) hr_nonneg hr_int hr_pos,
    wassersteinEDist_sq_eq_integral_cdt1D (negPart_nonneg s₁) (integrable_negPart hs₁)
      (integrable_mul_sq_negPart hs₁ hs₁_mom) (negPart_nonneg s₂) (integrable_negPart hs₂)
      (integrable_mul_sq_negPart hs₂ hs₂_mom) hr_nonneg hr_int hr_pos]
  rw [scdtTransform_posCdt, scdtTransform_posNorm, scdtTransform_negCdt, scdtTransform_negNorm,
    scdtTransform_posCdt, scdtTransform_posNorm, scdtTransform_negCdt, scdtTransform_negNorm]

/-- Weighted Lebesgue integral form of Lemma `isometry` (`main.tex:573–578`) for a normalized
reference density `r` with `∫ u, r u = 1`. -/
theorem signedWassersteinDist_sq_eq_weighted_integral {r s₁ s₂ : ℝ → ℝ}
    (hr_nonneg : ∀ t, 0 ≤ r t) (hr_int : Integrable r) (hr_one : ∫ u : ℝ, r u = 1)
    (hs₁ : Integrable s₁ volume) (hs₁_mom : Integrable (fun t : ℝ ↦ |s₁ t| * t ^ 2) volume)
    (hs₂ : Integrable s₂ volume) (hs₂_mom : Integrable (fun t : ℝ ↦ |s₂ t| * t ^ 2) volume) :
    signedWassersteinDist s₁ s₂ ^ 2 =
      ((∫ x : ℝ, ((scdtTransform r s₁).posCdt x - (scdtTransform r s₂).posCdt x) ^ 2 * r x) +
        ((scdtTransform r s₁).posNorm - (scdtTransform r s₂).posNorm) ^ 2) +
      ((∫ x : ℝ, ((scdtTransform r s₁).negCdt x - (scdtTransform r s₂).negCdt x) ^ 2 * r x) +
        ((scdtTransform r s₁).negNorm - (scdtTransform r s₂).negNorm) ^ 2) := by
  have hr_pos : 0 < ∫ u : ℝ, r u := hr_one.symm ▸ zero_lt_one
  rw [signedWassersteinDist_sq_eq_integral hr_nonneg hr_int hr_pos hs₁ hs₁_mom hs₂ hs₂_mom,
    integral_normDensityMeasure_eq_mul hr_nonneg hr_int hr_one,
    integral_normDensityMeasure_eq_mul hr_nonneg hr_int hr_one]

/-- Hilbert-space norm isometry for 1D SCDT (Lemma `isometry`):
`signedWassersteinDist s₁ s₂ = ‖toScdtHilbert r s₁ - toScdtHilbert r s₂‖`. -/
theorem signedWassersteinDist_eq_norm_sub {r s₁ s₂ : ℝ → ℝ}
    (hr_nonneg : ∀ t, 0 ≤ r t) (hr_int : Integrable r) (hr_pos : 0 < ∫ u : ℝ, r u)
    (hs₁ : Integrable s₁ volume) (hs₁_mom : Integrable (fun t : ℝ ↦ |s₁ t| * t ^ 2) volume)
    (hs₂ : Integrable s₂ volume) (hs₂_mom : Integrable (fun t : ℝ ↦ |s₂ t| * t ^ 2) volume) :
    signedWassersteinDist s₁ s₂ = ‖toScdtHilbert r s₁ - toScdtHilbert r s₂‖ := by
  have hsq : signedWassersteinDist s₁ s₂ ^ 2 = ‖toScdtHilbert r s₁ - toScdtHilbert r s₂‖ ^ 2 := by
    rw [signedWassersteinDist_sq_eq_integral hr_nonneg hr_int hr_pos hs₁ hs₁_mom hs₂ hs₂_mom]
    have hdiff : toScdtHilbert r s₁ - toScdtHilbert r s₂ =
        WithLp.toLp 2
          (WithLp.toLp 2 (cdtToLp (posPart s₁) r - cdtToLp (posPart s₂) r,
            (∫ u : ℝ, posPart s₁ u) - ∫ u : ℝ, posPart s₂ u),
           WithLp.toLp 2 (cdtToLp (negPart s₁) r - cdtToLp (negPart s₂) r,
            (∫ u : ℝ, negPart s₁ u) - ∫ u : ℝ, negPart s₂ u)) := rfl
    rw [hdiff, WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2,
      WithLp.prod_norm_sq_eq_of_L2]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, Real.norm_eq_abs, sq_abs]
    rw [norm_sq_cdtToLp_sub (posPart_nonneg s₁) (integrable_posPart hs₁)
        (integrable_mul_sq_posPart hs₁ hs₁_mom) (posPart_nonneg s₂) (integrable_posPart hs₂)
        (integrable_mul_sq_posPart hs₂ hs₂_mom) hr_nonneg hr_int hr_pos,
      norm_sq_cdtToLp_sub (negPart_nonneg s₁) (integrable_negPart hs₁)
        (integrable_mul_sq_negPart hs₁ hs₁_mom) (negPart_nonneg s₂) (integrable_negPart hs₂)
        (integrable_mul_sq_negPart hs₂ hs₂_mom) hr_nonneg hr_int hr_pos,
      scdtTransform_posCdt, scdtTransform_posNorm, scdtTransform_negCdt, scdtTransform_negNorm,
      scdtTransform_posCdt, scdtTransform_posNorm, scdtTransform_negCdt, scdtTransform_negNorm]
  exact (sq_eq_sq₀ (signedWassersteinDist_nonneg s₁ s₂) (norm_nonneg _)).mp hsq

/-- Self-distance vanishes: `signedWassersteinDist s s = 0`. -/
@[simp]
theorem signedWassersteinDist_self (s : ℝ → ℝ) : signedWassersteinDist s s = 0 := by
  rw [signedWassersteinDist_def, signedWassersteinDistSq_def, unsignedWassersteinSq_def,
    unsignedWassersteinSq_def, TauCeti.wassersteinEDist_self, TauCeti.wassersteinEDist_self]
  simp

private lemma abs_sub_sq_eq (a b : ℝ) : (a - b) ^ 2 = (b - a) ^ 2 := by ring

/-- Symmetry of `signedWassersteinDist`. -/
theorem signedWassersteinDist_symm (s₁ s₂ : ℝ → ℝ) :
    signedWassersteinDist s₁ s₂ = signedWassersteinDist s₂ s₁ := by
  rw [signedWassersteinDist_def, signedWassersteinDist_def, signedWassersteinDistSq_def,
    signedWassersteinDistSq_def, unsignedWassersteinSq_def, unsignedWassersteinSq_def,
    unsignedWassersteinSq_def, unsignedWassersteinSq_def,
    TauCeti.wassersteinEDist_comm measurable_edist 2
      (normDensityMeasure (posPart s₁)) (normDensityMeasure (posPart s₂)),
    TauCeti.wassersteinEDist_comm measurable_edist 2
      (normDensityMeasure (negPart s₁)) (normDensityMeasure (negPart s₂)),
    abs_sub_sq_eq (∫ u : ℝ, posPart s₁ u) (∫ u : ℝ, posPart s₂ u),
    abs_sub_sq_eq (∫ u : ℝ, negPart s₁ u) (∫ u : ℝ, negPart s₂ u)]

/-- Triangle inequality for `signedWassersteinDist`. -/
theorem signedWassersteinDist_triangle {r s₁ s₂ s₃ : ℝ → ℝ}
    (hr_nonneg : ∀ t, 0 ≤ r t) (hr_int : Integrable r) (hr_pos : 0 < ∫ u : ℝ, r u)
    (hs₁ : Integrable s₁ volume) (hs₁_mom : Integrable (fun t : ℝ ↦ |s₁ t| * t ^ 2) volume)
    (hs₂ : Integrable s₂ volume) (hs₂_mom : Integrable (fun t : ℝ ↦ |s₂ t| * t ^ 2) volume)
    (hs₃ : Integrable s₃ volume) (hs₃_mom : Integrable (fun t : ℝ ↦ |s₃ t| * t ^ 2) volume) :
    signedWassersteinDist s₁ s₃ ≤ signedWassersteinDist s₁ s₂ + signedWassersteinDist s₂ s₃ := by
  rw [signedWassersteinDist_eq_norm_sub hr_nonneg hr_int hr_pos hs₁ hs₁_mom hs₃ hs₃_mom,
    signedWassersteinDist_eq_norm_sub hr_nonneg hr_int hr_pos hs₁ hs₁_mom hs₂ hs₂_mom,
    signedWassersteinDist_eq_norm_sub hr_nonneg hr_int hr_pos hs₂ hs₂_mom hs₃ hs₃_mom]
  exact norm_sub_le_norm_sub_add_norm_sub (toScdtHilbert r s₁) (toScdtHilbert r s₂)
    (toScdtHilbert r s₃)

/-- Definiteness up to a.e. equality: `signedWassersteinDist s₁ s₂ = 0 ↔ s₁ =ᵐ[volume] s₂`. -/
theorem signedWassersteinDist_eq_zero_iff {r s₁ s₂ : ℝ → ℝ}
    (hr_nonneg : ∀ t, 0 ≤ r t) (hr_int : Integrable r) (hr_pos : 0 < ∫ u : ℝ, r u)
    (hs₁ : Integrable s₁ volume) (hs₁_mom : Integrable (fun t : ℝ ↦ |s₁ t| * t ^ 2) volume)
    (hs₂ : Integrable s₂ volume) (hs₂_mom : Integrable (fun t : ℝ ↦ |s₂ t| * t ^ 2) volume) :
    signedWassersteinDist s₁ s₂ = 0 ↔ s₁ =ᵐ[volume] s₂ := by
  constructor
  · intro hzero
    rw [signedWassersteinDist_eq_norm_sub hr_nonneg hr_int hr_pos hs₁ hs₁_mom hs₂ hs₂_mom,
      norm_eq_zero, sub_eq_zero] at hzero
    have hpos_norm : (scdtTransform r s₁).posNorm = (scdtTransform r s₂).posNorm := by
      rw [scdtTransform_posNorm, scdtTransform_posNorm]
      exact congrArg (fun v : ScdtHilbert r ↦ (v.ofLp.1).ofLp.2) hzero
    have hneg_norm : (scdtTransform r s₁).negNorm = (scdtTransform r s₂).negNorm := by
      rw [scdtTransform_negNorm, scdtTransform_negNorm]
      exact congrArg (fun v : ScdtHilbert r ↦ (v.ofLp.2).ofLp.2) hzero
    have hpos_lp : cdtToLp (posPart s₁) r = cdtToLp (posPart s₂) r :=
      congrArg (fun v : ScdtHilbert r ↦ (v.ofLp.1).ofLp.1) hzero
    have hneg_lp : cdtToLp (negPart s₁) r = cdtToLp (negPart s₂) r :=
      congrArg (fun v : ScdtHilbert r ↦ (v.ofLp.2).ofLp.1) hzero
    have hm1p := memLp_cdt1D_two (posPart_nonneg s₁) (integrable_posPart hs₁)
      (integrable_mul_sq_posPart hs₁ hs₁_mom) hr_nonneg hr_int hr_pos
    have hm2p := memLp_cdt1D_two (posPart_nonneg s₂) (integrable_posPart hs₂)
      (integrable_mul_sq_posPart hs₂ hs₂_mom) hr_nonneg hr_int hr_pos
    have hm1n := memLp_cdt1D_two (negPart_nonneg s₁) (integrable_negPart hs₁)
      (integrable_mul_sq_negPart hs₁ hs₁_mom) hr_nonneg hr_int hr_pos
    have hm2n := memLp_cdt1D_two (negPart_nonneg s₂) (integrable_negPart hs₂)
      (integrable_mul_sq_negPart hs₂ hs₂_mom) hr_nonneg hr_int hr_pos
    rw [cdtToLp_eq_toLp (posPart_nonneg s₁) (integrable_posPart hs₁)
        (integrable_mul_sq_posPart hs₁ hs₁_mom) hr_nonneg hr_int hr_pos,
      cdtToLp_eq_toLp (posPart_nonneg s₂) (integrable_posPart hs₂)
        (integrable_mul_sq_posPart hs₂ hs₂_mom) hr_nonneg hr_int hr_pos] at hpos_lp
    rw [cdtToLp_eq_toLp (negPart_nonneg s₁) (integrable_negPart hs₁)
        (integrable_mul_sq_negPart hs₁ hs₁_mom) hr_nonneg hr_int hr_pos,
      cdtToLp_eq_toLp (negPart_nonneg s₂) (integrable_negPart hs₂)
        (integrable_mul_sq_negPart hs₂ hs₂_mom) hr_nonneg hr_int hr_pos] at hneg_lp
    have hpos_cdt :
        (scdtTransform r s₁).posCdt =ᵐ[normDensityMeasure r] (scdtTransform r s₂).posCdt := by
      have hae_lp : (hm1p.toLp (cdt1D (posPart s₁) r) : ℝ → ℝ) =ᵐ[normDensityMeasure r]
          hm2p.toLp (cdt1D (posPart s₂) r) :=
        EventuallyEq.of_eq (congrArg (fun f : Lp ℝ 2 (normDensityMeasure r) ↦ (f : ℝ → ℝ)) hpos_lp)
      rw [scdtTransform_posCdt, scdtTransform_posCdt]
      exact hm1p.coeFn_toLp.symm.trans (hae_lp.trans hm2p.coeFn_toLp)
    have hneg_cdt :
        (scdtTransform r s₁).negCdt =ᵐ[normDensityMeasure r] (scdtTransform r s₂).negCdt := by
      have hae_lp : (hm1n.toLp (cdt1D (negPart s₁) r) : ℝ → ℝ) =ᵐ[normDensityMeasure r]
          hm2n.toLp (cdt1D (negPart s₂) r) :=
        EventuallyEq.of_eq (congrArg (fun f : Lp ℝ 2 (normDensityMeasure r) ↦ (f : ℝ → ℝ)) hneg_lp)
      rw [scdtTransform_negCdt, scdtTransform_negCdt]
      exact hm1n.coeFn_toLp.symm.trans (hae_lp.trans hm2n.coeFn_toLp)
    exact scdtTransform_inj_ae_of_ae_eq hr_nonneg hr_int hr_pos hs₁ hs₂
      hpos_norm hneg_norm hpos_cdt hneg_cdt
  · intro hae
    have hpos_ae : posPart s₁ =ᵐ[volume] posPart s₂ := by
      filter_upwards [hae] with t ht
      rw [posPart_apply, posPart_apply, ht]
    have hneg_ae : negPart s₁ =ᵐ[volume] negPart s₂ := by
      filter_upwards [hae] with t ht
      rw [negPart_apply, negPart_apply, ht]
    have hm_pos1 : normDensityMeasure (posPart s₁) = normDensityMeasure (posPart s₂) := by
      rw [normDensityMeasure_def, normDensityMeasure_def, integral_congr_ae hpos_ae]
      split_ifs
      · exact withDensity_congr_ae (by
          filter_upwards [hpos_ae] with t ht
          rw [ht])
      · rfl
    have hm_neg1 : normDensityMeasure (negPart s₁) = normDensityMeasure (negPart s₂) := by
      rw [normDensityMeasure_def, normDensityMeasure_def, integral_congr_ae hneg_ae]
      split_ifs
      · exact withDensity_congr_ae (by
          filter_upwards [hneg_ae] with t ht
          rw [ht])
      · rfl
    rw [signedWassersteinDist_def, signedWassersteinDistSq_def, unsignedWassersteinSq_def,
      unsignedWassersteinSq_def, hm_pos1, hm_neg1, integral_congr_ae hpos_ae,
      integral_congr_ae hneg_ae]
    simp

end SignedWassersteinAndHilbert

end Papers.arxiv_2307_15339
