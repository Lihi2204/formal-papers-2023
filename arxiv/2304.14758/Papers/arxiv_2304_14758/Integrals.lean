module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arkadiusz Bochniak, Andrzej Sitarz,
   "Spectral interactions between strings in the Higgs background", arXiv:2304.14758v1,
   https://arxiv.org/abs/2304.14758, DOI: https://doi.org/10.1140/epjs/s11734-023-00832-6.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_14758.Symbols
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Two-Dimensional Spectral Action Momentum Integrals and the `I₁` Formula

This module formalizes the two-dimensional momentum-space Lebesgue integrals arising in the
pseudodifferential spectral action of the doubled Dirac operator on two Riemannian worldsheets
coupled by a constant Higgs scalar field `Φ` under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2304.14758».integral_fin_two_eq_prod` and
  `Papers.«arxiv-2304.14758».integral_comp_mulVec_abs_det`: equivalence between Lebesgue integrals
  over `Fin 2 → ℝ` and `ℝ × ℝ`, and the Jacobian determinant formula for invertible `2 × 2` real
  linear transformations.
* `Papers.«arxiv-2304.14758».integral_prod_inv_sq_add_sq_add_one_sq`,
  `Papers.«arxiv-2304.14758».integral_inv_vecNormSq_add_one_sq`,
  `Papers.«arxiv-2304.14758».integral_inv_frameNormSq_add_one_sq`,
  `Papers.«arxiv-2304.14758».integral_trace_symbolB0_sq`, and
  `Papers.«arxiv-2304.14758».integral_trace_neg_symbolB0_symbolA0_symbolB0`: evaluation of the
  cosmological-constant and `𝔞₀` momentum integrals and demonstration via
  `Papers.«arxiv-2304.14758».exists_zweibein_det_neg_integral_ne_pi_div_det` that `|K.det|` is
  required when `K.det < 0`.
* `Papers.«arxiv-2304.14758».integralI1`, `Papers.«arxiv-2304.14758».integralI1_eq_arcsin`, and
  `Papers.«arxiv-2304.14758».integralI1_symm_add`: the two-dimensional rational integral
  `I₁(a, b, c, d)`, its closed-form `arcsin` representation for `0 < a < c` and `0 < d < b`, and
  the unconditional symmetric sum `I₁(1, 1, Λ₁, Λ₂) + I₁(Λ₁, Λ₂, 1, 1) = π / ((Λ₁ + Λ₂) Λ₁)` for
  all `0 < Λ₁` and `0 < Λ₂`.
* `Papers.«arxiv-2304.14758».potentialIntegralVec`,
  `Papers.«arxiv-2304.14758».potentialIntegralFrame`,
  `Papers.«arxiv-2304.14758».potentialV1Vec`, and
  `Papers.«arxiv-2304.14758».potentialV1Vec_eq_trace`: orthogonal coordinate reduction, parity
  elimination, and trace formula for the `V₁` spectral action contribution, together with the
  reflection counterexample `Papers.«arxiv-2304.14758».exists_orthogonal_det_inv_mul_ne_inv_det`.

## Source correspondence

* Section 2 (`sn-article.tex:131–146`): cosmological constant integral `∫ d²ξ ((K ξ)² + 1)⁻²` and
  integrated traces of `𝔟₀²` and `-𝔟₀ 𝔞₀ 𝔟₀`.
* Section 2 (`sn-article.tex:167–211`): `V₁` integral definition, orthogonal coordinate change
  `ξ = K⁻¹ S η`, parity elimination of the `η₁ η₂` cross term, and decomposition into `I₁`.
* Section 2 (`sn-article.tex:214–228`): closed-form `arcsin` evaluation of `I₁(a, b, c, d)` and
  symmetric-sum identity `I₁(1, 1, Λ₁, Λ₂) + I₁(Λ₁, Λ₂, 1, 1) = π / ((Λ₁ + Λ₂) Λ₁)`.
* Section 2 (`sn-article.tex:231–241`): trace reduction `V₁ = 2 π κ |Φ|² Tr(Wᵀ W Λ⁻¹) /
  (Tr(Λ) |det K|)`.
-/

public section

namespace Papers.arxiv_2304_14758

open Matrix Complex MeasureTheory Filter Set
open scoped Topology

/-! ### Coordinate bridges and Jacobian change of variables on `ℝ²` -/

/-- Equivalence between the Lebesgue integral over `Fin 2 → ℝ` and over `ℝ × ℝ`. -/
theorem integral_fin_two_eq_prod {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : (Fin 2 → ℝ) → E) :
    (∫ ξ : Fin 2 → ℝ, f ξ) = ∫ p : ℝ × ℝ, f ![p.1, p.2] := by
  have hmp := (volume_preserving_finTwoArrow ℝ).symm
  rw [← hmp.integral_comp' f]
  rfl

/-- Linear change-of-variables formula on `Fin 2 → ℝ` for an invertible `2 × 2` real matrix `P`. -/
theorem integral_comp_mulVec_abs_det (P : Matrix (Fin 2) (Fin 2) ℝ) (hP : P.det ≠ 0)
    (f : (Fin 2 → ℝ) → ℝ) :
    (∫ ξ : Fin 2 → ℝ, f ξ) = |P.det| * ∫ η : Fin 2 → ℝ, f (P *ᵥ η) := by
  have hu : IsUnit P.det := isUnit_iff_ne_zero.mpr hP
  let e : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) := LinearEquiv.ofLinearMap (toLin' P) (toLin' P⁻¹)
    (by ext x i; simp [← toLin'_mul, mul_nonsing_inv P hu])
    (by ext x i; simp [← toLin'_mul, nonsing_inv_mul P hu])
  let me : (Fin 2 → ℝ) ≃ᵐ (Fin 2 → ℝ) := e.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have hme_coe : (me : (Fin 2 → ℝ) → (Fin 2 → ℝ)) = toLin' P := rfl
  have hdet : LinearMap.det (toLin' P) ≠ 0 := by rwa [LinearMap.det_toLin']
  have hmap : Measure.map me volume = ENNReal.ofReal |(LinearMap.det (toLin' P))⁻¹| • volume := by
    rw [hme_coe]
    exact Measure.map_linearMap_addHaar_pi_eq_smul_addHaar hdet volume
  have hint : (∫ η : Fin 2 → ℝ, f (P *ᵥ η)) = |(P.det)⁻¹| * ∫ ξ : Fin 2 → ℝ, f ξ := by
    calc
      (∫ η : Fin 2 → ℝ, f (P *ᵥ η)) = ∫ η : Fin 2 → ℝ, f (me η) := rfl
      _ = ∫ ξ : Fin 2 → ℝ, f ξ ∂Measure.map me volume := (integral_map_equiv me f).symm
      _ = |(P.det)⁻¹| * ∫ ξ : Fin 2 → ℝ, f ξ := by
        rw [hmap, LinearMap.det_toLin', integral_smul_measure,
          ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul]
  rw [hint, abs_inv, ← mul_assoc, mul_inv_cancel₀ (abs_ne_zero.mpr hP), one_mul]

/-! ### Reusable one-dimensional improper-integral and limit lemmas -/

private lemma integrable_and_integral_of_odd_hasDerivAt_nonneg {f f' : ℝ → ℝ} {L : ℝ}
    (hodd : ∀ x, f (-x) = -f x) (hderiv : ∀ x, HasDerivAt f (f' x) x)
    (hnonneg : ∀ x, 0 ≤ f' x) (htop : Tendsto f atTop (𝓝 L)) :
    Integrable f' ∧ (∫ x, f' x) = 2 * L := by
  have heven : ∀ x, f' (-x) = f' x := by
    intro x
    have hd1 := HasDerivAt.comp x (hderiv (-x)) (hasDerivAt_neg' x)
    have hfn : f ∘ Neg.neg = fun t ↦ -f t := by ext t; exact hodd t
    rw [hfn] at hd1
    linarith [hd1.unique (hderiv x).neg]
  have hbot : Tendsto f atBot (𝓝 (-L)) := by
    refine ((htop.comp tendsto_neg_atBot_atTop).neg).congr fun x ↦ ?_
    rw [Function.comp_apply, hodd, neg_neg]
  have hIoi : IntegrableOn f' (Ioi (-1 : ℝ)) :=
    integrableOn_Ioi_deriv_of_nonneg' (fun x _ ↦ hderiv x) (fun x _ ↦ hnonneg x) htop
  have hIio : IntegrableOn f' (Iio (1 : ℝ)) := by
    have hcomp : IntegrableOn (fun x ↦ f' (-x)) (Neg.neg ⁻¹' Iio (1 : ℝ)) := by
      have hset : Neg.neg ⁻¹' Iio (1 : ℝ) = Ioi (-1 : ℝ) := by ext x; simp
      rw [hset]
      exact hIoi.congr_fun (fun x _ ↦ (heven x).symm) measurableSet_Ioi
    exact (MeasurePreserving.integrableOn_comp_preimage (Measure.measurePreserving_neg volume)
      (Homeomorph.neg ℝ).measurableEmbedding).mp hcomp
  have hf' : Integrable f' := by
    have huniv : Iio (1 : ℝ) ∪ Ioi (-1 : ℝ) = univ := by
      ext x; simp only [mem_union, mem_Iio, mem_Ioi, mem_univ, iff_true]
      rcases lt_or_ge x 0 with hx | hx <;> [exact Or.inl (by linarith); exact Or.inr (by linarith)]
    rw [← integrableOn_univ, ← huniv]
    exact hIio.union hIoi
  exact ⟨hf', by rw [integral_of_hasDerivAt_of_tendsto hderiv hf' hbot htop]; ring⟩

private lemma tendsto_div_sqrt_mul_sq_add {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    Tendsto (fun x : ℝ ↦ x / Real.sqrt (α * x ^ 2 + β)) atTop (𝓝 (1 / Real.sqrt α)) := by
  have hpow : Tendsto (fun x : ℝ ↦ x ^ 2) atTop atTop :=
    tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)
  have hsq : Tendsto (fun x : ℝ ↦ α + β / x ^ 2) atTop (𝓝 α) := by
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hpow)
  have hlim : Tendsto (fun x : ℝ ↦ 1 / Real.sqrt (α + β / x ^ 2)) atTop (𝓝 (1 / Real.sqrt α)) :=
    tendsto_const_nhds.div (Real.continuous_sqrt.continuousAt.tendsto.comp hsq)
      (Real.sqrt_ne_zero'.mpr hα)
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have hfactor : α * x ^ 2 + β = x ^ 2 * (α + β / x ^ 2) := by field_simp [hx.ne']
  rw [hfactor, Real.sqrt_mul (sq_nonneg x), Real.sqrt_sq hx.le]
  have hrad : 0 < α + β / x ^ 2 := by positivity
  field_simp [hx.ne', (Real.sqrt_pos.mpr hrad).ne']

private lemma hasDerivAt_sqrt_mul_sq_add {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.sqrt (α * t ^ 2 + β))
      (α * x / Real.sqrt (α * x ^ 2 + β)) x := by
  have hpos : 0 < α * x ^ 2 + β := by positivity
  have h1 : HasDerivAt (fun t : ℝ ↦ α * t ^ 2 + β) (α * (2 * x)) x := by
    simpa using ((hasDerivAt_pow 2 x).const_mul α).add_const β
  exact ((Real.hasDerivAt_sqrt hpos.ne').comp x h1).congr_deriv (by ring)

private lemma tendsto_id_div_const_mul_add_sq_zero {c P b : ℝ} (hc : 0 < c) (hP : 0 < P)
    (hb : 0 < b) :
    Tendsto (fun y : ℝ ↦ y / (c * (P + b ^ 2 * y ^ 2))) atTop (𝓝 0) := by
  have h0 : Tendsto (fun y : ℝ ↦ (1 / (c * b ^ 2)) / y) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Filter.tendsto_id
  refine squeeze_zero' (eventually_gt_atTop (0 : ℝ) |>.mono fun y _ ↦ by positivity)
    (eventually_gt_atTop (0 : ℝ) |>.mono fun y hy ↦ ?_) h0
  rw [div_le_div_iff₀ (by positivity) hy]
  have hle : c * b ^ 2 * y ^ 2 ≤ c * (P + b ^ 2 * y ^ 2) := by nlinarith
  calc
    y * y = (1 / (c * b ^ 2)) * (c * b ^ 2 * y ^ 2) := by field_simp [hc.ne', hb.ne']
    _ ≤ (1 / (c * b ^ 2)) * (c * (P + b ^ 2 * y ^ 2)) :=
      mul_le_mul_of_nonneg_left hle (by positivity)

private lemma integrable_and_integral_inv_add_mul_sq {P b : ℝ} (hP : 0 < P) (hb : 0 < b) :
    Integrable (fun y : ℝ ↦ (P + b ^ 2 * y ^ 2)⁻¹) ∧
      (∫ y : ℝ, (P + b ^ 2 * y ^ 2)⁻¹) = Real.pi / (b * Real.sqrt P) := by
  let s := Real.sqrt P
  have hs : 0 < s := Real.sqrt_pos.mpr hP
  have hs2 : s ^ 2 = P := Real.sq_sqrt hP.le
  let F : ℝ → ℝ := fun y ↦ (1 / (b * s)) * Real.arctan (b * y / s)
  have hodd : ∀ y, F (-y) = -F y := fun y ↦ by simp only [F, mul_neg, neg_div, Real.arctan_neg]
  have hderiv : ∀ y, HasDerivAt F ((P + b ^ 2 * y ^ 2)⁻¹) y := by
    intro y
    have hlin : HasDerivAt (fun t : ℝ ↦ b * t / s) (b / s) y := by
      simpa using ((hasDerivAt_id' y).const_mul b).div_const s
    refine (((Real.hasDerivAt_arctan (b * y / s)).comp y hlin).const_mul (1 / (b * s))).congr_deriv
      (by rw [← hs2]; field_simp [hs.ne', hb.ne'])
  have htop : Tendsto F atTop (𝓝 ((1 / (b * s)) * (Real.pi / 2))) :=
    ((tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp
      ((Filter.tendsto_id.const_mul_atTop hb).atTop_div_const hs)).const_mul _
  obtain ⟨hint, hval⟩ := integrable_and_integral_of_odd_hasDerivAt_nonneg
    hodd hderiv (fun _ ↦ by positivity) htop
  exact ⟨hint, by rw [hval]; dsimp [s]; ring⟩

private lemma integrable_and_integral_inv_add_mul_sq_sq {P b : ℝ} (hP : 0 < P) (hb : 0 < b) :
    Integrable (fun y : ℝ ↦ ((P + b ^ 2 * y ^ 2) ^ 2)⁻¹) ∧
      (∫ y : ℝ, ((P + b ^ 2 * y ^ 2) ^ 2)⁻¹) = Real.pi / (2 * b * (Real.sqrt P) ^ 3) := by
  let s := Real.sqrt P
  have hs : 0 < s := Real.sqrt_pos.mpr hP
  have hs2 : s ^ 2 = P := Real.sq_sqrt hP.le
  let F : ℝ → ℝ := fun y ↦
    y / (2 * P * (P + b ^ 2 * y ^ 2)) + (1 / (2 * b * s ^ 3)) * Real.arctan (b * y / s)
  have hodd : ∀ y, F (-y) = -F y := fun y ↦ by
    simp only [F, even_two.neg_pow, mul_neg, neg_div, Real.arctan_neg]; ring
  have hderiv : ∀ y, HasDerivAt F (((P + b ^ 2 * y ^ 2) ^ 2)⁻¹) y := by
    intro y
    have hd_den : HasDerivAt (fun t : ℝ ↦ 2 * P * (P + b ^ 2 * t ^ 2))
        (2 * P * (2 * b ^ 2 * y)) y := by
      refine (HasDerivAt.const_add P ?_).const_mul (2 * P)
      convert (hasDerivAt_pow 2 y).const_mul (b ^ 2) using 1; ring
    have hd_rat := (hasDerivAt_id' y).div hd_den (by positivity)
    have hlin : HasDerivAt (fun t : ℝ ↦ b * t / s) (b / s) y := by
      simpa using ((hasDerivAt_id' y).const_mul b).div_const s
    have hd_arc :=
      ((Real.hasDerivAt_arctan (b * y / s)).comp y hlin).const_mul (1 / (2 * b * s ^ 3))
    refine (hd_rat.add hd_arc).congr_deriv ?_
    have hU : s ^ 2 + b ^ 2 * y ^ 2 ≠ 0 := by rw [hs2]; positivity
    simp only [← hs2]; field_simp [hs.ne', hb.ne', hU]; ring
  have htop : Tendsto F atTop (𝓝 ((1 / (2 * b * s ^ 3)) * (Real.pi / 2))) := by
    have hrat := tendsto_id_div_const_mul_add_sq_zero (by positivity : 0 < 2 * P) hP hb
    have harc := ((tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp
      ((Filter.tendsto_id.const_mul_atTop hb).atTop_div_const hs)).const_mul (1 / (2 * b * s ^ 3))
    have hsum := hrat.add harc
    rwa [zero_add] at hsum
  obtain ⟨hint, hval⟩ := integrable_and_integral_of_odd_hasDerivAt_nonneg
    hodd hderiv (fun _ ↦ by positivity) htop
  exact ⟨hint, by rw [hval]; dsimp [s]; ring⟩

private lemma integrable_and_integral_inv_sq_mul_inv {P Q b d : ℝ}
    (hP : 0 < P) (hQ : 0 < Q) (hb : 0 < b) (hd : 0 < d) (hΔ : b ^ 2 * Q - d ^ 2 * P ≠ 0) :
    Integrable (fun y : ℝ ↦ ((P + b ^ 2 * y ^ 2) ^ 2 * (Q + d ^ 2 * y ^ 2))⁻¹) ∧
      (∫ y : ℝ, ((P + b ^ 2 * y ^ 2) ^ 2 * (Q + d ^ 2 * y ^ 2))⁻¹) =
        Real.pi * (b / (2 * (b ^ 2 * Q - d ^ 2 * P) * (Real.sqrt P) ^ 3) -
          b * d ^ 2 / ((b ^ 2 * Q - d ^ 2 * P) ^ 2 * Real.sqrt P) +
          d ^ 3 / ((b ^ 2 * Q - d ^ 2 * P) ^ 2 * Real.sqrt Q)) := by
  let Δ := b ^ 2 * Q - d ^ 2 * P
  have hΔ0 : Δ ≠ 0 := hΔ
  obtain ⟨hi1, hv1⟩ := integrable_and_integral_inv_add_mul_sq_sq hP hb
  obtain ⟨hi2, hv2⟩ := integrable_and_integral_inv_add_mul_sq hP hb
  obtain ⟨hi3, hv3⟩ := integrable_and_integral_inv_add_mul_sq hQ hd
  have hpf : ∀ y : ℝ, ((P + b ^ 2 * y ^ 2) ^ 2 * (Q + d ^ 2 * y ^ 2))⁻¹ =
      (b ^ 2 / Δ) * ((P + b ^ 2 * y ^ 2) ^ 2)⁻¹ -
        (b ^ 2 * d ^ 2 / Δ ^ 2) * (P + b ^ 2 * y ^ 2)⁻¹ +
        (d ^ 4 / Δ ^ 2) * (Q + d ^ 2 * y ^ 2)⁻¹ := by
    intro y
    have hU : P + b ^ 2 * y ^ 2 ≠ 0 := by positivity
    have hV : Q + d ^ 2 * y ^ 2 ≠ 0 := by positivity
    field_simp [hΔ0, hU, hV]; dsimp [Δ]; ring
  have hi12 : Integrable (fun y : ℝ ↦ (b ^ 2 / Δ) * ((P + b ^ 2 * y ^ 2) ^ 2)⁻¹ -
      (b ^ 2 * d ^ 2 / Δ ^ 2) * (P + b ^ 2 * y ^ 2)⁻¹) :=
    (hi1.const_mul _).sub (hi2.const_mul _)
  have hint : Integrable (fun y : ℝ ↦ ((P + b ^ 2 * y ^ 2) ^ 2 * (Q + d ^ 2 * y ^ 2))⁻¹) :=
    (hi12.add (hi3.const_mul (d ^ 4 / Δ ^ 2))).congr (Eventually.of_forall fun y ↦ (hpf y).symm)
  refine ⟨hint, ?_⟩
  simp_rw [hpf]
  rw [integral_add hi12 (hi3.const_mul _),
    integral_sub (hi1.const_mul _) (hi2.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul, hv1, hv2, hv3]
  have hsP : Real.sqrt P ≠ 0 := (Real.sqrt_pos.mpr hP).ne'
  have hsQ : Real.sqrt Q ≠ 0 := (Real.sqrt_pos.mpr hQ).ne'
  change _ = Real.pi * (b / (2 * Δ * Real.sqrt P ^ 3) -
    b * d ^ 2 / (Δ ^ 2 * Real.sqrt P) + d ^ 3 / (Δ ^ 2 * Real.sqrt Q))
  field_simp [hΔ0, hsP, hsQ, hb.ne', hd.ne']

private lemma integrable_and_integral_inv_add_sq_cube {p : ℝ} (hp : 0 < p) :
    Integrable (fun y : ℝ ↦ ((p ^ 2 + y ^ 2) ^ 3)⁻¹) ∧
      (∫ y : ℝ, ((p ^ 2 + y ^ 2) ^ 3)⁻¹) = 3 * Real.pi / (8 * p ^ 5) := by
  let F : ℝ → ℝ := fun y ↦
    y / (4 * p ^ 2 * (p ^ 2 + y ^ 2) ^ 2) + 3 * y / (8 * p ^ 4 * (p ^ 2 + y ^ 2)) +
      (3 / (8 * p ^ 5)) * Real.arctan (y / p)
  have hodd : ∀ y, F (-y) = -F y := fun y ↦ by
    simp only [F, even_two.neg_pow, mul_neg, neg_div, Real.arctan_neg]; ring
  have hderiv : ∀ y, HasDerivAt F (((p ^ 2 + y ^ 2) ^ 3)⁻¹) y := by
    intro y
    have hu : HasDerivAt (fun t : ℝ ↦ p ^ 2 + t ^ 2) (2 * y) y := by
      simpa using (hasDerivAt_pow 2 y).const_add (p ^ 2)
    have hu2 : HasDerivAt (fun t : ℝ ↦ (p ^ 2 + t ^ 2) ^ 2)
        (2 * (p ^ 2 + y ^ 2) * (2 * y)) y := by
      convert hu.pow 2 using 1; ring
    have hd1 := (hasDerivAt_id' y).div (hu2.const_mul (4 * p ^ 2)) (by positivity)
    have hd2 := ((hasDerivAt_id' y).const_mul 3).div (hu.const_mul (8 * p ^ 4)) (by positivity)
    have hd3 := ((Real.hasDerivAt_arctan (y / p)).comp y
      ((hasDerivAt_id' y).div_const p)).const_mul (3 / (8 * p ^ 5))
    refine ((hd1.add hd2).add hd3).congr_deriv ?_
    have hU : p ^ 2 + y ^ 2 ≠ 0 := by positivity
    field_simp [hp.ne', hU]; ring
  have htop : Tendsto F atTop (𝓝 ((3 / (8 * p ^ 5)) * (Real.pi / 2))) := by
    have hr0 := tendsto_id_div_const_mul_add_sq_zero (by positivity : 0 < 4 * p ^ 2)
      (sq_pos_of_pos hp) zero_lt_one
    have hinv : Tendsto (fun y : ℝ ↦ (p ^ 2 + y ^ 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ _
        (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)))
    have hr1 : Tendsto (fun y : ℝ ↦ y / (4 * p ^ 2 * (p ^ 2 + y ^ 2) ^ 2)) atTop (𝓝 0) := by
      have h := hr0.mul hinv; rw [mul_zero] at h
      refine h.congr fun y ↦ ?_
      have hU : p ^ 2 + y ^ 2 ≠ 0 := by positivity
      simp only [one_pow, one_mul]; field_simp [hp.ne', hU]
    have hr2 : Tendsto (fun y : ℝ ↦ 3 * y / (8 * p ^ 4 * (p ^ 2 + y ^ 2))) atTop (𝓝 0) := by
      have h := (tendsto_id_div_const_mul_add_sq_zero (by positivity : 0 < 8 * p ^ 4)
        (sq_pos_of_pos hp) zero_lt_one).const_mul 3
      rw [mul_zero] at h
      exact h.congr fun y ↦ by simp only [one_pow, one_mul, mul_div_assoc]
    have harc := ((tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp
      (Filter.tendsto_id.atTop_div_const hp)).const_mul (3 / (8 * p ^ 5))
    have hsum := (hr1.add hr2).add harc
    rwa [add_zero, zero_add] at hsum
  obtain ⟨hint, hval⟩ := integrable_and_integral_of_odd_hasDerivAt_nonneg
    hodd hderiv (fun _ ↦ by positivity) htop
  exact ⟨hint, by rw [hval]; ring⟩

private lemma integrable_prod_of_nonneg {f : ℝ × ℝ → ℝ} {J : ℝ → ℝ}
    (hcont : Continuous f) (hnonneg : ∀ p, 0 ≤ f p)
    (hy : ∀ x : ℝ, Integrable (fun y : ℝ ↦ f (x, y)) ∧ (∫ y : ℝ, f (x, y)) = J x)
    (hx_int : Integrable J) : Integrable f (volume.prod volume) := by
  refine integrable_prod_iff hcont.aestronglyMeasurable |>.mpr
    ⟨Eventually.of_forall (fun x ↦ (hy x).1), hx_int.congr (Eventually.of_forall fun x ↦ ?_)⟩
  dsimp only; rw [← (hy x).2]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ (Real.norm_of_nonneg (hnonneg _)).symm)

/-! ### Cosmological constant and `𝔞₀` momentum integrals -/

/-- Base two-dimensional momentum integral `∫_{(x, y) ∈ ℝ²} ((x² + y² + 1)²)⁻¹ = π`. -/
theorem integral_prod_inv_sq_add_sq_add_one_sq :
    (∫ p : ℝ × ℝ, ((p.1 ^ 2 + p.2 ^ 2 + 1) ^ 2)⁻¹) = Real.pi := by
  let f : ℝ × ℝ → ℝ := fun p ↦ ((p.1 ^ 2 + p.2 ^ 2 + 1) ^ 2)⁻¹
  have hcont : Continuous f := Continuous.inv₀ (by fun_prop) (fun _ ↦ by positivity)
  have hy : ∀ x : ℝ, Integrable (fun y : ℝ ↦ f (x, y)) ∧
      (∫ y : ℝ, f (x, y)) = Real.pi / (2 * (Real.sqrt (x ^ 2 + 1)) ^ 3) := by
    intro x
    simpa [f, add_right_comm (x ^ 2) _ 1] using
      integrable_and_integral_inv_add_mul_sq_sq (P := x ^ 2 + 1) (b := 1)
        (by positivity) zero_lt_one
  let G : ℝ → ℝ := fun x ↦ (Real.pi / 2) * (x / Real.sqrt (x ^ 2 + 1))
  have hG_deriv : ∀ x, HasDerivAt G (Real.pi / (2 * (Real.sqrt (x ^ 2 + 1)) ^ 3)) x := by
    intro x
    have hP : 0 < x ^ 2 + 1 := by positivity
    have hs : 0 < Real.sqrt (x ^ 2 + 1) := Real.sqrt_pos.mpr hP
    have hs2 : Real.sqrt (x ^ 2 + 1) ^ 2 = x ^ 2 + 1 := Real.sq_sqrt hP.le
    have hd_s : HasDerivAt (fun t : ℝ ↦ Real.sqrt (t ^ 2 + 1))
        (x / Real.sqrt (x ^ 2 + 1)) x := by
      simpa using hasDerivAt_sqrt_mul_sq_add zero_le_one zero_lt_one x
    have hd_q := ((hasDerivAt_id' x).div hd_s hs.ne').const_mul (Real.pi / 2)
    refine hd_q.congr_deriv ?_
    change Real.pi / 2 * ((1 * Real.sqrt (x ^ 2 + 1) - x * (x / Real.sqrt (x ^ 2 + 1))) /
      Real.sqrt (x ^ 2 + 1) ^ 2) = _
    field_simp [hs.ne']
    linear_combination hs2
  have hG_top : Tendsto G atTop (𝓝 (Real.pi / 2)) := by
    simpa [G] using (tendsto_div_sqrt_mul_sq_add zero_lt_one zero_lt_one).const_mul (Real.pi / 2)
  obtain ⟨hx_int, hx_val⟩ := integrable_and_integral_of_odd_hasDerivAt_nonneg
    (fun x ↦ by simp [G, neg_div]) hG_deriv (fun _ ↦ by positivity) hG_top
  have hf_int := integrable_prod_of_nonneg hcont (fun _ ↦ by positivity) hy hx_int
  change ∫ p, f p ∂(volume : Measure (ℝ × ℝ)) = Real.pi
  rw [Measure.volume_eq_prod, integral_prod f hf_int]
  simp_rw [(hy _).2]
  linarith

private lemma vecNormSq_mulVec (M P : Matrix (Fin 2) (Fin 2) ℝ) (η : Fin 2 → ℝ) :
    vecNormSq M (P *ᵥ η) = vecNormSq (M * P) η := by
  rw [vecNormSq_def, vecNormSq_def]
  simp only [mulVec_mulVec]

private lemma vecNormSq_one_pair (x y : ℝ) :
    vecNormSq 1 ![x, y] = x ^ 2 + y ^ 2 := by
  rw [vecNormSq_def, one_mulVec, Fin.sum_univ_two]
  simp

private lemma vecNormSq_diagonal_pair (a b x y : ℝ) :
    vecNormSq (diagonal ![a, b]) ![x, y] = a ^ 2 * x ^ 2 + b ^ 2 * y ^ 2 := by
  rw [vecNormSq_def, Fin.sum_univ_two]
  simp [mulVec, dotProduct]; ring

/-- Two-dimensional momentum integral `∫_{ξ ∈ ℝ²} ((‖K *ᵥ ξ‖² + 1)²)⁻¹ = π / |det K|` for any
invertible `2 × 2` real matrix `K`. -/
theorem integral_inv_vecNormSq_add_one_sq (K : Matrix (Fin 2) (Fin 2) ℝ) (hK : K.det ≠ 0) :
    (∫ ξ : Fin 2 → ℝ, ((vecNormSq K ξ + 1) ^ 2)⁻¹) = Real.pi / |K.det| := by
  have hu : IsUnit K.det := isUnit_iff_ne_zero.mpr hK
  have hKinv : K⁻¹.det ≠ 0 := by
    rw [det_nonsing_inv, Ring.inverse_eq_inv']; exact inv_ne_zero hK
  rw [integral_comp_mulVec_abs_det K⁻¹ hKinv]
  have hdet : |K⁻¹.det| = |K.det|⁻¹ := by rw [det_nonsing_inv, Ring.inverse_eq_inv', abs_inv]
  have hcomp : ∀ η : Fin 2 → ℝ, vecNormSq K (K⁻¹ *ᵥ η) = vecNormSq 1 η := fun η ↦ by
    rw [vecNormSq_mulVec, mul_nonsing_inv K hu]
  simp_rw [hdet, hcomp, integral_fin_two_eq_prod, vecNormSq_one_pair,
    integral_prod_inv_sq_add_sq_add_one_sq, div_eq_inv_mul]

/-- Specialization of `integral_inv_vecNormSq_add_one_sq` to positively oriented matrices
`0 < K.det`. -/
theorem integral_inv_vecNormSq_add_one_sq_of_det_pos (K : Matrix (Fin 2) (Fin 2) ℝ)
    (hK : 0 < K.det) :
    (∫ ξ : Fin 2 → ℝ, ((vecNormSq K ξ + 1) ^ 2)⁻¹) = Real.pi / K.det := by
  rw [integral_inv_vecNormSq_add_one_sq K hK.ne', abs_of_pos hK]

/-- Two-dimensional momentum integral `∫_{ξ ∈ ℝ²} ((frameNormSq K ξ + 1)²)⁻¹ = π / |det K|` for
any invertible `2 × 2` real zweibein `K`. -/
theorem integral_inv_frameNormSq_add_one_sq (K : Matrix (Fin 2) (Fin 2) ℝ) (hK : K.det ≠ 0) :
    (∫ ξ : Fin 2 → ℝ, ((frameNormSq K ξ + 1) ^ 2)⁻¹) = Real.pi / |K.det| := by
  have hKt : Kᵀ.det ≠ 0 := by rwa [det_transpose]
  simp_rw [frameNormSq_eq_vecNormSq_transpose]
  rw [integral_inv_vecNormSq_add_one_sq Kᵀ hKt, det_transpose]

/-- Specialization of `integral_inv_frameNormSq_add_one_sq` to positively oriented zweibeins
`0 < K.det`. -/
theorem integral_inv_frameNormSq_add_one_sq_of_det_pos (K : Matrix (Fin 2) (Fin 2) ℝ)
    (hK : 0 < K.det) :
    (∫ ξ : Fin 2 → ℝ, ((frameNormSq K ξ + 1) ^ 2)⁻¹) = Real.pi / K.det := by
  rw [integral_inv_frameNormSq_add_one_sq K hK.ne', abs_of_pos hK]

/-- Negatively oriented invertible zweibein `K = diag(-1, 1)` demonstrating that the strictly
positive integral `∫ ((vecNormSq K ξ + 1)²)⁻¹ = π / |det K|` differs from `π / det K`. -/
theorem exists_zweibein_det_neg_integral_ne_pi_div_det :
    ∃ K : Matrix (Fin 2) (Fin 2) ℝ,
      K.det ≠ 0 ∧ (∫ ξ : Fin 2 → ℝ, ((vecNormSq K ξ + 1) ^ 2)⁻¹) ≠ Real.pi / K.det := by
  refine ⟨Matrix.of ![![(-1 : ℝ), 0], ![0, 1]], by simp [det_fin_two], ?_⟩
  have hdet : (Matrix.of ![![(-1 : ℝ), 0], ![0, 1]]).det = -1 := by simp [det_fin_two]
  rw [integral_inv_vecNormSq_add_one_sq _ (by rw [hdet]; norm_num), hdet]
  norm_num; linarith [Real.pi_pos]

private lemma integrable_inv_frameNormSq_add_one_sq (K : Matrix (Fin 2) (Fin 2) ℝ)
    (hK : K.det ≠ 0) :
    Integrable (fun ξ : Fin 2 → ℝ ↦ ((frameNormSq K ξ + 1) ^ 2)⁻¹) := by
  refine Integrable.of_integral_ne_zero ?_
  rw [integral_inv_frameNormSq_add_one_sq K hK]
  exact div_ne_zero Real.pi_ne_zero (abs_ne_zero.mpr hK)

private lemma integral_complex_ofReal (g : (Fin 2 → ℝ) → ℝ) (hg : Integrable g) :
    (∫ ξ : Fin 2 → ℝ, ((g ξ : ℝ) : ℂ)) = ((∫ ξ : Fin 2 → ℝ, g ξ : ℝ) : ℂ) := by
  simpa using Complex.ofRealCLM.integral_comp_comm hg

/-- Integrated cosmological-constant trace `∫ Tr(𝔟₀²) d²ξ = 2 π (|det K|⁻¹ + |det L|⁻¹)` for
invertible zweibeins `K` and `L`. -/
theorem integral_trace_symbolB0_sq (K L : Matrix (Fin 2) (Fin 2) ℝ)
    (hK : K.det ≠ 0) (hL : L.det ≠ 0) :
    (∫ ξ : Fin 2 → ℝ, (symbolB0 K L ξ * symbolB0 K L ξ).trace) =
      ((2 * Real.pi * (|K.det|⁻¹ + |L.det|⁻¹) : ℝ) : ℂ) := by
  let g : (Fin 2 → ℝ) → ℝ := fun ξ ↦
    2 * (((frameNormSq K ξ + 1) ^ 2)⁻¹ + ((frameNormSq L ξ + 1) ^ 2)⁻¹)
  have hg : Integrable g :=
    ((integrable_inv_frameNormSq_add_one_sq K hK).add
      (integrable_inv_frameNormSq_add_one_sq L hL)).const_mul 2
  have hrew : ∀ ξ : Fin 2 → ℝ, (symbolB0 K L ξ * symbolB0 K L ξ).trace = ((g ξ : ℝ) : ℂ) := by
    intro ξ; rw [trace_symbolB0_sq]; simp [g]
  simp_rw [hrew]; rw [integral_complex_ofReal g hg]; congr 1; dsimp [g]
  rw [integral_const_mul,
    integral_add (integrable_inv_frameNormSq_add_one_sq K hK)
      (integrable_inv_frameNormSq_add_one_sq L hL),
    integral_inv_frameNormSq_add_one_sq K hK, integral_inv_frameNormSq_add_one_sq L hL]
  ring

/-- Integrated `𝔞₀` trace `∫ Tr(-𝔟₀ 𝔞₀ 𝔟₀) d²ξ = -2 κ |Φ|² π (|det K|⁻¹ + |det L|⁻¹)` for
invertible zweibeins `K` and `L`. -/
theorem integral_trace_neg_symbolB0_symbolA0_symbolB0 (K L : Matrix (Fin 2) (Fin 2) ℝ)
    (Φ κ : ℂ) (hK : K.det ≠ 0) (hL : L.det ≠ 0) :
    (∫ ξ : Fin 2 → ℝ, (-(symbolB0 K L ξ * symbolA0 Φ κ * symbolB0 K L ξ)).trace) =
      -2 * κ * (Complex.normSq Φ : ℂ) * ((Real.pi * (|K.det|⁻¹ + |L.det|⁻¹) : ℝ) : ℂ) := by
  let g : (Fin 2 → ℝ) → ℝ := fun ξ ↦
    ((frameNormSq K ξ + 1) ^ 2)⁻¹ + ((frameNormSq L ξ + 1) ^ 2)⁻¹
  have hg : Integrable g :=
    (integrable_inv_frameNormSq_add_one_sq K hK).add
      (integrable_inv_frameNormSq_add_one_sq L hL)
  have hrew : ∀ ξ : Fin 2 → ℝ,
      (-(symbolB0 K L ξ * symbolA0 Φ κ * symbolB0 K L ξ)).trace =
        (-2 * κ * (Complex.normSq Φ : ℂ)) * ((g ξ : ℝ) : ℂ) := by
    intro ξ; rw [trace_neg_symbolB0_symbolA0_symbolB0]; simp [g, mul_assoc]
  simp_rw [hrew]; rw [integral_const_mul, integral_complex_ofReal g hg]; dsimp [g]
  rw [integral_add (integrable_inv_frameNormSq_add_one_sq K hK)
      (integrable_inv_frameNormSq_add_one_sq L hL),
    integral_inv_frameNormSq_add_one_sq K hK, integral_inv_frameNormSq_add_one_sq L hL]
  push_cast; ring

/-- Positively oriented specialization (`0 < K.det`, `0 < L.det`) of
`integral_trace_symbolB0_sq` (`sn-article.tex:135`). -/
theorem integral_trace_symbolB0_sq_of_det_pos (K L : Matrix (Fin 2) (Fin 2) ℝ)
    (hK : 0 < K.det) (hL : 0 < L.det) :
    (∫ ξ : Fin 2 → ℝ, (symbolB0 K L ξ * symbolB0 K L ξ).trace) =
      ((2 * Real.pi * (K.det⁻¹ + L.det⁻¹) : ℝ) : ℂ) := by
  rw [integral_trace_symbolB0_sq K L hK.ne' hL.ne', abs_of_pos hK, abs_of_pos hL]

/-- Positively oriented specialization (`0 < K.det`, `0 < L.det`) of
`integral_trace_neg_symbolB0_symbolA0_symbolB0` (`sn-article.tex:143`). -/
theorem integral_trace_neg_symbolB0_symbolA0_symbolB0_of_det_pos
    (K L : Matrix (Fin 2) (Fin 2) ℝ) (Φ κ : ℂ) (hK : 0 < K.det) (hL : 0 < L.det) :
    (∫ ξ : Fin 2 → ℝ, (-(symbolB0 K L ξ * symbolA0 Φ κ * symbolB0 K L ξ)).trace) =
      -2 * κ * (Complex.normSq Φ : ℂ) * ((Real.pi * (K.det⁻¹ + L.det⁻¹) : ℝ) : ℂ) := by
  rw [integral_trace_neg_symbolB0_symbolA0_symbolB0 K L Φ κ hK.ne' hL.ne',
    abs_of_pos hK, abs_of_pos hL]

/-! ### Two-dimensional rational integral `I₁(a, b, c, d)` and symmetric-sum formula -/

/-- Two-dimensional rational integral
`I₁(a, b, c, d) = ∫_{(x, y) ∈ ℝ²} x² / ((a² x² + b² y² + 1)² (c² x² + d² y² + 1))`. -/
noncomputable def integralI1 (a b c d : ℝ) : ℝ :=
  ∫ p : ℝ × ℝ, p.1 ^ 2 / ((a ^ 2 * p.1 ^ 2 + b ^ 2 * p.2 ^ 2 + 1) ^ 2 *
    (c ^ 2 * p.1 ^ 2 + d ^ 2 * p.2 ^ 2 + 1))

theorem integralI1_def (a b c d : ℝ) :
    integralI1 a b c d =
      ∫ p : ℝ × ℝ, p.1 ^ 2 / ((a ^ 2 * p.1 ^ 2 + b ^ 2 * p.2 ^ 2 + 1) ^ 2 *
        (c ^ 2 * p.1 ^ 2 + d ^ 2 * p.2 ^ 2 + 1)) := by
  rfl

private lemma arcsin_add_arcsin_eq_pi_div_two {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hsq : u ^ 2 + v ^ 2 = 1) : Real.arcsin u + Real.arcsin v = Real.pi / 2 := by
  have hv_eq : v = Real.cos (Real.arcsin u) := by
    rw [Real.cos_arcsin, show 1 - u ^ 2 = v ^ 2 by linarith, Real.sqrt_sq hv]
  have hcos := Real.arccos_cos (Real.arcsin_nonneg.mpr hu)
    ((Real.arcsin_le_pi_div_two u).trans (by linarith [Real.pi_pos]))
  rw [← hv_eq, Real.arccos_eq_pi_div_two_sub_arcsin] at hcos
  linarith

private lemma hasDerivAt_arcsin_linear_div_sqrt {K M N u α : ℝ}
    (hK : 0 < K) (hM : 0 < M) (hN : 0 < N) (hrel : M - u ^ 2 * K = α ^ 2 * N) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.arcsin (u * Real.sqrt K * t / Real.sqrt (M * t ^ 2 + N)))
      (u * Real.sqrt K * Real.sqrt N / ((M * x ^ 2 + N) * Real.sqrt (α ^ 2 * x ^ 2 + 1))) x := by
  let Δ := M * x ^ 2 + N
  have hΔ : 0 < Δ := by positivity
  have hsΔ : 0 < Real.sqrt Δ := Real.sqrt_pos.mpr hΔ
  have hsΔ2 : Real.sqrt Δ ^ 2 = Δ := Real.sq_sqrt hΔ.le
  have hsK2 : Real.sqrt K ^ 2 = K := Real.sq_sqrt hK.le
  let z := u * Real.sqrt K * x / Real.sqrt Δ
  have hz_sq : 1 - z ^ 2 = N * (α ^ 2 * x ^ 2 + 1) / Δ := by
    dsimp [z]
    rw [div_pow, mul_pow, mul_pow, hsK2, hsΔ2]
    field_simp [hΔ.ne']
    dsimp [Δ]
    linear_combination x ^ 2 * hrel
  have hz_pos : 0 < 1 - z ^ 2 := by rw [hz_sq]; positivity
  have hz_m1 : z ≠ -1 := fun h ↦ by rw [h] at hz_pos; norm_num at hz_pos
  have hz_p1 : z ≠ 1 := fun h ↦ by rw [h] at hz_pos; norm_num at hz_pos
  have hsqrt_z : Real.sqrt (1 - z ^ 2) =
      Real.sqrt N * Real.sqrt (α ^ 2 * x ^ 2 + 1) / Real.sqrt Δ := by
    rw [hz_sq, Real.sqrt_div (by positivity), Real.sqrt_mul hN.le]
  have hd_z := ((hasDerivAt_id' x).const_mul (u * Real.sqrt K)).div
    (hasDerivAt_sqrt_mul_sq_add hM.le hN x) hsΔ.ne'
  refine ((Real.hasDerivAt_arcsin hz_m1 hz_p1).comp x hd_z).congr_deriv ?_
  change (1 / Real.sqrt (1 - z ^ 2)) *
    ((u * Real.sqrt K * 1 * Real.sqrt Δ - u * Real.sqrt K * x * (M * x / Real.sqrt Δ)) /
      Real.sqrt Δ ^ 2) =
    u * Real.sqrt K * Real.sqrt N / (Δ * Real.sqrt (α ^ 2 * x ^ 2 + 1))
  rw [hsqrt_z]
  have hsN : Real.sqrt N ≠ 0 := (Real.sqrt_pos.mpr hN).ne'
  have hsP : Real.sqrt (α ^ 2 * x ^ 2 + 1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp [hsN, hsP, hsΔ.ne', hΔ.ne']
  rw [hsΔ2, Real.sq_sqrt hN.le]
  dsimp [Δ]; ring

/-- Closed-form `arcsin` evaluation of `integralI1 a b c d` in the parameter regime
`0 < a < c` and `0 < d < b`. -/
theorem integralI1_eq_arcsin {a b c d : ℝ} (ha : 0 < a) (hac : a < c) (hd : 0 < d)
    (hdb : d < b) :
    integralI1 a b c d =
      (c / a) * Real.pi / ((c ^ 2 - a ^ 2) * (b * c + a * d)) +
        Real.pi / ((Real.sqrt (c ^ 2 - a ^ 2)) ^ 3 * Real.sqrt (b ^ 2 - d ^ 2)) *
          (Real.arcsin (a * Real.sqrt (b ^ 2 - d ^ 2) / Real.sqrt (b ^ 2 * c ^ 2 - a ^ 2 * d ^ 2)) -
            Real.arcsin
              (c * Real.sqrt (b ^ 2 - d ^ 2) / Real.sqrt (b ^ 2 * c ^ 2 - a ^ 2 * d ^ 2))) := by
  have hc : 0 < c := ha.trans hac
  have hb : 0 < b := hd.trans hdb
  let K := c ^ 2 - a ^ 2
  let N := b ^ 2 - d ^ 2
  let M := b ^ 2 * c ^ 2 - a ^ 2 * d ^ 2
  have hK : 0 < K := by dsimp [K]; nlinarith
  have hN : 0 < N := by dsimp [N]; nlinarith
  have hM_eq1 : M - b ^ 2 * K = a ^ 2 * N := by dsimp [M, K, N]; ring
  have hM_eq2 : M - d ^ 2 * K = c ^ 2 * N := by dsimp [M, K, N]; ring
  have hM : 0 < M := by
    have : M = b ^ 2 * K + a ^ 2 * N := by linarith [hM_eq1]
    rw [this]; positivity
  let sK := Real.sqrt K; let sN := Real.sqrt N; let sM := Real.sqrt M
  have hsK : 0 < sK := Real.sqrt_pos.mpr hK
  have hsN : 0 < sN := Real.sqrt_pos.mpr hN
  have hsM : 0 < sM := Real.sqrt_pos.mpr hM
  have hsK2 : sK ^ 2 = K := Real.sq_sqrt hK.le
  have hsN2 : sN ^ 2 = N := Real.sq_sqrt hN.le
  have hsM2 : sM ^ 2 = M := Real.sq_sqrt hM.le
  let f : ℝ × ℝ → ℝ := fun p ↦ p.1 ^ 2 / ((a ^ 2 * p.1 ^ 2 + b ^ 2 * p.2 ^ 2 + 1) ^ 2 *
    (c ^ 2 * p.1 ^ 2 + d ^ 2 * p.2 ^ 2 + 1))
  have hcont : Continuous f :=
    Continuous.div (by fun_prop) (by fun_prop) (fun _ ↦ by positivity)
  let P : ℝ → ℝ := fun x ↦ a ^ 2 * x ^ 2 + 1
  let Q : ℝ → ℝ := fun x ↦ c ^ 2 * x ^ 2 + 1
  let Δ : ℝ → ℝ := fun x ↦ M * x ^ 2 + N
  let J : ℝ → ℝ := fun x ↦ x ^ 2 * Real.pi *
    (b / (2 * Δ x * (Real.sqrt (P x)) ^ 3) - b * d ^ 2 / (Δ x ^ 2 * Real.sqrt (P x)) +
      d ^ 3 / (Δ x ^ 2 * Real.sqrt (Q x)))
  have hy : ∀ x : ℝ, Integrable (fun y : ℝ ↦ f (x, y)) ∧ (∫ y : ℝ, f (x, y)) = J x := by
    intro x
    have hΔ_eq : b ^ 2 * Q x - d ^ 2 * P x = Δ x := by dsimp [P, Q, Δ, M, N]; ring
    have hΔ_pos : 0 < Δ x := by dsimp [Δ]; positivity
    obtain ⟨hi, hv⟩ := integrable_and_integral_inv_sq_mul_inv (P := P x) (Q := Q x)
      (by dsimp [P]; positivity) (by dsimp [Q]; positivity) hb hd (by rw [hΔ_eq]; exact hΔ_pos.ne')
    have hrew : ∀ y : ℝ, f (x, y) = x ^ 2 * ((P x + b ^ 2 * y ^ 2) ^ 2 * (Q x + d ^ 2 * y ^ 2))⁻¹ :=
      fun y ↦ by dsimp [f, P, Q]; rw [div_eq_mul_inv]; ring_nf
    refine ⟨(hi.const_mul (x ^ 2)).congr (Eventually.of_forall fun y ↦ (hrew y).symm), ?_⟩
    simp_rw [hrew, integral_const_mul, hv, hΔ_eq]; dsimp [J]; ring
  let F : ℝ → ℝ := fun x ↦
    (Real.pi / (2 * K)) * (b * x * Q x / (Δ x * Real.sqrt (P x)) -
      d * x * Real.sqrt (Q x) / Δ x) +
      (Real.pi / (2 * sK ^ 3 * sN)) *
        (Real.arcsin (d * sK * x / Real.sqrt (Δ x)) - Real.arcsin (b * sK * x / Real.sqrt (Δ x)))
  have hF_odd : ∀ x, F (-x) = -F x := by
    intro x
    simp only [F, P, Q, Δ, even_two.neg_pow, mul_neg, neg_mul, neg_div, Real.arcsin_neg]
    ring
  have hF_deriv : ∀ x, HasDerivAt F (J x) x := by
    intro x
    have hPx : 0 < P x := by dsimp [P]; positivity
    have hQx : 0 < Q x := by dsimp [Q]; positivity
    have hΔx : 0 < Δ x := by dsimp [Δ]; positivity
    have hsPx : 0 < Real.sqrt (P x) := Real.sqrt_pos.mpr hPx
    have hsQx : 0 < Real.sqrt (Q x) := Real.sqrt_pos.mpr hQx
    have hsPx2 : Real.sqrt (P x) ^ 2 = P x := Real.sq_sqrt hPx.le
    have hsQx2 : Real.sqrt (Q x) ^ 2 = Q x := Real.sq_sqrt hQx.le
    have hd_xQ : HasDerivAt (fun t : ℝ ↦ b * t * Q t) (b * (Q x + 2 * c ^ 2 * x ^ 2)) x := by
      have hQ' : HasDerivAt Q (2 * c ^ 2 * x) x := by
        dsimp [Q]; convert ((hasDerivAt_pow 2 x).const_mul (c ^ 2)).add_const (1 : ℝ) using 1; ring
      convert ((hasDerivAt_id' x).const_mul b).mul hQ' using 1; ring
    have hd_Δ : HasDerivAt Δ (2 * M * x) x := by
      dsimp [Δ]; convert ((hasDerivAt_pow 2 x).const_mul M).add_const N using 1; ring
    have hd_sP := hasDerivAt_sqrt_mul_sq_add (sq_nonneg a) zero_lt_one x
    have hd_sQ := hasDerivAt_sqrt_mul_sq_add (sq_nonneg c) zero_lt_one x
    have hd_r1 := hd_xQ.div (hd_Δ.mul hd_sP) (by dsimp; positivity)
    have hd_r2 := (((hasDerivAt_id' x).const_mul d).mul hd_sQ).div hd_Δ hΔx.ne'
    have hd_a2 := hasDerivAt_arcsin_linear_div_sqrt hK hM hN hM_eq2 x
    have hd_a1 := hasDerivAt_arcsin_linear_div_sqrt hK hM hN hM_eq1 x
    have hd_all := ((hd_r1.sub hd_r2).const_mul (Real.pi / (2 * K))).add
      ((hd_a2.sub hd_a1).const_mul (Real.pi / (2 * sK ^ 3 * sN)))
    refine hd_all.congr_deriv ?_
    change Real.pi / (2 * K) *
        ((b * (Q x + 2 * c ^ 2 * x ^ 2) * (Δ x * Real.sqrt (P x)) -
          b * x * Q x * (2 * M * x * Real.sqrt (P x) + Δ x * (a ^ 2 * x / Real.sqrt (P x)))) /
          (Δ x * Real.sqrt (P x)) ^ 2 -
        ((d * 1 * Real.sqrt (Q x) + d * x * (c ^ 2 * x / Real.sqrt (Q x))) * Δ x -
          d * x * Real.sqrt (Q x) * (2 * M * x)) / Δ x ^ 2) +
      Real.pi / (2 * sK ^ 3 * sN) *
        (d * sK * sN / (Δ x * Real.sqrt (Q x)) - b * sK * sN / (Δ x * Real.sqrt (P x))) = J x
    have h_arc_simp :
        Real.pi / (2 * sK ^ 3 * sN) *
          (d * sK * sN / (Δ x * Real.sqrt (Q x)) - b * sK * sN / (Δ x * Real.sqrt (P x))) =
        Real.pi / (2 * K) * (d / (Δ x * Real.sqrt (Q x)) - b / (Δ x * Real.sqrt (P x))) := by
      have hsK_eq : sK ^ 3 = K * sK := by rw [pow_succ', hsK2]; ring
      rw [hsK_eq]
      field_simp [hK.ne', hsK.ne', hsN.ne', hΔx.ne', hsPx.ne', hsQx.ne']
    rw [h_arc_simp]
    have hp1 : Real.pi / (2 * K) *
        ((b * (Q x + 2 * c ^ 2 * x ^ 2) * (Δ x * Real.sqrt (P x)) -
          b * x * Q x * (2 * M * x * Real.sqrt (P x) + Δ x * (a ^ 2 * x / Real.sqrt (P x)))) /
          (Δ x * Real.sqrt (P x)) ^ 2 - b / (Δ x * Real.sqrt (P x))) =
        x ^ 2 * Real.pi * (b / (2 * Δ x * Real.sqrt (P x) ^ 3) -
          b * d ^ 2 / (Δ x ^ 2 * Real.sqrt (P x))) := by
      field_simp [hK.ne', hΔx.ne', hsPx.ne']
      simp only [hsPx2]
      dsimp [P, Q, Δ, M, N, K]; ring
    have hp2 : Real.pi / (2 * K) *
        (-(((d * 1 * Real.sqrt (Q x) + d * x * (c ^ 2 * x / Real.sqrt (Q x))) * Δ x -
          d * x * Real.sqrt (Q x) * (2 * M * x)) / Δ x ^ 2) + d / (Δ x * Real.sqrt (Q x))) =
        x ^ 2 * Real.pi * (d ^ 3 / (Δ x ^ 2 * Real.sqrt (Q x))) := by
      field_simp [hK.ne', hΔx.ne', hsQx.ne']
      simp only [hsQx2]
      dsimp [P, Q, Δ, M, N, K]; ring
    dsimp only [J]
    linarith [hp1, hp2]
  let L := (Real.pi / (2 * K)) * (b * c ^ 2 / (M * a) - d * c / M) +
    (Real.pi / (2 * sK ^ 3 * sN)) * (Real.arcsin (d * sK / sM) - Real.arcsin (b * sK / sM))
  have hF_top : Tendsto F atTop (𝓝 L) := by
    have hrP : Tendsto (fun x : ℝ ↦ x / Real.sqrt (P x)) atTop (𝓝 (1 / a)) := by
      simpa [P, Real.sqrt_sq ha.le] using tendsto_div_sqrt_mul_sq_add (sq_pos_of_pos ha) zero_lt_one
    have hrQ : Tendsto (fun x : ℝ ↦ x / Real.sqrt (Q x)) atTop (𝓝 (1 / c)) := by
      simpa [Q, Real.sqrt_sq hc.le] using tendsto_div_sqrt_mul_sq_add (sq_pos_of_pos hc) zero_lt_one
    have hrΔ : Tendsto (fun x : ℝ ↦ x / Real.sqrt (Δ x)) atTop (𝓝 (1 / sM)) :=
      tendsto_div_sqrt_mul_sq_add hM hN
    have ht1 : Tendsto (fun x : ℝ ↦ b * x * Q x / (Δ x * Real.sqrt (P x))) atTop
        (𝓝 (b * c ^ 2 / (M * a))) := by
      have hraw := ((hrΔ.pow 2).div (hrQ.pow 2) (by positivity)).mul hrP |>.const_mul b
      have hval : b * (((1 / sM) ^ 2 / (1 / c) ^ 2) * (1 / a)) = b * c ^ 2 / (M * a) := by
        field_simp [hsM.ne', hM.ne', hc.ne', ha.ne']; rw [hsM2]
      rw [hval] at hraw
      refine hraw.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      dsimp only [Pi.div_apply]
      have hsPx : Real.sqrt (P x) ≠ 0 := (Real.sqrt_pos.mpr (by dsimp [P]; positivity)).ne'
      have hsQx : 0 < Q x := by dsimp [Q]; positivity
      have hsΔx : 0 < Δ x := by dsimp [Δ]; positivity
      rw [div_pow, div_pow, Real.sq_sqrt hsQx.le, Real.sq_sqrt hsΔx.le]
      field_simp [hx.ne', hsPx, hsQx.ne', hsΔx.ne']
    have ht2 : Tendsto (fun x : ℝ ↦ d * x * Real.sqrt (Q x) / Δ x) atTop (𝓝 (d * c / M)) := by
      have hraw := ((hrΔ.pow 2).div hrQ (by positivity)).const_mul d
      have hval : d * ((1 / sM) ^ 2 / (1 / c)) = d * c / M := by
        field_simp [hsM.ne', hM.ne', hc.ne']; rw [hsM2]
      rw [hval] at hraw
      refine hraw.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      dsimp only [Pi.div_apply]
      have hsQx : 0 < Q x := by dsimp [Q]; positivity
      have hsΔx : 0 < Δ x := by dsimp [Δ]; positivity
      rw [div_pow, Real.sq_sqrt hsΔx.le]
      field_simp [hx.ne', (Real.sqrt_pos.mpr hsQx).ne', hsΔx.ne']
    have ha2 : Tendsto (fun x : ℝ ↦ Real.arcsin (d * sK * x / Real.sqrt (Δ x))) atTop
        (𝓝 (Real.arcsin (d * sK / sM))) := by
      have hz := hrΔ.const_mul (d * sK)
      simp only [mul_one_div] at hz
      exact (Real.continuous_arcsin.continuousAt.tendsto.comp hz).congr fun x ↦ by
        simp [mul_div_assoc]
    have ha1 : Tendsto (fun x : ℝ ↦ Real.arcsin (b * sK * x / Real.sqrt (Δ x))) atTop
        (𝓝 (Real.arcsin (b * sK / sM))) := by
      have hz := hrΔ.const_mul (b * sK)
      simp only [mul_one_div] at hz
      exact (Real.continuous_arcsin.continuousAt.tendsto.comp hz).congr fun x ↦ by
        simp [mul_div_assoc]
    exact (((ht1.sub ht2).const_mul (Real.pi / (2 * K))).add
      ((ha2.sub ha1).const_mul (Real.pi / (2 * sK ^ 3 * sN))))
  obtain ⟨hx_int, hx_val⟩ := integrable_and_integral_of_odd_hasDerivAt_nonneg hF_odd hF_deriv
    (fun x ↦ by rw [← (hy x).2]; exact integral_nonneg fun _ ↦ by dsimp [f]; positivity) hF_top
  have hf_int := integrable_prod_of_nonneg hcont (fun _ ↦ by dsimp [f]; positivity) hy hx_int
  rw [integralI1_def, show (∫ p : ℝ × ℝ, p.1 ^ 2 / ((a ^ 2 * p.1 ^ 2 + b ^ 2 * p.2 ^ 2 + 1) ^ 2 *
    (c ^ 2 * p.1 ^ 2 + d ^ 2 * p.2 ^ 2 + 1))) = ∫ p, f p ∂volume from rfl,
    Measure.volume_eq_prod, integral_prod f hf_int]
  simp_rw [(hy _).2]
  rw [hx_val]
  have hcomp1 : Real.arcsin (d * sK / sM) + Real.arcsin (c * sN / sM) = Real.pi / 2 := by
    refine arcsin_add_arcsin_eq_pi_div_two (by positivity) (by positivity) ?_
    field_simp [hsM.ne']; rw [hsK2, hsN2, hsM2]; linarith [hM_eq2]
  have hcomp2 : Real.arcsin (b * sK / sM) + Real.arcsin (a * sN / sM) = Real.pi / 2 := by
    refine arcsin_add_arcsin_eq_pi_div_two (by positivity) (by positivity) ?_
    field_simp [hsM.ne']; rw [hsK2, hsN2, hsM2]; linarith [hM_eq1]
  have harc_diff : Real.arcsin (d * sK / sM) - Real.arcsin (b * sK / sM) =
      Real.arcsin (a * sN / sM) - Real.arcsin (c * sN / sM) := by linarith
  have hbc_sub_ad : b * c - a * d ≠ 0 := by nlinarith
  have hbc_add_ad : b * c + a * d ≠ 0 := by positivity
  have hM_fac : M = (b * c - a * d) * (b * c + a * d) := by dsimp [M]; ring
  have hrat_simp : 2 * (Real.pi / (2 * K) * (b * c ^ 2 / (M * a) - d * c / M)) =
      (c / a) * Real.pi / (K * (b * c + a * d)) := by
    rw [hM_fac]
    field_simp [hK.ne', ha.ne', hbc_sub_ad, hbc_add_ad]
  dsimp only [L]
  rw [mul_add, hrat_simp, harc_diff]
  dsimp only [K, N, M, sK, sN, sM]
  field_simp [hsK.ne', hsN.ne']

private lemma integrable_and_integral_symm_sum_prod {Λ₁ Λ₂ : ℝ} (h₁ : 0 < Λ₁) (h₂ : 0 < Λ₂) :
    let f : ℝ × ℝ → ℝ := fun p ↦
      p.1 ^ 2 / ((p.1 ^ 2 + p.2 ^ 2 + 1) ^ 2 * (Λ₁ ^ 2 * p.1 ^ 2 + Λ₂ ^ 2 * p.2 ^ 2 + 1)) +
        p.1 ^ 2 / ((Λ₁ ^ 2 * p.1 ^ 2 + Λ₂ ^ 2 * p.2 ^ 2 + 1) ^ 2 * (p.1 ^ 2 + p.2 ^ 2 + 1))
    Integrable f (volume.prod volume) ∧ (∫ p : ℝ × ℝ, f p) = Real.pi / ((Λ₁ + Λ₂) * Λ₁) := by
  intro f
  have hcont : Continuous f := by
    refine Continuous.add ?_ ?_ <;>
      exact Continuous.div (by fun_prop) (by fun_prop) (fun _ ↦ by positivity)
  let p_fn : ℝ → ℝ := fun x ↦ Real.sqrt (x ^ 2 + 1)
  let q_fn : ℝ → ℝ := fun x ↦ Real.sqrt (Λ₁ ^ 2 * x ^ 2 + 1)
  let J : ℝ → ℝ := fun x ↦
    Real.pi * x ^ 2 * (Λ₂ * p_fn x ^ 3 + 2 * Λ₂ * p_fn x * q_fn x ^ 2 +
      2 * p_fn x ^ 2 * q_fn x + q_fn x ^ 3) /
      (2 * p_fn x ^ 3 * q_fn x ^ 3 * (Λ₂ * p_fn x + q_fn x) ^ 2)
  have hy : ∀ x : ℝ, Integrable (fun y : ℝ ↦ f (x, y)) ∧ (∫ y : ℝ, f (x, y)) = J x := by
    intro x
    let p := p_fn x; let q := q_fn x
    have hp : 0 < p := Real.sqrt_pos.mpr (by positivity)
    have hq : 0 < q := Real.sqrt_pos.mpr (by positivity)
    have hp2 : p ^ 2 = x ^ 2 + 1 := Real.sq_sqrt (by positivity)
    have hq2 : q ^ 2 = Λ₁ ^ 2 * x ^ 2 + 1 := Real.sq_sqrt (by positivity)
    have hker : ∀ y : ℝ, f (x, y) = x ^ 2 *
        (((p ^ 2 + 1 ^ 2 * y ^ 2) ^ 2 * (q ^ 2 + Λ₂ ^ 2 * y ^ 2))⁻¹ +
          ((q ^ 2 + Λ₂ ^ 2 * y ^ 2) ^ 2 * (p ^ 2 + 1 ^ 2 * y ^ 2))⁻¹) := by
      intro y; dsimp [f]; rw [hp2, hq2, mul_add, div_eq_mul_inv, div_eq_mul_inv]; ring_nf
    by_cases hqp : Λ₂ * p = q
    · have hcube := integrable_and_integral_inv_add_sq_cube hp
      have hker_eq : ∀ y : ℝ, f (x, y) =
          x ^ 2 * (Λ₂ ^ 2)⁻¹ * (1 + (Λ₂ ^ 2)⁻¹) * ((p ^ 2 + y ^ 2) ^ 3)⁻¹ := by
        intro y; rw [hker y, ← hqp]
        have hU : p ^ 2 + y ^ 2 ≠ 0 := by positivity
        field_simp [h₂.ne', hU]
      refine ⟨(hcube.1.const_mul _).congr (Eventually.of_forall fun y ↦ (hker_eq y).symm), ?_⟩
      simp_rw [hker_eq, integral_const_mul, hcube.2]
      dsimp only [J]; change _ = Real.pi * x ^ 2 *
        (Λ₂ * p ^ 3 + 2 * Λ₂ * p * q ^ 2 + 2 * p ^ 2 * q + q ^ 3) /
        (2 * p ^ 3 * q ^ 3 * (Λ₂ * p + q) ^ 2)
      rw [← hqp]; field_simp [hp.ne', h₂.ne']; ring
    · have hΔ1 : 1 ^ 2 * q ^ 2 - Λ₂ ^ 2 * p ^ 2 ≠ 0 := by
        intro h; apply hqp
        have hsq_eq : (Λ₂ * p) ^ 2 = q ^ 2 := by linear_combination -h
        nlinarith [sq_eq_sq₀ (by positivity) hq.le |>.mp hsq_eq]
      have hΔ2 : Λ₂ ^ 2 * p ^ 2 - 1 ^ 2 * q ^ 2 ≠ 0 := by intro h; exact hΔ1 (by linarith)
      obtain ⟨hi1, hv1⟩ := integrable_and_integral_inv_sq_mul_inv (sq_pos_of_pos hp)
        (sq_pos_of_pos hq) zero_lt_one h₂ hΔ1
      obtain ⟨hi2, hv2⟩ := integrable_and_integral_inv_sq_mul_inv (sq_pos_of_pos hq)
        (sq_pos_of_pos hp) h₂ zero_lt_one hΔ2
      refine ⟨((hi1.add hi2).const_mul (x ^ 2)).congr
        (Eventually.of_forall fun y ↦ (hker y).symm), ?_⟩
      simp_rw [hker]
      rw [integral_const_mul, integral_add hi1 hi2, hv1, hv2,
        Real.sqrt_sq hp.le, Real.sqrt_sq hq.le]
      dsimp only [J]; change _ = Real.pi * x ^ 2 *
        (Λ₂ * p ^ 3 + 2 * Λ₂ * p * q ^ 2 + 2 * p ^ 2 * q + q ^ 3) /
        (2 * p ^ 3 * q ^ 3 * (Λ₂ * p + q) ^ 2)
      have hsub : q - Λ₂ * p ≠ 0 := sub_ne_zero.mpr (Ne.symm hqp)
      have hadd : Λ₂ * p + q ≠ 0 := by positivity
      have hf1 : 1 ^ 2 * q ^ 2 - Λ₂ ^ 2 * p ^ 2 = (q - Λ₂ * p) * (Λ₂ * p + q) := by ring
      have hf2 : Λ₂ ^ 2 * p ^ 2 - 1 ^ 2 * q ^ 2 = -(q - Λ₂ * p) * (Λ₂ * p + q) := by ring
      rw [hf1, hf2]
      field_simp [hp.ne', hq.ne', hsub, hadd]
      ring
  let H : ℝ → ℝ := fun x ↦
    Real.pi * x ^ 3 / (2 * p_fn x * q_fn x * (Λ₂ * p_fn x + q_fn x))
  have hH_odd : ∀ x, H (-x) = -H x := by
    intro x
    have hp_ev : p_fn (-x) = p_fn x := by simp [p_fn]
    have hq_ev : q_fn (-x) = q_fn x := by simp [q_fn]
    dsimp [H]; rw [hp_ev, hq_ev]; ring
  have hH_deriv : ∀ x, HasDerivAt H (J x) x := by
    intro x
    let p := p_fn x; let q := q_fn x
    have hp : 0 < p := Real.sqrt_pos.mpr (by positivity)
    have hq : 0 < q := Real.sqrt_pos.mpr (by positivity)
    have hp2 : p ^ 2 = x ^ 2 + 1 := Real.sq_sqrt (by positivity)
    have hq2 : q ^ 2 = Λ₁ ^ 2 * x ^ 2 + 1 := Real.sq_sqrt (by positivity)
    have hdp : HasDerivAt p_fn (x / p) x := by
      simpa [p_fn, p] using hasDerivAt_sqrt_mul_sq_add zero_le_one zero_lt_one x
    have hdq : HasDerivAt q_fn (Λ₁ ^ 2 * x / q) x :=
      hasDerivAt_sqrt_mul_sq_add (sq_nonneg Λ₁) zero_lt_one x
    have hd_num : HasDerivAt (fun t : ℝ ↦ Real.pi * t ^ 3) (Real.pi * (3 * x ^ 2)) x :=
      (hasDerivAt_pow 3 x).const_mul Real.pi
    have hd_den := ((hdp.const_mul 2).mul hdq).mul ((hdp.const_mul Λ₂).add hdq)
    refine (hd_num.div hd_den (by change 2 * p * q * (Λ₂ * p + q) ≠ 0; positivity)).congr_deriv ?_
    change (Real.pi * (3 * x ^ 2) * (2 * p * q * (Λ₂ * p + q)) -
        Real.pi * x ^ 3 *
          ((2 * (x / p) * q + 2 * p * (Λ₁ ^ 2 * x / q)) * (Λ₂ * p + q) +
            2 * p * q * (Λ₂ * (x / p) + Λ₁ ^ 2 * x / q))) /
        (2 * p * q * (Λ₂ * p + q)) ^ 2 =
      Real.pi * x ^ 2 * (Λ₂ * p ^ 3 + 2 * Λ₂ * p * q ^ 2 + 2 * p ^ 2 * q + q ^ 3) /
        (2 * p ^ 3 * q ^ 3 * (Λ₂ * p + q) ^ 2)
    have hadd : Λ₂ * p + q ≠ 0 := by positivity
    field_simp [hp.ne', hq.ne', hadd]
    linear_combination
      x ^ 2 * q * (2 * Λ₂ * p * q + q ^ 2) * hp2 +
      x ^ 2 * p * (Λ₂ * p ^ 2 + 2 * p * q) * hq2
  have hH_top : Tendsto H atTop (𝓝 (Real.pi / (2 * Λ₁ * (Λ₂ + Λ₁)))) := by
    have hrp : Tendsto (fun x : ℝ ↦ x / p_fn x) atTop (𝓝 1) := by
      simpa [p_fn] using tendsto_div_sqrt_mul_sq_add zero_lt_one zero_lt_one
    have hrq : Tendsto (fun x : ℝ ↦ x / q_fn x) atTop (𝓝 (1 / Λ₁)) := by
      simpa [q_fn, Real.sqrt_sq h₁.le] using
        tendsto_div_sqrt_mul_sq_add (sq_pos_of_pos h₁) zero_lt_one
    have hrs : Tendsto (fun x : ℝ ↦ 1 / (Λ₂ / (x / p_fn x) + 1 / (x / q_fn x))) atTop
        (𝓝 (1 / (Λ₂ / 1 + 1 / (1 / Λ₁)))) :=
      tendsto_const_nhds.div
        ((tendsto_const_nhds.div hrp one_ne_zero).add
          (tendsto_const_nhds.div hrq (one_div_ne_zero h₁.ne')))
        (by rw [div_one, one_div_one_div]; positivity)
    have hraw := (((hrp.mul hrq).mul hrs).const_mul (Real.pi / 2))
    have hval : (Real.pi / 2) * (1 * (1 / Λ₁) * (1 / (Λ₂ / 1 + 1 / (1 / Λ₁)))) =
        Real.pi / (2 * Λ₁ * (Λ₂ + Λ₁)) := by field_simp [h₁.ne', (by positivity : Λ₂ + Λ₁ ≠ 0)]
    rw [hval] at hraw
    refine hraw.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hpx : 0 < p_fn x := Real.sqrt_pos.mpr (by positivity)
    have hqx : 0 < q_fn x := Real.sqrt_pos.mpr (by positivity)
    dsimp only [H]
    field_simp [hx.ne', hpx.ne', hqx.ne', (by positivity : Λ₂ * p_fn x + q_fn x ≠ 0)]
  obtain ⟨hx_int, hx_val⟩ := integrable_and_integral_of_odd_hasDerivAt_nonneg hH_odd hH_deriv
    (fun x ↦ by rw [← (hy x).2]; exact integral_nonneg fun _ ↦ by dsimp [f]; positivity) hH_top
  have hf_int := integrable_prod_of_nonneg hcont (fun _ ↦ by dsimp [f]; positivity) hy hx_int
  refine ⟨hf_int, ?_⟩
  rw [Measure.volume_eq_prod, integral_prod f hf_int]
  simp_rw [(hy _).2]
  rw [hx_val]
  field_simp [h₁.ne', (by positivity : Λ₂ + Λ₁ ≠ 0), (by positivity : Λ₁ + Λ₂ ≠ 0)]
  ring

/-- Unconditional symmetric-sum identity
`I₁(1, 1, Λ₁, Λ₂) + I₁(Λ₁, Λ₂, 1, 1) = π / ((Λ₁ + Λ₂) Λ₁)` for all `0 < Λ₁` and `0 < Λ₂`. -/
theorem integralI1_symm_add {Λ₁ Λ₂ : ℝ} (h₁ : 0 < Λ₁) (h₂ : 0 < Λ₂) :
    integralI1 1 1 Λ₁ Λ₂ + integralI1 Λ₁ Λ₂ 1 1 = Real.pi / ((Λ₁ + Λ₂) * Λ₁) := by
  obtain ⟨hf_sum_int, hf_sum_val⟩ := integrable_and_integral_symm_sum_prod h₁ h₂
  have hf_sum_vol : Integrable (fun p : ℝ × ℝ ↦
      p.1 ^ 2 / ((p.1 ^ 2 + p.2 ^ 2 + 1) ^ 2 * (Λ₁ ^ 2 * p.1 ^ 2 + Λ₂ ^ 2 * p.2 ^ 2 + 1)) +
        p.1 ^ 2 / ((Λ₁ ^ 2 * p.1 ^ 2 + Λ₂ ^ 2 * p.2 ^ 2 + 1) ^ 2 * (p.1 ^ 2 + p.2 ^ 2 + 1))) := by
    rwa [Measure.volume_eq_prod]
  let f₁ : ℝ × ℝ → ℝ := fun p ↦
    p.1 ^ 2 / ((1 ^ 2 * p.1 ^ 2 + 1 ^ 2 * p.2 ^ 2 + 1) ^ 2 *
      (Λ₁ ^ 2 * p.1 ^ 2 + Λ₂ ^ 2 * p.2 ^ 2 + 1))
  let f₂ : ℝ × ℝ → ℝ := fun p ↦
    p.1 ^ 2 / ((Λ₁ ^ 2 * p.1 ^ 2 + Λ₂ ^ 2 * p.2 ^ 2 + 1) ^ 2 *
      (1 ^ 2 * p.1 ^ 2 + 1 ^ 2 * p.2 ^ 2 + 1))
  have hc1 : Continuous f₁ := Continuous.div (by fun_prop) (by fun_prop) (fun _ ↦ by positivity)
  have hc2 : Continuous f₂ := Continuous.div (by fun_prop) (by fun_prop) (fun _ ↦ by positivity)
  have hi1 : Integrable f₁ := hf_sum_vol.mono' hc1.aestronglyMeasurable
    (Eventually.of_forall fun p ↦ by
      rw [Real.norm_of_nonneg (by dsimp [f₁]; positivity)]
      dsimp [f₁]; simp only [one_pow, one_mul]
      linarith [show 0 ≤ p.1 ^ 2 /
        ((Λ₁ ^ 2 * p.1 ^ 2 + Λ₂ ^ 2 * p.2 ^ 2 + 1) ^ 2 * (p.1 ^ 2 + p.2 ^ 2 + 1)) by positivity])
  have hi2 : Integrable f₂ := hf_sum_vol.mono' hc2.aestronglyMeasurable
    (Eventually.of_forall fun p ↦ by
      rw [Real.norm_of_nonneg (by dsimp [f₂]; positivity)]
      dsimp [f₂]; simp only [one_pow, one_mul]
      linarith [show 0 ≤ p.1 ^ 2 /
        ((p.1 ^ 2 + p.2 ^ 2 + 1) ^ 2 * (Λ₁ ^ 2 * p.1 ^ 2 + Λ₂ ^ 2 * p.2 ^ 2 + 1)) by positivity])
  rw [integralI1_def, integralI1_def]
  change (∫ p, f₁ p) + (∫ p, f₂ p) = _
  rw [← integral_add hi1 hi2, ← hf_sum_val]
  refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
  dsimp [f₁, f₂]; simp only [one_pow, one_mul]

/-! ### `V₁` potential integral, orthogonal coordinate reduction, and trace formula -/

/-- Real two-dimensional momentum integral factor of `V₁` in the matrix-vector convention
`vecNormSq`. -/
noncomputable def potentialIntegralVec (K L : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  ∫ ξ : Fin 2 → ℝ, vecNormSq (K - L) ξ *
    (((vecNormSq K ξ + 1) ^ 2 * (vecNormSq L ξ + 1))⁻¹ +
      ((vecNormSq K ξ + 1) * (vecNormSq L ξ + 1) ^ 2)⁻¹)

theorem potentialIntegralVec_def (K L : Matrix (Fin 2) (Fin 2) ℝ) :
    potentialIntegralVec K L =
      ∫ ξ : Fin 2 → ℝ, vecNormSq (K - L) ξ *
        (((vecNormSq K ξ + 1) ^ 2 * (vecNormSq L ξ + 1))⁻¹ +
          ((vecNormSq K ξ + 1) * (vecNormSq L ξ + 1) ^ 2)⁻¹) := by
  rfl

/-- Full complex `V₁` spectral action contribution `2 κ |Φ|² potentialIntegralVec K L`. -/
noncomputable def potentialV1Vec (K L : Matrix (Fin 2) (Fin 2) ℝ) (Φ κ : ℂ) : ℂ :=
  2 * κ * (Complex.normSq Φ : ℂ) * (potentialIntegralVec K L : ℂ)

theorem potentialV1Vec_def (K L : Matrix (Fin 2) (Fin 2) ℝ) (Φ κ : ℂ) :
    potentialV1Vec K L Φ κ =
      2 * κ * (Complex.normSq Φ : ℂ) * (potentialIntegralVec K L : ℂ) := by
  rfl

/-- Real two-dimensional momentum integral factor of `V₁` in the zweibein-covector convention
`frameNormSq`. -/
noncomputable def potentialIntegralFrame (K L : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  ∫ ξ : Fin 2 → ℝ, frameNormSq (K - L) ξ *
    (((frameNormSq K ξ + 1) ^ 2 * (frameNormSq L ξ + 1))⁻¹ +
      ((frameNormSq K ξ + 1) * (frameNormSq L ξ + 1) ^ 2)⁻¹)

theorem potentialIntegralFrame_def (K L : Matrix (Fin 2) (Fin 2) ℝ) :
    potentialIntegralFrame K L =
      ∫ ξ : Fin 2 → ℝ, frameNormSq (K - L) ξ *
        (((frameNormSq K ξ + 1) ^ 2 * (frameNormSq L ξ + 1))⁻¹ +
          ((frameNormSq K ξ + 1) * (frameNormSq L ξ + 1) ^ 2)⁻¹) := by
  rfl

/-- Exact transpose bridge `potentialIntegralFrame K L = potentialIntegralVec Kᵀ Lᵀ`. -/
@[simp]
theorem potentialIntegralFrame_eq_potentialIntegralVec_transpose
    (K L : Matrix (Fin 2) (Fin 2) ℝ) :
    potentialIntegralFrame K L = potentialIntegralVec Kᵀ Lᵀ := by
  rw [potentialIntegralFrame_def, potentialIntegralVec_def]
  simp_rw [frameNormSq_eq_vecNormSq_transpose, transpose_sub]

/-- Integrated `𝔟₀ 𝔞₁ 𝔟₀ 𝔞₁ 𝔟₀` trace equal to `2 κ |Φ|² potentialIntegralFrame K L` when
`χ² = κ`. -/
theorem integral_trace_symbolB0_symbolA1_symbolB0_symbolA1_symbolB0
    (K L : Matrix (Fin 2) (Fin 2) ℝ) (Φ χ κ : ℂ) (hχ : χ ^ 2 = κ) :
    (∫ ξ : Fin 2 → ℝ,
        (symbolB0 K L ξ * symbolA1 K L Φ χ ξ * symbolB0 K L ξ *
          symbolA1 K L Φ χ ξ * symbolB0 K L ξ).trace) =
      2 * κ * (Complex.normSq Φ : ℂ) * (potentialIntegralFrame K L : ℂ) := by
  let g : (Fin 2 → ℝ) → ℝ := fun ξ ↦ frameNormSq (K - L) ξ *
    (((frameNormSq K ξ + 1) ^ 2 * (frameNormSq L ξ + 1))⁻¹ +
      ((frameNormSq K ξ + 1) * (frameNormSq L ξ + 1) ^ 2)⁻¹)
  have hrew : ∀ ξ : Fin 2 → ℝ,
      (symbolB0 K L ξ * symbolA1 K L Φ χ ξ * symbolB0 K L ξ *
        symbolA1 K L Φ χ ξ * symbolB0 K L ξ).trace =
      (2 * κ * (Complex.normSq Φ : ℂ)) * ((g ξ : ℝ) : ℂ) := by
    intro ξ
    rw [trace_symbolB0_symbolA1_symbolB0_symbolA1_symbolB0 K L Φ χ κ hχ ξ]
    dsimp [g]; push_cast; simp only [_root_.mul_inv_rev]; ring
  simp_rw [hrew]
  rw [integral_const_mul, potentialIntegralFrame_def]
  congr 1
  by_cases hint : Integrable g
  · exact integral_complex_ofReal g hint
  · have hni : ¬ Integrable (fun ξ : Fin 2 → ℝ ↦ ((g ξ : ℝ) : ℂ)) := fun hc ↦
      hint ((Complex.reCLM.integrable_comp hc).congr
        (Eventually.of_forall fun ξ ↦ Complex.ofReal_re (g ξ)))
    rw [integral_undef hni, integral_undef hint, Complex.ofReal_zero]

private lemma abs_det_of_mem_orthogonalGroup {S : Matrix (Fin 2) (Fin 2) ℝ}
    (hS : S ∈ Matrix.orthogonalGroup (Fin 2) ℝ) : |S.det| = 1 := by
  have hSS : S * Sᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin 2) ℝ).mp hS
  have h1 : S.det ^ 2 = 1 := by
    calc
      S.det ^ 2 = S.det * Sᵀ.det := by rw [det_transpose, sq]
      _ = (S * Sᵀ).det := (det_mul S Sᵀ).symm
      _ = 1 := by rw [hSS, det_one]
  have h2 : |S.det| ^ 2 = 1 ^ 2 := by rw [sq_abs, h1, one_pow]
  exact (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp h2

/-- Orthogonal coordinate-change reduction of `potentialIntegralVec K L` under `ξ = (K⁻¹ * S) *ᵥ η`
when `S ∈ O(2)` diagonalizes `(L * K⁻¹)ᵀ * (L * K⁻¹)` to `Λᵀ * Λ`. -/
theorem potentialIntegralVec_eq_orthogonal_coord (K L S : Matrix (Fin 2) (Fin 2) ℝ) (Λ₁ Λ₂ : ℝ)
    (hK : K.det ≠ 0) (hS : S ∈ Matrix.orthogonalGroup (Fin 2) ℝ)
    (hdiag : Sᵀ * (K⁻¹)ᵀ * Lᵀ * L * K⁻¹ * S =
      (diagonal ![Λ₁, Λ₂])ᵀ * diagonal ![Λ₁, Λ₂]) :
    potentialIntegralVec K L =
      |K.det|⁻¹ * ∫ η : Fin 2 → ℝ, vecNormSq (S - L * K⁻¹ * S) η *
        (((vecNormSq 1 η + 1) ^ 2 * (vecNormSq (diagonal ![Λ₁, Λ₂]) η + 1))⁻¹ +
          ((vecNormSq 1 η + 1) * (vecNormSq (diagonal ![Λ₁, Λ₂]) η + 1) ^ 2)⁻¹) := by
  have hu : IsUnit K.det := isUnit_iff_ne_zero.mpr hK
  have hStS : Sᵀ * S = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin 2) ℝ).mp hS
  let P := K⁻¹ * S
  have hSdet : |S.det| = 1 := abs_det_of_mem_orthogonalGroup hS
  have hP_abs : |P.det| = |K.det|⁻¹ := by
    dsimp [P]
    rw [det_mul, det_nonsing_inv, Ring.inverse_eq_inv', abs_mul, abs_inv, hSdet, mul_one]
  have hP_ne : P.det ≠ 0 := abs_ne_zero.mp (by rw [hP_abs]; exact inv_ne_zero (abs_ne_zero.mpr hK))
  rw [potentialIntegralVec_def, integral_comp_mulVec_abs_det P hP_ne, hP_abs]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun η ↦ ?_)
  dsimp only
  have hKP : K * P = S := by dsimp [P]; rw [← Matrix.mul_assoc, mul_nonsing_inv K hu, one_mul]
  have hLP : L * P = L * K⁻¹ * S := by dsimp [P]; rw [Matrix.mul_assoc]
  have hdiff : vecNormSq (K - L) (P *ᵥ η) = vecNormSq (S - L * K⁻¹ * S) η := by
    rw [vecNormSq_mulVec, sub_mul, hKP, hLP]
  have hK_norm : vecNormSq K (P *ᵥ η) = vecNormSq 1 η := by
    rw [vecNormSq_mulVec, hKP, vecNormSq_eq_quadForm, hStS,
      vecNormSq_eq_quadForm, transpose_one, one_mul]
  have hL_norm : vecNormSq L (P *ᵥ η) = vecNormSq (diagonal ![Λ₁, Λ₂]) η := by
    rw [vecNormSq_mulVec, hLP, vecNormSq_eq_quadForm, vecNormSq_eq_quadForm]
    have htr : (L * K⁻¹ * S)ᵀ * (L * K⁻¹ * S) = Sᵀ * (K⁻¹)ᵀ * Lᵀ * L * K⁻¹ * S := by
      simp only [transpose_mul, Matrix.mul_assoc]
    rw [htr, hdiag]
  rw [hdiff, hK_norm, hL_norm]

private lemma integral_prod_odd_first_coord (g : ℝ × ℝ → ℝ)
    (hodd : ∀ x y : ℝ, g (-x, y) = -g (x, y)) :
    (∫ p : ℝ × ℝ, g p) = 0 := by
  let e : ℝ × ℝ ≃ᵐ ℝ × ℝ := (MeasurableEquiv.neg ℝ).prodCongr (MeasurableEquiv.refl ℝ)
  have hmp : MeasurePreserving e (volume.prod volume) (volume.prod volume) :=
    (Measure.measurePreserving_neg volume).prod (MeasurePreserving.id volume)
  have hmp_vol : MeasurePreserving e volume volume := by rwa [Measure.volume_eq_prod]
  have heq : (∫ p : ℝ × ℝ, g p) = -(∫ p : ℝ × ℝ, g p) := by
    calc
      (∫ p : ℝ × ℝ, g p) = ∫ p : ℝ × ℝ, g (e p) := (hmp_vol.integral_comp' g).symm
      _ = ∫ p : ℝ × ℝ, -g p := integral_congr_ae (Eventually.of_forall fun p ↦ hodd p.1 p.2)
      _ = -(∫ p : ℝ × ℝ, g p) := integral_neg g
  linarith

/-- Parity elimination of the `η₀ η₁` cross term and decomposition of `potentialIntegralVec K L`
into `integralI1` values. -/
theorem potentialIntegralVec_eq_integralI1_sum (K L S : Matrix (Fin 2) (Fin 2) ℝ) (Λ₁ Λ₂ : ℝ)
    (hK : K.det ≠ 0) (hS : S ∈ Matrix.orthogonalGroup (Fin 2) ℝ) (hΛ₁ : 0 < Λ₁) (hΛ₂ : 0 < Λ₂)
    (hdiag : Sᵀ * (K⁻¹)ᵀ * Lᵀ * L * K⁻¹ * S =
      (diagonal ![Λ₁, Λ₂])ᵀ * diagonal ![Λ₁, Λ₂]) :
    potentialIntegralVec K L =
      |K.det|⁻¹ * (((S - L * K⁻¹ * S) 0 0 ^ 2 + (S - L * K⁻¹ * S) 1 0 ^ 2) *
          (integralI1 1 1 Λ₁ Λ₂ + integralI1 Λ₁ Λ₂ 1 1) +
        ((S - L * K⁻¹ * S) 1 1 ^ 2 + (S - L * K⁻¹ * S) 0 1 ^ 2) *
          (integralI1 1 1 Λ₂ Λ₁ + integralI1 Λ₂ Λ₁ 1 1)) := by
  let W := S - L * K⁻¹ * S
  rw [potentialIntegralVec_eq_orthogonal_coord K L S Λ₁ Λ₂ hK hS hdiag, integral_fin_two_eq_prod]
  congr 1
  let D : ℝ × ℝ → ℝ := fun p ↦
    (((p.1 ^ 2 + p.2 ^ 2 + 1) ^ 2 * (Λ₁ ^ 2 * p.1 ^ 2 + Λ₂ ^ 2 * p.2 ^ 2 + 1))⁻¹ +
      ((p.1 ^ 2 + p.2 ^ 2 + 1) * (Λ₁ ^ 2 * p.1 ^ 2 + Λ₂ ^ 2 * p.2 ^ 2 + 1) ^ 2)⁻¹)
  let Dswap : ℝ × ℝ → ℝ := fun p ↦
    (((p.1 ^ 2 + p.2 ^ 2 + 1) ^ 2 * (Λ₂ ^ 2 * p.1 ^ 2 + Λ₁ ^ 2 * p.2 ^ 2 + 1))⁻¹ +
      ((p.1 ^ 2 + p.2 ^ 2 + 1) * (Λ₂ ^ 2 * p.1 ^ 2 + Λ₁ ^ 2 * p.2 ^ 2 + 1) ^ 2)⁻¹)
  have hDswap : ∀ p : ℝ × ℝ, Dswap p.swap = D p := by
    intro p
    dsimp [D, Dswap]
    rw [add_comm (p.2 ^ 2) (p.1 ^ 2), add_comm (Λ₂ ^ 2 * p.2 ^ 2) (Λ₁ ^ 2 * p.1 ^ 2)]
  have hD_pos : ∀ p, 0 ≤ D p := fun _ ↦ by dsimp [D]; positivity
  obtain ⟨h1_prod, _⟩ := integrable_and_integral_symm_sum_prod hΛ₁ hΛ₂
  obtain ⟨h2_prod, _⟩ := integrable_and_integral_symm_sum_prod hΛ₂ hΛ₁
  have hi_x2 : Integrable (fun p : ℝ × ℝ ↦ p.1 ^ 2 * D p) := by
    rw [Measure.volume_eq_prod]
    refine h1_prod.congr (Eventually.of_forall fun p ↦ ?_)
    dsimp [D]; simp only [div_eq_mul_inv]; ring
  have hmp_swap : MeasurePreserving (MeasurableEquiv.prodComm : ℝ × ℝ ≃ᵐ ℝ × ℝ) volume volume := by
    rw [Measure.volume_eq_prod]; exact Measure.measurePreserving_swap
  have hi_swap : Integrable (fun p : ℝ × ℝ ↦ p.1 ^ 2 * Dswap p) := by
    rw [Measure.volume_eq_prod]
    refine h2_prod.congr (Eventually.of_forall fun p ↦ ?_)
    dsimp [Dswap]; simp only [div_eq_mul_inv]; ring
  have hi_y2 : Integrable (fun p : ℝ × ℝ ↦ p.2 ^ 2 * D p) := by
    have hcomp := (hmp_swap.integrable_comp_emb MeasurableEquiv.prodComm.measurableEmbedding
      (g := fun p : ℝ × ℝ ↦ p.1 ^ 2 * Dswap p)).mpr hi_swap
    refine hcomp.congr (Eventually.of_forall fun p ↦ ?_)
    change p.swap.1 ^ 2 * Dswap p.swap = p.2 ^ 2 * D p
    rw [hDswap]; rfl
  have hi_xy : Integrable (fun p : ℝ × ℝ ↦ p.1 * p.2 * D p) := by
    have hc : Continuous (fun p : ℝ × ℝ ↦ p.1 * p.2 * D p) := by
      dsimp [D]
      refine Continuous.mul (by fun_prop) (Continuous.add ?_ ?_) <;>
        exact Continuous.inv₀ (by fun_prop) (fun _ ↦ by positivity)
    refine (hi_x2.add hi_y2).mono' hc.aestronglyMeasurable (Eventually.of_forall fun p ↦ ?_)
    dsimp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hD_pos p)]
    have ham : |p.1 * p.2| ≤ p.1 ^ 2 + p.2 ^ 2 := by
      rw [abs_mul]; nlinarith [sq_nonneg (|p.1| - |p.2|), sq_abs p.1, sq_abs p.2]
    nlinarith [hD_pos p]
  have hW_exp : ∀ p : ℝ × ℝ,
      vecNormSq W ![p.1, p.2] *
        (((vecNormSq 1 ![p.1, p.2] + 1) ^ 2 *
            (vecNormSq (diagonal ![Λ₁, Λ₂]) ![p.1, p.2] + 1))⁻¹ +
          ((vecNormSq 1 ![p.1, p.2] + 1) *
            (vecNormSq (diagonal ![Λ₁, Λ₂]) ![p.1, p.2] + 1) ^ 2)⁻¹) =
      (W 0 0 ^ 2 + W 1 0 ^ 2) * (p.1 ^ 2 * D p) +
        2 * (W 0 0 * W 0 1 + W 1 0 * W 1 1) * (p.1 * p.2 * D p) +
        (W 1 1 ^ 2 + W 0 1 ^ 2) * (p.2 ^ 2 * D p) := by
    intro p
    rw [vecNormSq_one_pair, vecNormSq_diagonal_pair]
    have hw : vecNormSq W ![p.1, p.2] =
        (W 0 0 ^ 2 + W 1 0 ^ 2) * p.1 ^ 2 +
          2 * (W 0 0 * W 0 1 + W 1 0 * W 1 1) * p.1 * p.2 +
          (W 1 1 ^ 2 + W 0 1 ^ 2) * p.2 ^ 2 := by
      rw [vecNormSq_def, Fin.sum_univ_two]; simp [mulVec, dotProduct]; ring
    rw [hw]; dsimp only [D]; ring
  have hi_12 : Integrable (fun p : ℝ × ℝ ↦
      (W 0 0 ^ 2 + W 1 0 ^ 2) * (p.1 ^ 2 * D p) +
        2 * (W 0 0 * W 0 1 + W 1 0 * W 1 1) * (p.1 * p.2 * D p)) :=
    (hi_x2.const_mul _).add (hi_xy.const_mul _)
  simp_rw [show S - L * K⁻¹ * S = W from rfl, hW_exp]
  rw [integral_add hi_12 (hi_y2.const_mul _),
    integral_add (hi_x2.const_mul _) (hi_xy.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul]
  have hodd_zero : (∫ p : ℝ × ℝ, p.1 * p.2 * D p) = 0 :=
    integral_prod_odd_first_coord _ fun x y ↦ by dsimp [D]; ring
  have hx_eq : (∫ p : ℝ × ℝ, p.1 ^ 2 * D p) = integralI1 1 1 Λ₁ Λ₂ + integralI1 Λ₁ Λ₂ 1 1 := by
    rw [integralI1_symm_add hΛ₁ hΛ₂, ← (integrable_and_integral_symm_sum_prod hΛ₁ hΛ₂).2]
    refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
    dsimp [D]; simp only [div_eq_mul_inv]; ring
  have hy_eq : (∫ p : ℝ × ℝ, p.2 ^ 2 * D p) = integralI1 1 1 Λ₂ Λ₁ + integralI1 Λ₂ Λ₁ 1 1 := by
    have hsw : (∫ p : ℝ × ℝ, p.2 ^ 2 * D p) = ∫ p : ℝ × ℝ, p.1 ^ 2 * Dswap p := by
      rw [← hmp_swap.integral_comp' (fun p : ℝ × ℝ ↦ p.1 ^ 2 * Dswap p)]
      refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
      change p.2 ^ 2 * D p = p.swap.1 ^ 2 * Dswap p.swap
      rw [hDswap]; rfl
    rw [hsw, integralI1_symm_add hΛ₂ hΛ₁, ← (integrable_and_integral_symm_sum_prod hΛ₂ hΛ₁).2]
    refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
    dsimp [Dswap]; simp only [div_eq_mul_inv]; ring
  rw [hodd_zero, hx_eq, hy_eq]; ring

/-- Exact trace formula `potentialIntegralVec K L = π Tr(Wᵀ W Λ⁻¹) / (Tr(Λ) |det K|)` for
`W = S - L K⁻¹ S` and `Λ = diag(Λ₁, Λ₂)`. -/
theorem potentialIntegralVec_eq_trace (K L S : Matrix (Fin 2) (Fin 2) ℝ) (Λ₁ Λ₂ : ℝ)
    (hK : K.det ≠ 0) (hS : S ∈ Matrix.orthogonalGroup (Fin 2) ℝ) (hΛ₁ : 0 < Λ₁) (hΛ₂ : 0 < Λ₂)
    (hdiag : Sᵀ * (K⁻¹)ᵀ * Lᵀ * L * K⁻¹ * S =
      (diagonal ![Λ₁, Λ₂])ᵀ * diagonal ![Λ₁, Λ₂]) :
    potentialIntegralVec K L =
      Real.pi * ((S - L * K⁻¹ * S)ᵀ * (S - L * K⁻¹ * S) * (diagonal ![Λ₁, Λ₂])⁻¹).trace /
        ((diagonal ![Λ₁, Λ₂]).trace * |K.det|) := by
  let W := S - L * K⁻¹ * S
  let Λ := diagonal ![Λ₁, Λ₂]
  rw [potentialIntegralVec_eq_integralI1_sum K L S Λ₁ Λ₂ hK hS hΛ₁ hΛ₂ hdiag,
    integralI1_symm_add hΛ₁ hΛ₂, integralI1_symm_add hΛ₂ hΛ₁]
  have htr_Λ : Λ.trace = Λ₁ + Λ₂ := by simp [Λ]
  have hΛ_inv : Λ⁻¹ = diagonal ![Λ₁⁻¹, Λ₂⁻¹] := by
    refine inv_eq_right_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Λ, Matrix.mul_apply, Fin.sum_univ_two, hΛ₁.ne', hΛ₂.ne']
  have htr_W : (Wᵀ * W * Λ⁻¹).trace =
      (W 0 0 ^ 2 + W 1 0 ^ 2) / Λ₁ + (W 1 1 ^ 2 + W 0 1 ^ 2) / Λ₂ := by
    rw [hΛ_inv]
    simp only [trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, transpose_apply,
      diagonal_apply_eq, diagonal_apply_ne, ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  change |K.det|⁻¹ * ((W 0 0 ^ 2 + W 1 0 ^ 2) * (Real.pi / ((Λ₁ + Λ₂) * Λ₁)) +
    (W 1 1 ^ 2 + W 0 1 ^ 2) * (Real.pi / ((Λ₂ + Λ₁) * Λ₂))) =
    Real.pi * (Wᵀ * W * Λ⁻¹).trace / (Λ.trace * |K.det|)
  rw [htr_Λ, htr_W]
  have hsum : Λ₁ + Λ₂ ≠ 0 := by positivity
  have hsum' : Λ₂ + Λ₁ ≠ 0 := by positivity
  field_simp [hΛ₁.ne', hΛ₂.ne', hsum, hsum', abs_ne_zero.mpr hK]
  ring

/-- Trace formula for the complex `V₁` potential contribution:
`potentialV1Vec K L Φ κ = 2 π κ |Φ|² Tr(Wᵀ W Λ⁻¹) / (Tr(Λ) |det K|)`. -/
theorem potentialV1Vec_eq_trace (K L S : Matrix (Fin 2) (Fin 2) ℝ) (Λ₁ Λ₂ : ℝ) (Φ κ : ℂ)
    (hK : K.det ≠ 0) (hS : S ∈ Matrix.orthogonalGroup (Fin 2) ℝ) (hΛ₁ : 0 < Λ₁) (hΛ₂ : 0 < Λ₂)
    (hdiag : Sᵀ * (K⁻¹)ᵀ * Lᵀ * L * K⁻¹ * S =
      (diagonal ![Λ₁, Λ₂])ᵀ * diagonal ![Λ₁, Λ₂]) :
    potentialV1Vec K L Φ κ =
      2 * Real.pi * κ * (Complex.normSq Φ : ℂ) *
        ((((S - L * K⁻¹ * S)ᵀ * (S - L * K⁻¹ * S) * (diagonal ![Λ₁, Λ₂])⁻¹).trace /
          ((diagonal ![Λ₁, Λ₂]).trace * |K.det|) : ℝ) : ℂ) := by
  rw [potentialV1Vec_def, potentialIntegralVec_eq_trace K L S Λ₁ Λ₂ hK hS hΛ₁ hΛ₂ hdiag]
  push_cast; ring

/-- Positively oriented specialization (`0 < K.det`) of `potentialV1Vec_eq_trace` with `K.det` in
the denominator. -/
theorem potentialV1Vec_eq_trace_of_det_pos (K L S : Matrix (Fin 2) (Fin 2) ℝ) (Λ₁ Λ₂ : ℝ)
    (Φ κ : ℂ) (hK : 0 < K.det) (hS : S ∈ Matrix.orthogonalGroup (Fin 2) ℝ)
    (hΛ₁ : 0 < Λ₁) (hΛ₂ : 0 < Λ₂)
    (hdiag : Sᵀ * (K⁻¹)ᵀ * Lᵀ * L * K⁻¹ * S =
      (diagonal ![Λ₁, Λ₂])ᵀ * diagonal ![Λ₁, Λ₂]) :
    potentialV1Vec K L Φ κ =
      2 * Real.pi * κ * (Complex.normSq Φ : ℂ) *
        ((((S - L * K⁻¹ * S)ᵀ * (S - L * K⁻¹ * S) * (diagonal ![Λ₁, Λ₂])⁻¹).trace /
          ((diagonal ![Λ₁, Λ₂]).trace * K.det) : ℝ) : ℂ) := by
  rw [potentialV1Vec_eq_trace K L S Λ₁ Λ₂ Φ κ hK.ne' hS hΛ₁ hΛ₂ hdiag, abs_of_pos hK]

/-- Orthogonal reflection `S = diag(1, -1) ∈ O(2)` with `K = 1` demonstrating that
`(K⁻¹ * S).det = -1 ≠ 1 = K.det⁻¹`, so the Jacobian in `ξ = (K⁻¹ * S) *ᵥ η` requires absolute
determinants rather than signed `det(K⁻¹ * S)`. -/
theorem exists_orthogonal_det_inv_mul_ne_inv_det :
    ∃ (K S : Matrix (Fin 2) (Fin 2) ℝ),
      K.det ≠ 0 ∧ S ∈ Matrix.orthogonalGroup (Fin 2) ℝ ∧ (K⁻¹ * S).det ≠ K.det⁻¹ := by
  refine ⟨1, Matrix.of ![![(1 : ℝ), 0], ![0, -1]], by simp, ?_, ?_⟩
  · rw [Matrix.mem_orthogonalGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · simp [det_fin_two]; norm_num

end Papers.arxiv_2304_14758
