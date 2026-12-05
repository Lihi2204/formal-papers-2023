module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey G. Bobkov, Bruno Volzone, "On Gilles
   Pisier’s approach to Gaussian concentration, isoperimetry, and Poincaré-type inequalities",
   arXiv:2311.03506, https://arxiv.org/abs/2311.03506, DOI: https://doi.org/10.1214/24-ejp1104.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Probability.Kernel.CondDistrib
public import Papers.arxiv_2311_03506.SphericalCup
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Probability.Distributions.Uniform.Sphere.Moments

/-!
# Isotropic Measures and Spherically Invariant Distributions

This module formalizes Sections 4 and 5 (Theorem 5.1) of Bobkov and Volzone (`arXiv:2311.03506`):

* `IsIsotropicMeasure`, `IsIsotropicMeasure.isotropicConst_eq`, and
  `isIsotropicMeasure_uniformSphereMeasure`: isotropic finite Borel measures on `ℝⁿ`
  (Eq. `\eqref{isotropconst}`) and isotropy of uniform spherical measures on `r S^{n-1}`;
* `IsIsotropicAlongFirstCoord`: conditional isotropy along the first coordinate on `ℝⁿ × ℝⁿ`
  via Mathlib's disintegration kernel `ProbabilityTheory.condDistrib` (Definition 4.1,
  Eq. `\eqref{isotropconstfirstcoord}`);
* `poincare_isotropic_firstCoord_sq` and `poincare_isotropic_firstCoord_abs`: Corollary 4.2,
  weighted quadratic and `L¹` Poincaré inequalities;
* `IsRotationallyInvariant`, `IsRotationallyInvariant.sphericalCup_eq_self`,
  `pisier_rotationallyInvariant_ineq`, and `pisier_rotationallyInvariant_sq_ineq`: Theorem 5.1
  (`\label{poincrotatinv}`, Eq. `\eqref{rotatinvariant}`).

## Main declarations

* `Papers.arxiv_2311_03506.IsIsotropicMeasure`
* `Papers.arxiv_2311_03506.IsIsotropicAlongFirstCoord`
* `Papers.arxiv_2311_03506.poincare_isotropic_firstCoord_sq`
* `Papers.arxiv_2311_03506.poincare_isotropic_firstCoord_abs`
* `Papers.arxiv_2311_03506.IsRotationallyInvariant`
* `Papers.arxiv_2311_03506.pisier_rotationallyInvariant_ineq`
* `Papers.arxiv_2311_03506.pisier_rotationallyInvariant_sq_ineq`

## Source correspondence

* `main.tex` (`arXiv:2311.03506`, Sections 4–5):
  - Eq. `\eqref{isotropconst}` (`IsIsotropicMeasure`, `IsIsotropicMeasure.isotropicConst_eq`)
  - Definition `\ref{isotropicalongfirstcoor}`, Eq. `\eqref{isotropconstfirstcoord}`
    (`IsIsotropicAlongFirstCoord`)
  - Corollary `\ref{poincpartialisotrmeas}` (`poincare_isotropic_firstCoord_sq`,
    `poincare_isotropic_firstCoord_abs`)
  - Theorem `\ref{poincrotatinv}`, Eq. `\eqref{rotatinvariant}`
    (`pisier_rotationallyInvariant_ineq`, `pisier_rotationallyInvariant_sq_ineq`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2311_03506

/-! ### Isotropic measures and conditional isotropy (Section 4) -/

/-- A finite Borel measure `λ` on `ℝⁿ` is isotropic with isotropic constant `σ² ≥ 0` if
`∫ ⟪θ, v⟫² dλ(v) = σ² ‖θ‖²` for every `θ ∈ ℝⁿ` (Section 4). -/
@[expose] def IsIsotropicMeasure {n : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin n))) (σSq : ℝ) : Prop :=
  IsFiniteMeasure μ ∧ 0 ≤ σSq ∧
    ∀ θ : EuclideanSpace ℝ (Fin n), ∫ v, inner ℝ θ v ^ 2 ∂μ = σSq * ‖θ‖ ^ 2

/-- **Eq. `\eqref{isotropconst}`**: For `n ≥ 1`, the isotropic constant of an isotropic measure
`λ` satisfies `σ² = (1 / n) ∫ ‖v‖² dλ(v)`. -/
theorem IsIsotropicMeasure.isotropicConst_eq {n : ℕ} (hn : 0 < n)
    {μ : Measure (EuclideanSpace ℝ (Fin n))} {σSq : ℝ}
    (hiso : IsIsotropicMeasure μ σSq)
    (hint : Integrable (fun v ↦ ‖v‖ ^ 2) μ) :
    σSq = (1 / (n : ℝ)) * ∫ v, ‖v‖ ^ 2 ∂μ := by
  have hsum_coord : ∀ v : EuclideanSpace ℝ (Fin n),
      ‖v‖ ^ 2 = ∑ i : Fin n, inner ℝ (EuclideanSpace.single i (1 : ℝ)) v ^ 2 := by
    intro v
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [EuclideanSpace.inner_single_left, Real.norm_eq_abs, sq_abs]
  have hint_coord : ∀ i : Fin n,
      Integrable (fun v : EuclideanSpace ℝ (Fin n) ↦
        inner ℝ (EuclideanSpace.single i (1 : ℝ)) v ^ 2) μ := by
    intro i
    refine hint.mono'
      (((continuous_const.inner continuous_id).pow 2).aestronglyMeasurable)
      (Eventually.of_forall fun v ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), hsum_coord v]
    exact Finset.single_le_sum
      (fun j _ ↦ sq_nonneg (inner ℝ (EuclideanSpace.single j (1 : ℝ)) v)) (Finset.mem_univ i)
  have hsum_int : ∫ v, ‖v‖ ^ 2 ∂μ = (n : ℝ) * σSq := by
    simp_rw [hsum_coord]
    have hint_finset : ∀ s : Finset (Fin n),
        Integrable (fun v ↦ ∑ i ∈ s, inner ℝ (EuclideanSpace.single i (1 : ℝ)) v ^ 2) μ ∧
          ∫ v, ∑ i ∈ s, inner ℝ (EuclideanSpace.single i (1 : ℝ)) v ^ 2 ∂μ =
            ∑ i ∈ s, ∫ v, inner ℝ (EuclideanSpace.single i (1 : ℝ)) v ^ 2 ∂μ := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        refine ⟨?_, ?_⟩
        · convert (hint_coord a).add ih.1 using 1
          ext v
          simp [Finset.sum_insert ha]
        · simp_rw [Finset.sum_insert ha]
          rw [integral_add (hint_coord a) ih.1, ih.2]
    rw [(hint_finset Finset.univ).2]
    simp_rw [hiso.2.2]
    simp [mul_comm]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [hsum_int]
  field_simp [hn_ne]

/-- The uniform probability measure on the sphere `r S^{n-1} ⊂ ℝⁿ` (`n ≥ 1`, `r : ℝ`) is
isotropic with isotropic constant `σ² = r² / n` (Section 4). -/
theorem isIsotropicMeasure_uniformSphereMeasure {n : ℕ} (hn : 0 < n) (r : ℝ) :
    IsIsotropicMeasure
      ((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).map
        (fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
          r • (θ : EuclideanSpace ℝ (Fin n))))
      (r ^ 2 / (n : ℝ)) := by
  have : NeZero n := ⟨hn.ne'⟩
  have hcont_emb : Continuous (fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      r • (θ : EuclideanSpace ℝ (Fin n))) :=
    Continuous.smul (f := fun _ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ r)
      (g := fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        (θ : EuclideanSpace ℝ (Fin n)))
      continuous_const continuous_subtype_val
  have hmeas_emb : Measurable (fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      r • (θ : EuclideanSpace ℝ (Fin n))) :=
    hcont_emb.measurable
  have : IsProbabilityMeasure
      ((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).map
        (fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
          r • (θ : EuclideanSpace ℝ (Fin n)))) :=
    ⟨by
      rw [Measure.map_apply_of_aemeasurable hmeas_emb.aemeasurable MeasurableSet.univ]
      exact measure_univ⟩
  refine ⟨inferInstance, by positivity, fun θ ↦ ?_⟩
  rw [integral_map hmeas_emb.aemeasurable
    ((continuous_const.inner continuous_id).pow 2).aestronglyMeasurable]
  have hcomp : (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      inner ℝ θ (r • (x : EuclideanSpace ℝ (Fin n))) ^ 2) =
      fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        r ^ 2 * (inner ℝ θ (x : EuclideanSpace ℝ (Fin n)) *
          inner ℝ θ (x : EuclideanSpace ℝ (Fin n))) := by
    ext x
    rw [inner_smul_right]
    ring
  simp_rw [hcomp]
  rw [integral_const_mul, TauCeti.Probability.integral_inner_mul_inner_uniformSphereMeasure]
  simp only [finrank_euclideanSpace, Fintype.card_fin, real_inner_self_eq_norm_sq]
  ring

/-- **Definition 4.1**: A finite Borel measure `ν` on
`ℝⁿ × ℝⁿ` is isotropic along the first coordinate with isotropic function `σ² : ℝⁿ → ℝ` if
for `π`-almost every `u` (where `π = ν.map Prod.fst`), the conditional measure
`condDistrib Prod.snd Prod.fst ν u` is isotropic on `ℝⁿ` with constant `σ²(u)`. -/
@[expose] def IsIsotropicAlongFirstCoord {n : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))
    (σSq : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∃ (_ : IsFiniteMeasure ν),
    ∀ᵐ u ∂(ν.map Prod.fst), IsIsotropicMeasure (condDistrib Prod.snd Prod.fst ν u) (σSq u)

/-- **Corollary 4.2 (`\label{poincpartialisotrmeas}`, quadratic bound)**: If `μ` is a finite
measure on `ℝⁿ × ℝⁿ` whose spherical cup `μ̂` is isotropic along the first coordinate with
isotropic function `σ̂²`, then
`∬ |f(y) - f(x)|² dμ(x, y) ≤ (π² / 4) ∫ σ̂²(u) ‖∇f(u)‖² dπ(u)`. -/
theorem poincare_isotropic_firstCoord_sq {n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))}
    [IsFiniteMeasure μ] {σSq : EuclideanSpace ℝ (Fin n) → ℝ}
    (hiso : IsIsotropicAlongFirstCoord (sphericalCup μ) σSq)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 1 f)
    (hint_rhs : Integrable (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      inner ℝ (gradient f q.1) q.2 ^ 2) (sphericalCup μ)) :
    Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        |f p.2 - f p.1| ^ 2) μ ∧
      ∫ p, |f p.2 - f p.1| ^ 2 ∂μ ≤
        (Real.pi ^ 2 / 4) *
          ∫ u, σSq u * ‖gradient f u‖ ^ 2 ∂((sphericalCup μ).map Prod.fst) := by
  obtain ⟨hfin_cup, hiso_ae⟩ := hiso
  have hconv : ConvexOn ℝ univ (fun r : ℝ ↦ r ^ 2) :=
    Even.convexOn_pow (by decide : Even 2)
  have hcup := pisier_sphericalCup_integral_ineq μ hconv (fun r ↦ sq_nonneg r) hf
    (by
      have hscale : (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          ((Real.pi / 2) * inner ℝ (gradient f q.1) q.2) ^ 2) =
          fun q ↦ (Real.pi ^ 2 / 4) * inner ℝ (gradient f q.1) q.2 ^ 2 := by
        ext q; ring
      rw [hscale]
      exact hint_rhs.const_mul _)
  have hscale_lhs : (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      |f p.2 - f p.1| ^ 2) = fun p ↦ (f p.2 - f p.1) ^ 2 := by
    ext p; exact sq_abs _
  refine ⟨hscale_lhs ▸ hcup.1, ?_⟩
  rw [hscale_lhs]
  refine hcup.2.trans (le_of_eq ?_)
  have hscale_rhs : (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      ((Real.pi / 2) * inner ℝ (gradient f q.1) q.2) ^ 2) =
      fun q ↦ (Real.pi ^ 2 / 4) * inner ℝ (gradient f q.1) q.2 ^ 2 := by
    ext q; ring
  simp_rw [hscale_rhs, integral_const_mul]
  congr 1
  have hdisint : (sphericalCup μ) =
      ((sphericalCup μ).map Prod.fst) ⊗ₘ condDistrib Prod.snd Prod.fst (sphericalCup μ) := by
    have hcomp := compProd_map_condDistrib (μ := sphericalCup μ)
      measurable_fst.aemeasurable measurable_snd.aemeasurable
    simpa using hcomp.symm
  have hint_comp : Integrable (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      inner ℝ (gradient f q.1) q.2 ^ 2)
      (((sphericalCup μ).map Prod.fst) ⊗ₘ condDistrib Prod.snd Prod.fst (sphericalCup μ)) := by
    rwa [← hdisint]
  conv_lhs => rw [hdisint, Measure.integral_compProd hint_comp]
  refine integral_congr_ae ?_
  filter_upwards [hiso_ae] with u hu
  exact hu.2.2 (gradient f u)

/-- **Corollary 4.2 (`\label{poincpartialisotrmeas}`, `L¹` bound)**: If `μ` is a probability
measure on `ℝⁿ × ℝⁿ` whose spherical cup `μ̂` is isotropic along the first coordinate with
isotropic function `σ̂²`, then
`∬ |f(y) - f(x)| dμ(x, y) ≤ (π / 2) ∫ √(σ̂²(u)) ‖∇f(u)‖ dπ(u)`. -/
theorem poincare_isotropic_firstCoord_abs {n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure μ] {σSq : EuclideanSpace ℝ (Fin n) → ℝ}
    (hiso : IsIsotropicAlongFirstCoord (sphericalCup μ) σSq)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 1 f)
    (hint_rhs_sq : Integrable (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      inner ℝ (gradient f q.1) q.2 ^ 2) (sphericalCup μ))
    (hint_marg : Integrable (fun u : EuclideanSpace ℝ (Fin n) ↦
      Real.sqrt (σSq u) * ‖gradient f u‖) ((sphericalCup μ).map Prod.fst)) :
    Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        |f p.2 - f p.1|) μ ∧
      ∫ p, |f p.2 - f p.1| ∂μ ≤
        (Real.pi / 2) *
          ∫ u, Real.sqrt (σSq u) * ‖gradient f u‖ ∂((sphericalCup μ).map Prod.fst) := by
  obtain ⟨hfin_cup, hiso_ae⟩ := hiso
  have hconv_abs : ConvexOn ℝ univ (fun r : ℝ ↦ |r|) := by
    convert (convexOn_univ_norm : ConvexOn ℝ univ (fun r : ℝ ↦ ‖r‖))
  have hdisint : (sphericalCup μ) =
      ((sphericalCup μ).map Prod.fst) ⊗ₘ condDistrib Prod.snd Prod.fst (sphericalCup μ) := by
    have hcomp := compProd_map_condDistrib (μ := sphericalCup μ)
      measurable_fst.aemeasurable measurable_snd.aemeasurable
    simpa using hcomp.symm
  have hint_sq_comp : Integrable (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      inner ℝ (gradient f q.1) q.2 ^ 2)
      (((sphericalCup μ).map Prod.fst) ⊗ₘ condDistrib Prod.snd Prod.fst (sphericalCup μ)) := by
    rwa [← hdisint]
  have hgrad_cont : Continuous (gradient f) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp
      (hf.continuous_fderiv one_ne_zero)
  have hint_abs_inner : Integrable (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      |inner ℝ (gradient f q.1) q.2|) (sphericalCup μ) := by
    refine ((integrable_const (1 : ℝ)).add hint_rhs_sq).mono'
      (((hgrad_cont.comp continuous_fst).inner continuous_snd).abs.aestronglyMeasurable)
      ?_
    filter_upwards with q
    simp only [Pi.add_apply]
    rw [Real.norm_of_nonneg (abs_nonneg _)]
    nlinarith [sq_abs (inner ℝ (gradient f q.1) q.2),
      sq_nonneg (|inner ℝ (gradient f q.1) q.2| - 1)]
  have hcup := pisier_sphericalCup_integral_ineq μ hconv_abs (fun r ↦ abs_nonneg r) hf
    (by
      have hscale : (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          |(Real.pi / 2) * inner ℝ (gradient f q.1) q.2|) =
          fun q ↦ (Real.pi / 2) * |inner ℝ (gradient f q.1) q.2| := by
        ext q
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < Real.pi / 2)]
      rw [hscale]
      exact hint_abs_inner.const_mul _)
  refine ⟨hcup.1, hcup.2.trans ?_⟩
  have hscale : (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      |(Real.pi / 2) * inner ℝ (gradient f q.1) q.2|) =
      fun q ↦ (Real.pi / 2) * |inner ℝ (gradient f q.1) q.2| := by
    ext q
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < Real.pi / 2)]
  simp_rw [hscale, integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hint_abs_comp : Integrable (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      |inner ℝ (gradient f q.1) q.2|)
      (((sphericalCup μ).map Prod.fst) ⊗ₘ condDistrib Prod.snd Prod.fst (sphericalCup μ)) := by
    rwa [← hdisint]
  conv_lhs => rw [hdisint, Measure.integral_compProd hint_abs_comp]
  have hint_slice_int : Integrable (fun u : EuclideanSpace ℝ (Fin n) ↦
      ∫ v : EuclideanSpace ℝ (Fin n), |inner ℝ (gradient f u) v|
        ∂condDistrib Prod.snd Prod.fst (sphericalCup μ) u)
      ((sphericalCup μ).map Prod.fst) := by
    have hnorm_slice :=
      ((Measure.integrable_compProd_iff hint_abs_comp.aestronglyMeasurable).mp hint_abs_comp).2
    refine hnorm_slice.congr (Eventually.of_forall fun u ↦ ?_)
    refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
    exact Real.norm_of_nonneg (abs_nonneg _)
  refine integral_mono_ae hint_slice_int hint_marg ?_
  have hae_sq_slice : ∀ᵐ u ∂((sphericalCup μ).map Prod.fst),
      Integrable (fun v ↦ inner ℝ (gradient f u) v ^ 2)
        (condDistrib Prod.snd Prod.fst (sphericalCup μ) u) :=
    ((Measure.integrable_compProd_iff hint_sq_comp.aestronglyMeasurable).mp hint_sq_comp).1
  have hae_abs_slice : ∀ᵐ u ∂((sphericalCup μ).map Prod.fst),
      Integrable (fun v ↦ |inner ℝ (gradient f u) v|)
        (condDistrib Prod.snd Prod.fst (sphericalCup μ) u) :=
    ((Measure.integrable_compProd_iff hint_abs_comp.aestronglyMeasurable).mp hint_abs_comp).1
  filter_upwards [hiso_ae, hae_sq_slice, hae_abs_slice] with u hu hsq_u habs_u
  have hprob_u : IsProbabilityMeasure (condDistrib Prod.snd Prod.fst (sphericalCup μ) u) :=
    inferInstance
  have hconv_sq : ConvexOn ℝ univ (fun r : ℝ ↦ r ^ 2) :=
    Even.convexOn_pow (by decide : Even 2)
  have hjensen := hconv_sq.map_integral_le (continuous_pow 2).continuousOn isClosed_univ
    (Eventually.of_forall fun _ ↦ mem_univ _) habs_u
    (by simpa [sq_abs, Function.comp_def] using hsq_u)
  simp only [sq_abs] at hjensen
  rw [hu.2.2 (gradient f u)] at hjensen
  have hsqrt : Real.sqrt ((∫ v, |inner ℝ (gradient f u) v|
      ∂condDistrib Prod.snd Prod.fst (sphericalCup μ) u) ^ 2) ≤
      Real.sqrt (σSq u * ‖gradient f u‖ ^ 2) :=
    Real.sqrt_le_sqrt hjensen
  rw [Real.sqrt_sq (integral_nonneg fun _ ↦ abs_nonneg _),
    Real.sqrt_mul hu.2.1, Real.sqrt_sq (norm_nonneg _)] at hsqrt
  exact hsqrt

/-! ### Spherically invariant measures (Section 5) -/

/-- A Borel measure `μ` on `ℝⁿ × ℝⁿ` is rotationally invariant if it is preserved by every
orthogonal rotation `U_t` (`t ∈ ℝ`) on `ℝⁿ × ℝⁿ` (Section 5). -/
@[expose] def IsRotationallyInvariant {n : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ t : ℝ, μ.map (sphericalRotation n t) = μ

theorem isRotationallyInvariant_iff {n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))} :
    IsRotationallyInvariant μ ↔ ∀ t : ℝ, μ.map (sphericalRotation n t) = μ := Iff.rfl

/-- Any rotationally invariant measure `μ` on `ℝⁿ × ℝⁿ` coincides with its spherical cup
(`μ̂ = μ`). -/
theorem IsRotationallyInvariant.sphericalCup_eq_self {n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))} [SFinite μ]
    (hrot : IsRotationallyInvariant μ) :
    sphericalCup μ = μ := by
  ext s hs
  have h := lintegral_sphericalCup μ (measurable_const.indicator hs)
    (g := s.indicator (fun _ ↦ (1 : ℝ≥0∞)))
  rw [lintegral_indicator hs] at h
  simp only [setLIntegral_const, one_mul] at h
  rw [h]
  have hslice : ∀ t : ℝ,
      ∫⁻ p, s.indicator (fun _ ↦ (1 : ℝ≥0∞))
        (sphericalRotation n t p) ∂μ = μ s := by
    intro t
    have hmap : ∫⁻ p, s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (sphericalRotation n t p) ∂μ =
        ∫⁻ q, s.indicator (fun _ ↦ (1 : ℝ≥0∞)) q ∂(μ.map (sphericalRotation n t)) := by
      symm
      exact lintegral_map (measurable_const.indicator hs)
        (linearEquivHomeomorph (sphericalRotation n t)).measurable
    rw [hmap, hrot t, lintegral_indicator hs]
    simp
  simp_rw [hslice]
  rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero,
    mul_left_comm, ← ENNReal.ofReal_mul (by positivity)]
  have hpi : (2 / Real.pi) * (Real.pi / 2) = 1 := by field_simp [Real.pi_ne_zero]
  simp [hpi]

/-- **Theorem 5.1**: For any rotationally invariant Borel measure `μ`
on `ℝⁿ × ℝⁿ`, any non-negative convex function `Ψ : ℝ → ℝ`, and any `C¹` function `f : ℝⁿ → ℝ`,
`∬ Ψ(f(y) - f(x)) dμ(x, y) ≤ ∬ Ψ((π / 2) ⟪∇f(u), v⟫) dμ(u, v)`. -/
theorem pisier_rotationallyInvariant_ineq {n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))} [SFinite μ]
    (hrot : IsRotationallyInvariant μ)
    {Ψ : ℝ → ℝ} (hΨ_conv : ConvexOn ℝ univ Ψ) (hΨ_nonneg : ∀ r : ℝ, 0 ≤ Ψ r)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 1 f) :
    ∫⁻ p, ENNReal.ofReal (Ψ (f p.2 - f p.1)) ∂μ ≤
      ∫⁻ q, ENNReal.ofReal (Ψ ((Real.pi / 2) * inner ℝ (gradient f q.1) q.2)) ∂μ := by
  have h := pisier_sphericalCup_ineq μ hΨ_conv hΨ_nonneg hf
  rwa [hrot.sphericalCup_eq_self] at h

/-- **Theorem 5.1 (`\label{poincrotatinv}`, Eq. `\eqref{rotatinvariant}`)**: Quadratic special
case `Ψ(r) = r²` for a rotationally invariant measure `μ` on `ℝⁿ × ℝⁿ`. -/
theorem pisier_rotationallyInvariant_sq_ineq {n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))} [SFinite μ]
    (hrot : IsRotationallyInvariant μ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 1 f)
    (hint_rhs : Integrable (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      inner ℝ (gradient f q.1) q.2 ^ 2) μ) :
    Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        |f p.2 - f p.1| ^ 2) μ ∧
      ∫ p, |f p.2 - f p.1| ^ 2 ∂μ ≤
        (Real.pi ^ 2 / 4) * ∫ q, inner ℝ (gradient f q.1) q.2 ^ 2 ∂μ := by
  have hconv : ConvexOn ℝ univ (fun r : ℝ ↦ r ^ 2) :=
    Even.convexOn_pow (by decide : Even 2)
  have h := pisier_sphericalCup_integral_ineq μ hconv (fun r ↦ sq_nonneg r) hf
    (by
      rw [hrot.sphericalCup_eq_self]
      have hscale : (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          ((Real.pi / 2) * inner ℝ (gradient f q.1) q.2) ^ 2) =
          fun q ↦ (Real.pi ^ 2 / 4) * inner ℝ (gradient f q.1) q.2 ^ 2 := by
        ext q; ring
      rw [hscale]
      exact hint_rhs.const_mul (Real.pi ^ 2 / 4))
  have h2 := h.2
  rw [hrot.sphericalCup_eq_self] at h2
  have hscale_lhs : (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      |f p.2 - f p.1| ^ 2) = fun p ↦ (f p.2 - f p.1) ^ 2 := by
    ext p; exact sq_abs _
  have hscale_rhs : (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      ((Real.pi / 2) * inner ℝ (gradient f q.1) q.2) ^ 2) =
      fun q ↦ (Real.pi ^ 2 / 4) * inner ℝ (gradient f q.1) q.2 ^ 2 := by
    ext q; ring
  refine ⟨hscale_lhs ▸ h.1, ?_⟩
  rw [hscale_lhs]
  refine h2.trans (le_of_eq ?_)
  simp_rw [hscale_rhs, integral_const_mul]

end Papers.arxiv_2311_03506
