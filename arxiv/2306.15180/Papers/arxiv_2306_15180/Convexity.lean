module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Yalçın Kaya, J. Lyle Noakes, Erchuan
   Zhang, "Multi-objective variational curves", arXiv:2306.15180 (v1),
   https://arxiv.org/abs/2306.15180. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_15180.VariationalSetup
public import Mathlib.Analysis.Convex.Deriv

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Convexity Conditions of Pareto Fronts for Multi-Objective Variational Curves

Formalizes Section 3 (`\label{sec:convex}`, lines 298--350) of *Multi-objective Variational
Curves* (`arXiv:2306.15180v1`):
- **Theorem 2 (`\eqref{convex_gen}`)**: `paretoFront_firstDeriv_eq`, `paretoFront_secondDeriv_eq`,
  `paretoFront_secondDeriv_PF_eq`, `paretoFront_secondDeriv_nonneg_iff`,
  `paretoFront_secondDeriv_pos_iff`, `paretoFront_convexOn_of_condition`,
  `paretoFront_convexOn_iff`.
- **Theorem 3 (`\label{convex_ws_thm}`, `\eqref{convex_ws}`)**: `weightedSum_firstDeriv_F1`,
  `weightedSum_firstDeriv_F2`, `weightedSum_deriv_relation`, `weightedSum_convexity_algebraic_id`,
  `weightedSum_convexity_criterion`, `weightedSum_paretoFront_convexOn_iff`,
  `exists_convexOn_paretoFront_of_weightedSum_integral_pos`.

Closed-form Euclidean cubics in tension (`\label{cor_convex_pf}`, `\label{cor_convex_eculidean}`)
are formalized in `Papers.arxiv_2306_15180.EuclideanConvexity`.

## Source correspondence
`main.tex`, Section 3 (lines 298--350).

## Formalization notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2306_15180

open Bundle CovariantDerivative Filter Manifold MeasureTheory Set
open TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

/-! ### Section 3, Theorem 2: General Pareto front convexity condition (`\eqref{convex_gen}`) -/

section ParetoFrontConvexity

/-- Chain rule for the first derivative along `F₂(w) = PF(F₁(w))` on `(a, b)`. -/
theorem paretoFront_firstDeriv_eq {a b w : ℝ} {F₁ F₂ PF : ℝ → ℝ} (hw : w ∈ Ioo a b)
    (hEq : ∀ u ∈ Ioo a b, F₂ u = PF (F₁ u))
    (hF₁ : DifferentiableAt ℝ F₁ w) (hPF : DifferentiableAt ℝ PF (F₁ w)) :
    deriv F₂ w = deriv PF (F₁ w) * deriv F₁ w := by
  rw [(eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hw) hEq).deriv_eq]; exact deriv_comp w hPF hF₁

/-- Chain rule for the second derivative along `F₂(w) = PF(F₁(w))` on `(a, b)`:
`F₂''(w) = PF''(F₁(w)) (F₁'(w))² + PF'(F₁(w)) F₁''(w)`. -/
theorem paretoFront_secondDeriv_eq {a b w : ℝ} {F₁ F₂ PF : ℝ → ℝ} (hw : w ∈ Ioo a b)
    (hEq : ∀ u ∈ Ioo a b, F₂ u = PF (F₁ u))
    (hF₁_on : DifferentiableOn ℝ F₁ (Ioo a b)) (hF₁' : DifferentiableAt ℝ (deriv F₁) w)
    (hPF_on : ∀ u ∈ Ioo a b, DifferentiableAt ℝ PF (F₁ u))
    (hPF' : DifferentiableAt ℝ (deriv PF) (F₁ w)) :
    deriv (deriv F₂) w =
      deriv (deriv PF) (F₁ w) * (deriv F₁ w) ^ 2 + deriv PF (F₁ w) * deriv (deriv F₁) w := by
  have hev : deriv F₂ =ᶠ[𝓝 w] fun u ↦ deriv PF (F₁ u) * deriv F₁ u := by
    filter_upwards [isOpen_Ioo.mem_nhds hw] with u hu; exact paretoFront_firstDeriv_eq hu hEq
      (hF₁_on.differentiableAt (isOpen_Ioo.mem_nhds hu)) (hPF_on u hu)
  rw [hev.deriv_eq]
  exact ((hPF'.hasDerivAt.comp w (hF₁_on.differentiableAt (isOpen_Ioo.mem_nhds hw)).hasDerivAt).mul
    hF₁'.hasDerivAt).deriv.trans (by dsimp; ring)

/-- Explicit formula for `PF''(F₁(w))` when `F₁'(w) ≠ 0` (Section 3, line 323). -/
theorem paretoFront_secondDeriv_PF_eq {a b w : ℝ} {F₁ F₂ PF : ℝ → ℝ} (hw : w ∈ Ioo a b)
    (hEq : ∀ u ∈ Ioo a b, F₂ u = PF (F₁ u))
    (hF₁_on : DifferentiableOn ℝ F₁ (Ioo a b)) (hF₁' : DifferentiableAt ℝ (deriv F₁) w)
    (hPF_on : ∀ u ∈ Ioo a b, DifferentiableAt ℝ PF (F₁ u))
    (hPF' : DifferentiableAt ℝ (deriv PF) (F₁ w)) (hw1 : deriv F₁ w ≠ 0) :
    deriv (deriv PF) (F₁ w) =
      (deriv (deriv F₂) w - (deriv F₂ w / deriv F₁ w) * deriv (deriv F₁) w) /
        (deriv F₁ w) ^ 2 := by
  rw [paretoFront_firstDeriv_eq hw hEq (hF₁_on.differentiableAt (isOpen_Ioo.mem_nhds hw))
    (hPF_on w hw), paretoFront_secondDeriv_eq hw hEq hF₁_on hF₁' hPF_on hPF']; field_simp; ring

private theorem paretoFront_det_eq {a b w : ℝ} {F₁ F₂ PF : ℝ → ℝ} (hw : w ∈ Ioo a b)
    (hEq : ∀ u ∈ Ioo a b, F₂ u = PF (F₁ u))
    (hF₁_on : DifferentiableOn ℝ F₁ (Ioo a b)) (hF₁' : DifferentiableAt ℝ (deriv F₁) w)
    (hPF_on : ∀ u ∈ Ioo a b, DifferentiableAt ℝ PF (F₁ u))
    (hPF' : DifferentiableAt ℝ (deriv PF) (F₁ w)) :
    deriv F₁ w * (deriv F₁ w * deriv (deriv F₂) w - deriv (deriv F₁) w * deriv F₂ w) =
      deriv (deriv PF) (F₁ w) * (deriv F₁ w) ^ 4 := by
  rw [paretoFront_firstDeriv_eq hw hEq (hF₁_on.differentiableAt (isOpen_Ioo.mem_nhds hw))
    (hPF_on w hw), paretoFront_secondDeriv_eq hw hEq hF₁_on hF₁' hPF_on hPF']; ring

private theorem pow_four_pos {r : ℝ} (hr : r ≠ 0) : 0 < r ^ 4 :=
  (sq_pos_of_pos (sq_pos_of_ne_zero hr)).trans_eq (by ring)

/-- **Theorem 2 (`\eqref{convex_gen}`)** pointwise equivalence: when `F₁'(w) ≠ 0`,
`PF''(F₁(w)) ≥ 0 ↔ F₁'(w) (F₁'(w) F₂''(w) - F₁''(w) F₂'(w)) ≥ 0`. -/
theorem paretoFront_secondDeriv_nonneg_iff {a b w : ℝ} {F₁ F₂ PF : ℝ → ℝ} (hw : w ∈ Ioo a b)
    (hEq : ∀ u ∈ Ioo a b, F₂ u = PF (F₁ u))
    (hF₁_on : DifferentiableOn ℝ F₁ (Ioo a b)) (hF₁' : DifferentiableAt ℝ (deriv F₁) w)
    (hPF_on : ∀ u ∈ Ioo a b, DifferentiableAt ℝ PF (F₁ u))
    (hPF' : DifferentiableAt ℝ (deriv PF) (F₁ w)) (hw1 : deriv F₁ w ≠ 0) :
    0 ≤ deriv (deriv PF) (F₁ w) ↔
      0 ≤ deriv F₁ w * (deriv F₁ w * deriv (deriv F₂) w - deriv (deriv F₁) w * deriv F₂ w) := by
  rw [paretoFront_det_eq hw hEq hF₁_on hF₁' hPF_on hPF',
    mul_nonneg_iff_of_pos_right (pow_four_pos hw1)]

/-- Strict pointwise counterpart of Theorem 2 (`\eqref{convex_gen}`). -/
theorem paretoFront_secondDeriv_pos_iff {a b w : ℝ} {F₁ F₂ PF : ℝ → ℝ} (hw : w ∈ Ioo a b)
    (hEq : ∀ u ∈ Ioo a b, F₂ u = PF (F₁ u))
    (hF₁_on : DifferentiableOn ℝ F₁ (Ioo a b)) (hF₁' : DifferentiableAt ℝ (deriv F₁) w)
    (hPF_on : ∀ u ∈ Ioo a b, DifferentiableAt ℝ PF (F₁ u))
    (hPF' : DifferentiableAt ℝ (deriv PF) (F₁ w)) (hw1 : deriv F₁ w ≠ 0) :
    0 < deriv (deriv PF) (F₁ w) ↔
      0 < deriv F₁ w * (deriv F₁ w * deriv (deriv F₂) w - deriv (deriv F₁) w * deriv F₂ w) := by
  rw [paretoFront_det_eq hw hEq hF₁_on hF₁' hPF_on hPF',
    mul_pos_iff_of_pos_right (pow_four_pos hw1)]

/-- **Theorem 2 (`\eqref{convex_gen}`)** global convexity on `s = F₁ '' Ioo a b`. -/
theorem paretoFront_convexOn_of_condition {a b : ℝ} {F₁ F₂ PF : ℝ → ℝ}
    (hconv : Convex ℝ (F₁ '' Ioo a b)) (hEq : ∀ u ∈ Ioo a b, F₂ u = PF (F₁ u))
    (hF₁_on : DifferentiableOn ℝ F₁ (Ioo a b)) (hF₁'_on : DifferentiableOn ℝ (deriv F₁) (Ioo a b))
    (hPF_diff : DifferentiableOn ℝ PF (F₁ '' Ioo a b))
    (hPF'_diff : DifferentiableOn ℝ (deriv PF) (F₁ '' Ioo a b))
    (hPF_at : ∀ u ∈ Ioo a b, DifferentiableAt ℝ PF (F₁ u))
    (hPF'_at : ∀ u ∈ Ioo a b, DifferentiableAt ℝ (deriv PF) (F₁ u))
    (hw1 : ∀ u ∈ Ioo a b, deriv F₁ u ≠ 0)
    (hcond : ∀ u ∈ Ioo a b,
      0 ≤ deriv F₁ u * (deriv F₁ u * deriv (deriv F₂) u - deriv (deriv F₁) u * deriv F₂ u)) :
    ConvexOn ℝ (F₁ '' Ioo a b) PF := by
  refine convexOn_of_deriv2_nonneg hconv hPF_diff.continuousOn
    (hPF_diff.mono interior_subset) (hPF'_diff.mono interior_subset) ?_
  rintro y hy; obtain ⟨u, hu, rfl⟩ := interior_subset hy
  rw [Function.iterate_succ_apply', Function.iterate_one]
  exact (paretoFront_secondDeriv_nonneg_iff hu hEq hF₁_on
    (hF₁'_on.differentiableAt (isOpen_Ioo.mem_nhds hu))
    hPF_at (hPF'_at u hu) (hw1 u hu)).mpr (hcond u hu)

private theorem strictMonoOrStrictAnti_of_deriv_ne_zero {a b : ℝ} {f : ℝ → ℝ}
    (hf : DifferentiableOn ℝ f (Ioo a b))
    (hf' : DifferentiableOn ℝ (deriv f) (Ioo a b))
    (hne : ∀ u ∈ Ioo a b, deriv f u ≠ 0) :
    StrictMonoOn f (Ioo a b) ∨ StrictAntiOn f (Ioo a b) := by
  by_cases hempty : (Ioo a b).Nonempty
  · obtain ⟨u₀, hu₀⟩ := hempty
    rcases lt_or_gt_of_ne (hne u₀ hu₀) with hneg | hpos
    · right
      refine strictAntiOn_of_deriv_neg (convex_Ioo a b) hf.continuousOn fun u hu ↦ ?_
      rw [interior_Ioo] at hu
      by_contra hge
      push Not at hge
      have hpos_u : 0 < deriv f u := lt_of_le_of_ne hge (hne u hu).symm
      have hivt : (0 : ℝ) ∈ deriv f '' Ioo a b :=
        isPreconnected_Ioo.intermediate_value hu₀ hu hf'.continuousOn ⟨hneg.le, hpos_u.le⟩
      obtain ⟨c, hc, hfc⟩ := hivt
      exact hne c hc hfc
    · left
      refine strictMonoOn_of_deriv_pos (convex_Ioo a b) hf.continuousOn fun u hu ↦ ?_
      rw [interior_Ioo] at hu
      by_contra hle
      push Not at hle
      have hneg_u : deriv f u < 0 := lt_of_le_of_ne hle (hne u hu)
      have hivt : (0 : ℝ) ∈ deriv f '' Ioo a b :=
        isPreconnected_Ioo.intermediate_value hu hu₀ hf'.continuousOn ⟨hneg_u.le, hpos.le⟩
      obtain ⟨c, hc, hfc⟩ := hivt
      exact hne c hc hfc
  · left
    intro x hx
    exact False.elim (hempty ⟨x, hx⟩)

private theorem exists_Ioo_nhds_image_Ioo {a b u δ : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Ioo a b))
    (hmono : StrictMonoOn f (Ioo a b) ∨ StrictAntiOn f (Ioo a b))
    (hδ : 0 < δ) (hδ_l : a < u - δ) (hδ_r : u + δ < b) :
    ∃ p q : ℝ, f u ∈ Ioo p q ∧ Ioo p q ⊆ f '' Ioo a b ∧
      ∀ z ∈ Ioo p q, Function.invFunOn f (Ioo a b) z ∈ Ioo (u - δ) (u + δ) := by
  have hsub_oo : Ioo (u - δ) (u + δ) ⊆ Ioo a b := fun t ht ↦
    ⟨lt_trans hδ_l ht.1, lt_trans ht.2 hδ_r⟩
  have hsub_cc : Icc (u - δ) (u + δ) ⊆ Ioo a b := fun t ht ↦
    ⟨lt_of_lt_of_le hδ_l ht.1, lt_of_le_of_lt ht.2 hδ_r⟩
  have hu_mem : u ∈ Ioo (u - δ) (u + δ) := ⟨by linarith, by linarith⟩
  have hinj : InjOn f (Ioo a b) := hmono.elim StrictMonoOn.injOn StrictAntiOn.injOn
  rcases hmono with hm | ha
  · have himg : f '' Ioo (u - δ) (u + δ) = Ioo (f (u - δ)) (f (u + δ)) :=
      (hf.mono hsub_cc).image_Ioo_of_strictMonoOn (by linarith) (hm.mono hsub_cc)
    refine ⟨f (u - δ), f (u + δ), himg ▸ mem_image_of_mem f hu_mem,
      himg ▸ image_mono hsub_oo, fun z hz ↦ ?_⟩
    rw [← himg] at hz
    obtain ⟨c, hc, rfl⟩ := hz
    have hc' := Function.invFunOn_mem (f := f) ⟨c, hsub_oo hc, rfl⟩
    have heq := Function.invFunOn_eq (f := f) ⟨c, hsub_oo hc, rfl⟩
    rwa [hinj hc' (hsub_oo hc) heq]
  · have himg : f '' Ioo (u - δ) (u + δ) = Ioo (f (u + δ)) (f (u - δ)) :=
      (hf.mono hsub_cc).image_Ioo_of_strictAntiOn (by linarith) (ha.mono hsub_cc)
    refine ⟨f (u + δ), f (u - δ), himg ▸ mem_image_of_mem f hu_mem,
      himg ▸ image_mono hsub_oo, fun z hz ↦ ?_⟩
    rw [← himg] at hz
    obtain ⟨c, hc, rfl⟩ := hz
    have hc' := Function.invFunOn_mem (f := f) ⟨c, hsub_oo hc, rfl⟩
    have heq := Function.invFunOn_eq (f := f) ⟨c, hsub_oo hc, rfl⟩
    rwa [hinj hc' (hsub_oo hc) heq]

private theorem isOpen_image_Ioo_of_strictMonoOrAnti {a b : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Ioo a b))
    (hmono : StrictMonoOn f (Ioo a b) ∨ StrictAntiOn f (Ioo a b)) :
    IsOpen (f '' Ioo a b) := by
  rw [isOpen_iff_mem_nhds]
  rintro y ⟨u, hu, rfl⟩
  let δ := min (u - a) (b - u) / 2
  have hδ : 0 < δ := half_pos (lt_min (sub_pos.mpr hu.1) (sub_pos.mpr hu.2))
  have hδ_l : a < u - δ := by
    have h1 : δ ≤ (u - a) / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
    linarith [hu.1]
  have hδ_r : u + δ < b := by
    have h2 : δ ≤ (b - u) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
    linarith [hu.2]
  obtain ⟨p, q, hpq_mem, hpq_sub, _⟩ := exists_Ioo_nhds_image_Ioo hf hmono hδ hδ_l hδ_r
  exact mem_nhds_iff.mpr ⟨Ioo p q, hpq_sub, isOpen_Ioo, hpq_mem⟩

private theorem continuousAt_invFunOn_image_Ioo {a b y : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Ioo a b))
    (hmono : StrictMonoOn f (Ioo a b) ∨ StrictAntiOn f (Ioo a b))
    (hy : y ∈ f '' Ioo a b) :
    ContinuousAt (Function.invFunOn f (Ioo a b)) y := by
  obtain ⟨u, hu, rfl⟩ := hy
  have hinj : InjOn f (Ioo a b) := hmono.elim StrictMonoOn.injOn StrictAntiOn.injOn
  have hgu : Function.invFunOn f (Ioo a b) (f u) = u :=
    hinj (Function.invFunOn_mem (f := f) ⟨u, hu, rfl⟩) hu
      (Function.invFunOn_eq (f := f) ⟨u, hu, rfl⟩)
  rw [Metric.continuousAt_iff]
  intro ε hε
  let δ := min ε (min (u - a) (b - u)) / 2
  have hδ : 0 < δ :=
    half_pos (lt_min hε (lt_min (sub_pos.mpr hu.1) (sub_pos.mpr hu.2)))
  have hδ_ε : δ ≤ ε / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have hδ_m : δ ≤ min (u - a) (b - u) / 2 :=
    div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  have hδ_l : a < u - δ := by
    have h1 : min (u - a) (b - u) / 2 ≤ (u - a) / 2 :=
      div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
    linarith [hu.1]
  have hδ_r : u + δ < b := by
    have h2 : min (u - a) (b - u) / 2 ≤ (b - u) / 2 :=
      div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
    linarith [hu.2]
  obtain ⟨p, q, hpq_mem, _, hpq_inv⟩ := exists_Ioo_nhds_image_Ioo hf hmono hδ hδ_l hδ_r
  obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.mp isOpen_Ioo (f u) hpq_mem
  refine ⟨η, hη, fun z hz ↦ ?_⟩
  have hgz := hpq_inv z (hball hz)
  rw [hgu, Real.dist_eq, abs_sub_lt_iff]
  constructor <;> linarith [hgz.1, hgz.2]

/-- **Theorem 2 (`\eqref{convex_gen}`)** full `↔` characterization of global Pareto front
convexity on `F₁ '' Ioo a b` when `F₁'` is nowhere zero on `(a, b)`. -/
theorem paretoFront_convexOn_iff {a b : ℝ} {F₁ F₂ PF : ℝ → ℝ}
    (hEq : ∀ u ∈ Ioo a b, F₂ u = PF (F₁ u))
    (hF₁_on : DifferentiableOn ℝ F₁ (Ioo a b))
    (hF₁'_on : DifferentiableOn ℝ (deriv F₁) (Ioo a b))
    (hPF_diff : DifferentiableOn ℝ PF (F₁ '' Ioo a b))
    (hPF'_diff : DifferentiableOn ℝ (deriv PF) (F₁ '' Ioo a b))
    (hw1 : ∀ u ∈ Ioo a b, deriv F₁ u ≠ 0) :
    ConvexOn ℝ (F₁ '' Ioo a b) PF ↔
      ∀ u ∈ Ioo a b,
        0 ≤ deriv F₁ u * (deriv F₁ u * deriv (deriv F₂) u - deriv (deriv F₁) u * deriv F₂ u) := by
  have hmono := strictMonoOrStrictAnti_of_deriv_ne_zero hF₁_on hF₁'_on hw1
  have hopen := isOpen_image_Ioo_of_strictMonoOrAnti hF₁_on.continuousOn hmono
  have hconv : Convex ℝ (F₁ '' Ioo a b) := convex_iff_ordConnected.mpr
    (isPreconnected_Ioo.image F₁ hF₁_on.continuousOn).ordConnected
  have hPF_at : ∀ u ∈ Ioo a b, DifferentiableAt ℝ PF (F₁ u) := fun u hu ↦
    hPF_diff.differentiableAt (hopen.mem_nhds (mem_image_of_mem F₁ hu))
  have hPF'_at : ∀ u ∈ Ioo a b, DifferentiableAt ℝ (deriv PF) (F₁ u) := fun u hu ↦
    hPF'_diff.differentiableAt (hopen.mem_nhds (mem_image_of_mem F₁ hu))
  refine ⟨fun hPF_conv u hu ↦ ?_, paretoFront_convexOn_of_condition hconv hEq hF₁_on
    hF₁'_on hPF_diff hPF'_diff hPF_at hPF'_at hw1⟩
  have hmono_deriv : MonotoneOn (deriv PF) (F₁ '' Ioo a b) :=
    hPF_conv.monotoneOn_deriv fun y hy ↦ hPF_diff.differentiableAt (hopen.mem_nhds hy)
  have hy : F₁ u ∈ F₁ '' Ioo a b := mem_image_of_mem F₁ hu
  have hdw : 0 ≤ derivWithin (deriv PF) (F₁ '' Ioo a b) (F₁ u) := hmono_deriv.derivWithin_nonneg
  have hd_eq : derivWithin (deriv PF) (F₁ '' Ioo a b) (F₁ u) = deriv (deriv PF) (F₁ u) :=
    (hPF'_at u hu).hasDerivAt.hasDerivWithinAt.derivWithin (hopen.uniqueDiffWithinAt hy)
  exact (paretoFront_secondDeriv_nonneg_iff hu hEq hF₁_on
    (hF₁'_on.differentiableAt (isOpen_Ioo.mem_nhds hu))
    hPF_at (hPF'_at u hu) (hw1 u hu)).mp (hd_eq ▸ hdw)

end ParetoFrontConvexity

/-! ### Section 3, Theorem 3: Weighted-sum Pareto front convexity (`\label{convex_ws_thm}`) -/

section WeightedSumConvexity

private theorem hasDerivAt_shift_left {g : ℝ → ℝ} {w₀ d : ℝ}
    (h : HasDerivAt (fun s ↦ g (w₀ + s)) d 0) : HasDerivAt g d w₀ := by
  have h1 : HasDerivAt (fun w ↦ w - w₀) 1 w₀ := (hasDerivAt_id' w₀).sub_const w₀
  have h0 : HasDerivAt (fun s ↦ g (w₀ + s)) d (w₀ - w₀) := by rwa [sub_self]
  exact ((HasDerivAt.comp (h := fun w ↦ w - w₀) (h₂ := fun s ↦ g (w₀ + s)) w₀ h0
    h1).congr_of_eventuallyEq
    (Eventually.of_forall fun w ↦ congrArg g (by ring : w = w₀ + (w - w₀)))).congr_deriv
    (mul_one d)

private theorem isClampedCurveVariation_shift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {x : ℝ → ℝ → M} {x₀ x₁ : M} {v₀ : TangentSpace I x₀} {v₁ : TangentSpace I x₁} {t₀ tf w₀ : ℝ}
    (hx_smooth : ∀ t ∈ uIcc t₀ tf, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ (fun z : ℝ × ℝ ↦ x z.1 z.2) (t, w₀))
    (hclamped : ∀ᶠ w in 𝓝 w₀, (fun t ↦ x t w) ∈ clampedCurveSet I x₀ x₁ v₀ v₁ t₀ tf) :
    IsClampedCurveVariation I 4 (fun s t ↦ x t (w₀ + s)) t₀ tf :=
  (@isClampedCurveVariation_of_eventually_mem_clampedCurveSet _ _ _ _ _ I M _ _
    x₀ x₁ v₀ v₁ t₀ tf (fun s t ↦ x t (w₀ + s))
    (fun t ht ↦ ((by simp : (t, w₀) = ((0, t).2, w₀ + (0, t).1)) ▸ hx_smooth t ht).comp (0, t)
      (contDiff_snd.prodMk ((contDiff_const (c := w₀)).add contDiff_fst)).contMDiff.contMDiffAt)
    ((continuous_const.add continuous_id).continuousAt.tendsto.eventually
      ((add_zero w₀).symm ▸ hclamped))).of_le (by norm_num)

section RiemannianFamily

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

omit [T2Space M] in
/-- First-variation formula for `w ↦ F₁(x(·, w))` along a clamped family `x(t, w)`
(Theorem 3, line 341). -/
theorem weightedSum_firstDeriv_F1 {x : ℝ → ℝ → M} {x₀ x₁ : M}
    {v₀ : TangentSpace I x₀} {v₁ : TangentSpace I x₁} {t₀ tf w₀ : ℝ}
    (hx_smooth : ∀ t ∈ uIcc t₀ tf, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ (fun z : ℝ × ℝ ↦ x z.1 z.2) (t, w₀))
    (hclamped : ∀ᶠ w in 𝓝 w₀, (fun t ↦ x t w) ∈ clampedCurveSet I x₀ x₁ v₀ v₁ t₀ tf) :
    HasDerivAt (fun w ↦ velocityEnergyObj I (fun t ↦ x t w) t₀ tf)
      (-2 * ∫ t in t₀..tf, inner ℝ (acceleration (leviCivitaConnection I M) (fun t ↦ x t w₀) t)
        (variationField I (fun s t ↦ x t (w₀ + s)) t)) w₀ := by
  have hd := (((isClampedCurveVariation_shift I hx_smooth hclamped).isFixedEndpointVariation.of_le
    (by norm_num)).hasDerivAt_energy).const_mul 2
  refine hasDerivAt_shift_left (hd.congr_deriv ?_)
  have hint : (∫ t in t₀..tf, inner ℝ (variationField I (fun s t ↦ x t (w₀ + s)) t)
      (acceleration (leviCivitaConnection I M) (fun t ↦ x t (w₀ + 0)) t)) =
    ∫ t in t₀..tf, inner ℝ (acceleration (leviCivitaConnection I M) (fun t ↦ x t w₀) t)
      (variationField I (fun s t ↦ x t (w₀ + s)) t) := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [real_inner_comm]
    have h0 : (fun r ↦ x r w₀) = (fun r ↦ x r (w₀ + 0)) :=
      funext fun r ↦ congrArg (x r) (add_zero w₀).symm
    exact congrArg (fun γ ↦ inner ℝ (acceleration (leviCivitaConnection I M) γ t)
      (variationField I (fun s t ↦ x t (w₀ + s)) t)) h0.symm
  rw [hint]; ring

/-- First-variation formula for `w ↦ F₂(x(·, w))` along a clamped family `x(t, w)` solving
`\eqref{cubELeq}` with `τ = w₀ / (1 - w₀)` (Theorem 3, lines 342--343). -/
theorem weightedSum_firstDeriv_F2 {x : ℝ → ℝ → M} {x₀ x₁ : M}
    {v₀ : TangentSpace I x₀} {v₁ : TangentSpace I x₁} {t₀ tf w₀ : ℝ}
    (hx_smooth : ∀ t ∈ uIcc t₀ tf, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ (fun z : ℝ × ℝ ↦ x z.1 z.2) (t, w₀))
    (hclamped : ∀ᶠ w in 𝓝 w₀, (fun t ↦ x t w) ∈ clampedCurveSet I x₀ x₁ v₀ v₁ t₀ tf)
    (hEL : ∀ t ∈ uIcc t₀ tf, alongCurve (leviCivitaConnection I M) (fun t ↦ x t w₀)
          (alongCurve (leviCivitaConnection I M) (fun t ↦ x t w₀)
            (acceleration (leviCivitaConnection I M) (fun t ↦ x t w₀))) t +
        (leviCivitaConnection I M).curvatureTensor (x t w₀)
          (acceleration (leviCivitaConnection I M) (fun t ↦ x t w₀) t)
          (curveVelocity I (fun t ↦ x t w₀) t) (curveVelocity I (fun t ↦ x t w₀) t) -
        (w₀ / (1 - w₀)) • acceleration (leviCivitaConnection I M) (fun t ↦ x t w₀) t = 0) :
    HasDerivAt (fun w ↦ accelerationEnergyObj I (fun t ↦ x t w) t₀ tf)
      (2 * (w₀ / (1 - w₀)) * ∫ t in t₀..tf,
        inner ℝ (acceleration (leviCivitaConnection I M) (fun t ↦ x t w₀) t)
          (variationField I (fun s t ↦ x t (w₀ + s)) t)) w₀ := by
  have hd :=
    (isClampedCurveVariation_shift I hx_smooth hclamped).hasDerivAt_curveBienergy.const_mul 2
  have h0 : (fun r ↦ x r w₀) = (fun r ↦ x r (w₀ + 0)) :=
    funext fun r ↦ congrArg (x r) (add_zero w₀).symm
  refine hasDerivAt_shift_left (hd.congr_deriv ?_)
  rw [mul_assoc]
  refine congrArg ((2 : ℝ) * ·) ?_
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  have hEL0 : alongCurve (leviCivitaConnection I M) (fun r ↦ x r (w₀ + 0))
        (alongCurve (leviCivitaConnection I M) (fun r ↦ x r (w₀ + 0))
          (acceleration (leviCivitaConnection I M) (fun r ↦ x r (w₀ + 0)))) t +
      (leviCivitaConnection I M).curvatureTensor (x t (w₀ + 0))
        (acceleration (leviCivitaConnection I M) (fun r ↦ x r (w₀ + 0)) t)
        (curveVelocity I (fun r ↦ x r (w₀ + 0)) t)
        (curveVelocity I (fun r ↦ x r (w₀ + 0)) t) -
      (w₀ / (1 - w₀)) • acceleration (leviCivitaConnection I M) (fun r ↦ x r (w₀ + 0)) t = 0 := by
    have hγ := congrArg (fun γ : ℝ → M ↦ alongCurve (leviCivitaConnection I M) γ
          (alongCurve (leviCivitaConnection I M) γ (acceleration (leviCivitaConnection I M) γ)) t +
        (leviCivitaConnection I M).curvatureTensor (γ t)
          (acceleration (leviCivitaConnection I M) γ t)
          (curveVelocity I γ t) (curveVelocity I γ t) -
        (w₀ / (1 - w₀)) • acceleration (leviCivitaConnection I M) γ t) h0
    exact hγ.symm.trans (hEL t ht)
  rw [sub_eq_zero.mp hEL0, inner_smul_right, real_inner_comm]
  exact congrArg (fun γ ↦ (w₀ / (1 - w₀)) * inner ℝ (acceleration (leviCivitaConnection I M) γ t)
    (variationField I (fun s t ↦ x t (w₀ + s)) t)) h0.symm

/-- Derivative relation `F₂'(w₀) = -(w₀ / (1 - w₀)) F₁'(w₀)` along a weighted-sum family of
Riemannian cubics in tension. -/
theorem weightedSum_deriv_relation {x : ℝ → ℝ → M} {x₀ x₁ : M}
    {v₀ : TangentSpace I x₀} {v₁ : TangentSpace I x₁} {t₀ tf w₀ : ℝ}
    (hx_smooth : ∀ t ∈ uIcc t₀ tf, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ (fun z : ℝ × ℝ ↦ x z.1 z.2) (t, w₀))
    (hclamped : ∀ᶠ w in 𝓝 w₀, (fun t ↦ x t w) ∈ clampedCurveSet I x₀ x₁ v₀ v₁ t₀ tf)
    (hEL : ∀ t ∈ uIcc t₀ tf, alongCurve (leviCivitaConnection I M) (fun t ↦ x t w₀)
          (alongCurve (leviCivitaConnection I M) (fun t ↦ x t w₀)
            (acceleration (leviCivitaConnection I M) (fun t ↦ x t w₀))) t +
        (leviCivitaConnection I M).curvatureTensor (x t w₀)
          (acceleration (leviCivitaConnection I M) (fun t ↦ x t w₀) t)
          (curveVelocity I (fun t ↦ x t w₀) t) (curveVelocity I (fun t ↦ x t w₀) t) -
        (w₀ / (1 - w₀)) • acceleration (leviCivitaConnection I M) (fun t ↦ x t w₀) t = 0) :
    deriv (fun w ↦ accelerationEnergyObj I (fun t ↦ x t w) t₀ tf) w₀ =
      -(w₀ / (1 - w₀)) * deriv (fun w ↦ velocityEnergyObj I (fun t ↦ x t w) t₀ tf) w₀ := by
  have h1 := (weightedSum_firstDeriv_F1 I hx_smooth hclamped).deriv
  have h2 := (weightedSum_firstDeriv_F2 I hx_smooth hclamped hEL).deriv
  calc deriv (fun w ↦ accelerationEnergyObj I (fun t ↦ x t w) t₀ tf) w₀
      = 2 * (w₀ / (1 - w₀)) * ∫ t in t₀..tf,
          inner ℝ (acceleration (leviCivitaConnection I M) (fun t ↦ x t w₀) t)
            (variationField I (fun s t ↦ x t (w₀ + s)) t) := h2
    _ = -(w₀ / (1 - w₀)) * (-2 * ∫ t in t₀..tf,
          inner ℝ (acceleration (leviCivitaConnection I M) (fun t ↦ x t w₀) t)
            (variationField I (fun s t ↦ x t (w₀ + s)) t)) := by ring
    _ = -(w₀ / (1 - w₀)) * deriv (fun w ↦ velocityEnergyObj I (fun t ↦ x t w) t₀ tf) w₀ :=
          congrArg (-(w₀ / (1 - w₀)) * ·) h1.symm

end RiemannianFamily

/-- Algebraic reduction in Theorem 3 (line 347): substituting `F₂'(w) = -(w / (1 - w)) F₁'(w)`
yields `-(F₁'(w₀))³ / (1 - w₀)²`. -/
theorem weightedSum_convexity_algebraic_id {a b w₀ : ℝ} {F₁ F₂ : ℝ → ℝ}
    (hw : w₀ ∈ Ioo a b) (hw1 : w₀ ≠ 1)
    (hrel : ∀ w ∈ Ioo a b, deriv F₂ w = -(w / (1 - w)) * deriv F₁ w)
    (hF₁' : DifferentiableAt ℝ (deriv F₁) w₀) :
    deriv F₁ w₀ * (deriv F₁ w₀ * deriv (deriv F₂) w₀ - deriv (deriv F₁) w₀ * deriv F₂ w₀) =
      -((deriv F₁ w₀) ^ 3) / (1 - w₀) ^ 2 := by
  have h1m : 1 - w₀ ≠ 0 := sub_ne_zero.mpr hw1.symm
  have hquot : HasDerivAt (fun w : ℝ ↦ -(w / (1 - w))) (-1 / (1 - w₀) ^ 2) w₀ := by
    have hd := ((hasDerivAt_id' w₀).div
      ((hasDerivAt_const w₀ (1 : ℝ)).sub (hasDerivAt_id' w₀)) h1m).neg
    simp only [Pi.sub_apply] at hd; refine hd.congr_deriv ?_; field_simp; ring
  have hprod : deriv (fun w ↦ -(w / (1 - w)) * deriv F₁ w) w₀ =
      (-1 / (1 - w₀) ^ 2) * deriv F₁ w₀ + -(w₀ / (1 - w₀)) * deriv (deriv F₁) w₀ :=
    (hquot.mul hF₁'.hasDerivAt).deriv
  rw [hrel w₀ hw, (eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hw) hrel).deriv_eq, hprod]
  field_simp; ring

/-- **Theorem 3 (`\label{convex_ws_thm}`, `\eqref{convex_ws}`)** on a Riemannian manifold `M`. -/
theorem weightedSum_convexity_criterion
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {x : ℝ → ℝ → M} {x₀ x₁ : M} {v₀ : TangentSpace I x₀} {v₁ : TangentSpace I x₁}
    {t₀ tf a b w₀ : ℝ} (hw : w₀ ∈ Ioo a b) (hw1 : w₀ ≠ 1)
    (hx_smooth : ∀ w ∈ Ioo a b, ∀ t ∈ uIcc t₀ tf,
      ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ (fun z : ℝ × ℝ ↦ x z.1 z.2) (t, w))
    (hclamped : ∀ w ∈ Ioo a b, (fun t ↦ x t w) ∈ clampedCurveSet I x₀ x₁ v₀ v₁ t₀ tf)
    (hEL : ∀ w ∈ Ioo a b, ∀ t ∈ uIcc t₀ tf, alongCurve (leviCivitaConnection I M) (fun t ↦ x t w)
          (alongCurve (leviCivitaConnection I M) (fun t ↦ x t w)
            (acceleration (leviCivitaConnection I M) (fun t ↦ x t w))) t +
        (leviCivitaConnection I M).curvatureTensor (x t w)
          (acceleration (leviCivitaConnection I M) (fun t ↦ x t w) t)
          (curveVelocity I (fun t ↦ x t w) t) (curveVelocity I (fun t ↦ x t w) t) -
        (w / (1 - w)) • acceleration (leviCivitaConnection I M) (fun t ↦ x t w) t = 0)
    (hF₁' : DifferentiableAt ℝ (deriv (fun w ↦ velocityEnergyObj I (fun t ↦ x t w) t₀ tf)) w₀) :
    0 ≤ deriv (fun w ↦ velocityEnergyObj I (fun t ↦ x t w) t₀ tf) w₀ *
          (deriv (fun w ↦ velocityEnergyObj I (fun t ↦ x t w) t₀ tf) w₀ *
              deriv (deriv (fun w ↦ accelerationEnergyObj I (fun t ↦ x t w) t₀ tf)) w₀ -
            deriv (deriv (fun w ↦ velocityEnergyObj I (fun t ↦ x t w) t₀ tf)) w₀ *
              deriv (fun w ↦ accelerationEnergyObj I (fun t ↦ x t w) t₀ tf) w₀) ↔
      0 ≤ ∫ t in t₀..tf, inner ℝ (acceleration (leviCivitaConnection I M) (fun t ↦ x t w₀) t)
        (variationField I (fun s t ↦ x t (w₀ + s)) t) := by
  have halg := weightedSum_convexity_algebraic_id hw hw1 (fun w hwu ↦ weightedSum_deriv_relation I
    (hx_smooth w hwu) (eventually_of_mem (isOpen_Ioo.mem_nhds hwu) hclamped) (hEL w hwu)) hF₁'
  have hd1 := (weightedSum_firstDeriv_F1 I (hx_smooth w₀ hw)
    (eventually_of_mem (isOpen_Ioo.mem_nhds hw) hclamped)).deriv
  set J := ∫ t in t₀..tf, inner ℝ (acceleration (leviCivitaConnection I M) (fun t ↦ x t w₀) t)
    (variationField I (fun s t ↦ x t (w₀ + s)) t)
  have hden : 0 < (1 - w₀) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hw1.symm)
  have hLHS : deriv (fun w ↦ velocityEnergyObj I (fun t ↦ x t w) t₀ tf) w₀ *
      (deriv (fun w ↦ velocityEnergyObj I (fun t ↦ x t w) t₀ tf) w₀ *
          deriv (deriv (fun w ↦ accelerationEnergyObj I (fun t ↦ x t w) t₀ tf)) w₀ -
        deriv (deriv (fun w ↦ velocityEnergyObj I (fun t ↦ x t w) t₀ tf)) w₀ *
          deriv (fun w ↦ accelerationEnergyObj I (fun t ↦ x t w) t₀ tf) w₀) =
      8 * J ^ 3 / (1 - w₀) ^ 2 := by
    calc _ = -((deriv (fun w ↦ velocityEnergyObj I (fun t ↦ x t w) t₀ tf) w₀) ^ 3) /
          (1 - w₀) ^ 2 := halg
      _ = -((-2 * J) ^ 3) / (1 - w₀) ^ 2 := by
          exact congrArg (fun d : ℝ ↦ -(d ^ 3) / (1 - w₀) ^ 2) hd1
      _ = 8 * J ^ 3 / (1 - w₀) ^ 2 := by ring
  rw [hLHS, div_nonneg_iff]
  refine ⟨?_, fun hint ↦ Or.inl ⟨by positivity, hden.le⟩⟩; rintro (⟨hnum, _⟩ | ⟨_, hden_le⟩)
  · by_contra hlt; push Not at hlt
    linarith [mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hlt.ne) hlt, show J ^ 3 = J ^ 2 * J by ring]
  · exact absurd hden_le (not_le.mpr hden)

/-- **Theorem 3 (`\label{convex_ws_thm}`, `\eqref{convex_ws}`)** full `↔` characterization of
global Pareto front convexity along a weighted-sum family of Riemannian cubics in tension. -/
theorem weightedSum_paretoFront_convexOn_iff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {x : ℝ → ℝ → M} {x₀ x₁ : M} {v₀ : TangentSpace I x₀} {v₁ : TangentSpace I x₁}
    {t₀ tf a b : ℝ} {PF : ℝ → ℝ}
    (hw_ne : ∀ w ∈ Ioo a b, w ≠ 1)
    (hx_smooth : ∀ w ∈ Ioo a b, ∀ t ∈ uIcc t₀ tf,
      ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ (fun z : ℝ × ℝ ↦ x z.1 z.2) (t, w))
    (hclamped : ∀ w ∈ Ioo a b, (fun t ↦ x t w) ∈ clampedCurveSet I x₀ x₁ v₀ v₁ t₀ tf)
    (hEL : ∀ w ∈ Ioo a b, ∀ t ∈ uIcc t₀ tf, alongCurve (leviCivitaConnection I M) (fun t ↦ x t w)
          (alongCurve (leviCivitaConnection I M) (fun t ↦ x t w)
            (acceleration (leviCivitaConnection I M) (fun t ↦ x t w))) t +
        (leviCivitaConnection I M).curvatureTensor (x t w)
          (acceleration (leviCivitaConnection I M) (fun t ↦ x t w) t)
          (curveVelocity I (fun t ↦ x t w) t) (curveVelocity I (fun t ↦ x t w) t) -
        (w / (1 - w)) • acceleration (leviCivitaConnection I M) (fun t ↦ x t w) t = 0)
    (hF₁'_on : DifferentiableOn ℝ
      (deriv (fun w ↦ velocityEnergyObj I (fun t ↦ x t w) t₀ tf)) (Ioo a b))
    (hw1 : ∀ w ∈ Ioo a b, deriv (fun w ↦ velocityEnergyObj I (fun t ↦ x t w) t₀ tf) w ≠ 0)
    (hEq : ∀ w ∈ Ioo a b, accelerationEnergyObj I (fun t ↦ x t w) t₀ tf =
      PF (velocityEnergyObj I (fun t ↦ x t w) t₀ tf))
    (hPF_diff : DifferentiableOn ℝ PF
      ((fun w ↦ velocityEnergyObj I (fun t ↦ x t w) t₀ tf) '' Ioo a b))
    (hPF'_diff : DifferentiableOn ℝ (deriv PF)
      ((fun w ↦ velocityEnergyObj I (fun t ↦ x t w) t₀ tf) '' Ioo a b)) :
    ConvexOn ℝ ((fun w ↦ velocityEnergyObj I (fun t ↦ x t w) t₀ tf) '' Ioo a b) PF ↔
      ∀ w ∈ Ioo a b,
        0 ≤ ∫ t in t₀..tf, inner ℝ (acceleration (leviCivitaConnection I M) (fun t ↦ x t w) t)
          (variationField I (fun s t ↦ x t (w + s)) t) := by
  have hF₁_on : DifferentiableOn ℝ (fun w ↦ velocityEnergyObj I (fun t ↦ x t w) t₀ tf) (Ioo a b) :=
    fun w hw ↦ (weightedSum_firstDeriv_F1 I (hx_smooth w hw)
      (eventually_of_mem (isOpen_Ioo.mem_nhds hw) hclamped)).differentiableAt.differentiableWithinAt
  rw [paretoFront_convexOn_iff hEq hF₁_on hF₁'_on hPF_diff hPF'_diff hw1]
  exact forall₂_congr fun w hw ↦ weightedSum_convexity_criterion I hw (hw_ne w hw)
    hx_smooth hclamped hEL (hF₁'_on.differentiableAt (isOpen_Ioo.mem_nhds hw))

/-- Constructive existence of a twice-differentiable convex Pareto front function `PF` on
`F₁ '' Ioo a b` when the weighted-sum convexity integral is strictly positive on `(a, b)`. -/
theorem exists_convexOn_paretoFront_of_weightedSum_integral_pos
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {x : ℝ → ℝ → M} {x₀ x₁ : M} {v₀ : TangentSpace I x₀} {v₁ : TangentSpace I x₁}
    {t₀ tf a b : ℝ}
    (hw_ne : ∀ w ∈ Ioo a b, w ≠ 1)
    (hx_smooth : ∀ w ∈ Ioo a b, ∀ t ∈ uIcc t₀ tf,
      ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ (fun z : ℝ × ℝ ↦ x z.1 z.2) (t, w))
    (hclamped : ∀ w ∈ Ioo a b, (fun t ↦ x t w) ∈ clampedCurveSet I x₀ x₁ v₀ v₁ t₀ tf)
    (hEL : ∀ w ∈ Ioo a b, ∀ t ∈ uIcc t₀ tf, alongCurve (leviCivitaConnection I M) (fun t ↦ x t w)
          (alongCurve (leviCivitaConnection I M) (fun t ↦ x t w)
            (acceleration (leviCivitaConnection I M) (fun t ↦ x t w))) t +
        (leviCivitaConnection I M).curvatureTensor (x t w)
          (acceleration (leviCivitaConnection I M) (fun t ↦ x t w) t)
          (curveVelocity I (fun t ↦ x t w) t) (curveVelocity I (fun t ↦ x t w) t) -
        (w / (1 - w)) • acceleration (leviCivitaConnection I M) (fun t ↦ x t w) t = 0)
    (hF₁'_on : DifferentiableOn ℝ
      (deriv (fun w ↦ velocityEnergyObj I (fun t ↦ x t w) t₀ tf)) (Ioo a b))
    (hpos : ∀ w ∈ Ioo a b,
      0 < ∫ t in t₀..tf, inner ℝ (acceleration (leviCivitaConnection I M) (fun t ↦ x t w) t)
        (variationField I (fun s t ↦ x t (w + s)) t)) :
    ∃ PF : ℝ → ℝ,
      (∀ w ∈ Ioo a b, accelerationEnergyObj I (fun t ↦ x t w) t₀ tf =
        PF (velocityEnergyObj I (fun t ↦ x t w) t₀ tf)) ∧
      DifferentiableOn ℝ PF
        ((fun w ↦ velocityEnergyObj I (fun t ↦ x t w) t₀ tf) '' Ioo a b) ∧
      DifferentiableOn ℝ (deriv PF)
        ((fun w ↦ velocityEnergyObj I (fun t ↦ x t w) t₀ tf) '' Ioo a b) ∧
      ConvexOn ℝ ((fun w ↦ velocityEnergyObj I (fun t ↦ x t w) t₀ tf) '' Ioo a b) PF := by
  set F₁ : ℝ → ℝ := fun w ↦ velocityEnergyObj I (fun t ↦ x t w) t₀ tf
  set F₂ : ℝ → ℝ := fun w ↦ accelerationEnergyObj I (fun t ↦ x t w) t₀ tf
  set g : ℝ → ℝ := Function.invFunOn F₁ (Ioo a b)
  have hF₁_deriv : ∀ w ∈ Ioo a b, HasDerivAt F₁ (-2 * ∫ t in t₀..tf,
      inner ℝ (acceleration (leviCivitaConnection I M) (fun t ↦ x t w) t)
        (variationField I (fun s t ↦ x t (w + s)) t)) w := fun w hw ↦
    weightedSum_firstDeriv_F1 I (hx_smooth w hw)
      (eventually_of_mem (isOpen_Ioo.mem_nhds hw) hclamped)
  have hF₁_on : DifferentiableOn ℝ F₁ (Ioo a b) := fun w hw ↦
    (hF₁_deriv w hw).differentiableAt.differentiableWithinAt
  have hF₁_neg : ∀ w ∈ Ioo a b, deriv F₁ w < 0 := fun w hw ↦ by
    rw [(hF₁_deriv w hw).deriv]; linarith [hpos w hw]
  have hw1 : ∀ w ∈ Ioo a b, deriv F₁ w ≠ 0 := fun w hw ↦ (hF₁_neg w hw).ne
  have hF₁_anti : StrictAntiOn F₁ (Ioo a b) :=
    strictAntiOn_of_deriv_neg (convex_Ioo a b) hF₁_on.continuousOn
      (by simpa [interior_Ioo] using hF₁_neg)
  have hopen : IsOpen (F₁ '' Ioo a b) :=
    isOpen_image_Ioo_of_strictMonoOrAnti hF₁_on.continuousOn (Or.inr hF₁_anti)
  have hg_deriv : ∀ y ∈ F₁ '' Ioo a b, HasDerivAt g (deriv F₁ (g y))⁻¹ y := fun y hy ↦ by
    have hg_mem : g y ∈ Ioo a b := Function.invFunOn_mem hy
    have hg_cont : ContinuousAt g y :=
      continuousAt_invFunOn_image_Ioo hF₁_on.continuousOn (Or.inr hF₁_anti) hy
    have hF₁_at : HasDerivAt F₁ (deriv F₁ (g y)) (g y) :=
      (hF₁_on.differentiableAt (isOpen_Ioo.mem_nhds hg_mem)).hasDerivAt
    have hfg_ev : ∀ᶠ z in 𝓝 y, F₁ (g z) = z :=
      eventually_of_mem (hopen.mem_nhds hy) fun z hz ↦ Function.invFunOn_eq hz
    exact HasDerivAt.of_local_left_inverse hg_cont hF₁_at (hw1 (g y) hg_mem) hfg_ev
  have hF₂_deriv : ∀ w ∈ Ioo a b, HasDerivAt F₂ (2 * (w / (1 - w)) * ∫ t in t₀..tf,
      inner ℝ (acceleration (leviCivitaConnection I M) (fun t ↦ x t w) t)
        (variationField I (fun s t ↦ x t (w + s)) t)) w := fun w hw ↦
    weightedSum_firstDeriv_F2 I (hx_smooth w hw)
      (eventually_of_mem (isOpen_Ioo.mem_nhds hw) hclamped) (hEL w hw)
  have hrel : ∀ w ∈ Ioo a b, deriv F₂ w = -(w / (1 - w)) * deriv F₁ w := fun w hw ↦
    weightedSum_deriv_relation I (hx_smooth w hw)
      (eventually_of_mem (isOpen_Ioo.mem_nhds hw) hclamped) (hEL w hw)
  have hPF_deriv : ∀ y ∈ F₁ '' Ioo a b, HasDerivAt (F₂ ∘ g) (-(g y / (1 - g y))) y :=
    fun y hy ↦ by
      have hg_mem : g y ∈ Ioo a b := Function.invFunOn_mem hy
      have hF₂_at : HasDerivAt F₂ (deriv F₂ (g y)) (g y) :=
        (hF₂_deriv (g y) hg_mem).differentiableAt.hasDerivAt
      refine (hF₂_at.comp y (hg_deriv y hy)).congr_deriv ?_
      rw [hrel (g y) hg_mem, mul_assoc, mul_inv_cancel₀ (hw1 (g y) hg_mem), mul_one]
  have hEq : ∀ w ∈ Ioo a b, F₂ w = (F₂ ∘ g) (F₁ w) := fun w hw ↦ by
    have hgw : g (F₁ w) = w :=
      hF₁_anti.injOn (Function.invFunOn_mem ⟨w, hw, rfl⟩) hw (Function.invFunOn_eq ⟨w, hw, rfl⟩)
    exact congrArg F₂ hgw.symm
  have hPF_diff : DifferentiableOn ℝ (F₂ ∘ g) (F₁ '' Ioo a b) := fun y hy ↦
    (hPF_deriv y hy).differentiableAt.differentiableWithinAt
  have hPF'_diff : DifferentiableOn ℝ (deriv (F₂ ∘ g)) (F₁ '' Ioo a b) := fun y hy ↦ by
    have hev : deriv (F₂ ∘ g) =ᶠ[𝓝 y] fun z ↦ -(g z / (1 - g z)) :=
      eventually_of_mem (hopen.mem_nhds hy) fun z hz ↦ (hPF_deriv z hz).deriv
    have hg_at : DifferentiableAt ℝ g y := (hg_deriv y hy).differentiableAt
    have h1m : 1 - g y ≠ 0 := sub_ne_zero.mpr (hw_ne (g y) (Function.invFunOn_mem hy)).symm
    have hq_at : DifferentiableAt ℝ (fun z ↦ -(g z / (1 - g z))) y :=
      (hg_at.div ((differentiableAt_const 1).sub hg_at) h1m).neg
    exact (hq_at.congr_of_eventuallyEq hev).differentiableWithinAt
  exact ⟨F₂ ∘ g, hEq, hPF_diff, hPF'_diff,
    (weightedSum_paretoFront_convexOn_iff I hw_ne hx_smooth hclamped hEL
      hF₁'_on hw1 hEq hPF_diff hPF'_diff).mpr fun w hw ↦ (hpos w hw).le⟩

end WeightedSumConvexity

end

end Papers.arxiv_2306_15180
