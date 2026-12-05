module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Monica Dessole, Marta Gatto,
Davide Poggiali, Francesca Tedeschi, "Exact sinogram: an analytical approach to
the Radon transform of phantoms", arXiv:2302.06283 (v1),
https://arxiv.org/abs/2302.06283v1. Original paper copyright (c) 2023 the
author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2302_06283/README.md. -/

public import Papers.arxiv_2302_06283.EllipsePhantom

/-!
# Multi-Ellipse Phantom Superposition, Overlap Additivity, and Concrete Witnesses

This module formalizes finite superpositions of planar ellipse phantoms, additive attenuation on
overlapping ellipse regions, unconditional multi-ellipse sinogram linearity, and concrete rotated
off-center non-circular single-ellipse and overlapping two-ellipse witnesses from Sections 1 and 2
of Monica Dessole, Marta Gatto, Davide Poggiali, and Francesca Tedeschi,
*Exact sinogram: an analytical approach to the Radon transform of phantoms*
(`arXiv:2302.06283v1`, `ArticoloJOSS.tex`).

## Main declarations

- `Papers.arxiv_2302_06283.multiEllipseAttenuation`,
  `Papers.arxiv_2302_06283.multiEllipseAnalyticalSinogram`,
  `Papers.arxiv_2302_06283.radonSinogram_multiEllipseAttenuation`,
  `Papers.arxiv_2302_06283.integral_multiEllipseAttenuation`,
  `Papers.arxiv_2302_06283.integral_radonSinogram_multiEllipseAttenuation`: finite-list
  multi-ellipse attenuations, closed-form analytical sinograms, unconditional sinogram linearity,
  and total mass identities.
- `Papers.arxiv_2302_06283.multiEllipseAttenuation_pair_of_mem_inter`,
  `Papers.arxiv_2302_06283.finset_ellipsePhantom_attenuation_apply`,
  `Papers.arxiv_2302_06283.radonSinogram_finset_ellipsePhantom`,
  `Papers.arxiv_2302_06283.radonSinogram_fun_finset_ellipsePhantom`: pairwise and
  `Finset`-indexed overlap additivity and multi-ellipse sinogram superposition.
- `Papers.arxiv_2302_06283.rotatedOffCenterEllipsePhantom`,
  `Papers.arxiv_2302_06283.secondOverlappingEllipsePhantom`,
  `Papers.arxiv_2302_06283.overlappingEllipsePhantoms_inter_nonempty`,
  `Papers.arxiv_2302_06283.multiEllipseAttenuation_overlapping_origin`,
  `Papers.arxiv_2302_06283.radonSinogram_overlappingEllipsePhantoms_zero`,
  `Papers.arxiv_2302_06283.radonSinogram_overlappingEllipsePhantoms_zero_pos`: non-degenerate
  single-ellipse and overlapping two-ellipse phantom witnesses.

## Source correspondence

From `ArticoloJOSS.tex` (`arXiv:2302.06283v1`, Sections 1--2):
- Lines 90, 93, 110--128, 144 (combinations of overlapping ellipses, additive overlap attenuation,
  and exact multi-ellipse sinogram superposition): `multiEllipseAttenuation`,
  `multiEllipseAttenuation_def`, `multiEllipseAttenuation_eq_sum`, `multiEllipseAttenuation_nil`,
  `multiEllipseAttenuation_cons`, `multiEllipseAttenuation_append`,
  `multiEllipseAnalyticalSinogram`, `multiEllipseAnalyticalSinogram_def`,
  `multiEllipseAnalyticalSinogram_nil`, `multiEllipseAnalyticalSinogram_cons`,
  `multiEllipseAnalyticalSinogram_append`, `hasCompactSupport_multiEllipseAttenuation`,
  `integrable_multiEllipseAttenuation`, `integrable_sinogramLinePoint_multiEllipseAttenuation`,
  `radonSinogram_multiEllipseAttenuation`, `integral_multiEllipseAttenuation`,
  `integral_radonSinogram_multiEllipseAttenuation`, `multiEllipseAttenuation_pair_of_mem_inter`,
  `multiEllipseAttenuation_pair_of_mem_diff_left`,
  `multiEllipseAttenuation_pair_of_mem_diff_right`,
  `multiEllipseAttenuation_pair_of_notMem_union`, `finset_ellipsePhantom_attenuation_apply`,
  `radonSinogram_finset_ellipsePhantom`, `radonSinogram_fun_finset_ellipsePhantom`,
  `rotatedOffCenterEllipsePhantom`, `rotatedOffCenterEllipsePhantom_def`,
  `rotatedOffCenterEllipsePhantom_axes_ne`, `rotatedOffCenterEllipsePhantom_center_ne_zero`,
  `rotatedOffCenterEllipsePhantom_phi_ne_zero`,
  `radonSinogram_rotatedOffCenterEllipsePhantom_center`,
  `radonSinogram_rotatedOffCenterEllipsePhantom_center_pos`, `secondOverlappingEllipsePhantom`,
  `secondOverlappingEllipsePhantom_def`, `overlappingEllipsePhantoms_centers_ne`,
  `overlappingEllipsePhantoms_phis_ne`, `overlappingEllipsePhantoms_inter_nonempty`,
  `multiEllipseAttenuation_overlapping_origin`, `radonSinogram_overlappingEllipsePhantoms_zero`,
  `radonSinogram_overlappingEllipsePhantoms_zero_pos`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2302_06283

open MeasureTheory

section MultiEllipseSuperposition

/-- Combined planar attenuation function of a finite list of ellipse phantoms, defined as the
pointwise sum of their individual attenuation functions. -/
noncomputable def multiEllipseAttenuation (es : List EllipsePhantom) (xy : ℝ × ℝ) : ℝ :=
  (es.map EllipsePhantom.attenuation).sum xy
/-- Pointwise definitional unfolding of `Papers.arxiv_2302_06283.multiEllipseAttenuation`. -/
lemma multiEllipseAttenuation_def (es : List EllipsePhantom) (xy : ℝ × ℝ) :
    multiEllipseAttenuation es xy = (es.map EllipsePhantom.attenuation).sum xy := rfl
/-- Function-level unfolding of `Papers.arxiv_2302_06283.multiEllipseAttenuation`. -/
theorem multiEllipseAttenuation_eq_sum (es : List EllipsePhantom) :
    multiEllipseAttenuation es = (es.map EllipsePhantom.attenuation).sum := rfl
/-- The empty list of ellipses induces zero attenuation everywhere. -/
@[simp, grind =] theorem multiEllipseAttenuation_nil (xy : ℝ × ℝ) :
    multiEllipseAttenuation [] xy = 0 := rfl
/-- Cons-cell recursion for `Papers.arxiv_2302_06283.multiEllipseAttenuation`. -/
@[simp, grind =] theorem multiEllipseAttenuation_cons (ε : EllipsePhantom)
    (es : List EllipsePhantom) (xy : ℝ × ℝ) :
    multiEllipseAttenuation (ε :: es) xy = ε.attenuation xy + multiEllipseAttenuation es xy := rfl

/-- List concatenation additivity for `Papers.arxiv_2302_06283.multiEllipseAttenuation`. -/
theorem multiEllipseAttenuation_append (es₁ es₂ : List EllipsePhantom) (xy : ℝ × ℝ) :
    multiEllipseAttenuation (es₁ ++ es₂) xy =
      multiEllipseAttenuation es₁ xy + multiEllipseAttenuation es₂ xy := by
  induction es₁ with
  | nil => simp
  | cons ε es₁ ih =>
    simp only [List.cons_append, multiEllipseAttenuation_cons, ih]
    ring

/-- Exact analytical sinogram of a finite list of ellipse phantoms, defined as the sum of their
individual closed-form analytical sinograms at $(t, \theta)$. -/
noncomputable def multiEllipseAnalyticalSinogram (es : List EllipsePhantom) (t θ : ℝ) : ℝ :=
  (es.map fun ε ↦ ε.analyticalSinogram t θ).sum
/-- Definitional unfolding of `Papers.arxiv_2302_06283.multiEllipseAnalyticalSinogram`. -/
lemma multiEllipseAnalyticalSinogram_def (es : List EllipsePhantom) (t θ : ℝ) :
    multiEllipseAnalyticalSinogram es t θ = (es.map fun ε ↦ ε.analyticalSinogram t θ).sum := rfl
/-- The empty list of ellipses has identically zero analytical sinogram. -/
@[simp, grind =] theorem multiEllipseAnalyticalSinogram_nil (t θ : ℝ) :
    multiEllipseAnalyticalSinogram [] t θ = 0 := rfl
/-- Cons-cell recursion for `Papers.arxiv_2302_06283.multiEllipseAnalyticalSinogram`. -/
@[simp, grind =] theorem multiEllipseAnalyticalSinogram_cons (ε : EllipsePhantom)
    (es : List EllipsePhantom) (t θ : ℝ) :
    multiEllipseAnalyticalSinogram (ε :: es) t θ =
      ε.analyticalSinogram t θ + multiEllipseAnalyticalSinogram es t θ := rfl

/-- List concatenation additivity for
`Papers.arxiv_2302_06283.multiEllipseAnalyticalSinogram`. -/
theorem multiEllipseAnalyticalSinogram_append (es₁ es₂ : List EllipsePhantom) (t θ : ℝ) :
    multiEllipseAnalyticalSinogram (es₁ ++ es₂) t θ =
      multiEllipseAnalyticalSinogram es₁ t θ + multiEllipseAnalyticalSinogram es₂ t θ := by
  rw [multiEllipseAnalyticalSinogram_def, multiEllipseAnalyticalSinogram_def,
    multiEllipseAnalyticalSinogram_def, List.map_append, List.sum_append]

/-- Every multi-ellipse phantom attenuation `multiEllipseAttenuation es` has compact support on
$\mathbb{R} \times \mathbb{R}$. -/
theorem hasCompactSupport_multiEllipseAttenuation (es : List EllipsePhantom) :
    HasCompactSupport (multiEllipseAttenuation es) := by
  induction es with
  | nil =>
    change HasCompactSupport (0 : ℝ × ℝ → ℝ)
    exact HasCompactSupport.zero
  | cons ε es ih =>
    change HasCompactSupport (ε.attenuation + multiEllipseAttenuation es)
    exact (hasCompactSupport_ellipsePhantom_attenuation ε).add ih

/-- Every multi-ellipse phantom attenuation `multiEllipseAttenuation es` is Lebesgue integrable on
$\mathbb{R} \times \mathbb{R}$. -/
theorem integrable_multiEllipseAttenuation (es : List EllipsePhantom) :
    Integrable (multiEllipseAttenuation es) volume := by
  induction es with
  | nil =>
    change Integrable (0 : ℝ × ℝ → ℝ) volume
    exact integrable_zero (ℝ × ℝ) ℝ volume
  | cons ε es ih =>
    change Integrable (ε.attenuation + multiEllipseAttenuation es) volume
    exact (integrable_ellipsePhantom_attenuation ε).add ih

/-- Unconditional line integrability of `multiEllipseAttenuation es` along every sinogram line
$l_{t, \theta}$. -/
theorem integrable_sinogramLinePoint_multiEllipseAttenuation (es : List EllipsePhantom)
    (t θ : ℝ) :
    Integrable (fun s : ℝ ↦ multiEllipseAttenuation es (sinogramLinePoint t θ s)) volume := by
  rw [multiEllipseAttenuation_eq_sum]
  refine integrable_sinogramLinePoint_list_sum (es.map EllipsePhantom.attenuation) t θ fun f hf ↦ ?_
  rw [List.mem_map] at hf
  rcases hf with ⟨ε, _, rfl⟩
  exact integrable_sinogramLinePoint_ellipsePhantom ε t θ

/-- Exact analytical sinogram superposition for any finite list of ellipse phantoms:
`radonSinogram (multiEllipseAttenuation es) t θ = multiEllipseAnalyticalSinogram es t θ` with zero
external integrability assumptions. -/
theorem radonSinogram_multiEllipseAttenuation (es : List EllipsePhantom) (t θ : ℝ) :
    radonSinogram (multiEllipseAttenuation es) t θ = multiEllipseAnalyticalSinogram es t θ := by
  rw [multiEllipseAttenuation_eq_sum,
    radonSinogram_list_sum (es.map EllipsePhantom.attenuation) t θ, List.map_map,
    multiEllipseAnalyticalSinogram_def]
  · congr 1
    exact List.map_congr_left fun ε _ ↦ radonSinogram_ellipsePhantom ε t θ
  · intro f hf
    rw [List.mem_map] at hf
    rcases hf with ⟨ε, _, rfl⟩
    exact integrable_sinogramLinePoint_ellipsePhantom ε t θ

/-- Total planar integral of `multiEllipseAttenuation es` equals the sum of $\delta_i \pi a_i b_i$
over all ellipses in `es`. -/
theorem integral_multiEllipseAttenuation (es : List EllipsePhantom) :
    (∫ xy : ℝ × ℝ, multiEllipseAttenuation es xy) =
      (es.map fun ε ↦ ε.delta * Real.pi * ε.a * ε.b).sum := by
  induction es with
  | nil => simp
  | cons ε es ih =>
    simp only [multiEllipseAttenuation_cons, List.map_cons, List.sum_cons]
    rw [integral_add (integrable_ellipsePhantom_attenuation ε)
      (integrable_multiEllipseAttenuation es), integral_ellipsePhantom_attenuation ε, ih]

/-- Total sinogram projection integral of `multiEllipseAttenuation es` over $t \in \mathbb{R}$ at
any angle $\theta \in \mathbb{R}$. -/
theorem integral_radonSinogram_multiEllipseAttenuation (es : List EllipsePhantom) (θ : ℝ) :
    (∫ t : ℝ, radonSinogram (multiEllipseAttenuation es) t θ) =
      (es.map fun ε ↦ ε.delta * Real.pi * ε.a * ε.b).sum := by
  rw [integral_radonSinogram (integrable_multiEllipseAttenuation es) θ,
    integral_multiEllipseAttenuation]

/-- Overlap additivity for two overlapping ellipse phantoms: at any point
$xy \in \varepsilon_1.\mathrm{region} \cap \varepsilon_2.\mathrm{region}$, the combined attenuation
`multiEllipseAttenuation [ε₁, ε₂] xy` equals $\varepsilon_1.\mathrm{delta} +
\varepsilon_2.\mathrm{delta}$. -/
theorem multiEllipseAttenuation_pair_of_mem_inter (ε₁ ε₂ : EllipsePhantom) {xy : ℝ × ℝ}
    (h : xy ∈ ε₁.region ∩ ε₂.region) :
    multiEllipseAttenuation [ε₁, ε₂] xy = ε₁.delta + ε₂.delta := by
  simp only [multiEllipseAttenuation_cons, multiEllipseAttenuation_nil, add_zero,
    EllipsePhantom.attenuation_apply, ellipseAttenuation_of_mem _ h.1,
    ellipseAttenuation_of_mem _ h.2]

/-- On $\varepsilon_1.\mathrm{region} \setminus \varepsilon_2.\mathrm{region}$, the two-ellipse
attenuation evaluates to $\varepsilon_1.\mathrm{delta}$. -/
theorem multiEllipseAttenuation_pair_of_mem_diff_left (ε₁ ε₂ : EllipsePhantom) {xy : ℝ × ℝ}
    (h : xy ∈ ε₁.region \ ε₂.region) :
    multiEllipseAttenuation [ε₁, ε₂] xy = ε₁.delta := by
  simp only [multiEllipseAttenuation_cons, multiEllipseAttenuation_nil, add_zero,
    EllipsePhantom.attenuation_apply, ellipseAttenuation_of_mem _ h.1,
    ellipseAttenuation_of_notMem _ h.2]

/-- On $\varepsilon_2.\mathrm{region} \setminus \varepsilon_1.\mathrm{region}$, the two-ellipse
attenuation evaluates to $\varepsilon_2.\mathrm{delta}$. -/
theorem multiEllipseAttenuation_pair_of_mem_diff_right (ε₁ ε₂ : EllipsePhantom) {xy : ℝ × ℝ}
    (h : xy ∈ ε₂.region \ ε₁.region) :
    multiEllipseAttenuation [ε₁, ε₂] xy = ε₂.delta := by
  simp only [multiEllipseAttenuation_cons, multiEllipseAttenuation_nil, add_zero,
    EllipsePhantom.attenuation_apply, ellipseAttenuation_of_notMem _ h.2,
    ellipseAttenuation_of_mem _ h.1, zero_add]

/-- Outside $\varepsilon_1.\mathrm{region} \cup \varepsilon_2.\mathrm{region}$, the two-ellipse
attenuation vanishes. -/
theorem multiEllipseAttenuation_pair_of_notMem_union (ε₁ ε₂ : EllipsePhantom) {xy : ℝ × ℝ}
    (h : xy ∉ ε₁.region ∪ ε₂.region) :
    multiEllipseAttenuation [ε₁, ε₂] xy = 0 := by
  have h₁ : xy ∉ ε₁.region := fun hm ↦ h (Set.mem_union_left _ hm)
  have h₂ : xy ∉ ε₂.region := fun hm ↦ h (Set.mem_union_right _ hm)
  simp only [multiEllipseAttenuation_cons, multiEllipseAttenuation_nil, add_zero,
    EllipsePhantom.attenuation_apply, ellipseAttenuation_of_notMem _ h₁,
    ellipseAttenuation_of_notMem _ h₂]

/-- Pointwise overlap evaluation for a `Finset`-indexed family of ellipse phantoms: at any planar
point $xy$, the combined attenuation equals the sum of `(ε i).delta` over all $i \in s$ whose
ellipse region contains $xy$. -/
theorem finset_ellipsePhantom_attenuation_apply {ι : Type*} (s : Finset ι)
    (ε : ι → EllipsePhantom) (xy : ℝ × ℝ)
    [DecidablePred fun i ↦ xy ∈ (ε i).region] :
    (∑ i ∈ s, (ε i).attenuation) xy = ∑ i ∈ s with xy ∈ (ε i).region, (ε i).delta := by
  have hfun : ∀ i, (ε i).attenuation = figureAttenuation (ε i).region (ε i).delta := fun i ↦ by
    rw [EllipsePhantom.attenuation_def, EllipsePhantom.region_eq,
      ellipseAttenuation_eq_figureAttenuation]
  simp_rw [hfun]
  exact figureAttenuation_finset_sum_apply s (fun i ↦ (ε i).region) (fun i ↦ (ε i).delta) xy

/-- Unconditional `Finset`-indexed multi-ellipse sinogram superposition on function-space sums
$\sum_{i \in s} (\varepsilon_i).\mathrm{attenuation}$. -/
theorem radonSinogram_finset_ellipsePhantom {ι : Type*} (s : Finset ι)
    (ε : ι → EllipsePhantom) (t θ : ℝ) :
    radonSinogram (∑ i ∈ s, (ε i).attenuation) t θ =
      ∑ i ∈ s, (ε i).analyticalSinogram t θ := by
  rw [radonSinogram_finset_sum s t θ
    (fun i _ ↦ integrable_sinogramLinePoint_ellipsePhantom (ε i) t θ)]
  exact Finset.sum_congr rfl fun i _ ↦ radonSinogram_ellipsePhantom (ε i) t θ

/-- Unconditional pointwise `Finset`-indexed multi-ellipse sinogram superposition. -/
theorem radonSinogram_fun_finset_ellipsePhantom {ι : Type*} (s : Finset ι)
    (ε : ι → EllipsePhantom) (t θ : ℝ) :
    radonSinogram (fun xy ↦ ∑ i ∈ s, (ε i).attenuation xy) t θ =
      ∑ i ∈ s, (ε i).analyticalSinogram t θ := by
  rw [radonSinogram_fun_finset_sum s t θ
    (fun i _ ↦ integrable_sinogramLinePoint_ellipsePhantom (ε i) t θ)]
  exact Finset.sum_congr rfl fun i _ ↦ radonSinogram_ellipsePhantom (ε i) t θ

/-- Concrete rotated, off-center, non-circular `EllipsePhantom` witness with semi-axes $a = 2$ and
$b = 1$, center $(1/2, -1/3)$, rotation angle $\varphi = \pi / 6$, and attenuation $\delta = 1$. -/
noncomputable def rotatedOffCenterEllipsePhantom : EllipsePhantom where
  a := 2
  b := 1
  x0 := 1 / 2
  y0 := -1 / 3
  phi := Real.pi / 6
  delta := 1
  a_pos := by norm_num
  b_pos := by norm_num
/-- Definitional unfolding of
`Papers.arxiv_2302_06283.rotatedOffCenterEllipsePhantom`. -/
lemma rotatedOffCenterEllipsePhantom_def :
    rotatedOffCenterEllipsePhantom =
      ⟨2, 1, 1 / 2, -1 / 3, Real.pi / 6, 1, by norm_num, by norm_num⟩ := rfl

/-- `rotatedOffCenterEllipsePhantom` is genuinely non-circular ($a \ne b$). -/
theorem rotatedOffCenterEllipsePhantom_axes_ne :
    rotatedOffCenterEllipsePhantom.a ≠ rotatedOffCenterEllipsePhantom.b := by
  rw [rotatedOffCenterEllipsePhantom_def]; norm_num

/-- `rotatedOffCenterEllipsePhantom` is genuinely off-center ($(x_0, y_0) \ne (0, 0)$). -/
theorem rotatedOffCenterEllipsePhantom_center_ne_zero :
    (rotatedOffCenterEllipsePhantom.x0, rotatedOffCenterEllipsePhantom.y0) ≠ (0, 0) := by
  rw [rotatedOffCenterEllipsePhantom_def]
  intro h
  have h1 : (1 / 2 : ℝ) = 0 := congr_arg Prod.fst h
  norm_num at h1

/-- `rotatedOffCenterEllipsePhantom` has a nonzero rotation angle ($\varphi = \pi / 6 \ne 0$). -/
theorem rotatedOffCenterEllipsePhantom_phi_ne_zero :
    rotatedOffCenterEllipsePhantom.phi ≠ 0 := by
  rw [rotatedOffCenterEllipsePhantom_def]
  exact div_ne_zero Real.pi_ne_zero (by norm_num)

/-- Exact closed-form evaluation of `radonSinogram` for `rotatedOffCenterEllipsePhantom` along the
line $t = 1/2$, $\theta = 0$ passing through its center $(1/2, -1/3)$: the sinogram equals
$8\sqrt{13} / 13$. -/
theorem radonSinogram_rotatedOffCenterEllipsePhantom_center :
    radonSinogram rotatedOffCenterEllipsePhantom.attenuation (1 / 2) 0 =
      8 * Real.sqrt 13 / 13 := by
  have hsq3 : (Real.sqrt 3 / 2) ^ 2 = (3 / 4 : ℝ) := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
  have hang : (0 : ℝ) - Real.pi / 6 = -(Real.pi / 6) := zero_sub _
  have ht :
      rotoTranslatedOffset rotatedOffCenterEllipsePhantom.x0
          rotatedOffCenterEllipsePhantom.y0 (1 / 2) 0 ^ 2 ≤
        rotatedOffCenterEllipsePhantom.b ^ 2 *
            Real.sin (rotoTranslatedAngle 0 rotatedOffCenterEllipsePhantom.phi) ^ 2 +
          rotatedOffCenterEllipsePhantom.a ^ 2 *
            Real.cos (rotoTranslatedAngle 0 rotatedOffCenterEllipsePhantom.phi) ^ 2 := by
    rw [rotatedOffCenterEllipsePhantom_def, rotoTranslatedOffset_apply, rotoTranslatedAngle_apply]
    dsimp only
    rw [hang, Real.cos_zero, Real.sin_zero, Real.sin_neg, Real.cos_neg,
      Real.sin_pi_div_six, Real.cos_pi_div_six, hsq3]
    norm_num
  rw [radonSinogram_ellipsePhantom, EllipsePhantom.analyticalSinogram_apply,
    analyticalEllipseSinogram_of_sq_le ht, rotatedOffCenterEllipsePhantom_def,
    rotoTranslatedOffset_apply, rotoTranslatedAngle_apply]
  dsimp only
  rw [hang, Real.cos_zero, Real.sin_zero, Real.sin_neg, Real.cos_neg,
    Real.sin_pi_div_six, Real.cos_pi_div_six, hsq3]
  have hrad :
      (1 ^ 2 * (-(1 / 2)) ^ 2 + 2 ^ 2 * (3 / 4) -
          (1 / 2 - 1 / 2 * 1 - -1 / 3 * 0) ^ 2 : ℝ) = 13 * (1 / 2) ^ 2 := by norm_num
  rw [hrad, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 13),
    Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  ring

/-- Strictly positive Radon sinogram of `rotatedOffCenterEllipsePhantom` at every angle $\theta$
along the ray $t = x_0 \cos\theta + y_0 \sin\theta$ passing through its center. -/
theorem radonSinogram_rotatedOffCenterEllipsePhantom_center_pos (θ : ℝ) :
    0 < radonSinogram rotatedOffCenterEllipsePhantom.attenuation
      (rotatedOffCenterEllipsePhantom.x0 * Real.cos θ +
        rotatedOffCenterEllipsePhantom.y0 * Real.sin θ) θ := by
  let ε := rotatedOffCenterEllipsePhantom
  have hoff :
      rotoTranslatedOffset ε.x0 ε.y0 (ε.x0 * Real.cos θ + ε.y0 * Real.sin θ) θ = 0 := by
    rw [rotoTranslatedOffset_apply]; ring
  have hD : 0 < ε.b ^ 2 * Real.sin (rotoTranslatedAngle θ ε.phi) ^ 2 +
      ε.a ^ 2 * Real.cos (rotoTranslatedAngle θ ε.phi) ^ 2 := by
    rw [← planarEllipseDirSq_apply]
    exact planarEllipseDirSq_pos ε.a_pos ε.b_pos (rotoTranslatedAngle θ ε.phi)
  have ht :
      rotoTranslatedOffset ε.x0 ε.y0 (ε.x0 * Real.cos θ + ε.y0 * Real.sin θ) θ ^ 2 ≤
        ε.b ^ 2 * Real.sin (rotoTranslatedAngle θ ε.phi) ^ 2 +
           ε.a ^ 2 * Real.cos (rotoTranslatedAngle θ ε.phi) ^ 2 := by
    rw [hoff, zero_pow two_ne_zero]; exact hD.le
  rw [radonSinogram_ellipsePhantom, EllipsePhantom.analyticalSinogram_apply,
    analyticalEllipseSinogram_of_sq_le ht, hoff, zero_pow two_ne_zero, sub_zero]
  have hδ : 0 < ε.delta := by
    change (0 : ℝ) < rotatedOffCenterEllipsePhantom.delta
    rw [rotatedOffCenterEllipsePhantom_def]; norm_num
  exact mul_pos hδ
    (div_pos (mul_pos (mul_pos (mul_pos two_pos ε.a_pos) ε.b_pos) (Real.sqrt_pos.mpr hD)) hD)

/-- Second concrete rotated, off-center, non-circular `EllipsePhantom` witness with semi-axes
$a = 3/2$ and $b = 1$, center $(-1/4, 1/5)$, rotation angle $\varphi = \pi / 4$, and attenuation
$\delta = 2$, overlapping with `rotatedOffCenterEllipsePhantom`. -/
noncomputable def secondOverlappingEllipsePhantom : EllipsePhantom where
  a := 3 / 2
  b := 1
  x0 := -1 / 4
  y0 := 1 / 5
  phi := Real.pi / 4
  delta := 2
  a_pos := by norm_num
  b_pos := by norm_num
/-- Definitional unfolding of
`Papers.arxiv_2302_06283.secondOverlappingEllipsePhantom`. -/
lemma secondOverlappingEllipsePhantom_def :
    secondOverlappingEllipsePhantom =
      ⟨3 / 2, 1, -1 / 4, 1 / 5, Real.pi / 4, 2, by norm_num, by norm_num⟩ := rfl

/-- `rotatedOffCenterEllipsePhantom` and `secondOverlappingEllipsePhantom` have distinct centers. -/
theorem overlappingEllipsePhantoms_centers_ne :
    (rotatedOffCenterEllipsePhantom.x0, rotatedOffCenterEllipsePhantom.y0) ≠
      (secondOverlappingEllipsePhantom.x0, secondOverlappingEllipsePhantom.y0) := by
  rw [rotatedOffCenterEllipsePhantom_def, secondOverlappingEllipsePhantom_def]
  intro h
  have h1 : (1 / 2 : ℝ) = -1 / 4 := congr_arg Prod.fst h
  norm_num at h1

/-- `rotatedOffCenterEllipsePhantom` and `secondOverlappingEllipsePhantom` have distinct rotation
angles ($\pi / 6 \ne \pi / 4$). -/
theorem overlappingEllipsePhantoms_phis_ne :
    rotatedOffCenterEllipsePhantom.phi ≠ secondOverlappingEllipsePhantom.phi := by
  rw [rotatedOffCenterEllipsePhantom_def, secondOverlappingEllipsePhantom_def]
  have hpi : 0 < Real.pi := Real.pi_pos
  intro h; linarith

private lemma rotoTranslated_sq_add_sq (x₀ y₀ φ x y : ℝ) :
    rotoTranslatedX x₀ y₀ φ (x, y) ^ 2 + rotoTranslatedY x₀ y₀ φ (x, y) ^ 2 =
      (x - x₀) ^ 2 + (y - y₀) ^ 2 := by
  rw [rotoTranslatedX_mk, rotoTranslatedY_mk]
  linear_combination ((x - x₀) ^ 2 + (y - y₀) ^ 2) * Real.cos_sq_add_sin_sq φ

private lemma mem_ellipseRegion_of_sq_add_sq_le {a b x₀ y₀ φ x y : ℝ}
    (ha : 1 ≤ a ^ 2) (hb : 1 ≤ b ^ 2) (hxy : (x - x₀) ^ 2 + (y - y₀) ^ 2 ≤ 1) :
    (x, y) ∈ ellipseRegion a b x₀ y₀ φ := by
  rw [mem_ellipseRegion_iff]
  have hnorm := rotoTranslated_sq_add_sq x₀ y₀ φ x y
  have hx : rotoTranslatedX x₀ y₀ φ (x, y) ^ 2 / a ^ 2 ≤
      rotoTranslatedX x₀ y₀ φ (x, y) ^ 2 := div_le_self (sq_nonneg _) ha
  have hy : rotoTranslatedY x₀ y₀ φ (x, y) ^ 2 / b ^ 2 ≤
      rotoTranslatedY x₀ y₀ φ (x, y) ^ 2 := div_le_self (sq_nonneg _) hb
  linarith

private lemma origin_mem_overlapping_inter :
    (0, 0) ∈ rotatedOffCenterEllipsePhantom.region ∩ secondOverlappingEllipsePhantom.region := by
  rw [Set.mem_inter_iff, EllipsePhantom.region_eq, EllipsePhantom.region_eq,
    rotatedOffCenterEllipsePhantom_def, secondOverlappingEllipsePhantom_def]
  exact ⟨mem_ellipseRegion_of_sq_add_sq_le (by norm_num) (by norm_num) (by norm_num),
    mem_ellipseRegion_of_sq_add_sq_le (by norm_num) (by norm_num) (by norm_num)⟩

/-- Nonempty geometric overlap between `rotatedOffCenterEllipsePhantom` and
`secondOverlappingEllipsePhantom`. -/
theorem overlappingEllipsePhantoms_inter_nonempty :
    (rotatedOffCenterEllipsePhantom.region ∩ secondOverlappingEllipsePhantom.region).Nonempty :=
  ⟨(0, 0), origin_mem_overlapping_inter⟩

/-- Additive attenuation on the overlap of `rotatedOffCenterEllipsePhantom` and
`secondOverlappingEllipsePhantom` at the origin $(0, 0)$: the combined attenuation equals
$1 + 2 = 3$. -/
theorem multiEllipseAttenuation_overlapping_origin :
    multiEllipseAttenuation
        [rotatedOffCenterEllipsePhantom, secondOverlappingEllipsePhantom] (0, 0) = 3 := by
  rw [multiEllipseAttenuation_pair_of_mem_inter _ _ origin_mem_overlapping_inter,
    rotatedOffCenterEllipsePhantom_def, secondOverlappingEllipsePhantom_def]
  norm_num

/-- Exact closed-form multi-ellipse sinogram of
`[rotatedOffCenterEllipsePhantom, secondOverlappingEllipsePhantom]` at $(t, \theta) = (0, 0)$:
`radonSinogram` evaluates to $(16\sqrt{3} + 60) / 13$. -/
theorem radonSinogram_overlappingEllipsePhantoms_zero :
    radonSinogram
        (multiEllipseAttenuation
          [rotatedOffCenterEllipsePhantom, secondOverlappingEllipsePhantom]) 0 0 =
      (16 * Real.sqrt 3 + 60) / 13 := by
  rw [radonSinogram_multiEllipseAttenuation]
  simp only [multiEllipseAnalyticalSinogram_cons, multiEllipseAnalyticalSinogram_nil, add_zero,
    EllipsePhantom.analyticalSinogram_apply]
  have h₁ :
      analyticalEllipseSinogram rotatedOffCenterEllipsePhantom.a rotatedOffCenterEllipsePhantom.b
          rotatedOffCenterEllipsePhantom.x0 rotatedOffCenterEllipsePhantom.y0
          rotatedOffCenterEllipsePhantom.phi rotatedOffCenterEllipsePhantom.delta 0 0 =
        16 * Real.sqrt 3 / 13 := by
    have hsq3 : (Real.sqrt 3 / 2) ^ 2 = (3 / 4 : ℝ) := by
      rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
    have hang : (0 : ℝ) - Real.pi / 6 = -(Real.pi / 6) := zero_sub _
    have ht :
        rotoTranslatedOffset rotatedOffCenterEllipsePhantom.x0
            rotatedOffCenterEllipsePhantom.y0 0 0 ^ 2 ≤
          rotatedOffCenterEllipsePhantom.b ^ 2 *
              Real.sin (rotoTranslatedAngle 0 rotatedOffCenterEllipsePhantom.phi) ^ 2 +
            rotatedOffCenterEllipsePhantom.a ^ 2 *
              Real.cos (rotoTranslatedAngle 0 rotatedOffCenterEllipsePhantom.phi) ^ 2 := by
      rw [rotatedOffCenterEllipsePhantom_def, rotoTranslatedOffset_apply,
        rotoTranslatedAngle_apply]
      dsimp only
      rw [hang, Real.cos_zero, Real.sin_zero, Real.sin_neg, Real.cos_neg,
        Real.sin_pi_div_six, Real.cos_pi_div_six, hsq3]
      norm_num
    rw [analyticalEllipseSinogram_of_sq_le ht, rotatedOffCenterEllipsePhantom_def,
      rotoTranslatedOffset_apply, rotoTranslatedAngle_apply]
    dsimp only
    rw [hang, Real.cos_zero, Real.sin_zero, Real.sin_neg, Real.cos_neg,
      Real.sin_pi_div_six, Real.cos_pi_div_six, hsq3]
    have hrad :
        (1 ^ 2 * (-(1 / 2)) ^ 2 + 2 ^ 2 * (3 / 4) -
            (0 - 1 / 2 * 1 - -1 / 3 * 0) ^ 2 : ℝ) = 3 := by norm_num
    rw [hrad]; ring
  have h₂ :
      analyticalEllipseSinogram secondOverlappingEllipsePhantom.a secondOverlappingEllipsePhantom.b
          secondOverlappingEllipsePhantom.x0 secondOverlappingEllipsePhantom.y0
          secondOverlappingEllipsePhantom.phi secondOverlappingEllipsePhantom.delta 0 0 =
        60 / 13 := by
    have hsq2 : (Real.sqrt 2 / 2) ^ 2 = (1 / 2 : ℝ) := by
      rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
    have hang : (0 : ℝ) - Real.pi / 4 = -(Real.pi / 4) := zero_sub _
    have ht :
        rotoTranslatedOffset secondOverlappingEllipsePhantom.x0
            secondOverlappingEllipsePhantom.y0 0 0 ^ 2 ≤
          secondOverlappingEllipsePhantom.b ^ 2 *
              Real.sin (rotoTranslatedAngle 0 secondOverlappingEllipsePhantom.phi) ^ 2 +
            secondOverlappingEllipsePhantom.a ^ 2 *
              Real.cos (rotoTranslatedAngle 0 secondOverlappingEllipsePhantom.phi) ^ 2 := by
      rw [secondOverlappingEllipsePhantom_def, rotoTranslatedOffset_apply,
        rotoTranslatedAngle_apply]
      dsimp only
      rw [hang, Real.cos_zero, Real.sin_zero, Real.sin_neg, Real.cos_neg,
        Real.sin_pi_div_four, Real.cos_pi_div_four, neg_sq, hsq2]
      norm_num
    rw [analyticalEllipseSinogram_of_sq_le ht, secondOverlappingEllipsePhantom_def,
      rotoTranslatedOffset_apply, rotoTranslatedAngle_apply]
    dsimp only
    rw [hang, Real.cos_zero, Real.sin_zero, Real.sin_neg, Real.cos_neg,
      Real.sin_pi_div_four, Real.cos_pi_div_four, neg_sq, hsq2]
    have hrad :
        (1 ^ 2 * (1 / 2) + (3 / 2) ^ 2 * (1 / 2) -
            (0 - -1 / 4 * 1 - 1 / 5 * 0) ^ 2 : ℝ) = (5 / 4) ^ 2 := by norm_num
    rw [hrad, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 4)]; norm_num
  rw [h₁, h₂]; ring

/-- Strict positivity of the exact multi-ellipse sinogram of
`[rotatedOffCenterEllipsePhantom, secondOverlappingEllipsePhantom]` at $(t, \theta) = (0, 0)$. -/
theorem radonSinogram_overlappingEllipsePhantoms_zero_pos :
    0 < radonSinogram
      (multiEllipseAttenuation
        [rotatedOffCenterEllipsePhantom, secondOverlappingEllipsePhantom]) 0 0 := by
  rw [radonSinogram_overlappingEllipsePhantoms_zero]
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  linarith

end MultiEllipseSuperposition

end Papers.arxiv_2302_06283
