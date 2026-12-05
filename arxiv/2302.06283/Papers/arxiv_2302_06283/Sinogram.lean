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

public import PaperLib.Analysis.RadonTransform.RigidLine

/-!
# Sinogram Line Geometry, Analytical Radon Transform, Roto-Translation, and Phantom Superposition

This module formalizes the foundational analytical sinogram framework from Section 2 of
Monica Dessole, Marta Gatto, Davide Poggiali, and Francesca Tedeschi,
*Exact sinogram: an analytical approach to the Radon transform of phantoms*
(`arXiv:2302.06283v1`, `ArticoloJOSS.tex`):

1. **Sinogram line $l_{t, \theta}$**: the arc-length parameterization `sinogramLinePoint` and locus
   `sinogramLine`, passing through $(t\cos\theta, t\sin\theta)$ orthogonal to the unit normal
   $\mathbf{n} = (\cos\theta, \sin\theta)$, together with normal-equation and Euclidean
   inner-product characterizations, isometric chord distance, $2\pi$-periodicity, and antipodal
   symmetry.
2. **Analytical Radon transform (sinogram) $Rf(t, \theta)$**: `radonSinogram`, integrability and
   compact-support properties for continuous compactly supported attenuation functions over
   $\mathbb{R} \times \mathbb{R}$ and on $\mathbb{R} \times [0, 2\pi)$, slice $L^1$ integrability
   and total mass conservation $\int_{\mathbb{R}} Rf(t, \theta)\,dt = \iint_{\mathbb{R}^2} f$,
   $2\pi$-periodicity, and antipodal symmetry $Rf(-t, \theta + \pi) = Rf(t, \theta)$.
3. **Roto-translated frame coordinates and sinogram equivariance**: local frame coordinates
   $\hat{x}$ (`rotoTranslatedX`), $\hat{y}$ (`rotoTranslatedY`), relative angle
   $\hat{\theta} = \theta - \varphi$ (`rotoTranslatedAngle`), shifted offset
   $\hat{t} = t - x_0\cos\theta - y_0\sin\theta$ (`rotoTranslatedOffset`), line-integrability
   transfer, and exact sinogram roto-translation equivariance (`radonSinogram_comp_rotoTranslated`).
4. **Planar figure attenuations, overlap additivity, and sinogram linearity**: constant-attenuation
   indicators `figureAttenuation`, chord-interval sinogram evaluations, pairwise and finite-family
   overlap additivity (`figureAttenuation_add_of_mem_inter`, `figureAttenuation_finset_sum_apply`),
   and finite-sum / list-sum linearity of `radonSinogram`.

## Main declarations

- `Papers.arxiv_2302_06283.sinogramLinePoint`, `Papers.arxiv_2302_06283.sinogramLine`,
  `Papers.arxiv_2302_06283.basePoint_mem_sinogramLine`,
  `Papers.arxiv_2302_06283.mem_sinogramLine_iff_eq`,
  `Papers.arxiv_2302_06283.mem_sinogramLine_iff_orthogonal`,
  `Papers.arxiv_2302_06283.mem_sinogramLine_iff_inner_orthogonal`,
  `Papers.arxiv_2302_06283.dist_sinogramLinePoint`: sinogram line parameterization, geometric
  normal-orthogonality characterizations, and chord distance.
- `Papers.arxiv_2302_06283.radonSinogram`,
  `Papers.arxiv_2302_06283.integrable_attenuation_of_continuous_of_hasCompactSupport`,
  `Papers.arxiv_2302_06283.integrable_sinogramLinePoint_of_continuous_of_hasCompactSupport`,
  `Papers.arxiv_2302_06283.hasCompactSupport_radonSinogram`,
  `Papers.arxiv_2302_06283.integrable_radonSinogram`,
  `Papers.arxiv_2302_06283.integral_radonSinogram`,
  `Papers.arxiv_2302_06283.radonSinogram_add_two_pi`,
  `Papers.arxiv_2302_06283.radonSinogram_neg_add_pi`: analytical Radon transform, regularity
  and total mass identities, angular periodicity, and antipodal symmetry.
- `Papers.arxiv_2302_06283.rotoTranslatedX`, `Papers.arxiv_2302_06283.rotoTranslatedY`,
  `Papers.arxiv_2302_06283.rotoTranslatedAngle`,
  `Papers.arxiv_2302_06283.rotoTranslatedOffset`,
  `Papers.arxiv_2302_06283.rotoTranslatedPair_eq_planarRotoTranslate`,
  `Papers.arxiv_2302_06283.integrable_sinogramLinePoint_rotoTranslated_iff`,
  `Papers.arxiv_2302_06283.radonSinogram_comp_rotoTranslated`: roto-translated coordinates and
  sinogram equivariance.
- `Papers.arxiv_2302_06283.figureAttenuation`,
  `Papers.arxiv_2302_06283.figureAttenuation_add_of_mem_inter`,
  `Papers.arxiv_2302_06283.figureAttenuation_finset_sum_apply`,
  `Papers.arxiv_2302_06283.radonSinogram_add`,
  `Papers.arxiv_2302_06283.radonSinogram_finset_sum`,
  `Papers.arxiv_2302_06283.radonSinogram_list_map_sum`: planar figure attenuation indicators,
  overlap additivity, and linearity of the analytical sinogram.

## Source correspondence

From `ArticoloJOSS.tex` (`arXiv:2302.06283v1`, Section 2):
- Lines 98–100 (sinogram line $l_{t, \theta}$ through $(t\cos\theta, t\sin\theta)$ orthogonal to
  $\mathbf{n} = (\cos\theta, \sin\theta)$): `sinogramLinePoint`, `sinogramLinePoint_def`,
  `sinogramLinePoint_eq`, `sinogramLinePoint_fst`, `sinogramLinePoint_snd`,
  `sinogramLinePoint_eq_planarRadonLinePoint`, `continuous_sinogramLinePoint`, `sinogramLine`,
  `sinogramLine_def`, `sinogramLine_eq_planarRadonLine`, `sinogramLinePoint_mem_sinogramLine`,
  `basePoint_mem_sinogramLine`, `norm_unitNormal_pair`, `mem_sinogramLine_iff_eq`,
  `mem_sinogramLine_iff_orthogonal`, `mem_sinogramLine_iff_inner_orthogonal`,
  `dist_sinogramLinePoint`, `dist_sinogramLinePoint_of_le`,
  `isometry_planarEuclideanEquiv_sinogramLinePoint`, `sinogramLinePoint_add_two_pi`,
  `sinogramLine_add_two_pi`, `sinogramLinePoint_neg_add_pi`, `sinogramLine_neg_add_pi`.
- Lines 96–101 (analytical Radon transform $Rf(t, \theta)$ on compactly supported continuous
  attenuations and $\mathbb{R} \times [0, 2\pi)$): `radonSinogram`, `radonSinogram_def`,
  `radonSinogram_eq_integral_sinogramLinePoint`, `radonSinogram_eq_planarRadonTransform`,
  `ofReal_radonSinogram_eq_radonTransform`, `radonSinogram_eq_re_radonTransform`,
  `integrable_attenuation_of_continuous_of_hasCompactSupport`,
  `hasCompactSupport_sinogramLinePoint_comp`,
  `integrable_sinogramLinePoint_of_continuous_of_hasCompactSupport`,
  `integrable_sinogramLinePoint_on_univ_prod_Ico`, `hasCompactSupport_radonSinogram`,
  `integrable_radonSinogram`, `integral_radonSinogram`, `radonSinogram_add_two_pi`,
  `radonSinogram_add_int_mul_two_pi`, `exists_angle_mem_Ico_two_pi_radonSinogram_eq`,
  `radonSinogram_neg_add_pi`.
- Lines 111–112 (roto-translated coordinates $\hat{x}, \hat{y}, \hat{\theta}, \hat{t}$ and sinogram
  transformation): `rotoTranslatedX`, `rotoTranslatedX_def`, `rotoTranslatedX_apply`,
  `rotoTranslatedX_mk`, `rotoTranslatedY`, `rotoTranslatedY_def`, `rotoTranslatedY_apply`,
  `rotoTranslatedY_mk`, `rotoTranslatedAngle`, `rotoTranslatedAngle_def`,
  `rotoTranslatedAngle_apply`, `rotoTranslatedOffset`, `rotoTranslatedOffset_def`,
  `rotoTranslatedOffset_apply`, `rotoTranslatedPair_eq_planarRotoTranslate`,
  `rotoTranslatedPair_sinogramLinePoint`, `integrable_sinogramLinePoint_rotoTranslated_iff`,
  `radonSinogram_comp_rotoTranslated`, `radonSinogram_translate`, `radonSinogram_rotate`.
- Lines 104, 121, 142, 144 (constant-attenuation planar figures, entry/exit chord distance,
  overlapping figures, and Radon linearity): `figureAttenuation`, `figureAttenuation_def`,
  `figureAttenuation_of_mem`, `figureAttenuation_of_notMem`, `figureAttenuation_zero`,
  `figureAttenuation_empty`, `figureAttenuation_rotoTranslated`,
  `radonSinogram_figureAttenuation_rotoTranslated`,
  `integrable_sinogramLinePoint_figureAttenuation_of_preimage_eq_Icc`,
  `radonSinogram_figureAttenuation_of_preimage_eq_Icc`,
  `radonSinogram_figureAttenuation_of_preimage_eq_Icc_dist`,
  `integrable_sinogramLinePoint_figureAttenuation_of_preimage_eq_Ioo`,
  `radonSinogram_figureAttenuation_of_preimage_eq_Ioo`,
  `radonSinogram_figureAttenuation_of_preimage_eq_Ioo_dist`,
  `integrable_sinogramLinePoint_figureAttenuation_of_preimage_eq_empty`,
  `radonSinogram_figureAttenuation_of_preimage_eq_empty`,
  `figureAttenuation_add_of_mem_inter`, `figureAttenuation_add_of_mem_diff_left`,
  `figureAttenuation_add_of_mem_diff_right`, `figureAttenuation_add_of_notMem_union`,
  `figureAttenuation_finset_sum_apply`, `radonSinogram_zero`,
  `integrable_sinogramLinePoint_const_mul`, `radonSinogram_const_mul`,
  `integrable_sinogramLinePoint_neg`, `radonSinogram_neg`, `radonSinogram_add`,
  `radonSinogram_sub`, `integrable_sinogramLinePoint_finset_sum`, `radonSinogram_finset_sum`,
  `radonSinogram_fun_finset_sum`, `integrable_sinogramLinePoint_list_sum`,
  `radonSinogram_list_sum`, `integrable_sinogramLinePoint_list_map_sum`,
  `radonSinogram_list_map_sum`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2302_06283

open MeasureTheory

section SinogramLine

/-- Arc-length parameterization $(t\cos\theta - s\sin\theta,\; t\sin\theta + s\cos\theta)$ of the
sinogram line $l_{t, \theta} \subseteq \mathbb{R} \times \mathbb{R}$ at signed offset $t$ and
normal angle $\theta$. -/
noncomputable def sinogramLinePoint (t θ s : ℝ) : ℝ × ℝ :=
  (t * Real.cos θ - s * Real.sin θ, t * Real.sin θ + s * Real.cos θ)

/-- Function-level unfolding of `Papers.arxiv_2302_06283.sinogramLinePoint`. -/
lemma sinogramLinePoint_def (t θ : ℝ) :
    sinogramLinePoint t θ =
      fun s : ℝ ↦ (t * Real.cos θ - s * Real.sin θ, t * Real.sin θ + s * Real.cos θ) := rfl

/-- Pointwise coordinate formula for `Papers.arxiv_2302_06283.sinogramLinePoint`. -/
lemma sinogramLinePoint_eq (t θ s : ℝ) :
    sinogramLinePoint t θ s =
      (t * Real.cos θ - s * Real.sin θ, t * Real.sin θ + s * Real.cos θ) := rfl

/-- First coordinate $t\cos\theta - s\sin\theta$ of
`Papers.arxiv_2302_06283.sinogramLinePoint`. -/
theorem sinogramLinePoint_fst (t θ s : ℝ) :
    (sinogramLinePoint t θ s).1 = t * Real.cos θ - s * Real.sin θ := rfl

/-- Second coordinate $t\sin\theta + s\cos\theta$ of
`Papers.arxiv_2302_06283.sinogramLinePoint`. -/
theorem sinogramLinePoint_snd (t θ s : ℝ) :
    (sinogramLinePoint t θ s).2 = t * Real.sin θ + s * Real.cos θ := rfl

/-- Identification of `Papers.arxiv_2302_06283.sinogramLinePoint` with
`MeasureTheory.planarRadonLinePoint` under argument swap
$(t, \theta) \leftrightarrow (\theta, t)$. -/
@[simp, grind =]
theorem sinogramLinePoint_eq_planarRadonLinePoint (t θ s : ℝ) :
    sinogramLinePoint t θ s = planarRadonLinePoint θ t s := rfl

/-- Continuity of the arc-length line parameterization `sinogramLinePoint t θ` on $\mathbb{R}$. -/
theorem continuous_sinogramLinePoint (t θ : ℝ) :
    Continuous (sinogramLinePoint t θ) :=
  continuous_planarRadonLinePoint θ t

/-- The sinogram line $l_{t, \theta} = \mathrm{range}(\mathrm{sinogramLinePoint}\;t\;\theta)
\subseteq \mathbb{R} \times \mathbb{R}$ passing through $(t\cos\theta, t\sin\theta)$ orthogonal to
the unit vector $(\cos\theta, \sin\theta)$. -/
noncomputable def sinogramLine (t θ : ℝ) : Set (ℝ × ℝ) :=
  Set.range (sinogramLinePoint t θ)

/-- Definitional unfolding of `Papers.arxiv_2302_06283.sinogramLine`. -/
lemma sinogramLine_def (t θ : ℝ) :
    sinogramLine t θ = Set.range (sinogramLinePoint t θ) := rfl

/-- Identification of `Papers.arxiv_2302_06283.sinogramLine` with `MeasureTheory.planarRadonLine`
under argument swap $(t, \theta) \leftrightarrow (\theta, t)$. -/
@[simp, grind =]
theorem sinogramLine_eq_planarRadonLine (t θ : ℝ) :
    sinogramLine t θ = planarRadonLine θ t := rfl

/-- Every parameterized point `sinogramLinePoint t θ s` belongs to `sinogramLine t θ`. -/
theorem sinogramLinePoint_mem_sinogramLine (t θ s : ℝ) :
    sinogramLinePoint t θ s ∈ sinogramLine t θ :=
  ⟨s, rfl⟩

/-- The orthogonal base point $(t\cos\theta, t\sin\theta)$ belongs to `sinogramLine t θ`. -/
theorem basePoint_mem_sinogramLine (t θ : ℝ) :
    (t * Real.cos θ, t * Real.sin θ) ∈ sinogramLine t θ := by
  rw [sinogramLine_eq_planarRadonLine]
  exact basePoint_mem_planarRadonLine θ t

/-- The normal vector $\mathbf{n} = (\cos\theta, \sin\theta)$ has unit Euclidean norm in
`EuclideanSpace ℝ (Fin 2)`. -/
theorem norm_unitNormal_pair (θ : ℝ) :
    ‖planarEuclideanEquiv (Real.cos θ, Real.sin θ)‖ = 1 := by
  rw [← planarUnitNormal_eq]
  exact norm_planarEuclideanEquiv_planarUnitNormal θ

/-- Implicit normal-equation characterization of $l_{t, \theta}$: a planar point $xy$ lies on
`sinogramLine t θ` if and only if $xy_1 \cos\theta + xy_2 \sin\theta = t$. -/
theorem mem_sinogramLine_iff_eq (t θ : ℝ) (xy : ℝ × ℝ) :
    xy ∈ sinogramLine t θ ↔ xy.1 * Real.cos θ + xy.2 * Real.sin θ = t := by
  rw [sinogramLine_eq_planarRadonLine, mem_planarRadonLine_iff]

/-- Coordinate orthogonality characterization of $l_{t, \theta}$: a planar point $xy$ lies on
`sinogramLine t θ` if and only if the displacement $(xy_1 - t\cos\theta, xy_2 - t\sin\theta)$ from
$(t\cos\theta, t\sin\theta)$ is orthogonal to $(\cos\theta, \sin\theta)$. -/
theorem mem_sinogramLine_iff_orthogonal (t θ : ℝ) (xy : ℝ × ℝ) :
    xy ∈ sinogramLine t θ ↔
      (xy.1 - t * Real.cos θ) * Real.cos θ + (xy.2 - t * Real.sin θ) * Real.sin θ = 0 := by
  rw [sinogramLine_eq_planarRadonLine, mem_planarRadonLine_iff_sub_mul_planarUnitNormal,
    planarUnitNormal_fst, planarUnitNormal_snd]

/-- Euclidean inner-product orthogonality characterization of $l_{t, \theta}$: a planar point $xy$
lies on `sinogramLine t θ` if and only if the displacement from $(t\cos\theta, t\sin\theta)$ is
orthogonal to $(\cos\theta, \sin\theta)$ in `EuclideanSpace ℝ (Fin 2)`. -/
theorem mem_sinogramLine_iff_inner_orthogonal (t θ : ℝ) (xy : ℝ × ℝ) :
    xy ∈ sinogramLine t θ ↔
      inner ℝ (planarEuclideanEquiv xy - planarEuclideanEquiv (t * Real.cos θ, t * Real.sin θ))
        (planarEuclideanEquiv (Real.cos θ, Real.sin θ)) = 0 := by
  rw [mem_sinogramLine_iff_orthogonal, ← map_sub, inner_planarEuclideanEquiv_pair]
  simp only [Prod.fst_sub, Prod.snd_sub]

/-- Euclidean arc-length chord distance along `sinogramLinePoint`:
$\mathrm{dist}(J(\mathrm{sinogramLinePoint}\;t\;\theta\;s_2),
J(\mathrm{sinogramLinePoint}\;t\;\theta\;s_1)) = |s_2 - s_1|$. -/
theorem dist_sinogramLinePoint (t θ s₂ s₁ : ℝ) :
    dist (planarEuclideanEquiv (sinogramLinePoint t θ s₂))
      (planarEuclideanEquiv (sinogramLinePoint t θ s₁)) = |s₂ - s₁| := by
  rw [sinogramLinePoint_eq_planarRadonLinePoint, sinogramLinePoint_eq_planarRadonLinePoint,
    dist_planarEuclideanEquiv_planarRadonLinePoint]

/-- Oriented Euclidean chord distance along `sinogramLinePoint` when $s_1 \le s_2$:
$\mathrm{dist}(J(\mathrm{sinogramLinePoint}\;t\;\theta\;s_2),
J(\mathrm{sinogramLinePoint}\;t\;\theta\;s_1)) = s_2 - s_1$. -/
theorem dist_sinogramLinePoint_of_le {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂) (t θ : ℝ) :
    dist (planarEuclideanEquiv (sinogramLinePoint t θ s₂))
      (planarEuclideanEquiv (sinogramLinePoint t θ s₁)) = s₂ - s₁ := by
  rw [dist_sinogramLinePoint, abs_of_nonneg (sub_nonneg.mpr hs)]

/-- The Euclidean line parameterization $s \mapsto J(\mathrm{sinogramLinePoint}\;t\;\theta\;s)$ is
an isometry from $\mathbb{R}$ into `EuclideanSpace ℝ (Fin 2)`. -/
theorem isometry_planarEuclideanEquiv_sinogramLinePoint (t θ : ℝ) :
    Isometry (fun s : ℝ ↦ planarEuclideanEquiv (sinogramLinePoint t θ s)) :=
  isometry_planarEuclideanEquiv_planarRadonLinePoint θ t

/-- Angular $2\pi$-periodicity of `sinogramLinePoint`. -/
theorem sinogramLinePoint_add_two_pi (t θ s : ℝ) :
    sinogramLinePoint t (θ + 2 * Real.pi) s = sinogramLinePoint t θ s := by
  simp only [sinogramLinePoint_eq, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- Angular $2\pi$-periodicity of the sinogram line locus $l_{t, \theta + 2\pi} = l_{t, \theta}$. -/
theorem sinogramLine_add_two_pi (t θ : ℝ) :
    sinogramLine t (θ + 2 * Real.pi) = sinogramLine t θ := by
  rw [sinogramLine_def, sinogramLine_def, funext (sinogramLinePoint_add_two_pi t θ)]

/-- Antipodal orientation reversal $\mathrm{sinogramLinePoint}(-t)(\theta + \pi)(s) =
\mathrm{sinogramLinePoint}\;t\;\theta\;(-s)$. -/
theorem sinogramLinePoint_neg_add_pi (t θ s : ℝ) :
    sinogramLinePoint (-t) (θ + Real.pi) s = sinogramLinePoint t θ (-s) :=
  planarRadonLinePoint_add_pi_neg θ t s

/-- Antipodal invariance of the sinogram line locus $l_{-t, \theta + \pi} = l_{t, \theta}$. -/
theorem sinogramLine_neg_add_pi (t θ : ℝ) :
    sinogramLine (-t) (θ + Real.pi) = sinogramLine t θ := by
  ext xy
  simp only [mem_sinogramLine_iff_eq, Real.cos_add_pi, Real.sin_add_pi, mul_neg]
  constructor <;> intro h <;> linarith

end SinogramLine

section RadonSinogram

/-- The analytical Radon transform (sinogram)
$Rf(t, \theta) = \int_{-\infty}^{\infty} f(t\cos\theta - s\sin\theta,\; t\sin\theta +
s\cos\theta)\,ds$ of a planar attenuation function $f : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$
at signed offset $t$ and projection angle $\theta$. -/
noncomputable def radonSinogram (f : ℝ × ℝ → ℝ) (t θ : ℝ) : ℝ :=
  ∫ s : ℝ, f (t * Real.cos θ - s * Real.sin θ, t * Real.sin θ + s * Real.cos θ)

/-- Definitional unfolding of `Papers.arxiv_2302_06283.radonSinogram`. -/
lemma radonSinogram_def (f : ℝ × ℝ → ℝ) (t θ : ℝ) :
    radonSinogram f t θ =
      ∫ s : ℝ, f (t * Real.cos θ - s * Real.sin θ, t * Real.sin θ + s * Real.cos θ) := rfl

/-- Line-integral representation of `Papers.arxiv_2302_06283.radonSinogram` along
`sinogramLinePoint`. -/
theorem radonSinogram_eq_integral_sinogramLinePoint (f : ℝ × ℝ → ℝ) (t θ : ℝ) :
    radonSinogram f t θ = ∫ s : ℝ, f (sinogramLinePoint t θ s) := rfl

/-- Identification of `Papers.arxiv_2302_06283.radonSinogram` with
`MeasureTheory.planarRadonTransform` under argument swap
$(t, \theta) \leftrightarrow (\theta, t)$. -/
@[simp, grind =]
theorem radonSinogram_eq_planarRadonTransform (f : ℝ × ℝ → ℝ) (t θ : ℝ) :
    radonSinogram f t θ = planarRadonTransform f θ t := rfl

/-- Intrinsic Euclidean hyperplane line-integral identity $\int_{l_{t, \theta}} f \, ds =
Rf(t, \theta)$: coerced to $\mathbb{C}$, `radonSinogram f t θ` equals the Euclidean hyperplane
`radonTransform` of $f \circ J^{-1}$ along the unit normal $J(\cos\theta, \sin\theta)$ at signed
offset $t$. -/
theorem ofReal_radonSinogram_eq_radonTransform (f : ℝ × ℝ → ℝ) (t θ : ℝ) :
    (radonSinogram f t θ : ℂ) =
      radonTransform (fun v : EuclideanSpace ℝ (Fin 2) ↦ (f (planarEuclideanEquiv.symm v) : ℂ))
        (planarEuclideanEquiv (Real.cos θ, Real.sin θ)) t := by
  rw [radonSinogram_eq_planarRadonTransform, ← planarUnitNormal_eq]
  exact (radonTransform_comp_planarEuclideanEquiv_symm f θ t).symm

/-- Real-valued Euclidean hyperplane line-integral identity: `radonSinogram f t θ` equals the real
part of `radonTransform` of $f \circ J^{-1}$ along $J(\cos\theta, \sin\theta)$ at offset $t$. -/
theorem radonSinogram_eq_re_radonTransform (f : ℝ × ℝ → ℝ) (t θ : ℝ) :
    radonSinogram f t θ =
      (radonTransform (fun v : EuclideanSpace ℝ (Fin 2) ↦ (f (planarEuclideanEquiv.symm v) : ℂ))
        (planarEuclideanEquiv (Real.cos θ, Real.sin θ)) t).re := by
  rw [← ofReal_radonSinogram_eq_radonTransform, Complex.ofReal_re]

/-- Every continuous compactly supported planar attenuation function
$f : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$ is Lebesgue integrable on
$\mathbb{R} \times \mathbb{R}$. -/
theorem integrable_attenuation_of_continuous_of_hasCompactSupport {f : ℝ × ℝ → ℝ}
    (hf_cont : Continuous f) (hf_supp : HasCompactSupport f) :
    Integrable f volume :=
  integrable_of_continuous_of_hasCompactSupport hf_cont hf_supp

/-- If $f : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$ has compact support, then its restriction
$s \mapsto f(\mathrm{sinogramLinePoint}\;t\;\theta\;s)$ along every sinogram line $l_{t, \theta}$
has compact support on $\mathbb{R}$. -/
theorem hasCompactSupport_sinogramLinePoint_comp {f : ℝ × ℝ → ℝ}
    (hf_supp : HasCompactSupport f) (t θ : ℝ) :
    HasCompactSupport (fun s : ℝ ↦ f (sinogramLinePoint t θ s)) :=
  hasCompactSupport_planarRadonLinePoint_comp hf_supp θ t

/-- Every continuous compactly supported attenuation function
$f : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$ is Lebesgue integrable along every sinogram line
$s \mapsto f(t\cos\theta - s\sin\theta,\; t\sin\theta + s\cos\theta)$. -/
theorem integrable_sinogramLinePoint_of_continuous_of_hasCompactSupport {f : ℝ × ℝ → ℝ}
    (hf_cont : Continuous f) (hf_supp : HasCompactSupport f) (t θ : ℝ) :
    Integrable
      (fun s : ℝ ↦ f (t * Real.cos θ - s * Real.sin θ, t * Real.sin θ + s * Real.cos θ))
      volume :=
  integrable_planarRadonLinePoint_of_continuous_of_hasCompactSupport hf_cont hf_supp θ t

/-- On the sinogram parameter domain $\mathbb{R} \times [0, 2\pi)$, every continuous compactly
supported attenuation function $f : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$ has a Lebesgue
integrable line profile along $l_{t, \theta}$ whose integral equals `radonSinogram f t θ`. -/
theorem integrable_sinogramLinePoint_on_univ_prod_Ico {f : ℝ × ℝ → ℝ}
    (hf_cont : Continuous f) (hf_supp : HasCompactSupport f) :
    ∀ p ∈ Set.univ ×ˢ Set.Ico (0 : ℝ) (2 * Real.pi),
      Integrable
          (fun s : ℝ ↦
            f (p.1 * Real.cos p.2 - s * Real.sin p.2, p.1 * Real.sin p.2 + s * Real.cos p.2))
          volume ∧
        radonSinogram f p.1 p.2 =
          ∫ s : ℝ,
            f (p.1 * Real.cos p.2 - s * Real.sin p.2, p.1 * Real.sin p.2 + s * Real.cos p.2) :=
  fun p _ ↦
    ⟨integrable_sinogramLinePoint_of_continuous_of_hasCompactSupport hf_cont hf_supp p.1 p.2,
      radonSinogram_def f p.1 p.2⟩

/-- If $f : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$ has compact support, then for every
projection angle $\theta \in \mathbb{R}$ the sinogram profile $t \mapsto Rf(t, \theta)$ has compact
support on $\mathbb{R}$. -/
theorem hasCompactSupport_radonSinogram {f : ℝ × ℝ → ℝ}
    (hf_supp : HasCompactSupport f) (θ : ℝ) :
    HasCompactSupport (fun t : ℝ ↦ radonSinogram f t θ) := by
  simpa only [radonSinogram_eq_planarRadonTransform] using
    hasCompactSupport_planarRadonTransform hf_supp θ

/-- For every $f \in L^1(\mathbb{R} \times \mathbb{R})$ and projection angle $\theta \in
\mathbb{R}$, the sinogram profile $t \mapsto Rf(t, \theta)$ is Lebesgue integrable on
$\mathbb{R}$. -/
theorem integrable_radonSinogram {f : ℝ × ℝ → ℝ}
    (hf : Integrable f volume) (θ : ℝ) :
    Integrable (fun t : ℝ ↦ radonSinogram f t θ) volume := by
  simpa only [radonSinogram_eq_planarRadonTransform] using
    integrable_planarRadonTransform hf θ

/-- Total mass identity for `radonSinogram`: for every $f \in L^1(\mathbb{R} \times \mathbb{R})$
and projection angle $\theta \in \mathbb{R}$, integrating $t \mapsto Rf(t, \theta)$ over
$\mathbb{R}$ recovers the planar integral $\int_{\mathbb{R} \times \mathbb{R}} f(xy)\,dxy$. -/
theorem integral_radonSinogram {f : ℝ × ℝ → ℝ}
    (hf : Integrable f volume) (θ : ℝ) :
    (∫ t : ℝ, radonSinogram f t θ) = ∫ xy : ℝ × ℝ, f xy := by
  let e : EuclideanSpace ℝ (Fin 2) ≃ᵐ (ℝ × ℝ) :=
    planarEuclideanEquiv.symm.toHomeomorph.toMeasurableEquiv
  have hmp : MeasurePreserving e volume volume := measurePreserving_planarEuclideanEquiv_symm
  have hf_symm : Integrable (fun v : EuclideanSpace ℝ (Fin 2) ↦ f (planarEuclideanEquiv.symm v))
      volume :=
    (hmp.integrable_comp_emb e.measurableEmbedding).mpr hf
  have hF : Integrable
      (fun v : EuclideanSpace ℝ (Fin 2) ↦ (f (planarEuclideanEquiv.symm v) : ℂ)) volume :=
    Complex.ofRealCLM.integrable_comp hf_symm
  have hrad := integral_radonTransform (planarEuclideanEquiv (planarUnitNormal θ))
    (norm_planarEuclideanEquiv_planarUnitNormal θ) hF
  simp_rw [radonTransform_comp_planarEuclideanEquiv_symm] at hrad
  have h₁ : (∫ s : ℝ, (planarRadonTransform f θ s : ℂ)) =
      Complex.ofReal (∫ s : ℝ, planarRadonTransform f θ s) := integral_ofReal
  have h₂ : (∫ v : EuclideanSpace ℝ (Fin 2), (f (planarEuclideanEquiv.symm v) : ℂ)) =
      Complex.ofReal (∫ v : EuclideanSpace ℝ (Fin 2), f (planarEuclideanEquiv.symm v)) :=
    integral_ofReal
  rw [h₁, h₂] at hrad
  have hreal : (∫ t : ℝ, planarRadonTransform f θ t) =
      ∫ v : EuclideanSpace ℝ (Fin 2), f (planarEuclideanEquiv.symm v) :=
    Complex.ofReal_injective hrad
  simp_rw [radonSinogram_eq_planarRadonTransform]
  exact hreal.trans (hmp.integral_comp' (f := e) f)

/-- Angular $2\pi$-periodicity of `radonSinogram`:
$Rf(t, \theta + 2\pi) = Rf(t, \theta)$. -/
theorem radonSinogram_add_two_pi (f : ℝ × ℝ → ℝ) (t θ : ℝ) :
    radonSinogram f t (θ + 2 * Real.pi) = radonSinogram f t θ := by
  simp only [radonSinogram_def, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- Integer-multiple $2\pi$-periodicity of `radonSinogram`:
$Rf(t, \theta + k \cdot 2\pi) = Rf(t, \theta)$ for all $k \in \mathbb{Z}$. -/
theorem radonSinogram_add_int_mul_two_pi (f : ℝ × ℝ → ℝ) (t θ : ℝ) (k : ℤ) :
    radonSinogram f t (θ + (k : ℝ) * (2 * Real.pi)) = radonSinogram f t θ := by
  simp only [radonSinogram_def, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

/-- Every sinogram coordinate $(t, \theta) \in \mathbb{R} \times \mathbb{R}$ reduces modulo
$2\pi$ to a representative $(t, \theta_0) \in \mathbb{R} \times [0, 2\pi)$ with identical sinogram
value $Rf(t, \theta) = Rf(t, \theta_0)$. -/
theorem exists_angle_mem_Ico_two_pi_radonSinogram_eq (f : ℝ × ℝ → ℝ) (t θ : ℝ) :
    ∃ θ₀ : ℝ, (t, θ₀) ∈ Set.univ ×ˢ Set.Ico (0 : ℝ) (2 * Real.pi) ∧
      radonSinogram f t θ = radonSinogram f t θ₀ := by
  let k : ℤ := ⌊θ / (2 * Real.pi)⌋
  refine ⟨θ - (k : ℝ) * (2 * Real.pi), ⟨ trivial, ?_, ?_ ⟩, ?_⟩
  · have hle : (k : ℝ) * (2 * Real.pi) ≤ θ :=
      (le_div_iff₀ Real.two_pi_pos).mp (Int.floor_le (θ / (2 * Real.pi)))
    linarith
  · have hlt : θ < ((k : ℝ) + 1) * (2 * Real.pi) :=
      (div_lt_iff₀ Real.two_pi_pos).mp (Int.lt_floor_add_one (θ / (2 * Real.pi)))
    linarith
  · have hθ : θ = (θ - (k : ℝ) * (2 * Real.pi)) + (k : ℝ) * (2 * Real.pi) := by ring
    conv_lhs => rw [hθ]
    exact radonSinogram_add_int_mul_two_pi f t (θ - (k : ℝ) * (2 * Real.pi)) k

/-- Antipodal symmetry of `radonSinogram`:
$Rf(-t, \theta + \pi) = Rf(t, \theta)$. -/
theorem radonSinogram_neg_add_pi (f : ℝ × ℝ → ℝ) (t θ : ℝ) :
    radonSinogram f (-t) (θ + Real.pi) = radonSinogram f t θ := by
  rw [radonSinogram_eq_planarRadonTransform, radonSinogram_eq_planarRadonTransform]
  exact planarRadonTransform_add_pi_neg f θ t

end RadonSinogram

section RotoTranslatedSinogram

/-- First local coordinate $\hat{x} = (x - x_0)\cos\varphi + (y - y_0)\sin\varphi$ in the planar
frame centered at $(x_0, y_0)$ and rotated counterclockwise by angle $\varphi$. -/
noncomputable def rotoTranslatedX (x₀ y₀ φ : ℝ) (xy : ℝ × ℝ) : ℝ :=
  (xy.1 - x₀) * Real.cos φ + (xy.2 - y₀) * Real.sin φ

/-- Function-level unfolding of `Papers.arxiv_2302_06283.rotoTranslatedX`. -/
lemma rotoTranslatedX_def (x₀ y₀ φ : ℝ) :
    rotoTranslatedX x₀ y₀ φ =
      fun xy : ℝ × ℝ ↦ (xy.1 - x₀) * Real.cos φ + (xy.2 - y₀) * Real.sin φ := rfl

/-- Pointwise evaluation of `Papers.arxiv_2302_06283.rotoTranslatedX`. -/
@[simp, grind =]
theorem rotoTranslatedX_apply (x₀ y₀ φ : ℝ) (xy : ℝ × ℝ) :
    rotoTranslatedX x₀ y₀ φ xy = (xy.1 - x₀) * Real.cos φ + (xy.2 - y₀) * Real.sin φ := rfl

/-- Ordered-pair evaluation of `Papers.arxiv_2302_06283.rotoTranslatedX`. -/
theorem rotoTranslatedX_mk (x₀ y₀ φ x y : ℝ) :
    rotoTranslatedX x₀ y₀ φ (x, y) = (x - x₀) * Real.cos φ + (y - y₀) * Real.sin φ := rfl

/-- Second local coordinate $\hat{y} = (y - y_0)\cos\varphi - (x - x_0)\sin\varphi$ in the planar
frame centered at $(x_0, y_0)$ and rotated counterclockwise by angle $\varphi$. -/
noncomputable def rotoTranslatedY (x₀ y₀ φ : ℝ) (xy : ℝ × ℝ) : ℝ :=
  (xy.2 - y₀) * Real.cos φ - (xy.1 - x₀) * Real.sin φ

/-- Function-level unfolding of `Papers.arxiv_2302_06283.rotoTranslatedY`. -/
lemma rotoTranslatedY_def (x₀ y₀ φ : ℝ) :
    rotoTranslatedY x₀ y₀ φ =
      fun xy : ℝ × ℝ ↦ (xy.2 - y₀) * Real.cos φ - (xy.1 - x₀) * Real.sin φ := rfl

/-- Pointwise evaluation of `Papers.arxiv_2302_06283.rotoTranslatedY`. -/
@[simp, grind =]
theorem rotoTranslatedY_apply (x₀ y₀ φ : ℝ) (xy : ℝ × ℝ) :
    rotoTranslatedY x₀ y₀ φ xy = (xy.2 - y₀) * Real.cos φ - (xy.1 - x₀) * Real.sin φ := rfl

/-- Ordered-pair evaluation of `Papers.arxiv_2302_06283.rotoTranslatedY`. -/
theorem rotoTranslatedY_mk (x₀ y₀ φ x y : ℝ) :
    rotoTranslatedY x₀ y₀ φ (x, y) = (y - y₀) * Real.cos φ - (x - x₀) * Real.sin φ := rfl

/-- Relative sinogram angle $\hat{\theta} = \theta - \varphi$ in a frame rotated by $\varphi$. -/
def rotoTranslatedAngle (θ φ : ℝ) : ℝ := θ - φ

/-- Function-level unfolding of `Papers.arxiv_2302_06283.rotoTranslatedAngle`. -/
lemma rotoTranslatedAngle_def (θ : ℝ) :
    rotoTranslatedAngle θ = fun φ : ℝ ↦ θ - φ := rfl

/-- Pointwise evaluation of `Papers.arxiv_2302_06283.rotoTranslatedAngle`. -/
@[simp, grind =]
theorem rotoTranslatedAngle_apply (θ φ : ℝ) :
    rotoTranslatedAngle θ φ = θ - φ := rfl

/-- Shifted signed offset $\hat{t} = t - x_0\cos\theta - y_0\sin\theta$ of the sinogram line
$l_{t, \theta}$ relative to the frame center $(x_0, y_0)$. -/
noncomputable def rotoTranslatedOffset (x₀ y₀ t θ : ℝ) : ℝ :=
  t - x₀ * Real.cos θ - y₀ * Real.sin θ

/-- Function-level unfolding of `Papers.arxiv_2302_06283.rotoTranslatedOffset`. -/
lemma rotoTranslatedOffset_def (x₀ y₀ t : ℝ) :
    rotoTranslatedOffset x₀ y₀ t = fun θ : ℝ ↦ t - x₀ * Real.cos θ - y₀ * Real.sin θ := rfl

/-- Pointwise evaluation of `Papers.arxiv_2302_06283.rotoTranslatedOffset`. -/
@[simp, grind =]
theorem rotoTranslatedOffset_apply (x₀ y₀ t θ : ℝ) :
    rotoTranslatedOffset x₀ y₀ t θ = t - x₀ * Real.cos θ - y₀ * Real.sin θ := rfl

/-- The pair $(\hat{x}, \hat{y})$ of roto-translated coordinates agrees with
`MeasureTheory.planarRotoTranslate`. -/
theorem rotoTranslatedPair_eq_planarRotoTranslate (x₀ y₀ φ : ℝ) (xy : ℝ × ℝ) :
    (rotoTranslatedX x₀ y₀ φ xy, rotoTranslatedY x₀ y₀ φ xy) =
      planarRotoTranslate x₀ y₀ φ xy := rfl

/-- Action of the roto-translated coordinate map along `sinogramLinePoint`: evaluating
$(\hat{x}, \hat{y})$ at `sinogramLinePoint t θ s` yields the point at shifted parameter
$s + x_0\sin\theta - y_0\cos\theta$ on `sinogramLinePoint (rotoTranslatedOffset x₀ y₀ t θ)
(rotoTranslatedAngle θ φ)`. -/
theorem rotoTranslatedPair_sinogramLinePoint (x₀ y₀ φ t θ s : ℝ) :
    (rotoTranslatedX x₀ y₀ φ (sinogramLinePoint t θ s),
        rotoTranslatedY x₀ y₀ φ (sinogramLinePoint t θ s)) =
      sinogramLinePoint (rotoTranslatedOffset x₀ y₀ t θ) (rotoTranslatedAngle θ φ)
        (s + x₀ * Real.sin θ - y₀ * Real.cos θ) := by
  rw [rotoTranslatedPair_eq_planarRotoTranslate, sinogramLinePoint_eq_planarRadonLinePoint,
    planarRotoTranslate_planarRadonLinePoint, rotoTranslatedOffset_apply,
    rotoTranslatedAngle_apply, sinogramLinePoint_eq_planarRadonLinePoint]

/-- Sinogram line-integrability transfer under roto-translation: the restriction of
$xy \mapsto g(\hat{x}(xy), \hat{y}(xy))$ along $l_{t, \theta}$ is Lebesgue integrable if and only
if the restriction of $g$ along $l_{\hat{t}, \hat{\theta}}$ is Lebesgue integrable. -/
theorem integrable_sinogramLinePoint_rotoTranslated_iff
    (g : ℝ × ℝ → ℝ) (x₀ y₀ φ t θ : ℝ) :
    Integrable
        (fun s : ℝ ↦
          g (rotoTranslatedX x₀ y₀ φ (sinogramLinePoint t θ s),
            rotoTranslatedY x₀ y₀ φ (sinogramLinePoint t θ s)))
        volume ↔
      Integrable
        (fun s : ℝ ↦
          g (sinogramLinePoint (rotoTranslatedOffset x₀ y₀ t θ) (rotoTranslatedAngle θ φ) s))
        volume := by
  simp_rw [rotoTranslatedPair_eq_planarRotoTranslate, sinogramLinePoint_eq_planarRadonLinePoint,
    rotoTranslatedOffset_apply, rotoTranslatedAngle_apply]
  exact integrable_planarRadonLinePoint_comp_planarRotoTranslate_iff g x₀ y₀ φ θ t

/-- Roto-translation equivariance of `radonSinogram`: evaluating the sinogram of
$xy \mapsto g(\hat{x}(xy), \hat{y}(xy))$ at $(t, \theta)$ equals evaluating the sinogram of $g$ at
$(\hat{t}, \hat{\theta}) = (t - x_0\cos\theta - y_0\sin\theta,\; \theta - \varphi)$. -/
theorem radonSinogram_comp_rotoTranslated (g : ℝ × ℝ → ℝ) (x₀ y₀ φ t θ : ℝ) :
    radonSinogram (fun xy ↦ g (rotoTranslatedX x₀ y₀ φ xy, rotoTranslatedY x₀ y₀ φ xy)) t θ =
      radonSinogram g (rotoTranslatedOffset x₀ y₀ t θ) (rotoTranslatedAngle θ φ) := by
  simp_rw [rotoTranslatedPair_eq_planarRotoTranslate, radonSinogram_eq_planarRadonTransform,
    rotoTranslatedOffset_apply, rotoTranslatedAngle_apply]
  exact planarRadonTransform_comp_planarRotoTranslate g x₀ y₀ φ θ t

/-- Pure translation equivariance ($\varphi = 0$) of `radonSinogram`:
$R((x, y) \mapsto g(x - x_0, y - y_0))(t, \theta) =
Rg(t - x_0\cos\theta - y_0\sin\theta,\; \theta)$. -/
theorem radonSinogram_translate (g : ℝ × ℝ → ℝ) (x₀ y₀ t θ : ℝ) :
    radonSinogram (fun xy ↦ g (xy.1 - x₀, xy.2 - y₀)) t θ =
      radonSinogram g (rotoTranslatedOffset x₀ y₀ t θ) θ := by
  rw [radonSinogram_eq_planarRadonTransform, radonSinogram_eq_planarRadonTransform,
    rotoTranslatedOffset_apply]
  exact planarRadonTransform_translate g x₀ y₀ θ t

/-- Pure rotation equivariance ($x_0 = y_0 = 0$) of `radonSinogram`:
$R((x, y) \mapsto g(x\cos\varphi + y\sin\varphi,\; y\cos\varphi - x\sin\varphi))(t, \theta) =
Rg(t, \theta - \varphi)$. -/
theorem radonSinogram_rotate (g : ℝ × ℝ → ℝ) (φ t θ : ℝ) :
    radonSinogram
        (fun xy ↦ g (xy.1 * Real.cos φ + xy.2 * Real.sin φ,
          xy.2 * Real.cos φ - xy.1 * Real.sin φ)) t θ =
      radonSinogram g t (rotoTranslatedAngle θ φ) := by
  rw [radonSinogram_eq_planarRadonTransform, radonSinogram_eq_planarRadonTransform,
    rotoTranslatedAngle_apply]
  exact planarRadonTransform_rotate g φ θ t

end RotoTranslatedSinogram

section PhantomFiguresAndLinearity

/-- Constant-attenuation indicator function $\mathbf{1}_\Omega^\delta : \mathbb{R} \times \mathbb{R}
\to \mathbb{R}$ taking value $\delta$ on a planar figure $\Omega$ and $0$ outside $\Omega$. -/
noncomputable def figureAttenuation (Ω : Set (ℝ × ℝ)) (δ : ℝ) : ℝ × ℝ → ℝ :=
  Set.indicator Ω (fun _ ↦ δ)

/-- Definitional unfolding of `Papers.arxiv_2302_06283.figureAttenuation`. -/
lemma figureAttenuation_def (Ω : Set (ℝ × ℝ)) (δ : ℝ) :
    figureAttenuation Ω δ = Set.indicator Ω (fun _ ↦ δ) := rfl

/-- Inside the figure $\Omega$, `figureAttenuation Ω δ` evaluates to $\delta$. -/
@[simp, grind =]
theorem figureAttenuation_of_mem {Ω : Set (ℝ × ℝ)} (δ : ℝ) {xy : ℝ × ℝ} (h : xy ∈ Ω) :
    figureAttenuation Ω δ xy = δ :=
  Set.indicator_of_mem h (fun _ ↦ δ)

/-- Outside the figure $\Omega$, `figureAttenuation Ω δ` evaluates to $0$. -/
@[simp, grind =]
theorem figureAttenuation_of_notMem {Ω : Set (ℝ × ℝ)} (δ : ℝ) {xy : ℝ × ℝ} (h : xy ∉ Ω) :
    figureAttenuation Ω δ xy = 0 :=
  Set.indicator_of_notMem h (fun _ ↦ δ)

/-- A figure with zero attenuation coefficient induces the identically zero function. -/
@[simp, grind =]
theorem figureAttenuation_zero (Ω : Set (ℝ × ℝ)) :
    figureAttenuation Ω 0 = 0 := by
  ext xy
  by_cases h : xy ∈ Ω <;> simp [h]

/-- The empty figure induces the identically zero attenuation function. -/
@[simp, grind =]
theorem figureAttenuation_empty (δ : ℝ) :
    figureAttenuation ∅ δ = 0 := by
  rw [figureAttenuation_def]
  exact Set.indicator_empty (fun _ ↦ δ)

/-- Precomposition of `figureAttenuation Ω δ` with $(\hat{x}, \hat{y})$ equals the figure
attenuation on the roto-translated preimage $\{xy \mid (\hat{x}(xy), \hat{y}(xy)) \in \Omega\}$. -/
theorem figureAttenuation_rotoTranslated (Ω : Set (ℝ × ℝ)) (δ x₀ y₀ φ : ℝ) (xy : ℝ × ℝ) :
    figureAttenuation {pq | (rotoTranslatedX x₀ y₀ φ pq, rotoTranslatedY x₀ y₀ φ pq) ∈ Ω} δ xy =
      figureAttenuation Ω δ (rotoTranslatedX x₀ y₀ φ xy, rotoTranslatedY x₀ y₀ φ xy) := rfl

/-- Roto-translation equivariance of `radonSinogram` for a planar figure defined in local
$(\hat{x}, \hat{y})$ coordinates. -/
theorem radonSinogram_figureAttenuation_rotoTranslated
    (Ω : Set (ℝ × ℝ)) (δ x₀ y₀ φ t θ : ℝ) :
    radonSinogram
        (figureAttenuation {xy | (rotoTranslatedX x₀ y₀ φ xy, rotoTranslatedY x₀ y₀ φ xy) ∈ Ω} δ)
        t θ =
      radonSinogram (figureAttenuation Ω δ)
        (rotoTranslatedOffset x₀ y₀ t θ) (rotoTranslatedAngle θ φ) :=
  radonSinogram_comp_rotoTranslated (figureAttenuation Ω δ) x₀ y₀ φ t θ

/-- Line integrability of `figureAttenuation Ω δ` along $l_{t, \theta}$ when the line intersection
parameter set $\{s \in \mathbb{R} \mid \mathrm{sinogramLinePoint}\;t\;\theta\;s \in \Omega\}$ is a
closed chord interval $[s_1, s_2]$. -/
theorem integrable_sinogramLinePoint_figureAttenuation_of_preimage_eq_Icc
    {Ω : Set (ℝ × ℝ)} (δ : ℝ) {t θ s₁ s₂ : ℝ}
    (hpre : {s : ℝ | sinogramLinePoint t θ s ∈ Ω} = Set.Icc s₁ s₂) :
    Integrable (fun s : ℝ ↦ figureAttenuation Ω δ (sinogramLinePoint t θ s)) volume :=
  integrable_planarRadonLinePoint_indicator_of_preimage_eq_Icc δ hpre

/-- Exact sinogram evaluation $R(\mathbf{1}_\Omega^\delta)(t, \theta) = \delta(s_2 - s_1)$ when the
line intersection $\{s \mid \mathrm{sinogramLinePoint}\;t\;\theta\;s \in \Omega\}$ equals
$[s_1, s_2]$ with $s_1 \le s_2$. -/
theorem radonSinogram_figureAttenuation_of_preimage_eq_Icc
    {Ω : Set (ℝ × ℝ)} (δ : ℝ) {t θ s₁ s₂ : ℝ}
    (hpre : {s : ℝ | sinogramLinePoint t θ s ∈ Ω} = Set.Icc s₁ s₂) (hs : s₁ ≤ s₂) :
    radonSinogram (figureAttenuation Ω δ) t θ = δ * (s₂ - s₁) :=
  planarRadonTransform_indicator_of_preimage_eq_Icc δ hpre hs

/-- Euclidean entry/exit chord-distance form of
`radonSinogram_figureAttenuation_of_preimage_eq_Icc` when $s_1 \le s_2$. -/
theorem radonSinogram_figureAttenuation_of_preimage_eq_Icc_dist
    {Ω : Set (ℝ × ℝ)} (δ : ℝ) {t θ s₁ s₂ : ℝ}
    (hpre : {s : ℝ | sinogramLinePoint t θ s ∈ Ω} = Set.Icc s₁ s₂) (hs : s₁ ≤ s₂) :
    radonSinogram (figureAttenuation Ω δ) t θ =
      δ * dist (planarEuclideanEquiv (sinogramLinePoint t θ s₂))
        (planarEuclideanEquiv (sinogramLinePoint t θ s₁)) :=
  planarRadonTransform_indicator_of_preimage_eq_Icc_dist δ hpre hs

/-- Line integrability of `figureAttenuation Ω δ` along $l_{t, \theta}$ when the line intersection
parameter set $\{s \in \mathbb{R} \mid \mathrm{sinogramLinePoint}\;t\;\theta\;s \in \Omega\}$ is an
open chord interval $(s_1, s_2)$. -/
theorem integrable_sinogramLinePoint_figureAttenuation_of_preimage_eq_Ioo
    {Ω : Set (ℝ × ℝ)} (δ : ℝ) {t θ s₁ s₂ : ℝ}
    (hpre : {s : ℝ | sinogramLinePoint t θ s ∈ Ω} = Set.Ioo s₁ s₂) :
    Integrable (fun s : ℝ ↦ figureAttenuation Ω δ (sinogramLinePoint t θ s)) volume :=
  integrable_planarRadonLinePoint_indicator_of_preimage_eq_Ioo δ hpre

/-- Exact sinogram evaluation $R(\mathbf{1}_\Omega^\delta)(t, \theta) = \delta(s_2 - s_1)$ when the
line intersection $\{s \mid \mathrm{sinogramLinePoint}\;t\;\theta\;s \in \Omega\}$ equals
$(s_1, s_2)$ with $s_1 \le s_2$. -/
theorem radonSinogram_figureAttenuation_of_preimage_eq_Ioo
    {Ω : Set (ℝ × ℝ)} (δ : ℝ) {t θ s₁ s₂ : ℝ}
    (hpre : {s : ℝ | sinogramLinePoint t θ s ∈ Ω} = Set.Ioo s₁ s₂) (hs : s₁ ≤ s₂) :
    radonSinogram (figureAttenuation Ω δ) t θ = δ * (s₂ - s₁) :=
  planarRadonTransform_indicator_of_preimage_eq_Ioo δ hpre hs

/-- Euclidean entry/exit chord-distance form of
`radonSinogram_figureAttenuation_of_preimage_eq_Ioo` when $s_1 \le s_2$. -/
theorem radonSinogram_figureAttenuation_of_preimage_eq_Ioo_dist
    {Ω : Set (ℝ × ℝ)} (δ : ℝ) {t θ s₁ s₂ : ℝ}
    (hpre : {s : ℝ | sinogramLinePoint t θ s ∈ Ω} = Set.Ioo s₁ s₂) (hs : s₁ ≤ s₂) :
    radonSinogram (figureAttenuation Ω δ) t θ =
      δ * dist (planarEuclideanEquiv (sinogramLinePoint t θ s₂))
        (planarEuclideanEquiv (sinogramLinePoint t θ s₁)) :=
  planarRadonTransform_indicator_of_preimage_eq_Ioo_dist δ hpre hs

/-- Line integrability of `figureAttenuation Ω δ` along $l_{t, \theta}$ when $l_{t, \theta}$ misses
$\Omega$. -/
theorem integrable_sinogramLinePoint_figureAttenuation_of_preimage_eq_empty
    {Ω : Set (ℝ × ℝ)} (δ : ℝ) {t θ : ℝ}
    (hpre : {s : ℝ | sinogramLinePoint t θ s ∈ Ω} = ∅) :
    Integrable (fun s : ℝ ↦ figureAttenuation Ω δ (sinogramLinePoint t θ s)) volume :=
  integrable_planarRadonLinePoint_indicator_of_preimage_eq_empty δ hpre

/-- Vanishing sinogram evaluation $R(\mathbf{1}_\Omega^\delta)(t, \theta) = 0$ when $l_{t, \theta}$
misses $\Omega$. -/
theorem radonSinogram_figureAttenuation_of_preimage_eq_empty
    {Ω : Set (ℝ × ℝ)} (δ : ℝ) {t θ : ℝ}
    (hpre : {s : ℝ | sinogramLinePoint t θ s ∈ Ω} = ∅) :
    radonSinogram (figureAttenuation Ω δ) t θ = 0 :=
  planarRadonTransform_indicator_of_preimage_eq_empty δ hpre

/-- Overlap additivity: at any point $xy \in \Omega_1 \cap \Omega_2$ where two planar figures
overlap, the combined phantom attenuation equals $\delta_1 + \delta_2$. -/
theorem figureAttenuation_add_of_mem_inter {Ω₁ Ω₂ : Set (ℝ × ℝ)} (δ₁ δ₂ : ℝ) {xy : ℝ × ℝ}
    (h : xy ∈ Ω₁ ∩ Ω₂) :
    (figureAttenuation Ω₁ δ₁ + figureAttenuation Ω₂ δ₂) xy = δ₁ + δ₂ := by
  simp only [Pi.add_apply, figureAttenuation_of_mem δ₁ h.1, figureAttenuation_of_mem δ₂ h.2]

/-- On $\Omega_1 \setminus \Omega_2$, the sum of two figure attenuations evaluates to $\delta_1$. -/
theorem figureAttenuation_add_of_mem_diff_left {Ω₁ Ω₂ : Set (ℝ × ℝ)} (δ₁ δ₂ : ℝ) {xy : ℝ × ℝ}
    (h : xy ∈ Ω₁ \ Ω₂) :
    (figureAttenuation Ω₁ δ₁ + figureAttenuation Ω₂ δ₂) xy = δ₁ := by
  simp only [Pi.add_apply, figureAttenuation_of_mem δ₁ h.1, figureAttenuation_of_notMem δ₂ h.2,
    add_zero]

/-- On $\Omega_2 \setminus \Omega_1$, the sum of two figure attenuations evaluates to $\delta_2$. -/
theorem figureAttenuation_add_of_mem_diff_right {Ω₁ Ω₂ : Set (ℝ × ℝ)} (δ₁ δ₂ : ℝ) {xy : ℝ × ℝ}
    (h : xy ∈ Ω₂ \ Ω₁) :
    (figureAttenuation Ω₁ δ₁ + figureAttenuation Ω₂ δ₂) xy = δ₂ := by
  simp only [Pi.add_apply, figureAttenuation_of_notMem δ₁ h.2, figureAttenuation_of_mem δ₂ h.1,
    zero_add]

/-- Outside $\Omega_1 \cup \Omega_2$, the sum of two figure attenuations vanishes. -/
theorem figureAttenuation_add_of_notMem_union {Ω₁ Ω₂ : Set (ℝ × ℝ)} (δ₁ δ₂ : ℝ) {xy : ℝ × ℝ}
    (h : xy ∉ Ω₁ ∪ Ω₂) :
    (figureAttenuation Ω₁ δ₁ + figureAttenuation Ω₂ δ₂) xy = 0 := by
  have h₁ : xy ∉ Ω₁ := fun hm ↦ h (Set.mem_union_left Ω₂ hm)
  have h₂ : xy ∉ Ω₂ := fun hm ↦ h (Set.mem_union_right Ω₁ hm)
  simp only [Pi.add_apply, figureAttenuation_of_notMem δ₁ h₁, figureAttenuation_of_notMem δ₂ h₂,
    add_zero]

/-- Pointwise overlap sum for a finite `Finset` family of planar figures: at any point $xy$, the
combined phantom attenuation equals the sum of $\delta_i$ over all figures $\Omega_i$ ($i \in s$)
containing $xy$. -/
theorem figureAttenuation_finset_sum_apply {ι : Type*} (s : Finset ι) (Ω : ι → Set (ℝ × ℝ))
    (δ : ι → ℝ) (xy : ℝ × ℝ) [DecidablePred fun i ↦ xy ∈ Ω i] :
    (∑ i ∈ s, figureAttenuation (Ω i) (δ i)) xy = ∑ i ∈ s with xy ∈ Ω i, δ i := by
  rw [Finset.sum_apply]
  simp_rw [figureAttenuation_def]
  exact Finset.sum_indicator_eq_sum_filter s (fun i _ ↦ δ i) Ω (fun _ ↦ xy)

/-- `radonSinogram` maps the identically zero attenuation function to $0$. -/
theorem radonSinogram_zero (t θ : ℝ) :
    radonSinogram (fun _ ↦ 0) t θ = 0 := by
  rw [radonSinogram_eq_planarRadonTransform]
  exact planarRadonTransform_zero θ t

/-- Line integrability along $l_{t, \theta}$ is preserved under scalar multiplication. -/
theorem integrable_sinogramLinePoint_const_mul (c : ℝ) {f : ℝ × ℝ → ℝ} (t θ : ℝ)
    (hf : Integrable (fun s : ℝ ↦ f (sinogramLinePoint t θ s)) volume) :
    Integrable (fun s : ℝ ↦ c * f (sinogramLinePoint t θ s)) volume :=
  integrable_planarRadonLinePoint_const_mul c θ t hf

/-- Scalar homogeneity of `radonSinogram`: $R(c \cdot f)(t, \theta) = c \, Rf(t, \theta)$. -/
theorem radonSinogram_const_mul (c : ℝ) (f : ℝ × ℝ → ℝ) (t θ : ℝ) :
    radonSinogram (fun xy ↦ c * f xy) t θ = c * radonSinogram f t θ := by
  rw [radonSinogram_eq_planarRadonTransform, radonSinogram_eq_planarRadonTransform]
  exact planarRadonTransform_const_mul c f θ t

/-- Line integrability along $l_{t, \theta}$ is preserved under negation. -/
theorem integrable_sinogramLinePoint_neg {f : ℝ × ℝ → ℝ} (t θ : ℝ)
    (hf : Integrable (fun s : ℝ ↦ f (sinogramLinePoint t θ s)) volume) :
    Integrable (fun s : ℝ ↦ -f (sinogramLinePoint t θ s)) volume :=
  integrable_planarRadonLinePoint_neg θ t hf

/-- Compatibility of `radonSinogram` with negation: $R(-f)(t, \theta) = -Rf(t, \theta)$. -/
theorem radonSinogram_neg (f : ℝ × ℝ → ℝ) (t θ : ℝ) :
    radonSinogram (fun xy ↦ -f xy) t θ = -radonSinogram f t θ := by
  rw [radonSinogram_eq_planarRadonTransform, radonSinogram_eq_planarRadonTransform]
  exact planarRadonTransform_neg f θ t

/-- Additivity of `radonSinogram` for line-integrable attenuation functions:
$R(f_1 + f_2)(t, \theta) = Rf_1(t, \theta) + Rf_2(t, \theta)$. -/
theorem radonSinogram_add {f₁ f₂ : ℝ × ℝ → ℝ} (t θ : ℝ)
    (hf₁ : Integrable (fun s : ℝ ↦ f₁ (sinogramLinePoint t θ s)) volume)
    (hf₂ : Integrable (fun s : ℝ ↦ f₂ (sinogramLinePoint t θ s)) volume) :
    radonSinogram (f₁ + f₂) t θ = radonSinogram f₁ t θ + radonSinogram f₂ t θ :=
  planarRadonTransform_add θ t hf₁ hf₂

/-- Subtraction preservation of `radonSinogram` for line-integrable attenuation functions:
$R(f_1 - f_2)(t, \theta) = Rf_1(t, \theta) - Rf_2(t, \theta)$. -/
theorem radonSinogram_sub {f₁ f₂ : ℝ × ℝ → ℝ} (t θ : ℝ)
    (hf₁ : Integrable (fun s : ℝ ↦ f₁ (sinogramLinePoint t θ s)) volume)
    (hf₂ : Integrable (fun s : ℝ ↦ f₂ (sinogramLinePoint t θ s)) volume) :
    radonSinogram (f₁ - f₂) t θ = radonSinogram f₁ t θ - radonSinogram f₂ t θ :=
  planarRadonTransform_sub θ t hf₁ hf₂

/-- Line integrability along $l_{t, \theta}$ is preserved under finite `Finset` sums. -/
theorem integrable_sinogramLinePoint_finset_sum {ι : Type*} (s : Finset ι)
    {F : ι → ℝ × ℝ → ℝ} (t θ : ℝ)
    (hF : ∀ i ∈ s, Integrable (fun u : ℝ ↦ F i (sinogramLinePoint t θ u)) volume) :
    Integrable (fun u : ℝ ↦ ∑ i ∈ s, F i (sinogramLinePoint t θ u)) volume :=
  integrable_planarRadonLinePoint_finset_sum s θ t hF

/-- Pointwise `Finset`-sum linearity of `radonSinogram` for line-integrable summands. -/
theorem radonSinogram_fun_finset_sum {ι : Type*} (s : Finset ι)
    {F : ι → ℝ × ℝ → ℝ} (t θ : ℝ)
    (hF : ∀ i ∈ s, Integrable (fun u : ℝ ↦ F i (sinogramLinePoint t θ u)) volume) :
    radonSinogram (fun xy ↦ ∑ i ∈ s, F i xy) t θ = ∑ i ∈ s, radonSinogram (F i) t θ :=
  planarRadonTransform_finset_sum s θ t hF

/-- Finite `Finset`-sum linearity of `radonSinogram` on function-space sums $\sum_{i \in s} F_i$. -/
theorem radonSinogram_finset_sum {ι : Type*} (s : Finset ι)
    {F : ι → ℝ × ℝ → ℝ} (t θ : ℝ)
    (hF : ∀ i ∈ s, Integrable (fun u : ℝ ↦ F i (sinogramLinePoint t θ u)) volume) :
    radonSinogram (∑ i ∈ s, F i) t θ = ∑ i ∈ s, radonSinogram (F i) t θ := by
  have hfun : (∑ i ∈ s, F i) = fun xy : ℝ × ℝ ↦ ∑ i ∈ s, F i xy := by
    ext xy
    exact Finset.sum_apply xy s F
  rw [hfun]
  exact radonSinogram_fun_finset_sum s t θ hF

/-- Line integrability along $l_{t, \theta}$ is preserved under finite `List` sums. -/
theorem integrable_sinogramLinePoint_list_sum (L : List (ℝ × ℝ → ℝ)) (t θ : ℝ)
    (hL : ∀ f ∈ L, Integrable (fun s : ℝ ↦ f (sinogramLinePoint t θ s)) volume) :
    Integrable (fun s : ℝ ↦ L.sum (sinogramLinePoint t θ s)) volume :=
  integrable_planarRadonLinePoint_list_sum L θ t hL

/-- Finite `List`-sum linearity of `radonSinogram` for line-integrable summands. -/
theorem radonSinogram_list_sum (L : List (ℝ × ℝ → ℝ)) (t θ : ℝ)
    (hL : ∀ f ∈ L, Integrable (fun s : ℝ ↦ f (sinogramLinePoint t θ s)) volume) :
    radonSinogram L.sum t θ = (L.map (fun f ↦ radonSinogram f t θ)).sum :=
  planarRadonTransform_list_sum L θ t hL

/-- Line integrability along $l_{t, \theta}$ for a mapped `List` sum
$(x, y) \mapsto \sum_{a \in L} F_a(x, y)$. -/
theorem integrable_sinogramLinePoint_list_map_sum {ι : Type*} (L : List ι)
    (F : ι → ℝ × ℝ → ℝ) (t θ : ℝ)
    (hL : ∀ i ∈ L, Integrable (fun s : ℝ ↦ F i (sinogramLinePoint t θ s)) volume) :
    Integrable (fun s : ℝ ↦ (L.map (fun i ↦ F i (sinogramLinePoint t θ s))).sum) volume :=
  integrable_planarRadonLinePoint_list_map_sum L F θ t hL

/-- Mapped `List`-sum linearity of `radonSinogram` for line-integrable summands. -/
theorem radonSinogram_list_map_sum {ι : Type*} (L : List ι)
    (F : ι → ℝ × ℝ → ℝ) (t θ : ℝ)
    (hL : ∀ i ∈ L, Integrable (fun s : ℝ ↦ F i (sinogramLinePoint t θ s)) volume) :
    radonSinogram (fun xy ↦ (L.map (fun i ↦ F i xy)).sum) t θ =
      (L.map (fun i ↦ radonSinogram (F i) t θ)).sum :=
  planarRadonTransform_list_map_sum L F θ t hL

end PhantomFiguresAndLinearity

end Papers.arxiv_2302_06283
