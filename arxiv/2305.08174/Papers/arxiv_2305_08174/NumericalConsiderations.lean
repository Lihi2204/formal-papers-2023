module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yesom Park, Chang hoon Song, Jooyoung Hahn,
   Myungjoo Kang, "ReSDF: Redistancing Implicit Surfaces using Neural Networks",
   arXiv:2305.08174 (v1), https://arxiv.org/abs/2305.08174v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Papers.arxiv_2305_08174.Defs

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Order.OrderClosed
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Numerical Considerations and Exact Analytical SDF Benchmarks

This module formalizes Section 3.3 (Numerical Considerations) and the analytical benchmark
interfaces of Section 4 (Examples 1 and 5) in Park, Song, Hahn, and Kang, *ReSDF: Redistancing
Implicit Surfaces using Neural Networks* (`arXiv:2305.08174v1`):

1. **Level-set normalization** (`main.tex:370-374`): geometric-mean rescaling
   `normalizedLevelSet` by `levelSetScale`, preserving signs, the zero level set, and the signed
   distance function while balancing $\sup_\Omega \phi_{\mathrm{norm}} \cdot \sup_\Omega
   (-\phi_{\mathrm{norm}}) = 1$.
2. **Smooth approximation $ABS_\infty$** (`main.tex:374-382`): threshold `absSmoothThreshold` where
   $\mathcal{S}'(x_0) = \frac{3}{5}\mathcal{S}'(0)$, quadratic coefficient `absSmoothAlpha`
   enforcing $(\mathcal{S} \cdot (\alpha x^2))'(x_0) = 1$, continuity shift `absSmoothShift`, and
   the even, continuous, positive-off-zero function `absSmooth` differentiable with derivative `0`
   at the origin.
3. **LeakyReLU and weight-clipped MLP Lipschitz bounds** (`main.tex:383-395`): `1`-Lipschitz
   regularity and sharpness of `leakyReLU`, entrywise affine Lipschitz bounds, general
   `IsWeightClipped` realization bounds on `TauCeti.Neuromanifold.MLPSpec`, and specialization to
   `augmentedScalarOutput` and `augmentedVectorOutput` on `EuclideanSpace ℝ (Fin n)`.
4. **Exact analytical SDF benchmarks** (`main.tex:440-494`): exact distance `infDist_sphere_zero_eq`
   to centered Euclidean spheres, exact SDF recovery for the 2D stiff exponential and oscillatory
   circle benchmarks (`eq:cone`, `eq:circ_phi_exp`, `eq:circ_phi_oscill`) and the 3D sphere
   benchmark (`eq:3d_sphere`), plus intended-domain non-vacuity witnesses.

## Main declarations

- `levelSetScale`, `normalizedLevelSet`, `levelSetScale_pos`, `sign_normalizedLevelSet`,
  `zeroLevelSet_normalizedLevelSet`, `signedDistance_normalizedLevelSet`,
  `sSup_mul_sSup_neg_normalizedLevelSet`: level-set normalization and geometric-mean balance.
- `absSmoothThreshold`, `absSmoothAlpha`, `absSmoothShift`, `absSmooth`,
  `deriv_smoothedSign_absSmoothThreshold`, `deriv_smoothedSign_mul_quad_at_threshold`,
  `continuous_absSmooth`, `hasDerivAt_absSmooth_zero`: smooth $ABS_\infty$ approximation.
- `leakyReLU`, `defaultLeakySlope`, `defaultClipBound`, `lipschitzWith_one_leakyReLU`,
  `IsWeightClipped`, `lipschitzWith_affine_of_entry_bound`, `lipschitzWith_realize_of_weightClip`,
  `lipschitzWith_augmentedScalarOutput_of_weightClip`,
  `lipschitzWith_augmentedVectorOutput_of_weightClip`,
  `exists_lipschitzWith_augmentedScalarOutput_leakyReLU`,
  `exists_lipschitzWith_augmentedVectorOutput_leakyReLU`: LeakyReLU and weight-clipped MLP bounds.
- `infDist_sphere_zero_eq`, `circleExactSDF`, `circleLevelSetExp`, `circleLevelSetOscill`,
  `sphereLevelSet3D`, `signedDistance_circleLevelSetExp`, `signedDistance_circleLevelSetOscill`,
  `signedDistance_sphereLevelSet3D`: exact SDF benchmarks.

## Source correspondence

Compiled source: `main.tex` (`arXiv:2305.08174v1`):

- Section 3.3 (`main.tex:369-395`): normalization (`370-374`), $ABS_\infty$ (`374-382`),
  LeakyReLU (`383-387`), and weight-clipped MLP Lipschitz control (`394`).
- Section 4 (`main.tex:440-494`): `\label{eq:cone}`, and `\label{eq:3d_sphere}`.

## Formalization Notes

None in the results of this module; see `README.md#formalization-notes` for discrepancies in
other sections.
-/

public section

open Filter Metric Set
open scoped NNReal

namespace Papers.arxiv_2305_08174

/-! ### Part 1: Level-Set Normalization (`main.tex:370-374`) -/

section Normalization

variable {E : Type*}

/-- Geometric-mean scale factor $\sqrt{\sup_\Omega(\phi) \sup_\Omega(-\phi)}$ used to normalize a
level-set function $\phi$ on $\Omega$ (`main.tex:372`). -/
noncomputable def levelSetScale (Ω : Set E) (φ : E → ℝ) : ℝ :=
  Real.sqrt (sSup (φ '' Ω) * sSup ((fun x ↦ -φ x) '' Ω))

lemma levelSetScale_def (Ω : Set E) (φ : E → ℝ) :
    levelSetScale Ω φ = Real.sqrt (sSup (φ '' Ω) * sSup ((fun x ↦ -φ x) '' Ω)) := by rfl

/-- Normalized level-set function
$\phi_{\mathrm{normalized}}(x) = \phi(x) / \sqrt{\sup_\Omega(\phi)\sup_\Omega(-\phi)}$
(`main.tex:372`). -/
noncomputable def normalizedLevelSet (Ω : Set E) (φ : E → ℝ) (x : E) : ℝ :=
  φ x / levelSetScale Ω φ

lemma normalizedLevelSet_def (Ω : Set E) (φ : E → ℝ) :
    normalizedLevelSet Ω φ = fun x ↦ φ x / levelSetScale Ω φ := by rfl

lemma normalizedLevelSet_apply (Ω : Set E) (φ : E → ℝ) (x : E) :
    normalizedLevelSet Ω φ x = φ x / levelSetScale Ω φ := by rfl

private lemma sSup_pos_of_exists_pos {Ω : Set E} {φ : E → ℝ} (hbdd : BddAbove (φ '' Ω))
    (hex : ∃ x ∈ Ω, 0 < φ x) : 0 < sSup (φ '' Ω) := by
  obtain ⟨x, hxΩ, hx⟩ := hex
  exact lt_of_lt_of_le hx (le_csSup hbdd ⟨x, hxΩ, rfl⟩)

private lemma sSup_neg_pos_of_exists_neg {Ω : Set E} {φ : E → ℝ}
    (hbdd : BddAbove ((fun x ↦ -φ x) '' Ω)) (hex : ∃ x ∈ Ω, φ x < 0) :
    0 < sSup ((fun x ↦ -φ x) '' Ω) := by
  obtain ⟨x, hxΩ, hx⟩ := hex
  exact lt_of_lt_of_le (neg_pos.mpr hx) (le_csSup hbdd ⟨x, hxΩ, rfl⟩)

private lemma sSup_div_image {S : Set ℝ} (hne : S.Nonempty) (hbdd : BddAbove S) {c : ℝ}
    (hc : 0 < c) :
    sSup ((fun y ↦ y / c) '' S) = sSup S / c := by
  have hbdd' : BddAbove ((fun y ↦ y / c) '' S) := by
    obtain ⟨M, hM⟩ := hbdd
    refine ⟨M / c, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact div_le_div_of_nonneg_right (hM hy) hc.le
  refine le_antisymm ?_ ?_
  · refine csSup_le (hne.image _) ?_
    rintro _ ⟨y, hy, rfl⟩
    exact div_le_div_of_nonneg_right (le_csSup hbdd hy) hc.le
  · rw [div_le_iff₀ hc]
    refine csSup_le hne fun y hy ↦ ?_
    exact (div_le_iff₀ hc).mp (le_csSup hbdd' ⟨y, hy, rfl⟩)

/-- Whenever $\phi$ is bounded above and below on $\Omega$ and changes sign on $\Omega$, the
normalization scale $\sqrt{\sup_\Omega(\phi)\sup_\Omega(-\phi)}$ is strictly positive. -/
theorem levelSetScale_pos {Ω : Set E} {φ : E → ℝ} (hpos_bdd : BddAbove (φ '' Ω))
    (hneg_bdd : BddAbove ((fun x ↦ -φ x) '' Ω)) (hpos_ex : ∃ x ∈ Ω, 0 < φ x)
    (hneg_ex : ∃ x ∈ Ω, φ x < 0) :
    0 < levelSetScale Ω φ := by
  rw [levelSetScale_def]
  exact Real.sqrt_pos.mpr
    (mul_pos (sSup_pos_of_exists_pos hpos_bdd hpos_ex)
      (sSup_neg_pos_of_exists_neg hneg_bdd hneg_ex))

/-- Level-set normalization preserves the sign of $\phi$ pointwise. -/
theorem sign_normalizedLevelSet {Ω : Set E} {φ : E → ℝ} (hpos_bdd : BddAbove (φ '' Ω))
    (hneg_bdd : BddAbove ((fun x ↦ -φ x) '' Ω)) (hpos_ex : ∃ x ∈ Ω, 0 < φ x)
    (hneg_ex : ∃ x ∈ Ω, φ x < 0) (x : E) :
    Real.sign (normalizedLevelSet Ω φ x) = Real.sign (φ x) := by
  have hc : 0 < levelSetScale Ω φ := levelSetScale_pos hpos_bdd hneg_bdd hpos_ex hneg_ex
  rw [normalizedLevelSet_apply]
  rcases lt_trichotomy (φ x) 0 with hlt | h0 | hgt
  · rw [Real.sign_of_neg (div_neg_of_neg_of_pos hlt hc), Real.sign_of_neg hlt]
  · simp [h0]
  · rw [Real.sign_of_pos (div_pos hgt hc), Real.sign_of_pos hgt]

/-- Level-set normalization preserves the zero level set on $\Omega$. -/
theorem zeroLevelSet_normalizedLevelSet {Ω : Set E} {φ : E → ℝ} (hpos_bdd : BddAbove (φ '' Ω))
    (hneg_bdd : BddAbove ((fun x ↦ -φ x) '' Ω)) (hpos_ex : ∃ x ∈ Ω, 0 < φ x)
    (hneg_ex : ∃ x ∈ Ω, φ x < 0) :
    zeroLevelSet Ω (normalizedLevelSet Ω φ) = zeroLevelSet Ω φ := by
  have hc : 0 < levelSetScale Ω φ := levelSetScale_pos hpos_bdd hneg_bdd hpos_ex hneg_ex
  ext x
  simp only [mem_zeroLevelSet_iff, normalizedLevelSet_apply, div_eq_zero_iff, hc.ne', or_false]

/-- Level-set normalization leaves the signed distance function to any interface $\Gamma$
unchanged. -/
theorem signedDistance_normalizedLevelSet [PseudoMetricSpace E] {Ω Γ : Set E} {φ : E → ℝ}
    (hpos_bdd : BddAbove (φ '' Ω)) (hneg_bdd : BddAbove ((fun x ↦ -φ x) '' Ω))
    (hpos_ex : ∃ x ∈ Ω, 0 < φ x) (hneg_ex : ∃ x ∈ Ω, φ x < 0) :
    signedDistance (normalizedLevelSet Ω φ) Γ = signedDistance φ Γ := by
  funext x
  rw [signedDistance_apply, signedDistance_apply,
    sign_normalizedLevelSet hpos_bdd hneg_bdd hpos_ex hneg_ex]

/-- Exact geometric-mean balance: the normalized level-set function satisfies
$\sup_\Omega(\phi_{\mathrm{normalized}}) \cdot \sup_\Omega(-\phi_{\mathrm{normalized}}) = 1$. -/
theorem sSup_mul_sSup_neg_normalizedLevelSet {Ω : Set E} {φ : E → ℝ}
    (hpos_bdd : BddAbove (φ '' Ω)) (hneg_bdd : BddAbove ((fun x ↦ -φ x) '' Ω))
    (hpos_ex : ∃ x ∈ Ω, 0 < φ x) (hneg_ex : ∃ x ∈ Ω, φ x < 0) :
    sSup ((normalizedLevelSet Ω φ) '' Ω) *
      sSup ((fun x ↦ -normalizedLevelSet Ω φ x) '' Ω) = 1 := by
  have hMpos : 0 < sSup (φ '' Ω) := sSup_pos_of_exists_pos hpos_bdd hpos_ex
  have hMneg : 0 < sSup ((fun x ↦ -φ x) '' Ω) := sSup_neg_pos_of_exists_neg hneg_bdd hneg_ex
  have hprod : 0 < sSup (φ '' Ω) * sSup ((fun x ↦ -φ x) '' Ω) := mul_pos hMpos hMneg
  have hc : 0 < levelSetScale Ω φ := levelSetScale_pos hpos_bdd hneg_bdd hpos_ex hneg_ex
  obtain ⟨x₀, hx₀Ω, _⟩ := hpos_ex
  have hne_pos : (φ '' Ω).Nonempty := ⟨φ x₀, x₀, hx₀Ω, rfl⟩
  have hne_neg : ((fun x ↦ -φ x) '' Ω).Nonempty := ⟨-φ x₀, x₀, hx₀Ω, rfl⟩
  have himg_pos : (normalizedLevelSet Ω φ) '' Ω =
      (fun y ↦ y / levelSetScale Ω φ) '' (φ '' Ω) := by
    ext y
    simp only [mem_image, normalizedLevelSet_apply]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨φ x, ⟨x, hx, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, rfl⟩
  have himg_neg : (fun x ↦ -normalizedLevelSet Ω φ x) '' Ω =
      (fun y ↦ y / levelSetScale Ω φ) '' ((fun x ↦ -φ x) '' Ω) := by
    ext y
    simp only [mem_image, normalizedLevelSet_apply]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨-φ x, ⟨x, hx, rfl⟩, by ring⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, by ring⟩
  rw [himg_pos, himg_neg, sSup_div_image hne_pos hpos_bdd hc, sSup_div_image hne_neg hneg_bdd hc]
  have hsq : levelSetScale Ω φ ^ 2 = sSup (φ '' Ω) * sSup ((fun x ↦ -φ x) '' Ω) := by
    rw [levelSetScale_def, Real.sq_sqrt hprod.le]
  calc
    sSup (φ '' Ω) / levelSetScale Ω φ *
        (sSup ((fun x ↦ -φ x) '' Ω) / levelSetScale Ω φ)
      = (sSup (φ '' Ω) * sSup ((fun x ↦ -φ x) '' Ω)) / levelSetScale Ω φ ^ 2 := by ring
    _ = (sSup (φ '' Ω) * sSup ((fun x ↦ -φ x) '' Ω)) /
        (sSup (φ '' Ω) * sSup ((fun x ↦ -φ x) '' Ω)) := by rw [hsq]
    _ = 1 := div_self hprod.ne'

end Normalization

/-! ### Part 2: Smooth Approximation $ABS_\infty$ (`main.tex:374-382`) -/

section SmoothAbs

/-- Positive threshold $x_0 = \mathrm{artanh}(\sqrt{2/5}) / \beta$ at which
$\mathcal{S}'(x_0) = \frac{3}{5}\max_x \mathcal{S}'(x)$ (`main.tex:375`). -/
noncomputable def absSmoothThreshold (β : ℝ) : ℝ :=
  Real.artanh (Real.sqrt (2 / 5)) / β

lemma absSmoothThreshold_def (β : ℝ) :
    absSmoothThreshold β = Real.artanh (Real.sqrt (2 / 5)) / β := by rfl

/-- Quadratic coefficient $\alpha$ chosen so that $(\mathcal{S}(x)\cdot \alpha x^2)'(x_0) = 1$
(`main.tex:377-382`). -/
noncomputable def absSmoothAlpha (γ β : ℝ) : ℝ :=
  (absSmoothThreshold β *
    (deriv (smoothedSign γ β) (absSmoothThreshold β) * absSmoothThreshold β +
      2 * smoothedSign γ β (absSmoothThreshold β)))⁻¹

lemma absSmoothAlpha_def (γ β : ℝ) :
    absSmoothAlpha γ β =
      (absSmoothThreshold β *
        (deriv (smoothedSign γ β) (absSmoothThreshold β) * absSmoothThreshold β +
          2 * smoothedSign γ β (absSmoothThreshold β)))⁻¹ := by rfl

/-- Continuity shift $q = \alpha x_0^2 - x_0$ matching the quadratic and linear branches of
$ABS_\infty$ at $|x| = x_0$ (`main.tex:379-382`). -/
noncomputable def absSmoothShift (γ β : ℝ) : ℝ :=
  absSmoothAlpha γ β * absSmoothThreshold β ^ 2 - absSmoothThreshold β

lemma absSmoothShift_def (γ β : ℝ) :
    absSmoothShift γ β = absSmoothAlpha γ β * absSmoothThreshold β ^ 2 - absSmoothThreshold β := by
  rfl

/-- Smooth approximation $ABS_\infty(x)$ to $|x|$ (`main.tex:377-380`). -/
noncomputable def absSmooth (γ β x : ℝ) : ℝ :=
  if |x| ≤ absSmoothThreshold β then absSmoothAlpha γ β * x ^ 2 else |x| + absSmoothShift γ β

lemma absSmooth_def (γ β : ℝ) :
    absSmooth γ β = fun x ↦
      if |x| ≤ absSmoothThreshold β then absSmoothAlpha γ β * x ^ 2
      else |x| + absSmoothShift γ β := by rfl

lemma absSmooth_apply (γ β x : ℝ) :
    absSmooth γ β x =
      if |x| ≤ absSmoothThreshold β then absSmoothAlpha γ β * x ^ 2
      else |x| + absSmoothShift γ β := by rfl

private lemma sqrt_two_fifths_mem_Ioo : Real.sqrt (2 / 5 : ℝ) ∈ Ioo 0 1 := by
  refine ⟨Real.sqrt_pos.mpr (by norm_num), ?_⟩
  rw [Real.sqrt_lt' one_pos]
  norm_num

/-- For $\beta > 0$, the switching threshold $x_0 = \mathrm{artanh}(\sqrt{2/5}) / \beta$ is
strictly positive. -/
theorem absSmoothThreshold_pos {β : ℝ} (hβ : 0 < β) : 0 < absSmoothThreshold β := by
  rw [absSmoothThreshold_def]
  exact div_pos (Real.artanh_pos sqrt_two_fifths_mem_Ioo) hβ

/-- Exact derivative-ratio condition $\mathcal{S}'(x_0) = \frac{3}{5}\mathcal{S}'(0)$
(`main.tex:375`; note $\mathcal{S}'(0) = \max_x \mathcal{S}'(x)$ for $\gamma, \beta \ge 0$ by
`deriv_smoothedSign_le_at_zero`). -/
theorem deriv_smoothedSign_absSmoothThreshold (γ : ℝ) {β : ℝ} (hβ : 0 < β) :
    deriv (smoothedSign γ β) (absSmoothThreshold β) = (3 / 5) * deriv (smoothedSign γ β) 0 := by
  have hmem : Real.sqrt (2 / 5 : ℝ) ∈ Ioo (-1) 1 :=
    ⟨by linarith [sqrt_two_fifths_mem_Ioo.1], sqrt_two_fifths_mem_Ioo.2⟩
  have hmul : β * absSmoothThreshold β = Real.artanh (Real.sqrt (2 / 5)) := by
    rw [absSmoothThreshold_def, mul_div_cancel₀ _ hβ.ne']
  have htanh : Real.tanh (β * absSmoothThreshold β) = Real.sqrt (2 / 5) := by
    rw [hmul, Real.tanh_artanh hmem]
  have hsech : 1 / Real.cosh (β * absSmoothThreshold β) ^ 2 = 3 / 5 := by
    rw [← Real.one_sub_tanh_sq, htanh, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [deriv_smoothedSign, deriv_smoothedSign, mul_zero, Real.cosh_zero, one_pow, div_one]
  calc
    γ * β / Real.cosh (β * absSmoothThreshold β) ^ 2
      = (γ * β) * (1 / Real.cosh (β * absSmoothThreshold β) ^ 2) := by ring
    _ = (γ * β) * (3 / 5) := by rw [hsech]
    _ = 3 / 5 * (γ * β) := by ring

private lemma absSmoothAlpha_denom_pos {γ β : ℝ} (hγ : 0 < γ) (hβ : 0 < β) :
    0 < absSmoothThreshold β *
      (deriv (smoothedSign γ β) (absSmoothThreshold β) * absSmoothThreshold β +
        2 * smoothedSign γ β (absSmoothThreshold β)) := by
  have hx₀ : 0 < absSmoothThreshold β := absSmoothThreshold_pos hβ
  have hd : 0 < deriv (smoothedSign γ β) (absSmoothThreshold β) := by
    rw [deriv_smoothedSign]
    exact div_pos (mul_pos hγ hβ) (sq_pos_of_pos (Real.cosh_pos _))
  have hS : 0 < smoothedSign γ β (absSmoothThreshold β) :=
    (smoothedSign_pos_iff hγ hβ).mpr hx₀
  exact mul_pos hx₀ (add_pos (mul_pos hd hx₀) (by linarith))

/-- For $\gamma > 0$ and $\beta > 0$, the quadratic coefficient $\alpha$ is strictly positive. -/
theorem absSmoothAlpha_pos {γ β : ℝ} (hγ : 0 < γ) (hβ : 0 < β) : 0 < absSmoothAlpha γ β := by
  rw [absSmoothAlpha_def]
  exact inv_pos.mpr (absSmoothAlpha_denom_pos hγ hβ)

/-- Exact slope-matching condition $(\mathcal{S}(x) \cdot \alpha x^2)'(x_0) = 1$ on the inner
quadratic branch (`main.tex:382`). -/
theorem deriv_smoothedSign_mul_quad_at_threshold {γ β : ℝ} (hγ : 0 < γ) (hβ : 0 < β) :
    HasDerivAt (fun x ↦ smoothedSign γ β x * (absSmoothAlpha γ β * x ^ 2)) 1
      (absSmoothThreshold β) := by
  set x₀ := absSmoothThreshold β
  set α := absSmoothAlpha γ β
  have hS : HasDerivAt (smoothedSign γ β) (deriv (smoothedSign γ β) x₀) x₀ := by
    rw [deriv_smoothedSign]
    exact hasDerivAt_smoothedSign γ β x₀
  have hq : HasDerivAt (fun x : ℝ ↦ α * x ^ 2) (α * (2 * x₀)) x₀ := by
    simpa [pow_one] using ((hasDerivAt_pow 2 x₀).const_mul α)
  have hprod := hS.mul hq
  have hdenom_ne :
      x₀ * (deriv (smoothedSign γ β) x₀ * x₀ + 2 * smoothedSign γ β x₀) ≠ 0 :=
    (absSmoothAlpha_denom_pos hγ hβ).ne'
  convert hprod using 1
  have hfac :
      deriv (smoothedSign γ β) x₀ * (α * x₀ ^ 2) + smoothedSign γ β x₀ * (α * (2 * x₀)) =
        α * (x₀ * (deriv (smoothedSign γ β) x₀ * x₀ + 2 * smoothedSign γ β x₀)) := by
    ring
  rw [hfac, show α = (x₀ * (deriv (smoothedSign γ β) x₀ * x₀ + 2 * smoothedSign γ β x₀))⁻¹ from
    absSmoothAlpha_def γ β, inv_mul_cancel₀ hdenom_ne]

/-- $ABS_\infty$ is an even function. -/
theorem absSmooth_even (γ β x : ℝ) : absSmooth γ β (-x) = absSmooth γ β x := by
  simp only [absSmooth_apply, abs_neg, neg_sq]

/-- For $\beta > 0$, $ABS_\infty(0) = 0$. -/
@[simp]
theorem absSmooth_zero (γ : ℝ) {β : ℝ} (hβ : 0 < β) : absSmooth γ β 0 = 0 := by
  have hx₀ : 0 ≤ absSmoothThreshold β := (absSmoothThreshold_pos hβ).le
  rw [absSmooth_apply]
  simp [hx₀]

/-- For $\gamma > 0$ and $\beta > 0$, $ABS_\infty(x) > 0$ for every $x \ne 0$. -/
theorem absSmooth_pos_of_ne_zero {γ β x : ℝ} (hγ : 0 < γ) (hβ : 0 < β) (hx : x ≠ 0) :
    0 < absSmooth γ β x := by
  have hα : 0 < absSmoothAlpha γ β := absSmoothAlpha_pos hγ hβ
  have hx₀ : 0 < absSmoothThreshold β := absSmoothThreshold_pos hβ
  rw [absSmooth_apply]
  split_ifs with hle
  · exact mul_pos hα (sq_pos_of_ne_zero hx)
  · have hgt : absSmoothThreshold β < |x| := lt_of_not_ge hle
    rw [absSmoothShift_def]
    have hq : 0 < absSmoothAlpha γ β * absSmoothThreshold β ^ 2 :=
      mul_pos hα (sq_pos_of_pos hx₀)
    linarith

/-- $ABS_\infty$ is continuous on $\mathbb{R}$ by construction of the shift $q$ (`main.tex:382`). -/
theorem continuous_absSmooth (γ β : ℝ) : Continuous (absSmooth γ β) := by
  rw [absSmooth_def]
  refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_abs continuous_const ?_
  intro x hx
  rw [absSmoothShift_def, ← sq_abs x, hx]
  ring

/-- For $\beta > 0$, $ABS_\infty$ is differentiable at $0$ with derivative $0$, removing the
non-differentiable kink of $|x|$ at the origin (`main.tex:374`). -/
theorem hasDerivAt_absSmooth_zero (γ : ℝ) {β : ℝ} (hβ : 0 < β) :
    HasDerivAt (absSmooth γ β) 0 0 := by
  have hx₀ : 0 < absSmoothThreshold β := absSmoothThreshold_pos hβ
  have hquad : HasDerivAt (fun x : ℝ ↦ absSmoothAlpha γ β * x ^ 2) 0 0 := by
    simpa using ((hasDerivAt_pow 2 (0 : ℝ)).const_mul (absSmoothAlpha γ β))
  refine hquad.congr_of_eventuallyEq ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hx₀] with x hx
  have hle : |x| ≤ absSmoothThreshold β := by
    have : |x| < absSmoothThreshold β := by simpa [Metric.mem_ball, Real.dist_eq] using hx
    exact this.le
  simp [absSmooth_apply, hle]

end SmoothAbs

/-! ### Part 3: LeakyReLU & Weight-Clipped MLP Lipschitz Bounds (`main.tex:383-395`) -/

section WeightClippedMLP

/-- Default negative slope $0.01$ used in ReSDF's LeakyReLU activation (`main.tex:385`). -/
noncomputable def defaultLeakySlope : ℝ := 1 / 100

lemma defaultLeakySlope_def : defaultLeakySlope = 1 / 100 := by rfl

/-- Default weight-clipping bound $M = 0.1$ used in ReSDF (`main.tex:394`). -/
noncomputable def defaultClipBound : ℝ := 1 / 10

lemma defaultClipBound_def : defaultClipBound = 1 / 10 := by rfl

/-- Leaky rectified linear unit $\mathrm{LeakyReLU}_a(x) = x$ for $x \ge 0$ and $ax$ for $x < 0$
(`main.tex:385`). -/
noncomputable def leakyReLU (a x : ℝ) : ℝ :=
  if 0 ≤ x then x else a * x

lemma leakyReLU_def (a : ℝ) : leakyReLU a = fun x ↦ if 0 ≤ x then x else a * x := by rfl

lemma leakyReLU_apply (a x : ℝ) : leakyReLU a x = if 0 ≤ x then x else a * x := by rfl

@[simp]
lemma leakyReLU_zero (a : ℝ) : leakyReLU a 0 = 0 := by
  simp [leakyReLU_apply]

lemma leakyReLU_of_nonneg {a x : ℝ} (hx : 0 ≤ x) : leakyReLU a x = x := by
  simp [leakyReLU_apply, hx]

lemma leakyReLU_of_neg {a x : ℝ} (hx : x < 0) : leakyReLU a x = a * x := by
  simp [leakyReLU_apply, not_le.mpr hx]

/-- Pointwise `1`-Lipschitz inequality for `leakyReLU a` whenever $a \in [0, 1]$. -/
theorem abs_leakyReLU_sub_le {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (x y : ℝ) :
    |leakyReLU a x - leakyReLU a y| ≤ |x - y| := by
  rcases le_or_gt 0 x with hx | hx <;> rcases le_or_gt 0 y with hy | hy
  · rw [leakyReLU_of_nonneg hx, leakyReLU_of_nonneg hy]
  · rw [leakyReLU_of_nonneg hx, leakyReLU_of_neg hy]
    have h1 : 0 ≤ x - a * y := by nlinarith
    have h2 : x - a * y ≤ x - y := by nlinarith
    rw [abs_of_nonneg h1, abs_of_nonneg (by linarith)]
    exact h2
  · rw [abs_sub_comm, abs_sub_comm x y, leakyReLU_of_neg hx, leakyReLU_of_nonneg hy]
    have h1 : 0 ≤ y - a * x := by nlinarith
    have h2 : y - a * x ≤ y - x := by nlinarith
    rw [abs_of_nonneg h1, abs_of_nonneg (by linarith)]
    exact h2
  · rw [leakyReLU_of_neg hx, leakyReLU_of_neg hy, ← mul_sub, abs_mul, abs_of_nonneg ha0]
    exact mul_le_of_le_one_left (abs_nonneg _) ha1

/-- For any negative slope $a \in [0, 1]$, `leakyReLU a` is `1`-Lipschitz (`main.tex:394`). -/
theorem lipschitzWith_one_leakyReLU {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    LipschitzWith 1 (leakyReLU a) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    simpa [Real.dist_eq] using abs_leakyReLU_sub_le ha0 ha1 x y

/-- The paper's default LeakyReLU ($a = 0.01$) is `1`-Lipschitz. -/
theorem lipschitzWith_one_defaultLeakyReLU : LipschitzWith 1 (leakyReLU defaultLeakySlope) := by
  rw [defaultLeakySlope_def]
  exact lipschitzWith_one_leakyReLU (by norm_num) (by norm_num)

/-- Sharpness of the Lipschitz constant `1`: `leakyReLU a 1 - leakyReLU a 0 = 1`. -/
theorem leakyReLU_one_sub_zero (a : ℝ) : leakyReLU a 1 - leakyReLU a 0 = 1 := by
  simp [leakyReLU_of_nonneg zero_le_one]

/-- Entrywise weight-clipping constraint $W_\ell \in [-M, M]^{d_\ell \times d_{\ell-1}}$ across all
layers of a `TauCeti.Neuromanifold.MLPSpec` (`main.tex:394`). -/
def IsWeightClipped {L : ℕ} (A : TauCeti.Neuromanifold.MLPSpec ℝ L) (θ : A.Parameters)
    (M : ℝ) : Prop :=
  ∀ (l : Fin L) (i : Fin (A.width l.succ)) (j : Fin (A.width l.castSucc)), |(θ l).1 i j| ≤ M

lemma isWeightClipped_def {L : ℕ} (A : TauCeti.Neuromanifold.MLPSpec ℝ L) (θ : A.Parameters)
    (M : ℝ) :
    IsWeightClipped A θ M =
      ∀ (l : Fin L) (i : Fin (A.width l.succ)) (j : Fin (A.width l.castSucc)),
        |(θ l).1 i j| ≤ M := by rfl

lemma isWeightClipped_iff {L : ℕ} {A : TauCeti.Neuromanifold.MLPSpec ℝ L} {θ : A.Parameters}
    {M : ℝ} :
    IsWeightClipped A θ M ↔
      ∀ (l : Fin L) (i : Fin (A.width l.succ)) (j : Fin (A.width l.castSucc)),
        |(θ l).1 i j| ≤ M := by rfl

/-- A single affine layer $x \mapsto Wx + b$ with entrywise bound $|W_{ij}| \le M$ is
$(M \cdot m)$-Lipschitz with respect to the $\ell^\infty$ (sup) norm on `Fin m → ℝ` and
`Fin n → ℝ`. -/
theorem lipschitzWith_affine_of_entry_bound {m n : ℕ} {W : Matrix (Fin n) (Fin m) ℝ}
    {b : Fin n → ℝ} {M : ℝ} (hM : 0 ≤ M) (hW : ∀ i j, |W i j| ≤ M) :
    LipschitzWith (Real.toNNReal (M * m)) (fun x : Fin m → ℝ ↦ W.mulVec x + b) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  have hMm : 0 ≤ M * (m : ℝ) := mul_nonneg hM (Nat.cast_nonneg m)
  rw [Real.coe_toNNReal _ hMm, dist_pi_le_iff (mul_nonneg hMm dist_nonneg)]
  intro i
  rw [Pi.add_apply, Pi.add_apply, dist_add_right, Real.dist_eq]
  simp only [Matrix.mulVec, dotProduct]
  rw [← Finset.sum_sub_distrib]
  have hsum :
      |∑ j : Fin m, (W i j * x j - W i j * y j)| ≤ ∑ j : Fin m, |W i j * (x j - y j)| := by
    simpa [mul_sub] using Finset.abs_sum_le_sum_abs (fun j : Fin m ↦ W i j * (x j - y j)) .univ
  refine hsum.trans ?_
  calc
    ∑ j : Fin m, |W i j * (x j - y j)|
      = ∑ j : Fin m, |W i j| * |x j - y j| := by simp only [abs_mul]
    _ ≤ ∑ _j : Fin m, M * dist x y := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hdj : |x j - y j| ≤ dist x y := by
          simpa [Real.dist_eq] using dist_le_pi_dist x y j
        exact mul_le_mul (hW i j) hdj (abs_nonneg _) hM
    _ = M * (m : ℝ) * dist x y := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

private lemma lipschitzWith_one_pi_map {n : ℕ} {σ : ℝ → ℝ} (hσ : LipschitzWith 1 σ) :
    LipschitzWith 1 (fun v : Fin n → ℝ ↦ fun i ↦ σ (v i)) := by
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_pi_le_iff dist_nonneg]
  intro i
  have h1 : dist (σ (u i)) (σ (v i)) ≤ dist (u i) (v i) := by
    simpa using hσ.dist_le_mul (u i) (v i)
  exact h1.trans (dist_le_pi_dist u v i)

/-- Inductive Lipschitz bound on every prefix evaluation `A.evalPrefix θ · k` of a weight-clipped
MLP with `1`-Lipschitz hidden activations. -/
theorem lipschitzWith_evalPrefix_of_weightClip {L : ℕ}
    {A : TauCeti.Neuromanifold.MLPSpec ℝ L} {θ : A.Parameters} {M : ℝ}
    (hM : 0 ≤ M) (hclip : IsWeightClipped A θ M)
    (hact : ∀ j : Fin (L - 1), LipschitzWith 1 (A.activation j)) (k : Fin (L + 1)) :
    LipschitzWith
      (∏ l ∈ Finset.univ.filter (fun l : Fin L ↦ l.val < k.val),
        Real.toNNReal (M * A.width l.castSucc))
      (fun x ↦ A.evalPrefix θ x k) := by
  induction k using Fin.induction with
  | zero =>
    have hempty : Finset.univ.filter (fun l : Fin L ↦ l.val < (0 : Fin (L + 1)).val) = ∅ := by
      ext l; simp
    have hid : LipschitzWith 1 (fun x : Fin (A.width 0) → ℝ ↦ x) := LipschitzWith.id
    rw [hempty, Finset.prod_empty]
    simpa [TauCeti.Neuromanifold.MLPSpec.evalPrefix_zero] using hid
  | succ i ih =>
    have hfilt :
        Finset.univ.filter (fun l : Fin L ↦ l.val < i.succ.val) =
          insert i (Finset.univ.filter (fun l : Fin L ↦ l.val < i.castSucc.val)) := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.val_succ,
        Fin.val_castSucc, Nat.lt_succ_iff, le_iff_eq_or_lt, Fin.ext_iff]
    have hnotmem : i ∉ Finset.univ.filter (fun l : Fin L ↦ l.val < i.castSucc.val) := by
      simp
    have hlayer : LipschitzWith 1 (A.layerActivation i) := by
      by_cases hi : i.val + 1 < L
      · rw [A.layerActivation_of_lt i hi]
        exact hact ⟨i.val, by omega⟩
      · rw [A.layerActivation_of_val_add_one_eq i (by omega)]
        exact LipschitzWith.id
    have haff :
        LipschitzWith (Real.toNNReal (M * A.width i.castSucc))
          (fun h : Fin (A.width i.castSucc) → ℝ ↦ (θ i).1.mulVec h + (θ i).2) :=
      lipschitzWith_affine_of_entry_bound hM (isWeightClipped_iff.mp hclip i)
    have hcomp := ((lipschitzWith_one_pi_map hlayer).comp haff).comp ih
    rw [hfilt, Finset.prod_insert hnotmem]
    simpa only [one_mul, Function.comp_def, Pi.add_apply,
      TauCeti.Neuromanifold.MLPSpec.evalPrefix_succ] using hcomp

/-- Global Lipschitz bound for the full realization `A.realize θ` of any weight-clipped MLP with
`1`-Lipschitz hidden activations (`main.tex:394`). -/
theorem lipschitzWith_realize_of_weightClip {L : ℕ}
    {A : TauCeti.Neuromanifold.MLPSpec ℝ L} {θ : A.Parameters} {M : ℝ}
    (hM : 0 ≤ M) (hclip : IsWeightClipped A θ M)
    (hact : ∀ j : Fin (L - 1), LipschitzWith 1 (A.activation j)) :
    LipschitzWith (∏ l : Fin L, Real.toNNReal (M * A.width l.castSucc)) (A.realize θ) := by
  have huniv : Finset.univ.filter (fun l : Fin L ↦ l.val < (Fin.last L).val) = Finset.univ := by
    ext l; simp
  have h := lipschitzWith_evalPrefix_of_weightClip hM hclip hact (Fin.last L)
  rw [huniv] at h
  have heq : A.realize θ = fun x ↦ A.evalPrefix θ x (Fin.last L) :=
    funext fun x ↦ A.realize_def θ x
  rwa [heq]

private lemma lipschitzWith_one_euclideanToPi {n m : ℕ} (h : m = n) :
    LipschitzWith 1 (fun x : EuclideanSpace ℝ (Fin n) ↦ fun j : Fin m ↦ x (j.cast h)) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_pi_le_iff dist_nonneg]
  intro j
  rw [Real.dist_eq, dist_eq_norm]
  simpa [PiLp.sub_apply] using PiLp.norm_apply_le (x - y) (j.cast h)

private lemma lipschitzWith_piToEuclideanSucc {n m : ℕ} (h : n + 1 = m) :
    LipschitzWith (Real.toNNReal (Real.sqrt n))
      (fun v : Fin m → ℝ ↦
        WithLp.toLp 2 fun i : Fin n ↦ v (i.succ.cast h)) := by
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  have hsq : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
  rw [Real.coe_toNNReal _ hsq, dist_eq_norm, EuclideanSpace.norm_eq]
  have hsum :
      ∑ i : Fin n, ‖u (i.succ.cast h) - v (i.succ.cast h)‖ ^ 2 ≤
        (n : ℝ) * dist u v ^ 2 := by
    calc
      ∑ i : Fin n, ‖u (i.succ.cast h) - v (i.succ.cast h)‖ ^ 2
        ≤ ∑ _i : Fin n, dist u v ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hdi : ‖u (i.succ.cast h) - v (i.succ.cast h)‖ ≤ dist u v := by
            simpa [Real.norm_eq_abs, Real.dist_eq] using dist_le_pi_dist u v (i.succ.cast h)
          exact pow_le_pow_left₀ (norm_nonneg _) hdi 2
      _ = (n : ℝ) * dist u v ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  calc
    Real.sqrt (∑ i : Fin n, ‖u (i.succ.cast h) - v (i.succ.cast h)‖ ^ 2)
      ≤ Real.sqrt ((n : ℝ) * dist u v ^ 2) := Real.sqrt_le_sqrt hsum
    _ = Real.sqrt (n : ℝ) * Real.sqrt (dist u v ^ 2) :=
        Real.sqrt_mul (Nat.cast_nonneg n) _
    _ = Real.sqrt (n : ℝ) * dist u v := by rw [Real.sqrt_sq dist_nonneg]

/-- Explicit Lipschitz bound for the scalar head `augmentedScalarOutput` on
`EuclideanSpace ℝ (Fin n)` under weight clipping and a `1`-Lipschitz activation. -/
theorem lipschitzWith_augmentedScalarOutput_of_weightClip {n L : ℕ}
    {hiddenWidth : Fin (L + 1) → ℕ} {σ : ℝ → ℝ}
    {θ : (augmentedSpec n L hiddenWidth σ).Parameters} {M : ℝ}
    (hM : 0 ≤ M) (hclip : IsWeightClipped (augmentedSpec n L hiddenWidth σ) θ M)
    (hσ : LipschitzWith 1 σ) :
    LipschitzWith
      (∏ l : Fin (L + 2), Real.toNNReal (M * (augmentedSpec n L hiddenWidth σ).width l.castSucc))
      (augmentedScalarOutput θ) := by
  have hreal := lipschitzWith_realize_of_weightClip hM hclip fun j ↦ by
    simpa [augmentedSpec_activation] using hσ
  have hin := lipschitzWith_one_euclideanToPi (augmentedSpec_width_zero n L hiddenWidth σ)
  have hout :
      LipschitzWith 1
        (fun v : Fin ((augmentedSpec n L hiddenWidth σ).width (Fin.last (L + 2))) → ℝ ↦
          v ((0 : Fin (n + 1)).cast (augmentedSpec_width_last n L hiddenWidth σ).symm)) :=
    LipschitzWith.of_dist_le_mul fun u v ↦ by
      simpa using dist_le_pi_dist u v
        ((0 : Fin (n + 1)).cast (augmentedSpec_width_last n L hiddenWidth σ).symm)
  have hcomp := (hout.comp hreal).comp hin
  have heq :
      (fun x : EuclideanSpace ℝ (Fin n) ↦
          (augmentedSpec n L hiddenWidth σ).realize θ
            (fun j ↦ x (j.cast (augmentedSpec_width_zero n L hiddenWidth σ)))
            ((0 : Fin (n + 1)).cast (augmentedSpec_width_last n L hiddenWidth σ).symm)) =
        augmentedScalarOutput θ := by
    funext x
    rw [augmentedScalarOutput_apply, augmentedRawOutput_apply]
  simpa only [one_mul, mul_one, Function.comp_def, heq] using hcomp

/-- Explicit Lipschitz bound for the auxiliary vector head `augmentedVectorOutput` on
`EuclideanSpace ℝ (Fin n)` under weight clipping and a `1`-Lipschitz activation. -/
theorem lipschitzWith_augmentedVectorOutput_of_weightClip {n L : ℕ}
    {hiddenWidth : Fin (L + 1) → ℕ} {σ : ℝ → ℝ}
    {θ : (augmentedSpec n L hiddenWidth σ).Parameters} {M : ℝ}
    (hM : 0 ≤ M) (hclip : IsWeightClipped (augmentedSpec n L hiddenWidth σ) θ M)
    (hσ : LipschitzWith 1 σ) :
    LipschitzWith
      (Real.toNNReal (Real.sqrt n) *
        ∏ l : Fin (L + 2),
          Real.toNNReal (M * (augmentedSpec n L hiddenWidth σ).width l.castSucc))
      (augmentedVectorOutput θ) := by
  have hreal := lipschitzWith_realize_of_weightClip hM hclip fun j ↦ by
    simpa [augmentedSpec_activation] using hσ
  have hin := lipschitzWith_one_euclideanToPi (augmentedSpec_width_zero n L hiddenWidth σ)
  have hout := lipschitzWith_piToEuclideanSucc
    (augmentedSpec_width_last n L hiddenWidth σ).symm
  have hcomp := (hout.comp hreal).comp hin
  have heq :
      (fun x : EuclideanSpace ℝ (Fin n) ↦
          WithLp.toLp 2 fun i : Fin n ↦
            (augmentedSpec n L hiddenWidth σ).realize θ
              (fun j ↦ x (j.cast (augmentedSpec_width_zero n L hiddenWidth σ)))
              (i.succ.cast (augmentedSpec_width_last n L hiddenWidth σ).symm)) =
        augmentedVectorOutput θ := by
    funext x
    rw [augmentedVectorOutput_apply]
    congr 1
    funext i
    rw [augmentedRawOutput_apply]
  simpa only [mul_one, Function.comp_def, heq] using hcomp

/-- Any weight-clipped LeakyReLU augmented network ($a \in [0, 1]$, $M \ge 0$) has a globally
Lipschitz scalar head `augmentedScalarOutput θ` (`main.tex:394`). -/
theorem exists_lipschitzWith_augmentedScalarOutput_leakyReLU {n L : ℕ}
    {hiddenWidth : Fin (L + 1) → ℕ} {a M : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hM : 0 ≤ M)
    {θ : (augmentedSpec n L hiddenWidth (leakyReLU a)).Parameters}
    (hclip : IsWeightClipped (augmentedSpec n L hiddenWidth (leakyReLU a)) θ M) :
    ∃ K : ℝ≥0, LipschitzWith K (augmentedScalarOutput θ) :=
  ⟨_, lipschitzWith_augmentedScalarOutput_of_weightClip hM hclip
    (lipschitzWith_one_leakyReLU ha0 ha1)⟩

/-- Any weight-clipped LeakyReLU augmented network ($a \in [0, 1]$, $M \ge 0$) has a globally
Lipschitz auxiliary vector head `augmentedVectorOutput θ` (`main.tex:394`). -/
theorem exists_lipschitzWith_augmentedVectorOutput_leakyReLU {n L : ℕ}
    {hiddenWidth : Fin (L + 1) → ℕ} {a M : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hM : 0 ≤ M)
    {θ : (augmentedSpec n L hiddenWidth (leakyReLU a)).Parameters}
    (hclip : IsWeightClipped (augmentedSpec n L hiddenWidth (leakyReLU a)) θ M) :
    ∃ K : ℝ≥0, LipschitzWith K (augmentedVectorOutput θ) :=
  ⟨_, lipschitzWith_augmentedVectorOutput_of_weightClip hM hclip
    (lipschitzWith_one_leakyReLU ha0 ha1)⟩

end WeightClippedMLP

/-! ### Part 4: Exact Analytical SDF Benchmarks (`main.tex:440-494`) -/

section ExactBenchmarks

/-- Exact distance from any point $x \in \mathbb{R}^d$ ($d \ge 1$) to the sphere of radius $r > 0$
centered at the origin is $\lvert \|x\| - r \rvert$. -/
theorem infDist_sphere_zero_eq {d : ℕ} [NeZero d] {r : ℝ} (hr : 0 < r)
    (x : EuclideanSpace ℝ (Fin d)) :
    Metric.infDist x (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) r) = |‖x‖ - r| := by
  let p₀ : EuclideanSpace ℝ (Fin d) := r • EuclideanGeometry.stdBasisVec (0 : Fin d)
  have hp₀ : p₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) r := by
    simp only [Metric.mem_sphere, dist_zero_right, p₀, norm_smul, Real.norm_eq_abs,
      abs_of_pos hr, EuclideanGeometry.norm_stdBasisVec, mul_one]
  refine le_antisymm ?_ ?_
  · by_cases hx : x = 0
    · subst hx
      calc
        Metric.infDist (0 : EuclideanSpace ℝ (Fin d))
            (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) r)
          ≤ dist (0 : EuclideanSpace ℝ (Fin d)) p₀ := Metric.infDist_le_dist_of_mem hp₀
        _ = r := by
            simp only [dist_zero_left, p₀, norm_smul, Real.norm_eq_abs, abs_of_pos hr,
              EuclideanGeometry.norm_stdBasisVec, mul_one]
        _ = |‖(0 : EuclideanSpace ℝ (Fin d))‖ - r| := by
            rw [norm_zero, zero_sub, abs_neg, abs_of_pos hr]
    · have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
      let p : EuclideanSpace ℝ (Fin d) := (r / ‖x‖) • x
      have hp : p ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) r := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (div_pos hr hnx), div_mul_cancel₀ _ hnx.ne']
      calc
        Metric.infDist x (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) r)
          ≤ dist x p := Metric.infDist_le_dist_of_mem hp
        _ = |‖x‖ - r| := by
            rw [dist_eq_norm, show x - p = (1 - r / ‖x‖) • x by simp [p, sub_smul],
              norm_smul, Real.norm_eq_abs]
            calc
              |1 - r / ‖x‖| * ‖x‖ = |1 - r / ‖x‖| * |‖x‖| := by rw [abs_of_pos hnx]
              _ = |(1 - r / ‖x‖) * ‖x‖| := (abs_mul _ _).symm
              _ = |‖x‖ - r| := by congr 1; field_simp [hnx.ne']
  · refine (Metric.le_infDist ⟨p₀, hp₀⟩).mpr fun y hy ↦ ?_
    have hny : ‖y‖ = r := by simpa [Metric.mem_sphere, dist_zero_right] using hy
    rw [dist_eq_norm, ← hny]
    exact abs_norm_sub_norm_le x y

private lemma real_sign_mul_abs (y : ℝ) : Real.sign y * |y| = y := by
  rcases lt_trichotomy y 0 with hlt | rfl | hgt
  · rw [Real.sign_of_neg hlt, abs_of_neg hlt]; ring
  · simp
  · rw [Real.sign_of_pos hgt, abs_of_pos hgt, one_mul]

private lemma real_sign_mul_of_pos_left {c y : ℝ} (hc : 0 < c) :
    Real.sign (c * y) = Real.sign y := by
  rcases lt_trichotomy y 0 with hlt | rfl | hgt
  · rw [Real.sign_of_neg (mul_neg_of_pos_of_neg hc hlt), Real.sign_of_neg hlt]
  · simp
  · rw [Real.sign_of_pos (mul_pos hc hgt), Real.sign_of_pos hgt]

private lemma signedDistance_of_pos_weight_sphere {d : ℕ} [NeZero d] {r : ℝ} (hr : 0 < r)
    {φ w : EuclideanSpace ℝ (Fin d) → ℝ} (hw : ∀ x, 0 < w x)
    (hφ : ∀ x, φ x = w x * (‖x‖ - r)) (x : EuclideanSpace ℝ (Fin d)) :
    signedDistance φ (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) r) x = ‖x‖ - r := by
  rw [signedDistance_apply, hφ x, real_sign_mul_of_pos_left (hw x),
    infDist_sphere_zero_eq hr x, real_sign_mul_abs]

/-- Exact signed distance function $u(x, y) = \sqrt{x^2 + y^2} - r$ for the centered circle in
$\mathbb{R}^2$ (`\label{eq:cone}`, `main.tex:442`). -/
noncomputable def circleExactSDF (r : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ‖x‖ - r

lemma circleExactSDF_def (r : ℝ) :
    circleExactSDF r = fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ - r := by rfl

lemma circleExactSDF_apply (r : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    circleExactSDF r x = ‖x‖ - r := by rfl

/-- `circleExactSDF` agrees pointwise with `EuclideanGeometry.sphereSignedDist`. -/
lemma circleExactSDF_eq_sphereSignedDist (r : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    circleExactSDF r x = EuclideanGeometry.sphereSignedDist r x := by
  rw [circleExactSDF_apply, EuclideanGeometry.sphereSignedDist_apply]

/-- Stiff exponential circle level-set function $\phi_1(x, y) = e^{x+y}(\|x\| - r)$
(`\label{eq:circ_phi_exp}`, `main.tex:448`). -/
noncomputable def circleLevelSetExp (r : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.exp (x 0 + x 1) * (‖x‖ - r)

lemma circleLevelSetExp_def (r : ℝ) :
    circleLevelSetExp r = fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (x 0 + x 1) * (‖x‖ - r) := by
  rfl

lemma circleLevelSetExp_apply (r : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    circleLevelSetExp r x = Real.exp (x 0 + x 1) * (‖x‖ - r) := by rfl

/-- Rapidly oscillating circle level-set function
$\phi_3(x, y) = (1.2\sin(4\pi x)\sin(4\pi y) + 2)e^{-(x^2+y^2)/2}(\|x\| - r)$
(`\label{eq:circ_phi_oscill}`, `main.tex:459`). -/
noncomputable def circleLevelSetOscill (r : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (6 / 5 * Real.sin (4 * Real.pi * x 0) * Real.sin (4 * Real.pi * x 1) + 2) *
    Real.exp (-(‖x‖ ^ 2) / 2) * (‖x‖ - r)

lemma circleLevelSetOscill_def (r : ℝ) :
    circleLevelSetOscill r =
      fun x : EuclideanSpace ℝ (Fin 2) ↦
        (6 / 5 * Real.sin (4 * Real.pi * x 0) * Real.sin (4 * Real.pi * x 1) + 2) *
          Real.exp (-(‖x‖ ^ 2) / 2) * (‖x‖ - r) := by rfl

lemma circleLevelSetOscill_apply (r : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    circleLevelSetOscill r x =
      (6 / 5 * Real.sin (4 * Real.pi * x 0) * Real.sin (4 * Real.pi * x 1) + 2) *
        Real.exp (-(‖x‖ ^ 2) / 2) * (‖x‖ - r) := by rfl

private lemma circleLevelSetOscill_weight_pos (x : EuclideanSpace ℝ (Fin 2)) :
    0 < (6 / 5 * Real.sin (4 * Real.pi * x 0) * Real.sin (4 * Real.pi * x 1) + 2) *
      Real.exp (-(‖x‖ ^ 2) / 2) := by
  have h1 : |Real.sin (4 * Real.pi * x 0) * Real.sin (4 * Real.pi * x 1)| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul (Real.abs_sin_le_one _) (Real.abs_sin_le_one _) (abs_nonneg _)
      zero_le_one).trans_eq (one_mul 1)
  have hlo : -1 ≤ Real.sin (4 * Real.pi * x 0) * Real.sin (4 * Real.pi * x 1) :=
    (abs_le.mp h1).1
  have hosc : 0 < 6 / 5 * Real.sin (4 * Real.pi * x 0) * Real.sin (4 * Real.pi * x 1) + 2 := by
    linarith [show 6 / 5 * (Real.sin (4 * Real.pi * x 0) * Real.sin (4 * Real.pi * x 1)) =
      6 / 5 * Real.sin (4 * Real.pi * x 0) * Real.sin (4 * Real.pi * x 1) by ring]
  exact mul_pos hosc (Real.exp_pos _)

/-- On any domain $\Omega$ containing the circle of radius $r$, the zero level set of
`circleLevelSetExp r` is precisely `Metric.sphere 0 r`. -/
theorem zeroLevelSet_circleLevelSetExp {Ω : Set (EuclideanSpace ℝ (Fin 2))} {r : ℝ}
    (hΩ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) r ⊆ Ω) :
    zeroLevelSet Ω (circleLevelSetExp r) = Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) r := by
  ext x
  simp only [mem_zeroLevelSet_iff, circleLevelSetExp_apply, mul_eq_zero,
    (Real.exp_pos _).ne', false_or, sub_eq_zero, Metric.mem_sphere, dist_zero_right]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hΩ (by simpa [Metric.mem_sphere, dist_zero_right] using h), h⟩⟩

/-- Exact SDF formula for the stiff exponential circle benchmark. -/
theorem signedDistance_circleLevelSetExp {r : ℝ} (hr : 0 < r) (x : EuclideanSpace ℝ (Fin 2)) :
    signedDistance (circleLevelSetExp r) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) r) x =
      ‖x‖ - r :=
  signedDistance_of_pos_weight_sphere hr (fun y ↦ Real.exp_pos (y 0 + y 1))
    (fun y ↦ circleLevelSetExp_apply r y) x

/-- On any domain $\Omega$ containing the circle of radius $r$, the zero level set of
`circleLevelSetOscill r` is precisely `Metric.sphere 0 r`. -/
theorem zeroLevelSet_circleLevelSetOscill {Ω : Set (EuclideanSpace ℝ (Fin 2))} {r : ℝ}
    (hΩ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) r ⊆ Ω) :
    zeroLevelSet Ω (circleLevelSetOscill r) = Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) r := by
  ext x
  have hw := (circleLevelSetOscill_weight_pos x).ne'
  simp only [mem_zeroLevelSet_iff, circleLevelSetOscill_apply, mul_eq_zero, hw, false_or,
    sub_eq_zero, Metric.mem_sphere, dist_zero_right]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hΩ (by simpa [Metric.mem_sphere, dist_zero_right] using h), h⟩⟩

/-- Exact SDF formula for the oscillatory circle benchmark. -/
theorem signedDistance_circleLevelSetOscill {r : ℝ} (hr : 0 < r)
    (x : EuclideanSpace ℝ (Fin 2)) :
    signedDistance (circleLevelSetOscill r) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) r) x =
      ‖x‖ - r :=
  signedDistance_of_pos_weight_sphere hr circleLevelSetOscill_weight_pos
    (fun y ↦ circleLevelSetOscill_apply r y) x

/-- 3D sphere benchmark level-set function
$\phi_{10}(x,y,z) = ((x-1)^2 + (y-1)^2 + (z+1)^2 + 0.1)(\|x\|^2 - r^2)$
(`\label{eq:3d_sphere}`, `main.tex:487`). -/
noncomputable def sphereLevelSet3D (r : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ((x 0 - 1) ^ 2 + (x 1 - 1) ^ 2 + (x 2 + 1) ^ 2 + 1 / 10) * (‖x‖ ^ 2 - r ^ 2)

lemma sphereLevelSet3D_def (r : ℝ) :
    sphereLevelSet3D r =
      fun x : EuclideanSpace ℝ (Fin 3) ↦
        ((x 0 - 1) ^ 2 + (x 1 - 1) ^ 2 + (x 2 + 1) ^ 2 + 1 / 10) * (‖x‖ ^ 2 - r ^ 2) := by rfl

lemma sphereLevelSet3D_apply (r : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    sphereLevelSet3D r x =
      ((x 0 - 1) ^ 2 + (x 1 - 1) ^ 2 + (x 2 + 1) ^ 2 + 1 / 10) * (‖x‖ ^ 2 - r ^ 2) := by rfl

private lemma sphereLevelSet3D_prefactor_pos (x : EuclideanSpace ℝ (Fin 3)) :
    0 < (x 0 - 1) ^ 2 + (x 1 - 1) ^ 2 + (x 2 + 1) ^ 2 + 1 / 10 := by
  positivity

/-- On any domain $\Omega$ containing the 3D sphere of radius $r > 0$, the zero level set of
`sphereLevelSet3D r` is precisely `Metric.sphere 0 r`. -/
theorem zeroLevelSet_sphereLevelSet3D {Ω : Set (EuclideanSpace ℝ (Fin 3))} {r : ℝ} (hr : 0 < r)
    (hΩ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) r ⊆ Ω) :
    zeroLevelSet Ω (sphereLevelSet3D r) = Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) r := by
  ext x
  have hw := (sphereLevelSet3D_prefactor_pos x).ne'
  have hsum : 0 < ‖x‖ + r := add_pos_of_nonneg_of_pos (norm_nonneg x) hr
  have hdiff : ‖x‖ ^ 2 - r ^ 2 = (‖x‖ + r) * (‖x‖ - r) := by ring
  simp only [mem_zeroLevelSet_iff, sphereLevelSet3D_apply, hdiff, mul_eq_zero, hw, hsum.ne',
    false_or, sub_eq_zero, Metric.mem_sphere, dist_zero_right]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hΩ (by simpa [Metric.mem_sphere, dist_zero_right] using h), h⟩⟩

/-- Exact SDF formula for the 3D sphere benchmark (`\label{eq:3d_sphere}`, `main.tex:487`). -/
theorem signedDistance_sphereLevelSet3D {r : ℝ} (hr : 0 < r) (x : EuclideanSpace ℝ (Fin 3)) :
    signedDistance (sphereLevelSet3D r) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) r) x =
      ‖x‖ - r :=
  signedDistance_of_pos_weight_sphere hr
    (fun y ↦ mul_pos (sphereLevelSet3D_prefactor_pos y)
      (add_pos_of_nonneg_of_pos (norm_nonneg y) hr))
    (fun y ↦ by rw [sphereLevelSet3D_apply]; ring) x

/-- Intended-domain joint non-vacuity witness: the circle benchmark `circleLevelSetExp (1 / 2)` on
`Metric.closedBall 0 1` simultaneously satisfies all normalization hypotheses and achieves unit
geometric-mean balance. -/
theorem circleLevelSetExp_normalization_nonvacuous :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    let φ := circleLevelSetExp (1 / 2)
    0 < levelSetScale Ω φ ∧
      sSup ((normalizedLevelSet Ω φ) '' Ω) *
        sSup ((fun x ↦ -normalizedLevelSet Ω φ x) '' Ω) = 1 := by
  intro Ω φ
  have hcont : Continuous φ := by
    rw [show φ = circleLevelSetExp (1 / 2) from rfl, circleLevelSetExp_def]
    refine (Real.continuous_exp.comp ((PiLp.continuous_apply 2 _ 0).add
      (PiLp.continuous_apply 2 _ 1))).mul (continuous_norm.sub continuous_const)
  have hcomp : IsCompact Ω := isCompact_closedBall 0 1
  have hpos_bdd : BddAbove (φ '' Ω) := (hcomp.image hcont).bddAbove
  have hneg_bdd : BddAbove ((fun x ↦ -φ x) '' Ω) := (hcomp.image hcont.neg).bddAbove
  have hpos_ex : ∃ x ∈ Ω, 0 < φ x := by
    refine ⟨EuclideanGeometry.stdBasisVec 0, ?_, ?_⟩
    · simp [Ω, Metric.mem_closedBall, dist_zero_right, EuclideanGeometry.norm_stdBasisVec]
    · simp only [φ, circleLevelSetExp_apply, EuclideanGeometry.norm_stdBasisVec]
      exact mul_pos (Real.exp_pos _) (by norm_num)
  have hneg_ex : ∃ x ∈ Ω, φ x < 0 := by
    refine ⟨0, by simp [Ω], ?_⟩
    simp only [φ, circleLevelSetExp_apply, norm_zero]
    exact mul_neg_of_pos_of_neg (Real.exp_pos _) (by norm_num)
  exact ⟨levelSetScale_pos hpos_bdd hneg_bdd hpos_ex hneg_ex,
    sSup_mul_sSup_neg_normalizedLevelSet hpos_bdd hneg_bdd hpos_ex hneg_ex⟩

end ExactBenchmarks

end Papers.arxiv_2305_08174
