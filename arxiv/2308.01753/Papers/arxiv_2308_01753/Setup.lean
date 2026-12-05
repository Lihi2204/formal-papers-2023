module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Åsmund Hausken Sande, Johan S. Wind,
   "Minimal Convex Environmental Contours", arXiv:2308.01753, https://arxiv.org/abs/2308.01753.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.SupportFunction
public import PaperLib.Geometry.Symmetrization.Basic
public import TauCeti.Analysis.Convex.Caratheodory
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import PaperLib.Optimization.LinearProgramming.UnrestrictedDual

/-!
# Setup: Hyperplanes, Outreach, Quadratures, and Contour Optimization Problems

Formalization of Sections 3.1, 3.2, 4.1, and 4.2 of Sande and Wind,
*"Minimal Convex Environmental Contours"* (`arXiv:2308.01753`):

- **Hyperplanes and half-spaces**: `hyperplane`, `halfspaceLe`, `halfspaceGe`, convexity,
  closedness, monotonicity, and membership characterizations.
- **Outreach, Lipschitz regularity, mean width, and support representation**: `outreach` bridged
  to `ConvexBody.innerSupportFun`, unit-sphere Lipschitz and uniform bounds via
  `ConvexBody.circumradius`, `meanWidth` (`2 * K.meanRadius`) and its antipodal width integral,
  and the half-space intersection representation `coe_eq_iInter_halfspaceLe`.
- **Spherical supremum norm, quadrature accuracy, and dispersion**: `sphereSupNorm`,
  `IsEpsilonAccurate` (weight bounds and mean-radius quadrature error), and `dispersion`
  (attainment on compact sets and finite direction grids).
- **Continuous, discrete, and linear-programming formulations**: `contFeasible`, `contOptVal`,
  `contNearOpt`, `discFeasible`, `discObj`, `discOptVal`, `discNearOpt`, `IsLPFeasible`, `lpObj`,
  `IsLPOptimal` (unconditional existence via sign-unrestricted LP duality), and the inner and
  outer polyhedral constructions `BStar`, `BPrime`, and `BPrimeBody`.

## Main declarations

- `hyperplane`, `halfspaceLe`, `halfspaceGe`, `outreach`, `outreach_convexBody`,
  `innerSupportFun_unit_lipschitz`, `abs_innerSupportFun_unit_le`, `meanWidth`,
  `meanWidth_eq_integral_width`, `coe_eq_iInter_halfspaceLe`.
- `sphereSupNorm`, `IsEpsilonAccurate`, `dispersion`, `exists_norm_sub_le_dispersion`.
- `contFeasible`, `contOptVal`, `contNearOpt`, `discFeasible`, `discObj`, `discOptVal`,
  `discNearOpt`, `IsLPFeasible`, `lpObj`, `IsLPOptimal`, `exists_isLPOptimal`,
  `discOptVal_eq_sInf_lpObj`, `BStar`, `BPrime`, `BPrimeBody`
  (all in `Papers.arxiv_2308_01753`).

## Source correspondence

Compiled source `main.tex` (`arXiv:2308.01753`):

- Definitions 3.1, 3.2, 3.4 and Propositions 3.3, 3.5 (Section 3.2): `outreach`,
  `outreach_convexBody`, `hyperplane`, `halfspaceLe`, `halfspaceGe`,
  `innerSupportFun_unit_lipschitz`, `abs_innerSupportFun_unit_le`, `meanWidth`,
  `meanWidth_eq_integral_width`, `coe_eq_iInter_halfspaceLe`.
- Definitions 3.6 and 3.7 (Section 3.3): `sphereSupNorm`, `IsEpsilonAccurate`, `dispersion`,
  `exists_norm_sub_le_dispersion`.
- Definition 4.1 (Section 4.1): `contFeasible`, `contOptVal`, `contNearOpt`,
  `closedBall_supNorm_mem_contFeasible`, `contOptVal_le_supNorm`.
- Problem (4.5), Proposition 4.2, Corollary 4.3, Definition 4.4, and Remark 4.5 (Section 4.2):
  `IsLPFeasible`, `lpObj`, `IsLPOptimal`, `lpFeasible_of_continuous`, `lpObj_bddBelow`,
  `exists_isLPOptimal`, `discOptVal_eq_sInf_lpObj`, `BStar`, `BPrime`, `BPrimeBody`,
  `discFeasible`, `discObj`, `discOptVal`, `discNearOpt`,
  `exists_lpFeasible_between_BStar_BPrime`.

## Formalization notes

1. In `main.tex` (Definition 3.4, Section 3.2), directional
   width is written $B(\mathcal{B}, u) - B(\mathcal{B}, -u)$ and mean width as
   $\int_{S^{N-1}} (B(\mathcal{B}, u) - B(\mathcal{B}, -u))\,d\sigma(u)$. By antipodal
   invariance of $\sigma$, this difference integral vanishes identically for every convex body
   (`integral_innerSupportFun_sub_neg_eq_zero`), whereas the true directional width is
   $B(\mathcal{B}, u) + B(\mathcal{B}, -u)$, whose integral equals
   $2 \int_{S^{N-1}} B(\mathcal{B}, u)\,d\sigma(u)$ (`meanWidth_eq_integral_width`, refuted for
   the minus sign on the unit ball by `exists_convexBody_meanWidth_ne_integral_sub`).
2. In `main.tex` (Definition 4.4, Section 4.2), the definition
   of $\mathcal{D}^\gamma(\mathcal{S}, W)$ writes $\mathcal{B} \in \mathcal{C}^\infty$ instead of
   $\mathcal{B} \in \mathcal{D}^\infty$. Using $\mathcal{C}^\infty$ can make $\mathcal{D}^0$
   empty even for a positive-weight positively spanning rule with continuous $1$-Lipschitz $C$,
   witnessed in $\mathbb{R}^2$ by `exists_dpdef_literal_empty_in_finTwo`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set
open scoped InnerProductSpace Matrix Pointwise

namespace Papers.arxiv_2308_01753

/-! ### 1. Hyperplanes and Half-Spaces -/

section HyperplanesAndHalfspaces

variable {N : ℕ}

/-- The affine hyperplane $\{v \in \mathbb{R}^N \mid \langle u, v \rangle = b\}$. -/
def hyperplane (u : EuclideanSpace ℝ (Fin N)) (b : ℝ) : Set (EuclideanSpace ℝ (Fin N)) :=
  {v | ⟪u, v⟫_ℝ = b}

/-- Definitional unfolding of `hyperplane`. -/
theorem hyperplane_def (u : EuclideanSpace ℝ (Fin N)) (b : ℝ) :
    hyperplane u b = {v | ⟪u, v⟫_ℝ = b} := rfl

/-- Membership criterion for `hyperplane`. -/
@[simp, grind =]
theorem mem_hyperplane {u v : EuclideanSpace ℝ (Fin N)} {b : ℝ} :
    v ∈ hyperplane u b ↔ ⟪u, v⟫_ℝ = b := Iff.rfl

/-- The closed lower half-space $\{v \in \mathbb{R}^N \mid \langle u, v \rangle \le b\}$. -/
def halfspaceLe (u : EuclideanSpace ℝ (Fin N)) (b : ℝ) : Set (EuclideanSpace ℝ (Fin N)) :=
  {v | ⟪u, v⟫_ℝ ≤ b}

/-- Definitional unfolding of `halfspaceLe`. -/
theorem halfspaceLe_def (u : EuclideanSpace ℝ (Fin N)) (b : ℝ) :
    halfspaceLe u b = {v | ⟪u, v⟫_ℝ ≤ b} := rfl

/-- Membership criterion for `halfspaceLe`. -/
@[simp, grind =]
theorem mem_halfspaceLe {u v : EuclideanSpace ℝ (Fin N)} {b : ℝ} :
    v ∈ halfspaceLe u b ↔ ⟪u, v⟫_ℝ ≤ b := Iff.rfl

/-- The closed upper half-space $\{v \in \mathbb{R}^N \mid b \le \langle u, v \rangle\}$. -/
def halfspaceGe (u : EuclideanSpace ℝ (Fin N)) (b : ℝ) : Set (EuclideanSpace ℝ (Fin N)) :=
  {v | b ≤ ⟪u, v⟫_ℝ}

/-- Definitional unfolding of `halfspaceGe`. -/
theorem halfspaceGe_def (u : EuclideanSpace ℝ (Fin N)) (b : ℝ) :
    halfspaceGe u b = {v | b ≤ ⟪u, v⟫_ℝ} := rfl

/-- Membership criterion for `halfspaceGe`. -/
@[simp, grind =]
theorem mem_halfspaceGe {u v : EuclideanSpace ℝ (Fin N)} {b : ℝ} :
    v ∈ halfspaceGe u b ↔ b ≤ ⟪u, v⟫_ℝ := Iff.rfl

section Props
variable (u : EuclideanSpace ℝ (Fin N)) (b : ℝ)

/-- A hyperplane is the intersection of its two closed half-spaces. -/
theorem hyperplane_eq_halfspaceLe_inter_halfspaceGe :
    hyperplane u b = halfspaceLe u b ∩ halfspaceGe u b := by ext v; simp [le_antisymm_iff]

/-- Flipping the normal and offset converts `halfspaceGe` into `halfspaceLe`. -/
theorem halfspaceGe_eq_halfspaceLe_neg : halfspaceGe u b = halfspaceLe (-u) (-b) := by
  ext v; simp [inner_neg_left, neg_le_neg_iff]

/-- Every hyperplane is contained in its lower half-space. -/
theorem hyperplane_subset_halfspaceLe : hyperplane u b ⊆ halfspaceLe u b := fun _ hv ↦ le_of_eq hv

/-- Every hyperplane is contained in its upper half-space. -/
theorem hyperplane_subset_halfspaceGe : hyperplane u b ⊆ halfspaceGe u b := fun _ hv ↦ ge_of_eq hv

/-- Monotonicity of `halfspaceLe` in the offset parameter. -/
theorem halfspaceLe_mono {b₁ b₂ : ℝ} (hb : b₁ ≤ b₂) : halfspaceLe u b₁ ⊆ halfspaceLe u b₂ :=
  fun _ hv ↦ hv.trans hb

/-- Antitonicity of `halfspaceGe` in the offset parameter. -/
theorem halfspaceGe_mono {b₁ b₂ : ℝ} (hb : b₁ ≤ b₂) : halfspaceGe u b₂ ⊆ halfspaceGe u b₁ :=
  fun _ hv ↦ hb.trans hv

/-- Every closed lower half-space `halfspaceLe u b` is convex. -/
theorem convex_halfspaceLe : Convex ℝ (halfspaceLe u b) := by
  intro x hx y hy s t hs ht hst
  rw [mem_halfspaceLe, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  calc s * ⟪u, x⟫_ℝ + t * ⟪u, y⟫_ℝ
      ≤ s * b + t * b := add_le_add (mul_le_mul_of_nonneg_left hx hs)
        (mul_le_mul_of_nonneg_left hy ht)
    _ = b := by linear_combination b * hst

/-- Every closed upper half-space `halfspaceGe u b` is convex. -/
theorem convex_halfspaceGe : Convex ℝ (halfspaceGe u b) := by
  rw [halfspaceGe_eq_halfspaceLe_neg]; exact convex_halfspaceLe (-u) (-b)

/-- Every affine hyperplane `hyperplane u b` is convex. -/
theorem convex_hyperplane : Convex ℝ (hyperplane u b) := by
  rw [hyperplane_eq_halfspaceLe_inter_halfspaceGe]
  exact (convex_halfspaceLe u b).inter (convex_halfspaceGe u b)

/-- Every closed lower half-space `halfspaceLe u b` is closed. -/
theorem isClosed_halfspaceLe : IsClosed (halfspaceLe u b) :=
  isClosed_le (continuous_const.inner continuous_id) continuous_const

/-- Every closed upper half-space `halfspaceGe u b` is closed. -/
theorem isClosed_halfspaceGe : IsClosed (halfspaceGe u b) :=
  isClosed_le continuous_const (continuous_const.inner continuous_id)

/-- Every affine hyperplane `hyperplane u b` is closed. -/
theorem isClosed_hyperplane : IsClosed (hyperplane u b) :=
  isClosed_eq (continuous_const.inner continuous_id) continuous_const

end Props
end HyperplanesAndHalfspaces

/-! ### 2. Outreach, Lipschitz Regularity, Mean Width, and Support Representation -/

section OutreachAndMeanWidth

variable {N : ℕ}

/-- The outreach (support) function $\sup_{b \in B} \langle b, u \rangle$ of $B \subseteq
\mathbb{R}^N$. -/
def outreach (B : Set (EuclideanSpace ℝ (Fin N))) (u : EuclideanSpace ℝ (Fin N)) : ℝ :=
  sSup ((fun b : EuclideanSpace ℝ (Fin N) ↦ ⟪b, u⟫_ℝ) '' B)

/-- Definitional unfolding of `outreach`. -/
theorem outreach_def (B : Set (EuclideanSpace ℝ (Fin N))) (u : EuclideanSpace ℝ (Fin N)) :
    outreach B u = sSup ((fun b : EuclideanSpace ℝ (Fin N) ↦ ⟪b, u⟫_ℝ) '' B) := rfl

/-- For a convex body $K$, `outreach (K : Set _)` equals `K.innerSupportFun`. -/
@[simp, grind =]
theorem outreach_convexBody (K : ConvexBody (EuclideanSpace ℝ (Fin N)))
    (u : EuclideanSpace ℝ (Fin N)) :
    outreach (K : Set (EuclideanSpace ℝ (Fin N))) u = K.innerSupportFun u := by
  rw [outreach_def, K.innerSupportFun_def]

/-- Every point $b \in B$ satisfies $\langle b, u \rangle \le \mathrm{outreach}(B, u)$ when
bounded above. -/
theorem inner_le_outreach {B : Set (EuclideanSpace ℝ (Fin N))} {u b : EuclideanSpace ℝ (Fin N)}
    (hbdd : BddAbove ((fun x : EuclideanSpace ℝ (Fin N) ↦ ⟪x, u⟫_ℝ) '' B)) (hb : b ∈ B) :
    ⟪b, u⟫_ℝ ≤ outreach B u := by rw [outreach_def]; exact le_csSup hbdd ⟨b, hb, rfl⟩

/-- Monotonicity of `outreach` under subset inclusion for nonempty bounded-above sets. -/
theorem outreach_mono {A B : Set (EuclideanSpace ℝ (Fin N))} {u : EuclideanSpace ℝ (Fin N)}
    (hA : A.Nonempty) (hbdd : BddAbove ((fun x : EuclideanSpace ℝ (Fin N) ↦ ⟪x, u⟫_ℝ) '' B))
    (hAB : A ⊆ B) : outreach A u ≤ outreach B u := by
  rw [outreach_def]
  exact csSup_le (hA.image _) fun _ ⟨x, hx, hxu⟩ ↦ hxu ▸ inner_le_outreach hbdd (hAB hx)

/-- On the unit sphere, `K.innerSupportFun` is Lipschitz with constant `K.circumradius`. -/
theorem innerSupportFun_unit_lipschitz (K : ConvexBody (EuclideanSpace ℝ (Fin N)))
    (u v : sphere (0 : EuclideanSpace ℝ (Fin N)) 1) :
    |K.innerSupportFun u.1 - K.innerSupportFun v.1| ≤ K.circumradius * ‖u.1 - v.1‖ := by
  rw [K.innerSupportFun_eq_supportFun_toDual u.1, K.innerSupportFun_eq_supportFun_toDual v.1,
    ConvexBody.circumradius_def, ← LinearIsometryEquiv.norm_map
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))), map_sub]
  exact K.abs_supportFun_sub_le _ _

/-- On the unit sphere, $|H_K(u)| \le \mathrm{circumradius}(K)$. -/
theorem abs_innerSupportFun_unit_le (K : ConvexBody (EuclideanSpace ℝ (Fin N)))
    (u : sphere (0 : EuclideanSpace ℝ (Fin N)) 1) :
    |K.innerSupportFun u.1| ≤ K.circumradius := by
  have h := K.abs_supportFun_sub_le (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N)) u.1) 0
  rwa [K.supportFun_zero_right, sub_zero, sub_zero, LinearIsometryEquiv.norm_map,
    norm_eq_of_mem_sphere u, mul_one, ← K.innerSupportFun_eq_supportFun_toDual,
    ← ConvexBody.circumradius_def] at h

/-- The mean width $2 \, L(K) = 2 \int_{S^{N-1}} H_K(u)\,d\sigma(u)$ of a convex body $K$. -/
def meanWidth (K : ConvexBody (EuclideanSpace ℝ (Fin N))) : ℝ := 2 * K.meanRadius

/-- Definitional unfolding of `meanWidth`. -/
theorem meanWidth_def (K : ConvexBody (EuclideanSpace ℝ (Fin N))) :
    meanWidth K = 2 * K.meanRadius := rfl

private lemma integral_sphere_antipodal_eq {φ : sphere (0 : EuclideanSpace ℝ (Fin N)) 1 → ℝ}
    (hφ : Continuous φ) :
    ∫ u : sphere (0 : EuclideanSpace ℝ (Fin N)) 1, φ ⟨-u.1, by simp⟩
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin N)) =
      ∫ u : sphere (0 : EuclideanSpace ℝ (Fin N)) 1, φ u
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin N)) := by
  let f : EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N) := LinearIsometryEquiv.neg ℝ
  have hf_mem : ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
      f x ∈ sphere (0 : EuclideanSpace ℝ (Fin N)) 1 := fun x hx ↦ by simpa [f] using hx
  let g : sphere (0 : EuclideanSpace ℝ (Fin N)) 1 →
      sphere (0 : EuclideanSpace ℝ (Fin N)) 1 := Subtype.map f hf_mem
  have hg : Measurable g := f.continuous.measurable.subtype_map hf_mem
  have hmap := MeasureTheory.integral_map
    (μ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin N)))
    hg.aemeasurable hφ.aestronglyMeasurable
  rw [f.map_uniformSphereMeasure] at hmap
  calc ∫ u : sphere (0 : EuclideanSpace ℝ (Fin N)) 1, φ ⟨-u.1, by simp⟩
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin N))
      = ∫ u : sphere (0 : EuclideanSpace ℝ (Fin N)) 1, φ (g u)
          ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin N)) :=
        integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ rfl)
    _ = ∫ u : sphere (0 : EuclideanSpace ℝ (Fin N)) 1, φ u
          ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin N)) := hmap.symm

/-- The mean radius of every convex body is nonnegative. -/
theorem meanRadius_nonneg (K : ConvexBody (EuclideanSpace ℝ (Fin N))) : 0 ≤ K.meanRadius := by
  obtain ⟨x₀, hx₀⟩ := K.nonempty
  have hint : Integrable (fun θ : sphere (0 : EuclideanSpace ℝ (Fin N)) 1 ↦ ⟪x₀, θ.1⟫_ℝ)
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin N))) := by
    refine Integrable.of_bound (by fun_prop) ‖x₀‖ (Filter.Eventually.of_forall fun θ ↦ ?_)
    rw [Real.norm_eq_abs]
    simpa [norm_eq_of_mem_sphere θ] using abs_real_inner_le_norm x₀ θ.1
  have hanti := integral_sphere_antipodal_eq
    (φ := fun θ : sphere (0 : EuclideanSpace ℝ (Fin N)) 1 ↦ ⟪x₀, θ.1⟫_ℝ) (by fun_prop)
  have hneg : ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin N)) 1, ⟪x₀, -θ.1⟫_ℝ
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin N)) =
      -∫ θ : sphere (0 : EuclideanSpace ℝ (Fin N)) 1, ⟪x₀, θ.1⟫_ℝ
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin N)) := by
    simp_rw [inner_neg_right, integral_neg]
  have hzero : ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin N)) 1, ⟪x₀, θ.1⟫_ℝ
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin N)) = 0 := by
    dsimp only at hanti; linarith
  rw [ConvexBody.meanRadius_def, ← hzero]
  exact integral_mono hint K.integrable_innerSupportFun_uniformSphereMeasure fun θ ↦
    K.inner_le_innerSupportFun θ.1 hx₀

/-- The mean width of every convex body is nonnegative. -/
theorem meanWidth_nonneg (K : ConvexBody (EuclideanSpace ℝ (Fin N))) : 0 ≤ meanWidth K :=
  mul_nonneg zero_le_two (meanRadius_nonneg K)

private lemma integral_innerSupportFun_neg_eq_meanRadius
    (K : ConvexBody (EuclideanSpace ℝ (Fin N))) :
    ∫ u : sphere (0 : EuclideanSpace ℝ (Fin N)) 1, K.innerSupportFun (-u.1)
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin N)) = K.meanRadius := by
  rw [ConvexBody.meanRadius_def]
  exact integral_sphere_antipodal_eq K.continuous_innerSupportFun_on_sphere

private lemma integrable_innerSupportFun_neg (K : ConvexBody (EuclideanSpace ℝ (Fin N))) :
    Integrable (fun u : sphere (0 : EuclideanSpace ℝ (Fin N)) 1 ↦ K.innerSupportFun (-u.1))
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin N))) :=
  (K.continuous_innerSupportFun.comp continuous_subtype_val.neg).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- Mean width equals the integral of the directional width $H_K(u) + H_K(-u)$ against
`TauCeti.Probability.uniformSphereMeasure`. -/
theorem meanWidth_eq_integral_width (K : ConvexBody (EuclideanSpace ℝ (Fin N))) :
    meanWidth K =
      ∫ u : sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
        (K.innerSupportFun u.1 + K.innerSupportFun (-u.1))
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin N)) := by
  rw [integral_add K.integrable_innerSupportFun_uniformSphereMeasure
    (integrable_innerSupportFun_neg K), integral_innerSupportFun_neg_eq_meanRadius,
    ← ConvexBody.meanRadius_def, meanWidth_def, two_mul]

/-- The antipodal difference integral $\int_{S^{N-1}} (H_K(u) - H_K(-u))\,d\sigma(u)$ vanishes
identically for every convex body $K$. -/
theorem integral_innerSupportFun_sub_neg_eq_zero (K : ConvexBody (EuclideanSpace ℝ (Fin N))) :
    ∫ u : sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
      (K.innerSupportFun u.1 - K.innerSupportFun (-u.1))
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin N)) = 0 := by
  rw [integral_sub K.integrable_innerSupportFun_uniformSphereMeasure
    (integrable_innerSupportFun_neg K), integral_innerSupportFun_neg_eq_meanRadius,
    ← ConvexBody.meanRadius_def, sub_self]

/-- In positive dimension, the closed unit ball has mean width `2`. -/
@[simp, grind =]
theorem meanWidth_closedBall_one [NeZero N] :
    meanWidth (ConvexBody.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1 zero_le_one) = 2 := by
  rw [meanWidth_def, ConvexBody.meanRadius_closedBall zero_le_one, mul_one]

/-- Erratum witness for the minus sign in the source mean-width definition: on the closed unit
ball in positive dimension, `meanWidth K = 2 ≠ 0` while the difference integral vanishes. -/
theorem exists_convexBody_meanWidth_ne_integral_sub [NeZero N] :
    ∃ K : ConvexBody (EuclideanSpace ℝ (Fin N)),
      meanWidth K ≠
        ∫ u : sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
          (K.innerSupportFun u.1 - K.innerSupportFun (-u.1))
          ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin N)) := by
  refine ⟨ConvexBody.closedBall 0 1 zero_le_one, ?_⟩
  rw [meanWidth_closedBall_one, integral_innerSupportFun_sub_neg_eq_zero]; norm_num

/-- Every convex body equals the intersection of its supporting closed half-spaces over
$S^{N-1}$. -/
theorem coe_eq_iInter_halfspaceLe (K : ConvexBody (EuclideanSpace ℝ (Fin N))) :
    (K : Set (EuclideanSpace ℝ (Fin N))) =
      ⋂ u : sphere (0 : EuclideanSpace ℝ (Fin N)) 1, halfspaceLe u.1 (K.innerSupportFun u.1) := by
  ext x
  simp only [SetLike.mem_coe, mem_iInter, mem_halfspaceLe]
  refine ⟨fun hx u ↦ by rw [real_inner_comm]; exact K.inner_le_innerSupportFun u.1 hx, fun hx ↦ ?_⟩
  let Sx : ConvexBody (EuclideanSpace ℝ (Fin N)) :=
    ⟨{x}, convex_singleton x, isCompact_singleton, singleton_nonempty x⟩
  have hsub : Sx ≤ K := by
    rw [ConvexBody.le_iff_forall_supportFun_le]
    intro f
    let w : EuclideanSpace ℝ (Fin N) :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))).symm f
    have hf : f = InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N)) w := by simp [w]
    rw [hf, ← K.innerSupportFun_eq_supportFun_toDual]
    have hsing : Sx.supportFun
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N)) w) = ⟪w, x⟫_ℝ := by
      rw [ConvexBody.supportFun_def]
      change sSup (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N)) w '' {x}) = ⟪w, x⟫_ℝ
      rw [image_singleton, csSup_singleton, InnerProductSpace.toDual_apply_apply]
    rw [hsing]
    by_cases hw : w = 0
    · simp [hw]
    · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
      let u : sphere (0 : EuclideanSpace ℝ (Fin N)) 1 :=
        ⟨‖w‖⁻¹ • w, by
          rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le),
            inv_mul_cancel₀ hw_pos.ne']⟩
      have hu_eq : w = ‖w‖ • u.1 := by simp [u, smul_smul, mul_inv_cancel₀ hw_pos.ne']
      rw [hu_eq, real_inner_smul_left, K.innerSupportFun_smul_of_nonneg u.1 hw_pos.le]
      exact mul_le_mul_of_nonneg_left (hx u) hw_pos.le
  exact hsub (Set.mem_singleton x)

end OutreachAndMeanWidth

/-! ### 3. Spherical Supremum Norm, Quadrature Accuracy, and Dispersion -/

section NumericalDefinitions

variable {N : ℕ}

/-- The supremum norm $\|f\|_\infty = \sup_{u \in S^{N-1}} |f(u)|$ on $S^{N-1}$. -/
def sphereSupNorm (f : sphere (0 : EuclideanSpace ℝ (Fin N)) 1 → ℝ) : ℝ :=
  sSup (Set.range fun u ↦ |f u|)

/-- Definitional unfolding of `sphereSupNorm`. -/
theorem sphereSupNorm_def (f : sphere (0 : EuclideanSpace ℝ (Fin N)) 1 → ℝ) :
    sphereSupNorm f = sSup (Set.range fun u ↦ |f u|) := rfl

/-- `sphereSupNorm f` is always nonnegative. -/
theorem sphereSupNorm_nonneg (f : sphere (0 : EuclideanSpace ℝ (Fin N)) 1 → ℝ) :
    0 ≤ sphereSupNorm f := by
  by_cases hne : (Set.range fun u ↦ |f u|).Nonempty
  · by_cases hbdd : BddAbove (Set.range fun u ↦ |f u|)
    · obtain ⟨_, u, rfl⟩ := hne; exact (abs_nonneg _).trans (le_csSup hbdd ⟨u, rfl⟩)
    · simp [sphereSupNorm_def, Real.sSup_of_not_bddAbove hbdd]
  · rw [Set.not_nonempty_iff_eq_empty] at hne; simp [sphereSupNorm_def, hne]

/-- Pointwise bound $|f(u)| \le \|f\|_\infty$ when $|f|$ is bounded above on $S^{N-1}$. -/
theorem abs_apply_le_sphereSupNorm_of_bddAbove
    {f : sphere (0 : EuclideanSpace ℝ (Fin N)) 1 → ℝ}
    (hf : BddAbove (Set.range fun u ↦ |f u|)) (u : sphere (0 : EuclideanSpace ℝ (Fin N)) 1) :
    |f u| ≤ sphereSupNorm f := le_csSup hf ⟨u, rfl⟩

/-- Any $L$-Lipschitz function ($L \ge 0$) on $S^{N-1}$ is continuous. -/
theorem continuous_of_sphere_lipschitz {f : sphere (0 : EuclideanSpace ℝ (Fin N)) 1 → ℝ}
    {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ x y : sphere (0 : EuclideanSpace ℝ (Fin N)) 1, |f x - f y| ≤ L * ‖x.1 - y.1‖) :
    Continuous f := by
  let K : NNReal := ⟨L, hL⟩
  exact (LipschitzWith.of_dist_le_mul (K := K) fun x y ↦ by
    change dist (f x) (f y) ≤ L * dist x y
    rw [Real.dist_eq, Subtype.dist_eq, dist_eq_norm]; exact hlip x y).continuous

/-- For continuous $f : S^{N-1} \to \mathbb{R}$, $|f|$ is bounded above. -/
theorem bddAbove_abs_range_of_continuous {f : sphere (0 : EuclideanSpace ℝ (Fin N)) 1 → ℝ}
    (hf : Continuous f) : BddAbove (Set.range fun u ↦ |f u|) := by
  have : CompactSpace (sphere (0 : EuclideanSpace ℝ (Fin N)) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  simpa [Set.image_univ] using (isCompact_univ.image hf.abs).bddAbove

/-- Pointwise bound $|f(u)| \le \|f\|_\infty$ for continuous $f$ on $S^{N-1}$. -/
theorem abs_apply_le_sphereSupNorm_of_continuous
    {f : sphere (0 : EuclideanSpace ℝ (Fin N)) 1 → ℝ} (hf : Continuous f)
    (u : sphere (0 : EuclideanSpace ℝ (Fin N)) 1) : |f u| ≤ sphereSupNorm f :=
  abs_apply_le_sphereSupNorm_of_bddAbove (bddAbove_abs_range_of_continuous hf) u

/-- Pointwise bound $|f(u)| \le \|f\|_\infty$ for Lipschitz $f$ on $S^{N-1}$. -/
theorem abs_apply_le_sphereSupNorm_of_lipschitz
    {f : sphere (0 : EuclideanSpace ℝ (Fin N)) 1 → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ x y : sphere (0 : EuclideanSpace ℝ (Fin N)) 1, |f x - f y| ≤ L * ‖x.1 - y.1‖)
    (u : sphere (0 : EuclideanSpace ℝ (Fin N)) 1) : |f u| ≤ sphereSupNorm f :=
  abs_apply_le_sphereSupNorm_of_continuous (continuous_of_sphere_lipschitz hL hlip) u

/-- Upper bound $\|f\|_\infty \le c$ from a uniform nonnegative pointwise bound $|f(u)| \le c$. -/
theorem sphereSupNorm_le_of_forall_abs_le
    {f : sphere (0 : EuclideanSpace ℝ (Fin N)) 1 → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ u, |f u| ≤ c) : sphereSupNorm f ≤ c := by
  by_cases hne : (Set.range fun u ↦ |f u|).Nonempty
  · exact csSup_le hne fun _ ⟨u, hu⟩ ↦ hu ▸ h u
  · rw [Set.not_nonempty_iff_eq_empty] at hne; simpa [sphereSupNorm_def, hne] using hc

/-- In positive dimension, the supremum norm of a constant function $c$ on $S^{N-1}$ is $|c|$. -/
theorem sphereSupNorm_const [NeZero N] (c : ℝ) :
    sphereSupNorm (fun _ : sphere (0 : EuclideanSpace ℝ (Fin N)) 1 ↦ c) = |c| := by
  obtain ⟨u₀, hu₀⟩ :=
    (NormedSpace.sphere_nonempty (E := EuclideanSpace ℝ (Fin N))).mpr (zero_le_one : (0 : ℝ) ≤ 1)
  exact le_antisymm
    (sphereSupNorm_le_of_forall_abs_le (abs_nonneg c) fun _ ↦ le_rfl)
    (le_csSup ⟨|c|, fun _ ⟨_, hr⟩ ↦ hr ▸ le_rfl⟩ ⟨⟨u₀, hu₀⟩, rfl⟩)

/-- The spherical supremum norm of $H_K|_{S^{N-1}}$ is at most `K.circumradius`. -/
theorem sphereSupNorm_innerSupportFun_le (K : ConvexBody (EuclideanSpace ℝ (Fin N))) :
    sphereSupNorm (fun u ↦ K.innerSupportFun u.1) ≤ K.circumradius :=
  sphereSupNorm_le_of_forall_abs_le K.circumradius_nonneg (abs_innerSupportFun_unit_le K)

section Quadrature

variable {m : ℕ} {u : Fin m → sphere (0 : EuclideanSpace ℝ (Fin N)) 1} {w : Fin m → ℝ} {ε : ℝ}

/-- A quadrature rule $\{(u_i, w_i)\}_{i=1}^m$ on $S^{N-1} \times [0, \infty)$ is
$\varepsilon$-accurate if every $L$-Lipschitz $f \colon S^{N-1} \to \mathbb{R}$ ($L \ge 0$)
satisfies $|\int_{S^{N-1}} f\,d\sigma - \sum_i f(u_i) w_i| \le \varepsilon (L + \|f\|_\infty)$. -/
def IsEpsilonAccurate (u : Fin m → sphere (0 : EuclideanSpace ℝ (Fin N)) 1)
    (w : Fin m → ℝ) (ε : ℝ) : Prop :=
  (∀ i, 0 ≤ w i) ∧
    ∀ (L : ℝ) (f : sphere (0 : EuclideanSpace ℝ (Fin N)) 1 → ℝ),
      0 ≤ L →
      (∀ x y : sphere (0 : EuclideanSpace ℝ (Fin N)) 1, |f x - f y| ≤ L * ‖x.1 - y.1‖) →
      |∫ x : sphere (0 : EuclideanSpace ℝ (Fin N)) 1, f x
          ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin N)) -
          ∑ i, f (u i) * w i| ≤ ε * (L + sphereSupNorm f)

/-- Definitional unfolding of `IsEpsilonAccurate`. -/
theorem isEpsilonAccurate_def (u : Fin m → sphere (0 : EuclideanSpace ℝ (Fin N)) 1)
    (w : Fin m → ℝ) (ε : ℝ) :
    IsEpsilonAccurate u w ε =
      ((∀ i, 0 ≤ w i) ∧
        ∀ (L : ℝ) (f : sphere (0 : EuclideanSpace ℝ (Fin N)) 1 → ℝ),
          0 ≤ L →
          (∀ x y : sphere (0 : EuclideanSpace ℝ (Fin N)) 1, |f x - f y| ≤ L * ‖x.1 - y.1‖) →
          |∫ x : sphere (0 : EuclideanSpace ℝ (Fin N)) 1, f x
              ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin N)) -
              ∑ i, f (u i) * w i| ≤ ε * (L + sphereSupNorm f)) := rfl

/-- Characterization of `IsEpsilonAccurate`. -/
@[simp, grind =]
theorem isEpsilonAccurate_iff :
    IsEpsilonAccurate u w ε ↔
      (∀ i, 0 ≤ w i) ∧
        ∀ (L : ℝ) (f : sphere (0 : EuclideanSpace ℝ (Fin N)) 1 → ℝ),
          0 ≤ L →
          (∀ x y : sphere (0 : EuclideanSpace ℝ (Fin N)) 1, |f x - f y| ≤ L * ‖x.1 - y.1‖) →
          |∫ x : sphere (0 : EuclideanSpace ℝ (Fin N)) 1, f x
              ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin N)) -
              ∑ i, f (u i) * w i| ≤ ε * (L + sphereSupNorm f) := Iff.rfl

/-- Every weight in an $\varepsilon$-accurate quadrature is nonnegative. -/
theorem IsEpsilonAccurate.weight_nonneg (h : IsEpsilonAccurate u w ε) (i : Fin m) : 0 ≤ w i :=
  h.1 i

/-- Integration error bound of an $\varepsilon$-accurate quadrature on an $L$-Lipschitz
function on $S^{N-1}$. -/
theorem IsEpsilonAccurate.abs_integral_sub_sum_le (h : IsEpsilonAccurate u w ε)
    {L : ℝ} {f : sphere (0 : EuclideanSpace ℝ (Fin N)) 1 → ℝ}
    (hL : 0 ≤ L) (hlip : ∀ x y, |f x - f y| ≤ L * ‖x.1 - y.1‖) :
    |∫ x : sphere (0 : EuclideanSpace ℝ (Fin N)) 1, f x
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin N)) -
        ∑ i, f (u i) * w i| ≤ ε * (L + sphereSupNorm f) := h.2 L f hL hlip

/-- The total weight of an $\varepsilon$-accurate quadrature differs from $1$ by at most
$\varepsilon$. -/
theorem IsEpsilonAccurate.sum_weights_sub_one_abs_le [NeZero N]
    (h : IsEpsilonAccurate u w ε) : |1 - ∑ i, w i| ≤ ε := by
  have h1 := h.2 0 (fun _ ↦ 1) le_rfl (fun _ _ ↦ by simp)
  rw [integral_const, probReal_univ, one_smul, sphereSupNorm_const, abs_one, zero_add, mul_one]
    at h1
  simpa only [one_mul] using h1

/-- Any $\varepsilon$-accurate quadrature in positive dimension has $\varepsilon \ge 0$. -/
theorem IsEpsilonAccurate.nonneg [NeZero N] (h : IsEpsilonAccurate u w ε) : 0 ≤ ε :=
  (abs_nonneg _).trans h.sum_weights_sub_one_abs_le

/-- The total weight of an $\varepsilon$-accurate quadrature is at most $1 + \varepsilon$. -/
theorem IsEpsilonAccurate.sum_weights_le [NeZero N] (h : IsEpsilonAccurate u w ε) :
    ∑ i, w i ≤ 1 + ε := by linarith [(neg_le_abs _).trans h.sum_weights_sub_one_abs_le]

/-- The total weight of an $\varepsilon$-accurate quadrature is at least $1 - \varepsilon$. -/
theorem IsEpsilonAccurate.one_sub_le_sum_weights [NeZero N] (h : IsEpsilonAccurate u w ε) :
    1 - ε ≤ ∑ i, w i := by linarith [(le_abs_self _).trans h.sum_weights_sub_one_abs_le]

/-- Integration error bound of an $\varepsilon$-accurate quadrature on $H_K|_{S^{N-1}}$. -/
theorem IsEpsilonAccurate.abs_meanRadius_sub_sum_le [NeZero N]
    (h : IsEpsilonAccurate u w ε) (K : ConvexBody (EuclideanSpace ℝ (Fin N))) :
    |K.meanRadius - ∑ i, w i * K.innerSupportFun (u i).1| ≤ 2 * ε * K.circumradius := by
  have hq := h.abs_integral_sub_sum_le K.circumradius_nonneg (innerSupportFun_unit_lipschitz K)
  have hsum : ∑ i, K.innerSupportFun (u i).1 * w i = ∑ i, w i * K.innerSupportFun (u i).1 :=
    Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [← ConvexBody.meanRadius_def, hsum] at hq
  calc |K.meanRadius - ∑ i, w i * K.innerSupportFun (u i).1|
      ≤ ε * (K.circumradius + sphereSupNorm (fun x ↦ K.innerSupportFun x.1)) := hq
    _ ≤ ε * (K.circumradius + K.circumradius) := by
        have := sphereSupNorm_innerSupportFun_le K; have hε := h.nonneg; gcongr
    _ = 2 * ε * K.circumradius := by ring

end Quadrature

/-- The dispersion $\mathrm{disp}(S) = \sup_{u \in S^{N-1}} \inf_{v \in S} \|u - v\|$. -/
def dispersion (S : Set (sphere (0 : EuclideanSpace ℝ (Fin N)) 1)) : ℝ :=
  sSup ((fun u : sphere (0 : EuclideanSpace ℝ (Fin N)) 1 ↦
    sInf ((fun v : sphere (0 : EuclideanSpace ℝ (Fin N)) 1 ↦ ‖u.1 - v.1‖) '' S)) '' Set.univ)

/-- Definitional unfolding of `dispersion`. -/
theorem dispersion_def (S : Set (sphere (0 : EuclideanSpace ℝ (Fin N)) 1)) :
    dispersion S =
      sSup ((fun u : sphere (0 : EuclideanSpace ℝ (Fin N)) 1 ↦
        sInf ((fun v : sphere (0 : EuclideanSpace ℝ (Fin N)) 1 ↦ ‖u.1 - v.1‖) '' S)) ''
          Set.univ) := rfl

private lemma norm_sub_le_two_on_sphere (u v : sphere (0 : EuclideanSpace ℝ (Fin N)) 1) :
    ‖u.1 - v.1‖ ≤ 2 := by
  calc ‖u.1 - v.1‖ ≤ ‖u.1‖ + ‖v.1‖ := norm_sub_le u.1 v.1
    _ = 1 + 1 := by rw [norm_eq_of_mem_sphere u, norm_eq_of_mem_sphere v]
    _ = 2 := one_add_one_eq_two

private lemma bddAbove_dispersion_range {S : Set (sphere (0 : EuclideanSpace ℝ (Fin N)) 1)}
    (hS : S.Nonempty) :
    BddAbove ((fun u : sphere (0 : EuclideanSpace ℝ (Fin N)) 1 ↦
      sInf ((fun v : sphere (0 : EuclideanSpace ℝ (Fin N)) 1 ↦ ‖u.1 - v.1‖) '' S)) ''
        Set.univ) := by
  obtain ⟨v₀, hv₀⟩ := hS
  refine ⟨2, ?_⟩
  rintro _ ⟨u, -, rfl⟩
  have hbdd : BddBelow ((fun v : sphere (0 : EuclideanSpace ℝ (Fin N)) 1 ↦ ‖u.1 - v.1‖) '' S) :=
    ⟨0, by rintro _ ⟨v, _, rfl⟩; exact norm_nonneg _⟩
  exact (csInf_le hbdd ⟨v₀, hv₀, rfl⟩).trans (norm_sub_le_two_on_sphere u v₀)

private lemma dispersion_nonneg_of_mem {S : Set (sphere (0 : EuclideanSpace ℝ (Fin N)) 1)}
    (hS : S.Nonempty) (s₀ : sphere (0 : EuclideanSpace ℝ (Fin N)) 1) :
    0 ≤ dispersion S := by
  have hinf : 0 ≤ sInf ((fun v : sphere (0 : EuclideanSpace ℝ (Fin N)) 1 ↦
      ‖s₀.1 - v.1‖) '' S) :=
    Real.sInf_nonneg (by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _)
  have hle : sInf ((fun v : sphere (0 : EuclideanSpace ℝ (Fin N)) 1 ↦ ‖s₀.1 - v.1‖) '' S) ≤
      dispersion S := by
    rw [dispersion_def]
    exact le_csSup (bddAbove_dispersion_range hS) ⟨s₀, mem_univ _, rfl⟩
  exact hinf.trans hle

/-- The dispersion of a nonempty subset of $S^{N-1}$ in positive dimension is nonnegative. -/
theorem dispersion_nonneg [NeZero N] {S : Set (sphere (0 : EuclideanSpace ℝ (Fin N)) 1)}
    (hS : S.Nonempty) : 0 ≤ dispersion S :=
  dispersion_nonneg_of_mem hS
    ⟨EuclideanSpace.single 0 1, mem_sphere_zero_iff_norm.mpr (by simp [PiLp.norm_single])⟩

/-- If every point of $S^{N-1}$ is within distance $\delta \ge 0$ of $S$, then
$\mathrm{disp}(S) \le \delta$. -/
theorem dispersion_le_of_forall_exists_norm_sub_le
    {S : Set (sphere (0 : EuclideanSpace ℝ (Fin N)) 1)} {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin N)) 1, ∃ v ∈ S, ‖x.1 - v.1‖ ≤ δ) :
    dispersion S ≤ δ := by
  rw [dispersion_def]
  by_cases hne : ((fun u : sphere (0 : EuclideanSpace ℝ (Fin N)) 1 ↦
      sInf ((fun v : sphere (0 : EuclideanSpace ℝ (Fin N)) 1 ↦ ‖u.1 - v.1‖) '' S)) ''
        Set.univ).Nonempty
  · refine csSup_le hne ?_
    rintro _ ⟨x, -, rfl⟩
    obtain ⟨v, hv, hxv⟩ := h x
    have hbdd : BddBelow ((fun w : sphere (0 : EuclideanSpace ℝ (Fin N)) 1 ↦
        ‖x.1 - w.1‖) '' S) := ⟨0, by rintro _ ⟨w, _, rfl⟩; exact norm_nonneg _⟩
    exact (csInf_le hbdd ⟨v, hv, rfl⟩).trans hxv
  · rw [Set.not_nonempty_iff_eq_empty] at hne; simpa [hne] using hδ

/-- The dispersion of any nonempty subset of $S^{N-1}$ is at most $2$. -/
theorem dispersion_le_two {S : Set (sphere (0 : EuclideanSpace ℝ (Fin N)) 1)} (hS : S.Nonempty) :
    dispersion S ≤ 2 :=
  let ⟨v₀, hv₀⟩ := hS
  dispersion_le_of_forall_exists_norm_sub_le zero_le_two fun x ↦
    ⟨v₀, hv₀, norm_sub_le_two_on_sphere x v₀⟩

/-- For any nonempty compact subset $S \subseteq S^{N-1}$ and $x \in S^{N-1}$, some $v \in S$
satisfies $\|x - v\| \le \mathrm{disp}(S)$. -/
theorem exists_mem_norm_sub_le_dispersion_of_isCompact
    {S : Set (sphere (0 : EuclideanSpace ℝ (Fin N)) 1)} (hS_cpt : IsCompact S)
    (hS_ne : S.Nonempty) (x : sphere (0 : EuclideanSpace ℝ (Fin N)) 1) :
    ∃ v ∈ S, ‖x.1 - v.1‖ ≤ dispersion S := by
  have himg_cpt : IsCompact ((fun v : sphere (0 : EuclideanSpace ℝ (Fin N)) 1 ↦
      ‖x.1 - v.1‖) '' S) := hS_cpt.image (by fun_prop)
  obtain ⟨_, ⟨v, hv, rfl⟩, hvmin⟩ := himg_cpt.exists_isMinOn (hS_ne.image _) continuousOn_id
  have hbdd : BddBelow ((fun w : sphere (0 : EuclideanSpace ℝ (Fin N)) 1 ↦ ‖x.1 - w.1‖) '' S) :=
    ⟨0, by rintro _ ⟨w, _, rfl⟩; exact norm_nonneg _⟩
  have hmin_eq : ‖x.1 - v.1‖ =
      sInf ((fun w : sphere (0 : EuclideanSpace ℝ (Fin N)) 1 ↦ ‖x.1 - w.1‖) '' S) :=
    le_antisymm (le_csInf (hS_ne.image _) fun _ hw ↦ hvmin hw) (csInf_le hbdd ⟨v, hv, rfl⟩)
  rw [dispersion_def]
  exact ⟨v, hv, hmin_eq.symm ▸ le_csSup (bddAbove_dispersion_range hS_ne) ⟨x, mem_univ _, rfl⟩⟩

/-- For any nonempty closed subset $S \subseteq S^{N-1}$ and $x \in S^{N-1}$, some $v \in S$
satisfies $\|x - v\| \le \mathrm{disp}(S)$. -/
theorem exists_mem_norm_sub_le_dispersion_of_isClosed
    {S : Set (sphere (0 : EuclideanSpace ℝ (Fin N)) 1)} (hS_cl : IsClosed S)
    (hS_ne : S.Nonempty) (x : sphere (0 : EuclideanSpace ℝ (Fin N)) 1) :
    ∃ v ∈ S, ‖x.1 - v.1‖ ≤ dispersion S := by
  have : CompactSpace (sphere (0 : EuclideanSpace ℝ (Fin N)) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  exact exists_mem_norm_sub_le_dispersion_of_isCompact hS_cl.isCompact hS_ne x

/-- For any nonempty finite direction grid $(u_i)_{i=1}^m$ in $S^{N-1}$ and $x \in S^{N-1}$,
some index $i$ satisfies $\|x - u_i\| \le \mathrm{disp}(\mathrm{range}(u))$. -/
theorem exists_norm_sub_le_dispersion {m : ℕ} [NeZero m]
    (u : Fin m → sphere (0 : EuclideanSpace ℝ (Fin N)) 1)
    (x : sphere (0 : EuclideanSpace ℝ (Fin N)) 1) :
    ∃ i : Fin m, ‖x.1 - (u i).1‖ ≤ dispersion (Set.range u) := by
  obtain ⟨v, ⟨i, rfl⟩, hxv⟩ := exists_mem_norm_sub_le_dispersion_of_isCompact
    (Set.finite_range u).isCompact (Set.range_nonempty u) x
  exact ⟨i, hxv⟩

end NumericalDefinitions

/-! ### 4. Continuous Problem, Discrete Problem, Linear Program, `BStar`, and `BPrime` -/

section ContourProblems

variable {N : ℕ} {C : sphere (0 : EuclideanSpace ℝ (Fin N)) 1 → ℝ}
variable {K : ConvexBody (EuclideanSpace ℝ (Fin N))}

/-- The feasible set $\mathcal{C}^\infty$ of convex bodies $K$ with $H_K(u) \ge C(u)$ on
$S^{N-1}$. -/
def contFeasible (C : sphere (0 : EuclideanSpace ℝ (Fin N)) 1 → ℝ) :
    Set (ConvexBody (EuclideanSpace ℝ (Fin N))) :=
  {K | ∀ u, C u ≤ K.innerSupportFun u.1}

/-- Definitional unfolding of `contFeasible`. -/
theorem contFeasible_def (C : sphere (0 : EuclideanSpace ℝ (Fin N)) 1 → ℝ) :
    contFeasible C = {K | ∀ u, C u ≤ K.innerSupportFun u.1} := rfl

/-- Membership criterion for `contFeasible`. -/
@[simp, grind =]
theorem mem_contFeasible : K ∈ contFeasible C ↔ ∀ u, C u ≤ K.innerSupportFun u.1 := Iff.rfl

/-- The optimal mean-radius value $V^{\mathrm{CP}}$ of the continuous contour problem. -/
def contOptVal (C : sphere (0 : EuclideanSpace ℝ (Fin N)) 1 → ℝ) : ℝ :=
  sInf (ConvexBody.meanRadius '' contFeasible C)

/-- Definitional unfolding of `contOptVal`. -/
theorem contOptVal_def (C : sphere (0 : EuclideanSpace ℝ (Fin N)) 1 → ℝ) :
    contOptVal C = sInf (ConvexBody.meanRadius '' contFeasible C) := rfl

/-- The $\gamma$-near-optimal solution set $\mathcal{C}^\gamma$ for the continuous problem. -/
def contNearOpt (C : sphere (0 : EuclideanSpace ℝ (Fin N)) 1 → ℝ) (γ : ℝ) :
    Set (ConvexBody (EuclideanSpace ℝ (Fin N))) :=
  {K ∈ contFeasible C | K.meanRadius - contOptVal C ≤ γ}

/-- Definitional unfolding of `contNearOpt`. -/
theorem contNearOpt_def (C : sphere (0 : EuclideanSpace ℝ (Fin N)) 1 → ℝ) (γ : ℝ) :
    contNearOpt C γ = {K ∈ contFeasible C | K.meanRadius - contOptVal C ≤ γ} := rfl

/-- Membership criterion for `contNearOpt`. -/
@[simp, grind =]
theorem mem_contNearOpt {γ : ℝ} :
    K ∈ contNearOpt C γ ↔ K ∈ contFeasible C ∧ K.meanRadius - contOptVal C ≤ γ := Iff.rfl

/-- For continuous $C$, the closed ball of radius $\|C\|_\infty$ lies in `contFeasible C`. -/
theorem closedBall_supNorm_mem_contFeasible (hC : Continuous C) :
    ConvexBody.closedBall (0 : EuclideanSpace ℝ (Fin N)) _ (sphereSupNorm_nonneg C) ∈
      contFeasible C := by
  intro u
  rw [ConvexBody.innerSupportFun_closedBall (sphereSupNorm_nonneg C),
    norm_eq_of_mem_sphere u, mul_one]
  exact (le_abs_self _).trans (abs_apply_le_sphereSupNorm_of_continuous hC u)

/-- For continuous $C$, `contFeasible C` is nonempty. -/
theorem contFeasible_nonempty_of_continuous (hC : Continuous C) : (contFeasible C).Nonempty :=
  ⟨ConvexBody.closedBall 0 _ (sphereSupNorm_nonneg C), closedBall_supNorm_mem_contFeasible hC⟩

/-- The image of `contFeasible C` under `ConvexBody.meanRadius` is bounded below by `0`. -/
theorem bddBelow_meanRadius_contFeasible (C : sphere (0 : EuclideanSpace ℝ (Fin N)) 1 → ℝ) :
    BddBelow (ConvexBody.meanRadius '' contFeasible C) :=
  ⟨0, fun _ ⟨K, _, hK⟩ ↦ hK ▸ meanRadius_nonneg K⟩

/-- The continuous optimal value `contOptVal C` is nonnegative. -/
theorem contOptVal_nonneg (C : sphere (0 : EuclideanSpace ℝ (Fin N)) 1 → ℝ) :
    0 ≤ contOptVal C := by
  by_cases hne : (ConvexBody.meanRadius '' contFeasible C).Nonempty
  · exact le_csInf hne fun _ ⟨K, _, hK⟩ ↦ hK ▸ meanRadius_nonneg K
  · rw [Set.not_nonempty_iff_eq_empty] at hne; simp [contOptVal_def, hne]

/-- Every continuously feasible body $K \in \mathcal{C}^\infty$ satisfies
$V^{\mathrm{CP}} \le L(K)$. -/
theorem contOptVal_le_meanRadius (hK : K ∈ contFeasible C) : contOptVal C ≤ K.meanRadius :=
  csInf_le (bddBelow_meanRadius_contFeasible C) ⟨K, hK, rfl⟩

/-- For continuous $C$ in positive dimension, $V^{\mathrm{CP}} \le \|C\|_\infty$. -/
theorem contOptVal_le_supNorm [NeZero N] (hC : Continuous C) :
    contOptVal C ≤ sphereSupNorm C := by
  have hle := contOptVal_le_meanRadius (closedBall_supNorm_mem_contFeasible hC)
  rwa [ConvexBody.meanRadius_closedBall (sphereSupNorm_nonneg C)] at hle

/-- The feasible set $\mathcal{D}^\infty(S)$ of $(S, C)$-valid convex bodies. -/
def discFeasible (C : sphere (0 : EuclideanSpace ℝ (Fin N)) 1 → ℝ)
    (S : Set (sphere (0 : EuclideanSpace ℝ (Fin N)) 1)) :
    Set (ConvexBody (EuclideanSpace ℝ (Fin N))) :=
  {K | ∀ u ∈ S, C u ≤ K.innerSupportFun u.1}

/-- Definitional unfolding of `discFeasible`. -/
theorem discFeasible_def (C : sphere (0 : EuclideanSpace ℝ (Fin N)) 1 → ℝ)
    (S : Set (sphere (0 : EuclideanSpace ℝ (Fin N)) 1)) :
    discFeasible C S = {K | ∀ u ∈ S, C u ≤ K.innerSupportFun u.1} := rfl

/-- Membership criterion for `discFeasible`. -/
@[simp, grind =]
theorem mem_discFeasible {S : Set (sphere (0 : EuclideanSpace ℝ (Fin N)) 1)} :
    K ∈ discFeasible C S ↔ ∀ u ∈ S, C u ≤ K.innerSupportFun u.1 := Iff.rfl

/-- Every continuously feasible body is discretely feasible on any subset $S$. -/
theorem contFeasible_subset_discFeasible (C : sphere (0 : EuclideanSpace ℝ (Fin N)) 1 → ℝ)
    (S : Set (sphere (0 : EuclideanSpace ℝ (Fin N)) 1)) :
    contFeasible C ⊆ discFeasible C S := fun _ hK u _ ↦ hK u

/-- For continuous $C$, the closed ball of radius $\|C\|_\infty$ lies in `discFeasible C S`. -/
theorem closedBall_supNorm_mem_discFeasible (hC : Continuous C)
    (S : Set (sphere (0 : EuclideanSpace ℝ (Fin N)) 1)) :
    ConvexBody.closedBall (0 : EuclideanSpace ℝ (Fin N)) _ (sphereSupNorm_nonneg C) ∈
      discFeasible C S :=
  contFeasible_subset_discFeasible C S (closedBall_supNorm_mem_contFeasible hC)

section DiscreteAndLP

variable {m : ℕ} {u : Fin m → sphere (0 : EuclideanSpace ℝ (Fin N)) 1} {w : Fin m → ℝ}
variable {p : Fin m → EuclideanSpace ℝ (Fin N)} {B : Fin m → ℝ}

/-- The discrete objective $\sum_{i=1}^m w_i H_K(u_i)$. -/
def discObj (u : Fin m → sphere (0 : EuclideanSpace ℝ (Fin N)) 1) (w : Fin m → ℝ)
    (K : ConvexBody (EuclideanSpace ℝ (Fin N))) : ℝ :=
  ∑ i, w i * K.innerSupportFun (u i).1

/-- Definitional unfolding of `discObj`. -/
theorem discObj_def (u : Fin m → sphere (0 : EuclideanSpace ℝ (Fin N)) 1) (w : Fin m → ℝ)
    (K : ConvexBody (EuclideanSpace ℝ (Fin N))) :
    discObj u w K = ∑ i, w i * K.innerSupportFun (u i).1 := rfl

/-- The optimal value $V^{\mathrm{DP}}$ of the discrete problem. -/
def discOptVal (C : sphere (0 : EuclideanSpace ℝ (Fin N)) 1 → ℝ)
    (u : Fin m → sphere (0 : EuclideanSpace ℝ (Fin N)) 1) (w : Fin m → ℝ) : ℝ :=
  sInf (discObj u w '' discFeasible C (Set.range u))

/-- Definitional unfolding of `discOptVal`. -/
theorem discOptVal_def (C : sphere (0 : EuclideanSpace ℝ (Fin N)) 1 → ℝ)
    (u : Fin m → sphere (0 : EuclideanSpace ℝ (Fin N)) 1) (w : Fin m → ℝ) :
    discOptVal C u w = sInf (discObj u w '' discFeasible C (Set.range u)) := rfl

/-- The $\gamma$-near-optimal discrete solution set $\mathcal{D}^\gamma$, using the intended
feasible set `discFeasible C (Set.range u)`. -/
def discNearOpt (C : sphere (0 : EuclideanSpace ℝ (Fin N)) 1 → ℝ)
    (u : Fin m → sphere (0 : EuclideanSpace ℝ (Fin N)) 1) (w : Fin m → ℝ) (γ : ℝ) :
    Set (ConvexBody (EuclideanSpace ℝ (Fin N))) :=
  {K ∈ discFeasible C (Set.range u) | discObj u w K - discOptVal C u w ≤ γ}

/-- Definitional unfolding of `discNearOpt`. -/
theorem discNearOpt_def (C : sphere (0 : EuclideanSpace ℝ (Fin N)) 1 → ℝ)
    (u : Fin m → sphere (0 : EuclideanSpace ℝ (Fin N)) 1) (w : Fin m → ℝ) (γ : ℝ) :
    discNearOpt C u w γ =
      {K ∈ discFeasible C (Set.range u) | discObj u w K - discOptVal C u w ≤ γ} := rfl

/-- Membership criterion for `discNearOpt`. -/
@[simp, grind =]
theorem mem_discNearOpt {γ : ℝ} :
    K ∈ discNearOpt C u w γ ↔
      K ∈ discFeasible C (Set.range u) ∧ discObj u w K - discOptVal C u w ≤ γ := Iff.rfl

/-- Lower bound on `discObj` over `discFeasible C (Set.range u)` for nonnegative weights. -/
theorem discObj_bddBelow_of_nonneg (hw : ∀ i, 0 ≤ w i)
    (hK : K ∈ discFeasible C (Set.range u)) : ∑ i, w i * C (u i) ≤ discObj u w K :=
  Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hK (u i) ⟨i, rfl⟩) (hw i)

/-- For nonnegative weights, the discrete objective image over `discFeasible` is bounded below. -/
theorem bddBelow_discObj_discFeasible (C : sphere (0 : EuclideanSpace ℝ (Fin N)) 1 → ℝ)
    (u : Fin m → sphere (0 : EuclideanSpace ℝ (Fin N)) 1) (hw : ∀ i, 0 ≤ w i) :
    BddBelow (discObj u w '' discFeasible C (Set.range u)) :=
  ⟨∑ i, w i * C (u i), fun _ ⟨_, hK, h⟩ ↦ h ▸ discObj_bddBelow_of_nonneg hw hK⟩

/-- Every discretely feasible body has discrete objective at least `discOptVal C u w`. -/
theorem discOptVal_le_discObj (hw : ∀ i, 0 ≤ w i) (hK : K ∈ discFeasible C (Set.range u)) :
    discOptVal C u w ≤ discObj u w K :=
  csInf_le (bddBelow_discObj_discFeasible C u hw) ⟨K, hK, rfl⟩

/-- Upper bound on `discOptVal` via the closed ball of radius $\|C\|_\infty$. -/
theorem discOptVal_le_sum_mul_supNorm (hC : Continuous C)
    (u : Fin m → sphere (0 : EuclideanSpace ℝ (Fin N)) 1) (hw : ∀ i, 0 ≤ w i) :
    discOptVal C u w ≤ (∑ i, w i) * sphereSupNorm C := by
  have hle := discOptVal_le_discObj hw (closedBall_supNorm_mem_discFeasible hC (Set.range u))
  have hball : discObj u w (ConvexBody.closedBall 0 _ (sphereSupNorm_nonneg C)) =
      (∑ i, w i) * sphereSupNorm C := by
    simp only [discObj_def, ConvexBody.innerSupportFun_closedBall (sphereSupNorm_nonneg C),
      norm_eq_of_mem_sphere, mul_one, Finset.sum_mul]
  exact hle.trans_eq hball

/-- Feasibility predicate for the discrete linear program. -/
def IsLPFeasible (C : sphere (0 : EuclideanSpace ℝ (Fin N)) 1 → ℝ)
    (u : Fin m → sphere (0 : EuclideanSpace ℝ (Fin N)) 1)
    (p : Fin m → EuclideanSpace ℝ (Fin N)) (B : Fin m → ℝ) : Prop :=
  (∀ i, C (u i) ≤ ⟪p i, (u i).1⟫_ℝ) ∧ ∀ i j, ⟪p i, (u j).1⟫_ℝ ≤ B j

/-- Definitional unfolding of `IsLPFeasible`. -/
theorem isLPFeasible_def (C : sphere (0 : EuclideanSpace ℝ (Fin N)) 1 → ℝ)
    (u : Fin m → sphere (0 : EuclideanSpace ℝ (Fin N)) 1)
    (p : Fin m → EuclideanSpace ℝ (Fin N)) (B : Fin m → ℝ) :
    IsLPFeasible C u p B =
      ((∀ i, C (u i) ≤ ⟪p i, (u i).1⟫_ℝ) ∧ ∀ i j, ⟪p i, (u j).1⟫_ℝ ≤ B j) := rfl

/-- Characterization of `IsLPFeasible`. -/
@[simp, grind =]
theorem isLPFeasible_iff :
    IsLPFeasible C u p B ↔
      (∀ i, C (u i) ≤ ⟪p i, (u i).1⟫_ℝ) ∧ ∀ i j, ⟪p i, (u j).1⟫_ℝ ≤ B j := Iff.rfl

/-- Objective function $\sum_{i=1}^m w_i B_i$ of the discrete linear program. -/
def lpObj (w : Fin m → ℝ) (B : Fin m → ℝ) : ℝ := ∑ i, w i * B i

/-- Definitional unfolding of `lpObj`. -/
theorem lpObj_def (w : Fin m → ℝ) (B : Fin m → ℝ) : lpObj w B = ∑ i, w i * B i := rfl

/-- Optimality predicate for the discrete linear program. -/
def IsLPOptimal (C : sphere (0 : EuclideanSpace ℝ (Fin N)) 1 → ℝ)
    (u : Fin m → sphere (0 : EuclideanSpace ℝ (Fin N)) 1) (w : Fin m → ℝ)
    (p : Fin m → EuclideanSpace ℝ (Fin N)) (B : Fin m → ℝ) : Prop :=
  IsLPFeasible C u p B ∧ ∀ p' B', IsLPFeasible C u p' B' → lpObj w B ≤ lpObj w B'

/-- Definitional unfolding of `IsLPOptimal`. -/
theorem isLPOptimal_def (C : sphere (0 : EuclideanSpace ℝ (Fin N)) 1 → ℝ)
    (u : Fin m → sphere (0 : EuclideanSpace ℝ (Fin N)) 1) (w : Fin m → ℝ)
    (p : Fin m → EuclideanSpace ℝ (Fin N)) (B : Fin m → ℝ) :
    IsLPOptimal C u w p B =
      (IsLPFeasible C u p B ∧ ∀ p' B', IsLPFeasible C u p' B' → lpObj w B ≤ lpObj w B') := rfl

/-- Characterization of `IsLPOptimal`. -/
@[simp, grind =]
theorem isLPOptimal_iff :
    IsLPOptimal C u w p B ↔
      IsLPFeasible C u p B ∧ ∀ p' B', IsLPFeasible C u p' B' → lpObj w B ≤ lpObj w B' := Iff.rfl

private lemma lpFeasible_const_radius {M : ℝ} (hM : 0 ≤ M) (hC : ∀ i, C (u i) ≤ M) :
    IsLPFeasible C u (fun i ↦ M • (u i).1) (fun _ ↦ M) := by
  refine ⟨fun i ↦ ?_, fun i j ↦ ?_⟩
  · rw [real_inner_smul_left, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow, mul_one]
    exact hC i
  · rw [real_inner_smul_left]
    have h := real_inner_le_norm (u i).1 (u j).1
    rw [norm_eq_of_mem_sphere (u i), norm_eq_of_mem_sphere (u j), mul_one] at h
    exact mul_le_of_le_one_right hM h

/-- Explicit feasible LP solution $p_i = \|C\|_\infty u_i$, $B_i = \|C\|_\infty$ for continuous
$C$. -/
theorem lpFeasible_of_continuous (hC : Continuous C)
    (u : Fin m → sphere (0 : EuclideanSpace ℝ (Fin N)) 1) :
    IsLPFeasible C u (fun i ↦ sphereSupNorm C • (u i).1) (fun _ ↦ sphereSupNorm C) :=
  lpFeasible_const_radius (sphereSupNorm_nonneg C) fun i ↦
    (le_abs_self _).trans (abs_apply_le_sphereSupNorm_of_continuous hC (u i))

private theorem exists_isLPFeasible (C : sphere (0 : EuclideanSpace ℝ (Fin N)) 1 → ℝ)
    (u : Fin m → sphere (0 : EuclideanSpace ℝ (Fin N)) 1) :
    ∃ p B, IsLPFeasible C u p B :=
  ⟨_, _, lpFeasible_const_radius (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) fun i ↦
    (le_abs_self _).trans (Finset.single_le_sum (f := fun k ↦ |C (u k)|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i))⟩

/-- Universal lower bound on the LP objective for nonnegative weights. -/
theorem lpObj_bddBelow (hw : ∀ i, 0 ≤ w i) (hpB : IsLPFeasible C u p B) :
    ∑ i, w i * C (u i) ≤ lpObj w B :=
  Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ((hpB.1 i).trans (hpB.2 i i)) (hw i)

/-- Any optimal LP solution forces every objective weight to be nonnegative. -/
theorem IsLPOptimal.nonneg_weights (hopt : IsLPOptimal C u w p B) (i : Fin m) : 0 ≤ w i := by
  let B' : Fin m → ℝ := Function.update B i (B i + 1)
  have hpB' : IsLPFeasible C u p B' := ⟨hopt.1.1, fun a j ↦ by
    by_cases hj : j = i
    · subst hj; simpa [B'] using (hopt.1.2 a j).trans (by linarith)
    · simpa [B', Function.update_of_ne hj] using hopt.1.2 a j⟩
  have hle := hopt.2 p B' hpB'
  have hobj : lpObj w B' = lpObj w B + w i := by
    simp only [lpObj_def, B']
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase Finset.univ (fun j ↦ w j * B j) (Finset.mem_univ i)]
    simp only [Function.update_self]
    have hrest : ∑ j ∈ Finset.univ.erase i, w j * Function.update B i (B i + 1) j =
        ∑ j ∈ Finset.univ.erase i, w j * B j :=
      Finset.sum_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hrest]; ring
  linarith

/-- Unconditional existence of an optimal LP solution whenever all weights are nonnegative. -/
theorem exists_isLPOptimal (C : sphere (0 : EuclideanSpace ℝ (Fin N)) 1 → ℝ)
    (u : Fin m → sphere (0 : EuclideanSpace ℝ (Fin N)) 1) (hw : ∀ i, 0 ≤ w i) :
    ∃ p B, IsLPOptimal C u w p B := by
  classical
  let pack : (Fin m → EuclideanSpace ℝ (Fin N)) → (Fin m → ℝ) →
      ((Fin m × Fin N) ⊕ Fin m → ℝ) := fun p B ↦ Sum.elim (fun ik ↦ p ik.1 ik.2) B
  let unpackP : ((Fin m × Fin N) ⊕ Fin m → ℝ) → Fin m → EuclideanSpace ℝ (Fin N) :=
    fun x i ↦ (EuclideanSpace.equiv (Fin N) ℝ).symm (fun k ↦ x (.inl (i, k)))
  let unpackB : ((Fin m × Fin N) ⊕ Fin m → ℝ) → Fin m → ℝ := fun x j ↦ x (.inr j)
  let A : Matrix (Fin m ⊕ (Fin m × Fin m)) ((Fin m × Fin N) ⊕ Fin m) ℝ :=
    Matrix.of fun row col ↦ match row, col with
      | .inl i, .inl (i', k) => if i = i' then (u i).1 k else 0
      | .inl _, .inr _ => 0
      | .inr (i, j), .inl (i', k) => if i = i' then -((u j).1 k) else 0
      | .inr (_, j), .inr j' => if j = j' then 1 else 0
  let b : Fin m ⊕ (Fin m × Fin m) → ℝ := Sum.elim (fun i ↦ C (u i)) (fun _ ↦ 0)
  let c : (Fin m × Fin N) ⊕ Fin m → ℝ := Sum.elim (fun _ ↦ 0) w
  have hinner_eq : ∀ x i j,
      ⟪unpackP x i, (u j).1⟫_ℝ = ∑ k : Fin N, (u j).1 k * x (.inl (i, k)) := fun x i j ↦ by
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [unpackP, RCLike.inner_apply, conj_trivial]
  have hmulVec_inl : ∀ x i, (A *ᵥ x) (.inl i) = ⟪unpackP x i, (u i).1⟫_ℝ := fun x i ↦ by
    rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type]
    have h1 : ∑ a : Fin m, ∑ k : Fin N, A (.inl i) (.inl (a, k)) * x (.inl (a, k)) =
        ∑ k : Fin N, (u i).1 k * x (.inl (i, k)) := by
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
      · simp [A]
      · intro a _ ha; simp [A, ha.symm]
    rw [h1, show ∑ j : Fin m, A (.inl i) (.inr j) * x (.inr j) = 0 by simp [A], add_zero,
      hinner_eq]
  have hmulVec_inr : ∀ x i j,
      (A *ᵥ x) (.inr (i, j)) = unpackB x j - ⟪unpackP x i, (u j).1⟫_ℝ := fun x i j ↦ by
    rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type]
    have h1 : ∑ a : Fin m, ∑ k : Fin N,
        A (.inr (i, j)) (.inl (a, k)) * x (.inl (a, k)) =
        -∑ k : Fin N, (u j).1 k * x (.inl (i, k)) := by
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
      · simp [A, Finset.sum_neg_distrib]
      · intro a _ ha; simp [A, ha.symm]
    have h2 : ∑ j' : Fin m, A (.inr (i, j)) (.inr j') * x (.inr j') = x (.inr j) := by
      rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
      · simp [A]
      · intro j' _ hj'; simp [A, hj'.symm]
    rw [h1, h2, hinner_eq]; dsimp only [unpackB]; ring
  have hfeas_iff : ∀ x, LinearProgramming.IsUnrestrictedIneqPrimalFeasible A b x ↔
      IsLPFeasible C u (unpackP x) (unpackB x) := fun x ↦ by
    rw [LinearProgramming.isUnrestrictedIneqPrimalFeasible_iff, Sum.forall, Prod.forall]
    exact and_congr (forall_congr' fun i ↦ by rw [hmulVec_inl]; simp [b])
      (forall₂_congr fun i j ↦ by rw [hmulVec_inr]; simp [b, sub_nonneg])
  have hobj_eq : ∀ x, c ⬝ᵥ x = lpObj w (unpackB x) := fun x ↦ by
    rw [dotProduct, Fintype.sum_sum_type]; simp [c, lpObj_def, unpackB]
  have hunpackP : ∀ p B, unpackP (pack p B) = p := fun p B ↦ by ext i k; simp [unpackP, pack]
  have hunpackB : ∀ p B, unpackB (pack p B) = B := fun p B ↦ by ext j; simp [unpackB, pack]
  obtain ⟨p₀, B₀, hpB₀⟩ := exists_isLPFeasible C u
  have hP : ∃ x, LinearProgramming.IsUnrestrictedIneqPrimalFeasible A b x :=
    ⟨pack p₀ B₀, (hfeas_iff _).mpr (by rwa [hunpackP, hunpackB])⟩
  have hbdd : BddBelow ((c ⬝ᵥ ·) ''
      {x | LinearProgramming.IsUnrestrictedIneqPrimalFeasible A b x}) := by
    refine ⟨∑ i, w i * C (u i), ?_⟩
    rintro _ ⟨x, hx, rfl⟩; dsimp only; rw [hobj_eq]; exact lpObj_bddBelow hw ((hfeas_iff x).mp hx)
  obtain ⟨x, _, hx_opt, _, _⟩ :=
    LinearProgramming.exists_isUnrestrictedIneqPrimalOptimal_and_dualOptimal_of_bddBelow hP hbdd
  refine ⟨unpackP x, unpackB x, (hfeas_iff x).mp hx_opt.1, fun p' B' hpB' ↦ ?_⟩
  have hx' : LinearProgramming.IsUnrestrictedIneqPrimalFeasible A b (pack p' B') := by
    rw [hfeas_iff, hunpackP, hunpackB]; exact hpB'
  have hle := hx_opt.2 (pack p' B') hx'
  rwa [hobj_eq, hobj_eq, hunpackB] at hle

/-! #### Inner Polyhedral Construction `BStar` -/

/-- The inner polyhedral contour $\mathcal{B}^* = \mathrm{conv}\{p_i\}_{i=1}^m$. -/
def BStar [NeZero m] (p : Fin m → EuclideanSpace ℝ (Fin N)) :
    ConvexBody (EuclideanSpace ℝ (Fin N)) where
  carrier := convexHull ℝ (Set.range p)
  convex' := convex_convexHull ℝ (Set.range p)
  isCompact' := (Set.finite_range p).isCompact.convexHull
  nonempty' := (Set.range_nonempty p).convexHull

/-- Definitional unfolding of `BStar`. -/
theorem BStar_def [NeZero m] (p : Fin m → EuclideanSpace ℝ (Fin N)) :
    (BStar p : Set (EuclideanSpace ℝ (Fin N))) = convexHull ℝ (Set.range p) := rfl

/-- Underlying set of `BStar p`. -/
@[simp, grind =]
theorem coe_BStar [NeZero m] (p : Fin m → EuclideanSpace ℝ (Fin N)) :
    (BStar p : Set (EuclideanSpace ℝ (Fin N))) = convexHull ℝ (Set.range p) := rfl

/-- Membership criterion for `BStar p`. -/
@[simp, grind =]
theorem mem_BStar [NeZero m] {x : EuclideanSpace ℝ (Fin N)} :
    x ∈ BStar p ↔ x ∈ convexHull ℝ (Set.range p) := Iff.rfl

/-- Every vertex $p_i$ belongs to `BStar p`. -/
theorem mem_BStar_of_idx [NeZero m] (p : Fin m → EuclideanSpace ℝ (Fin N)) (i : Fin m) :
    p i ∈ BStar p := subset_convexHull ℝ (Set.range p) ⟨i, rfl⟩

/-- Lower bound $\langle p_i, v \rangle \le H_{\mathcal{B}^*}(v)$ for every index $i$. -/
theorem inner_le_innerSupportFun_BStar [NeZero m]
    (p : Fin m → EuclideanSpace ℝ (Fin N)) (v : EuclideanSpace ℝ (Fin N)) (i : Fin m) :
    ⟪p i, v⟫_ℝ ≤ (BStar p).innerSupportFun v :=
  (BStar p).inner_le_innerSupportFun v (mem_BStar_of_idx p i)

/-- Support-function upper-bound characterization for `BStar p`. -/
theorem innerSupportFun_BStar_le_iff [NeZero m]
    {v : EuclideanSpace ℝ (Fin N)} {c : ℝ} :
    (BStar p).innerSupportFun v ≤ c ↔ ∀ i, ⟪p i, v⟫_ℝ ≤ c := by
  refine ⟨fun h i ↦ (inner_le_innerSupportFun_BStar p v i).trans h, fun h ↦ ?_⟩
  rw [ConvexBody.innerSupportFun_le_iff]
  have hsub : convexHull ℝ (Set.range p) ⊆ halfspaceLe v c := by
    refine convexHull_min ?_ (convex_halfspaceLe v c)
    rintro _ ⟨i, rfl⟩; rw [mem_halfspaceLe, real_inner_comm]; exact h i
  intro x hx; rw [real_inner_comm]; exact hsub hx

/-- The support function of `BStar p` equals $\sup_i \langle p_i, v \rangle$. -/
theorem innerSupportFun_BStar_eq_iSup [NeZero m]
    (p : Fin m → EuclideanSpace ℝ (Fin N)) (v : EuclideanSpace ℝ (Fin N)) :
    (BStar p).innerSupportFun v = ⨆ i : Fin m, ⟪p i, v⟫_ℝ := by
  refine le_antisymm ?_ (ciSup_le fun i ↦ inner_le_innerSupportFun_BStar p v i)
  rw [innerSupportFun_BStar_le_iff]
  exact fun i ↦ le_ciSup (Finite.bddAbove_range fun i : Fin m ↦ ⟪p i, v⟫_ℝ) i

/-- For any LP-feasible $(p, B)$, `BStar p` is discretely feasible. -/
theorem BStar_mem_discFeasible [NeZero m] (hpB : IsLPFeasible C u p B) :
    BStar p ∈ discFeasible C (Set.range u) := by
  rintro _ ⟨i, rfl⟩; exact (hpB.1 i).trans (inner_le_innerSupportFun_BStar p (u i).1 i)

/-- For any LP-feasible $(p, B)$, $H_{\mathcal{B}^*}(u_i) \le B_i$ for all $i$. -/
theorem innerSupportFun_BStar_le_of_isLPFeasible [NeZero m]
    (hpB : IsLPFeasible C u p B) (i : Fin m) :
    (BStar p).innerSupportFun (u i).1 ≤ B i :=
  innerSupportFun_BStar_le_iff.mpr fun j ↦ hpB.2 j i

/-- For an optimal LP solution $(p^*, B^*)$, $H_{\mathcal{B}^*}(u_i) = B^*_i$ whenever
$w_i > 0$. -/
theorem innerSupportFun_BStar_eq_of_isLPOptimal [NeZero m]
    (hopt : IsLPOptimal C u w p B) {i : Fin m} (hwi : 0 < w i) :
    (BStar p).innerSupportFun (u i).1 = B i := by
  let B' : Fin m → ℝ := fun j ↦ (BStar p).innerSupportFun (u j).1
  have hpB' : IsLPFeasible C u p B' :=
    ⟨hopt.1.1, fun a j ↦ inner_le_innerSupportFun_BStar p (u j).1 a⟩
  have hle_j : ∀ j, B' j ≤ B j := fun j ↦ innerSupportFun_BStar_le_of_isLPFeasible hopt.1 j
  have hw := hopt.nonneg_weights
  have hsum_le : lpObj w B' ≤ lpObj w B :=
    Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hle_j j) (hw j)
  have hsum_eq : lpObj w B = lpObj w B' := le_antisymm (hopt.2 p B' hpB') hsum_le
  have hdiff_zero : ∑ j : Fin m, w j * (B j - B' j) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← lpObj_def, hsum_eq, sub_self]
  have hterm_zero : ∀ j ∈ Finset.univ, w j * (B j - B' j) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      mul_nonneg (hw j) (sub_nonneg.mpr (hle_j j))).mp hdiff_zero
  rcases mul_eq_zero.mp (hterm_zero i (Finset.mem_univ i)) with hwi0 | hB
  · exact absurd hwi0 hwi.ne'
  · exact (sub_eq_zero.mp hB).symm

/-- For an optimal LP solution $(p^*, B^*)$, `discObj u w (BStar p*) = lpObj w B*`. -/
theorem discObj_BStar_eq_lpObj_of_isLPOptimal [NeZero m] (hopt : IsLPOptimal C u w p B) :
    discObj u w (BStar p) = lpObj w B := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases (hopt.nonneg_weights i).eq_or_lt with hwi | hwi
  · simp [← hwi]
  · rw [innerSupportFun_BStar_eq_of_isLPOptimal hopt hwi]

/-- The discrete optimal value equals the infimum of the LP objective over LP-feasible tuples
when weights are nonnegative. -/
theorem discOptVal_eq_sInf_lpObj (C : sphere (0 : EuclideanSpace ℝ (Fin N)) 1 → ℝ)
    (u : Fin m → sphere (0 : EuclideanSpace ℝ (Fin N)) 1) (hw : ∀ i, 0 ≤ w i) :
    discOptVal C u w = sInf {r : ℝ | ∃ p B, IsLPFeasible C u p B ∧ lpObj w B = r} := by
  have hbdd_lp : BddBelow {r : ℝ | ∃ p B, IsLPFeasible C u p B ∧ lpObj w B = r} :=
    ⟨∑ i, w i * C (u i), fun _ ⟨_, _, hpB, hr⟩ ↦ hr ▸ lpObj_bddBelow hw hpB⟩
  have hle_right : sInf {r : ℝ | ∃ p B, IsLPFeasible C u p B ∧ lpObj w B = r} ≤
      discOptVal C u w := by
    have hK_ne : (discObj u w '' discFeasible C (Set.range u)).Nonempty := by
      obtain ⟨p₀, _, hpB₀⟩ := exists_isLPFeasible C u
      cases m with
      | zero => exact ⟨0, 0, fun _ h ↦ by simp at h, by simp [discObj_def]⟩
      | succ k => exact ⟨_, BStar p₀, BStar_mem_discFeasible hpB₀, rfl⟩
    refine le_csInf hK_ne ?_
    rintro _ ⟨K, hK, rfl⟩
    let p' : Fin m → EuclideanSpace ℝ (Fin N) := fun i ↦
      Classical.choose (K.exists_mem_inner_eq_innerSupportFun (u i).1)
    let B' : Fin m → ℝ := fun i ↦ K.innerSupportFun (u i).1
    have hp' : ∀ i, p' i ∈ K ∧ ⟪p' i, (u i).1⟫_ℝ = B' i := fun i ↦
      Classical.choose_spec (K.exists_mem_inner_eq_innerSupportFun (u i).1)
    exact csInf_le hbdd_lp ⟨p', B', ⟨fun i ↦ (hK (u i) ⟨i, rfl⟩).trans_eq (hp' i).2.symm,
      fun i j ↦ K.inner_le_innerSupportFun (u j).1 (hp' i).1⟩, rfl⟩
  have hle_left : discOptVal C u w ≤
      sInf {r : ℝ | ∃ p B, IsLPFeasible C u p B ∧ lpObj w B = r} := by
    obtain ⟨p₀, B₀, hpB₀⟩ := exists_isLPFeasible C u
    refine le_csInf ⟨lpObj w B₀, p₀, B₀, hpB₀, rfl⟩ ?_
    rintro _ ⟨p', B', hpB', rfl⟩
    cases m with
    | zero =>
      have h0 : (0 : ConvexBody (EuclideanSpace ℝ (Fin N))) ∈ discFeasible C (Set.range u) :=
        fun _ ⟨i, _⟩ ↦ Fin.elim0 i
      simpa [discObj_def, lpObj_def] using discOptVal_le_discObj hw h0
    | succ k =>
      exact (discOptVal_le_discObj hw (BStar_mem_discFeasible hpB')).trans
        (Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (innerSupportFun_BStar_le_of_isLPFeasible hpB' i) (hw i))
  exact le_antisymm hle_left hle_right

/-- For an optimal LP solution $(p, B)$, `lpObj w B = discOptVal C u w`. -/
theorem IsLPOptimal.lpObj_eq_discOptVal (hopt : IsLPOptimal C u w p B) :
    lpObj w B = discOptVal C u w := by
  rw [discOptVal_eq_sInf_lpObj C u hopt.nonneg_weights]
  exact le_antisymm
    (le_csInf ⟨lpObj w B, p, B, hopt.1, rfl⟩ fun _ ⟨p', B', hpB', hr⟩ ↦ hr ▸ hopt.2 p' B' hpB')
    (csInf_le ⟨lpObj w B, fun _ ⟨p', B', hpB', hr⟩ ↦ hr ▸ hopt.2 p' B' hpB'⟩ ⟨p, B, hopt.1, rfl⟩)

/-- For an optimal LP solution $(p^*, B^*)$, $V^{\mathrm{DP}} = \sum_i w_i H_{\mathcal{B}^*}(u_i)$.
-/
theorem discOptVal_eq_discObj_BStar [NeZero m] (hopt : IsLPOptimal C u w p B) :
    discOptVal C u w = discObj u w (BStar p) := by
  rw [discObj_BStar_eq_lpObj_of_isLPOptimal hopt, hopt.lpObj_eq_discOptVal]

/-- For an optimal LP solution $(p^*, B^*)$, `BStar p*` lies in `discNearOpt C u w 0`. -/
theorem BStar_mem_discNearOpt_zero [NeZero m] (hopt : IsLPOptimal C u w p B) :
    BStar p ∈ discNearOpt C u w 0 :=
  ⟨BStar_mem_discFeasible hopt.1, by rw [discOptVal_eq_discObj_BStar hopt, sub_self]⟩

/-! #### Outer Polyhedral Construction `BPrime` -/

/-- The half-space intersection $\mathcal{B}' = \bigcap_{i=1}^m \Pi^-(u_i, B_i)$. -/
def BPrime (u : Fin m → sphere (0 : EuclideanSpace ℝ (Fin N)) 1) (B : Fin m → ℝ) :
    Set (EuclideanSpace ℝ (Fin N)) :=
  ⋂ i : Fin m, halfspaceLe (u i).1 (B i)

/-- Definitional unfolding of `BPrime`. -/
theorem BPrime_def (u : Fin m → sphere (0 : EuclideanSpace ℝ (Fin N)) 1) (B : Fin m → ℝ) :
    BPrime u B = ⋂ i : Fin m, halfspaceLe (u i).1 (B i) := rfl

/-- Membership criterion for `BPrime`. -/
@[simp, grind =]
theorem mem_BPrime {x : EuclideanSpace ℝ (Fin N)} :
    x ∈ BPrime u B ↔ ∀ i, ⟪(u i).1, x⟫_ℝ ≤ B i := by simp [BPrime_def]

/-- `BPrime u B` is convex. -/
theorem convex_BPrime (u : Fin m → sphere (0 : EuclideanSpace ℝ (Fin N)) 1) (B : Fin m → ℝ) :
    Convex ℝ (BPrime u B) := convex_iInter fun i ↦ convex_halfspaceLe (u i).1 (B i)

/-- `BPrime u B` is closed. -/
theorem isClosed_BPrime (u : Fin m → sphere (0 : EuclideanSpace ℝ (Fin N)) 1) (B : Fin m → ℝ) :
    IsClosed (BPrime u B) := isClosed_iInter fun i ↦ isClosed_halfspaceLe (u i).1 (B i)

/-- For any LP-feasible $(p, B)$ with $m \ge 1$, `BPrime u B` is nonempty. -/
theorem BPrime_nonempty_of_isLPFeasible [NeZero m] (hpB : IsLPFeasible C u p B) :
    (BPrime u B).Nonempty :=
  ⟨p 0, mem_BPrime.mpr fun j ↦ by rw [real_inner_comm]; exact hpB.2 0 j⟩

/-- For any LP-feasible $(p, B)$ with $m \ge 1$, `BStar p` is contained in `BPrime u B`. -/
theorem coe_BStar_subset_BPrime [NeZero m] (hpB : IsLPFeasible C u p B) :
    (BStar p : Set (EuclideanSpace ℝ (Fin N))) ⊆ BPrime u B := by
  refine convexHull_min ?_ (convex_BPrime u B)
  rintro _ ⟨i, rfl⟩
  exact mem_BPrime.mpr fun j ↦ by rw [real_inner_comm]; exact hpB.2 i j

private lemma continuous_finset_sup' {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    (hs : s.Nonempty) (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x ↦ s.sup' hs (fun i ↦ f i x) := by
  classical
  induction s using Finset.induction with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert a t _ ih =>
    rcases t.eq_empty_or_nonempty with rfl | ht
    · simpa using hf a (Finset.mem_singleton_self a)
    · have heq : (fun x ↦ (insert a t).sup' hs (fun i ↦ f i x)) =
          fun x ↦ max (f a x) (t.sup' ht (fun i ↦ f i x)) := by ext x; exact Finset.sup'_insert ht _
      rw [heq]
      exact (hf a (Finset.mem_insert_self a t)).max
        (ih ht fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Under positive spanning $\forall v \in S^{N-1},\, \exists i,\, \langle v, u_i \rangle > 0$,
`BPrime u B` is compact. -/
theorem isCompact_BPrime (u : Fin m → sphere (0 : EuclideanSpace ℝ (Fin N)) 1) (B : Fin m → ℝ)
    (hspan : ∀ v : sphere (0 : EuclideanSpace ℝ (Fin N)) 1, ∃ i : Fin m, 0 < ⟪v.1, (u i).1⟫_ℝ) :
    IsCompact (BPrime u B) := by
  rcases subsingleton_or_nontrivial (EuclideanSpace ℝ (Fin N)) with hsub | hnt
  · exact (Set.toFinite (BPrime u B)).isCompact
  · obtain ⟨v₀, hv₀⟩ :=
      (NormedSpace.sphere_nonempty (E := EuclideanSpace ℝ (Fin N))).mpr (zero_le_one : (0 : ℝ) ≤ 1)
    obtain ⟨i₀, _⟩ := hspan ⟨v₀, hv₀⟩
    have hm : (Finset.univ : Finset (Fin m)).Nonempty := ⟨i₀, Finset.mem_univ i₀⟩
    let φ : sphere (0 : EuclideanSpace ℝ (Fin N)) 1 → ℝ :=
      fun v ↦ Finset.univ.sup' hm fun i ↦ ⟪v.1, (u i).1⟫_ℝ
    have hφ_cont : Continuous φ := continuous_finset_sup' Finset.univ hm _ fun i _ ↦
      continuous_subtype_val.inner continuous_const
    have hs_cpt : IsCompact (Set.univ : Set (sphere (0 : EuclideanSpace ℝ (Fin N)) 1)) := by
      have := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : EuclideanSpace ℝ (Fin N)) 1)
      exact isCompact_univ
    obtain ⟨v₁, -, hv₁⟩ := hs_cpt.exists_isMinOn ⟨⟨v₀, hv₀⟩, mem_univ _⟩ hφ_cont.continuousOn
    obtain ⟨i₁, hi₁⟩ := hspan v₁
    have hc_pos : 0 < φ v₁ :=
      hi₁.trans_le (Finset.le_sup' (fun i ↦ ⟪v₁.1, (u i).1⟫_ℝ) (Finset.mem_univ i₁))
    let M : ℝ := max 0 (Finset.univ.sup' hm B)
    have hsub_ball : BPrime u B ⊆ Metric.closedBall 0 (M / φ v₁) := by
      intro x hx
      rw [mem_closedBall_zero_iff]
      by_cases hx0 : x = 0
      · simpa [hx0] using div_nonneg (le_max_left 0 _) hc_pos.le
      · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
        let vx : sphere (0 : EuclideanSpace ℝ (Fin N)) 1 :=
          ⟨‖x‖⁻¹ • x, by
            rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le),
              inv_mul_cancel₀ hx_pos.ne']⟩
        obtain ⟨i, _, hi_eq⟩ := Finset.exists_mem_eq_sup' hm (fun i ↦ ⟪vx.1, (u i).1⟫_ℝ)
        have hc_le : φ v₁ ≤ ⟪vx.1, (u i).1⟫_ℝ := by simpa [φ, ← hi_eq] using hv₁ (mem_univ vx)
        have hx_le : φ v₁ * ‖x‖ ≤ B i := by
          have h1 := mul_le_mul_of_nonneg_right hc_le hx_pos.le
          have h2 : ⟪vx.1, (u i).1⟫_ℝ * ‖x‖ = ⟪(u i).1, x⟫_ℝ := by
            simp only [vx, real_inner_smul_left]
            rw [mul_assoc, mul_comm ⟪x, (u i).1⟫_ℝ ‖x‖, ← mul_assoc,
              inv_mul_cancel₀ hx_pos.ne', one_mul, real_inner_comm]
          exact (h2 ▸ h1).trans (mem_BPrime.mp hx i)
        rw [le_div_iff₀' hc_pos]
        exact hx_le.trans ((Finset.le_sup' B (Finset.mem_univ i)).trans (le_max_right 0 _))
    exact Metric.isCompact_of_isClosed_isBounded (isClosed_BPrime u B)
      (isBounded_closedBall.subset hsub_ball)

/-- `BPrime u B` bundled as a `ConvexBody` under nonemptiness and positive spanning. -/
def BPrimeBody (u : Fin m → sphere (0 : EuclideanSpace ℝ (Fin N)) 1) (B : Fin m → ℝ)
    (hne : (BPrime u B).Nonempty)
    (hspan : ∀ v : sphere (0 : EuclideanSpace ℝ (Fin N)) 1, ∃ i : Fin m, 0 < ⟪v.1, (u i).1⟫_ℝ) :
    ConvexBody (EuclideanSpace ℝ (Fin N)) where
  carrier := BPrime u B
  convex' := convex_BPrime u B
  isCompact' := isCompact_BPrime u B hspan
  nonempty' := hne

section BPrimeBodyProps

variable {hne : (BPrime u B).Nonempty}
variable {hspan : ∀ v : sphere (0 : EuclideanSpace ℝ (Fin N)) 1, ∃ i : Fin m, 0 < ⟪v.1, (u i).1⟫_ℝ}

/-- Definitional unfolding of `BPrimeBody`. -/
theorem BPrimeBody_def :
    (BPrimeBody u B hne hspan : Set (EuclideanSpace ℝ (Fin N))) = BPrime u B := rfl

/-- Underlying set of `BPrimeBody`. -/
@[simp, grind =]
theorem coe_BPrimeBody :
    (BPrimeBody u B hne hspan : Set (EuclideanSpace ℝ (Fin N))) = BPrime u B := rfl

/-- Membership criterion for `BPrimeBody`. -/
@[simp, grind =]
theorem mem_BPrimeBody {x : EuclideanSpace ℝ (Fin N)} :
    x ∈ BPrimeBody u B hne hspan ↔ ∀ i, ⟪(u i).1, x⟫_ℝ ≤ B i := mem_BPrime

/-- For any LP-feasible $(p, B)$, `BStar p ≤ BPrimeBody u B hne hspan`. -/
theorem BStar_le_BPrimeBody [NeZero m] (hpB : IsLPFeasible C u p B) :
    BStar p ≤ BPrimeBody u B hne hspan := coe_BStar_subset_BPrime hpB

/-- For any LP-feasible $(p, B)$, `BPrimeBody` is discretely feasible. -/
theorem BPrimeBody_mem_discFeasible [NeZero m] (hpB : IsLPFeasible C u p B) :
    BPrimeBody u B hne hspan ∈ discFeasible C (Set.range u) := by
  rintro _ ⟨i, rfl⟩
  exact (BStar_mem_discFeasible hpB (u i) ⟨i, rfl⟩).trans
    (ConvexBody.innerSupportFun_mono (BStar_le_BPrimeBody hpB) (u i).1)

/-- For any `BPrimeBody`, its support function at $u_i$ is at most $B_i$. -/
theorem innerSupportFun_BPrimeBody_le (i : Fin m) :
    (BPrimeBody u B hne hspan).innerSupportFun (u i).1 ≤ B i :=
  ConvexBody.innerSupportFun_le_iff.mpr fun _ hx ↦ by
    rw [real_inner_comm]; exact (mem_BPrimeBody.mp hx) i

/-- For an optimal LP solution $(p^*, B^*)$, `BPrimeBody` attains $H_{\mathcal{B}'}(u_i) = B^*_i$
whenever $w_i > 0$. -/
theorem innerSupportFun_BPrimeBody_eq_of_isLPOptimal [NeZero m]
    (hopt : IsLPOptimal C u w p B) {i : Fin m} (hwi : 0 < w i) :
    (BPrimeBody u B hne hspan).innerSupportFun (u i).1 = B i := by
  refine le_antisymm (innerSupportFun_BPrimeBody_le i) ?_
  rw [← innerSupportFun_BStar_eq_of_isLPOptimal hopt hwi]
  exact ConvexBody.innerSupportFun_mono (BStar_le_BPrimeBody hopt.1) (u i).1

/-- For an optimal LP solution $(p^*, B^*)$, `discObj u w (BPrimeBody ...) = lpObj w B*`. -/
theorem discObj_BPrimeBody_eq_lpObj_of_isLPOptimal [NeZero m] (hopt : IsLPOptimal C u w p B) :
    discObj u w (BPrimeBody u B hne hspan) = lpObj w B := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases (hopt.nonneg_weights i).eq_or_lt with hwi | hwi
  · simp [← hwi]
  · rw [innerSupportFun_BPrimeBody_eq_of_isLPOptimal hopt hwi]

/-- For an optimal LP solution $(p^*, B^*)$, `BPrimeBody` lies in `discNearOpt C u w 0`. -/
theorem BPrimeBody_mem_discNearOpt_zero [NeZero m] (hopt : IsLPOptimal C u w p B) :
    BPrimeBody u B hne hspan ∈ discNearOpt C u w 0 :=
  ⟨BPrimeBody_mem_discFeasible hopt.1,
    by rw [discObj_BPrimeBody_eq_lpObj_of_isLPOptimal hopt, hopt.lpObj_eq_discOptVal, sub_self]⟩

end BPrimeBodyProps

/-- Every discretely feasible body $K \in \mathcal{D}^\infty$ admits an LP-feasible tuple
$(p, B)$ with $B_i = H_K(u_i)$ sandwiching $K$ between $\mathcal{B}^*$ and $\mathcal{B}'$. -/
theorem exists_lpFeasible_between_BStar_BPrime [NeZero m]
    (hK : K ∈ discFeasible C (Set.range u)) :
    ∃ p B, IsLPFeasible C u p B ∧
      (∀ i, B i = K.innerSupportFun (u i).1) ∧
      BStar p ≤ K ∧ (K : Set (EuclideanSpace ℝ (Fin N))) ⊆ BPrime u B := by
  let p' : Fin m → EuclideanSpace ℝ (Fin N) := fun i ↦
    Classical.choose (K.exists_mem_inner_eq_innerSupportFun (u i).1)
  let B' : Fin m → ℝ := fun i ↦ K.innerSupportFun (u i).1
  have hp : ∀ i, p' i ∈ K ∧ ⟪p' i, (u i).1⟫_ℝ = B' i := fun i ↦
    Classical.choose_spec (K.exists_mem_inner_eq_innerSupportFun (u i).1)
  exact ⟨p', B', ⟨fun i ↦ (hK (u i) ⟨i, rfl⟩).trans_eq (hp i).2.symm,
      fun i j ↦ K.inner_le_innerSupportFun (u j).1 (hp i).1⟩,
    fun _ ↦ rfl, convexHull_min (by rintro _ ⟨i, rfl⟩; exact (hp i).1) K.convex,
    fun x hx ↦ mem_BPrime.mpr fun i ↦ by
      rw [real_inner_comm]; exact K.inner_le_innerSupportFun (u i).1 hx⟩

end DiscreteAndLP

end ContourProblems

/-! ### 5. Source Erratum Witness for `dpdef` -/

section DpdefErratum

/-- Erratum witness for the `\mathcal{B} \in \mathcal{C}^\infty` typo in the discrete
near-optimal set: in $\mathbb{R}^2$, for a $1$-Lipschitz function $C$ and positive-weight
positively spanning directions $u_0, \dots, u_3$, `discNearOpt C u w 0` is nonempty whereas
the literal intersection with `contFeasible C` is empty. -/
theorem exists_dpdef_literal_empty_in_finTwo :
    ∃ (C : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ)
      (u : Fin 4 → sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (w : Fin 4 → ℝ),
      Continuous C ∧
      (∀ x y : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, |C x - C y| ≤ 1 * ‖x.1 - y.1‖) ∧
      (∀ i, 0 < w i) ∧ (∑ i, w i = 1) ∧
      (∀ v : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, ∃ i, 0 < ⟪v.1, (u i).1⟫_ℝ) ∧
      (discNearOpt C u w 0).Nonempty ∧
      {K ∈ contFeasible C | discObj u w K - discOptVal C u w ≤ 0} = ∅ := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have he₁_norm : ‖e₁‖ = 1 := by simp [e₁, PiLp.norm_single]
  let u : Fin 4 → sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    ![⟨e₀, mem_sphere_zero_iff_norm.mpr he₀_norm⟩,
      ⟨e₁, mem_sphere_zero_iff_norm.mpr he₁_norm⟩,
      ⟨-e₀, mem_sphere_zero_iff_norm.mpr (by simpa using he₀_norm)⟩,
      ⟨-e₁, mem_sphere_zero_iff_norm.mpr (by simpa using he₁_norm)⟩]
  let w : Fin 4 → ℝ := fun _ ↦ 1 / 4
  let s : ℝ := 1 / Real.sqrt 2
  let v₀_vec : EuclideanSpace ℝ (Fin 2) := s • (e₀ + e₁)
  have hv₀_norm : ‖v₀_vec‖ = 1 := by
    have hsq : ‖e₀ + e₁‖ ^ 2 = 2 := by
      rw [norm_add_sq_real, he₀_norm, he₁_norm]
      have hperp : ⟪e₀, e₁⟫_ℝ = 0 := by simp [e₀, e₁, EuclideanSpace.inner_single_left]
      rw [hperp]; norm_num
    have hnorm_sum : ‖e₀ + e₁‖ = Real.sqrt 2 := by
      have := congrArg Real.sqrt hsq; rwa [Real.sqrt_sq (norm_nonneg _)] at this
    rw [norm_smul, Real.norm_of_nonneg (by positivity), hnorm_sum]
    dsimp only [s]; rw [one_div_mul_cancel (Real.sqrt_ne_zero'.mpr (by norm_num))]
  let v₀ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    ⟨v₀_vec, mem_sphere_zero_iff_norm.mpr hv₀_norm⟩
  let C : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ := fun θ ↦ max 0 (⟪v₀.1, θ.1⟫_ℝ - 4 / 5)
  have hC_lip : ∀ x y : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      |C x - C y| ≤ 1 * ‖x.1 - y.1‖ := fun x y ↦ by
    rw [one_mul]
    calc |C x - C y|
        ≤ |(⟪v₀.1, x.1⟫_ℝ - 4 / 5) - (⟪v₀.1, y.1⟫_ℝ - 4 / 5)| := by
          dsimp only [C]
          rw [max_comm 0 (⟪v₀.1, x.1⟫_ℝ - 4 / 5), max_comm 0 (⟪v₀.1, y.1⟫_ℝ - 4 / 5)]
          exact abs_max_sub_max_le_abs _ _ _
      _ = |⟪v₀.1, x.1 - y.1⟫_ℝ| := by rw [sub_sub_sub_cancel_right, inner_sub_right]
      _ ≤ ‖v₀.1‖ * ‖x.1 - y.1‖ := abs_real_inner_le_norm v₀.1 (x.1 - y.1)
      _ = ‖x.1 - y.1‖ := by rw [hv₀_norm, one_mul]
  have hC_cont : Continuous C := continuous_of_sphere_lipschitz zero_le_one hC_lip
  have hC_ui : ∀ i : Fin 4, C (u i) = 0 := by
    have hs_lt : s < 4 / 5 := by
      have hsq : s ^ 2 < (4 / 5 : ℝ) ^ 2 := by rw [show s ^ 2 = 1 / 2 by simp [s]]; norm_num
      nlinarith [Real.sqrt_nonneg 2]
    have h01 : ⟪v₀.1, e₀⟫_ℝ = s ∧ ⟪v₀.1, e₁⟫_ℝ = s := by
      constructor <;> simp [v₀, v₀_vec, real_inner_smul_left, inner_add_left, he₀_norm, he₁_norm,
        e₀, e₁, EuclideanSpace.inner_single_left]
    intro i
    fin_cases i <;>
      first
      | (change max 0 (⟪v₀.1, e₀⟫_ℝ - 4 / 5) = 0; rw [h01.1]; exact max_eq_left (by linarith))
      | (change max 0 (⟪v₀.1, e₁⟫_ℝ - 4 / 5) = 0; rw [h01.2]; exact max_eq_left (by linarith))
      | (change max 0 (⟪v₀.1, -e₀⟫_ℝ - 4 / 5) = 0; rw [inner_neg_right, h01.1]
         exact max_eq_left (by linarith [show 0 < s by positivity]))
      | (change max 0 (⟪v₀.1, -e₁⟫_ℝ - 4 / 5) = 0; rw [inner_neg_right, h01.2]
         exact max_eq_left (by linarith [show 0 < s by positivity]))
  have h0_mem : (0 : ConvexBody (EuclideanSpace ℝ (Fin 2))) ∈ discFeasible C (Set.range u) := by
    rintro _ ⟨i, rfl⟩
    rw [hC_ui i, ConvexBody.innerSupportFun_eq_supportFun_toDual, ConvexBody.supportFun_zero]
  have h0_obj : discObj u w (0 : ConvexBody (EuclideanSpace ℝ (Fin 2))) = 0 := by
    simp [discObj_def, ConvexBody.innerSupportFun_eq_supportFun_toDual]
  have hVDP : discOptVal C u w = 0 := by
    refine le_antisymm ((discOptVal_le_discObj (fun _ ↦ by norm_num [w]) h0_mem).trans_eq h0_obj)
      (le_csInf ⟨0, 0, h0_mem, h0_obj⟩ ?_)
    rintro _ ⟨K, hK, rfl⟩
    have hlow := discObj_bddBelow_of_nonneg (w := w) (fun _ ↦ by norm_num [w]) hK
    simp_rw [hC_ui, mul_zero, Finset.sum_const_zero] at hlow
    exact hlow
  have hspan : ∀ v : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ∃ i : Fin 4, 0 < ⟪v.1, (u i).1⟫_ℝ := fun v ↦ by
    have hpos : v.1 0 ≠ 0 ∨ v.1 1 ≠ 0 := by
      by_contra h; push Not at h
      exact ne_zero_of_mem_sphere one_ne_zero v (by ext k; fin_cases k <;> simp [h])
    rcases hpos with hv0 | hv1
    · rcases lt_or_gt_of_ne hv0 with hlt | hgt
      · exact ⟨2, by simp [u, inner_neg_right, e₀, EuclideanSpace.inner_single_right, hlt]⟩
      · exact ⟨0, by simp [u, e₀, EuclideanSpace.inner_single_right, hgt]⟩
    · rcases lt_or_gt_of_ne hv1 with hlt | hgt
      · exact ⟨3, by simp [u, inner_neg_right, e₁, EuclideanSpace.inner_single_right, hlt]⟩
      · exact ⟨1, by simp [u, e₁, EuclideanSpace.inner_single_right, hgt]⟩
  refine ⟨C, u, w, hC_cont, hC_lip, fun _ ↦ by norm_num [w], by norm_num [w], hspan,
    ⟨0, h0_mem, by rw [h0_obj, hVDP, sub_self]⟩, ?_⟩
  ext K
  simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_le, hVDP, sub_zero]
  intro hK
  have hCv₀ : C v₀ = 1 / 5 := by
    dsimp only [C]; rw [real_inner_self_eq_norm_sq, hv₀_norm, one_pow]; norm_num
  obtain ⟨x, hxK, hxv₀⟩ := K.exists_mem_inner_eq_innerSupportFun v₀.1
  have hKv₀ : (1 / 5 : ℝ) ≤ ⟪x, v₀.1⟫_ℝ := hxv₀.symm ▸ hCv₀ ▸ hK v₀
  have hsum_pos : 0 < x 0 + x 1 := by
    have hinner_eq : ⟪x, v₀.1⟫_ℝ = s * (x 0 + x 1) := by
      simp only [v₀, v₀_vec, real_inner_smul_right, inner_add_right, e₀, e₁,
        EuclideanSpace.inner_single_right, conj_trivial]; ring
    exact (mul_pos_iff_of_pos_left (by positivity : 0 < s)).mp (by linarith)
  have hge0 : ∀ i : Fin 4, 0 ≤ K.innerSupportFun (u i).1 := fun i ↦ by
    rw [← hC_ui i]; exact hK (u i)
  have hpos_of_pos : ∀ j : Fin 4, 0 < K.innerSupportFun (u j).1 → 0 < discObj u w K := by
    intro j hj
    have hterm : 0 < w j * K.innerSupportFun (u j).1 := mul_pos (by norm_num [w]) hj
    have hrest : 0 ≤ ∑ i ∈ Finset.univ.erase j, w i * K.innerSupportFun (u i).1 :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (by norm_num [w]) (hge0 i)
    rw [discObj_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]; linarith
  have h01 : 0 < x 0 ∨ 0 < x 1 := by by_contra h; push Not at h; linarith
  rcases h01 with hx0 | hx1
  · refine hpos_of_pos 0 (hx0.trans_le ?_)
    simpa [u, e₀, EuclideanSpace.inner_single_right] using K.inner_le_innerSupportFun (u 0).1 hxK
  · refine hpos_of_pos 1 (hx1.trans_le ?_)
    simpa [u, e₁, EuclideanSpace.inner_single_right] using K.inner_le_innerSupportFun (u 1).1 hxK

end DpdefErratum

end Papers.arxiv_2308_01753

end
