module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Anna C Nelson, Melissa M Rolls,
Maria-Veronica Ciocanel, and Scott A McKinley, "Minimal Mechanisms of Microtubule Length
Regulation in Living Cells", arXiv:2310.13666 (v3), https://arxiv.org/abs/2310.13666v3.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Length-Dependent Catastrophe Rate and Admissible Shape Functions

This module formalizes the length-dependent microtubule catastrophe rate and admissible shape
functions from Section 2 of Anna C Nelson, Melissa M Rolls, Maria-Veronica Ciocanel, and
Scott A McKinley, *"Minimal Mechanisms of Microtubule Length Regulation in Living Cells"*
(`arXiv:2310.13666v3`).

## Main declarations

- `Papers.arxiv_2310_13666.IsCatastropheShape`,
  `Papers.arxiv_2310_13666.hasDerivWithinAt_Ici_one_iff_hasDerivAt`,
  `Papers.arxiv_2310_13666.not_exists_nonneg_isCatastropheShape`:
  admissible length-dependent catastrophe shape functions `φ` on `[0, ∞)` satisfying continuity,
  monotonicity, `φ 0 = -1`, `φ 1 = 0`, and `φ' 1 = 1`.
- `Papers.arxiv_2310_13666.linearCatastropheShape`,
  `Papers.arxiv_2310_13666.isCatastropheShape_linearCatastropheShape`,
  `Papers.arxiv_2310_13666.lipschitzWith_one_linearCatastropheShape`,
  `Papers.arxiv_2310_13666.tendsto_linearCatastropheShape_atTop`:
  the canonical affine catastrophe shape `φ x = x - 1`.
- `Papers.arxiv_2310_13666.catastropheRate`,
  `Papers.arxiv_2310_13666.le_catastropheRate`,
  `Papers.arxiv_2310_13666.catastropheRate_pos`,
  `Papers.arxiv_2310_13666.catastropheRate_self`,
  `Papers.arxiv_2310_13666.hasDerivAt_catastropheRate_self`,
  `Papers.arxiv_2310_13666.deriv_catastropheRate_self`,
  `Papers.arxiv_2310_13666.monotoneOn_catastropheRate`,
  `Papers.arxiv_2310_13666.continuousOn_catastropheRate`,
  `Papers.arxiv_2310_13666.lipschitzOnWith_catastropheRate`,
  `Papers.arxiv_2310_13666.lipschitzWith_catastropheRate_linearCatastropheShape`,
  `Papers.arxiv_2310_13666.lt_unclamped_catastropheRate_of_gamma_lt`,
  `Papers.arxiv_2310_13666.catastropheRate_eq_of_gamma_lt`,
  `Papers.arxiv_2310_13666.lt_catastropheRate_of_gamma_lt`,
  `Papers.arxiv_2310_13666.catastropheRate_zero_of_le_gamma`,
  `Papers.arxiv_2310_13666.exists_catastropheRate_eq_min_of_lt_gamma`:
  the floored length-dependent catastrophe rate `max lamMin (lamGs + γ L₀ φ (L / L₀))`, its
  positivity, value and slope `γ` at characteristic length `L₀`, regularity, and the
  short-filament floor dichotomy around `γ = (lamGs - lamMin) / L₀`.

## Source correspondence

Formalizes Section 2 of `arXiv:2310.13666v3`:
- Definition 2.1, Eq. (1),
  Eq. (2), and post-definition properties (line 310):
  `IsCatastropheShape`, `linearCatastropheShape`, `catastropheRate`, and associated theorems.

## Formalization Notes

In `arXiv:2310.13666v3`, Definition 2.1 (`\label{defn:catastrophe}`, line 299) writes the domain
and codomain of the catastrophe shape function as `φ : ℝ_+ → ℝ_+`, whereas Eq. (1)
(`\label{eq:defn-catform}`, line 303) requires `φ(0) = -1` and the canonical choice `φ(x) = x - 1`
(line 310) takes negative values on `[0, 1)`. We formalize `φ` with real codomain `ℝ → ℝ`
constrained on `Ici 0` (`IsCatastropheShape`), and record in
`not_exists_nonneg_isCatastropheShape` that no nonnegative-valued function on `Ici 0` satisfies
the normalization `φ(0) = -1`.
-/

public section

namespace Papers.arxiv_2310_13666

open Filter Set
open scoped NNReal Topology

/-! ### Admissible catastrophe shape functions and length-dependent catastrophe rate -/

section CatastropheRate

/-- Admissibility predicate for a dimensionless length-dependent catastrophe shape function `φ`:
continuous and nondecreasing on `[0, ∞)` with `φ 0 = -1`, `φ 1 = 0`, and derivative `1` at `1`. -/
def IsCatastropheShape (φ : ℝ → ℝ) : Prop :=
  ContinuousOn φ (Ici 0) ∧ MonotoneOn φ (Ici 0) ∧ φ 0 = -1 ∧ φ 1 = 0 ∧ HasDerivAt φ 1 1

/-- Definitional unfolding of `IsCatastropheShape`. -/
theorem isCatastropheShape_def (φ : ℝ → ℝ) :
    IsCatastropheShape φ =
      (ContinuousOn φ (Ici 0) ∧ MonotoneOn φ (Ici 0) ∧
        φ 0 = -1 ∧ φ 1 = 0 ∧ HasDerivAt φ 1 1) := by
  rfl

/-- Characterization of `IsCatastropheShape`. -/
@[simp, grind =]
theorem isCatastropheShape_iff {φ : ℝ → ℝ} :
    IsCatastropheShape φ ↔
      ContinuousOn φ (Ici 0) ∧ MonotoneOn φ (Ici 0) ∧
        φ 0 = -1 ∧ φ 1 = 0 ∧ HasDerivAt φ 1 1 := by
  rfl

/-- Because `[0, ∞)` is a neighborhood of `1`, differentiability within `[0, ∞)` at `1` coincides
with two-sided differentiability at `1`. -/
theorem hasDerivWithinAt_Ici_one_iff_hasDerivAt {φ : ℝ → ℝ} :
    HasDerivWithinAt φ 1 (Ici 0) 1 ↔ HasDerivAt φ 1 1 :=
  ⟨fun h ↦ h.hasDerivAt (Ici_mem_nhds zero_lt_one), fun h ↦ h.hasDerivWithinAt⟩

/-- An admissible catastrophe shape function is continuous on `[0, ∞)`. -/
theorem IsCatastropheShape.continuousOn {φ : ℝ → ℝ} (h : IsCatastropheShape φ) :
    ContinuousOn φ (Ici 0) := h.1

/-- An admissible catastrophe shape function is monotone nondecreasing on `[0, ∞)`. -/
theorem IsCatastropheShape.monotoneOn {φ : ℝ → ℝ} (h : IsCatastropheShape φ) :
    MonotoneOn φ (Ici 0) := h.2.1

/-- An admissible catastrophe shape function takes value `-1` at `0`. -/
theorem IsCatastropheShape.eval_zero {φ : ℝ → ℝ} (h : IsCatastropheShape φ) : φ 0 = -1 := h.2.2.1

/-- An admissible catastrophe shape function vanishes at the unit normalized length `1`. -/
theorem IsCatastropheShape.eval_one {φ : ℝ → ℝ} (h : IsCatastropheShape φ) : φ 1 = 0 := h.2.2.2.1

/-- An admissible catastrophe shape function has unit derivative at `1`. -/
theorem IsCatastropheShape.hasDerivAt_one {φ : ℝ → ℝ} (h : IsCatastropheShape φ) :
    HasDerivAt φ 1 1 := h.2.2.2.2

/-- The derivative of an admissible catastrophe shape function at `1` equals `1`. -/
theorem IsCatastropheShape.deriv_one {φ : ℝ → ℝ} (h : IsCatastropheShape φ) : deriv φ 1 = 1 :=
  h.hasDerivAt_one.deriv

/-- Every admissible catastrophe shape function is bounded below by `-1` on `[0, ∞)`. -/
theorem IsCatastropheShape.neg_one_le {φ : ℝ → ℝ} (h : IsCatastropheShape φ) {x : ℝ}
    (hx : 0 ≤ x) : -1 ≤ φ x := by
  rw [← h.eval_zero]
  exact h.monotoneOn (le_refl (0 : ℝ)) hx hx

/-- An admissible catastrophe shape function is nonpositive on `[0, 1]`. -/
theorem IsCatastropheShape.nonpos_of_le_one {φ : ℝ → ℝ} (h : IsCatastropheShape φ) {x : ℝ}
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) : φ x ≤ 0 := by
  rw [← h.eval_one]
  exact h.monotoneOn hx₀ zero_le_one hx₁

/-- An admissible catastrophe shape function is nonnegative on `[1, ∞)`. -/
theorem IsCatastropheShape.nonneg_of_one_le {φ : ℝ → ℝ} (h : IsCatastropheShape φ) {x : ℝ}
    (hx : 1 ≤ x) : 0 ≤ φ x := by
  rw [← h.eval_one]
  exact h.monotoneOn zero_le_one (zero_le_one.trans hx) hx

/-- No function taking only nonnegative values on `[0, ∞)` can satisfy `IsCatastropheShape`,
confirming that the codomain of `φ` must permit negative values on `[0, 1)`. -/
theorem not_exists_nonneg_isCatastropheShape :
    ¬ ∃ φ : ℝ → ℝ, (∀ x ∈ Ici (0 : ℝ), 0 ≤ φ x) ∧ IsCatastropheShape φ := by
  rintro ⟨φ, hnonneg, hφ⟩
  have h0 : 0 ≤ φ 0 := hnonneg 0 (le_refl 0)
  linarith [hφ.eval_zero]

/-- Canonical affine catastrophe shape function `φ x = x - 1`. -/
def linearCatastropheShape (x : ℝ) : ℝ := x - 1

/-- Definitional unfolding of `linearCatastropheShape`. -/
theorem linearCatastropheShape_def (x : ℝ) : linearCatastropheShape x = x - 1 := by
  rfl

/-- Pointwise evaluation of `linearCatastropheShape`. -/
@[simp, grind =]
theorem linearCatastropheShape_apply (x : ℝ) : linearCatastropheShape x = x - 1 := by
  rfl

/-- The canonical affine function `x ↦ x - 1` is an admissible catastrophe shape function. -/
theorem isCatastropheShape_linearCatastropheShape : IsCatastropheShape linearCatastropheShape := by
  refine ⟨(continuous_id.sub continuous_const).continuousOn,
    fun _ _ _ _ hxy ↦ by simpa using hxy, by norm_num, by norm_num, ?_⟩
  exact (hasDerivAt_id (1 : ℝ)).sub_const (1 : ℝ)

/-- The canonical affine catastrophe shape function is `1`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_one_linearCatastropheShape : LipschitzWith 1 linearCatastropheShape :=
  LipschitzWith.mk_one fun x y ↦ by simp [Real.dist_eq]

/-- The canonical affine catastrophe shape function diverges to `+∞` as `x → +∞`. -/
theorem tendsto_linearCatastropheShape_atTop : Tendsto linearCatastropheShape atTop atTop :=
  tendsto_atTop_add_const_right atTop (-1) tendsto_id

/-- Length-dependent growth-to-shrinking switching (catastrophe) rate at filament length `L`,
given minimum rate floor `lamMin`, baseline rate `lamGs` at characteristic length `L₀`,
length-dependence magnitude `γ`, and shape function `φ`. -/
noncomputable def catastropheRate (lamMin lamGs γ L₀ : ℝ) (φ : ℝ → ℝ) (L : ℝ) : ℝ :=
  max lamMin (lamGs + γ * L₀ * φ (L / L₀))

/-- Definitional unfolding of `catastropheRate`. -/
theorem catastropheRate_def (lamMin lamGs γ L₀ : ℝ) (φ : ℝ → ℝ) (L : ℝ) :
    catastropheRate lamMin lamGs γ L₀ φ L =
      max lamMin (lamGs + γ * L₀ * φ (L / L₀)) := by
  rfl

/-- Pointwise evaluation of `catastropheRate`. -/
theorem catastropheRate_apply (lamMin lamGs γ L₀ : ℝ) (φ : ℝ → ℝ) (L : ℝ) :
    catastropheRate lamMin lamGs γ L₀ φ L =
      max lamMin (lamGs + γ * L₀ * φ (L / L₀)) := by
  rfl

/-- The length-dependent catastrophe rate is bounded below by the minimum rate floor `lamMin`. -/
theorem le_catastropheRate (lamMin lamGs γ L₀ : ℝ) (φ : ℝ → ℝ) (L : ℝ) :
    lamMin ≤ catastropheRate lamMin lamGs γ L₀ φ L :=
  le_max_left _ _

/-- When the minimum rate floor `lamMin` is strictly positive, the catastrophe rate is strictly
positive at every length `L`. -/
theorem catastropheRate_pos {lamMin : ℝ} (hlamMin : 0 < lamMin) (lamGs γ L₀ : ℝ) (φ : ℝ → ℝ)
    (L : ℝ) : 0 < catastropheRate lamMin lamGs γ L₀ φ L :=
  hlamMin.trans_le (le_catastropheRate lamMin lamGs γ L₀ φ L)

/-- At the characteristic length `L = L₀`, the catastrophe rate equals `lamGs` whenever `L₀ ≠ 0`,
`lamMin ≤ lamGs`, and `φ 1 = 0`. -/
theorem catastropheRate_self {lamMin lamGs γ L₀ : ℝ} {φ : ℝ → ℝ} (hL₀ : L₀ ≠ 0)
    (hmin : lamMin ≤ lamGs) (hφ1 : φ 1 = 0) : catastropheRate lamMin lamGs γ L₀ φ L₀ = lamGs := by
  simp [catastropheRate_def, div_self hL₀, hφ1, max_eq_right hmin]

/-- When length-dependence magnitude `γ` vanishes, `catastropheRate` collapses to
`max lamMin lamGs`. -/
@[simp, grind =]
theorem catastropheRate_zero_gamma (lamMin lamGs L₀ : ℝ) (φ : ℝ → ℝ) (L : ℝ) :
    catastropheRate lamMin lamGs 0 L₀ φ L = max lamMin lamGs := by
  simp [catastropheRate_def]

/-- At the characteristic length `L₀ > 0` with `lamMin < lamGs`, the catastrophe rate is
differentiable with derivative equal to the length-dependence parameter `γ`. -/
theorem hasDerivAt_catastropheRate_self {lamMin lamGs γ L₀ : ℝ} {φ : ℝ → ℝ} (hL₀ : 0 < L₀)
    (hmin : lamMin < lamGs) (hφ : IsCatastropheShape φ) :
    HasDerivAt (catastropheRate lamMin lamGs γ L₀ φ) γ L₀ := by
  let g : ℝ → ℝ := fun L ↦ lamGs + γ * L₀ * φ (L / L₀)
  have hdiv : HasDerivAt (fun L : ℝ ↦ L / L₀) L₀⁻¹ L₀ := by
    simpa [one_div] using (hasDerivAt_id L₀).div_const L₀
  have hcomp : HasDerivAt (fun L : ℝ ↦ φ (L / L₀)) (1 * L₀⁻¹) L₀ := by
    have h1 : L₀ / L₀ = 1 := div_self hL₀.ne'
    exact HasDerivAt.comp L₀ (h1 ▸ hφ.hasDerivAt_one) hdiv
  have hg : HasDerivAt g γ L₀ := by
    have hmul : HasDerivAt g (γ * L₀ * (1 * L₀⁻¹)) L₀ :=
      (hcomp.const_mul (γ * L₀)).const_add lamGs
    have hval : γ * L₀ * (1 * L₀⁻¹) = γ := by field_simp [hL₀.ne']
    exact hval ▸ hmul
  have hg_L₀ : g L₀ = lamGs := by simp [g, div_self hL₀.ne', hφ.eval_one]
  have hev : {L : ℝ | lamMin < g L} ∈ 𝓝 L₀ :=
    hg.continuousAt.preimage_mem_nhds (Ioi_mem_nhds (hg_L₀ ▸ hmin))
  refine hg.congr_of_eventuallyEq ?_
  filter_upwards [hev] with L hL
  rw [catastropheRate_def]
  exact max_eq_right (le_of_lt hL)

/-- The derivative of `catastropheRate lamMin lamGs γ L₀ φ` at `L₀` equals `γ`. -/
theorem deriv_catastropheRate_self {lamMin lamGs γ L₀ : ℝ} {φ : ℝ → ℝ} (hL₀ : 0 < L₀)
    (hmin : lamMin < lamGs) (hφ : IsCatastropheShape φ) :
    deriv (catastropheRate lamMin lamGs γ L₀ φ) L₀ = γ :=
  (hasDerivAt_catastropheRate_self hL₀ hmin hφ).deriv

/-- When `L₀ > 0`, `γ ≥ 0`, and `φ` is monotone nondecreasing on `[0, ∞)`, the catastrophe rate is
monotone nondecreasing on `[0, ∞)`. -/
theorem monotoneOn_catastropheRate {lamMin lamGs γ L₀ : ℝ} {φ : ℝ → ℝ} (hL₀ : 0 < L₀) (hγ : 0 ≤ γ)
    (hφ : MonotoneOn φ (Ici 0)) :
    MonotoneOn (catastropheRate lamMin lamGs γ L₀ φ) (Ici 0) := by
  intro L₁ hL₁ L₂ hL₂ h12
  simp only [catastropheRate_def]
  refine max_le_max le_rfl ?_
  have hφ_le :=
    hφ (div_nonneg hL₁ hL₀.le) (div_nonneg hL₂ hL₀.le)
      (div_le_div_of_nonneg_right h12 hL₀.le)
  have hmul := mul_le_mul_of_nonneg_left hφ_le (mul_nonneg hγ hL₀.le)
  linarith

/-- When `L₀ > 0` and `φ` is continuous on `[0, ∞)`, the catastrophe rate is continuous on
`[0, ∞)`. -/
theorem continuousOn_catastropheRate {lamMin lamGs γ L₀ : ℝ} {φ : ℝ → ℝ} (hL₀ : 0 < L₀)
    (hφ : ContinuousOn φ (Ici 0)) :
    ContinuousOn (catastropheRate lamMin lamGs γ L₀ φ) (Ici 0) := by
  have hmaps : MapsTo (fun L : ℝ ↦ L / L₀) (Ici 0) (Ici 0) := fun L hL ↦ div_nonneg hL hL₀.le
  have hcomp : ContinuousOn (fun L : ℝ ↦ φ (L / L₀)) (Ici 0) :=
    hφ.comp (continuous_id.div_const L₀).continuousOn hmaps
  exact continuousOn_const.sup (continuousOn_const.add (continuousOn_const.mul hcomp))

/-- If `φ` is `K`-Lipschitz on `[0, B / L₀]` with `L₀ > 0` and `γ ≥ 0`, then `catastropheRate` is
`(Real.toNNReal γ * K)`-Lipschitz on `[0, B]`. -/
theorem lipschitzOnWith_catastropheRate {lamMin lamGs γ L₀ B : ℝ} {K : ℝ≥0} {φ : ℝ → ℝ}
    (hL₀ : 0 < L₀) (hγ : 0 ≤ γ) (hφ : LipschitzOnWith K φ (Icc 0 (B / L₀))) :
    LipschitzOnWith (Real.toNNReal γ * K) (catastropheRate lamMin lamGs γ L₀ φ) (Icc 0 B) := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro L₁ hL₁ L₂ hL₂
  have hmem₁ : L₁ / L₀ ∈ Icc 0 (B / L₀) :=
    ⟨div_nonneg hL₁.1 hL₀.le, div_le_div_of_nonneg_right hL₁.2 hL₀.le⟩
  have hmem₂ : L₂ / L₀ ∈ Icc 0 (B / L₀) :=
    ⟨div_nonneg hL₂.1 hL₀.le, div_le_div_of_nonneg_right hL₂.2 hL₀.le⟩
  have hφ_dist := hφ.dist_le_mul (L₁ / L₀) hmem₁ (L₂ / L₀) hmem₂
  have hmax :
      dist (catastropheRate lamMin lamGs γ L₀ φ L₁)
          (catastropheRate lamMin lamGs γ L₀ φ L₂) ≤
        dist (lamGs + γ * L₀ * φ (L₁ / L₀)) (lamGs + γ * L₀ * φ (L₂ / L₀)) := by
    have habs := abs_max_sub_max_le_max lamMin (lamGs + γ * L₀ * φ (L₁ / L₀))
      lamMin (lamGs + γ * L₀ * φ (L₂ / L₀))
    simpa [catastropheRate_def, Real.dist_eq] using habs
  have haff :
      dist (lamGs + γ * L₀ * φ (L₁ / L₀)) (lamGs + γ * L₀ * φ (L₂ / L₀)) =
        (γ * L₀) * dist (φ (L₁ / L₀)) (φ (L₂ / L₀)) := by
    rw [Real.dist_eq, Real.dist_eq, add_sub_add_left_eq_sub, ← mul_sub, abs_mul,
      abs_of_nonneg (mul_nonneg hγ hL₀.le)]
  have hdiv_dist : dist (L₁ / L₀) (L₂ / L₀) = dist L₁ L₂ / L₀ := by
    rw [Real.dist_eq, Real.dist_eq, ← sub_div, abs_div, abs_of_pos hL₀]
  have hscale : (γ * L₀) * ((K : ℝ) * (dist L₁ L₂ / L₀)) =
      ↑(Real.toNNReal γ * K) * dist L₁ L₂ := by
    rw [NNReal.coe_mul, Real.coe_toNNReal γ hγ]
    field_simp [hL₀.ne']
  calc
    dist (catastropheRate lamMin lamGs γ L₀ φ L₁)
        (catastropheRate lamMin lamGs γ L₀ φ L₂)
      ≤ (γ * L₀) * dist (φ (L₁ / L₀)) (φ (L₂ / L₀)) := haff ▸ hmax
    _ ≤ (γ * L₀) * ((K : ℝ) * dist (L₁ / L₀) (L₂ / L₀)) :=
        mul_le_mul_of_nonneg_left hφ_dist (mul_nonneg hγ hL₀.le)
    _ = ↑(Real.toNNReal γ * K) * dist L₁ L₂ := by rw [hdiv_dist, hscale]

/-- With the canonical affine catastrophe shape, `catastropheRate` is globally `γ`-Lipschitz on `ℝ`
whenever `L₀ > 0` and `γ ≥ 0`. -/
theorem lipschitzWith_catastropheRate_linearCatastropheShape {lamMin lamGs γ L₀ : ℝ}
    (hL₀ : 0 < L₀) (hγ : 0 ≤ γ) :
    LipschitzWith (Real.toNNReal γ)
      (catastropheRate lamMin lamGs γ L₀ linearCatastropheShape) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro L₁ L₂
  have habs := abs_max_sub_max_le_max lamMin
    (lamGs + γ * L₀ * linearCatastropheShape (L₁ / L₀))
    lamMin (lamGs + γ * L₀ * linearCatastropheShape (L₂ / L₀))
  have hmax :
      dist (catastropheRate lamMin lamGs γ L₀ linearCatastropheShape L₁)
        (catastropheRate lamMin lamGs γ L₀ linearCatastropheShape L₂) ≤
        dist (lamGs + γ * L₀ * (L₁ / L₀ - 1)) (lamGs + γ * L₀ * (L₂ / L₀ - 1)) := by
    simpa [catastropheRate_def, Real.dist_eq] using habs
  have hsimp :
      dist (lamGs + γ * L₀ * (L₁ / L₀ - 1)) (lamGs + γ * L₀ * (L₂ / L₀ - 1)) =
        ↑(Real.toNNReal γ) * dist L₁ L₂ := by
    rw [Real.coe_toNNReal γ hγ, Real.dist_eq, Real.dist_eq]
    have hlin :
        (lamGs + γ * L₀ * (L₁ / L₀ - 1)) - (lamGs + γ * L₀ * (L₂ / L₀ - 1)) =
          γ * (L₁ - L₂) := by
      field_simp [hL₀.ne']; ring
    rw [hlin, abs_mul, abs_of_nonneg hγ]
  exact hsimp ▸ hmax

/-- When `0 < L₀`, `0 ≤ γ`, and `γ < (lamGs - lamMin) / L₀`, the unclamped catastrophe expression
strictly exceeds `lamMin` for every nonnegative length `L ≥ 0`. -/
theorem lt_unclamped_catastropheRate_of_gamma_lt {lamMin lamGs γ L₀ L : ℝ} {φ : ℝ → ℝ}
    (hL₀ : 0 < L₀) (hγ : 0 ≤ γ) (hγ_lt : γ < (lamGs - lamMin) / L₀)
    (hφ : IsCatastropheShape φ) (hL : 0 ≤ L) :
    lamMin < lamGs + γ * L₀ * φ (L / L₀) := by
  have hγL₀ : γ * L₀ < lamGs - lamMin := (lt_div_iff₀ hL₀).mp hγ_lt
  have hφ_ge : -1 ≤ φ (L / L₀) := hφ.neg_one_le (div_nonneg hL hL₀.le)
  have h := mul_le_mul_of_nonneg_left hφ_ge (mul_nonneg hγ hL₀.le)
  linarith

/-- When `0 < L₀`, `0 ≤ γ`, and `γ < (lamGs - lamMin) / L₀`, the floor `lamMin` is never active on
`[0, ∞)`: `catastropheRate` equals `lamGs + γ * L₀ * φ (L / L₀)` for all `L ≥ 0`. -/
theorem catastropheRate_eq_of_gamma_lt {lamMin lamGs γ L₀ L : ℝ} {φ : ℝ → ℝ}
    (hL₀ : 0 < L₀) (hγ : 0 ≤ γ) (hγ_lt : γ < (lamGs - lamMin) / L₀)
    (hφ : IsCatastropheShape φ) (hL : 0 ≤ L) :
    catastropheRate lamMin lamGs γ L₀ φ L = lamGs + γ * L₀ * φ (L / L₀) :=
  max_eq_right (lt_unclamped_catastropheRate_of_gamma_lt hL₀ hγ hγ_lt hφ hL).le

/-- When `0 < L₀`, `0 ≤ γ`, and `γ < (lamGs - lamMin) / L₀`, `catastropheRate` strictly exceeds
`lamMin` for all `L ≥ 0`. -/
theorem lt_catastropheRate_of_gamma_lt {lamMin lamGs γ L₀ L : ℝ} {φ : ℝ → ℝ}
    (hL₀ : 0 < L₀) (hγ : 0 ≤ γ) (hγ_lt : γ < (lamGs - lamMin) / L₀)
    (hφ : IsCatastropheShape φ) (hL : 0 ≤ L) :
    lamMin < catastropheRate lamMin lamGs γ L₀ φ L := by
  rw [catastropheRate_eq_of_gamma_lt hL₀ hγ hγ_lt hφ hL]
  exact lt_unclamped_catastropheRate_of_gamma_lt hL₀ hγ hγ_lt hφ hL

/-- When `0 < L₀` and `(lamGs - lamMin) / L₀ ≤ γ`, the catastrophe rate at length `0` equals the
minimum floor `lamMin`. -/
theorem catastropheRate_zero_of_le_gamma {lamMin lamGs γ L₀ : ℝ} {φ : ℝ → ℝ}
    (hL₀ : 0 < L₀) (hγ_ge : (lamGs - lamMin) / L₀ ≤ γ) (hφ0 : φ 0 = -1) :
    catastropheRate lamMin lamGs γ L₀ φ 0 = lamMin := by
  have hle : lamGs - lamMin ≤ γ * L₀ := (div_le_iff₀ hL₀).mp hγ_ge
  rw [catastropheRate_def]
  refine max_eq_left ?_
  rw [zero_div, hφ0]
  linarith

/-- Conversely, when `0 < L₀` and `(lamGs - lamMin) / L₀ < γ`, there exists a positive
short-filament threshold `δ > 0` such that the minimum catastrophe rate `lamMin` is imposed for
all `L ∈ [0, δ]`. -/
theorem exists_catastropheRate_eq_min_of_lt_gamma {lamMin lamGs γ L₀ : ℝ} {φ : ℝ → ℝ}
    (hL₀ : 0 < L₀) (hγ_gt : (lamGs - lamMin) / L₀ < γ) (hφ : IsCatastropheShape φ) :
    ∃ δ > 0, ∀ L ∈ Icc 0 δ, catastropheRate lamMin lamGs γ L₀ φ L = lamMin := by
  let g : ℝ → ℝ := fun L ↦ lamGs + γ * L₀ * φ (L / L₀)
  have hmaps : MapsTo (fun L : ℝ ↦ L / L₀) (Ici 0) (Ici 0) := fun L hL ↦ div_nonneg hL hL₀.le
  have hcomp : ContinuousOn (fun L : ℝ ↦ φ (L / L₀)) (Ici 0) :=
    hφ.continuousOn.comp (continuous_id.div_const L₀).continuousOn hmaps
  have hg_cont : ContinuousOn g (Ici 0) :=
    continuousOn_const.add (continuousOn_const.mul hcomp)
  have hg0 : g 0 < lamMin := by
    have hlt : lamGs - lamMin < γ * L₀ := (div_lt_iff₀ hL₀).mp hγ_gt
    simp only [g, zero_div, hφ.eval_zero]
    linarith
  have hnhds : {L : ℝ | g L < lamMin} ∈ 𝓝[≥] (0 : ℝ) :=
    (hg_cont 0 (le_refl 0)).preimage_mem_nhdsWithin (Iio_mem_nhds hg0)
  obtain ⟨ε, hε_pos, hε⟩ := Metric.mem_nhdsWithin_iff.mp hnhds
  refine ⟨ε / 2, half_pos hε_pos, fun L hL ↦ ?_⟩
  have hball : L ∈ Metric.ball (0 : ℝ) ε ∩ Ici 0 := by
    refine ⟨?_, hL.1⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hL.1]
    linarith [hL.2]
  rw [catastropheRate_def]
  exact max_eq_left (hε hball).le

end CatastropheRate

end Papers.arxiv_2310_13666
