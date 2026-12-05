module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Moya, "Vertically invariant minimal
   surfaces in unimodular semidirect products", arXiv:2307.14716 (v1),
   https://arxiv.org/abs/2307.14716. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_14716.Geometry

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Vertically Invariant Minimal Surfaces in Non-Flat `\widetilde{E}(2)`

This module formalizes Subsection 6.3 (`main.tex:669–721`) of David Moya, *Vertically invariant
minimal surfaces in unimodular semidirect products* (`arXiv:2307.14716v1`), studying vertically
invariant minimal surfaces in non-flat `\widetilde{E}(2)` modeled as
`TauCeti.SemidirectR2R (e2Matrix c)` (`c \ge 1`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2307_14716.verticalTranslation_e2Matrix`: explicit helix formula for vertical
  left translations `\phi_s(x, y, z)` in `\widetilde{E}(2)` for `c \ne 0`.
* `Papers.arxiv_2307_14716.nonFlatE2ThetaRhs`,
  `Papers.arxiv_2307_14716.IsNonFlatE2MinimalAngle`,
  `Papers.arxiv_2307_14716.isVerticallyInvariantCmc_e2Matrix_iff`: minimal surface ODE system
  `(sistemau)` for `H = 0` in `TauCeti.SemidirectR2R (e2Matrix c)`.
* `Papers.arxiv_2307_14716.nonFlatE2_cs_bound`,
  `Papers.arxiv_2307_14716.abs_nonFlatE2ThetaRhs_le`,
  `Papers.arxiv_2307_14716.existsUnique_global_nonFlatE2MinimalAngle`,
  `Papers.arxiv_2307_14716.extend_nonFlatE2MinimalAngle_to_univ`: Cauchy–Schwarz bound `(39)`,
  global existence and uniqueness on `\mathbb{R}`, and maximal extension (Proposition 7).
* `Papers.arxiv_2307_14716.tendsto_nonFlatE2MinimalAngle_c_one`: continuous dependence on
  compact intervals `[a, b]` as `c \to 1^+` toward the flat `\widetilde{E}(2)` minimal curves
  (Case-1 repair of the global-interval statement at `main.tex:695`; see `Errata.lean` for an
  unbounded-interval counterexample on `[0, \infty)`).
* `Papers.arxiv_2307_14716.isNonFlatE2MinimalAngle_xAxis`,
  `Papers.arxiv_2307_14716.isNonFlatE2MinimalAngle_yAxis`,
  `Papers.arxiv_2307_14716.constant_angle_classification_nonFlatE2`: classification of
  constant-angle solutions for `c > 1` as the `x`-axis and `y`-axis (Proposition 8, item 1).
* `Papers.arxiv_2307_14716.nonFlatE2_tendsto_curvature_zero`: divergence of `x^2 + y^2` to
  `+\infty`, bound `|\theta'(t)| \le c / 2`, and `\theta'(t) \to 0` as `t \to \pm\infty`
  (Proposition 8, item 2).

## Source correspondence

* `main.tex` (`arXiv:2307.14716v1`), Subsection 6.3 (lines
  669–721): eq. `(sistemau)`, Proposition 7, eq. `(39)`, parameter continuity as
  `c \to 1^+` (repaired to compact intervals), Proposition 8 (items 1–2), Remark 9 (`\label{r9}`,
  literature remark), and vertical helix formula (line 712).
-/

public section

open Filter Real Set Topology
open scoped Topology NNReal

noncomputable section

namespace Papers.arxiv_2307_14716

open TauCeti

/-! ### Vertical translation helix formula (`main.tex:712`) -/

section HelixFormula

/-- Explicit matrix exponential action of `e2Matrix c` (`c ≠ 0`) on `ℝ²`:
`\exp(s A(c))(x, y) = (x \cos s - c y \sin s, (x / c) \sin s + y \cos s)`. -/
theorem expOp_e2Matrix_eq {c : ℝ} (hc : c ≠ 0) (s x y : ℝ) :
    SemidirectR2R.expOp (e2Matrix c) s (WithLp.toLp 2 ![x, y]) =
      WithLp.toLp 2 ![x * Real.cos s - c * y * Real.sin s,
        (x / c) * Real.sin s + y * Real.cos s] := by
  let e₀ : E2 := WithLp.toLp 2 ![1, 0]
  let e₁ : E2 := WithLp.toLp 2 ![0, 1]
  have hdecomp : ∀ a b : ℝ, WithLp.toLp 2 ![a, b] = a • e₀ + b • e₁ := fun a b ↦ by
    ext i; fin_cases i <;> simp [e₀, e₁]
  let w : ℝ → E2 := fun τ ↦
    (x * Real.cos τ - c * y * Real.sin τ) • e₀ + ((x / c) * Real.sin τ + y * Real.cos τ) • e₁
  let f : ℝ → E2 := fun τ ↦ SemidirectR2R.expOp (e2Matrix c) (-τ) (w τ)
  have hw_deriv : ∀ τ : ℝ, HasDerivAt w (SemidirectR2R.Aop (e2Matrix c) (w τ)) τ := fun τ ↦ by
    have h0 : HasDerivAt (fun z ↦ x * Real.cos z - c * y * Real.sin z)
        (-x * Real.sin τ - c * y * Real.cos τ) τ := by
      convert ((Real.hasDerivAt_cos τ).const_mul x).sub
        ((Real.hasDerivAt_sin τ).const_mul (c * y)) using 1; ring
    have h1 : HasDerivAt (fun z ↦ (x / c) * Real.sin z + y * Real.cos z)
        ((x / c) * Real.cos τ - y * Real.sin τ) τ := by
      convert ((Real.hasDerivAt_sin τ).const_mul (x / c)).add
        ((Real.hasDerivAt_cos τ).const_mul y) using 1; ring
    have hsum := (h0.smul_const e₀).add (h1.smul_const e₁)
    change HasDerivAt w _ τ at hsum
    convert hsum using 1
    ext i; fin_cases i
    · simp [w, e₀, e₁]; field_simp [hc]; ring
    · simp [w, e₀, e₁]; field_simp [hc]
  have hf_deriv : ∀ τ : ℝ, HasDerivAt f 0 τ := fun τ ↦ by
    have hexp : HasDerivAt (fun z : ℝ ↦ SemidirectR2R.expOp (e2Matrix c) (-z))
        (-(SemidirectR2R.expOp (e2Matrix c) (-τ) * SemidirectR2R.Aop (e2Matrix c))) τ := by
      have h := (SemidirectR2R.hasDerivAt_expOp (e2Matrix c) (-τ)).scomp τ (hasDerivAt_id τ).neg
      change HasDerivAt (fun z : ℝ ↦ SemidirectR2R.expOp (e2Matrix c) (-z)) _ τ at h
      convert h using 1; rw [neg_one_smul]
    have hclm := hexp.clm_apply (hw_deriv τ)
    change HasDerivAt f _ τ at hclm
    convert hclm using 1; simp
  have hf_const : f s = f 0 :=
    is_const_of_deriv_eq_zero (fun τ ↦ (hf_deriv τ).differentiableAt)
      (fun τ ↦ (hf_deriv τ).deriv) s 0
  have hf0 : f 0 = WithLp.toLp 2 ![x, y] := by simp [f, w, hdecomp]
  rw [hf0] at hf_const
  calc
    SemidirectR2R.expOp (e2Matrix c) s (WithLp.toLp 2 ![x, y])
      = SemidirectR2R.expOp (e2Matrix c) s (f s) := by rw [hf_const]
    _ = w s := by simp [f]
    _ = WithLp.toLp 2 ![x * Real.cos s - c * y * Real.sin s,
          (x / c) * Real.sin s + y * Real.cos s] := by rw [hdecomp]

/-- Helix formula for vertical left translation in `\widetilde{E}(2)` (`main.tex:712`):
`\phi_s(x, y, z) = (x\cos s - c y\sin s, (x / c)\sin s + y\cos s, s + z)`. -/
theorem verticalTranslation_e2Matrix {c : ℝ} (hc : c ≠ 0) (x y z s : ℝ) :
    verticalTranslation (e2Matrix c) s (SemidirectR2R.mk x y z) =
      SemidirectR2R.mk (x * Real.cos s - c * y * Real.sin s)
        ((x / c) * Real.sin s + y * Real.cos s) (s + z) := by
  rw [verticalTranslation_mk, expOp_e2Matrix_eq hc]
  apply SemidirectR2R.ext
  · rw [← SemidirectR2R.horiz_apply_zero, SemidirectR2R.horiz_mkHorizVert]; simp
  · rw [← SemidirectR2R.horiz_apply_one, SemidirectR2R.horiz_mkHorizVert]; simp
  · rw [SemidirectR2R.z_mkHorizVert, SemidirectR2R.z_mk]

end HelixFormula

/-! ### Non-flat `\widetilde{E}(2)` minimal ODE `(sistemau)` (`main.tex:677–683`) -/

section MinimalOde

/-- Right-hand side of the `\theta'` equation in system `(sistemau)` (`main.tex:681`) for
vertically invariant minimal surfaces in `\widetilde{E}(2)` with metric parameter `c`. -/
def nonFlatE2ThetaRhs (c x y θ : ℝ) : ℝ :=
  ((1 + c ^ 2 + (1 - c ^ 2) * Real.cos (2 * θ)) * (x * Real.sin θ - c ^ 2 * y * Real.cos θ)) /
    (2 * (c ^ 2 + x ^ 2 + c ^ 4 * y ^ 2))

theorem nonFlatE2ThetaRhs_def (c x y θ : ℝ) :
    nonFlatE2ThetaRhs c x y θ =
      ((1 + c ^ 2 + (1 - c ^ 2) * Real.cos (2 * θ)) *
          (x * Real.sin θ - c ^ 2 * y * Real.cos θ)) /
        (2 * (c ^ 2 + x ^ 2 + c ^ 4 * y ^ 2)) := by
  unfold nonFlatE2ThetaRhs; rfl

/-- Algebraic rewrite of the trigonometric factor in `(sistemau)`:
`\frac{1 + c^2 + (1 - c^2)\cos(2\theta)}{2} = \cos^2\theta + c^2 \sin^2\theta`. -/
theorem nonFlatE2_trig_factor_eq (c θ : ℝ) :
    (1 + c ^ 2 + (1 - c ^ 2) * Real.cos (2 * θ)) / 2 =
      Real.cos θ ^ 2 + c ^ 2 * Real.sin θ ^ 2 := by
  rw [Real.cos_two_mul' θ]
  linear_combination ((1 + c ^ 2) / 2) * (Real.cos_sq_add_sin_sq θ).symm

theorem one_le_cos_sq_add_sq_mul_sin_sq {c : ℝ} (hc : 1 ≤ c) (θ : ℝ) :
    1 ≤ Real.cos θ ^ 2 + c ^ 2 * Real.sin θ ^ 2 := by
  have hc2 : 1 ≤ c ^ 2 := by nlinarith
  nlinarith [Real.cos_sq_add_sin_sq θ, sq_nonneg (Real.sin θ)]

theorem cos_sq_add_sq_mul_sin_sq_le {c : ℝ} (hc : 1 ≤ c) (θ : ℝ) :
    Real.cos θ ^ 2 + c ^ 2 * Real.sin θ ^ 2 ≤ c ^ 2 := by
  have hc2 : 1 ≤ c ^ 2 := by nlinarith
  nlinarith [Real.cos_sq_add_sin_sq θ, sq_nonneg (Real.cos θ)]

/-- Simplified expression for `nonFlatE2ThetaRhs` without the factor of `2`. -/
theorem nonFlatE2ThetaRhs_eq (c x y θ : ℝ) :
    nonFlatE2ThetaRhs c x y θ =
      ((Real.cos θ ^ 2 + c ^ 2 * Real.sin θ ^ 2) * (x * Real.sin θ - c ^ 2 * y * Real.cos θ)) /
        (c ^ 2 + x ^ 2 + c ^ 4 * y ^ 2) := by
  rw [nonFlatE2ThetaRhs_def]
  have htrig : 1 + c ^ 2 + (1 - c ^ 2) * Real.cos (2 * θ) =
      2 * (Real.cos θ ^ 2 + c ^ 2 * Real.sin θ ^ 2) := by
    linarith [nonFlatE2_trig_factor_eq c θ]
  rw [htrig, mul_assoc, mul_div_mul_left _ _ two_ne_zero]

/-- A horizontal curve `(x, y)` with tangent angle `\theta` solves the minimal surface ODE
system `(sistemau)` (`main.tex:677–683`) on `s : Set ℝ` in `\widetilde{E}(2)` with parameter
`c`. -/
def IsNonFlatE2MinimalAngle (c : ℝ) (x y θ : ℝ → ℝ) (s : Set ℝ := Set.univ) : Prop :=
  ∀ t ∈ s,
    HasDerivAt x (Real.cos (θ t)) t ∧
    HasDerivAt y (Real.sin (θ t)) t ∧
    HasDerivAt θ (nonFlatE2ThetaRhs c (x t) (y t) (θ t)) t

@[simp] theorem isNonFlatE2MinimalAngle_iff (c : ℝ) (x y θ : ℝ → ℝ) (s : Set ℝ) :
    IsNonFlatE2MinimalAngle c x y θ s ↔
      ∀ t ∈ s,
        HasDerivAt x (Real.cos (θ t)) t ∧
        HasDerivAt y (Real.sin (θ t)) t ∧
        HasDerivAt θ (nonFlatE2ThetaRhs c (x t) (y t) (θ t)) t :=
  Iff.rfl

/-- Equivalence between zero mean curvature (`H = 0`) in `TauCeti.SemidirectR2R (e2Matrix c)`
(`c > 0`) and `IsNonFlatE2MinimalAngle c x y \theta s` (`(sistemau)`). -/
theorem isVerticallyInvariantCmc_e2Matrix_iff {c : ℝ} (hc : 0 < c) (x y θ : ℝ → ℝ)
    (s : Set ℝ) :
    IsVerticallyInvariantCmc (e2Matrix c) 0 x y θ s ↔ IsNonFlatE2MinimalAngle c x y θ s := by
  rw [isVerticallyInvariantCmc_iff, isNonFlatE2MinimalAngle_iff]
  refine forall₂_congr fun t _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  have hden1 : 4 * ((x t * Real.cos (θ t) + c ^ 2 * y t * Real.sin (θ t)) ^ 2 + c ^ 2) *
      Real.sqrt (1 + (x t * Real.cos (θ t) / c + c * y t * Real.sin (θ t)) ^ 2) ≠ 0 := by
    positivity
  have hden2 : 2 * (c ^ 2 + x t ^ 2 + c ^ 4 * y t ^ 2) ≠ 0 := by positivity
  constructor
  · rintro ⟨θ', hθ', hH⟩
    rw [meanCurvatureValue_e2Matrix hc, div_eq_zero_iff] at hH
    have hnum := hH.resolve_right hden1
    have hθ'_eq : θ' = nonFlatE2ThetaRhs c (x t) (y t) (θ t) := by
      rw [nonFlatE2ThetaRhs_def]; field_simp [hden2]; linarith
    rwa [hθ'_eq] at hθ'
  · intro hθ
    refine ⟨nonFlatE2ThetaRhs c (x t) (y t) (θ t), hθ, ?_⟩
    rw [meanCurvatureValue_e2Matrix hc, div_eq_zero_iff]
    left; rw [nonFlatE2ThetaRhs_def]; field_simp [hden2]; ring

end MinimalOde

/-! ### Derivative bounds, global existence, and uniqueness (Proposition 7) -/

section GlobalExistence

/-- Cauchy–Schwarz bound `(39)` (`main.tex:690`):
`\frac{|x\sin\theta - c^2 y\cos\theta|}{c^2 + x^2 + c^4 y^2} \le
 \frac{\sqrt{x^2 + c^4 y^2}}{c^2 + x^2 + c^4 y^2} \le \frac{1}{2c}` for `c > 0`. -/
theorem nonFlatE2_cs_bound {c : ℝ} (hc : 0 < c) (x y θ : ℝ) :
    |x * Real.sin θ - c ^ 2 * y * Real.cos θ| / (c ^ 2 + x ^ 2 + c ^ 4 * y ^ 2) ≤
        Real.sqrt (x ^ 2 + c ^ 4 * y ^ 2) / (c ^ 2 + x ^ 2 + c ^ 4 * y ^ 2) ∧
      Real.sqrt (x ^ 2 + c ^ 4 * y ^ 2) / (c ^ 2 + x ^ 2 + c ^ 4 * y ^ 2) ≤ 1 / (2 * c) := by
  have hpos : 0 < c ^ 2 + x ^ 2 + c ^ 4 * y ^ 2 := by positivity
  refine ⟨div_le_div_of_nonneg_right ?_ hpos.le, ?_⟩
  · have hid : (x * Real.sin θ - c ^ 2 * y * Real.cos θ) ^ 2 +
        (x * Real.cos θ + c ^ 2 * y * Real.sin θ) ^ 2 = x ^ 2 + c ^ 4 * y ^ 2 := by
      linear_combination (x ^ 2 + c ^ 4 * y ^ 2) * (Real.cos_sq_add_sin_sq θ)
    have hsq : (x * Real.sin θ - c ^ 2 * y * Real.cos θ) ^ 2 ≤ x ^ 2 + c ^ 4 * y ^ 2 := by
      linarith [sq_nonneg (x * Real.cos θ + c ^ 2 * y * Real.sin θ)]
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq
  · set u := Real.sqrt (x ^ 2 + c ^ 4 * y ^ 2)
    have hu_sq : u ^ 2 = x ^ 2 + c ^ 4 * y ^ 2 := Real.sq_sqrt (by positivity)
    rw [div_le_div_iff₀ hpos (by positivity)]
    nlinarith [sq_nonneg (u - c), hu_sq]

/-- Sharp bound in terms of `\sqrt{x^2 + c^4 y^2}` (`main.tex:714`). -/
theorem abs_nonFlatE2ThetaRhs_le_sqrt {c : ℝ} (hc : 1 ≤ c) (x y θ : ℝ) :
    |nonFlatE2ThetaRhs c x y θ| ≤
      c ^ 2 * (Real.sqrt (x ^ 2 + c ^ 4 * y ^ 2) / (c ^ 2 + x ^ 2 + c ^ 4 * y ^ 2)) := by
  have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one hc
  have hden : 0 < c ^ 2 + x ^ 2 + c ^ 4 * y ^ 2 := by positivity
  rw [nonFlatE2ThetaRhs_eq, mul_div_assoc, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ Real.cos θ ^ 2 + c ^ 2 * Real.sin θ ^ 2),
    abs_div, abs_of_pos hden]
  exact mul_le_mul (cos_sq_add_sq_mul_sin_sq_le hc θ) (nonFlatE2_cs_bound hc_pos x y θ).1
    (by positivity) (by positivity)

/-- Uniform curvature bound `|nonFlatE2ThetaRhs c x y \theta| \le c / 2` for `c \ge 1`
(Proposition 7, `main.tex:688–692`). -/
theorem abs_nonFlatE2ThetaRhs_le {c : ℝ} (hc : 1 ≤ c) (x y θ : ℝ) :
    |nonFlatE2ThetaRhs c x y θ| ≤ c / 2 := by
  have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one hc
  calc
    |nonFlatE2ThetaRhs c x y θ|
      ≤ c ^ 2 * (Real.sqrt (x ^ 2 + c ^ 4 * y ^ 2) / (c ^ 2 + x ^ 2 + c ^ 4 * y ^ 2)) :=
        abs_nonFlatE2ThetaRhs_le_sqrt hc x y θ
    _ ≤ c ^ 2 * (1 / (2 * c)) :=
        mul_le_mul_of_nonneg_left (nonFlatE2_cs_bound hc_pos x y θ).2 (by positivity)
    _ = c / 2 := by field_simp [hc_pos.ne']

/-- Along any solution of `(sistemau)` with `c \ge 1`, `|\theta'(t)| \le c / 2`. -/
theorem nonFlatE2_abs_deriv_theta_le {c : ℝ} (hc : 1 ≤ c) {x y θ : ℝ → ℝ} {s : Set ℝ}
    (hsol : IsNonFlatE2MinimalAngle c x y θ s) :
    ∀ t ∈ s, ∀ θ', HasDerivAt θ θ' t → |θ'| ≤ c / 2 := fun t ht θ' hθ' ↦ by
  rw [hθ'.unique (hsol t ht).2.2]; exact abs_nonFlatE2ThetaRhs_le hc (x t) (y t) (θ t)

private def nonFlatE2Field (c : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (Real.cos p.2.2, Real.sin p.2.2, nonFlatE2ThetaRhs c p.1 p.2.1 p.2.2)

private theorem abs_div_quad_le_half {c : ℝ} (hc : 1 ≤ c) (u v : ℝ) :
    |u| / (c ^ 2 + u ^ 2 + v ^ 2) ≤ 1 / 2 := by
  have hden : 0 < c ^ 2 + u ^ 2 + v ^ 2 := by positivity
  rw [div_le_div_iff₀ hden zero_lt_two]
  have : 1 ≤ c ^ 2 := by nlinarith
  nlinarith [sq_nonneg (|u| - 1), sq_abs u, sq_nonneg v]

private theorem coord_div_quad_lipschitz {c : ℝ} (hc : 1 ≤ c) (u₁ v₁ u₂ v₂ : ℝ) :
    |u₁ / (c ^ 2 + u₁ ^ 2 + v₁ ^ 2) - u₂ / (c ^ 2 + u₂ ^ 2 + v₂ ^ 2)| ≤
      3 * |u₁ - u₂| + |v₁ - v₂| := by
  set D₁ := c ^ 2 + u₁ ^ 2 + v₁ ^ 2
  set D₂ := c ^ 2 + u₂ ^ 2 + v₂ ^ 2
  have hc2 : 1 ≤ c ^ 2 := by nlinarith
  have hD₁ : 1 ≤ D₁ := by dsimp [D₁]; nlinarith [sq_nonneg u₁, sq_nonneg v₁]
  have hD₂ : 1 ≤ D₂ := by dsimp [D₂]; nlinarith [sq_nonneg u₂, sq_nonneg v₂]
  have hD₁₂ : 0 < D₁ * D₂ := by positivity
  have hu₁ : 2 * |u₁| ≤ D₁ := by
    dsimp [D₁]; nlinarith [sq_nonneg (|u₁| - 1), sq_abs u₁, sq_nonneg v₁]
  have hu₂ : 2 * |u₂| ≤ D₂ := by
    dsimp [D₂]; nlinarith [sq_nonneg (|u₂| - 1), sq_abs u₂, sq_nonneg v₂]
  have hv₁ : 2 * |v₁| ≤ D₁ := by
    dsimp [D₁]; nlinarith [sq_nonneg (|v₁| - 1), sq_abs v₁, sq_nonneg u₁]
  have huv₂ : 2 * |u₂ * v₂| ≤ D₂ := by
    rw [abs_mul]; dsimp [D₂]; nlinarith [sq_nonneg (|u₂| - |v₂|), sq_abs u₂, sq_abs v₂]
  have hcoeff1 : |c ^ 2 - u₁ * u₂ + v₂ ^ 2| ≤ 3 * (D₁ * D₂) := by
    have ha := abs_add_le (c ^ 2 - u₁ * u₂) (v₂ ^ 2)
    have hb := abs_sub (c ^ 2) (u₁ * u₂)
    rw [abs_of_nonneg (sq_nonneg v₂)] at ha
    rw [abs_of_nonneg (sq_nonneg c), abs_mul] at hb
    have : c ^ 2 ≤ D₁ := by dsimp [D₁]; linarith [sq_nonneg u₁, sq_nonneg v₁]
    have : v₂ ^ 2 ≤ D₂ := by dsimp [D₂]; linarith [sq_nonneg u₂]
    nlinarith [abs_nonneg u₁, abs_nonneg u₂]
  have hcoeff2 : |u₂ * (v₁ + v₂)| ≤ D₁ * D₂ := by
    have htri : |u₂ * (v₁ + v₂)| ≤ |u₂| * |v₁| + |u₂ * v₂| := by
      rw [abs_mul, abs_mul]
      calc |u₂| * |v₁ + v₂| ≤ |u₂| * (|v₁| + |v₂|) :=
            mul_le_mul_of_nonneg_left (abs_add_le _ _) (abs_nonneg _)
        _ = |u₂| * |v₁| + |u₂| * |v₂| := by ring
    nlinarith [abs_nonneg u₂, abs_nonneg v₁, abs_nonneg (u₂ * v₂)]
  have hid : (u₁ / D₁ - u₂ / D₂) * (D₁ * D₂) =
      (u₁ - u₂) * (c ^ 2 - u₁ * u₂ + v₂ ^ 2) + (v₂ - v₁) * (u₂ * (v₁ + v₂)) := by
    field_simp [hD₁₂.ne']; dsimp [D₁, D₂]; ring
  have htri : |(u₁ - u₂) * (c ^ 2 - u₁ * u₂ + v₂ ^ 2) + (v₂ - v₁) * (u₂ * (v₁ + v₂))| ≤
      |u₁ - u₂| * |c ^ 2 - u₁ * u₂ + v₂ ^ 2| + |v₂ - v₁| * |u₂ * (v₁ + v₂)| := by
    have h := abs_add_le ((u₁ - u₂) * (c ^ 2 - u₁ * u₂ + v₂ ^ 2)) ((v₂ - v₁) * (u₂ * (v₁ + v₂)))
    rwa [abs_mul, abs_mul] at h
  refine le_of_mul_le_mul_right ?_ hD₁₂
  calc
    |u₁ / D₁ - u₂ / D₂| * (D₁ * D₂)
      = |(u₁ - u₂) * (c ^ 2 - u₁ * u₂ + v₂ ^ 2) + (v₂ - v₁) * (u₂ * (v₁ + v₂))| := by
          rw [← abs_of_pos hD₁₂, ← abs_mul, hid]
    _ ≤ |u₁ - u₂| * |c ^ 2 - u₁ * u₂ + v₂ ^ 2| + |v₂ - v₁| * |u₂ * (v₁ + v₂)| := htri
    _ ≤ |u₁ - u₂| * (3 * (D₁ * D₂)) + |v₁ - v₂| * (D₁ * D₂) := by
          rw [abs_sub_comm v₂ v₁]
          exact add_le_add (mul_le_mul_of_nonneg_left hcoeff1 (abs_nonneg _))
            (mul_le_mul_of_nonneg_left hcoeff2 (abs_nonneg _))
    _ = (3 * |u₁ - u₂| + |v₁ - v₂|) * (D₁ * D₂) := by ring

private noncomputable def nonFlatE2Lip (c : ℝ) : ℝ≥0 :=
  ⟨6 * c ^ 2 + 4 * c ^ 4, by positivity⟩

private theorem lipschitzWith_nonFlatE2Field {c : ℝ} (hc : 1 ≤ c) :
    LipschitzWith (nonFlatE2Lip c) (nonFlatE2Field c) := by
  rw [lipschitzWith_iff_dist_le_mul]
  rintro ⟨x₁, y₁, θ₁⟩ ⟨x₂, y₂, θ₂⟩
  have hdx : |x₁ - x₂| ≤ dist (x₁, y₁, θ₁) (x₂, y₂, θ₂) := by
    rw [Prod.dist_eq, Real.dist_eq]; exact le_max_left _ _
  have hdy : |y₁ - y₂| ≤ dist (x₁, y₁, θ₁) (x₂, y₂, θ₂) := by
    rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq]
    exact le_trans (le_max_left _ _) (le_max_right _ _)
  have hdθ : |θ₁ - θ₂| ≤ dist (x₁, y₁, θ₁) (x₂, y₂, θ₂) := by
    rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq]
    exact le_trans (le_max_right _ _) (le_max_right _ _)
  have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one hc
  have hK : (1 : ℝ) ≤ 6 * c ^ 2 + 4 * c ^ 4 := by nlinarith [sq_nonneg c, pow_nonneg hc_pos.le 4]
  have hcos_lip : |Real.cos θ₁ - Real.cos θ₂| ≤ |θ₁ - θ₂| := by
    simpa [Real.dist_eq] using Real.lipschitzWith_cos.dist_le_mul θ₁ θ₂
  have hsin_lip : |Real.sin θ₁ - Real.sin θ₂| ≤ |θ₁ - θ₂| := by
    simpa [Real.dist_eq] using Real.lipschitzWith_sin.dist_le_mul θ₁ θ₂
  have hcos : dist (Real.cos θ₁) (Real.cos θ₂) ≤
      (6 * c ^ 2 + 4 * c ^ 4) * dist (x₁, y₁, θ₁) (x₂, y₂, θ₂) :=
    le_trans (by simpa [Real.dist_eq] using hcos_lip.trans hdθ)
      (le_mul_of_one_le_left dist_nonneg hK)
  have hsin : dist (Real.sin θ₁) (Real.sin θ₂) ≤
      (6 * c ^ 2 + 4 * c ^ 4) * dist (x₁, y₁, θ₁) (x₂, y₂, θ₂) :=
    le_trans (by simpa [Real.dist_eq] using hsin_lip.trans hdθ)
      (le_mul_of_one_le_left dist_nonneg hK)
  have hrhs : dist (nonFlatE2ThetaRhs c x₁ y₁ θ₁) (nonFlatE2ThetaRhs c x₂ y₂ θ₂) ≤
      (6 * c ^ 2 + 4 * c ^ 4) * dist (x₁, y₁, θ₁) (x₂, y₂, θ₂) := by
    rw [Real.dist_eq, nonFlatE2ThetaRhs_eq, nonFlatE2ThetaRhs_eq]
    set φ : ℝ → ℝ := fun θ ↦ Real.cos θ ^ 2 + c ^ 2 * Real.sin θ ^ 2
    set g : ℝ → ℝ → ℝ → ℝ := fun x y θ ↦
      (x * Real.sin θ - c ^ 2 * y * Real.cos θ) / (c ^ 2 + x ^ 2 + c ^ 4 * y ^ 2)
    have hφ_le : |φ θ₁| ≤ c ^ 2 := by
      rw [abs_of_nonneg (by positivity)]; exact cos_sq_add_sq_mul_sin_sq_le hc θ₁
    have hφ_lip : |φ θ₁ - φ θ₂| ≤ 2 * c ^ 2 * |θ₁ - θ₂| := by
      have hid : φ θ₁ - φ θ₂ = (c ^ 2 - 1) * (Real.sin θ₁ ^ 2 - Real.sin θ₂ ^ 2) := by
        have h1 := Real.cos_sq_add_sin_sq θ₁
        have h2 := Real.cos_sq_add_sin_sq θ₂
        dsimp [φ]; linear_combination h1 - h2
      have hsq : |Real.sin θ₁ ^ 2 - Real.sin θ₂ ^ 2| ≤ 2 * |θ₁ - θ₂| := by
        rw [sq_sub_sq, abs_mul]
        exact mul_le_mul ((abs_add_le _ _).trans
            ((add_le_add (Real.abs_sin_le_one θ₁) (Real.abs_sin_le_one θ₂)).trans_eq
              (by norm_num)))
          hsin_lip (abs_nonneg _) zero_le_two
      rw [hid, abs_mul, abs_of_nonneg (by nlinarith : 0 ≤ c ^ 2 - 1)]
      exact (mul_le_mul (by linarith : c ^ 2 - 1 ≤ c ^ 2) hsq (abs_nonneg _)
        (by positivity)).trans_eq (by ring)
    have hg_bound : |g x₂ y₂ θ₂| ≤ 1 / 2 := by
      have hden : 0 < c ^ 2 + x₂ ^ 2 + c ^ 4 * y₂ ^ 2 := by positivity
      have h1 := (nonFlatE2_cs_bound hc_pos x₂ y₂ θ₂).1.trans (nonFlatE2_cs_bound hc_pos x₂ y₂ θ₂).2
      have h2 : 1 / (2 * c) ≤ 1 / 2 :=
        div_le_div_of_nonneg_left zero_le_one zero_lt_two (by linarith)
      simpa [g, abs_div, abs_of_pos hden] using h1.trans h2
    have hg_xy : |g x₁ y₁ θ₁ - g x₂ y₂ θ₁| ≤ 4 * |x₁ - x₂| + 4 * c ^ 2 * |y₁ - y₂| := by
      set ax₁ := x₁ / (c ^ 2 + x₁ ^ 2 + (c ^ 2 * y₁) ^ 2)
      set ax₂ := x₂ / (c ^ 2 + x₂ ^ 2 + (c ^ 2 * y₂) ^ 2)
      set ay₁ := (c ^ 2 * y₁) / (c ^ 2 + x₁ ^ 2 + (c ^ 2 * y₁) ^ 2)
      set ay₂ := (c ^ 2 * y₂) / (c ^ 2 + x₂ ^ 2 + (c ^ 2 * y₂) ^ 2)
      have hsub : g x₁ y₁ θ₁ - g x₂ y₂ θ₁ =
          Real.sin θ₁ * (ax₁ - ax₂) - Real.cos θ₁ * (ay₁ - ay₂) := by
        dsimp [g, ax₁, ax₂, ay₁, ay₂]; ring_nf
      have hax : |ax₁ - ax₂| ≤ 3 * |x₁ - x₂| + c ^ 2 * |y₁ - y₂| := by
        have h := coord_div_quad_lipschitz hc x₁ (c ^ 2 * y₁) x₂ (c ^ 2 * y₂)
        rwa [← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg c)] at h
      have hay : |ay₁ - ay₂| ≤ 3 * (c ^ 2 * |y₁ - y₂|) + |x₁ - x₂| := by
        have h := coord_div_quad_lipschitz hc (c ^ 2 * y₁) x₁ (c ^ 2 * y₂) x₂
        have e1 : c ^ 2 + (c ^ 2 * y₁) ^ 2 + x₁ ^ 2 = c ^ 2 + x₁ ^ 2 + (c ^ 2 * y₁) ^ 2 := by ring
        have e2 : c ^ 2 + (c ^ 2 * y₂) ^ 2 + x₂ ^ 2 = c ^ 2 + x₂ ^ 2 + (c ^ 2 * y₂) ^ 2 := by ring
        rwa [e1, e2, ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg c)] at h
      calc |g x₁ y₁ θ₁ - g x₂ y₂ θ₁|
          ≤ |Real.sin θ₁| * |ax₁ - ax₂| + |Real.cos θ₁| * |ay₁ - ay₂| := by
              rw [hsub]
              exact (abs_sub (Real.sin θ₁ * (ax₁ - ax₂))
                (Real.cos θ₁ * (ay₁ - ay₂))).trans_eq (by simp [abs_mul])
        _ ≤ 1 * (3 * |x₁ - x₂| + c ^ 2 * |y₁ - y₂|) +
              1 * (3 * (c ^ 2 * |y₁ - y₂|) + |x₁ - x₂|) :=
            add_le_add (mul_le_mul (Real.abs_sin_le_one θ₁) hax (abs_nonneg _) zero_le_one)
              (mul_le_mul (Real.abs_cos_le_one θ₁) hay (abs_nonneg _) zero_le_one)
        _ = 4 * |x₁ - x₂| + 4 * c ^ 2 * |y₁ - y₂| := by ring
    have hg_θ : |g x₂ y₂ θ₁ - g x₂ y₂ θ₂| ≤ |θ₁ - θ₂| := by
      set D₂ := c ^ 2 + x₂ ^ 2 + c ^ 4 * y₂ ^ 2
      have hD₂ : 0 < D₂ := by positivity
      have hx_le : |x₂| / D₂ ≤ 1 / 2 := by
        have h := abs_div_quad_le_half hc x₂ (c ^ 2 * y₂)
        rwa [show c ^ 2 + x₂ ^ 2 + (c ^ 2 * y₂) ^ 2 = D₂ by dsimp [D₂]; ring] at h
      have hy_le : |c ^ 2 * y₂| / D₂ ≤ 1 / 2 := by
        have h := abs_div_quad_le_half hc (c ^ 2 * y₂) x₂
        rwa [show c ^ 2 + (c ^ 2 * y₂) ^ 2 + x₂ ^ 2 = D₂ by dsimp [D₂]; ring] at h
      have hsub : g x₂ y₂ θ₁ - g x₂ y₂ θ₂ =
          (x₂ * (Real.sin θ₁ - Real.sin θ₂) - c ^ 2 * y₂ * (Real.cos θ₁ - Real.cos θ₂)) / D₂ := by
        dsimp [g, D₂]; ring
      rw [hsub, abs_div, abs_of_pos hD₂]
      calc |x₂ * (Real.sin θ₁ - Real.sin θ₂) - c ^ 2 * y₂ * (Real.cos θ₁ - Real.cos θ₂)| / D₂
          ≤ (|x₂| * |Real.sin θ₁ - Real.sin θ₂| + |c ^ 2 * y₂| * |Real.cos θ₁ - Real.cos θ₂|) /
              D₂ := by
            refine div_le_div_of_nonneg_right ?_ hD₂.le
            exact (abs_sub (x₂ * (Real.sin θ₁ - Real.sin θ₂))
              (c ^ 2 * y₂ * (Real.cos θ₁ - Real.cos θ₂))).trans_eq (by simp [abs_mul])
        _ ≤ (|x₂| * |θ₁ - θ₂| + |c ^ 2 * y₂| * |θ₁ - θ₂|) / D₂ :=
            div_le_div_of_nonneg_right
              (add_le_add (mul_le_mul_of_nonneg_left hsin_lip (abs_nonneg _))
                (mul_le_mul_of_nonneg_left hcos_lip (abs_nonneg _)))
              hD₂.le
        _ = (|x₂| / D₂ + |c ^ 2 * y₂| / D₂) * |θ₁ - θ₂| := by ring
        _ ≤ (1 / 2 + 1 / 2) * |θ₁ - θ₂| :=
            mul_le_mul_of_nonneg_right (add_le_add hx_le hy_le) (abs_nonneg _)
        _ = |θ₁ - θ₂| := by ring
    have hsplit : φ θ₁ * g x₁ y₁ θ₁ - φ θ₂ * g x₂ y₂ θ₂ =
        (φ θ₁ * (g x₁ y₁ θ₁ - g x₂ y₂ θ₁) + φ θ₁ * (g x₂ y₂ θ₁ - g x₂ y₂ θ₂)) +
          (φ θ₁ - φ θ₂) * g x₂ y₂ θ₂ := by ring
    have hrhs_fg : |φ θ₁ * g x₁ y₁ θ₁ - φ θ₂ * g x₂ y₂ θ₂| ≤
        (6 * c ^ 2 + 4 * c ^ 4) * dist (x₁, y₁, θ₁) (x₂, y₂, θ₂) := by
      calc |φ θ₁ * g x₁ y₁ θ₁ - φ θ₂ * g x₂ y₂ θ₂|
          ≤ |φ θ₁| * |g x₁ y₁ θ₁ - g x₂ y₂ θ₁| + |φ θ₁| * |g x₂ y₂ θ₁ - g x₂ y₂ θ₂| +
              |φ θ₁ - φ θ₂| * |g x₂ y₂ θ₂| := by
            rw [hsplit]
            have htri := (abs_add_le
              (φ θ₁ * (g x₁ y₁ θ₁ - g x₂ y₂ θ₁) + φ θ₁ * (g x₂ y₂ θ₁ - g x₂ y₂ θ₂))
              ((φ θ₁ - φ θ₂) * g x₂ y₂ θ₂)).trans
              (add_le_add (abs_add_le
                (φ θ₁ * (g x₁ y₁ θ₁ - g x₂ y₂ θ₁))
                (φ θ₁ * (g x₂ y₂ θ₁ - g x₂ y₂ θ₂))) le_rfl)
            simpa only [abs_mul] using htri
        _ ≤ c ^ 2 * (4 * |x₁ - x₂| + 4 * c ^ 2 * |y₁ - y₂|) + c ^ 2 * |θ₁ - θ₂| +
              (2 * c ^ 2 * |θ₁ - θ₂|) * (1 / 2) := by gcongr
        _ ≤ c ^ 2 * (4 * dist (x₁, y₁, θ₁) (x₂, y₂, θ₂) +
                4 * c ^ 2 * dist (x₁, y₁, θ₁) (x₂, y₂, θ₂)) +
              c ^ 2 * dist (x₁, y₁, θ₁) (x₂, y₂, θ₂) +
              (2 * c ^ 2 * dist (x₁, y₁, θ₁) (x₂, y₂, θ₂)) * (1 / 2) := by gcongr
        _ = (6 * c ^ 2 + 4 * c ^ 4) * dist (x₁, y₁, θ₁) (x₂, y₂, θ₂) := by ring
    simpa only [φ, g, mul_div_assoc] using hrhs_fg
  have hlip_coe : (nonFlatE2Lip c : ℝ) = 6 * c ^ 2 + 4 * c ^ 4 := rfl
  rw [hlip_coe]
  simpa [nonFlatE2Field, Prod.dist_eq] using max_le hcos (max_le hsin hrhs)

private theorem norm_nonFlatE2Field_le {c : ℝ} (hc : 1 ≤ c) (p : ℝ × ℝ × ℝ) :
    ‖nonFlatE2Field c p‖ ≤ c := by
  rw [Prod.norm_def, Prod.norm_def]
  simp only [nonFlatE2Field, Real.norm_eq_abs]
  exact max_le (by linarith [Real.abs_cos_le_one p.2.2])
    (max_le (by linarith [Real.abs_sin_le_one p.2.2])
      ((abs_nonFlatE2ThetaRhs_le hc p.1 p.2.1 p.2.2).trans (by linarith)))

private theorem isNonFlatE2MinimalAngle_iff_field {c : ℝ} {x y θ : ℝ → ℝ} {s : Set ℝ} :
    IsNonFlatE2MinimalAngle c x y θ s ↔
      ∀ t ∈ s, HasDerivAt (fun τ ↦ (x τ, y τ, θ τ))
        (nonFlatE2Field c (x t, y t, θ t)) t := by
  refine forall₂_congr fun t _ ↦ ⟨fun ⟨hx, hy, hθ⟩ ↦ hx.prodMk (hy.prodMk hθ), fun h ↦ ?_⟩
  have h1 := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t h
  have h23 := (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t h
  exact ⟨h1, (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h23,
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h23⟩

/-- Uniqueness of solutions of `(sistemau)` on any preconnected set `s` (`c \ge 1`). -/
theorem eqOn_of_isNonFlatE2MinimalAngle {c : ℝ} (hc : 1 ≤ c)
    {x₁ y₁ θ₁ x₂ y₂ θ₂ : ℝ → ℝ} {s : Set ℝ} (hs : IsPreconnected s)
    {t₀ : ℝ} (ht₀ : t₀ ∈ s)
    (h1 : IsNonFlatE2MinimalAngle c x₁ y₁ θ₁ s)
    (h2 : IsNonFlatE2MinimalAngle c x₂ y₂ θ₂ s)
    (hx₀ : x₁ t₀ = x₂ t₀) (hy₀ : y₁ t₀ = y₂ t₀) (hθ₀ : θ₁ t₀ = θ₂ t₀) :
    ∀ t ∈ s, x₁ t = x₂ t ∧ y₁ t = y₂ t ∧ θ₁ t = θ₂ t := by
  let f : ℝ → ℝ × ℝ × ℝ := fun t ↦ (x₁ t, y₁ t, θ₁ t)
  let g : ℝ → ℝ × ℝ × ℝ := fun t ↦ (x₂ t, y₂ t, θ₂ t)
  have hf := isNonFlatE2MinimalAngle_iff_field.mp h1
  have hg := isNonFlatE2MinimalAngle_iff_field.mp h2
  have hlip := lipschitzWith_nonFlatE2Field hc
  intro t ht
  have hfg : f t = g t := by
    rcases le_total t₀ t with hle | hle
    · have hsub : Icc t₀ t ⊆ s := hs.ordConnected.out ht₀ ht
      exact ODE_solution_unique (v := fun _ ↦ nonFlatE2Field c) (fun _ ↦ hlip)
        (HasDerivAt.continuousOn fun τ hτ ↦ hf τ (hsub hτ))
        (fun τ hτ ↦ (hf τ (hsub (Ico_subset_Icc_self hτ))).hasDerivWithinAt)
        (HasDerivAt.continuousOn fun τ hτ ↦ hg τ (hsub hτ))
        (fun τ hτ ↦ (hg τ (hsub (Ico_subset_Icc_self hτ))).hasDerivWithinAt)
        (by simp [hx₀, hy₀, hθ₀]) (right_mem_Icc.mpr hle)
    · have hsub : Icc t t₀ ⊆ s := hs.ordConnected.out ht ht₀
      exact ODE_solution_unique_of_mem_Icc_left (v := fun _ ↦ nonFlatE2Field c)
        (s := fun _ ↦ Set.univ) (fun _ _ ↦ hlip.lipschitzOnWith)
        (HasDerivAt.continuousOn fun τ hτ ↦ hf τ (hsub hτ))
        (fun τ hτ ↦ (hf τ (hsub (Ioc_subset_Icc_self hτ))).hasDerivWithinAt) (fun _ _ ↦ trivial)
        (HasDerivAt.continuousOn fun τ hτ ↦ hg τ (hsub hτ))
        (fun τ hτ ↦ (hg τ (hsub (Ioc_subset_Icc_self hτ))).hasDerivWithinAt) (fun _ _ ↦ trivial)
        (by simp [hx₀, hy₀, hθ₀]) (left_mem_Icc.mpr hle)
  exact ⟨congrArg Prod.fst hfg, congrArg (fun p ↦ p.2.1) hfg, congrArg (fun p ↦ p.2.2) hfg⟩

/-- Global existence and uniqueness for `(sistemau)` with `c \ge 1` (Proposition 7,
`main.tex:684–693`). -/
theorem existsUnique_global_nonFlatE2MinimalAngle {c : ℝ} (hc : 1 ≤ c) (t₀ x₀ y₀ θ₀ : ℝ) :
    ∃ x y θ : ℝ → ℝ,
      IsNonFlatE2MinimalAngle c x y θ Set.univ ∧
        x t₀ = x₀ ∧ y t₀ = y₀ ∧ θ t₀ = θ₀ ∧
        ∀ x' y' θ' : ℝ → ℝ,
          IsNonFlatE2MinimalAngle c x' y' θ' Set.univ →
          x' t₀ = x₀ → y' t₀ = y₀ → θ' t₀ = θ₀ →
          x' = x ∧ y' = y ∧ θ' = θ := by
  have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one hc
  set L : NNReal := ⟨c, hc_pos.le⟩
  have hlip := lipschitzWith_nonFlatE2Field hc
  let X₀ : ℝ × ℝ × ℝ := (x₀, y₀, θ₀)
  have hloc : ∀ n : ℕ, ∃ α : ℝ → ℝ × ℝ × ℝ, α t₀ = X₀ ∧
      ∀ t ∈ Icc (t₀ - ((n : ℝ) + 1)) (t₀ + ((n : ℝ) + 1)),
        HasDerivWithinAt α (nonFlatE2Field c (α t))
          (Icc (t₀ - ((n : ℝ) + 1)) (t₀ + ((n : ℝ) + 1))) t := fun n ↦ by
    set T : ℝ := (n : ℝ) + 1
    set a : NNReal := ⟨c * T, mul_nonneg hc_pos.le (by positivity)⟩
    have hpl : IsPicardLindelof (fun _ ↦ nonFlatE2Field c) (tmin := t₀ - T) (tmax := t₀ + T)
        ⟨t₀, ⟨sub_le_self _ (by positivity), le_add_of_nonneg_right (by positivity)⟩⟩
        X₀ a 0 L (nonFlatE2Lip c) :=
      { lipschitzOnWith := fun _ _ ↦ hlip.lipschitzOnWith
        continuousOn := fun _ _ ↦ continuousOn_const
        norm_le := fun _ _ p _ ↦ norm_nonFlatE2Field_le hc p
        mul_max_le := by
          change c * max (t₀ + T - t₀) (t₀ - (t₀ - T)) ≤ c * T - (0 : ℝ≥0)
          simp only [add_sub_cancel_left, sub_sub_cancel, max_self, NNReal.coe_zero, sub_zero,
            le_refl] }
    exact hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  choose α hα₀ hα' using hloc
  let X : ℝ → ℝ × ℝ × ℝ := fun t ↦ α (Nat.ceil |t - t₀|) t
  have hα_agree : ∀ m n : ℕ, m ≤ n →
      EqOn (α m) (α n) (Icc (t₀ - ((m : ℝ) + 1)) (t₀ + ((m : ℝ) + 1))) := fun m n hmn ↦ by
    have hmn' : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
    have hsubIcc : Icc (t₀ - ((m : ℝ) + 1)) (t₀ + ((m : ℝ) + 1)) ⊆
        Icc (t₀ - ((n : ℝ) + 1)) (t₀ + ((n : ℝ) + 1)) := Icc_subset_Icc (by linarith) (by linarith)
    exact ODE_solution_unique_of_mem_Icc (v := fun _ ↦ nonFlatE2Field c)
      (s := fun _ ↦ Set.univ) (K := nonFlatE2Lip c) (fun _ _ ↦ hlip.lipschitzOnWith)
      ⟨by linarith, by linarith⟩
      (HasDerivWithinAt.continuousOn fun τ hτ ↦ hα' m τ hτ)
      (fun τ hτ ↦ (hα' m τ (Ioo_subset_Icc_self hτ)).hasDerivAt (Icc_mem_nhds hτ.1 hτ.2))
      (fun _ _ ↦ trivial)
      ((HasDerivWithinAt.continuousOn fun τ hτ ↦ hα' n τ hτ).mono hsubIcc)
      (fun τ hτ ↦ (hα' n τ (hsubIcc (Ioo_subset_Icc_self hτ))).hasDerivAt
        (Icc_mem_nhds (by linarith [hτ.1]) (by linarith [hτ.2])))
      (fun _ _ ↦ trivial) ((hα₀ m).trans (hα₀ n).symm)
  have hX_deriv : ∀ t : ℝ, HasDerivAt X (nonFlatE2Field c (X t)) t := fun t ↦ by
    set N : ℕ := Nat.ceil |t - t₀| + 1
    have ht_lt : |t - t₀| < N := by have := Nat.le_ceil |t - t₀|; push_cast [N]; linarith
    have hIoo : Ioo (t₀ - (N : ℝ)) (t₀ + (N : ℝ)) ∈ 𝓝 t :=
      Ioo_mem_nhds (by linarith [neg_abs_le (t - t₀)]) (by linarith [le_abs_self (t - t₀)])
    have hEq : EqOn X (α N) (Ioo (t₀ - (N : ℝ)) (t₀ + (N : ℝ))) := fun τ hτ ↦ by
      have hceil : Nat.ceil |τ - t₀| ≤ N :=
        Nat.ceil_le.mpr (abs_le.mpr ⟨by linarith [hτ.1], by linarith [hτ.2]⟩)
      have := Nat.le_ceil |τ - t₀|
      exact hα_agree (Nat.ceil |τ - t₀|) N hceil
        ⟨by linarith [neg_abs_le (τ - t₀)], by linarith [le_abs_self (τ - t₀)]⟩
    have hsub : Icc (t₀ - (N : ℝ)) (t₀ + (N : ℝ)) ⊆
        Icc (t₀ - ((N : ℝ) + 1)) (t₀ + ((N : ℝ) + 1)) := Icc_subset_Icc (by linarith) (by linarith)
    have hαN_t := (hα' N t (hsub ⟨by linarith [neg_abs_le (t - t₀)],
      by linarith [le_abs_self (t - t₀)]⟩)).hasDerivAt
      (Icc_mem_nhds (by linarith [neg_abs_le (t - t₀)]) (by linarith [le_abs_self (t - t₀)]))
    rw [← hEq ⟨by linarith [neg_abs_le (t - t₀)], by linarith [le_abs_self (t - t₀)]⟩] at hαN_t
    exact hαN_t.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem hIoo hEq)
  refine ⟨fun t ↦ (X t).1, fun t ↦ (X t).2.1, fun t ↦ (X t).2.2,
    isNonFlatE2MinimalAngle_iff_field.mpr fun t _ ↦ hX_deriv t, ?_, ?_, ?_, ?_⟩
  · change (α (Nat.ceil |t₀ - t₀|) t₀).1 = x₀; rw [hα₀]
  · change (α (Nat.ceil |t₀ - t₀|) t₀).2.1 = y₀; rw [hα₀]
  · change (α (Nat.ceil |t₀ - t₀|) t₀).2.2 = θ₀; rw [hα₀]
  · intro x' y' θ' hsol' hx' hy' hθ'
    have huniq := eqOn_of_isNonFlatE2MinimalAngle hc isPreconnected_univ (mem_univ t₀) hsol'
      (isNonFlatE2MinimalAngle_iff_field.mpr fun t _ ↦ hX_deriv t)
      (by change x' t₀ = (X t₀).1; rw [hx']; simp [X, hα₀, X₀])
      (by change y' t₀ = (X t₀).2.1; rw [hy']; simp [X, hα₀, X₀])
      (by change θ' t₀ = (X t₀).2.2; rw [hθ']; simp [X, hα₀, X₀])
    exact ⟨funext fun t ↦ (huniq t (mem_univ t)).1,
      funext fun t ↦ (huniq t (mem_univ t)).2.1, funext fun t ↦ (huniq t (mem_univ t)).2.2⟩

/-- Extension lemma: any solution of `(sistemau)` (`c \ge 1`) on a connected set `s` containing
`t₀` extends uniquely to a global solution on `\mathbb{R}`. -/
theorem extend_nonFlatE2MinimalAngle_to_univ {c : ℝ} (hc : 1 ≤ c) {x y θ : ℝ → ℝ} {s : Set ℝ}
    (hs : IsConnected s) {t₀ : ℝ} (ht₀ : t₀ ∈ s) (hsol : IsNonFlatE2MinimalAngle c x y θ s) :
    ∃ X Y Θ : ℝ → ℝ,
      IsNonFlatE2MinimalAngle c X Y Θ Set.univ ∧
        (∀ t ∈ s, X t = x t ∧ Y t = y t ∧ Θ t = θ t) ∧
        ∀ X' Y' Θ' : ℝ → ℝ,
          IsNonFlatE2MinimalAngle c X' Y' Θ' Set.univ →
          (∀ t ∈ s, X' t = x t ∧ Y' t = y t ∧ Θ' t = θ t) →
          X' = X ∧ Y' = Y ∧ Θ' = Θ := by
  obtain ⟨X, Y, Θ, hglob, hX₀, hY₀, hΘ₀, huniq⟩ :=
    existsUnique_global_nonFlatE2MinimalAngle hc t₀ (x t₀) (y t₀) (θ t₀)
  refine ⟨X, Y, Θ, hglob,
    eqOn_of_isNonFlatE2MinimalAngle hc hs.isPreconnected ht₀ (fun t _ ↦ hglob t trivial) hsol
      hX₀ hY₀ hΘ₀,
    fun X' Y' Θ' hglob' heq' ↦ ?_⟩
  obtain ⟨h1, h2, h3⟩ := heq' t₀ ht₀
  exact huniq X' Y' Θ' hglob' h1 h2 h3

end GlobalExistence

/-! ### Continuous dependence on `c ∈ [1, ∞)` (`main.tex:695`) -/

section ContinuousDependence

private theorem dist_nonFlatE2Field_c_one_le {c : ℝ} (hc : 1 ≤ c) (p : ℝ × ℝ × ℝ) :
    dist (nonFlatE2Field c p) (nonFlatE2Field 1 p) ≤ 2 * (c ^ 4 - 1) := by
  rcases p with ⟨x, y, θ⟩
  have hcs : Real.cos θ ^ 2 + 1 ^ 2 * Real.sin θ ^ 2 = 1 := by simp [Real.cos_sq_add_sin_sq]
  have hDc : 0 < c ^ 2 + x ^ 2 + c ^ 4 * y ^ 2 := by positivity
  have hD1 : 0 < 1 + x ^ 2 + y ^ 2 := by positivity
  have hsplit : nonFlatE2ThetaRhs c x y θ - nonFlatE2ThetaRhs 1 x y θ =
      (c ^ 2 - 1) * Real.sin θ ^ 2 *
          ((x * Real.sin θ - c ^ 2 * y * Real.cos θ) / (c ^ 2 + x ^ 2 + c ^ 4 * y ^ 2)) -
        (c ^ 2 - 1) * y * Real.cos θ / (c ^ 2 + x ^ 2 + c ^ 4 * y ^ 2) -
        ((x * Real.sin θ - y * Real.cos θ) / (1 + x ^ 2 + y ^ 2)) *
          ((c ^ 2 - 1 + (c ^ 4 - 1) * y ^ 2) / (c ^ 2 + x ^ 2 + c ^ 4 * y ^ 2)) := by
    rw [nonFlatE2ThetaRhs_eq, nonFlatE2ThetaRhs_eq, hcs, one_mul]
    field_simp [hDc.ne', hD1.ne']
    linear_combination (x * Real.sin θ - c ^ 2 * y * Real.cos θ) * (1 + x ^ 2 + y ^ 2) *
      Real.cos_sq_add_sin_sq θ
  have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one hc
  have hc2 : 1 ≤ c ^ 2 := by nlinarith
  have hc4 : c ^ 2 ≤ c ^ 4 := by nlinarith
  have hgc : |(x * Real.sin θ - c ^ 2 * y * Real.cos θ) /
      (c ^ 2 + x ^ 2 + c ^ 4 * y ^ 2)| ≤ 1 / 2 := by
    have h := (nonFlatE2_cs_bound hc_pos x y θ).1.trans (nonFlatE2_cs_bound hc_pos x y θ).2
    have h2 : 1 / (2 * c) ≤ 1 / 2 := div_le_div_of_nonneg_left zero_le_one zero_lt_two (by linarith)
    simpa [abs_div, abs_of_pos hDc] using h.trans h2
  have hg1 : |(x * Real.sin θ - y * Real.cos θ) / (1 + x ^ 2 + y ^ 2)| ≤ 1 / 2 := by
    simpa [abs_div, abs_of_pos hD1] using
      (nonFlatE2_cs_bound zero_lt_one x y θ).1.trans (nonFlatE2_cs_bound zero_lt_one x y θ).2
  have ht1 : |(c ^ 2 - 1) * Real.sin θ ^ 2 *
      ((x * Real.sin θ - c ^ 2 * y * Real.cos θ) / (c ^ 2 + x ^ 2 + c ^ 4 * y ^ 2))| ≤
      (c ^ 2 - 1) / 2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg (sq_nonneg _)]
    calc (c ^ 2 - 1) * Real.sin θ ^ 2 *
          |(x * Real.sin θ - c ^ 2 * y * Real.cos θ) / (c ^ 2 + x ^ 2 + c ^ 4 * y ^ 2)|
        ≤ (c ^ 2 - 1) * 1 * (1 / 2) := by gcongr; exact Real.sin_sq_le_one θ
      _ = (c ^ 2 - 1) / 2 := by ring
  have ht2 : |(c ^ 2 - 1) * y * Real.cos θ / (c ^ 2 + x ^ 2 + c ^ 4 * y ^ 2)| ≤
      (c ^ 2 - 1) / 2 := by
    rw [abs_div, abs_of_pos hDc, div_le_iff₀ hDc, mul_assoc, abs_mul, abs_mul,
      abs_of_nonneg (by linarith : 0 ≤ c ^ 2 - 1)]
    have hy : 2 * |y| ≤ c ^ 2 + x ^ 2 + c ^ 4 * y ^ 2 := by
      nlinarith [sq_nonneg (|y| - 1), sq_abs y, sq_nonneg x, sq_nonneg y, hc4]
    calc (c ^ 2 - 1) * (|y| * |Real.cos θ|)
        ≤ (c ^ 2 - 1) * (|y| * 1) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one θ) (abs_nonneg _))
            (by linarith)
      _ ≤ (c ^ 2 - 1) / 2 * (c ^ 2 + x ^ 2 + c ^ 4 * y ^ 2) := by
          nlinarith [show 0 ≤ c ^ 2 - 1 by linarith]
  have ht3 : |((x * Real.sin θ - y * Real.cos θ) / (1 + x ^ 2 + y ^ 2)) *
      ((c ^ 2 - 1 + (c ^ 4 - 1) * y ^ 2) / (c ^ 2 + x ^ 2 + c ^ 4 * y ^ 2))| ≤
      (c ^ 4 - 1) / 2 := by
    rw [abs_mul, abs_div _ (c ^ 2 + x ^ 2 + c ^ 4 * y ^ 2), abs_of_pos hDc,
      abs_of_nonneg (by nlinarith [sq_nonneg y] : 0 ≤ c ^ 2 - 1 + (c ^ 4 - 1) * y ^ 2)]
    have hfrac : (c ^ 2 - 1 + (c ^ 4 - 1) * y ^ 2) / (c ^ 2 + x ^ 2 + c ^ 4 * y ^ 2) ≤
        c ^ 4 - 1 := by
      rw [div_le_iff₀ hDc]
      have : y ^ 2 ≤ c ^ 4 * y ^ 2 := by nlinarith [sq_nonneg y]
      nlinarith [sq_nonneg x, sq_nonneg y]
    exact (mul_le_mul hg1 hfrac (div_nonneg (by nlinarith [sq_nonneg y]) hDc.le)
      (by positivity)).trans_eq (by ring)
  have hthird : dist (nonFlatE2ThetaRhs c x y θ) (nonFlatE2ThetaRhs 1 x y θ) ≤
      2 * (c ^ 4 - 1) := by
    rw [Real.dist_eq, hsplit]
    calc |_ - _ - _| ≤ |_ * _| + |_ / _| + |_ * _| :=
          (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
      _ ≤ (c ^ 2 - 1) / 2 + (c ^ 2 - 1) / 2 + (c ^ 4 - 1) / 2 := add_le_add (add_le_add ht1 ht2) ht3
      _ ≤ 2 * (c ^ 4 - 1) := by linarith
  rw [Prod.dist_eq, Prod.dist_eq]; simp only [nonFlatE2Field, dist_self]
  exact max_le (by linarith) (max_le (by linarith) hthird)

/-- Continuous dependence on `c ∈ [1, ∞)` at `c = 1` on compact intervals (Case-1 repair of
`main.tex:695`, where global closeness over arbitrary intervals fails for unbounded `I`; see
`Errata.lean` for a counterexample on `[0, \infty)`): for any initial data `(x₀, y₀, \theta₀)` at
`t₀`, any compact interval `[a, b]`, and any `\varepsilon > 0`, there exists `\delta > 0` such
that for every `c ∈ [1, 1 + \delta)`, the global solution for `c` stays within `\varepsilon` of
the flat (`c = 1`) solution uniformly on `[a, b]`. -/
theorem tendsto_nonFlatE2MinimalAngle_c_one (t₀ x₀ y₀ θ₀ a b ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ c, 1 ≤ c → c < 1 + δ →
      ∀ x y θ x₁ y₁ θ₁ : ℝ → ℝ,
        IsNonFlatE2MinimalAngle c x y θ Set.univ →
        IsNonFlatE2MinimalAngle 1 x₁ y₁ θ₁ Set.univ →
        x t₀ = x₀ → y t₀ = y₀ → θ t₀ = θ₀ →
        x₁ t₀ = x₀ → y₁ t₀ = y₀ → θ₁ t₀ = θ₀ →
        ∀ t ∈ Set.Icc a b,
          dist (x t, y t, θ t) (x₁ t, y₁ t, θ₁ t) < ε ∧
            |x t - x₁ t| < ε ∧ |y t - y₁ t| < ε ∧ |θ t - θ₁ t| < ε := by
  set T : ℝ := max 0 (max (b - t₀) (t₀ - a))
  have hT : 0 ≤ T := le_max_left _ _
  let φ : ℝ → ℝ := fun c ↦ gronwallBound 0 10 (2 * (c ^ 4 - 1)) T
  have hφ_cont : Continuous φ := (gronwallBound_continuous_ε 0 10 T).comp (by fun_prop)
  have hφ_one : φ 1 = 0 := by simp [φ, gronwallBound_ε0_δ0]
  obtain ⟨δ, hδ, hδ_ball⟩ := Metric.continuousAt_iff.mp hφ_cont.continuousAt ε hε
  refine ⟨δ, hδ, fun c hc1 hc_lt x y θ x₁ y₁ θ₁ hsol hsol₁ hx₀ hy₀ hθ₀ hx₁₀ hy₁₀ hθ₁₀ t ht ↦ ?_⟩
  have hφ_lt : φ c < ε := by
    have hc_dist : dist c 1 < δ := by rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith
    simpa [Real.dist_eq, hφ_one] using lt_of_abs_lt (hδ_ball hc_dist)
  have hlip1 : LipschitzWith 10 (nonFlatE2Field 1) := by
    have h := lipschitzWith_nonFlatE2Field (c := 1) le_rfl
    have heq : nonFlatE2Lip 1 = 10 := by
      apply NNReal.coe_injective
      change (6 * (1 : ℝ) ^ 2 + 4 * 1 ^ 4) = 10
      norm_num
    rwa [heq] at h
  let X : ℝ → ℝ × ℝ × ℝ := fun τ ↦ (x τ, y τ, θ τ)
  let X₁ : ℝ → ℝ × ℝ × ℝ := fun τ ↦ (x₁ τ, y₁ τ, θ₁ τ)
  have hX_deriv : ∀ τ, HasDerivAt X (nonFlatE2Field c (X τ)) τ :=
    fun τ ↦ isNonFlatE2MinimalAngle_iff_field.mp hsol τ trivial
  have hX₁_deriv : ∀ τ, HasDerivAt X₁ (nonFlatE2Field 1 (X₁ τ)) τ :=
    fun τ ↦ isNonFlatE2MinimalAngle_iff_field.mp hsol₁ τ trivial
  have hdist_le : dist (X t) (X₁ t) ≤ φ c := by
    have hc2 : 1 ≤ c ^ 2 := by nlinarith
    have hc4 : 1 ≤ c ^ 4 := by nlinarith
    have hη_nonneg : 0 ≤ 2 * (c ^ 4 - 1) := by linarith
    rcases le_total t₀ t with hle | hle
    · have ht_Icc : t ∈ Set.Icc t₀ (t₀ + T) := ⟨hle, by
        linarith [ht.2, le_max_left (b - t₀) (t₀ - a),
          le_max_right (0 : ℝ) (max (b - t₀) (t₀ - a))]⟩
      have hgron := dist_le_of_approx_trajectories_ODE (v := fun _ ↦ nonFlatE2Field 1) (δ := 0)
        (fun _ ↦ hlip1) (HasDerivAt.continuousOn fun τ _ ↦ hX_deriv τ)
        (fun τ _ ↦ (hX_deriv τ).hasDerivWithinAt) (fun τ _ ↦ dist_nonFlatE2Field_c_one_le hc1 (X τ))
        (HasDerivAt.continuousOn fun τ _ ↦ hX₁_deriv τ)
        (fun τ _ ↦ (hX₁_deriv τ).hasDerivWithinAt) (fun _ _ ↦ (dist_self _).le)
        (by simp [X, X₁, hx₀, hy₀, hθ₀, hx₁₀, hy₁₀, hθ₁₀]) t ht_Icc
      rw [add_zero] at hgron
      exact hgron.trans (gronwallBound_mono le_rfl hη_nonneg (by norm_num) (by linarith [ht_Icc.2]))
    · have ht_Icc : -t ∈ Set.Icc (-t₀) (-t₀ + T) := ⟨neg_le_neg hle, by
        linarith [ht.1, le_max_right (b - t₀) (t₀ - a),
          le_max_right (0 : ℝ) (max (b - t₀) (t₀ - a))]⟩
      have hlip_neg : LipschitzWith 10 (fun p : ℝ × ℝ × ℝ ↦ -(nonFlatE2Field 1 p)) :=
        LipschitzWith.of_dist_le_mul fun p q ↦ by simpa [dist_neg_neg] using hlip1.dist_le_mul p q
      let f : ℝ → ℝ × ℝ × ℝ := fun τ ↦ X (-τ)
      let g : ℝ → ℝ × ℝ × ℝ := fun τ ↦ X₁ (-τ)
      have hf_deriv : ∀ τ, HasDerivAt f (-(nonFlatE2Field c (f τ))) τ := fun τ ↦ by
        have h := (hX_deriv (-τ)).scomp τ (hasDerivAt_neg τ)
        change HasDerivAt f _ τ at h; convert h using 1; simp [f]
      have hg_deriv : ∀ τ, HasDerivAt g (-(nonFlatE2Field 1 (g τ))) τ := fun τ ↦ by
        have h := (hX₁_deriv (-τ)).scomp τ (hasDerivAt_neg τ)
        change HasDerivAt g _ τ at h; convert h using 1; simp [g]
      have hgron := dist_le_of_approx_trajectories_ODE (v := fun _ p ↦ -(nonFlatE2Field 1 p))
        (δ := 0) (fun _ ↦ hlip_neg) (HasDerivAt.continuousOn fun τ _ ↦ hf_deriv τ)
        (fun τ _ ↦ (hf_deriv τ).hasDerivWithinAt)
        (fun τ _ ↦ by rw [dist_neg_neg]; exact dist_nonFlatE2Field_c_one_le hc1 (f τ))
        (HasDerivAt.continuousOn fun τ _ ↦ hg_deriv τ)
        (fun τ _ ↦ (hg_deriv τ).hasDerivWithinAt) (fun _ _ ↦ (dist_self _).le)
        (by simp [f, g, X, X₁, hx₀, hy₀, hθ₀, hx₁₀, hy₁₀, hθ₁₀]) (-t) ht_Icc
      rw [add_zero] at hgron
      have heq_neg : dist (X t) (X₁ t) = dist (f (-t)) (g (-t)) := by simp [f, g]
      rw [heq_neg]
      exact hgron.trans (gronwallBound_mono le_rfl hη_nonneg (by norm_num) (by linarith [ht_Icc.2]))
  have hlt : dist (x t, y t, θ t) (x₁ t, y₁ t, θ₁ t) < ε := hdist_le.trans_lt hφ_lt
  refine ⟨hlt, lt_of_le_of_lt (by rw [Prod.dist_eq, Real.dist_eq]; exact le_max_left _ _) hlt,
    lt_of_le_of_lt (by
      rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq]
      exact le_trans (le_max_left _ _) (le_max_right _ _)) hlt,
    lt_of_le_of_lt (by
      rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq]
      exact le_trans (le_max_right _ _) (le_max_right _ _)) hlt⟩

end ContinuousDependence

/-! ### Constant-angle solutions and asymptotic curvature decay (Proposition 8,
`main.tex:699–717`) -/

section Proposition8

/-- The `x`-axis curves `t \mapsto (x_0 + \cos(k\pi) t, 0, k\pi)` solve `(sistemau)` for any
`c`. -/
theorem isNonFlatE2MinimalAngle_xAxis (c x₀ : ℝ) (k : ℤ) :
    IsNonFlatE2MinimalAngle c (fun t ↦ x₀ + Real.cos (k * Real.pi) * t)
      (fun _ ↦ 0) (fun _ ↦ k * Real.pi) Set.univ := fun t _ ↦ by
  refine ⟨by simpa using ((hasDerivAt_id t).const_mul (Real.cos (k * Real.pi))).const_add x₀,
    by simp [Real.sin_int_mul_pi, hasDerivAt_const], ?_⟩
  have hzero : nonFlatE2ThetaRhs c (x₀ + Real.cos (k * Real.pi) * t) 0 (k * Real.pi) = 0 := by
    rw [nonFlatE2ThetaRhs_def]; simp [Real.sin_int_mul_pi]
  rw [hzero]; exact hasDerivAt_const t _

/-- The `y`-axis curves `t \mapsto (0, y_0 + \sin(\pi/2 + k\pi) t, \pi/2 + k\pi)` solve
`(sistemau)` for any `c`. -/
theorem isNonFlatE2MinimalAngle_yAxis (c y₀ : ℝ) (k : ℤ) :
    IsNonFlatE2MinimalAngle c (fun _ ↦ 0)
      (fun t ↦ y₀ + Real.sin (Real.pi / 2 + k * Real.pi) * t)
      (fun _ ↦ Real.pi / 2 + k * Real.pi) Set.univ := fun t _ ↦ by
  have hcos : Real.cos (Real.pi / 2 + k * Real.pi) = 0 := by
    rw [Real.cos_eq_zero_iff]; exact ⟨k, by ring⟩
  refine ⟨by simpa [hcos] using hasDerivAt_const t (0 : ℝ), ?_, ?_⟩
  · simpa using ((hasDerivAt_id t).const_mul (Real.sin (Real.pi / 2 + k * Real.pi))).const_add y₀
  · have hzero : nonFlatE2ThetaRhs c 0 (y₀ + Real.sin (Real.pi / 2 + k * Real.pi) * t)
        (Real.pi / 2 + k * Real.pi) = 0 := by rw [nonFlatE2ThetaRhs_def, hcos]; ring
    rw [hzero]; exact hasDerivAt_const t _

/-- Classification of constant-angle solutions (Proposition 8, item 1, `main.tex:701,
706–710`): if `c > 1` and `(x, y, \theta_0)` solves `(sistemau)` on a nontrivial preconnected
set `s`, then either `\theta_0 \in \pi\mathbb{Z}` and `y = 0` on `s` (`x`-axis), or
`\theta_0 \in \frac{\pi}{2} + \pi\mathbb{Z}` and `x = 0` on `s` (`y`-axis). -/
theorem constant_angle_classification_nonFlatE2 {c : ℝ} (hc : 1 < c) {x y : ℝ → ℝ} {θ₀ : ℝ}
    {s : Set ℝ} (hs : IsPreconnected s) (hsn : s.Nontrivial)
    (hsol : IsNonFlatE2MinimalAngle c x y (fun _ ↦ θ₀) s) :
    (∃ k : ℤ, θ₀ = k * Real.pi ∧ ∀ t ∈ s, y t = 0) ∨
      (∃ k : ℤ, θ₀ = Real.pi / 2 + k * Real.pi ∧ ∀ t ∈ s, x t = 0) := by
  have hline : ∀ t ∈ s, x t * Real.sin θ₀ - c ^ 2 * y t * Real.cos θ₀ = 0 := fun t ht ↦ by
    have hd := (hsol t ht).2.2.unique (hasDerivAt_const t θ₀)
    rw [nonFlatE2ThetaRhs_eq, div_eq_zero_iff] at hd
    have hden : c ^ 2 + x t ^ 2 + c ^ 4 * y t ^ 2 ≠ 0 := by positivity
    have hfac : Real.cos θ₀ ^ 2 + c ^ 2 * Real.sin θ₀ ^ 2 ≠ 0 :=
      (lt_of_lt_of_le zero_lt_one (one_le_cos_sq_add_sq_mul_sin_sq hc.le θ₀)).ne'
    exact (mul_eq_zero.mp (hd.resolve_right hden)).resolve_left hfac
  obtain ⟨t₁, ht₁, t₂, ht₂, hne⟩ := hsn
  set a := min t₁ t₂; set b := max t₁ t₂
  have hab : a < b := lt_of_le_of_ne min_le_max fun heq ↦ by
    rcases le_total t₁ t₂ with h | h
    · exact hne (by simpa [a, b, min_eq_left h, max_eq_right h] using heq)
    · exact hne (by simpa [a, b, min_eq_right h, max_eq_left h] using heq.symm)
  have ha_mem : a ∈ s := by rcases le_total t₁ t₂ with h | h <;> simp [a, h, ht₁, ht₂]
  have hb_mem : b ∈ s := by rcases le_total t₁ t₂ with h | h <;> simp [b, h, ht₁, ht₂]
  have hsub : Set.Icc a b ⊆ s := hs.ordConnected.out ha_mem hb_mem
  obtain ⟨ξ₁, _, hx_sl⟩ := exists_hasDerivAt_eq_slope x (fun _ ↦ Real.cos θ₀) hab
    (HasDerivAt.continuousOn fun τ hτ ↦ (hsol τ (hsub hτ)).1)
    fun τ hτ ↦ (hsol τ (hsub (Ioo_subset_Icc_self hτ))).1
  obtain ⟨ξ₂, _, hy_sl⟩ := exists_hasDerivAt_eq_slope y (fun _ ↦ Real.sin θ₀) hab
    (HasDerivAt.continuousOn fun τ hτ ↦ (hsol τ (hsub hτ)).2.1)
    fun τ hτ ↦ (hsol τ (hsub (Ioo_subset_Icc_self hτ))).2.1
  have hdx : x b - x a = Real.cos θ₀ * (b - a) := by
    have := (eq_div_iff (sub_ne_zero.mpr hab.ne')).mp hx_sl; linarith
  have hdy : y b - y a = Real.sin θ₀ * (b - a) := by
    have := (eq_div_iff (sub_ne_zero.mpr hab.ne')).mp hy_sl; linarith
  have hprod : (1 - c ^ 2) * Real.sin θ₀ * Real.cos θ₀ * (b - a) = 0 := by
    calc (1 - c ^ 2) * Real.sin θ₀ * Real.cos θ₀ * (b - a)
        = (Real.cos θ₀ * (b - a)) * Real.sin θ₀ -
            c ^ 2 * (Real.sin θ₀ * (b - a)) * Real.cos θ₀ := by ring
      _ = (x b - x a) * Real.sin θ₀ - c ^ 2 * (y b - y a) * Real.cos θ₀ := by rw [hdx, hdy]
      _ = (x b * Real.sin θ₀ - c ^ 2 * y b * Real.cos θ₀) -
            (x a * Real.sin θ₀ - c ^ 2 * y a * Real.cos θ₀) := by ring
      _ = 0 := by rw [hline b hb_mem, hline a ha_mem, sub_zero]
  have hcs : Real.sin θ₀ * Real.cos θ₀ = 0 := by
    have h1 := (mul_eq_zero.mp hprod).resolve_right (sub_ne_zero.mpr hab.ne')
    exact (mul_eq_zero.mp
      (by linarith : (1 - c ^ 2) * (Real.sin θ₀ * Real.cos θ₀) = 0)).resolve_left
      (by nlinarith)
  rcases mul_eq_zero.mp hcs with hsin | hcos
  · left; obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin
    refine ⟨k, hk.symm, fun t ht ↦ ?_⟩
    have hcos_ne : Real.cos θ₀ ≠ 0 := fun hc0 ↦ by
      have := Real.cos_sq_add_sin_sq θ₀; rw [hsin, hc0] at this; norm_num at this
    have ht_eq := hline t ht; rw [hsin, mul_zero, zero_sub, neg_eq_zero] at ht_eq
    exact (mul_eq_zero.mp ((mul_eq_zero.mp ht_eq).resolve_right hcos_ne)).resolve_left
      (by positivity)
  · right; obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.mp hcos
    refine ⟨k, by linarith, fun t ht ↦ ?_⟩
    have hsin_ne : Real.sin θ₀ ≠ 0 := fun hs0 ↦ by
      have := Real.cos_sq_add_sin_sq θ₀; rw [hcos, hs0] at this; norm_num at this
    have ht_eq := hline t ht; rw [hcos, mul_zero, sub_zero] at ht_eq
    exact (mul_eq_zero.mp ht_eq).resolve_right hsin_ne

private theorem isNonFlatE2MinimalAngle_time_reversal {c : ℝ} {x y θ : ℝ → ℝ}
    (hsol : IsNonFlatE2MinimalAngle c x y θ Set.univ) :
    IsNonFlatE2MinimalAngle c (fun t ↦ x (-t)) (fun t ↦ y (-t))
      (fun t ↦ θ (-t) + Real.pi) Set.univ := fun t _ ↦ by
  have h := hsol (-t) trivial
  refine ⟨?_, ?_, ?_⟩
  · have h1 := h.1.scomp t (hasDerivAt_neg t)
    change HasDerivAt (fun τ ↦ x (-τ)) _ t at h1; convert h1 using 1; rw [Real.cos_add_pi]; ring
  · have h1 := h.2.1.scomp t (hasDerivAt_neg t)
    change HasDerivAt (fun τ ↦ y (-τ)) _ t at h1; convert h1 using 1; rw [Real.sin_add_pi]; ring
  · have h1 := (h.2.2.scomp t (hasDerivAt_neg t)).add_const Real.pi
    change HasDerivAt (fun τ ↦ θ (-τ) + Real.pi) _ t at h1; convert h1 using 1
    rw [nonFlatE2ThetaRhs_eq, nonFlatE2ThetaRhs_eq, Real.cos_add_pi, Real.sin_add_pi]; ring

private theorem abs_sub_le_of_deriv_le_one {f f' : ℝ → ℝ}
    (hf : ∀ t, HasDerivAt f (f' t) t) (hbd : ∀ t, |f' t| ≤ 1) {a b : ℝ} (hab : a < b) :
    |f b - f a| ≤ b - a := by
  obtain ⟨ξ, _, hsl⟩ := exists_hasDerivAt_eq_slope f f' hab
    (HasDerivAt.continuousOn fun τ _ ↦ hf τ) fun τ _ ↦ hf τ
  have heq : f b - f a = f' ξ * (b - a) := by
    have := (eq_div_iff (sub_ne_zero.mpr hab.ne')).mp hsl; linarith
  rw [heq, abs_mul, abs_of_pos (sub_pos.mpr hab)]
  exact mul_le_of_le_one_left (sub_pos.mpr hab).le (hbd ξ)

private theorem nonFlatE2_radius_sq_tendsto_atTop {c : ℝ} (hc : 1 ≤ c) {x y θ : ℝ → ℝ}
    (hsol : IsNonFlatE2MinimalAngle c x y θ Set.univ) :
    Tendsto (fun t ↦ x t ^ 2 + y t ^ 2) atTop atTop := by
  let W : ℝ → ℝ := fun t ↦ x t * Real.cos (θ t) + c ^ 2 * y t * Real.sin (θ t)
  have hW_deriv : ∀ t : ℝ, HasDerivAt W
      ((Real.cos (θ t) ^ 2 + c ^ 2 * Real.sin (θ t) ^ 2) * (c ^ 2 + W t ^ 2) /
        (c ^ 2 + x t ^ 2 + c ^ 4 * y t ^ 2)) t := fun t ↦ by
    have h := hsol t trivial
    have hcos := (Real.hasDerivAt_cos (θ t)).comp t h.2.2
    have hsin := (Real.hasDerivAt_sin (θ t)).comp t h.2.2
    have hw := (h.1.mul hcos).add ((h.2.1.const_mul (c ^ 2)).mul hsin)
    change HasDerivAt W _ t at hw
    convert hw using 1
    have hden : c ^ 2 + x t ^ 2 + c ^ 4 * y t ^ 2 ≠ 0 := by positivity
    dsimp [W]; rw [nonFlatE2ThetaRhs_eq]; field_simp [hden]
    linear_combination (Real.cos (θ t) ^ 2 + c ^ 2 * Real.sin (θ t) ^ 2) *
      (x t ^ 2 + c ^ 4 * y t ^ 2) * Real.cos_sq_add_sin_sq (θ t)
  have hW_strictMono : StrictMono W := strictMono_of_deriv_pos fun t ↦ by
    rw [(hW_deriv t).deriv]
    have := one_le_cos_sq_add_sq_mul_sin_sq hc (θ t)
    have : 0 < c ^ 2 + W t ^ 2 := by positivity
    have : 0 < c ^ 2 + x t ^ 2 + c ^ 4 * y t ^ 2 := by positivity
    positivity
  by_contra hnt
  rw [tendsto_atTop_atTop] at hnt; push Not at hnt
  obtain ⟨M, hM⟩ := hnt
  set R : ℝ := Real.sqrt (max M 1) + 1
  have hR_pos : 0 < R := by positivity
  have hR_sq : M ≤ R ^ 2 := by
    have h0 : 0 ≤ max M 1 := le_trans zero_le_one (le_max_right M 1)
    have hsq : Real.sqrt (max M 1) ^ 2 = max M 1 := Real.sq_sqrt h0
    nlinarith [Real.sqrt_nonneg (max M 1), le_max_left M 1]
  have hbound_step : ∀ T : ℝ, ∃ t ≥ T, x t ^ 2 + y t ^ 2 ≤ R ^ 2 := fun T ↦ by
    obtain ⟨t, ht, hlt⟩ := hM T; exact ⟨t, ht, hlt.le.trans hR_sq⟩
  obtain ⟨t₀, _, ht₀_bd⟩ := hbound_step 0
  let t : ℕ → ℝ := Nat.rec t₀ fun _ prev ↦ Classical.choose (hbound_step (prev + 1))
  have ht_step : ∀ n : ℕ, t n + 1 ≤ t (n + 1) ∧ x (t n) ^ 2 + y (t n) ^ 2 ≤ R ^ 2 := fun n ↦ by
    induction n with
    | zero => exact ⟨(Classical.choose_spec (hbound_step (t 0 + 1))).1, ht₀_bd⟩
    | succ k _ => exact ⟨(Classical.choose_spec (hbound_step (t (k + 1) + 1))).1,
        (Classical.choose_spec (hbound_step (t k + 1))).2⟩
  set D : ℝ := c ^ 2 + (1 + c ^ 4) * (R + 1) ^ 2
  set δ : ℝ := c ^ 2 / D
  have hD_pos : 0 < D := by positivity
  have hδ_pos : 0 < δ := by positivity
  have hW_grow : ∀ n : ℕ, W (t 0) + (n : ℝ) * δ ≤ W (t n) := fun n ↦ by
    induction n with
    | zero => simp
    | succ k ih =>
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope W
        (fun τ ↦ (Real.cos (θ τ) ^ 2 + c ^ 2 * Real.sin (θ τ) ^ 2) * (c ^ 2 + W τ ^ 2) /
          (c ^ 2 + x τ ^ 2 + c ^ 4 * y τ ^ 2))
        (by linarith : t k < t k + 1) (HasDerivAt.continuousOn fun τ _ ↦ hW_deriv τ)
        fun τ _ ↦ hW_deriv τ
      have hx_bd : |x ξ| ≤ R + 1 := by
        have hsub := abs_sub_le_of_deriv_le_one (fun τ ↦ (hsol τ trivial).1)
          (fun τ ↦ Real.abs_cos_le_one (θ τ)) hξ.1
        have hxk : |x (t k)| ≤ R := by
          nlinarith [(ht_step k).2, sq_nonneg (y (t k)), sq_abs (x (t k))]
        linarith [abs_sub_abs_le_abs_sub (x ξ) (x (t k)), hξ.2]
      have hy_bd : |y ξ| ≤ R + 1 := by
        have hsub := abs_sub_le_of_deriv_le_one (fun τ ↦ (hsol τ trivial).2.1)
          (fun τ ↦ Real.abs_sin_le_one (θ τ)) hξ.1
        have hyk : |y (t k)| ≤ R := by
          nlinarith [(ht_step k).2, sq_nonneg (x (t k)), sq_abs (y (t k))]
        linarith [abs_sub_abs_le_abs_sub (y ξ) (y (t k)), hξ.2]
      have hden_le : c ^ 2 + x ξ ^ 2 + c ^ 4 * y ξ ^ 2 ≤ D := by
        have : x ξ ^ 2 ≤ (R + 1) ^ 2 := by rw [← sq_abs]; gcongr
        have : y ξ ^ 2 ≤ (R + 1) ^ 2 := by rw [← sq_abs]; gcongr
        dsimp [D]; nlinarith [pow_nonneg (by linarith : 0 ≤ c) 4]
      have hW'_ge : δ ≤ (Real.cos (θ ξ) ^ 2 + c ^ 2 * Real.sin (θ ξ) ^ 2) * (c ^ 2 + W ξ ^ 2) /
          (c ^ 2 + x ξ ^ 2 + c ^ 4 * y ξ ^ 2) := by
        have h1 := one_le_cos_sq_add_sq_mul_sin_sq hc (θ ξ)
        have h2 : c ^ 2 ≤ c ^ 2 + W ξ ^ 2 := by linarith [sq_nonneg (W ξ)]
        exact (div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le).trans
          (div_le_div_of_nonneg_right (by nlinarith) (by positivity))
      have hW_step : W (t k) + δ ≤ W (t k + 1) := by
        have : (W (t k + 1) - W (t k)) / ((t k + 1) - t k) ≥ δ := hslope.symm ▸ hW'_ge
        rw [add_sub_cancel_left, div_one] at this; linarith
      have hmono := hW_strictMono.monotone (ht_step k).1
      push_cast; linarith
  have hW_upper : ∀ n : ℕ, W (t n) ≤ 1 + (1 + c ^ 4) * R ^ 2 := fun n ↦ by
    have hid : W (t n) ^ 2 +
        (x (t n) * Real.sin (θ (t n)) - c ^ 2 * y (t n) * Real.cos (θ (t n))) ^ 2 =
        x (t n) ^ 2 + c ^ 4 * y (t n) ^ 2 := by
      dsimp [W]
      linear_combination (x (t n) ^ 2 + c ^ 4 * y (t n) ^ 2) * Real.cos_sq_add_sin_sq (θ (t n))
    have hxy := (ht_step n).2
    have : x (t n) ^ 2 ≤ R ^ 2 := by linarith [sq_nonneg (y (t n))]
    have : y (t n) ^ 2 ≤ R ^ 2 := by linarith [sq_nonneg (x (t n))]
    have hsq : W (t n) ^ 2 ≤ (1 + c ^ 4) * R ^ 2 := by
      nlinarith [sq_nonneg (x (t n) * Real.sin (θ (t n)) - c ^ 2 * y (t n) * Real.cos (θ (t n))),
        pow_nonneg (by linarith : 0 ≤ c) 4]
    nlinarith [sq_nonneg (W (t n) - 1 / 2)]
  obtain ⟨n, hn⟩ := exists_nat_gt ((1 + (1 + c ^ 4) * R ^ 2 - W (t 0)) / δ)
  have h1 : 1 + (1 + c ^ 4) * R ^ 2 < W (t 0) + (n : ℝ) * δ := by
    have := (div_lt_iff₀ hδ_pos).mp hn; linarith
  linarith [hW_grow n, hW_upper n]

/-- Proposition 8, item 2 (`main.tex:702, 712–717`): for any `c \ge 1` and any global
solution `(x, y, \theta)` of `(sistemau)`,
(a) `|\theta'(t)| \le c / 2` for all `t \in \mathbb{R}`,
(b) `x(t)^2 + y(t)^2 \to +\infty` as `t \to \pm\infty`, and
(c) `\theta'(t) \to 0` as `t \to \pm\infty`. -/
theorem nonFlatE2_tendsto_curvature_zero {c : ℝ} (hc : 1 ≤ c) {x y θ : ℝ → ℝ}
    (hsol : IsNonFlatE2MinimalAngle c x y θ Set.univ) :
    (∀ t, |deriv θ t| ≤ c / 2) ∧
      (Tendsto (fun t ↦ x t ^ 2 + y t ^ 2) atTop atTop ∧
        Tendsto (fun t ↦ x t ^ 2 + y t ^ 2) atBot atTop) ∧
      (Tendsto (deriv θ) atTop (𝓝 0) ∧ Tendsto (deriv θ) atBot (𝓝 0)) := by
  have hbd : ∀ t, |deriv θ t| ≤ c / 2 := fun t ↦ by
    rw [(hsol t trivial).2.2.deriv]; exact abs_nonFlatE2ThetaRhs_le hc (x t) (y t) (θ t)
  have htop := nonFlatE2_radius_sq_tendsto_atTop hc hsol
  have hbot : Tendsto (fun t ↦ x t ^ 2 + y t ^ 2) atBot atTop := by
    have hrev := nonFlatE2_radius_sq_tendsto_atTop hc (isNonFlatE2MinimalAngle_time_reversal hsol)
    simpa [Function.comp_def] using hrev.comp tendsto_neg_atBot_atTop
  have hderiv_sq_le : ∀ t, 0 < x t ^ 2 + y t ^ 2 →
      deriv θ t ^ 2 ≤ c ^ 4 / (x t ^ 2 + y t ^ 2) := fun t hpos ↦ by
    rw [(hsol t trivial).2.2.deriv]
    have hc2 : 1 ≤ c ^ 2 := by nlinarith
    have hc4 : 1 ≤ c ^ 4 := by nlinarith
    have hu_pos : 0 < x t ^ 2 + c ^ 4 * y t ^ 2 := by nlinarith [sq_nonneg (y t)]
    have hsq : nonFlatE2ThetaRhs c (x t) (y t) (θ t) ^ 2 ≤
        c ^ 4 * (x t ^ 2 + c ^ 4 * y t ^ 2) / (c ^ 2 + x t ^ 2 + c ^ 4 * y t ^ 2) ^ 2 := by
      have h1 := pow_le_pow_left₀ (abs_nonneg _)
        (abs_nonFlatE2ThetaRhs_le_sqrt hc (x t) (y t) (θ t)) 2
      rw [sq_abs, mul_pow, div_pow, Real.sq_sqrt hu_pos.le,
        show (c ^ 2) ^ 2 = c ^ 4 by ring] at h1
      simpa only [← mul_div_assoc] using h1
    refine hsq.trans ?_
    rw [div_le_div_iff₀ (by positivity) hpos]
    have hxy : x t ^ 2 + y t ^ 2 ≤ x t ^ 2 + c ^ 4 * y t ^ 2 := by nlinarith [sq_nonneg (y t)]
    have hden_ge : x t ^ 2 + c ^ 4 * y t ^ 2 ≤ c ^ 2 + x t ^ 2 + c ^ 4 * y t ^ 2 := by
      linarith [sq_nonneg c]
    have hmul : (x t ^ 2 + c ^ 4 * y t ^ 2) * (x t ^ 2 + y t ^ 2) ≤
        (c ^ 2 + x t ^ 2 + c ^ 4 * y t ^ 2) ^ 2 := by nlinarith [sq_nonneg (x t), sq_nonneg (y t)]
    have := mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ c ^ 4)
    linarith
  have htend : ∀ {l : Filter ℝ}, Tendsto (fun t ↦ x t ^ 2 + y t ^ 2) l atTop →
      Tendsto (deriv θ) l (𝓝 0) := fun {l} hl ↦ by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [(tendsto_atTop.mp hl) (c ^ 4 / ε ^ 2 + 1)] with t hbig
    have hc4_div : 0 ≤ c ^ 4 / ε ^ 2 := by positivity
    have hpos : 0 < x t ^ 2 + y t ^ 2 := by linarith
    have hsq : deriv θ t ^ 2 < ε ^ 2 := (hderiv_sq_le t hpos).trans_lt <| by
      rw [div_lt_iff₀ hpos, mul_comm]
      exact (div_lt_iff₀ (sq_pos_of_pos hε)).mp (by linarith)
    rw [Real.dist_eq, sub_zero]
    exact abs_lt.mpr (abs_lt_of_sq_lt_sq' hsq hε.le)
  exact ⟨hbd, ⟨htop, hbot⟩, htend htop, htend hbot⟩

end Proposition8

end Papers.arxiv_2307_14716
