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

public import Papers.arxiv_2307_14716.E2Minimal
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.Geometry.Euclidean.Projection

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Type II Minimal Curves in Flat `\widetilde{E}(2)` (Theorem 6, Part 6)

This module completes Section 6.2 (`\label{sub62}`, Theorem 6 `\label{lema5}`, Part 6, lines
578–667) of David Moya, *Vertically invariant minimal surfaces in unimodular semidirect products*
(`arXiv:2307.14716v1`), analyzing Type II generating curves `\gamma` (`\gamma(t) \ne 0` for all
`t \in \mathbb{R}`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2307_14716.flatE2SupportFunction`: the support function
  `\xi(t) = \langle \gamma(t), J\gamma'(t)\rangle = -(1 + \|\gamma(t)\|^2)\kappa(t)`.
* `Papers.arxiv_2307_14716.flatE2NormalLine`: the normal affine line `r` to `\gamma` at `t_0`.
* `Papers.arxiv_2307_14716.flatE2TypeIIProfile`: explicit closed-form representation in the
  orthonormal frame `(\gamma'(t_0), J\gamma'(t_0))` via `s(t) = (t - t_0)/(1 + y_0^2)` and
  `\varphi(t) = -y_0 \mathrm{arsinh}(s(t))`.
* `Papers.arxiv_2307_14716.flatE2MinimalCurve_unique_deriv_curvature_zero`: existence and
  uniqueness of `t_0 \in \mathbb{R}` with `\kappa'(t_0) = 0`.
* `Papers.arxiv_2307_14716.flatE2MinimalCurve_norm_unique_critical_global_min`: unique critical
  point and strict global minimum of `t \mapsto \|\gamma(t)\|` at `t_0`.
* `Papers.arxiv_2307_14716.flatE2MinimalCurve_reflection_symmetry`: invariance of `\gamma`
  under reflection across `flatE2NormalLine γ t₀`.
* `Papers.arxiv_2307_14716.flatE2MinimalCurve_supportFunction_unique_critical`: unique critical
  point and global extremum of `\xi` at `t_0`.
* `Papers.arxiv_2307_14716.flatE2MinimalCurve_selfIntersections`: all self-intersections lie on
  `flatE2NormalLine γ t₀` at opposite parameters centered at `t_0`, infinitely many genuine
  self-intersections exist, and the intersection angle with `flatE2NormalLine γ t₀` is `\pi / 2`
  iff `t = t_0`.
* `Papers.arxiv_2307_14716.flatE2MinimalCurve_typeII_theorem6_part6` and
  `Papers.arxiv_2307_14716.exists_typeII_flatE2MinimalCurve`: combined Theorem 6 Part 6 and
  explicit non-vacuity witness.

## Source correspondence

* `main.tex` (`arXiv:2307.14716v1`), Subsection 6.2, eq. `(se4)`, Theorem 6 item 6 (lines
  578–585), and proof
  lines 617–667.
-/

public section

namespace Papers.arxiv_2307_14716

open Filter Topology
open scoped Real InnerProductSpace EuclideanSpace

noncomputable section

/-! ### Private Euclidean and calculus helpers -/

section Helpers

private lemma e2_inner_eq (u v : E2) : inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, mul_comm]

private lemma inner_rot90_rot90_local (u v : E2) :
    inner ℝ (EuclideanGeometry.rot90 u) (EuclideanGeometry.rot90 v) = inner ℝ u v := by
  simp only [e2_inner_eq, EuclideanGeometry.rot90_apply_zero, EuclideanGeometry.rot90_apply_one]
  ring

private lemma inner_rot90_skew (u v : E2) :
    inner ℝ u (EuclideanGeometry.rot90 v) = -inner ℝ (EuclideanGeometry.rot90 u) v := by
  simp only [e2_inner_eq, EuclideanGeometry.rot90_apply_zero, EuclideanGeometry.rot90_apply_one]
  ring

private lemma orthonorm_basis_inner {v₀ : E2} (hv₀ : ‖v₀‖ = 1) (a₁ b₁ a₂ b₂ : ℝ) :
    inner ℝ (a₁ • v₀ + b₁ • EuclideanGeometry.rot90 v₀)
      (a₂ • v₀ + b₂ • EuclideanGeometry.rot90 v₀) = a₁ * a₂ + b₁ * b₂ := by
  have hvv : inner ℝ v₀ v₀ = 1 := by rw [real_inner_self_eq_norm_sq, hv₀, one_pow]
  have hnn : inner ℝ (EuclideanGeometry.rot90 v₀) (EuclideanGeometry.rot90 v₀) = 1 := by
    rw [inner_rot90_rot90_local, hvv]
  have hvn : inner ℝ v₀ (EuclideanGeometry.rot90 v₀) = 0 :=
    EuclideanGeometry.inner_self_rot90 v₀
  have hnv : inner ℝ (EuclideanGeometry.rot90 v₀) v₀ = 0 :=
    EuclideanGeometry.inner_rot90_self v₀
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    hvv, hnn, hvn, hnv]
  ring

private lemma orthonorm_basis_norm_sq {v₀ : E2} (hv₀ : ‖v₀‖ = 1) (a b : ℝ) :
    ‖a • v₀ + b • EuclideanGeometry.rot90 v₀‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, orthonorm_basis_inner hv₀]; ring

private lemma orthonorm_basis_coords_unique {v₀ : E2} (hv₀ : ‖v₀‖ = 1) {a₁ b₁ a₂ b₂ : ℝ}
    (heq : a₁ • v₀ + b₁ • EuclideanGeometry.rot90 v₀ =
      a₂ • v₀ + b₂ • EuclideanGeometry.rot90 v₀) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have ha := congrArg (fun x ↦ inner ℝ x v₀) heq
  have hb := congrArg (fun x ↦ inner ℝ x (EuclideanGeometry.rot90 v₀)) heq
  have hvv : inner ℝ v₀ v₀ = 1 := by rw [real_inner_self_eq_norm_sq, hv₀, one_pow]
  have hnn : inner ℝ (EuclideanGeometry.rot90 v₀) (EuclideanGeometry.rot90 v₀) = 1 := by
    rw [inner_rot90_rot90_local, hvv]
  have hvn : inner ℝ v₀ (EuclideanGeometry.rot90 v₀) = 0 :=
    EuclideanGeometry.inner_self_rot90 v₀
  have hnv : inner ℝ (EuclideanGeometry.rot90 v₀) v₀ = 0 :=
    EuclideanGeometry.inner_rot90_self v₀
  simp only [inner_add_left, real_inner_smul_left, hvv, hnn, hvn, hnv] at ha hb
  exact ⟨by linarith, by linarith⟩

private lemma orthonorm_basis_rot90 {v₀ : E2} (a b : ℝ) :
    EuclideanGeometry.rot90 (a • v₀ + b • EuclideanGeometry.rot90 v₀) =
      (-b) • v₀ + a • EuclideanGeometry.rot90 v₀ := by
  rw [EuclideanGeometry.rot90_add, EuclideanGeometry.rot90_smul, EuclideanGeometry.rot90_smul,
    EuclideanGeometry.rot90_rot90, smul_neg, neg_smul, add_comm]

private lemma angle_eq_pi_div_two_iff {u v : E2} (hu : u ≠ 0) (hv : v ≠ 0) :
    InnerProductGeometry.angle u v = Real.pi / 2 ↔ inner ℝ u v = 0 := by
  have hcos := InnerProductGeometry.cos_angle u v
  have hden : ‖u‖ * ‖v‖ ≠ 0 := mul_ne_zero (norm_ne_zero_iff.mpr hu) (norm_ne_zero_iff.mpr hv)
  have hmem : InnerProductGeometry.angle u v ∈ Set.Icc 0 Real.pi :=
    ⟨InnerProductGeometry.angle_nonneg u v, InnerProductGeometry.angle_le_pi u v⟩
  have hpi2 : Real.pi / 2 ∈ Set.Icc 0 Real.pi := ⟨by positivity, by linarith [Real.pi_pos]⟩
  constructor
  · intro h
    rw [h, Real.cos_pi_div_two, eq_comm, div_eq_zero_iff] at hcos
    exact hcos.resolve_right hden
  · intro h
    rw [h, zero_div] at hcos
    exact Real.injOn_cos hmem hpi2 (by rw [hcos, Real.cos_pi_div_two])

private lemma half_le_sinh_of_nonneg {u : ℝ} (hu : 0 ≤ u) : u / 2 ≤ Real.sinh u := by
  rw [Real.sinh_eq]
  have h1 : u + 1 ≤ Real.exp u := Real.add_one_le_exp u
  have h2 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu)
  linarith

end Helpers

/-! ### Support function, normal line, and reflection properties -/

section SupportAndNormalLine

/-- Support function `\xi(t) = \langle \gamma(t), J\gamma'(t)\rangle` (`main.tex:564`). -/
def flatE2SupportFunction (γ : ℝ → E2) (t : ℝ) : ℝ :=
  inner ℝ (γ t) (EuclideanGeometry.rot90 (deriv γ t))

theorem flatE2SupportFunction_def (γ : ℝ → E2) (t : ℝ) :
    flatE2SupportFunction γ t = inner ℝ (γ t) (EuclideanGeometry.rot90 (deriv γ t)) := by
  unfold flatE2SupportFunction; rfl

/-- Equation `(se4)` relating the support function and signed curvature:
`\xi(t) = -(1 + \|\gamma(t)\|^2)\kappa(t)`. -/
theorem flatE2SupportFunction_eq_neg_mul_curvature {γ : ℝ → E2}
    (hγ : IsFlatE2MinimalCurve γ) (t : ℝ) :
    flatE2SupportFunction γ t =
      -(1 + ‖γ t‖ ^ 2) * EuclideanGeometry.planarSignedCurvature γ t := by
  rw [flatE2SupportFunction_def, planarSignedCurvature_of_isFlatE2MinimalCurve hγ t,
    inner_rot90_skew]
  have hpos : 1 + ‖γ t‖ ^ 2 ≠ 0 := by positivity
  field_simp [hpos]

/-- Derivative of the support function:
`\xi'(t) = -\kappa(t)\langle \gamma(t), \gamma'(t)\rangle` (`main.tex:651`). -/
theorem hasDerivAt_flatE2SupportFunction {γ : ℝ → E2} (hγ : IsFlatE2MinimalCurve γ) (t : ℝ) :
    HasDerivAt (flatE2SupportFunction γ)
      (-EuclideanGeometry.planarSignedCurvature γ t * inner ℝ (γ t) (deriv γ t)) t := by
  have hrot : HasDerivAt (fun s ↦ EuclideanGeometry.rot90 (deriv γ s))
      (-((inner ℝ (EuclideanGeometry.rot90 (γ t)) (deriv γ t) / (1 + ‖γ t‖ ^ 2)) •
        deriv γ t)) t := by
    simpa [Function.comp_def, EuclideanGeometry.rot90CLM_apply] using
      EuclideanGeometry.rot90CLM.hasFDerivAt.comp_hasDerivAt t
        ((isFlatE2MinimalCurve_iff γ).mp hγ t).2.2
  have hi := HasDerivAt.inner (𝕜 := ℝ) ((isFlatE2MinimalCurve_iff γ).mp hγ t).1 hrot
  change HasDerivAt (flatE2SupportFunction γ) _ t at hi
  convert hi using 1
  rw [EuclideanGeometry.inner_self_rot90, add_zero, inner_neg_right, real_inner_smul_right,
    planarSignedCurvature_of_isFlatE2MinimalCurve hγ t]
  ring

/-- Identity `\xi'(t) = (1 + \|\gamma(t)\|^2)\kappa'(t)` (`main.tex:651–652`). -/
theorem deriv_flatE2SupportFunction_eq {γ : ℝ → E2} (hγ : IsFlatE2MinimalCurve γ) (t : ℝ) :
    deriv (flatE2SupportFunction γ) t =
      (1 + ‖γ t‖ ^ 2) * deriv (EuclideanGeometry.planarSignedCurvature γ) t := by
  rw [(hasDerivAt_flatE2SupportFunction hγ t).deriv]
  linarith [flatE2MinimalCurve_curvature_ode hγ t]

/-- Normal affine line `r` to `\gamma` at parameter `t_0` (`main.tex:582–585`), passing through
`\gamma(t_0)` with direction spanned by `J\gamma'(t_0)`. -/
def flatE2NormalLine (γ : ℝ → E2) (t₀ : ℝ) : AffineSubspace ℝ E2 :=
  AffineSubspace.mk' (γ t₀) (ℝ ∙ EuclideanGeometry.rot90 (deriv γ t₀))

theorem flatE2NormalLine_def (γ : ℝ → E2) (t₀ : ℝ) :
    flatE2NormalLine γ t₀ =
      AffineSubspace.mk' (γ t₀) (ℝ ∙ EuclideanGeometry.rot90 (deriv γ t₀)) := by
  unfold flatE2NormalLine; rfl

theorem self_mem_flatE2NormalLine (γ : ℝ → E2) (t₀ : ℝ) :
    γ t₀ ∈ flatE2NormalLine γ t₀ := by
  rw [flatE2NormalLine_def]
  exact AffineSubspace.self_mem_mk' _ _

/-- Membership characterization for `flatE2NormalLine γ t₀` when `\|\gamma'(t_0)\| = 1`:
`q \in r` iff `\langle q - \gamma(t_0), \gamma'(t_0)\rangle = 0`. -/
theorem mem_flatE2NormalLine_iff {γ : ℝ → E2} {t₀ : ℝ} {q : E2} (hv : ‖deriv γ t₀‖ = 1) :
    q ∈ flatE2NormalLine γ t₀ ↔ inner ℝ (q - γ t₀) (deriv γ t₀) = 0 := by
  rw [flatE2NormalLine_def, AffineSubspace.mem_mk', vsub_eq_sub, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, hc⟩
    rw [← hc, real_inner_smul_left, EuclideanGeometry.inner_rot90_self, mul_zero]
  · intro horth
    refine ⟨inner ℝ (q - γ t₀) (EuclideanGeometry.rot90 (deriv γ t₀)), ?_⟩
    have hdec := EuclideanGeometry.eq_inner_smul_add_rot90_of_norm_eq_one hv (q - γ t₀)
    rw [horth, zero_smul, zero_add] at hdec
    exact hdec.symm

/-- Explicit reflection formula across `flatE2NormalLine γ t₀` in the orthonormal frame
`(v_0, n_0) = (\gamma'(t_0), J\gamma'(t_0))` when `\langle \gamma(t_0), \gamma'(t_0)\rangle = 0`.
-/
theorem reflection_flatE2NormalLine_apply {γ : ℝ → E2} {t₀ : ℝ}
    (hv : ‖deriv γ t₀‖ = 1) (horth : inner ℝ (γ t₀) (deriv γ t₀) = 0) (a b : ℝ) :
    have : Nonempty (flatE2NormalLine γ t₀) := ⟨γ t₀, self_mem_flatE2NormalLine γ t₀⟩;
    EuclideanGeometry.reflection (flatE2NormalLine γ t₀)
        (a • deriv γ t₀ + b • EuclideanGeometry.rot90 (deriv γ t₀)) =
      (-a) • deriv γ t₀ + b • EuclideanGeometry.rot90 (deriv γ t₀) := by
  let v₀ : E2 := deriv γ t₀
  let n₀ : E2 := EuclideanGeometry.rot90 v₀
  let r := flatE2NormalLine γ t₀
  have : Nonempty r := ⟨γ t₀, self_mem_flatE2NormalLine γ t₀⟩
  have hmem : γ t₀ ∈ r := self_mem_flatE2NormalLine γ t₀
  have hdir : r.direction = ℝ ∙ n₀ := by
    dsimp only [r]
    rw [flatE2NormalLine_def, AffineSubspace.direction_mk']
  have hγt₀ : γ t₀ = inner ℝ (γ t₀) n₀ • n₀ := by
    have hdec := EuclideanGeometry.eq_inner_smul_add_rot90_of_norm_eq_one hv (γ t₀)
    rw [horth, zero_smul, zero_add] at hdec
    exact hdec
  set y₀ : ℝ := inner ℝ (γ t₀) n₀
  dsimp only
  rw [EuclideanGeometry.reflection_apply_of_mem r _ hmem, vsub_eq_sub, vadd_eq_add]
  have hsub : a • v₀ + b • n₀ - γ t₀ = a • v₀ + (b - y₀) • n₀ := by
    rw [hγt₀]; module
  have horth_mem : a • v₀ ∈ r.directionᗮ := by
    rw [hdir, Submodule.mem_orthogonal_singleton_iff_inner_right, real_inner_smul_right,
      EuclideanGeometry.inner_rot90_self, mul_zero]
  have htan_mem : (b - y₀) • n₀ ∈ r.direction := by
    rw [hdir]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  rw [hsub, map_add, Submodule.reflection_mem_subspace_orthogonalComplement_eq_neg horth_mem,
    Submodule.reflection_mem_subspace_eq_self htan_mem, hγt₀]
  module

end SupportAndNormalLine

/-! ### Exact closed-form Type II parametrization -/

section ClosedFormRepresentation

/-- Scaled parameter `s(t) = \frac{t - t_0}{1 + y_0^2}` of a Type II curve. -/
def flatE2TypeIIParam (t₀ y₀ t : ℝ) : ℝ :=
  (t - t₀) / (1 + y₀ ^ 2)

theorem flatE2TypeIIParam_def (t₀ y₀ t : ℝ) :
    flatE2TypeIIParam t₀ y₀ t = (t - t₀) / (1 + y₀ ^ 2) := by
  unfold flatE2TypeIIParam; rfl

@[simp] theorem flatE2TypeIIParam_self (t₀ y₀ : ℝ) :
    flatE2TypeIIParam t₀ y₀ t₀ = 0 := by
  simp [flatE2TypeIIParam]

/-- Turning angle `\varphi(t) = -y_0 \mathrm{arsinh}(s(t))` of a Type II curve. -/
def flatE2TypeIIAngle (t₀ y₀ t : ℝ) : ℝ :=
  -y₀ * Real.arsinh (flatE2TypeIIParam t₀ y₀ t)

theorem flatE2TypeIIAngle_def (t₀ y₀ t : ℝ) :
    flatE2TypeIIAngle t₀ y₀ t = -y₀ * Real.arsinh (flatE2TypeIIParam t₀ y₀ t) := by
  unfold flatE2TypeIIAngle; rfl

@[simp] theorem flatE2TypeIIAngle_self (t₀ y₀ : ℝ) :
    flatE2TypeIIAngle t₀ y₀ t₀ = 0 := by
  simp [flatE2TypeIIAngle]

/-- Orthonormal-frame tangential coordinate `h(t)` of a Type II curve. -/
def flatE2TypeIIHoriz (t₀ y₀ t : ℝ) : ℝ :=
  let s := flatE2TypeIIParam t₀ y₀ t
  let φ := flatE2TypeIIAngle t₀ y₀ t
  s * Real.cos φ - y₀ * Real.sqrt (1 + s ^ 2) * Real.sin φ

theorem flatE2TypeIIHoriz_def (t₀ y₀ t : ℝ) :
    flatE2TypeIIHoriz t₀ y₀ t =
      flatE2TypeIIParam t₀ y₀ t * Real.cos (flatE2TypeIIAngle t₀ y₀ t) -
        y₀ * Real.sqrt (1 + flatE2TypeIIParam t₀ y₀ t ^ 2) *
          Real.sin (flatE2TypeIIAngle t₀ y₀ t) := by
  unfold flatE2TypeIIHoriz; rfl

/-- Orthonormal-frame normal coordinate `w(t)` of a Type II curve. -/
def flatE2TypeIIVert (t₀ y₀ t : ℝ) : ℝ :=
  let s := flatE2TypeIIParam t₀ y₀ t
  let φ := flatE2TypeIIAngle t₀ y₀ t
  y₀ * Real.sqrt (1 + s ^ 2) * Real.cos φ + s * Real.sin φ

theorem flatE2TypeIIVert_def (t₀ y₀ t : ℝ) :
    flatE2TypeIIVert t₀ y₀ t =
      y₀ * Real.sqrt (1 + flatE2TypeIIParam t₀ y₀ t ^ 2) *
          Real.cos (flatE2TypeIIAngle t₀ y₀ t) +
        flatE2TypeIIParam t₀ y₀ t * Real.sin (flatE2TypeIIAngle t₀ y₀ t) := by
  unfold flatE2TypeIIVert; rfl

/-- Explicit closed-form profile `\mu(t) = h(t) v_0 + w(t) n_0` in the orthonormal frame
`(v_0, n_0)`. -/
def flatE2TypeIIProfile (t₀ y₀ : ℝ) (v₀ n₀ : E2) (t : ℝ) : E2 :=
  flatE2TypeIIHoriz t₀ y₀ t • v₀ + flatE2TypeIIVert t₀ y₀ t • n₀

theorem flatE2TypeIIProfile_def (t₀ y₀ : ℝ) (v₀ n₀ : E2) (t : ℝ) :
    flatE2TypeIIProfile t₀ y₀ v₀ n₀ t =
      flatE2TypeIIHoriz t₀ y₀ t • v₀ + flatE2TypeIIVert t₀ y₀ t • n₀ := by
  unfold flatE2TypeIIProfile; rfl

private lemma hasDerivAt_flatE2TypeIIParam (t₀ y₀ t : ℝ) :
    HasDerivAt (flatE2TypeIIParam t₀ y₀) (1 / (1 + y₀ ^ 2)) t := by
  have h1 := ((hasDerivAt_id t).sub_const t₀).div_const (1 + y₀ ^ 2)
  change HasDerivAt (flatE2TypeIIParam t₀ y₀) (1 / (1 + y₀ ^ 2)) t at h1
  exact h1

private lemma hasDerivAt_flatE2TypeIIAngle (t₀ y₀ t : ℝ) :
    HasDerivAt (flatE2TypeIIAngle t₀ y₀)
      (-y₀ / ((1 + y₀ ^ 2) * Real.sqrt (1 + flatE2TypeIIParam t₀ y₀ t ^ 2))) t := by
  set s := flatE2TypeIIParam t₀ y₀
  have h1 := (Real.hasDerivAt_arsinh (s t)).comp t (hasDerivAt_flatE2TypeIIParam t₀ y₀ t)
  have h2 := h1.const_mul (-y₀)
  change HasDerivAt (flatE2TypeIIAngle t₀ y₀) _ t at h2
  convert h2 using 1
  have hr : 0 < Real.sqrt (1 + s t ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hy : 1 + y₀ ^ 2 ≠ 0 := by positivity
  field_simp [hr.ne', hy]

private lemma hasDerivAt_flatE2TypeIIHoriz (t₀ y₀ t : ℝ) :
    HasDerivAt (flatE2TypeIIHoriz t₀ y₀) (Real.cos (flatE2TypeIIAngle t₀ y₀ t)) t := by
  set s := flatE2TypeIIParam t₀ y₀
  set φ := flatE2TypeIIAngle t₀ y₀
  have hs := hasDerivAt_flatE2TypeIIParam t₀ y₀ t
  have hφ := hasDerivAt_flatE2TypeIIAngle t₀ y₀ t
  have hcos := (Real.hasDerivAt_cos (φ t)).comp t hφ
  have hsin := (Real.hasDerivAt_sin (φ t)).comp t hφ
  have hrad : HasDerivAt (fun r ↦ Real.sqrt (1 + s r ^ 2))
      ((2 * s t * (1 / (1 + y₀ ^ 2))) / (2 * Real.sqrt (1 + s t ^ 2))) t := by
    have hinner : HasDerivAt (fun r ↦ 1 + s r ^ 2) (2 * s t * (1 / (1 + y₀ ^ 2))) t := by
      simpa [mul_assoc] using ((hs.pow 2).const_add 1)
    exact hinner.sqrt (by positivity : 1 + s t ^ 2 ≠ 0)
  have ht1 := hs.mul hcos
  have ht2 := (hrad.const_mul y₀).mul hsin
  have hsub := ht1.sub ht2
  change HasDerivAt (flatE2TypeIIHoriz t₀ y₀) _ t at hsub
  convert hsub using 1
  dsimp only [Function.comp_apply, s, φ]
  have hr : 0 < Real.sqrt (1 + flatE2TypeIIParam t₀ y₀ t ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hy : 1 + y₀ ^ 2 ≠ 0 := by positivity
  field_simp [hr.ne', hy]
  ring

private lemma hasDerivAt_flatE2TypeIIVert (t₀ y₀ t : ℝ) :
    HasDerivAt (flatE2TypeIIVert t₀ y₀) (Real.sin (flatE2TypeIIAngle t₀ y₀ t)) t := by
  set s := flatE2TypeIIParam t₀ y₀
  set φ := flatE2TypeIIAngle t₀ y₀
  have hs := hasDerivAt_flatE2TypeIIParam t₀ y₀ t
  have hφ := hasDerivAt_flatE2TypeIIAngle t₀ y₀ t
  have hcos := (Real.hasDerivAt_cos (φ t)).comp t hφ
  have hsin := (Real.hasDerivAt_sin (φ t)).comp t hφ
  have hrad : HasDerivAt (fun r ↦ Real.sqrt (1 + s r ^ 2))
      ((2 * s t * (1 / (1 + y₀ ^ 2))) / (2 * Real.sqrt (1 + s t ^ 2))) t := by
    have hinner : HasDerivAt (fun r ↦ 1 + s r ^ 2) (2 * s t * (1 / (1 + y₀ ^ 2))) t := by
      simpa [mul_assoc] using ((hs.pow 2).const_add 1)
    exact hinner.sqrt (by positivity : 1 + s t ^ 2 ≠ 0)
  have ht1 := (hrad.const_mul y₀).mul hcos
  have ht2 := hs.mul hsin
  have hadd := ht1.add ht2
  change HasDerivAt (flatE2TypeIIVert t₀ y₀) _ t at hadd
  convert hadd using 1
  dsimp only [Function.comp_apply, s, φ]
  have hr : 0 < Real.sqrt (1 + flatE2TypeIIParam t₀ y₀ t ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hy : 1 + y₀ ^ 2 ≠ 0 := by positivity
  field_simp [hr.ne', hy]
  ring

/-- Every `flatE2TypeIIProfile t₀ y₀ v₀ (rot90 v₀)` with `‖v_0‖ = 1` solves
`IsFlatE2MinimalCurve`, with initial conditions `\mu(t_0) = y_0 J v_0` and
`\mu'(t_0) = v_0`. -/
theorem isFlatE2MinimalCurve_flatE2TypeIIProfile (t₀ y₀ : ℝ) {v₀ : E2} (hv₀ : ‖v₀‖ = 1) :
    let n₀ := EuclideanGeometry.rot90 v₀
    let μ := flatE2TypeIIProfile t₀ y₀ v₀ n₀
    IsFlatE2MinimalCurve μ ∧ μ t₀ = y₀ • n₀ ∧ deriv μ t₀ = v₀ ∧
      ∀ t : ℝ, deriv μ t =
        Real.cos (flatE2TypeIIAngle t₀ y₀ t) • v₀ +
          Real.sin (flatE2TypeIIAngle t₀ y₀ t) • n₀ := by
  dsimp only
  set n₀ : E2 := EuclideanGeometry.rot90 v₀
  set μ : ℝ → E2 := flatE2TypeIIProfile t₀ y₀ v₀ n₀
  have hderiv1 : ∀ t : ℝ, HasDerivAt μ
      (Real.cos (flatE2TypeIIAngle t₀ y₀ t) • v₀ +
        Real.sin (flatE2TypeIIAngle t₀ y₀ t) • n₀) t := fun t ↦ by
    have h := ((hasDerivAt_flatE2TypeIIHoriz t₀ y₀ t).smul_const v₀).add
      ((hasDerivAt_flatE2TypeIIVert t₀ y₀ t).smul_const n₀)
    change HasDerivAt μ _ t at h
    exact h
  have hd_eq : ∀ t : ℝ, deriv μ t =
      Real.cos (flatE2TypeIIAngle t₀ y₀ t) • v₀ +
        Real.sin (flatE2TypeIIAngle t₀ y₀ t) • n₀ := fun t ↦ (hderiv1 t).deriv
  have hd_fun : deriv μ = fun t ↦
      Real.cos (flatE2TypeIIAngle t₀ y₀ t) • v₀ +
        Real.sin (flatE2TypeIIAngle t₀ y₀ t) • n₀ := funext hd_eq
  refine ⟨(isFlatE2MinimalCurve_iff μ).mpr fun t ↦ ?_, ?_, ?_, hd_eq⟩
  · have hunit : ‖deriv μ t‖ = 1 := by
      have hsq : ‖deriv μ t‖ ^ 2 = 1 := by
        rw [hd_eq t, orthonorm_basis_norm_sq hv₀, Real.cos_sq_add_sin_sq]
      nlinarith [norm_nonneg (deriv μ t)]
    refine ⟨(hd_eq t) ▸ hderiv1 t, hunit, ?_⟩
    set s := flatE2TypeIIParam t₀ y₀ t
    set φ := flatE2TypeIIAngle t₀ y₀ t
    set R := Real.sqrt (1 + s ^ 2)
    have hR : 0 < R := Real.sqrt_pos.mpr (by positivity)
    have hRsq : R ^ 2 = 1 + s ^ 2 := Real.sq_sqrt (by positivity)
    have hy : 1 + y₀ ^ 2 ≠ 0 := by positivity
    have hnorm_sq : ‖μ t‖ ^ 2 = s ^ 2 + y₀ ^ 2 * (1 + s ^ 2) := by
      have htrig := Real.cos_sq_add_sin_sq φ
      dsimp only [μ]
      rw [flatE2TypeIIProfile_def, orthonorm_basis_norm_sq hv₀, flatE2TypeIIHoriz_def,
        flatE2TypeIIVert_def]
      calc (s * Real.cos φ - y₀ * R * Real.sin φ) ^ 2 +
            (y₀ * R * Real.cos φ + s * Real.sin φ) ^ 2
          = (s ^ 2 + y₀ ^ 2 * R ^ 2) * (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by ring
        _ = s ^ 2 + y₀ ^ 2 * (1 + s ^ 2) := by rw [htrig, mul_one, hRsq]
    have hden : 1 + ‖μ t‖ ^ 2 = (1 + y₀ ^ 2) * (1 + s ^ 2) := by rw [hnorm_sq]; ring
    have hnum : inner ℝ (EuclideanGeometry.rot90 (μ t)) (deriv μ t) = -y₀ * R := by
      have htrig := Real.cos_sq_add_sin_sq φ
      dsimp only [μ]
      rw [flatE2TypeIIProfile_def, orthonorm_basis_rot90, hd_eq t, orthonorm_basis_inner hv₀,
        flatE2TypeIIHoriz_def, flatE2TypeIIVert_def]
      calc -(y₀ * R * Real.cos φ + s * Real.sin φ) * Real.cos φ +
            (s * Real.cos φ - y₀ * R * Real.sin φ) * Real.sin φ
          = -(y₀ * R) * (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by ring
        _ = -y₀ * R := by rw [htrig, mul_one]; ring
    have hκ : inner ℝ (EuclideanGeometry.rot90 (μ t)) (deriv μ t) / (1 + ‖μ t‖ ^ 2) =
        -y₀ / ((1 + y₀ ^ 2) * R) := by
      rw [hnum, hden, ← hRsq]
      field_simp [hR.ne', hy]
    have hφ := hasDerivAt_flatE2TypeIIAngle t₀ y₀ t
    have hcos_d := ((Real.hasDerivAt_cos φ).comp t hφ).smul_const v₀
    have hsin_d := ((Real.hasDerivAt_sin φ).comp t hφ).smul_const n₀
    rw [hκ, hd_fun]
    dsimp only
    rw [orthonorm_basis_rot90]
    convert hcos_d.add hsin_d using 1
    · rfl
    · dsimp only [R, s, φ, n₀]
      module
  · simp [μ, flatE2TypeIIProfile, flatE2TypeIIHoriz, flatE2TypeIIVert]
  · simp [hd_eq t₀]

/-- Characterization of any critical curvature point `t_0` of a Type II curve (`\gamma(t) \ne 0`
everywhere): orthogonality `\langle \gamma(t_0), \gamma'(t_0)\rangle = 0`, closed-form profile
`\gamma = flatE2TypeIIProfile t_0 y_0 (\gamma'(t_0)) (J\gamma'(t_0))`, exact quadratic radial
law, curvature formula, and uniqueness `deriv \kappa t = 0 ↔ t = t_0`. -/
theorem flatE2MinimalCurve_eq_profile_of_deriv_curvature_eq_zero {γ : ℝ → E2}
    (hγ : IsFlatE2MinimalCurve γ) (hne : ∀ t : ℝ, γ t ≠ 0) {t₀ : ℝ}
    (ht₀ : deriv (EuclideanGeometry.planarSignedCurvature γ) t₀ = 0) :
    let v₀ : E2 := deriv γ t₀
    let n₀ : E2 := EuclideanGeometry.rot90 v₀
    let y₀ : ℝ := inner ℝ (γ t₀) n₀
    y₀ ≠ 0 ∧
      inner ℝ (γ t₀) v₀ = 0 ∧
      γ = flatE2TypeIIProfile t₀ y₀ v₀ n₀ ∧
      (∀ t : ℝ, deriv γ t =
        Real.cos (flatE2TypeIIAngle t₀ y₀ t) • v₀ +
          Real.sin (flatE2TypeIIAngle t₀ y₀ t) • n₀) ∧
      (∀ t : ℝ, ‖γ t‖ ^ 2 = y₀ ^ 2 + (t - t₀) ^ 2 / (1 + y₀ ^ 2)) ∧
      (∀ t : ℝ, inner ℝ (γ t) (deriv γ t) = (t - t₀) / (1 + y₀ ^ 2)) ∧
      (∀ t : ℝ, EuclideanGeometry.planarSignedCurvature γ t =
        -y₀ / ((1 + y₀ ^ 2) * Real.sqrt (1 + flatE2TypeIIParam t₀ y₀ t ^ 2))) ∧
      (∀ t : ℝ, deriv (EuclideanGeometry.planarSignedCurvature γ) t = 0 ↔ t = t₀) := by
  dsimp only
  set v₀ : E2 := deriv γ t₀
  set n₀ : E2 := EuclideanGeometry.rot90 v₀
  set y₀ : ℝ := inner ℝ (γ t₀) n₀
  have hv₀ : ‖v₀‖ = 1 := ((isFlatE2MinimalCurve_iff γ).mp hγ t₀).2.1
  have hκ_ne : ∀ t : ℝ, EuclideanGeometry.planarSignedCurvature γ t ≠ 0 :=
    (flatE2MinimalCurve_dichotomy hγ).2 hne |>.1
  have horth : inner ℝ (γ t₀) v₀ = 0 := by
    have hode := flatE2MinimalCurve_curvature_ode hγ t₀
    rw [ht₀, mul_zero, add_zero] at hode
    exact (mul_eq_zero.mp hode).resolve_right (hκ_ne t₀)
  have hγt₀ : γ t₀ = y₀ • n₀ := by
    have hdec := EuclideanGeometry.eq_inner_smul_add_rot90_of_norm_eq_one hv₀ (γ t₀)
    rw [horth, zero_smul, zero_add] at hdec
    exact hdec
  have hy₀_ne : y₀ ≠ 0 := fun hy0 ↦ hne t₀ (by rw [hγt₀, hy0, zero_smul])
  obtain ⟨hμ, hμ0, hμ'0, hμ_deriv⟩ := isFlatE2MinimalCurve_flatE2TypeIIProfile t₀ y₀ hv₀
  have hγ_eq : γ = flatE2TypeIIProfile t₀ y₀ v₀ n₀ :=
    flatE2Curve_unique_of_initial hγ hμ (by rw [hγt₀, hμ0]) hμ'0.symm
  have hderiv_eq : ∀ t : ℝ, deriv γ t =
      Real.cos (flatE2TypeIIAngle t₀ y₀ t) • v₀ +
        Real.sin (flatE2TypeIIAngle t₀ y₀ t) • n₀ := fun t ↦ by
    rw [hγ_eq]; exact hμ_deriv t
  have hnorm_sq : ∀ t : ℝ, ‖γ t‖ ^ 2 = y₀ ^ 2 + (t - t₀) ^ 2 / (1 + y₀ ^ 2) := fun t ↦ by
    set s := flatE2TypeIIParam t₀ y₀ t
    set φ := flatE2TypeIIAngle t₀ y₀ t
    set R := Real.sqrt (1 + s ^ 2)
    have hRsq : R ^ 2 = 1 + s ^ 2 := Real.sq_sqrt (by positivity)
    have htrig := Real.cos_sq_add_sin_sq φ
    have hy : 1 + y₀ ^ 2 ≠ 0 := by positivity
    rw [hγ_eq, flatE2TypeIIProfile_def, orthonorm_basis_norm_sq hv₀, flatE2TypeIIHoriz_def,
      flatE2TypeIIVert_def]
    calc (s * Real.cos φ - y₀ * R * Real.sin φ) ^ 2 +
          (y₀ * R * Real.cos φ + s * Real.sin φ) ^ 2
        = (s ^ 2 + y₀ ^ 2 * R ^ 2) * (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by ring
      _ = s ^ 2 + y₀ ^ 2 * (1 + s ^ 2) := by rw [htrig, mul_one, hRsq]
      _ = y₀ ^ 2 + (t - t₀) ^ 2 / (1 + y₀ ^ 2) := by
          dsimp only [s, flatE2TypeIIParam]; field_simp [hy]; ring
  have hinner_t : ∀ t : ℝ, inner ℝ (γ t) (deriv γ t) = (t - t₀) / (1 + y₀ ^ 2) := fun t ↦ by
    set s := flatE2TypeIIParam t₀ y₀ t
    set φ := flatE2TypeIIAngle t₀ y₀ t
    set R := Real.sqrt (1 + s ^ 2)
    have htrig := Real.cos_sq_add_sin_sq φ
    rw [hγ_eq, flatE2TypeIIProfile_def, ← hγ_eq, hderiv_eq t, orthonorm_basis_inner hv₀,
      flatE2TypeIIHoriz_def, flatE2TypeIIVert_def]
    calc (s * Real.cos φ - y₀ * R * Real.sin φ) * Real.cos φ +
          (y₀ * R * Real.cos φ + s * Real.sin φ) * Real.sin φ
        = s * (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by ring
      _ = s := by rw [htrig, mul_one]
      _ = (t - t₀) / (1 + y₀ ^ 2) := rfl
  have hκ_eq : ∀ t : ℝ, EuclideanGeometry.planarSignedCurvature γ t =
      -y₀ / ((1 + y₀ ^ 2) * Real.sqrt (1 + flatE2TypeIIParam t₀ y₀ t ^ 2)) := fun t ↦ by
    set s := flatE2TypeIIParam t₀ y₀ t
    set φ := flatE2TypeIIAngle t₀ y₀ t
    set R := Real.sqrt (1 + s ^ 2)
    have hR : 0 < R := Real.sqrt_pos.mpr (by positivity)
    have hRsq : R ^ 2 = 1 + s ^ 2 := Real.sq_sqrt (by positivity)
    have htrig := Real.cos_sq_add_sin_sq φ
    have hy : 1 + y₀ ^ 2 ≠ 0 := by positivity
    rw [planarSignedCurvature_of_isFlatE2MinimalCurve hγ t, hnorm_sq t]
    have hnum : inner ℝ (EuclideanGeometry.rot90 (γ t)) (deriv γ t) = -y₀ * R := by
      rw [hγ_eq, flatE2TypeIIProfile_def, orthonorm_basis_rot90, ← hγ_eq, hderiv_eq t,
        orthonorm_basis_inner hv₀, flatE2TypeIIHoriz_def, flatE2TypeIIVert_def]
      calc -(y₀ * R * Real.cos φ + s * Real.sin φ) * Real.cos φ +
            (s * Real.cos φ - y₀ * R * Real.sin φ) * Real.sin φ
          = -(y₀ * R) * (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by ring
        _ = -y₀ * R := by rw [htrig, mul_one]; ring
    have hden : 1 + (y₀ ^ 2 + (t - t₀) ^ 2 / (1 + y₀ ^ 2)) = (1 + y₀ ^ 2) * R ^ 2 := by
      rw [hRsq]; dsimp only [s, flatE2TypeIIParam]; field_simp [hy]; ring
    rw [hnum, hden]
    field_simp [hR.ne', hy]
  refine ⟨hy₀_ne, horth, hγ_eq, hderiv_eq, hnorm_sq, hinner_t, hκ_eq, fun t ↦ ?_⟩
  have hode := flatE2MinimalCurve_curvature_ode hγ t
  rw [hinner_t t] at hode
  have hy : 1 + y₀ ^ 2 ≠ 0 := by positivity
  have hden : 1 + ‖γ t‖ ^ 2 ≠ 0 := by positivity
  constructor
  · intro hk
    rw [hk, mul_zero, add_zero] at hode
    have hs0 := (mul_eq_zero.mp hode).resolve_right (hκ_ne t)
    have hsub0 := (div_eq_zero_iff.mp hs0).resolve_right hy
    linarith
  · intro ht
    subst ht
    rw [sub_self, zero_div, zero_mul, zero_add] at hode
    exact (mul_eq_zero.mp hode).resolve_left (by positivity)

end ClosedFormRepresentation

/-! ### Theorem 6, Part (6) -/

section Theorem6Part6

private lemma flatE2TypeIIParam_sub (t₀ y₀ u : ℝ) :
    flatE2TypeIIParam t₀ y₀ (t₀ - u) = -flatE2TypeIIParam t₀ y₀ (t₀ + u) := by
  simp only [flatE2TypeIIParam]; ring

private lemma flatE2TypeIIAngle_sub (t₀ y₀ u : ℝ) :
    flatE2TypeIIAngle t₀ y₀ (t₀ - u) = -flatE2TypeIIAngle t₀ y₀ (t₀ + u) := by
  simp only [flatE2TypeIIAngle, flatE2TypeIIParam_sub, Real.arsinh_neg]; ring

private lemma flatE2TypeIIHoriz_sub (t₀ y₀ u : ℝ) :
    flatE2TypeIIHoriz t₀ y₀ (t₀ - u) = -flatE2TypeIIHoriz t₀ y₀ (t₀ + u) := by
  simp only [flatE2TypeIIHoriz, flatE2TypeIIParam_sub, flatE2TypeIIAngle_sub,
    Real.cos_neg, Real.sin_neg, neg_sq]
  ring

private lemma flatE2TypeIIVert_sub (t₀ y₀ u : ℝ) :
    flatE2TypeIIVert t₀ y₀ (t₀ - u) = flatE2TypeIIVert t₀ y₀ (t₀ + u) := by
  simp only [flatE2TypeIIVert, flatE2TypeIIParam_sub, flatE2TypeIIAngle_sub,
    Real.cos_neg, Real.sin_neg, neg_sq]
  ring

/-- Theorem 6, Part (6), critical point of curvature (`main.tex:578–579`):
if `\gamma` never passes through `(0, 0)`, there exists a unique `t_0 \in \mathbb{R}` with
`\kappa'(t_0) = 0`. -/
theorem flatE2MinimalCurve_unique_deriv_curvature_zero {γ : ℝ → E2}
    (hγ : IsFlatE2MinimalCurve γ) (hne : ∀ t : ℝ, γ t ≠ 0) :
    ∃! t₀ : ℝ, deriv (EuclideanGeometry.planarSignedCurvature γ) t₀ = 0 := by
  let C₀ : ℝ :=
    (inner ℝ (EuclideanGeometry.rot90 (γ 0)) (deriv γ 0) / (1 + ‖γ 0‖ ^ 2)) *
      Real.sqrt (1 + ‖γ 0‖ ^ 2)
  have hlead_pos : 0 < 1 - C₀ ^ 2 := sub_pos.mpr (flatE2Curvature_const_sq_lt_one hγ)
  let t₀ : ℝ := -inner ℝ (γ 0) (deriv γ 0) / (1 - C₀ ^ 2)
  have horth : inner ℝ (γ t₀) (deriv γ t₀) = 0 := by
    rw [flatE2_inner_deriv_eq hγ t₀]
    change inner ℝ (γ 0) (deriv γ 0) + (1 - C₀ ^ 2) * t₀ = 0
    dsimp only [t₀]
    field_simp [hlead_pos.ne']
    ring
  have hode := flatE2MinimalCurve_curvature_ode hγ t₀
  rw [horth, zero_mul, zero_add] at hode
  have hden : 1 + ‖γ t₀‖ ^ 2 ≠ 0 := by positivity
  have ht₀ : deriv (EuclideanGeometry.planarSignedCurvature γ) t₀ = 0 :=
    (mul_eq_zero.mp hode).resolve_left hden
  refine ⟨t₀, ht₀, fun t₁ ht₁ ↦ ?_⟩
  exact ((flatE2MinimalCurve_eq_profile_of_deriv_curvature_eq_zero hγ hne ht₁).2.2.2.2.2.2.2
    t₀).mp ht₀ |>.symm

/-- Theorem 6, Part (6), bullet 1 (`main.tex:581`): the distance `t \mapsto \|\gamma(t)\|` has
its unique critical point at `t_0`, which is a strict global minimum (`\|\gamma\|` is strictly
decreasing on `(-\infty, t_0]` and strictly increasing on `[t_0, \infty)`). -/
theorem flatE2MinimalCurve_norm_unique_critical_global_min {γ : ℝ → E2}
    (hγ : IsFlatE2MinimalCurve γ) (hne : ∀ t : ℝ, γ t ≠ 0) {t₀ : ℝ}
    (ht₀ : deriv (EuclideanGeometry.planarSignedCurvature γ) t₀ = 0) :
    (∀ t : ℝ, deriv (fun s ↦ ‖γ s‖) t = 0 ↔ t = t₀) ∧
      (∀ t : ℝ, ‖γ t₀‖ ≤ ‖γ t‖) ∧
      (∀ t : ℝ, t ≠ t₀ → ‖γ t₀‖ < ‖γ t‖) ∧
      StrictAntiOn (fun t ↦ ‖γ t‖) (Set.Iic t₀) ∧
      StrictMonoOn (fun t ↦ ‖γ t‖) (Set.Ici t₀) := by
  obtain ⟨_, _, _, _, hnorm_sq, hinner, _, _⟩ :=
    flatE2MinimalCurve_eq_profile_of_deriv_curvature_eq_zero hγ hne ht₀
  set y₀ : ℝ := inner ℝ (γ t₀) (EuclideanGeometry.rot90 (deriv γ t₀))
  have hy : 0 < 1 + y₀ ^ 2 := by positivity
  have hderiv : ∀ t : ℝ,
      HasDerivAt (fun s ↦ ‖γ s‖) ((t - t₀) / ((1 + y₀ ^ 2) * ‖γ t‖)) t := fun t ↦ by
    have hsq_d : HasDerivAt (fun s ↦ ‖γ s‖ ^ 2) (2 * inner ℝ (γ t) (deriv γ t)) t := by
      have heq : (fun s ↦ ‖γ s‖ ^ 2) = fun s ↦ inner ℝ (γ s) (γ s) :=
        funext fun s ↦ (real_inner_self_eq_norm_sq (γ s)).symm
      rw [heq]
      have hγt := ((isFlatE2MinimalCurve_iff γ).mp hγ t).1
      convert HasDerivAt.inner (𝕜 := ℝ) hγt hγt using 1
      rw [real_inner_comm (deriv γ t) (γ t)]; ring
    have hpos : ‖γ t‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (hne t))
    have hsqrt_d := hsq_d.sqrt hpos
    have heq_norm : (fun s ↦ Real.sqrt (‖γ s‖ ^ 2)) = fun s ↦ ‖γ s‖ :=
      funext fun s ↦ Real.sqrt_sq (norm_nonneg (γ s))
    rw [heq_norm, Real.sqrt_sq (norm_nonneg (γ t)), hinner t] at hsqrt_d
    convert hsqrt_d using 1
    have hn : ‖γ t‖ ≠ 0 := norm_ne_zero_iff.mpr (hne t)
    field_simp [hy.ne', hn]
  have hcrit : ∀ t : ℝ, deriv (fun s ↦ ‖γ s‖) t = 0 ↔ t = t₀ := fun t ↦ by
    rw [(hderiv t).deriv, div_eq_zero_iff]
    have hden : (1 + y₀ ^ 2) * ‖γ t‖ ≠ 0 :=
      mul_ne_zero hy.ne' (norm_ne_zero_iff.mpr (hne t))
    simp only [hden, or_false]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hlt_sq : ∀ t₁ t₂ : ℝ, (t₁ - t₀) ^ 2 < (t₂ - t₀) ^ 2 → ‖γ t₁‖ < ‖γ t₂‖ := by
    intro t₁ t₂ hlt
    have hsq : ‖γ t₁‖ ^ 2 < ‖γ t₂‖ ^ 2 := by
      rw [hnorm_sq t₁, hnorm_sq t₂]
      gcongr
    nlinarith [norm_nonneg (γ t₁), norm_nonneg (γ t₂)]
  refine ⟨hcrit, fun t ↦ ?_,
      fun t ht ↦ hlt_sq t₀ t (by simpa using sq_pos_of_ne_zero (sub_ne_zero.mpr ht)),
      fun a ha b hb hab ↦ hlt_sq b a ?_, fun a ha b hb hab ↦ hlt_sq a b ?_⟩
  · by_cases ht : t = t₀
    · rw [ht]
    · exact (hlt_sq t₀ t (by simpa using sq_pos_of_ne_zero (sub_ne_zero.mpr ht))).le
  · have h1 : t₀ - b < t₀ - a := by linarith
    have h0 : 0 ≤ t₀ - b := by linarith [hb.out]
    calc (b - t₀) ^ 2 = (t₀ - b) ^ 2 := by ring
      _ < (t₀ - a) ^ 2 := sq_lt_sq' (by linarith) h1
      _ = (a - t₀) ^ 2 := by ring
  · have h0 : 0 ≤ a - t₀ := by linarith [ha.out]
    exact sq_lt_sq' (by linarith) (by linarith)

/-- Theorem 6, Part (6), bullet 2 (`main.tex:582`): `\gamma` is invariant under reflection across
the normal line `flatE2NormalLine γ t₀`. -/
theorem flatE2MinimalCurve_reflection_symmetry {γ : ℝ → E2}
    (hγ : IsFlatE2MinimalCurve γ) (hne : ∀ t : ℝ, γ t ≠ 0) {t₀ : ℝ}
    (ht₀ : deriv (EuclideanGeometry.planarSignedCurvature γ) t₀ = 0) :
    have : Nonempty (flatE2NormalLine γ t₀) := ⟨γ t₀, self_mem_flatE2NormalLine γ t₀⟩;
    (∀ u : ℝ, EuclideanGeometry.reflection (flatE2NormalLine γ t₀) (γ (t₀ - u)) = γ (t₀ + u)) ∧
      (∀ t : ℝ, EuclideanGeometry.reflection (flatE2NormalLine γ t₀) (γ t) = γ (2 * t₀ - t)) ∧
      EuclideanGeometry.reflection (flatE2NormalLine γ t₀) '' Set.range γ = Set.range γ := by
  have : Nonempty (flatE2NormalLine γ t₀) := ⟨γ t₀, self_mem_flatE2NormalLine γ t₀⟩
  obtain ⟨_, horth, hγ_eq, _, _, _, _, _⟩ :=
    flatE2MinimalCurve_eq_profile_of_deriv_curvature_eq_zero hγ hne ht₀
  set y₀ : ℝ := inner ℝ (γ t₀) (EuclideanGeometry.rot90 (deriv γ t₀))
  have hv₀ : ‖deriv γ t₀‖ = 1 := ((isFlatE2MinimalCurve_iff γ).mp hγ t₀).2.1
  have hsymm : ∀ u : ℝ,
      EuclideanGeometry.reflection (flatE2NormalLine γ t₀) (γ (t₀ - u)) = γ (t₀ + u) := by
    intro u
    conv_lhs => arg 2; rw [hγ_eq]
    conv_rhs => rw [hγ_eq]
    rw [flatE2TypeIIProfile_def, reflection_flatE2NormalLine_apply hv₀ horth,
      flatE2TypeIIHoriz_sub, neg_neg, flatE2TypeIIVert_sub, ← flatE2TypeIIProfile_def]
  have hsymm_t : ∀ t : ℝ,
      EuclideanGeometry.reflection (flatE2NormalLine γ t₀) (γ t) = γ (2 * t₀ - t) := by
    intro t
    have h := hsymm (t₀ - t)
    rwa [show t₀ - (t₀ - t) = t by ring, show t₀ + (t₀ - t) = 2 * t₀ - t by ring] at h
  refine ⟨hsymm, hsymm_t, ?_⟩
  ext p
  simp only [Set.mem_image, Set.mem_range]
  constructor
  · rintro ⟨q, ⟨t, rfl⟩, rfl⟩
    exact ⟨2 * t₀ - t, (hsymm_t t).symm⟩
  · rintro ⟨t, rfl⟩
    refine ⟨γ (2 * t₀ - t), ⟨2 * t₀ - t, rfl⟩, ?_⟩
    rw [hsymm_t (2 * t₀ - t), show 2 * t₀ - (2 * t₀ - t) = t by ring]

/-- Theorem 6, Part (6), bullet 3 (`main.tex:583`): the support function
`\xi(t) = \langle \gamma(t), J\gamma'(t)\rangle` is symmetric around `t_0` and reaches its
unique critical point (strict global extremum) at `t_0`. -/
theorem flatE2MinimalCurve_supportFunction_unique_critical {γ : ℝ → E2}
    (hγ : IsFlatE2MinimalCurve γ) (hne : ∀ t : ℝ, γ t ≠ 0) {t₀ : ℝ}
    (ht₀ : deriv (EuclideanGeometry.planarSignedCurvature γ) t₀ = 0) :
    let y₀ : ℝ := inner ℝ (γ t₀) (EuclideanGeometry.rot90 (deriv γ t₀))
    (∀ t : ℝ, deriv (flatE2SupportFunction γ) t = 0 ↔ t = t₀) ∧
      (∀ u : ℝ, flatE2SupportFunction γ (t₀ - u) = flatE2SupportFunction γ (t₀ + u)) ∧
      (∀ t : ℝ, flatE2SupportFunction γ t =
        y₀ * Real.sqrt (1 + flatE2TypeIIParam t₀ y₀ t ^ 2)) := by
  dsimp only
  obtain ⟨_, _, _, _, hnorm_sq, _, hκ_eq, hκ'_iff⟩ :=
    flatE2MinimalCurve_eq_profile_of_deriv_curvature_eq_zero hγ hne ht₀
  set y₀ : ℝ := inner ℝ (γ t₀) (EuclideanGeometry.rot90 (deriv γ t₀))
  have hcrit : ∀ t : ℝ, deriv (flatE2SupportFunction γ) t = 0 ↔ t = t₀ := fun t ↦ by
    rw [deriv_flatE2SupportFunction_eq hγ t, mul_eq_zero]
    have hpos : 1 + ‖γ t‖ ^ 2 ≠ 0 := by positivity
    simp only [hpos, false_or]
    exact hκ'_iff t
  have hξ_eq : ∀ t : ℝ, flatE2SupportFunction γ t =
      y₀ * Real.sqrt (1 + flatE2TypeIIParam t₀ y₀ t ^ 2) := fun t ↦ by
    rw [flatE2SupportFunction_eq_neg_mul_curvature hγ t, hnorm_sq t, hκ_eq t]
    set s := flatE2TypeIIParam t₀ y₀ t
    set R := Real.sqrt (1 + s ^ 2)
    have hR : 0 < R := Real.sqrt_pos.mpr (by positivity)
    have hRsq : R ^ 2 = 1 + s ^ 2 := Real.sq_sqrt (by positivity)
    have hy : 1 + y₀ ^ 2 ≠ 0 := by positivity
    have hnum : 1 + (y₀ ^ 2 + (t - t₀) ^ 2 / (1 + y₀ ^ 2)) = (1 + y₀ ^ 2) * R ^ 2 := by
      rw [hRsq]; dsimp only [s, flatE2TypeIIParam]; field_simp [hy]; ring
    rw [hnum]
    field_simp [hR.ne', hy]
  refine ⟨hcrit, fun u ↦ ?_, hξ_eq⟩
  rw [hξ_eq, hξ_eq, flatE2TypeIIParam_sub, neg_sq]

/-- Theorem 6, Part (6), bullet 4 (`main.tex:584–585`):
all self-intersection points occur for opposite parameter values centered at `t_0`
(`t_1 + t_2 = 2 t_0`, reducing to `t_1 = -t_2` when `t_0 = 0`) and lie on the normal line
`flatE2NormalLine γ t₀`; infinitely many genuine self-intersections exist; and the angle of
intersection between `flatE2NormalLine γ t₀` and `\gamma` at `t` equals `\pi / 2` iff `t = t_0`.
-/
theorem flatE2MinimalCurve_selfIntersections {γ : ℝ → E2}
    (hγ : IsFlatE2MinimalCurve γ) (hne : ∀ t : ℝ, γ t ≠ 0) {t₀ : ℝ}
    (ht₀ : deriv (EuclideanGeometry.planarSignedCurvature γ) t₀ = 0) :
    (∀ t₁ t₂ : ℝ, γ t₁ = γ t₂ →
      t₁ = t₂ ∨ (t₁ + t₂ = 2 * t₀ ∧ γ t₁ ∈ flatE2NormalLine γ t₀)) ∧
      (t₀ = 0 → ∀ t₁ t₂ : ℝ, γ t₁ = γ t₂ → t₁ = t₂ ∨ t₁ = -t₂) ∧
      (∀ T : ℝ, ∃ t₁ t₂ : ℝ, T < t₂ ∧ t₁ < t₀ ∧ t₀ < t₂ ∧ t₁ + t₂ = 2 * t₀ ∧
        γ t₁ = γ t₂ ∧ γ t₁ ∈ flatE2NormalLine γ t₀) ∧
      (∀ t : ℝ,
        (γ t ∈ flatE2NormalLine γ t₀ ∧
          InnerProductGeometry.angle (deriv γ t)
            (EuclideanGeometry.rot90 (deriv γ t₀)) = Real.pi / 2) ↔
          t = t₀) := by
  obtain ⟨hy₀_ne, horth, hγ_eq, hderiv_eq, hnorm_sq, _, _, _⟩ :=
    flatE2MinimalCurve_eq_profile_of_deriv_curvature_eq_zero hγ hne ht₀
  set v₀ : E2 := deriv γ t₀
  set n₀ : E2 := EuclideanGeometry.rot90 v₀
  set y₀ : ℝ := inner ℝ (γ t₀) n₀
  have hv₀ : ‖v₀‖ = 1 := ((isFlatE2MinimalCurve_iff γ).mp hγ t₀).2.1
  have hy_pos : 0 < 1 + y₀ ^ 2 := by positivity
  have hmem_iff : ∀ t : ℝ, γ t ∈ flatE2NormalLine γ t₀ ↔ flatE2TypeIIHoriz t₀ y₀ t = 0 := by
    intro t
    rw [mem_flatE2NormalLine_iff hv₀, inner_sub_left, horth, sub_zero,
      congrFun hγ_eq t, flatE2TypeIIProfile_def]
    change inner ℝ
      (flatE2TypeIIHoriz t₀ y₀ t • v₀ + flatE2TypeIIVert t₀ y₀ t • n₀) v₀ = 0 ↔ _
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hv₀, EuclideanGeometry.inner_rot90_self, mul_zero, add_zero,
      one_pow, mul_one]
  have hself : ∀ t₁ t₂ : ℝ, γ t₁ = γ t₂ →
      t₁ = t₂ ∨ (t₁ + t₂ = 2 * t₀ ∧ γ t₁ ∈ flatE2NormalLine γ t₀) := by
    intro t₁ t₂ heq
    have hnorm : ‖γ t₁‖ ^ 2 = ‖γ t₂‖ ^ 2 := congrArg (fun p : E2 ↦ ‖p‖ ^ 2) heq
    rw [hnorm_sq t₁, hnorm_sq t₂] at hnorm
    have hsq : (t₁ - t₀) ^ 2 = (t₂ - t₀) ^ 2 := by
      have := congrArg (fun z ↦ (1 + y₀ ^ 2) * (z - y₀ ^ 2)) hnorm
      field_simp [hy_pos.ne'] at this
      linarith
    have hfac : (t₁ - t₂) * (t₁ + t₂ - 2 * t₀) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h12 | hopp
    · exact Or.inl (sub_eq_zero.mp h12)
    · right
      have hsum : t₁ + t₂ = 2 * t₀ := sub_eq_zero.mp hopp
      refine ⟨hsum, ?_⟩
      have heq_prof := heq
      rw [hγ_eq, flatE2TypeIIProfile_def, flatE2TypeIIProfile_def] at heq_prof
      obtain ⟨hhoriz, _⟩ := orthonorm_basis_coords_unique hv₀ heq_prof
      have ht₂_sub : t₂ = t₀ - (t₁ - t₀) := by linarith
      have ht₁_add : t₁ = t₀ + (t₁ - t₀) := by ring
      rw [ht₂_sub, flatE2TypeIIHoriz_sub, ← ht₁_add] at hhoriz
      have h0 : flatE2TypeIIHoriz t₀ y₀ t₁ = 0 := by linarith
      exact (hmem_iff t₁).mpr h0
  have hself_zero : t₀ = 0 → ∀ t₁ t₂ : ℝ, γ t₁ = γ t₂ → t₁ = t₂ ∨ t₁ = -t₂ := by
    intro ht_zero t₁ t₂ heq
    rcases hself t₁ t₂ heq with rfl | ⟨hsum, _⟩
    · exact Or.inl rfl
    · exact Or.inr (by linarith)
  have hex_inf : ∀ T : ℝ, ∃ t₁ t₂ : ℝ, T < t₂ ∧ t₁ < t₀ ∧ t₀ < t₂ ∧ t₁ + t₂ = 2 * t₀ ∧
      γ t₁ = γ t₂ ∧ γ t₁ ∈ flatE2NormalLine γ t₀ := by
    intro T
    let S : ℝ := max T t₀
    obtain ⟨n, hn⟩ := exists_nat_gt (2 * |y₀| * (S - t₀) / ((1 + y₀ ^ 2) * Real.pi))
    let α₁ : ℝ := (2 * (n : ℝ)) * Real.pi + Real.pi / 2
    let α₂ : ℝ := (2 * (n : ℝ) + 1) * Real.pi + Real.pi / 2
    let u₁ : ℝ := α₁ / |y₀|
    let u₂ : ℝ := α₂ / |y₀|
    have hy_abs : 0 < |y₀| := abs_pos.mpr hy₀_ne
    have hα₁_pos : 0 < α₁ := by positivity
    have hα₂_pos : α₁ < α₂ := by dsimp [α₁, α₂]; linarith [Real.pi_pos]
    have hu₁_pos : 0 < u₁ := div_pos hα₁_pos hy_abs
    have hu₂_lt : u₁ < u₂ := div_lt_div_of_pos_right hα₂_pos hy_abs
    let a₁ : ℝ := t₀ + (1 + y₀ ^ 2) * Real.sinh u₁
    let a₂ : ℝ := t₀ + (1 + y₀ ^ 2) * Real.sinh u₂
    have ha₁_lt : a₁ < a₂ := by
      dsimp only [a₁, a₂]
      gcongr
      exact Real.sinh_strictMono hu₂_lt
    have hS_lt_a₁ : S < a₁ := by
      have hsinh : u₁ / 2 ≤ Real.sinh u₁ := half_le_sinh_of_nonneg hu₁_pos.le
      have hprod : 2 * |y₀| * (S - t₀) < (n : ℝ) * (1 + y₀ ^ 2) * Real.pi := by
        have h1 := (div_lt_iff₀ (by positivity : 0 < (1 + y₀ ^ 2) * Real.pi)).mp hn
        linarith
      have hu₁_eq : (1 + y₀ ^ 2) * (u₁ / 2) =
          (1 + y₀ ^ 2) * (2 * (n : ℝ) * Real.pi + Real.pi / 2) / (2 * |y₀|) := by
        dsimp only [u₁, α₁]
        ring
      have hhalf : S - t₀ < (1 + y₀ ^ 2) * (u₁ / 2) := by
        rw [hu₁_eq, lt_div_iff₀ (by positivity)]
        have hpi : 0 < (1 + y₀ ^ 2) * Real.pi := by positivity
        nlinarith [Real.pi_pos, hy_pos]
      have : S - t₀ < (1 + y₀ ^ 2) * Real.sinh u₁ :=
        lt_of_lt_of_le hhalf (mul_le_mul_of_nonneg_left hsinh hy_pos.le)
      dsimp only [a₁]
      linarith
    have ha₁_s : flatE2TypeIIParam t₀ y₀ a₁ = Real.sinh u₁ := by
      simp [a₁, flatE2TypeIIParam, hy_pos.ne']
    have ha₂_s : flatE2TypeIIParam t₀ y₀ a₂ = Real.sinh u₂ := by
      simp [a₂, flatE2TypeIIParam, hy_pos.ne']
    have hcos_α₁ : Real.cos α₁ = 0 := by
      dsimp only [α₁]
      have hsin2n : Real.sin (2 * (n : ℝ) * Real.pi) = 0 := by
        rw [show 2 * (n : ℝ) * Real.pi = (((2 * n : ℕ) : ℤ) : ℝ) * Real.pi by push_cast; ring,
          Real.sin_int_mul_pi]
      rw [Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two, hsin2n, mul_zero, zero_mul,
        sub_zero]
    have hsin_α₁ : Real.sin α₁ = 1 := by
      dsimp only [α₁]
      have hcos2n : Real.cos (2 * (n : ℝ) * Real.pi) = 1 := by
        rw [show 2 * (n : ℝ) * Real.pi = (((2 * n : ℕ) : ℤ) : ℝ) * Real.pi by push_cast; ring,
          Real.cos_int_mul_pi]
        norm_cast
        simp
      rw [Real.sin_add, Real.cos_pi_div_two, Real.sin_pi_div_two, hcos2n, mul_zero, one_mul,
        zero_add]
    have hcos_α₂ : Real.cos α₂ = 0 := by
      dsimp only [α₂]
      rw [show (2 * (n : ℝ) + 1) * Real.pi + Real.pi / 2 =
          ((2 * (n : ℝ) * Real.pi + Real.pi / 2) + Real.pi) by ring,
        Real.cos_add_pi, show (2 * (n : ℝ) * Real.pi + Real.pi / 2) = α₁ from rfl, hcos_α₁,
        neg_zero]
    have hsin_α₂ : Real.sin α₂ = -1 := by
      dsimp only [α₂]
      rw [show (2 * (n : ℝ) + 1) * Real.pi + Real.pi / 2 =
          ((2 * (n : ℝ) * Real.pi + Real.pi / 2) + Real.pi) by ring,
        Real.sin_add_pi, show (2 * (n : ℝ) * Real.pi + Real.pi / 2) = α₁ from rfl, hsin_α₁]
    have hφ₁ : Real.cos (flatE2TypeIIAngle t₀ y₀ a₁) = 0 ∧
        -y₀ * Real.sin (flatE2TypeIIAngle t₀ y₀ a₁) = |y₀| := by
      rw [flatE2TypeIIAngle_def, ha₁_s, Real.arsinh_sinh]
      rcases lt_or_gt_of_ne hy₀_ne with hyneg | hypos
      · have hval : -y₀ * u₁ = α₁ := by
          dsimp only [u₁]; rw [abs_of_neg hyneg]; field_simp [hy₀_ne]
        rw [hval, hcos_α₁, hsin_α₁, abs_of_neg hyneg]
        exact ⟨rfl, by ring⟩
      · have hval : -y₀ * u₁ = -α₁ := by
          dsimp only [u₁]; rw [abs_of_pos hypos]; field_simp [hy₀_ne]
        rw [hval, Real.cos_neg, Real.sin_neg, hcos_α₁, hsin_α₁, abs_of_pos hypos]
        exact ⟨rfl, by ring⟩
    have hφ₂ : Real.cos (flatE2TypeIIAngle t₀ y₀ a₂) = 0 ∧
        -y₀ * Real.sin (flatE2TypeIIAngle t₀ y₀ a₂) = -|y₀| := by
      rw [flatE2TypeIIAngle_def, ha₂_s, Real.arsinh_sinh]
      rcases lt_or_gt_of_ne hy₀_ne with hyneg | hypos
      · have hval : -y₀ * u₂ = α₂ := by
          dsimp only [u₂]; rw [abs_of_neg hyneg]; field_simp [hy₀_ne]
        rw [hval, hcos_α₂, hsin_α₂, abs_of_neg hyneg]
        exact ⟨rfl, by ring⟩
      · have hval : -y₀ * u₂ = -α₂ := by
          dsimp only [u₂]; rw [abs_of_pos hypos]; field_simp [hy₀_ne]
        rw [hval, Real.cos_neg, Real.sin_neg, hcos_α₂, hsin_α₂, abs_of_pos hypos]
        exact ⟨rfl, by ring⟩
    have hpos1 : 0 < flatE2TypeIIHoriz t₀ y₀ a₁ := by
      rw [flatE2TypeIIHoriz_def, hφ₁.1, mul_zero, zero_sub]
      have hsq : 0 < Real.sqrt (1 + flatE2TypeIIParam t₀ y₀ a₁ ^ 2) :=
        Real.sqrt_pos.mpr (by positivity)
      calc 0 < Real.sqrt (1 + flatE2TypeIIParam t₀ y₀ a₁ ^ 2) * |y₀| := mul_pos hsq hy_abs
        _ = Real.sqrt (1 + flatE2TypeIIParam t₀ y₀ a₁ ^ 2) *
              (-y₀ * Real.sin (flatE2TypeIIAngle t₀ y₀ a₁)) := by rw [hφ₁.2]
        _ = -(y₀ * Real.sqrt (1 + flatE2TypeIIParam t₀ y₀ a₁ ^ 2) *
              Real.sin (flatE2TypeIIAngle t₀ y₀ a₁)) := by ring
    have hneg2 : flatE2TypeIIHoriz t₀ y₀ a₂ < 0 := by
      rw [flatE2TypeIIHoriz_def, hφ₂.1, mul_zero, zero_sub]
      have hsq : Real.sqrt (1 + flatE2TypeIIParam t₀ y₀ a₂ ^ 2) > 0 :=
        Real.sqrt_pos.mpr (by positivity)
      calc -(y₀ * Real.sqrt (1 + flatE2TypeIIParam t₀ y₀ a₂ ^ 2) *
              Real.sin (flatE2TypeIIAngle t₀ y₀ a₂))
          = Real.sqrt (1 + flatE2TypeIIParam t₀ y₀ a₂ ^ 2) *
              (-y₀ * Real.sin (flatE2TypeIIAngle t₀ y₀ a₂)) := by ring
        _ = -(Real.sqrt (1 + flatE2TypeIIParam t₀ y₀ a₂ ^ 2) * |y₀|) := by rw [hφ₂.2]; ring
        _ < 0 := neg_lt_zero.mpr (mul_pos hsq hy_abs)
    have hcont : ContinuousOn (flatE2TypeIIHoriz t₀ y₀) (Set.Icc a₁ a₂) :=
      HasDerivAt.continuousOn fun r _ ↦ hasDerivAt_flatE2TypeIIHoriz t₀ y₀ r
    obtain ⟨t₂, ht₂_mem, ht₂_zero⟩ := intermediate_value_Icc' ha₁_lt.le hcont
      ⟨hneg2.le, hpos1.le⟩
    have hT_lt : T < t₂ := lt_of_le_of_lt (le_max_left T t₀) (lt_of_lt_of_le hS_lt_a₁ ht₂_mem.1)
    have ht₀_lt : t₀ < t₂ := lt_of_le_of_lt (le_max_right T t₀) (lt_of_lt_of_le hS_lt_a₁ ht₂_mem.1)
    let t₁ : ℝ := 2 * t₀ - t₂
    have ht₁_lt : t₁ < t₀ := by dsimp [t₁]; linarith
    have hsum : t₁ + t₂ = 2 * t₀ := by dsimp [t₁]; ring
    have ht₁_zero : flatE2TypeIIHoriz t₀ y₀ t₁ = 0 := by
      rw [show t₁ = t₀ - (t₂ - t₀) by dsimp [t₁]; ring, flatE2TypeIIHoriz_sub,
        show t₀ + (t₂ - t₀) = t₂ by ring, ht₂_zero, neg_zero]
    have ht₁_vert : flatE2TypeIIVert t₀ y₀ t₁ = flatE2TypeIIVert t₀ y₀ t₂ := by
      rw [show t₁ = t₀ - (t₂ - t₀) by dsimp [t₁]; ring, flatE2TypeIIVert_sub,
        show t₀ + (t₂ - t₀) = t₂ by ring]
    have hγ_eq_12 : γ t₁ = γ t₂ := by
      rw [hγ_eq, flatE2TypeIIProfile_def, flatE2TypeIIProfile_def, ht₁_zero, ht₂_zero, ht₁_vert]
    exact ⟨t₁, t₂, hT_lt, ht₁_lt, ht₀_lt, hsum, hγ_eq_12, (hmem_iff t₁).mpr ht₁_zero⟩
  have hangle : ∀ t : ℝ,
      (γ t ∈ flatE2NormalLine γ t₀ ∧
        InnerProductGeometry.angle (deriv γ t) n₀ = Real.pi / 2) ↔
        t = t₀ := by
    intro t
    have hn₀_ne : n₀ ≠ 0 :=
      norm_ne_zero_iff.mp (by rw [EuclideanGeometry.norm_rot90, hv₀]; norm_num)
    have hd_ne : deriv γ t ≠ 0 :=
      norm_ne_zero_iff.mp (by rw [((isFlatE2MinimalCurve_iff γ).mp hγ t).2.1]; norm_num)
    rw [angle_eq_pi_div_two_iff hd_ne hn₀_ne, hmem_iff t]
    constructor
    · rintro ⟨hh0, hang0⟩
      rw [hderiv_eq t, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        EuclideanGeometry.inner_self_rot90, real_inner_self_eq_norm_sq,
        EuclideanGeometry.norm_rot90, hv₀, one_pow, mul_zero, zero_add, mul_one] at hang0
      have hcos_sq : Real.cos (flatE2TypeIIAngle t₀ y₀ t) ^ 2 = 1 := by
        have := Real.cos_sq_add_sin_sq (flatE2TypeIIAngle t₀ y₀ t)
        rw [hang0] at this
        nlinarith
      have hcos_ne : Real.cos (flatE2TypeIIAngle t₀ y₀ t) ≠ 0 := fun hc0 ↦ by
        rw [hc0, zero_pow two_ne_zero] at hcos_sq; norm_num at hcos_sq
      rw [flatE2TypeIIHoriz_def, hang0, mul_zero, sub_zero, mul_eq_zero] at hh0
      have hs0 := hh0.resolve_right hcos_ne
      exact sub_eq_zero.mp ((div_eq_zero_iff.mp hs0).resolve_right hy_pos.ne')
    · intro ht
      rw [ht]
      refine ⟨by simp [flatE2TypeIIHoriz_def], ?_⟩
      rw [hderiv_eq t₀, flatE2TypeIIAngle_self, Real.cos_zero, Real.sin_zero, one_smul, zero_smul,
        add_zero]
      exact EuclideanGeometry.inner_self_rot90 v₀
  exact ⟨hself, hself_zero, hex_inf, hangle⟩

/-- Complete Theorem 6, Part (6) (`main.tex:578–585`) combining all properties
for any flat `\widetilde{E}(2)` minimal curve `\gamma` not passing through the origin. -/
theorem flatE2MinimalCurve_typeII_theorem6_part6 {γ : ℝ → E2}
    (hγ : IsFlatE2MinimalCurve γ) (hne : ∀ t : ℝ, γ t ≠ 0) :
    ∃! t₀ : ℝ, deriv (EuclideanGeometry.planarSignedCurvature γ) t₀ = 0 ∧
      (∀ t : ℝ, deriv (fun s ↦ ‖γ s‖) t = 0 ↔ t = t₀) ∧
      (∀ t : ℝ, ‖γ t₀‖ ≤ ‖γ t‖) ∧
      (∀ t : ℝ, t ≠ t₀ → ‖γ t₀‖ < ‖γ t‖) ∧
      (∀ u : ℝ,
        have : Nonempty (flatE2NormalLine γ t₀) := ⟨γ t₀, self_mem_flatE2NormalLine γ t₀⟩;
        EuclideanGeometry.reflection (flatE2NormalLine γ t₀) (γ (t₀ - u)) = γ (t₀ + u)) ∧
      (have : Nonempty (flatE2NormalLine γ t₀) := ⟨γ t₀, self_mem_flatE2NormalLine γ t₀⟩;
        EuclideanGeometry.reflection (flatE2NormalLine γ t₀) '' Set.range γ = Set.range γ) ∧
      (∀ t : ℝ, deriv (flatE2SupportFunction γ) t = 0 ↔ t = t₀) ∧
      (∀ t₁ t₂ : ℝ, γ t₁ = γ t₂ →
        t₁ = t₂ ∨ (t₁ + t₂ = 2 * t₀ ∧ γ t₁ ∈ flatE2NormalLine γ t₀)) ∧
      (∀ T : ℝ, ∃ t₁ t₂ : ℝ, T < t₂ ∧ t₁ < t₀ ∧ t₀ < t₂ ∧ t₁ + t₂ = 2 * t₀ ∧
        γ t₁ = γ t₂ ∧ γ t₁ ∈ flatE2NormalLine γ t₀) ∧
      (∀ t : ℝ,
        (γ t ∈ flatE2NormalLine γ t₀ ∧
          InnerProductGeometry.angle (deriv γ t)
            (EuclideanGeometry.rot90 (deriv γ t₀)) = Real.pi / 2) ↔
          t = t₀) := by
  obtain ⟨t₀, ht₀, huniq⟩ := flatE2MinimalCurve_unique_deriv_curvature_zero hγ hne
  obtain ⟨hncrit, hmin, hsmin, _, _⟩ :=
    flatE2MinimalCurve_norm_unique_critical_global_min hγ hne ht₀
  obtain ⟨hrefl, _, himg⟩ := flatE2MinimalCurve_reflection_symmetry hγ hne ht₀
  obtain ⟨hξcrit, _, _⟩ := flatE2MinimalCurve_supportFunction_unique_critical hγ hne ht₀
  obtain ⟨hself, _, hex_inf, hangle⟩ := flatE2MinimalCurve_selfIntersections hγ hne ht₀
  exact ⟨t₀, ⟨ht₀, hncrit, hmin, hsmin, hrefl, himg, hξcrit, hself, hex_inf, hangle⟩,
    fun t₁ ⟨ht₁, _⟩ ↦ huniq t₁ ht₁⟩

/-- Non-vacuity witness for Type II curves (`fig2`, `main.tex:644`): the curve
`flatE2TypeIIProfile 0 1 e₀ e₁` is a global Type II solution (`\gamma(t) \ne 0` everywhere,
`¬ IsTypeIFlatE2Minimal \gamma`). -/
theorem exists_typeII_flatE2MinimalCurve :
    ∃ γ : ℝ → E2, IsFlatE2MinimalCurve γ ∧ ¬ IsTypeIFlatE2Minimal γ ∧ ∀ t : ℝ, γ t ≠ 0 := by
  let v₀ : E2 := WithLp.toLp 2 ![1, 0]
  have hv₀ : ‖v₀‖ = 1 := by
    have hsq : ‖v₀‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
        Fin.sum_univ_two]
      simp [v₀]
    nlinarith [norm_nonneg v₀]
  obtain ⟨hμ, hμ0, hμ'0, _⟩ := isFlatE2MinimalCurve_flatE2TypeIIProfile 0 1 hv₀
  set μ := flatE2TypeIIProfile 0 1 v₀ (EuclideanGeometry.rot90 v₀)
  have hne : ∀ t : ℝ, μ t ≠ 0 := fun t h0 ↦ by
    obtain ⟨_, t₀, v, _, hline⟩ := (isTypeIFlatE2Minimal_iff μ).mp (eq_line_of_gamma_eq_zero hμ h0)
    have hd_eq : deriv μ 0 = v := by
      have hd : HasDerivAt μ v 0 := by
        have h := ((hasDerivAt_id (0 : ℝ)).sub_const t₀).smul_const v
        change HasDerivAt (fun s ↦ (s - t₀) • v) (1 • v) 0 at h
        have hfun : (fun s ↦ (s - t₀) • v) = μ := funext fun s ↦ (hline s).symm
        rwa [hfun, one_smul] at h
      exact hd.deriv
    have hline0 : inner ℝ (EuclideanGeometry.rot90 (μ 0)) (deriv μ 0) = 0 := by
      rw [hline 0, hd_eq, EuclideanGeometry.rot90_smul, real_inner_smul_left,
        EuclideanGeometry.inner_rot90_self, mul_zero]
    have hmu0 : inner ℝ (EuclideanGeometry.rot90 (μ 0)) (deriv μ 0) = -1 := by
      rw [hμ0, hμ'0, one_smul, EuclideanGeometry.rot90_rot90, inner_neg_left,
        real_inner_self_eq_norm_sq, hv₀, one_pow]
    linarith
  have hnot_typeI : ¬ IsTypeIFlatE2Minimal μ := fun ht1 ↦ by
    obtain ⟨t₀, ht₀⟩ := ((flatE2MinimalCurve_dichotomy hμ).1).mpr ht1
    exact hne t₀ ht₀
  exact ⟨μ, hμ, hnot_typeI, hne⟩

end Theorem6Part6

end

end Papers.arxiv_2307_14716
