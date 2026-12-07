module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giovanni F. Gronchi, Giulio Baù, Clara
   Grassi, "Revisiting the computation of the critical points of the Keplerian distance",
   arXiv:2305.13900 (v2), https://arxiv.org/abs/2305.13900v2. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.ConfocalConics
public import Papers.arxiv_2305_13900.Orbit
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# The Planar Case of the Keplerian Squared Distance

Formalizes the foundational planar analysis of Section 7 of Gronchi, Baù,
and Grassi (`arXiv:2305.13900v2`) on the canonical `PaperLib` carrier
`EuclideanGeometry.ConfocalPlanarConic`:

1. **3D embedding, rotation, and planar tangents**: embedding `planarToConicOrbit` into 3D
   `ConicOrbit` (`incl = 0, node = 0`), in-plane rotation `planarRotate`, squared-distance bridge
   `distSq_eq_trueDistSq`, actual and scaled tangents `planarTangent`, `planarScaledTangent`, and
   2D parallelism `AreParallel2D`.
2. **Critical-point characterization and counterexample**: necessity of intersection or parallel
   tangents, exact equivalence with intersection or parallel tangents orthogonal to relative
   position (`isCriticalPoint_iff_inter_or_parallel_orthog`), and a concrete coplanar
   elliptic-circular counterexample (`planar_parallel_not_critical_counterexample`) showing that
   parallel tangents alone are not sufficient.
3. **Circular and elliptic coplanar orbits**: radial-tangent orthogonality on circles
   (`inner_pos_planarTangent_eq_zero_of_isCircular`), radial inner product formula
   (`inner_pos_planarScaledTangent_eq`), axial reduction for non-intersection critical points, and
   the sharp total bound `≤ 6` (`card_planar_circular_elliptic_criticalPoints_le_six` and
   `card_planar_elliptic_circular_criticalPoints_le_six`).

The two-ellipses algebraic elimination, degree-10 bound on non-intersection critical points,
unconditional `≤ 12` bound, conditional `≤ 10` bound under
`ConfocalEllipsesTenCriticalPointsConjecture`, and certified 10-critical-point witness are
formalized in `Papers/arxiv_2305_13900/PlanarTwoEllipses.lean`.

## Main declarations

* `Papers.arxiv_2305_13900.planarToConicOrbit`, `Papers.arxiv_2305_13900.planarRotate`,
  `Papers.arxiv_2305_13900.planarTangent`, `Papers.arxiv_2305_13900.planarScaledTangent`,
  `Papers.arxiv_2305_13900.AreParallel2D`
* `Papers.arxiv_2305_13900.truePos_planarToConicOrbit`,
  `Papers.arxiv_2305_13900.distSq_eq_trueDistSq`,
  `Papers.arxiv_2305_13900.isCriticalPoint_iff_inter_or_parallel_orthog`,
  `Papers.arxiv_2305_13900.planar_parallel_not_critical_counterexample`
* `Papers.arxiv_2305_13900.inner_pos_planarTangent_eq_zero_of_isCircular`,
  `Papers.arxiv_2305_13900.inner_pos_planarScaledTangent_eq`,
  `Papers.arxiv_2305_13900.card_planar_circular_elliptic_criticalPoints_le_six`,
  `Papers.arxiv_2305_13900.card_planar_elliptic_circular_criticalPoints_le_six`

## Source correspondence

* `kepdist_new.tex`, Section 7,
  `kepdist_new.tex:1638-1688`.

## Formalization Notes

* Section 7 (`kepdist_new.tex:1644-1651`, `arXiv:2305.13900v2`) states informally that `(f₁, f₂)`
  is a critical point of `d²` "iff `d²(f₁, f₂) = 0` or the tangent vectors `τ₁(f₁), τ₂(f₂)` are
  parallel", whereas lines 1722–1725 state the exact characterization requiring `τ₁(f₁)` and
  `τ₂(f₂)` to be parallel and orthogonal to `X₂(f₂) - X₁(f₁)`. Theorem
  `planar_parallel_not_critical_counterexample` exhibits coplanar elliptic and circular orbits
  with parallel tangents that do not form a critical point, and
  `isCriticalPoint_iff_inter_or_parallel_orthog` proves the exact equivalence.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_13900

open Real Polynomial EuclideanGeometry

/-! ### Coplanar Conics, Rotation, and Bridge to 3D `ConicOrbit` -/

/-- Embedding of a `ConfocalPlanarConic` into 3D `ConicOrbit` at `incl = 0, node = 0`. -/
def planarToConicOrbit (c : ConfocalPlanarConic) : ConicOrbit :=
  ⟨c.q, c.e, 0, 0, c.argPeri⟩

theorem planarToConicOrbit_def (c : ConfocalPlanarConic) :
    planarToConicOrbit c = ⟨c.q, c.e, 0, 0, c.argPeri⟩ := by rfl

@[simp]
theorem planarToConicOrbit_q (c : ConfocalPlanarConic) : (planarToConicOrbit c).q = c.q := by
  rfl

@[simp]
theorem planarToConicOrbit_e (c : ConfocalPlanarConic) : (planarToConicOrbit c).e = c.e := by
  rfl

@[simp]
theorem planarToConicOrbit_incl (c : ConfocalPlanarConic) :
    (planarToConicOrbit c).incl = 0 := by rfl

@[simp]
theorem planarToConicOrbit_node (c : ConfocalPlanarConic) :
    (planarToConicOrbit c).node = 0 := by rfl

@[simp]
theorem planarToConicOrbit_argPeri (c : ConfocalPlanarConic) :
    (planarToConicOrbit c).argPeri = c.argPeri := by rfl

@[simp]
theorem planarToConicOrbit_param (c : ConfocalPlanarConic) :
    (planarToConicOrbit c).param = c.param := by
  rw [ConicOrbit.param_def, ConfocalPlanarConic.param_def, planarToConicOrbit_q,
    planarToConicOrbit_e]

theorem planarToConicOrbit_isValid_iff (c : ConfocalPlanarConic) :
    (planarToConicOrbit c).IsValid ↔ c.IsNondegenerate := by
  simp [ConicOrbit.isValid_iff, ConfocalPlanarConic.isNondegenerate_iff]

/-- In-plane rotation of a `ConfocalPlanarConic` by angle `θ`. -/
def planarRotate (c : ConfocalPlanarConic) (θ : ℝ) : ConfocalPlanarConic :=
  ⟨c.q, c.e, c.argPeri + θ⟩

theorem planarRotate_def (c : ConfocalPlanarConic) (θ : ℝ) :
    planarRotate c θ = ⟨c.q, c.e, c.argPeri + θ⟩ := by rfl

@[simp]
theorem planarRotate_q (c : ConfocalPlanarConic) (θ : ℝ) : (planarRotate c θ).q = c.q := by
  rfl

@[simp]
theorem planarRotate_e (c : ConfocalPlanarConic) (θ : ℝ) : (planarRotate c θ).e = c.e := by
  rfl

@[simp]
theorem planarRotate_argPeri (c : ConfocalPlanarConic) (θ : ℝ) :
    (planarRotate c θ).argPeri = c.argPeri + θ := by rfl

@[simp]
theorem planarRotate_param (c : ConfocalPlanarConic) (θ : ℝ) :
    (planarRotate c θ).param = c.param := by
  rw [ConfocalPlanarConic.param_def, ConfocalPlanarConic.param_def, planarRotate_q,
    planarRotate_e]

theorem planarRotate_isElliptic_iff (c : ConfocalPlanarConic) (θ : ℝ) :
    (planarRotate c θ).IsElliptic ↔ c.IsElliptic := by
  simp [ConfocalPlanarConic.isElliptic_iff]

theorem planarRotate_isNonCircularElliptic_iff (c : ConfocalPlanarConic) (θ : ℝ) :
    (planarRotate c θ).IsNonCircularElliptic ↔ c.IsNonCircularElliptic := by
  simp [ConfocalPlanarConic.isNonCircularElliptic_iff]

/-- Simultaneous in-plane rotation preserves equality of eccentricity vectors. -/
theorem planarRotate_eccVec_eq_iff (c₁ c₂ : ConfocalPlanarConic) (θ : ℝ) :
    (planarRotate c₁ θ).eccVec = (planarRotate c₂ θ).eccVec ↔ c₁.eccVec = c₂.eccVec := by
  have hrot : ∀ {a b : ConfocalPlanarConic} (φ : ℝ),
      a.eccVec = b.eccVec → (planarRotate a φ).eccVec = (planarRotate b φ).eccVec := by
    intro a b φ hab
    have h0 : a.e * Real.cos a.argPeri = b.e * Real.cos b.argPeri := by
      simpa [ConfocalPlanarConic.eccVec_zero] using
        congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hab
    have h1 : a.e * Real.sin a.argPeri = b.e * Real.sin b.argPeri := by
      simpa [ConfocalPlanarConic.eccVec_one] using
        congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hab
    ext i; fin_cases i
    · simp only [Fin.zero_eta, ConfocalPlanarConic.eccVec_zero, planarRotate_e,
        planarRotate_argPeri, Real.cos_add]
      linear_combination Real.cos φ * h0 - Real.sin φ * h1
    · simp only [Fin.mk_one, ConfocalPlanarConic.eccVec_one, planarRotate_e,
        planarRotate_argPeri, Real.sin_add]
      linear_combination Real.sin φ * h0 + Real.cos φ * h1
  refine ⟨fun h ↦ ?_, hrot θ⟩
  have hback := hrot (-θ) h
  have hc₁ : planarRotate (planarRotate c₁ θ) (-θ) = c₁ := by ext <;> simp
  have hc₂ : planarRotate (planarRotate c₂ θ) (-θ) = c₂ := by ext <;> simp
  rwa [hc₁, hc₂] at hback

/-- Vanishing of `ConfocalPlanarConic.distSq` characterizes trajectory intersections. -/
@[simp]
theorem distSq_eq_zero_iff (c₁ c₂ : ConfocalPlanarConic) (f₁ f₂ : ℝ) :
    ConfocalPlanarConic.distSq c₁ c₂ f₁ f₂ = 0 ↔ c₁.pos f₁ = c₂.pos f₂ := by
  rw [ConfocalPlanarConic.distSq_def, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero]

/-- Exact 3D-to-2D position bridge: `truePos (planarToConicOrbit c) f` embeds `c.pos f` in the
`z = 0` plane. -/
theorem truePos_planarToConicOrbit (c : ConfocalPlanarConic) (f : ℝ) :
    truePos (planarToConicOrbit c) f = !₂[c.pos f 0, c.pos f 1, 0] := by
  ext i
  fin_cases i
  · rw [Fin.zero_eta]
    have hrhs : (!₂[c.pos f 0, c.pos f 1, 0] : EuclideanSpace ℝ (Fin 3)) 0 = c.pos f 0 := by
      simp
    rw [hrhs, truePos_def, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul,
      smul_eq_mul, trueX_def, trueY_def, trueRadius_def, planarToConicOrbit_param,
      planarToConicOrbit_e, planarToConicOrbit_incl, planarToConicOrbit_node,
      planarToConicOrbit_argPeri, perifocalP_zero, perifocalQ_zero, Real.cos_zero,
      Real.sin_zero, ConfocalPlanarConic.pos_zero, Real.cos_add]
    ring
  · rw [Fin.mk_one]
    have hrhs : (!₂[c.pos f 0, c.pos f 1, 0] : EuclideanSpace ℝ (Fin 3)) 1 = c.pos f 1 := by
      simp
    rw [hrhs, truePos_def, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul,
      smul_eq_mul, trueX_def, trueY_def, trueRadius_def, planarToConicOrbit_param,
      planarToConicOrbit_e, planarToConicOrbit_incl, planarToConicOrbit_node,
      planarToConicOrbit_argPeri, perifocalP_one, perifocalQ_one, Real.cos_zero,
      Real.sin_zero, ConfocalPlanarConic.pos_one, Real.sin_add]
    ring
  · simp [truePos_def]

/-- Exact squared-distance bridge between 2D `ConfocalPlanarConic.distSq` and 3D `trueDistSq`. -/
theorem distSq_eq_trueDistSq (c₁ c₂ : ConfocalPlanarConic) (f₁ f₂ : ℝ) :
    ConfocalPlanarConic.distSq c₁ c₂ f₁ f₂ =
      trueDistSq (planarToConicOrbit c₁) (planarToConicOrbit c₂) f₁ f₂ := by
  rw [ConfocalPlanarConic.distSq_def, trueDistSq_def, ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, truePos_planarToConicOrbit, truePos_planarToConicOrbit,
    PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_three]
  simp

/-- Simultaneous in-plane rotation preserves `ConfocalPlanarConic.distSq`. -/
theorem distSq_rotate (c₁ c₂ : ConfocalPlanarConic) (θ f₁ f₂ : ℝ) :
    ConfocalPlanarConic.distSq (planarRotate c₁ θ) (planarRotate c₂ θ) f₁ f₂ =
      ConfocalPlanarConic.distSq c₁ c₂ f₁ f₂ := by
  rw [ConfocalPlanarConic.distSq_def, ConfocalPlanarConic.distSq_def,
    ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, PiLp.inner_apply,
    PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [PiLp.sub_apply, RCLike.inner_apply, conj_trivial, ConfocalPlanarConic.pos_zero,
    ConfocalPlanarConic.pos_one, planarRotate_param, planarRotate_e, planarRotate_argPeri]
  have ha₁ : f₁ + (c₁.argPeri + θ) = (f₁ + c₁.argPeri) + θ := by ring
  have ha₂ : f₂ + (c₂.argPeri + θ) = (f₂ + c₂.argPeri) + θ := by ring
  rw [ha₁, ha₂, Real.cos_add (f₁ + c₁.argPeri) θ, Real.sin_add (f₁ + c₁.argPeri) θ,
    Real.cos_add (f₂ + c₂.argPeri) θ, Real.sin_add (f₂ + c₂.argPeri) θ]
  have hsq : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  set r₁ := c₁.param / (1 + c₁.e * Real.cos f₁)
  set r₂ := c₂.param / (1 + c₂.e * Real.cos f₂)
  linear_combination
    ((r₁ * Real.cos (f₁ + c₁.argPeri) - r₂ * Real.cos (f₂ + c₂.argPeri)) ^ 2 +
     (r₁ * Real.sin (f₁ + c₁.argPeri) - r₂ * Real.sin (f₂ + c₂.argPeri)) ^ 2) * hsq

/-! ### Planar Tangents and Critical-Point Identities -/

/-- Actual tangent vector `τ(f) = ∂X/∂f` to a planar conic at true anomaly `f`. -/
def planarTangent (c : ConfocalPlanarConic) (f : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  deriv c.pos f

theorem planarTangent_def (c : ConfocalPlanarConic) (f : ℝ) :
    planarTangent c f = deriv c.pos f := by rfl

/-- Scaled polynomial-numerator tangent vector
`(-sin(f + ω) - e sin ω, cos(f + ω) + e cos ω)` in `EuclideanSpace ℝ (Fin 2)`. -/
def planarScaledTangent (c : ConfocalPlanarConic) (f : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[-Real.sin (f + c.argPeri) - c.e * Real.sin c.argPeri,
     Real.cos (f + c.argPeri) + c.e * Real.cos c.argPeri]

theorem planarScaledTangent_def (c : ConfocalPlanarConic) (f : ℝ) :
    planarScaledTangent c f =
      !₂[-Real.sin (f + c.argPeri) - c.e * Real.sin c.argPeri,
         Real.cos (f + c.argPeri) + c.e * Real.cos c.argPeri] := by rfl

@[simp]
theorem planarScaledTangent_zero (c : ConfocalPlanarConic) (f : ℝ) :
    planarScaledTangent c f 0 = -Real.sin (f + c.argPeri) - c.e * Real.sin c.argPeri := by
  simp [planarScaledTangent_def]

@[simp]
theorem planarScaledTangent_one (c : ConfocalPlanarConic) (f : ℝ) :
    planarScaledTangent c f 1 = Real.cos (f + c.argPeri) + c.e * Real.cos c.argPeri := by
  simp [planarScaledTangent_def]

private lemma hasDerivAt_planarPos_coord0 {c : ConfocalPlanarConic} {f : ℝ}
    (hf : 1 + c.e * Real.cos f ≠ 0) :
    HasDerivAt (fun x ↦ c.pos x 0)
      ((c.param / (1 + c.e * Real.cos f) ^ 2) * planarScaledTangent c f 0) f := by
  have hr : HasDerivAt (fun x ↦ c.param / (1 + c.e * Real.cos x))
      (c.param * c.e * Real.sin f / (1 + c.e * Real.cos f) ^ 2) f := by
    have hrad : trueRadius (planarToConicOrbit c) =
        fun x ↦ c.param / (1 + c.e * Real.cos x) := by
      funext x; simp [trueRadius_def]
    simpa [hrad] using (hasDerivAt_trueRadius (o := planarToConicOrbit c) hf)
  have hc : HasDerivAt (fun x ↦ Real.cos (x + c.argPeri)) (-Real.sin (f + c.argPeri)) f := by
    have hfn : (fun x ↦ Real.cos (x + c.argPeri)) =
        fun x ↦ Real.cos x * Real.cos c.argPeri - Real.sin x * Real.sin c.argPeri := by
      funext x; exact Real.cos_add x c.argPeri
    rw [hfn, Real.sin_add]
    exact (((Real.hasDerivAt_cos f).mul_const _).sub
      ((Real.hasDerivAt_sin f).mul_const _)).congr_deriv (by ring)
  have hfn : (fun x ↦ c.pos x 0) =
      fun x ↦ (c.param / (1 + c.e * Real.cos x)) * Real.cos (x + c.argPeri) := by
    funext x; exact ConfocalPlanarConic.pos_zero c x
  rw [hfn]
  refine (hr.mul hc).congr_deriv ?_
  rw [planarScaledTangent_zero]
  have hsin : Real.sin c.argPeri = Real.sin ((f + c.argPeri) - f) := by
    congr 1; ring
  rw [hsin, Real.sin_sub]
  field_simp [hf]
  ring

private lemma hasDerivAt_planarPos_coord1 {c : ConfocalPlanarConic} {f : ℝ}
    (hf : 1 + c.e * Real.cos f ≠ 0) :
    HasDerivAt (fun x ↦ c.pos x 1)
      ((c.param / (1 + c.e * Real.cos f) ^ 2) * planarScaledTangent c f 1) f := by
  have hr : HasDerivAt (fun x ↦ c.param / (1 + c.e * Real.cos x))
      (c.param * c.e * Real.sin f / (1 + c.e * Real.cos f) ^ 2) f := by
    have hrad : trueRadius (planarToConicOrbit c) =
        fun x ↦ c.param / (1 + c.e * Real.cos x) := by
      funext x; simp [trueRadius_def]
    simpa [hrad] using (hasDerivAt_trueRadius (o := planarToConicOrbit c) hf)
  have hs : HasDerivAt (fun x ↦ Real.sin (x + c.argPeri)) (Real.cos (f + c.argPeri)) f := by
    have hfn : (fun x ↦ Real.sin (x + c.argPeri)) =
        fun x ↦ Real.sin x * Real.cos c.argPeri + Real.cos x * Real.sin c.argPeri := by
      funext x; exact Real.sin_add x c.argPeri
    rw [hfn, Real.cos_add]
    exact (((Real.hasDerivAt_sin f).mul_const _).add
      ((Real.hasDerivAt_cos f).mul_const _)).congr_deriv (by ring)
  have hfn : (fun x ↦ c.pos x 1) =
      fun x ↦ (c.param / (1 + c.e * Real.cos x)) * Real.sin (x + c.argPeri) := by
    funext x; exact ConfocalPlanarConic.pos_one c x
  rw [hfn]
  refine (hr.mul hs).congr_deriv ?_
  rw [planarScaledTangent_one]
  have hcos : Real.cos c.argPeri = Real.cos ((f + c.argPeri) - f) := by
    congr 1; ring
  rw [hcos, Real.cos_sub]
  field_simp [hf]
  ring

/-- Derivative of `c.pos` at `f` when `1 + c.e * cos f ≠ 0`, relating the true derivative to
`planarScaledTangent c f` by the positive radial factor `p / (1 + e cos f)²`. -/
theorem hasDerivAt_planarPos {c : ConfocalPlanarConic} {f : ℝ} (hf : 1 + c.e * Real.cos f ≠ 0) :
    HasDerivAt c.pos
      ((c.param / (1 + c.e * Real.cos f) ^ 2) • planarScaledTangent c f) f := by
  have hdecomp : c.pos =
      fun x ↦ c.pos x 0 • (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) +
        c.pos x 1 • (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) := by
    funext x; ext i; fin_cases i <;> simp
  rw [hdecomp]
  have h0 := (hasDerivAt_planarPos_coord0 hf).smul_const (!₂[1, 0] : EuclideanSpace ℝ (Fin 2))
  have h1 := (hasDerivAt_planarPos_coord1 hf).smul_const (!₂[0, 1] : EuclideanSpace ℝ (Fin 2))
  refine (h0.add h1).congr_deriv ?_
  ext i; fin_cases i <;> simp

/-- Explicit formula for `planarTangent c f` as a scalar multiple of `planarScaledTangent c f`. -/
theorem planarTangent_eq_smul_planarScaledTangent {c : ConfocalPlanarConic} {f : ℝ}
    (hf : 1 + c.e * Real.cos f ≠ 0) :
    planarTangent c f = (c.param / (1 + c.e * Real.cos f) ^ 2) • planarScaledTangent c f := by
  rw [planarTangent_def]
  exact (hasDerivAt_planarPos hf).deriv

/-- Squared Euclidean norm `‖planarScaledTangent c f‖² = 1 + 2 e cos f + e²`. -/
theorem norm_planarScaledTangent_sq (c : ConfocalPlanarConic) (f : ℝ) :
    ‖planarScaledTangent c f‖ ^ 2 = 1 + 2 * c.e * Real.cos f + c.e ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, planarScaledTangent_zero, planarScaledTangent_one]
  have h1 : Real.cos (f + c.argPeri) ^ 2 + Real.sin (f + c.argPeri) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq (f + c.argPeri)
  have h2 : Real.cos c.argPeri ^ 2 + Real.sin c.argPeri ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq c.argPeri
  have hcf : Real.cos f = Real.cos ((f + c.argPeri) - c.argPeri) := by congr 1; ring
  rw [hcf, Real.cos_sub]
  linear_combination h1 + c.e ^ 2 * h2

/-- For `0 ≤ e < 1`, `‖planarScaledTangent c f‖²` is strictly positive at every `f`. -/
theorem norm_planarScaledTangent_sq_pos {c : ConfocalPlanarConic} (he0 : 0 ≤ c.e) (he1 : c.e < 1)
    (f : ℝ) : 0 < ‖planarScaledTangent c f‖ ^ 2 := by
  rw [norm_planarScaledTangent_sq]
  have hcos : -1 ≤ Real.cos f := Real.neg_one_le_cos f
  nlinarith [sq_pos_of_pos (sub_pos.mpr he1)]

/-- For `0 ≤ e < 1`, `planarScaledTangent c f` never vanishes. -/
theorem planarScaledTangent_ne_zero {c : ConfocalPlanarConic} (he0 : 0 ≤ c.e) (he1 : c.e < 1)
    (f : ℝ) : planarScaledTangent c f ≠ 0 := by
  intro h0
  have hpos := norm_planarScaledTangent_sq_pos he0 he1 f
  rw [h0, norm_zero, zero_pow two_ne_zero] at hpos
  exact lt_irrefl 0 hpos

/-- On any elliptic planar conic, the tangent vector `planarTangent c f` is everywhere nonzero. -/
theorem planarTangent_ne_zero {c : ConfocalPlanarConic} (hc : c.IsElliptic) (f : ℝ) :
    planarTangent c f ≠ 0 := by
  have he := (ConfocalPlanarConic.isElliptic_iff c).mp hc
  have hden : 0 < 1 + c.e * Real.cos f := hc.one_add_e_mul_cos_pos f
  rw [planarTangent_eq_smul_planarScaledTangent hden.ne']
  exact smul_ne_zero (div_pos hc.isNondegenerate.param_pos (sq_pos_of_pos hden)).ne'
    (planarScaledTangent_ne_zero he.2.1 he.2.2 f)

/-- Exact equivalence between `ConfocalPlanarConic.IsCriticalPoint` and vanishing partial
derivatives of 3D `trueDistSq` on embedded coplanar `ConicOrbit`s. -/
theorem isCriticalPoint_iff_trueDistSq (c₁ c₂ : ConfocalPlanarConic) (f₁ f₂ : ℝ) :
    ConfocalPlanarConic.IsCriticalPoint c₁ c₂ f₁ f₂ ↔
      deriv (fun x ↦ trueDistSq (planarToConicOrbit c₁) (planarToConicOrbit c₂) x f₂) f₁ = 0 ∧
        deriv (fun y ↦ trueDistSq (planarToConicOrbit c₁) (planarToConicOrbit c₂) f₁ y) f₂ =
          0 := by
  simp_rw [← distSq_eq_trueDistSq, ConfocalPlanarConic.isCriticalPoint_iff]

/-- Simultaneous in-plane rotation preserves `ConfocalPlanarConic.IsCriticalPoint`. -/
theorem isCriticalPoint_rotate_iff (c₁ c₂ : ConfocalPlanarConic) (θ f₁ f₂ : ℝ) :
    ConfocalPlanarConic.IsCriticalPoint (planarRotate c₁ θ) (planarRotate c₂ θ) f₁ f₂ ↔
      ConfocalPlanarConic.IsCriticalPoint c₁ c₂ f₁ f₂ := by
  simp_rw [ConfocalPlanarConic.isCriticalPoint_iff, distSq_rotate]

/-- Partial derivative of `ConfocalPlanarConic.distSq c₁ c₂ · f₂` with respect to `f₁` as
`2 ⟪τ₁, X₁ - X₂⟫`. -/
theorem hasDerivAt_distSq_left {c₁ c₂ : ConfocalPlanarConic} {f₁ f₂ : ℝ}
    (hf₁ : 1 + c₁.e * Real.cos f₁ ≠ 0) :
    HasDerivAt (fun x ↦ ConfocalPlanarConic.distSq c₁ c₂ x f₂)
      (2 * inner ℝ (planarTangent c₁ f₁) (c₁.pos f₁ - c₂.pos f₂)) f₁ := by
  have hfn : (fun x ↦ ConfocalPlanarConic.distSq c₁ c₂ x f₂) =
      fun x ↦ (c₁.pos x 0 - c₂.pos f₂ 0) ^ 2 + (c₁.pos x 1 - c₂.pos f₂ 1) ^ 2 := by
    funext x
    rw [ConfocalPlanarConic.distSq_def, ← real_inner_self_eq_norm_sq, PiLp.inner_apply,
      Fin.sum_univ_two]
    simp only [PiLp.sub_apply, RCLike.inner_apply, conj_trivial]; ring
  rw [hfn]
  have hd0 := ((hasDerivAt_planarPos_coord0 hf₁).sub_const (c₂.pos f₂ 0)).pow 2
  have hd1 := ((hasDerivAt_planarPos_coord1 hf₁).sub_const (c₂.pos f₂ 1)).pow 2
  refine (hd0.add hd1).congr_deriv ?_
  rw [planarTangent_eq_smul_planarScaledTangent hf₁, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, RCLike.inner_apply, conj_trivial]
  ring

/-- Partial derivative of `ConfocalPlanarConic.distSq c₁ c₂ f₁ ·` with respect to `f₂` as
`-2 ⟪τ₂, X₁ - X₂⟫`. -/
theorem hasDerivAt_distSq_right {c₁ c₂ : ConfocalPlanarConic} {f₁ f₂ : ℝ}
    (hf₂ : 1 + c₂.e * Real.cos f₂ ≠ 0) :
    HasDerivAt (fun y ↦ ConfocalPlanarConic.distSq c₁ c₂ f₁ y)
      (-2 * inner ℝ (planarTangent c₂ f₂) (c₁.pos f₁ - c₂.pos f₂)) f₂ := by
  have hfn : (fun y ↦ ConfocalPlanarConic.distSq c₁ c₂ f₁ y) =
      fun y ↦ (c₁.pos f₁ 0 - c₂.pos y 0) ^ 2 + (c₁.pos f₁ 1 - c₂.pos y 1) ^ 2 := by
    funext y
    rw [ConfocalPlanarConic.distSq_def, ← real_inner_self_eq_norm_sq, PiLp.inner_apply,
      Fin.sum_univ_two]
    simp only [PiLp.sub_apply, RCLike.inner_apply, conj_trivial]; ring
  rw [hfn]
  have hd0 := ((hasDerivAt_planarPos_coord0 hf₂).const_sub (c₁.pos f₁ 0)).pow 2
  have hd1 := ((hasDerivAt_planarPos_coord1 hf₂).const_sub (c₁.pos f₁ 1)).pow 2
  refine (hd0.add hd1).congr_deriv ?_
  rw [planarTangent_eq_smul_planarScaledTangent hf₂, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, RCLike.inner_apply, conj_trivial]
  ring

/-- Inner-product characterization of `ConfocalPlanarConic.IsCriticalPoint` when both radial
denominators are nonzero. -/
theorem isCriticalPoint_iff_inner_eq_zero {c₁ c₂ : ConfocalPlanarConic} {f₁ f₂ : ℝ}
    (hf₁ : 1 + c₁.e * Real.cos f₁ ≠ 0) (hf₂ : 1 + c₂.e * Real.cos f₂ ≠ 0) :
    ConfocalPlanarConic.IsCriticalPoint c₁ c₂ f₁ f₂ ↔
      inner ℝ (planarTangent c₁ f₁) (c₁.pos f₁ - c₂.pos f₂) = 0 ∧
        inner ℝ (planarTangent c₂ f₂) (c₁.pos f₁ - c₂.pos f₂) = 0 := by
  rw [ConfocalPlanarConic.isCriticalPoint_iff, (hasDerivAt_distSq_left hf₁).deriv,
    (hasDerivAt_distSq_right hf₂).deriv]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- Collinearity (parallelism) predicate `u₀ v₁ - u₁ v₀ = 0` for vectors in
`EuclideanSpace ℝ (Fin 2)`. -/
def AreParallel2D (u v : EuclideanSpace ℝ (Fin 2)) : Prop :=
  u 0 * v 1 - u 1 * v 0 = 0

@[simp]
theorem areParallel2D_iff (u v : EuclideanSpace ℝ (Fin 2)) :
    AreParallel2D u v ↔ u 0 * v 1 - u 1 * v 0 = 0 := by rfl

theorem areParallel2D_symm {u v : EuclideanSpace ℝ (Fin 2)} (h : AreParallel2D u v) :
    AreParallel2D v u := by
  rw [areParallel2D_iff] at h ⊢; linarith

/-- For nonzero `v`, `AreParallel2D u v` holds iff `u` is a scalar multiple of `v`. -/
theorem areParallel2D_iff_exists_smul {u v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) :
    AreParallel2D u v ↔ ∃ s : ℝ, u = s • v := by
  rw [areParallel2D_iff]
  constructor
  · intro hpar
    by_cases hv0 : v 0 ≠ 0
    · refine ⟨u 0 / v 0, ?_⟩
      ext i; fin_cases i
      · simp [div_mul_cancel₀ _ hv0]
      · simp only [Fin.mk_one, PiLp.smul_apply, smul_eq_mul]
        field_simp [hv0]; linarith
    · push Not at hv0
      have hv1 : v 1 ≠ 0 := by
        intro hv1; apply hv; ext i; fin_cases i <;> assumption
      refine ⟨u 1 / v 1, ?_⟩
      ext i; fin_cases i
      · simp only [Fin.zero_eta, PiLp.smul_apply, smul_eq_mul, hv0, mul_zero]
        rw [hv0, mul_zero, sub_zero, mul_eq_zero] at hpar
        exact hpar.resolve_right hv1
      · simp [div_mul_cancel₀ _ hv1]
  · rintro ⟨s, rfl⟩
    simp only [PiLp.smul_apply, smul_eq_mul]; ring

/-! ### Repaired Planar Critical-Point Characterization and Counterexample -/

private lemma areParallel2D_of_inner_eq_zero {u v w : EuclideanSpace ℝ (Fin 2)} (hw : w ≠ 0)
    (hu : inner ℝ u w = 0) (hv : inner ℝ v w = 0) : AreParallel2D u v := by
  rw [PiLp.inner_apply, Fin.sum_univ_two] at hu hv
  simp only [RCLike.inner_apply, conj_trivial] at hu hv
  rw [areParallel2D_iff]
  by_cases hw0 : w 0 ≠ 0
  · apply mul_right_cancel₀ hw0
    linear_combination v 1 * hu - u 1 * hv
  · push Not at hw0
    have hw1 : w 1 ≠ 0 := by
      intro hw1; apply hw; ext i; fin_cases i <;> assumption
    apply mul_right_cancel₀ hw1
    linear_combination -v 0 * hu + u 0 * hv

private lemma inner_eq_zero_of_areParallel2D {u v w : EuclideanSpace ℝ (Fin 2)} (hu : u ≠ 0)
    (hpar : AreParallel2D u v) (huw : inner ℝ u w = 0) : inner ℝ v w = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two] at huw ⊢
  simp only [RCLike.inner_apply, conj_trivial] at huw ⊢
  rw [areParallel2D_iff] at hpar
  have hsq : u 0 ^ 2 + u 1 ^ 2 ≠ 0 := by
    have hnorm : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
    rwa [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two,
      RCLike.inner_apply, RCLike.inner_apply, conj_trivial, conj_trivial, ← sq, ← sq] at hnorm
  apply mul_left_cancel₀ hsq
  linear_combination (u 0 * v 0 + u 1 * v 1) * huw - (u 1 * w 0 - u 0 * w 1) * hpar

/-- Necessity of intersection or parallel tangents: at any critical point of
`ConfocalPlanarConic.distSq` with nonvanishing radial denominators, either `distSq = 0` or
`τ₁` and `τ₂` are parallel. -/
theorem distSq_eq_zero_or_areParallel2D_of_isCriticalPoint {c₁ c₂ : ConfocalPlanarConic}
    {f₁ f₂ : ℝ} (hf₁ : 1 + c₁.e * Real.cos f₁ ≠ 0) (hf₂ : 1 + c₂.e * Real.cos f₂ ≠ 0)
    (hcrit : ConfocalPlanarConic.IsCriticalPoint c₁ c₂ f₁ f₂) :
    ConfocalPlanarConic.distSq c₁ c₂ f₁ f₂ = 0 ∨
      AreParallel2D (planarTangent c₁ f₁) (planarTangent c₂ f₂) := by
  by_cases hd : ConfocalPlanarConic.distSq c₁ c₂ f₁ f₂ = 0
  · exact Or.inl hd
  · right
    rw [isCriticalPoint_iff_inner_eq_zero hf₁ hf₂] at hcrit
    have hw : c₁.pos f₁ - c₂.pos f₂ ≠ 0 := by
      rw [sub_ne_zero]; exact mt (distSq_eq_zero_iff c₁ c₂ f₁ f₂).mpr hd
    exact areParallel2D_of_inner_eq_zero hw hcrit.1 hcrit.2

/-- Exact planar critical-point characterization (Section 7, lines 1722–1725): when both radial
denominators are nonzero and `planarTangent c₁ f₁ ≠ 0`, `(f₁, f₂)` is a critical point iff either
the trajectories intersect (`distSq = 0`) or `τ₁, τ₂` are parallel and orthogonal to
`X₁(f₁) - X₂(f₂)`. -/
theorem isCriticalPoint_iff_inter_or_parallel_orthog {c₁ c₂ : ConfocalPlanarConic} {f₁ f₂ : ℝ}
    (hf₁ : 1 + c₁.e * Real.cos f₁ ≠ 0) (hf₂ : 1 + c₂.e * Real.cos f₂ ≠ 0)
    (hτ₁ : planarTangent c₁ f₁ ≠ 0) :
    ConfocalPlanarConic.IsCriticalPoint c₁ c₂ f₁ f₂ ↔
      ConfocalPlanarConic.distSq c₁ c₂ f₁ f₂ = 0 ∨
        (AreParallel2D (planarTangent c₁ f₁) (planarTangent c₂ f₂) ∧
          inner ℝ (planarTangent c₁ f₁) (c₁.pos f₁ - c₂.pos f₂) = 0) := by
  constructor
  · intro hcrit
    rcases distSq_eq_zero_or_areParallel2D_of_isCriticalPoint hf₁ hf₂ hcrit with
      hd | hpar
    · exact Or.inl hd
    · exact Or.inr ⟨hpar, ((isCriticalPoint_iff_inner_eq_zero hf₁ hf₂).mp hcrit).1⟩
  · rw [isCriticalPoint_iff_inner_eq_zero hf₁ hf₂]
    rintro (hd | ⟨hpar, h1⟩)
    · rw [distSq_eq_zero_iff] at hd
      simp [hd]
    · exact ⟨h1, inner_eq_zero_of_areParallel2D hτ₁ hpar h1⟩

/-- Elliptic specialization of `isCriticalPoint_iff_inter_or_parallel_orthog`. -/
theorem isCriticalPoint_iff_inter_or_parallel_orthog_of_isElliptic
    {c₁ c₂ : ConfocalPlanarConic} (hc₁ : c₁.IsElliptic) (hc₂ : c₂.IsElliptic) (f₁ f₂ : ℝ) :
    ConfocalPlanarConic.IsCriticalPoint c₁ c₂ f₁ f₂ ↔
      ConfocalPlanarConic.distSq c₁ c₂ f₁ f₂ = 0 ∨
        (AreParallel2D (planarTangent c₁ f₁) (planarTangent c₂ f₂) ∧
          inner ℝ (planarTangent c₁ f₁) (c₁.pos f₁ - c₂.pos f₂) = 0) :=
  isCriticalPoint_iff_inter_or_parallel_orthog
    (hc₁.one_add_e_mul_cos_pos f₁).ne'
    (hc₂.one_add_e_mul_cos_pos f₂).ne'
    (planarTangent_ne_zero hc₁ f₁)

/-- Counterexample to the literal sufficiency of parallel tangents alone (Section 7,
`kepdist_new.tex:1644-1651`): for the elliptic orbit `c₁ = ⟨4/7, 3/4, 0⟩` and circular orbit
`c₂ = ⟨1, 0, 0⟩` at `f₁ = π / 2` and `f₂ = arcsin (4 / 5)`, `distSq c₁ c₂ f₁ f₂ = 2 / 5`
and the tangents `τ₁(f₁) = (-1, 3/4)`, `τ₂(f₂) = (-4/5, 3/5)` are parallel, yet `(f₁, f₂)` is
not a critical point (`∂d²/∂f₁ = 3 / 2 ≠ 0`). -/
theorem planar_parallel_not_critical_counterexample :
    let c₁ : ConfocalPlanarConic := ⟨4 / 7, 3 / 4, 0⟩
    let c₂ : ConfocalPlanarConic := ⟨1, 0, 0⟩
    let f₁ : ℝ := Real.pi / 2
    let f₂ : ℝ := Real.arcsin (4 / 5)
    c₁.IsElliptic ∧ c₂.IsCircular ∧ c₂.IsElliptic ∧
      ConfocalPlanarConic.distSq c₁ c₂ f₁ f₂ = 2 / 5 ∧
      AreParallel2D (planarTangent c₁ f₁) (planarTangent c₂ f₂) ∧
      deriv (fun x ↦ ConfocalPlanarConic.distSq c₁ c₂ x f₂) f₁ = 3 / 2 ∧
      ¬ ConfocalPlanarConic.IsCriticalPoint c₁ c₂ f₁ f₂ := by
  dsimp only
  have hc₁ : (⟨4 / 7, 3 / 4, 0⟩ : ConfocalPlanarConic).IsElliptic := by
    rw [ConfocalPlanarConic.isElliptic_iff]; norm_num
  have hc₂ : (⟨1, 0, 0⟩ : ConfocalPlanarConic).IsCircular := by
    rw [ConfocalPlanarConic.isCircular_iff]; norm_num
  have hsin₂ : Real.sin (Real.arcsin (4 / 5)) = 4 / 5 :=
    Real.sin_arcsin (by norm_num) (by norm_num)
  have hcos₂ : Real.cos (Real.arcsin (4 / 5)) = 3 / 5 := by
    rw [Real.cos_arcsin]
    have h9 : (1 : ℝ) - (4 / 5) ^ 2 = (3 / 5) ^ 2 := by norm_num
    rw [h9, Real.sqrt_sq (by norm_num)]
  have hf₁ : 1 + (3 / 4 : ℝ) * Real.cos (Real.pi / 2) ≠ 0 := by
    rw [Real.cos_pi_div_two]; norm_num
  have hf₂ : 1 + (0 : ℝ) * Real.cos (Real.arcsin (4 / 5)) ≠ 0 := by norm_num
  have hdSq : ConfocalPlanarConic.distSq ⟨4 / 7, 3 / 4, 0⟩ ⟨1, 0, 0⟩ (Real.pi / 2)
      (Real.arcsin (4 / 5)) = 2 / 5 := by
    rw [ConfocalPlanarConic.distSq_def, ← real_inner_self_eq_norm_sq, PiLp.inner_apply,
      Fin.sum_univ_two]
    simp only [PiLp.sub_apply, RCLike.inner_apply, conj_trivial, ConfocalPlanarConic.pos_zero,
      ConfocalPlanarConic.pos_one, ConfocalPlanarConic.param_def, add_zero,
      Real.cos_pi_div_two, Real.sin_pi_div_two, hcos₂, hsin₂]
    norm_num
  have hpar : AreParallel2D (planarTangent ⟨4 / 7, 3 / 4, 0⟩ (Real.pi / 2))
      (planarTangent ⟨1, 0, 0⟩ (Real.arcsin (4 / 5))) := by
    rw [planarTangent_eq_smul_planarScaledTangent hf₁,
      planarTangent_eq_smul_planarScaledTangent hf₂, areParallel2D_iff]
    simp only [PiLp.smul_apply, smul_eq_mul, ConfocalPlanarConic.param_def,
      planarScaledTangent_zero, planarScaledTangent_one, add_zero, Real.cos_zero, Real.sin_zero,
      Real.cos_pi_div_two, Real.sin_pi_div_two, hcos₂, hsin₂]
    norm_num
  have hderiv : deriv (fun x ↦ ConfocalPlanarConic.distSq ⟨4 / 7, 3 / 4, 0⟩ ⟨1, 0, 0⟩ x
      (Real.arcsin (4 / 5))) (Real.pi / 2) = 3 / 2 := by
    rw [(hasDerivAt_distSq_left hf₁).deriv,
      planarTangent_eq_smul_planarScaledTangent hf₁, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, RCLike.inner_apply, conj_trivial,
      ConfocalPlanarConic.param_def, planarScaledTangent_zero, planarScaledTangent_one,
      ConfocalPlanarConic.pos_zero, ConfocalPlanarConic.pos_one, add_zero, Real.cos_zero,
      Real.sin_zero, Real.cos_pi_div_two, Real.sin_pi_div_two, hcos₂, hsin₂]
    norm_num
  refine ⟨hc₁, hc₂, hc₂.isElliptic, hdSq, hpar, hderiv, ?_⟩
  rw [ConfocalPlanarConic.isCriticalPoint_iff, hderiv]
  rintro ⟨h0, -⟩; norm_num at h0

/-! ### Circular and Elliptic Coplanar Orbits (`kepdist_new.tex:1651-1688`) -/

/-- Radial-tangent inner product formula `⟪X(f), τ_scaled(f)⟫ = p e sin f / (1 + e cos f)`. -/
theorem inner_pos_planarScaledTangent_eq (c : ConfocalPlanarConic) (f : ℝ) :
    inner ℝ (c.pos f) (planarScaledTangent c f) =
      c.param * c.e * Real.sin f / (1 + c.e * Real.cos f) := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, ConfocalPlanarConic.pos_zero,
    ConfocalPlanarConic.pos_one, planarScaledTangent_zero, planarScaledTangent_one]
  have hsin : Real.sin f = Real.sin ((f + c.argPeri) - c.argPeri) := by congr 1; ring
  rw [hsin, Real.sin_sub]
  rw [div_mul_eq_mul_div]
  ring

/-- On a circular planar orbit (`e = 0`), the position vector is everywhere orthogonal to the
tangent vector. -/
theorem inner_pos_planarTangent_eq_zero_of_isCircular {c : ConfocalPlanarConic}
    (hc : c.IsCircular) (f : ℝ) :
    inner ℝ (c.pos f) (planarTangent c f) = 0 := by
  have hc_e : c.e = 0 := ((ConfocalPlanarConic.isCircular_iff c).mp hc).2
  have hden : 1 + c.e * Real.cos f ≠ 0 := (hc.isElliptic.one_add_e_mul_cos_pos f).ne'
  rw [planarTangent_eq_smul_planarScaledTangent hden, inner_smul_right,
    inner_pos_planarScaledTangent_eq, hc_e]
  simp

private lemma addCircle_coe_eq_of_cos_sin_eq {a b : ℝ}
    (hc : Real.cos a = Real.cos b) (hs : Real.sin a = Real.sin b) :
    (a : AddCircle (2 * Real.pi)) = (b : AddCircle (2 * Real.pi)) := by
  apply AddCircle.injective_toCircle Real.two_pi_pos.ne'
  apply Subtype.ext
  apply Complex.ext
  · simp only [AddCircle.toCircle_apply_mk, div_self Real.two_pi_pos.ne', one_mul,
      Circle.coe_exp, Complex.exp_ofReal_mul_I_re, hc]
  · simp only [AddCircle.toCircle_apply_mk, div_self Real.two_pi_pos.ne', one_mul,
      Circle.coe_exp, Complex.exp_ofReal_mul_I_im, hs]

private lemma cos_eq_one_or_neg_one_of_sin_eq_zero {f : ℝ} (hs : Real.sin f = 0) :
    Real.cos f = 1 ∨ Real.cos f = -1 := by
  have hcs := Real.cos_sq_add_sin_sq f
  rw [hs] at hcs
  exact sq_eq_sq_iff_eq_or_eq_neg.mp (by linarith : Real.cos f ^ 2 = 1 ^ 2)

private lemma isCriticalPoint_swap (c₁ c₂ : ConfocalPlanarConic) (f₁ f₂ : ℝ) :
    ConfocalPlanarConic.IsCriticalPoint c₂ c₁ f₂ f₁ ↔
      ConfocalPlanarConic.IsCriticalPoint c₁ c₂ f₁ f₂ := by
  have hdist : ∀ x y : ℝ,
      ConfocalPlanarConic.distSq c₂ c₁ y x = ConfocalPlanarConic.distSq c₁ c₂ x y := by
    intro x y
    rw [ConfocalPlanarConic.distSq_def, ConfocalPlanarConic.distSq_def, norm_sub_rev]
  simp_rw [ConfocalPlanarConic.isCriticalPoint_iff]
  have h1 : (fun x ↦ ConfocalPlanarConic.distSq c₂ c₁ x f₁) =
      fun x ↦ ConfocalPlanarConic.distSq c₁ c₂ f₁ x := funext fun x ↦ hdist f₁ x
  have h2 : (fun y ↦ ConfocalPlanarConic.distSq c₂ c₁ f₂ y) =
      fun y ↦ ConfocalPlanarConic.distSq c₁ c₂ y f₂ := funext fun y ↦ hdist y f₂
  rw [h1, h2, and_comm]

private lemma torusCriticalPoints_swap (c₁ c₂ : ConfocalPlanarConic) :
    ConfocalPlanarConic.torusCriticalPoints c₁ c₂ =
      Prod.swap '' ConfocalPlanarConic.torusCriticalPoints c₂ c₁ := by
  ext ⟨u₁, u₂⟩
  induction u₁ using QuotientAddGroup.induction_on with | _ f₁ =>
  induction u₂ using QuotientAddGroup.induction_on with | _ f₂ =>
  constructor
  · intro h
    refine ⟨((f₂ : AddCircle (2 * Real.pi)), (f₁ : AddCircle (2 * Real.pi))), ?_, rfl⟩
    rw [ConfocalPlanarConic.mem_torusCriticalPoints_coe_iff, isCriticalPoint_swap]
    exact (ConfocalPlanarConic.mem_torusCriticalPoints_coe_iff c₁ c₂ f₁ f₂).mp h
  · rintro ⟨⟨v₂, v₁⟩, hv, heq⟩
    have hv1 : v₁ = (f₁ : AddCircle (2 * Real.pi)) := congrArg Prod.fst heq
    have hv2 : v₂ = (f₂ : AddCircle (2 * Real.pi)) := congrArg Prod.snd heq
    rw [hv1, hv2, ConfocalPlanarConic.mem_torusCriticalPoints_coe_iff,
      isCriticalPoint_swap] at hv
    exact (ConfocalPlanarConic.mem_torusCriticalPoints_coe_iff c₁ c₂ f₁ f₂).mpr hv

/-- Section 7 (`kepdist_new.tex:1651-1688`): for a non-circular planar ellipse `c₁` and a
coplanar circle `c₂` sharing a focus, the squared Euclidean distance has finitely many critical
points on `(ℝ / 2πℤ)²` and at most `6` (`≤ 4` non-intersection critical points on `sin f₁ = 0`
plus `≤ 2` trajectory intersections). -/
theorem card_planar_circular_elliptic_criticalPoints_le_six
    {c₁ c₂ : ConfocalPlanarConic}
    (hc₁ : c₁.IsNonCircularElliptic) (hc₂ : c₂.IsCircular) :
    (ConfocalPlanarConic.torusCriticalPoints c₁ c₂).Finite ∧
      (ConfocalPlanarConic.torusCriticalPoints c₁ c₂).ncard ≤ 6 := by
  have he₁ := (ConfocalPlanarConic.isNonCircularElliptic_iff c₁).mp hc₁
  have he₂ := (ConfocalPlanarConic.isCircular_iff c₂).mp hc₂
  have hecc : c₁.eccVec ≠ c₂.eccVec := by
    intro h
    have hnorm := congrArg (‖·‖) h
    rw [ConfocalPlanarConic.norm_eccVec_eq_abs_e, ConfocalPlanarConic.norm_eccVec_eq_abs_e,
      abs_of_pos he₁.2.1, he₂.2, abs_zero] at hnorm
    linarith [he₁.2.1]
  obtain ⟨hfin_int, hcard_int⟩ :=
    ConfocalPlanarConic.finite_and_ncard_torusIntersections_le_two
      hc₁.isElliptic hc₂.isElliptic (Or.inr hecc)
  let a₁ : AddCircle (2 * Real.pi) := (0 : ℝ)
  let a₂ : AddCircle (2 * Real.pi) := (Real.pi : ℝ)
  let b₁ : AddCircle (2 * Real.pi) := ((c₁.argPeri - c₂.argPeri : ℝ) : AddCircle (2 * Real.pi))
  let b₂ : AddCircle (2 * Real.pi) :=
    ((c₁.argPeri - c₂.argPeri + Real.pi : ℝ) : AddCircle (2 * Real.pi))
  let S_non : Set (AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi)) :=
    {(a₁, b₁), (a₁, b₂), (a₂, b₁), (a₂, b₂)}
  have hfin_box : S_non.Finite :=
    (((Set.finite_singleton (a₂, b₂)).insert (a₂, b₁)).insert (a₁, b₂)).insert (a₁, b₁)
  have hcard_box : S_non.ncard ≤ 4 := by
    refine (Set.ncard_insert_le _ _).trans ?_
    have h1 : ({(a₁, b₂), (a₂, b₁), (a₂, b₂)} : Set _).ncard ≤ 3 := by
      refine (Set.ncard_insert_le _ _).trans ?_
      have h2 : ({(a₂, b₁), (a₂, b₂)} : Set _).ncard ≤ 2 := by
        refine (Set.ncard_insert_le _ _).trans ?_
        rw [Set.ncard_singleton]
      omega
    omega
  have hsub_non :
      ConfocalPlanarConic.torusCriticalPoints c₁ c₂ \
          ConfocalPlanarConic.torusIntersections c₁ c₂ ⊆ S_non := by
    rintro ⟨u₁, u₂⟩ ⟨hcrit_u, hinter_u⟩
    induction u₁ using QuotientAddGroup.induction_on with | _ f₁ =>
    induction u₂ using QuotientAddGroup.induction_on with | _ f₂ =>
    have hcrit : ConfocalPlanarConic.IsCriticalPoint c₁ c₂ f₁ f₂ :=
      (ConfocalPlanarConic.mem_torusCriticalPoints_coe_iff c₁ c₂ f₁ f₂).mp hcrit_u
    have hd : ConfocalPlanarConic.distSq c₁ c₂ f₁ f₂ ≠ 0 := by
      intro hd0
      apply hinter_u
      rw [ConfocalPlanarConic.mem_torusIntersections_iff, ConfocalPlanarConic.torusPos_coe,
        ConfocalPlanarConic.torusPos_coe]
      exact (distSq_eq_zero_iff c₁ c₂ f₁ f₂).mp hd0
    rcases ((isCriticalPoint_iff_inter_or_parallel_orthog_of_isElliptic
        hc₁.isElliptic hc₂.isElliptic f₁ f₂).mp hcrit).resolve_left hd with ⟨hpar, horth₁⟩
    obtain ⟨s, hs⟩ :=
      (areParallel2D_iff_exists_smul (planarTangent_ne_zero hc₂.isElliptic f₂)).mp hpar
    have horth₂ : inner ℝ (planarTangent c₁ f₁) (c₂.pos f₂) = 0 := by
      rw [hs, inner_smul_left, starRingEnd_apply, star_trivial, real_inner_comm,
        inner_pos_planarTangent_eq_zero_of_isCircular hc₂ f₂, mul_zero]
    have horth_self : inner ℝ (c₁.pos f₁) (planarTangent c₁ f₁) = 0 := by
      rw [real_inner_comm]
      have hsub := inner_sub_right (𝕜 := ℝ) (planarTangent c₁ f₁) (c₁.pos f₁) (c₂.pos f₂)
      linarith
    have hden₁ : 0 < 1 + c₁.e * Real.cos f₁ := hc₁.isElliptic.one_add_e_mul_cos_pos f₁
    have hden₂ : 0 < 1 + c₂.e * Real.cos f₂ := hc₂.isElliptic.one_add_e_mul_cos_pos f₂
    have horth_scaled : inner ℝ (c₁.pos f₁) (planarScaledTangent c₁ f₁) = 0 := by
      rw [planarTangent_eq_smul_planarScaledTangent hden₁.ne', inner_smul_right] at horth_self
      have hk₁ : c₁.param / (1 + c₁.e * Real.cos f₁) ^ 2 ≠ 0 :=
        (div_pos hc₁.isNondegenerate.param_pos (sq_pos_of_pos hden₁)).ne'
      exact (mul_eq_zero.mp horth_self).resolve_left hk₁
    rw [inner_pos_planarScaledTangent_eq] at horth_scaled
    have hsin₁ : Real.sin f₁ = 0 := by
      have hnum : c₁.param * c₁.e * Real.sin f₁ = 0 :=
        (div_eq_zero_iff.mp horth_scaled).resolve_right hden₁.ne'
      exact (mul_eq_zero.mp hnum).resolve_left
        (mul_pos hc₁.isNondegenerate.param_pos he₁.2.1).ne'
    have hcos₁ := cos_eq_one_or_neg_one_of_sin_eq_zero hsin₁
    have hce₁ : Real.cos f₁ + c₁.e ≠ 0 := by
      rcases hcos₁ with hc | hc <;> linarith [he₁.2.1, he₁.2.2]
    have hpar_scaled : AreParallel2D (planarScaledTangent c₁ f₁) (planarScaledTangent c₂ f₂) := by
      rw [planarTangent_eq_smul_planarScaledTangent hden₁.ne',
        planarTangent_eq_smul_planarScaledTangent hden₂.ne', areParallel2D_iff] at hpar
      simp only [PiLp.smul_apply, smul_eq_mul] at hpar
      have hk : (c₁.param / (1 + c₁.e * Real.cos f₁) ^ 2) *
          (c₂.param / (1 + c₂.e * Real.cos f₂) ^ 2) ≠ 0 :=
        mul_ne_zero (div_pos hc₁.isNondegenerate.param_pos (sq_pos_of_pos hden₁)).ne'
          (div_pos hc₂.isNondegenerate.param_pos (sq_pos_of_pos hden₂)).ne'
      rw [areParallel2D_iff]
      apply mul_left_cancel₀ hk
      linear_combination hpar
    have hscaled₁_0 :
        planarScaledTangent c₁ f₁ 0 = -(Real.cos f₁ + c₁.e) * Real.sin c₁.argPeri := by
      rw [planarScaledTangent_zero, Real.sin_add, hsin₁]; ring
    have hscaled₁_1 :
        planarScaledTangent c₁ f₁ 1 = (Real.cos f₁ + c₁.e) * Real.cos c₁.argPeri := by
      rw [planarScaledTangent_one, Real.cos_add, hsin₁]; ring
    have hdet :
        (Real.cos f₁ + c₁.e) * Real.sin (f₂ + c₂.argPeri - c₁.argPeri) = 0 := by
      rw [areParallel2D_iff, hscaled₁_0, hscaled₁_1, planarScaledTangent_zero,
        planarScaledTangent_one, he₂.2] at hpar_scaled
      simp only [zero_mul, sub_zero, add_zero] at hpar_scaled
      rw [Real.sin_sub]
      linear_combination hpar_scaled
    have hsin₂ : Real.sin (f₂ + c₂.argPeri - c₁.argPeri) = 0 :=
      (mul_eq_zero.mp hdet).resolve_left hce₁
    have hcos₂ := cos_eq_one_or_neg_one_of_sin_eq_zero hsin₂
    have hu₁_cases : (f₁ : AddCircle (2 * Real.pi)) = a₁ ∨
        (f₁ : AddCircle (2 * Real.pi)) = a₂ := by
      rcases hcos₁ with hc | hc
      · left; exact addCircle_coe_eq_of_cos_sin_eq
          (hc.trans Real.cos_zero.symm) (hsin₁.trans Real.sin_zero.symm)
      · right; exact addCircle_coe_eq_of_cos_sin_eq
          (hc.trans Real.cos_pi.symm) (hsin₁.trans Real.sin_pi.symm)
    have hshift_cases :
        ((f₂ + c₂.argPeri - c₁.argPeri : ℝ) : AddCircle (2 * Real.pi)) = (0 : ℝ) ∨
          ((f₂ + c₂.argPeri - c₁.argPeri : ℝ) : AddCircle (2 * Real.pi)) = (Real.pi : ℝ) := by
      rcases hcos₂ with hc | hc
      · left; exact addCircle_coe_eq_of_cos_sin_eq
          (hc.trans Real.cos_zero.symm) (hsin₂.trans Real.sin_zero.symm)
      · right; exact addCircle_coe_eq_of_cos_sin_eq
          (hc.trans Real.cos_pi.symm) (hsin₂.trans Real.sin_pi.symm)
    have hu₂_cases : (f₂ : AddCircle (2 * Real.pi)) = b₁ ∨
        (f₂ : AddCircle (2 * Real.pi)) = b₂ := by
      have hf₂_eq : (f₂ : AddCircle (2 * Real.pi)) =
          ((f₂ + c₂.argPeri - c₁.argPeri : ℝ) : AddCircle (2 * Real.pi)) +
            ((c₁.argPeri - c₂.argPeri : ℝ) : AddCircle (2 * Real.pi)) := by
        rw [← AddCircle.coe_add]
        congr 1; ring
      rcases hshift_cases with hs | hs
      · left
        rw [hf₂_eq, hs, AddCircle.coe_zero, zero_add]
      · right
        rw [hf₂_eq, hs, ← AddCircle.coe_add]
        congr 1; ring
    rcases hu₁_cases with hu₁ | hu₁ <;> rcases hu₂_cases with hu₂ | hu₂
    · exact Or.inl (Prod.ext hu₁ hu₂)
    · exact Or.inr (Or.inl (Prod.ext hu₁ hu₂))
    · exact Or.inr (Or.inr (Or.inl (Prod.ext hu₁ hu₂)))
    · exact Or.inr (Or.inr (Or.inr (Prod.ext hu₁ hu₂)))
  have hfin_non :
      (ConfocalPlanarConic.torusCriticalPoints c₁ c₂ \
        ConfocalPlanarConic.torusIntersections c₁ c₂).Finite :=
    hfin_box.subset hsub_non
  have hcard_non :
      (ConfocalPlanarConic.torusCriticalPoints c₁ c₂ \
        ConfocalPlanarConic.torusIntersections c₁ c₂).ncard ≤ 4 :=
    (Set.ncard_le_ncard hsub_non hfin_box).trans hcard_box
  have hsub_all :
      ConfocalPlanarConic.torusCriticalPoints c₁ c₂ ⊆
        (ConfocalPlanarConic.torusCriticalPoints c₁ c₂ \
          ConfocalPlanarConic.torusIntersections c₁ c₂) ∪
          ConfocalPlanarConic.torusIntersections c₁ c₂ :=
    Set.subset_sdiff_union _ _
  refine ⟨(hfin_non.union hfin_int).subset hsub_all, ?_⟩
  calc
    (ConfocalPlanarConic.torusCriticalPoints c₁ c₂).ncard
        ≤ ((ConfocalPlanarConic.torusCriticalPoints c₁ c₂ \
            ConfocalPlanarConic.torusIntersections c₁ c₂) ∪
            ConfocalPlanarConic.torusIntersections c₁ c₂).ncard :=
          Set.ncard_le_ncard hsub_all (hfin_non.union hfin_int)
    _ ≤ (ConfocalPlanarConic.torusCriticalPoints c₁ c₂ \
          ConfocalPlanarConic.torusIntersections c₁ c₂).ncard +
          (ConfocalPlanarConic.torusIntersections c₁ c₂).ncard :=
          Set.ncard_union_le _ _
    _ ≤ 6 := by omega

/-- Symmetric Section 7 bound for a coplanar circle `c₁` and a non-circular planar ellipse `c₂`:
at most `6` squared-distance critical points on `(ℝ / 2πℤ)²`. -/
theorem card_planar_elliptic_circular_criticalPoints_le_six
    {c₁ c₂ : ConfocalPlanarConic}
    (hc₁ : c₁.IsCircular) (hc₂ : c₂.IsNonCircularElliptic) :
    (ConfocalPlanarConic.torusCriticalPoints c₁ c₂).Finite ∧
      (ConfocalPlanarConic.torusCriticalPoints c₁ c₂).ncard ≤ 6 := by
  obtain ⟨hfin, hcard⟩ := card_planar_circular_elliptic_criticalPoints_le_six hc₂ hc₁
  rw [torusCriticalPoints_swap]
  exact ⟨hfin.image Prod.swap,
    (Set.ncard_image_of_injective _ Prod.swap_injective).trans_le hcard⟩

end Papers.arxiv_2305_13900
