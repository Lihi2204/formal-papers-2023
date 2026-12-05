module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmet Kazan, Mustafa Altın, Dae Won Yoon,
   "Timelike General Rotational Surfaces in Minkowski 4-Space with Density", arXiv:2305.18237
   (v1), https://arxiv.org/abs/2305.18237. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.PseudoRiemannian.MinkowskiSpace
public import PaperLib.Geometry.PseudoRiemannian.MovingFrame
public import PaperLib.Geometry.PseudoRiemannian.ParametricHypersurface
public import PaperLib.Geometry.PseudoRiemannian.StationaryWeierstrass

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Timelike General Rotational Surfaces in Minkowski 4-Space: Parametrizations and Frames

This module formalizes the parametrizations, regularity conditions, induced metric, and adapted
pseudo-orthonormal moving frames of Section 2 of *Timelike General Rotational Surfaces in Minkowski
4-Space with Density* (`arXiv:2305.18237v1`, Kazan, Altın, and Yoon, 2023) on canonical
pseudo-Euclidean carriers (`PseudoEuclidean.minkowski31Sign`, `minkowski31Inner`,
`coordPartial`, `secondPartial`, `firstFundForm`, `IsPseudoOrthonormalFrame`, `IsUnitNormalAt`,
`IsNonDegenerateAt`), under standard Lean axioms.

## Main declarations

- `RotType`, `RotType.sign`, `RotType.toNat`, `RotType.other`: index distinguishing first-type
  ($\mathcal{S}_1$, $\varepsilon = -1$) and second-type ($\mathcal{S}_2$, $\varepsilon = +1$)
  rotational surfaces and normal frame indices.
- `meridianCurve`, `rotSurface`, `rotSurface1`, `rotSurface2`: meridian plane curves $c_1, c_2$
  and parametrizations $X_1, X_2$ of $\mathcal{S}_1, \mathcal{S}_2$ in $\mathbb{E}_1^4$.
- `IsRotRegularAt`, `IsRotRegularOn`, `firstCoeffE`, `firstCoeffG`, `speedFactor`, `radiusFactor`,
  `firstFundForm_rotSurface`, `det_firstFundForm_rotSurface_neg`, `isNonDegenerateAt_rotSurface`:
  regularity, causal character of meridian curves and induced metric, and first fundamental form.
- `rotTangent1`, `rotTangent2`, `rotNormal1`, `rotNormal2`, `rotNormal`, `rotFrameSign`,
  `rotFrame`, `isPseudoOrthonormalFrame_rotFrame`, `isUnitNormalAt_rotNormal`, `causal_rotFrame`:
  adapted pseudo-orthonormal moving frames along $\mathcal{S}_1$ and $\mathcal{S}_2$.

## Source correspondence

- Equations `(s1)`–`(s4)`: `meridianCurve`, `rotSurface1`, `IsRotRegularAt`, `rotTangent1`,
  `rotTangent2`, `rotNormal1`, `rotNormal2` for `RotType.first`.
- Equations `(s5)`–`(s8)`: `meridianCurve`, `rotSurface2`, `IsRotRegularAt`, `rotTangent1`,
  `rotTangent2`, `rotNormal1`, `rotNormal2` for `RotType.second`.
-/

@[expose] public section

open PseudoEuclidean Real Matrix
open scoped ContDiff

namespace Papers.arxiv_2305_18237

noncomputable section

/-! ### 1. Surface Type Index, Meridian Curves, and Rotational Parametrizations -/

/-- Index distinguishing first-type (`first`, $i = 1$, $\varepsilon = -1$) and second-type
(`second`, $i = 2$, $\varepsilon = +1$) rotational surfaces and normal frame indices. -/
inductive RotType : Type
  | first : RotType
  | second : RotType
  deriving DecidableEq, Inhabited

namespace RotType

/-- Sign $\varepsilon = (-1)^i \in \{-1, 1\}$ associated with `RotType`. -/
def sign : RotType → ℝ
  | .first => -1
  | .second => 1

/-- Natural index $i \in \{1, 2\}$ associated with `RotType`. -/
def toNat : RotType → ℕ
  | .first => 1
  | .second => 2

/-- Opposite index in `{first, second}`. -/
def other : RotType → RotType
  | .first => .second
  | .second => .first

@[simp, grind =] lemma sign_first : sign .first = -1 := rfl
@[simp, grind =] lemma sign_second : sign .second = 1 := rfl
@[simp, grind =] lemma toNat_first : toNat .first = 1 := rfl
@[simp, grind =] lemma toNat_second : toNat .second = 2 := rfl
@[simp, grind =] lemma other_first : other .first = .second := rfl
@[simp, grind =] lemma other_second : other .second = .first := rfl

lemma sign_sq (k : RotType) : k.sign ^ 2 = 1 := by cases k <;> norm_num
lemma sign_mul_self (k : RotType) : k.sign * k.sign = 1 := by cases k <;> norm_num
lemma sign_ne_zero (k : RotType) : k.sign ≠ 0 := by cases k <;> norm_num
lemma neg_one_pow_toNat (k : RotType) : (-1 : ℝ) ^ k.toNat = k.sign := by
  cases k <;> norm_num

end RotType

/-- Planar meridian curve $c_1(u) = (f(u), 0, g(u), 0)$ (`first`) or
$c_2(u) = (f(u), 0, 0, g(u))$ (`second`) in $\mathbb{E}_1^4$. -/
def meridianCurve (k : RotType) (f g : ℝ → ℝ) (u : ℝ) : Fin 4 → ℝ :=
  match k with
  | .first => ![f u, 0, g u, 0]
  | .second => ![f u, 0, 0, g u]

lemma meridianCurve_def (k : RotType) (f g : ℝ → ℝ) (u : ℝ) :
    meridianCurve k f g u =
      match k with | .first => ![f u, 0, g u, 0] | .second => ![f u, 0, 0, g u] := rfl

@[simp, grind =] lemma meridianCurve_first (f g : ℝ → ℝ) (u : ℝ) :
    meridianCurve .first f g u = ![f u, 0, g u, 0] := rfl

@[simp, grind =] lemma meridianCurve_second (f g : ℝ → ℝ) (u : ℝ) :
    meridianCurve .second f g u = ![f u, 0, 0, g u] := rfl

/-- Parametrization $X_i(u, v)$ of the timelike general rotational surface $\mathcal{S}_i$
(`(s1)` for `first`, `(s5)` for `second`) in $\mathbb{E}_1^4$, taking `p : Fin 2 → ℝ` with
`u = p 0`, `v = p 1`. -/
def rotSurface (k : RotType) (α β : ℝ) (f g : ℝ → ℝ) (p : Fin 2 → ℝ) : Fin 4 → ℝ :=
  let u := p 0
  let v := p 1
  match k with
  | .first =>
    ![f u * cos (α * v), f u * sin (α * v), g u * cosh (β * v), g u * sinh (β * v)]
  | .second =>
    ![f u * cos (α * v), f u * sin (α * v), g u * sinh (β * v), g u * cosh (β * v)]

/-- First-type rotational surface $\mathcal{S}_1$ (`(s1)`). -/
def rotSurface1 (α β : ℝ) (f g : ℝ → ℝ) : (Fin 2 → ℝ) → Fin 4 → ℝ :=
  rotSurface .first α β f g

/-- Second-type rotational surface $\mathcal{S}_2$ (`(s5)`). -/
def rotSurface2 (α β : ℝ) (f g : ℝ → ℝ) : (Fin 2 → ℝ) → Fin 4 → ℝ :=
  rotSurface .second α β f g

lemma rotSurface_def (k : RotType) (α β : ℝ) (f g : ℝ → ℝ) (p : Fin 2 → ℝ) :
    rotSurface k α β f g p =
      match k with
      | .first => ![f (p 0) * cos (α * p 1), f (p 0) * sin (α * p 1),
          g (p 0) * cosh (β * p 1), g (p 0) * sinh (β * p 1)]
      | .second => ![f (p 0) * cos (α * p 1), f (p 0) * sin (α * p 1),
          g (p 0) * sinh (β * p 1), g (p 0) * cosh (β * p 1)] := rfl

@[simp, grind =] lemma rotSurface_first (α β : ℝ) (f g : ℝ → ℝ) (u v : ℝ) :
    rotSurface .first α β f g ![u, v] =
      ![f u * cos (α * v), f u * sin (α * v), g u * cosh (β * v), g u * sinh (β * v)] := rfl

@[simp, grind =] lemma rotSurface_second (α β : ℝ) (f g : ℝ → ℝ) (u v : ℝ) :
    rotSurface .second α β f g ![u, v] =
      ![f u * cos (α * v), f u * sin (α * v), g u * sinh (β * v), g u * cosh (β * v)] := rfl

@[simp, grind =] lemma rotSurface1_eq (α β : ℝ) (f g : ℝ → ℝ) :
    rotSurface1 α β f g = rotSurface .first α β f g := rfl

@[simp, grind =] lemma rotSurface2_eq (α β : ℝ) (f g : ℝ → ℝ) :
    rotSurface2 α β f g = rotSurface .second α β f g := rfl

/-! ### 2. Regularity Conditions, Causal Character, and First Fundamental Form -/

/-- First fundamental form coefficient $E^{\mathcal{S}_i} = f'^2 - \varepsilon g'^2$ at `u`. -/
def firstCoeffE (k : RotType) (f g : ℝ → ℝ) (u : ℝ) : ℝ :=
  deriv f u ^ 2 - k.sign * deriv g u ^ 2

/-- First fundamental form coefficient $G^{\mathcal{S}_i} = \alpha^2 f^2 + \varepsilon \beta^2 g^2$
at `u`. -/
def firstCoeffG (k : RotType) (α β : ℝ) (f g : ℝ → ℝ) (u : ℝ) : ℝ :=
  α ^ 2 * f u ^ 2 + k.sign * (β ^ 2 * g u ^ 2)

lemma firstCoeffE_def (k : RotType) (f g : ℝ → ℝ) (u : ℝ) :
    firstCoeffE k f g u = deriv f u ^ 2 - k.sign * deriv g u ^ 2 := rfl

lemma firstCoeffG_def (k : RotType) (α β : ℝ) (f g : ℝ → ℝ) (u : ℝ) :
    firstCoeffG k α β f g u = α ^ 2 * f u ^ 2 + k.sign * (β ^ 2 * g u ^ 2) := rfl

@[simp, grind =] lemma firstCoeffE_first (f g : ℝ → ℝ) (u : ℝ) :
    firstCoeffE .first f g u = deriv f u ^ 2 + deriv g u ^ 2 := by
  simp [firstCoeffE_def]

@[simp, grind =] lemma firstCoeffE_second (f g : ℝ → ℝ) (u : ℝ) :
    firstCoeffE .second f g u = deriv f u ^ 2 - deriv g u ^ 2 := by
  simp [firstCoeffE_def]

@[simp, grind =] lemma firstCoeffG_first (α β : ℝ) (f g : ℝ → ℝ) (u : ℝ) :
    firstCoeffG .first α β f g u = α ^ 2 * f u ^ 2 - β ^ 2 * g u ^ 2 := by
  simp [firstCoeffG_def]; ring

@[simp, grind =] lemma firstCoeffG_second (α β : ℝ) (f g : ℝ → ℝ) (u : ℝ) :
    firstCoeffG .second α β f g u = α ^ 2 * f u ^ 2 + β ^ 2 * g u ^ 2 := by
  simp [firstCoeffG_def]

/-- Positive squared speed factor $-\varepsilon f'^2 + g'^2 > 0$ along the meridian curve. -/
def speedFactor (k : RotType) (f g : ℝ → ℝ) (u : ℝ) : ℝ :=
  -k.sign * deriv f u ^ 2 + deriv g u ^ 2

/-- Positive radius factor $\varepsilon(\alpha f)^2 + (\beta g)^2 > 0$ along the parallel curves. -/
def radiusFactor (k : RotType) (α β : ℝ) (f g : ℝ → ℝ) (u : ℝ) : ℝ :=
  k.sign * (α ^ 2 * f u ^ 2) + β ^ 2 * g u ^ 2

lemma speedFactor_def (k : RotType) (f g : ℝ → ℝ) (u : ℝ) :
    speedFactor k f g u = -k.sign * deriv f u ^ 2 + deriv g u ^ 2 := rfl

lemma radiusFactor_def (k : RotType) (α β : ℝ) (f g : ℝ → ℝ) (u : ℝ) :
    radiusFactor k α β f g u = k.sign * (α ^ 2 * f u ^ 2) + β ^ 2 * g u ^ 2 := rfl

@[simp, grind =] lemma speedFactor_first (f g : ℝ → ℝ) (u : ℝ) :
    speedFactor .first f g u = deriv f u ^ 2 + deriv g u ^ 2 := by
  simp [speedFactor_def]

@[simp, grind =] lemma speedFactor_second (f g : ℝ → ℝ) (u : ℝ) :
    speedFactor .second f g u = -deriv f u ^ 2 + deriv g u ^ 2 := by
  simp [speedFactor_def]

@[simp, grind =] lemma radiusFactor_first (α β : ℝ) (f g : ℝ → ℝ) (u : ℝ) :
    radiusFactor .first α β f g u = -(α ^ 2 * f u ^ 2) + β ^ 2 * g u ^ 2 := by
  simp [radiusFactor_def]

@[simp, grind =] lemma radiusFactor_second (α β : ℝ) (f g : ℝ → ℝ) (u : ℝ) :
    radiusFactor .second α β f g u = α ^ 2 * f u ^ 2 + β ^ 2 * g u ^ 2 := by
  simp [radiusFactor_def]

lemma firstCoeffE_eq_neg_sign_mul_speedFactor (k : RotType) (f g : ℝ → ℝ) (u : ℝ) :
    firstCoeffE k f g u = -k.sign * speedFactor k f g u := by
  cases k <;> simp; ring

lemma firstCoeffG_eq_sign_mul_radiusFactor (k : RotType) (α β : ℝ) (f g : ℝ → ℝ) (u : ℝ) :
    firstCoeffG k α β f g u = k.sign * radiusFactor k α β f g u := by
  cases k <;> simp; ring

/-- Pointwise regularity of a timelike general rotational surface of type `k` at `u`:
positive constants $\alpha, \beta > 0$, $C^2$ smoothness of `f, g` at `u`, and the
timelike-surface inequalities `(s2)` (`first`) or `(s6)` (`second`). -/
def IsRotRegularAt (k : RotType) (α β : ℝ) (f g : ℝ → ℝ) (u : ℝ) : Prop :=
  0 < α ∧ 0 < β ∧ ContDiffAt ℝ 2 f u ∧ ContDiffAt ℝ 2 g u ∧
    match k with
    | .first => α ^ 2 * f u ^ 2 - β ^ 2 * g u ^ 2 < 0 ∧ 0 < deriv f u ^ 2 + deriv g u ^ 2
    | .second => deriv f u ^ 2 - deriv g u ^ 2 < 0 ∧ 0 < α ^ 2 * f u ^ 2 + β ^ 2 * g u ^ 2

/-- Regularity of a timelike general rotational surface of type `k` on a parameter set `J`. -/
def IsRotRegularOn (k : RotType) (α β : ℝ) (f g : ℝ → ℝ) (J : Set ℝ) : Prop :=
  ∀ u ∈ J, IsRotRegularAt k α β f g u

@[simp, grind =] lemma isRotRegularAt_first_iff {α β : ℝ} {f g : ℝ → ℝ} {u : ℝ} :
    IsRotRegularAt .first α β f g u ↔
      0 < α ∧ 0 < β ∧ ContDiffAt ℝ 2 f u ∧ ContDiffAt ℝ 2 g u ∧
        α ^ 2 * f u ^ 2 - β ^ 2 * g u ^ 2 < 0 ∧ 0 < deriv f u ^ 2 + deriv g u ^ 2 := Iff.rfl

@[simp, grind =] lemma isRotRegularAt_second_iff {α β : ℝ} {f g : ℝ → ℝ} {u : ℝ} :
    IsRotRegularAt .second α β f g u ↔
      0 < α ∧ 0 < β ∧ ContDiffAt ℝ 2 f u ∧ ContDiffAt ℝ 2 g u ∧
        deriv f u ^ 2 - deriv g u ^ 2 < 0 ∧ 0 < α ^ 2 * f u ^ 2 + β ^ 2 * g u ^ 2 := Iff.rfl

@[simp, grind =] lemma isRotRegularOn_iff {k : RotType} {α β : ℝ} {f g : ℝ → ℝ} {J : Set ℝ} :
    IsRotRegularOn k α β f g J ↔ ∀ u ∈ J, IsRotRegularAt k α β f g u := Iff.rfl

section RegularityAPI

variable {k : RotType} {α β : ℝ} {f g : ℝ → ℝ} {u : ℝ}

lemma IsRotRegularAt.alpha_pos (h : IsRotRegularAt k α β f g u) : 0 < α := h.1
lemma IsRotRegularAt.beta_pos (h : IsRotRegularAt k α β f g u) : 0 < β := h.2.1
lemma IsRotRegularAt.contDiffAt_fst (h : IsRotRegularAt k α β f g u) : ContDiffAt ℝ 2 f u :=
  h.2.2.1
lemma IsRotRegularAt.contDiffAt_snd (h : IsRotRegularAt k α β f g u) : ContDiffAt ℝ 2 g u :=
  h.2.2.2.1

lemma IsRotRegularAt.speedFactor_pos (h : IsRotRegularAt k α β f g u) :
    0 < speedFactor k f g u := by
  cases k
  · simp only [speedFactor_first]; exact h.2.2.2.2.2
  · simp only [speedFactor_second]; linarith [h.2.2.2.2.1]

lemma IsRotRegularAt.radiusFactor_pos (h : IsRotRegularAt k α β f g u) :
    0 < radiusFactor k α β f g u := by
  cases k
  · simp only [radiusFactor_first]; linarith [h.2.2.2.2.1]
  · simp only [radiusFactor_second]; exact h.2.2.2.2.2

lemma IsRotRegularAt.firstCoeffE_ne_zero (h : IsRotRegularAt k α β f g u) :
    firstCoeffE k f g u ≠ 0 := by
  rw [firstCoeffE_eq_neg_sign_mul_speedFactor]
  exact mul_ne_zero (neg_ne_zero.mpr k.sign_ne_zero) h.speedFactor_pos.ne'

lemma IsRotRegularAt.firstCoeffG_ne_zero (h : IsRotRegularAt k α β f g u) :
    firstCoeffG k α β f g u ≠ 0 := by
  rw [firstCoeffG_eq_sign_mul_radiusFactor]
  exact mul_ne_zero k.sign_ne_zero h.radiusFactor_pos.ne'

lemma IsRotRegularAt.firstCoeffE_mul_firstCoeffG_neg (h : IsRotRegularAt k α β f g u) :
    firstCoeffE k f g u * firstCoeffG k α β f g u < 0 := by
  rw [firstCoeffE_eq_neg_sign_mul_speedFactor, firstCoeffG_eq_sign_mul_radiusFactor]
  have hsq : (-k.sign * speedFactor k f g u) * (k.sign * radiusFactor k α β f g u) =
      -(k.sign * k.sign) * (speedFactor k f g u * radiusFactor k α β f g u) := by ring
  rw [hsq, k.sign_mul_self]
  nlinarith [h.speedFactor_pos, h.radiusFactor_pos]

lemma IsRotRegularAt.firstCoeffE_first_pos (h : IsRotRegularAt .first α β f g u) :
    0 < firstCoeffE .first f g u := by
  simpa using h.speedFactor_pos

lemma IsRotRegularAt.firstCoeffG_first_neg (h : IsRotRegularAt .first α β f g u) :
    firstCoeffG .first α β f g u < 0 := by
  simpa using neg_lt_zero.mpr h.radiusFactor_pos

lemma IsRotRegularAt.firstCoeffE_second_neg (h : IsRotRegularAt .second α β f g u) :
    firstCoeffE .second f g u < 0 := by
  simpa using neg_lt_zero.mpr h.speedFactor_pos

lemma IsRotRegularAt.firstCoeffG_second_pos (h : IsRotRegularAt .second α β f g u) :
    0 < firstCoeffG .second α β f g u := by
  simpa using h.radiusFactor_pos

private lemma hasDerivAt_fin4 {φ : ℝ → Fin 4 → ℝ} {φ' : Fin 4 → ℝ} {x : ℝ}
    (h0 : HasDerivAt (fun t ↦ φ t 0) (φ' 0) x)
    (h1 : HasDerivAt (fun t ↦ φ t 1) (φ' 1) x)
    (h2 : HasDerivAt (fun t ↦ φ t 2) (φ' 2) x)
    (h3 : HasDerivAt (fun t ↦ φ t 3) (φ' 3) x) :
    HasDerivAt φ φ' x := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at h0 h1 h2 h3 ⊢
  rw [tendsto_pi_nhds]
  intro i; fin_cases i <;> assumption

lemma IsRotRegularAt.meridianCurve_spacelike (h : IsRotRegularAt .first α β f g u) :
    IsSpacelike31 (deriv (meridianCurve .first f g) u) := by
  have hf := (h.contDiffAt_fst.differentiableAt (by norm_num)).hasDerivAt
  have hg := (h.contDiffAt_snd.differentiableAt (by norm_num)).hasDerivAt
  have hmc : HasDerivAt (meridianCurve .first f g) ![deriv f u, 0, deriv g u, 0] u :=
    hasDerivAt_fin4 (by simpa using hf) (by simpa using hasDerivAt_const u (0 : ℝ))
      (by simpa using hg) (by simpa using hasDerivAt_const u (0 : ℝ))
  have hsp := h.speedFactor_pos
  simp only [speedFactor_first] at hsp
  rw [isSpacelike31_iff, hmc.deriv, minkowski31Quad_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  linarith

lemma IsRotRegularAt.meridianCurve_timelike (h : IsRotRegularAt .second α β f g u) :
    IsTimelike31 (deriv (meridianCurve .second f g) u) := by
  have hf := (h.contDiffAt_fst.differentiableAt (by norm_num)).hasDerivAt
  have hg := (h.contDiffAt_snd.differentiableAt (by norm_num)).hasDerivAt
  have hmc : HasDerivAt (meridianCurve .second f g) ![deriv f u, 0, 0, deriv g u] u :=
    hasDerivAt_fin4 (by simpa using hf) (by simpa using hasDerivAt_const u (0 : ℝ))
      (by simpa using hasDerivAt_const u (0 : ℝ)) (by simpa using hg)
  have hsp := h.speedFactor_pos
  simp only [speedFactor_second] at hsp
  rw [isTimelike31_iff, hmc.deriv, minkowski31Quad_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  linarith

end RegularityAPI

/-! ### 3. Partial Derivatives and First Fundamental Form of `rotSurface` -/

section Derivatives

private lemma contDiffAt_eventually_deriv {f : ℝ → ℝ} {u : ℝ} (hf : ContDiffAt ℝ 2 f u) :
    ∀ᶠ t in nhds u, HasDerivAt f (deriv f t) t := by
  filter_upwards [hf.eventually (by simp)] with t ht
  exact (ht.differentiableAt (by norm_num)).hasDerivAt

private lemma hasDerivAt_secondDeriv_of_contDiffAt {f : ℝ → ℝ} {u : ℝ} (hf : ContDiffAt ℝ 2 f u) :
    HasDerivAt (deriv f) (deriv (deriv f) u) u :=
  ((hf.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasDerivAt

private lemma update_fin2_zero (u v t : ℝ) : Function.update ![u, v] (0 : Fin 2) t = ![t, v] := by
  ext i; fin_cases i <;> rfl

private lemma update_fin2_one (u v t : ℝ) : Function.update ![u, v] (1 : Fin 2) t = ![u, t] := by
  ext i; fin_cases i <;> rfl

private lemma hasDerivAt_rotSurface_u {k : RotType} {α β : ℝ} {f g : ℝ → ℝ} {t v : ℝ}
    (hf : HasDerivAt f (deriv f t) t) (hg : HasDerivAt g (deriv g t) t) :
    HasDerivAt (fun s ↦ rotSurface k α β f g (Function.update ![t, v] 0 s))
      (match k with
      | .first => ![deriv f t * cos (α * v), deriv f t * sin (α * v),
          deriv g t * cosh (β * v), deriv g t * sinh (β * v)]
      | .second => ![deriv f t * cos (α * v), deriv f t * sin (α * v),
          deriv g t * sinh (β * v), deriv g t * cosh (β * v)]) t := by
  have hfun : (fun s ↦ rotSurface k α β f g (Function.update ![t, v] 0 s)) =
      fun s ↦ match k with
        | .first => ![f s * cos (α * v), f s * sin (α * v),
            g s * cosh (β * v), g s * sinh (β * v)]
        | .second => ![f s * cos (α * v), f s * sin (α * v),
            g s * sinh (β * v), g s * cosh (β * v)] := by
    ext s i; cases k <;> simp [update_fin2_zero]
  rw [hfun]
  cases k
  · exact hasDerivAt_fin4 (by simpa using hf.mul_const (cos (α * v)))
      (by simpa using hf.mul_const (sin (α * v)))
      (by simpa using hg.mul_const (cosh (β * v)))
      (by simpa using hg.mul_const (sinh (β * v)))
  · exact hasDerivAt_fin4 (by simpa using hf.mul_const (cos (α * v)))
      (by simpa using hf.mul_const (sin (α * v)))
      (by simpa using hg.mul_const (sinh (β * v)))
      (by simpa using hg.mul_const (cosh (β * v)))

private lemma hasDerivAt_rot_trig_hyp (k : RotType) (α β c₁ c₂ v : ℝ) :
    HasDerivAt (fun s ↦ match k with
      | .first => ![c₁ * cos (α * s), c₁ * sin (α * s),
          c₂ * cosh (β * s), c₂ * sinh (β * s)]
      | .second => ![c₁ * cos (α * s), c₁ * sin (α * s),
          c₂ * sinh (β * s), c₂ * cosh (β * s)])
      (match k with
      | .first => ![-(α * c₁ * sin (α * v)), α * c₁ * cos (α * v),
          β * c₂ * sinh (β * v), β * c₂ * cosh (β * v)]
      | .second => ![-(α * c₁ * sin (α * v)), α * c₁ * cos (α * v),
          β * c₂ * cosh (β * v), β * c₂ * sinh (β * v)]) v := by
  have hcos := (hasDerivAt_cos (α * v)).comp v ((hasDerivAt_id v).const_mul α)
  have hsin := (hasDerivAt_sin (α * v)).comp v ((hasDerivAt_id v).const_mul α)
  have hcosh := (hasDerivAt_cosh (β * v)).comp v ((hasDerivAt_id v).const_mul β)
  have hsinh := (hasDerivAt_sinh (β * v)).comp v ((hasDerivAt_id v).const_mul β)
  cases k
  · exact hasDerivAt_fin4
      (by simpa [mul_assoc, mul_comm, mul_left_comm] using hcos.const_mul c₁)
      (by simpa [mul_assoc, mul_comm, mul_left_comm] using hsin.const_mul c₁)
      (by simpa [mul_assoc, mul_comm, mul_left_comm] using hcosh.const_mul c₂)
      (by simpa [mul_assoc, mul_comm, mul_left_comm] using hsinh.const_mul c₂)
  · exact hasDerivAt_fin4
      (by simpa [mul_assoc, mul_comm, mul_left_comm] using hcos.const_mul c₁)
      (by simpa [mul_assoc, mul_comm, mul_left_comm] using hsin.const_mul c₁)
      (by simpa [mul_assoc, mul_comm, mul_left_comm] using hsinh.const_mul c₂)
      (by simpa [mul_assoc, mul_comm, mul_left_comm] using hcosh.const_mul c₂)

private lemma hasDerivAt_rotSurface_v (k : RotType) (α β : ℝ) (f g : ℝ → ℝ) (u v : ℝ) :
    HasDerivAt (fun s ↦ rotSurface k α β f g (Function.update ![u, v] 1 s))
      (match k with
      | .first => ![-(α * f u * sin (α * v)), α * f u * cos (α * v),
          β * g u * sinh (β * v), β * g u * cosh (β * v)]
      | .second => ![-(α * f u * sin (α * v)), α * f u * cos (α * v),
          β * g u * cosh (β * v), β * g u * sinh (β * v)]) v := by
  have hfun : (fun s ↦ rotSurface k α β f g (Function.update ![u, v] 1 s)) =
      fun s ↦ match k with
        | .first => ![f u * cos (α * s), f u * sin (α * s),
            g u * cosh (β * s), g u * sinh (β * s)]
        | .second => ![f u * cos (α * s), f u * sin (α * s),
            g u * sinh (β * s), g u * cosh (β * s)] := by
    ext s i; cases k <;> simp [update_fin2_one]
  rw [hfun]
  exact hasDerivAt_rot_trig_hyp k α β (f u) (g u) v

/-- First coordinate partial derivative `∂_u X_k(u, v)` of `rotSurface`. -/
theorem coordPartial_zero_rotSurface {k : RotType} {α β : ℝ} {f g : ℝ → ℝ} {u v : ℝ}
    (hf : DifferentiableAt ℝ f u) (hg : DifferentiableAt ℝ g u) :
    coordPartial 0 (rotSurface k α β f g) ![u, v] =
      match k with
      | .first => ![deriv f u * cos (α * v), deriv f u * sin (α * v),
          deriv g u * cosh (β * v), deriv g u * sinh (β * v)]
      | .second => ![deriv f u * cos (α * v), deriv f u * sin (α * v),
          deriv g u * sinh (β * v), deriv g u * cosh (β * v)] :=
  (hasDerivAt_rotSurface_u hf.hasDerivAt hg.hasDerivAt).coordPartial_eq

/-- Second coordinate partial derivative `∂_v X_k(u, v)` of `rotSurface`. -/
theorem coordPartial_one_rotSurface (k : RotType) (α β : ℝ) (f g : ℝ → ℝ) (u v : ℝ) :
    coordPartial 1 (rotSurface k α β f g) ![u, v] =
      match k with
      | .first => ![-(α * f u * sin (α * v)), α * f u * cos (α * v),
          β * g u * sinh (β * v), β * g u * cosh (β * v)]
      | .second => ![-(α * f u * sin (α * v)), α * f u * cos (α * v),
          β * g u * cosh (β * v), β * g u * sinh (β * v)] :=
  (hasDerivAt_rotSurface_v k α β f g u v).coordPartial_eq

/-- Second coordinate partial derivative `∂_u ∂_u X_k(u, v)` of `rotSurface`. -/
theorem secondPartial_zero_zero_rotSurface {k : RotType} {α β : ℝ} {f g : ℝ → ℝ} {u v : ℝ}
    (hf : ContDiffAt ℝ 2 f u) (hg : ContDiffAt ℝ 2 g u) :
    secondPartial 0 0 (rotSurface k α β f g) ![u, v] =
      match k with
      | .first => ![deriv (deriv f) u * cos (α * v), deriv (deriv f) u * sin (α * v),
          deriv (deriv g) u * cosh (β * v), deriv (deriv g) u * sinh (β * v)]
      | .second => ![deriv (deriv f) u * cos (α * v), deriv (deriv f) u * sin (α * v),
          deriv (deriv g) u * sinh (β * v), deriv (deriv g) u * cosh (β * v)] := by
  rw [secondPartial_def]
  have hf' := hasDerivAt_secondDeriv_of_contDiffAt hf
  have hg' := hasDerivAt_secondDeriv_of_contDiffAt hg
  cases k
  · have hev : ∀ᶠ t in nhds u,
        coordPartial 0 (rotSurface .first α β f g) (Function.update ![u, v] 0 t) =
          ![deriv f t * cos (α * v), deriv f t * sin (α * v),
            deriv g t * cosh (β * v), deriv g t * sinh (β * v)] := by
      filter_upwards [contDiffAt_eventually_deriv hf, contDiffAt_eventually_deriv hg] with t hft hgt
      rw [update_fin2_zero, coordPartial_zero_rotSurface hft.differentiableAt hgt.differentiableAt]
    have hd : HasDerivAt
        (fun t ↦ ![deriv f t * cos (α * v), deriv f t * sin (α * v),
          deriv g t * cosh (β * v), deriv g t * sinh (β * v)])
        ![deriv (deriv f) u * cos (α * v), deriv (deriv f) u * sin (α * v),
          deriv (deriv g) u * cosh (β * v), deriv (deriv g) u * sinh (β * v)] u :=
      hasDerivAt_fin4 (by simpa using hf'.mul_const (cos (α * v)))
        (by simpa using hf'.mul_const (sin (α * v)))
        (by simpa using hg'.mul_const (cosh (β * v)))
        (by simpa using hg'.mul_const (sinh (β * v)))
    exact (hd.congr_of_eventuallyEq hev).coordPartial_eq
  · have hev : ∀ᶠ t in nhds u,
        coordPartial 0 (rotSurface .second α β f g) (Function.update ![u, v] 0 t) =
          ![deriv f t * cos (α * v), deriv f t * sin (α * v),
            deriv g t * sinh (β * v), deriv g t * cosh (β * v)] := by
      filter_upwards [contDiffAt_eventually_deriv hf, contDiffAt_eventually_deriv hg] with t hft hgt
      rw [update_fin2_zero, coordPartial_zero_rotSurface hft.differentiableAt hgt.differentiableAt]
    have hd : HasDerivAt
        (fun t ↦ ![deriv f t * cos (α * v), deriv f t * sin (α * v),
          deriv g t * sinh (β * v), deriv g t * cosh (β * v)])
        ![deriv (deriv f) u * cos (α * v), deriv (deriv f) u * sin (α * v),
          deriv (deriv g) u * sinh (β * v), deriv (deriv g) u * cosh (β * v)] u :=
      hasDerivAt_fin4 (by simpa using hf'.mul_const (cos (α * v)))
        (by simpa using hf'.mul_const (sin (α * v)))
        (by simpa using hg'.mul_const (sinh (β * v)))
        (by simpa using hg'.mul_const (cosh (β * v)))
    exact (hd.congr_of_eventuallyEq hev).coordPartial_eq

/-- Mixed second partial derivative `∂_u ∂_v X_k(u, v)` of `rotSurface`. -/
theorem secondPartial_zero_one_rotSurface {k : RotType} (α β : ℝ) {f g : ℝ → ℝ} {u v : ℝ}
    (hf : DifferentiableAt ℝ f u) (hg : DifferentiableAt ℝ g u) :
    secondPartial 0 1 (rotSurface k α β f g) ![u, v] =
      match k with
      | .first => ![-(α * deriv f u * sin (α * v)), α * deriv f u * cos (α * v),
          β * deriv g u * sinh (β * v), β * deriv g u * cosh (β * v)]
      | .second => ![-(α * deriv f u * sin (α * v)), α * deriv f u * cos (α * v),
          β * deriv g u * cosh (β * v), β * deriv g u * sinh (β * v)] := by
  rw [secondPartial_def]
  have hf' := hf.hasDerivAt
  have hg' := hg.hasDerivAt
  have hfun : (fun t ↦ coordPartial 1 (rotSurface k α β f g) (Function.update ![u, v] 0 t)) =
      fun t ↦ match k with
        | .first => ![-(α * f t * sin (α * v)), α * f t * cos (α * v),
            β * g t * sinh (β * v), β * g t * cosh (β * v)]
        | .second => ![-(α * f t * sin (α * v)), α * f t * cos (α * v),
            β * g t * cosh (β * v), β * g t * sinh (β * v)] := by
    ext t i; rw [update_fin2_zero, coordPartial_one_rotSurface]
  rw [show coordPartial 0 (coordPartial 1 (rotSurface k α β f g)) ![u, v] =
      deriv (fun t ↦ coordPartial 1 (rotSurface k α β f g) (Function.update ![u, v] 0 t)) u
      from rfl, hfun]
  refine HasDerivAt.deriv ?_
  cases k
  · exact hasDerivAt_fin4
      (by convert ((hf'.const_mul α).mul_const (sin (α * v))).neg using 1
          · ext t; simp
          · simp)
      (by simpa [mul_assoc, mul_comm, mul_left_comm] using
        (hf'.const_mul α).mul_const (cos (α * v)))
      (by simpa [mul_assoc, mul_comm, mul_left_comm] using
        (hg'.const_mul β).mul_const (sinh (β * v)))
      (by simpa [mul_assoc, mul_comm, mul_left_comm] using
        (hg'.const_mul β).mul_const (cosh (β * v)))
  · exact hasDerivAt_fin4
      (by convert ((hf'.const_mul α).mul_const (sin (α * v))).neg using 1
          · ext t; simp
          · simp)
      (by simpa [mul_assoc, mul_comm, mul_left_comm] using
        (hf'.const_mul α).mul_const (cos (α * v)))
      (by simpa [mul_assoc, mul_comm, mul_left_comm] using
        (hg'.const_mul β).mul_const (cosh (β * v)))
      (by simpa [mul_assoc, mul_comm, mul_left_comm] using
        (hg'.const_mul β).mul_const (sinh (β * v)))

/-- Mixed second partial derivative `∂_v ∂_u X_k(u, v)` equals `∂_u ∂_v X_k(u, v)`. -/
theorem secondPartial_one_zero_rotSurface {k : RotType} (α β : ℝ) {f g : ℝ → ℝ} {u v : ℝ}
    (hf : DifferentiableAt ℝ f u) (hg : DifferentiableAt ℝ g u) :
    secondPartial 1 0 (rotSurface k α β f g) ![u, v] =
      secondPartial 0 1 (rotSurface k α β f g) ![u, v] := by
  rw [secondPartial_def, secondPartial_zero_one_rotSurface α β hf hg]
  have hfun : (fun t ↦ coordPartial 0 (rotSurface k α β f g) (Function.update ![u, v] 1 t)) =
      fun t ↦ match k with
        | .first => ![deriv f u * cos (α * t), deriv f u * sin (α * t),
            deriv g u * cosh (β * t), deriv g u * sinh (β * t)]
        | .second => ![deriv f u * cos (α * t), deriv f u * sin (α * t),
            deriv g u * sinh (β * t), deriv g u * cosh (β * t)] := by
    ext t i; rw [update_fin2_one, coordPartial_zero_rotSurface hf hg]
  rw [show coordPartial 1 (coordPartial 0 (rotSurface k α β f g)) ![u, v] =
      deriv (fun t ↦ coordPartial 0 (rotSurface k α β f g) (Function.update ![u, v] 1 t)) v
      from rfl, hfun]
  exact (hasDerivAt_rot_trig_hyp k α β (deriv f u) (deriv g u) v).deriv

/-- Second coordinate partial derivative `∂_v ∂_v X_k(u, v)` of `rotSurface`. -/
theorem secondPartial_one_one_rotSurface (k : RotType) (α β : ℝ) (f g : ℝ → ℝ) (u v : ℝ) :
    secondPartial 1 1 (rotSurface k α β f g) ![u, v] =
      match k with
      | .first => ![-(α ^ 2 * f u * cos (α * v)), -(α ^ 2 * f u * sin (α * v)),
          β ^ 2 * g u * cosh (β * v), β ^ 2 * g u * sinh (β * v)]
      | .second => ![-(α ^ 2 * f u * cos (α * v)), -(α ^ 2 * f u * sin (α * v)),
          β ^ 2 * g u * sinh (β * v), β ^ 2 * g u * cosh (β * v)] := by
  rw [secondPartial_def]
  have hfun : (fun t ↦ coordPartial 1 (rotSurface k α β f g) (Function.update ![u, v] 1 t)) =
      fun t ↦ match k with
        | .first => ![-(α * f u * sin (α * t)), α * f u * cos (α * t),
            β * g u * sinh (β * t), β * g u * cosh (β * t)]
        | .second => ![-(α * f u * sin (α * t)), α * f u * cos (α * t),
            β * g u * cosh (β * t), β * g u * sinh (β * t)] := by
    ext t i; rw [update_fin2_one, coordPartial_one_rotSurface]
  rw [show coordPartial 1 (coordPartial 1 (rotSurface k α β f g)) ![u, v] =
      deriv (fun t ↦ coordPartial 1 (rotSurface k α β f g) (Function.update ![u, v] 1 t)) v
      from rfl, hfun]
  refine HasDerivAt.deriv ?_
  have hcos := (hasDerivAt_cos (α * v)).comp v ((hasDerivAt_id v).const_mul α)
  have hsin := (hasDerivAt_sin (α * v)).comp v ((hasDerivAt_id v).const_mul α)
  have hcosh := (hasDerivAt_cosh (β * v)).comp v ((hasDerivAt_id v).const_mul β)
  have hsinh := (hasDerivAt_sinh (β * v)).comp v ((hasDerivAt_id v).const_mul β)
  cases k
  · exact hasDerivAt_fin4
      (by convert (hsin.const_mul (α * f u)).neg using 1
          · ext t; simp
          · simp; ring)
      (by simpa [sq, mul_assoc, mul_comm, mul_left_comm] using hcos.const_mul (α * f u))
      (by simpa [sq, mul_assoc, mul_comm, mul_left_comm] using hsinh.const_mul (β * g u))
      (by simpa [sq, mul_assoc, mul_comm, mul_left_comm] using hcosh.const_mul (β * g u))
  · exact hasDerivAt_fin4
      (by convert (hsin.const_mul (α * f u)).neg using 1
          · ext t; simp
          · simp; ring)
      (by simpa [sq, mul_assoc, mul_comm, mul_left_comm] using hcos.const_mul (α * f u))
      (by simpa [sq, mul_assoc, mul_comm, mul_left_comm] using hcosh.const_mul (β * g u))
      (by simpa [sq, mul_assoc, mul_comm, mul_left_comm] using hsinh.const_mul (β * g u))

end Derivatives

private lemma forall_fin2 (P : Fin 2 → Prop) :
    (∀ i, P i) ↔ P 0 ∧ P 1 :=
  ⟨fun h ↦ ⟨h 0, h 1⟩, fun ⟨h0, h1⟩ i ↦ by fin_cases i <;> assumption⟩

/-- First fundamental form matrix of `rotSurface` (`E = firstCoeffE`, `F = 0`,
`G = firstCoeffG`). -/
theorem firstFundForm_rotSurface {k : RotType} {α β : ℝ} {f g : ℝ → ℝ} {u v : ℝ}
    (hreg : IsRotRegularAt k α β f g u) :
    firstFundForm minkowski31Sign (rotSurface k α β f g) ![u, v] =
      Matrix.of ![![firstCoeffE k f g u, 0], ![0, firstCoeffG k α β f g u]] := by
  have hf := hreg.contDiffAt_fst.differentiableAt (by norm_num)
  have hg := hreg.contDiffAt_snd.differentiableAt (by norm_num)
  have htrig : cos (α * v) ^ 2 + sin (α * v) ^ 2 = 1 := cos_sq_add_sin_sq (α * v)
  have hhyp : cosh (β * v) ^ 2 - sinh (β * v) ^ 2 = 1 := cosh_sq_sub_sinh_sq (β * v)
  refine Matrix.ext fun i j ↦ ?_
  revert i j
  rw [forall_fin2]
  simp_rw [forall_fin2, firstFundForm_apply, coordPartial_zero_rotSurface hf hg,
    coordPartial_one_rotSurface, ← minkowski31Inner_def, minkowski31Inner_apply,
    Matrix.of_apply]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · cases k <;>
      simp only [firstCoeffE_first, firstCoeffE_second, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail,
        Function.comp_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    · linear_combination (deriv f u ^ 2) * htrig + (deriv g u ^ 2) * hhyp
    · linear_combination (deriv f u ^ 2) * htrig - (deriv g u ^ 2) * hhyp
  · cases k <;>
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
        Fin.succ_zero_eq_one, Fin.succ_one_eq_two] <;>
      ring
  · cases k <;>
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
        Fin.succ_zero_eq_one, Fin.succ_one_eq_two] <;>
      ring
  · cases k <;>
      simp only [firstCoeffG_first, firstCoeffG_second, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail,
        Function.comp_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    · linear_combination (α ^ 2 * f u ^ 2) * htrig - (β ^ 2 * g u ^ 2) * hhyp
    · linear_combination (α ^ 2 * f u ^ 2) * htrig + (β ^ 2 * g u ^ 2) * hhyp

/-- The induced metric of a regular `rotSurface` has negative determinant (`E * G < 0`), so the
surface is timelike (Lorentzian) and non-degenerate. -/
theorem det_firstFundForm_rotSurface_neg {k : RotType} {α β : ℝ} {f g : ℝ → ℝ} {u v : ℝ}
    (hreg : IsRotRegularAt k α β f g u) :
    (firstFundForm minkowski31Sign (rotSurface k α β f g) ![u, v]).det < 0 := by
  rw [firstFundForm_rotSurface hreg, Matrix.det_fin_two]
  simpa using hreg.firstCoeffE_mul_firstCoeffG_neg

/-- Regular `rotSurface` is non-degenerate at `![u, v]`. -/
theorem isNonDegenerateAt_rotSurface {k : RotType} {α β : ℝ} {f g : ℝ → ℝ} {u v : ℝ}
    (hreg : IsRotRegularAt k α β f g u) :
    IsNonDegenerateAt minkowski31Sign (rotSurface k α β f g) ![u, v] :=
  (det_firstFundForm_rotSurface_neg hreg).ne

/-! ### 4. Tangent and Normal Moving Frames (`(s3)`, `(s4)`, `(s7)`, `(s8)`) -/

/-- First unit tangent vector field $t_1^{\mathcal{S}_i}$ (`(s3)` and `(s7)`). -/
def rotTangent1 (k : RotType) (α β : ℝ) (f g : ℝ → ℝ) (p : Fin 2 → ℝ) : Fin 4 → ℝ :=
  (1 / Real.sqrt (speedFactor k f g (p 0))) • coordPartial 0 (rotSurface k α β f g) p

/-- Second unit tangent vector field $t_2^{\mathcal{S}_i}$ (`(s3)` and `(s7)`). -/
def rotTangent2 (k : RotType) (α β : ℝ) (f g : ℝ → ℝ) (p : Fin 2 → ℝ) : Fin 4 → ℝ :=
  (1 / Real.sqrt (radiusFactor k α β f g (p 0))) • coordPartial 1 (rotSurface k α β f g) p

/-- First unit normal vector field $n_1^{\mathcal{S}_i}$ (`(s4)` and `(s8)`). -/
def rotNormal1 (k : RotType) (α β : ℝ) (f g : ℝ → ℝ) (p : Fin 2 → ℝ) : Fin 4 → ℝ :=
  let u := p 0
  let v := p 1
  match k with
  | .first =>
    (1 / Real.sqrt (speedFactor .first f g u)) •
      ![deriv g u * cos (α * v), deriv g u * sin (α * v),
        -(deriv f u * cosh (β * v)), -(deriv f u * sinh (β * v))]
  | .second =>
    (1 / Real.sqrt (radiusFactor .second α β f g u)) •
      ![β * g u * sin (α * v), -(β * g u * cos (α * v)),
        α * f u * cosh (β * v), α * f u * sinh (β * v)]

/-- Second unit normal vector field $n_2^{\mathcal{S}_i}$ (`(s4)` and `(s8)`). -/
def rotNormal2 (k : RotType) (α β : ℝ) (f g : ℝ → ℝ) (p : Fin 2 → ℝ) : Fin 4 → ℝ :=
  let u := p 0
  let v := p 1
  match k with
  | .first =>
    (1 / Real.sqrt (radiusFactor .first α β f g u)) •
      ![-(β * g u * sin (α * v)), β * g u * cos (α * v),
        α * f u * sinh (β * v), α * f u * cosh (β * v)]
  | .second =>
    (1 / Real.sqrt (speedFactor .second f g u)) •
      ![deriv g u * cos (α * v), deriv g u * sin (α * v),
        deriv f u * sinh (β * v), deriv f u * cosh (β * v)]

/-- Normal vector field $n_j^{\mathcal{S}_i}$ indexed by `j : RotType`. -/
def rotNormal (k j : RotType) (α β : ℝ) (f g : ℝ → ℝ) : (Fin 2 → ℝ) → Fin 4 → ℝ :=
  match j with
  | .first => rotNormal1 k α β f g
  | .second => rotNormal2 k α β f g

/-- Causal signature vector `η` of `(t₁, t₂, n₁, n₂)`:
`![1, -1, 1, 1]` for `.first` ($\mathcal{S}_1$) and `![-1, 1, 1, 1]` for `.second`
($\mathcal{S}_2$). -/
def rotFrameSign : RotType → Fin 4 → ℝ
  | .first => ![1, -1, 1, 1]
  | .second => ![-1, 1, 1, 1]

/-- Adapted pseudo-orthonormal moving frame `(t₁, t₂, n₁, n₂)` along `rotSurface`. -/
def rotFrame (k : RotType) (α β : ℝ) (f g : ℝ → ℝ) (p : Fin 2 → ℝ) : Fin 4 → Fin 4 → ℝ :=
  ![rotTangent1 k α β f g p, rotTangent2 k α β f g p,
    rotNormal1 k α β f g p, rotNormal2 k α β f g p]

@[simp, grind =] lemma rotNormal1_first (α β : ℝ) (f g : ℝ → ℝ) (u v : ℝ) :
    rotNormal1 .first α β f g ![u, v] =
      (1 / Real.sqrt (speedFactor .first f g u)) •
        ![deriv g u * cos (α * v), deriv g u * sin (α * v),
          -(deriv f u * cosh (β * v)), -(deriv f u * sinh (β * v))] := rfl

@[simp, grind =] lemma rotNormal1_second (α β : ℝ) (f g : ℝ → ℝ) (u v : ℝ) :
    rotNormal1 .second α β f g ![u, v] =
      (1 / Real.sqrt (radiusFactor .second α β f g u)) •
        ![β * g u * sin (α * v), -(β * g u * cos (α * v)),
          α * f u * cosh (β * v), α * f u * sinh (β * v)] := rfl

@[simp, grind =] lemma rotNormal2_first (α β : ℝ) (f g : ℝ → ℝ) (u v : ℝ) :
    rotNormal2 .first α β f g ![u, v] =
      (1 / Real.sqrt (radiusFactor .first α β f g u)) •
        ![-(β * g u * sin (α * v)), β * g u * cos (α * v),
          α * f u * sinh (β * v), α * f u * cosh (β * v)] := rfl

@[simp, grind =] lemma rotNormal2_second (α β : ℝ) (f g : ℝ → ℝ) (u v : ℝ) :
    rotNormal2 .second α β f g ![u, v] =
      (1 / Real.sqrt (speedFactor .second f g u)) •
        ![deriv g u * cos (α * v), deriv g u * sin (α * v),
          deriv f u * sinh (β * v), deriv f u * cosh (β * v)] := rfl

@[simp, grind =] lemma rotNormal_first (k : RotType) (α β : ℝ) (f g : ℝ → ℝ) :
    rotNormal k .first α β f g = rotNormal1 k α β f g := rfl

@[simp, grind =] lemma rotNormal_second (k : RotType) (α β : ℝ) (f g : ℝ → ℝ) :
    rotNormal k .second α β f g = rotNormal2 k α β f g := rfl

@[simp, grind =] lemma rotFrameSign_first : rotFrameSign .first = ![1, -1, 1, 1] := rfl
@[simp, grind =] lemma rotFrameSign_second : rotFrameSign .second = ![-1, 1, 1, 1] := rfl

@[simp, grind =] lemma rotFrame_apply_zero (k : RotType) (α β : ℝ) (f g : ℝ → ℝ)
    (p : Fin 2 → ℝ) : rotFrame k α β f g p 0 = rotTangent1 k α β f g p := rfl

@[simp, grind =] lemma rotFrame_apply_one (k : RotType) (α β : ℝ) (f g : ℝ → ℝ)
    (p : Fin 2 → ℝ) : rotFrame k α β f g p 1 = rotTangent2 k α β f g p := rfl

@[simp, grind =] lemma rotFrame_apply_two (k : RotType) (α β : ℝ) (f g : ℝ → ℝ)
    (p : Fin 2 → ℝ) : rotFrame k α β f g p 2 = rotNormal1 k α β f g p := rfl

@[simp, grind =] lemma rotFrame_apply_three (k : RotType) (α β : ℝ) (f g : ℝ → ℝ)
    (p : Fin 2 → ℝ) : rotFrame k α β f g p 3 = rotNormal2 k α β f g p := rfl

lemma rotFrame_eq (k : RotType) (α β : ℝ) (f g : ℝ → ℝ) (p : Fin 2 → ℝ) :
    rotFrame k α β f g p = ![rotTangent1 k α β f g p, rotTangent2 k α β f g p,
      rotNormal1 k α β f g p, rotNormal2 k α β f g p] := rfl

section FrameOrthogonality

private lemma minkowski31Inner_smul (c₁ c₂ : ℝ) (w₁ w₂ : Fin 4 → ℝ) :
    minkowski31Inner (c₁ • w₁) (c₂ • w₂) = c₁ * c₂ * minkowski31Inner w₁ w₂ := by
  rw [minkowski31Inner_def, signedInner_smul_left, signedInner_smul_right, ← minkowski31Inner_def]
  ring

private lemma inner_rotTangent1_self {k : RotType} {α β : ℝ} {f g : ℝ → ℝ} {u v : ℝ}
    (hreg : IsRotRegularAt k α β f g u) :
    minkowski31Inner (rotTangent1 k α β f g ![u, v]) (rotTangent1 k α β f g ![u, v]) =
      rotFrameSign k 0 := by
  have hsp := hreg.speedFactor_pos
  rw [rotTangent1, minkowski31Inner_smul]
  simp only [Matrix.cons_val_zero]
  rw [minkowski31Inner_def, ← firstFundForm_apply, firstFundForm_rotSurface hreg,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_zero,
    firstCoeffE_eq_neg_sign_mul_speedFactor]
  have halg : 1 / Real.sqrt (speedFactor k f g u) * (1 / Real.sqrt (speedFactor k f g u)) *
      (-k.sign * speedFactor k f g u) = -k.sign := by
    rw [div_mul_div_comm, one_mul, ← sq, Real.sq_sqrt hsp.le]
    field_simp [hsp.ne']
  rw [halg]
  cases k <;> simp

private lemma inner_rotTangent2_self {k : RotType} {α β : ℝ} {f g : ℝ → ℝ} {u v : ℝ}
    (hreg : IsRotRegularAt k α β f g u) :
    minkowski31Inner (rotTangent2 k α β f g ![u, v]) (rotTangent2 k α β f g ![u, v]) =
      rotFrameSign k 1 := by
  have hrd := hreg.radiusFactor_pos
  rw [rotTangent2, minkowski31Inner_smul]
  simp only [Matrix.cons_val_zero]
  rw [minkowski31Inner_def, ← firstFundForm_apply, firstFundForm_rotSurface hreg,
    Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_zero, firstCoeffG_eq_sign_mul_radiusFactor]
  have halg : 1 / Real.sqrt (radiusFactor k α β f g u) *
      (1 / Real.sqrt (radiusFactor k α β f g u)) *
      (k.sign * radiusFactor k α β f g u) = k.sign := by
    rw [div_mul_div_comm, one_mul, ← sq, Real.sq_sqrt hrd.le]
    field_simp [hrd.ne']
  rw [halg]
  cases k <;> simp

private lemma inner_rotTangent1_rotTangent2 {k : RotType} {α β : ℝ} {f g : ℝ → ℝ} {u v : ℝ}
    (hreg : IsRotRegularAt k α β f g u) :
    minkowski31Inner (rotTangent1 k α β f g ![u, v]) (rotTangent2 k α β f g ![u, v]) = 0 := by
  rw [rotTangent1, rotTangent2, minkowski31Inner_smul]
  simp only [Matrix.cons_val_zero]
  rw [minkowski31Inner_def, ← firstFundForm_apply, firstFundForm_rotSurface hreg]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero]

private lemma inner_rotNormal1_self {k : RotType} {α β : ℝ} {f g : ℝ → ℝ} {u v : ℝ}
    (hreg : IsRotRegularAt k α β f g u) :
    minkowski31Inner (rotNormal1 k α β f g ![u, v]) (rotNormal1 k α β f g ![u, v]) = 1 := by
  have htrig : cos (α * v) ^ 2 + sin (α * v) ^ 2 = 1 := cos_sq_add_sin_sq (α * v)
  have hhyp : cosh (β * v) ^ 2 - sinh (β * v) ^ 2 = 1 := cosh_sq_sub_sinh_sq (β * v)
  cases k
  · have hsp := hreg.speedFactor_pos
    rw [rotNormal1_first, minkowski31Inner_smul, minkowski31Inner_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    have hnum : deriv g u * cos (α * v) * (deriv g u * cos (α * v)) +
        deriv g u * sin (α * v) * (deriv g u * sin (α * v)) +
        -(deriv f u * cosh (β * v)) * -(deriv f u * cosh (β * v)) -
        -(deriv f u * sinh (β * v)) * -(deriv f u * sinh (β * v)) =
        speedFactor .first f g u := by
      rw [speedFactor_first]
      linear_combination (deriv g u ^ 2) * htrig + (deriv f u ^ 2) * hhyp
    rw [hnum, div_mul_div_comm, one_mul, ← sq, Real.sq_sqrt hsp.le]
    field_simp [hsp.ne']
  · have hrd := hreg.radiusFactor_pos
    rw [rotNormal1_second, minkowski31Inner_smul, minkowski31Inner_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    have hnum : β * g u * sin (α * v) * (β * g u * sin (α * v)) +
        -(β * g u * cos (α * v)) * -(β * g u * cos (α * v)) +
        α * f u * cosh (β * v) * (α * f u * cosh (β * v)) -
        α * f u * sinh (β * v) * (α * f u * sinh (β * v)) =
        radiusFactor .second α β f g u := by
      rw [radiusFactor_second]
      linear_combination (β ^ 2 * g u ^ 2) * htrig + (α ^ 2 * f u ^ 2) * hhyp
    rw [hnum, div_mul_div_comm, one_mul, ← sq, Real.sq_sqrt hrd.le]
    field_simp [hrd.ne']

private lemma inner_rotNormal2_self {k : RotType} {α β : ℝ} {f g : ℝ → ℝ} {u v : ℝ}
    (hreg : IsRotRegularAt k α β f g u) :
    minkowski31Inner (rotNormal2 k α β f g ![u, v]) (rotNormal2 k α β f g ![u, v]) = 1 := by
  have htrig : cos (α * v) ^ 2 + sin (α * v) ^ 2 = 1 := cos_sq_add_sin_sq (α * v)
  have hhyp : cosh (β * v) ^ 2 - sinh (β * v) ^ 2 = 1 := cosh_sq_sub_sinh_sq (β * v)
  cases k
  · have hrd := hreg.radiusFactor_pos
    rw [rotNormal2_first, minkowski31Inner_smul, minkowski31Inner_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    have hnum : -(β * g u * sin (α * v)) * -(β * g u * sin (α * v)) +
        β * g u * cos (α * v) * (β * g u * cos (α * v)) +
        α * f u * sinh (β * v) * (α * f u * sinh (β * v)) -
        α * f u * cosh (β * v) * (α * f u * cosh (β * v)) =
        radiusFactor .first α β f g u := by
      rw [radiusFactor_first]
      linear_combination (β ^ 2 * g u ^ 2) * htrig - (α ^ 2 * f u ^ 2) * hhyp
    rw [hnum, div_mul_div_comm, one_mul, ← sq, Real.sq_sqrt hrd.le]
    field_simp [hrd.ne']
  · have hsp := hreg.speedFactor_pos
    rw [rotNormal2_second, minkowski31Inner_smul, minkowski31Inner_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    have hnum : deriv g u * cos (α * v) * (deriv g u * cos (α * v)) +
        deriv g u * sin (α * v) * (deriv g u * sin (α * v)) +
        deriv f u * sinh (β * v) * (deriv f u * sinh (β * v)) -
        deriv f u * cosh (β * v) * (deriv f u * cosh (β * v)) =
        speedFactor .second f g u := by
      rw [speedFactor_second]
      linear_combination (deriv g u ^ 2) * htrig - (deriv f u ^ 2) * hhyp
    rw [hnum, div_mul_div_comm, one_mul, ← sq, Real.sq_sqrt hsp.le]
    field_simp [hsp.ne']

private lemma minkowski31Inner_smul_right (c : ℝ) (w₁ w₂ : Fin 4 → ℝ) :
    minkowski31Inner w₁ (c • w₂) = c * minkowski31Inner w₁ w₂ := by
  rw [minkowski31Inner_def, signedInner_smul_right, ← minkowski31Inner_def]

private lemma inner_rotTangent_rotNormal_zero {k : RotType} {α β : ℝ} {f g : ℝ → ℝ} {u v : ℝ}
    (hreg : IsRotRegularAt k α β f g u) :
    minkowski31Inner (rotTangent1 k α β f g ![u, v]) (rotNormal1 k α β f g ![u, v]) = 0 ∧
    minkowski31Inner (rotTangent1 k α β f g ![u, v]) (rotNormal2 k α β f g ![u, v]) = 0 ∧
    minkowski31Inner (rotTangent2 k α β f g ![u, v]) (rotNormal1 k α β f g ![u, v]) = 0 ∧
    minkowski31Inner (rotTangent2 k α β f g ![u, v]) (rotNormal2 k α β f g ![u, v]) = 0 ∧
    minkowski31Inner (rotNormal1 k α β f g ![u, v]) (rotNormal2 k α β f g ![u, v]) = 0 := by
  have hf := hreg.contDiffAt_fst.differentiableAt (by norm_num)
  have hg := hreg.contDiffAt_snd.differentiableAt (by norm_num)
  have htrig : cos (α * v) ^ 2 + sin (α * v) ^ 2 = 1 := cos_sq_add_sin_sq (α * v)
  have hhyp : cosh (β * v) ^ 2 - sinh (β * v) ^ 2 = 1 := cosh_sq_sub_sinh_sq (β * v)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · cases k
    · rw [rotTangent1, coordPartial_zero_rotSurface hf hg, rotNormal1_first,
        minkowski31Inner_smul_right, minkowski31Inner_apply]
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail,
        Function.comp_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
      linear_combination
        ((Real.sqrt (speedFactor .first f g u))⁻¹ ^ 2 * deriv f u * deriv g u) * htrig -
        ((Real.sqrt (speedFactor .first f g u))⁻¹ ^ 2 * deriv f u * deriv g u) * hhyp
    · rw [rotTangent1, coordPartial_zero_rotSurface hf hg, rotNormal1_second,
        minkowski31Inner_smul_right, minkowski31Inner_apply]
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail,
        Function.comp_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
      ring
  · cases k
    · rw [rotTangent1, coordPartial_zero_rotSurface hf hg, rotNormal2_first,
        minkowski31Inner_smul_right, minkowski31Inner_apply]
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail,
        Function.comp_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
      ring
    · rw [rotTangent1, coordPartial_zero_rotSurface hf hg, rotNormal2_second,
        minkowski31Inner_smul_right, minkowski31Inner_apply]
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail,
        Function.comp_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
      linear_combination
        ((Real.sqrt (speedFactor .second f g u))⁻¹ ^ 2 * deriv f u * deriv g u) * htrig -
        ((Real.sqrt (speedFactor .second f g u))⁻¹ ^ 2 * deriv f u * deriv g u) * hhyp
  · cases k
    · rw [rotTangent2, coordPartial_one_rotSurface, rotNormal1_first,
        minkowski31Inner_smul_right, minkowski31Inner_apply]
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail,
        Function.comp_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
      ring
    · rw [rotTangent2, coordPartial_one_rotSurface, rotNormal1_second,
        minkowski31Inner_smul_right, minkowski31Inner_apply]
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail,
        Function.comp_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
      linear_combination
        -((Real.sqrt (radiusFactor .second α β f g u))⁻¹ ^ 2 * α * f u * β * g u) * htrig +
        ((Real.sqrt (radiusFactor .second α β f g u))⁻¹ ^ 2 * α * f u * β * g u) * hhyp
  · cases k
    · rw [rotTangent2, coordPartial_one_rotSurface, rotNormal2_first,
        minkowski31Inner_smul_right, minkowski31Inner_apply]
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail,
        Function.comp_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
      linear_combination
        ((Real.sqrt (radiusFactor .first α β f g u))⁻¹ ^ 2 * α * f u * β * g u) * htrig -
        ((Real.sqrt (radiusFactor .first α β f g u))⁻¹ ^ 2 * α * f u * β * g u) * hhyp
    · rw [rotTangent2, coordPartial_one_rotSurface, rotNormal2_second,
        minkowski31Inner_smul_right, minkowski31Inner_apply]
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail,
        Function.comp_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
      ring
  · cases k
    · rw [rotNormal1_first, rotNormal2_first, minkowski31Inner_smul, minkowski31Inner_apply]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
        Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
      ring
    · rw [rotNormal1_second, rotNormal2_second, minkowski31Inner_smul, minkowski31Inner_apply]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
        Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
      ring

end FrameOrthogonality

private lemma forall_fin4 (P : Fin 4 → Prop) :
    (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3⟩, fun ⟨h0, h1, h2, h3⟩ i ↦ by fin_cases i <;> assumption⟩

/-- The moving frame `(t₁, t₂, n₁, n₂)` is a pseudo-orthonormal frame in $\mathbb{E}_1^4$
with causal signs `rotFrameSign k`. -/
theorem isPseudoOrthonormalFrame_rotFrame {k : RotType} {α β : ℝ} {f g : ℝ → ℝ} {u v : ℝ}
    (hreg : IsRotRegularAt k α β f g u) :
    IsPseudoOrthonormalFrame minkowski31Sign (rotFrameSign k) (rotFrame k α β f g ![u, v]) := by
  rcases inner_rotTangent_rotNormal_zero (v := v) hreg with ⟨h02, h03, h12, h13, h23⟩
  refine ⟨fun i ↦ ?_, ?_⟩
  · cases k <;> fin_cases i <;> norm_num
  · rw [forall_fin4]
    simp_rw [forall_fin4, ← minkowski31Inner_def, rotFrame_apply_zero, rotFrame_apply_one,
      rotFrame_apply_two, rotFrame_apply_three]
    simp only [ite_true, ite_false,
      show (0 : Fin 4) ≠ 1 by decide, show (0 : Fin 4) ≠ 2 by decide,
      show (0 : Fin 4) ≠ 3 by decide, show (1 : Fin 4) ≠ 0 by decide,
      show (1 : Fin 4) ≠ 2 by decide, show (1 : Fin 4) ≠ 3 by decide,
      show (2 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 1 by decide,
      show (2 : Fin 4) ≠ 3 by decide, show (3 : Fin 4) ≠ 0 by decide,
      show (3 : Fin 4) ≠ 1 by decide, show (3 : Fin 4) ≠ 2 by decide]
    refine ⟨⟨inner_rotTangent1_self hreg, inner_rotTangent1_rotTangent2 hreg, h02, h03⟩,
      ⟨?_, inner_rotTangent2_self hreg, h12, h13⟩,
      ⟨?_, ?_, ?_, h23⟩,
      ⟨?_, ?_, ?_, ?_⟩⟩
    · rw [minkowski31Inner_comm]; exact inner_rotTangent1_rotTangent2 hreg
    · rw [minkowski31Inner_comm]; exact h02
    · rw [minkowski31Inner_comm]; exact h12
    · rw [inner_rotNormal1_self hreg]; cases k <;> norm_num
    · rw [minkowski31Inner_comm]; exact h03
    · rw [minkowski31Inner_comm]; exact h13
    · rw [minkowski31Inner_comm]; exact h23
    · rw [inner_rotNormal2_self hreg]; cases k <;> norm_num

/-- Both `rotNormal1` and `rotNormal2` are spacelike unit normal fields to `rotSurface`. -/
theorem isUnitNormalAt_rotNormal {k j : RotType} {α β : ℝ} {f g : ℝ → ℝ} {u v : ℝ}
    (hreg : IsRotRegularAt k α β f g u) :
    IsUnitNormalAt minkowski31Sign (rotSurface k α β f g) (rotNormal k j α β f g) ![u, v] := by
  have hfr := isPseudoOrthonormalFrame_rotFrame (v := v) hreg
  have hs_ne : Real.sqrt (speedFactor k f g u) ≠ 0 :=
    (Real.sqrt_pos.mpr hreg.speedFactor_pos).ne'
  have hr_ne : Real.sqrt (radiusFactor k α β f g u) ≠ 0 :=
    (Real.sqrt_pos.mpr hreg.radiusFactor_pos).ne'
  have horth0 : ∀ (idx : Fin 4), idx ≠ 0 →
      signedInner minkowski31Sign (coordPartial 0 (rotSurface k α β f g) ![u, v])
        (rotFrame k α β f g ![u, v] idx) = 0 := by
    intro idx hidx
    have h0 := hfr.signedInner_of_ne hidx.symm
    change signedInner minkowski31Sign
      ((1 / Real.sqrt (speedFactor k f g u)) • coordPartial 0 (rotSurface k α β f g) ![u, v])
      (rotFrame k α β f g ![u, v] idx) = 0 at h0
    rw [signedInner_smul_left] at h0
    exact (mul_eq_zero.mp h0).resolve_left (div_ne_zero one_ne_zero hs_ne)
  have horth1 : ∀ (idx : Fin 4), idx ≠ 1 →
      signedInner minkowski31Sign (coordPartial 1 (rotSurface k α β f g) ![u, v])
        (rotFrame k α β f g ![u, v] idx) = 0 := by
    intro idx hidx
    have h1 := hfr.signedInner_of_ne hidx.symm
    change signedInner minkowski31Sign
      ((1 / Real.sqrt (radiusFactor k α β f g u)) • coordPartial 1 (rotSurface k α β f g) ![u, v])
      (rotFrame k α β f g ![u, v] idx) = 0 at h1
    rw [signedInner_smul_left] at h1
    exact (mul_eq_zero.mp h1).resolve_left (div_ne_zero one_ne_zero hr_ne)
  cases j
  · refine ⟨?_, fun a ↦ ?_⟩
    · have hself : minkowski31Inner (rotNormal1 k α β f g ![u, v])
          (rotNormal1 k α β f g ![u, v]) = 1 := inner_rotNormal1_self hreg
      rw [rotNormal_first, ← minkowski31Inner_def, hself]; norm_num
    · fin_cases a
      · exact horth0 2 (by decide)
      · exact horth1 2 (by decide)
  · refine ⟨?_, fun a ↦ ?_⟩
    · have hself : minkowski31Inner (rotNormal2 k α β f g ![u, v])
          (rotNormal2 k α β f g ![u, v]) = 1 := inner_rotNormal2_self hreg
      rw [rotNormal_second, ← minkowski31Inner_def, hself]; norm_num
    · fin_cases a
      · exact horth0 3 (by decide)
      · exact horth1 3 (by decide)

/-- Causal character of the moving frame vectors: `t₁` is spacelike for $\mathcal{S}_1$ and
timelike for $\mathcal{S}_2$, `t₂` is timelike for $\mathcal{S}_1$ and spacelike for
$\mathcal{S}_2$, and both `n₁, n₂` are spacelike. -/
theorem causal_rotFrame {k : RotType} {α β : ℝ} {f g : ℝ → ℝ} {u v : ℝ}
    (hreg : IsRotRegularAt k α β f g u) :
    (k = .first → IsSpacelike31 (rotTangent1 k α β f g ![u, v]) ∧
        IsTimelike31 (rotTangent2 k α β f g ![u, v])) ∧
      (k = .second → IsTimelike31 (rotTangent1 k α β f g ![u, v]) ∧
        IsSpacelike31 (rotTangent2 k α β f g ![u, v])) ∧
      IsSpacelike31 (rotNormal1 k α β f g ![u, v]) ∧
      IsSpacelike31 (rotNormal2 k α β f g ![u, v]) := by
  have ht1 := inner_rotTangent1_self (v := v) hreg
  have ht2 := inner_rotTangent2_self (v := v) hreg
  have hn1 := inner_rotNormal1_self (v := v) hreg
  have hn2 := inner_rotNormal2_self (v := v) hreg
  refine ⟨fun hk ↦ ?_, fun hk ↦ ?_, ?_, ?_⟩
  · subst hk
    exact ⟨by rw [isSpacelike31_iff, minkowski31Quad_def, ht1]; norm_num,
      by rw [isTimelike31_iff, minkowski31Quad_def, ht2]; norm_num⟩
  · subst hk
    exact ⟨by rw [isTimelike31_iff, minkowski31Quad_def, ht1]; norm_num,
      by rw [isSpacelike31_iff, minkowski31Quad_def, ht2]; norm_num⟩
  · rw [isSpacelike31_iff, minkowski31Quad_def, hn1]; norm_num
  · rw [isSpacelike31_iff, minkowski31Quad_def, hn2]; norm_num

end

end Papers.arxiv_2305_18237
