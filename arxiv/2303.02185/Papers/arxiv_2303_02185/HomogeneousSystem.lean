module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Hassan Abdelraouf, Eric Feron, and Jeff Shamma,
"Algebraic Lyapunov Functions for Homogeneous Dynamic Systems", arXiv:2303.02185 (v1),
https://arxiv.org/abs/2303.02185. Original paper copyright (c) 2023 Hassan Abdelraouf, Eric Feron,
and Jeff Shamma, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (Section 5, https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors or copyright holders is implied. See
Papers/arxiv-2303.02185/README.md. -/

public import PaperLib.Analysis.ODE.ControlBarrier
public import PaperLib.Optimization.Control.Riccati.ContinuousExistence

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Homogeneous Vector Fields, Linear Dynamical Systems, and Quadratic Lyapunov Stability

This module formalizes the preliminaries on homogeneous autonomous dynamical systems, linear
time-invariant (LTI) systems, and the equivalence between Hurwitz stability and strict quadratic
Lyapunov functions:

1. **Homogeneous and positively homogeneous vector fields**:
   - `IsPosHomogeneousField` (`f (c • x) = c ^ (ν + 1) • f x` for all `c > 0` and `ν : ℝ`) and
     `IsHomogeneousField` (`f (c • x) = c ^ (ν + 1) • f x` for all `c : ℝ` and `ν : ℕ`), with
     evaluation, vector-space closure (`zero`, `neg`, `add`, `sub`, `const_smul`), and equilibrium
     vanishing at the origin (`IsPosHomogeneousField.map_zero_of_ne_neg_one`,
     `IsHomogeneousField.map_zero`, and the `ν = -1` sharpness check
     `isPosHomogeneousField_neg_one_const`).
   - Trajectory dilation symmetry (`IsPosHomogeneousField.isLocalForwardODESol_smul`,
     `IsPosHomogeneousField.isLocalForwardODESol_smul_of_mul`,
     `IsPosHomogeneousField.isGlobalForwardODESol_smul`,
     `IsHomogeneousField.isGlobalForwardODESol_smul`): scaling initial states by `c > 0`
     dilates forward solutions according to `t ↦ c • x (c ^ ν * t)`.
2. **Linear dynamical systems on Euclidean space**:
   - `linearVecField` and its bundled continuous linear map `linearVecCLM`, Fréchet
     differentiability (`hasFDerivAt_linearVecField`), global Lipschitz continuity
     (`exists_lipschitzWith_linearVecField`), degree-`0` homogeneity
     (`isHomogeneousField_zero_linearVecField`,
     `isPosHomogeneousField_zero_linearVecField`), and global forward trajectory existence and
     uniqueness on `[0, ∞)` (`existsUnique_isGlobalForwardODESol_linearVecField`).
3. **Hurwitz–quadratic-Lyapunov equivalence and exponential stability**:
   - `quadLyapunovFun` ($V(x) = x^{\mathsf{T}} P x$), strict positivity and compact-sphere norm
     sandwich bounds for positive-definite `P` (`quadLyapunovFun_pos_of_posDef`,
     `exists_norm_sq_bounds_quadLyapunovFun`), Fréchet derivative for symmetric `P`
     (`hasFDerivAt_quadLyapunovFun_of_isSymm`), and right-derivative identity along linear
     trajectories (`hasDerivWithinAt_quadLyapunovFun_along_linearVecField`).
   - Exact equivalence between `Matrix.IsHurwitzStable A` and existence of a (symmetric)
     positive-definite matrix `P` with `-(Aᵀ * P + P * A)` positive definite
     (`isHurwitzStable_iff_exists_posDef_lyapunov`,
     `isHurwitzStable_iff_exists_isSymm_posDef_lyapunov`), together with global exponential
     decay and exponential/asymptotic stability of the origin
     (`exists_exp_decay_of_posDef_lyapunov`,
     `isExpStableOn_linearVecField_of_posDef_lyapunov`,
     `isAsympStableOn_linearVecField_of_posDef_lyapunov`,
     `exists_exp_decay_linearVecField_of_isHurwitzStable`,
     `isExpStableOn_linearVecField_of_isHurwitzStable`).

## Main declarations

* `IsPosHomogeneousField`, `isPosHomogeneousField_def`, `isPosHomogeneousField_iff`,
  `IsPosHomogeneousField.apply_smul`, `isPosHomogeneousField_zero`,
  `IsPosHomogeneousField.neg`, `IsPosHomogeneousField.add`,
  `IsPosHomogeneousField.sub`, `IsPosHomogeneousField.const_smul`,
  `IsPosHomogeneousField.map_zero_of_ne_neg_one`, `isPosHomogeneousField_neg_one_const`.
* `IsHomogeneousField`, `isHomogeneousField_def`, `isHomogeneousField_iff`,
  `IsHomogeneousField.apply_smul`, `isHomogeneousField_zero`,
  `IsHomogeneousField.neg`, `IsHomogeneousField.add`,
  `IsHomogeneousField.sub`, `IsHomogeneousField.const_smul`,
  `IsHomogeneousField.isPosHomogeneousField`, `IsHomogeneousField.map_zero`.
* `IsPosHomogeneousField.isLocalForwardODESol_smul`,
  `IsPosHomogeneousField.isLocalForwardODESol_smul_of_mul`,
  `IsPosHomogeneousField.isGlobalForwardODESol_smul`,
  `IsHomogeneousField.isGlobalForwardODESol_smul`.
* `linearVecField`, `linearVecField_def`, `linearVecField_apply`,
  `ofLp_linearVecField`, `linearVecField_zero`, `linearVecField_zero_matrix`,
  `linearVecField_neg`, `linearVecField_add`, `linearVecField_sub`,
  `linearVecField_smul`, `linearVecCLM`, `linearVecCLM_def`, `linearVecCLM_apply`,
  `continuous_linearVecField`, `hasFDerivAt_linearVecField`,
  `exists_lipschitzWith_linearVecField`, `isHomogeneousField_zero_linearVecField`,
  `isPosHomogeneousField_zero_linearVecField`,
  `existsUnique_isGlobalForwardODESol_linearVecField`.
* `quadLyapunovFun`, `quadLyapunovFun_def`, `quadLyapunovFun_apply`,
  `quadLyapunovFun_eq_inner`, `quadLyapunovFun_zero`, `quadLyapunovFun_neg`,
  `quadLyapunovFun_smul`, `continuous_quadLyapunovFun`,
  `quadLyapunovFun_nonneg_of_posSemidef`, `quadLyapunovFun_pos_of_posDef`,
  `exists_norm_sq_bounds_quadLyapunovFun`, `hasFDerivAt_quadLyapunovFun_of_isSymm`,
  `hasDerivWithinAt_quadLyapunovFun_along_linearVecField`.
* `isHurwitzStable_iff_exists_posDef_lyapunov`,
  `isHurwitzStable_iff_exists_isSymm_posDef_lyapunov`,
  `exists_exp_decay_of_posDef_lyapunov`,
  `isExpStableOn_linearVecField_of_posDef_lyapunov`,
  `isAsympStableOn_linearVecField_of_posDef_lyapunov`,
  `exists_exp_decay_linearVecField_of_isHurwitzStable`,
  `isExpStableOn_linearVecField_of_isHurwitzStable`.

## Source correspondence

Corresponds to Section 2 (`Preliminaries`) of `arXiv:2303.02185v1` (`main.tex`, lines 50–70):
- Autonomous homogeneous system `\label{system}` (`\frac{d}{dt} x = f(x)`, `f(0) = 0`,
  `x(0) = x_0`) and Definition 1 (degree-`ν` homogeneity): `IsPosHomogeneousField`,
  `IsHomogeneousField`, `IsPosHomogeneousField.map_zero_of_ne_neg_one`,
  `IsHomogeneousField.map_zero`, `IsPosHomogeneousField.isLocalForwardODESol_smul`,
  `IsPosHomogeneousField.isGlobalForwardODESol_smul`.
- Linear system `\label{linear system}` (`\frac{d}{dt} x = A x`, `x(0) = x_0`) and its degree-`0`
  homogeneity (`main.tex`, lines 62–67): `linearVecField`, `linearVecCLM`,
  `isHomogeneousField_zero_linearVecField`, `isPosHomogeneousField_zero_linearVecField`,
  `existsUnique_isGlobalForwardODESol_linearVecField`.
- Hurwitz stability and quadratic Lyapunov functions $V(x) = x^{\mathsf{T}} P x$ (`main.tex`,
  lines 68–69): `quadLyapunovFun`, `hasDerivWithinAt_quadLyapunovFun_along_linearVecField`,
  `isHurwitzStable_iff_exists_posDef_lyapunov`,
  `isHurwitzStable_iff_exists_isSymm_posDef_lyapunov`,
  `exists_exp_decay_of_posDef_lyapunov`,
  `isExpStableOn_linearVecField_of_posDef_lyapunov`.
-/

@[expose] public section

namespace Papers.arxiv_2303_02185

open Filter Metric ODE Set
open scoped NNReal RealInnerProductSpace Matrix Topology

/-! ## 1. Homogeneous Vector Fields and Trajectory Dilation Symmetry -/

section HomogeneousField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A vector field `f : E → E` on a real normed space is **positively homogeneous of degree `ν`**
(`ν : ℝ`) if `f (c • x) = (c ^ (ν + 1)) • f x` for every positive scalar `c > 0` and state `x : E`.
Under this dynamical-systems degree convention, degree `0` corresponds to linear scaling
`f (c • x) = c • f x`. -/
def IsPosHomogeneousField (ν : ℝ) (f : E → E) : Prop :=
  ∀ c : ℝ, 0 < c → ∀ x : E, f (c • x) = (c ^ (ν + 1)) • f x

/-- Defining equality for `ODE.IsPosHomogeneousField`. -/
theorem isPosHomogeneousField_def (ν : ℝ) (f : E → E) :
    IsPosHomogeneousField ν f = (∀ c : ℝ, 0 < c → ∀ x : E, f (c • x) = (c ^ (ν + 1)) • f x) := rfl

@[simp, grind =]
theorem isPosHomogeneousField_iff {ν : ℝ} {f : E → E} :
    IsPosHomogeneousField ν f ↔ ∀ c : ℝ, 0 < c → ∀ x : E, f (c • x) = (c ^ (ν + 1)) • f x :=
  Iff.rfl

/-- Positive scalar homogeneity identity `f (c • x) = (c ^ (ν + 1)) • f x` for `c > 0`. -/
theorem IsPosHomogeneousField.apply_smul {ν : ℝ} {f : E → E} (hf : IsPosHomogeneousField ν f)
    {c : ℝ} (hc : 0 < c) (x : E) :
    f (c • x) = (c ^ (ν + 1)) • f x :=
  hf c hc x

/-- The zero vector field is positively homogeneous of every real degree `ν`. -/
theorem isPosHomogeneousField_zero (ν : ℝ) : IsPosHomogeneousField ν (0 : E → E) :=
  fun _ _ _ ↦ by simp

/-- Positive homogeneity of degree `ν` is preserved under negation. -/
theorem IsPosHomogeneousField.neg {ν : ℝ} {f : E → E} (hf : IsPosHomogeneousField ν f) :
    IsPosHomogeneousField ν (-f) :=
  fun c hc x ↦ by simp only [Pi.neg_apply, hf.apply_smul hc x, smul_neg]

/-- Positive homogeneity of degree `ν` is preserved under pointwise addition. -/
theorem IsPosHomogeneousField.add {ν : ℝ} {f g : E → E}
    (hf : IsPosHomogeneousField ν f) (hg : IsPosHomogeneousField ν g) :
    IsPosHomogeneousField ν (f + g) :=
  fun c hc x ↦ by simp only [Pi.add_apply, hf.apply_smul hc x, hg.apply_smul hc x, smul_add]

/-- Positive homogeneity of degree `ν` is preserved under pointwise subtraction. -/
theorem IsPosHomogeneousField.sub {ν : ℝ} {f g : E → E}
    (hf : IsPosHomogeneousField ν f) (hg : IsPosHomogeneousField ν g) :
    IsPosHomogeneousField ν (f - g) :=
  fun c hc x ↦ by simp only [Pi.sub_apply, hf.apply_smul hc x, hg.apply_smul hc x, smul_sub]

/-- Positive homogeneity of degree `ν` is preserved under real scalar multiplication. -/
theorem IsPosHomogeneousField.const_smul {ν : ℝ} {f : E → E}
    (hf : IsPosHomogeneousField ν f) (a : ℝ) :
    IsPosHomogeneousField ν (a • f) :=
  fun c hc x ↦ by simp only [Pi.smul_apply, hf.apply_smul hc x, smul_comm a]

/-- Every positively homogeneous vector field of degree `ν ≠ -1` vanishes at the origin, so `0` is
an equilibrium point. -/
theorem IsPosHomogeneousField.map_zero_of_ne_neg_one {ν : ℝ} {f : E → E}
    (hf : IsPosHomogeneousField ν f) (hν : ν ≠ -1) : f 0 = 0 := by
  have h2 : f 0 = (2 : ℝ) ^ (ν + 1) • f 0 := by
    simpa only [smul_zero] using hf.apply_smul two_pos (0 : E)
  have hexp_ne : ν + 1 ≠ 0 := fun h ↦ hν (by linarith)
  have hpow_ne : (2 : ℝ) ^ (ν + 1) ≠ 1 := by
    rcases lt_or_gt_of_ne hexp_ne with hlt | hgt
    · exact ne_of_lt (by simpa using Real.rpow_lt_rpow_of_exponent_lt one_lt_two hlt)
    · exact ne_of_gt (Real.one_lt_rpow one_lt_two hgt)
  have hsub : ((2 : ℝ) ^ (ν + 1) - 1) • f 0 = 0 := by
    rw [sub_smul, one_smul, ← h2, sub_self]
  exact (smul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hpow_ne)

/-- Any constant vector field `x ↦ v` is positively homogeneous of critical degree `-1`, showing
that `ν ≠ -1` cannot be dropped in `ODE.IsPosHomogeneousField.map_zero_of_ne_neg_one`. -/
theorem isPosHomogeneousField_neg_one_const (v : E) :
    IsPosHomogeneousField (-1) (fun _ : E ↦ v) :=
  fun c _ _ ↦ by simp

/-- A vector field `f : E → E` on a real normed space is **homogeneous of degree `ν : ℕ`** across
all real scalars if `f (c • x) = (c ^ (ν + 1)) • f x` for all `c : ℝ` and `x : E`. -/
def IsHomogeneousField (ν : ℕ) (f : E → E) : Prop :=
  ∀ c : ℝ, ∀ x : E, f (c • x) = (c ^ (ν + 1)) • f x

/-- Defining equality for `ODE.IsHomogeneousField`. -/
theorem isHomogeneousField_def (ν : ℕ) (f : E → E) :
    IsHomogeneousField ν f = (∀ c : ℝ, ∀ x : E, f (c • x) = (c ^ (ν + 1)) • f x) := rfl

@[simp, grind =]
theorem isHomogeneousField_iff {ν : ℕ} {f : E → E} :
    IsHomogeneousField ν f ↔ ∀ c : ℝ, ∀ x : E, f (c • x) = (c ^ (ν + 1)) • f x := Iff.rfl

/-- Scalar homogeneity identity `f (c • x) = (c ^ (ν + 1)) • f x` for arbitrary `c : ℝ`. -/
theorem IsHomogeneousField.apply_smul {ν : ℕ} {f : E → E} (hf : IsHomogeneousField ν f)
    (c : ℝ) (x : E) :
    f (c • x) = (c ^ (ν + 1)) • f x :=
  hf c x

/-- The zero vector field is homogeneous of every natural degree `ν`. -/
theorem isHomogeneousField_zero (ν : ℕ) : IsHomogeneousField ν (0 : E → E) :=
  fun _ _ ↦ by simp

/-- Full scalar homogeneity of degree `ν` is preserved under negation. -/
theorem IsHomogeneousField.neg {ν : ℕ} {f : E → E} (hf : IsHomogeneousField ν f) :
    IsHomogeneousField ν (-f) :=
  fun c x ↦ by simp only [Pi.neg_apply, hf.apply_smul c x, smul_neg]

/-- Full scalar homogeneity of degree `ν` is preserved under pointwise addition. -/
theorem IsHomogeneousField.add {ν : ℕ} {f g : E → E}
    (hf : IsHomogeneousField ν f) (hg : IsHomogeneousField ν g) :
    IsHomogeneousField ν (f + g) :=
  fun c x ↦ by simp only [Pi.add_apply, hf.apply_smul c x, hg.apply_smul c x, smul_add]

/-- Full scalar homogeneity of degree `ν` is preserved under pointwise subtraction. -/
theorem IsHomogeneousField.sub {ν : ℕ} {f g : E → E}
    (hf : IsHomogeneousField ν f) (hg : IsHomogeneousField ν g) :
    IsHomogeneousField ν (f - g) :=
  fun c x ↦ by simp only [Pi.sub_apply, hf.apply_smul c x, hg.apply_smul c x, smul_sub]

/-- Full scalar homogeneity of degree `ν` is preserved under real scalar multiplication. -/
theorem IsHomogeneousField.const_smul {ν : ℕ} {f : E → E}
    (hf : IsHomogeneousField ν f) (a : ℝ) :
    IsHomogeneousField ν (a • f) :=
  fun c x ↦ by simp only [Pi.smul_apply, hf.apply_smul c x, smul_comm a]

/-- Every vector field homogeneous of degree `ν : ℕ` across all real scalars is positively
homogeneous of real degree `(ν : ℝ)`. -/
theorem IsHomogeneousField.isPosHomogeneousField {ν : ℕ} {f : E → E}
    (hf : IsHomogeneousField ν f) :
    IsPosHomogeneousField (ν : ℝ) f := by
  intro c _ x
  rw [hf.apply_smul c x, show (ν : ℝ) + 1 = ((ν + 1 : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_natCast]

/-- Every vector field homogeneous of degree `ν : ℕ` across all real scalars vanishes at `0`. -/
theorem IsHomogeneousField.map_zero {ν : ℕ} {f : E → E} (hf : IsHomogeneousField ν f) :
    f 0 = 0 := by
  simpa only [zero_smul, zero_pow (Nat.succ_ne_zero ν)] using hf.apply_smul 0 0

/-- **Local trajectory dilation symmetry**: if `f` is positively homogeneous of degree `ν` and `x`
is a local forward ODE solution of $\dot{x} = f(x)$ on `[0, T]` starting at `x₀`, then for every
`c > 0` the rescaled curve `t ↦ c • x (c ^ ν * t)` is a local forward ODE solution on
`[0, T / c ^ ν]` starting at `c • x₀`. -/
theorem IsPosHomogeneousField.isLocalForwardODESol_smul {ν : ℝ} {f : E → E}
    (hf : IsPosHomogeneousField ν f) {c : ℝ} (hc : 0 < c) {x₀ : E} {T : ℝ} {x : ℝ → E}
    (hx : IsLocalForwardODESol f Set.univ x₀ T x) :
    IsLocalForwardODESol f Set.univ (c • x₀) (T / c ^ ν) (fun t ↦ c • x (c ^ ν * t)) := by
  have hcν : 0 < c ^ ν := Real.rpow_pos_of_pos hc ν
  have hmaps : MapsTo (fun s : ℝ ↦ c ^ ν * s) (Icc 0 (T / c ^ ν)) (Icc 0 T) := fun s hs ↦
    ⟨mul_nonneg hcν.le hs.1,
      (mul_le_mul_of_nonneg_left hs.2 hcν.le).trans_eq (mul_div_cancel₀ T hcν.ne')⟩
  rw [isLocalForwardODESol_iff]
  refine ⟨div_nonneg hx.nonneg hcν.le, by simp [hx.apply_zero], fun _ _ ↦ mem_univ _, fun t ht ↦ ?_⟩
  have hscale : HasDerivWithinAt (fun s : ℝ ↦ c ^ ν * s) (c ^ ν) (Icc 0 (T / c ^ ν)) t := by
    simpa only [mul_one] using ((hasDerivAt_id' t).const_mul (c ^ ν)).hasDerivWithinAt
  have hcomp : HasDerivWithinAt (fun s ↦ c • x (c ^ ν * s))
      (c • ((c ^ ν) • f (x (c ^ ν * t)))) (Icc 0 (T / c ^ ν)) t :=
    ((hx.hasDerivWithinAt (hmaps ht)).scomp t hscale hmaps).const_smul c
  refine hcomp.congr_deriv ?_
  rw [hf.apply_smul hc, smul_smul, Real.rpow_add hc, Real.rpow_one, mul_comm]

/-- **Local trajectory dilation symmetry on `[0, T]`**: if `f` is positively homogeneous of degree
`ν`, `0 < c`, and `x` is a local forward ODE solution on `[0, c ^ ν * T]` starting at `x₀`, then
`t ↦ c • x (c ^ ν * t)` is a local forward ODE solution on `[0, T]` starting at `c • x₀`. -/
theorem IsPosHomogeneousField.isLocalForwardODESol_smul_of_mul {ν : ℝ} {f : E → E}
    (hf : IsPosHomogeneousField ν f) {c : ℝ} (hc : 0 < c) {x₀ : E} {T : ℝ}
    {x : ℝ → E} (hx : IsLocalForwardODESol f Set.univ x₀ (c ^ ν * T) x) :
    IsLocalForwardODESol f Set.univ (c • x₀) T (fun t ↦ c • x (c ^ ν * t)) := by
  have h := hf.isLocalForwardODESol_smul hc hx
  rwa [mul_div_cancel_left₀ T (Real.rpow_pos_of_pos hc ν).ne'] at h

/-- **Global trajectory dilation symmetry**: if `f` is positively homogeneous of degree `ν` and `x`
is a global forward ODE solution of $\dot{x} = f(x)$ on `[0, ∞)` starting at `x₀`, then for every
`c > 0` the rescaled curve `t ↦ c • x (c ^ ν * t)` is a global forward ODE solution on `[0, ∞)`
starting at `c • x₀`. -/
theorem IsPosHomogeneousField.isGlobalForwardODESol_smul {ν : ℝ} {f : E → E}
    (hf : IsPosHomogeneousField ν f) {c : ℝ} (hc : 0 < c) {x₀ : E} {x : ℝ → E}
    (hx : IsGlobalForwardODESol f Set.univ x₀ x) :
    IsGlobalForwardODESol f Set.univ (c • x₀) (fun t ↦ c • x (c ^ ν * t)) := by
  have hcν : 0 < c ^ ν := Real.rpow_pos_of_pos hc ν
  have hmaps : MapsTo (fun s : ℝ ↦ c ^ ν * s) (Ici 0) (Ici 0) :=
    fun _ hs ↦ mul_nonneg hcν.le hs
  rw [isGlobalForwardODESol_iff]
  refine ⟨by simp [hx.apply_zero], fun _ _ ↦ mem_univ _, fun t ht ↦ ?_⟩
  have hscale : HasDerivWithinAt (fun s : ℝ ↦ c ^ ν * s) (c ^ ν) (Ici 0) t := by
    simpa only [mul_one] using ((hasDerivAt_id' t).const_mul (c ^ ν)).hasDerivWithinAt
  have hcomp : HasDerivWithinAt (fun s ↦ c • x (c ^ ν * s))
      (c • ((c ^ ν) • f (x (c ^ ν * t)))) (Ici 0) t :=
    ((hx.hasDerivWithinAt (hmaps ht)).scomp t hscale hmaps).const_smul c
  refine hcomp.congr_deriv ?_
  rw [hf.apply_smul hc, smul_smul, Real.rpow_add hc, Real.rpow_one, mul_comm]

/-- Global trajectory dilation symmetry for `ODE.IsHomogeneousField` (`ν : ℕ`) under positive
scalings `c > 0`. -/
theorem IsHomogeneousField.isGlobalForwardODESol_smul {ν : ℕ} {f : E → E}
    (hf : IsHomogeneousField ν f) {c : ℝ} (hc : 0 < c) {x₀ : E} {x : ℝ → E}
    (hx : IsGlobalForwardODESol f Set.univ x₀ x) :
    IsGlobalForwardODESol f Set.univ (c • x₀) (fun t ↦ c • x (c ^ ν * t)) := by
  simpa only [Real.rpow_natCast] using hf.isPosHomogeneousField.isGlobalForwardODESol_smul hc hx

end HomogeneousField

/-! ## 2. Linear Dynamical Systems on Euclidean Space -/

section LinearSystem

variable {σ : Type*} [Fintype σ]

/-- The linear autonomous vector field $x \mapsto A x$ on `EuclideanSpace ℝ σ` induced by a matrix
`A : Matrix σ σ ℝ`. -/
noncomputable def linearVecField (A : Matrix σ σ ℝ) (x : EuclideanSpace ℝ σ) :
    EuclideanSpace ℝ σ :=
  WithLp.toLp 2 (A *ᵥ x.ofLp)

/-- Defining equality for `ODE.linearVecField`. -/
theorem linearVecField_def (A : Matrix σ σ ℝ) (x : EuclideanSpace ℝ σ) :
    linearVecField A x = WithLp.toLp 2 (A *ᵥ x.ofLp) := rfl

@[simp, grind =]
theorem linearVecField_apply (A : Matrix σ σ ℝ) (v : σ → ℝ) :
    linearVecField A (WithLp.toLp 2 v) = WithLp.toLp 2 (A *ᵥ v) := rfl

@[simp, grind =]
theorem ofLp_linearVecField (A : Matrix σ σ ℝ) (x : EuclideanSpace ℝ σ) :
    (linearVecField A x).ofLp = A *ᵥ x.ofLp := rfl

@[simp]
theorem linearVecField_zero (A : Matrix σ σ ℝ) : linearVecField A 0 = 0 := by
  ext i
  simp [linearVecField_def]

@[simp]
theorem linearVecField_zero_matrix (x : EuclideanSpace ℝ σ) :
    linearVecField (0 : Matrix σ σ ℝ) x = 0 := by
  ext i
  simp [linearVecField_def]

/-- `ODE.linearVecField A` commutes with negation. -/
theorem linearVecField_neg (A : Matrix σ σ ℝ) (x : EuclideanSpace ℝ σ) :
    linearVecField A (-x) = -linearVecField A x := by
  ext i
  simp [linearVecField_def, Matrix.mulVec_neg]

/-- `ODE.linearVecField A` is additive in the state vector. -/
theorem linearVecField_add (A : Matrix σ σ ℝ) (x y : EuclideanSpace ℝ σ) :
    linearVecField A (x + y) = linearVecField A x + linearVecField A y := by
  ext i
  simp [linearVecField_def, Matrix.mulVec_add]

/-- `ODE.linearVecField A` commutes with subtraction. -/
theorem linearVecField_sub (A : Matrix σ σ ℝ) (x y : EuclideanSpace ℝ σ) :
    linearVecField A (x - y) = linearVecField A x - linearVecField A y := by
  ext i
  simp [linearVecField_def, Matrix.mulVec_sub]

/-- `ODE.linearVecField A` is homogeneous of degree `1` in the state vector (`A (c • x) = c • A x`).
-/
theorem linearVecField_smul (A : Matrix σ σ ℝ) (c : ℝ) (x : EuclideanSpace ℝ σ) :
    linearVecField A (c • x) = c • linearVecField A x := by
  ext i
  simp [linearVecField_def, Matrix.mulVec_smul]

/-- `ODE.linearVecField A` bundled as a continuous linear endomorphism of `EuclideanSpace ℝ σ`. -/
noncomputable def linearVecCLM (A : Matrix σ σ ℝ) :
    EuclideanSpace ℝ σ →L[ℝ] EuclideanSpace ℝ σ where
  toFun := linearVecField A
  map_add' := linearVecField_add A
  map_smul' c x := by simpa only [RingHom.id_apply] using linearVecField_smul A c x
  cont := (PiLp.continuous_toLp 2 (fun _ : σ ↦ ℝ)).comp
    (continuous_const.matrix_mulVec (PiLp.continuous_ofLp 2 (fun _ : σ ↦ ℝ)))

/-- Defining coercion equality for `ODE.linearVecCLM`. -/
theorem linearVecCLM_def (A : Matrix σ σ ℝ) :
    (linearVecCLM A : EuclideanSpace ℝ σ → EuclideanSpace ℝ σ) = linearVecField A := rfl

@[simp, grind =]
theorem linearVecCLM_apply (A : Matrix σ σ ℝ) (x : EuclideanSpace ℝ σ) :
    linearVecCLM A x = linearVecField A x := rfl

/-- Continuity of `ODE.linearVecField A`. -/
theorem continuous_linearVecField (A : Matrix σ σ ℝ) : Continuous (linearVecField A) :=
  (linearVecCLM A).continuous

/-- `ODE.linearVecField A` is everywhere Fréchet differentiable with derivative
`ODE.linearVecCLM A`. -/
theorem hasFDerivAt_linearVecField (A : Matrix σ σ ℝ) (x : EuclideanSpace ℝ σ) :
    HasFDerivAt (linearVecField A) (linearVecCLM A) x :=
  (linearVecCLM A).hasFDerivAt

/-- `ODE.linearVecField A` is globally Lipschitz on `EuclideanSpace ℝ σ`. -/
theorem exists_lipschitzWith_linearVecField (A : Matrix σ σ ℝ) :
    ∃ K : ℝ≥0, LipschitzWith K (linearVecField A) :=
  ⟨‖linearVecCLM A‖₊, (linearVecCLM A).lipschitzWith⟩

/-- Every linear autonomous system $\dot{x} = A x$ is homogeneous of degree `0` across all real
scalars. -/
theorem isHomogeneousField_zero_linearVecField (A : Matrix σ σ ℝ) :
    IsHomogeneousField 0 (linearVecField A) := by
  intro c x
  rw [zero_add, pow_one, linearVecField_smul]

/-- Every linear autonomous system $\dot{x} = A x$ is positively homogeneous of degree `0`. -/
theorem isPosHomogeneousField_zero_linearVecField (A : Matrix σ σ ℝ) :
    IsPosHomogeneousField 0 (linearVecField A) := by
  simpa only [Nat.cast_zero] using
    (isHomogeneousField_zero_linearVecField A).isPosHomogeneousField

/-- **Global existence and uniqueness for linear autonomous systems**: for every matrix
`A : Matrix σ σ ℝ` and initial state `x₀ : EuclideanSpace ℝ σ`, there exists a global forward ODE
solution of $\dot{x} = A x$ on `[0, ∞)` starting at `x₀`, unique on `Set.Ici 0`. -/
theorem existsUnique_isGlobalForwardODESol_linearVecField (A : Matrix σ σ ℝ)
    (x₀ : EuclideanSpace ℝ σ) :
    ∃ x : ℝ → EuclideanSpace ℝ σ,
      IsGlobalForwardODESol (linearVecField A) Set.univ x₀ x ∧
        ∀ y : ℝ → EuclideanSpace ℝ σ,
          IsGlobalForwardODESol (linearVecField A) Set.univ x₀ y → EqOn y x (Ici 0) := by
  obtain ⟨x, hx, huniq⟩ := existsUnique_isGlobalODESolutionIci
    (f := fun _ ↦ linearVecField A) (L := fun _ ↦ ‖linearVecCLM A‖)
    continuousOn_const (fun _ ↦ continuousOn_const)
    (fun _ _ u v ↦ by
      rw [← linearVecField_sub, ← linearVecCLM_apply]
      exact (linearVecCLM A).le_opNorm (u - v)) x₀
  exact ⟨x, isGlobalForwardODESol_univ_iff.mpr hx,
    fun y hy ↦ huniq y (isGlobalForwardODESol_univ_iff.mp hy)⟩

end LinearSystem

/-! ## 3. Quadratic Lyapunov Functions, Hurwitz Equivalence, and Exponential Stability -/

section QuadLyapunov

variable {σ : Type*} [Fintype σ]

/-- The quadratic Lyapunov candidate $V_P(x) = x^{\mathsf{T}} P x$ on `EuclideanSpace ℝ σ`
associated with a matrix `P : Matrix σ σ ℝ`. -/
noncomputable def quadLyapunovFun (P : Matrix σ σ ℝ) (x : EuclideanSpace ℝ σ) : ℝ :=
  dotProduct x.ofLp (P *ᵥ x.ofLp)

/-- Defining equality for `ODE.quadLyapunovFun`. -/
theorem quadLyapunovFun_def (P : Matrix σ σ ℝ) (x : EuclideanSpace ℝ σ) :
    quadLyapunovFun P x = dotProduct x.ofLp (P *ᵥ x.ofLp) := rfl

@[simp, grind =]
theorem quadLyapunovFun_apply (P : Matrix σ σ ℝ) (v : σ → ℝ) :
    quadLyapunovFun P (WithLp.toLp 2 v) = dotProduct v (P *ᵥ v) := rfl

/-- Representation of `ODE.quadLyapunovFun P x` via the Euclidean inner product
`⟪x, ODE.linearVecField P x⟫`. -/
theorem quadLyapunovFun_eq_inner (P : Matrix σ σ ℝ) (x : EuclideanSpace ℝ σ) :
    quadLyapunovFun P x = ⟪x, linearVecField P x⟫ := by
  rw [quadLyapunovFun_def, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    ofLp_linearVecField, dotProduct_comm]

@[simp]
theorem quadLyapunovFun_zero (P : Matrix σ σ ℝ) : quadLyapunovFun P 0 = 0 := by
  simp [quadLyapunovFun_def]

/-- `ODE.quadLyapunovFun P` is even (`quadLyapunovFun P (-x) = quadLyapunovFun P x`). -/
theorem quadLyapunovFun_neg (P : Matrix σ σ ℝ) (x : EuclideanSpace ℝ σ) :
    quadLyapunovFun P (-x) = quadLyapunovFun P x := by
  simp [quadLyapunovFun_def, Matrix.mulVec_neg]

/-- Quadratic scaling `quadLyapunovFun P (c • x) = c ^ 2 * quadLyapunovFun P x`. -/
theorem quadLyapunovFun_smul (P : Matrix σ σ ℝ) (c : ℝ) (x : EuclideanSpace ℝ σ) :
    quadLyapunovFun P (c • x) = c ^ 2 * quadLyapunovFun P x := by
  simp only [quadLyapunovFun_def, WithLp.ofLp_smul, Matrix.mulVec_smul, dotProduct_smul,
    smul_dotProduct, smul_eq_mul]
  ring

/-- Continuity of `ODE.quadLyapunovFun P` on `EuclideanSpace ℝ σ`. -/
theorem continuous_quadLyapunovFun (P : Matrix σ σ ℝ) : Continuous (quadLyapunovFun P) := by
  rw [show quadLyapunovFun P = fun x ↦ ⟪x, linearVecField P x⟫ from
    funext (quadLyapunovFun_eq_inner P)]
  exact continuous_id.inner (continuous_linearVecField P)

/-- Nonnegativity of `ODE.quadLyapunovFun P` when `P` is positive semidefinite. -/
theorem quadLyapunovFun_nonneg_of_posSemidef {P : Matrix σ σ ℝ} (hP : P.PosSemidef)
    (x : EuclideanSpace ℝ σ) : 0 ≤ quadLyapunovFun P x := by
  simpa only [quadLyapunovFun_def, star_trivial] using hP.dotProduct_mulVec_nonneg x.ofLp

/-- Strict positivity of `ODE.quadLyapunovFun P x` at nonzero states `x ≠ 0` when `P` is positive
definite. -/
theorem quadLyapunovFun_pos_of_posDef {P : Matrix σ σ ℝ} (hP : P.PosDef)
    {x : EuclideanSpace ℝ σ} (hx : x ≠ 0) : 0 < quadLyapunovFun P x := by
  have hx' : x.ofLp ≠ 0 := fun h ↦ hx ((WithLp.ofLp_injective 2) h)
  simpa only [quadLyapunovFun_def, star_trivial] using hP.dotProduct_mulVec_pos hx'

/-- **Quadratic norm sandwich**: if `P : Matrix σ σ ℝ` is positive definite, there exist constants
`c₁ > 0` and `c₂ > 0` such that `c₁ * ‖x‖ ^ 2 ≤ quadLyapunovFun P x ≤ c₂ * ‖x‖ ^ 2` for all
`x : EuclideanSpace ℝ σ`. -/
theorem exists_norm_sq_bounds_quadLyapunovFun {P : Matrix σ σ ℝ} (hP : P.PosDef) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ x : EuclideanSpace ℝ σ,
      c₁ * ‖x‖ ^ 2 ≤ quadLyapunovFun P x ∧ quadLyapunovFun P x ≤ c₂ * ‖x‖ ^ 2 := by
  by_cases htriv : ∀ x : EuclideanSpace ℝ σ, x = 0
  · refine ⟨1, zero_lt_one, 1, zero_lt_one, fun x ↦ ?_⟩
    rw [htriv x, norm_zero, quadLyapunovFun_zero]
    norm_num
  · push Not at htriv
    obtain ⟨x₀, hx₀⟩ := htriv
    let S : Set (EuclideanSpace ℝ σ) := Metric.sphere 0 1
    have hx₀_norm : ‖x₀‖ ≠ 0 := norm_ne_zero_iff.mpr hx₀
    have hS_ne : S.Nonempty := ⟨‖x₀‖⁻¹ • x₀, by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ hx₀_norm]⟩
    have hS_comp : IsCompact S := isCompact_sphere 0 1
    have hV_cont : ContinuousOn (quadLyapunovFun P) S := (continuous_quadLyapunovFun P).continuousOn
    obtain ⟨u₁, hu₁_mem, hu₁_min⟩ := hS_comp.exists_isMinOn hS_ne hV_cont
    obtain ⟨u₂, hu₂_mem, hu₂_max⟩ := hS_comp.exists_isMaxOn hS_ne hV_cont
    have hu₁_ne : u₁ ≠ 0 := by
      intro h0
      have h1 : ‖u₁‖ = 1 := mem_sphere_zero_iff_norm.mp hu₁_mem
      rw [h0, norm_zero] at h1
      exact zero_ne_one h1
    have hc₁ : 0 < quadLyapunovFun P u₁ := quadLyapunovFun_pos_of_posDef hP hu₁_ne
    have hc₂ : 0 < quadLyapunovFun P u₂ := hc₁.trans_le (hu₁_min hu₂_mem)
    refine ⟨quadLyapunovFun P u₁, hc₁, quadLyapunovFun P u₂, hc₂, fun x ↦ ?_⟩
    by_cases hx : x = 0
    · subst hx
      simp
    · have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
      let u : EuclideanSpace ℝ σ := ‖x‖⁻¹ • x
      have hu : u ∈ S := by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
          inv_mul_cancel₀ hn]
      have hx_eq : x = ‖x‖ • u := by simp [u, smul_smul, mul_inv_cancel₀ hn]
      have hVx : quadLyapunovFun P x = quadLyapunovFun P u * ‖x‖ ^ 2 := by
        conv_lhs => rw [hx_eq]
        rw [quadLyapunovFun_smul, mul_comm]
      exact ⟨by rw [hVx]; exact mul_le_mul_of_nonneg_right (hu₁_min hu) (sq_nonneg _),
        by rw [hVx]; exact mul_le_mul_of_nonneg_right (hu₂_max hu) (sq_nonneg _)⟩

/-- **Fréchet derivative of a symmetric quadratic Lyapunov function**: if `P` is symmetric,
`ODE.quadLyapunovFun P` has Fréchet derivative `(2 : ℝ) • innerSL ℝ (ODE.linearVecField P x)` at
every `x : EuclideanSpace ℝ σ`. -/
theorem hasFDerivAt_quadLyapunovFun_of_isSymm {P : Matrix σ σ ℝ} (hP : P.IsSymm)
    (x : EuclideanSpace ℝ σ) :
    HasFDerivAt (quadLyapunovFun P) ((2 : ℝ) • innerSL ℝ (linearVecField P x)) x := by
  have heq : quadLyapunovFun P = fun z ↦ ⟪z, linearVecField P z⟫ :=
    funext (quadLyapunovFun_eq_inner P)
  rw [heq]
  have hd := (hasFDerivAt_id (𝕜 := ℝ) x).inner ℝ (hasFDerivAt_linearVecField P x)
  refine hd.congr_fderiv ?_
  ext h
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, fderivInnerCLM_apply, id_eq, linearVecCLM_apply, smul_apply,
    innerSL_apply_apply, smul_eq_mul]
  have hsymm : ⟪x, linearVecField P h⟫ = ⟪linearVecField P x, h⟫ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, star_trivial, ofLp_linearVecField, ofLp_linearVecField,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hP.eq, dotProduct_comm]
  rw [hsymm, real_inner_comm h (linearVecField P x)]
  ring

/-- **Right-derivative of `ODE.quadLyapunovFun P` along a linear system trajectory**: if `P` is
symmetric and `x` is a global forward ODE solution of $\dot{x} = A x$ on `[0, ∞)`, then at every
`t ≥ 0` the composite function `s ↦ quadLyapunovFun P (x s)` has right-derivative
`dotProduct (x t).ofLp ((Aᵀ * P + P * A) *ᵥ (x t).ofLp)` within `Set.Ici t`. -/
theorem hasDerivWithinAt_quadLyapunovFun_along_linearVecField {A P : Matrix σ σ ℝ} (hP : P.IsSymm)
    {x₀ : EuclideanSpace ℝ σ} {x : ℝ → EuclideanSpace ℝ σ}
    (hx : IsGlobalForwardODESol (linearVecField A) Set.univ x₀ x) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ quadLyapunovFun P (x s))
      (dotProduct (x t).ofLp ((Aᵀ * P + P * A) *ᵥ (x t).ofLp)) (Ici t) t := by
  have hd := (hasFDerivAt_quadLyapunovFun_of_isSymm hP (x t)).comp_hasDerivWithinAt t
    (hx.hasDerivWithinAt_Ici ht)
  refine hd.congr_deriv ?_
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, ofLp_linearVecField]
  set v : σ → ℝ := (x t).ofLp
  have h1 : v ⬝ᵥ ((Aᵀ * P) *ᵥ v) = (A *ᵥ v) ⬝ᵥ (P *ᵥ v) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      Matrix.transpose_transpose]
  have h2 : v ⬝ᵥ ((P * A) *ᵥ v) = (A *ᵥ v) ⬝ᵥ (P *ᵥ v) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hP.eq,
      dotProduct_comm]
  rw [Matrix.add_mulVec, dotProduct_add, h1, h2]
  ring

end QuadLyapunov

section HurwitzLyapunovEquiv

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- **Hurwitz–Lyapunov theorem**: a real square matrix `A : Matrix σ σ ℝ` is Hurwitz stable (all
complex eigenvalues have strictly negative real part) if and only if there exists a positive
definite matrix `P : Matrix σ σ ℝ` such that `-(Aᵀ * P + P * A)` is positive definite. -/
theorem isHurwitzStable_iff_exists_posDef_lyapunov (A : Matrix σ σ ℝ) :
    A.IsHurwitzStable ↔ ∃ P : Matrix σ σ ℝ, P.PosDef ∧ (-(Aᵀ * P + P * A)).PosDef := by
  refine ⟨fun hA ↦ ?_, fun ⟨P, hP, hlyap⟩ ↦ Matrix.isHurwitzStable_of_posDef_lyapunov hP hlyap⟩
  let P : Matrix σ σ ℝ := Matrix.infiniteControllabilityGramian Aᵀ (1 : Matrix σ σ ℝ)
  have hctrl : Aᵀ.IsControllable (1 : Matrix σ σ ℝ) := by
    rw [Matrix.isControllable_iff, Submodule.eq_top_iff']
    intro v
    simpa only [Matrix.one_mulVec] using
      Matrix.mulVec_mem_reachableSubmodule Aᵀ (1 : Matrix σ σ ℝ) v
  have hP_pos : P.PosDef := hA.transpose.posDef_infiniteControllabilityGramian hctrl
  have hP_lyap : Aᵀ * P + P * A = -(1 : Matrix σ σ ℝ) := by
    simpa only [Matrix.transpose_transpose, Matrix.transpose_one, mul_one] using
      hA.transpose.mul_infiniteControllabilityGramian_add_mul_transpose (1 : Matrix σ σ ℝ)
  exact ⟨P, hP_pos, by rw [hP_lyap, neg_neg]; exact Matrix.PosDef.one⟩

/-- **Symmetric Hurwitz–Lyapunov theorem**: `A : Matrix σ σ ℝ` is Hurwitz stable if and only if
there exists a symmetric positive definite matrix `P` such that `-(Aᵀ * P + P * A)` is positive
definite. -/
theorem isHurwitzStable_iff_exists_isSymm_posDef_lyapunov (A : Matrix σ σ ℝ) :
    A.IsHurwitzStable ↔
      ∃ P : Matrix σ σ ℝ, P.IsSymm ∧ P.PosDef ∧ (-(Aᵀ * P + P * A)).PosDef := by
  rw [isHurwitzStable_iff_exists_posDef_lyapunov]
  exact ⟨fun ⟨P, hP, hlyap⟩ ↦ ⟨P, hP.isHermitian.isSymm, hP, hlyap⟩,
    fun ⟨P, _, hP, hlyap⟩ ↦ ⟨P, hP, hlyap⟩⟩

end HurwitzLyapunovEquiv

section LinearLyapunovStability

variable {σ : Type*} [Fintype σ]

/-- **Global exponential decay from a strict quadratic Lyapunov matrix**: if `P` and
`-(Aᵀ * P + P * A)` are positive definite, there exist uniform constants `C > 0` and `κ > 0` such
that every global forward trajectory `x` of $\dot{x} = A x$ satisfies
`‖x t‖ ≤ C * ‖x₀‖ * Real.exp (-κ * t)` for all `t ≥ 0`. -/
theorem exists_exp_decay_of_posDef_lyapunov {A P : Matrix σ σ ℝ}
    (hP : P.PosDef) (hlyap : (-(Aᵀ * P + P * A)).PosDef) :
    ∃ C > 0, ∃ κ > 0,
      ∀ (x₀ : EuclideanSpace ℝ σ) (x : ℝ → EuclideanSpace ℝ σ),
        IsGlobalForwardODESol (linearVecField A) Set.univ x₀ x →
          ∀ t ≥ 0, ‖x t‖ ≤ C * ‖x₀‖ * Real.exp (-κ * t) := by
  obtain ⟨c₁, hc₁, c₂, hc₂, hP_bounds⟩ := exists_norm_sq_bounds_quadLyapunovFun hP
  obtain ⟨c₃, hc₃, _, _, hQ_bounds⟩ := exists_norm_sq_bounds_quadLyapunovFun hlyap
  have hPsymm : P.IsSymm := hP.isHermitian.isSymm
  refine ⟨Real.sqrt (c₂ / c₁), Real.sqrt_pos.mpr (div_pos hc₂ hc₁),
    c₃ / (2 * c₂), div_pos hc₃ (mul_pos two_pos hc₂), fun x₀ x hx t ht ↦ ?_⟩
  have hdecay := (quadraticLyapunov_exp_decay (p := x) (V := fun s ↦ quadLyapunovFun P (x s))
    (V' := fun s ↦ dotProduct (x s).ofLp ((Aᵀ * P + P * A) *ᵥ (x s).ofLp))
    hc₁ hc₂ hc₃.le ((continuous_quadLyapunovFun P).comp_continuousOn hx.continuousOn)
    (fun s hs ↦ hasDerivWithinAt_quadLyapunovFun_along_linearVecField hPsymm hx hs)
    (fun s _ ↦ (hP_bounds (x s)).1) (fun s _ ↦ (hP_bounds (x s)).2)
    (fun s _ ↦ by
      have hq : c₃ * ‖x s‖ ^ 2 ≤ -dotProduct (x s).ofLp ((Aᵀ * P + P * A) *ᵥ (x s).ofLp) := by
        simpa only [quadLyapunovFun_def, Matrix.neg_mulVec, dotProduct_neg] using
          (hQ_bounds (x s)).1
      linarith) ht).2
  simpa only [hx.apply_zero, sub_zero] using hdecay

/-- **Global exponential stability from a strict quadratic Lyapunov matrix**: if `P` and
`-(Aᵀ * P + P * A)` are positive definite, then the origin `0` is exponentially stable on
`Set.univ` for `linearVecField A`. -/
theorem isExpStableOn_linearVecField_of_posDef_lyapunov {A P : Matrix σ σ ℝ}
    (hP : P.PosDef) (hlyap : (-(Aᵀ * P + P * A)).PosDef) :
    IsExpStableOn (linearVecField A) Set.univ 0 := by
  obtain ⟨C, hC, κ, hκ, hdecay⟩ := exists_exp_decay_of_posDef_lyapunov hP hlyap
  rw [isExpStableOn_iff]
  refine ⟨1, zero_lt_one, C, hC, κ, hκ, fun x₀ _ _ x hx t ht ↦ ?_⟩
  simpa only [dist_zero_right] using hdecay x₀ x hx t ht

/-- **Asymptotic stability from a strict quadratic Lyapunov matrix**: if `P` and
`-(Aᵀ * P + P * A)` are positive definite, then `0` is asymptotically stable on `Set.univ` for
`linearVecField A`. -/
theorem isAsympStableOn_linearVecField_of_posDef_lyapunov {A P : Matrix σ σ ℝ}
    (hP : P.PosDef) (hlyap : (-(Aᵀ * P + P * A)).PosDef) :
    IsAsympStableOn (linearVecField A) Set.univ 0 :=
  (isExpStableOn_linearVecField_of_posDef_lyapunov hP hlyap).isAsympStableOn

/-- **Global exponential decay of Hurwitz-stable linear systems**: if `A : Matrix σ σ ℝ` is Hurwitz
stable, there exist `C > 0` and `κ > 0` such that every global forward trajectory of
$\dot{x} = A x$ satisfies `‖x t‖ ≤ C * ‖x₀‖ * Real.exp (-κ * t)` for all `t ≥ 0`. -/
theorem exists_exp_decay_linearVecField_of_isHurwitzStable [DecidableEq σ] {A : Matrix σ σ ℝ}
    (hA : A.IsHurwitzStable) :
    ∃ C > 0, ∃ κ > 0,
      ∀ (x₀ : EuclideanSpace ℝ σ) (x : ℝ → EuclideanSpace ℝ σ),
        IsGlobalForwardODESol (linearVecField A) Set.univ x₀ x →
          ∀ t ≥ 0, ‖x t‖ ≤ C * ‖x₀‖ * Real.exp (-κ * t) := by
  obtain ⟨P, hP, hlyap⟩ := (isHurwitzStable_iff_exists_posDef_lyapunov A).mp hA
  exact exists_exp_decay_of_posDef_lyapunov hP hlyap

/-- **Exponential stability of Hurwitz-stable linear systems**: if `A : Matrix σ σ ℝ` is Hurwitz
stable, the equilibrium `0` is exponentially stable on `Set.univ` for `linearVecField A`. -/
theorem isExpStableOn_linearVecField_of_isHurwitzStable [DecidableEq σ] {A : Matrix σ σ ℝ}
    (hA : A.IsHurwitzStable) :
    IsExpStableOn (linearVecField A) Set.univ 0 := by
  obtain ⟨P, hP, hlyap⟩ := (isHurwitzStable_iff_exists_posDef_lyapunov A).mp hA
  exact isExpStableOn_linearVecField_of_posDef_lyapunov hP hlyap

end LinearLyapunovStability

end Papers.arxiv_2303_02185
