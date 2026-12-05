module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omar Benslimane, Nazih Abderrazzak Gadhi,
   "Comments on "Necessary optimality conditions of an optimization problem governed by a double
   phase PDE"", arXiv:2312.09142, https://arxiv.org/abs/2312.09142. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic

/-!
# Hyperconvexity and Revised Double-Phase Weight Bounds (`arXiv:2312.09142`)

This module formalizes the convex-analytic definitions and corrected lemmas from Section 2 of
Benslimane and Gadhi (`arXiv:2312.09142`, lines 284--317):

1. **`\gamma`-hyperconvexity (`IsGammaHyperconvex`)**: on a real normed space `X`, a function
   `h : X → ℝ` is `\gamma`-hyperconvex with constant `c > 0` if
   `h (θ • x + (1 - θ) • y) + c * min θ (1 - θ) * ‖x - y‖ ^ γ ≤ θ * h x + (1 - θ) * h y`
   for all `x, y ∈ X` and `θ ∈ [0, 1]`. Every `\gamma`-hyperconvex function is convex.
2. **Revised double-phase weight assumption (`DoublePhaseWeightBound`)**: a weight function `μ` on
   a domain `Ω` satisfies `0 ≤ μ x ≤ μ₁` for some `μ₁ > 0`, allowing `μ` to vanish on `{μ = 0}`
   and remain strictly positive on `{μ > 0}` so the functional exhibits genuine double-phase growth.
3. **Hyperconvexity of sums (`isGammaHyperconvex_add_left`)**: if `h` is `p`-hyperconvex with
   constant `c > 0` and `g` is `q`-hyperconvex with constant `c' > 0`, dropping the nonnegative
   remainder `c' * min θ (1 - θ) * ‖x - y‖ ^ q` yields that `h + g` is `p`-hyperconvex with the same
   constant `c > 0`.
4. **Scalar and weighted integral power hyperconvexity**: for `p ≥ 2`, the power potential
   `t ↦ |t| ^ p / p` is `p`-hyperconvex on `ℝ` with explicit constant
   `(1 / 2) ^ (p - 1) / p > 0`, lifting to weighted `L^p` integrals on finite measure spaces.

## Main declarations

- `Papers.arxiv_2312_09142.IsGammaHyperconvex`, `isGammaHyperconvex_def`,
  `isGammaHyperconvex_iff`, `IsGammaHyperconvex.pos_const`,
  `IsGammaHyperconvex.ineq`, `IsGammaHyperconvex.convexOn`
- `Papers.arxiv_2312_09142.DoublePhaseWeightBound`, `doublePhaseWeightBound_def`,
  `doublePhaseWeightBound_iff`, `DoublePhaseWeightBound.eq_zero_or_pos`
- `Papers.arxiv_2312_09142.two_exponent_hyperconvex_bound`,
  `Papers.arxiv_2312_09142.isGammaHyperconvex_add_left`,
  `Papers.arxiv_2312_09142.isGammaHyperconvex_add_right`,
  `Papers.arxiv_2312_09142.isGammaHyperconvex_add_convex`,
  `Papers.arxiv_2312_09142.isGammaHyperconvex_smul_nonneg`
- `Papers.arxiv_2312_09142.abs_rpow_midpoint_le`,
  `Papers.arxiv_2312_09142.abs_rpow_isGammaHyperconvex`,
  `Papers.arxiv_2312_09142.rpow_div_isGammaHyperconvex`,
  `Papers.arxiv_2312_09142.integral_weighted_abs_rpow_ineq`

## Source correspondence

- `main.tex`:
  - Lines 284--285: `IsGammaHyperconvex` (`[1, Definition 1]` with `c > 0`).
  - Lines 286--297: `DoublePhaseWeightBound` (revised `[1, Assumption 1]`: `0 ≤ μ x ≤ μ₁` with
    `μ₁ > 0`).
  - Lines 299--317: `two_exponent_hyperconvex_bound`, `isGammaHyperconvex_add_left` (corrected
    proof of `[1, Lemma 5]`).

## Formalization Notes

- In `main.tex` line 290, the domain of `x` in the revised `[1, Assumption 1]` is printed as
  `x ∈ \mathcal{W}_0^{1,q}(\Omega)` instead of `x ∈ \overline{\Omega}`; `DoublePhaseWeightBound`
  takes an arbitrary domain set `Ω : Set E` (typically `closure (Omega : Set E)` or `Omega`).
-/

public section

noncomputable section

namespace Papers.arxiv_2312_09142

open MeasureTheory Set
open scoped ENNReal

/-! ### `\gamma`-Hyperconvexity and Double-Phase Weight Bounds -/

section Definitions

variable {X : Type*} [NormedAddCommGroup X] [Module ℝ X]

/-- A real-valued function `h` on a real normed space `X` is `γ`-hyperconvex with modulus `c > 0`
if for all `x, y ∈ X` and `θ ∈ [0, 1]`,
`h (θ • x + (1 - θ) • y) + c * min θ (1 - θ) * ‖x - y‖ ^ γ ≤ θ * h x + (1 - θ) * h y`. -/
def IsGammaHyperconvex (γ c : ℝ) (h : X → ℝ) : Prop :=
  0 < c ∧ ∀ x y : X, ∀ θ ∈ Icc (0 : ℝ) 1,
    h (θ • x + (1 - θ) • y) + c * min θ (1 - θ) * ‖x - y‖ ^ γ ≤ θ * h x + (1 - θ) * h y

theorem isGammaHyperconvex_def (γ c : ℝ) (h : X → ℝ) :
    IsGammaHyperconvex γ c h ↔
      0 < c ∧ ∀ x y : X, ∀ θ ∈ Icc (0 : ℝ) 1,
        h (θ • x + (1 - θ) • y) + c * min θ (1 - θ) * ‖x - y‖ ^ γ ≤ θ * h x + (1 - θ) * h y :=
  Iff.rfl

@[simp, grind =]
theorem isGammaHyperconvex_iff (γ c : ℝ) (h : X → ℝ) :
    IsGammaHyperconvex γ c h ↔
      0 < c ∧ ∀ x y : X, ∀ θ ∈ Icc (0 : ℝ) 1,
        h (θ • x + (1 - θ) • y) + c * min θ (1 - θ) * ‖x - y‖ ^ γ ≤ θ * h x + (1 - θ) * h y :=
  Iff.rfl

theorem IsGammaHyperconvex.pos_const {γ c : ℝ} {h : X → ℝ} (hh : IsGammaHyperconvex γ c h) :
    0 < c :=
  hh.1

theorem IsGammaHyperconvex.ineq {γ c : ℝ} {h : X → ℝ} (hh : IsGammaHyperconvex γ c h)
    (x y : X) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    h (θ • x + (1 - θ) • y) + c * min θ (1 - θ) * ‖x - y‖ ^ γ ≤ θ * h x + (1 - θ) * h y :=
  hh.2 x y θ hθ

/-- Every `γ`-hyperconvex function with `c > 0` is convex on the whole space `X`. -/
theorem IsGammaHyperconvex.convexOn {γ c : ℝ} {h : X → ℝ} (hh : IsGammaHyperconvex γ c h) :
    ConvexOn ℝ univ h := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hb_eq : b = 1 - a := by linarith
  subst hb_eq
  have ha1 : a ≤ 1 := by linarith
  have hmin : 0 ≤ min a (1 - a) := le_min ha hb
  have hrpow : 0 ≤ ‖x - y‖ ^ γ := Real.rpow_nonneg (norm_nonneg _) γ
  have hmod : 0 ≤ c * min a (1 - a) * ‖x - y‖ ^ γ :=
    mul_nonneg (mul_nonneg hh.1.le hmin) hrpow
  have hineq := hh.2 x y a ⟨ha, ha1⟩
  simp only [smul_eq_mul]
  linarith

/-- Revised double-phase weight assumption: there exists `μ₁ > 0` such that `0 ≤ μ x ≤ μ₁` for
every `x ∈ Ω`, allowing `μ` to vanish on `{μ = 0}` and be strictly positive on `{μ > 0}`. -/
def DoublePhaseWeightBound {E : Type*} (Ω : Set E) (μ : E → ℝ) (μ₁ : ℝ) : Prop :=
  0 < μ₁ ∧ ∀ x ∈ Ω, 0 ≤ μ x ∧ μ x ≤ μ₁

theorem doublePhaseWeightBound_def {E : Type*} (Ω : Set E) (μ : E → ℝ) (μ₁ : ℝ) :
    DoublePhaseWeightBound Ω μ μ₁ ↔ 0 < μ₁ ∧ ∀ x ∈ Ω, 0 ≤ μ x ∧ μ x ≤ μ₁ :=
  Iff.rfl

@[simp, grind =]
theorem doublePhaseWeightBound_iff {E : Type*} (Ω : Set E) (μ : E → ℝ) (μ₁ : ℝ) :
    DoublePhaseWeightBound Ω μ μ₁ ↔ 0 < μ₁ ∧ ∀ x ∈ Ω, 0 ≤ μ x ∧ μ x ≤ μ₁ :=
  Iff.rfl

theorem DoublePhaseWeightBound.pos_upper {E : Type*} {Ω : Set E} {μ : E → ℝ} {μ₁ : ℝ}
    (hμ : DoublePhaseWeightBound Ω μ μ₁) : 0 < μ₁ :=
  hμ.1

theorem DoublePhaseWeightBound.nonneg {E : Type*} {Ω : Set E} {μ : E → ℝ} {μ₁ : ℝ}
    (hμ : DoublePhaseWeightBound Ω μ μ₁) {x : E} (hx : x ∈ Ω) : 0 ≤ μ x :=
  (hμ.2 x hx).1

theorem DoublePhaseWeightBound.le_upper {E : Type*} {Ω : Set E} {μ : E → ℝ} {μ₁ : ℝ}
    (hμ : DoublePhaseWeightBound Ω μ μ₁) {x : E} (hx : x ∈ Ω) : μ x ≤ μ₁ :=
  (hμ.2 x hx).2

/-- At each point `x ∈ Ω`, a bounded nonnegative weight falls either into the degenerate `p`-phase
locus `{μ = 0}` or into the active `(p, q)`-phase locus `{0 < μ ≤ μ₁}`. -/
theorem DoublePhaseWeightBound.eq_zero_or_pos {E : Type*} {Ω : Set E} {μ : E → ℝ} {μ₁ : ℝ}
    (hμ : DoublePhaseWeightBound Ω μ μ₁) {x : E} (hx : x ∈ Ω) :
    μ x = 0 ∨ (0 < μ x ∧ μ x ≤ μ₁) := by
  rcases eq_or_lt_of_le (hμ.nonneg hx) with h0 | hpos
  · exact Or.inl h0.symm
  · exact Or.inr ⟨hpos, hμ.le_upper hx⟩

end Definitions

/-! ### Stability of `\gamma`-Hyperconvexity Under Addition and Scaling -/

section SumStability

variable {X : Type*} [NormedAddCommGroup X] [Module ℝ X]

/-- Combined two-exponent hyperconvexity inequality for the sum `h + g` of a `p`-hyperconvex
function `h` and a `q`-hyperconvex function `g`. -/
theorem two_exponent_hyperconvex_bound {p q c c' : ℝ} {h g : X → ℝ}
    (hh : IsGammaHyperconvex p c h) (hg : IsGammaHyperconvex q c' g)
    (x y : X) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    (h + g) (θ • x + (1 - θ) • y) ≤
      θ * (h + g) x + (1 - θ) * (h + g) y -
        min θ (1 - θ) * (c * ‖x - y‖ ^ p + c' * ‖x - y‖ ^ q) := by
  have h1 := hh.ineq x y hθ
  have h2 := hg.ineq x y hθ
  simp only [Pi.add_apply]
  linarith

/-- Corrected sum lemma: if `h` is `p`-hyperconvex with constant `c > 0` and `g` is `q`-hyperconvex
with constant `c' > 0`, then `h + g` is `p`-hyperconvex with constant `c > 0` (regardless of the
ordering between `p` and `q`), obtained by dropping the nonnegative term
`min θ (1 - θ) * (c' * ‖x - y‖ ^ q)`. -/
theorem isGammaHyperconvex_add_left {p q c c' : ℝ} {h g : X → ℝ}
    (hh : IsGammaHyperconvex p c h) (hg : IsGammaHyperconvex q c' g) :
    IsGammaHyperconvex p c (h + g) := by
  refine ⟨hh.pos_const, fun x y θ hθ ↦ ?_⟩
  have hcomb := two_exponent_hyperconvex_bound hh hg x y hθ
  have hmin : 0 ≤ min θ (1 - θ) := le_min hθ.1 (sub_nonneg.mpr hθ.2)
  have hrem : 0 ≤ min θ (1 - θ) * (c' * ‖x - y‖ ^ q) :=
    mul_nonneg hmin (mul_nonneg hg.pos_const.le (Real.rpow_nonneg (norm_nonneg _) q))
  linarith

/-- Symmetric sum lemma: if `h` is `p`-hyperconvex with constant `c > 0` and `g` is
`q`-hyperconvex with constant `c' > 0`, then `h + g` is also `q`-hyperconvex with constant
`c' > 0`. -/
theorem isGammaHyperconvex_add_right {p q c c' : ℝ} {h g : X → ℝ}
    (hh : IsGammaHyperconvex p c h) (hg : IsGammaHyperconvex q c' g) :
    IsGammaHyperconvex q c' (h + g) := by
  rw [add_comm]
  exact isGammaHyperconvex_add_left hg hh

/-- Adding a convex function to a `p`-hyperconvex function preserves `p`-hyperconvexity with the
same modulus `c > 0`. -/
theorem isGammaHyperconvex_add_convex {p c : ℝ} {h g : X → ℝ}
    (hh : IsGammaHyperconvex p c h) (hg : ConvexOn ℝ univ g) :
    IsGammaHyperconvex p c (h + g) := by
  refine ⟨hh.pos_const, fun x y θ hθ ↦ ?_⟩
  have h1 := hh.ineq x y hθ
  have h2 : g (θ • x + (1 - θ) • y) ≤ θ * g x + (1 - θ) * g y := by
    simpa [smul_eq_mul] using hg.2 (mem_univ x) (mem_univ y) hθ.1 (sub_nonneg.mpr hθ.2)
      (add_sub_cancel θ 1)
  simp only [Pi.add_apply]
  linarith

/-- Positive scalar multiplication scales the hyperconvexity modulus linearly. -/
theorem isGammaHyperconvex_smul_nonneg {p c α : ℝ} {h : X → ℝ}
    (hh : IsGammaHyperconvex p c h) (hα : 0 < α) :
    IsGammaHyperconvex p (α * c) (fun x ↦ α * h x) := by
  refine ⟨mul_pos hα hh.pos_const, fun x y θ hθ ↦ ?_⟩
  have h1 := mul_le_mul_of_nonneg_left (hh.ineq x y hθ) hα.le
  linarith

end SumStability

/-! ### Scalar and Weighted Integral `p`-Hyperconvexity for `p ≥ 2` -/

section PowerHyperconvexity

/-- Superadditivity of `s ↦ s ^ r` on `[0, ∞)` for `r ≥ 1`. -/
private lemma rpow_add_ge_of_one_le {s t r : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hr : 1 ≤ r) :
    s ^ r + t ^ r ≤ (s + t) ^ r := by
  have hr0 : 0 < r := by linarith
  rcases eq_or_lt_of_le (add_nonneg hs ht) with hst0 | hst
  · have hs0 : s = 0 := by linarith
    have ht0 : t = 0 := by linarith
    simp [hs0, ht0, hr0.ne']
  · have h1 : (s / (s + t)) ^ r ≤ s / (s + t) :=
      Real.rpow_le_self_of_le_one (div_nonneg hs hst.le) ((div_le_one hst).mpr (by linarith)) hr
    have h2 : (t / (s + t)) ^ r ≤ t / (s + t) :=
      Real.rpow_le_self_of_le_one (div_nonneg ht hst.le) ((div_le_one hst).mpr (by linarith)) hr
    rw [Real.div_rpow hs hst.le, div_le_iff₀ (Real.rpow_pos_of_pos hst r)] at h1
    rw [Real.div_rpow ht hst.le, div_le_iff₀ (Real.rpow_pos_of_pos hst r)] at h2
    have hsum : s ^ r + t ^ r ≤ (s / (s + t) + t / (s + t)) * (s + t) ^ r := by linarith
    have hfrac : s / (s + t) + t / (s + t) = 1 := by field_simp [hst.ne']
    rw [hfrac, one_mul] at hsum
    exact hsum

/-- Clarkson-type midpoint inequality for `t ↦ |t| ^ p` when `p ≥ 2`:
`|(a + b) / 2| ^ p + |(a - b) / 2| ^ p ≤ (|a| ^ p + |b| ^ p) / 2`. -/
theorem abs_rpow_midpoint_le {p : ℝ} (hp : 2 ≤ p) (a b : ℝ) :
    |(a + b) / 2| ^ p + |(a - b) / 2| ^ p ≤ (|a| ^ p + |b| ^ p) / 2 := by
  let u : ℝ := (a + b) / 2
  let v : ℝ := (a - b) / 2
  have ha : u + v = a := by dsimp [u, v]; ring
  have hb : u - v = b := by dsimp [u, v]; ring
  have hp2 : 1 ≤ p / 2 := by linarith
  have hconv : ConvexOn ℝ (Ici (0 : ℝ)) (fun s : ℝ ↦ s ^ (p / 2)) := convexOn_rpow hp2
  have hsq_rpow : ∀ z : ℝ, |z| ^ p = (z ^ 2) ^ (p / 2) := fun z ↦ by
    rw [← sq_abs z, ← Real.rpow_natCast |z| 2, ← Real.rpow_mul (abs_nonneg z)]
    congr 1
    ring
  have hsuper : (u ^ 2) ^ (p / 2) + (v ^ 2) ^ (p / 2) ≤ (u ^ 2 + v ^ 2) ^ (p / 2) :=
    rpow_add_ge_of_one_le (sq_nonneg u) (sq_nonneg v) hp2
  have hmid_sq : u ^ 2 + v ^ 2 = (1 / 2 : ℝ) * (a ^ 2) + (1 / 2 : ℝ) * (b ^ 2) := by
    rw [← ha, ← hb]
    ring
  have hconv_step := hconv.2 (mem_Ici.mpr (sq_nonneg a)) (mem_Ici.mpr (sq_nonneg b))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hconv_step
  change |(a + b) / 2| ^ p + |(a - b) / 2| ^ p ≤ (|a| ^ p + |b| ^ p) / 2
  rw [show (a + b) / 2 = u from rfl, show (a - b) / 2 = v from rfl,
    hsq_rpow u, hsq_rpow v, hsq_rpow a, hsq_rpow b]
  linarith [hmid_sq ▸ hsuper]

/-- Convexity of `t ↦ |t| ^ p` on `ℝ` for `p ≥ 1`. -/
private lemma convexOn_abs_rpow {p : ℝ} (hp : 1 ≤ p) :
    ConvexOn ℝ univ (fun t : ℝ ↦ |t| ^ p) := by
  refine ⟨convex_univ, fun a _ b _ θ₁ θ₂ hθ₁ hθ₂ hsum ↦ ?_⟩
  have hp0 : 0 ≤ p := by linarith
  have htri : |θ₁ * a + θ₂ * b| ≤ θ₁ * |a| + θ₂ * |b| :=
    (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg hθ₁, abs_of_nonneg hθ₂])
  have hmono : |θ₁ * a + θ₂ * b| ^ p ≤ (θ₁ * |a| + θ₂ * |b|) ^ p :=
    Real.rpow_le_rpow (abs_nonneg _) htri hp0
  have hrpow_conv := (convexOn_rpow hp).2 (mem_Ici.mpr (abs_nonneg a))
    (mem_Ici.mpr (abs_nonneg b)) hθ₁ hθ₂ hsum
  simp only [smul_eq_mul] at hrpow_conv ⊢
  exact hmono.trans hrpow_conv

/-- Auxiliary inequality on the half-interval `0 ≤ θ ≤ 1 / 2` for `t ↦ |t| ^ p` (`p ≥ 2`). -/
private lemma abs_rpow_hyperconvex_half {p : ℝ} (hp : 2 ≤ p) (a b θ : ℝ)
    (hθ0 : 0 ≤ θ) (hθhalf : θ ≤ 1 / 2) :
    |θ * a + (1 - θ) * b| ^ p + (1 / 2 : ℝ) ^ (p - 1) * θ * |a - b| ^ p ≤
      θ * |a| ^ p + (1 - θ) * |b| ^ p := by
  have hcomb : θ * a + (1 - θ) * b = (2 * θ) * ((a + b) / 2) + (1 - 2 * θ) * b := by ring
  have hconv := (convexOn_abs_rpow (by linarith : 1 ≤ p)).2 (mem_univ ((a + b) / 2))
    (mem_univ b) (by linarith : 0 ≤ 2 * θ) (by linarith : 0 ≤ 1 - 2 * θ) (by ring)
  simp only [smul_eq_mul] at hconv
  have hmid := abs_rpow_midpoint_le hp a b
  have hscale : |(a - b) / 2| ^ p = (1 / 2 : ℝ) ^ p * |a - b| ^ p := by
    rw [div_eq_mul_inv, mul_comm, abs_mul, abs_of_nonneg (by positivity),
      Real.mul_rpow (by positivity) (abs_nonneg _), one_div]
  have hpow : 2 * θ * ((1 / 2 : ℝ) ^ p * |a - b| ^ p) =
      (1 / 2 : ℝ) ^ (p - 1) * θ * |a - b| ^ p := by
    have hp_eq : p = (p - 1) + 1 := by ring
    conv_lhs => rw [hp_eq, Real.rpow_add (by positivity), Real.rpow_one]
    ring_nf
  rw [hcomb]
  nlinarith [hscale, hpow]

/-- On `ℝ`, the power function `t ↦ |t| ^ p` is `p`-hyperconvex for every `p ≥ 2` with explicit
sharp modulus `(1 / 2) ^ (p - 1) > 0`. -/
theorem abs_rpow_isGammaHyperconvex {p : ℝ} (hp : 2 ≤ p) :
    IsGammaHyperconvex p ((1 / 2 : ℝ) ^ (p - 1)) (fun t : ℝ ↦ |t| ^ p) := by
  refine ⟨by positivity, fun a b θ hθ ↦ ?_⟩
  have hθ0 : 0 ≤ θ := hθ.1
  have hθ1 : θ ≤ 1 := hθ.2
  simp only [smul_eq_mul, Real.norm_eq_abs]
  rcases le_total θ (1 / 2) with hle | hge
  · rw [min_eq_left (by linarith)]
    exact abs_rpow_hyperconvex_half hp a b θ hθ0 hle
  · rw [min_eq_right (by linarith)]
    have hsym := abs_rpow_hyperconvex_half hp b a (1 - θ) (by linarith) (by linarith)
    have hab : |b - a| = |a - b| := abs_sub_comm b a
    have h1 : (1 - θ) * b + (1 - (1 - θ)) * a = θ * a + (1 - θ) * b := by ring
    have h2 : 1 - (1 - θ) = θ := by ring
    rw [hab, h1, h2] at hsym
    linarith

/-- On `ℝ`, the normalized power energy `t ↦ |t| ^ p / p` is `p`-hyperconvex for every `p ≥ 2`
with modulus `(1 / 2) ^ (p - 1) / p > 0`. -/
theorem rpow_div_isGammaHyperconvex {p : ℝ} (hp : 2 ≤ p) :
    IsGammaHyperconvex p ((1 / 2 : ℝ) ^ (p - 1) / p) (fun t : ℝ ↦ |t| ^ p / p) := by
  have hp0 : 0 < p := by linarith
  have hscaled := isGammaHyperconvex_smul_nonneg (abs_rpow_isGammaHyperconvex hp)
    (inv_pos.mpr hp0)
  convert hscaled using 2 <;> ring

/-- Weighted integral `p`-hyperconvexity inequality: if `w ≥ 0` and the four integrands are
integrable on `(α, μ₀)`, then for `p ≥ 2` and `θ ∈ [0, 1]`,
`∫ x, w x * |θ * u x + (1 - θ) * v x| ^ p ∂μ₀ + (1 / 2) ^ (p - 1) * min θ (1 - θ) *`
`∫ x, w x * |u x - v x| ^ p ∂μ₀ ≤ θ * ∫ x, w x * |u x| ^ p ∂μ₀ +`
`(1 - θ) * ∫ x, w x * |v x| ^ p ∂μ₀`. -/
theorem integral_weighted_abs_rpow_ineq {α : Type*} [MeasurableSpace α] {μ₀ : Measure α}
    {p : ℝ} (hp : 2 ≤ p) {w u v : α → ℝ} (hw : ∀ x, 0 ≤ w x)
    (hu : Integrable (fun x ↦ w x * |u x| ^ p) μ₀)
    (hv : Integrable (fun x ↦ w x * |v x| ^ p) μ₀)
    (hdiff : Integrable (fun x ↦ w x * |u x - v x| ^ p) μ₀)
    {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1)
    (hcomb : Integrable (fun x ↦ w x * |θ * u x + (1 - θ) * v x| ^ p) μ₀) :
    (∫ x, w x * |θ * u x + (1 - θ) * v x| ^ p ∂μ₀) +
      (1 / 2 : ℝ) ^ (p - 1) * min θ (1 - θ) * (∫ x, w x * |u x - v x| ^ p ∂μ₀) ≤
      θ * (∫ x, w x * |u x| ^ p ∂μ₀) + (1 - θ) * (∫ x, w x * |v x| ^ p ∂μ₀) := by
  have hbase := abs_rpow_isGammaHyperconvex hp
  have hpt : ∀ x,
      w x * |θ * u x + (1 - θ) * v x| ^ p +
        (1 / 2 : ℝ) ^ (p - 1) * min θ (1 - θ) * (w x * |u x - v x| ^ p) ≤
      θ * (w x * |u x| ^ p) + (1 - θ) * (w x * |v x| ^ p) := fun x ↦ by
    have hx := mul_le_mul_of_nonneg_left (hbase.ineq (u x) (v x) hθ) (hw x)
    simp only [smul_eq_mul, Real.norm_eq_abs] at hx
    linarith
  have h_lhs := hcomb.add (hdiff.const_mul ((1 / 2 : ℝ) ^ (p - 1) * min θ (1 - θ)))
  have h_rhs := (hu.const_mul θ).add (hv.const_mul (1 - θ))
  have hint := integral_mono h_lhs h_rhs hpt
  dsimp only [Pi.add_apply] at hint
  rw [integral_add hcomb (hdiff.const_mul _), integral_const_mul,
    integral_add (hu.const_mul θ) (hv.const_mul (1 - θ)),
    integral_const_mul, integral_const_mul] at hint
  exact hint

/-- Concrete intended-domain witness: on `ℝ`, `t ↦ |t| ^ 3 / 3 + |t| ^ 2 / 2` is `3`-hyperconvex
with modulus `(1 / 2) ^ (3 - 1) / 3 = 1 / 12 > 0`. -/
theorem concrete_sum_rpow_div_isGammaHyperconvex :
    IsGammaHyperconvex 3 ((1 / 2 : ℝ) ^ ((3 : ℝ) - 1) / 3)
      ((fun t : ℝ ↦ |t| ^ (3 : ℝ) / 3) + (fun t : ℝ ↦ |t| ^ (2 : ℝ) / 2)) :=
  isGammaHyperconvex_add_left (rpow_div_isGammaHyperconvex (by norm_num))
    (rpow_div_isGammaHyperconvex (by norm_num))

end PowerHyperconvexity

end Papers.arxiv_2312_09142
