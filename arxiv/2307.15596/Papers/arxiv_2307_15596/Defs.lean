module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pham Duy Khanh, Boris Mordukhovich, Vo
   Thanh Phat, Dat Ba Tran, "Inexact proximal methods for weakly convex functions",
   arXiv:2307.15596, https://arxiv.org/abs/2307.15596. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2307_15596/README.md.
-/

public import PaperLib.Analysis.Convex.BrondstedRockafellar
public import PaperLib.Optimization.FirstOrder.DiscreteKLRate
public import PaperLib.Optimization.TrustRegion.ClusterSet
public import PaperLib.Optimization.VariationalAnalysis.ForwardBackwardEnvelope
public import PaperLib.Optimization.VariationalAnalysis.LojasiewiczExponent
public import PaperLib.Optimization.VariationalAnalysis.StrongConvexityDuality
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Data.Nat.Nth

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Definitions for Inexact Proximal Methods on Weakly Convex Functions

Core definitions, variational-analytic constructions, and algorithm structures for
`arXiv:2307.15596v1` ("Inexact Proximal Methods for Weakly Convex Functions" by Pham Duy Khanh,
Boris S. Mordukhovich, Vo Thanh Phat, and Dat Ba Tran), formalized on canonical `Mathlib`,
`TauCeti`, and `PaperLib` carriers.

## Main declarations

- Descent and weak convexity: `SatisfiesDescent`, `IsWeaklyConvex`, `proxOp`, `weakEpsSubdiff`.
- Kurdyka–Łojasiewicz property: `IsKLDesingularizer`, `HasDesingularizedKLAt`,
  `HasKLPropertyAt`, `klPowerFun`.
- Algorithms and index sets: `InexactZeroScheme`, `nullIterSet`, `nonNullIndex`, `nonNullSeq`,
  `InexactPPM`, `forwardStep`, `compositeProxOp`, `gradMap`, `InexactPGM`, `InexactPGM.dir`,
  `InexactPGM.step`, `ipgmC1`, `ipgmC2`, `ipgmConst`, `ipgmSurrogateConst`,
  `forwardBackwardSurrogate`, `InexactFB`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2307.15596v1`):

- `SatisfiesDescent`: Definition `descent condition` (`main.tex:198-202`).
- `IsWeaklyConvex`: Definition `weakly convex def` (`main.tex:247-249`).
- `proxOp`: single-valued proximal selector matching `\eqref{Prox}` (`main.tex:238-239`).
- `weakEpsSubdiff`: Definition `approximate sub` `\label{weak-sub}` (`main.tex:315-320`).
- `IsKLDesingularizer`, `HasDesingularizedKLAt`, `HasKLPropertyAt`, `klPowerFun`:
  Definition `KL ine` (`main.tex:400-412`).
- `InexactZeroScheme`, `nullIterSet`, `nonNullIndex`, `nonNullSeq`:
  Algorithm `scheme continuous mapping`, Definition `nul iter`, and `\eqref{0 zk xjk}`
  (`main.tex:456-488, 569`).
- `InexactPPM`: Algorithm `ppm` (`main.tex:608-635`).
- `forwardStep`, `compositeProxOp`, `gradMap`, `InexactPGM`, `InexactPGM.dir`,
  `InexactPGM.step`: composite operators and Algorithm `pgm` (`main.tex:717-760, 766-771`).
- `ipgmC1`, `ipgmC2`, `ipgmConst`, `ipgmSurrogateConst`, `forwardBackwardSurrogate`:
  surrogate function `\eqref{def surrogate}` and constants `\eqref{def C1 C2}`
  (`main.tex:864-866, 933, 1014-1020`).
- `InexactFB`: Algorithm `ifb` (`main.tex:1312-1327`).

## Formalization notes

All algorithmic indexing is `0`-based (`k = 0` corresponds to paper iteration `k = 1`).
Parameters `ϱ * lam < 1` and `(L + ϱ) * lam < 1` avoid unguarded division by `0` when
`ϱ = 0` (convex case). In `Theorem 3.17` (`main.tex:933`) and `\eqref{def surrogate}`
(`main.tex:1020`), the constant is `C₁² / (4 C₂²)`, whereas the proof of
`Proposition 3.20` (`main.tex:1037`) contains a typographical slip `C₁ / (4 C₂²)`.
-/

public section

namespace Papers.arxiv_2307_15596

open Filter Set
open scoped Topology ENNReal InnerProductSpace

/-! ### Descent Condition, Weak Convexity, Proximal Selector, and Weak ε-Subdifferential -/

section BasicDefs

/-- A `C¹` function `f : H → ℝ` satisfies the *descent condition* with constant `L > 0`
(`main.tex:198-202`) if `f x ≤ f y + ⟪∇f y, x - y⟫ + (L / 2) * ‖x - y‖ ^ 2` for all
`x, y : H`. -/
def SatisfiesDescent {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (f : H → ℝ) (L : ℝ) : Prop :=
  0 < L ∧ ContDiff ℝ 1 f ∧
    ∀ x y : H, f x ≤ f y + ⟪gradient f y, x - y⟫_ℝ + (L / 2) * ‖x - y‖ ^ 2

/-- Definitional unfolding of `SatisfiesDescent`. -/
theorem satisfiesDescent_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (f : H → ℝ) (L : ℝ) :
    SatisfiesDescent f L =
      (0 < L ∧ ContDiff ℝ 1 f ∧
        ∀ x y : H, f x ≤ f y + ⟪gradient f y, x - y⟫_ℝ + (L / 2) * ‖x - y‖ ^ 2) := by rfl

/-- Characterization of `SatisfiesDescent`. -/
@[simp, grind =]
theorem satisfiesDescent_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {f : H → ℝ} {L : ℝ} :
    SatisfiesDescent f L ↔
      0 < L ∧ ContDiff ℝ 1 f ∧
        ∀ x y : H, f x ≤ f y + ⟪gradient f y, x - y⟫_ℝ + (L / 2) * ‖x - y‖ ^ 2 := by rfl

/-- An extended-real function `g : H → EReal` is *`ϱ`-weakly convex* (`ϱ ≥ 0`,
`main.tex:247-249`) if it is proper, lower semicontinuous, and `(-ϱ)`-strongly convex
(equivalently, `g(·) + (ϱ / 2) ‖·‖ ^ 2` has convex real epigraph). -/
def IsWeaklyConvex {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (ϱ : ℝ) (g : H → EReal) : Prop :=
  0 ≤ ϱ ∧ VariationalAnalysis.IsProperPotential g ∧ LowerSemicontinuous g ∧
    VariationalAnalysis.IsStronglyConvexWith (-ϱ) g

/-- Definitional unfolding of `IsWeaklyConvex`. -/
theorem isWeaklyConvex_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (ϱ : ℝ) (g : H → EReal) :
    IsWeaklyConvex ϱ g =
      (0 ≤ ϱ ∧ VariationalAnalysis.IsProperPotential g ∧ LowerSemicontinuous g ∧
        VariationalAnalysis.IsStronglyConvexWith (-ϱ) g) := by rfl

/-- Characterization of `IsWeaklyConvex`. -/
@[simp, grind =]
theorem isWeaklyConvex_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ϱ : ℝ} {g : H → EReal} :
    IsWeaklyConvex ϱ g ↔
      0 ≤ ϱ ∧ VariationalAnalysis.IsProperPotential g ∧ LowerSemicontinuous g ∧
        VariationalAnalysis.IsStronglyConvexWith (-ϱ) g := by rfl

/-- Canonical selector for the proximal mapping `Prox_{λ g}(x)` (`main.tex:238-239`),
choosing an element of `VariationalAnalysis.highOrderProxOp g 2 lam x` when nonempty and
returning `x` otherwise. -/
noncomputable def proxOp {H : Type*} [SeminormedAddCommGroup H]
    (g : H → EReal) (lam : ℝ) (x : H) : H := by
  classical exact
    if h : (VariationalAnalysis.highOrderProxOp g 2 lam x).Nonempty then h.some else x

/-- Definitional unfolding of `proxOp`. -/
theorem proxOp_def {H : Type*} [SeminormedAddCommGroup H]
    (g : H → EReal) (lam : ℝ) (x : H) :
    proxOp g lam x =
      (by classical exact
        if h : (VariationalAnalysis.highOrderProxOp g 2 lam x).Nonempty then h.some else x) := by
  rfl

/-- When `highOrderProxOp g 2 lam x` is nonempty, `proxOp g lam x` belongs to it. -/
theorem proxOp_mem_highOrderProxOp_of_nonempty {H : Type*} [SeminormedAddCommGroup H]
    {g : H → EReal} {lam : ℝ} {x : H}
    (h : (VariationalAnalysis.highOrderProxOp g 2 lam x).Nonempty) :
    proxOp g lam x ∈ VariationalAnalysis.highOrderProxOp g 2 lam x := by
  rw [proxOp_def]; classical simp only [h, ↓reduceDIte]; exact h.some_mem

/-- When `highOrderProxOp g 2 lam x = {p}`, `proxOp g lam x = p`. -/
theorem proxOp_eq_of_eq_singleton {H : Type*} [SeminormedAddCommGroup H]
    {g : H → EReal} {lam : ℝ} {x p : H}
    (h : VariationalAnalysis.highOrderProxOp g 2 lam x = {p}) :
    proxOp g lam x = p := by
  have hmem := proxOp_mem_highOrderProxOp_of_nonempty (h ▸ Set.singleton_nonempty p)
  rwa [h, Set.mem_singleton_iff] at hmem

/-- The *weak `ε`-subdifferential* `∂_{ε, ϱ} g(xBar)` of a function `g : H → EReal` at `xBar`
(`main.tex:315-320`), empty if `ε < 0`, `ϱ < 0`, or `xBar ∉ dom g`. -/
def weakEpsSubdiff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (g : H → EReal) (ε ϱ : ℝ) (xBar : H) : Set H :=
  {v : H | 0 ≤ ε ∧ 0 ≤ ϱ ∧ g xBar ≠ ⊥ ∧ g xBar ≠ ⊤ ∧
    ∀ x : H, g xBar + ((⟪v, x - xBar⟫_ℝ - (ϱ / 2) * ‖x - xBar‖ ^ 2 - ε : ℝ) : EReal) ≤ g x}

/-- Definitional unfolding of `weakEpsSubdiff`. -/
theorem weakEpsSubdiff_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (g : H → EReal) (ε ϱ : ℝ) (xBar : H) :
    weakEpsSubdiff g ε ϱ xBar =
      {v : H | 0 ≤ ε ∧ 0 ≤ ϱ ∧ g xBar ≠ ⊥ ∧ g xBar ≠ ⊤ ∧
        ∀ x : H,
          g xBar + ((⟪v, x - xBar⟫_ℝ - (ϱ / 2) * ‖x - xBar‖ ^ 2 - ε : ℝ) : EReal) ≤ g x} := by
  rfl

/-- Membership characterization of `weakEpsSubdiff`. -/
@[simp, grind =]
theorem mem_weakEpsSubdiff_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {g : H → EReal} {ε ϱ : ℝ} {xBar v : H} :
    v ∈ weakEpsSubdiff g ε ϱ xBar ↔
      0 ≤ ε ∧ 0 ≤ ϱ ∧ g xBar ≠ ⊥ ∧ g xBar ≠ ⊤ ∧
        ∀ x : H,
          g xBar + ((⟪v, x - xBar⟫_ℝ - (ϱ / 2) * ‖x - xBar‖ ^ 2 - ε : ℝ) : EReal) ≤ g x := by
  rfl

end BasicDefs

/-! ### Kurdyka–Łojasiewicz Desingularizers and Property -/

section KLDefs

/-- A desingularizing function `ψ : [0, η) → [0, ∞)` on `η ∈ (0, ∞]` (`main.tex:400-406`):
concave, continuous on `[0, η)` with `ψ 0 = 0`, `C¹`-smooth on `(0, η)` with `deriv ψ > 0`. -/
def IsKLDesingularizer (η : ℝ≥0∞) (ψ : ℝ → ℝ) : Prop :=
  0 < η ∧ ψ 0 = 0 ∧
    (∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < η → 0 ≤ ψ t) ∧
    ContinuousOn ψ {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < η} ∧
    ConcaveOn ℝ {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < η} ψ ∧
    ContDiffOn ℝ 1 ψ {t : ℝ | 0 < t ∧ ENNReal.ofReal t < η} ∧
    ∀ t : ℝ, 0 < t → ENNReal.ofReal t < η → 0 < deriv ψ t

/-- Definitional unfolding of `IsKLDesingularizer`. -/
theorem isKLDesingularizer_def (η : ℝ≥0∞) (ψ : ℝ → ℝ) :
    IsKLDesingularizer η ψ =
      (0 < η ∧ ψ 0 = 0 ∧
        (∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < η → 0 ≤ ψ t) ∧
        ContinuousOn ψ {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < η} ∧
        ConcaveOn ℝ {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < η} ψ ∧
        ContDiffOn ℝ 1 ψ {t : ℝ | 0 < t ∧ ENNReal.ofReal t < η} ∧
        ∀ t : ℝ, 0 < t → ENNReal.ofReal t < η → 0 < deriv ψ t) := by rfl

/-- Characterization of `IsKLDesingularizer`. -/
@[simp, grind =]
theorem isKLDesingularizer_iff {η : ℝ≥0∞} {ψ : ℝ → ℝ} :
    IsKLDesingularizer η ψ ↔
      0 < η ∧ ψ 0 = 0 ∧
        (∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < η → 0 ≤ ψ t) ∧
        ContinuousOn ψ {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < η} ∧
        ConcaveOn ℝ {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < η} ψ ∧
        ContDiffOn ℝ 1 ψ {t : ℝ | 0 < t ∧ ENNReal.ofReal t < η} ∧
        ∀ t : ℝ, 0 < t → ENNReal.ofReal t < η → 0 < deriv ψ t := by rfl

/-- Power-law desingularizing function `t ↦ M * t ^ (1 - q)` (`main.tex:414, 594, 695, 1140`). -/
noncomputable def klPowerFun (M q t : ℝ) : ℝ := M * t ^ (1 - q)

/-- Definitional unfolding of `klPowerFun`. -/
theorem klPowerFun_def (M q : ℝ) : klPowerFun M q = fun t ↦ M * t ^ (1 - q) := by rfl

/-- Evaluation formula for `klPowerFun`. -/
@[simp, grind =]
theorem klPowerFun_apply (M q t : ℝ) : klPowerFun M q t = M * t ^ (1 - q) := by rfl

/-- Extended-real KL property of `f : E → EReal` at `xBar` with explicit desingularizing
function `ψ` (`main.tex:400-412`). Note `xBar ∈ dom ∂f` implies `f xBar ≠ ⊥` and
`f xBar ≠ ⊤`, and `∀ ξ ∈ limitingSubdiff f x, 1 ≤ ψ' * ‖ξ‖` holds vacuously when `∂f x = ∅`
(matching `dist(0, ∅) = ∞`). -/
def HasDesingularizedKLAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → EReal) (xBar : E) (ψ : ℝ → ℝ) : Prop :=
  (VariationalAnalysis.limitingSubdiff f xBar).Nonempty ∧
    ∃ (η : ℝ≥0∞) (U : Set E), U ∈ 𝓝 xBar ∧ IsKLDesingularizer η ψ ∧
      ∀ x ∈ U, f x ≠ ⊥ → f x ≠ ⊤ → (f xBar).toReal < (f x).toReal →
        ENNReal.ofReal ((f x).toReal - (f xBar).toReal) < η →
        ∀ ξ ∈ VariationalAnalysis.limitingSubdiff f x,
          1 ≤ deriv ψ ((f x).toReal - (f xBar).toReal) * ‖ξ‖

/-- Definitional unfolding of `HasDesingularizedKLAt`. -/
theorem hasDesingularizedKLAt_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → EReal) (xBar : E) (ψ : ℝ → ℝ) :
    HasDesingularizedKLAt f xBar ψ =
      ((VariationalAnalysis.limitingSubdiff f xBar).Nonempty ∧
        ∃ (η : ℝ≥0∞) (U : Set E), U ∈ 𝓝 xBar ∧ IsKLDesingularizer η ψ ∧
          ∀ x ∈ U, f x ≠ ⊥ → f x ≠ ⊤ → (f xBar).toReal < (f x).toReal →
            ENNReal.ofReal ((f x).toReal - (f xBar).toReal) < η →
            ∀ ξ ∈ VariationalAnalysis.limitingSubdiff f x,
              1 ≤ deriv ψ ((f x).toReal - (f xBar).toReal) * ‖ξ‖) := by rfl

/-- Characterization of `HasDesingularizedKLAt`. -/
@[simp, grind =]
theorem hasDesingularizedKLAt_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → EReal} {xBar : E} {ψ : ℝ → ℝ} :
    HasDesingularizedKLAt f xBar ψ ↔
      (VariationalAnalysis.limitingSubdiff f xBar).Nonempty ∧
        ∃ (η : ℝ≥0∞) (U : Set E), U ∈ 𝓝 xBar ∧ IsKLDesingularizer η ψ ∧
          ∀ x ∈ U, f x ≠ ⊥ → f x ≠ ⊤ → (f xBar).toReal < (f x).toReal →
            ENNReal.ofReal ((f x).toReal - (f xBar).toReal) < η →
            ∀ ξ ∈ VariationalAnalysis.limitingSubdiff f x,
              1 ≤ deriv ψ ((f x).toReal - (f xBar).toReal) * ‖ξ‖ := by rfl

/-- `f : E → EReal` enjoys the Kurdyka–Łojasiewicz property at `xBar` (`main.tex:400-412`). -/
def HasKLPropertyAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → EReal) (xBar : E) : Prop :=
  ∃ ψ : ℝ → ℝ, HasDesingularizedKLAt f xBar ψ

/-- Definitional unfolding of `HasKLPropertyAt`. -/
theorem hasKLPropertyAt_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → EReal) (xBar : E) :
    HasKLPropertyAt f xBar = ∃ ψ : ℝ → ℝ, HasDesingularizedKLAt f xBar ψ := by rfl

/-- Characterization of `HasKLPropertyAt`. -/
@[simp, grind =]
theorem hasKLPropertyAt_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → EReal} {xBar : E} :
    HasKLPropertyAt f xBar ↔ ∃ ψ : ℝ → ℝ, HasDesingularizedKLAt f xBar ψ := by rfl

end KLDefs

/-! ### General Zero-Finding Scheme and Null Iterations -/

section SchemeDefs

/-- General inexact framework for finding zeros of a continuous mapping `G : H → H`
(`Algorithm 1`, `main.tex:456-479`). Iterations are `0`-indexed (`k = 0` corresponds to
paper `k = 1`). -/
structure InexactZeroScheme {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (G : H → H) where
  /-- Iterate sequence. -/
  x : ℕ → H
  /-- Inexact gradient/mapping evaluations `g k` approximating `G (x k)`. -/
  g : ℕ → H
  /-- Search directions `d k`. -/
  d : ℕ → H
  /-- Tolerance radii `ε_k > 0`. -/
  eps : ℕ → ℝ
  /-- Null-step threshold radii `r_k > 0`. -/
  r : ℕ → ℝ
  /-- Positive stepsizes `t_k > 0`. -/
  t : ℕ → ℝ
  /-- Reduction factor `μ ∈ (0, 1)` for `r_k`. -/
  mu : ℝ
  /-- Reduction factor `θ ∈ (0, 1)` for `ε_k`. -/
  theta : ℝ
  /-- Positivity of initial error tolerance `ε_0`. -/
  eps_pos : 0 < eps 0
  /-- Positivity of initial radius `r_0`. -/
  r_pos : 0 < r 0
  /-- Inclusion `μ ∈ (0, 1)`. -/
  mu_mem : mu ∈ Set.Ioo 0 1
  /-- Inclusion `θ ∈ (0, 1)`. -/
  theta_mem : theta ∈ Set.Ioo 0 1
  /-- Error bound `‖g_k - G(x_k)‖ ≤ ε_k`. -/
  g_spec : ∀ k : ℕ, ‖g k - G (x k)‖ ≤ eps k
  /-- Update rule for `r_{k+1}`. -/
  r_succ : ∀ k : ℕ, r (k + 1) = if ‖g k‖ ≤ r k + eps k then mu * r k else r k
  /-- Update rule for `ε_{k+1}`. -/
  eps_succ : ∀ k : ℕ, eps (k + 1) = if ‖g k‖ ≤ r k + eps k then theta * eps k else eps k
  /-- Direction formula `d_k`. -/
  d_eq : ∀ k : ℕ,
    d k = if ‖g k‖ ≤ r k + eps k then 0 else -((‖g k‖ - eps k) / ‖g k‖) • g k
  /-- Positivity of stepsizes `t_k`. -/
  t_pos : ∀ k : ℕ, 0 < t k
  /-- Iterate update rule `x_{k+1} = x_k + t_k d_k`. -/
  x_succ : ∀ k : ℕ, x (k + 1) = x k + t k • d k

/-- Set `𝒩` of null iteration indices (`Definition 3.1`, `main.tex:483-488`), i.e., indices
`k` at which `x (k + 1) = x k`. -/
def nullIterSet {H : Type*} (x : ℕ → H) : Set ℕ := {k : ℕ | x (k + 1) = x k}

/-- Definitional unfolding of `nullIterSet`. -/
theorem nullIterSet_def {H : Type*} (x : ℕ → H) :
    nullIterSet x = {k : ℕ | x (k + 1) = x k} := by rfl

/-- Membership characterization of `nullIterSet`. -/
@[simp, grind =]
theorem mem_nullIterSet_iff {H : Type*} {x : ℕ → H} {k : ℕ} :
    k ∈ nullIterSet x ↔ x (k + 1) = x k := by rfl

/-- Increasing enumeration `j_k` of non-null iterations `(nullIterSet x)ᶜ`
(`main.tex:567`). -/
noncomputable def nonNullIndex {H : Type*} (x : ℕ → H) (k : ℕ) : ℕ :=
  Nat.nth (fun n ↦ n ∉ nullIterSet x) k

/-- Definitional unfolding of `nonNullIndex`. -/
theorem nonNullIndex_def {H : Type*} (x : ℕ → H) (k : ℕ) :
    nonNullIndex x k = Nat.nth (fun n ↦ n ∉ nullIterSet x) k := by rfl

/-- Non-null subsequence `z_k := x (j_k)` (`\eqref{0 zk xjk}`, `main.tex:569`). -/
noncomputable def nonNullSeq {H : Type*} (x : ℕ → H) (k : ℕ) : H :=
  x (nonNullIndex x k)

/-- Definitional unfolding of `nonNullSeq`. -/
theorem nonNullSeq_def {H : Type*} (x : ℕ → H) (k : ℕ) :
    nonNullSeq x k = x (nonNullIndex x k) := by rfl

/-- Evaluation formula for `nonNullSeq`. -/
@[simp, grind =]
theorem nonNullSeq_apply {H : Type*} (x : ℕ → H) (k : ℕ) :
    nonNullSeq x k = x (nonNullIndex x k) := by rfl

end SchemeDefs

/-! ### Inexact Proximal Point Method (`IPPM`) -/

section PPMDefs

/-- Inexact proximal point method (`Algorithm 2`, `main.tex:608-635`) for a `ϱ`-weakly
convex function `gFunc : H → EReal` with `lam > 0` and `ϱ * lam < 1`. -/
structure InexactPPM {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (gFunc : H → EReal) (ϱ : ℝ) where
  /-- Iterate sequence. -/
  x : ℕ → H
  /-- Inexact proximal points `p_k`. -/
  p : ℕ → H
  /-- Approximate Moreau gradient evaluations `g_k = λ⁻¹ (x_k - p_k)`. -/
  gSeq : ℕ → H
  /-- Search directions `d_k`. -/
  d : ℕ → H
  /-- Error tolerances `ε_k > 0`. -/
  eps : ℕ → ℝ
  /-- Null-step radii `r_k > 0`. -/
  r : ℕ → ℝ
  /-- Stepsizes `t_k ∈ [τ₁, τ₂]`. -/
  t : ℕ → ℝ
  /-- Proximal parameter `λ`. -/
  lam : ℝ
  /-- Stepsize lower bound `τ₁`. -/
  tau₁ : ℝ
  /-- Stepsize upper bound `τ₂`. -/
  tau₂ : ℝ
  /-- Reduction factor `μ ∈ (0, 1)`. -/
  mu : ℝ
  /-- Reduction factor `θ ∈ (0, 1)`. -/
  theta : ℝ
  /-- Positivity of `λ`. -/
  lam_pos : 0 < lam
  /-- Weak-convexity compatibility `ϱ * λ < 1` (equivalent to `λ < ϱ⁻¹` with `0⁻¹ = ∞`). -/
  rho_mul_lam_lt : ϱ * lam < 1
  /-- Positivity of `τ₁`. -/
  tau₁_pos : 0 < tau₁
  /-- Ordering `τ₁ ≤ τ₂`. -/
  tau₁_le_tau₂ : tau₁ ≤ tau₂
  /-- Upper bound `τ₂ < 2 λ`. -/
  tau₂_lt : tau₂ < 2 * lam
  /-- Positivity of initial error `ε_0`. -/
  eps_pos : 0 < eps 0
  /-- Positivity of initial radius `r_0`. -/
  r_pos : 0 < r 0
  /-- Inclusion `μ ∈ (0, 1)`. -/
  mu_mem : mu ∈ Set.Ioo 0 1
  /-- Inclusion `θ ∈ (0, 1)`. -/
  theta_mem : theta ∈ Set.Ioo 0 1
  /-- Proximal accuracy `‖p_k - Prox_{λ g}(x_k)‖ ≤ λ ε_k`. -/
  p_spec : ∀ k : ℕ, ‖p k - proxOp gFunc lam (x k)‖ ≤ lam * eps k
  /-- Definition of `g_k = λ⁻¹ (x_k - p_k)`. -/
  gSeq_eq : ∀ k : ℕ, gSeq k = lam⁻¹ • (x k - p k)
  /-- Update rule for `r_{k+1}`. -/
  r_succ : ∀ k : ℕ, r (k + 1) = if ‖gSeq k‖ ≤ r k + eps k then mu * r k else r k
  /-- Update rule for `ε_{k+1}`. -/
  eps_succ : ∀ k : ℕ, eps (k + 1) = if ‖gSeq k‖ ≤ r k + eps k then theta * eps k else eps k
  /-- Direction formula `d_k`. -/
  d_eq : ∀ k : ℕ,
    d k = if ‖gSeq k‖ ≤ r k + eps k then 0 else -((‖gSeq k‖ - eps k) / ‖gSeq k‖) • gSeq k
  /-- Stepsize bounds `t_k ∈ [τ₁, τ₂]`. -/
  t_mem : ∀ k : ℕ, t k ∈ Set.Icc tau₁ tau₂
  /-- Iterate update `x_{k+1} = x_k + t_k d_k`. -/
  x_succ : ∀ k : ℕ, x (k + 1) = x k + t k • d k

end PPMDefs

/-! ### Composite Gradient Mapping, IPGM, Surrogate, and iFB -/

section PGMDefs

/-- Forward gradient step `F_λ(x) := x - λ ∇f(x)` (`main.tex:720`). -/
noncomputable def forwardStep {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (f : H → ℝ) (lam : ℝ) (x : H) : H :=
  x - lam • gradient f x

/-- Definitional unfolding of `forwardStep`. -/
theorem forwardStep_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (f : H → ℝ) (lam : ℝ) :
    forwardStep f lam = fun x ↦ x - lam • gradient f x := by rfl

/-- Evaluation formula for `forwardStep`. -/
@[simp, grind =]
theorem forwardStep_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (f : H → ℝ) (lam : ℝ) (x : H) :
    forwardStep f lam x = x - lam • gradient f x := by rfl

/-- Composite gradient mapping `T_λ(x) := Prox_{λ g}(F_λ(x))` (`main.tex:718`). -/
noncomputable def compositeProxOp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (f : H → ℝ) (gFunc : H → EReal) (lam : ℝ) (x : H) : H :=
  proxOp gFunc lam (forwardStep f lam x)

/-- Definitional unfolding of `compositeProxOp`. -/
theorem compositeProxOp_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (f : H → ℝ) (gFunc : H → EReal) (lam : ℝ) :
    compositeProxOp f gFunc lam = fun x ↦ proxOp gFunc lam (forwardStep f lam x) := by rfl

/-- Evaluation formula for `compositeProxOp`. -/
@[simp, grind =]
theorem compositeProxOp_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (f : H → ℝ) (gFunc : H → EReal) (lam : ℝ) (x : H) :
    compositeProxOp f gFunc lam x = proxOp gFunc lam (forwardStep f lam x) := by rfl

/-- Proximal gradient mapping `G_λ(x) := λ⁻¹ (x - T_λ(x))` (`main.tex:733`). -/
noncomputable def gradMap {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (f : H → ℝ) (gFunc : H → EReal) (lam : ℝ) (x : H) : H :=
  lam⁻¹ • (x - compositeProxOp f gFunc lam x)

/-- Definitional unfolding of `gradMap`. -/
theorem gradMap_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (f : H → ℝ) (gFunc : H → EReal) (lam : ℝ) :
    gradMap f gFunc lam = fun x ↦ lam⁻¹ • (x - compositeProxOp f gFunc lam x) := by rfl

/-- Evaluation formula for `gradMap`. -/
@[simp, grind =]
theorem gradMap_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (f : H → ℝ) (gFunc : H → EReal) (lam : ℝ) (x : H) :
    gradMap f gFunc lam x = lam⁻¹ • (x - compositeProxOp f gFunc lam x) := by rfl

/-- Inexact proximal gradient method (`Algorithm 3`, `main.tex:745-760`) for `φ = f + gFunc`,
where `L > 0` and `ϱ ≥ 0` satisfy `(L + ϱ) * λ < 1`. -/
structure InexactPGM {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (f : H → ℝ) (gFunc : H → EReal) (L ϱ : ℝ) where
  /-- Iterate sequence. -/
  x : ℕ → H
  /-- Inexact proximal points `p_k`. -/
  p : ℕ → H
  /-- Approximate gradient mapping `g_k = λ⁻¹ (x_k - p_k)`. -/
  gSeq : ℕ → H
  /-- Tolerance radii `ε_k > 0`. -/
  eps : ℕ → ℝ
  /-- Null-step threshold radii `r_k > 0`. -/
  r : ℕ → ℝ
  /-- Manually controlled subproblem error bounds `ρ_k ≥ 0`. -/
  rho : ℕ → ℝ
  /-- Proximal parameter `λ ∈ (0, (L + ϱ)⁻¹)`. -/
  lam : ℝ
  /-- Reduction factor `μ ∈ (0, 1)`. -/
  mu : ℝ
  /-- Reduction factor `θ ∈ (0, 1)`. -/
  theta : ℝ
  /-- Positivity of `λ`. -/
  lam_pos : 0 < lam
  /-- Stepsize bound `(L + ϱ) * λ < 1`. -/
  step_lt : (L + ϱ) * lam < 1
  /-- Positivity of initial tolerance `ε_0`. -/
  eps_pos : 0 < eps 0
  /-- Positivity of initial radius `r_0`. -/
  r_pos : 0 < r 0
  /-- Inclusion `μ ∈ (0, 1)`. -/
  mu_mem : mu ∈ Set.Ioo 0 1
  /-- Inclusion `θ ∈ (0, 1)`. -/
  theta_mem : theta ∈ Set.Ioo 0 1
  /-- Nonnegativity of `ρ_k`. -/
  rho_nonneg : ∀ k : ℕ, 0 ≤ rho k
  /-- Subproblem error criterion `\eqref{subproblem}`. -/
  p_spec : ∀ k : ℕ,
    VariationalAnalysis.highOrderProxObj gFunc 2 lam (forwardStep f lam (x k)) (p k) ≤
      VariationalAnalysis.highOrderMoreauEnv gFunc 2 lam (forwardStep f lam (x k)) +
        ((min (lam * (1 - lam * ϱ) * eps k ^ 2 / 2) (rho k) : ℝ) : EReal)
  /-- Definition of `g_k = λ⁻¹ (x_k - p_k)`. -/
  gSeq_eq : ∀ k : ℕ, gSeq k = lam⁻¹ • (x k - p k)
  /-- Update rule for `r_{k+1}`. -/
  r_succ : ∀ k : ℕ, r (k + 1) = if ‖gSeq k‖ ≤ r k + eps k then mu * r k else r k
  /-- Update rule for `ε_{k+1}`. -/
  eps_succ : ∀ k : ℕ, eps (k + 1) = if ‖gSeq k‖ ≤ r k + eps k then theta * eps k else eps k
  /-- Iterate update rule `x_{k+1}`. -/
  x_succ : ∀ k : ℕ, x (k + 1) = if ‖gSeq k‖ ≤ r k + eps k then x k else p k

/-- Associated direction sequence `d_k` for `InexactPGM` (`\eqref{1.8}`, `main.tex:766-768`). -/
noncomputable def InexactPGM.dir {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {f : H → ℝ} {gFunc : H → EReal} {L ϱ : ℝ}
    (A : InexactPGM f gFunc L ϱ) (k : ℕ) : H :=
  if ‖A.gSeq k‖ ≤ A.r k + A.eps k then 0
  else -((‖A.gSeq k‖ - A.eps k) / ‖A.gSeq k‖) • A.gSeq k

/-- Definitional unfolding of `InexactPGM.dir`. -/
theorem InexactPGM.dir_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {f : H → ℝ} {gFunc : H → EReal} {L ϱ : ℝ}
    (A : InexactPGM f gFunc L ϱ) (k : ℕ) :
    A.dir k =
      if ‖A.gSeq k‖ ≤ A.r k + A.eps k then 0
      else -((‖A.gSeq k‖ - A.eps k) / ‖A.gSeq k‖) • A.gSeq k := by rfl

/-- Null branch of `InexactPGM.dir`. -/
theorem InexactPGM.dir_of_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {f : H → ℝ} {gFunc : H → EReal} {L ϱ : ℝ}
    (A : InexactPGM f gFunc L ϱ) {k : ℕ} (h : ‖A.gSeq k‖ ≤ A.r k + A.eps k) :
    A.dir k = 0 := by
  rw [A.dir_def, ite_eq_left h]

/-- Non-null branch of `InexactPGM.dir`. -/
theorem InexactPGM.dir_of_lt {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {f : H → ℝ} {gFunc : H → EReal} {L ϱ : ℝ}
    (A : InexactPGM f gFunc L ϱ) {k : ℕ} (h : A.r k + A.eps k < ‖A.gSeq k‖) :
    A.dir k = -((‖A.gSeq k‖ - A.eps k) / ‖A.gSeq k‖) • A.gSeq k := by
  rw [A.dir_def, ite_eq_right (not_le_of_gt h)]

/-- Associated effective stepsize `t_k` for `InexactPGM` (`\eqref{1.8}`, `main.tex:769-771`). -/
noncomputable def InexactPGM.step {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {f : H → ℝ} {gFunc : H → EReal} {L ϱ : ℝ}
    (A : InexactPGM f gFunc L ϱ) (k : ℕ) : ℝ := by
  classical exact if A.dir k = 0 then 2 * A.lam else A.lam * (‖A.gSeq k‖ / ‖A.dir k‖)

/-- Definitional unfolding of `InexactPGM.step`. -/
theorem InexactPGM.step_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {f : H → ℝ} {gFunc : H → EReal} {L ϱ : ℝ}
    (A : InexactPGM f gFunc L ϱ) (k : ℕ) :
    A.step k =
      (by classical exact if A.dir k = 0 then 2 * A.lam else A.lam * (‖A.gSeq k‖ / ‖A.dir k‖)) :=
  by rfl

/-- Null-direction branch of `InexactPGM.step`. -/
theorem InexactPGM.step_of_dir_eq_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {f : H → ℝ} {gFunc : H → EReal} {L ϱ : ℝ}
    (A : InexactPGM f gFunc L ϱ) {k : ℕ} (h : A.dir k = 0) :
    A.step k = 2 * A.lam := by
  rw [A.step_def]; classical simp only [h, ↓reduceIte]

/-- Nonzero-direction branch of `InexactPGM.step`. -/
theorem InexactPGM.step_of_dir_ne_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {f : H → ℝ} {gFunc : H → EReal} {L ϱ : ℝ}
    (A : InexactPGM f gFunc L ϱ) {k : ℕ} (h : A.dir k ≠ 0) :
    A.step k = A.lam * (‖A.gSeq k‖ / ‖A.dir k‖) := by
  rw [A.step_def]; classical simp only [h, ↓reduceIte]

/-- Constant `C₁ := λ (1 - λ (L + ϱ))` (`\eqref{def C1 C2}`, `main.tex:865`). -/
def ipgmC1 (L ϱ lam : ℝ) : ℝ := lam * (1 - lam * (L + ϱ))

/-- Definitional unfolding of `ipgmC1`. -/
theorem ipgmC1_def (L ϱ lam : ℝ) : ipgmC1 L ϱ lam = lam * (1 - lam * (L + ϱ)) := by rfl

/-- Constant `C₂ := 2 (√(2 / (λ⁻¹ - ϱ)) + √(2 λ))` (`\eqref{def C1 C2}`, `main.tex:865`). -/
noncomputable def ipgmC2 (ϱ lam : ℝ) : ℝ :=
  2 * (Real.sqrt (2 / (lam⁻¹ - ϱ)) + Real.sqrt (2 * lam))

/-- Definitional unfolding of `ipgmC2`. -/
theorem ipgmC2_def (ϱ lam : ℝ) :
    ipgmC2 ϱ lam = 2 * (Real.sqrt (2 / (lam⁻¹ - ϱ)) + Real.sqrt (2 * lam)) := by rfl

/-- Adaptive subproblem constant `C := min {C₁² / (4 C₂²), C₁ / 4}` (`main.tex:933`). -/
noncomputable def ipgmConst (L ϱ lam : ℝ) : ℝ :=
  min (ipgmC1 L ϱ lam ^ 2 / (4 * ipgmC2 ϱ lam ^ 2)) (ipgmC1 L ϱ lam / 4)

/-- Definitional unfolding of `ipgmConst`. -/
theorem ipgmConst_def (L ϱ lam : ℝ) :
    ipgmConst L ϱ lam =
      min (ipgmC1 L ϱ lam ^ 2 / (4 * ipgmC2 ϱ lam ^ 2)) (ipgmC1 L ϱ lam / 4) := by rfl

/-- Surrogate tolerance constant `𝒞 := min {λ (1 - λ ϱ) / 2, C₁² / (4 C₂²), C₁ / 4}`
(`main.tex:1020`). -/
noncomputable def ipgmSurrogateConst (L ϱ lam : ℝ) : ℝ :=
  min (lam * (1 - lam * ϱ) / 2) (ipgmConst L ϱ lam)

/-- Definitional unfolding of `ipgmSurrogateConst`. -/
theorem ipgmSurrogateConst_def (L ϱ lam : ℝ) :
    ipgmSurrogateConst L ϱ lam = min (lam * (1 - lam * ϱ) / 2) (ipgmConst L ϱ lam) := by rfl

/-- Augmented forward-backward surrogate `ℱ_λ(x, ε) := φ_λ(x) + 𝒞 ε²` (`\eqref{def surrogate}`,
`main.tex:1014-1020`), valued in `EReal` so it applies directly in KL theorems and reduces
to a finite real function whenever `gFunc` is proper `ϱ`-weakly convex with `ϱ * lam < 1`. -/
noncomputable def forwardBackwardSurrogate {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (f : H → ℝ) (gFunc : H → EReal)
    (L ϱ lam : ℝ) (p : H × ℝ) : EReal :=
  VariationalAnalysis.forwardBackwardEnvelope f gFunc lam p.1 +
    ((ipgmSurrogateConst L ϱ lam * p.2 ^ 2 : ℝ) : EReal)

/-- Definitional unfolding of `forwardBackwardSurrogate`. -/
theorem forwardBackwardSurrogate_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (f : H → ℝ) (gFunc : H → EReal) (L ϱ lam : ℝ) :
    forwardBackwardSurrogate f gFunc L ϱ lam = fun p ↦
      VariationalAnalysis.forwardBackwardEnvelope f gFunc lam p.1 +
        ((ipgmSurrogateConst L ϱ lam * p.2 ^ 2 : ℝ) : EReal) := by rfl

/-- Evaluation formula for `forwardBackwardSurrogate`. -/
@[simp, grind =]
theorem forwardBackwardSurrogate_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (f : H → ℝ) (gFunc : H → EReal) (L ϱ lam : ℝ) (x : H) (ε : ℝ) :
    forwardBackwardSurrogate f gFunc L ϱ lam (x, ε) =
      VariationalAnalysis.forwardBackwardEnvelope f gFunc lam x +
        ((ipgmSurrogateConst L ϱ lam * ε ^ 2 : ℝ) : EReal) := by rfl

/-- Inexact forward-backward algorithm (`Algorithm 4` `ifb`, `main.tex:1312-1327`) of
Bonettini–Prato–Rebegoldi for convex `gFunc`. -/
structure InexactFB {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (f : H → ℝ) (gFunc : H → EReal) (L : ℝ) where
  /-- Iterate sequence (`x (k + 1) = p^k`). -/
  x : ℕ → H
  /-- Subproblem error bounds `ω_k ≥ 0` with `∑ √ω_k < ∞`. -/
  omega : ℕ → ℝ
  /-- Proximal parameter `λ ∈ (0, L⁻¹)`. -/
  lam : ℝ
  /-- Positivity of `λ`. -/
  lam_pos : 0 < lam
  /-- Upper bound `L * λ < 1`. -/
  lam_lt : L * lam < 1
  /-- Nonnegativity of `ω_k`. -/
  omega_nonneg : ∀ k : ℕ, 0 ≤ omega k
  /-- Summability condition `∑ √ω_k < ∞`. -/
  summable_sqrt_omega : Summable (fun k : ℕ ↦ Real.sqrt (omega k))
  /-- Subproblem stopping criterion `\eqref{stopphi}`. -/
  p_spec : ∀ k : ℕ,
    VariationalAnalysis.highOrderProxObj gFunc 2 lam (forwardStep f lam (x k)) (x (k + 1)) ≤
      VariationalAnalysis.highOrderMoreauEnv gFunc 2 lam (forwardStep f lam (x k)) +
        ((omega k : ℝ) : EReal)
  /-- Strict descent condition `\eqref{condi less}`. -/
  descent_step : ∀ k : ℕ,
    ((⟪gradient f (x k), x (k + 1) - x k⟫_ℝ +
        ‖x (k + 1) - x k‖ ^ 2 / (2 * lam) : ℝ) : EReal) + gFunc (x (k + 1)) <
      gFunc (x k)

end PGMDefs

end Papers.arxiv_2307_15596
