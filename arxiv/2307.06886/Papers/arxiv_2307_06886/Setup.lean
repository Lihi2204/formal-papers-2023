module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arman Adibi, Aritra Mitra, Hamed Hassani,
   "Min-Max Optimization under Delays", arXiv:2307.06886 (v3), https://arxiv.org/abs/2307.06886.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Minimax.StrongSaddle
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.Convex.Strong

/-!
# Problem Setting, Standing Assumptions, and Delayed Extra-Gradient Divergence

Formalizes Section II (*Problem Setting*, `MainV2.tex` lines 116–223) of Adibi, Mitra, and
Hassani, *Min-Max Optimization under Delays* (`arXiv:2307.06886v3`):

1. **Canonical Euclidean spaces and saddle-point problem (`Eq. (1)`, `Eq. (2)`)**:
   `Euclid n := EuclideanSpace ℝ (Fin n)` and `JointEuclid m n := WithLp 2 (Euclid m × Euclid n)`,
   together with Mathlib's `_root_.IsSaddlePointOn`, the primal–dual duality gap
   (`dualityGapOn`), partial Fréchet gradients (`HasPartialGradsOn`, `HasPartialGrads`), and
   convex–concavity (`IsConvexConcaveOn`, `IsConvexConcave`).
2. **Standing smoothness, bounded-gradient, and strong-convexity assumptions**:
   - `SatisfiesAssumption1On` / `SatisfiesAssumption1` (`Assumption 1`): `1 < G` with
     `‖∇_x f(x, y)‖ ≤ G` and `‖∇_y f(x, y)‖ ≤ G`.
   - `SatisfiesAssumption2On` / `SatisfiesAssumption2` (`Assumption 2`): `1 < L` with joint
     argument-wise `L`-Lipschitz partial gradients (`≤ L * (‖x₁ - x₂‖ + ‖y₁ - y₂‖)`).
   - `SatisfiesAssumption3` (`Assumption 3`): `0 < μ` with `μ`-strong convexity in `x` and
     `μ`-strong concavity in `y`, together with its first-order quadratic characterization
     (`satisfiesAssumption3_iff_firstOrder_quad`).
   - `HasDiamBoundOn`: diameter bound `‖x₁ - x₂‖ ≤ D`, `‖y₁ - y₂‖ ≤ D` on bounded domains.
3. **Time-varying delay model (`Section II`, `Section III`)**:
   `IsBoundedDelaySeq` (`0 ≤ τ k ≤ τ_max` for `k ≥ 1`, with `1 ≤ τ_max`) and integer-indexed
   iterate sequences with constant pre-initial state (`t ≤ 1`).
4. **Empirical/analytical divergence of Extra-Gradient under unit delay (`Section II-A`,
   `Eq. (3)–(5)`, Figure 1)**:
   For `f(x, y) = ⟪x, y⟫_ℝ` with step size `α = 1 / 5` (`0.2`):
   - Delay-free Extra-Gradient converges geometrically to `(0, 0)` at rate
     `(601 / 625) ^ (k - 1)` (`unconstrainedEGIter_bilinear_step_norm_sq`,
     `tendsto_unconstrainedEGIter_bilinear_zero`).
   - One-step delayed Extra-Gradient (`τ_k = τ̂_k = 1`) from `(x₁, y₁) = (-1, -1)` diverges
     exponentially (`unitDelayEGIter_bilinear_norm_ge`,
     `tendsto_unitDelayEGIter_bilinear_atTop`).
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace Papers.arxiv_2307_06886

/-! ### 1. Euclidean Carriers and Saddle-Point Formulation -/

/-- Standard `n`-dimensional Euclidean space `ℝ^n`. -/
abbrev Euclid (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Joint `L²`-product Euclidean space `ℝ^m × ℝ^n` corresponding to `z = [x; y] ∈ ℝ^{m+n}`. -/
abbrev JointEuclid (m n : ℕ) := WithLp 2 (Euclid m × Euclid n)

/-- Pack primal and dual vectors `(x, y)` into `JointEuclid m n`. -/
def mkJoint {m n : ℕ} (x : Euclid m) (y : Euclid n) : JointEuclid m n :=
  WithLp.toLp 2 (x, y)

/-- Extract the primal `x`-component of `z : JointEuclid m n`. -/
def jointX {m n : ℕ} (z : JointEuclid m n) : Euclid m :=
  (WithLp.ofLp z).1

/-- Extract the dual `y`-component of `z : JointEuclid m n`. -/
def jointY {m n : ℕ} (z : JointEuclid m n) : Euclid n :=
  (WithLp.ofLp z).2

@[simp, grind =]
theorem jointX_mkJoint {m n : ℕ} (x : Euclid m) (y : Euclid n) :
    jointX (mkJoint x y) = x := rfl

@[simp, grind =]
theorem jointY_mkJoint {m n : ℕ} (x : Euclid m) (y : Euclid n) :
    jointY (mkJoint x y) = y := rfl

@[simp, grind =]
theorem mkJoint_jointX_jointY {m n : ℕ} (z : JointEuclid m n) :
    mkJoint (jointX z) (jointY z) = z := rfl

theorem norm_mkJoint_sq {m n : ℕ} (x : Euclid m) (y : Euclid n) :
    ‖mkJoint x y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  rw [mkJoint, WithLp.prod_norm_sq_eq_of_L2]
  rfl

theorem norm_joint_sq {m n : ℕ} (z : JointEuclid m n) :
    ‖z‖ ^ 2 = ‖jointX z‖ ^ 2 + ‖jointY z‖ ^ 2 :=
  norm_mkJoint_sq (jointX z) (jointY z)

theorem inner_mkJoint {m n : ℕ} (x₁ x₂ : Euclid m) (y₁ y₂ : Euclid n) :
    ⟪mkJoint x₁ y₁, mkJoint x₂ y₂⟫_ℝ = ⟪x₁, x₂⟫_ℝ + ⟪y₁, y₂⟫_ℝ := by
  rw [mkJoint, mkJoint, WithLp.prod_inner_apply]

/-- Primal–dual duality gap `max_{y ∈ Y_set} f(x, y) - min_{x ∈ X_set} f(x, y)`. -/
abbrev dualityGapOn {m n : ℕ} (f : Euclid m → Euclid n → ℝ)
    (X_set : Set (Euclid m)) (Y_set : Set (Euclid n))
    (x : Euclid m) (y : Euclid n) : ℝ :=
  Optimization.dualityGapOn f X_set Y_set x y

/-- Joint saddle gradient operator `Φ(z) = [∇_x f(x, y); -∇_y f(x, y)]` (`Eq. (16)`). -/
abbrev saddleOp {m n : ℕ}
    (gx : Euclid m → Euclid n → Euclid m) (gy : Euclid m → Euclid n → Euclid n)
    (z : JointEuclid m n) : JointEuclid m n :=
  Optimization.saddleGradOp gx gy z

/-- Partial Fréchet gradients `∇_x f(x, y)` and `∇_y f(x, y)` on `X_set × Y_set`. -/
def HasPartialGradsOn {m n : ℕ} (f : Euclid m → Euclid n → ℝ)
    (X_set : Set (Euclid m)) (Y_set : Set (Euclid n))
    (gx : Euclid m → Euclid n → Euclid m) (gy : Euclid m → Euclid n → Euclid n) : Prop :=
  (∀ x ∈ X_set, ∀ y ∈ Y_set, HasFDerivAt (fun x' ↦ f x' y) (innerSL ℝ (gx x y)) x) ∧
    (∀ x ∈ X_set, ∀ y ∈ Y_set, HasFDerivAt (fun y' ↦ f x y') (innerSL ℝ (gy x y)) y)

/-- Global partial Fréchet gradients on `ℝ^m × ℝ^n`. -/
def HasPartialGrads {m n : ℕ} (f : Euclid m → Euclid n → ℝ)
    (gx : Euclid m → Euclid n → Euclid m) (gy : Euclid m → Euclid n → Euclid n) : Prop :=
  HasPartialGradsOn f Set.univ Set.univ gx gy

theorem hasPartialGrads_iff {m n : ℕ} {f : Euclid m → Euclid n → ℝ}
    {gx : Euclid m → Euclid n → Euclid m} {gy : Euclid m → Euclid n → Euclid n} :
    HasPartialGrads f gx gy ↔
      (∀ x y, HasFDerivAt (fun x' ↦ f x' y) (innerSL ℝ (gx x y)) x) ∧
        (∀ x y, HasFDerivAt (fun y' ↦ f x y') (innerSL ℝ (gy x y)) y) := by
  simp [HasPartialGrads, HasPartialGradsOn]

/-- Convex–concavity of `f` on `X_set × Y_set` (`Section II`). -/
def IsConvexConcaveOn {m n : ℕ} (f : Euclid m → Euclid n → ℝ)
    (X_set : Set (Euclid m)) (Y_set : Set (Euclid n)) : Prop :=
  (∀ y ∈ Y_set, ConvexOn ℝ X_set (fun x ↦ f x y)) ∧
    (∀ x ∈ X_set, ConcaveOn ℝ Y_set (fun y ↦ f x y))

/-- Global convex–concavity of `f` on `ℝ^m × ℝ^n`. -/
def IsConvexConcave {m n : ℕ} (f : Euclid m → Euclid n → ℝ) : Prop :=
  IsConvexConcaveOn f Set.univ Set.univ

theorem isConvexConcave_iff {m n : ℕ} {f : Euclid m → Euclid n → ℝ} :
    IsConvexConcave f ↔
      (∀ y, ConvexOn ℝ Set.univ (fun x ↦ f x y)) ∧
        (∀ x, ConcaveOn ℝ Set.univ (fun y ↦ f x y)) := by
  simp [IsConvexConcave, IsConvexConcaveOn]

/-! ### 2. Standing Assumptions (Assumptions 1–3) and Domain Diameter -/

/-- **Assumption 1 (`\label{ass:boundedgrad}`)**: there exists `G > 1` such that
`‖∇_x f(x, y)‖ ≤ G` and `‖∇_y f(x, y)‖ ≤ G` for all `(x, y) ∈ X_set × Y_set`. -/
def SatisfiesAssumption1On {m n : ℕ}
    (gx : Euclid m → Euclid n → Euclid m) (gy : Euclid m → Euclid n → Euclid n)
    (X_set : Set (Euclid m)) (Y_set : Set (Euclid n)) (G : ℝ) : Prop :=
  1 < G ∧ ∀ x ∈ X_set, ∀ y ∈ Y_set, ‖gx x y‖ ≤ G ∧ ‖gy x y‖ ≤ G

/-- Global **Assumption 1** on `ℝ^m × ℝ^n`. -/
def SatisfiesAssumption1 {m n : ℕ}
    (gx : Euclid m → Euclid n → Euclid m) (gy : Euclid m → Euclid n → Euclid n) (G : ℝ) : Prop :=
  SatisfiesAssumption1On gx gy Set.univ Set.univ G

theorem satisfiesAssumption1_iff {m n : ℕ}
    {gx : Euclid m → Euclid n → Euclid m} {gy : Euclid m → Euclid n → Euclid n} {G : ℝ} :
    SatisfiesAssumption1 gx gy G ↔ 1 < G ∧ ∀ x y, ‖gx x y‖ ≤ G ∧ ‖gy x y‖ ≤ G := by
  simp [SatisfiesAssumption1, SatisfiesAssumption1On]

/-- **Assumption 2 (`\label{ass:smoothness}`)**: there exists `L > 1` such that both partial
gradients are `L`-Lipschitz in `(x, y)` with respect to `‖x₁ - x₂‖ + ‖y₁ - y₂‖`. -/
def SatisfiesAssumption2On {m n : ℕ}
    (gx : Euclid m → Euclid n → Euclid m) (gy : Euclid m → Euclid n → Euclid n)
    (X_set : Set (Euclid m)) (Y_set : Set (Euclid n)) (L : ℝ) : Prop :=
  1 < L ∧
    ∀ x₁ ∈ X_set, ∀ x₂ ∈ X_set, ∀ y₁ ∈ Y_set, ∀ y₂ ∈ Y_set,
      ‖gx x₁ y₁ - gx x₂ y₂‖ ≤ L * (‖x₁ - x₂‖ + ‖y₁ - y₂‖) ∧
      ‖gy x₁ y₁ - gy x₂ y₂‖ ≤ L * (‖x₁ - x₂‖ + ‖y₁ - y₂‖)

/-- Global **Assumption 2** on `ℝ^m × ℝ^n`. -/
def SatisfiesAssumption2 {m n : ℕ}
    (gx : Euclid m → Euclid n → Euclid m) (gy : Euclid m → Euclid n → Euclid n) (L : ℝ) : Prop :=
  SatisfiesAssumption2On gx gy Set.univ Set.univ L

theorem satisfiesAssumption2_iff {m n : ℕ}
    {gx : Euclid m → Euclid n → Euclid m} {gy : Euclid m → Euclid n → Euclid n} {L : ℝ} :
    SatisfiesAssumption2 gx gy L ↔
      1 < L ∧
        ∀ x₁ x₂ y₁ y₂,
          ‖gx x₁ y₁ - gx x₂ y₂‖ ≤ L * (‖x₁ - x₂‖ + ‖y₁ - y₂‖) ∧
          ‖gy x₁ y₁ - gy x₂ y₂‖ ≤ L * (‖x₁ - x₂‖ + ‖y₁ - y₂‖) := by
  simp [SatisfiesAssumption2, SatisfiesAssumption2On]

/-- Bridge from global `SatisfiesAssumption2` and `HasPartialGrads` to slice
`TauCeti.HasLipschitzGrad L` in `x` and negated `y`. -/
theorem SatisfiesAssumption2.hasLipschitzGrad_slices {m n : ℕ}
    {f : Euclid m → Euclid n → ℝ}
    {gx : Euclid m → Euclid n → Euclid m} {gy : Euclid m → Euclid n → Euclid n} {L : ℝ}
    (hgrad : HasPartialGrads f gx gy) (hL : SatisfiesAssumption2 gx gy L) :
    (∀ y, TauCeti.HasLipschitzGrad L (fun x ↦ f x y) (fun x ↦ gx x y)) ∧
      (∀ x, TauCeti.HasLipschitzGrad L (fun y ↦ -f x y) (fun y ↦ -gy x y)) := by
  rw [hasPartialGrads_iff] at hgrad
  rw [satisfiesAssumption2_iff] at hL
  have hL_nn : 0 ≤ L := by linarith
  refine ⟨fun y ↦ ⟨hL_nn, fun x ↦ hgrad.1 x y, fun x₁ x₂ ↦ ?_⟩,
    fun x ↦ ⟨hL_nn, fun y ↦ ?_, fun y₁ y₂ ↦ ?_⟩⟩
  · have h := (hL.2 x₁ x₂ y y).1
    simpa only [sub_self, norm_zero, add_zero] using h
  · refine (hgrad.2 x y).neg.congr_fderiv ?_
    ext v
    simp
  · have h := (hL.2 x x y₁ y₂).2
    simp only [sub_self, norm_zero, zero_add] at h
    simpa only [neg_sub_neg, norm_sub_rev] using h

/-- **Assumption 3 (`\label{ass:Sc-Sc}`)**: `0 < μ` and `f(x, y)` is `μ`-strongly convex in `x`
and `μ`-strongly concave in `y` on `ℝ^m × ℝ^n`. -/
def SatisfiesAssumption3 {m n : ℕ} (f : Euclid m → Euclid n → ℝ) (μ : ℝ) : Prop :=
  0 < μ ∧
    (∀ y, StrongConvexOn Set.univ μ (fun x ↦ f x y)) ∧
    (∀ x, StrongConcaveOn Set.univ μ (fun y ↦ f x y))

/-- First-order quadratic characterization of **Assumption 3** (`MainV2.tex` lines 629–630). -/
theorem satisfiesAssumption3_iff_firstOrder_quad {m n : ℕ}
    {f : Euclid m → Euclid n → ℝ}
    {gx : Euclid m → Euclid n → Euclid m} {gy : Euclid m → Euclid n → Euclid n} {μ : ℝ}
    (hgrad : HasPartialGrads f gx gy) :
    SatisfiesAssumption3 f μ ↔
      0 < μ ∧
        (∀ x₁ x₂ y, f x₁ y + ⟪gx x₁ y, x₂ - x₁⟫_ℝ + μ / 2 * ‖x₂ - x₁‖ ^ 2 ≤ f x₂ y) ∧
        (∀ x y₁ y₂, f x y₂ ≤ f x y₁ + ⟪gy x y₁, y₂ - y₁⟫_ℝ - μ / 2 * ‖y₂ - y₁‖ ^ 2) := by
  rw [hasPartialGrads_iff] at hgrad
  refine ⟨fun ⟨hμ, hcx, hcc⟩ ↦ ⟨hμ, fun x₁ x₂ y ↦ ?_, fun x y₁ y₂ ↦ ?_⟩,
    fun ⟨hμ, hcx, hcc⟩ ↦ ⟨hμ, fun y ↦ ?_, fun x ↦ ?_⟩⟩
  · have h := (hcx y).add_add_le_of_hasFDerivWithinAt
      (Set.mem_univ x₁) (Set.mem_univ x₂) (hgrad.1 x₁ y).hasFDerivWithinAt
    simpa only [innerSL_apply_apply] using h
  · have hneg : StrongConvexOn Set.univ μ (fun y' ↦ -f x y') := UniformConcaveOn.neg (hcc x)
    have h := hneg.add_add_le_of_hasFDerivWithinAt
      (Set.mem_univ y₁) (Set.mem_univ y₂) (hgrad.2 x y₁).neg.hasFDerivWithinAt
    simp only [neg_apply, innerSL_apply_apply] at h
    linarith
  · refine ⟨convex_univ, fun x₁ _ x₂ _ a b ha hb hab ↦ ?_⟩
    set xm : Euclid m := a • x₁ + b • x₂
    have h1 := hcx xm x₁ y
    have h2 := hcx xm x₂ y
    have hlin : a • (x₁ - xm) + b • (x₂ - xm) = 0 := by
      have hxm : (a + b) • xm = xm := by rw [hab, one_smul]
      calc a • (x₁ - xm) + b • (x₂ - xm)
          = (a • x₁ + b • x₂) - (a + b) • xm := by module
        _ = xm - xm := by rw [hxm]
        _ = 0 := sub_self xm
    have hx1 : x₁ - xm = b • (x₁ - x₂) := by
      calc x₁ - (a • x₁ + b • x₂)
          = (a + b) • x₁ - (a • x₁ + b • x₂) := by rw [hab, one_smul]
        _ = b • (x₁ - x₂) := by module
    have hx2 : x₂ - xm = (-a) • (x₁ - x₂) := by
      calc x₂ - (a • x₁ + b • x₂)
          = (a + b) • x₂ - (a • x₁ + b • x₂) := by rw [hab, one_smul]
        _ = (-a) • (x₁ - x₂) := by module
    have hquad : a * (μ / 2 * ‖x₁ - xm‖ ^ 2) + b * (μ / 2 * ‖x₂ - xm‖ ^ 2) =
        μ / 2 * (a * b * ‖x₁ - x₂‖ ^ 2) := by
      rw [hx1, hx2, norm_smul, norm_smul, Real.norm_of_nonneg hb,
        norm_neg, Real.norm_of_nonneg ha]
      have hab1 : a + b = 1 := hab
      calc a * (μ / 2 * (b * ‖x₁ - x₂‖) ^ 2) + b * (μ / 2 * (a * ‖x₁ - x₂‖) ^ 2)
          = μ / 2 * (a * b * (a + b) * ‖x₁ - x₂‖ ^ 2) := by ring
        _ = μ / 2 * (a * b * ‖x₁ - x₂‖ ^ 2) := by rw [hab1, mul_one]
    have hcomb := add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
    have hinner : a * ⟪gx xm y, x₁ - xm⟫_ℝ + b * ⟪gx xm y, x₂ - xm⟫_ℝ = 0 := by
      rw [← inner_smul_right, ← inner_smul_right, ← inner_add_right, hlin, inner_zero_right]
    simp only [smul_eq_mul] at hcomb ⊢
    have hsum_xm : a * f xm y + b * f xm y = f xm y := by rw [← add_mul, hab, one_mul]
    have hquad_comm :
        μ / 2 * (a * b * ‖x₁ - x₂‖ ^ 2) = a * b * (μ / 2 * ‖x₁ - x₂‖ ^ 2) := by ring
    linarith
  · refine ⟨convex_univ, fun y₁ _ y₂ _ a b ha hb hab ↦ ?_⟩
    set ym : Euclid n := a • y₁ + b • y₂
    have h1 := hcc x ym y₁
    have h2 := hcc x ym y₂
    have hlin : a • (y₁ - ym) + b • (y₂ - ym) = 0 := by
      have hym : (a + b) • ym = ym := by rw [hab, one_smul]
      calc a • (y₁ - ym) + b • (y₂ - ym)
          = (a • y₁ + b • y₂) - (a + b) • ym := by module
        _ = ym - ym := by rw [hym]
        _ = 0 := sub_self ym
    have hy1 : y₁ - ym = b • (y₁ - y₂) := by
      calc y₁ - (a • y₁ + b • y₂)
          = (a + b) • y₁ - (a • y₁ + b • y₂) := by rw [hab, one_smul]
        _ = b • (y₁ - y₂) := by module
    have hy2 : y₂ - ym = (-a) • (y₁ - y₂) := by
      calc y₂ - (a • y₁ + b • y₂)
          = (a + b) • y₂ - (a • y₁ + b • y₂) := by rw [hab, one_smul]
        _ = (-a) • (y₁ - y₂) := by module
    have hquad : a * (μ / 2 * ‖y₁ - ym‖ ^ 2) + b * (μ / 2 * ‖y₂ - ym‖ ^ 2) =
        μ / 2 * (a * b * ‖y₁ - y₂‖ ^ 2) := by
      rw [hy1, hy2, norm_smul, norm_smul, Real.norm_of_nonneg hb,
        norm_neg, Real.norm_of_nonneg ha]
      have hab1 : a + b = 1 := hab
      calc a * (μ / 2 * (b * ‖y₁ - y₂‖) ^ 2) + b * (μ / 2 * (a * ‖y₁ - y₂‖) ^ 2)
          = μ / 2 * (a * b * (a + b) * ‖y₁ - y₂‖ ^ 2) := by ring
        _ = μ / 2 * (a * b * ‖y₁ - y₂‖ ^ 2) := by rw [hab1, mul_one]
    have hcomb := add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
    have hinner : a * ⟪gy x ym, y₁ - ym⟫_ℝ + b * ⟪gy x ym, y₂ - ym⟫_ℝ = 0 := by
      rw [← inner_smul_right, ← inner_smul_right, ← inner_add_right, hlin, inner_zero_right]
    simp only [smul_eq_mul] at hcomb ⊢
    have hsum_ym : a * f x ym + b * f x ym = f x ym := by rw [← add_mul, hab, one_mul]
    have hquad_comm :
        μ / 2 * (a * b * ‖y₁ - y₂‖ ^ 2) = a * b * (μ / 2 * ‖y₁ - y₂‖ ^ 2) := by ring
    linarith

/-- Pairwise Euclidean diameter bound `D` on `X_set × Y_set` (`Section III`, `MainV2.tex` line
310). -/
def HasDiamBoundOn {m n : ℕ}
    (X_set : Set (Euclid m)) (Y_set : Set (Euclid n)) (D : ℝ) : Prop :=
  (∀ x₁ ∈ X_set, ∀ x₂ ∈ X_set, ‖x₁ - x₂‖ ≤ D) ∧
    (∀ y₁ ∈ Y_set, ∀ y₂ ∈ Y_set, ‖y₁ - y₂‖ ≤ D)

/-- Bounded sets with `max (Metric.diam X_set) (Metric.diam Y_set) ≤ D` satisfy
`HasDiamBoundOn X_set Y_set D`. -/
theorem hasDiamBoundOn_of_diam_le {m n : ℕ}
    {X_set : Set (Euclid m)} {Y_set : Set (Euclid n)} {D : ℝ}
    (hX_bdd : Bornology.IsBounded X_set) (hY_bdd : Bornology.IsBounded Y_set)
    (hD : max (Metric.diam X_set) (Metric.diam Y_set) ≤ D) :
    HasDiamBoundOn X_set Y_set D := by
  refine ⟨fun x₁ hx₁ x₂ hx₂ ↦ ?_, fun y₁ hy₁ y₂ hy₂ ↦ ?_⟩
  · exact (dist_eq_norm x₁ x₂ ▸ Metric.dist_le_diam_of_mem hX_bdd hx₁ hx₂).trans
      ((le_max_left _ _).trans hD)
  · exact (dist_eq_norm y₁ y₂ ▸ Metric.dist_le_diam_of_mem hY_bdd hy₁ hy₂).trans
      ((le_max_right _ _).trans hD)

/-! ### 3. Bounded-Delay Model and Integer-Indexed Telescoping Helper -/

/-- Uniformly bounded delay sequence (`Section II`, `MainV2.tex` line 152): `1 ≤ τ_max` and
`τ k ≤ τ_max` for all `k ≥ 1`. -/
def IsBoundedDelaySeq (τ : ℕ → ℕ) (τ_max : ℕ) : Prop :=
  1 ≤ τ_max ∧ ∀ k : ℕ, 1 ≤ k → τ k ≤ τ_max

/-- Triangle-inequality telescope for `ℤ`-indexed sequences over `Finset.Ico a b`. -/
theorem norm_sub_le_sum_Ico_step {E : Type*} [NormedAddCommGroup E]
    (u : ℤ → E) {a b : ℤ} (hab : a ≤ b) :
    ‖u b - u a‖ ≤ ∑ j ∈ Finset.Ico a b, ‖u (j + 1) - u j‖ := by
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, b = a + d := ⟨(b - a).toNat, by omega⟩
  induction d with
  | zero => simp
  | succ m ih =>
    have hsplit : Finset.Ico a (a + (m + 1 : ℕ)) =
        insert (a + m) (Finset.Ico a (a + m)) := by
      ext j
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    have hnotmem : a + m ∉ Finset.Ico a (a + m) := by
      simp only [Finset.mem_Ico]
      omega
    rw [hsplit, Finset.sum_insert hnotmem]
    have hcast : a + (m + 1 : ℕ) = (a + m) + 1 := by push_cast; ring
    rw [hcast]
    calc ‖u ((a + m) + 1) - u a‖
        ≤ ‖u ((a + m) + 1) - u (a + m)‖ + ‖u (a + m) - u a‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ ‖u ((a + m) + 1) - u (a + m)‖ + ∑ j ∈ Finset.Ico a (a + m), ‖u (j + 1) - u j‖ :=
          add_le_add_right (ih (by omega)) _

/-! ### 4. Section II-A: Convergence vs. Unit-Delay Divergence of Extra-Gradient -/

/-- State `((x_{k+1}, y_{k+1}), (x̂_k, ŷ_k))` of unconstrained Extra-Gradient (`Eq. (3)–(4)`)
with constant delay `d : ℕ` (`k = 0` gives `((x₁, y₁), (x₁, y₁))`). -/
def unconstrainedEGState {m n : ℕ}
    (gx : Euclid m → Euclid n → Euclid m) (gy : Euclid m → Euclid n → Euclid n)
    (α : ℝ) (d : ℕ) (x₁ : Euclid m) (y₁ : Euclid n) :
    ℕ → (Euclid m × Euclid n) × (Euclid m × Euclid n)
  | 0 => ((x₁, y₁), (x₁, y₁))
  | k + 1 =>
    let xk := (unconstrainedEGState gx gy α d x₁ y₁ k).1.1
    let yk := (unconstrainedEGState gx gy α d x₁ y₁ k).1.2
    let s1 := unconstrainedEGState gx gy α d x₁ y₁ (((k + 1) - d) - 1)
    let xhk := xk - α • gx s1.1.1 s1.1.2
    let yhk := yk + α • gy s1.1.1 s1.1.2
    let xh_del := if d = 0 then xhk else (unconstrainedEGState gx gy α d x₁ y₁ ((k + 1) - d)).2.1
    let yh_del := if d = 0 then yhk else (unconstrainedEGState gx gy α d x₁ y₁ ((k + 1) - d)).2.2
    let xnext := xk - α • gx xh_del yh_del
    let ynext := yk + α • gy xh_del yh_del
    ((xnext, ynext), (xhk, yhk))
termination_by k => k

/-- Primal-dual iterate `(x_k, y_k)` of `unconstrainedEGState` (`k ≥ 1`, with `k = 0` returning
the pre-initial state `(x₁, y₁)`). -/
def unconstrainedEGIter {m n : ℕ}
    (gx : Euclid m → Euclid n → Euclid m) (gy : Euclid m → Euclid n → Euclid n)
    (α : ℝ) (d : ℕ) (x₁ : Euclid m) (y₁ : Euclid n) (k : ℕ) : Euclid m × Euclid n :=
  (unconstrainedEGState gx gy α d x₁ y₁ (k - 1)).1

/-- Bilinear minimax objective `f(x, y) = ⟪x, y⟫_ℝ` (`Eq. (5)` in `MainV2.tex` line 187). -/
def bilinearObj {m : ℕ} (x y : Euclid m) : ℝ :=
  ⟪x, y⟫_ℝ

/-- `bilinearObj` has partial gradients `∇_x f(x, y) = y` and `∇_y f(x, y) = x`, is
convex–concave, and has `(0, 0)` as an unconstrained saddle point. -/
theorem bilinearObj_properties {m : ℕ} :
    HasPartialGrads (bilinearObj (m := m)) (fun _ y ↦ y) (fun x _ ↦ x) ∧
      IsConvexConcave (bilinearObj (m := m)) ∧
      _root_.IsSaddlePointOn Set.univ Set.univ (bilinearObj (m := m)) 0 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [hasPartialGrads_iff]
    refine ⟨fun x y ↦ ?_, fun x y ↦ ?_⟩
    · have h := (innerSL ℝ y).hasFDerivAt (x := x)
      refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x' ↦ ?_)
      simp [bilinearObj, real_inner_comm]
    · exact (innerSL ℝ x).hasFDerivAt (x := y)
  · rw [isConvexConcave_iff]
    refine ⟨fun y ↦ ?_, fun x ↦ ?_⟩
    · refine ⟨convex_univ, fun x₁ _ x₂ _ a b _ _ hab ↦ ?_⟩
      simp only [bilinearObj, inner_add_left, inner_smul_left, RCLike.conj_to_real, smul_eq_mul]
      exact le_rfl
    · refine ⟨convex_univ, fun y₁ _ y₂ _ a b _ _ hab ↦ ?_⟩
      simp only [bilinearObj, inner_add_right, inner_smul_right, smul_eq_mul]
      exact le_rfl
  · intro x _ y _
    simp [bilinearObj]

/-- **Delay-free `EG` convergence on `f(x, y) = ⟪x, y⟫_ℝ` (`Section II-A`, Figure 1 caption)**:
for `d = 0`, `‖x_{k+1}‖^2 + ‖y_{k+1}‖^2 = (1 - α^2 + α^4) * (‖x_k‖^2 + ‖y_k‖^2)` for all `k ≥ 1`. -/
theorem unconstrainedEGIter_bilinear_step_norm_sq {m : ℕ} (α : ℝ)
    (x₁ y₁ : Euclid m) (k : ℕ) (hk : 1 ≤ k) :
    ‖(unconstrainedEGIter (fun _ y ↦ y) (fun x _ ↦ x) α 0 x₁ y₁ (k + 1)).1‖ ^ 2 +
      ‖(unconstrainedEGIter (fun _ y ↦ y) (fun x _ ↦ x) α 0 x₁ y₁ (k + 1)).2‖ ^ 2 =
      (1 - α ^ 2 + α ^ 4) *
        (‖(unconstrainedEGIter (fun _ y ↦ y) (fun x _ ↦ x) α 0 x₁ y₁ k).1‖ ^ 2 +
          ‖(unconstrainedEGIter (fun _ y ↦ y) (fun x _ ↦ x) α 0 x₁ y₁ k).2‖ ^ 2) := by
  obtain ⟨r, rfl⟩ : ∃ r : ℕ, k = r + 1 := ⟨k - 1, by omega⟩
  have hstep :
      unconstrainedEGIter (fun _ y ↦ y) (fun x _ ↦ x) α 0 x₁ y₁ (r + 1 + 1) =
        ((1 - α ^ 2) • (unconstrainedEGIter (fun _ y ↦ y) (fun x _ ↦ x) α 0 x₁ y₁ (r + 1)).1 -
            α • (unconstrainedEGIter (fun _ y ↦ y) (fun x _ ↦ x) α 0 x₁ y₁ (r + 1)).2,
          α • (unconstrainedEGIter (fun _ y ↦ y) (fun x _ ↦ x) α 0 x₁ y₁ (r + 1)).1 +
            (1 - α ^ 2) •
              (unconstrainedEGIter (fun _ y ↦ y) (fun x _ ↦ x) α 0 x₁ y₁ (r + 1)).2) := by
    have hk1 : r + 1 + 1 - 1 = r + 1 := by omega
    have hk0 : r + 1 - 1 = r := by omega
    have hsub1 : r + 1 - 0 - 1 = r := by omega
    simp only [unconstrainedEGIter, hk1, hk0]
    rw [unconstrainedEGState]
    simp only [hsub1, ↓reduceIte]
    apply Prod.ext <;> dsimp only <;> module
  set xk := (unconstrainedEGIter (fun _ y ↦ y) (fun x _ ↦ x) α 0 x₁ y₁ (r + 1)).1
  set yk := (unconstrainedEGIter (fun _ y ↦ y) (fun x _ ↦ x) α 0 x₁ y₁ (r + 1)).2
  rw [hstep]
  have hx_sq : ‖(1 - α ^ 2) • xk - α • yk‖ ^ 2 =
      (1 - α ^ 2) ^ 2 * ‖xk‖ ^ 2 - 2 * ((1 - α ^ 2) * α) * ⟪xk, yk⟫_ℝ + α ^ 2 * ‖yk‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_pow, mul_pow, sq_abs, sq_abs, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    ring
  have hy_sq : ‖α • xk + (1 - α ^ 2) • yk‖ ^ 2 =
      α ^ 2 * ‖xk‖ ^ 2 + 2 * (α * (1 - α ^ 2)) * ⟪xk, yk⟫_ℝ + (1 - α ^ 2) ^ 2 * ‖yk‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_pow, mul_pow, sq_abs, sq_abs, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    ring
  linarith

/-- For `α = 1 / 5` (`0.2`, Figure 1), delay-free `EG` on `bilinearObj` converges exponentially
to `(0, 0)`. -/
theorem tendsto_unconstrainedEGIter_bilinear_zero {m : ℕ} (x₁ y₁ : Euclid m) :
    Tendsto
      (fun k : ℕ ↦
        ‖unconstrainedEGIter (fun _ y ↦ y) (fun x _ ↦ x) (1 / 5 : ℝ) 0 x₁ y₁ (k + 1)‖)
      atTop (𝓝 0) := by
  let sqNorm : ℕ → ℝ := fun k ↦
    ‖(unconstrainedEGIter (fun _ y ↦ y) (fun x _ ↦ x) (1 / 5 : ℝ) 0 x₁ y₁ (k + 1)).1‖ ^ 2 +
      ‖(unconstrainedEGIter (fun _ y ↦ y) (fun x _ ↦ x) (1 / 5 : ℝ) 0 x₁ y₁ (k + 1)).2‖ ^ 2
  have hgeom : ∀ k : ℕ, sqNorm k = (601 / 625 : ℝ) ^ k * (‖x₁‖ ^ 2 + ‖y₁‖ ^ 2) := by
    intro k
    induction k with
    | zero =>
      simp [sqNorm, unconstrainedEGIter, unconstrainedEGState]
    | succ r ih =>
      have hstep := unconstrainedEGIter_bilinear_step_norm_sq (1 / 5 : ℝ) x₁ y₁ (r + 1)
        (Nat.le_add_left 1 r)
      have hcoeff : (1 : ℝ) - (1 / 5 : ℝ) ^ 2 + (1 / 5 : ℝ) ^ 4 = 601 / 625 := by norm_num
      change sqNorm (r + 1) = _
      have heq : sqNorm (r + 1) = (601 / 625 : ℝ) * sqNorm r := by
        dsimp only [sqNorm]
        rw [hstep, hcoeff]
      rw [heq, ih, pow_succ']
      ring
  have hlim_sq : Tendsto sqNorm atTop (𝓝 0) := by
    have hpow := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 601 / 625)
      (by norm_num : (601 / 625 : ℝ) < 1)).mul_const (‖x₁‖ ^ 2 + ‖y₁‖ ^ 2)
    have hfun : (fun k : ℕ ↦ (601 / 625 : ℝ) ^ k * (‖x₁‖ ^ 2 + ‖y₁‖ ^ 2)) = sqNorm :=
      funext fun k ↦ (hgeom k).symm
    rw [zero_mul, hfun] at hpow
    exact hpow
  have hbound : ∀ k : ℕ,
      ‖unconstrainedEGIter (fun _ y ↦ y) (fun x _ ↦ x) (1 / 5 : ℝ) 0 x₁ y₁ (k + 1)‖ ^ 2 ≤
        sqNorm k := by
    intro k
    dsimp only [sqNorm]
    rw [Prod.norm_def]
    have hmax :
        max ‖(unconstrainedEGIter (fun _ y ↦ y) (fun x _ ↦ x) (1 / 5 : ℝ) 0 x₁ y₁ (k + 1)).1‖
            ‖(unconstrainedEGIter (fun _ y ↦ y) (fun x _ ↦ x) (1 / 5 : ℝ) 0 x₁ y₁ (k + 1)).2‖ ^ 2 ≤
          ‖(unconstrainedEGIter (fun _ y ↦ y) (fun x _ ↦ x) (1 / 5 : ℝ) 0 x₁ y₁ (k + 1)).1‖ ^ 2 +
            ‖(unconstrainedEGIter (fun _ y ↦ y) (fun x _ ↦ x)
              (1 / 5 : ℝ) 0 x₁ y₁ (k + 1)).2‖ ^ 2 := by
      rcases le_total
        ‖(unconstrainedEGIter (fun _ y ↦ y) (fun x _ ↦ x) (1 / 5 : ℝ) 0 x₁ y₁ (k + 1)).1‖
        ‖(unconstrainedEGIter (fun _ y ↦ y) (fun x _ ↦ x) (1 / 5 : ℝ) 0 x₁ y₁ (k + 1)).2‖ with h | h
      · rw [max_eq_right h]; linarith [sq_nonneg
          ‖(unconstrainedEGIter (fun _ y ↦ y) (fun x _ ↦ x) (1 / 5 : ℝ) 0 x₁ y₁ (k + 1)).1‖]
      · rw [max_eq_left h]; linarith [sq_nonneg
          ‖(unconstrainedEGIter (fun _ y ↦ y) (fun x _ ↦ x) (1 / 5 : ℝ) 0 x₁ y₁ (k + 1)).2‖]
    exact hmax
  have hlim_norm_sq : Tendsto
      (fun k : ℕ ↦
        ‖unconstrainedEGIter (fun _ y ↦ y) (fun x _ ↦ x) (1 / 5 : ℝ) 0 x₁ y₁ (k + 1)‖ ^ 2)
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_sq
      (fun _ ↦ sq_nonneg _) hbound
  have hsqrt := hlim_norm_sq.sqrt
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt

private lemma single_zero_apply (a : ℝ) :
    (EuclideanSpace.single (0 : Fin 1) a : Euclid 1) 0 = a := by
  change (Pi.single (0 : Fin 1) a : Fin 1 → ℝ) (0 : Fin 1) = a
  exact Pi.single_eq_same (M := fun _ : Fin 1 ↦ ℝ) (0 : Fin 1) a

private noncomputable def unitDelayEGComplex (k : ℕ) : ℂ :=
  let v1 : Euclid 1 := EuclideanSpace.single (0 : Fin 1) (-1 : ℝ)
  let p := unconstrainedEGIter (fun _ y ↦ y) (fun x _ ↦ x) (1 / 5 : ℝ) 1 v1 v1 k
  ⟨p.1 0, p.2 0⟩

private lemma unitDelayEGComplex_zero : unitDelayEGComplex 0 = ⟨-1, -1⟩ := by
  apply Complex.ext
  · simp only [unitDelayEGComplex, unconstrainedEGIter, Nat.zero_sub, unconstrainedEGState]
    exact single_zero_apply (-1)
  · simp only [unitDelayEGComplex, unconstrainedEGIter, Nat.zero_sub, unconstrainedEGState]
    exact single_zero_apply (-1)

private lemma unitDelayEGComplex_one : unitDelayEGComplex 1 = ⟨-1, -1⟩ := by
  apply Complex.ext
  · simp only [unitDelayEGComplex, unconstrainedEGIter, Nat.sub_self, unconstrainedEGState]
    exact single_zero_apply (-1)
  · simp only [unitDelayEGComplex, unconstrainedEGIter, Nat.sub_self, unconstrainedEGState]
    exact single_zero_apply (-1)

private lemma unitDelayEGComplex_two : unitDelayEGComplex 2 = ⟨-4 / 5, -6 / 5⟩ := by
  apply Complex.ext
  · dsimp only [unitDelayEGComplex, unconstrainedEGIter]
    rw [unconstrainedEGState]
    simp only [one_ne_zero, ↓reduceIte]
    rw [unconstrainedEGState]
    simp only [PiLp.sub_apply, PiLp.smul_apply, single_zero_apply, smul_eq_mul]
    norm_num
  · dsimp only [unitDelayEGComplex, unconstrainedEGIter]
    rw [unconstrainedEGState]
    simp only [one_ne_zero, ↓reduceIte]
    rw [unconstrainedEGState]
    simp only [PiLp.add_apply, PiLp.smul_apply, single_zero_apply, smul_eq_mul]
    norm_num

private lemma unitDelayEGComplex_rec (k : ℕ) :
    unitDelayEGComplex (k + 3) =
      unitDelayEGComplex (k + 2) + (Complex.I / 5) * unitDelayEGComplex (k + 1) -
        (1 / 25 : ℂ) * unitDelayEGComplex k := by
  let v1 : Euclid 1 := EuclideanSpace.single (0 : Fin 1) (-1 : ℝ)
  have hx : (unconstrainedEGIter (fun _ y ↦ y) (fun x _ ↦ x) (1 / 5 : ℝ) 1 v1 v1 (k + 3)).1 0 =
      (unconstrainedEGIter (fun _ y ↦ y) (fun x _ ↦ x) (1 / 5 : ℝ) 1 v1 v1 (k + 2)).1 0 -
      (1 / 5 : ℝ) *
        (unconstrainedEGIter (fun _ y ↦ y) (fun x _ ↦ x) (1 / 5 : ℝ) 1 v1 v1 (k + 1)).2 0 -
      (1 / 25 : ℝ) *
        (unconstrainedEGIter (fun _ y ↦ y) (fun x _ ↦ x) (1 / 5 : ℝ) 1 v1 v1 k).1 0 := by
    have hk3 : k + 3 - 1 = (k + 1) + 1 := by omega
    have hk2 : k + 2 - 1 = k + 1 := by omega
    have hk1 : k + 1 - 1 = k := by omega
    have hsub1 : (k + 1) + 1 - 1 = k + 1 := by omega
    have hsub2 : k + 1 - 1 - 1 = k - 1 := by omega
    simp only [unconstrainedEGIter, hk3, hk2, hk1]
    rw [unconstrainedEGState]
    simp only [hsub1, one_ne_zero, ↓reduceIte]
    rw [unconstrainedEGState]
    simp only [hsub2, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hy : (unconstrainedEGIter (fun _ y ↦ y) (fun x _ ↦ x) (1 / 5 : ℝ) 1 v1 v1 (k + 3)).2 0 =
      (unconstrainedEGIter (fun _ y ↦ y) (fun x _ ↦ x) (1 / 5 : ℝ) 1 v1 v1 (k + 2)).2 0 +
      (1 / 5 : ℝ) *
        (unconstrainedEGIter (fun _ y ↦ y) (fun x _ ↦ x) (1 / 5 : ℝ) 1 v1 v1 (k + 1)).1 0 -
      (1 / 25 : ℝ) *
        (unconstrainedEGIter (fun _ y ↦ y) (fun x _ ↦ x) (1 / 5 : ℝ) 1 v1 v1 k).2 0 := by
    have hk3 : k + 3 - 1 = (k + 1) + 1 := by omega
    have hk2 : k + 2 - 1 = k + 1 := by omega
    have hk1 : k + 1 - 1 = k := by omega
    have hsub1 : (k + 1) + 1 - 1 = k + 1 := by omega
    have hsub2 : k + 1 - 1 - 1 = k - 1 := by omega
    simp only [unconstrainedEGIter, hk3, hk2, hk1]
    rw [unconstrainedEGState]
    simp only [hsub1, one_ne_zero, ↓reduceIte]
    rw [unconstrainedEGState]
    simp only [hsub2, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  apply Complex.ext
  · dsimp only [unitDelayEGComplex]
    norm_num [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.div_re, Complex.div_im,
      Complex.normSq]
    linarith
  · dsimp only [unitDelayEGComplex]
    norm_num [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.div_re, Complex.div_im,
      Complex.normSq]
    linarith

private noncomputable def unitDelayEGMode (k : ℕ) : ℂ :=
  unitDelayEGComplex (k + 2) + ((26 / 125 : ℂ) * Complex.I) * unitDelayEGComplex (k + 1) +
    ((-27 / 625 : ℂ) + (1 / 125 : ℂ) * Complex.I) * unitDelayEGComplex k

private lemma unitDelayEGMode_step (k : ℕ) :
    unitDelayEGMode (k + 1) =
      (1 + (26 / 125 : ℂ) * Complex.I) * unitDelayEGMode k +
        (1 / 15625 : ℂ) * unitDelayEGComplex (k + 1) +
        ((380 / 78125 : ℂ) + (77 / 78125 : ℂ) * Complex.I) * unitDelayEGComplex k := by
  have hrec := unitDelayEGComplex_rec k
  apply Complex.ext
  · dsimp only [unitDelayEGMode]
    rw [hrec]
    norm_num [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.neg_im,
      Complex.div_re, Complex.div_im, Complex.normSq]
    ring
  · dsimp only [unitDelayEGMode]
    rw [hrec]
    norm_num [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.neg_re,
      Complex.neg_im, Complex.div_re, Complex.div_im, Complex.normSq]
    ring

private lemma norm_unitDelayEGMode_zero : (858 / 625 : ℝ) ≤ ‖unitDelayEGMode 0‖ := by
  have him : (unitDelayEGMode 0).im = -858 / 625 := by
    simp only [unitDelayEGMode, Nat.zero_add, unitDelayEGComplex_two, unitDelayEGComplex_one,
      unitDelayEGComplex_zero, Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.div_ofNat_re,
      Complex.div_ofNat_im, Complex.neg_im, Complex.I_re, Complex.I_im]
    norm_num
  have habs : (858 / 625 : ℝ) ≤ |(unitDelayEGMode 0).im| := by
    rw [him]
    norm_num
  exact habs.trans (Complex.abs_im_le_norm _)

private lemma norm_unitDelayEGComplex_init :
    ‖unitDelayEGComplex 0‖ ≤ (5 / 3 : ℝ) * ‖unitDelayEGMode 0‖ ∧
      ‖unitDelayEGComplex 1‖ ≤ (5 / 3 : ℝ) * ‖unitDelayEGMode 0‖ ∧
      ‖unitDelayEGComplex 2‖ ≤ (5 / 3 : ℝ) * ‖unitDelayEGMode 0‖ := by
  have hm := norm_unitDelayEGMode_zero
  have h0 : ‖unitDelayEGComplex 0‖ ^ 2 ≤ ((5 / 3 : ℝ) * (858 / 625)) ^ 2 := by
    rw [unitDelayEGComplex_zero, ← Complex.normSq_eq_norm_sq, Complex.normSq_mk]
    norm_num
  have h1 : ‖unitDelayEGComplex 1‖ ^ 2 ≤ ((5 / 3 : ℝ) * (858 / 625)) ^ 2 := by
    rw [unitDelayEGComplex_one, ← Complex.normSq_eq_norm_sq, Complex.normSq_mk]
    norm_num
  have h2 : ‖unitDelayEGComplex 2‖ ^ 2 ≤ ((5 / 3 : ℝ) * (858 / 625)) ^ 2 := by
    rw [unitDelayEGComplex_two, ← Complex.normSq_eq_norm_sq, Complex.normSq_mk]
    norm_num
  refine ⟨?_, ?_, ?_⟩
  · exact (le_of_sq_le_sq h0 (by positivity)).trans (by linarith)
  · exact (le_of_sq_le_sq h1 (by positivity)).trans (by linarith)
  · exact (le_of_sq_le_sq h2 (by positivity)).trans (by linarith)

/-- **Unit-delay `EG` divergence on `f(x, y) = ⟪x, y⟫_ℝ` (`Section II-A`, Figure 1)**:
with unit delay `d = 1` and step size `α = 1 / 5` (`0.2`) from `(x₁, y₁) = (-1, -1)` on `ℝ × ℝ`,
the iterate norm grows exponentially (`≥ (1 / 4) * (151 / 150) ^ (k - 2) * (858 / 625)`) and
diverges to `+∞`. -/
theorem unitDelayEGIter_bilinear_norm_ge (k : ℕ) (hk : 2 ≤ k) :
    let v1 : Euclid 1 := EuclideanSpace.single (0 : Fin 1) (-1 : ℝ)
    (1 / 4 : ℝ) * (151 / 150 : ℝ) ^ (k - 2) * (858 / 625) ≤
      ‖unconstrainedEGIter (fun _ y ↦ y) (fun x _ ↦ x) (1 / 5 : ℝ) 1 v1 v1 k‖ := by
  have hlam : (3191 / 3125 : ℝ) ≤ ‖(1 : ℂ) + (26 / 125 : ℂ) * Complex.I‖ := by
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.div_ofNat_re,
      Complex.I_re, mul_zero, Complex.div_ofNat_im, Complex.I_im, mul_one, add_zero,
      Complex.add_im, Complex.one_im, Complex.mul_im, zero_add]
    norm_num
  have he1 : ‖(1 / 15625 : ℂ)‖ ≤ 1 / 15625 := by
    have heq : (1 / 15625 : ℂ) = ((1 / 15625 : ℝ) : ℂ) := by norm_num
    rw [heq, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  have he2 : ‖(380 / 78125 : ℂ) + (77 / 78125 : ℂ) * Complex.I‖ ≤ 16 / 3125 := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.div_ofNat_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.div_ofNat_im, Complex.I_im, mul_one, add_zero, Complex.add_im, Complex.mul_im]
    norm_num
  have ha : ‖(26 / 125 : ℂ) * Complex.I‖ ≤ 26 / 125 := by
    rw [norm_mul, Complex.norm_I, mul_one]
    have heq : (26 / 125 : ℂ) = ((26 / 125 : ℝ) : ℂ) := by norm_num
    rw [heq, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  have hb : ‖(-27 / 625 : ℂ) + (1 / 125 : ℂ) * Complex.I‖ ≤ 28 / 625 := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.neg_re, Complex.div_ofNat_re, Complex.mul_re, Complex.I_re,
      mul_zero, Complex.div_ofNat_im, Complex.I_im, mul_one, add_zero, Complex.add_im,
      Complex.neg_im, Complex.mul_im]
    norm_num
  have hind : ∀ n : ℕ,
      (151 / 150 : ℝ) ^ n * (858 / 625) ≤ ‖unitDelayEGMode n‖ ∧
        (∀ m ≤ n, ‖unitDelayEGMode m‖ ≤ ‖unitDelayEGMode n‖) ∧
        ‖unitDelayEGComplex (n + 2)‖ ≤ (5 / 3 : ℝ) * ‖unitDelayEGMode n‖ := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      cases n with
      | zero =>
        refine ⟨?_, ?_, norm_unitDelayEGComplex_init.2.2⟩
        · simpa only [pow_zero, one_mul] using norm_unitDelayEGMode_zero
        · intro m hm
          obtain rfl : m = 0 := by omega
          exact le_rfl
      | succ r =>
        obtain ⟨ih_grow, ih_mono, ih_w2⟩ := ih r (Nat.lt_succ_self r)
        have hmode_nn : 0 ≤ ‖unitDelayEGMode r‖ := norm_nonneg _
        have hw_r1 : ‖unitDelayEGComplex (r + 1)‖ ≤ (5 / 3 : ℝ) * ‖unitDelayEGMode r‖ := by
          cases r with
          | zero => exact norm_unitDelayEGComplex_init.2.1
          | succ s =>
            exact (ih s (by omega)).2.2.trans
              (mul_le_mul_of_nonneg_left (ih_mono s (Nat.le_succ s)) (by norm_num))
        have hw_r0 : ‖unitDelayEGComplex r‖ ≤ (5 / 3 : ℝ) * ‖unitDelayEGMode r‖ := by
          cases r with
          | zero => exact norm_unitDelayEGComplex_init.1
          | succ s =>
            cases s with
            | zero =>
              exact norm_unitDelayEGComplex_init.2.1.trans
                (mul_le_mul_of_nonneg_left (ih_mono 0 (by omega)) (by norm_num))
            | succ t =>
              exact (ih t (by omega)).2.2.trans
                (mul_le_mul_of_nonneg_left (ih_mono t (by omega)) (by norm_num))
        have hstep_eq := unitDelayEGMode_step r
        have htri1 :
            ‖(1 + (26 / 125 : ℂ) * Complex.I) * unitDelayEGMode r‖ ≤
              ‖unitDelayEGMode (r + 1)‖ +
                ‖(1 / 15625 : ℂ) * unitDelayEGComplex (r + 1) +
                  ((380 / 78125 : ℂ) + (77 / 78125 : ℂ) * Complex.I) * unitDelayEGComplex r‖ := by
          have hsub :
              (1 + (26 / 125 : ℂ) * Complex.I) * unitDelayEGMode r =
                unitDelayEGMode (r + 1) -
                  ((1 / 15625 : ℂ) * unitDelayEGComplex (r + 1) +
                    ((380 / 78125 : ℂ) + (77 / 78125 : ℂ) * Complex.I) *
                      unitDelayEGComplex r) := by
            rw [hstep_eq]
            ring
          rw [hsub]
          exact norm_sub_le _ _
        have herr_le :
            ‖(1 / 15625 : ℂ) * unitDelayEGComplex (r + 1) +
              ((380 / 78125 : ℂ) + (77 / 78125 : ℂ) * Complex.I) * unitDelayEGComplex r‖ ≤
              (81 / 9375 : ℝ) * ‖unitDelayEGMode r‖ := by
          have h1 := norm_add_le
            ((1 / 15625 : ℂ) * unitDelayEGComplex (r + 1))
            (((380 / 78125 : ℂ) + (77 / 78125 : ℂ) * Complex.I) * unitDelayEGComplex r)
          have h2 : ‖(1 / 15625 : ℂ) * unitDelayEGComplex (r + 1)‖ ≤
              (1 / 15625 : ℝ) * ((5 / 3 : ℝ) * ‖unitDelayEGMode r‖) := by
            rw [norm_mul]
            exact mul_le_mul he1 hw_r1 (norm_nonneg _) (by norm_num)
          have h3 : ‖((380 / 78125 : ℂ) + (77 / 78125 : ℂ) * Complex.I) * unitDelayEGComplex r‖ ≤
              (16 / 3125 : ℝ) * ((5 / 3 : ℝ) * ‖unitDelayEGMode r‖) := by
            rw [norm_mul]
            exact mul_le_mul he2 hw_r0 (norm_nonneg _) (by norm_num)
          linarith
        have hmain_ge :
            (3191 / 3125 : ℝ) * ‖unitDelayEGMode r‖ ≤
              ‖(1 + (26 / 125 : ℂ) * Complex.I) * unitDelayEGMode r‖ := by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right hlam hmode_nn
        have hmode_step : (151 / 150 : ℝ) * ‖unitDelayEGMode r‖ ≤ ‖unitDelayEGMode (r + 1)‖ := by
          linarith
        have hmode_ge : ‖unitDelayEGMode r‖ ≤ ‖unitDelayEGMode (r + 1)‖ := by linarith
        have hgrow' : (151 / 150 : ℝ) ^ (r + 1) * (858 / 625) ≤ ‖unitDelayEGMode (r + 1)‖ := by
          rw [pow_succ', mul_assoc]
          exact (mul_le_mul_of_nonneg_left ih_grow (by norm_num)).trans hmode_step
        have hmono' : ∀ m ≤ r + 1, ‖unitDelayEGMode m‖ ≤ ‖unitDelayEGMode (r + 1)‖ := by
          intro m hm
          rcases eq_or_lt_of_le hm with rfl | hlt
          · exact le_rfl
          · exact (ih_mono m (Nat.lt_succ_iff.1 hlt)).trans hmode_ge
        have hw_next :
            ‖unitDelayEGComplex (r + 1 + 2)‖ ≤ (5 / 3 : ℝ) * ‖unitDelayEGMode (r + 1)‖ := by
          have hw_eq : unitDelayEGComplex (r + 1 + 2) =
              unitDelayEGMode (r + 1) -
                ((26 / 125 : ℂ) * Complex.I) * unitDelayEGComplex (r + 2) -
                ((-27 / 625 : ℂ) + (1 / 125 : ℂ) * Complex.I) * unitDelayEGComplex (r + 1) := by
            dsimp only [unitDelayEGMode]
            ring
          have hw2' : ‖unitDelayEGComplex (r + 2)‖ ≤ (5 / 3 : ℝ) * ‖unitDelayEGMode (r + 1)‖ :=
            ih_w2.trans (mul_le_mul_of_nonneg_left hmode_ge (by norm_num))
          have hw1' : ‖unitDelayEGComplex (r + 1)‖ ≤ (5 / 3 : ℝ) * ‖unitDelayEGMode (r + 1)‖ :=
            hw_r1.trans (mul_le_mul_of_nonneg_left hmode_ge (by norm_num))
          have h1 := norm_sub_le
            (unitDelayEGMode (r + 1) - ((26 / 125 : ℂ) * Complex.I) * unitDelayEGComplex (r + 2))
            (((-27 / 625 : ℂ) + (1 / 125 : ℂ) * Complex.I) * unitDelayEGComplex (r + 1))
          have h2 := norm_sub_le
            (unitDelayEGMode (r + 1))
            (((26 / 125 : ℂ) * Complex.I) * unitDelayEGComplex (r + 2))
          have h3 : ‖((26 / 125 : ℂ) * Complex.I) * unitDelayEGComplex (r + 2)‖ ≤
              (26 / 125 : ℝ) * ((5 / 3 : ℝ) * ‖unitDelayEGMode (r + 1)‖) := by
            rw [norm_mul]
            exact mul_le_mul ha hw2' (norm_nonneg _) (by norm_num)
          have h4 : ‖((-27 / 625 : ℂ) + (1 / 125 : ℂ) * Complex.I) * unitDelayEGComplex (r + 1)‖ ≤
              (28 / 625 : ℝ) * ((5 / 3 : ℝ) * ‖unitDelayEGMode (r + 1)‖) := by
            rw [norm_mul]
            exact mul_le_mul hb hw1' (norm_nonneg _) (by norm_num)
          rw [hw_eq]
          linarith [norm_nonneg (unitDelayEGMode (r + 1))]
        exact ⟨hgrow', hmono', hw_next⟩
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = n + 2 := ⟨k - 2, by omega⟩
  obtain ⟨hgrow_n, hmono_n, _⟩ := hind n
  have hw_n1 : ‖unitDelayEGComplex (n + 1)‖ ≤ (5 / 3 : ℝ) * ‖unitDelayEGMode n‖ := by
    cases n with
    | zero => exact norm_unitDelayEGComplex_init.2.1
    | succ s =>
      exact (hind s).2.2.trans (mul_le_mul_of_nonneg_left (hmono_n s (Nat.le_succ s)) (by norm_num))
  have hw_n0 : ‖unitDelayEGComplex n‖ ≤ (5 / 3 : ℝ) * ‖unitDelayEGMode n‖ := by
    cases n with
    | zero => exact norm_unitDelayEGComplex_init.1
    | succ s =>
      cases s with
      | zero =>
        exact norm_unitDelayEGComplex_init.2.1.trans
          (mul_le_mul_of_nonneg_left (hmono_n 0 (by omega)) (by norm_num))
      | succ t =>
        exact (hind t).2.2.trans (mul_le_mul_of_nonneg_left (hmono_n t (by omega)) (by norm_num))
  have hw_ge_mode : (1 / 2 : ℝ) * ‖unitDelayEGMode n‖ ≤ ‖unitDelayEGComplex (n + 2)‖ := by
    have h1 := norm_add_le
      (unitDelayEGComplex (n + 2) + ((26 / 125 : ℂ) * Complex.I) * unitDelayEGComplex (n + 1))
      (((-27 / 625 : ℂ) + (1 / 125 : ℂ) * Complex.I) * unitDelayEGComplex n)
    have h2 := norm_add_le
      (unitDelayEGComplex (n + 2))
      (((26 / 125 : ℂ) * Complex.I) * unitDelayEGComplex (n + 1))
    have h3 : ‖((26 / 125 : ℂ) * Complex.I) * unitDelayEGComplex (n + 1)‖ ≤
        (26 / 125 : ℝ) * ((5 / 3 : ℝ) * ‖unitDelayEGMode n‖) := by
      rw [norm_mul]
      exact mul_le_mul ha hw_n1 (norm_nonneg _) (by norm_num)
    have h4 : ‖((-27 / 625 : ℂ) + (1 / 125 : ℂ) * Complex.I) * unitDelayEGComplex n‖ ≤
        (28 / 625 : ℝ) * ((5 / 3 : ℝ) * ‖unitDelayEGMode n‖) := by
      rw [norm_mul]
      exact mul_le_mul hb hw_n0 (norm_nonneg _) (by norm_num)
    change ‖unitDelayEGMode n‖ ≤
      ‖unitDelayEGComplex (n + 2) + ((26 / 125 : ℂ) * Complex.I) * unitDelayEGComplex (n + 1)‖ +
        ‖((-27 / 625 : ℂ) + (1 / 125 : ℂ) * Complex.I) * unitDelayEGComplex n‖ at h1
    linarith [norm_nonneg (unitDelayEGMode n)]
  dsimp only
  let v1 : Euclid 1 := EuclideanSpace.single (0 : Fin 1) (-1 : ℝ)
  let p := unconstrainedEGIter (fun _ y ↦ y) (fun x _ ↦ x) (1 / 5 : ℝ) 1 v1 v1 (n + 2)
  have hnorm_prod : ‖unitDelayEGComplex (n + 2)‖ ≤ 2 * ‖p‖ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    dsimp only [unitDelayEGComplex]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_mk]
    have hx_le : |p.1 0| ≤ ‖p‖ := by
      have h1 : |p.1 0| = ‖p.1‖ := by
        rw [EuclideanSpace.norm_eq, Finset.univ_unique, Finset.sum_singleton, Real.norm_eq_abs,
          Real.sqrt_sq_eq_abs, abs_abs]
        rfl
      rw [h1, Prod.norm_def]
      exact le_max_left _ _
    have hy_le : |p.2 0| ≤ ‖p‖ := by
      have h2 : |p.2 0| = ‖p.2‖ := by
        rw [EuclideanSpace.norm_eq, Finset.univ_unique, Finset.sum_singleton, Real.norm_eq_abs,
          Real.sqrt_sq_eq_abs, abs_abs]
        rfl
      rw [h2, Prod.norm_def]
      exact le_max_right _ _
    have hx_sq : (p.1 0) ^ 2 ≤ ‖p‖ ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hx_le 2
    have hy_sq : (p.2 0) ^ 2 ≤ ‖p‖ ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hy_le 2
    have hmul_x : p.1 0 * p.1 0 = (p.1 0) ^ 2 := (sq (p.1 0)).symm
    have hmul_y : p.2 0 * p.2 0 = (p.2 0) ^ 2 := (sq (p.2 0)).symm
    have h2p : (2 * ‖p‖) ^ 2 = 4 * ‖p‖ ^ 2 := by ring
    change p.1 0 * p.1 0 + p.2 0 * p.2 0 ≤ (2 * ‖p‖) ^ 2
    linarith [sq_nonneg ‖p‖]
  have hsub_eq : n + 2 - 2 = n := by omega
  rw [hsub_eq]
  change (1 / 4 : ℝ) * (151 / 150 : ℝ) ^ n * (858 / 625) ≤ ‖p‖
  linarith

/-- The norm of the unit-delay `EG` iterates on `bilinearObj` (`α = 1 / 5`) diverges to `+∞`. -/
theorem tendsto_unitDelayEGIter_bilinear_atTop :
    let v1 : Euclid 1 := EuclideanSpace.single (0 : Fin 1) (-1 : ℝ)
    Tendsto
      (fun k : ℕ ↦
        ‖unconstrainedEGIter (fun _ y ↦ y) (fun x _ ↦ x) (1 / 5 : ℝ) 1 v1 v1 (k + 2)‖)
      atTop atTop := by
  dsimp only
  let v1 : Euclid 1 := EuclideanSpace.single (0 : Fin 1) (-1 : ℝ)
  have hpow : Tendsto (fun k : ℕ ↦ (151 / 150 : ℝ) ^ k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hscaled : Tendsto (fun k : ℕ ↦ (1 / 4 : ℝ) * (151 / 150 : ℝ) ^ k * (858 / 625))
      atTop atTop := by
    have h1 := Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 4) hpow
    have h2 := Tendsto.atTop_mul_const (by norm_num : (0 : ℝ) < 858 / 625) h1
    simpa only [mul_assoc] using h2
  refine tendsto_atTop_mono (fun k ↦ ?_) hscaled
  have h := unitDelayEGIter_bilinear_norm_ge (k + 2) (by omega)
  simpa only [Nat.add_sub_cancel] using h

/-! ### 5. Delayed Gradient Descent-Ascent (`DGDA`, Algorithm 2) -/

/-- Auxiliary `ℕ`-indexed state `z_{k+1}` (`0 ↦ z₁`) for Delayed Gradient Descent-Ascent
(`Algorithm 2`, `Eq. (15)` in `MainV2.tex` line 421). -/
def dgdaIterNat {m n : ℕ}
    (gx : Euclid m → Euclid n → Euclid m) (gy : Euclid m → Euclid n → Euclid n)
    (α : ℝ) (τ : ℕ → ℕ) (z₁ : JointEuclid m n) : ℕ → JointEuclid m n
  | 0 => z₁
  | k + 1 =>
    dgdaIterNat gx gy α τ z₁ k -
      α • saddleOp gx gy (dgdaIterNat gx gy α τ z₁ ((k + 1 - τ (k + 1)) - 1))
termination_by k => k

/-- Integer-indexed iterate sequence `z_t` (`t : ℤ`) of **Delayed Gradient Descent-Ascent
(`DGDA`)**, constant at `z₁` for `t ≤ 1` and evolving via `z_{k+1} = z_k - α Φ(z_{k - τ_k})`
for `k ≥ 1`. -/
def dgdaSeq {m n : ℕ}
    (gx : Euclid m → Euclid n → Euclid m) (gy : Euclid m → Euclid n → Euclid n)
    (α : ℝ) (τ : ℕ → ℕ) (z₁ : JointEuclid m n) (t : ℤ) : JointEuclid m n :=
  dgdaIterNat gx gy α τ z₁ (t - 1).toNat

/-- Pre-initial invariance of `dgdaSeq`: `dgdaSeq gx gy α τ z₁ t = z₁` for all `t ≤ 1`. -/
theorem dgdaSeq_of_le_one {m n : ℕ}
    {gx : Euclid m → Euclid n → Euclid m} {gy : Euclid m → Euclid n → Euclid n}
    {α : ℝ} {τ : ℕ → ℕ} {z₁ : JointEuclid m n} {t : ℤ} (ht : t ≤ 1) :
    dgdaSeq gx gy α τ z₁ t = z₁ := by
  have h0 : (t - 1).toNat = 0 := Int.toNat_of_nonpos (by omega)
  simp [dgdaSeq, h0, dgdaIterNat]

/-- Step relation of `dgdaSeq` for `k ≥ 1`:
`z_{k+1} = z_k - α • Φ(z_{k - τ k})`. -/
theorem dgdaSeq_succ {m n : ℕ}
    (gx : Euclid m → Euclid n → Euclid m) (gy : Euclid m → Euclid n → Euclid n)
    (α : ℝ) (τ : ℕ → ℕ) (z₁ : JointEuclid m n) {k : ℕ} (hk : 1 ≤ k) :
    dgdaSeq gx gy α τ z₁ ((k : ℤ) + 1) =
      dgdaSeq gx gy α τ z₁ (k : ℤ) -
        α • saddleOp gx gy (dgdaSeq gx gy α τ z₁ ((k : ℤ) - (τ k : ℤ))) := by
  obtain ⟨r, rfl⟩ : ∃ r : ℕ, k = r + 1 := ⟨k - 1, by omega⟩
  have h1 : (((r + 1 : ℕ) : ℤ) + 1 - 1).toNat = r + 1 := by
    have heq : (((r + 1 : ℕ) : ℤ) + 1 - 1) = ((r + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [heq, Int.toNat_natCast]
  have h2 : (((r + 1 : ℕ) : ℤ) - 1).toNat = r := by
    have heq : (((r + 1 : ℕ) : ℤ) - 1) = (r : ℤ) := by push_cast; ring
    rw [heq, Int.toNat_natCast]
  have h3 : (((r + 1 : ℕ) : ℤ) - (τ (r + 1) : ℤ) - 1).toNat = (r + 1 - τ (r + 1)) - 1 := by
    rcases le_or_gt (τ (r + 1)) r with hle | hgt
    · have heq : (((r + 1 : ℕ) : ℤ) - (τ (r + 1) : ℤ) - 1) = ((r - τ (r + 1) : ℕ) : ℤ) := by
        omega
      have hnat : (r + 1 - τ (r + 1)) - 1 = r - τ (r + 1) := by omega
      rw [heq, Int.toNat_natCast, hnat]
    · have hnp : (((r + 1 : ℕ) : ℤ) - (τ (r + 1) : ℤ) - 1) ≤ 0 := by omega
      have hnat : (r + 1 - τ (r + 1)) - 1 = 0 := by omega
      rw [Int.toNat_of_nonpos hnp, hnat]
  simp only [dgdaSeq, h1, h2, h3]
  rw [dgdaIterNat]

/-- Delay-induced gradient operator error `e_k = Φ(z_k) - Φ(z_{k - τ_k})` for `DGDA`
(`Section IV`, `MainV2.tex` line 451; `Section V`, line 655). -/
def dgdaErr {m n : ℕ}
    (gx : Euclid m → Euclid n → Euclid m) (gy : Euclid m → Euclid n → Euclid n)
    (α : ℝ) (τ : ℕ → ℕ) (z₁ : JointEuclid m n) (k : ℕ) : JointEuclid m n :=
  saddleOp gx gy (dgdaSeq gx gy α τ z₁ (k : ℤ)) -
    saddleOp gx gy (dgdaSeq gx gy α τ z₁ ((k : ℤ) - (τ k : ℤ)))

end Papers.arxiv_2307_06886
