module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amit Acharya, "A Hidden Convexity in
   Continuum Mechanics, with application to classical, continuous-time, rate-(in)dependent
   plasticity", arXiv:2310.03201 (v1), https://arxiv.org/abs/2310.03201v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.CalculusOfVariations.RankOneConvex
public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.GaussGreen
public import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Shared Auxiliary Potentials and Space-Time Partial Derivatives

This module defines the shifted quadratic plus power-law auxiliary potentials and coordinate
partial-derivative operators shared across the dual variational formulations of continuum
mechanics and single-crystal plasticity in Amit Acharya, *A Hidden Convexity in Continuum
Mechanics, with application to classical, continuous-time, rate-(in)dependent plasticity*
(`arXiv:2310.03201v1`), formalized under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2310_03201.shiftedPowerPotential`,
  `Papers.arxiv_2310_03201.shiftedPowerScale`: shifted quadratic plus power-law potential
  $\frac{1}{2} a \|u - \bar{u}\|^2 + \frac{1}{p} b \|u - \bar{u}\|^p$ and its radial gradient
  factor $a + b \|u - \bar{u}\|^{p - 2}$.
- `Papers.arxiv_2310_03201.hasFDerivAt_shiftedPowerPotential`,
  `Papers.arxiv_2310_03201.hasFDerivAt_shiftedPowerPotential_matrix`: exact Fréchet derivatives
  on real inner-product spaces and Frobenius-normed matrix spaces for $p > 2$ (including at the
  base state $u = \bar{u}$).
- `Papers.arxiv_2310_03201.spatialPartial`, `Papers.arxiv_2310_03201.timePartial`:
  spatial coordinate partial derivatives $\partial_j$ on `EuclideanSpace ℝ (Fin 3)` and temporal
  partial derivatives $\partial_t$ on space-time fields, with product rules and joint continuity.

## Source correspondence

- `dual_cont_mech_plasticity.tex`, `\eqref{eq:gen_H}`–
  `\eqref{eq:dLdU_powerlaw}` (lines 186–198), Sec. 4 shifted power-law potential (lines 309–316),
  and Sec. 5 shifted power-law potential (lines 404–412).

## Source notes

None in this module; see `Papers/arxiv_2310_03201/README.md` (`## Formalization Notes`) for the
Sec. 4 hardening-gradient product-rule note.
-/

public section

noncomputable section

namespace Papers.arxiv_2310_03201

open Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Matrix Matrix.Norms.Frobenius Topology

/-! ### Shifted quadratic plus power-law potential -/

section ShiftedPowerPotential

/-- Shifted quadratic plus power-law auxiliary potential
$\frac{1}{2} a \|u - \bar{u}\|^2 + \frac{1}{p} b \|u - \bar{u}\|^p$ on a seminormed group. -/
def shiftedPowerPotential {E : Type*} [SeminormedAddCommGroup E]
    (a b p : ℝ) (uBar u : E) : ℝ :=
  (1 / 2 : ℝ) * a * ‖u - uBar‖ ^ 2 + (1 / p) * b * ‖u - uBar‖ ^ p

/-- Function-level unfolding of `shiftedPowerPotential`. -/
theorem shiftedPowerPotential_def {E : Type*} [SeminormedAddCommGroup E]
    (a b p : ℝ) (uBar : E) :
    shiftedPowerPotential a b p uBar =
      fun u ↦ (1 / 2 : ℝ) * a * ‖u - uBar‖ ^ 2 + (1 / p) * b * ‖u - uBar‖ ^ p := by rfl

/-- Pointwise evaluation of `shiftedPowerPotential`. -/
@[simp, grind =]
theorem shiftedPowerPotential_apply {E : Type*} [SeminormedAddCommGroup E]
    (a b p : ℝ) (uBar u : E) :
    shiftedPowerPotential a b p uBar u =
      (1 / 2 : ℝ) * a * ‖u - uBar‖ ^ 2 + (1 / p) * b * ‖u - uBar‖ ^ p := by rfl

/-- Radial scalar factor $a + b \|u - \bar{u}\|^{p - 2}$ appearing in the gradient of
`shiftedPowerPotential`. -/
def shiftedPowerScale {E : Type*} [SeminormedAddCommGroup E]
    (a b p : ℝ) (uBar u : E) : ℝ :=
  a + b * ‖u - uBar‖ ^ (p - 2)

/-- Function-level unfolding of `shiftedPowerScale`. -/
theorem shiftedPowerScale_def {E : Type*} [SeminormedAddCommGroup E]
    (a b p : ℝ) (uBar : E) :
    shiftedPowerScale a b p uBar = fun u ↦ a + b * ‖u - uBar‖ ^ (p - 2) := by rfl

/-- Pointwise evaluation of `shiftedPowerScale`. -/
@[simp, grind =]
theorem shiftedPowerScale_apply {E : Type*} [SeminormedAddCommGroup E]
    (a b p : ℝ) (uBar u : E) :
    shiftedPowerScale a b p uBar u = a + b * ‖u - uBar‖ ^ (p - 2) := by rfl

/-- At the base state $u = \bar{u}$ with $p > 0$, `shiftedPowerPotential` vanishes. -/
theorem shiftedPowerPotential_self {E : Type*} [SeminormedAddCommGroup E]
    {a b p : ℝ} (hp : 0 < p) (uBar : E) :
    shiftedPowerPotential a b p uBar uBar = 0 := by
  simp [Real.zero_rpow hp.ne']

/-- For $a \ge 0$, $b \ge 0$, and $p > 0$, `shiftedPowerPotential` is nonnegative everywhere. -/
theorem shiftedPowerPotential_nonneg {E : Type*} [SeminormedAddCommGroup E]
    {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 < p) (uBar u : E) :
    0 ≤ shiftedPowerPotential a b p uBar u := by
  rw [shiftedPowerPotential_apply]
  have h1 : 0 ≤ (1 / 2 : ℝ) * a * ‖u - uBar‖ ^ 2 := by positivity
  have h2 : 0 ≤ (1 / p) * b * ‖u - uBar‖ ^ p :=
    mul_nonneg (mul_nonneg (one_div_nonneg.mpr hp.le) hb) (Real.rpow_nonneg (norm_nonneg _) p)
  linarith

/-- For $a > 0$, $b \ge 0$, and $p > 2$, `shiftedPowerScale a b p uBar u` is strictly positive. -/
theorem shiftedPowerScale_pos {E : Type*} [SeminormedAddCommGroup E]
    {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) {p : ℝ} (hp : 2 < p) (uBar u : E) :
    0 < shiftedPowerScale a b p uBar u := by
  rw [shiftedPowerScale_apply]
  by_cases hu : u = uBar
  · subst hu
    rw [sub_self, norm_zero, Real.zero_rpow (sub_pos.mpr hp).ne', mul_zero, add_zero]
    exact ha
  · have hnonneg : 0 ≤ b * ‖u - uBar‖ ^ (p - 2) :=
      mul_nonneg hb (Real.rpow_nonneg (norm_nonneg _) (p - 2))
    linarith

/-- For $a > 0$, $b \ge 0$, and $p > 2$, `(a + b ‖u - uBar‖^(p - 2)) • (u - uBar) = 0` holds iff
$u = \bar{u}$. -/
theorem shiftedPowerScale_smul_sub_eq_zero_iff {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) {p : ℝ} (hp : 2 < p) (uBar u : E) :
    shiftedPowerScale a b p uBar u • (u - uBar) = 0 ↔ u = uBar := by
  have hpos : shiftedPowerScale a b p uBar u ≠ 0 :=
    (shiftedPowerScale_pos ha hb hp uBar u).ne'
  rw [smul_eq_zero]
  exact ⟨fun h ↦ sub_eq_zero.mp (h.resolve_left hpos), fun h ↦ Or.inr (sub_eq_zero.mpr h)⟩

private lemma hasFDerivAt_norm_rpow_of_two_lt {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p : ℝ} (hp : 2 < p) (w : E) :
    HasFDerivAt (fun x : E ↦ ‖x‖ ^ p) (p • ‖w‖ ^ (p - 2) • innerSL ℝ w) w := by
  by_cases hw : w = 0
  · subst hw
    have hzero : (p • ‖(0 : E)‖ ^ (p - 2) • innerSL ℝ (0 : E)) = 0 := by simp
    rw [hzero]
    have hbigO : (fun x : E ↦ ‖x‖ ^ p) =O[𝓝 (0 : E)] fun x : E ↦ ‖x - 0‖ ^ (2 : ℕ) := by
      refine Asymptotics.IsBigO.of_bound 1 ?_
      filter_upwards [Metric.ball_mem_nhds (0 : E) zero_lt_one] with x hx
      have hx1 : ‖x‖ ≤ 1 := le_of_lt (by simpa using hx)
      have hp2 : ((2 : ℕ) : ℝ) ≤ p := by norm_num; linarith
      rw [one_mul, sub_zero, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg x) p),
        Real.norm_of_nonneg (sq_nonneg ‖x‖), ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg x) hx1 (by positivity) hp2
    exact hbigO.hasFDerivAt one_lt_two
  · have hpos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw)
    have hsq : HasFDerivAt (fun x : E ↦ ‖x‖ ^ 2) (2 • innerSL ℝ w) w := by
      simpa using (hasFDerivAt_id w).norm_sq
    have hrpow : HasDerivAt (fun s : ℝ ↦ s ^ (p / 2))
        ((p / 2) * (‖w‖ ^ 2) ^ (p / 2 - 1)) (‖w‖ ^ 2) :=
      Real.hasDerivAt_rpow_const (Or.inl hpos.ne')
    have hcomp := hrpow.comp_hasFDerivAt w hsq
    change HasFDerivAt (fun x : E ↦ (‖x‖ ^ 2) ^ (p / 2)) _ w at hcomp
    have hfun : (fun x : E ↦ (‖x‖ ^ 2) ^ (p / 2)) = fun x : E ↦ ‖x‖ ^ p := by
      ext x
      rw [← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul (norm_nonneg x)]
      ring_nf
    rw [hfun] at hcomp
    have hclm : ((p / 2 * (‖w‖ ^ 2) ^ (p / 2 - 1)) • 2 • innerSL ℝ w) =
        p • ‖w‖ ^ (p - 2) • innerSL ℝ w := by
      ext v
      have hpow : (‖w‖ ^ 2) ^ (p / 2 - 1) = ‖w‖ ^ (p - 2) := by
        rw [← Real.rpow_natCast ‖w‖ 2, ← Real.rpow_mul (norm_nonneg w)]
        ring_nf
      simp only [FunLike.coe_smul, Pi.smul_apply, nsmul_eq_mul, Nat.cast_ofNat, Pi.mul_apply,
        Pi.ofNat_apply, smul_eq_mul, hpow]
      ring
    rwa [hclm] at hcomp

/-- On any real inner-product space and for any $p > 2$, `shiftedPowerPotential a b p uBar` is
Fréchet differentiable at every $u$ (including $u = \bar{u}$) with gradient
`(a + b ‖u - uBar‖^(p - 2)) • (u - uBar)`. -/
theorem hasFDerivAt_shiftedPowerPotential {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b : ℝ) {p : ℝ} (hp : 2 < p) (uBar u : E) :
    HasFDerivAt (shiftedPowerPotential a b p uBar)
      (innerSL ℝ (shiftedPowerScale a b p uBar u • (u - uBar))) u := by
  have hsub : HasFDerivAt (fun x : E ↦ x - uBar) (ContinuousLinearMap.id ℝ E) u :=
    (hasFDerivAt_id u).sub_const uBar
  have hquad : HasFDerivAt (fun x : E ↦ (1 / 2 : ℝ) * a * ‖x - uBar‖ ^ 2)
      (((1 / 2 : ℝ) * a) • (2 • innerSL ℝ (u - uBar))) u := by
    have h1 : HasFDerivAt (fun x : E ↦ ‖x - uBar‖ ^ 2) (2 • innerSL ℝ (u - uBar)) u := by
      simpa using hsub.norm_sq
    exact h1.const_mul ((1 / 2 : ℝ) * a)
  have hpow : HasFDerivAt (fun x : E ↦ (1 / p) * b * ‖x - uBar‖ ^ p)
      (((1 / p) * b) • (p • ‖u - uBar‖ ^ (p - 2) • innerSL ℝ (u - uBar))) u := by
    have h2 := (hasFDerivAt_norm_rpow_of_two_lt hp (u - uBar)).comp u hsub
    simpa [Function.comp_def] using h2.const_mul ((1 / p) * b)
  have hsum : HasFDerivAt (shiftedPowerPotential a b p uBar)
      (((1 / 2 : ℝ) * a) • (2 • innerSL ℝ (u - uBar)) +
        ((1 / p) * b) • (p • ‖u - uBar‖ ^ (p - 2) • innerSL ℝ (u - uBar))) u :=
    hquad.add hpow
  have hclm : (((1 / 2 : ℝ) * a) • (2 • innerSL ℝ (u - uBar)) +
      ((1 / p) * b) • (p • ‖u - uBar‖ ^ (p - 2) • innerSL ℝ (u - uBar))) =
      innerSL ℝ (shiftedPowerScale a b p uBar u • (u - uBar)) := by
    ext v
    have hp0 : p ≠ 0 := by linarith
    simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, nsmul_eq_mul, Nat.cast_ofNat,
      Pi.mul_apply, Pi.ofNat_apply, innerSL_apply_apply, real_inner_smul_left,
      shiftedPowerScale_apply, smul_eq_mul]
    field_simp [hp0]
  rwa [hclm] at hsum

/-- Continuous linear functional `ΔP ↦ frobInner G ΔP` on `Matrix m n ℝ` equipped with the
Frobenius norm. -/
def frobInnerCLM {m n : Type*} [Fintype m] [Fintype n]
    (G : Matrix m n ℝ) : Matrix m n ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun ΔP ↦ Matrix.frobInner G ΔP
      map_add' := fun A B ↦ Matrix.frobInner_add_right G A B
      map_smul' := fun c A ↦ by simp [Matrix.frobInner_smul_right] }
    ‖G‖
    (fun ΔP ↦ by
      rw [Real.norm_eq_abs]
      exact Matrix.abs_frobInner_le_norm_mul_norm G ΔP)

/-- Function-level unfolding of `frobInnerCLM` on elements. -/
theorem frobInnerCLM_def {m n : Type*} [Fintype m] [Fintype n]
    (G : Matrix m n ℝ) :
    (frobInnerCLM G : Matrix m n ℝ → ℝ) = fun ΔP ↦ Matrix.frobInner G ΔP := by rfl

/-- Pointwise evaluation of `frobInnerCLM`. -/
@[simp, grind =]
theorem frobInnerCLM_apply {m n : Type*} [Fintype m] [Fintype n]
    (G ΔP : Matrix m n ℝ) :
    frobInnerCLM G ΔP = Matrix.frobInner G ΔP := by rfl

private def matrixToEuclidLI {m n : Type*} [Fintype m] [Fintype n] :
    Matrix m n ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (m × n) where
  toFun M := WithLp.toLp 2 (fun ij : m × n ↦ M ij.1 ij.2)
  invFun v := Matrix.of fun i j ↦ v.ofLp (i, j)
  left_inv M := by ext i j; rfl
  right_inv v := by ext ij; rfl
  map_add' A B := by ext ij; rfl
  map_smul' c A := by ext ij; rfl
  norm_map' M := by
    change ‖WithLp.toLp 2 (fun ij : m × n ↦ M ij.1 ij.2)‖ = ‖M‖
    have hsq : ‖WithLp.toLp 2 (fun ij : m × n ↦ M ij.1 ij.2)‖ ^ 2 = ‖M‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, ← Matrix.frobInner_self_eq_norm_sq, Matrix.frobInner_eq_sum,
        Fintype.sum_prod_type]
      simp [Real.norm_eq_abs, sq]
    nlinarith [norm_nonneg (WithLp.toLp 2 (fun ij : m × n ↦ M ij.1 ij.2)), norm_nonneg M]

/-- On Frobenius-normed `Matrix m n ℝ` and for any $p > 2$, `shiftedPowerPotential a b p PBar` is
Fréchet differentiable at every $P$ (including $P = \bar{P}$) with Frobenius gradient
`(a + b ‖P - PBar‖^(p - 2)) • (P - PBar)`. -/
theorem hasFDerivAt_shiftedPowerPotential_matrix {m n : Type*} [Fintype m] [Fintype n]
    (a b : ℝ) {p : ℝ} (hp : 2 < p) (PBar P : Matrix m n ℝ) :
    HasFDerivAt (shiftedPowerPotential a b p PBar)
      (frobInnerCLM (shiftedPowerScale a b p PBar P • (P - PBar))) P := by
  let e := matrixToEuclidLI (m := m) (n := n)
  have heq : shiftedPowerPotential a b p PBar =
      fun Q : Matrix m n ℝ ↦ shiftedPowerPotential a b p (e PBar) (e Q) := by
    ext Q
    have hnorm : ‖e Q - e PBar‖ = ‖Q - PBar‖ := by
      rw [← e.map_sub, e.norm_map]
    simp [shiftedPowerPotential_apply, hnorm]
  rw [heq]
  have hf : HasFDerivAt (fun Q : Matrix m n ℝ ↦ shiftedPowerPotential a b p (e PBar) (e Q))
      ((innerSL ℝ (shiftedPowerScale a b p (e PBar) (e P) • (e P - e PBar))).comp
        e.toContinuousLinearEquiv.toContinuousLinearMap) P :=
    (hasFDerivAt_shiftedPowerPotential a b hp (e PBar) (e P)).comp P
      e.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt
  have hclm : ((innerSL ℝ (shiftedPowerScale a b p (e PBar) (e P) • (e P - e PBar))).comp
      e.toContinuousLinearEquiv.toContinuousLinearMap) =
      frobInnerCLM (shiftedPowerScale a b p PBar P • (P - PBar)) := by
    ext ΔP
    have hnorm : ‖e P - e PBar‖ = ‖P - PBar‖ := by
      rw [← e.map_sub, e.norm_map]
    change ⟪shiftedPowerScale a b p (e PBar) (e P) • (e P - e PBar), e ΔP⟫_ℝ =
      Matrix.frobInner (shiftedPowerScale a b p PBar P • (P - PBar)) ΔP
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_prod_type,
      Matrix.frobInner_eq_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have he1 : (e ΔP).ofLp (i, j) = ΔP i j := rfl
    have he2 : (shiftedPowerScale a b p (e PBar) (e P) • (e P - e PBar)).ofLp (i, j) =
        shiftedPowerScale a b p (e PBar) (e P) * (P i j - PBar i j) := rfl
    have hsc : shiftedPowerScale a b p (e PBar) (e P) = shiftedPowerScale a b p PBar P := by
      rw [shiftedPowerScale_apply, shiftedPowerScale_apply, hnorm]
    rw [star_trivial, he1, he2, hsc]
    change _ = (shiftedPowerScale a b p PBar P * (P i j - PBar i j)) * ΔP i j
    ring
  rwa [hclm] at hf

end ShiftedPowerPotential

/-! ### Spatial and temporal partial derivatives on $\mathbb{R}^3 \times \mathbb{R}$ -/

section SpaceTimePartials

/-- Spatial coordinate partial derivative $\partial_j u(x)$ along the $j$-th standard basis vector
of `EuclideanSpace ℝ (Fin 3)`. -/
def spatialPartial {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (j : Fin 3) (u : EuclideanSpace ℝ (Fin 3) → F) (x : EuclideanSpace ℝ (Fin 3)) : F :=
  fderiv ℝ u x (EuclideanSpace.single j 1)

/-- Function-level unfolding of `spatialPartial`. -/
theorem spatialPartial_def {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (j : Fin 3) (u : EuclideanSpace ℝ (Fin 3) → F) :
    spatialPartial j u = fun x ↦ fderiv ℝ u x (EuclideanSpace.single j 1) := by rfl

/-- Pointwise evaluation of `spatialPartial`. -/
@[simp, grind =]
theorem spatialPartial_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (j : Fin 3) (u : EuclideanSpace ℝ (Fin 3) → F) (x : EuclideanSpace ℝ (Fin 3)) :
    spatialPartial j u x = fderiv ℝ u x (EuclideanSpace.single j 1) := by rfl

/-- Summing $\partial_j V_j(x)$ over $j \in \{0, 1, 2\}$ agrees with
`MeasureTheory.fderivDivergence V x`. -/
theorem sum_spatialPartial_eq_fderivDivergence
    (V : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) :
    (∑ j : Fin 3, spatialPartial j (fun y ↦ V y j) x) = MeasureTheory.fderivDivergence V x := by
  rw [MeasureTheory.fderivDivergence_apply]
  rfl

/-- Temporal partial derivative $\partial_t u(x, t)$ of a space-time field
`u : EuclideanSpace ℝ (Fin 3) → ℝ → F`. -/
def timePartial {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : EuclideanSpace ℝ (Fin 3) → ℝ → F) (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : F :=
  deriv (fun s ↦ u x s) t

/-- Function-level unfolding of `timePartial`. -/
theorem timePartial_def {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : EuclideanSpace ℝ (Fin 3) → ℝ → F) :
    timePartial u = fun x t ↦ deriv (fun s ↦ u x s) t := by rfl

/-- Pointwise evaluation of `timePartial`. -/
@[simp, grind =]
theorem timePartial_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : EuclideanSpace ℝ (Fin 3) → ℝ → F) (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    timePartial u x t = deriv (fun s ↦ u x s) t := by rfl

/-- Temporal partial derivative of the zero space-time field vanishes. -/
theorem timePartial_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    timePartial (fun _ _ ↦ (0 : F)) x t = 0 := by
  simp [timePartial_apply]

/-- Spatial partial derivative of the zero field vanishes. -/
theorem spatialPartial_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (j : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    spatialPartial j (fun _ ↦ (0 : F)) x = 0 := by
  simp [spatialPartial_apply]

/-- Product rule for `spatialPartial` on scalar-valued fields. -/
theorem spatialPartial_mul {f g : EuclideanSpace ℝ (Fin 3) → ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (j : Fin 3) :
    spatialPartial j (fun y ↦ f y * g y) x =
      spatialPartial j f x * g x + f x * spatialPartial j g x := by
  simp only [spatialPartial_apply]
  have h : fderiv ℝ (fun y ↦ f y * g y) x = f x • fderiv ℝ g x + g x • fderiv ℝ f x :=
    (hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv
  rw [h]
  simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  ring

/-- Product rule for `timePartial` on scalar-valued space-time fields. -/
theorem timePartial_mul {f g : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hf : DifferentiableAt ℝ (fun s ↦ f x s) t)
    (hg : DifferentiableAt ℝ (fun s ↦ g x s) t) :
    timePartial (fun y s ↦ f y s * g y s) x t =
      timePartial f x t * g x t + f x t * timePartial g x t := by
  simp only [timePartial_apply]
  exact deriv_mul hf hg

/-- Spatial slice of a $C^k$ uncurried space-time field is $C^k$. -/
theorem contDiff_spaceSlice {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : EuclideanSpace ℝ (Fin 3) → ℝ → F} {k : ℕ∞ω}
    (hu : ContDiff ℝ k (uncurry u)) (t : ℝ) :
    ContDiff ℝ k (fun x ↦ u x t) :=
  hu.comp (contDiff_id.prodMk contDiff_const)

/-- Temporal slice of a $C^k$ uncurried space-time field is $C^k$. -/
theorem contDiff_timeSlice {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : EuclideanSpace ℝ (Fin 3) → ℝ → F} {k : ℕ∞ω}
    (hu : ContDiff ℝ k (uncurry u)) (x : EuclideanSpace ℝ (Fin 3)) :
    ContDiff ℝ k (fun t ↦ u x t) :=
  hu.comp (contDiff_const.prodMk contDiff_id)

/-- If `uncurry u` is $C^1$, then `uncurry (timePartial u)` is continuous. -/
theorem continuous_uncurry_timePartial {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : EuclideanSpace ℝ (Fin 3) → ℝ → F} (hu : ContDiff ℝ 1 (uncurry u)) :
    Continuous (uncurry (timePartial u)) := by
  have heq : uncurry (timePartial u) =
      fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦ fderiv ℝ (uncurry u) p (0, 1) := by
    ext ⟨x, t⟩
    have hd : DifferentiableAt ℝ (uncurry u) (x, t) :=
      hu.contDiffAt.differentiableAt one_ne_zero
    have h1 : HasFDerivAt (fun s : ℝ ↦ (x, s))
        ((0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)).prod (ContinuousLinearMap.id ℝ ℝ)) t :=
      (hasFDerivAt_const x t).prodMk (hasFDerivAt_id t)
    have hcomp : HasDerivAt (fun s : ℝ ↦ u x s) (fderiv ℝ (uncurry u) (x, t) (0, 1)) t :=
      (hd.hasFDerivAt.comp t h1).hasDerivAt
    exact hcomp.deriv
  rw [heq]
  exact (hu.continuous_fderiv one_ne_zero).clm_apply continuous_const

/-- If `uncurry u` is $C^1$, then `uncurry (fun x t ↦ spatialPartial j (fun y ↦ u y t) x)` is
continuous. -/
theorem continuous_uncurry_spatialPartial {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : EuclideanSpace ℝ (Fin 3) → ℝ → F} (hu : ContDiff ℝ 1 (uncurry u)) (j : Fin 3) :
    Continuous (uncurry (fun x t ↦ spatialPartial j (fun y ↦ u y t) x)) := by
  have heq : uncurry (fun x t ↦ spatialPartial j (fun y ↦ u y t) x) =
      fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦
        fderiv ℝ (uncurry u) p (EuclideanSpace.single j 1, 0) := by
    ext ⟨x, t⟩
    have hd : DifferentiableAt ℝ (uncurry u) (x, t) :=
      hu.contDiffAt.differentiableAt one_ne_zero
    have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ (y, t))
        ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))).prod
          (0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) x :=
      (hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)
    have hcomp := (hd.hasFDerivAt.comp x h1).fderiv
    change fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ u y t) x = _ at hcomp
    simp only [uncurry_apply_pair, spatialPartial_apply, hcomp]
    rfl
  rw [heq]
  exact (hu.continuous_fderiv one_ne_zero).clm_apply continuous_const

end SpaceTimePartials

end Papers.arxiv_2310_03201
