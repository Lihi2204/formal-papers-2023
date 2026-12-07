module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kwangjun Ahn, Ali Jadbabaie, Suvrit Sra,
   "How to escape sharp minima with random perturbations", arXiv:2305.15659 (v3),
   https://arxiv.org/abs/2305.15659v3. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2305_15659.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.ODE.GlobalSolution

/-!
# Counterexample for Full-Neighborhood Warm-Up Initialization

This module constructs a globally smooth (`C^∞`), globally `β`-Lipschitz-gradient counterexample
certifying that the initialization radius in `Theorem 1` (`main_ICML.tex:427`) and `Theorem 2`
(`main_ICML.tex:644`) must be shrunk to some `ζ₀ ∈ (0, ζ)` rather than all of
`Metric.thickening ζ XStar`, even when `f` has globally `β`-Lipschitz gradients on `ℝ²` and
`LocalMinimaNeighborhood` (`Assumption 1`) and `SmoothnessBounds` hold on
`Metric.thickening ζ XStar` with `XStar = {0}` equal to the exact set of local minima of `f`.

## Main declarations

- `Papers.arxiv_2305_15659.fullThickening_warmup_exit_counterexample`: exhibits the globally `C^∞`
  objective `exitLoss` on `EuclideanSpace ℝ (Fin 2)` satisfying global `135`-Lipschitz gradients
  on `ℝ²`, `IsLocalMin exitLoss x ↔ x ∈ {(0, 0)}`, and `LocalMinimaNeighborhood` and
  `SmoothnessBounds` on `Metric.thickening (996 / 1000) {(0, 0)}`, together with an initial point
  `x₀ ∈ Metric.thickening (996 / 1000) {(0, 0)}` whose first unperturbed gradient-descent step
  `x₁ = x₀ - (1 / β) ∇f(x₀)` exits `Metric.thickening (996 / 1000) {(0, 0)}` and drives every
  sample path of `rsOutput` into the diverging exterior region where `1 < ‖rsOutput ...‖` and
  no gradient-flow limit exists (`∀ xStar, ¬ IsGradientFlowLimit f (rsOutput ...) xStar`).

## Source correspondence

- Initialization neighborhood and global gradient Lipschitz assumption in Theorems 1 and 2:
  `main_ICML.tex` (Section 3.1, lines 426--427, Section 4.1, lines 642--644, and Appendix B,
  line 928, `arXiv:2305.15659v3`).

## Formalization Notes

- Explains why `rs_escape_sharp_minima` and `sam_escape_sharp_minima` refine the initialization
  hypothesis `x₀ ∈ B_ζ(X⋆)` to an existential shrunk radius `ζ₀ ∈ (0, ζ)` (`x₀ ∈ B_{ζ₀}(X⋆)`),
  while `rs_escape_sharp_minima_from_basin` and `sam_escape_sharp_minima_from_basin` establish
  convergence from any point `x₀ ∈ B_ζ(X⋆)` whose warm-up iterates remain inside a compact
  sublevel basin inside `B_ζ(X⋆)`.
-/

open Filter Metric Set Topology
open scoped ContDiff Gradient RealInnerProductSpace

noncomputable section

public section

namespace Papers.arxiv_2305_15659

section FullThickeningCounterexample

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private lemma norm_sq_E2 (x : E2) : ‖x‖ ^ 2 = x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp

private lemma one_add_r2_pos (x : E2) : 0 < 1 + (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2) := by
  positivity

/-- Globally `C^∞` anisotropic Gaussian-modulated quadratic valley with gentle radial escape tail:
`exitLoss x = (1 / 2) * (x₁² + 100 x₂²) * exp(-(x₁² + x₂²)) - (1 / 1000) * (√(1 + x₁² + x₂²) - 1)`.
-/
@[expose]
def exitLoss (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * (x.ofLp 0 ^ 2 + 100 * x.ofLp 1 ^ 2) *
    Real.exp (-(x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2)) -
  (1 / 1000 : ℝ) * (Real.sqrt (1 + (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2)) - 1)

/-- Formula for `exitLoss x`. -/
theorem exitLoss_eq (x : EuclideanSpace ℝ (Fin 2)) :
    exitLoss x =
      (1 / 2 : ℝ) * (x.ofLp 0 ^ 2 + 100 * x.ofLp 1 ^ 2) *
        Real.exp (-(x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2)) -
      (1 / 1000 : ℝ) * (Real.sqrt (1 + (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2)) - 1) :=
  rfl

/-- Fréchet derivative of the `i`-th coordinate projection on `EuclideanSpace ℝ (Fin 2)`. -/
theorem hasFDerivAt_twistCoord (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y.ofLp i)
      (EuclideanSpace.proj (𝕜 := ℝ) i) x :=
  (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) i).hasFDerivAt

/-- `2 × 2` linear operator on `EuclideanSpace ℝ (Fin 2)` with matrix entries `[[a, b], [c, d]]`.
-/
@[expose]
def twistLin (a b c d : ℝ) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ContinuousLinearMap.smulRight
    (a • EuclideanSpace.proj (𝕜 := ℝ) 0 + b • EuclideanSpace.proj (𝕜 := ℝ) 1) !₂[1, 0] +
  ContinuousLinearMap.smulRight
    (c • EuclideanSpace.proj (𝕜 := ℝ) 0 + d • EuclideanSpace.proj (𝕜 := ℝ) 1) !₂[0, 1]

/-- Coordinate evaluation of `twistLin a b c d w`. -/
theorem twistLin_apply (a b c d : ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
    twistLin a b c d w =
      !₂[a * w.ofLp 0 + b * w.ofLp 1, c * w.ofLp 0 + d * w.ofLp 1] := by
  ext i; fin_cases i <;> simp [twistLin]

private lemma contDiff_coord (i : Fin 2) : ContDiff ℝ ∞ (fun x : E2 ↦ x.ofLp i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

private lemma contDiff_r2 : ContDiff ℝ ∞ (fun x : E2 ↦ x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2) :=
  ((contDiff_coord 0).pow 2).add ((contDiff_coord 1).pow 2)

private lemma contDiff_exitLoss : ContDiff ℝ ∞ exitLoss := by
  have hQ : ContDiff ℝ ∞ (fun x : E2 ↦ x.ofLp 0 ^ 2 + 100 * x.ofLp 1 ^ 2) :=
    ((contDiff_coord 0).pow 2).add (contDiff_const.mul ((contDiff_coord 1).pow 2))
  have hexp : ContDiff ℝ ∞ (fun x : E2 ↦ Real.exp (-(x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2))) :=
    contDiff_r2.neg.exp
  have hsqrt : ContDiff ℝ ∞ (fun x : E2 ↦ Real.sqrt (1 + (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2))) := by
    rw [contDiff_iff_contDiffAt]
    intro x
    exact ((contDiff_const.add contDiff_r2).contDiffAt).sqrt (one_add_r2_pos x).ne'
  exact (contDiff_const.mul hQ |>.mul hexp).sub (contDiff_const.mul (hsqrt.sub contDiff_const))

private lemma contDiff_gradient_exitLoss : ContDiff ℝ ∞ (gradient exitLoss) := by
  have heq : gradient exitLoss =
      fun x ↦ (InnerProductSpace.toDual ℝ E2).symm (fderiv ℝ exitLoss x) := by
    ext x; simp [← toDual_gradient]
  rw [heq]
  exact (InnerProductSpace.toDual ℝ E2).symm.toContinuousLinearMap.contDiff.comp
    (contDiff_exitLoss.fderiv_right (m := ∞) (by simp))

private lemma exitGrad0_def_hasFDerivAt (x : E2) :
    let x1 := x.ofLp 0
    let x2 := x.ofLp 1
    let r2 := x1 ^ 2 + x2 ^ 2
    let Q := x1 ^ 2 + 100 * x2 ^ 2
    let e := Real.exp (-r2)
    let s := Real.sqrt (1 + r2)
    let g0 := x1 * (1 - Q) * e - (1 / 1000 : ℝ) * x1 / s
    let g1 := x2 * (100 - Q) * e - (1 / 1000 : ℝ) * x2 / s
    HasFDerivAt exitLoss
      (g0 • EuclideanSpace.proj (𝕜 := ℝ) 0 + g1 • EuclideanSpace.proj (𝕜 := ℝ) 1) x := by
  intro x1 x2 r2 Q e s g0 g1
  have hx1 := hasFDerivAt_twistCoord 0 x
  have hx2 := hasFDerivAt_twistCoord 1 x
  have h_r2 : HasFDerivAt (fun y : E2 ↦ y.ofLp 0 ^ 2 + y.ofLp 1 ^ 2)
      ((2 * x1) • EuclideanSpace.proj (𝕜 := ℝ) 0 +
        (2 * x2) • EuclideanSpace.proj (𝕜 := ℝ) 1) x := by
    convert (hx1.pow 2).add (hx2.pow 2) using 1
    ext w; simp; ring
  have hQ : HasFDerivAt (fun y : E2 ↦ y.ofLp 0 ^ 2 + 100 * y.ofLp 1 ^ 2)
      ((2 * x1) • EuclideanSpace.proj (𝕜 := ℝ) 0 +
        (200 * x2) • EuclideanSpace.proj (𝕜 := ℝ) 1) x := by
    convert (hx1.pow 2).add ((hx2.pow 2).const_mul 100) using 1
    ext w; simp; ring
  have hexp : HasFDerivAt (fun y : E2 ↦ Real.exp (-(y.ofLp 0 ^ 2 + y.ofLp 1 ^ 2)))
      ((-e) • ((2 * x1) • EuclideanSpace.proj (𝕜 := ℝ) 0 +
        (2 * x2) • EuclideanSpace.proj (𝕜 := ℝ) 1)) x := by
    convert h_r2.neg.exp using 1
    ext w
    dsimp [r2, e]
    simp only [neg_apply, smul_apply, add_apply, PiLp.proj_apply, smul_eq_mul]
    ring
  have hpart1 : HasFDerivAt
      (fun y : E2 ↦ (1 / 2 : ℝ) * (y.ofLp 0 ^ 2 + 100 * y.ofLp 1 ^ 2) *
        Real.exp (-(y.ofLp 0 ^ 2 + y.ofLp 1 ^ 2)))
      ((x1 * (1 - Q) * e) • EuclideanSpace.proj (𝕜 := ℝ) 0 +
        (x2 * (100 - Q) * e) • EuclideanSpace.proj (𝕜 := ℝ) 1) x := by
    convert ((hQ.const_mul (1 / 2 : ℝ)).mul hexp) using 1
    ext w
    simp only [add_apply, smul_apply, PiLp.proj_apply, smul_eq_mul]
    dsimp [Q, e, r2]
    ring
  have hsqrt : HasFDerivAt (fun y : E2 ↦ Real.sqrt (1 + (y.ofLp 0 ^ 2 + y.ofLp 1 ^ 2)))
      ((1 / (2 * s)) • ((2 * x1) • EuclideanSpace.proj (𝕜 := ℝ) 0 +
        (2 * x2) • EuclideanSpace.proj (𝕜 := ℝ) 1)) x := by
    have h1r2 := (hasFDerivAt_const (1 : ℝ) x).add h_r2
    simpa [s, one_div] using h1r2.sqrt (one_add_r2_pos x).ne'
  have hpart2 : HasFDerivAt
      (fun y : E2 ↦ (1 / 1000 : ℝ) * (Real.sqrt (1 + (y.ofLp 0 ^ 2 + y.ofLp 1 ^ 2)) - 1))
      (((1 / 1000 : ℝ) * x1 / s) • EuclideanSpace.proj (𝕜 := ℝ) 0 +
        ((1 / 1000 : ℝ) * x2 / s) • EuclideanSpace.proj (𝕜 := ℝ) 1) x := by
    convert (hsqrt.sub_const 1).const_mul (1 / 1000 : ℝ) using 1
    ext w
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (one_add_r2_pos x)
    simp only [add_apply, smul_apply, PiLp.proj_apply, smul_eq_mul]
    field_simp [hs_pos.ne']
  convert hpart1.sub hpart2 using 1
  · ext w; dsimp [exitLoss]
  · ext w; simp only [sub_apply, add_apply, smul_apply, PiLp.proj_apply, smul_eq_mul, g0, g1]; ring

private lemma gradient_exitLoss_eq (x : E2) :
    let x1 := x.ofLp 0
    let x2 := x.ofLp 1
    let r2 := x1 ^ 2 + x2 ^ 2
    let Q := x1 ^ 2 + 100 * x2 ^ 2
    let e := Real.exp (-r2)
    let s := Real.sqrt (1 + r2)
    gradient exitLoss x =
      !₂[x1 * (1 - Q) * e - (1 / 1000 : ℝ) * x1 / s,
         x2 * (100 - Q) * e - (1 / 1000 : ℝ) * x2 / s] := by
  intro x1 x2 r2 Q e s
  apply ext_inner_right ℝ
  intro w
  rw [inner_gradient_left, (exitGrad0_def_hasFDerivAt x).fderiv]
  simp only [add_apply, smul_apply, PiLp.proj_apply, smul_eq_mul, PiLp.inner_apply,
    Fin.sum_univ_two, RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  ring

private lemma inner_gradient_exitLoss (x : E2) :
    ⟪x, gradient exitLoss x⟫ =
      (1 - ‖x‖ ^ 2) * (x.ofLp 0 ^ 2 + 100 * x.ofLp 1 ^ 2) * Real.exp (-‖x‖ ^ 2) -
        (1 / 1000 : ℝ) * ‖x‖ ^ 2 / Real.sqrt (1 + ‖x‖ ^ 2) := by
  rw [gradient_exitLoss_eq, PiLp.inner_apply, Fin.sum_univ_two, norm_sq_E2]
  simp only [RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private noncomputable def phi0 (t : ℝ) : ℝ := Real.exp (-t ^ 2)
private noncomputable def phi1 (t : ℝ) : ℝ := (1 / 2 : ℝ) * t ^ 2 * Real.exp (-t ^ 2)

private lemma hasDerivAt_phi0 (t : ℝ) :
    HasDerivAt phi0 (-2 * t * Real.exp (-t ^ 2)) t := by
  have h := (((hasDerivAt_id' t).pow 2).neg).exp
  convert h using 1
  · ext u; simp [phi0]
  · dsimp; ring

private lemma hasDerivAt_phi0_d (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ -2 * u * Real.exp (-u ^ 2))
      ((4 * t ^ 2 - 2) * Real.exp (-t ^ 2)) t := by
  have hd := (((hasDerivAt_id' t).const_mul (-2 : ℝ)).mul (((hasDerivAt_id' t).pow 2).neg).exp)
  convert hd using 1
  dsimp; ring

private lemma hasDerivAt_phi1 (t : ℝ) :
    HasDerivAt phi1 ((t - t ^ 3) * Real.exp (-t ^ 2)) t := by
  have h := ((((hasDerivAt_id' t).pow 2).const_mul (1 / 2 : ℝ)).mul
    (((hasDerivAt_id' t).pow 2).neg).exp)
  convert h using 1
  · ext u; dsimp [phi1]
  · dsimp; ring

private lemma hasDerivAt_phi1_d (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ (u - u ^ 3) * Real.exp (-u ^ 2))
      ((1 - 5 * t ^ 2 + 2 * t ^ 4) * Real.exp (-t ^ 2)) t := by
  have h := (((hasDerivAt_id' t).sub ((hasDerivAt_id' t).pow 3)).mul
    (((hasDerivAt_id' t).pow 2).neg).exp)
  convert h using 1
  dsimp; ring

private lemma abs_phi0_le (t : ℝ) : |phi0 t| ≤ 1 := by
  rw [phi0, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
  nlinarith [sq_nonneg t]

private lemma abs_phi0_d_le (t : ℝ) : |-2 * t * Real.exp (-t ^ 2)| ≤ 1 := by
  have hexp_pos : 0 < Real.exp (t ^ 2) := Real.exp_pos _
  have hexp_lb : 2 * |t| ≤ Real.exp (t ^ 2) := by
    have h1 := Real.add_one_le_exp (t ^ 2)
    have h2 : 2 * |t| ≤ t ^ 2 + 1 := by
      have : 0 ≤ (|t| - 1) ^ 2 := sq_nonneg _
      nlinarith [sq_abs t]
    linarith
  rw [abs_mul, abs_mul, abs_neg, abs_two, abs_of_pos (Real.exp_pos _), Real.exp_neg,
    mul_assoc, ← div_eq_mul_inv, ← mul_div_assoc, div_le_one hexp_pos]
  exact hexp_lb

private lemma abs_phi0_dd_le (t : ℝ) : |(4 * t ^ 2 - 2) * Real.exp (-t ^ 2)| ≤ 2 := by
  have hexp_pos : 0 < Real.exp (t ^ 2) := Real.exp_pos _
  have hexp_lb : 2 * t ^ 2 ≤ Real.exp (t ^ 2) := by
    have h2 := Real.sum_le_exp_of_nonneg (sq_nonneg t) 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat] at h2
    nlinarith [sq_nonneg (t ^ 2)]
  rw [abs_mul, abs_of_pos (Real.exp_pos _), Real.exp_neg, ← div_eq_mul_inv,
    div_le_iff₀ hexp_pos]
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg t, Real.add_one_le_exp (t ^ 2)]

private lemma abs_phi1_le (t : ℝ) : |phi1 t| ≤ 1 / 4 := by
  have hexp_pos : 0 < Real.exp (t ^ 2) := Real.exp_pos _
  have hexp_lb : 2 * t ^ 2 ≤ Real.exp (t ^ 2) := by
    have h2 := Real.sum_le_exp_of_nonneg (sq_nonneg t) 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat] at h2
    nlinarith [sq_nonneg (t ^ 2)]
  have hnn : 0 ≤ phi1 t := by dsimp [phi1]; positivity
  rw [abs_of_nonneg hnn]
  dsimp [phi1]
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ hexp_pos]
  linarith

private lemma abs_phi1_d_le (t : ℝ) : |(t - t ^ 3) * Real.exp (-t ^ 2)| ≤ 1 / 2 := by
  have hexp_pos : 0 < Real.exp (t ^ 2) := Real.exp_pos _
  rw [abs_mul, abs_of_pos (Real.exp_pos _), Real.exp_neg, ← div_eq_mul_inv,
    div_le_iff₀ hexp_pos]
  have hid : |t - t ^ 3| = |t| * |1 - t ^ 2| := by
    rw [← abs_mul]; congr 1; ring
  rw [hid]
  by_cases ht : |t| ≤ 1
  · have h1 : |1 - t ^ 2| = 1 - |t| ^ 2 := by
      rw [← sq_abs t, abs_of_nonneg]
      nlinarith [abs_nonneg t]
    rw [h1]
    have h_alg : |t| * (1 - |t| ^ 2) ≤ 1 / 2 := by
      have hsub : |t| * (1 - |t|) ≤ 1 / 4 := by nlinarith [sq_nonneg (|t| - 1 / 2)]
      have hsum : 0 ≤ 1 + |t| ∧ 1 + |t| ≤ 2 := ⟨by positivity, by linarith⟩
      calc |t| * (1 - |t| ^ 2) = |t| * (1 - |t|) * (1 + |t|) := by ring
        _ ≤ (1 / 4) * 2 := by nlinarith [sq_nonneg (|t| - 1 / 2), abs_nonneg t]
        _ = 1 / 2 := by norm_num
    have hexp_ge1 : 1 ≤ Real.exp (t ^ 2) := Real.one_le_exp (sq_nonneg t)
    linarith
  · have ht1 : 1 < |t| := not_le.mp ht
    have h1 : |1 - t ^ 2| = |t| ^ 2 - 1 := by
      rw [abs_of_nonpos]
      · rw [sq_abs]; ring
      · nlinarith [sq_abs t]
    rw [h1]
    have h3 := Real.sum_le_exp_of_nonneg (sq_nonneg |t|) 4
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat] at h3
    have hfac3 : (Nat.factorial 3 : ℝ) = 6 := by norm_num
    rw [hfac3] at h3
    have h3' : 1 + |t| ^ 2 + |t| ^ 4 / 2 + |t| ^ 6 / 6 ≤ Real.exp (t ^ 2) := by
      rw [← sq_abs t]
      linarith only [h3, show (|t| ^ 2) ^ 2 = |t| ^ 4 by ring, show (|t| ^ 2) ^ 3 = |t| ^ 6 by ring]
    have h6 : 0 ≤ |t| ^ 6 - 12 * |t| ^ 3 + 3 * |t| ^ 4 + 6 * |t| ^ 2 + 12 * |t| + 6 := by
      nlinarith [sq_nonneg (|t| ^ 3 - 6), sq_nonneg (|t| - 1), sq_nonneg |t|]
    linarith only [h3', h6]

private lemma abs_phi1_dd_le (t : ℝ) : |(1 - 5 * t ^ 2 + 2 * t ^ 4) * Real.exp (-t ^ 2)| ≤ 1 := by
  have hexp_pos : 0 < Real.exp (t ^ 2) := Real.exp_pos _
  rw [abs_mul, abs_of_pos (Real.exp_pos _), Real.exp_neg, ← div_eq_mul_inv,
    div_le_one hexp_pos]
  have h3 := Real.sum_le_exp_of_nonneg (sq_nonneg t) 4
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
    Nat.factorial_two, Nat.cast_ofNat] at h3
  have hfac3 : (Nat.factorial 3 : ℝ) = 6 := by norm_num
  rw [hfac3] at h3
  rw [abs_le]
  constructor
  · have hpoly : -(1 + t ^ 2 + (t ^ 2) ^ 2 / 2 + (t ^ 2) ^ 3 / 6) ≤
        1 - 5 * t ^ 2 + 2 * t ^ 4 := by
      nlinarith [sq_nonneg (t ^ 2 - 1), sq_nonneg t]
    linarith
  · have hpoly : 1 - 5 * t ^ 2 + 2 * t ^ 4 ≤
        1 + t ^ 2 + (t ^ 2) ^ 2 / 2 + (t ^ 2) ^ 3 / 6 := by
      nlinarith [sq_nonneg (t ^ 2 - 4), sq_nonneg t]
    linarith

private lemma opNorm_twistLin_le_135 (a b c d : ℝ)
    (hsq_sum : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 ≤ 135 ^ 2) :
    ‖twistLin a b c d‖ ≤ 135 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun w ↦ ?_
  rw [twistLin_apply]
  have hsq : ‖!₂[a * w.ofLp 0 + b * w.ofLp 1, c * w.ofLp 0 + d * w.ofLp 1]‖ ^ 2 ≤
      (135 * ‖w‖) ^ 2 := by
    rw [norm_sq_E2, mul_pow, norm_sq_E2]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have hcs1 : (a * w.ofLp 0 + b * w.ofLp 1) ^ 2 ≤
        (a ^ 2 + b ^ 2) * (w.ofLp 0 ^ 2 + w.ofLp 1 ^ 2) := by
      nlinarith [sq_nonneg (a * w.ofLp 1 - b * w.ofLp 0)]
    have hcs2 : (c * w.ofLp 0 + d * w.ofLp 1) ^ 2 ≤
        (c ^ 2 + d ^ 2) * (w.ofLp 0 ^ 2 + w.ofLp 1 ^ 2) := by
      nlinarith [sq_nonneg (c * w.ofLp 1 - d * w.ofLp 0)]
    nlinarith [sq_nonneg (w.ofLp 0), sq_nonneg (w.ofLp 1)]
  have hnn : 0 ≤ 135 * ‖w‖ := by positivity
  simpa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hnn] using Real.sqrt_le_sqrt hsq

private lemma norm_fderiv_gradient_exitLoss_le (x : E2) :
    ‖fderiv ℝ (gradient exitLoss) x‖ ≤ 135 := by
  let x1 := x.ofLp 0
  let x2 := x.ofLp 1
  let r2 := x1 ^ 2 + x2 ^ 2
  let e := Real.exp (-r2)
  let s := Real.sqrt (1 + r2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (one_add_r2_pos x)
  let f0Grad0 : E2 → ℝ := fun y ↦
    (y.ofLp 0 - y.ofLp 0 ^ 3) * Real.exp (-y.ofLp 0 ^ 2) * phi0 (y.ofLp 1) +
      100 * (-2 * y.ofLp 0 * Real.exp (-y.ofLp 0 ^ 2)) * phi1 (y.ofLp 1)
  let f0Grad1 : E2 → ℝ := fun y ↦
    phi1 (y.ofLp 0) * (-2 * y.ofLp 1 * Real.exp (-y.ofLp 1 ^ 2)) +
      100 * phi0 (y.ofLp 0) * ((y.ofLp 1 - y.ofLp 1 ^ 3) * Real.exp (-y.ofLp 1 ^ 2))
  let h00_0 := (1 - 5 * x1 ^ 2 + 2 * x1 ^ 4) * Real.exp (-x1 ^ 2) * phi0 x2 +
    100 * ((4 * x1 ^ 2 - 2) * Real.exp (-x1 ^ 2)) * phi1 x2
  let h01_0 := (x1 - x1 ^ 3) * Real.exp (-x1 ^ 2) * (-2 * x2 * Real.exp (-x2 ^ 2)) +
    100 * (-2 * x1 * Real.exp (-x1 ^ 2)) * ((x2 - x2 ^ 3) * Real.exp (-x2 ^ 2))
  let h11_0 := phi1 x1 * ((4 * x2 ^ 2 - 2) * Real.exp (-x2 ^ 2)) +
    100 * phi0 x1 * ((1 - 5 * x2 ^ 2 + 2 * x2 ^ 4) * Real.exp (-x2 ^ 2))
  let h00_r := (1 / 1000 : ℝ) * (s ^ 2 - x1 ^ 2) / s ^ 3
  let h01_r := -(1 / 1000 : ℝ) * x1 * x2 / s ^ 3
  let h11_r := (1 / 1000 : ℝ) * (s ^ 2 - x2 ^ 2) / s ^ 3
  have hx0 := hasFDerivAt_twistCoord 0 x
  have hx1 := hasFDerivAt_twistCoord 1 x
  have hf0g0 : HasFDerivAt f0Grad0
      (h00_0 • EuclideanSpace.proj (𝕜 := ℝ) 0 + h01_0 • EuclideanSpace.proj (𝕜 := ℝ) 1) x := by
    have t1a := (hasDerivAt_phi1_d x1).comp_hasFDerivAt x hx0
    have t1b := (hasDerivAt_phi0 x2).comp_hasFDerivAt x hx1
    have t2a := ((hasDerivAt_phi0_d x1).comp_hasFDerivAt x hx0).const_mul 100
    have t2b := (hasDerivAt_phi1 x2).comp_hasFDerivAt x hx1
    convert (t1a.mul t1b).add (t2a.mul t2b) using 1
    · ext w; dsimp [f0Grad0, phi0, phi1]
    · ext w
      dsimp [phi0, phi1, h00_0, h01_0]
      simp only [add_apply, smul_apply, PiLp.proj_apply, smul_eq_mul]
      ring
  have hf0g1 : HasFDerivAt f0Grad1
      (h01_0 • EuclideanSpace.proj (𝕜 := ℝ) 0 + h11_0 • EuclideanSpace.proj (𝕜 := ℝ) 1) x := by
    have t1a := (hasDerivAt_phi1 x1).comp_hasFDerivAt x hx0
    have t1b := (hasDerivAt_phi0_d x2).comp_hasFDerivAt x hx1
    have t2a := ((hasDerivAt_phi0 x1).comp_hasFDerivAt x hx0).const_mul 100
    have t2b := (hasDerivAt_phi1_d x2).comp_hasFDerivAt x hx1
    convert (t1a.mul t1b).add (t2a.mul t2b) using 1
    · ext w; dsimp [f0Grad1, phi0, phi1]
    · ext w
      dsimp [phi0, phi1, h01_0, h11_0]
      simp only [add_apply, smul_apply, PiLp.proj_apply, smul_eq_mul]
      ring
  have hr_g : HasFDerivAt (fun y : E2 ↦ Real.sqrt (1 + (y.ofLp 0 ^ 2 + y.ofLp 1 ^ 2)))
      ((x1 / s) • EuclideanSpace.proj (𝕜 := ℝ) 0 +
        (x2 / s) • EuclideanSpace.proj (𝕜 := ℝ) 1) x := by
    have h_r2 : HasFDerivAt (fun y : E2 ↦ 1 + (y.ofLp 0 ^ 2 + y.ofLp 1 ^ 2))
        ((2 * x1) • EuclideanSpace.proj (𝕜 := ℝ) 0 +
          (2 * x2) • EuclideanSpace.proj (𝕜 := ℝ) 1) x := by
      convert (hasFDerivAt_const (1 : ℝ) x).add ((hx0.pow 2).add (hx1.pow 2)) using 1
      ext w; simp; ring
    convert h_r2.sqrt (one_add_r2_pos x).ne' using 1
    ext w
    simp [PiLp.proj_apply]
    field_simp [hs_pos.ne']
    ring
  have hfrg0 : HasFDerivAt (fun y : E2 ↦ (1 / 1000 : ℝ) * y.ofLp 0 /
        Real.sqrt (1 + (y.ofLp 0 ^ 2 + y.ofLp 1 ^ 2)))
      (h00_r • EuclideanSpace.proj (𝕜 := ℝ) 0 + h01_r • EuclideanSpace.proj (𝕜 := ℝ) 1) x := by
    have hinv := (hasFDerivAt_inv hs_pos.ne').comp x hr_g
    have hdiv := (hx0.const_mul (1 / 1000 : ℝ)).mul hinv
    convert hdiv using 1
    · ext y; simp [div_eq_mul_inv]
    · ext w
      simp only [add_apply, smul_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
        ContinuousLinearMap.toSpanSingleton_apply, PiLp.proj_apply, smul_eq_mul, h00_r, h01_r]
      have hs2 : s ^ 2 = 1 + x1 ^ 2 + x2 ^ 2 := by
        dsimp [s, r2]; rw [Real.sq_sqrt (one_add_r2_pos x).le]; ring
      dsimp [s, r2] at *
      field_simp [hs_pos.ne']
      linarith [hs2]
  have hfrg1 : HasFDerivAt (fun y : E2 ↦ (1 / 1000 : ℝ) * y.ofLp 1 /
        Real.sqrt (1 + (y.ofLp 0 ^ 2 + y.ofLp 1 ^ 2)))
      (h01_r • EuclideanSpace.proj (𝕜 := ℝ) 0 + h11_r • EuclideanSpace.proj (𝕜 := ℝ) 1) x := by
    have hinv := (hasFDerivAt_inv hs_pos.ne').comp x hr_g
    have hdiv := (hx1.const_mul (1 / 1000 : ℝ)).mul hinv
    convert hdiv using 1
    · ext y; simp [div_eq_mul_inv]
    · ext w
      simp only [add_apply, smul_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
        ContinuousLinearMap.toSpanSingleton_apply, PiLp.proj_apply, smul_eq_mul, h01_r, h11_r]
      have hs2 : s ^ 2 = 1 + x1 ^ 2 + x2 ^ 2 := by
        dsimp [s, r2]; rw [Real.sq_sqrt (one_add_r2_pos x).le]; ring
      dsimp [s, r2] at *
      field_simp [hs_pos.ne']
      linarith [hs2]
  have hgrad_eq : gradient exitLoss =
      fun y ↦ (f0Grad0 y - (1 / 1000 : ℝ) * y.ofLp 0 /
          Real.sqrt (1 + (y.ofLp 0 ^ 2 + y.ofLp 1 ^ 2))) • !₂[(1 : ℝ), 0] +
        (f0Grad1 y - (1 / 1000 : ℝ) * y.ofLp 1 /
          Real.sqrt (1 + (y.ofLp 0 ^ 2 + y.ofLp 1 ^ 2))) • !₂[0, (1 : ℝ)] := by
    ext y i
    rw [gradient_exitLoss_eq]
    have hexp_split : Real.exp (-(y.ofLp 0 ^ 2 + y.ofLp 1 ^ 2)) =
        Real.exp (-y.ofLp 0 ^ 2) * Real.exp (-y.ofLp 1 ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    fin_cases i
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, f0Grad0, phi0, phi1,
        Fin.zero_eta, Matrix.cons_val_zero]
      change _ = _ * (1 : ℝ) + _ * (0 : ℝ)
      rw [hexp_split]
      ring
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, f0Grad1, phi0, phi1,
        Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      change _ = _ * (0 : ℝ) + _ * (1 : ℝ)
      rw [hexp_split]
      ring
  have hfd : HasFDerivAt (gradient exitLoss)
      (twistLin (h00_0 - h00_r) (h01_0 - h01_r) (h01_0 - h01_r) (h11_0 - h11_r)) x := by
    rw [hgrad_eq]
    convert ((hf0g0.sub hfrg0).smul_const !₂[(1 : ℝ), 0]).add
      ((hf0g1.sub hfrg1).smul_const !₂[0, (1 : ℝ)]) using 1
    ext w i; fin_cases i <;> simp [twistLin_apply] <;> ring
  rw [hfd.fderiv]
  refine opNorm_twistLin_le_135 _ _ _ _ ?_
  have hb00_0 : |h00_0| ≤ 51 := by
    have h1 := abs_phi1_dd_le x1
    have h2 := abs_phi0_le x2
    have h3 := abs_phi0_dd_le x1
    have h4 := abs_phi1_le x2
    have htri := abs_add_le
      ((1 - 5 * x1 ^ 2 + 2 * x1 ^ 4) * Real.exp (-x1 ^ 2) * phi0 x2)
      (100 * ((4 * x1 ^ 2 - 2) * Real.exp (-x1 ^ 2)) * phi1 x2)
    have hm1 : |(1 - 5 * x1 ^ 2 + 2 * x1 ^ 4) * Real.exp (-x1 ^ 2) * phi0 x2| ≤ 1 := by
      rw [abs_mul]; nlinarith [abs_nonneg (phi0 x2)]
    have hm2 : |100 * ((4 * x1 ^ 2 - 2) * Real.exp (-x1 ^ 2)) * phi1 x2| ≤ 50 := by
      rw [abs_mul, abs_mul, show |(100 : ℝ)| = 100 by norm_num]
      nlinarith [abs_nonneg ((4 * x1 ^ 2 - 2) * Real.exp (-x1 ^ 2)), abs_nonneg (phi1 x2)]
    dsimp [h00_0]; linarith
  have hb01_0 : |h01_0| ≤ 101 / 2 := by
    have h1 := abs_phi1_d_le x1
    have h2 := abs_phi0_d_le x2
    have h3 := abs_phi0_d_le x1
    have h4 := abs_phi1_d_le x2
    have htri := abs_add_le
      ((x1 - x1 ^ 3) * Real.exp (-x1 ^ 2) * (-2 * x2 * Real.exp (-x2 ^ 2)))
      (100 * (-2 * x1 * Real.exp (-x1 ^ 2)) * ((x2 - x2 ^ 3) * Real.exp (-x2 ^ 2)))
    have hm1 : |(x1 - x1 ^ 3) * Real.exp (-x1 ^ 2) * (-2 * x2 * Real.exp (-x2 ^ 2))| ≤ 1 / 2 := by
      rw [abs_mul]; nlinarith [abs_nonneg (-2 * x2 * Real.exp (-x2 ^ 2))]
    have hm2 : |100 * (-2 * x1 * Real.exp (-x1 ^ 2)) *
        ((x2 - x2 ^ 3) * Real.exp (-x2 ^ 2))| ≤ 50 := by
      rw [abs_mul, abs_mul, show |(100 : ℝ)| = 100 by norm_num]
      nlinarith [abs_nonneg (-2 * x1 * Real.exp (-x1 ^ 2)),
        abs_nonneg ((x2 - x2 ^ 3) * Real.exp (-x2 ^ 2))]
    dsimp [h01_0]; linarith
  have hb11_0 : |h11_0| ≤ 201 / 2 := by
    have h1 := abs_phi1_le x1
    have h2 := abs_phi0_dd_le x2
    have h3 := abs_phi0_le x1
    have h4 := abs_phi1_dd_le x2
    have htri := abs_add_le
      (phi1 x1 * ((4 * x2 ^ 2 - 2) * Real.exp (-x2 ^ 2)))
      (100 * phi0 x1 * ((1 - 5 * x2 ^ 2 + 2 * x2 ^ 4) * Real.exp (-x2 ^ 2)))
    have hm1 : |phi1 x1 * ((4 * x2 ^ 2 - 2) * Real.exp (-x2 ^ 2))| ≤ 1 / 2 := by
      rw [abs_mul]; nlinarith [abs_nonneg (phi1 x1)]
    have hm2 : |100 * phi0 x1 * ((1 - 5 * x2 ^ 2 + 2 * x2 ^ 4) * Real.exp (-x2 ^ 2))| ≤ 100 := by
      rw [abs_mul, abs_mul, show |(100 : ℝ)| = 100 by norm_num]
      nlinarith [abs_nonneg (phi0 x1),
        abs_nonneg ((1 - 5 * x2 ^ 2 + 2 * x2 ^ 4) * Real.exp (-x2 ^ 2))]
    dsimp [h11_0]; linarith
  have hs_ge1 : 1 ≤ s := Real.one_le_sqrt.mpr (by linarith [sq_nonneg x1, sq_nonneg x2])
  have hs2_eq : s ^ 2 = 1 + x1 ^ 2 + x2 ^ 2 := by
    dsimp [s, r2]; rw [Real.sq_sqrt (one_add_r2_pos x).le]; ring
  have hb00_r : |h00_r| ≤ 1 / 1000 := by
    have hn : 0 ≤ s ^ 2 - x1 ^ 2 := by rw [hs2_eq]; linarith [sq_nonneg x2]
    have hle : s ^ 2 - x1 ^ 2 ≤ s ^ 3 := by
      have : s ^ 2 ≤ s ^ 3 := by nlinarith
      linarith [sq_nonneg x1]
    rw [abs_of_nonneg (by positivity)]
    dsimp [h00_r]
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hb11_r : |h11_r| ≤ 1 / 1000 := by
    have hn : 0 ≤ s ^ 2 - x2 ^ 2 := by rw [hs2_eq]; linarith [sq_nonneg x1]
    have hle : s ^ 2 - x2 ^ 2 ≤ s ^ 3 := by
      have : s ^ 2 ≤ s ^ 3 := by nlinarith
      linarith [sq_nonneg x2]
    rw [abs_of_nonneg (by positivity)]
    dsimp [h11_r]
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hb01_r : |h01_r| ≤ 1 / 1000 := by
    have h2 : 2 * |x1 * x2| ≤ s ^ 2 := by
      rw [hs2_eq, abs_mul]; nlinarith [sq_nonneg (|x1| - |x2|), sq_abs x1, sq_abs x2]
    have h2s : |x1 * x2| ≤ s ^ 3 := by nlinarith [abs_nonneg (x1 * x2)]
    dsimp [h01_r]
    rw [abs_div, abs_mul, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 1000),
      abs_of_pos (pow_pos hs_pos 3), div_le_iff₀ (pow_pos hs_pos 3)]
    rw [abs_mul] at h2s
    nlinarith
  have hc00 : |h00_0 - h00_r| ≤ 52 := (abs_sub _ _).trans (by linarith)
  have hc01 : |h01_0 - h01_r| ≤ 51 := (abs_sub _ _).trans (by linarith)
  have hc11 : |h11_0 - h11_r| ≤ 101 := (abs_sub _ _).trans (by linarith)
  have hs00 : (h00_0 - h00_r) ^ 2 ≤ 52 ^ 2 :=
    sq_abs (h00_0 - h00_r) ▸ pow_le_pow_left₀ (abs_nonneg _) hc00 2
  have hs01 : (h01_0 - h01_r) ^ 2 ≤ 51 ^ 2 :=
    sq_abs (h01_0 - h01_r) ▸ pow_le_pow_left₀ (abs_nonneg _) hc01 2
  have hs11 : (h11_0 - h11_r) ^ 2 ≤ 101 ^ 2 :=
    sq_abs (h11_0 - h11_r) ▸ pow_le_pow_left₀ (abs_nonneg _) hc11 2
  linarith

private lemma lipschitz_gradient_exitLoss_global (x y : E2) :
    ‖gradient exitLoss x - gradient exitLoss y‖ ≤ 135 * ‖x - y‖ :=
  convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ (contDiff_gradient_exitLoss.differentiable (by decide)).differentiableAt)
    (fun z _ ↦ norm_fderiv_gradient_exitLoss_le z)
    (Set.mem_univ y) (Set.mem_univ x)

private lemma exp_one_le_three : Real.exp (1 : ℝ) ≤ 3 := by
  have h := Real.exp_bound (x := (1 : ℝ)) (by norm_num) (n := 5) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
    Nat.factorial_two, Nat.cast_ofNat] at h
  have hf3 : (Nat.factorial 3 : ℝ) = 6 := by norm_num
  have hf4 : (Nat.factorial 4 : ℝ) = 24 := by norm_num
  have hf5 : (Nat.factorial 5 : ℝ) = 120 := by norm_num
  rw [hf3, hf4, hf5] at h
  have ha : |(1 : ℝ)| = 1 := by norm_num
  rw [ha] at h
  linarith [(abs_le.mp h).2]

private lemma inner_gradient_exitLoss_in {x : E2} (hx : ‖x‖ ≤ 996 / 1000) :
    (1 / 1000 : ℝ) * ‖x‖ ^ 2 ≤ ⟪x, gradient exitLoss x⟫ := by
  have hr2 : ‖x‖ ^ 2 ≤ (996 / 1000 : ℝ) ^ 2 := by nlinarith [norm_nonneg x]
  have hQ : ‖x‖ ^ 2 ≤ x.ofLp 0 ^ 2 + 100 * x.ofLp 1 ^ 2 := by
    rw [norm_sq_E2]; nlinarith [sq_nonneg (x.ofLp 1)]
  have hexp_ge : 1 / 3 ≤ Real.exp (-‖x‖ ^ 2) := by
    have hexp_ub : Real.exp (‖x‖ ^ 2) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith)
    have h3 : Real.exp (‖x‖ ^ 2) ≤ 3 := hexp_ub.trans exp_one_le_three
    rw [Real.exp_neg, ← one_div]
    exact (one_div_le_one_div_of_le (Real.exp_pos _) h3).trans' (by norm_num)
  have hs_ge : 1 ≤ Real.sqrt (1 + ‖x‖ ^ 2) :=
    Real.one_le_sqrt.mpr (by linarith [sq_nonneg ‖x‖])
  have h1 : (1 - (996 / 1000 : ℝ) ^ 2) * (1 / 3) * ‖x‖ ^ 2 ≤
      (1 - ‖x‖ ^ 2) * (x.ofLp 0 ^ 2 + 100 * x.ofLp 1 ^ 2) * Real.exp (-‖x‖ ^ 2) := by
    have ha : 0 ≤ 1 - (996 / 1000 : ℝ) ^ 2 := by norm_num
    have hb : 1 - (996 / 1000 : ℝ) ^ 2 ≤ 1 - ‖x‖ ^ 2 := by linarith
    have hc : ‖x‖ ^ 2 * (1 / 3 : ℝ) ≤
        (x.ofLp 0 ^ 2 + 100 * x.ofLp 1 ^ 2) * Real.exp (-‖x‖ ^ 2) :=
      mul_le_mul hQ hexp_ge (by positivity) (by positivity)
    calc (1 - (996 / 1000 : ℝ) ^ 2) * (1 / 3) * ‖x‖ ^ 2
        = (1 - (996 / 1000 : ℝ) ^ 2) * (‖x‖ ^ 2 * (1 / 3 : ℝ)) := by ring
      _ ≤ (1 - ‖x‖ ^ 2) * ((x.ofLp 0 ^ 2 + 100 * x.ofLp 1 ^ 2) * Real.exp (-‖x‖ ^ 2)) :=
          mul_le_mul hb hc (by positivity) (by linarith)
      _ = (1 - ‖x‖ ^ 2) * (x.ofLp 0 ^ 2 + 100 * x.ofLp 1 ^ 2) * Real.exp (-‖x‖ ^ 2) := by ring
  have h2 : (1 / 1000 : ℝ) * ‖x‖ ^ 2 / Real.sqrt (1 + ‖x‖ ^ 2) ≤ (1 / 1000 : ℝ) * ‖x‖ ^ 2 :=
    div_le_self (by positivity) hs_ge
  rw [inner_gradient_exitLoss]
  nlinarith

private lemma inner_gradient_exitLoss_out {x : E2} (hx : 1 ≤ ‖x‖) :
    ⟪x, gradient exitLoss x⟫ ≤ -((1 / 1000 : ℝ) * ‖x‖ ^ 2 / Real.sqrt (1 + ‖x‖ ^ 2)) := by
  rw [inner_gradient_exitLoss]
  have h1 : (1 - ‖x‖ ^ 2) * (x.ofLp 0 ^ 2 + 100 * x.ofLp 1 ^ 2) * Real.exp (-‖x‖ ^ 2) ≤ 0 := by
    have hnonpos : 1 - ‖x‖ ^ 2 ≤ 0 := by nlinarith
    have hQnn : 0 ≤ x.ofLp 0 ^ 2 + 100 * x.ofLp 1 ^ 2 := by positivity
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hnonpos hQnn)
      (Real.exp_pos _).le
  linarith

private lemma isLocalMin_exitLoss_zero : IsLocalMin exitLoss (0 : E2) := by
  have hf0 : exitLoss 0 = 0 := by simp [exitLoss]
  refine Eventually.mono (Metric.ball_mem_nhds (0 : E2) (by norm_num : (0 : ℝ) < 1 / 2)) ?_
  intro x hx
  rw [dist_zero_right] at hx
  have hr2 : x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 ≤ 1 / 4 := by
    rw [← norm_sq_E2]; nlinarith [norm_nonneg x]
  have hQ : x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 ≤ x.ofLp 0 ^ 2 + 100 * x.ofLp 1 ^ 2 := by
    nlinarith [sq_nonneg (x.ofLp 1)]
  have hexp : 3 / 4 ≤ Real.exp (-(x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2)) := by
    have h := Real.add_one_le_exp (-(x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2))
    linarith
  have hsqrt : Real.sqrt (1 + (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2)) - 1 ≤
      (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2) / 2 := by
    have hs_ge : 1 ≤ Real.sqrt (1 + (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2)) :=
      Real.one_le_sqrt.mpr (by linarith [sq_nonneg (x.ofLp 0), sq_nonneg (x.ofLp 1)])
    have hs2 : Real.sqrt (1 + (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2)) ^ 2 =
        1 + (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2) :=
      Real.sq_sqrt (one_add_r2_pos x).le
    nlinarith
  rw [hf0]
  dsimp [exitLoss]
  nlinarith

private lemma neg_second_deriv_not_localMin {g g' : ℝ → ℝ} {t0 d2 : ℝ}
    (hg_cont : Continuous g)
    (hg1 : ∀ t, HasDerivAt g (g' t) t)
    (hg2 : HasDerivAt g' d2 t0)
    (hd1 : g' t0 = 0) (hd2 : d2 < 0) : ¬ IsLocalMin g t0 := by
  intro hmin
  have hev_neg : ∀ᶠ t in 𝓝[>] t0, g' t < 0 := by
    have hslope := hg2.tendsto_slope_zero_right
    have hlt : ∀ᶠ h in 𝓝[>] (0 : ℝ), h⁻¹ • (g' (t0 + h) - g' t0) < 0 :=
      hslope.eventually (gt_mem_nhds hd2)
    have hpos : ∀ᶠ h in 𝓝[>] (0 : ℝ), (0 : ℝ) < h := eventually_mem_nhdsWithin
    have hcomp : ∀ᶠ h in 𝓝[>] (0 : ℝ), g' (t0 + h) < 0 := by
      filter_upwards [hlt, hpos] with h h1 h2
      rw [smul_eq_mul, hd1, sub_zero] at h1
      nlinarith [inv_pos.mpr h2]
    have htend : Tendsto (fun t : ℝ ↦ t - t0) (𝓝[>] t0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨((continuous_sub_right t0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).trans
          (by rw [sub_self]),
         eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun t ht ↦ sub_pos.mpr ht)⟩
    exact (htend.eventually hcomp).mono fun t ht ↦ by simpa [add_sub_cancel] using ht
  rcases (eventually_nhdsWithin_iff.mp hev_neg).exists_mem with ⟨s, hs, hneg⟩
  rcases Metric.mem_nhds_iff.mp hs with ⟨δ1, hδ1, hsub1⟩
  rcases Metric.mem_nhds_iff.mp hmin with ⟨δ2, hδ2, hsub2⟩
  let δ := min δ1 δ2 / 2
  have hδ : 0 < δ := by positivity
  have hδ_le2 : δ < δ2 := by dsimp [δ]; linarith [min_le_right δ1 δ2]
  have ht_min : g t0 ≤ g (t0 + δ) := hsub2 (by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ]
    exact hδ_le2)
  have hanti : ∀ y ∈ Ioo t0 (t0 + δ), g' y < 0 := fun y hy ↦ by
    have hδ_le1 : δ ≤ δ1 / 2 := by dsimp [δ]; linarith [min_le_left δ1 δ2]
    have hmem : y ∈ s := hsub1 (by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hy.1)]
      linarith [hy.2])
    exact hneg y hmem hy.1
  rcases exists_hasDerivAt_eq_slope g g' (lt_add_of_pos_right t0 hδ) hg_cont.continuousOn
      (fun y _ ↦ hg1 y) with ⟨c, hc, hslope⟩
  have hcd : g' c = (g (t0 + δ) - g t0) / δ := by
    rw [hslope]; congr 1; ring
  have hneg_c := hanti c hc
  rw [hcd, div_lt_iff₀ hδ, zero_mul] at hneg_c
  linarith

private lemma isLocalMin_exitLoss_iff (x : E2) : IsLocalMin exitLoss x ↔ x = 0 := by
  refine ⟨fun hmin ↦ ?_, fun hx0 ↦ hx0 ▸ isLocalMin_exitLoss_zero⟩
  by_contra hne
  have hg0 : gradient exitLoss x = 0 := by
    rw [gradient, hmin.fderiv_eq_zero, map_zero]
  rw [gradient_exitLoss_eq] at hg0
  have hc0 := congrArg (fun v : E2 ↦ v.ofLp 0) hg0
  have hc1 := congrArg (fun v : E2 ↦ v.ofLp 1) hg0
  simp only [PiLp.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hc0 hc1
  set x1 := x.ofLp 0
  set x2 := x.ofLp 1
  let r2 := x1 ^ 2 + x2 ^ 2
  let Q := x1 ^ 2 + 100 * x2 ^ 2
  let e := Real.exp (-r2)
  let s := Real.sqrt (1 + r2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (one_add_r2_pos x)
  have he_pos : 0 < e := Real.exp_pos _
  have he1_le : Real.exp (1 : ℝ) ≤ 3 := exp_one_le_three
  have h_not_both : ¬ (x1 ≠ 0 ∧ x2 ≠ 0) := by
    rintro ⟨hx1, hx2⟩
    have hc0_eq : x1 * ((1 - Q) * e - (1 / 1000 : ℝ) / s) = 0 := by
      convert hc0 using 1; dsimp [x1, x2, r2, Q, e, s]; ring
    have hc1_eq : x2 * ((100 - Q) * e - (1 / 1000 : ℝ) / s) = 0 := by
      convert hc1 using 1; dsimp [x1, x2, r2, Q, e, s]; ring
    have hq0 : (1 - Q) * e = (1 / 1000 : ℝ) / s := by
      rcases mul_eq_zero.mp hc0_eq with h | h <;> [exact absurd h hx1; linarith]
    have hq1 : (100 - Q) * e = (1 / 1000 : ℝ) / s := by
      rcases mul_eq_zero.mp hc1_eq with h | h <;> [exact absurd h hx2; linarith]
    have hdiff : 99 * e = 0 := by linarith
    linarith [he_pos]
  by_cases hx2 : x2 = 0
  · have hx1 : x1 ≠ 0 := fun h ↦ hne (by ext i; fin_cases i <;> simp [x1, x2, h, hx2])
    have hx2' : x.ofLp 1 = 0 := hx2
    have heq : (1 - x1 ^ 2) * Real.exp (-x1 ^ 2) = (1 / 1000 : ℝ) / Real.sqrt (1 + x1 ^ 2) := by
      have hmul : x1 * ((1 - x1 ^ 2) * Real.exp (-x1 ^ 2) -
          (1 / 1000 : ℝ) / Real.sqrt (1 + x1 ^ 2)) = 0 := by
        convert hc0 using 1
        rw [hx2]
        ring_nf
      rcases mul_eq_zero.mp hmul with h | h <;> [exact absurd h hx1; linarith]
    have hx1_sq_lt : x1 ^ 2 < 1 := by
      have hrhs : 0 < (1 / 1000 : ℝ) / Real.sqrt (1 + x1 ^ 2) :=
        div_pos (by norm_num) (Real.sqrt_pos.mpr (by positivity))
      nlinarith [Real.exp_pos (-x1 ^ 2)]
    let g : ℝ → ℝ := fun t ↦ exitLoss !₂[t, 0]
    let g' : ℝ → ℝ := fun t ↦
      (t - t ^ 3) * Real.exp (-t ^ 2) - (1 / 1000 : ℝ) * t / Real.sqrt (1 + t ^ 2)
    have hmap_cont : Continuous (fun t : ℝ ↦ (!₂[t, 0] : E2)) := by
      have heq_vec : (fun t : ℝ ↦ (!₂[t, 0] : E2)) = fun t ↦ t • !₂[(1 : ℝ), 0] := by
        ext t i; fin_cases i <;> simp
      rw [heq_vec]
      exact continuous_id.smul continuous_const
    have hg_min : IsLocalMin g x1 := by
      have hx_eq : !₂[x1, 0] = x := by ext i; fin_cases i <;> simp [x1, x2, hx2]
      have hmin' : IsLocalMin exitLoss !₂[x1, 0] := hx_eq.symm ▸ hmin
      exact hmap_cont.continuousAt.tendsto.eventually hmin'
    have hg_cont : Continuous g := contDiff_exitLoss.continuous.comp hmap_cont
    have hg_eq : g = fun t ↦ phi1 t - (1 / 1000 : ℝ) * (Real.sqrt (1 + t ^ 2) - 1) := by
      ext t; simp [g, exitLoss, phi1]
    have hgd1 : ∀ t : ℝ, HasDerivAt g (g' t) t := by
      intro t
      rw [hg_eq]
      have hsq : HasDerivAt (fun u : ℝ ↦ Real.sqrt (1 + u ^ 2))
          (t / Real.sqrt (1 + t ^ 2)) t := by
        have hs' : 0 < 1 + t ^ 2 := by positivity
        convert ((hasDerivAt_const t (1 : ℝ)).add ((hasDerivAt_id' t).pow 2)).sqrt hs'.ne'
          using 1
        simp; ring
      convert (hasDerivAt_phi1 t).sub ((hsq.sub_const 1).const_mul (1 / 1000 : ℝ)) using 1
      dsimp [g']; ring
    have hgd2 : HasDerivAt g'
        ((1 - 5 * x1 ^ 2 + 2 * x1 ^ 4) * Real.exp (-x1 ^ 2) -
          (1 / 1000 : ℝ) / (Real.sqrt (1 + x1 ^ 2)) ^ 3) x1 := by
      have hs' : 0 < 1 + x1 ^ 2 := by positivity
      have hsq : HasDerivAt (fun u : ℝ ↦ Real.sqrt (1 + u ^ 2))
          (x1 / Real.sqrt (1 + x1 ^ 2)) x1 := by
        convert ((hasDerivAt_const x1 (1 : ℝ)).add ((hasDerivAt_id' x1).pow 2)).sqrt hs'.ne'
          using 1
        simp; ring
      have hq := ((hasDerivAt_id' x1).const_mul (1 / 1000 : ℝ)).div hsq
        (Real.sqrt_pos.mpr hs').ne'
      convert (hasDerivAt_phi1_d x1).sub hq using 1
      have hsx := Real.sqrt_pos.mpr hs'
      have hs2 : Real.sqrt (1 + x1 ^ 2) ^ 2 = 1 + x1 ^ 2 := Real.sq_sqrt hs'.le
      have hs3 : Real.sqrt (1 + x1 ^ 2) ^ 3 = (1 + x1 ^ 2) * Real.sqrt (1 + x1 ^ 2) := by
        rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ, hs2]
      field_simp [hsx.ne']
      simp only [hs3, hs2]
      ring
    have hd1_0 : g' x1 = 0 := by
      have hid : (x1 - x1 ^ 3) * Real.exp (-x1 ^ 2) -
          (1 / 1000 : ℝ) * x1 / Real.sqrt (1 + x1 ^ 2) =
          x1 * ((1 - x1 ^ 2) * Real.exp (-x1 ^ 2) -
            (1 / 1000 : ℝ) / Real.sqrt (1 + x1 ^ 2)) := by ring
      dsimp [g']
      rw [hid, heq, sub_self, mul_zero]
    have hd2_neg : (1 - 5 * x1 ^ 2 + 2 * x1 ^ 4) * Real.exp (-x1 ^ 2) -
        (1 / 1000 : ℝ) / (Real.sqrt (1 + x1 ^ 2)) ^ 3 < 0 := by
      have hexp_ge : 1 / 3 ≤ Real.exp (-x1 ^ 2) := by
        have hub : Real.exp (x1 ^ 2) ≤ Real.exp 1 := Real.exp_le_exp.mpr hx1_sq_lt.le
        have h3 : Real.exp (x1 ^ 2) ≤ 3 := hub.trans he1_le
        rw [Real.exp_neg, ← one_div]
        exact (one_div_le_one_div_of_le (Real.exp_pos _) h3).trans' (by norm_num)
      have hs1 : 1 ≤ Real.sqrt (1 + x1 ^ 2) := Real.one_le_sqrt.mpr (by linarith [sq_nonneg x1])
      have hs3_pos : 0 < Real.sqrt (1 + x1 ^ 2) ^ 3 :=
        pow_pos (Real.sqrt_pos.mpr (by positivity)) 3
      have ha : (1 - 5 * x1 ^ 2 + 2 * x1 ^ 4) * Real.exp (-x1 ^ 2) =
          (1 / 1000 : ℝ) / Real.sqrt (1 + x1 ^ 2) -
            2 * x1 ^ 2 * (2 - x1 ^ 2) * Real.exp (-x1 ^ 2) := by
        rw [← heq]; ring
      have hb : (1 / 1000 : ℝ) / Real.sqrt (1 + x1 ^ 2) -
          (1 / 1000 : ℝ) / Real.sqrt (1 + x1 ^ 2) ^ 3 ≤ (1 / 1000 : ℝ) * x1 ^ 2 := by
        have hs2 : Real.sqrt (1 + x1 ^ 2) ^ 2 = 1 + x1 ^ 2 := Real.sq_sqrt (by positivity)
        have hdiff : (1 / 1000 : ℝ) / Real.sqrt (1 + x1 ^ 2) -
            (1 / 1000 : ℝ) / Real.sqrt (1 + x1 ^ 2) ^ 3 =
            (1 / 1000 : ℝ) * x1 ^ 2 / Real.sqrt (1 + x1 ^ 2) ^ 3 := by
          field_simp [hs3_pos.ne']
          rw [hs2]; ring
        rw [hdiff]
        exact div_le_self (by positivity) (by nlinarith)
      have hc : (2 / 3 : ℝ) * x1 ^ 2 ≤ 2 * x1 ^ 2 * (2 - x1 ^ 2) * Real.exp (-x1 ^ 2) := by
        have h1 : 1 ≤ 2 - x1 ^ 2 := by linarith only [hx1_sq_lt]
        have h2 : (1 / 3 : ℝ) ≤ (2 - x1 ^ 2) * Real.exp (-x1 ^ 2) := by nlinarith only [h1, hexp_ge]
        calc (2 / 3 : ℝ) * x1 ^ 2 = 2 * x1 ^ 2 * (1 / 3) := by ring
          _ ≤ 2 * x1 ^ 2 * ((2 - x1 ^ 2) * Real.exp (-x1 ^ 2)) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = 2 * x1 ^ 2 * (2 - x1 ^ 2) * Real.exp (-x1 ^ 2) := by ring
      have hx1_pos : 0 < x1 ^ 2 := sq_pos_of_ne_zero hx1
      linarith only [ha, hb, hc, hx1_pos]
    exact neg_second_deriv_not_localMin hg_cont hgd1 hgd2 hd1_0 hd2_neg hg_min
  · have hx1 : x1 = 0 := by_contra fun hn ↦ h_not_both ⟨hn, hx2⟩
    have hx1' : x.ofLp 0 = 0 := hx1
    have heq : 100 * (1 - x2 ^ 2) * Real.exp (-x2 ^ 2) =
        (1 / 1000 : ℝ) / Real.sqrt (1 + x2 ^ 2) := by
      have hmul : x2 * (100 * (1 - x2 ^ 2) * Real.exp (-x2 ^ 2) -
          (1 / 1000 : ℝ) / Real.sqrt (1 + x2 ^ 2)) = 0 := by
        convert hc1 using 1
        rw [hx1]
        ring_nf
      rcases mul_eq_zero.mp hmul with h | h <;> [exact absurd h hx2; linarith]
    have hx2_sq_lt : x2 ^ 2 < 1 := by
      have hrhs : 0 < (1 / 1000 : ℝ) / Real.sqrt (1 + x2 ^ 2) :=
        div_pos (by norm_num) (Real.sqrt_pos.mpr (by positivity))
      nlinarith [Real.exp_pos (-x2 ^ 2)]
    let g : ℝ → ℝ := fun t ↦ exitLoss !₂[0, t]
    let g' : ℝ → ℝ := fun t ↦
      100 * (t - t ^ 3) * Real.exp (-t ^ 2) - (1 / 1000 : ℝ) * t / Real.sqrt (1 + t ^ 2)
    have hmap_cont : Continuous (fun t : ℝ ↦ (!₂[0, t] : E2)) := by
      have heq_vec : (fun t : ℝ ↦ (!₂[0, t] : E2)) = fun t ↦ t • !₂[0, (1 : ℝ)] := by
        ext t i; fin_cases i <;> simp
      rw [heq_vec]
      exact continuous_id.smul continuous_const
    have hg_min : IsLocalMin g x2 := by
      have hx_eq : !₂[0, x2] = x := by ext i; fin_cases i <;> simp [x1, x2, hx1]
      have hmin' : IsLocalMin exitLoss !₂[0, x2] := hx_eq.symm ▸ hmin
      exact hmap_cont.continuousAt.tendsto.eventually hmin'
    have hg_cont : Continuous g := contDiff_exitLoss.continuous.comp hmap_cont
    have hg_eq : g = fun t ↦ 100 * phi1 t - (1 / 1000 : ℝ) * (Real.sqrt (1 + t ^ 2) - 1) := by
      ext t; simp [g, exitLoss, phi1]; ring
    have hgd1 : ∀ t : ℝ, HasDerivAt g (g' t) t := by
      intro t
      rw [hg_eq]
      have hsq : HasDerivAt (fun u : ℝ ↦ Real.sqrt (1 + u ^ 2))
          (t / Real.sqrt (1 + t ^ 2)) t := by
        have hs' : 0 < 1 + t ^ 2 := by positivity
        convert ((hasDerivAt_const t (1 : ℝ)).add ((hasDerivAt_id' t).pow 2)).sqrt hs'.ne'
          using 1
        simp; ring
      convert ((hasDerivAt_phi1 t).const_mul 100).sub
        ((hsq.sub_const 1).const_mul (1 / 1000 : ℝ)) using 1
      dsimp [g']; ring
    have hgd2 : HasDerivAt g'
        (100 * (1 - 5 * x2 ^ 2 + 2 * x2 ^ 4) * Real.exp (-x2 ^ 2) -
          (1 / 1000 : ℝ) / (Real.sqrt (1 + x2 ^ 2)) ^ 3) x2 := by
      have hs' : 0 < 1 + x2 ^ 2 := by positivity
      have hsq : HasDerivAt (fun u : ℝ ↦ Real.sqrt (1 + u ^ 2))
          (x2 / Real.sqrt (1 + x2 ^ 2)) x2 := by
        convert ((hasDerivAt_const x2 (1 : ℝ)).add ((hasDerivAt_id' x2).pow 2)).sqrt hs'.ne'
          using 1
        simp; ring
      have hq := ((hasDerivAt_id' x2).const_mul (1 / 1000 : ℝ)).div hsq
        (Real.sqrt_pos.mpr hs').ne'
      convert ((hasDerivAt_phi1_d x2).const_mul 100).sub hq using 1
      · ext y; dsimp [g']; ring
      · have hsx := Real.sqrt_pos.mpr hs'
        have hs2 : Real.sqrt (1 + x2 ^ 2) ^ 2 = 1 + x2 ^ 2 := Real.sq_sqrt hs'.le
        have hs3 : Real.sqrt (1 + x2 ^ 2) ^ 3 = (1 + x2 ^ 2) * Real.sqrt (1 + x2 ^ 2) := by
          rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ, hs2]
        field_simp [hsx.ne']
        simp only [hs3, hs2]
        ring
    have hd1_0 : g' x2 = 0 := by
      have hid : 100 * (x2 - x2 ^ 3) * Real.exp (-x2 ^ 2) -
          (1 / 1000 : ℝ) * x2 / Real.sqrt (1 + x2 ^ 2) =
          x2 * (100 * (1 - x2 ^ 2) * Real.exp (-x2 ^ 2) -
            (1 / 1000 : ℝ) / Real.sqrt (1 + x2 ^ 2)) := by ring
      dsimp [g']
      rw [hid, heq, sub_self, mul_zero]
    have hd2_neg : 100 * (1 - 5 * x2 ^ 2 + 2 * x2 ^ 4) * Real.exp (-x2 ^ 2) -
        (1 / 1000 : ℝ) / (Real.sqrt (1 + x2 ^ 2)) ^ 3 < 0 := by
      have hexp_ge : 1 / 3 ≤ Real.exp (-x2 ^ 2) := by
        have hub : Real.exp (x2 ^ 2) ≤ Real.exp 1 := Real.exp_le_exp.mpr hx2_sq_lt.le
        have h3 : Real.exp (x2 ^ 2) ≤ 3 := hub.trans he1_le
        rw [Real.exp_neg, ← one_div]
        exact (one_div_le_one_div_of_le (Real.exp_pos _) h3).trans' (by norm_num)
      have hs1 : 1 ≤ Real.sqrt (1 + x2 ^ 2) := Real.one_le_sqrt.mpr (by linarith [sq_nonneg x2])
      have hs3_pos : 0 < Real.sqrt (1 + x2 ^ 2) ^ 3 :=
        pow_pos (Real.sqrt_pos.mpr (by positivity)) 3
      have ha : 100 * (1 - 5 * x2 ^ 2 + 2 * x2 ^ 4) * Real.exp (-x2 ^ 2) =
          (1 / 1000 : ℝ) / Real.sqrt (1 + x2 ^ 2) -
            200 * x2 ^ 2 * (2 - x2 ^ 2) * Real.exp (-x2 ^ 2) := by
        rw [← heq]; ring
      have hb : (1 / 1000 : ℝ) / Real.sqrt (1 + x2 ^ 2) -
          (1 / 1000 : ℝ) / Real.sqrt (1 + x2 ^ 2) ^ 3 ≤ (1 / 1000 : ℝ) * x2 ^ 2 := by
        have hs2 : Real.sqrt (1 + x2 ^ 2) ^ 2 = 1 + x2 ^ 2 := Real.sq_sqrt (by positivity)
        have hdiff : (1 / 1000 : ℝ) / Real.sqrt (1 + x2 ^ 2) -
            (1 / 1000 : ℝ) / Real.sqrt (1 + x2 ^ 2) ^ 3 =
            (1 / 1000 : ℝ) * x2 ^ 2 / Real.sqrt (1 + x2 ^ 2) ^ 3 := by
          field_simp [hs3_pos.ne']
          rw [hs2]; ring
        rw [hdiff]
        exact div_le_self (by positivity) (by nlinarith)
      have hc : (200 / 3 : ℝ) * x2 ^ 2 ≤ 200 * x2 ^ 2 * (2 - x2 ^ 2) * Real.exp (-x2 ^ 2) := by
        have h1 : 1 ≤ 2 - x2 ^ 2 := by linarith only [hx2_sq_lt]
        have h2 : (1 / 3 : ℝ) ≤ (2 - x2 ^ 2) * Real.exp (-x2 ^ 2) := by nlinarith only [h1, hexp_ge]
        calc (200 / 3 : ℝ) * x2 ^ 2 = 200 * x2 ^ 2 * (1 / 3) := by ring
          _ ≤ 200 * x2 ^ 2 * ((2 - x2 ^ 2) * Real.exp (-x2 ^ 2)) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = 200 * x2 ^ 2 * (2 - x2 ^ 2) * Real.exp (-x2 ^ 2) := by ring
      have hx2_pos : 0 < x2 ^ 2 := sq_pos_of_ne_zero hx2
      linarith only [ha, hb, hc, hx2_pos]
    exact neg_second_deriv_not_localMin hg_cont hgd1 hgd2 hd1_0 hd2_neg hg_min

/-- Verification of `LocalMinimaNeighborhood` for `exitLoss` on
`Metric.thickening (996 / 1000) {(0, 0)}`. -/
theorem localMinimaNeighborhood_exitLoss :
    LocalMinimaNeighborhood exitLoss
      (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : EuclideanSpace ℝ (Fin 2)))
      {(0 : EuclideanSpace ℝ (Fin 2))} (996 / 1000) (1 / 100000000) where
  zeta_pos := by norm_num
  alpha_pos := by norm_num
  xStar_nonempty := ⟨0, Set.mem_singleton 0⟩
  gradient_eq_zero_of_mem x hx := by
    rw [Set.mem_singleton_iff.mp hx, gradient_exitLoss_eq]
    ext i; fin_cases i <;> simp
  contDiffOn_f := (contDiff_exitLoss.of_le (by simp)).contDiffOn
  contDiffOn_Phi := contDiff_const.contDiffOn
  Phi_mem_xStar _ _ := Set.mem_singleton 0
  Phi_idem _ _ := rfl
  Phi_eq_self_of_mem x hx := (Set.mem_singleton_iff.mp hx).symm
  gradientFlow_in_neighborhood x hx := by
    rw [Metric.thickening_singleton, Metric.mem_ball, dist_zero_right] at hx
    have hV_lip : LipschitzWith 135 (fun z : E2 ↦ -gradient exitLoss z) := by
      refine LipschitzWith.of_dist_le_mul fun z w ↦ ?_
      rw [dist_neg_neg, dist_eq_norm, dist_eq_norm, NNReal.coe_ofNat]
      exact lipschitz_gradient_exitLoss_global z w
    let V : E2 → E2 := fun z ↦ -gradient exitLoss z
    let γ : ℝ → E2 := ODE.globalSolution V hV_lip x
    have hγ0 : γ 0 = x := ODE.globalSolution_zero V hV_lip x
    have hγ_ode : ∀ t : ℝ, HasDerivAt γ (V (γ t)) t := ODE.hasDerivAt_globalSolution V hV_lip x
    have hγ_cont : Continuous γ := ODE.continuous_globalSolution_apply V hV_lip x
    have hball_invariant : ∀ t ≥ 0, ‖γ t‖ < 996 / 1000 := by
      let r : ℝ := (‖x‖ + 996 / 1000) / 2
      have hxr : ‖x‖ < r := by dsimp [r]; linarith
      have hrζ : r < 996 / 1000 := by dsimp [r]; linarith
      have hle_r : ∀ t ≥ 0, ‖γ t‖ ≤ r := by
        by_contra hnot
        push Not at hnot
        rcases hnot with ⟨T, hT0, hT⟩
        let K : Set ℝ := Icc 0 T ∩ {t | r ≤ ‖γ t‖}
        have hK_ne : K.Nonempty := ⟨T, ⟨⟨hT0, le_rfl⟩, hT.le⟩⟩
        have hK_cp : IsCompact K :=
          isCompact_Icc.inter_right (isClosed_le continuous_const hγ_cont.norm)
        let t0 := sInf K
        have ht0_mem : t0 ∈ K := hK_cp.sInf_mem hK_ne
        have ht0_ge0 : 0 ≤ t0 := ht0_mem.1.1
        have ht0_pos : 0 < t0 := lt_of_le_of_ne ht0_ge0 fun h0 ↦ by
          have hmem : r ≤ ‖γ t0‖ := ht0_mem.2
          rw [← h0, hγ0] at hmem
          linarith
        have ht0_le : ∀ s ∈ Ico 0 t0, ‖γ s‖ < r := fun s hs ↦ by
          by_contra hs_ge
          have hmem : s ∈ K := ⟨⟨hs.1, hs.2.le.trans ht0_mem.1.2⟩, not_lt.mp hs_ge⟩
          exact absurd (csInf_le hK_cp.bddBelow hmem) (not_le.mpr hs.2)
        have h_all : ∀ s ∈ Icc 0 t0, ‖γ s‖ ≤ r := fun s hs ↦ by
          rcases eq_or_lt_of_le hs.2 with rfl | hlt
          · by_contra hgt
            push Not at hgt
            have hev : ∀ᶠ u in 𝓝 t0, r < ‖γ u‖ :=
              hγ_cont.norm.continuousAt.eventually (lt_mem_nhds hgt)
            rcases (Metric.mem_nhds_iff.mp hev) with ⟨δ, hδ_pos, hδ_sub⟩
            let u := max 0 (t0 - δ / 2)
            have hu_mem : u ∈ Ico 0 t0 :=
              ⟨le_max_left _ _, by dsimp [u]; exact max_lt ht0_pos (by linarith)⟩
            have hu_dist : dist u t0 < δ := by
              rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hu_mem.2)]
              dsimp [u]; linarith [le_max_right (0 : ℝ) (t0 - δ / 2)]
            exact absurd (hδ_sub hu_dist) (not_lt.mpr (ht0_le u hu_mem).le)
          · exact (ht0_le s ⟨hs.1, hlt⟩).le
        have h_anti : AntitoneOn (fun t : ℝ ↦ ‖γ t‖ ^ 2) (Icc 0 t0) := by
          refine antitoneOn_of_deriv_nonpos (convex_Icc 0 t0)
            ((hγ_cont.norm.pow 2).continuousOn) ?_ ?_
          · rw [interior_Icc]
            exact fun t _ ↦ ((hγ_ode t).norm_sq).differentiableAt.differentiableWithinAt
          · rw [interior_Icc]
            intro t ht
            rw [((hγ_ode t).norm_sq).deriv]
            have ht_le : ‖γ t‖ ≤ 996 / 1000 :=
              (h_all t ⟨ht.1.le, ht.2.le⟩).trans hrζ.le
            have hg := inner_gradient_exitLoss_in ht_le
            dsimp [V]
            rw [inner_neg_right]
            nlinarith [sq_nonneg ‖γ t‖]
        have hsq : ‖γ t0‖ ^ 2 ≤ ‖γ 0‖ ^ 2 :=
          h_anti ⟨le_rfl, ht0_ge0⟩ ⟨ht0_ge0, le_rfl⟩ ht0_ge0
        rw [hγ0] at hsq
        have hr_le : r ≤ ‖γ t0‖ := ht0_mem.2
        nlinarith [norm_nonneg x, norm_nonneg (γ t0)]
      exact fun t ht ↦ (hle_r t ht).trans_lt hrζ
    have hγ_ball : ∀ t ≥ 0, γ t ∈ Metric.ball (0 : E2) (996 / 1000) := fun t ht ↦ by
      rw [Metric.mem_ball, dist_zero_right]
      exact hball_invariant t ht
    refine ⟨γ, hγ0, fun t _ ↦ hγ_ode t,
      fun t ht ↦ by simpa [Metric.thickening_singleton] using hγ_ball t ht, ?_⟩
    let ψ : ℝ → ℝ := fun t ↦ ‖γ t‖ ^ 2 * Real.exp ((1 / 500 : ℝ) * t)
    have hψ_anti : AntitoneOn ψ (Ici 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
        (((hγ_cont.norm.pow 2).mul
          (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn) ?_ ?_
      · rw [interior_Ici]
        intro t _
        exact (((hγ_ode t).norm_sq).mul
          (((hasDerivAt_id' t).const_mul (1 / 500 : ℝ)).exp)).differentiableAt
          |>.differentiableWithinAt
      · rw [interior_Ici]
        intro t ht
        have ht' : (0 : ℝ) < t := by simpa [interior_Ici] using ht
        have hd : HasDerivAt ψ
            (2 * ⟪γ t, V (γ t)⟫ * Real.exp ((1 / 500 : ℝ) * t) +
              ‖γ t‖ ^ 2 * (Real.exp ((1 / 500 : ℝ) * t) * (1 / 500 * 1))) t :=
          (((hγ_ode t).norm_sq).mul
            (((hasDerivAt_id' t).const_mul (1 / 500 : ℝ)).exp)).congr_of_eventuallyEq
            (Eventually.of_forall fun _ ↦ rfl)
        rw [hd.deriv]
        have hg := inner_gradient_exitLoss_in (hball_invariant t ht'.le).le
        have hexp : 0 ≤ Real.exp ((1 / 500 : ℝ) * t) := (Real.exp_pos _).le
        have hid_d : 2 * ⟪γ t, V (γ t)⟫ * Real.exp ((1 / 500 : ℝ) * t) +
            ‖γ t‖ ^ 2 * (Real.exp ((1 / 500 : ℝ) * t) * (1 / 500 * 1)) =
            (2 * ⟪γ t, -gradient exitLoss (γ t)⟫ + (1 / 500 : ℝ) * ‖γ t‖ ^ 2) *
              Real.exp ((1 / 500 : ℝ) * t) := by
          simp only [V]; ring
        rw [hid_d]
        refine mul_nonpos_of_nonpos_of_nonneg ?_ hexp
        rw [inner_neg_right]; linarith
    have hbound : ∀ t ≥ 0, ‖γ t‖ ^ 2 ≤ ‖x‖ ^ 2 * Real.exp (-(1 / 500 : ℝ) * t) := fun t ht ↦ by
      have hle : ψ t ≤ ψ 0 := hψ_anti (show (0 : ℝ) ∈ Ici 0 from le_rfl) ht ht
      simp only [ψ, hγ0, mul_zero, Real.exp_zero, mul_one] at hle
      rw [neg_mul, Real.exp_neg]
      exact (le_mul_inv_iff₀ (Real.exp_pos _)).mpr hle
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hexp0 : Tendsto (fun t : ℝ ↦ Real.sqrt (‖x‖ ^ 2 * Real.exp (-(1 / 500 : ℝ) * t)))
        atTop (𝓝 0) := by
      have hlin : Tendsto (fun t : ℝ ↦ -(1 / 500 : ℝ) * t) atTop atBot :=
        tendsto_id.const_mul_atTop_of_neg (by norm_num)
      have hmul : Tendsto (fun t : ℝ ↦ ‖x‖ ^ 2 * Real.exp (-(1 / 500 : ℝ) * t)) atTop (𝓝 0) := by
        simpa using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp hlin)
      have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hmul
      simpa only [Function.comp_def, Real.sqrt_zero] using hsqrt
    filter_upwards [(hexp0.eventually (gt_mem_nhds hε)), eventually_ge_atTop (0 : ℝ)]
      with t hlt ht
    have hsq : ‖γ t‖ ≤ Real.sqrt (‖x‖ ^ 2 * Real.exp (-(1 / 500 : ℝ) * t)) := by
      simpa [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt (hbound t ht)
    simpa [dist_zero_right] using hsq.trans_lt hlt
  local_pl x hx := by
    rw [Metric.thickening_singleton, Metric.mem_ball, dist_zero_right] at hx
    have hf0 : exitLoss 0 = 0 := by simp [exitLoss]
    rw [hf0, sub_zero]
    by_cases hx0 : x = 0
    · simp [hx0, exitLoss, gradient_exitLoss_eq]
    · have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      have hg := inner_gradient_exitLoss_in hx.le
      have hcs : ⟪x, gradient exitLoss x⟫ ≤ ‖x‖ * ‖gradient exitLoss x‖ :=
        real_inner_le_norm x _
      have hgrad_lb : (1 / 1000 : ℝ) * ‖x‖ ≤ ‖gradient exitLoss x‖ := by
        nlinarith [mul_le_mul_of_nonneg_left hcs (inv_pos.mpr hnorm_pos).le]
      have hf_ub : exitLoss x ≤ 50 * ‖x‖ ^ 2 := by
        have hQ : x.ofLp 0 ^ 2 + 100 * x.ofLp 1 ^ 2 ≤ 100 * ‖x‖ ^ 2 := by
          rw [norm_sq_E2]; nlinarith [sq_nonneg (x.ofLp 0)]
        have hexp : Real.exp (-(x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2)) ≤ 1 := by
          rw [Real.exp_le_one_iff]; linarith [sq_nonneg (x.ofLp 0), sq_nonneg (x.ofLp 1)]
        have hsqrt : 0 ≤ Real.sqrt (1 + (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2)) - 1 := by
          have hsq_ge : 1 ≤ Real.sqrt (1 + (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2)) :=
            Real.one_le_sqrt.mpr (by linarith [sq_nonneg (x.ofLp 0), sq_nonneg (x.ofLp 1)])
          linarith
        dsimp [exitLoss]
        nlinarith
      have hsq_lb : (1 / 1000000 : ℝ) * ‖x‖ ^ 2 ≤ ‖gradient exitLoss x‖ ^ 2 := by
        nlinarith [norm_nonneg x, norm_nonneg (gradient exitLoss x)]
      calc exitLoss x ≤ 50 * ‖x‖ ^ 2 := hf_ub
        _ ≤ 50000000 * ‖gradient exitLoss x‖ ^ 2 := by linarith
        _ = (1 / (2 * (1 / 100000000))) * ‖gradient exitLoss x‖ ^ 2 := by norm_num

/-- Uniform `SmoothnessBounds` witness for `exitLoss` on `Metric.thickening (996 / 1000) {(0, 0)}`
with `beta = 135` (which also holds globally on `ℝ²`). -/
def smoothnessBoundsExitLoss :
    SmoothnessBounds exitLoss
      (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : EuclideanSpace ℝ (Fin 2)))
      {(0 : EuclideanSpace ℝ (Fin 2))} (996 / 1000) :=
  let g_cd : ContDiff ℝ ∞ (gradient exitLoss) := contDiff_gradient_exitLoss
  let h3_bdd : BddAbove ((fun x : E2 ↦ ‖fderiv ℝ (fderiv ℝ (gradient exitLoss)) x‖) ''
      Metric.closedBall 0 1) :=
    (isCompact_closedBall (0 : E2) 1).bddAbove_image
      ((g_cd.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞)
        (by simp)).continuous.norm.continuousOn
  let h4_bdd : BddAbove ((fun x : E2 ↦ ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (gradient exitLoss))) x‖) ''
      Metric.closedBall 0 1) :=
    (isCompact_closedBall (0 : E2) 1).bddAbove_image
      (((g_cd.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞)
        (by simp)).fderiv_right (m := ∞) (by simp)).continuous.norm.continuousOn
  let B3 : ℝ := max 1 (sSup ((fun x : E2 ↦ ‖fderiv ℝ (fderiv ℝ (gradient exitLoss)) x‖) ''
      Metric.closedBall 0 1))
  let B4 : ℝ := max 1 (sSup ((fun x : E2 ↦
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (gradient exitLoss))) x‖) '' Metric.closedBall 0 1))
  { beta := 135
    beta_pos := by norm_num
    lipschitz_gradient x _ y _ := lipschitz_gradient_exitLoss_global x y
    boundDPhi := 1
    bound_dPhi_pos := one_pos
    norm_fderiv_Phi_le _ _ := by simp
    boundD2Phi := 1
    bound_d2Phi_pos := one_pos
    lipschitz_fderiv_Phi _ _ _ _ := by simp [norm_nonneg]
    boundD3f := B3
    bound_d3f_pos := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    norm_fderiv2_gradient_le x hx := by
      rw [Metric.thickening_singleton, Metric.mem_ball, dist_zero_right] at hx
      exact (le_csSup h3_bdd ⟨x, Metric.mem_closedBall.mpr
        (by rw [dist_zero_right]; linarith), rfl⟩).trans (le_max_right _ _)
    boundD4f := B4
    bound_d4f_pos := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    lipschitz_fderiv2_gradient x hx y hy := by
      rw [Metric.thickening_singleton, Metric.mem_ball, dist_zero_right] at hx hy
      exact (convex_closedBall (0 : E2) 1).norm_image_sub_le_of_norm_fderiv_le
        (fun z _ ↦ (((g_cd.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞)
          (by simp)).differentiable (by decide)).differentiableAt)
        (fun z hz ↦ (le_csSup h4_bdd ⟨z, hz, rfl⟩).trans (le_max_right _ _))
        (Metric.mem_closedBall.mpr (by rw [dist_zero_right]; linarith))
        (Metric.mem_closedBall.mpr (by rw [dist_zero_right]; linarith)) }

private theorem smoothnessBoundsExitLoss_beta : smoothnessBoundsExitLoss.beta = 135 := rfl

private lemma norm_gradient_exitLoss_gt_of_one_le {x : E2} (hx : 1 ≤ ‖x‖) :
    (1 / 2000 : ℝ) < ‖gradient exitLoss x‖ := by
  have h1 := inner_gradient_exitLoss_out hx
  have hcs : -⟪x, gradient exitLoss x⟫ ≤ ‖x‖ * ‖gradient exitLoss x‖ := by
    have := real_inner_le_norm (-x) (gradient exitLoss x)
    simpa [inner_neg_left, norm_neg] using this
  have hsq : 1 + ‖x‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 := by nlinarith
  have hs_le : Real.sqrt (1 + ‖x‖ ^ 2) ≤ 2 * ‖x‖ := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  have hs_pos : 0 < Real.sqrt (1 + ‖x‖ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hlb : (1 / 2000 : ℝ) * ‖x‖ < (1 / 1000 : ℝ) * ‖x‖ ^ 2 / Real.sqrt (1 + ‖x‖ ^ 2) := by
    rw [lt_div_iff₀ hs_pos]
    have hlt_s : Real.sqrt (1 + ‖x‖ ^ 2) < 2 * ‖x‖ :=
      (Real.sqrt_lt' (by positivity)).mpr (by nlinarith)
    nlinarith [norm_nonneg x]
  have hn_pos : 0 < ‖x‖ := by linarith
  have h2 : (1 / 2000 : ℝ) * ‖x‖ < ‖x‖ * ‖gradient exitLoss x‖ := by linarith
  nlinarith

private lemma not_isGradientFlowLimit_of_one_le {x xStar : E2} (hx : 1 ≤ ‖x‖) :
    ¬ IsGradientFlowLimit exitLoss x xStar := by
  rintro ⟨γ, hγ0, hγ_ode, hγ_lim⟩
  have hγ_cont : ContinuousOn γ (Ici 0) := fun t ht ↦
    (hγ_ode t ht).continuousAt.continuousWithinAt
  have h_ge1 : ∀ t ≥ 0, 1 ≤ ‖γ t‖ := by
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨T, hT0, hT⟩
    let K : Set ℝ := Icc 0 T ∩ (fun t ↦ ‖γ t‖) ⁻¹' Ici 1
    have hK_ne : K.Nonempty := ⟨0, ⟨⟨le_rfl, hT0⟩, by simpa [hγ0] using hx⟩⟩
    have hK_closed : IsClosed K :=
      (hγ_cont.mono Icc_subset_Ici_self).norm.preimage_isClosed_of_isClosed isClosed_Icc
        isClosed_Ici
    have hK_cp : IsCompact K := isCompact_Icc.of_isClosed_subset hK_closed inter_subset_left
    let t0 := sSup K
    have ht0_mem : t0 ∈ K := hK_cp.sSup_mem hK_ne
    have ht0_ge0 : 0 ≤ t0 := ht0_mem.1.1
    have ht0_ltT : t0 < T := lt_of_le_of_ne ht0_mem.1.2 fun hEq ↦ by
      have : 1 ≤ ‖γ T‖ := by simpa [← hEq] using ht0_mem.2
      linarith
    have ht0_gt_lt : ∀ s ∈ Ioc t0 T, ‖γ s‖ < 1 := fun s hs ↦ by
      by_contra hge
      have hmem : s ∈ K := ⟨⟨ht0_ge0.trans hs.1.le, hs.2⟩, not_lt.mp hge⟩
      exact absurd (le_csSup hK_cp.bddAbove hmem) (not_le.mpr hs.1)
    have hder_sq : HasDerivAt (fun t : ℝ ↦ ‖γ t‖ ^ 2)
        (2 * ⟪γ t0, -gradient exitLoss (γ t0)⟫) t0 :=
      (hγ_ode t0 ht0_ge0).norm_sq
    have hder_pos : 0 < 2 * ⟪γ t0, -gradient exitLoss (γ t0)⟫ := by
      have h1 : 1 ≤ ‖γ t0‖ := ht0_mem.2
      have ho := inner_gradient_exitLoss_out h1
      have hs_pos : 0 < Real.sqrt (1 + ‖γ t0‖ ^ 2) := Real.sqrt_pos.mpr (by positivity)
      have hpos : 0 < (1 / 1000 : ℝ) * ‖γ t0‖ ^ 2 / Real.sqrt (1 + ‖γ t0‖ ^ 2) := by positivity
      rw [inner_neg_right]; linarith
    have hev_gt : ∀ᶠ t in 𝓝[>] t0, ‖γ t0‖ ^ 2 < ‖γ t‖ ^ 2 := by
      have hslope := hder_sq.tendsto_slope_zero_right
      have hlt0 : ∀ᶠ h in 𝓝[>] (0 : ℝ),
          0 < h⁻¹ • (‖γ (t0 + h)‖ ^ 2 - ‖γ t0‖ ^ 2) :=
        hslope.eventually (lt_mem_nhds hder_pos)
      have hpos0 : ∀ᶠ h in 𝓝[>] (0 : ℝ), (0 : ℝ) < h := eventually_mem_nhdsWithin
      have hcomp : ∀ᶠ h in 𝓝[>] (0 : ℝ), ‖γ t0‖ ^ 2 < ‖γ (t0 + h)‖ ^ 2 := by
        filter_upwards [hlt0, hpos0] with h h1 h2
        rw [smul_eq_mul] at h1
        nlinarith [inv_pos.mpr h2]
      have htend : Tendsto (fun t : ℝ ↦ t - t0) (𝓝[>] t0) (𝓝[>] 0) :=
        tendsto_nhdsWithin_iff.mpr
          ⟨((continuous_sub_right t0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).trans
            (by rw [sub_self]),
           eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun t ht ↦ sub_pos.mpr ht)⟩
      exact (htend.eventually hcomp).mono fun t ht ↦ by simpa [add_sub_cancel] using ht
    have hev_mem : ∀ᶠ t in 𝓝[>] t0, t ∈ Ioc t0 T :=
      eventually_nhdsWithin_iff.mpr (Eventually.mono (Iio_mem_nhds ht0_ltT) fun t ht hgt ↦
        ⟨hgt, ht.le⟩)
    rcases (hev_gt.and hev_mem).exists with ⟨s, hs_gt, hs_mem⟩
    have hs_lt : ‖γ s‖ < 1 := ht0_gt_lt s hs_mem
    have ht0_1 : 1 ≤ ‖γ t0‖ := ht0_mem.2
    nlinarith [norm_nonneg (γ s), norm_nonneg (γ t0)]
  rw [Metric.tendsto_nhds] at hγ_lim
  rcases eventually_atTop.mp (hγ_lim 1 one_pos) with ⟨Tb, hTb⟩
  let Tb' := max 0 Tb
  have hTb'_ge0 : 0 ≤ Tb' := le_max_left _ _
  have hbd_on : BddAbove ((fun t ↦ ‖γ t‖) '' Icc 0 Tb') :=
    (isCompact_Icc.image_of_continuousOn (hγ_cont.mono Icc_subset_Ici_self).norm).bddAbove
  let R0 := sSup ((fun t ↦ ‖γ t‖) '' Icc 0 Tb')
  let R := max 1 (max R0 (‖xStar‖ + 1))
  have hR_ge1 : 1 ≤ R := le_max_left _ _
  have h_le_R : ∀ t ≥ 0, ‖γ t‖ ≤ R := fun t ht ↦ by
    by_cases ht_le : t ≤ Tb'
    · exact (le_csSup hbd_on ⟨t, ⟨ht, ht_le⟩, rfl⟩).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    · have ht_gt : Tb ≤ t := (le_max_right (0 : ℝ) Tb).trans (not_le.mp ht_le).le
      have hd := hTb t ht_gt
      have htri : ‖γ t‖ ≤ ‖xStar‖ + dist (γ t) xStar := by
        simpa [dist_eq_norm] using norm_le_norm_add_norm_sub' (γ t) xStar
      exact (by linarith : ‖γ t‖ ≤ ‖xStar‖ + 1).trans
        ((le_max_right _ _).trans (le_max_right _ _))
  let c : ℝ := (1 / 500 : ℝ) / Real.sqrt (1 + R ^ 2)
  have hc_pos : 0 < c := by positivity
  let T_large : ℝ := R ^ 2 / c + 1
  have hT_pos : 0 < T_large := by positivity
  have h_diff_on : ∀ t ∈ Ico 0 T_large,
      HasDerivWithinAt (fun s : ℝ ↦ ‖γ s‖ ^ 2) (2 * ⟪γ t, -gradient exitLoss (γ t)⟫)
        (Ici t) t := fun t ht ↦
    (hγ_ode t ht.1).norm_sq.hasDerivWithinAt
  have h_cont_on : ContinuousOn (fun s : ℝ ↦ ‖γ s‖ ^ 2) (Icc 0 T_large) :=
    (hγ_cont.mono Icc_subset_Ici_self).norm.pow 2
  have h_deriv_ge : ∀ t ∈ Ioo 0 T_large,
      c ≤ 2 * ⟪γ t, -gradient exitLoss (γ t)⟫ := fun t ht ↦ by
    have h1 := h_ge1 t ht.1.le
    have hR := h_le_R t ht.1.le
    have ho := inner_gradient_exitLoss_out h1
    have hs_le : Real.sqrt (1 + ‖γ t‖ ^ 2) ≤ Real.sqrt (1 + R ^ 2) :=
      Real.sqrt_le_sqrt (by nlinarith [norm_nonneg (γ t)])
    have hs_pos : 0 < Real.sqrt (1 + ‖γ t‖ ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hsR_pos : 0 < Real.sqrt (1 + R ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hquot : (1 / 1000 : ℝ) / Real.sqrt (1 + R ^ 2) ≤
        (1 / 1000 : ℝ) * ‖γ t‖ ^ 2 / Real.sqrt (1 + ‖γ t‖ ^ 2) := by
      have h1_sq : 1 ≤ ‖γ t‖ ^ 2 := by nlinarith
      calc (1 / 1000 : ℝ) / Real.sqrt (1 + R ^ 2)
          ≤ (1 / 1000 : ℝ) / Real.sqrt (1 + ‖γ t‖ ^ 2) :=
            div_le_div_of_nonneg_left (by norm_num) hs_pos hs_le
        _ ≤ (1 / 1000 : ℝ) * ‖γ t‖ ^ 2 / Real.sqrt (1 + ‖γ t‖ ^ 2) :=
            div_le_div_of_nonneg_right (by nlinarith) hs_pos.le
    have hc_eq : c = 2 * ((1 / 1000 : ℝ) / Real.sqrt (1 + R ^ 2)) := by
      dsimp [c]; ring
    rw [inner_neg_right, hc_eq]
    linarith
  rcases exists_hasDerivAt_eq_slope (fun s : ℝ ↦ ‖γ s‖ ^ 2)
      (fun t ↦ 2 * ⟪γ t, -gradient exitLoss (γ t)⟫) hT_pos h_cont_on
      (fun t ht ↦ (hγ_ode t ht.1.le).norm_sq) with ⟨ξ, hξ, hslope⟩
  have hξ_ge := h_deriv_ge ξ hξ
  have hdiv : c ≤ (‖γ T_large‖ ^ 2 - ‖γ 0‖ ^ 2) / T_large := by
    rw [hslope] at hξ_ge
    simpa using hξ_ge
  have hlb_T : R ^ 2 < ‖γ T_large‖ ^ 2 := by
    have hmul : c * T_large ≤ ‖γ T_large‖ ^ 2 - ‖γ 0‖ ^ 2 := (le_div_iff₀ hT_pos).mp hdiv
    have h0_nn : 0 ≤ ‖γ 0‖ ^ 2 := sq_nonneg _
    have hct : R ^ 2 < c * T_large := by
      dsimp [T_large]
      rw [mul_add, mul_div_cancel₀ _ hc_pos.ne']
      linarith
    linarith
  have hub_T : ‖γ T_large‖ ^ 2 ≤ R ^ 2 := by
    have h := h_le_R T_large hT_pos.le
    nlinarith [norm_nonneg (γ T_large)]
  linarith

/-- Counterexample certifying that `Theorem 1` (`main_ICML.tex:427`) and `Theorem 2`
(`main_ICML.tex:644`) cannot hold for arbitrary `x₀ ∈ Metric.thickening ζ XStar` even when
`f` is globally `C^∞` with globally `β`-Lipschitz gradients on `ℝ²`, `XStar = {0}` is the
exact set of all local minima of `f`, and `LocalMinimaNeighborhood` and `SmoothnessBounds` hold
on `Metric.thickening ζ XStar`: on `Metric.thickening (996 / 1000) {(0, 0)}`, `exitLoss`
satisfies all these hypotheses with `sb.beta = 135`, yet starting from
`x₀ = (704 / 1000, 704 / 1000) ∈ Metric.thickening (996 / 1000) {(0, 0)}`, the first warm-up
gradient-descent step `x₁ = x₀ - (1 / β) ∇f(x₀)` exits `Metric.thickening (996 / 1000) {(0, 0)}`
and every sample path of `rsOutput` remains in `{z | 1 ≤ ‖z‖}` where no gradient-flow limit
exists (`∀ xStar, ¬ IsGradientFlowLimit f (rsOutput ...) xStar`). -/
theorem fullThickening_warmup_exit_counterexample :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ)
      (Φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (XStar : Set (EuclideanSpace ℝ (Fin 2))) (ζ α : ℝ)
      (_ : LocalMinimaNeighborhood f Φ XStar ζ α)
      (sb : SmoothnessBounds f Φ XStar ζ)
      (x0 : EuclideanSpace ℝ (Fin 2)),
      ContDiff ℝ ∞ f ∧
      (∀ x y : EuclideanSpace ℝ (Fin 2), ‖gradient f x - gradient f y‖ ≤ sb.beta * ‖x - y‖) ∧
      (∀ x : EuclideanSpace ℝ (Fin 2), IsLocalMin f x ↔ x ∈ XStar) ∧
      x0 ∈ Metric.thickening ζ XStar ∧
      x0 - (1 / sb.beta) • gradient f x0 ∉ Metric.thickening ζ XStar ∧
      (∃ b_max > (0 : ℝ), ∀ ⦃η ρ eps0 : ℝ⦄,
        0 < η → 0 < ρ → ρ ≤ b_max → 0 < eps0 → eps0 ≤ b_max →
        ∀ ⦃T : ℕ⦄, 0 < T →
          ∀ traj : RSSampleSpace (EuclideanSpace ℝ (Fin 2)) T,
            rsOutput f η (1 / sb.beta) ρ eps0 x0 T traj ∉ Metric.thickening ζ XStar ∧
            ∀ xStar : EuclideanSpace ℝ (Fin 2),
              ¬ IsGradientFlowLimit f (rsOutput f η (1 / sb.beta) ρ eps0 x0 T traj) xStar) := by
  let x0 : E2 := !₂[704 / 1000, 704 / 1000]
  have hx0_sq : ‖x0‖ ^ 2 < (996 / 1000 : ℝ) ^ 2 := by
    rw [norm_sq_E2]; simp only [x0, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  have hx0_ball : x0 ∈ Metric.ball (0 : E2) (996 / 1000) := by
    rw [Metric.mem_ball, dist_zero_right]
    nlinarith [norm_nonneg x0]
  have hx0_mem : x0 ∈ Metric.thickening (996 / 1000 : ℝ) {(0 : E2)} := by
    simpa [Metric.thickening_singleton] using hx0_ball
  let sb := smoothnessBoundsExitLoss
  let x1 : E2 := x0 - (1 / sb.beta) • gradient exitLoss x0
  have hr2_0 : x0.ofLp 0 ^ 2 + x0.ofLp 1 ^ 2 = 991232 / 1000000 := by
    simp only [x0, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  have hexp_lo : 37 / 100 ≤ Real.exp (- (991232 / 1000000 : ℝ)) := by
    have hub : Real.exp (991232 / 1000000 : ℝ) ≤ 270 / 100 := by
      have h := Real.exp_bound (x := (991232 / 1000000 : ℝ)) (by norm_num) (n := 6) (by norm_num)
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
        Nat.factorial_two, Nat.cast_ofNat] at h
      have hf3 : (Nat.factorial 3 : ℝ) = 6 := by norm_num
      have hf4 : (Nat.factorial 4 : ℝ) = 24 := by norm_num
      have hf5 : (Nat.factorial 5 : ℝ) = 120 := by norm_num
      have hf6 : (Nat.factorial 6 : ℝ) = 720 := by norm_num
      rw [hf3, hf4, hf5, hf6] at h
      have ha : |(991232 / 1000000 : ℝ)| = 991232 / 1000000 := by norm_num
      rw [ha] at h
      linarith [(abs_le.mp h).2]
    rw [Real.exp_neg, ← one_div]
    exact (one_div_le_one_div_of_le (Real.exp_pos _) hub).trans' (by norm_num)
  have hexp_hi : Real.exp (- (991232 / 1000000 : ℝ)) ≤ 375 / 1000 := by
    have hlb : 267 / 100 ≤ Real.exp (991232 / 1000000 : ℝ) := by
      have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 991232 / 1000000) 5
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
        Nat.factorial_two, Nat.cast_ofNat] at h
      have hf3 : (Nat.factorial 3 : ℝ) = 6 := by norm_num
      have hf4 : (Nat.factorial 4 : ℝ) = 24 := by norm_num
      rw [hf3, hf4] at h
      linarith
    rw [Real.exp_neg, ← one_div]
    exact (one_div_le_one_div_of_le (by norm_num) hlb).trans (by norm_num)
  have hs_lo : 14 / 10 ≤ Real.sqrt (1 + 991232 / 1000000 : ℝ) :=
    Real.le_sqrt_of_sq_le (by norm_num)
  have hs_hi : Real.sqrt (1 + 991232 / 1000000 : ℝ) ≤ 142 / 100 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hx1_sq_gt : 1 < ‖x1‖ ^ 2 := by
    rw [norm_sq_E2]
    have hx1c : x1 = x0 - (1 / 135 : ℝ) • gradient exitLoss x0 := rfl
    rw [hx1c, PiLp.sub_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.smul_apply,
      gradient_exitLoss_eq, smul_eq_mul, smul_eq_mul]
    simp only [x0, Matrix.cons_val_zero, Matrix.cons_val_one]
    set e := Real.exp (-((704 / 1000 : ℝ) ^ 2 + (704 / 1000 : ℝ) ^ 2))
    set s := Real.sqrt (1 + ((704 / 1000 : ℝ) ^ 2 + (704 / 1000 : ℝ) ^ 2))
    have he1 : 37 / 100 ≤ e ∧ e ≤ 375 / 1000 := by
      have heq : (704 / 1000 : ℝ) ^ 2 + (704 / 1000 : ℝ) ^ 2 = 991232 / 1000000 := by norm_num
      rw [show e = Real.exp (-((704 / 1000 : ℝ) ^ 2 + (704 / 1000 : ℝ) ^ 2)) from rfl, heq]
      exact ⟨hexp_lo, hexp_hi⟩
    have hs1 : 14 / 10 ≤ s ∧ s ≤ 142 / 100 := by
      have heq : (704 / 1000 : ℝ) ^ 2 + (704 / 1000 : ℝ) ^ 2 = 991232 / 1000000 := by norm_num
      rw [show s = Real.sqrt (1 + ((704 / 1000 : ℝ) ^ 2 + (704 / 1000 : ℝ) ^ 2)) from rfl, heq]
      exact ⟨hs_lo, hs_hi⟩
    have hsi : 100 / 142 ≤ s⁻¹ ∧ s⁻¹ ≤ 10 / 14 := by
      rw [← one_div]
      exact ⟨(one_div_le_one_div_of_le (by linarith [hs1.1]) hs1.2).trans' (by norm_num),
        (one_div_le_one_div_of_le (by norm_num) hs1.1).trans (by norm_num)⟩
    have h_e_mul : (704 / 1000 : ℝ) * (1 - ((704 / 1000) ^ 2 + 100 * (704 / 1000) ^ 2)) * e ≤
        (704 / 1000) * (1 - ((704 / 1000) ^ 2 + 100 * (704 / 1000) ^ 2)) * (37 / 100) := by
      refine mul_le_mul_of_nonpos_left he1.1 (by norm_num)
    have h_s_eq : (1 / 1000 : ℝ) * (704 / 1000) / s = (704 / 1000000 : ℝ) * s⁻¹ := by
      rw [div_eq_mul_inv]; ring
    have hc0 : (7986 / 10000 : ℝ) ≤
        704 / 1000 - 1 / 135 *
          (704 / 1000 * (1 - ((704 / 1000 : ℝ) ^ 2 + 100 * (704 / 1000) ^ 2)) * e -
            1 / 1000 * (704 / 1000) / s) := by
      rw [h_s_eq]
      linarith only [h_e_mul, hsi.1]
    have h_e_mul2 : (704 / 1000 : ℝ) * (100 - ((704 / 1000) ^ 2 + 100 * (704 / 1000) ^ 2)) * e ≤
        (704 / 1000) * (100 - ((704 / 1000) ^ 2 + 100 * (704 / 1000) ^ 2)) * (375 / 1000) := by
      refine mul_le_mul_of_nonneg_left he1.2 (by norm_num)
    have hc1 : (606 / 1000 : ℝ) ≤
        704 / 1000 - 1 / 135 *
          (704 / 1000 * (100 - ((704 / 1000 : ℝ) ^ 2 + 100 * (704 / 1000) ^ 2)) * e -
            1 / 1000 * (704 / 1000) / s) := by
      rw [h_s_eq]
      linarith only [h_e_mul2, hsi.1]
    nlinarith only [hc0, hc1]
  have hx1_gt : 1 < ‖x1‖ := by nlinarith [norm_nonneg x1]
  have hx1_notMem : x1 ∉ Metric.thickening (996 / 1000 : ℝ) {(0 : E2)} := by
    rw [Metric.thickening_singleton, Metric.mem_ball, dist_zero_right, not_lt]
    linarith
  have hg0_gt : (1 / 2000 : ℝ) < ‖gradient exitLoss x0‖ := by
    have hx0_norm_le : ‖x0‖ ≤ 996 / 1000 := (mem_ball_zero_iff.mp hx0_ball).le
    have hx0_half : 1 / 2 < ‖x0‖ := by
      have hsq : (1 / 2 : ℝ) ^ 2 < ‖x0‖ ^ 2 := by
        rw [norm_sq_E2]; simp only [x0, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
      nlinarith [norm_nonneg x0]
    have hg := inner_gradient_exitLoss_in hx0_norm_le
    have hcs : ⟪x0, gradient exitLoss x0⟫ ≤ ‖x0‖ * ‖gradient exitLoss x0‖ :=
      real_inner_le_norm x0 _
    nlinarith [norm_nonneg (gradient exitLoss x0)]
  refine ⟨exitLoss, fun _ ↦ 0, {(0 : E2)}, 996 / 1000, 1 / 100000000,
    localMinimaNeighborhood_exitLoss, sb, x0, contDiff_exitLoss,
    lipschitz_gradient_exitLoss_global, fun x ↦ isLocalMin_exitLoss_iff x,
    hx0_mem, hx1_notMem, 1 / 2000, by norm_num, ?_⟩
  intro η ρ eps0 hη_pos hρ_pos hρ_le heps0_pos heps0_le T hT_pos traj
  have hstep0 : ∀ g : Metric.sphere (0 : E2) 1,
      rsStep exitLoss η (1 / sb.beta) ρ eps0 x0 g = x1 := fun g ↦
    rsStep_of_gt (lt_of_le_of_lt heps0_le hg0_gt) g
  have hstep_out : ∀ z : E2, 1 ≤ ‖z‖ → ∀ g : Metric.sphere (0 : E2) 1,
      1 ≤ ‖rsStep exitLoss η (1 / sb.beta) ρ eps0 z g‖ := fun z hz g ↦ by
    have hgt : eps0 < ‖gradient exitLoss z‖ :=
      lt_of_le_of_lt heps0_le (norm_gradient_exitLoss_gt_of_one_le hz)
    rw [rsStep_of_gt hgt g]
    have h_inner := inner_gradient_exitLoss_out hz
    have hs_pos : 0 < Real.sqrt (1 + ‖z‖ ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have h_neg : ⟪z, gradient exitLoss z⟫ < 0 := by
      have : 0 < (1 / 1000 : ℝ) * ‖z‖ ^ 2 / Real.sqrt (1 + ‖z‖ ^ 2) := by positivity
      linarith
    have hsq : ‖z‖ ^ 2 ≤ ‖z - (1 / sb.beta) • gradient exitLoss z‖ ^ 2 := by
      rw [norm_sub_sq_real, real_inner_smul_right, norm_smul]
      have hb : 0 < (1 / sb.beta : ℝ) := by dsimp [sb, smoothnessBoundsExitLoss]; norm_num
      nlinarith [sq_nonneg ‖gradient exitLoss z‖]
    nlinarith [norm_nonneg (z - (1 / sb.beta) • gradient exitLoss z)]
  have hiter_ge : ∀ t (ht : t ≤ T), 1 ≤ t →
      1 ≤ ‖rsIterate exitLoss η (1 / sb.beta) ρ eps0 x0 traj.1 t ht‖ := by
    intro t ht ht1
    induction t with
    | zero => omega
    | succ t ih =>
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le Nat.zero_lt_one ht1)) with
        rfl | ht_pos
      · rw [rsIterate_succ, rsIterate_zero, hstep0]; exact hx1_gt.le
      · rw [rsIterate_succ]; exact hstep_out _ (ih (Nat.le_of_succ_le ht) ht_pos) _
  have hout_ge : 1 ≤ ‖rsOutput exitLoss η (1 / sb.beta) ρ eps0 x0 T traj‖ :=
    hiter_ge (traj.2.val + 1) (Nat.succ_le_of_lt traj.2.isLt) (Nat.succ_pos _)
  refine ⟨?_, fun xStar ↦ not_isGradientFlowLimit_of_one_le hout_ge⟩
  rw [Metric.thickening_singleton, Metric.mem_ball, dist_zero_right, not_lt]
  linarith

end FullThickeningCounterexample

end Papers.arxiv_2305_15659
