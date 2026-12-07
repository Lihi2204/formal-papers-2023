module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas L. Athey, Daniel J. Tward, Ulrich
   Mueller, Laurent Younes, Joshua T. Vogelstein, Michael I. Miller, "Preserving Derivative
   Information while Transforming Neuronal Curves", arXiv:2303.09649 (v2),
   https://arxiv.org/abs/2303.09649. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.CubicSpline.Hermite
public import Papers.arxiv_2303_09649.ZerothOrderError

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.Compact

/-!
# First-Order Cubic Hermite Spline Mapping and 1D Interpolation Bounds

This module formalizes the first-order cubic Hermite spline constructions (`methods.tex`,
lines 24--28; `2-erroranalysis.tex`, Proposition 2) and the one-dimensional interpolation and
bidirectional Taylor second-derivative bounds (`supplement.tex`) of Athey et al.,
*Preserving Derivative Information while Transforming Neuronal Curves* (`arXiv:2303.09649v2`).

## Main declarations

- `Papers.arxiv_2303_09649.maxKnotSpacing`,
  `Papers.arxiv_2303_09649.norm_vec3_le_sqrt_three_mul_of_coord_le`
- `Papers.arxiv_2303_09649.firstOrderPanelSpline`,
  `Papers.arxiv_2303_09649.firstOrderSpline`,
  `Papers.arxiv_2303_09649.firstOrderPanelSpline_eq_jetFiberAction`
- `Papers.arxiv_2303_09649.oneSidedFirstOrderPanelSpline`,
  `Papers.arxiv_2303_09649.oneSidedFirstOrderSpline`,
  `Papers.arxiv_2303_09649.oneSidedFirstOrderSpline_eq_panel`,
  `Papers.arxiv_2303_09649.oneSidedFirstOrderSpline_knot`,
  `Papers.arxiv_2303_09649.continuousOn_oneSidedFirstOrderSpline`,
  `Papers.arxiv_2303_09649.exists_oneSidedFirstOrderSpline_not_differentiableAt_knot`
- `Papers.arxiv_2303_09649.piecewiseFirstOrderPanelSpline`,
  `Papers.arxiv_2303_09649.piecewiseFirstOrderSpline`,
  `Papers.arxiv_2303_09649.piecewiseFirstOrderPanelSpline_eq_jetFiberAction`,
  `Papers.arxiv_2303_09649.piecewiseFirstOrderSpline_eq_firstOrderSpline`
- `Papers.arxiv_2303_09649.exists_linearInterp_error_eq`,
  `Papers.arxiv_2303_09649.abs_sub_linearInterp_le`,
  `Papers.arxiv_2303_09649.abs_iteratedDeriv_two_le_left_taylor`,
  `Papers.arxiv_2303_09649.abs_iteratedDeriv_two_le_right_taylor`,
  `Papers.arxiv_2303_09649.abs_iteratedDeriv_two_le_midpoint_bound`,
  `Papers.arxiv_2303_09649.abs_sub_linearInterp_le_c4_bound`
-/

public section

open Filter Function PaperLib Polynomial Set Topology
open scoped ContDiff Manifold Polynomial Topology

namespace Papers.arxiv_2303_09649

/-! ### 1. Maximum Knot Spacing $\delta$ and Euclidean-to-Coordinate Norm Inequality -/

/-- The maximum knot spacing $\delta \triangleq \max_{2 \le i \le n} |t_i - t_{i-1}|$ across all
panels of $s : \mathrm{Fin}\ (N + 2) \to \mathbb{R}$ (`2-erroranalysis.tex` line 42,
`supplement.tex` line 171). -/
noncomputable def maxKnotSpacing {N : ℕ} (s : Fin (N + 2) → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i : Fin (N + 1) ↦ |s i.succ - s i.castSucc|

/-- Definitional expansion of `maxKnotSpacing`. -/
theorem maxKnotSpacing_def {N : ℕ} (s : Fin (N + 2) → ℝ) :
    maxKnotSpacing s =
      Finset.univ.sup' Finset.univ_nonempty fun i : Fin (N + 1) ↦ |s i.succ - s i.castSucc| := by
  rfl

/-- Every panel length $|s(i+1) - s(i)|$ is bounded above by `maxKnotSpacing s`. -/
theorem abs_sub_le_maxKnotSpacing {N : ℕ} (s : Fin (N + 2) → ℝ) (i : Fin (N + 1)) :
    |s i.succ - s i.castSucc| ≤ maxKnotSpacing s :=
  Finset.le_sup' (fun k : Fin (N + 1) ↦ |s k.succ - s k.castSucc|) (Finset.mem_univ i)

/-- Under `StrictMono s`, every panel length $s(i+1) - s(i)$ is bounded by `maxKnotSpacing s`. -/
theorem sub_le_maxKnotSpacing {N : ℕ} {s : Fin (N + 2) → ℝ} (hs : StrictMono s)
    (i : Fin (N + 1)) :
    s i.succ - s i.castSucc ≤ maxKnotSpacing s := by
  have hpos : 0 ≤ s i.succ - s i.castSucc := sub_nonneg.mpr (hs i.castSucc_lt_succ).le
  rw [← abs_of_nonneg hpos]
  exact abs_sub_le_maxKnotSpacing s i

/-- `maxKnotSpacing s` is always nonnegative. -/
theorem maxKnotSpacing_nonneg {N : ℕ} (s : Fin (N + 2) → ℝ) :
    0 ≤ maxKnotSpacing s :=
  (abs_nonneg _).trans (abs_sub_le_maxKnotSpacing s 0)

/-- The Euclidean norm of any vector $v = (v^0, v^1, v^2)^T \in \mathbb{R}^3$ is bounded by
$\sqrt{3}$ times a uniform bound on its three coordinates (`supplement.tex`, lines 195 and 250). -/
theorem norm_vec3_le_sqrt_three_mul_of_coord_le {v : Vec3} {M : ℝ} (hM : 0 ≤ M)
    (hcoord : ∀ j : Fin 3, |v j| ≤ M) :
    ‖v‖ ≤ Real.sqrt 3 * M := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  have h0 : ‖v 0‖ ^ 2 ≤ M ^ 2 := by
    rw [Real.norm_eq_abs]; exact sq_le_sq.mpr (by simpa [abs_of_nonneg hM] using hcoord 0)
  have h1 : ‖v 1‖ ^ 2 ≤ M ^ 2 := by
    rw [Real.norm_eq_abs]; exact sq_le_sq.mpr (by simpa [abs_of_nonneg hM] using hcoord 1)
  have h2 : ‖v 2‖ ^ 2 ≤ M ^ 2 := by
    rw [Real.norm_eq_abs]; exact sq_le_sq.mpr (by simpa [abs_of_nonneg hM] using hcoord 2)
  calc Real.sqrt (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 + ‖v 2‖ ^ 2)
      ≤ Real.sqrt (3 * M ^ 2) := Real.sqrt_le_sqrt (by linarith)
    _ = Real.sqrt 3 * Real.sqrt (M ^ 2) := Real.sqrt_mul (by norm_num) (M ^ 2)
    _ = Real.sqrt 3 * M := by rw [Real.sqrt_sq hM]

/-! ### 2. First-Order Cubic Hermite Spline Mapping ($g_1$) and One-Sided Fitting -/

/-- The single-panel third-order cubic Hermite spline $g_{1, i} : \mathbb{R} \to \mathbb{R}^3$ on
panel $i$ defined by the first-order mapping of $c$ under $\phi$ at knots
$s : \mathrm{Fin}\ (N + 2) \to \mathbb{R}$: each coordinate $j \in \{0, 1, 2\}$ is the cubic
Hermite polynomial interpolating the transformed knot positions $\phi(c(t_m))^j$ and transformed
knot velocities $(D\phi(c(t_m))\dot{c}(t_m))^j$. -/
noncomputable def firstOrderPanelSpline {N : ℕ} (s : Fin (N + 2) → ℝ)
    (φ : Vec3 → Vec3) (c : ℝ → Vec3) (i : Fin (N + 1)) (t : ℝ) : Vec3 :=
  WithLp.toLp 2 fun j : Fin 3 ↦
    (CubicSpline.panelHermitePoly s
      (fun m ↦ φ (c (s m)) j)
      (fun m ↦ (fderiv ℝ φ (c (s m)) (deriv c (s m))) j) i).eval t

/-- Definitional expansion of `firstOrderPanelSpline`. -/
theorem firstOrderPanelSpline_def {N : ℕ} (s : Fin (N + 2) → ℝ)
    (φ : Vec3 → Vec3) (c : ℝ → Vec3) (i : Fin (N + 1)) (t : ℝ) :
    firstOrderPanelSpline s φ c i t =
      WithLp.toLp 2 fun j : Fin 3 ↦
        (CubicSpline.panelHermitePoly s
          (fun m ↦ φ (c (s m)) j)
          (fun m ↦ (fderiv ℝ φ (c (s m)) (deriv c (s m))) j) i).eval t := by
  rfl

/-- Connection to Section 1 (`JetAction`): when $\phi$ is differentiable at the knot positions,
`firstOrderPanelSpline` interpolates the exact $1$-jet data produced by `jetFiberAction`. -/
theorem firstOrderPanelSpline_eq_jetFiberAction {N : ℕ} (s : Fin (N + 2) → ℝ)
    {φ : Vec3 → Vec3} (c : ℝ → Vec3) (i : Fin (N + 1)) (t : ℝ)
    (hφ : ∀ m : Fin (N + 2), DifferentiableAt ℝ φ (c (s m))) :
    firstOrderPanelSpline s φ c i t =
      WithLp.toLp 2 fun j : Fin 3 ↦
        (CubicSpline.panelHermitePoly s
          (fun m ↦ (jetFiberAction φ (jetExtension 1 c (s m)) 0) j)
          (fun m ↦ (jetFiberAction φ (jetExtension 1 c (s m)) 1) j) i).eval t := by
  ext j
  rw [firstOrderPanelSpline_def]
  have hf : (fun m : Fin (N + 2) ↦ (jetFiberAction φ (jetExtension 1 c (s m)) 0) j) =
      fun m ↦ φ (c (s m)) j := by
    funext m
    rw [jetFiberAction_zero, jetExtension_zero]
  have hd : (fun m : Fin (N + 2) ↦ (jetFiberAction φ (jetExtension 1 c (s m)) 1) j) =
      fun m ↦ (fderiv ℝ φ (c (s m)) (deriv c (s m))) j := by
    funext m
    have h1 := jetFiberAction_one (k := 1) le_rfl (φ := φ) (x := jetExtension 1 c (s m))
      (by simpa [jetExtension_zero] using hφ m)
    simpa [jetExtension_zero, jetExtension_one le_rfl] using congrArg (fun v : Vec3 ↦ v j) h1
  simp only [hf, hd]

/-- The global third-order cubic Hermite spline $g_1 : \mathbb{R} \to \mathbb{R}^3$ defined by
the first-order mapping of $c$ under $\phi$ across all knots
$s : \mathrm{Fin}\ (N + 2) \to \mathbb{R}$. -/
noncomputable def firstOrderSpline {N : ℕ} (s : Fin (N + 2) → ℝ)
    (φ : Vec3 → Vec3) (c : ℝ → Vec3) (t : ℝ) : Vec3 :=
  WithLp.toLp 2 fun j : Fin 3 ↦
    CubicSpline.piecewiseHermite s
      (fun m ↦ φ (c (s m)) j)
      (fun m ↦ (fderiv ℝ φ (c (s m)) (deriv c (s m))) j) t

/-- Definitional expansion of `firstOrderSpline`. -/
theorem firstOrderSpline_def {N : ℕ} (s : Fin (N + 2) → ℝ)
    (φ : Vec3 → Vec3) (c : ℝ → Vec3) (t : ℝ) :
    firstOrderSpline s φ c t =
      WithLp.toLp 2 fun j : Fin 3 ↦
        CubicSpline.piecewiseHermite s
          (fun m ↦ φ (c (s m)) j)
          (fun m ↦ (fderiv ℝ φ (c (s m)) (deriv c (s m))) j) t := by
  rfl

/-- On each closed panel $[s(i), s(i+1)]$ of a strictly monotone knot sequence $s$,
`firstOrderSpline` agrees with `firstOrderPanelSpline`. -/
theorem firstOrderSpline_eq_panel {N : ℕ} {s : Fin (N + 2) → ℝ} (hs : StrictMono s)
    (φ : Vec3 → Vec3) (c : ℝ → Vec3) (i : Fin (N + 1)) {t : ℝ}
    (ht : t ∈ Set.Icc (s i.castSucc) (s i.succ)) :
    firstOrderSpline s φ c t = firstOrderPanelSpline s φ c i t := by
  ext j
  exact CubicSpline.piecewiseHermite_eq_eval_panelHermitePoly hs i ht

/-- At every knot $s(m)$ of a strictly monotone knot sequence $s$, `firstOrderSpline` interpolates
the transformed knot position $\phi(c(s(m)))$. -/
@[simp]
theorem firstOrderSpline_knot {N : ℕ} {s : Fin (N + 2) → ℝ} (hs : StrictMono s)
    (φ : Vec3 → Vec3) (c : ℝ → Vec3) (m : Fin (N + 2)) :
    firstOrderSpline s φ c (s m) = φ (c (s m)) := by
  ext j
  exact CubicSpline.piecewiseHermite_apply_knot hs m

/-- At every knot $s(m)$ of a strictly monotone knot sequence $s$, `firstOrderSpline` is $C^1$ and
its derivative equals the first-order jet-transformed velocity
$D\phi(c(s(m)))\dot{c}(s(m)) = (\phi \cdot \hat{c}(s(m)))_1$. -/
theorem deriv_firstOrderSpline_knot {N : ℕ} {s : Fin (N + 2) → ℝ} (hs : StrictMono s)
    (φ : Vec3 → Vec3) (c : ℝ → Vec3) (m : Fin (N + 2)) :
    deriv (firstOrderSpline s φ c) (s m) = fderiv ℝ φ (c (s m)) (deriv c (s m)) := by
  have hd : HasDerivAt (firstOrderSpline s φ c) (fderiv ℝ φ (c (s m)) (deriv c (s m))) (s m) := by
    rw [hasDerivAt_vec3_iff]
    intro j
    have hcd : ContDiff ℝ 1
        (CubicSpline.piecewiseHermite s
          (fun r ↦ φ (c (s r)) j) (fun r ↦ (fderiv ℝ φ (c (s r)) (deriv c (s r))) j)) :=
      CubicSpline.contDiff_one_piecewiseHermite hs
    have hdiff : DifferentiableAt ℝ
        (CubicSpline.piecewiseHermite s
          (fun r ↦ φ (c (s r)) j) (fun r ↦ (fderiv ℝ φ (c (s r)) (deriv c (s r))) j))
        (s m) := hcd.differentiable one_ne_zero (s m)
    have hval : deriv
        (CubicSpline.piecewiseHermite s
          (fun r ↦ φ (c (s r)) j) (fun r ↦ (fderiv ℝ φ (c (s r)) (deriv c (s r))) j))
        (s m) = (fderiv ℝ φ (c (s m)) (deriv c (s m))) j :=
      CubicSpline.deriv_piecewiseHermite_apply_knot hs m
    exact hval ▸ hdiff.hasDerivAt
  exact hd.deriv

/-- Single-panel cubic Hermite spline fitted to transformed positions and one-sided panel
derivatives (`methods.tex`, lines 24--28): on panel $i$, the right derivative at $s(i)$ is
$D\phi(c(s(i))) d_i^+$ and the left derivative at $s(i+1)$ is $D\phi(c(s(i+1))) d_i^-$. -/
noncomputable def oneSidedFirstOrderPanelSpline {N : ℕ} (s : Fin (N + 2) → ℝ)
    (φ : Vec3 → Vec3) (c : ℝ → Vec3) (dRight dLeft : Fin (N + 1) → Vec3)
    (i : Fin (N + 1)) (t : ℝ) : Vec3 :=
  WithLp.toLp 2 fun j : Fin 3 ↦
    (CubicSpline.hermitePoly (s i.castSucc) (s i.succ)
      (φ (c (s i.castSucc)) j) (φ (c (s i.succ)) j)
      ((fderiv ℝ φ (c (s i.castSucc)) (dRight i)) j)
      ((fderiv ℝ φ (c (s i.succ)) (dLeft i)) j)).eval t

/-- Definitional expansion of `oneSidedFirstOrderPanelSpline`. -/
theorem oneSidedFirstOrderPanelSpline_def {N : ℕ} (s : Fin (N + 2) → ℝ)
    (φ : Vec3 → Vec3) (c : ℝ → Vec3) (dRight dLeft : Fin (N + 1) → Vec3)
    (i : Fin (N + 1)) (t : ℝ) :
    oneSidedFirstOrderPanelSpline s φ c dRight dLeft i t =
      WithLp.toLp 2 fun j : Fin 3 ↦
        (CubicSpline.hermitePoly (s i.castSucc) (s i.succ)
          (φ (c (s i.castSucc)) j) (φ (c (s i.succ)) j)
          ((fderiv ℝ φ (c (s i.castSucc)) (dRight i)) j)
          ((fderiv ℝ φ (c (s i.succ)) (dLeft i)) j)).eval t := by
  rfl

/-- At the left endpoint $s(i)$ of panel $i$, `oneSidedFirstOrderPanelSpline` evaluates to
$\phi(c(s(i)))$. -/
theorem oneSidedFirstOrderPanelSpline_left {N : ℕ} (s : Fin (N + 2) → ℝ)
    (φ : Vec3 → Vec3) (c : ℝ → Vec3) (dRight dLeft : Fin (N + 1) → Vec3)
    (i : Fin (N + 1)) :
    oneSidedFirstOrderPanelSpline s φ c dRight dLeft i (s i.castSucc) =
      φ (c (s i.castSucc)) := by
  ext j
  rw [oneSidedFirstOrderPanelSpline_def]
  exact CubicSpline.eval_hermitePoly_left _ _ _ _ _ _

/-- At the right endpoint $s(i+1)$ of panel $i$, `oneSidedFirstOrderPanelSpline` evaluates to
$\phi(c(s(i+1)))$ whenever $s(i) \ne s(i+1)$. -/
theorem oneSidedFirstOrderPanelSpline_right {N : ℕ} {s : Fin (N + 2) → ℝ}
    (φ : Vec3 → Vec3) (c : ℝ → Vec3) (dRight dLeft : Fin (N + 1) → Vec3)
    {i : Fin (N + 1)} (hne : s i.castSucc ≠ s i.succ) :
    oneSidedFirstOrderPanelSpline s φ c dRight dLeft i (s i.succ) =
      φ (c (s i.succ)) := by
  ext j
  rw [oneSidedFirstOrderPanelSpline_def]
  exact CubicSpline.eval_hermitePoly_right hne _ _ _ _

/-- Global piecewise cubic Hermite spline fitted to transformed positions and one-sided
derivatives (`methods.tex`, lines 24--28). -/
noncomputable def oneSidedFirstOrderSpline {N : ℕ} (s : Fin (N + 2) → ℝ)
    (φ : Vec3 → Vec3) (c : ℝ → Vec3) (dRight dLeft : Fin (N + 1) → Vec3) (t : ℝ) : Vec3 := by
  classical
  exact if t ≤ s 0 then oneSidedFirstOrderPanelSpline s φ c dRight dLeft 0 t
    else if h : ∃ i : Fin (N + 1), t ∈ Set.Ioc (s i.castSucc) (s i.succ) then
      oneSidedFirstOrderPanelSpline s φ c dRight dLeft (Classical.choose h) t
    else oneSidedFirstOrderPanelSpline s φ c dRight dLeft (Fin.last N) t

/-- Definitional expansion of `oneSidedFirstOrderSpline`. -/
theorem oneSidedFirstOrderSpline_def {N : ℕ} (s : Fin (N + 2) → ℝ)
    (φ : Vec3 → Vec3) (c : ℝ → Vec3) (dRight dLeft : Fin (N + 1) → Vec3) (t : ℝ) :
    oneSidedFirstOrderSpline s φ c dRight dLeft t = by
      classical
      exact if t ≤ s 0 then oneSidedFirstOrderPanelSpline s φ c dRight dLeft 0 t
        else if h : ∃ i : Fin (N + 1), t ∈ Set.Ioc (s i.castSucc) (s i.succ) then
          oneSidedFirstOrderPanelSpline s φ c dRight dLeft (Classical.choose h) t
        else oneSidedFirstOrderPanelSpline s φ c dRight dLeft (Fin.last N) t := by
  rfl

/-- On every closed panel $[s(i), s(i+1)]$ of a strictly monotone knot sequence $s$,
`oneSidedFirstOrderSpline` agrees with `oneSidedFirstOrderPanelSpline ... i`. -/
theorem oneSidedFirstOrderSpline_eq_panel {N : ℕ} {s : Fin (N + 2) → ℝ} (hs : StrictMono s)
    (φ : Vec3 → Vec3) (c : ℝ → Vec3) (dRight dLeft : Fin (N + 1) → Vec3)
    (i : Fin (N + 1)) {t : ℝ} (ht : t ∈ Set.Icc (s i.castSucc) (s i.succ)) :
    oneSidedFirstOrderSpline s φ c dRight dLeft t =
      oneSidedFirstOrderPanelSpline s φ c dRight dLeft i t := by
  classical
  rcases eq_or_lt_of_le ht.1 with rfl | hgt
  · by_cases hi0 : i = 0
    · subst hi0
      rw [oneSidedFirstOrderSpline_def, ite_eq_left (by simp : s (Fin.castSucc 0) ≤ s 0)]
    · have hi_pos : 0 < (i : ℕ) := Nat.pos_of_ne_zero (fun h ↦ hi0 (Fin.ext h))
      let j : Fin (N + 1) := ⟨(i : ℕ) - 1, by omega⟩
      have hj_succ : j.succ = i.castSucc := Fin.ext (by dsimp [j]; omega)
      have hgt0 : s 0 < s i.castSucc :=
        hs (by change (0 : ℕ) < (i : ℕ); exact hi_pos)
      have hnot_le : ¬ s i.castSucc ≤ s 0 := not_le.mpr hgt0
      have hmem : s i.castSucc ∈ Set.Ioc (s j.castSucc) (s j.succ) := by
        rw [hj_succ]
        exact ⟨hs (by rw [← hj_succ]; exact j.castSucc_lt_succ), le_rfl⟩
      have hex : ∃ k : Fin (N + 1), s i.castSucc ∈ Set.Ioc (s k.castSucc) (s k.succ) := ⟨j, hmem⟩
      have hch : Classical.choose hex = j := by
        have hspec := Classical.choose_spec hex
        by_contra hne
        have hdisj := Order.pairwiseDisjoint_Ioc_castSucc_succ hs.monotone
          (Set.mem_univ (Classical.choose hex)) (Set.mem_univ j) hne
        exact Set.disjoint_left.mp hdisj hspec hmem
      rw [oneSidedFirstOrderSpline_def, ite_eq_right hnot_le, dite_eq_left hex, hch, ← hj_succ,
        oneSidedFirstOrderPanelSpline_right φ c dRight dLeft (hs j.castSucc_lt_succ).ne,
        hj_succ, oneSidedFirstOrderPanelSpline_left]
  · have hgt0 : s 0 < t := lt_of_le_of_lt (hs.monotone (Fin.zero_le i.castSucc)) hgt
    have hnot_le : ¬ t ≤ s 0 := not_le.mpr hgt0
    have hmem : t ∈ Set.Ioc (s i.castSucc) (s i.succ) := ⟨hgt, ht.2⟩
    have hex : ∃ k : Fin (N + 1), t ∈ Set.Ioc (s k.castSucc) (s k.succ) := ⟨i, hmem⟩
    have hch : Classical.choose hex = i := by
      have hspec := Classical.choose_spec hex
      by_contra hne
      have hdisj := Order.pairwiseDisjoint_Ioc_castSucc_succ hs.monotone
        (Set.mem_univ (Classical.choose hex)) (Set.mem_univ i) hne
      exact Set.disjoint_left.mp hdisj hspec hmem
    rw [oneSidedFirstOrderSpline_def, ite_eq_right hnot_le, dite_eq_left hex, hch]

/-- At every knot $s(m)$ of a strictly monotone knot sequence $s$, `oneSidedFirstOrderSpline`
interpolates the transformed knot position $\phi(c(s(m)))$. -/
@[simp]
theorem oneSidedFirstOrderSpline_knot {N : ℕ} {s : Fin (N + 2) → ℝ} (hs : StrictMono s)
    (φ : Vec3 → Vec3) (c : ℝ → Vec3) (dRight dLeft : Fin (N + 1) → Vec3) (m : Fin (N + 2)) :
    oneSidedFirstOrderSpline s φ c dRight dLeft (s m) = φ (c (s m)) := by
  by_cases hm : (m : ℕ) < N + 1
  · let i : Fin (N + 1) := ⟨m, hm⟩
    have hi : i.castSucc = m := Fin.ext rfl
    rw [← hi, oneSidedFirstOrderSpline_eq_panel hs φ c dRight dLeft i
      (left_mem_Icc.mpr (hs i.castSucc_lt_succ).le), oneSidedFirstOrderPanelSpline_left]
  · have hm_last : m = (Fin.last N).succ := Fin.ext (by simp [Fin.last]; omega)
    rw [hm_last, oneSidedFirstOrderSpline_eq_panel hs φ c dRight dLeft (Fin.last N)
      (right_mem_Icc.mpr (hs (Fin.last N).castSucc_lt_succ).le),
      oneSidedFirstOrderPanelSpline_right φ c dRight dLeft (hs (Fin.last N).castSucc_lt_succ).ne]

private lemma continuousOn_finset_biUnion_of_isClosed {ι α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] {f : α → β} {S : Finset ι} {t : ι → Set α}
    (hcl : ∀ i ∈ S, IsClosed (t i)) (hcont : ∀ i ∈ S, ContinuousOn f (t i)) :
    ContinuousOn f (⋃ i ∈ S, t i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    have hcl_S : IsClosed (⋃ i ∈ S, t i) :=
      S.finite_toSet.isClosed_biUnion fun i hi ↦ hcl i (Finset.mem_insert_of_mem hi)
    have hcont_S : ContinuousOn f (⋃ i ∈ S, t i) :=
      ih (fun i hi ↦ hcl i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hcont i (Finset.mem_insert_of_mem hi))
    have hunion : (⋃ i ∈ insert a S, t i) = t a ∪ ⋃ i ∈ S, t i := by
      ext x
      simp
    rw [hunion]
    exact (hcont a (Finset.mem_insert_self a S)).union_of_isClosed hcont_S
      (hcl a (Finset.mem_insert_self a S)) hcl_S

/-- Under `StrictMono s`, `oneSidedFirstOrderSpline` is continuous on $[s(0), s(N+1)]$. -/
theorem continuousOn_oneSidedFirstOrderSpline {N : ℕ} {s : Fin (N + 2) → ℝ} (hs : StrictMono s)
    (φ : Vec3 → Vec3) (c : ℝ → Vec3) (dRight dLeft : Fin (N + 1) → Vec3) :
    ContinuousOn (oneSidedFirstOrderSpline s φ c dRight dLeft)
      (Set.Icc (s 0) (s (Fin.last (N + 1)))) := by
  have hsub : Order.IsIntervalSubdivision s (s 0) (s (Fin.last (N + 1))) :=
    Order.isIntervalSubdivision_iff.mpr ⟨hs.monotone, rfl, rfl⟩
  rw [← hsub.iUnion_Icc_castSucc_succ (Nat.succ_pos N)]
  have hunion : (⋃ i : Fin (N + 1), Set.Icc (s i.castSucc) (s i.succ)) =
      ⋃ i ∈ (Finset.univ : Finset (Fin (N + 1))), Set.Icc (s i.castSucc) (s i.succ) := by
    ext x
    simp
  rw [hunion]
  refine continuousOn_finset_biUnion_of_isClosed (fun i _ ↦ isClosed_Icc) fun i _ ↦ ?_
  have hpanel : Continuous (oneSidedFirstOrderPanelSpline s φ c dRight dLeft i) := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp (continuous_pi fun j ↦ ?_)
    exact (CubicSpline.hermitePoly _ _ _ _ _ _).continuous
  exact hpanel.continuousOn.congr fun t ht ↦
    oneSidedFirstOrderSpline_eq_panel hs φ c dRight dLeft i ht

/-- As noted in `methods.tex` line 27 ("It is important to note that this spline is still not
necessarily differentiable at the knots"), when the incoming and outgoing one-sided derivatives at
an interior knot differ, `oneSidedFirstOrderSpline` need not be differentiable at that knot. -/
theorem exists_oneSidedFirstOrderSpline_not_differentiableAt_knot :
    let s : Fin 3 → ℝ := ![0, 1, 2]
    let v : Fin 3 → Vec3 :=
      ![WithLp.toLp 2 ![0, 0, 0], WithLp.toLp 2 ![0, 1, 0], WithLp.toLp 2 ![0, 1, 1]]
    let c : ℝ → Vec3 := TauCeti.polygonalInterp s v
    let d : Fin 2 → Vec3 := panelSecantDeriv s c
    ¬ DifferentiableAt ℝ (oneSidedFirstOrderSpline s id c d d) (s 1) := by
  intro s v c d
  have hs_mono : StrictMono s := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [s] at hij ⊢
  have hc0 : c 0 = v 0 := TauCeti.polygonalInterp_node hs_mono v 0
  have hc1 : c 1 = v 1 := TauCeti.polygonalInterp_node hs_mono v 1
  have hc2 : c 2 = v 2 := TauCeti.polygonalInterp_node hs_mono v 2
  have hd0 : d 0 = WithLp.toLp 2 ![0, 1, 0] := by
    ext j
    fin_cases j <;> simp [d, panelSecantDeriv_def, s, hc0, hc1, v]
  have hd1 : d 1 = WithLp.toLp 2 ![0, 0, 1] := by
    ext j
    fin_cases j <;> simp [d, panelSecantDeriv_def, s, hc1, hc2, v]; norm_num
  have hpanel0 : ∀ t : ℝ, (oneSidedFirstOrderPanelSpline s id c d d 0 t) 1 = t := by
    intro t
    simp [oneSidedFirstOrderPanelSpline, CubicSpline.hermitePoly_def, s, hc0, hc1, hd0, v]
    norm_num
  have hpanel1 : ∀ t : ℝ, (oneSidedFirstOrderPanelSpline s id c d d 1 t) 1 = 1 := by
    intro t
    simp [oneSidedFirstOrderPanelSpline, CubicSpline.hermitePoly_def, s, hc1, hc2, hd1, v]
  have hval_le : ∀ t ∈ Set.Icc (0 : ℝ) 1, (oneSidedFirstOrderSpline s id c d d t) 1 = t := by
    intro t ht
    rw [oneSidedFirstOrderSpline_eq_panel hs_mono id c d d 0 ht, hpanel0]
  have hval_ge : ∀ t ∈ Set.Icc (1 : ℝ) 2, (oneSidedFirstOrderSpline s id c d d t) 1 = 1 := by
    intro t ht
    rw [oneSidedFirstOrderSpline_eq_panel hs_mono id c d d 1 ht, hpanel1]
  intro hdiff
  let g : ℝ → ℝ := fun t ↦ (oneSidedFirstOrderSpline s id c d d t) 1
  have hg_diff : DifferentiableAt ℝ g 1 := by
    have h1 : s 1 = 1 := rfl
    rw [← h1]
    exact ((contDiff_vec3_coord (n := 1) (1 : Fin 3)).differentiable one_ne_zero _).comp
      (s 1) hdiff
  have hleft : HasDerivWithinAt g 1 (Set.Icc 0 1) 1 :=
    (hasDerivAt_id (1 : ℝ)).hasDerivWithinAt.congr (fun t ht ↦ hval_le t ht)
      (hval_le 1 ⟨zero_le_one, le_rfl⟩)
  have hright : HasDerivWithinAt g 0 (Set.Icc 1 2) 1 :=
    (hasDerivAt_const (1 : ℝ) (1 : ℝ)).hasDerivWithinAt.congr (fun t ht ↦ hval_ge t ht)
      (hval_ge 1 ⟨le_rfl, one_lt_two.le⟩)
  have huL := uniqueDiffOn_Icc zero_lt_one 1 ⟨zero_le_one, le_rfl⟩
  have huR := uniqueDiffOn_Icc one_lt_two 1 ⟨le_rfl, one_lt_two.le⟩
  have hd1 : deriv g 1 = 1 := by
    rw [← hg_diff.hasDerivAt.hasDerivWithinAt.derivWithin huL, hleft.derivWithin huL]
  have hd0' : deriv g 1 = 0 := by
    rw [← hg_diff.hasDerivAt.hasDerivWithinAt.derivWithin huR, hright.derivWithin huR]
  linarith

/-- Single-panel first-order cubic Hermite spline for a piecewise differentiable curve $c$,
using the panel's own one-sided derivatives $\dot{c}(s(i)^+)$ and $\dot{c}(s(i+1)^-)$ computed
within $[s(i), s(i+1)]$ (`methods.tex` lines 24--28; `2-erroranalysis.tex` Proposition 2). -/
noncomputable def piecewiseFirstOrderPanelSpline {N : ℕ} (s : Fin (N + 2) → ℝ)
    (φ : Vec3 → Vec3) (c : ℝ → Vec3) (i : Fin (N + 1)) (t : ℝ) : Vec3 :=
  oneSidedFirstOrderPanelSpline s φ c
    (fun k ↦ derivWithin c (Set.Icc (s k.castSucc) (s k.succ)) (s k.castSucc))
    (fun k ↦ derivWithin c (Set.Icc (s k.castSucc) (s k.succ)) (s k.succ)) i t

/-- Definitional expansion of `piecewiseFirstOrderPanelSpline`. -/
theorem piecewiseFirstOrderPanelSpline_def {N : ℕ} (s : Fin (N + 2) → ℝ)
    (φ : Vec3 → Vec3) (c : ℝ → Vec3) (i : Fin (N + 1)) (t : ℝ) :
    piecewiseFirstOrderPanelSpline s φ c i t =
      oneSidedFirstOrderPanelSpline s φ c
        (fun k ↦ derivWithin c (Set.Icc (s k.castSucc) (s k.succ)) (s k.castSucc))
        (fun k ↦ derivWithin c (Set.Icc (s k.castSucc) (s k.succ)) (s k.succ)) i t := by
  rfl

/-- Connection to Section 1 (`JetAction`): when $\phi$ is differentiable at the panel endpoints,
`piecewiseFirstOrderPanelSpline` interpolates the exact within-panel $1$-jet data produced by
`jetFiberAction` acting on `jetExtensionWithin`. -/
theorem piecewiseFirstOrderPanelSpline_eq_jetFiberAction {N : ℕ} (s : Fin (N + 2) → ℝ)
    {φ : Vec3 → Vec3} (c : ℝ → Vec3) (i : Fin (N + 1)) (t : ℝ)
    (hφ₀ : DifferentiableAt ℝ φ (c (s i.castSucc)))
    (hφ₁ : DifferentiableAt ℝ φ (c (s i.succ))) :
    let I := Set.Icc (s i.castSucc) (s i.succ)
    piecewiseFirstOrderPanelSpline s φ c i t =
      WithLp.toLp 2 fun j : Fin 3 ↦
        (CubicSpline.hermitePoly (s i.castSucc) (s i.succ)
          ((jetFiberAction φ (jetExtensionWithin 1 I c (s i.castSucc)) 0) j)
          ((jetFiberAction φ (jetExtensionWithin 1 I c (s i.succ)) 0) j)
          ((jetFiberAction φ (jetExtensionWithin 1 I c (s i.castSucc)) 1) j)
          ((jetFiberAction φ (jetExtensionWithin 1 I c (s i.succ)) 1) j)).eval t := by
  intro I
  ext j
  rw [piecewiseFirstOrderPanelSpline_def, oneSidedFirstOrderPanelSpline_def]
  have h1₀ := jetFiberAction_one (k := 1) le_rfl (φ := φ)
    (x := jetExtensionWithin 1 I c (s i.castSucc))
    (by simpa [jetExtensionWithin_zero] using hφ₀)
  have h1₁ := jetFiberAction_one (k := 1) le_rfl (φ := φ)
    (x := jetExtensionWithin 1 I c (s i.succ))
    (by simpa [jetExtensionWithin_zero] using hφ₁)
  simp only [jetFiberAction_zero, jetExtensionWithin_zero]
  rw [show (jetFiberAction φ (jetExtensionWithin 1 I c (s i.castSucc)) 1) j =
      (fderiv ℝ φ (c (s i.castSucc)) (derivWithin c I (s i.castSucc))) j from by
    simpa [jetExtensionWithin_zero, jetExtensionWithin_one le_rfl] using
      congrArg (fun v : Vec3 ↦ v j) h1₀]
  rw [show (jetFiberAction φ (jetExtensionWithin 1 I c (s i.succ)) 1) j =
      (fderiv ℝ φ (c (s i.succ)) (derivWithin c I (s i.succ))) j from by
    simpa [jetExtensionWithin_zero, jetExtensionWithin_one le_rfl] using
      congrArg (fun v : Vec3 ↦ v j) h1₁]

/-- Global first-order third-order cubic Hermite spline $g_1$ for any piecewise differentiable
curve $c$, using panel-wise one-sided derivatives (`2-erroranalysis.tex` Proposition 2;
`methods.tex` lines 24--28). -/
noncomputable def piecewiseFirstOrderSpline {N : ℕ} (s : Fin (N + 2) → ℝ)
    (φ : Vec3 → Vec3) (c : ℝ → Vec3) (t : ℝ) : Vec3 :=
  oneSidedFirstOrderSpline s φ c
    (fun k ↦ derivWithin c (Set.Icc (s k.castSucc) (s k.succ)) (s k.castSucc))
    (fun k ↦ derivWithin c (Set.Icc (s k.castSucc) (s k.succ)) (s k.succ)) t

/-- Definitional expansion of `piecewiseFirstOrderSpline`. -/
theorem piecewiseFirstOrderSpline_def {N : ℕ} (s : Fin (N + 2) → ℝ)
    (φ : Vec3 → Vec3) (c : ℝ → Vec3) (t : ℝ) :
    piecewiseFirstOrderSpline s φ c t =
      oneSidedFirstOrderSpline s φ c
        (fun k ↦ derivWithin c (Set.Icc (s k.castSucc) (s k.succ)) (s k.castSucc))
        (fun k ↦ derivWithin c (Set.Icc (s k.castSucc) (s k.succ)) (s k.succ)) t := by
  rfl

/-- On each closed panel $[s(i), s(i+1)]$ of a strictly monotone knot sequence $s$,
`piecewiseFirstOrderSpline` agrees with `piecewiseFirstOrderPanelSpline`. -/
theorem piecewiseFirstOrderSpline_eq_panel {N : ℕ} {s : Fin (N + 2) → ℝ} (hs : StrictMono s)
    (φ : Vec3 → Vec3) (c : ℝ → Vec3) (i : Fin (N + 1)) {t : ℝ}
    (ht : t ∈ Set.Icc (s i.castSucc) (s i.succ)) :
    piecewiseFirstOrderSpline s φ c t = piecewiseFirstOrderPanelSpline s φ c i t :=
  oneSidedFirstOrderSpline_eq_panel hs φ c _ _ i ht

/-- At every knot $s(m)$ of a strictly monotone knot sequence $s$, `piecewiseFirstOrderSpline`
interpolates $\phi(c(s(m)))$. -/
@[simp]
theorem piecewiseFirstOrderSpline_knot {N : ℕ} {s : Fin (N + 2) → ℝ} (hs : StrictMono s)
    (φ : Vec3 → Vec3) (c : ℝ → Vec3) (m : Fin (N + 2)) :
    piecewiseFirstOrderSpline s φ c (s m) = φ (c (s m)) :=
  oneSidedFirstOrderSpline_knot hs φ c _ _ m

/-- Under `StrictMono s`, `piecewiseFirstOrderSpline` is continuous on $[s(0), s(N+1)]$. -/
theorem continuousOn_piecewiseFirstOrderSpline {N : ℕ} {s : Fin (N + 2) → ℝ} (hs : StrictMono s)
    (φ : Vec3 → Vec3) (c : ℝ → Vec3) :
    ContinuousOn (piecewiseFirstOrderSpline s φ c) (Set.Icc (s 0) (s (Fin.last (N + 1)))) :=
  continuousOn_oneSidedFirstOrderSpline hs φ c _ _

/-- For any curve $c$ that is differentiable at all knots, `piecewiseFirstOrderSpline` agrees
identically with `firstOrderSpline` on $[s(0), s(N+1)]$. -/
theorem piecewiseFirstOrderSpline_eq_firstOrderSpline {N : ℕ} {s : Fin (N + 2) → ℝ}
    (hs : StrictMono s) (φ : Vec3 → Vec3) {c : ℝ → Vec3}
    (hc : ∀ m : Fin (N + 2), DifferentiableAt ℝ c (s m)) {t : ℝ}
    (ht : t ∈ Set.Icc (s 0) (s (Fin.last (N + 1)))) :
    piecewiseFirstOrderSpline s φ c t = firstOrderSpline s φ c t := by
  have hsub : Order.IsIntervalSubdivision s (s 0) (s (Fin.last (N + 1))) :=
    Order.isIntervalSubdivision_iff.mpr ⟨hs.monotone, rfl, rfl⟩
  rw [← hsub.iUnion_Icc_castSucc_succ (Nat.succ_pos N), Set.mem_iUnion] at ht
  obtain ⟨i, hi⟩ := ht
  rw [piecewiseFirstOrderSpline_eq_panel hs φ c i hi, firstOrderSpline_eq_panel hs φ c i hi,
    piecewiseFirstOrderPanelSpline_def, oneSidedFirstOrderPanelSpline_def,
    firstOrderPanelSpline_def]
  have hlt : s i.castSucc < s i.succ := hs i.castSucc_lt_succ
  have huniq : UniqueDiffOn ℝ (Set.Icc (s i.castSucc) (s i.succ)) := uniqueDiffOn_Icc hlt
  have hd0 : derivWithin c (Set.Icc (s i.castSucc) (s i.succ)) (s i.castSucc) =
      deriv c (s i.castSucc) :=
    (hc i.castSucc).derivWithin (huniq (s i.castSucc) (left_mem_Icc.mpr hlt.le))
  have hd1 : derivWithin c (Set.Icc (s i.castSucc) (s i.succ)) (s i.succ) =
      deriv c (s i.succ) :=
    (hc i.succ).derivWithin (huniq (s i.succ) (right_mem_Icc.mpr hlt.le))
  ext j
  simp [CubicSpline.panelHermitePoly_def, hd0, hd1]

/-! ### 3. 1D Linear Interpolation Error and Taylor Second-Derivative Bounds -/

/-- **1D Linear Interpolation Cauchy--Rolle Remainder (`supplement.tex`, line 210)**:
If $t_0 < t_1$, $h : \mathbb{R} \to \mathbb{R}$ is $C^2$ on $[t_0, t_1]$, and
$p(t) = h(t_0) + \frac{t - t_0}{t_1 - t_0}(h(t_1) - h(t_0))$, then for every $t \in (t_0, t_1)$
there exists $\xi \in (t_0, t_1)$ such that
$$h(t) - p(t) = \frac{h^{(2)}(\xi)}{2}(t - t_0)(t - t_1).$$ -/
theorem exists_linearInterp_error_eq {h : ℝ → ℝ} {t₀ t₁ t : ℝ} (hlt : t₀ < t₁)
    (hh : ContDiffOn ℝ 2 h (Set.Icc t₀ t₁)) (ht : t ∈ Set.Ioo t₀ t₁) :
    ∃ ξ ∈ Set.Ioo t₀ t₁,
      h t - (h t₀ + (t₁ - t₀)⁻¹ * (t - t₀) * (h t₁ - h t₀)) =
        iteratedDerivWithin 2 h (Set.Icc t₀ t₁) ξ / 2 * ((t - t₀) * (t - t₁)) := by
  have hpos : 0 < t₁ - t₀ := sub_pos.mpr hlt
  have huniq : UniqueDiffOn ℝ (Set.Icc t₀ t₁) := uniqueDiffOn_Icc hlt
  let p : ℝ → ℝ := fun u ↦ h t₀ + (t₁ - t₀)⁻¹ * (u - t₀) * (h t₁ - h t₀)
  let w : ℝ → ℝ := fun u ↦ (u - t₀) * (u - t₁)
  have hw_t : w t ≠ 0 := mul_ne_zero (sub_ne_zero.mpr ht.1.ne') (sub_ne_zero.mpr ht.2.ne)
  let K : ℝ := (h t - p t) / w t
  let φ : ℝ → ℝ := fun u ↦ h u - p u - K * w u
  have hφ_t0 : φ t₀ = 0 := by simp [φ, p, w]
  have hφ_t : φ t = 0 := by simp [φ, K, div_mul_cancel₀ _ hw_t]
  have hφ_t1 : φ t₁ = 0 := by
    dsimp [φ, p, w]
    rw [inv_mul_cancel₀ hpos.ne', one_mul]
    ring
  have hp_d1 : ∀ u : ℝ, HasDerivAt p ((t₁ - t₀)⁻¹ * (h t₁ - h t₀)) u := by
    intro u
    simpa [p] using (((hasDerivAt_id u).sub_const t₀).const_mul ((t₁ - t₀)⁻¹)).mul_const
      (h t₁ - h t₀) |>.const_add (h t₀)
  have hw_d1 : ∀ u : ℝ, HasDerivAt w (2 * u - t₀ - t₁) u := by
    intro u
    have hd := ((hasDerivAt_id u).sub_const t₀).fun_mul ((hasDerivAt_id u).sub_const t₁)
    exact hd.congr_deriv (by simp; ring)
  have hh_d1 : ∀ u ∈ Set.Icc t₀ t₁,
      HasDerivWithinAt h (derivWithin h (Set.Icc t₀ t₁) u) (Set.Icc t₀ t₁) u :=
    fun u hu ↦ (hh.differentiableOn (by norm_num) u hu).hasDerivWithinAt
  let φ' : ℝ → ℝ := fun u ↦
    derivWithin h (Set.Icc t₀ t₁) u - (t₁ - t₀)⁻¹ * (h t₁ - h t₀) - K * (2 * u - t₀ - t₁)
  have hφ_derivWithin : ∀ u ∈ Set.Icc t₀ t₁,
      HasDerivWithinAt φ (φ' u) (Set.Icc t₀ t₁) u := fun u hu ↦
    ((hh_d1 u hu).sub (hp_d1 u).hasDerivWithinAt).sub ((hw_d1 u).const_mul K).hasDerivWithinAt
  have hφ_cont : ContinuousOn φ (Set.Icc t₀ t₁) :=
    fun u hu ↦ (hφ_derivWithin u hu).continuousWithinAt
  have hφ_deriv_Ioo : ∀ u ∈ Set.Ioo t₀ t₁, HasDerivAt φ (φ' u) u := fun u hu ↦
    (hφ_derivWithin u (Ioo_subset_Icc_self hu)).hasDerivAt (Icc_mem_nhds hu.1 hu.2)
  obtain ⟨c₁, hc₁, hφ'c₁⟩ := exists_hasDerivAt_eq_zero ht.1
    (hφ_cont.mono (Set.Icc_subset_Icc_right ht.2.le)) (hφ_t0.trans hφ_t.symm)
    (fun u hu ↦ hφ_deriv_Ioo u ⟨hu.1, hu.2.trans ht.2⟩)
  obtain ⟨c₂, hc₂, hφ'c₂⟩ := exists_hasDerivAt_eq_zero ht.2
    (hφ_cont.mono (Set.Icc_subset_Icc_left ht.1.le)) (hφ_t.trans hφ_t1.symm)
    (fun u hu ↦ hφ_deriv_Ioo u ⟨ht.1.trans hu.1, hu.2⟩)
  have hc₁_lt_c₂ : c₁ < c₂ := hc₁.2.trans hc₂.1
  have hc₁_Icc : c₁ ∈ Set.Icc t₀ t₁ := ⟨hc₁.1.le, (hc₁.2.trans ht.2).le⟩
  have hc₂_Icc : c₂ ∈ Set.Icc t₀ t₁ := ⟨(ht.1.trans hc₂.1).le, hc₂.2.le⟩
  have hIcc_sub : Set.Icc c₁ c₂ ⊆ Set.Icc t₀ t₁ := Set.Icc_subset_Icc hc₁_Icc.1 hc₂_Icc.2
  have hh'_cont : ContinuousOn (derivWithin h (Set.Icc t₀ t₁)) (Set.Icc t₀ t₁) := by
    rw [← iteratedDerivWithin_one]
    exact hh.continuousOn_iteratedDerivWithin (by norm_num) huniq
  have hφ'_cont : ContinuousOn φ' (Set.Icc c₁ c₂) :=
    ((hh'_cont.mono hIcc_sub).sub continuousOn_const).sub
      (continuousOn_const.mul (((continuousOn_const.mul continuousOn_id).sub
        continuousOn_const).sub continuousOn_const))
  have hh'_diff : DifferentiableOn ℝ (derivWithin h (Set.Icc t₀ t₁)) (Set.Icc t₀ t₁) := by
    rw [← iteratedDerivWithin_one]
    exact hh.differentiableOn_iteratedDerivWithin (by norm_num) huniq
  have hφ'_deriv : ∀ u ∈ Set.Ioo c₁ c₂,
      HasDerivAt φ' (iteratedDerivWithin 2 h (Set.Icc t₀ t₁) u - 2 * K) u := by
    intro u hu
    have hu_Ioo : u ∈ Set.Ioo t₀ t₁ := ⟨hc₁.1.trans hu.1, hu.2.trans hc₂.2⟩
    have hu_Icc : u ∈ Set.Icc t₀ t₁ := Ioo_subset_Icc_self hu_Ioo
    have hd_h' : HasDerivWithinAt (derivWithin h (Set.Icc t₀ t₁))
        (iteratedDerivWithin 2 h (Set.Icc t₀ t₁) u) (Set.Icc t₀ t₁) u := by
      rw [iteratedDerivWithin_succ, iteratedDerivWithin_one]
      exact (hh'_diff u hu_Icc).hasDerivWithinAt
    have hd_h'_at : HasDerivAt (derivWithin h (Set.Icc t₀ t₁))
        (iteratedDerivWithin 2 h (Set.Icc t₀ t₁) u) u :=
      hd_h'.hasDerivAt (Icc_mem_nhds hu_Ioo.1 hu_Ioo.2)
    have hd_lin : HasDerivAt (fun v : ℝ ↦ K * (2 * v - t₀ - t₁)) (2 * K) u := by
      have h1 : HasDerivAt (fun v : ℝ ↦ 2 * v - t₀ - t₁) 2 u := by
        simpa using (((hasDerivAt_id u).const_mul (2 : ℝ)).sub_const t₀).sub_const t₁
      simpa [mul_comm] using h1.const_mul K
    exact (hd_h'_at.sub_const ((t₁ - t₀)⁻¹ * (h t₁ - h t₀))).fun_sub hd_lin
  obtain ⟨ξ, hξ, hφ''ξ⟩ := exists_hasDerivAt_eq_zero hc₁_lt_c₂ hφ'_cont
    (hφ'c₁.trans hφ'c₂.symm) hφ'_deriv
  have hξ_Ioo : ξ ∈ Set.Ioo t₀ t₁ := ⟨hc₁.1.trans hξ.1, hξ.2.trans hc₂.2⟩
  have hK : K = iteratedDerivWithin 2 h (Set.Icc t₀ t₁) ξ / 2 := by linarith
  refine ⟨ξ, hξ_Ioo, ?_⟩
  have hval : h t - p t = K * w t := by simp [K, div_mul_cancel₀ _ hw_t]
  rw [hval, hK]

/-- **1D Linear Interpolation Error Bound (`\label{sup-eq:polybound}`, `supplement.tex` line 212)**:
For $t_0 < t_1$, $h \in C^2([t_0, t_1])$, and $|h^{(2)}(u)| \le M_2$ on $[t_0, t_1]$, every
$t \in [t_0, t_1]$ satisfies
$$|h(t) - p(t)| \le \frac{1}{2} M_2 \left(\frac{t_1 - t_0}{2}\right)^2.$$ -/
theorem abs_sub_linearInterp_le {h : ℝ → ℝ} {t₀ t₁ M₂ : ℝ} (hlt : t₀ < t₁)
    (hh : ContDiffOn ℝ 2 h (Set.Icc t₀ t₁))
    (hM₂ : ∀ u ∈ Set.Icc t₀ t₁, |iteratedDerivWithin 2 h (Set.Icc t₀ t₁) u| ≤ M₂)
    {t : ℝ} (ht : t ∈ Set.Icc t₀ t₁) :
    |h t - (h t₀ + (t₁ - t₀)⁻¹ * (t - t₀) * (h t₁ - h t₀))| ≤
      (1 / 2 : ℝ) * M₂ * ((t₁ - t₀) / 2) ^ 2 := by
  have hpos : 0 < t₁ - t₀ := sub_pos.mpr hlt
  have hM₂_nn : 0 ≤ M₂ := (abs_nonneg _).trans (hM₂ t₀ (left_mem_Icc.mpr hlt.le))
  rcases eq_or_lt_of_le ht.1 with rfl | hgt
  · simp only [sub_self, mul_zero, zero_mul, add_zero, abs_zero]
    positivity
  rcases eq_or_lt_of_le ht.2 with rfl | hlt'
  · rw [inv_mul_cancel₀ hpos.ne', one_mul, add_sub_cancel, sub_self, abs_zero]
    positivity
  obtain ⟨ξ, hξ, heq⟩ := exists_linearInterp_error_eq hlt hh ⟨hgt, hlt'⟩
  have hquad : |(t - t₀) * (t - t₁)| ≤ ((t₁ - t₀) / 2) ^ 2 := by
    have hneg : (t - t₀) * (t - t₁) = -((t - t₀) * (t₁ - t)) := by ring
    have hnn : 0 ≤ (t - t₀) * (t₁ - t) :=
      mul_nonneg (sub_nonneg.mpr hgt.le) (sub_nonneg.mpr hlt'.le)
    rw [hneg, abs_neg, abs_of_nonneg hnn]
    nlinarith [sq_nonneg (2 * t - t₀ - t₁)]
  rw [heq, abs_mul, abs_div, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
  calc |iteratedDerivWithin 2 h (Set.Icc t₀ t₁) ξ| / 2 * |(t - t₀) * (t - t₁)|
      ≤ M₂ / 2 * ((t₁ - t₀) / 2) ^ 2 :=
        mul_le_mul (div_le_div_of_nonneg_right (hM₂ ξ (Ioo_subset_Icc_self hξ)) zero_le_two)
          hquad (abs_nonneg _) (div_nonneg hM₂_nn zero_le_two)
    _ = (1 / 2 : ℝ) * M₂ * ((t₁ - t₀) / 2) ^ 2 := by ring

private lemma monotoneOn_Icc_of_hasDerivWithinAt_nonneg {f f' : ℝ → ℝ} {t₀ t₁ : ℝ}
    (hf : ∀ u ∈ Set.Icc t₀ t₁, HasDerivWithinAt f (f' u) (Set.Icc t₀ t₁) u)
    (hf' : ∀ u ∈ Set.Icc t₀ t₁, 0 ≤ f' u) :
    MonotoneOn f (Set.Icc t₀ t₁) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc t₀ t₁)
    (fun u hu ↦ (hf u hu).continuousWithinAt)
    (fun u hu ↦ ?_) (fun u hu ↦ ?_)
  · rw [interior_Icc] at hu
    exact ((hf u ⟨hu.1.le, hu.2.le⟩).hasDerivAt
      (Icc_mem_nhds hu.1 hu.2)).differentiableAt.differentiableWithinAt
  · rw [interior_Icc] at hu
    rw [((hf u ⟨hu.1.le, hu.2.le⟩).hasDerivAt (Icc_mem_nhds hu.1 hu.2)).deriv]
    exact hf' u ⟨hu.1.le, hu.2.le⟩

private lemma hasDerivWithinAt_half_sub_sq (a c : ℝ) (s : Set ℝ) (u : ℝ) :
    HasDerivWithinAt (fun v : ℝ ↦ c * (v - a) ^ 2) (2 * c * (u - a)) s u := by
  have h1 := (((hasDerivWithinAt_id u s).sub_const a).fun_pow 2).const_mul c
  exact h1.congr_deriv (by simp; ring)

/-- **Forward Taylor Second-Derivative Bound (`\label{sup-eq:bound1}`, `supplement.tex` line 223)**:
If $h : \mathbb{R} \to \mathbb{R}$ is $C^4$ on $[t_0, t_1]$ with $|h^{(4)}(u)| \le M_4$ on
$[t_0, t_1]$, then for every $t \in [t_0, t_1]$,
$$|h^{(2)}(t)| \le \frac{1}{2}(t - t_0)^2 M_4 + |t - t_0|\,|h^{(3)}(t_0)| + |h^{(2)}(t_0)|.$$ -/
theorem abs_iteratedDeriv_two_le_left_taylor {h : ℝ → ℝ} {t₀ t₁ M₄ : ℝ} (hlt : t₀ < t₁)
    (hh : ContDiffOn ℝ 4 h (Set.Icc t₀ t₁))
    (hM₄ : ∀ u ∈ Set.Icc t₀ t₁, |iteratedDerivWithin 4 h (Set.Icc t₀ t₁) u| ≤ M₄)
    {t : ℝ} (ht : t ∈ Set.Icc t₀ t₁) :
    |iteratedDerivWithin 2 h (Set.Icc t₀ t₁) t| ≤
      (1 / 2 : ℝ) * (t - t₀) ^ 2 * M₄ +
        |t - t₀| * |iteratedDerivWithin 3 h (Set.Icc t₀ t₁) t₀| +
        |iteratedDerivWithin 2 h (Set.Icc t₀ t₁) t₀| := by
  have huniq : UniqueDiffOn ℝ (Set.Icc t₀ t₁) := uniqueDiffOn_Icc hlt
  set h₂ := iteratedDerivWithin 2 h (Set.Icc t₀ t₁)
  set h₃ := iteratedDerivWithin 3 h (Set.Icc t₀ t₁)
  set h₄ := iteratedDerivWithin 4 h (Set.Icc t₀ t₁)
  have hh₂_diff : ∀ u ∈ Set.Icc t₀ t₁, HasDerivWithinAt h₂ (h₃ u) (Set.Icc t₀ t₁) u := by
    intro u hu
    have hd : DifferentiableWithinAt ℝ h₂ (Set.Icc t₀ t₁) u :=
      hh.differentiableOn_iteratedDerivWithin (by norm_num) huniq u hu
    have heq : derivWithin h₂ (Set.Icc t₀ t₁) u = h₃ u := by
      dsimp [h₂, h₃]
      rw [← iteratedDerivWithin_succ]
    exact heq ▸ hd.hasDerivWithinAt
  have hh₃_diff : ∀ u ∈ Set.Icc t₀ t₁, HasDerivWithinAt h₃ (h₄ u) (Set.Icc t₀ t₁) u := by
    intro u hu
    have hd : DifferentiableWithinAt ℝ h₃ (Set.Icc t₀ t₁) u :=
      hh.differentiableOn_iteratedDerivWithin (by norm_num) huniq u hu
    have heq : derivWithin h₃ (Set.Icc t₀ t₁) u = h₄ u := by
      dsimp [h₃, h₄]
      rw [← iteratedDerivWithin_succ]
    exact heq ▸ hd.hasDerivWithinAt
  let φ : ℝ → ℝ := fun u ↦ h₂ u - h₂ t₀ - (u - t₀) * h₃ t₀
  let φ' : ℝ → ℝ := fun u ↦ h₃ u - h₃ t₀
  have hφ_d : ∀ u ∈ Set.Icc t₀ t₁, HasDerivWithinAt φ (φ' u) (Set.Icc t₀ t₁) u := by
    intro u hu
    have hlin : HasDerivWithinAt (fun v : ℝ ↦ (v - t₀) * h₃ t₀) (h₃ t₀) (Set.Icc t₀ t₁) u := by
      simpa using (((hasDerivWithinAt_id u (Set.Icc t₀ t₁)).sub_const t₀).mul_const (h₃ t₀))
    exact ((hh₂_diff u hu).sub_const (h₂ t₀)).fun_sub hlin
  have hφ'_d : ∀ u ∈ Set.Icc t₀ t₁, HasDerivWithinAt φ' (h₄ u) (Set.Icc t₀ t₁) u :=
    fun u hu ↦ (hh₃_diff u hu).sub_const (h₃ t₀)
  have hlin_d : ∀ u ∈ Set.Icc t₀ t₁,
      HasDerivWithinAt (fun v : ℝ ↦ (v - t₀) * M₄) M₄ (Set.Icc t₀ t₁) u := fun u _ ↦ by
    simpa using ((hasDerivWithinAt_id u (Set.Icc t₀ t₁)).sub_const t₀).mul_const M₄
  have hφ'_upper : ∀ u ∈ Set.Icc t₀ t₁, φ' u ≤ (u - t₀) * M₄ := by
    have hmono := monotoneOn_Icc_of_hasDerivWithinAt_nonneg
      (fun u hu ↦ (hlin_d u hu).fun_sub (hφ'_d u hu))
      (fun u hu ↦ by linarith [(le_abs_self (h₄ u)).trans (hM₄ u hu)])
    intro u hu
    have h0 := hmono (left_mem_Icc.mpr hlt.le) hu hu.1
    dsimp [φ'] at h0 ⊢
    linarith
  have hφ'_lower : ∀ u ∈ Set.Icc t₀ t₁, -(u - t₀) * M₄ ≤ φ' u := by
    have hmono := monotoneOn_Icc_of_hasDerivWithinAt_nonneg
      (fun u hu ↦ (hlin_d u hu).fun_add (hφ'_d u hu))
      (fun u hu ↦ by linarith [(neg_le_abs (h₄ u)).trans (hM₄ u hu)])
    intro u hu
    have h0 := hmono (left_mem_Icc.mpr hlt.le) hu hu.1
    dsimp [φ'] at h0 ⊢
    linarith
  have hφ_upper : φ t ≤ (1 / 2 : ℝ) * (t - t₀) ^ 2 * M₄ := by
    have hmono := monotoneOn_Icc_of_hasDerivWithinAt_nonneg
      (fun u hu ↦ (hasDerivWithinAt_half_sub_sq t₀ ((1 / 2 : ℝ) * M₄) _ u).fun_sub (hφ_d u hu))
      (fun u hu ↦ by linarith [hφ'_upper u hu])
    have h0 := hmono (left_mem_Icc.mpr hlt.le) ht ht.1
    dsimp [φ] at h0 ⊢
    linarith
  have hφ_lower : -((1 / 2 : ℝ) * (t - t₀) ^ 2 * M₄) ≤ φ t := by
    have hmono := monotoneOn_Icc_of_hasDerivWithinAt_nonneg
      (fun u hu ↦ (hasDerivWithinAt_half_sub_sq t₀ ((1 / 2 : ℝ) * M₄) _ u).fun_add (hφ_d u hu))
      (fun u hu ↦ by linarith [hφ'_lower u hu])
    have h0 := hmono (left_mem_Icc.mpr hlt.le) ht ht.1
    dsimp [φ] at h0 ⊢
    linarith
  have habs_φ : |φ t| ≤ (1 / 2 : ℝ) * (t - t₀) ^ 2 * M₄ := abs_le.mpr ⟨hφ_lower, hφ_upper⟩
  have hdecomp : h₂ t = φ t + (t - t₀) * h₃ t₀ + h₂ t₀ := by dsimp [φ]; ring
  rw [hdecomp]
  calc |φ t + (t - t₀) * h₃ t₀ + h₂ t₀|
      ≤ |φ t + (t - t₀) * h₃ t₀| + |h₂ t₀| := abs_add_le _ _
    _ ≤ |φ t| + |(t - t₀) * h₃ t₀| + |h₂ t₀| := by linarith [abs_add_le (φ t) ((t - t₀) * h₃ t₀)]
    _ = |φ t| + |t - t₀| * |h₃ t₀| + |h₂ t₀| := by rw [abs_mul]
    _ ≤ (1 / 2 : ℝ) * (t - t₀) ^ 2 * M₄ + |t - t₀| * |h₃ t₀| + |h₂ t₀| := by linarith

/-- **Backward Taylor Second-Derivative Bound (`\label{sup-eq:bound2}`, `supplement.tex`
line 232)**:
If $h : \mathbb{R} \to \mathbb{R}$ is $C^4$ on $[t_0, t_1]$ with $|h^{(4)}(u)| \le M_4$ on
$[t_0, t_1]$, then for every $t \in [t_0, t_1]$,
$$|h^{(2)}(t)| \le \frac{1}{2}(t - t_1)^2 M_4 + |t - t_1|\,|h^{(3)}(t_1)| + |h^{(2)}(t_1)|.$$ -/
theorem abs_iteratedDeriv_two_le_right_taylor {h : ℝ → ℝ} {t₀ t₁ M₄ : ℝ} (hlt : t₀ < t₁)
    (hh : ContDiffOn ℝ 4 h (Set.Icc t₀ t₁))
    (hM₄ : ∀ u ∈ Set.Icc t₀ t₁, |iteratedDerivWithin 4 h (Set.Icc t₀ t₁) u| ≤ M₄)
    {t : ℝ} (ht : t ∈ Set.Icc t₀ t₁) :
    |iteratedDerivWithin 2 h (Set.Icc t₀ t₁) t| ≤
      (1 / 2 : ℝ) * (t - t₁) ^ 2 * M₄ +
        |t - t₁| * |iteratedDerivWithin 3 h (Set.Icc t₀ t₁) t₁| +
        |iteratedDerivWithin 2 h (Set.Icc t₀ t₁) t₁| := by
  have huniq : UniqueDiffOn ℝ (Set.Icc t₀ t₁) := uniqueDiffOn_Icc hlt
  set h₂ := iteratedDerivWithin 2 h (Set.Icc t₀ t₁)
  set h₃ := iteratedDerivWithin 3 h (Set.Icc t₀ t₁)
  set h₄ := iteratedDerivWithin 4 h (Set.Icc t₀ t₁)
  have hh₂_diff : ∀ u ∈ Set.Icc t₀ t₁, HasDerivWithinAt h₂ (h₃ u) (Set.Icc t₀ t₁) u := by
    intro u hu
    have hd : DifferentiableWithinAt ℝ h₂ (Set.Icc t₀ t₁) u :=
      hh.differentiableOn_iteratedDerivWithin (by norm_num) huniq u hu
    have heq : derivWithin h₂ (Set.Icc t₀ t₁) u = h₃ u := by
      dsimp [h₂, h₃]
      rw [← iteratedDerivWithin_succ]
    exact heq ▸ hd.hasDerivWithinAt
  have hh₃_diff : ∀ u ∈ Set.Icc t₀ t₁, HasDerivWithinAt h₃ (h₄ u) (Set.Icc t₀ t₁) u := by
    intro u hu
    have hd : DifferentiableWithinAt ℝ h₃ (Set.Icc t₀ t₁) u :=
      hh.differentiableOn_iteratedDerivWithin (by norm_num) huniq u hu
    have heq : derivWithin h₃ (Set.Icc t₀ t₁) u = h₄ u := by
      dsimp [h₃, h₄]
      rw [← iteratedDerivWithin_succ]
    exact heq ▸ hd.hasDerivWithinAt
  let φ : ℝ → ℝ := fun u ↦ h₂ u - h₂ t₁ - (u - t₁) * h₃ t₁
  let φ' : ℝ → ℝ := fun u ↦ h₃ u - h₃ t₁
  have hφ_d : ∀ u ∈ Set.Icc t₀ t₁, HasDerivWithinAt φ (φ' u) (Set.Icc t₀ t₁) u := by
    intro u hu
    have hlin : HasDerivWithinAt (fun v : ℝ ↦ (v - t₁) * h₃ t₁) (h₃ t₁) (Set.Icc t₀ t₁) u := by
      simpa using (((hasDerivWithinAt_id u (Set.Icc t₀ t₁)).sub_const t₁).mul_const (h₃ t₁))
    exact ((hh₂_diff u hu).sub_const (h₂ t₁)).fun_sub hlin
  have hφ'_d : ∀ u ∈ Set.Icc t₀ t₁, HasDerivWithinAt φ' (h₄ u) (Set.Icc t₀ t₁) u :=
    fun u hu ↦ (hh₃_diff u hu).sub_const (h₃ t₁)
  have hlin_d : ∀ u ∈ Set.Icc t₀ t₁,
      HasDerivWithinAt (fun v : ℝ ↦ (v - t₁) * M₄) M₄ (Set.Icc t₀ t₁) u := fun u _ ↦ by
    simpa using ((hasDerivWithinAt_id u (Set.Icc t₀ t₁)).sub_const t₁).mul_const M₄
  have hφ'_upper : ∀ u ∈ Set.Icc t₀ t₁, φ' u ≤ (t₁ - u) * M₄ := by
    have hmono := monotoneOn_Icc_of_hasDerivWithinAt_nonneg
      (fun u hu ↦ (hlin_d u hu).fun_add (hφ'_d u hu))
      (fun u hu ↦ by linarith [(neg_le_abs (h₄ u)).trans (hM₄ u hu)])
    intro u hu
    have h1 := hmono hu (right_mem_Icc.mpr hlt.le) hu.2
    dsimp [φ'] at h1 ⊢
    linarith
  have hφ'_lower : ∀ u ∈ Set.Icc t₀ t₁, -(t₁ - u) * M₄ ≤ φ' u := by
    have hmono := monotoneOn_Icc_of_hasDerivWithinAt_nonneg
      (fun u hu ↦ (hlin_d u hu).fun_sub (hφ'_d u hu))
      (fun u hu ↦ by linarith [(le_abs_self (h₄ u)).trans (hM₄ u hu)])
    intro u hu
    have h1 := hmono hu (right_mem_Icc.mpr hlt.le) hu.2
    dsimp [φ'] at h1 ⊢
    linarith
  have hφ_upper : φ t ≤ (1 / 2 : ℝ) * (t - t₁) ^ 2 * M₄ := by
    have hmono := monotoneOn_Icc_of_hasDerivWithinAt_nonneg
      (fun u hu ↦ (hasDerivWithinAt_half_sub_sq t₁ (-(1 / 2 : ℝ) * M₄) _ u).fun_add (hφ_d u hu))
      (fun u hu ↦ by linarith [hφ'_lower u hu])
    have h1 := hmono ht (right_mem_Icc.mpr hlt.le) ht.2
    dsimp [φ] at h1 ⊢
    linarith
  have hφ_lower : -((1 / 2 : ℝ) * (t - t₁) ^ 2 * M₄) ≤ φ t := by
    have hmono := monotoneOn_Icc_of_hasDerivWithinAt_nonneg
      (fun u hu ↦ (hasDerivWithinAt_half_sub_sq t₁ (-(1 / 2 : ℝ) * M₄) _ u).fun_sub (hφ_d u hu))
      (fun u hu ↦ by linarith [hφ'_upper u hu])
    have h1 := hmono ht (right_mem_Icc.mpr hlt.le) ht.2
    dsimp [φ] at h1 ⊢
    linarith
  have habs_φ : |φ t| ≤ (1 / 2 : ℝ) * (t - t₁) ^ 2 * M₄ := abs_le.mpr ⟨hφ_lower, hφ_upper⟩
  have hdecomp : h₂ t = φ t + (t - t₁) * h₃ t₁ + h₂ t₁ := by dsimp [φ]; ring
  rw [hdecomp]
  calc |φ t + (t - t₁) * h₃ t₁ + h₂ t₁|
      ≤ |φ t + (t - t₁) * h₃ t₁| + |h₂ t₁| := abs_add_le _ _
    _ ≤ |φ t| + |(t - t₁) * h₃ t₁| + |h₂ t₁| := by linarith [abs_add_le (φ t) ((t - t₁) * h₃ t₁)]
    _ = |φ t| + |t - t₁| * |h₃ t₁| + |h₂ t₁| := by rw [abs_mul]
    _ ≤ (1 / 2 : ℝ) * (t - t₁) ^ 2 * M₄ + |t - t₁| * |h₃ t₁| + |h₂ t₁| := by linarith

/-- **Midpoint Intersection Second-Derivative Bound (`\label{sup-eq:2dbound}`, `supplement.tex`
lines 235--240)**:
Combining `\label{sup-eq:bound1}` on $[t_0, \frac{t_0 + t_1}{2}]$ and `\label{sup-eq:bound2}` on
$[\frac{t_0 + t_1}{2}, t_1]$, for every $t \in [t_0, t_1]$:
$$|h^{(2)}(t)| \le \frac{1}{2}\left(\frac{t_1 - t_0}{2}\right)^2 M_4 +
  \left(\frac{t_1 - t_0}{2}\right) \max(|h^{(3)}(t_0)|, |h^{(3)}(t_1)|) +
  \max(|h^{(2)}(t_0)|, |h^{(2)}(t_1)|).$$ -/
theorem abs_iteratedDeriv_two_le_midpoint_bound {h : ℝ → ℝ} {t₀ t₁ M₄ K₃ K₂ : ℝ}
    (hlt : t₀ < t₁) (hh : ContDiffOn ℝ 4 h (Set.Icc t₀ t₁))
    (hM₄ : ∀ u ∈ Set.Icc t₀ t₁, |iteratedDerivWithin 4 h (Set.Icc t₀ t₁) u| ≤ M₄)
    (hK₃_0 : |iteratedDerivWithin 3 h (Set.Icc t₀ t₁) t₀| ≤ K₃)
    (hK₃_1 : |iteratedDerivWithin 3 h (Set.Icc t₀ t₁) t₁| ≤ K₃)
    (hK₂_0 : |iteratedDerivWithin 2 h (Set.Icc t₀ t₁) t₀| ≤ K₂)
    (hK₂_1 : |iteratedDerivWithin 2 h (Set.Icc t₀ t₁) t₁| ≤ K₂)
    {t : ℝ} (ht : t ∈ Set.Icc t₀ t₁) :
    |iteratedDerivWithin 2 h (Set.Icc t₀ t₁) t| ≤
      (1 / 2 : ℝ) * ((t₁ - t₀) / 2) ^ 2 * M₄ + ((t₁ - t₀) / 2) * K₃ + K₂ := by
  have hM₄_nn : 0 ≤ M₄ := (abs_nonneg _).trans (hM₄ t₀ (left_mem_Icc.mpr hlt.le))
  have hK₃_nn : 0 ≤ K₃ := (abs_nonneg _).trans hK₃_0
  rcases le_total t ((t₀ + t₁) / 2) with hleft | hright
  · have hb1 := abs_iteratedDeriv_two_le_left_taylor hlt hh hM₄ ht
    have hdt_nn : 0 ≤ t - t₀ := sub_nonneg.mpr ht.1
    have hdt_le : t - t₀ ≤ (t₁ - t₀) / 2 := by linarith
    have hsq_le : (t - t₀) ^ 2 ≤ ((t₁ - t₀) / 2) ^ 2 :=
      pow_le_pow_left₀ hdt_nn hdt_le 2
    rw [abs_of_nonneg hdt_nn] at hb1
    calc |iteratedDerivWithin 2 h (Set.Icc t₀ t₁) t|
        ≤ (1 / 2 : ℝ) * (t - t₀) ^ 2 * M₄ +
            (t - t₀) * |iteratedDerivWithin 3 h (Set.Icc t₀ t₁) t₀| +
            |iteratedDerivWithin 2 h (Set.Icc t₀ t₁) t₀| := hb1
      _ ≤ (1 / 2 : ℝ) * ((t₁ - t₀) / 2) ^ 2 * M₄ + ((t₁ - t₀) / 2) * K₃ + K₂ := by
          have hm1 : (1 / 2 : ℝ) * (t - t₀) ^ 2 * M₄ ≤ (1 / 2 : ℝ) * ((t₁ - t₀) / 2) ^ 2 * M₄ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq_le (by norm_num)) hM₄_nn
          have hm2 : (t - t₀) * |iteratedDerivWithin 3 h (Set.Icc t₀ t₁) t₀| ≤
              ((t₁ - t₀) / 2) * K₃ :=
            mul_le_mul hdt_le hK₃_0 (abs_nonneg _) (by linarith)
          linarith
  · have hb2 := abs_iteratedDeriv_two_le_right_taylor hlt hh hM₄ ht
    have hdt_nn : 0 ≤ t₁ - t := sub_nonneg.mpr ht.2
    have hdt_le : t₁ - t ≤ (t₁ - t₀) / 2 := by linarith
    have hsq_eq : (t - t₁) ^ 2 = (t₁ - t) ^ 2 := by ring
    have hsq_le : (t - t₁) ^ 2 ≤ ((t₁ - t₀) / 2) ^ 2 := by
      rw [hsq_eq]
      exact pow_le_pow_left₀ hdt_nn hdt_le 2
    have habs_eq : |t - t₁| = t₁ - t := by
      rw [← abs_neg, neg_sub, abs_of_nonneg hdt_nn]
    rw [habs_eq] at hb2
    calc |iteratedDerivWithin 2 h (Set.Icc t₀ t₁) t|
        ≤ (1 / 2 : ℝ) * (t - t₁) ^ 2 * M₄ +
            (t₁ - t) * |iteratedDerivWithin 3 h (Set.Icc t₀ t₁) t₁| +
            |iteratedDerivWithin 2 h (Set.Icc t₀ t₁) t₁| := hb2
      _ ≤ (1 / 2 : ℝ) * ((t₁ - t₀) / 2) ^ 2 * M₄ + ((t₁ - t₀) / 2) * K₃ + K₂ := by
          have hm1 : (1 / 2 : ℝ) * (t - t₁) ^ 2 * M₄ ≤ (1 / 2 : ℝ) * ((t₁ - t₀) / 2) ^ 2 * M₄ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq_le (by norm_num)) hM₄_nn
          have hm2 : (t₁ - t) * |iteratedDerivWithin 3 h (Set.Icc t₀ t₁) t₁| ≤
              ((t₁ - t₀) / 2) * K₃ :=
            mul_le_mul hdt_le hK₃_1 (abs_nonneg _) (by linarith)
          linarith

/-- **1D Combined Zeroth-Order $C^4$ Error Bound (`supplement.tex`, lines 244--248)**:
Combining `\label{sup-eq:polybound}` and `\label{sup-eq:2dbound}`, for every $t \in [t_0, t_1]$:
$$|h(t) - p(t)| \le \frac{1}{4} M_4 \left(\frac{t_1 - t_0}{2}\right)^4 +
  \frac{1}{2}\left(\frac{t_1 - t_0}{2}\right)^3 K_3 +
  \frac{1}{2}\left(\frac{t_1 - t_0}{2}\right)^2 K_2.$$ -/
theorem abs_sub_linearInterp_le_c4_bound {h : ℝ → ℝ} {t₀ t₁ M₄ K₃ K₂ : ℝ}
    (hlt : t₀ < t₁) (hh : ContDiffOn ℝ 4 h (Set.Icc t₀ t₁))
    (hM₄ : ∀ u ∈ Set.Icc t₀ t₁, |iteratedDerivWithin 4 h (Set.Icc t₀ t₁) u| ≤ M₄)
    (hK₃_0 : |iteratedDerivWithin 3 h (Set.Icc t₀ t₁) t₀| ≤ K₃)
    (hK₃_1 : |iteratedDerivWithin 3 h (Set.Icc t₀ t₁) t₁| ≤ K₃)
    (hK₂_0 : |iteratedDerivWithin 2 h (Set.Icc t₀ t₁) t₀| ≤ K₂)
    (hK₂_1 : |iteratedDerivWithin 2 h (Set.Icc t₀ t₁) t₁| ≤ K₂)
    {t : ℝ} (ht : t ∈ Set.Icc t₀ t₁) :
    |h t - (h t₀ + (t₁ - t₀)⁻¹ * (t - t₀) * (h t₁ - h t₀))| ≤
      (1 / 4 : ℝ) * M₄ * ((t₁ - t₀) / 2) ^ 4 +
        (1 / 2 : ℝ) * ((t₁ - t₀) / 2) ^ 2 * K₃ * ((t₁ - t₀) / 2) +
        (1 / 2 : ℝ) * ((t₁ - t₀) / 2) ^ 2 * K₂ := by
  have hh2 : ContDiffOn ℝ 2 h (Set.Icc t₀ t₁) := hh.of_le (by norm_num)
  have hpoly := abs_sub_linearInterp_le hlt hh2
    (fun u hu ↦ abs_iteratedDeriv_two_le_midpoint_bound hlt hh hM₄ hK₃_0 hK₃_1 hK₂_0 hK₂_1 hu) ht
  linarith

end Papers.arxiv_2303_09649
