module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas L. Athey, Daniel J. Tward, Ulrich
   Mueller, Laurent Younes, Joshua T. Vogelstein, Michael I. Miller, "Preserving Derivative
   Information while Transforming Neuronal Curves", arXiv:2303.09649 (v1),
   https://arxiv.org/abs/2303.09649. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.Interval.Subdivision
public import PaperLib.Topology.PL.Interval
public import Papers.arxiv_2303_09649.JetAction

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.Compact

/-!
# Error Analysis of Zeroth-Order Mapping of Piecewise-Linear Neuronal Curves

This module formalizes Proposition 1 (`[Zeroth Order Mapping Error Bound]`, `\label{eq:error2}` in
`2-erroranalysis.tex` and `\label{sup-eq:error2}` in `supplement.tex`), the affine-exactness and
identity-vanishing properties (`2-erroranalysis.tex`, lines 2--3 and 29), and the one-sided
derivative characterization of first-order splines (`methods.tex`, lines 5--8) from Athey et al.,
*Preserving Derivative Information while Transforming Neuronal Curves* (`arXiv:2303.09649v1`).

## Mathematical overview

1. **Zeroth-order mapping spline (`zerothOrderSpline`)**:
   Given a curve $c : \mathbb{R} \to \mathbb{R}^3$ sampled at knots
   $t_0 < t_1 < \dots < t_{N+1}$ and a transformation $\phi : \mathbb{R}^3 \to \mathbb{R}^3$,
   zeroth-order mapping transforms the knot positions $\{c(t_i)\} \mapsto \{\phi(c(t_i))\}$ and
   linearly interpolates consecutive mapped knots via the first-order spline
   $$g(t) = \phi(c(t_{i-1})) + \frac{t - t_{i-1}}{t_i - t_{i-1}}
     \bigl(\phi(c(t_i)) - \phi(c(t_{i-1}))\bigr) \quad \text{on } [t_{i-1}, t_i].$$
2. **One-sided derivatives of first-order splines (`panelSecantDeriv`)**:
   On each panel $[t_{i-1}, t_i]$, the first-order spline interpolating $c$ at the knots has
   constant velocity $\frac{c(t_i) - c(t_{i-1})}{t_i - t_{i-1}}$, supplying the right derivative
   $\dot{c}(t_{i-1}^+)$ at $t_{i-1}$ and the left derivative $\dot{c}(t_i^-)$ at $t_i$.
3. **Arc-length parameterized piecewise-linear curves (`IsArcLengthPiecewiseLinear`)**:
   A curve $c : [0, L] \to \mathbb{R}^3$ is a continuous, piecewise-linear curve parameterized by
   arc length with knots $0 = t_0 < t_1 < \dots < t_{N+1} = L$ if $c$ agrees with its linear
   knot interpolant on each segment $[t_{i-1}, t_i]$ and satisfies
   $\|c(t_i) - c(t_{i-1})\| = |t_i - t_{i-1}|$ (equivalently, unit speed $\|\dot{c}(t)\| = 1$ on
   each open segment).
4. **Proposition 1 (Zeroth-Order Mapping Error Bound, Eq. (2))**:
   For any $C^1$ transformation (or $C^1$ self-diffeomorphism)
   $\phi : \mathbb{R}^3 \to \mathbb{R}^3$
   and any continuous, piecewise-linear curve $c : [0, L] \to \mathbb{R}^3$ parameterized by arc
   length with knots $\{t_i\}$, the transformed curve $f = \phi \circ c$ and the zeroth-order
   first-order spline $g$ satisfy
   $$\max_{t \in [0, L]} \|f(t) - g(t)\| \le
     \max_{i,\, t \in [t_{i-1}, t_i]} \frac{1}{2}
       \bigl(\|D\phi(c(t)) - I\|\,|t_i - t_{i-1}| + \|\epsilon_i - \epsilon_{i-1}\|\bigr),$$
   where $\epsilon_i = c(t_i) - \phi(c(t_i))$ and $\|D\phi(c(t)) - I\|$ is the operator (spectral)
   norm on Euclidean 3-space.

## Main declarations

- `Papers.arxiv_2303_09649.zerothOrderPanelSpline`,
  `Papers.arxiv_2303_09649.zerothOrderSpline`
- `Papers.arxiv_2303_09649.panelSecantDeriv`,
  `Papers.arxiv_2303_09649.hasDerivWithinAt_polygonalInterp_panel`
- `Papers.arxiv_2303_09649.IsPiecewiseLinear`,
  `Papers.arxiv_2303_09649.IsArcLengthPiecewiseLinear`,
  `Papers.arxiv_2303_09649.IsArcLengthPiecewiseLinear.norm_panelSecantDeriv_eq_one`
- `Papers.arxiv_2303_09649.knotDisplacement`
- `Papers.arxiv_2303_09649.zerothOrderPanelErrorBound`,
  `Papers.arxiv_2303_09649.zerothOrderGlobalErrorBound`
- `Papers.arxiv_2303_09649.zerothOrderSpline_eq_comp_of_affineMap`,
  `Papers.arxiv_2303_09649.zerothOrderSpline_id_eq_self`,
  `Papers.arxiv_2303_09649.zerothOrderGlobalErrorBound_id`
- `Papers.arxiv_2303_09649.norm_sub_zerothOrderPanelSpline_le`,
  `Papers.arxiv_2303_09649.csSup_norm_sub_zerothOrderPanelSpline_le`,
  `Papers.arxiv_2303_09649.norm_sub_zerothOrderSpline_le_globalErrorBound`,
  `Papers.arxiv_2303_09649.csSup_norm_sub_zerothOrderSpline_le_globalErrorBound`,
  `Papers.arxiv_2303_09649.csSup_norm_sub_zerothOrderSpline_diff3_le_globalErrorBound`,
  `Papers.arxiv_2303_09649.isGreatest_zerothOrderPanelErrorAt`,
  `Papers.arxiv_2303_09649.isGreatest_norm_sub_zerothOrderSpline`

## Source correspondence

- `2-erroranalysis.tex`:
  - Affine-transformation and identity-map zero-error remarks (lines 1--3, 29):
    `IsPiecewiseLinear`, `zerothOrderSpline_eq_comp_of_affineMap`, `zerothOrderSpline_id_eq_self`,
    `zerothOrderGlobalErrorBound_id`.
  - Proposition 1 (`[Zeroth Order Mapping Error Bound]`, lines 16--25) and
    `supplement.tex` Proposition 1 (`\label{sup-eq:error2}`, lines 98--159):
    `IsArcLengthPiecewiseLinear`, `knotDisplacement`, `zerothOrderPanelErrorBound`,
    `zerothOrderGlobalErrorBound`, `norm_sub_zerothOrderPanelSpline_le`,
    `csSup_norm_sub_zerothOrderPanelSpline_le`, `norm_sub_zerothOrderSpline_le_globalErrorBound`,
    `csSup_norm_sub_zerothOrderSpline_le_globalErrorBound`,
    `csSup_norm_sub_zerothOrderSpline_diff3_le_globalErrorBound`,
    `isGreatest_zerothOrderPanelErrorAt`, `isGreatest_norm_sub_zerothOrderSpline`.
- `methods.tex` (lines 5--8):
  - One-sided derivatives at knots of first-order splines:
    `panelSecantDeriv`, `hasDerivWithinAt_polygonalInterp_panel`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function Set Topology
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2303_09649

/-! ### 1. Zeroth-Order First-Order Spline Mapping and One-Sided Knot Derivatives -/

/-- The single-panel first-order spline $g_{c_i} : \mathbb{R} \to \mathbb{R}^3$ on panel $i$
defined by the zeroth-order mapping of a curve $c$ under $\phi$ at knots
$s : \mathrm{Fin}\ (N + 2) \to \mathbb{R}$:
$g_{c_i}(t) = \phi(c(t_{i-1})) +
  \frac{t - t_{i-1}}{t_i - t_{i-1}}(\phi(c(t_i)) - \phi(c(t_{i-1})))$. -/
noncomputable def zerothOrderPanelSpline {N : ℕ} (s : Fin (N + 2) → ℝ)
    (φ : Vec3 → Vec3) (c : ℝ → Vec3) (i : Fin (N + 1)) (t : ℝ) : Vec3 :=
  TauCeti.secantAffineMap s ((φ ∘ c) ∘ s) i t

/-- Definitional expansion of `zerothOrderPanelSpline`. -/
theorem zerothOrderPanelSpline_def {N : ℕ} (s : Fin (N + 2) → ℝ)
    (φ : Vec3 → Vec3) (c : ℝ → Vec3) (i : Fin (N + 1)) (t : ℝ) :
    zerothOrderPanelSpline s φ c i t = TauCeti.secantAffineMap s ((φ ∘ c) ∘ s) i t :=
  rfl

/-- Explicit affine formula for `zerothOrderPanelSpline` matching `supplement.tex` line 110. -/
theorem zerothOrderPanelSpline_apply {N : ℕ} (s : Fin (N + 2) → ℝ)
    (φ : Vec3 → Vec3) (c : ℝ → Vec3) (i : Fin (N + 1)) (t : ℝ) :
    zerothOrderPanelSpline s φ c i t =
      φ (c (s i.castSucc)) +
        ((s i.succ - s i.castSucc)⁻¹ * (t - s i.castSucc)) •
          (φ (c (s i.succ)) - φ (c (s i.castSucc))) := by
  simp [zerothOrderPanelSpline]

/-- Global first-order spline $g : \mathbb{R} \to \mathbb{R}^3$ defined by the zeroth-order
mapping of $c$ under $\phi$ across all knots $s : \mathrm{Fin}\ (N + 2) \to \mathbb{R}$. -/
noncomputable def zerothOrderSpline {N : ℕ} (s : Fin (N + 2) → ℝ)
    (φ : Vec3 → Vec3) (c : ℝ → Vec3) (t : ℝ) : Vec3 :=
  TauCeti.polygonalInterp s ((φ ∘ c) ∘ s) t

/-- Definitional expansion of `zerothOrderSpline`. -/
theorem zerothOrderSpline_def {N : ℕ} (s : Fin (N + 2) → ℝ)
    (φ : Vec3 → Vec3) (c : ℝ → Vec3) (t : ℝ) :
    zerothOrderSpline s φ c t = TauCeti.polygonalInterp s ((φ ∘ c) ∘ s) t :=
  rfl

/-- On each closed panel $[s(i), s(i+1)]$ of a strictly monotone knot sequence $s$,
`zerothOrderSpline` agrees with `zerothOrderPanelSpline`. -/
theorem zerothOrderSpline_eq_panel {N : ℕ} {s : Fin (N + 2) → ℝ} (hs : StrictMono s)
    (φ : Vec3 → Vec3) (c : ℝ → Vec3) (i : Fin (N + 1)) {t : ℝ}
    (ht : t ∈ Set.Icc (s i.castSucc) (s i.succ)) :
    zerothOrderSpline s φ c t = zerothOrderPanelSpline s φ c i t :=
  TauCeti.polygonalInterp_eq_secantAffineMap hs ((φ ∘ c) ∘ s) i ht

/-- At every knot $s(j)$ of a strictly monotone knot sequence $s$, `zerothOrderSpline` takes the
transformed knot value $\phi(c(s(j)))$. -/
@[simp]
theorem zerothOrderSpline_knot {N : ℕ} {s : Fin (N + 2) → ℝ} (hs : StrictMono s)
    (φ : Vec3 → Vec3) (c : ℝ → Vec3) (j : Fin (N + 2)) :
    zerothOrderSpline s φ c (s j) = φ (c (s j)) :=
  TauCeti.polygonalInterp_node hs ((φ ∘ c) ∘ s) j

/-- Under `StrictMono s`, `zerothOrderSpline s φ c` is continuous on $\mathbb{R}$. -/
theorem continuous_zerothOrderSpline {N : ℕ} {s : Fin (N + 2) → ℝ} (hs : StrictMono s)
    (φ : Vec3 → Vec3) (c : ℝ → Vec3) :
    Continuous (zerothOrderSpline s φ c) :=
  TauCeti.continuous_polygonalInterp hs ((φ ∘ c) ∘ s)

/-- The finite-difference secant velocity on the $i$-th panel $[s(i), s(i+1)]$:
$\frac{c(s(i+1)) - c(s(i))}{s(i+1) - s(i)}$, which provides the one-sided knot derivatives
$\dot{c}(t_i^+)$ and $\dot{c}(t_{i+1}^-)$ of the first-order spline (`methods.tex`, lines 5--8). -/
noncomputable def panelSecantDeriv {N : ℕ} (s : Fin (N + 2) → ℝ) (c : ℝ → Vec3)
    (i : Fin (N + 1)) : Vec3 :=
  (s i.succ - s i.castSucc)⁻¹ • (c (s i.succ) - c (s i.castSucc))

/-- Definitional expansion of `panelSecantDeriv`. -/
theorem panelSecantDeriv_def {N : ℕ} (s : Fin (N + 2) → ℝ) (c : ℝ → Vec3)
    (i : Fin (N + 1)) :
    panelSecantDeriv s c i =
      (s i.succ - s i.castSucc)⁻¹ • (c (s i.succ) - c (s i.castSucc)) :=
  rfl

/-- On each closed panel $[s(i), s(i+1)]$ of a strictly monotone knot sequence $s$, the
first-order spline interpolating $c$ at $s$ has derivative within $[s(i), s(i+1)]$ equal to
`panelSecantDeriv s c i` (in particular yielding the right derivative at $s(i)$ and the left
derivative at $s(i+1)$). -/
theorem hasDerivWithinAt_polygonalInterp_panel {N : ℕ} {s : Fin (N + 2) → ℝ}
    (hs : StrictMono s) (c : ℝ → Vec3) (i : Fin (N + 1)) {t : ℝ}
    (ht : t ∈ Set.Icc (s i.castSucc) (s i.succ)) :
    HasDerivWithinAt (TauCeti.polygonalInterp s (c ∘ s)) (panelSecantDeriv s c i)
      (Set.Icc (s i.castSucc) (s i.succ)) t := by
  have hd : HasDerivAt (fun u : ℝ ↦ TauCeti.secantAffineMap s (c ∘ s) i u)
      (panelSecantDeriv s c i) t := by
    have h1 : HasDerivAt (fun u : ℝ ↦ (s i.succ - s i.castSucc)⁻¹ * (u - s i.castSucc))
        (s i.succ - s i.castSucc)⁻¹ t := by
      simpa using ((hasDerivAt_id t).sub_const (s i.castSucc)).const_mul
        (s i.succ - s i.castSucc)⁻¹
    have h2 : HasDerivAt
        (fun u : ℝ ↦ (c ∘ s) i.castSucc +
          ((s i.succ - s i.castSucc)⁻¹ * (u - s i.castSucc)) •
            ((c ∘ s) i.succ - (c ∘ s) i.castSucc))
        ((s i.succ - s i.castSucc)⁻¹ • (c (s i.succ) - c (s i.castSucc))) t := by
      simpa using (h1.smul_const ((c ∘ s) i.succ - (c ∘ s) i.castSucc)).const_add
        ((c ∘ s) i.castSucc)
    simpa [TauCeti.secantAffineMap_apply, panelSecantDeriv] using h2
  refine hd.hasDerivWithinAt.congr (fun u hu ↦ ?_) ?_
  · exact TauCeti.polygonalInterp_eq_secantAffineMap hs (c ∘ s) i hu
  · exact TauCeti.polygonalInterp_eq_secantAffineMap hs (c ∘ s) i ht

/-! ### 2. Piecewise-Linear and Arc-Length Parameterized Curves -/

/-- A curve $c : \mathbb{R} \to \mathbb{R}^3$ is a continuous, piecewise-linear curve on $[a, b]$
with knots $s : \mathrm{Fin}\ (N + 2) \to \mathbb{R}$ if $s$ is a strict interval subdivision of
$[a, b]$ ($a = s_0 < s_1 < \dots < s_{N+1} = b$) and on each panel $[s_i, s_{i+1}]$, $c$ agrees
with the affine segment connecting $c(s_i)$ and $c(s_{i+1})$. -/
def IsPiecewiseLinear {N : ℕ} (s : Fin (N + 2) → ℝ) (a b : ℝ) (c : ℝ → Vec3) : Prop :=
  Order.IsStrictIntervalSubdivision s a b ∧
    ∀ i : Fin (N + 1), ∀ t ∈ Set.Icc (s i.castSucc) (s i.succ),
      c t = TauCeti.secantAffineMap s (c ∘ s) i t

/-- Definitional expansion of `IsPiecewiseLinear`. -/
theorem isPiecewiseLinear_def {N : ℕ} (s : Fin (N + 2) → ℝ) (a b : ℝ) (c : ℝ → Vec3) :
    IsPiecewiseLinear s a b c =
      (Order.IsStrictIntervalSubdivision s a b ∧
        ∀ i : Fin (N + 1), ∀ t ∈ Set.Icc (s i.castSucc) (s i.succ),
          c t = TauCeti.secantAffineMap s (c ∘ s) i t) :=
  rfl

@[simp, grind =]
theorem isPiecewiseLinear_iff {N : ℕ} {s : Fin (N + 2) → ℝ} {a b : ℝ} {c : ℝ → Vec3} :
    IsPiecewiseLinear s a b c ↔
      Order.IsStrictIntervalSubdivision s a b ∧
        ∀ i : Fin (N + 1), ∀ t ∈ Set.Icc (s i.castSucc) (s i.succ),
          c t = TauCeti.secantAffineMap s (c ∘ s) i t :=
  Iff.rfl

/-- A curve $c : \mathbb{R} \to \mathbb{R}^3$ is a continuous, piecewise-linear curve on $[0, L]$
parameterized by arc length with knots $s : \mathrm{Fin}\ (N + 2) \to \mathbb{R}$ if:
1. $s$ is a strict interval subdivision of $[0, L]$ ($0 = s_0 < s_1 < \dots < s_{N+1} = L$),
2. on each panel $[s_i, s_{i+1}]$, $c$ agrees with the affine segment connecting $c(s_i)$ and
   $c(s_{i+1})$, and
3. each segment is parameterized by arc length: $\|c(s_{i+1}) - c(s_i)\| = |s_{i+1} - s_i|$. -/
def IsArcLengthPiecewiseLinear {N : ℕ} (s : Fin (N + 2) → ℝ) (L : ℝ) (c : ℝ → Vec3) : Prop :=
  Order.IsStrictIntervalSubdivision s 0 L ∧
    (∀ i : Fin (N + 1), ∀ t ∈ Set.Icc (s i.castSucc) (s i.succ),
      c t = TauCeti.secantAffineMap s (c ∘ s) i t) ∧
    (∀ i : Fin (N + 1), ‖c (s i.succ) - c (s i.castSucc)‖ = |s i.succ - s i.castSucc|)

/-- Definitional expansion of `IsArcLengthPiecewiseLinear`. -/
theorem isArcLengthPiecewiseLinear_def {N : ℕ} (s : Fin (N + 2) → ℝ) (L : ℝ) (c : ℝ → Vec3) :
    IsArcLengthPiecewiseLinear s L c =
      (Order.IsStrictIntervalSubdivision s 0 L ∧
        (∀ i : Fin (N + 1), ∀ t ∈ Set.Icc (s i.castSucc) (s i.succ),
          c t = TauCeti.secantAffineMap s (c ∘ s) i t) ∧
        (∀ i : Fin (N + 1), ‖c (s i.succ) - c (s i.castSucc)‖ = |s i.succ - s i.castSucc|)) :=
  rfl

@[simp, grind =]
theorem isArcLengthPiecewiseLinear_iff {N : ℕ} {s : Fin (N + 2) → ℝ} {L : ℝ} {c : ℝ → Vec3} :
    IsArcLengthPiecewiseLinear s L c ↔
      Order.IsStrictIntervalSubdivision s 0 L ∧
        (∀ i : Fin (N + 1), ∀ t ∈ Set.Icc (s i.castSucc) (s i.succ),
          c t = TauCeti.secantAffineMap s (c ∘ s) i t) ∧
        (∀ i : Fin (N + 1), ‖c (s i.succ) - c (s i.castSucc)‖ = |s i.succ - s i.castSucc|) :=
  Iff.rfl

/-- Every arc-length parameterized piecewise-linear curve is in particular piecewise linear. -/
theorem IsArcLengthPiecewiseLinear.isPiecewiseLinear {N : ℕ} {s : Fin (N + 2) → ℝ} {L : ℝ}
    {c : ℝ → Vec3} (hc : IsArcLengthPiecewiseLinear s L c) :
    IsPiecewiseLinear s 0 L c :=
  ⟨hc.1, hc.2.1⟩

/-- Every arc-length parameterized piecewise-linear curve on $[0, L]$ satisfies $0 < L$. -/
theorem IsArcLengthPiecewiseLinear.pos {N : ℕ} {s : Fin (N + 2) → ℝ} {L : ℝ} {c : ℝ → Vec3}
    (hc : IsArcLengthPiecewiseLinear s L c) : 0 < L :=
  hc.1.lt_of_pos (Nat.succ_pos N)

/-- On $[0, L]$, an arc-length parameterized piecewise-linear curve $c$ coincides with its
zeroth-order polygonal interpolant `TauCeti.polygonalInterp s (c ∘ s)`. -/
theorem IsArcLengthPiecewiseLinear.eq_polygonalInterp {N : ℕ} {s : Fin (N + 2) → ℝ}
    {L : ℝ} {c : ℝ → Vec3} (hc : IsArcLengthPiecewiseLinear s L c) {t : ℝ}
    (ht : t ∈ Set.Icc 0 L) :
    c t = TauCeti.polygonalInterp s (c ∘ s) t := by
  rw [← hc.1.isIntervalSubdivision.iUnion_Icc_castSucc_succ (Nat.succ_pos N),
    Set.mem_iUnion] at ht
  obtain ⟨i, hi⟩ := ht
  rw [hc.2.1 i t hi, TauCeti.polygonalInterp_eq_secantAffineMap hc.1.strictMono (c ∘ s) i hi]

/-- Every arc-length parameterized piecewise-linear curve $c$ is continuous on $[0, L]$. -/
theorem IsArcLengthPiecewiseLinear.continuousOn {N : ℕ} {s : Fin (N + 2) → ℝ}
    {L : ℝ} {c : ℝ → Vec3} (hc : IsArcLengthPiecewiseLinear s L c) :
    ContinuousOn c (Set.Icc 0 L) :=
  (TauCeti.continuous_polygonalInterp hc.1.strictMono (c ∘ s)).continuousOn.congr
    fun _ ht ↦ hc.eq_polygonalInterp ht

/-- Every panel of an arc-length parameterized piecewise-linear curve has unit-norm secant
velocity: $\|\dot{c}_i\| = 1$. -/
theorem IsArcLengthPiecewiseLinear.norm_panelSecantDeriv_eq_one {N : ℕ} {s : Fin (N + 2) → ℝ}
    {L : ℝ} {c : ℝ → Vec3} (hc : IsArcLengthPiecewiseLinear s L c) (i : Fin (N + 1)) :
    ‖panelSecantDeriv s c i‖ = 1 := by
  have hlt : s i.castSucc < s i.succ := hc.1.apply_castSucc_lt_succ i
  have hpos : 0 < s i.succ - s i.castSucc := sub_pos.mpr hlt
  rw [panelSecantDeriv_def, norm_smul, Real.norm_eq_abs, abs_inv, hc.2.2 i,
    inv_mul_cancel₀ (abs_ne_zero.mpr hpos.ne')]

/-! ### 3. Zero Error Under Affine Transformations and the Identity Map -/

/-- Under any affine transformation $\phi : \mathbb{R}^3 \to_{\mathrm{aff}} \mathbb{R}^3$,
zeroth-order mapping of any piecewise-linear curve introduces zero error on $[a, b]$:
$g(t) = (\phi \circ c)(t)$ for all $t \in [a, b]$ (`2-erroranalysis.tex`, lines 1--2). -/
theorem zerothOrderSpline_eq_comp_of_affineMap {N : ℕ} {s : Fin (N + 2) → ℝ} {a b : ℝ}
    {c : ℝ → Vec3} (hc : IsPiecewiseLinear s a b c) (φ : Vec3 →ᵃ[ℝ] Vec3)
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    zerothOrderSpline s φ c t = φ (c t) := by
  rw [← hc.1.isIntervalSubdivision.iUnion_Icc_castSucc_succ (Nat.succ_pos N),
    Set.mem_iUnion] at ht
  obtain ⟨i, hi⟩ := ht
  rw [zerothOrderSpline_eq_panel hc.1.strictMono φ c i hi, hc.2 i t hi,
    zerothOrderPanelSpline_apply, TauCeti.secantAffineMap_apply]
  have h := AffineMap.apply_lineMap φ (c (s i.castSucc)) (c (s i.succ))
    ((s i.succ - s i.castSucc)⁻¹ * (t - s i.castSucc))
  simpa only [Function.comp_apply, AffineMap.lineMap_apply_module', add_comm] using h.symm

/-- Under the identity transformation $\phi = \mathrm{id}$, zeroth-order mapping of a
piecewise-linear curve reproduces $c$ with zero error on $[a, b]$
(`2-erroranalysis.tex`, line 29). -/
theorem zerothOrderSpline_id_eq_self {N : ℕ} {s : Fin (N + 2) → ℝ} {a b : ℝ}
    {c : ℝ → Vec3} (hc : IsPiecewiseLinear s a b c) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    zerothOrderSpline s id c t = c t :=
  zerothOrderSpline_eq_comp_of_affineMap hc (AffineMap.id ℝ Vec3) ht

/-! ### 4. Knot Displacements and Proposition 1 (Zeroth-Order Mapping Error Bound) -/

/-- The displacement $\epsilon_i \triangleq c(t_i) - \phi(c(t_i))$ at knot $i$
(`2-erroranalysis.tex` line 24, `supplement.tex` line 106). -/
def knotDisplacement {N : ℕ} (s : Fin (N + 2) → ℝ) (φ : Vec3 → Vec3) (c : ℝ → Vec3)
    (i : Fin (N + 2)) : Vec3 :=
  c (s i) - φ (c (s i))

/-- Definitional expansion of `knotDisplacement`. -/
theorem knotDisplacement_def {N : ℕ} (s : Fin (N + 2) → ℝ) (φ : Vec3 → Vec3) (c : ℝ → Vec3)
    (i : Fin (N + 2)) :
    knotDisplacement s φ c i = c (s i) - φ (c (s i)) :=
  rfl

@[simp, grind =]
theorem knotDisplacement_id {N : ℕ} (s : Fin (N + 2) → ℝ) (c : ℝ → Vec3) (i : Fin (N + 2)) :
    knotDisplacement s id c i = 0 :=
  sub_self (c (s i))

/-- The single-panel error bound function
$\frac{1}{2}\bigl(\|D\phi(c(t)) - I\|\,|t_i - t_{i-1}| + \|\epsilon_i - \epsilon_{i-1}\|\bigr)$
evaluated at time $t$ on panel $i$. -/
noncomputable def zerothOrderPanelErrorAt {N : ℕ} (s : Fin (N + 2) → ℝ)
    (φ : Vec3 → Vec3) (c : ℝ → Vec3) (i : Fin (N + 1)) (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) *
    (‖fderiv ℝ φ (c t) - ContinuousLinearMap.id ℝ Vec3‖ * |s i.succ - s i.castSucc| +
      ‖knotDisplacement s φ c i.succ - knotDisplacement s φ c i.castSucc‖)

/-- Definitional expansion of `zerothOrderPanelErrorAt`. -/
theorem zerothOrderPanelErrorAt_def {N : ℕ} (s : Fin (N + 2) → ℝ)
    (φ : Vec3 → Vec3) (c : ℝ → Vec3) (i : Fin (N + 1)) (t : ℝ) :
    zerothOrderPanelErrorAt s φ c i t =
      (1 / 2 : ℝ) *
        (‖fderiv ℝ φ (c t) - ContinuousLinearMap.id ℝ Vec3‖ * |s i.succ - s i.castSucc| +
          ‖knotDisplacement s φ c i.succ - knotDisplacement s φ c i.castSucc‖) :=
  rfl

/-- The maximum of `zerothOrderPanelErrorAt` over $t \in [t_{i-1}, t_i]$ on panel $i$:
$$\max_{t \in [t_{i-1}, t_i]} \frac{1}{2}
  \bigl(\|D\phi(c(t)) - I\|\,|t_i - t_{i-1}| + \|\epsilon_i - \epsilon_{i-1}\|\bigr).$$ -/
noncomputable def zerothOrderPanelErrorBound {N : ℕ} (s : Fin (N + 2) → ℝ)
    (φ : Vec3 → Vec3) (c : ℝ → Vec3) (i : Fin (N + 1)) : ℝ :=
  sSup (zerothOrderPanelErrorAt s φ c i '' Set.Icc (s i.castSucc) (s i.succ))

/-- Definitional expansion of `zerothOrderPanelErrorBound`. -/
theorem zerothOrderPanelErrorBound_def {N : ℕ} (s : Fin (N + 2) → ℝ)
    (φ : Vec3 → Vec3) (c : ℝ → Vec3) (i : Fin (N + 1)) :
    zerothOrderPanelErrorBound s φ c i =
      sSup (zerothOrderPanelErrorAt s φ c i '' Set.Icc (s i.castSucc) (s i.succ)) :=
  rfl

/-- The global error bound on $[0, L]$ from Proposition 1 (Eq. (2), `\label{eq:error2}` and
`\label{sup-eq:error2}`):
$$\max_{i,\, t \in [t_{i-1}, t_i]} \frac{1}{2}
  \bigl(\|D\phi(c(t)) - I\|\,|t_i - t_{i-1}| + \|\epsilon_i - \epsilon_{i-1}\|\bigr).$$ -/
noncomputable def zerothOrderGlobalErrorBound {N : ℕ} (s : Fin (N + 2) → ℝ)
    (φ : Vec3 → Vec3) (c : ℝ → Vec3) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (zerothOrderPanelErrorBound s φ c)

/-- Definitional expansion of `zerothOrderGlobalErrorBound`. -/
theorem zerothOrderGlobalErrorBound_def {N : ℕ} (s : Fin (N + 2) → ℝ)
    (φ : Vec3 → Vec3) (c : ℝ → Vec3) :
    zerothOrderGlobalErrorBound s φ c =
      Finset.univ.sup' Finset.univ_nonempty (zerothOrderPanelErrorBound s φ c) :=
  rfl

/-- When $\phi = \mathrm{id}$, the Proposition 1 error bound vanishes identically
(`2-erroranalysis.tex`, line 29). -/
@[simp, grind =]
theorem zerothOrderGlobalErrorBound_id {N : ℕ} {s : Fin (N + 2) → ℝ} (hs : StrictMono s)
    (c : ℝ → Vec3) :
    zerothOrderGlobalErrorBound s id c = 0 := by
  have hpanel : ∀ i : Fin (N + 1), zerothOrderPanelErrorBound s id c i = 0 := by
    intro i
    have hne : (Set.Icc (s i.castSucc) (s i.succ)).Nonempty :=
      Set.nonempty_Icc.mpr (hs i.castSucc_lt_succ).le
    have hat : ∀ t : ℝ, zerothOrderPanelErrorAt s id c i t = 0 := by
      intro t
      simp [zerothOrderPanelErrorAt]
    rw [zerothOrderPanelErrorBound_def,
      show zerothOrderPanelErrorAt s id c i '' Set.Icc (s i.castSucc) (s i.succ) = {0} from by
        ext y
        simp [hat, hne]]
    exact csSup_singleton 0
  simp [zerothOrderGlobalErrorBound, hpanel]

/-- Bidirectional mean-value bound on $[0, 1]$ (`supplement.tex`, lines 130--137):
if $h : \mathbb{R} \to \mathbb{R}^3$ vanishes at $0$ and $1$ and has derivative bounded by $M$
on $[0, 1]$, then $\|h(\tau)\| \le \frac{1}{2} M$ for all $\tau \in [0, 1]$. -/
private lemma norm_le_half_of_eq_zero_endpoints {h h' : ℝ → Vec3} {M : ℝ}
    (h0 : h 0 = 0) (h1 : h 1 = 0)
    (hh' : ∀ u ∈ Set.Icc (0 : ℝ) 1, HasDerivAt h (h' u) u)
    (hM : ∀ u ∈ Set.Icc (0 : ℝ) 1, ‖h' u‖ ≤ M)
    {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    ‖h τ‖ ≤ (1 / 2 : ℝ) * M := by
  have hM_nn : 0 ≤ M := (norm_nonneg (h' 0)).trans (hM 0 ⟨le_rfl, zero_le_one⟩)
  have hcont : ContinuousOn h (Set.Icc 0 1) :=
    fun u hu ↦ (hh' u hu).continuousAt.continuousWithinAt
  rcases le_total τ (1 / 2 : ℝ) with hle | hge
  · have hsub : Set.Icc 0 τ ⊆ Set.Icc 0 1 := Set.Icc_subset_Icc_right hτ.2
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := h) (f' := h') (s := Set.Icc 0 τ) (C := M)
      (fun u hu ↦ (hh' u (hsub hu)).hasDerivWithinAt)
      (fun u hu ↦ hM u (hsub hu)) (convex_Icc 0 τ) ⟨le_rfl, hτ.1⟩ ⟨hτ.1, le_rfl⟩
    rw [h0, sub_zero, Real.norm_eq_abs, sub_zero, abs_of_nonneg hτ.1] at hmvt
    calc ‖h τ‖ ≤ M * τ := hmvt
      _ ≤ M * (1 / 2) := mul_le_mul_of_nonneg_left hle hM_nn
      _ = (1 / 2 : ℝ) * M := by ring
  · have hsub : Set.Icc τ 1 ⊆ Set.Icc 0 1 := Set.Icc_subset_Icc_left hτ.1
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := h) (f' := h') (s := Set.Icc τ 1) (C := M)
      (fun u hu ↦ (hh' u (hsub hu)).hasDerivWithinAt)
      (fun u hu ↦ hM u (hsub hu)) (convex_Icc τ 1) ⟨le_rfl, hτ.2⟩ ⟨hτ.2, le_rfl⟩
    rw [h1, zero_sub, norm_neg, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hτ.2)] at hmvt
    calc ‖h τ‖ ≤ M * (1 - τ) := hmvt
      _ ≤ M * (1 / 2) := mul_le_mul_of_nonneg_left (by linarith) hM_nn
      _ = (1 / 2 : ℝ) * M := by ring

/-- **Single-panel Zeroth-Order Mapping Error Bound (`supplement.tex`, lines 110--150)**:
For any $C^1$ transformation $\phi : \mathbb{R}^3 \to \mathbb{R}^3$, any arc-length
parameterized piecewise-linear curve $c$ on $[0, L]$ with knots $s$, any panel $i$, and any
$t \in [s(i), s(i+1)]$,
$$\|(\phi \circ c)(t) - g_{c_i}(t)\| \le
  \max_{u \in [s(i), s(i+1)]} \frac{1}{2}
    \bigl(\|D\phi(c(u)) - I\|\,|s(i+1) - s(i)| + \|\epsilon_{i+1} - \epsilon_i\|\bigr).$$ -/
theorem norm_sub_zerothOrderPanelSpline_le {N : ℕ} {s : Fin (N + 2) → ℝ} {L : ℝ}
    {c : ℝ → Vec3} {φ : Vec3 → Vec3}
    (hc : IsArcLengthPiecewiseLinear s L c) (hφ : ContDiff ℝ 1 φ)
    (i : Fin (N + 1)) {t : ℝ} (ht : t ∈ Set.Icc (s i.castSucc) (s i.succ)) :
    ‖φ (c t) - zerothOrderPanelSpline s φ c i t‖ ≤ zerothOrderPanelErrorBound s φ c i := by
  set t₀ := s i.castSucc
  set t₁ := s i.succ
  have hlt : t₀ < t₁ := hc.1.apply_castSucc_lt_succ i
  have hpos : 0 < t₁ - t₀ := sub_pos.mpr hlt
  set c₀ := c t₀
  set c₁ := c t₁
  let σ : ℝ → ℝ := fun u ↦ t₀ + u * (t₁ - t₀)
  let c' : ℝ → Vec3 := fun u ↦ c₀ + u • (c₁ - c₀)
  let h : ℝ → Vec3 := fun u ↦ φ (c' u) - (φ c₀ + u • (φ c₁ - φ c₀))
  let h' : ℝ → Vec3 := fun u ↦ fderiv ℝ φ (c' u) (c₁ - c₀) - (φ c₁ - φ c₀)
  have hσ_mem : ∀ u ∈ Set.Icc (0 : ℝ) 1, σ u ∈ Set.Icc t₀ t₁ := by
    intro u hu
    refine ⟨?_, ?_⟩
    · dsimp [σ]; nlinarith [hu.1]
    · dsimp [σ]; nlinarith [hu.2]
  have hc'_eq : ∀ u ∈ Set.Icc (0 : ℝ) 1, c (σ u) = c' u := by
    intro u hu
    rw [hc.2.1 i (σ u) (hσ_mem u hu), TauCeti.secantAffineMap_apply]
    dsimp [σ, c', c₀, c₁, t₀, t₁]
    have hcancel : (t₁ - t₀)⁻¹ * (t₀ + u * (t₁ - t₀) - t₀) = u := by
      field_simp [hpos.ne']
      ring
    rw [hcancel]
  have hcont_err : ContinuousOn (zerothOrderPanelErrorAt s φ c i) (Set.Icc t₀ t₁) := by
    unfold zerothOrderPanelErrorAt
    have hc_cont : ContinuousOn c (Set.Icc t₀ t₁) :=
      hc.continuousOn.mono (Set.Icc_subset_Icc (hc.1.isIntervalSubdivision.mem_Icc i.castSucc).1
        (hc.1.isIntervalSubdivision.mem_Icc i.succ).2)
    have hDφ_cont : Continuous (fun x : Vec3 ↦ ‖fderiv ℝ φ x - ContinuousLinearMap.id ℝ Vec3‖) :=
      ((hφ.continuous_fderiv one_ne_zero).sub continuous_const).norm
    exact continuousOn_const.mul
      (((hDφ_cont.comp_continuousOn hc_cont).mul continuousOn_const).add continuousOn_const)
  have hbdd_err : BddAbove (zerothOrderPanelErrorAt s φ c i '' Set.Icc t₀ t₁) :=
    (isCompact_Icc.image_of_continuousOn hcont_err).bddAbove
  have hh' : ∀ u ∈ Set.Icc (0 : ℝ) 1, HasDerivAt h (h' u) u := by
    intro u _
    have hc'_d : HasDerivAt c' (c₁ - c₀) u := by
      simpa [c'] using ((hasDerivAt_id u).smul_const (c₁ - c₀)).const_add c₀
    have hφ_d : HasDerivAt (fun v ↦ φ (c' v)) (fderiv ℝ φ (c' u) (c₁ - c₀)) u :=
      HasFDerivAt.comp_hasDerivAt u
        ((hφ.differentiable one_ne_zero (c' u)).hasFDerivAt) hc'_d
    have hg_d : HasDerivAt (fun v : ℝ ↦ φ c₀ + v • (φ c₁ - φ c₀)) (φ c₁ - φ c₀) u := by
      simpa using ((hasDerivAt_id u).smul_const (φ c₁ - φ c₀)).const_add (φ c₀)
    exact hφ_d.sub hg_d
  have hh'_bound : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      ‖h' u‖ ≤ 2 * zerothOrderPanelErrorBound s φ c i := by
    intro u hu
    have hdecomp : h' u =
        (fderiv ℝ φ (c' u) - ContinuousLinearMap.id ℝ Vec3) (c₁ - c₀) +
          (knotDisplacement s φ c i.succ - knotDisplacement s φ c i.castSucc) := by
      dsimp [h', knotDisplacement, c₀, c₁, t₀, t₁]
      simp only [sub_apply, ContinuousLinearMap.id_apply]
      abel
    have hnorm : ‖h' u‖ ≤ 2 * zerothOrderPanelErrorAt s φ c i (σ u) := by
      rw [hdecomp, ← hc'_eq u hu]
      calc ‖(fderiv ℝ φ (c (σ u)) - ContinuousLinearMap.id ℝ Vec3) (c₁ - c₀) +
            (knotDisplacement s φ c i.succ - knotDisplacement s φ c i.castSucc)‖
          ≤ ‖(fderiv ℝ φ (c (σ u)) - ContinuousLinearMap.id ℝ Vec3) (c₁ - c₀)‖ +
              ‖knotDisplacement s φ c i.succ - knotDisplacement s φ c i.castSucc‖ :=
            norm_add_le _ _
        _ ≤ ‖fderiv ℝ φ (c (σ u)) - ContinuousLinearMap.id ℝ Vec3‖ * ‖c₁ - c₀‖ +
              ‖knotDisplacement s φ c i.succ - knotDisplacement s φ c i.castSucc‖ := by
            gcongr
            exact ContinuousLinearMap.le_opNorm _ _
        _ = 2 * zerothOrderPanelErrorAt s φ c i (σ u) := by
            rw [zerothOrderPanelErrorAt_def, hc.2.2 i]
            ring
    refine hnorm.trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
    exact le_csSup hbdd_err ⟨σ u, hσ_mem u hu, rfl⟩
  let τ : ℝ := (t₁ - t₀)⁻¹ * (t - t₀)
  have hτ_mem : τ ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨mul_nonneg (inv_nonneg.mpr hpos.le) (sub_nonneg.mpr ht.1), ?_⟩
    rw [inv_mul_le_iff₀ hpos, mul_one]
    linarith [ht.2]
  have hστ : σ τ = t := by
    dsimp [σ, τ]
    rw [mul_comm ((t₁ - t₀)⁻¹), mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one, add_sub_cancel]
  have h_eq : φ (c t) - zerothOrderPanelSpline s φ c i t = h τ := by
    dsimp [h, τ]
    rw [← hc'_eq τ hτ_mem, hστ, zerothOrderPanelSpline_apply]
  rw [h_eq]
  have h0 : h 0 = 0 := by simp [h, c']
  have h1 : h 1 = 0 := by simp [h, c']
  calc ‖h τ‖ ≤ (1 / 2 : ℝ) * (2 * zerothOrderPanelErrorBound s φ c i) :=
        norm_le_half_of_eq_zero_endpoints h0 h1 hh' hh'_bound hτ_mem
    _ = zerothOrderPanelErrorBound s φ c i := by ring

/-- **Single-panel supremum Zeroth-Order Mapping Error Bound (`supplement.tex`, line 148)**:
$$\max_{t \in [t_{i-1}, t_i]} \|f_{c_i}(t) - g_{c_i}(t)\| \le
  \max_{t \in [t_{i-1}, t_i]} \frac{1}{2}
    \bigl(\|D\phi(c(t)) - I\|\,|t_i - t_{i-1}| + \|\epsilon_i - \epsilon_{i-1}\|\bigr).$$ -/
theorem csSup_norm_sub_zerothOrderPanelSpline_le {N : ℕ} {s : Fin (N + 2) → ℝ} {L : ℝ}
    {c : ℝ → Vec3} {φ : Vec3 → Vec3}
    (hc : IsArcLengthPiecewiseLinear s L c) (hφ : ContDiff ℝ 1 φ) (i : Fin (N + 1)) :
    sSup ((fun t ↦ ‖φ (c t) - zerothOrderPanelSpline s φ c i t‖) ''
      Set.Icc (s i.castSucc) (s i.succ)) ≤ zerothOrderPanelErrorBound s φ c i := by
  have hne : (Set.Icc (s i.castSucc) (s i.succ)).Nonempty :=
    Set.nonempty_Icc.mpr (hc.1.apply_castSucc_lt_succ i).le
  refine csSup_le (hne.image _) ?_
  rintro _ ⟨t, ht, rfl⟩
  exact norm_sub_zerothOrderPanelSpline_le hc hφ i ht

/-- **Pointwise Proposition 1 (Zeroth-Order Mapping Error Bound on $[0, L]$)**:
For every $t \in [0, L]$,
$$\|(\phi \circ c)(t) - g(t)\| \le
  \max_{i,\, u \in [t_{i-1}, t_i]} \frac{1}{2}
    \bigl(\|D\phi(c(u)) - I\|\,|t_i - t_{i-1}| + \|\epsilon_i - \epsilon_{i-1}\|\bigr).$$ -/
theorem norm_sub_zerothOrderSpline_le_globalErrorBound {N : ℕ} {s : Fin (N + 2) → ℝ} {L : ℝ}
    {c : ℝ → Vec3} {φ : Vec3 → Vec3}
    (hc : IsArcLengthPiecewiseLinear s L c) (hφ : ContDiff ℝ 1 φ)
    {t : ℝ} (ht : t ∈ Set.Icc 0 L) :
    ‖φ (c t) - zerothOrderSpline s φ c t‖ ≤ zerothOrderGlobalErrorBound s φ c := by
  rw [← hc.1.isIntervalSubdivision.iUnion_Icc_castSucc_succ (Nat.succ_pos N),
    Set.mem_iUnion] at ht
  obtain ⟨i, hi⟩ := ht
  rw [zerothOrderSpline_eq_panel hc.1.strictMono φ c i hi]
  exact (norm_sub_zerothOrderPanelSpline_le hc hφ i hi).trans
    (Finset.le_sup' (zerothOrderPanelErrorBound s φ c) (Finset.mem_univ i))

/-- **Proposition 1 (`[Zeroth Order Mapping Error Bound]`, Eq. (2) / `\label{eq:error2}` and
`\label{sup-eq:error2}`)**:
For any $C^1$ transformation $\phi : \mathbb{R}^3 \to \mathbb{R}^3$ and any continuous,
piecewise-linear curve $c : [0, L] \to \mathbb{R}^3$ parameterized by arc length with knots
$\{t_i\}$, the transformed curve $f = \phi \circ c$ and the zeroth-order first-order spline $g$
satisfy
$$\max_{t \in [0, L]} \|f(t) - g(t)\| \le
  \max_{i,\, t \in [t_{i-1}, t_i]} \frac{1}{2}
    \bigl(\|D\phi(c(t)) - I\|\,|t_i - t_{i-1}| + \|\epsilon_i - \epsilon_{i-1}\|\bigr).$$ -/
theorem csSup_norm_sub_zerothOrderSpline_le_globalErrorBound {N : ℕ} {s : Fin (N + 2) → ℝ}
    {L : ℝ} {c : ℝ → Vec3} {φ : Vec3 → Vec3}
    (hc : IsArcLengthPiecewiseLinear s L c) (hφ : ContDiff ℝ 1 φ) :
    sSup ((fun t ↦ ‖φ (c t) - zerothOrderSpline s φ c t‖) '' Set.Icc 0 L) ≤
      zerothOrderGlobalErrorBound s φ c := by
  have hne : (Set.Icc 0 L).Nonempty := Set.nonempty_Icc.mpr hc.pos.le
  refine csSup_le (hne.image _) ?_
  rintro _ ⟨t, ht, rfl⟩
  exact norm_sub_zerothOrderSpline_le_globalErrorBound hc hφ ht

/-- **Proposition 1 for a $C^1$ Self-Diffeomorphism $\phi \in \mathrm{Diff}^1(\mathbb{R}^3)$**:
Specializes `csSup_norm_sub_zerothOrderSpline_le_globalErrorBound` directly to any $C^1$
self-diffeomorphism `φ : Diff3 (1 : ℕ)` of $\mathbb{R}^3$. -/
theorem csSup_norm_sub_zerothOrderSpline_diff3_le_globalErrorBound {N : ℕ}
    {s : Fin (N + 2) → ℝ} {L : ℝ} {c : ℝ → Vec3}
    (hc : IsArcLengthPiecewiseLinear s L c) (φ : Diff3 (1 : ℕ)) :
    sSup ((fun t ↦ ‖φ (c t) - zerothOrderSpline s φ c t‖) '' Set.Icc 0 L) ≤
      zerothOrderGlobalErrorBound s φ c :=
  csSup_norm_sub_zerothOrderSpline_le_globalErrorBound hc (contDiff_of_diff3 φ)

/-- The single-panel supremum `zerothOrderPanelErrorBound s φ c i` is an attained maximum
(`IsGreatest`) on the compact panel $[s(i), s(i+1)]$. -/
theorem isGreatest_zerothOrderPanelErrorAt {N : ℕ} {s : Fin (N + 2) → ℝ} {L : ℝ}
    {c : ℝ → Vec3} {φ : Vec3 → Vec3} (hc : IsArcLengthPiecewiseLinear s L c)
    (hφ : ContDiff ℝ 1 φ) (i : Fin (N + 1)) :
    IsGreatest (zerothOrderPanelErrorAt s φ c i '' Set.Icc (s i.castSucc) (s i.succ))
      (zerothOrderPanelErrorBound s φ c i) := by
  have hne : (Set.Icc (s i.castSucc) (s i.succ)).Nonempty :=
    Set.nonempty_Icc.mpr (hc.1.apply_castSucc_lt_succ i).le
  have hc_cont : ContinuousOn c (Set.Icc (s i.castSucc) (s i.succ)) :=
    hc.continuousOn.mono (Set.Icc_subset_Icc (hc.1.isIntervalSubdivision.mem_Icc i.castSucc).1
      (hc.1.isIntervalSubdivision.mem_Icc i.succ).2)
  have hDφ_cont : Continuous (fun x : Vec3 ↦ ‖fderiv ℝ φ x - ContinuousLinearMap.id ℝ Vec3‖) :=
    ((hφ.continuous_fderiv one_ne_zero).sub continuous_const).norm
  have hcont : ContinuousOn (zerothOrderPanelErrorAt s φ c i)
      (Set.Icc (s i.castSucc) (s i.succ)) := by
    unfold zerothOrderPanelErrorAt
    exact continuousOn_const.mul
      (((hDφ_cont.comp_continuousOn hc_cont).mul continuousOn_const).add continuousOn_const)
  have hcomp : IsCompact (zerothOrderPanelErrorAt s φ c i '' Set.Icc (s i.castSucc) (s i.succ)) :=
    isCompact_Icc.image_of_continuousOn hcont
  exact hcomp.isGreatest_sSup (hne.image _)

/-- The global zeroth-order mapping error supremum on $[0, L]$ is an attained maximum
(`IsGreatest`) on the compact interval $[0, L]$. -/
theorem isGreatest_norm_sub_zerothOrderSpline {N : ℕ} {s : Fin (N + 2) → ℝ} {L : ℝ}
    {c : ℝ → Vec3} {φ : Vec3 → Vec3} (hc : IsArcLengthPiecewiseLinear s L c)
    (hφ : ContDiff ℝ 1 φ) :
    IsGreatest ((fun t ↦ ‖φ (c t) - zerothOrderSpline s φ c t‖) '' Set.Icc 0 L)
      (sSup ((fun t ↦ ‖φ (c t) - zerothOrderSpline s φ c t‖) '' Set.Icc 0 L)) := by
  have hne : (Set.Icc 0 L).Nonempty := Set.nonempty_Icc.mpr hc.pos.le
  have hcont : ContinuousOn (fun t ↦ ‖φ (c t) - zerothOrderSpline s φ c t‖) (Set.Icc 0 L) :=
    ((hφ.continuous.comp_continuousOn hc.continuousOn).sub
      (continuous_zerothOrderSpline hc.1.strictMono φ c).continuousOn).norm
  exact (isCompact_Icc.image_of_continuousOn hcont).isGreatest_sSup (hne.image _)

/-! ### 5. Concrete Non-Degenerate 3D Witness for Proposition 1 -/

/-- Joint intended-domain non-vacuity witness for Proposition 1:
the two-segment 3D L-shaped curve $c : [0, 2] \to \mathbb{R}^3$ with knots $s = (0, 1, 2)$ and
knot positions $(0, 0, 0) \to (0, 1, 0) \to (0, 1, 1)$ is a continuous, non-collinear
piecewise-linear curve parameterized by arc length (`IsArcLengthPiecewiseLinear s 2 c`), and
under the nonlinear $C^1$ self-diffeomorphism `quadraticShearDiff3 1`, the zeroth-order mapping
produces a strictly positive midpoint error $\|(\phi \circ c)(1/2) - g(1/2)\| = 1/4 > 0$ bounded
by `zerothOrderGlobalErrorBound s φ c`. -/
theorem exists_arcLengthPiecewiseLinear_zerothOrderError_witness :
    let s : Fin 3 → ℝ := ![0, 1, 2]
    let v : Fin 3 → Vec3 :=
      ![WithLp.toLp 2 ![0, 0, 0], WithLp.toLp 2 ![0, 1, 0], WithLp.toLp 2 ![0, 1, 1]]
    let c : ℝ → Vec3 := TauCeti.polygonalInterp s v
    let φ : Diff3 (1 : ℕ) := quadraticShearDiff3 (1 : ℕ)
    IsArcLengthPiecewiseLinear s 2 c ∧
      ‖φ (c (1 / 2 : ℝ)) - zerothOrderSpline s φ c (1 / 2 : ℝ)‖ = (1 / 4 : ℝ) ∧
      (1 / 4 : ℝ) ≤ zerothOrderGlobalErrorBound s φ c ∧
      sSup ((fun t ↦ ‖φ (c t) - zerothOrderSpline s φ c t‖) '' Set.Icc 0 2) ≤
        zerothOrderGlobalErrorBound s φ c := by
  let s : Fin 3 → ℝ := ![0, 1, 2]
  let v : Fin 3 → Vec3 :=
    ![WithLp.toLp 2 ![0, 0, 0], WithLp.toLp 2 ![0, 1, 0], WithLp.toLp 2 ![0, 1, 1]]
  let c : ℝ → Vec3 := TauCeti.polygonalInterp s v
  let φ : Diff3 (1 : ℕ) := quadraticShearDiff3 (1 : ℕ)
  have hs_mono : StrictMono s := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [s] at hij ⊢
  have hs_sub : Order.IsStrictIntervalSubdivision s 0 2 :=
    Order.isStrictIntervalSubdivision_iff.mpr ⟨hs_mono, rfl, rfl⟩
  have hcs_eq_v : c ∘ s = v := by
    funext j
    exact TauCeti.polygonalInterp_node hs_mono v j
  have hunit_e1 : ‖(WithLp.toLp 2 ![(0 : ℝ), 1, 0] : Vec3)‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_three]
  have hunit_e2 : ‖(WithLp.toLp 2 ![(0 : ℝ), 0, 1] : Vec3)‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_three]
  have hc_arc : IsArcLengthPiecewiseLinear s 2 c := by
    refine ⟨hs_sub, fun i t ht ↦ ?_, fun i ↦ ?_⟩
    · rw [hcs_eq_v]
      exact TauCeti.polygonalInterp_eq_secantAffineMap hs_mono v i ht
    · change ‖(c ∘ s) i.succ - (c ∘ s) i.castSucc‖ = |s i.succ - s i.castSucc|
      rw [hcs_eq_v]
      fin_cases i
      · have hdiff : v 1 - v 0 = WithLp.toLp 2 ![(0 : ℝ), 1, 0] := by
          ext k
          fin_cases k <;> simp [v]
        change ‖v 1 - v 0‖ = |s 1 - s 0|
        rw [hdiff, hunit_e1]
        norm_num [s]
      · have hdiff : v 2 - v 1 = WithLp.toLp 2 ![(0 : ℝ), 0, 1] := by
          ext k
          fin_cases k <;> simp [v]
        change ‖v 2 - v 1‖ = |s 2 - s 1|
        rw [hdiff, hunit_e2]
        norm_num [s]
  have hmem_half : (1 / 2 : ℝ) ∈ Set.Icc (s (0 : Fin 2).castSucc) (s (0 : Fin 2).succ) := by
    change (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1
    constructor <;> norm_num
  have hc_half : c (1 / 2 : ℝ) = WithLp.toLp 2 ![0, (1 / 2 : ℝ), 0] := by
    rw [hc_arc.2.1 0 (1 / 2 : ℝ) hmem_half, hcs_eq_v, TauCeti.secantAffineMap_apply]
    ext k
    fin_cases k <;> simp [s, v]
  have hg_half : zerothOrderSpline s φ c (1 / 2 : ℝ) =
      WithLp.toLp 2 ![(1 / 2 : ℝ), (1 / 2 : ℝ), 0] := by
    rw [zerothOrderSpline_eq_panel hs_mono φ c 0 hmem_half, zerothOrderPanelSpline_apply,
      show c (s (0 : Fin 2).castSucc) = (c ∘ s) 0 from rfl,
      show c (s (0 : Fin 2).succ) = (c ∘ s) 1 from rfl, hcs_eq_v]
    ext k
    fin_cases k <;> simp [s, v, φ, quadraticShearMap_def]
  have hφc_half : φ (c (1 / 2 : ℝ)) = WithLp.toLp 2 ![(1 / 4 : ℝ), (1 / 2 : ℝ), 0] := by
    rw [hc_half]
    ext k
    fin_cases k <;> simp [φ, quadraticShearMap_def]; norm_num
  have herr_half : ‖φ (c (1 / 2 : ℝ)) - zerothOrderSpline s φ c (1 / 2 : ℝ)‖ = (1 / 4 : ℝ) := by
    rw [hφc_half, hg_half, EuclideanSpace.norm_eq]
    simp only [Fin.sum_univ_three, PiLp.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      Real.norm_eq_abs]
    rw [show |(1 / 4 : ℝ) - 1 / 2| ^ 2 + |(1 / 2 : ℝ) - 1 / 2| ^ 2 + |(0 : ℝ) - 0| ^ 2 =
      (1 / 4 : ℝ) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  have hle_glob : (1 / 4 : ℝ) ≤ zerothOrderGlobalErrorBound s φ c := by
    rw [← herr_half]
    exact norm_sub_zerothOrderSpline_le_globalErrorBound hc_arc (contDiff_of_diff3 φ)
      (by constructor <;> norm_num)
  exact ⟨hc_arc, herr_half, hle_glob,
    csSup_norm_sub_zerothOrderSpline_diff3_le_globalErrorBound hc_arc φ⟩

end Papers.arxiv_2303_09649
