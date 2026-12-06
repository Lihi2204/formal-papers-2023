module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Rossafi, Abdelkarim Kari, Arsalan
   Hojjat Ansari, "C-class functions and fixed points for weakly contractive mappings in
   rectangular b-metric spaces", arXiv:2305.11925, https://arxiv.org/abs/2305.11925. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.MetricSpace.RectangularBMetricSpace.Basic
public import PaperLib.Topology.MetricSpace.RectangularBMetricSpace.ControlFunction
public import Papers.arxiv_2305_11925.Preliminaries
public import Papers.arxiv_2305_11925.ExampleSpace

import Mathlib.Tactic

/-!
# Monotone Triples and Convex $C$-Class $F$-Generalized Weak Contractions

This module formalizes Section 3, Part 2 (`main.tex`, lines
1334–1829) of Mohamed Rossafi, Abdelkarim Kari, and Arsalan Hojjat Ansari, *"C-class functions
and fixed points for weakly contractive mappings in rectangular $b$-metric spaces"*
(`arXiv:2305.11925`, CC BY 4.0), verified in Lean with standard axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Monotone triples (Definition 3.10 & Examples 3.11–3.12)**: `IsMonotoneTriple` (aliased to
   `IsMonotoneCClassTriple`), equivalence characterizations, positive monotonicity of
   $(\psi, \sqrt{\cdot}, (s, t) \mapsto s - t)$ for Ansari's piecewise gauge
   $\psi = \text{ansariSqrtSqGauge}$ (`isMonotoneTriple_example311`), and failure of monotonicity
   for both $\varphi(x) = x^2$ (`not_isMonotoneTriple_example312`) and $\varphi(x) = x^2 / 2$
   (`not_isMonotoneTriple_half_sq`).
2. **Convex $C$-class $F$-generalized weak contractions (Definition 3.13)**: the weighted
   displacement sum `convexWeakContractionSum` with weights $a, b, c \ge 0$, $a + b + c > 0$,
   its nonnegativity and domination by `weakContractionMax`, and the contraction predicate
   `IsConvexCClassGeneralizedWeakContraction`.
3. **Fixed-point existence and uniqueness (Theorem 3.14)**:
   `existsUnique_fixedPt_of_isConvexCClassGeneralizedWeakContraction`, proved on any nonempty
   complete rectangular $b$-metric space with coefficient $s \ge 1$ via Picard iteration,
   treating both the injective non-Cauchy subsequence extraction case and the periodic orbit
   case.
4. **Joint non-vacuity witness on the Example 3.9 space**: instantiation of Theorem 3.14 on
   `(FourPointIntervalSpace, fourPointIntervalDist)` ($s = 3$) for `fourPointStepMap` with
   potential $z \mapsto 16 z$, weights $(1, 1, 1)$, gauge `ansariSqrtSqGauge`, control
   $x \mapsto x^2 / 2$, and $C$-class function $(s, t) \mapsto s - t$
   (`isConvexCClassGeneralizedWeakContraction_fourPointStepMap`,
   `existsUnique_fixedPt_fourPointStepMap_convex`).

## Main declarations

- `IsMonotoneTriple`, `isMonotoneTriple_def`, `isMonotoneTriple_iff`,
  `isMonotoneTriple_iff_monotoneOn`, `isMonotoneTriple_example311`,
  `not_isMonotoneTriple_example312`, `not_isMonotoneTriple_half_sq`.
- `convexWeakContractionSum`, `convexWeakContractionSum_def`,
  `convexWeakContractionSum_apply`, `convexWeakContractionSum_nonneg`,
  `convexWeakContractionSum_le_weakContractionMax`,
  `IsConvexCClassGeneralizedWeakContraction`, `isConvexCClassGeneralizedWeakContraction_def`,
  `isConvexCClassGeneralizedWeakContraction_iff`.
- `existsUnique_fixedPt_of_isConvexCClassGeneralizedWeakContraction`.
- `isConvexCClassGeneralizedWeakContraction_fourPointStepMap`,
  `existsUnique_fixedPt_fourPointStepMap_convex`.

## Source correspondence

All declarations live in `namespace Papers.arxiv_2305_11925` (`main.tex`, lines 1334–1829):
- Lines 1334–1342 (Definition 3.10): `IsMonotoneTriple`, `isMonotoneTriple_def`,
  `isMonotoneTriple_iff`, `isMonotoneTriple_iff_monotoneOn`.
- Lines 1344–1355 (Example 3.11): `isMonotoneTriple_example311`.
- Lines 1357–1368 (Example 3.12): `not_isMonotoneTriple_example312`,
  `not_isMonotoneTriple_half_sq`.
- Lines 1370–1390 (Definition 3.13): `convexWeakContractionSum`,
  `convexWeakContractionSum_def`, `convexWeakContractionSum_apply`,
  `convexWeakContractionSum_nonneg`, `convexWeakContractionSum_le_weakContractionMax`,
  `IsConvexCClassGeneralizedWeakContraction`, `isConvexCClassGeneralizedWeakContraction_def`,
  `isConvexCClassGeneralizedWeakContraction_iff`.
- Lines 1392–1829 (Theorem 3.14):
  `existsUnique_fixedPt_of_isConvexCClassGeneralizedWeakContraction`.
- Joint non-vacuity witness on Example 3.9 (`main.tex`, lines 1053–1332, adapted to lines
  1370–1397): `isConvexCClassGeneralizedWeakContraction_fourPointStepMap`,
  `existsUnique_fixedPt_fourPointStepMap_convex`.

## Formalization Notes

- **Erratum 1 (Endpoint exclusion in Definition 2.1, `main.tex:105–116`)**: Theorem 3.14 relies
  on Kari–Rossafi Lemma 2.4
  (`IsRectangularBMetric.exists_subseq_tendsto_of_not_isCauchySeq_of_injective`) and Roshan
  Lemma 2.3 (`IsRectangularBMetric.exists_subseq_tendsto_dist_of_isCauchySeq_of_injective`),
  which hold on rectangular $b$-metric spaces with $u, v \notin \{x, y\}$ distinct.
- **Proof slips in Theorem 3.14 (`main.tex:1404, 1433, 1487, 1524–1525, 1631–1654, 1761`)**:
  - `main.tex:1404` writes $x_{n_0} = x_{n_0 + 1} = 0$ (meaning $x_{n_0} = x_{n_0 + 1}$ in an
    arbitrary set $X$); `main.tex:1433` writes $\varphi(Tx_{n+1})$ inside $M(x_{n-1}, x_n)$
    (meaning $\varphi(x_{n+1})$); `main.tex:1487` invokes lower semicontinuity of $\phi$ where
    joint continuity of $F$ and continuity of $\phi \in \Phi_u$ on $[0, \infty)$ apply.
  - `main.tex:1524–1525` drops weights $b, c$ in $M(x_{n-1}, x_{n+1})$, and
    `main.tex:1631–1654, 1693, 1766` replace the convex combination $M$ by $\max$; the
    contraction proof uses $M(x_n, x_{n+2}) \le \max\{a_n, b_n\}$ and passes directly to the
    limit in $M(x_{m(k)}, x_{n(k)}) \to \frac{a}{a + b + c} L_1 \le L_1$ and
    $M(x_{\sigma(k)}, z) \to \frac{c}{a + b + c}(d(z, Tz) + \varphi(Tz))$.
  - `main.tex:1761` writes $q > 0$ for the period $n > 0$.
-/

public section

open Filter Set PaperLib
open scoped Topology

namespace Papers.arxiv_2305_11925

/-! ### Definition 3.10 and Examples 3.11–3.12: Monotone $(\psi, \varphi, F)$-Triples -/

section MonotoneTriples

/-- Definition 3.10: a triple $(\psi, \varphi, F)$ is *monotone* on $[0, \infty)$ if
$x \le y \implies F(\psi(x), \varphi(x)) \le F(\psi(y), \varphi(y))$ for all $x, y \ge 0$. -/
abbrev IsMonotoneTriple (ψ φ : ℝ → ℝ) (F : ℝ → ℝ → ℝ) : Prop :=
  IsMonotoneCClassTriple ψ φ F

/-- Definitional unfolding of `IsMonotoneTriple`. -/
lemma isMonotoneTriple_def (ψ φ : ℝ → ℝ) (F : ℝ → ℝ → ℝ) :
    IsMonotoneTriple ψ φ F =
      ∀ ⦃x y : ℝ⦄, 0 ≤ x → 0 ≤ y → x ≤ y → F (ψ x) (φ x) ≤ F (ψ y) (φ y) :=
  rfl

/-- Unfolding characterization of `IsMonotoneTriple`. -/
lemma isMonotoneTriple_iff {ψ φ : ℝ → ℝ} {F : ℝ → ℝ → ℝ} :
    IsMonotoneTriple ψ φ F ↔
      ∀ x y : ℝ, 0 ≤ x → x ≤ y → F (ψ x) (φ x) ≤ F (ψ y) (φ y) :=
  ⟨fun h _ _ hx hxy ↦ h.apply_le_apply hx hxy, fun h _ _ hx _ hxy ↦ h _ _ hx hxy⟩

/-- Equivalence between `IsMonotoneTriple ψ φ F` and `MonotoneOn` of
$x \mapsto F(\psi(x), \varphi(x))$ on $[0, \infty)$. -/
theorem isMonotoneTriple_iff_monotoneOn {ψ φ : ℝ → ℝ} {F : ℝ → ℝ → ℝ} :
    IsMonotoneTriple ψ φ F ↔ MonotoneOn (fun x ↦ F (ψ x) (φ x)) (Ici 0) :=
  isMonotoneCClassTriple_iff_monotoneOn

/-- Example 3.11: for $F(s, t) = s - t$, $\phi(x) = \sqrt{x}$, and Ansari's piecewise gauge
$\psi(x) = \sqrt{x}$ ($0 \le x \le 1$) and $x^2$ ($x > 1$), the triple $(\psi, \phi, F)$ is
monotone on $[0, \infty)$. -/
theorem isMonotoneTriple_example311 :
    IsMonotoneTriple ansariSqrtSqGauge Real.sqrt (fun s t ↦ s - t) :=
  isMonotoneCClassTriple_ansariSqrtSqGauge_sqrt

/-- Example 3.12: for $F(s, t) = s - t$, $\phi(x) = x^2$, and Ansari's piecewise gauge
$\psi = \text{ansariSqrtSqGauge}$, the triple $(\psi, \phi, F)$ is not monotone on $[0, \infty)$
(witnessed at $x = 1/4 < 1 = y$, where $F(\psi(1/4), \phi(1/4)) = 7/16 > 0 = F(\psi(1), \phi(1))$).
-/
theorem not_isMonotoneTriple_example312 :
    ¬ IsMonotoneTriple ansariSqrtSqGauge (fun x : ℝ ↦ x ^ 2) (fun s t ↦ s - t) :=
  not_isMonotoneCClassTriple_ansariSqrtSqGauge_sq

/-- Strengthened non-monotonicity witness: with $\phi(x) = x^2 / 2 \le \psi(x)$ and
$F(s, t) = s - t$, the triple $(\psi, \phi, F)$ also fails monotonicity on $[0, \infty)$
(witnessed at $x = 4/9 < 1 = y$). -/
theorem not_isMonotoneTriple_half_sq :
    ¬ IsMonotoneTriple ansariSqrtSqGauge (fun x : ℝ ↦ x ^ 2 / 2) (fun s t ↦ s - t) :=
  not_isMonotoneCClassTriple_ansariSqrtSqGauge_half_sq

end MonotoneTriples

/-! ### Definition 3.13: Convex $C$-Class $F$-Generalized Weakly Contractive Mappings -/

section ConvexContractionDef

/-- Weighted convex combination term
$$M(x, y, d, T, \varphi) = \frac{a[d(x, y) + \varphi(x) + \varphi(y)] +
b[d(x, Tx) + \varphi(x) + \varphi(Tx)] + c[d(y, Ty) + \varphi(y) + \varphi(Ty)]}{a + b + c}$$
from Definition 3.13. -/
@[expose] noncomputable def convexWeakContractionSum {X : Type*} (d : X → X → ℝ) (T : X → X)
    (φ : X → ℝ) (a b c : ℝ) (x y : X) : ℝ :=
  (a * (d x y + φ x + φ y) + b * (d x (T x) + φ x + φ (T x)) +
    c * (d y (T y) + φ y + φ (T y))) / (a + b + c)

/-- Definitional unfolding of `convexWeakContractionSum`. -/
lemma convexWeakContractionSum_def {X : Type*} (d : X → X → ℝ) (T : X → X) (φ : X → ℝ)
    (a b c : ℝ) (x y : X) :
    convexWeakContractionSum d T φ a b c x y =
      (a * (d x y + φ x + φ y) + b * (d x (T x) + φ x + φ (T x)) +
        c * (d y (T y) + φ y + φ (T y))) / (a + b + c) :=
  rfl

/-- Evaluation formula for `convexWeakContractionSum d T φ a b c x y`. -/
@[simp, grind =]
lemma convexWeakContractionSum_apply {X : Type*} (d : X → X → ℝ) (T : X → X) (φ : X → ℝ)
    (a b c : ℝ) (x y : X) :
    convexWeakContractionSum d T φ a b c x y =
      (a * (d x y + φ x + φ y) + b * (d x (T x) + φ x + φ (T x)) +
        c * (d y (T y) + φ y + φ (T y))) / (a + b + c) :=
  rfl

/-- Nonnegativity of `convexWeakContractionSum` when $a, b, c \ge 0$, $a + b + c > 0$,
$d \ge 0$, and $\varphi \ge 0$. -/
theorem convexWeakContractionSum_nonneg {X : Type*} {d : X → X → ℝ} {T : X → X}
    {φ : X → ℝ} {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (habc : 0 < a + b + c)
    (hd : ∀ u v, 0 ≤ d u v) (hφ : ∀ u, 0 ≤ φ u) (x y : X) :
    0 ≤ convexWeakContractionSum d T φ a b c x y := by
  rw [convexWeakContractionSum_apply]
  exact div_nonneg (by
    positivity [hd x y, hd x (T x), hd y (T y), hφ x, hφ y, hφ (T x), hφ (T y)]) habc.le

/-- Every convex weighted sum `convexWeakContractionSum d T φ a b c x y` ($a, b, c \ge 0$,
$a + b + c > 0$) is bounded above by the three-term maximum `weakContractionMax d T φ x y`. -/
theorem convexWeakContractionSum_le_weakContractionMax {X : Type*} {d : X → X → ℝ}
    {T : X → X} {φ : X → ℝ} {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (habc : 0 < a + b + c) (x y : X) :
    convexWeakContractionSum d T φ a b c x y ≤ weakContractionMax d T φ x y := by
  rw [convexWeakContractionSum_apply, div_le_iff₀ habc]
  set M := weakContractionMax d T φ x y
  have h1 : d x y + φ x + φ y ≤ M := le_max_left _ _
  have h2 : d x (T x) + φ x + φ (T x) ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have h3 : d y (T y) + φ y + φ (T y) ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  nlinarith

/-- Definition 3.13: $T : X \to X$ is a *convex $C$-class
$F$-generalized weakly contractive mapping* on $(X, d)$ with coefficient $s$, sequentially lower
semicontinuous $\varphi : X \to [0, \infty)$, altering distance function $\psi \in \Phi$, Ansari
control function $\phi \in \Phi_u$, $C$-class function $F \in \mathcal{C}$ with $(\psi, \phi, F)$
non-monotone, and weights $a, b, c \ge 0$ with $a + b + c > 0$, if
$$\psi(s^2 d(Tx, Ty) + \varphi(Tx) + \varphi(Ty)) \le
F(\psi(M(x, y, d, T, \varphi)), \phi(M(x, y, d, T, \varphi)))$$
for all $x, y \in X$. -/
@[expose] def IsConvexCClassGeneralizedWeakContraction {X : Type*} (s : ℝ) (d : X → X → ℝ)
    (T : X → X) (φ : X → ℝ) (ψ ϕ : ℝ → ℝ) (F : ℝ → ℝ → ℝ) (a b c : ℝ) : Prop :=
  0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 < a + b + c ∧
    BRectangularMetric.IsSeqLowerSemicontinuous d φ ∧
    IsAlteringDistanceFun ψ ∧ IsAnsariControlFun ϕ ∧ IsCClassFunction F ∧
    ¬ IsMonotoneCClassTriple ψ ϕ F ∧
    ∀ x y : X, ψ (s ^ 2 * d (T x) (T y) + φ (T x) + φ (T y)) ≤
      F (ψ (convexWeakContractionSum d T φ a b c x y))
        (ϕ (convexWeakContractionSum d T φ a b c x y))

/-- Definitional unfolding of `IsConvexCClassGeneralizedWeakContraction`. -/
lemma isConvexCClassGeneralizedWeakContraction_def {X : Type*} (s : ℝ) (d : X → X → ℝ)
    (T : X → X) (φ : X → ℝ) (ψ ϕ : ℝ → ℝ) (F : ℝ → ℝ → ℝ) (a b c : ℝ) :
    IsConvexCClassGeneralizedWeakContraction s d T φ ψ ϕ F a b c =
      (0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 < a + b + c ∧
        BRectangularMetric.IsSeqLowerSemicontinuous d φ ∧
        IsAlteringDistanceFun ψ ∧ IsAnsariControlFun ϕ ∧ IsCClassFunction F ∧
        ¬ IsMonotoneCClassTriple ψ ϕ F ∧
        ∀ x y : X, ψ (s ^ 2 * d (T x) (T y) + φ (T x) + φ (T y)) ≤
          F (ψ (convexWeakContractionSum d T φ a b c x y))
            (ϕ (convexWeakContractionSum d T φ a b c x y))) :=
  rfl

/-- Unfolding characterization of `IsConvexCClassGeneralizedWeakContraction`. -/
@[grind =]
lemma isConvexCClassGeneralizedWeakContraction_iff {X : Type*} {s : ℝ} {d : X → X → ℝ}
    {T : X → X} {φ : X → ℝ} {ψ ϕ : ℝ → ℝ} {F : ℝ → ℝ → ℝ} {a b c : ℝ} :
    IsConvexCClassGeneralizedWeakContraction s d T φ ψ ϕ F a b c ↔
      0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 < a + b + c ∧
        BRectangularMetric.IsSeqLowerSemicontinuous d φ ∧
        IsAlteringDistanceFun ψ ∧ IsAnsariControlFun ϕ ∧ IsCClassFunction F ∧
        ¬ IsMonotoneCClassTriple ψ ϕ F ∧
        ∀ x y : X, ψ (s ^ 2 * d (T x) (T y) + φ (T x) + φ (T y)) ≤
          F (ψ (convexWeakContractionSum d T φ a b c x y))
            (ϕ (convexWeakContractionSum d T φ a b c x y)) :=
  Iff.rfl

end ConvexContractionDef

/-! ### Theorem 3.14: Fixed-Point Theorem for Convex $C$-Class Weak Contractions -/

section ConvexContractionTheorem

private lemma antitone_nonneg_tendsto {f : ℕ → ℝ} (hf : Antitone f) (hnn : ∀ n, 0 ≤ f n) :
    ∃ r : ℝ, Tendsto f atTop (nhds r) := by
  rcases tendsto_atTop_of_antitone hf with hbot | ⟨r, hr⟩
  · exfalso
    rcases (hbot.eventually (Iio_mem_atBot (0 : ℝ))).exists with ⟨n, hn⟩
    linarith [hnn n]
  · exact ⟨r, hr⟩

private lemma tendsto_cClass_pair {ψ ϕ : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    (hψ : IsAlteringDistanceFun ψ) (hϕ : IsAnsariControlFun ϕ) (hF : IsCClassFunction F)
    {u : ℕ → ℝ} {L : ℝ} (hu_nn : ∀ n, 0 ≤ u n) (hL_nn : 0 ≤ L)
    (hu : Tendsto u atTop (nhds L)) :
    Tendsto (fun n ↦ F (ψ (u n)) (ϕ (u n))) atTop (nhds (F (ψ L) (ϕ L))) := by
  have hu_within : Tendsto u atTop (𝓝[Ici 0] L) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu (Eventually.of_forall hu_nn)
  have hψu : Tendsto (fun n ↦ ψ (u n)) atTop (nhds (ψ L)) :=
    (hψ.continuousOn L hL_nn).tendsto.comp hu_within
  have hϕu : Tendsto (fun n ↦ ϕ (u n)) atTop (nhds (ϕ L)) :=
    (hϕ.continuousOn L hL_nn).tendsto.comp hu_within
  have hpair : Tendsto (fun n ↦ (ψ (u n), ϕ (u n))) atTop (𝓝[Ici 0 ×ˢ Ici 0] (ψ L, ϕ L)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hψu.prodMk_nhds hϕu)
      (Eventually.of_forall fun n ↦ ⟨hψ.map_nonneg (hu_nn n), hϕ.map_nonneg (hu_nn n)⟩)
  exact (hF.continuousOn (ψ L, ϕ L) ⟨hψ.map_nonneg hL_nn, hϕ.map_nonneg hL_nn⟩).tendsto.comp hpair

private lemma eq_zero_of_le_cClass_of_le {ψ ϕ : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    (hψ : IsAlteringDistanceFun ψ) (hϕ : IsAnsariControlFun ϕ) (hF : IsCClassFunction F)
    {A B q : ℝ} (hA_nn : 0 ≤ A) (hq_nn : 0 ≤ q) (hqA : q ≤ A) (hAB : A ≤ B)
    (hle : ψ B ≤ F (ψ q) (ϕ q)) : A = 0 := by
  have hψAB : ψ A ≤ ψ B := hψ.monotoneOn hA_nn (hA_nn.trans hAB) hAB
  have hψqA : ψ q ≤ ψ A := hψ.monotoneOn hq_nn hA_nn hqA
  have hFq : F (ψ q) (ϕ q) ≤ ψ q := hF.le_left (hψ.map_nonneg hq_nn) (hϕ.map_nonneg hq_nn)
  have hFq_eq : F (ψ q) (ϕ q) = ψ q := by linarith
  have hq0 : q = 0 :=
    (hF.eq_left_imp (hψ.map_nonneg hq_nn) (hϕ.map_nonneg hq_nn) hFq_eq).elim
      (hψ.map_eq_zero_iff hq_nn).mp (hϕ.eq_zero_of_map_eq_zero hq_nn)
  have hψAq : ψ A ≤ ψ q := hψAB.trans (hle.trans hFq)
  have hψA0 : ψ A = 0 :=
    le_antisymm (by rwa [hq0, hψ.map_zero] at hψAq) (hψ.map_nonneg hA_nn)
  exact (hψ.map_eq_zero_iff hA_nn).mp hψA0

private lemma convex_orbit_steps_tendsto_zero {X : Type*} {s : ℝ} {d : X → X → ℝ}
    (hd : BRectangularMetric.IsRectangularBMetric s d) {T : X → X} {φ : X → ℝ}
    {ψ ϕ : ℝ → ℝ} {F : ℝ → ℝ → ℝ} {a b c : ℝ}
    (hT : IsConvexCClassGeneralizedWeakContraction s d T φ ψ ϕ F a b c) (x₀ : X) :
    Tendsto (fun n ↦ d ((T^[n]) x₀) ((T^[n + 1]) x₀) +
        φ ((T^[n]) x₀) + φ ((T^[n + 1]) x₀)) atTop (nhds 0) ∧
      Tendsto (fun n ↦ d ((T^[n]) x₀) ((T^[n + 2]) x₀)) atTop (nhds 0) := by
  rcases hT with ⟨ha, hb, hc, habc, hφ, hψ, hϕ, hF, _, hcontr⟩
  have hs1 : 1 ≤ s := hd.one_le
  have hs2 : 1 ≤ s ^ 2 := by nlinarith
  let x : ℕ → X := fun n ↦ (T^[n]) x₀
  have hTx : ∀ k, T (x k) = x (k + 1) := fun k ↦ (Function.iterate_succ_apply' T k x₀).symm
  let bseq : ℕ → ℝ := fun n ↦ d (x n) (x (n + 1)) + φ (x n) + φ (x (n + 1))
  have hb_nn : ∀ n, 0 ≤ bseq n := fun n ↦
    add_nonneg (add_nonneg (hd.nonneg _ _) (hφ.nonneg _)) (hφ.nonneg _)
  have hM_b : ∀ n, convexWeakContractionSum d T φ a b c (x n) (x (n + 1)) =
      ((a + b) * bseq n + c * bseq (n + 1)) / (a + b + c) := fun n ↦ by
    simp only [convexWeakContractionSum_apply, hTx, bseq]
    ring
  have hle_b : ∀ n, ψ (bseq (n + 1)) ≤
      F (ψ (((a + b) * bseq n + c * bseq (n + 1)) / (a + b + c)))
        (ϕ (((a + b) * bseq n + c * bseq (n + 1)) / (a + b + c))) := fun n ↦ by
    have h1 : bseq (n + 1) ≤
        s ^ 2 * d (x (n + 1)) (x (n + 2)) + φ (x (n + 1)) + φ (x (n + 2)) := by
      dsimp only [bseq]
      linarith [le_mul_of_one_le_left (hd.nonneg (x (n + 1)) (x (n + 2))) hs2]
    have h2 := hψ.monotoneOn (hb_nn (n + 1))
      (add_nonneg (add_nonneg (mul_nonneg (sq_nonneg s) (hd.nonneg _ _))
        (hφ.nonneg _)) (hφ.nonneg _)) h1
    have h3 := hcontr (x n) (x (n + 1))
    rw [hTx, hTx, hM_b n] at h3
    exact h2.trans h3
  have hb_anti : ∀ n, bseq (n + 1) ≤ bseq n := fun n ↦ by
    have hdiv_nn : 0 ≤ ((a + b) * bseq n + c * bseq (n + 1)) / (a + b + c) :=
      div_nonneg (by positivity [hb_nn n, hb_nn (n + 1)]) habc.le
    have hle := hψ.le_of_le_cClass hϕ hF (hb_nn (n + 1)) hdiv_nn (hle_b n)
    rw [le_div_iff₀ habc] at hle
    have hmul : (a + b) * bseq (n + 1) ≤ (a + b) * bseq n := by linarith
    rcases eq_or_lt_of_le (add_nonneg ha hb) with hab0 | hab_pos
    · have ha0 : a = 0 := by linarith
      have hb0 : b = 0 := by linarith
      have hc_pos : 0 < c := by linarith
      have hself : ((a + b) * bseq n + c * bseq (n + 1)) / (a + b + c) = bseq (n + 1) := by
        rw [← hab0]
        field_simp [hc_pos.ne']
        ring
      have hself_ineq : ψ (bseq (n + 1)) ≤ F (ψ (bseq (n + 1))) (ϕ (bseq (n + 1))) := by
        simpa only [hself] using hle_b n
      rw [hψ.eq_zero_of_le_cClass_self hϕ hF (hb_nn (n + 1)) hself_ineq]
      exact hb_nn n
    · exact le_of_mul_le_mul_left hmul hab_pos
  obtain ⟨r, hr⟩ := antitone_nonneg_tendsto (antitone_nat_of_succ_le hb_anti) hb_nn
  have hr_nn : 0 ≤ r := ge_of_tendsto' hr hb_nn
  have hr0 : r = 0 := by
    let u : ℕ → ℝ := fun n ↦ ((a + b) * bseq n + c * bseq (n + 1)) / (a + b + c)
    have hu_nn : ∀ n, 0 ≤ u n := fun n ↦
      div_nonneg (by positivity [hb_nn n, hb_nn (n + 1)]) habc.le
    have hu_tend : Tendsto u atTop (nhds r) := by
      have hlim := (((hr.const_mul (a + b)).add
        (((tendsto_add_atTop_iff_nat 1).mpr hr).const_mul c)).div_const (a + b + c))
      have heq : ((a + b) * r + c * r) / (a + b + c) = r := by
        field_simp [habc.ne']
      rwa [heq] at hlim
    have hψ_succ : Tendsto (fun n ↦ ψ (bseq (n + 1))) atTop (nhds (ψ r)) :=
      (hψ.continuousOn r hr_nn).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          ((tendsto_add_atTop_iff_nat 1).mpr hr) (Eventually.of_forall fun n ↦ hb_nn (n + 1)))
    have hr_ineq : ψ r ≤ F (ψ r) (ϕ r) :=
      le_of_tendsto_of_tendsto hψ_succ (tendsto_cClass_pair hψ hϕ hF hu_nn hr_nn hu_tend)
        (Eventually.of_forall hle_b)
    exact hψ.eq_zero_of_le_cClass_self hϕ hF hr_nn hr_ineq
  have hb_tend : Tendsto bseq atTop (nhds 0) := by simpa only [hr0] using hr
  refine ⟨hb_tend, ?_⟩
  let aseq : ℕ → ℝ := fun n ↦ d (x n) (x (n + 2)) + φ (x n) + φ (x (n + 2))
  let cseq : ℕ → ℝ := fun n ↦ max (aseq n) (bseq n)
  have ha_nn : ∀ n, 0 ≤ aseq n := fun n ↦
    add_nonneg (add_nonneg (hd.nonneg _ _) (hφ.nonneg _)) (hφ.nonneg _)
  have hc_nn : ∀ n, 0 ≤ cseq n := fun n ↦ le_max_of_le_left (ha_nn n)
  have hM_a : ∀ n, convexWeakContractionSum d T φ a b c (x n) (x (n + 2)) =
      (a * aseq n + b * bseq n + c * bseq (n + 2)) / (a + b + c) := fun n ↦ by
    simp only [convexWeakContractionSum_apply, hTx, aseq, bseq]
  have hM_a_le : ∀ n, convexWeakContractionSum d T φ a b c (x n) (x (n + 2)) ≤ cseq n := fun n ↦ by
    rw [hM_a n, div_le_iff₀ habc]
    have h1 : aseq n ≤ cseq n := le_max_left _ _
    have h2 : bseq n ≤ cseq n := le_max_right _ _
    have h3 : bseq (n + 2) ≤ cseq n :=
      ((hb_anti (n + 1)).trans (hb_anti n)).trans (le_max_right _ _)
    nlinarith
  have hle_a : ∀ n, ψ (aseq (n + 1)) ≤
      F (ψ (convexWeakContractionSum d T φ a b c (x n) (x (n + 2))))
        (ϕ (convexWeakContractionSum d T φ a b c (x n) (x (n + 2)))) := fun n ↦ by
    have h1 : aseq (n + 1) ≤
        s ^ 2 * d (x (n + 1)) (x (n + 3)) + φ (x (n + 1)) + φ (x (n + 3)) := by
      dsimp only [aseq]
      linarith [le_mul_of_one_le_left (hd.nonneg (x (n + 1)) (x (n + 3))) hs2]
    have h2 := hψ.monotoneOn (ha_nn (n + 1))
      (add_nonneg (add_nonneg (mul_nonneg (sq_nonneg s) (hd.nonneg _ _))
        (hφ.nonneg _)) (hφ.nonneg _)) h1
    have h3 := hcontr (x n) (x (n + 2))
    rw [hTx, hTx] at h3
    exact h2.trans h3
  have hc_anti : ∀ n, cseq (n + 1) ≤ cseq n := fun n ↦ by
    have ha_step : aseq (n + 1) ≤ cseq n :=
      (hψ.le_of_le_cClass hϕ hF (ha_nn (n + 1))
        (convexWeakContractionSum_nonneg ha hb hc habc hd.nonneg hφ.nonneg _ _)
        (hle_a n)).trans (hM_a_le n)
    exact max_le ha_step ((hb_anti n).trans (le_max_right _ _))
  obtain ⟨L, hL⟩ := antitone_nonneg_tendsto (antitone_nat_of_succ_le hc_anti) hc_nn
  have hL0 : L = 0 := by
    by_contra hne
    have hL_pos : 0 < L := lt_of_le_of_ne (ge_of_tendsto' hL hc_nn) (Ne.symm hne)
    have hL_le : ∀ n, L ≤ cseq n := fun n ↦
      le_of_tendsto hL (eventually_atTop.mpr ⟨n, fun _ hm ↦ antitone_nat_of_succ_le hc_anti hm⟩)
    have hev_a : ∀ᶠ n in atTop, cseq n = aseq n := by
      filter_upwards [hb_tend.eventually (Iio_mem_nhds hL_pos)] with n hbn
      exact max_eq_left (le_of_not_gt fun hlt ↦ absurd (hbn.trans_le ((hL_le n).trans_eq
        (max_eq_right hlt.le))) (lt_irrefl _))
    have ha_tend : Tendsto aseq atTop (nhds L) := hL.congr' hev_a
    have ha_succ : Tendsto (fun n ↦ aseq (n + 1)) atTop (nhds L) :=
      (tendsto_add_atTop_iff_nat 1).mpr ha_tend
    let q : ℝ := (a / (a + b + c)) * L
    have hq_nn : 0 ≤ q := mul_nonneg (div_nonneg ha habc.le) hL_pos.le
    have hqL : q ≤ L := mul_le_of_le_one_left hL_pos.le ((div_le_one habc).mpr (by linarith))
    have hu_tend : Tendsto (fun n ↦ convexWeakContractionSum d T φ a b c (x n) (x (n + 2)))
        atTop (nhds q) := by
      have hlim := ((((ha_tend.const_mul a).add (hb_tend.const_mul b)).add
        (((tendsto_add_atTop_iff_nat 2).mpr hb_tend).const_mul c)).div_const (a + b + c))
      have heq : (a * L + b * 0 + c * 0) / (a + b + c) = q := by
        dsimp only [q]
        ring
      rw [← heq]
      exact hlim.congr' (Eventually.of_forall fun n ↦ (hM_a n).symm)
    have hψ_succ : Tendsto (fun n ↦ ψ (aseq (n + 1))) atTop (nhds (ψ L)) :=
      (hψ.continuousOn L hL_pos.le).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ha_succ
          (Eventually.of_forall fun n ↦ ha_nn (n + 1)))
    have hL_ineq : ψ L ≤ F (ψ q) (ϕ q) :=
      le_of_tendsto_of_tendsto hψ_succ
        (tendsto_cClass_pair hψ hϕ hF
          (fun n ↦ convexWeakContractionSum_nonneg ha hb hc habc hd.nonneg hφ.nonneg _ _)
          hq_nn hu_tend)
        (Eventually.of_forall hle_a)
    exact hL_pos.ne' (eq_zero_of_le_cClass_of_le hψ hϕ hF hL_pos.le hq_nn hqL le_rfl hL_ineq)
  exact squeeze_zero (fun _ ↦ hd.nonneg _ _)
    (fun n ↦ (show d (x n) (x (n + 2)) ≤ aseq n by
      dsimp only [aseq]; linarith [hφ.nonneg (x n), hφ.nonneg (x (n + 2))]).trans
      (le_max_left (aseq n) (bseq n)))
    (by simpa only [hL0] using hL)

private lemma periodic_fixedPt_of_tendsto_orbit_sum {X : Type*} {d : X → X → ℝ}
    (hnonneg : ∀ x y, 0 ≤ d x y) (heq_zero : ∀ x y, d x y = 0 → x = y)
    {T : X → X} {φ : X → ℝ} (hφ_nn : ∀ x, 0 ≤ φ x)
    (hstep : ∀ y₀ : X,
      Tendsto (fun n ↦ d ((T^[n]) y₀) ((T^[n + 1]) y₀) + φ ((T^[n]) y₀) + φ ((T^[n + 1]) y₀))
        atTop (nhds 0))
    {x₀ : X} (hninj : ¬ Function.Injective (fun n ↦ (T^[n]) x₀)) :
    ∃ z : X, T z = z ∧ φ z = 0 := by
  rw [Function.Injective] at hninj
  push Not at hninj
  rcases hninj with ⟨p, q, hpq, hne⟩
  wlog hlt : p < q generalizing p q
  · exact this q p hpq.symm hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)
  let z : X := (T^[p]) x₀
  let m : ℕ := q - p
  have hTm : (T^[m]) z = z := by
    dsimp only [z]
    rw [← Function.iterate_add_apply T m p x₀, Nat.sub_add_cancel hlt.le, hpq]
  have hTkm : ∀ k : ℕ, (T^[k * m]) z = z := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.succ_mul, Function.iterate_add_apply, hTm, ih]
  let b : ℕ → ℝ := fun n ↦
    d ((T^[n]) z) ((T^[n + 1]) z) + φ ((T^[n]) z) + φ ((T^[n + 1]) z)
  have hb_const : ∀ k : ℕ, b (k * m) = b 0 := fun k ↦ by
    have hk1 : (T^[k * m + 1]) z = T z := by
      rw [add_comm (k * m) 1, Function.iterate_add_apply, hTkm k, Function.iterate_one]
    simp only [b, hTkm k, hk1, Function.iterate_zero_apply, zero_add, Function.iterate_one]
  have hm_top : Tendsto (fun k : ℕ ↦ k * m) atTop atTop :=
    (strictMono_mul_right_of_pos (Nat.sub_pos_of_lt hlt)).tendsto_atTop
  have hb0 : b 0 = 0 := tendsto_nhds_unique tendsto_const_nhds
    (((hstep z).comp hm_top).congr fun k ↦ hb_const k)
  simp only [b, Function.iterate_zero_apply, zero_add, Function.iterate_one] at hb0
  exact ⟨z, (heq_zero z (T z) (by linarith [hnonneg z (T z), hφ_nn z, hφ_nn (T z)])).symm,
    by linarith [hnonneg z (T z), hφ_nn z, hφ_nn (T z)]⟩

/-- **Theorem 3.14**: on a nonempty complete rectangular $b$-metric
space $(X, d)$ with parameter $s \ge 1$, every convex $C$-class $F$-generalized weakly
contractive mapping $T : X \to X$ has a unique fixed point $z \in X$, and every fixed point
satisfies $\varphi(z) = 0$. -/
theorem existsUnique_fixedPt_of_isConvexCClassGeneralizedWeakContraction
    {X : Type*} [Nonempty X] {s : ℝ} {d : X → X → ℝ} {T : X → X} {φ : X → ℝ}
    {ψ ϕ : ℝ → ℝ} {F : ℝ → ℝ → ℝ} {a b c : ℝ}
    (hd : BRectangularMetric.IsRectangularBMetric s d)
    (hcomp : BRectangularMetric.IsComplete d)
    (hT : IsConvexCClassGeneralizedWeakContraction s d T φ ψ ϕ F a b c) :
    (∃! z : X, T z = z) ∧ ∀ z : X, T z = z → φ z = 0 := by
  have hT' := hT
  rcases hT with ⟨ha, hb, hc, habc, hφ, hψ, hϕ, hF, _, hcontr⟩
  have hφ_of_fixed : ∀ u : X, T u = u → φ u = 0 := fun u huT ↦ by
    have h2nn : 0 ≤ 2 * φ u := by linarith [hφ.nonneg u]
    have hM_uu : convexWeakContractionSum d T φ a b c u u = 2 * φ u := by
      simp only [convexWeakContractionSum_apply, huT, hd.self, zero_add]
      field_simp [habc.ne']
      ring
    have hineq := hcontr u u
    rw [huT, hd.self, mul_zero, zero_add, show φ u + φ u = 2 * φ u by ring, hM_uu] at hineq
    linarith [hψ.eq_zero_of_le_cClass_self hϕ hF h2nn hineq]
  have hs1 : 1 ≤ s := hd.one_le
  have hs2 : 1 ≤ s ^ 2 := by nlinarith
  have huniq : ∀ {z u : X}, T z = z → φ z = 0 → T u = u → φ u = 0 → z = u := by
    intro z u hzT hzφ huT huφ
    by_contra hne
    have hdzu : 0 < d z u := hd.pos_of_ne hne
    let q : ℝ := (a / (a + b + c)) * d z u
    have hq_nn : 0 ≤ q := mul_nonneg (div_nonneg ha habc.le) hdzu.le
    have hq_le : q ≤ d z u := mul_le_of_le_one_left hdzu.le ((div_le_one habc).mpr (by linarith))
    have hM_zu : convexWeakContractionSum d T φ a b c z u = q := by
      simp only [convexWeakContractionSum_apply, hzT, huT, hzφ, huφ, hd.self, add_zero, q]
      ring
    have hineq : ψ (s ^ 2 * d z u) ≤ F (ψ q) (ϕ q) := by
      have h0 := hcontr z u
      rwa [hzT, huT, hzφ, huφ, add_zero, add_zero, hM_zu] at h0
    exact hdzu.ne' (eq_zero_of_le_cClass_of_le hψ hϕ hF hdzu.le hq_nn hq_le
      (le_mul_of_one_le_left hdzu.le hs2) hineq)
  let x₀ : X := Classical.arbitrary X
  let x : ℕ → X := fun n ↦ (T^[n]) x₀
  have hTx : ∀ k, T (x k) = x (k + 1) := fun k ↦ (Function.iterate_succ_apply' T k x₀).symm
  by_cases hinj : Function.Injective x
  · let bseq : ℕ → ℝ := fun n ↦ d (x n) (x (n + 1)) + φ (x n) + φ (x (n + 1))
    have horbit := convex_orbit_steps_tendsto_zero hd hT' x₀
    have hb_tend : Tendsto bseq atTop (nhds 0) := horbit.1
    have hstep1 : Tendsto (fun n ↦ d (x n) (x (n + 1))) atTop (nhds 0) :=
      squeeze_zero (fun _ ↦ hd.nonneg _ _)
        (fun n ↦ by linarith [hφ.nonneg (x n), hφ.nonneg (x (n + 1))]) hb_tend
    have hφ_tend : Tendsto (fun n ↦ φ (x n)) atTop (nhds 0) :=
      squeeze_zero (fun n ↦ hφ.nonneg (x n))
        (fun n ↦ by linarith [hd.nonneg (x n) (x (n + 1)), hφ.nonneg (x (n + 1))]) hb_tend
    have hcauchy : BRectangularMetric.IsCauchySeq d x := by
      by_contra hnc
      rcases hd.exists_subseq_tendsto_of_not_isCauchySeq_of_injective hinj hstep1
          horbit.2 hnc with
        ⟨ε, m, n, L₁, _, _, L₄, hε, hm, hn, _, ht1, _, _, ht4, hL1, _, _, hL4⟩
      have hφm : Tendsto (fun k ↦ φ (x (m k))) atTop (nhds 0) := hφ_tend.comp hm.tendsto_atTop
      have hφm1 : Tendsto (fun k ↦ φ (x (m k + 1))) atTop (nhds 0) :=
        hφ_tend.comp ((tendsto_add_atTop_nat 1).comp hm.tendsto_atTop)
      have hφn : Tendsto (fun k ↦ φ (x (n k))) atTop (nhds 0) := hφ_tend.comp hn.tendsto_atTop
      have hφn1 : Tendsto (fun k ↦ φ (x (n k + 1))) atTop (nhds 0) :=
        hφ_tend.comp ((tendsto_add_atTop_nat 1).comp hn.tendsto_atTop)
      have hbm : Tendsto (fun k ↦ bseq (m k)) atTop (nhds 0) := hb_tend.comp hm.tendsto_atTop
      have hbn : Tendsto (fun k ↦ bseq (n k)) atTop (nhds 0) := hb_tend.comp hn.tendsto_atTop
      have hL1_pos : 0 < L₁ := lt_of_lt_of_le hε hL1.1
      have hL1_le : L₁ ≤ s ^ 2 * L₄ := by
        have hmul := mul_le_mul_of_nonneg_left hL4.1 (sq_nonneg s)
        have heq : s ^ 2 * (ε / s) = s * ε := by field_simp [hd.pos.ne']
        linarith [hL1.2]
      let q : ℝ := (a / (a + b + c)) * L₁
      have hq_nn : 0 ≤ q := mul_nonneg (div_nonneg ha habc.le) hL1_pos.le
      have hq_le : q ≤ L₁ := mul_le_of_le_one_left hL1_pos.le ((div_le_one habc).mpr (by linarith))
      let u : ℕ → ℝ := fun k ↦
        s ^ 2 * d (x (m k + 1)) (x (n k + 1)) + φ (x (m k + 1)) + φ (x (n k + 1))
      let v : ℕ → ℝ := fun k ↦ convexWeakContractionSum d T φ a b c (x (m k)) (x (n k))
      have hu_tend : Tendsto u atTop (nhds (s ^ 2 * L₄)) := by
        simpa only [u, add_zero] using ((ht4.const_mul (s ^ 2)).add hφm1).add hφn1
      have hv_tend : Tendsto v atTop (nhds q) := by
        have h1 : Tendsto (fun k ↦ d (x (m k)) (x (n k)) + φ (x (m k)) + φ (x (n k)))
            atTop (nhds L₁) := by simpa only [add_zero] using (ht1.add hφm).add hφn
        have hlim := ((((h1.const_mul a).add (hbm.const_mul b)).add
          (hbn.const_mul c)).div_const (a + b + c))
        have heq : (a * L₁ + b * 0 + c * 0) / (a + b + c) = q := by
          dsimp only [q]
          ring
        rw [← heq]
        refine hlim.congr' (Eventually.of_forall fun k ↦ ?_)
        simp only [v, convexWeakContractionSum_apply, hTx, bseq]
      have hL4_nn : 0 ≤ L₄ := (div_nonneg hε.le hd.s_nonneg).trans hL4.1
      have hψ_u : Tendsto (fun k ↦ ψ (u k)) atTop (nhds (ψ (s ^ 2 * L₄))) :=
        (hψ.continuousOn (s ^ 2 * L₄) (mul_nonneg (sq_nonneg s) hL4_nn)).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu_tend
            (Eventually.of_forall fun _ ↦ add_nonneg (add_nonneg
              (mul_nonneg (sq_nonneg s) (hd.nonneg _ _)) (hφ.nonneg _)) (hφ.nonneg _)))
      have hL1_ineq : ψ (s ^ 2 * L₄) ≤ F (ψ q) (ϕ q) :=
        le_of_tendsto_of_tendsto hψ_u
          (tendsto_cClass_pair hψ hϕ hF
            (fun _ ↦ convexWeakContractionSum_nonneg ha hb hc habc hd.nonneg hφ.nonneg _ _)
            hq_nn hv_tend)
          (Eventually.of_forall fun k ↦ by simpa only [u, v, hTx] using hcontr (x (m k)) (x (n k)))
      exact hL1_pos.ne' (eq_zero_of_le_cClass_of_le hψ hϕ hF hL1_pos.le hq_nn hq_le hL1_le hL1_ineq)
    obtain ⟨z, hz⟩ := hcomp x hcauchy
    have hφz : φ z = 0 := le_antisymm (hφ.le_of_tendsto hz hφ_tend) (hφ.nonneg z)
    have hzT : T z = z := by
      by_contra hne
      rcases hd.exists_subseq_tendsto_dist_of_isCauchySeq_of_injective (hcauchy.shift 1)
          (fun _ _ h ↦ by have := hinj h; omega) (hz.shift 1) (Ne.symm hne) with
        ⟨L, σ, hσ, htL, hL_lo, _⟩
      have hφ1 : Tendsto (fun k ↦ φ (x (σ k + 1))) atTop (nhds 0) :=
        hφ_tend.comp ((tendsto_add_atTop_nat 1).comp hσ.tendsto_atTop)
      have hφ0 : Tendsto (fun k ↦ φ (x (σ k))) atTop (nhds 0) := hφ_tend.comp hσ.tendsto_atTop
      have hbσ : Tendsto (fun k ↦ bseq (σ k)) atTop (nhds 0) := hb_tend.comp hσ.tendsto_atTop
      have hdxz : Tendsto (fun k ↦ d (x (σ k)) z) atTop (nhds 0) :=
        (hz.subseq_strictMono hσ : BRectangularMetric.ConvergesTo d (fun k ↦ x (σ k)) z)
      let B : ℝ := d z (T z) + φ (T z)
      have hB_pos : 0 < B :=
        add_pos_of_pos_of_nonneg (hd.pos_of_ne (Ne.symm hne)) (hφ.nonneg (T z))
      have hL_nn : 0 ≤ L := (div_nonneg (hd.nonneg z (T z)) hd.s_nonneg).trans hL_lo
      have hB_le : B ≤ s ^ 2 * L + φ (T z) := by
        have hmul := mul_le_mul_of_nonneg_left hL_lo (sq_nonneg s)
        have heq : s ^ 2 * (d z (T z) / s) = s * d z (T z) := by field_simp [hd.pos.ne']
        have hsd : d z (T z) ≤ s * d z (T z) := le_mul_of_one_le_left (hd.nonneg _ _) hs1
        linarith
      let q : ℝ := (c / (a + b + c)) * B
      have hq_nn : 0 ≤ q := mul_nonneg (div_nonneg hc habc.le) hB_pos.le
      have hq_le : q ≤ B := mul_le_of_le_one_left hB_pos.le ((div_le_one habc).mpr (by linarith))
      let u : ℕ → ℝ := fun k ↦ s ^ 2 * d (x (σ k + 1)) (T z) + φ (x (σ k + 1)) + φ (T z)
      let v : ℕ → ℝ := fun k ↦ convexWeakContractionSum d T φ a b c (x (σ k)) z
      have hu_tend : Tendsto u atTop (nhds (s ^ 2 * L + φ (T z))) := by
        simpa only [u, add_zero] using
          ((htL.const_mul (s ^ 2)).add hφ1).add (tendsto_const_nhds (x := φ (T z)))
      have hv_tend : Tendsto v atTop (nhds q) := by
        have h1 : Tendsto (fun k ↦ d (x (σ k)) z + φ (x (σ k)) + φ z) atTop (nhds 0) := by
          simpa only [hφz, add_zero] using hdxz.add hφ0
        have hlim := ((((h1.const_mul a).add (hbσ.const_mul b)).add
          ((tendsto_const_nhds (x := B)).const_mul c)).div_const (a + b + c))
        have heq : (a * 0 + b * 0 + c * B) / (a + b + c) = q := by
          dsimp only [q]
          ring
        rw [← heq]
        refine hlim.congr' (Eventually.of_forall fun k ↦ ?_)
        simp only [v, convexWeakContractionSum_apply, hTx, bseq, hφz, add_zero, B]
      have hψ_u : Tendsto (fun k ↦ ψ (u k)) atTop (nhds (ψ (s ^ 2 * L + φ (T z)))) :=
        (hψ.continuousOn (s ^ 2 * L + φ (T z))
          (add_nonneg (mul_nonneg (sq_nonneg s) hL_nn) (hφ.nonneg (T z)))).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu_tend
            (Eventually.of_forall fun _ ↦ add_nonneg (add_nonneg
              (mul_nonneg (sq_nonneg s) (hd.nonneg _ _)) (hφ.nonneg _)) (hφ.nonneg _)))
      have hB_ineq : ψ (s ^ 2 * L + φ (T z)) ≤ F (ψ q) (ϕ q) :=
        le_of_tendsto_of_tendsto hψ_u
          (tendsto_cClass_pair hψ hϕ hF
            (fun _ ↦ convexWeakContractionSum_nonneg ha hb hc habc hd.nonneg hφ.nonneg _ _)
            hq_nn hv_tend)
          (Eventually.of_forall fun k ↦ by simpa only [u, v, hTx] using hcontr (x (σ k)) z)
      exact hB_pos.ne' (eq_zero_of_le_cClass_of_le hψ hϕ hF hB_pos.le hq_nn hq_le hB_le hB_ineq)
    exact ⟨⟨z, hzT, fun u huT ↦
      (huniq hzT hφz huT (hφ_of_fixed u huT)).symm⟩, hφ_of_fixed⟩
  · rcases periodic_fixedPt_of_tendsto_orbit_sum hd.nonneg (fun _ _ h ↦ hd.eq_zero_iff.mp h)
        (fun a ↦ hφ.nonneg a) (fun y₀ ↦ (convex_orbit_steps_tendsto_zero hd hT' y₀).1) hinj with
      ⟨z, hzT, hzφ⟩
    exact ⟨⟨z, hzT, fun u huT ↦
      (huniq hzT hzφ huT (hφ_of_fixed u huT)).symm⟩, hφ_of_fixed⟩

end ConvexContractionTheorem

/-! ### Joint Non-Vacuity Witness on the Example 3.9 Space -/

section FourPointConvexInstance

/-- Joint non-vacuity instantiation of Definition 3.13 and Theorem 3.14 on the Example 3.9 space
`(FourPointIntervalSpace, fourPointIntervalDist)` ($s = 3$) for `fourPointStepMap`, scaled
potential $z \mapsto 16 z$, equal weights $(1, 1, 1)$, Ansari's piecewise altering distance gauge
`ansariSqrtSqGauge`, control gauge $x \mapsto x^2 / 2$, and $C$-class function
$(s, t) \mapsto s - t$. -/
theorem isConvexCClassGeneralizedWeakContraction_fourPointStepMap :
    IsConvexCClassGeneralizedWeakContraction 3 fourPointIntervalDist fourPointStepMap
      (fun z : FourPointIntervalSpace ↦ 16 * (z : ℝ)) ansariSqrtSqGauge
      (fun x : ℝ ↦ x ^ 2 / 2) (fun s t ↦ s - t) 1 1 1 := by
  refine ⟨zero_le_one, zero_le_one, zero_le_one, by norm_num,
    isSeqLowerSemicontinuous_fourPointScaledPotential,
    isAlteringDistanceFun_ansariSqrtSqGauge,
    (isAlteringDistanceFun_sq.const_mul (by norm_num : (0 : ℝ) < 1 / 2)).isAnsariControlFun.congr
      (fun x _ ↦ by ring),
    isCClassFunction_sub,
    not_isMonotoneCClassTriple_ansariSqrtSqGauge_half_sq,
    fun x y ↦ ?_⟩
  simpa only [convexWeakContractionSum_apply] using
    fourPointStepMap_convex_contraction_nonMonotone x y

/-- Application of Theorem 3.14 (`existsUnique_fixedPt_of_isConvexCClassGeneralizedWeakContraction`)
to `fourPointStepMap` on `FourPointIntervalSpace`, yielding a unique fixed point $z$ identified
explicitly as `fourPtZero` with $16 z = 0$. -/
theorem existsUnique_fixedPt_fourPointStepMap_convex :
    (∃! z : FourPointIntervalSpace, fourPointStepMap z = z) ∧
      ∀ z : FourPointIntervalSpace,
        fourPointStepMap z = z → z = fourPtZero ∧ 16 * (z : ℝ) = 0 :=
  have h := existsUnique_fixedPt_of_isConvexCClassGeneralizedWeakContraction
    isRectangularBMetric_fourPointIntervalDist isComplete_fourPointIntervalDist
    isConvexCClassGeneralizedWeakContraction_fourPointStepMap
  ⟨h.1, fun z hz ↦ ⟨fourPointStepMap_eq_self_iff.mp hz, h.2 z hz⟩⟩

end FourPointConvexInstance

end Papers.arxiv_2305_11925
