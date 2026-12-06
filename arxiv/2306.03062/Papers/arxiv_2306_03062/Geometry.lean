module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Vladimir Rovenski, "Geometry of a weak para-$f$-structure", arXiv:2306.03062 (v1),
   https://arxiv.org/abs/2306.03062. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2306_03062.Tensors

import TauCeti.Geometry.Manifold.DifferentialForm.Squared
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Tensor
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Geometry of Metric Weak Para-`f`-Structures (Section 2, Part 1)

Nijenhuis covariant formulas (`\eqref{4.NN}`, repaired `\eqref{4.NNxi}`), Lie-derivative
identities (`\eqref{3.9A}`), foliation and curvature helpers, Proposition 2.1,
Theorem 2.1, Theorem 2.2, and Theorem 2.3
from Vladimir Rovenski, *Geometry of a weak para-`f`-structure* (`arXiv:2306.03062`).

## Main declarations

- `MetricWeakParaF.covDerivF_xi`, `MetricWeakParaF.nijenhuis_eq_covDerivF`,
  `MetricWeakParaF.nijenhuis_xi_eq_f_N3`, `MetricWeakParaF.nijenhuis_xi_eq_repaired`:
  covariant Nijenhuis formulas (`\eqref{4.5A}`, `\eqref{4.NN}`, `\eqref{2.5B}`, repaired
  `\eqref{4.NNxi}`).
- `MetricWeakParaF.lieDerivPhi_eq_lieDerivMetric_add`,
  `MetricWeakParaF.lieDerivPhi_xi_eq_three_dPhi`, `MetricWeakParaF.three_dPhi_eq_covDerivF`,
  `MetricWeakParaF.three_dPhi_xi_xi`, `MetricWeakParaF.two_dEta_xi_xi`: exterior and
  Lie-derivative identities.
- `MetricWeakParaF.isTotallyGeodesicDist_kerDist_of_cov_xi_add_eq_zero`,
  `MetricWeakParaF.isInvolutiveDistribution_kerDist_of_mlieBracket_xi_mem`,
  `MetricWeakParaF.isTotallyGeodesicDist_imgDist_of_isKillingField`,
  `MetricWeakParaF.sectionalCurvature_xi_eq_zero`, `MetricWeakParaF.isNonDegeneratePlane_xi`:
  foliation and curvature infrastructure for characteristic distributions.
- `MetricWeakParaF.proposition_2_1`, `MetricWeakParaF.theorem_2_1`,
  `MetricWeakParaF.theorem_2_2`, `MetricWeakParaF.theorem_2_3`: main Section 2 results.

## Source correspondence

- `main.tex` (`arXiv:2306.03062`), Section 1 (`\eqref{4.NN}`,
  repaired `\eqref{4.NNxi}`) and Section 2: Proposition 2.1,
  Theorem 2.1, Theorem 2.2, Theorem 2.3.
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold TauCeti TauCeti.Manifold VectorField
open scoped ContDiff Manifold Topology

noncomputable section

namespace Papers.arxiv_2306_03062

namespace MetricWeakParaF

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {p : ℕ} (S : MetricWeakParaF I M p)

/-! ### 1. Covariant Nijenhuis, Exterior Derivative, and Lie Derivative Identities -/

/-- Eq. `\eqref{4.5A}`: `(∇_X f)(ξ_i) = -f (∇_X ξ_i)`. -/
theorem covDerivF_xi (X : Π y : M, TangentSpace I y) (i : Fin p) (x : M) :
    S.covDerivF X (S.ξ i) x = -S.f x (S.cov (S.ξ i) x (X x)) := by
  rw [covDerivF_def]
  have hzero : (fun y ↦ S.f y (S.ξ i y)) = (0 : Π y : M, TangentSpace I y) :=
    funext fun y ↦ S.f_ξ y i
  rw [hzero, S.cov.zero, Pi.zero_apply, zero_apply, zero_sub]

/-- Torsion-freeness helper: `[X, Y] = ∇_X Y - ∇_Y X` at `x`. -/
theorem mlieBracket_eq_cov_sub {X Y : Π y : M, TangentSpace I y} {x : M}
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) :
    mlieBracket I X Y x = S.cov Y x (X x) - S.cov X x (Y x) :=
  ((torsion_eq_zero_iff S.cov).1 S.isLeviCivitaConnection.torsion hX hY).symm

/-- Eq. `\eqref{4.NN}`: Nijenhuis torsion `[f, f](X, Y)` expressed via `∇f`. -/
theorem nijenhuis_eq_covDerivF {X Y : Π y : M, TangentSpace I y} {x : M}
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) :
    S.nijenhuis X Y x =
      (S.f x (S.covDerivF Y X x) - S.covDerivF (fun y ↦ S.f y (Y y)) X x) -
        (S.f x (S.covDerivF X Y x) - S.covDerivF (fun y ↦ S.f y (X y)) Y x) := by
  have hfX := S.mdifferentiableAt_f_apply hX
  have hfY := S.mdifferentiableAt_f_apply hY
  rw [nijenhuis_def, covDerivF_def, covDerivF_def, covDerivF_def, covDerivF_def,
    S.mlieBracket_eq_cov_sub hX hY, S.mlieBracket_eq_cov_sub hfX hfY,
    S.mlieBracket_eq_cov_sub hfX hY, S.mlieBracket_eq_cov_sub hX hfY]
  simp only [map_sub]
  abel

omit [FiniteDimensional ℝ E] in
/-- Eq. `\eqref{2.5B}` (`main.tex:427, 795`): `[f, f](X, ξ_i) = f (N^(3)_i(X))`. -/
theorem nijenhuis_xi_eq_f_N3 (X : Π y : M, TangentSpace I y) (i : Fin p) (x : M) :
    S.nijenhuis X (S.ξ i) x = S.f x (S.N3 i X x) := by
  have hzero : (fun y ↦ S.f y (S.ξ i y)) = (0 : Π y : M, TangentSpace I y) :=
    funext fun y ↦ S.f_ξ y i
  rw [nijenhuis_def, N3_def, hzero, mlieBracket_zero_right, mlieBracket_zero_right, Pi.zero_apply,
    map_zero, add_zero, sub_zero, mlieBracket_swap_apply (V := X),
    mlieBracket_swap_apply (V := fun y ↦ S.f y (X y))]
  simp only [map_neg, map_sub]
  abel

omit [FiniteDimensional ℝ E] in
/-- Skew form of `\eqref{2.5B}`: `[f, f](ξ_i, X) = -f (N^(3)_i(X))`. -/
theorem nijenhuis_xi_left_eq_neg_f_N3 (i : Fin p) (X : Π y : M, TangentSpace I y) (x : M) :
    S.nijenhuis (S.ξ i) X x = -S.f x (S.N3 i X x) := by
  have hzero : (fun y ↦ S.f y (S.ξ i y)) = (0 : Π y : M, TangentSpace I y) :=
    funext fun y ↦ S.f_ξ y i
  rw [nijenhuis_def, N3_def, hzero, mlieBracket_zero_left, mlieBracket_zero_left, Pi.zero_apply,
    map_zero, add_zero, sub_zero]
  simp only [map_sub]
  abel

/-- Eq. `\eqref{4.2}`: `(𝓛_{ξ_i} f) X = (∇_{ξ_i} f) X - ∇_{f X} ξ_i + f (∇_X ξ_i)`. -/
theorem N3_eq_covDerivF_sub (i : Fin p) {X : Π y : M, TangentSpace I y} {x : M}
    (hX : MDiffAt (T% X) x) :
    S.N3 i X x = S.covDerivF (S.ξ i) X x - S.cov (S.ξ i) x (S.f x (X x)) +
      S.f x (S.cov (S.ξ i) x (X x)) := by
  have hξ := S.mdifferentiableAt_ξ i x
  have hfX := S.mdifferentiableAt_f_apply hX
  rw [N3_def, covDerivF_def, S.mlieBracket_eq_cov_sub hξ hfX, S.mlieBracket_eq_cov_sub hξ hX]
  simp only [map_sub]
  abel

/-- Repaired eq. `\eqref{4.NNxi}` (`main.tex:285`, restoring the missing outer `f` on
`∇_{f X} ξ_i - f ∇_X ξ_i`):
`[f, f](X, ξ_i) = f (∇_{ξ_i} f) X - f (∇_{f X} ξ_i - f ∇_X ξ_i)`. -/
theorem nijenhuis_xi_eq_repaired {X : Π y : M, TangentSpace I y} {x : M}
    (hX : MDiffAt (T% X) x) (i : Fin p) :
    S.nijenhuis X (S.ξ i) x = S.f x (S.covDerivF (S.ξ i) X x) -
      S.f x (S.cov (S.ξ i) x (S.f x (X x)) - S.f x (S.cov (S.ξ i) x (X x))) := by
  rw [S.nijenhuis_xi_eq_f_N3, S.N3_eq_covDerivF_sub i hX]
  simp only [map_add, map_sub]
  abel

/-- Covariant formula for `2 dη^i(X, Y)`:
`2 dη^i(X, Y) = g(∇_X ξ_i, Y) - g(∇_Y ξ_i, X)`. -/
theorem two_mul_dEta_eq_cov (i : Fin p) {X Y : Π y : M, TangentSpace I y} {x : M}
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) :
    2 * S.dEta i X Y x =
      S.metric x (S.cov (S.ξ i) x (X x)) (Y x) - S.metric x (S.cov (S.ξ i) x (Y x)) (X x) := by
  have hξ := S.mdifferentiableAt_ξ i x
  have h1 : mvfderiv I (fun y ↦ S.η i y (Y y)) x (X x) =
      S.metric x (S.cov (S.ξ i) x (X x)) (Y x) + S.metric x (S.ξ i x) (S.cov Y x (X x)) := by
    rw [show (fun y ↦ S.η i y (Y y)) = fun y ↦ S.metric y (S.ξ i y) (Y y) from
      funext fun y ↦ (S.metric_ξ_apply y i (Y y)).symm]
    exact S.isMetricCompatible.mvfderiv_eq hξ hY (X x)
  have h2 : mvfderiv I (fun y ↦ S.η i y (X y)) x (Y x) =
      S.metric x (S.cov (S.ξ i) x (Y x)) (X x) + S.metric x (S.ξ i x) (S.cov X x (Y x)) := by
    rw [show (fun y ↦ S.η i y (X y)) = fun y ↦ S.metric y (S.ξ i y) (X y) from
      funext fun y ↦ (S.metric_ξ_apply y i (X y)).symm]
    exact S.isMetricCompatible.mvfderiv_eq hξ hX (Y x)
  rw [dEta_def, h1, h2, ← S.metric_ξ_apply, S.mlieBracket_eq_cov_sub hX hY, map_sub]
  ring

/-- Metric-covariant formula for `(𝓛_{ξ_i} η^j) X` (`main.tex:479`):
`(𝓛_{ξ_i} η^j) X = g(X, ∇_{ξ_i} ξ_j) + g(∇_X ξ_i, ξ_j)`. -/
theorem lieDerivEta_xi_eq_cov (i j : Fin p) {X : Π y : M, TangentSpace I y} {x : M}
    (hX : MDiffAt (T% X) x) :
    S.lieDerivEta j (S.ξ i) X x =
      S.metric x (X x) (S.cov (S.ξ j) x (S.ξ i x)) +
        S.metric x (S.cov (S.ξ i) x (X x)) (S.ξ j x) := by
  have hξi := S.mdifferentiableAt_ξ i x
  have hξj := S.mdifferentiableAt_ξ j x
  have hm : mvfderiv I (fun y ↦ S.η j y (X y)) x (S.ξ i x) =
      S.metric x (S.cov (S.ξ j) x (S.ξ i x)) (X x) +
        S.metric x (S.ξ j x) (S.cov X x (S.ξ i x)) := by
    rw [show (fun y ↦ S.η j y (X y)) = fun y ↦ S.metric y (S.ξ j y) (X y) from
      funext fun y ↦ (S.metric_ξ_apply y j (X y)).symm]
    exact S.isMetricCompatible.mvfderiv_eq hξj hX (S.ξ i x)
  rw [lieDerivEta_def, hm, ← S.metric_ξ_apply, S.mlieBracket_eq_cov_sub hξi hX, map_sub,
    S.metric.apply_comm x (S.cov (S.ξ j) x (S.ξ i x)),
    S.metric.apply_comm x (S.ξ j x) (S.cov (S.ξ i) x (X x))]
  ring

/-- Symmetrized identity (`main.tex:482-484, 594`):
`2 dη^i(ξ_j, X) + 2 dη^j(ξ_i, X) = g(∇_{ξ_i} ξ_j + ∇_{ξ_j} ξ_i, X)`. -/
theorem two_dEta_xi_add_eq_cov (i j : Fin p) {X : Π y : M, TangentSpace I y} {x : M}
    (hX : MDiffAt (T% X) x) :
    2 * S.dEta i (S.ξ j) X x + 2 * S.dEta j (S.ξ i) X x =
      S.metric x (S.cov (S.ξ j) x (S.ξ i x) + S.cov (S.ξ i) x (S.ξ j x)) (X x) := by
  have hξi := S.mdifferentiableAt_ξ i x
  have hξj := S.mdifferentiableAt_ξ j x
  have hconst : (fun y ↦ S.metric y (S.ξ i y) (S.ξ j y)) =
      fun _ ↦ (if i = j then (1 : ℝ) else 0) :=
    funext fun y ↦ S.metric_ξ_ξ y i j
  have horth : S.metric x (S.cov (S.ξ i) x (X x)) (S.ξ j x) +
      S.metric x (S.ξ i x) (S.cov (S.ξ j) x (X x)) = 0 := by
    rw [← S.isMetricCompatible.mvfderiv_eq hξi hξj (X x), hconst, mvfderiv_const, zero_apply]
  have h1 : 2 * S.dEta i (S.ξ j) X x = S.lieDerivEta i (S.ξ j) X x := by
    rw [← S.N4_eq_two_dEta j i X x, N4_def, lieDerivEta_def]
  have h2 : 2 * S.dEta j (S.ξ i) X x = S.lieDerivEta j (S.ξ i) X x := by
    rw [← S.N4_eq_two_dEta i j X x, N4_def, lieDerivEta_def]
  rw [h1, h2, S.lieDerivEta_xi_eq_cov j i hX, S.lieDerivEta_xi_eq_cov i j hX,
    map_add, add_apply, S.metric.apply_comm x (X x), S.metric.apply_comm x (X x),
    S.metric.apply_comm x (S.cov (S.ξ j) x (X x)) (S.ξ i x)]
  linarith

/-- Eq. `\eqref{3.9A}` (`main.tex:497`):
`(𝓛_{ξ_i} Φ)(X, Y) = (𝓛_{ξ_i} g)(X, f Y) + g(X, (𝓛_{ξ_i} f) Y)`. -/
theorem lieDerivPhi_eq_lieDerivMetric_add (i : Fin p) {X Y : Π y : M, TangentSpace I y} {x : M}
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) :
    S.lieDerivPhi (S.ξ i) X Y x =
      S.metric.lieDerivMetric S.cov (S.ξ i) x (X x) (S.f x (Y x)) +
        S.metric x (X x) (S.N3 i Y x) := by
  have hξ := S.mdifferentiableAt_ξ i x
  have hfY := S.mdifferentiableAt_f_apply hY
  have hLg := S.isLeviCivitaConnection.lieDerivMetric_eq_mvfderiv hξ hX hfY
  rw [lieDerivPhi_def, hLg, N3_def]
  simp only [Phi_def, map_sub]
  ring

omit [FiniteDimensional ℝ E] in
/-- Cartan magic formula along `ξ_i`: `(𝓛_{ξ_i} Φ)(X, Y) = 3 dΦ(ξ_i, X, Y)`. -/
theorem lieDerivPhi_xi_eq_three_dPhi (i : Fin p) (X Y : Π y : M, TangentSpace I y) (x : M) :
    S.lieDerivPhi (S.ξ i) X Y x = 3 * S.dPhi (S.ξ i) X Y x := by
  have h1 : (fun y ↦ S.Phi y (Y y) (S.ξ i y)) = fun _ ↦ (0 : ℝ) :=
    funext fun y ↦ S.Phi_ξ_right y (Y y) i
  have h2 : (fun y ↦ S.Phi y (S.ξ i y) (X y)) = fun _ ↦ (0 : ℝ) :=
    funext fun y ↦ S.Phi_ξ_left y i (X y)
  have h3 : S.Phi x (mlieBracket I Y (S.ξ i) x) (X x) =
      S.Phi x (X x) (mlieBracket I (S.ξ i) Y x) := by
    rw [mlieBracket_swap_apply (V := Y) (W := S.ξ i), S.Phi_skew, Phi_def, map_neg, map_neg,
      neg_neg, ← Phi_def]
  rw [lieDerivPhi_def, dPhi_def, h1, h2, mvfderiv_const, zero_apply, zero_apply,
    S.Phi_ξ_right, h3]
  ring

/-- Eq. `main.tex:1076, 1115`:
`3 dΦ(X, Y, Z) = g((∇_X f) Z, Y) + g((∇_Y f) X, Z) + g((∇_Z f) Y, X)`. -/
theorem three_dPhi_eq_covDerivF {X Y Z : Π y : M, TangentSpace I y} {x : M}
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) (hZ : MDiffAt (T% Z) x) :
    3 * S.dPhi X Y Z x =
      S.metric x (S.covDerivF X Z x) (Y x) +
        S.metric x (S.covDerivF Y X x) (Z x) +
        S.metric x (S.covDerivF Z Y x) (X x) := by
  have hfX := S.mdifferentiableAt_f_apply hX
  have hfY := S.mdifferentiableAt_f_apply hY
  have hfZ := S.mdifferentiableAt_f_apply hZ
  have hmX : mvfderiv I (fun y ↦ S.Phi y (Y y) (Z y)) x (X x) =
      S.metric x (S.cov Y x (X x)) (S.f x (Z x)) +
        S.metric x (Y x) (S.cov (fun y ↦ S.f y (Z y)) x (X x)) := by
    simp_rw [Phi_def]; exact S.isMetricCompatible.mvfderiv_eq hY hfZ (X x)
  have hmY : mvfderiv I (fun y ↦ S.Phi y (Z y) (X y)) x (Y x) =
      S.metric x (S.cov Z x (Y x)) (S.f x (X x)) +
        S.metric x (Z x) (S.cov (fun y ↦ S.f y (X y)) x (Y x)) := by
    simp_rw [Phi_def]; exact S.isMetricCompatible.mvfderiv_eq hZ hfX (Y x)
  have hmZ : mvfderiv I (fun y ↦ S.Phi y (X y) (Y y)) x (Z x) =
      S.metric x (S.cov X x (Z x)) (S.f x (Y x)) +
        S.metric x (X x) (S.cov (fun y ↦ S.f y (Y y)) x (Z x)) := by
    simp_rw [Phi_def]; exact S.isMetricCompatible.mvfderiv_eq hX hfY (Z x)
  rw [dPhi_def, hmX, hmY, hmZ, Phi_def, Phi_def, Phi_def,
    S.mlieBracket_eq_cov_sub hX hY, S.mlieBracket_eq_cov_sub hZ hX,
    S.mlieBracket_eq_cov_sub hY hZ, covDerivF_def, covDerivF_def, covDerivF_def]
  simp only [map_sub, sub_apply]
  rw [S.metric.apply_comm x (S.cov (fun y ↦ S.f y (Z y)) x (X x)) (Y x),
    S.metric.apply_comm x (S.cov (fun y ↦ S.f y (X y)) x (Y x)) (Z x),
    S.metric.apply_comm x (S.cov (fun y ↦ S.f y (Y y)) x (Z x)) (X x),
    S.metric_f_left x (S.cov Z x (X x)) (Y x),
    S.metric_f_left x (S.cov X x (Y x)) (Z x),
    S.metric_f_left x (S.cov Y x (Z x)) (X x)]
  ring

omit [FiniteDimensional ℝ E] in
/-- Eq. `main.tex:528, 585`: `3 dΦ(X, ξ_i, ξ_j) = -g([ξ_i, ξ_j], f X)`. -/
theorem three_dPhi_xi_xi (X : Π y : M, TangentSpace I y) (i j : Fin p) (x : M) :
    3 * S.dPhi X (S.ξ i) (S.ξ j) x =
      -S.metric x (mlieBracket I (S.ξ i) (S.ξ j) x) (S.f x (X x)) := by
  have h1 : (fun y ↦ S.Phi y (S.ξ i y) (S.ξ j y)) = fun _ ↦ (0 : ℝ) :=
    funext fun y ↦ S.Phi_ξ_left y i (S.ξ j y)
  have h2 : (fun y ↦ S.Phi y (S.ξ j y) (X y)) = fun _ ↦ (0 : ℝ) :=
    funext fun y ↦ S.Phi_ξ_left y j (X y)
  have h3 : (fun y ↦ S.Phi y (X y) (S.ξ i y)) = fun _ ↦ (0 : ℝ) :=
    funext fun y ↦ S.Phi_ξ_right y (X y) i
  rw [dPhi_def, h1, h2, h3, mvfderiv_const, zero_apply, zero_apply, zero_apply,
    S.Phi_ξ_right, S.Phi_ξ_right, Phi_def]
  ring

omit [FiniteDimensional ℝ E] in
/-- Eq. `main.tex:586`: `2 dη^k(ξ_j, ξ_i) = g([ξ_i, ξ_j], ξ_k)`. -/
theorem two_dEta_xi_xi (k i j : Fin p) (x : M) :
    2 * S.dEta k (S.ξ j) (S.ξ i) x = S.metric x (mlieBracket I (S.ξ i) (S.ξ j) x) (S.ξ k x) := by
  have h1 : (fun y ↦ S.η k y (S.ξ i y)) = fun _ ↦ (if k = i then (1 : ℝ) else 0) :=
    funext fun y ↦ S.η_apply_ξ y k i
  have h2 : (fun y ↦ S.η k y (S.ξ j y)) = fun _ ↦ (if k = j then (1 : ℝ) else 0) :=
    funext fun y ↦ S.η_apply_ξ y k j
  rw [dEta_def, h1, h2, mvfderiv_const, mvfderiv_const, zero_apply, zero_apply,
    mlieBracket_swap_apply (V := S.ξ j), map_neg, S.metric_apply_ξ]
  ring

/-! ### 2. Foliation, Totally Geodesic, and Curvature Helpers -/

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private lemma eq_zero_of_add_and_sub_eq_zero {V : Type*} [AddCommGroup V] [Module ℝ V]
    {a b : V} (hadd : a + b = 0) (hsub : a - b = 0) : a = 0 := by
  have h2 : (2 : ℝ) • a = 0 := by
    rw [two_smul]
    calc a + a = (a + b) + (a - b) := by abel
      _ = 0 := by rw [hadd, hsub, add_zero]
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private theorem section_sum_apply {α : Type*} (s : Finset α)
    (v : α → Π y : M, TangentSpace I y) (y : M) :
    (∑ i ∈ s, v i) y = ∑ i ∈ s, v i y :=
  Finset.sum_apply y s v

/-- If `∇_{ξ_i} ξ_j + ∇_{ξ_j} ξ_i = 0` for all `i, j`, then `ker f` is totally geodesic. -/
theorem isTotallyGeodesicDist_kerDist_of_cov_xi_add_eq_zero
    (h : ∀ (i j : Fin p) (x : M), S.cov (S.ξ j) x (S.ξ i x) + S.cov (S.ξ i) x (S.ξ j x) = 0) :
    S.IsTotallyGeodesicDist S.kerDist := by
  rw [isTotallyGeodesicDist_def]
  intro U hU X Y hX hY hXker hYker x hx
  have hXat : MDiffAt (T% X) x := (hX x hx).mdifferentiableAt (hU.mem_nhds hx)
  have hYat : MDiffAt (T% Y) x := (hY x hx).mdifferentiableAt (hU.mem_nhds hx)
  have hXeq : X =ᶠ[𝓝 x]
      (∑ i : Fin p, (fun y ↦ S.η i y (X y)) • S.ξ i : Π y : M, TangentSpace I y) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    have hfy : S.f y (X y) = 0 := (S.mem_kerDist_iff y (X y)).mp (hXker y hy)
    have hsq : S.f y (S.f y (X y)) = 0 := by rw [hfy, map_zero]
    rw [S.f_apply_f_eq_Q_horizProj] at hsq
    have hhor : S.horizProj y (X y) = 0 := S.Q_injective y (by rwa [map_zero])
    have hhv := S.horizProj_add_vertProj y (X y)
    rw [hhor, zero_add, vertProj_apply] at hhv
    rw [section_sum_apply]; exact hhv.symm
  have hYeq : Y =ᶠ[𝓝 x]
      (∑ j : Fin p, (fun y ↦ S.η j y (Y y)) • S.ξ j : Π y : M, TangentSpace I y) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    have hfy : S.f y (Y y) = 0 := (S.mem_kerDist_iff y (Y y)).mp (hYker y hy)
    have hsq : S.f y (S.f y (Y y)) = 0 := by rw [hfy, map_zero]
    rw [S.f_apply_f_eq_Q_horizProj] at hsq
    have hhor : S.horizProj y (Y y) = 0 := S.Q_injective y (by rwa [map_zero])
    have hhv := S.horizProj_add_vertProj y (Y y)
    rw [hhor, zero_add, vertProj_apply] at hhv
    rw [section_sum_apply]; exact hhv.symm
  have hcov_sum (W : Π y : M, TangentSpace I y) (hWat : MDiffAt (T% W) x)
      (hWeq : W =ᶠ[𝓝 x]
        (∑ j : Fin p, (fun y ↦ S.η j y (W y)) • S.ξ j : Π y : M, TangentSpace I y))
      (v : TangentSpace I x) :
      S.cov W x v = ∑ j : Fin p,
        (mvfderiv I (fun y ↦ S.η j y (W y)) x v • S.ξ j x +
          S.η j x (W x) • S.cov (S.ξ j) x v) := by
    have hSm : ∀ j : Fin p, MDiffAt (T% ((fun y ↦ S.η j y (W y)) • S.ξ j)) x := fun j ↦
      (S.mdifferentiableAt_η_apply j hWat).smul_section (S.mdifferentiableAt_ξ j x)
    have hSum : MDiffAt (T% (∑ j : Fin p, (fun y ↦ S.η j y (W y)) • S.ξ j :
        Π y : M, TangentSpace I y)) x := by
      have hs := MDifferentiableAt.sum_section (s := Finset.univ)
        (t := fun j y ↦ ((fun z ↦ S.η j z (W z)) • S.ξ j) y) (fun j _ ↦ hSm j)
      have heq_tot : (fun y : M ↦ (⟨y, (∑ j : Fin p, (fun z ↦ S.η j z (W z)) • S.ξ j :
          Π z : M, TangentSpace I z) y⟩ : TotalSpace E (TangentSpace I))) =
          fun y : M ↦ ⟨y, ∑ j : Fin p, ((fun z ↦ S.η j z (W z)) • S.ξ j) y⟩ := by
        funext y; congr 1; exact section_sum_apply Finset.univ _ y
      exact heq_tot.symm ▸ hs
    have hceq := S.cov.isCovariantDerivativeOn.congr_of_eventuallyEq hWat hSum Filter.univ_mem hWeq
    have hcsum := TauCeti.Manifold.covariantDerivative_sum S.cov.isCovariantDerivativeOn
      (Set.mem_univ x) (s := Finset.univ) (τ := fun j ↦ (fun y ↦ S.η j y (W y)) • S.ξ j)
      (fun j _ ↦ hSm j)
    rw [hceq, hcsum]
    simp only [FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [S.cov.covariantDerivative_smul_section_apply (S.mdifferentiableAt_η_apply j hWat)
      (S.mdifferentiableAt_ξ j x), add_comm]
  have hXx : X x = ∑ i : Fin p, S.η i x (X x) • S.ξ i x := by
    have h0 := hXeq.self_of_nhds
    rwa [section_sum_apply] at h0
  have hYx : Y x = ∑ j : Fin p, S.η j x (Y x) • S.ξ j x := by
    have h0 := hYeq.self_of_nhds
    rwa [section_sum_apply] at h0
  rw [hcov_sum Y hYat hYeq (X x), hcov_sum X hXat hXeq (Y x), S.mem_kerDist_iff]
  have hsum_zero :
      (∑ j : Fin p, S.η j x (Y x) • S.cov (S.ξ j) x (X x)) +
        (∑ i : Fin p, S.η i x (X x) • S.cov (S.ξ i) x (Y x)) = 0 := by
    have hA : (∑ j : Fin p, S.η j x (Y x) • S.cov (S.ξ j) x (X x)) =
        ∑ i : Fin p, ∑ j : Fin p,
          (S.η i x (X x) * S.η j x (Y x)) • S.cov (S.ξ j) x (S.ξ i x) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      conv_lhs => rw [hXx]
      simp only [map_sum, map_smul, Finset.smul_sum, smul_smul]
      refine Finset.sum_congr rfl fun i _ ↦ by rw [mul_comm]
    have hB : (∑ i : Fin p, S.η i x (X x) • S.cov (S.ξ i) x (Y x)) =
        ∑ i : Fin p, ∑ j : Fin p,
          (S.η i x (X x) * S.η j x (Y x)) • S.cov (S.ξ i) x (S.ξ j x) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      conv_lhs => rw [hYx]
      simp only [map_sum, map_smul, Finset.smul_sum, smul_smul]
    rw [hA, hB, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [← smul_add, h i j x, smul_zero]
  simp only [Finset.sum_add_distrib, map_add, map_sum, map_smul, S.f_ξ, smul_zero,
    Finset.sum_const_zero, zero_add]
  have hpull : (∑ j : Fin p, S.η j x (Y x) • S.f x (S.cov (S.ξ j) x (X x))) +
      (∑ i : Fin p, S.η i x (X x) • S.f x (S.cov (S.ξ i) x (Y x))) =
      S.f x ((∑ j : Fin p, S.η j x (Y x) • S.cov (S.ξ j) x (X x)) +
        (∑ i : Fin p, S.η i x (X x) • S.cov (S.ξ i) x (Y x))) := by
    simp only [map_add, map_sum, map_smul]
  rw [hpull, hsum_zero, map_zero]

/-- If `[ξ_i, ξ_j] ∈ ker f` for all `i, j`, then `ker f` is involutive. -/
theorem isInvolutiveDistribution_kerDist_of_mlieBracket_xi_mem
    (h : ∀ (i j : Fin p) (x : M), mlieBracket I (S.ξ i) (S.ξ j) x ∈ S.kerDist x) :
    IsInvolutiveDistribution I S.kerDist := by
  rw [isInvolutiveDistribution_iff]
  intro U hU V W hV hW hVD hWD x hx
  have hVat : MDiffAt (T% V) x := (hV x hx).mdifferentiableAt (hU.mem_nhds hx)
  have hWat : MDiffAt (T% W) x := (hW x hx).mdifferentiableAt (hU.mem_nhds hx)
  have hVeq : V =ᶠ[𝓝 x]
      (∑ i : Fin p, (fun y ↦ S.η i y (V y)) • S.ξ i : Π y : M, TangentSpace I y) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    have hfy : S.f y (V y) = 0 := (S.mem_kerDist_iff y (V y)).mp (hVD y hy)
    have hsq : S.f y (S.f y (V y)) = 0 := by rw [hfy, map_zero]
    rw [S.f_apply_f_eq_Q_horizProj] at hsq
    have hhor : S.horizProj y (V y) = 0 := S.Q_injective y (by rwa [map_zero])
    have hhv := S.horizProj_add_vertProj y (V y)
    rw [hhor, zero_add, vertProj_apply] at hhv
    rw [section_sum_apply]; exact hhv.symm
  have hWeq : W =ᶠ[𝓝 x]
      (∑ j : Fin p, (fun y ↦ S.η j y (W y)) • S.ξ j : Π y : M, TangentSpace I y) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    have hfy : S.f y (W y) = 0 := (S.mem_kerDist_iff y (W y)).mp (hWD y hy)
    have hsq : S.f y (S.f y (W y)) = 0 := by rw [hfy, map_zero]
    rw [S.f_apply_f_eq_Q_horizProj] at hsq
    have hhor : S.horizProj y (W y) = 0 := S.Q_injective y (by rwa [map_zero])
    have hhv := S.horizProj_add_vertProj y (W y)
    rw [hhor, zero_add, vertProj_apply] at hhv
    rw [section_sum_apply]; exact hhv.symm
  rw [hVeq.mlieBracket_vectorField_eq hWeq]
  have : IsManifold I 2 M := .of_le (n := ∞) (by simp)
  exact mlieBracket_sum_smul_mem (I := I) (X := S.ξ) (D := S.kerDist x) (s := Finset.univ)
    (fun i _ ↦ S.mdifferentiableAt_ξ i x)
    (fun i _ ↦ (S.mem_kerDist_iff x (S.ξ i x)).mpr (S.f_ξ x i))
    (fun i _ j _ ↦ h i j x)
    (fun i _ ↦ S.mdifferentiableAt_η_apply i hVat)
    (fun j _ ↦ S.mdifferentiableAt_η_apply j hWat)

/-- If every `ξ_i` is a Killing field, then `f(TM) = (ker f)^⊥` is totally geodesic. -/
theorem isTotallyGeodesicDist_imgDist_of_isKillingField
    (hK : ∀ i : Fin p, S.metric.IsKillingField S.cov (S.ξ i)) :
    S.IsTotallyGeodesicDist S.imgDist := by
  rw [isTotallyGeodesicDist_def]
  intro U hU X Y hX hY hXD hYD x hx
  rw [S.mem_imgDist_iff]
  intro i
  have hXat : MDiffAt (T% X) x := (hX x hx).mdifferentiableAt (hU.mem_nhds hx)
  have hYat : MDiffAt (T% Y) x := (hY x hx).mdifferentiableAt (hU.mem_nhds hx)
  have hξ := S.mdifferentiableAt_ξ i x
  have hXzero : (fun y ↦ S.metric y (X y) (S.ξ i y)) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    rw [S.metric_apply_ξ, (S.mem_imgDist_iff y (X y)).mp (hXD y hy) i]
  have hYzero : (fun y ↦ S.metric y (Y y) (S.ξ i y)) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    rw [S.metric_apply_ξ, (S.mem_imgDist_iff y (Y y)).mp (hYD y hy) i]
  have h1 : S.metric x (S.cov Y x (X x)) (S.ξ i x) +
      S.metric x (Y x) (S.cov (S.ξ i) x (X x)) = 0 := by
    have hm := S.isMetricCompatible.mvfderiv_eq hYat hξ (X x)
    rw [hYzero.mvfderiv_eq, mvfderiv_const, zero_apply] at hm
    exact hm.symm
  have h2 : S.metric x (S.cov X x (Y x)) (S.ξ i x) +
      S.metric x (X x) (S.cov (S.ξ i) x (Y x)) = 0 := by
    have hm := S.isMetricCompatible.mvfderiv_eq hXat hξ (Y x)
    rw [hXzero.mvfderiv_eq, mvfderiv_const, zero_apply] at hm
    exact hm.symm
  have hKi : S.metric x (S.cov (S.ξ i) x (X x)) (Y x) +
      S.metric x (X x) (S.cov (S.ξ i) x (Y x)) = 0 :=
    (S.metric.isKillingField_iff_apply S.cov (S.ξ i)).mp (hK i) x (X x) (Y x)
  rw [← S.metric_apply_ξ, map_add, add_apply]
  rw [S.metric.apply_comm x (Y x) (S.cov (S.ξ i) x (X x))] at h1
  linarith

omit [FiniteDimensional ℝ E] in
/-- Distinct characteristic vectors `(ξ_i, ξ_j)` span a non-degenerate `2`-plane
(`planeDisc = 1`). -/
theorem isNonDegeneratePlane_xi {i j : Fin p} (hij : i ≠ j) (x : M) :
    S.metric.IsNonDegeneratePlane x (S.ξ i x) (S.ξ j x) := by
  rw [ContMDiffNondegenerateMetric.isNonDegeneratePlane_iff,
    ContMDiffNondegenerateMetric.planeDisc_def,
    S.metric_ξ_ξ, S.metric_ξ_ξ, S.metric_ξ_ξ]
  simp [hij]

section Curvature

variable [T2Space M]

/-- If `∇_{ξ_i} ξ_j = 0` for all `i, j`, then `R(ξ_i, ξ_j) ξ_k = 0`. -/
theorem curvatureTensor_xi_eq_zero
    (h : ∀ (i j : Fin p) (x : M), S.cov (S.ξ j) x (S.ξ i x) = 0)
    (i j k : Fin p) (x : M) :
    let _ := S.contMDiffCovariantDerivative
    S.cov.curvatureTensor x (S.ξ i x) (S.ξ j x) (S.ξ k x) = 0 := by
  dsimp only
  let _ := S.contMDiffCovariantDerivative
  rw [S.cov.curvatureTensor_apply x (S.contMDiff_ξ i) (S.contMDiff_ξ j) (S.contMDiff_ξ k),
    CovariantDerivative.curvatureOperator_apply]
  have h1 : (fun y ↦ S.cov (S.ξ k) y (S.ξ j y)) = (0 : Π y : M, TangentSpace I y) :=
    funext fun y ↦ h j k y
  have h2 : (fun y ↦ S.cov (S.ξ k) y (S.ξ i y)) = (0 : Π y : M, TangentSpace I y) :=
    funext fun y ↦ h i k y
  have h3 : mlieBracket I (S.ξ i) (S.ξ j) x = 0 := by
    rw [S.mlieBracket_eq_cov_sub (S.mdifferentiableAt_ξ i x) (S.mdifferentiableAt_ξ j x),
      h i j x, h j i x, sub_self]
  rw [h1, h2, h3, S.cov.zero, Pi.zero_apply, zero_apply, zero_apply, map_zero,
    sub_self, sub_zero]

/-- Flat leaves: if `∇_{ξ_i} ξ_j = 0` for all `i, j`, then `K(ξ_i, ξ_j) = 0`. -/
theorem sectionalCurvature_xi_eq_zero
    (h : ∀ (i j : Fin p) (x : M), S.cov (S.ξ j) x (S.ξ i x) = 0)
    (i j : Fin p) (x : M) :
    let _ := S.contMDiffCovariantDerivative
    S.metric.sectionalCurvature S.cov x (S.ξ i x) (S.ξ j x) = 0 := by
  dsimp only
  let _ := S.contMDiffCovariantDerivative
  rw [S.metric.sectionalCurvature_def, S.curvatureTensor_xi_eq_zero h i j j x,
    map_zero, zero_apply, zero_div]

end Curvature

/-! ### 3. Proposition 2.1 -/

section Proposition21

omit [FiniteDimensional ℝ E] in
/-- Eq. `\eqref{3.11A}`: for a normal structure, `dη^j(ξ_i, X) = 0`. -/
theorem dEta_xi_eq_zero_of_isNormal (hN : S.IsNormal) (i j : Fin p)
    {X : Π y : M, TangentSpace I y} (hX : CMDiff ∞ (T% X)) (x : M) :
    S.dEta j (S.ξ i) X x = 0 := by
  have h1 := congrArg (S.η j x) (S.isNormal_def.mp hN hX (S.contMDiff_ξ i) x)
  rw [N1_def, S.nijenhuis_xi_eq_f_N3, map_sub, S.η_f, map_sum, zero_sub, map_zero] at h1
  have hsum : (∑ k : Fin p, S.η j x ((2 * S.dEta k X (S.ξ i) x) • S.ξ k x)) =
      2 * S.dEta j X (S.ξ i) x := by
    simp [map_smul, S.η_apply_ξ]
  rw [hsum] at h1
  have hswap : S.dEta j (S.ξ i) X x = -S.dEta j X (S.ξ i) x := by
    rw [dEta_def, dEta_def, mlieBracket_swap_apply (V := S.ξ i), map_neg]; ring
  linarith

omit [FiniteDimensional ℝ E] in
/-- Proposition 2.1, part 1: for a normal structure, `N^(4)_{ij} = 0`. -/
theorem N4_eq_zero_of_isNormal (hN : S.IsNormal) (i j : Fin p)
    {X : Π y : M, TangentSpace I y} (hX : CMDiff ∞ (T% X)) (x : M) :
    S.N4 i j X x = 0 := by
  rw [S.N4_eq_two_dEta, S.dEta_xi_eq_zero_of_isNormal hN i j hX x, mul_zero]

omit [FiniteDimensional ℝ E] in
/-- Eq. `\eqref{3.11B}`: for a normal structure, `η^j([ξ_i, f X]) = 0`. -/
theorem η_mlieBracket_xi_f_eq_zero_of_isNormal (hN : S.IsNormal) (i j : Fin p)
    {X : Π y : M, TangentSpace I y} (hX : CMDiff ∞ (T% X)) (x : M) :
    S.η j x (mlieBracket I (S.ξ i) (fun y ↦ S.f y (X y)) x) = 0 := by
  have hd := S.dEta_xi_eq_zero_of_isNormal hN i j (S.contMDiff_f_apply hX) x
  have hconst : (fun y ↦ S.η j y (S.ξ i y)) = fun _ ↦ (if j = i then (1 : ℝ) else 0) :=
    funext fun y ↦ S.η_apply_ξ y j i
  have hzero : (fun y ↦ S.η j y (S.f y (X y))) = fun _ ↦ (0 : ℝ) :=
    funext fun y ↦ S.η_f y j (X y)
  rw [dEta_def, hconst, hzero, mvfderiv_const, mvfderiv_const, zero_apply, zero_apply] at hd
  linarith

omit [FiniteDimensional ℝ E] in
/-- Proposition 2.1, part 2: for a normal structure, `N^(3)_i = 0`. -/
theorem N3_eq_zero_of_isNormal (hN : S.IsNormal) (i : Fin p)
    {X : Π y : M, TangentSpace I y} (hX : CMDiff ∞ (T% X)) (x : M) :
    S.N3 i X x = 0 := by
  have hN1 := S.isNormal_def.mp hN hX (S.contMDiff_ξ i) x
  rw [N1_def, S.nijenhuis_xi_eq_f_N3] at hN1
  have hsum : (∑ j : Fin p, (2 * S.dEta j X (S.ξ i) x) • S.ξ j x) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hswap : S.dEta j X (S.ξ i) x = -S.dEta j (S.ξ i) X x := by
      rw [dEta_def, dEta_def, mlieBracket_swap_apply (V := X), map_neg]; ring
    rw [hswap, S.dEta_xi_eq_zero_of_isNormal hN i j hX x, neg_zero, mul_zero, zero_smul]
  rw [hsum, sub_zero] at hN1
  have hf2 : S.f x (S.f x (S.N3 i X x)) = 0 := by rw [hN1, map_zero]
  rw [S.f_apply_f] at hf2
  have hη : ∀ j : Fin p, S.η j x (S.N3 i X x) = 0 := fun j ↦ by
    rw [N3_def, map_sub, S.η_f, sub_zero]
    exact S.η_mlieBracket_xi_f_eq_zero_of_isNormal hN i j hX x
  have hsum2 : (∑ j : Fin p, S.η j x (S.N3 i X x) • S.ξ j x) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by rw [hη j, zero_smul]
  rw [hsum2, sub_zero] at hf2
  exact S.Q_injective x (by rwa [map_zero])

/-- Proposition 2.1, part 3 (`\eqref{3.1KK}`): for a normal structure,
`N^(2)_i(X, Y) = η^i([Q̃ X, f Y])`. -/
theorem N2_eq_of_isNormal (hN : S.IsNormal) (i : Fin p)
    {X Y : Π y : M, TangentSpace I y} (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (x : M) :
    S.N2 i X Y x = S.η i x (mlieBracket I (fun y ↦ S.Qtilde y (X y)) (fun y ↦ S.f y (Y y)) x) := by
  have hXat : MDiffAt (T% X) x := (hX x).mdifferentiableAt (by simp)
  have hfX := S.contMDiff_f_apply hX
  have h1 := congrArg (S.η i x) (S.isNormal_def.mp hN hfX hY x)
  rw [N1_def, nijenhuis_def, map_sub, map_sub, map_sub, map_add, S.η_f, S.η_f, S.η_f,
    zero_add, sub_zero, sub_zero, map_sum, map_zero] at h1
  have hsum_dEta : (∑ j : Fin p, S.η i x ((2 * S.dEta j (fun y ↦ S.f y (X y)) Y x) • S.ξ j x)) =
      2 * S.dEta i (fun y ↦ S.f y (X y)) Y x := by
    simp [map_smul, S.η_apply_ξ]
  rw [hsum_dEta] at h1
  have hzero_fX : (fun y ↦ S.η i y (S.f y (X y))) = fun _ ↦ (0 : ℝ) :=
    funext fun y ↦ S.η_f y i (X y)
  rw [dEta_def, hzero_fX, mvfderiv_const, zero_apply] at h1
  have hf2X : (fun y ↦ S.f y (S.f y (X y))) =
      (fun y ↦ S.Q y (X y)) -
        (∑ j : Fin p, (fun y ↦ S.η j y (X y)) • S.ξ j : Π y : M, TangentSpace I y) := by
    ext y; rw [Pi.sub_apply, section_sum_apply]; exact S.f_apply_f y (X y)
  have hbr_f2 : mlieBracket I (fun y ↦ S.f y (S.f y (X y))) (fun y ↦ S.f y (Y y)) x =
      mlieBracket I (fun y ↦ S.Q y (X y)) (fun y ↦ S.f y (Y y)) x -
        ∑ j : Fin p, mlieBracket I ((fun y ↦ S.η j y (X y)) • S.ξ j) (fun y ↦ S.f y (Y y)) x := by
    have hQX : MDiffAt (T% fun y ↦ S.Q y (X y)) x := S.mdifferentiableAt_Q_apply hXat
    have hSm : ∀ j : Fin p, MDiffAt (T% ((fun y ↦ S.η j y (X y)) • S.ξ j)) x := fun j ↦
      (S.mdifferentiableAt_η_apply j hXat).smul_section (S.mdifferentiableAt_ξ j x)
    have hSum : ∀ s : Finset (Fin p),
        MDiffAt (T% (∑ j ∈ s, (fun y ↦ S.η j y (X y)) • S.ξ j :
          Π y : M, TangentSpace I y)) x := fun s ↦ by
      have hs := MDifferentiableAt.sum_section (s := s)
        (t := fun j y ↦ ((fun z ↦ S.η j z (X z)) • S.ξ j) y) (fun j _ ↦ hSm j)
      have heq_tot : (fun y : M ↦ (⟨y, (∑ j ∈ s, (fun z ↦ S.η j z (X z)) • S.ξ j :
          Π z : M, TangentSpace I z) y⟩ : TotalSpace E (TangentSpace I))) =
          fun y : M ↦ ⟨y, ∑ j ∈ s, ((fun z ↦ S.η j z (X z)) • S.ξ j) y⟩ := by
        funext y; congr 1; exact section_sum_apply s _ y
      exact heq_tot.symm ▸ hs
    rw [hf2X, sub_eq_add_neg,
      mlieBracket_add_left hQX (mdifferentiableAt_neg_section (hSum Finset.univ)),
      mlieBracket_neg_left, ← sub_eq_add_neg]
    congr 1
    clear h1 hf2X
    induction (Finset.univ : Finset (Fin p)) using Finset.cons_induction with
    | empty => simp [mlieBracket_zero_left]
    | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons, mlieBracket_add_left (hSm a) (hSum s), ih]
  have hη_sum : S.η i x (∑ j : Fin p,
      mlieBracket I ((fun y ↦ S.η j y (X y)) • S.ξ j) (fun y ↦ S.f y (Y y)) x) =
      -mvfderiv I (fun y ↦ S.η i y (X y)) x (S.f x (Y x)) := by
    rw [map_sum]
    have hterm : ∀ j : Fin p,
        S.η i x (mlieBracket I ((fun y ↦ S.η j y (X y)) • S.ξ j) (fun y ↦ S.f y (Y y)) x) =
          if i = j then -mvfderiv I (fun y ↦ S.η j y (X y)) x (S.f x (Y x)) else 0 := fun j ↦ by
      rw [mlieBracket_smul_left (S.mdifferentiableAt_η_apply j hXat) (S.mdifferentiableAt_ξ j x),
        map_add, map_smul, map_smul, S.η_apply_ξ,
        S.η_mlieBracket_xi_f_eq_zero_of_isNormal hN j i hY x,
        smul_eq_mul, smul_eq_mul, mul_zero, add_zero]
      split_ifs <;> ring
    simp [hterm]
  rw [hbr_f2, map_sub, hη_sum] at h1
  have hQtilde_eq : (fun y ↦ S.Qtilde y (X y)) = (fun y ↦ S.Q y (X y)) - X :=
    funext fun y ↦ S.Qtilde_apply y (X y)
  have hbr_Qtilde : mlieBracket I (fun y ↦ S.Qtilde y (X y)) (fun y ↦ S.f y (Y y)) x =
      mlieBracket I (fun y ↦ S.Q y (X y)) (fun y ↦ S.f y (Y y)) x -
        mlieBracket I X (fun y ↦ S.f y (Y y)) x := by
    rw [hQtilde_eq, sub_eq_add_neg,
      mlieBracket_add_left (S.mdifferentiableAt_Q_apply hXat) (mdifferentiableAt_neg_section hXat),
      mlieBracket_neg_left, ← sub_eq_add_neg]
  rw [hbr_Qtilde, map_sub, N2_def, lieDerivEta_def, lieDerivEta_def,
    mlieBracket_swap_apply (V := fun y ↦ S.f y (Y y)), map_neg]
  linarith

/-- Eq. `\eqref{3.30}` (`main.tex:484`): for a normal structure, `∇_{ξ_i} ξ_j + ∇_{ξ_j} ξ_i = 0`. -/
theorem cov_xi_add_eq_zero_of_isNormal [T2Space M] (hN : S.IsNormal) (i j : Fin p) (x : M) :
    S.cov (S.ξ j) x (S.ξ i x) + S.cov (S.ξ i) x (S.ξ j x) = 0 := by
  refine (S.metric.nondegenerate x).1 _ fun w ↦ ?_
  obtain ⟨X, hX, hXx⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ w
  have hXat : MDiffAt (T% X) x := (hX x).mdifferentiableAt (by simp)
  have h := S.two_dEta_xi_add_eq_cov i j hXat
  rw [S.dEta_xi_eq_zero_of_isNormal hN j i hX x,
    S.dEta_xi_eq_zero_of_isNormal hN i j hX x, hXx] at h
  change S.metric x _ w = 0
  linarith

/-- Proposition 2.1, part 4: for a normal structure, `ker f` is totally geodesic. -/
theorem isTotallyGeodesicDist_kerDist_of_isNormal [T2Space M] (hN : S.IsNormal) :
    S.IsTotallyGeodesicDist S.kerDist :=
  S.isTotallyGeodesicDist_kerDist_of_cov_xi_add_eq_zero (S.cov_xi_add_eq_zero_of_isNormal hN)

/-- **Proposition 2.1**: On a normal metric weak para-`f`-manifold,
`N^(3)_i = 0`, `N^(4)_{ij} = 0`, `N^(2)_i(X, Y) = η^i([Q̃ X, f Y])`, and `ker f` is totally
geodesic. -/
theorem proposition_2_1 [T2Space M] (hN : S.IsNormal) :
    (∀ (i : Fin p) ⦃X : Π y : M, TangentSpace I y⦄, CMDiff ∞ (T% X) → ∀ x : M, S.N3 i X x = 0) ∧
    (∀ (i j : Fin p) ⦃X : Π y : M, TangentSpace I y⦄, CMDiff ∞ (T% X) →
      ∀ x : M, S.N4 i j X x = 0) ∧
    (∀ (i : Fin p) ⦃X Y : Π y : M, TangentSpace I y⦄, CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) →
      ∀ x : M, S.N2 i X Y x =
        S.η i x (mlieBracket I (fun y ↦ S.Qtilde y (X y)) (fun y ↦ S.f y (Y y)) x)) ∧
    S.IsTotallyGeodesicDist S.kerDist :=
  ⟨fun i _ hX x ↦ S.N3_eq_zero_of_isNormal hN i hX x,
   fun i j _ hX x ↦ S.N4_eq_zero_of_isNormal hN i j hX x,
   fun i _ _ hX hY x ↦ S.N2_eq_of_isNormal hN i hX hY x,
   S.isTotallyGeodesicDist_kerDist_of_isNormal hN⟩

end Proposition21

/-! ### 4. Theorem 2.1: Weak Para-`K`-Manifolds -/

section Theorem21

variable [T2Space M]

/-- Helper: if `dΦ = 0` and `dη^k(ξ_j, ξ_i) = 0`, then `[ξ_i, ξ_j] = 0`. -/
theorem mlieBracket_xi_eq_zero_of_dPhi_dEta
    (hdPhi : S.IsClosedPhi)
    (hdEta : ∀ (k i j : Fin p) (x : M), S.dEta k (S.ξ j) (S.ξ i) x = 0)
    (i j : Fin p) (x : M) :
    mlieBracket I (S.ξ i) (S.ξ j) x = 0 := by
  refine (S.metric.nondegenerate x).1 _ fun w ↦ ?_
  change S.metric x (mlieBracket I (S.ξ i) (S.ξ j) x) w = 0
  rw [← S.horizProj_add_vertProj x w, map_add]
  have hhor : S.metric x (mlieBracket I (S.ξ i) (S.ξ j) x) (S.horizProj x w) = 0 := by
    obtain ⟨u, hu⟩ := S.mem_range_f_of_forall_η_eq_zero x fun k ↦ S.η_horizProj x k w
    obtain ⟨X, hX, hXu⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
    have h3 := S.three_dPhi_xi_xi X i j x
    rw [S.isClosedPhi_def.mp hdPhi hX (S.contMDiff_ξ i) (S.contMDiff_ξ j) x, mul_zero,
      hXu, hu] at h3
    linarith
  have hvert : S.metric x (mlieBracket I (S.ξ i) (S.ξ j) x) (S.vertProj x w) = 0 := by
    rw [vertProj_apply, map_sum]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [map_smul, smul_eq_mul, ← S.two_dEta_xi_xi k i j x, hdEta k i j x, mul_zero, mul_zero]
  rw [hhor, hvert, add_zero]

/-- On a weak para-`K`-manifold, `[ξ_i, ξ_j] = 0`. -/
theorem mlieBracket_xi_eq_zero_of_isWeakParaK (hK : S.IsWeakParaK) (i j : Fin p) (x : M) :
    mlieBracket I (S.ξ i) (S.ξ j) x = 0 := by
  obtain ⟨hN, hdPhi⟩ := S.isWeakParaK_iff.mp hK
  exact S.mlieBracket_xi_eq_zero_of_dPhi_dEta hdPhi
    (fun k a b y ↦ S.dEta_xi_eq_zero_of_isNormal hN b k (S.contMDiff_ξ a) y) i j x

/-- Eq. `\eqref{6.1e}` on a weak para-`K`-manifold: `∇_{ξ_i} ξ_j = 0`. -/
theorem cov_xi_eq_zero_of_isWeakParaK (hK : S.IsWeakParaK) (i j : Fin p) (x : M) :
    S.cov (S.ξ j) x (S.ξ i x) = 0 := by
  obtain ⟨hN, _⟩ := S.isWeakParaK_iff.mp hK
  refine eq_zero_of_add_and_sub_eq_zero (S.cov_xi_add_eq_zero_of_isNormal hN i j x) ?_
  rw [← S.mlieBracket_eq_cov_sub (S.mdifferentiableAt_ξ i x) (S.mdifferentiableAt_ξ j x),
    S.mlieBracket_xi_eq_zero_of_isWeakParaK hK i j x]

/-- General Killing equivalence when `dΦ = 0`, `N^(4)_{ij} = 0`, and `∇_{ξ_i} ξ_j = 0`:
`N^(3)_i = 0 ↔ IsKillingField (ξ_i)`. -/
theorem N3_eq_zero_iff_isKillingField_of_closedPhi
    (hdPhi : S.IsClosedPhi)
    (hN4 : ∀ (i j : Fin p) ⦃X : Π y : M, TangentSpace I y⦄, CMDiff ∞ (T% X) →
      ∀ x : M, S.N4 i j X x = 0)
    (hcov : ∀ (i j : Fin p) (x : M), S.cov (S.ξ j) x (S.ξ i x) = 0)
    (i : Fin p) :
    (∀ ⦃X : Π y : M, TangentSpace I y⦄, CMDiff ∞ (T% X) → ∀ x : M, S.N3 i X x = 0) ↔
      S.metric.IsKillingField S.cov (S.ξ i) := by
  have hLg_f : ∀ {X Y : Π y : M, TangentSpace I y} (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y))
      (x : M), S.metric.lieDerivMetric S.cov (S.ξ i) x (X x) (S.f x (Y x)) +
        S.metric x (X x) (S.N3 i Y x) = 0 := fun hX hY x ↦ by
    rw [← S.lieDerivPhi_eq_lieDerivMetric_add i ((hX x).mdifferentiableAt (by simp))
      ((hY x).mdifferentiableAt (by simp)), S.lieDerivPhi_xi_eq_three_dPhi,
      S.isClosedPhi_def.mp hdPhi (S.contMDiff_ξ i) hX hY x, mul_zero]
  constructor
  · intro hN3
    rw [S.metric.isKillingField_iff]
    intro x
    ext u v
    rw [LinearMap.zero_apply, LinearMap.zero_apply]
    have hhor_right : ∀ (a b : TangentSpace I x),
        S.metric.lieDerivMetric S.cov (S.ξ i) x a (S.horizProj x b) = 0 := fun a b ↦ by
      obtain ⟨w, hw⟩ := S.mem_range_f_of_forall_η_eq_zero x fun j ↦ S.η_horizProj x j b
      obtain ⟨X, hX, hXa⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ a
      obtain ⟨Y, hY, hYw⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ w
      have h := hLg_f hX hY x
      rw [hN3 hY x, map_zero, add_zero, hXa, hYw, hw] at h
      exact h
    have hver_ver : ∀ j k : Fin p,
        S.metric.lieDerivMetric S.cov (S.ξ i) x (S.ξ j x) (S.ξ k x) = 0 := fun j k ↦ by
      rw [S.metric.lieDerivMetric_apply]
      have hji : S.cov (S.ξ i) x (S.ξ j x) = 0 := hcov j i x
      have hki : S.cov (S.ξ i) x (S.ξ k x) = 0 := hcov k i x
      rw [hji, hki, map_zero, zero_apply, map_zero, add_zero]
    have hhor_ver : ∀ (a : TangentSpace I x) (j : Fin p),
        S.metric.lieDerivMetric S.cov (S.ξ i) x (S.horizProj x a) (S.ξ j x) = 0 := fun a j ↦ by
      obtain ⟨X, hX, hXa⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ (S.horizProj x a)
      have hXat : MDiffAt (T% X) x := (hX x).mdifferentiableAt (by simp)
      have hbr : mlieBracket I (S.ξ i) (S.ξ j) x = 0 := by
        rw [S.mlieBracket_eq_cov_sub (S.mdifferentiableAt_ξ i x) (S.mdifferentiableAt_ξ j x),
          hcov i j x, hcov j i x, sub_self]
      have hLg := S.isLeviCivitaConnection.lieDerivMetric_eq_mvfderiv
        (S.mdifferentiableAt_ξ i x) hXat (S.mdifferentiableAt_ξ j x)
      have hN4ij := hN4 i j hX x
      rw [N4_def] at hN4ij
      have hmet_eq : (fun y ↦ S.metric y (X y) (S.ξ j y)) = fun y ↦ S.η j y (X y) :=
        funext fun y ↦ S.metric_apply_ξ y (X y) j
      rw [hXa, hmet_eq, S.metric_apply_ξ, hbr, map_zero, sub_zero] at hLg
      linarith
    rw [← S.horizProj_add_vertProj x u, ← S.horizProj_add_vertProj x v,
      map_add, hhor_right, zero_add, map_add, LinearMap.add_apply]
    rw [vertProj_apply, map_sum, map_sum]
    have h1 : (∑ j : Fin p, S.metric.lieDerivMetric S.cov (S.ξ i) x
        (S.horizProj x u) (S.η j x v • S.ξ j x)) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by rw [map_smul, hhor_ver, smul_zero]
    have h2 : (∑ j : Fin p, S.metric.lieDerivMetric S.cov (S.ξ i) x
        (S.vertProj x u) (S.η j x v • S.ξ j x)) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        rw [map_smul, vertProj_apply, map_sum, LinearMap.sum_apply]
        have hs : (∑ k : Fin p, S.metric.lieDerivMetric S.cov (S.ξ i) x
            (S.η k x u • S.ξ k x) (S.ξ j x)) = 0 :=
          Finset.sum_eq_zero fun k _ ↦ by
            rw [map_smul, LinearMap.smul_apply, hver_ver, smul_zero]
        rw [hs, smul_zero]
    rw [h1, h2, add_zero]
  · intro hKi Y hY x
    refine (S.metric.nondegenerate x).2 _ fun u ↦ ?_
    obtain ⟨X, hX, hXu⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
    have h := hLg_f hX hY x
    have hKix := (S.metric.isKillingField_iff S.cov (S.ξ i)).mp hKi x
    rw [hKix, LinearMap.zero_apply, LinearMap.zero_apply, zero_add, hXu] at h
    exact h

/-- Theorem 2.1, part 1: on a weak para-`K`-manifold, every `ξ_i` is a Killing vector field. -/
theorem isKillingField_ξ_of_isWeakParaK (hK : S.IsWeakParaK) (i : Fin p) :
    S.metric.IsKillingField S.cov (S.ξ i) := by
  obtain ⟨hN, hdPhi⟩ := S.isWeakParaK_iff.mp hK
  exact (S.N3_eq_zero_iff_isKillingField_of_closedPhi hdPhi
    (fun a b _ hX x ↦ S.N4_eq_zero_of_isNormal hN a b hX x)
    (S.cov_xi_eq_zero_of_isWeakParaK hK) i).mp
    (fun _ hX x ↦ S.N3_eq_zero_of_isNormal hN i hX x)

/-- **Theorem 2.1**: On a weak para-`K`-manifold, `ξ_1, …, ξ_p` are Killing
vector fields and `∇_{ξ_i} ξ_j = 0`; thus `ker f` is integrable and defines a totally geodesic
Riemannian foliation with flat leaves (`K(ξ_i, ξ_j) = 0`). -/
theorem theorem_2_1 (hK : S.IsWeakParaK) :
    let _ := S.contMDiffCovariantDerivative
    (∀ i : Fin p, S.metric.IsKillingField S.cov (S.ξ i)) ∧
    (∀ (i j : Fin p) (x : M), S.cov (S.ξ j) x (S.ξ i x) = 0) ∧
    IsInvolutiveDistribution I S.kerDist ∧
    S.IsTotallyGeodesicDist S.kerDist ∧
    S.IsRiemannianFoliation ∧
    (∀ (i j : Fin p) (x : M), S.metric.sectionalCurvature S.cov x (S.ξ i x) (S.ξ j x) = 0) := by
  dsimp only
  let _ := S.contMDiffCovariantDerivative
  obtain ⟨hN, _⟩ := S.isWeakParaK_iff.mp hK
  have hKill := S.isKillingField_ξ_of_isWeakParaK hK
  have hcov := S.cov_xi_eq_zero_of_isWeakParaK hK
  have hinv : IsInvolutiveDistribution I S.kerDist :=
    S.isInvolutiveDistribution_kerDist_of_mlieBracket_xi_mem fun i j x ↦ by
      rw [S.mlieBracket_xi_eq_zero_of_isWeakParaK hK]; exact Submodule.zero_mem _
  have htg_ker := S.isTotallyGeodesicDist_kerDist_of_isNormal hN
  have htg_img := S.isTotallyGeodesicDist_imgDist_of_isKillingField hKill
  exact ⟨hKill, hcov, hinv, htg_ker, S.isRiemannianFoliation_iff.mpr ⟨hinv, htg_img⟩,
    S.sectionalCurvature_xi_eq_zero hcov⟩

end Theorem21

/-! ### 5. Theorem 2.2: Weak Almost Para-`S`-Manifolds -/

section Theorem22

omit [FiniteDimensional ℝ E] in
/-- Theorem 2.2, part 1: for a weak almost para-`S`-structure, `N^(2)_i = 0`. -/
theorem N2_eq_zero_of_isWeakAlmostParaS (hS : S.IsWeakAlmostParaS) (i : Fin p)
    {X Y : Π y : M, TangentSpace I y} (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (x : M) :
    S.N2 i X Y x = 0 := by
  have hS' := S.isWeakAlmostParaS_def.mp hS
  rw [S.N2_eq_two_dEta, hS' i (S.contMDiff_f_apply hX) hY x, hS' i (S.contMDiff_f_apply hY) hX x,
    Phi_def, Phi_def, S.metric.apply_comm x (S.f x (Y x)) (S.f x (X x))]
  ring

omit [FiniteDimensional ℝ E] in
/-- Theorem 2.2, part 2: for a weak almost para-`S`-structure, `N^(4)_{ij} = 0`. -/
theorem N4_eq_zero_of_isWeakAlmostParaS (hS : S.IsWeakAlmostParaS) (i j : Fin p)
    {X : Π y : M, TangentSpace I y} (hX : CMDiff ∞ (T% X)) (x : M) :
    S.N4 i j X x = 0 := by
  rw [S.N4_eq_two_dEta, S.isWeakAlmostParaS_def.mp hS j (S.contMDiff_ξ i) hX x,
    S.Phi_ξ_left, mul_zero]

omit [FiniteDimensional ℝ E] in
/-- Theorem 2.2, part 3 (`\eqref{E-N1}`): for a weak almost para-`S`-structure,
`(N^(1)(X, Y))^⊥ = 2 g(X, f Q̃ Y) • ξ̄`. -/
theorem vertProj_N1_eq_of_isWeakAlmostParaS (hS : S.IsWeakAlmostParaS)
    {X Y : Π y : M, TangentSpace I y} (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (x : M) :
    S.vertProj x (S.N1 X Y x) =
      (2 * S.metric x (X x) (S.f x (S.Qtilde x (Y x)))) • S.barXi x := by
  have hS' := S.isWeakAlmostParaS_def.mp hS
  have hcomp : ∀ i : Fin p, S.η i x (S.N1 X Y x) =
      2 * S.metric x (X x) (S.f x (S.Qtilde x (Y x))) := fun i ↦ by
    have hη_br : S.η i x (mlieBracket I (fun y ↦ S.f y (X y)) (fun y ↦ S.f y (Y y)) x) =
        -2 * S.Phi x (S.f x (X x)) (S.f x (Y x)) := by
      have hd := hS' i (S.contMDiff_f_apply hX) (S.contMDiff_f_apply hY) x
      have hz1 : (fun y ↦ S.η i y (S.f y (Y y))) = fun _ ↦ (0 : ℝ) :=
        funext fun y ↦ S.η_f y i (Y y)
      have hz2 : (fun y ↦ S.η i y (S.f y (X y))) = fun _ ↦ (0 : ℝ) :=
        funext fun y ↦ S.η_f y i (X y)
      rw [dEta_def, hz1, hz2, mvfderiv_const, zero_apply, zero_apply] at hd
      linarith
    have hPhi_ff : -S.Phi x (S.f x (X x)) (S.f x (Y x)) - S.Phi x (X x) (Y x) =
        S.metric x (X x) (S.f x (S.Qtilde x (Y x))) := by
      rw [Phi_def, Phi_def, S.metric_f_left x (X x), S.f_apply_f_apply_f, S.Qtilde_apply,
        map_sub, map_sub]
      ring
    rw [N1_def, nijenhuis_def, map_sub, map_sub, map_sub, map_add, S.η_f, S.η_f, S.η_f,
      zero_add, sub_zero, sub_zero, hη_br, map_sum]
    have hsum : (∑ j : Fin p, S.η i x ((2 * S.dEta j X Y x) • S.ξ j x)) =
        2 * S.Phi x (X x) (Y x) := by
      simp [map_smul, S.η_apply_ξ, hS' i hX hY x]
    rw [hsum]
    linarith
  rw [vertProj_apply, barXi_def, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hcomp i]

/-- For a weak almost para-`S`-structure with at least one `i : Fin p`, `dΦ = 0` follows from
`d² η^i = 0` (`SmoothForm.mextDeriv_mextDeriv`). -/
theorem isClosedPhi_of_isWeakAlmostParaS [T2Space M] (hS : S.IsWeakAlmostParaS) (i : Fin p) :
    S.IsClosedPhi := by
  have hS' := S.isWeakAlmostParaS_def.mp hS
  have heq : mextDeriv (S.etaForm i).1 = (2 : ℝ) • S.PhiForm.1 := by
    funext x
    ext v
    obtain ⟨X, hX, hX0⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ (v 0)
    obtain ⟨Y, hY, hY1⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ (v 1)
    have hv : v = ![X x, Y x] := by
      ext k; fin_cases k <;> simp [hX0, hY1]
    rw [hv, S.mextDeriv_etaForm_eq_two_mul_dEta i ((hX x).mdifferentiableAt (by simp))
      ((hY x).mdifferentiableAt (by simp)), hS' i hX hY x]
    change 2 * S.Phi x (X x) (Y x) = (2 : ℝ) * S.PhiForm.1 x ![X x, Y x]
    rw [S.PhiForm_apply]
  have hd2 : mextDeriv (mextDeriv (S.etaForm i).1) = 0 :=
    SmoothForm.mextDeriv_mextDeriv (S.etaForm i)
  have h2dPhi : mextDeriv S.PhiForm.1 = 0 := by
    have hsm : mextDeriv ((2 : ℝ) • S.PhiForm.1) = (2 : ℝ) • mextDeriv S.PhiForm.1 :=
      mextDeriv_smul (I := I) (2 : ℝ) S.PhiForm.1
    rw [heq, hsm] at hd2
    have h0 := congrArg ((2⁻¹ : ℝ) • ·) hd2
    simpa [smul_smul] using h0
  rw [isClosedPhi_def]
  intro X Y Z hX hY hZ x
  have h := congrFun (congrArg DFunLike.coe (congrFun h2dPhi x)) ![X x, Y x, Z x]
  rw [S.mextDeriv_PhiForm_eq_three_mul_dPhi ((hX x).mdifferentiableAt (by simp))
    ((hY x).mdifferentiableAt (by simp)) ((hZ x).mdifferentiableAt (by simp))] at h
  change 3 * S.dPhi X Y Z x = 0 at h
  linarith

/-- For `[NeZero p]`, `IsWeakParaS` is equivalent to `IsNormal ∧ IsWeakAlmostParaS` because
`dΦ = 0` follows automatically from `dη^0 = Φ`. -/
theorem isWeakParaS_iff_isNormal_and_isWeakAlmostParaS [T2Space M] [NeZero p] :
    S.IsWeakParaS ↔ S.IsNormal ∧ S.IsWeakAlmostParaS := by
  rw [S.isWeakParaS_iff, S.isWeakParaK_iff]
  exact ⟨fun ⟨⟨hN, _⟩, hS⟩ ↦ ⟨hN, hS⟩,
    fun ⟨hN, hS⟩ ↦ ⟨⟨hN, S.isClosedPhi_of_isWeakAlmostParaS hS (0 : Fin p)⟩, hS⟩⟩

/-- On a weak almost para-`S`-manifold, `[ξ_i, ξ_j] = 0`. -/
theorem mlieBracket_xi_eq_zero_of_isWeakAlmostParaS [T2Space M] (hS : S.IsWeakAlmostParaS)
    (i j : Fin p) (x : M) :
    mlieBracket I (S.ξ i) (S.ξ j) x = 0 :=
  S.mlieBracket_xi_eq_zero_of_dPhi_dEta (S.isClosedPhi_of_isWeakAlmostParaS hS i)
    (fun k a b y ↦ by
      rw [S.isWeakAlmostParaS_def.mp hS k (S.contMDiff_ξ b) (S.contMDiff_ξ a) y, S.Phi_ξ_left])
    i j x

/-- On a weak almost para-`S`-manifold, `∇_{ξ_i} ξ_j = 0`. -/
theorem cov_xi_eq_zero_of_isWeakAlmostParaS [T2Space M] (hS : S.IsWeakAlmostParaS)
    (i j : Fin p) (x : M) :
    S.cov (S.ξ j) x (S.ξ i x) = 0 := by
  have hS' := S.isWeakAlmostParaS_def.mp hS
  have hadd : S.cov (S.ξ j) x (S.ξ i x) + S.cov (S.ξ i) x (S.ξ j x) = 0 := by
    refine (S.metric.nondegenerate x).1 _ fun w ↦ ?_
    obtain ⟨X, hX, hXw⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ w
    have h := S.two_dEta_xi_add_eq_cov i j ((hX x).mdifferentiableAt (by simp))
    rw [hS' i (S.contMDiff_ξ j) hX x, hS' j (S.contMDiff_ξ i) hX x, S.Phi_ξ_left, S.Phi_ξ_left,
      hXw] at h
    change S.metric x _ w = 0
    linarith
  refine eq_zero_of_add_and_sub_eq_zero hadd ?_
  rw [← S.mlieBracket_eq_cov_sub (S.mdifferentiableAt_ξ i x) (S.mdifferentiableAt_ξ j x),
    S.mlieBracket_xi_eq_zero_of_isWeakAlmostParaS hS i j x]

/-- Theorem 2.2, part 4: on a weak almost para-`S`-manifold, `N^(3)_i = 0` iff `ξ_i` is Killing. -/
theorem N3_eq_zero_iff_isKillingField_of_isWeakAlmostParaS [T2Space M]
    (hS : S.IsWeakAlmostParaS) (i : Fin p) :
    (∀ ⦃X : Π y : M, TangentSpace I y⦄, CMDiff ∞ (T% X) → ∀ x : M, S.N3 i X x = 0) ↔
      S.metric.IsKillingField S.cov (S.ξ i) :=
  S.N3_eq_zero_iff_isKillingField_of_closedPhi (S.isClosedPhi_of_isWeakAlmostParaS hS i)
    (fun a b _ hX x ↦ S.N4_eq_zero_of_isWeakAlmostParaS hS a b hX x)
    (S.cov_xi_eq_zero_of_isWeakAlmostParaS hS) i

/-- **Theorem 2.2**: On a weak almost para-`S`-manifold, `N^(2)_i = 0`,
`N^(4)_{ij} = 0`, `(N^(1)(X, Y))^⊥ = 2 g(X, f Q̃ Y) • ξ̄`, and
`N^(3)_i = 0 ↔ IsKillingField ξ_i`. -/
theorem theorem_2_2 [T2Space M] (hS : S.IsWeakAlmostParaS) :
    (∀ (i : Fin p) ⦃X Y : Π y : M, TangentSpace I y⦄, CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) →
      ∀ x : M, S.N2 i X Y x = 0) ∧
    (∀ (i j : Fin p) ⦃X : Π y : M, TangentSpace I y⦄, CMDiff ∞ (T% X) →
      ∀ x : M, S.N4 i j X x = 0) ∧
    (∀ ⦃X Y : Π y : M, TangentSpace I y⦄, CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) →
      ∀ x : M, S.vertProj x (S.N1 X Y x) =
        (2 * S.metric x (X x) (S.f x (S.Qtilde x (Y x)))) • S.barXi x) ∧
    (∀ i : Fin p,
      (∀ ⦃X : Π y : M, TangentSpace I y⦄, CMDiff ∞ (T% X) → ∀ x : M, S.N3 i X x = 0) ↔
        S.metric.IsKillingField S.cov (S.ξ i)) :=
  ⟨fun i _ _ hX hY x ↦ S.N2_eq_zero_of_isWeakAlmostParaS hS i hX hY x,
   fun i j _ hX x ↦ S.N4_eq_zero_of_isWeakAlmostParaS hS i j hX x,
   fun _ _ hX hY x ↦ S.vertProj_N1_eq_of_isWeakAlmostParaS hS hX hY x,
   fun i ↦ S.N3_eq_zero_iff_isKillingField_of_isWeakAlmostParaS hS i⟩

end Theorem22

/-! ### 6. Theorem 2.3: Weak Almost Para-`C`-Manifolds -/

section Theorem23

omit [FiniteDimensional ℝ E] in
/-- Theorem 2.3, part 1: for a weak almost para-`C`-structure, `N^(2)_i = 0`. -/
theorem N2_eq_zero_of_isWeakAlmostParaC (hC : S.IsWeakAlmostParaC) (i : Fin p)
    {X Y : Π y : M, TangentSpace I y} (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (x : M) :
    S.N2 i X Y x = 0 := by
  have hdEta := S.isClosedEta_def.mp (S.isWeakAlmostParaC_iff.mp hC).2
  rw [S.N2_eq_two_dEta, hdEta i (S.contMDiff_f_apply hX) hY x,
    hdEta i (S.contMDiff_f_apply hY) hX x]
  ring

omit [FiniteDimensional ℝ E] in
/-- Theorem 2.3, part 2: for a weak almost para-`C`-structure, `N^(4)_{ij} = 0`. -/
theorem N4_eq_zero_of_isWeakAlmostParaC (hC : S.IsWeakAlmostParaC) (i j : Fin p)
    {X : Π y : M, TangentSpace I y} (hX : CMDiff ∞ (T% X)) (x : M) :
    S.N4 i j X x = 0 := by
  have hdEta := S.isClosedEta_def.mp (S.isWeakAlmostParaC_iff.mp hC).2
  rw [S.N4_eq_two_dEta, hdEta j (S.contMDiff_ξ i) hX x, mul_zero]

omit [FiniteDimensional ℝ E] in
/-- Theorem 2.3, part 3: for a weak almost para-`C`-structure, `N^(1) = [f, f]`. -/
theorem N1_eq_nijenhuis_of_isWeakAlmostParaC (hC : S.IsWeakAlmostParaC)
    {X Y : Π y : M, TangentSpace I y} (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (x : M) :
    S.N1 X Y x = S.nijenhuis X Y x := by
  have hdEta := S.isClosedEta_def.mp (S.isWeakAlmostParaC_iff.mp hC).2
  rw [N1_def]
  have hsum : (∑ i : Fin p, (2 * S.dEta i X Y x) • S.ξ i x) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [hdEta i hX hY x, mul_zero, zero_smul]
  rw [hsum, sub_zero]

/-- Eq. `\eqref{6.1d}` on a weak almost para-`C`-manifold: `[ξ_i, ξ_j] = 0`. -/
theorem mlieBracket_xi_eq_zero_of_isWeakAlmostParaC [T2Space M] (hC : S.IsWeakAlmostParaC)
    (i j : Fin p) (x : M) :
    mlieBracket I (S.ξ i) (S.ξ j) x = 0 := by
  obtain ⟨hdPhi, hdEta⟩ := S.isWeakAlmostParaC_iff.mp hC
  exact S.mlieBracket_xi_eq_zero_of_dPhi_dEta hdPhi
    (fun k a b y ↦ S.isClosedEta_def.mp hdEta k (S.contMDiff_ξ b) (S.contMDiff_ξ a) y) i j x

/-- Eq. `\eqref{6.1e}` on a weak almost para-`C`-manifold: `∇_{ξ_i} ξ_j = 0`. -/
theorem cov_xi_eq_zero_of_isWeakAlmostParaC [T2Space M] (hC : S.IsWeakAlmostParaC)
    (i j : Fin p) (x : M) :
    S.cov (S.ξ j) x (S.ξ i x) = 0 := by
  have hdEta := S.isClosedEta_def.mp (S.isWeakAlmostParaC_iff.mp hC).2
  have hadd : S.cov (S.ξ j) x (S.ξ i x) + S.cov (S.ξ i) x (S.ξ j x) = 0 := by
    refine (S.metric.nondegenerate x).1 _ fun w ↦ ?_
    obtain ⟨X, hX, hXw⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ w
    have h := S.two_dEta_xi_add_eq_cov i j ((hX x).mdifferentiableAt (by simp))
    rw [hdEta i (S.contMDiff_ξ j) hX x, hdEta j (S.contMDiff_ξ i) hX x, hXw] at h
    change S.metric x _ w = 0
    linarith
  refine eq_zero_of_add_and_sub_eq_zero hadd ?_
  rw [← S.mlieBracket_eq_cov_sub (S.mdifferentiableAt_ξ i x) (S.mdifferentiableAt_ξ j x),
    S.mlieBracket_xi_eq_zero_of_isWeakAlmostParaC hC i j x]

/-- Theorem 2.3, part 5: on a weak almost para-`C`-manifold, `N^(3)_i = 0` iff `ξ_i` is Killing. -/
theorem N3_eq_zero_iff_isKillingField_of_isWeakAlmostParaC [T2Space M]
    (hC : S.IsWeakAlmostParaC) (i : Fin p) :
    (∀ ⦃X : Π y : M, TangentSpace I y⦄, CMDiff ∞ (T% X) → ∀ x : M, S.N3 i X x = 0) ↔
      S.metric.IsKillingField S.cov (S.ξ i) :=
  S.N3_eq_zero_iff_isKillingField_of_closedPhi (S.isWeakAlmostParaC_iff.mp hC).1
    (fun a b _ hX x ↦ S.N4_eq_zero_of_isWeakAlmostParaC hC a b hX x)
    (S.cov_xi_eq_zero_of_isWeakAlmostParaC hC) i

/-- **Theorem 2.3**: On a weak almost para-`C`-manifold, `N^(2)_i = 0`,
`N^(4)_{ij} = 0`, `N^(1) = [f, f]`, and `∇_{ξ_i} ξ_j = 0`; thus `ker f` is tangent to a totally
geodesic foliation with flat leaves `K(ξ_i, ξ_j) = 0`, and `N^(3)_i = 0 ↔ IsKillingField ξ_i`. -/
theorem theorem_2_3 [T2Space M] (hC : S.IsWeakAlmostParaC) :
    let _ := S.contMDiffCovariantDerivative
    (∀ (i : Fin p) ⦃X Y : Π y : M, TangentSpace I y⦄, CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) →
      ∀ x : M, S.N2 i X Y x = 0) ∧
    (∀ (i j : Fin p) ⦃X : Π y : M, TangentSpace I y⦄, CMDiff ∞ (T% X) →
      ∀ x : M, S.N4 i j X x = 0) ∧
    (∀ ⦃X Y : Π y : M, TangentSpace I y⦄, CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) →
      ∀ x : M, S.N1 X Y x = S.nijenhuis X Y x) ∧
    (∀ (i j : Fin p) (x : M), S.cov (S.ξ j) x (S.ξ i x) = 0) ∧
    IsInvolutiveDistribution I S.kerDist ∧
    S.IsTotallyGeodesicDist S.kerDist ∧
    (∀ (i j : Fin p) (x : M), S.metric.sectionalCurvature S.cov x (S.ξ i x) (S.ξ j x) = 0) ∧
    (∀ i : Fin p,
      (∀ ⦃X : Π y : M, TangentSpace I y⦄, CMDiff ∞ (T% X) → ∀ x : M, S.N3 i X x = 0) ↔
        S.metric.IsKillingField S.cov (S.ξ i)) := by
  dsimp only
  let _ := S.contMDiffCovariantDerivative
  have hcov := S.cov_xi_eq_zero_of_isWeakAlmostParaC hC
  have hinv : IsInvolutiveDistribution I S.kerDist :=
    S.isInvolutiveDistribution_kerDist_of_mlieBracket_xi_mem fun i j x ↦ by
      rw [S.mlieBracket_xi_eq_zero_of_isWeakAlmostParaC hC]; exact Submodule.zero_mem _
  have htg : S.IsTotallyGeodesicDist S.kerDist :=
    S.isTotallyGeodesicDist_kerDist_of_cov_xi_add_eq_zero fun i j x ↦ by
      rw [hcov i j x, hcov j i x, add_zero]
  exact ⟨fun i _ _ hX hY x ↦ S.N2_eq_zero_of_isWeakAlmostParaC hC i hX hY x,
    fun i j _ hX x ↦ S.N4_eq_zero_of_isWeakAlmostParaC hC i j hX x,
    fun _ _ hX hY x ↦ S.N1_eq_nijenhuis_of_isWeakAlmostParaC hC hX hY x,
    hcov, hinv, htg, S.sectionalCurvature_xi_eq_zero hcov,
    fun i ↦ S.N3_eq_zero_iff_isKillingField_of_isWeakAlmostParaC hC i⟩

end Theorem23

end MetricWeakParaF

end Papers.arxiv_2306_03062
