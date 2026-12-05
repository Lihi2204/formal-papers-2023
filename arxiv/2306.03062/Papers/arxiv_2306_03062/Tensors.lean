module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Vladimir Rovenski, "Geometry of a weak para-$f$-structure", arXiv:2306.03062 (v1),
   https://arxiv.org/abs/2306.03062. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Geometry.PseudoRiemannian.Curvature
public import Papers.arxiv_2306_03062.PointwiseAlgebra
public import TauCeti.Geometry.Manifold.DifferentialForm.ExtDeriv
public import TauCeti.Geometry.Manifold.DifferentialForm.Smooth
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Existence

import TauCeti.Geometry.Manifold.DifferentialForm.Regularity
import TauCeti.Geometry.Manifold.DifferentialForm.VectorField
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Hom
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.LinearAlgebra.BilinearMap.Multilinear
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# Metric Weak Para-`f`-Structures: Forms, Tensors, and Structural Classes

Levi-Civita connection, covariant derivatives of `f` and `Q̃`, fundamental `2`-form `Φ`,
bundled `SmoothForm` instances `etaForm`/`PhiForm`, exterior derivatives `dEta`/`dPhi`,
Nijenhuis torsion `[f, f]`, structure tensors `N^(1)`–`N^(5)` (including both the repaired
`N5` and uncorrected `N5Paper`), Section 3 operators `h_i`/`h_i^*`, and structural classes
(Definition 1.1 and foliation predicates) for Vladimir Rovenski, *Geometry of a weak
para-`f`-structure* (`arXiv:2306.03062`).

## Main declarations

- `lieDerivEnd`: Lie derivative `(𝓛_Z T)(X) = [Z, T X] - T [Z, X]` of an endomorphism field.
- `MetricWeakParaF.Phi`, `MetricWeakParaF.dEta`, `MetricWeakParaF.dPhi`,
  `MetricWeakParaF.nijenhuis`, `MetricWeakParaF.N1`, `MetricWeakParaF.N2`, `MetricWeakParaF.N3`,
  `MetricWeakParaF.N4`, `MetricWeakParaF.N5`, `MetricWeakParaF.N5Paper`,
  `MetricWeakParaF.hOp`: fundamental `2`-form, exterior derivatives, and torsion/Lie tensors.
- `MetricWeakParaF.IsNormal`, `MetricWeakParaF.IsWeakParaK`, `MetricWeakParaF.IsWeakAlmostParaS`,
  `MetricWeakParaF.IsWeakParaS`, `MetricWeakParaF.IsWeakAlmostParaC`,
  `MetricWeakParaF.IsWeakParaC`, `MetricWeakParaF.IsParaS`: structural classes (Definition 1.1).
- `MetricWeakParaF.cov`, `MetricWeakParaF.covDerivF`, `MetricWeakParaF.covDerivFTensor`,
  `MetricWeakParaF.covDerivQtilde`, `MetricWeakParaF.etaForm`, `MetricWeakParaF.PhiForm`,
  `MetricWeakParaF.mextDeriv_etaForm_eq_two_mul_dEta`,
  `MetricWeakParaF.mextDeriv_PhiForm_eq_three_mul_dPhi`, `MetricWeakParaF.hOpTensor`,
  `MetricWeakParaF.hOpStar`, `MetricWeakParaF.IsParallelF`,
  `MetricWeakParaF.IsTotallyGeodesicDist`, `MetricWeakParaF.IsRiemannianFoliation`:
  Levi-Civita connection, smooth forms, Section 3 conjugate operators, and foliation predicates.

## Source correspondence

- `main.tex` (`arXiv:2306.03062`), Section 1:
  Definition 1.1, eqs. `\eqref{2.6X}`, `\eqref{2.5}`, `\eqref{3.3A}`,
  `\eqref{3.3B}`–`\eqref{2.9X}`; Section 2: totally geodesic and Riemannian
  distributions, `\eqref{3.3}`, `\eqref{3.9A}`, and `N^(5)`; Section 3:
  `h_i` and `h_i^*`.
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold TauCeti TauCeti.Manifold VectorField
open scoped ContDiff Manifold Topology

noncomputable section

namespace Papers.arxiv_2306_03062

/-! ### 1. Lie Derivative of Endomorphism Fields -/

section LieEnd

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Lie derivative of an endomorphism field `T` along `Z`:
`(𝓛_Z T)(X) = [Z, T X] - T [Z, X]` (`\eqref{3.3B}`). -/
def lieDerivEnd (T : Π y : M, TangentSpace I y →ₗ[ℝ] TangentSpace I y)
    (Z X : Π y : M, TangentSpace I y) (x : M) : TangentSpace I x :=
  mlieBracket I Z (fun y ↦ T y (X y)) x - T x (mlieBracket I Z X x)

/-- Unfolding lemma for `lieDerivEnd`. -/
theorem lieDerivEnd_def (T : Π y : M, TangentSpace I y →ₗ[ℝ] TangentSpace I y)
    (Z X : Π y : M, TangentSpace I y) (x : M) :
    lieDerivEnd I T Z X x =
      mlieBracket I Z (fun y ↦ T y (X y)) x - T x (mlieBracket I Z X x) := by rfl

end LieEnd

namespace MetricWeakParaF

/-! ### 2. Fundamental `2`-Form, Exterior Derivatives, Torsion Tensors, and Structural Classes -/

section GeneralTensors

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {p : ℕ} (S : MetricWeakParaF I M p)

/-- The fundamental `2`-form `Φ(u, v) = g(u, f v)` (`main.tex:291`). -/
def Phi (x : M) (u v : TangentSpace I x) : ℝ := S.metric x u (S.f x v)

/-- Unfolding lemma for `Phi`. -/
theorem Phi_def (x : M) (u v : TangentSpace I x) : S.Phi x u v = S.metric x u (S.f x v) := by
  rfl

/-- `Φ(u, ξ_i) = 0`. -/
@[simp, grind =] theorem Phi_ξ_right (x : M) (u : TangentSpace I x) (i : Fin p) :
    S.Phi x u (S.ξ i x) = 0 := by
  rw [Phi_def, S.f_ξ, map_zero]

/-- Exterior derivative `dη^i(X, Y) = (1/2) (X(η^i Y) - Y(η^i X) - η^i([X, Y]))`
(Kobayashi–Nomizu convention, `\eqref{3.3A}`). -/
def dEta (i : Fin p) (X Y : Π y : M, TangentSpace I y) (x : M) : ℝ :=
  (1 / 2 : ℝ) * (mvfderiv I (fun y ↦ S.η i y (Y y)) x (X x) -
    mvfderiv I (fun y ↦ S.η i y (X y)) x (Y x) - S.η i x (mlieBracket I X Y x))

/-- Unfolding lemma for `dEta`. -/
theorem dEta_def (i : Fin p) (X Y : Π y : M, TangentSpace I y) (x : M) :
    S.dEta i X Y x = (1 / 2 : ℝ) * (mvfderiv I (fun y ↦ S.η i y (Y y)) x (X x) -
      mvfderiv I (fun y ↦ S.η i y (X y)) x (Y x) - S.η i x (mlieBracket I X Y x)) := by rfl

/-- Exterior derivative `dΦ(X, Y, Z)` (Kobayashi–Nomizu convention, `\eqref{3.3}`):
`3 dΦ(X, Y, Z) = X Φ(Y, Z) + Y Φ(Z, X) + Z Φ(X, Y) - Φ([X, Y], Z) - Φ([Z, X], Y) - Φ([Y, Z], X)`. -/
def dPhi (X Y Z : Π y : M, TangentSpace I y) (x : M) : ℝ :=
  (1 / 3 : ℝ) * (mvfderiv I (fun y ↦ S.Phi y (Y y) (Z y)) x (X x) +
    mvfderiv I (fun y ↦ S.Phi y (Z y) (X y)) x (Y x) +
    mvfderiv I (fun y ↦ S.Phi y (X y) (Y y)) x (Z x) -
    S.Phi x (mlieBracket I X Y x) (Z x) -
    S.Phi x (mlieBracket I Z X x) (Y x) -
    S.Phi x (mlieBracket I Y Z x) (X x))

/-- Unfolding lemma for `dPhi`. -/
theorem dPhi_def (X Y Z : Π y : M, TangentSpace I y) (x : M) :
    S.dPhi X Y Z x =
      (1 / 3 : ℝ) * (mvfderiv I (fun y ↦ S.Phi y (Y y) (Z y)) x (X x) +
        mvfderiv I (fun y ↦ S.Phi y (Z y) (X y)) x (Y x) +
        mvfderiv I (fun y ↦ S.Phi y (X y) (Y y)) x (Z x) -
        S.Phi x (mlieBracket I X Y x) (Z x) -
        S.Phi x (mlieBracket I Z X x) (Y x) -
        S.Phi x (mlieBracket I Y Z x) (X x)) := by rfl

/-- The Nijenhuis torsion `[f, f](X, Y)` (`\eqref{2.5}`). -/
def nijenhuis (X Y : Π y : M, TangentSpace I y) (x : M) : TangentSpace I x :=
  S.f x (S.f x (mlieBracket I X Y x)) +
    mlieBracket I (fun y ↦ S.f y (X y)) (fun y ↦ S.f y (Y y)) x -
    S.f x (mlieBracket I (fun y ↦ S.f y (X y)) Y x) -
    S.f x (mlieBracket I X (fun y ↦ S.f y (Y y)) x)

/-- Unfolding lemma for `nijenhuis`. -/
theorem nijenhuis_def (X Y : Π y : M, TangentSpace I y) (x : M) :
    S.nijenhuis X Y x =
      S.f x (S.f x (mlieBracket I X Y x)) +
        mlieBracket I (fun y ↦ S.f y (X y)) (fun y ↦ S.f y (Y y)) x -
        S.f x (mlieBracket I (fun y ↦ S.f y (X y)) Y x) -
        S.f x (mlieBracket I X (fun y ↦ S.f y (Y y)) x) := by rfl

/-- The normality tensor `N^(1)(X, Y) = [f, f](X, Y) - 2 ∑ i, dη^i(X, Y) • ξ_i` (`\eqref{2.6X}`). -/
def N1 (X Y : Π y : M, TangentSpace I y) (x : M) : TangentSpace I x :=
  S.nijenhuis X Y x - ∑ i : Fin p, (2 * S.dEta i X Y x) • S.ξ i x

/-- Unfolding lemma for `N1`. -/
theorem N1_def (X Y : Π y : M, TangentSpace I y) (x : M) :
    S.N1 X Y x = S.nijenhuis X Y x - ∑ i : Fin p, (2 * S.dEta i X Y x) • S.ξ i x := by rfl

/-- Lie derivative `(𝓛_Z η^j)(X) = Z(η^j(X)) - η^j([Z, X])` (`\eqref{3.3C}`). -/
def lieDerivEta (j : Fin p) (Z X : Π y : M, TangentSpace I y) (x : M) : ℝ :=
  mvfderiv I (fun y ↦ S.η j y (X y)) x (Z x) - S.η j x (mlieBracket I Z X x)

/-- Unfolding lemma for `lieDerivEta`. -/
theorem lieDerivEta_def (j : Fin p) (Z X : Π y : M, TangentSpace I y) (x : M) :
    S.lieDerivEta j Z X x =
      mvfderiv I (fun y ↦ S.η j y (X y)) x (Z x) - S.η j x (mlieBracket I Z X x) := by rfl

/-- Lie derivative `(𝓛_Z Φ)(X, Y) = Z(Φ(X, Y)) - Φ([Z, X], Y) - Φ(X, [Z, Y])`. -/
def lieDerivPhi (Z X Y : Π y : M, TangentSpace I y) (x : M) : ℝ :=
  mvfderiv I (fun y ↦ S.Phi y (X y) (Y y)) x (Z x) -
    S.Phi x (mlieBracket I Z X x) (Y x) - S.Phi x (X x) (mlieBracket I Z Y x)

/-- Unfolding lemma for `lieDerivPhi`. -/
theorem lieDerivPhi_def (Z X Y : Π y : M, TangentSpace I y) (x : M) :
    S.lieDerivPhi Z X Y x =
      mvfderiv I (fun y ↦ S.Phi y (X y) (Y y)) x (Z x) -
        S.Phi x (mlieBracket I Z X x) (Y x) - S.Phi x (X x) (mlieBracket I Z Y x) := by rfl

/-- The tensor `N^(2)_i(X, Y) = (𝓛_{f X} η^i) Y - (𝓛_{f Y} η^i) X` (`\eqref{2.7X}`). -/
def N2 (i : Fin p) (X Y : Π y : M, TangentSpace I y) (x : M) : ℝ :=
  S.lieDerivEta i (fun y ↦ S.f y (X y)) Y x - S.lieDerivEta i (fun y ↦ S.f y (Y y)) X x

/-- Unfolding lemma for `N2`. -/
theorem N2_def (i : Fin p) (X Y : Π y : M, TangentSpace I y) (x : M) :
    S.N2 i X Y x =
      S.lieDerivEta i (fun y ↦ S.f y (X y)) Y x -
        S.lieDerivEta i (fun y ↦ S.f y (Y y)) X x := by rfl

/-- The tensor `N^(3)_i(X) = (𝓛_{ξ_i} f) X` (`\eqref{2.8X}`). -/
def N3 (i : Fin p) (X : Π y : M, TangentSpace I y) (x : M) : TangentSpace I x :=
  lieDerivEnd I S.f (S.ξ i) X x

/-- Unfolding lemma for `N3`. -/
theorem N3_def (i : Fin p) (X : Π y : M, TangentSpace I y) (x : M) :
    S.N3 i X x = mlieBracket I (S.ξ i) (fun y ↦ S.f y (X y)) x -
      S.f x (mlieBracket I (S.ξ i) X x) := by rfl

/-- The tensor `N^(4)_{ij}(X) = (𝓛_{ξ_i} η^j) X` (`\eqref{2.9X}`). -/
def N4 (i j : Fin p) (X : Π y : M, TangentSpace I y) (x : M) : ℝ :=
  S.lieDerivEta j (S.ξ i) X x

/-- Unfolding lemma for `N4`. -/
theorem N4_def (i j : Fin p) (X : Π y : M, TangentSpace I y) (x : M) :
    S.N4 i j X x =
      mvfderiv I (fun y ↦ S.η j y (X y)) x (S.ξ i x) -
        S.η j x (mlieBracket I (S.ξ i) X x) := by rfl

/-- Equivalence `N^(4)_{ij}(X) = 2 dη^j(ξ_i, X)` (`\eqref{2.9X}`). -/
theorem N4_eq_two_dEta (i j : Fin p) (X : Π y : M, TangentSpace I y) (x : M) :
    S.N4 i j X x = 2 * S.dEta j (S.ξ i) X x := by
  have hconst : (fun y ↦ S.η j y (S.ξ i y)) = fun _ ↦ (if j = i then (1 : ℝ) else 0) :=
    funext fun y ↦ S.η_apply_ξ y j i
  simp only [N4_def, dEta_def, hconst, mvfderiv_const, zero_apply]
  ring

/-- The uncorrected expression from Proposition 2.2 (`main.tex:616-617`), recorded for
`README.md` (`## Formalization Notes`) and `Counterexamples.lean`. -/
def N5Paper (X Y Z : Π y : M, TangentSpace I y) (x : M) : ℝ :=
  mvfderiv I (fun y ↦ S.metric y (X y) (S.Qtilde y (Y y))) x (S.f x (Z x)) -
    mvfderiv I (fun y ↦ S.metric y (X y) (S.Qtilde y (Z y))) x (S.f x (Y x)) +
    S.metric x (mlieBracket I X (fun y ↦ S.f y (Z y)) x) (S.Qtilde x (Y x)) -
    S.metric x (mlieBracket I X (fun y ↦ S.f y (Y y)) x) (S.Qtilde x (Z x)) +
    S.metric x (mlieBracket I Y (fun y ↦ S.f y (Z y)) x -
      mlieBracket I Z (fun y ↦ S.f y (Y y)) x - S.f x (mlieBracket I Y Z x)) (S.Qtilde x (X x))

/-- Unfolding lemma for `N5Paper`. -/
theorem N5Paper_def (X Y Z : Π y : M, TangentSpace I y) (x : M) :
    S.N5Paper X Y Z x =
      mvfderiv I (fun y ↦ S.metric y (X y) (S.Qtilde y (Y y))) x (S.f x (Z x)) -
        mvfderiv I (fun y ↦ S.metric y (X y) (S.Qtilde y (Z y))) x (S.f x (Y x)) +
        S.metric x (mlieBracket I X (fun y ↦ S.f y (Z y)) x) (S.Qtilde x (Y x)) -
        S.metric x (mlieBracket I X (fun y ↦ S.f y (Y y)) x) (S.Qtilde x (Z x)) +
        S.metric x (mlieBracket I Y (fun y ↦ S.f y (Z y)) x -
          mlieBracket I Z (fun y ↦ S.f y (Y y)) x - S.f x (mlieBracket I Y Z x))
          (S.Qtilde x (X x)) := by rfl

/-- The tensor `N^(5)(X, Y, Z)` (repaired from Proposition 2.2 by restoring the missing
`+ X(g(f Y, Q̃ Z))` term so that `N^(5)` is `C^∞`-tensorial, skew-symmetric in `(Y, Z)`, and
satisfies `\eqref{3.1}`, `\eqref{3.1A}`, `\eqref{E-31}`, `\eqref{3.1K}`, `\eqref{6.1}`). -/
def N5 (X Y Z : Π y : M, TangentSpace I y) (x : M) : ℝ :=
  S.N5Paper X Y Z x + mvfderiv I (fun y ↦ S.metric y (S.f y (Y y)) (S.Qtilde y (Z y))) x (X x)

/-- Unfolding lemma for `N5`. -/
theorem N5_def (X Y Z : Π y : M, TangentSpace I y) (x : M) :
    S.N5 X Y Z x = S.N5Paper X Y Z x +
      mvfderiv I (fun y ↦ S.metric y (S.f y (Y y)) (S.Qtilde y (Z y))) x (X x) := by rfl

/-- The sum `η̄(u) = ∑ i, η^i(u)` (`main.tex:685`). -/
def barEta (x : M) (u : TangentSpace I x) : ℝ := ∑ i : Fin p, S.η i x u

/-- The sum `ξ̄ = ∑ i, ξ_i` (`main.tex:538`). -/
def barXi (x : M) : TangentSpace I x := ∑ i : Fin p, S.ξ i x

/-- Unfolding lemma for `barEta`. -/
theorem barEta_def (x : M) (u : TangentSpace I x) :
    S.barEta x u = ∑ i : Fin p, S.η i x u := by rfl

/-- Unfolding lemma for `barXi`. -/
theorem barXi_def (x : M) : S.barXi x = ∑ i : Fin p, S.ξ i x := by rfl

/-- `η̄(ξ_i) = 1`. -/
@[simp, grind =] theorem barEta_ξ (x : M) (i : Fin p) : S.barEta x (S.ξ i x) = 1 := by
  simp [barEta_def]

/-- The tensor `h_i(X) = (1 / 2) • N^(3)_i(X) = (1 / 2) • (𝓛_{ξ_i} f) X` (Section 3,
`main.tex:724`). -/
def hOp (i : Fin p) (X : Π y : M, TangentSpace I y) (x : M) : TangentSpace I x :=
  (1 / 2 : ℝ) • S.N3 i X x

/-- Unfolding lemma for `hOp`. -/
theorem hOp_def (i : Fin p) (X : Π y : M, TangentSpace I y) (x : M) :
    S.hOp i X x = (1 / 2 : ℝ) • S.N3 i X x := by rfl

/-- Skew-symmetry of `Φ`: `Φ(v, u) = -Φ(u, v)`. -/
theorem Phi_skew (x : M) (u v : TangentSpace I x) : S.Phi x v u = -S.Phi x u v := by
  rw [Phi_def, Phi_def, S.metric.apply_comm, S.metric_f_left]

/-- `Φ(u, u) = 0`. -/
@[simp, grind =] theorem Phi_self (x : M) (u : TangentSpace I x) : S.Phi x u u = 0 := by
  rw [Phi_def, S.metric_f_right, S.metric_f_self, neg_zero]

/-- `Φ(ξ_i, u) = 0`. -/
@[simp, grind =] theorem Phi_ξ_left (x : M) (i : Fin p) (u : TangentSpace I x) :
    S.Phi x (S.ξ i x) u = 0 := by
  rw [Phi_def, S.metric_ξ_apply, S.η_f]

/-- `η̄(f u) = 0`. -/
@[simp, grind =] theorem barEta_f (x : M) (u : TangentSpace I x) : S.barEta x (S.f x u) = 0 := by
  simp [barEta_def]

/-- Equivalence `N^(2)_i(X, Y) = 2 dη^i(f X, Y) - 2 dη^i(f Y, X)` (`\eqref{2.7X}`). -/
theorem N2_eq_two_dEta (i : Fin p) (X Y : Π y : M, TangentSpace I y) (x : M) :
    S.N2 i X Y x = 2 * S.dEta i (fun y ↦ S.f y (X y)) Y x -
      2 * S.dEta i (fun y ↦ S.f y (Y y)) X x := by
  have hzero (W : Π y : M, TangentSpace I y) :
      (fun y ↦ S.η i y (S.f y (W y))) = fun _ ↦ (0 : ℝ) := funext fun y ↦ S.η_f y i (W y)
  simp only [N2_def, lieDerivEta_def, dEta_def, hzero, mvfderiv_const, zero_apply]
  ring

end GeneralTensors

section StructuralClasses

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {p : ℕ}

/-- Normality: `N^(1)(X, Y) = 0` for all smooth vector fields `X, Y` (`\eqref{2.6X}`). -/
def IsNormal (S : MetricWeakParaF I M p) : Prop :=
  ∀ ⦃X Y : Π y : M, TangentSpace I y⦄, CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) →
    ∀ x : M, S.N1 X Y x = 0

/-- Unfolding lemma for `IsNormal`. -/
theorem isNormal_def (S : MetricWeakParaF I M p) :
    S.IsNormal ↔ ∀ ⦃X Y : Π y : M, TangentSpace I y⦄,
      CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → ∀ x : M, S.N1 X Y x = 0 := by rfl

/-- Closedness of the fundamental `2`-form `Φ`: `dΦ = 0`. -/
def IsClosedPhi (S : MetricWeakParaF I M p) : Prop :=
  ∀ ⦃X Y Z : Π y : M, TangentSpace I y⦄,
    CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → CMDiff ∞ (T% Z) → ∀ x : M, S.dPhi X Y Z x = 0

/-- Unfolding lemma for `IsClosedPhi`. -/
theorem isClosedPhi_def (S : MetricWeakParaF I M p) :
    S.IsClosedPhi ↔ ∀ ⦃X Y Z : Π y : M, TangentSpace I y⦄,
      CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → CMDiff ∞ (T% Z) → ∀ x : M, S.dPhi X Y Z x = 0 := by rfl

/-- Closedness of all `η^i`: `dη^i = 0` for all `i`. -/
def IsClosedEta (S : MetricWeakParaF I M p) : Prop :=
  ∀ (i : Fin p) ⦃X Y : Π y : M, TangentSpace I y⦄,
    CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → ∀ x : M, S.dEta i X Y x = 0

/-- Unfolding lemma for `IsClosedEta`. -/
theorem isClosedEta_def (S : MetricWeakParaF I M p) :
    S.IsClosedEta ↔ ∀ (i : Fin p) ⦃X Y : Π y : M, TangentSpace I y⦄,
      CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → ∀ x : M, S.dEta i X Y x = 0 := by rfl

/-- Definition 1.1: a **weak para-`K`-structure** is normal with `dΦ = 0`. -/
def IsWeakParaK (S : MetricWeakParaF I M p) : Prop := S.IsNormal ∧ S.IsClosedPhi

/-- Characterization of `IsWeakParaK`. -/
@[simp, grind =] theorem isWeakParaK_iff (S : MetricWeakParaF I M p) :
    S.IsWeakParaK ↔ S.IsNormal ∧ S.IsClosedPhi := by rfl

/-- Definition 1.1(i): a **weak almost para-`S`-structure** satisfies `dη^i = Φ` for all `i`
(`\eqref{2.3}`). -/
def IsWeakAlmostParaS (S : MetricWeakParaF I M p) : Prop :=
  ∀ (i : Fin p) ⦃X Y : Π y : M, TangentSpace I y⦄,
    CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → ∀ x : M, S.dEta i X Y x = S.Phi x (X x) (Y x)

/-- Unfolding lemma for `IsWeakAlmostParaS`. -/
theorem isWeakAlmostParaS_def (S : MetricWeakParaF I M p) :
    S.IsWeakAlmostParaS ↔
      ∀ (i : Fin p) ⦃X Y : Π y : M, TangentSpace I y⦄,
        CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → ∀ x : M, S.dEta i X Y x = S.Phi x (X x) (Y x) := by
  rfl

/-- Definition 1.1: a **weak para-`S`-structure** is a weak para-`K`-structure satisfying
`dη^i = Φ` for all `i`. -/
def IsWeakParaS (S : MetricWeakParaF I M p) : Prop := S.IsWeakParaK ∧ S.IsWeakAlmostParaS

/-- Characterization of `IsWeakParaS`. -/
@[simp, grind =] theorem isWeakParaS_iff (S : MetricWeakParaF I M p) :
    S.IsWeakParaS ↔ S.IsWeakParaK ∧ S.IsWeakAlmostParaS := by
  rfl

/-- Definition 1.1(ii): a **weak almost para-`C`-structure** has `dΦ = 0` and `dη^i = 0`. -/
def IsWeakAlmostParaC (S : MetricWeakParaF I M p) : Prop := S.IsClosedPhi ∧ S.IsClosedEta

/-- Characterization of `IsWeakAlmostParaC`. -/
@[simp, grind =] theorem isWeakAlmostParaC_iff (S : MetricWeakParaF I M p) :
    S.IsWeakAlmostParaC ↔ S.IsClosedPhi ∧ S.IsClosedEta := by rfl

/-- Definition 1.1: a **weak para-`C`-structure** is a weak para-`K`-structure with `dη^i = 0`
for all `i` (equivalently, a normal weak almost para-`C`-structure). -/
def IsWeakParaC (S : MetricWeakParaF I M p) : Prop := S.IsWeakParaK ∧ S.IsClosedEta

/-- Characterization of `IsWeakParaC` as a normal weak almost para-`C`-structure. -/
@[simp, grind =] theorem isWeakParaC_iff (S : MetricWeakParaF I M p) :
    S.IsWeakParaC ↔ S.IsNormal ∧ S.IsWeakAlmostParaC := by
  simp [IsWeakParaC, IsWeakParaK, IsWeakAlmostParaC, and_assoc]

/-- A classical **para-`S`-structure** is a weak para-`S`-structure with `Q = id` (`Q̃ = 0`). -/
def IsParaS (S : MetricWeakParaF I M p) : Prop :=
  S.IsWeakParaS ∧ ∀ (x : M) (u : TangentSpace I x), S.Q x u = u

/-- Characterization of `IsParaS`. -/
@[simp, grind =] theorem isParaS_iff (S : MetricWeakParaF I M p) :
    S.IsParaS ↔ S.IsWeakParaS ∧ ∀ (x : M) (u : TangentSpace I x), S.Q x u = u := by rfl

end StructuralClasses

/-! ### 3. Finite-Dimensional Levi-Civita Connection, Smooth Forms, and Foliation Predicates -/

section FiniteDimTensors

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {p : ℕ} (S : MetricWeakParaF I M p)

/-- The Levi-Civita connection `∇` of the pseudo-Riemannian metric `S.metric`. -/
def cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x) :=
  S.metric.leviCivitaConnection

/-- Unfolding lemma for `cov`. -/
theorem cov_def : S.cov = S.metric.leviCivitaConnection := by rfl

/-- `S.cov` is the Levi-Civita connection of `S.metric`. -/
theorem isLeviCivitaConnection : S.metric.IsLeviCivitaConnection S.cov :=
  S.metric.isLeviCivitaConnection_leviCivitaConnection

/-- `S.cov` is metric-compatible with `S.metric`. -/
theorem isMetricCompatible : S.metric.IsMetricCompatible S.cov :=
  S.isLeviCivitaConnection.isMetricCompatible

/-- Smoothness of the Levi-Civita connection `S.cov`. -/
theorem contMDiffCovariantDerivative : ContMDiffCovariantDerivative S.cov ∞ :=
  S.isLeviCivitaConnection.contMDiffCovariantDerivative le_rfl

/-- Covariant derivative `(∇_X f)(Y) = ∇_X (f Y) - f (∇_X Y)` evaluated at `x`. -/
def covDerivF (X Y : Π y : M, TangentSpace I y) (x : M) : TangentSpace I x :=
  S.cov (fun y ↦ S.f y (Y y)) x (X x) - S.f x (S.cov Y x (X x))

/-- Unfolding lemma for `covDerivF`. -/
theorem covDerivF_def (X Y : Π y : M, TangentSpace I y) (x : M) :
    S.covDerivF X Y x =
      S.cov (fun y ↦ S.f y (Y y)) x (X x) - S.f x (S.cov Y x (X x)) := by rfl

/-- Pointwise bilinear tensor `(∇_u f)(v)` realized via `CovariantDerivative.hom`. -/
def covDerivFTensor (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
  (S.cov.hom S.cov S.fCLM x).toLinearMap₁₂

/-- For differentiable `Y`, `S.covDerivF X Y x = S.covDerivFTensor x (X x) (Y x)`. -/
theorem covDerivF_eq_tensor {X Y : Π y : M, TangentSpace I y} {x : M}
    (hY : MDiffAt (T% Y) x) :
    S.covDerivF X Y x = S.covDerivFTensor x (X x) (Y x) := by
  have h := (S.cov.hom_apply S.cov (S.mdifferentiableAt_f x) hY (X x)).symm
  rw [covDerivF_def]
  have hf1 : (fun y ↦ S.f y (Y y)) = fun y ↦ S.fCLM y (Y y) := funext fun y ↦ S.f_apply y (Y y)
  rw [hf1, S.f_apply]
  exact h

/-- Covariant derivative `(∇_X Q̃)(Y) = ∇_X (Q̃ Y) - Q̃ (∇_X Y)` evaluated at `x`. -/
def covDerivQtilde (X Y : Π y : M, TangentSpace I y) (x : M) : TangentSpace I x :=
  S.cov (fun y ↦ S.Qtilde y (Y y)) x (X x) - S.Qtilde x (S.cov Y x (X x))

/-- Unfolding lemma for `covDerivQtilde`. -/
theorem covDerivQtilde_def (X Y : Π y : M, TangentSpace I y) (x : M) :
    S.covDerivQtilde X Y x =
      S.cov (fun y ↦ S.Qtilde y (Y y)) x (X x) - S.Qtilde x (S.cov Y x (X x)) := by rfl

/-- The characteristic `1`-form `η^i` bundled as a `TauCeti.SmoothForm I M ℝ 1`. -/
def etaForm (i : Fin p) : SmoothForm I M ℝ 1 :=
  ⟨fun x ↦ ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) ℝ (0 : Fin 1)
      (S.metric x (S.ξ i x)),
    by
      refine (isSmoothForm_iff_forall_contMDiffAt_trivializationAt_apply.mpr
        fun x v ↦ ?_).mem_smoothBundleForms
      have hext : CMDiffAt ∞ (T% (fun y ↦
          (trivializationAt E (TangentSpace I) x).symm y (v 0) :
          Π y : M, TangentSpace I y)) x := by
        have h := FiberBundle.contMDiffAt_extend (I := I) (k := ∞) (V := TangentSpace I) (x := x)
          E (v 0)
        rwa [TauCeti.Manifold.extend_eq_trivializationAt_symm (I := I) (x := x) (v 0)] at h
      have hmet := (S.metric.contMDiff x).clm_bundle_apply₂ (S.contMDiff_ξ i x) hext
      have hsc : ContMDiffAt I 𝓘(ℝ, ℝ) ∞
          (fun y ↦ S.metric y (S.ξ i y)
            ((trivializationAt E (TangentSpace I) x).symm y (v 0))) x := by
        simpa using (contMDiffAt_totalSpace_iff.mp hmet).2
      refine hsc.congr_of_eventuallyEq ?_
      filter_upwards [(trivializationAt E (TangentSpace I) x).open_baseSet.mem_nhds
        (FiberBundle.mem_baseSet_trivializationAt' x)] with y hy
      change S.metric y (S.ξ i y) ((trivializationAt E (TangentSpace I) x).symmL ℝ y (v 0)) = _
      rw [(trivializationAt E (TangentSpace I) x).symmL_apply (R := ℝ) hy]⟩

/-- Evaluation of `S.etaForm i` on a `1`-tuple of tangent vectors. -/
@[simp, grind =] theorem etaForm_apply (i : Fin p) (x : M) (v : Fin 1 → TangentSpace I x) :
    (S.etaForm i).1 x v = S.η i x (v 0) := by
  change S.metric x (S.ξ i x) (v 0) = S.η i x (v 0)
  exact S.metric_ξ_apply x i (v 0)

/-- Pointwise bilinear form `Φ_x : BilinForm ℝ (TangentSpace I x)`. -/
private def phiBilin (x : M) : LinearMap.BilinForm ℝ (TangentSpace I x) :=
  (S.metric x).toBilinForm.compRight (S.f x)

omit [FiniteDimensional ℝ E] in
private theorem isAlt_phiBilin (x : M) : (S.phiBilin x).IsAlt :=
  fun u ↦ S.Phi_self x u

/-- Pointwise alternating `2`-form `Φ_x : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ`. -/
private def phiAt (x : M) : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ :=
  let _ : FiniteDimensional ℝ (TangentSpace I x) := ‹FiniteDimensional ℝ E›
  AlternatingMap.toContinuousAlternatingMap (S.isAlt_phiBilin x).toAlternatingMap

private theorem phiAt_apply (x : M) (v : Fin 2 → TangentSpace I x) :
    S.phiAt x v = S.Phi x (v 0) (v 1) := by
  have : FiniteDimensional ℝ (TangentSpace I x) := ‹FiniteDimensional ℝ E›
  have h1 := congrFun (AlternatingMap.coe_toContinuousAlternatingMap
    (S.isAlt_phiBilin x).toAlternatingMap) v
  exact h1.trans ((S.isAlt_phiBilin x).toAlternatingMap_apply v)

/-- The fundamental `2`-form `Φ` bundled as a `TauCeti.SmoothForm I M ℝ 2`. -/
def PhiForm : SmoothForm I M ℝ 2 :=
  ⟨S.phiAt,
    by
      refine (isSmoothForm_iff_forall_contMDiffAt_trivializationAt_apply.mpr
        fun x v ↦ ?_).mem_smoothBundleForms
      have hext (k : Fin 2) : CMDiffAt ∞ (T% (fun y ↦
          (trivializationAt E (TangentSpace I) x).symm y (v k) :
          Π y : M, TangentSpace I y)) x := by
        have h := FiberBundle.contMDiffAt_extend (I := I) (k := ∞) (V := TangentSpace I) (x := x)
          E (v k)
        rwa [TauCeti.Manifold.extend_eq_trivializationAt_symm (I := I) (x := x) (v k)] at h
      have hf1 : CMDiffAt ∞ (T% (fun y ↦
          S.fCLM y ((trivializationAt E (TangentSpace I) x).symm y (v 1)))) x :=
        (S.contMDiff_f x).clm_bundle_apply (hext 1)
      have hmet := (S.metric.contMDiff x).clm_bundle_apply₂ (hext 0) hf1
      have hsc : ContMDiffAt I 𝓘(ℝ, ℝ) ∞
          (fun y ↦ S.metric y ((trivializationAt E (TangentSpace I) x).symm y (v 0))
            (S.fCLM y ((trivializationAt E (TangentSpace I) x).symm y (v 1)))) x := by
        simpa using (contMDiffAt_totalSpace_iff.mp hmet).2
      refine hsc.congr_of_eventuallyEq ?_
      filter_upwards [(trivializationAt E (TangentSpace I) x).open_baseSet.mem_nhds
        (FiberBundle.mem_baseSet_trivializationAt' x)] with y hy
      rw [S.phiAt_apply, Phi_def, S.f_apply]
      change S.metric y ((trivializationAt E (TangentSpace I) x).symmL ℝ y (v 0))
          (S.fCLM y ((trivializationAt E (TangentSpace I) x).symmL ℝ y (v 1))) = _
      rw [(trivializationAt E (TangentSpace I) x).symmL_apply (R := ℝ) hy,
        (trivializationAt E (TangentSpace I) x).symmL_apply (R := ℝ) hy]⟩

/-- Evaluation of `S.PhiForm` on a pair of tangent vectors: `S.PhiForm.1 x ![u, v] = Φ_x(u, v)`. -/
@[simp, grind =] theorem PhiForm_apply (x : M) (u v : TangentSpace I x) :
    S.PhiForm.1 x ![u, v] = S.Phi x u v :=
  S.phiAt_apply x ![u, v]

/-- Agreement between `2 dη^i(X, Y)` and `TauCeti.mextDeriv (S.etaForm i).1 x ![X x, Y x]`. -/
theorem mextDeriv_etaForm_eq_two_mul_dEta (i : Fin p)
    {X Y : Π y : M, TangentSpace I y} {x : M}
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) :
    mextDeriv (S.etaForm i).1 x ![X x, Y x] = 2 * S.dEta i X Y x := by
  have : IsManifold I (minSmoothness ℝ 2) M := .of_le (n := ∞) (by simp)
  rw [SmoothForm.mextDeriv_apply_one hX hY]
  simp only [S.etaForm_apply, Matrix.cons_val_zero, dEta_def]; ring

/-- Agreement between `3 dΦ(X, Y, Z)` and `TauCeti.mextDeriv S.PhiForm.1 x ![X x, Y x, Z x]`. -/
theorem mextDeriv_PhiForm_eq_three_mul_dPhi
    {X Y Z : Π y : M, TangentSpace I y} {x : M}
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) (hZ : MDiffAt (T% Z) x) :
    mextDeriv S.PhiForm.1 x ![X x, Y x, Z x] = 3 * S.dPhi X Y Z x := by
  have : IsManifold I (minSmoothness ℝ 2) M := .of_le (n := ∞) (by simp)
  rw [SmoothForm.mextDeriv_apply_two hX hY hZ]
  simp only [S.PhiForm_apply, dPhi_def]
  have h1 : (fun y ↦ S.Phi y (X y) (Z y)) = -(fun y ↦ S.Phi y (Z y) (X y)) :=
    funext fun y ↦ S.Phi_skew y (Z y) (X y)
  have h2 : mvfderiv I (fun y ↦ S.Phi y (X y) (Z y)) x (Y x) =
      -mvfderiv I (fun y ↦ S.Phi y (Z y) (X y)) x (Y x) := by
    rw [h1, mvfderiv_neg, neg_apply]
  have h3 : S.Phi x (mlieBracket I X Z x) (Y x) = -S.Phi x (mlieBracket I Z X x) (Y x) := by
    rw [mlieBracket_swap_apply, Phi_def, map_neg, neg_apply, ← Phi_def]
  rw [h2, h3]; ring

/-- Pointwise `(1, 1)`-tensor `h_i` at `x : M`, defined via the covariant formula
`2 h_i(u) = (∇_{ξ_i} f)(u) - ∇_{f u} ξ_i + f(∇_u ξ_i)` (`\eqref{4.2}`). -/
def hOpTensor (i : Fin p) (x : M) : TangentSpace I x →ₗ[ℝ] TangentSpace I x where
  toFun u := (1 / 2 : ℝ) • (S.covDerivFTensor x (S.ξ i x) u -
    S.cov (S.ξ i) x (S.f x u) + S.f x (S.cov (S.ξ i) x u))
  map_add' u v := by simp only [map_add, smul_add]; module
  map_smul' c u := by simp only [map_smul, RingHom.id_apply]; module

/-- Evaluation of `hOpTensor`. -/
theorem hOpTensor_apply (i : Fin p) (x : M) (u : TangentSpace I x) :
    S.hOpTensor i x u = (1 / 2 : ℝ) • (S.covDerivFTensor x (S.ξ i x) u -
      S.cov (S.ξ i) x (S.f x u) + S.f x (S.cov (S.ξ i) x u)) := by rfl

/-- The `g`-adjoint (conjugate) tensor `h_i^*` at `x : M`, characterized by
`g(h_i^* u, v) = g(u, h_i v)` (Proposition 3.1). -/
def hOpStar (i : Fin p) (x : M) : TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
  (S.metric x).toBilinForm.metricOp (S.metric.nondegenerate x)
    ((S.metric x).toBilinForm.compRight (S.hOpTensor i x))

/-- Defining adjointness property of `h_i^*`: `g(h_i^* u, v) = g(u, h_i v)`. -/
theorem metric_hOpStar_left (i : Fin p) (x : M) (u v : TangentSpace I x) :
    S.metric x (S.hOpStar i x u) v = S.metric x u (S.hOpTensor i x v) := by
  change (S.metric x).toBilinForm (S.hOpStar i x u) v =
    (S.metric x).toBilinForm.compRight (S.hOpTensor i x) u v
  exact LinearMap.BilinForm.apply_metricOp_apply (S.metric x).toBilinForm
    (S.metric.nondegenerate x) _ u v

/-- Adjointness in the right slot: `g(u, h_i^* v) = g(h_i u, v)`. -/
theorem metric_hOpStar_right (i : Fin p) (x : M) (u v : TangentSpace I x) :
    S.metric x u (S.hOpStar i x v) = S.metric x (S.hOpTensor i x u) v := by
  rw [S.metric.apply_comm, S.metric_hOpStar_left, S.metric.apply_comm]

end FiniteDimTensors

section FiniteDimPredicates

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {p : ℕ}

/-- Parallelism of `f`: `(∇_X f)(Y) = 0` for all smooth vector fields `X, Y`. -/
def IsParallelF (S : MetricWeakParaF I M p) : Prop :=
  ∀ ⦃X Y : Π y : M, TangentSpace I y⦄, CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) →
    ∀ x : M, S.covDerivF X Y x = 0

/-- Unfolding lemma for `IsParallelF`. -/
theorem isParallelF_def (S : MetricWeakParaF I M p) :
    S.IsParallelF ↔ ∀ ⦃X Y : Π y : M, TangentSpace I y⦄,
      CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → ∀ x : M, S.covDerivF X Y x = 0 := by rfl

/-- A distribution `D ⊆ TM` is **totally geodesic** (`main.tex:379-380`) if for all differentiable
sections `X, Y` tangent to `D` on an open set `U`, `∇_X Y + ∇_Y X ∈ D` on `U`. -/
def IsTotallyGeodesicDist (S : MetricWeakParaF I M p)
    (D : Π x : M, Submodule ℝ (TangentSpace I x)) : Prop :=
  ∀ ⦃U : Set M⦄, IsOpen U → ∀ ⦃X Y : Π y : M, TangentSpace I y⦄,
    MDiff[U] (T% X) → MDiff[U] (T% Y) → (∀ x ∈ U, X x ∈ D x) → (∀ x ∈ U, Y x ∈ D x) →
      ∀ x ∈ U, S.cov Y x (X x) + S.cov X x (Y x) ∈ D x

/-- Unfolding lemma for `IsTotallyGeodesicDist`. -/
theorem isTotallyGeodesicDist_def (S : MetricWeakParaF I M p)
    (D : Π x : M, Submodule ℝ (TangentSpace I x)) :
    S.IsTotallyGeodesicDist D ↔
      ∀ ⦃U : Set M⦄, IsOpen U → ∀ ⦃X Y : Π y : M, TangentSpace I y⦄,
        MDiff[U] (T% X) → MDiff[U] (T% Y) → (∀ x ∈ U, X x ∈ D x) → (∀ x ∈ U, Y x ∈ D x) →
          ∀ x ∈ U, S.cov Y x (X x) + S.cov X x (Y x) ∈ D x := by rfl

/-- A foliation (involutive smooth distribution) `ker f` is a **Riemannian foliation**
(`main.tex:385`) if its orthogonal distribution `f(TM) = (ker f)^⊥` is totally geodesic. -/
def IsRiemannianFoliation (S : MetricWeakParaF I M p) : Prop :=
  IsInvolutiveDistribution I S.kerDist ∧ S.IsTotallyGeodesicDist S.imgDist

/-- Characterization of `IsRiemannianFoliation`. -/
@[simp, grind =] theorem isRiemannianFoliation_iff (S : MetricWeakParaF I M p) :
    S.IsRiemannianFoliation ↔
      IsInvolutiveDistribution I S.kerDist ∧ S.IsTotallyGeodesicDist S.imgDist := by rfl

end FiniteDimPredicates

end MetricWeakParaF

end Papers.arxiv_2306_03062
