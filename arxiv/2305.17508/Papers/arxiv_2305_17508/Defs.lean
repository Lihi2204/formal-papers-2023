module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mancho Manev, "Pairs of associated Yamabe
   almost solitons with vertical potential on almost contact complex Riemannian manifolds",
   arXiv:2305.17508 (v1), https://arxiv.org/abs/2305.17508, DOI:
   https://doi.org/10.3390/math11132870. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Contact.BMetricGMG
public import PaperLib.Geometry.Contact.SasakiLikeAssociated
public import PaperLib.Geometry.PseudoRiemannian.Soliton

import all PaperLib.Geometry.Contact.BMetric
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Definitions and Core API for Pairs of Associated Yamabe Almost Solitons

Core definitions and foundational identities for Yamabe almost solitons, vertical potentials,
special classes of torse-forming vector fields, associated fundamental tensors, the closed-Lee-form
subclass `𝓕₅⁰`, and metric-trace identities on almost contact complex Riemannian (accR / B-metric)
manifolds `TauCeti.Manifold.AlmostContactBMetricStructure`.

## Main declarations

- **Yamabe almost solitons**:
  `IsYamabeAlmostSoliton`, `IsYamabeSoliton`, `IsAssociatedYamabeAlmostSolitonPair`,
  `isYamabeAlmostSoliton_metric_iff`, `isYamabeAlmostSoliton_associatedMetric_iff`,
  `isYamabeAlmostSoliton_toAssociatedStructure_iff`.
- **Vertical potentials & Lie derivatives**:
  `IsVerticalPotential`, `cov_smul_ξ`, `associatedCov_smul_ξ`,
  `lieDerivMetric_vertical`, `lieDerivAssociatedMetric_vertical`.
- **Special torse-forming vector fields**:
  `IsTorquedField`, `IsConcircularField`, `IsConcurrentField`, `IsRecurrentField`,
  `IsParallelField`, with their standard inclusion implications.
- **Associated structure bridges & `𝓕₅⁰`**:
  `toAssociatedStructure_halfDim`, `toAssociatedStructure_φ`, `toAssociatedStructure_ξ`,
  `toAssociatedStructure_η`, `toAssociatedStructure_metric`, `toAssociatedStructure_cov`,
  `toAssociatedStructure_scalarCurvature`, `associatedTensorF`, `associatedTensorF_comm_right`,
  `associatedTensorF_eq_φ_φ`, `associatedTensorF_φ_left_ξ`, `IsF5Zero`.
- **Metric-trace identities**:
  `metricTrace_symm_mul_η`, `metricTrace_metric_φ_φ`, `metricTrace_associatedMetric`,
  `associatedMetric_metricTrace_eq`, `exists_ker_η_metric_ne_zero`.

## Source correspondence

- `main.tex` (`arXiv:2305.17508v1`):
  - Section 1, `\eqref{YS-g}`: `IsYamabeAlmostSoliton`, `IsYamabeSoliton`.
  - Section 3, `\eqref{YS-tg}`, `\eqref{kk}`, `\eqref{Lg}`, `\eqref{Ltg}`:
    `IsAssociatedYamabeAlmostSolitonPair`, `IsVerticalPotential`,
    `lieDerivMetric_vertical`, `lieDerivAssociatedMetric_vertical`.
  - Section 4, `\eqref{tF-prop1}`, `\eqref{tF-prop2}`: `associatedTensorF` and its properties.
  - Section 5, Remark `\ref{rem:types}` and `\eqref{F50cond}`:
    `IsTorquedField`, `IsConcircularField`, `IsConcurrentField`, `IsRecurrentField`,
    `IsParallelField`, `IsF5Zero`.

## Formalization notes

None in the definitions of Sections 1–5; see `Papers/arxiv_2305_17508/README.md` (`## Formalization
Notes`) for Section 6.
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold TauCeti.Manifold VectorField
open scoped ContDiff Manifold Topology

noncomputable section

namespace Papers.arxiv_2305_17508

/-! ### 1. Yamabe Almost Solitons on Pseudo-Riemannian Manifolds -/

section YamabeSoliton

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- A **Yamabe almost soliton** `(g; V, λ)` on a smooth pseudo-Riemannian manifold `(M, g)`
satisfies `(1 / 2) 𝓛_V g = (τ - λ) g` everywhere, where `τ` is the scalar curvature of `g` and
`λ : M → ℝ` is the soliton function. -/
def IsYamabeAlmostSoliton (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (V : Π x : M, TangentSpace I x) (lm : M → ℝ) : Prop :=
  ∀ (x : M) (u v : TangentSpace I x),
    (1 / 2 : ℝ) * g.lieDerivMetric g.leviCivitaConnection V x u v =
      (g.scalarCurvature g.leviCivitaConnection x - lm x) * g x u v

theorem isYamabeAlmostSoliton_def (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (V : Π x : M, TangentSpace I x) (lm : M → ℝ) :
    IsYamabeAlmostSoliton g V lm ↔
      ∀ (x : M) (u v : TangentSpace I x),
        (1 / 2 : ℝ) * g.lieDerivMetric g.leviCivitaConnection V x u v =
          (g.scalarCurvature g.leviCivitaConnection x - lm x) * g x u v :=
  Iff.rfl

@[simp] theorem isYamabeAlmostSoliton_iff (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (V : Π x : M, TangentSpace I x) (lm : M → ℝ) :
    IsYamabeAlmostSoliton g V lm ↔
      ∀ (x : M) (u v : TangentSpace I x),
        (1 / 2 : ℝ) * g.lieDerivMetric g.leviCivitaConnection V x u v =
          (g.scalarCurvature g.leviCivitaConnection x - lm x) * g x u v :=
  Iff.rfl

/-- A **Yamabe soliton** `(g; V, c)` is a Yamabe almost soliton whose soliton function is a real
constant `c`. -/
def IsYamabeSoliton (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (V : Π x : M, TangentSpace I x) (c : ℝ) : Prop :=
  IsYamabeAlmostSoliton g V (fun _ ↦ c)

theorem isYamabeSoliton_def (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (V : Π x : M, TangentSpace I x) (c : ℝ) :
    IsYamabeSoliton g V c ↔ IsYamabeAlmostSoliton g V (fun _ ↦ c) :=
  Iff.rfl

@[simp] theorem isYamabeSoliton_iff (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (V : Π x : M, TangentSpace I x) (c : ℝ) :
    IsYamabeSoliton g V c ↔
      ∀ (x : M) (u v : TangentSpace I x),
        (1 / 2 : ℝ) * g.lieDerivMetric g.leviCivitaConnection V x u v =
          (g.scalarCurvature g.leviCivitaConnection x - c) * g x u v :=
  Iff.rfl

theorem IsYamabeSoliton.isYamabeAlmostSoliton
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {V : Π x : M, TangentSpace I x} {c : ℝ} (h : IsYamabeSoliton g V c) :
    IsYamabeAlmostSoliton g V (fun _ ↦ c) := h

/-- A **pair of associated Yamabe almost solitons** `((g; V, λ), (g̃; Ṽ, λ̃))` on an almost
contact complex Riemannian manifold `S`. -/
def IsAssociatedYamabeAlmostSolitonPair (S : AlmostContactBMetricStructure I M)
    (V : Π x : M, TangentSpace I x) (lm : M → ℝ)
    (Vtilde : Π x : M, TangentSpace I x) (lmtilde : M → ℝ) : Prop :=
  IsYamabeAlmostSoliton S.metric V lm ∧ IsYamabeAlmostSoliton S.associatedMetric Vtilde lmtilde

theorem isAssociatedYamabeAlmostSolitonPair_def (S : AlmostContactBMetricStructure I M)
    (V : Π x : M, TangentSpace I x) (lm : M → ℝ)
    (Vtilde : Π x : M, TangentSpace I x) (lmtilde : M → ℝ) :
    IsAssociatedYamabeAlmostSolitonPair S V lm Vtilde lmtilde ↔
      IsYamabeAlmostSoliton S.metric V lm ∧
        IsYamabeAlmostSoliton S.associatedMetric Vtilde lmtilde :=
  Iff.rfl

@[simp] theorem isAssociatedYamabeAlmostSolitonPair_iff (S : AlmostContactBMetricStructure I M)
    (V : Π x : M, TangentSpace I x) (lm : M → ℝ)
    (Vtilde : Π x : M, TangentSpace I x) (lmtilde : M → ℝ) :
    IsAssociatedYamabeAlmostSolitonPair S V lm Vtilde lmtilde ↔
      IsYamabeAlmostSoliton S.metric V lm ∧
        IsYamabeAlmostSoliton S.associatedMetric Vtilde lmtilde :=
  Iff.rfl

end YamabeSoliton

/-! ### 2. Associated Structure Bridges and Fundamental Tensor `F̃` -/

section AssociatedBridges

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (S : AlmostContactBMetricStructure I M)

theorem toAssociatedStructure_halfDim : S.toAssociatedStructure.halfDim = S.halfDim := by
  rw [AlmostContactBMetricStructure.halfDim_def, AlmostContactBMetricStructure.halfDim_def]

theorem toAssociatedStructure_φ (x : M) : S.toAssociatedStructure.φ x = S.φ x := by rfl
theorem toAssociatedStructure_ξ (x : M) : S.toAssociatedStructure.ξ x = S.ξ x := by rfl
theorem toAssociatedStructure_η (x : M) : S.toAssociatedStructure.η x = S.η x := by rfl

theorem toAssociatedStructure_metric :
    S.toAssociatedStructure.metric = S.associatedMetric := by rfl

theorem toAssociatedStructure_cov :
    S.toAssociatedStructure.cov = S.associatedCov := by
  rw [AlmostContactBMetricStructure.cov_def, AlmostContactBMetricStructure.associatedCov_def,
    toAssociatedStructure_metric]

private lemma scalarCurvature_congr [T2Space M]
    {g₁ g₂ : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov₁ cov₂ : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    [ContMDiffCovariantDerivative cov₁ ∞] [ContMDiffCovariantDerivative cov₂ ∞]
    (hg : g₁ = g₂) (hcov : cov₁ = cov₂) (x : M) :
    g₁.scalarCurvature cov₁ x = g₂.scalarCurvature cov₂ x := by
  subst hg; subst hcov; congr!

theorem toAssociatedStructure_scalarCurvature [T2Space M] (x : M) :
    S.toAssociatedStructure.scalarCurvature x = S.associatedScalarCurvature x := by
  rw [AlmostContactBMetricStructure.scalarCurvature_def,
    AlmostContactBMetricStructure.associatedScalarCurvature_def]
  exact scalarCurvature_congr (toAssociatedStructure_metric S) (toAssociatedStructure_cov S) x

theorem isYamabeAlmostSoliton_metric_iff [T2Space M]
    (V : Π x : M, TangentSpace I x) (lm : M → ℝ) :
    IsYamabeAlmostSoliton S.metric V lm ↔
      ∀ (x : M) (u v : TangentSpace I x),
        (1 / 2 : ℝ) * S.metric.lieDerivMetric S.cov V x u v =
          (S.scalarCurvature x - lm x) * S.metric x u v := by
  simp only [isYamabeAlmostSoliton_iff, AlmostContactBMetricStructure.cov_def,
    AlmostContactBMetricStructure.scalarCurvature_def]

theorem isYamabeAlmostSoliton_associatedMetric_iff [T2Space M]
    (V : Π x : M, TangentSpace I x) (lm : M → ℝ) :
    IsYamabeAlmostSoliton S.associatedMetric V lm ↔
      ∀ (x : M) (u v : TangentSpace I x),
        (1 / 2 : ℝ) * S.associatedMetric.lieDerivMetric S.associatedCov V x u v =
          (S.associatedScalarCurvature x - lm x) * S.associatedMetric x u v := by
  simp only [isYamabeAlmostSoliton_iff, AlmostContactBMetricStructure.associatedCov_def,
    AlmostContactBMetricStructure.associatedScalarCurvature_def]

theorem isYamabeAlmostSoliton_toAssociatedStructure_iff [T2Space M]
    (V : Π x : M, TangentSpace I x) (lm : M → ℝ) :
    IsYamabeAlmostSoliton S.toAssociatedStructure.metric V lm ↔
      IsYamabeAlmostSoliton S.associatedMetric V lm := by
  rw [toAssociatedStructure_metric]

/-- The fundamental `(0, 3)`-tensor `F̃(x, y, z) = g̃((∇̃_x φ) y, z)` of the associated B-metric
`g̃` on `S`. -/
def associatedTensorF (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ :=
  S.toAssociatedStructure.tensorF x

theorem associatedTensorF_def (x : M) :
    associatedTensorF S x = S.toAssociatedStructure.tensorF x := by rfl

theorem associatedTensorF_apply_eq (x : M) (u v w : TangentSpace I x) :
    associatedTensorF S x u v w =
      S.associatedMetric x (S.toAssociatedStructure.covDerivPhi x u v) w := by
  rw [associatedTensorF_def, AlmostContactBMetricStructure.tensorF_apply_eq,
    toAssociatedStructure_metric]

/-- Right symmetry of the associated fundamental tensor: `F̃(u, v, w) = F̃(u, w, v)`. -/
theorem associatedTensorF_comm_right (x : M) (u v w : TangentSpace I x) :
    associatedTensorF S x u v w = associatedTensorF S x u w v :=
  S.toAssociatedStructure.tensorF_comm_right x u v w

/-- `φ`-compatibility of `F̃`:
`F̃(u, v, w) = F̃(u, φ v, φ w) + η(v) F̃(u, ξ, w) + η(w) F̃(u, v, ξ)`. -/
theorem associatedTensorF_eq_φ_φ (x : M) (u v w : TangentSpace I x) :
    associatedTensorF S x u v w =
      associatedTensorF S x u (S.φ x v) (S.φ x w) +
        S.η x v * associatedTensorF S x u (S.ξ x) w +
        S.η x w * associatedTensorF S x u v (S.ξ x) := by
  simpa only [associatedTensorF_def, toAssociatedStructure_φ, toAssociatedStructure_ξ,
    toAssociatedStructure_η] using S.toAssociatedStructure.tensorF_eq_tensorF_φ_φ x u v w

/-- Fundamental relation `F̃(u, φ v, ξ) = g̃(∇̃_u ξ, v)`. -/
theorem associatedTensorF_φ_left_ξ (x : M) (u v : TangentSpace I x) :
    associatedTensorF S x u (S.φ x v) (S.ξ x) =
      S.associatedMetric x (S.associatedCov S.ξ x u) v := by
  have h := S.toAssociatedStructure.tensorF_φ_left_ξ x u v
  have hξ : S.toAssociatedStructure.ξ = S.ξ := funext (toAssociatedStructure_ξ S)
  simpa only [associatedTensorF_def, toAssociatedStructure_φ, toAssociatedStructure_ξ,
    toAssociatedStructure_metric, toAssociatedStructure_cov, hξ] using h

/-- Covariant derivative of `η` with respect to `∇̃`:
`(∇̃_u η)(Y) = F̃(u, φ Y, ξ) = g̃(∇̃_u ξ, Y)`. -/
theorem associatedCovDerivEta_eq {Y : Π y : M, TangentSpace I y} {x : M}
    (hY : MDiffAt (T% Y) x) (u : TangentSpace I x) :
    mvfderiv I (fun y ↦ S.η y (Y y)) x u - S.η x (S.associatedCov Y x u) =
      associatedTensorF S x u (S.φ x (Y x)) (S.ξ x) := by
  have h := S.toAssociatedStructure.covDerivEta_eq_tensorF hY u
  simpa only [associatedTensorF_def, toAssociatedStructure_φ, toAssociatedStructure_ξ,
    toAssociatedStructure_η, toAssociatedStructure_cov] using h

end AssociatedBridges

/-! ### 3. Vertical Potentials and Their Metric Lie Derivatives -/

section VerticalPotential

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (S : AlmostContactBMetricStructure I M)

/-- A vector field `V` is a **vertical potential** with scale function `k : M → ℝ` if `k` is
everywhere differentiable, everywhere non-zero, and `V = k • ξ`. -/
def IsVerticalPotential (V : Π x : M, TangentSpace I x) (k : M → ℝ) : Prop :=
  (∀ x : M, MDiffAt k x) ∧ (∀ x : M, k x ≠ 0) ∧ ∀ x : M, V x = k x • S.ξ x

theorem isVerticalPotential_def (V : Π x : M, TangentSpace I x) (k : M → ℝ) :
    IsVerticalPotential S V k ↔
      (∀ x : M, MDiffAt k x) ∧ (∀ x : M, k x ≠ 0) ∧ ∀ x : M, V x = k x • S.ξ x :=
  Iff.rfl

@[simp] theorem isVerticalPotential_iff (V : Π x : M, TangentSpace I x) (k : M → ℝ) :
    IsVerticalPotential S V k ↔
      (∀ x : M, MDiffAt k x) ∧ (∀ x : M, k x ≠ 0) ∧ ∀ x : M, V x = k x • S.ξ x :=
  Iff.rfl

theorem IsVerticalPotential.mdiffAt {S : AlmostContactBMetricStructure I M}
    {V : Π x : M, TangentSpace I x} {k : M → ℝ} (h : IsVerticalPotential S V k) (x : M) :
    MDiffAt k x := h.1 x

theorem IsVerticalPotential.ne_zero {S : AlmostContactBMetricStructure I M}
    {V : Π x : M, TangentSpace I x} {k : M → ℝ} (h : IsVerticalPotential S V k) (x : M) :
    k x ≠ 0 := h.2.1 x

theorem IsVerticalPotential.apply_eq {S : AlmostContactBMetricStructure I M}
    {V : Π x : M, TangentSpace I x} {k : M → ℝ} (h : IsVerticalPotential S V k) (x : M) :
    V x = k x • S.ξ x := h.2.2 x

theorem IsVerticalPotential.fun_eq {S : AlmostContactBMetricStructure I M}
    {V : Π x : M, TangentSpace I x} {k : M → ℝ} (h : IsVerticalPotential S V k) :
    V = fun y ↦ k y • S.ξ y := funext h.2.2

theorem isVerticalPotential_toAssociatedStructure_iff
    (V : Π x : M, TangentSpace I x) (k : M → ℝ) :
    IsVerticalPotential S.toAssociatedStructure V k ↔ IsVerticalPotential S V k := by
  simp only [isVerticalPotential_iff, toAssociatedStructure_ξ]

/-- Leibniz expansion of `∇_u (k • ξ) = dk(u) • ξ + k(x) • ∇_u ξ`. -/
theorem cov_smul_ξ {k : M → ℝ} {x : M} (hk : MDiffAt k x) (u : TangentSpace I x) :
    S.cov (fun y ↦ k y • S.ξ y) x u =
      mvfderiv I k x u • S.ξ x + k x • S.cov S.ξ x u := by
  have hleib := S.cov.isCovariantDerivativeOnUniv.leibniz (S.mdifferentiableAt_ξ x) hk
    (Set.mem_univ x)
  have hfun : (fun y ↦ k y • S.ξ y) = k • S.ξ := rfl
  rw [hfun, hleib, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, add_comm]

/-- Leibniz expansion of `∇̃_u (k • ξ) = dk(u) • ξ + k(x) • ∇̃_u ξ`. -/
theorem associatedCov_smul_ξ {k : M → ℝ} {x : M} (hk : MDiffAt k x) (u : TangentSpace I x) :
    S.associatedCov (fun y ↦ k y • S.ξ y) x u =
      mvfderiv I k x u • S.ξ x + k x • S.associatedCov S.ξ x u := by
  have h := cov_smul_ξ S.toAssociatedStructure hk u
  have hξ : S.toAssociatedStructure.ξ = S.ξ := funext (toAssociatedStructure_ξ S)
  simpa only [toAssociatedStructure_cov, toAssociatedStructure_ξ, hξ] using h

/-- Lie derivative of `g` along a vertical potential `V = k • ξ`:
`(𝓛_V g)(u, v) = dk(u) η(v) + dk(v) η(u) + k (g(∇_u ξ, v) + g(u, ∇_v ξ))`. -/
theorem lieDerivMetric_vertical {V : Π y : M, TangentSpace I y} {k : M → ℝ}
    (hV : IsVerticalPotential S V k) (x : M) (u v : TangentSpace I x) :
    S.metric.lieDerivMetric S.cov V x u v =
      mvfderiv I k x u * S.η x v + mvfderiv I k x v * S.η x u +
        k x * (S.metric x (S.cov S.ξ x u) v + S.metric x u (S.cov S.ξ x v)) := by
  rw [hV.fun_eq, ContMDiffNondegenerateMetric.lieDerivMetric_apply,
    cov_smul_ξ S (hV.mdiffAt x) u, cov_smul_ξ S (hV.mdiffAt x) v]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
    S.metric_ξ_apply, S.metric_apply_ξ]
  ring

/-- Lie derivative of the associated B-metric `g̃` along a vertical potential `Ṽ = k̃ • ξ`:
`(𝓛_{Ṽ} g̃)(u, v) = dk̃(u) η(v) + dk̃(v) η(u) + k̃ (g̃(∇̃_u ξ, v) + g̃(u, ∇̃_v ξ))`. -/
theorem lieDerivAssociatedMetric_vertical {V : Π y : M, TangentSpace I y} {k : M → ℝ}
    (hV : IsVerticalPotential S V k) (x : M) (u v : TangentSpace I x) :
    S.associatedMetric.lieDerivMetric S.associatedCov V x u v =
      mvfderiv I k x u * S.η x v + mvfderiv I k x v * S.η x u +
        k x * (S.associatedMetric x (S.associatedCov S.ξ x u) v +
          S.associatedMetric x u (S.associatedCov S.ξ x v)) := by
  have h := lieDerivMetric_vertical S.toAssociatedStructure
    ((isVerticalPotential_toAssociatedStructure_iff S V k).mpr hV) x u v
  have hξ : S.toAssociatedStructure.ξ = S.ξ := funext (toAssociatedStructure_ξ S)
  simpa only [toAssociatedStructure_metric, toAssociatedStructure_cov, toAssociatedStructure_η, hξ]
    using h

end VerticalPotential

/-! ### 4. Special Types of Torse-Forming Vector Fields and Subclass `𝓕₅⁰` -/

section TorseFormingSubtypes

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (S : AlmostContactBMetricStructure I M)

/-- A torse-forming vector field `V` with conformal scalar `f` and generating `1`-form `γ` is
**torqued** if `γ(V) = 0` everywhere. -/
def IsTorquedField (V : Π x : M, TangentSpace I x) (f : M → ℝ)
    (γ : ∀ x : M, Module.Dual ℝ (TangentSpace I x)) : Prop :=
  S.IsTorseFormingField V f γ ∧ ∀ x : M, γ x (V x) = 0

theorem isTorquedField_def (V : Π x : M, TangentSpace I x) (f : M → ℝ)
    (γ : ∀ x : M, Module.Dual ℝ (TangentSpace I x)) :
    IsTorquedField S V f γ ↔ S.IsTorseFormingField V f γ ∧ ∀ x : M, γ x (V x) = 0 :=
  Iff.rfl

@[simp] theorem isTorquedField_iff (V : Π x : M, TangentSpace I x) (f : M → ℝ)
    (γ : ∀ x : M, Module.Dual ℝ (TangentSpace I x)) :
    IsTorquedField S V f γ ↔ S.IsTorseFormingField V f γ ∧ ∀ x : M, γ x (V x) = 0 :=
  Iff.rfl

/-- A torse-forming vector field `V` is **concircular** with conformal scalar `f` if its
generating `1`-form vanishes (`γ = 0`), i.e., `∇_u V = f(x) • u`. -/
def IsConcircularField (V : Π x : M, TangentSpace I x) (f : M → ℝ) : Prop :=
  S.IsTorseFormingField V f 0

theorem isConcircularField_def (V : Π x : M, TangentSpace I x) (f : M → ℝ) :
    IsConcircularField S V f ↔ S.IsTorseFormingField V f 0 :=
  Iff.rfl

@[simp] theorem isConcircularField_iff (V : Π x : M, TangentSpace I x) (f : M → ℝ) :
    IsConcircularField S V f ↔ ∀ (x : M) (u : TangentSpace I x), S.cov V x u = f x • u := by
  simp [isConcircularField_def]

/-- A torse-forming vector field `V` is **concurrent** if `f = 1` and `γ = 0`, i.e.,
`∇_u V = u`. -/
def IsConcurrentField (V : Π x : M, TangentSpace I x) : Prop :=
  S.IsTorseFormingField V (fun _ ↦ 1) 0

theorem isConcurrentField_def (V : Π x : M, TangentSpace I x) :
    IsConcurrentField S V ↔ S.IsTorseFormingField V (fun _ ↦ 1) 0 :=
  Iff.rfl

@[simp] theorem isConcurrentField_iff (V : Π x : M, TangentSpace I x) :
    IsConcurrentField S V ↔ ∀ (x : M) (u : TangentSpace I x), S.cov V x u = u := by
  simp [isConcurrentField_def]

/-- A torse-forming vector field `V` is **recurrent** with generating `1`-form `γ` if `f = 0`,
i.e., `∇_u V = γ_x(u) • V_x`. -/
def IsRecurrentField (V : Π x : M, TangentSpace I x)
    (γ : ∀ x : M, Module.Dual ℝ (TangentSpace I x)) : Prop :=
  S.IsTorseFormingField V 0 γ

theorem isRecurrentField_def (V : Π x : M, TangentSpace I x)
    (γ : ∀ x : M, Module.Dual ℝ (TangentSpace I x)) :
    IsRecurrentField S V γ ↔ S.IsTorseFormingField V 0 γ :=
  Iff.rfl

@[simp] theorem isRecurrentField_iff (V : Π x : M, TangentSpace I x)
    (γ : ∀ x : M, Module.Dual ℝ (TangentSpace I x)) :
    IsRecurrentField S V γ ↔
      ∀ (x : M) (u : TangentSpace I x), S.cov V x u = γ x u • V x := by
  simp [isRecurrentField_def]

/-- A torse-forming vector field `V` is **parallel** if `f = 0` and `γ = 0`, i.e.,
`∇_u V = 0`. -/
def IsParallelField (V : Π x : M, TangentSpace I x) : Prop :=
  S.IsTorseFormingField V 0 0

theorem isParallelField_def (V : Π x : M, TangentSpace I x) :
    IsParallelField S V ↔ S.IsTorseFormingField V 0 0 :=
  Iff.rfl

@[simp] theorem isParallelField_iff (V : Π x : M, TangentSpace I x) :
    IsParallelField S V ↔ ∀ (x : M) (u : TangentSpace I x), S.cov V x u = 0 := by
  simp [isParallelField_def]

/-- Every concircular vector field is torqued (with zero generating `1`-form). -/
theorem IsConcircularField.isTorquedField {S : AlmostContactBMetricStructure I M}
    {V : Π x : M, TangentSpace I x} {f : M → ℝ} (h : IsConcircularField S V f) :
    IsTorquedField S V f 0 :=
  ⟨h, fun _ ↦ rfl⟩

/-- Every concurrent vector field is concircular with conformal scalar `1`. -/
theorem IsConcurrentField.isConcircularField {S : AlmostContactBMetricStructure I M}
    {V : Π x : M, TangentSpace I x} (h : IsConcurrentField S V) :
    IsConcircularField S V (fun _ ↦ 1) := h

/-- Every concurrent vector field is torqued. -/
theorem IsConcurrentField.isTorquedField {S : AlmostContactBMetricStructure I M}
    {V : Π x : M, TangentSpace I x} (h : IsConcurrentField S V) :
    IsTorquedField S V (fun _ ↦ 1) 0 :=
  h.isConcircularField.isTorquedField

/-- Every parallel vector field is both recurrent (with `γ = 0`) and concircular (with `f = 0`). -/
theorem IsParallelField.isRecurrentField {S : AlmostContactBMetricStructure I M}
    {V : Π x : M, TangentSpace I x} (h : IsParallelField S V) :
    IsRecurrentField S V 0 := h

theorem IsParallelField.isConcircularField {S : AlmostContactBMetricStructure I M}
    {V : Π x : M, TangentSpace I x} (h : IsParallelField S V) :
    IsConcircularField S V 0 := h

/-- The subclass `𝓕₅⁰ ⊂ 𝓕₅` consists of `𝓕₅`-manifolds whose associated Lee `1`-form `θ^*` is
closed (`d θ^* = 0`). -/
def IsF5Zero : Prop :=
  S.IsF5 ∧ ∀ (X Y : Π y : M, TangentSpace I y) (x : M),
    MDiffAt (T% X) x → MDiffAt (T% Y) x →
      mvfderiv I (fun y ↦ S.leeFormThetaStar y (Y y)) x (X x) -
        mvfderiv I (fun y ↦ S.leeFormThetaStar y (X y)) x (Y x) -
        S.leeFormThetaStar x (mlieBracket I X Y x) = 0

theorem isF5Zero_def :
    IsF5Zero S ↔
      S.IsF5 ∧ ∀ (X Y : Π y : M, TangentSpace I y) (x : M),
        MDiffAt (T% X) x → MDiffAt (T% Y) x →
          mvfderiv I (fun y ↦ S.leeFormThetaStar y (Y y)) x (X x) -
            mvfderiv I (fun y ↦ S.leeFormThetaStar y (X y)) x (Y x) -
            S.leeFormThetaStar x (mlieBracket I X Y x) = 0 :=
  Iff.rfl

@[simp] theorem isF5Zero_iff :
    IsF5Zero S ↔
      S.IsF5 ∧ ∀ (X Y : Π y : M, TangentSpace I y) (x : M),
        MDiffAt (T% X) x → MDiffAt (T% Y) x →
          mvfderiv I (fun y ↦ S.leeFormThetaStar y (Y y)) x (X x) -
            mvfderiv I (fun y ↦ S.leeFormThetaStar y (X y)) x (Y x) -
            S.leeFormThetaStar x (mlieBracket I X Y x) = 0 :=
  Iff.rfl

theorem IsF5Zero.isF5 {S : AlmostContactBMetricStructure I M} (h : IsF5Zero S) : S.IsF5 := h.1

end TorseFormingSubtypes

/-! ### 5. Metric-Trace Identities and Non-Degenerate Horizontal Vector Witnesses -/

section TraceHelpers

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (S : AlmostContactBMetricStructure I M)

/-- The `g`-trace of the symmetrized tensor `(1 / 2)(α(u) η(v) + α(v) η(u))` equals `α(ξ)`. -/
theorem metricTrace_symm_mul_η (x : M) (α : Module.Dual ℝ (TangentSpace I x)) :
    (S.metric x).toBilinForm.metricTrace (S.metric.nondegenerate x)
      ((1 / 2 : ℝ) • (α.smulRight (S.η x) + (S.η x).smulRight α)) = α (S.ξ x) := by
  have h1 : (S.metric x).toBilinForm.metricOp (S.metric.nondegenerate x)
      (α.smulRight (S.η x)) = α.smulRight (S.ξ x) := by
    refine ((LinearMap.BilinForm.eq_metricOp_iff (S.metric.nondegenerate x)
      (α.smulRight (S.η x)) _).2 fun u v ↦ ?_).symm
    change S.metric x (α u • S.ξ x) v = α u * S.η x v
    rw [map_smul, smul_apply, smul_eq_mul, S.metric_ξ_apply]
  have h2 : (S.metric x).toBilinForm.metricOp (S.metric.nondegenerate x)
      ((S.η x).smulRight α) = (S.η x).smulRight
        ((S.metric x).toBilinForm.metricSharp (S.metric.nondegenerate x) α) := by
    refine ((LinearMap.BilinForm.eq_metricOp_iff (S.metric.nondegenerate x)
      ((S.η x).smulRight α) _).2 fun u v ↦ ?_).symm
    change S.metric x (S.η x u • (S.metric x).toBilinForm.metricSharp (S.metric.nondegenerate x) α)
      v = S.η x u * α v
    rw [map_smul, smul_apply, smul_eq_mul]
    simp only [← ContinuousLinearMap.toBilinForm_apply,
      LinearMap.BilinForm.apply_metricSharp_apply]
  have htr1 : (S.metric x).toBilinForm.metricTrace (S.metric.nondegenerate x)
      (α.smulRight (S.η x)) = α (S.ξ x) := by
    rw [LinearMap.BilinForm.metricTrace_def, h1, LinearMap.trace_smulRight]
  have htr2 : (S.metric x).toBilinForm.metricTrace (S.metric.nondegenerate x)
      ((S.η x).smulRight α) = α (S.ξ x) := by
    rw [LinearMap.BilinForm.metricTrace_def, h2, LinearMap.trace_smulRight, ← S.metric_ξ_apply x]
    simp only [← ContinuousLinearMap.toBilinForm_apply,
      LinearMap.BilinForm.apply_apply_metricSharp (S.metric.symm x) (S.metric.nondegenerate x)]
  rw [LinearMap.BilinForm.metricTrace_smul, LinearMap.BilinForm.metricTrace_add, htr1, htr2]
  ring

/-- The `g`-trace of the bilinear form `(u, v) ↦ g(φ u, φ v)` equals `-2n`. -/
theorem metricTrace_metric_φ_φ (x : M) :
    (S.metric x).toBilinForm.metricTrace (S.metric.nondegenerate x)
      (LinearMap.BilinForm.comp (S.metric x).toBilinForm (S.φ x) (S.φ x)) =
      -(2 * (S.halfDim : ℝ)) := by
  have : Nonempty M := ⟨x⟩
  have hbil : LinearMap.BilinForm.comp (S.metric x).toBilinForm (S.φ x) (S.φ x) =
      -(S.metric x).toBilinForm + (S.η x).smulRight (S.η x) := by
    ext u v
    simp only [LinearMap.BilinForm.comp_apply, LinearMap.add_apply, LinearMap.neg_apply,
      ContinuousLinearMap.toBilinForm_apply, LinearMap.smulRight_apply, LinearMap.smul_apply,
      smul_eq_mul, S.metric_φ_φ']
  have hdim : (Module.finrank ℝ (TangentSpace I x) : ℝ) = 2 * (S.halfDim : ℝ) + 1 := by
    change (Module.finrank ℝ E : ℝ) = 2 * (S.halfDim : ℝ) + 1
    exact_mod_cast S.finrank_eq_two_mul_halfDim_add_one
  rw [hbil, LinearMap.BilinForm.metricTrace_add, LinearMap.BilinForm.metricTrace_neg,
    LinearMap.BilinForm.metricTrace_self, S.η_def, (S.isBMetric x).metricTrace_etaMulEta, hdim]
  ring

/-- The `g`-trace of the associated B-metric `g̃` equals `1`. -/
theorem metricTrace_associatedMetric (x : M) :
    (S.metric x).toBilinForm.metricTrace (S.metric.nondegenerate x)
      (S.associatedMetric x).toBilinForm = 1 := by
  have hbil : (S.associatedMetric x).toBilinForm =
      (S.metric x).toBilinForm.compRight (S.φ x) + (S.η x).smulRight (S.η x) := by
    ext u v
    simp only [ContinuousLinearMap.toBilinForm_apply, LinearMap.add_apply,
      LinearMap.BilinForm.compRight_apply, LinearMap.smulRight_apply, LinearMap.smul_apply,
      smul_eq_mul, S.associatedMetric_apply]
  rw [hbil, LinearMap.BilinForm.metricTrace_add,
    LinearMap.BilinForm.metricTrace_compRight (S.metric.symm x), S.φ_def,
    (S.toAlmostContact x).trace_φ_eq_zero, S.η_def, (S.isBMetric x).metricTrace_etaMulEta,
    zero_add]

/-- The `g`-trace of `(u, v) ↦ g(u, φ v)` vanishes. -/
theorem metricTrace_metric_compRight_φ (x : M) :
    (S.metric x).toBilinForm.metricTrace (S.metric.nondegenerate x)
      ((S.metric x).toBilinForm.compRight (S.φ x)) = 0 := by
  rw [LinearMap.BilinForm.metricTrace_compRight (S.metric.symm x), S.φ_def,
    (S.toAlmostContact x).trace_φ_eq_zero]

/-- **Universal associated-metric trace identity**: for every bilinear form `B` on `T_x M`,
`tr_{g̃}(B) = -tr_g(B(·, φ ·)) + B(ξ, ξ)`. -/
theorem associatedMetric_metricTrace_eq (x : M) (B : LinearMap.BilinForm ℝ (TangentSpace I x)) :
    (S.associatedMetric x).toBilinForm.metricTrace (S.associatedMetric.nondegenerate x) B =
      -(S.metric x).toBilinForm.metricTrace (S.metric.nondegenerate x)
          (B.compRight (S.φ x)) +
        B (S.ξ x) (S.ξ x) := by
  let A : TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
    (S.metric x).toBilinForm.metricOp (S.metric.nondegenerate x) B
  let P : TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
    -(S.φ x) + (S.η x).smulRight (S.ξ x)
  have hPA : (S.associatedMetric x).toBilinForm.metricOp (S.associatedMetric.nondegenerate x) B =
      P.comp A := by
    refine ((LinearMap.BilinForm.eq_metricOp_iff (S.associatedMetric.nondegenerate x) B _).2
      fun u v ↦ ?_).symm
    change S.associatedMetric x (-(S.φ x (A u)) + S.η x (A u) • S.ξ x) v = B u v
    rw [S.associatedMetric_apply, map_add, map_neg, map_smul, add_apply, neg_apply, smul_apply,
      smul_eq_mul, S.metric_ξ_apply, S.η_φ, map_add, map_neg, map_smul, S.η_φ, S.η_ξ,
      smul_eq_mul, mul_one, neg_zero, zero_add, S.metric_φ_apply, S.φ_apply_φ, map_add,
      map_neg, map_smul, smul_eq_mul, S.metric_apply_ξ]
    have hAuv : S.metric x (A u) v = B u v :=
      LinearMap.BilinForm.apply_metricOp_apply (S.metric x).toBilinForm
        (S.metric.nondegenerate x) B u v
    linarith
  have hcompφ : (S.metric x).toBilinForm.metricOp (S.metric.nondegenerate x)
      (B.compRight (S.φ x)) = (S.φ x).comp A := by
    refine ((LinearMap.BilinForm.eq_metricOp_iff (S.metric.nondegenerate x)
      (B.compRight (S.φ x)) _).2 fun u v ↦ ?_).symm
    change S.metric x (S.φ x (A u)) v = B u (S.φ x v)
    rw [S.metric_φ_apply]
    exact LinearMap.BilinForm.apply_metricOp_apply (S.metric x).toBilinForm
      (S.metric.nondegenerate x) B u (S.φ x v)
  have hPA_split : P.comp A = -((S.φ x).comp A) + ((S.η x).comp A).smulRight (S.ξ x) := by
    ext u
    simp [P, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.neg_apply,
      LinearMap.smulRight_apply]
  have hξ : S.η x (A (S.ξ x)) = B (S.ξ x) (S.ξ x) := by
    rw [← S.metric_apply_ξ]
    exact LinearMap.BilinForm.apply_metricOp_apply (S.metric x).toBilinForm
      (S.metric.nondegenerate x) B (S.ξ x) (S.ξ x)
  rw [LinearMap.BilinForm.metricTrace_def, hPA, hPA_split, map_add, map_neg,
    LinearMap.trace_smulRight, LinearMap.comp_apply, hξ, LinearMap.BilinForm.metricTrace_def,
    hcompφ]

/-- When `halfDim ≥ 1` (`dim M ≥ 3`), every tangent space `T_x M` contains a horizontal vector
`u ∈ ker η` with `g(u, u) ≠ 0` (and hence `g(φ u, φ u) = -g(u, u) ≠ 0`). -/
theorem exists_ker_η_metric_ne_zero (hn : 1 ≤ S.halfDim) (x : M) :
    ∃ u : TangentSpace I x, S.η x u = 0 ∧ S.metric x u u ≠ 0 := by
  have : Nonempty M := ⟨x⟩
  have hker : 0 < Module.finrank ℝ (LinearMap.ker (S.η x)) := by
    rw [S.η_def, (S.toAlmostContact x).finrank_ker_η]
    change 0 < Module.finrank ℝ E - 1
    rw [S.finrank_eq_two_mul_halfDim_add_one]
    omega
  have : Nontrivial (LinearMap.ker (S.η x)) := Module.nontrivial_of_finrank_pos (R := ℝ) hker
  obtain ⟨⟨u, hu⟩, hu0⟩ := exists_ne (0 : LinearMap.ker (S.η x))
  have huη : S.η x u = 0 := LinearMap.mem_ker.mp hu
  by_cases hguu : S.metric x u u ≠ 0
  · exact ⟨u, huη, hguu⟩
  · push Not at hguu
    have hnd := (S.isBMetric x).nondegenerate_restrict_ker
    have hex : ∃ w : LinearMap.ker (S.η x), S.metric x u w.1 ≠ 0 := by
      by_contra hall; push Not at hall
      exact hu0 (hnd.1 ⟨u, hu⟩ fun w ↦ hall w)
    obtain ⟨⟨w, hw⟩, huw⟩ := hex
    have hwη : S.η x w = 0 := LinearMap.mem_ker.mp hw
    by_cases hgww : S.metric x w w ≠ 0
    · exact ⟨w, hwη, hgww⟩
    · push Not at hgww
      refine ⟨u + w, by simp [huη, hwη], ?_⟩
      have hval : S.metric x (u + w) (u + w) = 2 * S.metric x u w := by
        simp only [map_add, add_apply, hguu, hgww, S.metric.apply_comm x w u]
        ring
      rw [hval]
      exact mul_ne_zero two_ne_zero huw

end TraceHelpers

end Papers.arxiv_2305_17508

end
