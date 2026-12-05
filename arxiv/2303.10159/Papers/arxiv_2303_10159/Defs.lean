module

public import PaperLib.Geometry.Contact.AlmostContactMetric
public import PaperLib.Geometry.Contact.AlmostKenmotsu
public import PaperLib.Geometry.Contact.ContactMetricTensor
public import PaperLib.Geometry.Contact.GeneralizedKappaMu
public import PaperLib.Geometry.Contact.Sasakian
public import PaperLib.Geometry.DifferentialGeometry.ConformalKilling
public import PaperLib.Geometry.DifferentialGeometry.RicciSolitonCalculus
public import PaperLib.Geometry.Riemannian.Pseudosymmetry

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mehraj Ahmad Lone, Towseef Ali Wani,
   "Conformal Ricci solitons on generalized ($\kappa, \mu$)-space forms", arXiv:2303.10159,
   https://arxiv.org/abs/2303.10159, DOI: https://doi.org/10.1142/S0219887822502267. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Core Definitions for Conformal Ricci Solitons on Generalized $(\kappa, \mu)$-Space Forms

Canonical definitions and transparent abbreviations for Lone–Wani (`arXiv:2303.10159`, Sections
1–2), reusing `TauCeti.Manifold.IsConformalRicciSoliton`, `TauCeti.Manifold.mgradient`,
`TauCeti.Manifold.AlmostContactMetricStructure.hOp`, `TauCeti.Manifold.covDerivEndo`,
`ContactGeometry.IsAdaptedPhiTensor`, `ContactGeometry.IsGeneralizedKappaMuSpaceForm`,
`ContactGeometry.HasReebDerivativeFormula`, and `ContactGeometry.HasPhiCovariantFormula`:

- `IsConformalRicciSoliton`, `IsConformalGradientRicciSoliton`, `IsShrinking`, `IsSteady`,
  `IsExpanding`: conformal (gradient) Ricci soliton equations `(1.1)`–`(1.2)` and qualitative
  regimes (`λ > 0`, `λ = 0`, `λ < 0`).
- `IsAdaptedPhiTensor`, `curvR1`–`curvR6`, `IsGeneralizedKappaMuSpaceForm`,
  `HasReebDerivativeFormula`, `HasPhiCovariantFormula`, `covDerivH`: transparent recalls of
  Section 2 contact-metric and generalized `(κ, μ)`-space form carriers.
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold VectorField
open scoped ContDiff InnerProductSpace Manifold Topology

noncomputable section

namespace Papers.arxiv_2303_10159

/-! ### 1. Conformal Ricci Solitons and Soliton Regimes -/

section SolitonRecalls

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- A **conformal Ricci soliton** in the convention of equation `(1.1)` of Lone–Wani
(`𝓛_V g + 2 Ric = (2 λ - (p + 2 / dim M)) g`), realized directly on the canonical carrier
`TauCeti.Manifold.IsConformalRicciSoliton` via the sign/pressure reindexing `λ ↦ -λ`,
`p ↦ -(p + 4 / dim M)`. -/
abbrev IsConformalRicciSoliton (V : Π x : M, TangentSpace I x) (lam : ℝ) (p : M → ℝ) : Prop :=
  TauCeti.Manifold.IsConformalRicciSoliton I V (-lam)
    (fun x ↦ -(p x + 4 / (Module.finrank ℝ E : ℝ)))

/-- A **conformal gradient Ricci soliton** with potential `f : M → ℝ` (repaired `(1.2)`,
`Hess f + Ric = (λ - (p / 2 + 1 / dim M)) g`): `f` is smooth and `grad f` solves `(1.1)`. -/
def IsConformalGradientRicciSoliton (f : M → ℝ) (lam : ℝ) (p : M → ℝ) : Prop :=
  ContMDiff I 𝓘(ℝ) ∞ f ∧ IsConformalRicciSoliton I (TauCeti.Manifold.mgradient I f) lam p

/-- Definitional unfolding of `IsConformalGradientRicciSoliton`. -/
theorem isConformalGradientRicciSoliton_def {f : M → ℝ} {lam : ℝ} {p : M → ℝ} :
    IsConformalGradientRicciSoliton I f lam p ↔
      ContMDiff I 𝓘(ℝ) ∞ f ∧
        IsConformalRicciSoliton I (TauCeti.Manifold.mgradient I f) lam p :=
  Iff.rfl

section
variable {I}

/-- Forgetful projection from a conformal gradient Ricci soliton `(f, λ, p)` to a conformal
Ricci soliton `(grad f, λ, p)`. -/
theorem IsConformalGradientRicciSoliton.toIsConformalRicciSoliton
    {f : M → ℝ} {lam : ℝ} {p : M → ℝ}
    (h : IsConformalGradientRicciSoliton I f lam p) :
    IsConformalRicciSoliton I (TauCeti.Manifold.mgradient I f) lam p :=
  h.2

end

end SolitonRecalls

/-- A soliton parameter `λ` is **shrinking** when `0 < λ`. -/
@[expose] def IsShrinking (lam : ℝ) : Prop := 0 < lam

/-- A soliton parameter `λ` is **steady** when `λ = 0`. -/
@[expose] def IsSteady (lam : ℝ) : Prop := lam = 0

/-- A soliton parameter `λ` is **expanding** when `λ < 0`. -/
@[expose] def IsExpanding (lam : ℝ) : Prop := lam < 0

/-- Definitional unfolding for `IsShrinking`. -/
theorem isShrinking_def (lam : ℝ) : IsShrinking lam ↔ 0 < lam := Iff.rfl

/-- Definitional unfolding for `IsSteady`. -/
theorem isSteady_def (lam : ℝ) : IsSteady lam ↔ lam = 0 := Iff.rfl

/-- Definitional unfolding for `IsExpanding`. -/
theorem isExpanding_def (lam : ℝ) : IsExpanding lam ↔ lam < 0 := Iff.rfl

/-- Characterization of `IsShrinking`. -/
@[simp, grind =]
theorem isShrinking_iff (lam : ℝ) : IsShrinking lam ↔ 0 < lam := Iff.rfl

/-- Characterization of `IsSteady`. -/
@[simp, grind =]
theorem isSteady_iff (lam : ℝ) : IsSteady lam ↔ lam = 0 := Iff.rfl

/-- Characterization of `IsExpanding`. -/
@[simp, grind =]
theorem isExpanding_iff (lam : ℝ) : IsExpanding lam ↔ lam < 0 := Iff.rfl

/-! ### 2. Adapted `φ`-Tensors and Generalized `(κ, μ)`-Space Forms -/

section ContactRecalls

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- Transparent recall of `ContactGeometry.IsAdaptedPhiTensor`. -/
abbrev IsAdaptedPhiTensor (S : TauCeti.Manifold.AlmostContactMetricStructure I M)
    (h : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x) : Prop :=
  ContactGeometry.IsAdaptedPhiTensor S h

/-- First curvature block `R₁` (`solitons.tex:173`). -/
abbrev curvR1 (S : TauCeti.Manifold.AlmostContactMetricStructure I M) (x : M)
    (u v w : TangentSpace I x) : TangentSpace I x :=
  ContactGeometry.curvR1 S x u v w

/-- Second curvature block `R₂` (`solitons.tex:174`). -/
abbrev curvR2 (S : TauCeti.Manifold.AlmostContactMetricStructure I M) (x : M)
    (u v w : TangentSpace I x) : TangentSpace I x :=
  ContactGeometry.curvR2 S x u v w

/-- Third curvature block `R₃` (`solitons.tex:175`). -/
abbrev curvR3 (S : TauCeti.Manifold.AlmostContactMetricStructure I M) (x : M)
    (u v w : TangentSpace I x) : TangentSpace I x :=
  ContactGeometry.curvR3 S x u v w

/-- Fourth curvature block `R₄` (`solitons.tex:176`). -/
abbrev curvR4 (S : TauCeti.Manifold.AlmostContactMetricStructure I M)
    (h : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x) (x : M)
    (u v w : TangentSpace I x) : TangentSpace I x :=
  ContactGeometry.curvR4 S h x u v w

/-- Fifth curvature block `R₅` (`solitons.tex:177`). -/
abbrev curvR5 (S : TauCeti.Manifold.AlmostContactMetricStructure I M)
    (h : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x) (x : M)
    (u v w : TangentSpace I x) : TangentSpace I x :=
  ContactGeometry.curvR5 S h x u v w

/-- Sixth curvature block `R₆` (`solitons.tex:178`). -/
abbrev curvR6 (S : TauCeti.Manifold.AlmostContactMetricStructure I M)
    (h : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x) (x : M)
    (u v w : TangentSpace I x) : TangentSpace I x :=
  ContactGeometry.curvR6 S h x u v w

end ContactRecalls

section FiniteDimContactRecalls

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Transparent recall of `ContactGeometry.IsGeneralizedKappaMuSpaceForm` (`solitons.tex:181–185`).
-/
abbrev IsGeneralizedKappaMuSpaceForm (S : TauCeti.Manifold.AlmostContactMetricStructure I M)
    (h : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x)
    (f₁ f₂ f₃ f₄ f₅ f₆ : M → ℝ) : Prop :=
  ContactGeometry.IsGeneralizedKappaMuSpaceForm S h f₁ f₂ f₃ f₄ f₅ f₆

/-- Transparent recall of `ContactGeometry.HasReebDerivativeFormula` (`(2.5)`). -/
abbrev HasReebDerivativeFormula (S : TauCeti.Manifold.AlmostContactMetricStructure I M)
    (h : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x) (f₁ f₃ f₄ f₆ : M → ℝ) : Prop :=
  ContactGeometry.HasReebDerivativeFormula S h f₁ f₃ f₄ f₆

/-- Transparent recall of `ContactGeometry.HasPhiCovariantFormula` (`(2.7)`). -/
abbrev HasPhiCovariantFormula (S : TauCeti.Manifold.AlmostContactMetricStructure I M)
    (h : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x) (f₁ f₃ f₄ f₆ : M → ℝ) : Prop :=
  ContactGeometry.HasPhiCovariantFormula S h f₁ f₃ f₄ f₆

omit [T2Space M] in
/-- The covariant derivative `(∇_X h)(Y) = ∇_X(h Y) - h(∇_X Y)` of a `(1, 1)`-tensor field `h`,
via `TauCeti.Manifold.covDerivEndo`. -/
abbrev covDerivH (h : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x)
    (X Y : Π x : M, TangentSpace I x) (x : M) : TangentSpace I x :=
  TauCeti.Manifold.covDerivEndo h x (X x) (Y x)

omit [T2Space M] in
/-- Definitional unfolding of `covDerivH` to `TauCeti.Manifold.covDerivEndo`. -/
theorem covDerivH_def (h : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x)
    (X Y : Π x : M, TangentSpace I x) (x : M) :
    covDerivH h X Y x = TauCeti.Manifold.covDerivEndo h x (X x) (Y x) := rfl

end FiniteDimContactRecalls

end Papers.arxiv_2303_10159

end
