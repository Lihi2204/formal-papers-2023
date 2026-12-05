module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mobin Ahmad, Gazala, Mohd Bila, "A note on
   $LP$-Kenmotsu manifolds admitting Ricci-Yamabe solitons", arXiv:2301.02632 (v1),
   https://arxiv.org/abs/2301.02632. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Lorentzian.Basic
public import PaperLib.Geometry.PseudoRiemannian.Soliton

/-!
# Lorentzian Almost Paracontact Metric Structures, LP-Kenmotsu Manifolds, and Ricci-Yamabe Solitons

Core definitions and basic pointwise/bundle API for Lorentzian almost paracontact metric
manifolds, Lorentzian para-Kenmotsu ($LP$-Kenmotsu) manifolds, $\nu$-Einstein manifolds, and
Ricci-Yamabe / gradient Ricci-Yamabe solitons on smooth Lorentzian manifolds.

## Main declarations

- `Papers.arxiv_2301_02632.LorentzianAlmostParacontactMetric`: smooth structure `(φ, ζ, ν)`
  compatible with a Lorentzian metric `g` (`TauCeti.Manifold.ContMDiffNondegenerateMetric`).
- `Papers.arxiv_2301_02632.LorentzianAlmostParacontactMetric.IsLPKenmotsu`: the $LP$-Kenmotsu
  covariant-derivative condition `(∇_E φ) F = -g(φ E, F) ζ - ν(F) φ E`.
- `Papers.arxiv_2301_02632.LorentzianAlmostParacontactMetric.IsNuEinstein` and
  `HasCanonicalRicciForm`: $\nu$-Einstein Ricci curvature and its scalar-curvature form.
- `Papers.arxiv_2301_02632.IsRicciYamabeSoliton` and `IsGradientRicciYamabeSoliton`:
  Ricci-Yamabe and gradient Ricci-Yamabe soliton predicates of type `(σ, ρ)` with constant `Λ`.

## Source correspondence

- `main.tex` (`arXiv:2301.02632v1`):
  - Section 1 (`(1.1)`, `(1.2)`) and Section 4 (`(4.1)`):
    `IsRicciYamabeSoliton`, `IsGradientRicciYamabeSoliton`.
  - Section 2 (`(2.1)`–`(2.6)`): `LorentzianAlmostParacontactMetric`.
  - Definition 2.1 (`(2.9)`): `LorentzianAlmostParacontactMetric.IsLPKenmotsu`.
  - Definition 2.2 (`(2.18)`): `LorentzianAlmostParacontactMetric.IsNuEinstein`.
  - Remark 2.3 (`(2.19)`): `LorentzianAlmostParacontactMetric.HasCanonicalRicciForm`.
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold VectorField
open scoped ContDiff Manifold Topology

noncomputable section

namespace Papers.arxiv_2301_02632

section StructureDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A smooth **Lorentzian almost paracontact metric structure** `(φ, ζ, ν)` on a smooth
manifold `M` equipped with a Lorentzian metric `g` of spatial dimension `m` (signature `(m, 1)`),
satisfying `ν(ζ) + 1 = 0`, `φ² E = E + ν(E) ζ`, `φ ζ = 0`, `ν(φ E) = 0`,
`g(φ E, φ F) = g(E, F) + ν(E) ν(F)`, `g(E, ζ) = ν(E)`, and `g(E, φ F) = g(F, φ E)`. -/
structure LorentzianAlmostParacontactMetric {m : ℕ}
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M))
    (hlor : TauCeti.Manifold.IsLorentzianMetric m g) where
  /-- The `(1, 1)`-tensor field `φ` as a smooth section of `Hom(TM, TM)`. -/
  φ : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x
  /-- Smoothness of the `(1, 1)`-tensor field `φ`. -/
  contMDiff_φ :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞ (fun x ↦ TotalSpace.mk' (E →L[ℝ] E) x (φ x))
  /-- The characteristic timelike vector field `ζ`. -/
  ζ : Π x : M, TangentSpace I x
  /-- Smoothness of the characteristic vector field `ζ`. -/
  contMDiff_ζ : CMDiff ∞ (T% ζ)
  /-- The characteristic `1`-form `ν` as a smooth section of `T*M`. -/
  ν : Π x : M, TangentSpace I x →L[ℝ] ℝ
  /-- Smoothness of the characteristic `1`-form `ν`. -/
  contMDiff_ν :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ) x (ν x))
  /-- Normalization `ν(ζ) + 1 = 0`. -/
  nu_zeta_add_one : ∀ x : M, ν x (ζ x) + 1 = 0
  /-- Almost paracontact involution `φ(φ u) = u + ν(u) • ζ`. -/
  phi_phi : ∀ (x : M) (u : TangentSpace I x), φ x (φ x u) = u + ν x u • ζ x
  /-- `φ` annihilates `ζ`. -/
  phi_zeta : ∀ x : M, φ x (ζ x) = 0
  /-- `ν` annihilates the image of `φ`. -/
  nu_phi : ∀ (x : M) (u : TangentSpace I x), ν x (φ x u) = 0
  /-- Metric compatibility `g(φ u, φ v) = g(u, v) + ν(u) ν(v)`. -/
  g_phi_phi : ∀ (x : M) (u v : TangentSpace I x),
    g x (φ x u) (φ x v) = g x u v + ν x u * ν x v
  /-- Metric duality `g(u, ζ) = ν(u)`. -/
  g_zeta_right : ∀ (x : M) (u : TangentSpace I x), g x u (ζ x) = ν x u
  /-- Self-adjointness `g(u, φ v) = g(v, φ u)` of `φ` with respect to `g`. -/
  g_phi_comm : ∀ (x : M) (u v : TangentSpace I x), g x u (φ x v) = g x v (φ x u)

namespace LorentzianAlmostParacontactMetric

section BasicAPI

variable {m : ℕ}
  {g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)}
  {hlor : TauCeti.Manifold.IsLorentzianMetric m g}

/-- Extensionality for `LorentzianAlmostParacontactMetric`. -/
@[ext]
theorem ext {S₁ S₂ : LorentzianAlmostParacontactMetric g hlor}
    (hφ : S₁.φ = S₂.φ) (hζ : S₁.ζ = S₂.ζ) (hν : S₁.ν = S₂.ν) : S₁ = S₂ := by
  cases S₁; cases S₂; simp only [mk.injEq]; exact ⟨hφ, hζ, hν⟩

variable (S : LorentzianAlmostParacontactMetric g hlor)

/-- Normalization `ν(ζ) = -1`. -/
@[simp, grind =]
theorem nu_zeta (x : M) : S.ν x (S.ζ x) = -1 := by
  linarith [S.nu_zeta_add_one x]

/-- Pointwise evaluation of `φ ∘ φ`. -/
@[simp, grind =]
theorem phi_apply_phi (x : M) (u : TangentSpace I x) :
    S.φ x (S.φ x u) = u + S.ν x u • S.ζ x :=
  S.phi_phi x u

/-- Pointwise annihilation `φ(ζ) = 0`. -/
@[simp, grind =]
theorem phi_apply_zeta (x : M) : S.φ x (S.ζ x) = 0 :=
  S.phi_zeta x

/-- Pointwise annihilation `ν(φ u) = 0`. -/
@[simp, grind =]
theorem nu_apply_phi (x : M) (u : TangentSpace I x) : S.ν x (S.φ x u) = 0 :=
  S.nu_phi x u

/-- Pointwise metric duality `g(u, ζ) = ν(u)`. -/
@[simp, grind =]
theorem g_apply_zeta_right (x : M) (u : TangentSpace I x) : g x u (S.ζ x) = S.ν x u :=
  S.g_zeta_right x u

/-- Pointwise metric duality `g(ζ, u) = ν(u)`. -/
@[simp, grind =]
theorem g_apply_zeta_left (x : M) (u : TangentSpace I x) : g x (S.ζ x) u = S.ν x u := by
  rw [g.apply_comm, S.g_zeta_right]

/-- Unit timelike norm `g(ζ, ζ) = -1`. -/
theorem g_zeta_zeta (x : M) : g x (S.ζ x) (S.ζ x) = -1 := by
  rw [S.g_zeta_right, S.nu_zeta]

/-- `ζ` is a timelike vector field at every point. -/
theorem isTimelikeVector_zeta (x : M) :
    TauCeti.Manifold.IsTimelikeVector g (x := x) (S.ζ x) := by
  rw [TauCeti.Manifold.isTimelikeVector_iff, S.g_zeta_zeta]; norm_num

/-- Metric pairing `g(φ u, v) = g(u, φ v)`. -/
theorem g_phi_left (x : M) (u v : TangentSpace I x) :
    g x (S.φ x u) v = g x u (S.φ x v) := by
  rw [g.apply_comm x (S.φ x u) v, S.g_phi_comm]

end BasicAPI

section LPKenmotsuDef

variable [FiniteDimensional ℝ E] {m : ℕ}
  {g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)}
  {hlor : TauCeti.Manifold.IsLorentzianMetric m g}
  (S : LorentzianAlmostParacontactMetric g hlor)

/-- A Lorentzian almost paracontact metric structure `(φ, ζ, ν, g)` is a **Lorentzian
para-Kenmotsu ($LP$-Kenmotsu)** structure if `(∇_u φ)(v) = -g(φ u, v) ζ - ν(v) φ u` for all
tangent vectors `u, v`, where `∇` is the Levi-Civita connection of `g`. -/
def IsLPKenmotsu : Prop :=
  ∀ (x : M) (u v : TangentSpace I x),
    g.leviCivitaConnection.hom g.leviCivitaConnection S.φ x u v =
      -g x (S.φ x u) v • S.ζ x - S.ν x v • S.φ x u

/-- Unfolding lemma for `IsLPKenmotsu`. -/
theorem isLPKenmotsu_def :
    S.IsLPKenmotsu ↔
      ∀ (x : M) (u v : TangentSpace I x),
        g.leviCivitaConnection.hom g.leviCivitaConnection S.φ x u v =
          -g x (S.φ x u) v • S.ζ x - S.ν x v • S.φ x u := Iff.rfl

/-- Simp characterization of `IsLPKenmotsu`. -/
@[simp, grind =]
theorem isLPKenmotsu_iff :
    S.IsLPKenmotsu ↔
      ∀ (x : M) (u v : TangentSpace I x),
        g.leviCivitaConnection.hom g.leviCivitaConnection S.φ x u v =
          -g x (S.φ x u) v • S.ζ x - S.ν x v • S.φ x u := Iff.rfl

/-- Pointwise evaluation of the covariant derivative of `φ` on an $LP$-Kenmotsu manifold. -/
theorem IsLPKenmotsu.hom_phi {S : LorentzianAlmostParacontactMetric g hlor}
    (hS : S.IsLPKenmotsu) (x : M) (u v : TangentSpace I x) :
    g.leviCivitaConnection.hom g.leviCivitaConnection S.φ x u v =
      -g x (S.φ x u) v • S.ζ x - S.ν x v • S.φ x u :=
  hS x u v

end LPKenmotsuDef

section RicciForms

variable [FiniteDimensional ℝ E] [T2Space M] {m : ℕ}
  {g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)}
  {hlor : TauCeti.Manifold.IsLorentzianMetric m g}
  (S : LorentzianAlmostParacontactMetric g hlor)

/-- An $LP$-Kenmotsu manifold `(M, φ, ζ, ν, g)` is **`ν`-Einstein** if its Ricci tensor `S` is
not identically zero and satisfies `S(u, v) = a(x) g(u, v) + b(x) ν(u) ν(v)` for smooth functions
`a, b : M → ℝ`. -/
def IsNuEinstein : Prop :=
  (∃ (x : M) (u v : TangentSpace I x), g.leviCivitaConnection.ricciTensor x u v ≠ 0) ∧
    ∃ a b : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ a ∧ ContMDiff I 𝓘(ℝ) ∞ b ∧
      ∀ (x : M) (u v : TangentSpace I x),
        g.leviCivitaConnection.ricciTensor x u v = a x * g x u v + b x * S.ν x u * S.ν x v

/-- Unfolding lemma for `IsNuEinstein`. -/
theorem isNuEinstein_def :
    S.IsNuEinstein ↔
      (∃ (x : M) (u v : TangentSpace I x), g.leviCivitaConnection.ricciTensor x u v ≠ 0) ∧
        ∃ a b : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ a ∧ ContMDiff I 𝓘(ℝ) ∞ b ∧
          ∀ (x : M) (u v : TangentSpace I x),
            g.leviCivitaConnection.ricciTensor x u v =
              a x * g x u v + b x * S.ν x u * S.ν x v := Iff.rfl

/-- An $LP$-Kenmotsu manifold `(M, φ, ζ, ν, g)` of dimension `n = finrank ℝ E` has the
**canonical $\nu$-Einstein Ricci form** if
`Ric(u, v) = (r / (n - 1) - 1) g(u, v) + (r / (n - 1) - n) ν(u) ν(v)` everywhere. -/
def HasCanonicalRicciForm : Prop :=
  let n : ℝ := (Module.finrank ℝ E : ℝ)
  ∀ (x : M) (u v : TangentSpace I x),
    let r : ℝ := g.scalarCurvature g.leviCivitaConnection x
    g.leviCivitaConnection.ricciTensor x u v =
      (r / (n - 1) - 1) * g x u v + (r / (n - 1) - n) * S.ν x u * S.ν x v

/-- Unfolding lemma for `HasCanonicalRicciForm`. -/
theorem hasCanonicalRicciForm_def :
    S.HasCanonicalRicciForm ↔
      let n : ℝ := (Module.finrank ℝ E : ℝ)
      ∀ (x : M) (u v : TangentSpace I x),
        let r : ℝ := g.scalarCurvature g.leviCivitaConnection x
        g.leviCivitaConnection.ricciTensor x u v =
          (r / (n - 1) - 1) * g x u v + (r / (n - 1) - n) * S.ν x u * S.ν x v := Iff.rfl

/-- Pointwise evaluation of `HasCanonicalRicciForm`. -/
theorem HasCanonicalRicciForm.ricciTensor_eq {S : LorentzianAlmostParacontactMetric g hlor}
    (hRic : S.HasCanonicalRicciForm) (x : M) (u v : TangentSpace I x) :
    let n : ℝ := (Module.finrank ℝ E : ℝ)
    let r : ℝ := g.scalarCurvature g.leviCivitaConnection x
    g.leviCivitaConnection.ricciTensor x u v =
      (r / (n - 1) - 1) * g x u v + (r / (n - 1) - n) * S.ν x u * S.ν x v :=
  hRic x u v

end RicciForms

end LorentzianAlmostParacontactMetric

end StructureDefs

section SolitonDefinitions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M))

/-- `(g, K, Λ, σ, ρ)` is a **Ricci-Yamabe soliton** of type `(σ, ρ)` on `(M, g)` if `K` is `C^∞`
and `𝓛_K g + 2 σ Ric + (2 Λ - ρ r) g = 0` everywhere, where `r` is the scalar curvature. -/
def IsRicciYamabeSoliton (K : Π x : M, TangentSpace I x) (Λ σ ρ : ℝ) : Prop :=
  CMDiff ∞ (T% K) ∧ ∀ (x : M) (u v : TangentSpace I x),
    g.lieDerivMetric g.leviCivitaConnection K x u v +
      2 * σ * g.leviCivitaConnection.ricciTensor x u v +
      (2 * Λ - ρ * g.scalarCurvature g.leviCivitaConnection x) * g x u v = 0

/-- Unfolding lemma for `IsRicciYamabeSoliton`. -/
theorem isRicciYamabeSoliton_def (K : Π x : M, TangentSpace I x) (Λ σ ρ : ℝ) :
    IsRicciYamabeSoliton g K Λ σ ρ ↔
      CMDiff ∞ (T% K) ∧ ∀ (x : M) (u v : TangentSpace I x),
        g.lieDerivMetric g.leviCivitaConnection K x u v +
          2 * σ * g.leviCivitaConnection.ricciTensor x u v +
          (2 * Λ - ρ * g.scalarCurvature g.leviCivitaConnection x) * g x u v = 0 := Iff.rfl

/-- Simp characterization of `IsRicciYamabeSoliton`. -/
@[simp, grind =]
theorem isRicciYamabeSoliton_iff (K : Π x : M, TangentSpace I x) (Λ σ ρ : ℝ) :
    IsRicciYamabeSoliton g K Λ σ ρ ↔
      CMDiff ∞ (T% K) ∧ ∀ (x : M) (u v : TangentSpace I x),
        g.lieDerivMetric g.leviCivitaConnection K x u v +
          2 * σ * g.leviCivitaConnection.ricciTensor x u v +
          (2 * Λ - ρ * g.scalarCurvature g.leviCivitaConnection x) * g x u v = 0 := Iff.rfl

/-- Smoothness of the soliton vector field of a Ricci-Yamabe soliton. -/
theorem IsRicciYamabeSoliton.contMDiff
    {g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)}
    {K : Π x : M, TangentSpace I x} {Λ σ ρ : ℝ}
    (hsol : IsRicciYamabeSoliton g K Λ σ ρ) : CMDiff ∞ (T% K) := hsol.1

/-- Pointwise tensor equation of a Ricci-Yamabe soliton. -/
theorem IsRicciYamabeSoliton.soliton_eq
    {g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)}
    {K : Π x : M, TangentSpace I x} {Λ σ ρ : ℝ}
    (hsol : IsRicciYamabeSoliton g K Λ σ ρ) (x : M) (u v : TangentSpace I x) :
    g.lieDerivMetric g.leviCivitaConnection K x u v +
      2 * σ * g.leviCivitaConnection.ricciTensor x u v +
      (2 * Λ - ρ * g.scalarCurvature g.leviCivitaConnection x) * g x u v = 0 := hsol.2 x u v

/-- `(g, v, Λ, σ, ρ)` is a **gradient Ricci-Yamabe soliton** of type `(σ, ρ)` on `(M, g)` if
`v : M → ℝ` is `C^∞` and `Hess_g v + σ Ric + (Λ - ρ r / 2) g = 0` everywhere. -/
def IsGradientRicciYamabeSoliton (v : M → ℝ) (Λ σ ρ : ℝ) : Prop :=
  ContMDiff I 𝓘(ℝ) ∞ v ∧ ∀ (x : M) (u w : TangentSpace I x),
    g.hessian v x u w + σ * g.leviCivitaConnection.ricciTensor x u w +
      (Λ - ρ * g.scalarCurvature g.leviCivitaConnection x / 2) * g x u w = 0

/-- Unfolding lemma for `IsGradientRicciYamabeSoliton`. -/
theorem isGradientRicciYamabeSoliton_def (v : M → ℝ) (Λ σ ρ : ℝ) :
    IsGradientRicciYamabeSoliton g v Λ σ ρ ↔
      ContMDiff I 𝓘(ℝ) ∞ v ∧ ∀ (x : M) (u w : TangentSpace I x),
        g.hessian v x u w + σ * g.leviCivitaConnection.ricciTensor x u w +
          (Λ - ρ * g.scalarCurvature g.leviCivitaConnection x / 2) * g x u w = 0 := Iff.rfl

/-- Simp characterization of `IsGradientRicciYamabeSoliton`. -/
@[simp, grind =]
theorem isGradientRicciYamabeSoliton_iff (v : M → ℝ) (Λ σ ρ : ℝ) :
    IsGradientRicciYamabeSoliton g v Λ σ ρ ↔
      ContMDiff I 𝓘(ℝ) ∞ v ∧ ∀ (x : M) (u w : TangentSpace I x),
        g.hessian v x u w + σ * g.leviCivitaConnection.ricciTensor x u w +
          (Λ - ρ * g.scalarCurvature g.leviCivitaConnection x / 2) * g x u w = 0 := Iff.rfl

/-- Smoothness of the potential function of a gradient Ricci-Yamabe soliton. -/
theorem IsGradientRicciYamabeSoliton.contMDiff
    {g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)}
    {v : M → ℝ} {Λ σ ρ : ℝ}
    (hsol : IsGradientRicciYamabeSoliton g v Λ σ ρ) : ContMDiff I 𝓘(ℝ) ∞ v := hsol.1

/-- Pointwise tensor equation of a gradient Ricci-Yamabe soliton. -/
theorem IsGradientRicciYamabeSoliton.soliton_eq
    {g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)}
    {v : M → ℝ} {Λ σ ρ : ℝ}
    (hsol : IsGradientRicciYamabeSoliton g v Λ σ ρ) (x : M) (u w : TangentSpace I x) :
    g.hessian v x u w + σ * g.leviCivitaConnection.ricciTensor x u w +
      (Λ - ρ * g.scalarCurvature g.leviCivitaConnection x / 2) * g x u w = 0 := hsol.2 x u w

/-- A gradient Ricci-Yamabe soliton `(g, v, Λ, σ, ρ)` has soliton vector field
`K = grad_g v` satisfying `IsRicciYamabeSoliton g (lorentzGrad g v) Λ σ ρ`. -/
theorem isGradientRicciYamabeSoliton_iff_isRicciYamabeSoliton_lorentzGrad
    {v : M → ℝ} (hv : ContMDiff I 𝓘(ℝ) ∞ v) (Λ σ ρ : ℝ) :
    IsGradientRicciYamabeSoliton g v Λ σ ρ ↔
      IsRicciYamabeSoliton g (TauCeti.Manifold.lorentzGrad g v) Λ σ ρ := by
  rw [isGradientRicciYamabeSoliton_iff, isRicciYamabeSoliton_iff]
  refine ⟨fun ⟨_, h⟩ ↦ ⟨TauCeti.Manifold.contMDiff_lorentzGrad g hv, fun x u w ↦ ?_⟩,
    fun ⟨_, h⟩ ↦ ⟨hv, fun x u w ↦ ?_⟩⟩
  · linarith [g.lieDerivMetric_lorentzGrad_apply hv x u w, h x u w]
  · linarith [g.lieDerivMetric_lorentzGrad_apply hv x u w, h x u w]

/-- Specialization `(σ, ρ) = (1, 1)` of `IsGradientRicciYamabeSoliton` coincides with
`TauCeti.Manifold.ContMDiffNondegenerateMetric.IsGradientEinsteinSoliton` (note sign convention
`Λ - r / 2` in `IsGradientEinsteinSoliton`). -/
theorem isGradientRicciYamabeSoliton_one_one_iff (v : M → ℝ) (Λ : ℝ) :
    IsGradientRicciYamabeSoliton g v Λ 1 1 ↔ g.IsGradientEinsteinSoliton v Λ := by
  rw [isGradientRicciYamabeSoliton_iff, g.isGradientEinsteinSoliton_iff]
  refine and_congr_right fun _ ↦ forall₃_congr fun x u w ↦ ?_
  constructor <;> intro h <;> linarith

end SolitonDefinitions

end Papers.arxiv_2301_02632
