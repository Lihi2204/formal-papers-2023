module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radek Suchánek, Stanislav Hronek,
   "Pseudo-Riemannian and Hessian Geometry Related to Monge-Amp\`ere Structures",
   arXiv:2305.03579, https://arxiv.org/abs/2305.03579, DOI:
   https://doi.org/10.5817/AM2022-5-329. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import TauCeti.Analysis.Normed.Module.FiniteDimension
public import TauCeti.Geometry.Manifold.DifferentialForm.Interior
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Basic
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Liouville

import TauCeti.Geometry.Symplectic.Manifold.Volume
import TauCeti.Topology.Algebra.Module.Alternating.TopDegree
import TauCeti.Topology.Algebra.Module.Alternating.Wedge.TwoForm

/-!
# Intrinsic Monge-Ampère Structures, Pfaffian, and Lychagin-Rubtsov Bilinear Forms

Formalizes the intrinsic coordinate-free foundations in Section 1 and Section 3 of
`main.tex` (`arXiv:2305.03579`): symplectic Monge-Ampère
structures $(\Omega, \alpha)$ on $T^* M$ over a smooth $2$-manifold $M$, the intrinsic Pfaffian
function and non-degeneracy predicate, the differential section $df \colon M \to T^* M$ and
Monge-Ampère equation $(df)^* \alpha = 0$, the intrinsic Lychagin-Rubtsov symmetric bilinear form
$g_\alpha$ on $T^* M$, and its section pullback $(df)^* g_\alpha$ on $M$.

## Main declarations

- `Papers.arxiv_2305_03579.IsMongeAmpereStructure`,
  `Papers.arxiv_2305_03579.HasPfaffian`,
  `Papers.arxiv_2305_03579.pfaffian`,
  `Papers.arxiv_2305_03579.hasPfaffian_pfaffian`,
  `Papers.arxiv_2305_03579.IsNonDegenerateMA`: intrinsic Monge-Ampère condition
  $\Omega \wedge \alpha = 0$, Pfaffian relation $\alpha \wedge \alpha = \mathrm{Pf}(\alpha)\,
  \Omega \wedge \Omega$, canonical Pfaffian function on $T^* M$, and non-degeneracy.
- `Papers.arxiv_2305_03579.dfSection`, `Papers.arxiv_2305_03579.contMDiff_dfSection`,
  `Papers.arxiv_2305_03579.SatisfiesMongeAmpereEq`: the smooth differential section
  $df \colon M \to T^* M$ and Monge-Ampère PDE $(df)^* \alpha = 0$.
- `Papers.arxiv_2305_03579.wedge_symplecticForm_self_ne_zero`: nowhere-vanishing of
  $\Omega \wedge \Omega$ on $T^* M$ for any finite-dimensional $2$-manifold $M$.
- `Papers.arxiv_2305_03579.IsLychaginRubtsovForm`,
  `Papers.arxiv_2305_03579.lrPointwiseForm`,
  `Papers.arxiv_2305_03579.lychaginRubtsovBilin`,
  `Papers.arxiv_2305_03579.isLychaginRubtsovForm_lychaginRubtsovBilin`,
  `Papers.arxiv_2305_03579.lychaginRubtsovBilin_symm`,
  `Papers.arxiv_2305_03579.lychaginRubtsovBilinForm`: the intrinsic Lychagin-Rubtsov symmetric
  continuous bilinear form $g_\alpha$ on each tangent space of $T^* M$.
- `Papers.arxiv_2305_03579.pullbackLRBilin`,
  `Papers.arxiv_2305_03579.pullbackLRBilinForm`,
  `Papers.arxiv_2305_03579.pullbackLRBilin_symm`: the intrinsic pullback symmetric bilinear form
  $(df)^* g_\alpha$ on $M$ along $df \colon M \to T^* M$.

## Source correspondence

- `main.tex` (`arXiv:2305.03579`):
  - Section 1: `IsMongeAmpereStructure`.
  - Section 1: `dfSection`, `contMDiff_dfSection`,
    `SatisfiesMongeAmpereEq`.
  - Section 1: `HasPfaffian`, `pfaffian`, `hasPfaffian_pfaffian`,
    `IsNonDegenerateMA`.
  - Section 1: `IsLychaginRubtsovForm`, `lychaginRubtsovBilin`,
    `isLychaginRubtsovForm_lychaginRubtsovBilin`, `lychaginRubtsovBilin_symm`,
    `lychaginRubtsovBilinForm`.
  - Section 3 preamble (`(\mathrm{d}f)^* g_\alpha`): `pullbackLRBilin`, `pullbackLRBilinForm`,
    `pullbackLRBilin_symm`.

## Formalization Notes

None.
-/

public section

open Bundle Manifold
open scoped ContDiff Manifold

namespace Papers.arxiv_2305_03579

noncomputable section

section Intrinsic

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Symplectic Monge–Ampère condition on `T* M`: `ω ∧ α = 0`, where `ω` is the canonical
symplectic form `TauCeti.CotangentBundle.symplecticForm I M`. -/
def IsMongeAmpereStructure
    (α : TauCeti.SmoothTwoForm (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (TauCeti.CotangentBundle I M)) :
    Prop :=
  TauCeti.SmoothForm.wedge (TauCeti.CotangentBundle.symplecticForm I M) α = 0

/-- Definitional unfolding of `IsMongeAmpereStructure`. -/
theorem isMongeAmpereStructure_def
    (α : TauCeti.SmoothTwoForm (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (TauCeti.CotangentBundle I M)) :
    IsMongeAmpereStructure α =
      (TauCeti.SmoothForm.wedge (TauCeti.CotangentBundle.symplecticForm I M) α = 0) := by rfl

/-- Characterization of `IsMongeAmpereStructure`. -/
theorem isMongeAmpereStructure_iff
    (α : TauCeti.SmoothTwoForm (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (TauCeti.CotangentBundle I M)) :
    IsMongeAmpereStructure α ↔
      TauCeti.SmoothForm.wedge (TauCeti.CotangentBundle.symplecticForm I M) α = 0 := by rfl

/-- The Pfaffian relation `α ∧ α = pf • (ω ∧ ω)` on `T* M`. -/
def HasPfaffian
    (α : TauCeti.SmoothTwoForm (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (TauCeti.CotangentBundle I M))
    (pf : TauCeti.CotangentBundle I M → ℝ) : Prop :=
  ∀ z : TauCeti.CotangentBundle I M, (TauCeti.SmoothForm.wedge α α).1 z =
    pf z • (TauCeti.SmoothForm.wedge (TauCeti.CotangentBundle.symplecticForm I M)
      (TauCeti.CotangentBundle.symplecticForm I M)).1 z

/-- Definitional unfolding of `HasPfaffian`. -/
theorem hasPfaffian_def
    (α : TauCeti.SmoothTwoForm (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (TauCeti.CotangentBundle I M))
    (pf : TauCeti.CotangentBundle I M → ℝ) :
    HasPfaffian α pf = (∀ z : TauCeti.CotangentBundle I M,
      (TauCeti.SmoothForm.wedge α α).1 z = pf z • (TauCeti.SmoothForm.wedge
        (TauCeti.CotangentBundle.symplecticForm I M)
        (TauCeti.CotangentBundle.symplecticForm I M)).1 z) := by rfl

/-- Characterization of `HasPfaffian`. -/
theorem hasPfaffian_iff
    (α : TauCeti.SmoothTwoForm (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (TauCeti.CotangentBundle I M))
    (pf : TauCeti.CotangentBundle I M → ℝ) :
    HasPfaffian α pf ↔ ∀ z : TauCeti.CotangentBundle I M,
      (TauCeti.SmoothForm.wedge α α).1 z = pf z • (TauCeti.SmoothForm.wedge
        (TauCeti.CotangentBundle.symplecticForm I M)
        (TauCeti.CotangentBundle.symplecticForm I M)).1 z := by rfl

/-- Non-degeneracy of a Monge–Ampère structure via non-vanishing Pfaffian. -/
def IsNonDegenerateMA
    (α : TauCeti.SmoothTwoForm (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (TauCeti.CotangentBundle I M))
    (pf : TauCeti.CotangentBundle I M → ℝ) : Prop :=
  HasPfaffian α pf ∧ ∀ z, pf z ≠ 0

/-- Definitional unfolding of `IsNonDegenerateMA`. -/
theorem isNonDegenerateMA_def
    (α : TauCeti.SmoothTwoForm (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (TauCeti.CotangentBundle I M))
    (pf : TauCeti.CotangentBundle I M → ℝ) :
    IsNonDegenerateMA α pf = (HasPfaffian α pf ∧ ∀ z, pf z ≠ 0) := by rfl

/-- Characterization of `IsNonDegenerateMA`. -/
theorem isNonDegenerateMA_iff
    (α : TauCeti.SmoothTwoForm (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (TauCeti.CotangentBundle I M))
    (pf : TauCeti.CotangentBundle I M → ℝ) :
    IsNonDegenerateMA α pf ↔ HasPfaffian α pf ∧ ∀ z, pf z ≠ 0 := by rfl

/-- The differential section `df : M → T* M` of a smooth real-valued function `f` on `M`. -/
def dfSection (f : C^∞⟮I, M; ℝ⟯) : M → TauCeti.CotangentBundle I M :=
  fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ) x
    (TauCeti.SmoothForm.degreeOneEquiv
      (TauCeti.mextDerivₗ I 0 (TauCeti.SmoothForm.ofFunction (I := I) f)) x)

/-- Smoothness of the differential section `df : M → T* M`. -/
theorem contMDiff_dfSection (f : C^∞⟮I, M; ℝ⟯) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (dfSection f) := by
  exact (TauCeti.SmoothForm.degreeOneEquiv
    (TauCeti.mextDerivₗ I 0 (TauCeti.SmoothForm.ofFunction (I := I) f))).contMDiff

@[simp]
theorem dfSection_proj (f : C^∞⟮I, M; ℝ⟯) (x : M) : (dfSection f x).proj = x := by rfl

/-- Evaluation of the covector component `(dfSection f x).2` on a tangent vector `v`. -/
theorem dfSection_snd_apply (f : C^∞⟮I, M; ℝ⟯) (x : M) (v : TangentSpace I x) :
    (dfSection f x).2 v = mfderiv I 𝓘(ℝ, ℝ) f x v := by
  change (TauCeti.SmoothForm.degreeOneEquiv
    (TauCeti.mextDerivₗ I 0 (TauCeti.SmoothForm.ofFunction (I := I) f)) x) v = _
  rw [TauCeti.SmoothForm.degreeOneEquiv_apply_apply_vec, TauCeti.mextDerivₗ_apply,
    TauCeti.SmoothForm.coe_ofFunction, TauCeti.mextDeriv_ofFunction_apply]

/-- The Monge–Ampère equation `(df)^* α = 0` for a smooth function `f : M → ℝ`. -/
def SatisfiesMongeAmpereEq
    (α : TauCeti.SmoothTwoForm (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (TauCeti.CotangentBundle I M))
    (f : C^∞⟮I, M; ℝ⟯) : Prop :=
  TauCeti.SmoothForm.mpullback (dfSection f) (contMDiff_dfSection f) α = 0

/-- Definitional unfolding of `SatisfiesMongeAmpereEq`. -/
theorem satisfiesMongeAmpereEq_def
    (α : TauCeti.SmoothTwoForm (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (TauCeti.CotangentBundle I M))
    (f : C^∞⟮I, M; ℝ⟯) :
    SatisfiesMongeAmpereEq α f =
      (TauCeti.SmoothForm.mpullback (dfSection f) (contMDiff_dfSection f) α = 0) := by rfl

/-- Characterization of `SatisfiesMongeAmpereEq`. -/
theorem satisfiesMongeAmpereEq_iff
    (α : TauCeti.SmoothTwoForm (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (TauCeti.CotangentBundle I M))
    (f : C^∞⟮I, M; ℝ⟯) :
    SatisfiesMongeAmpereEq α f ↔
      TauCeti.SmoothForm.mpullback (dfSection f) (contMDiff_dfSection f) α = 0 := by rfl

/-- Intrinsic Lychagin–Rubtsov bilinear form relation on `T* M`:
`g z X Y • (ω ∧ ω) z = 2 • ((ι_X α ∧ ι_Y ω + ι_Y α ∧ ι_X ω) ∧ π^* vol) z`. -/
def IsLychaginRubtsovForm
    (α : TauCeti.SmoothTwoForm (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (TauCeti.CotangentBundle I M))
    (vol : TauCeti.SmoothTwoForm I M)
    (g : (z : TauCeti.CotangentBundle I M) →
      TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z →
      TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z → ℝ) : Prop :=
  ∀ (z : TauCeti.CotangentBundle I M)
    (X Y : (z' : TauCeti.CotangentBundle I M) →
      TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z'),
    let piVol := (TauCeti.SmoothForm.mpullback
      (TotalSpace.proj : TauCeti.CotangentBundle I M → M)
      (Bundle.contMDiff_proj _) vol).1
    let lhs := TauCeti.RoughForm.wedge (TauCeti.RoughForm.interior X α.1)
      (TauCeti.RoughForm.interior Y (TauCeti.CotangentBundle.symplecticForm I M).1)
    let rhs := TauCeti.RoughForm.wedge (TauCeti.RoughForm.interior Y α.1)
      (TauCeti.RoughForm.interior X (TauCeti.CotangentBundle.symplecticForm I M).1)
    g z (X z) (Y z) • (TauCeti.SmoothForm.wedge (TauCeti.CotangentBundle.symplecticForm I M)
      (TauCeti.CotangentBundle.symplecticForm I M)).1 z =
      (2 : ℝ) • (TauCeti.RoughForm.wedge (lhs + rhs) piVol) z

/-- Definitional unfolding of `IsLychaginRubtsovForm`. -/
theorem isLychaginRubtsovForm_def
    (α : TauCeti.SmoothTwoForm (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (TauCeti.CotangentBundle I M))
    (vol : TauCeti.SmoothTwoForm I M)
    (g : (z : TauCeti.CotangentBundle I M) →
      TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z →
      TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z → ℝ) :
    IsLychaginRubtsovForm α vol g = (∀ (z : TauCeti.CotangentBundle I M)
      (X Y : (z' : TauCeti.CotangentBundle I M) →
        TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z'),
      let piVol := (TauCeti.SmoothForm.mpullback
        (TotalSpace.proj : TauCeti.CotangentBundle I M → M)
        (Bundle.contMDiff_proj _) vol).1
      let lhs := TauCeti.RoughForm.wedge (TauCeti.RoughForm.interior X α.1)
        (TauCeti.RoughForm.interior Y (TauCeti.CotangentBundle.symplecticForm I M).1)
      let rhs := TauCeti.RoughForm.wedge (TauCeti.RoughForm.interior Y α.1)
        (TauCeti.RoughForm.interior X (TauCeti.CotangentBundle.symplecticForm I M).1)
      g z (X z) (Y z) • (TauCeti.SmoothForm.wedge (TauCeti.CotangentBundle.symplecticForm I M)
        (TauCeti.CotangentBundle.symplecticForm I M)).1 z =
        (2 : ℝ) • (TauCeti.RoughForm.wedge (lhs + rhs) piVol) z) := by rfl

/-- Characterization of `IsLychaginRubtsovForm`. -/
theorem isLychaginRubtsovForm_iff
    (α : TauCeti.SmoothTwoForm (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (TauCeti.CotangentBundle I M))
    (vol : TauCeti.SmoothTwoForm I M)
    (g : (z : TauCeti.CotangentBundle I M) →
      TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z →
      TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z → ℝ) :
    IsLychaginRubtsovForm α vol g ↔ ∀ (z : TauCeti.CotangentBundle I M)
      (X Y : (z' : TauCeti.CotangentBundle I M) →
        TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z'),
      let piVol := (TauCeti.SmoothForm.mpullback
        (TotalSpace.proj : TauCeti.CotangentBundle I M → M)
        (Bundle.contMDiff_proj _) vol).1
      let lhs := TauCeti.RoughForm.wedge (TauCeti.RoughForm.interior X α.1)
        (TauCeti.RoughForm.interior Y (TauCeti.CotangentBundle.symplecticForm I M).1)
      let rhs := TauCeti.RoughForm.wedge (TauCeti.RoughForm.interior Y α.1)
        (TauCeti.RoughForm.interior X (TauCeti.CotangentBundle.symplecticForm I M).1)
      g z (X z) (Y z) • (TauCeti.SmoothForm.wedge (TauCeti.CotangentBundle.symplecticForm I M)
        (TauCeti.CotangentBundle.symplecticForm I M)).1 z =
        (2 : ℝ) • (TauCeti.RoughForm.wedge (lhs + rhs) piVol) z := by rfl

/-- The Lychagin–Rubtsov defining right-hand side is symmetric in `X` and `Y`, so whenever
`(ω ∧ ω) z ≠ 0`, any `g` satisfying `IsLychaginRubtsovForm` is symmetric at `z`. -/
theorem IsLychaginRubtsovForm.symm
    {α : TauCeti.SmoothTwoForm (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (TauCeti.CotangentBundle I M)}
    {vol : TauCeti.SmoothTwoForm I M}
    {g : (z : TauCeti.CotangentBundle I M) →
      TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z →
      TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z → ℝ}
    (hg : IsLychaginRubtsovForm α vol g) {z : TauCeti.CotangentBundle I M}
    (hω : (TauCeti.SmoothForm.wedge
      (TauCeti.CotangentBundle.symplecticForm I M)
      (TauCeti.CotangentBundle.symplecticForm I M)).1 z ≠ 0)
    (u v : TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z) :
    g z u v = g z v u := by
  classical
  let X : (z' : TauCeti.CotangentBundle I M) → TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z' :=
    fun z' ↦ if h : z' = z then h ▸ u else 0
  let Y : (z' : TauCeti.CotangentBundle I M) → TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z' :=
    fun z' ↦ if h : z' = z then h ▸ v else 0
  have hXz : X z = u := by simp [X]
  have hYz : Y z = v := by simp [Y]
  have h1 := hg z X Y
  have h2 := hg z Y X
  rw [hXz, hYz] at h1 h2
  have hadd : (TauCeti.RoughForm.wedge (TauCeti.RoughForm.interior Y α.1)
        (TauCeti.RoughForm.interior X
          (TauCeti.CotangentBundle.symplecticForm I M).1) +
      TauCeti.RoughForm.wedge (TauCeti.RoughForm.interior X α.1)
        (TauCeti.RoughForm.interior Y
          (TauCeti.CotangentBundle.symplecticForm I M).1)) =
      (TauCeti.RoughForm.wedge (TauCeti.RoughForm.interior X α.1)
        (TauCeti.RoughForm.interior Y
          (TauCeti.CotangentBundle.symplecticForm I M).1) +
      TauCeti.RoughForm.wedge (TauCeti.RoughForm.interior Y α.1)
        (TauCeti.RoughForm.interior X
          (TauCeti.CotangentBundle.symplecticForm I M).1)) :=
    add_comm _ _
  change g z u v • _ = (2 : ℝ) • TauCeti.RoughForm.wedge _ _ z at h1
  change g z v u • _ = (2 : ℝ) • TauCeti.RoughForm.wedge _ _ z at h2
  rw [hadd] at h2
  exact smul_left_injective ℝ hω (h1.trans h2.symm)

/-- Whenever `(ω ∧ ω) z ≠ 0`, `IsLychaginRubtsovForm` determines `g z u v` uniquely. -/
theorem IsLychaginRubtsovForm.unique
    {α : TauCeti.SmoothTwoForm (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (TauCeti.CotangentBundle I M)}
    {vol : TauCeti.SmoothTwoForm I M}
    {g₁ g₂ : (z : TauCeti.CotangentBundle I M) →
      TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z →
      TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z → ℝ}
    (hg₁ : IsLychaginRubtsovForm α vol g₁) (hg₂ : IsLychaginRubtsovForm α vol g₂)
    {z : TauCeti.CotangentBundle I M}
    (hω : (TauCeti.SmoothForm.wedge
      (TauCeti.CotangentBundle.symplecticForm I M)
      (TauCeti.CotangentBundle.symplecticForm I M)).1 z ≠ 0)
    (u v : TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z) :
    g₁ z u v = g₂ z u v := by
  classical
  let X : (z' : TauCeti.CotangentBundle I M) → TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z' :=
    fun z' ↦ if h : z' = z then h ▸ u else 0
  let Y : (z' : TauCeti.CotangentBundle I M) → TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z' :=
    fun z' ↦ if h : z' = z then h ▸ v else 0
  have hXz : X z = u := by simp [X]
  have hYz : Y z = v := by simp [Y]
  have h1 := hg₁ z X Y
  have h2 := hg₂ z X Y
  rw [hXz, hYz] at h1 h2
  exact smul_left_injective ℝ hω (h1.trans h2.symm)

/-- On any finite-dimensional `2`-manifold, `(ω ∧ ω) z ≠ 0` everywhere on `T* M`. -/
theorem wedge_symplecticForm_self_ne_zero [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E = 2) (z : TauCeti.CotangentBundle I M) :
    (TauCeti.SmoothForm.wedge
      (TauCeti.CotangentBundle.symplecticForm I M)
      (TauCeti.CotangentBundle.symplecticForm I M)).1 z ≠ 0 := by
  have hdim_cot : Module.finrank ℝ (E × (E →L[ℝ] ℝ)) = 2 * 2 := by
    rw [Module.finrank_prod, ContinuousLinearMap.dual_finrank_eq, hdim]
  have hvol := (TauCeti.CotangentBundle.isSymplectic_symplecticForm (I := I) (M := M)
    ).isNondegenerate.volumeForm_apply_ne_zero (n := 2) hdim_cot z
  intro hzero
  apply hvol
  rw [TauCeti.SmoothTwoForm.volumeForm_apply]
  have hw : ((TauCeti.CotangentBundle.symplecticForm I M).1 z).wedgePow 2 =
      (TauCeti.SmoothForm.wedge
        (TauCeti.CotangentBundle.symplecticForm I M)
        (TauCeti.CotangentBundle.symplecticForm I M)).1 z := by
    ext v
    rw [ContinuousAlternatingMap.wedgePow_succ, ContinuousAlternatingMap.wedgePow_succ,
      TauCeti.SmoothForm.coe_wedge, TauCeti.RoughForm.wedge_def,
      TauCeti.RoughForm.wedgeWith_apply']
    have hpow0 : (((TauCeti.CotangentBundle.symplecticForm I M).1 z).wedgePow 0) =
        ContinuousAlternatingMap.constOfIsEmpty ℝ _ (Fin 0) 1 := by
      ext w
      exact ContinuousAlternatingMap.wedgePow_zero_apply _ w
    rw [hpow0]
    have h1 : ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
        (ContinuousLinearMap.mul ℝ ℝ).continuous₂
        (ContinuousAlternatingMap.constOfIsEmpty ℝ
          (TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z) (Fin 0) (1 : ℝ))
        ((TauCeti.CotangentBundle.symplecticForm I M).1 z) =
        ((TauCeti.CotangentBundle.symplecticForm I M).1 z).compContinuousLinearMap
          (ContinuousLinearMap.id ℝ _) := by
      ext w
      rw [ContinuousAlternatingMap.pairedWedge_apply_zero_left]
      simp
    rw [h1]
    have hid : ((TauCeti.CotangentBundle.symplecticForm I M).1 z).compContinuousLinearMap
        (ContinuousLinearMap.id ℝ _) =
        (TauCeti.CotangentBundle.symplecticForm I M).1 z := by
      ext w
      rfl
    rw [hid]
  rw [hw, hzero, smul_zero]

/-- On any finite-dimensional `2`-manifold, `HasPfaffian` uniquely determines the Pfaffian
function. -/
theorem HasPfaffian.unique [FiniteDimensional ℝ E] (hdim : Module.finrank ℝ E = 2)
    {α : TauCeti.SmoothTwoForm (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (TauCeti.CotangentBundle I M)}
    {pf₁ pf₂ : TauCeti.CotangentBundle I M → ℝ}
    (h₁ : HasPfaffian α pf₁) (h₂ : HasPfaffian α pf₂) : pf₁ = pf₂ := by
  funext z
  exact smul_left_injective ℝ (wedge_symplecticForm_self_ne_zero hdim z)
    ((h₁ z).symm.trans (h₂ z))

/-- The pointwise alternating `4`-form `(ι_u α ∧ ι_v ω + ι_v α ∧ ι_u ω) ∧ π^* vol` at
`z : T* M`, built directly from tangent vectors `u, v` at `z`. -/
def lrPointwiseForm
    (α : TauCeti.SmoothTwoForm (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (TauCeti.CotangentBundle I M))
    (vol : TauCeti.SmoothTwoForm I M) (z : TauCeti.CotangentBundle I M)
    (u v : TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z) :
    TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z [⋀^Fin 4]→L[ℝ] ℝ :=
  let ωz := (TauCeti.CotangentBundle.symplecticForm I M).1 z
  let piVolz := (TauCeti.SmoothForm.mpullback
    (TotalSpace.proj : TauCeti.CotangentBundle I M → M) (Bundle.contMDiff_proj _) vol).1 z
  let μ := ContinuousLinearMap.mul ℝ ℝ
  let t₁ := ContinuousAlternatingMap.pairedWedge μ μ.continuous₂
    ((α.1 z).curryLeftTopological u) (ωz.curryLeftTopological v)
  let t₂ := ContinuousAlternatingMap.pairedWedge μ μ.continuous₂
    ((α.1 z).curryLeftTopological v) (ωz.curryLeftTopological u)
  ContinuousAlternatingMap.pairedWedge μ μ.continuous₂ (t₁ + t₂) piVolz

/-- Definitional unfolding of `lrPointwiseForm`. -/
theorem lrPointwiseForm_def
    (α : TauCeti.SmoothTwoForm (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (TauCeti.CotangentBundle I M))
    (vol : TauCeti.SmoothTwoForm I M) (z : TauCeti.CotangentBundle I M)
    (u v : TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z) :
    lrPointwiseForm α vol z u v = ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
      (ContinuousLinearMap.mul ℝ ℝ).continuous₂
      (ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
          (ContinuousLinearMap.mul ℝ ℝ).continuous₂ ((α.1 z).curryLeftTopological u)
          (((TauCeti.CotangentBundle.symplecticForm I M).1 z).curryLeftTopological v) +
        ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
          (ContinuousLinearMap.mul ℝ ℝ).continuous₂ ((α.1 z).curryLeftTopological v)
          (((TauCeti.CotangentBundle.symplecticForm I M).1 z).curryLeftTopological u))
      ((TauCeti.SmoothForm.mpullback
        (TotalSpace.proj : TauCeti.CotangentBundle I M → M)
        (Bundle.contMDiff_proj _) vol).1 z) := by rfl

/-- Symmetry of `lrPointwiseForm` in its two tangent-vector arguments. -/
theorem lrPointwiseForm_symm
    (α : TauCeti.SmoothTwoForm (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (TauCeti.CotangentBundle I M))
    (vol : TauCeti.SmoothTwoForm I M) (z : TauCeti.CotangentBundle I M)
    (u v : TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z) :
    lrPointwiseForm α vol z u v = lrPointwiseForm α vol z v u := by
  simp only [lrPointwiseForm_def]; congr 1; exact add_comm _ _

/-- Additivity of `lrPointwiseForm` in its first tangent-vector argument. -/
theorem lrPointwiseForm_add_left
    (α : TauCeti.SmoothTwoForm (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (TauCeti.CotangentBundle I M))
    (vol : TauCeti.SmoothTwoForm I M) (z : TauCeti.CotangentBundle I M)
    (u₁ u₂ v : TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z) :
    lrPointwiseForm α vol z (u₁ + u₂) v =
      lrPointwiseForm α vol z u₁ v + lrPointwiseForm α vol z u₂ v := by
  simp only [lrPointwiseForm_def, map_add, ContinuousAlternatingMap.pairedWedge_add_left,
    ContinuousAlternatingMap.pairedWedge_add_right]
  rw [add_add_add_comm]

/-- Homogeneity of `lrPointwiseForm` in its first tangent-vector argument. -/
theorem lrPointwiseForm_smul_left
    (α : TauCeti.SmoothTwoForm (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (TauCeti.CotangentBundle I M))
    (vol : TauCeti.SmoothTwoForm I M) (z : TauCeti.CotangentBundle I M)
    (c : ℝ) (u v : TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z) :
    lrPointwiseForm α vol z (c • u) v = c • lrPointwiseForm α vol z u v := by
  simp only [lrPointwiseForm_def, map_smul, ContinuousAlternatingMap.pairedWedge_smul_left,
    ContinuousAlternatingMap.pairedWedge_smul_right, ← smul_add]

/-- Additivity of `lrPointwiseForm` in its second tangent-vector argument. -/
theorem lrPointwiseForm_add_right
    (α : TauCeti.SmoothTwoForm (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (TauCeti.CotangentBundle I M))
    (vol : TauCeti.SmoothTwoForm I M) (z : TauCeti.CotangentBundle I M)
    (u v₁ v₂ : TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z) :
    lrPointwiseForm α vol z u (v₁ + v₂) =
      lrPointwiseForm α vol z u v₁ + lrPointwiseForm α vol z u v₂ := by
  rw [lrPointwiseForm_symm, lrPointwiseForm_add_left,
    lrPointwiseForm_symm α vol z v₁ u, lrPointwiseForm_symm α vol z v₂ u]

/-- Homogeneity of `lrPointwiseForm` in its second tangent-vector argument. -/
theorem lrPointwiseForm_smul_right
    (α : TauCeti.SmoothTwoForm (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (TauCeti.CotangentBundle I M))
    (vol : TauCeti.SmoothTwoForm I M) (z : TauCeti.CotangentBundle I M)
    (c : ℝ) (u v : TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z) :
    lrPointwiseForm α vol z u (c • v) = c • lrPointwiseForm α vol z u v := by
  rw [lrPointwiseForm_symm, lrPointwiseForm_smul_left, lrPointwiseForm_symm]

/-- Evaluation of `lrPointwiseForm` on four tangent vectors via the `2`-form wedge expansion. -/
theorem lrPointwiseForm_apply_finFour
    (α : TauCeti.SmoothTwoForm (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (TauCeti.CotangentBundle I M))
    (vol : TauCeti.SmoothTwoForm I M) (z : TauCeti.CotangentBundle I M)
    (u v a b c d : TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z) :
    lrPointwiseForm α vol z u v ![a, b, c, d] =
      let φ := ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
          (ContinuousLinearMap.mul ℝ ℝ).continuous₂ ((α.1 z).curryLeftTopological u)
          (((TauCeti.CotangentBundle.symplecticForm I M).1 z).curryLeftTopological v) +
        ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
          (ContinuousLinearMap.mul ℝ ℝ).continuous₂ ((α.1 z).curryLeftTopological v)
          (((TauCeti.CotangentBundle.symplecticForm I M).1 z).curryLeftTopological u)
      let ψ := (TauCeti.SmoothForm.mpullback
        (TotalSpace.proj : TauCeti.CotangentBundle I M → M) (Bundle.contMDiff_proj _) vol).1 z
      φ ![a, b] * ψ ![c, d] - φ ![a, c] * ψ ![b, d] + φ ![a, d] * ψ ![b, c] +
        φ ![b, c] * ψ ![a, d] - φ ![b, d] * ψ ![a, c] + φ ![c, d] * ψ ![a, b] := by
  rw [lrPointwiseForm_def]
  exact ContinuousAlternatingMap.pairedWedge_mul_apply_two_two _ _ a b c d

/-- The rough-form expression `(ι_X α ∧ ι_Y ω + ι_Y α ∧ ι_X ω) ∧ π^* vol` evaluated at `z`
equals `lrPointwiseForm α vol z (X z) (Y z)`. -/
theorem roughForm_lr_eq_lrPointwiseForm
    (α : TauCeti.SmoothTwoForm (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (TauCeti.CotangentBundle I M))
    (vol : TauCeti.SmoothTwoForm I M)
    (X Y : (z' : TauCeti.CotangentBundle I M) → TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z')
    (z : TauCeti.CotangentBundle I M) :
    let piVol := (TauCeti.SmoothForm.mpullback
      (TotalSpace.proj : TauCeti.CotangentBundle I M → M) (Bundle.contMDiff_proj _) vol).1
    let lhs := TauCeti.RoughForm.wedge (TauCeti.RoughForm.interior X α.1)
      (TauCeti.RoughForm.interior Y (TauCeti.CotangentBundle.symplecticForm I M).1)
    let rhs := TauCeti.RoughForm.wedge (TauCeti.RoughForm.interior Y α.1)
      (TauCeti.RoughForm.interior X (TauCeti.CotangentBundle.symplecticForm I M).1)
    TauCeti.RoughForm.wedge (lhs + rhs) piVol z = lrPointwiseForm α vol z (X z) (Y z) := by
  simp only [lrPointwiseForm_def, TauCeti.RoughForm.wedge_def,
    TauCeti.RoughForm.wedgeWith_apply', Pi.add_apply]
  congr 1
  simp only [TauCeti.RoughForm.interior_def, TauCeti.bundleInterior_apply_eq_curryLeftTopological]

/-- The intrinsic Lychagin–Rubtsov continuous bilinear form `g_α` on `T_z (T* M)` for any
finite-dimensional `2`-manifold `M`. -/
def lychaginRubtsovBilin [FiniteDimensional ℝ E] (hdim : Module.finrank ℝ E = 2)
    (α : TauCeti.SmoothTwoForm (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (TauCeti.CotangentBundle I M))
    (vol : TauCeti.SmoothTwoForm I M) (z : TauCeti.CotangentBundle I M) :
    TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z →L[ℝ]
      TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z →L[ℝ] ℝ :=
  have : FiniteDimensional ℝ (E →L[ℝ] ℝ) :=
    (LinearMap.toContinuousLinearMap : (E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] E →L[ℝ] ℝ).finiteDimensional
  have hdim_cot : Module.finrank ℝ (TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z) = 4 := by
    change Module.finrank ℝ (E × (E →L[ℝ] ℝ)) = 4
    rw [Module.finrank_prod, ContinuousLinearMap.dual_finrank_eq, hdim]
  let b := Module.finBasisOfFinrankEq ℝ (TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z) hdim_cot
  let denom : ℝ :=
    (TauCeti.SmoothForm.wedge (TauCeti.CotangentBundle.symplecticForm I M)
      (TauCeti.CotangentBundle.symplecticForm I M)).1 z b
  let row (u : TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z) :
      TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z →ₗ[ℝ] ℝ :=
    { toFun := fun v ↦ 2 * lrPointwiseForm α vol z u v b / denom
      map_add' := fun v₁ v₂ ↦ by
        rw [lrPointwiseForm_add_right, ContinuousAlternatingMap.add_apply, mul_add, add_div]
      map_smul' := fun c v ↦ by
        rw [lrPointwiseForm_smul_right, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
          RingHom.id_apply]
        ring }
  let bil : TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z →ₗ[ℝ]
      TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z →L[ℝ] ℝ :=
    { toFun := fun u ↦ LinearMap.toContinuousLinearMap (row u)
      map_add' := fun u₁ u₂ ↦ ContinuousLinearMap.ext fun v ↦ by
        change 2 * lrPointwiseForm α vol z (u₁ + u₂) v b / denom =
          2 * lrPointwiseForm α vol z u₁ v b / denom +
          2 * lrPointwiseForm α vol z u₂ v b / denom
        rw [lrPointwiseForm_add_left, ContinuousAlternatingMap.add_apply, mul_add, add_div]
      map_smul' := fun c u ↦ ContinuousLinearMap.ext fun v ↦ by
        change 2 * lrPointwiseForm α vol z (c • u) v b / denom =
          c * (2 * lrPointwiseForm α vol z u v b / denom)
        rw [lrPointwiseForm_smul_left, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
        ring }
  LinearMap.toContinuousLinearMap bil

/-- Definitional unfolding of `lychaginRubtsovBilin`. -/
theorem lychaginRubtsovBilin_def [FiniteDimensional ℝ E] (hdim : Module.finrank ℝ E = 2)
    (α : TauCeti.SmoothTwoForm (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (TauCeti.CotangentBundle I M))
    (vol : TauCeti.SmoothTwoForm I M) (z : TauCeti.CotangentBundle I M)
    (u v : TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z) :
    lychaginRubtsovBilin hdim α vol z u v =
      let _ : FiniteDimensional ℝ (E →L[ℝ] ℝ) :=
        (LinearMap.toContinuousLinearMap : (E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] E →L[ℝ] ℝ).finiteDimensional
      let hdim_cot : Module.finrank ℝ (TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z) = 4 := by
        change Module.finrank ℝ (E × (E →L[ℝ] ℝ)) = 4
        rw [Module.finrank_prod, ContinuousLinearMap.dual_finrank_eq, hdim]
      let b := Module.finBasisOfFinrankEq ℝ (TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z) hdim_cot
      2 * lrPointwiseForm α vol z u v b /
        (TauCeti.SmoothForm.wedge (TauCeti.CotangentBundle.symplecticForm I M)
          (TauCeti.CotangentBundle.symplecticForm I M)).1 z b := by
  rfl

/-- `lychaginRubtsovBilin` satisfies the intrinsic Lychagin–Rubtsov defining relation
`IsLychaginRubtsovForm`. -/
theorem isLychaginRubtsovForm_lychaginRubtsovBilin [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E = 2)
    (α : TauCeti.SmoothTwoForm (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (TauCeti.CotangentBundle I M))
    (vol : TauCeti.SmoothTwoForm I M) :
    IsLychaginRubtsovForm α vol (fun z u v ↦ lychaginRubtsovBilin hdim α vol z u v) := by
  intro z X Y
  dsimp only
  rw [roughForm_lr_eq_lrPointwiseForm]
  have : FiniteDimensional ℝ (E →L[ℝ] ℝ) :=
    (LinearMap.toContinuousLinearMap : (E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] E →L[ℝ] ℝ).finiteDimensional
  have hdim_cot : Module.finrank ℝ (TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z) = 4 := by
    change Module.finrank ℝ (E × (E →L[ℝ] ℝ)) = 4
    rw [Module.finrank_prod, ContinuousLinearMap.dual_finrank_eq, hdim]
  set b := Module.finBasisOfFinrankEq ℝ (TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z) hdim_cot
  have hval : lychaginRubtsovBilin hdim α vol z (X z) (Y z) =
      2 * lrPointwiseForm α vol z (X z) (Y z) b /
        (TauCeti.SmoothForm.wedge (TauCeti.CotangentBundle.symplecticForm I M)
          (TauCeti.CotangentBundle.symplecticForm I M)).1 z b := rfl
  rw [hval]
  set ωω := (TauCeti.SmoothForm.wedge (TauCeti.CotangentBundle.symplecticForm I M)
    (TauCeti.CotangentBundle.symplecticForm I M)).1 z
  have hωb : ωω b ≠ 0 := (ContinuousAlternatingMap.map_basis_ne_zero_iff ωω b).mpr
    (wedge_symplecticForm_self_ne_zero hdim z)
  ext w
  rw [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.smul_apply,
    smul_eq_mul, smul_eq_mul, ContinuousAlternatingMap.apply_eq_det_mul ωω b w,
    ContinuousAlternatingMap.apply_eq_det_mul (lrPointwiseForm α vol z (X z) (Y z)) b w]
  calc
    (2 * lrPointwiseForm α vol z (X z) (Y z) b / ωω b) * (b.det w * ωω b)
        = b.det w * ((2 * lrPointwiseForm α vol z (X z) (Y z) b / ωω b) * ωω b) := by ring
    _ = b.det w * (2 * lrPointwiseForm α vol z (X z) (Y z) b) := by rw [div_mul_cancel₀ _ hωb]
    _ = 2 * (b.det w * lrPointwiseForm α vol z (X z) (Y z) b) := by ring

/-- The intrinsic Lychagin–Rubtsov bilinear form `lychaginRubtsovBilin` is symmetric. -/
theorem lychaginRubtsovBilin_symm [FiniteDimensional ℝ E] (hdim : Module.finrank ℝ E = 2)
    (α : TauCeti.SmoothTwoForm (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (TauCeti.CotangentBundle I M))
    (vol : TauCeti.SmoothTwoForm I M) (z : TauCeti.CotangentBundle I M)
    (u v : TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z) :
    lychaginRubtsovBilin hdim α vol z u v = lychaginRubtsovBilin hdim α vol z v u := by
  exact (isLychaginRubtsovForm_lychaginRubtsovBilin hdim α vol).symm
    (wedge_symplecticForm_self_ne_zero hdim z) u v

/-- Basis-independent coordinate ratio formula for `lychaginRubtsovBilin` on any `4`-element basis
`b` of `T_z (T* M)`. -/
theorem lychaginRubtsovBilin_apply_eq_div [FiniteDimensional ℝ E] (hdim : Module.finrank ℝ E = 2)
    (α : TauCeti.SmoothTwoForm (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (TauCeti.CotangentBundle I M))
    (vol : TauCeti.SmoothTwoForm I M) (z : TauCeti.CotangentBundle I M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z))
    (u v : TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z) :
    lychaginRubtsovBilin hdim α vol z u v =
      2 * lrPointwiseForm α vol z u v b /
        (TauCeti.SmoothForm.wedge (TauCeti.CotangentBundle.symplecticForm I M)
          (TauCeti.CotangentBundle.symplecticForm I M)).1 z b := by
  classical
  let X : (z' : TauCeti.CotangentBundle I M) → TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z' :=
    fun z' ↦ if h : z' = z then h ▸ u else 0
  let Y : (z' : TauCeti.CotangentBundle I M) → TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z' :=
    fun z' ↦ if h : z' = z then h ▸ v else 0
  have hrel := isLychaginRubtsovForm_lychaginRubtsovBilin hdim α vol z X Y
  dsimp only at hrel
  have hXz : X z = u := by simp [X]
  have hYz : Y z = v := by simp [Y]
  rw [roughForm_lr_eq_lrPointwiseForm, hXz, hYz] at hrel
  have hb := congrArg (fun φ ↦ φ b) hrel
  simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul] at hb
  have hωb : (TauCeti.SmoothForm.wedge (TauCeti.CotangentBundle.symplecticForm I M)
      (TauCeti.CotangentBundle.symplecticForm I M)).1 z b ≠ 0 :=
    (ContinuousAlternatingMap.map_basis_ne_zero_iff _ b).mpr
      (wedge_symplecticForm_self_ne_zero hdim z)
  exact eq_div_of_mul_eq hωb hb

/-- Expansion of `lychaginRubtsovBilin` in any `4`-element basis `b` of `T_z (T* M)`. -/
theorem lychaginRubtsovBilin_sum_repr [FiniteDimensional ℝ E] (hdim : Module.finrank ℝ E = 2)
    (α : TauCeti.SmoothTwoForm (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (TauCeti.CotangentBundle I M))
    (vol : TauCeti.SmoothTwoForm I M) (z : TauCeti.CotangentBundle I M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z))
    (u v : TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z) :
    lychaginRubtsovBilin hdim α vol z u v =
      ∑ i : Fin 4, ∑ j : Fin 4,
        b.repr u i * b.repr v j * lychaginRubtsovBilin hdim α vol z (b i) (b j) := by
  calc lychaginRubtsovBilin hdim α vol z u v
      = lychaginRubtsovBilin hdim α vol z (∑ i : Fin 4, b.repr u i • b i)
          (∑ j : Fin 4, b.repr v j • b j) := by rw [b.sum_repr u, b.sum_repr v]
    _ = ∑ j : Fin 4, b.repr v j *
          ∑ i : Fin 4, b.repr u i * lychaginRubtsovBilin hdim α vol z (b i) (b j) := by
        simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul]
    _ = ∑ i : Fin 4, ∑ j : Fin 4,
          b.repr u i * b.repr v j * lychaginRubtsovBilin hdim α vol z (b i) (b j) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        ring

/-- View `lychaginRubtsovBilin` as an algebraic bilinear form `LinearMap.BilinForm` on
`T_z (T* M)`. -/
def lychaginRubtsovBilinForm [FiniteDimensional ℝ E] (hdim : Module.finrank ℝ E = 2)
    (α : TauCeti.SmoothTwoForm (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (TauCeti.CotangentBundle I M))
    (vol : TauCeti.SmoothTwoForm I M) (z : TauCeti.CotangentBundle I M) :
    LinearMap.BilinForm ℝ (TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z) :=
  LinearMap.mk₂ ℝ (fun u v ↦ lychaginRubtsovBilin hdim α vol z u v)
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)

@[simp]
theorem lychaginRubtsovBilinForm_apply [FiniteDimensional ℝ E] (hdim : Module.finrank ℝ E = 2)
    (α : TauCeti.SmoothTwoForm (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (TauCeti.CotangentBundle I M))
    (vol : TauCeti.SmoothTwoForm I M) (z : TauCeti.CotangentBundle I M)
    (u v : TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z) :
    lychaginRubtsovBilinForm hdim α vol z u v = lychaginRubtsovBilin hdim α vol z u v := by rfl

/-- `lychaginRubtsovBilinForm` is a symmetric bilinear form. -/
theorem lychaginRubtsovBilinForm_isSymm [FiniteDimensional ℝ E] (hdim : Module.finrank ℝ E = 2)
    (α : TauCeti.SmoothTwoForm (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (TauCeti.CotangentBundle I M))
    (vol : TauCeti.SmoothTwoForm I M) (z : TauCeti.CotangentBundle I M) :
    (lychaginRubtsovBilinForm hdim α vol z).IsSymm := by
  exact ⟨fun u v ↦ lychaginRubtsovBilin_symm hdim α vol z u v⟩

/-- Canonical intrinsic Pfaffian function `Pf(α) : T* M → ℝ` of a smooth `2`-form `α` on `T* M`
over a finite-dimensional `2`-manifold `M`, uniquely characterized by `α ∧ α = Pf(α) • (ω ∧ ω)`. -/
def pfaffian [FiniteDimensional ℝ E] (hdim : Module.finrank ℝ E = 2)
    (α : TauCeti.SmoothTwoForm (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (TauCeti.CotangentBundle I M))
    (z : TauCeti.CotangentBundle I M) : ℝ :=
  have : FiniteDimensional ℝ (E →L[ℝ] ℝ) :=
    (LinearMap.toContinuousLinearMap : (E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] E →L[ℝ] ℝ).finiteDimensional
  have hdim_cot : Module.finrank ℝ (TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z) = 4 := by
    change Module.finrank ℝ (E × (E →L[ℝ] ℝ)) = 4
    rw [Module.finrank_prod, ContinuousLinearMap.dual_finrank_eq, hdim]
  let b := Module.finBasisOfFinrankEq ℝ (TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z) hdim_cot
  (TauCeti.SmoothForm.wedge α α).1 z b /
    (TauCeti.SmoothForm.wedge (TauCeti.CotangentBundle.symplecticForm I M)
      (TauCeti.CotangentBundle.symplecticForm I M)).1 z b

/-- Definitional unfolding of `pfaffian`. -/
theorem pfaffian_def [FiniteDimensional ℝ E] (hdim : Module.finrank ℝ E = 2)
    (α : TauCeti.SmoothTwoForm (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (TauCeti.CotangentBundle I M))
    (z : TauCeti.CotangentBundle I M) :
    pfaffian hdim α z =
      let _ : FiniteDimensional ℝ (E →L[ℝ] ℝ) :=
        (LinearMap.toContinuousLinearMap : (E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] E →L[ℝ] ℝ).finiteDimensional
      let hdim_cot : Module.finrank ℝ (TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z) = 4 := by
        change Module.finrank ℝ (E × (E →L[ℝ] ℝ)) = 4
        rw [Module.finrank_prod, ContinuousLinearMap.dual_finrank_eq, hdim]
      let b := Module.finBasisOfFinrankEq ℝ (TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z) hdim_cot
      (TauCeti.SmoothForm.wedge α α).1 z b /
        (TauCeti.SmoothForm.wedge (TauCeti.CotangentBundle.symplecticForm I M)
          (TauCeti.CotangentBundle.symplecticForm I M)).1 z b := by rfl

/-- The intrinsic `pfaffian` satisfies `HasPfaffian α (pfaffian hdim α)`. -/
theorem hasPfaffian_pfaffian [FiniteDimensional ℝ E] (hdim : Module.finrank ℝ E = 2)
    (α : TauCeti.SmoothTwoForm (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (TauCeti.CotangentBundle I M)) :
    HasPfaffian α (pfaffian hdim α) := by
  intro z
  have : FiniteDimensional ℝ (E →L[ℝ] ℝ) :=
    (LinearMap.toContinuousLinearMap : (E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] E →L[ℝ] ℝ).finiteDimensional
  have hdim_cot : Module.finrank ℝ (TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z) = 4 := by
    change Module.finrank ℝ (E × (E →L[ℝ] ℝ)) = 4
    rw [Module.finrank_prod, ContinuousLinearMap.dual_finrank_eq, hdim]
  set b := Module.finBasisOfFinrankEq ℝ (TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z) hdim_cot
  set ωω := (TauCeti.SmoothForm.wedge (TauCeti.CotangentBundle.symplecticForm I M)
    (TauCeti.CotangentBundle.symplecticForm I M)).1 z
  set num : ℝ := (TauCeti.SmoothForm.wedge α α).1 z b
  set den : ℝ := ωω b
  have hval : pfaffian hdim α z = num / den := rfl
  rw [hval]
  have hωb : den ≠ 0 := (ContinuousAlternatingMap.map_basis_ne_zero_iff ωω b).mpr
    (wedge_symplecticForm_self_ne_zero hdim z)
  ext w
  rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    ContinuousAlternatingMap.apply_eq_det_mul ωω b w,
    ContinuousAlternatingMap.apply_eq_det_mul ((TauCeti.SmoothForm.wedge α α).1 z) b w]
  change b.det w * num = (num / den) * (b.det w * den)
  calc b.det w * num
      = b.det w * ((num / den) * den) := by rw [div_mul_cancel₀ _ hωb]
    _ = (num / den) * (b.det w * den) := by ring

/-- Any function `pf` satisfying `HasPfaffian α pf` equals `pfaffian hdim α`. -/
theorem HasPfaffian.eq_pfaffian [FiniteDimensional ℝ E] (hdim : Module.finrank ℝ E = 2)
    {α : TauCeti.SmoothTwoForm (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (TauCeti.CotangentBundle I M)}
    {pf : TauCeti.CotangentBundle I M → ℝ} (h : HasPfaffian α pf) :
    pf = pfaffian hdim α := by
  exact h.unique hdim (hasPfaffian_pfaffian hdim α)

/-- Intrinsic pullback continuous bilinear form `((df)^* g_α)_x` on `T_x M` along the differential
section `df : M → T* M`. -/
def pullbackLRBilin [FiniteDimensional ℝ E] (hdim : Module.finrank ℝ E = 2)
    (α : TauCeti.SmoothTwoForm (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (TauCeti.CotangentBundle I M))
    (vol : TauCeti.SmoothTwoForm I M) (f : C^∞⟮I, M; ℝ⟯) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  have : FiniteDimensional ℝ (TangentSpace I x) := by
    change FiniteDimensional ℝ E; infer_instance
  let ddf := mfderiv I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (dfSection f) x
  let G := lychaginRubtsovBilin hdim α vol (dfSection f x)
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ (G (ddf u)).comp ddf
      map_add' := fun u₁ u₂ ↦ ContinuousLinearMap.ext fun v ↦ by simp
      map_smul' := fun c u ↦ ContinuousLinearMap.ext fun v ↦ by simp }

@[simp]
theorem pullbackLRBilin_apply [FiniteDimensional ℝ E] (hdim : Module.finrank ℝ E = 2)
    (α : TauCeti.SmoothTwoForm (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (TauCeti.CotangentBundle I M))
    (vol : TauCeti.SmoothTwoForm I M) (f : C^∞⟮I, M; ℝ⟯) (x : M)
    (u v : TangentSpace I x) :
    pullbackLRBilin hdim α vol f x u v =
      lychaginRubtsovBilin hdim α vol (dfSection f x)
        (mfderiv I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (dfSection f) x u)
        (mfderiv I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (dfSection f) x v) := by rfl

/-- The pullback bilinear form `(df)^* g_α` is symmetric on each tangent space `T_x M`. -/
theorem pullbackLRBilin_symm [FiniteDimensional ℝ E] (hdim : Module.finrank ℝ E = 2)
    (α : TauCeti.SmoothTwoForm (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (TauCeti.CotangentBundle I M))
    (vol : TauCeti.SmoothTwoForm I M) (f : C^∞⟮I, M; ℝ⟯) (x : M)
    (u v : TangentSpace I x) :
    pullbackLRBilin hdim α vol f x u v = pullbackLRBilin hdim α vol f x v u := by
  rw [pullbackLRBilin_apply, pullbackLRBilin_apply]
  exact lychaginRubtsovBilin_symm hdim α vol (dfSection f x) _ _

/-- Algebraic bilinear form `(df)^* g_α` on `T_x M`. -/
def pullbackLRBilinForm [FiniteDimensional ℝ E] (hdim : Module.finrank ℝ E = 2)
    (α : TauCeti.SmoothTwoForm (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (TauCeti.CotangentBundle I M))
    (vol : TauCeti.SmoothTwoForm I M) (f : C^∞⟮I, M; ℝ⟯) (x : M) :
    LinearMap.BilinForm ℝ (TangentSpace I x) :=
  (pullbackLRBilin hdim α vol f x).toBilinForm

@[simp]
theorem pullbackLRBilinForm_apply [FiniteDimensional ℝ E] (hdim : Module.finrank ℝ E = 2)
    (α : TauCeti.SmoothTwoForm (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (TauCeti.CotangentBundle I M))
    (vol : TauCeti.SmoothTwoForm I M) (f : C^∞⟮I, M; ℝ⟯) (x : M)
    (u v : TangentSpace I x) :
    pullbackLRBilinForm hdim α vol f x u v = pullbackLRBilin hdim α vol f x u v := by rfl

/-- `pullbackLRBilinForm` is a symmetric bilinear form on `T_x M`. -/
theorem pullbackLRBilinForm_isSymm [FiniteDimensional ℝ E] (hdim : Module.finrank ℝ E = 2)
    (α : TauCeti.SmoothTwoForm (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (TauCeti.CotangentBundle I M))
    (vol : TauCeti.SmoothTwoForm I M) (f : C^∞⟮I, M; ℝ⟯) (x : M) :
    (pullbackLRBilinForm hdim α vol f x).IsSymm := by
  exact ⟨fun u v ↦ pullbackLRBilin_symm hdim α vol f x u v⟩

end Intrinsic

end

end Papers.arxiv_2305_03579
