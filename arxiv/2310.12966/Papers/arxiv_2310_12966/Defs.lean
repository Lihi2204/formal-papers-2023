module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amine Bahayou, "Bialgebra Structures on
   Flat Lie Algebras and Their Poisson-Lie Groups", arXiv:2310.12966v2,
   https://arxiv.org/abs/2310.12966. Original paper copyright (c) 2023 Amine Bahayou, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Lie.ComplexProduct
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2310_12966.AlgebraDefs
public import Papers.arxiv_2310_12966.ExteriorDefs

/-!
# Metric and Levi-Civita Definitions for Flat Lie Algebras

This module re-exports `AlgebraDefs` and defines the Levi-Civita connection `leviCivitaConn` and
flat metric Lie algebra predicate `IsFlatLieAlgebra` (`arXiv:2310.12966v2`, Section 2.1).

## References

* Amine Bahayou, *Bialgebra Structures on Flat Lie Algebras and Their Poisson-Lie Groups*,
  `arXiv:2310.12966v2`, Section 2.
-/

public section

namespace Papers.arxiv_2310_12966

section FlatLieDefs

/-- The Lie bracket of `L` bundled as an `ℝ`-bilinear map `L →ₗ[ℝ] L →ₗ[ℝ] L`. -/
@[expose] def lieBracketBilin (L : Type*) [LieRing L] [LieAlgebra ℝ L] : L →ₗ[ℝ] L →ₗ[ℝ] L :=
  LieModule.toEnd ℝ L L

@[simp] theorem lieBracketBilin_apply {L : Type*} [LieRing L] [LieAlgebra ℝ L] (x y : L) :
    lieBracketBilin L x y = ⁅x, y⁆ := by rfl

/-- The infinitesimal Levi-Civita connection `∇ : L →ₗ[ℝ] L →ₗ[ℝ] L` of a finite-dimensional
real Lie algebra endowed with a nondegenerate symmetric bilinear form `g` (`arXiv:2310.12966v2`,
Section 2.1, `eq:koszul`), constructed via `LinearMap.leviCivitaProduct`. -/
noncomputable def leviCivitaConn {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    (g : LinearMap.BilinForm ℝ L) (hg : g.Nondegenerate) :
    L →ₗ[ℝ] L →ₗ[ℝ] L :=
  LinearMap.leviCivitaProduct (lieBracketBilin L) g (g.toDual hg)

theorem leviCivitaConn_def {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    (g : LinearMap.BilinForm ℝ L) (hg : g.Nondegenerate) :
    leviCivitaConn g hg = LinearMap.leviCivitaProduct (lieBracketBilin L) g (g.toDual hg) := by
  rfl

/-- A finite-dimensional real Lie algebra `L` with symmetric positive-definite bilinear form `g`
is *flat* when its Levi-Civita connection `leviCivitaConn g hg` has zero curvature
(`arXiv:2310.12966v2`, Section 2.1, `eq:koszul`). -/
def IsFlatLieAlgebra {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    (g : LinearMap.BilinForm ℝ L) : Prop :=
  g.IsSymm ∧ (∀ x : L, x ≠ 0 → 0 < g x x) ∧
    ∃ hg : g.Nondegenerate,
      LinearMap.IsFlatPseudoRiemannianLieAlgebra (lieBracketBilin L) g
        (leviCivitaConn g hg)

theorem isFlatLieAlgebra_def {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    (g : LinearMap.BilinForm ℝ L) :
    IsFlatLieAlgebra g ↔
      g.IsSymm ∧ (∀ x : L, x ≠ 0 → 0 < g x x) ∧
        ∃ hg : g.Nondegenerate,
          LinearMap.IsFlatPseudoRiemannianLieAlgebra (lieBracketBilin L) g
            (leviCivitaConn g hg) :=
  by rfl

end FlatLieDefs

end Papers.arxiv_2310_12966
