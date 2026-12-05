module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ibrahem Yakzan Hasan, Rudra Narayan Padhan,
   "Finite-dimensional nilpotent Lie superalgebras of class two and skew-supersymmetric bilinear
   maps", arXiv:2303.15088, https://arxiv.org/abs/2303.15088. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2303.15088/README.md.
-/

public import PaperLib.Algebra.LieSuperalgebra.HomQuotient
public import Mathlib.CategoryTheory.Equivalence
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Definitions and Functors for Class-Two Nilpotent Lie Superalgebras

Definitions, categories, and functor constructions from Section 2 of Ibrahem Yakzan Hasan and
Rudra Narayan Padhan, "Finite-dimensional nilpotent Lie superalgebras of class two and
skew-supersymmetric bilinear maps" (`arXiv:2303.15088`, lines 403–538):

1. Decomposition of the space `Bil(V)` of bilinear forms on a vector superspace `V = V₀ ⊕ V₁`
   into even and odd bilinear forms `(Bil V)₀ ⊕ (Bil V)₁`, grading-preserving bilinear maps,
   supersymmetric and skew-supersymmetric bilinear maps, and non-degeneracy.
2. The category `SN2Obj` ($\mathcal{SN}_2$) of finite-dimensional class-two nilpotent Lie
   superalgebras over a field `F`, the category `SSKEObj` ($\mathcal{SSKE}$) of grading-preserving
   skew-supersymmetric bilinear maps `f : V × V → W` between non-trivial finite-dimensional
   superspaces whose image spans `W`, and decomposable objects (`IsDecomposableSSKE`).
3. The functor `functorB` ($\mathcal{B} : \mathcal{SN}_2 \to \mathcal{SSKE}$) sending `L` to
   `f_L : (L ⧸ L²) × (L ⧸ L²) → L²` and `δ` to `(δ₁, δ₂)`, together with the reverse
   construction `ofSSKEObj` ($L_f = V \oplus W$) and functor `functorL`.

## Main declarations

- `Papers.«arxiv-2303.15088».evenBilinearSubmodule`,
  `Papers.«arxiv-2303.15088».oddBilinearSubmodule`,
  `Papers.«arxiv-2303.15088».isCompl_evenBilinearSubmodule_oddBilinearSubmodule`,
  `Papers.«arxiv-2303.15088».bilinearFormGrading`,
  `Papers.«arxiv-2303.15088».decompositionBilinearFormGrading`: direct-sum decomposition
  `Bil(V) = (Bil V)₀ ⊕ (Bil V)₁`.
- `Papers.«arxiv-2303.15088».IsGradingPreservingBilinear`,
  `Papers.«arxiv-2303.15088».IsSuperSymmetricBilinear`,
  `Papers.«arxiv-2303.15088».IsSkewSuperSymmetricBilinear`,
  `Papers.«arxiv-2303.15088».IsNonDegenerateBilinear`: parity-graded bilinear map predicates.
- `Papers.«arxiv-2303.15088».SN2Obj`, `Papers.«arxiv-2303.15088».SN2Hom`,
  `Papers.«arxiv-2303.15088».instCategorySN2Obj`,
  `Papers.«arxiv-2303.15088».SSKEObj`, `Papers.«arxiv-2303.15088».SSKEHom`,
  `Papers.«arxiv-2303.15088».instCategorySSKEObj`,
  `Papers.«arxiv-2303.15088».IsDecomposableSSKE`: the categories $\mathcal{SN}_2$ and
  $\mathcal{SSKE}$ and decomposability.
- `Papers.«arxiv-2303.15088».toSSKEBilinearMap`, `Papers.«arxiv-2303.15088».toSSKEObj`,
  `Papers.«arxiv-2303.15088».toSSKEHom`, `Papers.«arxiv-2303.15088».functorB`,
  `Papers.«arxiv-2303.15088».ofSSKEBracket`, `Papers.«arxiv-2303.15088».ofSSKELieSuperalgebra`,
  `Papers.«arxiv-2303.15088».ofSSKEObj`, `Papers.«arxiv-2303.15088».ofSSKEHom`,
  `Papers.«arxiv-2303.15088».functorL`: the functor $\mathcal{B}$ and the Lie superalgebra $L_f$.

## Source correspondence

- `main.tex` (Section 2, lines 403–538):
  - `Bil(V) = (Bil V)₀ ⊕ (Bil V)₁`, grading-preserving, supersymmetric, skew-supersymmetric, and
    non-degenerate bilinear maps (lines 405–420): `evenBilinearSubmodule`,
    `oddBilinearSubmodule`, `isCompl_evenBilinearSubmodule_oddBilinearSubmodule`,
    `IsGradingPreservingBilinear`, `IsSuperSymmetricBilinear`, `IsSkewSuperSymmetricBilinear`,
    `IsNonDegenerateBilinear`.
  - Categories $\mathcal{SN}_2$ and $\mathcal{SSKE}$ (lines 428–446): `SN2Obj`, `SN2Hom`,
    `instCategorySN2Obj`, `SSKEObj`, `SSKEHom`, `instCategorySSKEObj`.
  - Decomposable objects (`\label{def3222}`, lines 459–462): `IsDecomposableSSKE`,
    `IsDecomposableSSKE.toSSKEObj₁`, `IsDecomposableSSKE.toSSKEObj₂`.
  - Functor $\mathcal{B}$ (`\label{eq11}`, `\label{eq12}`, lines 475–508): `toSSKEObj`,
    `toSSKEHom`, `functorB`.
  - Lie superalgebra $L_f$ (`\label{eq333}`, lines 515–520): `ofSSKEObj`, `ofSSKEHom`,
    `functorL`.
-/

public section

namespace Papers.arxiv_2303_15088

open Superalgebra CategoryTheory
open LieSuperalgebra hiding Module Subalgebra Equiv

private lemma zmod2_ne_add_one (i : ZMod 2) : i ≠ i + 1 := by
  rcases eq_zero_or_eq_one i with rfl | rfl <;> decide

private lemma map_units_smul {R M N : Type*} [Semiring R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) (u : ℤˣ) (x : M) : f (u • x) = u • f x := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma span_image_linearMap_eq_top {F M N : Type*} [Field F] [AddCommGroup M] [Module F M]
    [AddCommGroup N] [Module F N] (g : M →ₗ[F] N) (hg : Function.Surjective g) {S : Set M}
    (hS : Submodule.span F S = ⊤) : Submodule.span F (g '' S) = ⊤ := by
  rw [← Submodule.map_span, hS, Submodule.map_top, LinearMap.range_eq_top.mpr hg]

/-! ### Section 1: Bilinear forms and bilinear maps on vector superspaces -/

section BilinearForms

variable {F V W : Type*} [Field F] [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]

/-- The submodule `(Bil V)₀` of even bilinear forms on a vector superspace `(V, 𝒱)`, consisting
of bilinear forms `f : V →ₗ[F] V →ₗ[F] F` vanishing on homogeneous pairs of distinct parity. -/
def evenBilinearSubmodule (𝒱 : ZMod 2 → Submodule F V) : Submodule F (V →ₗ[F] V →ₗ[F] F) where
  carrier := {f | ∀ (i j : ZMod 2) (x y : V), x ∈ 𝒱 i → y ∈ 𝒱 j → i ≠ j → f x y = 0}
  zero_mem' _ _ _ _ _ _ _ := rfl
  add_mem' hf hg i j x y hx hy hij := by simp [hf i j x y hx hy hij, hg i j x y hx hy hij]
  smul_mem' c _ hf i j x y hx hy hij := by simp [hf i j x y hx hy hij]

/-- Membership characterization for `evenBilinearSubmodule 𝒱`. -/
@[simp, grind =] theorem mem_evenBilinearSubmodule_iff {𝒱 : ZMod 2 → Submodule F V}
    {f : V →ₗ[F] V →ₗ[F] F} :
    f ∈ evenBilinearSubmodule 𝒱 ↔
      ∀ (i j : ZMod 2) (x y : V), x ∈ 𝒱 i → y ∈ 𝒱 j → i ≠ j → f x y = 0 := Iff.rfl

/-- The submodule `(Bil V)₁` of odd bilinear forms on a vector superspace `(V, 𝒱)`, consisting
of bilinear forms `f : V →ₗ[F] V →ₗ[F] F` vanishing whenever `|u| ≠ |v| + 1`. -/
def oddBilinearSubmodule (𝒱 : ZMod 2 → Submodule F V) : Submodule F (V →ₗ[F] V →ₗ[F] F) where
  carrier := {f | ∀ (i j : ZMod 2) (x y : V), x ∈ 𝒱 i → y ∈ 𝒱 j → i ≠ j + 1 → f x y = 0}
  zero_mem' _ _ _ _ _ _ _ := rfl
  add_mem' hf hg i j x y hx hy hij := by simp [hf i j x y hx hy hij, hg i j x y hx hy hij]
  smul_mem' c _ hf i j x y hx hy hij := by simp [hf i j x y hx hy hij]

/-- Membership characterization for `oddBilinearSubmodule 𝒱`. -/
@[simp, grind =] theorem mem_oddBilinearSubmodule_iff {𝒱 : ZMod 2 → Submodule F V}
    {f : V →ₗ[F] V →ₗ[F] F} :
    f ∈ oddBilinearSubmodule 𝒱 ↔
      ∀ (i j : ZMod 2) (x y : V), x ∈ 𝒱 i → y ∈ 𝒱 j → i ≠ j + 1 → f x y = 0 := Iff.rfl

private def evenBilinearPart (𝒱 : ZMod 2 → Submodule F V) [DirectSum.Decomposition 𝒱]
    (f : V →ₗ[F] V →ₗ[F] F) : V →ₗ[F] V →ₗ[F] F :=
  LinearMap.mk₂ F (fun x y ↦ f (proj 𝒱 0 x) (proj 𝒱 0 y) + f (proj 𝒱 1 x) (proj 𝒱 1 y))
    (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply]; ac_rfl)
    (fun _ _ _ ↦ by simp only [map_smul, LinearMap.smul_apply, smul_add])
    (fun _ _ _ ↦ by simp only [map_add]; ac_rfl)
    (fun _ _ _ ↦ by simp only [map_smul, smul_add])

private def oddBilinearPart (𝒱 : ZMod 2 → Submodule F V) [DirectSum.Decomposition 𝒱]
    (f : V →ₗ[F] V →ₗ[F] F) : V →ₗ[F] V →ₗ[F] F :=
  LinearMap.mk₂ F (fun x y ↦ f (proj 𝒱 0 x) (proj 𝒱 1 y) + f (proj 𝒱 1 x) (proj 𝒱 0 y))
    (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply]; ac_rfl)
    (fun _ _ _ ↦ by simp only [map_smul, LinearMap.smul_apply, smul_add])
    (fun _ _ _ ↦ by simp only [map_add]; ac_rfl)
    (fun _ _ _ ↦ by simp only [map_smul, smul_add])

/-- The direct-sum decomposition `Bil(V) = (Bil V)₀ ⊕ (Bil V)₁` of the space of bilinear forms
on a vector superspace `(V, 𝒱)`. -/
theorem isCompl_evenBilinearSubmodule_oddBilinearSubmodule (𝒱 : ZMod 2 → Submodule F V)
    [DirectSum.Decomposition 𝒱] :
    IsCompl (evenBilinearSubmodule 𝒱) (oddBilinearSubmodule 𝒱) := by
  refine ⟨disjoint_iff_inf_le.mpr ?_, codisjoint_iff_le_sup.mpr ?_⟩
  · rintro f ⟨hf0, hf1⟩
    rw [Submodule.mem_bot]
    refine Superalgebra.linearMap_ext_of_mem 𝒱 fun i x hx ↦
      Superalgebra.linearMap_ext_of_mem 𝒱 fun j y hy ↦ ?_
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
    · exact hf1 0 0 x y hx hy (by decide)
    · exact hf0 0 1 x y hx hy (by decide)
    · exact hf0 1 0 x y hx hy (by decide)
    · exact hf1 1 1 x y hx hy (by decide)
  · intro f _
    have hsum : evenBilinearPart 𝒱 f + oddBilinearPart 𝒱 f = f := by
      ext x y
      simp only [LinearMap.add_apply, evenBilinearPart, oddBilinearPart, LinearMap.mk₂_apply]
      conv_rhs => rw [← proj_zero_add_proj_one 𝒱 x, ← proj_zero_add_proj_one 𝒱 y]
      simp only [map_add, LinearMap.add_apply]; ac_rfl
    have hev : evenBilinearPart 𝒱 f ∈ evenBilinearSubmodule 𝒱 := fun i j x y hx hy hij ↦ by
      change f (proj 𝒱 0 x) (proj 𝒱 0 y) + f (proj 𝒱 1 x) (proj 𝒱 1 y) = 0
      rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
      · exact absurd rfl hij
      · simp [proj_of_mem_ne 𝒱 hy (by decide : (1 : ZMod 2) ≠ 0),
          proj_of_mem_ne 𝒱 hx (by decide : (0 : ZMod 2) ≠ 1)]
      · simp [proj_of_mem_ne 𝒱 hx (by decide : (1 : ZMod 2) ≠ 0),
          proj_of_mem_ne 𝒱 hy (by decide : (0 : ZMod 2) ≠ 1)]
      · exact absurd rfl hij
    have hodd : oddBilinearPart 𝒱 f ∈ oddBilinearSubmodule 𝒱 := fun i j x y hx hy hij ↦ by
      change f (proj 𝒱 0 x) (proj 𝒱 1 y) + f (proj 𝒱 1 x) (proj 𝒱 0 y) = 0
      rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
      · simp [proj_of_mem_ne 𝒱 hy (by decide : (0 : ZMod 2) ≠ 1),
          proj_of_mem_ne 𝒱 hx (by decide : (0 : ZMod 2) ≠ 1)]
      · exact absurd (by decide : (0 : ZMod 2) = (1 : ZMod 2) + 1) hij
      · exact absurd (by decide : (1 : ZMod 2) = (0 : ZMod 2) + 1) hij
      · simp [proj_of_mem_ne 𝒱 hx (by decide : (1 : ZMod 2) ≠ 0),
          proj_of_mem_ne 𝒱 hy (by decide : (1 : ZMod 2) ≠ 0)]
    rw [← hsum]; exact Submodule.add_mem_sup hev hodd

/-- The `ZMod 2`-grading `i ↦ if i = 0 then (Bil V)₀ else (Bil V)₁` on `Bil(V)`. -/
def bilinearFormGrading (𝒱 : ZMod 2 → Submodule F V) (i : ZMod 2) :
    Submodule F (V →ₗ[F] V →ₗ[F] F) :=
  Superalgebra.complGrading (evenBilinearSubmodule 𝒱) (oddBilinearSubmodule 𝒱) i

/-- Internal `ZMod 2`-decomposition `Bil(V) = (Bil V)₀ ⊕ (Bil V)₁`. -/
@[instance_reducible] noncomputable def decompositionBilinearFormGrading
    (𝒱 : ZMod 2 → Submodule F V) [DirectSum.Decomposition 𝒱] :
    DirectSum.Decomposition (bilinearFormGrading 𝒱) :=
  Superalgebra.decompositionComplGrading (isCompl_evenBilinearSubmodule_oddBilinearSubmodule 𝒱)

/-- A bilinear map `f : V →ₗ[F] V →ₗ[F] W` between superspaces `(V, 𝒱)` and `(W, 𝒲)` is
grading-preserving if `f (𝒱 i) (𝒱 j) ⊆ 𝒲 (i + j)` for all `i, j : ZMod 2`. -/
def IsGradingPreservingBilinear (𝒱 : ZMod 2 → Submodule F V) (𝒲 : ZMod 2 → Submodule F W)
    (f : V →ₗ[F] V →ₗ[F] W) : Prop :=
  ∀ (i j : ZMod 2) (x y : V), x ∈ 𝒱 i → y ∈ 𝒱 j → f x y ∈ 𝒲 (i + j)

/-- Defining formula for `IsGradingPreservingBilinear`. -/
theorem isGradingPreservingBilinear_def {𝒱 : ZMod 2 → Submodule F V}
    {𝒲 : ZMod 2 → Submodule F W} {f : V →ₗ[F] V →ₗ[F] W} :
    IsGradingPreservingBilinear 𝒱 𝒲 f =
      ∀ (i j : ZMod 2) (x y : V), x ∈ 𝒱 i → y ∈ 𝒱 j → f x y ∈ 𝒲 (i + j) := by rfl

/-- Characterization of `IsGradingPreservingBilinear`. -/
@[simp, grind =] theorem isGradingPreservingBilinear_iff {𝒱 : ZMod 2 → Submodule F V}
    {𝒲 : ZMod 2 → Submodule F W} {f : V →ₗ[F] V →ₗ[F] W} :
    IsGradingPreservingBilinear 𝒱 𝒲 f ↔
      ∀ (i j : ZMod 2) (x y : V), x ∈ 𝒱 i → y ∈ 𝒱 j → f x y ∈ 𝒲 (i + j) := Iff.rfl

/-- A bilinear map `f : V →ₗ[F] V →ₗ[F] W` is supersymmetric if
`f x y = (-1) ^ (|x| * |y|) • f y x` for all homogeneous `x ∈ 𝒱 i` and `y ∈ 𝒱 j`. -/
def IsSuperSymmetricBilinear (𝒱 : ZMod 2 → Submodule F V) (f : V →ₗ[F] V →ₗ[F] W) : Prop :=
  ∀ (i j : ZMod 2) (x y : V), x ∈ 𝒱 i → y ∈ 𝒱 j → f x y = Superalgebra.koszulSign i j • f y x

/-- Characterization of `IsSuperSymmetricBilinear`. -/
@[simp, grind =] theorem isSuperSymmetricBilinear_iff {𝒱 : ZMod 2 → Submodule F V}
    {f : V →ₗ[F] V →ₗ[F] W} :
    IsSuperSymmetricBilinear 𝒱 f ↔
      ∀ (i j : ZMod 2) (x y : V), x ∈ 𝒱 i → y ∈ 𝒱 j →
        f x y = Superalgebra.koszulSign i j • f y x := Iff.rfl

/-- A bilinear map `f : V →ₗ[F] V →ₗ[F] W` is skew-supersymmetric if
`f x y = -((-1) ^ (|x| * |y|) • f y x)` for all homogeneous `x ∈ 𝒱 i` and `y ∈ 𝒱 j`. -/
def IsSkewSuperSymmetricBilinear (𝒱 : ZMod 2 → Submodule F V) (f : V →ₗ[F] V →ₗ[F] W) : Prop :=
  ∀ (i j : ZMod 2) (x y : V), x ∈ 𝒱 i → y ∈ 𝒱 j →
    f x y = -(Superalgebra.koszulSign i j • f y x)

/-- Defining formula for `IsSkewSuperSymmetricBilinear`. -/
theorem isSkewSuperSymmetricBilinear_def {𝒱 : ZMod 2 → Submodule F V}
    {f : V →ₗ[F] V →ₗ[F] W} :
    IsSkewSuperSymmetricBilinear 𝒱 f =
      ∀ (i j : ZMod 2) (x y : V), x ∈ 𝒱 i → y ∈ 𝒱 j →
        f x y = -(Superalgebra.koszulSign i j • f y x) := by rfl

/-- Characterization of `IsSkewSuperSymmetricBilinear`. -/
@[simp, grind =] theorem isSkewSuperSymmetricBilinear_iff {𝒱 : ZMod 2 → Submodule F V}
    {f : V →ₗ[F] V →ₗ[F] W} :
    IsSkewSuperSymmetricBilinear 𝒱 f ↔
      ∀ (i j : ZMod 2) (x y : V), x ∈ 𝒱 i → y ∈ 𝒱 j →
        f x y = -(Superalgebra.koszulSign i j • f y x) := Iff.rfl

/-- A bilinear map `f : V →ₗ[F] V →ₗ[F] W` is non-degenerate if `∀ v : V, f v u = 0` implies
`u = 0`. -/
def IsNonDegenerateBilinear (f : V →ₗ[F] V →ₗ[F] W) : Prop :=
  ∀ u : V, (∀ v : V, f v u = 0) → u = 0

/-- Characterization of `IsNonDegenerateBilinear`. -/
@[simp, grind =] theorem isNonDegenerateBilinear_iff {f : V →ₗ[F] V →ₗ[F] W} :
    IsNonDegenerateBilinear f ↔ ∀ u : V, (∀ v : V, f v u = 0) → u = 0 := Iff.rfl

/-- For a grading-preserving skew-supersymmetric bilinear map `f`, left and right radical
membership coincide: `(∀ v, f v u = 0) ↔ (∀ v, f u v = 0)`. -/
theorem IsSkewSuperSymmetricBilinear.forall_left_eq_zero_iff_right
    {𝒱 : ZMod 2 → Submodule F V} {𝒲 : ZMod 2 → Submodule F W}
    [DirectSum.Decomposition 𝒱] [DirectSum.Decomposition 𝒲]
    {f : V →ₗ[F] V →ₗ[F] W} (hskew : IsSkewSuperSymmetricBilinear 𝒱 f)
    (hgr : IsGradingPreservingBilinear 𝒱 𝒲 f) (u : V) :
    (∀ v : V, f v u = 0) ↔ (∀ v : V, f u v = 0) := by
  have hfwd : ∀ (g : V →ₗ[F] V →ₗ[F] W), IsSkewSuperSymmetricBilinear 𝒱 g →
      IsGradingPreservingBilinear 𝒱 𝒲 g → (∀ v : V, g v u = 0) → (∀ v : V, g u v = 0) := by
    intro g hsk hg h v
    have hsplit : ∀ {j : ZMod 2} {w : V}, w ∈ 𝒱 j →
        g w u = 0 → g w (proj 𝒱 0 u) = 0 ∧ g w (proj 𝒱 1 u) = 0 := by
      intro j w hw hwu
      have hsum : g w (proj 𝒱 0 u) + g w (proj 𝒱 1 u) = 0 := by
        rw [← map_add, proj_zero_add_proj_one, hwu]
      have hp := congrArg (proj 𝒲 (j + 0)) hsum
      rw [map_add, map_zero, proj_of_mem_same 𝒲 (hg j 0 w _ hw (proj_mem 𝒱 0 u)),
        proj_of_mem_ne 𝒲 (hg j 1 w _ hw (proj_mem 𝒱 1 u))
          (by rcases eq_zero_or_eq_one j with rfl | rfl <;> decide), add_zero] at hp
      exact ⟨hp, by rwa [hp, zero_add] at hsum⟩
    have h0 := hsplit (proj_mem 𝒱 0 v) (h (proj 𝒱 0 v))
    have h1 := hsplit (proj_mem 𝒱 1 v) (h (proj 𝒱 1 v))
    have hhom : ∀ {i j : ZMod 2} {a b : V}, a ∈ 𝒱 i → b ∈ 𝒱 j → g a b = 0 → g b a = 0 :=
      fun ha hb hab ↦ by rw [hsk _ _ _ _ hb ha, hab, smul_zero, neg_zero]
    rw [← proj_zero_add_proj_one 𝒱 u, ← proj_zero_add_proj_one 𝒱 v]
    simp only [map_add, LinearMap.add_apply]
    rw [hhom (proj_mem 𝒱 0 v) (proj_mem 𝒱 0 u) h0.1, hhom (proj_mem 𝒱 0 v) (proj_mem 𝒱 1 u) h0.2,
      hhom (proj_mem 𝒱 1 v) (proj_mem 𝒱 0 u) h1.1, hhom (proj_mem 𝒱 1 v) (proj_mem 𝒱 1 u) h1.2]
    simp
  refine ⟨hfwd f hskew hgr, hfwd f.flip ?_ ?_⟩
  · intro i j x y hx hy
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
      simpa [LinearMap.flip_apply] using hskew _ _ y x hy hx
  · intro i j x y hx hy; simpa [LinearMap.flip_apply, add_comm] using hgr j i y x hy hx

/-- Symmetry of non-degeneracy for a grading-preserving skew-supersymmetric bilinear map. -/
theorem IsSkewSuperSymmetricBilinear.isNonDegenerateBilinear_iff_left
    {𝒱 : ZMod 2 → Submodule F V} {𝒲 : ZMod 2 → Submodule F W}
    [DirectSum.Decomposition 𝒱] [DirectSum.Decomposition 𝒲]
    {f : V →ₗ[F] V →ₗ[F] W} (hskew : IsSkewSuperSymmetricBilinear 𝒱 f)
    (hgr : IsGradingPreservingBilinear 𝒱 𝒲 f) :
    IsNonDegenerateBilinear f ↔ ∀ u : V, (∀ v : V, f u v = 0) → u = 0 := by
  simp only [isNonDegenerateBilinear_iff, hskew.forall_left_eq_zero_iff_right hgr]

end BilinearForms

/-! ### Section 2: Categories `SN2` ($\mathcal{SN}_2$) and `SSKE` ($\mathcal{SSKE}$) -/

section Categories

universe u

/-- An object of the category $\mathcal{SN}_2$: a finite-dimensional Lie superalgebra over `F`
which is nilpotent of class two (`derivedSubmodule ≠ ⊥` and
`derivedSubmodule ≤ centerSubmodule`). -/
structure SN2Obj (F : Type u) [Field F] where
  /-- Underlying vector space of the Lie superalgebra. -/
  carrier : Type u
  /-- Additive commutative group structure on `carrier`. -/
  addCommGroup : AddCommGroup carrier
  /-- `F`-vector space structure on `carrier`. -/
  module : Module F carrier
  /-- Finite-dimensionality over `F`. -/
  finiteDimensional : Module.Finite F carrier
  /-- Internal `ZMod 2`-grading `L = L₀ ⊕ L₁`. -/
  grading : ZMod 2 → Submodule F carrier
  /-- Internal direct-sum decomposition along `grading`. -/
  decomposition : DirectSum.Decomposition grading
  /-- Lie superalgebra structure on `(carrier, grading)`. -/
  lieSuperalgebra : LieSuperalgebra F grading
  /-- Nilpotency of class two: `[L, L] ≠ ⊥` and `[L, L] ≤ Z(L)`. -/
  isNilpotentOfClassTwo : LieSuperalgebra.IsNilpotentOfClassTwo grading

instance SN2Obj.instAddCommGroup {F : Type u} [Field F] (L : SN2Obj F) :
    AddCommGroup L.carrier := L.addCommGroup
instance SN2Obj.instModule {F : Type u} [Field F] (L : SN2Obj F) :
    Module F L.carrier := L.module
instance SN2Obj.instFiniteDimensional {F : Type u} [Field F] (L : SN2Obj F) :
    FiniteDimensional F L.carrier := L.finiteDimensional
instance SN2Obj.instDecomposition {F : Type u} [Field F] (L : SN2Obj F) :
    DirectSum.Decomposition L.grading := L.decomposition
instance SN2Obj.instLieSuperalgebra {F : Type u} [Field F] (L : SN2Obj F) :
    LieSuperalgebra F L.grading := L.lieSuperalgebra

/-- Morphisms in $\mathcal{SN}_2$: even-degree Lie superalgebra homomorphisms. -/
@[reducible, expose] def SN2Hom {F : Type u} [Field F] (L₁ L₂ : SN2Obj F) : Type u :=
  LieSuperalgebra.Hom _ L₁.grading L₂.grading

/-- Category instance on `SN2Obj F` with `SN2Hom` morphisms. -/
instance instCategorySN2Obj {F : Type u} [Field F] : CategoryTheory.Category (SN2Obj F) where
  Hom := SN2Hom
  id L := LieSuperalgebra.Hom.id _ L.grading
  comp f g := LieSuperalgebra.Hom.comp (g : LieSuperalgebra.Hom _ _ _)
    (f : LieSuperalgebra.Hom _ _ _)
  id_comp f := LieSuperalgebra.Hom.comp_id (f : LieSuperalgebra.Hom _ _ _)
  comp_id f := LieSuperalgebra.Hom.id_comp (f : LieSuperalgebra.Hom _ _ _)
  assoc f g h :=
    (LieSuperalgebra.Hom.comp_assoc (h : LieSuperalgebra.Hom _ _ _) (g : LieSuperalgebra.Hom _ _ _)
      (f : LieSuperalgebra.Hom _ _ _)).symm

/-- View a morphism `f : L₁ ⟶ L₂` in `SN2Obj F` with syntactic type `LieSuperalgebra.Hom`. -/
@[reducible, expose] def SN2Obj.homVal {F : Type u} [Field F] {L₁ L₂ : SN2Obj F} (f : L₁ ⟶ L₂) :
    LieSuperalgebra.Hom _ L₁.grading L₂.grading := f

/-- Evaluation of the identity morphism in `SN2Obj F`. -/
@[simp] theorem SN2Obj.id_apply {F : Type u} [Field F] (L : SN2Obj F) (x : L.carrier) :
    SN2Obj.homVal (𝟙 L : L ⟶ L) x = x :=
  LieSuperalgebra.Hom.id_apply x

/-- Evaluation of composite morphisms in `SN2Obj F`. -/
@[simp] theorem SN2Obj.comp_apply {F : Type u} [Field F] {L₁ L₂ L₃ : SN2Obj F}
    (f : L₁ ⟶ L₂) (g : L₂ ⟶ L₃) (x : L₁.carrier) :
    SN2Obj.homVal (f ≫ g) x = SN2Obj.homVal g (SN2Obj.homVal f x) :=
  LieSuperalgebra.Hom.comp_apply (g : LieSuperalgebra.Hom _ _ _) (f : LieSuperalgebra.Hom _ _ _) x

/-- Extensionality for morphisms in `SN2Obj F`. -/
@[ext] theorem SN2Obj.hom_ext {F : Type u} [Field F] {L₁ L₂ : SN2Obj F} {f g : L₁ ⟶ L₂}
    (h : ∀ x : L₁.carrier, SN2Obj.homVal f x = SN2Obj.homVal g x) : f = g :=
  LieSuperalgebra.Hom.ext h

/-- An object of the category $\mathcal{SSKE}$: a grading-preserving skew-supersymmetric bilinear
map `f : V × V → W` between non-trivial finite-dimensional `F`-superspaces whose image spans `W`. -/
structure SSKEObj (F : Type u) [Field F] where
  /-- Domain superspace underlying vector space. -/
  V : Type u
  /-- Additive commutative group structure on `V`. -/
  addCommGroupV : AddCommGroup V
  /-- `F`-vector space structure on `V`. -/
  moduleV : Module F V
  /-- Finite-dimensionality of `V` over `F`. -/
  finiteDimensionalV : Module.Finite F V
  /-- Non-triviality of `V`. -/
  nontrivialV : Nontrivial V
  /-- Internal `ZMod 2`-grading on `V`. -/
  𝒱 : ZMod 2 → Submodule F V
  /-- Internal direct-sum decomposition along `𝒱`. -/
  decompositionV : DirectSum.Decomposition 𝒱
  /-- Codomain superspace underlying vector space. -/
  W : Type u
  /-- Additive commutative group structure on `W`. -/
  addCommGroupW : AddCommGroup W
  /-- `F`-vector space structure on `W`. -/
  moduleW : Module F W
  /-- Finite-dimensionality of `W` over `F`. -/
  finiteDimensionalW : Module.Finite F W
  /-- Non-triviality of `W`. -/
  nontrivialW : Nontrivial W
  /-- Internal `ZMod 2`-grading on `W`. -/
  𝒲 : ZMod 2 → Submodule F W
  /-- Internal direct-sum decomposition along `𝒲`. -/
  decompositionW : DirectSum.Decomposition 𝒲
  /-- The `F`-bilinear map `f : V →ₗ[F] V →ₗ[F] W`. -/
  f : V →ₗ[F] V →ₗ[F] W
  /-- `f` preserves the `ZMod 2`-gradings (`f(V_i, V_j) ⊆ W_{i+j}`). -/
  gradingPreserving : IsGradingPreservingBilinear 𝒱 𝒲 f
  /-- `f` is skew-supersymmetric (`f(u, v) = -(-1)^{|u||v|} f(v, u)`). -/
  skewSuperSymmetric : IsSkewSuperSymmetricBilinear 𝒱 f
  /-- The image of `f` spans `W`. -/
  span_range : Submodule.span F {w : W | ∃ u v : V, f u v = w} = ⊤

instance SSKEObj.instAddCommGroupV {F : Type u} [Field F] (A : SSKEObj F) :
    AddCommGroup A.V := A.addCommGroupV
instance SSKEObj.instModuleV {F : Type u} [Field F] (A : SSKEObj F) :
    Module F A.V := A.moduleV
instance SSKEObj.instFiniteDimensionalV {F : Type u} [Field F] (A : SSKEObj F) :
    FiniteDimensional F A.V := A.finiteDimensionalV
instance SSKEObj.instNontrivialV {F : Type u} [Field F] (A : SSKEObj F) :
    Nontrivial A.V := A.nontrivialV
instance SSKEObj.instDecompositionV {F : Type u} [Field F] (A : SSKEObj F) :
    DirectSum.Decomposition A.𝒱 := A.decompositionV
instance SSKEObj.instAddCommGroupW {F : Type u} [Field F] (A : SSKEObj F) :
    AddCommGroup A.W := A.addCommGroupW
instance SSKEObj.instModuleW {F : Type u} [Field F] (A : SSKEObj F) :
    Module F A.W := A.moduleW
instance SSKEObj.instFiniteDimensionalW {F : Type u} [Field F] (A : SSKEObj F) :
    FiniteDimensional F A.W := A.finiteDimensionalW
instance SSKEObj.instNontrivialW {F : Type u} [Field F] (A : SSKEObj F) :
    Nontrivial A.W := A.nontrivialW
instance SSKEObj.instDecompositionW {F : Type u} [Field F] (A : SSKEObj F) :
    DirectSum.Decomposition A.𝒲 := A.decompositionW

/-- A morphism in $\mathcal{SSKE}$ between `A` and `B`: a pair `(δ₁, δ₂)` of degree-`0` linear
maps intertwining `A.f` and `B.f`. -/
structure SSKEHom {F : Type u} [Field F] (A B : SSKEObj F) where
  /-- Degree-`0` linear map on the domain superspaces. -/
  δ₁ : A.V →ₗ[F] B.V
  /-- Degree-`0` linear map on the codomain superspaces. -/
  δ₂ : A.W →ₗ[F] B.W
  /-- `δ₁` is homogeneous of degree `0`. -/
  isHomogeneous₁ : TauCeti.LinearMap.IsHomogeneous δ₁ A.𝒱 B.𝒱 0
  /-- `δ₂` is homogeneous of degree `0`. -/
  isHomogeneous₂ : TauCeti.LinearMap.IsHomogeneous δ₂ A.𝒲 B.𝒲 0
  /-- Intertwining condition `δ₂ (A.f u v) = B.f (δ₁ u) (δ₁ v)`. -/
  map_f : ∀ u v : A.V, δ₂ (A.f u v) = B.f (δ₁ u) (δ₁ v)

/-- Extensionality for morphisms in `SSKEObj F`. -/
@[ext] theorem SSKEHom.ext {F : Type u} [Field F] {A B : SSKEObj F} {φ ψ : SSKEHom A B}
    (h₁ : φ.δ₁ = ψ.δ₁) (h₂ : φ.δ₂ = ψ.δ₂) : φ = ψ := by
  cases φ; cases ψ; congr

/-- Category instance on `SSKEObj F` with `SSKEHom` morphisms. -/
instance instCategorySSKEObj {F : Type u} [Field F] : CategoryTheory.Category (SSKEObj F) where
  Hom := SSKEHom
  id A :=
    { δ₁ := LinearMap.id
      δ₂ := LinearMap.id
      isHomogeneous₁ := TauCeti.LinearMap.isHomogeneous_id A.𝒱
      isHomogeneous₂ := TauCeti.LinearMap.isHomogeneous_id A.𝒲
      map_f := fun _ _ ↦ rfl }
  comp φ ψ :=
    { δ₁ := ψ.δ₁.comp φ.δ₁
      δ₂ := ψ.δ₂.comp φ.δ₂
      isHomogeneous₁ := by simpa only [zero_add] using ψ.isHomogeneous₁.comp φ.isHomogeneous₁
      isHomogeneous₂ := by simpa only [zero_add] using ψ.isHomogeneous₂.comp φ.isHomogeneous₂
      map_f := fun u v ↦ by
        simp only [LinearMap.comp_apply, φ.map_f, ψ.map_f] }
  id_comp _ := SSKEHom.ext (LinearMap.comp_id _) (LinearMap.comp_id _)
  comp_id _ := SSKEHom.ext (LinearMap.id_comp _) (LinearMap.id_comp _)
  assoc _ _ _ := SSKEHom.ext (LinearMap.comp_assoc _ _ _) (LinearMap.comp_assoc _ _ _)

/-- Evaluation of `(𝟙 A).δ₁`. -/
@[simp] theorem SSKEObj.id_δ₁ {F : Type u} [Field F] (A : SSKEObj F) :
    (𝟙 A : A ⟶ A).δ₁ = LinearMap.id := by rfl

/-- Evaluation of `(𝟙 A).δ₂`. -/
@[simp] theorem SSKEObj.id_δ₂ {F : Type u} [Field F] (A : SSKEObj F) :
    (𝟙 A : A ⟶ A).δ₂ = LinearMap.id := by rfl

/-- Evaluation of `(φ ≫ ψ).δ₁`. -/
@[simp] theorem SSKEObj.comp_δ₁ {F : Type u} [Field F] {A B C : SSKEObj F}
    (φ : A ⟶ B) (ψ : B ⟶ C) : (φ ≫ ψ).δ₁ = ψ.δ₁.comp φ.δ₁ := by rfl

/-- Evaluation of `(φ ≫ ψ).δ₂`. -/
@[simp] theorem SSKEObj.comp_δ₂ {F : Type u} [Field F] {A B C : SSKEObj F}
    (φ : A ⟶ B) (ψ : B ⟶ C) : (φ ≫ ψ).δ₂ = ψ.δ₂.comp φ.δ₂ := by rfl

/-- Decomposability of an object `A` of $\mathcal{SSKE}$ (Definition `\label{def3222}`): `A.V`
splits into a non-trivial direct sum `V₁ ⊕ V₂` of graded submodules such that `A.f v₁ v₂ = 0` for
all `v₁ ∈ V₁` and `v₂ ∈ V₂`. -/
structure IsDecomposableSSKE {F : Type u} [Field F] (A : SSKEObj F) where
  /-- First graded summand of `A.V`. -/
  V₁ : Submodule F A.V
  /-- Second graded summand of `A.V`. -/
  V₂ : Submodule F A.V
  /-- Complementary direct-sum condition `A.V = V₁ ⊕ V₂`. -/
  isCompl : IsCompl V₁ V₂
  /-- `V₁` is a graded submodule of `(A.V, A.𝒱)`. -/
  isGradedV₁ : Superalgebra.IsGradedSubmodule A.𝒱 V₁
  /-- `V₂` is a graded submodule of `(A.V, A.𝒱)`. -/
  isGradedV₂ : Superalgebra.IsGradedSubmodule A.𝒱 V₂
  /-- Non-triviality of `V₁`. -/
  nontrivialV₁ : Nontrivial V₁
  /-- Non-triviality of `V₂`. -/
  nontrivialV₂ : Nontrivial V₂
  /-- Orthogonality `A.f v₁ v₂ = 0` for all `v₁ ∈ V₁` and `v₂ ∈ V₂`. -/
  orthogonal : ∀ v₁ ∈ V₁, ∀ v₂ ∈ V₂, A.f v₁ v₂ = 0

private lemma isGradedSpanBilinear {F V W : Type*} [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] {𝒱 : ZMod 2 → Submodule F V} {𝒲 : ZMod 2 → Submodule F W}
    [DirectSum.Decomposition 𝒱] [DirectSum.Decomposition 𝒲]
    {f : V →ₗ[F] V →ₗ[F] W} (hgr : IsGradingPreservingBilinear 𝒱 𝒲 f)
    {S : Submodule F V} (hS : Superalgebra.IsGradedSubmodule 𝒱 S) :
    Superalgebra.IsGradedSubmodule 𝒲
      (Submodule.span F {w : W | ∃ u ∈ S, ∃ v ∈ S, f u v = w}) := by
  intro i
  change Submodule.span F _ ≤ (Submodule.span F _).comap (proj 𝒲 i)
  rw [Submodule.span_le]
  rintro _ ⟨u, hu, v, hv, rfl⟩
  have hhom : ∀ {p q : ZMod 2} {a b : V}, a ∈ 𝒱 p → a ∈ S → b ∈ 𝒱 q → b ∈ S →
      proj 𝒲 i (f a b) ∈ Submodule.span F {w : W | ∃ u ∈ S, ∃ v ∈ S, f u v = w} := by
    intro p q a b ha haS hb hbS
    by_cases hpq : p + q = i
    · rw [proj_of_mem_same 𝒲 (hpq ▸ hgr p q a b ha hb)]
      exact Submodule.subset_span ⟨a, haS, b, hbS, rfl⟩
    · rw [proj_of_mem_ne 𝒲 (hgr p q a b ha hb) hpq]
      exact zero_mem _
  change proj 𝒲 i (f u v) ∈ Submodule.span F {w : W | ∃ u ∈ S, ∃ v ∈ S, f u v = w}
  rw [← proj_zero_add_proj_one 𝒱 u, ← proj_zero_add_proj_one 𝒱 v]
  simp only [map_add, LinearMap.add_apply]
  refine add_mem (add_mem ?_ ?_) (add_mem ?_ ?_) <;>
    exact hhom (proj_mem 𝒱 _ _) (hS _ _ hu) (proj_mem 𝒱 _ _) (hS _ _ hv)

private def restrictSSKEObj {F : Type u} [Field F] (A : SSKEObj F)
    (S : Submodule F A.V) (hS : Superalgebra.IsGradedSubmodule A.𝒱 S) (hnS : Nontrivial S)
    (T : Submodule F A.W) (hT : Superalgebra.IsGradedSubmodule A.𝒲 T) (hnT : Nontrivial T)
    (hT_span : Submodule.span F {w : A.W | ∃ u ∈ S, ∃ v ∈ S, A.f u v = w} = T)
    (g : ↥S →ₗ[F] ↥S →ₗ[F] ↥T) (hg : ∀ u v : ↥S, (g u v : A.W) = A.f u.1 v.1) :
    SSKEObj F where
  V := ↥S
  addCommGroupV := inferInstance
  moduleV := inferInstance
  finiteDimensionalV := inferInstance
  nontrivialV := hnS
  𝒱 := Superalgebra.subGrading A.𝒱 S
  decompositionV := Superalgebra.decompositionSubGrading A.𝒱 hS
  W := ↥T
  addCommGroupW := inferInstance
  moduleW := inferInstance
  finiteDimensionalW := inferInstance
  nontrivialW := hnT
  𝒲 := Superalgebra.subGrading A.𝒲 T
  decompositionW := Superalgebra.decompositionSubGrading A.𝒲 hT
  f := g
  gradingPreserving := fun i j u v hu hv ↦ by
    change (g u v : A.W) ∈ A.𝒲 (i + j); rw [hg]; exact A.gradingPreserving i j u.1 v.1 hu hv
  skewSuperSymmetric := fun i j u v hu hv ↦ Subtype.ext <| by
    change (g u v : A.W) = -((Superalgebra.koszulSign i j • g v u : ↥T) : A.W)
    rw [Submodule.coe_smul_of_tower, hg, hg]; exact A.skewSuperSymmetric i j u.1 v.1 hu hv
  span_range := by
    refine eq_top_iff.mpr fun w _ ↦ ?_
    have hle : T ≤ (Submodule.span F {z : ↥T | ∃ u v : ↥S, g u v = z}).map T.subtype := by
      conv_lhs => rw [← hT_span]
      rw [Submodule.span_le]
      rintro _ ⟨u, hu, v, hv, rfl⟩
      exact ⟨g ⟨u, hu⟩ ⟨v, hv⟩,
        Submodule.subset_span ⟨⟨u, hu⟩, ⟨v, hv⟩, rfl⟩,
        hg ⟨u, hu⟩ ⟨v, hv⟩⟩
    obtain ⟨z, hz, hzw⟩ := Submodule.mem_map.mp (hle w.2)
    rwa [← Subtype.ext hzw]

section DecomposableAPI

variable {F : Type u} [Field F] {A : SSKEObj F} (h : IsDecomposableSSKE A)

/-- First image subspace `W₁ = span(f(V₁, V₁))` of a decomposable object. -/
def IsDecomposableSSKE.W₁ : Submodule F A.W :=
  Submodule.span F {w : A.W | ∃ u ∈ h.V₁, ∃ v ∈ h.V₁, A.f u v = w}

/-- Defining formula for `IsDecomposableSSKE.W₁`. -/
theorem IsDecomposableSSKE.W₁_def :
    h.W₁ = Submodule.span F {w : A.W | ∃ u ∈ h.V₁, ∃ v ∈ h.V₁, A.f u v = w} := by rfl

/-- Second image subspace `W₂ = span(f(V₂, V₂))` of a decomposable object. -/
def IsDecomposableSSKE.W₂ : Submodule F A.W :=
  Submodule.span F {w : A.W | ∃ u ∈ h.V₂, ∃ v ∈ h.V₂, A.f u v = w}

/-- Defining formula for `IsDecomposableSSKE.W₂`. -/
theorem IsDecomposableSSKE.W₂_def :
    h.W₂ = Submodule.span F {w : A.W | ∃ u ∈ h.V₂, ∃ v ∈ h.V₂, A.f u v = w} := by rfl

/-- `h.W₁` is a graded submodule of `(A.W, A.𝒲)`. -/
theorem IsDecomposableSSKE.isGradedW₁ : Superalgebra.IsGradedSubmodule A.𝒲 h.W₁ :=
  isGradedSpanBilinear A.gradingPreserving h.isGradedV₁

/-- `h.W₂` is a graded submodule of `(A.W, A.𝒲)`. -/
theorem IsDecomposableSSKE.isGradedW₂ : Superalgebra.IsGradedSubmodule A.𝒲 h.W₂ :=
  isGradedSpanBilinear A.gradingPreserving h.isGradedV₂

/-- `A.f` vanishes on `V₂ × V₁` as well as `V₁ × V₂`. -/
theorem IsDecomposableSSKE.orthogonal_symm {v₁ v₂ : A.V} (hv₁ : v₁ ∈ h.V₁) (hv₂ : v₂ ∈ h.V₂) :
    A.f v₂ v₁ = 0 := by
  have hhom : ∀ {i j : ZMod 2} {a b : A.V}, a ∈ A.𝒱 i → a ∈ h.V₁ → b ∈ A.𝒱 j → b ∈ h.V₂ →
      A.f b a = 0 := fun ha ha₁ hb hb₂ ↦ by
    rw [A.skewSuperSymmetric _ _ _ _ hb ha, h.orthogonal _ ha₁ _ hb₂, smul_zero, neg_zero]
  rw [← proj_zero_add_proj_one A.𝒱 v₂, ← proj_zero_add_proj_one A.𝒱 v₁]
  simp only [map_add, LinearMap.add_apply]
  rw [hhom (proj_mem A.𝒱 0 v₁) (h.isGradedV₁ 0 v₁ hv₁) (proj_mem A.𝒱 0 v₂) (h.isGradedV₂ 0 v₂ hv₂),
    hhom (proj_mem A.𝒱 1 v₁) (h.isGradedV₁ 1 v₁ hv₁) (proj_mem A.𝒱 0 v₂) (h.isGradedV₂ 0 v₂ hv₂),
    hhom (proj_mem A.𝒱 0 v₁) (h.isGradedV₁ 0 v₁ hv₁) (proj_mem A.𝒱 1 v₂) (h.isGradedV₂ 1 v₂ hv₂),
    hhom (proj_mem A.𝒱 1 v₁) (h.isGradedV₁ 1 v₁ hv₁) (proj_mem A.𝒱 1 v₂) (h.isGradedV₂ 1 v₂ hv₂)]
  simp

/-- For a decomposable object `A`, `W₁ ⊔ W₂ = ⊤`. -/
theorem IsDecomposableSSKE.W₁_sup_W₂_eq_top : h.W₁ ⊔ h.W₂ = ⊤ := by
  refine eq_top_iff.mpr ?_
  rw [← A.span_range, Submodule.span_le]
  rintro _ ⟨u, v, rfl⟩
  have hu : u ∈ h.V₁ ⊔ h.V₂ := by rw [h.isCompl.sup_eq_top]; trivial
  have hv : v ∈ h.V₁ ⊔ h.V₂ := by rw [h.isCompl.sup_eq_top]; trivial
  rcases Submodule.mem_sup.mp hu with ⟨u₁, hu₁, u₂, hu₂, rfl⟩
  rcases Submodule.mem_sup.mp hv with ⟨v₁, hv₁, v₂, hv₂, rfl⟩
  simp only [map_add, LinearMap.add_apply, h.orthogonal u₁ hu₁ v₂ hv₂,
    h.orthogonal_symm hv₁ hu₂, add_zero, zero_add]
  exact Submodule.add_mem_sup
    (Submodule.subset_span ⟨u₁, hu₁, v₁, hv₁, rfl⟩)
    (Submodule.subset_span ⟨u₂, hu₂, v₂, hv₂, rfl⟩)

/-- At least one of `h.W₁` and `h.W₂` is non-trivial. -/
theorem IsDecomposableSSKE.nontrivial_W₁_or_W₂ : Nontrivial h.W₁ ∨ Nontrivial h.W₂ := by
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨h1, h2⟩
  have htop : (⊤ : Submodule F A.W) = ⊥ := by
    rw [← h.W₁_sup_W₂_eq_top, Submodule.subsingleton_iff_eq_bot.mp h1,
      Submodule.subsingleton_iff_eq_bot.mp h2, bot_sup_eq]
  obtain ⟨w, hw⟩ := exists_ne (0 : A.W)
  exact hw ((Submodule.mem_bot F).mp (by rw [← htop]; trivial))

/-- Restricted bilinear map `f₁ : V₁ →ₗ[F] V₁ →ₗ[F] W₁` of a decomposable object. -/
def IsDecomposableSSKE.f₁ : ↥h.V₁ →ₗ[F] ↥h.V₁ →ₗ[F] ↥h.W₁ :=
  LinearMap.mk₂ F (fun u v ↦ ⟨A.f u.1 v.1, Submodule.subset_span ⟨u.1, u.2, v.1, v.2, rfl⟩⟩)
    (fun _ _ _ ↦ Subtype.ext (by simp)) (fun _ _ _ ↦ Subtype.ext (by simp))
    (fun _ _ _ ↦ Subtype.ext (by simp)) (fun _ _ _ ↦ Subtype.ext (by simp))

/-- Restricted bilinear map `f₂ : V₂ →ₗ[F] V₂ →ₗ[F] W₂` of a decomposable object. -/
def IsDecomposableSSKE.f₂ : ↥h.V₂ →ₗ[F] ↥h.V₂ →ₗ[F] ↥h.W₂ :=
  LinearMap.mk₂ F (fun u v ↦ ⟨A.f u.1 v.1, Submodule.subset_span ⟨u.1, u.2, v.1, v.2, rfl⟩⟩)
    (fun _ _ _ ↦ Subtype.ext (by simp)) (fun _ _ _ ↦ Subtype.ext (by simp))
    (fun _ _ _ ↦ Subtype.ext (by simp)) (fun _ _ _ ↦ Subtype.ext (by simp))

/-- When `h.W₁` is non-trivial, the first summand `f₁ : V₁ × V₁ → W₁` is an object of
$\mathcal{SSKE}$ (sharp form of Definition `\label{def3222}`). -/
def IsDecomposableSSKE.toSSKEObj₁ (hw₁ : Nontrivial h.W₁) : SSKEObj F :=
  restrictSSKEObj A h.V₁ h.isGradedV₁ h.nontrivialV₁ h.W₁ h.isGradedW₁ hw₁ rfl h.f₁ fun _ _ ↦ rfl

/-- When `h.W₂` is non-trivial, the second summand `f₂ : V₂ × V₂ → W₂` is an object of
$\mathcal{SSKE}$ (sharp form of Definition `\label{def3222}`). -/
def IsDecomposableSSKE.toSSKEObj₂ (hw₂ : Nontrivial h.W₂) : SSKEObj F :=
  restrictSSKEObj A h.V₂ h.isGradedV₂ h.nontrivialV₂ h.W₂ h.isGradedW₂ hw₂ rfl h.f₂ fun _ _ ↦ rfl

end DecomposableAPI

end Categories

/-! ### Section 3: Functor $\mathcal{B} : \mathcal{SN}_2 \to \mathcal{SSKE}$ and Lie superalgebra
$L_f$ -/

section Functors

universe u

private lemma bracket_eq_zero_of_mem_center_right {R L : Type*} [CommRing R] [AddCommGroup L]
    [Module R L] (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]
    (x : L) {y : L} (hy : y ∈ centerSubmodule ℒ) : bracket ℒ x y = 0 := by
  have hhom : ∀ {i j : ZMod 2} {a b : L},
      a ∈ ℒ i → b ∈ ℒ j → b ∈ centerSubmodule ℒ → bracket ℒ a b = 0 :=
    fun {i j a b} ha hb hbZ ↦ by
      rw [bracket_skew ha hb, (mem_centerSubmodule_iff ℒ).mp hbZ a, smul_zero, neg_zero]
  rw [← proj_zero_add_proj_one ℒ x, ← proj_zero_add_proj_one ℒ y]
  simp only [map_add, LinearMap.add_apply]
  rw [hhom (proj_mem ℒ 0 x) (proj_mem ℒ 0 y) (isGradedSubmodule_centerSubmodule ℒ 0 y hy),
      hhom (proj_mem ℒ 0 x) (proj_mem ℒ 1 y) (isGradedSubmodule_centerSubmodule ℒ 1 y hy),
      hhom (proj_mem ℒ 1 x) (proj_mem ℒ 0 y) (isGradedSubmodule_centerSubmodule ℒ 0 y hy),
      hhom (proj_mem ℒ 1 x) (proj_mem ℒ 1 y) (isGradedSubmodule_centerSubmodule ℒ 1 y hy)]
  simp

private def derivedBracketRight {F : Type u} [Field F] (L : SN2Obj F) (x : L.carrier) :
    (L.carrier ⧸ derivedSubmodule L.grading) →ₗ[F] ↥(derivedSubmodule L.grading) :=
  (derivedSubmodule L.grading).liftQ
    ((bracket L.grading x).codRestrict (derivedSubmodule L.grading)
      (bracket_mem_derivedSubmodule L.grading x))
    fun _ hy ↦ (LinearMap.mem_ker).mpr (Subtype.ext <|
      bracket_eq_zero_of_mem_center_right L.grading x
        (((LieSuperalgebra.isNilpotentOfClassTwo_iff L.grading).mp L.isNilpotentOfClassTwo).2 hy))

/-- The bilinear map `f_L : (L ⧸ L²) →ₗ[F] (L ⧸ L²) →ₗ[F] L²` defined by
`f_L(x + L², y + L²) = [x, y]` (Equation `\label{eq11}`). -/
def toSSKEBilinearMap {F : Type u} [Field F] (L : SN2Obj F) :
    (L.carrier ⧸ derivedSubmodule L.grading) →ₗ[F]
      (L.carrier ⧸ derivedSubmodule L.grading) →ₗ[F] ↥(derivedSubmodule L.grading) :=
  (derivedSubmodule L.grading).liftQ
    { toFun := derivedBracketRight L
      map_add' := fun _ _ ↦ LinearMap.ext fun q ↦
        Submodule.Quotient.induction_on (derivedSubmodule L.grading) q fun _ ↦
          Subtype.ext (by simp [derivedBracketRight])
      map_smul' := fun _ _ ↦ LinearMap.ext fun q ↦
        Submodule.Quotient.induction_on (derivedSubmodule L.grading) q fun _ ↦
          Subtype.ext (by simp [derivedBracketRight]) }
    fun x hx ↦ (LinearMap.mem_ker).mpr (LinearMap.ext fun q ↦
      Submodule.Quotient.induction_on (derivedSubmodule L.grading) q fun y ↦ Subtype.ext <|
        (mem_centerSubmodule_iff L.grading).mp
          (((LieSuperalgebra.isNilpotentOfClassTwo_iff L.grading).mp
            L.isNilpotentOfClassTwo).2 hx) y)

/-- Evaluation of `toSSKEBilinearMap L` on quotient cosets. -/
@[simp] theorem toSSKEBilinearMap_mkQ {F : Type u} [Field F] (L : SN2Obj F) (x y : L.carrier) :
    toSSKEBilinearMap L (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) =
      ⟨bracket L.grading x y, bracket_mem_derivedSubmodule L.grading x y⟩ := by rfl

/-- Object assignment of the functor $\mathcal{B} : \mathcal{SN}_2 \to \mathcal{SSKE}$, sending
`L` to `f_L : (L ⧸ L²) × (L ⧸ L²) → L²` (Equation `\label{eq11}`). -/
@[expose] def toSSKEObj {F : Type u} [Field F] (L : SN2Obj F) : SSKEObj F where
  V := L.carrier ⧸ derivedSubmodule L.grading
  addCommGroupV := inferInstance
  moduleV := inferInstance
  finiteDimensionalV := inferInstance
  nontrivialV := by
    rw [Submodule.Quotient.nontrivial_iff]
    intro htop
    have hcl2 := (LieSuperalgebra.isNilpotentOfClassTwo_iff L.grading).mp L.isNilpotentOfClassTwo
    refine hcl2.1 (le_bot_iff.mp ((derivedSubmodule_le_iff L.grading).mpr fun x y ↦ ?_))
    rw [Submodule.mem_bot]
    exact (mem_centerSubmodule_iff L.grading).mp (hcl2.2 (htop ▸ trivial)) y
  𝒱 := quotientGrading L.grading (derivedSubmodule L.grading)
  decompositionV :=
    decompositionQuotientGrading L.grading (isGradedSubmodule_derivedSubmodule L.grading)
  W := ↥(derivedSubmodule L.grading)
  addCommGroupW := inferInstance
  moduleW := inferInstance
  finiteDimensionalW := inferInstance
  nontrivialW := Submodule.nontrivial_iff_ne_bot.mpr
    ((LieSuperalgebra.isNilpotentOfClassTwo_iff L.grading).mp L.isNilpotentOfClassTwo).1
  𝒲 := Superalgebra.subGrading L.grading (derivedSubmodule L.grading)
  decompositionW :=
    Superalgebra.decompositionSubGrading L.grading (isGradedSubmodule_derivedSubmodule L.grading)
  f := toSSKEBilinearMap L
  gradingPreserving := isGradingPreservingBilinear_iff.mpr fun i j u v hu hv ↦ by
    rcases (mem_quotientGrading_iff).mp hu with ⟨x, hx, rfl⟩
    rcases (mem_quotientGrading_iff).mp hv with ⟨y, hy, rfl⟩
    exact bracket_mem_grading hx hy
  skewSuperSymmetric := isSkewSuperSymmetricBilinear_iff.mpr fun i j u v hu hv ↦ by
    rcases (mem_quotientGrading_iff).mp hu with ⟨x, hx, rfl⟩
    rcases (mem_quotientGrading_iff).mp hv with ⟨y, hy, rfl⟩
    refine Subtype.ext ?_
    change bracket L.grading x y =
      -((Superalgebra.koszulSign i j •
          (⟨bracket L.grading y x, bracket_mem_derivedSubmodule L.grading y x⟩ :
            ↥(derivedSubmodule L.grading)) : ↥(derivedSubmodule L.grading)) : L.carrier)
    rw [Submodule.coe_smul_of_tower]; exact bracket_skew hx hy
  span_range := by
    refine eq_top_iff.mpr fun w _ ↦ ?_
    have hle : derivedSubmodule L.grading ≤
        (Submodule.span F {y : ↥(derivedSubmodule L.grading) |
          ∃ u v : L.carrier ⧸ derivedSubmodule L.grading, toSSKEBilinearMap L u v = y}).map
          (derivedSubmodule L.grading).subtype := by
      rw [derivedSubmodule_le_iff]
      intro x y
      exact ⟨toSSKEBilinearMap L (Submodule.Quotient.mk x) (Submodule.Quotient.mk y),
        Submodule.subset_span
          ⟨Submodule.Quotient.mk x, Submodule.Quotient.mk y, toSSKEBilinearMap_mkQ L x y⟩,
        rfl⟩
    obtain ⟨z, hz, hzw⟩ := Submodule.mem_map.mp (hle w.2)
    rwa [← Subtype.ext hzw]

/-- Underlying domain space of `toSSKEObj L`. -/
@[simp] theorem toSSKEObj_V {F : Type u} [Field F] (L : SN2Obj F) :
    (toSSKEObj L).V = (L.carrier ⧸ derivedSubmodule L.grading) := by rfl

/-- Underlying codomain space of `toSSKEObj L`. -/
@[simp] theorem toSSKEObj_W {F : Type u} [Field F] (L : SN2Obj F) :
    (toSSKEObj L).W = ↥(derivedSubmodule L.grading) := by rfl

/-- Underlying bilinear map of `toSSKEObj L`. -/
@[simp] theorem toSSKEObj_f {F : Type u} [Field F] (L : SN2Obj F) :
    (toSSKEObj L).f = toSSKEBilinearMap L := by rfl

/-- Canonical `F`-linear identification
`(toSSKEObj L).V ≃ₗ[F] (L.carrier ⧸ derivedSubmodule L.grading)`. -/
@[expose] def toSSKEVEquiv {F : Type u} [Field F] (L : SN2Obj F) :
    (toSSKEObj L).V ≃ₗ[F] (L.carrier ⧸ derivedSubmodule L.grading) :=
  LinearEquiv.refl F (L.carrier ⧸ derivedSubmodule L.grading)

/-- Canonical `F`-linear identification `(toSSKEObj L).W ≃ₗ[F] ↥(derivedSubmodule L.grading)`. -/
@[expose] def toSSKEWEquiv {F : Type u} [Field F] (L : SN2Obj F) :
    (toSSKEObj L).W ≃ₗ[F] ↥(derivedSubmodule L.grading) :=
  LinearEquiv.refl F ↥(derivedSubmodule L.grading)

/-- Evaluation of `(toSSKEObj L).f` on quotient cosets. -/
theorem toSSKEObj_f_mkQ {F : Type u} [Field F] (L : SN2Obj F) (x y : L.carrier) :
    (toSSKEObj L).f ((toSSKEVEquiv L).symm (Submodule.Quotient.mk x))
      ((toSSKEVEquiv L).symm (Submodule.Quotient.mk y)) =
      (toSSKEWEquiv L).symm
        ⟨bracket L.grading x y, bracket_mem_derivedSubmodule L.grading x y⟩ :=
  toSSKEBilinearMap_mkQ L x y

/-- Every morphism `δ : L₁ ⟶ L₂` maps `[L₁, L₁]` into `[L₂, L₂]`. -/
theorem hom_map_derivedSubmodule_le {F : Type u} [Field F] {L₁ L₂ : SN2Obj F}
    (δ : L₁ ⟶ L₂) :
    derivedSubmodule L₁.grading ≤
      (derivedSubmodule L₂.grading).comap (SN2Obj.homVal δ).toLinearMap := by
  rw [derivedSubmodule_le_iff]
  intro x y
  change SN2Obj.homVal δ (bracket L₁.grading x y) ∈ derivedSubmodule L₂.grading
  rw [(SN2Obj.homVal δ).map_bracket]
  exact bracket_mem_derivedSubmodule L₂.grading (SN2Obj.homVal δ x) (SN2Obj.homVal δ y)

/-- Morphism assignment `(δ₁, δ₂)` of the functor $\mathcal{B} : \mathcal{SN}_2 \to \mathcal{SSKE}$
(Equation `\label{eq12}`). -/
def toSSKEHom {F : Type u} [Field F] {L₁ L₂ : SN2Obj F} (δ : L₁ ⟶ L₂) :
    toSSKEObj L₁ ⟶ toSSKEObj L₂ where
  δ₁ := (derivedSubmodule L₁.grading).mapQ (derivedSubmodule L₂.grading)
    (SN2Obj.homVal δ).toLinearMap (hom_map_derivedSubmodule_le δ)
  δ₂ := (SN2Obj.homVal δ).toLinearMap.restrict (hom_map_derivedSubmodule_le δ)
  isHomogeneous₁ := TauCeti.LinearMap.isHomogeneous_def.mpr fun i q hq ↦ by
    rcases (mem_quotientGrading_iff).mp hq with ⟨x, hx, rfl⟩
    rw [add_zero]
    exact (mem_quotientGrading_iff).mpr
      ⟨SN2Obj.homVal δ x, (SN2Obj.homVal δ).map_mem_grading hx, rfl⟩
  isHomogeneous₂ := TauCeti.LinearMap.isHomogeneous_def.mpr fun i w hw ↦ by
    rw [add_zero]; exact (SN2Obj.homVal δ).map_mem_grading hw
  map_f := fun u v ↦
    Submodule.Quotient.induction_on (derivedSubmodule L₁.grading) u fun x ↦
      Submodule.Quotient.induction_on (derivedSubmodule L₁.grading) v fun y ↦ Subtype.ext <| by
        change SN2Obj.homVal δ (bracket L₁.grading x y) =
          bracket L₂.grading (SN2Obj.homVal δ x) (SN2Obj.homVal δ y)
        exact (SN2Obj.homVal δ).map_bracket x y

/-- Evaluation of `(toSSKEHom δ).δ₁` on quotient cosets. -/
@[simp] theorem toSSKEHom_δ₁_apply {F : Type u} [Field F] {L₁ L₂ : SN2Obj F} (δ : L₁ ⟶ L₂)
    (x : L₁.carrier) :
    (toSSKEHom δ).δ₁ ((toSSKEVEquiv L₁).symm (Submodule.Quotient.mk x)) =
      (toSSKEVEquiv L₂).symm (Submodule.Quotient.mk (SN2Obj.homVal δ x)) := by rfl

/-- Evaluation of `(toSSKEHom δ).δ₂` as subtype restriction. -/
@[simp] theorem toSSKEHom_δ₂_apply {F : Type u} [Field F] {L₁ L₂ : SN2Obj F} (δ : L₁ ⟶ L₂)
    (w : ↥(derivedSubmodule L₁.grading)) :
    toSSKEWEquiv L₂ ((toSSKEHom δ).δ₂ ((toSSKEWEquiv L₁).symm w)) =
      ⟨SN2Obj.homVal δ w.1, hom_map_derivedSubmodule_le δ w.2⟩ := by rfl

/-- The functor $\mathcal{B} : \mathcal{SN}_2 \to \mathcal{SSKE}$ (Theorem `\label{th33}`). -/
@[expose] def functorB {F : Type u} [Field F] : SN2Obj F ⥤ SSKEObj F where
  obj := toSSKEObj
  map := toSSKEHom
  map_id L := SSKEHom.ext
    (LinearMap.ext fun q ↦ by
      obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective (derivedSubmodule L.grading)
        (toSSKEVEquiv L q)
      have hq : q = (toSSKEVEquiv L).symm (Submodule.Quotient.mk x) :=
        (toSSKEVEquiv L).injective (hx.symm.trans ((toSSKEVEquiv L).apply_symm_apply _).symm)
      rw [hq, toSSKEHom_δ₁_apply, SN2Obj.id_apply, SSKEObj.id_δ₁, LinearMap.id_apply])
    (LinearMap.ext fun w ↦ (toSSKEWEquiv L).injective (Subtype.ext <| by
      have hw : w = (toSSKEWEquiv L).symm (toSSKEWEquiv L w) :=
        ((toSSKEWEquiv L).symm_apply_apply w).symm
      rw [hw, toSSKEHom_δ₂_apply]
      change SN2Obj.homVal (𝟙 L) (toSSKEWEquiv L w).1 =
        (toSSKEWEquiv L (SSKEHom.δ₂ (𝟙 (toSSKEObj L)) ((toSSKEWEquiv L).symm (toSSKEWEquiv L w)))).1
      rw [SN2Obj.id_apply, SSKEObj.id_δ₂, LinearMap.id_apply, LinearEquiv.apply_symm_apply]))
  map_comp f g := SSKEHom.ext
    (LinearMap.ext fun q ↦ by
      obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective (derivedSubmodule _) (toSSKEVEquiv _ q)
      have hq : q = (toSSKEVEquiv _).symm (Submodule.Quotient.mk x) :=
        (toSSKEVEquiv _).injective (hx.symm.trans ((toSSKEVEquiv _).apply_symm_apply _).symm)
      rw [hq, toSSKEHom_δ₁_apply, SN2Obj.comp_apply, SSKEObj.comp_δ₁, LinearMap.comp_apply,
        toSSKEHom_δ₁_apply, toSSKEHom_δ₁_apply])
    (LinearMap.ext fun w ↦ (toSSKEWEquiv _).injective (Subtype.ext <| by
      have hw : w = (toSSKEWEquiv _).symm (toSSKEWEquiv _ w) :=
        ((toSSKEWEquiv _).symm_apply_apply w).symm
      have hL : (toSSKEWEquiv _ ((toSSKEHom (f ≫ g)).δ₂ w)).1 =
          SN2Obj.homVal g (SN2Obj.homVal f (toSSKEWEquiv _ w).1) := by
        conv_lhs => rw [hw, toSSKEHom_δ₂_apply]
        exact SN2Obj.comp_apply f g (toSSKEWEquiv _ w).1
      have hR : (toSSKEWEquiv _ ((toSSKEHom f ≫ toSSKEHom g).δ₂ w)).1 =
          SN2Obj.homVal g (SN2Obj.homVal f (toSSKEWEquiv _ w).1) := by
        rw [SSKEObj.comp_δ₂, LinearMap.comp_apply]
        have h1' : (toSSKEWEquiv _) ((toSSKEHom f).δ₂ w) =
            ⟨SN2Obj.homVal f (toSSKEWEquiv _ w).1,
              hom_map_derivedSubmodule_le f (toSSKEWEquiv _ w).2⟩ := by
          conv_lhs => rw [hw]
          exact toSSKEHom_δ₂_apply f _
        have h1 : (toSSKEHom f).δ₂ w =
            (toSSKEWEquiv _).symm
              ⟨SN2Obj.homVal f (toSSKEWEquiv _ w).1,
                hom_map_derivedSubmodule_le f (toSSKEWEquiv _ w).2⟩ :=
          (toSSKEWEquiv _).injective (h1'.trans ((toSSKEWEquiv _).apply_symm_apply _).symm)
        rw [h1, toSSKEHom_δ₂_apply]
      exact hL.trans hR.symm))

/-- Object action of `functorB`. -/
@[simp] theorem functorB_obj {F : Type u} [Field F] (L : SN2Obj F) :
    (functorB (F := F)).obj L = toSSKEObj L := by rfl

/-- Morphism action of `functorB`. -/
@[simp] theorem functorB_map {F : Type u} [Field F] {L₁ L₂ : SN2Obj F} (δ : L₁ ⟶ L₂) :
    (functorB (F := F)).map δ = toSSKEHom δ := by rfl

/-- The Lie superbracket `[(u, w), (u', w')] = (0, f(u, u'))` on `A.V × A.W`
(Equation `\label{eq333}`). -/
def ofSSKEBracket {F : Type u} [Field F] (A : SSKEObj F) :
    (A.V × A.W) →ₗ[F] (A.V × A.W) →ₗ[F] (A.V × A.W) :=
  LinearMap.mk₂ F (fun p q ↦ (0, A.f p.1 q.1))
    (fun _ _ _ ↦ Prod.ext (by simp) (by simp)) (fun _ _ _ ↦ Prod.ext (by simp) (by simp))
    (fun _ _ _ ↦ Prod.ext (by simp) (by simp)) (fun _ _ _ ↦ Prod.ext (by simp) (by simp))

/-- Evaluation of `ofSSKEBracket A`. -/
@[simp] theorem ofSSKEBracket_apply {F : Type u} [Field F] (A : SSKEObj F)
    (p q : A.V × A.W) : ofSSKEBracket A p q = (0, A.f p.1 q.1) := by rfl

/-- The Lie superalgebra structure on `A.V × A.W` associated to `A : SSKEObj F`
(Equation `\label{eq333}`). -/
@[instance_reducible] def ofSSKELieSuperalgebra {F : Type u} [Field F] (A : SSKEObj F) :
    let _ := decompositionDirectProdGrading A.𝒱 A.𝒲
    LieSuperalgebra F (directProdGrading A.𝒱 A.𝒲) :=
  let _ := decompositionDirectProdGrading A.𝒱 A.𝒲
  { bracket := ofSSKEBracket A
    bracket_mem_grading := fun {i j _ _} hp hq ↦ by
      rw [mem_directProdGrading_iff] at hp hq ⊢
      exact ⟨zero_mem _, A.gradingPreserving i j _ _ hp.1 hq.1⟩
    bracket_skew := fun {i j p q} hp hq ↦ by
      rw [mem_directProdGrading_iff] at hp hq
      refine Prod.ext (by simp) ?_
      change A.f p.1 q.1 = -((Superalgebra.koszulSign i j • (0, A.f q.1 p.1) : A.V × A.W).2)
      rw [Prod.smul_snd]; exact A.skewSuperSymmetric i j p.1 q.1 hp.1 hq.1
    bracket_jacobi := fun {_ _ _ _} _ _ _ ↦ Prod.ext (by simp) (by simp) }

/-- Evaluation of `(ofSSKELieSuperalgebra A).bracket`. -/
@[simp] theorem ofSSKELieSuperalgebra_bracket_apply {F : Type u} [Field F] (A : SSKEObj F)
    (p q : A.V × A.W) :
    let _ := decompositionDirectProdGrading A.𝒱 A.𝒲
    (ofSSKELieSuperalgebra A).bracket p q = (0, A.f p.1 q.1) := by rfl

/-- The Lie superalgebra $L_f \in \mathcal{SN}_2$ associated to `A : SSKEObj F`
(Equation `\label{eq333}`). -/
@[expose] def ofSSKEObj {F : Type u} [Field F] (A : SSKEObj F) : SN2Obj F where
  carrier := A.V × A.W
  addCommGroup := inferInstance
  module := inferInstance
  finiteDimensional := inferInstance
  grading := directProdGrading A.𝒱 A.𝒲
  decomposition := decompositionDirectProdGrading A.𝒱 A.𝒲
  lieSuperalgebra := ofSSKELieSuperalgebra A
  isNilpotentOfClassTwo := by
    let _ := decompositionDirectProdGrading A.𝒱 A.𝒲
    let _ := ofSSKELieSuperalgebra A
    rw [LieSuperalgebra.isNilpotentOfClassTwo_iff,
      ← LieSuperalgebra.isNilpotentOfClassAtMostTwo_iff_derivedSubmodule_le_center
        (directProdGrading A.𝒱 A.𝒲),
      LieSuperalgebra.isNilpotentOfClassAtMostTwo_def]
    refine ⟨fun hbot ↦ ?_, fun p q r ↦ by simp⟩
    have hspan : Submodule.span F {w : A.W | ∃ u v : A.V, A.f u v = w} = ⊥ := by
      rw [eq_bot_iff, Submodule.span_le]
      rintro _ ⟨u, v, rfl⟩
      have hmem := bracket_mem_derivedSubmodule (directProdGrading A.𝒱 A.𝒲) (u, 0) (v, 0)
      rw [hbot, Submodule.mem_bot] at hmem
      exact (Submodule.mem_bot F).mpr (congrArg Prod.snd hmem)
    rw [A.span_range] at hspan
    obtain ⟨w, hw⟩ := exists_ne (0 : A.W)
    exact hw ((Submodule.mem_bot F).mp (by rw [← hspan]; trivial))

/-- Underlying carrier of `ofSSKEObj A`. -/
@[simp] theorem ofSSKEObj_carrier {F : Type u} [Field F] (A : SSKEObj F) :
    (ofSSKEObj A).carrier = (A.V × A.W) := by rfl

/-- `ZMod 2`-grading of `ofSSKEObj A`. -/
@[simp] theorem ofSSKEObj_grading {F : Type u} [Field F] (A : SSKEObj F) :
    (ofSSKEObj A).grading = directProdGrading A.𝒱 A.𝒲 := by rfl

/-- Direct-sum decomposition of `ofSSKEObj A`. -/
@[simp] theorem ofSSKEObj_decomposition {F : Type u} [Field F] (A : SSKEObj F) :
    (ofSSKEObj A).decomposition = decompositionDirectProdGrading A.𝒱 A.𝒲 := by rfl

/-- Lie superalgebra instance of `ofSSKEObj A`. -/
@[simp] theorem ofSSKEObj_lieSuperalgebra {F : Type u} [Field F] (A : SSKEObj F) :
    (ofSSKEObj A).lieSuperalgebra = ofSSKELieSuperalgebra A := by rfl

/-- Canonical `F`-linear identification `(ofSSKEObj A).carrier ≃ₗ[F] A.V × A.W`. -/
@[expose] def ofSSKECarrierEquiv {F : Type u} [Field F] (A : SSKEObj F) :
    (ofSSKEObj A).carrier ≃ₗ[F] A.V × A.W :=
  LinearEquiv.refl F (A.V × A.W)

/-- Evaluation of the Lie superbracket on `ofSSKEObj A`. -/
@[simp] theorem ofSSKEObj_bracket_apply {F : Type u} [Field F] (A : SSKEObj F)
    (p q : A.V × A.W) :
    ofSSKECarrierEquiv A
      (bracket (ofSSKEObj A).grading ((ofSSKECarrierEquiv A).symm p)
        ((ofSSKECarrierEquiv A).symm q)) = (0, A.f p.1 q.1) := by rfl

/-- Direct evaluation of the Lie superbracket on `ofSSKEObj A`. -/
theorem ofSSKEObj_bracket {F : Type u} [Field F] (A : SSKEObj F)
    (p q : (ofSSKEObj A).carrier) :
    bracket (ofSSKEObj A).grading p q =
      (ofSSKECarrierEquiv A).symm
        (0, A.f (ofSSKECarrierEquiv A p).1 (ofSSKECarrierEquiv A q).1) := by
  refine (ofSSKECarrierEquiv A).injective ?_
  have hp : p = (ofSSKECarrierEquiv A).symm (ofSSKECarrierEquiv A p) :=
    ((ofSSKECarrierEquiv A).symm_apply_apply p).symm
  have hq : q = (ofSSKECarrierEquiv A).symm (ofSSKECarrierEquiv A q) :=
    ((ofSSKECarrierEquiv A).symm_apply_apply q).symm
  rw [(ofSSKECarrierEquiv A).apply_symm_apply]
  conv_lhs => rw [hp, hq, ofSSKEObj_bracket_apply]

/-- Morphism assignment `φ ↦ δ₁ × δ₂` sending `SSKEHom A B` to
`SN2Hom (ofSSKEObj A) (ofSSKEObj B)`. -/
def ofSSKEHom {F : Type u} [Field F] {A B : SSKEObj F} (φ : A ⟶ B) :
    ofSSKEObj A ⟶ ofSSKEObj B where
  toLinearMap :=
    (ofSSKECarrierEquiv B).symm.toLinearMap.comp
      ((φ.δ₁.prodMap φ.δ₂).comp (ofSSKECarrierEquiv A).toLinearMap)
  map_mem' := LieSuperalgebra.map_mem_of_add_zero fun i p hp ↦ by
    have hp' : ofSSKECarrierEquiv A p ∈ directProdGrading A.𝒱 A.𝒲 i := hp
    rw [mem_directProdGrading_iff] at hp'
    change ofSSKECarrierEquiv B
      ((ofSSKECarrierEquiv B).symm ((φ.δ₁.prodMap φ.δ₂) (ofSSKECarrierEquiv A p))) ∈
      directProdGrading B.𝒱 B.𝒲 (i + 0)
    rw [(ofSSKECarrierEquiv B).apply_symm_apply]
    refine (mem_directProdGrading_iff).mpr ⟨?_, ?_⟩
    · change φ.δ₁ (ofSSKECarrierEquiv A p).1 ∈ B.𝒱 (i + 0)
      exact φ.isHomogeneous₁.map_mem hp'.1
    · change φ.δ₂ (ofSSKECarrierEquiv A p).2 ∈ B.𝒲 (i + 0)
      exact φ.isHomogeneous₂.map_mem hp'.2
  map_bracket' := fun p q ↦ (ofSSKECarrierEquiv B).injective <| by
    let p₀ := ofSSKECarrierEquiv A p
    let q₀ := ofSSKECarrierEquiv A q
    have hp : p = (ofSSKECarrierEquiv A).symm p₀ := ((ofSSKECarrierEquiv A).symm_apply_apply p).symm
    have hq : q = (ofSSKECarrierEquiv A).symm q₀ := ((ofSSKECarrierEquiv A).symm_apply_apply q).symm
    rw [hp, hq]
    change (φ.δ₁.prodMap φ.δ₂)
        (ofSSKECarrierEquiv A (bracket (ofSSKEObj A).grading
          ((ofSSKECarrierEquiv A).symm p₀) ((ofSSKECarrierEquiv A).symm q₀))) =
      ofSSKECarrierEquiv B (bracket (ofSSKEObj B).grading
        ((ofSSKECarrierEquiv B).symm ((φ.δ₁.prodMap φ.δ₂) p₀))
        ((ofSSKECarrierEquiv B).symm ((φ.δ₁.prodMap φ.δ₂) q₀)))
    rw [ofSSKEObj_bracket_apply, ofSSKEObj_bracket_apply]
    exact Prod.ext (by simp) (φ.map_f p₀.1 q₀.1)

/-- Evaluation of `ofSSKEHom φ`. -/
@[simp] theorem ofSSKEHom_apply {F : Type u} [Field F] {A B : SSKEObj F} (φ : A ⟶ B)
    (p : A.V × A.W) :
    ofSSKECarrierEquiv B
      (SN2Obj.homVal (ofSSKEHom φ) ((ofSSKECarrierEquiv A).symm p)) =
      (φ.δ₁ p.1, φ.δ₂ p.2) := by rfl

/-- The functor $L_{(-)} : \mathcal{SSKE} \to \mathcal{SN}_2$ sending `f` to `L_f`
(Equation `\label{eq333}`). -/
@[expose] def functorL {F : Type u} [Field F] : SSKEObj F ⥤ SN2Obj F where
  obj := ofSSKEObj
  map := ofSSKEHom
  map_id A := SN2Obj.hom_ext fun p ↦ (ofSSKECarrierEquiv A).injective <| by
    have hp : p = (ofSSKECarrierEquiv A).symm (ofSSKECarrierEquiv A p) :=
      ((ofSSKECarrierEquiv A).symm_apply_apply p).symm
    rw [hp, ofSSKEHom_apply, SN2Obj.id_apply, SSKEObj.id_δ₁, SSKEObj.id_δ₂]
    rfl
  map_comp f g := SN2Obj.hom_ext fun p ↦ (ofSSKECarrierEquiv _).injective <| by
    have hp : p = (ofSSKECarrierEquiv _).symm (ofSSKECarrierEquiv _ p) :=
      ((ofSSKECarrierEquiv _).symm_apply_apply p).symm
    have hL : ofSSKECarrierEquiv _ (SN2Obj.homVal (ofSSKEHom (f ≫ g)) p) =
        (g.δ₁ (f.δ₁ (ofSSKECarrierEquiv _ p).1), g.δ₂ (f.δ₂ (ofSSKECarrierEquiv _ p).2)) := by
      conv_lhs => rw [hp]
      rw [ofSSKEHom_apply, SSKEObj.comp_δ₁, SSKEObj.comp_δ₂,
        LinearMap.comp_apply, LinearMap.comp_apply]
    have hR : ofSSKECarrierEquiv _ (SN2Obj.homVal (ofSSKEHom f ≫ ofSSKEHom g) p) =
        (g.δ₁ (f.δ₁ (ofSSKECarrierEquiv _ p).1), g.δ₂ (f.δ₂ (ofSSKECarrierEquiv _ p).2)) := by
      rw [SN2Obj.comp_apply]
      have h1' : ofSSKECarrierEquiv _ (SN2Obj.homVal (ofSSKEHom f) p) =
          (f.δ₁ (ofSSKECarrierEquiv _ p).1, f.δ₂ (ofSSKECarrierEquiv _ p).2) := by
        conv_lhs => rw [hp]
        exact ofSSKEHom_apply f _
      have h1 : SN2Obj.homVal (ofSSKEHom f) p =
          (ofSSKECarrierEquiv _).symm
            (f.δ₁ (ofSSKECarrierEquiv _ p).1, f.δ₂ (ofSSKECarrierEquiv _ p).2) :=
        (ofSSKECarrierEquiv _).injective
          (h1'.trans ((ofSSKECarrierEquiv _).apply_symm_apply _).symm)
      rw [h1, ofSSKEHom_apply]
    exact hL.trans hR.symm

/-- Object action of `functorL`. -/
@[simp] theorem functorL_obj {F : Type u} [Field F] (A : SSKEObj F) :
    (functorL (F := F)).obj A = ofSSKEObj A := by rfl

/-- Morphism action of `functorL`. -/
@[simp] theorem functorL_map {F : Type u} [Field F] {A B : SSKEObj F} (φ : A ⟶ B) :
    (functorL (F := F)).map φ = ofSSKEHom φ := by rfl

end Functors

end Papers.arxiv_2303_15088
