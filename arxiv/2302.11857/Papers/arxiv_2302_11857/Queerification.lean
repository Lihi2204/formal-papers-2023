module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitry Leites, Irina Shchepochkina,
   "Supertraces on queerified algebras", arXiv:2302.11857, https://arxiv.org/abs/2302.11857v1,
   DOI: https://doi.org/10.1007/s40598-023-00232-7. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.LieSuperalgebra.Basic
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Lie.Solvable
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Traces, Supertraces, and Queerifications of Associative Algebras and Superalgebras

Formalization of Section 1 and the Case 3 bigrading and superbracket table of Dimitry Leites and
Irina Shchepochkina, *"Supertraces on queerified algebras"* (`arXiv:2302.11857v1`).

## Main declarations

- `Papers.arxiv_2302_11857.IsLieTrace`,
  `Papers.arxiv_2302_11857.isLieTrace_iff_derivedSeries_le`,
  `Papers.arxiv_2302_11857.isLieTraceLinearEquiv`,
  `Papers.arxiv_2302_11857.finrank_lieTraceSubmodule`:
  traces on a Lie algebra `G` over a commutative ring `R`, characterized by vanishing on the
  first derived ideal `LieAlgebra.derivedSeries R G 1` and identified with `(G ⧸ [G, G]) →ₗ[R] R`.
- `Papers.arxiv_2302_11857.IsSupertrace`,
  `Papers.arxiv_2302_11857.isSupertrace_iff_derivedSubmodule_le`,
  `Papers.arxiv_2302_11857.isSupertraceLinearEquiv`,
  `Papers.arxiv_2302_11857.finrank_supertraceSubmodule`:
  supertraces on a Lie superalgebra `(L, ℒ)`, characterized by vanishing on
  `LieSuperalgebra.derivedSubmodule ℒ` and identified with `(L ⧸ [L, L]) →ₗ[R] R`.
- `Papers.arxiv_2302_11857.IsEvenSupertrace`,
  `Papers.arxiv_2302_11857.IsOddSupertrace`,
  `Papers.arxiv_2302_11857.supertrace_eq_even_add_odd`,
  `Papers.arxiv_2302_11857.supertraceParityEquiv`:
  even and odd supertraces and unique parity decomposition `T = T₀ + T₁` of every supertrace.
- `Papers.arxiv_2302_11857.QueerAssoc`,
  `Papers.arxiv_2302_11857.queerInl`,
  `Papers.arxiv_2302_11857.queerPi`:
  associative queerification `Q(A) = A ⊕ Π(A)` of a (possibly non-unital) associative algebra `A`
  with `Π(x) Π(y) = x y`.
- `Papers.arxiv_2302_11857.queerToMatrix2`,
  `Papers.arxiv_2302_11857.queerToMatrix2AlgHom`,
  `Papers.arxiv_2302_11857.queerToBlockMatrix`:
  injective `2 × 2` and `2n × 2n` block-matrix realizations `⟨X, Y⟩ ↦ [[X, Y], [Y, X]]`.
- `Papers.arxiv_2302_11857.queerGrading`,
  `Papers.arxiv_2302_11857.queerLieSuperalgebra`:
  Case 1 Lie queerification `q(A) = (Q(A))^S` of a (possibly non-unital) associative algebra `A`
  and its superbrackets.
- `Papers.arxiv_2302_11857.case2LieAlgebra`,
  `Papers.arxiv_2302_11857.case2LieSuperalgebra`:
  Case 2 comparison between `A^L` and `A^S` for a `ZMod 2`-graded associative algebra `(A, 𝒜)`.
- `Papers.arxiv_2302_11857.queerSuperBigrading`,
  `Papers.arxiv_2302_11857.queerSuperGrading`,
  `Papers.arxiv_2302_11857.queerSuperLieSuperalgebra`:
  Case 3 `(ZMod 2 × ZMod 2)`-bigrading, total `ZMod 2`-grading, Lie queerification `q(A)`, and
  all ten homogeneous superbracket relations for an associative superalgebra `(A, 𝒜)`.

## Source correspondence

- `main.tex` (`arXiv:2302.11857v1`):
  `\label{S1}` (§1.1 and §1.2),
  and `\label{2.2}` (bigrading and ten-entry superbracket table).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2302_11857

@[expose] public section

open Superalgebra

/-! ### Section 1.1: Traces on Lie algebras and supertraces on Lie superalgebras -/

section LieTrace

variable (R G : Type*) [CommRing R] [LieRing G] [LieAlgebra R G]

/-- An `R`-linear functional `T : G →ₗ[R] R` on a Lie algebra `G` is a Lie trace if it vanishes
on all Lie brackets `⁅x, y⁆`. -/
def IsLieTrace (T : G →ₗ[R] R) : Prop :=
  ∀ x y : G, T ⁅x, y⁆ = 0

/-- Definitional unfolding of `IsLieTrace R G T`. -/
theorem isLieTrace_def (T : G →ₗ[R] R) :
    IsLieTrace R G T = (∀ x y : G, T ⁅x, y⁆ = 0) := rfl

/-- Characterization of `IsLieTrace R G T` by vanishing on all Lie brackets. -/
@[simp, grind =]
theorem isLieTrace_iff {T : G →ₗ[R] R} :
    IsLieTrace R G T ↔ ∀ x y : G, T ⁅x, y⁆ = 0 := Iff.rfl

/-- An `R`-linear functional on a Lie algebra `G` is a Lie trace if and only if its kernel
contains the first derived ideal `LieAlgebra.derivedSeries R G 1`. -/
theorem isLieTrace_iff_derivedSeries_le (T : G →ₗ[R] R) :
    IsLieTrace R G T ↔ (LieAlgebra.derivedSeries R G 1 : Submodule R G) ≤ LinearMap.ker T := by
  rw [isLieTrace_iff, LieAlgebra.coe_derivedSeries_one_eq, Submodule.span_le]
  refine ⟨fun h z hz ↦ ?_, fun h x y ↦ ?_⟩
  · rcases hz with ⟨x, y, rfl⟩
    exact h x y
  · exact h ⟨x, y, rfl⟩

/-- The `R`-submodule of Lie traces inside `G →ₗ[R] R`. -/
def lieTraceSubmodule : Submodule R (G →ₗ[R] R) where
  carrier := {T | IsLieTrace R G T}
  zero_mem' _ _ := by simp
  add_mem' h₁ h₂ x y := by simp [h₁ x y, h₂ x y]
  smul_mem' r _ h x y := by simp [h x y]

/-- Additive commutative group structure on the subtype of Lie traces on `G`. -/
instance instAddCommGroupLieTraceSubtype : AddCommGroup {T : G →ₗ[R] R // IsLieTrace R G T} :=
  (lieTraceSubmodule R G).addCommGroup

/-- `R`-module structure on the subtype of Lie traces on `G`. -/
instance instModuleLieTraceSubtype : Module R {T : G →ₗ[R] R // IsLieTrace R G T} :=
  (lieTraceSubmodule R G).module

/-- Canonical `R`-linear isomorphism identifying Lie traces on `G` with `R`-linear functionals on
the abelianization `G ⧸ LieAlgebra.derivedSeries R G 1`. -/
def isLieTraceLinearEquiv :
    {T : G →ₗ[R] R // IsLieTrace R G T} ≃ₗ[R]
      ((G ⧸ LieAlgebra.derivedSeries R G 1) →ₗ[R] R) where
  toFun T :=
    (LieAlgebra.derivedSeries R G 1).toSubmodule.liftQ T.1
      ((isLieTrace_iff_derivedSeries_le R G T.1).mp T.2)
  invFun φ :=
    ⟨φ.comp (LieAlgebra.derivedSeries R G 1).toSubmodule.mkQ, fun x y ↦ by
      rw [LinearMap.comp_apply, Submodule.mkQ_apply,
        (Submodule.Quotient.mk_eq_zero _).mpr ?_, map_zero]
      change ⁅x, y⁆ ∈ (LieAlgebra.derivedSeries R G 1 : Submodule R G)
      rw [LieAlgebra.coe_derivedSeries_one_eq]
      exact Submodule.subset_span ⟨x, y, rfl⟩⟩
  left_inv _ := Subtype.ext (LinearMap.ext fun _ ↦ rfl)
  right_inv _ := LinearMap.ext fun z ↦ Quotient.inductionOn' z fun _ ↦ rfl
  map_add' _ _ := LinearMap.ext fun z ↦ Quotient.inductionOn' z fun _ ↦ rfl
  map_smul' _ _ := LinearMap.ext fun z ↦ Quotient.inductionOn' z fun _ ↦ rfl

end LieTrace

section LieTraceField

variable (K G : Type*) [Field K] [LieRing G] [LieAlgebra K G]

/-- Over a field `K`, the space of Lie traces on `G` has dimension
`Module.finrank K (G ⧸ LieAlgebra.derivedSeries K G 1)` (`main.tex`, Section 1.1). -/
theorem finrank_lieTraceSubmodule :
    Module.finrank K (lieTraceSubmodule K G) =
      Module.finrank K (G ⧸ LieAlgebra.derivedSeries K G 1) :=
  (LinearEquiv.finrank_eq (isLieTraceLinearEquiv K G)).trans Subspace.dual_finrank_eq

end LieTraceField

section Supertrace

variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
variable (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]

/-- An `R`-linear functional `T : L →ₗ[R] R` on a Lie superalgebra `(L, ℒ)` is a supertrace if it
vanishes on all superbrackets `LieSuperalgebra.bracket ℒ x y`. -/
def IsSupertrace (T : L →ₗ[R] R) : Prop :=
  ∀ x y : L, T (LieSuperalgebra.bracket ℒ x y) = 0

/-- Definitional unfolding of `IsSupertrace ℒ T`. -/
theorem isSupertrace_def (T : L →ₗ[R] R) :
    IsSupertrace ℒ T = (∀ x y : L, T (LieSuperalgebra.bracket ℒ x y) = 0) := rfl

/-- Characterization of `IsSupertrace ℒ T` by vanishing on all superbrackets. -/
@[simp, grind =]
theorem isSupertrace_iff {T : L →ₗ[R] R} :
    IsSupertrace ℒ T ↔ ∀ x y : L, T (LieSuperalgebra.bracket ℒ x y) = 0 := Iff.rfl

/-- An `R`-linear functional on `(L, ℒ)` is a supertrace if and only if its kernel contains the
derived submodule `LieSuperalgebra.derivedSubmodule ℒ`. -/
theorem isSupertrace_iff_derivedSubmodule_le (T : L →ₗ[R] R) :
    IsSupertrace ℒ T ↔ LieSuperalgebra.derivedSubmodule ℒ ≤ LinearMap.ker T := by
  rw [isSupertrace_iff, LieSuperalgebra.derivedSubmodule_le_iff]
  rfl

/-- The `R`-submodule of supertraces inside `L →ₗ[R] R`. -/
def supertraceSubmodule : Submodule R (L →ₗ[R] R) where
  carrier := {T | IsSupertrace ℒ T}
  zero_mem' _ _ := by simp
  add_mem' h₁ h₂ x y := by simp [h₁ x y, h₂ x y]
  smul_mem' r _ h x y := by simp [h x y]

@[simp]
theorem mem_supertraceSubmodule_iff {T : L →ₗ[R] R} :
    T ∈ supertraceSubmodule ℒ ↔ IsSupertrace ℒ T := Iff.rfl

/-- Additive commutative group structure on the subtype of supertraces on `(L, ℒ)`. -/
instance instAddCommGroupSupertraceSubtype : AddCommGroup {T : L →ₗ[R] R // IsSupertrace ℒ T} :=
  (supertraceSubmodule ℒ).addCommGroup

/-- `R`-module structure on the subtype of supertraces on `(L, ℒ)`. -/
instance instModuleSupertraceSubtype : Module R {T : L →ₗ[R] R // IsSupertrace ℒ T} :=
  (supertraceSubmodule ℒ).module

/-- Canonical `R`-linear isomorphism identifying supertraces on `(L, ℒ)` with `R`-linear
functionals on the superabelianization `L ⧸ LieSuperalgebra.derivedSubmodule ℒ`. -/
def isSupertraceLinearEquiv :
    {T : L →ₗ[R] R // IsSupertrace ℒ T} ≃ₗ[R]
      ((L ⧸ LieSuperalgebra.derivedSubmodule ℒ) →ₗ[R] R) where
  toFun T :=
    (LieSuperalgebra.derivedSubmodule ℒ).liftQ T.1
      ((isSupertrace_iff_derivedSubmodule_le ℒ T.1).mp T.2)
  invFun φ :=
    ⟨φ.comp (LieSuperalgebra.derivedSubmodule ℒ).mkQ, fun x y ↦ by
      rw [LinearMap.comp_apply, Submodule.mkQ_apply,
        (Submodule.Quotient.mk_eq_zero _).mpr
          (LieSuperalgebra.bracket_mem_derivedSubmodule ℒ x y),
        map_zero]⟩
  left_inv _ := Subtype.ext (LinearMap.ext fun _ ↦ rfl)
  right_inv _ := LinearMap.ext fun z ↦ Quotient.inductionOn' z fun _ ↦ rfl
  map_add' _ _ := LinearMap.ext fun z ↦ Quotient.inductionOn' z fun _ ↦ rfl
  map_smul' _ _ := LinearMap.ext fun z ↦ Quotient.inductionOn' z fun _ ↦ rfl

/-- A supertrace `T : L →ₗ[R] R` is even if it vanishes on the odd component `ℒ 1`. -/
def IsEvenSupertrace (T : L →ₗ[R] R) : Prop :=
  IsSupertrace ℒ T ∧ ∀ x ∈ ℒ 1, T x = 0

/-- Definitional unfolding of `IsEvenSupertrace ℒ T`. -/
theorem isEvenSupertrace_def (T : L →ₗ[R] R) :
    IsEvenSupertrace ℒ T = (IsSupertrace ℒ T ∧ ∀ x ∈ ℒ 1, T x = 0) := rfl

/-- Characterization of `IsEvenSupertrace ℒ T`. -/
@[simp, grind =]
theorem isEvenSupertrace_iff {T : L →ₗ[R] R} :
    IsEvenSupertrace ℒ T ↔ IsSupertrace ℒ T ∧ ∀ x ∈ ℒ 1, T x = 0 := Iff.rfl

/-- The `R`-submodule of even supertraces inside `L →ₗ[R] R`. -/
def evenSupertraceSubmodule : Submodule R (L →ₗ[R] R) where
  carrier := {T | IsEvenSupertrace ℒ T}
  zero_mem' := ⟨by simp, fun _ _ ↦ rfl⟩
  add_mem' h₁ h₂ := ⟨fun x y ↦ by simp [h₁.1 x y, h₂.1 x y],
    fun x hx ↦ by simp [h₁.2 x hx, h₂.2 x hx]⟩
  smul_mem' r _ h := ⟨fun x y ↦ by simp [h.1 x y], fun x hx ↦ by simp [h.2 x hx]⟩

@[simp]
theorem mem_evenSupertraceSubmodule_iff {T : L →ₗ[R] R} :
    T ∈ evenSupertraceSubmodule ℒ ↔ IsEvenSupertrace ℒ T := Iff.rfl

/-- A supertrace `T` is even if and only if `T ∘ₗ proj ℒ 1 = 0`. -/
theorem isEvenSupertrace_iff_comp_proj_one (T : L →ₗ[R] R) :
    IsEvenSupertrace ℒ T ↔ IsSupertrace ℒ T ∧ T.comp (proj ℒ 1) = 0 := by
  refine ⟨fun ⟨hT, h1⟩ ↦ ⟨hT, LinearMap.ext fun y ↦ h1 _ (proj_mem ℒ 1 y)⟩,
    fun ⟨hT, h1⟩ ↦ ⟨hT, fun x hx ↦ ?_⟩⟩
  rw [← proj_of_mem_same ℒ hx]
  exact LinearMap.congr_fun h1 x

/-- A supertrace `T : L →ₗ[R] R` is odd if it vanishes on the even component `ℒ 0`. -/
def IsOddSupertrace (T : L →ₗ[R] R) : Prop :=
  IsSupertrace ℒ T ∧ ∀ x ∈ ℒ 0, T x = 0

/-- Definitional unfolding of `IsOddSupertrace ℒ T`. -/
theorem isOddSupertrace_def (T : L →ₗ[R] R) :
    IsOddSupertrace ℒ T = (IsSupertrace ℒ T ∧ ∀ x ∈ ℒ 0, T x = 0) := rfl

/-- Characterization of `IsOddSupertrace ℒ T`. -/
@[simp, grind =]
theorem isOddSupertrace_iff {T : L →ₗ[R] R} :
    IsOddSupertrace ℒ T ↔ IsSupertrace ℒ T ∧ ∀ x ∈ ℒ 0, T x = 0 := Iff.rfl

/-- The `R`-submodule of odd supertraces inside `L →ₗ[R] R`. -/
def oddSupertraceSubmodule : Submodule R (L →ₗ[R] R) where
  carrier := {T | IsOddSupertrace ℒ T}
  zero_mem' := ⟨by simp, fun _ _ ↦ rfl⟩
  add_mem' h₁ h₂ := ⟨fun x y ↦ by simp [h₁.1 x y, h₂.1 x y],
    fun x hx ↦ by simp [h₁.2 x hx, h₂.2 x hx]⟩
  smul_mem' r _ h := ⟨fun x y ↦ by simp [h.1 x y], fun x hx ↦ by simp [h.2 x hx]⟩

@[simp]
theorem mem_oddSupertraceSubmodule_iff {T : L →ₗ[R] R} :
    T ∈ oddSupertraceSubmodule ℒ ↔ IsOddSupertrace ℒ T := Iff.rfl

/-- A supertrace `T` is odd if and only if `T ∘ₗ proj ℒ 0 = 0`. -/
theorem isOddSupertrace_iff_comp_proj_zero (T : L →ₗ[R] R) :
    IsOddSupertrace ℒ T ↔ IsSupertrace ℒ T ∧ T.comp (proj ℒ 0) = 0 := by
  refine ⟨fun ⟨hT, h0⟩ ↦ ⟨hT, LinearMap.ext fun y ↦ h0 _ (proj_mem ℒ 0 y)⟩,
    fun ⟨hT, h0⟩ ↦ ⟨hT, fun x hx ↦ ?_⟩⟩
  rw [← proj_of_mem_same ℒ hx]
  exact LinearMap.congr_fun h0 x

private lemma isSupertrace_comp_proj_zero {T : L →ₗ[R] R} (hT : IsSupertrace ℒ T) :
    IsSupertrace ℒ (T.comp (proj ℒ 0)) := by
  intro x y
  rw [LinearMap.comp_apply, ← proj_zero_add_proj_one ℒ x, ← proj_zero_add_proj_one ℒ y]
  simp only [map_add, LinearMap.add_apply]
  have hm00 : LieSuperalgebra.bracket ℒ (proj ℒ 0 x) (proj ℒ 0 y) ∈ ℒ (0 + 0) :=
    LieSuperalgebra.bracket_mem_grading (proj_mem ℒ 0 x) (proj_mem ℒ 0 y)
  have hm01 : LieSuperalgebra.bracket ℒ (proj ℒ 0 x) (proj ℒ 1 y) ∈ ℒ (0 + 1) :=
    LieSuperalgebra.bracket_mem_grading (proj_mem ℒ 0 x) (proj_mem ℒ 1 y)
  have hm10 : LieSuperalgebra.bracket ℒ (proj ℒ 1 x) (proj ℒ 0 y) ∈ ℒ (1 + 0) :=
    LieSuperalgebra.bracket_mem_grading (proj_mem ℒ 1 x) (proj_mem ℒ 0 y)
  have hm11 : LieSuperalgebra.bracket ℒ (proj ℒ 1 x) (proj ℒ 1 y) ∈ ℒ (1 + 1) :=
    LieSuperalgebra.bracket_mem_grading (proj_mem ℒ 1 x) (proj_mem ℒ 1 y)
  have h00 : proj ℒ 0 (LieSuperalgebra.bracket ℒ (proj ℒ 0 x) (proj ℒ 0 y)) =
      LieSuperalgebra.bracket ℒ (proj ℒ 0 x) (proj ℒ 0 y) :=
    proj_of_mem_same ℒ (by simpa using hm00)
  have h01 : proj ℒ 0 (LieSuperalgebra.bracket ℒ (proj ℒ 0 x) (proj ℒ 1 y)) = 0 :=
    proj_of_mem_ne ℒ (by simpa using hm01) (by decide)
  have h10 : proj ℒ 0 (LieSuperalgebra.bracket ℒ (proj ℒ 1 x) (proj ℒ 0 y)) = 0 :=
    proj_of_mem_ne ℒ (by simpa using hm10) (by decide)
  have h11 : proj ℒ 0 (LieSuperalgebra.bracket ℒ (proj ℒ 1 x) (proj ℒ 1 y)) =
      LieSuperalgebra.bracket ℒ (proj ℒ 1 x) (proj ℒ 1 y) :=
    proj_of_mem_same ℒ (by rwa [show (1 : ZMod 2) + 1 = 0 by decide] at hm11)
  rw [h00, h01, h10, h11, map_zero, add_zero, zero_add, hT _ _, hT _ _, add_zero]

private lemma isSupertrace_comp_proj_one {T : L →ₗ[R] R} (hT : IsSupertrace ℒ T) :
    IsSupertrace ℒ (T.comp (proj ℒ 1)) := by
  intro x y
  rw [LinearMap.comp_apply, ← proj_zero_add_proj_one ℒ x, ← proj_zero_add_proj_one ℒ y]
  simp only [map_add, LinearMap.add_apply]
  have hm00 : LieSuperalgebra.bracket ℒ (proj ℒ 0 x) (proj ℒ 0 y) ∈ ℒ (0 + 0) :=
    LieSuperalgebra.bracket_mem_grading (proj_mem ℒ 0 x) (proj_mem ℒ 0 y)
  have hm01 : LieSuperalgebra.bracket ℒ (proj ℒ 0 x) (proj ℒ 1 y) ∈ ℒ (0 + 1) :=
    LieSuperalgebra.bracket_mem_grading (proj_mem ℒ 0 x) (proj_mem ℒ 1 y)
  have hm10 : LieSuperalgebra.bracket ℒ (proj ℒ 1 x) (proj ℒ 0 y) ∈ ℒ (1 + 0) :=
    LieSuperalgebra.bracket_mem_grading (proj_mem ℒ 1 x) (proj_mem ℒ 0 y)
  have hm11 : LieSuperalgebra.bracket ℒ (proj ℒ 1 x) (proj ℒ 1 y) ∈ ℒ (1 + 1) :=
    LieSuperalgebra.bracket_mem_grading (proj_mem ℒ 1 x) (proj_mem ℒ 1 y)
  have h00 : proj ℒ 1 (LieSuperalgebra.bracket ℒ (proj ℒ 0 x) (proj ℒ 0 y)) = 0 :=
    proj_of_mem_ne ℒ (by simpa using hm00) (by decide)
  have h01 : proj ℒ 1 (LieSuperalgebra.bracket ℒ (proj ℒ 0 x) (proj ℒ 1 y)) =
      LieSuperalgebra.bracket ℒ (proj ℒ 0 x) (proj ℒ 1 y) :=
    proj_of_mem_same ℒ (by simpa using hm01)
  have h10 : proj ℒ 1 (LieSuperalgebra.bracket ℒ (proj ℒ 1 x) (proj ℒ 0 y)) =
      LieSuperalgebra.bracket ℒ (proj ℒ 1 x) (proj ℒ 0 y) :=
    proj_of_mem_same ℒ (by simpa using hm10)
  have h11 : proj ℒ 1 (LieSuperalgebra.bracket ℒ (proj ℒ 1 x) (proj ℒ 1 y)) = 0 :=
    proj_of_mem_ne ℒ (by rwa [show (1 : ZMod 2) + 1 = 0 by decide] at hm11) (by decide)
  rw [h00, h01, h10, h11, map_zero, zero_add, add_zero, hT _ _, hT _ _, add_zero]

/-- Every supertrace `T` on `(L, ℒ)` decomposes uniquely as `T₀ + T₁` with `T₀` an even supertrace
and `T₁` an odd supertrace. -/
theorem supertrace_eq_even_add_odd {T : L →ₗ[R] R} (hT : IsSupertrace ℒ T) :
    ∃! p : (L →ₗ[R] R) × (L →ₗ[R] R),
      IsEvenSupertrace ℒ p.1 ∧ IsOddSupertrace ℒ p.2 ∧ T = p.1 + p.2 := by
  refine ⟨⟨T.comp (proj ℒ 0), T.comp (proj ℒ 1)⟩, ?_, ?_⟩
  · refine ⟨⟨isSupertrace_comp_proj_zero ℒ hT, fun x hx ↦ ?_⟩,
      ⟨isSupertrace_comp_proj_one ℒ hT, fun x hx ↦ ?_⟩, LinearMap.ext fun x ↦ ?_⟩
    · rw [LinearMap.comp_apply, proj_of_mem_ne ℒ hx (by decide), map_zero]
    · rw [LinearMap.comp_apply, proj_of_mem_ne ℒ hx (by decide), map_zero]
    · rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, ← map_add,
        proj_zero_add_proj_one]
  · rintro ⟨T₀, T₁⟩ ⟨⟨_, h₀⟩, ⟨_, h₁⟩, rfl⟩
    ext x <;> dsimp only
    · rw [LinearMap.comp_apply, LinearMap.add_apply, h₁ (proj ℒ 0 x) (proj_mem ℒ 0 x), add_zero]
      conv_lhs => rw [← proj_zero_add_proj_one ℒ x]
      rw [map_add, h₀ (proj ℒ 1 x) (proj_mem ℒ 1 x), add_zero]
    · rw [LinearMap.comp_apply, LinearMap.add_apply, h₀ (proj ℒ 1 x) (proj_mem ℒ 1 x), zero_add]
      conv_lhs => rw [← proj_zero_add_proj_one ℒ x]
      rw [map_add, h₁ (proj ℒ 0 x) (proj_mem ℒ 0 x), zero_add]

/-- Canonical `R`-linear parity decomposition of `supertraceSubmodule ℒ` into the direct product of
`evenSupertraceSubmodule ℒ` and `oddSupertraceSubmodule ℒ`. -/
def supertraceParityEquiv :
    supertraceSubmodule ℒ ≃ₗ[R] evenSupertraceSubmodule ℒ × oddSupertraceSubmodule ℒ where
  toFun T :=
    (⟨T.1.comp (proj ℒ 0), by exact isSupertrace_comp_proj_zero ℒ T.2, fun x hx ↦ by
        rw [LinearMap.comp_apply, proj_of_mem_ne ℒ hx (by decide), map_zero]⟩,
     ⟨T.1.comp (proj ℒ 1), by exact isSupertrace_comp_proj_one ℒ T.2, fun x hx ↦ by
        rw [LinearMap.comp_apply, proj_of_mem_ne ℒ hx (by decide), map_zero]⟩)
  invFun p := ⟨p.1.1 + p.2.1, (supertraceSubmodule ℒ).add_mem p.1.2.1 p.2.2.1⟩
  left_inv T := Subtype.ext <| LinearMap.ext fun x ↦ by
    rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, ← map_add,
      proj_zero_add_proj_one]
  right_inv p := by
    rcases p with ⟨⟨T₀, hT₀, h₀⟩, ⟨T₁, hT₁, h₁⟩⟩
    ext x <;> dsimp only [LinearMap.add_apply, LinearMap.comp_apply]
    · rw [h₁ (proj ℒ 0 x) (proj_mem ℒ 0 x), add_zero]
      conv_rhs => rw [← proj_zero_add_proj_one ℒ x]
      rw [map_add, h₀ (proj ℒ 1 x) (proj_mem ℒ 1 x), add_zero]
    · rw [h₀ (proj ℒ 1 x) (proj_mem ℒ 1 x), zero_add]
      conv_rhs => rw [← proj_zero_add_proj_one ℒ x]
      rw [map_add, h₁ (proj ℒ 0 x) (proj_mem ℒ 0 x), zero_add]
  map_add' _ _ := by ext <;> rfl
  map_smul' _ _ := by ext <;> rfl

end Supertrace

section SupertraceField

variable {K L : Type*} [Field K] [AddCommGroup L] [Module K L]
variable (ℒ : ZMod 2 → Submodule K L) [DirectSum.Decomposition ℒ] [LieSuperalgebra K ℒ]

/-- Over a field `K`, the space of supertraces on `(L, ℒ)` has dimension
`Module.finrank K (L ⧸ LieSuperalgebra.derivedSubmodule ℒ)` (`main.tex`, §1.1). -/
theorem finrank_supertraceSubmodule :
    Module.finrank K (supertraceSubmodule ℒ) =
      Module.finrank K (L ⧸ LieSuperalgebra.derivedSubmodule ℒ) :=
  (LinearEquiv.finrank_eq (isSupertraceLinearEquiv ℒ)).trans Subspace.dual_finrank_eq

/-- Over a field `K`, when `supertraceSubmodule ℒ` is finite-dimensional, its dimension is the sum
of the dimensions of `evenSupertraceSubmodule ℒ` and `oddSupertraceSubmodule ℒ`. -/
theorem finrank_supertraceSubmodule_eq_even_add_odd
    [Module.Finite K (supertraceSubmodule ℒ)] :
    Module.finrank K (supertraceSubmodule ℒ) =
      Module.finrank K (evenSupertraceSubmodule ℒ) +
        Module.finrank K (oddSupertraceSubmodule ℒ) := by
  have hfin : Module.Finite K (evenSupertraceSubmodule ℒ × oddSupertraceSubmodule ℒ) :=
    Module.Finite.equiv (supertraceParityEquiv ℒ)
  have h₀ : Module.Finite K (evenSupertraceSubmodule ℒ) :=
    Module.Finite.of_surjective
      (LinearMap.fst K (evenSupertraceSubmodule ℒ) (oddSupertraceSubmodule ℒ))
      Prod.fst_surjective
  have h₁ : Module.Finite K (oddSupertraceSubmodule ℒ) :=
    Module.Finite.of_surjective
      (LinearMap.snd K (evenSupertraceSubmodule ℒ) (oddSupertraceSubmodule ℒ))
      Prod.snd_surjective
  exact (LinearEquiv.finrank_eq (supertraceParityEquiv ℒ)).trans Module.finrank_prod

end SupertraceField

/-! ### Section 1.2: Associative queerification `Q(A) = A ⊕ Π(A)` and matrix realizations -/

/-- The associative queerification `Q(A) = A ⊕ Π(A)` of an associative ring `A`, whose elements
are pairs `⟨x, y⟩` representing `x + Π(y)` with multiplication rule `Π(x) Π(y) = x y`. -/
@[ext]
structure QueerAssoc (A : Type*) where
  /-- The even component `x ∈ A` of `x + Π(y) ∈ Q(A)`. -/
  fst : A
  /-- The odd parity-shifted component `y ∈ A` of `x + Π(y) ∈ Q(A)`. -/
  snd : A

section QueerAssocBasic

/-- Canonical even embedding `x ↦ ⟨x, 0⟩` of `A` into `QueerAssoc A`. -/
def queerInl {A : Type*} [Zero A] (a : A) : QueerAssoc A := ⟨a, 0⟩

/-- Definitional unfolding of `queerInl`. -/
theorem queerInl_def {A : Type*} [Zero A] (a : A) : queerInl a = ⟨a, 0⟩ := rfl

/-- Canonical odd parity-shifted embedding `x ↦ ⟨0, x⟩` (denoted `Π(x)`) into `QueerAssoc A`. -/
def queerPi {A : Type*} [Zero A] (a : A) : QueerAssoc A := ⟨0, a⟩

/-- Definitional unfolding of `queerPi`. -/
theorem queerPi_def {A : Type*} [Zero A] (a : A) : queerPi a = ⟨0, a⟩ := rfl

@[simp, grind =] theorem queerInl_fst {A : Type*} [Zero A] (a : A) : (queerInl a).fst = a := rfl
@[simp, grind =] theorem queerInl_snd {A : Type*} [Zero A] (a : A) : (queerInl a).snd = 0 := rfl
@[simp, grind =] theorem queerPi_fst {A : Type*} [Zero A] (a : A) : (queerPi a).fst = 0 := rfl
@[simp, grind =] theorem queerPi_snd {A : Type*} [Zero A] (a : A) : (queerPi a).snd = a := rfl

/-- `queerInl` is injective. -/
theorem queerInl_injective {A : Type*} [Zero A] : Function.Injective (queerInl (A := A)) :=
  fun _ _ h ↦ congrArg QueerAssoc.fst h

/-- `queerPi` is injective. -/
theorem queerPi_injective {A : Type*} [Zero A] : Function.Injective (queerPi (A := A)) :=
  fun _ _ h ↦ congrArg QueerAssoc.snd h

instance {A : Type*} [Zero A] : Zero (QueerAssoc A) where
  zero := ⟨0, 0⟩

@[simp] theorem zero_fst {A : Type*} [Zero A] : (0 : QueerAssoc A).fst = 0 := rfl
@[simp] theorem zero_snd {A : Type*} [Zero A] : (0 : QueerAssoc A).snd = 0 := rfl

instance {A : Type*} [Add A] : Add (QueerAssoc A) where
  add x y := ⟨x.fst + y.fst, x.snd + y.snd⟩

@[simp] theorem add_fst {A : Type*} [Add A] (x y : QueerAssoc A) :
    (x + y).fst = x.fst + y.fst := rfl
@[simp] theorem add_snd {A : Type*} [Add A] (x y : QueerAssoc A) :
    (x + y).snd = x.snd + y.snd := rfl

instance {A : Type*} [Neg A] : Neg (QueerAssoc A) where
  neg x := ⟨-x.fst, -x.snd⟩

@[simp] theorem neg_fst {A : Type*} [Neg A] (x : QueerAssoc A) : (-x).fst = -x.fst := rfl
@[simp] theorem neg_snd {A : Type*} [Neg A] (x : QueerAssoc A) : (-x).snd = -x.snd := rfl

instance {A : Type*} [Sub A] : Sub (QueerAssoc A) where
  sub x y := ⟨x.fst - y.fst, x.snd - y.snd⟩

@[simp] theorem sub_fst {A : Type*} [Sub A] (x y : QueerAssoc A) :
    (x - y).fst = x.fst - y.fst := rfl
@[simp] theorem sub_snd {A : Type*} [Sub A] (x y : QueerAssoc A) :
    (x - y).snd = x.snd - y.snd := rfl

instance {R A : Type*} [SMul R A] : SMul R (QueerAssoc A) where
  smul r x := ⟨r • x.fst, r • x.snd⟩

@[simp] theorem smul_fst {R A : Type*} [SMul R A] (r : R) (x : QueerAssoc A) :
    (r • x).fst = r • x.fst := rfl
@[simp] theorem smul_snd {R A : Type*} [SMul R A] (r : R) (x : QueerAssoc A) :
    (r • x).snd = r • x.snd := rfl

instance {A : Type*} [AddCommMonoid A] : AddCommMonoid (QueerAssoc A) where
  add_assoc _ _ _ := by ext <;> simp [add_assoc]
  zero_add _ := by ext <;> simp
  add_zero _ := by ext <;> simp
  nsmul := nsmulRec
  add_comm _ _ := by ext <;> simp [add_comm]

instance {A : Type*} [AddCommGroup A] : AddCommGroup (QueerAssoc A) where
  zsmul := zsmulRec
  neg_add_cancel _ := by ext <;> simp
  sub_eq_add_neg _ _ := by ext <;> simp [sub_eq_add_neg]

instance {A : Type*} [One A] [Zero A] : One (QueerAssoc A) where
  one := ⟨1, 0⟩

@[simp] theorem one_fst {A : Type*} [One A] [Zero A] : (1 : QueerAssoc A).fst = 1 := rfl
@[simp] theorem one_snd {A : Type*} [One A] [Zero A] : (1 : QueerAssoc A).snd = 0 := rfl

instance {A : Type*} [Mul A] [Add A] : Mul (QueerAssoc A) where
  mul x y := ⟨x.fst * y.fst + x.snd * y.snd, x.fst * y.snd + x.snd * y.fst⟩

@[simp] theorem mul_fst {A : Type*} [Mul A] [Add A] (x y : QueerAssoc A) :
    (x * y).fst = x.fst * y.fst + x.snd * y.snd := rfl
@[simp] theorem mul_snd {A : Type*} [Mul A] [Add A] (x y : QueerAssoc A) :
    (x * y).snd = x.fst * y.snd + x.snd * y.fst := rfl

instance {A : Type*} [NonUnitalRing A] : NonUnitalRing (QueerAssoc A) where
  mul_assoc a b c := by
    ext <;> dsimp only [mul_fst, mul_snd]
    · simp only [add_mul, mul_add, mul_assoc]; abel
    · simp only [add_mul, mul_add, mul_assoc]; abel
  left_distrib _ _ _ := by
    ext <;> dsimp only [mul_fst, mul_snd, add_fst, add_snd]
    · simp only [mul_add]; abel
    · simp only [mul_add]; abel
  right_distrib _ _ _ := by
    ext <;> dsimp only [mul_fst, mul_snd, add_fst, add_snd]
    · simp only [add_mul]; abel
    · simp only [add_mul]; abel
  zero_mul _ := by ext <;> simp
  mul_zero _ := by ext <;> simp

instance {A : Type*} [Ring A] : Ring (QueerAssoc A) where
  __ := (inferInstance : NonUnitalRing (QueerAssoc A))
  one_mul _ := by ext <;> simp
  mul_one _ := by ext <;> simp

instance {R A : Type*} [Semiring R] [AddCommMonoid A] [Module R A] : Module R (QueerAssoc A) where
  one_smul _ := by ext <;> simp
  mul_smul _ _ _ := by ext <;> simp [mul_smul]
  smul_zero _ := by ext <;> simp
  smul_add _ _ _ := by ext <;> simp [smul_add]
  add_smul _ _ _ := by ext <;> simp [add_smul]
  zero_smul _ := by ext <;> simp

instance {R A : Type*} [AddCommMonoid A] [DistribSMul R A] [Mul A] [IsScalarTower R A A] :
    IsScalarTower R (QueerAssoc A) (QueerAssoc A) where
  smul_assoc r x y := by ext <;> simp [smul_add, smul_mul_assoc]

instance {R A : Type*} [AddCommMonoid A] [DistribSMul R A] [Mul A] [SMulCommClass R A A] :
    SMulCommClass R (QueerAssoc A) (QueerAssoc A) where
  smul_comm r x y := by ext <;> simp [smul_add, mul_smul_comm]

instance {R A : Type*} [CommSemiring R] [Ring A] [Algebra R A] : Algebra R (QueerAssoc A) where
  algebraMap :=
    { toFun := fun r ↦ ⟨algebraMap R A r, 0⟩
      map_one' := by ext <;> simp
      map_mul' := fun _ _ ↦ by ext <;> simp
      map_zero' := by ext <;> simp
      map_add' := fun _ _ ↦ by ext <;> simp }
  commutes' r x := by
    ext <;> simp [Algebra.commutes]
  smul_def' r x := by
    ext <;> simp [Algebra.smul_def]

/-- Decomposition of any element `z : QueerAssoc A` into `queerInl z.fst + queerPi z.snd`. -/
theorem eq_queerInl_add_queerPi {A : Type*} [AddZeroClass A] (z : QueerAssoc A) :
    z = queerInl z.fst + queerPi z.snd := by
  ext <;> simp

/-- Product of two even elements in `QueerAssoc A`: `x * y = ⟨x * y, 0⟩`. -/
@[simp]
theorem queerInl_mul_queerInl {A : Type*} [NonUnitalNonAssocRing A] (x y : A) :
    queerInl x * queerInl y = queerInl (x * y) := by
  ext <;> simp

/-- Product of an even and an odd element in `QueerAssoc A`: `x * Π(y) = Π(x * y)`. -/
@[simp]
theorem queerInl_mul_queerPi {A : Type*} [NonUnitalNonAssocRing A] (x y : A) :
    queerInl x * queerPi y = queerPi (x * y) := by
  ext <;> simp

/-- Product of an odd and an even element in `QueerAssoc A`: `Π(x) * y = Π(x * y)`. -/
@[simp]
theorem queerPi_mul_queerInl {A : Type*} [NonUnitalNonAssocRing A] (x y : A) :
    queerPi x * queerInl y = queerPi (x * y) := by
  ext <;> simp

/-- Product of two odd elements in `QueerAssoc A`: `Π(x) * Π(y) = x * y`. -/
@[simp]
theorem queerPi_mul_queerPi {A : Type*} [NonUnitalNonAssocRing A] (x y : A) :
    queerPi x * queerPi y = queerInl (x * y) := by
  ext <;> simp

/-- `R`-linear projection onto the first (`even` in Case 1) component of `QueerAssoc A`. -/
def queerFstLinearMap (R A : Type*) [Semiring R] [AddCommMonoid A] [Module R A] :
    QueerAssoc A →ₗ[R] A where
  toFun := QueerAssoc.fst
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem queerFstLinearMap_apply (R A : Type*) [Semiring R] [AddCommMonoid A] [Module R A]
    (z : QueerAssoc A) : queerFstLinearMap R A z = z.fst := rfl

/-- `R`-linear projection onto the second (`Π`-shifted) component of `QueerAssoc A`. -/
def queerSndLinearMap (R A : Type*) [Semiring R] [AddCommMonoid A] [Module R A] :
    QueerAssoc A →ₗ[R] A where
  toFun := QueerAssoc.snd
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem queerSndLinearMap_apply (R A : Type*) [Semiring R] [AddCommMonoid A] [Module R A]
    (z : QueerAssoc A) : queerSndLinearMap R A z = z.snd := rfl

/-- `R`-linear embedding `x ↦ ⟨x, 0⟩` of `A` into `QueerAssoc A`. -/
def queerInlLinearMap (R A : Type*) [Semiring R] [AddCommMonoid A] [Module R A] :
    A →ₗ[R] QueerAssoc A where
  toFun := queerInl
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

@[simp] theorem queerInlLinearMap_apply (R A : Type*) [Semiring R] [AddCommMonoid A] [Module R A]
    (a : A) : queerInlLinearMap R A a = queerInl a := rfl

/-- `R`-linear odd embedding `x ↦ ⟨0, x⟩` of `A` into `QueerAssoc A`. -/
def queerPiLinearMap (R A : Type*) [Semiring R] [AddCommMonoid A] [Module R A] :
    A →ₗ[R] QueerAssoc A where
  toFun := queerPi
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

@[simp] theorem queerPiLinearMap_apply (R A : Type*) [Semiring R] [AddCommMonoid A] [Module R A]
    (a : A) : queerPiLinearMap R A a = queerPi a := rfl

/-- `2 × 2` matrix realization `⟨X, Y⟩ ↦ Matrix.of fun i j ↦ if i = j then X else Y` embedding
`QueerAssoc A` as a subring of `Matrix (Fin 2) (Fin 2) A`. -/
def queerToMatrix2 (A : Type*) [Ring A] : QueerAssoc A →+* Matrix (Fin 2) (Fin 2) A where
  toFun z := Matrix.of fun i j ↦ if i = j then z.fst else z.snd
  map_one' := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  map_mul' z₁ z₂ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, add_comm]
  map_zero' := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  map_add' z₁ z₂ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp

/-- `2 × 2` `R`-algebra realization of `QueerAssoc A` inside `Matrix (Fin 2) (Fin 2) A`. -/
def queerToMatrix2AlgHom (R A : Type*) [CommRing R] [Ring A] [Algebra R A] :
    QueerAssoc A →ₐ[R] Matrix (Fin 2) (Fin 2) A where
  toRingHom := queerToMatrix2 A
  commutes' r := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [queerToMatrix2, algebraMap, Algebra.algebraMap_eq_smul_one]

/-- The `2 × 2` matrix realization `queerToMatrix2 A` is injective. -/
theorem queerToMatrix2_injective (A : Type*) [Ring A] :
    Function.Injective (queerToMatrix2 A) := by
  intro z₁ z₂ h
  have h00 := congrFun (congrFun h 0) 0
  have h01 := congrFun (congrFun h 0) 1
  simp only [queerToMatrix2, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.of_apply,
    ↓reduceIte, zero_ne_one] at h00 h01
  exact QueerAssoc.ext h00 h01

/-- Block-matrix realization `⟨X, Y⟩ ↦ Matrix.fromBlocks X Y Y X` embedding
`QueerAssoc (Matrix (Fin n) (Fin n) R)` into `Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R`. -/
def queerToBlockMatrix (R : Type*) [CommRing R] (n : ℕ) :
    QueerAssoc (Matrix (Fin n) (Fin n) R) →ₐ[R] Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R where
  toFun z := Matrix.fromBlocks z.fst z.snd z.snd z.fst
  map_one' := Matrix.fromBlocks_one
  map_mul' z₁ z₂ := by
    rw [Matrix.fromBlocks_multiply]
    simp only [mul_fst, mul_snd, add_comm (z₁.snd * z₂.fst), add_comm (z₁.snd * z₂.snd)]
  map_zero' := Matrix.fromBlocks_zero
  map_add' z₁ z₂ :=
    (Matrix.fromBlocks_add z₁.fst z₁.snd z₁.snd z₁.fst z₂.fst z₂.snd z₂.snd z₂.fst).symm
  commutes' r := by
    rw [Matrix.algebraMap_eq_diagonal]
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      by_cases hij : i = j <;> simp [hij, algebraMap]

/-- The block-matrix realization `queerToBlockMatrix R n` is injective. -/
theorem queerToBlockMatrix_injective (R : Type*) [CommRing R] (n : ℕ) :
    Function.Injective (queerToBlockMatrix R n) := by
  intro z₁ z₂ h
  have h' : Matrix.fromBlocks z₁.fst z₁.snd z₁.snd z₁.fst =
      Matrix.fromBlocks z₂.fst z₂.snd z₂.snd z₂.fst := h
  rw [Matrix.fromBlocks_inj] at h'
  exact QueerAssoc.ext h'.1 h'.2.1

end QueerAssocBasic

/-! ### Lie and Lie superalgebra structures on (possibly non-unital) associative algebras -/

section NonUnitalSupercommutator

/-- Commutator `LieRing` structure `[x, y] = x * y - y * x` on any (possibly non-unital)
associative ring `A`, agreeing definitionally with `LieRing.ofAssociativeRing` when `A` is
unital. -/
@[instance_reducible]
def assocLieRing (A : Type*) [NonUnitalRing A] : LieRing A where
  add_lie _ _ _ := by simp only [Ring.lie_def, right_distrib, left_distrib]; abel
  lie_add _ _ _ := by simp only [Ring.lie_def, right_distrib, left_distrib]; abel
  lie_self _ := by simp only [Ring.lie_def, sub_self]
  leibniz_lie _ _ _ := by
    simp only [Ring.lie_def, mul_sub, sub_mul, mul_assoc]; abel

/-- Commutator `LieAlgebra R A` structure on any (possibly non-unital) associative `R`-algebra `A`,
agreeing definitionally with `LieAlgebra.ofAssociativeAlgebra` when `A` is unital. -/
@[instance_reducible]
def assocLieAlgebra (R A : Type*) [CommRing R] [NonUnitalRing A] [Module R A]
    [IsScalarTower R A A] [SMulCommClass R A A] :
    let _ : LieRing A := assocLieRing A; LieAlgebra R A := by
  let _ : LieRing A := assocLieRing A
  exact { lie_smul := fun r x y ↦ by
            simp only [Ring.lie_def, mul_smul_comm, smul_mul_assoc, smul_sub] }

/-- Koszul supercommutator `x * y - (-1)^(i * j) • (y * x)` on a (possibly non-unital) ring `B`. -/
def nuSupercomm {B : Type*} [NonUnitalRing B] (i j : ZMod 2) (x y : B) : B :=
  x * y - koszulSign i j • (y * x)

/-- Definitional unfolding of `nuSupercomm`. -/
theorem nuSupercomm_def {B : Type*} [NonUnitalRing B] (i j : ZMod 2) (x y : B) :
    nuSupercomm i j x y = x * y - koszulSign i j • (y * x) := rfl

variable {R A : Type*} [CommRing R] [NonUnitalRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

private lemma koszulSign_smul_mul_nu (i j : ZMod 2) (x y : A) :
    (koszulSign i j • x) * y = koszulSign i j • (x * y) := by
  rcases Int.units_eq_one_or (koszulSign i j) with h | h <;> simp [h]

private lemma mul_koszulSign_smul_nu (i j : ZMod 2) (x y : A) :
    x * (koszulSign i j • y) = koszulSign i j • (x * y) := by
  rcases Int.units_eq_one_or (koszulSign i j) with h | h <;> simp [h]

private lemma nuSupercomm_add_left (i j : ZMod 2) (x₁ x₂ y : A) :
    nuSupercomm i j (x₁ + x₂) y = nuSupercomm i j x₁ y + nuSupercomm i j x₂ y := by
  simp only [nuSupercomm_def, add_mul, mul_add, smul_add]; abel

private lemma nuSupercomm_add_right (i j : ZMod 2) (x y₁ y₂ : A) :
    nuSupercomm i j x (y₁ + y₂) = nuSupercomm i j x y₁ + nuSupercomm i j x y₂ := by
  simp only [nuSupercomm_def, mul_add, add_mul, smul_add]; abel

private lemma nuSupercomm_smul_left (i j : ZMod 2) (r : R) (x y : A) :
    nuSupercomm i j (r • x) y = r • nuSupercomm i j x y := by
  rw [nuSupercomm_def, nuSupercomm_def, smul_mul_assoc, mul_smul_comm]
  rcases Int.units_eq_one_or (koszulSign i j) with h | h <;> simp [h, smul_sub]

private lemma nuSupercomm_smul_right (i j : ZMod 2) (r : R) (x y : A) :
    nuSupercomm i j x (r • y) = r • nuSupercomm i j x y := by
  rw [nuSupercomm_def, nuSupercomm_def, mul_smul_comm, smul_mul_assoc]
  rcases Int.units_eq_one_or (koszulSign i j) with h | h <;> simp [h, smul_sub]

private lemma nuSupercomm_skew (i j : ZMod 2) (x y : A) :
    nuSupercomm i j x y = -(koszulSign i j • nuSupercomm j i y x) := by
  rw [nuSupercomm_def, nuSupercomm_def, smul_sub, smul_smul, koszulSign_comm j i,
    koszulSign_mul_self, one_smul, neg_sub]

private lemma nuSupercomm_jacobi_left (i j k : ZMod 2) (x y z : A) :
    nuSupercomm i (j + k) x (nuSupercomm j k y z) =
      nuSupercomm (i + j) k (nuSupercomm i j x y) z +
        koszulSign i j • nuSupercomm j (i + k) y (nuSupercomm i k x z) := by
  simp only [nuSupercomm_def, mul_sub, sub_mul, mul_koszulSign_smul_nu,
    koszulSign_smul_mul_nu, koszulSign_add_left, koszulSign_add_right, smul_sub, smul_smul,
    mul_assoc]
  rcases eq_zero_or_eq_one i with rfl | rfl <;>
    rcases eq_zero_or_eq_one j with rfl | rfl <;>
    rcases eq_zero_or_eq_one k with rfl | rfl <;>
    simp [koszulSign_zero_left, koszulSign_zero_right, koszulSign_one_one] <;> abel

omit [IsScalarTower R A A] [SMulCommClass R A A] in
private lemma nuSupercomm_mem {𝒜 : ZMod 2 → Submodule R A} [SetLike.GradedMul 𝒜]
    {i j : ZMod 2} {x y : A} (hx : x ∈ 𝒜 i) (hy : y ∈ 𝒜 j) :
    nuSupercomm i j x y ∈ 𝒜 (i + j) := by
  rw [nuSupercomm_def, koszulSign_smul_eq_ite]
  have hxy : x * y ∈ 𝒜 (i + j) := SetLike.mul_mem_graded hx hy
  have hyx : y * x ∈ 𝒜 (i + j) := add_comm j i ▸ SetLike.mul_mem_graded hy hx
  split_ifs
  · exact sub_mem hxy (neg_mem hyx)
  · exact sub_mem hxy hyx

omit [IsScalarTower R A A] [SMulCommClass R A A] in
private lemma gradedNuSupercomm_apply_of_mem (𝒜 : ZMod 2 → Submodule R A)
    [DirectSum.Decomposition 𝒜] {i j : ZMod 2} {x y : A} (hx : x ∈ 𝒜 i) (hy : y ∈ 𝒜 j) :
    nuSupercomm 0 0 (proj 𝒜 0 x) (proj 𝒜 0 y) +
      nuSupercomm 0 1 (proj 𝒜 0 x) (proj 𝒜 1 y) +
      nuSupercomm 1 0 (proj 𝒜 1 x) (proj 𝒜 0 y) +
      nuSupercomm 1 1 (proj 𝒜 1 x) (proj 𝒜 1 y) = nuSupercomm i j x y := by
  have hz : ∀ p : ZMod 2, p ≠ p + 1 := fun p ↦ by
    rcases eq_zero_or_eq_one p with rfl | rfl <;> decide
  have hx' : proj 𝒜 (i + 1) x = 0 := proj_of_mem_ne 𝒜 hx (hz i)
  have hy' : proj 𝒜 (j + 1) y = 0 := proj_of_mem_ne 𝒜 hy (hz j)
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
    simp_all [proj_of_mem_same 𝒜 hx, proj_of_mem_same 𝒜 hy, nuSupercomm_def]

/-- Lie superalgebra structure `A^S` on any (possibly non-unital) `ZMod 2`-graded associative
`R`-algebra `(A, 𝒜)`, agreeing definitionally with `LieSuperalgebra.ofGradedAlgebra 𝒜` when `A`
is unital. -/
@[instance_reducible]
def ofGradedNonUnitalAlgebra (𝒜 : ZMod 2 → Submodule R A) [DirectSum.Decomposition 𝒜]
    [SetLike.GradedMul 𝒜] : LieSuperalgebra R 𝒜 :=
  let br : A →ₗ[R] A →ₗ[R] A :=
    LinearMap.mk₂ R (fun x y ↦
        nuSupercomm 0 0 (proj 𝒜 0 x) (proj 𝒜 0 y) +
        nuSupercomm 0 1 (proj 𝒜 0 x) (proj 𝒜 1 y) +
        nuSupercomm 1 0 (proj 𝒜 1 x) (proj 𝒜 0 y) +
        nuSupercomm 1 1 (proj 𝒜 1 x) (proj 𝒜 1 y))
      (fun _ _ _ ↦ by simp only [map_add, nuSupercomm_add_left]; abel)
      (fun _ _ _ ↦ by simp only [map_smul, nuSupercomm_smul_left, smul_add])
      (fun _ _ _ ↦ by simp only [map_add, nuSupercomm_add_right]; abel)
      (fun _ _ _ ↦ by simp only [map_smul, nuSupercomm_smul_right, smul_add])
  { bracket := br
    bracket_mem_grading := fun {i j x y} hx hy ↦ by
      rw [show br x y = nuSupercomm i j x y from gradedNuSupercomm_apply_of_mem 𝒜 hx hy]
      exact nuSupercomm_mem hx hy
    bracket_skew := fun {i j x y} hx hy ↦ by
      rw [show br x y = nuSupercomm i j x y from gradedNuSupercomm_apply_of_mem 𝒜 hx hy,
        show br y x = nuSupercomm j i y x from gradedNuSupercomm_apply_of_mem 𝒜 hy hx]
      exact nuSupercomm_skew i j x y
    bracket_jacobi := fun {i j x y} z hx hy ↦ by
      have hbr : ∀ {p q : ZMod 2} {a b : A}, a ∈ 𝒜 p → b ∈ 𝒜 q →
          br a b = nuSupercomm p q a b :=
        fun ha hb ↦ gradedNuSupercomm_apply_of_mem 𝒜 ha hb
      have hhom : ∀ {k : ZMod 2} {w : A}, w ∈ 𝒜 k →
          br x (br y w) = br (br x y) w + koszulSign i j • br y (br x w) := fun {k w} hw ↦ by
        rw [hbr hx (hbr hy hw ▸ nuSupercomm_mem hy hw), hbr hy hw,
          hbr (hbr hx hy ▸ nuSupercomm_mem hx hy) hw, hbr hx hy,
          hbr hy (hbr hx hw ▸ nuSupercomm_mem hx hw), hbr hx hw]
        exact nuSupercomm_jacobi_left i j k x y w
      rw [← proj_zero_add_proj_one 𝒜 z]; simp only [map_add, smul_add]
      rw [hhom (proj_mem 𝒜 0 z), hhom (proj_mem 𝒜 1 z)]; abel }

/-- On homogeneous elements `x ∈ 𝒜 i` and `y ∈ 𝒜 j`, `(ofGradedNonUnitalAlgebra 𝒜).bracket x y`
equals `nuSupercomm i j x y`. -/
theorem ofGradedNonUnitalAlgebra_bracket_apply_of_mem (𝒜 : ZMod 2 → Submodule R A)
    [DirectSum.Decomposition 𝒜] [SetLike.GradedMul 𝒜] {i j : ZMod 2} {x y : A}
    (hx : x ∈ 𝒜 i) (hy : y ∈ 𝒜 j) :
    (ofGradedNonUnitalAlgebra 𝒜).bracket x y = nuSupercomm i j x y :=
  gradedNuSupercomm_apply_of_mem 𝒜 hx hy

end NonUnitalSupercommutator

/-! ### Case 1 Lie queerification `q(A)` of an associative algebra `A` -/

section Case1

/-- Canonical `ZMod 2`-grading on `QueerAssoc A` with even piece `A ⊕ {0}` and odd piece
`{0} ⊕ Π(A)`. -/
def queerGrading (R A : Type*) [Semiring R] [AddCommMonoid A] [Module R A] (i : ZMod 2) :
    Submodule R (QueerAssoc A) :=
  if i = 0 then LinearMap.range (queerInlLinearMap R A)
  else LinearMap.range (queerPiLinearMap R A)

/-- Definitional unfolding of `queerGrading R A`. -/
theorem queerGrading_def (R A : Type*) [Semiring R] [AddCommMonoid A] [Module R A] (i : ZMod 2) :
    queerGrading R A i =
      if i = 0 then LinearMap.range (queerInlLinearMap R A)
      else LinearMap.range (queerPiLinearMap R A) := rfl

/-- The even piece of `queerGrading R A` is `LinearMap.range (queerInlLinearMap R A)`. -/
@[grind =]
theorem queerGrading_zero (R A : Type*) [Semiring R] [AddCommMonoid A] [Module R A] :
    queerGrading R A 0 = LinearMap.range (queerInlLinearMap R A) := rfl

/-- The odd piece of `queerGrading R A` is `LinearMap.range (queerPiLinearMap R A)`. -/
@[grind =]
theorem queerGrading_one (R A : Type*) [Semiring R] [AddCommMonoid A] [Module R A] :
    queerGrading R A 1 = LinearMap.range (queerPiLinearMap R A) := by
  simp [queerGrading]

/-- Membership in `queerGrading R A 0` is equivalent to `z.snd = 0`. -/
@[simp, grind =]
theorem mem_queerGrading_zero_iff {R A : Type*} [Semiring R] [AddCommMonoid A] [Module R A]
    {z : QueerAssoc A} : z ∈ queerGrading R A 0 ↔ z.snd = 0 := by
  rw [queerGrading_zero, LinearMap.mem_range]
  exact ⟨fun ⟨a, ha⟩ ↦ by rw [← ha]; rfl, fun hz ↦ ⟨z.fst, QueerAssoc.ext rfl hz.symm⟩⟩

/-- Membership in `queerGrading R A 1` is equivalent to `z.fst = 0`. -/
@[simp, grind =]
theorem mem_queerGrading_one_iff {R A : Type*} [Semiring R] [AddCommMonoid A] [Module R A]
    {z : QueerAssoc A} : z ∈ queerGrading R A 1 ↔ z.fst = 0 := by
  rw [queerGrading_one, LinearMap.mem_range]
  exact ⟨fun ⟨a, ha⟩ ↦ by rw [← ha]; rfl, fun hz ↦ ⟨z.snd, QueerAssoc.ext hz.symm rfl⟩⟩

/-- Computable internal `ZMod 2`-direct-sum decomposition `QueerAssoc A = A ⊕ Π(A)`. -/
instance instDecompositionQueerGrading (R A : Type*) [Semiring R] [AddCommGroup A] [Module R A] :
    DirectSum.Decomposition (queerGrading R A) :=
  DirectSum.Decomposition.ofLinearMap (queerGrading R A)
    (((DirectSum.lof R (ZMod 2) (fun i ↦ ↥(queerGrading R A i)) 0).comp
        ((queerInlLinearMap R A).codRestrict (queerGrading R A 0) fun x ↦ by simp)).comp
          (queerFstLinearMap R A) +
      ((DirectSum.lof R (ZMod 2) (fun i ↦ ↥(queerGrading R A i)) 1).comp
        ((queerPiLinearMap R A).codRestrict (queerGrading R A 1) fun x ↦ by simp)).comp
          (queerSndLinearMap R A))
    (LinearMap.ext fun z ↦ by ext <;> simp)
    (DirectSum.linearMap_ext R fun i ↦ LinearMap.ext fun y ↦ by
      simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof, LinearMap.add_apply,
        LinearMap.id_apply, queerFstLinearMap_apply, queerSndLinearMap_apply]
      rcases eq_zero_or_eq_one i with rfl | rfl
      · have hy2 : (y : QueerAssoc A).snd = 0 := mem_queerGrading_zero_iff.mp y.2
        have h0 : ((queerInlLinearMap R A).codRestrict (queerGrading R A 0)
            (fun x ↦ by simp) (y : QueerAssoc A).fst) = y :=
          Subtype.ext (QueerAssoc.ext rfl hy2.symm)
        have h1 : ((queerPiLinearMap R A).codRestrict (queerGrading R A 1)
            (fun x ↦ by simp) (y : QueerAssoc A).snd) = 0 :=
          Subtype.ext (QueerAssoc.ext rfl hy2)
        rw [h0, h1, map_zero, add_zero]
      · have hy1 : (y : QueerAssoc A).fst = 0 := mem_queerGrading_one_iff.mp y.2
        have h0 : ((queerInlLinearMap R A).codRestrict (queerGrading R A 0)
            (fun x ↦ by simp) (y : QueerAssoc A).fst) = 0 :=
          Subtype.ext (QueerAssoc.ext hy1 rfl)
        have h1 : ((queerPiLinearMap R A).codRestrict (queerGrading R A 1)
            (fun x ↦ by simp) (y : QueerAssoc A).snd) = y :=
          Subtype.ext (QueerAssoc.ext hy1.symm rfl)
        rw [h0, h1, map_zero, zero_add])

/-- `ZMod 2`-graded multiplication on `QueerAssoc A` for any (possibly non-unital) associative
`R`-algebra `A`. -/
instance instGradedMulQueerGrading (R A : Type*) [Semiring R] [NonUnitalRing A] [Module R A] :
    SetLike.GradedMul (queerGrading R A) where
  mul_mem {i j x y} hx hy := by
    rcases eq_zero_or_eq_one i with rfl | rfl <;>
      rcases eq_zero_or_eq_one j with rfl | rfl
    · simp_all
    · rw [show (0 : ZMod 2) + 1 = 1 by decide]; simp_all
    · rw [show (1 : ZMod 2) + 0 = 1 by decide]; simp_all
    · rw [show (1 : ZMod 2) + 1 = 0 by decide]; simp_all

/-- Associative `R`-superalgebra structure on `(QueerAssoc A, queerGrading R A)` when `A` is
unital. -/
instance instGradedAlgebraQueerGrading (R A : Type*) [CommSemiring R] [Ring A] [Algebra R A] :
    GradedAlgebra (queerGrading R A) where
  __ := instGradedMulQueerGrading R A
  one_mem := by simp

/-- Case 1 Lie queerification `q(A) = (Q(A))^S` of a (possibly non-unital) associative
`R`-algebra `A`. -/
@[instance_reducible]
def queerLieSuperalgebra (R A : Type*) [CommRing R] [NonUnitalRing A] [Module R A]
    [IsScalarTower R A A] [SMulCommClass R A A] :
    LieSuperalgebra R (queerGrading R A) :=
  ofGradedNonUnitalAlgebra (queerGrading R A)

/-- Even-even superbracket in `q(A)`: `[x, y] = x * y - y * x`. -/
theorem bracket_queerInl_queerInl (R A : Type*) [CommRing R] [NonUnitalRing A] [Module R A]
    [IsScalarTower R A A] [SMulCommClass R A A] (x y : A) :
    (queerLieSuperalgebra R A).bracket (queerInl x) (queerInl y) = queerInl (x * y - y * x) := by
  have hx : queerInl x ∈ queerGrading R A 0 := by simp
  have hy : queerInl y ∈ queerGrading R A 0 := by simp
  rw [queerLieSuperalgebra, ofGradedNonUnitalAlgebra_bracket_apply_of_mem _ hx hy,
    nuSupercomm_def, koszulSign_zero_left, one_smul]
  ext <;> simp

/-- Even-odd superbracket in `q(A)`: `[x, Π(y)] = Π(x * y - y * x)`. -/
theorem bracket_queerInl_queerPi (R A : Type*) [CommRing R] [NonUnitalRing A] [Module R A]
    [IsScalarTower R A A] [SMulCommClass R A A] (x y : A) :
    (queerLieSuperalgebra R A).bracket (queerInl x) (queerPi y) = queerPi (x * y - y * x) := by
  have hx : queerInl x ∈ queerGrading R A 0 := by simp
  have hy : queerPi y ∈ queerGrading R A 1 := by simp
  rw [queerLieSuperalgebra, ofGradedNonUnitalAlgebra_bracket_apply_of_mem _ hx hy,
    nuSupercomm_def, koszulSign_zero_left, one_smul]
  ext <;> simp

/-- Odd-even superbracket in `q(A)`: `[Π(x), y] = Π(x * y - y * x)`. -/
theorem bracket_queerPi_queerInl (R A : Type*) [CommRing R] [NonUnitalRing A] [Module R A]
    [IsScalarTower R A A] [SMulCommClass R A A] (x y : A) :
    (queerLieSuperalgebra R A).bracket (queerPi x) (queerInl y) = queerPi (x * y - y * x) := by
  have hx : queerPi x ∈ queerGrading R A 1 := by simp
  have hy : queerInl y ∈ queerGrading R A 0 := by simp
  rw [queerLieSuperalgebra, ofGradedNonUnitalAlgebra_bracket_apply_of_mem _ hx hy,
    nuSupercomm_def, koszulSign_zero_right, one_smul]
  ext <;> simp

/-- Odd-odd superbracket in `q(A)`: `[Π(x), Π(y)] = x * y + y * x`. -/
theorem bracket_queerPi_queerPi (R A : Type*) [CommRing R] [NonUnitalRing A] [Module R A]
    [IsScalarTower R A A] [SMulCommClass R A A] (x y : A) :
    (queerLieSuperalgebra R A).bracket (queerPi x) (queerPi y) = queerInl (x * y + y * x) := by
  have hx : queerPi x ∈ queerGrading R A 1 := by simp
  have hy : queerPi y ∈ queerGrading R A 1 := by simp
  rw [queerLieSuperalgebra, ofGradedNonUnitalAlgebra_bracket_apply_of_mem _ hx hy,
    nuSupercomm_def, koszulSign_one_one, Units.neg_smul, one_smul, sub_neg_eq_add]
  ext <;> simp

/-- General superbracket formula on arbitrary pairs `z₁, z₂ : QueerAssoc A` in `q(A)`. -/
theorem bracket_queerAssoc (R A : Type*) [CommRing R] [NonUnitalRing A] [Module R A]
    [IsScalarTower R A A] [SMulCommClass R A A] (z₁ z₂ : QueerAssoc A) :
    (queerLieSuperalgebra R A).bracket z₁ z₂ =
      ⟨z₁.fst * z₂.fst - z₂.fst * z₁.fst + (z₁.snd * z₂.snd + z₂.snd * z₁.snd),
       z₁.fst * z₂.snd - z₂.snd * z₁.fst + (z₁.snd * z₂.fst - z₂.fst * z₁.snd)⟩ := by
  conv_lhs => rw [eq_queerInl_add_queerPi z₁, eq_queerInl_add_queerPi z₂]
  simp only [map_add, LinearMap.add_apply, bracket_queerInl_queerInl, bracket_queerInl_queerPi,
    bracket_queerPi_queerInl, bracket_queerPi_queerPi]
  ext <;> simp [add_comm (z₁.snd * z₂.fst - z₂.fst * z₁.snd)]

end Case1

/-! ### Case 2: `ZMod 2`-graded Lie algebra `A^L` versus Lie superalgebra `A^S` -/

section Case2

/-- Case 2 ordinary commutator Lie algebra `A^L` of a (possibly non-unital) associative
`R`-algebra. -/
@[instance_reducible]
def case2LieAlgebra (R A : Type*) [CommRing R] [NonUnitalRing A] [Module R A]
    [IsScalarTower R A A] [SMulCommClass R A A] :
    let _ : LieRing A := assocLieRing A; LieAlgebra R A :=
  assocLieAlgebra R A

/-- In `A^L`, the ordinary commutator `⁅x, y⁆ = x * y - y * x` preserves the `ZMod 2`-grading
`𝒜`. -/
theorem case2LieAlgebra_bracket_mem {R A : Type*} [CommRing R] [NonUnitalRing A] [Module R A]
    (𝒜 : ZMod 2 → Submodule R A) [SetLike.GradedMul 𝒜] {i j : ZMod 2} {x y : A}
    (hx : x ∈ 𝒜 i) (hy : y ∈ 𝒜 j) : ⁅x, y⁆ ∈ 𝒜 (i + j) := by
  rw [Ring.lie_def]
  exact sub_mem (SetLike.mul_mem_graded hx hy) (add_comm j i ▸ SetLike.mul_mem_graded hy hx)

/-- Case 2 Lie superalgebra `A^S` of a (possibly non-unital) `ZMod 2`-graded associative
`R`-algebra `(A, 𝒜)`. -/
@[instance_reducible]
def case2LieSuperalgebra {R A : Type*} [CommRing R] [NonUnitalRing A] [Module R A]
    [IsScalarTower R A A] [SMulCommClass R A A]
    (𝒜 : ZMod 2 → Submodule R A) [DirectSum.Decomposition 𝒜] [SetLike.GradedMul 𝒜] :
    LieSuperalgebra R 𝒜 :=
  ofGradedNonUnitalAlgebra 𝒜

/-- On homogeneous elements `x ∈ 𝒜 i` and `y ∈ 𝒜 j`, `(case2LieSuperalgebra 𝒜).bracket x y`
equals `nuSupercomm i j x y`. -/
theorem case2LieSuperalgebra_bracket_apply_of_mem {R A : Type*} [CommRing R] [NonUnitalRing A]
    [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]
    (𝒜 : ZMod 2 → Submodule R A) [DirectSum.Decomposition 𝒜] [SetLike.GradedMul 𝒜]
    {i j : ZMod 2} {x y : A} (hx : x ∈ 𝒜 i) (hy : y ∈ 𝒜 j) :
    (case2LieSuperalgebra 𝒜).bracket x y = nuSupercomm i j x y :=
  ofGradedNonUnitalAlgebra_bracket_apply_of_mem 𝒜 hx hy

/-- On even elements `x, y ∈ 𝒜 0`, `(case2LieSuperalgebra 𝒜).bracket x y = x * y - y * x`. -/
theorem case2LieSuperalgebra_bracket_even_even {R A : Type*} [CommRing R] [NonUnitalRing A]
    [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]
    (𝒜 : ZMod 2 → Submodule R A) [DirectSum.Decomposition 𝒜] [SetLike.GradedMul 𝒜]
    {x y : A} (hx : x ∈ 𝒜 0) (hy : y ∈ 𝒜 0) :
    (case2LieSuperalgebra 𝒜).bracket x y = x * y - y * x := by
  rw [case2LieSuperalgebra, ofGradedNonUnitalAlgebra_bracket_apply_of_mem _ hx hy,
    nuSupercomm_def, koszulSign_zero_left, one_smul]

/-- On `x ∈ 𝒜 0` and `a ∈ 𝒜 1`, `(case2LieSuperalgebra 𝒜).bracket x a = x * a - a * x`. -/
theorem case2LieSuperalgebra_bracket_even_odd {R A : Type*} [CommRing R] [NonUnitalRing A]
    [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]
    (𝒜 : ZMod 2 → Submodule R A) [DirectSum.Decomposition 𝒜] [SetLike.GradedMul 𝒜]
    {x a : A} (hx : x ∈ 𝒜 0) (ha : a ∈ 𝒜 1) :
    (case2LieSuperalgebra 𝒜).bracket x a = x * a - a * x := by
  rw [case2LieSuperalgebra, ofGradedNonUnitalAlgebra_bracket_apply_of_mem _ hx ha,
    nuSupercomm_def, koszulSign_zero_left, one_smul]

/-- On `a ∈ 𝒜 1` and `x ∈ 𝒜 0`, `(case2LieSuperalgebra 𝒜).bracket a x = a * x - x * a`. -/
theorem case2LieSuperalgebra_bracket_odd_even {R A : Type*} [CommRing R] [NonUnitalRing A]
    [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]
    (𝒜 : ZMod 2 → Submodule R A) [DirectSum.Decomposition 𝒜] [SetLike.GradedMul 𝒜]
    {a x : A} (ha : a ∈ 𝒜 1) (hx : x ∈ 𝒜 0) :
    (case2LieSuperalgebra 𝒜).bracket a x = a * x - x * a := by
  rw [case2LieSuperalgebra, ofGradedNonUnitalAlgebra_bracket_apply_of_mem _ ha hx,
    nuSupercomm_def, koszulSign_zero_right, one_smul]

/-- On odd elements `a, b ∈ 𝒜 1`, `A^L` uses `a * b - b * a` whereas `A^S` uses `a * b + b * a`. -/
theorem case2LieSuperalgebra_bracket_odd_odd {R A : Type*} [CommRing R] [NonUnitalRing A]
    [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]
    (𝒜 : ZMod 2 → Submodule R A) [DirectSum.Decomposition 𝒜] [SetLike.GradedMul 𝒜]
    {a b : A} (ha : a ∈ 𝒜 1) (hb : b ∈ 𝒜 1) :
    (case2LieSuperalgebra 𝒜).bracket a b = a * b + b * a := by
  rw [case2LieSuperalgebra, ofGradedNonUnitalAlgebra_bracket_apply_of_mem _ ha hb,
    nuSupercomm_def, koszulSign_one_one, Units.neg_smul, one_smul, sub_neg_eq_add]

end Case2

/-! ### Case 3: `(ZMod 2 × ZMod 2)`-bigrading and superbracket table for `q(A)` -/

section Case3

variable {R A : Type*} [Semiring R] [AddCommGroup A] [Module R A]

/-- Canonical `(ZMod 2 × ZMod 2)`-bigrading on `QueerAssoc A` induced by a `ZMod 2`-grading `𝒜`
on `A`: `(0,0) ↦ A₀`, `(0,1) ↦ A₁`, `(1,0) ↦ Π(A₁)`, `(1,1) ↦ Π(A₀)`. -/
def queerSuperBigrading (𝒜 : ZMod 2 → Submodule R A) (p : ZMod 2 × ZMod 2) :
    Submodule R (QueerAssoc A) :=
  if p.1 = 0 then (𝒜 p.2).map (queerInlLinearMap R A)
  else (𝒜 (p.2 + 1)).map (queerPiLinearMap R A)

/-- Cell `(0, 0)` of `queerSuperBigrading 𝒜` is `(𝒜 0).map (queerInlLinearMap R A)`. -/
@[simp, grind =]
theorem queerSuperBigrading_zero_zero (𝒜 : ZMod 2 → Submodule R A) :
    queerSuperBigrading 𝒜 (0, 0) = (𝒜 0).map (queerInlLinearMap R A) := rfl

/-- Cell `(0, 1)` of `queerSuperBigrading 𝒜` is `(𝒜 1).map (queerInlLinearMap R A)`. -/
@[simp, grind =]
theorem queerSuperBigrading_zero_one (𝒜 : ZMod 2 → Submodule R A) :
    queerSuperBigrading 𝒜 (0, 1) = (𝒜 1).map (queerInlLinearMap R A) := rfl

/-- Cell `(1, 0)` of `queerSuperBigrading 𝒜` is `(𝒜 1).map (queerPiLinearMap R A)`. -/
@[simp, grind =]
theorem queerSuperBigrading_one_zero (𝒜 : ZMod 2 → Submodule R A) :
    queerSuperBigrading 𝒜 (1, 0) = (𝒜 1).map (queerPiLinearMap R A) := by
  simp [queerSuperBigrading]

/-- Cell `(1, 1)` of `queerSuperBigrading 𝒜` is `(𝒜 0).map (queerPiLinearMap R A)`. -/
@[simp, grind =]
theorem queerSuperBigrading_one_one (𝒜 : ZMod 2 → Submodule R A) :
    queerSuperBigrading 𝒜 (1, 1) = (𝒜 0).map (queerPiLinearMap R A) := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  simp [queerSuperBigrading, h11]

/-- Total `ZMod 2`-supergrading on `QueerAssoc A` induced by `(A, 𝒜)` with even piece
`A₀ ⊕ Π(A₁)` and odd piece `A₁ ⊕ Π(A₀)`. -/
def queerSuperGrading (𝒜 : ZMod 2 → Submodule R A) (i : ZMod 2) :
    Submodule R (QueerAssoc A) :=
  if i = 0 then queerSuperBigrading 𝒜 (0, 0) ⊔ queerSuperBigrading 𝒜 (1, 0)
  else queerSuperBigrading 𝒜 (0, 1) ⊔ queerSuperBigrading 𝒜 (1, 1)

/-- The even piece of `queerSuperGrading 𝒜` is `A₀ ⊕ Π(A₁)`. -/
@[grind =]
theorem queerSuperGrading_zero (𝒜 : ZMod 2 → Submodule R A) :
    queerSuperGrading 𝒜 0 = queerSuperBigrading 𝒜 (0, 0) ⊔ queerSuperBigrading 𝒜 (1, 0) := rfl

/-- The odd piece of `queerSuperGrading 𝒜` is `A₁ ⊕ Π(A₀)`. -/
@[grind =]
theorem queerSuperGrading_one (𝒜 : ZMod 2 → Submodule R A) :
    queerSuperGrading 𝒜 1 = queerSuperBigrading 𝒜 (0, 1) ⊔ queerSuperBigrading 𝒜 (1, 1) := by
  simp [queerSuperGrading]

/-- Membership in `queerSuperGrading 𝒜 0` is equivalent to `z.fst ∈ 𝒜 0 ∧ z.snd ∈ 𝒜 1`. -/
@[simp, grind =]
theorem mem_queerSuperGrading_zero_iff (𝒜 : ZMod 2 → Submodule R A) {z : QueerAssoc A} :
    z ∈ queerSuperGrading 𝒜 0 ↔ z.fst ∈ 𝒜 0 ∧ z.snd ∈ 𝒜 1 := by
  rw [queerSuperGrading_zero, queerSuperBigrading_zero_zero, queerSuperBigrading_one_zero,
    Submodule.mem_sup]
  refine ⟨?_, ?_⟩
  · rintro ⟨u, ⟨x, hx, rfl⟩, v, ⟨a, ha, rfl⟩, rfl⟩
    simpa [queerInlLinearMap, queerPiLinearMap] using ⟨hx, ha⟩
  · rintro ⟨hfst, hsnd⟩
    exact ⟨queerInl z.fst, ⟨z.fst, hfst, rfl⟩, queerPi z.snd, ⟨z.snd, hsnd, rfl⟩,
      (eq_queerInl_add_queerPi z).symm⟩

/-- Membership in `queerSuperGrading 𝒜 1` is equivalent to `z.fst ∈ 𝒜 1 ∧ z.snd ∈ 𝒜 0`. -/
@[simp, grind =]
theorem mem_queerSuperGrading_one_iff (𝒜 : ZMod 2 → Submodule R A) {z : QueerAssoc A} :
    z ∈ queerSuperGrading 𝒜 1 ↔ z.fst ∈ 𝒜 1 ∧ z.snd ∈ 𝒜 0 := by
  rw [queerSuperGrading_one, queerSuperBigrading_zero_one, queerSuperBigrading_one_one,
    Submodule.mem_sup]
  refine ⟨?_, ?_⟩
  · rintro ⟨u, ⟨a, ha, rfl⟩, v, ⟨x, hx, rfl⟩, rfl⟩
    simpa [queerInlLinearMap, queerPiLinearMap] using ⟨ha, hx⟩
  · rintro ⟨hfst, hsnd⟩
    exact ⟨queerInl z.fst, ⟨z.fst, hfst, rfl⟩, queerPi z.snd, ⟨z.snd, hsnd, rfl⟩,
      (eq_queerInl_add_queerPi z).symm⟩

/-- Computable internal `ZMod 2`-direct-sum decomposition
`QueerAssoc A = (A₀ ⊕ Π(A₁)) ⊕ (A₁ ⊕ Π(A₀))` induced by `[DirectSum.Decomposition 𝒜]`. -/
instance instDecompositionQueerSuperGrading (𝒜 : ZMod 2 → Submodule R A)
    [DirectSum.Decomposition 𝒜] : DirectSum.Decomposition (queerSuperGrading 𝒜) :=
  let f0 : QueerAssoc A →ₗ[R] QueerAssoc A :=
    (queerInlLinearMap R A).comp ((proj 𝒜 0).comp (queerFstLinearMap R A)) +
      (queerPiLinearMap R A).comp ((proj 𝒜 1).comp (queerSndLinearMap R A))
  let f1 : QueerAssoc A →ₗ[R] QueerAssoc A :=
    (queerInlLinearMap R A).comp ((proj 𝒜 1).comp (queerFstLinearMap R A)) +
      (queerPiLinearMap R A).comp ((proj 𝒜 0).comp (queerSndLinearMap R A))
  let p0 : QueerAssoc A →ₗ[R] ↥(queerSuperGrading 𝒜 0) :=
    LinearMap.codRestrict (queerSuperGrading 𝒜 0) f0 fun z ↦
      (mem_queerSuperGrading_zero_iff 𝒜).mpr
        ⟨by simpa [f0, queerInlLinearMap, queerPiLinearMap, queerFstLinearMap, queerSndLinearMap]
            using proj_mem 𝒜 0 z.fst,
         by simpa [f0, queerInlLinearMap, queerPiLinearMap, queerFstLinearMap, queerSndLinearMap]
            using proj_mem 𝒜 1 z.snd⟩
  let p1 : QueerAssoc A →ₗ[R] ↥(queerSuperGrading 𝒜 1) :=
    LinearMap.codRestrict (queerSuperGrading 𝒜 1) f1 fun z ↦
      (mem_queerSuperGrading_one_iff 𝒜).mpr
        ⟨by simpa [f1, queerInlLinearMap, queerPiLinearMap, queerFstLinearMap, queerSndLinearMap]
            using proj_mem 𝒜 1 z.fst,
         by simpa [f1, queerInlLinearMap, queerPiLinearMap, queerFstLinearMap, queerSndLinearMap]
            using proj_mem 𝒜 0 z.snd⟩
  DirectSum.Decomposition.ofLinearMap (queerSuperGrading 𝒜)
    ((DirectSum.lof R (ZMod 2) (fun i ↦ ↥(queerSuperGrading 𝒜 i)) 0).comp p0 +
      (DirectSum.lof R (ZMod 2) (fun i ↦ ↥(queerSuperGrading 𝒜 i)) 1).comp p1)
    (LinearMap.ext fun z ↦ by
      ext <;>
        simp [p0, p1, f0, f1, queerInlLinearMap, queerPiLinearMap, queerFstLinearMap,
          queerSndLinearMap, add_comm (proj 𝒜 1 z.snd)])
    (DirectSum.linearMap_ext R fun i ↦ LinearMap.ext fun y ↦ by
      simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof, LinearMap.add_apply,
        LinearMap.id_apply]
      rcases eq_zero_or_eq_one i with rfl | rfl
      · rcases (mem_queerSuperGrading_zero_iff 𝒜).mp y.2 with ⟨hfst, hsnd⟩
        have h0 : p0 (y : QueerAssoc A) = y := Subtype.ext <| by
          ext <;>
            simp [p0, f0, queerInlLinearMap, queerPiLinearMap, queerFstLinearMap,
              queerSndLinearMap, proj_of_mem_same 𝒜 hfst, proj_of_mem_same 𝒜 hsnd]
        have h1 : p1 (y : QueerAssoc A) = 0 := Subtype.ext <| by
          ext <;>
            simp [p1, f1, queerInlLinearMap, queerPiLinearMap, queerFstLinearMap,
              queerSndLinearMap, proj_of_mem_ne (j := 1) 𝒜 hfst (by decide),
              proj_of_mem_ne (j := 0) 𝒜 hsnd (by decide)]
        rw [h0, h1, map_zero, add_zero]
      · rcases (mem_queerSuperGrading_one_iff 𝒜).mp y.2 with ⟨hfst, hsnd⟩
        have h0 : p0 (y : QueerAssoc A) = 0 := Subtype.ext <| by
          ext <;>
            simp [p0, f0, queerInlLinearMap, queerPiLinearMap, queerFstLinearMap,
              queerSndLinearMap, proj_of_mem_ne (j := 0) 𝒜 hfst (by decide),
              proj_of_mem_ne (j := 1) 𝒜 hsnd (by decide)]
        have h1 : p1 (y : QueerAssoc A) = y := Subtype.ext <| by
          ext <;>
            simp [p1, f1, queerInlLinearMap, queerPiLinearMap, queerFstLinearMap,
              queerSndLinearMap, proj_of_mem_same 𝒜 hfst, proj_of_mem_same 𝒜 hsnd]
        rw [h0, h1, map_zero, zero_add])

end Case3

section Case3Mul

/-- `ZMod 2`-graded multiplication on `(QueerAssoc A, queerSuperGrading 𝒜)` induced by a
(possibly non-unital) associative `R`-superalgebra `(A, 𝒜)`. -/
instance instGradedMulQueerSuperGrading {R A : Type*} [Semiring R] [NonUnitalRing A] [Module R A]
    (𝒜 : ZMod 2 → Submodule R A) [SetLike.GradedMul 𝒜] :
    SetLike.GradedMul (queerSuperGrading 𝒜) where
  mul_mem {i j z₁ z₂} hz₁ hz₂ := by
    have h01 : (0 : ZMod 2) + 1 = 1 := by decide
    have h10 : (1 : ZMod 2) + 0 = 1 := by decide
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rcases eq_zero_or_eq_one i with rfl | rfl <;>
      rcases eq_zero_or_eq_one j with rfl | rfl
    · rcases (mem_queerSuperGrading_zero_iff 𝒜).mp hz₁ with ⟨h1f, h1s⟩
      rcases (mem_queerSuperGrading_zero_iff 𝒜).mp hz₂ with ⟨h2f, h2s⟩
      rw [add_zero, mem_queerSuperGrading_zero_iff]
      exact ⟨add_mem (by simpa using SetLike.mul_mem_graded h1f h2f)
          (by simpa [h11] using SetLike.mul_mem_graded h1s h2s),
        add_mem (by simpa [h01] using SetLike.mul_mem_graded h1f h2s)
          (by simpa [h10] using SetLike.mul_mem_graded h1s h2f)⟩
    · rcases (mem_queerSuperGrading_zero_iff 𝒜).mp hz₁ with ⟨h1f, h1s⟩
      rcases (mem_queerSuperGrading_one_iff 𝒜).mp hz₂ with ⟨h2f, h2s⟩
      rw [h01, mem_queerSuperGrading_one_iff]
      exact ⟨add_mem (by simpa [h01] using SetLike.mul_mem_graded h1f h2f)
          (by simpa [h10] using SetLike.mul_mem_graded h1s h2s),
        add_mem (by simpa using SetLike.mul_mem_graded h1f h2s)
          (by simpa [h11] using SetLike.mul_mem_graded h1s h2f)⟩
    · rcases (mem_queerSuperGrading_one_iff 𝒜).mp hz₁ with ⟨h1f, h1s⟩
      rcases (mem_queerSuperGrading_zero_iff 𝒜).mp hz₂ with ⟨h2f, h2s⟩
      rw [h10, mem_queerSuperGrading_one_iff]
      exact ⟨add_mem (by simpa [h10] using SetLike.mul_mem_graded h1f h2f)
          (by simpa [h01] using SetLike.mul_mem_graded h1s h2s),
        add_mem (by simpa [h11] using SetLike.mul_mem_graded h1f h2s)
          (by simpa using SetLike.mul_mem_graded h1s h2f)⟩
    · rcases (mem_queerSuperGrading_one_iff 𝒜).mp hz₁ with ⟨h1f, h1s⟩
      rcases (mem_queerSuperGrading_one_iff 𝒜).mp hz₂ with ⟨h2f, h2s⟩
      rw [h11, mem_queerSuperGrading_zero_iff]
      exact ⟨add_mem (by simpa [h11] using SetLike.mul_mem_graded h1f h2f)
          (by simpa using SetLike.mul_mem_graded h1s h2s),
        add_mem (by simpa [h10] using SetLike.mul_mem_graded h1f h2s)
          (by simpa [h01] using SetLike.mul_mem_graded h1s h2f)⟩

/-- Associative `R`-superalgebra structure on `(QueerAssoc A, queerSuperGrading 𝒜)` induced by
a unital associative `R`-superalgebra `(A, 𝒜)`. -/
instance instGradedAlgebraQueerSuperGrading {R A : Type*} [CommSemiring R] [Ring A] [Algebra R A]
    (𝒜 : ZMod 2 → Submodule R A) [GradedAlgebra 𝒜] :
    GradedAlgebra (queerSuperGrading 𝒜) where
  __ := instGradedMulQueerSuperGrading 𝒜
  one_mem := (mem_queerSuperGrading_zero_iff 𝒜).mpr
    ⟨SetLike.GradedOne.one_mem, Submodule.zero_mem _⟩

end Case3Mul

section Case3Brackets

variable {R A : Type*} [CommRing R] [NonUnitalRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]
variable (𝒜 : ZMod 2 → Submodule R A) [DirectSum.Decomposition 𝒜] [SetLike.GradedMul 𝒜]

/-- Case 3 Lie queerification `q(A) = (Q(A))^S` of a (possibly non-unital) associative
`R`-superalgebra `(A, 𝒜)`. -/
@[instance_reducible]
def queerSuperLieSuperalgebra : LieSuperalgebra R (queerSuperGrading 𝒜) :=
  ofGradedNonUnitalAlgebra (queerSuperGrading 𝒜)

/-- Case 3 table entry `(0, 0)` #1: `[x, y] = x * y - y * x` for `x, y ∈ 𝒜 0`. -/
theorem case3_bracket_even_even {x y : A} (hx : x ∈ 𝒜 0) (hy : y ∈ 𝒜 0) :
    (queerSuperLieSuperalgebra 𝒜).bracket (queerInl x) (queerInl y) = queerInl (x * y - y * x) := by
  have hx' : queerInl x ∈ queerSuperGrading 𝒜 0 :=
    (mem_queerSuperGrading_zero_iff 𝒜).mpr ⟨hx, Submodule.zero_mem _⟩
  have hy' : queerInl y ∈ queerSuperGrading 𝒜 0 :=
    (mem_queerSuperGrading_zero_iff 𝒜).mpr ⟨hy, Submodule.zero_mem _⟩
  rw [queerSuperLieSuperalgebra, ofGradedNonUnitalAlgebra_bracket_apply_of_mem _ hx' hy',
    nuSupercomm_def, koszulSign_zero_left, one_smul]
  ext <;> simp

/-- Case 3 table entry `(0, 0)` #2: `[a, b] = a * b + b * a` for `a, b ∈ 𝒜 1`. -/
theorem case3_bracket_odd_odd {a b : A} (ha : a ∈ 𝒜 1) (hb : b ∈ 𝒜 1) :
    (queerSuperLieSuperalgebra 𝒜).bracket (queerInl a) (queerInl b) = queerInl (a * b + b * a) := by
  have ha' : queerInl a ∈ queerSuperGrading 𝒜 1 :=
    (mem_queerSuperGrading_one_iff 𝒜).mpr ⟨ha, Submodule.zero_mem _⟩
  have hb' : queerInl b ∈ queerSuperGrading 𝒜 1 :=
    (mem_queerSuperGrading_one_iff 𝒜).mpr ⟨hb, Submodule.zero_mem _⟩
  rw [queerSuperLieSuperalgebra, ofGradedNonUnitalAlgebra_bracket_apply_of_mem _ ha' hb',
    nuSupercomm_def, koszulSign_one_one, Units.neg_smul, one_smul, sub_neg_eq_add]
  ext <;> simp

/-- Case 3 table entry `(0, 0)` #3: `[Π(a), Π(b)] = a * b - b * a` for `a, b ∈ 𝒜 1`. -/
theorem case3_bracket_piOdd_piOdd {a b : A} (ha : a ∈ 𝒜 1) (hb : b ∈ 𝒜 1) :
    (queerSuperLieSuperalgebra 𝒜).bracket (queerPi a) (queerPi b) = queerInl (a * b - b * a) := by
  have ha' : queerPi a ∈ queerSuperGrading 𝒜 0 :=
    (mem_queerSuperGrading_zero_iff 𝒜).mpr ⟨Submodule.zero_mem _, ha⟩
  have hb' : queerPi b ∈ queerSuperGrading 𝒜 0 :=
    (mem_queerSuperGrading_zero_iff 𝒜).mpr ⟨Submodule.zero_mem _, hb⟩
  rw [queerSuperLieSuperalgebra, ofGradedNonUnitalAlgebra_bracket_apply_of_mem _ ha' hb',
    nuSupercomm_def, koszulSign_zero_left, one_smul]
  ext <;> simp

/-- Case 3 table entry `(0, 0)` #4: `[Π(x), Π(y)] = x * y + y * x` for `x, y ∈ 𝒜 0`. -/
theorem case3_bracket_piEven_piEven {x y : A} (hx : x ∈ 𝒜 0) (hy : y ∈ 𝒜 0) :
    (queerSuperLieSuperalgebra 𝒜).bracket (queerPi x) (queerPi y) = queerInl (x * y + y * x) := by
  have hx' : queerPi x ∈ queerSuperGrading 𝒜 1 :=
    (mem_queerSuperGrading_one_iff 𝒜).mpr ⟨Submodule.zero_mem _, hx⟩
  have hy' : queerPi y ∈ queerSuperGrading 𝒜 1 :=
    (mem_queerSuperGrading_one_iff 𝒜).mpr ⟨Submodule.zero_mem _, hy⟩
  rw [queerSuperLieSuperalgebra, ofGradedNonUnitalAlgebra_bracket_apply_of_mem _ hx' hy',
    nuSupercomm_def, koszulSign_one_one, Units.neg_smul, one_smul, sub_neg_eq_add]
  ext <;> simp

/-- Case 3 table entry `(0, 1)` #1: `[x, a] = x * a - a * x` for `x ∈ 𝒜 0`, `a ∈ 𝒜 1`. -/
theorem case3_bracket_even_odd {x a : A} (hx : x ∈ 𝒜 0) (ha : a ∈ 𝒜 1) :
    (queerSuperLieSuperalgebra 𝒜).bracket (queerInl x) (queerInl a) = queerInl (x * a - a * x) := by
  have hx' : queerInl x ∈ queerSuperGrading 𝒜 0 :=
    (mem_queerSuperGrading_zero_iff 𝒜).mpr ⟨hx, Submodule.zero_mem _⟩
  have ha' : queerInl a ∈ queerSuperGrading 𝒜 1 :=
    (mem_queerSuperGrading_one_iff 𝒜).mpr ⟨ha, Submodule.zero_mem _⟩
  rw [queerSuperLieSuperalgebra, ofGradedNonUnitalAlgebra_bracket_apply_of_mem _ hx' ha',
    nuSupercomm_def, koszulSign_zero_left, one_smul]
  ext <;> simp

/-- Case 3 table entry `(0, 1)` #2: `[Π(a), Π(x)] = a * x - x * a` for `a ∈ 𝒜 1`, `x ∈ 𝒜 0`. -/
theorem case3_bracket_piOdd_piEven {a x : A} (ha : a ∈ 𝒜 1) (hx : x ∈ 𝒜 0) :
    (queerSuperLieSuperalgebra 𝒜).bracket (queerPi a) (queerPi x) = queerInl (a * x - x * a) := by
  have ha' : queerPi a ∈ queerSuperGrading 𝒜 0 :=
    (mem_queerSuperGrading_zero_iff 𝒜).mpr ⟨Submodule.zero_mem _, ha⟩
  have hx' : queerPi x ∈ queerSuperGrading 𝒜 1 :=
    (mem_queerSuperGrading_one_iff 𝒜).mpr ⟨Submodule.zero_mem _, hx⟩
  rw [queerSuperLieSuperalgebra, ofGradedNonUnitalAlgebra_bracket_apply_of_mem _ ha' hx',
    nuSupercomm_def, koszulSign_zero_left, one_smul]
  ext <;> simp

/-- Case 3 table entry `(1, 0)` #1: `[x, Π(a)] = Π(x * a - a * x)` for `x ∈ 𝒜 0`, `a ∈ 𝒜 1`. -/
theorem case3_bracket_even_piOdd {x a : A} (hx : x ∈ 𝒜 0) (ha : a ∈ 𝒜 1) :
    (queerSuperLieSuperalgebra 𝒜).bracket (queerInl x) (queerPi a) = queerPi (x * a - a * x) := by
  have hx' : queerInl x ∈ queerSuperGrading 𝒜 0 :=
    (mem_queerSuperGrading_zero_iff 𝒜).mpr ⟨hx, Submodule.zero_mem _⟩
  have ha' : queerPi a ∈ queerSuperGrading 𝒜 0 :=
    (mem_queerSuperGrading_zero_iff 𝒜).mpr ⟨Submodule.zero_mem _, ha⟩
  rw [queerSuperLieSuperalgebra, ofGradedNonUnitalAlgebra_bracket_apply_of_mem _ hx' ha',
    nuSupercomm_def, koszulSign_zero_left, one_smul]
  ext <;> simp

/-- Case 3 table entry `(1, 0)` #2: `[a, Π(x)] = Π(a * x + x * a)` for `a ∈ 𝒜 1`, `x ∈ 𝒜 0`. -/
theorem case3_bracket_odd_piEven {a x : A} (ha : a ∈ 𝒜 1) (hx : x ∈ 𝒜 0) :
    (queerSuperLieSuperalgebra 𝒜).bracket (queerInl a) (queerPi x) = queerPi (a * x + x * a) := by
  have ha' : queerInl a ∈ queerSuperGrading 𝒜 1 :=
    (mem_queerSuperGrading_one_iff 𝒜).mpr ⟨ha, Submodule.zero_mem _⟩
  have hx' : queerPi x ∈ queerSuperGrading 𝒜 1 :=
    (mem_queerSuperGrading_one_iff 𝒜).mpr ⟨Submodule.zero_mem _, hx⟩
  rw [queerSuperLieSuperalgebra, ofGradedNonUnitalAlgebra_bracket_apply_of_mem _ ha' hx',
    nuSupercomm_def, koszulSign_one_one, Units.neg_smul, one_smul, sub_neg_eq_add]
  ext <;> simp

/-- Case 3 table entry `(1, 1)` #1: `[x, Π(y)] = Π(x * y - y * x)` for `x, y ∈ 𝒜 0`. -/
theorem case3_bracket_even_piEven {x y : A} (hx : x ∈ 𝒜 0) (hy : y ∈ 𝒜 0) :
    (queerSuperLieSuperalgebra 𝒜).bracket (queerInl x) (queerPi y) = queerPi (x * y - y * x) := by
  have hx' : queerInl x ∈ queerSuperGrading 𝒜 0 :=
    (mem_queerSuperGrading_zero_iff 𝒜).mpr ⟨hx, Submodule.zero_mem _⟩
  have hy' : queerPi y ∈ queerSuperGrading 𝒜 1 :=
    (mem_queerSuperGrading_one_iff 𝒜).mpr ⟨Submodule.zero_mem _, hy⟩
  rw [queerSuperLieSuperalgebra, ofGradedNonUnitalAlgebra_bracket_apply_of_mem _ hx' hy',
    nuSupercomm_def, koszulSign_zero_left, one_smul]
  ext <;> simp

/-- Case 3 table entry `(1, 1)` #2: `[a, Π(b)] = Π(a * b - b * a)` for `a, b ∈ 𝒜 1`. -/
theorem case3_bracket_odd_piOdd {a b : A} (ha : a ∈ 𝒜 1) (hb : b ∈ 𝒜 1) :
    (queerSuperLieSuperalgebra 𝒜).bracket (queerInl a) (queerPi b) = queerPi (a * b - b * a) := by
  have ha' : queerInl a ∈ queerSuperGrading 𝒜 1 :=
    (mem_queerSuperGrading_one_iff 𝒜).mpr ⟨ha, Submodule.zero_mem _⟩
  have hb' : queerPi b ∈ queerSuperGrading 𝒜 0 :=
    (mem_queerSuperGrading_zero_iff 𝒜).mpr ⟨Submodule.zero_mem _, hb⟩
  rw [queerSuperLieSuperalgebra, ofGradedNonUnitalAlgebra_bracket_apply_of_mem _ ha' hb',
    nuSupercomm_def, koszulSign_zero_right, one_smul]
  ext <;> simp

end Case3Brackets

end

end Papers.arxiv_2302_11857
