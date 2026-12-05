module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Waldemar Sieg, "Linear extensions of
   Baire-one and Borel functions", arXiv:2312.03765, https://arxiv.org/abs/2312.03765. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.SetTheory.Descriptive.BaireOne
public import Mathlib.Algebra.Module.Submodule.Order
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Order.Sublattice
public import Mathlib.Topology.Separation.PerfectlyNormal

import PaperLib.Topology.Baire.Lavrentiev
import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# Function Classes, the Jayne–Rogers Extension Theorem, and Linear Lattices

This module formalizes the function classes, separation examples, piecewise-continuous extension
theorem, and linear lattice / supremum-normed subspace structures from Sections 1 and 2 of
Waldemar Sieg, "Linear extensions of Baire-one and Borel functions" (`arXiv:2312.03765`), under
standard Lean axioms:

1. **Canonical descriptive and Baire-class-one reuse**: Baire-one mappings $\mathscr{B}_1(X, Y)$
   are represented directly by `_root_.IsBaireClassOne`, first-Borel-class mappings
   $\mathfrak{fcBor}(X, Y)$ by `Descriptive.IsBaireOne`, $F_\sigma$ sets by
   `Descriptive.IsBoldfaceSigma0 2`, and $G_\delta$ sets by `IsGδ`.
2. **Algebraic retractions and piecewise continuous / first-level Borel classes**: algebraic
   retractions (`IsAlgebraicRetraction`, `IsAmbientAlgebraicRetraction`), piecewise continuous
   maps $\mathscr{P}(X, Y)$ (`IsPiecewiseContinuous`), and first-level Borel maps
   $\mathfrak{flB}(X, Y)$ (`IsFirstLevelBorel`), together with the closed-preimage
   characterization of $\mathfrak{flB}(X, Y)$, the inclusion
   $\mathfrak{flB}(X, Y) \subseteq \mathfrak{fcBor}(X, Y)$ when open sets in $Y$ are $F_\sigma$
   (in particular for `[PerfectlyNormalSpace Y]`), and the classical Riemann (Thomae) function
   (`riemannFunction`) separating $\mathfrak{flB}(\mathbb{R}, \mathbb{R})$ from
   $\mathfrak{fcBor}(\mathbb{R}, \mathbb{R})$.
3. **Jayne–Rogers piecewise continuous extension**: any piecewise continuous map $f : A \to Y$
   from a subset $A \subseteq X$ of a metric space into a complete metric space $Y$ extends to a
   piecewise continuous map $\overline{f} : A_1 \to Y$ on an intersection $A_1 = G \cap F$ of a
   $G_\delta$ subset $G \subseteq X$ and an $F_\sigma$ subset $F \subseteq X$
   (`jayne_rogers_piecewiseContinuous_extension`).
4. **Linear lattice and bounded supremum-normed subspaces**: closure of
   $\mathfrak{fcBor}(X, \mathbb{R})$ under binary pairing into second-countable spaces, addition,
   scalar multiplication, and absolute value, inducing linear lattice (Riesz space) structures on
   `firstBorelSubmodule X` and `baireClassOneSubmodule X`, together with the bounded
   supremum-normed subspaces `boundedFirstBorelSubmodule X` and `boundedBaireOneSubmodule X` inside
   `lp (fun _ : X ↦ ℝ) ∞`.

## Main declarations

- `Papers.arxiv_2312_03765.IsAlgebraicRetraction`,
  `Papers.arxiv_2312_03765.IsAmbientAlgebraicRetraction`.
- `Papers.arxiv_2312_03765.IsPiecewiseContinuous`,
  `Papers.arxiv_2312_03765.isPiecewiseContinuous_iff_continuousOn`,
  `Papers.arxiv_2312_03765.isPiecewiseContinuous_iff_exists_monotone_isClosed`,
  `Papers.arxiv_2312_03765.Continuous.isPiecewiseContinuous`.
- `Papers.arxiv_2312_03765.IsFirstLevelBorel`,
  `Papers.arxiv_2312_03765.isFirstLevelBorel_iff_forall_isClosed`,
  `Papers.arxiv_2312_03765.IsFirstLevelBorel.isBaireOne_of_forall_isOpen`,
  `Papers.arxiv_2312_03765.IsFirstLevelBorel.isBaireOne`.
- `Papers.arxiv_2312_03765.riemannFunction`,
  `Papers.arxiv_2312_03765.isBaireOne_riemannFunction`,
  `Papers.arxiv_2312_03765.not_isFirstLevelBorel_riemannFunction`,
  `Papers.arxiv_2312_03765.firstLevelBorel_ne_firstBorel_real`.
- `Papers.arxiv_2312_03765.jayne_rogers_piecewiseContinuous_extension`.
- `Papers.arxiv_2312_03765.isBaireOne_prodMk_of_secondCountable`,
  `Papers.arxiv_2312_03765.isBaireOne_add`,
  `Papers.arxiv_2312_03765.isBaireOne_abs`.
- `Papers.arxiv_2312_03765.firstBorelSubmodule`,
  `Papers.arxiv_2312_03765.firstBorelSublattice`,
  `Papers.arxiv_2312_03765.baireClassOneSubmodule`,
  `Papers.arxiv_2312_03765.boundedFirstBorelSubmodule`,
  `Papers.arxiv_2312_03765.boundedBaireOneSubmodule`.

## Source correspondence

- `main.tex`, Section 1 (lines 130–159):
  - Algebraic retractions (line 131): `IsAlgebraicRetraction`, `IsAmbientAlgebraicRetraction`.
  - Piecewise continuous maps $\mathscr{P}(X, Y)$ (lines 135–136): `IsPiecewiseContinuous`.
  - First Borel class $\mathfrak{fcBor}(X, Y)$ (line 137): `Descriptive.IsBaireOne`.
  - First level Borel class $\mathfrak{flB}(X, Y)$ and closed-preimage equivalence (lines 138–143):
    `IsFirstLevelBorel`, `isFirstLevelBorel_iff_forall_isClosed`,
    `IsFirstLevelBorel.isBaireOne_of_forall_isOpen`, `IsFirstLevelBorel.isBaireOne`.
  - Classical Riemann function witness (lines 143–145): `riemannFunction`,
    `isBaireOne_riemannFunction`, `not_isFirstLevelBorel_riemannFunction`,
    `firstLevelBorel_ne_firstBorel_real`.
  - Supremum-normed bounded subspaces $\mathfrak{fcBor}^b$ and $\mathscr{B}_1^b$ (lines 146–147):
    `boundedFirstBorelSubmodule`, `boundedBaireOneSubmodule`,
    `norm_boundedFirstBorelSubmodule_eq_ciSup`, `norm_boundedBaireOneSubmodule_eq_ciSup`.
  - Theorem 1 (`\label{Jay_Rog}`, lines 156–159):
    `jayne_rogers_piecewiseContinuous_extension`.
- `main.tex`, Section 2 (lines 168–180):
  - Lemma 1 (`\label{suma_fcb}`, lines 168–170): `isBaireOne_add`.
  - Lemma 2 (`\label{modul_fcb}`, lines 173–175): `isBaireOne_abs`.
  - Corollary 1 (`\label{krata_liniowa}`, lines 178–180): `firstBorelSubmodule`,
    `firstBorelSublattice`, `firstBorelSubmodule_abs_eq`, and the ordered `DistribLattice` /
    `IsOrderedAddMonoid` / `PosSMulMono` instances on `firstBorelSubmodule X`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function Metric PaperLib Set TopologicalSpace Topology
open scoped ENNReal

namespace Descriptive
export PaperLib.Descriptive (IsBoldfaceSigma0 isBoldfaceSigma0_two_iff_exists_isClosed
  isBoldfacePi0_one_iff isBoldfacePi0_two_iff_isGδ)
end Descriptive

namespace Papers.arxiv_2312_03765

/-! ### Algebraic retractions -/

section AlgebraicRetractions

/-- A map `r : X → A` into a subtype `A : Set X` is an algebraic retraction onto `A` if
`(r x : X) = x` for every `x ∈ A`. -/
def IsAlgebraicRetraction {X : Type*} {A : Set X} (r : X → A) : Prop :=
  ∀ x, x ∈ A → (r x : X) = x

/-- Definitional unfolding of `IsAlgebraicRetraction`. -/
theorem isAlgebraicRetraction_def {X : Type*} {A : Set X} (r : X → A) :
    IsAlgebraicRetraction r = ∀ x, x ∈ A → (r x : X) = x :=
  rfl

/-- Equivalence unfolding `IsAlgebraicRetraction`. -/
@[simp, grind =]
theorem isAlgebraicRetraction_iff {X : Type*} {A : Set X} {r : X → A} :
    IsAlgebraicRetraction r ↔ ∀ x, x ∈ A → (r x : X) = x :=
  Iff.rfl

/-- Evaluating an algebraic retraction `r : X → A` on an element `a : A` recovers `a`. -/
theorem IsAlgebraicRetraction.apply_coe {X : Type*} {A : Set X} {r : X → A}
    (hr : IsAlgebraicRetraction r) (a : A) : r a.1 = a :=
  Subtype.ext (hr a.1 a.2)

/-- Every algebraic retraction `r : X → A` is surjective. -/
theorem IsAlgebraicRetraction.surjective {X : Type*} {A : Set X} {r : X → A}
    (hr : IsAlgebraicRetraction r) : Surjective r :=
  fun a ↦ ⟨a.1, hr.apply_coe a⟩

/-- An ambient self-map `φ : X → X` is an ambient algebraic retraction onto `A : Set X` if `φ`
takes all values in `A` and fixes every point of `A`. -/
def IsAmbientAlgebraicRetraction {X : Type*} (A : Set X) (φ : X → X) : Prop :=
  (∀ x, φ x ∈ A) ∧ ∀ x ∈ A, φ x = x

/-- Definitional unfolding of `IsAmbientAlgebraicRetraction`. -/
theorem isAmbientAlgebraicRetraction_def {X : Type*} (A : Set X) (φ : X → X) :
    IsAmbientAlgebraicRetraction A φ = ((∀ x, φ x ∈ A) ∧ ∀ x ∈ A, φ x = x) :=
  rfl

/-- Equivalence unfolding `IsAmbientAlgebraicRetraction`. -/
@[simp, grind =]
theorem isAmbientAlgebraicRetraction_iff {X : Type*} {A : Set X} {φ : X → X} :
    IsAmbientAlgebraicRetraction A φ ↔ (∀ x, φ x ∈ A) ∧ ∀ x ∈ A, φ x = x :=
  Iff.rfl

/-- Restricting the codomain of an ambient algebraic retraction `φ : X → X` onto `A` yields an
algebraic retraction `X → A`. -/
theorem IsAmbientAlgebraicRetraction.codRestrict {X : Type*} {A : Set X} {φ : X → X}
    (hφ : IsAmbientAlgebraicRetraction A φ) :
    IsAlgebraicRetraction (A.codRestrict φ hφ.1) :=
  fun x hx ↦ hφ.2 x hx

/-- Composing an algebraic retraction `r : X → A` with `Subtype.val` yields an ambient algebraic
retraction onto `A`. -/
theorem IsAlgebraicRetraction.isAmbientAlgebraicRetraction {X : Type*} {A : Set X} {r : X → A}
    (hr : IsAlgebraicRetraction r) :
    IsAmbientAlgebraicRetraction A (fun x ↦ (r x : X)) :=
  ⟨fun x ↦ (r x).2, hr⟩

end AlgebraicRetractions

/-! ### Piecewise continuous maps -/

section PiecewiseContinuous

/-- A map `f : X → Y` between topological spaces is piecewise continuous (`IsPiecewiseContinuous`)
if `X` is covered by an increasing sequence `K : ℕ → Set X` of nonempty closed sets such that the
domain restriction `(K n).domRestrict f` is continuous for every `n : ℕ`. -/
def IsPiecewiseContinuous {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) : Prop :=
  ∃ K : ℕ → Set X, Monotone K ∧ (∀ n, (K n).Nonempty) ∧ (∀ n, IsClosed (K n)) ∧
    (⋃ n, K n) = Set.univ ∧ ∀ n, Continuous ((K n).domRestrict f)

/-- Definitional unfolding of `IsPiecewiseContinuous`. -/
theorem isPiecewiseContinuous_def {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) :
    IsPiecewiseContinuous f =
      ∃ K : ℕ → Set X, Monotone K ∧ (∀ n, (K n).Nonempty) ∧ (∀ n, IsClosed (K n)) ∧
        (⋃ n, K n) = Set.univ ∧ ∀ n, Continuous ((K n).domRestrict f) :=
  rfl

/-- Equivalence unfolding `IsPiecewiseContinuous`. -/
@[simp, grind =]
theorem isPiecewiseContinuous_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} :
    IsPiecewiseContinuous f ↔
      ∃ K : ℕ → Set X, Monotone K ∧ (∀ n, (K n).Nonempty) ∧ (∀ n, IsClosed (K n)) ∧
        (⋃ n, K n) = Set.univ ∧ ∀ n, Continuous ((K n).domRestrict f) :=
  Iff.rfl

/-- Characterization of `IsPiecewiseContinuous` via `ContinuousOn` on each closed piece. -/
theorem isPiecewiseContinuous_iff_continuousOn {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f : X → Y} :
    IsPiecewiseContinuous f ↔
      ∃ K : ℕ → Set X, Monotone K ∧ (∀ n, (K n).Nonempty) ∧ (∀ n, IsClosed (K n)) ∧
        (⋃ n, K n) = Set.univ ∧ ∀ n, ContinuousOn f (K n) := by
  simp_rw [isPiecewiseContinuous_iff, continuousOn_iff_continuous_domRestrict]

/-- On a nonempty domain `X`, the nonemptiness condition `(K n).Nonempty` in
`IsPiecewiseContinuous` is redundant because an increasing closed cover of `X` can be shifted to
start at its first nonempty piece. -/
theorem isPiecewiseContinuous_iff_exists_monotone_isClosed {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [Nonempty X] {f : X → Y} :
    IsPiecewiseContinuous f ↔
      ∃ K : ℕ → Set X, Monotone K ∧ (∀ n, IsClosed (K n)) ∧
        (⋃ n, K n) = Set.univ ∧ ∀ n, Continuous ((K n).domRestrict f) := by
  refine ⟨fun ⟨K, hKm, _, hKc, hKcov, hKcont⟩ ↦ ⟨K, hKm, hKc, hKcov, hKcont⟩, ?_⟩
  rintro ⟨K, hKm, hKc, hKcov, hKcont⟩
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨n₀, hx₀⟩ := mem_iUnion.mp (hKcov.ge (mem_univ x₀))
  refine ⟨fun n ↦ K (n + n₀), fun a b hab ↦ hKm (Nat.add_le_add_right hab n₀),
    fun n ↦ ⟨x₀, hKm (Nat.le_add_left n₀ n) hx₀⟩, fun n ↦ hKc (n + n₀), ?_,
    fun n ↦ hKcont (n + n₀)⟩
  refine eq_univ_of_forall fun x ↦ ?_
  obtain ⟨m, hxm⟩ := mem_iUnion.mp (hKcov.ge (mem_univ x))
  exact mem_iUnion.mpr ⟨m, hKm (Nat.le_add_right m n₀) hxm⟩

/-- Every continuous map out of a nonempty topological space is piecewise continuous. -/
theorem Continuous.isPiecewiseContinuous {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [Nonempty X] {f : X → Y} (hf : Continuous f) :
    IsPiecewiseContinuous f :=
  ⟨fun _ ↦ Set.univ, monotone_const, fun _ ↦ univ_nonempty, fun _ ↦ isClosed_univ,
    iUnion_const Set.univ, fun _ ↦ hf.comp continuous_subtype_val⟩

end PiecewiseContinuous

/-! ### First level Borel class and the Riemann separation witness -/

section FirstLevelBorel

/-- A map `f : X → Y` between topological spaces belongs to the first level Borel class
(`IsFirstLevelBorel f`) if the preimage of every $F_\sigma$ subset of `Y`
(`Descriptive.IsBoldfaceSigma0 2`) is an $F_\sigma$ subset of `X`. -/
def IsFirstLevelBorel {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) : Prop :=
  ∀ S : Set Y, Descriptive.IsBoldfaceSigma0 2 S → Descriptive.IsBoldfaceSigma0 2 (f ⁻¹' S)

/-- Definitional unfolding of `IsFirstLevelBorel`. -/
theorem isFirstLevelBorel_def {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) :
    IsFirstLevelBorel f =
      ∀ S : Set Y, Descriptive.IsBoldfaceSigma0 2 S → Descriptive.IsBoldfaceSigma0 2 (f ⁻¹' S) :=
  rfl

/-- Equivalence unfolding `IsFirstLevelBorel`. -/
@[simp, grind =]
theorem isFirstLevelBorel_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} :
    IsFirstLevelBorel f ↔
      ∀ S : Set Y, Descriptive.IsBoldfaceSigma0 2 S → Descriptive.IsBoldfaceSigma0 2 (f ⁻¹' S) :=
  Iff.rfl

/-- The identity map on any topological space belongs to the first level Borel class. -/
@[simp high]
theorem isFirstLevelBorel_id {X : Type*} [TopologicalSpace X] :
    IsFirstLevelBorel (id : X → X) :=
  fun _ hS ↦ hS

/-- Constant maps between topological spaces belong to the first level Borel class. -/
@[simp high]
theorem isFirstLevelBorel_const {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (y : Y) :
    IsFirstLevelBorel (fun _ : X ↦ y) := fun S _ ↦ by
  by_cases hy : y ∈ S
  · simp [Set.preimage_const_of_mem hy]
  · simp [Set.preimage_const_of_notMem hy]

/-- The first level Borel class is closed under composition. -/
theorem IsFirstLevelBorel.comp {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {g : Y → Z} {f : X → Y} (hg : IsFirstLevelBorel g)
    (hf : IsFirstLevelBorel f) : IsFirstLevelBorel (g ∘ f) :=
  fun S hS ↦ Set.preimage_comp.symm ▸ hf (g ⁻¹' S) (hg S hS)

/-- Every continuous map between topological spaces belongs to the first level Borel class. -/
theorem Continuous.isFirstLevelBorel {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f : X → Y} (hf : Continuous f) : IsFirstLevelBorel f :=
  fun _ hS ↦ hS.preimage hf

/-- A map `f : X → Y` belongs to the first level Borel class if and only if the preimage of every
closed subset of `Y` is an $F_\sigma$ subset of `X`. -/
theorem isFirstLevelBorel_iff_forall_isClosed {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f : X → Y} :
    IsFirstLevelBorel f ↔
      ∀ F : Set Y, IsClosed F → Descriptive.IsBoldfaceSigma0 2 (f ⁻¹' F) := by
  refine ⟨fun hf F hF ↦ hf F (Descriptive.isBoldfacePi0_one_iff.mpr hF).isBoldfaceSigma0_succ,
    fun hf S hS ↦ ?_⟩
  obtain ⟨F, hFc, rfl⟩ := Descriptive.isBoldfaceSigma0_two_iff_exists_isClosed.mp hS
  rw [Set.preimage_iUnion]
  exact PaperLib.Descriptive.IsBoldfaceSigma0.iUnion_nat fun k ↦ hf (F k) (hFc k)

/-- If every open subset of `Y` is $F_\sigma$, then every first-level Borel map `f : X → Y`
belongs to the first Borel class (`Descriptive.IsBaireOne`). -/
theorem IsFirstLevelBorel.isBaireOne_of_forall_isOpen {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f : X → Y} (hf : IsFirstLevelBorel f)
    (hY : ∀ U : Set Y, IsOpen U → Descriptive.IsBoldfaceSigma0 2 U) :
    Descriptive.IsBaireOne f :=
  fun U hU ↦ hf U (hY U hU)

/-- When `Y` is perfectly normal, every first-level Borel map `f : X → Y` belongs to the first
Borel class (`Descriptive.IsBaireOne`). -/
theorem IsFirstLevelBorel.isBaireOne {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [PerfectlyNormalSpace Y] {f : X → Y} (hf : IsFirstLevelBorel f) :
    Descriptive.IsBaireOne f :=
  hf.isBaireOne_of_forall_isOpen fun _ hU ↦ hU.isBoldfaceSigma0_two

/-- Every piecewise continuous map between topological spaces belongs to the first level Borel
class (`IsFirstLevelBorel`). -/
theorem IsPiecewiseContinuous.isFirstLevelBorel {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f : X → Y} (hf : IsPiecewiseContinuous f) :
    IsFirstLevelBorel f := by
  obtain ⟨K, -, -, hKc, hKcov, hKcont⟩ := hf
  rw [isFirstLevelBorel_iff_forall_isClosed]
  intro F hF
  choose C hCc hCF using fun n ↦ isClosed_induced_iff.mp (hF.preimage (hKcont n))
  refine Descriptive.isBoldfaceSigma0_two_iff_exists_isClosed.mpr
    ⟨fun n ↦ K n ∩ C n, fun n ↦ (hKc n).inter (hCc n), ?_⟩
  ext x
  simp only [mem_preimage, mem_iUnion, mem_inter_iff]
  refine ⟨fun hxF ↦ ?_, fun ⟨n, hxK, hxC⟩ ↦ ?_⟩
  · obtain ⟨n, hxK⟩ := mem_iUnion.mp (hKcov.ge (mem_univ x))
    have hxpre : (⟨x, hxK⟩ : K n) ∈ (K n).domRestrict f ⁻¹' F := hxF
    exact ⟨n, hxK, mem_preimage.mp (hCF n ▸ hxpre)⟩
  · have hxpre : (⟨x, hxK⟩ : K n) ∈ (K n).domRestrict f ⁻¹' F :=
      (hCF n).symm ▸ mem_preimage.mpr hxC
    exact hxpre

/-- Every piecewise continuous map into a perfectly normal space belongs to the first Borel class
(`Descriptive.IsBaireOne`). -/
theorem IsPiecewiseContinuous.isBaireOne {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [PerfectlyNormalSpace Y] {f : X → Y} (hf : IsPiecewiseContinuous f) :
    Descriptive.IsBaireOne f :=
  hf.isFirstLevelBorel.isBaireOne

/-- The classical Riemann (Thomae) function on `ℝ`, sending each rational `q : ℚ` to `(q.den : ℝ)⁻¹`
and each irrational real number to `0`. -/
noncomputable def riemannFunction (x : ℝ) : ℝ := by
  classical
  exact if hx : ∃ q : ℚ, (q : ℝ) = x then ((Classical.choose hx).den : ℝ)⁻¹ else 0

/-- Definitional unfolding of `riemannFunction`. -/
theorem riemannFunction_def (x : ℝ) :
    riemannFunction x =
      by classical exact if hx : ∃ q : ℚ, (q : ℝ) = x then ((Classical.choose hx).den : ℝ)⁻¹
        else 0 :=
  rfl

/-- On a rational number `q : ℚ`, `riemannFunction` evaluates to `(q.den : ℝ)⁻¹`. -/
@[simp]
theorem riemannFunction_ratCast (q : ℚ) : riemannFunction (q : ℝ) = (q.den : ℝ)⁻¹ := by
  classical
  have hx : ∃ r : ℚ, (r : ℝ) = (q : ℝ) := ⟨q, rfl⟩
  rw [riemannFunction_def, dite_eq_left hx]
  have hq : Classical.choose hx = q := Rat.cast_injective (Classical.choose_spec hx)
  rw [hq]

/-- On an irrational real number `x`, `riemannFunction x = 0`. -/
theorem riemannFunction_of_irrational {x : ℝ} (hx : Irrational x) : riemannFunction x = 0 := by
  classical
  have hnot : ¬ ∃ q : ℚ, (q : ℝ) = x := hx
  rw [riemannFunction_def, dite_eq_right hnot]

/-- The Riemann function is everywhere nonnegative. -/
theorem riemannFunction_nonneg (x : ℝ) : 0 ≤ riemannFunction x := by
  by_cases hx : ∃ q : ℚ, (q : ℝ) = x
  · obtain ⟨q, rfl⟩ := hx
    rw [riemannFunction_ratCast]
    positivity
  · exact (riemannFunction_of_irrational hx).ge

/-- The Riemann function vanishes at `x` if and only if `x` is irrational. -/
theorem riemannFunction_eq_zero_iff (x : ℝ) : riemannFunction x = 0 ↔ Irrational x := by
  refine ⟨fun h0 ⟨q, hq⟩ ↦ ?_, riemannFunction_of_irrational⟩
  subst hq
  rw [riemannFunction_ratCast, inv_eq_zero, Nat.cast_eq_zero] at h0
  exact q.den_nz h0

private lemma isBoldfaceSigma0_two_of_countable {X : Type*} [TopologicalSpace X] [T1Space X]
    {S : Set X} (hS : S.Countable) : Descriptive.IsBoldfaceSigma0 2 S := by
  have heq : S = ⋃ x : S, {(x : X)} := by
    ext y
    simp
  rw [heq]
  have _ : Countable S := hS.to_subtype
  exact PaperLib.Descriptive.IsBoldfaceSigma0.iUnion fun _ ↦
    (Descriptive.isBoldfacePi0_one_iff.mpr isClosed_singleton).isBoldfaceSigma0_succ

private lemma isClosed_riemannFunction_ge {ε : ℝ} (hε : 0 < ε) :
    IsClosed {x : ℝ | ε ≤ riemannFunction x} := by
  let N : ℕ := ⌊ε⁻¹⌋₊
  have hNpos : (0 : ℝ) < (N.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos N)
  have hsub : {x : ℝ | ε ≤ riemannFunction x} ⊆
      Set.range (fun z : ℤ ↦ (z : ℝ) / (N.factorial : ℝ)) := by
    intro x hx
    change ε ≤ riemannFunction x at hx
    have hrat : ∃ q : ℚ, (q : ℝ) = x := by
      by_contra hnot
      have h0 : riemannFunction x = 0 := riemannFunction_of_irrational hnot
      linarith
    obtain ⟨q, rfl⟩ := hrat
    rw [riemannFunction_ratCast] at hx
    have hden_pos : (0 : ℝ) < (q.den : ℝ) := Nat.cast_pos.mpr q.pos
    have hden_le : (q.den : ℝ) ≤ ε⁻¹ := (le_inv_comm₀ hε hden_pos).mp hx
    have hden_nat : q.den ≤ N := Nat.le_floor hden_le
    obtain ⟨k, hk⟩ := Nat.dvd_factorial q.pos hden_nat
    refine ⟨q.num * (k : ℤ), ?_⟩
    have hqcast : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := Rat.cast_def q
    have hfact : (N.factorial : ℝ) = (q.den : ℝ) * (k : ℝ) := by exact_mod_cast hk
    rw [hqcast, hfact]
    push_cast
    have hk_ne : (k : ℝ) ≠ 0 := by
      intro hk0
      rw [hk0, mul_zero] at hfact
      linarith
    field_simp [hden_pos.ne', hk_ne]
  rw [← closure_subset_iff_isClosed]
  intro x₀ hx₀
  by_contra hx₀not
  let δ : ℝ := (2 * (N.factorial : ℝ))⁻¹
  have hδ : 0 < δ := by positivity
  obtain ⟨y₁, hy₁S, hy₁ball⟩ := Metric.mem_closure_iff.mp hx₀ δ hδ
  have hy₁_ne : y₁ ≠ x₀ := fun heq ↦ hx₀not (heq ▸ hy₁S)
  have hdist₁ : 0 < dist x₀ y₁ := dist_pos.mpr hy₁_ne.symm
  obtain ⟨y₂, hy₂S, hy₂ball⟩ :=
    Metric.mem_closure_iff.mp hx₀ (min δ (dist x₀ y₁)) (lt_min hδ hdist₁)
  obtain ⟨z₁, hz₁⟩ := hsub hy₁S
  obtain ⟨z₂, hz₂⟩ := hsub hy₂S
  have hy₂_lt : dist x₀ y₂ < dist x₀ y₁ := hy₂ball.trans_le (min_le_right _ _)
  have hne_y : y₁ ≠ y₂ := fun heq ↦ hy₂_lt.ne (heq ▸ rfl)
  have hne_z : z₁ ≠ z₂ := fun heq ↦ hne_y (by rw [← hz₁, ← hz₂, heq])
  have h1 : (1 : ℝ) ≤ |(z₁ : ℝ) - (z₂ : ℝ)| := by
    have hne_int : (1 : ℤ) ≤ |z₁ - z₂| := Int.one_le_abs (sub_ne_zero.mpr hne_z)
    exact_mod_cast hne_int
  have hdiff : |y₁ - y₂| = |(z₁ : ℝ) - (z₂ : ℝ)| / (N.factorial : ℝ) := by
    rw [← hz₁, ← hz₂, ← sub_div, abs_div, abs_of_pos hNpos]
  have hge : (N.factorial : ℝ)⁻¹ ≤ dist y₁ y₂ := by
    rw [Real.dist_eq, hdiff, inv_eq_one_div]
    exact div_le_div_of_nonneg_right h1 hNpos.le
  have hy₁δ : dist y₁ x₀ < δ := by rwa [dist_comm]
  have hy₂δ : dist x₀ y₂ < δ := hy₂ball.trans_le (min_le_left _ _)
  have hlt : dist y₁ y₂ < 2 * δ := by
    linarith [dist_triangle y₁ x₀ y₂]
  have h2δ : 2 * δ = (N.factorial : ℝ)⁻¹ := by
    dsimp [δ]
    field_simp [hNpos.ne']
  linarith

/-- The classical Riemann function belongs to the first Borel class (`Descriptive.IsBaireOne`). -/
theorem isBaireOne_riemannFunction : Descriptive.IsBaireOne riemannFunction := by
  intro U hU
  by_cases h0 : (0 : ℝ) ∈ U
  · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU 0 h0
    have heq : riemannFunction ⁻¹' U =
        {x : ℝ | riemannFunction x < ε} ∪
          (riemannFunction ⁻¹' U ∩ {x : ℝ | ε ≤ riemannFunction x}) := by
      ext x
      simp only [mem_preimage, mem_union, mem_ofPred_eq, mem_inter_iff]
      refine ⟨fun hxU ↦ ?_, fun h ↦ h.elim (fun hlt ↦ ?_) And.left⟩
      · by_cases hlt : riemannFunction x < ε
        · exact Or.inl hlt
        · exact Or.inr ⟨hxU, le_of_not_gt hlt⟩
      · apply hball
        rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (riemannFunction_nonneg x)]
        exact hlt
    rw [heq]
    have hopen : IsOpen {x : ℝ | riemannFunction x < ε} := by
      convert (isClosed_riemannFunction_ge hε).isOpen_compl using 1
      ext x
      simp [not_le]
    have hcount : (riemannFunction ⁻¹' U ∩ {x : ℝ | ε ≤ riemannFunction x}).Countable := by
      refine (countable_range ((↑) : ℚ → ℝ)).mono fun x ⟨_, hxε⟩ ↦ ?_
      change ε ≤ riemannFunction x at hxε
      by_contra hnot
      have hzero : riemannFunction x = 0 := riemannFunction_of_irrational hnot
      linarith
    exact hopen.isBoldfaceSigma0_two.union (isBoldfaceSigma0_two_of_countable hcount)
  · refine isBoldfaceSigma0_two_of_countable ((countable_range ((↑) : ℚ → ℝ)).mono fun x hx ↦ ?_)
    by_contra hnot
    exact h0 (riemannFunction_of_irrational hnot ▸ hx)

/-- The classical Riemann function does not belong to the first level Borel class. -/
theorem not_isFirstLevelBorel_riemannFunction : ¬ IsFirstLevelBorel riemannFunction := by
  intro hf
  have hpre : riemannFunction ⁻¹' {(0 : ℝ)} = {x : ℝ | Irrational x} := by
    ext x
    simp [riemannFunction_eq_zero_iff]
  have hfs : Descriptive.IsBoldfaceSigma0 2 {x : ℝ | Irrational x} :=
    hpre ▸ isFirstLevelBorel_iff_forall_isClosed.mp hf {(0 : ℝ)} isClosed_singleton
  obtain ⟨F, hFc, hFeq⟩ := Descriptive.isBoldfaceSigma0_two_iff_exists_isClosed.mp hfs
  have hFint (n : ℕ) : interior (F n) = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro x hx
    obtain ⟨_, hqint, q, rfl⟩ :=
      Rat.denseRange_cast.inter_open_nonempty (interior (F n)) isOpen_interior ⟨x, hx⟩
    have hqirr : Irrational (q : ℝ) :=
      hFeq.symm.subset (mem_iUnion.mpr ⟨n, interior_subset hqint⟩)
    exact hqirr ⟨q, rfl⟩
  have hF_res (n : ℕ) : (F n)ᶜ ∈ residual ℝ :=
    residual_of_dense_open (hFc n).isOpen_compl (by rw [dense_iff_closure_eq, closure_compl,
      hFint n, compl_empty])
  have hrat_res (q : ℚ) : {(q : ℝ)}ᶜ ∈ residual ℝ :=
    residual_of_dense_open isClosed_singleton.isOpen_compl (dense_compl_singleton (q : ℝ))
  have hinter_res : ((⋂ n : ℕ, (F n)ᶜ) ∩ (⋂ q : ℚ, {(q : ℝ)}ᶜ)) ∈ residual ℝ :=
    inter_mem (countable_iInter_mem.mpr hF_res) (countable_iInter_mem.mpr hrat_res)
  obtain ⟨x, hxF, hxQ⟩ := (dense_of_mem_residual hinter_res).nonempty
  by_cases hxrat : ∃ q : ℚ, (q : ℝ) = x
  · obtain ⟨q, rfl⟩ := hxrat
    exact mem_iInter.mp hxQ q rfl
  · have hxU : x ∈ ⋃ n, F n := hFeq.subset hxrat
    obtain ⟨n, hxn⟩ := mem_iUnion.mp hxU
    exact mem_iInter.mp hxF n hxn

/-- On `ℝ`, the family of first-level Borel functions `ℝ → ℝ` is strictly smaller than the family
of first-Borel-class functions `ℝ → ℝ`. -/
theorem firstLevelBorel_ne_firstBorel_real :
    {f : ℝ → ℝ | IsFirstLevelBorel f} ≠ {f : ℝ → ℝ | Descriptive.IsBaireOne f} := by
  intro heq
  have hmem : riemannFunction ∈ {f : ℝ → ℝ | Descriptive.IsBaireOne f} :=
    isBaireOne_riemannFunction
  rw [← heq] at hmem
  exact not_isFirstLevelBorel_riemannFunction hmem

end FirstLevelBorel

/-! ### Jayne–Rogers piecewise continuous extension theorem -/

section JayneRogers

/-- **Jayne–Rogers Extension Theorem**: if `X` and `Y` are metric spaces with `Y` complete,
`A ⊆ X`, and `f : A → Y` is piecewise continuous, then there exist a subset `A₁ ⊆ X` with
`A ⊆ A₁`, a $G_\delta$ set `G ⊆ X`, an $F_\sigma$ set `F ⊆ X` with `A₁ = G ∩ F`, and a piecewise
continuous function `fBar : A₁ → Y` extending `f`. -/
theorem jayne_rogers_piecewiseContinuous_extension {X Y : Type*}
    [MetricSpace X] [MetricSpace Y] [CompleteSpace Y] {A : Set X} {f : A → Y}
    (hf : IsPiecewiseContinuous f) :
    ∃ (A₁ G F : Set X) (hAA₁ : A ⊆ A₁) (fBar : A₁ → Y),
      IsGδ G ∧ Descriptive.IsBoldfaceSigma0 2 F ∧ A₁ = G ∩ F ∧
      IsPiecewiseContinuous fBar ∧
      ∀ a : A, fBar ⟨a.1, hAA₁ a.2⟩ = f a := by
  classical
  obtain ⟨K, hKm, hKne, hKc, hKcov, hKcont⟩ := hf
  let K₀ : ℕ → Set X := fun n ↦ ((↑) : A → X) '' K n
  have hK₀m : Monotone K₀ := fun m n hmn ↦ image_mono (hKm hmn)
  have hK₀ne (n : ℕ) : (K₀ n).Nonempty := (hKne n).image _
  have hK₀A (n : ℕ) : K₀ n ⊆ A := Subtype.coe_image_subset A (K n)
  have hK₀_closed_rel (n : ℕ) : A ∩ closure (K₀ n) = K₀ n := by
    refine Subset.antisymm (fun x ⟨hxA, hxcl⟩ ↦ ?_)
      (fun x hx ↦ ⟨hK₀A n hx, subset_closure hx⟩)
    obtain ⟨C, hCc, hCK⟩ := isClosed_induced_iff.mp (hKc n)
    have hK₀C : K₀ n ⊆ C := by
      rintro _ ⟨a, ha, rfl⟩
      exact mem_preimage.mp (hCK.symm ▸ ha)
    have hxC : x ∈ C := (closure_minimal hK₀C hCc) hxcl
    have haK : (⟨x, hxA⟩ : A) ∈ K n := hCK ▸ mem_preimage.mpr hxC
    exact ⟨⟨x, hxA⟩, haK, rfl⟩
  let fn (n : ℕ) : K₀ n → Y := fun x ↦
    f ⟨x.1, hK₀A n x.2⟩
  have hfn_cont (n : ℕ) : Continuous (fn n) := by
    have hmem (x : K₀ n) : (⟨x.1, hK₀A n x.2⟩ : A) ∈ K n := by
      rcases x.2 with ⟨a, ha, hax⟩
      have heq : a = ⟨x.1, hK₀A n x.2⟩ := Subtype.ext hax
      exact heq ▸ ha
    let incl : K₀ n → K n := fun x ↦ ⟨⟨x.1, hK₀A n x.2⟩, hmem x⟩
    have hincl_cont : Continuous incl :=
      Continuous.subtype_mk (Continuous.subtype_mk continuous_subtype_val _) _
    exact (hKcont n).comp hincl_cont
  choose Gn hK₀Gn gn hGn_gδ hGn_cl hgn_cont hgn_ext using fun n ↦
    (hfn_cont n).exists_isGδ_subtype_extension isClosed_closure.isGδ
  have hagree_le : ∀ {n m : ℕ}, n ≤ m → ∀ x (hxn : x ∈ Gn n) (hxm : x ∈ Gn m),
      gn n ⟨x, hxn⟩ = gn m ⟨x, hxm⟩ := by
    intro n m hnm x hxn hxm
    let S : Set X := Gn n ∩ Gn m
    have hxS : x ∈ S := ⟨hxn, hxm⟩
    have hK₀S : K₀ n ⊆ S := fun z hz ↦ ⟨hK₀Gn n hz, hK₀Gn m (hK₀m hnm hz)⟩
    let D : Set S := {z : S | z.1 ∈ K₀ n}
    have hxclD : (⟨x, hxS⟩ : S) ∈ closure D := by
      rw [_root_.mem_closure_iff]
      intro V hVo hxV
      obtain ⟨U, hUo, rfl⟩ := isOpen_induced_iff.mp hVo
      obtain ⟨z, hzU, hzK₀⟩ := _root_.mem_closure_iff.mp (hGn_cl n hxn) U hUo hxV
      exact ⟨⟨z, hK₀S hzK₀⟩, hzU, hzK₀⟩
    have hne : (𝓝[D] (⟨x, hxS⟩ : S)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hxclD
    let φ₁ : S → Y := fun z ↦ gn n ⟨z.1, z.2.1⟩
    let φ₂ : S → Y := fun z ↦ gn m ⟨z.1, z.2.2⟩
    have hφ₁_cont : Continuous φ₁ :=
      (hgn_cont n).comp (Continuous.subtype_mk continuous_subtype_val _)
    have hφ₂_cont : Continuous φ₂ :=
      (hgn_cont m).comp (Continuous.subtype_mk continuous_subtype_val _)
    have heqD : EqOn φ₁ φ₂ D := by
      intro z hzD
      change gn n ⟨z.1, z.2.1⟩ = gn m ⟨z.1, z.2.2⟩
      have h1 : gn n ⟨z.1, hK₀Gn n hzD⟩ = f ⟨z.1, hK₀A n hzD⟩ := hgn_ext n ⟨z.1, hzD⟩
      have h2 : gn m ⟨z.1, hK₀Gn m (hK₀m hnm hzD)⟩ =
          f ⟨z.1, hK₀A m (hK₀m hnm hzD)⟩ := hgn_ext m ⟨z.1, hK₀m hnm hzD⟩
      exact h1.trans h2.symm
    have ht₁ : Tendsto φ₁ (𝓝[D] ⟨x, hxS⟩) (𝓝 (φ₁ ⟨x, hxS⟩)) :=
      hφ₁_cont.continuousAt.continuousWithinAt
    have ht₂ : Tendsto φ₁ (𝓝[D] ⟨x, hxS⟩) (𝓝 (φ₂ ⟨x, hxS⟩)) :=
      (hφ₂_cont.continuousAt.continuousWithinAt).congr'
        (eventuallyEq_nhdsWithin_iff.mpr (Eventually.of_forall fun z hz ↦ (heqD hz).symm))
    exact tendsto_nhds_unique ht₁ ht₂
  have hagree : ∀ (n m : ℕ) (x : X) (hxn : x ∈ Gn n) (hxm : x ∈ Gn m),
      gn n ⟨x, hxn⟩ = gn m ⟨x, hxm⟩ := by
    intro n m x hxn hxm
    rcases le_total n m with hnm | hmn
    · exact hagree_le hnm x hxn hxm
    · exact (hagree_le hmn x hxm hxn).symm
  let F : Set X := ⋃ n : ℕ, closure (K₀ n)
  let G : Set X := ⋂ n : ℕ, ((closure (K₀ n))ᶜ ∪ Gn n)
  let A₁ : Set X := G ∩ F
  have hF_fs : Descriptive.IsBoldfaceSigma0 2 F :=
    Descriptive.isBoldfaceSigma0_two_iff_exists_isClosed.mpr
      ⟨fun n ↦ closure (K₀ n), fun _ ↦ isClosed_closure, rfl⟩
  have hG_gδ : IsGδ G :=
    IsGδ.iInter fun n ↦ isClosed_closure.isOpen_compl.isGδ.union (hGn_gδ n)
  have hAA₁ : A ⊆ A₁ := by
    intro x hxA
    refine ⟨mem_iInter.mpr fun n ↦ ?_, ?_⟩
    · by_cases hxcl : x ∈ closure (K₀ n)
      · have hxK₀ : x ∈ K₀ n := (hK₀_closed_rel n).subset ⟨hxA, hxcl⟩
        exact Or.inr (hK₀Gn n hxK₀)
      · exact Or.inl hxcl
    · obtain ⟨m, hxm⟩ := mem_iUnion.mp (hKcov.ge (mem_univ (⟨x, hxA⟩ : A)))
      exact mem_iUnion.mpr ⟨m, subset_closure ⟨⟨x, hxA⟩, hxm, rfl⟩⟩
  have hex_cl (x : A₁) : ∃ n : ℕ, x.1 ∈ closure (K₀ n) := mem_iUnion.mp x.2.2
  have hmem_Gn {x : A₁} {n : ℕ} (hxn : x.1 ∈ closure (K₀ n)) : x.1 ∈ Gn n := by
    rcases mem_iInter.mp x.2.1 n with hnot | hGn
    · exact (hnot hxn).elim
    · exact hGn
  let fBar : A₁ → Y := fun x ↦
    gn (Nat.find (hex_cl x)) ⟨x.1, hmem_Gn (Nat.find_spec (hex_cl x))⟩
  have hfBar_eq (x : A₁) (n : ℕ) (hxn : x.1 ∈ closure (K₀ n)) :
      fBar x = gn n ⟨x.1, hmem_Gn hxn⟩ :=
    hagree (Nat.find (hex_cl x)) n x.1 (hmem_Gn (Nat.find_spec (hex_cl x))) (hmem_Gn hxn)
  have hfBar_ext (a : A) : fBar ⟨a.1, hAA₁ a.2⟩ = f a := by
    obtain ⟨n, han⟩ := mem_iUnion.mp (hKcov.ge (mem_univ a))
    have haK₀ : a.1 ∈ K₀ n := ⟨a, han, rfl⟩
    rw [hfBar_eq ⟨a.1, hAA₁ a.2⟩ n (subset_closure haK₀)]
    exact hgn_ext n ⟨a.1, haK₀⟩
  let M : ℕ → Set A₁ := fun n ↦ {x : A₁ | x.1 ∈ closure (K₀ n)}
  have hMm : Monotone M := fun m n hmn x hx ↦ closure_mono (hK₀m hmn) hx
  have hMne (n : ℕ) : (M n).Nonempty := by
    obtain ⟨x, hx⟩ := hK₀ne n
    exact ⟨⟨x, hAA₁ (hK₀A n hx)⟩, subset_closure hx⟩
  have hMc (n : ℕ) : IsClosed (M n) := isClosed_closure.preimage continuous_subtype_val
  have hMcov : (⋃ n, M n) = Set.univ := by
    refine eq_univ_of_forall fun x ↦ ?_
    obtain ⟨n, hxn⟩ := hex_cl x
    exact mem_iUnion.mpr ⟨n, hxn⟩
  have hMcont (n : ℕ) : Continuous ((M n).domRestrict fBar) := by
    let incl : M n → Gn n := fun z ↦ ⟨z.1.1, hmem_Gn z.2⟩
    have hincl : Continuous incl :=
      Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _
    have heq : (M n).domRestrict fBar = gn n ∘ incl := by
      ext z
      exact hfBar_eq z.1 n z.2
    rw [heq]
    exact (hgn_cont n).comp hincl
  exact ⟨A₁, G, F, hAA₁, fBar, hG_gδ, hF_fs, rfl, ⟨M, hMm, hMne, hMc, hMcov, hMcont⟩, hfBar_ext⟩

end JayneRogers

/-! ### Algebraic and lattice closure of the first Borel class -/

section FirstBorelAlgebra

/-- Pairing two first-Borel-class maps into second-countable spaces yields a first-Borel-class
map into the product space. -/
theorem isBaireOne_prodMk_of_secondCountable {X Y Z : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [SecondCountableTopology Y] [TopologicalSpace Z]
    [SecondCountableTopology Z] {f : X → Y} {g : X → Z}
    (hf : Descriptive.IsBaireOne f) (hg : Descriptive.IsBaireOne g) :
    Descriptive.IsBaireOne (fun x ↦ (f x, g x)) := by
  obtain ⟨BY, hBYc, -, hBYb⟩ := TopologicalSpace.exists_countable_basis Y
  obtain ⟨BZ, hBZc, -, hBZb⟩ := TopologicalSpace.exists_countable_basis Z
  have hprod_basis := hBYb.prod hBZb
  intro W hW
  let S : Set (Set Y × Set Z) := {p ∈ BY ×ˢ BZ | p.1 ×ˢ p.2 ⊆ W}
  have hSc : S.Countable := (hBYc.prod hBZc).mono fun _ hp ↦ hp.1
  have hWeq : W = ⋃ p ∈ S, p.1 ×ˢ p.2 := by
    refine Subset.antisymm (fun y hy ↦ ?_) (iUnion₂_subset fun p hp ↦ hp.2)
    obtain ⟨R, hRmem, hyR, hRW⟩ := hprod_basis.exists_subset_of_mem_open hy hW
    obtain ⟨U, hUB, V, hVB, rfl⟩ := mem_image2.mp hRmem
    exact mem_iUnion₂.mpr ⟨(U, V), ⟨⟨hUB, hVB⟩, hRW⟩, hyR⟩
  rw [hWeq, preimage_iUnion₂]
  exact PaperLib.Descriptive.IsBoldfaceSigma0.biUnion hSc fun p hp ↦ by
    change Descriptive.IsBoldfaceSigma0 2 (f ⁻¹' p.1 ∩ g ⁻¹' p.2)
    exact (hf p.1 (hBYb.isOpen hp.1.1)).inter (hg p.2 (hBZb.isOpen hp.1.2))

/-- Pointwise sum of two real-valued first-Borel-class maps is of the first Borel class. -/
theorem isBaireOne_add {X : Type*} [TopologicalSpace X] {f g : X → ℝ}
    (hf : Descriptive.IsBaireOne f) (hg : Descriptive.IsBaireOne g) :
    Descriptive.IsBaireOne (f + g) :=
  continuous_add.comp_isBaireOne (isBaireOne_prodMk_of_secondCountable hf hg)

/-- Pointwise negation of a real-valued first-Borel-class map is of the first Borel class. -/
theorem isBaireOne_neg {X : Type*} [TopologicalSpace X] {f : X → ℝ}
    (hf : Descriptive.IsBaireOne f) : Descriptive.IsBaireOne (-f) :=
  continuous_neg.comp_isBaireOne hf

/-- Pointwise difference of two real-valued first-Borel-class maps is of the first Borel class. -/
theorem isBaireOne_sub {X : Type*} [TopologicalSpace X] {f g : X → ℝ}
    (hf : Descriptive.IsBaireOne f) (hg : Descriptive.IsBaireOne g) :
    Descriptive.IsBaireOne (f - g) :=
  continuous_sub.comp_isBaireOne (isBaireOne_prodMk_of_secondCountable hf hg)

/-- Scalar multiple of a real-valued first-Borel-class map by `c : ℝ` is of the first Borel
class. -/
theorem isBaireOne_smul {X : Type*} [TopologicalSpace X] (c : ℝ) {f : X → ℝ}
    (hf : Descriptive.IsBaireOne f) : Descriptive.IsBaireOne (c • f) :=
  (continuous_const_smul c).comp_isBaireOne hf

/-- Pointwise product of two real-valued first-Borel-class maps is of the first Borel class. -/
theorem isBaireOne_mul {X : Type*} [TopologicalSpace X] {f g : X → ℝ}
    (hf : Descriptive.IsBaireOne f) (hg : Descriptive.IsBaireOne g) :
    Descriptive.IsBaireOne (f * g) :=
  continuous_mul.comp_isBaireOne (isBaireOne_prodMk_of_secondCountable hf hg)

/-- Pointwise absolute value of a real-valued first-Borel-class map is of the first Borel class. -/
theorem isBaireOne_abs {X : Type*} [TopologicalSpace X] {f : X → ℝ}
    (hf : Descriptive.IsBaireOne f) : Descriptive.IsBaireOne |f| :=
  continuous_abs.comp_isBaireOne hf

/-- Pointwise supremum of two real-valued first-Borel-class maps is of the first Borel class. -/
theorem isBaireOne_sup {X : Type*} [TopologicalSpace X] {f g : X → ℝ}
    (hf : Descriptive.IsBaireOne f) (hg : Descriptive.IsBaireOne g) :
    Descriptive.IsBaireOne (f ⊔ g) :=
  continuous_sup.comp_isBaireOne (isBaireOne_prodMk_of_secondCountable hf hg)

/-- Pointwise infimum of two real-valued first-Borel-class maps is of the first Borel class. -/
theorem isBaireOne_inf {X : Type*} [TopologicalSpace X] {f g : X → ℝ}
    (hf : Descriptive.IsBaireOne f) (hg : Descriptive.IsBaireOne g) :
    Descriptive.IsBaireOne (f ⊓ g) :=
  continuous_inf.comp_isBaireOne (isBaireOne_prodMk_of_secondCountable hf hg)

end FirstBorelAlgebra

/-! ### Linear lattices and bounded supremum-normed subspaces -/

section SubmodulesAndLattices

/-- The `ℝ`-submodule $\mathfrak{fcBor}(X, \mathbb{R})$ of real-valued functions of the first
Borel class on a topological space `X`. -/
def firstBorelSubmodule (X : Type*) [TopologicalSpace X] : Submodule ℝ (X → ℝ) where
  carrier := {f : X → ℝ | Descriptive.IsBaireOne f}
  zero_mem' := Descriptive.isBaireOne_const 0
  add_mem' hf hg := isBaireOne_add hf hg
  smul_mem' c _ hf := isBaireOne_smul c hf

/-- Membership in `firstBorelSubmodule X` is equivalent to `Descriptive.IsBaireOne`. -/
@[simp, grind =]
theorem mem_firstBorelSubmodule_iff {X : Type*} [TopologicalSpace X] {f : X → ℝ} :
    f ∈ firstBorelSubmodule X ↔ Descriptive.IsBaireOne f :=
  Iff.rfl

/-- The sublattice $\mathfrak{fcBor}(X, \mathbb{R})$ of `X → ℝ` consisting of functions of the
first Borel class. -/
def firstBorelSublattice (X : Type*) [TopologicalSpace X] : Sublattice (X → ℝ) where
  carrier := {f : X → ℝ | Descriptive.IsBaireOne f}
  supClosed' _ hf _ hg := isBaireOne_sup hf hg
  infClosed' _ hf _ hg := isBaireOne_inf hf hg

/-- Membership in `firstBorelSublattice X` is equivalent to `Descriptive.IsBaireOne`. -/
@[simp, grind =]
theorem mem_firstBorelSublattice_iff {X : Type*} [TopologicalSpace X] {f : X → ℝ} :
    f ∈ firstBorelSublattice X ↔ Descriptive.IsBaireOne f :=
  Iff.rfl

/-- The constant function `1` in `firstBorelSubmodule X`. -/
instance instOneFirstBorelSubmodule {X : Type*} [TopologicalSpace X] :
    One (firstBorelSubmodule X) where
  one := ⟨1, Descriptive.isBaireOne_const 1⟩

/-- Coercion of `1 : firstBorelSubmodule X` to `X → ℝ` is `1`. -/
@[simp]
theorem coe_one_firstBorelSubmodule {X : Type*} [TopologicalSpace X] :
    ((1 : firstBorelSubmodule X) : X → ℝ) = 1 :=
  rfl

/-- Pointwise binary supremum on `firstBorelSubmodule X`. -/
instance instMaxFirstBorelSubmodule {X : Type*} [TopologicalSpace X] :
    Max (firstBorelSubmodule X) where
  max f g := ⟨f.1 ⊔ g.1, isBaireOne_sup f.2 g.2⟩

/-- Pointwise binary infimum on `firstBorelSubmodule X`. -/
instance instMinFirstBorelSubmodule {X : Type*} [TopologicalSpace X] :
    Min (firstBorelSubmodule X) where
  min f g := ⟨f.1 ⊓ g.1, isBaireOne_inf f.2 g.2⟩

/-- Coercion of `f ⊔ g` in `firstBorelSubmodule X` is the pointwise supremum in `X → ℝ`. -/
@[simp]
theorem coe_sup_firstBorelSubmodule {X : Type*} [TopologicalSpace X]
    (f g : firstBorelSubmodule X) :
    ((f ⊔ g : firstBorelSubmodule X) : X → ℝ) = (f : X → ℝ) ⊔ (g : X → ℝ) :=
  rfl

/-- Coercion of `f ⊓ g` in `firstBorelSubmodule X` is the pointwise infimum in `X → ℝ`. -/
@[simp]
theorem coe_inf_firstBorelSubmodule {X : Type*} [TopologicalSpace X]
    (f g : firstBorelSubmodule X) :
    ((f ⊓ g : firstBorelSubmodule X) : X → ℝ) = (f : X → ℝ) ⊓ (g : X → ℝ) :=
  rfl

/-- Distributive lattice structure on `firstBorelSubmodule X`, making $\mathfrak{fcBor}(X,
\mathbb{R})$ a linear lattice (Riesz space) together with its ordered `ℝ`-module structure. -/
instance instDistribLatticeFirstBorelSubmodule {X : Type*} [TopologicalSpace X] :
    DistribLattice (firstBorelSubmodule X) :=
  Subtype.coe_injective.distribLattice _ .rfl .rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Monotonicity of nonnegative scalar multiplication on `firstBorelSubmodule X`. -/
instance instPosSMulMonoFirstBorelSubmodule {X : Type*} [TopologicalSpace X] :
    PosSMulMono ℝ (firstBorelSubmodule X) :=
  PosSMulMono.lift ((↑) : firstBorelSubmodule X → X → ℝ) Iff.rfl (fun _ _ ↦ rfl)

/-- The lattice absolute value `|f| = f ⊔ (-f)` in `firstBorelSubmodule X` agrees upon coercion
with the pointwise absolute value in `X → ℝ`. -/
@[simp]
theorem firstBorelSubmodule_abs_eq {X : Type*} [TopologicalSpace X]
    (f : firstBorelSubmodule X) :
    ((|f| : firstBorelSubmodule X) : X → ℝ) = |((f : firstBorelSubmodule X) : X → ℝ)| :=
  rfl

/-- The `ℝ`-submodule $\mathscr{B}_1(X, \mathbb{R})$ of real-valued Baire-one functions on a
topological space `X`. -/
def baireClassOneSubmodule (X : Type*) [TopologicalSpace X] : Submodule ℝ (X → ℝ) where
  carrier := {f : X → ℝ | IsBaireClassOne f}
  zero_mem' := isBaireClassOne_const
  add_mem' hf hg := hf.add hg
  smul_mem' c _ hf := (isBaireClassOne_const (y := c)).smul hf

/-- Membership in `baireClassOneSubmodule X` is equivalent to `IsBaireClassOne`. -/
@[simp, grind =]
theorem mem_baireClassOneSubmodule_iff {X : Type*} [TopologicalSpace X] {f : X → ℝ} :
    f ∈ baireClassOneSubmodule X ↔ IsBaireClassOne f :=
  Iff.rfl

/-- The constant function `1` in `baireClassOneSubmodule X`. -/
instance instOneBaireClassOneSubmodule {X : Type*} [TopologicalSpace X] :
    One (baireClassOneSubmodule X) where
  one := ⟨1, isBaireClassOne_const (y := (1 : ℝ))⟩

/-- Coercion of `1 : baireClassOneSubmodule X` to `X → ℝ` is `1`. -/
@[simp]
theorem coe_one_baireClassOneSubmodule {X : Type*} [TopologicalSpace X] :
    ((1 : baireClassOneSubmodule X) : X → ℝ) = 1 :=
  rfl

/-- Pointwise binary supremum on `baireClassOneSubmodule X`. -/
instance instMaxBaireClassOneSubmodule {X : Type*} [TopologicalSpace X] :
    Max (baireClassOneSubmodule X) where
  max f g := ⟨f.1 ⊔ g.1, f.2.sup g.2⟩

/-- Pointwise binary infimum on `baireClassOneSubmodule X`. -/
instance instMinBaireClassOneSubmodule {X : Type*} [TopologicalSpace X] :
    Min (baireClassOneSubmodule X) where
  min f g := ⟨f.1 ⊓ g.1, f.2.inf g.2⟩

/-- Coercion of `f ⊔ g` in `baireClassOneSubmodule X` is the pointwise supremum in `X → ℝ`. -/
@[simp]
theorem coe_sup_baireClassOneSubmodule {X : Type*} [TopologicalSpace X]
    (f g : baireClassOneSubmodule X) :
    ((f ⊔ g : baireClassOneSubmodule X) : X → ℝ) = (f : X → ℝ) ⊔ (g : X → ℝ) :=
  rfl

/-- Coercion of `f ⊓ g` in `baireClassOneSubmodule X` is the pointwise infimum in `X → ℝ`. -/
@[simp]
theorem coe_inf_baireClassOneSubmodule {X : Type*} [TopologicalSpace X]
    (f g : baireClassOneSubmodule X) :
    ((f ⊓ g : baireClassOneSubmodule X) : X → ℝ) = (f : X → ℝ) ⊓ (g : X → ℝ) :=
  rfl

/-- Distributive lattice structure on `baireClassOneSubmodule X`, making $\mathscr{B}_1(X,
\mathbb{R})$ a linear lattice (Riesz space) together with its ordered `ℝ`-module structure. -/
instance instDistribLatticeBaireClassOneSubmodule {X : Type*} [TopologicalSpace X] :
    DistribLattice (baireClassOneSubmodule X) :=
  Subtype.coe_injective.distribLattice _ .rfl .rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Monotonicity of nonnegative scalar multiplication on `baireClassOneSubmodule X`. -/
instance instPosSMulMonoBaireClassOneSubmodule {X : Type*} [TopologicalSpace X] :
    PosSMulMono ℝ (baireClassOneSubmodule X) :=
  PosSMulMono.lift ((↑) : baireClassOneSubmodule X → X → ℝ) Iff.rfl (fun _ _ ↦ rfl)

/-- The lattice absolute value `|f| = f ⊔ (-f)` in `baireClassOneSubmodule X` agrees upon coercion
with the pointwise absolute value in `X → ℝ`. -/
@[simp]
theorem baireClassOneSubmodule_abs_eq {X : Type*} [TopologicalSpace X]
    (f : baireClassOneSubmodule X) :
    ((|f| : baireClassOneSubmodule X) : X → ℝ) = |((f : baireClassOneSubmodule X) : X → ℝ)| :=
  rfl

/-- The normed `ℝ`-submodule $\mathfrak{fcBor}^b(X, \mathbb{R})$ of bounded real-valued functions
of the first Borel class inside `lp (fun _ : X ↦ ℝ) ∞`, equipped with the supremum norm. -/
def boundedFirstBorelSubmodule (X : Type*) [TopologicalSpace X] :
    Submodule ℝ (lp (fun _ : X ↦ ℝ) ∞) where
  carrier := {f : lp (fun _ : X ↦ ℝ) ∞ | Descriptive.IsBaireOne (f : X → ℝ)}
  zero_mem' := Descriptive.isBaireOne_const 0
  add_mem' hf hg := isBaireOne_add hf hg
  smul_mem' c _ hf := isBaireOne_smul c hf

/-- Membership in `boundedFirstBorelSubmodule X` is equivalent to `Descriptive.IsBaireOne` of the
underlying function `X → ℝ`. -/
@[simp, grind =]
theorem mem_boundedFirstBorelSubmodule_iff {X : Type*} [TopologicalSpace X]
    {f : lp (fun _ : X ↦ ℝ) ∞} :
    f ∈ boundedFirstBorelSubmodule X ↔ Descriptive.IsBaireOne (f : X → ℝ) :=
  Iff.rfl

/-- Canonical linear inclusion of `boundedFirstBorelSubmodule X` into `firstBorelSubmodule X`. -/
def boundedFirstBorelInclusion (X : Type*) [TopologicalSpace X] :
    boundedFirstBorelSubmodule X →ₗ[ℝ] firstBorelSubmodule X where
  toFun f := ⟨(f.1 : X → ℝ), f.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Coercing `boundedFirstBorelInclusion X f` to `X → ℝ` recovers the underlying function
`(f.1 : X → ℝ)`. -/
@[simp]
theorem coe_boundedFirstBorelInclusion {X : Type*} [TopologicalSpace X]
    (f : boundedFirstBorelSubmodule X) :
    ((boundedFirstBorelInclusion X f : firstBorelSubmodule X) : X → ℝ) = (f.1 : X → ℝ) :=
  rfl

/-- The canonical inclusion `boundedFirstBorelInclusion X` is injective. -/
theorem boundedFirstBorelInclusion_injective (X : Type*) [TopologicalSpace X] :
    Injective (boundedFirstBorelInclusion X) := fun _ _ hfg ↦
  Subtype.ext (lp.ext (congrArg ((↑) : firstBorelSubmodule X → X → ℝ) hfg))

/-- The norm on `boundedFirstBorelSubmodule X` is the supremum norm `⨆ x : X, |f x|`. -/
theorem norm_boundedFirstBorelSubmodule_eq_ciSup {X : Type*} [TopologicalSpace X]
    (f : boundedFirstBorelSubmodule X) :
    ‖f‖ = ⨆ x : X, |(f.1 : X → ℝ) x| := by
  change ‖f.1‖ = _
  rw [lp.norm_eq_ciSup]
  simp_rw [Real.norm_eq_abs]

/-- The normed `ℝ`-submodule $\mathscr{B}_1^b(X, \mathbb{R})$ of bounded real-valued Baire-one
functions inside `lp (fun _ : X ↦ ℝ) ∞`, equipped with the supremum norm. -/
def boundedBaireOneSubmodule (X : Type*) [TopologicalSpace X] :
    Submodule ℝ (lp (fun _ : X ↦ ℝ) ∞) where
  carrier := {f : lp (fun _ : X ↦ ℝ) ∞ | IsBaireClassOne (f : X → ℝ)}
  zero_mem' := isBaireClassOne_const (y := (0 : ℝ))
  add_mem' hf hg := hf.add hg
  smul_mem' c _ hf := (isBaireClassOne_const (y := c)).smul hf

/-- Membership in `boundedBaireOneSubmodule X` is equivalent to `IsBaireClassOne` of the
underlying function `X → ℝ`. -/
@[simp, grind =]
theorem mem_boundedBaireOneSubmodule_iff {X : Type*} [TopologicalSpace X]
    {f : lp (fun _ : X ↦ ℝ) ∞} :
    f ∈ boundedBaireOneSubmodule X ↔ IsBaireClassOne (f : X → ℝ) :=
  Iff.rfl

/-- Canonical linear inclusion of `boundedBaireOneSubmodule X` into `baireClassOneSubmodule X`. -/
def boundedBaireOneInclusion (X : Type*) [TopologicalSpace X] :
    boundedBaireOneSubmodule X →ₗ[ℝ] baireClassOneSubmodule X where
  toFun f := ⟨(f.1 : X → ℝ), f.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Coercing `boundedBaireOneInclusion X f` to `X → ℝ` recovers the underlying function
`(f.1 : X → ℝ)`. -/
@[simp]
theorem coe_boundedBaireOneInclusion {X : Type*} [TopologicalSpace X]
    (f : boundedBaireOneSubmodule X) :
    ((boundedBaireOneInclusion X f : baireClassOneSubmodule X) : X → ℝ) = (f.1 : X → ℝ) :=
  rfl

/-- The canonical inclusion `boundedBaireOneInclusion X` is injective. -/
theorem boundedBaireOneInclusion_injective (X : Type*) [TopologicalSpace X] :
    Injective (boundedBaireOneInclusion X) := fun _ _ hfg ↦
  Subtype.ext (lp.ext (congrArg ((↑) : baireClassOneSubmodule X → X → ℝ) hfg))

/-- The norm on `boundedBaireOneSubmodule X` is the supremum norm `⨆ x : X, |f x|`. -/
theorem norm_boundedBaireOneSubmodule_eq_ciSup {X : Type*} [TopologicalSpace X]
    (f : boundedBaireOneSubmodule X) :
    ‖f‖ = ⨆ x : X, |(f.1 : X → ℝ) x| := by
  change ‖f.1‖ = _
  rw [lp.norm_eq_ciSup]
  simp_rw [Real.norm_eq_abs]

end SubmodulesAndLattices

end Papers.arxiv_2312_03765
