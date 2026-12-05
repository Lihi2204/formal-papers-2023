module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arpan Kanrar, Wolfgang Rump, "Involutive
   Yang-Baxter groups never act as Frobenius groups", arXiv:2312.06691,
   https://arxiv.org/abs/2312.06691. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.DirectSum.Basic
public import Mathlib.Algebra.Module.Torsion.Basic
public import Papers.arxiv_2312_06691.DihedralModels
public import Papers.arxiv_2312_06691.EnvelopingBrace

import Mathlib.Algebra.DirectSum.Module
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# Functoriality and Primary Decomposition of Braces

This module formalizes irretractability, multipermutation solutions, Proposition 1 (`\label{p1}`),
Example 1, the Corollary of Proposition 1, and the primary decomposition Eq. (12) from Section 2 of
Arpan Kanrar and Wolfgang Rump, *Involutive Yang-Baxter groups never act as Frobenius groups*
(`arXiv:2312.06691v1`, `main.tex` lines 315–411).

## Main declarations

- `Papers.«arxiv-2312.06691».IsIrretractable`, `Papers.«arxiv-2312.06691».iteratedRet`,
  `Papers.«arxiv-2312.06691».IsMultipermutation`: irretractability and multipermutation property
  for cycle sets.
- `Papers.«arxiv-2312.06691».envelopingBraceMap`,
  `Papers.«arxiv-2312.06691».envelopingBraceMap_unique`,
  `Papers.«arxiv-2312.06691».not_exists_structuralBraceMap_example1Incl`,
  `Papers.«arxiv-2312.06691».structuralBraceMap`,
  `Papers.«arxiv-2312.06691».structuralBraceMap_unique`,
  `Papers.«arxiv-2312.06691».structuralBraceMap_surjective`: Proposition 1 (`\label{p1}`),
  Example 1 (non-functoriality of $A(X)$ on non-surjective morphisms), and the Corollary of
  Proposition 1 for surjective morphisms.
- `Papers.«arxiv-2312.06691».primaryComponent`,
  `Papers.«arxiv-2312.06691».isInternal_primaryComponent`,
  `Papers.«arxiv-2312.06691».isCompl_torsionBy_of_coprime`,
  `Papers.«arxiv-2312.06691».natCard_torsionBy_of_coprime`: Eq. (12) primary decomposition
  $A = \bigoplus_{p \in \pi(A)} A_p$ and coprime Hall torsion decompositions into right ideals.

## Source correspondence

- Section 2 (`main.tex` lines 315–320): `IsIrretractable`, `isIrretractable_iff_injective_sigma`,
  `iteratedRet`, `IsMultipermutation`.
- Proposition 1 (`main.tex` lines 322–363, `\label{p1}`): `envelopingBraceMap`,
  `envelopingBraceMap_ofX`, `envelopingBraceMap_unique`, `envelopingBraceMap_id`,
  `envelopingBraceMap_comp`.
- Example 1 (`main.tex` lines 369–376): `Example1Y`, `Example1Z`, `example1Incl`,
  `isIrretractable_example1Y`, `not_isIrretractable_example1Z`,
  `injective_retractionMap_comp_example1Incl`, `not_exists_structuralBraceMap_example1Incl`.
- Corollary of Proposition 1 (`main.tex` lines 381–404): `envelopingBraceMap_surjective`,
  `envelopingBraceMap_mem_socle`, `structuralBraceMap`, `structuralBraceMap_retractionMap`,
  `structuralBraceMap_unique`, `structuralBraceMap_surjective`.
- Eq. (12) (`main.tex` lines 406–411): `isRightIdealAddSubgroup_torsionBy`, `primaryComponent`,
  `isRightIdealAddSubgroup_primaryComponent`, `isInternal_primaryComponent`,
  `isCompl_torsionBy_of_coprime`, `natCard_torsionBy_of_coprime`.
-/

@[expose] public section

namespace Papers.arxiv_2312_06691

/-! ### 1. Irretractability and Multipermutation Solutions -/

section RetractionProperties

/-- A non-degenerate cycle set $X$ is **irretractable** if its retraction map
$\sigma : X \to A(X)$ (`retractionMap`) is injective (`main.tex` lines 315–317). -/
def IsIrretractable (X : Type*) [YangBaxter.CycleSet X]
    [YangBaxter.CycleSet.IsNondegenerate X] : Prop :=
  Function.Injective (retractionMap (X := X))

/-- Definitional equality for `IsIrretractable`. -/
lemma isIrretractable_def (X : Type*) [YangBaxter.CycleSet X]
    [YangBaxter.CycleSet.IsNondegenerate X] :
    IsIrretractable X = Function.Injective (retractionMap (X := X)) := rfl

/-- A non-degenerate cycle set $X$ is irretractable if and only if $x \mapsto \sigma_x$ is
injective on $X$. -/
theorem isIrretractable_iff_injective_sigma (X : Type*) [YangBaxter.CycleSet X]
    [YangBaxter.CycleSet.IsNondegenerate X] :
    IsIrretractable X ↔ Function.Injective (YangBaxter.CycleSet.sigma : X → Equiv.Perm X) := by
  refine ⟨fun h x y hxy ↦ h ((retractionMap_eq_iff x y).mpr hxy),
    fun h x y hxy ↦ h ((retractionMap_eq_iff x y).mp hxy)⟩

universe u

/-- Auxiliary bundled carrier and instances for iterated retractions $\mathrm{Ret}^n(X)$. -/
def iteratedRetBundle : ℕ → (X : Type u) → [YangBaxter.CycleSet X] →
    [YangBaxter.CycleSet.IsNondegenerate X] → [Finite X] →
    Σ Y : Type u,
      Σ' hcs : YangBaxter.CycleSet Y,
        (@YangBaxter.CycleSet.IsNondegenerate Y hcs) ∧ Finite Y
  | 0, X, hcs, hnd, hfin => ⟨X, hcs, ⟨hnd, hfin⟩⟩
  | n + 1, X, _, _, _ => by
      let prev := iteratedRetBundle n X
      let Y := prev.1
      let _ := prev.2.1
      let _ := prev.2.2.1
      let _ := prev.2.2.2
      exact ⟨YangBaxter.CycleSet.Ret Y, YangBaxter.CycleSet.instCycleSetRet,
        ⟨YangBaxter.CycleSet.instIsNondegenerateRet, YangBaxter.CycleSet.instFiniteRet⟩⟩

/-- Iterated retraction $\mathrm{Ret}^n(X)$ of a finite non-degenerate cycle set $X$ (`main.tex`
lines 317–320). -/
def iteratedRet (n : ℕ) (X : Type u) [YangBaxter.CycleSet X]
    [YangBaxter.CycleSet.IsNondegenerate X] [Finite X] : Type u :=
  (iteratedRetBundle n X).1

/-- Cycle set structure on `iteratedRet n X`. -/
instance instCycleSetIteratedRet (n : ℕ) (X : Type u) [YangBaxter.CycleSet X]
    [YangBaxter.CycleSet.IsNondegenerate X] [Finite X] :
    YangBaxter.CycleSet (iteratedRet n X) :=
  (iteratedRetBundle n X).2.1

/-- Non-degeneracy of `iteratedRet n X`. -/
instance instIsNondegenerateIteratedRet (n : ℕ) (X : Type u) [YangBaxter.CycleSet X]
    [YangBaxter.CycleSet.IsNondegenerate X] [Finite X] :
    @YangBaxter.CycleSet.IsNondegenerate (iteratedRet n X) (instCycleSetIteratedRet n X) :=
  (iteratedRetBundle n X).2.2.1

/-- Finiteness of `iteratedRet n X`. -/
instance instFiniteIteratedRet (n : ℕ) (X : Type u) [YangBaxter.CycleSet X]
    [YangBaxter.CycleSet.IsNondegenerate X] [Finite X] :
    Finite (iteratedRet n X) :=
  (iteratedRetBundle n X).2.2.2

/-- A finite non-degenerate cycle set $X$ is a **multipermutation** cycle set if some iterated
retraction $\mathrm{Ret}^n(X)$ has cardinality at most $1$ (`main.tex` lines 318–320). -/
def IsMultipermutation (X : Type*) [YangBaxter.CycleSet X]
    [YangBaxter.CycleSet.IsNondegenerate X] [Finite X] : Prop :=
  ∃ n : ℕ, Subsingleton (iteratedRet n X)

/-- Definitional equality for `IsMultipermutation`. -/
lemma isMultipermutation_def (X : Type*) [YangBaxter.CycleSet X]
    [YangBaxter.CycleSet.IsNondegenerate X] [Finite X] :
    IsMultipermutation X = ∃ n : ℕ, Subsingleton (iteratedRet n X) := rfl

end RetractionProperties

/-! ### 2. Proposition 1: Functoriality of the Enveloping Brace $A_X$ -/

section Proposition1

/-- Proposition 1 (`\label{p1}`, `main.tex` lines 322–363): any morphism $f : X \to Y$ of
non-degenerate cycle sets extends uniquely to a brace morphism $A_f : A_X \to A_Y$ satisfying
$A_f \circ \iota_X = \iota_Y \circ f$. -/
noncomputable def envelopingBraceMap {X Y : Type*} [YangBaxter.CycleSet X]
    [YangBaxter.CycleSet.IsNondegenerate X] [YangBaxter.CycleSet Y]
    [YangBaxter.CycleSet.IsNondegenerate Y] (f : YangBaxter.CycleSetHom X Y) :
    LeftBraceHom (EnvelopingBrace X) (EnvelopingBrace Y) :=
  liftBraceHom (ofXHom.comp f)

/-- Evaluation of `envelopingBraceMap f` on generators `EnvelopingBrace.ofX x`. -/
@[simp, grind =] theorem envelopingBraceMap_ofX {X Y : Type*} [YangBaxter.CycleSet X]
    [YangBaxter.CycleSet.IsNondegenerate X] [YangBaxter.CycleSet Y]
    [YangBaxter.CycleSet.IsNondegenerate Y] (f : YangBaxter.CycleSetHom X Y) (x : X) :
    envelopingBraceMap f (EnvelopingBrace.ofX x) = EnvelopingBrace.ofX (f x) :=
  liftBraceHom_ofX (ofXHom.comp f) x

/-- Uniqueness in Proposition 1 (`\label{p1}`): any `LeftBraceHom` $g : A_X \to A_Y$ agreeing with
$\iota_Y \circ f$ on $X$ equals `envelopingBraceMap f`. -/
theorem envelopingBraceMap_unique {X Y : Type*} [YangBaxter.CycleSet X]
    [YangBaxter.CycleSet.IsNondegenerate X] [YangBaxter.CycleSet Y]
    [YangBaxter.CycleSet.IsNondegenerate Y] (f : YangBaxter.CycleSetHom X Y)
    (g : LeftBraceHom (EnvelopingBrace X) (EnvelopingBrace Y))
    (hg : ∀ x : X, g (EnvelopingBrace.ofX x) = EnvelopingBrace.ofX (f x)) :
    g = envelopingBraceMap f :=
  liftBraceHom_unique (ofXHom.comp f) g hg

/-- Functoriality on identity morphisms: $A_{\mathrm{id}_X} = \mathrm{id}_{A_X}$. -/
@[simp] theorem envelopingBraceMap_id (X : Type*) [YangBaxter.CycleSet X]
    [YangBaxter.CycleSet.IsNondegenerate X] :
    envelopingBraceMap (YangBaxter.CycleSetHom.id X) = LeftBraceHom.id (EnvelopingBrace X) :=
  (envelopingBraceMap_unique (YangBaxter.CycleSetHom.id X)
    (LeftBraceHom.id (EnvelopingBrace X)) fun _ ↦ rfl).symm

/-- Functoriality on compositions: $A_{g \circ f} = A_g \circ A_f$. -/
theorem envelopingBraceMap_comp {X Y Z : Type*} [YangBaxter.CycleSet X]
    [YangBaxter.CycleSet.IsNondegenerate X] [YangBaxter.CycleSet Y]
    [YangBaxter.CycleSet.IsNondegenerate Y] [YangBaxter.CycleSet Z]
    [YangBaxter.CycleSet.IsNondegenerate Z]
    (f : YangBaxter.CycleSetHom X Y) (g : YangBaxter.CycleSetHom Y Z) :
    envelopingBraceMap (g.comp f) = (envelopingBraceMap g).comp (envelopingBraceMap f) :=
  (envelopingBraceMap_unique (g.comp f) ((envelopingBraceMap g).comp (envelopingBraceMap f))
    fun x ↦ by
      simp only [LeftBraceHom.comp_apply, envelopingBraceMap_ofX,
        YangBaxter.CycleSetHom.comp_apply]).symm

end Proposition1

/-! ### 3. Example 1: Non-Functoriality of $A(X)$ on Non-Surjective Morphisms -/

section Example1

/-- Carrier $Y = X \sqcup \{0\}$ for Example 1 (`main.tex` lines 369–376), where $X$ is a
non-degenerate cycle set with $x \cdot x = x$ for all $x \in X$ (e.g. $X = \{1\}$). -/
def Example1Y (X : Type*) : Type _ := Option X

/-- Cycle set structure on `Example1Y X` ($= X \sqcup \{0\}$) where $0$ acts trivially on $Y$ and
each $x \in X$ fixes $0$ (`main.tex` lines 370–372). -/
instance instCycleSetExample1Y (X : Type*) [YangBaxter.CycleSet X] :
    YangBaxter.CycleSet (Example1Y X) where
  sigma
    | none => Equiv.refl (Option X)
    | some x =>
      { toFun := Option.map (YangBaxter.CycleSet.sigma x)
        invFun := Option.map (YangBaxter.CycleSet.sigma x).symm
        left_inv := fun o ↦ by
          cases o with
          | none => rfl
          | some y => exact congrArg some ((YangBaxter.CycleSet.sigma x).symm_apply_apply y)
        right_inv := fun o ↦ by
          cases o with
          | none => rfl
          | some y => exact congrArg some ((YangBaxter.CycleSet.sigma x).apply_symm_apply y) }
  cycle_eq a b c := by
    cases a with
    | none =>
      cases b <;> cases c <;> rfl
    | some x =>
      cases b with
      | none =>
        cases c <;> rfl
      | some y =>
        cases c with
        | none => rfl
        | some z =>
          exact congrArg some (YangBaxter.CycleSet.cycle_eq x y z)

/-- If $X$ is non-degenerate, `Example1Y X` is non-degenerate. -/
instance instIsNondegenerateExample1Y (X : Type*) [YangBaxter.CycleSet X]
    [YangBaxter.CycleSet.IsNondegenerate X] :
    YangBaxter.CycleSet.IsNondegenerate (Example1Y X) where
  bijective_sqMap := by
    have hsq : YangBaxter.CycleSet.sqMap (Example1Y X) =
        Option.map (YangBaxter.CycleSet.sqMap X) := by
      funext a
      cases a <;> rfl
    rw [hsq]
    have hbij := YangBaxter.CycleSet.IsNondegenerate.bijective_sqMap (X := X)
    refine ⟨?_, ?_⟩
    · rintro (_ | x) (_ | y) hab
      · rfl
      · cases hab
      · cases hab
      · exact congrArg some (hbij.1 (Option.some.inj hab))
    · rintro (_ | y)
      · exact ⟨none, rfl⟩
      · obtain ⟨x, rfl⟩ := hbij.2 y
        exact ⟨some x, rfl⟩

/-- Carrier $Z = \{0, x_0\} \subseteq Y = X \sqcup \{0\}$ (`Fin 2`) for Example 1 (`main.tex` lines
372–375). -/
abbrev Example1Z : Type := Fin 2

/-- Trivial cycle set structure on $Z = \{0, x_0\}$ ($a \cdot b = b$ for all $a, b \in Z$). -/
instance instCycleSetExample1Z : YangBaxter.CycleSet Example1Z where
  sigma _ := Equiv.refl (Fin 2)
  cycle_eq _ _ _ := rfl

/-- `Example1Z` is a non-degenerate cycle set. -/
instance instIsNondegenerateExample1Z : YangBaxter.CycleSet.IsNondegenerate Example1Z where
  bijective_sqMap := Function.bijective_id

/-- Inclusion morphism $f : Z \hookrightarrow Y = X \sqcup \{0\}$ sending $0 \mapsto 0$ (`none`)
and $1 \mapsto x_0$ (`some x₀`), where $x_0 \cdot x_0 = x_0$ (`main.tex` lines 369–375). -/
def example1Incl {X : Type*} [YangBaxter.CycleSet X] (x₀ : X)
    (hx₀ : YangBaxter.CycleSet.sigma x₀ x₀ = x₀) :
    YangBaxter.CycleSetHom Example1Z (Example1Y X) where
  toFun
    | 0 => none
    | 1 => some x₀
  map_sigma' a b := by
    fin_cases a <;> fin_cases b
    · rfl
    · rfl
    · rfl
    · exact congrArg some hx₀.symm

/-- When $X$ is irretractable and $\sigma(y) \neq 1_X$ for all $y \in X$, $Y = X \sqcup \{0\}$ is
irretractable (`main.tex` lines 370–373). -/
theorem isIrretractable_example1Y {X : Type*} [YangBaxter.CycleSet X]
    [YangBaxter.CycleSet.IsNondegenerate X] (hX : IsIrretractable X)
    (hne1 : ∀ y : X, YangBaxter.CycleSet.sigma y ≠ 1) :
    IsIrretractable (Example1Y X) := by
  rw [isIrretractable_iff_injective_sigma] at hX ⊢
  intro a b hab
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some y =>
      exfalso
      apply hne1 y
      ext z
      exact (Option.some.inj (Equiv.ext_iff.mp hab (some z))).symm
  | some x =>
    cases b with
    | none =>
      exfalso
      apply hne1 x
      ext z
      exact Option.some.inj (Equiv.ext_iff.mp hab (some z))
    | some y =>
      exact congrArg some (hX (by
        ext z
        exact Option.some.inj (Equiv.ext_iff.mp hab (some z))))

/-- The trivial 2-element cycle set `Example1Z` is not irretractable (its retraction map sends both
elements to $0$). -/
theorem not_isIrretractable_example1Z : ¬ IsIrretractable Example1Z := by
  intro hinj
  have heq : retractionMap (0 : Example1Z) = retractionMap (1 : Example1Z) :=
    (retractionMap_eq_iff (0 : Example1Z) 1).mpr rfl
  exact absurd (hinj heq) (by decide)

/-- The composed morphism $Z \hookrightarrow Y \xrightarrow{\sigma} A(Y)$ is injective (`main.tex`
lines 373–375). -/
theorem injective_retractionMap_comp_example1Incl {X : Type*} [YangBaxter.CycleSet X]
    [YangBaxter.CycleSet.IsNondegenerate X] (hX : IsIrretractable X)
    (hne1 : ∀ y : X, YangBaxter.CycleSet.sigma y ≠ 1)
    (x₀ : X) (hx₀ : YangBaxter.CycleSet.sigma x₀ x₀ = x₀) :
    Function.Injective (fun z : Example1Z ↦ retractionMap (example1Incl x₀ hx₀ z)) := by
  refine (isIrretractable_example1Y hX hne1).comp fun a b hab ↦ ?_
  fin_cases a <;> fin_cases b <;> simp_all [example1Incl]

/-- Example 1 (`main.tex` lines 369–376): for any irretractable cycle set $X$ with
$\sigma(y) \neq 1_X$ for all $y \in X$ and $x_0 \cdot x_0 = x_0$, the inclusion
$f : Z \hookrightarrow Y$ does **not** induce a brace morphism $g : A(Z) \to A(Y)$ satisfying
$g \circ \sigma_Z = \sigma_Y \circ f$. -/
theorem not_exists_structuralBraceMap_example1Incl {X : Type*} [YangBaxter.CycleSet X]
    [YangBaxter.CycleSet.IsNondegenerate X] (hX : IsIrretractable X)
    (hne1 : ∀ y : X, YangBaxter.CycleSet.sigma y ≠ 1)
    (x₀ : X) (hx₀ : YangBaxter.CycleSet.sigma x₀ x₀ = x₀) :
    ¬ ∃ g : LeftBraceHom (StructuralBrace Example1Z) (StructuralBrace (Example1Y X)),
      ∀ z : Example1Z, g (retractionMap z) = retractionMap (example1Incl x₀ hx₀ z) := by
  rintro ⟨g, hg⟩
  have h01_lhs : g (retractionMap (0 : Example1Z)) = g (retractionMap (1 : Example1Z)) := by
    rw [(retractionMap_eq_iff (0 : Example1Z) 1).mpr rfl]
  rw [hg 0, hg 1] at h01_lhs
  exact absurd (injective_retractionMap_comp_example1Incl hX hne1 x₀ hx₀ h01_lhs) (by decide)

end Example1

/-! ### 4. Corollary of Proposition 1: Functoriality of $A(X)$ on Surjective Morphisms -/

section CorollaryProposition1

/-- For any surjective cycle set morphism $f : X \twoheadrightarrow Y$, the induced brace morphism
$A_f : A_X \to A_Y$ is surjective (`main.tex` lines 387–389). -/
theorem envelopingBraceMap_surjective {X Y : Type*} [YangBaxter.CycleSet X]
    [YangBaxter.CycleSet.IsNondegenerate X] [YangBaxter.CycleSet Y]
    [YangBaxter.CycleSet.IsNondegenerate Y] {f : YangBaxter.CycleSetHom X Y}
    (hf : Function.Surjective f) :
    Function.Surjective (envelopingBraceMap f) := by
  intro b
  have hb : b = EnvelopingBrace.ofFinsupp b.toFinsupp := rfl
  rw [hb]
  refine b.toFinsupp.induction ?_ ?_
  · refine ⟨0, ?_⟩
    rw [map_zero]
    rfl
  · intro y n c _ _ ⟨a, ha⟩
    obtain ⟨x, rfl⟩ := hf y
    refine ⟨n • EnvelopingBrace.ofX x + a, ?_⟩
    have hsplit : EnvelopingBrace.ofFinsupp (Finsupp.single (f x) n + c) =
        n • EnvelopingBrace.ofX (f x) + EnvelopingBrace.ofFinsupp c := by
      rw [EnvelopingBrace.zsmul_ofX]
      rfl
    rw [map_add, map_zsmul, envelopingBraceMap_ofX, ha, hsplit]

/-- Key step of the Corollary of Proposition 1 (`main.tex` lines 398–403): if
$f : X \twoheadrightarrow Y$ is surjective, then
$A_f(\mathrm{Soc}(A_X)) \subseteq \mathrm{Soc}(A_Y)$. -/
theorem envelopingBraceMap_mem_socle {X Y : Type*} [YangBaxter.CycleSet X]
    [YangBaxter.CycleSet.IsNondegenerate X] [YangBaxter.CycleSet Y]
    [YangBaxter.CycleSet.IsNondegenerate Y] {f : YangBaxter.CycleSetHom X Y}
    (hf : Function.Surjective f) {a : EnvelopingBrace X}
    (ha : a ∈ LeftBrace.socle (EnvelopingBrace X)) :
    envelopingBraceMap f a ∈ LeftBrace.socle (EnvelopingBrace Y) := by
  rw [mem_socle_iff_forall_sigma]
  intro b
  have hb : b = EnvelopingBrace.ofFinsupp b.toFinsupp := rfl
  rw [hb]
  refine b.toFinsupp.induction ?_ ?_
  · change YangBaxter.CycleSet.sigma (envelopingBraceMap f a) 0 = 0
    exact sigma_zero_right _
  · intro y n c _ _ ih
    obtain ⟨x, rfl⟩ := hf y
    have hsplit : EnvelopingBrace.ofFinsupp (Finsupp.single (f x) n + c) =
        n • EnvelopingBrace.ofX (f x) + EnvelopingBrace.ofFinsupp c := by
      rw [EnvelopingBrace.zsmul_ofX]
      rfl
    rw [hsplit, sigma_add, sigma_zsmul, ih]
    have hgen : YangBaxter.CycleSet.sigma (envelopingBraceMap f a) (EnvelopingBrace.ofX (f x)) =
        EnvelopingBrace.ofX (f x) := by
      have hmap : YangBaxter.CycleSet.sigma (envelopingBraceMap f a)
          (envelopingBraceMap f (EnvelopingBrace.ofX x)) =
          envelopingBraceMap f (YangBaxter.CycleSet.sigma a (EnvelopingBrace.ofX x)) :=
        ((envelopingBraceMap f).toCycleSetHom.map_sigma a (EnvelopingBrace.ofX x)).symm
      rw [← envelopingBraceMap_ofX f x, hmap,
        (mem_socle_iff_forall_sigma.mp ha) (EnvelopingBrace.ofX x)]
    rw [hgen]

/-- Corollary of Proposition 1 (`main.tex` lines 381–404): any surjective morphism
$f : X \twoheadrightarrow Y$ of non-degenerate cycle sets induces a unique surjective brace
morphism $A(f) : A(X) \twoheadrightarrow A(Y)$ such that $A(f) \circ \sigma_X = \sigma_Y \circ f$.
-/
noncomputable def structuralBraceMap {X Y : Type*} [YangBaxter.CycleSet X]
    [YangBaxter.CycleSet.IsNondegenerate X] [YangBaxter.CycleSet Y]
    [YangBaxter.CycleSet.IsNondegenerate Y] {f : YangBaxter.CycleSetHom X Y}
    (hf : Function.Surjective f) :
    LeftBraceHom (StructuralBrace X) (StructuralBrace Y) :=
  quotientLift (LeftBrace.socle (EnvelopingBrace X))
    (structuralQuotientHom.comp (envelopingBraceMap f))
    (fun a ha ↦ by
      rw [LeftBraceHom.comp_apply, ← LeftBrace.one_eq_zero, structuralQuotientHom_eq_one_iff]
      exact envelopingBraceMap_mem_socle hf ha)

/-- Naturality of `structuralBraceMap hf` with respect to the retraction map $\sigma$:
$A(f)(\sigma_X(x)) = \sigma_Y(f(x))$. -/
@[grind =] theorem structuralBraceMap_retractionMap {X Y : Type*} [YangBaxter.CycleSet X]
    [YangBaxter.CycleSet.IsNondegenerate X] [YangBaxter.CycleSet Y]
    [YangBaxter.CycleSet.IsNondegenerate Y] {f : YangBaxter.CycleSetHom X Y}
    (hf : Function.Surjective f) (x : X) :
    structuralBraceMap hf (retractionMap x) = retractionMap (f x) := by
  change structuralQuotientHom (envelopingBraceMap f (EnvelopingBrace.ofX x)) =
    structuralQuotientHom (EnvelopingBrace.ofX (f x))
  exact congrArg structuralQuotientHom (envelopingBraceMap_ofX f x)

/-- Uniqueness of `structuralBraceMap hf` (`main.tex` lines 382–385): any brace morphism
$g : A(X) \to A(Y)$ satisfying $g(\sigma_X(x)) = \sigma_Y(f(x))$ for all $x \in X$ coincides with
`structuralBraceMap hf`. -/
theorem structuralBraceMap_unique {X Y : Type*} [YangBaxter.CycleSet X]
    [YangBaxter.CycleSet.IsNondegenerate X] [YangBaxter.CycleSet Y]
    [YangBaxter.CycleSet.IsNondegenerate Y] {f : YangBaxter.CycleSetHom X Y}
    (hf : Function.Surjective f)
    (g : LeftBraceHom (StructuralBrace X) (StructuralBrace Y))
    (hg : ∀ x : X, g (retractionMap x) = retractionMap (f x)) :
    g = structuralBraceMap hf := by
  ext z
  have hz : z ∈ AddSubgroup.closure (Set.range (retractionMap (X := X))) := by
    rw [addSubgroup_closure_range_retractionMap]
    exact AddSubgroup.mem_top z
  refine AddSubgroup.closure_induction (p := fun y _ ↦ g y = structuralBraceMap hf y)
    ?_ ?_ ?_ ?_ hz
  · rintro _ ⟨x, rfl⟩
    rw [hg x, structuralBraceMap_retractionMap]
  · rw [map_zero, map_zero]
  · intro a b _ _ iha ihb
    rw [map_add, map_add, iha, ihb]
  · intro a _ iha
    rw [map_neg, map_neg, iha]

/-- Surjectivity of `structuralBraceMap hf` (`main.tex` lines 403–404). -/
theorem structuralBraceMap_surjective {X Y : Type*} [YangBaxter.CycleSet X]
    [YangBaxter.CycleSet.IsNondegenerate X] [YangBaxter.CycleSet Y]
    [YangBaxter.CycleSet.IsNondegenerate Y] {f : YangBaxter.CycleSetHom X Y}
    (hf : Function.Surjective f) :
    Function.Surjective (structuralBraceMap hf) := by
  intro w
  obtain ⟨b, rfl⟩ := structuralQuotientHom_surjective w
  obtain ⟨a, ha⟩ := envelopingBraceMap_surjective hf b
  refine ⟨structuralQuotientHom a, ?_⟩
  change structuralQuotientHom (envelopingBraceMap f a) = structuralQuotientHom b
  rw [ha]

end CorollaryProposition1

/-! ### 5. Eq. (12): Primary Decomposition and Hall Torsion Right Ideals -/

section PrimaryDecomposition

/-- For every $m \in \mathbb{Z}$, the additive $m$-torsion subgroup
$A[m] = \{a \in A \mid m \cdot a = 0\}$ (`AddSubgroup.torsionBy A m`) of any left brace $A$ is a
Kanrar--Rump right ideal (`main.tex` lines 406–411). -/
theorem isRightIdealAddSubgroup_torsionBy (A : Type*) [LeftBrace A] (m : ℤ) :
    IsRightIdealAddSubgroup (AddSubgroup.torsionBy A m) := by
  rw [isRightIdealAddSubgroup_iff_lambda_mem]
  intro b a ha
  change m • LeftBrace.lambdaAddEquiv b a = 0
  rw [← map_zsmul]
  have h0 : m • a = 0 := ha
  rw [h0, map_zero]

/-- For a finite brace $A$ and prime $p \in \mathbb{N}$, the $p$-primary component $A_p$ of $(A, +)$
(`AddSubgroup.torsionBy A ((Nat.card A).factorization p ^ ...)`), defined via
`AddSubgroup.torsionBy A ((p : ℤ) ^ (Nat.card A).factorization p)` (`main.tex` lines 406–411). -/
noncomputable def primaryComponent (A : Type*) [LeftBrace A] (p : ℕ) : AddSubgroup A :=
  AddSubgroup.torsionBy A (((p ^ (Nat.card A).factorization p : ℕ) : ℤ))

/-- Every $p$-primary component $A_p$ of a brace $A$ is a Kanrar--Rump right ideal (`main.tex`
lines 406–408). -/
theorem isRightIdealAddSubgroup_primaryComponent (A : Type*) [LeftBrace A] (p : ℕ) :
    IsRightIdealAddSubgroup (primaryComponent A p) :=
  isRightIdealAddSubgroup_torsionBy A _

/-- Eq. (12) (`main.tex` lines 409–411): every finite brace $A$ decomposes as the internal direct
sum $A = \bigoplus_{p \in \pi(A)} A_p$ of its primary right ideals. -/
theorem isInternal_primaryComponent (A : Type*) [LeftBrace A] [Finite A] :
    DirectSum.IsInternal (fun p : (Nat.card A).primeFactors ↦ primaryComponent A p.1) := by
  let _ : Fintype A := Fintype.ofFinite A
  let q : ℕ → ℤ := fun p ↦ ((p ^ (Nat.card A).factorization p : ℕ) : ℤ)
  have hcop : ((Nat.card A).primeFactors : Set ℕ).Pairwise (Function.onFun IsCoprime q) := by
    intro p₁ hp₁ p₂ hp₂ hne
    have hp₁' : p₁.Prime := (Nat.mem_primeFactors.mp hp₁).1
    have hp₂' : p₂.Prime := (Nat.mem_primeFactors.mp hp₂).1
    exact (Nat.coprime_pow_primes _ _ hp₁' hp₂' hne).isCoprime
  have htors : Module.IsTorsionBy ℤ A (∏ p ∈ (Nat.card A).primeFactors, q p) := by
    intro a
    have hprod : (((Nat.card A).factorization.prod fun p k ↦ p ^ k : ℕ) : ℤ) =
        ∏ p ∈ (Nat.card A).primeFactors, q p := by
      simp only [q, Finsupp.prod, Nat.cast_prod]
      rfl
    rw [← hprod, Nat.prod_factorization_pow_eq_self Nat.card_pos.ne',
      natCast_zsmul, Nat.card_eq_fintype_card, card_nsmul_eq_zero]
  exact Submodule.torsionBy_isInternal (R := ℤ) (M := A) hcop htors

/-- For any finite brace $A$ with `Nat.card A = m * n` and `Nat.Coprime m n`, the $m$-torsion and
$n$-torsion right ideals $A[m]$ and $A[n]$ form an internal direct sum $A = A[m] \oplus A[n]$. -/
theorem isCompl_torsionBy_of_coprime (A : Type*) [LeftBrace A] [Finite A] {m n : ℕ}
    (hcard : Nat.card A = m * n) (hcop : Nat.Coprime m n) :
    IsCompl (AddSubgroup.torsionBy A (m : ℤ)) (AddSubgroup.torsionBy A (n : ℤ)) := by
  let _ : Fintype A := Fintype.ofFinite A
  rw [isCompl_iff, disjoint_iff, codisjoint_iff]
  refine ⟨?_, ?_⟩
  · refine (AddSubgroup.eq_bot_iff_forall _).mpr fun a ha ↦ ?_
    obtain ⟨hm, hn⟩ := AddSubgroup.mem_inf.mp ha
    have hm' : (m : ℤ) • a = 0 := hm
    have hn' : (n : ℤ) • a = 0 := hn
    have hbez : ((Nat.gcd m n : ℕ) : ℤ) • a = 0 := by
      rw [Nat.gcd_eq_gcd_ab m n, add_smul, mul_comm (m : ℤ), mul_comm (n : ℤ),
        mul_smul, mul_smul, hm', hn', smul_zero, smul_zero, add_zero]
    rw [hcop.gcd_eq_one, Nat.cast_one, one_zsmul] at hbez
    exact hbez
  · refine eq_top_iff.mpr fun a _ ↦ ?_
    have h1 : (1 : ℤ) = (m : ℤ) * Nat.gcdA m n + (n : ℤ) * Nat.gcdB m n := by
      have hg : ((Nat.gcd m n : ℕ) : ℤ) = 1 := by rw [hcop.gcd_eq_one, Nat.cast_one]
      exact hg ▸ Nat.gcd_eq_gcd_ab m n
    have hsplit : a = (Nat.gcdB m n * (n : ℤ)) • a + (Nat.gcdA m n * (m : ℤ)) • a := by
      calc a = (1 : ℤ) • a := (one_zsmul a).symm
        _ = ((m : ℤ) * Nat.gcdA m n + (n : ℤ) * Nat.gcdB m n) • a := by rw [← h1]
        _ = ((m : ℤ) * Nat.gcdA m n) • a + ((n : ℤ) * Nat.gcdB m n) • a := add_smul _ _ a
        _ = (Nat.gcdB m n * (n : ℤ)) • a + (Nat.gcdA m n * (m : ℤ)) • a := by
          rw [mul_comm (m : ℤ), mul_comm (n : ℤ), add_comm]
    have hmem_m : (Nat.gcdB m n * (n : ℤ)) • a ∈ AddSubgroup.torsionBy A (m : ℤ) := by
      change (m : ℤ) • ((Nat.gcdB m n * (n : ℤ)) • a) = 0
      rw [← mul_smul,
        show (m : ℤ) * (Nat.gcdB m n * (n : ℤ)) = Nat.gcdB m n * ((m * n : ℕ) : ℤ) by
          push_cast; ring,
        ← hcard, mul_smul, natCast_zsmul, Nat.card_eq_fintype_card, card_nsmul_eq_zero, smul_zero]
    have hmem_n : (Nat.gcdA m n * (m : ℤ)) • a ∈ AddSubgroup.torsionBy A (n : ℤ) := by
      change (n : ℤ) • ((Nat.gcdA m n * (m : ℤ)) • a) = 0
      rw [← mul_smul,
        show (n : ℤ) * (Nat.gcdA m n * (m : ℤ)) = Nat.gcdA m n * ((m * n : ℕ) : ℤ) by
          push_cast; ring,
        ← hcard, mul_smul, natCast_zsmul, Nat.card_eq_fintype_card, card_nsmul_eq_zero, smul_zero]
    rw [hsplit]
    exact AddSubgroup.add_mem_sup hmem_m hmem_n

/-- For any finite brace $A$ with `Nat.card A = m * n` and `Nat.Coprime m n`, the complementary
torsion right ideals have cardinalities `Nat.card A[m] = m` and `Nat.card A[n] = n`. -/
theorem natCard_torsionBy_of_coprime (A : Type*) [LeftBrace A] [Finite A] {m n : ℕ}
    (hcard : Nat.card A = m * n) (hcop : Nat.Coprime m n) :
    Nat.card (AddSubgroup.torsionBy A (m : ℤ)) = m ∧
      Nat.card (AddSubgroup.torsionBy A (n : ℤ)) = n := by
  classical
  let _ : Fintype A := Fintype.ofFinite A
  let _ : Fintype (AddSubgroup.torsionBy A (m : ℤ)) := Subtype.fintype _
  let _ : Fintype (AddSubgroup.torsionBy A (n : ℤ)) := Subtype.fintype _
  have hc := isCompl_torsionBy_of_coprime A hcard hcop
  have hbij : Function.Bijective (fun p : (AddSubgroup.torsionBy A (m : ℤ)) ×
      (AddSubgroup.torsionBy A (n : ℤ)) ↦ p.1.1 + p.2.1) := by
    refine ⟨?_, ?_⟩
    · rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
      have hdiff : a₁.1 - a₂.1 = b₂.1 - b₁.1 :=
        sub_eq_sub_iff_add_eq_add.mpr (h.trans (add_comm _ _))
      have h0 : a₁.1 - a₂.1 = 0 := by
        rw [← AddSubgroup.mem_bot, ← hc.inf_eq_bot]
        exact AddSubgroup.mem_inf.mpr
          ⟨(AddSubgroup.torsionBy A (m : ℤ)).sub_mem a₁.2 a₂.2,
           hdiff ▸ (AddSubgroup.torsionBy A (n : ℤ)).sub_mem b₂.2 b₁.2⟩
      exact Prod.ext (Subtype.ext (sub_eq_zero.mp h0))
        (Subtype.ext (sub_eq_zero.mp (hdiff.symm.trans h0)).symm)
    · intro x
      obtain ⟨a, ha, b, hb, hab⟩ :=
        AddSubgroup.mem_sup.mp (hc.sup_eq_top ▸ AddSubgroup.mem_top x)
      exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), hab⟩
  have hmul : Nat.card (AddSubgroup.torsionBy A (m : ℤ)) *
      Nat.card (AddSubgroup.torsionBy A (n : ℤ)) = m * n := by
    rw [← Nat.card_prod, Nat.card_congr (Equiv.ofBijective _ hbij), hcard]
  have hcop_I : Nat.Coprime (Nat.card (AddSubgroup.torsionBy A (m : ℤ))) n := by
    refine Nat.coprime_of_dvd fun p hp hpI hpn ↦ ?_
    have _ : Fact p.Prime := ⟨hp⟩
    rw [Nat.card_eq_fintype_card] at hpI
    obtain ⟨y, hy⟩ := exists_prime_addOrderOf_dvd_card p hpI
    have hmy : m • y = 0 := AddSubgroup.torsionBy.nsmul y
    have hpdvd_m : p ∣ m := hy ▸ addOrderOf_dvd_of_nsmul_eq_zero hmy
    exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpdvd_m hpn)
  have hcop_J : Nat.Coprime (Nat.card (AddSubgroup.torsionBy A (n : ℤ))) m := by
    refine Nat.coprime_of_dvd fun p hp hpJ hpm ↦ ?_
    have _ : Fact p.Prime := ⟨hp⟩
    rw [Nat.card_eq_fintype_card] at hpJ
    obtain ⟨y, hy⟩ := exists_prime_addOrderOf_dvd_card p hpJ
    have hny : n • y = 0 := AddSubgroup.torsionBy.nsmul y
    have hpdvd_n : p ∣ n := hy ▸ addOrderOf_dvd_of_nsmul_eq_zero hny
    exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpm hpdvd_n)
  have hdvd_m : Nat.card (AddSubgroup.torsionBy A (m : ℤ)) ∣ m :=
    hcop_I.dvd_of_dvd_mul_right ⟨_, hmul.symm⟩
  have hmul' : Nat.card (AddSubgroup.torsionBy A (n : ℤ)) *
      Nat.card (AddSubgroup.torsionBy A (m : ℤ)) = n * m := by
    calc Nat.card (AddSubgroup.torsionBy A (n : ℤ)) *
          Nat.card (AddSubgroup.torsionBy A (m : ℤ))
        = Nat.card (AddSubgroup.torsionBy A (m : ℤ)) *
          Nat.card (AddSubgroup.torsionBy A (n : ℤ)) := mul_comm _ _
      _ = m * n := hmul
      _ = n * m := mul_comm m n
  have hdvd_n : Nat.card (AddSubgroup.torsionBy A (n : ℤ)) ∣ n :=
    hcop_J.dvd_of_dvd_mul_right ⟨_, hmul'.symm⟩
  have hm_pos : 0 < m := by
    by_contra hm0
    have h0 : m = 0 := by omega
    rw [h0, zero_mul] at hcard
    exact Nat.card_pos.ne' hcard
  have hn_pos : 0 < n := by
    by_contra hn0
    have h0 : n = 0 := by omega
    rw [h0, mul_zero] at hcard
    exact Nat.card_pos.ne' hcard
  have hle_m : Nat.card (AddSubgroup.torsionBy A (m : ℤ)) ≤ m := Nat.le_of_dvd hm_pos hdvd_m
  have hle_n : Nat.card (AddSubgroup.torsionBy A (n : ℤ)) ≤ n := Nat.le_of_dvd hn_pos hdvd_n
  refine ⟨?_, ?_⟩ <;> nlinarith [Nat.card_pos (α := AddSubgroup.torsionBy A (m : ℤ)),
    Nat.card_pos (α := AddSubgroup.torsionBy A (n : ℤ))]

end PrimaryDecomposition

end Papers.arxiv_2312_06691
