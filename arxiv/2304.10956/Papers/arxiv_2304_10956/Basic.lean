module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Lingyuan Ye, "Ultraposet, Distributive Lattice,
and Coherent Locale", arXiv:2304.10956 (v1), https://arxiv.org/abs/2304.10956v1. Original paper
copyright (c) 2023 Lingyuan Ye, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2304_10956/README.md. -/

public import Mathlib.CategoryTheory.Category.Basic
public import Mathlib.CategoryTheory.Functor.FullyFaithful
public import Mathlib.Order.Hom.Basic
public import Papers.arxiv_2304_10956.Appendix

/-!
# Ultraposets, Ultrafunctors, Ultrasets, and Fundamental Examples

This module formalizes the core definitions and foundational examples of ultraposets from
Section 2 of Lingyuan Ye, *Ultraposet, Distributive Lattice, and Coherent Locale*
(`arXiv:2304.10956v1`).

## Main declarations

- `Ultraposet`, `Ultraposet.ultraprodMap`, `Ultraposet.ultraprod_map_le`,
  `Ultraposet.le_ultraprod_const`: typeclass equipping a poset $P$ with monotone ultraproducts
  satisfying unity, lax associativity, and locality, together with pointwise pairing and lax
  pushforward/ultrapower inequalities.
- `IsLeftUltrafunctor`, `IsRightUltrafunctor`, `IsUltrafunctor`,
  `LeftUltrafunctor`, `RightUltrafunctor`, `Ultrafunctor`,
  `UltraposetIso`: unbundled predicates and bundled morphisms for left, right, and strict
  ultrafunctors, with pointwise order and isomorphism constructors.
- `UltLPos`, `UltRPos`, `UltPos`, `ultPosToUltLPos`,
  `ultPosToUltRPos`: `Pos`-enriched categories of ultraposets and wide faithful forgetful
  functors.
- `IsUltraset`, `UltSet`, `UltSet.toUltPos`, `UltSet.toUltLPos`,
  `UltSet.toUltRPos`: discrete ultraposets (ultrasets), strictness of lax associativity and
  arbitrary precomposition, collapse of left/right ultrafunctors to ultrafunctors, and full
  embeddings into `UltPos`, `UltLPos`, and `UltRPos`.
- `BetaUltraset`, `Ultraposet.evalLeftUltrafunctor`: ultraset structure on $\beta S$
  and the evaluation left ultrafunctor $\langle f, - \rangle : \beta S \to P$.

## Source correspondence

- `ultrposet.tex` (`arXiv:2304.10956v1`):
  - Section 2 (`\label{sec:basic}`, lines 114–146):
    `Ultraposet`, `Ultraposet.ultraprodMap`, `Ultraposet.ultraprodMap_comp_right`,
    `Ultraposet.ultraprodMap_pure`, `Ultraposet.ultraprodMap_kleisliPairMap_le`,
    `Ultraposet.ultraprodMap_map_of_injective`, `Ultraposet.ultraprod_map_le`,
    `Ultraposet.ultraprodMap_map_le`.
  - Section 2 (`\label{def:ultrafunc}`, lines 149–158):
    `IsLeftUltrafunctor`, `IsRightUltrafunctor`, `IsUltrafunctor`,
    `LeftUltrafunctor`, `RightUltrafunctor`, `Ultrafunctor`, `UltLPos`,
    `UltRPos`, `UltPos`, `ultPosToUltLPos`, `ultPosToUltRPos`.
  - Section 2 (lines 165–175): `IsUltraset`, `UltSet`, `BetaUltraset`,
    `Ultraposet.evalLeftUltrafunctor`.
  - Section 2 (`\label{lem:compord}`, lines 179–194): `CompactOrdUltra`,
    `CompactHausUltra`.
  - Section 2 (lines 202–227): `CanonicalUltra`, `TwoPoset.instUltraposet`,
    `TwoPoset.ultraprod_eq_top_iff`, `TwoPoset.ultraprod_eq_bot_iff`,
    `TwoPoset.ultraprod_eq_canonical`, `TwoPoset.ultraprod_eq_extend`.
  - Section 3 (lines 377–378): `Ultraposet.le_ultraprod_const`.

## Formalization Notes

None.
-/

@[expose] public section

open CategoryTheory

namespace Papers.arxiv_2304_10956

universe u

/-! ### 1. Ultraposets (`Ultraposet`) and Pointwise Pairing -/

/-- An ultraposet structure on a poset `P : Type u` consists of a monotone ultraproduct operation
`ultraprod : (S → P) → Ultrafilter S → P` for every index type `S : Type u`, satisfying unity on
principal ultrafilters, lax associativity with respect to Kleisli pairing, and locality along
injective maps. -/
class Ultraposet (P : Type u) [PartialOrder P] where
  /-- Ultraproduct $\langle f, \mu \rangle$ of a family $f : S \to P$ along $\mu \in \beta S$. -/
  ultraprod : ∀ {S : Type u}, (S → P) → Ultrafilter S → P
  /-- Monotonicity of `ultraprod` in the family argument $f : S \to P$. -/
  ultraprod_mono : ∀ {S : Type u} {f g : S → P}, f ≤ g → ∀ μ : Ultrafilter S,
    ultraprod f μ ≤ ultraprod g μ
  /-- Unity: the ultraproduct along a principal ultrafilter `pure s` equals `f s`. -/
  ultraprod_pure : ∀ {S : Type u} (f : S → P) (s : S), ultraprod f (pure s) = f s
  /-- Lax associativity: $\langle f, \langle \mu, \nu \rangle \rangle \le
  \langle t \mapsto \langle f, \mu_t \rangle, \nu \rangle$. -/
  ultraprod_kleisliPair_le : ∀ {S T : Type u} (f : S → P) (μ : T → Ultrafilter S)
    (ν : Ultrafilter T),
    ultraprod f (kleisliPair μ ν) ≤ ultraprod (fun t ↦ ultraprod f (μ t)) ν
  /-- Locality: pushforward along an injective map $i : W \hookrightarrow S$ agrees with
  precomposition $f \circ i$. -/
  ultraprod_map_of_injective : ∀ {W S : Type u} (f : S → P) {i : W → S}, Function.Injective i →
    ∀ ν : Ultrafilter W, ultraprod f (ν.map i) = ultraprod (f ∘ i) ν

namespace Ultraposet
section Basic
variable {P : Type u} [PartialOrder P] [Ultraposet P]

/-- Pointwise extension $\langle f, \mu \rangle : T \to P$ of ultraproduct pairing for
$f : S \to P$ and $\mu : T \to \beta S$, sending $t \mapsto \langle f, \mu_t \rangle$. -/
def ultraprodMap {S T : Type u} (f : S → P) (μ : T → Ultrafilter S) : T → P :=
  fun t ↦ ultraprod f (μ t)
/-- Definitional unfolding of `Ultraposet.ultraprodMap`. -/
theorem ultraprodMap_def {S T : Type u} (f : S → P) (μ : T → Ultrafilter S) :
    ultraprodMap f μ = fun t ↦ ultraprod f (μ t) := rfl
@[simp, grind =] theorem ultraprodMap_apply {S T : Type u} (f : S → P) (μ : T → Ultrafilter S)
    (t : T) : ultraprodMap f μ t = ultraprod f (μ t) := rfl
/-- Pointwise monotonicity of `ultraprodMap` in the family $f : S \to P$. -/
theorem ultraprodMap_mono {S T : Type u} {f g : S → P} (h : f ≤ g) (μ : T → Ultrafilter S) :
    ultraprodMap f μ ≤ ultraprodMap g μ := fun t ↦ ultraprod_mono h (μ t)
/-- Naturality $\langle f, \mu \rangle \circ i = \langle f, \mu \circ i \rangle$ in the second
argument of `ultraprodMap`. -/
theorem ultraprodMap_comp_right {S T W : Type u} (f : S → P) (μ : T → Ultrafilter S)
    (i : W → T) : ultraprodMap f μ ∘ i = ultraprodMap f (μ ∘ i) := rfl
@[simp, grind =] theorem ultraprodMap_pure {S : Type u} (f : S → P) :
    ultraprodMap f (pure : S → Ultrafilter S) = f := funext fun s ↦ ultraprod_pure f s
/-- Pointwise lax associativity
$\langle f, \langle \mu, \nu \rangle \rangle \le \langle \langle f, \mu \rangle, \nu \rangle$. -/
theorem ultraprodMap_kleisliPairMap_le {S T R : Type u} (f : S → P) (μ : T → Ultrafilter S)
    (ν : R → Ultrafilter T) :
    ultraprodMap f (kleisliPairMap μ ν) ≤ ultraprodMap (ultraprodMap f μ) ν :=
  fun r ↦ ultraprod_kleisliPair_le f μ (ν r)

/-- Locality chain for `ultraprodMap` along an injective map $i : W \hookrightarrow S$:
$\langle f, i_* \circ \nu \rangle = \langle f, \langle \delta \circ i, \nu \rangle \rangle =
\langle \langle f, \delta \circ i \rangle, \nu \rangle = \langle f \circ i, \nu \rangle$. -/
theorem ultraprodMap_map_of_injective {W S R : Type u} (f : S → P) {i : W → S}
    (hi : Function.Injective i) (ν : R → Ultrafilter W) :
    ultraprodMap f (fun r ↦ (ν r).map i) =
        ultraprodMap f (kleisliPairMap (pure ∘ i) ν) ∧
      ultraprodMap f (kleisliPairMap (pure ∘ i) ν) =
        ultraprodMap (ultraprodMap f (pure ∘ i)) ν ∧
      ultraprodMap (ultraprodMap f (pure ∘ i)) ν = ultraprodMap (f ∘ i) ν := by
  have hfi : ultraprodMap f (pure ∘ i) = f ∘ i := funext fun w ↦ ultraprod_pure f (i w)
  refine ⟨funext fun r ↦ by simp, funext fun r ↦ ?_, funext fun r ↦ ?_⟩
  · simp [hfi, ultraprod_map_of_injective f hi (ν r)]
  · simp [hfi]
/-- Direct equality $\langle f, i_* \circ \nu \rangle = \langle f \circ i, \nu \rangle$ for
`ultraprodMap` along an injective map $i : W \hookrightarrow S$. -/
theorem ultraprodMap_map_eq_of_injective {W S R : Type u} (f : S → P) {i : W → S}
    (hi : Function.Injective i) (ν : R → Ultrafilter W) :
    ultraprodMap f (fun r ↦ (ν r).map i) = ultraprodMap (f ∘ i) ν :=
  funext fun r ↦ ultraprod_map_of_injective f hi (ν r)

/-- Lax precomposition inequality $\langle f, g_* \mu \rangle \le \langle f \circ g, \mu \rangle$
for an arbitrary map $g : W \to S$. -/
theorem ultraprod_map_le {W S : Type u} (f : S → P) (g : W → S) (μ : Ultrafilter W) :
    ultraprod f (μ.map g) ≤ ultraprod (f ∘ g) μ := by
  rw [← kleisliPair_pure_comp g μ]
  refine (ultraprod_kleisliPair_le f (pure ∘ g) μ).trans_eq ?_
  congr 1; exact funext fun w ↦ ultraprod_pure f (g w)
/-- Pointwise lax precomposition inequality
$\langle f, g_* \circ \mu \rangle \le \langle f \circ g, \mu \rangle$ for an arbitrary map
$g : W \to S$. -/
theorem ultraprodMap_map_le {W S R : Type u} (f : S → P) (g : W → S) (μ : R → Ultrafilter W) :
    ultraprodMap f (fun r ↦ (μ r).map g) ≤ ultraprodMap (f ∘ g) μ :=
  fun r ↦ ultraprod_map_le f g (μ r)
/-- For any element $p \in P$, index type $S$, and ultrafilter $\mu \in \beta S$, $p$ lies below
its constant ultrapower $p^\mu = \langle s \mapsto p, \mu \rangle$. -/
theorem le_ultraprod_const {S : Type u} (p : P) (μ : Ultrafilter S) :
    p ≤ ultraprod (Function.const S p) μ := by
  have hmap : μ.map (Function.const S p) = pure p := by
    ext A
    simp only [Ultrafilter.mem_map, Ultrafilter.mem_pure]
    by_cases hp : p ∈ A
    · have hpre : Function.const S p ⁻¹' A = Set.univ := by ext s; simp [hp]
      rw [hpre]; exact iff_of_true (Filter.univ_mem : Set.univ ∈ (μ : Filter S)) hp
    · have hpre : Function.const S p ⁻¹' A = ∅ := by ext s; simp [hp]
      rw [hpre]; exact iff_of_false Ultrafilter.empty_notMem hp
  calc
    p = ultraprod id (pure p) := (ultraprod_pure id p).symm
    _ = ultraprod id (μ.map (Function.const S p)) := by rw [hmap]
    _ ≤ ultraprod (id ∘ Function.const S p) μ := ultraprod_map_le id (Function.const S p) μ
    _ = ultraprod (Function.const S p) μ := rfl
end Basic
end Ultraposet

/-! ### 2. Left, Right, and Strict Ultrafunctors (`UltLPos`, `UltRPos`, `UltPos`) -/

section UltrafunctorPredicates
variable {P Q : Type u} [PartialOrder P] [Ultraposet P] [PartialOrder Q] [Ultraposet Q]

/-- A function $\varphi : P \to Q$ between ultraposets is a left ultrafunctor if it is monotone
and satisfies $\varphi \langle f, \mu \rangle \le \langle \varphi \circ f, \mu \rangle$ for all
families $f : S \to P$ and ultrafilters $\mu \in \beta S$. -/
def IsLeftUltrafunctor (φ : P → Q) : Prop :=
  Monotone φ ∧ ∀ {S : Type u} (f : S → P) (μ : Ultrafilter S),
    φ (Ultraposet.ultraprod f μ) ≤ Ultraposet.ultraprod (φ ∘ f) μ
/-- Definitional unfolding of `IsLeftUltrafunctor`. -/
theorem isLeftUltrafunctor_def (φ : P → Q) :
    IsLeftUltrafunctor φ =
      (Monotone φ ∧ ∀ {S : Type u} (f : S → P) (μ : Ultrafilter S),
        φ (Ultraposet.ultraprod f μ) ≤ Ultraposet.ultraprod (φ ∘ f) μ) := rfl
@[simp, grind =] theorem isLeftUltrafunctor_iff {φ : P → Q} :
    IsLeftUltrafunctor φ ↔
      Monotone φ ∧ ∀ {S : Type u} (f : S → P) (μ : Ultrafilter S),
        φ (Ultraposet.ultraprod f μ) ≤ Ultraposet.ultraprod (φ ∘ f) μ := Iff.rfl
/-- Pointwise `ultraprodMap` formulation of `IsLeftUltrafunctor`. -/
theorem isLeftUltrafunctor_iff_ultraprodMap {φ : P → Q} :
    IsLeftUltrafunctor φ ↔
      Monotone φ ∧ ∀ {S T : Type u} (f : S → P) (μ : T → Ultrafilter S),
        φ ∘ Ultraposet.ultraprodMap f μ ≤ Ultraposet.ultraprodMap (φ ∘ f) μ :=
  ⟨fun ⟨hm, hl⟩ ↦ ⟨hm, fun f μ t ↦ hl f (μ t)⟩,
    fun ⟨hm, hl⟩ ↦ ⟨hm, fun f μ ↦ hl f (fun _ : PUnit ↦ μ) PUnit.unit⟩⟩

/-- A function $\varphi : P \to Q$ between ultraposets is a right ultrafunctor if it is monotone
and satisfies $\langle \varphi \circ f, \mu \rangle \le \varphi \langle f, \mu \rangle$ for all
families $f : S \to P$ and ultrafilters $\mu \in \beta S$. -/
def IsRightUltrafunctor (φ : P → Q) : Prop :=
  Monotone φ ∧ ∀ {S : Type u} (f : S → P) (μ : Ultrafilter S),
    Ultraposet.ultraprod (φ ∘ f) μ ≤ φ (Ultraposet.ultraprod f μ)
/-- Definitional unfolding of `IsRightUltrafunctor`. -/
theorem isRightUltrafunctor_def (φ : P → Q) :
    IsRightUltrafunctor φ =
      (Monotone φ ∧ ∀ {S : Type u} (f : S → P) (μ : Ultrafilter S),
        Ultraposet.ultraprod (φ ∘ f) μ ≤ φ (Ultraposet.ultraprod f μ)) := rfl
@[simp, grind =] theorem isRightUltrafunctor_iff {φ : P → Q} :
    IsRightUltrafunctor φ ↔
      Monotone φ ∧ ∀ {S : Type u} (f : S → P) (μ : Ultrafilter S),
        Ultraposet.ultraprod (φ ∘ f) μ ≤ φ (Ultraposet.ultraprod f μ) := Iff.rfl
/-- Pointwise `ultraprodMap` formulation of `IsRightUltrafunctor`. -/
theorem isRightUltrafunctor_iff_ultraprodMap {φ : P → Q} :
    IsRightUltrafunctor φ ↔
      Monotone φ ∧ ∀ {S T : Type u} (f : S → P) (μ : T → Ultrafilter S),
        Ultraposet.ultraprodMap (φ ∘ f) μ ≤ φ ∘ Ultraposet.ultraprodMap f μ :=
  ⟨fun ⟨hm, hr⟩ ↦ ⟨hm, fun f μ t ↦ hr f (μ t)⟩,
    fun ⟨hm, hr⟩ ↦ ⟨hm, fun f μ ↦ hr f (fun _ : PUnit ↦ μ) PUnit.unit⟩⟩

/-- A function $\varphi : P \to Q$ between ultraposets is a (strict) ultrafunctor if it is
monotone and strictly preserves ultraproducts:
$\varphi \langle f, \mu \rangle = \langle \varphi \circ f, \mu \rangle$. -/
def IsUltrafunctor (φ : P → Q) : Prop :=
  Monotone φ ∧ ∀ {S : Type u} (f : S → P) (μ : Ultrafilter S),
    φ (Ultraposet.ultraprod f μ) = Ultraposet.ultraprod (φ ∘ f) μ
/-- Definitional unfolding of `IsUltrafunctor`. -/
theorem isUltrafunctor_def (φ : P → Q) :
    IsUltrafunctor φ =
      (Monotone φ ∧ ∀ {S : Type u} (f : S → P) (μ : Ultrafilter S),
        φ (Ultraposet.ultraprod f μ) = Ultraposet.ultraprod (φ ∘ f) μ) := rfl
@[simp, grind =] theorem isUltrafunctor_iff {φ : P → Q} :
    IsUltrafunctor φ ↔
      Monotone φ ∧ ∀ {S : Type u} (f : S → P) (μ : Ultrafilter S),
        φ (Ultraposet.ultraprod f μ) = Ultraposet.ultraprod (φ ∘ f) μ := Iff.rfl
/-- Pointwise `ultraprodMap` formulation of `IsUltrafunctor`. -/
theorem isUltrafunctor_iff_ultraprodMap {φ : P → Q} :
    IsUltrafunctor φ ↔
      Monotone φ ∧ ∀ {S T : Type u} (f : S → P) (μ : T → Ultrafilter S),
        φ ∘ Ultraposet.ultraprodMap f μ = Ultraposet.ultraprodMap (φ ∘ f) μ :=
  ⟨fun ⟨hm, hu⟩ ↦ ⟨hm, fun f μ ↦ funext fun t ↦ hu f (μ t)⟩,
    fun ⟨hm, hu⟩ ↦ ⟨hm, fun f μ ↦ congrArg (fun k ↦ k PUnit.unit) (hu f (fun _ : PUnit ↦ μ))⟩⟩
/-- A map between ultraposets is an ultrafunctor if and only if it is both a left ultrafunctor and
a right ultrafunctor. -/
theorem isUltrafunctor_iff_left_and_right {φ : P → Q} :
    IsUltrafunctor φ ↔ IsLeftUltrafunctor φ ∧ IsRightUltrafunctor φ :=
  ⟨fun ⟨hm, h⟩ ↦ ⟨⟨hm, fun f μ ↦ (h f μ).le⟩, ⟨hm, fun f μ ↦ (h f μ).ge⟩⟩,
    fun ⟨⟨hm, hl⟩, ⟨_, hr⟩⟩ ↦ ⟨hm, fun f μ ↦ le_antisymm (hl f μ) (hr f μ)⟩⟩
end UltrafunctorPredicates

/-- Bundled left ultrafunctor between ultraposets $P$ and $Q$: a monotone map satisfying
$\varphi \langle f, \mu \rangle \le \langle \varphi \circ f, \mu \rangle$. -/
structure LeftUltrafunctor (P Q : Type u) [PartialOrder P] [Ultraposet P]
    [PartialOrder Q] [Ultraposet Q] extends P →o Q where
  /-- Left lax preservation of ultraproducts. -/
  map_ultraprod_le' : ∀ {S : Type u} (f : S → P) (μ : Ultrafilter S),
    toOrderHom (Ultraposet.ultraprod f μ) ≤ Ultraposet.ultraprod (toOrderHom ∘ f) μ
/-- Bundled right ultrafunctor between ultraposets $P$ and $Q$: a monotone map satisfying
$\langle \varphi \circ f, \mu \rangle \le \varphi \langle f, \mu \rangle$. -/
structure RightUltrafunctor (P Q : Type u) [PartialOrder P] [Ultraposet P]
    [PartialOrder Q] [Ultraposet Q] extends P →o Q where
  /-- Right lax preservation of ultraproducts. -/
  le_map_ultraprod' : ∀ {S : Type u} (f : S → P) (μ : Ultrafilter S),
    Ultraposet.ultraprod (toOrderHom ∘ f) μ ≤ toOrderHom (Ultraposet.ultraprod f μ)
/-- Bundled strict ultrafunctor between ultraposets $P$ and $Q$: a monotone map strictly
preserving ultraproducts, $\varphi \langle f, \mu \rangle = \langle \varphi \circ f, \mu \rangle$.
-/
structure Ultrafunctor (P Q : Type u) [PartialOrder P] [Ultraposet P]
    [PartialOrder Q] [Ultraposet Q] extends P →o Q where
  /-- Strict preservation of ultraproducts. -/
  map_ultraprod' : ∀ {S : Type u} (f : S → P) (μ : Ultrafilter S),
    toOrderHom (Ultraposet.ultraprod f μ) = Ultraposet.ultraprod (toOrderHom ∘ f) μ

namespace LeftUltrafunctor
section API
variable {P Q R : Type u} [PartialOrder P] [Ultraposet P] [PartialOrder Q] [Ultraposet Q]
  [PartialOrder R] [Ultraposet R]
/-- Function-like coercion for `LeftUltrafunctor`. -/
instance instFunLike : FunLike (LeftUltrafunctor P Q) P Q where
  coe φ := φ.toOrderHom
  coe_injective φ ψ h := by cases φ; cases ψ; congr; exact DFunLike.coe_injective h
/-- `LeftUltrafunctor` is an `OrderHomClass`. -/
instance instOrderHomClass : OrderHomClass (LeftUltrafunctor P Q) P Q where
  map_rel φ _ _ h := φ.toOrderHom.monotone h
/-- Pointwise extensionality for `LeftUltrafunctor`. -/
@[ext] theorem ext {φ ψ : LeftUltrafunctor P Q} (h : ∀ p : P, φ p = ψ p) : φ = ψ :=
  DFunLike.ext φ ψ h
@[simp, grind =] theorem coe_toOrderHom (φ : LeftUltrafunctor P Q) : ⇑φ.toOrderHom = ⇑φ := rfl
@[simp, grind =] theorem coe_mk (f : P →o Q)
    (hf : ∀ {S : Type u} (g : S → P) (μ : Ultrafilter S),
      f (Ultraposet.ultraprod g μ) ≤ Ultraposet.ultraprod (f ∘ g) μ) :
    ⇑(mk f hf) = ⇑f := rfl
/-- Monotonicity of a bundled `LeftUltrafunctor`. -/
theorem monotone (φ : LeftUltrafunctor P Q) : Monotone φ := φ.toOrderHom.monotone
/-- Lax preservation $\varphi \langle f, \mu \rangle \le \langle \varphi \circ f, \mu \rangle$ for
a bundled `LeftUltrafunctor`. -/
theorem map_ultraprod_le (φ : LeftUltrafunctor P Q) {S : Type u} (f : S → P) (μ : Ultrafilter S) :
    φ (Ultraposet.ultraprod f μ) ≤ Ultraposet.ultraprod (φ ∘ f) μ := φ.map_ultraprod_le' f μ
/-- Pointwise lax preservation
$\varphi \circ \langle f, \mu \rangle \le \langle \varphi \circ f, \mu \rangle$ for a bundled
`LeftUltrafunctor`. -/
theorem map_ultraprodMap_le (φ : LeftUltrafunctor P Q) {S T : Type u} (f : S → P)
    (μ : T → Ultrafilter S) :
    φ ∘ Ultraposet.ultraprodMap f μ ≤ Ultraposet.ultraprodMap (φ ∘ f) μ :=
  fun t ↦ φ.map_ultraprod_le f (μ t)
/-- Every `φ : LeftUltrafunctor P Q` satisfies `IsLeftUltrafunctor ⇑φ`. -/
theorem isLeftUltrafunctor (φ : LeftUltrafunctor P Q) : IsLeftUltrafunctor (φ : P → Q) :=
  ⟨φ.monotone, fun f μ ↦ φ.map_ultraprod_le f μ⟩
/-- Construct a `LeftUltrafunctor` from a function satisfying `IsLeftUltrafunctor`. -/
def ofIsLeftUltrafunctor (φ : P → Q) (hφ : IsLeftUltrafunctor φ) : LeftUltrafunctor P Q :=
  ⟨⟨φ, hφ.1⟩, fun f μ ↦ hφ.2 f μ⟩
@[simp, grind =] theorem coe_ofIsLeftUltrafunctor (φ : P → Q) (hφ : IsLeftUltrafunctor φ) :
    ⇑(ofIsLeftUltrafunctor φ hφ) = φ := rfl
variable (P) in
/-- Identity left ultrafunctor on an ultraposet `P`. -/
protected def id : LeftUltrafunctor P P := ⟨OrderHom.id, fun _ _ ↦ le_rfl⟩
/-- Default inhabitant of `LeftUltrafunctor P P`. -/
instance instInhabited : Inhabited (LeftUltrafunctor P P) := ⟨LeftUltrafunctor.id P⟩
@[simp, grind =] theorem coe_id : ⇑(LeftUltrafunctor.id P) = id := rfl
@[simp, grind =] theorem id_apply (p : P) : LeftUltrafunctor.id P p = p := rfl
/-- Composition of two `LeftUltrafunctor` morphisms. -/
def comp (ψ : LeftUltrafunctor Q R) (φ : LeftUltrafunctor P Q) : LeftUltrafunctor P R where
  toOrderHom := ψ.toOrderHom.comp φ.toOrderHom
  map_ultraprod_le' f μ :=
    (ψ.monotone (φ.map_ultraprod_le f μ)).trans (ψ.map_ultraprod_le (φ ∘ f) μ)
/-- Definitional unfolding of `LeftUltrafunctor.comp`. -/
theorem comp_def (ψ : LeftUltrafunctor Q R) (φ : LeftUltrafunctor P Q) :
    ψ.comp φ =
      ⟨ψ.toOrderHom.comp φ.toOrderHom, fun f μ ↦
        (ψ.monotone (φ.map_ultraprod_le f μ)).trans (ψ.map_ultraprod_le (φ ∘ f) μ)⟩ := rfl
@[simp, grind =] theorem coe_comp (ψ : LeftUltrafunctor Q R) (φ : LeftUltrafunctor P Q) :
    ⇑(ψ.comp φ) = ψ ∘ φ := rfl
@[simp, grind =] theorem comp_apply (ψ : LeftUltrafunctor Q R) (φ : LeftUltrafunctor P Q)
    (p : P) : (ψ.comp φ) p = ψ (φ p) := rfl
@[simp] theorem comp_id (φ : LeftUltrafunctor P Q) : φ.comp (LeftUltrafunctor.id P) = φ := rfl
@[simp] theorem id_comp (φ : LeftUltrafunctor P Q) : (LeftUltrafunctor.id Q).comp φ = φ := rfl
@[simp] theorem comp_assoc {S : Type u} [PartialOrder S] [Ultraposet S]
    (χ : LeftUltrafunctor R S) (ψ : LeftUltrafunctor Q R) (φ : LeftUltrafunctor P Q) :
    (χ.comp ψ).comp φ = χ.comp (ψ.comp φ) := rfl
/-- Pointwise partial order on `LeftUltrafunctor P Q`. -/
instance instPartialOrder : PartialOrder (LeftUltrafunctor P Q) :=
  PartialOrder.lift (⇑) DFunLike.coe_injective
@[simp, grind =] theorem coe_le_coe {φ ψ : LeftUltrafunctor P Q} : (φ : P → Q) ≤ ψ ↔ φ ≤ ψ :=
  Iff.rfl
@[simp, grind =] theorem coe_lt_coe {φ ψ : LeftUltrafunctor P Q} : (φ : P → Q) < ψ ↔ φ < ψ :=
  Iff.rfl
/-- Pointwise characterization of `≤` on `LeftUltrafunctor P Q`. -/
theorem le_def {φ ψ : LeftUltrafunctor P Q} : φ ≤ ψ ↔ ∀ p : P, φ p ≤ ψ p := Iff.rfl
end API
end LeftUltrafunctor

namespace RightUltrafunctor
section API
variable {P Q R : Type u} [PartialOrder P] [Ultraposet P] [PartialOrder Q] [Ultraposet Q]
  [PartialOrder R] [Ultraposet R]
/-- Function-like coercion for `RightUltrafunctor`. -/
instance instFunLike : FunLike (RightUltrafunctor P Q) P Q where
  coe φ := φ.toOrderHom
  coe_injective φ ψ h := by cases φ; cases ψ; congr; exact DFunLike.coe_injective h
/-- `RightUltrafunctor` is an `OrderHomClass`. -/
instance instOrderHomClass : OrderHomClass (RightUltrafunctor P Q) P Q where
  map_rel φ _ _ h := φ.toOrderHom.monotone h
/-- Pointwise extensionality for `RightUltrafunctor`. -/
@[ext] theorem ext {φ ψ : RightUltrafunctor P Q} (h : ∀ p : P, φ p = ψ p) : φ = ψ :=
  DFunLike.ext φ ψ h
@[simp, grind =] theorem coe_toOrderHom (φ : RightUltrafunctor P Q) : ⇑φ.toOrderHom = ⇑φ := rfl
@[simp, grind =] theorem coe_mk (f : P →o Q)
    (hf : ∀ {S : Type u} (g : S → P) (μ : Ultrafilter S),
      Ultraposet.ultraprod (f ∘ g) μ ≤ f (Ultraposet.ultraprod g μ)) :
    ⇑(mk f hf) = ⇑f := rfl
/-- Monotonicity of a bundled `RightUltrafunctor`. -/
theorem monotone (φ : RightUltrafunctor P Q) : Monotone φ := φ.toOrderHom.monotone
/-- Lax preservation $\langle \varphi \circ f, \mu \rangle \le \varphi \langle f, \mu \rangle$ for
a bundled `RightUltrafunctor`. -/
theorem le_map_ultraprod (φ : RightUltrafunctor P Q) {S : Type u} (f : S → P) (μ : Ultrafilter S) :
    Ultraposet.ultraprod (φ ∘ f) μ ≤ φ (Ultraposet.ultraprod f μ) := φ.le_map_ultraprod' f μ
/-- Pointwise lax preservation
$\langle \varphi \circ f, \mu \rangle \le \varphi \circ \langle f, \mu \rangle$ for a bundled
`RightUltrafunctor`. -/
theorem le_map_ultraprodMap (φ : RightUltrafunctor P Q) {S T : Type u} (f : S → P)
    (μ : T → Ultrafilter S) :
    Ultraposet.ultraprodMap (φ ∘ f) μ ≤ φ ∘ Ultraposet.ultraprodMap f μ :=
  fun t ↦ φ.le_map_ultraprod f (μ t)
/-- Every `φ : RightUltrafunctor P Q` satisfies `IsRightUltrafunctor ⇑φ`. -/
theorem isRightUltrafunctor (φ : RightUltrafunctor P Q) : IsRightUltrafunctor (φ : P → Q) :=
  ⟨φ.monotone, fun f μ ↦ φ.le_map_ultraprod f μ⟩
/-- Construct a `RightUltrafunctor` from a function satisfying `IsRightUltrafunctor`. -/
def ofIsRightUltrafunctor (φ : P → Q) (hφ : IsRightUltrafunctor φ) : RightUltrafunctor P Q :=
  ⟨⟨φ, hφ.1⟩, fun f μ ↦ hφ.2 f μ⟩
@[simp, grind =] theorem coe_ofIsRightUltrafunctor (φ : P → Q) (hφ : IsRightUltrafunctor φ) :
    ⇑(ofIsRightUltrafunctor φ hφ) = φ := rfl
variable (P) in
/-- Identity right ultrafunctor on an ultraposet `P`. -/
protected def id : RightUltrafunctor P P := ⟨OrderHom.id, fun _ _ ↦ le_rfl⟩
/-- Default inhabitant of `RightUltrafunctor P P`. -/
instance instInhabited : Inhabited (RightUltrafunctor P P) := ⟨RightUltrafunctor.id P⟩
@[simp, grind =] theorem coe_id : ⇑(RightUltrafunctor.id P) = id := rfl
@[simp, grind =] theorem id_apply (p : P) : RightUltrafunctor.id P p = p := rfl
/-- Composition of two `RightUltrafunctor` morphisms. -/
def comp (ψ : RightUltrafunctor Q R) (φ : RightUltrafunctor P Q) : RightUltrafunctor P R where
  toOrderHom := ψ.toOrderHom.comp φ.toOrderHom
  le_map_ultraprod' f μ :=
    (ψ.le_map_ultraprod (φ ∘ f) μ).trans (ψ.monotone (φ.le_map_ultraprod f μ))
/-- Definitional unfolding of `RightUltrafunctor.comp`. -/
theorem comp_def (ψ : RightUltrafunctor Q R) (φ : RightUltrafunctor P Q) :
    ψ.comp φ =
      ⟨ψ.toOrderHom.comp φ.toOrderHom, fun f μ ↦
        (ψ.le_map_ultraprod (φ ∘ f) μ).trans (ψ.monotone (φ.le_map_ultraprod f μ))⟩ := rfl
@[simp, grind =] theorem coe_comp (ψ : RightUltrafunctor Q R) (φ : RightUltrafunctor P Q) :
    ⇑(ψ.comp φ) = ψ ∘ φ := rfl
@[simp, grind =] theorem comp_apply (ψ : RightUltrafunctor Q R) (φ : RightUltrafunctor P Q)
    (p : P) : (ψ.comp φ) p = ψ (φ p) := rfl
@[simp] theorem comp_id (φ : RightUltrafunctor P Q) : φ.comp (RightUltrafunctor.id P) = φ := rfl
@[simp] theorem id_comp (φ : RightUltrafunctor P Q) : (RightUltrafunctor.id Q).comp φ = φ := rfl
@[simp] theorem comp_assoc {S : Type u} [PartialOrder S] [Ultraposet S]
    (χ : RightUltrafunctor R S) (ψ : RightUltrafunctor Q R) (φ : RightUltrafunctor P Q) :
    (χ.comp ψ).comp φ = χ.comp (ψ.comp φ) := rfl
/-- Pointwise partial order on `RightUltrafunctor P Q`. -/
instance instPartialOrder : PartialOrder (RightUltrafunctor P Q) :=
  PartialOrder.lift (⇑) DFunLike.coe_injective
@[simp, grind =] theorem coe_le_coe {φ ψ : RightUltrafunctor P Q} : (φ : P → Q) ≤ ψ ↔ φ ≤ ψ :=
  Iff.rfl
@[simp, grind =] theorem coe_lt_coe {φ ψ : RightUltrafunctor P Q} : (φ : P → Q) < ψ ↔ φ < ψ :=
  Iff.rfl
/-- Pointwise characterization of `≤` on `RightUltrafunctor P Q`. -/
theorem le_def {φ ψ : RightUltrafunctor P Q} : φ ≤ ψ ↔ ∀ p : P, φ p ≤ ψ p := Iff.rfl
end API
end RightUltrafunctor

namespace Ultrafunctor
section API
variable {P Q R : Type u} [PartialOrder P] [Ultraposet P] [PartialOrder Q] [Ultraposet Q]
  [PartialOrder R] [Ultraposet R]
/-- Function-like coercion for `Ultrafunctor`. -/
instance instFunLike : FunLike (Ultrafunctor P Q) P Q where
  coe φ := φ.toOrderHom
  coe_injective φ ψ h := by cases φ; cases ψ; congr; exact DFunLike.coe_injective h
/-- `Ultrafunctor` is an `OrderHomClass`. -/
instance instOrderHomClass : OrderHomClass (Ultrafunctor P Q) P Q where
  map_rel φ _ _ h := φ.toOrderHom.monotone h
/-- Pointwise extensionality for `Ultrafunctor`. -/
@[ext] theorem ext {φ ψ : Ultrafunctor P Q} (h : ∀ p : P, φ p = ψ p) : φ = ψ :=
  DFunLike.ext φ ψ h
@[simp, grind =] theorem coe_toOrderHom (φ : Ultrafunctor P Q) : ⇑φ.toOrderHom = ⇑φ := rfl
@[simp, grind =] theorem coe_mk (f : P →o Q)
    (hf : ∀ {S : Type u} (g : S → P) (μ : Ultrafilter S),
      f (Ultraposet.ultraprod g μ) = Ultraposet.ultraprod (f ∘ g) μ) :
    ⇑(mk f hf) = ⇑f := rfl
/-- Monotonicity of a bundled `Ultrafunctor`. -/
theorem monotone (φ : Ultrafunctor P Q) : Monotone φ := φ.toOrderHom.monotone
/-- Strict preservation $\varphi \langle f, \mu \rangle = \langle \varphi \circ f, \mu \rangle$
for a bundled `Ultrafunctor`. -/
@[simp, grind =]
theorem map_ultraprod (φ : Ultrafunctor P Q) {S : Type u} (f : S → P) (μ : Ultrafilter S) :
    φ (Ultraposet.ultraprod f μ) = Ultraposet.ultraprod (φ ∘ f) μ := φ.map_ultraprod' f μ
/-- Pointwise strict preservation
$\varphi \circ \langle f, \mu \rangle = \langle \varphi \circ f, \mu \rangle$ for a bundled
`Ultrafunctor`. -/
theorem map_ultraprodMap (φ : Ultrafunctor P Q) {S T : Type u} (f : S → P)
    (μ : T → Ultrafilter S) :
    φ ∘ Ultraposet.ultraprodMap f μ = Ultraposet.ultraprodMap (φ ∘ f) μ :=
  funext fun t ↦ φ.map_ultraprod f (μ t)
/-- Every `φ : Ultrafunctor P Q` satisfies `IsUltrafunctor ⇑φ`. -/
theorem isUltrafunctor (φ : Ultrafunctor P Q) : IsUltrafunctor (φ : P → Q) :=
  ⟨φ.monotone, fun f μ ↦ φ.map_ultraprod f μ⟩
/-- Construct an `Ultrafunctor` from a function satisfying `IsUltrafunctor`. -/
def ofIsUltrafunctor (φ : P → Q) (hφ : IsUltrafunctor φ) : Ultrafunctor P Q :=
  ⟨⟨φ, hφ.1⟩, fun f μ ↦ hφ.2 f μ⟩
@[simp, grind =] theorem coe_ofIsUltrafunctor (φ : P → Q) (hφ : IsUltrafunctor φ) :
    ⇑(ofIsUltrafunctor φ hφ) = φ := rfl
/-- Forget strict preservation to view an `Ultrafunctor` as a `LeftUltrafunctor`. -/
def toLeftUltrafunctor (φ : Ultrafunctor P Q) : LeftUltrafunctor P Q :=
  ⟨φ.toOrderHom, fun f μ ↦ (φ.map_ultraprod f μ).le⟩
@[simp, grind =] theorem coe_toLeftUltrafunctor (φ : Ultrafunctor P Q) :
    ⇑φ.toLeftUltrafunctor = ⇑φ := rfl
/-- Forget strict preservation to view an `Ultrafunctor` as a `RightUltrafunctor`. -/
def toRightUltrafunctor (φ : Ultrafunctor P Q) : RightUltrafunctor P Q :=
  ⟨φ.toOrderHom, fun f μ ↦ (φ.map_ultraprod f μ).ge⟩
@[simp, grind =] theorem coe_toRightUltrafunctor (φ : Ultrafunctor P Q) :
    ⇑φ.toRightUltrafunctor = ⇑φ := rfl
/-- Combine a `LeftUltrafunctor` and a `RightUltrafunctor` with the same underlying function into
an `Ultrafunctor`. -/
def ofLeftRight (φ : LeftUltrafunctor P Q) (ψ : RightUltrafunctor P Q) (h : (φ : P → Q) = ψ) :
    Ultrafunctor P Q where
  toOrderHom := φ.toOrderHom
  map_ultraprod' f μ := by
    refine le_antisymm (φ.map_ultraprod_le f μ) ?_
    have hψ := ψ.le_map_ultraprod f μ
    have h1 : ψ (Ultraposet.ultraprod f μ) = φ (Ultraposet.ultraprod f μ) := congrFun h.symm _
    have h2 : ⇑ψ ∘ f = ⇑φ ∘ f := by rw [h]
    rw [h1, h2] at hψ; exact hψ
@[simp, grind =] theorem coe_ofLeftRight (φ : LeftUltrafunctor P Q) (ψ : RightUltrafunctor P Q)
    (h : (φ : P → Q) = ψ) : ⇑(ofLeftRight φ ψ h) = ⇑φ := rfl
variable (P) in
/-- Identity ultrafunctor on an ultraposet `P`. -/
protected def id : Ultrafunctor P P := ⟨OrderHom.id, fun _ _ ↦ rfl⟩
/-- Default inhabitant of `Ultrafunctor P P`. -/
instance instInhabited : Inhabited (Ultrafunctor P P) := ⟨Ultrafunctor.id P⟩
@[simp, grind =] theorem coe_id : ⇑(Ultrafunctor.id P) = id := rfl
@[simp, grind =] theorem id_apply (p : P) : Ultrafunctor.id P p = p := rfl
/-- Composition of two `Ultrafunctor` morphisms. -/
def comp (ψ : Ultrafunctor Q R) (φ : Ultrafunctor P Q) : Ultrafunctor P R where
  toOrderHom := ψ.toOrderHom.comp φ.toOrderHom
  map_ultraprod' {S} f μ := by
    change ψ (φ (Ultraposet.ultraprod f μ)) = Ultraposet.ultraprod (fun s ↦ ψ (φ (f s))) μ
    rw [φ.map_ultraprod, ψ.map_ultraprod]; rfl
/-- Definitional unfolding of `Ultrafunctor.comp`. -/
theorem comp_def (ψ : Ultrafunctor Q R) (φ : Ultrafunctor P Q) :
    ψ.comp φ =
      ⟨ψ.toOrderHom.comp φ.toOrderHom, fun {S} f μ ↦ by
        change ψ (φ (Ultraposet.ultraprod f μ)) = Ultraposet.ultraprod (fun s ↦ ψ (φ (f s))) μ
        rw [φ.map_ultraprod, ψ.map_ultraprod]; rfl⟩ := rfl
@[simp, grind =] theorem coe_comp (ψ : Ultrafunctor Q R) (φ : Ultrafunctor P Q) :
    ⇑(ψ.comp φ) = ψ ∘ φ := rfl
@[simp, grind =] theorem comp_apply (ψ : Ultrafunctor Q R) (φ : Ultrafunctor P Q) (p : P) :
    (ψ.comp φ) p = ψ (φ p) := rfl
@[simp] theorem comp_id (φ : Ultrafunctor P Q) : φ.comp (Ultrafunctor.id P) = φ := rfl
@[simp] theorem id_comp (φ : Ultrafunctor P Q) : (Ultrafunctor.id Q).comp φ = φ := rfl
@[simp] theorem comp_assoc {S : Type u} [PartialOrder S] [Ultraposet S]
    (χ : Ultrafunctor R S) (ψ : Ultrafunctor Q R) (φ : Ultrafunctor P Q) :
    (χ.comp ψ).comp φ = χ.comp (ψ.comp φ) := rfl
/-- Pointwise partial order on `Ultrafunctor P Q`. -/
instance instPartialOrder : PartialOrder (Ultrafunctor P Q) :=
  PartialOrder.lift (⇑) DFunLike.coe_injective
@[simp, grind =] theorem coe_le_coe {φ ψ : Ultrafunctor P Q} : (φ : P → Q) ≤ ψ ↔ φ ≤ ψ := Iff.rfl
@[simp, grind =] theorem coe_lt_coe {φ ψ : Ultrafunctor P Q} : (φ : P → Q) < ψ ↔ φ < ψ := Iff.rfl
/-- Pointwise characterization of `≤` on `Ultrafunctor P Q`. -/
theorem le_def {φ ψ : Ultrafunctor P Q} : φ ≤ ψ ↔ ∀ p : P, φ p ≤ ψ p := Iff.rfl
/-- Construct an `Ultrafunctor` from an order isomorphism preserving ultraproducts. -/
def ofOrderIso (e : P ≃o Q)
    (he : ∀ {S : Type u} (f : S → P) (μ : Ultrafilter S),
      e (Ultraposet.ultraprod f μ) = Ultraposet.ultraprod (e ∘ f) μ) :
    Ultrafunctor P Q := ⟨e, he⟩
@[simp, grind =] theorem coe_ofOrderIso (e : P ≃o Q)
    (he : ∀ {S : Type u} (f : S → P) (μ : Ultrafilter S),
      e (Ultraposet.ultraprod f μ) = Ultraposet.ultraprod (e ∘ f) μ) :
    ⇑(ofOrderIso e he) = ⇑e := rfl
/-- The order-isomorphism inverse of a bijective order-reflecting `Ultrafunctor` is automatically
an `Ultrafunctor`. -/
noncomputable def symmOfBijectiveOrderEmbedding (φ : Ultrafunctor P Q) (hbij : Function.Bijective φ)
    (hrefl : ∀ x y : P, φ x ≤ φ y ↔ x ≤ y) : Ultrafunctor Q P := by
  classical
  let e : P ≃o Q := ⟨Equiv.ofBijective φ hbij, fun {x y} ↦ hrefl x y⟩
  refine ⟨(e.symm : Q →o P), fun {S} g μ ↦ ?_⟩
  apply e.injective
  have h1 : (e : P → Q) ((e.symm : Q →o P) (Ultraposet.ultraprod g μ)) =
      Ultraposet.ultraprod g μ := e.apply_symm_apply _
  have h2 : (e : P → Q) (Ultraposet.ultraprod ((e.symm : Q →o P) ∘ g) μ) =
      Ultraposet.ultraprod g μ := by
    change φ (Ultraposet.ultraprod ((e.symm : Q →o P) ∘ g) μ) = Ultraposet.ultraprod g μ
    rw [φ.map_ultraprod]; congr 1; funext s; exact e.apply_symm_apply (g s)
  exact h1.trans h2.symm
@[simp, grind =] theorem apply_symmOfBijectiveOrderEmbedding (φ : Ultrafunctor P Q)
    (hbij : Function.Bijective φ) (hrefl : ∀ x y : P, φ x ≤ φ y ↔ x ≤ y) (q : Q) :
    φ (symmOfBijectiveOrderEmbedding φ hbij hrefl q) = q := by
  classical
  let e : P ≃o Q := ⟨Equiv.ofBijective φ hbij, fun {x y} ↦ hrefl x y⟩
  exact e.apply_symm_apply q
@[simp, grind =] theorem symmOfBijectiveOrderEmbedding_apply (φ : Ultrafunctor P Q)
    (hbij : Function.Bijective φ) (hrefl : ∀ x y : P, φ x ≤ φ y ↔ x ≤ y) (p : P) :
    symmOfBijectiveOrderEmbedding φ hbij hrefl (φ p) = p := by
  classical
  let e : P ≃o Q := ⟨Equiv.ofBijective φ hbij, fun {x y} ↦ hrefl x y⟩
  exact e.symm_apply_apply p
end API
end Ultrafunctor

/-- Bundled isomorphism of ultraposets: an order isomorphism whose underlying maps are
ultrafunctors in both directions. -/
structure UltraposetIso (P Q : Type u) [PartialOrder P] [Ultraposet P]
    [PartialOrder Q] [Ultraposet Q] where
  /-- The underlying order isomorphism `P ≃o Q`. -/
  toOrderIso : P ≃o Q
  /-- Forward map strictly preserves ultraproducts. -/
  map_ultraprod' : ∀ {S : Type u} (f : S → P) (μ : Ultrafilter S),
    toOrderIso (Ultraposet.ultraprod f μ) = Ultraposet.ultraprod (toOrderIso ∘ f) μ

namespace UltraposetIso
section API
variable {P Q R : Type u} [PartialOrder P] [Ultraposet P] [PartialOrder Q] [Ultraposet Q]
  [PartialOrder R] [Ultraposet R]
/-- Equivalence-like coercion for `UltraposetIso`. -/
instance instEquivLike : EquivLike (UltraposetIso P Q) P Q where
  coe e := e.toOrderIso; inv e := e.toOrderIso.symm
  left_inv e := e.toOrderIso.left_inv; right_inv e := e.toOrderIso.right_inv
  coe_injective' e₁ e₂ h₁ _ := by cases e₁; cases e₂; congr; exact DFunLike.coe_injective h₁
/-- `UltraposetIso` is an `OrderIsoClass`. -/
instance instOrderIsoClass : OrderIsoClass (UltraposetIso P Q) P Q where
  map_le_map_iff e := e.toOrderIso.map_rel_iff
/-- Pointwise extensionality for `UltraposetIso`. -/
@[ext] theorem ext {e₁ e₂ : UltraposetIso P Q} (h : ∀ p : P, e₁ p = e₂ p) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h
@[simp, grind =] theorem coe_toOrderIso (e : UltraposetIso P Q) : ⇑e.toOrderIso = ⇑e := rfl
@[simp, grind =] theorem map_ultraprod (e : UltraposetIso P Q) {S : Type u} (f : S → P)
    (μ : Ultrafilter S) : e (Ultraposet.ultraprod f μ) = Ultraposet.ultraprod (e ∘ f) μ :=
  e.map_ultraprod' f μ
/-- Forward bundled `Ultrafunctor` of an `UltraposetIso`. -/
def toUltrafunctor (e : UltraposetIso P Q) : Ultrafunctor P Q := ⟨e.toOrderIso, e.map_ultraprod'⟩
@[simp, grind =] theorem coe_toUltrafunctor (e : UltraposetIso P Q) :
    ⇑e.toUltrafunctor = ⇑e := rfl
/-- Inverse `UltraposetIso Q P` of an `UltraposetIso P Q`. -/
def symm (e : UltraposetIso P Q) : UltraposetIso Q P where
  toOrderIso := e.toOrderIso.symm
  map_ultraprod' g μ := by
    apply e.toOrderIso.injective
    have h1 : e.toOrderIso (e.toOrderIso.symm (Ultraposet.ultraprod g μ)) =
        Ultraposet.ultraprod g μ := e.toOrderIso.apply_symm_apply _
    have h2 : e.toOrderIso (Ultraposet.ultraprod (e.toOrderIso.symm ∘ g) μ) =
        Ultraposet.ultraprod g μ := by
      change e (Ultraposet.ultraprod (e.toOrderIso.symm ∘ g) μ) = Ultraposet.ultraprod g μ
      rw [e.map_ultraprod]; congr 1; funext s; exact e.toOrderIso.apply_symm_apply (g s)
    exact h1.trans h2.symm
@[simp, grind =] theorem symm_apply_apply (e : UltraposetIso P Q) (p : P) : e.symm (e p) = p :=
  e.toOrderIso.symm_apply_apply p
@[simp, grind =] theorem apply_symm_apply (e : UltraposetIso P Q) (q : Q) : e (e.symm q) = q :=
  e.toOrderIso.apply_symm_apply q
/-- Construct an `UltraposetIso` from a bijective order-reflecting `Ultrafunctor`. -/
noncomputable def ofBijectiveOrderEmbedding (φ : Ultrafunctor P Q) (hbij : Function.Bijective φ)
    (hrefl : ∀ x y : P, φ x ≤ φ y ↔ x ≤ y) : UltraposetIso P Q := by
  classical
  exact ⟨⟨Equiv.ofBijective φ hbij, fun {x y} ↦ hrefl x y⟩, fun f μ ↦ φ.map_ultraprod f μ⟩
@[simp, grind =] theorem coe_ofBijectiveOrderEmbedding (φ : Ultrafunctor P Q)
    (hbij : Function.Bijective φ) (hrefl : ∀ x y : P, φ x ≤ φ y ↔ x ≤ y) :
    ⇑(ofBijectiveOrderEmbedding φ hbij hrefl) = ⇑φ := rfl
variable (P) in
/-- Identity isomorphism of an ultraposet `P`. -/
protected def refl : UltraposetIso P P := ⟨OrderIso.refl P, fun _ _ ↦ rfl⟩
@[simp, grind =] theorem coe_refl : ⇑(UltraposetIso.refl P) = id := rfl
/-- Composition of ultraposet isomorphisms. -/
def trans (e₁ : UltraposetIso P Q) (e₂ : UltraposetIso Q R) : UltraposetIso P R where
  toOrderIso := e₁.toOrderIso.trans e₂.toOrderIso
  map_ultraprod' {S} f μ := by
    change e₂ (e₁ (Ultraposet.ultraprod f μ)) = Ultraposet.ultraprod (fun s ↦ e₂ (e₁ (f s))) μ
    rw [e₁.map_ultraprod, e₂.map_ultraprod]; rfl
@[simp, grind =] theorem coe_trans (e₁ : UltraposetIso P Q) (e₂ : UltraposetIso Q R) :
    ⇑(e₁.trans e₂) = e₂ ∘ e₁ := rfl
end API
end UltraposetIso

/-! ### 3. `Pos`-Enriched Categories `UltLPos`, `UltRPos`, and `UltPos` -/

/-- The `Pos`-enriched category $\mathbf{UltLPos}$ of ultraposets and left ultrafunctors. -/
structure UltLPos : Type (u + 1) where
  /-- Construct a bundled object of `UltLPos` from an ultraposet. -/
  of ::
  /-- The underlying carrier type. -/
  carrier : Type u
  /-- The underlying partial order on `carrier`. -/
  [toPartialOrder : PartialOrder carrier]
  /-- The underlying ultraposet structure on `carrier`. -/
  [toUltraposet : Ultraposet carrier]

namespace UltLPos
/-- Coercion from `UltLPos` to its underlying carrier type. -/
instance instCoeSort : CoeSort UltLPos.{u} (Type u) := ⟨UltLPos.carrier⟩
attribute [coe] UltLPos.carrier
/-- Partial order instance on an object of `UltLPos`. -/
instance instPartialOrder (X : UltLPos.{u}) : PartialOrder X := X.toPartialOrder
/-- Ultraposet instance on an object of `UltLPos`. -/
instance instUltraposet (X : UltLPos.{u}) : Ultraposet X := X.toUltraposet
/-- Underlying carrier of `UltLPos.of P` is `P`. -/
theorem coe_of (P : Type u) [PartialOrder P] [Ultraposet P] : (UltLPos.of P : Type u) = P := rfl
/-- Eta identity `UltLPos.of X = X` for bundled objects of `UltLPos`. -/
theorem of_carrier (X : UltLPos.{u}) : UltLPos.of X = X := rfl
/-- Morphisms in `UltLPos.{u}`: bundled left ultrafunctors `LeftUltrafunctor X Y`. -/
@[ext] structure Hom (X Y : UltLPos.{u}) : Type u where
  /-- Construct a morphism in `UltLPos` from a `LeftUltrafunctor`. -/
  ofLeftUltrafunctor ::
  /-- The underlying `LeftUltrafunctor X Y`. -/
  hom : LeftUltrafunctor X Y
/-- Category structure on `UltLPos.{u}`. -/
instance instCategory : Category UltLPos.{u} where
  Hom := Hom; id X := ⟨LeftUltrafunctor.id X⟩; comp f g := ⟨g.hom.comp f.hom⟩
/-- Function-like coercion for morphisms in `UltLPos.{u}`. -/
instance Hom.instFunLike (X Y : UltLPos.{u}) : FunLike (X ⟶ Y) X Y where
  coe f := f.hom; coe_injective _ _ h := Hom.ext (DFunLike.coe_injective h)
/-- Morphisms in `UltLPos.{u}` are monotone (`OrderHomClass`). -/
instance Hom.instOrderHomClass (X Y : UltLPos.{u}) : OrderHomClass (X ⟶ Y) X Y where
  map_rel f _ _ hab := f.hom.monotone hab
/-- Pointwise extensionality for morphisms in `UltLPos.{u}`. -/
@[ext] theorem ext {X Y : UltLPos.{u}} {f g : X ⟶ Y} (h : ∀ x : X, f x = g x) : f = g :=
  DFunLike.ext f g h
section OfHom
variable {P Q R : Type u} [PartialOrder P] [Ultraposet P] [PartialOrder Q] [Ultraposet Q]
  [PartialOrder R] [Ultraposet R]
/-- Typecheck a `LeftUltrafunctor` as a morphism in `UltLPos.{u}`. -/
def ofHom (f : LeftUltrafunctor P Q) : UltLPos.of P ⟶ UltLPos.of Q := ⟨f⟩
/-- Unfolding equation for `UltLPos.ofHom`. -/
theorem ofHom_def (f : LeftUltrafunctor P Q) : ofHom f = ⟨f⟩ := rfl
@[simp, grind =] lemma hom_ofHom (f : LeftUltrafunctor P Q) : (ofHom f).hom = f := rfl
@[simp, grind =] lemma ofHom_comp (f : LeftUltrafunctor P Q) (g : LeftUltrafunctor Q R) :
    ofHom (g.comp f) = ofHom f ≫ ofHom g := rfl
@[simp, grind =] lemma ofHom_apply (f : LeftUltrafunctor P Q) (x : P) : ofHom f x = f x := rfl
end OfHom
@[simp, grind =] lemma coe_hom {X Y : UltLPos.{u}} (f : X ⟶ Y) : ⇑f.hom = ⇑f := rfl
@[simp, grind =] lemma hom_id (X : UltLPos.{u}) :
    (𝟙 X : X ⟶ X).hom = LeftUltrafunctor.id X := rfl
@[simp, grind =] lemma hom_comp {X Y Z : UltLPos.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).hom = g.hom.comp f.hom := rfl
@[simp, grind =] lemma ofHom_hom {X Y : UltLPos.{u}} (f : X ⟶ Y) : ofHom f.hom = f := rfl
@[simp, grind =] lemma ofHom_id (P : Type u) [PartialOrder P] [Ultraposet P] :
    ofHom (LeftUltrafunctor.id P) = 𝟙 (UltLPos.of P) := rfl
@[simp, grind =] lemma id_apply (X : UltLPos.{u}) (x : X) : (𝟙 X : X ⟶ X) x = x := rfl
@[simp, grind =] lemma comp_apply {X Y Z : UltLPos.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X) :
    (f ≫ g) x = g (f x) := rfl
/-- Pointwise partial order on morphisms `X ⟶ Y` in `UltLPos.{u}`. -/
instance Hom.instPartialOrder (X Y : UltLPos.{u}) : PartialOrder (X ⟶ Y) :=
  PartialOrder.lift (fun f : X ⟶ Y ↦ (f : X → Y)) DFunLike.coe_injective
/-- Pointwise characterization of `≤` on morphisms in `UltLPos.{u}`. -/
@[grind =] theorem Hom.le_iff {X Y : UltLPos.{u}} {f g : X ⟶ Y} : f ≤ g ↔ ∀ x : X, f x ≤ g x :=
  Iff.rfl
/-- Composition in `UltLPos.{u}` is monotone in both morphism arguments. -/
theorem comp_mono {X Y Z : UltLPos.{u}} {f₁ f₂ : X ⟶ Y} {g₁ g₂ : Y ⟶ Z}
    (hf : f₁ ≤ f₂) (hg : g₁ ≤ g₂) : f₁ ≫ g₁ ≤ f₂ ≫ g₂ :=
  fun x ↦ (g₁.hom.monotone (hf x)).trans (hg (f₂ x))
/-- Construct an isomorphism in `UltLPos.{u}` from an `UltraposetIso`. -/
def isoOfUltraposetIso {X Y : UltLPos.{u}} (e : UltraposetIso X Y) : X ≅ Y where
  hom := ⟨e.toUltrafunctor.toLeftUltrafunctor⟩; inv := ⟨e.symm.toUltrafunctor.toLeftUltrafunctor⟩
  hom_inv_id := by ext x; exact e.symm_apply_apply x
  inv_hom_id := by ext y; exact e.apply_symm_apply y
@[simp, grind =] lemma isoOfUltraposetIso_hom_apply {X Y : UltLPos.{u}} (e : UltraposetIso X Y)
    (x : X) : (isoOfUltraposetIso e).hom x = e x := rfl
@[simp, grind =] lemma isoOfUltraposetIso_inv_apply {X Y : UltLPos.{u}} (e : UltraposetIso X Y)
    (y : Y) : (isoOfUltraposetIso e).inv y = e.symm y := rfl
end UltLPos

/-- The `Pos`-enriched category $\mathbf{UltRPos}$ of ultraposets and right ultrafunctors. -/
structure UltRPos : Type (u + 1) where
  /-- Construct a bundled object of `UltRPos` from an ultraposet. -/
  of ::
  /-- The underlying carrier type. -/
  carrier : Type u
  /-- The underlying partial order on `carrier`. -/
  [toPartialOrder : PartialOrder carrier]
  /-- The underlying ultraposet structure on `carrier`. -/
  [toUltraposet : Ultraposet carrier]

namespace UltRPos
/-- Coercion from `UltRPos` to its underlying carrier type. -/
instance instCoeSort : CoeSort UltRPos.{u} (Type u) := ⟨UltRPos.carrier⟩
attribute [coe] UltRPos.carrier
/-- Partial order instance on an object of `UltRPos`. -/
instance instPartialOrder (X : UltRPos.{u}) : PartialOrder X := X.toPartialOrder
/-- Ultraposet instance on an object of `UltRPos`. -/
instance instUltraposet (X : UltRPos.{u}) : Ultraposet X := X.toUltraposet
/-- Underlying carrier of `UltRPos.of P` is `P`. -/
theorem coe_of (P : Type u) [PartialOrder P] [Ultraposet P] : (UltRPos.of P : Type u) = P := rfl
/-- Eta identity `UltRPos.of X = X` for bundled objects of `UltRPos`. -/
theorem of_carrier (X : UltRPos.{u}) : UltRPos.of X = X := rfl
/-- Morphisms in `UltRPos.{u}`: bundled right ultrafunctors `RightUltrafunctor X Y`. -/
@[ext] structure Hom (X Y : UltRPos.{u}) : Type u where
  /-- Construct a morphism in `UltRPos` from a `RightUltrafunctor`. -/
  ofRightUltrafunctor ::
  /-- The underlying `RightUltrafunctor X Y`. -/
  hom : RightUltrafunctor X Y
/-- Category structure on `UltRPos.{u}`. -/
instance instCategory : Category UltRPos.{u} where
  Hom := Hom; id X := ⟨RightUltrafunctor.id X⟩; comp f g := ⟨g.hom.comp f.hom⟩
/-- Function-like coercion for morphisms in `UltRPos.{u}`. -/
instance Hom.instFunLike (X Y : UltRPos.{u}) : FunLike (X ⟶ Y) X Y where
  coe f := f.hom; coe_injective _ _ h := Hom.ext (DFunLike.coe_injective h)
/-- Morphisms in `UltRPos.{u}` are monotone (`OrderHomClass`). -/
instance Hom.instOrderHomClass (X Y : UltRPos.{u}) : OrderHomClass (X ⟶ Y) X Y where
  map_rel f _ _ hab := f.hom.monotone hab
/-- Pointwise extensionality for morphisms in `UltRPos.{u}`. -/
@[ext] theorem ext {X Y : UltRPos.{u}} {f g : X ⟶ Y} (h : ∀ x : X, f x = g x) : f = g :=
  DFunLike.ext f g h
section OfHom
variable {P Q R : Type u} [PartialOrder P] [Ultraposet P] [PartialOrder Q] [Ultraposet Q]
  [PartialOrder R] [Ultraposet R]
/-- Typecheck a `RightUltrafunctor` as a morphism in `UltRPos.{u}`. -/
def ofHom (f : RightUltrafunctor P Q) : UltRPos.of P ⟶ UltRPos.of Q := ⟨f⟩
/-- Unfolding equation for `UltRPos.ofHom`. -/
theorem ofHom_def (f : RightUltrafunctor P Q) : ofHom f = ⟨f⟩ := rfl
@[simp, grind =] lemma hom_ofHom (f : RightUltrafunctor P Q) : (ofHom f).hom = f := rfl
@[simp, grind =] lemma ofHom_comp (f : RightUltrafunctor P Q) (g : RightUltrafunctor Q R) :
    ofHom (g.comp f) = ofHom f ≫ ofHom g := rfl
@[simp, grind =] lemma ofHom_apply (f : RightUltrafunctor P Q) (x : P) : ofHom f x = f x := rfl
end OfHom
@[simp, grind =] lemma coe_hom {X Y : UltRPos.{u}} (f : X ⟶ Y) : ⇑f.hom = ⇑f := rfl
@[simp, grind =] lemma hom_id (X : UltRPos.{u}) :
    (𝟙 X : X ⟶ X).hom = RightUltrafunctor.id X := rfl
@[simp, grind =] lemma hom_comp {X Y Z : UltRPos.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).hom = g.hom.comp f.hom := rfl
@[simp, grind =] lemma ofHom_hom {X Y : UltRPos.{u}} (f : X ⟶ Y) : ofHom f.hom = f := rfl
@[simp, grind =] lemma ofHom_id (P : Type u) [PartialOrder P] [Ultraposet P] :
    ofHom (RightUltrafunctor.id P) = 𝟙 (UltRPos.of P) := rfl
@[simp, grind =] lemma id_apply (X : UltRPos.{u}) (x : X) : (𝟙 X : X ⟶ X) x = x := rfl
@[simp, grind =] lemma comp_apply {X Y Z : UltRPos.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X) :
    (f ≫ g) x = g (f x) := rfl
/-- Pointwise partial order on morphisms `X ⟶ Y` in `UltRPos.{u}`. -/
instance Hom.instPartialOrder (X Y : UltRPos.{u}) : PartialOrder (X ⟶ Y) :=
  PartialOrder.lift (fun f : X ⟶ Y ↦ (f : X → Y)) DFunLike.coe_injective
/-- Pointwise characterization of `≤` on morphisms in `UltRPos.{u}`. -/
@[grind =] theorem Hom.le_iff {X Y : UltRPos.{u}} {f g : X ⟶ Y} : f ≤ g ↔ ∀ x : X, f x ≤ g x :=
  Iff.rfl
/-- Composition in `UltRPos.{u}` is monotone in both morphism arguments. -/
theorem comp_mono {X Y Z : UltRPos.{u}} {f₁ f₂ : X ⟶ Y} {g₁ g₂ : Y ⟶ Z}
    (hf : f₁ ≤ f₂) (hg : g₁ ≤ g₂) : f₁ ≫ g₁ ≤ f₂ ≫ g₂ :=
  fun x ↦ (g₁.hom.monotone (hf x)).trans (hg (f₂ x))
/-- Construct an isomorphism in `UltRPos.{u}` from an `UltraposetIso`. -/
def isoOfUltraposetIso {X Y : UltRPos.{u}} (e : UltraposetIso X Y) : X ≅ Y where
  hom := ⟨e.toUltrafunctor.toRightUltrafunctor⟩; inv := ⟨e.symm.toUltrafunctor.toRightUltrafunctor⟩
  hom_inv_id := by ext x; exact e.symm_apply_apply x
  inv_hom_id := by ext y; exact e.apply_symm_apply y
@[simp, grind =] lemma isoOfUltraposetIso_hom_apply {X Y : UltRPos.{u}} (e : UltraposetIso X Y)
    (x : X) : (isoOfUltraposetIso e).hom x = e x := rfl
@[simp, grind =] lemma isoOfUltraposetIso_inv_apply {X Y : UltRPos.{u}} (e : UltraposetIso X Y)
    (y : Y) : (isoOfUltraposetIso e).inv y = e.symm y := rfl
end UltRPos

/-- The `Pos`-enriched category $\mathbf{UltPos}$ of ultraposets and strict ultrafunctors. -/
structure UltPos : Type (u + 1) where
  /-- Construct a bundled object of `UltPos` from an ultraposet. -/
  of ::
  /-- The underlying carrier type. -/
  carrier : Type u
  /-- The underlying partial order on `carrier`. -/
  [toPartialOrder : PartialOrder carrier]
  /-- The underlying ultraposet structure on `carrier`. -/
  [toUltraposet : Ultraposet carrier]

namespace UltPos
/-- Coercion from `UltPos` to its underlying carrier type. -/
instance instCoeSort : CoeSort UltPos.{u} (Type u) := ⟨UltPos.carrier⟩
attribute [coe] UltPos.carrier
/-- Partial order instance on an object of `UltPos`. -/
instance instPartialOrder (X : UltPos.{u}) : PartialOrder X := X.toPartialOrder
/-- Ultraposet instance on an object of `UltPos`. -/
instance instUltraposet (X : UltPos.{u}) : Ultraposet X := X.toUltraposet
/-- Underlying carrier of `UltPos.of P` is `P`. -/
theorem coe_of (P : Type u) [PartialOrder P] [Ultraposet P] : (UltPos.of P : Type u) = P := rfl
/-- Eta identity `UltPos.of X = X` for bundled objects of `UltPos`. -/
theorem of_carrier (X : UltPos.{u}) : UltPos.of X = X := rfl
/-- Morphisms in `UltPos.{u}`: bundled strict ultrafunctors `Ultrafunctor X Y`. -/
@[ext] structure Hom (X Y : UltPos.{u}) : Type u where
  /-- Construct a morphism in `UltPos` from an `Ultrafunctor`. -/
  ofUltrafunctor ::
  /-- The underlying `Ultrafunctor X Y`. -/
  hom : Ultrafunctor X Y
/-- Category structure on `UltPos.{u}`. -/
instance instCategory : Category UltPos.{u} where
  Hom := Hom; id X := ⟨Ultrafunctor.id X⟩; comp f g := ⟨g.hom.comp f.hom⟩
/-- Function-like coercion for morphisms in `UltPos.{u}`. -/
instance Hom.instFunLike (X Y : UltPos.{u}) : FunLike (X ⟶ Y) X Y where
  coe f := f.hom; coe_injective _ _ h := Hom.ext (DFunLike.coe_injective h)
/-- Morphisms in `UltPos.{u}` are monotone (`OrderHomClass`). -/
instance Hom.instOrderHomClass (X Y : UltPos.{u}) : OrderHomClass (X ⟶ Y) X Y where
  map_rel f _ _ hab := f.hom.monotone hab
/-- Pointwise extensionality for morphisms in `UltPos.{u}`. -/
@[ext] theorem ext {X Y : UltPos.{u}} {f g : X ⟶ Y} (h : ∀ x : X, f x = g x) : f = g :=
  DFunLike.ext f g h
section OfHom
variable {P Q R : Type u} [PartialOrder P] [Ultraposet P] [PartialOrder Q] [Ultraposet Q]
  [PartialOrder R] [Ultraposet R]
/-- Typecheck an `Ultrafunctor` as a morphism in `UltPos.{u}`. -/
def ofHom (f : Ultrafunctor P Q) : UltPos.of P ⟶ UltPos.of Q := ⟨f⟩
/-- Unfolding equation for `UltPos.ofHom`. -/
theorem ofHom_def (f : Ultrafunctor P Q) : ofHom f = ⟨f⟩ := rfl
@[simp, grind =] lemma hom_ofHom (f : Ultrafunctor P Q) : (ofHom f).hom = f := rfl
@[simp, grind =] lemma ofHom_comp (f : Ultrafunctor P Q) (g : Ultrafunctor Q R) :
    ofHom (g.comp f) = ofHom f ≫ ofHom g := rfl
@[simp, grind =] lemma ofHom_apply (f : Ultrafunctor P Q) (x : P) : ofHom f x = f x := rfl
end OfHom
@[simp, grind =] lemma coe_hom {X Y : UltPos.{u}} (f : X ⟶ Y) : ⇑f.hom = ⇑f := rfl
@[simp, grind =] lemma hom_id (X : UltPos.{u}) : (𝟙 X : X ⟶ X).hom = Ultrafunctor.id X := rfl
@[simp, grind =] lemma hom_comp {X Y Z : UltPos.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).hom = g.hom.comp f.hom := rfl
@[simp, grind =] lemma ofHom_hom {X Y : UltPos.{u}} (f : X ⟶ Y) : ofHom f.hom = f := rfl
@[simp, grind =] lemma ofHom_id (P : Type u) [PartialOrder P] [Ultraposet P] :
    ofHom (Ultrafunctor.id P) = 𝟙 (UltPos.of P) := rfl
@[simp, grind =] lemma id_apply (X : UltPos.{u}) (x : X) : (𝟙 X : X ⟶ X) x = x := rfl
@[simp, grind =] lemma comp_apply {X Y Z : UltPos.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X) :
    (f ≫ g) x = g (f x) := rfl
/-- Pointwise partial order on morphisms `X ⟶ Y` in `UltPos.{u}`. -/
instance Hom.instPartialOrder (X Y : UltPos.{u}) : PartialOrder (X ⟶ Y) :=
  PartialOrder.lift (fun f : X ⟶ Y ↦ (f : X → Y)) DFunLike.coe_injective
/-- Pointwise characterization of `≤` on morphisms in `UltPos.{u}`. -/
@[grind =] theorem Hom.le_iff {X Y : UltPos.{u}} {f g : X ⟶ Y} : f ≤ g ↔ ∀ x : X, f x ≤ g x :=
  Iff.rfl
/-- Composition in `UltPos.{u}` is monotone in both morphism arguments. -/
theorem comp_mono {X Y Z : UltPos.{u}} {f₁ f₂ : X ⟶ Y} {g₁ g₂ : Y ⟶ Z}
    (hf : f₁ ≤ f₂) (hg : g₁ ≤ g₂) : f₁ ≫ g₁ ≤ f₂ ≫ g₂ :=
  fun x ↦ (g₁.hom.monotone (hf x)).trans (hg (f₂ x))
/-- Construct an isomorphism in `UltPos.{u}` from an `UltraposetIso`. -/
def isoOfUltraposetIso {X Y : UltPos.{u}} (e : UltraposetIso X Y) : X ≅ Y where
  hom := ⟨e.toUltrafunctor⟩; inv := ⟨e.symm.toUltrafunctor⟩
  hom_inv_id := by ext x; exact e.symm_apply_apply x
  inv_hom_id := by ext y; exact e.apply_symm_apply y
@[simp, grind =] lemma isoOfUltraposetIso_hom_apply {X Y : UltPos.{u}} (e : UltraposetIso X Y)
    (x : X) : (isoOfUltraposetIso e).hom x = e x := rfl
@[simp, grind =] lemma isoOfUltraposetIso_inv_apply {X Y : UltPos.{u}} (e : UltraposetIso X Y)
    (y : Y) : (isoOfUltraposetIso e).inv y = e.symm y := rfl
end UltPos

/-- Wide faithful forgetful functor embedding $\mathbf{UltPos}$ into $\mathbf{UltLPos}$. -/
def ultPosToUltLPos : UltPos.{u} ⥤ UltLPos.{u} where
  obj X := UltLPos.of X; map f := ⟨f.hom.toLeftUltrafunctor⟩
@[simp, grind =] lemma ultPosToUltLPos_obj (X : UltPos.{u}) :
    ultPosToUltLPos.obj X = UltLPos.of X := rfl
@[simp, grind =] lemma ultPosToUltLPos_map_hom {X Y : UltPos.{u}} (f : X ⟶ Y) :
    (ultPosToUltLPos.map f).hom = f.hom.toLeftUltrafunctor := rfl
/-- Pointwise evaluation of `ultPosToUltLPos` on a morphism. -/
@[grind =] lemma ultPosToUltLPos_map_apply {X Y : UltPos.{u}} (f : X ⟶ Y) (x : X) :
    ultPosToUltLPos.map f x = f x := rfl
/-- `ultPosToUltLPos` preserves and reflects the pointwise order on morphisms. -/
@[simp, grind =] theorem ultPosToUltLPos_map_le_iff {X Y : UltPos.{u}} {f g : X ⟶ Y} :
    ultPosToUltLPos.map f ≤ ultPosToUltLPos.map g ↔ f ≤ g := Iff.rfl
/-- `ultPosToUltLPos` is faithful. -/
instance instFaithfulUltPosToUltLPos : ultPosToUltLPos.{u}.Faithful where
  map_injective h := UltPos.ext fun x ↦ congrArg (fun k : UltLPos.of _ ⟶ UltLPos.of _ ↦ k x) h

/-- Wide faithful forgetful functor embedding $\mathbf{UltPos}$ into $\mathbf{UltRPos}$. -/
def ultPosToUltRPos : UltPos.{u} ⥤ UltRPos.{u} where
  obj X := UltRPos.of X; map f := ⟨f.hom.toRightUltrafunctor⟩
@[simp, grind =] lemma ultPosToUltRPos_obj (X : UltPos.{u}) :
    ultPosToUltRPos.obj X = UltRPos.of X := rfl
@[simp, grind =] lemma ultPosToUltRPos_map_hom {X Y : UltPos.{u}} (f : X ⟶ Y) :
    (ultPosToUltRPos.map f).hom = f.hom.toRightUltrafunctor := rfl
/-- Pointwise evaluation of `ultPosToUltRPos` on a morphism. -/
@[grind =] lemma ultPosToUltRPos_map_apply {X Y : UltPos.{u}} (f : X ⟶ Y) (x : X) :
    ultPosToUltRPos.map f x = f x := rfl
/-- `ultPosToUltRPos` preserves and reflects the pointwise order on morphisms. -/
@[simp, grind =] theorem ultPosToUltRPos_map_le_iff {X Y : UltPos.{u}} {f g : X ⟶ Y} :
    ultPosToUltRPos.map f ≤ ultPosToUltRPos.map g ↔ f ≤ g := Iff.rfl
/-- `ultPosToUltRPos` is faithful. -/
instance instFaithfulUltPosToUltRPos : ultPosToUltRPos.{u}.Faithful where
  map_injective h := UltPos.ext fun x ↦ congrArg (fun k : UltRPos.of _ ⟶ UltRPos.of _ ↦ k x) h

/-! ### 4. Ultrasets (`IsUltraset`, `UltSet`) and $\beta S$ (`BetaUltraset`) -/

/-- A poset $P$ is discrete (and when equipped with an `Ultraposet` structure, an *ultraset*)
if $x \le y \implies x = y$ for all $x, y \in P$. -/
def IsUltraset (P : Type u) [PartialOrder P] : Prop := ∀ ⦃x y : P⦄, x ≤ y → x = y
/-- Definitional unfolding of `IsUltraset`. -/
theorem isUltraset_def (P : Type u) [PartialOrder P] :
    IsUltraset P = (∀ ⦃x y : P⦄, x ≤ y → x = y) := rfl
@[simp, grind =] theorem isUltraset_iff {P : Type u} [PartialOrder P] :
    IsUltraset P ↔ ∀ ⦃x y : P⦄, x ≤ y → x = y := Iff.rfl
/-- In a discrete poset satisfying `IsUltraset`, `x ≤ y ↔ x = y`. -/
theorem le_iff_eq_of_isUltraset {P : Type u} [PartialOrder P] (hP : IsUltraset P) {x y : P} :
    x ≤ y ↔ x = y := ⟨fun h ↦ hP h, fun h ↦ h.le⟩

namespace Ultraposet
section UltrasetProperties
variable {P Q : Type u} [PartialOrder P] [Ultraposet P] [PartialOrder Q] [Ultraposet Q]
/-- On an ultraset (`IsUltraset P`), lax associativity is strict equality:
$\langle f, \langle \mu, \nu \rangle \rangle = \langle f, \mu \rangle \bullet \nu$. -/
theorem ultraprod_kleisliPair_eq (hP : IsUltraset P) {S T : Type u} (f : S → P)
    (μ : T → Ultrafilter S) (ν : Ultrafilter T) :
    ultraprod f (kleisliPair μ ν) = ultraprod (fun t ↦ ultraprod f (μ t)) ν :=
  hP (ultraprod_kleisliPair_le f μ ν)
/-- On an ultraset (`IsUltraset P`), pushforward precomposition holds strictly for every
map $g : W \to S$: $\langle f, g_* \mu \rangle = \langle f \circ g, \mu \rangle$. -/
theorem ultraprod_map_eq (hP : IsUltraset P) {W S : Type u} (f : S → P) (g : W → S)
    (μ : Ultrafilter W) : ultraprod f (μ.map g) = ultraprod (f ∘ g) μ :=
  hP (ultraprod_map_le f g μ)
/-- Every left ultrafunctor into an ultraset `Q` is automatically a strict ultrafunctor. -/
theorem isLeftUltrafunctor_iff_isUltrafunctor_of_isUltraset (hQ : IsUltraset Q) (φ : P → Q) :
    IsLeftUltrafunctor φ ↔ IsUltrafunctor φ :=
  ⟨fun ⟨hm, hl⟩ ↦ ⟨hm, fun f μ ↦ hQ (hl f μ)⟩, fun ⟨hm, hu⟩ ↦ ⟨hm, fun f μ ↦ (hu f μ).le⟩⟩
/-- Every right ultrafunctor into an ultraset `Q` is automatically a strict ultrafunctor. -/
theorem isRightUltrafunctor_iff_isUltrafunctor_of_isUltraset (hQ : IsUltraset Q) (φ : P → Q) :
    IsRightUltrafunctor φ ↔ IsUltrafunctor φ :=
  ⟨fun ⟨hm, hr⟩ ↦ ⟨hm, fun f μ ↦ (hQ (hr f μ)).symm⟩,
    fun ⟨hm, hu⟩ ↦ ⟨hm, fun f μ ↦ (hu f μ).ge⟩⟩
end UltrasetProperties
end Ultraposet

/-- Full subcategory $\mathbf{UltSet}$ of discrete ultraposets (ultrasets) and strict
ultrafunctors between them. -/
structure UltSet : Type (u + 1) where
  /-- Construct a bundled object of `UltSet` from a discrete ultraposet. -/
  of ::
  /-- The underlying carrier type. -/
  carrier : Type u
  /-- The underlying discrete partial order on `carrier`. -/
  [toPartialOrder : PartialOrder carrier]
  /-- The underlying ultraposet structure on `carrier`. -/
  [toUltraposet : Ultraposet carrier]
  /-- Discreteness proof that `≤` coincides with `=` on `carrier`. -/
  isUltraset' : IsUltraset carrier

namespace UltSet
/-- Coercion from `UltSet` to its underlying carrier type. -/
instance instCoeSort : CoeSort UltSet.{u} (Type u) := ⟨UltSet.carrier⟩
attribute [coe] UltSet.carrier
/-- Partial order instance on an object of `UltSet`. -/
instance instPartialOrder (X : UltSet.{u}) : PartialOrder X := X.toPartialOrder
/-- Ultraposet instance on an object of `UltSet`. -/
instance instUltraposet (X : UltSet.{u}) : Ultraposet X := X.toUltraposet
/-- Every bundled object of `UltSet` satisfies `IsUltraset`. -/
theorem isUltraset (X : UltSet.{u}) : IsUltraset X := X.isUltraset'
/-- Underlying carrier of `UltSet.of P hP` is `P`. -/
theorem coe_of (P : Type u) [PartialOrder P] [Ultraposet P] (hP : IsUltraset P) :
    (UltSet.of P hP : Type u) = P := rfl
/-- Morphisms in `UltSet.{u}`: bundled strict ultrafunctors `Ultrafunctor X Y`. -/
@[ext] structure Hom (X Y : UltSet.{u}) : Type u where
  /-- Construct a morphism in `UltSet` from an `Ultrafunctor`. -/
  ofUltrafunctor ::
  /-- The underlying `Ultrafunctor X Y`. -/
  hom : Ultrafunctor X Y
/-- Category structure on `UltSet.{u}`. -/
instance instCategory : Category UltSet.{u} where
  Hom := Hom; id X := ⟨Ultrafunctor.id X⟩; comp f g := ⟨g.hom.comp f.hom⟩
/-- Function-like coercion for morphisms in `UltSet.{u}`. -/
instance Hom.instFunLike (X Y : UltSet.{u}) : FunLike (X ⟶ Y) X Y where
  coe f := f.hom; coe_injective _ _ h := Hom.ext (DFunLike.coe_injective h)
/-- Morphisms in `UltSet.{u}` are monotone (`OrderHomClass`). -/
instance Hom.instOrderHomClass (X Y : UltSet.{u}) : OrderHomClass (X ⟶ Y) X Y where
  map_rel f _ _ hab := f.hom.monotone hab
/-- Pointwise extensionality for morphisms in `UltSet.{u}`. -/
@[ext] theorem ext {X Y : UltSet.{u}} {f g : X ⟶ Y} (h : ∀ x : X, f x = g x) : f = g :=
  DFunLike.ext f g h
@[simp, grind =] lemma coe_hom {X Y : UltSet.{u}} (f : X ⟶ Y) : ⇑f.hom = ⇑f := rfl
@[simp, grind =] lemma hom_id (X : UltSet.{u}) : (𝟙 X : X ⟶ X).hom = Ultrafunctor.id X := rfl
@[simp, grind =] lemma hom_comp {X Y Z : UltSet.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).hom = g.hom.comp f.hom := rfl
@[simp, grind =] lemma id_apply (X : UltSet.{u}) (x : X) : (𝟙 X : X ⟶ X) x = x := rfl
@[simp, grind =] lemma comp_apply {X Y Z : UltSet.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X) :
    (f ≫ g) x = g (f x) := rfl
/-- Full-and-faithful embedding of `UltSet.{u}` into `UltPos.{u}`. -/
def toUltPos : UltSet.{u} ⥤ UltPos.{u} where obj X := UltPos.of X; map f := ⟨f.hom⟩
@[simp, grind =] lemma toUltPos_obj (X : UltSet.{u}) : toUltPos.obj X = UltPos.of X := rfl
@[simp, grind =] lemma toUltPos_map_hom {X Y : UltSet.{u}} (f : X ⟶ Y) :
    (toUltPos.map f).hom = f.hom := rfl
/-- Pointwise evaluation of `UltSet.toUltPos` on a morphism. -/
@[grind =] lemma toUltPos_map_apply {X Y : UltSet.{u}} (f : X ⟶ Y) (x : X) :
    toUltPos.map f x = f x := rfl
/-- Bundled full-faithfulness witness for `UltSet.toUltPos`. -/
def fullyFaithfulToUltPos : toUltPos.{u}.FullyFaithful where preimage g := ⟨g.hom⟩
/-- `UltSet.toUltPos` is full. -/
instance instFullToUltPos : toUltPos.{u}.Full := fullyFaithfulToUltPos.full
/-- `UltSet.toUltPos` is faithful. -/
instance instFaithfulToUltPos : toUltPos.{u}.Faithful := fullyFaithfulToUltPos.faithful
/-- Full-and-faithful embedding of `UltSet.{u}` into `UltLPos.{u}`: every left
ultrafunctor into an ultraset is strictly an ultrafunctor. -/
def toUltLPos : UltSet.{u} ⥤ UltLPos.{u} where
  obj X := UltLPos.of X; map f := ⟨f.hom.toLeftUltrafunctor⟩
@[simp, grind =] lemma toUltLPos_obj (X : UltSet.{u}) : toUltLPos.obj X = UltLPos.of X := rfl
@[simp, grind =] lemma toUltLPos_map_hom {X Y : UltSet.{u}} (f : X ⟶ Y) :
    (toUltLPos.map f).hom = f.hom.toLeftUltrafunctor := rfl
/-- Pointwise evaluation of `UltSet.toUltLPos` on a morphism. -/
@[grind =] lemma toUltLPos_map_apply {X Y : UltSet.{u}} (f : X ⟶ Y) (x : X) :
    toUltLPos.map f x = f x := rfl
/-- Bundled full-faithfulness witness for `UltSet.toUltLPos`. -/
def fullyFaithfulToUltLPos : toUltLPos.{u}.FullyFaithful where
  preimage {X Y} g := ⟨Ultrafunctor.ofIsUltrafunctor g
    ((Ultraposet.isLeftUltrafunctor_iff_isUltrafunctor_of_isUltraset Y.isUltraset g).mp
      g.hom.isLeftUltrafunctor)⟩
/-- `UltSet.toUltLPos` is full. -/
instance instFullToUltLPos : toUltLPos.{u}.Full := fullyFaithfulToUltLPos.full
/-- `UltSet.toUltLPos` is faithful. -/
instance instFaithfulToUltLPos : toUltLPos.{u}.Faithful := fullyFaithfulToUltLPos.faithful
/-- Full-and-faithful embedding of `UltSet.{u}` into `UltRPos.{u}`: every right
ultrafunctor into an ultraset is strictly an ultrafunctor. -/
def toUltRPos : UltSet.{u} ⥤ UltRPos.{u} where
  obj X := UltRPos.of X; map f := ⟨f.hom.toRightUltrafunctor⟩
@[simp, grind =] lemma toUltRPos_obj (X : UltSet.{u}) : toUltRPos.obj X = UltRPos.of X := rfl
@[simp, grind =] lemma toUltRPos_map_hom {X Y : UltSet.{u}} (f : X ⟶ Y) :
    (toUltRPos.map f).hom = f.hom.toRightUltrafunctor := rfl
/-- Pointwise evaluation of `UltSet.toUltRPos` on a morphism. -/
@[grind =] lemma toUltRPos_map_apply {X Y : UltSet.{u}} (f : X ⟶ Y) (x : X) :
    toUltRPos.map f x = f x := rfl
/-- Bundled full-faithfulness witness for `UltSet.toUltRPos`. -/
def fullyFaithfulToUltRPos : toUltRPos.{u}.FullyFaithful where
  preimage {X Y} g := ⟨Ultrafunctor.ofIsUltrafunctor g
    ((Ultraposet.isRightUltrafunctor_iff_isUltrafunctor_of_isUltraset Y.isUltraset g).mp
      g.hom.isRightUltrafunctor)⟩
/-- `UltSet.toUltRPos` is full. -/
instance instFullToUltRPos : toUltRPos.{u}.Full := fullyFaithfulToUltRPos.full
/-- `UltSet.toUltRPos` is faithful. -/
instance instFaithfulToUltRPos : toUltRPos.{u}.Faithful := fullyFaithfulToUltRPos.faithful
end UltSet

/-- Wrapper equipping the ultrafilter space $\beta S$ (`Ultrafilter S`) with its discrete equality
order and monadic Kleisli ultraset structure, without declaring an orphan `PartialOrder` instance
on `Ultrafilter S`. -/
@[ext]
structure BetaUltraset (S : Type u) : Type u where
  /-- Construct an element of `BetaUltraset S` from an ultrafilter on `S`. -/
  ofUltrafilter ::
  /-- The underlying ultrafilter on `S`. -/
  toUltrafilter : Ultrafilter S

namespace BetaUltraset
section Basic
variable {S : Type u}
/-- Canonical equivalence between `BetaUltraset S` and `Ultrafilter S`. -/
def equivUltrafilter (S : Type u) : BetaUltraset S ≃ Ultrafilter S where
  toFun := toUltrafilter; invFun := ofUltrafilter; left_inv _ := rfl; right_inv _ := rfl
/-- Definitional unfolding of `BetaUltraset.equivUltrafilter`. -/
theorem equivUltrafilter_def (S : Type u) :
    equivUltrafilter S = ⟨toUltrafilter, ofUltrafilter, fun _ ↦ rfl, fun _ ↦ rfl⟩ := rfl
@[simp] theorem equivUltrafilter_apply (μ : BetaUltraset S) :
    equivUltrafilter S μ = μ.toUltrafilter := rfl
@[simp] theorem equivUltrafilter_symm_apply (μ : Ultrafilter S) :
    (equivUltrafilter S).symm μ = ofUltrafilter μ := rfl
@[simp] theorem toUltrafilter_ofUltrafilter (μ : Ultrafilter S) :
    (ofUltrafilter μ).toUltrafilter = μ := rfl
@[simp, grind =] theorem ofUltrafilter_toUltrafilter (μ : BetaUltraset S) :
    ofUltrafilter μ.toUltrafilter = μ := rfl
/-- Discrete equality partial order (`x ≤ y ↔ x = y`) on `BetaUltraset S`. -/
instance instPartialOrder : PartialOrder (BetaUltraset S) where
  le x y := x = y; le_refl _ := rfl; le_trans _ _ _ h1 h2 := h1.trans h2; le_antisymm _ _ h _ := h
@[simp, grind =] theorem le_iff_eq {x y : BetaUltraset S} : x ≤ y ↔ x = y := Iff.rfl
/-- `BetaUltraset S` is a discrete poset (`IsUltraset`). -/
theorem isUltraset : IsUltraset (BetaUltraset S) := fun _ _ h ↦ h
/-- Canonical ultraset structure on `BetaUltraset S` with ultraproduct
$\langle \mu, \nu \rangle = \mathrm{kleisliPair}(\mathrm{toUltrafilter} \circ \mu, \nu)$. -/
instance instUltraposet : Ultraposet (BetaUltraset S) where
  ultraprod f ν := ofUltrafilter (kleisliPair (toUltrafilter ∘ f) ν)
  ultraprod_mono {W f g} hfg _ := by
    have hEq : f = g := funext fun w ↦ hfg w; subst hEq; exact le_rfl
  ultraprod_pure f w := BetaUltraset.ext (kleisliPair_pure_right (toUltrafilter ∘ f) w)
  ultraprod_kleisliPair_le f μ ν := by
    rw [le_iff_eq]; exact BetaUltraset.ext (kleisliPair_assoc (toUltrafilter ∘ f) μ ν)
  ultraprod_map_of_injective {W T} f {i} _ ν :=
    BetaUltraset.ext (kleisliPair_map (toUltrafilter ∘ f) i ν)
@[simp, grind =]
theorem toUltrafilter_ultraprod {T : Type u} (f : T → BetaUltraset S) (ν : Ultrafilter T) :
    (Ultraposet.ultraprod f ν).toUltrafilter = kleisliPair (toUltrafilter ∘ f) ν := rfl
/-- Bundled `UltSet` object for $\beta S$. -/
def toUltSet (S : Type u) : UltSet.{u} := UltSet.of (BetaUltraset S) isUltraset
@[simp, grind =] theorem coe_toUltSet (S : Type u) : (toUltSet S : Type u) = BetaUltraset S := rfl
end Basic
end BetaUltraset

namespace Ultraposet
/-- For any ultraposet `P : Type u` and family `f : S → P`, the evaluation map
$\varphi_f := \langle f, - \rangle : \beta S \to P$ is a left ultrafunctor from
`BetaUltraset S` to `P`; this is equivalent to lax associativity on `P`. -/
def evalLeftUltrafunctor {P : Type u} [PartialOrder P] [Ultraposet P] {S : Type u} (f : S → P) :
    LeftUltrafunctor (BetaUltraset S) P where
  toFun μ := ultraprod f μ.toUltrafilter
  monotone' _ _ h := by obtain rfl : _ = _ := h; exact le_rfl
  map_ultraprod_le' {T} μ ν := by
    change ultraprod f (kleisliPair (BetaUltraset.toUltrafilter ∘ μ) ν) ≤
      ultraprod (fun t ↦ ultraprod f (μ t).toUltrafilter) ν
    exact ultraprod_kleisliPair_le f (BetaUltraset.toUltrafilter ∘ μ) ν
/-- Definitional unfolding of `Ultraposet.evalLeftUltrafunctor`. -/
theorem evalLeftUltrafunctor_def {P : Type u} [PartialOrder P] [Ultraposet P] {S : Type u}
    (f : S → P) (μ : BetaUltraset S) : evalLeftUltrafunctor f μ = ultraprod f μ.toUltrafilter :=
  rfl
@[simp, grind =]
theorem evalLeftUltrafunctor_apply {P : Type u} [PartialOrder P] [Ultraposet P] {S : Type u}
    (f : S → P) (μ : BetaUltraset S) : evalLeftUltrafunctor f μ = ultraprod f μ.toUltrafilter :=
  rfl
end Ultraposet

end Papers.arxiv_2304_10956
