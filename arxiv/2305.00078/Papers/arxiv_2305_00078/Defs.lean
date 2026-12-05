module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ibai Aedo, Uwe Grimm, Ian Short, "Forward
   limit sets of semigroups of substitutions", arXiv:2305.00078 (v1),
   https://arxiv.org/abs/2305.00078. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Words.NonErasingSubstitution
public import PaperLib.MeasureTheory.Geometric.LogHausdorffDimension
public import Mathlib.Algebra.Group.Subsemigroup.Operations
public import Mathlib.Combinatorics.Quiver.Path
public import Mathlib.Dynamics.SymbolicDynamics.Basic

/-!
# Core Definitions for Forward Limit Sets of Semigroups of Substitutions

Shared types, predicates, and canonical upstream carrier aliases inside
`namespace Papers.arxiv_2305_00078` for Ibai Aedo, Uwe Grimm, and Ian Short,
*Forward limit sets of semigroups of substitutions* (`arXiv:2305.00078v1`).
-/

public section

namespace Papers.arxiv_2305_00078

open Filter Function Set Topology

/-! ### 1. Canonical Upstream Carrier Aliases -/

/-- Underlying nonempty list of letters of a finite word `w : FreeSemigroup A`. -/
abbrev wordToList {A : Type*} (w : FreeSemigroup A) : List A := Combinatorics.wordToList w
/-- Construct a finite word in `FreeSemigroup A` from a nonempty list `l : List A`. -/
abbrev wordOfList {A : Type*} (l : List A) (hl : l ≠ []) : FreeSemigroup A :=
  Combinatorics.wordOfList l hl
/-- Reversal of a finite nonempty word `w : FreeSemigroup A`. -/
abbrev wordReverse {A : Type*} (w : FreeSemigroup A) : FreeSemigroup A :=
  Combinatorics.wordReverse w
/-- Prefix relation `u <+: v` on finite nonempty words `FreeSemigroup A`. -/
abbrev IsWordPrefix {A : Type*} (u v : FreeSemigroup A) : Prop :=
  Combinatorics.IsWordPrefix u v

/-- Extended word space `A⁺ ∪ A^ℕ` equipped with its complete, compact dyadic ultrametric. -/
abbrev WordExt := Combinatorics.WordExt

namespace WordExt
/-- Embedding of a finite nonempty word into `WordExt A`. -/
abbrev finite {A : Type*} (w : FreeSemigroup A) : WordExt A := Combinatorics.WordExt.finite w
/-- Embedding of a one-sided infinite word into `WordExt A`. -/
abbrev infinite {A : Type*} (x : ℕ → A) : WordExt A := Combinatorics.WordExt.infinite x
/-- Single-letter finite word in `WordExt A`. -/
abbrev ofLetter {A : Type*} (a : A) : WordExt A := Combinatorics.WordExt.ofLetter a
/-- Coordinate `k : ℕ` of an extended word (`none` past the end of a finite word). -/
abbrev coord {A : Type*} (u : WordExt A) (k : ℕ) : Option A := Combinatorics.WordExt.coord u k
/-- First letter (`0`-th coordinate) of an extended word. -/
abbrev firstLetter {A : Type*} (u : WordExt A) : A := Combinatorics.WordExt.firstLetter u
end WordExt

/-- Non-erasing substitution on `A`, defined as a semigroup endomorphism of `FreeSemigroup A`. -/
abbrev Substitution := Combinatorics.Substitution

namespace Substitution
/-- Equivalence between letter assignments `A → FreeSemigroup A` and substitutions on `A`. -/
abbrev ofLetterMap {A : Type*} : (A → FreeSemigroup A) ≃ Substitution A :=
  Combinatorics.Substitution.ofLetterMap
/-- First-letter action `f[a]` of a substitution `f` on `a : A`. -/
abbrev firstLetter {A : Type*} (f : Substitution A) (a : A) : A :=
  Combinatorics.Substitution.firstLetter f a
/-- Action of a substitution `f` on one-sided infinite words `ℕ → A`. -/
noncomputable abbrev actInf {A : Type*} (f : Substitution A) (x : ℕ → A) : ℕ → A :=
  Combinatorics.Substitution.actInf f x
/-- Extended action of a substitution `f` on `WordExt A = A⁺ ∪ A^ℕ`. -/
noncomputable abbrev actExt {A : Type*} (f : Substitution A) : WordExt A → WordExt A :=
  Combinatorics.Substitution.actExt f
/-- Prefix-freeness of a substitution on distinct letters. -/
abbrev IsPrefixFreeOnLetters {A : Type*} (f : Substitution A) : Prop :=
  Combinatorics.Substitution.IsPrefixFreeOnLetters f
/-- Fixed-letter-free predicate `∀ a : A, f (.of a) ≠ .of a` on a substitution. -/
abbrev IsFixedLetterFree {A : Type*} (f : Substitution A) : Prop :=
  Combinatorics.Substitution.IsFixedLetterFree f
end Substitution

/-! ### 2. Substitution Semigroups, Forward Limit Sets, and First-Letter Graphs -/

section LimitSetsAndGraphs
variable {A : Type*}

/-- Canonical semigroup homomorphism evaluating a word over `F : Set (Substitution A)` to a
composite substitution in `Substitution A`. -/
@[expose] def evalSubstWord (F : Set (Substitution A)) : FreeSemigroup F →ₙ* Substitution A :=
  FreeSemigroup.lift Subtype.val
/-- Semigroup orbit `S(Y) = {s(y) : s ∈ S, y ∈ Y}` of a subset `Y ⊆ WordExt A`. -/
@[expose] def semigroupOrbit (S : Subsemigroup (Substitution A)) (Y : Set (WordExt A)) :
    Set (WordExt A) :=
  {v | ∃ s ∈ S, ∃ y ∈ Y, s.actExt y = v}
/-- Semigroup orbit `S(X) = {s(x) : s ∈ S, x ∈ X}` of a subset `X ⊆ (ℕ → A)`. -/
@[expose] def semigroupInfOrbit (S : Subsemigroup (Substitution A)) (X : Set (ℕ → A)) :
    Set (ℕ → A) :=
  {y | ∃ s ∈ S, ∃ x ∈ X, s.actInf x = y}
/-- Orbit `S(B)` of a subset of letters `B ⊆ A` inside `WordExt A`. -/
@[expose] def letterOrbit (S : Subsemigroup (Substitution A)) (B : Set A) : Set (WordExt A) :=
  semigroupOrbit S (WordExt.ofLetter '' B)
/-- Forward limit set `Λ(B) = closure (S(B)) \ S(B)` of `B ⊆ A` in `WordExt A`. -/
@[expose] noncomputable def forwardLimitSetOf (S : Subsemigroup (Substitution A)) (B : Set A) :
    Set (WordExt A) :=
  closure (letterOrbit S B) \ letterOrbit S B
/-- Full forward limit set `Λ = Λ(A)` of a substitution semigroup `S` inside `WordExt A`. -/
@[expose] noncomputable def forwardLimitSet (S : Subsemigroup (Substitution A)) :
    Set (WordExt A) :=
  forwardLimitSetOf S univ
/-- Infinite-word presentation of the forward limit set `Λ(B)` inside `ℕ → A`. -/
@[expose] noncomputable def infForwardLimitSetOf (S : Subsemigroup (Substitution A))
    (B : Set A) : Set (ℕ → A) :=
  WordExt.infinite ⁻¹' forwardLimitSetOf S B
/-- Infinite-word presentation of the full forward limit set `Λ` inside `ℕ → A`. -/
@[expose] noncomputable def infForwardLimitSet (S : Subsemigroup (Substitution A)) :
    Set (ℕ → A) :=
  WordExt.infinite ⁻¹' forwardLimitSet S
/-- Forward `S`-invariance of `X ⊆ (ℕ → A)` under the infinite-word substitution action. -/
@[expose] def IsSemigroupInvariant (S : Subsemigroup (Substitution A)) (X : Set (ℕ → A)) :
    Prop :=
  ∀ g ∈ S, ∀ x ∈ X, g.actInf x ∈ X
/-- Strong `S`-invariance `S(X) = X` of `X ⊆ (ℕ → A)` under infinite-word substitution action. -/
@[expose] def IsStronglySemigroupInvariant (S : Subsemigroup (Substitution A))
    (X : Set (ℕ → A)) : Prop :=
  semigroupInfOrbit S X = X
/-- Minimal nonempty closed `S`-invariant subset of `ℕ → A`. -/
@[expose] def IsMinimalClosedSemigroupInvariant [TopologicalSpace A]
    (S : Subsemigroup (Substitution A)) (X : Set (ℕ → A)) : Prop :=
  X.Nonempty ∧ IsClosed X ∧ IsSemigroupInvariant S X ∧
    ∀ Y : Set (ℕ → A), Y.Nonempty → IsClosed Y → IsSemigroupInvariant S Y → Y ⊆ X → Y = X
/-- Set `π₁(X) = {x 0 : x ∈ X}` of initial letters of a collection `X` of infinite words. -/
@[expose] def firstLettersInf (X : Set (ℕ → A)) : Set A := (fun x ↦ x 0) '' X
/-- Set `π₁(Y) = {u.firstLetter : u ∈ Y}` of initial letters of `Y ⊆ WordExt A`. -/
@[expose] def firstLettersExt (Y : Set (WordExt A)) : Set A := WordExt.firstLetter '' Y
/-- Vertex type of the first-letter directed graph `G_F` of `F : Set (Substitution A)`. -/
@[ext, nolint unusedArguments]
structure FirstLetterVertex (F : Set (Substitution A)) where
  /-- Construct a vertex of `G_F` from a letter of `A`. -/
  ofLetter ::
  /-- Underlying letter of `A`. -/
  toLetter : A
/-- Directed edges of `G_F`: for `f ∈ F`, an arrow from `u` to `v` whenever `f[u] = v`. -/
instance instQuiverFirstLetterVertex (F : Set (Substitution A)) :
    Quiver (FirstLetterVertex F) where
  Hom u v := {f : Substitution A // f ∈ F ∧ f.firstLetter u.toLetter = v.toLetter}
/-- Existence of a nonempty directed walk in `G_F` from letter `a` to letter `b`. -/
@[expose] def HasFirstLetterWalk (F : Set (Substitution A)) (a b : A) : Prop :=
  ∃ p : Quiver.Path (V := FirstLetterVertex F) ⟨a⟩ ⟨b⟩, 0 < p.length
/-- Strong connectivity of two letters `a` and `b` in `G_F`. -/
@[expose] def FirstLetterStronglyConnected (F : Set (Substitution A)) (a b : A) : Prop :=
  HasFirstLetterWalk F a b ∧ HasFirstLetterWalk F b a
/-- Set `A₀` of recurrent vertices of `G_F`. -/
@[expose] def firstLetterRecurrentVertices (F : Set (Substitution A)) : Set A :=
  {a : A | FirstLetterStronglyConnected F a a}
/-- Predicate identifying a strongly connected component `C` of `G_F`. -/
@[expose] def IsFirstLetterSCC (F : Set (Substitution A)) (C : Set A) : Prop :=
  ∃ a ∈ firstLetterRecurrentVertices F,
    C = {b ∈ firstLetterRecurrentVertices F | FirstLetterStronglyConnected F a b}
/-- Terminal strongly connected component of `G_F`: an SCC closed under outgoing walks. -/
@[expose] def IsTerminalFirstLetterSCC (F : Set (Substitution A)) (C : Set A) : Prop :=
  IsFirstLetterSCC F C ∧ ∀ a ∈ C, ∀ b : A, HasFirstLetterWalk F a b → b ∈ C

end LimitSetsAndGraphs

/-! ### 3. Fixed-Letter-Free Semigroups, s-Adic Limits, Fixed Points, Dimension, and Hulls -/

section FurtherDefinitions
variable {A : Type*}

/-- A substitution semigroup `S` is fixed-letter-free if every `f ∈ S` is fixed-letter-free. -/
@[expose] def IsFixedLetterFreeSemigroup (S : Subsemigroup (Substitution A)) : Prop :=
  ∀ f ∈ S, f.IsFixedLetterFree
/-- Minimum length of `evalSubstWord F w (.of a)` over words `w : FreeSemigroup F` of length
`n + 1`. -/
@[expose] noncomputable def minWordImageLength (F : Set (Substitution A)) (n : ℕ) (a : A) : ℕ :=
  sInf ((fun w : {w : FreeSemigroup F // w.length = n + 1} ↦
    (evalSubstWord F w.1 (.of a)).length) '' univ)
/-- Left-to-right prefix composition `f 0 * f 1 * ... * f n` of a sequence of substitutions. -/
@[expose] def prefixComp (f : ℕ → Substitution A) : ℕ → Substitution A
  | 0 => f 0
  | n + 1 => prefixComp f n * f (n + 1)
/-- An infinite word `x : ℕ → A` is an s-adic limit of `F` if `(prefixComp f n).actExt
(.ofLetter (a n)) → .infinite x` for some sequences `f` in `F` and `a` in `A`. -/
@[expose] def IsSAdicLimit (F : Set (Substitution A)) (x : ℕ → A) : Prop :=
  ∃ (f : ℕ → Substitution A) (a : ℕ → A), (∀ n, f n ∈ F) ∧
    Tendsto (fun n ↦ (prefixComp f n).actExt (.ofLetter (a n))) atTop (𝓝 (.infinite x))
/-- Set of all s-adic limits of a family of substitutions `F : Set (Substitution A)`. -/
@[expose] def sAdicLimitSet (F : Set (Substitution A)) : Set (ℕ → A) := {x | IsSAdicLimit F x}
/-- Set `fix(S)` of finite or infinite fixed points in `WordExt A` of substitutions in `S`. -/
@[expose] def semigroupFixedPoints (S : Subsemigroup (Substitution A)) : Set (WordExt A) :=
  {u | ∃ f ∈ S, f.actExt u = u}
/-- Set of one-sided infinite fixed points in `ℕ → A` of substitutions in `S`. -/
@[expose] def semigroupInfFixedPoints (S : Subsemigroup (Substitution A)) : Set (ℕ → A) :=
  {x | ∃ f ∈ S, f.actInf x = x}
/-- Subset `Σ(a) ⊆ forwardLimitSet S` of infinite words starting with `a` obtained as limits of
`(prefixComp g n).actExt (.ofLetter a)` for sequences `g` in `S`. -/
@[expose] def sigmaSet (S : Subsemigroup (Substitution A)) (a : A) : Set (WordExt A) :=
  {u | ∃ x : ℕ → A, u = .infinite x ∧ x 0 = a ∧ ∃ g : ℕ → Substitution A, (∀ n, g n ∈ S) ∧
    Tendsto (fun n ↦ (prefixComp g n).actExt (.ofLetter a)) atTop (𝓝 (.infinite x))}
/-- Minimum word length `(f (.of a)).length` among all substitutions `f ∈ F` and letters `a : A`. -/
@[expose] noncomputable def substSetLength (F : Set (Substitution A)) : ℕ :=
  sInf {n : ℕ | ∃ f ∈ F, ∃ a : A, (f (.of a)).length = n}
/-- Substitution cylinder `X(w, a) ⊆ (ℕ → A)` consisting of all infinite words with prefix
`evalSubstWord F w (.of a)`. -/
@[expose] def substCylinder (F : Set (Substitution A)) (w : FreeSemigroup F) (a : A) :
    Set (ℕ → A) :=
  PiNat.wordCylinder (wordToList (evalSubstWord F w (.of a)))
/-- Hull `Ω(a) = closure (⋃ n, σ^[n] '' Λ(a))` of a letter `a : A` for `S` inside `ℕ → A`. -/
@[expose] noncomputable def semigroupHullOf [TopologicalSpace A] (S : Subsemigroup (Substitution A))
    (a : A) : Set (ℕ → A) :=
  closure (⋃ n : ℕ, (SymbolicDynamics.FullShift.shift 1)^[n] '' infForwardLimitSetOf S {a})
/-- Hull `Ω = ⋃ a, Ω(a)` of a substitution semigroup `S` inside `ℕ → A`. -/
@[expose] noncomputable def semigroupHull [TopologicalSpace A] (S : Subsemigroup (Substitution A)) :
    Set (ℕ → A) :=
  ⋃ a : A, semigroupHullOf S a
/-- Forward shift invariance `σ(X) ⊆ X` of `X ⊆ (ℕ → A)` under the unit left shift. -/
@[expose] def IsShiftInvariant (X : Set (ℕ → A)) : Prop :=
  SymbolicDynamics.FullShift.shift 1 '' X ⊆ X
/-- Irreducibility of a substitution semigroup `S`: for all `a, b : A`, some `f ∈ S` satisfies
`b ∈ wordToList (f (.of a))`. -/
@[expose] def IsIrreducibleSemigroup (S : Subsemigroup (Substitution A)) : Prop :=
  ∀ a b : A, ∃ f ∈ S, b ∈ wordToList (f (.of a))

end FurtherDefinitions

end Papers.arxiv_2305_00078
