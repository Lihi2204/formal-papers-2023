module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William H. Wheeler, "Unlimited Category
   Theories for Mathematics are Inconsistent: A Discussion of Michael Ernst's "The Prospects for
   Unlimited Category Theory: Doing What Remains to be Done"", arXiv:2301.10952,
   https://arxiv.org/abs/2301.10952v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Category.Cat
public import Mathlib.CategoryTheory.Category.ReflQuiv
public import Mathlib.CategoryTheory.Functor.FullyFaithful
public import Mathlib.SetTheory.ZFC.Basic

/-!
# Cantor's Diagonal Theorem for Sets and Feferman's Requirement (R3)

This module formalizes the set-theoretic diagonal argument against a universal set in Mathlib's
cumulative-hierarchy `ZFSet` model, together with Solomon Feferman's collection-theoretic
requirement `(R3)` for unlimited category theories and the internal categories and internal
reflexive directed graphs supported by an extensional universe of collections, in Lean with
standard axioms.

## Main declarations

* `Papers.arxiv_2301_10952.zeroZF`, `Papers.arxiv_2301_10952.oneZF`,
  `Papers.arxiv_2301_10952.twoZF`: $0 = \emptyset$, $1 = \{\emptyset\}$, and $2 = \{0, 1\}$ in
  `ZFSet`.
* `Papers.arxiv_2301_10952.evalZF`, `Papers.arxiv_2301_10952.mkZFFun`,
  `Papers.arxiv_2301_10952.charFunZF`: evaluation, graph construction, and characteristic
  functions $\chi_C \in 2^S$ in `ZFSet`.
* `Papers.arxiv_2301_10952.cantorDiagSet`,
  `Papers.arxiv_2301_10952.cantor_step1_not_surjective`: Cantor's diagonal subset
  $A = \{x \in S \mid (f(x))(x) = 0\}$ and non-surjectivity of any $f \in (2^S)^S$.
* `Papers.arxiv_2301_10952.charAllMapZF`, `Papers.arxiv_2301_10952.cantor_step2_surjective`:
  the characteristic assignment $F(x) = \chi_x$ and its surjectivity onto $2^S$ under a universal
  set $S$.
* `Papers.arxiv_2301_10952.noSetOfAllSets`: there is no `ZFSet` containing every `ZFSet`.
* `Papers.arxiv_2301_10952.HasFefermanR3`: Feferman's requirement `(R3)` on `(V : Type u)` with
  `[SetLike V V]`, instantiated unconditionally on `ZFSet` by
  `Papers.arxiv_2301_10952.instHasFefermanR3ZFSet`.
* `Papers.arxiv_2301_10952.exists_sep_of_hasFefermanR3`, `Papers.arxiv_2301_10952.sepV`:
  derivation of arbitrary subset separation purely from `HasFefermanR3`.
* `Papers.arxiv_2301_10952.quotientV`, `Papers.arxiv_2301_10952.mem_quotientV`,
  `Papers.arxiv_2301_10952.exists_quotientProj_of_hasFefermanR3`: quotient collections $A / r$
  and realization of Feferman's 2013 canonical quotient projection $p : A \to A / r$ as a
  Kuratowski function graph in `V`.
* `Papers.arxiv_2301_10952.noUniversalCollection_of_hasFefermanR3`: impossibility of a universal
  collection in any extensional universe `(V : Type u) [SetLike V V] [HasFefermanR3 V]`.
* `Papers.arxiv_2301_10952.InternalCat`, `Papers.arxiv_2301_10952.InternalRGraph`: internal
  categories and internal reflexive directed graphs in `V`, with fully faithful realization
  functors into `CategoryTheory.Cat` and `CategoryTheory.ReflQuiv`.

## Source correspondence

* Section 1, requirement `(R3)` (`Ernst.tex`, lines 126–139): `HasFefermanR3`,
  `exists_sep_of_hasFefermanR3`, `quotientV`, `mem_quotientV`,
  `exists_quotientProj_of_hasFefermanR3`, `instHasFefermanR3ZFSet`.
* Subsection 2.1, Theorem 2.2 (`Ernst.tex`, lines 168–201): `zeroZF`, `oneZF`,
  `twoZF`, `charFunZF`, `cantorDiagSet`, `cantor_step1_not_surjective`, `charAllMapZF`,
  `cantor_step2_surjective`, `noSetOfAllSets`, `noUniversalCollection_of_hasFefermanR3`.
* Subsection 2.2, Definition 2.3 and Definition 2.4 (`Ernst.tex`, lines 212–245):
  `InternalRGraph`, `InternalRGraphHom`, `InternalCat`, `InternalFunctor`.

## Formalization Notes

Because `Ernst.tex` (`arXiv:2301.10952v1`, Section 1, lines 126–139) states Feferman's
requirement `(R3)` informally in prose without specifying a syntactic first-order language or
proof calculus, `HasFefermanR3` formalizes `(R3)` semantically on an extensional universe of
collections `(V : Type u) [SetLike V V]` with closure under natural numbers, pairing, Boolean
operations, function collections `B^A`, arbitrary unions/nonempty intersections, indexed
products, and quotients by equivalence relations. Its non-vacuity is witnessed unconditionally
by `instHasFefermanR3ZFSet`.
-/

public section

namespace Papers.arxiv_2301_10952

open CategoryTheory

universe u

/-! ### Subsection 2.1: No set of all sets in `ZFSet` -/

/-- The set $0 = \emptyset$ in `ZFSet`. -/
def zeroZF : ZFSet.{u} := ∅

/-- The set $1 = \{\emptyset\}$ in `ZFSet`. -/
def oneZF : ZFSet.{u} := {∅}

/-- The two-element set $2 = \{0, 1\} = \{\emptyset, \{\emptyset\}\}$ in `ZFSet`. -/
def twoZF : ZFSet.{u} := {zeroZF, oneZF}

/-- Unfolding lemma for `zeroZF`. -/
theorem zeroZF_def : zeroZF.{u} = (∅ : ZFSet.{u}) := by rfl

/-- Unfolding lemma for `oneZF`. -/
theorem oneZF_def : oneZF.{u} = ({∅} : ZFSet.{u}) := by rfl

/-- Unfolding lemma for `twoZF`. -/
theorem twoZF_def : twoZF.{u} = ({zeroZF, oneZF} : ZFSet.{u}) := by rfl

/-- The sets $0 = \emptyset$ and $1 = \{\emptyset\}$ in `ZFSet` are distinct. -/
theorem zeroZF_ne_oneZF : (zeroZF.{u} : ZFSet.{u}) ≠ oneZF.{u} := by
  intro h
  have hmem : (∅ : ZFSet.{u}) ∈ zeroZF.{u} := by rw [h, oneZF_def, ZFSet.mem_singleton]
  exact ZFSet.notMem_empty ∅ hmem

/-- The set $0$ belongs to $2 = \{0, 1\}$. -/
@[simp]
theorem zeroZF_mem_twoZF : zeroZF.{u} ∈ twoZF.{u} := by simp [twoZF_def]

/-- The set $1$ belongs to $2 = \{0, 1\}$. -/
@[simp]
theorem oneZF_mem_twoZF : oneZF.{u} ∈ twoZF.{u} := by simp [twoZF_def]

/-- Membership in $2 = \{0, 1\}$ means equality with $0$ or $1$. -/
@[grind =]
theorem mem_twoZF_iff {x : ZFSet.{u}} : x ∈ twoZF.{u} ↔ x = zeroZF.{u} ∨ x = oneZF.{u} := by
  simp [twoZF_def]

/-- Set-theoretic evaluation of a function graph `f` at `x` in `ZFSet`: returns the unique `y` with
`ZFSet.pair x y ∈ f` when such a unique `y` exists, and `∅` otherwise. -/
noncomputable def evalZF (f x : ZFSet.{u}) : ZFSet.{u} := by
  classical
  exact if h : ∃! y : ZFSet.{u}, ZFSet.pair x y ∈ f then h.choose else ∅

/-- If `f ∈ ZFSet.funs A B` and `x ∈ A`, then `(x, evalZF f x) ∈ f`. -/
theorem pair_evalZF_mem {A B f x : ZFSet.{u}} (hf : f ∈ ZFSet.funs A B) (hx : x ∈ A) :
    ZFSet.pair x (evalZF f x) ∈ f := by
  have hex : ∃! y : ZFSet.{u}, ZFSet.pair x y ∈ f := (ZFSet.mem_funs.mp hf).2 x hx
  unfold evalZF
  rw [dite_eq_left hex]
  exact hex.choose_spec.1

/-- Evaluating `f ∈ ZFSet.funs A B` at `x ∈ A` produces an element of `B`. -/
theorem evalZF_mem_codomain {A B f x : ZFSet.{u}} (hf : f ∈ ZFSet.funs A B) (hx : x ∈ A) :
    evalZF f x ∈ B :=
  (ZFSet.pair_mem_prod.mp ((ZFSet.mem_funs.mp hf).1 (pair_evalZF_mem hf hx))).2

/-- For `f ∈ ZFSet.funs A B` and `x ∈ A`, `evalZF f x = y` holds iff `(x, y) ∈ f`. -/
theorem evalZF_eq_iff {A B f x y : ZFSet.{u}} (hf : f ∈ ZFSet.funs A B) (hx : x ∈ A) :
    evalZF f x = y ↔ ZFSet.pair x y ∈ f := by
  refine ⟨fun h ↦ h ▸ pair_evalZF_mem hf hx, fun hy ↦ ?_⟩
  obtain ⟨_, _, hwu⟩ := (ZFSet.mem_funs.mp hf).2 x hx
  exact (hwu _ (pair_evalZF_mem hf hx)).trans (hwu y hy).symm

/-- Function extensionality for function graphs in `ZFSet.funs A B`. -/
theorem funs_ext {A B f g : ZFSet.{u}} (hf : f ∈ ZFSet.funs A B) (hg : g ∈ ZFSet.funs A B)
    (hfg : ∀ x ∈ A, evalZF f x = evalZF g x) : f = g := by
  ext z
  refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
  · obtain ⟨a, ha, b, _, rfl⟩ := ZFSet.mem_prod.mp ((ZFSet.mem_funs.mp hf).1 hz)
    exact (evalZF_eq_iff hg ha).mp ((hfg a ha).symm.trans ((evalZF_eq_iff hf ha).mpr hz))
  · obtain ⟨a, ha, b, _, rfl⟩ := ZFSet.mem_prod.mp ((ZFSet.mem_funs.mp hg).1 hz)
    exact (evalZF_eq_iff hf ha).mp ((hfg a ha).trans ((evalZF_eq_iff hg ha).mpr hz))

/-- Graph in `ZFSet` on domain `A` associated with `F : ZFSet.{u} → ZFSet.{u}`. -/
noncomputable def mkZFFun (A : ZFSet.{u}) (F : ZFSet.{u} → ZFSet.{u}) : ZFSet.{u} :=
  @ZFSet.map F (Classical.allZFSetDefinable _) A

/-- If `F` maps `A` into `B`, then `mkZFFun A F ∈ ZFSet.funs A B`. -/
theorem mkZFFun_mem_funs {A B : ZFSet.{u}} {F : ZFSet.{u} → ZFSet.{u}}
    (hF : ∀ x ∈ A, F x ∈ B) : mkZFFun A F ∈ ZFSet.funs A B :=
  ZFSet.mem_funs.mpr ((@ZFSet.map_isFunc F (Classical.allZFSetDefinable _) A B).mpr hF)

/-- Evaluating `mkZFFun A F` at `x ∈ A` recovers `F x`. -/
@[simp, grind =]
theorem evalZF_mkZFFun {A x : ZFSet.{u}} (F : ZFSet.{u} → ZFSet.{u}) (hx : x ∈ A) :
    evalZF (mkZFFun A F) x = F x := by
  let inst : ZFSet.Definable₁ F := Classical.allZFSetDefinable _
  have hmem : mkZFFun A F ∈ ZFSet.funs A (@ZFSet.image F inst A) :=
    mkZFFun_mem_funs fun z hz ↦ @ZFSet.image.mk F inst A z hz
  exact (evalZF_eq_iff hmem hx).mpr ((@ZFSet.mem_map F inst A _).mpr ⟨x, hx, rfl⟩)

/-- Characteristic function $\chi_C \in 2^S$ of `C` on domain `S`. -/
noncomputable def charFunZF (S C : ZFSet.{u}) : ZFSet.{u} := by
  classical
  exact mkZFFun S (fun x ↦ if x ∈ C then oneZF else zeroZF)

/-- `charFunZF S C` belongs to `ZFSet.funs S twoZF`. -/
theorem charFunZF_mem_funs (S C : ZFSet.{u}) : charFunZF S C ∈ ZFSet.funs S twoZF := by
  classical
  refine mkZFFun_mem_funs fun x _ ↦ ?_
  by_cases h : x ∈ C
  · rw [ite_eq_left h]; exact oneZF_mem_twoZF
  · rw [ite_eq_right h]; exact zeroZF_mem_twoZF

/-- Characteristic function evaluation when `x ∈ C`. -/
theorem evalZF_charFunZF_of_mem {S C x : ZFSet.{u}} (hx : x ∈ S) (hC : x ∈ C) :
    evalZF (charFunZF S C) x = oneZF := by
  classical
  unfold charFunZF
  rw [evalZF_mkZFFun _ hx]
  exact ite_eq_left hC

/-- Characteristic function evaluation when `x ∉ C`. -/
theorem evalZF_charFunZF_of_notMem {S C x : ZFSet.{u}} (hx : x ∈ S) (hC : x ∉ C) :
    evalZF (charFunZF S C) x = zeroZF := by
  classical
  unfold charFunZF
  rw [evalZF_mkZFFun _ hx]
  exact ite_eq_right hC

/-- On `x ∈ S`, `charFunZF S C` evaluates to `oneZF` iff `x ∈ C`. -/
@[simp, grind =]
theorem evalZF_charFunZF_eq_oneZF_iff {S C x : ZFSet.{u}} (hx : x ∈ S) :
    evalZF (charFunZF S C) x = oneZF ↔ x ∈ C := by
  by_cases hC : x ∈ C
  · simp [evalZF_charFunZF_of_mem hx hC, hC]
  · simp [evalZF_charFunZF_of_notMem hx hC, hC, zeroZF_ne_oneZF]

/-- On `x ∈ S`, `charFunZF S C` evaluates to `zeroZF` iff `x ∉ C`. -/
@[simp, grind =]
theorem evalZF_charFunZF_eq_zeroZF_iff {S C x : ZFSet.{u}} (hx : x ∈ S) :
    evalZF (charFunZF S C) x = zeroZF ↔ x ∉ C := by
  by_cases hC : x ∈ C
  · simp [evalZF_charFunZF_of_mem hx hC, hC, zeroZF_ne_oneZF.symm]
  · simp [evalZF_charFunZF_of_notMem hx hC, hC]

/-- Cantor's diagonal subset $A = \{x \in S \mid (f(x))(x) = 0\}$. -/
noncomputable def cantorDiagSet (S f : ZFSet.{u}) : ZFSet.{u} :=
  S.sep (fun x ↦ evalZF (evalZF f x) x = zeroZF)

/-- Unfolding lemma for `cantorDiagSet`. -/
theorem cantorDiagSet_def (S f : ZFSet.{u}) :
    cantorDiagSet S f = S.sep (fun x ↦ evalZF (evalZF f x) x = zeroZF) := by rfl

/-- Membership in `cantorDiagSet S f` holds iff `x ∈ S` and `(f(x))(x) = 0`. -/
@[simp, grind =]
theorem mem_cantorDiagSet_iff {S f x : ZFSet.{u}} :
    x ∈ cantorDiagSet S f ↔ x ∈ S ∧ evalZF (evalZF f x) x = zeroZF :=
  ZFSet.mem_sep

/-- Step 1 of Cantor's diagonal proof on `ZFSet`: if `S` contains all sets and $f : S \to 2^S$,
then $A = \{x \in S \mid (f(x))(x) = 0\}$ belongs to $S$, $\chi_A \in 2^S$, and no $B \in S$
satisfies $f(B) = \chi_A$. -/
theorem cantor_step1_not_surjective {S f : ZFSet.{u}} (hS : ∀ x : ZFSet.{u}, x ∈ S)
    (hf : f ∈ ZFSet.funs S (ZFSet.funs S twoZF)) :
    cantorDiagSet S f ∈ S ∧
      charFunZF S (cantorDiagSet S f) ∈ ZFSet.funs S twoZF ∧
      ¬ ∃ B ∈ S, evalZF f B = charFunZF S (cantorDiagSet S f) := by
  refine ⟨hS (cantorDiagSet S f), charFunZF_mem_funs S (cantorDiagSet S f), ?_⟩
  rintro ⟨B, hBS, hB⟩
  have hdom : evalZF (evalZF f B) B ∈ twoZF :=
    evalZF_mem_codomain (evalZF_mem_codomain hf hBS) hBS
  have hiff : evalZF (charFunZF S (cantorDiagSet S f)) B = oneZF ↔
      evalZF (charFunZF S (cantorDiagSet S f)) B = zeroZF := by
    calc
      evalZF (charFunZF S (cantorDiagSet S f)) B = oneZF
        ↔ B ∈ cantorDiagSet S f := evalZF_charFunZF_eq_oneZF_iff hBS
      _ ↔ B ∈ S ∧ evalZF (evalZF f B) B = zeroZF := mem_cantorDiagSet_iff
      _ ↔ evalZF (evalZF f B) B = zeroZF := and_iff_right hBS
      _ ↔ evalZF (charFunZF S (cantorDiagSet S f)) B = zeroZF := by
        refine ⟨fun h0 ↦ hB ▸ h0, fun h0 ↦ ?_⟩
        rcases mem_twoZF_iff.mp hdom with hz | ho
        · exact hz
        · exact False.elim (zeroZF_ne_oneZF (h0.symm.trans (hB ▸ ho)))
  by_cases hmem : B ∈ cantorDiagSet S f
  · have hone := (evalZF_charFunZF_eq_oneZF_iff hBS).mpr hmem
    exact zeroZF_ne_oneZF ((hiff.mp hone).symm.trans hone)
  · have hzero := (evalZF_charFunZF_eq_zeroZF_iff hBS).mpr hmem
    exact zeroZF_ne_oneZF (hzero.symm.trans (hiff.mpr hzero))

/-- Assignment $F : S \to 2^S$ sending each $x \in S$ to $\chi_x$. -/
noncomputable def charAllMapZF (S : ZFSet.{u}) : ZFSet.{u} :=
  mkZFFun S (charFunZF S)

/-- Unfolding lemma for `charAllMapZF`. -/
theorem charAllMapZF_def (S : ZFSet.{u}) : charAllMapZF S = mkZFFun S (charFunZF S) := by rfl

/-- Step 2 of the universal-set contradiction on `ZFSet`: if `S` contains all sets, then
`charAllMapZF S ∈ (2^S)^S` and every $g \in 2^S$ equals $F(\{x \in S \mid g(x) = 1\})$. -/
theorem cantor_step2_surjective {S : ZFSet.{u}} (hS : ∀ x : ZFSet.{u}, x ∈ S) :
    charAllMapZF S ∈ ZFSet.funs S (ZFSet.funs S twoZF) ∧
      ∀ g ∈ ZFSet.funs S twoZF, ∃ C ∈ S, evalZF (charAllMapZF S) C = g := by
  refine ⟨mkZFFun_mem_funs fun x _ ↦ charFunZF_mem_funs S x, fun g hg ↦ ?_⟩
  let C : ZFSet.{u} := S.sep (fun x ↦ evalZF g x = oneZF)
  refine ⟨C, hS C, ?_⟩
  rw [charAllMapZF_def, evalZF_mkZFFun _ (hS C)]
  refine funs_ext (charFunZF_mem_funs S C) hg fun x hx ↦ ?_
  rcases mem_twoZF_iff.mp (evalZF_mem_codomain hg hx) with h0 | h1
  · rw [evalZF_charFunZF_of_notMem hx (by simp [C, hx, h0, zeroZF_ne_oneZF]), h0]
  · rw [evalZF_charFunZF_of_mem hx (by simp [C, hx, h1]), h1]

/-- There is no set of all sets in `ZFSet`: no `S : ZFSet.{u}` contains every `x : ZFSet.{u}`. -/
theorem noSetOfAllSets : ¬ ∃ S : ZFSet.{u}, ∀ x : ZFSet.{u}, x ∈ S := by
  rintro ⟨S, hS⟩
  obtain ⟨hF, hsurj⟩ := cantor_step2_surjective hS
  obtain ⟨_, hchi, hnot⟩ := cantor_step1_not_surjective hS hF
  exact hnot (hsurj (charFunZF S (cantorDiagSet S (charAllMapZF S))) hchi)

/-! ### Section 1: Feferman's requirement `(R3)` on extensional universes of collections -/

/-- Solomon Feferman's requirement `(R3)` on an extensional universe of collections
`(V : Type u) [SetLike V V]`: closure under a natural-numbers object with Peano induction,
unordered pairs, Kuratowski ordered pairs, binary unions, binary intersections, set differences,
Cartesian products, function collections, arbitrary unions, nonempty intersections, indexed
Cartesian products, and quotients by equivalence relations. -/
class HasFefermanR3 (V : Type u) [SetLike V V] : Prop where
  /-- Existence of a natural-numbers collection `N` with zero, injective successor, and
  induction. -/
  exists_nat :
    ∃ N zero : V, ∃ succ : V → V,
      zero ∈ N ∧
      (∀ x ∈ N, succ x ∈ N ∧ succ x ≠ zero) ∧
      Set.InjOn succ (N : Set V) ∧
      ∀ P : V → Prop, P zero → (∀ x ∈ N, P x → P (succ x)) → ∀ x ∈ N, P x
  /-- Existence of unordered pairs `{a, b}`. -/
  exists_upair : ∀ a b : V, ∃ p : V, ∀ x : V, x ∈ p ↔ x = a ∨ x = b
  /-- Existence of Kuratowski ordered pairs `{{a}, {a, b}}`. -/
  exists_kpair :
    ∀ a b : V, ∃ p : V, ∀ x : V,
      x ∈ p ↔ (∀ z : V, z ∈ x ↔ z = a) ∨ (∀ z : V, z ∈ x ↔ z = a ∨ z = b)
  /-- Existence of binary unions `A ∪ B`. -/
  exists_union : ∀ A B : V, ∃ C : V, ∀ x : V, x ∈ C ↔ x ∈ A ∨ x ∈ B
  /-- Existence of binary intersections `A ∩ B`. -/
  exists_inter : ∀ A B : V, ∃ C : V, ∀ x : V, x ∈ C ↔ x ∈ A ∧ x ∈ B
  /-- Existence of set differences `A \ B`. -/
  exists_sdiff : ∀ A B : V, ∃ C : V, ∀ x : V, x ∈ C ↔ x ∈ A ∧ x ∉ B
  /-- Existence of Cartesian products `A × B` of Kuratowski ordered pairs. -/
  exists_prod :
    ∀ A B : V, ∃ P : V, ∀ z : V, z ∈ P ↔
      ∃ a ∈ A, ∃ b ∈ B, ∀ x : V,
        x ∈ z ↔ (∀ w : V, w ∈ x ↔ w = a) ∨ (∀ w : V, w ∈ x ↔ w = a ∨ w = b)
  /-- Existence of function collections `B^A` representing maps `↥A → ↥B` by Kuratowski graphs. -/
  exists_funs :
    ∀ A B : V, ∃ F : V,
      (∀ f ∈ F, ∀ z ∈ f, ∃ a ∈ A, ∃ b ∈ B, ∀ x : V,
        x ∈ z ↔ (∀ w : V, w ∈ x ↔ w = a) ∨ (∀ w : V, w ∈ x ↔ w = a ∨ w = b)) ∧
      ∀ g : ↥A → ↥B, ∃ f ∈ F, ∀ (a : ↥A) (b : V),
        (∃ p ∈ f, ∀ x : V,
          x ∈ p ↔ (∀ w : V, w ∈ x ↔ w = a.1) ∨ (∀ w : V, w ∈ x ↔ w = a.1 ∨ w = b)) ↔
          b = (g a).1
  /-- Existence of arbitrary unions `⋃ A`. -/
  exists_sUnion : ∀ A : V, ∃ U : V, ∀ x : V, x ∈ U ↔ ∃ B ∈ A, x ∈ B
  /-- Existence of intersections `⋂ A` of nonempty collections `A`. -/
  exists_sInter : ∀ A : V, (A : Set V).Nonempty → ∃ I : V, ∀ x : V, x ∈ I ↔ ∀ B ∈ A, x ∈ B
  /-- Existence of indexed Cartesian products `∏_{a ∈ A} B a` containing dependent section
  graphs. -/
  exists_pi :
    ∀ (A : V) (B : ↥A → V), ∃ P : V,
      ∀ g : (a : ↥A) → ↥(B a), ∃ f ∈ P, ∀ (a : ↥A) (b : V),
        (∃ p ∈ f, ∀ x : V,
          x ∈ p ↔ (∀ w : V, w ∈ x ↔ w = a.1) ∨ (∀ w : V, w ∈ x ↔ w = a.1 ∨ w = b)) ↔
          b = (g a).1
  /-- Existence of quotients `A / r` of a collection `A` by an equivalence relation `r` on `A`. -/
  exists_quotient :
    ∀ (A : V) (r : ↥A → ↥A → Prop), Equivalence r →
      ∃ Q : V, ∀ c : V, c ∈ Q ↔ ∃ a : ↥A, ∀ y : V, y ∈ c ↔ ∃ b : ↥A,
        y = b.1 ∧ r a b

section FefermanR3Explicit

variable (V : Type u) [SetLike V V] [HasFefermanR3 V]

/-- Chosen zero element of the natural-numbers collection in a universe satisfying `(R3)`. -/
noncomputable def zeroV : V :=
  (HasFefermanR3.exists_nat (V := V)).choose_spec.choose

/-- Chosen element `1 = succ 0` of the natural-numbers collection in a universe satisfying
`(R3)`. -/
noncomputable def oneV : V :=
  let hN := (HasFefermanR3.exists_nat (V := V)).choose_spec
  hN.choose_spec.choose hN.choose

/-- The distinguished elements `zeroV V` and `oneV V` in a universe satisfying `(R3)` are
distinct. -/
theorem zeroV_ne_oneV : zeroV V ≠ oneV V := by
  let hN := (HasFefermanR3.exists_nat (V := V)).choose_spec
  obtain ⟨hzMem, hsucc, _, _⟩ := hN.choose_spec.choose_spec
  exact (hsucc hN.choose hzMem).2.symm

end FefermanR3Explicit

section FefermanR3Operations

variable {V : Type u} [SetLike V V] [HasFefermanR3 V]

/-- Binary set difference `A \ B` in a universe satisfying `(R3)`. -/
noncomputable def sdiffV (A B : V) : V := (HasFefermanR3.exists_sdiff A B).choose

/-- Membership specification for `sdiffV`. -/
@[simp, grind =]
theorem mem_sdiffV {A B x : V} : x ∈ sdiffV A B ↔ x ∈ A ∧ x ∉ B :=
  (HasFefermanR3.exists_sdiff A B).choose_spec x

end FefermanR3Operations

/-- The empty collection in a universe satisfying `(R3)`, constructed as `zeroV V \ zeroV V`. -/
noncomputable def emptyV (V : Type u) [SetLike V V] [HasFefermanR3 V] : V :=
  sdiffV (zeroV V) (zeroV V)

section FefermanR3MoreOperations

variable {V : Type u} [SetLike V V] [HasFefermanR3 V]

/-- No element belongs to `emptyV V`. -/
@[simp]
theorem mem_emptyV (x : V) : x ∉ emptyV V := by simp [emptyV]

/-- Unordered pair `{a, b}` in a universe satisfying `(R3)`. -/
noncomputable def upairV (a b : V) : V := (HasFefermanR3.exists_upair a b).choose

/-- Membership specification for `upairV`. -/
@[simp, grind =]
theorem mem_upairV {a b x : V} : x ∈ upairV a b ↔ x = a ∨ x = b :=
  (HasFefermanR3.exists_upair a b).choose_spec x

/-- Singleton collection `{a} = {a, a}` in a universe satisfying `(R3)`. -/
noncomputable def singletonV (a : V) : V := upairV a a

/-- Membership specification for `singletonV`. -/
@[simp, grind =]
theorem mem_singletonV {a x : V} : x ∈ singletonV a ↔ x = a := by simp [singletonV]

/-- Singletons in an extensional universe satisfying `(R3)` are injective. -/
@[simp, grind =]
theorem singletonV_inj {a b : V} : singletonV a = singletonV b ↔ a = b :=
  ⟨fun h ↦ mem_singletonV.mp (h ▸ mem_singletonV.mpr rfl), fun h ↦ h ▸ rfl⟩

private theorem eq_singletonV_iff {x a : V} :
    (∀ z : V, z ∈ x ↔ z = a) ↔ x = singletonV a := by rw [SetLike.ext_iff]; simp

private theorem eq_upairV_iff {x a b : V} :
    (∀ z : V, z ∈ x ↔ z = a ∨ z = b) ↔ x = upairV a b := by rw [SetLike.ext_iff]; simp

/-- Kuratowski ordered pair `{{a}, {a, b}}` in a universe satisfying `(R3)`. -/
noncomputable def kpairV (a b : V) : V := (HasFefermanR3.exists_kpair a b).choose

/-- Raw membership specification for `kpairV` in terms of member predicates. -/
theorem mem_kpairV_raw {a b x : V} :
    x ∈ kpairV a b ↔
      (∀ z : V, z ∈ x ↔ z = a) ∨ (∀ z : V, z ∈ x ↔ z = a ∨ z = b) :=
  (HasFefermanR3.exists_kpair a b).choose_spec x

/-- Membership specification for `kpairV`: its members are `singletonV a` and `upairV a b`. -/
@[simp, grind =]
theorem mem_kpairV {a b x : V} :
    x ∈ kpairV a b ↔ x = singletonV a ∨ x = upairV a b := by
  rw [mem_kpairV_raw, eq_singletonV_iff, eq_upairV_iff]

private theorem eq_kpairV_iff {z a b : V} :
    (∀ x : V, x ∈ z ↔
      (∀ w : V, w ∈ x ↔ w = a) ∨ (∀ w : V, w ∈ x ↔ w = a ∨ w = b)) ↔
      z = kpairV a b := by
  rw [SetLike.ext_iff]
  refine forall_congr' fun x ↦ ?_
  rw [mem_kpairV_raw]

private theorem upairV_eq_singletonV_iff {a b c : V} :
    upairV a b = singletonV c ↔ a = c ∧ b = c := by
  refine ⟨fun h ↦ ⟨mem_singletonV.mp (h ▸ mem_upairV.mpr (Or.inl rfl)),
    mem_singletonV.mp (h ▸ mem_upairV.mpr (Or.inr rfl))⟩, ?_⟩
  rintro ⟨rfl, rfl⟩
  exact SetLike.ext fun _ ↦ by simp [singletonV]

/-- Kuratowski ordered pairs in an extensional universe satisfying `(R3)` are injective. -/
@[simp, grind =]
theorem kpairV_inj {a₁ b₁ a₂ b₂ : V} :
    kpairV a₁ b₁ = kpairV a₂ b₂ ↔ a₁ = a₂ ∧ b₁ = b₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨ha, hb⟩ ↦ ha ▸ hb ▸ rfl⟩
  have hs : singletonV a₁ ∈ kpairV a₂ b₂ := h ▸ mem_kpairV.mpr (Or.inl rfl)
  have ha : a₁ = a₂ := by
    rcases mem_kpairV.mp hs with hs1 | hs2
    · exact singletonV_inj.mp hs1
    · exact (upairV_eq_singletonV_iff.mp hs2.symm).1.symm
  refine ⟨ha, ?_⟩
  have h' : kpairV a₁ b₁ = kpairV a₁ b₂ := ha ▸ h
  rcases mem_kpairV.mp (h' ▸ mem_kpairV.mpr (Or.inr rfl)) with hu1 | hu2
  · have hb₁ : b₁ = a₁ := (upairV_eq_singletonV_iff.mp hu1).2
    have h'' : kpairV a₁ a₁ = kpairV a₁ b₂ := hb₁ ▸ h'
    rcases mem_kpairV.mp (h''.symm ▸ mem_kpairV.mpr (Or.inr rfl)) with hu1' | hu2'
    · exact hb₁.trans (upairV_eq_singletonV_iff.mp hu1').2.symm
    · rcases mem_upairV.mp (hu2' ▸ mem_upairV.mpr (Or.inr rfl)) with hb₂a | hb₂a <;>
        exact hb₁.trans hb₂a.symm
  · rcases mem_upairV.mp (hu2 ▸ mem_upairV.mpr (Or.inr rfl)) with hb₁a | hb₁b
    · have hu'' : upairV a₁ a₁ = upairV a₁ b₂ := hb₁a ▸ hu2
      rcases mem_upairV.mp (hu''.symm ▸ mem_upairV.mpr (Or.inr rfl)) with hb₂a | hb₂a <;>
        exact hb₁a.trans hb₂a.symm
    · exact hb₁b

/-- Binary union `A ∪ B` in a universe satisfying `(R3)`. -/
noncomputable def unionV (A B : V) : V := (HasFefermanR3.exists_union A B).choose

/-- Membership specification for `unionV`. -/
@[simp, grind =]
theorem mem_unionV {A B x : V} : x ∈ unionV A B ↔ x ∈ A ∨ x ∈ B :=
  (HasFefermanR3.exists_union A B).choose_spec x

/-- Binary intersection `A ∩ B` in a universe satisfying `(R3)`. -/
noncomputable def interV (A B : V) : V := (HasFefermanR3.exists_inter A B).choose

/-- Membership specification for `interV`. -/
@[simp, grind =]
theorem mem_interV {A B x : V} : x ∈ interV A B ↔ x ∈ A ∧ x ∈ B :=
  (HasFefermanR3.exists_inter A B).choose_spec x

/-- Cartesian product `A × B` in a universe satisfying `(R3)`. -/
noncomputable def prodV (A B : V) : V := (HasFefermanR3.exists_prod A B).choose

/-- Membership specification for `prodV`. -/
@[simp, grind =]
theorem mem_prodV {A B z : V} :
    z ∈ prodV A B ↔ ∃ a ∈ A, ∃ b ∈ B, z = kpairV a b := by
  unfold prodV
  rw [(HasFefermanR3.exists_prod A B).choose_spec z]
  exact exists_congr fun _ ↦ and_congr_right fun _ ↦
    exists_congr fun _ ↦ and_congr_right fun _ ↦ eq_kpairV_iff

/-- Arbitrary union `⋃ A` in a universe satisfying `(R3)`. -/
noncomputable def sUnionV (A : V) : V := (HasFefermanR3.exists_sUnion A).choose

/-- Membership specification for `sUnionV`. -/
@[simp, grind =]
theorem mem_sUnionV {A x : V} : x ∈ sUnionV A ↔ ∃ B ∈ A, x ∈ B :=
  (HasFefermanR3.exists_sUnion A).choose_spec x

/-- Arbitrary subset separation `{x ∈ A | P x}` is derivable purely from Feferman's requirement
`(R3)` via characteristic function graphs into `{zeroV V, oneV V}`, intersection with
`A × {oneV V}`, iterated union, and set difference. -/
theorem exists_sep_of_hasFefermanR3 (A : V) (P : V → Prop) :
    ∃ S : V, ∀ x : V, x ∈ S ↔ x ∈ A ∧ P x := by
  classical
  let z0 : V := zeroV V
  let z1 : V := oneV V
  have h01 : z0 ≠ z1 := zeroV_ne_oneV V
  let two : V := upairV z0 z1
  let g : ↥A → ↥two := fun a ↦
    if P a.1 then ⟨z1, mem_upairV.mpr (Or.inr rfl)⟩ else ⟨z0, mem_upairV.mpr (Or.inl rfl)⟩
  obtain ⟨F, _, hFrep⟩ := HasFefermanR3.exists_funs A two
  obtain ⟨f, _, hfg⟩ := hFrep g
  let S0 : V := interV f (prodV A (singletonV z1))
  have hmemS0 : ∀ z : V, z ∈ S0 ↔ ∃ a ∈ A, P a ∧ z = kpairV a z1 := by
    intro z; rw [mem_interV, mem_prodV]; refine ⟨?_, ?_⟩
    · rintro ⟨hzf, a, haA, b, hb1, rfl⟩
      obtain rfl : b = z1 := mem_singletonV.mp hb1
      have heq : z1 = (g ⟨a, haA⟩).1 :=
        (hfg ⟨a, haA⟩ z1).mp ⟨kpairV a z1, hzf, fun _ ↦ mem_kpairV_raw⟩
      refine ⟨a, haA, ?_, rfl⟩
      by_contra hnot
      have hg0 : (g ⟨a, haA⟩).1 = z0 := by dsimp [g]; rw [ite_eq_right hnot]
      exact h01 (hg0.symm.trans heq.symm)
    · rintro ⟨a, haA, hPa, rfl⟩
      have hg1 : z1 = (g ⟨a, haA⟩).1 := by dsimp [g]; rw [ite_eq_left hPa]
      obtain ⟨p, hpf, hp⟩ := (hfg ⟨a, haA⟩ z1).mpr hg1
      rw [← eq_kpairV_iff.mp hp]
      exact ⟨hpf, a, haA, z1, mem_singletonV.mpr rfl, eq_kpairV_iff.mp hp⟩
  let U : V := sUnionV (sUnionV S0)
  have hmemU : ∀ x : V, x ∈ U ↔ ∃ a ∈ A, P a ∧ (x = a ∨ x = z1) := by
    intro x; simp only [U, mem_sUnionV]; refine ⟨?_, ?_⟩
    · rintro ⟨y, ⟨z, hzS0, hyz⟩, hxy⟩
      obtain ⟨a, haA, hPa, rfl⟩ := (hmemS0 z).mp hzS0
      rcases mem_kpairV.mp hyz with rfl | rfl
      · exact ⟨a, haA, hPa, Or.inl (mem_singletonV.mp hxy)⟩
      · exact ⟨a, haA, hPa, mem_upairV.mp hxy⟩
    · rintro ⟨a, haA, hPa, hxa | hxz1⟩
      · exact ⟨singletonV a,
          ⟨kpairV a z1, (hmemS0 _).mpr ⟨a, haA, hPa, rfl⟩, mem_kpairV.mpr (Or.inl rfl)⟩,
          mem_singletonV.mpr hxa⟩
      · exact ⟨upairV a z1,
          ⟨kpairV a z1, (hmemS0 _).mpr ⟨a, haA, hPa, rfl⟩, mem_kpairV.mpr (Or.inr rfl)⟩,
          mem_upairV.mpr (Or.inr hxz1)⟩
  by_cases hex : ∃ a ∈ A, P a
  · by_cases hz1P : z1 ∈ A ∧ P z1
    · refine ⟨U, fun x ↦ (hmemU x).trans ⟨?_, fun ⟨hxA, hPx⟩ ↦ ⟨x, hxA, hPx, Or.inl rfl⟩⟩⟩
      rintro ⟨a, haA, hPa, rfl | rfl⟩; exacts [⟨haA, hPa⟩, hz1P]
    · refine ⟨sdiffV U (singletonV z1), fun x ↦ ?_⟩
      rw [mem_sdiffV, hmemU, mem_singletonV]
      refine ⟨?_, fun ⟨hxA, hPx⟩ ↦ ⟨⟨x, hxA, hPx, Or.inl rfl⟩, fun h ↦ hz1P (h ▸ ⟨hxA, hPx⟩)⟩⟩
      rintro ⟨⟨a, haA, hPa, rfl | rfl⟩, hxne⟩; exacts [⟨haA, hPa⟩, False.elim (hxne rfl)]
  · exact ⟨U, fun x ↦ (hmemU x).trans ⟨fun ⟨a, haA, hPa, _⟩ ↦ False.elim (hex ⟨a, haA, hPa⟩),
      fun ⟨hxA, hPx⟩ ↦ False.elim (hex ⟨x, hxA, hPx⟩)⟩⟩

/-- Separated subcollection `{x ∈ A | P x}` in a universe satisfying `(R3)`. -/
noncomputable def sepV (A : V) (P : V → Prop) : V :=
  (exists_sep_of_hasFefermanR3 A P).choose

/-- Membership specification for `sepV`. -/
@[simp, grind =]
theorem mem_sepV {A : V} {P : V → Prop} {x : V} :
    x ∈ sepV A P ↔ x ∈ A ∧ P x :=
  (exists_sep_of_hasFefermanR3 A P).choose_spec x

/-- Quotient collection `A / r` in a universe satisfying `(R3)`. -/
noncomputable def quotientV (A : V) (r : ↥A → ↥A → Prop) (hr : Equivalence r) : V :=
  (HasFefermanR3.exists_quotient A r hr).choose

/-- Membership specification for `quotientV`. -/
@[simp, grind =]
theorem mem_quotientV {A : V} {r : ↥A → ↥A → Prop} {hr : Equivalence r} {c : V} :
    c ∈ quotientV A r hr ↔ ∃ a : ↥A, ∀ y : V, y ∈ c ↔ ∃ b : ↥A, y = b.1 ∧ r a b :=
  (HasFefermanR3.exists_quotient A r hr).choose_spec c

/-- Realization of Feferman's 2013 canonical quotient projection $p : A \to A / r$ sending each
$a \in A$ to its equivalence class $[a]_r \in A / r$ as a Kuratowski function graph in `V`. -/
theorem exists_quotientProj_of_hasFefermanR3 (A : V) (r : ↥A → ↥A → Prop) (hr : Equivalence r) :
    ∃ p : V,
      (∀ z ∈ p, ∃ a : ↥A, ∃ c : ↥(quotientV A r hr), z = kpairV a.1 c.1) ∧
      (∀ a : ↥A, ∃! c : ↥(quotientV A r hr), kpairV a.1 c.1 ∈ p) ∧
      ∀ (a : ↥A) (c : ↥(quotientV A r hr)), kpairV a.1 c.1 ∈ p →
        ∀ y : V, y ∈ c.1 ↔ ∃ b : ↥A, y = b.1 ∧ r a b := by
  let Q : V := quotientV A r hr
  let cls : ↥A → V := fun a ↦ sepV A (fun y ↦ ∃ hb : y ∈ A, r a ⟨y, hb⟩)
  have hcls : ∀ (a : ↥A) (y : V), y ∈ cls a ↔ ∃ b : ↥A, y = b.1 ∧ r a b := by
    intro a y
    rw [mem_sepV]
    exact ⟨fun ⟨_, hb, hrab⟩ ↦ ⟨⟨y, hb⟩, rfl, hrab⟩,
      fun ⟨⟨_, hbA⟩, rfl, hrab⟩ ↦ ⟨hbA, hbA, hrab⟩⟩
  let g : ↥A → ↥Q := fun a ↦ ⟨cls a, mem_quotientV.mpr ⟨a, hcls a⟩⟩
  obtain ⟨F, hF_mem, hF_rep⟩ := HasFefermanR3.exists_funs A Q
  obtain ⟨p, hpF, hpg⟩ := hF_rep g
  have hk : ∀ (a : ↥A) (b : V), kpairV a.1 b ∈ p ↔ b = (g a).1 := fun a b ↦ by
    rw [← hpg a b]
    exact ⟨fun h ↦ ⟨kpairV a.1 b, h, eq_kpairV_iff.mpr rfl⟩,
      fun ⟨z, hzp, hz⟩ ↦ (eq_kpairV_iff.mp hz) ▸ hzp⟩
  refine ⟨p, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨a, ha, b, hb, hzk⟩ := hF_mem p hpF z hz
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, eq_kpairV_iff.mp hzk⟩
  · intro a
    exact ⟨g a, (hk a (g a).1).mpr rfl, fun c hc ↦ Subtype.ext ((hk a c.1).mp hc)⟩
  · intro a c hc
    have hceq : c = g a := Subtype.ext ((hk a c.1).mp hc)
    subst hceq
    exact hcls a

/-- No extensional universe of collections satisfying Feferman's requirement `(R3)` can contain a
universal collection `S : V` (Cantor's diagonal argument via `sepV`, `two := {0, 1}`, and
function collections `two^S`). -/
theorem noUniversalCollection_of_hasFefermanR3 : ¬ ∃ S : V, ∀ x : V, x ∈ S := by
  classical
  rintro ⟨S, hS⟩
  let z0 : V := zeroV V
  let z1 : V := oneV V
  have h01 : z0 ≠ z1 := zeroV_ne_oneV V
  let two : V := upairV z0 z1
  let F : V := (HasFefermanR3.exists_funs S two).choose
  let D : V := sepV S (fun x ↦ x ∈ F ∧ kpairV x z0 ∈ x)
  let g : ↥S → ↥two := fun x ↦
    if x.1 ∈ D then ⟨z1, mem_upairV.mpr (Or.inr rfl)⟩ else ⟨z0, mem_upairV.mpr (Or.inl rfl)⟩
  obtain ⟨f, hfF, hfg⟩ := (HasFefermanR3.exists_funs S two).choose_spec.2 g
  have hfS : f ∈ S := hS f
  have hkpair : kpairV f z0 ∈ f ↔ z0 = (g ⟨f, hfS⟩).1 := by
    refine ⟨fun hkf ↦ (hfg ⟨f, hfS⟩ z0).mp ⟨kpairV f z0, hkf, fun _ ↦ mem_kpairV_raw⟩,
      fun hz0 ↦ ?_⟩
    obtain ⟨p, hpf, hp⟩ := (hfg ⟨f, hfS⟩ z0).mpr hz0
    rwa [← eq_kpairV_iff.mp hp]
  by_cases hmem : f ∈ D
  · have hkf : kpairV f z0 ∈ f := (mem_sepV.mp hmem).2.2
    have hg1 : (g ⟨f, hfS⟩).1 = z1 := by dsimp [g]; rw [ite_eq_left hmem]
    exact h01 ((hkpair.mp hkf).trans hg1)
  · have hg0 : (g ⟨f, hfS⟩).1 = z0 := by dsimp [g]; rw [ite_eq_right hmem]
    have hkf : kpairV f z0 ∈ f := hkpair.mpr hg0.symm
    exact hmem (mem_sepV.mpr ⟨hfS, hfF, hkf⟩)

end FefermanR3MoreOperations

/-! ### Unconditional instantiation of `HasFefermanR3` on `ZFSet` -/

private noncomputable def zfOfNat : ℕ → ZFSet.{u}
  | 0 => ∅
  | n + 1 => insert (zfOfNat n) (zfOfNat n)

private theorem zfOfNat_eq_mk (n : ℕ) : zfOfNat.{u} n = ZFSet.mk (PSet.ofNat n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change insert (zfOfNat n) (zfOfNat n) = ZFSet.mk (insert (PSet.ofNat n) (PSet.ofNat n))
    rw [ih]; rfl

private theorem mem_omega_iff_exists_zfOfNat {x : ZFSet.{u}} :
    x ∈ ZFSet.omega.{u} ↔ ∃ n : ℕ, x = zfOfNat.{u} n := by
  induction x using Quotient.inductionOn with | h a =>
  change ZFSet.mk a ∈ ZFSet.mk PSet.omega ↔ ∃ n : ℕ, ZFSet.mk a = zfOfNat.{u} n
  rw [ZFSet.mk_mem_iff]
  exact ⟨fun ⟨⟨n⟩, hn⟩ ↦ ⟨n, (ZFSet.sound hn).trans (zfOfNat_eq_mk n).symm⟩,
    fun ⟨n, hn⟩ ↦ ⟨⟨n⟩, ZFSet.exact (hn.trans (zfOfNat_eq_mk n))⟩⟩

private theorem zfOfNat_mem_zfOfNat_of_lt {m n : ℕ} (h : m < n) :
    zfOfNat.{u} m ∈ zfOfNat.{u} n := by
  induction h with
  | refl => exact ZFSet.mem_insert _ _
  | step _ ih => exact ZFSet.mem_insert_of_mem _ ih

private theorem zfOfNat_injective : Function.Injective zfOfNat.{u} := by
  intro m n hmn
  rcases lt_trichotomy m n with hlt | rfl | hgt
  · have hmem : zfOfNat.{u} m ∈ zfOfNat.{u} n := zfOfNat_mem_zfOfNat_of_lt hlt
    exact False.elim (ZFSet.mem_irrefl _ (hmn ▸ hmem))
  · rfl
  · have hmem : zfOfNat.{u} n ∈ zfOfNat.{u} m := zfOfNat_mem_zfOfNat_of_lt hgt
    exact False.elim (ZFSet.mem_irrefl _ (hmn.symm ▸ hmem))

private theorem eq_zfPair_iff {z a b : ZFSet.{u}} :
    (∀ x : ZFSet.{u}, x ∈ z ↔
      (∀ w : ZFSet.{u}, w ∈ x ↔ w = a) ∨ (∀ w : ZFSet.{u}, w ∈ x ↔ w = a ∨ w = b)) ↔
      z = ZFSet.pair a b := by
  rw [ZFSet.ext_iff]
  refine forall_congr' fun x ↦ ?_
  have hs : (∀ w : ZFSet.{u}, w ∈ x ↔ w = a) ↔ x = ({a} : ZFSet.{u}) := by rw [ZFSet.ext_iff]; simp
  have hp : (∀ w : ZFSet.{u}, w ∈ x ↔ w = a ∨ w = b) ↔ x = ({a, b} : ZFSet.{u}) := by
    rw [ZFSet.ext_iff]; simp
  rw [hs, hp, ZFSet.pair, ZFSet.mem_pair]

/-- Mathlib's cumulative-hierarchy universe `ZFSet.{u}` unconditionally satisfies Feferman's
requirement `(R3)`. -/
instance instHasFefermanR3ZFSet : HasFefermanR3 ZFSet.{u} where
  exists_nat := by
    refine ⟨ZFSet.omega, ∅, fun x ↦ insert x x, ZFSet.omega_zero, ?_, ?_, ?_⟩
    · exact fun x hx ↦
        ⟨ZFSet.omega_succ hx, fun h ↦ ZFSet.notMem_empty x (h ▸ ZFSet.mem_insert _ _)⟩
    · intro x hx y hy hxy
      obtain ⟨m, rfl⟩ := mem_omega_iff_exists_zfOfNat.mp hx
      obtain ⟨n, rfl⟩ := mem_omega_iff_exists_zfOfNat.mp hy
      exact congrArg zfOfNat (Nat.succ.inj (zfOfNat_injective hxy))
    · intro P h0 hstep x hx
      obtain ⟨n, rfl⟩ := mem_omega_iff_exists_zfOfNat.mp hx
      clear hx
      induction n with
      | zero => exact h0
      | succ n ih => exact hstep (zfOfNat n) (mem_omega_iff_exists_zfOfNat.mpr ⟨n, rfl⟩) ih
  exists_upair a b := ⟨{a, b}, fun _ ↦ ZFSet.mem_pair⟩
  exists_kpair a b := ⟨ZFSet.pair a b, fun x ↦ (eq_zfPair_iff.mpr rfl) x⟩
  exists_union A B := ⟨A ∪ B, fun _ ↦ ZFSet.mem_union⟩
  exists_inter A B := ⟨A ∩ B, fun _ ↦ ZFSet.mem_inter⟩
  exists_sdiff A B := ⟨A \ B, fun _ ↦ ZFSet.mem_sdiff⟩
  exists_prod A B := ⟨ZFSet.prod A B, fun _ ↦ ZFSet.mem_prod.trans <|
    exists_congr fun _ ↦ and_congr_right fun _ ↦
      exists_congr fun _ ↦ and_congr_right fun _ ↦ eq_zfPair_iff.symm⟩
  exists_funs A B := by
    refine ⟨ZFSet.funs A B, fun f hf z hzf ↦ ?_, fun g ↦ ?_⟩
    · obtain ⟨a, ha, b, hb, rfl⟩ := ZFSet.mem_prod.mp ((ZFSet.mem_funs.mp hf).1 hzf)
      exact ⟨a, ha, b, hb, eq_zfPair_iff.mpr rfl⟩
    · classical
      let G : ZFSet.{u} → ZFSet.{u} := fun x ↦ if hx : x ∈ A then (g ⟨x, hx⟩).1 else ∅
      have hf : mkZFFun A G ∈ ZFSet.funs A B := mkZFFun_mem_funs fun x hx ↦ by
        have heq : G x = (g ⟨x, hx⟩).1 := dite_eq_left hx
        rw [heq]; exact (g ⟨x, hx⟩).2
      have haG : ∀ a : ↥A, G a.1 = (g a).1 := fun a ↦ dite_eq_left a.2
      refine ⟨mkZFFun A G, hf, fun a b ↦ ⟨?_, ?_⟩⟩
      · rintro ⟨p, hpf, hp⟩
        rw [eq_zfPair_iff.mp hp] at hpf
        rw [← (evalZF_eq_iff hf a.2).mpr hpf, evalZF_mkZFFun G a.2, haG a]
      · rintro rfl
        refine ⟨ZFSet.pair a.1 (g a).1, ?_, eq_zfPair_iff.mpr rfl⟩
        rw [← evalZF_eq_iff hf a.2, evalZF_mkZFFun G a.2, haG a]
  exists_sUnion A := ⟨ZFSet.sUnion A, fun _ ↦ ZFSet.mem_sUnion⟩
  exists_sInter A hne := ⟨ZFSet.sInter A, fun _ ↦ ZFSet.mem_sInter hne⟩
  exists_pi A B := by
    classical
    let U : ZFSet.{u} := ZFSet.iUnion B
    let P : ZFSet.{u} := (ZFSet.funs A U).sep fun f ↦ ∀ a : ↥A, evalZF f a.1 ∈ B a
    refine ⟨P, fun g ↦ ?_⟩
    let G : ZFSet.{u} → ZFSet.{u} := fun x ↦ if hx : x ∈ A then (g ⟨x, hx⟩).1 else ∅
    have hfU : mkZFFun A G ∈ ZFSet.funs A U := mkZFFun_mem_funs fun x hx ↦ by
      have heq : G x = (g ⟨x, hx⟩).1 := dite_eq_left hx
      rw [heq]; exact ZFSet.mem_iUnion.mpr ⟨⟨x, hx⟩, (g ⟨x, hx⟩).2⟩
    have haG : ∀ a : ↥A, G a.1 = (g a).1 := fun a ↦ dite_eq_left a.2
    have hfP : mkZFFun A G ∈ P := ZFSet.mem_sep.mpr ⟨hfU, fun a ↦ by
      rw [evalZF_mkZFFun G a.2, haG a]; exact (g a).2⟩
    refine ⟨mkZFFun A G, hfP, fun a b ↦ ⟨?_, ?_⟩⟩
    · rintro ⟨p, hpf, hp⟩
      rw [eq_zfPair_iff.mp hp] at hpf
      rw [← (evalZF_eq_iff hfU a.2).mpr hpf, evalZF_mkZFFun G a.2, haG a]
    · rintro rfl
      refine ⟨ZFSet.pair a.1 (g a).1, ?_, eq_zfPair_iff.mpr rfl⟩
      rw [← evalZF_eq_iff hfU a.2, evalZF_mkZFFun G a.2, haG a]
  exists_quotient A r _ := by
    let cls : ↥A → ZFSet.{u} := fun a ↦ A.sep fun y ↦ ∃ ha : y ∈ A, r a ⟨y, ha⟩
    refine ⟨ZFSet.range cls, fun c ↦ ZFSet.mem_range.trans ⟨?_, ?_⟩⟩
    · rintro ⟨a, rfl⟩
      exact ⟨a, fun y ↦ ZFSet.mem_sep.trans
        ⟨fun ⟨_, hyA, hry⟩ ↦ ⟨⟨y, hyA⟩, rfl, hry⟩, fun ⟨⟨_, hbA⟩, rfl, hrb⟩ ↦ ⟨hbA, hbA, hrb⟩⟩⟩
    · rintro ⟨a, hc⟩
      exact ⟨a, ZFSet.ext fun y ↦ ZFSet.mem_sep.trans <| Iff.symm <| (hc y).trans
        ⟨fun ⟨⟨_, hbA⟩, rfl, hrb⟩ ↦ ⟨hbA, hbA, hrb⟩, fun ⟨_, hyA, hry⟩ ↦ ⟨⟨y, hyA⟩, rfl, hry⟩⟩⟩

/-! ### Internal categories and internal reflexive directed graphs in `(V : Type u) [SetLike V V]`
-/

/-- An internal category in an extensional universe of collections `V`: collections of objects and
morphisms equipped with source, target, identity, and dependent composition maps obeying the
categorical axioms. -/
structure InternalCat (V : Type u) [SetLike V V] where
  /-- Collection of objects of the internal category. -/
  objs : V
  /-- Collection of morphisms of the internal category. -/
  mors : V
  /-- Source object of each morphism. -/
  src : ↥mors → ↥objs
  /-- Target object of each morphism. -/
  tgt : ↥mors → ↥objs
  /-- Identity morphism on each object. -/
  idMor : ↥objs → ↥mors
  /-- Composition of composable morphisms `f` and `g` (`tgt f = src g`). -/
  compMor : ∀ {f g : ↥mors}, tgt f = src g → ↥mors
  /-- Source of an identity morphism. -/
  src_idMor : ∀ x : ↥objs, src (idMor x) = x
  /-- Target of an identity morphism. -/
  tgt_idMor : ∀ x : ↥objs, tgt (idMor x) = x
  /-- Source of a composite morphism. -/
  src_compMor : ∀ {f g : ↥mors} (h : tgt f = src g), src (compMor h) = src f
  /-- Target of a composite morphism. -/
  tgt_compMor : ∀ {f g : ↥mors} (h : tgt f = src g), tgt (compMor h) = tgt g
  /-- Left unit law for internal composition. -/
  idMor_compMor : ∀ f : ↥mors, compMor (tgt_idMor (src f)) = f
  /-- Right unit law for internal composition. -/
  compMor_idMor : ∀ f : ↥mors, compMor (src_idMor (tgt f)).symm = f
  /-- Associativity of internal composition. -/
  compMor_assoc :
    ∀ {f g k : ↥mors} (hfg : tgt f = src g) (hgk : tgt g = src k),
      compMor ((tgt_compMor hfg).trans hgk) = compMor (hfg.trans (src_compMor hgk).symm)

namespace InternalCat

variable {V : Type u} [SetLike V V]

/-- Wrapper type of objects of `C : InternalCat V` for categorical realization. -/
@[ext]
structure Obj (C : InternalCat V) : Type u where
  /-- The underlying element of `↥C.objs`. -/
  val : ↥C.objs

/-- Morphisms from `x` to `y` in the categorical realization of `C : InternalCat V`. -/
@[ext]
structure HomObj (C : InternalCat V) (x y : Obj C) : Type u where
  /-- The underlying element of `↥C.mors`. -/
  mor : ↥C.mors
  /-- Source compatibility with `x`. -/
  src_eq : C.src mor = x.val
  /-- Target compatibility with `y`. -/
  tgt_eq : C.tgt mor = y.val

/-- Proofs of composability for morphisms in `InternalCat` are proof-irrelevant. -/
theorem compMor_congr {C : InternalCat V} {f f' g g' : ↥C.mors}
    (hf : f = f') (hg : g = g') (h : C.tgt f = C.src g) (h' : C.tgt f' = C.src g') :
    C.compMor h = C.compMor h' := by subst hf; subst hg; rfl

/-- `Category` instance on `InternalCat.Obj C` induced by an internal category `C`. -/
instance instCategoryObj (C : InternalCat V) : Category.{u} (Obj C) where
  Hom x y := HomObj C x y
  id x := ⟨C.idMor x.val, C.src_idMor x.val, C.tgt_idMor x.val⟩
  comp f g := ⟨C.compMor (f.tgt_eq.trans g.src_eq.symm),
    (C.src_compMor _).trans f.src_eq, (C.tgt_compMor _).trans g.tgt_eq⟩
  id_comp f := HomObj.ext <|
    (compMor_congr (congrArg C.idMor f.src_eq.symm) rfl _ (C.tgt_idMor (C.src f.mor))).trans
      (C.idMor_compMor f.mor)
  comp_id f := HomObj.ext <|
    (compMor_congr rfl (congrArg C.idMor f.tgt_eq.symm) _
      (C.src_idMor (C.tgt f.mor)).symm).trans (C.compMor_idMor f.mor)
  assoc f g k := HomObj.ext <|
    C.compMor_assoc (f.tgt_eq.trans g.src_eq.symm) (g.tgt_eq.trans k.src_eq.symm)

/-- Conjugating a morphism in `InternalCat.Obj C` by `eqToHom` preserves `mor`. -/
theorem eqToHom_comp_mor {C : InternalCat V} {u u' v v' : Obj C}
    (hu : u = u') (hv : v' = v) (k : u' ⟶ v') :
    (eqToHom hu ≫ k ≫ eqToHom hv).mor = k.mor := by subst hu; subst hv; simp

/-- Bundled small category in `CategoryTheory.Cat.{u, u}` realized from `C : InternalCat V`. -/
@[expose, implicit_reducible]
def toCat (C : InternalCat V) : Cat.{u, u} := Cat.of (Obj C)

end InternalCat

/-- An internal functor between internal categories `C` and `D` in `V`. -/
@[ext]
structure InternalFunctor {V : Type u} [SetLike V V] (C D : InternalCat V) : Type u where
  /-- Action of the internal functor on objects. -/
  mapObj : ↥C.objs → ↥D.objs
  /-- Action of the internal functor on morphisms. -/
  mapMor : ↥C.mors → ↥D.mors
  /-- Preservation of source objects. -/
  src_mapMor : ∀ f : ↥C.mors, D.src (mapMor f) = mapObj (C.src f)
  /-- Preservation of target objects. -/
  tgt_mapMor : ∀ f : ↥C.mors, D.tgt (mapMor f) = mapObj (C.tgt f)
  /-- Preservation of identity morphisms. -/
  mapMor_idMor : ∀ x : ↥C.objs, mapMor (C.idMor x) = D.idMor (mapObj x)
  /-- Preservation of composite morphisms. -/
  mapMor_compMor :
    ∀ {f g : ↥C.mors} (h : C.tgt f = C.src g),
      mapMor (C.compMor h) =
        D.compMor ((tgt_mapMor f).trans ((congrArg mapObj h).trans (src_mapMor g).symm))

namespace InternalFunctor

variable {V : Type u} [SetLike V V]

/-- Identity internal functor on `C : InternalCat V`. -/
@[expose]
def id (C : InternalCat V) : InternalFunctor C C where
  mapObj x := x
  mapMor f := f
  src_mapMor _ := rfl
  tgt_mapMor _ := rfl
  mapMor_idMor _ := rfl
  mapMor_compMor _ := rfl

/-- Composition of internal functors `F : InternalFunctor C D` and `G : InternalFunctor D E`. -/
@[expose]
def comp {C D E : InternalCat V} (F : InternalFunctor C D) (G : InternalFunctor D E) :
    InternalFunctor C E where
  mapObj x := G.mapObj (F.mapObj x)
  mapMor f := G.mapMor (F.mapMor f)
  src_mapMor f := (G.src_mapMor (F.mapMor f)).trans (congrArg G.mapObj (F.src_mapMor f))
  tgt_mapMor f := (G.tgt_mapMor (F.mapMor f)).trans (congrArg G.mapObj (F.tgt_mapMor f))
  mapMor_idMor x := (congrArg G.mapMor (F.mapMor_idMor x)).trans (G.mapMor_idMor (F.mapObj x))
  mapMor_compMor h := (congrArg G.mapMor (F.mapMor_compMor h)).trans (G.mapMor_compMor _)

/-- Underlying Mathlib `Functor` induced by an `InternalFunctor C D`. -/
@[expose]
def toFunctor {C D : InternalCat V} (F : InternalFunctor C D) :
    InternalCat.Obj C ⥤ InternalCat.Obj D where
  obj x := ⟨F.mapObj x.val⟩
  map f := ⟨F.mapMor f.mor, (F.src_mapMor f.mor).trans (congrArg F.mapObj f.src_eq),
    (F.tgt_mapMor f.mor).trans (congrArg F.mapObj f.tgt_eq)⟩
  map_id x := InternalCat.HomObj.ext (F.mapMor_idMor x.val)
  map_comp f g := InternalCat.HomObj.ext (F.mapMor_compMor (f.tgt_eq.trans g.src_eq.symm))

private theorem map_homObj_mor_congr {C D : InternalCat V}
    (F : InternalCat.Obj C ⥤ InternalCat.Obj D)
    {m : ↥C.mors} {x₁ x₂ y₁ y₂ : InternalCat.Obj C}
    (hx₁ : C.src m = x₁.val) (hy₁ : C.tgt m = y₁.val)
    (hx₂ : C.src m = x₂.val) (hy₂ : C.tgt m = y₂.val) :
    (F.map (X := x₁) (Y := y₁) ⟨m, hx₁, hy₁⟩).mor =
      (F.map (X := x₂) (Y := y₂) ⟨m, hx₂, hy₂⟩).mor := by
  have ex : x₁ = x₂ := InternalCat.Obj.ext (hx₁.symm.trans hx₂)
  have ey : y₁ = y₂ := InternalCat.Obj.ext (hy₁.symm.trans hy₂)
  subst ex; subst ey; rfl

/-- Reconstructs an `InternalFunctor C D` from a functor `InternalCat.Obj C ⥤ InternalCat.Obj D`. -/
def ofFunctor {C D : InternalCat V} (F : InternalCat.Obj C ⥤ InternalCat.Obj D) :
    InternalFunctor C D where
  mapObj x := (F.obj ⟨x⟩).val
  mapMor f := (F.map (X := ⟨C.src f⟩) (Y := ⟨C.tgt f⟩) ⟨f, rfl, rfl⟩).mor
  src_mapMor f := (F.map (X := ⟨C.src f⟩) (Y := ⟨C.tgt f⟩) ⟨f, rfl, rfl⟩).src_eq
  tgt_mapMor f := (F.map (X := ⟨C.src f⟩) (Y := ⟨C.tgt f⟩) ⟨f, rfl, rfl⟩).tgt_eq
  mapMor_idMor x := by
    have hcongr := map_homObj_mor_congr F (m := C.idMor x)
      (x₁ := ⟨C.src (C.idMor x)⟩) (y₁ := ⟨C.tgt (C.idMor x)⟩)
      (x₂ := ⟨x⟩) (y₂ := ⟨x⟩) rfl rfl (C.src_idMor x) (C.tgt_idMor x)
    have hid : (⟨C.idMor x, C.src_idMor x, C.tgt_idMor x⟩ :
        (⟨x⟩ : InternalCat.Obj C) ⟶ ⟨x⟩) = 𝟙 (⟨x⟩ : InternalCat.Obj C) := rfl
    rw [hcongr, hid, Functor.map_id]; rfl
  mapMor_compMor {f g} h := by
    let x : InternalCat.Obj C := ⟨C.src f⟩
    let y : InternalCat.Obj C := ⟨C.tgt f⟩
    let z : InternalCat.Obj C := ⟨C.tgt g⟩
    let fHom : x ⟶ y := ⟨f, rfl, rfl⟩
    let gHom : y ⟶ z := ⟨g, h.symm, rfl⟩
    have hcongr := map_homObj_mor_congr F (m := C.compMor h)
      (x₁ := ⟨C.src (C.compMor h)⟩) (y₁ := ⟨C.tgt (C.compMor h)⟩)
      (x₂ := x) (y₂ := z) rfl rfl (C.src_compMor h) (C.tgt_compMor h)
    have hfgEq : (⟨C.compMor h, C.src_compMor h, C.tgt_compMor h⟩ : x ⟶ z) = fHom ≫ gHom :=
      InternalCat.HomObj.ext rfl
    have hgCongr := map_homObj_mor_congr F (m := g)
      (x₁ := y) (y₁ := z) (x₂ := ⟨C.src g⟩) (y₂ := z) h.symm rfl rfl rfl
    rw [hcongr, hfgEq, Functor.map_comp]
    exact InternalCat.compMor_congr rfl hgCongr _ _

/-- Left inverse law for `InternalFunctor.toFunctor` and `InternalFunctor.ofFunctor`. -/
@[simp]
theorem ofFunctor_toFunctor {C D : InternalCat V} (F : InternalFunctor C D) :
    ofFunctor F.toFunctor = F :=
  InternalFunctor.ext (funext fun x ↦ show F.mapObj x = F.mapObj x from rfl)
    (funext fun f ↦ show F.mapMor f = F.mapMor f from rfl)

/-- Right inverse law for `InternalFunctor.toFunctor` and `InternalFunctor.ofFunctor`. -/
@[simp]
theorem toFunctor_ofFunctor {C D : InternalCat V} (F : InternalCat.Obj C ⥤ InternalCat.Obj D) :
    (ofFunctor F).toFunctor = F := by
  have hobj : ∀ u : InternalCat.Obj C, ((ofFunctor F).toFunctor).obj u = F.obj u := by
    intro u; cases u; rfl
  refine CategoryTheory.Functor.ext hobj fun u v f ↦ InternalCat.HomObj.ext ?_
  rw [InternalCat.eqToHom_comp_mor (hobj u) (hobj v).symm (F.map f)]
  exact map_homObj_mor_congr F rfl rfl f.src_eq f.tgt_eq

end InternalFunctor

/-- `Category` structure on `InternalCat V` with `InternalFunctor` morphisms. -/
instance instCategoryInternalCat {V : Type u} [SetLike V V] :
    Category.{u} (InternalCat V) where
  Hom C D := InternalFunctor C D
  id C := InternalFunctor.id C
  comp F G := InternalFunctor.comp F G
  id_comp _ := by apply InternalFunctor.ext <;> rfl
  comp_id _ := by apply InternalFunctor.ext <;> rfl
  assoc _ _ _ := by apply InternalFunctor.ext <;> rfl

namespace InternalCat

variable {V : Type u} [SetLike V V]

/-- Canonical realization functor from `InternalCat V` to `CategoryTheory.Cat.{u, u}`. -/
@[expose]
def toCatFunctor : InternalCat V ⥤ Cat.{u, u} where
  obj C := C.toCat
  map F := InternalFunctor.toFunctor F |>.toCatHom
  map_id _ := Cat.ext <| CategoryTheory.Functor.ext (fun ⟨_⟩ ↦ rfl) fun ⟨_⟩ ⟨_⟩ f ↦
    HomObj.ext (eqToHom_comp_mor rfl rfl f).symm
  map_comp F G := Cat.ext <| CategoryTheory.Functor.ext (fun ⟨_⟩ ↦ rfl) fun ⟨_⟩ ⟨_⟩ f ↦
    HomObj.ext (eqToHom_comp_mor rfl rfl
      ((InternalFunctor.toFunctor F ⋙ InternalFunctor.toFunctor G).map f)).symm

/-- Equivalence between internal functors `C ⟶ D` and `Cat` morphisms `C.toCat ⟶ D.toCat`. -/
def homEquivToCat (C D : InternalCat V) :
    (C ⟶ D) ≃ (toCatFunctor.obj C ⟶ toCatFunctor.obj D) where
  toFun F := toCatFunctor.map F
  invFun G := InternalFunctor.ofFunctor G.toFunctor
  left_inv F := InternalFunctor.ofFunctor_toFunctor F
  right_inv G := Cat.ext (InternalFunctor.toFunctor_ofFunctor G.toFunctor)

/-- `InternalCat.toCatFunctor` is a faithful functor. -/
instance instFaithfulToCatFunctor : (toCatFunctor (V := V)).Faithful where
  map_injective {C D} := (homEquivToCat C D).injective

/-- `InternalCat.toCatFunctor` is a full functor. -/
instance instFullToCatFunctor : (toCatFunctor (V := V)).Full where
  map_surjective {C D} := (homEquivToCat C D).surjective

end InternalCat

/-- An internal reflexive, directed graph (rgraph) in an extensional universe of collections `V`:
collections of vertices and directed edges with source, target, and distinguished reflexive loop
maps. -/
structure InternalRGraph (V : Type u) [SetLike V V] where
  /-- Collection of vertices of the reflexive directed graph. -/
  verts : V
  /-- Collection of directed edges of the reflexive directed graph. -/
  edges : V
  /-- Source vertex of each edge. -/
  src : ↥edges → ↥verts
  /-- Target vertex of each edge. -/
  tgt : ↥edges → ↥verts
  /-- Distinguished reflexive loop $l_v$ at each vertex $v$. -/
  loop : ↥verts → ↥edges
  /-- The source of the distinguished loop $l_v$ is $v$. -/
  src_loop : ∀ v : ↥verts, src (loop v) = v
  /-- The target of the distinguished loop $l_v$ is $v$. -/
  tgt_loop : ∀ v : ↥verts, tgt (loop v) = v

/-- A morphism of internal reflexive directed graphs from `G` to `H`, preserving source vertices,
target vertices, and distinguished reflexive loops. -/
@[ext]
structure InternalRGraphHom {V : Type u} [SetLike V V] (G H : InternalRGraph V) : Type u where
  /-- Vertex map of the rgraph morphism. -/
  mapVert : ↥G.verts → ↥H.verts
  /-- Edge map of the rgraph morphism. -/
  mapEdge : ↥G.edges → ↥H.edges
  /-- Preservation of edge source vertices. -/
  src_mapEdge : ∀ e : ↥G.edges, H.src (mapEdge e) = mapVert (G.src e)
  /-- Preservation of edge target vertices. -/
  tgt_mapEdge : ∀ e : ↥G.edges, H.tgt (mapEdge e) = mapVert (G.tgt e)
  /-- Preservation of distinguished reflexive loops. -/
  mapEdge_loop : ∀ v : ↥G.verts, mapEdge (G.loop v) = H.loop (mapVert v)

namespace InternalRGraphHom

variable {V : Type u} [SetLike V V]

/-- Identity morphism on an internal reflexive directed graph `G`. -/
@[expose]
def id (G : InternalRGraph V) : InternalRGraphHom G G where
  mapVert v := v
  mapEdge e := e
  src_mapEdge _ := rfl
  tgt_mapEdge _ := rfl
  mapEdge_loop _ := rfl

/-- Composition of morphisms of internal reflexive directed graphs. -/
@[expose]
def comp {G H K : InternalRGraph V} (M : InternalRGraphHom G H) (N : InternalRGraphHom H K) :
    InternalRGraphHom G K where
  mapVert v := N.mapVert (M.mapVert v)
  mapEdge e := N.mapEdge (M.mapEdge e)
  src_mapEdge e := (N.src_mapEdge (M.mapEdge e)).trans (congrArg N.mapVert (M.src_mapEdge e))
  tgt_mapEdge e := (N.tgt_mapEdge (M.mapEdge e)).trans (congrArg N.mapVert (M.tgt_mapEdge e))
  mapEdge_loop v := (congrArg N.mapEdge (M.mapEdge_loop v)).trans (N.mapEdge_loop (M.mapVert v))

end InternalRGraphHom

/-- `Category` structure on `InternalRGraph V` with `InternalRGraphHom` morphisms. -/
instance instCategoryInternalRGraph {V : Type u} [SetLike V V] :
    Category.{u} (InternalRGraph V) where
  Hom G H := InternalRGraphHom G H
  id G := InternalRGraphHom.id G
  comp M N := InternalRGraphHom.comp M N
  id_comp _ := by apply InternalRGraphHom.ext <;> rfl
  comp_id _ := by apply InternalRGraphHom.ext <;> rfl
  assoc _ _ _ := by apply InternalRGraphHom.ext <;> rfl

namespace InternalCat

variable {V : Type u} [SetLike V V]

/-- Underlying internal reflexive directed graph of an internal category `C`, forgetting
composition and retaining identity morphisms as distinguished loops. -/
def toInternalRGraph (C : InternalCat V) : InternalRGraph V where
  verts := C.objs
  edges := C.mors
  src := C.src
  tgt := C.tgt
  loop := C.idMor
  src_loop := C.src_idMor
  tgt_loop := C.tgt_idMor

/-- Forgetful functor from `InternalCat V` to `InternalRGraph V`. -/
def toInternalRGraphFunctor : InternalCat V ⥤ InternalRGraph V where
  obj C := C.toInternalRGraph
  map F := ⟨F.mapObj, F.mapMor, F.src_mapMor, F.tgt_mapMor, F.mapMor_idMor⟩
  map_id _ := rfl
  map_comp _ _ := rfl

end InternalCat

namespace InternalRGraph

variable {V : Type u} [SetLike V V]

/-- Wrapper type of vertices of `G : InternalRGraph V` for realization in `ReflQuiv.{u, u}`. -/
@[ext]
structure Vertex (G : InternalRGraph V) : Type u where
  /-- The underlying element of `↥G.verts`. -/
  val : ↥G.verts

/-- `ReflQuiver` instance on `InternalRGraph.Vertex G`. -/
instance instReflQuiverVertex (G : InternalRGraph V) : ReflQuiver.{u} (Vertex G) where
  Hom u v := { e : ↥G.edges // G.src e = u.val ∧ G.tgt e = v.val }
  id v := ⟨G.loop v.val, G.src_loop v.val, G.tgt_loop v.val⟩

/-- Morphism of reflexive quivers induced by an `InternalRGraphHom G H`. -/
@[expose]
def toReflPrefunctor {G H : InternalRGraph V} (M : InternalRGraphHom G H) :
    ReflPrefunctor (Vertex G) (Vertex H) where
  obj v := ⟨M.mapVert v.val⟩
  map e := ⟨M.mapEdge e.1, (M.src_mapEdge e.1).trans (congrArg M.mapVert e.2.1),
    (M.tgt_mapEdge e.1).trans (congrArg M.mapVert e.2.2)⟩
  map_id v := Subtype.ext (M.mapEdge_loop v.val)

private theorem map_edge_val_congr {G H : InternalRGraph V}
    (F : ReflPrefunctor (Vertex G) (Vertex H))
    {e : ↥G.edges} {u₁ u₂ v₁ v₂ : Vertex G}
    (hu₁ : G.src e = u₁.val) (hv₁ : G.tgt e = v₁.val)
    (hu₂ : G.src e = u₂.val) (hv₂ : G.tgt e = v₂.val) :
    (F.map (X := u₁) (Y := v₁) ⟨e, hu₁, hv₁⟩).1 =
      (F.map (X := u₂) (Y := v₂) ⟨e, hu₂, hv₂⟩).1 := by
  have eu : u₁ = u₂ := Vertex.ext (hu₁.symm.trans hu₂)
  have ev : v₁ = v₂ := Vertex.ext (hv₁.symm.trans hv₂)
  subst eu; subst ev; rfl

/-- Reconstructs an `InternalRGraphHom G H` from a `ReflPrefunctor (Vertex G) (Vertex H)`. -/
def ofReflPrefunctor {G H : InternalRGraph V} (F : ReflPrefunctor (Vertex G) (Vertex H)) :
    InternalRGraphHom G H where
  mapVert v := (F.obj ⟨v⟩).val
  mapEdge e := (F.map (X := ⟨G.src e⟩) (Y := ⟨G.tgt e⟩) ⟨e, rfl, rfl⟩).1
  src_mapEdge e := (F.map (X := ⟨G.src e⟩) (Y := ⟨G.tgt e⟩) ⟨e, rfl, rfl⟩).2.1
  tgt_mapEdge e := (F.map (X := ⟨G.src e⟩) (Y := ⟨G.tgt e⟩) ⟨e, rfl, rfl⟩).2.2
  mapEdge_loop v := by
    have hcongr := map_edge_val_congr F (e := G.loop v)
      (u₁ := ⟨G.src (G.loop v)⟩) (v₁ := ⟨G.tgt (G.loop v)⟩)
      (u₂ := ⟨v⟩) (v₂ := ⟨v⟩) rfl rfl (G.src_loop v) (G.tgt_loop v)
    have hid : (⟨G.loop v, G.src_loop v, G.tgt_loop v⟩ : (⟨v⟩ : Vertex G) ⟶ ⟨v⟩) =
        𝟙rq (⟨v⟩ : Vertex G) := rfl
    rw [hcongr, hid]
    exact congrArg Subtype.val (F.map_id ⟨v⟩)

/-- Canonical realization functor from `InternalRGraph V` to `CategoryTheory.ReflQuiv.{u, u}`. -/
@[expose]
def toReflQuivFunctor : InternalRGraph V ⥤ ReflQuiv.{u, u} where
  obj G := ReflQuiv.of (Vertex G)
  map M := toReflPrefunctor M
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Left inverse law for `InternalRGraph.toReflPrefunctor` and `InternalRGraph.ofReflPrefunctor`. -/
@[simp]
theorem ofReflPrefunctor_toReflPrefunctor {G H : InternalRGraph V} (M : InternalRGraphHom G H) :
    ofReflPrefunctor (toReflPrefunctor M) = M :=
  InternalRGraphHom.ext (funext fun v ↦ show M.mapVert v = M.mapVert v from rfl)
    (funext fun e ↦ show M.mapEdge e = M.mapEdge e from rfl)

/-- Right inverse law for `InternalRGraph.toReflPrefunctor` and
`InternalRGraph.ofReflPrefunctor`. -/
@[simp]
theorem toReflPrefunctor_ofReflPrefunctor {G H : InternalRGraph V}
    (F : ReflPrefunctor (Vertex G) (Vertex H)) :
    toReflPrefunctor (ofReflPrefunctor F) = F := by
  have hobj : ∀ u : Vertex G, (toReflPrefunctor (ofReflPrefunctor F)).obj u = F.obj u := by
    intro u; cases u; rfl
  refine ReflPrefunctor.ext hobj fun u v e ↦ ?_
  have hu := hobj u; have hv := hobj v
  cases hu; cases hv
  exact Subtype.ext (map_edge_val_congr F rfl rfl e.2.1 e.2.2)

/-- Equivalence between internal rgraph morphisms `G ⟶ H` and morphisms in `ReflQuiv.{u, u}`
between their realizations. -/
def homEquivToReflQuiv (G H : InternalRGraph V) :
    (G ⟶ H) ≃ (toReflQuivFunctor.obj G ⟶ toReflQuivFunctor.obj H) where
  toFun M := toReflQuivFunctor.map M
  invFun F := ofReflPrefunctor F
  left_inv M := ofReflPrefunctor_toReflPrefunctor M
  right_inv F := toReflPrefunctor_ofReflPrefunctor F

/-- `InternalRGraph.toReflQuivFunctor` is a faithful functor. -/
instance instFaithfulToReflQuivFunctor : (toReflQuivFunctor (V := V)).Faithful where
  map_injective {G H} := (homEquivToReflQuiv G H).injective

/-- `InternalRGraph.toReflQuivFunctor` is a full functor. -/
instance instFullToReflQuivFunctor : (toReflQuivFunctor (V := V)).Full where
  map_surjective {G H} := (homEquivToReflQuiv G H).surjective

end InternalRGraph

attribute [nolint defsWithUnderscore] InternalCat.HomObj.mor InternalCat.Obj.val InternalCat.compMor
attribute [nolint defsWithUnderscore] InternalCat.homEquivToCat InternalCat.idMor
attribute [nolint defsWithUnderscore] InternalCat.instCategoryObj InternalCat.mors InternalCat.objs
attribute [nolint defsWithUnderscore] InternalCat.src InternalCat.tgt InternalCat.toCat
attribute [nolint defsWithUnderscore] InternalCat.toCatFunctor InternalCat.toInternalRGraph
attribute [nolint defsWithUnderscore] InternalCat.toInternalRGraphFunctor InternalFunctor.comp
attribute [nolint defsWithUnderscore] InternalFunctor.id InternalFunctor.mapMor
attribute [nolint defsWithUnderscore] InternalFunctor.mapObj InternalFunctor.ofFunctor
attribute [nolint defsWithUnderscore] InternalFunctor.toFunctor InternalRGraph.Vertex.val
attribute [nolint defsWithUnderscore] InternalRGraph.edges InternalRGraph.homEquivToReflQuiv
attribute [nolint defsWithUnderscore] InternalRGraph.instReflQuiverVertex InternalRGraph.loop
attribute [nolint defsWithUnderscore] InternalRGraph.ofReflPrefunctor InternalRGraph.src
attribute [nolint defsWithUnderscore] InternalRGraph.tgt InternalRGraph.toReflPrefunctor
attribute [nolint defsWithUnderscore] InternalRGraph.toReflQuivFunctor InternalRGraph.verts
attribute [nolint defsWithUnderscore] InternalRGraphHom.comp InternalRGraphHom.id
attribute [nolint defsWithUnderscore] InternalRGraphHom.mapEdge InternalRGraphHom.mapVert
attribute [nolint defsWithUnderscore] cantorDiagSet charAllMapZF charFunZF emptyV evalZF
attribute [nolint defsWithUnderscore] instCategoryInternalCat instCategoryInternalRGraph interV
attribute [nolint defsWithUnderscore] kpairV mkZFFun oneV oneZF prodV quotientV sUnionV sdiffV sepV
attribute [nolint defsWithUnderscore] singletonV twoZF unionV upairV zeroV zeroZF

end Papers.arxiv_2301_10952
