module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David E. Roberson, Tim Seppelt, "Lasserre
   Hierarchy for Graph Isomorphism and Homomorphism Indistinguishability", arXiv:2302.10538,
   https://arxiv.org/abs/2302.10538, DOI: https://doi.org/10.46298/theoretics.24.20. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.Card
public import Papers.arxiv_2302_10538.Bilabelled

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators

/-!
# The $3t$-Variable Counting Logic $\mathsf{M}^t$

Formalizes Definition 5.2 (`def:logicmt`: `RawMTFormula`, `MTFormula`, `MTFormula.Eval`,
`MTFormula.IsSentence`, `MTEquiv`) from Section 5 (`sec:polytime`) of
`final-theoretics.tex` (`arXiv:2302.10538v3`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2302_10538

open SimpleGraph

section MTLogic

/-- Replace coordinates of `a : Fin (3 * t) → α` indexed by `x : Fin t ↪ Fin (3 * t)` with `v`. -/
@[expose] noncomputable def assignTuple {t : ℕ} {α : Type*} (x : Fin t ↪ Fin (3 * t))
    (v : Fin t → α) (a : Fin (3 * t) → α) (k : Fin (3 * t)) : α :=
  if h : ∃ i : Fin t, x i = k then v h.choose else a k

@[simp]
lemma assignTuple_apply_self {t : ℕ} {α : Type*} (x : Fin t ↪ Fin (3 * t))
    (v : Fin t → α) (a : Fin (3 * t) → α) (i : Fin t) :
    assignTuple x v a (x i) = v i := by
  dsimp only [assignTuple]; split_ifs with h
  · exact congrArg v (x.injective h.choose_spec)
  · exact absurd ⟨i, rfl⟩ h

lemma assignTuple_apply_of_notMem {t : ℕ} {α : Type*} (x : Fin t ↪ Fin (3 * t))
    (v : Fin t → α) (a : Fin (3 * t) → α) {k : Fin (3 * t)} (hk : k ∉ Set.range x) :
    assignTuple x v a k = a k := by
  dsimp only [assignTuple]; split_ifs with h
  · exact absurd h (by simpa [Set.mem_range] using hk)
  · rfl

@[simp]
lemma assignTuple_comp_self {t : ℕ} {α : Type*} (x : Fin t ↪ Fin (3 * t))
    (v : Fin t → α) (a : Fin (3 * t) → α) : assignTuple x v a ∘ x = v :=
  funext fun i ↦ assignTuple_apply_self x v a i

lemma assignTuple_comp_disjoint {t : ℕ} {α : Type*} {x y : Fin t ↪ Fin (3 * t)}
    (hxy : Disjoint (Set.range x) (Set.range y)) (v : Fin t → α) (a : Fin (3 * t) → α) :
    assignTuple y v a ∘ x = a ∘ x :=
  funext fun i ↦ assignTuple_apply_of_notMem y v a
    (Set.disjoint_left.mp hxy (Set.mem_range_self i))

lemma assignTuple_comp_perm {t : ℕ} {α : Type*} (σ : Equiv.Perm (Fin (3 * t)))
    (y : Fin t ↪ Fin (3 * t)) (w : Fin t → α) (a : Fin (3 * t) → α) :
    assignTuple (y.trans σ.toEmbedding) w a ∘ σ = assignTuple y w (a ∘ σ) := by
  ext k; by_cases hk : k ∈ Set.range y
  · obtain ⟨i, rfl⟩ := hk
    change assignTuple (y.trans σ.toEmbedding) w a ((y.trans σ.toEmbedding) i) =
      assignTuple y w (a ∘ σ) (y i)
    simp only [assignTuple_apply_self]
  · have hk' : σ k ∉ Set.range (y.trans σ.toEmbedding) := fun ⟨i, hi⟩ ↦ hk ⟨i, σ.injective hi⟩
    change assignTuple (y.trans σ.toEmbedding) w a (σ k) = assignTuple y w (a ∘ σ) k
    rw [assignTuple_apply_of_notMem _ w a hk', assignTuple_apply_of_notMem y w (a ∘ σ) hk]; rfl

/-- Raw syntax tree for formulas in the $3t$-variable counting logic $\mathsf{M}^t$
(`def:logicmt`). -/
inductive RawMTFormula (t : ℕ) : Type
  | eq (i j : Fin (3 * t)) : RawMTFormula t
  | adj (i j : Fin (3 * t)) : RawMTFormula t
  | not : RawMTFormula t → RawMTFormula t
  | and : RawMTFormula t → RawMTFormula t → RawMTFormula t
  | or : RawMTFormula t → RawMTFormula t → RawMTFormula t
  | count (n : ℕ) (x y z : Fin t ↪ Fin (3 * t)) :
      RawMTFormula t → RawMTFormula t → RawMTFormula t

namespace RawMTFormula

/-- Free variables appearing in a raw $\mathsf{M}^t$-formula. -/
@[expose] def freeVars {t : ℕ} : RawMTFormula t → Finset (Fin (3 * t))
  | .eq i j => {i, j} | .adj i j => {i, j} | .not φ => φ.freeVars
  | .and φ ψ => φ.freeVars ∪ ψ.freeVars | .or φ ψ => φ.freeVars ∪ ψ.freeVars
  | .count _ _ y _ φ ψ => (φ.freeVars ∪ ψ.freeVars) \ Finset.univ.image y

@[simp] lemma freeVars_eq {t : ℕ} (i j : Fin (3 * t)) :
    (RawMTFormula.eq i j).freeVars = {i, j} := rfl
@[simp] lemma freeVars_adj {t : ℕ} (i j : Fin (3 * t)) :
    (RawMTFormula.adj i j).freeVars = {i, j} := rfl
@[simp] lemma freeVars_not {t : ℕ} (φ : RawMTFormula t) :
    (RawMTFormula.not φ).freeVars = φ.freeVars := rfl
@[simp] lemma freeVars_and {t : ℕ} (φ ψ : RawMTFormula t) :
    (RawMTFormula.and φ ψ).freeVars = φ.freeVars ∪ ψ.freeVars := rfl
@[simp] lemma freeVars_or {t : ℕ} (φ ψ : RawMTFormula t) :
    (RawMTFormula.or φ ψ).freeVars = φ.freeVars ∪ ψ.freeVars := rfl
@[simp] lemma freeVars_count {t : ℕ} (n : ℕ) (x y z : Fin t ↪ Fin (3 * t))
    (φ ψ : RawMTFormula t) :
    (RawMTFormula.count n x y z φ ψ).freeVars =
      (φ.freeVars ∪ ψ.freeVars) \ Finset.univ.image y := rfl

/-- Well-formedness predicate enforcing disjoint bound tuples and free-variable scopes at each
counting quantifier $\exists^{\ge n}\boldsymbol{y}.\ \phi(\boldsymbol{x}, \boldsymbol{y}) \land
\psi(\boldsymbol{y}, \boldsymbol{z})$. -/
@[expose] def WellFormed {t : ℕ} : RawMTFormula t → Prop
  | .eq _ _ => True | .adj _ _ => True | .not φ => φ.WellFormed
  | .and φ ψ => φ.WellFormed ∧ ψ.WellFormed | .or φ ψ => φ.WellFormed ∧ ψ.WellFormed
  | .count _ x y z φ ψ =>
      Disjoint (Set.range x) (Set.range y) ∧ Disjoint (Set.range y) (Set.range z) ∧
      φ.freeVars ⊆ Finset.univ.image x ∪ Finset.univ.image y ∧
      ψ.freeVars ⊆ Finset.univ.image y ∪ Finset.univ.image z ∧ φ.WellFormed ∧ ψ.WellFormed

/-- Satisfaction of a raw $\mathsf{M}^t$-formula in `G` under assignment `a`. -/
@[expose]
def Eval {t : ℕ} {V : Type*} (G : SimpleGraph V) : RawMTFormula t → (Fin (3 * t) → V) → Prop
  | .eq i j, a => a i = a j | .adj i j, a => G.Adj (a i) (a j)
  | .not φ, a => ¬ φ.Eval G a
  | .and φ ψ, a => φ.Eval G a ∧ ψ.Eval G a
  | .or φ ψ, a => φ.Eval G a ∨ ψ.Eval G a
  | .count n _ y _ φ ψ, a =>
      ∃ S : Finset (Fin t → V), S.card = n ∧
        ∀ w ∈ S, φ.Eval G (assignTuple y w a) ∧ ψ.Eval G (assignTuple y w a)

@[simp] lemma eval_eq {t : ℕ} {V : Type*} (G : SimpleGraph V) (i j : Fin (3 * t))
    (a : Fin (3 * t) → V) : (RawMTFormula.eq i j).Eval G a ↔ a i = a j := Iff.rfl
@[simp] lemma eval_adj {t : ℕ} {V : Type*} (G : SimpleGraph V) (i j : Fin (3 * t))
    (a : Fin (3 * t) → V) : (RawMTFormula.adj i j).Eval G a ↔ G.Adj (a i) (a j) := Iff.rfl
@[simp] lemma eval_not {t : ℕ} {V : Type*} (G : SimpleGraph V) (φ : RawMTFormula t)
    (a : Fin (3 * t) → V) : (RawMTFormula.not φ).Eval G a ↔ ¬ φ.Eval G a := Iff.rfl
@[simp] lemma eval_and {t : ℕ} {V : Type*} (G : SimpleGraph V) (φ ψ : RawMTFormula t)
    (a : Fin (3 * t) → V) : (RawMTFormula.and φ ψ).Eval G a ↔ φ.Eval G a ∧ ψ.Eval G a := Iff.rfl
@[simp] lemma eval_or {t : ℕ} {V : Type*} (G : SimpleGraph V) (φ ψ : RawMTFormula t)
    (a : Fin (3 * t) → V) : (RawMTFormula.or φ ψ).Eval G a ↔ φ.Eval G a ∨ ψ.Eval G a := Iff.rfl
@[simp] lemma eval_count {t : ℕ} {V : Type*} (G : SimpleGraph V) (n : ℕ)
    (x y z : Fin t ↪ Fin (3 * t)) (φ ψ : RawMTFormula t) (a : Fin (3 * t) → V) :
    (RawMTFormula.count n x y z φ ψ).Eval G a ↔
      ∃ S : Finset (Fin t → V), S.card = n ∧
        ∀ w ∈ S, φ.Eval G (assignTuple y w a) ∧ ψ.Eval G (assignTuple y w a) := Iff.rfl

/-- Satisfaction of a raw $\mathsf{M}^t$-formula depends only on values on `freeVars`. -/
lemma eval_eq_of_eq_on_freeVars {t : ℕ} {V : Type*} {G : SimpleGraph V}
    {φ : RawMTFormula t} {a b : Fin (3 * t) → V}
    (hab : ∀ k ∈ φ.freeVars, a k = b k) : φ.Eval G a ↔ φ.Eval G b := by
  induction φ generalizing a b with
  | eq i j | adj i j =>
    simp [Eval, hab i (by simp [freeVars]), hab j (by simp [freeVars])]
  | not φ ih => exact not_congr (ih fun k hk ↦ hab k (by simpa [freeVars] using hk))
  | and φ ψ ihφ ihψ =>
    exact and_congr (ihφ fun k hk ↦ hab k (by simp [freeVars, hk]))
      (ihψ fun k hk ↦ hab k (by simp [freeVars, hk]))
  | or φ ψ ihφ ihψ =>
    exact or_congr (ihφ fun k hk ↦ hab k (by simp [freeVars, hk]))
      (ihψ fun k hk ↦ hab k (by simp [freeVars, hk]))
  | count n x y z φ ψ ihφ ihψ =>
    refine exists_congr fun S ↦ and_congr_right fun _ ↦ forall₂_congr fun w _ ↦ ?_
    have hsub (k : Fin (3 * t)) (hk : k ∈ φ.freeVars ∪ ψ.freeVars) :
        assignTuple y w a k = assignTuple y w b k := by
      by_cases hy : k ∈ Set.range y
      · obtain ⟨i, rfl⟩ := hy; simp
      · have hnot : k ∉ Finset.univ.image y := by simpa [Set.mem_range] using hy
        rw [assignTuple_apply_of_notMem y w a hy, assignTuple_apply_of_notMem y w b hy]
        exact hab k (Finset.mem_sdiff.mpr ⟨hk, hnot⟩)
    exact and_congr (ihφ fun k hk ↦ hsub k (Finset.mem_union_left _ hk))
      (ihψ fun k hk ↦ hsub k (Finset.mem_union_right _ hk))

/-- Permute variable indices in a raw $\mathsf{M}^t$-formula by `σ : Equiv.Perm (Fin (3 * t))`. -/
@[expose] def rename {t : ℕ} (σ : Equiv.Perm (Fin (3 * t))) : RawMTFormula t → RawMTFormula t
  | .eq i j => .eq (σ i) (σ j) | .adj i j => .adj (σ i) (σ j)
  | .not φ => .not (φ.rename σ) | .and φ ψ => .and (φ.rename σ) (ψ.rename σ)
  | .or φ ψ => .or (φ.rename σ) (ψ.rename σ)
  | .count n x y z φ ψ =>
      .count n (x.trans σ.toEmbedding) (y.trans σ.toEmbedding)
        (z.trans σ.toEmbedding) (φ.rename σ) (ψ.rename σ)

lemma freeVars_rename {t : ℕ} (σ : Equiv.Perm (Fin (3 * t))) (φ : RawMTFormula t) :
    (φ.rename σ).freeVars = φ.freeVars.image σ := by
  induction φ with
  | eq i j | adj i j => simp [rename, freeVars, Finset.image_insert, Finset.image_singleton]
  | not φ ih => simp [rename, freeVars, ih]
  | and φ ψ ihφ ihψ | or φ ψ ihφ ihψ => simp [rename, freeVars, ihφ, ihψ, Finset.image_union]
  | count n x y z φ ψ ihφ ihψ =>
    ext k; simp only [rename, freeVars, ihφ, ihψ, Finset.mem_sdiff, Finset.mem_union]; constructor
    · rintro ⟨hk, hy⟩
      rcases hk with hk | hk <;> obtain ⟨m, hm, hmk⟩ := Finset.mem_image.mp hk
      · refine Finset.mem_image.mpr ⟨m, Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hm, ?_⟩, hmk⟩
        intro hy_m; apply hy; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy_m
        exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hmk⟩
      · refine Finset.mem_image.mpr ⟨m, Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hm, ?_⟩, hmk⟩
        intro hy_m; apply hy; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy_m
        exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hmk⟩
    · intro hk; obtain ⟨m, hm, hmk⟩ := Finset.mem_image.mp hk
      obtain ⟨hm_u, hy_m⟩ := Finset.mem_sdiff.mp hm; refine ⟨?_, fun hy ↦ ?_⟩
      · rw [Finset.mem_union] at hm_u; rcases hm_u with hm_u | hm_u
        · exact Or.inl (Finset.mem_image.mpr ⟨m, hm_u, hmk⟩)
        · exact Or.inr (Finset.mem_image.mpr ⟨m, hm_u, hmk⟩)
      · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hy
        exact hy_m (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, σ.injective (hi.trans hmk.symm)⟩)

lemma wellFormed_rename {t : ℕ} (σ : Equiv.Perm (Fin (3 * t))) {φ : RawMTFormula t}
    (hφ : φ.WellFormed) : (φ.rename σ).WellFormed := by
  induction φ with
  | eq | adj => trivial
  | not _ ih => exact ih hφ
  | and _ _ ihφ ihψ | or _ _ ihφ ihψ => exact ⟨ihφ hφ.1, ihψ hφ.2⟩
  | count n x y z φ ψ ihφ ihψ =>
    rcases hφ with ⟨hxy, hyz, hsubφ, hsubψ, hwfφ, hwfψ⟩
    have himg (u : Fin t ↪ Fin (3 * t)) :
        Finset.univ.image (u.trans σ.toEmbedding) = (Finset.univ.image u).image σ := by
      ext k; simp
    refine ⟨?_, ?_, ?_, ?_, ihφ hwfφ, ihψ hwfψ⟩
    · rw [Set.disjoint_left]; rintro _ ⟨i, rfl⟩ ⟨j, hj⟩
      exact Set.disjoint_left.mp hxy (Set.mem_range_self i) ⟨j, σ.injective hj⟩
    · rw [Set.disjoint_left]; rintro _ ⟨i, rfl⟩ ⟨j, hj⟩
      exact Set.disjoint_left.mp hyz (Set.mem_range_self i) ⟨j, σ.injective hj⟩
    · rw [freeVars_rename, himg, himg, ← Finset.image_union]; exact Finset.image_subset_image hsubφ
    · rw [freeVars_rename, himg, himg, ← Finset.image_union]; exact Finset.image_subset_image hsubψ

lemma eval_rename {t : ℕ} {V : Type*} (G : SimpleGraph V) (σ : Equiv.Perm (Fin (3 * t)))
    (φ : RawMTFormula t) (a : Fin (3 * t) → V) : (φ.rename σ).Eval G a ↔ φ.Eval G (a ∘ σ) := by
  induction φ generalizing a with
  | eq i j | adj i j => simp [rename, Eval]
  | not φ ih => simp [rename, Eval, ih]
  | and φ ψ ihφ ihψ | or φ ψ ihφ ihψ => simp [rename, Eval, ihφ, ihψ]
  | count n x y z φ ψ ihφ ihψ =>
    refine exists_congr fun S ↦ and_congr_right fun _ ↦ forall₂_congr fun w _ ↦ ?_
    simp only [assignTuple_comp_perm, ihφ, ihψ]

end RawMTFormula

/-- Well-formed formula of the $3t$-variable counting-logic fragment $\mathsf{M}^t$
(`def:logicmt`). -/
structure MTFormula (t : ℕ) : Type where
  /-- Underlying raw syntax tree. -/
  raw : RawMTFormula t
  /-- Well-formedness certificate on counting-quantifier tuples. -/
  wf : raw.WellFormed

namespace MTFormula

/-- Free variables of an $\mathsf{M}^t$-formula. -/
@[expose] def freeVars {t : ℕ} (φ : MTFormula t) : Finset (Fin (3 * t)) := φ.raw.freeVars
/-- Equality atom `x_i = x_j` in $\mathsf{M}^t$. -/
@[expose] def eq {t : ℕ} (i j : Fin (3 * t)) : MTFormula t := ⟨.eq i j, trivial⟩
/-- Adjacency atom `E x_i x_j` in $\mathsf{M}^t$. -/
@[expose] def adj {t : ℕ} (i j : Fin (3 * t)) : MTFormula t := ⟨.adj i j, trivial⟩
/-- Negation `¬ φ` in $\mathsf{M}^t$. -/
@[expose] def not {t : ℕ} (φ : MTFormula t) : MTFormula t := ⟨.not φ.raw, φ.wf⟩
/-- Conjunction `φ ∧ ψ` in $\mathsf{M}^t$. -/
@[expose] def and {t : ℕ} (φ ψ : MTFormula t) : MTFormula t := ⟨.and φ.raw ψ.raw, ⟨φ.wf, ψ.wf⟩⟩
/-- Disjunction `φ ∨ ψ` in $\mathsf{M}^t$. -/
@[expose] def or {t : ℕ} (φ ψ : MTFormula t) : MTFormula t := ⟨.or φ.raw ψ.raw, ⟨φ.wf, ψ.wf⟩⟩
/-- Counting quantifier $\exists^{\ge n}\boldsymbol{y}.\ \phi(\boldsymbol{x}, \boldsymbol{y})
\land \psi(\boldsymbol{y}, \boldsymbol{z})$ in $\mathsf{M}^t$. -/
@[expose] def count {t : ℕ} (n : ℕ) (x y z : Fin t ↪ Fin (3 * t))
    (hxy : Disjoint (Set.range x) (Set.range y))
    (hyz : Disjoint (Set.range y) (Set.range z)) (φ ψ : MTFormula t)
    (hφ : φ.freeVars ⊆ Finset.univ.image x ∪ Finset.univ.image y)
    (hψ : ψ.freeVars ⊆ Finset.univ.image y ∪ Finset.univ.image z) : MTFormula t :=
  ⟨.count n x y z φ.raw ψ.raw, ⟨hxy, hyz, hφ, hψ, φ.wf, ψ.wf⟩⟩

@[simp] lemma freeVars_eq {t : ℕ} (i j : Fin (3 * t)) : (eq i j).freeVars = {i, j} := rfl
@[simp] lemma freeVars_adj {t : ℕ} (i j : Fin (3 * t)) : (adj i j).freeVars = {i, j} := rfl
@[simp] lemma freeVars_not {t : ℕ} (φ : MTFormula t) : (not φ).freeVars = φ.freeVars := rfl
@[simp] lemma freeVars_and {t : ℕ} (φ ψ : MTFormula t) :
    (and φ ψ).freeVars = φ.freeVars ∪ ψ.freeVars := rfl
@[simp] lemma freeVars_or {t : ℕ} (φ ψ : MTFormula t) :
    (or φ ψ).freeVars = φ.freeVars ∪ ψ.freeVars := rfl
@[simp] lemma freeVars_count {t : ℕ} (n : ℕ) (x y z : Fin t ↪ Fin (3 * t))
    (hxy hyz) (φ ψ : MTFormula t) (hφ hψ) :
    (count n x y z hxy hyz φ ψ hφ hψ).freeVars =
      (φ.freeVars ∪ ψ.freeVars) \ Finset.univ.image y := rfl

lemma count_freeVars_subset {t : ℕ} (n : ℕ) (x y z : Fin t ↪ Fin (3 * t))
    (hxy hyz) (φ ψ : MTFormula t) (hφ hψ) :
    (count n x y z hxy hyz φ ψ hφ hψ).freeVars ⊆ Finset.univ.image x ∪ Finset.univ.image z := by
  intro k hk; simp only [freeVars_count, Finset.mem_sdiff, Finset.mem_union] at hk
  rcases hk with ⟨h1 | h2, hy⟩
  · exact Finset.mem_union_left _ ((Finset.mem_union.mp (hφ h1)).resolve_right hy)
  · exact Finset.mem_union_right _ ((Finset.mem_union.mp (hψ h2)).resolve_left hy)

/-- An $\mathsf{M}^t$-formula is a sentence if it has no free variables. -/
@[expose] def IsSentence {t : ℕ} (φ : MTFormula t) : Prop := φ.freeVars = ∅
lemma isSentence_def {t : ℕ} (φ : MTFormula t) : φ.IsSentence = (φ.freeVars = ∅) := rfl
@[simp, grind =] lemma isSentence_iff {t : ℕ} {φ : MTFormula t} :
    φ.IsSentence ↔ φ.freeVars = ∅ := Iff.rfl

/-- Satisfaction of an $\mathsf{M}^t$-formula in `G` under assignment `a : Fin (3 * t) → V`. -/
@[expose] def Eval {t : ℕ} {V : Type*} (G : SimpleGraph V) (φ : MTFormula t)
    (a : Fin (3 * t) → V) : Prop := φ.raw.Eval G a

@[simp] lemma eval_eq {t : ℕ} {V : Type*} (G : SimpleGraph V) (i j : Fin (3 * t))
    (a : Fin (3 * t) → V) : (eq i j).Eval G a ↔ a i = a j := Iff.rfl
@[simp] lemma eval_adj {t : ℕ} {V : Type*} (G : SimpleGraph V) (i j : Fin (3 * t))
    (a : Fin (3 * t) → V) : (adj i j).Eval G a ↔ G.Adj (a i) (a j) := Iff.rfl
@[simp] lemma eval_not {t : ℕ} {V : Type*} (G : SimpleGraph V) (φ : MTFormula t)
    (a : Fin (3 * t) → V) : (not φ).Eval G a ↔ ¬ φ.Eval G a := Iff.rfl
@[simp] lemma eval_and {t : ℕ} {V : Type*} (G : SimpleGraph V) (φ ψ : MTFormula t)
    (a : Fin (3 * t) → V) : (and φ ψ).Eval G a ↔ φ.Eval G a ∧ ψ.Eval G a := Iff.rfl
@[simp] lemma eval_or {t : ℕ} {V : Type*} (G : SimpleGraph V) (φ ψ : MTFormula t)
    (a : Fin (3 * t) → V) : (or φ ψ).Eval G a ↔ φ.Eval G a ∨ ψ.Eval G a := Iff.rfl
@[simp] lemma eval_count {t : ℕ} {V : Type*} (G : SimpleGraph V) (n : ℕ)
    (x y z : Fin t ↪ Fin (3 * t)) (hxy hyz) (φ ψ : MTFormula t) (hφ hψ)
    (a : Fin (3 * t) → V) :
    (count n x y z hxy hyz φ ψ hφ hψ).Eval G a ↔
      ∃ S : Finset (Fin t → V), S.card = n ∧
        ∀ w ∈ S, φ.Eval G (assignTuple y w a) ∧ ψ.Eval G (assignTuple y w a) := Iff.rfl

lemma eval_eq_of_eq_on_freeVars {t : ℕ} {V : Type*} {G : SimpleGraph V}
    {φ : MTFormula t} {a b : Fin (3 * t) → V}
    (hab : ∀ k ∈ φ.freeVars, a k = b k) : φ.Eval G a ↔ φ.Eval G b :=
  RawMTFormula.eval_eq_of_eq_on_freeVars hab

lemma IsSentence.eval_const {t : ℕ} {V : Type*} {G : SimpleGraph V}
    {φ : MTFormula t} (hφ : φ.IsSentence) (a b : Fin (3 * t) → V) :
    φ.Eval G a ↔ φ.Eval G b :=
  eval_eq_of_eq_on_freeVars fun k hk ↦ by rw [isSentence_iff] at hφ; simp [hφ] at hk

/-- Permute variable indices in a well-formed $\mathsf{M}^t$-formula. -/
@[expose] def rename {t : ℕ} (σ : Equiv.Perm (Fin (3 * t))) (φ : MTFormula t) : MTFormula t :=
  ⟨φ.raw.rename σ, RawMTFormula.wellFormed_rename σ φ.wf⟩

lemma freeVars_rename {t : ℕ} (σ : Equiv.Perm (Fin (3 * t))) (φ : MTFormula t) :
    (φ.rename σ).freeVars = φ.freeVars.image σ := RawMTFormula.freeVars_rename σ φ.raw
lemma eval_rename {t : ℕ} {V : Type*} (G : SimpleGraph V) (σ : Equiv.Perm (Fin (3 * t)))
    (φ : MTFormula t) (a : Fin (3 * t) → V) :
    (φ.rename σ).Eval G a ↔ φ.Eval G (a ∘ σ) := RawMTFormula.eval_rename G σ φ.raw a

lemma eval_congr_iso {t : ℕ} {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (φ : MTFormula t) (a : Fin (3 * t) → V) :
    φ.Eval H (e ∘ a) ↔ φ.Eval G a := by
  have hraw : ∀ (ψ : RawMTFormula t) (a : Fin (3 * t) → V), ψ.Eval H (e ∘ a) ↔ ψ.Eval G a := by
    intro ψ; induction ψ with
    | eq i j => intro a; simp [e.injective.eq_iff]
    | adj i j => intro a; simp [e.map_rel_iff]
    | not ψ ih => intro a; simp [ih]
    | and ψ₁ ψ₂ ih₁ ih₂ => intro a; simp [ih₁, ih₂]
    | or ψ₁ ψ₂ ih₁ ih₂ => intro a; simp [ih₁, ih₂]
    | count n x y z ψ₁ ψ₂ ih₁ ih₂ =>
      classical
      intro a; simp only [RawMTFormula.eval_count]
      constructor
      · rintro ⟨S, hcard, hS⟩
        have hinj : Function.Injective (fun w : Fin t → W ↦ e.symm ∘ w) := fun _ _ h ↦
          funext fun i ↦ e.symm.injective (congrFun h i)
        refine ⟨S.image (fun w ↦ e.symm ∘ w), ?_, ?_⟩
        · rw [Finset.card_image_of_injective S hinj, hcard]
        · intro w hw; obtain ⟨w', hw', rfl⟩ := Finset.mem_image.mp hw
          have hcomp : assignTuple y (e.symm ∘ w') a = e.symm ∘ assignTuple y w' (e ∘ a) := by
            ext k; dsimp only [Function.comp_apply]; by_cases hk : k ∈ Set.range y
            · obtain ⟨i, rfl⟩ := hk; simp
            · rw [assignTuple_apply_of_notMem y _ a hk,
                assignTuple_apply_of_notMem y w' (e ∘ a) hk]; simp
          have hid : e ∘ (e.symm ∘ assignTuple y w' (e ∘ a)) = assignTuple y w' (e ∘ a) := by
            ext k; simp
          have h1 := (ih₁ (assignTuple y (e.symm ∘ w') a)).mp
            (by rw [hcomp, hid]; exact (hS w' hw').1)
          have h2 := (ih₂ (assignTuple y (e.symm ∘ w') a)).mp
            (by rw [hcomp, hid]; exact (hS w' hw').2)
          exact ⟨h1, h2⟩
      · rintro ⟨S, hcard, hS⟩
        have hinj : Function.Injective (fun w : Fin t → V ↦ e ∘ w) := fun _ _ h ↦
          funext fun i ↦ e.injective (congrFun h i)
        refine ⟨S.image (fun w ↦ e ∘ w), ?_, ?_⟩
        · rw [Finset.card_image_of_injective S hinj, hcard]
        · intro w hw; obtain ⟨w', hw', rfl⟩ := Finset.mem_image.mp hw
          have hcomp : assignTuple y (e ∘ w') (e ∘ a) = e ∘ assignTuple y w' a := by
            ext k; dsimp only [Function.comp_apply]; by_cases hk : k ∈ Set.range y
            · obtain ⟨i, rfl⟩ := hk; simp
            · rw [assignTuple_apply_of_notMem y _ (e ∘ a) hk,
                assignTuple_apply_of_notMem y w' a hk]; rfl
          rw [hcomp]
          exact ⟨(ih₁ _).mpr (hS w' hw').1, (ih₂ _).mpr (hS w' hw').2⟩
  exact hraw φ.raw a

end MTFormula

lemma mt_eval_count_iff_card_filter {t : ℕ} {V : Type*} [Fintype V]
    (G : SimpleGraph V) (n : ℕ) (x y z : Fin t ↪ Fin (3 * t))
    (hxy hyz) (φ ψ : MTFormula t) (hφ hψ) (a : Fin (3 * t) → V)
    [DecidablePred fun w : Fin t → V ↦
      φ.Eval G (assignTuple y w a) ∧ ψ.Eval G (assignTuple y w a)] :
    (MTFormula.count n x y z hxy hyz φ ψ hφ hψ).Eval G a ↔
      n ≤ (Finset.univ.filter fun w : Fin t → V ↦
        φ.Eval G (assignTuple y w a) ∧ ψ.Eval G (assignTuple y w a)).card :=
  ⟨fun ⟨_, hs_eq, hs⟩ ↦ hs_eq ▸ Finset.card_le_card fun w hw ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ w, hs w hw⟩,
    fun hn ↦ by
      obtain ⟨S, hs_sub, hs_card⟩ := Finset.exists_subset_card_eq hn
      exact ⟨S, hs_card, fun _ hw ↦ (Finset.mem_filter.mp (hs_sub hw)).2⟩⟩

/-- Canonical first block `0 .. t - 1` of variables in `Fin (3 * t)`. -/
@[expose] def canonicalX (t : ℕ) : Fin t ↪ Fin (3 * t) :=
  ⟨fun i ↦ ⟨i.1, by omega⟩, fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
/-- Canonical second block `t .. 2 * t - 1` of variables in `Fin (3 * t)`. -/
@[expose] def canonicalY (t : ℕ) : Fin t ↪ Fin (3 * t) :=
  ⟨fun i ↦ ⟨t + i.1, by omega⟩,
    fun _ _ h ↦ Fin.ext (by have h' := congrArg Fin.val h; dsimp at h'; omega)⟩
/-- Canonical third block `2 * t .. 3 * t - 1` of variables in `Fin (3 * t)`. -/
@[expose] def canonicalZ (t : ℕ) : Fin t ↪ Fin (3 * t) :=
  ⟨fun i ↦ ⟨2 * t + i.1, by omega⟩,
    fun _ _ h ↦ Fin.ext (by have h' := congrArg Fin.val h; dsimp at h'; omega)⟩

@[simp] lemma canonicalX_apply (t : ℕ) (i : Fin t) : (canonicalX t i).1 = i.1 := rfl
@[simp] lemma canonicalY_apply (t : ℕ) (i : Fin t) : (canonicalY t i).1 = t + i.1 := rfl
@[simp] lemma canonicalZ_apply (t : ℕ) (i : Fin t) : (canonicalZ t i).1 = 2 * t + i.1 := rfl

lemma disjoint_canonicalX_canonicalY (t : ℕ) :
    Disjoint (Set.range (canonicalX t)) (Set.range (canonicalY t)) := by
  rw [Set.disjoint_left]; rintro _ ⟨i, rfl⟩ ⟨j, hj⟩
  have h := congrArg Fin.val hj; simp only [canonicalX_apply, canonicalY_apply] at h; omega
lemma disjoint_canonicalY_canonicalZ (t : ℕ) :
    Disjoint (Set.range (canonicalY t)) (Set.range (canonicalZ t)) := by
  rw [Set.disjoint_left]; rintro _ ⟨i, rfl⟩ ⟨j, hj⟩
  have h := congrArg Fin.val hj; simp only [canonicalY_apply, canonicalZ_apply] at h; omega
lemma disjoint_canonicalX_canonicalZ (t : ℕ) :
    Disjoint (Set.range (canonicalX t)) (Set.range (canonicalZ t)) := by
  rw [Set.disjoint_left]; rintro _ ⟨i, rfl⟩ ⟨j, hj⟩
  have h := congrArg Fin.val hj; simp only [canonicalX_apply, canonicalZ_apply] at h; omega

lemma mem_image_canonicalXY_iff {t : ℕ} (k : Fin (3 * t)) :
    k ∈ Finset.univ.image (canonicalX t) ∪ Finset.univ.image (canonicalY t) ↔ k.1 < 2 * t := by
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Fin.ext_iff]
  constructor
  · rintro (⟨i, hi⟩ | ⟨i, hi⟩) <;> simp only [canonicalX_apply, canonicalY_apply] at hi <;> omega
  · intro hk; by_cases h1 : k.1 < t
    · exact Or.inl ⟨⟨k.1, h1⟩, rfl⟩
    · exact Or.inr ⟨⟨k.1 - t, by omega⟩, by simp; omega⟩

/-- Extend `(r, s)` on `0 .. 2 * t - 1` to `Fin (3 * t) → V` for `1 ≤ t`. -/
@[expose]
def padAssign2t {t : ℕ} (ht : 1 ≤ t) {V : Type*} (r s : Fin t → V) (k : Fin (3 * t)) : V :=
  if h1 : k.1 < t then r ⟨k.1, h1⟩
  else if h2 : k.1 < 2 * t then s ⟨k.1 - t, by omega⟩
  else r ⟨0, ht⟩

lemma padAssign2t_comp_equiv {t : ℕ} (ht : 1 ≤ t) {V W : Type*} (e : V ≃ W)
    (r s : Fin t → V) : padAssign2t ht (e ∘ r) (e ∘ s) = e ∘ padAssign2t ht r s := by
  ext k; dsimp only [padAssign2t, Function.comp_apply]; split_ifs <;> rfl

@[simp]
lemma padAssign2t_comp_canonicalX {t : ℕ} (ht : 1 ≤ t) {V : Type*} (r s : Fin t → V) :
    padAssign2t ht r s ∘ canonicalX t = r := by
  ext i; simp [padAssign2t, i.isLt]

@[simp]
lemma padAssign2t_comp_canonicalY {t : ℕ} (ht : 1 ≤ t) {V : Type*} (r s : Fin t → V) :
    padAssign2t ht r s ∘ canonicalY t = s := by
  ext i; have hi := i.isLt
  have h1 : ¬ t + i.1 < t := by omega
  have h2 : t + i.1 < 2 * t := by omega
  change (if h : t + i.1 < t then r ⟨t + i.1, h⟩
    else if h' : t + i.1 < 2 * t then s ⟨t + i.1 - t, by omega⟩ else r ⟨0, ht⟩) = s i
  rw [dite_eq_right h1, dite_eq_left h2]
  exact congrArg s (Fin.ext (by dsimp; omega))

lemma padAssign2t_apply_of_lt {t : ℕ} (ht : 1 ≤ t) {V : Type*} (r s : Fin t → V)
    {k : Fin (3 * t)} (hk : k.1 < 2 * t) :
    padAssign2t ht r s k = concatTuple r s ⟨k.1, hk⟩ := by
  by_cases h1 : k.1 < t
  · have hcast : (⟨k.1, hk⟩ : Fin (2 * t)) = joinFin t (.inl ⟨k.1, h1⟩) :=
      Fin.ext (by simp [joinFin_inl])
    simp [padAssign2t, h1, hcast]
  · have hcast : (⟨k.1, hk⟩ : Fin (2 * t)) = joinFin t (.inr ⟨k.1 - t, by omega⟩) :=
      Fin.ext (by simp [joinFin_inr]; omega)
    simp [padAssign2t, h1, hk, hcast]

/-- Equivalence of two graphs `G` and `H` with respect to $\mathsf{M}^t$-sentences. -/
@[expose] def MTEquiv (t : ℕ) {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  ∀ φ : MTFormula t, φ.IsSentence →
    ((∃ a : Fin (3 * t) → V, φ.Eval G a) ↔ (∃ b : Fin (3 * t) → W, φ.Eval H b))

lemma mTEquiv_def (t : ℕ) {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) :
    MTEquiv t G H = (∀ φ : MTFormula t, φ.IsSentence →
      ((∃ a : Fin (3 * t) → V, φ.Eval G a) ↔ (∃ b : Fin (3 * t) → W, φ.Eval H b))) := rfl

lemma MTEquiv.nonempty_iff {t : ℕ} (ht : 1 ≤ t) {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} (h : MTEquiv t G H) :
    Nonempty V ↔ Nonempty W := by
  let i0 : Fin (3 * t) := canonicalX t ⟨0, ht⟩
  have hsub1 : (MTFormula.eq i0 i0).freeVars ⊆
      Finset.univ.image (canonicalY t) ∪ Finset.univ.image (canonicalX t) := by
    intro k hk; simp only [MTFormula.freeVars_eq, Finset.mem_insert,
      Finset.mem_singleton, or_self] at hk
    subst hk; exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have hsub2 : (MTFormula.eq i0 i0).freeVars ⊆
      Finset.univ.image (canonicalX t) ∪ Finset.univ.image (canonicalZ t) := by
    intro k hk; simp only [MTFormula.freeVars_eq, Finset.mem_insert,
      Finset.mem_singleton, or_self] at hk
    subst hk; exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  let φ : MTFormula t :=
    MTFormula.count 1 (canonicalY t) (canonicalX t) (canonicalZ t)
      (disjoint_canonicalX_canonicalY t).symm (disjoint_canonicalX_canonicalZ t)
      (.eq i0 i0) (.eq i0 i0) hsub1 hsub2
  have hsent : φ.IsSentence := by
    rw [MTFormula.isSentence_iff]; ext k
    simp only [φ, MTFormula.freeVars_count, MTFormula.freeVars_eq, Finset.mem_sdiff,
      Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, or_self, Finset.mem_image,
      Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_and, not_not]
    rintro rfl; exact ⟨⟨0, ht⟩, rfl⟩
  have hV : (∃ a : Fin (3 * t) → V, φ.Eval G a) ↔ Nonempty V :=
    ⟨fun ⟨a, _⟩ ↦ ⟨a i0⟩, fun ⟨v⟩ ↦ ⟨fun _ ↦ v, {fun _ ↦ v}, Finset.card_singleton _,
      fun _ _ ↦ ⟨rfl, rfl⟩⟩⟩
  have hW : (∃ b : Fin (3 * t) → W, φ.Eval H b) ↔ Nonempty W :=
    ⟨fun ⟨b, _⟩ ↦ ⟨b i0⟩, fun ⟨w⟩ ↦ ⟨fun _ ↦ w, {fun _ ↦ w}, Finset.card_singleton _,
      fun _ _ ↦ ⟨rfl, rfl⟩⟩⟩
  exact hV.symm.trans ((h φ hsent).trans hW)

end MTLogic

end Papers.arxiv_2302_10538
