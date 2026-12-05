module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: O. G. Styrt, "Groups $\Gamma_n^4$:
   algebraic properties", arXiv:2309.17317, https://arxiv.org/abs/2309.17317v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sort
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.PresentedGroup
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group

/-!
# Presentation and basic relations of the groups $\Gamma_n^4$

This module defines the Manturov--Nikonov groups $\Gamma_n^4$ by generators and relations,
following Section 1 of O. G. Styrt, *Groups $\Gamma_n^4$: algebraic properties*
(`arXiv:2309.17317`).

For a natural number $n$, the generators $d_{(ijkl)}$ (also written $s_{ik}^{jl}$) are indexed by
ordered 4-tuples $(i, j, k, l)$ of pairwise distinct elements of $[n] = \{0, \dots, n - 1\}$,
subject to:
1. every generator is an involution ($s^2 = e$);
2. generators supported on 4-element subsets $P, Q \subseteq [n]$ with $|P \cap Q| \le 2$ commute;
3. $s_{ik}^{jl} = s_{ki}^{jl} = s_{ik}^{lj} = s_{jl}^{ik}$;
4. for pairwise distinct $i, j, k, l, m \in [n]$,
   $s_{ik}^{jl} s_{il}^{jm} s_{jl}^{km} s_{ik}^{jm} s_{il}^{km} = e$.

## Main declarations

* `Papers.arxiv_2309_17317.Gamma4Gen`: ordered 4-tuples of pairwise distinct elements of `Fin n`.
* `Papers.arxiv_2309_17317.Gamma4Rel` and `Papers.arxiv_2309_17317.gamma4RelSet`: the defining
  relators of $\Gamma_n^4$.
* `Papers.arxiv_2309_17317.Gamma4`: the finitely presented group $\Gamma_n^4$.
* `Papers.arxiv_2309_17317.gen`: the generator $s_{ik}^{jl} = d_{(ijkl)} \in \Gamma_n^4$.
* `Papers.arxiv_2309_17317.genSet` and `Papers.arxiv_2309_17317.genSetOf`: the generating set
  $S$ and the support fibers $S_P$ for $P \in C_{[n]}^4$.
* `Papers.arxiv_2309_17317.pentagon_rel_alt` and `Papers.arxiv_2309_17317.pentagon_cycle`:
  the alternate Relation 4 form and the cyclic 5-term relation (Equation (1)).
* `Papers.arxiv_2309_17317.finset_genSet_card_le` and
  `Papers.arxiv_2309_17317.exists_finset_genSet_card_le`: finite enumeration of $S$ of size at
  most $3 \binom{n}{4}$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2309.17317`), Section 1
(relations `\ref{inv}`, `\ref{comm}`, `\ref{sym}`, `\ref{pent}`, and Equation `(1)` `\ref{pen}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2309_17317

open scoped commutatorElement

/-- Ordered 4-tuples `(i, j, k, l)` of pairwise distinct elements of `Fin n`, indexing the
generators `s_{ik}^{jl} = d_{(ijkl)}` of `Γ_n^4`. -/
@[ext]
structure Gamma4Gen (n : ℕ) where
  /-- First lower index `i`. -/
  i : Fin n
  /-- First upper index `j`. -/
  j : Fin n
  /-- Second lower index `k`. -/
  k : Fin n
  /-- Second upper index `l`. -/
  l : Fin n
  /-- Distinctness `i ≠ j`. -/
  hij : i ≠ j
  /-- Distinctness `i ≠ k`. -/
  hik : i ≠ k
  /-- Distinctness `i ≠ l`. -/
  hil : i ≠ l
  /-- Distinctness `j ≠ k`. -/
  hjk : j ≠ k
  /-- Distinctness `j ≠ l`. -/
  hjl : j ≠ l
  /-- Distinctness `k ≠ l`. -/
  hkl : k ≠ l
deriving DecidableEq

namespace Gamma4Gen

/-- The 4-element subset `{g.i, g.j, g.k, g.l} ⊆ Fin n` supporting a generator `g`. -/
def support {n : ℕ} (g : Gamma4Gen n) : Finset (Fin n) :=
  {g.i, g.j, g.k, g.l}

/-- Definitional unfolding of `Gamma4Gen.support`. -/
theorem support_def {n : ℕ} (g : Gamma4Gen n) :
    g.support = {g.i, g.j, g.k, g.l} := by
  unfold support; rfl

/-- The support of any generator in `Gamma4Gen n` has cardinality `4`. -/
@[simp]
theorem card_support {n : ℕ} (g : Gamma4Gen n) : g.support.card = 4 := by
  simp only [support, Finset.mem_insert, Finset.mem_singleton, not_or, g.hij, g.hik, g.hil,
    g.hjk, g.hjl, g.hkl, not_false_eq_true, and_self, Finset.card_insert_of_notMem,
    Finset.card_singleton]

/-- Swap the two lower indices `(i, k) ↦ (k, i)` of a generator `s_{ik}^{jl}`. -/
def swapLeft {n : ℕ} (g : Gamma4Gen n) : Gamma4Gen n where
  i := g.k
  j := g.j
  k := g.i
  l := g.l
  hij := g.hjk.symm
  hik := g.hik.symm
  hil := g.hkl
  hjk := g.hij.symm
  hjl := g.hjl
  hkl := g.hil

@[simp]
theorem swapLeft_i {n : ℕ} (g : Gamma4Gen n) : g.swapLeft.i = g.k := by unfold swapLeft; rfl

@[simp]
theorem swapLeft_j {n : ℕ} (g : Gamma4Gen n) : g.swapLeft.j = g.j := by unfold swapLeft; rfl

@[simp]
theorem swapLeft_k {n : ℕ} (g : Gamma4Gen n) : g.swapLeft.k = g.i := by unfold swapLeft; rfl

@[simp]
theorem swapLeft_l {n : ℕ} (g : Gamma4Gen n) : g.swapLeft.l = g.l := by unfold swapLeft; rfl

/-- Swap the two upper indices `(j, l) ↦ (l, j)` of a generator `s_{ik}^{jl}`. -/
def swapRight {n : ℕ} (g : Gamma4Gen n) : Gamma4Gen n where
  i := g.i
  j := g.l
  k := g.k
  l := g.j
  hij := g.hil
  hik := g.hik
  hil := g.hij
  hjk := g.hkl.symm
  hjl := g.hjl.symm
  hkl := g.hjk.symm

@[simp]
theorem swapRight_i {n : ℕ} (g : Gamma4Gen n) : g.swapRight.i = g.i := by unfold swapRight; rfl

@[simp]
theorem swapRight_j {n : ℕ} (g : Gamma4Gen n) : g.swapRight.j = g.l := by unfold swapRight; rfl

@[simp]
theorem swapRight_k {n : ℕ} (g : Gamma4Gen n) : g.swapRight.k = g.k := by unfold swapRight; rfl

@[simp]
theorem swapRight_l {n : ℕ} (g : Gamma4Gen n) : g.swapRight.l = g.j := by unfold swapRight; rfl

/-- Swap the lower and upper pairs `(i, k) ↔ (j, l)` of a generator `s_{ik}^{jl}`. -/
def swapPairs {n : ℕ} (g : Gamma4Gen n) : Gamma4Gen n where
  i := g.j
  j := g.i
  k := g.l
  l := g.k
  hij := g.hij.symm
  hik := g.hjl
  hil := g.hjk
  hjk := g.hil
  hjl := g.hik
  hkl := g.hkl.symm

@[simp]
theorem swapPairs_i {n : ℕ} (g : Gamma4Gen n) : g.swapPairs.i = g.j := by unfold swapPairs; rfl

@[simp]
theorem swapPairs_j {n : ℕ} (g : Gamma4Gen n) : g.swapPairs.j = g.i := by unfold swapPairs; rfl

@[simp]
theorem swapPairs_k {n : ℕ} (g : Gamma4Gen n) : g.swapPairs.k = g.l := by unfold swapPairs; rfl

@[simp]
theorem swapPairs_l {n : ℕ} (g : Gamma4Gen n) : g.swapPairs.l = g.k := by unfold swapPairs; rfl

end Gamma4Gen

/-- Inductive predicate characterizing the defining relators of `Γ_n^4` in
`FreeGroup (Gamma4Gen n)`, corresponding to Relations 1--4 (`inv`, `comm`, `sym`, `pent`). -/
inductive Gamma4Rel (n : ℕ) : FreeGroup (Gamma4Gen n) → Prop
  /-- Relation 1: every generator `g` is an involution (`g * g = 1`). -/
  | inv (g : Gamma4Gen n) :
      Gamma4Rel n (FreeGroup.of g * FreeGroup.of g)
  /-- Relation 2: generators whose supports intersect in at most `2` elements commute. -/
  | comm (g₁ g₂ : Gamma4Gen n) (h : (g₁.support ∩ g₂.support).card ≤ 2) :
      Gamma4Rel n (⁅FreeGroup.of g₁, FreeGroup.of g₂⁆)
  /-- Relation 3a: `s_{ik}^{jl} = s_{ki}^{jl}`. -/
  | symm_left (g : Gamma4Gen n) :
      Gamma4Rel n (FreeGroup.of g * (FreeGroup.of g.swapLeft)⁻¹)
  /-- Relation 3b: `s_{ik}^{jl} = s_{ik}^{lj}`. -/
  | symm_right (g : Gamma4Gen n) :
      Gamma4Rel n (FreeGroup.of g * (FreeGroup.of g.swapRight)⁻¹)
  /-- Relation 3c: `s_{ik}^{jl} = s_{jl}^{ik}`. -/
  | symm_swap (g : Gamma4Gen n) :
      Gamma4Rel n (FreeGroup.of g * (FreeGroup.of g.swapPairs)⁻¹)
  /-- Relation 4: for pairwise distinct `i, j, k, l, m : Fin n`,
  `s_{ik}^{jl} * s_{il}^{jm} * s_{jl}^{km} * s_{ik}^{jm} * s_{il}^{km} = 1`. -/
  | pent (i j k l m : Fin n)
      (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (him : i ≠ m)
      (hjk : j ≠ k) (hjl : j ≠ l) (hjm : j ≠ m)
      (hkl : k ≠ l) (hkm : k ≠ m) (hlm : l ≠ m) :
      Gamma4Rel n
        (FreeGroup.of ⟨i, j, k, l, hij, hik, hil, hjk, hjl, hkl⟩ *
          FreeGroup.of ⟨i, j, l, m, hij, hil, him, hjl, hjm, hlm⟩ *
          FreeGroup.of ⟨j, k, l, m, hjk, hjl, hjm, hkl, hkm, hlm⟩ *
          FreeGroup.of ⟨i, j, k, m, hij, hik, him, hjk, hjm, hkm⟩ *
          FreeGroup.of ⟨i, k, l, m, hik, hil, him, hkl, hkm, hlm⟩)

/-- The defining relator set of `Γ_n^4` in `FreeGroup (Gamma4Gen n)`. -/
def gamma4RelSet (n : ℕ) : Set (FreeGroup (Gamma4Gen n)) :=
  {w | Gamma4Rel n w}

/-- Definitional unfolding of `gamma4RelSet`. -/
theorem gamma4RelSet_def (n : ℕ) :
    gamma4RelSet n = {w | Gamma4Rel n w} := by
  unfold gamma4RelSet; rfl

/-- The group `Γ_n^4`, defined by generators `Gamma4Gen n` and Relations 1--4
(`gamma4RelSet n`). -/
abbrev Gamma4 (n : ℕ) : Type :=
  PresentedGroup (gamma4RelSet n)

/-- The generator `s_{ik}^{jl} = d_{(ijkl)} ∈ Γ_n^4` for pairwise distinct `i, j, k, l : Fin n`. -/
def gen {n : ℕ} (i j k l : Fin n) (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) : Gamma4 n :=
  PresentedGroup.of ⟨i, j, k, l, hij, hik, hil, hjk, hjl, hkl⟩

/-- Definitional unfolding of `gen`. -/
theorem gen_def {n : ℕ} (i j k l : Fin n) (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    gen i j k l hij hik hil hjk hjl hkl =
      PresentedGroup.of ⟨i, j, k, l, hij, hik, hil, hjk, hjl, hkl⟩ := by
  unfold gen; rfl

/-- The generating set `S` of `Γ_n^4` consisting of all elements `s_{ik}^{jl}`. -/
def genSet (n : ℕ) : Set (Gamma4 n) :=
  Set.range (PresentedGroup.of : Gamma4Gen n → Gamma4 n)

/-- Definitional unfolding of `genSet`. -/
theorem genSet_def (n : ℕ) :
    genSet n = Set.range (PresentedGroup.of : Gamma4Gen n → Gamma4 n) := by
  unfold genSet; rfl

/-- For a subset `P ⊆ Fin n`, the subset `S_P ⊆ S` of generators supported on `P`. -/
def genSetOf (n : ℕ) (P : Finset (Fin n)) : Set (Gamma4 n) :=
  {s : Gamma4 n | ∃ g : Gamma4Gen n, g.support = P ∧ PresentedGroup.of g = s}

/-- Definitional unfolding of `genSetOf`. -/
theorem genSetOf_def (n : ℕ) (P : Finset (Fin n)) :
    genSetOf n P =
      {s : Gamma4 n | ∃ g : Gamma4Gen n, g.support = P ∧ PresentedGroup.of g = s} := by
  unfold genSetOf; rfl

/-- Membership in `genSetOf n P`. -/
@[simp, grind =]
theorem mem_genSetOf_iff {n : ℕ} {P : Finset (Fin n)} {s : Gamma4 n} :
    s ∈ genSetOf n P ↔ ∃ g : Gamma4Gen n, g.support = P ∧ PresentedGroup.of g = s := by
  unfold genSetOf; rfl

/-- Every element of `genSetOf n P` lies in `genSet n`. -/
theorem genSetOf_subset_genSet {n : ℕ} (P : Finset (Fin n)) :
    genSetOf n P ⊆ genSet n := by
  rintro _ ⟨g, _, rfl⟩
  rw [genSet_def]
  exact ⟨g, rfl⟩

/-- Every `gen i j k l ...` belongs to `genSetOf n {i, j, k, l}`. -/
theorem gen_mem_genSetOf {n : ℕ} (i j k l : Fin n) (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    gen i j k l hij hik hil hjk hjl hkl ∈ genSetOf n {i, j, k, l} := by
  rw [mem_genSetOf_iff, gen_def]
  exact ⟨⟨i, j, k, l, hij, hik, hil, hjk, hjl, hkl⟩, rfl, rfl⟩

/-- Every `gen i j k l ...` belongs to `genSet n`. -/
theorem gen_mem_genSet {n : ℕ} (i j k l : Fin n) (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    gen i j k l hij hik hil hjk hjl hkl ∈ genSet n :=
  genSetOf_subset_genSet _ (gen_mem_genSetOf i j k l hij hik hil hjk hjl hkl)

/-- Every generator `g : Gamma4Gen n` squares to `1` in `Γ_n^4` (Relation 1). -/
@[simp]
theorem of_mul_self {n : ℕ} (g : Gamma4Gen n) :
    (PresentedGroup.of g : Gamma4 n) * PresentedGroup.of g = 1 := by
  have hrel : FreeGroup.of g * FreeGroup.of g ∈ gamma4RelSet n := by
    rw [gamma4RelSet_def]; exact Gamma4Rel.inv g
  have h := PresentedGroup.one_of_mem hrel
  simpa only [PresentedGroup.of, map_mul] using h

/-- Every element of `genSet n` squares to `1` in `Γ_n^4` (Relation 1). -/
theorem genSet_mul_self {n : ℕ} {s : Gamma4 n} (hs : s ∈ genSet n) : s * s = 1 := by
  rw [genSet_def] at hs
  obtain ⟨g, rfl⟩ := hs
  exact of_mul_self g

/-- Every element of `genSet n` equals its own inverse in `Γ_n^4`. -/
theorem genSet_inv {n : ℕ} {s : Gamma4 n} (hs : s ∈ genSet n) : s⁻¹ = s :=
  inv_eq_of_mul_eq_one_right (genSet_mul_self hs)

/-- Every `gen i j k l ...` squares to `1` in `Γ_n^4`. -/
@[simp]
theorem gen_mul_self {n : ℕ} (i j k l : Fin n) (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    gen i j k l hij hik hil hjk hjl hkl * gen i j k l hij hik hil hjk hjl hkl = 1 := by
  rw [gen_def]
  exact of_mul_self _

/-- Every `gen i j k l ...` equals its own inverse in `Γ_n^4`. -/
@[simp]
theorem gen_inv {n : ℕ} (i j k l : Fin n) (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    (gen i j k l hij hik hil hjk hjl hkl)⁻¹ = gen i j k l hij hik hil hjk hjl hkl :=
  genSet_inv (gen_mem_genSet i j k l hij hik hil hjk hjl hkl)

/-- Relation 2: if `s₁ ∈ S_P`, `s₂ ∈ S_Q`, and `(P ∩ Q).card ≤ 2`, then `s₁` and
`s₂` commute in `Γ_n^4`. -/
theorem commute_of_card_inter_le_two {n : ℕ} {P Q : Finset (Fin n)} {s₁ s₂ : Gamma4 n}
    (hs₁ : s₁ ∈ genSetOf n P) (hs₂ : s₂ ∈ genSetOf n Q) (hcard : (P ∩ Q).card ≤ 2) :
    Commute s₁ s₂ := by
  rw [mem_genSetOf_iff] at hs₁ hs₂
  obtain ⟨g₁, rfl, rfl⟩ := hs₁
  obtain ⟨g₂, rfl, rfl⟩ := hs₂
  have hrel : ⁅FreeGroup.of g₁, FreeGroup.of g₂⁆ ∈ gamma4RelSet n := by
    rw [gamma4RelSet_def]; exact Gamma4Rel.comm g₁ g₂ hcard
  have h := PresentedGroup.one_of_mem hrel
  rw [← commutatorElement_eq_one_iff_commute]
  simpa only [PresentedGroup.of, map_commutatorElement] using h

/-- Relation 2 in commutator form: `⁅s₁, s₂⁆ = 1` when `(P ∩ Q).card ≤ 2`. -/
theorem commutator_eq_one_of_card_inter_le_two {n : ℕ} {P Q : Finset (Fin n)} {s₁ s₂ : Gamma4 n}
    (hs₁ : s₁ ∈ genSetOf n P) (hs₂ : s₂ ∈ genSetOf n Q) (hcard : (P ∩ Q).card ≤ 2) :
    ⁅s₁, s₂⁆ = 1 :=
  commutatorElement_eq_one_iff_commute.mpr (commute_of_card_inter_le_two hs₁ hs₂ hcard)

/-- Relation 3a: `s_{ik}^{jl} = s_{ki}^{jl}`. -/
theorem of_swapLeft {n : ℕ} (g : Gamma4Gen n) :
    (PresentedGroup.of g : Gamma4 n) = PresentedGroup.of g.swapLeft := by
  have hrel : FreeGroup.of g * (FreeGroup.of g.swapLeft)⁻¹ ∈ gamma4RelSet n := by
    rw [gamma4RelSet_def]; exact Gamma4Rel.symm_left g
  have h := PresentedGroup.one_of_mem hrel
  simp only [map_mul, map_inv] at h
  exact mul_inv_eq_one.mp h

/-- Relation 3b: `s_{ik}^{jl} = s_{ik}^{lj}`. -/
theorem of_swapRight {n : ℕ} (g : Gamma4Gen n) :
    (PresentedGroup.of g : Gamma4 n) = PresentedGroup.of g.swapRight := by
  have hrel : FreeGroup.of g * (FreeGroup.of g.swapRight)⁻¹ ∈ gamma4RelSet n := by
    rw [gamma4RelSet_def]; exact Gamma4Rel.symm_right g
  have h := PresentedGroup.one_of_mem hrel
  simp only [map_mul, map_inv] at h
  exact mul_inv_eq_one.mp h

/-- Relation 3c: `s_{ik}^{jl} = s_{jl}^{ik}`. -/
theorem of_swapPairs {n : ℕ} (g : Gamma4Gen n) :
    (PresentedGroup.of g : Gamma4 n) = PresentedGroup.of g.swapPairs := by
  have hrel : FreeGroup.of g * (FreeGroup.of g.swapPairs)⁻¹ ∈ gamma4RelSet n := by
    rw [gamma4RelSet_def]; exact Gamma4Rel.symm_swap g
  have h := PresentedGroup.one_of_mem hrel
  simp only [map_mul, map_inv] at h
  exact mul_inv_eq_one.mp h

/-- Relation 3a on explicit indices: `s_{ik}^{jl} = s_{ki}^{jl}`. -/
theorem gen_symm_left {n : ℕ} (i j k l : Fin n) (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    gen i j k l hij hik hil hjk hjl hkl =
      gen k j i l hjk.symm hik.symm hkl hij.symm hjl hil := by
  rw [gen_def, gen_def]
  have h := of_swapLeft ⟨i, j, k, l, hij, hik, hil, hjk, hjl, hkl⟩
  unfold Gamma4Gen.swapLeft at h
  exact h

/-- Relation 3b on explicit indices: `s_{ik}^{jl} = s_{ik}^{lj}`. -/
theorem gen_symm_right {n : ℕ} (i j k l : Fin n) (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    gen i j k l hij hik hil hjk hjl hkl =
      gen i l k j hil hik hij hkl.symm hjl.symm hjk.symm := by
  rw [gen_def, gen_def]
  have h := of_swapRight ⟨i, j, k, l, hij, hik, hil, hjk, hjl, hkl⟩
  unfold Gamma4Gen.swapRight at h
  exact h

/-- Relation 3c on explicit indices: `s_{ik}^{jl} = s_{jl}^{ik}`. -/
theorem gen_symm_swap {n : ℕ} (i j k l : Fin n) (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    gen i j k l hij hik hil hjk hjl hkl =
      gen j i l k hij.symm hjl hjk hil hik hkl.symm := by
  rw [gen_def, gen_def]
  have h := of_swapPairs ⟨i, j, k, l, hij, hik, hil, hjk, hjl, hkl⟩
  unfold Gamma4Gen.swapPairs at h
  exact h

/-- Relation 4: for pairwise distinct `i, j, k, l, m : Fin n`,
`s_{ik}^{jl} * s_{il}^{jm} * s_{jl}^{km} * s_{ik}^{jm} * s_{il}^{km} = 1`. -/
theorem pentagon_rel {n : ℕ} (i j k l m : Fin n)
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (him : i ≠ m)
    (hjk : j ≠ k) (hjl : j ≠ l) (hjm : j ≠ m)
    (hkl : k ≠ l) (hkm : k ≠ m) (hlm : l ≠ m) :
    gen i j k l hij hik hil hjk hjl hkl *
      gen i j l m hij hil him hjl hjm hlm *
      gen j k l m hjk hjl hjm hkl hkm hlm *
      gen i j k m hij hik him hjk hjm hkm *
      gen i k l m hik hil him hkl hkm hlm = 1 := by
  have hrel :
      FreeGroup.of ⟨i, j, k, l, hij, hik, hil, hjk, hjl, hkl⟩ *
        FreeGroup.of ⟨i, j, l, m, hij, hil, him, hjl, hjm, hlm⟩ *
        FreeGroup.of ⟨j, k, l, m, hjk, hjl, hjm, hkl, hkm, hlm⟩ *
        FreeGroup.of ⟨i, j, k, m, hij, hik, him, hjk, hjm, hkm⟩ *
        FreeGroup.of ⟨i, k, l, m, hik, hil, him, hkl, hkm, hlm⟩ ∈ gamma4RelSet n := by
    rw [gamma4RelSet_def]
    exact Gamma4Rel.pent i j k l m hij hik hil him hjk hjl hjm hkl hkm hlm
  have h := PresentedGroup.one_of_mem hrel
  simpa only [gen_def, PresentedGroup.of, map_mul] using h

/-- Relation 4 (alternate symmetric form): for pairwise distinct `i, j, k, l, m : Fin n`,
`s_{ki}^{lj} * s_{il}^{jm} * s_{lj}^{mk} * s_{jm}^{ki} * s_{mk}^{il} = 1`. -/
theorem pentagon_rel_alt {n : ℕ} (i j k l m : Fin n)
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (him : i ≠ m)
    (hjk : j ≠ k) (hjl : j ≠ l) (hjm : j ≠ m)
    (hkl : k ≠ l) (hkm : k ≠ m) (hlm : l ≠ m) :
    gen k l i j hkl hik.symm hjk.symm hil.symm hjl.symm hij *
      gen i j l m hij hil him hjl hjm hlm *
      gen l m j k hlm hjl.symm hkl.symm hjm.symm hkm.symm hjk *
      gen j k m i hjk hjm hij.symm hkm hik.symm him.symm *
      gen m i k l him.symm hkm.symm hlm.symm hik hil hkl = 1 := by
  have h1 : gen i j k l hij hik hil hjk hjl hkl =
      gen k l i j hkl hik.symm hjk.symm hil.symm hjl.symm hij := by
    rw [gen_symm_left i j k l, gen_symm_right k j i l]
  have h3 : gen j k l m hjk hjl hjm hkl hkm hlm =
      gen l m j k hlm hjl.symm hkl.symm hjm.symm hkm.symm hjk := by
    rw [gen_symm_left j k l m, gen_symm_right l k j m]
  have h4 : gen i j k m hij hik him hjk hjm hkm =
      gen j k m i hjk hjm hij.symm hkm hik.symm him.symm := by
    rw [gen_symm_swap i j k m, gen_symm_right j i m k]
  have h5 : gen i k l m hik hil him hkl hkm hlm =
      gen m i k l him.symm hkm.symm hlm.symm hik hil hkl := by
    rw [gen_symm_swap i k l m, gen_symm_left k i m l]
  rw [← h1, ← h3, ← h4, ← h5]
  exact pentagon_rel i j k l m hij hik hil him hjk hjl hjm hkl hkm hlm

/-- Cyclic 5-term pentagon identity: for pairwise distinct `k₁, k₂, k₃, k₄, k₅ : Fin n`,
`s_{k₁ k₂}^{k₃ k₄} * s_{k₂ k₃}^{k₄ k₅} * s_{k₃ k₄}^{k₅ k₁} * s_{k₄ k₅}^{k₁ k₂} *
s_{k₅ k₁}^{k₂ k₃} = 1`. -/
theorem pentagon_cycle {n : ℕ} (k₁ k₂ k₃ k₄ k₅ : Fin n)
    (h₁₂ : k₁ ≠ k₂) (h₁₃ : k₁ ≠ k₃) (h₁₄ : k₁ ≠ k₄) (h₁₅ : k₁ ≠ k₅)
    (h₂₃ : k₂ ≠ k₃) (h₂₄ : k₂ ≠ k₄) (h₂₅ : k₂ ≠ k₅)
    (h₃₄ : k₃ ≠ k₄) (h₃₅ : k₃ ≠ k₅) (h₄₅ : k₄ ≠ k₅) :
    gen k₁ k₃ k₂ k₄ h₁₃ h₁₂ h₁₄ h₂₃.symm h₃₄ h₂₄ *
      gen k₂ k₄ k₃ k₅ h₂₄ h₂₃ h₂₅ h₃₄.symm h₄₅ h₃₅ *
      gen k₃ k₅ k₄ k₁ h₃₅ h₃₄ h₁₃.symm h₄₅.symm h₁₅.symm h₁₄.symm *
      gen k₄ k₁ k₅ k₂ h₁₄.symm h₄₅ h₂₄.symm h₁₅ h₁₂ h₂₅.symm *
      gen k₅ k₂ k₁ k₃ h₂₅.symm h₁₅.symm h₃₅.symm h₁₂.symm h₂₃ h₁₃ = 1 := by
  have hp := pentagon_rel k₂ k₄ k₁ k₃ k₅ h₂₄ h₁₂.symm h₂₃ h₂₅ h₁₄.symm h₃₄.symm h₄₅ h₁₃ h₁₅ h₃₅
  have h1 : gen k₂ k₄ k₁ k₃ h₂₄ h₁₂.symm h₂₃ h₁₄.symm h₃₄.symm h₁₃ =
      gen k₁ k₃ k₂ k₄ h₁₃ h₁₂ h₁₄ h₂₃.symm h₃₄ h₂₄ := by
    rw [gen_symm_left k₂ k₄ k₁ k₃, gen_symm_right k₁ k₄ k₂ k₃]
  have h3 : gen k₄ k₁ k₃ k₅ h₁₄.symm h₃₄.symm h₄₅ h₁₃ h₁₅ h₃₅ =
      gen k₃ k₅ k₄ k₁ h₃₅ h₃₄ h₁₃.symm h₄₅.symm h₁₅.symm h₁₄.symm := by
    rw [gen_symm_left k₄ k₁ k₃ k₅, gen_symm_right k₃ k₁ k₄ k₅]
  have h4 : gen k₂ k₄ k₁ k₅ h₂₄ h₁₂.symm h₂₅ h₁₄.symm h₄₅ h₁₅ =
      gen k₄ k₁ k₅ k₂ h₁₄.symm h₄₅ h₂₄.symm h₁₅ h₁₂ h₂₅.symm := by
    rw [gen_symm_swap k₂ k₄ k₁ k₅, gen_symm_right k₄ k₂ k₅ k₁]
  have h5 : gen k₂ k₁ k₃ k₅ h₁₂.symm h₂₃ h₂₅ h₁₃ h₁₅ h₃₅ =
      gen k₅ k₂ k₁ k₃ h₂₅.symm h₁₅.symm h₃₅.symm h₁₂.symm h₂₃ h₁₃ := by
    rw [gen_symm_swap k₂ k₁ k₃ k₅, gen_symm_left k₁ k₂ k₅ k₃]
  rw [← h1, ← h3, ← h4, ← h5]
  exact hp

/-- The generating set `genSet n` generates `Γ_n^4`. -/
theorem closure_genSet_eq_top (n : ℕ) : Subgroup.closure (genSet n) = ⊤ := by
  rw [eq_top_iff, genSet_def]
  intro x _
  refine QuotientGroup.induction_on x fun w ↦ ?_
  induction w using FreeGroup.induction_on with
  | one => exact one_mem _
  | of g => exact Subgroup.subset_closure (Set.mem_range_self g)
  | inv_of g _ => exact inv_mem (Subgroup.subset_closure (Set.mem_range_self g))
  | mul _ _ ih₁ ih₂ => exact mul_mem ih₁ ih₂

/-- Every generator in `genSet n` belongs to `genSetOf n P` for some `P` of cardinality `4`. -/
theorem exists_genSetOf_of_mem_genSet {n : ℕ} {s : Gamma4 n} (hs : s ∈ genSet n) :
    ∃ P ∈ Finset.powersetCard 4 (Finset.univ : Finset (Fin n)), s ∈ genSetOf n P := by
  rw [genSet_def] at hs
  obtain ⟨g, rfl⟩ := hs
  refine ⟨g.support, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, g.card_support⟩, ?_⟩
  rw [mem_genSetOf_iff]
  exact ⟨g, rfl, rfl⟩

private def canonicalGenOfFour_target {n : ℕ} (e : Fin 4 ↪o Fin n) (r : Fin 3) : Gamma4 n :=
  match r with
  | 0 => gen (e 0) (e 2) (e 1) (e 3) (e.injective.ne (by decide))
      (e.injective.ne (by decide)) (e.injective.ne (by decide))
      (e.injective.ne (by decide)) (e.injective.ne (by decide)) (e.injective.ne (by decide))
  | 1 => gen (e 0) (e 1) (e 2) (e 3) (e.injective.ne (by decide))
      (e.injective.ne (by decide)) (e.injective.ne (by decide))
      (e.injective.ne (by decide)) (e.injective.ne (by decide)) (e.injective.ne (by decide))
  | 2 => gen (e 0) (e 1) (e 3) (e 2) (e.injective.ne (by decide))
      (e.injective.ne (by decide)) (e.injective.ne (by decide))
      (e.injective.ne (by decide)) (e.injective.ne (by decide)) (e.injective.ne (by decide))

private def canonicalGenOfFour {n : ℕ} (P : Finset (Fin n)) (hP : P.card = 4) (r : Fin 3) :
    Gamma4 n :=
  canonicalGenOfFour_target (P.orderEmbOfFin hP) r

private theorem gen_eq_canonicalGenOfFour_of_zero {n : ℕ} (e : Fin 4 ↪o Fin n)
    (b c d : Fin 4) (h0b : 0 ≠ b) (h0c : 0 ≠ c) (h0d : 0 ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ∃ r : Fin 3,
      gen (e 0) (e b) (e c) (e d)
        (e.injective.ne h0b) (e.injective.ne h0c) (e.injective.ne h0d)
        (e.injective.ne hbc) (e.injective.ne hbd) (e.injective.ne hcd) =
      canonicalGenOfFour_target e r := by
  fin_cases b <;> fin_cases c <;> fin_cases d <;>
    try contradiction
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩
  · exact ⟨0, rfl⟩
  · exact ⟨2, gen_symm_right _ _ _ _ _ _ _ _ _ _⟩
  · exact ⟨0, gen_symm_right _ _ _ _ _ _ _ _ _ _⟩
  · exact ⟨1, gen_symm_right _ _ _ _ _ _ _ _ _ _⟩

private theorem gen_eq_canonicalGenOfFour {n : ℕ} (e : Fin 4 ↪o Fin n)
    (a b c d : Fin 4) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ∃ r : Fin 3,
      gen (e a) (e b) (e c) (e d)
        (e.injective.ne hab) (e.injective.ne hac) (e.injective.ne had)
        (e.injective.ne hbc) (e.injective.ne hbd) (e.injective.ne hcd) =
      canonicalGenOfFour_target e r := by
  have h0 : a = 0 ∨ b = 0 ∨ c = 0 ∨ d = 0 := by
    simp only [Fin.ext_iff, Fin.val_zero]
    have h1 := Fin.val_ne_of_ne hab
    have h2 := Fin.val_ne_of_ne hac
    have h3 := Fin.val_ne_of_ne had
    have h4 := Fin.val_ne_of_ne hbc
    have h5 := Fin.val_ne_of_ne hbd
    have h6 := Fin.val_ne_of_ne hcd
    omega
  rcases h0 with rfl | rfl | rfl | rfl
  · exact gen_eq_canonicalGenOfFour_of_zero e b c d hab hac had hbc hbd hcd
  · rw [gen_symm_swap]
    exact gen_eq_canonicalGenOfFour_of_zero e a d c hab.symm hbd hbc had hac hcd.symm
  · rw [gen_symm_left]
    exact gen_eq_canonicalGenOfFour_of_zero e b a d hbc.symm hac.symm hcd hab.symm hbd had
  · rw [gen_symm_swap, gen_symm_left]
    exact gen_eq_canonicalGenOfFour_of_zero e a b c had.symm hbd.symm hcd.symm hab hac hbc

private theorem mem_genSetOf_eq_canonicalGenOfFour {n : ℕ} {P : Finset (Fin n)} (hP : P.card = 4)
    {s : Gamma4 n} (hs : s ∈ genSetOf n P) :
    ∃ r : Fin 3, s = canonicalGenOfFour P hP r := by
  rw [mem_genSetOf_iff] at hs
  obtain ⟨g, rfl, rfl⟩ := hs
  let e : Fin 4 ↪o Fin n := g.support.orderEmbOfFin hP
  have hmem (x : Fin n) (hx : x ∈ g.support) : ∃ u : Fin 4, e u = x := by
    rw [← Finset.mem_coe, ← Finset.range_orderEmbOfFin (h := hP)] at hx
    exact hx
  obtain ⟨a, ha⟩ := hmem g.i (by rw [Gamma4Gen.support_def]; simp)
  obtain ⟨b, hb⟩ := hmem g.j (by rw [Gamma4Gen.support_def]; simp)
  obtain ⟨c, hc⟩ := hmem g.k (by rw [Gamma4Gen.support_def]; simp)
  obtain ⟨d, hd⟩ := hmem g.l (by rw [Gamma4Gen.support_def]; simp)
  have hab : a ≠ b := fun h ↦ g.hij (by rw [← ha, ← hb, h])
  have hac : a ≠ c := fun h ↦ g.hik (by rw [← ha, ← hc, h])
  have had : a ≠ d := fun h ↦ g.hil (by rw [← ha, ← hd, h])
  have hbc : b ≠ c := fun h ↦ g.hjk (by rw [← hb, ← hc, h])
  have hbd : b ≠ d := fun h ↦ g.hjl (by rw [← hb, ← hd, h])
  have hcd : c ≠ d := fun h ↦ g.hkl (by rw [← hc, ← hd, h])
  have hgen : (PresentedGroup.of g : Gamma4 n) =
      gen (e a) (e b) (e c) (e d)
        (e.injective.ne hab) (e.injective.ne hac) (e.injective.ne had)
        (e.injective.ne hbc) (e.injective.ne hbd) (e.injective.ne hcd) := by
    simp only [gen_def, ha, hb, hc, hd]
  obtain ⟨r, hr⟩ := gen_eq_canonicalGenOfFour e a b c d hab hac had hbc hbd hcd
  exact ⟨r, hgen.trans hr⟩

/-- The generating set `genSet n` is finite of cardinality at most `3 * n.choose 4`. -/
theorem finset_genSet_card_le (n : ℕ) :
    ∃ S₀ : Finset (Gamma4 n),
      (S₀ : Set (Gamma4 n)) = genSet n ∧
      S₀.card ≤ 3 * n.choose 4 := by
  classical
  let P4 := (Finset.powersetCard 4 (Finset.univ : Finset (Fin n))).attach
  let f : {P // P ∈ Finset.powersetCard 4 (Finset.univ : Finset (Fin n))} × Fin 3 → Gamma4 n :=
    fun ⟨P, r⟩ ↦ canonicalGenOfFour P.1 (Finset.mem_powersetCard.mp P.2).2 r
  refine ⟨(P4 ×ˢ (Finset.univ : Finset (Fin 3))).image f, Set.Subset.antisymm ?_ ?_, ?_⟩
  · intro s hs
    rw [Finset.coe_image, Set.mem_image] at hs
    obtain ⟨⟨⟨P, hP⟩, r⟩, _, rfl⟩ := hs
    dsimp only [f]
    unfold canonicalGenOfFour canonicalGenOfFour_target
    fin_cases r <;> exact gen_mem_genSet _ _ _ _ _ _ _ _ _ _
  · intro s hs
    obtain ⟨P, hP, hsP⟩ := exists_genSetOf_of_mem_genSet hs
    obtain ⟨r, rfl⟩ := mem_genSetOf_eq_canonicalGenOfFour (Finset.mem_powersetCard.mp hP).2 hsP
    rw [Finset.coe_image, Set.mem_image]
    exact ⟨⟨⟨P, hP⟩, r⟩, by simp [P4], rfl⟩
  · calc
      ((P4 ×ˢ (Finset.univ : Finset (Fin 3))).image f).card
          ≤ (P4 ×ˢ (Finset.univ : Finset (Fin 3))).card := Finset.card_image_le
      _ = P4.card * 3 := by simp [Finset.card_product]
      _ = 3 * n.choose 4 := by
          simp [P4, Finset.card_attach, Finset.card_powersetCard, mul_comm]

/-- There exists a finite subset `S₀ ⊆ genSet n` of cardinality at most `3 * n.choose 4` that
generates `Γ_n^4`. -/
theorem exists_finset_genSet_card_le (n : ℕ) :
    ∃ S₀ : Finset (Gamma4 n),
      (S₀ : Set (Gamma4 n)) ⊆ genSet n ∧
      Subgroup.closure (S₀ : Set (Gamma4 n)) = ⊤ ∧
      S₀.card ≤ 3 * n.choose 4 := by
  obtain ⟨S₀, hS₀_eq, hS₀_card⟩ := finset_genSet_card_le n
  exact ⟨S₀, hS₀_eq.subset, hS₀_eq ▸ closure_genSet_eq_top n, hS₀_card⟩

end Papers.arxiv_2309_17317
