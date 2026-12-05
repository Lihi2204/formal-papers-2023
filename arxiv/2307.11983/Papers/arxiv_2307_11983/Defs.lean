module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiutao Zhu, Yaojun Chen, "Extremal Problems
   for a Matching and Any Other Graph", arXiv:2307.11983 (v1), https://arxiv.org/abs/2307.11983,
   DOI: https://doi.org/10.1002/jgt.23210. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ExtremalGraphTheory.ErdosSosConjecture
public import PaperLib.Combinatorics.ExtremalGraphTheory.GeneralizedTuran
public import PaperLib.Combinatorics.ExtremalGraphTheory.TriangleLinkGraph
public import PaperLib.Combinatorics.StructuralDecomposition.Modular
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.VertexCover

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.Counting
import TauCeti.Combinatorics.SimpleGraph.Sum

/-!
# Foundational Definitions for Extremal Problems on a Matching and Another Graph

This module sets up the core definitions and structural lemmas for the generalized Turán problem
for a matching $M_{s+1}$ together with an arbitrary finite graph $F$, proved under standard Lean
axioms:

1. **Finite graph families and family generalized Turán numbers**: canonical `Fin`-indexed
   representatives `toFinGraph`, the $s$-edge matching graph `matchingGraph s` ($M_s$), family
   freeness `IsFamilyFree`, and the family generalized Turán number
   `familyGeneralizedExtremalNumber n H ℱ` ($\mathrm{ex}(n, H, \mathcal{F})$) together with its
   classical specialization `familyExtremalNumber n ℱ` ($\mathrm{ex}(n, \mathcal{F})$).
2. **Vertex coverings and covering families**: `IsCovering`, `IsIndepCovering`, the covering
   subgraph family `coveringFamily F p` ($\mathcal{F}[p]$), the minimum independent covering
   number `minIndepCovering F` ($p(F) \in \mathbb{N}^\infty$), its identification with the minimum
   color-class size across proper `2`-colorings, and chromatic-number bounds.
3. **The extremal join graph $G(n, s, H)$**: `joinEmptyGraph H n` ($H \vee \overline{K_{n-s}}$),
   its exact vertex count, edge count, $K_r$-copy count formula, $M_{s+1}$-freeness, and the
   complete equivalence between $F$-freeness of $G(n, s, H)$ and $\mathcal{F}[s]$-freeness of $H$
   for $n \ge s + |V(F)|$.
4. **Balanced trees and balanced forests**: `IsBalancedTree`, `IsBalancedForest`, color-class
   balance lemmas, and exact determination of $p(F)$ for balanced forests.

## Main declarations

- `Papers.arxiv_2307_11983.matchingGraph`, `Papers.arxiv_2307_11983.IsFamilyFree`,
  `Papers.arxiv_2307_11983.familyGeneralizedExtremalNumber`,
  `Papers.arxiv_2307_11983.familyExtremalNumber`
- `Papers.arxiv_2307_11983.IsCovering`, `Papers.arxiv_2307_11983.IsIndepCovering`,
  `Papers.arxiv_2307_11983.coveringFamily`, `Papers.arxiv_2307_11983.minIndepCovering`,
  `Papers.arxiv_2307_11983.minIndepCovering_eq_sInf_colorClass`
- `Papers.arxiv_2307_11983.joinEmptyGraph`, `Papers.arxiv_2307_11983.free_joinEmptyGraph_iff`
- `Papers.arxiv_2307_11983.IsBalancedTree`, `Papers.arxiv_2307_11983.IsBalancedForest`

## Source correspondence

Corresponds to `arXiv:2307.11983v1` (`main.tex`, Sections 1 and 4):
- Notation (`main.tex:73–79`): `matchingGraph`, `IsFamilyFree`, `familyGeneralizedExtremalNumber`,
  `familyExtremalNumber`, `joinEmptyGraph`.
- Definition 1 (`\label{def1}`, `main.tex:113–115`): `IsCovering`, `coveringFamily`.
- Definition 2 (`main.tex:117–122`): `IsIndepCovering`, `minIndepCovering`,
  `minIndepCovering_eq_sInf_colorClass`.
- Balanced trees and balanced forests (`main.tex:259–260`): `IsBalancedTree`, `IsBalancedForest`.

## Formalization Notes

None in this module (see `README.md#formalization-notes` for Theorem 4).
-/

@[expose] public section

namespace Papers.arxiv_2307_11983

open Finset SimpleGraph

/-! ### 1. Finite Graph Families and Generalized Turán Numbers -/

section FamilyTuran

/-- Canonical `Fin`-indexed representative of a finite simple graph `F`. -/
noncomputable def toFinGraph {W : Type*} [Fintype W] (F : SimpleGraph W) :
    Σ m : ℕ, SimpleGraph (Fin m) :=
  ⟨Fintype.card W, F.map (Fintype.equivFin W).toEmbedding⟩

theorem toFinGraph_def {W : Type*} [Fintype W] (F : SimpleGraph W) :
    toFinGraph F = ⟨Fintype.card W, F.map (Fintype.equivFin W).toEmbedding⟩ :=
  rfl

@[simp]
theorem toFinGraph_fst {W : Type*} [Fintype W] (F : SimpleGraph W) :
    (toFinGraph F).1 = Fintype.card W :=
  rfl

/-- Canonical graph isomorphism between `F` and its `Fin`-indexed representative `toFinGraph F`. -/
noncomputable def toFinGraphIso {W : Type*} [Fintype W] (F : SimpleGraph W) :
    F ≃g (toFinGraph F).2 :=
  SimpleGraph.Iso.map (Fintype.equivFin W) F

/-- The matching graph $M_s$ on $s$ edges and $2s$ vertices `Fin (2 * s)`, pairing `2i` with
`2i + 1`. -/
def matchingGraph (s : ℕ) : Σ m : ℕ, SimpleGraph (Fin m) :=
  ⟨2 * s,
    { Adj := fun i j ↦ i.val / 2 = j.val / 2 ∧ i ≠ j
      symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
      loopless := ⟨fun _ h ↦ h.2 rfl⟩ }⟩

theorem matchingGraph_def (s : ℕ) :
    matchingGraph s =
      ⟨2 * s,
        { Adj := fun i j ↦ i.val / 2 = j.val / 2 ∧ i ≠ j
          symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
          loopless := ⟨fun _ h ↦ h.2 rfl⟩ }⟩ :=
  rfl

@[simp]
theorem matchingGraph_fst (s : ℕ) : (matchingGraph s).1 = 2 * s :=
  rfl

@[simp, grind =]
theorem matchingGraph_adj (s : ℕ) (i j : Fin (2 * s)) :
    (matchingGraph s).2.Adj i j ↔ i.val / 2 = j.val / 2 ∧ i ≠ j :=
  Iff.rfl

/-- A graph `G` is $M_s$-free if and only if `G` admits no matching of cardinality `s`. -/
theorem matchingGraph_free_iff {V : Type*} (G : SimpleGraph V) (s : ℕ) :
    (matchingGraph s).2.Free G ↔ ¬ G.HasMatchingOfSize s := by
  classical
  constructor
  · intro hfree ⟨M, hM, hcard⟩
    let e : Fin s ≃ M := (M.equivFinOfCardEq hcard).symm
    let p : Fin s → V × V := fun k ↦ Quot.out (e k).1
    have hp_eq (k : Fin s) : s((p k).1, (p k).2) = (e k).1 := Quot.out_eq (e k).1
    have hp_adj (k : Fin s) : G.Adj (p k).1 (p k).2 :=
      G.mem_edgeSet.mp (hp_eq k ▸ hM.1 (e k).2)
    have hp_mem (k : Fin s) (b : Bool) : (if b then (p k).2 else (p k).1) ∈ (e k).1 := by
      rw [← hp_eq k]; cases b <;> simp
    let g : Fin (2 * s) → V := fun i ↦
      if i.val % 2 = 0 then (p ⟨i.val / 2, by omega⟩).1 else (p ⟨i.val / 2, by omega⟩).2
    have hginj : Function.Injective g := by
      intro i j hij
      let ki : Fin s := ⟨i.val / 2, by omega⟩
      let kj : Fin s := ⟨j.val / 2, by omega⟩
      have hgi : g i ∈ (e ki).1 := by
        dsimp only [g]; split_ifs with h
        · exact hp_mem ki false
        · exact hp_mem ki true
      have hgj : g j ∈ (e kj).1 := by
        dsimp only [g]; split_ifs with h
        · exact hp_mem kj false
        · exact hp_mem kj true
      have hk_eq : ki = kj := e.injective (Subtype.ext
        (hM.eq_of_mem (e ki).2 (e kj).2 hgi (hij ▸ hgj)))
      have hdiv : i.val / 2 = j.val / 2 := congrArg Fin.val hk_eq
      by_cases hi : i.val % 2 = 0 <;> by_cases hj : j.val % 2 = 0
      · exact Fin.ext (by omega)
      · have hgi' : g i = (p ki).1 := by simp [g, hi, ki]
        have hgj' : g j = (p ki).2 := by
          have : (⟨j.val / 2, by omega⟩ : Fin s) = ki := hk_eq.symm
          simp [g, hj, this]
        exact absurd (hgi'.symm.trans (hij.trans hgj')) (hp_adj ki).ne
      · have hgi' : g i = (p ki).2 := by simp [g, hi, ki]
        have hgj' : g j = (p ki).1 := by
          have : (⟨j.val / 2, by omega⟩ : Fin s) = ki := hk_eq.symm
          simp [g, hj, this]
        exact absurd (hgi'.symm.trans (hij.trans hgj')) (hp_adj ki).ne'
      · exact Fin.ext (by omega)
    refine hfree ⟨{ toHom := { toFun := g, map_rel' := fun {i j} hadj ↦ ?_ }, injective' := hginj }⟩
    rcases hadj with ⟨hdiv, _⟩
    let k : Fin s := ⟨i.val / 2, by omega⟩
    have hk' : (⟨j.val / 2, by omega⟩ : Fin s) = k := Fin.ext hdiv.symm
    by_cases hi : i.val % 2 = 0
    · have hj : j.val % 2 ≠ 0 := by omega
      have hgi : g i = (p k).1 := by simp [g, hi, k]
      have hgj : g j = (p k).2 := by simp [g, hj, hk']
      rw [hgi, hgj]; exact hp_adj k
    · have hj : j.val % 2 = 0 := by omega
      have hgi : g i = (p k).2 := by simp [g, hi, k]
      have hgj : g j = (p k).1 := by simp [g, hj, hk']
      rw [hgi, hgj]; exact (hp_adj k).symm
  · rintro hmatch ⟨f⟩
    refine hmatch ?_
    let v0 (k : Fin s) : Fin (matchingGraph s).1 :=
      ⟨2 * k.val, by simp only [matchingGraph_fst]; omega⟩
    let v1 (k : Fin s) : Fin (matchingGraph s).1 :=
      ⟨2 * k.val + 1, by simp only [matchingGraph_fst]; omega⟩
    let edgeOf : Fin s → Sym2 V := fun k ↦ s(f (v0 k), f (v1 k))
    have hadj_pair (k : Fin s) : (matchingGraph s).2.Adj (v0 k) (v1 k) := by
      refine ⟨by dsimp [v0, v1]; omega, fun h ↦ ?_⟩
      have := congrArg Fin.val h; dsimp [v0, v1] at this; omega
    have hedge_inj : Function.Injective edgeOf := by
      intro k₁ k₂ heq
      rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
      · have hv := congrArg Fin.val (f.injective h1); dsimp [v0] at hv; exact Fin.ext (by omega)
      · have hv := congrArg Fin.val (f.injective h1); dsimp [v0, v1] at hv; omega
    refine ⟨Finset.univ.image edgeOf, ⟨?_, ?_⟩, ?_⟩
    · intro e he
      rcases Finset.mem_image.mp (Finset.mem_coe.mp he) with ⟨k, -, rfl⟩
      exact G.mem_edgeSet.mpr (f.toHom.map_adj (hadj_pair k))
    · intro e₁ he₁ e₂ he₂ hne
      rcases Finset.mem_image.mp (Finset.mem_coe.mp he₁) with ⟨k₁, -, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp he₂) with ⟨k₂, -, rfl⟩
      have hk12 : k₁ ≠ k₂ := fun h ↦ hne (congrArg edgeOf h)
      rw [Set.disjoint_left]
      intro v hv₁ hv₂
      rcases Sym2.mem_iff.mp hv₁ with rfl | rfl <;> rcases Sym2.mem_iff.mp hv₂ with h | h
      all_goals
        have hv := congrArg Fin.val (f.injective h)
        dsimp [v0, v1] at hv
        omega
    · rw [Finset.card_image_of_injective _ hedge_inj, Finset.card_fin]

/-- A simple graph `G` is `ℱ`-free if it is `H.2`-free for every `H ∈ ℱ`. -/
def IsFamilyFree {V : Type*} (ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))) (G : SimpleGraph V) :
    Prop :=
  ∀ H ∈ ℱ, H.2.Free G

theorem isFamilyFree_def {V : Type*} (ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m)))
    (G : SimpleGraph V) :
    IsFamilyFree ℱ G = (∀ H ∈ ℱ, H.2.Free G) :=
  rfl

@[simp, grind =]
theorem isFamilyFree_iff {V : Type*} {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))}
    {G : SimpleGraph V} :
    IsFamilyFree ℱ G ↔ ∀ H ∈ ℱ, H.2.Free G :=
  Iff.rfl

theorem isFamilyFree_empty {V : Type*} (G : SimpleGraph V) : IsFamilyFree ∅ G := by
  simp [IsFamilyFree]

theorem isFamilyFree_singleton {V : Type*} (H : Σ m : ℕ, SimpleGraph (Fin m))
    (G : SimpleGraph V) :
    IsFamilyFree {H} G ↔ H.2.Free G := by
  simp [IsFamilyFree]

theorem isFamilyFree_insert {V : Type*} (H : Σ m : ℕ, SimpleGraph (Fin m))
    (ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))) (G : SimpleGraph V) :
    IsFamilyFree (insert H ℱ) G ↔ H.2.Free G ∧ IsFamilyFree ℱ G := by
  simp [IsFamilyFree]

theorem isFamilyFree_pair {V : Type*} (H₁ H₂ : Σ m : ℕ, SimpleGraph (Fin m))
    (G : SimpleGraph V) :
    IsFamilyFree {H₁, H₂} G ↔ H₁.2.Free G ∧ H₂.2.Free G := by
  simp [IsFamilyFree]

theorem isFamilyFree_mono {V : Type*} {ℱ₁ ℱ₂ : Set (Σ m : ℕ, SimpleGraph (Fin m))}
    (hsub : ℱ₁ ⊆ ℱ₂) {G : SimpleGraph V} (h : IsFamilyFree ℱ₂ G) :
    IsFamilyFree ℱ₁ G :=
  fun H hH ↦ h H (hsub hH)

theorem isFamilyFree_congr {V₁ V₂ : Type*} {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂) :
    IsFamilyFree ℱ G₁ ↔ IsFamilyFree ℱ G₂ :=
  ⟨fun h H hH ↦ (free_congr .refl e).mp (h H hH),
    fun h H hH ↦ (free_congr .refl e).mpr (h H hH)⟩

theorem isFamilyFree_of_le {V : Type*} {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))}
    {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂) (h : IsFamilyFree ℱ G₂) :
    IsFamilyFree ℱ G₁ :=
  fun H hH ⟨f⟩ ↦ h H hH ⟨{ toHom := (Hom.ofLE hle).comp f.toHom, injective' := f.injective }⟩

/-- The generalized Turán number $\mathrm{ex}(n, H, \mathcal{F})$: the maximum number of unlabelled
copies of `H` in an `n`-vertex `ℱ`-free simple graph (`0` if none exists). -/
noncomputable def familyGeneralizedExtremalNumber (n : ℕ) {W : Type*} (H : SimpleGraph W)
    (ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))) : ℕ :=
  sSup {k : ℕ | ∃ G : SimpleGraph (Fin n), IsFamilyFree ℱ G ∧ G.copyCount H = k}

/-- The classical Turán number $\mathrm{ex}(n, \mathcal{F}) = \mathrm{ex}(n, K_2, \mathcal{F})$:
the maximum number of edges in an `n`-vertex `ℱ`-free simple graph. -/
noncomputable def familyExtremalNumber (n : ℕ) (ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))) : ℕ :=
  familyGeneralizedExtremalNumber n (⊤ : SimpleGraph (Fin 2)) ℱ

theorem familyGeneralizedExtremalNumber_def (n : ℕ) {W : Type*} (H : SimpleGraph W)
    (ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))) :
    familyGeneralizedExtremalNumber n H ℱ =
      sSup {k : ℕ | ∃ G : SimpleGraph (Fin n), IsFamilyFree ℱ G ∧ G.copyCount H = k} :=
  rfl

theorem familyExtremalNumber_def (n : ℕ) (ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))) :
    familyExtremalNumber n ℱ =
      familyGeneralizedExtremalNumber n (⊤ : SimpleGraph (Fin 2)) ℱ :=
  rfl

private lemma bddAbove_familyCopyCount {n : ℕ} {W : Type*} (H : SimpleGraph W)
    (ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))) :
    BddAbove {k : ℕ | ∃ G : SimpleGraph (Fin n), IsFamilyFree ℱ G ∧ G.copyCount H = k} :=
  ((Set.finite_range (fun G : SimpleGraph (Fin n) ↦ G.copyCount H)).subset
    (by rintro _ ⟨G, _, h⟩; exact ⟨G, h⟩)).bddAbove

private lemma nat_sSup_le_of_forall {s : Set ℕ} {m : ℕ} (h : ∀ k ∈ s, k ≤ m) : sSup s ≤ m := by
  by_cases hne : s.Nonempty
  · exact csSup_le hne h
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, csSup_empty]; exact bot_le

private lemma copyCount_le_familyGeneralizedExtremalNumber_fin {n : ℕ} {W : Type*}
    {H : SimpleGraph W} {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))}
    {G : SimpleGraph (Fin n)} (hℱ : IsFamilyFree ℱ G) :
    G.copyCount H ≤ familyGeneralizedExtremalNumber n H ℱ :=
  le_csSup (bddAbove_familyCopyCount H ℱ) ⟨G, hℱ, rfl⟩

/-- Any `ℱ`-free simple graph on `n` vertices has at most `familyGeneralizedExtremalNumber n H ℱ`
unlabelled copies of `H`. -/
theorem copyCount_le_familyGeneralizedExtremalNumber {n : ℕ} {V W : Type*} [Fintype V]
    {H : SimpleGraph W} {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))}
    {G : SimpleGraph V} (hc : Fintype.card V = n) (hℱ : IsFamilyFree ℱ G) :
    G.copyCount H ≤ familyGeneralizedExtremalNumber n H ℱ := by
  let iso : G ≃g G.map (Fintype.equivFinOfCardEq hc).toEmbedding := Iso.map _ G
  rw [copyCount_iso_congr iso .refl]
  exact copyCount_le_familyGeneralizedExtremalNumber_fin ((isFamilyFree_congr iso).mp hℱ)

/-- Upper-bound characterization of `familyGeneralizedExtremalNumber n H ℱ` over `Fin n`. -/
theorem familyGeneralizedExtremalNumber_le_iff {n m : ℕ} {W : Type*}
    {H : SimpleGraph W} {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} :
    familyGeneralizedExtremalNumber n H ℱ ≤ m ↔
      ∀ G : SimpleGraph (Fin n), IsFamilyFree ℱ G → G.copyCount H ≤ m :=
  ⟨fun h _ hℱ ↦ (copyCount_le_familyGeneralizedExtremalNumber_fin hℱ).trans h,
    fun h ↦ nat_sSup_le_of_forall fun _ ⟨G, hℱ, hk⟩ ↦ hk ▸ h G hℱ⟩

/-- Upper-bound characterization of `familyGeneralizedExtremalNumber n H ℱ` over an arbitrary
vertex type `V` of cardinality `n`. -/
theorem familyGeneralizedExtremalNumber_le_iff_of_card_eq {n m : ℕ} {V W : Type*} [Fintype V]
    {H : SimpleGraph W} {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} (hc : Fintype.card V = n) :
    familyGeneralizedExtremalNumber n H ℱ ≤ m ↔
      ∀ G : SimpleGraph V, IsFamilyFree ℱ G → G.copyCount H ≤ m := by
  refine ⟨fun h G hℱ ↦ (copyCount_le_familyGeneralizedExtremalNumber hc hℱ).trans h, fun h ↦ ?_⟩
  rw [familyGeneralizedExtremalNumber_le_iff]
  intro G hℱ
  let iso := Iso.map (Fintype.equivFinOfCardEq hc).symm G
  rw [copyCount_iso_congr iso .refl]
  exact h _ ((isFamilyFree_congr iso).mp hℱ)

/-- Whenever at least one `ℱ`-free graph on `Fin n` exists, the maximum
`familyGeneralizedExtremalNumber n H ℱ` is attained by an `ℱ`-free graph on `Fin n`. -/
theorem exists_isFamilyFree_copyCount_eq {n : ℕ} {W : Type*} {H : SimpleGraph W}
    {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} (hex : ∃ G : SimpleGraph (Fin n), IsFamilyFree ℱ G) :
    ∃ G : SimpleGraph (Fin n),
      IsFamilyFree ℱ G ∧ G.copyCount H = familyGeneralizedExtremalNumber n H ℱ := by
  obtain ⟨G₀, hG₀⟩ := hex
  exact Nat.sSup_mem
    (s := {k : ℕ | ∃ G : SimpleGraph (Fin n), IsFamilyFree ℱ G ∧ G.copyCount H = k})
    ⟨G₀.copyCount H, G₀, hG₀, rfl⟩
    (bddAbove_familyCopyCount H ℱ)

/-- For a singleton family `{F}`, `familyGeneralizedExtremalNumber` agrees with
`SimpleGraph.generalizedExtremalNumber`. -/
theorem familyGeneralizedExtremalNumber_singleton (n : ℕ) {W : Type*} (H : SimpleGraph W)
    (F : Σ m : ℕ, SimpleGraph (Fin m)) :
    familyGeneralizedExtremalNumber n H {F} = generalizedExtremalNumber n H F.2 := by
  rw [familyGeneralizedExtremalNumber_def, generalizedExtremalNumber_def]
  congr 1; ext k; simp

/-- Any `ℱ`-free simple graph on `n` vertices has at most `familyExtremalNumber n ℱ` edges. -/
theorem card_edgeFinset_le_familyExtremalNumber {n : ℕ} {V : Type*} [Fintype V]
    {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} {G : SimpleGraph V} [DecidableRel G.Adj]
    (hc : Fintype.card V = n) (hℱ : IsFamilyFree ℱ G) :
    #G.edgeFinset ≤ familyExtremalNumber n ℱ := by
  rw [familyExtremalNumber_def, ← copyCount_top_fin_two]
  exact copyCount_le_familyGeneralizedExtremalNumber hc hℱ

/-- Expression of `familyExtremalNumber n ℱ` as the supremum of edge counts of `n`-vertex
`ℱ`-free graphs. -/
theorem familyExtremalNumber_eq_sSup_card_edgeFinset (n : ℕ)
    (ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))) :
    familyExtremalNumber n ℱ =
      sSup {k : ℕ | ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
        IsFamilyFree ℱ G ∧ #G.edgeFinset = k} := by
  classical
  rw [familyExtremalNumber_def, familyGeneralizedExtremalNumber_def]
  congr 1; ext k
  constructor
  · rintro ⟨G, hℱ, rfl⟩
    exact ⟨G, inferInstance, hℱ, (copyCount_top_fin_two G).symm⟩
  · rintro ⟨G, _, hℱ, rfl⟩
    exact ⟨G, hℱ, copyCount_top_fin_two G⟩

/-- Upper-bound characterization of `familyExtremalNumber n ℱ` over an arbitrary vertex type `V`
of cardinality `n`. -/
theorem familyExtremalNumber_le_iff_of_card_eq {n m : ℕ} {V : Type*} [Fintype V]
    {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} (hc : Fintype.card V = n) :
    familyExtremalNumber n ℱ ≤ m ↔
      ∀ (G : SimpleGraph V) [DecidableRel G.Adj], IsFamilyFree ℱ G → #G.edgeFinset ≤ m := by
  rw [familyExtremalNumber_def, familyGeneralizedExtremalNumber_le_iff_of_card_eq hc]
  constructor
  · intro h G _ hℱ
    rw [← copyCount_top_fin_two]; exact h G hℱ
  · intro h G hℱ
    classical
    rw [copyCount_top_fin_two]; exact h G hℱ

/-- Monotonicity of `familyGeneralizedExtremalNumber` with respect to inclusion of forbidden
families. -/
theorem familyGeneralizedExtremalNumber_anti {n : ℕ} {W : Type*} {H : SimpleGraph W}
    {ℱ₁ ℱ₂ : Set (Σ m : ℕ, SimpleGraph (Fin m))} (hsub : ℱ₁ ⊆ ℱ₂) :
    familyGeneralizedExtremalNumber n H ℱ₂ ≤ familyGeneralizedExtremalNumber n H ℱ₁ :=
  familyGeneralizedExtremalNumber_le_iff.mpr fun _ hℱ₂ ↦
    copyCount_le_familyGeneralizedExtremalNumber_fin (isFamilyFree_mono hsub hℱ₂)

end FamilyTuran

/-! ### 2. Vertex Coverings, Covering Family $\mathcal{F}[p]$, and $p(F)$ -/

section Coverings

/-- A finite vertex subset `S` is a *covering* of `F` if `F - S` is edgeless (`S` is a vertex
cover of `F`). -/
def IsCovering {W : Type*} (F : SimpleGraph W) (S : Finset W) : Prop :=
  F.IsVertexCover (S : Set W)

theorem isCovering_def {W : Type*} (F : SimpleGraph W) (S : Finset W) :
    IsCovering F S = F.IsVertexCover (S : Set W) :=
  rfl

@[simp, grind =]
theorem isCovering_iff {W : Type*} {F : SimpleGraph W} {S : Finset W} :
    IsCovering F S ↔ ∀ ⦃u v : W⦄, F.Adj u v → u ∈ S ∨ v ∈ S :=
  Iff.rfl

theorem isCovering_univ {W : Type*} [Fintype W] (F : SimpleGraph W) :
    IsCovering F Finset.univ := by
  simp [IsCovering]

/-- An *independent covering* of `F` is a vertex covering `S` that is also an independent set of
`F`. -/
def IsIndepCovering {W : Type*} (F : SimpleGraph W) (S : Finset W) : Prop :=
  IsCovering F S ∧ F.IsIndepSet (S : Set W)

theorem isIndepCovering_def {W : Type*} (F : SimpleGraph W) (S : Finset W) :
    IsIndepCovering F S = (IsCovering F S ∧ F.IsIndepSet (S : Set W)) :=
  rfl

@[simp, grind =]
theorem isIndepCovering_iff {W : Type*} {F : SimpleGraph W} {S : Finset W} :
    IsIndepCovering F S ↔ IsCovering F S ∧ F.IsIndepSet (S : Set W) :=
  Iff.rfl

/-- The covering family $\mathcal{F}[p]$: if `F` has no covering of cardinality at most `p`, then
$\mathcal{F}[p] = \{K_{p+1}\}$; otherwise $\mathcal{F}[p]$ consists of all induced subgraphs
$F[S]$ over coverings `S` of `F` with $|S| \le p$. -/
noncomputable def coveringFamily {W : Type*} [Fintype W] (F : SimpleGraph W) (p : ℕ) :
    Set (Σ m : ℕ, SimpleGraph (Fin m)) := by
  classical
  exact if ∃ S : Finset W, IsCovering F S ∧ S.card ≤ p then
    {toFinGraph (F.induce (S : Set W)) | (S : Finset W) (_ : IsCovering F S ∧ S.card ≤ p)}
  else
    {⟨p + 1, ⊤⟩}

theorem coveringFamily_def {W : Type*} [Fintype W] (F : SimpleGraph W) (p : ℕ) :
    coveringFamily F p =
      by
        classical
        exact if ∃ S : Finset W, IsCovering F S ∧ S.card ≤ p then
          {toFinGraph (F.induce (S : Set W)) | (S : Finset W) (_ : IsCovering F S ∧ S.card ≤ p)}
        else
          {⟨p + 1, ⊤⟩} :=
  rfl

theorem coveringFamily_of_exists {W : Type*} [Fintype W] (F : SimpleGraph W) (p : ℕ)
    (h : ∃ S : Finset W, IsCovering F S ∧ S.card ≤ p) :
    coveringFamily F p =
      {toFinGraph (F.induce (S : Set W)) | (S : Finset W) (_ : IsCovering F S ∧ S.card ≤ p)} := by
  classical
  rw [coveringFamily_def]
  exact ite_eq_left_iff.mpr fun hnot ↦ (hnot h).elim

theorem coveringFamily_of_not_exists {W : Type*} [Fintype W] (F : SimpleGraph W) (p : ℕ)
    (h : ¬ ∃ S : Finset W, IsCovering F S ∧ S.card ≤ p) :
    coveringFamily F p = {⟨p + 1, ⊤⟩} := by
  classical
  rw [coveringFamily_def]
  exact ite_eq_right_iff.mpr fun hex ↦ (h hex).elim

theorem coveringFamily_nonempty {W : Type*} [Fintype W] (F : SimpleGraph W) (p : ℕ) :
    (coveringFamily F p).Nonempty := by
  by_cases h : ∃ S : Finset W, IsCovering F S ∧ S.card ≤ p
  · rw [coveringFamily_of_exists F p h]
    obtain ⟨S, hS⟩ := h
    exact ⟨toFinGraph (F.induce (S : Set W)), S, hS, rfl⟩
  · rw [coveringFamily_of_not_exists F p h]
    exact ⟨⟨p + 1, ⊤⟩, rfl⟩

/-- The minimum independent covering size $p(F) \in \mathbb{N}^\infty$: the infimum of $|S|$ over
all independent coverings `S` of `F` (equal to `⊤` when `F` is not bipartite). -/
noncomputable def minIndepCovering {W : Type*} (F : SimpleGraph W) : ℕ∞ :=
  sInf {k : ℕ∞ | ∃ S : Finset W, IsIndepCovering F S ∧ (S.card : ℕ∞) = k}

theorem minIndepCovering_def {W : Type*} (F : SimpleGraph W) :
    minIndepCovering F =
      sInf {k : ℕ∞ | ∃ S : Finset W, IsIndepCovering F S ∧ (S.card : ℕ∞) = k} :=
  rfl

/-- A finite graph `F` is bipartite if and only if it admits an independent covering. -/
theorem isBipartite_iff_exists_isIndepCovering {W : Type*} [Finite W] (F : SimpleGraph W) :
    F.IsBipartite ↔ ∃ S : Finset W, IsIndepCovering F S := by
  classical
  have := Fintype.ofFinite W
  constructor
  · rintro ⟨c⟩
    refine ⟨Finset.univ.filter fun v ↦ c v = 0, ⟨?_, ?_⟩⟩
    · intro u v huv
      have hne : c u ≠ c v := c.valid huv
      have hu : (c u).val < 2 := (c u).isLt
      have hv : (c v).val < 2 := (c v).isLt
      by_cases h0 : c u = 0
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ u, h0⟩)
      · right
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ v, Fin.ext ?_⟩
        have : (c u).val ≠ 0 := fun h ↦ h0 (Fin.ext h)
        have : (c u).val ≠ (c v).val := fun h ↦ hne (Fin.ext h)
        omega
    · intro u hu v hv _ huv
      have hu0 : c u = 0 := (Finset.mem_filter.mp (Finset.mem_coe.mp hu)).2
      have hv0 : c v = 0 := (Finset.mem_filter.mp (Finset.mem_coe.mp hv)).2
      exact c.valid huv (hu0.trans hv0.symm)
  · rintro ⟨S, hcov, hind⟩
    refine ⟨Coloring.mk (fun v ↦ if v ∈ S then (0 : Fin 2) else 1) fun {u v} huv ↦ ?_⟩
    rcases isCovering_iff.mp hcov huv with hu | hv
    · have hv : v ∉ S := fun hv' ↦
        hind (Finset.mem_coe.mpr hu) (Finset.mem_coe.mpr hv') huv.ne huv
      simp [hu, hv]
    · have hu : u ∉ S := fun hu' ↦
        hind (Finset.mem_coe.mpr hu') (Finset.mem_coe.mpr hv) huv.ne huv
      simp [hu, hv]

/-- $p(F) = \top$ if and only if `F` is not bipartite. -/
theorem minIndepCovering_eq_top_iff_not_isBipartite {W : Type*} [Finite W] (F : SimpleGraph W) :
    minIndepCovering F = ⊤ ↔ ¬ F.IsBipartite := by
  rw [minIndepCovering_def, sInf_eq_top, isBipartite_iff_exists_isIndepCovering]
  constructor
  · rintro h ⟨S, hS⟩
    exact ENat.natCast_ne_top S.card (h (S.card : ℕ∞) ⟨S, hS, rfl⟩)
  · rintro h k ⟨S, hS, rfl⟩
    exact (h ⟨S, hS⟩).elim

/-- $p(F) < \top$ if and only if `F` is bipartite. -/
theorem minIndepCovering_lt_top_iff_isBipartite {W : Type*} [Finite W] (F : SimpleGraph W) :
    minIndepCovering F < ⊤ ↔ F.IsBipartite := by
  rw [lt_top_iff_ne_top, ne_eq, minIndepCovering_eq_top_iff_not_isBipartite, not_not]

/-- Every independent covering `S` of `F` satisfies $p(F) \le |S|$. -/
theorem minIndepCovering_le_of_isIndepCovering {W : Type*} {F : SimpleGraph W}
    {S : Finset W} (hS : IsIndepCovering F S) :
    minIndepCovering F ≤ (S.card : ℕ∞) :=
  sInf_le ⟨S, hS, rfl⟩

/-- If $p < p(F)$, then `F` has no independent covering of cardinality at most `p`. -/
theorem not_isCovering_of_lt_minIndepCovering {W : Type*} {F : SimpleGraph W} {p : ℕ}
    (hp : (p : ℕ∞) < minIndepCovering F) :
    ¬ ∃ S : Finset W, IsIndepCovering F S ∧ S.card ≤ p := by
  rintro ⟨S, hS, hcard⟩
  have hle : minIndepCovering F ≤ (p : ℕ∞) :=
    (minIndepCovering_le_of_isIndepCovering hS).trans (Nat.cast_le.mpr hcard)
  exact not_lt_of_ge hle hp

/-- Every bipartite finite graph `F` has $p(F) < \top$ and admits an independent covering of
cardinality `p(F).toNat`. -/
theorem isIndepCovering_of_isBipartite {W : Type*} [Finite W] {F : SimpleGraph W}
    (hbip : F.IsBipartite) :
    minIndepCovering F < ⊤ ∧
      ∃ S : Finset W, IsIndepCovering F S ∧ S.card = (minIndepCovering F).toNat := by
  have hlt : minIndepCovering F < ⊤ := (minIndepCovering_lt_top_iff_isBipartite F).mpr hbip
  obtain ⟨S₀, hS₀⟩ := (isBipartite_iff_exists_isIndepCovering F).mp hbip
  have hne : {k : ℕ∞ | ∃ S : Finset W, IsIndepCovering F S ∧ (S.card : ℕ∞) = k}.Nonempty :=
    ⟨(S₀.card : ℕ∞), S₀, hS₀, rfl⟩
  obtain ⟨S, hS, hcard⟩ := csInf_mem hne
  refine ⟨hlt, S, hS, ?_⟩
  rw [← minIndepCovering_def] at hcard
  rw [← hcard, ENat.toNat_natCast]

/-- For every finite graph $F$, $p(F)$ equals the infimum of color-class sizes across all proper
`2`-colorings of $F$ ($\top$ when $F$ is not bipartite). -/
theorem minIndepCovering_eq_sInf_colorClass {W : Type*} [Fintype W] (F : SimpleGraph W) :
    minIndepCovering F =
      sInf {k : ℕ∞ | ∃ (c : F.Coloring (Fin 2)) (i : Fin 2),
        ((Finset.univ.filter fun v ↦ c v = i).card : ℕ∞) = k} := by
  classical
  rw [minIndepCovering_def]
  congr 1
  ext k
  constructor
  · rintro ⟨S, ⟨hcov, hind⟩, rfl⟩
    let c : F.Coloring (Fin 2) := Coloring.mk (fun v ↦ if v ∈ S then 0 else 1) fun {u v} huv ↦ by
      rcases isCovering_iff.mp hcov huv with hu | hv
      · have hv : v ∉ S := fun hv' ↦
          hind (Finset.mem_coe.mpr hu) (Finset.mem_coe.mpr hv') huv.ne huv
        simp [hu, hv]
      · have hu : u ∉ S := fun hu' ↦
          hind (Finset.mem_coe.mpr hu') (Finset.mem_coe.mpr hv) huv.ne huv
        simp [hu, hv]
    have hfilt : (Finset.univ.filter fun v ↦ c v = 0) = S := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      change (if v ∈ S then (0 : Fin 2) else 1) = 0 ↔ v ∈ S
      simp
    exact ⟨c, 0, by rw [hfilt]⟩
  · rintro ⟨c, i, rfl⟩
    refine ⟨Finset.univ.filter fun v ↦ c v = i, ⟨?_, ?_⟩, rfl⟩
    · intro u v huv
      have hne : (c u).val ≠ (c v).val := fun h ↦ c.valid huv (Fin.ext h)
      have hu2 : (c u).val < 2 := (c u).isLt
      have hv2 : (c v).val < 2 := (c v).isLt
      have hi2 : i.val < 2 := i.isLt
      rcases (by omega : (c u).val = i.val ∨ (c v).val = i.val) with hu | hv
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ u, Fin.ext hu⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ v, Fin.ext hv⟩)
    · intro u hu v hv _ huv
      have hui : c u = i := (Finset.mem_filter.mp (Finset.mem_coe.mp hu)).2
      have hvi : c v = i := (Finset.mem_filter.mp (Finset.mem_coe.mp hv)).2
      exact c.valid huv (hui.trans hvi.symm)

/-- Deleting a covering `S` leaves an edgeless graph, so $\chi(F) \le \chi(F[S]) + 1$. -/
theorem chromaticNumber_le_chromaticNumber_induce_add_one {W : Type*}
    {F : SimpleGraph W} {S : Finset W} (hS : IsCovering F S) :
    F.chromaticNumber ≤ (F.induce (S : Set W)).chromaticNumber + 1 := by
  classical
  obtain ⟨c⟩ := (F.induce (S : Set W)).colorable_chromaticNumber_of_fintype
  let m := ENat.toNat (F.induce (S : Set W)).chromaticNumber
  have hFcol : F.Colorable (m + 1) := by
    refine ⟨Coloring.mk
      (fun v ↦ if hv : v ∈ S then ⟨(c ⟨v, hv⟩).val, Nat.lt_succ_of_lt (c ⟨v, hv⟩).isLt⟩
        else ⟨m, Nat.lt_succ_self m⟩)
      fun {u v} huv ↦ ?_⟩
    by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
    · simp only [hu, hv, ↓reduceDIte, ne_eq, Fin.mk.injEq]
      have hadj : (F.induce (S : Set W)).Adj ⟨u, hu⟩ ⟨v, hv⟩ := huv
      exact fun hval ↦ c.valid hadj (Fin.ext hval)
    · simp only [hu, hv, ↓reduceDIte, ne_eq, Fin.mk.injEq]; have := (c ⟨u, hu⟩).isLt; omega
    · simp only [hu, hv, ↓reduceDIte, ne_eq, Fin.mk.injEq]; have := (c ⟨v, hv⟩).isLt; omega
    · rcases isCovering_iff.mp hS huv with hu' | hv'
      · exact (hu hu').elim
      · exact (hv hv').elim
  have hne : (F.induce (S : Set W)).chromaticNumber ≠ ⊤ :=
    ((F.induce (S : Set W)).colorable_of_fintype.chromaticNumber_le.trans_lt
      (ENat.natCast_lt_top _)).ne
  calc
    F.chromaticNumber ≤ ((m + 1 : ℕ) : ℕ∞) := hFcol.chromaticNumber_le
    _ = (m : ℕ∞) + 1 := Nat.cast_add_one m
    _ = (F.induce (S : Set W)).chromaticNumber + 1 := by rw [ENat.natCast_toNat hne]

/-- If $\chi(F) > p + 1$, then `F` admits no covering of cardinality at most `p`. -/
theorem not_isCovering_of_chromaticNumber_gt {W : Type*} {F : SimpleGraph W} {p : ℕ}
    (hχ : (p + 1 : ℕ∞) < F.chromaticNumber) :
    ¬ ∃ S : Finset W, IsCovering F S ∧ S.card ≤ p := by
  rintro ⟨S, hS, hcard⟩
  have h1 : F.chromaticNumber ≤ (F.induce (S : Set W)).chromaticNumber + 1 :=
    chromaticNumber_le_chromaticNumber_induce_add_one hS
  have h2 : (F.induce (S : Set W)).chromaticNumber ≤ (S.card : ℕ∞) := by
    simpa [Fintype.card_coe] using (F.induce (S : Set W)).chromaticNumber_le_card
  have h3 : F.chromaticNumber ≤ (p + 1 : ℕ∞) :=
    h1.trans ((add_le_add_left h2 1).trans (add_le_add_left (Nat.cast_le.mpr hcard) 1))
  exact not_lt_of_ge h3 hχ

end Coverings

/-! ### 3. The Extremal Join Graph $G(n, s, H)$ -/

section JoinEmptyGraph

/-- The join graph $G(n, s, H) = H \vee \overline{K_{n-s}}$ on `Fin s ⊕ Fin (n - s)`, obtained by
joining `H` on `Fin s` completely to an independent set of size `n - s`. -/
def joinEmptyGraph {s : ℕ} (H : SimpleGraph (Fin s)) (n : ℕ) :
    SimpleGraph (Fin s ⊕ Fin (n - s)) :=
  H.join (⊥ : SimpleGraph (Fin (n - s)))

theorem joinEmptyGraph_def {s : ℕ} (H : SimpleGraph (Fin s)) (n : ℕ) :
    joinEmptyGraph H n = H.join (⊥ : SimpleGraph (Fin (n - s))) :=
  rfl

@[simp, grind =]
theorem joinEmptyGraph_adj_inl {s : ℕ} {H : SimpleGraph (Fin s)} {n : ℕ} (u v : Fin s) :
    (joinEmptyGraph H n).Adj (Sum.inl u) (Sum.inl v) ↔ H.Adj u v :=
  Iff.rfl

@[simp]
theorem joinEmptyGraph_adj_inr {s : ℕ} {H : SimpleGraph (Fin s)} {n : ℕ} (u v : Fin (n - s)) :
    ¬ (joinEmptyGraph H n).Adj (Sum.inr u) (Sum.inr v) :=
  id

@[simp, grind .]
theorem joinEmptyGraph_adj_inl_inr {s : ℕ} {H : SimpleGraph (Fin s)} {n : ℕ}
    (u : Fin s) (w : Fin (n - s)) :
    (joinEmptyGraph H n).Adj (Sum.inl u) (Sum.inr w) :=
  trivial

@[simp, grind .]
theorem joinEmptyGraph_adj_inr_inl {s : ℕ} {H : SimpleGraph (Fin s)} {n : ℕ}
    (w : Fin (n - s)) (u : Fin s) :
    (joinEmptyGraph H n).Adj (Sum.inr w) (Sum.inl u) :=
  trivial

private lemma card_vert_joinEmptyGraph (s n : ℕ) :
    Fintype.card (Fin s ⊕ Fin (n - s)) = s + (n - s) := by
  simp

private lemma card_vert_joinEmptyGraph_of_le {s n : ℕ} (hsn : s ≤ n) :
    Fintype.card (Fin s ⊕ Fin (n - s)) = n := by
  simp; omega

/-- Exact edge count of `joinEmptyGraph H n`. -/
theorem card_edgeFinset_joinEmptyGraph {s : ℕ} (H : SimpleGraph (Fin s)) [DecidableRel H.Adj]
    (n : ℕ) [DecidableRel (joinEmptyGraph H n).Adj] :
    #(joinEmptyGraph H n).edgeFinset = #H.edgeFinset + s * (n - s) := by
  classical
  let embL : Sym2 (Fin s) ↪ Sym2 (Fin s ⊕ Fin (n - s)) :=
    ⟨Sym2.map Sum.inl, Sym2.map.injective Sum.inl_injective⟩
  let embR : Fin s × Fin (n - s) ↪ Sym2 (Fin s ⊕ Fin (n - s)) :=
    ⟨fun p ↦ s(Sum.inl p.1, Sum.inr p.2), fun p q hpq ↦ by
      rcases Sym2.eq_iff.mp hpq with ⟨h1, h2⟩ | ⟨h1, _⟩
      · exact Prod.ext (Sum.inl_injective h1) (Sum.inr_injective h2)
      · cases h1⟩
  let EL := H.edgeFinset.map embL
  let ER := (Finset.univ ×ˢ Finset.univ : Finset (Fin s × Fin (n - s))).map embR
  have hdisj : Disjoint EL ER := by
    rw [Finset.disjoint_left]
    intro e heL heR
    rcases Finset.mem_map.mp heL with ⟨e', -, rfl⟩
    rcases Finset.mem_map.mp heR with ⟨⟨a, b⟩, -, heq⟩
    induction e' using Sym2.ind with | _ u v =>
    rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  have hunion : (joinEmptyGraph H n).edgeFinset = EL ∪ ER := by
    ext e
    induction e using Sym2.ind with | _ x y =>
    simp only [mem_edgeFinset, Finset.mem_union, Finset.mem_map, Finset.mem_product,
      Finset.mem_univ, and_self, true_and, EL, ER, embL, embR, Function.Embedding.coeFn_mk]
    cases x <;> cases y
    · constructor
      · intro hadj; left; exact ⟨s(_, _), hadj, rfl⟩
      · rintro (⟨e', he', heq⟩ | ⟨⟨a, b⟩, heq⟩)
        · induction e' using Sym2.ind with | _ u v =>
          rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · obtain rfl := Sum.inl_injective ha
            obtain rfl := Sum.inl_injective hb
            exact he'
          · obtain rfl := Sum.inl_injective ha
            obtain rfl := Sum.inl_injective hb
            exact he'.symm
        · rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨_, h⟩ <;> exact nomatch h
    · exact ⟨fun _ ↦ Or.inr ⟨(_, _), rfl⟩, fun _ ↦ trivial⟩
    · exact ⟨fun _ ↦ Or.inr ⟨(_, _), Sym2.eq_swap⟩, fun _ ↦ trivial⟩
    · constructor
      · intro hadj; exact hadj.elim
      · rintro (⟨e', _, heq⟩ | ⟨⟨a, b⟩, heq⟩)
        · induction e' using Sym2.ind with | _ u v =>
          rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨h, _⟩ <;> exact nomatch h
        · rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨h, _⟩ <;> exact nomatch h
  rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map,
    Finset.card_product, Finset.card_fin, Finset.card_fin]

private lemma copyCount_top_fin_eq_card_cliqueFinset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ) :
    G.copyCount (⊤ : SimpleGraph (Fin r)) = #(G.cliqueFinset r) := by
  have hlab : G.labelledCopyCount (⊤ : SimpleGraph (Fin r)) =
      r.factorial * #(G.cliqueFinset r) := by
    simpa only [Fintype.card_fin] using G.labelledCopyCount_top (V := Fin r)
  have haut : Nat.card ((⊤ : SimpleGraph (Fin r)) ≃g (⊤ : SimpleGraph (Fin r))) =
      r.factorial := by
    let e : ((⊤ : SimpleGraph (Fin r)) ≃g (⊤ : SimpleGraph (Fin r))) ≃ Equiv.Perm (Fin r) :=
      { toFun := fun σ ↦ σ.toEquiv
        invFun := fun σ ↦ ⟨σ, fun {a b} ↦ by simp [σ.injective.eq_iff]⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  have horb := labelledCopyCount_eq_card_iso_mul_copyCount G (⊤ : SimpleGraph (Fin r))
  rw [hlab, haut] at horb
  exact Nat.mul_left_cancel (Nat.factorial_pos r) horb.symm

/-- Exact $K_r$-copy count formula for `joinEmptyGraph H n` ($r \ge 2$, $s \le n$): every
$r$-clique of $G(n, s, H)$ has either $1$ vertex in $\overline{K_{n-s}}$ and $r - 1$ vertices in
$H$, or $0$ vertices in $\overline{K_{n-s}}$ and $r$ vertices in $H$. -/
theorem copyCount_top_joinEmptyGraph {s : ℕ} (H : SimpleGraph (Fin s)) (n r : ℕ)
    (hr : 2 ≤ r) (_hsn : s ≤ n) :
    (joinEmptyGraph H n).copyCount (⊤ : SimpleGraph (Fin r)) =
      H.copyCount (⊤ : SimpleGraph (Fin (r - 1))) * (n - s) +
        H.copyCount (⊤ : SimpleGraph (Fin r)) := by
  classical
  rw [copyCount_top_fin_eq_card_cliqueFinset, copyCount_top_fin_eq_card_cliqueFinset,
    copyCount_top_fin_eq_card_cliqueFinset]
  let inlEmb : Fin s ↪ Fin s ⊕ Fin (n - s) := Function.Embedding.inl
  let leftPart : Finset (Fin s) × Fin (n - s) ↪ Finset (Fin s ⊕ Fin (n - s)) :=
    ⟨fun p ↦ insert (Sum.inr p.2) (p.1.map inlEmb), by
      rintro ⟨C₁, w₁⟩ ⟨C₂, w₂⟩ heq
      dsimp only at heq
      have hw : Sum.inr w₁ ∈ insert (Sum.inr w₂) (C₂.map inlEmb) := by
        rw [← heq]; exact Finset.mem_insert_self _ _
      rcases Finset.mem_insert.mp hw with h | h
      · obtain rfl := Sum.inr_injective h
        refine Prod.ext (Finset.ext fun v ↦ ?_) rfl
        have hv : Sum.inl v ∈ insert (Sum.inr w₁) (C₁.map inlEmb) ↔
            Sum.inl v ∈ insert (Sum.inr w₁) (C₂.map inlEmb) := by rw [heq]
        simp only [Finset.mem_insert, reduceCtorEq, Finset.mem_map, inlEmb,
          Function.Embedding.inl_apply, Sum.inl.injEq, exists_eq_right, false_or] at hv
        exact hv
      · rcases Finset.mem_map.mp h with ⟨_, _, h'⟩; cases h'⟩
  let rightPart : Finset (Fin s) ↪ Finset (Fin s ⊕ Fin (n - s)) :=
    ⟨fun C ↦ C.map inlEmb, Finset.map_injective inlEmb⟩
  let S₁ := (H.cliqueFinset (r - 1) ×ˢ Finset.univ).map leftPart
  let S₂ := (H.cliqueFinset r).map rightPart
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro C hC₁ hC₂
    rcases Finset.mem_map.mp hC₁ with ⟨⟨C', w⟩, -, rfl⟩
    rcases Finset.mem_map.mp hC₂ with ⟨C'', -, heq⟩
    change C''.map inlEmb = insert (Sum.inr w) (C'.map inlEmb) at heq
    have hw : Sum.inr w ∈ C''.map inlEmb := by
      rw [heq]; exact Finset.mem_insert_self _ _
    rcases Finset.mem_map.mp hw with ⟨_, _, h'⟩; cases h'
  have hunion : (joinEmptyGraph H n).cliqueFinset r = S₁ ∪ S₂ := by
    ext C
    simp only [mem_cliqueFinset_iff, Finset.mem_union, Finset.mem_map, Finset.mem_product,
      Finset.mem_univ, and_true, S₁, S₂, leftPart, rightPart, Function.Embedding.coeFn_mk]
    constructor
    · intro ⟨hclq, hcard⟩
      let CR := C.filter fun x : Fin s ⊕ Fin (n - s) ↦ x.isRight
      have hCR_le : CR.card ≤ 1 := by
        refine Finset.card_le_one.mpr fun x hx y hy ↦ ?_
        obtain ⟨hxC, hxR⟩ := Finset.mem_filter.mp hx
        obtain ⟨hyC, hyR⟩ := Finset.mem_filter.mp hy
        cases x with
        | inl _ => simp at hxR
        | inr w₁ =>
          cases y with
          | inl _ => simp at hyR
          | inr w₂ =>
            by_contra hne
            exact joinEmptyGraph_adj_inr w₁ w₂ (hclq hxC hyC hne)
      rcases (show CR.card = 0 ∨ CR.card = 1 by omega) with h0 | h1
      · right
        let CL : Finset (Fin s) := C.preimage Sum.inl (Set.injOn_of_injective Sum.inl_injective)
        have hC_eq : CL.map inlEmb = C := by
          ext x
          cases x with
          | inl v => simp [CL, inlEmb]
          | inr w =>
            simp only [Finset.mem_map, inlEmb, Function.Embedding.inl_apply, reduceCtorEq,
              and_false, exists_false, false_iff]
            intro hwC
            have : (Sum.inr w : Fin s ⊕ Fin (n - s)) ∈ CR :=
              Finset.mem_filter.mpr ⟨hwC, rfl⟩
            rw [Finset.card_eq_zero.mp h0] at this
            exact Finset.notMem_empty _ this
        refine ⟨CL, ⟨?_, ?_⟩, hC_eq⟩
        · intro u hu v hv huv
          exact hclq (Finset.mem_preimage.mp hu) (Finset.mem_preimage.mp hv)
            (Sum.inl_injective.ne huv)
        · rw [← Finset.card_map inlEmb, hC_eq, hcard]
      · left
        obtain ⟨x, hxCR⟩ := Finset.card_eq_one.mp h1
        obtain ⟨hxC, hxR⟩ := Finset.mem_filter.mp (hxCR ▸ Finset.mem_singleton_self x)
        cases x with
        | inl _ => simp at hxR
        | inr w =>
          let CL : Finset (Fin s) := C.preimage Sum.inl (Set.injOn_of_injective Sum.inl_injective)
          have hC_eq : insert (Sum.inr w) (CL.map inlEmb) = C := by
            ext y
            cases y with
            | inl v => simp [CL, inlEmb]
            | inr w' =>
              simp only [Finset.mem_insert, Sum.inr.injEq, Finset.mem_map, inlEmb,
                Function.Embedding.inl_apply, reduceCtorEq, and_false, exists_false, or_false]
              refine ⟨fun h ↦ h ▸ hxC, fun hw'C ↦ ?_⟩
              have : (Sum.inr w' : Fin s ⊕ Fin (n - s)) ∈ CR :=
                Finset.mem_filter.mpr ⟨hw'C, rfl⟩
              rw [hxCR, Finset.mem_singleton] at this
              exact Sum.inr_injective this
          have hnotmem : (Sum.inr w : Fin s ⊕ Fin (n - s)) ∉ CL.map inlEmb := by
            simp [inlEmb]
          refine ⟨(CL, w), ⟨?_, ?_⟩, hC_eq⟩
          · intro u hu v hv huv
            exact hclq (Finset.mem_preimage.mp (show u ∈ CL from hu))
              (Finset.mem_preimage.mp (show v ∈ CL from hv)) (Sum.inl_injective.ne huv)
          · dsimp only
            have hsz : (insert (Sum.inr w) (CL.map inlEmb)).card = r := hC_eq.symm ▸ hcard
            rw [Finset.card_insert_of_notMem hnotmem, Finset.card_map] at hsz
            omega
    · rintro (⟨⟨C', w⟩, hclq', rfl⟩ | ⟨C', hclq', rfl⟩)
      · have hnotmem : (Sum.inr w : Fin s ⊕ Fin (n - s)) ∉ C'.map inlEmb := by simp [inlEmb]
        refine ⟨?_, ?_⟩
        · rintro x hx y hy hne
          rcases Finset.mem_insert.mp hx with rfl | hx' <;>
            rcases Finset.mem_insert.mp hy with rfl | hy'
          · exact (hne rfl).elim
          · rcases Finset.mem_map.mp hy' with ⟨v, _, rfl⟩
            exact joinEmptyGraph_adj_inr_inl w v
          · rcases Finset.mem_map.mp hx' with ⟨u, _, rfl⟩
            exact joinEmptyGraph_adj_inl_inr u w
          · rcases Finset.mem_map.mp hx' with ⟨u, hu, rfl⟩
            rcases Finset.mem_map.mp hy' with ⟨v, hv, rfl⟩
            exact hclq'.1 hu hv (Sum.inl_injective.ne_iff.mp hne)
        · change #(insert (Sum.inr w) (C'.map inlEmb)) = r
          rw [Finset.card_insert_of_notMem hnotmem, Finset.card_map, hclq'.2]; omega
      · refine ⟨?_, ?_⟩
        · rintro x hx y hy hne
          rcases Finset.mem_map.mp hx with ⟨u, hu, rfl⟩
          rcases Finset.mem_map.mp hy with ⟨v, hv, rfl⟩
          exact hclq'.1 hu hv (Sum.inl_injective.ne_iff.mp hne)
        · rw [Finset.card_map, hclq'.2]
  rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map,
    Finset.card_product, Finset.card_fin]

/-- `joinEmptyGraph H n` has no matching of size `s + 1`. -/
theorem not_hasMatchingOfSize_joinEmptyGraph {s : ℕ} (H : SimpleGraph (Fin s)) (n : ℕ) :
    ¬ (joinEmptyGraph H n).HasMatchingOfSize (s + 1) := by
  classical
  rintro ⟨M, hM, hcard⟩
  have hex_left (e : Sym2 (Fin s ⊕ Fin (n - s))) (he : e ∈ M) :
      ∃ u : Fin s, Sum.inl u ∈ e := by
    induction e using Sym2.ind with | _ x y =>
    have hadj : (joinEmptyGraph H n).Adj x y := (joinEmptyGraph H n).mem_edgeSet.mp (hM.1 he)
    cases x with
    | inl u => exact ⟨u, Sym2.mem_mk_left _ _⟩
    | inr w =>
      cases y with
      | inl v => exact ⟨v, Sym2.mem_mk_right _ _⟩
      | inr w' => exact (joinEmptyGraph_adj_inr w w' hadj).elim
  choose f hf using fun e : M ↦ hex_left e.1 e.2
  have hfinj : Function.Injective f := by
    intro e₁ e₂ heq
    apply Subtype.ext
    refine hM.eq_of_mem e₁.2 e₂.2 (hf e₁) ?_
    rw [heq]; exact hf e₂
  have hle := Fintype.card_le_of_injective f hfinj
  rw [Fintype.card_coe, hcard, Fintype.card_fin] at hle
  omega

/-- Consequently, `joinEmptyGraph H n` is $M_{s+1}$-free. -/
theorem free_matchingGraph_joinEmptyGraph {s : ℕ} (H : SimpleGraph (Fin s)) (n : ℕ) :
    (matchingGraph (s + 1)).2.Free (joinEmptyGraph H n) :=
  (matchingGraph_free_iff (joinEmptyGraph H n) (s + 1)).mpr
    (not_hasMatchingOfSize_joinEmptyGraph H n)

/-- If `H` is $\mathcal{F}[s]$-free, then $G(n, s, H)$ is `F`-free for every `n`. -/
theorem isFamilyFree_coveringFamily_imp_free_joinEmptyGraph {W : Type*} [Fintype W]
    {F : SimpleGraph W} {s : ℕ} {H : SimpleGraph (Fin s)}
    (hH : IsFamilyFree (coveringFamily F s) H) (n : ℕ) :
    F.Free (joinEmptyGraph H n) := by
  classical
  rintro ⟨f⟩
  let S : Finset W := Finset.univ.filter fun w : W ↦ (f w).isLeft
  have hS_cov : IsCovering F S := by
    intro u v huv
    have hadj : (joinEmptyGraph H n).Adj (f.toHom u) (f.toHom v) := f.toHom.map_adj huv
    cases hu : f u with
    | inl a => exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ u, by simp [hu]⟩)
    | inr a =>
      cases hv : f v with
      | inl b => exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ v, by simp [hv]⟩)
      | inr b =>
        change (joinEmptyGraph H n).Adj (f u) (f v) at hadj
        rw [hu, hv] at hadj
        exact (joinEmptyGraph_adj_inr a b hadj).elim
  let g : S → Fin s := fun w ↦ (f w.1).getLeft (Finset.mem_filter.mp w.2).2
  have hginj : Function.Injective g := by
    intro w₁ w₂ heq
    apply Subtype.ext
    apply f.injective
    have h₁ : Sum.inl (g w₁) = f.toHom w₁.1 := Sum.inl_getLeft _ _
    have h₂ : Sum.inl (g w₂) = f.toHom w₂.1 := Sum.inl_getLeft _ _
    rw [← h₁, ← h₂, heq]
  have hS_card : S.card ≤ s := by
    simpa [Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective g hginj
  have hmem : toFinGraph (F.induce (S : Set W)) ∈ coveringFamily F s := by
    rw [coveringFamily_of_exists F s ⟨S, hS_cov, hS_card⟩]
    exact ⟨S, ⟨hS_cov, hS_card⟩, rfl⟩
  have hcopyInd : Copy (F.induce (S : Set W)) H :=
    { toHom :=
        { toFun := g
          map_rel' := fun {w₁ w₂} hadj ↦ by
            have hadj' : (joinEmptyGraph H n).Adj (f.toHom w₁.1) (f.toHom w₂.1) :=
              f.toHom.map_adj hadj
            have h₁ : Sum.inl (g w₁) = f.toHom w₁.1 := Sum.inl_getLeft _ _
            have h₂ : Sum.inl (g w₂) = f.toHom w₂.1 := Sum.inl_getLeft _ _
            rw [← h₁, ← h₂] at hadj'
            exact hadj' }
      injective' := hginj }
  exact hH _ hmem ⟨hcopyInd.comp (toFinGraphIso (F.induce (S : Set W))).symm.toCopy⟩

/-- Conversely, when $n \ge s + |V(F)|$, $F$-freeness of $G(n, s, H)$ implies that `H` is
$\mathcal{F}[s]$-free. -/
theorem free_joinEmptyGraph_imp_isFamilyFree_coveringFamily {W : Type*} [Fintype W]
    {F : SimpleGraph W} {s n : ℕ} (hn : s + Fintype.card W ≤ n)
    {H : SimpleGraph (Fin s)} (hfree : F.Free (joinEmptyGraph H n)) :
    IsFamilyFree (coveringFamily F s) H := by
  classical
  intro K hK ⟨g⟩
  by_cases hex : ∃ S : Finset W, IsCovering F S ∧ S.card ≤ s
  · rw [coveringFamily_of_exists F s hex] at hK
    rcases hK with ⟨S, ⟨hScov, _⟩, rfl⟩
    let g' : Copy (F.induce (S : Set W)) H :=
      g.comp (toFinGraphIso (F.induce (S : Set W))).toCopy
    let Sc := Finset.univ \ S
    have hSc_card : Sc.card ≤ n - s := by
      have hsum : Sc.card + S.card = Fintype.card W := by
        simpa [Sc] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
      omega
    let embSc : Sc ↪ Fin (n - s) :=
      (Fintype.equivFin Sc).toEmbedding.trans
        (Fin.castLEEmb (by simpa [Fintype.card_coe] using hSc_card))
    let f : W → Fin s ⊕ Fin (n - s) := fun w ↦
      if hw : w ∈ S then Sum.inl (g' ⟨w, hw⟩)
      else Sum.inr (embSc ⟨w, Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hw⟩⟩)
    have hfinj : Function.Injective f := by
      intro u v huv
      by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
      · simp only [f, hu, hv, ↓reduceDIte, Sum.inl.injEq] at huv
        exact congrArg Subtype.val (g'.injective huv)
      · simp only [f, hu, hv, ↓reduceDIte, reduceCtorEq] at huv
      · simp only [f, hu, hv, ↓reduceDIte, reduceCtorEq] at huv
      · simp only [f, hu, hv, ↓reduceDIte, Sum.inr.injEq] at huv
        exact congrArg Subtype.val (embSc.injective huv)
    refine hfree ⟨{ toHom := { toFun := f, map_rel' := fun {u v} huv ↦ ?_ }, injective' := hfinj }⟩
    by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
    · simp only [f, hu, hv, ↓reduceDIte, joinEmptyGraph_adj_inl]
      exact g'.toHom.map_adj huv
    · simp only [f, hu, hv, ↓reduceDIte, joinEmptyGraph_adj_inl_inr]
    · simp only [f, hu, hv, ↓reduceDIte, joinEmptyGraph_adj_inr_inl]
    · rcases isCovering_iff.mp hScov huv with hu' | hv'
      · exact (hu hu').elim
      · exact (hv hv').elim
  · rw [coveringFamily_of_not_exists F s hex] at hK
    rcases hK with rfl
    have hle := Fintype.card_le_of_injective g g.injective
    simp only [Fintype.card_fin] at hle
    omega

/-- Lower bound on $\mathrm{ex}(n, K_r, \{M_{s+1}, F\})$ via $G(n, s, H)$ for any
$\mathcal{F}[s]$-free graph `H` on `s` vertices when $s + |V(F)| \le n$ and $r \ge 2$. -/
theorem lower_bound_familyGeneralizedExtremalNumber_joinEmptyGraph {W : Type*} [Fintype W]
    (F : SimpleGraph W) {s n r : ℕ} (hr : 2 ≤ r) (hn : s + Fintype.card W ≤ n)
    {H : SimpleGraph (Fin s)} (hH : IsFamilyFree (coveringFamily F s) H) :
    H.copyCount (⊤ : SimpleGraph (Fin (r - 1))) * (n - s) +
        H.copyCount (⊤ : SimpleGraph (Fin r)) ≤
      familyGeneralizedExtremalNumber n (⊤ : SimpleGraph (Fin r))
        {matchingGraph (s + 1), toFinGraph F} := by
  have hsn : s ≤ n := by omega
  have hfreeF : F.Free (joinEmptyGraph H n) :=
    isFamilyFree_coveringFamily_imp_free_joinEmptyGraph hH n
  have hfreeFin : (toFinGraph F).2.Free (joinEmptyGraph H n) :=
    (free_congr (toFinGraphIso F) .refl).mp hfreeF
  have hfam : IsFamilyFree {matchingGraph (s + 1), toFinGraph F} (joinEmptyGraph H n) :=
    (isFamilyFree_pair _ _ _).mpr ⟨free_matchingGraph_joinEmptyGraph H n, hfreeFin⟩
  rw [← copyCount_top_joinEmptyGraph H n r hr hsn]
  exact copyCount_le_familyGeneralizedExtremalNumber (card_vert_joinEmptyGraph_of_le hsn) hfam

end JoinEmptyGraph

/-! ### 4. Balanced Trees and Balanced Forests -/

section BalancedForest

/-- A finite simple graph `T` is a *balanced tree* if `T` is a tree admitting a proper 2-coloring
whose two color classes have equal cardinality. -/
def IsBalancedTree {W : Type*} [Fintype W] (T : SimpleGraph W) : Prop := by
  classical
  exact T.IsTree ∧
    ∃ c : T.Coloring (Fin 2),
      (Finset.univ.filter fun v ↦ c v = 0).card = (Finset.univ.filter fun v ↦ c v = 1).card

/-- A finite simple graph `F` is a *balanced forest* if `F` is acyclic and every connected
component induces a balanced tree. -/
def IsBalancedForest {W : Type*} [Fintype W] (F : SimpleGraph W) : Prop := by
  classical
  exact F.IsAcyclic ∧ ∀ C : F.ConnectedComponent, IsBalancedTree (F.induce C.supp)

private lemma coloring_fin_two_eq_or_eq_sub_of_connected {W : Type*} {T : SimpleGraph W}
    (hconn : T.Connected) (c₁ c₂ : T.Coloring (Fin 2)) :
    (∀ v : W, c₁ v = c₂ v) ∨ (∀ v : W, c₁ v = 1 - c₂ v) := by
  obtain ⟨v₀⟩ := hconn.nonempty
  have hwalk : ∀ {u v : W} (p : T.Walk u v), (c₁ u = c₂ u) ↔ (c₁ v = c₂ v) := by
    intro u v p
    induction p with
    | nil => rfl
    | @cons a b _ hadj _ ih =>
      have h1 : c₁ a ≠ c₁ b := c₁.valid hadj
      have h2 : c₂ a ≠ c₂ b := c₂.valid hadj
      have ha1 : (c₁ a).val < 2 := (c₁ a).isLt
      have hb1 : (c₁ b).val < 2 := (c₁ b).isLt
      have ha2 : (c₂ a).val < 2 := (c₂ a).isLt
      have hb2 : (c₂ b).val < 2 := (c₂ b).isLt
      have h1' : (c₁ a).val ≠ (c₁ b).val := fun h ↦ h1 (Fin.ext h)
      have h2' : (c₂ a).val ≠ (c₂ b).val := fun h ↦ h2 (Fin.ext h)
      have hstep : (c₁ a = c₂ a) ↔ (c₁ b = c₂ b) := by
        constructor <;> intro h <;> have hv := congrArg Fin.val h <;> ext <;> omega
      exact hstep.trans ih
  by_cases h0 : c₁ v₀ = c₂ v₀
  · exact Or.inl fun v ↦ (hwalk (hconn v₀ v).some).mp h0
  · refine Or.inr fun v ↦ ?_
    have hne : c₁ v ≠ c₂ v := fun hv ↦ h0 ((hwalk (hconn v₀ v).some).mpr hv)
    have h1 : (c₁ v).val < 2 := (c₁ v).isLt
    have h2 : (c₂ v).val < 2 := (c₂ v).isLt
    have h12 : (c₁ v).val ≠ (c₂ v).val := fun h ↦ hne (Fin.ext h)
    ext
    simp only [Fin.val_sub]
    omega

private lemma filter_eq_zero_add_filter_eq_one {W : Type*} [Fintype W] (c : W → Fin 2) :
    (Finset.univ.filter fun v ↦ c v = 0).card +
      (Finset.univ.filter fun v ↦ c v = 1).card = Fintype.card W := by
  classical
  have hcompl : (Finset.univ.filter fun v ↦ ¬ c v = 0) =
      (Finset.univ.filter fun v ↦ c v = 1) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hlt : (c v).val < 2 := (c v).isLt
    refine ⟨fun hne ↦ ?_, fun h1 h0 ↦ ?_⟩
    · have : (c v).val ≠ 0 := fun h ↦ hne (Fin.ext h)
      ext; omega
    · have := congrArg Fin.val (h0.symm.trans h1); omega
  rw [← hcompl]
  exact (Finset.card_filter_add_card_filter_not (fun v ↦ c v = 0)).trans Finset.card_univ

/-- In a balanced tree `T`, every proper 2-coloring has equal-sized color classes. -/
theorem IsBalancedTree.card_colorClass_eq {W : Type*} [Fintype W] {T : SimpleGraph W}
    (hT : IsBalancedTree T) (c : T.Coloring (Fin 2)) :
    (Finset.univ.filter fun v ↦ c v = 0).card = (Finset.univ.filter fun v ↦ c v = 1).card := by
  classical
  rcases hT with ⟨htree, c₀, hc₀⟩
  have hc₀' : (Finset.univ.filter fun v ↦ c₀ v = 0).card =
      (Finset.univ.filter fun v ↦ c₀ v = 1).card := by
    convert hc₀
  rcases coloring_fin_two_eq_or_eq_sub_of_connected htree.connected c c₀ with heq | hopp
  · have h0 : (Finset.univ.filter fun v ↦ c v = 0) = (Finset.univ.filter fun v ↦ c₀ v = 0) := by
      ext v; simp [heq v]
    have h1 : (Finset.univ.filter fun v ↦ c v = 1) = (Finset.univ.filter fun v ↦ c₀ v = 1) := by
      ext v; simp [heq v]
    rw [h0, h1, hc₀']
  · have h0 : (Finset.univ.filter fun v ↦ c v = 0) = (Finset.univ.filter fun v ↦ c₀ v = 1) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hopp v]
      have hlt : (c₀ v).val < 2 := (c₀ v).isLt
      constructor <;> intro h <;> have hv := congrArg Fin.val h <;>
        simp only [Fin.val_sub, Fin.val_one', Fin.val_zero] at hv <;> ext <;> omega
    have h1 : (Finset.univ.filter fun v ↦ c v = 1) = (Finset.univ.filter fun v ↦ c₀ v = 0) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hopp v]
      have hlt : (c₀ v).val < 2 := (c₀ v).isLt
      constructor <;> intro h <;> have hv := congrArg Fin.val h <;>
        simp only [Fin.val_sub, Fin.val_one', Fin.val_zero] at hv <;> ext <;> omega
    rw [h0, h1, hc₀']

/-- Every balanced tree has an even number of vertices, at least `2`. -/
theorem IsBalancedTree.even_card_and_two_le {W : Type*} [Fintype W] {T : SimpleGraph W}
    (hT : IsBalancedTree T) :
    Even (Fintype.card W) ∧ 2 ≤ Fintype.card W := by
  classical
  rcases hT with ⟨htree, c, hc⟩
  have hsum := filter_eq_zero_add_filter_eq_one (fun v ↦ c v)
  have heven : Even (Fintype.card W) := ⟨(Finset.univ.filter fun v ↦ c v = 0).card, by omega⟩
  obtain ⟨v₀⟩ := htree.connected.nonempty
  have hpos : 0 < Fintype.card W := Fintype.card_pos_iff.mpr ⟨v₀⟩
  exact ⟨heven, by omega⟩

/-- In a balanced tree `T`, every proper 2-coloring has both color classes of size
`Fintype.card W / 2`. -/
theorem IsBalancedTree.card_colorClass_eq_half {W : Type*} [Fintype W] {T : SimpleGraph W}
    (hT : IsBalancedTree T) (c : T.Coloring (Fin 2)) :
    (Finset.univ.filter fun v ↦ c v = 0).card = Fintype.card W / 2 ∧
      (Finset.univ.filter fun v ↦ c v = 1).card = Fintype.card W / 2 := by
  classical
  have heq := hT.card_colorClass_eq c
  have hsum := filter_eq_zero_add_filter_eq_one (fun v ↦ c v)
  exact ⟨by omega, by omega⟩

/-- Every balanced forest has an even number of vertices and is bipartite. -/
theorem IsBalancedForest.even_card_and_isBipartite {W : Type*} [Fintype W] {F : SimpleGraph W}
    (hF : IsBalancedForest F) :
    Even (Fintype.card W) ∧ F.IsBipartite := by
  classical
  rcases hF with ⟨_, hcomp⟩
  have hcomp' : ∀ C : F.ConnectedComponent, IsBalancedTree (F.induce C.supp) := hcomp
  have hpart : Fintype.card W = ∑ C : F.ConnectedComponent, Fintype.card C.supp := by
    let e : W ≃ Σ C : F.ConnectedComponent, C.supp :=
      { toFun := fun v ↦ ⟨F.connectedComponentMk v, ⟨v, rfl⟩⟩
        invFun := fun p ↦ p.2.1
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨C, ⟨v, hv⟩⟩ ↦ by
          have : F.connectedComponentMk v = C := hv
          subst this; rfl }
    rw [Fintype.card_congr e, Fintype.card_sigma]
  have heven : Even (Fintype.card W) := by
    rw [hpart]
    exact Finset.even_sum _ fun C _ ↦ (hcomp' C).even_card_and_two_le.1
  choose cC _ using fun C : F.ConnectedComponent ↦ (hcomp' C).2
  have htransport : ∀ {C₁ C₂ : F.ConnectedComponent} (h : C₁ = C₂) {v : W} (hv : v ∈ C₁.supp),
      cC C₁ ⟨v, hv⟩ = cC C₂ ⟨v, h ▸ hv⟩ := by
    rintro C _ rfl _ _; rfl
  have hbip : F.IsBipartite := by
    refine ⟨Coloring.mk (fun v ↦ cC (F.connectedComponentMk v) ⟨v, rfl⟩) fun {u v} huv ↦ ?_⟩
    have hce : F.connectedComponentMk u = F.connectedComponentMk v :=
      ConnectedComponent.sound (Adj.reachable huv)
    intro heq
    have hcol_eq : cC (F.connectedComponentMk u) ⟨u, rfl⟩ =
        cC (F.connectedComponentMk u) ⟨v, hce.symm⟩ :=
      heq.trans (htransport hce.symm rfl)
    exact (cC (F.connectedComponentMk u)).valid
      (show (F.induce _).Adj ⟨u, rfl⟩ ⟨v, hce.symm⟩ from huv) hcol_eq
  exact ⟨heven, hbip⟩

/-- Every independent covering `S` of a balanced forest `F` has cardinality `Fintype.card W / 2`. -/
theorem IsBalancedForest.card_eq_half_of_isIndepCovering {W : Type*} [Fintype W]
    {F : SimpleGraph W} (hF : IsBalancedForest F) {S : Finset W} (hS : IsIndepCovering F S) :
    S.card = Fintype.card W / 2 := by
  classical
  rcases hF with ⟨_, hcomp⟩
  have hcomp' : ∀ C : F.ConnectedComponent, IsBalancedTree (F.induce C.supp) := hcomp
  let c : F.Coloring (Fin 2) :=
    Coloring.mk (fun v ↦ if v ∈ S then (0 : Fin 2) else 1) fun {u v} huv ↦ by
      rcases isCovering_iff.mp hS.1 huv with hu | hv
      · have hv : v ∉ S := fun hv' ↦
          hS.2 (Finset.mem_coe.mpr hu) (Finset.mem_coe.mpr hv') huv.ne huv
        simp [hu, hv]
      · have hu : u ∉ S := fun hu' ↦
          hS.2 (Finset.mem_coe.mpr hu') (Finset.mem_coe.mpr hv) huv.ne huv
        simp [hu, hv]
  have hS_eq : S.card = (Finset.univ.filter fun v : W ↦ c v = 0).card := by
    congr 1; ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change v ∈ S ↔ (if v ∈ S then (0 : Fin 2) else 1) = 0
    split_ifs <;> simp_all
  have hsplit : (Finset.univ.filter fun v : W ↦ c v = 0).card =
      ∑ C : F.ConnectedComponent,
        (Finset.univ.filter fun x : C.supp ↦ c x.1 = 0).card := by
    let e : {v : W // c v = 0} ≃ Σ C : F.ConnectedComponent, {x : C.supp // c x.1 = 0} :=
      { toFun := fun v ↦ ⟨F.connectedComponentMk v.1, ⟨⟨v.1, rfl⟩, v.2⟩⟩
        invFun := fun p ↦ ⟨p.2.1.1, p.2.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨C, ⟨⟨v, hv⟩, hc⟩⟩ ↦ by
          have : F.connectedComponentMk v = C := hv
          subst this; rfl }
    rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_sigma]
    refine Finset.sum_congr rfl fun C _ ↦ Fintype.card_subtype _
  have hcomp_half (C : F.ConnectedComponent) :
      (Finset.univ.filter fun x : C.supp ↦ c x.1 = 0).card = Fintype.card C.supp / 2 := by
    let cC : (F.induce C.supp).Coloring (Fin 2) :=
      Coloring.mk (fun x : C.supp ↦ c x.1) fun {x y} hxy ↦ c.valid hxy
    exact ((hcomp' C).card_colorClass_eq_half cC).1
  have hpart : Fintype.card W = ∑ C : F.ConnectedComponent, Fintype.card C.supp := by
    let e : W ≃ Σ C : F.ConnectedComponent, C.supp :=
      { toFun := fun v ↦ ⟨F.connectedComponentMk v, ⟨v, rfl⟩⟩
        invFun := fun p ↦ p.2.1
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨C, ⟨v, hv⟩⟩ ↦ by
          have : F.connectedComponentMk v = C := hv
          subst this; rfl }
    rw [Fintype.card_congr e, Fintype.card_sigma]
  rw [hS_eq, hsplit]
  simp_rw [hcomp_half]
  have hevenC (C : F.ConnectedComponent) : 2 * (Fintype.card C.supp / 2) = Fintype.card C.supp := by
    obtain ⟨m, hm⟩ := (hcomp' C).even_card_and_two_le.1
    omega
  have h2 : 2 * (∑ C : F.ConnectedComponent, Fintype.card C.supp / 2) = Fintype.card W := by
    rw [Finset.mul_sum, hpart]
    exact Finset.sum_congr rfl fun C _ ↦ hevenC C
  omega

/-- For any balanced forest `F`, $p(F) = |V(F)| / 2$. -/
theorem IsBalancedForest.minIndepCovering_eq {W : Type*} [Fintype W] {F : SimpleGraph W}
    (hF : IsBalancedForest F) :
    minIndepCovering F = ((Fintype.card W / 2 : ℕ) : ℕ∞) := by
  have hbip : F.IsBipartite := hF.even_card_and_isBipartite.2
  obtain ⟨_, S, hS, _⟩ := isIndepCovering_of_isBipartite hbip
  have hS_half : S.card = Fintype.card W / 2 := hF.card_eq_half_of_isIndepCovering hS
  refine le_antisymm ?_ ?_
  · rw [← hS_half]
    exact minIndepCovering_le_of_isIndepCovering hS
  · rw [minIndepCovering_def]
    refine le_sInf ?_
    rintro k ⟨S', hS', rfl⟩
    rw [hF.card_eq_half_of_isIndepCovering hS']

end BalancedForest

end Papers.arxiv_2307_11983

end
