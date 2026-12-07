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

public import Mathlib.Analysis.Complex.Order
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2302_10538.Bilabelled

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Logic.Relation

/-!
# Graph Isomorphism Relaxations, Matrix Families, and Clique Membership in $\mathcal{L}_t$

This module builds on `Papers.arxiv_2302_10538.Bilabelled` to define atomic relation types,
partial isomorphisms, the level-$t$ Lasserre and Sherali--Adams relaxations of graph isomorphism,
matrix families ($\mathcal{S}_+$, real $\mathcal{S}_+$, $\mathcal{DNN}$), and level-$t$
$\mathcal{K}$-isomorphism, together with Observation 4.2 (`obs:lt-clique`, $K_{3t}$ underlies a
graph in $\mathcal{L}_t$) and complement invariance (Remark 3.4 / `rem:complements`).

## Main declarations

* `Papers.arxiv_2302_10538.clique3t_mem_underlyingLasserre`: for `t ≥ 1`, $K_{3t}$ underlies a
  bilabelled graph in $\mathcal{L}_t$.
* `Papers.arxiv_2302_10538.SameRelType`, `IsPartialIso`: equality and adjacency preservation on
  vertex tuples and finite relations.
* `Papers.arxiv_2302_10538.LasserreSol`, `LasserreEquiv`, `LasserrePlusEquiv`: level-$t$
  Lasserre relaxation of $\mathrm{ISO}(G, H)$ with and without non-negativity constraints.
* `Papers.arxiv_2302_10538.SheraliAdamsSol`, `SheraliAdamsEquiv`,
  `lasserreSol_to_sheraliAdamsSol`: level-$t$ Sherali--Adams relaxation and restriction from
  Lasserre solutions.
* `Papers.arxiv_2302_10538.IsSPlus`, `IsRealSPlus`, `IsDNN`, `KIsomorphismMatrix`,
  `KIsomorphic`, `kIsomorphic_compl_iff`: matrix families and level-$t$ $\mathcal{K}$-isomorphism.

## Source correspondence

Corresponds to Section 2.4 (Definition 2.7 / `def:lasserre`), Section 3.1 (Definition 3.3 /
`def:K-isomorphic`, Remark 3.4 / `rem:complements`), and Section 4 (Observation 4.2 /
`obs:lt-clique`) of `final-theoretics.tex` (`arXiv:2302.10538v3`).
-/

public section

namespace Papers.arxiv_2302_10538

open SimpleGraph
open scoped ComplexOrder Matrix

section CliqueInLasserre

private def clique3tMap {t : ℕ} :
    Fin (2 * t) ⊕ (Fin (2 * t) ⊕ Fin (2 * t)) → Fin (3 * t)
  | .inl x =>
    match (joinFin t).symm x with
    | .inl i => ⟨i.1, by omega⟩
    | .inr k => ⟨2 * t + k.1, by omega⟩
  | .inr (.inl x) =>
    match (joinFin t).symm x with
    | .inl i => ⟨i.1, by omega⟩
    | .inr j => ⟨t + j.1, by omega⟩
  | .inr (.inr y) =>
    match (joinFin t).symm y with
    | .inl j => ⟨t + j.1, by omega⟩
    | .inr k => ⟨2 * t + k.1, by omega⟩

/-- Observation `obs:lt-clique`: for `t ≥ 1`, $\mathcal{L}_t$ contains a simple bilabelled
graph whose underlying unlabelled simple graph is isomorphic to $K_{3t}$. -/
theorem clique3t_mem_underlyingLasserre {t : ℕ} (_ht : 1 ≤ t) :
    UnderlyingSimple (InLasserre t) (completeGraph (Fin (3 * t))) := by
  let E : BilabelledGraph t t :=
    BilabelledGraph.ofSimpleGraph (completeGraph (Fin (2 * t)))
      (fun i ↦ joinFin t (.inl i)) (fun j ↦ joinFin t (.inr j))
  have hE : IsAtomic E := by
    intro x
    rcases h : (joinFin t).symm x with a | b
    · left; exact ⟨a, by simp [E, ← (Equiv.symm_apply_eq (joinFin t)).mp h]⟩
    · right; exact ⟨b, by simp [E, ← (Equiv.symm_apply_eq (joinFin t)).mp h]⟩
  let B : BilabelledGraph t t := E.parallel (E.series E)
  have hB_mem : InLasserre t B := .parallelAtomic hE (.series (.atomic hE) (.atomic hE))
  let ss := BilabelledGraph.seriesSetoid E E
  let ps := BilabelledGraph.parallelSetoid E (E.series E)
  let fSeries : E.Vertex ⊕ E.Vertex → Fin (3 * t) := fun
    | .inl x => clique3tMap (.inr (.inl x))
    | .inr y => clique3tMap (.inr (.inr y))
  have hfSeries_inv : ∀ a b : E.Vertex ⊕ E.Vertex, ss.r a b → fSeries a = fSeries b := by
    intro a b hab
    change Relation.EqvGen _ a b at hab
    induction hab with
    | rel _ _ r =>
      rcases r with ⟨i, rfl, rfl⟩
      simp [fSeries, clique3tMap, E]
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ i1 i2 => exact i1.trans i2
  let fRaw : E.Vertex ⊕ (E.series E).Vertex → Fin (3 * t) := fun
    | .inl x => clique3tMap (.inl x)
    | .inr q => Quotient.lift fSeries hfSeries_inv q
  have hfRaw_inv : ∀ a b : E.Vertex ⊕ (E.series E).Vertex,
      ps.r a b → fRaw a = fRaw b := by
    intro a b hab
    change Relation.EqvGen _ a b at hab
    induction hab with
    | rel _ _ r =>
      rcases r with ⟨i, rfl, rfl⟩ | ⟨j, rfl, rfl⟩
      · change clique3tMap (.inl (E.inLabel i)) =
          Quotient.lift fSeries hfSeries_inv (Quotient.mk ss (.inl (E.inLabel i)))
        rw [Quotient.lift_mk]; simp [fSeries, clique3tMap, E]
      · change clique3tMap (.inl (E.outLabel j)) =
          Quotient.lift fSeries hfSeries_inv (Quotient.mk ss (.inr (E.outLabel j)))
        rw [Quotient.lift_mk]; simp [fSeries, clique3tMap, E]
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ i1 i2 => exact i1.trans i2
  let toFin : B.Vertex → Fin (3 * t) := Quotient.lift fRaw hfRaw_inv
  let invFin : Fin (3 * t) → B.Vertex := fun n ↦
    if h1 : n.1 < t then
      Quotient.mk ps (.inl (E.inLabel ⟨n.1, h1⟩))
    else if h2 : n.1 < 2 * t then
      Quotient.mk ps (.inr (Quotient.mk ss (.inl (E.outLabel ⟨n.1 - t, by omega⟩))))
    else
      Quotient.mk ps (.inl (E.outLabel ⟨n.1 - 2 * t, by omega⟩))
  have hLeft : ∀ b : B.Vertex, invFin (toFin b) = b := by
    intro b
    refine Quotient.inductionOn b fun a ↦ ?_
    rcases a with x | q
    · change invFin (clique3tMap (.inl x)) = Quotient.mk ps (.inl x)
      rcases hx : (joinFin t).symm x with i | k
      · have hx' : x = E.inLabel i := (Equiv.symm_apply_eq (joinFin t)).mp hx
        simp [clique3tMap, hx, invFin, i.isLt, ← hx']; rfl
      · have hx' : x = E.outLabel k := (Equiv.symm_apply_eq (joinFin t)).mp hx
        have h1 : ¬ (2 * t + k.1 < t) := by omega
        have h2 : ¬ (2 * t + k.1 < 2 * t) := by omega
        simp [clique3tMap, hx, invFin, h1, h2, ← hx']; rfl
    · refine Quotient.inductionOn q fun y ↦ ?_
      rcases y with u | v
      · change invFin (clique3tMap (.inr (.inl u))) =
          Quotient.mk ps (.inr (Quotient.mk ss (.inl u)))
        rcases hu : (joinFin t).symm u with i | j
        · have hu' : u = E.inLabel i := (Equiv.symm_apply_eq (joinFin t)).mp hu
          simp only [clique3tMap, hu, invFin, i.isLt, ↓reduceDIte]
          refine Quotient.sound (s := ps) (Relation.EqvGen.rel _ _ (Or.inl ⟨i, rfl, ?_⟩))
          rw [hu']; rfl
        · have hu' : u = E.outLabel j := (Equiv.symm_apply_eq (joinFin t)).mp hu
          have h1 : ¬ (t + j.1 < t) := by omega
          have h2 : t + j.1 < 2 * t := by omega
          simp [clique3tMap, hu, invFin, h1, h2, ← hu']; rfl
      · change invFin (clique3tMap (.inr (.inr v))) =
          Quotient.mk ps (.inr (Quotient.mk ss (.inr v)))
        rcases hv : (joinFin t).symm v with j | k
        · have hv' : v = E.inLabel j := (Equiv.symm_apply_eq (joinFin t)).mp hv
          have h1 : ¬ (t + j.1 < t) := by omega
          have h2 : t + j.1 < 2 * t := by omega
          simp only [clique3tMap, hv, invFin, h1, ↓reduceDIte, h2]
          congr 2
          refine Quotient.sound (s := ss) (Relation.EqvGen.rel _ _ ?_)
          refine ⟨⟨t + j.1 - t, by omega⟩, rfl, ?_⟩
          rw [hv']; congr 2; ext; simp
        · have hv' : v = E.outLabel k := (Equiv.symm_apply_eq (joinFin t)).mp hv
          have h1 : ¬ (2 * t + k.1 < t) := by omega
          have h2 : ¬ (2 * t + k.1 < 2 * t) := by omega
          simp only [clique3tMap, hv, invFin, h1, ↓reduceDIte, h2]
          refine Quotient.sound (s := ps) (Relation.EqvGen.rel _ _ (Or.inr ⟨k, ?_, ?_⟩))
          · congr 2; ext; simp
          · rw [hv']; rfl
  have hRight : ∀ n : Fin (3 * t), toFin (invFin n) = n := by
    intro n
    by_cases h1 : n.1 < t
    · have hinv : invFin n = Quotient.mk ps (.inl (E.inLabel ⟨n.1, h1⟩)) := by
        simp [invFin, h1]; rfl
      rw [hinv]
      change Quotient.lift fRaw hfRaw_inv (Quotient.mk ps (.inl (E.inLabel ⟨n.1, h1⟩))) = n
      rw [Quotient.lift_mk]; simp [fRaw, clique3tMap, E]
    · by_cases h2 : n.1 < 2 * t
      · have hinv : invFin n =
            Quotient.mk ps (.inr (Quotient.mk ss (.inl (E.outLabel ⟨n.1 - t, by omega⟩)))) := by
          simp [invFin, h1, h2]; rfl
        rw [hinv]
        change Quotient.lift fRaw hfRaw_inv
          (Quotient.mk ps (.inr (Quotient.mk ss (.inl (E.outLabel ⟨n.1 - t, by omega⟩))))) = n
        rw [Quotient.lift_mk]; dsimp only [fRaw]; rw [Quotient.lift_mk]
        exact Fin.ext (by simp [fSeries, clique3tMap, E]; omega)
      · have hinv : invFin n =
            Quotient.mk ps (.inl (E.outLabel ⟨n.1 - 2 * t, by omega⟩)) := by
          simp [invFin, h1, h2]; rfl
        rw [hinv]
        change Quotient.lift fRaw hfRaw_inv
          (Quotient.mk ps (.inl (E.outLabel ⟨n.1 - 2 * t, by omega⟩))) = n
        rw [Quotient.lift_mk]
        exact Fin.ext (by simp [fRaw, clique3tMap, E]; omega)
  let e : B.Vertex ≃ Fin (3 * t) := ⟨toFin, invFin, hLeft, hRight⟩
  have hSimple : B.IsSimple := by
    intro b hb
    rcases hb with ⟨a₁, a₂, ha₁, ha₂, hloop⟩
    have hadj_ne : toFin (Quotient.mk ps a₁) ≠ toFin (Quotient.mk ps a₂) := by
      rcases hloop with ⟨u₁, u₂, rfl, rfl, hu⟩ | ⟨v₁, v₂, rfl, rfl, ⟨b₁, b₂, hb₁, hb₂, hv⟩⟩
      · change clique3tMap (.inl u₁) ≠ clique3tMap (.inl u₂)
        have hne : u₁ ≠ u₂ := hu
        rcases h₁ : (joinFin t).symm u₁ with i₁ | k₁ <;>
          rcases h₂ : (joinFin t).symm u₂ with i₂ | k₂ <;>
          simp only [clique3tMap, h₁, h₂, ne_eq, Fin.ext_iff] <;>
          intro hval
        · apply hne; apply (joinFin t).symm.injective; rw [h₁, h₂]; congr 1; ext; exact hval
        · omega
        · omega
        · apply hne; apply (joinFin t).symm.injective; rw [h₁, h₂]; congr 1; ext; omega
      · subst hb₁; subst hb₂
        rcases hv with ⟨x₁, x₂, rfl, rfl, hx⟩ | ⟨y₁, y₂, rfl, rfl, hy⟩
        · change clique3tMap (.inr (.inl x₁)) ≠ clique3tMap (.inr (.inl x₂))
          have hne : x₁ ≠ x₂ := hx
          rcases h₁ : (joinFin t).symm x₁ with i₁ | j₁ <;>
            rcases h₂ : (joinFin t).symm x₂ with i₂ | j₂ <;>
            simp only [clique3tMap, h₁, h₂, ne_eq, Fin.ext_iff] <;>
            intro hval
          · apply hne; apply (joinFin t).symm.injective; rw [h₁, h₂]; congr 1; ext; exact hval
          · omega
          · omega
          · apply hne; apply (joinFin t).symm.injective; rw [h₁, h₂]; congr 1; ext; omega
        · change clique3tMap (.inr (.inr y₁)) ≠ clique3tMap (.inr (.inr y₂))
          have hne : y₁ ≠ y₂ := hy
          rcases h₁ : (joinFin t).symm y₁ with j₁ | k₁ <;>
            rcases h₂ : (joinFin t).symm y₂ with j₂ | k₂ <;>
            simp only [clique3tMap, h₁, h₂, ne_eq, Fin.ext_iff] <;>
            intro hval
          · apply hne; apply (joinFin t).symm.injective; rw [h₁, h₂]; congr 1; ext; omega
          · omega
          · omega
          · apply hne; apply (joinFin t).symm.injective; rw [h₁, h₂]; congr 1; ext; omega
    exact hadj_ne (by rw [ha₁, ha₂])
  have hInvLt (n : Fin (3 * t)) (hn : n.1 < t) :
      e.symm n = Quotient.mk ps (.inl (E.inLabel ⟨n.1, hn⟩)) := by
    simp [e, invFin, hn]; rfl
  have hInvLtSeries (n : Fin (3 * t)) (hn : n.1 < t) :
      e.symm n = Quotient.mk ps (.inr (Quotient.mk ss (.inl (E.inLabel ⟨n.1, hn⟩)))) := by
    rw [hInvLt n hn]
    exact Quotient.sound (s := ps) (Relation.EqvGen.rel _ _ (Or.inl ⟨⟨n.1, hn⟩, rfl, rfl⟩))
  have hInvMidL (n : Fin (3 * t)) (hn1 : ¬ n.1 < t) (hn2 : n.1 < 2 * t) :
      e.symm n =
        Quotient.mk ps (.inr (Quotient.mk ss (.inl (E.outLabel ⟨n.1 - t, by omega⟩)))) := by
    simp [e, invFin, hn1, hn2]; rfl
  have hInvMidR (n : Fin (3 * t)) (hn1 : ¬ n.1 < t) (hn2 : n.1 < 2 * t) :
      e.symm n = Quotient.mk ps (.inr (Quotient.mk ss (.inr (E.inLabel ⟨n.1 - t, by omega⟩)))) := by
    rw [hInvMidL n hn1 hn2]
    congr 2
    exact Quotient.sound (s := ss) (Relation.EqvGen.rel _ _ ⟨⟨n.1 - t, by omega⟩, rfl, rfl⟩)
  have hInvHiL (n : Fin (3 * t)) (hn1 : ¬ n.1 < t) (hn2 : ¬ n.1 < 2 * t) :
      e.symm n = Quotient.mk ps (.inl (E.outLabel ⟨n.1 - 2 * t, by omega⟩)) := by
    simp [e, invFin, hn1, hn2]; rfl
  have hInvHiR (n : Fin (3 * t)) (hn1 : ¬ n.1 < t) (hn2 : ¬ n.1 < 2 * t) :
      e.symm n =
        Quotient.mk ps (.inr (Quotient.mk ss (.inr (E.outLabel ⟨n.1 - 2 * t, by omega⟩)))) := by
    rw [hInvHiL n hn1 hn2]
    exact Quotient.sound (s := ps)
      (Relation.EqvGen.rel _ _ (Or.inr ⟨⟨n.1 - 2 * t, by omega⟩, rfl, rfl⟩))
  refine .inr ⟨B, hB_mem, hSimple, ⟨?_⟩⟩
  refine ⟨e.symm, ?_⟩
  intro n m
  refine ⟨fun hnm heq ↦ hnm.1 (congrArg e.symm heq),
    fun hnm ↦ ⟨e.symm.injective.ne hnm, ?_⟩⟩
  by_cases hn1 : n.1 < t <;> by_cases hm1 : m.1 < t
  · refine ⟨_, _, (hInvLt n hn1).symm, (hInvLt m hm1).symm, .inl ⟨_, _, rfl, rfl, ?_⟩⟩
    intro heq
    have hval := congrArg Fin.val (Sum.inl.inj ((joinFin t).injective heq))
    exact hnm (Fin.ext hval)
  · by_cases hm2 : m.1 < 2 * t
    · refine ⟨_, _, (hInvLtSeries n hn1).symm, (hInvMidL m hm1 hm2).symm,
        .inr ⟨_, _, rfl, rfl, ⟨_, _, rfl, rfl, .inl ⟨_, _, rfl, rfl, ?_⟩⟩⟩⟩
      intro h; cases (joinFin t).injective h
    · refine ⟨_, _, (hInvLt n hn1).symm, (hInvHiL m hm1 hm2).symm, .inl ⟨_, _, rfl, rfl, ?_⟩⟩
      intro h; cases (joinFin t).injective h
  · by_cases hn2 : n.1 < 2 * t
    · refine ⟨_, _, (hInvMidL n hn1 hn2).symm, (hInvLtSeries m hm1).symm,
        .inr ⟨_, _, rfl, rfl, ⟨_, _, rfl, rfl, .inl ⟨_, _, rfl, rfl, ?_⟩⟩⟩⟩
      intro h; cases (joinFin t).injective h
    · refine ⟨_, _, (hInvHiL n hn1 hn2).symm, (hInvLt m hm1).symm, .inl ⟨_, _, rfl, rfl, ?_⟩⟩
      intro h; cases (joinFin t).injective h
  · by_cases hn2 : n.1 < 2 * t <;> by_cases hm2 : m.1 < 2 * t
    · refine ⟨_, _, (hInvMidL n hn1 hn2).symm, (hInvMidL m hm1 hm2).symm,
        .inr ⟨_, _, rfl, rfl, ⟨_, _, rfl, rfl, .inl ⟨_, _, rfl, rfl, ?_⟩⟩⟩⟩
      intro h
      have hsub := congrArg Fin.val (Sum.inr.inj ((joinFin t).injective h))
      exact hnm (Fin.ext (by simp only at hsub; omega))
    · refine ⟨_, _, (hInvMidR n hn1 hn2).symm, (hInvHiR m hm1 hm2).symm,
        .inr ⟨_, _, rfl, rfl, ⟨_, _, rfl, rfl, .inr ⟨_, _, rfl, rfl, ?_⟩⟩⟩⟩
      intro h; cases (joinFin t).injective h
    · refine ⟨_, _, (hInvHiR n hn1 hn2).symm, (hInvMidR m hm1 hm2).symm,
        .inr ⟨_, _, rfl, rfl, ⟨_, _, rfl, rfl, .inr ⟨_, _, rfl, rfl, ?_⟩⟩⟩⟩
      intro h; cases (joinFin t).injective h
    · refine ⟨_, _, (hInvHiL n hn1 hn2).symm, (hInvHiL m hm1 hm2).symm,
        .inl ⟨_, _, rfl, rfl, ?_⟩⟩
      intro h
      have hsub := congrArg Fin.val (Sum.inr.inj ((joinFin t).injective h))
      exact hnm (Fin.ext (by simp only at hsub; omega))

end CliqueInLasserre

section SystemsAndMatrices

/-- Two tuples `(g₁,...,g_m) ∈ V^m` and `(h₁,...,h_m) ∈ W^m` have the same atomic relation type
between `G` and `H`. -/
@[expose] def SameRelType {V W : Type*} {m : ℕ} (G : SimpleGraph V) (H : SimpleGraph W)
    (g : Fin m → V) (h : Fin m → W) : Prop :=
  ∀ i j : Fin m, (g i = g j ↔ h i = h j) ∧ (G.Adj (g i) (g j) ↔ H.Adj (h i) (h j))

lemma sameRelType_def {V W : Type*} {m : ℕ} (G : SimpleGraph V) (H : SimpleGraph W)
    (g : Fin m → V) (h : Fin m → W) :
    SameRelType G H g h =
      (∀ i j : Fin m, (g i = g j ↔ h i = h j) ∧ (G.Adj (g i) (g j) ↔ H.Adj (h i) (h j))) :=
  rfl

@[simp, grind =]
lemma sameRelType_iff {V W : Type*} {m : ℕ} {G : SimpleGraph V} {H : SimpleGraph W}
    {g : Fin m → V} {h : Fin m → W} :
    SameRelType G H g h ↔
      ∀ i j : Fin m, (g i = g j ↔ h i = h j) ∧ (G.Adj (g i) (g j) ↔ H.Adj (h i) (h j)) :=
  Iff.rfl

lemma sameRelType_compl_iff {V W : Type*} {m : ℕ} (G : SimpleGraph V) (H : SimpleGraph W)
    (g : Fin m → V) (h : Fin m → W) :
    SameRelType Gᶜ Hᶜ g h ↔ SameRelType G H g h := by
  simp only [sameRelType_iff, SimpleGraph.compl_adj]
  constructor <;> intro hs i j <;> refine ⟨(hs i j).1, ?_⟩
  · by_cases hij : g i = g j
    · have hij' : h i = h j := (hs i j).1.mp hij
      simp [hij, hij']
    · have hij' : h i ≠ h j := fun hc ↦ hij ((hs i j).1.mpr hc)
      simpa [hij, hij'] using not_congr (hs i j).2
  · by_cases hij : g i = g j
    · have hij' : h i = h j := (hs i j).1.mp hij
      simp [hij, hij']
    · have hij' : h i ≠ h j := fun hc ↦ hij ((hs i j).1.mpr hc)
      simp [hij, hij', (hs i j).2]

/-- A finite set `I ⊆ V × W` is a partial isomorphism from `G` to `H` if equalities and adjacencies
of first projections match those of second projections. -/
@[expose] def IsPartialIso {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
    (I : Finset (V × W)) : Prop :=
  ∀ p ∈ I, ∀ q ∈ I, (p.1 = q.1 ↔ p.2 = q.2) ∧ (G.Adj p.1 q.1 ↔ H.Adj p.2 q.2)

lemma isPartialIso_def {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
    (I : Finset (V × W)) :
    IsPartialIso G H I =
      (∀ p ∈ I, ∀ q ∈ I, (p.1 = q.1 ↔ p.2 = q.2) ∧ (G.Adj p.1 q.1 ↔ H.Adj p.2 q.2)) := rfl

@[simp, grind =]
lemma isPartialIso_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {I : Finset (V × W)} :
    IsPartialIso G H I ↔
      ∀ p ∈ I, ∀ q ∈ I, (p.1 = q.1 ↔ p.2 = q.2) ∧ (G.Adj p.1 q.1 ↔ H.Adj p.2 q.2) := Iff.rfl

lemma isPartialIso_mono {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {I J : Finset (V × W)} (hIJ : I ⊆ J) (hJ : IsPartialIso G H J) :
    IsPartialIso G H I :=
  fun p hp q hq ↦ hJ p (hIJ hp) q (hIJ hq)

lemma isPartialIso_image_eq_iff_sameRelType {V W : Type*} [DecidableEq V] [DecidableEq W]
    {m : ℕ} (G : SimpleGraph V) (H : SimpleGraph W) (g : Fin m → V) (h : Fin m → W) :
    IsPartialIso G H (Finset.univ.image fun i : Fin m ↦ (g i, h i)) ↔ SameRelType G H g h := by
  simp only [isPartialIso_iff, Finset.mem_image, Finset.mem_univ, true_and,
    forall_exists_index, forall_apply_eq_imp_iff, sameRelType_iff]

/-- Solution to the level-`t` Lasserre relaxation of $\mathrm{ISO}(G, H)$. -/
structure LasserreSol (t : ℕ) {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] (G : SimpleGraph V) (H : SimpleGraph W) where
  /-- Assignment `y_I` on subsets `I` of size at most `2 * t`. -/
  val : Finset (V × W) → ℝ
  /-- Positive semidefiniteness of the moment matrix `(y_{I ∪ J})_{|I|, |J| ≤ t}`. -/
  psd : (Matrix.of fun I J : {I : Finset (V × W) // I.card ≤ t} ↦
    val (I.1 ∪ J.1)).PosSemidef
  /-- Marginal constraint summing over `h ∈ V(H)`. -/
  rowSum : ∀ I : Finset (V × W), I.card ≤ 2 * t - 2 → ∀ g : V,
    ∑ h : W, val (insert (g, h) I) = val I
  /-- Marginal constraint summing over `g ∈ V(G)`. -/
  colSum : ∀ I : Finset (V × W), I.card ≤ 2 * t - 2 → ∀ h : W,
    ∑ g : V, val (insert (g, h) I) = val I
  /-- Non-partial-isomorphisms vanish up to size `2 * t`. -/
  partialIso : ∀ I : Finset (V × W), I.card ≤ 2 * t → ¬ IsPartialIso G H I → val I = 0
  /-- Normalization at the empty set. -/
  empty_eq_one : val ∅ = 1

/-- Level-`t` Lasserre feasibility `G ≃_t^L H`. -/
@[expose] def LasserreEquiv (t : ℕ) {V W : Type*} [Finite V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype W := Fintype.ofFinite W
  let _ : DecidableEq V := Classical.decEq V
  let _ : DecidableEq W := Classical.decEq W
  Nonempty (LasserreSol t G H)

/-- Level-`t` Lasserre feasibility with non-negativity constraints `G ≃_t^{L^+} H`. -/
@[expose] def LasserrePlusEquiv (t : ℕ) {V W : Type*} [Finite V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype W := Fintype.ofFinite W
  let _ : DecidableEq V := Classical.decEq V
  let _ : DecidableEq W := Classical.decEq W
  ∃ y : LasserreSol t G H, ∀ I : Finset (V × W), I.card ≤ 2 * t → 0 ≤ y.val I

lemma lasserreEquiv_def (t : ℕ) {V W : Type*} [Finite V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    LasserreEquiv t G H =
      (let _ : Fintype V := Fintype.ofFinite V
       let _ : Fintype W := Fintype.ofFinite W
       let _ : DecidableEq V := Classical.decEq V
       let _ : DecidableEq W := Classical.decEq W
       Nonempty (LasserreSol t G H)) := rfl

lemma lasserrePlusEquiv_def (t : ℕ) {V W : Type*} [Finite V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    LasserrePlusEquiv t G H =
      (let _ : Fintype V := Fintype.ofFinite V
       let _ : Fintype W := Fintype.ofFinite W
       let _ : DecidableEq V := Classical.decEq V
       let _ : DecidableEq W := Classical.decEq W
       ∃ y : LasserreSol t G H, ∀ I : Finset (V × W), I.card ≤ 2 * t → 0 ≤ y.val I) := rfl

lemma LasserrePlusEquiv.toLasserre {t : ℕ} {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (h : LasserrePlusEquiv t G H) :
    LasserreEquiv t G H :=
  ⟨h.choose⟩

/-- Solution to the level-`t` Sherali--Adams relaxation of $\mathrm{ISO}(G, H)$. -/
structure SheraliAdamsSol (t : ℕ) {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] (G : SimpleGraph V) (H : SimpleGraph W) where
  /-- Variable assignment `x_I` on subsets `I` of size at most `t`. -/
  val : Finset (V × W) → ℝ
  /-- Non-negativity for sets of size at most `t`. -/
  nonneg : ∀ I : Finset (V × W), I.card ≤ t → 0 ≤ val I
  /-- Marginal constraint summing over `h ∈ V(H)` for `|I| ≤ t - 1`. -/
  rowSum : ∀ I : Finset (V × W), I.card ≤ t - 1 → ∀ g : V,
    ∑ h : W, val (insert (g, h) I) = val I
  /-- Marginal constraint summing over `g ∈ V(G)` for `|I| ≤ t - 1`. -/
  colSum : ∀ I : Finset (V × W), I.card ≤ t - 1 → ∀ h : W,
    ∑ g : V, val (insert (g, h) I) = val I
  /-- Non-partial-isomorphisms vanish up to size `t`. -/
  partialIso : ∀ I : Finset (V × W), I.card ≤ t → ¬ IsPartialIso G H I → val I = 0
  /-- Normalization at the empty set. -/
  empty_eq_one : val ∅ = 1

/-- Level-`t` Sherali--Adams feasibility `G ≃_t^{SA} H`. -/
@[expose] def SheraliAdamsEquiv (t : ℕ) {V W : Type*} [Finite V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype W := Fintype.ofFinite W
  let _ : DecidableEq V := Classical.decEq V
  let _ : DecidableEq W := Classical.decEq W
  Nonempty (SheraliAdamsSol t G H)

lemma sheraliAdamsEquiv_def (t : ℕ) {V W : Type*} [Finite V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    SheraliAdamsEquiv t G H =
      (let _ : Fintype V := Fintype.ofFinite V
       let _ : Fintype W := Fintype.ofFinite W
       let _ : DecidableEq V := Classical.decEq V
       let _ : DecidableEq W := Classical.decEq W
       Nonempty (SheraliAdamsSol t G H)) := rfl

/-- Restrict a level-`t` Lasserre solution (`t ≥ 1`) to a level-`t` Sherali--Adams solution. -/
@[expose]
def lasserreSol_to_sheraliAdamsSol {t : ℕ} (ht : 1 ≤ t) {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    (y : LasserreSol t G H) : SheraliAdamsSol t G H where
  val := y.val
  nonneg I hI := by
    have hdiag := y.psd.diag_nonneg (i := ⟨I, hI⟩)
    simpa using hdiag
  rowSum I hI := y.rowSum I (by omega)
  colSum I hI := y.colSum I (by omega)
  partialIso I hI := y.partialIso I (by omega)
  empty_eq_one := y.empty_eq_one

lemma LasserreEquiv.toSheraliAdams {t : ℕ} (ht : 1 ≤ t) {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (h : LasserreEquiv t G H) :
    SheraliAdamsEquiv t G H := by
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype W := Fintype.ofFinite W
  let _ : DecidableEq V := Classical.decEq V
  let _ : DecidableEq W := Classical.decEq W
  exact ⟨lasserreSol_to_sheraliAdamsSol ht h.some⟩

/-- The family $\mathcal{S}_+$ of complex Hermitian positive semidefinite matrices. -/
@[expose] def IsSPlus {ι : Type*} (M : Matrix ι ι ℂ) : Prop :=
  M.PosSemidef

lemma isSPlus_def {ι : Type*} (M : Matrix ι ι ℂ) :
    IsSPlus M = M.PosSemidef := rfl

@[simp, grind =]
lemma isSPlus_iff {ι : Type*} {M : Matrix ι ι ℂ} :
    IsSPlus M ↔ M.PosSemidef := Iff.rfl

/-- The family of real entrywise positive semidefinite matrices embedded in $\mathbb{C}$. -/
@[expose] def IsRealSPlus {ι : Type*} (M : Matrix ι ι ℂ) : Prop :=
  M.PosSemidef ∧ ∀ i j : ι, (M i j).im = 0

lemma isRealSPlus_def {ι : Type*} (M : Matrix ι ι ℂ) :
    IsRealSPlus M = (M.PosSemidef ∧ ∀ i j : ι, (M i j).im = 0) := rfl

@[simp, grind =]
lemma isRealSPlus_iff {ι : Type*} {M : Matrix ι ι ℂ} :
    IsRealSPlus M ↔ M.PosSemidef ∧ ∀ i j : ι, (M i j).im = 0 := Iff.rfl

/-- The family $\mathcal{DNN}$ of doubly non-negative matrices (positive semidefinite and
entrywise real non-negative). -/
@[expose] def IsDNN {ι : Type*} (M : Matrix ι ι ℂ) : Prop :=
  M.PosSemidef ∧ ∀ i j : ι, (M i j).im = 0 ∧ 0 ≤ (M i j).re

lemma isDNN_def {ι : Type*} (M : Matrix ι ι ℂ) :
    IsDNN M = (M.PosSemidef ∧ ∀ i j : ι, (M i j).im = 0 ∧ 0 ≤ (M i j).re) := rfl

@[simp, grind =]
lemma isDNN_iff {ι : Type*} {M : Matrix ι ι ℂ} :
    IsDNN M ↔ M.PosSemidef ∧ ∀ i j : ι, (M i j).im = 0 ∧ 0 ≤ (M i j).re := Iff.rfl

section KIsomorphism

universe u

/-- Matrix-indexed certificate for level-`t` $\mathcal{K}$-isomorphism (`def:K-isomorphic`). -/
structure KIsomorphismMatrix (K : ∀ {ι : Type u}, [Fintype ι] → Matrix ι ι ℂ → Prop)
    (t : ℕ) {V W : Type u} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) where
  /-- Matrix indexed by `(Fin t → V × W) × (Fin t → V × W)`. -/
  mat : Matrix (Fin t → V × W) (Fin t → V × W) ℂ
  /-- Membership of `mat` in the matrix family `K`. -/
  mem_K : K mat
  /-- Marginal invariance (`m1`): summing over coordinate `i` of `V` equals summing over `i` of
  `W`. -/
  marginal : ∀ (i : Fin (2 * t)) (g : Fin (2 * t) → V) (h : Fin (2 * t) → W),
    (∑ v : V, mat (splitLeft (fun k ↦ (Function.update g i v k, h k)))
        (splitRight (fun k ↦ (Function.update g i v k, h k)))) =
      (∑ w : W, mat (splitLeft (fun k ↦ (g k, Function.update h i w k)))
        (splitRight (fun k ↦ (g k, Function.update h i w k))))
  /-- Normalization (`m2`): summing over all `W^{2t}` gives `1`. -/
  sum_right_eq_one : ∀ g : Fin (2 * t) → V,
    (∑ h : Fin (2 * t) → W,
      mat (splitLeft (fun k ↦ (g k, h k))) (splitRight (fun k ↦ (g k, h k)))) = 1
  /-- Normalization (`m2`): summing over all `V^{2t}` gives `1`. -/
  sum_left_eq_one : ∀ h : Fin (2 * t) → W,
    (∑ g : Fin (2 * t) → V,
      mat (splitLeft (fun k ↦ (g k, h k))) (splitRight (fun k ↦ (g k, h k)))) = 1
  /-- Partial-isomorphism support condition (`m3`). -/
  support_rel : ∀ (g : Fin (2 * t) → V) (h : Fin (2 * t) → W),
    ¬ SameRelType G H g h →
      mat (splitLeft (fun k ↦ (g k, h k))) (splitRight (fun k ↦ (g k, h k))) = 0
  /-- $\mathfrak{S}_{2t}$-permutation symmetry (`m4`). -/
  perm_symm : ∀ (σ : Equiv.Perm (Fin (2 * t)))
      (g : Fin (2 * t) → V) (h : Fin (2 * t) → W),
    mat (splitLeft (fun k ↦ (g k, h k))) (splitRight (fun k ↦ (g k, h k))) =
      mat (splitLeft (fun k ↦ (g (σ k), h (σ k))))
        (splitRight (fun k ↦ (g (σ k), h (σ k))))

/-- Two finite graphs `G` and `H` are level-`t` $\mathcal{K}$-isomorphic
($G \cong_\mathcal{K}^t H$). -/
@[expose] def KIsomorphic (K : ∀ {ι : Type u}, [Fintype ι] → Matrix ι ι ℂ → Prop)
    (t : ℕ) {V W : Type u} [Finite V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype W := Fintype.ofFinite W
  Nonempty (KIsomorphismMatrix K t G H)

lemma kIsomorphic_def (K : ∀ {ι : Type u}, [Fintype ι] → Matrix ι ι ℂ → Prop)
    (t : ℕ) {V W : Type u} [Finite V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    KIsomorphic K t G H =
      (let _ : Fintype V := Fintype.ofFinite V
       let _ : Fintype W := Fintype.ofFinite W
       Nonempty (KIsomorphismMatrix K t G H)) := rfl

/-- Remark `rem:complements`: level-`t` $\mathcal{K}$-isomorphism is invariant under taking graph
complements. -/
theorem kIsomorphic_compl_iff (K : ∀ {ι : Type u}, [Fintype ι] → Matrix ι ι ℂ → Prop)
    (t : ℕ) {V W : Type u} [Finite V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    KIsomorphic K t Gᶜ Hᶜ ↔ KIsomorphic K t G H := by
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype W := Fintype.ofFinite W
  constructor <;> rintro ⟨M⟩ <;> refine ⟨⟨M.mat, M.mem_K, M.marginal, M.sum_right_eq_one,
    M.sum_left_eq_one, fun g h hrel ↦ M.support_rel g h ?_, M.perm_symm⟩⟩
  · exact (sameRelType_compl_iff G H g h).not.mpr hrel
  · exact (sameRelType_compl_iff G H g h).not.mp hrel

end KIsomorphism

end SystemsAndMatrices

end Papers.arxiv_2302_10538
