module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie, Penny Haxell, Ross J. Kang,
   Ronen Wdowinski, "A Precise Condition for Independent Transversals in Bipartite Covers",
   arXiv:2308.14778, https://arxiv.org/abs/2308.14778, DOI: https://doi.org/10.1137/23m1600384.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.CoverGraph
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Maps

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.FinCases

/-!
# Concrete Sharpness Witnesses for Bipartite-Cover Independent Transversals

Formalization of the two concrete TikZ counterexamples from Cambie, Haxell, Kang, and Wdowinski,
*A Precise Condition for Independent Transversals in Bipartite Covers* (`arXiv:2308.14778`),
under standard Lean axioms:

- **Figure 1 (`fig:constr5:3`)**: `fig1Graph` on `Fig1Vert` (`55` vertices across `10`
  complete-bipartite components, alternating `K_{3,2}` and `K_{3,3}`), with `6` `A`-classes and
  `5` `B`-classes all of size `5`, maximum degree `3`, and no independent transversal
  (`fig1Graph_not_hasIndepTransversal`).
- **Figure 2 (`fig:constr_(5,6,3,3`)**: `fig2Graph` on `Fig2Vert` (`60` vertices across `10`
  disjoint copies of `K_{3,3}`), `3`-regular (`fig2Graph_isRegularOfDegree`), with `6` `A`-classes
  of size `5`, `5` `B`-classes of size `6`, and no independent transversal
  (`fig2Graph_not_hasIndepTransversal`).
- **Subgraph relationship**: `fig1ToFig2` and `fig1_subgraph_fig2` show `fig1Graph` embeds as an
  induced subgraph of `fig2Graph` preserving the bipartition and all partition classes.

## Source correspondence

Corresponds to `bihaxell.tex`:
- `fig:constr5:3`: `fig1Graph`, `fig1Part`, `fig1Graph_isBipartiteCoverGraph`,
  `fig1Graph_not_hasIndepTransversal`, `fig1_witness`.
- `fig:constr_(5,6,3,3`: `fig2Graph`, `fig2Part`, `fig2Graph_isBipartiteCoverGraph`,
  `fig2Graph_isRegularOfDegree`, `fig2Graph_not_hasIndepTransversal`, `fig2_witness`,
  `fig1ToFig2`, `fig1_subgraph_fig2`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2308_14778

open SimpleGraph

section CommonPartition

/-- Top partition-class index in `Fin 6` for vertex `(c, i)` (`c : Fin 10`, `i : Fin 3`):
class `0` (orange) takes `c = 0` plus one vertex each from `c = 2, 4`; classes `1..4` (grey) take
overlapping pairs of components; class `5` (blue) takes one vertex each from `c = 5, 7` plus
`c = 9`. -/
def topClass (c : Fin 10) (i : Fin 3) : Fin 6 :=
  match c.1 with
  | 0 => 0
  | 1 => 1
  | 2 => if i.1 < 2 then 1 else 0
  | 3 => 2
  | 4 => if i.1 < 2 then 2 else 0
  | 5 => if i.1 = 0 then 5 else 3
  | 6 => 3
  | 7 => if i.1 = 0 then 5 else 4
  | 8 => 4
  | _ => 5

/-- Bottom partition-class index in `Fin 5` for component `c : Fin 10`, pairing components `2 * m`
and `2 * m + 1` into class `m`. -/
def botClass (c : Fin 10) : Fin 5 := ⟨c.1 / 2, by omega⟩

private lemma botClass_eq_iff (c : Fin 10) (m : Fin 5) :
    botClass c = m ↔ c.1 = 2 * m.1 ∨ c.1 = 2 * m.1 + 1 := by
  rw [Fin.ext_iff]; dsimp [botClass]; omega

private lemma topClass_mem_components (c : Fin 10) (i : Fin 3) :
    (topClass c i = 0 → c = 0 ∨ c = 2 ∨ c = 4) ∧
    (topClass c i = 1 → c = 1 ∨ c = 2) ∧ (topClass c i = 2 → c = 3 ∨ c = 4) ∧
    (topClass c i = 3 → c = 5 ∨ c = 6) ∧ (topClass c i = 4 → c = 7 ∨ c = 8) ∧
    (topClass c i = 5 → c = 5 ∨ c = 7 ∨ c = 9) := by
  fin_cases c <;> fin_cases i <;> decide

private lemma card_filter_topClass (a : Fin 6) :
    (Finset.univ.filter fun p : Fin 10 × Fin 3 ↦ topClass p.1 p.2 = a).card = 5 := by
  fin_cases a <;> decide

private lemma ncard_topClass_preimage (a : Fin 6) :
    ({p : Fin 10 × Fin 3 | topClass p.1 p.2 = a} : Set (Fin 10 × Fin 3)).ncard = 5 := by
  rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
  convert card_filter_topClass a using 2
  ext p; simp

private lemma exists_topClass_eq (a : Fin 6) : ∃ p : Fin 10 × Fin 3, topClass p.1 p.2 = a := by
  obtain ⟨p, hp⟩ := Finset.card_pos.mp (by rw [card_filter_topClass a]; omega)
  exact ⟨p, (Finset.mem_filter.mp hp).2⟩

private lemma isPartitionMap_of_partOf {W ι : Type*} (partOf : W → ι)
    (hne : ∀ i : ι, ∃ w : W, partOf w = i) :
    IsPartitionMap (fun i : ι ↦ {w : W | partOf w = i}) := by
  rw [isPartitionMap_iff]
  refine ⟨fun i j hij ↦ Set.disjoint_left.mpr fun w hwi hwj ↦ hij (hwi.symm.trans hwj),
    hne, ?_⟩
  ext w; simp

private lemma isBipartiteCoverGraph_of_partOf {W ι₁ ι₂ : Type*}
    (H : SimpleGraph W) (isTop : W → Bool) (partOf : W → ι₁ ⊕ ι₂)
    (hbipH : ∀ ⦃u v : W⦄, H.Adj u v → isTop u ≠ isTop v)
    (halignA : ∀ w i, partOf w = .inl i → isTop w = true)
    (halignB : ∀ w j, partOf w = .inr j → isTop w = false)
    (hne : ∀ p : ι₁ ⊕ ι₂, ∃ w : W, partOf w = p) :
    let L : ι₁ ⊕ ι₂ → Set W := fun p ↦ {w | partOf w = p}
    H.IsBipartiteCoverGraph (minCoveredGraph H L)
      (Set.range Sum.inl) (Set.range Sum.inr) {w | isTop w = true} {w | isTop w = false} L := by
  intro L
  let A_H : Set W := {w | isTop w = true}
  let B_H : Set W := {w | isTop w = false}
  have hpart : IsPartitionMap L := isPartitionMap_of_partOf partOf hne
  have hbip : H.IsBipartiteWith A_H B_H := by
    refine ⟨Set.disjoint_left.mpr fun w hwA hwB ↦ ?_, fun u v hadj ↦ ?_⟩
    · simp_all [A_H, B_H]
    · have hne_top := hbipH hadj
      cases hu : isTop u <;> cases hv : isTop v <;> simp_all [A_H, B_H]
  have hunivH : A_H ∪ B_H = Set.univ := by
    ext w; cases hw : isTop w <;> simp [A_H, B_H, hw]
  have hcov : H.IsCoverGraph (minCoveredGraph H L) L := by
    rw [isCoverGraph_iff]
    refine ⟨hpart, fun u v huv x hx y hy hadj ↦ huv ?_⟩
    refine minCoveredGraph_adj.mpr ⟨fun heq ↦ ?_, x, hx, y, hy, hadj⟩
    subst heq; have hne_top := hbipH hadj
    rcases u with i | j
    · exact hne_top ((halignA x i hx).trans (halignA y i hy).symm)
    · exact hne_top ((halignB x j hx).trans (halignB y j hy).symm)
  rw [isBipartiteCoverGraph_iff]
  refine ⟨hcov, ?_, ?_, hbip, hunivH,
    (by rintro _ ⟨i, rfl⟩ w hw; exact halignA w i hw),
    (by rintro _ ⟨j, rfl⟩ w hw; exact halignB w j hw)⟩
  · refine ⟨Set.disjoint_left.mpr fun _ ⟨_, h1⟩ ⟨_, h2⟩ ↦ Sum.inl_ne_inr (h1.trans h2.symm),
      fun u v huv ↦ ?_⟩
    obtain ⟨_, x, hx, y, hy, hadj⟩ := minCoveredGraph_adj.mp huv
    rcases u with i | j <;> rcases v with i' | j'
    · exfalso; rcases hbip.mem_of_adj hadj with ⟨_, hyB⟩ | ⟨hxB, _⟩
      · exact Bool.noConfusion ((halignA y i' hy).symm.trans hyB)
      · exact Bool.noConfusion ((halignA x i hx).symm.trans hxB)
    · exact Or.inl ⟨⟨i, rfl⟩, ⟨j', rfl⟩⟩
    · exact Or.inr ⟨⟨j, rfl⟩, ⟨i', rfl⟩⟩
    · exfalso; rcases hbip.mem_of_adj hadj with ⟨hxA, _⟩ | ⟨_, hyA⟩
      · exact Bool.noConfusion ((halignB x j hx).symm.trans hxA)
      · exact Bool.noConfusion ((halignB y j' hy).symm.trans hyA)
  · ext (i | j) <;> simp

private lemma not_hasIndepTransversal_of_components {W : Type*}
    (H : SimpleGraph W) (comp : W → Fin 10) (isTop : W → Bool) (partOf : W → Fin 6 ⊕ Fin 5)
    (hadj : ∀ ⦃u v : W⦄, comp u = comp v → isTop u ≠ isTop v → H.Adj u v)
    (htop : ∀ ⦃w : W⦄ ⦃k : Fin 6⦄, partOf w = .inl k → isTop w = true ∧
      (k = 0 → comp w = 0 ∨ comp w = 2 ∨ comp w = 4) ∧
      (k = 1 → comp w = 1 ∨ comp w = 2) ∧ (k = 2 → comp w = 3 ∨ comp w = 4) ∧
      (k = 3 → comp w = 5 ∨ comp w = 6) ∧ (k = 4 → comp w = 7 ∨ comp w = 8) ∧
      (k = 5 → comp w = 5 ∨ comp w = 7 ∨ comp w = 9))
    (hbot : ∀ ⦃w : W⦄ ⦃m : Fin 5⦄, partOf w = .inr m →
      isTop w = false ∧ botClass (comp w) = m) :
    ¬ H.HasIndepTransversal (fun p : Fin 6 ⊕ Fin 5 ↦ {w : W | partOf w = p}) := by
  have hdisj : Pairwise fun p q : Fin 6 ⊕ Fin 5 ↦
      Disjoint {w : W | partOf w = p} {w : W | partOf w = q} :=
    fun _ _ hpq ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hpq (h1.symm.trans h2)
  rw [hasIndepTransversal_iff_exists_choice hdisj]
  rintro ⟨f, hfmem, hfindep⟩
  let a : Fin 6 → Fin 10 := fun k ↦ comp (f (.inl k))
  let b : Fin 5 → Fin 10 := fun m ↦ comp (f (.inr m))
  have hne : ∀ (k : Fin 6) (m : Fin 5), (a k).1 ≠ (b m).1 := fun k m hkm ↦
    hfindep (hadj (Fin.ext hkm) (by
      rw [(htop (hfmem (.inl k))).1, (hbot (hfmem (.inr m))).1]; decide))
  have hb_val : ∀ m : Fin 5, (b m).1 = 2 * m.1 ∨ (b m).1 = 2 * m.1 + 1 := fun m ↦
    (botClass_eq_iff (b m) m).mp (hbot (hfmem (.inr m))).2
  have ha0 := (htop (hfmem (.inl 0))).2.1 rfl
  have ha1 := (htop (hfmem (.inl 1))).2.2.1 rfl
  have ha2 := (htop (hfmem (.inl 2))).2.2.2.1 rfl
  have ha3 := (htop (hfmem (.inl 3))).2.2.2.2.1 rfl
  have ha4 := (htop (hfmem (.inl 4))).2.2.2.2.2.1 rfl
  have ha5 := (htop (hfmem (.inl 5))).2.2.2.2.2.2 rfl
  rcases hb_val 2 with hb2 | hb2
  · have ha2_3 : a 2 = 3 := ha2.resolve_right fun h ↦ hne 2 2 (by simp [a, h, hb2])
    have hb1_2 : (b 1).1 = 2 := (hb_val 1).resolve_right fun h ↦ hne 2 1 (by simp [a, ha2_3, h])
    have ha1_1 : a 1 = 1 := ha1.resolve_right fun h ↦ hne 1 1 (by simp [a, h, hb1_2])
    have hb0_0 : (b 0).1 = 0 := (hb_val 0).resolve_right fun h ↦ hne 1 0 (by simp [a, ha1_1, h])
    rcases ha0 with h | h | h
    · exact hne 0 0 (by simp [a, h, hb0_0])
    · exact hne 0 1 (by simp [a, h, hb1_2])
    · exact hne 0 2 (by simp [a, h, hb2])
  · have ha3_6 : a 3 = 6 := ha3.resolve_left fun h ↦ hne 3 2 (by simp [a, h, hb2])
    have hb3_7 : (b 3).1 = 7 := (hb_val 3).resolve_left fun h ↦ hne 3 3 (by simp [a, ha3_6, h])
    have ha4_8 : a 4 = 8 := ha4.resolve_left fun h ↦ hne 4 3 (by simp [a, h, hb3_7])
    have hb4_9 : (b 4).1 = 9 := (hb_val 4).resolve_left fun h ↦ hne 4 4 (by simp [a, ha4_8, h])
    rcases ha5 with h | h | h
    · exact hne 5 2 (by simp [a, h, hb2])
    · exact hne 5 3 (by simp [a, h, hb3_7])
    · exact hne 5 4 (by simp [a, h, hb4_9])

end CommonPartition

section Figure1

/-- Bottom-side index type in component `c : Fin 10` of Figure 1: `Fin 2` for even components
(`K_{3,2}`) and `Fin 3` for odd components (`K_{3,3}`). -/
abbrev Fig1Bot (c : Fin 10) : Type := Fin (if c.1 % 2 = 0 then 2 else 3)

/-- Vertex type of Figure 1 (`fig:constr5:3`): `10` bipartite components, each with `3` top
vertices and `2` (for even `c`) or `3` (for odd `c`) bottom vertices (`55` vertices total). -/
abbrev Fig1Vert : Type := (c : Fin 10) × (Fin 3 ⊕ Fig1Bot c)

/-- Total vertex count of Figure 1: `30 + 25 = 55`. -/
theorem fig1Vert_card : Fintype.card Fig1Vert = 55 := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_sum, Fintype.card_fin]
  decide

/-- Indicator of whether a Figure 1 vertex lies in the top side (`A`) of the bipartition. -/
def fig1IsTop : Fig1Vert → Bool
  | ⟨_, .inl _⟩ => true
  | ⟨_, .inr _⟩ => false

/-- Definitional expansion of `fig1IsTop`. -/
lemma fig1IsTop_def :
    fig1IsTop = fun v : Fig1Vert ↦ match v.2 with | .inl _ => true | .inr _ => false := by
  funext ⟨c, s⟩; cases s <;> rfl

/-- Top vertices of Figure 1 have `fig1IsTop = true`. -/
@[simp, grind =] theorem fig1IsTop_inl (c : Fin 10) (i : Fin 3) :
    fig1IsTop ⟨c, .inl i⟩ = true := by
  unfold fig1IsTop; rfl

/-- Bottom vertices of Figure 1 have `fig1IsTop = false`. -/
@[simp, grind =] theorem fig1IsTop_inr (c : Fin 10) (j : Fig1Bot c) :
    fig1IsTop ⟨c, .inr j⟩ = false := by
  unfold fig1IsTop; rfl

/-- Graph of Figure 1 (`fig:constr5:3`): disjoint union of `5` copies of `K_{3,2}` (at even
`c : Fin 10`) and `5` copies of `K_{3,3}` (at odd `c : Fin 10`). -/
def fig1Graph : SimpleGraph Fig1Vert :=
  SimpleGraph.mk (fun u v ↦ u.1 = v.1 ∧ fig1IsTop u ≠ fig1IsTop v)
    ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩ ⟨fun _ h ↦ h.2 rfl⟩

/-- Definitional expansion of `fig1Graph`. -/
lemma fig1Graph_def :
    fig1Graph = SimpleGraph.mk (fun u v ↦ u.1 = v.1 ∧ fig1IsTop u ≠ fig1IsTop v)
      ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩ ⟨fun _ h ↦ h.2 rfl⟩ := by
  unfold fig1Graph; rfl

/-- Adjacency characterization for `fig1Graph`. -/
@[simp, grind =] theorem fig1Graph_adj {u v : Fig1Vert} :
    fig1Graph.Adj u v ↔ u.1 = v.1 ∧ fig1IsTop u ≠ fig1IsTop v := by
  unfold fig1Graph; rfl

/-- Decidable adjacency instance for `fig1Graph`. -/
instance instDecidableRelAdjFig1Graph : DecidableRel fig1Graph.Adj :=
  fun u v ↦ decidable_of_iff (u.1 = v.1 ∧ fig1IsTop u ≠ fig1IsTop v) fig1Graph_adj.symm

/-- Top bipartition side `A` of Figure 1 (`30` vertices). -/
def fig1A : Set Fig1Vert := {v | fig1IsTop v = true}

/-- Bottom bipartition side `B` of Figure 1 (`25` vertices). -/
def fig1B : Set Fig1Vert := {v | fig1IsTop v = false}

/-- Definitional expansion of `fig1A`. -/
lemma fig1A_def : fig1A = {v | fig1IsTop v = true} := by unfold fig1A; rfl

/-- Definitional expansion of `fig1B`. -/
lemma fig1B_def : fig1B = {v | fig1IsTop v = false} := by unfold fig1B; rfl

/-- Membership characterization for `fig1A`. -/
@[simp, grind =] theorem mem_fig1A {v : Fig1Vert} : v ∈ fig1A ↔ fig1IsTop v = true := by
  unfold fig1A; rfl

/-- Membership characterization for `fig1B`. -/
@[simp, grind =] theorem mem_fig1B {v : Fig1Vert} : v ∈ fig1B ↔ fig1IsTop v = false := by
  unfold fig1B; rfl

/-- Partition-class index of each Figure 1 vertex in `Fin 6 ⊕ Fin 5`. -/
def fig1PartOf : Fig1Vert → Fin 6 ⊕ Fin 5
  | ⟨c, .inl i⟩ => .inl (topClass c i)
  | ⟨c, .inr _⟩ => .inr (botClass c)

/-- Partition-class index of a top vertex in Figure 1. -/
@[simp, grind =] theorem fig1PartOf_inl (c : Fin 10) (i : Fin 3) :
    fig1PartOf ⟨c, .inl i⟩ = .inl (topClass c i) := by
  unfold fig1PartOf; rfl

/-- Partition-class index of a bottom vertex in Figure 1. -/
@[simp, grind =] theorem fig1PartOf_inr (c : Fin 10) (j : Fig1Bot c) :
    fig1PartOf ⟨c, .inr j⟩ = .inr (botClass c) := by
  unfold fig1PartOf; rfl

/-- Partition map `Fin 6 ⊕ Fin 5 → Set Fig1Vert` of Figure 1 into `6` `A`-classes and `5`
`B`-classes. -/
def fig1Part (p : Fin 6 ⊕ Fin 5) : Set Fig1Vert := {v | fig1PartOf v = p}

/-- Definitional expansion of `fig1Part`. -/
lemma fig1Part_def (p : Fin 6 ⊕ Fin 5) : fig1Part p = {v | fig1PartOf v = p} := by
  unfold fig1Part; rfl

/-- Membership characterization for `fig1Part`. -/
@[simp, grind =] theorem mem_fig1Part {p : Fin 6 ⊕ Fin 5} {v : Fig1Vert} :
    v ∈ fig1Part p ↔ fig1PartOf v = p := by
  unfold fig1Part; rfl

private lemma fig1_exists_mem (p : Fin 6 ⊕ Fin 5) : ∃ v : Fig1Vert, fig1PartOf v = p := by
  rcases p with a | m
  · obtain ⟨⟨c, i⟩, hci⟩ := exists_topClass_eq a
    exact ⟨⟨c, .inl i⟩, by simp [hci]⟩
  · exact ⟨⟨⟨2 * m.1, by omega⟩, .inr ⟨0, by simp [Nat.mul_mod_right]⟩⟩, by simp [botClass]⟩

/-- Figure 1's partition map is a valid partition of `Fig1Vert`. -/
theorem fig1Part_isPartitionMap : IsPartitionMap fig1Part :=
  isPartitionMap_of_partOf fig1PartOf fig1_exists_mem

/-- Figure 1 is a bipartite-cover graph over its minimal covered graph. -/
theorem fig1Graph_isBipartiteCoverGraph :
    fig1Graph.IsBipartiteCoverGraph (minCoveredGraph fig1Graph fig1Part)
      (Set.range Sum.inl) (Set.range Sum.inr) fig1A fig1B fig1Part := by
  refine isBipartiteCoverGraph_of_partOf fig1Graph fig1IsTop fig1PartOf
    (fun _ _ hadj ↦ (fig1Graph_adj.mp hadj).2) ?_ ?_ fig1_exists_mem
  · rintro ⟨c, i | j⟩ k hk <;> simp at hk ⊢
  · rintro ⟨c, i | j⟩ m hm <;> simp at hm ⊢

/-- Figure 1 is bipartite with sides `fig1A` and `fig1B` covering all vertices. -/
theorem fig1Graph_isBipartiteWith :
    fig1Graph.IsBipartiteWith fig1A fig1B ∧ fig1A ∪ fig1B = Set.univ :=
  ⟨(isBipartiteCoverGraph_iff.mp fig1Graph_isBipartiteCoverGraph).2.2.2.1,
    (isBipartiteCoverGraph_iff.mp fig1Graph_isBipartiteCoverGraph).2.2.2.2.1⟩

private def fig1BotWitness (m : Fin 5) : Fin 2 ⊕ Fin 3 → Fig1Vert
  | .inl j => ⟨⟨2 * m.1, by omega⟩,
      .inr ⟨j.1, by have hj := j.isLt; split_ifs with h <;> dsimp at h <;> omega⟩⟩
  | .inr j => ⟨⟨2 * m.1 + 1, by omega⟩,
      .inr ⟨j.1, by have hj := j.isLt; split_ifs with h <;> dsimp at h <;> omega⟩⟩

private lemma fig1BotWitness_injective (m : Fin 5) :
    Function.Injective (fig1BotWitness m) := by
  rintro (j₁ | j₁) (j₂ | j₂) h
  · exact congrArg Sum.inl (Fin.ext (by simpa [fig1BotWitness, Fin.ext_iff] using h))
  · have hc : 2 * m.1 = 2 * m.1 + 1 := by
      have := congrArg Sigma.fst h; simp [fig1BotWitness, Fin.ext_iff] at this
    omega
  · have hc : 2 * m.1 + 1 = 2 * m.1 := by
      have := congrArg Sigma.fst h; simp [fig1BotWitness, Fin.ext_iff] at this
    omega
  · exact congrArg Sum.inr (Fin.ext (by simpa [fig1BotWitness, Fin.ext_iff] using h))

private lemma range_fig1BotWitness (m : Fin 5) :
    Set.range (fig1BotWitness m) = fig1Part (.inr m) := by
  ext ⟨c, i | j⟩
  · constructor
    · rintro ⟨j₀ | j₀, hj₀⟩
      · have hc : (⟨2 * m.1, by omega⟩ : Fin 10) = c := congrArg Sigma.fst hj₀
        subst hc; cases hj₀
      · have hc : (⟨2 * m.1 + 1, by omega⟩ : Fin 10) = c := congrArg Sigma.fst hj₀
        subst hc; cases hj₀
    · simp
  · constructor
    · rintro ⟨j₀ | j₀, hj₀⟩
      · have hc : c.1 = 2 * m.1 := by
          have := congrArg Sigma.fst hj₀
          simpa [fig1BotWitness, Fin.ext_iff] using this.symm
        simp [botClass, hc]
      · have hc : c.1 = 2 * m.1 + 1 := by
          have := congrArg Sigma.fst hj₀
          simpa [fig1BotWitness, Fin.ext_iff] using this.symm
        simp [botClass, Fin.ext_iff, hc]; omega
    · intro hm
      simp only [mem_fig1Part, fig1PartOf_inr, Sum.inr.injEq] at hm
      rcases (botClass_eq_iff c m).mp hm with hc | hc
      · have hj : j.1 < 2 := by
          have hlt := j.isLt; have hev : c.1 % 2 = 0 := by omega
          simpa [hev] using hlt
        have hce : (⟨2 * m.1, by omega⟩ : Fin 10) = c := Fin.ext hc.symm
        exact ⟨.inl ⟨j.1, hj⟩, Sigma.ext hce (by cases c; cases hce; rfl)⟩
      · have hj : j.1 < 3 := by
          have hlt := j.isLt; have hod : c.1 % 2 ≠ 0 := by omega
          simpa [hod] using hlt
        have hce : (⟨2 * m.1 + 1, by omega⟩ : Fin 10) = c := Fin.ext hc.symm
        exact ⟨.inr ⟨j.1, hj⟩, Sigma.ext hce (by cases c; cases hce; rfl)⟩

/-- Every partition class of Figure 1 has cardinality `5`. -/
theorem fig1Part_ncard (p : Fin 6 ⊕ Fin 5) : (fig1Part p).ncard = 5 := by
  rcases p with a | m
  · let f : Fin 10 × Fin 3 → Fig1Vert := fun q ↦ ⟨q.1, .inl q.2⟩
    have hf : Function.Injective f := fun ⟨c₁, i₁⟩ ⟨c₂, i₂⟩ h ↦ by
      have h1 : c₁ = c₂ := congrArg Sigma.fst h; subst h1
      exact Prod.ext rfl (by simpa [f] using h)
    have himg : fig1Part (.inl a) = f '' {q : Fin 10 × Fin 3 | topClass q.1 q.2 = a} := by
      ext ⟨c, i | j⟩ <;> simp [f]
    rw [himg, Set.ncard_image_of_injective _ hf, ncard_topClass_preimage]
  · rw [← range_fig1BotWitness m, Set.ncard_range_of_injective (fig1BotWitness_injective m),
      Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]

/-- Exact vertex degrees in Figure 1: `2` for top vertices of even components, and `3` for all
other vertices. -/
theorem fig1Graph_degree_eq (v : Fig1Vert) :
    fig1Graph.degree v =
      if fig1IsTop v then (if v.1.1 % 2 = 0 then 2 else 3) else 3 := by
  rcases v with ⟨c, i | j⟩
  · have hnf : fig1Graph.neighborFinset ⟨c, .inl i⟩ =
        Finset.univ.image fun j : Fig1Bot c ↦ ⟨c, .inr j⟩ := by
      ext ⟨c', i' | j'⟩
      · simp only [mem_neighborFinset, fig1Graph_adj, fig1IsTop_inl, ne_eq, not_true_eq_false,
          and_false, Finset.mem_image, Finset.mem_univ, true_and, false_iff, not_exists]
        intro j₀ hj₀; have hc : c = c' := congrArg Sigma.fst hj₀; subst hc; cases hj₀
      · simp only [mem_neighborFinset, fig1Graph_adj, fig1IsTop_inl, fig1IsTop_inr, ne_eq,
          Bool.true_eq_false, not_false_eq_true, and_true, Finset.mem_image, Finset.mem_univ,
          true_and]
        exact ⟨fun hc ↦ by subst hc; exact ⟨j', rfl⟩, fun ⟨j₀, hj₀⟩ ↦ congrArg Sigma.fst hj₀⟩
    rw [← card_neighborFinset_eq_degree, hnf,
      Finset.card_image_of_injective _ (fun _ _ h ↦ by simpa using h),
      Finset.card_univ, Fintype.card_fin]
    simp
  · have hnf : fig1Graph.neighborFinset ⟨c, .inr j⟩ =
        Finset.univ.image fun i : Fin 3 ↦ ⟨c, .inl i⟩ := by
      ext ⟨c', i' | j'⟩
      · simp only [mem_neighborFinset, fig1Graph_adj, fig1IsTop_inr, fig1IsTop_inl, ne_eq,
          Bool.false_eq_true, not_false_eq_true, and_true, Finset.mem_image, Finset.mem_univ,
          true_and]
        exact ⟨fun hc ↦ by subst hc; exact ⟨i', rfl⟩, fun ⟨i₀, hi₀⟩ ↦ congrArg Sigma.fst hi₀⟩
      · simp only [mem_neighborFinset, fig1Graph_adj, fig1IsTop_inr, ne_eq, not_true_eq_false,
          and_false, Finset.mem_image, Finset.mem_univ, true_and, false_iff, not_exists]
        intro i₀ hi₀; have hc : c = c' := congrArg Sigma.fst hi₀; subst hc; cases hi₀
    rw [← card_neighborFinset_eq_degree, hnf,
      Finset.card_image_of_injective _ (fun _ _ h ↦ by simpa using h),
      Finset.card_univ, Fintype.card_fin]
    simp

/-- Maximum degree of Figure 1 is `3`. -/
theorem fig1Graph_maxDegree : fig1Graph.maxDegree = 3 := by
  refine le_antisymm (fig1Graph.maxDegree_le_of_forall_degree_le 3 fun v ↦ ?_) ?_
  · rw [fig1Graph_degree_eq v]; split_ifs <;> omega
  · let v₀ : Fig1Vert := ⟨0, .inr ⟨0, by decide⟩⟩
    calc 3 = fig1Graph.degree v₀ := (fig1Graph_degree_eq v₀).symm
      _ ≤ fig1Graph.maxDegree := fig1Graph.degree_le_maxDegree v₀

/-- Figure 1 admits no independent transversal. -/
theorem fig1Graph_not_hasIndepTransversal : ¬ fig1Graph.HasIndepTransversal fig1Part := by
  simpa [fig1Part] using not_hasIndepTransversal_of_components fig1Graph Sigma.fst fig1IsTop
    fig1PartOf (fun _ _ hcomp htop ↦ fig1Graph_adj.mpr ⟨hcomp, htop⟩)
    (by
      rintro ⟨c, i | j⟩ k hk
      · simp only [fig1PartOf_inl, Sum.inl.injEq] at hk; subst hk
        exact ⟨rfl, topClass_mem_components c i⟩
      · simp at hk)
    (by
      rintro ⟨c, i | j⟩ m hm
      · simp at hm
      · simp only [fig1PartOf_inr, Sum.inr.injEq] at hm; exact ⟨rfl, hm⟩)

/-- Bundled verification of Figure 1 (`fig:constr5:3`): a bipartite-cover graph of maximum degree
`3` with all `11` partition classes (`6` `A`-classes, `5` `B`-classes) of size `5`, `55` vertices,
and no independent transversal. -/
theorem fig1_witness :
    fig1Graph.IsBipartiteCoverGraph (minCoveredGraph fig1Graph fig1Part)
      (Set.range Sum.inl) (Set.range Sum.inr) fig1A fig1B fig1Part ∧
    Fintype.card Fig1Vert = 55 ∧ fig1Graph.maxDegree = 3 ∧
    (∀ p : Fin 6 ⊕ Fin 5, (fig1Part p).ncard = 5) ∧
    ¬ fig1Graph.HasIndepTransversal fig1Part :=
  ⟨fig1Graph_isBipartiteCoverGraph, fig1Vert_card, fig1Graph_maxDegree,
    fig1Part_ncard, fig1Graph_not_hasIndepTransversal⟩

end Figure1

section Figure2

/-- Vertex type of Figure 2 (`fig:constr_(5,6,3,3)`): `10` disjoint copies of `K_{3,3}` (`60`
vertices total). -/
abbrev Fig2Vert : Type := Fin 10 × (Fin 3 ⊕ Fin 3)

/-- Total vertex count of Figure 2: `10 * (3 + 3) = 60`. -/
theorem fig2Vert_card : Fintype.card Fig2Vert = 60 := by simp

/-- Indicator of whether a Figure 2 vertex lies in the top side (`A`) of the bipartition. -/
def fig2IsTop : Fig2Vert → Bool
  | (_, .inl _) => true
  | (_, .inr _) => false

/-- Definitional expansion of `fig2IsTop`. -/
lemma fig2IsTop_def :
    fig2IsTop = fun v : Fig2Vert ↦ match v.2 with | .inl _ => true | .inr _ => false := by
  funext ⟨c, s⟩; cases s <;> rfl

/-- Top vertices of Figure 2 have `fig2IsTop = true`. -/
@[simp, grind =] theorem fig2IsTop_inl (c : Fin 10) (i : Fin 3) :
    fig2IsTop (c, .inl i) = true := by
  unfold fig2IsTop; rfl

/-- Bottom vertices of Figure 2 have `fig2IsTop = false`. -/
@[simp, grind =] theorem fig2IsTop_inr (c : Fin 10) (j : Fin 3) :
    fig2IsTop (c, .inr j) = false := by
  unfold fig2IsTop; rfl

/-- Graph of Figure 2 (`fig:constr_(5,6,3,3)`): disjoint union of `10` copies of `K_{3,3}`. -/
def fig2Graph : SimpleGraph Fig2Vert :=
  SimpleGraph.mk (fun u v ↦ u.1 = v.1 ∧ fig2IsTop u ≠ fig2IsTop v)
    ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩ ⟨fun _ h ↦ h.2 rfl⟩

/-- Definitional expansion of `fig2Graph`. -/
lemma fig2Graph_def :
    fig2Graph = SimpleGraph.mk (fun u v ↦ u.1 = v.1 ∧ fig2IsTop u ≠ fig2IsTop v)
      ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩ ⟨fun _ h ↦ h.2 rfl⟩ := by
  unfold fig2Graph; rfl

/-- Adjacency characterization for `fig2Graph`. -/
@[simp, grind =] theorem fig2Graph_adj {u v : Fig2Vert} :
    fig2Graph.Adj u v ↔ u.1 = v.1 ∧ fig2IsTop u ≠ fig2IsTop v := by
  unfold fig2Graph; rfl

/-- Decidable adjacency instance for `fig2Graph`. -/
instance instDecidableRelAdjFig2Graph : DecidableRel fig2Graph.Adj :=
  fun u v ↦ decidable_of_iff (u.1 = v.1 ∧ fig2IsTop u ≠ fig2IsTop v) fig2Graph_adj.symm

/-- Top bipartition side `A` of Figure 2 (`30` vertices). -/
def fig2A : Set Fig2Vert := {v | fig2IsTop v = true}

/-- Bottom bipartition side `B` of Figure 2 (`30` vertices). -/
def fig2B : Set Fig2Vert := {v | fig2IsTop v = false}

/-- Definitional expansion of `fig2A`. -/
lemma fig2A_def : fig2A = {v | fig2IsTop v = true} := by unfold fig2A; rfl

/-- Definitional expansion of `fig2B`. -/
lemma fig2B_def : fig2B = {v | fig2IsTop v = false} := by unfold fig2B; rfl

/-- Membership characterization for `fig2A`. -/
@[simp, grind =] theorem mem_fig2A {v : Fig2Vert} : v ∈ fig2A ↔ fig2IsTop v = true := by
  unfold fig2A; rfl

/-- Membership characterization for `fig2B`. -/
@[simp, grind =] theorem mem_fig2B {v : Fig2Vert} : v ∈ fig2B ↔ fig2IsTop v = false := by
  unfold fig2B; rfl

/-- Partition-class index of each Figure 2 vertex in `Fin 6 ⊕ Fin 5`. -/
def fig2PartOf : Fig2Vert → Fin 6 ⊕ Fin 5
  | (c, .inl i) => .inl (topClass c i)
  | (c, .inr _) => .inr (botClass c)

/-- Partition-class index of a top vertex in Figure 2. -/
@[simp, grind =] theorem fig2PartOf_inl (c : Fin 10) (i : Fin 3) :
    fig2PartOf (c, .inl i) = .inl (topClass c i) := by
  unfold fig2PartOf; rfl

/-- Partition-class index of a bottom vertex in Figure 2. -/
@[simp, grind =] theorem fig2PartOf_inr (c : Fin 10) (j : Fin 3) :
    fig2PartOf (c, .inr j) = .inr (botClass c) := by
  unfold fig2PartOf; rfl

/-- Partition map `Fin 6 ⊕ Fin 5 → Set Fig2Vert` of Figure 2 into `6` `A`-classes of size `5`
and `5` `B`-classes of size `6`. -/
def fig2Part (p : Fin 6 ⊕ Fin 5) : Set Fig2Vert := {v | fig2PartOf v = p}

/-- Definitional expansion of `fig2Part`. -/
lemma fig2Part_def (p : Fin 6 ⊕ Fin 5) : fig2Part p = {v | fig2PartOf v = p} := by
  unfold fig2Part; rfl

/-- Membership characterization for `fig2Part`. -/
@[simp, grind =] theorem mem_fig2Part {p : Fin 6 ⊕ Fin 5} {v : Fig2Vert} :
    v ∈ fig2Part p ↔ fig2PartOf v = p := by
  unfold fig2Part; rfl

private lemma fig2_exists_mem (p : Fin 6 ⊕ Fin 5) : ∃ v : Fig2Vert, fig2PartOf v = p := by
  rcases p with a | m
  · obtain ⟨⟨c, i⟩, hci⟩ := exists_topClass_eq a
    exact ⟨(c, .inl i), by simp [hci]⟩
  · exact ⟨(⟨2 * m.1, by omega⟩, .inr 0), by simp [botClass]⟩

/-- Figure 2's partition map is a valid partition of `Fig2Vert`. -/
theorem fig2Part_isPartitionMap : IsPartitionMap fig2Part :=
  isPartitionMap_of_partOf fig2PartOf fig2_exists_mem

/-- Figure 2 is a bipartite-cover graph over its minimal covered graph. -/
theorem fig2Graph_isBipartiteCoverGraph :
    fig2Graph.IsBipartiteCoverGraph (minCoveredGraph fig2Graph fig2Part)
      (Set.range Sum.inl) (Set.range Sum.inr) fig2A fig2B fig2Part := by
  refine isBipartiteCoverGraph_of_partOf fig2Graph fig2IsTop fig2PartOf
    (fun _ _ hadj ↦ (fig2Graph_adj.mp hadj).2) ?_ ?_ fig2_exists_mem
  · rintro ⟨c, i | j⟩ k hk <;> simp at hk ⊢
  · rintro ⟨c, i | j⟩ m hm <;> simp at hm ⊢

/-- Figure 2 is bipartite with sides `fig2A` and `fig2B` covering all vertices. -/
theorem fig2Graph_isBipartiteWith :
    fig2Graph.IsBipartiteWith fig2A fig2B ∧ fig2A ∪ fig2B = Set.univ :=
  ⟨(isBipartiteCoverGraph_iff.mp fig2Graph_isBipartiteCoverGraph).2.2.2.1,
    (isBipartiteCoverGraph_iff.mp fig2Graph_isBipartiteCoverGraph).2.2.2.2.1⟩

/-- Every `A`-partition class of Figure 2 has cardinality `5`. -/
theorem fig2Part_ncard_left (a : Fin 6) : (fig2Part (.inl a)).ncard = 5 := by
  let f : Fin 10 × Fin 3 → Fig2Vert := fun q ↦ (q.1, .inl q.2)
  have hf : Function.Injective f := fun ⟨c₁, i₁⟩ ⟨c₂, i₂⟩ h ↦ by
    simpa [f] using h
  have himg : fig2Part (.inl a) = f '' {q : Fin 10 × Fin 3 | topClass q.1 q.2 = a} := by
    ext ⟨c, i | j⟩ <;> simp [f]
  rw [himg, Set.ncard_image_of_injective _ hf, ncard_topClass_preimage]

/-- Every `B`-partition class of Figure 2 has cardinality `6`. -/
theorem fig2Part_ncard_right (m : Fin 5) : (fig2Part (.inr m)).ncard = 6 := by
  let f : Fin 2 × Fin 3 → Fig2Vert := fun ⟨b, j⟩ ↦ (⟨2 * m.1 + b.1, by omega⟩, .inr j)
  have hf : Function.Injective f := fun ⟨b₁, j₁⟩ ⟨b₂, j₂⟩ h ↦ by
    have hb : b₁.1 = b₂.1 := by
      have := congrArg (fun v : Fig2Vert ↦ v.1.1) h; dsimp [f] at this; omega
    exact Prod.ext (Fin.ext hb) (Sum.inr.inj (congrArg Prod.snd h))
  have hrange : Set.range f = fig2Part (.inr m) := by
    ext ⟨c, i | j⟩
    · constructor
      · rintro ⟨⟨b, j⟩, hj⟩; simp [f] at hj
      · simp
    · constructor
      · rintro ⟨⟨b, j'⟩, hj'⟩
        have hc : c.1 = 2 * m.1 + b.1 := by
          have := congrArg (fun v : Fig2Vert ↦ v.1.1) hj'; simpa [f] using this.symm
        simp only [mem_fig2Part, fig2PartOf_inr, Sum.inr.injEq]
        exact Fin.ext (by dsimp [botClass]; omega)
      · intro hm
        simp only [mem_fig2Part, fig2PartOf_inr, Sum.inr.injEq] at hm
        rcases (botClass_eq_iff c m).mp hm with hc | hc
        · exact ⟨(0, j), Prod.ext (Fin.ext (by dsimp [f]; omega)) rfl⟩
        · exact ⟨(1, j), Prod.ext (Fin.ext (by dsimp [f]; omega)) rfl⟩
  rw [← hrange, Set.ncard_range_of_injective hf, Nat.card_eq_fintype_card, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin]

/-- Every vertex of Figure 2 has degree `3`. -/
theorem fig2Graph_degree_eq (v : Fig2Vert) : fig2Graph.degree v = 3 := by
  rcases v with ⟨c, i | j⟩
  · have hnf : fig2Graph.neighborFinset (c, .inl i) =
        Finset.univ.image fun j : Fin 3 ↦ (c, .inr j) := by
      ext ⟨c', i' | j'⟩ <;> simp [eq_comm]
    rw [← card_neighborFinset_eq_degree, hnf,
      Finset.card_image_of_injective _ (fun _ _ h ↦ by simpa using h),
      Finset.card_univ, Fintype.card_fin]
  · have hnf : fig2Graph.neighborFinset (c, .inr j) =
        Finset.univ.image fun i : Fin 3 ↦ (c, .inl i) := by
      ext ⟨c', i' | j'⟩ <;> simp [eq_comm]
    rw [← card_neighborFinset_eq_degree, hnf,
      Finset.card_image_of_injective _ (fun _ _ h ↦ by simpa using h),
      Finset.card_univ, Fintype.card_fin]

/-- Figure 2 is `3`-regular. -/
theorem fig2Graph_isRegularOfDegree : fig2Graph.IsRegularOfDegree 3 :=
  fig2Graph_degree_eq

/-- Maximum degree of Figure 2 is `3`. -/
theorem fig2Graph_maxDegree : fig2Graph.maxDegree = 3 :=
  fig2Graph_isRegularOfDegree.maxDegree_eq

/-- Figure 2 admits no independent transversal. -/
theorem fig2Graph_not_hasIndepTransversal : ¬ fig2Graph.HasIndepTransversal fig2Part := by
  simpa [fig2Part] using not_hasIndepTransversal_of_components fig2Graph Prod.fst fig2IsTop
    fig2PartOf (fun _ _ hcomp htop ↦ fig2Graph_adj.mpr ⟨hcomp, htop⟩)
    (by
      rintro ⟨c, i | j⟩ k hk
      · simp only [fig2PartOf_inl, Sum.inl.injEq] at hk; subst hk
        exact ⟨rfl, topClass_mem_components c i⟩
      · simp at hk)
    (by
      rintro ⟨c, i | j⟩ m hm
      · simp at hm
      · simp only [fig2PartOf_inr, Sum.inr.injEq] at hm; exact ⟨rfl, hm⟩)

/-- Bundled verification of Figure 2 (`fig:constr_(5,6,3,3)`): a `3`-regular full `(5, 6, 3, 3)`
bipartite-cover graph on `60` vertices with no independent transversal. -/
theorem fig2_witness :
    fig2Graph.IsBipartiteCoverGraph (minCoveredGraph fig2Graph fig2Part)
      (Set.range Sum.inl) (Set.range Sum.inr) fig2A fig2B fig2Part ∧
    Fintype.card Fig2Vert = 60 ∧ fig2Graph.IsRegularOfDegree 3 ∧ fig2Graph.maxDegree = 3 ∧
    (∀ a : Fin 6, (fig2Part (.inl a)).ncard = 5) ∧
    (∀ m : Fin 5, (fig2Part (.inr m)).ncard = 6) ∧
    ¬ fig2Graph.HasIndepTransversal fig2Part :=
  ⟨fig2Graph_isBipartiteCoverGraph, fig2Vert_card, fig2Graph_isRegularOfDegree,
    fig2Graph_maxDegree, fig2Part_ncard_left, fig2Part_ncard_right,
    fig2Graph_not_hasIndepTransversal⟩

end Figure2

section SubgraphEmbedding

private def fig1ToFig2Fun : Fig1Vert → Fig2Vert
  | ⟨c, .inl i⟩ => (c, .inl i)
  | ⟨c, .inr j⟩ => (c, .inr ⟨j.1 + if c.1 % 2 = 0 then 1 else 0, by
      have hj := j.isLt; split_ifs at hj ⊢ <;> omega⟩)

private lemma fig1ToFig2Fun_injective : Function.Injective fig1ToFig2Fun := by
  rintro ⟨c₁, i₁ | j₁⟩ ⟨c₂, i₂ | j₂⟩ h
  · have hc : c₁ = c₂ := congrArg Prod.fst h; subst hc
    have hi : i₁ = i₂ := Sum.inl.inj (congrArg Prod.snd h); subst hi; rfl
  · simp [fig1ToFig2Fun] at h
  · simp [fig1ToFig2Fun] at h
  · have hc : c₁ = c₂ := congrArg Prod.fst h; subst hc
    have hjval : j₁.1 = j₂.1 := by
      have h' := Fin.ext_iff.mp (Sum.inr.inj (congrArg Prod.snd h))
      dsimp [fig1ToFig2Fun] at h'; omega
    exact Sigma.ext rfl (heq_of_eq (congrArg Sum.inr (Fin.ext hjval)))

private lemma fig1ToFig2Fun_fst (v : Fig1Vert) : (fig1ToFig2Fun v).1 = v.1 := by
  rcases v with ⟨c, i | j⟩ <;> rfl

private lemma fig1ToFig2Fun_isTop (v : Fig1Vert) :
    fig2IsTop (fig1ToFig2Fun v) = fig1IsTop v := by
  rcases v with ⟨c, i | j⟩ <;> rfl

private lemma fig1ToFig2Fun_partOf (v : Fig1Vert) :
    fig2PartOf (fig1ToFig2Fun v) = fig1PartOf v := by
  rcases v with ⟨c, i | j⟩ <;> rfl

/-- Explicit induced subgraph embedding `fig1Graph ↪g fig2Graph` identifying Figure 1 as the
induced subgraph of Figure 2 obtained by omitting one bottom vertex from each even component. -/
def fig1ToFig2 : fig1Graph ↪g fig2Graph where
  toFun := fig1ToFig2Fun
  inj' := fig1ToFig2Fun_injective
  map_rel_iff' := by
    intro u v
    simp [fig2Graph_adj, fig1Graph_adj, fig1ToFig2Fun_fst, fig1ToFig2Fun_isTop]

/-- Evaluation of `fig1ToFig2` on top vertices. -/
@[simp, grind =] theorem fig1ToFig2_inl (c : Fin 10) (i : Fin 3) :
    fig1ToFig2 ⟨c, .inl i⟩ = (c, .inl i) := by
  unfold fig1ToFig2 fig1ToFig2Fun; rfl

/-- Evaluation of `fig1ToFig2` on bottom vertices. -/
@[simp, grind =] theorem fig1ToFig2_inr (c : Fin 10) (j : Fig1Bot c) :
    fig1ToFig2 ⟨c, .inr j⟩ =
      (c, .inr ⟨j.1 + if c.1 % 2 = 0 then 1 else 0, by
        have hj := j.isLt; split_ifs at hj ⊢ <;> omega⟩) := by
  unfold fig1ToFig2 fig1ToFig2Fun; rfl

/-- `fig1ToFig2` maps the top side `fig1A` into `fig2A`. -/
theorem fig1ToFig2_mem_fig2A {v : Fig1Vert} (hv : v ∈ fig1A) : fig1ToFig2 v ∈ fig2A := by
  rcases v with ⟨c, i | j⟩ <;> simp_all

/-- `fig1ToFig2` maps the bottom side `fig1B` into `fig2B`. -/
theorem fig1ToFig2_mem_fig2B {v : Fig1Vert} (hv : v ∈ fig1B) : fig1ToFig2 v ∈ fig2B := by
  rcases v with ⟨c, i | j⟩ <;> simp_all

/-- `fig1ToFig2` maps each partition class `fig1Part p` into `fig2Part p`. -/
theorem fig1ToFig2_mem_fig2Part {p : Fin 6 ⊕ Fin 5} {v : Fig1Vert} (hv : v ∈ fig1Part p) :
    fig1ToFig2 v ∈ fig2Part p := by
  rw [mem_fig2Part, show fig1ToFig2 v = fig1ToFig2Fun v from rfl, fig1ToFig2Fun_partOf]
  exact mem_fig1Part.mp hv

/-- Figure 1 embeds as an induced subgraph of Figure 2 respecting both the bipartition and all
partition classes (caption of `fig:constr_(5,6,3,3)`). -/
theorem fig1_subgraph_fig2 :
    ∃ e : fig1Graph ↪g fig2Graph,
      (∀ v ∈ fig1A, e v ∈ fig2A) ∧
      (∀ v ∈ fig1B, e v ∈ fig2B) ∧
      (∀ p : Fin 6 ⊕ Fin 5, ∀ v ∈ fig1Part p, e v ∈ fig2Part p) :=
  ⟨fig1ToFig2, fun _ hv ↦ fig1ToFig2_mem_fig2A hv, fun _ hv ↦ fig1ToFig2_mem_fig2B hv,
    fun _ _ hv ↦ fig1ToFig2_mem_fig2Part hv⟩

end SubgraphEmbedding

end Papers.arxiv_2308_14778
