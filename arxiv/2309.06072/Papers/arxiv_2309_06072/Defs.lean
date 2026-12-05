module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lech Duraj, Ross J. Kang, Hoang La, Jonathan Narboni, Filip Pokrývka, Clément Rambaud, and
Amadeus Reinald, "The χ-binding function of d-directional segment graphs", arXiv:2309.06072,
https://arxiv.org/abs/2309.06072v1 (published in Discrete & Computational Geometry, 2025,
https://doi.org/10.1007/s00454-025-00737-2). Original paper copyright (c) 2023-2025 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Definitions for $d$-Directional Segment Graphs

This file formalizes the core definitions and foundational lemmas for $t$-fold colourings,
graph blowups, planar line segments and their slopes, axis-aligned rectangles and crossings,
positive homotheties, probes, roots, and segment configurations.

## Main declarations

* `Papers.arxiv_2309_06072.TFoldColoring`: $t$-fold colourings of a simple graph, together with
  `TFoldColoring.colorsOn`, `TFoldColoring.comap`, and `TFoldColoring.ofUniformBlowupColoring`.
* `Papers.arxiv_2309_06072.uniformBlowup`, `Papers.arxiv_2309_06072.varBlowup`: uniform and
  variable graph blowups,
  with clique-number bounds on triangle-free base graphs.
* `Papers.arxiv_2309_06072.PlaneSegment`: closed line segments in $\mathbb{R}^2$, with
  `PlaneSegment.toSet`,
  `PlaneSegment.slope`, collinearity projections (`PlaneSegment.intercept`,
  `PlaneSegment.lineCoord`, `PlaneSegment.onLine`, `PlaneSegment.projLo`, `PlaneSegment.projHi`),
  `segmentIntersectionGraph`, `IsDirectionalSegmentGraph`, and `chiBindingDir`.
* `Papers.arxiv_2309_06072.Rect2D`: non-degenerate axis-aligned rectangles in $\mathbb{R}^2$,
  vertical and
  horizontal segment crossings, the Cramer's-rule crossing theorem
  `PlaneSegment.inter_nonempty_of_crossesVertically_of_crossesHorizontally`, and positive
  homotheties (`Rect2D.homothety`, `Rect2D.scaleSegment`, `Rect2D.scaleRect`).
* `Papers.arxiv_2309_06072.SegmentConfig`: segment configurations in the unit square with pairwise
  disjoint
  probes (`IsProbe`, `IsRoot`, `HasRoot`), the base configuration `SegmentConfig.emptyConfig`,
  and scaled copies `SegmentConfig.scaledCopy`.

## Source correspondence

Formalizes Sections 1 and 2.1–2.3 ( and the $\chi$-binding formula of
) of Duraj, Kang, La, Narboni, Pokrývka, Rambaud, and Reinald,
*The $\chi$-binding function of $d$-directional segment graphs* (`arXiv:2309.06072`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2309_06072

open SimpleGraph

/-! ### $t$-fold colourings and graph blowups -/

section TFoldColoring

/-- A $t$-fold colouring of a simple graph `G` assigns a $t$-element finset of colours in `α`
to each vertex so that adjacent vertices receive disjoint colour sets. -/
@[ext]
structure TFoldColoring {V : Type*} (G : SimpleGraph V) (t : ℕ) (α : Type*) where
  /-- The finset of colours assigned to each vertex. -/
  toFun : V → Finset α
  /-- Every vertex receives exactly `t` colours. -/
  card_eq : ∀ v, (toFun v).card = t
  /-- Adjacent vertices receive disjoint colour sets. -/
  disjoint_of_adj : ∀ ⦃u v⦄, G.Adj u v → Disjoint (toFun u) (toFun v)

/-- Coercion of a $t$-fold colouring to its underlying vertex-to-finset map. -/
instance {V : Type*} {G : SimpleGraph V} {t : ℕ} {α : Type*} :
    FunLike (TFoldColoring G t α) V (Finset α) where
  coe := TFoldColoring.toFun
  coe_injective f g h := by cases f; cases g; cases h; rfl

@[simp]
lemma TFoldColoring.coe_mk {V α : Type*} {G : SimpleGraph V} {t : ℕ}
    (f : V → Finset α) (hc : ∀ v, (f v).card = t)
    (hd : ∀ ⦃u v⦄, G.Adj u v → Disjoint (f u) (f v)) (v : V) :
    (TFoldColoring.mk (G := G) f hc hd) v = f v := rfl

@[simp]
lemma TFoldColoring.card_apply {V α : Type*} {G : SimpleGraph V} {t : ℕ}
    (φ : TFoldColoring G t α) (v : V) : (φ v).card = t :=
  φ.card_eq v

/-- The finset of all colours used by a $t$-fold colouring `φ` on a finset of vertices `X`. -/
noncomputable def TFoldColoring.colorsOn {V α : Type*} {G : SimpleGraph V} {t : ℕ}
    (φ : TFoldColoring G t α) (X : Finset V) : Finset α := by
  classical exact X.biUnion φ

@[simp]
lemma TFoldColoring.mem_colorsOn {V α : Type*} {G : SimpleGraph V} {t : ℕ}
    {φ : TFoldColoring G t α} {X : Finset V} {c : α} :
    c ∈ φ.colorsOn X ↔ ∃ v ∈ X, c ∈ φ v := by
  classical simp [TFoldColoring.colorsOn]

lemma TFoldColoring.colorsOn_mono {V α : Type*} {G : SimpleGraph V} {t : ℕ}
    (φ : TFoldColoring G t α) {X Y : Finset V} (h : X ⊆ Y) :
    φ.colorsOn X ⊆ φ.colorsOn Y := by
  intro c hc
  obtain ⟨v, hv, hcv⟩ := TFoldColoring.mem_colorsOn.mp hc
  exact TFoldColoring.mem_colorsOn.mpr ⟨v, h hv, hcv⟩

lemma TFoldColoring.colorsOn_union {V α : Type*} [DecidableEq V] [DecidableEq α]
    {G : SimpleGraph V} {t : ℕ} (φ : TFoldColoring G t α) (X Y : Finset V) :
    φ.colorsOn (X ∪ Y) = φ.colorsOn X ∪ φ.colorsOn Y := by
  ext c
  simp only [TFoldColoring.mem_colorsOn, Finset.mem_union]
  exact ⟨fun ⟨v, hv, hcv⟩ ↦ hv.imp (fun h ↦ ⟨v, h, hcv⟩) (fun h ↦ ⟨v, h, hcv⟩),
    fun h ↦ h.elim (fun ⟨v, hv, hcv⟩ ↦ ⟨v, Or.inl hv, hcv⟩)
      (fun ⟨v, hv, hcv⟩ ↦ ⟨v, Or.inr hv, hcv⟩)⟩

lemma TFoldColoring.card_colorsOn_le_fintype_card {V α : Type*} [Fintype α]
    {G : SimpleGraph V} {t : ℕ} (φ : TFoldColoring G t α) (X : Finset V) :
    (φ.colorsOn X).card ≤ Fintype.card α :=
  Finset.card_le_univ _

@[simp]
lemma TFoldColoring.colorsOn_singleton {V α : Type*} {G : SimpleGraph V} {t : ℕ}
    (φ : TFoldColoring G t α) (v : V) : φ.colorsOn {v} = φ v := by
  ext c; simp

@[simp]
lemma TFoldColoring.colorsOn_empty {V α : Type*} {G : SimpleGraph V} {t : ℕ}
    (φ : TFoldColoring G t α) : φ.colorsOn ∅ = ∅ := by
  ext c; simp

/-- Pull back a $t$-fold colouring along a graph homomorphism. -/
def TFoldColoring.comap {V V' α : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'} {t : ℕ}
    (φ : TFoldColoring G' t α) (f : G →g G') : TFoldColoring G t α where
  toFun v := φ (f v)
  card_eq v := φ.card_eq (f v)
  disjoint_of_adj _ _ h := φ.disjoint_of_adj (f.map_rel h)

@[simp]
lemma TFoldColoring.comap_apply {V V' α : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'} {t : ℕ}
    (φ : TFoldColoring G' t α) (f : G →g G') (v : V) :
    φ.comap f v = φ (f v) := rfl

/-- The uniform $t$-blowup of a simple graph `G`, replacing every vertex by a clique $K_t$
and every edge by a complete bipartite graph $K_{t,t}$. -/
def uniformBlowup {V : Type*} (G : SimpleGraph V) (t : ℕ) : SimpleGraph (V × Fin t) where
  Adj u v := u ≠ v ∧ (u.1 = v.1 ∨ G.Adj u.1 v.1)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.imp Eq.symm SimpleGraph.Adj.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp, grind =]
lemma uniformBlowup_adj {V : Type*} {G : SimpleGraph V} {t : ℕ} {u v : V × Fin t} :
    (uniformBlowup G t).Adj u v ↔ u ≠ v ∧ (u.1 = v.1 ∨ G.Adj u.1 v.1) := Iff.rfl

/-- The variable blowup of a simple graph `G` with multiplicity `m v` at each vertex `v`. -/
def varBlowup {V : Type*} (G : SimpleGraph V) (m : V → ℕ) : SimpleGraph (Σ v : V, Fin (m v)) where
  Adj u v := u ≠ v ∧ (u.1 = v.1 ∨ G.Adj u.1 v.1)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.imp Eq.symm SimpleGraph.Adj.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp, grind =]
lemma varBlowup_adj {V : Type*} {G : SimpleGraph V} {m : V → ℕ}
    {u v : Σ v : V, Fin (m v)} :
    (varBlowup G m).Adj u v ↔ u ≠ v ∧ (u.1 = v.1 ∨ G.Adj u.1 v.1) := Iff.rfl

/-- Convert a proper colouring of `uniformBlowup G t` into a $t$-fold colouring of `G`. -/
noncomputable def TFoldColoring.ofUniformBlowupColoring {V α : Type*} {G : SimpleGraph V} {t : ℕ}
    (φ : (uniformBlowup G t).Coloring α) : TFoldColoring G t α where
  toFun v := by classical exact Finset.univ.image fun i : Fin t ↦ φ (v, i)
  card_eq v := by
    classical
    have hinj : Function.Injective fun i : Fin t ↦ φ (v, i) := by
      intro i j hij
      by_contra hne
      exact φ.valid (show (uniformBlowup G t).Adj (v, i) (v, j) from
        ⟨fun h ↦ hne (Prod.mk.inj h).2, Or.inl rfl⟩) hij
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  disjoint_of_adj u v huv := by
    classical
    rw [Finset.disjoint_left]
    intro c hcu hcv
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hcu hcv
    obtain ⟨i, rfl⟩ := hcu
    obtain ⟨j, hj⟩ := hcv
    exact φ.valid (show (uniformBlowup G t).Adj (u, i) (v, j) from
      ⟨fun h ↦ huv.ne (Prod.mk.inj h).1, Or.inr huv⟩) hj.symm

@[simp]
lemma TFoldColoring.mem_ofUniformBlowupColoring {V α : Type*} {G : SimpleGraph V} {t : ℕ}
    (φ : (uniformBlowup G t).Coloring α) (v : V) (c : α) :
    c ∈ TFoldColoring.ofUniformBlowupColoring φ v ↔ ∃ i : Fin t, φ (v, i) = c := by
  classical simp [TFoldColoring.ofUniformBlowupColoring]

private lemma card_le_two_of_isClique_of_cliqueFree_three {V : Type*} {G : SimpleGraph V}
    (hG : G.CliqueFree 3) {P : Finset V} (hP : G.IsClique (P : Set V)) : P.card ≤ 2 := by
  by_contra hgt
  obtain ⟨Q, hQP, hQ3⟩ := Finset.exists_subset_card_eq (show 3 ≤ P.card by omega)
  exact hG Q ⟨hP.subset (Finset.coe_subset.mpr hQP), hQ3⟩

/-- If `G` is triangle-free, then its uniform $t$-blowup has clique number at most `2 * t`. -/
lemma cliqueNum_uniformBlowup_le_of_cliqueFree_three {V : Type*} {G : SimpleGraph V}
    (hG : G.CliqueFree 3) (t : ℕ) : (uniformBlowup G t).cliqueNum ≤ 2 * t := by
  classical
  obtain ⟨s, hs⟩ := (uniformBlowup G t).exists_isNClique_cliqueNum
  rw [← hs.card_eq]
  let P : Finset V := s.image Prod.fst
  have hPclique : G.IsClique (P : Set V) := by
    intro u hu v hv huv
    simp only [P, Finset.coe_image, Set.mem_image, Finset.mem_coe] at hu hv
    obtain ⟨⟨u', i⟩, hui, rfl⟩ := hu
    obtain ⟨⟨v', j⟩, hvj, rfl⟩ := hv
    exact (hs.isClique hui hvj fun h ↦ huv (congrArg Prod.fst h)).2.resolve_left huv
  have hPcard : P.card ≤ 2 := card_le_two_of_isClique_of_cliqueFree_three hG hPclique
  have hsub : s ⊆ P ×ˢ (Finset.univ : Finset (Fin t)) := fun x hx ↦
    Finset.mem_product.mpr ⟨Finset.mem_image_of_mem Prod.fst hx, Finset.mem_univ x.2⟩
  calc s.card
      ≤ (P ×ˢ (Finset.univ : Finset (Fin t))).card := Finset.card_le_card hsub
    _ = P.card * t := by rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
    _ ≤ 2 * t := Nat.mul_le_mul_right t hPcard

/-- If `G` has an edge on a finite vertex set, then its uniform $t$-blowup has clique number
at least `2 * t`. -/
lemma two_mul_le_cliqueNum_uniformBlowup_of_adj {V : Type*} [Finite V] {G : SimpleGraph V}
    {u v : V} (h : G.Adj u v) (t : ℕ) : 2 * t ≤ (uniformBlowup G t).cliqueNum := by
  classical
  let s : Finset (V × Fin t) := ({u, v} : Finset V) ×ˢ (Finset.univ : Finset (Fin t))
  have hs : (uniformBlowup G t).IsClique (s : Set (V × Fin t)) := by
    intro x hx y hy hxy
    simp only [s, Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_insert,
      Finset.mem_singleton, Finset.mem_univ, and_true] at hx hy
    refine ⟨hxy, ?_⟩
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact Or.inl (hx.trans hy.symm)
    · exact Or.inr (hx ▸ hy ▸ h)
    · exact Or.inr (hx ▸ hy ▸ h.symm)
    · exact Or.inl (hx.trans hy.symm)
  have hcard : s.card = 2 * t := by
    rw [Finset.card_product, Finset.card_pair h.ne, Finset.card_univ, Fintype.card_fin]
  exact hcard ▸ hs.card_le_cliqueNum

/-- If a graph admits no $t$-fold colouring with `t` colours, then it contains at least one edge. -/
lemma exists_adj_of_forall_tFoldColoring_false {V : Type*} {G : SimpleGraph V} {t : ℕ}
    (h : TFoldColoring G t (Fin t) → False) : ∃ u v, G.Adj u v := by
  by_contra hno
  push Not at hno
  exact h ⟨fun _ ↦ Finset.univ, fun _ ↦ by simp, fun u v huv ↦ (hno u v huv).elim⟩

/-- If `G` is triangle-free, every vertex has blowup multiplicity at most `t + 1`, and the
vertices of multiplicity `t + 1` form an independent set, then `varBlowup G m` has clique number
at most `2 * t + 1`. -/
lemma cliqueNum_varBlowup_le_of_cliqueFree_three {V : Type*} {G : SimpleGraph V}
    (hG : G.CliqueFree 3) {m : V → ℕ} {t : ℕ} (hm : ∀ v, m v ≤ t + 1)
    (hind : G.IsIndepSet {v | m v = t + 1}) :
    (varBlowup G m).cliqueNum ≤ 2 * t + 1 := by
  classical
  obtain ⟨s, hs⟩ := (varBlowup G m).exists_isNClique_cliqueNum
  rw [← hs.card_eq]
  let P : Finset V := s.image Sigma.fst
  have hPclique : G.IsClique (P : Set V) := by
    intro u hu v hv huv
    simp only [P, Finset.coe_image, Set.mem_image, Finset.mem_coe] at hu hv
    obtain ⟨⟨u', i⟩, hui, rfl⟩ := hu
    obtain ⟨⟨v', j⟩, hvj, rfl⟩ := hv
    have hne : (⟨u', i⟩ : Σ w, Fin (m w)) ≠ ⟨v', j⟩ := fun h ↦ huv (congrArg Sigma.fst h)
    exact (hs.isClique hui hvj hne).2.resolve_left huv
  have hPcard : P.card ≤ 2 := card_le_two_of_isClique_of_cliqueFree_three hG hPclique
  have hsub : s ⊆ P.sigma (fun v ↦ (Finset.univ : Finset (Fin (m v)))) := fun x hx ↦
    Finset.mem_sigma.mpr ⟨Finset.mem_image_of_mem Sigma.fst hx, Finset.mem_univ x.2⟩
  have hscard : s.card ≤ ∑ v ∈ P, m v :=
    (Finset.card_le_card hsub).trans (by simp [Finset.card_sigma])
  refine hscard.trans ?_
  have hcases : P.card = 0 ∨ P.card = 1 ∨ P.card = 2 := by omega
  rcases hcases with h0 | h1 | h2
  · rw [Finset.card_eq_zero.mp h0, Finset.sum_empty]; omega
  · obtain ⟨u, hPu⟩ := Finset.card_eq_one.mp h1
    rw [hPu, Finset.sum_singleton]
    have := hm u; omega
  · obtain ⟨u, v, huv, hPuv⟩ := Finset.card_eq_two.mp h2
    rw [hPuv, Finset.sum_pair huv]
    have hadj : G.Adj u v := by
      rw [hPuv] at hPclique
      exact hPclique (Finset.mem_insert_self u {v})
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self v)) huv
    have hnotboth : ¬(m u = t + 1 ∧ m v = t + 1) := fun ⟨hmu, hmv⟩ ↦ hind hmu hmv huv hadj
    have hu := hm u; have hv := hm v; omega

end TFoldColoring

/-! ### Planar segments, slopes, collinearity, and $d$-DIR -/

section PlaneSegments

/-- A closed line segment in $\mathbb{R}^2$ specified by its two endpoints. -/
@[ext]
structure PlaneSegment where
  /-- The first endpoint of the segment. -/
  fst : ℝ × ℝ
  /-- The second endpoint of the segment. -/
  snd : ℝ × ℝ

/-- The point set of a planar segment as a real convex segment in $\mathbb{R}^2$. -/
def PlaneSegment.toSet (S : PlaneSegment) : Set (ℝ × ℝ) :=
  segment ℝ S.fst S.snd

lemma PlaneSegment.mem_toSet_iff (S : PlaneSegment) (p : ℝ × ℝ) :
    p ∈ S.toSet ↔ ∃ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) • S.fst + t • S.snd = p := by
  simp [PlaneSegment.toSet, segment_eq_image]

lemma PlaneSegment.fst_mem_toSet (S : PlaneSegment) : S.fst ∈ S.toSet :=
  left_mem_segment ℝ S.fst S.snd

lemma PlaneSegment.snd_mem_toSet (S : PlaneSegment) : S.snd ∈ S.toSet :=
  right_mem_segment ℝ S.fst S.snd

lemma PlaneSegment.nonempty_toSet (S : PlaneSegment) : S.toSet.Nonempty :=
  ⟨S.fst, S.fst_mem_toSet⟩

lemma PlaneSegment.toSet_mk_comm (a b : ℝ × ℝ) :
    (PlaneSegment.mk b a).toSet = (PlaneSegment.mk a b).toSet :=
  segment_symm ℝ b a

/-- Any closed segment between two points of `S.toSet` is contained in `S.toSet`. -/
lemma PlaneSegment.subsegment_subset {S : PlaneSegment} {p q : ℝ × ℝ}
    (hp : p ∈ S.toSet) (hq : q ∈ S.toSet) : segment ℝ p q ⊆ S.toSet := by
  rw [PlaneSegment.mem_toSet_iff] at hp hq
  obtain ⟨t₁, ht₁, rfl⟩ := hp
  obtain ⟨t₂, ht₂, rfl⟩ := hq
  intro z hz
  rw [segment_eq_image] at hz
  obtain ⟨u, hu, rfl⟩ := hz
  rw [PlaneSegment.mem_toSet_iff]
  refine ⟨(1 - u) * t₁ + u * t₂, ⟨by nlinarith [ht₁.1, ht₂.1, hu.1, hu.2],
    by nlinarith [ht₁.2, ht₂.2, hu.1, hu.2]⟩, ?_⟩
  ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] <;> ring

/-- The slope of a planar segment: `none` for vertical segments (including degenerate points)
and `some ((y₂ - y₁) / (x₂ - x₁))` otherwise. -/
noncomputable def PlaneSegment.slope (S : PlaneSegment) : Option ℝ :=
  if S.fst.1 = S.snd.1 then none else some ((S.snd.2 - S.fst.2) / (S.snd.1 - S.fst.1))

lemma PlaneSegment.slope_eq_some {S : PlaneSegment} (hne : S.fst.1 ≠ S.snd.1) :
    S.slope = some ((S.snd.2 - S.fst.2) / (S.snd.1 - S.fst.1)) := by
  simp [PlaneSegment.slope, hne]

lemma PlaneSegment.slope_symm (a b : ℝ × ℝ) :
    (PlaneSegment.mk b a).slope = (PlaneSegment.mk a b).slope := by
  simp only [PlaneSegment.slope]
  by_cases hab : b.1 = a.1
  · simp [hab]
  · have hba : a.1 ≠ b.1 := Ne.symm hab
    simp only [hab, hba, ↓reduceIte, Option.some.injEq]
    have hne : a.1 - b.1 ≠ 0 := sub_ne_zero.mpr hba
    have hne' : b.1 - a.1 ≠ 0 := sub_ne_zero.mpr hab
    field_simp
    ring

/-- The intercept of the supporting line of a planar segment (`x`-coordinate for vertical
segments, `y`-intercept for non-vertical segments). -/
noncomputable def PlaneSegment.intercept (S : PlaneSegment) : ℝ :=
  match S.slope with
  | none => S.fst.1
  | some m => S.fst.2 - m * S.fst.1

/-- The one-dimensional coordinate along a line of slope `s`: `y`-coordinate when `s = none`
and `x`-coordinate when `s = some m`. -/
def PlaneSegment.lineCoord (s : Option ℝ) (p : ℝ × ℝ) : ℝ :=
  match s with
  | none => p.2
  | some _ => p.1

/-- Predicate expressing that `p` lies on the supporting line of `S`. -/
def PlaneSegment.onLine (S : PlaneSegment) (p : ℝ × ℝ) : Prop :=
  match S.slope with
  | none => p.1 = S.intercept
  | some m => p.2 - m * p.1 = S.intercept

/-- Lower endpoint of the 1D projection of `S` along its supporting line. -/
noncomputable def PlaneSegment.projLo (S : PlaneSegment) : ℝ :=
  min (PlaneSegment.lineCoord S.slope S.fst) (PlaneSegment.lineCoord S.slope S.snd)

/-- Upper endpoint of the 1D projection of `S` along its supporting line. -/
noncomputable def PlaneSegment.projHi (S : PlaneSegment) : ℝ :=
  max (PlaneSegment.lineCoord S.slope S.fst) (PlaneSegment.lineCoord S.slope S.snd)

lemma PlaneSegment.projLo_le_projHi (S : PlaneSegment) : S.projLo ≤ S.projHi :=
  min_le_max

private lemma convex_comb_mem_Icc {a b t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (1 - t) * a + t * b ∈ Set.Icc (min a b) (max a b) := by
  have h1 : min a b ≤ a := min_le_left a b
  have h2 : min a b ≤ b := min_le_right a b
  have h3 : a ≤ max a b := le_max_left a b
  have h4 : b ≤ max a b := le_max_right a b
  exact ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩

private lemma exists_param_of_mem_Icc_min_max {a b x : ℝ} (hx : x ∈ Set.Icc (min a b) (max a b)) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) * a + t * b = x := by
  by_cases hab : a = b
  · refine ⟨0, ⟨le_refl 0, zero_le_one⟩, ?_⟩
    subst hab
    simp only [min_self, max_self, Set.mem_Icc] at hx
    linarith
  · refine ⟨(x - a) / (b - a), ?_, ?_⟩
    · rcases lt_or_gt_of_ne hab with hlt | hgt
      · rw [min_eq_left hlt.le, max_eq_right hlt.le, Set.mem_Icc] at hx
        have hpos : 0 < b - a := sub_pos.mpr hlt
        exact ⟨div_nonneg (by linarith) hpos.le, (div_le_one hpos).mpr (by linarith)⟩
      · rw [min_eq_right hgt.le, max_eq_left hgt.le, Set.mem_Icc] at hx
        have hneg : b - a < 0 := sub_neg.mpr hgt
        exact ⟨div_nonneg_of_nonpos (by linarith) hneg.le,
          (div_le_one_of_neg hneg).mpr (by linarith)⟩
    · have hne : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
      field_simp
      ring

/-- A point belongs to a planar segment if and only if it lies on the segment's supporting line
and its 1D coordinate lies between `projLo` and `projHi`. -/
lemma PlaneSegment.mem_toSet_iff_onLine_and_coord (S : PlaneSegment) (p : ℝ × ℝ) :
    p ∈ S.toSet ↔ S.onLine p ∧ PlaneSegment.lineCoord S.slope p ∈ Set.Icc S.projLo S.projHi := by
  by_cases hx : S.fst.1 = S.snd.1
  · have hslope : S.slope = none := by simp [PlaneSegment.slope, hx]
    simp only [PlaneSegment.onLine, PlaneSegment.intercept, PlaneSegment.lineCoord,
      PlaneSegment.projLo, PlaneSegment.projHi, hslope, PlaneSegment.mem_toSet_iff]
    constructor
    · rintro ⟨t, ht, rfl⟩
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      exact ⟨by rw [← hx]; ring, convex_comb_mem_Icc ht⟩
    · rintro ⟨hp1, hp2⟩
      obtain ⟨t, ht, hcomb⟩ := exists_param_of_mem_Icc_min_max hp2
      refine ⟨t, ht, ?_⟩
      ext
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        rw [← hx, hp1]; ring
      · simpa only [Prod.snd_add, Prod.smul_snd, smul_eq_mul] using hcomb
  · set m : ℝ := (S.snd.2 - S.fst.2) / (S.snd.1 - S.fst.1) with hm_def
    have hslope : S.slope = some m := by simp [PlaneSegment.slope, hx, hm_def]
    have hdx : S.snd.1 - S.fst.1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
    have hdy : S.snd.2 - S.fst.2 = m * (S.snd.1 - S.fst.1) := by
      rw [hm_def, div_mul_cancel₀ _ hdx]
    simp only [PlaneSegment.onLine, PlaneSegment.intercept, PlaneSegment.lineCoord,
      PlaneSegment.projLo, PlaneSegment.projHi, hslope, PlaneSegment.mem_toSet_iff]
    constructor
    · rintro ⟨t, ht, rfl⟩
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      refine ⟨?_, convex_comb_mem_Icc ht⟩
      have hsub : (1 - t) * S.fst.2 + t * S.snd.2 - m * ((1 - t) * S.fst.1 + t * S.snd.1) -
          (S.fst.2 - m * S.fst.1) = t * ((S.snd.2 - S.fst.2) - m * (S.snd.1 - S.fst.1)) := by
        ring
      rw [hdy, sub_self, mul_zero] at hsub
      linarith
    · rintro ⟨hlin, hp1⟩
      obtain ⟨t, ht, hcomb⟩ := exists_param_of_mem_Icc_min_max hp1
      refine ⟨t, ht, ?_⟩
      ext
      · simpa only [Prod.fst_add, Prod.smul_fst, smul_eq_mul] using hcomb
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        have h1 : (1 - t) * S.fst.2 + t * S.snd.2 = S.fst.2 + t * (S.snd.2 - S.fst.2) := by ring
        have h2 : p.1 - S.fst.1 = t * (S.snd.1 - S.fst.1) := by linarith
        rw [h1, hdy, ← mul_assoc, mul_comm t m, mul_assoc, ← h2]
        linarith

lemma PlaneSegment.slope_eq_of_toSet_eq {S₁ S₂ : PlaneSegment} (h : S₁.toSet = S₂.toSet) :
    S₁.slope = S₂.slope := by
  have h1a : S₁.fst ∈ S₂.toSet := h ▸ S₁.fst_mem_toSet
  have h1b : S₁.snd ∈ S₂.toSet := h ▸ S₁.snd_mem_toSet
  have h2a : S₂.fst ∈ S₁.toSet := h.symm ▸ S₂.fst_mem_toSet
  have h2b : S₂.snd ∈ S₁.toSet := h.symm ▸ S₂.snd_mem_toSet
  rw [PlaneSegment.mem_toSet_iff_onLine_and_coord] at h1a h1b h2a h2b
  by_cases hx1 : S₁.fst.1 = S₁.snd.1
  · have hs1 : S₁.slope = none := by simp [PlaneSegment.slope, hx1]
    have ha : S₂.fst.1 = S₁.fst.1 := by simpa [PlaneSegment.onLine, PlaneSegment.intercept, hs1]
      using h2a.1
    have hb : S₂.snd.1 = S₁.fst.1 := by simpa [PlaneSegment.onLine, PlaneSegment.intercept, hs1]
      using h2b.1
    simp [PlaneSegment.slope, hx1, ha.trans hb.symm]
  · by_cases hx2 : S₂.fst.1 = S₂.snd.1
    · have hs2 : S₂.slope = none := by simp [PlaneSegment.slope, hx2]
      have ha : S₁.fst.1 = S₂.fst.1 := by simpa [PlaneSegment.onLine, PlaneSegment.intercept, hs2]
        using h1a.1
      have hb : S₁.snd.1 = S₂.fst.1 := by simpa [PlaneSegment.onLine, PlaneSegment.intercept, hs2]
        using h1b.1
      exact (hx1 (ha.trans hb.symm)).elim
    · set m₂ : ℝ := (S₂.snd.2 - S₂.fst.2) / (S₂.snd.1 - S₂.fst.1) with hm2
      have hs2 : S₂.slope = some m₂ := by simp [PlaneSegment.slope, hx2, hm2]
      have ha : S₁.fst.2 - m₂ * S₁.fst.1 = S₂.intercept := by
        simpa [PlaneSegment.onLine, hs2] using h1a.1
      have hb : S₁.snd.2 - m₂ * S₁.snd.1 = S₂.intercept := by
        simpa [PlaneSegment.onLine, hs2] using h1b.1
      simp only [PlaneSegment.slope, hx1, hx2, ↓reduceIte, Option.some.injEq]
      have hdx : S₁.snd.1 - S₁.fst.1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hx1)
      rw [← hm2, div_eq_iff hdx]
      linarith

lemma PlaneSegment.disjoint_of_slope_eq_of_intercept_ne {S₁ S₂ : PlaneSegment}
    (hs : S₁.slope = S₂.slope) (hi : S₁.intercept ≠ S₂.intercept) :
    Disjoint S₁.toSet S₂.toSet := by
  rw [Set.disjoint_left]
  intro p hp1 hp2
  rw [PlaneSegment.mem_toSet_iff_onLine_and_coord] at hp1 hp2
  have h1 := hp1.1; have h2 := hp2.1
  simp only [PlaneSegment.onLine] at h1 h2
  cases h : S₁.slope with
  | none => rw [h] at h1; rw [← hs, h] at h2; exact hi (h1.symm.trans h2)
  | some m => rw [h] at h1; rw [← hs, h] at h2; exact hi (h1.symm.trans h2)

lemma PlaneSegment.inter_nonempty_iff_of_slope_eq_of_intercept_eq {S₁ S₂ : PlaneSegment}
    (hs : S₁.slope = S₂.slope) (hi : S₁.intercept = S₂.intercept) :
    (S₁.toSet ∩ S₂.toSet).Nonempty ↔
      (Set.Icc S₁.projLo S₁.projHi ∩ Set.Icc S₂.projLo S₂.projHi).Nonempty := by
  constructor
  · rintro ⟨p, hp1, hp2⟩
    rw [PlaneSegment.mem_toSet_iff_onLine_and_coord] at hp1 hp2
    exact ⟨PlaneSegment.lineCoord S₁.slope p, hp1.2, hs ▸ hp2.2⟩
  · rintro ⟨x, hx1, hx2⟩
    cases h : S₁.slope with
    | none =>
      refine ⟨(S₁.intercept, x), ?_, ?_⟩
      · rw [PlaneSegment.mem_toSet_iff_onLine_and_coord]
        simpa [PlaneSegment.onLine, PlaneSegment.lineCoord, h] using hx1
      · rw [PlaneSegment.mem_toSet_iff_onLine_and_coord]
        simpa [PlaneSegment.onLine, PlaneSegment.lineCoord, ← hs, h, hi] using hx2
    | some m =>
      refine ⟨(x, S₁.intercept + m * x), ?_, ?_⟩
      · rw [PlaneSegment.mem_toSet_iff_onLine_and_coord]
        simpa [PlaneSegment.onLine, PlaneSegment.lineCoord, h] using hx1
      · rw [PlaneSegment.mem_toSet_iff_onLine_and_coord]
        simpa [PlaneSegment.onLine, PlaneSegment.lineCoord, ← hs, h, hi] using hx2

/-- The intersection graph of an indexed family of planar segments. -/
def segmentIntersectionGraph {V : Type*} (f : V → PlaneSegment) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ((f u).toSet ∩ (f v).toSet).Nonempty
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, Set.inter_comm _ _ ▸ h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp, grind =]
lemma segmentIntersectionGraph_adj {V : Type*} {f : V → PlaneSegment} {u v : V} :
    (segmentIntersectionGraph f).Adj u v ↔ u ≠ v ∧ ((f u).toSet ∩ (f v).toSet).Nonempty :=
  Iff.rfl

/-- The number of distinct slopes appearing in a finite indexed family of planar segments. -/
noncomputable def slopeNumber {V : Type*} [Fintype V] (f : V → PlaneSegment) : ℕ := by
  classical exact (Finset.univ.image fun v ↦ (f v).slope).card

/-- The number of distinct slopes appearing in a finset of planar segments. -/
noncomputable def finsetSlopeNumber (𝒮 : Finset PlaneSegment) : ℕ := by
  classical exact (𝒮.image PlaneSegment.slope).card

/-- Predicate expressing that `G` is a $d$-directional segment graph ($d$-DIR): it is the
intersection graph of a family of planar segments taking at most `d` distinct slopes. -/
def IsDirectionalSegmentGraph {V : Type*} (d : ℕ) (G : SimpleGraph V) : Prop :=
  ∃ (f : V → PlaneSegment) (slopes : Finset (Option ℝ)),
    slopes.card ≤ d ∧ (∀ v, (f v).slope ∈ slopes) ∧ G = segmentIntersectionGraph f

lemma isDirectionalSegmentGraph_iff_fintype {V : Type*} [Fintype V] {d : ℕ}
    {G : SimpleGraph V} :
    IsDirectionalSegmentGraph d G ↔
      ∃ f : V → PlaneSegment, slopeNumber f ≤ d ∧ G = segmentIntersectionGraph f := by
  classical
  constructor
  · rintro ⟨f, slopes, hcard, hmem, rfl⟩
    refine ⟨f, (Finset.card_le_card fun s hs ↦ ?_).trans hcard, rfl⟩
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hs
    exact hmem v
  · rintro ⟨f, hcard, rfl⟩
    exact ⟨f, Finset.univ.image fun v ↦ (f v).slope, hcard,
      fun v ↦ Finset.mem_image_of_mem _ (Finset.mem_univ v), rfl⟩

lemma IsDirectionalSegmentGraph.of_iso {V W : Type*} {d : ℕ}
    {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : IsDirectionalSegmentGraph d G) (e : G ≃g H) :
    IsDirectionalSegmentGraph d H := by
  obtain ⟨f, slopes, hcard, hmem, rfl⟩ := hG
  refine ⟨f ∘ e.symm, slopes, hcard, fun w ↦ hmem (e.symm w), ?_⟩
  ext u v
  rw [← e.symm.map_rel_iff]
  simp [segmentIntersectionGraph_adj]

/-- The $\chi$-binding function of $d$-DIR: `d * ω` for even `ω` and `d * (ω - 1) + 1` for
odd `ω`. -/
def chiBindingDir (d ω : ℕ) : ℕ :=
  if Even ω then d * ω else d * (ω - 1) + 1

@[simp]
lemma chiBindingDir_even {d ω : ℕ} (h : Even ω) : chiBindingDir d ω = d * ω := by
  simp [chiBindingDir, h]

@[simp]
lemma chiBindingDir_odd {d ω : ℕ} (h : Odd ω) : chiBindingDir d ω = d * (ω - 1) + 1 := by
  simp [chiBindingDir, Nat.not_even_iff_odd.mpr h]

lemma chiBindingDir_zero (d : ℕ) : chiBindingDir d 0 = 0 := by simp [chiBindingDir]

lemma chiBindingDir_one (d : ℕ) : chiBindingDir d 1 = 1 := by simp [chiBindingDir]

end PlaneSegments

/-! ### Rectangles, crossings, and positive homotheties -/

section Rectangles

/-- A non-degenerate closed axis-aligned rectangle `[xMin, xMax] × [yMin, yMax]` in
$\mathbb{R}^2$. -/
@[ext]
structure Rect2D where
  /-- Left $x$-coordinate. -/
  xMin : ℝ
  /-- Right $x$-coordinate. -/
  xMax : ℝ
  /-- Bottom $y$-coordinate. -/
  yMin : ℝ
  /-- Top $y$-coordinate. -/
  yMax : ℝ
  /-- Strict positivity of width. -/
  hx : xMin < xMax
  /-- Strict positivity of height. -/
  hy : yMin < yMax

/-- The underlying point set `[xMin, xMax] × [yMin, yMax]` of a rectangle. -/
def Rect2D.toSet (R : Rect2D) : Set (ℝ × ℝ) :=
  Set.Icc R.xMin R.xMax ×ˢ Set.Icc R.yMin R.yMax

@[simp]
lemma Rect2D.mem_toSet_iff (R : Rect2D) (p : ℝ × ℝ) :
    p ∈ R.toSet ↔ R.xMin ≤ p.1 ∧ p.1 ≤ R.xMax ∧ R.yMin ≤ p.2 ∧ p.2 ≤ R.yMax := by
  simp only [Rect2D.toSet, Set.mem_prod, Set.mem_Icc, and_assoc]

/-- The horizontal width of a rectangle. -/
def Rect2D.width (R : Rect2D) : ℝ := R.xMax - R.xMin

lemma Rect2D.width_def (R : Rect2D) : R.width = R.xMax - R.xMin := rfl

/-- The vertical height of a rectangle. -/
def Rect2D.height (R : Rect2D) : ℝ := R.yMax - R.yMin

lemma Rect2D.height_def (R : Rect2D) : R.height = R.yMax - R.yMin := rfl

/-- The aspect ratio `height / width` of a rectangle. -/
noncomputable def Rect2D.aspectRatio (R : Rect2D) : ℝ := R.height / R.width

lemma Rect2D.aspectRatio_def (R : Rect2D) : R.aspectRatio = R.height / R.width := rfl

/-- Predicate expressing that a rectangle is a square (`width = height`). -/
def Rect2D.IsSquare (R : Rect2D) : Prop := R.width = R.height

lemma Rect2D.width_pos (R : Rect2D) : 0 < R.width := sub_pos.mpr R.hx
lemma Rect2D.height_pos (R : Rect2D) : 0 < R.height := sub_pos.mpr R.hy
lemma Rect2D.aspectRatio_pos (R : Rect2D) : 0 < R.aspectRatio := div_pos R.height_pos R.width_pos

/-- The left vertical side `{xMin} × [yMin, yMax]` of a rectangle. -/
def Rect2D.leftSide (R : Rect2D) : Set (ℝ × ℝ) := {R.xMin} ×ˢ Set.Icc R.yMin R.yMax

/-- The right vertical side `{xMax} × [yMin, yMax]` of a rectangle. -/
def Rect2D.rightSide (R : Rect2D) : Set (ℝ × ℝ) := {R.xMax} ×ˢ Set.Icc R.yMin R.yMax

/-- The bottom horizontal side `[xMin, xMax] × {yMin}` of a rectangle. -/
def Rect2D.bottomSide (R : Rect2D) : Set (ℝ × ℝ) := Set.Icc R.xMin R.xMax ×ˢ {R.yMin}

/-- The top horizontal side `[xMin, xMax] × {yMax}` of a rectangle. -/
def Rect2D.topSide (R : Rect2D) : Set (ℝ × ℝ) := Set.Icc R.xMin R.xMax ×ˢ {R.yMax}

@[simp]
lemma Rect2D.mem_leftSide_iff (R : Rect2D) (p : ℝ × ℝ) :
    p ∈ R.leftSide ↔ p.1 = R.xMin ∧ R.yMin ≤ p.2 ∧ p.2 ≤ R.yMax := by
  simp [Rect2D.leftSide]

@[simp]
lemma Rect2D.mem_rightSide_iff (R : Rect2D) (p : ℝ × ℝ) :
    p ∈ R.rightSide ↔ p.1 = R.xMax ∧ R.yMin ≤ p.2 ∧ p.2 ≤ R.yMax := by
  simp [Rect2D.rightSide]

@[simp]
lemma Rect2D.mem_bottomSide_iff (R : Rect2D) (p : ℝ × ℝ) :
    p ∈ R.bottomSide ↔ R.xMin ≤ p.1 ∧ p.1 ≤ R.xMax ∧ p.2 = R.yMin := by
  simp [Rect2D.bottomSide, and_assoc]

@[simp]
lemma Rect2D.mem_topSide_iff (R : Rect2D) (p : ℝ × ℝ) :
    p ∈ R.topSide ↔ R.xMin ≤ p.1 ∧ p.1 ≤ R.xMax ∧ p.2 = R.yMax := by
  simp [Rect2D.topSide, and_assoc]

lemma Rect2D.leftSide_subset_toSet (R : Rect2D) : R.leftSide ⊆ R.toSet := fun p hp ↦ by
  rw [Rect2D.mem_leftSide_iff] at hp; rw [Rect2D.mem_toSet_iff]
  exact ⟨hp.1.ge, hp.1.le.trans R.hx.le, hp.2.1, hp.2.2⟩

lemma Rect2D.rightSide_subset_toSet (R : Rect2D) : R.rightSide ⊆ R.toSet := fun p hp ↦ by
  rw [Rect2D.mem_rightSide_iff] at hp; rw [Rect2D.mem_toSet_iff]
  exact ⟨R.hx.le.trans hp.1.ge, hp.1.le, hp.2.1, hp.2.2⟩

lemma Rect2D.bottomSide_subset_toSet (R : Rect2D) : R.bottomSide ⊆ R.toSet := fun p hp ↦ by
  rw [Rect2D.mem_bottomSide_iff] at hp; rw [Rect2D.mem_toSet_iff]
  exact ⟨hp.1, hp.2.1, hp.2.2.ge, hp.2.2.le.trans R.hy.le⟩

lemma Rect2D.topSide_subset_toSet (R : Rect2D) : R.topSide ⊆ R.toSet := fun p hp ↦ by
  rw [Rect2D.mem_topSide_iff] at hp; rw [Rect2D.mem_toSet_iff]
  exact ⟨hp.1, hp.2.1, R.hy.le.trans hp.2.2.ge, hp.2.2.le⟩

/-- The unit square $[0,1] \times [0,1]$. -/
def unitSquare : Rect2D := ⟨0, 1, 0, 1, zero_lt_one, zero_lt_one⟩

@[simp] lemma unitSquare_xMin : unitSquare.xMin = 0 := rfl
@[simp] lemma unitSquare_xMax : unitSquare.xMax = 1 := rfl
@[simp] lemma unitSquare_yMin : unitSquare.yMin = 0 := rfl
@[simp] lemma unitSquare_yMax : unitSquare.yMax = 1 := rfl
@[simp] lemma unitSquare_width : unitSquare.width = 1 := by simp [Rect2D.width]
@[simp] lemma unitSquare_height : unitSquare.height = 1 := by simp [Rect2D.height]

lemma unitSquare_isSquare : unitSquare.IsSquare := by simp [Rect2D.IsSquare]

/-- Extend a rectangle with `xMax ≤ 1` horizontally to the right boundary `x = 1`. -/
def Rect2D.rightExtension (R : Rect2D) (h : R.xMax ≤ 1) : Rect2D where
  xMin := R.xMin
  xMax := 1
  yMin := R.yMin
  yMax := R.yMax
  hx := R.hx.trans_le h
  hy := R.hy

@[simp] lemma Rect2D.rightExtension_xMin (R : Rect2D) (h : R.xMax ≤ 1) :
    (R.rightExtension h).xMin = R.xMin := rfl
@[simp] lemma Rect2D.rightExtension_xMax (R : Rect2D) (h : R.xMax ≤ 1) :
    (R.rightExtension h).xMax = 1 := rfl
@[simp] lemma Rect2D.rightExtension_yMin (R : Rect2D) (h : R.xMax ≤ 1) :
    (R.rightExtension h).yMin = R.yMin := rfl
@[simp] lemma Rect2D.rightExtension_yMax (R : Rect2D) (h : R.xMax ≤ 1) :
    (R.rightExtension h).yMax = R.yMax := rfl

lemma Rect2D.subset_rightExtension (R : Rect2D) (h : R.xMax ≤ 1) :
    R.toSet ⊆ (R.rightExtension h).toSet := fun p hp ↦ by
  rw [Rect2D.mem_toSet_iff] at hp ⊢
  exact ⟨hp.1, hp.2.1.trans h, hp.2.2.1, hp.2.2.2⟩

/-- A segment `S` crosses a rectangle `R` vertically if it meets both the bottom and top
sides of `R`. -/
def PlaneSegment.CrossesVertically (S : PlaneSegment) (R : Rect2D) : Prop :=
  (S.toSet ∩ R.bottomSide).Nonempty ∧ (S.toSet ∩ R.topSide).Nonempty

/-- A segment `S` crosses a rectangle `R` horizontally if it meets both the left and right
sides of `R`. -/
def PlaneSegment.CrossesHorizontally (S : PlaneSegment) (R : Rect2D) : Prop :=
  (S.toSet ∩ R.leftSide).Nonempty ∧ (S.toSet ∩ R.rightSide).Nonempty

private lemma cramer_identities (x₀ x₁ y₀ y₁ xb xt yl yr : ℝ) :
    ((x₁ - xb) * (yl - y₀) + (xb - x₀) * (yr - y₀)) +
      ((x₁ - xt) * (y₁ - yl) + (xt - x₀) * (y₁ - yr)) =
      (x₁ - x₀) * (y₁ - y₀) - (xt - xb) * (yr - yl) ∧
    ((y₁ - yl) * (xb - x₀) + (yl - y₀) * (xt - x₀)) +
      ((y₁ - yr) * (x₁ - xb) + (yr - y₀) * (x₁ - xt)) =
      (x₁ - x₀) * (y₁ - y₀) - (xt - xb) * (yr - yl) := by
  constructor <;> ring

private lemma cramer_match (x₀ x₁ y₀ y₁ xb xt yl yr D : ℝ)
    (hD : D = (x₁ - x₀) * (y₁ - y₀) - (xt - xb) * (yr - yl)) (hDne : D ≠ 0) :
    let u := ((x₁ - xb) * (yl - y₀) + (xb - x₀) * (yr - y₀)) / D
    let v := ((y₁ - yl) * (xb - x₀) + (yl - y₀) * (xt - x₀)) / D
    (1 - u) * xb + u * xt = (1 - v) * x₀ + v * x₁ ∧
    (1 - u) * y₀ + u * y₁ = (1 - v) * yl + v * yr := by
  dsimp only
  constructor <;> (field_simp [hDne]; rw [hD]; ring)

/-- If `S₁` crosses `R` vertically and `S₂` crosses `R` horizontally, then `S₁` and `S₂`
intersect. -/
theorem PlaneSegment.inter_nonempty_of_crossesVertically_of_crossesHorizontally
    {S₁ S₂ : PlaneSegment} {R : Rect2D}
    (hv : S₁.CrossesVertically R) (hh : S₂.CrossesHorizontally R) :
    (S₁.toSet ∩ S₂.toSet).Nonempty := by
  obtain ⟨⟨pb, hpbS, hpbR⟩, ⟨pt, hptS, hptR⟩⟩ := hv
  obtain ⟨⟨ql, hqlS, hqlR⟩, ⟨qr, hqrS, hqrR⟩⟩ := hh
  rw [Rect2D.mem_bottomSide_iff] at hpbR; rw [Rect2D.mem_topSide_iff] at hptR
  rw [Rect2D.mem_leftSide_iff] at hqlR; rw [Rect2D.mem_rightSide_iff] at hqrR
  have ha : 0 ≤ pb.1 - R.xMin := sub_nonneg.mpr hpbR.1
  have ha' : 0 ≤ R.xMax - pb.1 := sub_nonneg.mpr hpbR.2.1
  have hb : 0 ≤ pt.1 - R.xMin := sub_nonneg.mpr hptR.1
  have hb' : 0 ≤ R.xMax - pt.1 := sub_nonneg.mpr hptR.2.1
  have hc : 0 ≤ ql.2 - R.yMin := sub_nonneg.mpr hqlR.2.1
  have hc' : 0 ≤ R.yMax - ql.2 := sub_nonneg.mpr hqlR.2.2
  have he : 0 ≤ qr.2 - R.yMin := sub_nonneg.mpr hqrR.2.1
  have he' : 0 ≤ R.yMax - qr.2 := sub_nonneg.mpr hqrR.2.2
  set Nu := (R.xMax - pb.1) * (ql.2 - R.yMin) + (pb.1 - R.xMin) * (qr.2 - R.yMin)
  set Nu' := (R.xMax - pt.1) * (R.yMax - ql.2) + (pt.1 - R.xMin) * (R.yMax - qr.2)
  set Nv := (R.yMax - ql.2) * (pb.1 - R.xMin) + (ql.2 - R.yMin) * (pt.1 - R.xMin)
  set Nv' := (R.yMax - qr.2) * (R.xMax - pb.1) + (qr.2 - R.yMin) * (R.xMax - pt.1)
  set D := (R.xMax - R.xMin) * (R.yMax - R.yMin) - (pt.1 - pb.1) * (qr.2 - ql.2)
  have hNu : 0 ≤ Nu := add_nonneg (mul_nonneg ha' hc) (mul_nonneg ha he)
  have hNu' : 0 ≤ Nu' := add_nonneg (mul_nonneg hb' hc') (mul_nonneg hb he')
  have hNv : 0 ≤ Nv := add_nonneg (mul_nonneg hc' ha) (mul_nonneg hc hb)
  have hNv' : 0 ≤ Nv' := add_nonneg (mul_nonneg he' ha') (mul_nonneg he hb')
  obtain ⟨hDu, hDv⟩ := cramer_identities R.xMin R.xMax R.yMin R.yMax pb.1 pt.1 ql.2 qr.2
  by_cases hD0 : D = 0
  · have hNu0 : Nu = 0 := by linarith
    have hNu'0 : Nu' = 0 := by linarith
    have hac : (R.xMax - pb.1) * (ql.2 - R.yMin) = 0 := by
      have := mul_nonneg ha' hc; have := mul_nonneg ha he; linarith
    have hae : (pb.1 - R.xMin) * (qr.2 - R.yMin) = 0 := by
      have := mul_nonneg ha' hc; have := mul_nonneg ha he; linarith
    have hbc' : (R.xMax - pt.1) * (R.yMax - ql.2) = 0 := by
      have := mul_nonneg hb' hc'; have := mul_nonneg hb he'; linarith
    have hbe' : (pt.1 - R.xMin) * (R.yMax - qr.2) = 0 := by
      have := mul_nonneg hb' hc'; have := mul_nonneg hb he'; linarith
    by_cases ha0 : pb.1 = R.xMin
    · have ha'ne : R.xMax - pb.1 ≠ 0 := by linarith [R.hx]
      have hc0 : ql.2 - R.yMin = 0 := (mul_eq_zero.mp hac).resolve_left ha'ne
      have hpeq : pb = ql := Prod.ext (by linarith [hqlR.1]) (by linarith [hpbR.2.2])
      exact ⟨pb, hpbS, hpeq ▸ hqlS⟩
    · have hane : pb.1 - R.xMin ≠ 0 := sub_ne_zero.mpr ha0
      have he0 : qr.2 - R.yMin = 0 := (mul_eq_zero.mp hae).resolve_left hane
      by_cases ha'0 : pb.1 = R.xMax
      · have hpeq : pb = qr := Prod.ext (by linarith [hqrR.1]) (by linarith [hpbR.2.2])
        exact ⟨pb, hpbS, hpeq ▸ hqrS⟩
      · have ha'ne : R.xMax - pb.1 ≠ 0 := sub_ne_zero.mpr (Ne.symm ha'0)
        have hc0 : ql.2 - R.yMin = 0 := (mul_eq_zero.mp hac).resolve_left ha'ne
        have hc'ne : R.yMax - ql.2 ≠ 0 := by linarith [R.hy]
        have he'ne : R.yMax - qr.2 ≠ 0 := by linarith [R.hy]
        have hb'0 : R.xMax - pt.1 = 0 := (mul_eq_zero.mp hbc').resolve_right hc'ne
        have hb0 : pt.1 - R.xMin = 0 := (mul_eq_zero.mp hbe').resolve_right he'ne
        exfalso; linarith [R.hx]
  · have hDpos : 0 < D := lt_of_le_of_ne (by linarith) (Ne.symm hD0)
    set u : ℝ := Nu / D
    set v : ℝ := Nv / D
    have hu : u ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hNu hDpos.le, (div_le_one hDpos).mpr (by linarith)⟩
    have hv' : v ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hNv hDpos.le, (div_le_one hDpos).mpr (by linarith)⟩
    obtain ⟨hmx, hmy⟩ := cramer_match R.xMin R.xMax R.yMin R.yMax pb.1 pt.1 ql.2 qr.2 D rfl hD0
    have hpteq : (1 - u) • pb + u • pt = (1 - v) • ql + v • qr := by
      ext
      · simpa only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, hqlR.1, hqrR.1] using hmx
      · simpa only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, hpbR.2.2, hptR.2.2] using hmy
    refine ⟨(1 - u) • pb + u • pt, ?_, ?_⟩
    · exact PlaneSegment.subsegment_subset hpbS hptS (segment_eq_image ℝ pb pt ▸ ⟨u, hu, rfl⟩)
    · rw [hpteq]
      exact PlaneSegment.subsegment_subset hqlS hqrS (segment_eq_image ℝ ql qr ▸ ⟨v, hv', rfl⟩)

lemma PlaneSegment.CrossesVertically.of_x_wide_y_narrow {S : PlaneSegment} {R R' : Rect2D}
    (h : S.CrossesVertically R)
    (hx1 : R'.xMin ≤ R.xMin) (hx2 : R.xMax ≤ R'.xMax)
    (hy1 : R.yMin ≤ R'.yMin) (hy2 : R'.yMax ≤ R.yMax) :
    S.CrossesVertically R' := by
  obtain ⟨⟨pb, hpbS, hpbR⟩, ⟨pt, hptS, hptR⟩⟩ := h
  rw [Rect2D.mem_bottomSide_iff] at hpbR; rw [Rect2D.mem_topSide_iff] at hptR
  have hdy : 0 < R.yMax - R.yMin := sub_pos.mpr R.hy
  have hhit : ∀ y ∈ Set.Icc R.yMin R.yMax,
      ∃ p ∈ S.toSet, R'.xMin ≤ p.1 ∧ p.1 ≤ R'.xMax ∧ p.2 = y := by
    intro y hy
    set t : ℝ := (y - R.yMin) / (R.yMax - R.yMin)
    have ht : t ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.mpr hy.1) hdy.le, (div_le_one hdy).mpr (by linarith [hy.2])⟩
    refine ⟨(1 - t) • pb + t • pt,
      PlaneSegment.subsegment_subset hpbS hptS (segment_eq_image ℝ pb pt ▸ ⟨t, ht, rfl⟩),
      ?_, ?_, ?_⟩
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      nlinarith [ht.1, ht.2, hpbR.1, hptR.1, hx1]
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      nlinarith [ht.1, ht.2, hpbR.2.1, hptR.2.1, hx2]
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, hpbR.2.2, hptR.2.2, t]
      field_simp [hdy.ne']; ring
  constructor
  · obtain ⟨p, hpS, hp1, hp2, hpy⟩ := hhit R'.yMin ⟨hy1, R'.hy.le.trans hy2⟩
    exact ⟨p, hpS, (Rect2D.mem_bottomSide_iff R' p).mpr ⟨hp1, hp2, hpy⟩⟩
  · obtain ⟨p, hpS, hp1, hp2, hpy⟩ := hhit R'.yMax ⟨hy1.trans R'.hy.le, hy2⟩
    exact ⟨p, hpS, (Rect2D.mem_topSide_iff R' p).mpr ⟨hp1, hp2, hpy⟩⟩

lemma PlaneSegment.CrossesVertically.of_inter_subset {S : PlaneSegment} {R R' : Rect2D}
    (h : S.CrossesVertically R)
    (hy1 : R'.yMin = R.yMin) (hy2 : R'.yMax = R.yMax)
    (hsub : S.toSet ∩ R.toSet ⊆ R'.toSet) :
    S.CrossesVertically R' := by
  obtain ⟨⟨pb, hpbS, hpbR⟩, ⟨pt, hptS, hptR⟩⟩ := h
  constructor
  · have hp' := hsub ⟨hpbS, R.bottomSide_subset_toSet hpbR⟩
    rw [Rect2D.mem_bottomSide_iff] at hpbR; rw [Rect2D.mem_toSet_iff] at hp'
    exact ⟨pb, hpbS,
      (Rect2D.mem_bottomSide_iff R' pb).mpr ⟨hp'.1, hp'.2.1, hpbR.2.2.trans hy1.symm⟩⟩
  · have hp' := hsub ⟨hptS, R.topSide_subset_toSet hptR⟩
    rw [Rect2D.mem_topSide_iff] at hptR; rw [Rect2D.mem_toSet_iff] at hp'
    exact ⟨pt, hptS,
      (Rect2D.mem_topSide_iff R' pt).mpr ⟨hp'.1, hp'.2.1, hptR.2.2.trans hy2.symm⟩⟩

lemma PlaneSegment.CrossesVertically.inter_nonempty {S : PlaneSegment} {R : Rect2D}
    (h : S.CrossesVertically R) : (S.toSet ∩ R.toSet).Nonempty := by
  obtain ⟨⟨p, hpS, hpB⟩, _⟩ := h
  exact ⟨p, hpS, R.bottomSide_subset_toSet hpB⟩

lemma PlaneSegment.CrossesHorizontally.inter_nonempty {S : PlaneSegment} {R : Rect2D}
    (h : S.CrossesHorizontally R) : (S.toSet ∩ R.toSet).Nonempty := by
  obtain ⟨⟨p, hpS, hpL⟩, _⟩ := h
  exact ⟨p, hpS, R.leftSide_subset_toSet hpL⟩

/-- The positive affine transformation mapping the unit square onto `R`. -/
def Rect2D.homothety (R : Rect2D) (p : ℝ × ℝ) : ℝ × ℝ :=
  (R.xMin + R.width * p.1, R.yMin + R.height * p.2)

/-- Image of a planar segment under `R.homothety`. -/
def Rect2D.scaleSegment (R : Rect2D) (S : PlaneSegment) : PlaneSegment :=
  ⟨R.homothety S.fst, R.homothety S.snd⟩

/-- Image of a rectangle under `R.homothety`. -/
def Rect2D.scaleRect (R Q : Rect2D) : Rect2D where
  xMin := R.xMin + R.width * Q.xMin
  xMax := R.xMin + R.width * Q.xMax
  yMin := R.yMin + R.height * Q.yMin
  yMax := R.yMin + R.height * Q.yMax
  hx := by have := R.width_pos; have := Q.hx; nlinarith
  hy := by have := R.height_pos; have := Q.hy; nlinarith

@[simp] lemma Rect2D.scaleRect_xMin (R Q : Rect2D) :
    (R.scaleRect Q).xMin = R.xMin + R.width * Q.xMin := rfl
@[simp] lemma Rect2D.scaleRect_xMax (R Q : Rect2D) :
    (R.scaleRect Q).xMax = R.xMin + R.width * Q.xMax := rfl
@[simp] lemma Rect2D.scaleRect_yMin (R Q : Rect2D) :
    (R.scaleRect Q).yMin = R.yMin + R.height * Q.yMin := rfl
@[simp] lemma Rect2D.scaleRect_yMax (R Q : Rect2D) :
    (R.scaleRect Q).yMax = R.yMin + R.height * Q.yMax := rfl

lemma Rect2D.scaleRect_width (R Q : Rect2D) :
    (R.scaleRect Q).width = R.width * Q.width := by
  simp only [Rect2D.width, Rect2D.scaleRect_xMax, Rect2D.scaleRect_xMin]; ring

lemma Rect2D.scaleRect_height (R Q : Rect2D) :
    (R.scaleRect Q).height = R.height * Q.height := by
  simp only [Rect2D.height, Rect2D.scaleRect_yMax, Rect2D.scaleRect_yMin]; ring

lemma Rect2D.homothety_injective (R : Rect2D) : Function.Injective R.homothety := by
  intro p q h
  ext
  · exact mul_left_cancel₀ R.width_pos.ne' (add_left_cancel (congrArg Prod.fst h))
  · exact mul_left_cancel₀ R.height_pos.ne' (add_left_cancel (congrArg Prod.snd h))

lemma Rect2D.scaleSegment_injective (R : Rect2D) : Function.Injective R.scaleSegment := by
  intro S₁ S₂ h
  ext1
  · exact R.homothety_injective (congrArg PlaneSegment.fst h)
  · exact R.homothety_injective (congrArg PlaneSegment.snd h)

lemma Rect2D.homothety_mapsTo_unitSquare (R : Rect2D) :
    Set.MapsTo R.homothety unitSquare.toSet R.toSet := by
  intro p hp
  rw [Rect2D.mem_toSet_iff] at hp ⊢
  simp only [unitSquare_xMin, unitSquare_xMax, unitSquare_yMin, unitSquare_yMax] at hp
  simp only [Rect2D.homothety, Rect2D.width, Rect2D.height]
  have hw := R.width_pos; have hh := R.height_pos
  simp only [Rect2D.width, Rect2D.height] at hw hh
  exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

lemma Rect2D.toSet_scaleSegment (R : Rect2D) (S : PlaneSegment) :
    (R.scaleSegment S).toSet = R.homothety '' S.toSet := by
  ext p
  simp only [PlaneSegment.mem_toSet_iff, Set.mem_image, Rect2D.scaleSegment]
  constructor
  · rintro ⟨t, ht, rfl⟩
    refine ⟨(1 - t) • S.fst + t • S.snd, ⟨t, ht, rfl⟩, ?_⟩
    ext <;> simp only [Rect2D.homothety, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul] <;> ring
  · rintro ⟨q, ⟨t, ht, rfl⟩, rfl⟩
    refine ⟨t, ht, ?_⟩
    ext <;> simp only [Rect2D.homothety, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul] <;> ring

private lemma Rect2D.image_Icc_prod (R : Rect2D) (a b c d : ℝ) :
    R.homothety '' (Set.Icc a b ×ˢ Set.Icc c d) =
      Set.Icc (R.xMin + R.width * a) (R.xMin + R.width * b) ×ˢ
        Set.Icc (R.yMin + R.height * c) (R.yMin + R.height * d) := by
  have hw := R.width_pos; have hh := R.height_pos
  ext ⟨x, y⟩
  simp only [Set.mem_image, Set.mem_prod, Set.mem_Icc, Rect2D.homothety]
  constructor
  · rintro ⟨⟨x₀, y₀⟩, ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩, hxy⟩
    have hx := congrArg Prod.fst hxy; have hy := congrArg Prod.snd hxy
    dsimp only at hx hy
    exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩
  · rintro ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
    refine ⟨((x - R.xMin) / R.width, (y - R.yMin) / R.height),
      ⟨⟨(le_div_iff₀ hw).mpr (by linarith), (div_le_iff₀ hw).mpr (by linarith)⟩,
        ⟨(le_div_iff₀ hh).mpr (by linarith), (div_le_iff₀ hh).mpr (by linarith)⟩⟩, ?_⟩
    ext
    · dsimp only; rw [mul_div_cancel₀ _ hw.ne']; ring
    · dsimp only; rw [mul_div_cancel₀ _ hh.ne']; ring

lemma Rect2D.toSet_scaleRect (R Q : Rect2D) :
    (R.scaleRect Q).toSet = R.homothety '' Q.toSet :=
  (R.image_Icc_prod Q.xMin Q.xMax Q.yMin Q.yMax).symm

private lemma Rect2D.scaleRect_bottomSide (R Q : Rect2D) :
    (R.scaleRect Q).bottomSide = R.homothety '' Q.bottomSide := by
  simpa [Rect2D.bottomSide] using (R.image_Icc_prod Q.xMin Q.xMax Q.yMin Q.yMin).symm

private lemma Rect2D.scaleRect_topSide (R Q : Rect2D) :
    (R.scaleRect Q).topSide = R.homothety '' Q.topSide := by
  simpa [Rect2D.topSide] using (R.image_Icc_prod Q.xMin Q.xMax Q.yMax Q.yMax).symm

private lemma Rect2D.scaleRect_leftSide (R Q : Rect2D) :
    (R.scaleRect Q).leftSide = R.homothety '' Q.leftSide := by
  simpa [Rect2D.leftSide] using (R.image_Icc_prod Q.xMin Q.xMin Q.yMin Q.yMax).symm

private lemma Rect2D.scaleRect_rightSide (R Q : Rect2D) :
    (R.scaleRect Q).rightSide = R.homothety '' Q.rightSide := by
  simpa [Rect2D.rightSide] using (R.image_Icc_prod Q.xMax Q.xMax Q.yMin Q.yMax).symm

lemma Rect2D.slope_scaleSegment_of_isSquare {R : Rect2D} (hsq : R.IsSquare) (S : PlaneSegment) :
    (R.scaleSegment S).slope = S.slope := by
  have hw : R.width ≠ 0 := R.width_pos.ne'
  have hh : R.height = R.width := hsq.symm
  simp only [PlaneSegment.slope, Rect2D.scaleSegment, Rect2D.homothety]
  by_cases hx : S.fst.1 = S.snd.1
  · simp [hx]
  · have hx' : R.xMin + R.width * S.fst.1 ≠ R.xMin + R.width * S.snd.1 := fun h ↦
      hx (mul_left_cancel₀ hw (add_left_cancel h))
    simp only [hx, hx', ↓reduceIte, Option.some.injEq]
    rw [hh]
    have hdx : S.snd.1 - S.fst.1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
    have hdx' : R.xMin + R.width * S.snd.1 - (R.xMin + R.width * S.fst.1) ≠ 0 :=
      sub_ne_zero.mpr (Ne.symm hx')
    field_simp
    ring

lemma Rect2D.aspectRatio_scaleRect_of_isSquare {R : Rect2D} (hsq : R.IsSquare) (Q : Rect2D) :
    (R.scaleRect Q).aspectRatio = Q.aspectRatio := by
  simp only [Rect2D.aspectRatio, Rect2D.scaleRect_height, Rect2D.scaleRect_width, hsq.symm]
  exact mul_div_mul_left Q.height Q.width R.width_pos.ne'

lemma Rect2D.scaleSegment_inter_nonempty_iff (R : Rect2D) (S₁ S₂ : PlaneSegment) :
    ((R.scaleSegment S₁).toSet ∩ (R.scaleSegment S₂).toSet).Nonempty ↔
      (S₁.toSet ∩ S₂.toSet).Nonempty := by
  rw [R.toSet_scaleSegment, R.toSet_scaleSegment, ← Set.image_inter R.homothety_injective]
  exact Set.image_nonempty

lemma Rect2D.scaleSegment_crossesVertically_iff (R Q : Rect2D) (S : PlaneSegment) :
    (R.scaleSegment S).CrossesVertically (R.scaleRect Q) ↔ S.CrossesVertically Q := by
  simp only [PlaneSegment.CrossesVertically, R.toSet_scaleSegment, R.scaleRect_bottomSide,
    R.scaleRect_topSide, ← Set.image_inter R.homothety_injective, Set.image_nonempty]

lemma Rect2D.scaleSegment_crossesHorizontally_iff (R Q : Rect2D) (S : PlaneSegment) :
    (R.scaleSegment S).CrossesHorizontally (R.scaleRect Q) ↔ S.CrossesHorizontally Q := by
  simp only [PlaneSegment.CrossesHorizontally, R.toSet_scaleSegment, R.scaleRect_leftSide,
    R.scaleRect_rightSide, ← Set.image_inter R.homothety_injective, Set.image_nonempty]

lemma Rect2D.scaleRect_subset_of_subset_unitSquare (R Q : Rect2D)
    (hQ : Q.toSet ⊆ unitSquare.toSet) : (R.scaleRect Q).toSet ⊆ R.toSet := by
  rw [R.toSet_scaleRect]
  exact (Set.image_mono hQ).trans R.homothety_mapsTo_unitSquare.image_subset

lemma Rect2D.scaleSegment_subset_of_subset_unitSquare (R : Rect2D) (S : PlaneSegment)
    (hS : S.toSet ⊆ unitSquare.toSet) : (R.scaleSegment S).toSet ⊆ R.toSet := by
  rw [R.toSet_scaleSegment]
  exact (Set.image_mono hS).trans R.homothety_mapsTo_unitSquare.image_subset

end Rectangles

/-! ### Probes, roots, and configurations -/

section Configurations

/-- The finset of segments in `𝒮` that intersect a rectangle `R`. -/
noncomputable def hittingSegments (𝒮 : Finset PlaneSegment) (R : Rect2D) : Finset PlaneSegment := by
  classical exact 𝒮.filter fun S ↦ (S.toSet ∩ R.toSet).Nonempty

@[simp]
lemma mem_hittingSegments {𝒮 : Finset PlaneSegment} {R : Rect2D} {S : PlaneSegment} :
    S ∈ hittingSegments 𝒮 R ↔ S ∈ 𝒮 ∧ (S.toSet ∩ R.toSet).Nonempty := by
  classical simp [hittingSegments]

/-- A rectangle `P` is a probe for `𝒮` if its right edge lies on `x = 1`, every segment of `𝒮`
hitting `P` crosses `P` vertically, and those hitting segments are pairwise disjoint. -/
def IsProbe (𝒮 : Finset PlaneSegment) (P : Rect2D) : Prop :=
  P.xMax = 1 ∧
    (∀ S ∈ hittingSegments 𝒮 P, S.CrossesVertically P) ∧
    (hittingSegments 𝒮 P : Set PlaneSegment).Pairwise fun S₁ S₂ ↦ Disjoint S₁.toSet S₂.toSet

/-- A real number `c'` defines a root `[P.xMin, c'] × [P.yMin, P.yMax]` of a probe `P` for `𝒮`
if `P.xMin < c' ≤ P.xMax` and no segment of `𝒮` meets that left sub-rectangle. -/
def IsRoot (𝒮 : Finset PlaneSegment) (P : Rect2D) (c' : ℝ) : Prop :=
  P.xMin < c' ∧ c' ≤ P.xMax ∧
    ∀ S ∈ 𝒮, Disjoint S.toSet (Set.Icc P.xMin c' ×ˢ Set.Icc P.yMin P.yMax)

/-- Predicate expressing that a probe `P` has a root for `𝒮`. -/
def HasRoot (𝒮 : Finset PlaneSegment) (P : Rect2D) : Prop :=
  ∃ c', IsRoot 𝒮 P c'

/-- Any root of a probe ending at `x = 1` can be shrunk to lie strictly left of `x = 1`. -/
lemma HasRoot.exists_lt_one {𝒮 : Finset PlaneSegment} {P : Rect2D}
    (hmax : P.xMax = 1) (h : HasRoot 𝒮 P) :
    ∃ c', P.xMin < c' ∧ c' < 1 ∧ IsRoot 𝒮 P c' := by
  obtain ⟨c, hcmin, hcmax, hdisj⟩ := h
  refine ⟨(P.xMin + c) / 2, by linarith, by linarith, by linarith, by linarith, fun S hS ↦ ?_⟩
  exact (hdisj S hS).mono_right
    (Set.prod_mono (Set.Icc_subset_Icc_right (by linarith)) Set.Subset.rfl)

/-- A segment configuration in the unit square: a finite set of segments inside `[0,1]²` together
with a finite set of pairwise disjoint probes inside `[0,1]²`. -/
@[ext]
structure SegmentConfig where
  /-- The finite family of planar segments. -/
  segments : Finset PlaneSegment
  /-- The finite family of probes. -/
  probes : Finset Rect2D
  /-- All segments lie inside the unit square. -/
  segments_subset : ∀ S ∈ segments, S.toSet ⊆ unitSquare.toSet
  /-- All probes lie inside the unit square. -/
  probes_subset : ∀ P ∈ probes, P.toSet ⊆ unitSquare.toSet
  /-- Distinct probes are pairwise disjoint. -/
  probes_pairwise_disjoint : (probes : Set Rect2D).Pairwise fun P₁ P₂ ↦ Disjoint P₁.toSet P₂.toSet
  /-- Every rectangle in `probes` is a probe for `segments`. -/
  probes_isProbe : ∀ P ∈ probes, IsProbe segments P

/-- The intersection graph of the segments of a configuration `C`. -/
def SegmentConfig.graph (C : SegmentConfig) : SimpleGraph C.segments :=
  segmentIntersectionGraph Subtype.val

@[simp]
lemma SegmentConfig.graph_adj {C : SegmentConfig} {u v : C.segments} :
    C.graph.Adj u v ↔ u ≠ v ∧ (u.1.toSet ∩ v.1.toSet).Nonempty :=
  Iff.rfl

/-- The finset of vertices of `C.graph` whose segments intersect a rectangle `R`. -/
noncomputable def SegmentConfig.hittingSub (C : SegmentConfig) (R : Rect2D) :
    Finset C.segments := by
  classical exact Finset.univ.filter fun S ↦ (S.1.toSet ∩ R.toSet).Nonempty

@[simp]
lemma SegmentConfig.mem_hittingSub {C : SegmentConfig} {R : Rect2D} {S : C.segments} :
    S ∈ C.hittingSub R ↔ (S.1.toSet ∩ R.toSet).Nonempty := by
  classical simp [SegmentConfig.hittingSub]

/-- The slope number of a segment configuration. -/
noncomputable def SegmentConfig.slopeNumber (C : SegmentConfig) : ℕ :=
  finsetSlopeNumber C.segments

/-- The empty configuration with no segments and a single probe equal to the unit square. -/
def SegmentConfig.emptyConfig : SegmentConfig where
  segments := ∅
  probes := {unitSquare}
  segments_subset := by simp
  probes_subset := by simp
  probes_pairwise_disjoint := by simp
  probes_isProbe := by
    intro P hP
    rw [Finset.mem_singleton] at hP; subst hP
    exact ⟨rfl, by simp [hittingSegments], by simp [hittingSegments]⟩

@[simp]
lemma SegmentConfig.emptyConfig_segments : SegmentConfig.emptyConfig.segments = ∅ := rfl

@[simp]
lemma SegmentConfig.emptyConfig_probes : SegmentConfig.emptyConfig.probes = {unitSquare} := rfl

lemma SegmentConfig.emptyConfig_cliqueFree_three :
    SegmentConfig.emptyConfig.graph.CliqueFree 3 := by
  intro t ht
  have ht0 : t = ∅ := by
    ext ⟨S, hS⟩
    simp [SegmentConfig.emptyConfig] at hS
  have := ht.card_eq
  rw [ht0, Finset.card_empty] at this
  omega

lemma SegmentConfig.emptyConfig_slopeNumber :
    SegmentConfig.emptyConfig.slopeNumber = 0 := by
  classical simp [SegmentConfig.slopeNumber, finsetSlopeNumber, SegmentConfig.emptyConfig]

lemma SegmentConfig.emptyConfig_probes_nonempty :
    SegmentConfig.emptyConfig.probes.Nonempty :=
  ⟨unitSquare, Finset.mem_singleton_self _⟩

lemma SegmentConfig.emptyConfig_hasRoot :
    ∀ P ∈ SegmentConfig.emptyConfig.probes, HasRoot SegmentConfig.emptyConfig.segments P := by
  intro P hP
  rw [SegmentConfig.emptyConfig, Finset.mem_singleton] at hP; subst hP
  exact ⟨1, zero_lt_one, le_refl 1, by simp [SegmentConfig.emptyConfig]⟩

lemma Rect2D.bounds_of_subset_unitSquare {R : Rect2D} (hR : R.toSet ⊆ unitSquare.toSet) :
    0 ≤ R.xMin ∧ R.xMax ≤ 1 ∧ 0 ≤ R.yMin ∧ R.yMax ≤ 1 := by
  have h1 : (R.xMin, R.yMin) ∈ unitSquare.toSet :=
    hR ((Rect2D.mem_toSet_iff R _).mpr ⟨le_refl _, R.hx.le, le_refl _, R.hy.le⟩)
  have h2 : (R.xMax, R.yMax) ∈ unitSquare.toSet :=
    hR ((Rect2D.mem_toSet_iff R _).mpr ⟨R.hx.le, le_refl _, R.hy.le, le_refl _⟩)
  rw [Rect2D.mem_toSet_iff] at h1 h2
  exact ⟨h1.1, h2.2.1, h1.2.2.1, h2.2.2.2⟩

lemma Rect2D.scaleRect_xMax_of_probe {R P : Rect2D} (hPx : P.xMax = 1) :
    (R.scaleRect P).xMax = R.xMax := by
  simp only [Rect2D.scaleRect_xMax, hPx, mul_one, Rect2D.width]; ring

private lemma disjoint_yIcc_of_disjoint_probes {P₁ P₂ : Rect2D}
    (h1 : P₁.xMax = 1) (h2 : P₂.xMax = 1) (hd : Disjoint P₁.toSet P₂.toSet) :
    Disjoint (Set.Icc P₁.yMin P₁.yMax) (Set.Icc P₂.yMin P₂.yMax) := by
  rw [Set.disjoint_left] at hd ⊢
  intro y hy1 hy2
  exact hd ((Rect2D.mem_toSet_iff P₁ (1, y)).mpr ⟨h1 ▸ P₁.hx.le, h1.ge, hy1.1, hy1.2⟩)
    ((Rect2D.mem_toSet_iff P₂ (1, y)).mpr ⟨h2 ▸ P₂.hx.le, h2.ge, hy2.1, hy2.2⟩)

private lemma scaleSegment_inter_rightExtension_eq {C : SegmentConfig} {R : Rect2D}
    {S : PlaneSegment} (hS : S ∈ C.segments) {P : Rect2D} (hP : P ∈ C.probes)
    (h : (R.scaleRect P).xMax ≤ 1) :
    (R.scaleSegment S).toSet ∩ ((R.scaleRect P).rightExtension h).toSet =
      (R.scaleSegment S).toSet ∩ (R.scaleRect P).toSet := by
  apply Set.Subset.antisymm
  · intro p ⟨hpS, hpQ⟩
    refine ⟨hpS, ?_⟩
    have hpR : p ∈ R.toSet :=
      R.scaleSegment_subset_of_subset_unitSquare S (C.segments_subset S hS) hpS
    rw [Rect2D.mem_toSet_iff] at hpQ hpR ⊢
    exact ⟨hpQ.1, (Rect2D.scaleRect_xMax_of_probe (C.probes_isProbe P hP).1).symm ▸ hpR.2.1,
      hpQ.2.2.1, hpQ.2.2.2⟩
  · exact Set.inter_subset_inter_right _ (Rect2D.subset_rightExtension _ _)

/-- The `R`-scaled copy of a segment configuration `C` inside a square `R ⊆ [0,1]²`,
extending every scaled probe horizontally to `x = 1`. -/
noncomputable def SegmentConfig.scaledCopy (C : SegmentConfig) (R : Rect2D)
    (hRsq : R.IsSquare) (hRsub : R.toSet ⊆ unitSquare.toSet) : SegmentConfig where
  segments := by classical exact C.segments.image R.scaleSegment
  probes := by
    classical
    have hRx : R.xMax ≤ 1 := (Rect2D.bounds_of_subset_unitSquare hRsub).2.1
    exact C.probes.attach.image fun P ↦
      (R.scaleRect P.1).rightExtension
        ((Rect2D.scaleRect_xMax_of_probe (C.probes_isProbe P.1 P.2).1).le.trans hRx)
  segments_subset := by
    classical
    intro S' hS'
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hS'
    exact (R.scaleSegment_subset_of_subset_unitSquare S (C.segments_subset S hS)).trans hRsub
  probes_subset := by
    classical
    intro P' hP'
    obtain ⟨⟨P, hP⟩, _, rfl⟩ := Finset.mem_image.mp hP'
    have hb := Rect2D.bounds_of_subset_unitSquare
      ((R.scaleRect_subset_of_subset_unitSquare P (C.probes_subset P hP)).trans hRsub)
    intro p hp
    rw [Rect2D.mem_toSet_iff] at hp ⊢
    exact ⟨hb.1.trans hp.1, hp.2.1, hb.2.2.1.trans hp.2.2.1, hp.2.2.2.trans hb.2.2.2⟩
  probes_pairwise_disjoint := by
    classical
    intro P₁' hP₁' P₂' hP₂' hne
    obtain ⟨⟨P₁, hP₁⟩, _, rfl⟩ := Finset.mem_image.mp hP₁'
    obtain ⟨⟨P₂, hP₂⟩, _, rfl⟩ := Finset.mem_image.mp hP₂'
    have hPne : P₁ ≠ P₂ := fun heq ↦ by subst heq; exact hne rfl
    have hdy := disjoint_yIcc_of_disjoint_probes (C.probes_isProbe P₁ hP₁).1
      (C.probes_isProbe P₂ hP₂).1 (C.probes_pairwise_disjoint hP₁ hP₂ hPne)
    rw [Set.disjoint_left] at hdy ⊢
    intro p hp1 hp2
    rw [Rect2D.mem_toSet_iff] at hp1 hp2
    simp only [Rect2D.rightExtension_yMin, Rect2D.rightExtension_yMax,
      Rect2D.scaleRect_yMin, Rect2D.scaleRect_yMax] at hp1 hp2
    rw [← hRsq] at hp1 hp2
    have hw := R.width_pos
    exact hdy (a := (p.2 - R.yMin) / R.width)
      ⟨(le_div_iff₀ hw).mpr (by linarith [hp1.2.2.1]),
        (div_le_iff₀ hw).mpr (by linarith [hp1.2.2.2])⟩
      ⟨(le_div_iff₀ hw).mpr (by linarith [hp2.2.2.1]),
        (div_le_iff₀ hw).mpr (by linarith [hp2.2.2.2])⟩
  probes_isProbe := by
    classical
    intro P' hP'
    obtain ⟨⟨P, hP⟩, _, rfl⟩ := Finset.mem_image.mp hP'
    set hle : (R.scaleRect P).xMax ≤ 1 :=
      (Rect2D.scaleRect_xMax_of_probe (C.probes_isProbe P hP).1).le.trans
        (Rect2D.bounds_of_subset_unitSquare hRsub).2.1
    refine ⟨rfl, ?_, ?_⟩
    · intro S' hS'
      rw [mem_hittingSegments] at hS'
      obtain ⟨⟨S, hS, rfl⟩, hne⟩ := by simpa [Finset.mem_image] using hS'
      rw [scaleSegment_inter_rightExtension_eq hS hP hle, R.toSet_scaleSegment, R.toSet_scaleRect,
        ← Set.image_inter R.homothety_injective, Set.image_nonempty] at hne
      have hcv' : (R.scaleSegment S).CrossesVertically (R.scaleRect P) :=
        (R.scaleSegment_crossesVertically_iff P S).mpr
          ((C.probes_isProbe P hP).2.1 S (mem_hittingSegments.mpr ⟨hS, hne⟩))
      exact hcv'.of_x_wide_y_narrow (le_refl _) hle (le_refl _) (le_refl _)
    · intro S₁' hS₁' S₂' hS₂' hne
      rw [Finset.mem_coe, mem_hittingSegments] at hS₁' hS₂'
      obtain ⟨⟨S₁, hS₁, rfl⟩, hne₁⟩ := by simpa [Finset.mem_image] using hS₁'
      obtain ⟨⟨S₂, hS₂, rfl⟩, hne₂⟩ := by simpa [Finset.mem_image] using hS₂'
      have hSne : S₁ ≠ S₂ := fun h ↦ hne (congrArg R.scaleSegment h)
      rw [scaleSegment_inter_rightExtension_eq hS₁ hP hle, R.toSet_scaleSegment, R.toSet_scaleRect,
        ← Set.image_inter R.homothety_injective, Set.image_nonempty] at hne₁
      rw [scaleSegment_inter_rightExtension_eq hS₂ hP hle, R.toSet_scaleSegment, R.toSet_scaleRect,
        ← Set.image_inter R.homothety_injective, Set.image_nonempty] at hne₂
      have hdisj := (C.probes_isProbe P hP).2.2 (mem_hittingSegments.mpr ⟨hS₁, hne₁⟩)
        (mem_hittingSegments.mpr ⟨hS₂, hne₂⟩) hSne
      rw [R.toSet_scaleSegment, R.toSet_scaleSegment]
      exact Set.disjoint_image_of_injective R.homothety_injective hdisj

lemma SegmentConfig.mem_scaledCopy_segments {C : SegmentConfig} {R : Rect2D}
    {hRsq : R.IsSquare} {hRsub : R.toSet ⊆ unitSquare.toSet} {S' : PlaneSegment} :
    S' ∈ (C.scaledCopy R hRsq hRsub).segments ↔
      ∃ S ∈ C.segments, R.scaleSegment S = S' := by
  classical simp [SegmentConfig.scaledCopy]

lemma SegmentConfig.mem_scaledCopy_probes {C : SegmentConfig} {R : Rect2D}
    {hRsq : R.IsSquare} {hRsub : R.toSet ⊆ unitSquare.toSet} {P' : Rect2D} :
    P' ∈ (C.scaledCopy R hRsq hRsub).probes ↔
      ∃ P ∈ C.probes, ∃ h : (R.scaleRect P).xMax ≤ 1,
        (R.scaleRect P).rightExtension h = P' := by
  classical
  simp only [SegmentConfig.scaledCopy, Finset.mem_image, Finset.mem_attach, true_and,
    Subtype.exists]
  exact ⟨fun ⟨P, hP, h⟩ ↦ ⟨P, hP, _, h⟩, fun ⟨P, hP, _, h⟩ ↦ ⟨P, hP, h⟩⟩

lemma SegmentConfig.scaledCopy_inter_rightExtension_iff {C : SegmentConfig} {R : Rect2D}
    {S : PlaneSegment} (hS : S ∈ C.segments)
    {P : Rect2D} (hP : P ∈ C.probes) (h : (R.scaleRect P).xMax ≤ 1) :
    ((R.scaleSegment S).toSet ∩ ((R.scaleRect P).rightExtension h).toSet).Nonempty ↔
      (S.toSet ∩ P.toSet).Nonempty := by
  rw [scaleSegment_inter_rightExtension_eq hS hP h, R.toSet_scaleSegment, R.toSet_scaleRect,
    ← Set.image_inter R.homothety_injective, Set.image_nonempty]

/-- The intersection graph of `C.scaledCopy R` is isomorphic to that of `C`. -/
noncomputable def SegmentConfig.scaledCopyGraphIso (C : SegmentConfig) (R : Rect2D)
    (hRsq : R.IsSquare) (hRsub : R.toSet ⊆ unitSquare.toSet) :
    C.graph ≃g (C.scaledCopy R hRsq hRsub).graph where
  toEquiv := Equiv.ofBijective
    (fun S : C.segments ↦ ⟨R.scaleSegment S.1,
      SegmentConfig.mem_scaledCopy_segments.mpr ⟨S.1, S.2, rfl⟩⟩)
    ⟨fun S₁ S₂ h ↦ Subtype.ext (R.scaleSegment_injective (congrArg Subtype.val h)),
      fun ⟨S', hS'⟩ ↦ by
        obtain ⟨S, hS, rfl⟩ := SegmentConfig.mem_scaledCopy_segments.mp hS'
        exact ⟨⟨S, hS⟩, rfl⟩⟩
  map_rel_iff' := by
    intro S₁ S₂
    change (⟨R.scaleSegment S₁.1, _⟩ : (C.scaledCopy R hRsq hRsub).segments) ≠
        ⟨R.scaleSegment S₂.1, _⟩ ∧
      ((R.scaleSegment S₁.1).toSet ∩ (R.scaleSegment S₂.1).toSet).Nonempty ↔
      S₁ ≠ S₂ ∧ (S₁.1.toSet ∩ S₂.1.toSet).Nonempty
    simp only [ne_eq, Subtype.mk.injEq, R.scaleSegment_injective.eq_iff, ← Subtype.ext_iff,
      R.scaleSegment_inter_nonempty_iff]

@[simp]
lemma SegmentConfig.scaledCopyGraphIso_apply_val (C : SegmentConfig) (R : Rect2D)
    (hRsq : R.IsSquare) (hRsub : R.toSet ⊆ unitSquare.toSet) (S : C.segments) :
    (C.scaledCopyGraphIso R hRsq hRsub S).1 = R.scaleSegment S.1 := rfl

lemma SegmentConfig.scaledCopy_slopes_eq (C : SegmentConfig) (R : Rect2D)
    (hRsq : R.IsSquare) (hRsub : R.toSet ⊆ unitSquare.toSet) :
    ∀ s, (∃ S ∈ (C.scaledCopy R hRsq hRsub).segments, S.slope = s) ↔
      (∃ S ∈ C.segments, S.slope = s) := by
  intro s
  constructor
  · rintro ⟨S', hS', rfl⟩
    obtain ⟨S, hS, rfl⟩ := SegmentConfig.mem_scaledCopy_segments.mp hS'
    exact ⟨S, hS, (R.slope_scaleSegment_of_isSquare hRsq S).symm⟩
  · rintro ⟨S, hS, rfl⟩
    exact ⟨R.scaleSegment S, SegmentConfig.mem_scaledCopy_segments.mpr ⟨S, hS, rfl⟩,
      R.slope_scaleSegment_of_isSquare hRsq S⟩

lemma SegmentConfig.scaledCopy_cliqueFree_three {C : SegmentConfig} (R : Rect2D)
    (hRsq : R.IsSquare) (hRsub : R.toSet ⊆ unitSquare.toSet)
    (hC : C.graph.CliqueFree 3) :
    (C.scaledCopy R hRsq hRsub).graph.CliqueFree 3 :=
  hC.comap ⟨(C.scaledCopyGraphIso R hRsq hRsub).symm.toCopy⟩

lemma SegmentConfig.scaledCopy_exists_root_lt_xMax {C : SegmentConfig} (R : Rect2D)
    (hRsq : R.IsSquare) (hRsub : R.toSet ⊆ unitSquare.toSet)
    (hroot : ∀ P ∈ C.probes, HasRoot C.segments P) :
    ∀ P' ∈ (C.scaledCopy R hRsq hRsub).probes,
      ∃ c', P'.xMin < c' ∧ c' < R.xMax ∧ IsRoot (C.scaledCopy R hRsq hRsub).segments P' c' := by
  intro P' hP'
  obtain ⟨P, hP, hle, rfl⟩ := SegmentConfig.mem_scaledCopy_probes.mp hP'
  obtain ⟨c, hcmin, hclt1, _, _, hdisj⟩ := (hroot P hP).exists_lt_one (C.probes_isProbe P hP).1
  have hRx : R.xMax ≤ 1 := (Rect2D.bounds_of_subset_unitSquare hRsub).2.1
  have hw := R.width_pos
  set c' : ℝ := R.xMin + R.width * c
  have hc'min : ((R.scaleRect P).rightExtension hle).xMin < c' := by
    simp only [Rect2D.rightExtension_xMin, Rect2D.scaleRect_xMin, c']; nlinarith
  have hc'lt : c' < R.xMax := by simp only [c', Rect2D.width]; nlinarith [R.hx]
  refine ⟨c', hc'min, hc'lt, hc'min, hc'lt.le.trans hRx, fun S' hS' ↦ ?_⟩
  obtain ⟨S, hS, rfl⟩ := SegmentConfig.mem_scaledCopy_segments.mp hS'
  rw [R.toSet_scaleSegment,
    show Set.Icc ((R.scaleRect P).rightExtension hle).xMin c' ×ˢ
        Set.Icc ((R.scaleRect P).rightExtension hle).yMin
          ((R.scaleRect P).rightExtension hle).yMax =
        R.homothety '' (Set.Icc P.xMin c ×ˢ Set.Icc P.yMin P.yMax) from
      (R.image_Icc_prod P.xMin c P.yMin P.yMax).symm]
  exact Set.disjoint_image_of_injective R.homothety_injective (hdisj S hS)

lemma SegmentConfig.scaledCopy_hasRoot {C : SegmentConfig} (R : Rect2D)
    (hRsq : R.IsSquare) (hRsub : R.toSet ⊆ unitSquare.toSet)
    (hroot : ∀ P ∈ C.probes, HasRoot C.segments P) :
    ∀ P' ∈ (C.scaledCopy R hRsq hRsub).probes,
      HasRoot (C.scaledCopy R hRsq hRsub).segments P' := by
  intro P' hP'
  obtain ⟨c', _, _, hrc'⟩ := C.scaledCopy_exists_root_lt_xMax R hRsq hRsub hroot P' hP'
  exact ⟨c', hrc'⟩

lemma SegmentConfig.scaledCopy_probes_nonempty {C : SegmentConfig} (R : Rect2D)
    (hRsq : R.IsSquare) (hRsub : R.toSet ⊆ unitSquare.toSet)
    (h : C.probes.Nonempty) :
    (C.scaledCopy R hRsq hRsub).probes.Nonempty := by
  obtain ⟨P, hP⟩ := h
  have hle : (R.scaleRect P).xMax ≤ 1 :=
    (Rect2D.scaleRect_xMax_of_probe (C.probes_isProbe P hP).1).le.trans
      (Rect2D.bounds_of_subset_unitSquare hRsub).2.1
  exact ⟨(R.scaleRect P).rightExtension hle,
    SegmentConfig.mem_scaledCopy_probes.mpr ⟨P, hP, hle, rfl⟩⟩

lemma SegmentConfig.scaledCopy_segments_subset_R (C : SegmentConfig) (R : Rect2D)
    (hRsq : R.IsSquare) (hRsub : R.toSet ⊆ unitSquare.toSet) :
    ∀ S ∈ (C.scaledCopy R hRsq hRsub).segments, S.toSet ⊆ R.toSet := by
  intro S' hS'
  obtain ⟨S, hS, rfl⟩ := SegmentConfig.mem_scaledCopy_segments.mp hS'
  exact R.scaleSegment_subset_of_subset_unitSquare S (C.segments_subset S hS)

end Configurations

end Papers.arxiv_2309_06072
