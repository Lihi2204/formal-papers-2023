module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: István Porupsánszki, "On edge-girth-regular
   graphs: lower bounds and new families", arXiv:2305.17014, https://arxiv.org/abs/2305.17014.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_17014.EvenLowerBounds
public import PaperLib.Geometry.GeneralizedPolygon.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Type 1 Deleted Generalized Quadrangles and Girth-Eight Edge-Girth-Regular Graphs

This module formalizes the Type 1 incidence graph $\mathcal{C}_q$ obtained from a generalized
quadrangle of order $(q, q)$ by deleting a point $p_0$, all points collinear with $p_0$, and all
lines concurrent with a fixed line $e_0$ incident with $p_0$, establishing its vertex order
$2 q^3$, $q$-regularity, girth $8$, exact $8$-cycle incidence count $(q - 1)^2 ((q - 2)^2 + 1)$,
concrete $W(2)$ instantiation at $q = 2$, and DFJR bipartite lower bound in Lean with standard
Lean axioms.

## Main declarations

- **Deleted generalized quadrangle carriers and Levi graph ($\mathcal{C}_q$)**:
  `Papers.arxiv_2305_17014.GQDeletedPoint`, `Papers.arxiv_2305_17014.GQDeletedLine`,
  `Papers.arxiv_2305_17014.gqDeletedGraph`, `Papers.arxiv_2305_17014.gqDeletedDualGraphIso`,
  `Papers.arxiv_2305_17014.gqDeletedGraphEmbedding`.
- **Vertex counts, $q$-regularity, and girth $8$**:
  `Papers.arxiv_2305_17014.ncard_perp_eq`, `Papers.arxiv_2305_17014.ncard_linePerp_eq`,
  `Papers.arxiv_2305_17014.gqDeletedPoint_natCard`,
  `Papers.arxiv_2305_17014.gqDeletedLine_natCard`,
  `Papers.arxiv_2305_17014.gqDeletedGraph_card`,
  `Papers.arxiv_2305_17014.gqDeletedGraph_isRegularOfDegree`,
  `Papers.arxiv_2305_17014.eight_le_egirth_gqDeletedGraph`,
  `Papers.arxiv_2305_17014.gqDeletedGraph_girth`.
- **Exact $8$-cycle incidence count and edge-girth-regularity**:
  `Papers.arxiv_2305_17014.edgeCycleCount_gqDeletedGraph`,
  `Papers.arxiv_2305_17014.isBipartiteEGR_gqDeletedGraph`,
  `Papers.arxiv_2305_17014.exists_bipartiteEGR_of_generalizedQuadrangle`,
  `Papers.arxiv_2305_17014.exists_egr_of_generalizedQuadrangle`,
  `Papers.arxiv_2305_17014.hasPolygonOrder_symplecticTwo`,
  `Papers.arxiv_2305_17014.existsBipartiteEGR_sixteen_two_eight_one`.
- **DFJR bipartite lower bound and excess**:
  `Papers.arxiv_2305_17014.dfjr_bipartite_gq_type1_eq`,
  `Papers.arxiv_2305_17014.gq_type1_excess_eq`,
  `Papers.arxiv_2305_17014.dfjr_bipartite_gq_type1_small_eq`,
  `Papers.arxiv_2305_17014.IsBipartiteEGR.dfjr_gq_type1_le_order`,
  `Papers.arxiv_2305_17014.dfjr_bipartite_gq_type1_le_extremalBipartiteOrder`,
  `Papers.arxiv_2305_17014.extremalBipartiteOrder_gq_type1_bounds`.

## Source correspondence

Corresponds to `main.tex` (`\label{two}`, lines 89–123):
- Lemma 2.4 (`\label{const}`, lines 90–96): `GQDeletedPoint`, `GQDeletedLine`, `gqDeletedGraph`,
  `gqDeletedGraph_card`, `gqDeletedGraph_isRegularOfDegree`, `eight_le_egirth_gqDeletedGraph`,
  `gqDeletedGraph_girth`.
- Theorem 2.5 (lines 97–115): `edgeCycleCount_gqDeletedGraph`, `isBipartiteEGR_gqDeletedGraph`,
  `exists_bipartiteEGR_of_generalizedQuadrangle`, `exists_egr_of_generalizedQuadrangle`,
  `existsBipartiteEGR_sixteen_two_eight_one`.
- Remark 2.7 (lines 119–123): `dfjr_bipartite_gq_type1_eq`, `gq_type1_excess_eq`,
  `dfjr_bipartite_gq_type1_le_extremalBipartiteOrder`, `extremalBipartiteOrder_gq_type1_bounds`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Finset
open SimpleGraph Configuration

namespace Papers.arxiv_2305_17014

/-! ### 1. Deleted Generalized Quadrangle Carriers, Duality, and Levi Graph Embedding -/

section GQDeletedCarriers

/-- Point carrier of the deleted generalized quadrangle $\mathcal{C}_q$ at $p_0$: all points not
collinear with $p_0$ (deleting $p_0$ and all points on every line incident with $p_0$). -/
@[expose]
def GQDeletedPoint (P L : Type*) [Membership P L] (p₀ : P) : Type _ :=
  {p : P // ¬ Configuration.Collinear L p₀ p}

/-- Line carrier of the deleted generalized quadrangle $\mathcal{C}_q$ at $(p_0, e_0)$: all lines
not concurrent with $e_0$ (deleting all lines incident with any point belonging to $e_0$; indexed
by $p_0$ for `Membership` `outParam` synthesis). -/
@[expose]
def GQDeletedLine (P L : Type*) [Membership P L] (_p₀ : P) (e₀ : L) : Type _ :=
  {l : L // ¬ Configuration.Concurrent P e₀ l}

lemma gqDeletedPoint_def (P L : Type*) [Membership P L] (p₀ : P) :
    GQDeletedPoint P L p₀ = {p : P // ¬ Configuration.Collinear L p₀ p} := rfl

lemma gqDeletedLine_def (P L : Type*) [Membership P L] (p₀ : P) (e₀ : L) :
    GQDeletedLine P L p₀ e₀ = {l : L // ¬ Configuration.Concurrent P e₀ l} := rfl

@[ext] lemma GQDeletedPoint.ext {P L : Type*} [Membership P L] {p₀ : P}
    {x y : GQDeletedPoint P L p₀} (h : x.1 = y.1) : x = y := Subtype.ext h

@[ext] lemma GQDeletedLine.ext {P L : Type*} [Membership P L] {p₀ : P} {e₀ : L}
    {x y : GQDeletedLine P L p₀ e₀} (h : x.1 = y.1) : x = y := Subtype.ext h

lemma GQDeletedPoint.val_not_collinear {P L : Type*} [Membership P L] {p₀ : P}
    (p : GQDeletedPoint P L p₀) : ¬ Configuration.Collinear L p₀ p.1 := p.2

lemma GQDeletedLine.val_not_concurrent {P L : Type*} [Membership P L] {p₀ : P} {e₀ : L}
    (l : GQDeletedLine P L p₀ e₀) : ¬ Configuration.Concurrent P e₀ l.1 := l.2

/-- Non-collinearity with `p₀` is equivalent to `p ≠ p₀` and avoiding every line through `p₀`. -/
lemma not_collinear_iff_ne_and_forall_notMem {P L : Type*} [Membership P L]
    [Configuration.IsGeneralizedQuadrangle P L] {p₀ p : P} :
    ¬ Configuration.Collinear L p₀ p ↔ p ≠ p₀ ∧ ∀ l : L, p₀ ∈ l → p ∉ l := by
  rw [Configuration.collinear_iff]
  exact ⟨fun h ↦ ⟨fun heq ↦ h (heq ▸ Configuration.Collinear.refl (L := L) p₀),
    fun l hp₀ hpl ↦ h ⟨l, hp₀, hpl⟩⟩, fun ⟨_, hall⟩ ⟨l, hp₀, hpl⟩ ↦ hall l hp₀ hpl⟩

/-- Non-concurrency with `e₀` is equivalent to avoiding every point incident with `e₀`. -/
lemma not_concurrent_iff_forall_notMem {P L : Type*} [Membership P L] {e₀ l : L} :
    ¬ Configuration.Concurrent P e₀ l ↔ ∀ x : P, x ∈ e₀ → x ∉ l := by
  rw [Configuration.concurrent_iff]
  exact ⟨fun h x hx hxl ↦ h ⟨x, hx, hxl⟩, fun h ⟨x, hx, hxl⟩ ↦ h x hx hxl⟩

instance instDecidableEqGQDeletedPoint {P L : Type*} [Membership P L] {p₀ : P}
    [DecidableEq P] : DecidableEq (GQDeletedPoint P L p₀) := Subtype.instDecidableEq

instance instDecidableEqGQDeletedLine {P L : Type*} [Membership P L] {p₀ : P} {e₀ : L}
    [DecidableEq L] : DecidableEq (GQDeletedLine P L p₀ e₀) := Subtype.instDecidableEq

instance instFiniteGQDeletedPoint {P L : Type*} [Membership P L] (p₀ : P)
    [Finite P] : Finite (GQDeletedPoint P L p₀) := Subtype.finite

instance instFiniteGQDeletedLine {P L : Type*} [Membership P L] (p₀ : P) (e₀ : L)
    [Finite L] : Finite (GQDeletedLine P L p₀ e₀) := Subtype.finite

instance instFintypeGQDeletedPoint {P L : Type*} [Membership P L] (p₀ : P)
    [Fintype P] [Fintype L] [∀ (p : P) (l : L), Decidable (p ∈ l)] :
    Fintype (GQDeletedPoint P L p₀) :=
  have : ∀ p : P, Decidable (¬ Configuration.Collinear L p₀ p) := fun p ↦
    decidable_of_iff (¬ ∃ l : L, p₀ ∈ l ∧ p ∈ l) (not_congr Configuration.collinear_iff.symm)
  Subtype.fintype (fun p : P ↦ ¬ Configuration.Collinear L p₀ p)

instance instFintypeGQDeletedLine {P L : Type*} [Membership P L] (p₀ : P) (e₀ : L)
    [Fintype P] [Fintype L] [∀ (p : P) (l : L), Decidable (p ∈ l)] :
    Fintype (GQDeletedLine P L p₀ e₀) :=
  have : ∀ l : L, Decidable (¬ Configuration.Concurrent P e₀ l) := fun l ↦
    decidable_of_iff (¬ ∃ x : P, x ∈ e₀ ∧ x ∈ l) (not_congr Configuration.concurrent_iff.symm)
  Subtype.fintype (fun l : L ↦ ¬ Configuration.Concurrent P e₀ l)

instance instMembershipGQDeleted (P L : Type*) [Membership P L] (p₀ : P) (e₀ : L) :
    Membership (GQDeletedPoint P L p₀) (GQDeletedLine P L p₀ e₀) := ⟨fun l p ↦ p.1 ∈ l.1⟩

@[simp, grind =]
lemma gqDeleted_mem_iff {P L : Type*} [Membership P L] {p₀ : P} {e₀ : L}
    (p : GQDeletedPoint P L p₀) (l : GQDeletedLine P L p₀ e₀) : p ∈ l ↔ p.1 ∈ l.1 := Iff.rfl

instance instDecidableMemGQDeleted {P L : Type*} [Membership P L] {p₀ : P} {e₀ : L}
    [∀ (p : P) (l : L), Decidable (p ∈ l)]
    (p : GQDeletedPoint P L p₀) (l : GQDeletedLine P L p₀ e₀) : Decidable (p ∈ l) :=
  inferInstanceAs (Decidable (p.1 ∈ l.1))

/-- Levi incidence graph $\mathcal{C}_q$ of the deleted generalized quadrangle at `(p₀, e₀)`. -/
abbrev gqDeletedGraph (P L : Type*) [Membership P L] (p₀ : P) (e₀ : L) :
    SimpleGraph (GQDeletedPoint P L p₀ ⊕ GQDeletedLine P L p₀ e₀) :=
  Configuration.leviGraph (GQDeletedPoint P L p₀) (GQDeletedLine P L p₀ e₀)

lemma gqDeletedGraph_def (P L : Type*) [Membership P L] (p₀ : P) (e₀ : L) :
    gqDeletedGraph P L p₀ e₀ =
      Configuration.leviGraph (GQDeletedPoint P L p₀) (GQDeletedLine P L p₀ e₀) := rfl

instance instPartialLinearGQDeleted {P L : Type*} [Membership P L]
    [Configuration.PartialLinear P L] (p₀ : P) (e₀ : L) :
    Configuration.PartialLinear (GQDeletedPoint P L p₀) (GQDeletedLine P L p₀ e₀) where
  eq_or_eq h₁₁ h₂₁ h₁₂ h₂₂ :=
    (Configuration.PartialLinear.eq_or_eq (P := P) (L := L) h₁₁ h₂₁ h₁₂ h₂₂).imp
      GQDeletedPoint.ext GQDeletedLine.ext

/-- The Levi incidence graph `gqDeletedGraph P L p₀ e₀` is bipartite. -/
theorem isBipartite_gqDeletedGraph (P L : Type*) [Membership P L] (p₀ : P) (e₀ : L) :
    (gqDeletedGraph P L p₀ e₀).IsBipartite := Configuration.isBipartite_leviGraph _ _

/-- Equivalence identifying deleted lines at `(p₀, e₀)` with dual deleted points at `toDual e₀`. -/
def gqDeletedLineEquivDualPoint (P L : Type*) [Membership P L] (p₀ : P) (e₀ : L) :
    GQDeletedLine P L p₀ e₀ ≃
      GQDeletedPoint (Configuration.Dual L) (Configuration.Dual P)
        (Configuration.Dual.toDual e₀) where
  toFun l := ⟨Configuration.Dual.toDual l.1, fun hcol ↦ l.2 hcol⟩
  invFun l := ⟨Configuration.Dual.ofDual l.1, fun ⟨x, hx₁, hx₂⟩ ↦
    l.2 ⟨Configuration.Dual.toDual x, hx₁,
      Configuration.Dual.toDual_ofDual l.1 ▸ Configuration.Dual.mem_toDual.mpr hx₂⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Equivalence identifying deleted points at `p₀` with dual deleted lines at `(e₀, p₀)`. -/
def gqDeletedPointEquivDualLine (P L : Type*) [Membership P L] (p₀ : P) (e₀ : L) :
    GQDeletedPoint P L p₀ ≃
      GQDeletedLine (Configuration.Dual L) (Configuration.Dual P)
        (Configuration.Dual.toDual e₀) (Configuration.Dual.toDual p₀) where
  toFun p := ⟨Configuration.Dual.toDual p.1,
    fun ⟨m, hm₁, hm₂⟩ ↦ p.2 ⟨Configuration.Dual.ofDual m, hm₁, hm₂⟩⟩
  invFun p := ⟨Configuration.Dual.ofDual p.1,
    fun ⟨m, hm₁, hm₂⟩ ↦ p.2 ⟨Configuration.Dual.toDual m, hm₁, hm₂⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Graph isomorphism between `gqDeletedGraph P L p₀ e₀` and the dual deleted Levi graph. -/
def gqDeletedDualGraphIso (P L : Type*) [Membership P L] (p₀ : P) (e₀ : L) :
    gqDeletedGraph P L p₀ e₀ ≃g
      gqDeletedGraph (Configuration.Dual L) (Configuration.Dual P)
        (Configuration.Dual.toDual e₀) (Configuration.Dual.toDual p₀) where
  toEquiv := (Equiv.sumComm _ _).trans
    ((gqDeletedLineEquivDualPoint P L p₀ e₀).sumCongr (gqDeletedPointEquivDualLine P L p₀ e₀))
  map_rel_iff' {u v} := by
    rcases u with p | l <;> rcases v with q | m
    · simp
    · exact Iff.rfl
    · exact Iff.rfl
    · simp

/-- Graph embedding of `gqDeletedGraph P L p₀ e₀` into `Configuration.leviGraph P L`. -/
@[expose]
def gqDeletedGraphEmbedding (P L : Type*) [Membership P L] (p₀ : P) (e₀ : L) :
    gqDeletedGraph P L p₀ e₀ ↪g Configuration.leviGraph P L where
  toFun := Sum.map (fun p : GQDeletedPoint P L p₀ ↦ p.1) (fun l : GQDeletedLine P L p₀ e₀ ↦ l.1)
  inj' := by
    rintro (p | l) (q | m) h
    · exact congrArg Sum.inl (GQDeletedPoint.ext (Sum.inl.inj h))
    · cases h
    · cases h
    · exact congrArg Sum.inr (GQDeletedLine.ext (Sum.inr.inj h))
  map_rel_iff' {u v} := by rcases u with p | l <;> rcases v with q | m <;> exact Iff.rfl

@[simp, grind =]
lemma gqDeletedGraphEmbedding_apply_inl {P L : Type*} [Membership P L] {p₀ : P} {e₀ : L}
    (p : GQDeletedPoint P L p₀) :
    gqDeletedGraphEmbedding P L p₀ e₀ (Sum.inl p) = Sum.inl p.1 := rfl

@[simp, grind =]
lemma gqDeletedGraphEmbedding_apply_inr {P L : Type*} [Membership P L] {p₀ : P} {e₀ : L}
    (l : GQDeletedLine P L p₀ e₀) :
    gqDeletedGraphEmbedding P L p₀ e₀ (Sum.inr l) = Sum.inr l.1 := rfl

/-- In any thick generalized quadrangle `(P, L)`, `8 ≤ (gqDeletedGraph P L p₀ e₀).egirth`. -/
theorem eight_le_egirth_gqDeletedGraph {P L : Type*} [Membership P L]
    [Configuration.IsGeneralizedQuadrangle P L] (p₀ : P) (e₀ : L) :
    8 ≤ (gqDeletedGraph P L p₀ e₀).egirth := by
  have hGP : Configuration.IsGeneralizedPolygon P L 4 :=
    Configuration.IsGeneralizedQuadrangle.isGeneralizedPolygon_four
  rw [SimpleGraph.le_egirth]
  intro u c hc
  let f := gqDeletedGraphEmbedding P L p₀ e₀
  have hc' : (c.map f.toHom).IsCycle := hc.map f.injective
  have hle := hc'.egirth_le_length
  rwa [hGP.egirth_leviGraph, SimpleGraph.Walk.length_map] at hle

end GQDeletedCarriers

/-! ### 2. Vertex Cardinalities and $q$-Regularity (Lemma 2.4) -/

section GQDeletedCountingAndRegularity

private lemma fintype_card_ne {α : Type*} [Fintype α] (a : α) [inst : Fintype {x : α // x ≠ a}] :
    Fintype.card {x : α // x ≠ a} = Fintype.card α - 1 := by
  classical
  rw [Subsingleton.elim inst (Subtype.fintype (fun x ↦ x ≠ a)), Fintype.card_subtype]
  have h : Finset.univ.filter (fun x : α ↦ x ≠ a) = Finset.univ.erase a := by ext x; simp [and_comm]
  rw [h, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ]

/-- Every generalized quadrangle `(P, L)` of order `(q, q)` satisfies `2 ≤ q`. -/
theorem two_le_order_of_gq (P L : Type*) [Membership P L] {q : ℕ}
    [Configuration.IsGeneralizedQuadrangle P L] [Configuration.HasPolygonOrder P L q q] :
    2 ≤ q := by
  have : Configuration.IsGeneralizedPolygon P L 4 :=
    Configuration.IsGeneralizedQuadrangle.isGeneralizedPolygon_four
  exact Configuration.HasPolygonOrder.two_le_left (P := P) (L := L) (n := 4) (s := q) (t := q)

private lemma finite_points_and_lines_of_gq (P L : Type*) [Membership P L] {q : ℕ}
    [Configuration.IsGeneralizedQuadrangle P L] [Configuration.HasPolygonOrder P L q q] :
    Finite P ∧ Finite L := by
  have : Configuration.IsGeneralizedPolygon P L 4 :=
    Configuration.IsGeneralizedQuadrangle.isGeneralizedPolygon_four
  exact ⟨Configuration.HasPolygonOrder.finite_points (P := P) (L := L) (n := 4) (s := q) (t := q),
    Configuration.HasPolygonOrder.finite_lines (P := P) (L := L) (n := 4) (s := q) (t := q)⟩

variable {P L : Type*} [Membership P L] {q : ℕ}
  [Configuration.IsGeneralizedQuadrangle P L] [Configuration.HasPolygonOrder P L q q]

/-- In a generalized quadrangle of order `(q, q)`, `(perp L p₀).ncard = q ^ 2 + q + 1`. -/
theorem ncard_perp_eq (p₀ : P) :
    (Configuration.perp L p₀).ncard = q ^ 2 + q + 1 := by
  have hGP : Configuration.IsGeneralizedPolygon P L 4 :=
    Configuration.IsGeneralizedQuadrangle.isGeneralizedPolygon_four
  have ⟨hfinP, _⟩ := finite_points_and_lines_of_gq P L (q := q)
  have hS2 : Sum.inl '' {x : P | x ≠ p₀ ∧ Configuration.Collinear L p₀ x} =
      Configuration.leviSphere P L p₀ 2 := by
    ext v; rcases v with x | l
    · simp only [Set.mem_image, Sum.inl.injEq, exists_eq_right, Set.mem_ofPred_eq,
        Configuration.mem_leviSphere_iff]
      refine ⟨fun ⟨hne, m, hp₀m, hxm⟩ ↦ ?_, fun hed ↦ ?_⟩
      · have hle2 : (Configuration.leviGraph P L).edist (Sum.inl p₀) (Sum.inl x) ≤ 2 :=
          (Walk.cons (Configuration.leviGraph_adj_inl_inr.mpr hp₀m)
            (Walk.cons (Configuration.leviGraph_adj_inr_inl.mpr hxm) .nil)).edist_le
        obtain ⟨j, _, hj⟩ := Configuration.exists_mem_leviSphere_even_of_point (L := L) (m := 2)
          p₀ x
        rw [Configuration.mem_leviSphere_iff] at hj
        have hj_le : 2 * j ≤ 2 := Nat.cast_le.mp (hj ▸ hle2)
        have hj_ne0 : j ≠ 0 := fun h0 ↦ by
          rw [h0, Nat.mul_zero, Nat.cast_zero, SimpleGraph.edist_eq_zero_iff] at hj
          exact hne (Sum.inl.inj hj).symm
        simpa [show j = 1 by omega] using hj
      · have hne : x ≠ p₀ := fun h ↦ by
          rw [h, SimpleGraph.edist_self] at hed; exact absurd hed (by decide)
        obtain ⟨w, hw⟩ := SimpleGraph.exists_walk_of_edist_eq_coe hed
        rcases w with _ | ⟨h₁, _ | ⟨h₂, _ | _⟩⟩ <;> simp at hw
        rename_i vm; rcases vm with _ | m
        · exact False.elim h₁
        · exact ⟨hne, m, h₁, h₂⟩
    · simp only [Set.mem_image, reduceCtorEq, and_false, exists_false, false_iff]
      exact fun hl ↦ Nat.not_odd_iff_even.mpr (by decide : Even 2)
        (Configuration.odd_of_inr_mem_leviSphere hl)
  have hcard2 : {x : P | x ≠ p₀ ∧ Configuration.Collinear L p₀ x}.ncard = q * (q + 1) := by
    have h1 := Configuration.ncard_leviSphere_even (P := P) (L := L) (m := 2) (s := q) (t := q) p₀
      (j := 1) le_rfl (by omega)
    rw [← hS2, Set.ncard_image_of_injective _ Sum.inl_injective] at h1
    simpa using h1
  have hunion : ({p₀} : Set P) ∪ {x : P | x ≠ p₀ ∧ Configuration.Collinear L p₀ x} =
      Configuration.perp L p₀ := by
    ext x
    simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq, Configuration.mem_perp_iff]
    exact ⟨fun h ↦ h.elim (fun hx ↦ hx ▸ Configuration.Collinear.refl (L := L) p₀) And.right,
      fun hcol ↦ by by_cases hx : x = p₀; exacts [Or.inl hx, Or.inr ⟨hx, hcol⟩]⟩
  have hdisj : Disjoint ({p₀} : Set P) {x : P | x ≠ p₀ ∧ Configuration.Collinear L p₀ x} :=
    Set.disjoint_singleton_left.mpr fun h ↦ h.1 rfl
  rw [← hunion, Set.ncard_union_eq hdisj (Set.finite_singleton p₀) (Set.toFinite _),
    Set.ncard_singleton, hcard2]; ring

/-- In a generalized quadrangle of order `(q, q)`, `(linePerp P e₀).ncard = q ^ 2 + q + 1`. -/
theorem ncard_linePerp_eq (e₀ : L) :
    (Configuration.linePerp P e₀).ncard = q ^ 2 + q + 1 := by
  have himg : Configuration.Dual.toDual '' Configuration.linePerp P e₀ =
      Configuration.perp (Configuration.Dual P) (Configuration.Dual.toDual e₀) := by
    ext m
    exact ⟨fun ⟨_, hl, hm⟩ ↦ hm ▸ hl,
      fun hm ↦ ⟨Configuration.Dual.ofDual m, hm, Configuration.Dual.toDual_ofDual m⟩⟩
  have h1 := ncard_perp_eq (P := Configuration.Dual L) (L := Configuration.Dual P) (q := q)
    (Configuration.Dual.toDual e₀)
  rwa [← himg, Set.ncard_image_of_injective _ Configuration.Dual.toDual.injective] at h1

/-- In a generalized quadrangle of order `(q, q)`, `GQDeletedPoint P L p₀` has `q ^ 3` points. -/
theorem gqDeletedPoint_natCard (p₀ : P) :
    Nat.card (GQDeletedPoint P L p₀) = q ^ 3 := by
  have hGP : Configuration.IsGeneralizedPolygon P L 4 :=
    Configuration.IsGeneralizedQuadrangle.isGeneralizedPolygon_four
  have ⟨hfinP, _⟩ := finite_points_and_lines_of_gq P L (q := q)
  have htot : Nat.card P = (q + 1) * (1 + q * q) :=
    Configuration.natCard_points_four (P := P) (L := L) (s := q) (t := q)
  have huniv : Configuration.perp L p₀ ∪ {p : P | ¬ Configuration.Collinear L p₀ p} = Set.univ := by
    ext p
    simp only [Set.mem_union, Configuration.mem_perp_iff, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact em _
  have hdisj : Disjoint (Configuration.perp L p₀) {p : P | ¬ Configuration.Collinear L p₀ p} :=
    Set.disjoint_left.mpr fun _ h₁ h₂ ↦ h₂ h₁
  have hsum := Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)
  rw [huniv, Set.ncard_univ, htot, ncard_perp_eq (P := P) (L := L) (q := q) p₀,
    ← Nat.card_coe_set_eq] at hsum
  have hsum' : (q + 1) * (1 + q * q) = (q ^ 2 + q + 1) + Nat.card (GQDeletedPoint P L p₀) := hsum
  have hring : (q + 1) * (1 + q * q) = (q ^ 2 + q + 1) + q ^ 3 := by ring
  omega

/-- In a generalized quadrangle of order `(q, q)`, `GQDeletedLine P L p₀ e₀` has `q ^ 3` lines. -/
theorem gqDeletedLine_natCard (p₀ : P) (e₀ : L) :
    Nat.card (GQDeletedLine P L p₀ e₀) = q ^ 3 := by
  rw [Nat.card_congr (gqDeletedLineEquivDualPoint P L p₀ e₀)]
  exact gqDeletedPoint_natCard (P := Configuration.Dual L) (L := Configuration.Dual P) (q := q)
    (Configuration.Dual.toDual e₀)

/-- The Levi incidence graph `gqDeletedGraph P L p₀ e₀` has `2 * q ^ 3` vertices. -/
theorem gqDeletedGraph_card (p₀ : P) (e₀ : L)
    [Fintype (GQDeletedPoint P L p₀ ⊕ GQDeletedLine P L p₀ e₀)] :
    Fintype.card (GQDeletedPoint P L p₀ ⊕ GQDeletedLine P L p₀ e₀) = 2 * q ^ 3 := by
  have ⟨_, _⟩ := finite_points_and_lines_of_gq P L (q := q)
  rw [← Nat.card_eq_fintype_card, Nat.card_sum,
    gqDeletedPoint_natCard (P := P) (L := L) (q := q) p₀,
    gqDeletedLine_natCard (P := P) (L := L) (q := q) p₀ e₀, two_mul]

/-- When `p₀ ∈ e₀`, every deleted point lies on exactly `q` deleted lines. -/
theorem gqDeleted_lineCount_eq {p₀ : P} {e₀ : L} (hinc : p₀ ∈ e₀)
    (p : GQDeletedPoint P L p₀) :
    Configuration.lineCount (GQDeletedLine P L p₀ e₀) p = q := by
  classical
  have hp_not_e₀ : p.1 ∉ e₀ := fun hp ↦ p.2 ⟨e₀, hinc, hp⟩
  let m₀ : {m : L // p.1 ∈ m} :=
    ⟨Configuration.IsGeneralizedQuadrangle.projLine hp_not_e₀,
      Configuration.IsGeneralizedQuadrangle.mem_projLine hp_not_e₀⟩
  let e : {l : GQDeletedLine P L p₀ e₀ // p ∈ l} ≃ {m : {m : L // p.1 ∈ m} // m ≠ m₀} :=
    { toFun := fun l ↦ ⟨⟨l.1.1, l.2⟩, fun h ↦ l.1.2
        ⟨Configuration.IsGeneralizedQuadrangle.projPoint hp_not_e₀,
          Configuration.IsGeneralizedQuadrangle.projPoint_mem hp_not_e₀,
          (congrArg Subtype.val h).symm ▸
            Configuration.IsGeneralizedQuadrangle.projPoint_mem_projLine hp_not_e₀⟩⟩
      invFun := fun m ↦ ⟨⟨m.1.1, fun ⟨x, hxe₀, hxm⟩ ↦ m.2 (Subtype.ext
        (Configuration.IsGeneralizedQuadrangle.projLine_unique hp_not_e₀ m.1.2 hxm hxe₀))⟩, m.1.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have : Finite {m : L // p.1 ∈ m} :=
    Configuration.IsPointRegular.finite_linesThrough (L := L) (r := q + 1) p.1
  cases nonempty_fintype {m : L // p.1 ∈ m}
  have hlcnt : Configuration.lineCount L p.1 = q + 1 :=
    Configuration.IsPointRegular.lineCount_eq (L := L) (r := q + 1) p.1
  rw [Configuration.lineCount, Nat.card_congr e, Nat.card_eq_fintype_card, fintype_card_ne m₀,
    ← Nat.card_eq_fintype_card, ← Configuration.lineCount, hlcnt]; omega

/-- When `p₀ ∈ e₀`, every deleted line contains exactly `q` deleted points. -/
theorem gqDeleted_pointCount_eq {p₀ : P} {e₀ : L} (hinc : p₀ ∈ e₀)
    (l : GQDeletedLine P L p₀ e₀) :
    Configuration.pointCount (GQDeletedPoint P L p₀) l = q := by
  let e : {p : GQDeletedPoint P L p₀ // p ∈ l} ≃
      {m : GQDeletedLine (Configuration.Dual L) (Configuration.Dual P)
        (Configuration.Dual.toDual e₀) (Configuration.Dual.toDual p₀) //
        gqDeletedLineEquivDualPoint P L p₀ e₀ l ∈ m} :=
    { toFun := fun p ↦ ⟨gqDeletedPointEquivDualLine P L p₀ e₀ p.1, p.2⟩
      invFun := fun m ↦ ⟨(gqDeletedPointEquivDualLine P L p₀ e₀).symm m.1, m.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Configuration.pointCount, Nat.card_congr e, ← Configuration.lineCount]
  exact gqDeleted_lineCount_eq (P := Configuration.Dual L) (L := Configuration.Dual P) (q := q)
    (p₀ := Configuration.Dual.toDual e₀) (e₀ := Configuration.Dual.toDual p₀) hinc
    (gqDeletedLineEquivDualPoint P L p₀ e₀ l)

/-- When `p₀ ∈ e₀`, `gqDeletedGraph P L p₀ e₀` is `q`-regular. -/
theorem gqDeletedGraph_isRegularOfDegree {p₀ : P} {e₀ : L} (hinc : p₀ ∈ e₀)
    [(gqDeletedGraph P L p₀ e₀).LocallyFinite] :
    (gqDeletedGraph P L p₀ e₀).IsRegularOfDegree q := by
  rw [Configuration.isRegularOfDegree_leviGraph_iff, Configuration.isSymmetricConfig_iff]
  refine ⟨⟨fun p ↦ ?_, gqDeleted_lineCount_eq (q := q) hinc⟩,
    fun l ↦ ?_, gqDeleted_pointCount_eq (q := q) hinc⟩
  · have : Finite ((gqDeletedGraph P L p₀ e₀).neighborSet (Sum.inl p)) :=
      @Fintype.finite _ inferInstance
    exact Finite.of_equiv _ (Configuration.leviGraphNeighborInlEquiv p)
  · have : Finite ((gqDeletedGraph P L p₀ e₀).neighborSet (Sum.inr l)) :=
      @Fintype.finite _ inferInstance
    exact Finite.of_equiv _ (Configuration.leviGraphNeighborInrEquiv l)

end GQDeletedCountingAndRegularity

/-! ### 3. Exact $8$-Cycle Incidence Count and Theorem 2.5 -/

section OctagonWalkBijection

private lemma isCycle_eq_of_ofWalk_eq_of_snd_eq {V : Type*}
    {G : SimpleGraph V} {u : V} {c₁ c₂ : G.Walk u u} (hc₁ : c₁.IsCycle) (hc₂ : c₂.IsCycle)
    (hsnd : c₁.snd = c₂.snd) (hof : SimpleCycle.ofWalk c₁ hc₁ = SimpleCycle.ofWalk c₂ hc₂) :
    c₁ = c₂ := by
  classical
  obtain ⟨hw, hc₂_eq⟩ := (SimpleCycle.ofWalk_eq_ofWalk_iff c₁ hc₁ c₂ hc₂).mp hof
  have hrot : c₁.rotate u hw = c₁ := by cases c₁ <;> simp [Walk.rotate]
  rw [hrot] at hc₂_eq
  rcases hc₂_eq with rfl | rfl
  · rfl
  · exfalso
    have hpen : c₁.reverse.snd = c₁.penultimate := by
      cases c₁ with
      | nil => exact (hc₁.ne_nil rfl).elim
      | cons _ _ => exact Walk.snd_reverse _
    exact hc₁.snd_ne_penultimate (hsnd.trans hpen)

private lemma isCycle_of_length_le_egirth {V : Type*} {G : SimpleGraph V} {u : V}
    {w : G.Walk u u} (hpos : 0 < w.length) (hle : (w.length : ℕ∞) ≤ G.egirth)
    (hno_back : ∀ i, i + 2 ≤ w.length → w.getVert i ≠ w.getVert (i + 2))
    (hfirst_last : w.snd ≠ w.penultimate) : w.IsCycle := by
  obtain ⟨_, c, hc, hcl⟩ := exists_isCycle_le_of_no_backtrack w hpos hno_back
  exact isCycle_of_length_eq_egirth
    (le_antisymm hle (hc.egirth_le_length.trans (Nat.cast_le.mpr hcl))) hno_back hfirst_last

private lemma isCycle_no_backtrack {V : Type*} {G : SimpleGraph V} {u : V} {c : G.Walk u u}
    (hc : c.IsCycle) : ∀ i, i + 2 ≤ c.length → c.getVert i ≠ c.getVert (i + 2) := by
  intro i hi heq
  have h3 : 3 ≤ c.length := hc.three_le_length
  have hnd : c.support.tail.Nodup := hc.support_nodup
  have hlen_t : c.support.tail.length = c.length := by
    rw [List.length_tail, Walk.length_support]; omega
  have htail_eq : ∀ m, m + 1 ≤ c.length →
      ∀ (hm : m < c.support.tail.length), c.support.tail[m]'hm = c.getVert (m + 1) := by
    intro m hml hm; rw [List.getElem_tail, ← Walk.getVert_eq_support_getElem c hml]
  cases i with
  | zero =>
    obtain ⟨m, hm_eq⟩ : ∃ m, c.length = m + 1 := ⟨c.length - 1, by omega⟩
    have h0 : c.getVert 0 = c.getVert (m + 1) := by
      rw [← hm_eq, Walk.getVert_zero, Walk.getVert_length]
    have helem : c.support.tail[m]'(by omega) = c.support.tail[1]'(by omega) :=
      (htail_eq m (by omega) (by omega)).trans
        (h0.symm.trans (heq.trans (htail_eq 1 (by omega) (by omega)).symm))
    have := hnd.getElem_inj_iff.mp helem; omega
  | succ k =>
    have helem : c.support.tail[k]'(by omega) = c.support.tail[k + 2]'(by omega) :=
      (htail_eq k (by omega) (by omega)).trans
        (heq.trans (htail_eq (k + 2) (by omega) (by omega)).symm)
    have := hnd.getElem_inj_iff.mp helem; omega

private lemma walk_length_eight_eq {V : Type*} {G : SimpleGraph V} {u : V} (w : G.Walk u u)
    (hw : w.length = 8) :
    ∃ v₁ v₂ v₃ v₄ v₅ v₆ v₇,
      ∃ (h₁ : G.Adj u v₁) (h₂ : G.Adj v₁ v₂) (h₃ : G.Adj v₂ v₃) (h₄ : G.Adj v₃ v₄)
        (h₅ : G.Adj v₄ v₅) (h₆ : G.Adj v₅ v₆) (h₇ : G.Adj v₆ v₇) (h₈ : G.Adj v₇ u),
      w = Walk.cons h₁ (Walk.cons h₂ (Walk.cons h₃ (Walk.cons h₄
        (Walk.cons h₅ (Walk.cons h₆ (Walk.cons h₇ (Walk.cons h₈ .nil))))))) := by
  rcases w with _ | ⟨h₁, _ | ⟨h₂, _ | ⟨h₃, _ | ⟨h₄, _ | ⟨h₅, _ | ⟨h₆, _ | ⟨h₇, _ | ⟨h₈,
    _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> try (simp at hw; done)
  exact ⟨_, _, _, _, _, _, _, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, rfl⟩

private def IsValidOctagonTuple {P L : Type*} [Membership P L] {p₀ : P} {e₀ : L}
    (l₁ : GQDeletedLine P L p₀ e₀) (p₂ : GQDeletedPoint P L p₀)
    (t : GQDeletedLine P L p₀ e₀ × GQDeletedPoint P L p₀ × GQDeletedLine P L p₀ e₀ ×
      GQDeletedPoint P L p₀ × GQDeletedLine P L p₀ e₀ × GQDeletedPoint P L p₀) : Prop :=
  let (l₃, p₄, l₅, p₆, l₇, p₈) := t
  p₂ ∈ l₃ ∧ p₄ ∈ l₃ ∧ p₄ ∈ l₅ ∧ p₆ ∈ l₅ ∧ p₆ ∈ l₇ ∧ p₈ ∈ l₇ ∧ p₈ ∈ l₁ ∧
    l₃ ≠ l₁ ∧ p₄ ≠ p₂ ∧ l₅ ≠ l₃ ∧ p₆ ≠ p₄ ∧ l₇ ≠ l₅ ∧ p₈ ≠ p₆ ∧ l₁ ≠ l₇ ∧ p₂ ≠ p₈

private def mkOctagonWalk {P L : Type*} [Membership P L] {p₀ : P} {e₀ : L}
    {l₁ : GQDeletedLine P L p₀ e₀} {p₂ : GQDeletedPoint P L p₀} (hp₂l₁ : p₂ ∈ l₁)
    {t : GQDeletedLine P L p₀ e₀ × GQDeletedPoint P L p₀ × GQDeletedLine P L p₀ e₀ ×
      GQDeletedPoint P L p₀ × GQDeletedLine P L p₀ e₀ × GQDeletedPoint P L p₀}
    (ht : IsValidOctagonTuple l₁ p₂ t) :
    (gqDeletedGraph P L p₀ e₀).Walk (Sum.inr l₁) (Sum.inr l₁) :=
  Walk.cons (Configuration.leviGraph_adj_inr_inl.mpr hp₂l₁)
    (Walk.cons (Configuration.leviGraph_adj_inl_inr.mpr ht.1)
      (Walk.cons (Configuration.leviGraph_adj_inr_inl.mpr ht.2.1)
        (Walk.cons (Configuration.leviGraph_adj_inl_inr.mpr ht.2.2.1)
          (Walk.cons (Configuration.leviGraph_adj_inr_inl.mpr ht.2.2.2.1)
            (Walk.cons (Configuration.leviGraph_adj_inl_inr.mpr ht.2.2.2.2.1)
              (Walk.cons (Configuration.leviGraph_adj_inr_inl.mpr ht.2.2.2.2.2.1)
                (Walk.cons (Configuration.leviGraph_adj_inl_inr.mpr ht.2.2.2.2.2.2.1) .nil)))))))

private lemma isCycle_mkOctagonWalk {P L : Type*} [Membership P L]
    [Configuration.IsGeneralizedQuadrangle P L] {p₀ : P} {e₀ : L}
    {l₁ : GQDeletedLine P L p₀ e₀} {p₂ : GQDeletedPoint P L p₀} (hp₂l₁ : p₂ ∈ l₁)
    {t : GQDeletedLine P L p₀ e₀ × GQDeletedPoint P L p₀ × GQDeletedLine P L p₀ e₀ ×
      GQDeletedPoint P L p₀ × GQDeletedLine P L p₀ e₀ × GQDeletedPoint P L p₀}
    (ht : IsValidOctagonTuple l₁ p₂ t) : (mkOctagonWalk hp₂l₁ ht).IsCycle := by
  rcases t with ⟨l₃, p₄, l₅, p₆, l₇, p₈⟩
  obtain ⟨_, _, _, _, _, _, _, hl₃₁, hp₄₂, hl₅₃, hp₆₄, hl₇₅, hp₈₆, hl₁₇, hp₂₈⟩ := ht
  refine isCycle_of_length_le_egirth (by simp [mkOctagonWalk])
    (by simpa [mkOctagonWalk] using eight_le_egirth_gqDeletedGraph p₀ e₀) ?_
    (fun h ↦ hp₂₈ (Sum.inl.inj h))
  intro i hi
  have hi_le : i ≤ 6 := by
    simp only [mkOctagonWalk, Walk.length_cons, Walk.length_nil] at hi; omega
  rcases i with _ | _ | _ | _ | _ | _ | _ | i
  · exact fun h ↦ hl₃₁ (Sum.inr.inj h).symm
  · exact fun h ↦ hp₄₂ (Sum.inl.inj h).symm
  · exact fun h ↦ hl₅₃ (Sum.inr.inj h).symm
  · exact fun h ↦ hp₆₄ (Sum.inl.inj h).symm
  · exact fun h ↦ hl₇₅ (Sum.inr.inj h).symm
  · exact fun h ↦ hp₈₆ (Sum.inl.inj h).symm
  · exact fun h ↦ hl₁₇ (Sum.inr.inj h).symm
  · omega

private lemma edgeCycleCount_gqDeleted_eq_card_tuples {P L : Type*} [Membership P L]
    [Configuration.IsGeneralizedQuadrangle P L] {p₀ : P} {e₀ : L}
    [Fintype (GQDeletedPoint P L p₀)] [Fintype (GQDeletedLine P L p₀ e₀)]
    (l₁ : GQDeletedLine P L p₀ e₀) (p₂ : GQDeletedPoint P L p₀) (hp₂l₁ : p₂ ∈ l₁) :
    edgeCycleCount (gqDeletedGraph P L p₀ e₀) 8 s(Sum.inl p₂, Sum.inr l₁) =
      (@Finset.filter _ (IsValidOctagonTuple l₁ p₂) (Classical.decPred _) Finset.univ).card := by
  classical
  let G := gqDeletedGraph P L p₀ e₀
  let S := (@Finset.filter _ (IsValidOctagonTuple l₁ p₂) (Classical.decPred _) Finset.univ)
  rw [edgeCycleCount_eq_card_filter]
  let fwd : ∀ t ∈ S, SimpleCycle G := fun t ht ↦
    SimpleCycle.ofWalk (mkOctagonWalk hp₂l₁ (Finset.mem_filter.mp ht).2)
      (isCycle_mkOctagonWalk hp₂l₁ (Finset.mem_filter.mp ht).2)
  symm
  refine Finset.card_bij fwd ?_ ?_ ?_
  · intro t ht
    rw [Finset.mem_filter, mem_cyclesOfLength, SimpleCycle.length_ofWalk,
      SimpleCycle.mem_edges_ofWalk_iff]
    exact ⟨by simp [mkOctagonWalk], by simp [mkOctagonWalk, Sym2.eq_swap]⟩
  · intro t₁ ht₁ t₂ ht₂ heq
    have hwalk := isCycle_eq_of_ofWalk_eq_of_snd_eq
      (isCycle_mkOctagonWalk hp₂l₁ (Finset.mem_filter.mp ht₁).2)
      (isCycle_mkOctagonWalk hp₂l₁ (Finset.mem_filter.mp ht₂).2) rfl heq
    rcases t₁ with ⟨l₃, p₄, l₅, p₆, l₇, p₈⟩; rcases t₂ with ⟨l₃', p₄', l₅', p₆', l₇', p₈'⟩
    have hgv (k : ℕ) := congrArg (fun w : G.Walk (Sum.inr l₁) (Sum.inr l₁) ↦ w.getVert k) hwalk
    have h2 := hgv 2; have h3 := hgv 3; have h4 := hgv 4
    have h5 := hgv 5; have h6 := hgv 6; have h7 := hgv 7
    simp only [mkOctagonWalk, Walk.getVert_cons_succ, Walk.getVert_zero] at h2 h3 h4 h5 h6 h7
    exact Prod.ext (Sum.inr.inj h2) (Prod.ext (Sum.inl.inj h3) (Prod.ext (Sum.inr.inj h4)
      (Prod.ext (Sum.inl.inj h5) (Prod.ext (Sum.inr.inj h6) (Sum.inl.inj h7)))))
  · intro γ hγ
    rw [Finset.mem_filter, mem_cyclesOfLength] at hγ
    obtain ⟨u₀, c₀, hc₀, rfl⟩ := γ.exists_ofWalk_eq
    rw [SimpleCycle.length_ofWalk] at hγ
    have hl₁_mem : Sum.inr l₁ ∈ c₀.support := c₀.mem_support_of_mem_edges
      ((SimpleCycle.mem_edges_ofWalk_iff c₀ hc₀ s(Sum.inl p₂, Sum.inr l₁)).mp hγ.2)
      (Sym2.mem_mk_right _ _)
    let c₁ := c₀.rotate (Sum.inr l₁) hl₁_mem
    have hc₁ : c₁.IsCycle := hc₀.rotate hl₁_mem
    have hc₁l : c₁.length = 8 := (c₀.length_rotate (Sum.inr l₁) hl₁_mem).trans hγ.1
    have he_c₁ : s(Sum.inr l₁, Sum.inl p₂) ∈ c₁.edges := by
      rw [← SimpleCycle.mem_edges_ofWalk_iff c₁ hc₁, SimpleCycle.ofWalk_rotate c₀ hc₀ hl₁_mem]
      exact Sym2.eq_swap ▸ hγ.2
    have hc₁_snd : c₁.snd = Sum.inl p₂ ∨ c₁.penultimate = Sum.inl p₂ := by
      cases hc₁_eq : c₁ with
      | nil => exfalso; rw [hc₁_eq] at hc₁l; simp at hc₁l
      | @cons _ w _ hadj rest =>
        have hrest_path : rest.IsPath := by
          have hpt := hc₁.isPath_tail; rw [hc₁_eq] at hpt; simpa using hpt
        have hmem' : s(Sum.inr l₁, Sum.inl p₂) ∈ (Walk.cons hadj rest).edges := hc₁_eq ▸ he_c₁
        rw [Walk.edges_cons, List.mem_cons] at hmem'
        rcases hmem' with he0 | herest
        · left; rw [Walk.snd_cons]
          rcases Sym2.eq_iff.mp he0 with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact h2.symm
          · exact absurd h1 hadj.ne
        · right
          have hrest_nn : ¬ rest.Nil := fun hn ↦ by cases hn; simp at herest
          exact (Walk.penultimate_cons_of_not_nil hadj rest hrest_nn).trans
            (hrest_path.eq_penultimate_of_mem_edges herest).symm
    let c := if c₁.snd = Sum.inl p₂ then c₁ else c₁.reverse
    have hc : c.IsCycle := by dsimp only [c]; split_ifs; exacts [hc₁, hc₁.reverse]
    have hcl : c.length = 8 := by dsimp only [c]; split_ifs <;> simp [hc₁l]
    have hc_snd : c.snd = Sum.inl p₂ := by
      dsimp only [c]; split_ifs with h1
      · exact h1
      · have hsnd_rev : c₁.reverse.snd = c₁.penultimate := by
          cases hc₁_eq : c₁ with
          | nil => exfalso; rw [hc₁_eq] at hc₁l; simp at hc₁l
          | cons _ _ => exact Walk.snd_reverse _
        rw [hsnd_rev]; exact hc₁_snd.resolve_left h1
    have hof : SimpleCycle.ofWalk c hc = SimpleCycle.ofWalk c₀ hc₀ := by
      dsimp only [c]; split_ifs
      · exact SimpleCycle.ofWalk_rotate c₀ hc₀ hl₁_mem
      · rw [SimpleCycle.ofWalk_reverse]; exact SimpleCycle.ofWalk_rotate c₀ hc₀ hl₁_mem
    obtain ⟨v₁, v₂, v₃, v₄, v₅, v₆, v₇, hw₁, hw₂, hw₃, hw₄, hw₅, hw₆, hw₇, hw₈, hc_eq⟩ :=
      walk_length_eight_eq c hcl
    have hv₁_eq : v₁ = Sum.inl p₂ := by rw [hc_eq, Walk.snd_cons] at hc_snd; exact hc_snd
    subst hv₁_eq
    rcases v₂ with _ | l₃; · exact False.elim hw₂
    rcases v₃ with p₄ | _; swap; · exact False.elim hw₃
    rcases v₄ with _ | l₅; · exact False.elim hw₄
    rcases v₅ with p₆ | _; swap; · exact False.elim hw₅
    rcases v₆ with _ | l₇; · exact False.elim hw₆
    rcases v₇ with p₈ | _; swap; · exact False.elim hw₇
    have hnb := isCycle_no_backtrack hc
    have hnb0 := hnb 0 (by omega); have hnb1 := hnb 1 (by omega); have hnb2 := hnb 2 (by omega)
    have hnb3 := hnb 3 (by omega); have hnb4 := hnb 4 (by omega); have hnb5 := hnb 5 (by omega)
    have hnb6 := hnb 6 (by omega); have hsp := hc.snd_ne_penultimate
    rw [hc_eq] at hnb0 hnb1 hnb2 hnb3 hnb4 hnb5 hnb6 hsp
    have hval : IsValidOctagonTuple l₁ p₂ (l₃, p₄, l₅, p₆, l₇, p₈) :=
      ⟨hw₂, hw₃, hw₄, hw₅, hw₆, hw₇, hw₈,
        fun h ↦ hnb0 (congrArg Sum.inr h.symm), fun h ↦ hnb1 (congrArg Sum.inl h.symm),
        fun h ↦ hnb2 (congrArg Sum.inr h.symm), fun h ↦ hnb3 (congrArg Sum.inl h.symm),
        fun h ↦ hnb4 (congrArg Sum.inr h.symm), fun h ↦ hnb5 (congrArg Sum.inl h.symm),
        fun h ↦ hnb6 (congrArg Sum.inr h.symm), fun h ↦ hsp (congrArg Sum.inl h)⟩
    refine ⟨(l₃, p₄, l₅, p₆, l₇, p₈), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hval⟩, ?_⟩
    rw [← hof]; apply SimpleCycle.ext; ext e'
    simp only [fwd, mkOctagonWalk, SimpleCycle.mem_edges_ofWalk_iff, hc_eq,
      Walk.edges_cons, List.mem_cons]

end OctagonWalkBijection

section GQCycleCounting

private lemma card_filter_eq_sum_fiber {α β : Type*} [DecidableEq β]
    (S : Finset α) (T : Finset β) (f : α → β) (hf : ∀ x ∈ S, f x ∈ T) :
    S.card = ∑ b ∈ T, (S.filter fun x ↦ f x = b).card := by
  classical
  rw [← Finset.card_biUnion]
  · congr 1; ext x; simp only [Finset.mem_biUnion, Finset.mem_filter]
    exact ⟨fun hx ↦ ⟨f x, hf x hx, hx, rfl⟩, fun ⟨_, _, hx, _⟩ ↦ hx⟩
  · intro b₁ _ b₂ _ hne
    exact Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦
      hne ((Finset.mem_filter.mp hx₁).2.symm.trans (Finset.mem_filter.mp hx₂).2)

private def IsRelaxedOctagonTuple {P L : Type*} [Membership P L] {p₀ : P} {e₀ : L}
    (l₁ : GQDeletedLine P L p₀ e₀) (p₂ : GQDeletedPoint P L p₀)
    (t : GQDeletedLine P L p₀ e₀ × GQDeletedPoint P L p₀ × GQDeletedLine P L p₀ e₀ ×
      GQDeletedPoint P L p₀ × L × GQDeletedPoint P L p₀) : Prop :=
  let (l₃, p₄, l₅, p₆, l₇, p₈) := t
  p₂ ∈ l₃ ∧ l₃ ≠ l₁ ∧ p₄ ∈ l₃ ∧ p₄ ≠ p₂ ∧ p₄ ∈ l₅ ∧ l₅ ≠ l₃ ∧
    p₆ ∈ l₅ ∧ p₆ ≠ p₄ ∧ p₆.1 ∈ l₇ ∧ p₈.1 ∈ l₇ ∧ p₈ ∈ l₁

section StructuralProjectionLemmas

variable {P L : Type*} [Membership P L] [Configuration.IsGeneralizedQuadrangle P L]

private lemma not_concurrent_of_incident_chain {p q : P} {l₁ l₂ m : L}
    (hpq : p ≠ q) (hl₁₂ : l₁ ≠ l₂) (hml₂ : m ≠ l₂)
    (hpl₁ : p ∈ l₁) (hpl₂ : p ∈ l₂) (hql₂ : q ∈ l₂) (hqm : q ∈ m) :
    ¬ Configuration.Concurrent P m l₁ := by
  have hq_not_l₁ : q ∉ l₁ := fun h ↦
    hl₁₂ (Configuration.PartialLinear.eq_of_ne_point hpq hpl₁ h hpl₂ hql₂)
  have hp_not_m : p ∉ m := fun h ↦
    hml₂ (Configuration.PartialLinear.eq_of_ne_point hpq h hqm hpl₂ hql₂)
  rintro ⟨w, hwm, hwl₁⟩
  exact Configuration.IsGeneralizedQuadrangle.hasNoTriangles p q w l₂ m l₁
    hpq (fun h ↦ hp_not_m (h ▸ hwm)) (fun h ↦ hq_not_l₁ (h ▸ hwl₁))
    hml₂.symm hl₁₂.symm (fun h ↦ hq_not_l₁ (h ▸ hqm)) hpl₂ hql₂ hqm hwm hwl₁ hpl₁

private lemma not_concurrent_of_step {p₀ : P} {e₀ : L}
    {l₁ l₃ l₅ : GQDeletedLine P L p₀ e₀} {p₂ p₄ : GQDeletedPoint P L p₀}
    (hp₂l₁ : p₂ ∈ l₁) (hp₂l₃ : p₂ ∈ l₃) (hl₃₁ : l₃ ≠ l₁)
    (hp₄l₃ : p₄ ∈ l₃) (hp₄₂ : p₄ ≠ p₂) (hp₄l₅ : p₄ ∈ l₅) (hl₅₃ : l₅ ≠ l₃) :
    ¬ Configuration.Concurrent P l₅.1 l₁.1 :=
  not_concurrent_of_incident_chain (fun h ↦ hp₄₂ (GQDeletedPoint.ext h.symm))
    (fun h ↦ hl₃₁ (GQDeletedLine.ext h.symm)) (fun h ↦ hl₅₃ (GQDeletedLine.ext h))
    hp₂l₁ hp₂l₃ hp₄l₃ hp₄l₅

private lemma relaxedOctagon_auto {p₀ : P} {e₀ : L}
    {l₁ : GQDeletedLine P L p₀ e₀} {p₂ : GQDeletedPoint P L p₀} (hp₂l₁ : p₂ ∈ l₁)
    {t : GQDeletedLine P L p₀ e₀ × GQDeletedPoint P L p₀ × GQDeletedLine P L p₀ e₀ ×
      GQDeletedPoint P L p₀ × L × GQDeletedPoint P L p₀}
    (ht : IsRelaxedOctagonTuple l₁ p₂ t) :
    let (_l₃, _p₄, l₅, p₆, l₇, p₈) := t
    ∃ hp₆_not_l₁ : p₆.1 ∉ l₁.1,
      p₈.1 = Configuration.IsGeneralizedQuadrangle.projPoint hp₆_not_l₁ ∧
      l₇ = Configuration.IsGeneralizedQuadrangle.projLine hp₆_not_l₁ ∧
      l₇ ≠ l₅.1 ∧ p₈ ≠ p₆ ∧ l₁.1 ≠ l₇ ∧ p₂ ≠ p₈ := by
  rcases t with ⟨l₃, p₄, l₅, p₆, l₇, p₈⟩
  obtain ⟨hp₂l₃, hl₃₁, hp₄l₃, hp₄₂, hp₄l₅, hl₅₃, hp₆l₅, hp₆₄, hp₆l₇, hp₈l₇, hp₈l₁⟩ := ht
  have hnc := not_concurrent_of_step hp₂l₁ hp₂l₃ hl₃₁ hp₄l₃ hp₄₂ hp₄l₅ hl₅₃
  have hp₆_not_l₁ : p₆.1 ∉ l₁.1 := fun h ↦ hnc ⟨p₆.1, hp₆l₅, h⟩
  have hp₈_eq : p₈.1 = Configuration.IsGeneralizedQuadrangle.projPoint hp₆_not_l₁ :=
    Configuration.IsGeneralizedQuadrangle.projPoint_unique hp₆_not_l₁ hp₈l₁ ⟨l₇, hp₆l₇, hp₈l₇⟩
  have hl₇_eq : l₇ = Configuration.IsGeneralizedQuadrangle.projLine hp₆_not_l₁ :=
    Configuration.IsGeneralizedQuadrangle.projLine_unique hp₆_not_l₁ hp₆l₇ hp₈l₇ hp₈l₁
  have hp₂_not_l₅ : p₂.1 ∉ l₅.1 := fun h ↦ hl₅₃ (GQDeletedLine.ext
    (Configuration.PartialLinear.eq_of_ne_point (fun h' ↦ hp₄₂ (GQDeletedPoint.ext h'))
      hp₄l₅ h hp₄l₃ hp₂l₃))
  refine ⟨hp₆_not_l₁, hp₈_eq, hl₇_eq, fun h ↦ hnc ⟨p₈.1, h ▸ hp₈l₇, hp₈l₁⟩,
    fun h ↦ hp₆_not_l₁ ((congrArg Subtype.val h) ▸ hp₈l₁),
    hl₇_eq ▸ (Configuration.IsGeneralizedQuadrangle.projLine_ne hp₆_not_l₁).symm,
    fun h ↦ hp₆₄ (GQDeletedPoint.ext ?_)⟩
  have hp₂l₇ : p₂.1 ∈ l₇ := (congrArg Subtype.val h) ▸ hp₈l₇
  exact (Configuration.IsGeneralizedQuadrangle.projPoint_unique hp₂_not_l₅ hp₆l₅
    ⟨l₇, hp₂l₇, hp₆l₇⟩).trans
    (Configuration.IsGeneralizedQuadrangle.projPoint_unique hp₂_not_l₅ hp₄l₅
      ⟨l₃.1, hp₂l₃, hp₄l₃⟩).symm

end StructuralProjectionLemmas

section OrderCountingLemmas

variable {P L : Type*} [Membership P L] {q : ℕ}
  [Configuration.IsGeneralizedQuadrangle P L] [Configuration.HasPolygonOrder P L q q]

private lemma card_deletedPointsOn_erase {p₀ : P} {e₀ : L} (hinc : p₀ ∈ e₀)
    [Fintype (GQDeletedPoint P L p₀)] [DecidableEq (GQDeletedPoint P L p₀)]
    (l₁ : GQDeletedLine P L p₀ e₀) [∀ p : GQDeletedPoint P L p₀, Decidable (p ∈ l₁)]
    (p₂ : GQDeletedPoint P L p₀) (hp₂ : p₂ ∈ l₁) :
    (Finset.univ.filter fun p : GQDeletedPoint P L p₀ ↦ p ∈ l₁ ∧ p ≠ p₂).card = q - 1 := by
  have heq : (Finset.univ.filter fun p : GQDeletedPoint P L p₀ ↦ p ∈ l₁ ∧ p ≠ p₂) =
      (Finset.univ.filter fun p : GQDeletedPoint P L p₀ ↦ p ∈ l₁).erase p₂ := by
    ext p; simp [and_comm]
  rw [heq, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp₂⟩),
    ← Fintype.card_subtype, ← Nat.card_eq_fintype_card, ← Configuration.pointCount,
    gqDeleted_pointCount_eq (q := q) hinc l₁]

private lemma card_deletedLinesThrough_erase {p₀ : P} {e₀ : L} (hinc : p₀ ∈ e₀)
    [Fintype (GQDeletedLine P L p₀ e₀)] [DecidableEq (GQDeletedLine P L p₀ e₀)]
    (p₂ : GQDeletedPoint P L p₀) [∀ l : GQDeletedLine P L p₀ e₀, Decidable (p₂ ∈ l)]
    (l₁ : GQDeletedLine P L p₀ e₀) (hp₂ : p₂ ∈ l₁) :
    (Finset.univ.filter fun l : GQDeletedLine P L p₀ e₀ ↦ p₂ ∈ l ∧ l ≠ l₁).card = q - 1 := by
  have heq : (Finset.univ.filter fun l : GQDeletedLine P L p₀ e₀ ↦ p₂ ∈ l ∧ l ≠ l₁) =
      (Finset.univ.filter fun l : GQDeletedLine P L p₀ e₀ ↦ p₂ ∈ l).erase l₁ := by
    ext l; simp [and_comm]
  have hmem : l₁ ∈ Finset.univ.filter fun l : GQDeletedLine P L p₀ e₀ ↦ p₂ ∈ l :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp₂⟩
  rw [heq, Finset.card_erase_of_mem hmem,
    ← Fintype.card_subtype, ← Nat.card_eq_fintype_card, ← Configuration.lineCount,
    gqDeleted_lineCount_eq (q := q) hinc p₂]

omit [Configuration.IsGeneralizedQuadrangle P L] in
private lemma card_pointsOn_sdiff [Fintype P] [DecidableEq P] (m : L)
    [∀ x : P, Decidable (x ∈ m)] (S : Finset P) (hS : ∀ x ∈ S, x ∈ m) :
    ((Finset.univ.filter fun y : P ↦ y ∈ m) \ S).card = (q + 1) - S.card := by
  have hsub : S ⊆ Finset.univ.filter (fun y : P ↦ y ∈ m) := fun x hx ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ x, hS x hx⟩
  have hcard : (Finset.univ.filter fun y : P ↦ y ∈ m).card = q + 1 := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, ← Configuration.pointCount]
    exact Configuration.IsLineRegular.pointCount_eq (P := P) (k := q + 1) m
  rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hcard]

private lemma card_allRelaxedOctagonTuples {p₀ : P} {e₀ : L} (hinc : p₀ ∈ e₀)
    [Fintype L] [Fintype (GQDeletedPoint P L p₀)] [Fintype (GQDeletedLine P L p₀ e₀)]
    (l₁ : GQDeletedLine P L p₀ e₀) (p₂ : GQDeletedPoint P L p₀) (hp₂l₁ : p₂ ∈ l₁) :
    (@Finset.filter _ (IsRelaxedOctagonTuple l₁ p₂) (Classical.decPred _) Finset.univ).card =
      (q - 1) ^ 2 * ((q - 2) ^ 2 + q - 1) := by
  classical
  have ⟨_, _⟩ := finite_points_and_lines_of_gq P L (q := q)
  cases nonempty_fintype P
  have hq2 : 2 ≤ q := two_le_order_of_gq P L (q := q)
  let P' := GQDeletedPoint P L p₀; let L' := GQDeletedLine P L p₀ e₀
  let All := Finset.univ.filter (IsRelaxedOctagonTuple l₁ p₂)
  let L₃_set := Finset.univ.filter fun l₃ : L' ↦ p₂ ∈ l₃ ∧ l₃ ≠ l₁
  let P₄_set (l₃ : L') := Finset.univ.filter fun p₄ : P' ↦ p₄ ∈ l₃ ∧ p₄ ≠ p₂
  let L₅_set (l₃ : L') (p₄ : P') := Finset.univ.filter fun l₅ : L' ↦ p₄ ∈ l₅ ∧ l₅ ≠ l₃
  let Triples : Finset (Σ _ : L', Σ _ : P', L') :=
    L₃_set.sigma fun l₃ ↦ (P₄_set l₃).sigma fun p₄ ↦ L₅_set l₃ p₄
  have hp₀_not_l₁ : p₀ ∉ l₁.1 := fun h ↦ l₁.2 ⟨p₀, hinc, h⟩
  let x₁ : P := Configuration.IsGeneralizedQuadrangle.projPoint hp₀_not_l₁
  let ei : L := Configuration.IsGeneralizedQuadrangle.projLine hp₀_not_l₁
  have hp₀_ei : p₀ ∈ ei := Configuration.IsGeneralizedQuadrangle.mem_projLine hp₀_not_l₁
  have hx₁_ei : x₁ ∈ ei := Configuration.IsGeneralizedQuadrangle.projPoint_mem_projLine hp₀_not_l₁
  have hx₁_l₁ : x₁ ∈ l₁.1 := Configuration.IsGeneralizedQuadrangle.projPoint_mem hp₀_not_l₁
  have hp₀_ne_x₁ : p₀ ≠ x₁ := fun h ↦ hp₀_not_l₁ (h ▸ hx₁_l₁)
  have hei_ne_e₀ : ei ≠ e₀ := fun h ↦ l₁.2 ⟨x₁, h ▸ hx₁_ei, hx₁_l₁⟩
  have hp₂_ne_x₁ : p₂.1 ≠ x₁ := fun h ↦ p₂.2 ⟨ei, hp₀_ei, h ▸ hx₁_ei⟩
  have hfib_triple : ∀ u ∈ Triples,
      (All.filter fun t ↦ (⟨t.1, t.2.1, t.2.2.1⟩ : Σ _ : L', Σ _ : P', L') = u).card =
        if Configuration.Concurrent P ei u.2.2.1 then q - 1 else q - 2 := by
    rintro ⟨l₃, p₄, l₅⟩ hu
    rcases Finset.mem_sigma.mp hu with ⟨hl₃, hu'⟩
    rcases Finset.mem_sigma.mp hu' with ⟨hp₄, hl₅⟩
    obtain ⟨_, hp₂l₃, hl₃₁⟩ := Finset.mem_filter.mp hl₃
    obtain ⟨_, hp₄l₃, hp₄₂⟩ := Finset.mem_filter.mp hp₄
    obtain ⟨_, hp₄l₅, hl₅₃⟩ := Finset.mem_filter.mp hl₅
    have hnc := not_concurrent_of_step hp₂l₁ hp₂l₃ hl₃₁ hp₄l₃ hp₄₂ hp₄l₅ hl₅₃
    have hp₀_not_l₅ : p₀ ∉ l₅.1 := fun h ↦ l₅.2 ⟨p₀, hinc, h⟩
    let x₅ : P := Configuration.IsGeneralizedQuadrangle.projPoint hp₀_not_l₅
    have hx₅_l₅ : x₅ ∈ l₅.1 := Configuration.IsGeneralizedQuadrangle.projPoint_mem hp₀_not_l₅
    have hx₁_not_l₅ : x₁ ∉ l₅.1 := fun h ↦ hnc ⟨x₁, h, hx₁_l₁⟩
    let w₅ : P := Configuration.IsGeneralizedQuadrangle.projPoint hx₁_not_l₅
    have hw₅_l₅ : w₅ ∈ l₅.1 := Configuration.IsGeneralizedQuadrangle.projPoint_mem hx₁_not_l₅
    let Y : Finset P := (Finset.univ.filter fun y : P ↦ y ∈ l₅.1) \ {p₄.1, x₅, w₅}
    have hbij_Y :
        (All.filter fun t ↦ (⟨t.1, t.2.1, t.2.2.1⟩ : Σ _ : L', Σ _ : P', L') = ⟨l₃, p₄, l₅⟩).card =
          Y.card := by
      refine Finset.card_bij (fun t _ ↦ t.2.2.2.1.1) ?_ ?_ ?_
      · rintro ⟨l₃', p₄', l₅', p₆, l₇, p₈⟩ ht
        rcases Finset.mem_filter.mp ht with ⟨hall_t, heq_u⟩
        cases heq_u
        obtain ⟨_, _, _, _, _, _, hp₆l₅, hp₆₄, hp₆l₇, hp₈l₇, hp₈l₁⟩ :=
          (Finset.mem_filter.mp hall_t).2
        rw [Finset.mem_sdiff, Finset.mem_filter]
        refine ⟨⟨Finset.mem_univ _, hp₆l₅⟩, ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        refine ⟨fun h ↦ hp₆₄ (GQDeletedPoint.ext h), fun h ↦ p₆.2
          (h ▸ Configuration.IsGeneralizedQuadrangle.projPoint_collinear hp₀_not_l₅), fun h ↦ ?_⟩
        have hp₆_not_l₁ : p₆.1 ∉ l₁.1 := fun h' ↦ hnc ⟨p₆.1, hp₆l₅, h'⟩
        obtain ⟨m, hx₁m, hw₅m⟩ :=
          Configuration.IsGeneralizedQuadrangle.projPoint_collinear hx₁_not_l₅
        have hp₈_x₁ : p₈.1 = x₁ :=
          (Configuration.IsGeneralizedQuadrangle.projPoint_unique hp₆_not_l₁ hp₈l₁
            ⟨l₇, hp₆l₇, hp₈l₇⟩).trans
            (Configuration.IsGeneralizedQuadrangle.projPoint_unique hp₆_not_l₁ hx₁_l₁
              ⟨m, h ▸ hw₅m, hx₁m⟩).symm
        exact p₈.2 ⟨ei, hp₀_ei, hp₈_x₁ ▸ hx₁_ei⟩
      · rintro ⟨l₃₁', p₄₁', l₅₁', p₆₁, l₇₁, p₈₁⟩ ht₁ ⟨l₃₂', p₄₂', l₅₂', p₆₂, l₇₂, p₈₂⟩ ht₂ hy_eq
        rcases Finset.mem_filter.mp ht₁ with ⟨hall₁, heq₁⟩; cases heq₁
        rcases Finset.mem_filter.mp ht₂ with ⟨hall₂, heq₂⟩; cases heq₂
        have hp₆_eq : p₆₁ = p₆₂ := GQDeletedPoint.ext hy_eq; subst hp₆_eq
        obtain ⟨_, hp₈₁_eq, hl₇₁_eq, -⟩ := relaxedOctagon_auto hp₂l₁ (Finset.mem_filter.mp hall₁).2
        obtain ⟨_, hp₈₂_eq, hl₇₂_eq, -⟩ := relaxedOctagon_auto hp₂l₁ (Finset.mem_filter.mp hall₂).2
        have hp₈_eq : p₈₁ = p₈₂ := GQDeletedPoint.ext (hp₈₁_eq.trans hp₈₂_eq.symm)
        have hl₇_eq : l₇₁ = l₇₂ := hl₇₁_eq.trans hl₇₂_eq.symm
        subst hp₈_eq hl₇_eq; rfl
      · intro y hy
        rw [Finset.mem_sdiff, Finset.mem_filter] at hy
        obtain ⟨⟨_, hyl₅⟩, hy_not⟩ := hy
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy_not
        obtain ⟨hy_p₄, hy_x₅, hy_w₅⟩ := hy_not
        have hy_nc : ¬ Configuration.Collinear L p₀ y := fun hcol ↦
          hy_x₅ (Configuration.IsGeneralizedQuadrangle.projPoint_unique hp₀_not_l₅ hyl₅ hcol)
        have hy_not_l₁ : y ∉ l₁.1 := fun h ↦ hnc ⟨y, hyl₅, h⟩
        let z := Configuration.IsGeneralizedQuadrangle.projPoint hy_not_l₁
        let l₇ := Configuration.IsGeneralizedQuadrangle.projLine hy_not_l₁
        have hz_l₁ : z ∈ l₁.1 := Configuration.IsGeneralizedQuadrangle.projPoint_mem hy_not_l₁
        have hz_nc : ¬ Configuration.Collinear L p₀ z := fun hcol ↦ by
          have hz_x₁ : z = x₁ :=
            Configuration.IsGeneralizedQuadrangle.projPoint_unique hp₀_not_l₁ hz_l₁ hcol
          exact hy_w₅ (Configuration.IsGeneralizedQuadrangle.projPoint_unique hx₁_not_l₅ hyl₅
            ⟨l₇, hz_x₁ ▸ Configuration.IsGeneralizedQuadrangle.projPoint_mem_projLine hy_not_l₁,
              Configuration.IsGeneralizedQuadrangle.mem_projLine hy_not_l₁⟩)
        exact ⟨(l₃, p₄, l₅, ⟨y, hy_nc⟩, l₇, ⟨z, hz_nc⟩), Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp₂l₃, hl₃₁, hp₄l₃, hp₄₂, hp₄l₅, hl₅₃, hyl₅,
            fun h ↦ hy_p₄ (congrArg Subtype.val h),
            Configuration.IsGeneralizedQuadrangle.mem_projLine hy_not_l₁,
            Configuration.IsGeneralizedQuadrangle.projPoint_mem_projLine hy_not_l₁, hz_l₁⟩, rfl⟩,
          rfl⟩
    rw [hbij_Y, card_pointsOn_sdiff (q := q) l₅.1 {p₄.1, x₅, w₅} (fun x hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption)]
    have hp₄_ne_x₅ : p₄.1 ≠ x₅ := fun h ↦ p₄.2
      (h ▸ Configuration.IsGeneralizedQuadrangle.projPoint_collinear hp₀_not_l₅)
    have hp₄_ne_w₅ : p₄.1 ≠ w₅ := fun h ↦ by
      have hp₄_not_l₁ : p₄.1 ∉ l₁.1 := fun h' ↦ hnc ⟨p₄.1, hp₄l₅, h'⟩
      obtain ⟨m, hx₁m, hw₅m⟩ := Configuration.IsGeneralizedQuadrangle.projPoint_collinear hx₁_not_l₅
      exact hp₂_ne_x₁ ((Configuration.IsGeneralizedQuadrangle.projPoint_unique hp₄_not_l₁ hp₂l₁
        ⟨l₃.1, hp₄l₃, hp₂l₃⟩).trans
        (Configuration.IsGeneralizedQuadrangle.projPoint_unique hp₄_not_l₁ hx₁_l₁
          ⟨m, h ▸ hw₅m, hx₁m⟩).symm)
    have hx₅_eq_w₅_iff : x₅ = w₅ ↔ Configuration.Concurrent P ei l₅.1 :=
      ⟨fun hxw ↦ ⟨x₅, Configuration.IsGeneralizedQuadrangle.mem_of_collinear_of_collinear
        hp₀_ne_x₁ hp₀_ei hx₁_ei
        (Configuration.Collinear.symm
          (Configuration.IsGeneralizedQuadrangle.projPoint_collinear hp₀_not_l₅))
        (hxw ▸ Configuration.Collinear.symm
          (Configuration.IsGeneralizedQuadrangle.projPoint_collinear hx₁_not_l₅)), hx₅_l₅⟩,
      fun ⟨z, hzei, hzl₅⟩ ↦
        (Configuration.IsGeneralizedQuadrangle.projPoint_unique hp₀_not_l₅ hzl₅
          ⟨ei, hp₀_ei, hzei⟩).symm.trans
          (Configuration.IsGeneralizedQuadrangle.projPoint_unique hx₁_not_l₅ hzl₅
            ⟨ei, hx₁_ei, hzei⟩)⟩
    split_ifs with hconc
    · have hxw : x₅ = w₅ := hx₅_eq_w₅_iff.mpr hconc
      have hset : ({p₄.1, x₅, w₅} : Finset P) = {p₄.1, x₅} := by rw [hxw]; ext a; simp
      rw [hset, Finset.card_pair hp₄_ne_x₅]; omega
    · rw [Finset.card_insert_of_notMem (by simp [hp₄_ne_x₅, hp₄_ne_w₅]),
        Finset.card_pair (mt hx₅_eq_w₅_iff.mp hconc)]; omega
  have hsum_All := card_filter_eq_sum_fiber All Triples
    (fun t ↦ (⟨t.1, t.2.1, t.2.2.1⟩ : Σ _ : L', Σ _ : P', L'))
    (fun ⟨l₃, p₄, l₅, p₆, l₇, p₈⟩ ht ↦ by
      have hr := (Finset.mem_filter.mp ht).2
      exact Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr.1, hr.2.1⟩,
        Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr.2.2.1, hr.2.2.2.1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr.2.2.2.2.1, hr.2.2.2.2.2.1⟩⟩⟩)
  rw [hsum_All, Finset.sum_congr rfl hfib_triple, Finset.sum_sigma]
  have hsum_l₃ : ∀ l₃ ∈ L₃_set,
      (∑ x ∈ (P₄_set l₃).sigma (L₅_set l₃),
        if Configuration.Concurrent P ei x.2.1 then q - 1 else q - 2) =
      (q - 1) * ((q - 2) ^ 2 + q - 1) := by
    intro l₃ hl₃
    obtain ⟨_, hp₂l₃, hl₃₁⟩ := Finset.mem_filter.mp hl₃
    rw [Finset.sum_sigma]
    have hsum_p₄ : ∀ p₄ ∈ P₄_set l₃,
        (∑ l₅ ∈ L₅_set l₃ p₄, if Configuration.Concurrent P ei l₅.1 then q - 1 else q - 2) =
        (q - 2) ^ 2 + q - 1 := by
      intro p₄ hp₄
      obtain ⟨_, hp₄l₃, _⟩ := Finset.mem_filter.mp hp₄
      have hp₄_not_ei : p₄.1 ∉ ei := fun h ↦ p₄.2 ⟨ei, hp₀_ei, h⟩
      let m_spec : L := Configuration.IsGeneralizedQuadrangle.projLine hp₄_not_ei
      let z_i : P := Configuration.IsGeneralizedQuadrangle.projPoint hp₄_not_ei
      have hm_spec_p₄ : p₄.1 ∈ m_spec :=
        Configuration.IsGeneralizedQuadrangle.mem_projLine hp₄_not_ei
      have hz_i_ei : z_i ∈ ei := Configuration.IsGeneralizedQuadrangle.projPoint_mem hp₄_not_ei
      have hz_i_mspec : z_i ∈ m_spec :=
        Configuration.IsGeneralizedQuadrangle.projPoint_mem_projLine hp₄_not_ei
      have hz_i_ne_p₀ : z_i ≠ p₀ := fun h ↦ p₄.2 ⟨m_spec, h ▸ hz_i_mspec, hm_spec_p₄⟩
      have hm_spec_nc_e₀ : ¬ Configuration.Concurrent P e₀ m_spec := fun ⟨w, hwe₀, hwms⟩ ↦
        not_concurrent_of_incident_chain hz_i_ne_p₀.symm hei_ne_e₀.symm
          (Configuration.IsGeneralizedQuadrangle.projLine_ne hp₄_not_ei)
          hinc hp₀_ei hz_i_ei hz_i_mspec ⟨w, hwms, hwe₀⟩
      have hl₃_nc_ei : ¬ Configuration.Concurrent P ei l₃.1 := fun ⟨w, hwei, hwl₃⟩ ↦
        not_concurrent_of_incident_chain hp₂_ne_x₁.symm
          (Configuration.IsGeneralizedQuadrangle.projLine_ne hp₀_not_l₁)
          (fun h ↦ hl₃₁ (GQDeletedLine.ext h)) hx₁_ei hx₁_l₁ hp₂l₁ hp₂l₃ ⟨w, hwl₃, hwei⟩
      let l₅_spec : L' := ⟨m_spec, hm_spec_nc_e₀⟩
      have hl₅_spec_mem : l₅_spec ∈ L₅_set l₃ p₄ := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hm_spec_p₄,
          fun h ↦ hl₃_nc_ei ⟨z_i, hz_i_ei, (congrArg Subtype.val h) ▸ hz_i_mspec⟩⟩
      rw [← Finset.add_sum_erase _ _ hl₅_spec_mem,
        ite_eq_left_iff.mpr (fun hnot : ¬ Configuration.Concurrent P ei l₅_spec.1 ↦
          (hnot ⟨z_i, hz_i_ei, hz_i_mspec⟩).elim)]
      have htail : ∑ x ∈ (L₅_set l₃ p₄).erase l₅_spec,
          (if Configuration.Concurrent P ei x.1 then q - 1 else q - 2) =
          ((L₅_set l₃ p₄).erase l₅_spec).card * (q - 2) := by
        rw [Finset.sum_congr rfl (fun x hx ↦ ?_), Finset.sum_const, smul_eq_mul]
        rcases Finset.mem_erase.mp hx with ⟨hne, hxL₅⟩
        exact ite_eq_right_iff.mpr fun ⟨w, hwei, hwx⟩ ↦ (hne (GQDeletedLine.ext
          (Configuration.IsGeneralizedQuadrangle.projLine_unique hp₄_not_ei
            (Finset.mem_filter.mp hxL₅).2.1 hwx hwei))).elim
      rw [htail, Finset.card_erase_of_mem hl₅_spec_mem,
        card_deletedLinesThrough_erase (q := q) hinc p₄ l₃ hp₄l₃,
        show q - 1 - 1 = q - 2 by omega, ← sq]; omega
    rw [Finset.sum_congr rfl hsum_p₄, Finset.sum_const,
      card_deletedPointsOn_erase (q := q) hinc l₃ p₂ hp₂l₃, smul_eq_mul]
  rw [Finset.sum_congr rfl hsum_l₃, Finset.sum_const,
    card_deletedLinesThrough_erase (q := q) hinc p₂ l₁ hp₂l₁, smul_eq_mul, ← mul_assoc, ← sq]

private lemma card_badRelaxedOctagonTuples {p₀ : P} {e₀ : L} (hinc : p₀ ∈ e₀)
    [Fintype L] [Fintype (GQDeletedPoint P L p₀)] [Fintype (GQDeletedLine P L p₀ e₀)]
    (l₁ : GQDeletedLine P L p₀ e₀) (p₂ : GQDeletedPoint P L p₀) (hp₂l₁ : p₂ ∈ l₁) :
    ((@Finset.filter _ (IsRelaxedOctagonTuple l₁ p₂) (Classical.decPred _) Finset.univ).filter
      (fun t ↦ @decide (Configuration.Concurrent P e₀ t.2.2.2.2.1)
        (Classical.propDecidable _))).card = (q - 1) ^ 2 * (q - 2) := by
  classical
  have ⟨_, _⟩ := finite_points_and_lines_of_gq P L (q := q)
  cases nonempty_fintype P
  let P' := GQDeletedPoint P L p₀; let L' := GQDeletedLine P L p₀ e₀
  let All := (@Finset.filter _ (IsRelaxedOctagonTuple l₁ p₂) (Classical.decPred _) Finset.univ)
  let Bad := All.filter
    (fun t ↦ @decide (Configuration.Concurrent P e₀ t.2.2.2.2.1) (Classical.propDecidable _))
  let L₃_set := Finset.univ.filter fun l₃ : L' ↦ p₂ ∈ l₃ ∧ l₃ ≠ l₁
  let P₈_set := Finset.univ.filter fun p₈ : P' ↦ p₈ ∈ l₁ ∧ p₈ ≠ p₂
  let Base := L₃_set ×ˢ P₈_set
  have hBase_in : ∀ t ∈ Bad, (t.1, t.2.2.2.2.2) ∈ Base := fun t ht ↦ by
    have ht_rel := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2
    obtain ⟨_, _, _, _, _, _, h28⟩ := relaxedOctagon_auto hp₂l₁ ht_rel
    exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht_rel.1, ht_rel.2.1⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht_rel.2.2.2.2.2.2.2.2.2.2, h28.symm⟩⟩
  rw [card_filter_eq_sum_fiber Bad Base (fun t ↦ (t.1, t.2.2.2.2.2)) hBase_in]
  have hfib_bad : ∀ b ∈ Base, (Bad.filter fun t ↦ (t.1, t.2.2.2.2.2) = b).card = q - 2 := by
    rintro ⟨l₃, p₈⟩ hb
    rcases Finset.mem_product.mp hb with ⟨hl₃_mem, hp₈_mem⟩
    obtain ⟨_, hp₂l₃, hl₃₁⟩ := Finset.mem_filter.mp hl₃_mem
    obtain ⟨_, hp₈l₁, hp₈₂⟩ := Finset.mem_filter.mp hp₈_mem
    have hp₈_not_e₀ : p₈.1 ∉ e₀ := fun h ↦ p₈.2 ⟨e₀, hinc, h⟩
    let l₇_bad : L := Configuration.IsGeneralizedQuadrangle.projLine hp₈_not_e₀
    let x₇ : P := Configuration.IsGeneralizedQuadrangle.projPoint hp₈_not_e₀
    have hp₈_l₇ : p₈.1 ∈ l₇_bad := Configuration.IsGeneralizedQuadrangle.mem_projLine hp₈_not_e₀
    have hx₇_e₀ : x₇ ∈ e₀ := Configuration.IsGeneralizedQuadrangle.projPoint_mem hp₈_not_e₀
    have hx₇_l₇ : x₇ ∈ l₇_bad :=
      Configuration.IsGeneralizedQuadrangle.projPoint_mem_projLine hp₈_not_e₀
    have hx₇_ne_p₀ : x₇ ≠ p₀ := fun h ↦ p₈.2 ⟨l₇_bad, h ▸ hx₇_l₇, hp₈_l₇⟩
    have hp₀_not_l₇ : p₀ ∉ l₇_bad := fun h ↦ hp₈_not_e₀
      (Configuration.PartialLinear.eq_of_ne_point hx₇_ne_p₀ hx₇_l₇ h hx₇_e₀ hinc ▸ hp₈_l₇)
    have hl₇_ne_l₁ : l₇_bad ≠ l₁.1 := fun h ↦ l₁.2 ⟨x₇, hx₇_e₀, h ▸ hx₇_l₇⟩
    have hl₇_nc_l₃ : ¬ Configuration.Concurrent P l₇_bad l₃.1 :=
      not_concurrent_of_incident_chain (fun h ↦ hp₈₂ (GQDeletedPoint.ext h.symm))
        (fun h ↦ hl₃₁ (GQDeletedLine.ext h)) hl₇_ne_l₁ hp₂l₃ hp₂l₁ hp₈l₁ hp₈_l₇
    have hp₀_not_l₃ : p₀ ∉ l₃.1 := fun h ↦ l₃.2 ⟨p₀, hinc, h⟩
    let x₃ : P := Configuration.IsGeneralizedQuadrangle.projPoint hp₀_not_l₃
    let ej : L := Configuration.IsGeneralizedQuadrangle.projLine hp₀_not_l₃
    have hx₃_l₃ : x₃ ∈ l₃.1 := Configuration.IsGeneralizedQuadrangle.projPoint_mem hp₀_not_l₃
    have hp₀_ej : p₀ ∈ ej := Configuration.IsGeneralizedQuadrangle.mem_projLine hp₀_not_l₃
    have hx₃_ej : x₃ ∈ ej := Configuration.IsGeneralizedQuadrangle.projPoint_mem_projLine hp₀_not_l₃
    have hx₃_not_l₇ : x₃ ∉ l₇_bad := fun h ↦ hl₇_nc_l₃ ⟨x₃, h, hx₃_l₃⟩
    let w₇ : P := Configuration.IsGeneralizedQuadrangle.projPoint hx₃_not_l₇
    have hw₇_l₇ : w₇ ∈ l₇_bad := Configuration.IsGeneralizedQuadrangle.projPoint_mem hx₃_not_l₇
    let Y_bad : Finset P := (Finset.univ.filter fun y : P ↦ y ∈ l₇_bad) \ {p₈.1, x₇, w₇}
    have hbij_bad : (Bad.filter fun t ↦ (t.1, t.2.2.2.2.2) = (l₃, p₈)).card = Y_bad.card := by
      refine Finset.card_bij (fun t _ ↦ t.2.2.2.1.1) ?_ ?_ ?_
      · rintro ⟨l₃', p₄, l₅, p₆, l₇, p₈'⟩ ht
        rcases Finset.mem_filter.mp ht with ⟨hbad_t, heq_b⟩
        rcases Prod.mk.inj heq_b.symm with ⟨rfl, rfl⟩
        rcases Finset.mem_filter.mp hbad_t with ⟨hall_t, hconc_dec⟩
        have ht_rel : IsRelaxedOctagonTuple l₁ p₂ (l₃, p₄, l₅, p₆, l₇, p₈) :=
          (Finset.mem_filter.mp hall_t).2
        obtain ⟨_, _, _, _, hp₈₆, -⟩ := relaxedOctagon_auto hp₂l₁ ht_rel
        obtain ⟨_, _, hp₄l₃, _, hp₄l₅, _, hp₆l₅, _, hp₆l₇, hp₈l₇, _⟩ := ht_rel
        rcases of_decide_eq_true hconc_dec with ⟨z, hze₀, hzl₇⟩
        have hl₇_eq : l₇ = l₇_bad :=
          Configuration.IsGeneralizedQuadrangle.projLine_unique hp₈_not_e₀ hp₈l₇ hzl₇ hze₀
        have hp₆_l₇bad : p₆.1 ∈ l₇_bad := hl₇_eq ▸ hp₆l₇
        rw [Finset.mem_sdiff, Finset.mem_filter]
        refine ⟨⟨Finset.mem_univ _, hp₆_l₇bad⟩, ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        refine ⟨fun h ↦ hp₈₆ (GQDeletedPoint.ext h.symm),
          fun h ↦ p₆.2 ⟨e₀, hinc, h ▸ hx₇_e₀⟩, fun h ↦ ?_⟩
        have hp₆_not_l₃ : p₆.1 ∉ l₃.1 := fun h' ↦ hl₇_nc_l₃ ⟨p₆.1, hp₆_l₇bad, h'⟩
        obtain ⟨k, hx₃k, hw₇k⟩ :=
          Configuration.IsGeneralizedQuadrangle.projPoint_collinear hx₃_not_l₇
        have hp₄_x₃ : p₄.1 = x₃ :=
          (Configuration.IsGeneralizedQuadrangle.projPoint_unique hp₆_not_l₃ hp₄l₃
            ⟨l₅.1, hp₆l₅, hp₄l₅⟩).trans
            (Configuration.IsGeneralizedQuadrangle.projPoint_unique hp₆_not_l₃ hx₃_l₃
              ⟨k, h ▸ hw₇k, hx₃k⟩).symm
        exact p₄.2 ⟨ej, hp₀_ej, hp₄_x₃ ▸ hx₃_ej⟩
      · rintro ⟨l₃₁', p₄₁, l₅₁, p₆₁, l₇₁, p₈₁'⟩ ht₁ ⟨l₃₂', p₄₂, l₅₂, p₆₂, l₇₂, p₈₂'⟩ ht₂ hy_eq
        rcases Finset.mem_filter.mp ht₁ with ⟨hbad₁, heq₁⟩
        rcases Finset.mem_filter.mp ht₂ with ⟨hbad₂, heq₂⟩
        rcases Prod.mk.inj heq₁.symm with ⟨rfl, rfl⟩
        rcases Prod.mk.inj heq₂.symm with ⟨rfl, rfl⟩
        rcases Finset.mem_filter.mp hbad₁ with ⟨hall₁, hdec₁⟩
        rcases Finset.mem_filter.mp hbad₂ with ⟨hall₂, hdec₂⟩
        have hp₆_eq : p₆₁ = p₆₂ := GQDeletedPoint.ext hy_eq; subst hp₆_eq
        obtain ⟨_, _, hp₄₁l₃, _, hp₄₁l₅, _, hp₆₁l₅, _, hp₆₁l₇, hp₈₁l₇, _⟩ :=
          (Finset.mem_filter.mp hall₁).2
        obtain ⟨_, _, hp₄₂l₃, _, hp₄₂l₅, _, hp₆₂l₅, _, _, hp₈₂l₇, _⟩ :=
          (Finset.mem_filter.mp hall₂).2
        rcases of_decide_eq_true hdec₁ with ⟨z₁, hz₁e₀, hz₁l₇⟩
        rcases of_decide_eq_true hdec₂ with ⟨z₂, hz₂e₀, hz₂l₇⟩
        have hl₇₁_eq : l₇₁ = l₇_bad :=
          Configuration.IsGeneralizedQuadrangle.projLine_unique hp₈_not_e₀ hp₈₁l₇ hz₁l₇ hz₁e₀
        have hl₇₂_eq : l₇₂ = l₇_bad :=
          Configuration.IsGeneralizedQuadrangle.projLine_unique hp₈_not_e₀ hp₈₂l₇ hz₂l₇ hz₂e₀
        have hl₇_eq : l₇₁ = l₇₂ := hl₇₁_eq.trans hl₇₂_eq.symm; subst hl₇_eq
        have hp₆_not_l₃ : p₆₁.1 ∉ l₃.1 := fun h' ↦ hl₇_nc_l₃ ⟨p₆₁.1, hl₇₁_eq ▸ hp₆₁l₇, h'⟩
        have hp₄_eq : p₄₁ = p₄₂ := GQDeletedPoint.ext <|
          (Configuration.IsGeneralizedQuadrangle.projPoint_unique hp₆_not_l₃ hp₄₁l₃
            ⟨l₅₁.1, hp₆₁l₅, hp₄₁l₅⟩).trans
            (Configuration.IsGeneralizedQuadrangle.projPoint_unique hp₆_not_l₃ hp₄₂l₃
              ⟨l₅₂.1, hp₆₂l₅, hp₄₂l₅⟩).symm
        subst hp₄_eq
        have hl₅_eq : l₅₁ = l₅₂ := GQDeletedLine.ext <|
          (Configuration.IsGeneralizedQuadrangle.projLine_unique hp₆_not_l₃
            hp₆₁l₅ hp₄₁l₅ hp₄₁l₃).trans
            (Configuration.IsGeneralizedQuadrangle.projLine_unique hp₆_not_l₃
              hp₆₂l₅ hp₄₂l₅ hp₄₂l₃).symm
        subst hl₅_eq; rfl
      · intro y hy
        rw [Finset.mem_sdiff, Finset.mem_filter] at hy
        obtain ⟨⟨_, hyl₇⟩, hy_not⟩ := hy
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy_not
        obtain ⟨hy_p₈, hy_x₇, hy_w₇⟩ := hy_not
        have hy_nc : ¬ Configuration.Collinear L p₀ y := fun hcol ↦
          hy_x₇ ((Configuration.IsGeneralizedQuadrangle.projPoint_unique hp₀_not_l₇ hyl₇ hcol).trans
            (Configuration.IsGeneralizedQuadrangle.projPoint_unique hp₀_not_l₇ hx₇_l₇
              ⟨e₀, hinc, hx₇_e₀⟩).symm)
        have hy_not_l₃ : y ∉ l₃.1 := fun h ↦ hl₇_nc_l₃ ⟨y, hyl₇, h⟩
        let p₄_val := Configuration.IsGeneralizedQuadrangle.projPoint hy_not_l₃
        let l₅_val := Configuration.IsGeneralizedQuadrangle.projLine hy_not_l₃
        have hp₄_l₃ : p₄_val ∈ l₃.1 := Configuration.IsGeneralizedQuadrangle.projPoint_mem hy_not_l₃
        have hy_l₅ : y ∈ l₅_val := Configuration.IsGeneralizedQuadrangle.mem_projLine hy_not_l₃
        have hp₄_l₅ : p₄_val ∈ l₅_val :=
          Configuration.IsGeneralizedQuadrangle.projPoint_mem_projLine hy_not_l₃
        have hp₄_nc : ¬ Configuration.Collinear L p₀ p₄_val := fun hcol ↦ by
          have hp₄_x₃ : p₄_val = x₃ :=
            Configuration.IsGeneralizedQuadrangle.projPoint_unique hp₀_not_l₃ hp₄_l₃ hcol
          exact hy_w₇ (Configuration.IsGeneralizedQuadrangle.projPoint_unique hx₃_not_l₇ hyl₇
            ⟨l₅_val, hp₄_x₃ ▸ hp₄_l₅, hy_l₅⟩)
        let p₄ : P' := ⟨p₄_val, hp₄_nc⟩
        have hp₄_ne_p₂ : p₄ ≠ p₂ := fun h ↦ by
          have hp₂_not_l₇ : p₂.1 ∉ l₇_bad := fun h' ↦ hl₇_ne_l₁
            (Configuration.PartialLinear.eq_of_ne_point (fun h'' ↦ hp₈₂ (GQDeletedPoint.ext h''))
              hp₈_l₇ h' hp₈l₁ hp₂l₁)
          exact hy_p₈ ((Configuration.IsGeneralizedQuadrangle.projPoint_unique hp₂_not_l₇ hyl₇
            ⟨l₅_val, (congrArg Subtype.val h) ▸ hp₄_l₅, hy_l₅⟩).trans
            (Configuration.IsGeneralizedQuadrangle.projPoint_unique hp₂_not_l₇ hp₈_l₇
              ⟨l₁.1, hp₂l₁, hp₈l₁⟩).symm)
        have hl₅_nc_e₀ : ¬ Configuration.Concurrent P e₀ l₅_val := fun ⟨u, hue₀, hul₅⟩ ↦
          not_concurrent_of_incident_chain (Ne.symm hy_x₇)
            (fun h : e₀ = l₇_bad ↦ hp₈_not_e₀ (h.symm ▸ hp₈_l₇))
            (fun h : l₅_val = l₇_bad ↦ hl₇_nc_l₃ ⟨p₄_val, h ▸ hp₄_l₅, hp₄_l₃⟩)
            hx₇_e₀ hx₇_l₇ hyl₇ hy_l₅ ⟨u, hul₅, hue₀⟩
        refine ⟨(l₃, p₄, ⟨l₅_val, hl₅_nc_e₀⟩, ⟨y, hy_nc⟩, l₇_bad, p₈), ?_, rfl⟩
        rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
        refine ⟨⟨⟨Finset.mem_univ _, hp₂l₃, hl₃₁, hp₄_l₃, hp₄_ne_p₂, hp₄_l₅,
          fun h ↦ Configuration.IsGeneralizedQuadrangle.projLine_ne hy_not_l₃
            (congrArg Subtype.val h),
          hy_l₅, fun h ↦ ?_, hyl₇, hp₈_l₇, hp₈l₁⟩,
          decide_eq_true ⟨x₇, hx₇_e₀, hx₇_l₇⟩⟩, rfl⟩
        have hy_eq : y = p₄_val := congrArg Subtype.val h
        exact hy_not_l₃ (hy_eq ▸ hp₄_l₃)
    rw [hbij_bad, card_pointsOn_sdiff (q := q) l₇_bad {p₈.1, x₇, w₇} (fun x hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption)]
    have hp₈_ne_x₇ : p₈.1 ≠ x₇ := fun h ↦ hp₈_not_e₀ (h ▸ hx₇_e₀)
    have hp₈_ne_w₇ : p₈.1 ≠ w₇ := fun h ↦ by
      have hp₈_not_l₃ : p₈.1 ∉ l₃.1 := fun h' ↦ hl₇_nc_l₃ ⟨p₈.1, hp₈_l₇, h'⟩
      obtain ⟨k, hx₃k, hw₇k⟩ :=
        Configuration.IsGeneralizedQuadrangle.projPoint_collinear hx₃_not_l₇
      have hp₂_x₃ : p₂.1 = x₃ :=
        (Configuration.IsGeneralizedQuadrangle.projPoint_unique hp₈_not_l₃ hp₂l₃
          ⟨l₁.1, hp₈l₁, hp₂l₁⟩).trans
          (Configuration.IsGeneralizedQuadrangle.projPoint_unique hp₈_not_l₃ hx₃_l₃
            ⟨k, h ▸ hw₇k, hx₃k⟩).symm
      exact p₂.2 ⟨ej, hp₀_ej, hp₂_x₃ ▸ hx₃_ej⟩
    have hx₇_ne_w₇ : x₇ ≠ w₇ := fun h ↦ by
      obtain ⟨k, hx₃k, hw₇k⟩ :=
        Configuration.IsGeneralizedQuadrangle.projPoint_collinear hx₃_not_l₇
      have hp₀_ne_x₃ : p₀ ≠ x₃ := fun h' ↦ hp₀_not_l₃ (h' ▸ hx₃_l₃)
      have hej_ne_e₀ : ej ≠ e₀ := fun h' ↦ l₃.2 ⟨x₃, h' ▸ hx₃_ej, hx₃_l₃⟩
      exact not_concurrent_of_incident_chain hp₀_ne_x₃ hej_ne_e₀.symm
        (fun h' ↦ hej_ne_e₀ (Configuration.PartialLinear.eq_of_ne_point hx₇_ne_p₀.symm
          hp₀_ej (h' ▸ h ▸ hw₇k) hinc hx₇_e₀))
        hinc hp₀_ej hx₃_ej hx₃k ⟨x₇, h ▸ hw₇k, hx₇_e₀⟩
    rw [Finset.card_insert_of_notMem (by simp [hp₈_ne_x₇, hp₈_ne_w₇]),
      Finset.card_pair hx₇_ne_w₇]
    have hq2 : 2 ≤ q := two_le_order_of_gq P L (q := q)
    omega
  rw [Finset.sum_congr rfl hfib_bad, Finset.sum_const, Finset.card_product,
    card_deletedLinesThrough_erase (q := q) hinc p₂ l₁ hp₂l₁,
    card_deletedPointsOn_erase (q := q) hinc l₁ p₂ hp₂l₁, smul_eq_mul, ← sq]

/-- For every generalized quadrangle `(P, L)` of order `(q, q)`, every incident pair `p₀ ∈ e₀`, and
every edge `e` of `gqDeletedGraph P L p₀ e₀`, `e` lies in `(q - 1) ^ 2 * ((q - 2) ^ 2 + 1)`
unoriented `8`-cycles. -/
theorem edgeCycleCount_gqDeletedGraph {p₀ : P} {e₀ : L} (hinc : p₀ ∈ e₀)
    [instF : Fintype (GQDeletedPoint P L p₀ ⊕ GQDeletedLine P L p₀ e₀)]
    {e : Sym2 (GQDeletedPoint P L p₀ ⊕ GQDeletedLine P L p₀ e₀)}
    (he : e ∈ (gqDeletedGraph P L p₀ e₀).edgeSet) :
    edgeCycleCount (gqDeletedGraph P L p₀ e₀) 8 e = (q - 1) ^ 2 * ((q - 2) ^ 2 + 1) := by
  classical
  have ⟨_, _⟩ := finite_points_and_lines_of_gq P L (q := q)
  cases nonempty_fintype P; cases nonempty_fintype L
  let fP' : Fintype (GQDeletedPoint P L p₀) := Fintype.ofFinite _
  let fL' : Fintype (GQDeletedLine P L p₀ e₀) := Fintype.ofFinite _
  have he_form : ∃ (p₂ : GQDeletedPoint P L p₀) (l₁ : GQDeletedLine P L p₀ e₀),
      p₂ ∈ l₁ ∧ e = s(Sum.inl p₂, Sum.inr l₁) := by
    induction e using Sym2.ind with | _ u v =>
    rw [SimpleGraph.mem_edgeSet] at he
    rcases u with p₂ | l₁ <;> rcases v with p₂' | l₁'
    · exact False.elim he
    · exact ⟨p₂, l₁', he, rfl⟩
    · exact ⟨p₂', l₁, he, Sym2.eq_swap⟩
    · exact False.elim he
  obtain ⟨p₂, l₁, hp₂l₁, rfl⟩ := he_form
  rw [Subsingleton.elim instF (@instFintypeSum _ _ fP' fL'),
    edgeCycleCount_gqDeleted_eq_card_tuples l₁ p₂ hp₂l₁]
  let All := (@Finset.filter _ (IsRelaxedOctagonTuple l₁ p₂) (Classical.decPred _) Finset.univ)
  let Bad := All.filter
    (fun t ↦ @decide (Configuration.Concurrent P e₀ t.2.2.2.2.1) (Classical.propDecidable _))
  have hGood_bij :
      (@Finset.filter _ (IsValidOctagonTuple l₁ p₂) (Classical.decPred _) Finset.univ).card =
        (All \ Bad).card := by
    refine Finset.card_bij
      (fun t _ ↦ (t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1.1, t.2.2.2.2.2)) ?_ ?_ ?_
    · rintro ⟨l₃, p₄, l₅, p₆, l₇, p₈⟩ ht
      obtain ⟨_, hp₂l₃, hp₄l₃, hp₄l₅, hp₆l₅, hp₆l₇, hp₈l₇, hp₈l₁,
        hl₃₁, hp₄₂, hl₅₃, hp₆₄, -⟩ := Finset.mem_filter.mp ht
      have hall : (l₃, p₄, l₅, p₆, l₇.1, p₈) ∈ All := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hp₂l₃, hl₃₁, hp₄l₃, hp₄₂, hp₄l₅, hl₅₃, hp₆l₅, hp₆₄, hp₆l₇, hp₈l₇, hp₈l₁⟩
      exact Finset.mem_sdiff.mpr ⟨hall, fun hbad ↦ l₇.2
        (of_decide_eq_true (Finset.mem_filter.mp hbad).2)⟩
    · rintro ⟨l₃₁, p₄₁, l₅₁, p₆₁, l₇₁, p₈₁⟩ _ ⟨l₃₂, p₄₂, l₅₂, p₆₂, l₇₂, p₈₂⟩ _ heq
      rcases Prod.mk.inj heq with ⟨rfl, h1⟩; rcases Prod.mk.inj h1 with ⟨rfl, h2⟩
      rcases Prod.mk.inj h2 with ⟨rfl, h3⟩; rcases Prod.mk.inj h3 with ⟨rfl, h4⟩
      rcases Prod.mk.inj h4 with ⟨hl₇, rfl⟩
      exact congrArg (fun x ↦ (l₃₁, p₄₁, l₅₁, p₆₁, x, p₈₁)) (GQDeletedLine.ext hl₇)
    · rintro ⟨l₃, p₄, l₅, p₆, l₇_val, p₈⟩ ht
      rcases Finset.mem_sdiff.mp ht with ⟨hall, hnot_bad⟩
      have hnc : ¬ Configuration.Concurrent P e₀ l₇_val := fun hc ↦
        hnot_bad (Finset.mem_filter.mpr ⟨hall, decide_eq_true hc⟩)
      have ht_rel := (Finset.mem_filter.mp hall).2
      obtain ⟨_, _, _, hl₇₅, hp₈₆, hl₁₇, hp₂₈⟩ := relaxedOctagon_auto hp₂l₁ ht_rel
      exact ⟨(l₃, p₄, l₅, p₆, ⟨l₇_val, hnc⟩, p₈), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ht_rel.1, ht_rel.2.2.1, ht_rel.2.2.2.2.1, ht_rel.2.2.2.2.2.2.1,
        ht_rel.2.2.2.2.2.2.2.2.1, ht_rel.2.2.2.2.2.2.2.2.2.1, ht_rel.2.2.2.2.2.2.2.2.2.2,
        ht_rel.2.1, ht_rel.2.2.2.1, ht_rel.2.2.2.2.2.1, ht_rel.2.2.2.2.2.2.2.1,
        fun h ↦ hl₇₅ (congrArg Subtype.val h), hp₈₆,
        fun h ↦ hl₁₇ (congrArg Subtype.val h), hp₂₈⟩, rfl⟩
  rw [hGood_bij, Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.filter_subset _ _),
    card_allRelaxedOctagonTuples (q := q) hinc l₁ p₂ hp₂l₁,
    card_badRelaxedOctagonTuples (q := q) hinc l₁ p₂ hp₂l₁]
  have hq2 : 2 ≤ q := two_le_order_of_gq P L (q := q)
  rw [show (q - 2) ^ 2 + q - 1 = ((q - 2) ^ 2 + 1) + (q - 2) by omega, mul_add, Nat.add_sub_cancel]

end OrderCountingLemmas

/-- For every generalized quadrangle `(P, L)` of order `(q, q)` and every incident pair `p₀ ∈ e₀`,
`gqDeletedGraph P L p₀ e₀` is not acyclic and has girth `8`. -/
theorem gqDeletedGraph_girth {P L : Type*} [Membership P L] {q : ℕ}
    [Configuration.IsGeneralizedQuadrangle P L] [Configuration.HasPolygonOrder P L q q]
    {p₀ : P} {e₀ : L} (hinc : p₀ ∈ e₀) :
    ¬ (gqDeletedGraph P L p₀ e₀).IsAcyclic ∧
      (gqDeletedGraph P L p₀ e₀).egirth = 8 ∧
      (gqDeletedGraph P L p₀ e₀).girth = 8 := by
  classical
  have ⟨_, _⟩ := finite_points_and_lines_of_gq P L (q := q)
  let _ : Fintype (GQDeletedPoint P L p₀ ⊕ GQDeletedLine P L p₀ e₀) := Fintype.ofFinite _
  let _ : DecidableRel (gqDeletedGraph P L p₀ e₀).Adj := Classical.decRel _
  let G := gqDeletedGraph P L p₀ e₀
  have hq2 : 2 ≤ q := two_le_order_of_gq P L (q := q)
  have hne : Nonempty (GQDeletedPoint P L p₀ ⊕ GQDeletedLine P L p₀ e₀) := by
    rw [← Fintype.card_pos_iff, gqDeletedGraph_card (q := q) p₀ e₀]; positivity
  obtain ⟨u⟩ := hne
  have hreg := gqDeletedGraph_isRegularOfDegree (q := q) hinc
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (by rw [G.card_neighborFinset_eq_degree u, hreg u]; omega)
  have hcnt := edgeCycleCount_gqDeletedGraph (q := q) hinc
    (G.mem_edgeSet.mpr ((G.mem_neighborFinset u v).mp hv))
  have hpos : 0 < edgeCycleCount G 8 s(u, v) := by
    rw [hcnt]; exact Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
  rw [edgeCycleCount_eq_card_filter, Finset.card_pos] at hpos
  obtain ⟨γ, hγ⟩ := hpos
  rw [Finset.mem_filter, mem_cyclesOfLength] at hγ
  obtain ⟨_, c, hc, rfl⟩ := γ.exists_ofWalk_eq
  rw [SimpleCycle.length_ofWalk] at hγ
  have heg : G.egirth = 8 := le_antisymm
    (hc.egirth_le_length.trans (by simp [hγ.1])) (eight_le_egirth_gqDeletedGraph p₀ e₀)
  exact ⟨fun h ↦ h c hc, heg, by rw [SimpleGraph.girth, heg]; rfl⟩

/-- `gqDeletedGraph P L p₀ e₀` (`p₀ ∈ e₀`) is a bipartite
$\mathrm{egr}(2 q^3, q, 8, (q - 1)^2 ((q - 2)^2 + 1))$ graph. -/
theorem isBipartiteEGR_gqDeletedGraph {P L : Type*} [Membership P L] {q : ℕ}
    [Configuration.IsGeneralizedQuadrangle P L] [Configuration.HasPolygonOrder P L q q]
    {p₀ : P} {e₀ : L} (hinc : p₀ ∈ e₀)
    [Fintype (GQDeletedPoint P L p₀ ⊕ GQDeletedLine P L p₀ e₀)]
    [DecidableRel (gqDeletedGraph P L p₀ e₀).Adj] :
    IsBipartiteEGR (gqDeletedGraph P L p₀ e₀)
      (2 * q ^ 3) q 8 ((q - 1) ^ 2 * ((q - 2) ^ 2 + 1)) := by
  classical
  have hg := gqDeletedGraph_girth (q := q) hinc
  exact ⟨isBipartite_gqDeletedGraph P L p₀ e₀, gqDeletedGraph_card (q := q) p₀ e₀,
    gqDeletedGraph_isRegularOfDegree (q := q) hinc, hg.1, hg.2.2,
    fun _ he ↦ edgeCycleCount_gqDeletedGraph (q := q) hinc he⟩

/-- If a generalized quadrangle `(P, L)` of order `(q, q)` exists, then there exists a bipartite
$\mathrm{egr}(2 q^3, q, 8, (q - 1)^2 ((q - 2)^2 + 1))$ graph. -/
theorem exists_bipartiteEGR_of_generalizedQuadrangle (P L : Type*) [Membership P L] {q : ℕ}
    [hQ : Configuration.IsGeneralizedQuadrangle P L] [Configuration.HasPolygonOrder P L q q] :
    ExistsBipartiteEGR (2 * q ^ 3) q 8 ((q - 1) ^ 2 * ((q - 2) ^ 2 + 1)) := by
  classical
  have ⟨_, _⟩ := finite_points_and_lines_of_gq P L (q := q)
  obtain ⟨p₀⟩ := hQ.nonempty_points
  obtain ⟨e₀, _, _, hinc, _⟩ := hQ.three_le_linesThrough p₀
  let _ : Fintype (GQDeletedPoint P L p₀ ⊕ GQDeletedLine P L p₀ e₀) := Fintype.ofFinite _
  let _ : DecidableRel (gqDeletedGraph P L p₀ e₀).Adj := Classical.decRel _
  exact (isBipartiteEGR_gqDeletedGraph (P := P) (L := L) (q := q) hinc).existsBipartiteEGR

/-- If a generalized quadrangle `(P, L)` of order `(q, q)` exists, then there exists an
$\mathrm{egr}(2 q^3, q, 8, (q - 1)^2 ((q - 2)^2 + 1))$ graph. -/
theorem exists_egr_of_generalizedQuadrangle (P L : Type*) [Membership P L] {q : ℕ}
    [Configuration.IsGeneralizedQuadrangle P L] [Configuration.HasPolygonOrder P L q q] :
    ExistsEGR (2 * q ^ 3) q 8 ((q - 1) ^ 2 * ((q - 2) ^ 2 + 1)) :=
  (exists_bipartiteEGR_of_generalizedQuadrangle P L (q := q)).existsEGR

end GQCycleCounting

/-! ### 4. Concrete $W(2)$ Instantiation and Remark 2.7 (DFJR Lower Bound and Excess) -/

section SymplecticTwoAndDFJRRemark

/-- The symplectic generalized quadrangle `W(2)` has polygon order `(2, 2)`. -/
theorem hasPolygonOrder_symplecticTwo :
    Configuration.HasPolygonOrder Configuration.SymplecticTwoPoint
      Configuration.SymplecticTwoLine 2 2 := by
  refine Configuration.HasPolygonOrder.of_pointCount_eq_of_lineCount_eq (fun l ↦ ?_) (fun p ↦ ?_)
  · rcases l with ⟨i⟩
    change Nat.card {x : Fin 15 // Configuration.symplecticTwoInc x i = true} = 3
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; fin_cases i <;> decide
  · let e : {l : Configuration.SymplecticTwoLine // p ∈ l} ≃
        {i : Fin 15 // Configuration.symplecticTwoInc p i = true} :=
      ⟨fun l ↦ ⟨l.1.idx, l.2⟩, fun i ↦ ⟨⟨i.1⟩, i.2⟩, fun ⟨⟨_⟩, _⟩ ↦ rfl, fun _ ↦ rfl⟩
    rw [Configuration.lineCount, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype]
    fin_cases p <;> decide

/-- Concrete `q = 2` instantiation on `W(2)`: there exists a bipartite `egr(16, 2, 8, 1)` graph. -/
theorem existsBipartiteEGR_sixteen_two_eight_one :
    ExistsBipartiteEGR 16 2 8 1 ∧ ExistsEGR 16 2 8 1 := by
  let _ := hasPolygonOrder_symplecticTwo
  have hb := exists_bipartiteEGR_of_generalizedQuadrangle
    Configuration.SymplecticTwoPoint Configuration.SymplecticTwoLine (q := 2)
  rw [show 2 * 2 ^ 3 = 16 by rfl, show (2 - 1) ^ 2 * ((2 - 2) ^ 2 + 1) = 1 by rfl] at hb
  exact ⟨hb, hb.existsEGR⟩

private lemma mooreOrderBound_eight {q : ℕ} (hq : 2 ≤ q) :
    mooreOrderBound q 8 = 2 * (q ^ 3 - 2 * q ^ 2 + 2 * q) := by
  rw [mooreOrderBound_of_even (by decide : Even 8), show 8 / 2 = 4 by rfl,
    SimpleGraph.mooreBoundEven_def, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one]
  have hle : 2 * q ^ 2 ≤ q ^ 3 := by nlinarith
  zify [show 1 ≤ q by omega, hle]; ring

private lemma ceilDiv_gq_type1_eq {q : ℕ} (hq : 5 ≤ q) :
    (((q - 1) ^ (8 / 2) - (q - 1) ^ 2 * ((q - 2) ^ 2 + 1)) ⌈/⌉ q) =
      2 * q ^ 2 - 8 * q + 10 := by
  rw [show 8 / 2 = 4 by rfl]
  have hnum : (q - 1) ^ 4 - (q - 1) ^ 2 * ((q - 2) ^ 2 + 1) = 2 * (q - 2) * (q - 1) ^ 2 := by
    have h1 : (q - 2) ^ 2 + 1 ≤ (q - 1) ^ 2 := by
      zify [show 1 ≤ q by omega, show 2 ≤ q by omega]; nlinarith
    have h2 : (q - 1) ^ 2 * ((q - 2) ^ 2 + 1) ≤ (q - 1) ^ 4 := by
      simpa [show (q - 1) ^ 4 = (q - 1) ^ 2 * (q - 1) ^ 2 by ring] using
        Nat.mul_le_mul_left ((q - 1) ^ 2) h1
    zify [h2, show 1 ≤ q by omega, show 2 ≤ q by omega]; ring
  rw [hnum]
  have hB : 8 * q ≤ 2 * q ^ 2 := by nlinarith
  have hrel : 2 * (q - 2) * (q - 1) ^ 2 + 4 = q * (2 * q ^ 2 - 8 * q + 10) := by
    zify [hB, show 1 ≤ q by omega, show 2 ≤ q by omega]; ring
  refine le_antisymm ((ceilDiv_le_iff_le_mul (by omega : 0 < q)).mpr (by omega)) ?_
  by_contra hlt
  have hmul := (ceilDiv_le_iff_le_mul (by omega : 0 < q)).mp
    (by omega : (2 * (q - 2) * (q - 1) ^ 2 ⌈/⌉ q) ≤ 2 * q ^ 2 - 8 * q + 9)
  have hsub : q * (2 * q ^ 2 - 8 * q + 10) = q * (2 * q ^ 2 - 8 * q + 9) + q := by
    rw [show 2 * q ^ 2 - 8 * q + 10 = (2 * q ^ 2 - 8 * q + 9) + 1 by omega, mul_add, mul_one]
  omega

/-- For `5 ≤ q`, the DFJR bipartite lower bound expression for parameters
`(q, 8, (q - 1)^2 ((q - 2)^2 + 1))` simplifies to `2 * (q ^ 3 - 6 * q + 10)`. -/
theorem dfjr_bipartite_gq_type1_eq {q : ℕ} (hq : 5 ≤ q) :
    mooreOrderBound q 8 +
        2 * (((q - 1) ^ (8 / 2) - (q - 1) ^ 2 * ((q - 2) ^ 2 + 1)) ⌈/⌉ q) =
      2 * (q ^ 3 - 6 * q + 10) := by
  rw [mooreOrderBound_eight (by omega), ceilDiv_gq_type1_eq hq]
  have hq2 : 25 ≤ q ^ 2 := by nlinarith
  have h1 : 2 * q ^ 2 ≤ q ^ 3 := by nlinarith
  have h2 : 8 * q ≤ 2 * q ^ 2 := by nlinarith
  have h3 : 6 * q ≤ q ^ 3 := by nlinarith
  zify [h1, h2, h3]; ring

/-- For `5 ≤ q`, the excess of `2 * q ^ 3` over `2 * (q ^ 3 - 6 * q + 10)` is `2 * (6 * q - 10)`. -/
theorem gq_type1_excess_eq {q : ℕ} (hq : 5 ≤ q) :
    2 * q ^ 3 - 2 * (q ^ 3 - 6 * q + 10) = 2 * (6 * q - 10) := by
  have : 25 ≤ q ^ 2 := by nlinarith
  have : 6 * q ≤ q ^ 3 := by nlinarith
  omega

/-- Exact evaluations of the DFJR bipartite lower bound expression at `q = 2, 3, 4`. -/
theorem dfjr_bipartite_gq_type1_small_eq :
    mooreOrderBound 2 8 +
        2 * (((2 - 1) ^ (8 / 2) - (2 - 1) ^ 2 * ((2 - 2) ^ 2 + 1)) ⌈/⌉ 2) = 8 ∧
      mooreOrderBound 3 8 +
        2 * (((3 - 1) ^ (8 / 2) - (3 - 1) ^ 2 * ((3 - 2) ^ 2 + 1)) ⌈/⌉ 3) = 36 ∧
      mooreOrderBound 4 8 +
        2 * (((4 - 1) ^ (8 / 2) - (4 - 1) ^ 2 * ((4 - 2) ^ 2 + 1)) ⌈/⌉ 4) = 98 := by
  simp only [mooreOrderBound_of_even (by decide : Even 8), SimpleGraph.mooreBoundEven_def]
  decide

/-- For `5 ≤ q`, every bipartite $\mathrm{egr}(n, q, 8, (q - 1)^2 ((q - 2)^2 + 1))$ graph has
vertex order at least `2 * (q ^ 3 - 6 * q + 10)`. -/
theorem IsBipartiteEGR.dfjr_gq_type1_le_order {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n q : ℕ} (hq : 5 ≤ q)
    (h : IsBipartiteEGR G n q 8 ((q - 1) ^ 2 * ((q - 2) ^ 2 + 1))) :
    2 * (q ^ 3 - 6 * q + 10) ≤ n := by
  rw [← dfjr_bipartite_gq_type1_eq hq]; exact h.dfjr_bipartite_le_order

/-- For `5 ≤ q`, whenever a bipartite $\mathrm{egr}(\cdot, q, 8, (q - 1)^2 ((q - 2)^2 + 1))$ graph
exists, $2 (q^3 - 6 q + 10) \le n_2(q, 8, (q - 1)^2 ((q - 2)^2 + 1))$. -/
theorem dfjr_bipartite_gq_type1_le_extremalBipartiteOrder {q : ℕ} (hq : 5 ≤ q)
    (hex : ∃ n, ExistsBipartiteEGR n q 8 ((q - 1) ^ 2 * ((q - 2) ^ 2 + 1))) :
    2 * (q ^ 3 - 6 * q + 10) ≤
      extremalBipartiteOrder q 8 ((q - 1) ^ 2 * ((q - 2) ^ 2 + 1)) := by
  rw [← dfjr_bipartite_gq_type1_eq hq]; exact dfjr_bipartite_le_extremalBipartiteOrder hex

/-- For any generalized quadrangle `(P, L)` of order `(q, q)` with `5 ≤ q`, the extremal bipartite
order $n_2(q, 8, (q - 1)^2 ((q - 2)^2 + 1))$ lies in `[2 * (q ^ 3 - 6 * q + 10), 2 * q ^ 3]`. -/
theorem extremalBipartiteOrder_gq_type1_bounds (P L : Type*) [Membership P L] {q : ℕ}
    [Configuration.IsGeneralizedQuadrangle P L] [Configuration.HasPolygonOrder P L q q]
    (hq : 5 ≤ q) :
    2 * (q ^ 3 - 6 * q + 10) ≤
        extremalBipartiteOrder q 8 ((q - 1) ^ 2 * ((q - 2) ^ 2 + 1)) ∧
      extremalBipartiteOrder q 8 ((q - 1) ^ 2 * ((q - 2) ^ 2 + 1)) ≤ 2 * q ^ 3 := by
  have hb := exists_bipartiteEGR_of_generalizedQuadrangle P L (q := q)
  exact ⟨dfjr_bipartite_gq_type1_le_extremalBipartiteOrder hq ⟨2 * q ^ 3, hb⟩,
    extremalBipartiteOrder_le_of_existsBipartiteEGR hb⟩

end SymplecticTwoAndDFJRRemark

end Papers.arxiv_2305_17014

end
