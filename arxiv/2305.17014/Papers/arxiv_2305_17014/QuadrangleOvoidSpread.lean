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

public import Papers.arxiv_2305_17014.QuadrangleTypeOne
public import Papers.arxiv_2305_17014.SymplecticQuadrangle

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Ovoid-Spread Deleted Generalized Quadrangles and Girth-Eight Edge-Girth-Regular Graphs

This module formalizes the prime-power consequence of the Type 1 deleted generalized quadrangle
construction (Corollary 2.6), the Kiss–Miklavič–Szőnyi ovoid–spread deleted generalized quadrangle
construction (Theorem 2.8) — establishing its vertex order $2 q (q^2 + 1)$, $q$-regularity, girth
$8$, exact $8$-cycle incidence count $(q - 1)^2 (q - 2)^2$ via inclusion–exclusion, instantiation on
the symplectic quadrangles $W(2^r)$ for $r \ge 2$ and concretely at $q = 4$ — and the corresponding
DFJR bipartite lower bound and excess calculations (Remark 2.9), all in Lean with standard Lean
axioms.

## Main declarations

- **Prime-power Type 1 existence**:
  `Papers.arxiv_2305_17014.exists_bipartiteEGR_gq_type1_of_isPrimePow`,
  `Papers.arxiv_2305_17014.exists_egr_gq_type1_of_isPrimePow`.
- **Ovoid–spread deleted generalized quadrangle carriers and Levi graph**:
  `Papers.arxiv_2305_17014.GQOvoidPoint`, `Papers.arxiv_2305_17014.GQSpreadLine`,
  `Papers.arxiv_2305_17014.gqOvoidSpreadGraph`,
  `Papers.arxiv_2305_17014.isBipartite_gqOvoidSpreadGraph`,
  `Papers.arxiv_2305_17014.gqOvoidSpreadGraphEmbedding`,
  `Papers.arxiv_2305_17014.eight_le_egirth_gqOvoidSpreadGraph`.
- **Vertex counts, $q$-regularity, exact $8$-cycle count, and girth $8$**:
  `Papers.arxiv_2305_17014.gqOvoidPoint_natCard`,
  `Papers.arxiv_2305_17014.gqSpreadLine_natCard`,
  `Papers.arxiv_2305_17014.gqOvoidSpreadGraph_card`,
  `Papers.arxiv_2305_17014.gqOvoidSpreadGraph_isRegularOfDegree`,
  `Papers.arxiv_2305_17014.edgeCycleCount_gqOvoidSpreadGraph`,
  `Papers.arxiv_2305_17014.gqOvoidSpreadGraph_girth`,
  `Papers.arxiv_2305_17014.isBipartiteEGR_gqOvoidSpreadGraph`,
  `Papers.arxiv_2305_17014.exists_bipartiteEGR_of_ovoid_and_spread`,
  `Papers.arxiv_2305_17014.exists_egr_of_ovoid_and_spread`,
  `Papers.arxiv_2305_17014.exists_bipartiteEGR_ovoidSpread_two_pow`,
  `Papers.arxiv_2305_17014.existsBipartiteEGR_ovoidSpread_four`.
- **DFJR bipartite lower bound and excess**:
  `Papers.arxiv_2305_17014.dfjr_bipartite_gq_ovoidSpread_eq`,
  `Papers.arxiv_2305_17014.gq_ovoidSpread_excess_eq`,
  `Papers.arxiv_2305_17014.dfjr_bipartite_gq_ovoidSpread_three_eq`,
  `Papers.arxiv_2305_17014.IsBipartiteEGR.dfjr_gq_ovoidSpread_le_order`,
  `Papers.arxiv_2305_17014.dfjr_bipartite_gq_ovoidSpread_le_extremalBipartiteOrder`,
  `Papers.arxiv_2305_17014.extremalBipartiteOrder_gq_ovoidSpread_two_pow_bounds`.

## Source correspondence

Corresponds to `main.tex` (`\label{two}`, lines 116–131):
- Corollary 2.6 (lines 116–118): `exists_bipartiteEGR_gq_type1_of_isPrimePow`,
  `exists_egr_gq_type1_of_isPrimePow`.
- Theorem 2.8 (Kiss–Miklavič–Szőnyi, lines 124–126): `GQOvoidPoint`, `GQSpreadLine`,
  `gqOvoidSpreadGraph`, `gqOvoidSpreadGraph_card`, `gqOvoidSpreadGraph_isRegularOfDegree`,
  `edgeCycleCount_gqOvoidSpreadGraph`, `gqOvoidSpreadGraph_girth`,
  `isBipartiteEGR_gqOvoidSpreadGraph`, `exists_bipartiteEGR_of_ovoid_and_spread`,
  `exists_egr_of_ovoid_and_spread`, `exists_bipartiteEGR_ovoidSpread_two_pow`,
  `existsBipartiteEGR_ovoidSpread_four`.
- Remark 2.9 (lines 127–131): `dfjr_bipartite_gq_ovoidSpread_eq`, `gq_ovoidSpread_excess_eq`,
  `dfjr_bipartite_gq_ovoidSpread_three_eq`, `IsBipartiteEGR.dfjr_gq_ovoidSpread_le_order`,
  `dfjr_bipartite_gq_ovoidSpread_le_extremalBipartiteOrder`,
  `extremalBipartiteOrder_gq_ovoidSpread_two_pow_bounds`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Finset
open SimpleGraph Configuration

namespace Papers.arxiv_2305_17014

/-! ### 1. Prime-Power Existence for Type 1 Deleted Generalized Quadrangles -/

section PrimePowerTypeOne

/-- For every prime power $q$, there exists a bipartite
$\mathrm{egr}(2 q^3, q, 8, (q - 1)^2 ((q - 2)^2 + 1))$ graph. -/
theorem exists_bipartiteEGR_gq_type1_of_isPrimePow {q : ℕ} (hq : IsPrimePow q) :
    ExistsBipartiteEGR (2 * q ^ 3) q 8 ((q - 1) ^ 2 * ((q - 2) ^ 2 + 1)) := by
  obtain ⟨P, L, _, _, _, _, _⟩ := exists_generalizedQuadrangle_of_isPrimePow hq
  exact exists_bipartiteEGR_of_generalizedQuadrangle P L (q := q)

/-- For every prime power $q$, there exists an
$\mathrm{egr}(2 q^3, q, 8, (q - 1)^2 ((q - 2)^2 + 1))$ graph. -/
theorem exists_egr_gq_type1_of_isPrimePow {q : ℕ} (hq : IsPrimePow q) :
    ExistsEGR (2 * q ^ 3) q 8 ((q - 1) ^ 2 * ((q - 2) ^ 2 + 1)) :=
  (exists_bipartiteEGR_gq_type1_of_isPrimePow hq).existsEGR

end PrimePowerTypeOne

/-! ### 2. Ovoid–Spread Deleted Generalized Quadrangle Carriers and Levi Graph -/

section GQOvoidSpreadCarriers

/-- Point carrier obtained from a generalized quadrangle by deleting an ovoid `O`. -/
@[expose]
def GQOvoidPoint (P : Type*) (O : Set P) : Type _ :=
  {p : P // p ∉ O}

/-- Line carrier obtained from a generalized quadrangle by deleting a spread `S`. -/
@[expose]
def GQSpreadLine (L : Type*) (S : Set L) : Type _ :=
  {l : L // l ∉ S}

/-- Definitional unfolding of `GQOvoidPoint`. -/
lemma gqOvoidPoint_def (P : Type*) (O : Set P) :
    GQOvoidPoint P O = {p : P // p ∉ O} := rfl

/-- Definitional unfolding of `GQSpreadLine`. -/
lemma gqSpreadLine_def (L : Type*) (S : Set L) :
    GQSpreadLine L S = {l : L // l ∉ S} := rfl

/-- Extensionality for `GQOvoidPoint`. -/
@[ext]
lemma GQOvoidPoint.ext {P : Type*} {O : Set P} {x y : GQOvoidPoint P O} (h : x.1 = y.1) :
    x = y := Subtype.ext h

/-- Extensionality for `GQSpreadLine`. -/
@[ext]
lemma GQSpreadLine.ext {L : Type*} {S : Set L} {x y : GQSpreadLine L S} (h : x.1 = y.1) :
    x = y := Subtype.ext h

/-- Every point of `GQOvoidPoint P O` lies outside `O`. -/
lemma GQOvoidPoint.val_notMem {P : Type*} {O : Set P} (p : GQOvoidPoint P O) : p.1 ∉ O := p.2

/-- Every line of `GQSpreadLine L S` lies outside `S`. -/
lemma GQSpreadLine.val_notMem {L : Type*} {S : Set L} (l : GQSpreadLine L S) : l.1 ∉ S := l.2

instance instDecidableEqGQOvoidPoint {P : Type*} {O : Set P} [DecidableEq P] :
    DecidableEq (GQOvoidPoint P O) := Subtype.instDecidableEq

instance instDecidableEqGQSpreadLine {L : Type*} {S : Set L} [DecidableEq L] :
    DecidableEq (GQSpreadLine L S) := Subtype.instDecidableEq

instance instFiniteGQOvoidPoint {P : Type*} (O : Set P) [Finite P] :
    Finite (GQOvoidPoint P O) := Subtype.finite

instance instFiniteGQSpreadLine {L : Type*} (S : Set L) [Finite L] :
    Finite (GQSpreadLine L S) := Subtype.finite

/-- Levi incidence graph of `(P \ O, L \ S, I)` obtained by deleting an ovoid `O` and a spread `S`
from a generalized quadrangle `(P, L)`. -/
def gqOvoidSpreadGraph (P L : Type*) [Membership P L] (O : Set P) (S : Set L) :
    SimpleGraph (GQOvoidPoint P O ⊕ GQSpreadLine L S) where
  Adj u v := match u, v with
    | Sum.inl p, Sum.inr l => p.1 ∈ l.1
    | Sum.inr l, Sum.inl p => p.1 ∈ l.1
    | _, _ => False
  symm := ⟨by rintro (p | l) (q | m) h <;> exact h⟩
  loopless := ⟨by rintro (p | l) h <;> exact h⟩

/-- Definitional unfolding of `gqOvoidSpreadGraph`. -/
lemma gqOvoidSpreadGraph_def (P L : Type*) [Membership P L] (O : Set P) (S : Set L) :
    gqOvoidSpreadGraph P L O S =
      { Adj := fun u v ↦ match u, v with
          | Sum.inl p, Sum.inr l => p.1 ∈ l.1
          | Sum.inr l, Sum.inl p => p.1 ∈ l.1
          | _, _ => False
        symm := ⟨by rintro (p | l) (q | m) h <;> exact h⟩
        loopless := ⟨by rintro (p | l) h <;> exact h⟩ } := by
  unfold gqOvoidSpreadGraph; rfl

/-- Adjacency between a point and a line in `gqOvoidSpreadGraph`. -/
@[simp, grind =]
lemma gqOvoidSpreadGraph_adj_inl_inr {P L : Type*} [Membership P L] {O : Set P} {S : Set L}
    (p : GQOvoidPoint P O) (l : GQSpreadLine L S) :
    (gqOvoidSpreadGraph P L O S).Adj (Sum.inl p) (Sum.inr l) ↔ p.1 ∈ l.1 := by
  rw [gqOvoidSpreadGraph_def]

/-- Adjacency between a line and a point in `gqOvoidSpreadGraph`. -/
@[simp, grind =]
lemma gqOvoidSpreadGraph_adj_inr_inl {P L : Type*} [Membership P L] {O : Set P} {S : Set L}
    (l : GQSpreadLine L S) (p : GQOvoidPoint P O) :
    (gqOvoidSpreadGraph P L O S).Adj (Sum.inr l) (Sum.inl p) ↔ p.1 ∈ l.1 := by
  rw [gqOvoidSpreadGraph_def]

/-- No two points are adjacent in `gqOvoidSpreadGraph`. -/
@[simp]
lemma gqOvoidSpreadGraph_adj_inl_inl {P L : Type*} [Membership P L] {O : Set P} {S : Set L}
    (p₁ p₂ : GQOvoidPoint P O) :
    ¬ (gqOvoidSpreadGraph P L O S).Adj (Sum.inl p₁) (Sum.inl p₂) := by
  rw [gqOvoidSpreadGraph_def]; exact not_false

/-- No two lines are adjacent in `gqOvoidSpreadGraph`. -/
@[simp]
lemma gqOvoidSpreadGraph_adj_inr_inr {P L : Type*} [Membership P L] {O : Set P} {S : Set L}
    (l₁ l₂ : GQSpreadLine L S) :
    ¬ (gqOvoidSpreadGraph P L O S).Adj (Sum.inr l₁) (Sum.inr l₂) := by
  rw [gqOvoidSpreadGraph_def]; exact not_false

/-- The Levi incidence graph `gqOvoidSpreadGraph P L O S` is bipartite. -/
theorem isBipartite_gqOvoidSpreadGraph (P L : Type*) [Membership P L] (O : Set P) (S : Set L) :
    (gqOvoidSpreadGraph P L O S).IsBipartite := by
  refine ⟨⟨fun u ↦ match u with | Sum.inl _ => (0 : Fin 2) | Sum.inr _ => 1, ?_⟩⟩
  rintro (p | l) (q | m) h
  · exact (gqOvoidSpreadGraph_adj_inl_inl p q h).elim
  · exact (by decide : (0 : Fin 2) ≠ 1)
  · exact (by decide : (1 : Fin 2) ≠ 0)
  · exact (gqOvoidSpreadGraph_adj_inr_inr l m h).elim

/-- Graph embedding of `gqOvoidSpreadGraph P L O S` into `Configuration.leviGraph P L`. -/
def gqOvoidSpreadGraphEmbedding (P L : Type*) [Membership P L] (O : Set P) (S : Set L) :
    gqOvoidSpreadGraph P L O S ↪g Configuration.leviGraph P L where
  toFun := Sum.map (fun p : GQOvoidPoint P O ↦ p.1) (fun l : GQSpreadLine L S ↦ l.1)
  inj' := by
    rintro (p | l) (q | m) h
    · exact congrArg Sum.inl (GQOvoidPoint.ext (Sum.inl.inj h))
    · cases h
    · cases h
    · exact congrArg Sum.inr (GQSpreadLine.ext (Sum.inr.inj h))
  map_rel_iff' {u v} := by
    rcases u with p | l <;> rcases v with q | m <;> (rw [gqOvoidSpreadGraph_def]; exact Iff.rfl)

/-- Action of `gqOvoidSpreadGraphEmbedding` on points. -/
@[simp, grind =]
lemma gqOvoidSpreadGraphEmbedding_apply_inl {P L : Type*} [Membership P L] {O : Set P} {S : Set L}
    (p : GQOvoidPoint P O) :
    gqOvoidSpreadGraphEmbedding P L O S (Sum.inl p) = Sum.inl p.1 := by
  unfold gqOvoidSpreadGraphEmbedding; rfl

/-- Action of `gqOvoidSpreadGraphEmbedding` on lines. -/
@[simp, grind =]
lemma gqOvoidSpreadGraphEmbedding_apply_inr {P L : Type*} [Membership P L] {O : Set P} {S : Set L}
    (l : GQSpreadLine L S) :
    gqOvoidSpreadGraphEmbedding P L O S (Sum.inr l) = Sum.inr l.1 := by
  unfold gqOvoidSpreadGraphEmbedding; rfl

/-- In any thick generalized quadrangle `(P, L)`, `8 ≤ (gqOvoidSpreadGraph P L O S).egirth`. -/
theorem eight_le_egirth_gqOvoidSpreadGraph {P L : Type*} [Membership P L]
    [Configuration.IsGeneralizedQuadrangle P L] (O : Set P) (S : Set L) :
    8 ≤ (gqOvoidSpreadGraph P L O S).egirth := by
  have hGP : Configuration.IsGeneralizedPolygon P L 4 :=
    Configuration.IsGeneralizedQuadrangle.isGeneralizedPolygon_four
  rw [SimpleGraph.le_egirth]
  intro u c hc
  let f := gqOvoidSpreadGraphEmbedding P L O S
  have hc' : (c.map f.toHom).IsCycle := hc.map f.injective
  have hle := hc'.egirth_le_length
  rwa [hGP.egirth_leviGraph, SimpleGraph.Walk.length_map] at hle

end GQOvoidSpreadCarriers

/-! ### 3. Vertex Cardinalities and $q$-Regularity -/

section GQOvoidSpreadCountingAndRegularity

private lemma fintype_card_ne {α : Type*} [Fintype α] (a : α) [inst : Fintype {x : α // x ≠ a}] :
    Fintype.card {x : α // x ≠ a} = Fintype.card α - 1 := by
  classical
  rw [Subsingleton.elim inst (Subtype.fintype (fun x ↦ x ≠ a)), Fintype.card_subtype]
  have h : Finset.univ.filter (fun x : α ↦ x ≠ a) = Finset.univ.erase a := by ext x; simp [and_comm]
  rw [h, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ]

private lemma finite_points_and_lines_of_gq (P L : Type*) [Membership P L] {q : ℕ}
    [Configuration.IsGeneralizedQuadrangle P L] [Configuration.HasPolygonOrder P L q q] :
    Finite P ∧ Finite L := by
  have : Configuration.IsGeneralizedPolygon P L 4 :=
    Configuration.IsGeneralizedQuadrangle.isGeneralizedPolygon_four
  exact ⟨Configuration.HasPolygonOrder.finite_points (P := P) (L := L) (n := 4) (s := q) (t := q),
    Configuration.HasPolygonOrder.finite_lines (P := P) (L := L) (n := 4) (s := q) (t := q)⟩

variable {P L : Type*} [Membership P L] {q : ℕ}
  [Configuration.IsGeneralizedQuadrangle P L] [Configuration.HasPolygonOrder P L q q]

/-- Deleting an ovoid `O` from a generalized quadrangle of order `(q, q)` leaves `q * (q ^ 2 + 1)`
points. -/
theorem gqOvoidPoint_natCard {O : Set P} (hO : IsGQOvoid (L := L) q O) :
    Nat.card (GQOvoidPoint P O) = q * (q ^ 2 + 1) := by
  have hGP : Configuration.IsGeneralizedPolygon P L 4 :=
    Configuration.IsGeneralizedQuadrangle.isGeneralizedPolygon_four
  have ⟨hfinP, _⟩ := finite_points_and_lines_of_gq P L (q := q)
  have hO_card : O.ncard = q ^ 2 + 1 := ((isGQOvoid_iff (L := L) q O).mp hO).1
  have htot : Nat.card P = (q + 1) * (1 + q * q) :=
    Configuration.natCard_points_four (P := P) (L := L) (s := q) (t := q)
  have huniv : O ∪ {p : P | p ∉ O} = Set.univ := by ext p; simp [em]
  have hdisj : Disjoint O {p : P | p ∉ O} := Set.disjoint_left.mpr fun _ h₁ h₂ ↦ h₂ h₁
  have hsum := Set.ncard_union_eq hdisj (Set.toFinite O) (Set.toFinite _)
  rw [huniv, Set.ncard_univ, htot, hO_card, ← Nat.card_coe_set_eq] at hsum
  have hsum' : (q + 1) * (1 + q * q) = (q ^ 2 + 1) + Nat.card (GQOvoidPoint P O) := hsum
  have hring : (q + 1) * (1 + q * q) = (q ^ 2 + 1) + q * (q ^ 2 + 1) := by ring
  omega

/-- Deleting a spread `S` from a generalized quadrangle of order `(q, q)` leaves `q * (q ^ 2 + 1)`
lines. -/
theorem gqSpreadLine_natCard {S : Set L} (hS : IsGQSpread (P := P) q S) :
    Nat.card (GQSpreadLine L S) = q * (q ^ 2 + 1) := by
  have hGP : Configuration.IsGeneralizedPolygon P L 4 :=
    Configuration.IsGeneralizedQuadrangle.isGeneralizedPolygon_four
  have ⟨_, hfinL⟩ := finite_points_and_lines_of_gq P L (q := q)
  have hS_card : S.ncard = q ^ 2 + 1 := ((isGQSpread_iff (P := P) q S).mp hS).1
  have htot : Nat.card L = (q + 1) * (1 + q * q) :=
    Configuration.natCard_lines_four (P := P) (L := L) (s := q) (t := q)
  have huniv : S ∪ {l : L | l ∉ S} = Set.univ := by ext l; simp [em]
  have hdisj : Disjoint S {l : L | l ∉ S} := Set.disjoint_left.mpr fun _ h₁ h₂ ↦ h₂ h₁
  have hsum := Set.ncard_union_eq hdisj (Set.toFinite S) (Set.toFinite _)
  rw [huniv, Set.ncard_univ, htot, hS_card, ← Nat.card_coe_set_eq] at hsum
  have hsum' : (q + 1) * (1 + q * q) = (q ^ 2 + 1) + Nat.card (GQSpreadLine L S) := hsum
  have hring : (q + 1) * (1 + q * q) = (q ^ 2 + 1) + q * (q ^ 2 + 1) := by ring
  omega

/-- The Levi incidence graph `gqOvoidSpreadGraph P L O S` has `2 * q * (q ^ 2 + 1)` vertices. -/
theorem gqOvoidSpreadGraph_card {O : Set P} {S : Set L}
    (hO : IsGQOvoid (L := L) q O) (hS : IsGQSpread (P := P) q S)
    [Fintype (GQOvoidPoint P O ⊕ GQSpreadLine L S)] :
    Fintype.card (GQOvoidPoint P O ⊕ GQSpreadLine L S) = 2 * q * (q ^ 2 + 1) := by
  have ⟨_, _⟩ := finite_points_and_lines_of_gq P L (q := q)
  rw [← Nat.card_eq_fintype_card, Nat.card_sum,
    gqOvoidPoint_natCard (P := P) (L := L) (q := q) hO,
    gqSpreadLine_natCard (P := P) (L := L) (q := q) hS]
  ring

private lemma natCard_spreadLines_through {O : Set P} {S : Set L} (hS : IsGQSpread (P := P) q S)
    (p : GQOvoidPoint P O) :
    Nat.card {l : GQSpreadLine L S // p.1 ∈ l.1} = q := by
  classical
  obtain ⟨l₀, ⟨hl₀S, hpl₀⟩, hl₀_uniq⟩ := hS.existsUnique_mem_point p.1
  let m₀ : {m : L // p.1 ∈ m} := ⟨l₀, hpl₀⟩
  let e : {l : GQSpreadLine L S // p.1 ∈ l.1} ≃ {m : {m : L // p.1 ∈ m} // m ≠ m₀} :=
    { toFun := fun l ↦ ⟨⟨l.1.1, l.2⟩, fun h ↦ l.1.2 ((congrArg Subtype.val h).symm ▸ hl₀S)⟩
      invFun := fun m ↦ ⟨⟨m.1.1, fun hS' ↦ m.2 (Subtype.ext (hl₀_uniq m.1.1 ⟨hS', m.1.2⟩))⟩, m.1.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have : Finite {m : L // p.1 ∈ m} :=
    Configuration.IsPointRegular.finite_linesThrough (L := L) (r := q + 1) p.1
  cases nonempty_fintype {m : L // p.1 ∈ m}
  have hlcnt : Configuration.lineCount L p.1 = q + 1 :=
    Configuration.IsPointRegular.lineCount_eq (L := L) (r := q + 1) p.1
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, fintype_card_ne m₀,
    ← Nat.card_eq_fintype_card, ← Configuration.lineCount, hlcnt]
  omega

private lemma natCard_ovoidPoints_on {O : Set P} {S : Set L} (hO : IsGQOvoid (L := L) q O)
    (l : GQSpreadLine L S) :
    Nat.card {p : GQOvoidPoint P O // p.1 ∈ l.1} = q := by
  classical
  obtain ⟨p₀, ⟨hp₀O, hp₀l⟩, hp₀_uniq⟩ := hO.existsUnique_mem_line l.1
  let x₀ : {x : P // x ∈ l.1} := ⟨p₀, hp₀l⟩
  let e : {p : GQOvoidPoint P O // p.1 ∈ l.1} ≃ {x : {x : P // x ∈ l.1} // x ≠ x₀} :=
    { toFun := fun p ↦ ⟨⟨p.1.1, p.2⟩, fun h ↦ p.1.2 ((congrArg Subtype.val h).symm ▸ hp₀O)⟩
      invFun := fun x ↦ ⟨⟨x.1.1, fun hO' ↦ x.2 (Subtype.ext (hp₀_uniq x.1.1 ⟨hO', x.1.2⟩))⟩, x.1.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have : Finite {x : P // x ∈ l.1} :=
    Configuration.IsLineRegular.finite_pointsOn (P := P) (k := q + 1) l.1
  cases nonempty_fintype {x : P // x ∈ l.1}
  have hpcnt : Configuration.pointCount P l.1 = q + 1 :=
    Configuration.IsLineRegular.pointCount_eq (P := P) (k := q + 1) l.1
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, fintype_card_ne x₀,
    ← Nat.card_eq_fintype_card, ← Configuration.pointCount, hpcnt]
  omega

/-- When `O` is an ovoid and `S` is a spread, `gqOvoidSpreadGraph P L O S` is `q`-regular. -/
theorem gqOvoidSpreadGraph_isRegularOfDegree {O : Set P} {S : Set L}
    (hO : IsGQOvoid (L := L) q O) (hS : IsGQSpread (P := P) q S)
    [(gqOvoidSpreadGraph P L O S).LocallyFinite] :
    (gqOvoidSpreadGraph P L O S).IsRegularOfDegree q := by
  intro u
  rw [← SimpleGraph.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card]
  rcases u with p | l
  · let e : (gqOvoidSpreadGraph P L O S).neighborSet (Sum.inl p) ≃
        {l : GQSpreadLine L S // p.1 ∈ l.1} :=
      { toFun := fun ⟨v, hv⟩ ↦ match v, hv with
          | Sum.inl q, h => (gqOvoidSpreadGraph_adj_inl_inl (L := L) (S := S) p q h).elim
          | Sum.inr l, h => ⟨l, (gqOvoidSpreadGraph_adj_inl_inr p l).mp h⟩
        invFun := fun ⟨l, hl⟩ ↦ ⟨Sum.inr l, (gqOvoidSpreadGraph_adj_inl_inr p l).mpr hl⟩
        left_inv := by
          rintro ⟨p' | l, h⟩
          · exact (gqOvoidSpreadGraph_adj_inl_inl (L := L) (S := S) p p' h).elim
          · rfl
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr e]
    exact natCard_spreadLines_through (q := q) hS p
  · let e : (gqOvoidSpreadGraph P L O S).neighborSet (Sum.inr l) ≃
        {p : GQOvoidPoint P O // p.1 ∈ l.1} :=
      { toFun := fun ⟨v, hv⟩ ↦ match v, hv with
          | Sum.inl p, h => ⟨p, (gqOvoidSpreadGraph_adj_inr_inl l p).mp h⟩
          | Sum.inr m, h => (gqOvoidSpreadGraph_adj_inr_inr (P := P) (O := O) l m h).elim
        invFun := fun ⟨p, hp⟩ ↦ ⟨Sum.inl p, (gqOvoidSpreadGraph_adj_inr_inl l p).mpr hp⟩
        left_inv := by
          rintro ⟨p | m, h⟩
          · rfl
          · exact (gqOvoidSpreadGraph_adj_inr_inr (P := P) (O := O) l m h).elim
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr e]
    exact natCard_ovoidPoints_on (q := q) hO l

end GQOvoidSpreadCountingAndRegularity

/-! ### 4. Exact $8$-Cycle Count via Inclusion–Exclusion and Kiss–Miklavič–Szőnyi Theorem -/

section OvoidSpreadOctagonBijection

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

private def IsValidOSOctagon {P L : Type*} [Membership P L] {O : Set P} {S : Set L}
    (l₁ : GQSpreadLine L S) (p₂ : GQOvoidPoint P O)
    (t : GQSpreadLine L S × GQOvoidPoint P O × GQSpreadLine L S ×
      GQOvoidPoint P O × GQSpreadLine L S × GQOvoidPoint P O) : Prop :=
  let (l₃, p₄, l₅, p₆, l₇, p₈) := t
  p₂.1 ∈ l₃.1 ∧ p₄.1 ∈ l₃.1 ∧ p₄.1 ∈ l₅.1 ∧ p₆.1 ∈ l₅.1 ∧ p₆.1 ∈ l₇.1 ∧ p₈.1 ∈ l₇.1 ∧
    p₈.1 ∈ l₁.1 ∧ l₃ ≠ l₁ ∧ p₄ ≠ p₂ ∧ l₅ ≠ l₃ ∧ p₆ ≠ p₄ ∧ l₇ ≠ l₅ ∧ p₈ ≠ p₆ ∧ l₁ ≠ l₇ ∧ p₂ ≠ p₈

private def mkOSOctagonWalk {P L : Type*} [Membership P L] {O : Set P} {S : Set L}
    {l₁ : GQSpreadLine L S} {p₂ : GQOvoidPoint P O} (hp₂l₁ : p₂.1 ∈ l₁.1)
    {t : GQSpreadLine L S × GQOvoidPoint P O × GQSpreadLine L S ×
      GQOvoidPoint P O × GQSpreadLine L S × GQOvoidPoint P O}
    (ht : IsValidOSOctagon l₁ p₂ t) :
    (gqOvoidSpreadGraph P L O S).Walk (Sum.inr l₁) (Sum.inr l₁) :=
  Walk.cons ((gqOvoidSpreadGraph_adj_inr_inl l₁ p₂).mpr hp₂l₁)
    (Walk.cons ((gqOvoidSpreadGraph_adj_inl_inr p₂ _).mpr ht.1)
      (Walk.cons ((gqOvoidSpreadGraph_adj_inr_inl _ _).mpr ht.2.1)
        (Walk.cons ((gqOvoidSpreadGraph_adj_inl_inr _ _).mpr ht.2.2.1)
          (Walk.cons ((gqOvoidSpreadGraph_adj_inr_inl _ _).mpr ht.2.2.2.1)
            (Walk.cons ((gqOvoidSpreadGraph_adj_inl_inr _ _).mpr ht.2.2.2.2.1)
              (Walk.cons ((gqOvoidSpreadGraph_adj_inr_inl _ _).mpr ht.2.2.2.2.2.1)
                (Walk.cons ((gqOvoidSpreadGraph_adj_inl_inr _ _).mpr ht.2.2.2.2.2.2.1)
                  .nil)))))))

private lemma isCycle_mkOSOctagonWalk {P L : Type*} [Membership P L]
    [Configuration.IsGeneralizedQuadrangle P L] {O : Set P} {S : Set L}
    {l₁ : GQSpreadLine L S} {p₂ : GQOvoidPoint P O} (hp₂l₁ : p₂.1 ∈ l₁.1)
    {t : GQSpreadLine L S × GQOvoidPoint P O × GQSpreadLine L S ×
      GQOvoidPoint P O × GQSpreadLine L S × GQOvoidPoint P O}
    (ht : IsValidOSOctagon l₁ p₂ t) : (mkOSOctagonWalk hp₂l₁ ht).IsCycle := by
  rcases t with ⟨l₃, p₄, l₅, p₆, l₇, p₈⟩
  obtain ⟨_, _, _, _, _, _, _, hl₃₁, hp₄₂, hl₅₃, hp₆₄, hl₇₅, hp₈₆, hl₁₇, hp₂₈⟩ := ht
  refine isCycle_of_length_le_egirth (by simp [mkOSOctagonWalk])
    (by simpa [mkOSOctagonWalk] using eight_le_egirth_gqOvoidSpreadGraph O S) ?_
    (fun h ↦ hp₂₈ (Sum.inl.inj h))
  intro i hi
  have hi_le : i ≤ 6 := by
    simp only [mkOSOctagonWalk, Walk.length_cons, Walk.length_nil] at hi; omega
  rcases i with _ | _ | _ | _ | _ | _ | _ | i
  · exact fun h ↦ hl₃₁ (Sum.inr.inj h).symm
  · exact fun h ↦ hp₄₂ (Sum.inl.inj h).symm
  · exact fun h ↦ hl₅₃ (Sum.inr.inj h).symm
  · exact fun h ↦ hp₆₄ (Sum.inl.inj h).symm
  · exact fun h ↦ hl₇₅ (Sum.inr.inj h).symm
  · exact fun h ↦ hp₈₆ (Sum.inl.inj h).symm
  · exact fun h ↦ hl₁₇ (Sum.inr.inj h).symm
  · omega

private lemma edgeCycleCount_gqOS_eq_card_tuples {P L : Type*} [Membership P L]
    [Configuration.IsGeneralizedQuadrangle P L] {O : Set P} {S : Set L}
    [Fintype (GQOvoidPoint P O)] [Fintype (GQSpreadLine L S)]
    (l₁ : GQSpreadLine L S) (p₂ : GQOvoidPoint P O) (hp₂l₁ : p₂.1 ∈ l₁.1) :
    edgeCycleCount (gqOvoidSpreadGraph P L O S) 8 s(Sum.inl p₂, Sum.inr l₁) =
      (@Finset.filter _ (IsValidOSOctagon l₁ p₂) (Classical.decPred _) Finset.univ).card := by
  classical
  let G := gqOvoidSpreadGraph P L O S
  let Valid := (@Finset.filter _ (IsValidOSOctagon l₁ p₂) (Classical.decPred _) Finset.univ)
  rw [edgeCycleCount_eq_card_filter]
  let fwd : ∀ t ∈ Valid, SimpleCycle G := fun t ht ↦
    SimpleCycle.ofWalk (mkOSOctagonWalk hp₂l₁ (Finset.mem_filter.mp ht).2)
      (isCycle_mkOSOctagonWalk hp₂l₁ (Finset.mem_filter.mp ht).2)
  symm
  refine Finset.card_bij fwd ?_ ?_ ?_
  · intro t ht
    rw [Finset.mem_filter, mem_cyclesOfLength, SimpleCycle.length_ofWalk,
      SimpleCycle.mem_edges_ofWalk_iff]
    exact ⟨by simp [mkOSOctagonWalk], by simp [mkOSOctagonWalk, Sym2.eq_swap]⟩
  · intro t₁ ht₁ t₂ ht₂ heq
    have hwalk := isCycle_eq_of_ofWalk_eq_of_snd_eq
      (isCycle_mkOSOctagonWalk hp₂l₁ (Finset.mem_filter.mp ht₁).2)
      (isCycle_mkOSOctagonWalk hp₂l₁ (Finset.mem_filter.mp ht₂).2) rfl heq
    rcases t₁ with ⟨l₃, p₄, l₅, p₆, l₇, p₈⟩; rcases t₂ with ⟨l₃', p₄', l₅', p₆', l₇', p₈'⟩
    have hgv (k : ℕ) := congrArg (fun w : G.Walk (Sum.inr l₁) (Sum.inr l₁) ↦ w.getVert k) hwalk
    have h2 := hgv 2; have h3 := hgv 3; have h4 := hgv 4
    have h5 := hgv 5; have h6 := hgv 6; have h7 := hgv 7
    simp only [mkOSOctagonWalk, Walk.getVert_cons_succ, Walk.getVert_zero] at h2 h3 h4 h5 h6 h7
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
    rcases v₂ with _ | l₃; · exact (gqOvoidSpreadGraph_adj_inl_inl _ _ hw₂).elim
    rcases v₃ with p₄ | _; swap; · exact (gqOvoidSpreadGraph_adj_inr_inr _ _ hw₃).elim
    rcases v₄ with _ | l₅; · exact (gqOvoidSpreadGraph_adj_inl_inl _ _ hw₄).elim
    rcases v₅ with p₆ | _; swap; · exact (gqOvoidSpreadGraph_adj_inr_inr _ _ hw₅).elim
    rcases v₆ with _ | l₇; · exact (gqOvoidSpreadGraph_adj_inl_inl _ _ hw₆).elim
    rcases v₇ with p₈ | _; swap; · exact (gqOvoidSpreadGraph_adj_inr_inr _ _ hw₇).elim
    have hnb := isCycle_no_backtrack hc
    have hnb0 := hnb 0 (by omega); have hnb1 := hnb 1 (by omega); have hnb2 := hnb 2 (by omega)
    have hnb3 := hnb 3 (by omega); have hnb4 := hnb 4 (by omega); have hnb5 := hnb 5 (by omega)
    have hnb6 := hnb 6 (by omega); have hsp := hc.snd_ne_penultimate
    rw [hc_eq] at hnb0 hnb1 hnb2 hnb3 hnb4 hnb5 hnb6 hsp
    have hval : IsValidOSOctagon l₁ p₂ (l₃, p₄, l₅, p₆, l₇, p₈) :=
      ⟨(gqOvoidSpreadGraph_adj_inl_inr _ _).mp hw₂,
        (gqOvoidSpreadGraph_adj_inr_inl _ _).mp hw₃,
        (gqOvoidSpreadGraph_adj_inl_inr _ _).mp hw₄,
        (gqOvoidSpreadGraph_adj_inr_inl _ _).mp hw₅,
        (gqOvoidSpreadGraph_adj_inl_inr _ _).mp hw₆,
        (gqOvoidSpreadGraph_adj_inr_inl _ _).mp hw₇,
        (gqOvoidSpreadGraph_adj_inl_inr _ _).mp hw₈,
        fun h ↦ hnb0 (congrArg Sum.inr h.symm), fun h ↦ hnb1 (congrArg Sum.inl h.symm),
        fun h ↦ hnb2 (congrArg Sum.inr h.symm), fun h ↦ hnb3 (congrArg Sum.inl h.symm),
        fun h ↦ hnb4 (congrArg Sum.inr h.symm), fun h ↦ hnb5 (congrArg Sum.inl h.symm),
        fun h ↦ hnb6 (congrArg Sum.inr h.symm), fun h ↦ hsp (congrArg Sum.inl h)⟩
    refine ⟨(l₃, p₄, l₅, p₆, l₇, p₈), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hval⟩, ?_⟩
    rw [← hof]; apply SimpleCycle.ext; ext e'
    simp only [fwd, mkOSOctagonWalk, SimpleCycle.mem_edges_ofWalk_iff, hc_eq,
      Walk.edges_cons, List.mem_cons]

end OvoidSpreadOctagonBijection

section GQOvoidSpreadCycleCounting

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

private lemma not_concurrent_of_chain {P L : Type*} [Membership P L]
    [Configuration.IsGeneralizedQuadrangle P L] {p r : P} {l₁ l₂ m : L}
    (hpr : p ≠ r) (hl₁₂ : l₁ ≠ l₂) (hml₂ : m ≠ l₂)
    (hpl₁ : p ∈ l₁) (hpl₂ : p ∈ l₂) (hrl₂ : r ∈ l₂) (hrm : r ∈ m) :
    ¬ Configuration.Concurrent P m l₁ := by
  have hr_not_l₁ : r ∉ l₁ := fun h ↦
    hl₁₂ (Configuration.PartialLinear.eq_of_ne_point hpr hpl₁ h hpl₂ hrl₂)
  have hp_not_m : p ∉ m := fun h ↦
    hml₂ (Configuration.PartialLinear.eq_of_ne_point hpr h hrm hpl₂ hrl₂)
  rintro ⟨w, hwm, hwl₁⟩
  exact Configuration.IsGeneralizedQuadrangle.hasNoTriangles p r w l₂ m l₁
    hpr (fun h ↦ hp_not_m (h ▸ hwm)) (fun h ↦ hr_not_l₁ (h ▸ hwl₁))
    hml₂.symm hl₁₂.symm (fun h ↦ hr_not_l₁ (h ▸ hrm)) hpl₂ hrl₂ hrm hwm hwl₁ hpl₁

variable {P L : Type*} [Membership P L] {q : ℕ}
  [Configuration.IsGeneralizedQuadrangle P L] [Configuration.HasPolygonOrder P L q q]

private lemma card_osPointsOn_erase {O : Set P} {S : Set L} (hO : IsGQOvoid (L := L) q O)
    [Fintype (GQOvoidPoint P O)] [DecidableEq (GQOvoidPoint P O)]
    (l₁ : GQSpreadLine L S) [∀ p : GQOvoidPoint P O, Decidable (p.1 ∈ l₁.1)]
    (p₂ : GQOvoidPoint P O) (hp₂ : p₂.1 ∈ l₁.1) :
    (Finset.univ.filter fun p : GQOvoidPoint P O ↦ p.1 ∈ l₁.1 ∧ p ≠ p₂).card = q - 1 := by
  have heq : (Finset.univ.filter fun p : GQOvoidPoint P O ↦ p.1 ∈ l₁.1 ∧ p ≠ p₂) =
      (Finset.univ.filter fun p : GQOvoidPoint P O ↦ p.1 ∈ l₁.1).erase p₂ := by
    ext p; simp [and_comm]
  have hmem : p₂ ∈ Finset.univ.filter fun p : GQOvoidPoint P O ↦ p.1 ∈ l₁.1 :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp₂⟩
  rw [heq, Finset.card_erase_of_mem hmem,
    ← Fintype.card_subtype, ← Nat.card_eq_fintype_card, natCard_ovoidPoints_on (q := q) hO l₁]

private lemma card_osLinesThrough_erase {O : Set P} {S : Set L} (hS : IsGQSpread (P := P) q S)
    [Fintype (GQSpreadLine L S)] [DecidableEq (GQSpreadLine L S)]
    (p₂ : GQOvoidPoint P O) [∀ l : GQSpreadLine L S, Decidable (p₂.1 ∈ l.1)]
    (l₁ : GQSpreadLine L S) (hp₂ : p₂.1 ∈ l₁.1) :
    (Finset.univ.filter fun l : GQSpreadLine L S ↦ p₂.1 ∈ l.1 ∧ l ≠ l₁).card = q - 1 := by
  have heq : (Finset.univ.filter fun l : GQSpreadLine L S ↦ p₂.1 ∈ l.1 ∧ l ≠ l₁) =
      (Finset.univ.filter fun l : GQSpreadLine L S ↦ p₂.1 ∈ l.1).erase l₁ := by
    ext l; simp [and_comm]
  have hmem : l₁ ∈ Finset.univ.filter fun l : GQSpreadLine L S ↦ p₂.1 ∈ l.1 :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp₂⟩
  rw [heq, Finset.card_erase_of_mem hmem,
    ← Fintype.card_subtype, ← Nat.card_eq_fintype_card, natCard_spreadLines_through (q := q) hS p₂]

omit [Configuration.IsGeneralizedQuadrangle P L] in
private lemma card_allPointsOn_erase [Fintype P] [DecidableEq P]
    (l : L) [∀ x : P, Decidable (x ∈ l)] (p : P) (hp : p ∈ l) :
    (Finset.univ.filter fun x : P ↦ x ∈ l ∧ x ≠ p).card = q := by
  have heq : (Finset.univ.filter fun x : P ↦ x ∈ l ∧ x ≠ p) =
      (Finset.univ.filter fun x : P ↦ x ∈ l).erase p := by ext x; simp [and_comm]
  rw [heq, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩),
    ← Fintype.card_subtype, ← Nat.card_eq_fintype_card, ← Configuration.pointCount,
    Configuration.IsLineRegular.pointCount_eq (P := P) (k := q + 1) l]
  omega

/-- Fiber cardinality for a fixed third line `l₃`: inclusion–exclusion over triples `(p₈, l₇, p₄)`
excluding `p₄ ∈ O`, `p₆ ∈ O`, and `l₅ ∈ S` yields `(q - 1) * (q - 2) ^ 2`. -/
private lemma card_validOSOctagon_fiber {O : Set P} {S : Set L}
    (hO : IsGQOvoid (L := L) q O) (hS : IsGQSpread (P := P) q S)
    [Fintype (GQOvoidPoint P O)] [Fintype (GQSpreadLine L S)] [DecidableEq (GQSpreadLine L S)]
    (l₁ : GQSpreadLine L S) (p₂ : GQOvoidPoint P O) (hp₂l₁ : p₂.1 ∈ l₁.1)
    (l₃ : GQSpreadLine L S) (hp₂l₃ : p₂.1 ∈ l₃.1) (hl₃₁ : l₃ ≠ l₁) :
    ((@Finset.filter _ (IsValidOSOctagon l₁ p₂) (Classical.decPred _) Finset.univ).filter
      fun t : GQSpreadLine L S × GQOvoidPoint P O × GQSpreadLine L S × GQOvoidPoint P O ×
        GQSpreadLine L S × GQOvoidPoint P O ↦ t.1 = l₃).card = (q - 1) * (q - 2) ^ 2 := by
  classical
  have ⟨_, _⟩ := finite_points_and_lines_of_gq P L (q := q)
  cases nonempty_fintype P
  have hq2 : 2 ≤ q := two_le_order_of_gq P L (q := q)
  have hO_nc : ∀ x ∈ O, ∀ y ∈ O, x ≠ y → ¬ Configuration.Collinear L x y :=
    ((isGQOvoid_iff (L := L) q O).mp hO).2
  have hS_disj : ∀ m₁ ∈ S, ∀ m₂ ∈ S, m₁ ≠ m₂ → ¬ ∃ x : P, x ∈ m₁ ∧ x ∈ m₂ :=
    ((isGQSpread_iff (P := P) q S).mp hS).2
  let P' := GQOvoidPoint P O; let L' := GQSpreadLine L S
  let Valid := (@Finset.filter _ (IsValidOSOctagon l₁ p₂) (Classical.decPred _) Finset.univ)
  let P₈_set : Finset P' := Finset.univ.filter fun p₈ : P' ↦ p₈.1 ∈ l₁.1 ∧ p₈ ≠ p₂
  let L₇_set (p₈ : P') : Finset L' := Finset.univ.filter fun l₇ : L' ↦ p₈.1 ∈ l₇.1 ∧ l₇ ≠ l₁
  let P₄_set : Finset P := Finset.univ.filter fun p₄ : P ↦ p₄ ∈ l₃.1 ∧ p₄ ≠ p₂.1
  let P₈L₇ : Finset (Σ _ : P', L') := P₈_set.sigma L₇_set
  let Ω : Finset (P' × L' × P) := Finset.univ.filter fun u ↦
    u.1.1 ∈ l₁.1 ∧ u.1 ≠ p₂ ∧ u.1.1 ∈ u.2.1.1 ∧ u.2.1 ≠ l₁ ∧ u.2.2 ∈ l₃.1 ∧ u.2.2 ≠ p₂.1
  let A : Finset (P' × L' × P) := Ω.filter fun u ↦ u.2.2 ∈ O
  let B : Finset (P' × L' × P) := Ω.filter fun u ↦
    ∃ x ∈ O, x ∈ u.2.1.1 ∧ Configuration.Collinear L u.2.2 x
  let C : Finset (P' × L' × P) := Ω.filter fun u ↦
    ∃ m ∈ S, u.2.2 ∈ m ∧ Configuration.Concurrent P m u.2.1.1
  have hnc_l₇_l₃ : ∀ {p₈ : P'} {l₇ : L'},
      p₈.1 ∈ l₁.1 → p₈ ≠ p₂ → p₈.1 ∈ l₇.1 → l₇ ≠ l₁ → ¬ Configuration.Concurrent P l₇.1 l₃.1 :=
    fun hp₈l₁ hp₈₂ hp₈l₇ hl₇₁ ↦ not_concurrent_of_chain
      (fun h ↦ hp₈₂ (GQOvoidPoint.ext h.symm)) (fun h ↦ hl₃₁ (GQSpreadLine.ext h))
      (fun h ↦ hl₇₁ (GQSpreadLine.ext h)) hp₂l₃ hp₂l₁ hp₈l₁ hp₈l₇
  have hnc_s₄_l₁ : ∀ {p₄ : P} {m : L},
      p₄ ∈ l₃.1 → p₄ ≠ p₂.1 → m ≠ l₃.1 → p₄ ∈ m → ¬ Configuration.Concurrent P m l₁.1 :=
    fun hp₄l₃ hp₄₂ hm₃ hp₄m ↦ not_concurrent_of_chain
      hp₄₂.symm (fun h ↦ hl₃₁ (GQSpreadLine.ext h.symm)) hm₃ hp₂l₁ hp₂l₃ hp₄l₃ hp₄m
  -- Helper: unique line `l₇ ∈ L'` for `(p₈, p₄)` in `C`.
  have hC_exists : ∀ {p₈ : P'} {p₄ : P},
      p₈.1 ∈ l₁.1 → p₈ ≠ p₂ → p₄ ∈ l₃.1 → p₄ ≠ p₂.1 →
      ∃ l₇ : L', (p₈, l₇, p₄) ∈ C := by
    intro p₈ p₄ hp₈l₁ hp₈₂ hp₄l₃ hp₄₂
    obtain ⟨s₄, ⟨hs₄S, hp₄s₄⟩, _⟩ := hS.existsUnique_mem_point p₄
    have hs₄_ne_l₃ : s₄ ≠ l₃.1 := fun h' ↦ l₃.2 (h' ▸ hs₄S)
    have hnc_s₄ := hnc_s₄_l₁ hp₄l₃ hp₄₂ hs₄_ne_l₃ hp₄s₄
    have hp₈_not_s₄ : p₈.1 ∉ s₄ := fun h' ↦ hnc_s₄ ⟨p₈.1, h', hp₈l₁⟩
    let l₇_val := Configuration.IsGeneralizedQuadrangle.projLine hp₈_not_s₄
    let x := Configuration.IsGeneralizedQuadrangle.projPoint hp₈_not_s₄
    have hp₈l₇ : p₈.1 ∈ l₇_val := Configuration.IsGeneralizedQuadrangle.mem_projLine hp₈_not_s₄
    have hxl₇ : x ∈ l₇_val :=
      Configuration.IsGeneralizedQuadrangle.projPoint_mem_projLine hp₈_not_s₄
    have hxs₄ : x ∈ s₄ := Configuration.IsGeneralizedQuadrangle.projPoint_mem hp₈_not_s₄
    have hl₇_ne_l₁ : l₇_val ≠ l₁.1 := fun h' ↦ hnc_s₄ ⟨x, hxs₄, h' ▸ hxl₇⟩
    have hl₇_notS : l₇_val ∉ S := fun h' ↦
      hS_disj l₇_val h' s₄ hs₄S (Configuration.IsGeneralizedQuadrangle.projLine_ne hp₈_not_s₄)
        ⟨x, hxl₇, hxs₄⟩
    exact ⟨⟨l₇_val, hl₇_notS⟩, Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp₈l₁, hp₈₂, hp₈l₇,
        fun h' ↦ hl₇_ne_l₁ (congrArg Subtype.val h'), hp₄l₃, hp₄₂⟩,
        s₄, hs₄S, hp₄s₄, ⟨x, hxs₄, hxl₇⟩⟩⟩
  have hC_uniq : ∀ {p₈ : P'} {p₄ : P} {l₇₁ l₇₂ : L'},
      (p₈, l₇₁, p₄) ∈ C → (p₈, l₇₂, p₄) ∈ C → l₇₁ = l₇₂ := by
    intro p₈ p₄ l₇₁ l₇₂ h₁ h₂
    obtain ⟨hΩ₁, m₁, hm₁S, hp₄m₁, x₁, hx₁m₁, hx₁l₇₁⟩ := Finset.mem_filter.mp h₁
    obtain ⟨hΩ₂, m₂, hm₂S, hp₄m₂, x₂, hx₂m₂, hx₂l₇₂⟩ := Finset.mem_filter.mp h₂
    obtain ⟨_, hp₈l₁, _, hp₈l₇₁, _, hp₄l₃, hp₄₂⟩ := Finset.mem_filter.mp hΩ₁
    obtain ⟨_, _, _, hp₈l₇₂, -⟩ := Finset.mem_filter.mp hΩ₂
    obtain ⟨s₄, _, hs₄_uniq⟩ := hS.existsUnique_mem_point p₄
    have hm₁_eq : m₁ = s₄ := hs₄_uniq m₁ ⟨hm₁S, hp₄m₁⟩
    have hm₂_eq : m₂ = s₄ := hs₄_uniq m₂ ⟨hm₂S, hp₄m₂⟩
    rw [hm₁_eq] at hm₁S hp₄m₁ hx₁m₁; rw [hm₂_eq] at hx₂m₂
    have hs₄_ne_l₃ : s₄ ≠ l₃.1 := fun h' ↦ l₃.2 (h' ▸ hm₁S)
    have hp₈_not_s₄ : p₈.1 ∉ s₄ := fun h' ↦
      hnc_s₄_l₁ hp₄l₃ hp₄₂ hs₄_ne_l₃ hp₄m₁ ⟨p₈.1, h', hp₈l₁⟩
    exact GQSpreadLine.ext <|
      (Configuration.IsGeneralizedQuadrangle.projLine_unique hp₈_not_s₄
        hp₈l₇₁ hx₁l₇₁ hx₁m₁).trans
        (Configuration.IsGeneralizedQuadrangle.projLine_unique hp₈_not_s₄
          hp₈l₇₂ hx₂l₇₂ hx₂m₂).symm
  -- Step 1: Biject the `l₃`-fiber of valid octagons with `Ω \ (A ∪ B ∪ C)`.
  have hfib_bij : (Valid.filter fun t ↦ t.1 = l₃).card = (Ω \ (A ∪ B ∪ C)).card := by
    refine Finset.card_bij (fun t _ ↦ (t.2.2.2.2.2, t.2.2.2.2.1, t.2.1.1)) ?_ ?_ ?_
    · rintro ⟨l₃', p₄, l₅, p₆, l₇, p₈⟩ ht
      rcases Finset.mem_filter.mp ht with ⟨hvt, hl₃'_eq⟩
      change l₃' = l₃ at hl₃'_eq; subst hl₃'_eq
      obtain ⟨_, _, hp₄l₃, hp₄l₅, hp₆l₅, hp₆l₇, hp₈l₇, hp₈l₁,
        _, hp₄₂, _, _, _, _, hl₁₇, hp₂₈⟩ := Finset.mem_filter.mp hvt
      have hΩ : (p₈, l₇, p₄.1) ∈ Ω := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hp₈l₁, hp₂₈.symm, hp₈l₇, hl₁₇.symm, hp₄l₃,
          fun h ↦ hp₄₂ (GQOvoidPoint.ext h)⟩
      have hp₄_not_l₇ : p₄.1 ∉ l₇.1 := fun h ↦
        hnc_l₇_l₃ hp₈l₁ hp₂₈.symm hp₈l₇ hl₁₇.symm ⟨p₄.1, h, hp₄l₃⟩
      refine Finset.mem_sdiff.mpr ⟨hΩ, fun hun ↦ ?_⟩
      simp only [Finset.mem_union] at hun
      rcases hun with (hA | hB) | hC
      · exact p₄.2 (Finset.mem_filter.mp hA).2
      · obtain ⟨x, hxO, hxl₇, hcol⟩ := (Finset.mem_filter.mp hB).2
        have hxeq : x = p₆.1 :=
          (Configuration.IsGeneralizedQuadrangle.projPoint_unique hp₄_not_l₇ hxl₇ hcol).trans
            (Configuration.IsGeneralizedQuadrangle.projPoint_unique hp₄_not_l₇ hp₆l₇
              ⟨l₅.1, hp₄l₅, hp₆l₅⟩).symm
        exact p₆.2 (hxeq ▸ hxO)
      · obtain ⟨m, hmS, hp₄m, x, hxm, hxl₇⟩ := (Finset.mem_filter.mp hC).2
        have hmeq : m = l₅.1 :=
          (Configuration.IsGeneralizedQuadrangle.projLine_unique hp₄_not_l₇ hp₄m hxm hxl₇).trans
            (Configuration.IsGeneralizedQuadrangle.projLine_unique hp₄_not_l₇ hp₄l₅
              hp₆l₅ hp₆l₇).symm
        exact l₅.2 (hmeq ▸ hmS)
    · rintro ⟨l₃₁, p₄₁, l₅₁, p₆₁, l₇₁, p₈₁⟩ ht₁ ⟨l₃₂, p₄₂, l₅₂, p₆₂, l₇₂, p₈₂⟩ ht₂ heq
      rcases Finset.mem_filter.mp ht₁ with ⟨hv₁, hl₃₁_eq⟩
      rcases Finset.mem_filter.mp ht₂ with ⟨hv₂, hl₃₂_eq⟩
      change l₃₁ = l₃ at hl₃₁_eq; change l₃₂ = l₃ at hl₃₂_eq
      subst hl₃₁_eq; subst hl₃₂_eq
      rcases Prod.mk.inj heq with ⟨hp₈_eq, heq'⟩
      rcases Prod.mk.inj heq' with ⟨hl₇_eq, hp₄_val⟩
      change p₈₁ = p₈₂ at hp₈_eq; change l₇₁ = l₇₂ at hl₇_eq
      have hp₄_eq : p₄₁ = p₄₂ := GQOvoidPoint.ext hp₄_val
      subst hp₈_eq; subst hl₇_eq; subst hp₄_eq
      obtain ⟨_, _, hp₄l₃, hp₄l₅₁, hp₆₁l₅₁, hp₆₁l₇, hp₈l₇, hp₈l₁, _, _, _, _, _, _, hl₁₇, hp₂₈⟩ :=
        Finset.mem_filter.mp hv₁
      obtain ⟨_, _, _, hp₄l₅₂, hp₆₂l₅₂, hp₆₂l₇, -⟩ := Finset.mem_filter.mp hv₂
      have hp₄_not_l₇ : p₄₁.1 ∉ l₇₁.1 := fun h ↦
        hnc_l₇_l₃ hp₈l₁ hp₂₈.symm hp₈l₇ hl₁₇.symm ⟨p₄₁.1, h, hp₄l₃⟩
      have hp₆_eq : p₆₁ = p₆₂ := GQOvoidPoint.ext <|
        (Configuration.IsGeneralizedQuadrangle.projPoint_unique hp₄_not_l₇ hp₆₁l₇
          ⟨l₅₁.1, hp₄l₅₁, hp₆₁l₅₁⟩).trans
          (Configuration.IsGeneralizedQuadrangle.projPoint_unique hp₄_not_l₇ hp₆₂l₇
            ⟨l₅₂.1, hp₄l₅₂, hp₆₂l₅₂⟩).symm
      have hl₅_eq : l₅₁ = l₅₂ := GQSpreadLine.ext <|
        (Configuration.IsGeneralizedQuadrangle.projLine_unique hp₄_not_l₇
          hp₄l₅₁ hp₆₁l₅₁ hp₆₁l₇).trans
          (Configuration.IsGeneralizedQuadrangle.projLine_unique hp₄_not_l₇
            hp₄l₅₂ hp₆₂l₅₂ hp₆₂l₇).symm
      subst hp₆_eq; subst hl₅_eq; rfl
    · rintro ⟨p₈, l₇, p₄_val⟩ hu
      rcases Finset.mem_sdiff.mp hu with ⟨hΩ, hnot⟩
      obtain ⟨_, hp₈l₁, hp₈₂, hp₈l₇, hl₇₁, hp₄l₃, hp₄₂⟩ := Finset.mem_filter.mp hΩ
      simp only [Finset.mem_union, not_or] at hnot
      obtain ⟨⟨hnotA, hnotB⟩, hnotC⟩ := hnot
      have hp₄_notO : p₄_val ∉ O := fun h ↦ hnotA (Finset.mem_filter.mpr ⟨hΩ, h⟩)
      have hnc := hnc_l₇_l₃ hp₈l₁ hp₈₂ hp₈l₇ hl₇₁
      have hp₄_not_l₇ : p₄_val ∉ l₇.1 := fun h ↦ hnc ⟨p₄_val, h, hp₄l₃⟩
      let p₆_val := Configuration.IsGeneralizedQuadrangle.projPoint hp₄_not_l₇
      let l₅_val := Configuration.IsGeneralizedQuadrangle.projLine hp₄_not_l₇
      have hp₄l₅ : p₄_val ∈ l₅_val := Configuration.IsGeneralizedQuadrangle.mem_projLine hp₄_not_l₇
      have hp₆l₅ : p₆_val ∈ l₅_val :=
        Configuration.IsGeneralizedQuadrangle.projPoint_mem_projLine hp₄_not_l₇
      have hp₆l₇ : p₆_val ∈ l₇.1 := Configuration.IsGeneralizedQuadrangle.projPoint_mem hp₄_not_l₇
      have hp₆_notO : p₆_val ∉ O := fun h ↦ hnotB
        (Finset.mem_filter.mpr ⟨hΩ, p₆_val, h, hp₆l₇, ⟨l₅_val, hp₄l₅, hp₆l₅⟩⟩)
      have hl₅_notS : l₅_val ∉ S := fun h ↦ hnotC
        (Finset.mem_filter.mpr ⟨hΩ, l₅_val, h, hp₄l₅, ⟨p₆_val, hp₆l₅, hp₆l₇⟩⟩)
      have hl₅_ne_l₃ : l₅_val ≠ l₃.1 := fun h ↦ hnc ⟨p₆_val, hp₆l₇, h ▸ hp₆l₅⟩
      have hp₆_ne_p₈ : p₆_val ≠ p₈.1 := fun h ↦
        hnc_s₄_l₁ hp₄l₃ hp₄₂ hl₅_ne_l₃ hp₄l₅ ⟨p₈.1, h ▸ hp₆l₅, hp₈l₁⟩
      refine ⟨(l₃, ⟨p₄_val, hp₄_notO⟩, ⟨l₅_val, hl₅_notS⟩, ⟨p₆_val, hp₆_notO⟩, l₇, p₈),
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp₂l₃, hp₄l₃, hp₄l₅,
          hp₆l₅, hp₆l₇, hp₈l₇, hp₈l₁, hl₃₁, fun h ↦ hp₄₂ (congrArg Subtype.val h),
          fun h ↦ hl₅_ne_l₃ (congrArg Subtype.val h),
          fun h ↦ hp₄_not_l₇ (by
            have hEq : p₆_val = p₄_val := congrArg Subtype.val h
            exact hEq ▸ hp₆l₇),
          fun h ↦ Configuration.IsGeneralizedQuadrangle.projLine_ne hp₄_not_l₇
            (congrArg Subtype.val h).symm,
          fun h ↦ hp₆_ne_p₈ (congrArg Subtype.val h).symm, hl₇₁.symm, hp₈₂.symm⟩, rfl⟩, rfl⟩
  -- Step 2: Cardinalities of `P₈_set`, `P₈L₇`, `P₄_set`, and `Ω`.
  have hP₈_card : P₈_set.card = q - 1 := card_osPointsOn_erase (q := q) hO l₁ p₂ hp₂l₁
  have hP₈L₇_card : P₈L₇.card = (q - 1) * (q - 1) := by
    rw [Finset.card_sigma]
    have hfib : ∀ p₈ ∈ P₈_set, (L₇_set p₈).card = q - 1 := fun p₈ hp₈ ↦
      card_osLinesThrough_erase (q := q) hS p₈ l₁ (Finset.mem_filter.mp hp₈).2.1
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, hP₈_card]
  have hP₄_card : P₄_set.card = q := card_allPointsOn_erase (q := q) l₃.1 p₂.1 hp₂l₃
  have hΩ_card : Ω.card = (q - 1) * (q - 1) * q := by
    have hbij : Ω.card = (P₈L₇ ×ˢ P₄_set).card := by
      refine Finset.card_bij (fun u _ ↦ (⟨u.1, u.2.1⟩, u.2.2)) ?_ ?_ ?_
      · rintro ⟨p₈, l₇, p₄⟩ hu
        obtain ⟨_, hp₈l₁, hp₈₂, hp₈l₇, hl₇₁, hp₄l₃, hp₄₂⟩ := Finset.mem_filter.mp hu
        exact Finset.mem_product.mpr ⟨Finset.mem_sigma.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp₈l₁, hp₈₂⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp₈l₇, hl₇₁⟩⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp₄l₃, hp₄₂⟩⟩
      · rintro ⟨_, _, _⟩ _ ⟨_, _, _⟩ _ h
        rcases Prod.mk.inj h with ⟨h1, rfl⟩; cases h1; rfl
      · rintro ⟨⟨p₈, l₇⟩, p₄⟩ h
        rcases Finset.mem_product.mp h with ⟨h1, h2⟩
        rcases Finset.mem_sigma.mp h1 with ⟨hp₈, hl₇⟩
        obtain ⟨_, hp₈l₁, hp₈₂⟩ := Finset.mem_filter.mp hp₈
        obtain ⟨_, hp₈l₇, hl₇₁⟩ := Finset.mem_filter.mp hl₇
        obtain ⟨_, hp₄l₃, hp₄₂⟩ := Finset.mem_filter.mp h2
        exact ⟨(p₈, l₇, p₄),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp₈l₁, hp₈₂, hp₈l₇, hl₇₁, hp₄l₃, hp₄₂⟩, rfl⟩
    rw [hbij, Finset.card_product, hP₈L₇_card, hP₄_card]
  -- Step 3: Cardinalities of `A`, `B`, and `C`.
  obtain ⟨o₃, ⟨ho₃O, ho₃l₃⟩, ho₃_uniq⟩ := hO.existsUnique_mem_line l₃.1
  have ho₃_ne_p₂ : o₃ ≠ p₂.1 := fun h ↦ p₂.2 (h ▸ ho₃O)
  have hA_card : A.card = (q - 1) * (q - 1) := by
    rw [← hP₈L₇_card]
    refine Finset.card_bij (fun u _ ↦ (⟨u.1, u.2.1⟩ : Σ _ : P', L')) ?_ ?_ ?_
    · rintro ⟨p₈, l₇, p₄⟩ hu
      obtain ⟨_, hp₈l₁, hp₈₂, hp₈l₇, hl₇₁, -⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hu).1
      exact Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp₈l₁, hp₈₂⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp₈l₇, hl₇₁⟩⟩
    · rintro ⟨p₈₁, l₇₁, p₄₁⟩ hu₁ ⟨p₈₂, l₇₂, p₄₂⟩ hu₂ h
      cases h
      have h1 := Finset.mem_filter.mp hu₁; have h2 := Finset.mem_filter.mp hu₂
      rw [ho₃_uniq p₄₁ ⟨h1.2, (Finset.mem_filter.mp h1.1).2.2.2.2.2.1⟩,
        ho₃_uniq p₄₂ ⟨h2.2, (Finset.mem_filter.mp h2.1).2.2.2.2.2.1⟩]
    · rintro ⟨p₈, l₇⟩ h
      rcases Finset.mem_sigma.mp h with ⟨hp₈, hl₇⟩
      obtain ⟨_, hp₈l₁, hp₈₂⟩ := Finset.mem_filter.mp hp₈
      obtain ⟨_, hp₈l₇, hl₇₁⟩ := Finset.mem_filter.mp hl₇
      exact ⟨(p₈, l₇, o₃), Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp₈l₁, hp₈₂, hp₈l₇, hl₇₁, ho₃l₃, ho₃_ne_p₂⟩,
          ho₃O⟩, rfl⟩
  have hB_card : B.card = (q - 1) * (q - 1) := by
    rw [← hP₈L₇_card]
    refine Finset.card_bij (fun u _ ↦ (⟨u.1, u.2.1⟩ : Σ _ : P', L')) ?_ ?_ ?_
    · rintro ⟨p₈, l₇, p₄⟩ hu
      obtain ⟨_, hp₈l₁, hp₈₂, hp₈l₇, hl₇₁, -⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hu).1
      exact Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp₈l₁, hp₈₂⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp₈l₇, hl₇₁⟩⟩
    · rintro ⟨p₈₁, l₇₁, p₄₁⟩ hu₁ ⟨p₈₂, l₇₂, p₄₂⟩ hu₂ h
      cases h
      obtain ⟨hΩ₁, x₁, hx₁O, hx₁l₇, hcol₁⟩ := Finset.mem_filter.mp hu₁
      obtain ⟨hΩ₂, x₂, hx₂O, hx₂l₇, hcol₂⟩ := Finset.mem_filter.mp hu₂
      obtain ⟨_, hp₈l₁, hp₈₂, hp₈l₇, hl₇₁, hp₄₁l₃, _⟩ := Finset.mem_filter.mp hΩ₁
      obtain ⟨_, _, _, _, _, hp₄₂l₃, _⟩ := Finset.mem_filter.mp hΩ₂
      obtain ⟨_, _, ho₇_uniq⟩ := hO.existsUnique_mem_line l₇₁.1
      have hx_eq : x₁ = x₂ :=
        (ho₇_uniq x₁ ⟨hx₁O, hx₁l₇⟩).trans (ho₇_uniq x₂ ⟨hx₂O, hx₂l₇⟩).symm
      subst hx_eq
      have hx_not_l₃ : x₁ ∉ l₃.1 := fun h' ↦ hnc_l₇_l₃ hp₈l₁ hp₈₂ hp₈l₇ hl₇₁ ⟨x₁, hx₁l₇, h'⟩
      have hp₄_eq : p₄₁ = p₄₂ :=
        (Configuration.IsGeneralizedQuadrangle.projPoint_unique hx_not_l₃ hp₄₁l₃ hcol₁.symm).trans
          (Configuration.IsGeneralizedQuadrangle.projPoint_unique hx_not_l₃ hp₄₂l₃ hcol₂.symm).symm
      rw [hp₄_eq]
    · rintro ⟨p₈, l₇⟩ h
      rcases Finset.mem_sigma.mp h with ⟨hp₈, hl₇⟩
      obtain ⟨_, hp₈l₁, hp₈₂⟩ := Finset.mem_filter.mp hp₈
      obtain ⟨_, hp₈l₇, hl₇₁⟩ := Finset.mem_filter.mp hl₇
      obtain ⟨o₇, ⟨ho₇O, ho₇l₇⟩, _⟩ := hO.existsUnique_mem_line l₇.1
      have ho₇_not_l₃ : o₇ ∉ l₃.1 := fun h' ↦ hnc_l₇_l₃ hp₈l₁ hp₈₂ hp₈l₇ hl₇₁ ⟨o₇, ho₇l₇, h'⟩
      let p₄ := Configuration.IsGeneralizedQuadrangle.projPoint ho₇_not_l₃
      have hp₄l₃ : p₄ ∈ l₃.1 := Configuration.IsGeneralizedQuadrangle.projPoint_mem ho₇_not_l₃
      have hcol : Configuration.Collinear L o₇ p₄ :=
        Configuration.IsGeneralizedQuadrangle.projPoint_collinear ho₇_not_l₃
      have hp₂_not_l₇ : p₂.1 ∉ l₇.1 := fun h' ↦ hl₇₁ (GQSpreadLine.ext
        (Configuration.PartialLinear.eq_of_ne_point (fun h'' ↦ hp₈₂ (GQOvoidPoint.ext h''))
          hp₈l₇ h' hp₈l₁ hp₂l₁))
      have hp₄_ne_p₂ : p₄ ≠ p₂.1 := fun h' ↦ p₈.2 <| by
        have ho₇_eq_p₈ : o₇ = p₈.1 :=
          (Configuration.IsGeneralizedQuadrangle.projPoint_unique hp₂_not_l₇ ho₇l₇
            (h' ▸ hcol).symm).trans
            (Configuration.IsGeneralizedQuadrangle.projPoint_unique hp₂_not_l₇ hp₈l₇
              ⟨l₁.1, hp₂l₁, hp₈l₁⟩).symm
        exact ho₇_eq_p₈ ▸ ho₇O
      exact ⟨(p₈, l₇, p₄), Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp₈l₁, hp₈₂, hp₈l₇, hl₇₁, hp₄l₃, hp₄_ne_p₂⟩,
          o₇, ho₇O, ho₇l₇, hcol.symm⟩, rfl⟩
  have hC_card : C.card = (q - 1) * q := by
    rw [← hP₈_card, ← hP₄_card, ← Finset.card_product]
    refine Finset.card_bij (fun u _ ↦ (u.1, u.2.2)) ?_ ?_ ?_
    · rintro ⟨p₈, l₇, p₄⟩ hu
      obtain ⟨_, hp₈l₁, hp₈₂, _, _, hp₄l₃, hp₄₂⟩ :=
        Finset.mem_filter.mp (Finset.mem_filter.mp hu).1
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp₈l₁, hp₈₂⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp₄l₃, hp₄₂⟩⟩
    · rintro ⟨p₈₁, l₇₁, p₄₁⟩ hu₁ ⟨p₈₂, l₇₂, p₄₂⟩ hu₂ h
      rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      rw [hC_uniq hu₁ hu₂]
    · rintro ⟨p₈, p₄⟩ h
      rcases Finset.mem_product.mp h with ⟨hp₈, hp₄⟩
      obtain ⟨_, hp₈l₁, hp₈₂⟩ := Finset.mem_filter.mp hp₈
      obtain ⟨_, hp₄l₃, hp₄₂⟩ := Finset.mem_filter.mp hp₄
      obtain ⟨l₇, hl₇C⟩ := hC_exists hp₈l₁ hp₈₂ hp₄l₃ hp₄₂
      exact ⟨(p₈, l₇, p₄), hl₇C, rfl⟩
  -- Step 4: Pairwise intersections `A ∩ B = ∅`, `|A ∩ C| = q - 1`, `|B ∩ C| = q - 1`.
  have hAB_disj : Disjoint A B := Finset.disjoint_left.mpr fun ⟨p₈, l₇, p₄⟩ hA hB ↦ by
    obtain ⟨hΩ, hp₄O⟩ := Finset.mem_filter.mp hA
    obtain ⟨_, x, hxO, hxl₇, hcol⟩ := Finset.mem_filter.mp hB
    obtain ⟨_, hp₈l₁, hp₈₂, hp₈l₇, hl₇₁, hp₄l₃, _⟩ := Finset.mem_filter.mp hΩ
    have hp₄_ne_x : p₄ ≠ x := fun h' ↦
      hnc_l₇_l₃ hp₈l₁ hp₈₂ hp₈l₇ hl₇₁ ⟨p₄, h' ▸ hxl₇, hp₄l₃⟩
    exact hO_nc p₄ hp₄O x hxO hp₄_ne_x hcol
  have hAC_card : (A ∩ C).card = q - 1 := by
    rw [← hP₈_card]
    refine Finset.card_bij (fun u _ ↦ u.1) ?_ ?_ ?_
    · rintro ⟨p₈, l₇, p₄⟩ hu
      obtain ⟨_, hp₈l₁, hp₈₂, -⟩ :=
        Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_inter.mp hu).1).1
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp₈l₁, hp₈₂⟩
    · rintro ⟨p₈₁, l₇₁, p₄₁⟩ hu₁ ⟨p₈₂, l₇₂, p₄₂⟩ hu₂ h
      change p₈₁ = p₈₂ at h; subst h
      obtain ⟨hA₁, hC₁⟩ := Finset.mem_inter.mp hu₁
      obtain ⟨hA₂, hC₂⟩ := Finset.mem_inter.mp hu₂
      have hp₄₁ : p₄₁ = o₃ := ho₃_uniq p₄₁
        ⟨(Finset.mem_filter.mp hA₁).2,
          (Finset.mem_filter.mp (Finset.mem_filter.mp hA₁).1).2.2.2.2.2.1⟩
      have hp₄₂ : p₄₂ = o₃ := ho₃_uniq p₄₂
        ⟨(Finset.mem_filter.mp hA₂).2,
          (Finset.mem_filter.mp (Finset.mem_filter.mp hA₂).1).2.2.2.2.2.1⟩
      have hp₄_eq : p₄₁ = p₄₂ := hp₄₁.trans hp₄₂.symm
      subst hp₄_eq
      rw [hC_uniq hC₁ hC₂]
    · intro p₈ hp₈
      obtain ⟨_, hp₈l₁, hp₈₂⟩ := Finset.mem_filter.mp hp₈
      obtain ⟨l₇, hl₇C⟩ := hC_exists hp₈l₁ hp₈₂ ho₃l₃ ho₃_ne_p₂
      exact ⟨(p₈, l₇, o₃), Finset.mem_inter.mpr
        ⟨Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hl₇C).1, ho₃O⟩, hl₇C⟩, rfl⟩
  let P₄_good : Finset P' := Finset.univ.filter fun p₄ : P' ↦ p₄.1 ∈ l₃.1 ∧ p₄ ≠ p₂
  have hP₄_good_card : P₄_good.card = q - 1 := card_osPointsOn_erase (q := q) hO l₃ p₂ hp₂l₃
  have hBC_card : (B ∩ C).card = q - 1 := by
    rw [← hP₄_good_card]
    refine Finset.card_bij
      (fun u hu ↦ ⟨u.2.2, fun hO' ↦ Finset.disjoint_left.mp hAB_disj
        (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_inter.mp hu).1).1, hO'⟩)
        (Finset.mem_inter.mp hu).1⟩) ?_ ?_ ?_
    · rintro ⟨p₈, l₇, p₄⟩ hu
      obtain ⟨_, _, _, _, _, hp₄l₃, hp₄₂⟩ :=
        Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_inter.mp hu).1).1
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp₄l₃,
        fun h' ↦ hp₄₂ (congrArg Subtype.val h')⟩
    · rintro ⟨p₈₁, l₇₁, p₄₁⟩ hu₁ ⟨p₈₂, l₇₂, p₄₂⟩ hu₂ h
      have hp₄_eq : p₄₁ = p₄₂ := congrArg Subtype.val h; subst hp₄_eq
      obtain ⟨hB₁, hC₁⟩ := Finset.mem_inter.mp hu₁
      obtain ⟨hB₂, hC₂⟩ := Finset.mem_inter.mp hu₂
      obtain ⟨hΩ₁, x₁, hx₁O, hx₁l₇₁, hcol₁⟩ := Finset.mem_filter.mp hB₁
      obtain ⟨hΩ₂, x₂, hx₂O, hx₂l₇₂, hcol₂⟩ := Finset.mem_filter.mp hB₂
      obtain ⟨_, m₁, hm₁S, hp₄m₁, y₁, hy₁m₁, hy₁l₇₁⟩ := Finset.mem_filter.mp hC₁
      obtain ⟨_, m₂, hm₂S, hp₄m₂, y₂, hy₂m₂, hy₂l₇₂⟩ := Finset.mem_filter.mp hC₂
      obtain ⟨_, hp₈₁l₁, hp₈₁₂, hp₈₁l₇₁, hl₇₁₁, hp₄l₃, hp₄₂⟩ := Finset.mem_filter.mp hΩ₁
      obtain ⟨_, hp₈₂l₁, hp₈₂₂, hp₈₂l₇₂, hl₇₂₁, -⟩ := Finset.mem_filter.mp hΩ₂
      obtain ⟨s₄, _, hs₄_uniq⟩ := hS.existsUnique_mem_point p₄₁
      have hm₁_eq : m₁ = s₄ := hs₄_uniq m₁ ⟨hm₁S, hp₄m₁⟩
      have hm₂_eq : m₂ = s₄ := hs₄_uniq m₂ ⟨hm₂S, hp₄m₂⟩
      rw [hm₁_eq] at hm₁S hp₄m₁ hy₁m₁; rw [hm₂_eq] at hy₂m₂
      have hp₄_not_l₇₁ : p₄₁ ∉ l₇₁.1 := fun h' ↦
        hnc_l₇_l₃ hp₈₁l₁ hp₈₁₂ hp₈₁l₇₁ hl₇₁₁ ⟨p₄₁, h', hp₄l₃⟩
      have hp₄_not_l₇₂ : p₄₁ ∉ l₇₂.1 := fun h' ↦
        hnc_l₇_l₃ hp₈₂l₁ hp₈₂₂ hp₈₂l₇₂ hl₇₂₁ ⟨p₄₁, h', hp₄l₃⟩
      have hx₁_eq_y₁ : x₁ = y₁ :=
        (Configuration.IsGeneralizedQuadrangle.projPoint_unique hp₄_not_l₇₁ hx₁l₇₁ hcol₁).trans
          (Configuration.IsGeneralizedQuadrangle.projPoint_unique hp₄_not_l₇₁ hy₁l₇₁
            ⟨s₄, hp₄m₁, hy₁m₁⟩).symm
      have hx₂_eq_y₂ : x₂ = y₂ :=
        (Configuration.IsGeneralizedQuadrangle.projPoint_unique hp₄_not_l₇₂ hx₂l₇₂ hcol₂).trans
          (Configuration.IsGeneralizedQuadrangle.projPoint_unique hp₄_not_l₇₂ hy₂l₇₂
            ⟨s₄, hp₄m₁, hy₂m₂⟩).symm
      obtain ⟨_, _, hos_uniq⟩ := hO.existsUnique_mem_line s₄
      have hx_eq : x₁ = x₂ :=
        (hos_uniq x₁ ⟨hx₁O, hx₁_eq_y₁ ▸ hy₁m₁⟩).trans
          (hos_uniq x₂ ⟨hx₂O, hx₂_eq_y₂ ▸ hy₂m₂⟩).symm
      subst hx_eq
      have hs₄_ne_l₃ : s₄ ≠ l₃.1 := fun h' ↦ l₃.2 (h' ▸ hm₁S)
      have hx_not_l₁ : x₁ ∉ l₁.1 := fun h' ↦
        hnc_s₄_l₁ hp₄l₃ hp₄₂ hs₄_ne_l₃ hp₄m₁ ⟨x₁, hx₁_eq_y₁ ▸ hy₁m₁, h'⟩
      have hp₈_eq : p₈₁ = p₈₂ := GQOvoidPoint.ext <|
        (Configuration.IsGeneralizedQuadrangle.projPoint_unique hx_not_l₁ hp₈₁l₁
          ⟨l₇₁.1, hx₁l₇₁, hp₈₁l₇₁⟩).trans
          (Configuration.IsGeneralizedQuadrangle.projPoint_unique hx_not_l₁ hp₈₂l₁
            ⟨l₇₂.1, hx₂l₇₂, hp₈₂l₇₂⟩).symm
      have hl₇_eq : l₇₁ = l₇₂ := GQSpreadLine.ext <|
        (Configuration.IsGeneralizedQuadrangle.projLine_unique hx_not_l₁
          hx₁l₇₁ hp₈₁l₇₁ hp₈₁l₁).trans
          (Configuration.IsGeneralizedQuadrangle.projLine_unique hx_not_l₁
            hx₂l₇₂ hp₈₂l₇₂ hp₈₂l₁).symm
      subst hp₈_eq; subst hl₇_eq; rfl
    · intro p₄ hp₄
      obtain ⟨_, hp₄l₃, hp₄₂⟩ := Finset.mem_filter.mp hp₄
      have hp₄_ne_p₂ : p₄.1 ≠ p₂.1 := fun h' ↦ hp₄₂ (GQOvoidPoint.ext h')
      obtain ⟨s₄, ⟨hs₄S, hp₄s₄⟩, _⟩ := hS.existsUnique_mem_point p₄.1
      obtain ⟨x, ⟨hxO, hxs₄⟩, _⟩ := hO.existsUnique_mem_line s₄
      have hs₄_ne_l₃ : s₄ ≠ l₃.1 := fun h' ↦ l₃.2 (h' ▸ hs₄S)
      have hnc_s₄ := hnc_s₄_l₁ hp₄l₃ hp₄_ne_p₂ hs₄_ne_l₃ hp₄s₄
      have hx_not_l₁ : x ∉ l₁.1 := fun h' ↦ hnc_s₄ ⟨x, hxs₄, h'⟩
      let p₈_val := Configuration.IsGeneralizedQuadrangle.projPoint hx_not_l₁
      let l₇_val := Configuration.IsGeneralizedQuadrangle.projLine hx_not_l₁
      have hp₈l₁ : p₈_val ∈ l₁.1 := Configuration.IsGeneralizedQuadrangle.projPoint_mem hx_not_l₁
      have hxl₇ : x ∈ l₇_val := Configuration.IsGeneralizedQuadrangle.mem_projLine hx_not_l₁
      have hp₈l₇ : p₈_val ∈ l₇_val :=
        Configuration.IsGeneralizedQuadrangle.projPoint_mem_projLine hx_not_l₁
      have hp₂_not_s₄ : p₂.1 ∉ s₄ := fun h' ↦ hnc_s₄ ⟨p₂.1, h', hp₂l₁⟩
      have hp₈_ne_p₂ : p₈_val ≠ p₂.1 := fun h' ↦ p₄.2 <| by
        have hx_eq_p₄ : x = p₄.1 :=
          (Configuration.IsGeneralizedQuadrangle.projPoint_unique hp₂_not_s₄ hxs₄
            ⟨l₇_val, h' ▸ hp₈l₇, hxl₇⟩).trans
            (Configuration.IsGeneralizedQuadrangle.projPoint_unique hp₂_not_s₄ hp₄s₄
              ⟨l₃.1, hp₂l₃, hp₄l₃⟩).symm
        exact hx_eq_p₄ ▸ hxO
      have hp₈_notO : p₈_val ∉ O := fun h' ↦
        hO_nc x hxO p₈_val h' (fun heq ↦ hx_not_l₁ (heq ▸ hp₈l₁)) ⟨l₇_val, hxl₇, hp₈l₇⟩
      have hl₇_notS : l₇_val ∉ S := fun h' ↦ by
        have heq : l₇_val = s₄ := by
          by_contra hne; exact hS_disj l₇_val h' s₄ hs₄S hne ⟨x, hxl₇, hxs₄⟩
        exact hnc_s₄ ⟨p₈_val, heq ▸ hp₈l₇, hp₈l₁⟩
      have hΩ : (⟨p₈_val, hp₈_notO⟩, ⟨l₇_val, hl₇_notS⟩, p₄.1) ∈ Ω := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hp₈l₁, fun h' ↦ hp₈_ne_p₂ (congrArg Subtype.val h'), hp₈l₇,
          fun h' ↦ Configuration.IsGeneralizedQuadrangle.projLine_ne hx_not_l₁
            (congrArg Subtype.val h'), hp₄l₃, hp₄_ne_p₂⟩
      refine ⟨(⟨p₈_val, hp₈_notO⟩, ⟨l₇_val, hl₇_notS⟩, p₄.1), Finset.mem_inter.mpr
        ⟨Finset.mem_filter.mpr ⟨hΩ, x, hxO, hxl₇, ⟨s₄, hp₄s₄, hxs₄⟩⟩,
          Finset.mem_filter.mpr ⟨hΩ, s₄, hs₄S, hp₄s₄, ⟨x, hxs₄, hxl₇⟩⟩⟩, rfl⟩
  -- Step 5: Inclusion–exclusion arithmetic.
  have hcard_AB : (A ∪ B).card = A.card + B.card := Finset.card_union_of_disjoint hAB_disj
  have hAC_BC_disj : Disjoint (A ∩ C) (B ∩ C) :=
    hAB_disj.mono Finset.inter_subset_left Finset.inter_subset_left
  have hcard_ABC_inter : ((A ∪ B) ∩ C).card = (A ∩ C).card + (B ∩ C).card := by
    rw [Finset.union_inter_distrib_right, Finset.card_union_of_disjoint hAC_BC_disj]
  have hcard_union : (A ∪ B ∪ C).card + ((A ∪ B) ∩ C).card = (A ∪ B).card + C.card :=
    Finset.card_union_add_card_inter (A ∪ B) C
  have hsub : A ∪ B ∪ C ⊆ Ω := Finset.union_subset
    (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
    (Finset.filter_subset _ _)
  have hsdiff : (Ω \ (A ∪ B ∪ C)).card + (A ∪ B ∪ C).card = Ω.card :=
    Finset.card_sdiff_add_card_eq_card hsub
  rw [hfib_bij]
  rw [hΩ_card] at hsdiff
  rw [hcard_AB, hcard_ABC_inter, hA_card, hB_card, hC_card, hAC_card, hBC_card] at hcard_union
  zify [show 1 ≤ q by omega, show 2 ≤ q by omega] at hsdiff hcard_union ⊢
  linarith

/-- For every generalized quadrangle `(P, L)` of order `(q, q)` admitting an ovoid `O` and a
spread `S`, every edge `e` of `gqOvoidSpreadGraph P L O S` lies in exactly
`(q - 1) ^ 2 * (q - 2) ^ 2` unoriented `8`-cycles. -/
theorem edgeCycleCount_gqOvoidSpreadGraph {O : Set P} {S : Set L}
    (hO : IsGQOvoid (L := L) q O) (hS : IsGQSpread (P := P) q S)
    [instF : Fintype (GQOvoidPoint P O ⊕ GQSpreadLine L S)]
    {e : Sym2 (GQOvoidPoint P O ⊕ GQSpreadLine L S)}
    (he : e ∈ (gqOvoidSpreadGraph P L O S).edgeSet) :
    edgeCycleCount (gqOvoidSpreadGraph P L O S) 8 e = (q - 1) ^ 2 * (q - 2) ^ 2 := by
  classical
  have ⟨_, _⟩ := finite_points_and_lines_of_gq P L (q := q)
  let fP' : Fintype (GQOvoidPoint P O) := Fintype.ofFinite _
  let fL' : Fintype (GQSpreadLine L S) := Fintype.ofFinite _
  have he_form : ∃ (p₂ : GQOvoidPoint P O) (l₁ : GQSpreadLine L S),
      p₂.1 ∈ l₁.1 ∧ e = s(Sum.inl p₂, Sum.inr l₁) := by
    induction e using Sym2.ind with | _ u v =>
    rw [SimpleGraph.mem_edgeSet] at he
    rcases u with p₂ | l₁ <;> rcases v with p₂' | l₁'
    · exact (gqOvoidSpreadGraph_adj_inl_inl p₂ p₂' he).elim
    · exact ⟨p₂, l₁', (gqOvoidSpreadGraph_adj_inl_inr p₂ l₁').mp he, rfl⟩
    · exact ⟨p₂', l₁, (gqOvoidSpreadGraph_adj_inr_inl l₁ p₂').mp he, Sym2.eq_swap⟩
    · exact (gqOvoidSpreadGraph_adj_inr_inr l₁ l₁' he).elim
  obtain ⟨p₂, l₁, hp₂l₁, rfl⟩ := he_form
  rw [Subsingleton.elim instF (@instFintypeSum _ _ fP' fL'),
    edgeCycleCount_gqOS_eq_card_tuples l₁ p₂ hp₂l₁]
  let Valid := (@Finset.filter _ (IsValidOSOctagon l₁ p₂) (Classical.decPred _) Finset.univ)
  let L₃_set : Finset (GQSpreadLine L S) := Finset.univ.filter fun l₃ ↦ p₂.1 ∈ l₃.1 ∧ l₃ ≠ l₁
  rw [card_filter_eq_sum_fiber Valid L₃_set (fun t ↦ t.1) (fun t ht ↦ by
    have hv := (Finset.mem_filter.mp ht).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv.1, hv.2.2.2.2.2.2.2.1⟩)]
  have hfib : ∀ l₃ ∈ L₃_set, (Valid.filter fun t ↦ t.1 = l₃).card = (q - 1) * (q - 2) ^ 2 := by
    intro l₃ hl₃
    obtain ⟨_, hp₂l₃, hl₃₁⟩ := Finset.mem_filter.mp hl₃
    exact card_validOSOctagon_fiber (q := q) hO hS l₁ p₂ hp₂l₁ l₃ hp₂l₃ hl₃₁
  rw [Finset.sum_congr rfl hfib, Finset.sum_const,
    card_osLinesThrough_erase (q := q) hS p₂ l₁ hp₂l₁, smul_eq_mul, ← mul_assoc, ← sq]

/-- For `3 ≤ q`, the ovoid–spread deleted incidence graph `gqOvoidSpreadGraph P L O S` is not
acyclic and has girth `8`. -/
theorem gqOvoidSpreadGraph_girth {O : Set P} {S : Set L}
    (hO : IsGQOvoid (L := L) q O) (hS : IsGQSpread (P := P) q S) (hq : 3 ≤ q) :
    ¬ (gqOvoidSpreadGraph P L O S).IsAcyclic ∧
      (gqOvoidSpreadGraph P L O S).egirth = 8 ∧
      (gqOvoidSpreadGraph P L O S).girth = 8 := by
  classical
  have ⟨_, _⟩ := finite_points_and_lines_of_gq P L (q := q)
  let _ : Fintype (GQOvoidPoint P O ⊕ GQSpreadLine L S) := Fintype.ofFinite _
  let _ : DecidableRel (gqOvoidSpreadGraph P L O S).Adj := Classical.decRel _
  let G := gqOvoidSpreadGraph P L O S
  have hne : Nonempty (GQOvoidPoint P O ⊕ GQSpreadLine L S) := by
    rw [← Fintype.card_pos_iff, gqOvoidSpreadGraph_card (q := q) hO hS]; positivity
  obtain ⟨u⟩ := hne
  have hreg := gqOvoidSpreadGraph_isRegularOfDegree (q := q) hO hS
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (by rw [G.card_neighborFinset_eq_degree u, hreg u]; omega)
  have hcnt := edgeCycleCount_gqOvoidSpreadGraph (q := q) hO hS
    (G.mem_edgeSet.mpr ((G.mem_neighborFinset u v).mp hv))
  have hpos : 0 < edgeCycleCount G 8 s(u, v) := by
    rw [hcnt]; exact Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
  rw [edgeCycleCount_eq_card_filter, Finset.card_pos] at hpos
  obtain ⟨γ, hγ⟩ := hpos
  rw [Finset.mem_filter, mem_cyclesOfLength] at hγ
  obtain ⟨_, c, hc, rfl⟩ := γ.exists_ofWalk_eq
  rw [SimpleCycle.length_ofWalk] at hγ
  have heg : G.egirth = 8 := le_antisymm
    (hc.egirth_le_length.trans (by simp [hγ.1])) (eight_le_egirth_gqOvoidSpreadGraph O S)
  exact ⟨fun h ↦ h c hc, heg, by rw [SimpleGraph.girth, heg]; rfl⟩

/-- For `3 ≤ q`, `gqOvoidSpreadGraph P L O S` is a bipartite
$\mathrm{egr}(2 q (q^2 + 1), q, 8, (q - 1)^2 (q - 2)^2)$ graph. -/
theorem isBipartiteEGR_gqOvoidSpreadGraph {O : Set P} {S : Set L}
    (hO : IsGQOvoid (L := L) q O) (hS : IsGQSpread (P := P) q S) (hq : 3 ≤ q)
    [Fintype (GQOvoidPoint P O ⊕ GQSpreadLine L S)]
    [DecidableRel (gqOvoidSpreadGraph P L O S).Adj] :
    IsBipartiteEGR (gqOvoidSpreadGraph P L O S)
      (2 * q * (q ^ 2 + 1)) q 8 ((q - 1) ^ 2 * (q - 2) ^ 2) := by
  classical
  have hg := gqOvoidSpreadGraph_girth (q := q) hO hS hq
  exact ⟨isBipartite_gqOvoidSpreadGraph P L O S, gqOvoidSpreadGraph_card (q := q) hO hS,
    gqOvoidSpreadGraph_isRegularOfDegree (q := q) hO hS, hg.1, hg.2.2,
    fun _ he ↦ edgeCycleCount_gqOvoidSpreadGraph (q := q) hO hS he⟩

end GQOvoidSpreadCycleCounting

/-- If a generalized quadrangle `(P, L)` of order `(q, q)` (`3 ≤ q`) admits both an ovoid and a
spread, then there exists a bipartite $\mathrm{egr}(2 q (q^2 + 1), q, 8, (q - 1)^2 (q - 2)^2)$
graph. -/
theorem exists_bipartiteEGR_of_ovoid_and_spread (P L : Type*) [Membership P L] {q : ℕ}
    [Configuration.IsGeneralizedQuadrangle P L] [Configuration.HasPolygonOrder P L q q]
    {O : Set P} {S : Set L} (hO : IsGQOvoid (L := L) q O) (hS : IsGQSpread (P := P) q S)
    (hq : 3 ≤ q) :
    ExistsBipartiteEGR (2 * q * (q ^ 2 + 1)) q 8 ((q - 1) ^ 2 * (q - 2) ^ 2) := by
  classical
  have ⟨_, _⟩ := finite_points_and_lines_of_gq P L (q := q)
  let _ : Fintype (GQOvoidPoint P O ⊕ GQSpreadLine L S) := Fintype.ofFinite _
  let _ : DecidableRel (gqOvoidSpreadGraph P L O S).Adj := Classical.decRel _
  exact (isBipartiteEGR_gqOvoidSpreadGraph (P := P) (L := L) (q := q) hO hS hq).existsBipartiteEGR

/-- If a generalized quadrangle `(P, L)` of order `(q, q)` (`3 ≤ q`) admits both an ovoid and a
spread, then there exists an $\mathrm{egr}(2 q (q^2 + 1), q, 8, (q - 1)^2 (q - 2)^2)$ graph. -/
theorem exists_egr_of_ovoid_and_spread (P L : Type*) [Membership P L] {q : ℕ}
    [Configuration.IsGeneralizedQuadrangle P L] [Configuration.HasPolygonOrder P L q q]
    {O : Set P} {S : Set L} (hO : IsGQOvoid (L := L) q O) (hS : IsGQSpread (P := P) q S)
    (hq : 3 ≤ q) :
    ExistsEGR (2 * q * (q ^ 2 + 1)) q 8 ((q - 1) ^ 2 * (q - 2) ^ 2) :=
  (exists_bipartiteEGR_of_ovoid_and_spread P L hO hS hq).existsEGR

/-! ### 5. Instantiation on $W(2^r)$ and DFJR Bipartite Lower Bound -/

section SymplecticTwoPowAndDFJRRemark

/-- For every `r ≥ 2`, the ovoid–spread deletion of the symplectic quadrangle $W(2^r)$ yields a
bipartite $\mathrm{egr}(2 \cdot 2^r ((2^r)^2 + 1), 2^r, 8, (2^r - 1)^2 (2^r - 2)^2)$ graph. -/
theorem exists_bipartiteEGR_ovoidSpread_two_pow {r : ℕ} (hr : 2 ≤ r) :
    ExistsBipartiteEGR (2 * 2 ^ r * ((2 ^ r) ^ 2 + 1)) (2 ^ r) 8
      ((2 ^ r - 1) ^ 2 * (2 ^ r - 2) ^ 2) := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let F := GaloisField 2 r
  let _ : Fintype F := Fintype.ofFinite F
  have hcard : Fintype.card F = 2 ^ r :=
    Nat.card_eq_fintype_card.symm.trans (GaloisField.card 2 r (by omega))
  have _ : Configuration.HasPolygonOrder (SymplecticPoint F) (SymplecticLine F) (2 ^ r) (2 ^ r) :=
    by rw [← hcard]; exact inferInstance
  obtain ⟨O, S, hO, hS⟩ := exists_ovoid_and_spread_symplectic_two_pow (r := r) (by omega)
  have hq3 : 3 ≤ 2 ^ r := by
    have : 2 ^ 2 ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) hr
    omega
  exact exists_bipartiteEGR_of_ovoid_and_spread (SymplecticPoint F) (SymplecticLine F) hO hS hq3

/-- Concrete non-degenerate witness at `q = 4` from $W(4)$: there exists a bipartite
$\mathrm{egr}(136, 4, 8, 36)$ graph. -/
theorem existsBipartiteEGR_ovoidSpread_four :
    ExistsBipartiteEGR 136 4 8 36 ∧ ExistsEGR 136 4 8 36 := by
  have hb := exists_bipartiteEGR_ovoidSpread_two_pow (r := 2) le_rfl
  rw [show 2 * 2 ^ 2 * ((2 ^ 2) ^ 2 + 1) = 136 by rfl,
    show (2 ^ 2 : ℕ) = 4 by rfl,
    show (4 - 1) ^ 2 * (4 - 2) ^ 2 = 36 by rfl] at hb
  exact ⟨hb, hb.existsEGR⟩

private lemma mooreOrderBound_eight_os {q : ℕ} (hq : 2 ≤ q) :
    mooreOrderBound q 8 = 2 * (q ^ 3 - 2 * q ^ 2 + 2 * q) := by
  rw [mooreOrderBound_of_even (by decide : Even 8), show 8 / 2 = 4 by rfl,
    SimpleGraph.mooreBoundEven_def, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one]
  have hle : 2 * q ^ 2 ≤ q ^ 3 := by nlinarith
  zify [show 1 ≤ q by omega, hle]; ring

private lemma ceilDiv_gq_ovoidSpread_eq {q : ℕ} (hq : 4 ≤ q) :
    (((q - 1) ^ (8 / 2) - (q - 1) ^ 2 * (q - 2) ^ 2) ⌈/⌉ q) =
      2 * q ^ 2 - 7 * q + 8 := by
  rw [show 8 / 2 = 4 by rfl]
  have hnum : (q - 1) ^ 4 - (q - 1) ^ 2 * (q - 2) ^ 2 = (2 * q - 3) * (q - 1) ^ 2 := by
    have h1 : (q - 2) ^ 2 ≤ (q - 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h2 : (q - 1) ^ 2 * (q - 2) ^ 2 ≤ (q - 1) ^ 4 := by
      simpa [show (q - 1) ^ 4 = (q - 1) ^ 2 * (q - 1) ^ 2 by ring] using
        Nat.mul_le_mul_left ((q - 1) ^ 2) h1
    zify [h2, show 1 ≤ q by omega, show 2 ≤ q by omega, show 3 ≤ 2 * q by omega]; ring
  rw [hnum]
  have hB : 7 * q ≤ 2 * q ^ 2 := by nlinarith
  have hrel : (2 * q - 3) * (q - 1) ^ 2 + 3 = q * (2 * q ^ 2 - 7 * q + 8) := by
    zify [hB, show 1 ≤ q by omega, show 3 ≤ 2 * q by omega]; ring
  refine le_antisymm ((ceilDiv_le_iff_le_mul (by omega : 0 < q)).mpr (by omega)) ?_
  by_contra hlt
  have hmul := (ceilDiv_le_iff_le_mul (by omega : 0 < q)).mp
    (by omega : ((2 * q - 3) * (q - 1) ^ 2 ⌈/⌉ q) ≤ 2 * q ^ 2 - 7 * q + 7)
  have hsub : q * (2 * q ^ 2 - 7 * q + 8) = q * (2 * q ^ 2 - 7 * q + 7) + q := by
    rw [show 2 * q ^ 2 - 7 * q + 8 = (2 * q ^ 2 - 7 * q + 7) + 1 by omega, mul_add, mul_one]
  omega

/-- For `4 ≤ q`, the DFJR bipartite lower bound expression for parameters
`(q, 8, (q - 1)^2 (q - 2)^2)` simplifies to `2 * (q ^ 3 - 5 * q + 8)`. -/
theorem dfjr_bipartite_gq_ovoidSpread_eq {q : ℕ} (hq : 4 ≤ q) :
    mooreOrderBound q 8 +
        2 * (((q - 1) ^ (8 / 2) - (q - 1) ^ 2 * (q - 2) ^ 2) ⌈/⌉ q) =
      2 * (q ^ 3 - 5 * q + 8) := by
  rw [mooreOrderBound_eight_os (by omega), ceilDiv_gq_ovoidSpread_eq hq]
  have hq2 : 16 ≤ q ^ 2 := by nlinarith
  have h1 : 2 * q ^ 2 ≤ q ^ 3 := by nlinarith
  have h2 : 7 * q ≤ 2 * q ^ 2 := by nlinarith
  have h3 : 5 * q ≤ q ^ 3 := by nlinarith
  zify [h1, h2, h3]; ring

/-- For `4 ≤ q`, the excess of `2 * q * (q ^ 2 + 1)` over `2 * (q ^ 3 - 5 * q + 8)` is
`2 * (6 * q - 8)`. -/
theorem gq_ovoidSpread_excess_eq {q : ℕ} (hq : 4 ≤ q) :
    2 * q * (q ^ 2 + 1) - 2 * (q ^ 3 - 5 * q + 8) = 2 * (6 * q - 8) := by
  have hq2 : 16 ≤ q ^ 2 := by nlinarith
  have h1 : 5 * q ≤ q ^ 3 := by nlinarith
  have h2 : 2 * (q ^ 3 - 5 * q + 8) ≤ 2 * q * (q ^ 2 + 1) := by
    zify [h1]; nlinarith
  zify [h1, h2, show 8 ≤ 6 * q by omega]; ring

/-- Exact evaluation of the DFJR bipartite lower bound expression at `q = 3`. -/
theorem dfjr_bipartite_gq_ovoidSpread_three_eq :
    mooreOrderBound 3 8 +
        2 * (((3 - 1) ^ (8 / 2) - (3 - 1) ^ 2 * (3 - 2) ^ 2) ⌈/⌉ 3) = 38 := by
  simp only [mooreOrderBound_of_even (by decide : Even 8), SimpleGraph.mooreBoundEven_def]
  decide

/-- For `4 ≤ q`, every bipartite $\mathrm{egr}(n, q, 8, (q - 1)^2 (q - 2)^2)$ graph has vertex
order at least `2 * (q ^ 3 - 5 * q + 8)`. -/
theorem IsBipartiteEGR.dfjr_gq_ovoidSpread_le_order {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n q : ℕ} (hq : 4 ≤ q)
    (h : IsBipartiteEGR G n q 8 ((q - 1) ^ 2 * (q - 2) ^ 2)) :
    2 * (q ^ 3 - 5 * q + 8) ≤ n := by
  rw [← dfjr_bipartite_gq_ovoidSpread_eq hq]; exact h.dfjr_bipartite_le_order

/-- For `4 ≤ q`, whenever a bipartite $\mathrm{egr}(\cdot, q, 8, (q - 1)^2 (q - 2)^2)$ graph
exists, $2 (q^3 - 5 q + 8) \le n_2(q, 8, (q - 1)^2 (q - 2)^2)$. -/
theorem dfjr_bipartite_gq_ovoidSpread_le_extremalBipartiteOrder {q : ℕ} (hq : 4 ≤ q)
    (hex : ∃ n, ExistsBipartiteEGR n q 8 ((q - 1) ^ 2 * (q - 2) ^ 2)) :
    2 * (q ^ 3 - 5 * q + 8) ≤
      extremalBipartiteOrder q 8 ((q - 1) ^ 2 * (q - 2) ^ 2) := by
  rw [← dfjr_bipartite_gq_ovoidSpread_eq hq]; exact dfjr_bipartite_le_extremalBipartiteOrder hex

/-- For every `r ≥ 2`, the extremal bipartite order
$n_2(2^r, 8, (2^r - 1)^2 (2^r - 2)^2)$ lies in
`[2 * ((2 ^ r) ^ 3 - 5 * 2 ^ r + 8), 2 * 2 ^ r * ((2 ^ r) ^ 2 + 1)]`. -/
theorem extremalBipartiteOrder_gq_ovoidSpread_two_pow_bounds {r : ℕ} (hr : 2 ≤ r) :
    2 * ((2 ^ r) ^ 3 - 5 * (2 ^ r) + 8) ≤
        extremalBipartiteOrder (2 ^ r) 8 ((2 ^ r - 1) ^ 2 * (2 ^ r - 2) ^ 2) ∧
      extremalBipartiteOrder (2 ^ r) 8 ((2 ^ r - 1) ^ 2 * (2 ^ r - 2) ^ 2) ≤
        2 * (2 ^ r) * ((2 ^ r) ^ 2 + 1) := by
  have hb := exists_bipartiteEGR_ovoidSpread_two_pow hr
  have hq4 : 4 ≤ 2 ^ r := by
    have : 2 ^ 2 ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) hr
    omega
  exact ⟨dfjr_bipartite_gq_ovoidSpread_le_extremalBipartiteOrder hq4 ⟨_, hb⟩,
    extremalBipartiteOrder_le_of_existsBipartiteEGR hb⟩

end SymplecticTwoPowAndDFJRRemark

end Papers.arxiv_2305_17014

end
