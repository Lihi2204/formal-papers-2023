module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faezeh Khodabandehlou, Christian Maes,
   Karel Netočný, "On the Poisson equation for nonreversible Markov jump processes",
   arXiv:2310.19219 (v1), https://arxiv.org/abs/2310.19219, DOI:
   https://doi.org/10.1063/5.0184909. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_19219.KirchhoffAndTreeChain

import Mathlib.Algebra.Polynomial.BigOperators

/-!
# Graphical Two-Tree Representations of the Quasipotential and Mean First-Passage Times

Spanning two-tree forest representations and constructive edge-swap/tree-gluing proofs for the
centered discrete Poisson equation and mean first-passage times of a finite irreducible Markov jump
process, proved under standard Lean axioms.

## Main declarations

`IsTwoTreeForest`, `twoTreeRootedWeight`, `twoTreeSeparatedWeight`, `twoTreeSplitWeight`,
`totalTwoTreeWeight`, `splitNonRootEquiv`, `splitRootEquiv`, `graphicalQuasipotential`,
`graphicalFirstPassageTime`, `sum_stationaryDist_mul_graphicalFirstPassageTime`.

## Source correspondence

`version1.tex` (`arXiv:2310.19219v1`), Section IV.B (lines 554–701):
- Two-tree forests and weights `\eqref{ww}` (lines 556–563, 584–587, 646–654, 690):
  `IsTwoTreeForest`, `IsTwoTreeRootedAt`, `IsTwoTreeSeparatedAt`, `IsTwoTreeSplitAt`,
  `forestArcWeight`, `twoTreeRootedWeight`, `twoTreeSeparatedWeight`, `twoTreeSplitWeight`,
  `totalTwoTreeWeight`, `twoTreeForestCount`, `sum_twoTreeRootedWeight`,
  `sum_twoTreeSeparatedWeight`, `twoTreeRootedWeight_sub_eq_twoTreeSplitWeight_sub`,
  `twoTreeSeparatedWeight_sub_eq_twoTreeSplitWeight_sub`.
- Bijective edge-swap and root tree-gluing proofs (lines 588–635, 671, 681–684, Figs. 2–4):
  `splitNonRootEquiv`, `rate_mul_forestArcWeight_splitNonRootEquiv`, `splitRootEquiv`,
  `rate_mul_forestArcWeight_splitRootEquiv`, `sum_rate_mul_twoTreeSplitWeight_sub_of_ne`,
  `sum_rate_mul_twoTreeSeparatedWeight_sub_of_ne`, `sum_rate_mul_twoTreeSplitWeight_self`.
- Theorem IV.2 (`\label{th1}`, `\eqref{V}`, lines 572–644), Theorem IV.3 (`\label{th2}`,
  `\eqref{fpt}`, lines 656–684), and Corollary IV.4 (`\eqref{tas}`, lines 685–701):
  `graphicalQuasipotential`, `applyGenerator_graphicalQuasipotential_add_eq_zero`,
  `isCentered_graphicalQuasipotential`, `eq_graphicalQuasipotential_iff`,
  `graphicalFirstPassageTime`, `applyGenerator_graphicalFirstPassageTime_add_one`,
  `eq_graphicalFirstPassageTime_iff`, `sum_stationaryDist_mul_graphicalFirstPassageTime`.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2310_19219

/-! ### 1. Two-tree spanning in-forests, cardinality guards, and weight identities -/

section TwoTreeForestsAndWeights

variable {K : Type*}

private lemma filter_classical_eq {α : Type*} (p : α → Prop) [DecidablePred p] (s : Finset α) :
    @Finset.filter α p (Classical.decPred p) s = s.filter p := by ext; simp
private lemma sum_filter_eq_zero_of_not {α : Type*} [Fintype α] {p : α → Prop}
    (hp : ∀ a, ¬ p a) (g : α → ℝ) :
    ∑ a ∈ @Finset.filter α p (Classical.decPred _) Finset.univ, g a = 0 :=
  Finset.sum_eq_zero fun a ha ↦
    absurd ((@Finset.mem_filter α p (Classical.decPred _) Finset.univ a).mp ha).2 (hp a)
private lemma sum_filter_sub_sum_filter {α : Type*} (s : Finset α) (p q : α → Prop)
    [DecidablePred p] [DecidablePred q] (g : α → ℝ) :
    (∑ a ∈ s.filter p, g a) - (∑ a ∈ s.filter q, g a) =
      (∑ a ∈ s.filter (fun a ↦ p a ∧ ¬ q a), g a) -
        (∑ a ∈ s.filter (fun a ↦ q a ∧ ¬ p a), g a) := by
  have hp := (Finset.sum_filter_add_sum_filter_not (s.filter p) q g).symm
  have hq := (Finset.sum_filter_add_sum_filter_not (s.filter q) p g).symm
  have hpq : (s.filter p).filter q = (s.filter q).filter p := by
    ext; simp only [Finset.mem_filter]; tauto
  have hp_not : (s.filter p).filter (fun a ↦ ¬ q a) = s.filter (fun a ↦ p a ∧ ¬ q a) := by
    ext; simp [and_assoc]
  have hq_not : (s.filter q).filter (fun a ↦ ¬ p a) = s.filter (fun a ↦ q a ∧ ¬ p a) := by
    ext; simp [and_assoc]
  rw [hp, hq, hpq, hp_not, hq_not]; ring

/-- A spanning in-forest `F` of `rateDigraph k` having exactly two root vertices. -/
def IsTwoTreeForest [Fintype K] (k : K → K → ℝ) (F : Finset (JumpArc k)) : Prop :=
  (rateDigraph k).IsInForest F ∧ ((rateDigraph k).inForestRoots F).card = 2
/-- Definitional expansion of `IsTwoTreeForest`. -/
theorem isTwoTreeForest_def [Fintype K] (k : K → K → ℝ) (F : Finset (JumpArc k)) :
    IsTwoTreeForest k F =
      ((rateDigraph k).IsInForest F ∧ ((rateDigraph k).inForestRoots F).card = 2) := by rfl
/-- Unfolding equivalence for `IsTwoTreeForest`. -/
@[simp, grind =] theorem isTwoTreeForest_iff [Fintype K] {k : K → K → ℝ}
    {F : Finset (JumpArc k)} :
    IsTwoTreeForest k F ↔
      (rateDigraph k).IsInForest F ∧ ((rateDigraph k).inForestRoots F).card = 2 := by rfl
/-- Extract the underlying spanning in-forest property from `IsTwoTreeForest`. -/
theorem IsTwoTreeForest.isInForest [Fintype K] {k : K → K → ℝ} {F : Finset (JumpArc k)}
    (hF : IsTwoTreeForest k F) : (rateDigraph k).IsInForest F := hF.1
/-- Every two-tree forest has exactly two roots. -/
theorem IsTwoTreeForest.card_inForestRoots [Fintype K] {k : K → K → ℝ} {F : Finset (JumpArc k)}
    (hF : IsTwoTreeForest k F) : ((rateDigraph k).inForestRoots F).card = 2 := hF.2
/-- Existence of a two-tree forest forces `2 ≤ Fintype.card K`. -/
theorem IsTwoTreeForest.two_le_card [Fintype K] {k : K → K → ℝ} {F : Finset (JumpArc k)}
    (hF : IsTwoTreeForest k F) : 2 ≤ Fintype.card K := by
  have h := hF.isInForest.card_add_card_inForestRoots; rw [hF.card_inForestRoots] at h; omega
/-- Every two-tree forest on `K` has exactly `Fintype.card K - 2` arcs. -/
theorem IsTwoTreeForest.card_eq [Fintype K] {k : K → K → ℝ} {F : Finset (JumpArc k)}
    (hF : IsTwoTreeForest k F) : F.card = Fintype.card K - 2 := by
  have h := hF.isInForest.card_add_card_inForestRoots; rw [hF.card_inForestRoots] at h; omega
/-- When `Fintype.card K < 2`, no arc subset of `rateDigraph k` is a two-tree forest. -/
theorem not_isTwoTreeForest_of_card_lt_two [Fintype K] {k : K → K → ℝ} (hK : Fintype.card K < 2)
    (F : Finset (JumpArc k)) : ¬ IsTwoTreeForest k F :=
  fun hF ↦ Nat.not_le_of_lt hK hF.two_le_card
/-- For `2 ≤ Fintype.card K`, two-tree forests are `(Fintype.card K - 2)`-arc in-forests. -/
theorem isTwoTreeForest_iff_card_of_two_le [Fintype K] {k : K → K → ℝ} (hK : 2 ≤ Fintype.card K)
    (F : Finset (JumpArc k)) :
    IsTwoTreeForest k F ↔ (rateDigraph k).IsInForest F ∧ F.card = Fintype.card K - 2 := by
  refine ⟨fun hF ↦ ⟨hF.isInForest, hF.card_eq⟩, fun ⟨hF, hcard⟩ ↦ ⟨hF, ?_⟩⟩
  have hsum := hF.card_add_card_inForestRoots; omega

/-- `F ∈ ℱ^{x → y}`: `F` is a two-tree in-forest with root `y` reached from `x`. -/
def IsTwoTreeRootedAt [Fintype K] (k : K → K → ℝ) (x y : K) (F : Finset (JumpArc k)) : Prop :=
  IsTwoTreeForest k F ∧ (rateDigraph k).IsInForestRoot F y ∧ (rateDigraph k).ReachesIn F x y
/-- Definitional expansion of `IsTwoTreeRootedAt`. -/
theorem isTwoTreeRootedAt_def [Fintype K] (k : K → K → ℝ) (x y : K) (F : Finset (JumpArc k)) :
    IsTwoTreeRootedAt k x y F = (IsTwoTreeForest k F ∧ (rateDigraph k).IsInForestRoot F y ∧
      (rateDigraph k).ReachesIn F x y) := by rfl
/-- Unfolding equivalence for `IsTwoTreeRootedAt`. -/
@[simp, grind =] theorem isTwoTreeRootedAt_iff [Fintype K] {k : K → K → ℝ} {x y : K}
    {F : Finset (JumpArc k)} :
    IsTwoTreeRootedAt k x y F ↔ IsTwoTreeForest k F ∧ (rateDigraph k).IsInForestRoot F y ∧
      (rateDigraph k).ReachesIn F x y := by rfl
/-- Diagonal specialization `ℱ^{y → y} = ℱ^y`: two-tree forests having `y` as a root. -/
theorem isTwoTreeRootedAt_self [Fintype K] (k : K → K → ℝ) (y : K)
    (F : Finset (JumpArc k)) :
    IsTwoTreeRootedAt k y y F ↔ IsTwoTreeForest k F ∧ (rateDigraph k).IsInForestRoot F y := by
  simp [isTwoTreeRootedAt_iff, DirectedMultigraph.ReachesIn.refl]
/-- Bridge from `IsTwoTreeRootedAt` to `IsRootedInForestAt` when `2 ≤ Fintype.card K`. -/
theorem isTwoTreeRootedAt_iff_isRootedInForestAt_of_two_le [Fintype K] {k : K → K → ℝ}
    (hK : 2 ≤ Fintype.card K) (x y : K) (F : Finset (JumpArc k)) :
    IsTwoTreeRootedAt k x y F ↔
      (rateDigraph k).IsRootedInForestAt F x y ∧ F.card = Fintype.card K - 2 := by
  rw [isTwoTreeRootedAt_iff, isTwoTreeForest_iff_card_of_two_le hK,
    DirectedMultigraph.isRootedInForestAt_def]; tauto

/-- `F ∈ ℱ^{x, y}`: `F` is a two-tree in-forest with root `y` separated from `x`. -/
def IsTwoTreeSeparatedAt [Fintype K] (k : K → K → ℝ) (x y : K) (F : Finset (JumpArc k)) : Prop :=
  IsTwoTreeForest k F ∧ (rateDigraph k).IsInForestRoot F y ∧ ¬ (rateDigraph k).ReachesIn F x y
/-- Definitional expansion of `IsTwoTreeSeparatedAt`. -/
theorem isTwoTreeSeparatedAt_def [Fintype K] (k : K → K → ℝ) (x y : K) (F : Finset (JumpArc k)) :
    IsTwoTreeSeparatedAt k x y F = (IsTwoTreeForest k F ∧ (rateDigraph k).IsInForestRoot F y ∧
      ¬ (rateDigraph k).ReachesIn F x y) := by rfl
/-- Unfolding equivalence for `IsTwoTreeSeparatedAt`. -/
@[simp, grind =] theorem isTwoTreeSeparatedAt_iff [Fintype K] {k : K → K → ℝ} {x y : K}
    {F : Finset (JumpArc k)} :
    IsTwoTreeSeparatedAt k x y F ↔ IsTwoTreeForest k F ∧ (rateDigraph k).IsInForestRoot F y ∧
      ¬ (rateDigraph k).ReachesIn F x y := by rfl
/-- No two-tree forest separates a state `x` from itself (`ℱ^{x, x} = ∅`). -/
theorem not_isTwoTreeSeparatedAt_self [Fintype K] (k : K → K → ℝ) (x : K)
    (F : Finset (JumpArc k)) : ¬ IsTwoTreeSeparatedAt k x x F := by
  simp [isTwoTreeSeparatedAt_iff, DirectedMultigraph.ReachesIn.refl]
/-- Set-difference characterization `ℱ^{x, y} = ℱ^y \ ℱ^{x → y}`. -/
theorem isTwoTreeSeparatedAt_iff_not_isTwoTreeRootedAt [Fintype K] (k : K → K → ℝ) (x y : K)
    (F : Finset (JumpArc k)) :
    IsTwoTreeSeparatedAt k x y F ↔
      IsTwoTreeRootedAt k y y F ∧ ¬ IsTwoTreeRootedAt k x y F := by
  rw [isTwoTreeSeparatedAt_iff, isTwoTreeRootedAt_self, isTwoTreeRootedAt_iff]; tauto
/-- Bridge from `IsTwoTreeSeparatedAt` to `IsSeparatedInForestAt` when `2 ≤ Fintype.card K`. -/
theorem isTwoTreeSeparatedAt_iff_isSeparatedInForestAt_of_two_le [Fintype K] {k : K → K → ℝ}
    (hK : 2 ≤ Fintype.card K) (x y : K) (F : Finset (JumpArc k)) :
    IsTwoTreeSeparatedAt k x y F ↔
      (rateDigraph k).IsSeparatedInForestAt F x y ∧ F.card = Fintype.card K - 2 := by
  rw [isTwoTreeSeparatedAt_iff, isTwoTreeForest_iff_card_of_two_le hK,
    DirectedMultigraph.isSeparatedInForestAt_def]; tauto

/-- `F ∈ ℱ^{x, y → z}`: `z` is a root of two-tree forest `F` reached from `y` but not `x`. -/
def IsTwoTreeSplitAt [Fintype K] (k : K → K → ℝ) (x y z : K) (F : Finset (JumpArc k)) : Prop :=
  IsTwoTreeForest k F ∧ (rateDigraph k).IsInForestRoot F z ∧
    (rateDigraph k).ReachesIn F y z ∧ ¬ (rateDigraph k).ReachesIn F x z
/-- Definitional expansion of `IsTwoTreeSplitAt`. -/
theorem isTwoTreeSplitAt_def [Fintype K] (k : K → K → ℝ) (x y z : K) (F : Finset (JumpArc k)) :
    IsTwoTreeSplitAt k x y z F = (IsTwoTreeForest k F ∧ (rateDigraph k).IsInForestRoot F z ∧
      (rateDigraph k).ReachesIn F y z ∧ ¬ (rateDigraph k).ReachesIn F x z) := by rfl
/-- Unfolding equivalence for `IsTwoTreeSplitAt`. -/
@[simp, grind =] theorem isTwoTreeSplitAt_iff [Fintype K] {k : K → K → ℝ} {x y z : K}
    {F : Finset (JumpArc k)} :
    IsTwoTreeSplitAt k x y z F ↔ IsTwoTreeForest k F ∧ (rateDigraph k).IsInForestRoot F z ∧
      (rateDigraph k).ReachesIn F y z ∧ ¬ (rateDigraph k).ReachesIn F x z := by rfl
/-- When `z = x`, the split class `ℱ^{x, y → x}` is empty. -/
theorem not_isTwoTreeSplitAt_self_left [Fintype K] (k : K → K → ℝ) (x y : K)
    (F : Finset (JumpArc k)) : ¬ IsTwoTreeSplitAt k x y x F := by
  simp [isTwoTreeSplitAt_iff, DirectedMultigraph.ReachesIn.refl]
/-- When `x = y`, the split class `ℱ^{x, x → z}` is empty. -/
theorem not_isTwoTreeSplitAt_same [Fintype K] (k : K → K → ℝ) (x z : K)
    (F : Finset (JumpArc k)) : ¬ IsTwoTreeSplitAt k x x z F := by simp [isTwoTreeSplitAt_iff]
/-- Asymmetric difference identity `ℱ^{x, y → z} = ℱ^{y → z} \ ℱ^{x → z}`. -/
theorem isTwoTreeSplitAt_iff_rooted_not_rooted [Fintype K] (k : K → K → ℝ) (x y z : K)
    (F : Finset (JumpArc k)) :
    IsTwoTreeSplitAt k x y z F ↔ IsTwoTreeRootedAt k y z F ∧ ¬ IsTwoTreeRootedAt k x z F := by
  rw [isTwoTreeSplitAt_iff, isTwoTreeRootedAt_iff, isTwoTreeRootedAt_iff]; tauto
/-- Asymmetric difference identity `ℱ^{x, y → z} = ℱ^{x, z} \ ℱ^{y, z}`. -/
theorem isTwoTreeSplitAt_iff_separated_not_separated [Fintype K] (k : K → K → ℝ) (x y z : K)
    (F : Finset (JumpArc k)) :
    IsTwoTreeSplitAt k x y z F ↔
      IsTwoTreeSeparatedAt k x z F ∧ ¬ IsTwoTreeSeparatedAt k y z F := by
  rw [isTwoTreeSplitAt_iff, isTwoTreeSeparatedAt_iff, isTwoTreeSeparatedAt_iff]; tauto

/-- Product weight `w(F) = ∏_{e ∈ F} k(e)` of a finite set of jump arcs `F`. -/
noncomputable def forestArcWeight (k : K → K → ℝ) (F : Finset (JumpArc k)) : ℝ :=
  ∏ e ∈ F, arcWeight k e
/-- Unapplied definitional expansion of `forestArcWeight`. -/
theorem forestArcWeight_def (k : K → K → ℝ) :
    forestArcWeight k = fun F : Finset (JumpArc k) ↦ ∏ e ∈ F, arcWeight k e := by rfl
/-- Pointwise evaluation of `forestArcWeight`. -/
@[simp, grind =] theorem forestArcWeight_apply (k : K → K → ℝ) (F : Finset (JumpArc k)) :
    forestArcWeight k F = ∏ e ∈ F, arcWeight k e := by rfl
/-- The empty arc set has unit product weight. -/
theorem forestArcWeight_empty (k : K → K → ℝ) : forestArcWeight k ∅ = 1 := by simp
/-- Every arc set `F : Finset (JumpArc k)` has strictly positive product weight. -/
theorem forestArcWeight_pos (k : K → K → ℝ) (F : Finset (JumpArc k)) :
    0 < forestArcWeight k F := Finset.prod_pos fun e _ ↦ arcWeight_pos k e
/-- Nonnegativity of `forestArcWeight k F`. -/
theorem forestArcWeight_nonneg (k : K → K → ℝ) (F : Finset (JumpArc k)) :
    0 ≤ forestArcWeight k F := (forestArcWeight_pos k F).le
/-- Compatibility of `forestArcWeight` with `spanningTreeWeight` on rooted spanning trees. -/
theorem forestArcWeight_coe_rootedSpanningTree (k : K → K → ℝ) {x : K}
    (T : RootedSpanningTree k x) : forestArcWeight k T.1 = spanningTreeWeight k T := by
  rw [forestArcWeight_apply, spanningTreeWeight_apply]

/-- Total number `|{F | IsTwoTreeForest k F}|` of spanning two-tree in-forests. -/
noncomputable def twoTreeForestCount [Fintype K] (k : K → K → ℝ) : ℕ :=
  (@Finset.filter _ (IsTwoTreeForest k) (Classical.decPred _) Finset.univ).card
/-- Definitional expansion of `twoTreeForestCount`. -/
theorem twoTreeForestCount_def [Fintype K] (k : K → K → ℝ) :
    twoTreeForestCount k =
      (@Finset.filter _ (IsTwoTreeForest k) (Classical.decPred _) Finset.univ).card := by rfl
/-- `twoTreeForestCount k` vanishes whenever `Fintype.card K < 2`. -/
theorem twoTreeForestCount_eq_zero_of_card_lt_two [Fintype K] {k : K → K → ℝ}
    (hK : Fintype.card K < 2) : twoTreeForestCount k = 0 := by
  rw [twoTreeForestCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  exact fun F hF ↦ not_isTwoTreeForest_of_card_lt_two hK F
    ((@Finset.mem_filter _ (IsTwoTreeForest k) (Classical.decPred _) Finset.univ F).mp hF).2

/-- Total weight `w(x → y)` of two-tree spanning in-forests in which `x` reaches root `y`. -/
noncomputable def twoTreeRootedWeight [Fintype K] (k : K → K → ℝ) (x y : K) : ℝ :=
  ∑ F ∈ @Finset.filter _ (IsTwoTreeRootedAt k x y) (Classical.decPred _) Finset.univ,
    forestArcWeight k F
/-- Unapplied definitional expansion of `twoTreeRootedWeight`. -/
theorem twoTreeRootedWeight_def [Fintype K] (k : K → K → ℝ) :
    twoTreeRootedWeight k = fun x y : K ↦
      ∑ F ∈ @Finset.filter _ (IsTwoTreeRootedAt k x y) (Classical.decPred _) Finset.univ,
        forestArcWeight k F := by rfl
/-- Pointwise evaluation of `twoTreeRootedWeight`. -/
@[simp, grind =] theorem twoTreeRootedWeight_apply [Fintype K] (k : K → K → ℝ) (x y : K) :
    twoTreeRootedWeight k x y =
      ∑ F ∈ @Finset.filter _ (IsTwoTreeRootedAt k x y) (Classical.decPred _) Finset.univ,
        forestArcWeight k F := by rfl
/-- Nonnegativity `0 ≤ twoTreeRootedWeight k x y`. -/
theorem twoTreeRootedWeight_nonneg [Fintype K] (k : K → K → ℝ) (x y : K) :
    0 ≤ twoTreeRootedWeight k x y := Finset.sum_nonneg fun F _ ↦ forestArcWeight_nonneg k F
/-- When `Fintype.card K < 2`, `twoTreeRootedWeight k x y = 0`. -/
theorem twoTreeRootedWeight_eq_zero_of_card_lt_two [Fintype K] {k : K → K → ℝ}
    (hK : Fintype.card K < 2) (x y : K) : twoTreeRootedWeight k x y = 0 :=
  sum_filter_eq_zero_of_not (fun F h ↦ not_isTwoTreeForest_of_card_lt_two hK F h.1) _
/-- Agreement of `twoTreeRootedWeight` with `rootedInForestWeightSum` when `2 ≤ card K`. -/
theorem twoTreeRootedWeight_eq_rootedInForestWeightSum_of_two_le [Fintype K] {k : K → K → ℝ}
    (hK : 2 ≤ Fintype.card K) (x y : K) :
    twoTreeRootedWeight k x y =
      (rateDigraph k).rootedInForestWeightSum (arcWeight k) (Fintype.card K - 2) x y := by
  classical
  rw [twoTreeRootedWeight_apply, DirectedMultigraph.rootedInForestWeightSum_def,
    filter_classical_eq, filter_classical_eq]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl; ext F
  simp only [Finset.mem_filter, Finset.mem_univ, true_and,
    isTwoTreeRootedAt_iff_isRootedInForestAt_of_two_le hK]

/-- Total weight `w(x, y)` of two-tree spanning in-forests separating `x` from root `y`. -/
noncomputable def twoTreeSeparatedWeight [Fintype K] (k : K → K → ℝ) (x y : K) : ℝ :=
  ∑ F ∈ @Finset.filter _ (IsTwoTreeSeparatedAt k x y) (Classical.decPred _) Finset.univ,
    forestArcWeight k F
/-- Unapplied definitional expansion of `twoTreeSeparatedWeight`. -/
theorem twoTreeSeparatedWeight_def [Fintype K] (k : K → K → ℝ) :
    twoTreeSeparatedWeight k = fun x y : K ↦
      ∑ F ∈ @Finset.filter _ (IsTwoTreeSeparatedAt k x y) (Classical.decPred _) Finset.univ,
        forestArcWeight k F := by rfl
/-- Pointwise evaluation of `twoTreeSeparatedWeight`. -/
@[simp, grind =] theorem twoTreeSeparatedWeight_apply [Fintype K] (k : K → K → ℝ) (x y : K) :
    twoTreeSeparatedWeight k x y =
      ∑ F ∈ @Finset.filter _ (IsTwoTreeSeparatedAt k x y) (Classical.decPred _) Finset.univ,
        forestArcWeight k F := by rfl
/-- Nonnegativity `0 ≤ twoTreeSeparatedWeight k x y`. -/
theorem twoTreeSeparatedWeight_nonneg [Fintype K] (k : K → K → ℝ) (x y : K) :
    0 ≤ twoTreeSeparatedWeight k x y := Finset.sum_nonneg fun F _ ↦ forestArcWeight_nonneg k F
/-- Diagonal vanishing `twoTreeSeparatedWeight k x x = 0`. -/
@[grind =] theorem twoTreeSeparatedWeight_self [Fintype K] (k : K → K → ℝ) (x : K) :
    twoTreeSeparatedWeight k x x = 0 :=
  sum_filter_eq_zero_of_not (not_isTwoTreeSeparatedAt_self k x) _
/-- When `Fintype.card K < 2`, `twoTreeSeparatedWeight k x y = 0`. -/
theorem twoTreeSeparatedWeight_eq_zero_of_card_lt_two [Fintype K] {k : K → K → ℝ}
    (hK : Fintype.card K < 2) (x y : K) : twoTreeSeparatedWeight k x y = 0 :=
  sum_filter_eq_zero_of_not (fun F h ↦ not_isTwoTreeForest_of_card_lt_two hK F h.1) _
/-- Agreement of `twoTreeSeparatedWeight` with `separatedInForestWeightSum` (`2 ≤ card K`). -/
theorem twoTreeSeparatedWeight_eq_separatedInForestWeightSum_of_two_le [Fintype K]
    {k : K → K → ℝ} (hK : 2 ≤ Fintype.card K) (x y : K) :
    twoTreeSeparatedWeight k x y =
      (rateDigraph k).separatedInForestWeightSum (arcWeight k) (Fintype.card K - 2) x y := by
  classical
  rw [twoTreeSeparatedWeight_apply, DirectedMultigraph.separatedInForestWeightSum_def,
    filter_classical_eq, filter_classical_eq]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl; ext F
  simp only [Finset.mem_filter, Finset.mem_univ, true_and,
    isTwoTreeSeparatedAt_iff_isSeparatedInForestAt_of_two_le hK]

/-- Total weight `w(ℱ^{x, y → z})` of two-tree in-forests where `y` reaches root `z` and `x`
lies in the other tree. -/
noncomputable def twoTreeSplitWeight [Fintype K] (k : K → K → ℝ) (x y z : K) : ℝ :=
  ∑ F ∈ @Finset.filter _ (IsTwoTreeSplitAt k x y z) (Classical.decPred _) Finset.univ,
    forestArcWeight k F
/-- Unapplied definitional expansion of `twoTreeSplitWeight`. -/
theorem twoTreeSplitWeight_def [Fintype K] (k : K → K → ℝ) :
    twoTreeSplitWeight k = fun x y z : K ↦
      ∑ F ∈ @Finset.filter _ (IsTwoTreeSplitAt k x y z) (Classical.decPred _) Finset.univ,
        forestArcWeight k F := by rfl
/-- Pointwise evaluation of `twoTreeSplitWeight`. -/
@[simp, grind =] theorem twoTreeSplitWeight_apply [Fintype K] (k : K → K → ℝ) (x y z : K) :
    twoTreeSplitWeight k x y z =
      ∑ F ∈ @Finset.filter _ (IsTwoTreeSplitAt k x y z) (Classical.decPred _) Finset.univ,
        forestArcWeight k F := by rfl
/-- Nonnegativity `0 ≤ twoTreeSplitWeight k x y z`. -/
theorem twoTreeSplitWeight_nonneg [Fintype K] (k : K → K → ℝ) (x y z : K) :
    0 ≤ twoTreeSplitWeight k x y z := Finset.sum_nonneg fun F _ ↦ forestArcWeight_nonneg k F
/-- Vanishing `twoTreeSplitWeight k x y x = 0` when `z = x`. -/
@[grind =] theorem twoTreeSplitWeight_self_left [Fintype K] (k : K → K → ℝ) (x y : K) :
    twoTreeSplitWeight k x y x = 0 :=
  sum_filter_eq_zero_of_not (not_isTwoTreeSplitAt_self_left k x y) _
/-- Vanishing `twoTreeSplitWeight k x x z = 0` when `x = y`. -/
@[grind =] theorem twoTreeSplitWeight_same [Fintype K] (k : K → K → ℝ) (x z : K) :
    twoTreeSplitWeight k x x z = 0 :=
  sum_filter_eq_zero_of_not (not_isTwoTreeSplitAt_same k x z) _
/-- When `Fintype.card K < 2`, `twoTreeSplitWeight k x y z = 0`. -/
theorem twoTreeSplitWeight_eq_zero_of_card_lt_two [Fintype K] {k : K → K → ℝ}
    (hK : Fintype.card K < 2) (x y z : K) : twoTreeSplitWeight k x y z = 0 :=
  sum_filter_eq_zero_of_not (fun F h ↦ not_isTwoTreeForest_of_card_lt_two hK F h.1) _

/-- Total weight `W_2 = ∑_{F ∈ ℱ} w(F)` of all spanning two-tree in-forests of `rateDigraph k`. -/
noncomputable def totalTwoTreeWeight [Fintype K] (k : K → K → ℝ) : ℝ :=
  ∑ F ∈ @Finset.filter _ (IsTwoTreeForest k) (Classical.decPred _) Finset.univ,
    forestArcWeight k F
/-- Definitional expansion of `totalTwoTreeWeight`. -/
theorem totalTwoTreeWeight_def [Fintype K] (k : K → K → ℝ) :
    totalTwoTreeWeight k =
      ∑ F ∈ @Finset.filter _ (IsTwoTreeForest k) (Classical.decPred _) Finset.univ,
        forestArcWeight k F := by rfl
/-- Nonnegativity `0 ≤ totalTwoTreeWeight k`. -/
theorem totalTwoTreeWeight_nonneg [Fintype K] (k : K → K → ℝ) :
    0 ≤ totalTwoTreeWeight k := Finset.sum_nonneg fun F _ ↦ forestArcWeight_nonneg k F
/-- When `Fintype.card K < 2`, `totalTwoTreeWeight k = 0`. -/
theorem totalTwoTreeWeight_eq_zero_of_card_lt_two [Fintype K] {k : K → K → ℝ}
    (hK : Fintype.card K < 2) : totalTwoTreeWeight k = 0 :=
  sum_filter_eq_zero_of_not (not_isTwoTreeForest_of_card_lt_two hK) _
/-- Agreement of `totalTwoTreeWeight` with `inForestWeightSum` when `2 ≤ Fintype.card K`. -/
theorem totalTwoTreeWeight_eq_inForestWeightSum_of_two_le [Fintype K] {k : K → K → ℝ}
    (hK : 2 ≤ Fintype.card K) :
    totalTwoTreeWeight k =
      (rateDigraph k).inForestWeightSum (arcWeight k) (Fintype.card K - 2) := by
  classical
  rw [totalTwoTreeWeight_def, DirectedMultigraph.inForestWeightSum_def,
    filter_classical_eq, filter_classical_eq]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl; ext F
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, isTwoTreeForest_iff_card_of_two_le hK]

/-- Set-complement weight identity `w(y → y) - w(x → y) = w(x, y)`. -/
theorem twoTreeRootedWeight_self_sub_eq_twoTreeSeparatedWeight [Fintype K] (k : K → K → ℝ)
    (x y : K) :
    twoTreeRootedWeight k y y - twoTreeRootedWeight k x y = twoTreeSeparatedWeight k x y := by
  rcases lt_or_ge (Fintype.card K) 2 with hK | hK
  · rw [twoTreeRootedWeight_eq_zero_of_card_lt_two hK,
      twoTreeRootedWeight_eq_zero_of_card_lt_two hK,
      twoTreeSeparatedWeight_eq_zero_of_card_lt_two hK, sub_self]
  · rw [twoTreeRootedWeight_eq_rootedInForestWeightSum_of_two_le hK,
      twoTreeRootedWeight_eq_rootedInForestWeightSum_of_two_le hK,
      twoTreeSeparatedWeight_eq_separatedInForestWeightSum_of_two_le hK,
      DirectedMultigraph.rootedInForestWeightSum_self_sub_eq_separatedInForestWeightSum]

/-- Partition identity `∑ y, w(x → y) = W_2` across the unique root `y` reached from `x`. -/
theorem sum_twoTreeRootedWeight [Fintype K] (k : K → K → ℝ) (x : K) :
    ∑ y : K, twoTreeRootedWeight k x y = totalTwoTreeWeight k := by
  rcases lt_or_ge (Fintype.card K) 2 with hK | hK
  · simp_rw [twoTreeRootedWeight_eq_zero_of_card_lt_two hK, Finset.sum_const_zero,
      totalTwoTreeWeight_eq_zero_of_card_lt_two hK]
  · simp_rw [twoTreeRootedWeight_eq_rootedInForestWeightSum_of_two_le hK,
      totalTwoTreeWeight_eq_inForestWeightSum_of_two_le hK,
      DirectedMultigraph.sum_rootedInForestWeightSum]

/-- Partition identity `∑ y, w(x, y) = W_2` across the unique root `y` separated from `x`. -/
theorem sum_twoTreeSeparatedWeight [Fintype K] (k : K → K → ℝ) (x : K) :
    ∑ y : K, twoTreeSeparatedWeight k x y = totalTwoTreeWeight k := by
  rcases lt_or_ge (Fintype.card K) 2 with hK | hK
  · simp_rw [twoTreeSeparatedWeight_eq_zero_of_card_lt_two hK, Finset.sum_const_zero,
      totalTwoTreeWeight_eq_zero_of_card_lt_two hK]
  · simp_rw [twoTreeSeparatedWeight_eq_separatedInForestWeightSum_of_two_le hK,
      totalTwoTreeWeight_eq_inForestWeightSum_of_two_le hK,
      DirectedMultigraph.sum_separatedInForestWeightSum_sub_two _ _ hK]

/-- Intersection-cancellation identity `w(y → z) - w(x → z) = w(ℱ^{x, y → z}) - w(ℱ^{y, x → z})`. -/
theorem twoTreeRootedWeight_sub_eq_twoTreeSplitWeight_sub [Fintype K] (k : K → K → ℝ)
    (x y z : K) :
    twoTreeRootedWeight k y z - twoTreeRootedWeight k x z =
      twoTreeSplitWeight k x y z - twoTreeSplitWeight k y x z := by
  classical
  simp_rw [twoTreeRootedWeight_apply, twoTreeSplitWeight_apply, filter_classical_eq]
  rw [sum_filter_sub_sum_filter]
  congr 1 <;> refine Finset.sum_congr ?_ fun _ _ ↦ rfl <;> ext F <;>
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      isTwoTreeSplitAt_iff_rooted_not_rooted]

/-- Intersection-cancellation identity `w(x, z) - w(y, z) = w(ℱ^{x, y → z}) - w(ℱ^{y, x → z})`. -/
theorem twoTreeSeparatedWeight_sub_eq_twoTreeSplitWeight_sub [Fintype K] (k : K → K → ℝ)
    (x y z : K) :
    twoTreeSeparatedWeight k x z - twoTreeSeparatedWeight k y z =
      twoTreeSplitWeight k x y z - twoTreeSplitWeight k y x z := by
  classical
  simp_rw [twoTreeSeparatedWeight_apply, twoTreeSplitWeight_apply, filter_classical_eq]
  rw [sum_filter_sub_sum_filter]
  congr 1 <;> refine Finset.sum_congr ?_ fun _ _ ↦ rfl <;> ext F <;>
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      isTwoTreeSplitAt_iff_separated_not_separated]

/-- The cardinality of `ℱ^{x → y}` is bounded above by `twoTreeForestCount k`. -/
theorem card_filter_isTwoTreeRootedAt_le_twoTreeForestCount [Fintype K] (k : K → K → ℝ)
    (x y : K) :
    (@Finset.filter _ (IsTwoTreeRootedAt k x y) (Classical.decPred _) Finset.univ).card ≤
      twoTreeForestCount k := by
  rw [twoTreeForestCount_def]
  exact Finset.card_le_card fun F hF ↦
    (@Finset.mem_filter _ (IsTwoTreeForest k) (Classical.decPred _) Finset.univ F).mpr
      ⟨Finset.mem_univ F, ((@Finset.mem_filter _ (IsTwoTreeRootedAt k x y) (Classical.decPred _)
        Finset.univ F).mp hF).2.1⟩

end TwoTreeForestsAndWeights

/-! ### 2. Combinatorial edge-swap and root tree-gluing bijections -/

section CombinatorialBijections

variable {K : Type*}

private lemma transGen_mono {α : Type*} {r₁ r₂ : α → α → Prop} (h : ∀ a b, r₁ a b → r₂ a b)
    {u w : α} (ht : Relation.TransGen r₁ u w) : Relation.TransGen r₂ u w := by
  induction ht with
  | single h₁ => exact Relation.TransGen.single (h _ _ h₁)
  | tail _ h₂ ih => exact Relation.TransGen.tail ih (h _ _ h₂)
private lemma isInForest_outdeg {V E : Type*} {G : DirectedMultigraph V E} {F : Finset E}
    (hF : G.IsInForest F) :
    ∀ v : V, ∀ e₁ ∈ F, ∀ e₂ ∈ F, G.src e₁ = v → G.src e₂ = v → e₁ = e₂ :=
  ((G.isInForest_def F).mp hF).1
private lemma isInForest_acyclic {V E : Type*} {G : DirectedMultigraph V E} {F : Finset E}
    (hF : G.IsInForest F) :
    ∀ v : V, ¬ Relation.TransGen (fun x y ↦ ∃ e ∈ F, G.src e = x ∧ G.tgt e = y) v v :=
  ((G.isInForest_def F).mp hF).2
private lemma isInForestRoot_ne {V E : Type*} {G : DirectedMultigraph V E} {F : Finset E}
    {r : V} (hr : G.IsInForestRoot F r) {e : E} (he : e ∈ F) : G.src e ≠ r :=
  (G.isInForestRoot_def F r).mp hr e he
private lemma isInForest_mono {V E : Type*} {G : DirectedMultigraph V E} {F₁ F₂ : Finset E}
    (hsub : F₁ ⊆ F₂) (hF₂ : G.IsInForest F₂) : G.IsInForest F₁ :=
  (G.isInForest_def F₁).mpr ⟨fun v e₁ he₁ e₂ he₂ hs₁ hs₂ ↦
    isInForest_outdeg hF₂ v e₁ (hsub he₁) e₂ (hsub he₂) hs₁ hs₂, fun v hcyc ↦
    isInForest_acyclic hF₂ v
      (transGen_mono (fun _ _ ⟨e, he, hs, ht⟩ ↦ ⟨e, hsub he, hs, ht⟩) hcyc)⟩
private lemma reachesIn_mono {V E : Type*} {G : DirectedMultigraph V E} {F₁ F₂ : Finset E}
    (hsub : F₁ ⊆ F₂) {u v : V} (hr : G.ReachesIn F₁ u v) : G.ReachesIn F₂ u v := by
  rw [DirectedMultigraph.reachesIn_def] at hr ⊢
  induction hr with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ h ih =>
    obtain ⟨e, he, hs, ht⟩ := h; exact Relation.ReflTransGen.tail ih ⟨e, hsub he, hs, ht⟩
private lemma reachesIn_eq_of_root {V E : Type*} {G : DirectedMultigraph V E} {F : Finset E}
    {r v : V} (hr : G.IsInForestRoot F r) (h : G.ReachesIn F r v) : r = v := by
  rcases Relation.ReflTransGen.cases_head ((G.reachesIn_def F r v).mp h) with
    rfl | ⟨_, ⟨e, he, hs, -⟩, -⟩
  · rfl
  · exact absurd hs (isInForestRoot_ne hr he)

private lemma unique_root_of_outdeg_le_one {V E : Type*} {G : DirectedMultigraph V E}
    {F : Finset E} (hOut : ∀ v : V, ∀ e₁ ∈ F, ∀ e₂ ∈ F, G.src e₁ = v → G.src e₂ = v → e₁ = e₂)
    {v r₁ r₂ : V} (hr₁ : G.IsInForestRoot F r₁) (h₁ : G.ReachesIn F v r₁)
    (hr₂ : G.IsInForestRoot F r₂) (h₂ : G.ReachesIn F v r₂) : r₁ = r₂ := by
  rw [DirectedMultigraph.reachesIn_def] at h₁ h₂
  induction h₁ using Relation.ReflTransGen.head_induction_on with
  | refl => exact reachesIn_eq_of_root hr₁ ((G.reachesIn_def F r₁ r₂).mpr h₂)
  | @head a b hab _ ih =>
    rcases hab with ⟨e₁, he₁, hs₁, ht₁⟩
    rcases Relation.ReflTransGen.cases_head h₂ with rfl | ⟨c, ⟨e₂, he₂, hs₂, ht₂⟩, hcr₂⟩
    · exact absurd hs₁ (isInForestRoot_ne hr₂ he₁)
    · exact ih ((ht₁.symm.trans ((congrArg G.tgt (hOut a e₁ he₁ e₂ he₂ hs₁ hs₂)).trans ht₂)) ▸
        hcr₂)

private lemma not_reachesIn_src_of_mem_isInForest {V E : Type*} {G : DirectedMultigraph V E}
    {F : Finset E} (hF : G.IsInForest F) {e : E} (he : e ∈ F) :
    ¬ G.ReachesIn F (G.tgt e) (G.src e) := fun hreach ↦
  isInForest_acyclic hF (G.src e) (Relation.TransGen.head' ⟨e, he, rfl, rfl⟩
    ((G.reachesIn_def F (G.tgt e) (G.src e)).mp hreach))
private lemma isInForestRoot_insert_iff {V E : Type*} [DecidableEq E]
    {G : DirectedMultigraph V E} (F₀ : Finset E) (e_in : E) (v : V) :
    G.IsInForestRoot (insert e_in F₀) v ↔ G.src e_in ≠ v ∧ G.IsInForestRoot F₀ v := by
  simp [DirectedMultigraph.isInForestRoot_def, Finset.mem_insert, forall_eq_or_imp]
private lemma inForestRoots_insert_of_src {V E : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq E] {G : DirectedMultigraph V E} (F₀ : Finset E) {e_in : E} {x : V}
    (hs : G.src e_in = x) :
    G.inForestRoots (insert e_in F₀) = (G.inForestRoots F₀).erase x := by
  ext v; simp [DirectedMultigraph.mem_inForestRoots, isInForestRoot_insert_iff, hs, eq_comm]

private lemma isInForest_insert_of_root {V E : Type*} [Finite V] [DecidableEq E]
    {G : DirectedMultigraph V E} {F₀ : Finset E} (hF₀ : G.IsInForest F₀)
    {x y : V} (hx₀ : G.IsInForestRoot F₀ x) {e_in : E} (hs : G.src e_in = x)
    (ht : G.tgt e_in = y) (hyx : ¬ G.ReachesIn F₀ y x) : G.IsInForest (insert e_in F₀) := by
  have hOut : ∀ v : V, ∀ e₁ ∈ insert e_in F₀, ∀ e₂ ∈ insert e_in F₀,
      G.src e₁ = v → G.src e₂ = v → e₁ = e₂ := by
    intro v e₁ he₁ e₂ he₂ hs₁ hs₂
    rcases Finset.mem_insert.mp he₁ with rfl | he₁₀ <;>
      rcases Finset.mem_insert.mp he₂ with rfl | he₂₀
    · rfl
    · exact absurd (hs₂.trans hs₁.symm |>.trans hs) (isInForestRoot_ne hx₀ he₂₀)
    · exact absurd (hs₁.trans hs₂.symm |>.trans hs) (isInForestRoot_ne hx₀ he₁₀)
    · exact isInForest_outdeg hF₀ v e₁ he₁₀ e₂ he₂₀ hs₁ hs₂
  rw [DirectedMultigraph.isInForest_iff_existsUnique_root_reachesIn]
  refine ⟨hOut, fun v ↦ existsUnique_of_exists_of_unique ?_
    (fun r₁ r₂ ⟨hr₁, h₁⟩ ⟨hr₂, h₂⟩ ↦ unique_root_of_outdeg_le_one hOut hr₁ h₁ hr₂ h₂)⟩
  let ry := G.inForestRoot hF₀ y
  have hy_ry : G.ReachesIn F₀ y ry := DirectedMultigraph.reachesIn_inForestRoot hF₀ y
  have hry' : G.IsInForestRoot (insert e_in F₀) ry := (isInForestRoot_insert_iff F₀ e_in ry).mpr
    ⟨hs ▸ fun h ↦ hyx (h.symm ▸ hy_ry), DirectedMultigraph.isInForestRoot_inForestRoot hF₀ y⟩
  have hx_ry' : G.ReachesIn (insert e_in F₀) x ry :=
    (hs ▸ ht ▸ DirectedMultigraph.ReachesIn.single (Finset.mem_insert_self e_in F₀)).trans
      (reachesIn_mono (Finset.subset_insert e_in F₀) hy_ry)
  let rv := G.inForestRoot hF₀ v
  have hv_rv' : G.ReachesIn (insert e_in F₀) v rv :=
    reachesIn_mono (Finset.subset_insert e_in F₀) (DirectedMultigraph.reachesIn_inForestRoot hF₀ v)
  by_cases hrvx : rv = x
  · exact ⟨ry, hry', (hrvx ▸ hv_rv').trans hx_ry'⟩
  · exact ⟨rv, (isInForestRoot_insert_iff F₀ e_in rv).mpr
      ⟨hs ▸ Ne.symm hrvx, DirectedMultigraph.isInForestRoot_inForestRoot hF₀ v⟩, hv_rv'⟩

private lemma reachesIn_insert_root_iff {V E : Type*} [Finite V] [DecidableEq E]
    {G : DirectedMultigraph V E} {F₀ : Finset E} (hF₀ : G.IsInForest F₀)
    {x y : V} (hx₀ : G.IsInForestRoot F₀ x) {e_in : E} (hs : G.src e_in = x)
    (ht : G.tgt e_in = y) (hyx : ¬ G.ReachesIn F₀ y x)
    {r : V} (hr₀ : G.IsInForestRoot F₀ r) (hrx : r ≠ x) (v : V) :
    G.ReachesIn (insert e_in F₀) v r ↔
      G.ReachesIn F₀ v r ∨ (G.ReachesIn F₀ v x ∧ G.ReachesIn F₀ y r) := by
  have hF' := isInForest_insert_of_root hF₀ hx₀ hs ht hyx
  have hr' : G.IsInForestRoot (insert e_in F₀) r :=
    (isInForestRoot_insert_iff F₀ e_in r).mpr ⟨hs ▸ hrx.symm, hr₀⟩
  refine ⟨fun hvr' ↦ ?_, ?_⟩
  · let rv := G.inForestRoot hF₀ v
    have hv_rv : G.ReachesIn F₀ v rv := DirectedMultigraph.reachesIn_inForestRoot hF₀ v
    by_cases hrvx : rv = x
    · right
      let ry := G.inForestRoot hF₀ y
      have hy_ry : G.ReachesIn F₀ y ry := DirectedMultigraph.reachesIn_inForestRoot hF₀ y
      have hry' : G.IsInForestRoot (insert e_in F₀) ry :=
        (isInForestRoot_insert_iff F₀ e_in ry).mpr
          ⟨hs ▸ fun h ↦ hyx (h.symm ▸ hy_ry), DirectedMultigraph.isInForestRoot_inForestRoot hF₀ y⟩
      have hv_ry' : G.ReachesIn (insert e_in F₀) v ry :=
        (reachesIn_mono (Finset.subset_insert e_in F₀) (hrvx ▸ hv_rv)).trans
          ((hs ▸ ht ▸ DirectedMultigraph.ReachesIn.single (Finset.mem_insert_self e_in F₀)).trans
            (reachesIn_mono (Finset.subset_insert e_in F₀) hy_ry))
      exact ⟨hrvx ▸ hv_rv,
        unique_root_of_outdeg_le_one (isInForest_outdeg hF') hry' hv_ry' hr' hvr' ▸ hy_ry⟩
    · left
      have hrv' : G.IsInForestRoot (insert e_in F₀) rv := (isInForestRoot_insert_iff F₀ e_in rv).mpr
        ⟨hs ▸ Ne.symm hrvx, DirectedMultigraph.isInForestRoot_inForestRoot hF₀ v⟩
      exact unique_root_of_outdeg_le_one (isInForest_outdeg hF') hrv'
        (reachesIn_mono (Finset.subset_insert e_in F₀) hv_rv) hr' hvr' ▸ hv_rv
  · rintro (hvr | ⟨hvx, hyr⟩)
    · exact reachesIn_mono (Finset.subset_insert e_in F₀) hvr
    · exact (reachesIn_mono (Finset.subset_insert e_in F₀) hvx).trans
        ((hs ▸ ht ▸ DirectedMultigraph.ReachesIn.single (Finset.mem_insert_self e_in F₀)).trans
          (reachesIn_mono (Finset.subset_insert e_in F₀) hyr))

private lemma isInForestRoot_erase_self {V E : Type*} [DecidableEq E]
    {G : DirectedMultigraph V E} {F : Finset E} (hF : G.IsInForest F) {e_out : E}
    (he_out : e_out ∈ F) : G.IsInForestRoot (F.erase e_out) (G.src e_out) :=
  (G.isInForestRoot_def _ _).mpr fun e he hs ↦
    (Finset.mem_erase.mp he).1 (isInForest_outdeg hF _ e (Finset.mem_erase.mp he).2 e_out he_out
      hs rfl)
private lemma inForestRoots_erase_of_mem {V E : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq E] {G : DirectedMultigraph V E} {F : Finset E} (hF : G.IsInForest F)
    {e_out : E} (he_out : e_out ∈ F) :
    G.inForestRoots (F.erase e_out) = insert (G.src e_out) (G.inForestRoots F) := by
  have herase : (G.inForestRoots (F.erase e_out)).erase (G.src e_out) = G.inForestRoots F := by
    rw [← inForestRoots_insert_of_src (F.erase e_out) rfl, Finset.insert_erase he_out]
  rw [← herase, Finset.insert_erase
    ((G.mem_inForestRoots _ _).mpr (isInForestRoot_erase_self hF he_out))]
private lemma existsUnique_outArc_of_not_root {k : K → K → ℝ} {F : Finset (JumpArc k)}
    (hF : (rateDigraph k).IsInForest F) {x : K} (hx : ¬ (rateDigraph k).IsInForestRoot F x) :
    ∃! e : JumpArc k, e ∈ F ∧ (rateDigraph k).src e = x := by
  rw [DirectedMultigraph.isInForestRoot_def] at hx; push Not at hx
  obtain ⟨e₀, he₀, hs₀⟩ := hx
  exact ⟨e₀, ⟨he₀, hs₀⟩, fun e ⟨he, hs⟩ ↦ isInForest_outdeg hF x e he e₀ he₀ hs hs₀⟩
private noncomputable def outArcOfForest {k : K → K → ℝ} {F : Finset (JumpArc k)}
    (hF : (rateDigraph k).IsInForest F) {x : K}
    (hx : ¬ (rateDigraph k).IsInForestRoot F x) : JumpArc k :=
  (existsUnique_outArc_of_not_root hF hx).choose
private lemma outArcOfForest_mem {k : K → K → ℝ} {F : Finset (JumpArc k)}
    (hF : (rateDigraph k).IsInForest F) {x : K}
    (hx : ¬ (rateDigraph k).IsInForestRoot F x) : outArcOfForest hF hx ∈ F :=
  (existsUnique_outArc_of_not_root hF hx).choose_spec.1.1
private lemma outArcOfForest_src {k : K → K → ℝ} {F : Finset (JumpArc k)}
    (hF : (rateDigraph k).IsInForest F) {x : K}
    (hx : ¬ (rateDigraph k).IsInForestRoot F x) :
    (rateDigraph k).src (outArcOfForest hF hx) = x :=
  (existsUnique_outArc_of_not_root hF hx).choose_spec.1.2
private lemma outArcOfForest_unique {k : K → K → ℝ} {F : Finset (JumpArc k)}
    (hF : (rateDigraph k).IsInForest F) {x : K}
    (hx : ¬ (rateDigraph k).IsInForestRoot F x) {e : JumpArc k}
    (he : e ∈ F) (hs : (rateDigraph k).src e = x) : e = outArcOfForest hF hx :=
  (existsUnique_outArc_of_not_root hF hx).choose_spec.2 e ⟨he, hs⟩
private lemma adj_outArcOfForest_tgt {k : K → K → ℝ} {F : Finset (JumpArc k)}
    (hF : (rateDigraph k).IsInForest F) {x : K}
    (hx : ¬ (rateDigraph k).IsInForestRoot F x) :
    (supportDigraph k).Adj x ((rateDigraph k).tgt (outArcOfForest hF hx)) := by
  have hadj := adj_supportDigraph_rateDigraph k (outArcOfForest hF hx)
  rwa [outArcOfForest_src hF hx] at hadj

/-- In `ℱ^{y, x → z}` with `x ≠ z`, vertex `x` reaches root `z` and so is never a root of `F`. -/
theorem not_isInForestRoot_of_isTwoTreeSplitAt_right [Fintype K] {k : K → K → ℝ}
    {x y z : K} (hxz : x ≠ z) {F : Finset (JumpArc k)} (h : IsTwoTreeSplitAt k y x z F) :
    ¬ (rateDigraph k).IsInForestRoot F x :=
  fun hx ↦ hxz (reachesIn_eq_of_root hx h.2.2.1)

/-- For `z = x`, `F ∈ ℱ^{y, x → x}` iff `x` is a root of `F` and `F ∈ ℱ^{x, y → r}` (`r ≠ x`). -/
theorem isTwoTreeSplitAt_self_right_iff [Fintype K] (k : K → K → ℝ) (x y : K)
    (F : Finset (JumpArc k)) :
    IsTwoTreeSplitAt k y x x F ↔
      ∃ r : K, r ≠ x ∧ IsTwoTreeSplitAt k x y r F ∧ (rateDigraph k).IsInForestRoot F x := by
  refine ⟨fun ⟨hF, hx_root, _, hnyx⟩ ↦ ?_, fun ⟨r, hrx, ⟨hF, hr_root, hyr, _⟩, hx_root⟩ ↦ ?_⟩
  · let r := (rateDigraph k).inForestRoot hF.isInForest y
    have hyr : (rateDigraph k).ReachesIn F y r :=
      DirectedMultigraph.reachesIn_inForestRoot hF.isInForest y
    have hrx : r ≠ x := fun h ↦ hnyx (h ▸ hyr)
    exact ⟨r, hrx, ⟨hF, DirectedMultigraph.isInForestRoot_inForestRoot hF.isInForest y, hyr,
      fun h ↦ hrx.symm (reachesIn_eq_of_root hx_root h)⟩, hx_root⟩
  · refine ⟨hF, hx_root, DirectedMultigraph.ReachesIn.refl _ _ x, fun hyx ↦ hrx ?_⟩
    exact unique_root_of_outdeg_le_one (isInForest_outdeg hF.isInForest) hr_root hyr hx_root hyx

/-- Non-root split pair carrier `{(y, F) | k(x, y) > 0, F ∈ ℱ^{x, y → z}, x ∉ roots(F)}`. -/
abbrev SplitNonRootLeft [Fintype K] (k : K → K → ℝ) (x z : K) : Type _ :=
  {p : {y : K // (supportDigraph k).Adj x y} × Finset (JumpArc k) //
    IsTwoTreeSplitAt k x p.1.1 z p.2 ∧ ¬ (rateDigraph k).IsInForestRoot p.2 x}

/-- Definitional expansion of `SplitNonRootLeft`. -/
theorem splitNonRootLeft_def [Fintype K] (k : K → K → ℝ) (x z : K) :
    SplitNonRootLeft k x z =
      {p : {y : K // (supportDigraph k).Adj x y} × Finset (JumpArc k) //
        IsTwoTreeSplitAt k x p.1.1 z p.2 ∧ ¬ (rateDigraph k).IsInForestRoot p.2 x} := by rfl

/-- Finite-type instance on `SplitNonRootLeft k x z`. -/
noncomputable instance instFintypeSplitNonRootLeft [Fintype K] (k : K → K → ℝ) (x z : K) :
    Fintype (SplitNonRootLeft k x z) := by
  let _ : Fintype {y : K // (supportDigraph k).Adj x y} :=
    @Subtype.fintype K (fun y ↦ (supportDigraph k).Adj x y) (Classical.decPred _) inferInstance
  exact @Subtype.fintype _ _ (Classical.decPred _) inferInstance

/-- Opposite split pair carrier `{(y', F') | k(x, y') > 0, F' ∈ ℱ^{y', x → z}}`. -/
abbrev SplitNonRootRight [Fintype K] (k : K → K → ℝ) (x z : K) : Type _ :=
  {q : {y' : K // (supportDigraph k).Adj x y'} × Finset (JumpArc k) //
    IsTwoTreeSplitAt k q.1.1 x z q.2}

/-- Definitional expansion of `SplitNonRootRight`. -/
theorem splitNonRootRight_def [Fintype K] (k : K → K → ℝ) (x z : K) :
    SplitNonRootRight k x z =
      {q : {y' : K // (supportDigraph k).Adj x y'} × Finset (JumpArc k) //
        IsTwoTreeSplitAt k q.1.1 x z q.2} := by rfl

/-- Finite-type instance on `SplitNonRootRight k x z`. -/
noncomputable instance instFintypeSplitNonRootRight [Fintype K] (k : K → K → ℝ) (x z : K) :
    Fintype (SplitNonRootRight k x z) := by
  let _ : Fintype {y' : K // (supportDigraph k).Adj x y'} :=
    @Subtype.fintype K (fun y' ↦ (supportDigraph k).Adj x y') (Classical.decPred _) inferInstance
  exact @Subtype.fintype _ _ (Classical.decPred _) inferInstance

/-- Root split pair carrier `{(y, F) | k(x, y) > 0, F ∈ ℱ^{x, y → z}, x ∈ roots(F)}`. -/
abbrev SplitRootPair [Fintype K] (k : K → K → ℝ) (x z : K) : Type _ :=
  {p : {y : K // (supportDigraph k).Adj x y} × Finset (JumpArc k) //
    IsTwoTreeSplitAt k x p.1.1 z p.2 ∧ (rateDigraph k).IsInForestRoot p.2 x}

/-- Definitional expansion of `SplitRootPair`. -/
theorem splitRootPair_def [Fintype K] (k : K → K → ℝ) (x z : K) :
    SplitRootPair k x z =
      {p : {y : K // (supportDigraph k).Adj x y} × Finset (JumpArc k) //
        IsTwoTreeSplitAt k x p.1.1 z p.2 ∧ (rateDigraph k).IsInForestRoot p.2 x} := by rfl

/-- Finite-type instance on `SplitRootPair k x z`. -/
noncomputable instance instFintypeSplitRootPair [Fintype K] (k : K → K → ℝ) (x z : K) :
    Fintype (SplitRootPair k x z) := by
  let _ : Fintype {y : K // (supportDigraph k).Adj x y} :=
    @Subtype.fintype K (fun y ↦ (supportDigraph k).Adj x y) (Classical.decPred _) inferInstance
  exact @Subtype.fintype _ _ (Classical.decPred _) inferInstance

private lemma swap_twoTree_core [Fintype K] [DecidableEq K] {k : K → K → ℝ} {x w z : K}
    (hxz : x ≠ z) (hxw : (supportDigraph k).Adj x w) {F : Finset (JumpArc k)}
    (h2F : IsTwoTreeForest k F) (hz_root : (rateDigraph k).IsInForestRoot F z)
    (hnroot : ¬ (rateDigraph k).IsInForestRoot F x)
    (hnwx₀ : ¬ (rateDigraph k).ReachesIn (F.erase (outArcOfForest h2F.isInForest hnroot)) w x) :
    let e_out := outArcOfForest h2F.isInForest hnroot
    let F₀ := F.erase e_out
    let F' := insert (⟨(x, w), hxw⟩ : JumpArc k) F₀
    IsTwoTreeForest k F' ∧ (rateDigraph k).IsInForestRoot F' z ∧
      ¬ (rateDigraph k).IsInForestRoot F' x ∧
      ∀ v : K, (rateDigraph k).ReachesIn F' v z ↔
        (rateDigraph k).ReachesIn F₀ v z ∨
          ((rateDigraph k).ReachesIn F₀ v x ∧ (rateDigraph k).ReachesIn F₀ w z) := by
  have hF := h2F.isInForest
  set e_out := outArcOfForest hF hnroot; set F₀ := F.erase e_out
  set e_in : JumpArc k := ⟨(x, w), hxw⟩
  have he_mem : e_out ∈ F := outArcOfForest_mem hF hnroot
  have he_src : (rateDigraph k).src e_out = x := outArcOfForest_src hF hnroot
  have hF₀ : (rateDigraph k).IsInForest F₀ := isInForest_mono (Finset.erase_subset e_out F) hF
  have hx₀ : (rateDigraph k).IsInForestRoot F₀ x := he_src ▸ isInForestRoot_erase_self hF he_mem
  have hz₀ : (rateDigraph k).IsInForestRoot F₀ z := ((rateDigraph k).isInForestRoot_def F₀ z).mpr
    fun e he ↦ isInForestRoot_ne hz_root (Finset.mem_of_mem_erase he)
  have hF' := isInForest_insert_of_root hF₀ hx₀ (rateDigraph_src k e_in) (rateDigraph_tgt k e_in)
    hnwx₀
  have hroots' : (rateDigraph k).inForestRoots (insert e_in F₀) =
      (rateDigraph k).inForestRoots F := by
    rw [inForestRoots_insert_of_src F₀ (rateDigraph_src k e_in),
      inForestRoots_erase_of_mem hF he_mem, he_src,
      Finset.erase_insert (((rateDigraph k).mem_inForestRoots F x).not.mpr hnroot)]
  exact ⟨⟨hF', hroots' ▸ h2F.card_inForestRoots⟩,
    (isInForestRoot_insert_iff F₀ e_in z).mpr ⟨rateDigraph_src k e_in ▸ hxz, hz₀⟩,
    fun hx_new ↦
      isInForestRoot_ne hx_new (Finset.mem_insert_self e_in F₀) (rateDigraph_src k e_in),
    reachesIn_insert_root_iff hF₀ hx₀ (rateDigraph_src k e_in) (rateDigraph_tgt k e_in)
      hnwx₀ hz₀ hxz.symm⟩

private lemma swap_split_left_to_right [Fintype K] [DecidableEq K] {k : K → K → ℝ} {x y z : K}
    (hxz : x ≠ z) (hxy : (supportDigraph k).Adj x y) {F : Finset (JumpArc k)}
    (hsplit : IsTwoTreeSplitAt k x y z F) (hnroot : ¬ (rateDigraph k).IsInForestRoot F x) :
    let e_out := outArcOfForest hsplit.1.isInForest hnroot
    IsTwoTreeSplitAt k ((rateDigraph k).tgt e_out) x z
      (insert (⟨(x, y), hxy⟩ : JumpArc k) (F.erase e_out)) := by
  obtain ⟨h2F, hz_root, hyz, hnxz⟩ := hsplit; have hF := h2F.isInForest
  set e_out := outArcOfForest hF hnroot; set y' := (rateDigraph k).tgt e_out
  set F₀ := F.erase e_out
  have he_mem := outArcOfForest_mem hF hnroot; have he_src := outArcOfForest_src hF hnroot
  have hF₀ : (rateDigraph k).IsInForest F₀ := isInForest_mono (Finset.erase_subset e_out F) hF
  have hx₀ : (rateDigraph k).IsInForestRoot F₀ x := he_src ▸ isInForestRoot_erase_self hF he_mem
  have hz₀ : (rateDigraph k).IsInForestRoot F₀ z := ((rateDigraph k).isInForestRoot_def F₀ z).mpr
    fun e he ↦ isInForestRoot_ne hz_root (Finset.mem_of_mem_erase he)
  have hy'x₀ : ¬ (rateDigraph k).ReachesIn F₀ y' x := fun h ↦
    not_reachesIn_src_of_mem_isInForest hF he_mem
      (he_src.symm ▸ reachesIn_mono (Finset.erase_subset e_out F) h)
  have hny'z₀ : ¬ (rateDigraph k).ReachesIn F₀ y' z := fun h ↦
    hnxz ((he_src ▸ DirectedMultigraph.ReachesIn.single he_mem).trans
      (reachesIn_mono (Finset.erase_subset e_out F) h))
  have hyz₀ : (rateDigraph k).ReachesIn F₀ y z := by
    have hiff := reachesIn_insert_root_iff hF₀ hx₀ he_src rfl hy'x₀ hz₀ hxz.symm y
    rw [Finset.insert_erase he_mem] at hiff
    exact (hiff.mp hyz).resolve_right fun ⟨_, h⟩ ↦ hny'z₀ h
  have hnyx₀ : ¬ (rateDigraph k).ReachesIn F₀ y x := fun hyx₀ ↦
    hxz.symm (unique_root_of_outdeg_le_one (isInForest_outdeg hF₀) hz₀ hyz₀ hx₀ hyx₀)
  obtain ⟨h2F', hz', _, hreach'⟩ := swap_twoTree_core hxz hxy h2F hz_root hnroot hnyx₀
  exact ⟨h2F', hz', (hreach' x).mpr (Or.inr ⟨DirectedMultigraph.ReachesIn.refl _ _ x, hyz₀⟩),
    fun h ↦ ((hreach' y').mp h).elim hny'z₀ fun hp ↦ hy'x₀ hp.1⟩

private lemma swap_split_right_to_left [Fintype K] [DecidableEq K] {k : K → K → ℝ} {x y' z : K}
    (hxz : x ≠ z) (hxy' : (supportDigraph k).Adj x y') {F' : Finset (JumpArc k)}
    (hsplit : IsTwoTreeSplitAt k y' x z F') :
    let hnroot := not_isInForestRoot_of_isTwoTreeSplitAt_right hxz hsplit
    let e_out := outArcOfForest hsplit.1.isInForest hnroot
    let F := insert (⟨(x, y'), hxy'⟩ : JumpArc k) (F'.erase e_out)
    IsTwoTreeSplitAt k x ((rateDigraph k).tgt e_out) z F ∧
      ¬ (rateDigraph k).IsInForestRoot F x := by
  have hnroot := not_isInForestRoot_of_isTwoTreeSplitAt_right hxz hsplit
  obtain ⟨h2F', hz_root', hxz', hny'z'⟩ := hsplit; have hF' := h2F'.isInForest
  set e_out := outArcOfForest hF' hnroot; set y := (rateDigraph k).tgt e_out
  set F₀ := F'.erase e_out
  have he_mem := outArcOfForest_mem hF' hnroot; have he_src := outArcOfForest_src hF' hnroot
  have hF₀ : (rateDigraph k).IsInForest F₀ := isInForest_mono (Finset.erase_subset e_out F') hF'
  have hx₀ : (rateDigraph k).IsInForestRoot F₀ x := he_src ▸ isInForestRoot_erase_self hF' he_mem
  have hz₀ : (rateDigraph k).IsInForestRoot F₀ z := ((rateDigraph k).isInForestRoot_def F₀ z).mpr
    fun e he ↦ isInForestRoot_ne hz_root' (Finset.mem_of_mem_erase he)
  have hnyx₀ : ¬ (rateDigraph k).ReachesIn F₀ y x := fun h ↦
    not_reachesIn_src_of_mem_isInForest hF' he_mem
      (he_src.symm ▸ reachesIn_mono (Finset.erase_subset e_out F') h)
  have hyz₀ : (rateDigraph k).ReachesIn F₀ y z := by
    have hiff := reachesIn_insert_root_iff hF₀ hx₀ he_src rfl hnyx₀ hz₀ hxz.symm x
    rw [Finset.insert_erase he_mem] at hiff
    exact ((hiff.mp hxz').resolve_left fun h ↦ hxz (reachesIn_eq_of_root hx₀ h)).2
  have hny'z₀ : ¬ (rateDigraph k).ReachesIn F₀ y' z :=
    fun h ↦ hny'z' (reachesIn_mono (Finset.erase_subset e_out F') h)
  have hny'x₀ : ¬ (rateDigraph k).ReachesIn F₀ y' x := fun hy'x₀ ↦
    hny'z' ((reachesIn_mono (Finset.erase_subset e_out F') hy'x₀).trans hxz')
  obtain ⟨h2F, hz, hnroot_new, hreach⟩ := swap_twoTree_core hxz hxy' h2F' hz_root' hnroot hny'x₀
  refine ⟨⟨h2F, hz, (hreach y).mpr (Or.inl hyz₀), fun h ↦ ?_⟩, hnroot_new⟩
  exact ((hreach x).mp h).elim (fun h1 ↦ hxz (reachesIn_eq_of_root hx₀ h1)) fun hp ↦ hny'z₀ hp.2

private lemma swap_outArc_roundtrip [DecidableEq K] {k : K → K → ℝ} {x y : K}
    (hxy : (supportDigraph k).Adj x y) {F : Finset (JumpArc k)}
    (hF : (rateDigraph k).IsInForest F) (hnroot : ¬ (rateDigraph k).IsInForestRoot F x)
    (hF' : (rateDigraph k).IsInForest
      (insert (⟨(x, y), hxy⟩ : JumpArc k) (F.erase (outArcOfForest hF hnroot))))
    (hnroot' : ¬ (rateDigraph k).IsInForestRoot
      (insert (⟨(x, y), hxy⟩ : JumpArc k) (F.erase (outArcOfForest hF hnroot))) x) :
    let e_out := outArcOfForest hF hnroot
    let F' := insert (⟨(x, y), hxy⟩ : JumpArc k) (F.erase e_out)
    let e_out' := outArcOfForest hF' hnroot'
    (rateDigraph k).tgt e_out' = y ∧
      insert (⟨(x, (rateDigraph k).tgt e_out), adj_outArcOfForest_tgt hF hnroot⟩ : JumpArc k)
        (F'.erase e_out') = F := by
  set e_out := outArcOfForest hF hnroot; set e_in : JumpArc k := ⟨(x, y), hxy⟩
  have he_eq : outArcOfForest hF' hnroot' = e_in :=
    (outArcOfForest_unique hF' hnroot' (Finset.mem_insert_self e_in _)
      (rateDigraph_src k e_in)).symm
  have hnot_mem : e_in ∉ F.erase e_out := fun h ↦
    isInForestRoot_ne (isInForestRoot_erase_self hF (outArcOfForest_mem hF hnroot)) h
      ((rateDigraph_src k e_in).trans (outArcOfForest_src hF hnroot).symm)
  have hins_arc : (⟨(x, (rateDigraph k).tgt e_out), adj_outArcOfForest_tgt hF hnroot⟩ : JumpArc k) =
      e_out := Subtype.ext (Prod.ext
    ((rateDigraph_src k e_out).symm.trans (outArcOfForest_src hF hnroot)).symm
    (rateDigraph_tgt k e_out))
  refine ⟨by rw [he_eq, rateDigraph_tgt], ?_⟩
  rw [he_eq, Finset.erase_insert hnot_mem, hins_arc,
    Finset.insert_erase (outArcOfForest_mem hF hnroot)]

/-- Edge-swap bijection between non-root pairs `(y, F)` with `F ∈ ℱ^{x, y → z}` (`x` not a root)
and pairs `(y', F')` with `F' ∈ ℱ^{y', x → z}` for `x ≠ z`. -/
noncomputable def splitNonRootEquiv [Fintype K] (k : K → K → ℝ) {x z : K} (hxz : x ≠ z) :
    SplitNonRootLeft k x z ≃ SplitNonRootRight k x z := by
  let _ : DecidableEq K := Classical.decEq K
  refine
    { toFun := fun p ↦
        let e_out := outArcOfForest p.2.1.1.isInForest p.2.2
        ⟨(⟨(rateDigraph k).tgt e_out, adj_outArcOfForest_tgt p.2.1.1.isInForest p.2.2⟩,
          insert (⟨(x, p.1.1.1), p.1.1.2⟩ : JumpArc k) (p.1.2.erase e_out)),
          swap_split_left_to_right hxz p.1.1.2 p.2.1 p.2.2⟩
      invFun := fun q ↦
        let hnroot := not_isInForestRoot_of_isTwoTreeSplitAt_right hxz q.2
        let e_out := outArcOfForest q.2.1.isInForest hnroot
        ⟨(⟨(rateDigraph k).tgt e_out, adj_outArcOfForest_tgt q.2.1.isInForest hnroot⟩,
          insert (⟨(x, q.1.1.1), q.1.1.2⟩ : JumpArc k) (q.1.2.erase e_out)),
          swap_split_right_to_left hxz q.1.1.2 q.2⟩
      left_inv := fun p ↦ ?_
      right_inv := fun q ↦ ?_ }
  · have hq := swap_split_left_to_right hxz p.1.1.2 p.2.1 p.2.2
    obtain ⟨htgt, hset⟩ := swap_outArc_roundtrip p.1.1.2 p.2.1.1.isInForest p.2.2
      hq.1.isInForest (not_isInForestRoot_of_isTwoTreeSplitAt_right hxz hq)
    exact Subtype.ext (Prod.ext (Subtype.ext htgt) hset)
  · have hnroot := not_isInForestRoot_of_isTwoTreeSplitAt_right hxz q.2
    have hp := swap_split_right_to_left hxz q.1.1.2 q.2
    obtain ⟨htgt, hset⟩ := swap_outArc_roundtrip q.1.1.2 q.2.1.isInForest hnroot
      hp.1.1.isInForest hp.2
    exact Subtype.ext (Prod.ext (Subtype.ext htgt) hset)

/-- Multiplicative weight preservation `k(x, y) w(F) = k(x, y') w(F')` across
`splitNonRootEquiv`. -/
theorem rate_mul_forestArcWeight_splitNonRootEquiv [Fintype K] (k : K → K → ℝ) {x z : K}
    (hxz : x ≠ z) (p : SplitNonRootLeft k x z) :
    k x p.1.1.1 * forestArcWeight k p.1.2 =
      k x (splitNonRootEquiv k hxz p).1.1.1 *
        forestArcWeight k (splitNonRootEquiv k hxz p).1.2 := by
  let _ : DecidableEq K := Classical.decEq K
  set hF := p.2.1.1.isInForest; set e_out := outArcOfForest hF p.2.2
  set e_in : JumpArc k := ⟨(x, p.1.1.1), p.1.1.2⟩
  have he_mem : e_out ∈ p.1.2 := outArcOfForest_mem hF p.2.2
  have hnot_mem : e_in ∉ p.1.2.erase e_out := fun h ↦
    isInForestRoot_ne (isInForestRoot_erase_self hF he_mem) h
      ((rateDigraph_src k e_in).trans (outArcOfForest_src hF p.2.2).symm)
  have hF_prod : forestArcWeight k p.1.2 =
      k x ((rateDigraph k).tgt e_out) * ∏ e ∈ p.1.2.erase e_out, arcWeight k e := by
    rw [forestArcWeight_apply, ← Finset.mul_prod_erase p.1.2 (arcWeight k) he_mem,
      arcWeight_apply, ← rateDigraph_src k, outArcOfForest_src hF p.2.2, rateDigraph_tgt]
  have hF'_eq : (splitNonRootEquiv k hxz p).1.2 = insert e_in (p.1.2.erase e_out) := rfl
  have hy'_eq : (splitNonRootEquiv k hxz p).1.1.1 = (rateDigraph k).tgt e_out := rfl
  rw [hF_prod, hy'_eq, hF'_eq, forestArcWeight_apply, Finset.prod_insert hnot_mem, arcWeight_apply]
  ring

private lemma glue_root_to_tree [Fintype K] [DecidableEq K] {k : K → K → ℝ} {x y z : K}
    (hxz : x ≠ z) (hxy : (supportDigraph k).Adj x y) {F : Finset (JumpArc k)}
    (hsplit : IsTwoTreeSplitAt k x y z F) (hx_root : (rateDigraph k).IsInForestRoot F x) :
    (rateDigraph k).IsInArborescence z (insert (⟨(x, y), hxy⟩ : JumpArc k) F) := by
  obtain ⟨h2F, hz_root, hyz, _⟩ := hsplit; have hF := h2F.isInForest
  set e_in : JumpArc k := ⟨(x, y), hxy⟩
  have hnyx : ¬ (rateDigraph k).ReachesIn F y x :=
    fun hyx ↦ hxz.symm (unique_root_of_outdeg_le_one (isInForest_outdeg hF) hz_root hyz hx_root hyx)
  have hT_for := isInForest_insert_of_root hF hx_root (rateDigraph_src k e_in)
    (rateDigraph_tgt k e_in) hnyx
  have hroots_F : (rateDigraph k).inForestRoots F = {x, z} := by
    symm; refine Finset.eq_of_subset_of_card_le (fun u hu ↦ ?_)
      (by rw [h2F.card_inForestRoots, Finset.card_pair hxz])
    rcases Finset.mem_insert.mp hu with hux | huz
    · exact hux ▸ ((rateDigraph k).mem_inForestRoots F x).mpr hx_root
    · exact Finset.mem_singleton.mp huz ▸ ((rateDigraph k).mem_inForestRoots F z).mpr hz_root
  rw [DirectedMultigraph.isInArborescence_iff_isInForest_and_inForestRoots_eq_singleton]
  exact ⟨hT_for, by rw [inForestRoots_insert_of_src F (rateDigraph_src k e_in), hroots_F,
    Finset.erase_insert (Finset.notMem_singleton.mpr hxz)]⟩

private lemma unglue_tree_to_root [Fintype K] [DecidableEq K] {k : K → K → ℝ} {x z : K}
    (hxz : x ≠ z) (T : RootedSpanningTree k z) :
    IsTwoTreeSplitAt k x (outNeighborOfTree T hxz) z (T.1.erase (outArcOfTree T hxz)) ∧
      (rateDigraph k).IsInForestRoot (T.1.erase (outArcOfTree T hxz)) x := by
  obtain ⟨hT_for, hT_roots⟩ :=
    ((rateDigraph k).isInArborescence_iff_isInForest_and_inForestRoots_eq_singleton z T.1).mp T.2
  obtain ⟨hT_root_z, _, hT_reach⟩ :=
    (DirectedMultigraph.isInArborescence_def (rateDigraph k) z T.1).mp T.2
  set e_out := outArcOfTree T hxz; set y := outNeighborOfTree T hxz; set F := T.1.erase e_out
  have he_mem : e_out ∈ T.1 := outArcOfTree_mem T hxz
  have he_src : (rateDigraph k).src e_out = x := by rw [rateDigraph_src, outArcOfTree_src]
  have he_tgt : (rateDigraph k).tgt e_out = y := by rw [rateDigraph_tgt, outArcOfTree_tgt]
  have hF : (rateDigraph k).IsInForest F := isInForest_mono (Finset.erase_subset e_out T.1) hT_for
  have hx_root : (rateDigraph k).IsInForestRoot F x :=
    he_src ▸ isInForestRoot_erase_self hT_for he_mem
  have hroots_F : (rateDigraph k).inForestRoots F = {x, z} := by
    rw [inForestRoots_erase_of_mem hT_for he_mem, he_src, hT_roots]
  have hz_root : (rateDigraph k).IsInForestRoot F z :=
    ((rateDigraph k).isInForestRoot_def F z).mpr
      fun e he ↦ hT_root_z e (Finset.mem_of_mem_erase he)
  have hnyx : ¬ (rateDigraph k).ReachesIn F y x := fun h ↦
    not_reachesIn_src_of_mem_isInForest hT_for he_mem
      (he_src.symm ▸ he_tgt.symm ▸ reachesIn_mono (Finset.erase_subset e_out T.1) h)
  have hyz : (rateDigraph k).ReachesIn F y z := by
    have hiff := reachesIn_insert_root_iff hF hx_root he_src he_tgt hnyx hz_root hxz.symm y
    rw [Finset.insert_erase he_mem] at hiff
    exact (hiff.mp (hT_reach y)).resolve_right fun ⟨hyx, _⟩ ↦ hnyx hyx
  exact ⟨⟨⟨hF, by rw [hroots_F, Finset.card_pair hxz]⟩, hz_root, hyz,
    fun h ↦ hxz (reachesIn_eq_of_root hx_root h)⟩, hx_root⟩

/-- Root tree-gluing bijection: for `x ≠ z`, inserting arc `(x, y)` into `F ∈ ℱ^{x, y → z}` when
`x` is a root of `F` gives a bijection onto `RootedSpanningTree k z`. -/
noncomputable def splitRootEquiv [Fintype K] (k : K → K → ℝ) {x z : K} (hxz : x ≠ z) :
    SplitRootPair k x z ≃ RootedSpanningTree k z := by
  let _ : DecidableEq K := Classical.decEq K
  refine
    { toFun := fun p ↦ ⟨insert (⟨(x, p.1.1.1), p.1.1.2⟩ : JumpArc k) p.1.2,
        glue_root_to_tree hxz p.1.1.2 p.2.1 p.2.2⟩
      invFun := fun T ↦ ⟨(⟨outNeighborOfTree T hxz, adj_outNeighborOfTree T hxz⟩,
        T.1.erase (outArcOfTree T hxz)), unglue_tree_to_root hxz T⟩
      left_inv := fun p ↦ ?_
      right_inv := fun T ↦ ?_ }
  · set e_in : JumpArc k := ⟨(x, p.1.1.1), p.1.1.2⟩
    set T : RootedSpanningTree k z :=
      ⟨insert e_in p.1.2, glue_root_to_tree hxz p.1.1.2 p.2.1 p.2.2⟩
    have he_eq : outArcOfTree T hxz = e_in :=
      (outArcOfTree_unique (T := T) (hxy := hxz) (Finset.mem_insert_self e_in p.1.2)
        (rateDigraph_src k e_in)).symm
    have hnot_mem : e_in ∉ p.1.2 := fun h ↦ isInForestRoot_ne p.2.2 h (rateDigraph_src k e_in)
    have hy_eq : outNeighborOfTree T hxz = p.1.1.1 := by rw [outNeighborOfTree_def, he_eq]
    have her_eq : T.1.erase (outArcOfTree T hxz) = p.1.2 := by
      rw [he_eq]; exact Finset.erase_insert hnot_mem
    exact Subtype.ext (Prod.ext (Subtype.ext hy_eq) her_eq)
  · apply Subtype.ext; dsimp only
    have he_eq : (⟨(x, outNeighborOfTree T hxz), adj_outNeighborOfTree T hxz⟩ : JumpArc k) =
        outArcOfTree T hxz := Subtype.ext (outArcOfTree_val T hxz).symm
    rw [he_eq]; exact Finset.insert_erase (outArcOfTree_mem T hxz)

/-- Multiplicative weight identity `k(x, y) w(F) = w(T_z)` across `splitRootEquiv`. -/
theorem rate_mul_forestArcWeight_splitRootEquiv [Fintype K] (k : K → K → ℝ) {x z : K}
    (hxz : x ≠ z) (p : SplitRootPair k x z) :
    k x p.1.1.1 * forestArcWeight k p.1.2 =
      spanningTreeWeight k (splitRootEquiv k hxz p) := by
  let _ : DecidableEq K := Classical.decEq K
  set e_in : JumpArc k := ⟨(x, p.1.1.1), p.1.1.2⟩
  have hnot_mem : e_in ∉ p.1.2 := fun h ↦ isInForestRoot_ne p.2.2 h (rateDigraph_src k e_in)
  have hT_eq : (splitRootEquiv k hxz p).1 = insert e_in p.1.2 := rfl
  rw [spanningTreeWeight_apply, hT_eq, Finset.prod_insert hnot_mem, arcWeight_apply,
    forestArcWeight_apply]

private lemma sum_rate_mul_filter_twoTree [Fintype K] {k : K → K → ℝ}
    (hk : ∀ u v, u ≠ v → 0 ≤ k u v) (x : K)
    (P : K → Finset (JumpArc k) → Prop) (hP_diag : ∀ F, ¬ P x F)
    [inst : Fintype {p : {y : K // (supportDigraph k).Adj x y} × Finset (JumpArc k) //
      P p.1.1 p.2}] :
    ∑ y : K, k x y *
        (∑ F ∈ @Finset.filter _ (P y) (Classical.decPred _) Finset.univ, forestArcWeight k F) =
      ∑ p : {p : {y : K // (supportDigraph k).Adj x y} × Finset (JumpArc k) // P p.1.1 p.2},
        k x p.1.1.1 * forestArcWeight k p.1.2 := by
  classical
  let _ : Fintype {y : K // (supportDigraph k).Adj x y} := Subtype.fintype _
  let instSub : Fintype {p : {y : K // (supportDigraph k).Adj x y} × Finset (JumpArc k) //
      P p.1.1 p.2} := Subtype.fintype _
  have hinst : inst = instSub := Subsingleton.elim _ _; subst hinst; simp_rw [filter_classical_eq]
  rw [← Finset.sum_subtype (Finset.univ.filter
      (fun q : {y : K // (supportDigraph k).Adj x y} × Finset (JumpArc k) ↦ P q.1.1 q.2))
    (by simp) (fun q ↦ k x q.1.1 * forestArcWeight k q.2), Finset.sum_filter, Fintype.sum_prod_type]
  simp_rw [← Finset.sum_filter, ← Finset.mul_sum]
  rw [← Finset.sum_subtype (Finset.univ.filter (fun y : K ↦ (supportDigraph k).Adj x y))
    (by simp) (fun y ↦ k x y * ∑ F ∈ Finset.univ.filter (P y), forestArcWeight k F),
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  split_ifs with hadj
  · rfl
  · by_cases hxy : x = y
    · subst hxy
      rw [Finset.eq_empty_iff_forall_notMem.mpr
        (fun F hF ↦ hP_diag F (Finset.mem_filter.mp hF).2), Finset.sum_empty, mul_zero]
    · rw [supportDigraph_adj] at hadj
      rw [le_antisymm (not_lt.mp fun hpos ↦ hadj ⟨hxy, hpos⟩) (hk x y hxy), zero_mul]

private lemma sum_rate_mul_splitRootPair_eq_vertexTreeWeight [Fintype K] {k : K → K → ℝ}
    (hk : ∀ u v, u ≠ v → 0 ≤ k u v) {x z : K} (hxz : x ≠ z) :
    ∑ y : K, k x y * (∑ F ∈ @Finset.filter _
        (fun F ↦ IsTwoTreeSplitAt k x y z F ∧ (rateDigraph k).IsInForestRoot F x)
        (Classical.decPred _) Finset.univ, forestArcWeight k F) = vertexTreeWeight k z := by
  rw [sum_rate_mul_filter_twoTree hk x
    (fun y F ↦ IsTwoTreeSplitAt k x y z F ∧ (rateDigraph k).IsInForestRoot F x)
    (fun F h ↦ not_isTwoTreeSplitAt_same k x z F h.1),
    vertexTreeWeight_eq_sum_rootedSpanningTree, ← Equiv.sum_comp (splitRootEquiv k hxz)]
  exact Fintype.sum_congr _ _ (rate_mul_forestArcWeight_splitRootEquiv k hxz)

/-- Rate-weighted split-forest cancellation: for `x ≠ z`, non-root two-trees cancel via
`splitNonRootEquiv` while root two-trees glue via `splitRootEquiv` to `vertexTreeWeight k z`. -/
theorem sum_rate_mul_twoTreeSplitWeight_sub_of_ne [Fintype K] {k : K → K → ℝ}
    (hk : IsIrreducibleJumpRates k) {x z : K} (hxz : x ≠ z) :
    ∑ y : K, k x y * (twoTreeSplitWeight k x y z - twoTreeSplitWeight k y x z) =
      vertexTreeWeight k z := by
  classical
  have hk_off : ∀ u v, u ≠ v → 0 ≤ k u v := fun u v _ ↦ hk.nonneg u v
  let Pr y F := IsTwoTreeSplitAt k x y z F ∧ (rateDigraph k).IsInForestRoot F x
  let Pn y F := IsTwoTreeSplitAt k x y z F ∧ ¬ (rateDigraph k).IsInForestRoot F x
  have hpart : ∀ y : K, twoTreeSplitWeight k x y z =
      (∑ F ∈ Finset.univ.filter (Pr y), forestArcWeight k F) +
        (∑ F ∈ Finset.univ.filter (Pn y), forestArcWeight k F) := fun y ↦ by
    rw [twoTreeSplitWeight_apply, filter_classical_eq,
      ← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter (IsTwoTreeSplitAt k x y z))
        (fun F ↦ (rateDigraph k).IsInForestRoot F x)]
    congr 1 <;> refine Finset.sum_congr ?_ fun _ _ ↦ rfl <;> ext F <;> simp [Pr, Pn, and_assoc]
  have hnonroot_eq : ∑ y : K, k x y * (∑ F ∈ Finset.univ.filter (Pn y), forestArcWeight k F) =
      ∑ y : K, k x y * twoTreeSplitWeight k y x z := by
    have hL := sum_rate_mul_filter_twoTree hk_off x Pn
      (fun F h ↦ not_isTwoTreeSplitAt_same k x z F h.1)
    have hR := sum_rate_mul_filter_twoTree hk_off x
      (fun y F ↦ IsTwoTreeSplitAt k y x z F) (fun F ↦ not_isTwoTreeSplitAt_same k x z F)
    simp_rw [filter_classical_eq] at hL hR
    have hR' : ∑ y : K, k x y * twoTreeSplitWeight k y x z =
        ∑ q : SplitNonRootRight k x z, k x q.1.1.1 * forestArcWeight k q.1.2 := by
      simp_rw [twoTreeSplitWeight_apply, filter_classical_eq]; exact hR
    rw [hL, hR', ← Equiv.sum_comp (splitNonRootEquiv k hxz)]
    exact Fintype.sum_congr _ _ (rate_mul_forestArcWeight_splitNonRootEquiv k hxz)
  have hroot_eq : ∑ y : K, k x y * (∑ F ∈ Finset.univ.filter (Pr y), forestArcWeight k F) =
      vertexTreeWeight k z := by
    simpa [Pr, filter_classical_eq] using sum_rate_mul_splitRootPair_eq_vertexTreeWeight hk_off hxz
  simp_rw [mul_sub, Finset.sum_sub_distrib, hpart, mul_add, Finset.sum_add_distrib]
  linarith

/-- Separated two-tree verification identity `∑ y, k(x, y) (w(x, z) - w(y, z)) = w(z)` (`x ≠ z`). -/
theorem sum_rate_mul_twoTreeSeparatedWeight_sub_of_ne [Fintype K] {k : K → K → ℝ}
    (hk : IsIrreducibleJumpRates k) {x z : K} (hxz : x ≠ z) :
    ∑ y : K, k x y * (twoTreeSeparatedWeight k x z - twoTreeSeparatedWeight k y z) =
      vertexTreeWeight k z := by
  simp_rw [twoTreeSeparatedWeight_sub_eq_twoTreeSplitWeight_sub]
  exact sum_rate_mul_twoTreeSplitWeight_sub_of_ne hk hxz

/-- Rooted two-tree verification identity `∑ y, k(x, y) (w(y → z) - w(x → z)) = w(z)` (`x ≠ z`). -/
theorem sum_rate_mul_twoTreeRootedWeight_sub_of_ne [Fintype K] {k : K → K → ℝ}
    (hk : IsIrreducibleJumpRates k) {x z : K} (hxz : x ≠ z) :
    ∑ y : K, k x y * (twoTreeRootedWeight k y z - twoTreeRootedWeight k x z) =
      vertexTreeWeight k z := by
  simp_rw [twoTreeRootedWeight_sub_eq_twoTreeSplitWeight_sub]
  exact sum_rate_mul_twoTreeSplitWeight_sub_of_ne hk hxz

/-- Diagonal split-forest identity (`z = x`): adding `(x, y)` to `F ∈ ℱ^{y, x → x}` produces a
spanning tree rooted at some `r ≠ x`, yielding `∑_{r ≠ x} w(r)`. -/
theorem sum_rate_mul_twoTreeSplitWeight_self_eq_sum_erase [Fintype K] [DecidableEq K]
    {k : K → K → ℝ} (hk : IsIrreducibleJumpRates k) (x : K) :
    ∑ y : K, k x y * twoTreeSplitWeight k y x x =
      ∑ r ∈ Finset.univ.erase x, vertexTreeWeight k r := by
  classical
  have hk_off : ∀ u v, u ≠ v → 0 ≤ k u v := fun u v _ ↦ hk.nonneg u v
  let Pr r y F := IsTwoTreeSplitAt k x y r F ∧ (rateDigraph k).IsInForestRoot F x
  have hpart_y : ∀ y : K, twoTreeSplitWeight k y x x = ∑ r ∈ Finset.univ.erase x,
      ∑ F ∈ @Finset.filter _ (Pr r y) (Classical.decPred _) Finset.univ, forestArcWeight k F := by
    intro y; simp_rw [twoTreeSplitWeight_apply, filter_classical_eq]; rw [← Finset.sum_biUnion]
    · refine Finset.sum_congr ?_ fun _ _ ↦ rfl; ext F
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_erase, isTwoTreeSplitAt_self_right_iff, Pr]; tauto
    · intro r₁ _ r₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro F hF₁ hF₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pr] at hF₁ hF₂
      exact hne (unique_root_of_outdeg_le_one (isInForest_outdeg hF₁.1.1.isInForest)
        hF₁.1.2.1 hF₁.1.2.2.1 hF₂.1.2.1 hF₂.1.2.2.1)
  have hmul : ∀ y : K, k x y * twoTreeSplitWeight k y x x = ∑ r ∈ Finset.univ.erase x, k x y *
      ∑ F ∈ @Finset.filter _ (Pr r y) (Classical.decPred _) Finset.univ, forestArcWeight k F :=
    fun y ↦ by rw [hpart_y y, Finset.mul_sum]
  simp_rw [hmul]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun r hr ↦
    sum_rate_mul_splitRootPair_eq_vertexTreeWeight hk_off (Finset.ne_of_mem_erase hr).symm

/-- `DecidableEq`-free diagonal split-forest identity: `∑ y, k(x, y) w(ℱ^{y, x → x}) = W - w(x)`. -/
theorem sum_rate_mul_twoTreeSplitWeight_self [Fintype K] {k : K → K → ℝ}
    (hk : IsIrreducibleJumpRates k) (x : K) :
    ∑ y : K, k x y * twoTreeSplitWeight k y x x =
      totalTreeWeight k - vertexTreeWeight k x := by
  classical
  rw [sum_rate_mul_twoTreeSplitWeight_self_eq_sum_erase hk x, totalTreeWeight_def,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ x), add_sub_cancel_left]

/-- Diagonal rooted two-tree identity `∑ y, k(x, y) (w(y → x) - w(x → x)) = w(x) - W`. -/
theorem sum_rate_mul_twoTreeRootedWeight_sub_self [Fintype K] {k : K → K → ℝ}
    (hk : IsIrreducibleJumpRates k) (x : K) :
    ∑ y : K, k x y * (twoTreeRootedWeight k y x - twoTreeRootedWeight k x x) =
      vertexTreeWeight k x - totalTreeWeight k := by
  simp_rw [twoTreeRootedWeight_sub_eq_twoTreeSplitWeight_sub, twoTreeSplitWeight_self_left,
    zero_sub, mul_neg, Finset.sum_neg_distrib, sum_rate_mul_twoTreeSplitWeight_self hk x]
  ring

end CombinatorialBijections

/-! ### 3. Graphical representation of the quasipotential and stationary centering -/

section GraphicalQuasipotential

variable {K : Type*}

/-- Graphical candidate `V(x) = ∑_y (w(x → y) / W) f(y)` for the centered Poisson solution. -/
noncomputable def graphicalQuasipotential [Fintype K] (k : K → K → ℝ) (f : K → ℝ) (x : K) : ℝ :=
  ∑ y : K, (twoTreeRootedWeight k x y / totalTreeWeight k) * f y
/-- Unapplied definitional expansion of `graphicalQuasipotential`. -/
theorem graphicalQuasipotential_def [Fintype K] (k : K → K → ℝ) (f : K → ℝ) :
    graphicalQuasipotential k f =
      fun x : K ↦ ∑ y : K, (twoTreeRootedWeight k x y / totalTreeWeight k) * f y := by rfl
/-- Pointwise evaluation of `graphicalQuasipotential`. -/
@[simp, grind =] theorem graphicalQuasipotential_apply [Fintype K] (k : K → K → ℝ) (f : K → ℝ)
    (x : K) :
    graphicalQuasipotential k f x =
      ∑ y : K, (twoTreeRootedWeight k x y / totalTreeWeight k) * f y := by rfl
/-- `graphicalQuasipotential k` maps `0` to `0`. -/
@[simp] theorem graphicalQuasipotential_zero [Fintype K] (k : K → K → ℝ) :
    graphicalQuasipotential k 0 = 0 := by ext; simp
/-- Additivity of `graphicalQuasipotential k` in the source observable `f`. -/
theorem graphicalQuasipotential_add [Fintype K] (k : K → K → ℝ) (f g : K → ℝ) :
    graphicalQuasipotential k (f + g) =
      graphicalQuasipotential k f + graphicalQuasipotential k g := by
  ext; simp only [graphicalQuasipotential_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]
/-- Scalar homogeneity of `graphicalQuasipotential k` in the source observable `f`. -/
theorem graphicalQuasipotential_smul [Fintype K] (k : K → K → ℝ) (c : ℝ) (f : K → ℝ) :
    graphicalQuasipotential k (c • f) = c • graphicalQuasipotential k f := by
  ext; simp only [graphicalQuasipotential_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Action of `graphicalQuasipotential k` on a constant observable `fun _ ↦ c`. -/
theorem graphicalQuasipotential_const [Fintype K] (k : K → K → ℝ) (c : ℝ) (x : K) :
    graphicalQuasipotential k (fun _ ↦ c) x =
      (totalTwoTreeWeight k / totalTreeWeight k) * c := by
  rw [graphicalQuasipotential_apply, ← Finset.sum_mul, ← Finset.sum_div, sum_twoTreeRootedWeight]

/-- Direct graphical verification of `(L V)(x) = ⟨f⟩^s - f(x)` for any observable `f : K → ℝ`. -/
theorem applyGenerator_graphicalQuasipotential [Fintype K] [Nonempty K] {k : K → K → ℝ}
    (hk : IsIrreducibleJumpRates k) (f : K → ℝ) (x : K) :
    applyGenerator k (graphicalQuasipotential k f) x = stationaryMean k f - f x := by
  classical
  have hW_ne : totalTreeWeight k ≠ 0 := totalTreeWeight_ne_zero hk
  have hexpand : applyGenerator k (graphicalQuasipotential k f) x =
      ∑ z : K, (∑ y : K, k x y * (twoTreeRootedWeight k y z - twoTreeRootedWeight k x z)) *
        (f z / totalTreeWeight k) := by
    rw [applyGenerator_apply]
    simp_rw [graphicalQuasipotential_apply, ← Finset.sum_sub_distrib, Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hexpand, ← Finset.add_sum_erase _ _ (Finset.mem_univ x),
    sum_rate_mul_twoTreeRootedWeight_sub_self hk x]
  have herase : ∑ z ∈ Finset.univ.erase x,
      (∑ y : K, k x y * (twoTreeRootedWeight k y z - twoTreeRootedWeight k x z)) *
        (f z / totalTreeWeight k) =
      ∑ z ∈ Finset.univ.erase x, vertexTreeWeight k z * (f z / totalTreeWeight k) :=
    Finset.sum_congr rfl fun z hz ↦ by
      rw [sum_rate_mul_twoTreeRootedWeight_sub_of_ne hk (Finset.ne_of_mem_erase hz).symm]
  rw [herase]
  have hsplit : (vertexTreeWeight k x - totalTreeWeight k) * (f x / totalTreeWeight k) +
      ∑ z ∈ Finset.univ.erase x, vertexTreeWeight k z * (f z / totalTreeWeight k) =
      (∑ z : K, vertexTreeWeight k z * (f z / totalTreeWeight k)) -
        totalTreeWeight k * (f x / totalTreeWeight k) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)]; ring
  rw [hsplit, mul_div_cancel₀ _ hW_ne, stationaryMean_apply]
  congr 1; refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [stationaryDist_eq_vertexTreeWeight_div hk z]; ring

/-- Pointwise centered Poisson equation `(L V)(x) + f(x) = 0` when `IsCentered k f`. -/
theorem applyGenerator_graphicalQuasipotential_add_eq_zero [Fintype K] [Nonempty K]
    {k : K → K → ℝ} (hk : IsIrreducibleJumpRates k) {f : K → ℝ} (hf : IsCentered k f) (x : K) :
    applyGenerator k (graphicalQuasipotential k f) x + f x = 0 := by
  rw [applyGenerator_graphicalQuasipotential hk f x, hf.stationaryMean_eq_zero, zero_sub,
    neg_add_cancel]

/-- Function-level centered Poisson equation `L (graphicalQuasipotential k f) + f = 0`. -/
theorem applyGenerator_graphicalQuasipotential_fun_add_eq_zero [Fintype K] [Nonempty K]
    {k : K → K → ℝ} (hk : IsIrreducibleJumpRates k) {f : K → ℝ} (hf : IsCentered k f) :
    applyGenerator k (graphicalQuasipotential k f) + f = 0 :=
  funext (applyGenerator_graphicalQuasipotential_add_eq_zero hk hf)

private lemma coeff_finset_sum {ι : Type*} (s : Finset ι) (p : ι → Polynomial ℝ) (m : ℕ) :
    (∑ i ∈ s, p i).coeff m = ∑ i ∈ s, (p i).coeff m := by
  simp
private lemma coeff_sum_range_X_pow_mul_C {N m : ℕ} (hm : m < N) (a : ℕ → ℝ) :
    (∑ b ∈ Finset.range N, (Polynomial.X : Polynomial ℝ) ^ b * Polynomial.C (a b)).coeff m =
      a m := by
  rw [coeff_finset_sum, Finset.sum_eq_single m]
  · simp [mul_comm (Polynomial.X ^ m), Polynomial.C_mul_X_pow_eq_monomial]
  · intro b _ hbm
    rw [mul_comm (Polynomial.X ^ b), Polynomial.C_mul_X_pow_eq_monomial,
      Polynomial.coeff_monomial]
    simp [hbm]
  · exact fun hnot ↦ absurd (Finset.mem_range.mpr hm) hnot

/-- Stationary invariance of two-tree rooted weights: `∑ x, w(x) w(x → y) = w(y) W_2`. -/
theorem sum_vertexTreeWeight_mul_twoTreeRootedWeight [Fintype K]
    {k : K → K → ℝ} (hk : IsIrreducibleJumpRates k) (y : K) :
    ∑ x : K, vertexTreeWeight k x * twoTreeRootedWeight k x y =
      vertexTreeWeight k y * totalTwoTreeWeight k := by
  rcases lt_or_ge (Fintype.card K) 2 with hK | hK
  · simp_rw [twoTreeRootedWeight_eq_zero_of_card_lt_two hK, mul_zero, Finset.sum_const_zero,
      totalTwoTreeWeight_eq_zero_of_card_lt_two hK, mul_zero]
  · classical
    simp_rw [twoTreeRootedWeight_eq_rootedInForestWeightSum_of_two_le hK,
      totalTwoTreeWeight_eq_inForestWeightSum_of_two_le hK]
    set G := rateDigraph k; set wt := arcWeight k
    set v := vertexTreeWeight k; set m := Fintype.card K - 2
    have hm : m < Fintype.card K + 1 := by omega
    have hvL : v ᵥ* G.outLaplacianMatrix wt = 0 := by
      rw [outLaplacianMatrix_rateDigraph hk, Matrix.vecMul_neg,
        vertexTreeWeight_vecMul_backwardGenerator hk, neg_zero]
    let wtP : JumpArc k → Polynomial ℝ := Polynomial.C ∘ wt
    let vP : K → Polynomial ℝ := Polynomial.C ∘ v
    let M : Matrix K K (Polynomial ℝ) :=
      1 + (Polynomial.X : Polynomial ℝ) • G.outLaplacianMatrix wtP
    have hvM : vP ᵥ* M = vP := by
      funext u
      have hLP : G.outLaplacianMatrix wtP = (G.outLaplacianMatrix wt).map Polynomial.C :=
        (G.outLaplacianMatrix_map wt Polynomial.C).symm
      have hzero : ∑ x : K, v x * G.outLaplacianMatrix wt x u = 0 := by
        simpa [Matrix.vecMul, dotProduct] using congr_fun hvL u
      simp only [M, vP, hLP, Matrix.vecMul, dotProduct, Matrix.add_apply, Matrix.one_apply,
        Matrix.smul_apply, Matrix.map_apply, Function.comp_apply, mul_add, Finset.sum_add_distrib,
        smul_eq_mul]
      have h1 : ∑ x : K, Polynomial.C (v x) * (if x = u then 1 else 0) = Polynomial.C (v u) := by
        simp
      have h2 : ∑ x : K, Polynomial.C (v x) *
            (Polynomial.X * Polynomial.C (G.outLaplacianMatrix wt x u)) =
          Polynomial.X * Polynomial.C (∑ x : K, v x * G.outLaplacianMatrix wt x u) := by
        rw [map_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by rw [map_mul]; ring
      rw [h1, h2, hzero, map_zero, mul_zero, add_zero]
    have hadj_id : (vP ᵥ* M.adjugate) y = M.det * Polynomial.C (v y) := by
      have hmul : vP ᵥ* M.adjugate = M.det • vP := by
        calc vP ᵥ* M.adjugate = (vP ᵥ* M) ᵥ* M.adjugate := by rw [hvM]
          _ = vP ᵥ* (M * M.adjugate) := Matrix.vecMul_vecMul vP M M.adjugate
          _ = vP ᵥ* (M.det • 1) := by rw [Matrix.mul_adjugate]
          _ = M.det • vP := by
            funext u; simp [Matrix.vecMul, dotProduct, Matrix.one_apply, mul_comm]
      simpa [vP] using congr_fun hmul y
    have hLHS : ((vP ᵥ* M.adjugate) y).coeff m =
        ∑ x : K, v x * G.rootedInForestWeightSum wt m x y := by
      simp only [M, vP, Matrix.vecMul, dotProduct, Function.comp_apply,
        G.adjugate_one_add_smul_outLaplacianMatrix_eq_sum_range wtP Polynomial.X]
      rw [coeff_finset_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hscale : Polynomial.C (v x) * (∑ b ∈ Finset.range (Fintype.card K + 1),
            (Polynomial.X : Polynomial ℝ) ^ b * G.rootedInForestWeightSum wtP b x y) =
          ∑ b ∈ Finset.range (Fintype.card K + 1), (Polynomial.X : Polynomial ℝ) ^ b *
            Polynomial.C (v x * G.rootedInForestWeightSum wt b x y) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_
        dsimp only [wtP]; rw [← G.rootedInForestWeightSum_map wt b x y Polynomial.C, map_mul]; ring
      rw [hscale, coeff_sum_range_X_pow_mul_C hm]
    have hRHS : (M.det * Polynomial.C (v y)).coeff m = v y * G.inForestWeightSum wt m := by
      simp only [M, G.det_one_add_smul_outLaplacianMatrix_eq_sum_range wtP Polynomial.X]
      have hscale : (∑ b ∈ Finset.range (Fintype.card K + 1),
            (Polynomial.X : Polynomial ℝ) ^ b * G.inForestWeightSum wtP b) * Polynomial.C (v y) =
          ∑ b ∈ Finset.range (Fintype.card K + 1), (Polynomial.X : Polynomial ℝ) ^ b *
            Polynomial.C (v y * G.inForestWeightSum wt b) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun b _ ↦ ?_
        dsimp only [wtP]; rw [← G.inForestWeightSum_map wt b Polynomial.C, map_mul]; ring
      rw [hscale, coeff_sum_range_X_pow_mul_C hm]
    rw [← hLHS, ← hRHS, hadj_id]

/-- Stationary mean formula `⟨graphicalQuasipotential k f⟩^s = (W_2 / W) ⟨f⟩^s`. -/
theorem stationaryMean_graphicalQuasipotential_eq [Fintype K] [Nonempty K] {k : K → K → ℝ}
    (hk : IsIrreducibleJumpRates k) (f : K → ℝ) :
    stationaryMean k (graphicalQuasipotential k f) =
      (totalTwoTreeWeight k / totalTreeWeight k) * stationaryMean k f := by
  simp_rw [stationaryMean_apply, graphicalQuasipotential_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hsum : ∑ y : K, ∑ x : K,
        (twoTreeRootedWeight k x y / totalTreeWeight k) * f y * stationaryDist k x =
      ∑ y : K, (f y / (totalTreeWeight k * totalTreeWeight k)) *
        (∑ x : K, vertexTreeWeight k x * twoTreeRootedWeight k x y) :=
    Finset.sum_congr rfl fun y _ ↦ by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [stationaryDist_eq_vertexTreeWeight_div hk x]; ring
  rw [hsum]; simp_rw [sum_vertexTreeWeight_mul_twoTreeRootedWeight hk]; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [stationaryDist_eq_vertexTreeWeight_div hk y]; ring

/-- Stationary centering `⟨graphicalQuasipotential k f⟩^s = 0` for centered observables `f`. -/
theorem stationaryMean_graphicalQuasipotential [Fintype K] [Nonempty K] {k : K → K → ℝ}
    (hk : IsIrreducibleJumpRates k) {f : K → ℝ} (hf : IsCentered k f) :
    stationaryMean k (graphicalQuasipotential k f) = 0 := by
  rw [stationaryMean_graphicalQuasipotential_eq hk f, hf.stationaryMean_eq_zero, mul_zero]

/-- `graphicalQuasipotential k f` is centered whenever `f` is centered. -/
theorem isCentered_graphicalQuasipotential [Fintype K] [Nonempty K] {k : K → K → ℝ}
    (hk : IsIrreducibleJumpRates k) {f : K → ℝ} (hf : IsCentered k f) :
    IsCentered k (graphicalQuasipotential k f) :=
  isCentered_iff.mpr (stationaryMean_graphicalQuasipotential hk hf)

/-- Complete characterization of the centered Poisson equation: for irreducible jump rates `k`
and centered `f`, `L V + f = 0 ∧ IsCentered k V` holds iff `V = graphicalQuasipotential k f`. -/
theorem eq_graphicalQuasipotential_iff [Fintype K] [Nonempty K] {k : K → K → ℝ}
    (hk : IsIrreducibleJumpRates k) {f : K → ℝ} (hf : IsCentered k f) (V : K → ℝ) :
    (applyGenerator k V + f = 0 ∧ IsCentered k V) ↔ V = graphicalQuasipotential k f := by
  refine ⟨fun ⟨hgen, hcent⟩ ↦ ?_, fun hV ↦ hV ▸
    ⟨applyGenerator_graphicalQuasipotential_fun_add_eq_zero hk hf,
      isCentered_graphicalQuasipotential hk hf⟩⟩
  let V₀ := graphicalQuasipotential k f
  have hdiff_gen : applyGenerator k (V - V₀) = 0 := by
    rw [applyGenerator_sub]; ext x
    have h1 := congr_fun hgen x
    have h2 := applyGenerator_graphicalQuasipotential_add_eq_zero hk hf x
    simp only [Pi.add_apply, Pi.zero_apply, Pi.sub_apply] at h1 ⊢; linarith
  obtain ⟨x₀⟩ := ‹Nonempty K›
  have hconst_fun : V - V₀ = fun _ ↦ (V - V₀) x₀ :=
    funext fun x ↦ eq_const_of_applyGenerator_eq_zero hk hdiff_gen x x₀
  have hmean0 : stationaryMean k (V - V₀) = 0 :=
    (hcent.sub (isCentered_graphicalQuasipotential hk hf)).stationaryMean_eq_zero
  rw [hconst_fun, stationaryMean_const hk] at hmean0
  ext x; have hx := congr_fun hconst_fun x
  simp only [Pi.sub_apply] at hx hmean0; linarith

end GraphicalQuasipotential

/-! ### 4. Graphical mean first-passage times and stationary Kemeny identity -/

section GraphicalFirstPassageTime

variable {K : Type*}

/-- Graphical candidate `τ(x, z) = w(x, z) / w(z)` (`x ≠ z`, with `τ(z, z) = 0`) for the mean
first-passage time from `x` to `z`. -/
noncomputable def graphicalFirstPassageTime [Fintype K] (k : K → K → ℝ) (x z : K) : ℝ := by
  classical exact if x = z then 0 else twoTreeSeparatedWeight k x z / vertexTreeWeight k z
/-- Definitional expansion of `graphicalFirstPassageTime` under `[DecidableEq K]`. -/
theorem graphicalFirstPassageTime_def [Fintype K] [inst : DecidableEq K] (k : K → K → ℝ)
    (x z : K) :
    graphicalFirstPassageTime k x z =
      if x = z then 0 else twoTreeSeparatedWeight k x z / vertexTreeWeight k z := by
  have hdec : inst = Classical.decEq K := Subsingleton.elim _ _; subst hdec; rfl
/-- Boundary condition `graphicalFirstPassageTime k z z = 0`. -/
@[simp, grind =] theorem graphicalFirstPassageTime_self [Fintype K] (k : K → K → ℝ) (z : K) :
    graphicalFirstPassageTime k z z = 0 := by classical simp [graphicalFirstPassageTime]
/-- Off-diagonal evaluation `graphicalFirstPassageTime k x z = w(x, z) / w(z)` (`x ≠ z`). -/
theorem graphicalFirstPassageTime_of_ne [Fintype K] (k : K → K → ℝ) {x z : K} (hxz : x ≠ z) :
    graphicalFirstPassageTime k x z =
      twoTreeSeparatedWeight k x z / vertexTreeWeight k z := by
  classical simp [graphicalFirstPassageTime, hxz]
/-- Branch-free quotient formula `graphicalFirstPassageTime k x z = w(x, z) / w(z)`. -/
theorem graphicalFirstPassageTime_eq_div [Fintype K] (k : K → K → ℝ) (x z : K) :
    graphicalFirstPassageTime k x z =
      twoTreeSeparatedWeight k x z / vertexTreeWeight k z := by
  by_cases hxz : x = z
  · subst hxz; rw [graphicalFirstPassageTime_self, twoTreeSeparatedWeight_self, zero_div]
  · exact graphicalFirstPassageTime_of_ne k hxz
/-- Nonnegativity `0 ≤ graphicalFirstPassageTime k x z` for all `x, z : K`. -/
theorem graphicalFirstPassageTime_nonneg [Fintype K] (k : K → K → ℝ) (x z : K) :
    0 ≤ graphicalFirstPassageTime k x z := by
  rw [graphicalFirstPassageTime_eq_div]
  exact div_nonneg (twoTreeSeparatedWeight_nonneg k x z) (vertexTreeWeight_nonneg k z)

/-- Strict positivity `0 < w(x, z)` for distinct states `x ≠ z` under irreducible jump rates. -/
theorem twoTreeSeparatedWeight_pos_of_ne [Fintype K] {k : K → K → ℝ}
    (hk : IsIrreducibleJumpRates k) {x z : K} (hxz : x ≠ z) :
    0 < twoTreeSeparatedWeight k x z := by
  obtain ⟨T⟩ := nonempty_rootedSpanningTree hk z
  let p := (splitRootEquiv k hxz).symm T
  have hsep : IsTwoTreeSeparatedAt k x z p.1.2 :=
    ((isTwoTreeSplitAt_iff_separated_not_separated k x p.1.1.1 z p.1.2).mp p.2.1).1
  have hmem : p.1.2 ∈ @Finset.filter _ (IsTwoTreeSeparatedAt k x z) (Classical.decPred _)
      Finset.univ :=
    (@Finset.mem_filter _ (IsTwoTreeSeparatedAt k x z) (Classical.decPred _)
      Finset.univ p.1.2).mpr ⟨Finset.mem_univ _, hsep⟩
  rw [twoTreeSeparatedWeight_apply]
  exact (forestArcWeight_pos k p.1.2).trans_le
    (Finset.single_le_sum (fun F _ ↦ forestArcWeight_nonneg k F) hmem)

/-- Strict positivity `0 < graphicalFirstPassageTime k x z` for `x ≠ z` under irreducible rates. -/
theorem graphicalFirstPassageTime_pos_of_ne [Fintype K] {k : K → K → ℝ}
    (hk : IsIrreducibleJumpRates k) {x z : K} (hxz : x ≠ z) :
    0 < graphicalFirstPassageTime k x z := by
  rw [graphicalFirstPassageTime_of_ne k hxz]
  exact div_pos (twoTreeSeparatedWeight_pos_of_ne hk hxz) (vertexTreeWeight_pos hk z)

/-- Strict positivity `0 < totalTwoTreeWeight k` when `2 ≤ card K` and `k` is irreducible. -/
theorem totalTwoTreeWeight_pos [Fintype K] {k : K → K → ℝ} (hk : IsIrreducibleJumpRates k)
    (hK : 2 ≤ Fintype.card K) : 0 < totalTwoTreeWeight k := by
  obtain ⟨x, z, hxz⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card K)
  rw [← sum_twoTreeSeparatedWeight k x]
  exact (twoTreeSeparatedWeight_pos_of_ne hk hxz).trans_le
    (Finset.single_le_sum (fun y _ ↦ twoTreeSeparatedWeight_nonneg k x y) (Finset.mem_univ z))

/-- Strict positivity `0 < twoTreeForestCount k` when `2 ≤ card K` and `k` is irreducible. -/
theorem twoTreeForestCount_pos [Fintype K] {k : K → K → ℝ} (hk : IsIrreducibleJumpRates k)
    (hK : 2 ≤ Fintype.card K) : 0 < twoTreeForestCount k := by
  by_contra h0
  have heq0 : twoTreeForestCount k = 0 := Nat.eq_zero_of_not_pos h0
  rw [twoTreeForestCount_def, Finset.card_eq_zero] at heq0
  have hW2 : totalTwoTreeWeight k = 0 := by rw [totalTwoTreeWeight_def, heq0, Finset.sum_empty]
  exact (totalTwoTreeWeight_pos hk hK).ne' hW2

/-- Generator evaluation `(L τ(·, z))(x) = -1` for `x ≠ z`. -/
theorem applyGenerator_graphicalFirstPassageTime_of_ne [Fintype K] {k : K → K → ℝ}
    (hk : IsIrreducibleJumpRates k) {x z : K} (hxz : x ≠ z) :
    applyGenerator k (fun u ↦ graphicalFirstPassageTime k u z) x = -1 := by
  have hwz_ne : vertexTreeWeight k z ≠ 0 := (vertexTreeWeight_pos hk z).ne'
  rw [applyGenerator_apply]
  have hrew : ∑ y : K, k x y *
        (graphicalFirstPassageTime k y z - graphicalFirstPassageTime k x z) =
      -(∑ y : K, k x y * (twoTreeSeparatedWeight k x z - twoTreeSeparatedWeight k y z)) /
        vertexTreeWeight k z := by
    simp_rw [graphicalFirstPassageTime_eq_div]
    rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hrew, sum_rate_mul_twoTreeSeparatedWeight_sub_of_ne hk hxz, neg_div, div_self hwz_ne]

/-- Verification of the mean first-passage Poisson equation `(L τ(·, z))(x) + 1 = 0` (`x ≠ z`). -/
theorem applyGenerator_graphicalFirstPassageTime_add_one [Fintype K] {k : K → K → ℝ}
    (hk : IsIrreducibleJumpRates k) {x z : K} (hxz : x ≠ z) :
    applyGenerator k (fun u ↦ graphicalFirstPassageTime k u z) x + 1 = 0 := by
  rw [applyGenerator_graphicalFirstPassageTime_of_ne hk hxz, neg_add_cancel]

/-- Uniqueness characterization of `graphicalFirstPassageTime` via `u z = 0` and `(L u)(x) + 1 = 0`
for all `x ≠ z`. -/
theorem eq_graphicalFirstPassageTime_iff [Fintype K] {k : K → K → ℝ}
    (hk : IsIrreducibleJumpRates k) (z : K) (u : K → ℝ) :
    (u z = 0 ∧ ∀ x : K, x ≠ z → applyGenerator k u x + 1 = 0) ↔
      u = fun x ↦ graphicalFirstPassageTime k x z := by
  refine ⟨fun ⟨huz, hgen⟩ ↦ ?_, fun hu ↦ hu ▸
    ⟨graphicalFirstPassageTime_self k z,
      fun x hxz ↦ applyGenerator_graphicalFirstPassageTime_add_one hk hxz⟩⟩
  classical
  let _ : Nonempty K := ⟨z⟩
  let u₀ : K → ℝ := fun x ↦ graphicalFirstPassageTime k x z
  have hdiff_ne : ∀ x : K, x ≠ z → applyGenerator k (u - u₀) x = 0 := fun x hxz ↦ by
    rw [applyGenerator_sub, Pi.sub_apply]
    linarith [hgen x hxz, applyGenerator_graphicalFirstPassageTime_add_one hk hxz]
  have hdiff_z : applyGenerator k (u - u₀) z = 0 := by
    have hmean := stationaryMean_applyGenerator_eq_zero hk (u - u₀)
    rw [stationaryMean_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ z)] at hmean
    have herase0 : ∑ x ∈ Finset.univ.erase z,
        applyGenerator k (u - u₀) x * stationaryDist k x = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by rw [hdiff_ne x (Finset.ne_of_mem_erase hx), zero_mul]
    rw [herase0, add_zero] at hmean
    exact (mul_eq_zero.mp hmean).resolve_right (stationaryDist_ne_zero hk z)
  have hdiff_zero : applyGenerator k (u - u₀) = 0 := funext fun x ↦
    if hxz : x = z then hxz ▸ hdiff_z else hdiff_ne x hxz
  ext x
  have hx := eq_const_of_applyGenerator_eq_zero hk hdiff_zero x z
  simp only [Pi.sub_apply, u₀, huz, graphicalFirstPassageTime_self, sub_zero] at hx
  exact sub_eq_zero.mp hx

/-- Pointwise Kirchhoff cancellation `ρ^s(y) τ(x, y) = w(x, y) / W` for all `x, y : K`. -/
theorem stationaryDist_mul_graphicalFirstPassageTime [Fintype K] [Nonempty K] {k : K → K → ℝ}
    (hk : IsIrreducibleJumpRates k) (x y : K) :
    stationaryDist k y * graphicalFirstPassageTime k x y =
      twoTreeSeparatedWeight k x y / totalTreeWeight k := by
  have hwy_ne : vertexTreeWeight k y ≠ 0 := (vertexTreeWeight_pos hk y).ne'
  rw [stationaryDist_eq_vertexTreeWeight_div hk y, graphicalFirstPassageTime_eq_div,
    div_mul_div_comm, mul_comm (vertexTreeWeight k y), mul_div_mul_right _ _ hwy_ne]

/-- Combinatorial Kemeny identity: `∑ y, stationaryDist k y * τ(x, y) = W_2 / W`. -/
theorem sum_stationaryDist_mul_graphicalFirstPassageTime [Fintype K] [Nonempty K]
    {k : K → K → ℝ} (hk : IsIrreducibleJumpRates k) (x : K) :
    ∑ y : K, stationaryDist k y * graphicalFirstPassageTime k x y =
      totalTwoTreeWeight k / totalTreeWeight k := by
  simp_rw [stationaryDist_mul_graphicalFirstPassageTime hk, ← Finset.sum_div,
    sum_twoTreeSeparatedWeight]

/-- Intended-domain witness verification on the non-reversible 3-state biased cycle jump rate
system `biasedCycleRatesFin3`. -/
theorem graphicalPoisson_witness_biasedCycleRatesFin3 :
    0 < totalTwoTreeWeight biasedCycleRatesFin3 ∧
      0 < graphicalFirstPassageTime biasedCycleRatesFin3 0 1 ∧
      ∑ y : Fin 3,
        stationaryDist biasedCycleRatesFin3 y *
          graphicalFirstPassageTime biasedCycleRatesFin3 0 y =
        totalTwoTreeWeight biasedCycleRatesFin3 / totalTreeWeight biasedCycleRatesFin3 := by
  have hk := isIrreducibleJumpRates_biasedCycleRatesFin3
  exact ⟨totalTwoTreeWeight_pos hk (by decide),
    graphicalFirstPassageTime_pos_of_ne hk (by decide),
    sum_stationaryDist_mul_graphicalFirstPassageTime hk 0⟩

end GraphicalFirstPassageTime

end Papers.arxiv_2310_19219
