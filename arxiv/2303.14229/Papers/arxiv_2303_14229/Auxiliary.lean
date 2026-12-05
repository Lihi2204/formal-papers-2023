module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Espuny Díaz, Lyuben Lichev, Dieter
   Mitsche, Alexandra Wesolek, "Sharp threshold for embedding balanced spanning trees in random
   geometric graphs", arXiv:2303.14229, https://arxiv.org/abs/2303.14229, DOI:
   https://doi.org/10.1002/jgt.23106. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_14229.Basic
public import PaperLib.Probability.Concentration.MultiplicativeChernoff
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Matching

import Mathlib.Combinatorics.Hall.Finite

/-!
# Auxiliary Results: Multiplicative Chernoff Bound, Hall's Theorem, and k-Star Partitions

Formalization of Section 2 (`Auxiliary results`) of *Sharp threshold for embedding balanced
spanning trees in random geometric graphs* (`arXiv:2303.14229`), proved under standard Lean
axioms.

## Main declarations

- `binomial_abs_ge_le`, `binomial_abs_gt_le`, `chernoff_abs_ge_le`, `chernoff_abs_gt_le`:
  two-sided multiplicative Chernoff bounds for binomial random variables (`lem:Chernoff`).
- `hall_bipartite_inj_iff`, `hall_bipartite_matching_iff`, `hall_bipartite_isMatching_of_le`:
  Hall's marriage theorem for bipartite matchings (`thm:hall`).
- `IsKStarPartition`, `isKStarPartition_def`, `IsKStarPartition.biUnion_eq_univ`,
  `hall_star_partition_iff`, `isKStarPartition_copy_completeBipartite`: balanced $k$-star
  partitions of bipartite graphs (`cor:hall`) and disjoint `K_{1,k}` embeddings.

## Source correspondence

- `main.tex` (Section 2 `Auxiliary results`, L513–545:
  Lemma `lem:Chernoff`, Theorem `thm:hall`, and Corollary `cor:hall`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_14229

open MeasureTheory ProbabilityTheory SimpleGraph
open scoped ProbabilityTheory unitInterval

/-! ### 1. Two-Sided Multiplicative Chernoff Bounds (`lem:Chernoff`) -/

section ChernoffBound

/-- Two-sided multiplicative Chernoff bound directly on `Bin(n, p)` for `0 < δ < 1`. -/
theorem binomial_abs_ge_le (n : ℕ) (p : unitInterval) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    Bin(n, p).real {k : ℕ | δ * ((p : ℝ) * n) ≤ |(k : ℝ) - (p : ℝ) * n|} ≤
      2 * Real.exp (-δ ^ 2 * ((p : ℝ) * n) / 3) := by
  set μ : ℝ := (p : ℝ) * n
  have hμ : 0 ≤ μ := mul_nonneg (unitInterval.nonneg p) (Nat.cast_nonneg n)
  have hsub :
      {k : ℕ | δ * μ ≤ |(k : ℝ) - μ|} ⊆
        {k : ℕ | (1 + δ) * μ ≤ (k : ℝ)} ∪ {k : ℕ | (k : ℝ) ≤ (1 - δ) * μ} := by
    intro k hk
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hk ⊢
    rcases le_abs.mp hk with hpos | hneg
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  have hmono : Bin(n, p).real {k : ℕ | δ * μ ≤ |(k : ℝ) - μ|} ≤
      Bin(n, p).real ({k : ℕ | (1 + δ) * μ ≤ (k : ℝ)} ∪ {k : ℕ | (k : ℝ) ≤ (1 - δ) * μ}) :=
    measureReal_mono hsub
  have hunion :
      Bin(n, p).real ({k : ℕ | (1 + δ) * μ ≤ (k : ℝ)} ∪ {k : ℕ | (k : ℝ) ≤ (1 - δ) * μ}) ≤
        Bin(n, p).real {k : ℕ | (1 + δ) * μ ≤ (k : ℝ)} +
          Bin(n, p).real {k : ℕ | (k : ℝ) ≤ (1 - δ) * μ} :=
    measureReal_union_le _ _
  have hup := binomial_real_ge_one_add_mul_le_exp_div_three n p hδ0.le hδ1.le
  have hlow := binomial_real_le_one_sub_mul_le_exp n p hδ0.le
  have hexp : Real.exp (-μ * δ ^ 2 / 2) ≤ Real.exp (-μ * δ ^ 2 / 3) := by
    refine Real.exp_le_exp.mpr ?_
    have hsq : 0 ≤ μ * δ ^ 2 := mul_nonneg hμ (sq_nonneg δ)
    linarith
  have hcomm : -μ * δ ^ 2 / 3 = -δ ^ 2 * μ / 3 := by ring
  calc
    Bin(n, p).real {k : ℕ | δ * μ ≤ |(k : ℝ) - μ|}
      ≤ Bin(n, p).real {k : ℕ | (1 + δ) * μ ≤ (k : ℝ)} +
          Bin(n, p).real {k : ℕ | (k : ℝ) ≤ (1 - δ) * μ} := hmono.trans hunion
    _ ≤ Real.exp (-μ * δ ^ 2 / 3) + Real.exp (-μ * δ ^ 2 / 2) := add_le_add hup hlow
    _ ≤ Real.exp (-μ * δ ^ 2 / 3) + Real.exp (-μ * δ ^ 2 / 3) := add_le_add le_rfl hexp
    _ = 2 * Real.exp (-δ ^ 2 * μ / 3) := by rw [hcomm]; ring

/-- Strict-inequality two-sided Chernoff bound directly on `Bin(n, p)` for `0 < δ < 1`. -/
theorem binomial_abs_gt_le (n : ℕ) (p : unitInterval) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    Bin(n, p).real {k : ℕ | δ * ((p : ℝ) * n) < |(k : ℝ) - (p : ℝ) * n|} ≤
      2 * Real.exp (-δ ^ 2 * ((p : ℝ) * n) / 3) := by
  have hsub : {k : ℕ | δ * ((p : ℝ) * n) < |(k : ℝ) - (p : ℝ) * n|} ⊆
      {k : ℕ | δ * ((p : ℝ) * n) ≤ |(k : ℝ) - (p : ℝ) * n|} := fun k hk ↦ by
    simp only [Set.mem_ofPred_eq] at hk ⊢; exact hk.le
  exact (measureReal_mono hsub).trans (binomial_abs_ge_le n p hδ0 hδ1)

/-- Two-sided multiplicative Chernoff bound (`lem:Chernoff`) for any random variable `X` with
binomial law `Bin(n, p)` under `P`. -/
theorem chernoff_abs_ge_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {X : Ω → ℕ} {n : ℕ} {p : unitInterval} {δ : ℝ} (hX : HasLaw X Bin(n, p) P)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    P.real {ω | δ * ((p : ℝ) * n) ≤ |(X ω : ℝ) - (p : ℝ) * n|} ≤
      2 * Real.exp (-δ ^ 2 * ((p : ℝ) * n) / 3) := by
  rw [hX.measureReal_eq (p := fun k : ℕ ↦ δ * ((p : ℝ) * n) ≤ |(k : ℝ) - (p : ℝ) * n|)
    MeasurableSet.of_discrete]
  exact binomial_abs_ge_le n p hδ0 hδ1

/-- Strict-inequality two-sided multiplicative Chernoff bound for any random variable `X` with
binomial law `Bin(n, p)` under `P`. -/
theorem chernoff_abs_gt_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {X : Ω → ℕ} {n : ℕ} {p : unitInterval} {δ : ℝ} (hX : HasLaw X Bin(n, p) P)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    P.real {ω | δ * ((p : ℝ) * n) < |(X ω : ℝ) - (p : ℝ) * n|} ≤
      2 * Real.exp (-δ ^ 2 * ((p : ℝ) * n) / 3) := by
  rw [hX.measureReal_eq (p := fun k : ℕ ↦ δ * ((p : ℝ) * n) < |(k : ℝ) - (p : ℝ) * n|)
    MeasurableSet.of_discrete]
  exact binomial_abs_gt_le n p hδ0 hδ1

/-- Expectation formula `E[X] = p * n` for a natural-valued binomial random variable. -/
theorem integral_natCast_of_hasLaw_binomial {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {X : Ω → ℕ} {n : ℕ} {p : unitInterval} (hX : HasLaw X Bin(n, p) P) :
    ∫ ω, (X ω : ℝ) ∂P = (p : ℝ) * n := by
  have hcast : HasLaw (fun ω ↦ (X ω : ℝ)) Bin(ℝ, n, p) P :=
    (⟨Measurable.of_discrete.aemeasurable, rfl⟩ :
      HasLaw (Nat.cast : ℕ → ℝ) Bin(ℝ, n, p) Bin(n, p)).fun_comp hX
  exact integral_of_hasLaw_binomial hcast

end ChernoffBound

/-! ### 2. Hall's Marriage Theorem (`thm:hall`) -/

section HallMarriage

/-- Injective-assignment form of Hall's theorem between two finite vertex sets `A` and `B`. -/
theorem hall_bipartite_inj_iff {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {A B : Finset V} :
    (∃ f : A → B, Function.Injective f ∧ ∀ a : A, G.Adj a.1 (f a).1) ↔
      ∀ S ⊆ A, S.card ≤ (S.biUnion fun a ↦ B.filter fun b ↦ G.Adj a b).card := by
  let t : A → Finset V := fun a ↦ B.filter fun b ↦ G.Adj a.1 b
  have hiff := Finset.all_card_le_biUnion_card_iff_existsInjective' t
  constructor
  · rintro ⟨f, hfinj, hfadj⟩ S hSA
    have hf' : ∃ g : A → V, Function.Injective g ∧ ∀ a : A, g a ∈ t a := by
      refine ⟨fun a ↦ (f a).1, ?_, fun a ↦ Finset.mem_filter.mpr ⟨(f a).2, hfadj a⟩⟩
      intro a₁ a₂ h
      exact hfinj (Subtype.ext h)
    have hle := hiff.mpr hf' (S.attach.image fun x ↦ ⟨x.1, hSA x.2⟩)
    have hcard :
        (S.attach.image (fun x ↦ (⟨x.1, hSA x.2⟩ : A))).card = S.card := by
      rw [Finset.card_image_of_injective]
      · exact Finset.card_attach
      · rintro ⟨x, hx⟩ ⟨y, hy⟩ h
        simpa using h
    have hsub :
        (S.attach.image (fun x ↦ (⟨x.1, hSA x.2⟩ : A))).biUnion t ⊆
          S.biUnion fun a ↦ B.filter fun b ↦ G.Adj a b := by
      intro b hb
      rcases Finset.mem_biUnion.mp hb with ⟨a, ha, hba⟩
      rcases Finset.mem_image.mp ha with ⟨x, _, rfl⟩
      exact Finset.mem_biUnion.mpr ⟨x.1, x.2, hba⟩
    rw [hcard] at hle
    exact hle.trans (Finset.card_le_card hsub)
  · intro hhall
    have ht : ∀ s : Finset A, s.card ≤ (s.biUnion t).card := by
      intro s
      have hS := hhall (s.image Subtype.val) (Finset.image_subset_iff.mpr fun a _ ↦ a.2)
      rw [Finset.card_image_of_injective _ Subtype.val_injective] at hS
      refine hS.trans (Finset.card_le_card ?_)
      intro b hb
      rcases Finset.mem_biUnion.mp hb with ⟨v, hv, hbv⟩
      rcases Finset.mem_image.mp hv with ⟨a, ha, rfl⟩
      exact Finset.mem_biUnion.mpr ⟨a, ha, hbv⟩
    rcases hiff.mp ht with ⟨g, hginj, hgmem⟩
    refine ⟨fun a ↦ ⟨g a, (Finset.mem_filter.mp (hgmem a)).1⟩, ?_, fun a ↦ ?_⟩
    · intro a₁ a₂ h
      exact hginj (congrArg Subtype.val h)
    · exact (Finset.mem_filter.mp (hgmem a)).2

/-- **Hall's Marriage Theorem (`thm:hall`)**: a bipartite graph on disjoint finite parts `A` and
`B` induced from `G` contains a matching saturating `A` if and only if every `S ⊆ A` has at
least `|S|` neighbors in `B`. -/
theorem hall_bipartite_matching_iff {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {A B : Finset V} (hdisj : Disjoint A B) :
    (∃ M : G.Subgraph, M.IsMatching ∧ (A : Set V) ⊆ M.verts ∧
      M.verts ⊆ (A : Set V) ∪ (B : Set V) ∧
      ∀ ⦃u v : V⦄, M.Adj u v → (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A)) ↔
      ∀ S ⊆ A, S.card ≤ (S.biUnion fun a ↦ B.filter fun b ↦ G.Adj a b).card := by
  rw [← hall_bipartite_inj_iff]
  constructor
  · rintro ⟨M, hM, hA, _, hbip⟩
    have hchoose : ∀ a : A, ∃ b : B, M.Adj a.1 b.1 := fun a ↦ by
      rcases (hM (hA a.2)).exists with ⟨w, hw⟩
      rcases hbip hw with ⟨_, hwB⟩ | ⟨haB, _⟩
      · exact ⟨⟨w, hwB⟩, hw⟩
      · exact (Finset.disjoint_left.mp hdisj a.2 haB).elim
    choose f hf using hchoose
    refine ⟨f, fun a₁ a₂ h ↦ ?_, fun a ↦ M.adj_sub (hf a)⟩
    have h1 := hf a₁
    have h2 : M.Adj a₂.1 (f a₁).1 := h ▸ hf a₂
    exact Subtype.ext (hM.eq_of_adj_right h1 h2)
  · rintro ⟨f, hfinj, hfadj⟩
    let s : Set V := (A : Set V)
    let t : Set V := Set.range (fun a : A ↦ (f a).1)
    have hst : Disjoint s t := by
      refine Set.disjoint_left.mpr ?_
      rintro v hvA ⟨a, rfl⟩
      exact Finset.disjoint_left.mp hdisj hvA (f a).2
    have hbij : Function.Bijective (fun a : s ↦ (⟨(f a).1, Set.mem_range_self a⟩ : t)) := by
      refine ⟨fun a₁ a₂ h ↦ ?_, ?_⟩
      · exact hfinj (by simpa using h)
      · rintro ⟨y, a, rfl⟩
        exact ⟨a, rfl⟩
    have hadj_btw : ∀ a : s, (G.between (A : Set V) (B : Set V)).Adj a.1
        ((Equiv.ofBijective _ hbij) a).1 := fun a ↦ by
      rw [SimpleGraph.between_adj]
      exact ⟨hfadj a, Or.inl ⟨a.2, (f a).2⟩⟩
    rcases Subgraph.IsMatching.exists_of_disjoint_sets_of_equiv hst
        (Equiv.ofBijective _ hbij) hadj_btw with ⟨M₀, hM₀_verts, hM₀_match⟩
    let M : G.Subgraph := M₀.map (Hom.ofLE (SimpleGraph.between_le))
    refine ⟨M, hM₀_match.map_ofLE _, ?_, ?_, ?_⟩
    · intro v hv
      simp only [M, Subgraph.map_verts, Hom.coe_ofLE, Set.image_id, hM₀_verts]
      exact Set.mem_union_left _ hv
    · intro v hv
      simp only [M, Subgraph.map_verts, Hom.coe_ofLE, Set.image_id, hM₀_verts] at hv
      rcases hv with hvA | ⟨a, rfl⟩
      · exact Or.inl hvA
      · exact Or.inr (f a).2
    · intro u v huv
      rw [Subgraph.map_adj] at huv
      rcases huv with ⟨u', v', huv', rfl, rfl⟩
      exact (SimpleGraph.between_adj.mp (M₀.adj_sub huv')).2

/-- `Subgraph.IsMatching` bridge for Hall's theorem: if Hall's condition holds on disjoint
finite sets `A` and `B`, `G` contains a bipartite matching between `A` and `B` of edge
cardinality `|A|`. -/
theorem hall_bipartite_isMatching_of_le {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {A B : Finset V} (hdisj : Disjoint A B)
    (hhall : ∀ S ⊆ A, S.card ≤ (S.biUnion fun a ↦ B.filter fun b ↦ G.Adj a b).card) :
    ∃ M : G.Subgraph, M.IsMatching ∧ (A : Set V) ⊆ M.verts ∧
      M.verts ⊆ (A : Set V) ∪ (B : Set V) ∧
      (∀ ⦃u v : V⦄, M.Adj u v → (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A)) ∧
      M.edgeSet.ncard = A.card := by
  classical
  rcases (hall_bipartite_matching_iff hdisj).mpr hhall with
    ⟨M, hM, hA, hsub, hbip⟩
  refine ⟨M, hM, hA, hsub, hbip, ?_⟩
  let φ : A → M.edgeSet := fun a ↦ hM.toEdge ⟨a.1, hA a.2⟩
  have hφ_inj : Function.Injective φ := by
    intro a₁ a₂ h
    have hm₁ : a₁.1 ∈ (φ a₁ : Sym2 V) := hM.mem_coe_toEdge (hA a₁.2)
    rw [h] at hm₁
    have hspec := (hM (hA a₂.2)).choose_spec.1
    change a₁.1 ∈ s(a₂.1, (hM (hA a₂.2)).choose) at hm₁
    rcases Sym2.mem_iff.mp hm₁ with h12 | h1c
    · exact Subtype.ext h12
    · rcases hbip hspec with ⟨_, hchB⟩ | ⟨ha₂B, _⟩
      · exact (Finset.disjoint_left.mp hdisj a₁.2 (h1c ▸ hchB)).elim
      · exact (Finset.disjoint_left.mp hdisj a₂.2 ha₂B).elim
  have hφ_surj : Function.Surjective φ := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      have huv : M.Adj u v := he
      rcases hbip huv with ⟨huA, _⟩ | ⟨_, hvA⟩
      · exact ⟨⟨u, huA⟩, hM.toEdge_eq_of_adj huv⟩
      · refine ⟨⟨v, hvA⟩, ?_⟩
        dsimp only [φ]
        rw [hM.toEdge_eq_of_adj huv.symm]
        exact Subtype.ext Sym2.eq_swap
  have hcard : Nat.card M.edgeSet = Nat.card A :=
    (Nat.card_congr (Equiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩)).symm
  rw [Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_coe] at hcard
  exact hcard

end HallMarriage

/-! ### 3. $k$-Star Partitions (`cor:hall`) -/

section KStarPartition

/-- Predicate expressing that `part : A → Finset B` partitions `B` into `|A|` pairwise disjoint
`k`-element neighborhoods of the vertices in `A` (i.e. $k$-stars with centers in `A`). -/
def IsKStarPartition {V : Type*} (G : SimpleGraph V) (A B : Finset V) (k : ℕ)
    (part : A → Finset B) : Prop :=
  (∀ a : A, (part a).card = k) ∧
  (∀ a : A, ∀ b ∈ part a, G.Adj a.1 b.1) ∧
  (∀ a₁ a₂ : A, a₁ ≠ a₂ → Disjoint (part a₁) (part a₂)) ∧
  ∀ b : B, ∃ a : A, b ∈ part a

/-- Definitional unfolding of `IsKStarPartition`. -/
theorem isKStarPartition_def {V : Type*} (G : SimpleGraph V) (A B : Finset V) (k : ℕ)
    (part : A → Finset B) :
    IsKStarPartition G A B k part =
      ((∀ a : A, (part a).card = k) ∧
      (∀ a : A, ∀ b ∈ part a, G.Adj a.1 b.1) ∧
      (∀ a₁ a₂ : A, a₁ ≠ a₂ → Disjoint (part a₁) (part a₂)) ∧
      ∀ b : B, ∃ a : A, b ∈ part a) := by rfl

namespace IsKStarPartition

/-- Each part in a $k$-star partition has cardinality `k`. -/
theorem card_eq {V : Type*} {G : SimpleGraph V} {A B : Finset V} {k : ℕ}
    {part : A → Finset B} (hpart : IsKStarPartition G A B k part) (a : A) :
    (part a).card = k :=
  hpart.1 a

/-- Every leaf in `part a` is adjacent in `G` to its center `a`. -/
theorem adj {V : Type*} {G : SimpleGraph V} {A B : Finset V} {k : ℕ}
    {part : A → Finset B} (hpart : IsKStarPartition G A B k part) {a : A} {b : B}
    (hb : b ∈ part a) : G.Adj a.1 b.1 :=
  hpart.2.1 a b hb

/-- Distinct centers in `A` receive disjoint leaf sets in `B`. -/
theorem disjoint {V : Type*} {G : SimpleGraph V} {A B : Finset V} {k : ℕ}
    {part : A → Finset B} (hpart : IsKStarPartition G A B k part) {a₁ a₂ : A}
    (hne : a₁ ≠ a₂) : Disjoint (part a₁) (part a₂) :=
  hpart.2.2.1 a₁ a₂ hne

/-- Every vertex in `B` belongs to `part a` for some center `a : A`. -/
theorem exists_mem {V : Type*} {G : SimpleGraph V} {A B : Finset V} {k : ℕ}
    {part : A → Finset B} (hpart : IsKStarPartition G A B k part) (b : B) :
    ∃ a : A, b ∈ part a :=
  hpart.2.2.2 b

/-- The parts of a $k$-star partition cover all of `B`. -/
theorem biUnion_eq_univ {V : Type*} [DecidableEq V] {G : SimpleGraph V} {A B : Finset V}
    {k : ℕ} {part : A → Finset B} (hpart : IsKStarPartition G A B k part) :
    Finset.univ.biUnion part = Finset.univ := by
  ext b
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
  exact hpart.exists_mem b

/-- Any $k$-star partition satisfies `k * A.card = B.card`. -/
theorem card_mul_eq {V : Type*} {G : SimpleGraph V} {A B : Finset V} {k : ℕ}
    {part : A → Finset B} (hpart : IsKStarPartition G A B k part) :
    k * A.card = B.card := by
  classical
  have hcover := congrArg Finset.card hpart.biUnion_eq_univ
  rw [Finset.card_biUnion (fun a₁ _ a₂ _ hne ↦ hpart.disjoint hne)] at hcover
  simp only [hpart.card_eq, Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul,
    mul_comm] at hcover
  exact hcover

end IsKStarPartition

/-- **Corollary `cor:hall` ($k$-star partition)**: when `k * |A| = |B|`, a $k$-star partition of
`B` with centers in `A` exists if and only if every `S ⊆ A` has at least `k * |S|` neighbors in
`B`. -/
theorem hall_star_partition_iff {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {A B : Finset V} {k : ℕ} (hcard : k * A.card = B.card) :
    (∃ part : A → Finset B, IsKStarPartition G A B k part) ↔
      ∀ S ⊆ A, k * S.card ≤ (S.biUnion fun a ↦ B.filter fun b ↦ G.Adj a b).card := by
  constructor
  · rintro ⟨part, hpart⟩ S hSA
    let S' : Finset A := S.attach.map
      ⟨fun x ↦ ⟨x.1, hSA x.2⟩, fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by simpa using h⟩
    have hS'_card : S'.card = S.card := by simp [S']
    have hU_card : (S'.biUnion part).card = k * S.card := by
      rw [Finset.card_biUnion (fun a₁ _ a₂ _ hne ↦ hpart.disjoint hne)]
      simp [hpart.card_eq, hS'_card, mul_comm]
    have hsub :
        (S'.biUnion part).image Subtype.val ⊆ S.biUnion fun a ↦ B.filter fun b ↦ G.Adj a b := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨b, hbU, rfl⟩
      rcases Finset.mem_biUnion.mp hbU with ⟨a, haS', hba⟩
      rcases Finset.mem_map.mp haS' with ⟨x, _, rfl⟩
      exact Finset.mem_biUnion.mpr ⟨x.1, x.2, Finset.mem_filter.mpr ⟨b.2, hpart.adj hba⟩⟩
    calc
      k * S.card = (S'.biUnion part).card := hU_card.symm
      _ = ((S'.biUnion part).image Subtype.val).card :=
          (Finset.card_image_of_injective _ Subtype.val_injective).symm
      _ ≤ (S.biUnion fun a ↦ B.filter fun b ↦ G.Adj a b).card := Finset.card_le_card hsub
  · intro hhall
    let t : A × Fin k → Finset B := fun p ↦ Finset.univ.filter fun b : B ↦ G.Adj p.1.1 b.1
    have hhall_rep : ∀ S' : Finset (A × Fin k), S'.card ≤ (S'.biUnion t).card := by
      intro S'
      let S : Finset A := S'.image Prod.fst
      have hS'_sub : S' ⊆ S ×ˢ (Finset.univ : Finset (Fin k)) := fun p hp ↦
        Finset.mem_product.mpr ⟨Finset.mem_image_of_mem Prod.fst hp, Finset.mem_univ p.2⟩
      have hS'_le : S'.card ≤ k * S.card := by
        calc
          S'.card ≤ (S ×ˢ (Finset.univ : Finset (Fin k))).card := Finset.card_le_card hS'_sub
          _ = S.card * k := by simp
          _ = k * S.card := mul_comm _ _
      let SA : Finset V := S.image Subtype.val
      have hSA_sub : SA ⊆ A := Finset.image_subset_iff.mpr fun a _ ↦ a.2
      have hSA_card : SA.card = S.card :=
        Finset.card_image_of_injective S Subtype.val_injective
      have hN := hhall SA hSA_sub
      rw [hSA_card] at hN
      have hsub :
          SA.biUnion (fun a ↦ B.filter fun b ↦ G.Adj a b) ⊆
            (S'.biUnion t).image Subtype.val := by
        intro v hv
        rcases Finset.mem_biUnion.mp hv with ⟨a, haSA, hbv⟩
        rcases Finset.mem_image.mp haSA with ⟨a', ha'S, rfl⟩
        rcases Finset.mem_image.mp ha'S with ⟨p, hpS', rfl⟩
        rcases Finset.mem_filter.mp hbv with ⟨hvB, hadj⟩
        refine Finset.mem_image.mpr ⟨⟨v, hvB⟩, Finset.mem_biUnion.mpr ⟨p, hpS', ?_⟩, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩
      calc
        S'.card ≤ k * S.card := hS'_le
        _ ≤ (SA.biUnion fun a ↦ B.filter fun b ↦ G.Adj a b).card := hN
        _ ≤ ((S'.biUnion t).image Subtype.val).card := Finset.card_le_card hsub
        _ = (S'.biUnion t).card := Finset.card_image_of_injective _ Subtype.val_injective
    rcases (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hhall_rep with
      ⟨f, hfinj, hfmem⟩
    have hcard_eq : Fintype.card (A × Fin k) = Fintype.card B := by
      simp [Fintype.card_prod, Fintype.card_coe, mul_comm, hcard]
    have hfbij : Function.Bijective f :=
      (Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, hcard_eq⟩
    refine ⟨fun a ↦ Finset.univ.image fun i : Fin k ↦ f (a, i), ?_⟩
    refine ⟨fun a ↦ ?_, fun a b hb ↦ ?_, fun a₁ a₂ hne ↦ ?_, fun b ↦ ?_⟩
    · rw [Finset.card_image_of_injective _ fun i₁ i₂ h ↦ congrArg Prod.snd (hfinj h)]
      exact Finset.card_fin k
    · rcases Finset.mem_image.mp hb with ⟨i, _, rfl⟩
      exact (Finset.mem_filter.mp (hfmem (a, i))).2
    · refine Finset.disjoint_left.mpr fun b hb₁ hb₂ ↦ ?_
      rcases Finset.mem_image.mp hb₁ with ⟨i₁, _, rfl⟩
      rcases Finset.mem_image.mp hb₂ with ⟨i₂, _, hi⟩
      exact hne (congrArg Prod.fst (hfinj hi.symm))
    · rcases hfbij.surjective b with ⟨⟨a, i⟩, rfl⟩
      exact ⟨a, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩

/-- From a $k$-star partition on disjoint vertex sets `A` and `B`, each `a : A` carries a
`SimpleGraph.Copy (completeBipartiteGraph Unit (Fin k)) G` on `{a.1} ∪ (part a).image Subtype.val`
that are pairwise vertex-disjoint across `a : A`. -/
theorem isKStarPartition_copy_completeBipartite {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {A B : Finset V} (hdisj : Disjoint A B) {k : ℕ}
    {part : A → Finset B} (hpart : IsKStarPartition G A B k part) :
    ∃ f : A → SimpleGraph.Copy (completeBipartiteGraph Unit (Fin k)) G,
      (∀ a : A, Finset.univ.image (f a) = {a.1} ∪ (part a).image Subtype.val) ∧
      Pairwise fun a₁ a₂ : A ↦
        Disjoint (Finset.univ.image (f a₁)) (Finset.univ.image (f a₂)) := by
  have hequiv : ∀ a : A, Fin k ≃ ↥(part a) := fun a ↦
    (Fintype.equivFinOfCardEq (by simp [hpart.card_eq a])).symm
  let g : A → SimpleGraph.Copy (completeBipartiteGraph Unit (Fin k)) G := fun a ↦
    { toHom :=
        { toFun := Sum.elim (fun _ ↦ a.1) (fun i ↦ (hequiv a i).1.1)
          map_rel' := by
            rintro (_ | i) (_ | j) hij
            · simp at hij
            · exact hpart.adj (hequiv a j).2
            · exact (hpart.adj (hequiv a i).2).symm
            · simp at hij }
      injective' := by
        rintro (_ | i) (_ | j) hij
        · rfl
        · exfalso
          change a.1 = (hequiv a j).1.1 at hij
          have hadj := hpart.adj (hequiv a j).2
          rw [← hij] at hadj
          exact G.irrefl hadj
        · exfalso
          change (hequiv a i).1.1 = a.1 at hij
          have hadj := hpart.adj (hequiv a i).2
          rw [hij] at hadj
          exact G.irrefl hadj
        · change (hequiv a i).1.1 = (hequiv a j).1.1 at hij
          exact congrArg Sum.inr ((hequiv a).injective (Subtype.ext (Subtype.ext hij))) }
  have himg : ∀ a : A, Finset.univ.image (g a) = {a.1} ∪ (part a).image Subtype.val := by
    intro a
    ext v
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_singleton]
    constructor
    · rintro ⟨_ | i, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨(hequiv a i).1, (hequiv a i).2, rfl⟩
    · rintro (rfl | ⟨b, hb, rfl⟩)
      · exact ⟨Sum.inl (), rfl⟩
      · refine ⟨Sum.inr ((hequiv a).symm ⟨b, hb⟩), ?_⟩
        change (hequiv a ((hequiv a).symm ⟨b, hb⟩)).1.1 = b.1
        simp
  refine ⟨g, himg, fun a₁ a₂ hne ↦ ?_⟩
  dsimp only
  rw [himg a₁, himg a₂, Finset.disjoint_left]
  intro v hv₁ hv₂
  simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image] at hv₁ hv₂
  rcases hv₁ with rfl | ⟨b₁, hb₁, rfl⟩
  · rcases hv₂ with h2 | ⟨b₂, _, hb₂⟩
    · exact hne (Subtype.ext h2)
    · exact Finset.disjoint_left.mp hdisj a₁.2 (hb₂ ▸ b₂.2)
  · rcases hv₂ with hb₁' | ⟨b₂, hb₂, hbeq⟩
    · exact Finset.disjoint_left.mp hdisj a₂.2 (hb₁' ▸ b₁.2)
    · have hbeq' : b₁ = b₂ := Subtype.ext hbeq.symm
      exact Finset.disjoint_left.mp (hpart.disjoint hne) hb₁ (hbeq' ▸ hb₂)

end KStarPartition

end Papers.arxiv_2303_14229
