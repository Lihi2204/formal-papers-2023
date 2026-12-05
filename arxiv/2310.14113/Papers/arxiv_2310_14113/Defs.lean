module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ellen Vitercik, Manolis Zampetakis, David
   Zhang, "Sorting from Crowdsourced Comparisons using Expert Verifications", arXiv:2310.14113,
   https://arxiv.org/abs/2310.14113. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Dist
public import Mathlib.Data.Set.Card

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Linarith

/-!
# Crowdsourced Comparison Tournament Model and Ambiguity Definitions

Core graph-theoretic definitions and structural lemmas for Section 2 (`sec:model`) of
Vitercik, Zampetakis, and Zhang, *Sorting from Crowdsourced Comparisons using Expert
Verifications* (`arXiv:2310.14113`).

## Main definitions

* `Papers.arxiv_2310_14113.IsCompleteTournament`: loopless complete directed graph allowing
  bidirectional edges (two-cycles), built directly on Mathlib's `Digraph`.
* `Papers.arxiv_2310_14113.IsSimpleEdge` and `IsTwoCycle`: unidirectional and bidirectional
  edges in a tournament graph.
* `Papers.arxiv_2310_14113.simpleInDeg` and `simpleOutDeg`: simple in-degree $d_{\mathrm{in}}$
  and simple out-degree $d_{\mathrm{out}}$ (Section 2, Definition 2.1).
* `Papers.arxiv_2310_14113.rank` and `IsGroundTruthOrdering`: 1-based ground-truth order from
  distinct real cardinal values $\ell$.
* `Papers.arxiv_2310_14113.IsNuAmbiguous`: $\vec{\nu}$-ambiguous tournament graphs
  (Definition 2.2, `def:ambiguous`).
* `Papers.arxiv_2310_14113.ObtainedBySwitching` and `HasKAmbiguousSimpleEdges`: adversarial
  tournament graphs with $k$ ambiguous simple edges (Definition 2.3).
* `Papers.arxiv_2310_14113.canonicalNuAmbiguousGraph`: canonical $(\nu, \nu)$-ambiguous graph
  on `Fin n` where two-cycles occur iff $|i - j| \le \nu$.

## Main results

* `Papers.arxiv_2310_14113.IsNuAmbiguous.min_nu_eq`: double-counting two-cycles forces
  $\min(\nu_+, n - 1) = \min(\nu_-, n - 1)$ in every $\vec{\nu}$-ambiguous graph.
* `Papers.arxiv_2310_14113.IsNuAmbiguous.simpleInDeg_eq` and `simpleOutDeg_eq`: exact degree
  formulas for $\vec{\nu}$-ambiguous graphs.
* `Papers.arxiv_2310_14113.ObtainedBySwitching.sum_simpleInDeg_sub` and
  `sum_simpleOutDeg_sub`: switching $k$ two-cycles increases total simple in-degree and total
  simple out-degree by exactly $k$ each.
-/

public section

namespace Papers.arxiv_2310_14113

private lemma ncard_setOf_eq_card_filter {α : Type*} [Fintype α] (p : α → Prop)
    [DecidablePred p] : ({x : α | p x}).ncard = (Finset.univ.filter p).card := by
  have h : ({x : α | p x} : Set α) = (Finset.univ.filter p : Finset α) := by
    ext x
    simp
  rw [h, Set.ncard_coe_finset]

section GraphDefs

variable {V : Type*}

/-- A tournament graph allowing bidirectional edges (two-cycles): loopless and having at least
one directed edge between every pair of distinct vertices (Section 2, `main.tex:191-192`). -/
structure IsCompleteTournament (G : Digraph V) : Prop where
  /-- No vertex has a self-loop. -/
  loopless : ∀ x : V, ¬G.Adj x x
  /-- Between every pair of distinct vertices there is at least one directed edge. -/
  complete : ∀ x y : V, x ≠ y → G.Adj x y ∨ G.Adj y x

/-- A simple (unidirectional) directed edge from `x` to `y`: `(x, y) ∈ E` and `(y, x) ∉ E`
(Section 2, `main.tex:192`). -/
def IsSimpleEdge (G : Digraph V) (x y : V) : Prop :=
  G.Adj x y ∧ ¬G.Adj y x

/-- A bidirectional edge (two-cycle) between distinct vertices `x` and `y`
(Section 2, `main.tex:191-192`). -/
def IsTwoCycle (G : Digraph V) (x y : V) : Prop :=
  x ≠ y ∧ G.Adj x y ∧ G.Adj y x

/-- Characterization of `IsSimpleEdge`. -/
theorem isSimpleEdge_iff (G : Digraph V) (x y : V) :
    IsSimpleEdge G x y ↔ G.Adj x y ∧ ¬G.Adj y x :=
  Iff.rfl

/-- Characterization of `IsTwoCycle`. -/
theorem isTwoCycle_iff (G : Digraph V) (x y : V) :
    IsTwoCycle G x y ↔ x ≠ y ∧ G.Adj x y ∧ G.Adj y x :=
  Iff.rfl

/-- A simple edge connects distinct vertices. -/
theorem IsSimpleEdge.ne {G : Digraph V} {x y : V} (h : IsSimpleEdge G x y) : x ≠ y := by
  intro hxy
  subst hxy
  exact h.2 h.1

/-- The reverse of a simple edge is not a simple edge. -/
theorem IsSimpleEdge.not_symm {G : Digraph V} {x y : V} (h : IsSimpleEdge G x y) :
    ¬IsSimpleEdge G y x :=
  fun h' ↦ h.2 h'.1

/-- A simple edge is a directed adjacency. -/
theorem IsSimpleEdge.adj {G : Digraph V} {x y : V} (h : IsSimpleEdge G x y) : G.Adj x y :=
  h.1

/-- A simple edge has no reverse directed adjacency. -/
theorem IsSimpleEdge.not_adj_rev {G : Digraph V} {x y : V} (h : IsSimpleEdge G x y) :
    ¬G.Adj y x :=
  h.2

/-- A two-cycle is symmetric. -/
theorem IsTwoCycle.symm {G : Digraph V} {x y : V} (h : IsTwoCycle G x y) : IsTwoCycle G y x :=
  ⟨h.1.symm, h.2.2, h.2.1⟩

/-- A two-cycle is not a simple edge. -/
theorem IsTwoCycle.not_isSimpleEdge {G : Digraph V} {x y : V} (h : IsTwoCycle G x y) :
    ¬IsSimpleEdge G x y :=
  fun hs ↦ hs.2 h.2.2

/-- In a complete tournament, distinct vertices have either a simple edge in one direction or a
two-cycle. -/
theorem IsCompleteTournament.trichotomy {G : Digraph V} (hG : IsCompleteTournament G)
    {x y : V} (hxy : x ≠ y) :
    IsSimpleEdge G x y ∨ IsSimpleEdge G y x ∨ IsTwoCycle G x y := by
  by_cases h1 : G.Adj x y
  · by_cases h2 : G.Adj y x
    · exact Or.inr (Or.inr ⟨hxy, h1, h2⟩)
    · exact Or.inl ⟨h1, h2⟩
  · rcases hG.complete x y hxy with h | h
    · exact absurd h h1
    · exact Or.inr (Or.inl ⟨h, h1⟩)

/-- The simple in-degree $d_{\mathrm{in}}(x)$ of a vertex `x`: the number of simple edges
`(y, x)` pointing into `x` (Section 2, Definition 2.1, `main.tex:209-211`). -/
def simpleInDeg [Fintype V] (G : Digraph V) [DecidableRel G.Adj] (x : V) : ℕ :=
  (Finset.univ.filter fun y ↦ G.Adj y x ∧ ¬G.Adj x y).card

/-- The simple out-degree $d_{\mathrm{out}}(x)$ of a vertex `x`: the number of simple edges
`(x, y)` pointing out of `x` (Section 2, Definition 2.1, `main.tex:209-211`). -/
def simpleOutDeg [Fintype V] (G : Digraph V) [DecidableRel G.Adj] (x : V) : ℕ :=
  (Finset.univ.filter fun y ↦ G.Adj x y ∧ ¬G.Adj y x).card

/-- `simpleInDeg` equals the set cardinality of incoming simple neighbors. -/
theorem simpleInDeg_eq_ncard [Fintype V] (G : Digraph V) [DecidableRel G.Adj] (x : V) :
    simpleInDeg G x = ({y : V | IsSimpleEdge G y x}).ncard := by
  classical
  rw [simpleInDeg, Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
  congr 1
  ext y
  simp [IsSimpleEdge]

/-- `simpleOutDeg` equals the set cardinality of outgoing simple neighbors. -/
theorem simpleOutDeg_eq_ncard [Fintype V] (G : Digraph V) [DecidableRel G.Adj] (x : V) :
    simpleOutDeg G x = ({y : V | IsSimpleEdge G x y}).ncard := by
  classical
  rw [simpleOutDeg, Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
  congr 1
  ext y
  simp [IsSimpleEdge]

/-- `simpleInDeg` is independent of the choice of `DecidableRel` instance. -/
theorem simpleInDeg_congr_dec [Fintype V] (G : Digraph V) (d₁ d₂ : DecidableRel G.Adj) (x : V) :
    @simpleInDeg V _ G d₁ x = @simpleInDeg V _ G d₂ x := by
  rw [@simpleInDeg_eq_ncard V _ G d₁ x, @simpleInDeg_eq_ncard V _ G d₂ x]

/-- `simpleOutDeg` is independent of the choice of `DecidableRel` instance. -/
theorem simpleOutDeg_congr_dec [Fintype V] (G : Digraph V) (d₁ d₂ : DecidableRel G.Adj) (x : V) :
    @simpleOutDeg V _ G d₁ x = @simpleOutDeg V _ G d₂ x := by
  rw [@simpleOutDeg_eq_ncard V _ G d₁ x, @simpleOutDeg_eq_ncard V _ G d₂ x]

/-- Pullback of a digraph along an equivalence `e : W ≃ V`. -/
def comapDigraph {W : Type*} (e : W ≃ V) (G : Digraph V) : Digraph W where
  Adj x y := G.Adj (e x) (e y)

/-- Characterization of adjacency in `comapDigraph`. -/
@[simp]
theorem comapDigraph_adj {W : Type*} (e : W ≃ V) (G : Digraph V) (x y : W) :
    (comapDigraph e G).Adj x y ↔ G.Adj (e x) (e y) :=
  Iff.rfl

/-- Pullback along an equivalence preserves `IsCompleteTournament`. -/
theorem IsCompleteTournament.comap {W : Type*} (e : W ≃ V) {G : Digraph V}
    (hG : IsCompleteTournament G) : IsCompleteTournament (comapDigraph e G) where
  loopless x := hG.loopless (e x)
  complete x y hxy := hG.complete (e x) (e y) (fun h ↦ hxy (e.injective h))

end GraphDefs

section GroundTruth

variable {V : Type*}

/-- The 1-based ground-truth order (rank) of an element `x` under cardinal values `ℓ : V → ℝ`,
equal to $1 + |\{y \in V : \ell_y < \ell_x\}|$ (Section 2, `main.tex:187`). -/
noncomputable def rank (ℓ : V → ℝ) (x : V) : ℕ :=
  1 + ({y : V | ℓ y < ℓ x}).ncard

/-- `σ : Fin (Fintype.card V) ≃ V` is the ground-truth ordering for `ℓ` iff `ℓ ∘ σ` is strictly
increasing (Section 2, `main.tex:187`). -/
def IsGroundTruthOrdering [Fintype V] (ℓ : V → ℝ) (σ : Fin (Fintype.card V) ≃ V) : Prop :=
  StrictMono (ℓ ∘ σ)

/-- Characterization of `IsGroundTruthOrdering`. -/
theorem isGroundTruthOrdering_iff [Fintype V] (ℓ : V → ℝ) (σ : Fin (Fintype.card V) ≃ V) :
    IsGroundTruthOrdering ℓ σ ↔ StrictMono (ℓ ∘ σ) :=
  Iff.rfl

/-- Every element has rank at least 1. -/
theorem rank_pos (ℓ : V → ℝ) (x : V) : 1 ≤ rank ℓ x :=
  Nat.le_add_right 1 _

/-- Every element has rank at most `Fintype.card V`. -/
theorem rank_le_card [Fintype V] (ℓ : V → ℝ) (x : V) : rank ℓ x ≤ Fintype.card V := by
  classical
  have hlt : ({y : V | ℓ y < ℓ x}).ncard < Fintype.card V := by
    rw [ncard_setOf_eq_card_filter, ← Finset.card_univ]
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.subset_univ _, ?_⟩
    intro heq
    have hx : x ∈ Finset.univ.filter fun y ↦ ℓ y < ℓ x := by
      rw [heq]; exact Finset.mem_univ x
    simp at hx
  unfold rank
  omega

/-- The set of elements strictly smaller than `x` has cardinality `rank ℓ x - 1`. -/
theorem ncard_lt_eq_rank_sub_one (ℓ : V → ℝ) (x : V) :
    ({y : V | ℓ y < ℓ x}).ncard = rank ℓ x - 1 := by
  unfold rank
  omega

/-- When `ℓ` is injective, the set of elements strictly larger than `x` has cardinality
`Fintype.card V - rank ℓ x`. -/
theorem ncard_gt_eq_card_sub_rank [Fintype V] {ℓ : V → ℝ} (hℓ : Function.Injective ℓ) (x : V) :
    ({y : V | ℓ x < ℓ y}).ncard = Fintype.card V - rank ℓ x := by
  classical
  have hdisj : Disjoint (Finset.univ.filter fun y ↦ ℓ y < ℓ x)
      (Finset.univ.filter fun y ↦ ℓ x < ℓ y) := by
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy1 hy2
    linarith
  have hunion : (Finset.univ.filter fun y ↦ ℓ y < ℓ x) ∪
      (Finset.univ.filter fun y ↦ ℓ x < ℓ y) = Finset.univ.erase x := by
    ext y
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_erase, and_true]
    constructor
    · rintro (h | h) heq <;> subst heq <;> exact lt_irrefl _ h
    · intro hne
      rcases lt_trichotomy (ℓ y) (ℓ x) with h | h | h
      · exact Or.inl h
      · exact absurd (hℓ h) hne
      · exact Or.inr h
  have hsum : (Finset.univ.filter fun y ↦ ℓ y < ℓ x).card +
      (Finset.univ.filter fun y ↦ ℓ x < ℓ y).card = Fintype.card V - 1 := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_erase_of_mem (Finset.mem_univ x),
      Finset.card_univ]
  have h1 : ({y : V | ℓ y < ℓ x}).ncard = (Finset.univ.filter fun y ↦ ℓ y < ℓ x).card := by
    rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
    congr 1; ext y; simp
  have h2 : ({y : V | ℓ x < ℓ y}).ncard = (Finset.univ.filter fun y ↦ ℓ x < ℓ y).card := by
    rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
    congr 1; ext y; simp
  have hpos := rank_pos ℓ x
  have hle := rank_le_card ℓ x
  unfold rank at hpos hle ⊢
  omega

/-- Strict order on `ℓ` is equivalent to strict order on `rank ℓ` when `ℓ` is injective. -/
theorem rank_lt_rank_iff [Finite V] {ℓ : V → ℝ} (hℓ : Function.Injective ℓ) {x y : V} :
    rank ℓ x < rank ℓ y ↔ ℓ x < ℓ y := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hsub : ∀ a b : V, ℓ a < ℓ b → rank ℓ a < rank ℓ b := by
    intro a b hab
    unfold rank
    rw [ncard_setOf_eq_card_filter, ncard_setOf_eq_card_filter]
    have hss : (Finset.univ.filter fun z ↦ ℓ z < ℓ a) ⊂ (Finset.univ.filter fun z ↦ ℓ z < ℓ b) := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨?_, ?_⟩
      · intro z hz
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
        exact lt_trans hz hab
      · intro heq
        have ha : a ∈ Finset.univ.filter fun z ↦ ℓ z < ℓ b := by simp [hab]
        rw [← heq] at ha
        simp at ha
    have hlt := Finset.card_lt_card hss
    omega
  constructor
  · intro h
    rcases lt_trichotomy (ℓ x) (ℓ y) with hlt | heq | hgt
    · exact hlt
    · exfalso; rw [hℓ heq] at h; exact lt_irrefl _ h
    · exfalso; exact lt_asymm h (hsub y x hgt)
  · exact hsub x y

/-- `rank ℓ` is injective whenever `ℓ` is injective on a finite type. -/
theorem rank_injective [Finite V] {ℓ : V → ℝ} (hℓ : Function.Injective ℓ) :
    Function.Injective (rank ℓ) := by
  intro x y hxy
  rcases lt_trichotomy (ℓ x) (ℓ y) with hlt | heq | hgt
  · exfalso; exact ne_of_lt ((rank_lt_rank_iff hℓ).2 hlt) hxy
  · exact hℓ heq
  · exfalso; exact ne_of_gt ((rank_lt_rank_iff hℓ).2 hgt) hxy

/-- Pulling back `ℓ` along an equivalence preserves `rank`. -/
theorem rank_comp_equiv {W : Type*} (e : W ≃ V) (ℓ : V → ℝ) (x : W) :
    rank (ℓ ∘ e) x = rank ℓ (e x) := by
  unfold rank
  congr 1
  have hbij : e '' {y : W | ℓ (e y) < ℓ (e x)} = {z : V | ℓ z < ℓ (e x)} := by
    ext z
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨y, hy, rfl⟩; exact hy
    · intro hz; exact ⟨e.symm z, by simpa using hz, e.apply_symm_apply z⟩
  rw [← hbij, Set.ncard_image_of_injective _ e.injective]
  rfl

/-- In a ground-truth ordering `σ`, the `i`-th element (0-based) has 1-based rank `i.val + 1`. -/
theorem IsGroundTruthOrdering.rank_apply [Fintype V] {ℓ : V → ℝ} {σ : Fin (Fintype.card V) ≃ V}
    (hσ : IsGroundTruthOrdering ℓ σ) (i : Fin (Fintype.card V)) :
    rank ℓ (σ i) = i.val + 1 := by
  classical
  unfold rank
  have hbij : σ '' {j : Fin (Fintype.card V) | j < i} = {y : V | ℓ y < ℓ (σ i)} := by
    ext y
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨j, hj, rfl⟩; exact hσ hj
    · intro hy
      refine ⟨σ.symm y, ?_, σ.apply_symm_apply y⟩
      by_contra hge
      push Not at hge
      have hle : ℓ (σ i) ≤ ℓ (σ (σ.symm y)) := hσ.monotone hge
      rw [σ.apply_symm_apply] at hle
      linarith
  rw [← hbij, Set.ncard_image_of_injective _ σ.injective, ncard_setOf_eq_card_filter]
  have heq : (Finset.univ.filter fun j : Fin (Fintype.card V) ↦ j < i) = Finset.Iio i := by
    ext j; simp
  rw [heq, Fin.card_Iio]
  omega

/-- Every injective `ℓ : V → ℝ` admits a unique ground-truth ordering `σ : Fin |V| ≃ V`. -/
theorem existsUnique_groundTruthOrdering [Fintype V] {ℓ : V → ℝ} (hℓ : Function.Injective ℓ) :
    ∃! σ : Fin (Fintype.card V) ≃ V, IsGroundTruthOrdering ℓ σ := by
  classical
  let toFin : V → Fin (Fintype.card V) := fun x ↦ ⟨rank ℓ x - 1, by
    have h1 := rank_pos ℓ x
    have h2 := rank_le_card ℓ x
    omega⟩
  have htoFin_inj : Function.Injective toFin := by
    intro x y hxy
    have hv : rank ℓ x - 1 = rank ℓ y - 1 := congrArg Fin.val hxy
    have h1 := rank_pos ℓ x
    have h2 := rank_pos ℓ y
    exact rank_injective hℓ (by omega)
  have hbij : Function.Bijective toFin :=
    (Fintype.bijective_iff_injective_and_card toFin).2 ⟨htoFin_inj, by simp⟩
  let e : V ≃ Fin (Fintype.card V) := Equiv.ofBijective toFin hbij
  let σ : Fin (Fintype.card V) ≃ V := e.symm
  have hσ : IsGroundTruthOrdering ℓ σ := by
    intro i j hij
    change ℓ (σ i) < ℓ (σ j)
    rw [← rank_lt_rank_iff hℓ]
    have hi : rank ℓ (σ i) - 1 = i.val := congrArg Fin.val (e.apply_symm_apply i)
    have hj : rank ℓ (σ j) - 1 = j.val := congrArg Fin.val (e.apply_symm_apply j)
    have hp1 := rank_pos ℓ (σ i)
    have hp2 := rank_pos ℓ (σ j)
    have hlt : i.val < j.val := hij
    omega
  refine ⟨σ, hσ, ?_⟩
  intro τ hτ
  ext i
  apply rank_injective hℓ
  rw [hτ.rank_apply i, hσ.rank_apply i]

end GroundTruth

section NuAmbiguous

variable {V : Type*} [Fintype V]

/-- A tournament graph `G` is `(νPlus, νMinus)`-ambiguous for cardinal values `ℓ` iff:
1. `G` is a complete tournament graph;
2. all simple edges point in the correct direction (`ℓ y < ℓ x` for simple edge `(x, y)`);
3. every vertex `x` has `min (rank ℓ x - 1) νPlus` backward edges from smaller elements
   (Eq. `eq:in`) and `min (|V| - rank ℓ x) νMinus` forward edges to larger elements (Eq. `eq:out`).
(Section 2, Definition 2.2, `def:ambiguous`, `main.tex:214-222`.) -/
structure IsNuAmbiguous (G : Digraph V) (ℓ : V → ℝ) (νPlus νMinus : ℕ) : Prop where
  /-- `G` is a loopless complete tournament graph. -/
  tournament : IsCompleteTournament G
  /-- Every simple edge `(x, y)` satisfies `ℓ y < ℓ x`. -/
  simple_correct : ∀ x y : V, IsSimpleEdge G x y → ℓ y < ℓ x
  /-- Equation (`eq:in`): count of smaller elements with an edge pointing to `x`. -/
  twoCycle_lt_card : ∀ x : V,
    ({y : V | ℓ y < ℓ x ∧ G.Adj y x}).ncard = min (rank ℓ x - 1) νPlus
  /-- Equation (`eq:out`): count of larger elements with an edge pointing from `x`. -/
  twoCycle_gt_card : ∀ x : V,
    ({y : V | ℓ x < ℓ y ∧ G.Adj x y}).ncard = min (Fintype.card V - rank ℓ x) νMinus

/-- In a `vec ν`-ambiguous graph, a backward edge `(y, x)` with `ℓ y < ℓ x` is equivalent to a
two-cycle between `x` and `y`. -/
theorem IsNuAmbiguous.adj_iff_twoCycle_of_lt {G : Digraph V} {ℓ : V → ℝ} {νPlus νMinus : ℕ}
    (hG : IsNuAmbiguous G ℓ νPlus νMinus) {x y : V} (hxy : ℓ y < ℓ x) :
    G.Adj y x ↔ IsTwoCycle G x y := by
  constructor
  · intro hadj
    have hne : x ≠ y := fun h ↦ by subst h; exact lt_irrefl _ hxy
    by_cases hrev : G.Adj x y
    · exact ⟨hne, hrev, hadj⟩
    · exfalso
      have hbad : ℓ x < ℓ y := hG.simple_correct y x ⟨hadj, hrev⟩
      linarith
  · intro htc
    exact htc.2.2

/-- In a `vec ν`-ambiguous graph, a forward edge `(x, y)` with `ℓ x < ℓ y` is equivalent to a
two-cycle between `x` and `y`. -/
theorem IsNuAmbiguous.adj_iff_twoCycle_of_gt {G : Digraph V} {ℓ : V → ℝ} {νPlus νMinus : ℕ}
    (hG : IsNuAmbiguous G ℓ νPlus νMinus) {x y : V} (hxy : ℓ x < ℓ y) :
    G.Adj x y ↔ IsTwoCycle G x y := by
  constructor
  · intro hadj
    have hne : x ≠ y := fun h ↦ by subst h; exact lt_irrefl _ hxy
    by_cases hrev : G.Adj y x
    · exact ⟨hne, hadj, hrev⟩
    · exfalso
      have hbad : ℓ y < ℓ x := hG.simple_correct x y ⟨hadj, hrev⟩
      linarith
  · intro htc
    exact htc.2.1

/-- Pullback along an equivalence preserves `IsNuAmbiguous`. -/
theorem IsNuAmbiguous.comap {W : Type*} [Fintype W] (e : W ≃ V) {G : Digraph V} {ℓ : V → ℝ}
    {νPlus νMinus : ℕ} (hG : IsNuAmbiguous G ℓ νPlus νMinus) :
    IsNuAmbiguous (comapDigraph e G) (ℓ ∘ e) νPlus νMinus where
  tournament := hG.tournament.comap e
  simple_correct x y h := hG.simple_correct (e x) (e y) h
  twoCycle_lt_card x := by
    rw [rank_comp_equiv e ℓ x, ← hG.twoCycle_lt_card (e x)]
    have hbij : e '' {y : W | ℓ (e y) < ℓ (e x) ∧ G.Adj (e y) (e x)} =
        {z : V | ℓ z < ℓ (e x) ∧ G.Adj z (e x)} := by
      ext z
      simp only [Set.mem_image, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨y, hy, rfl⟩; exact hy
      · intro hz; exact ⟨e.symm z, by simpa using hz, e.apply_symm_apply z⟩
    rw [← hbij, Set.ncard_image_of_injective _ e.injective]
    rfl
  twoCycle_gt_card x := by
    rw [Fintype.card_congr e, rank_comp_equiv e ℓ x, ← hG.twoCycle_gt_card (e x)]
    have hbij : e '' {y : W | ℓ (e x) < ℓ (e y) ∧ G.Adj (e x) (e y)} =
        {z : V | ℓ (e x) < ℓ z ∧ G.Adj (e x) z} := by
      ext z
      simp only [Set.mem_image, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨y, hy, rfl⟩; exact hy
      · intro hz; exact ⟨e.symm z, by simpa using hz, e.apply_symm_apply z⟩
    rw [← hbij, Set.ncard_image_of_injective _ e.injective]
    rfl

private lemma sum_min_range_strictMono {n a b : ℕ} (hab : a < b) (hbn : b < n) :
    ∑ t ∈ Finset.range n, min t a < ∑ t ∈ Finset.range n, min t b := by
  apply Finset.sum_lt_sum
  · intro t _
    exact min_le_min_left t (le_of_lt hab)
  · refine ⟨b, Finset.mem_range.2 hbn, ?_⟩
    simp [hab]

/-- Double-counting unordered two-cycle pairs in any `vec ν`-ambiguous graph forces
`min νPlus (|V| - 1) = min νMinus (|V| - 1)`. -/
theorem IsNuAmbiguous.min_nu_eq {G : Digraph V} {ℓ : V → ℝ} {νPlus νMinus : ℕ}
    (hℓ : Function.Injective ℓ) (hG : IsNuAmbiguous G ℓ νPlus νMinus) :
    min νPlus (Fintype.card V - 1) = min νMinus (Fintype.card V - 1) := by
  classical
  let P : Finset (V × V) := Finset.univ.filter fun p ↦ ℓ p.1 < ℓ p.2 ∧ IsTwoCycle G p.1 p.2
  have hsum1 : P.card = ∑ x : V, min (rank ℓ x - 1) νPlus := by
    have hfiber : P.card = ∑ x : V, (Finset.univ.filter fun y : V ↦
        ℓ y < ℓ x ∧ IsTwoCycle G y x).card := by
      rw [Finset.card_filter, Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.card_filter]
    rw [hfiber]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have heq : (Finset.univ.filter fun y : V ↦ ℓ y < ℓ x ∧ IsTwoCycle G y x).card =
        ({y : V | ℓ y < ℓ x ∧ G.Adj y x}).ncard := by
      rw [ncard_setOf_eq_card_filter]
      congr 1
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hlt, htc⟩; exact ⟨hlt, htc.2.1⟩
      · rintro ⟨hlt, hadj⟩; exact ⟨hlt, ((hG.adj_iff_twoCycle_of_lt hlt).1 hadj).symm⟩
    rw [heq, hG.twoCycle_lt_card x]
  have hsum2 : P.card = ∑ y : V, min (Fintype.card V - rank ℓ y) νMinus := by
    have hfiber : P.card = ∑ y : V, (Finset.univ.filter fun x : V ↦
        ℓ y < ℓ x ∧ IsTwoCycle G y x).card := by
      rw [Finset.card_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [Finset.card_filter]
    rw [hfiber]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have heq : (Finset.univ.filter fun x : V ↦ ℓ y < ℓ x ∧ IsTwoCycle G y x).card =
        ({x : V | ℓ y < ℓ x ∧ G.Adj y x}).ncard := by
      rw [ncard_setOf_eq_card_filter]
      congr 1
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hlt, htc⟩; exact ⟨hlt, htc.2.1⟩
      · rintro ⟨hlt, hadj⟩; exact ⟨hlt, (hG.adj_iff_twoCycle_of_gt hlt).1 hadj⟩
    rw [heq, hG.twoCycle_gt_card y]
  rcases existsUnique_groundTruthOrdering hℓ with ⟨σ, hσ, _⟩
  have hr1 : ∑ x : V, min (rank ℓ x - 1) νPlus =
      ∑ t ∈ Finset.range (Fintype.card V), min t (min νPlus (Fintype.card V - 1)) := by
    rw [← Equiv.sum_comp σ,
      ← Fin.sum_univ_eq_sum_range (fun t ↦ min t (min νPlus (Fintype.card V - 1)))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hσ.rank_apply i]
    have hi : i.val ≤ Fintype.card V - 1 := by omega
    omega
  have hr2 : ∑ y : V, min (Fintype.card V - rank ℓ y) νMinus =
      ∑ t ∈ Finset.range (Fintype.card V), min t (min νMinus (Fintype.card V - 1)) := by
    rw [← Equiv.sum_comp σ]
    have hrev : ∑ i : Fin (Fintype.card V), min (Fintype.card V - rank ℓ (σ i)) νMinus =
        ∑ i : Fin (Fintype.card V), min i.val (min νMinus (Fintype.card V - 1)) := by
      rw [← Equiv.sum_comp Fin.revPerm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hσ.rank_apply (Fin.revPerm i)]
      simp only [Fin.revPerm_apply, Fin.val_rev]
      omega
    rw [hrev, Fin.sum_univ_eq_sum_range (fun t ↦ min t (min νMinus (Fintype.card V - 1)))]
  have heqSum : ∑ t ∈ Finset.range (Fintype.card V), min t (min νPlus (Fintype.card V - 1)) =
      ∑ t ∈ Finset.range (Fintype.card V), min t (min νMinus (Fintype.card V - 1)) := by
    rw [← hr1, ← hr2, ← hsum1, hsum2]
  by_cases hn : Fintype.card V = 0
  · simp [hn]
  · set a := min νPlus (Fintype.card V - 1)
    set b := min νMinus (Fintype.card V - 1)
    rcases lt_trichotomy a b with hab | hab | hba
    · exfalso
      have hbn : b < Fintype.card V := by omega
      exact ne_of_lt (sum_min_range_strictMono hab hbn) heqSum
    · exact hab
    · exfalso
      have han : a < Fintype.card V := by omega
      exact ne_of_gt (sum_min_range_strictMono hba han) heqSum

/-- When `νPlus + νMinus < |V|`, any `(νPlus, νMinus)`-ambiguous graph satisfies
`νPlus = νMinus`. -/
theorem IsNuAmbiguous.nu_eq_of_add_lt {G : Digraph V} {ℓ : V → ℝ} {νPlus νMinus : ℕ}
    (hℓ : Function.Injective ℓ) (hG : IsNuAmbiguous G ℓ νPlus νMinus)
    (hlt : νPlus + νMinus < Fintype.card V) : νPlus = νMinus := by
  have hm := hG.min_nu_eq hℓ
  omega

/-- Exact simple in-degree formula for a `vec ν`-ambiguous graph (in terms of `νMinus`). -/
theorem IsNuAmbiguous.simpleInDeg_eq_sub_nuMinus {G : Digraph V} [DecidableRel G.Adj]
    {ℓ : V → ℝ} {νPlus νMinus : ℕ} (hℓ : Function.Injective ℓ)
    (hG : IsNuAmbiguous G ℓ νPlus νMinus) (x : V) :
    simpleInDeg G x = Fintype.card V - rank ℓ x - νMinus := by
  classical
  rw [simpleInDeg_eq_ncard]
  have hpart : ({y : V | ℓ x < ℓ y}) =
      ({y : V | IsSimpleEdge G y x}) ∪ ({y : V | ℓ x < ℓ y ∧ G.Adj x y}) := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_union]
    constructor
    · intro hlt
      by_cases hrev : G.Adj x y
      · exact Or.inr ⟨hlt, hrev⟩
      · have hne : y ≠ x := fun h ↦ by subst h; exact lt_irrefl _ hlt
        rcases hG.tournament.complete y x hne with hadj | hadj
        · exact Or.inl ⟨hadj, hrev⟩
        · exact absurd hadj hrev
    · rintro (hs | ⟨hlt, _⟩)
      · exact hG.simple_correct y x hs
      · exact hlt
  have hdisj : Disjoint ({y : V | IsSimpleEdge G y x}) ({y : V | ℓ x < ℓ y ∧ G.Adj x y}) := by
    rw [Set.disjoint_left]
    intro y hs hgt
    exact hs.2 hgt.2
  have hsum : ({y : V | ℓ x < ℓ y}).ncard =
      ({y : V | IsSimpleEdge G y x}).ncard + ({y : V | ℓ x < ℓ y ∧ G.Adj x y}).ncard := by
    rw [hpart, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)]
  rw [ncard_gt_eq_card_sub_rank hℓ x, hG.twoCycle_gt_card x] at hsum
  omega

/-- Exact simple in-degree formula for a `vec ν`-ambiguous graph (in terms of `νPlus`, matching
`main.tex:354` via `min_nu_eq`). -/
theorem IsNuAmbiguous.simpleInDeg_eq {G : Digraph V} [DecidableRel G.Adj]
    {ℓ : V → ℝ} {νPlus νMinus : ℕ} (hℓ : Function.Injective ℓ)
    (hG : IsNuAmbiguous G ℓ νPlus νMinus) (x : V) :
    simpleInDeg G x = Fintype.card V - rank ℓ x - νPlus := by
  rw [hG.simpleInDeg_eq_sub_nuMinus hℓ x]
  have hm := hG.min_nu_eq hℓ
  have h1 := rank_pos ℓ x
  have h2 := rank_le_card ℓ x
  omega

/-- Exact simple out-degree formula for a `vec ν`-ambiguous graph (in terms of `νPlus`). -/
theorem IsNuAmbiguous.simpleOutDeg_eq_sub_nuPlus {G : Digraph V} [DecidableRel G.Adj]
    {ℓ : V → ℝ} {νPlus νMinus : ℕ} (hG : IsNuAmbiguous G ℓ νPlus νMinus) (x : V) :
    simpleOutDeg G x = rank ℓ x - 1 - νPlus := by
  classical
  rw [simpleOutDeg_eq_ncard]
  have hpart : ({y : V | ℓ y < ℓ x}) =
      ({y : V | IsSimpleEdge G x y}) ∪ ({y : V | ℓ y < ℓ x ∧ G.Adj y x}) := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_union]
    constructor
    · intro hlt
      by_cases hrev : G.Adj y x
      · exact Or.inr ⟨hlt, hrev⟩
      · have hne : x ≠ y := fun h ↦ by subst h; exact lt_irrefl _ hlt
        rcases hG.tournament.complete x y hne with hadj | hadj
        · exact Or.inl ⟨hadj, hrev⟩
        · exact absurd hadj hrev
    · rintro (hs | ⟨hlt, _⟩)
      · exact hG.simple_correct x y hs
      · exact hlt
  have hdisj : Disjoint ({y : V | IsSimpleEdge G x y}) ({y : V | ℓ y < ℓ x ∧ G.Adj y x}) := by
    rw [Set.disjoint_left]
    intro y hs hlt
    exact hs.2 hlt.2
  have hsum : ({y : V | ℓ y < ℓ x}).ncard =
      ({y : V | IsSimpleEdge G x y}).ncard + ({y : V | ℓ y < ℓ x ∧ G.Adj y x}).ncard := by
    rw [hpart, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)]
  rw [ncard_lt_eq_rank_sub_one ℓ x, hG.twoCycle_lt_card x] at hsum
  omega

/-- Exact simple out-degree formula for a `vec ν`-ambiguous graph (in terms of `νMinus`, matching
`main.tex:355` via `min_nu_eq`). -/
theorem IsNuAmbiguous.simpleOutDeg_eq {G : Digraph V} [DecidableRel G.Adj]
    {ℓ : V → ℝ} {νPlus νMinus : ℕ} (hℓ : Function.Injective ℓ)
    (hG : IsNuAmbiguous G ℓ νPlus νMinus) (x : V) :
    simpleOutDeg G x = rank ℓ x - 1 - νMinus := by
  rw [hG.simpleOutDeg_eq_sub_nuPlus x]
  have hm := hG.min_nu_eq hℓ
  have h1 := rank_pos ℓ x
  have h2 := rank_le_card ℓ x
  omega

end NuAmbiguous

section Switching

variable {V : Type*}

/-- `ObtainedBySwitching H G k` holds when `G` is constructed from a complete tournament `H` by
changing exactly `k` two-cycles of `H` into simple edges (in either direction), leaving all
existing simple edges unchanged (Section 2, Definition 2.3, `main.tex:225-228`). -/
structure ObtainedBySwitching (H G : Digraph V) (k : ℕ) : Prop where
  /-- The base graph `H` is a complete tournament. -/
  tournament_base : IsCompleteTournament H
  /-- The resulting graph `G` is a complete tournament. -/
  tournament_target : IsCompleteTournament G
  /-- Every directed edge of `G` is also a directed edge of `H` (only two-cycles lose one
  direction). -/
  le_adj : ∀ x y : V, G.Adj x y → H.Adj x y
  /-- Exactly `k` two-cycles of `H` became simple edges of `G`. -/
  switched_card : ({p : V × V | IsTwoCycle H p.1 p.2 ∧ IsSimpleEdge G p.1 p.2}).ncard = k

/-- Every simple edge of `H` remains a simple edge of `G`. -/
theorem ObtainedBySwitching.simple_of_base {H G : Digraph V} {k : ℕ}
    (h : ObtainedBySwitching H G k) {x y : V} (hs : IsSimpleEdge H x y) :
    IsSimpleEdge G x y := by
  have hnotrev : ¬G.Adj y x := fun hgyx ↦ hs.2 (h.le_adj y x hgyx)
  rcases h.tournament_target.complete x y hs.ne with hxy | hyx
  · exact ⟨hxy, hnotrev⟩
  · exact absurd hyx hnotrev

/-- Every simple edge of `G` is either already a simple edge of `H` or came from a two-cycle of
`H`. -/
theorem ObtainedBySwitching.simple_iff {H G : Digraph V} {k : ℕ}
    (h : ObtainedBySwitching H G k) (x y : V) :
    IsSimpleEdge G x y ↔ IsSimpleEdge H x y ∨ (IsTwoCycle H x y ∧ IsSimpleEdge G x y) := by
  constructor
  · intro hs
    by_cases hrev : H.Adj y x
    · exact Or.inr ⟨⟨hs.ne, h.le_adj x y hs.1, hrev⟩, hs⟩
    · exact Or.inl ⟨h.le_adj x y hs.1, hrev⟩
  · rintro (hs | ⟨_, hs⟩)
    · exact h.simple_of_base hs
    · exact hs

/-- Switching two-cycles to simple edges never decreases `simpleInDeg`, and increases it by the
number of switched edges pointing into `x`. -/
theorem ObtainedBySwitching.simpleInDeg_eq_add [Fintype V] {H G : Digraph V} [DecidableRel H.Adj]
    [DecidableRel G.Adj] {k : ℕ} (h : ObtainedBySwitching H G k) (x : V) :
    simpleInDeg G x = simpleInDeg H x +
      ({y : V | IsTwoCycle H y x ∧ IsSimpleEdge G y x}).ncard := by
  classical
  rw [simpleInDeg_eq_ncard, simpleInDeg_eq_ncard]
  have hunion : {y : V | IsSimpleEdge G y x} =
      {y : V | IsSimpleEdge H y x} ∪ {y : V | IsTwoCycle H y x ∧ IsSimpleEdge G y x} := by
    ext y
    exact h.simple_iff y x
  have hdisj : Disjoint {y : V | IsSimpleEdge H y x}
      {y : V | IsTwoCycle H y x ∧ IsSimpleEdge G y x} := by
    rw [Set.disjoint_left]
    intro y hs htc
    exact htc.1.not_isSimpleEdge hs
  rw [hunion, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)]

/-- Switching two-cycles to simple edges never decreases `simpleOutDeg`, and increases it by the
number of switched edges pointing out of `x`. -/
theorem ObtainedBySwitching.simpleOutDeg_eq_add [Fintype V] {H G : Digraph V} [DecidableRel H.Adj]
    [DecidableRel G.Adj] {k : ℕ} (h : ObtainedBySwitching H G k) (x : V) :
    simpleOutDeg G x = simpleOutDeg H x +
      ({y : V | IsTwoCycle H x y ∧ IsSimpleEdge G x y}).ncard := by
  classical
  rw [simpleOutDeg_eq_ncard, simpleOutDeg_eq_ncard]
  have hunion : {y : V | IsSimpleEdge G x y} =
      {y : V | IsSimpleEdge H x y} ∪ {y : V | IsTwoCycle H x y ∧ IsSimpleEdge G x y} := by
    ext y
    exact h.simple_iff x y
  have hdisj : Disjoint {y : V | IsSimpleEdge H x y}
      {y : V | IsTwoCycle H x y ∧ IsSimpleEdge G x y} := by
    rw [Set.disjoint_left]
    intro y hs htc
    exact htc.1.not_isSimpleEdge hs
  rw [hunion, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)]

/-- Monotonicity of `simpleInDeg` under switching two-cycles to simple edges. -/
theorem ObtainedBySwitching.simpleInDeg_le [Fintype V] {H G : Digraph V} [DecidableRel H.Adj]
    [DecidableRel G.Adj] {k : ℕ} (h : ObtainedBySwitching H G k) (x : V) :
    simpleInDeg H x ≤ simpleInDeg G x := by
  rw [h.simpleInDeg_eq_add x]
  exact Nat.le_add_right _ _

/-- Monotonicity of `simpleOutDeg` under switching two-cycles to simple edges. -/
theorem ObtainedBySwitching.simpleOutDeg_le [Fintype V] {H G : Digraph V} [DecidableRel H.Adj]
    [DecidableRel G.Adj] {k : ℕ} (h : ObtainedBySwitching H G k) (x : V) :
    simpleOutDeg H x ≤ simpleOutDeg G x := by
  rw [h.simpleOutDeg_eq_add x]
  exact Nat.le_add_right _ _

/-- The sum of simple in-degree increases across all vertices equals `k`. -/
theorem ObtainedBySwitching.sum_simpleInDeg_sub [Fintype V] {H G : Digraph V} [DecidableRel H.Adj]
    [DecidableRel G.Adj] {k : ℕ} (h : ObtainedBySwitching H G k) :
    ∑ x : V, (simpleInDeg G x - simpleInDeg H x) = k := by
  classical
  have hterm : ∀ x : V, simpleInDeg G x - simpleInDeg H x =
      (Finset.univ.filter fun y : V ↦ IsTwoCycle H y x ∧ IsSimpleEdge G y x).card := by
    intro x
    rw [h.simpleInDeg_eq_add x, Nat.add_sub_cancel_left, ncard_setOf_eq_card_filter]
  simp_rw [hterm]
  rw [← h.switched_card, ncard_setOf_eq_card_filter, Finset.card_filter,
    Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.card_filter]

/-- The sum of simple out-degree increases across all vertices equals `k`. -/
theorem ObtainedBySwitching.sum_simpleOutDeg_sub [Fintype V] {H G : Digraph V} [DecidableRel H.Adj]
    [DecidableRel G.Adj] {k : ℕ} (h : ObtainedBySwitching H G k) :
    ∑ x : V, (simpleOutDeg G x - simpleOutDeg H x) = k := by
  classical
  have hterm : ∀ x : V, simpleOutDeg G x - simpleOutDeg H x =
      (Finset.univ.filter fun y : V ↦ IsTwoCycle H x y ∧ IsSimpleEdge G x y).card := by
    intro x
    rw [h.simpleOutDeg_eq_add x, Nat.add_sub_cancel_left, ncard_setOf_eq_card_filter]
  simp_rw [hterm]
  rw [← h.switched_card, ncard_setOf_eq_card_filter, Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.card_filter]

/-- Pullback along an equivalence preserves `ObtainedBySwitching`. -/
theorem ObtainedBySwitching.comap {W : Type*} (e : W ≃ V) {H G : Digraph V} {k : ℕ}
    (h : ObtainedBySwitching H G k) :
    ObtainedBySwitching (comapDigraph e H) (comapDigraph e G) k where
  tournament_base := h.tournament_base.comap e
  tournament_target := h.tournament_target.comap e
  le_adj x y hadj := h.le_adj (e x) (e y) hadj
  switched_card := by
    rw [← h.switched_card]
    let pe : W × W ≃ V × V := Equiv.prodCongr e e
    have hbij : pe '' {p : W × W | IsTwoCycle (comapDigraph e H) p.1 p.2 ∧
        IsSimpleEdge (comapDigraph e G) p.1 p.2} =
        {q : V × V | IsTwoCycle H q.1 q.2 ∧ IsSimpleEdge G q.1 q.2} := by
      ext ⟨u, v⟩
      simp only [Set.mem_image, Set.mem_ofPred_eq, Prod.exists, pe, Equiv.prodCongr_apply,
        Prod.map_apply, Prod.mk.injEq]
      constructor
      · rintro ⟨a, b, ⟨⟨hne, h1, h2⟩, hs⟩, rfl, rfl⟩
        exact ⟨⟨fun h ↦ hne (e.injective h), h1, h2⟩, hs⟩
      · rintro ⟨⟨hne, h1, h2⟩, hs⟩
        refine ⟨e.symm u, e.symm v, ⟨⟨?_, ?_, ?_⟩, ?_⟩, e.apply_symm_apply u,
          e.apply_symm_apply v⟩
        · intro h; exact hne (by simpa using congrArg e h)
        · simpa using h1
        · simpa using h2
        · simpa [IsSimpleEdge] using hs
    rw [← hbij, Set.ncard_image_of_injective _ pe.injective]

/-- Reflexivity: any complete tournament is obtained from itself by switching 0 two-cycles. -/
theorem ObtainedBySwitching.refl {G : Digraph V} (hG : IsCompleteTournament G) :
    ObtainedBySwitching G G 0 where
  tournament_base := hG
  tournament_target := hG
  le_adj _ _ h := h
  switched_card := by
    have hemp : {p : V × V | IsTwoCycle G p.1 p.2 ∧ IsSimpleEdge G p.1 p.2} = ∅ := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro htc hs
      exact htc.not_isSimpleEdge hs
    rw [hemp, Set.ncard_empty]

/-- A tournament graph `G` has `k` ambiguous simple edges (relative to `(νPlus, νMinus)` and `ℓ`)
iff it is constructed from some `(νPlus, νMinus)`-ambiguous graph by switching exactly `k`
two-cycles to simple edges (Section 2, Definition 2.3, `main.tex:226-228`). -/
def HasKAmbiguousSimpleEdges [Fintype V] (G : Digraph V) (ℓ : V → ℝ)
    (νPlus νMinus k : ℕ) : Prop :=
  ∃ H : Digraph V, IsNuAmbiguous H ℓ νPlus νMinus ∧ ObtainedBySwitching H G k

/-- Characterization of `HasKAmbiguousSimpleEdges`. -/
theorem hasKAmbiguousSimpleEdges_iff [Fintype V] (G : Digraph V) (ℓ : V → ℝ)
    (νPlus νMinus k : ℕ) :
    HasKAmbiguousSimpleEdges G ℓ νPlus νMinus k ↔
      ∃ H : Digraph V, IsNuAmbiguous H ℓ νPlus νMinus ∧ ObtainedBySwitching H G k :=
  Iff.rfl

/-- Every `vec ν`-ambiguous graph has `0` ambiguous simple edges. -/
theorem HasKAmbiguousSimpleEdges.of_isNuAmbiguous [Fintype V] {G : Digraph V} {ℓ : V → ℝ}
    {νPlus νMinus : ℕ} (hG : IsNuAmbiguous G ℓ νPlus νMinus) :
    HasKAmbiguousSimpleEdges G ℓ νPlus νMinus 0 :=
  ⟨G, hG, ObtainedBySwitching.refl hG.tournament⟩

/-- Pullback along an equivalence preserves `HasKAmbiguousSimpleEdges`. -/
theorem HasKAmbiguousSimpleEdges.comap [Fintype V] {W : Type*} [Fintype W] (e : W ≃ V)
    {G : Digraph V} {ℓ : V → ℝ} {νPlus νMinus k : ℕ}
    (h : HasKAmbiguousSimpleEdges G ℓ νPlus νMinus k) :
    HasKAmbiguousSimpleEdges (comapDigraph e G) (ℓ ∘ e) νPlus νMinus k := by
  rcases h with ⟨H, hH, hsw⟩
  exact ⟨comapDigraph e H, hH.comap e, hsw.comap e⟩

/-- In a graph with `k` ambiguous simple edges, the simple in-degree of every vertex satisfies
the lower bound $d_{\mathrm{in}}(x) \ge \max\{n - \mathrm{rank}(x) - \nu_+, 0\}$
(`main.tex:288`). -/
theorem HasKAmbiguousSimpleEdges.simpleInDeg_ge [Fintype V] {G : Digraph V} [DecidableRel G.Adj]
    {ℓ : V → ℝ} {νPlus νMinus k : ℕ} (hℓ : Function.Injective ℓ)
    (hG : HasKAmbiguousSimpleEdges G ℓ νPlus νMinus k) (x : V) :
    Fintype.card V - rank ℓ x - νPlus ≤ simpleInDeg G x := by
  classical
  rcases hG with ⟨H, hH, hsw⟩
  rw [← hH.simpleInDeg_eq hℓ x]
  exact hsw.simpleInDeg_le x

/-- In a graph with `k` ambiguous simple edges, the simple out-degree of every vertex satisfies
the lower bound $d_{\mathrm{out}}(x) \ge \max\{\mathrm{rank}(x) - 1 - \nu_-, 0\}$
(`main.tex:288`). -/
theorem HasKAmbiguousSimpleEdges.simpleOutDeg_ge [Fintype V] {G : Digraph V} [DecidableRel G.Adj]
    {ℓ : V → ℝ} {νPlus νMinus k : ℕ} (hℓ : Function.Injective ℓ)
    (hG : HasKAmbiguousSimpleEdges G ℓ νPlus νMinus k) (x : V) :
    rank ℓ x - 1 - νMinus ≤ simpleOutDeg G x := by
  classical
  rcases hG with ⟨H, hH, hsw⟩
  rw [← hH.simpleOutDeg_eq hℓ x]
  exact hsw.simpleOutDeg_le x

end Switching

section CanonicalConstruction

/-- Canonical cardinal values $\ell_i = i + 1 \in \{1, \dots, n\}$ on `Fin n`. -/
def canonicalVal (n : ℕ) (i : Fin n) : ℝ :=
  (i.val : ℝ) + 1

/-- `canonicalVal n` is strictly monotone. -/
theorem canonicalVal_strictMono (n : ℕ) : StrictMono (canonicalVal n) := by
  intro i j hij
  unfold canonicalVal
  have : (i.val : ℝ) < (j.val : ℝ) := Nat.cast_lt.2 hij
  linarith

/-- `canonicalVal n` is injective. -/
theorem canonicalVal_injective (n : ℕ) : Function.Injective (canonicalVal n) :=
  (canonicalVal_strictMono n).injective

/-- Under `canonicalVal n`, element `i : Fin n` has 1-based rank `i.val + 1`. -/
theorem rank_canonicalVal (n : ℕ) (i : Fin n) : rank (canonicalVal n) i = i.val + 1 := by
  let σ : Fin (Fintype.card (Fin n)) ≃ Fin n := finCongr (Fintype.card_fin n)
  have hσ : IsGroundTruthOrdering (canonicalVal n) σ := by
    intro a b hab
    exact canonicalVal_strictMono n hab
  have h := hσ.rank_apply (σ.symm i)
  simpa [σ] using h

/-- Canonical `(ν, ν)`-ambiguous tournament graph on `Fin n`: a pair `{i, j}` has a two-cycle
iff `Nat.dist i.val j.val ≤ ν`, and otherwise has a simple edge from the larger index to the
smaller index. -/
def canonicalNuAmbiguousGraph (n ν : ℕ) : Digraph (Fin n) where
  Adj i j := i ≠ j ∧ (j < i ∨ Nat.dist i.val j.val ≤ ν)

/-- Computable decidability of adjacency for `canonicalNuAmbiguousGraph`. -/
instance instDecidableRelCanonicalNuAmbiguousGraph (n ν : ℕ) :
    DecidableRel (canonicalNuAmbiguousGraph n ν).Adj := fun i j ↦
  inferInstanceAs (Decidable (i ≠ j ∧ (j < i ∨ Nat.dist i.val j.val ≤ ν)))

/-- Adjacency characterization for `canonicalNuAmbiguousGraph`. -/
theorem canonicalNuAmbiguousGraph_adj (n ν : ℕ) (i j : Fin n) :
    (canonicalNuAmbiguousGraph n ν).Adj i j ↔ i ≠ j ∧ (j < i ∨ Nat.dist i.val j.val ≤ ν) :=
  Iff.rfl

/-- Two-cycle characterization for `canonicalNuAmbiguousGraph`. -/
theorem canonicalNuAmbiguousGraph_isTwoCycle_iff (n ν : ℕ) (i j : Fin n) :
    IsTwoCycle (canonicalNuAmbiguousGraph n ν) i j ↔ i ≠ j ∧ Nat.dist i.val j.val ≤ ν := by
  constructor
  · rintro ⟨hne, ⟨_, h1⟩, ⟨_, h2⟩⟩
    refine ⟨hne, ?_⟩
    rcases h1 with hlt | hd
    · rcases h2 with hgt | hd
      · exact absurd hlt (lt_asymm hgt)
      · rwa [Nat.dist_comm] at hd
    · exact hd
  · rintro ⟨hne, hd⟩
    refine ⟨hne, ⟨hne, Or.inr hd⟩, ⟨hne.symm, Or.inr ?_⟩⟩
    rwa [Nat.dist_comm]

/-- Simple edge characterization for `canonicalNuAmbiguousGraph`. -/
theorem canonicalNuAmbiguousGraph_isSimpleEdge_iff (n ν : ℕ) (i j : Fin n) :
    IsSimpleEdge (canonicalNuAmbiguousGraph n ν) i j ↔ j < i ∧ ν < Nat.dist i.val j.val := by
  constructor
  · rintro ⟨⟨hne, h1⟩, h2⟩
    have hnotd : ¬Nat.dist i.val j.val ≤ ν := by
      intro hd
      apply h2
      refine ⟨hne.symm, Or.inr ?_⟩
      rwa [Nat.dist_comm]
    rcases h1 with hlt | hd
    · exact ⟨hlt, Nat.lt_of_not_le hnotd⟩
    · exact absurd hd hnotd
  · rintro ⟨hlt, hd⟩
    have hne : i ≠ j := ne_of_gt hlt
    refine ⟨⟨hne, Or.inl hlt⟩, ?_⟩
    rintro ⟨_, hgt | hd'⟩
    · exact lt_asymm hlt hgt
    · rw [Nat.dist_comm] at hd'
      omega

/-- `canonicalNuAmbiguousGraph n ν` is a `(ν, ν)`-ambiguous tournament graph under
`canonicalVal n`, proving non-vacuity of `IsNuAmbiguous` for all `n` and `ν`. -/
theorem isNuAmbiguous_canonicalNuAmbiguousGraph (n ν : ℕ) :
    IsNuAmbiguous (canonicalNuAmbiguousGraph n ν) (canonicalVal n) ν ν where
  tournament := {
    loopless := fun x h ↦ h.1 rfl
    complete := fun x y hxy ↦ by
      rcases lt_or_gt_of_ne hxy with hlt | hgt
      · exact Or.inr ⟨hxy.symm, Or.inl hlt⟩
      · exact Or.inl ⟨hxy, Or.inl hgt⟩
  }
  simple_correct := fun x y hs ↦ by
    rw [canonicalNuAmbiguousGraph_isSimpleEdge_iff] at hs
    exact canonicalVal_strictMono n hs.1
  twoCycle_lt_card := fun x ↦ by
    classical
    rw [rank_canonicalVal, Nat.add_sub_cancel, ncard_setOf_eq_card_filter]
    have hset : (Finset.univ.filter fun y : Fin n ↦ canonicalVal n y < canonicalVal n x ∧
        (canonicalNuAmbiguousGraph n ν).Adj y x) =
        Finset.Ico ⟨x.val - min x.val ν, by omega⟩ x := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico,
        canonicalNuAmbiguousGraph_adj, (canonicalVal_strictMono n).lt_iff_lt,
        Fin.le_def, Fin.lt_def]
      constructor
      · rintro ⟨hyx, _, hxy | hd⟩
        · exact absurd hyx (lt_asymm hxy)
        · rw [Nat.dist_eq_sub_of_le (le_of_lt hyx)] at hd
          omega
      · rintro ⟨hle, hlt⟩
        refine ⟨hlt, ne_of_lt hlt, Or.inr ?_⟩
        rw [Nat.dist_eq_sub_of_le (le_of_lt hlt)]
        omega
    rw [hset, Fin.card_Ico]
    dsimp only
    omega
  twoCycle_gt_card := fun x ↦ by
    classical
    rw [Fintype.card_fin, rank_canonicalVal, ncard_setOf_eq_card_filter]
    have hset : (Finset.univ.filter fun y : Fin n ↦ canonicalVal n x < canonicalVal n y ∧
        (canonicalNuAmbiguousGraph n ν).Adj x y) =
        Finset.Ioc x ⟨x.val + min (n - 1 - x.val) ν, by omega⟩ := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ioc,
        canonicalNuAmbiguousGraph_adj, (canonicalVal_strictMono n).lt_iff_lt,
        Fin.le_def, Fin.lt_def]
      constructor
      · rintro ⟨hxy, _, hyx | hd⟩
        · exact absurd hxy (lt_asymm hyx)
        · rw [Nat.dist_eq_sub_of_le (le_of_lt hxy)] at hd
          omega
      · rintro ⟨hlt, hle⟩
        refine ⟨hlt, ne_of_lt hlt, Or.inr ?_⟩
        rw [Nat.dist_eq_sub_of_le (le_of_lt hlt)]
        omega
    rw [hset, Fin.card_Ioc]
    dsimp only
    omega

end CanonicalConstruction

end Papers.arxiv_2310_14113
