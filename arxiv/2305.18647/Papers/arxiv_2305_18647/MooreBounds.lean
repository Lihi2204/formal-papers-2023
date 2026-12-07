module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Greg Bodwin, "An Alternate Proof of
   Near-Optimal Light Spanners", arXiv:2305.18647, https://arxiv.org/abs/2305.18647v6, DOI:
   https://doi.org/10.46298/theoretics.25.2. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Spanner.WeightedExt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Mathlib.Combinatorics.SimpleGraph.Walk.Counting

import PaperLib.Combinatorics.GirthRamseyTheory.CycleGirth
import Papers.arxiv_2305_18647.BernoulliPowerset

/-!
# Moore Bounds and Greedy Spanner Sparsity via Edge-Simple `k`-Path Counting

This module formalizes the high-girth edge-simple `k`-path counting proof of the Moore bounds and
the resulting greedy `(2k - 1)`-spanner sparsity theorem from Greg Bodwin (`arXiv:2305.18647`):

1. **Edge-Simple `k`-Paths and Constructive Counting**: defines `IsEdgeSimpleKPath` for trails of
   length `k`, establishes finiteness and decidable enumeration (`edgeSimpleKPathCount`,
   `edgeSimpleKPathFinset`), and proves subgraph transfer identities.
2. **Unweighted Dispersion Lemma**: proves that in any graph `H` of extended girth at least
   `2 * k + 1`, at most one edge-simple `k`-path connects any endpoint pair (`s, t`), bounding
   `edgeSimpleKPathCount H k ≤ Fintype.card V ^ 2`.
3. **Unweighted Weak, Medium, and Full Counting Lemmas**: bootstraps existence of a cycle subpath
   into `H.edgeFinset.card - Fintype.card V ≤ edgeSimpleKPathCount H k` and via Bernoulli edge
   subsampling into `|V| * (d / 2) ^ k ≤ edgeSimpleKPathCount H k` when `d = |E(H)| / |V| ≥ 2`.
4. **Moore Bound and Greedy `(2k - 1)`-Spanner Sparsity**: combines the full counting lower bound
   and dispersion upper bound to prove `|E(H)| ≤ 2 * |V| ^ (1 + 1 / k)`, and applies it directly
   to the output of the greedy `(2k - 1)`-spanner algorithm along a `w`-monotone edge ordering
   (`exists_isWeightedSpanner_card_le_two_mul_rpow`).
5. **Concrete Non-Vacuity and Sharpness Witnesses**: witnesses on `cycleGraph 6`,
   `⊤ : SimpleGraph (Fin 5)`, `cycleGraph 4`, and `⊤ : SimpleGraph (Fin 4)` with `pathFourWeight`.

All results hold under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2305_18647.IsEdgeSimpleKPath`,
  `Papers.arxiv_2305_18647.edgeSimpleKPathFinset`,
  `Papers.arxiv_2305_18647.edgeSimpleKPathCount`
- `Papers.arxiv_2305_18647.eq_of_isEdgeSimpleKPath_of_egirth_ge`,
  `Papers.arxiv_2305_18647.edgeSimpleKPathCount_le_sq`
- `Papers.arxiv_2305_18647.exists_isEdgeSimpleKPath_of_card_le_edges`,
  `Papers.arxiv_2305_18647.sub_card_le_edgeSimpleKPathCount`,
  `Papers.arxiv_2305_18647.sub_card_le_cast_edgeSimpleKPathCount`,
  `Papers.arxiv_2305_18647.unweighted_full_counting_lemma`
- `Papers.arxiv_2305_18647.card_edgeFinset_le_two_mul_rpow_of_egirth_ge`,
  `Papers.arxiv_2305_18647.exists_isWeightedSpanner_card_le_two_mul_rpow`
- `Papers.arxiv_2305_18647.cycleGraph_six_moore_witness`,
  `Papers.arxiv_2305_18647.top_fin_five_full_counting_witness`,
  `Papers.arxiv_2305_18647.exists_ne_isEdgeSimpleKPath_cycleGraph_four`

## Source correspondence

Corresponds to `final-theoretics.tex`, Section 1 and Section 2:
- Greedy `(2k - 1)`-Spanner Sparsity Theorem (`\label{thm:sotasparse}`, lines 207–210; Algorithm
  `\label{alg:greedy}`, lines 340–360): `exists_isWeightedSpanner_card_le_two_mul_rpow`.
- Moore Bounds (lines 361–363, 419–429): `card_edgeFinset_le_two_mul_rpow_of_egirth_ge`.
- Unweighted Dispersion Lemma (lines 369–378): `eq_of_isEdgeSimpleKPath_of_egirth_ge`,
  `edgeSimpleKPathCount_le_sq`.
- Unweighted Weak Counting Lemma (lines 382–389): `exists_isEdgeSimpleKPath_of_card_le_edges`.
- Unweighted Medium Counting Lemma (lines 392–398): `sub_card_le_edgeSimpleKPathCount`,
  `sub_card_le_cast_edgeSimpleKPathCount`.
- Unweighted Full Counting Lemma (`\label{lem:moorefc}`, lines 400–417):
  `unweighted_full_counting_lemma`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_18647

open SimpleGraph
open scoped BigOperators

/-! ### 1. Edge-Simple `k`-Paths and Constructive Counting -/

section EdgeSimpleKPath

variable {V : Type*}

/-- Local decidability of `SimpleGraph.Walk.IsTrail` when vertex equality is decidable. -/
local instance instDecidableIsTrail [DecidableEq V] {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) : Decidable p.IsTrail :=
  decidable_of_iff _ p.isTrail_def.symm

/-- An *edge-simple `k`-path* in a simple graph is a trail of length `k`. -/
def IsEdgeSimpleKPath {G : SimpleGraph V} {u v : V} (k : ℕ) (p : G.Walk u v) : Prop :=
  p.IsTrail ∧ p.length = k

/-- Definitional unfolding of `IsEdgeSimpleKPath`. -/
theorem isEdgeSimpleKPath_def {G : SimpleGraph V} {u v : V} (k : ℕ) (p : G.Walk u v) :
    IsEdgeSimpleKPath k p = (p.IsTrail ∧ p.length = k) := by rfl

/-- Characterization of `IsEdgeSimpleKPath` as a trail of length `k`. -/
@[simp, grind =] theorem isEdgeSimpleKPath_iff {G : SimpleGraph V} {u v : V} {k : ℕ}
    {p : G.Walk u v} : IsEdgeSimpleKPath k p ↔ p.IsTrail ∧ p.length = k := by rfl

/-- Decidability of `IsEdgeSimpleKPath` when vertex equality is decidable. -/
instance instDecidableIsEdgeSimpleKPath [DecidableEq V] {G : SimpleGraph V} {u v : V}
    (k : ℕ) (p : G.Walk u v) : Decidable (IsEdgeSimpleKPath k p) :=
  decidable_of_iff _ isEdgeSimpleKPath_iff.symm

/-- Every edge-simple `k`-path is a trail. -/
theorem IsEdgeSimpleKPath.isTrail {G : SimpleGraph V} {u v : V} {k : ℕ} {p : G.Walk u v}
    (hp : IsEdgeSimpleKPath k p) : p.IsTrail := hp.1

/-- Every edge-simple `k`-path has walk length `k`. -/
theorem IsEdgeSimpleKPath.length_eq {G : SimpleGraph V} {u v : V} {k : ℕ} {p : G.Walk u v}
    (hp : IsEdgeSimpleKPath k p) : p.length = k := hp.2

/-- The edge `Finset` of an edge-simple `k`-path has cardinality `k`. -/
theorem IsEdgeSimpleKPath.card_edges_toFinset [DecidableEq V] {G : SimpleGraph V} {u v : V}
    {k : ℕ} {p : G.Walk u v} (hp : IsEdgeSimpleKPath k p) :
    p.edges.toFinset.card = k := by
  rw [List.toFinset_card_of_nodup hp.isTrail.edges_nodup, p.length_edges, hp.length_eq]

private lemma mapLe_injective {H G : SimpleGraph V} (h : H ≤ G) {u v : V} :
    Function.Injective (fun p : H.Walk u v ↦ p.mapLe h) :=
  Walk.map_injective_of_injective Function.injective_id u v

/-- Forward lift of an edge-simple `k`-path along `H ≤ G`. -/
theorem IsEdgeSimpleKPath.mapLe {H G : SimpleGraph V} (h : H ≤ G) {u v : V} {k : ℕ}
    {p : H.Walk u v} (hp : IsEdgeSimpleKPath k p) : IsEdgeSimpleKPath k (p.mapLe h) :=
  ⟨hp.isTrail.mapLe h, by rw [p.length_mapLe h, hp.length_eq]⟩

theorem isEdgeSimpleKPath_mapLe {H G : SimpleGraph V} (h : H ≤ G) {u v : V} {k : ℕ}
    {p : H.Walk u v} : IsEdgeSimpleKPath k (p.mapLe h) ↔ IsEdgeSimpleKPath k p := by simp

/-- Reverse transfer of an edge-simple `k`-path to any graph `H` containing all its edges. -/
theorem IsEdgeSimpleKPath.transfer {G H : SimpleGraph V} {u v : V} {k : ℕ} {p : G.Walk u v}
    (hp : IsEdgeSimpleKPath k p) (h : ∀ e, e ∈ p.edges → e ∈ H.edgeSet) :
    IsEdgeSimpleKPath k (p.transfer H h) :=
  ⟨hp.isTrail.transfer h, by rw [p.length_transfer h, hp.length_eq]⟩

theorem isEdgeSimpleKPath_transfer {G H : SimpleGraph V} {u v : V} {k : ℕ} {p : G.Walk u v}
    (h : ∀ e, e ∈ p.edges → e ∈ H.edgeSet) :
    IsEdgeSimpleKPath k (p.transfer H h) ↔ IsEdgeSimpleKPath k p := by simp

private lemma mapLe_transfer {G H : SimpleGraph V} (hHG : H ≤ G) {u v : V} (p : G.Walk u v)
    (hp : ∀ e, e ∈ p.edges → e ∈ H.edgeSet) : (p.transfer H hp).mapLe hHG = p := by
  induction p with
  | nil => rfl
  | cons _ q ih => simp only [Walk.transfer, Walk.mapLe]; exact congrArg _ (ih _)

private lemma transfer_mapLe {H G : SimpleGraph V} (hHG : H ≤ G) {u v : V} (q : H.Walk u v)
    (hq : ∀ e, e ∈ (q.mapLe hHG).edges → e ∈ H.edgeSet) :
    (q.mapLe hHG).transfer H hq = q :=
  mapLe_injective hHG (mapLe_transfer hHG (q.mapLe hHG) hq)

/-! ### 2. Counting API for Edge-Simple `k`-Paths -/

local instance instFiniteSubtypeWalkLength [Finite V] (H : SimpleGraph V) (u v : V)
    (k : ℕ) : Finite {p : H.Walk u v // p.length = k} := by
  induction k generalizing u with
  | zero =>
    refine @Finite.of_subsingleton _ ⟨fun ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩ ↦ Subtype.ext ?_⟩
    have huv : u = v := p₁.eq_of_length_eq_zero hp₁; subst huv
    exact (Walk.eq_nil_iff_nil.mpr (Walk.length_eq_zero_iff.mp hp₁)).trans
      (Walk.eq_nil_iff_nil.mpr (Walk.length_eq_zero_iff.mp hp₂)).symm
  | succ k ih =>
    let step : {p : H.Walk u v // p.length = k + 1} →
        Σ w : V, {q : H.Walk w v // q.length = k} :=
      fun ⟨p, hp⟩ ↦ match p, hp with | .cons (v := w) _ q, hp => ⟨w, ⟨q, Nat.succ.inj hp⟩⟩
    refine Finite.of_injective step fun ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩ h_eq ↦ ?_
    cases p₁ with
    | nil => cases hp₁
    | cons _ q₁ =>
      cases p₂ with
      | nil => cases hp₂
      | cons _ q₂ =>
        dsimp only [step] at h_eq; injection h_eq with hw hq; subst hw
        have hq_eq : q₁ = q₂ := congrArg Subtype.val (eq_of_heq hq)
        subst hq_eq; rfl

/-- On a finite vertex type `V`, the subtype of all directed edge-simple `k`-paths in `H` is
finite. -/
instance instFiniteEdgeSimpleKPathSigma [Finite V] (H : SimpleGraph V) (k : ℕ) :
    Finite {x : Σ u v : V, H.Walk u v // IsEdgeSimpleKPath k x.2.2} := by
  refine Finite.of_injective
    (fun x : {x : Σ u v : V, H.Walk u v // IsEdgeSimpleKPath k x.2.2} ↦
      (⟨x.1.1, x.1.2.1, ⟨x.1.2.2, x.2.length_eq⟩⟩ :
        Σ (u : V) (v : V), {p : H.Walk u v // p.length = k}))
    fun ⟨⟨u₁, v₁, p₁⟩, _⟩ ⟨⟨u₂, v₂, p₂⟩, _⟩ h ↦ ?_
  injection h with hu hrest; subst hu
  injection hrest with hv hp; subst hv
  have hp' : p₁ = p₂ := congrArg Subtype.val (eq_of_heq hp)
  subst hp'; rfl

/-- Total number of directed edge-simple `k`-paths `(u, v, p)` in a simple graph `H` (equal to `0`
if infinitely many exist). -/
noncomputable def edgeSimpleKPathCount (H : SimpleGraph V) (k : ℕ) : ℕ :=
  Nat.card {x : Σ u v : V, H.Walk u v // IsEdgeSimpleKPath k x.2.2}

/-- Definitional unfolding of `edgeSimpleKPathCount`. -/
theorem edgeSimpleKPathCount_def (H : SimpleGraph V) (k : ℕ) :
    edgeSimpleKPathCount H k =
      Nat.card {x : Σ u v : V, H.Walk u v // IsEdgeSimpleKPath k x.2.2} := by rfl

/-- The `Finset` of all directed edge-simple `k`-paths `(u, v, p)` in a finite decidable simple
graph `H`. -/
def edgeSimpleKPathFinset [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (k : ℕ) : Finset (Σ u v : V, H.Walk u v) :=
  Finset.univ.sigma fun u ↦ Finset.univ.sigma fun v ↦
    (H.finsetWalkLength k u v).filter fun p ↦ p.IsTrail

@[simp, grind =] theorem mem_edgeSimpleKPathFinset [Fintype V] [DecidableEq V] {H : SimpleGraph V}
    [DecidableRel H.Adj] {k : ℕ} {x : Σ u v : V, H.Walk u v} :
    x ∈ edgeSimpleKPathFinset H k ↔ IsEdgeSimpleKPath k x.2.2 := by
  rcases x with ⟨u, v, p⟩
  simp [edgeSimpleKPathFinset, mem_finsetWalkLength_iff, and_comm]

/-- `edgeSimpleKPathCount H k` equals the cardinality of `edgeSimpleKPathFinset H k`. -/
@[simp, grind =] theorem card_edgeSimpleKPathFinset [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (k : ℕ) :
    (edgeSimpleKPathFinset H k).card = edgeSimpleKPathCount H k := by
  have h_eqv : {x // x ∈ edgeSimpleKPathFinset H k} ≃
      {x : Σ u v : V, H.Walk u v // IsEdgeSimpleKPath k x.2.2} :=
    Equiv.subtypeEquivRight fun _ ↦ mem_edgeSimpleKPathFinset
  rw [edgeSimpleKPathCount, ← Nat.card_congr h_eqv, Nat.card_eq_fintype_card, Fintype.card_coe]

/-- Subgraph lift of bundled directed edge-simple `k`-paths along `H ≤ G`. -/
def edgeSimpleKPathMapLe {H G : SimpleGraph V} (h : H ≤ G) {k : ℕ}
    (x : {x : Σ u v : V, H.Walk u v // IsEdgeSimpleKPath k x.2.2}) :
    {y : Σ u v : V, G.Walk u v // IsEdgeSimpleKPath k y.2.2} :=
  ⟨⟨x.1.1, x.1.2.1, x.1.2.2.mapLe h⟩, x.2.mapLe h⟩

theorem edgeSimpleKPathMapLe_def {H G : SimpleGraph V} (h : H ≤ G) {k : ℕ}
    (x : {x : Σ u v : V, H.Walk u v // IsEdgeSimpleKPath k x.2.2}) :
    edgeSimpleKPathMapLe h x = ⟨⟨x.1.1, x.1.2.1, x.1.2.2.mapLe h⟩, x.2.mapLe h⟩ := by rfl

@[simp, grind =] theorem edgeSimpleKPathMapLe_val {H G : SimpleGraph V} (h : H ≤ G) {k : ℕ}
    (x : {x : Σ u v : V, H.Walk u v // IsEdgeSimpleKPath k x.2.2}) :
    (edgeSimpleKPathMapLe h x).1 = ⟨x.1.1, x.1.2.1, x.1.2.2.mapLe h⟩ := by rfl

/-- Lifting bundled edge-simple `k`-paths along `H ≤ G` is injective. -/
theorem edgeSimpleKPathMapLe_injective {H G : SimpleGraph V} (h : H ≤ G)
    {k : ℕ} : Function.Injective (edgeSimpleKPathMapLe h (k := k)) := by
  rintro ⟨⟨u₁, v₁, p₁⟩, _⟩ ⟨⟨u₂, v₂, p₂⟩, _⟩ h_eq
  dsimp only [edgeSimpleKPathMapLe] at h_eq
  injection h_eq with hsig
  injection hsig with hu hrest; subst hu
  injection hrest with hv hp; subst hv
  have hp' : p₁ = p₂ := mapLe_injective h (eq_of_heq hp)
  subst hp'; rfl

/-- Monotonicity of `edgeSimpleKPathCount` with respect to `H ≤ G`. -/
theorem edgeSimpleKPathCount_mono [Finite V] {H G : SimpleGraph V} (h : H ≤ G)
    (k : ℕ) : edgeSimpleKPathCount H k ≤ edgeSimpleKPathCount G k :=
  Nat.card_le_card_of_injective (edgeSimpleKPathMapLe h) (edgeSimpleKPathMapLe_injective h)

/-- For any edge subset `S ⊆ H.edgeFinset`, the number of edge-simple `k`-paths in
`SimpleGraph.fromEdgeSet (S : Set (Sym2 V))` equals the number of edge-simple `k`-paths in `H`
whose edge `Finset` is contained in `S`. -/
theorem edgeSimpleKPathCount_fromEdgeSet_eq_card_filter [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] [Fintype H.edgeSet]
    {S : Finset (Sym2 V)} (hS : S ⊆ H.edgeFinset) (k : ℕ) :
    edgeSimpleKPathCount (SimpleGraph.fromEdgeSet (S : Set (Sym2 V))) k =
      ((edgeSimpleKPathFinset H k).filter (fun x ↦ x.2.2.edges.toFinset ⊆ S)).card := by
  let H' : SimpleGraph V := SimpleGraph.fromEdgeSet (S : Set (Sym2 V))
  have hH'_le : H' ≤ H := H.fromEdgeSet_le.mpr fun e he ↦ mem_edgeFinset.mp (hS he.1)
  have hH'_edge : ∀ {e : Sym2 V}, e ∈ S → e ∈ H'.edgeSet := fun he ↦ by
    rw [edgeSet_fromEdgeSet, Set.mem_sdiff, Finset.mem_coe, Sym2.mem_diagSet]
    exact ⟨he, H.not_isDiag_of_mem_edgeSet (mem_edgeFinset.mp (hS he))⟩
  have h_equiv : {y : Σ u v : V, H'.Walk u v // IsEdgeSimpleKPath k y.2.2} ≃
      {x // x ∈ (edgeSimpleKPathFinset H k).filter (fun x ↦ x.2.2.edges.toFinset ⊆ S)} :=
    { toFun := fun ⟨⟨u, v, q⟩, hq⟩ ↦
        ⟨⟨u, v, q.mapLe hH'_le⟩, Finset.mem_filter.mpr ⟨mem_edgeSimpleKPathFinset.mpr
          (hq.mapLe hH'_le), fun e he ↦ by
            have he' : e ∈ q.edges := by
              simpa [q.edges_mapLe_eq_edges hH'_le] using List.mem_toFinset.mp he
            have hmem : e ∈ H'.edgeSet := q.edges_subset_edgeSet he'
            rw [edgeSet_fromEdgeSet, Set.mem_sdiff, Finset.mem_coe] at hmem
            exact hmem.1⟩⟩
      invFun := fun ⟨⟨u, v, p⟩, hp⟩ ↦
        have hp_filt := Finset.mem_filter.mp hp
        have hp_sub : ∀ e, e ∈ p.edges → e ∈ H'.edgeSet := fun e he ↦
          hH'_edge (hp_filt.2 (List.mem_toFinset.mpr he))
        ⟨⟨u, v, p.transfer H' hp_sub⟩,
          (mem_edgeSimpleKPathFinset.mp hp_filt.1).transfer hp_sub⟩
      left_inv := fun ⟨⟨u, v, q⟩, _⟩ ↦ by
        ext1
        exact Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq
          (transfer_mapLe hH'_le q _))))
      right_inv := fun ⟨⟨u, v, p⟩, _⟩ ↦ by
        ext1
        exact Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq
          (mapLe_transfer hH'_le p _)))) }
  rw [edgeSimpleKPathCount, Nat.card_congr h_equiv, Nat.card_eq_fintype_card, Fintype.card_coe]

end EdgeSimpleKPath

/-! ### 3. Unweighted Dispersion Lemma -/

section Dispersion

variable {V : Type*}

private lemma eq_of_isTrail_of_length_add_lt_egirth {H : SimpleGraph V} {s t : V}
    {p₁ p₂ : H.Walk s t} (ht₁ : p₁.IsTrail) (ht₂ : p₂.IsTrail)
    (hlen : ((p₁.length + p₂.length : ℕ) : ℕ∞) < H.egirth) : p₁ = p₂ := by
  classical
  induction p₁ with
  | nil =>
    by_contra hne
    exact not_lt_of_ge (Walk.IsCircuit.egirth_le_length ⟨ht₂, Ne.symm hne⟩) (by simpa using hlen)
  | @cons s u₁ t h₁ q₁ ih =>
    cases p₂ with
    | nil =>
      exact False.elim (not_lt_of_ge
        (Walk.IsCircuit.egirth_le_length ⟨ht₁, by simp⟩) (by simpa using hlen))
    | @cons _ u₂ _ h₂ q₂ =>
      obtain ⟨hq₁, he₁⟩ := (Walk.isTrail_cons h₁ q₁).mp ht₁
      by_cases hu : u₁ = u₂
      · subst hu
        refine congrArg (Walk.cons h₁) (ih hq₁ ((Walk.isTrail_cons h₂ q₂).mp ht₂).1 ?_)
        refine lt_of_lt_of_le ?_ hlen.le
        simp only [Walk.length_cons]
        exact_mod_cast (by omega : q₁.length + q₂.length < (q₁.length + 1) + (q₂.length + 1))
      · exfalso
        by_cases hmem : s(s, u₁) ∈ (Walk.cons h₂ q₂).edges
        · simp only [Walk.edges_cons, List.mem_cons] at hmem
          have hne_edge : s(s, u₁) ≠ s(s, u₂) := by
            rw [ne_eq, Sym2.eq_iff]
            rintro (⟨-, rfl⟩ | ⟨rfl, -⟩)
            · exact hu rfl
            · exact h₂.ne rfl
          have hs_supp : s ∈ q₂.support :=
            q₂.fst_mem_support_of_mem_edges (hmem.resolve_left hne_edge)
          let c : H.Walk s s := Walk.cons h₂ (q₂.takeUntil s hs_supp)
          have hc_append : c.append (q₂.dropUntil s hs_supp) = Walk.cons h₂ q₂ := by
            simp [c, Walk.take_spec q₂ hs_supp]
          have hc_circ : c.IsCircuit := ⟨(hc_append.symm ▸ ht₂).of_append_left, by simp [c]⟩
          have hc_len : c.length ≤ (Walk.cons h₁ q₁).length + (Walk.cons h₂ q₂).length := by
            have hsum := congrArg Walk.length hc_append
            rw [Walk.length_append] at hsum; omega
          exact not_lt_of_ge (hc_circ.egirth_le_length.trans (Nat.cast_le.mpr hc_len)) hlen
        · let w : H.Walk u₁ s := (q₁.append (Walk.cons h₂ q₂).reverse).bypass
          have hw_not_mem : s(s, u₁) ∉ w.edges := fun hw_e ↦ by
            have hsub := (q₁.append (Walk.cons h₂ q₂).reverse).edges_bypass_subset_edges hw_e
            rw [Walk.edges_append, Walk.edges_reverse, List.mem_append, List.mem_reverse] at hsub
            exact hsub.elim he₁ hmem
          have hcyc : (Walk.cons h₁ w).IsCycle :=
            (Walk.cons_isCycle_iff w h₁).mpr ⟨Walk.bypass_isPath _, hw_not_mem⟩
          have hcyc_len : (Walk.cons h₁ w).length ≤
              (Walk.cons h₁ q₁).length + (Walk.cons h₂ q₂).length := by
            have hbp : w.length ≤ (q₁.append (Walk.cons h₂ q₂).reverse).length :=
              Walk.length_bypass_le_length _
            rw [Walk.length_append, Walk.length_reverse] at hbp
            simp only [Walk.length_cons] at hbp ⊢; omega
          exact not_lt_of_ge (hcyc.egirth_le_length.trans (Nat.cast_le.mpr hcyc_len)) hlen

/-- **Unweighted Dispersion Lemma**: in a simple graph `H` of extended girth at least `2 * k + 1`,
there is at most one edge-simple `k`-path between any pair of endpoints `s, t`. -/
theorem eq_of_isEdgeSimpleKPath_of_egirth_ge {H : SimpleGraph V} {k : ℕ}
    (hg : ((2 * k + 1 : ℕ) : ℕ∞) ≤ H.egirth) {s t : V} {p₁ p₂ : H.Walk s t}
    (hp₁ : IsEdgeSimpleKPath k p₁) (hp₂ : IsEdgeSimpleKPath k p₂) : p₁ = p₂ := by
  refine eq_of_isTrail_of_length_add_lt_egirth hp₁.isTrail hp₂.isTrail ?_
  refine lt_of_lt_of_le ?_ hg
  rw [hp₁.length_eq, hp₂.length_eq]
  exact_mod_cast (by omega : k + k < 2 * k + 1)

/-- Upper bound corollary of the unweighted dispersion lemma: any graph `H` on `V` with extended
girth at least `2 * k + 1` has at most `Fintype.card V ^ 2` directed edge-simple `k`-paths. -/
theorem edgeSimpleKPathCount_le_sq [Fintype V] {H : SimpleGraph V} {k : ℕ}
    (hg : ((2 * k + 1 : ℕ) : ℕ∞) ≤ H.egirth) :
    edgeSimpleKPathCount H k ≤ Fintype.card V ^ 2 := by
  have hle : edgeSimpleKPathCount H k ≤ Nat.card (V × V) := by
    refine Nat.card_le_card_of_injective
      (fun x : {x : Σ u v : V, H.Walk u v // IsEdgeSimpleKPath k x.2.2} ↦ (x.1.1, x.1.2.1))
      fun ⟨⟨u₁, v₁, p₁⟩, hp₁⟩ ⟨⟨u₂, v₂, p₂⟩, hp₂⟩ h_eq ↦ ?_
    injection h_eq with hu hv; subst hu hv
    have hp : p₁ = p₂ := eq_of_isEdgeSimpleKPath_of_egirth_ge hg hp₁ hp₂
    subst hp; rfl
  simpa [Nat.card_eq_fintype_card, Fintype.card_prod, sq] using hle

end Dispersion

/-! ### 4. Unweighted Weak, Medium, and Full Counting Lemmas -/

section CountingLemmas

variable {V : Type*}

/-- **Unweighted Weak Counting Lemma**: every nonempty finite simple graph `H` with extended girth
at least `2 * k + 1` and at least `Fintype.card V` edges contains an edge-simple `k`-path. -/
theorem exists_isEdgeSimpleKPath_of_card_le_edges [Fintype V] [Nonempty V]
    {H : SimpleGraph V} [Fintype H.edgeSet] {k : ℕ}
    (hg : ((2 * k + 1 : ℕ) : ℕ∞) ≤ H.egirth) (hm : Fintype.card V ≤ H.edgeFinset.card) :
    ∃ (u v : V) (p : H.Walk u v), IsEdgeSimpleKPath k p := by
  have hcard : Nat.card V ≤ H.edgeSet.ncard := by
    rwa [Nat.card_eq_fintype_card, ← Set.fintypeCard_eq_ncard, ← H.edgeFinset_card]
  obtain ⟨u, c, hc⟩ := H.exists_isCycle_of_card_le hcard
  have hlen : 2 * k + 1 ≤ c.length := Nat.cast_le.mp (hg.trans hc.egirth_le_length)
  exact ⟨u, c.getVert k, c.take k, hc.isTrail.take k,
    by rw [Walk.take_length, Nat.min_eq_left (by omega)]⟩

/-- **Unweighted Medium Counting Lemma**: every finite simple graph `H` with `1 ≤ k` and extended
girth at least `2 * k + 1` contains at least `H.edgeFinset.card - Fintype.card V` directed
edge-simple `k`-paths. -/
theorem sub_card_le_edgeSimpleKPathCount [Fintype V] {H : SimpleGraph V}
    [Fintype H.edgeSet] {k : ℕ} (hk : 1 ≤ k) (hg : ((2 * k + 1 : ℕ) : ℕ∞) ≤ H.egirth) :
    H.edgeFinset.card - Fintype.card V ≤ edgeSimpleKPathCount H k := by
  classical
  by_cases hV : Nonempty V
  · suffices ∀ (m : ℕ) (G : SimpleGraph V) (inst : Fintype G.edgeSet),
        (@SimpleGraph.edgeFinset V G inst).card = m →
        ((2 * k + 1 : ℕ) : ℕ∞) ≤ G.egirth →
        m - Fintype.card V ≤ edgeSimpleKPathCount G k from
      this H.edgeFinset.card H inferInstance rfl hg
    intro m
    induction m with
    | zero => intro _ _ _ _; simp
    | succ m ih =>
      intro G inst hm_eq hgG
      by_cases h_le : m + 1 ≤ Fintype.card V
      · rw [Nat.sub_eq_zero_of_le h_le]; exact Nat.zero_le _
      · have h_n_le : Fintype.card V ≤ (@SimpleGraph.edgeFinset V G inst).card := by omega
        obtain ⟨u₀, v₀, p₀, hp₀⟩ :=
          @exists_isEdgeSimpleKPath_of_card_le_edges V _ hV G inst k hgG h_n_le
        have h_edges_ne : p₀.edges ≠ [] := fun hnil ↦ by
          have hlen : p₀.length = 0 := by simpa [hnil] using p₀.length_edges.symm
          have hp₀_len := hp₀.length_eq; omega
        obtain ⟨e, he_mem⟩ := List.exists_mem_of_ne_nil p₀.edges h_edges_ne
        have heG : e ∈ (@SimpleGraph.edgeFinset V G inst) :=
          mem_edgeFinset.mpr (p₀.edges_subset_edgeSet he_mem)
        let G' : SimpleGraph V := G.deleteEdges ({e} : Set (Sym2 V))
        have hG'_le : G' ≤ G := G.deleteEdges_le _
        have hm' : G'.edgeFinset.card = m := by
          have h_eq : G'.edgeFinset = (@SimpleGraph.edgeFinset V G inst).erase e := by
            ext x; simp [G', mem_edgeFinset]; tauto
          rw [h_eq, Finset.card_erase_of_mem heG, hm_eq, Nat.add_sub_cancel]
        have h_ih : m - Fintype.card V ≤ edgeSimpleKPathCount G' k :=
          ih G' inferInstance hm' (hgG.trans (egirth_anti hG'_le))
        have h_step : edgeSimpleKPathCount G' k + 1 ≤ edgeSimpleKPathCount G k := by
          let y₀ : {y : Σ u v : V, G.Walk u v // IsEdgeSimpleKPath k y.2.2} := ⟨⟨u₀, v₀, p₀⟩, hp₀⟩
          have hy₀_ne : ∀ x : {x : Σ u v : V, G'.Walk u v // IsEdgeSimpleKPath k x.2.2},
              y₀ ≠ edgeSimpleKPathMapLe hG'_le x := by
            rintro ⟨⟨u, v, q⟩, _⟩ h_eq
            dsimp only [y₀, edgeSimpleKPathMapLe] at h_eq
            injection h_eq with hsig
            injection hsig with hu hrest; subst hu
            injection hrest with hv hp; subst hv
            have hed : p₀.edges = q.edges :=
              (congrArg Walk.edges (eq_of_heq hp)).trans (q.edges_mapLe_eq_edges hG'_le)
            have he_G' : e ∈ G'.edgeSet := q.edges_subset_edgeSet (hed ▸ he_mem)
            simp [G'] at he_G'
          let emb : Option {x : Σ u v : V, G'.Walk u v // IsEdgeSimpleKPath k x.2.2} →
              {y : Σ u v : V, G.Walk u v // IsEdgeSimpleKPath k y.2.2} :=
            fun a ↦ Option.elim a y₀ (edgeSimpleKPathMapLe hG'_le)
          have hemb_inj : Function.Injective emb := by
            rintro (_ | x₁) (_ | x₂) h_eq
            · rfl
            · exact False.elim (hy₀_ne x₂ h_eq)
            · exact False.elim (hy₀_ne x₁ h_eq.symm)
            · exact congrArg some (edgeSimpleKPathMapLe_injective hG'_le h_eq)
          have hcard_le := Nat.card_le_card_of_injective emb hemb_inj
          have hopt : Nat.card
              (Option {x : Σ u v : V, G'.Walk u v // IsEdgeSimpleKPath k x.2.2}) =
              edgeSimpleKPathCount G' k + 1 := by
            have ft := Fintype.ofFinite
              {x : Σ u v : V, G'.Walk u v // IsEdgeSimpleKPath k x.2.2}
            rw [Nat.card_eq_fintype_card, Fintype.card_option, ← Nat.card_eq_fintype_card,
              edgeSimpleKPathCount]
          rwa [hopt] at hcard_le
        omega
  · have hempty : IsEmpty V := not_nonempty_iff.mp hV
    have hzero : H.edgeFinset.card = 0 := Finset.card_eq_zero.mpr
      (Finset.eq_empty_of_forall_notMem fun e _ ↦ Sym2.ind (fun u _ ↦ hempty.false u) e)
    simp [hzero]

/-- Real-cast formulation of `sub_card_le_edgeSimpleKPathCount`. -/
theorem sub_card_le_cast_edgeSimpleKPathCount [Fintype V] {H : SimpleGraph V}
    [Fintype H.edgeSet] {k : ℕ} (hk : 1 ≤ k) (hg : ((2 * k + 1 : ℕ) : ℕ∞) ≤ H.egirth) :
    (H.edgeFinset.card : ℝ) - (Fintype.card V : ℝ) ≤ (edgeSimpleKPathCount H k : ℝ) := by
  by_cases hle : Fintype.card V ≤ H.edgeFinset.card
  · rw [← Nat.cast_sub hle]
    exact_mod_cast sub_card_le_edgeSimpleKPathCount hk hg
  · have hlt : (H.edgeFinset.card : ℝ) ≤ (Fintype.card V : ℝ) := by
      exact_mod_cast le_of_not_ge hle
    exact (by linarith : (H.edgeFinset.card : ℝ) - (Fintype.card V : ℝ) ≤ 0).trans
      (Nat.cast_nonneg _)

/-- **Unweighted Full Counting Lemma**: let $d := |E(H)| / |V|$ be the edge-to-vertex ratio of a
nonempty finite simple graph `H` with `1 ≤ k` and extended girth at least `2 * k + 1`. If
`2 ≤ d`, then `H` contains at least $|V| \cdot (d / 2)^k$ directed edge-simple `k`-paths. -/
theorem unweighted_full_counting_lemma [Fintype V] [Nonempty V] {H : SimpleGraph V}
    [Fintype H.edgeSet] {k : ℕ} (hk : 1 ≤ k) (hg : ((2 * k + 1 : ℕ) : ℕ∞) ≤ H.egirth)
    (hd : 2 ≤ (H.edgeFinset.card : ℝ) / (Fintype.card V : ℝ)) :
    (Fintype.card V : ℝ) * (((H.edgeFinset.card : ℝ) / (Fintype.card V : ℝ)) / 2) ^ k ≤
      (edgeSimpleKPathCount H k : ℝ) := by
  classical
  let E₀ : Finset (Sym2 V) := H.edgeFinset
  let n : ℝ := (Fintype.card V : ℝ)
  let m : ℝ := (E₀.card : ℝ)
  let d : ℝ := m / n
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hd_ge_two : 2 ≤ d := hd
  have hd_pos : 0 < d := by linarith
  let p : ℝ := 2 / d
  have hp₀ : 0 ≤ p := div_nonneg zero_le_two hd_pos.le
  have hp₁ : p ≤ 1 := (div_le_one hd_pos).mpr hd_ge_two
  let HS : Finset (Sym2 V) → SimpleGraph V := fun S ↦ SimpleGraph.fromEdgeSet (S : Set (Sym2 V))
  have h_ptwise : ∀ S ∈ E₀.powerset,
      bernoulliProb E₀ p S * ((S.card : ℝ) - n) ≤
        bernoulliProb E₀ p S * (edgeSimpleKPathCount (HS S) k : ℝ) := by
    intro S hS
    have hS_sub : S ⊆ E₀ := Finset.mem_powerset.mp hS
    have hHS_le : HS S ≤ H := H.fromEdgeSet_le.mpr fun e he ↦ mem_edgeFinset.mp (hS_sub he.1)
    have hHS_edges : (HS S).edgeFinset = S := by
      ext e
      rw [mem_edgeFinset, edgeSet_fromEdgeSet, Set.mem_sdiff, Finset.mem_coe, Sym2.mem_diagSet]
      exact ⟨fun h ↦ h.1,
        fun heS ↦ ⟨heS, H.not_isDiag_of_mem_edgeSet (mem_edgeFinset.mp (hS_sub heS))⟩⟩
    have hmed : (S.card : ℝ) - n ≤ (edgeSimpleKPathCount (HS S) k : ℝ) := by
      simpa only [hHS_edges, n] using
        sub_card_le_cast_edgeSimpleKPathCount (H := HS S) hk (hg.trans (egirth_anti hHS_le))
    exact mul_le_mul_of_nonneg_left hmed (bernoulliProb_nonneg hp₀ hp₁)
  have h_sum_le := Finset.sum_le_sum h_ptwise
  have h_lhs : ∑ S ∈ E₀.powerset, bernoulliProb E₀ p S * ((S.card : ℝ) - n) = n := by
    have h_split : ∑ S ∈ E₀.powerset, bernoulliProb E₀ p S * ((S.card : ℝ) - n) =
        (∑ S ∈ E₀.powerset, bernoulliProb E₀ p S * (∑ _e ∈ S, (1 : ℝ))) -
          ∑ S ∈ E₀.powerset, bernoulliProb E₀ p S * n := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun S _ ↦ by simp [mul_sub]
    rw [h_split, sum_bernoulliProb_mul_sum_mem, sum_bernoulliProb_mul_const]
    have hm_sum : (∑ _e ∈ E₀, (1 : ℝ)) = m := by simp [m]
    have hm_pos : 0 < m := by
      have : 2 * n ≤ m := (le_div_iff₀ hn_pos).mp hd_ge_two
      linarith
    have hpm : p * m = 2 * n := by simp only [p, d]; field_simp
    rw [hm_sum]; linarith
  let I : Finset (Σ u v : V, H.Walk u v) := edgeSimpleKPathFinset H k
  have h_rhs : ∑ S ∈ E₀.powerset, bernoulliProb E₀ p S * (edgeSimpleKPathCount (HS S) k : ℝ) =
      (edgeSimpleKPathCount H k : ℝ) * p ^ k := by
    have h_step₁ : ∑ S ∈ E₀.powerset, bernoulliProb E₀ p S * (edgeSimpleKPathCount (HS S) k : ℝ) =
        ∑ S ∈ E₀.powerset, bernoulliProb E₀ p S *
          (∑ x ∈ I with x.2.2.edges.toFinset ⊆ S, (1 : ℝ)) := by
      refine Finset.sum_congr rfl fun S hS ↦ congrArg (bernoulliProb E₀ p S * ·) ?_
      have hcnt := edgeSimpleKPathCount_fromEdgeSet_eq_card_filter
        (H := H) (Finset.mem_powerset.mp hS) k
      simp [HS, I, hcnt]
    have h_req : ∀ x ∈ I, x.2.2.edges.toFinset ⊆ E₀ := fun x _ e he ↦
      mem_edgeFinset.mpr (x.2.2.edges_subset_edgeSet (List.mem_toFinset.mp he))
    rw [h_step₁, sum_bernoulliProb_mul_sum_filter_subset E₀ p I
      (fun x ↦ x.2.2.edges.toFinset) (fun _ ↦ (1 : ℝ)) h_req]
    have h_cards : (∑ x ∈ I, p ^ x.2.2.edges.toFinset.card * (1 : ℝ)) = ∑ _x ∈ I, p ^ k :=
      Finset.sum_congr rfl fun x hx ↦ by
        rw [(mem_edgeSimpleKPathFinset.mp hx).card_edges_toFinset, mul_one]
    rw [h_cards, Finset.sum_const, nsmul_eq_mul, card_edgeSimpleKPathFinset H k]
  rw [h_lhs, h_rhs] at h_sum_le
  have hmul := mul_le_mul_of_nonneg_right h_sum_le (pow_nonneg (by positivity : 0 ≤ d / 2) k)
  have hp_inv : p ^ k * (d / 2) ^ k = 1 := by
    rw [← mul_pow]
    have hpd : p * (d / 2) = 1 := by simp only [p]; field_simp
    rw [hpd, one_pow]
  calc n * (d / 2) ^ k
      ≤ (edgeSimpleKPathCount H k : ℝ) * p ^ k * (d / 2) ^ k := hmul
    _ = (edgeSimpleKPathCount H k : ℝ) * (p ^ k * (d / 2) ^ k) := mul_assoc _ _ _
    _ = (edgeSimpleKPathCount H k : ℝ) := by rw [hp_inv, mul_one]

end CountingLemmas

/-! ### 5. Moore Bound and Greedy `(2k - 1)`-Spanner Sparsity Theorem -/

section MooreBound

/-- **Moore Bound via Edge-Simple `k`-Path Counting**: every finite simple graph `H` on `V` with
`1 ≤ k` and extended girth at least `2 * k + 1` has at most
`2 * (Fintype.card V : ℝ) ^ (1 + (1 : ℝ) / k)` edges. -/
theorem card_edgeFinset_le_two_mul_rpow_of_egirth_ge {V : Type*} [Fintype V] (H : SimpleGraph V)
    [Fintype H.edgeSet] {k : ℕ} (hk : 1 ≤ k) (hg : ((2 * k + 1 : ℕ) : ℕ∞) ≤ H.egirth) :
    (H.edgeFinset.card : ℝ) ≤ 2 * (Fintype.card V : ℝ) ^ (1 + (1 : ℝ) / k) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  by_cases hV : Nonempty V
  · let n : ℝ := (Fintype.card V : ℝ)
    let m : ℝ := (H.edgeFinset.card : ℝ)
    let d : ℝ := m / n
    have hn_one : 1 ≤ n := by
      dsimp only [n]
      exact_mod_cast Nat.succ_le_of_lt (Fintype.card_pos (α := V))
    have hn_pos : 0 < n := by linarith
    by_cases hd : 2 ≤ d
    · have h_low : n * (d / 2) ^ k ≤ (edgeSimpleKPathCount H k : ℝ) :=
        unweighted_full_counting_lemma hk hg hd
      have h_high : (edgeSimpleKPathCount H k : ℝ) ≤ n ^ 2 := by
        dsimp only [n]; exact_mod_cast edgeSimpleKPathCount_le_sq (H := H) hg
      have hd_pow : (d / 2) ^ k ≤ n :=
        le_of_mul_le_mul_left (by simpa [sq] using h_low.trans h_high) hn_pos
      have hd2_nonneg : 0 ≤ d / 2 := by positivity
      have hrpow :=
        Real.rpow_le_rpow (pow_nonneg hd2_nonneg k) hd_pow (by positivity : 0 ≤ 1 / (k : ℝ))
      have hlhs : (((d / 2) ^ k : ℝ)) ^ ((1 : ℝ) / k) = d / 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hd2_nonneg,
          mul_one_div_cancel hk_pos.ne', Real.rpow_one]
      rw [hlhs] at hrpow
      have hm_le : m ≤ 2 * n ^ ((1 : ℝ) / k) * n :=
        (div_le_iff₀ hn_pos).mp (by linarith : m / n ≤ 2 * n ^ ((1 : ℝ) / k))
      calc m ≤ 2 * n ^ ((1 : ℝ) / k) * n := hm_le
        _ = 2 * (n ^ (1 : ℝ) * n ^ ((1 : ℝ) / k)) := by rw [Real.rpow_one]; ring
        _ = 2 * n ^ (1 + (1 : ℝ) / k) := by rw [← Real.rpow_add hn_pos]
    · push Not at hd
      have hm_lt : m ≤ 2 * n := ((div_lt_iff₀ hn_pos).mp hd).le
      have hexp : (1 : ℝ) ≤ 1 + (1 : ℝ) / k := by
        have hdiv : 0 ≤ (1 : ℝ) / k := by positivity
        linarith
      have hn_rpow : n ≤ n ^ (1 + (1 : ℝ) / k) := by
        conv_lhs => rw [← Real.rpow_one n]
        exact Real.rpow_le_rpow_of_exponent_le hn_one hexp
      linarith
  · have hempty : IsEmpty V := not_nonempty_iff.mp hV
    have hcardV : Fintype.card V = 0 := Fintype.card_eq_zero
    have hcardE : H.edgeFinset.card = 0 := Finset.card_eq_zero.mpr
      (Finset.eq_empty_of_forall_notMem fun e _ ↦ Sym2.ind (fun u _ ↦ hempty.false u) e)
    have hexp_pos : (0 : ℝ) < 1 + (1 : ℝ) / k := by positivity
    rw [hcardV, hcardE, Nat.cast_zero, Real.zero_rpow hexp_pos.ne', mul_zero]

/-- **Greedy `(2k - 1)`-Spanner Sparsity Theorem** (Althöfer et al., proved via the greedy
algorithm and the `k`-path counting Moore bound): for any finite simple graph `G` on `V` with
positive symmetric edge weights `w` and `1 ≤ k`, the greedy `(2k - 1)`-spanner along a
`w`-monotone edge enumeration is a weighted `(2k - 1)`-spanner `H` of `G` with weighted girth
strictly exceeding `2k`, extended girth at least `2k + 1`, preserved minimum spanning forest
weight `H.mstWeight w = G.mstWeight w`, and at most `2 * |V| ^ (1 + 1 / k)` edges. -/
theorem exists_isWeightedSpanner_card_le_two_mul_rpow {V : Type*} [Fintype V] (G : SimpleGraph V)
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {k : ℕ} (hk : 1 ≤ k) :
    ∃ H : SimpleGraph V,
      G.IsWeightedSpanner w (2 * (k : ℝ) - 1) H ∧
      ((2 * (k : ℝ) : ℝ) : EReal) < H.weightedGirth w ∧
      ((2 * k + 1 : ℕ) : ℕ∞) ≤ H.egirth ∧
      H.mstWeight w = G.mstWeight w ∧
      ∀ [Fintype H.edgeSet],
        (H.edgeFinset.card : ℝ) ≤ 2 * (Fintype.card V : ℝ) ^ (1 + (1 : ℝ) / k) := by
  classical
  obtain ⟨σ, hwσ⟩ := exists_equiv_monotone (fun e : ↥G.edgeFinset ↦ sym2EdgeWeight w e.val)
  let t : ℝ := 2 * (k : ℝ) - 1
  let H : SimpleGraph V := G.greedySpanner w t σ
  have ht1 : 1 ≤ t := by
    have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
    dsimp [t]; linarith
  have hwtg : ((2 * (k : ℝ) : ℝ) : EReal) < H.weightedGirth w := by
    have h := G.lt_weightedGirth_greedySpanner hw t hwσ
    rwa [show t + 1 = 2 * (k : ℝ) by dsimp [t]; ring] at h
  have heg : ((2 * k + 1 : ℕ) : ℕ∞) ≤ H.egirth :=
    le_egirth_of_lt_weightedGirth (hw.anti (G.greedySpanner_le w t σ))
      ((show ((2 * k : ℕ) : ℝ) = 2 * (k : ℝ) by push_cast; ring) ▸ hwtg)
  exact ⟨H, G.isWeightedSpanner_greedySpanner hw ht1 σ, hwtg, heg,
    G.mstWeight_greedySpanner_eq w t hwσ,
    fun [_] ↦ card_edgeFinset_le_two_mul_rpow_of_egirth_ge H hk heg⟩

end MooreBound

/-! ### 6. Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- **Non-vacuity witness on `cycleGraph 6` at `k = 2`**: `cycleGraph 6` has extended girth
`6 ≥ 2 * 2 + 1` and `6` edges, jointly satisfying the hypotheses of the dispersion, weak counting,
medium counting, and Moore bound theorems with a concrete edge-simple `2`-path. -/
theorem cycleGraph_six_moore_witness :
    ((2 * 2 + 1 : ℕ) : ℕ∞) ≤ (cycleGraph 6).egirth ∧
      Fintype.card (Fin 6) ≤ (cycleGraph 6).edgeFinset.card ∧
      (∃ (u v : Fin 6) (p : (cycleGraph 6).Walk u v), IsEdgeSimpleKPath 2 p) ∧
      ((cycleGraph 6).edgeFinset.card : ℝ) ≤
        2 * (Fintype.card (Fin 6) : ℝ) ^ (1 + (1 : ℝ) / 2) := by
  have hg : ((2 * 2 + 1 : ℕ) : ℕ∞) ≤ (cycleGraph 6).egirth := by
    rw [egirth_cycleGraph_of_three_le (by omega)]; norm_cast
  have hm : Fintype.card (Fin 6) ≤ (cycleGraph 6).edgeFinset.card := by decide
  have hmoore :=
    card_edgeFinset_le_two_mul_rpow_of_egirth_ge (k := 2) (cycleGraph 6) (by omega) hg
  exact ⟨hg, hm, exists_isEdgeSimpleKPath_of_card_le_edges hg hm,
    by norm_num at hmoore ⊢; exact hmoore⟩

/-- **Non-vacuity witness for `unweighted_full_counting_lemma`**: `⊤ : SimpleGraph (Fin 5)` at
`k = 1` jointly satisfies extended girth `≥ 3` and edge-to-vertex ratio `2 ≤ 10 / 5`. -/
theorem top_fin_five_full_counting_witness :
    ((2 * 1 + 1 : ℕ) : ℕ∞) ≤ (⊤ : SimpleGraph (Fin 5)).egirth ∧
      2 ≤ ((⊤ : SimpleGraph (Fin 5)).edgeFinset.card : ℝ) / (Fintype.card (Fin 5) : ℝ) ∧
      (Fintype.card (Fin 5) : ℝ) *
          ((((⊤ : SimpleGraph (Fin 5)).edgeFinset.card : ℝ) /
            (Fintype.card (Fin 5) : ℝ)) / 2) ^ 1 ≤
        (edgeSimpleKPathCount (⊤ : SimpleGraph (Fin 5)) 1 : ℝ) := by
  have hg : ((2 * 1 + 1 : ℕ) : ℕ∞) ≤ (⊤ : SimpleGraph (Fin 5)).egirth := three_le_egirth
  have hm_card : (⊤ : SimpleGraph (Fin 5)).edgeFinset.card = 10 := by decide
  have hd : 2 ≤ ((⊤ : SimpleGraph (Fin 5)).edgeFinset.card : ℝ) / (Fintype.card (Fin 5) : ℝ) := by
    rw [hm_card, Fintype.card_fin]; norm_num
  exact ⟨hg, hd, unweighted_full_counting_lemma (by omega) hg hd⟩

/-- **Dispersion sharpness witness on `cycleGraph 4` at `k = 2`**: `cycleGraph 4` has extended
girth `4 = 2 * 2 < 2 * 2 + 1` and admits two distinct edge-simple `2`-paths (`0 → 1 → 2` and
`0 → 3 → 2`) from `0` to `2`, showing that `((2 * k + 1 : ℕ) : ℕ∞) ≤ H.egirth` is sharp. -/
theorem exists_ne_isEdgeSimpleKPath_cycleGraph_four :
    (cycleGraph 4).egirth = 4 ∧
      ∃ p₁ p₂ : (cycleGraph 4).Walk 0 2,
        IsEdgeSimpleKPath 2 p₁ ∧ IsEdgeSimpleKPath 2 p₂ ∧ p₁ ≠ p₂ := by
  refine ⟨egirth_cycleGraph_of_three_le (by omega),
    .cons (by decide : (cycleGraph 4).Adj 0 1) (.cons (by decide : (cycleGraph 4).Adj 1 2) .nil),
    .cons (by decide : (cycleGraph 4).Adj 0 3) (.cons (by decide : (cycleGraph 4).Adj 3 2) .nil),
    ⟨by rw [Walk.isTrail_def]; decide, rfl⟩, ⟨by rw [Walk.isTrail_def]; decide, rfl⟩, ?_⟩
  intro heq
  exact absurd (congrArg Walk.snd heq) (by decide)

/-- **Non-vacuity witness for `exists_isWeightedSpanner_card_le_two_mul_rpow`** on
`⊤ : SimpleGraph (Fin 4)` with non-uniform positive weight `pathFourWeight` at `k = 2`. -/
theorem top_fin_four_weighted_spanner_sparsity_witness :
    ∃ H : SimpleGraph (Fin 4),
      (⊤ : SimpleGraph (Fin 4)).IsWeightedSpanner pathFourWeight 3 H ∧
      ((4 : ℝ) : EReal) < H.weightedGirth pathFourWeight ∧
      (5 : ℕ∞) ≤ H.egirth ∧
      H.mstWeight pathFourWeight = (⊤ : SimpleGraph (Fin 4)).mstWeight pathFourWeight ∧
      ∀ [Fintype H.edgeSet],
        (H.edgeFinset.card : ℝ) ≤ 2 * (4 : ℝ) ^ (1 + (1 : ℝ) / 2) := by
  obtain ⟨H, hsp, hwg, heg, hmst, hcard⟩ :=
    exists_isWeightedSpanner_card_le_two_mul_rpow (⊤ : SimpleGraph (Fin 4))
      isPosEdgeWeight_pathFourWeight (k := 2) (by omega)
  have hwg' : ((4 : ℝ) : EReal) < H.weightedGirth pathFourWeight :=
    congrArg Real.toEReal (by norm_num : (2 * ((2 : ℕ) : ℝ) : ℝ) = 4) ▸ hwg
  refine ⟨H, by norm_num at hsp ⊢; exact hsp, hwg',
    by norm_num at heg ⊢; exact heg, hmst, fun [_] ↦ ?_⟩
  have hc := hcard
  norm_num [Fintype.card_fin] at hc ⊢
  exact hc

end Witnesses

end Papers.arxiv_2305_18647
