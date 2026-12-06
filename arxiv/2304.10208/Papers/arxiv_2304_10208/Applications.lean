module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcin Stawiski, "A note on the 1-2-3
   Theorem for infinite graphs", arXiv:2304.10208, https://arxiv.org/abs/2304.10208v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.EdgeWeightingPillar
public import Papers.arxiv_2304_10208.General
import Mathlib.Analysis.Real.Cardinality

/-!
# Infinitary 1-2-3 Theorem and Total List Extensions (Applications)

Formalization of Section 1 and Section 3 of Marcin Stawiski, *A note on the 1-2-3 Theorem for
infinite graphs* (`arXiv:2304.10208`, `arXiv:2304.10208v1`), specializing the finite theorems
from `PaperLib.Combinatorics.SimpleGraph.EdgeWeightingPillar` and deducing their infinitary
extensions via `Papers.arxiv_2304_10208.General` under standard Lean axioms plus the two external
finite `@[megatheorem]` pillars (`PaperLib.SimpleGraph.keusch_one_two_three` and
`PaperLib.SimpleGraph.zhu_one_five_choosable`; Wong–Zhu's `(2, 3)`-choosability theorem is proved
under standard Lean axioms), together with a concrete non-locally-finite intended-domain witness
`mixedDegreeGraph` having finite-degree leaves and adjacent hubs of unequal infinite degrees (`ℵ₀`
and `#ℝ`).

## Main declarations

- **Finite external theorem specializations**:
  `Papers.arxiv_2304_10208.thm_keusch`,
  `Papers.arxiv_2304_10208.thm_listfinite`,
  `Papers.arxiv_2304_10208.thm_listfinite_real`,
  `Papers.arxiv_2304_10208.thm_listfinite1`,
  `Papers.arxiv_2304_10208.thm_listfinite1_real`.
- **Main infinitary theorems**:
  `Papers.arxiv_2304_10208.thm_infinite_one_two_three`,
  `Papers.arxiv_2304_10208.thm_list_one_five`,
  `Papers.arxiv_2304_10208.thm_list_one_five_of_bound`,
  `Papers.arxiv_2304_10208.thm_list_two_three`,
  `Papers.arxiv_2304_10208.thm_list_two_three_of_bound`.
- **Non-vacuity / intended-domain witness**:
  `Papers.arxiv_2304_10208.mixedDegreeGraph`,
  `Papers.arxiv_2304_10208.mixedDegreeGraph_adj_iff`,
  `Papers.arxiv_2304_10208.connected_mixedDegreeGraph`,
  `Papers.arxiv_2304_10208.hasNoIsolatedEdge_mixedDegreeGraph`,
  `Papers.arxiv_2304_10208.mixedDegreeGraph_neighborSet_inl_some`,
  `Papers.arxiv_2304_10208.mixedDegreeGraph_neighborSet_inr_some`,
  `Papers.arxiv_2304_10208.finite_neighborSet_inl_some`,
  `Papers.arxiv_2304_10208.card_neighborSet_inl_some`,
  `Papers.arxiv_2304_10208.finite_neighborSet_inr_some`,
  `Papers.arxiv_2304_10208.card_neighborSet_inr_some`,
  `Papers.arxiv_2304_10208.card_neighborSet_inl_none`,
  `Papers.arxiv_2304_10208.card_neighborSet_inr_none`,
  `Papers.arxiv_2304_10208.aleph0_lt_card_neighborSet_inr_none`,
  `Papers.arxiv_2304_10208.card_neighborSet_inl_none_lt_inr_none`,
  `Papers.arxiv_2304_10208.infinite_neighborSet_inl_none`,
  `Papers.arxiv_2304_10208.infinite_neighborSet_inr_none`,
  `Papers.arxiv_2304_10208.not_isLocallyFinite_mixedDegreeGraph`,
  `Papers.arxiv_2304_10208.hasInfVertexColoringWeighting_mixedDegreeGraph_three`,
  `Papers.arxiv_2304_10208.hasInfTotalListWeighting_mixedDegreeGraph_one_five`,
  `Papers.arxiv_2304_10208.hasInfTotalListWeighting_mixedDegreeGraph_two_three`,
  `Papers.arxiv_2304_10208.cardinalWeightedDegree_inl_none_ne_inr_none`.

## Source correspondence

Corresponds to Section 1 (`\section{Introduction}`, lines 56–77) and Section 3
(`\section{Application of the general result}`, lines 112–131) of
`main.tex` (`arXiv:2304.10208v1`), using the three external finite
pillars from `PaperLib.Combinatorics.SimpleGraph.EdgeWeightingPillar` and deducing the
infinitary extensions via `Papers.arxiv_2304_10208.General`:
- `\label{thm:Keusch}` (line 56): `thm_keusch`.
- `\label{thm}` (lines 61–63, 114): `thm_infinite_one_two_three`.
- `\label{thm:listfinite}` (lines 121–122): `thm_listfinite`, `thm_listfinite_real`.
- `\label{thm:list}` (lines 71–73, 124): `thm_list_one_five`, `thm_list_one_five_of_bound`.
- `\label{thm:listfinite1}` (lines 126–128): `thm_listfinite1`, `thm_listfinite1_real`.
- `\label{thm:list1}` (lines 75–77, 130): `thm_list_two_three`, `thm_list_two_three_of_bound`.

## Formalization Notes

See `Papers/arxiv_2304_10208/Errata.lean` for the isolated-edge and $K_2$-component hypothesis
discrepancies in the Section 3 deductions from `\label{thm:general}` (addressed here by invoking
`thm_general_of_hasNoIsolatedEdge` for `\label{thm}` and `\label{thm:list}`, and by decomposing
into $K_2$ and non-$K_2$ connected components for `\label{thm:list1}`).
-/

@[expose] public section

open scoped Cardinal

namespace Papers.arxiv_2304_10208

/-! ### 1. Finite External Theorem Specializations -/

/-- Finite 1-2-3 theorem of Keusch: every finite simple graph without
isolated edges admits a vertex-coloring `3`-edge-weighting. -/
theorem thm_keusch {V : Type*} [Finite V] {G : SimpleGraph V} (hno : G.HasNoIsolatedEdge) :
    G.HasVertexColoringWeighting 3 :=
  PaperLib.SimpleGraph.keusch_one_two_three G hno

/-- Finite `(1, 5)`-list-choosability theorem of Zhu over `ℕ`: every
finite simple graph without isolated edges admits a total list weighting from any natural-number
list assignment with singleton vertex lists and edge lists of size at least `5`. -/
theorem thm_listfinite {V : Type*} [Finite V] {G : SimpleGraph V} (hno : G.HasNoIsolatedEdge)
    (L_V : V → Finset ℕ) (L_E : G.edgeSet → Finset ℕ)
    (hV : ∀ v, (L_V v).card = 1) (hE : ∀ e, 5 ≤ (L_E e).card) :
    G.HasTotalListWeighting L_V L_E :=
  PaperLib.SimpleGraph.HasNoIsolatedEdge.isTotalListChoosable_one_five_nat hno L_V L_E
    (fun v ↦ (hV v).ge) hE

/-- Finite `(1, 5)`-list-choosability theorem of Zhu over `ℝ`: every
finite simple graph without isolated edges admits a total list weighting from any real list
assignment with singleton vertex lists and edge lists of size at least `5`. -/
theorem thm_listfinite_real {V : Type*} [Finite V] {G : SimpleGraph V}
    (hno : G.HasNoIsolatedEdge) (L_V : V → Finset ℝ) (L_E : G.edgeSet → Finset ℝ)
    (hV : ∀ v, (L_V v).card = 1) (hE : ∀ e, 5 ≤ (L_E e).card) :
    G.HasTotalListWeighting L_V L_E :=
  PaperLib.SimpleGraph.zhu_one_five_choosable G hno L_V L_E (fun v ↦ (hV v).ge) hE

/-- Finite `(2, 3)`-list-choosability theorem of Wong and Zhu over `ℕ`:
every finite simple graph admits a total list weighting from any natural-number list assignment
with vertex lists of size at least `2` and edge lists of size at least `3`. -/
theorem thm_listfinite1 {V : Type*} [Finite V] (G : SimpleGraph V)
    (L_V : V → Finset ℕ) (L_E : G.edgeSet → Finset ℕ)
    (hV : ∀ v, 2 ≤ (L_V v).card) (hE : ∀ e, 3 ≤ (L_E e).card) :
    G.HasTotalListWeighting L_V L_E :=
  PaperLib.SimpleGraph.isTotalListChoosable_two_three_nat G L_V L_E hV hE

/-- Finite `(2, 3)`-list-choosability theorem of Wong and Zhu over `ℝ`:
every finite simple graph admits a total list weighting from any real list assignment with vertex
lists of size at least `2` and edge lists of size at least `3`. -/
theorem thm_listfinite1_real {V : Type*} [Finite V] (G : SimpleGraph V)
    (L_V : V → Finset ℝ) (L_E : G.edgeSet → Finset ℝ)
    (hV : ∀ v, 2 ≤ (L_V v).card) (hE : ∀ e, 3 ≤ (L_E e).card) :
    G.HasTotalListWeighting L_V L_E :=
  PaperLib.SimpleGraph.wong_zhu_two_three_choosable G L_V L_E hV hE

/-! ### 2. Main Infinitary Theorems -/

/-- Infinitary 1-2-3 theorem: every (finite or infinite) simple graph without
isolated edges admits an infinitary `3`-weighting. -/
theorem thm_infinite_one_two_three {V : Type*} {G : SimpleGraph V} (hno : G.HasNoIsolatedEdge) :
    HasInfVertexColoringWeighting G 3 := by
  refine HasInfVertexColoringWeighting.of_hasInfTotalListWeighting_singleton_one ?_
  refine thm_general_of_hasNoIsolatedEdge hno _ _ ?_ fun _ hSno ↦ ?_
  · exact isPositiveWeightLists_iff.mpr ⟨fun _ x hx ↦ by rw [Finset.mem_singleton.mp hx],
      fun _ x hx ↦ (Finset.mem_Icc.mp hx).1⟩
  · exact SimpleGraph.HasTotalListWeighting.of_hasVertexColoringWeighting (thm_keusch hSno)

/-- Infinitary `(1, 5)`-list-choosability theorem: every simple graph without
isolated edges admits an infinitary total list weighting from any positive natural-number list
assignment with singleton vertex lists and edge lists of size at least `5`. -/
theorem thm_list_one_five {V : Type*} {G : SimpleGraph V} (hno : G.HasNoIsolatedEdge)
    (L_V : V → Finset ℕ) (L_E : G.edgeSet → Finset ℕ)
    (hpos : IsPositiveWeightLists G L_V L_E)
    (hV : ∀ v, (L_V v).card = 1) (hE : ∀ e, 5 ≤ (L_E e).card) :
    HasInfTotalListWeighting G L_V L_E :=
  thm_general_of_hasNoIsolatedEdge hno L_V L_E hpos fun _ hSno ↦
    thm_listfinite hSno _ _ (fun v ↦ hV v.1) (fun _ ↦ hE _)

/-- Bounded-list variant of `thm_list_one_five` for lists contained in `{1, ..., k}`
(`\label{thm:list}`, `main.tex` lines 65 and 71–73). -/
theorem thm_list_one_five_of_bound {V : Type*} {G : SimpleGraph V} (hno : G.HasNoIsolatedEdge)
    {k : ℕ} (L_V : V → Finset ℕ) (L_E : G.edgeSet → Finset ℕ)
    (hbnd : IsWeightListBound G k L_V L_E)
    (hV : ∀ v, (L_V v).card = 1) (hE : ∀ e, 5 ≤ (L_E e).card) :
    HasInfTotalListWeighting G L_V L_E :=
  thm_list_one_five hno L_V L_E hbnd.isPositiveWeightLists hV hE

private lemma hasNoIsolatedEdge_induce_of_not_iso_k2 {V : Type*} {G : SimpleGraph V}
    (c : G.ConnectedComponent)
    (hk2 : ¬ Nonempty (G.induce c.supp ≃g (⊤ : SimpleGraph (Fin 2)))) :
    (G.induce c.supp).HasNoIsolatedEdge := by
  intro d ⟨ψ⟩
  have hconn : (G.induce c.supp).Connected := c.connected_toSimpleGraph
  obtain ⟨u, hu⟩ := d.nonempty_supp
  let eqv : d.supp ≃ c.supp := Equiv.ofBijective Subtype.val ⟨Subtype.val_injective, fun x ↦
    ⟨⟨x, (d.mem_supp_iff x).mpr
      ((SimpleGraph.ConnectedComponent.sound (hconn u x)).symm.trans
        ((d.mem_supp_iff u).mp hu))⟩, rfl⟩⟩
  let iso : (G.induce c.supp).induce d.supp ≃g G.induce c.supp := ⟨eqv, fun {_ _} ↦ Iff.rfl⟩
  exact hk2 ⟨iso.symm.trans ψ⟩

/-- Infinitary `(2, 3)`-list-choosability theorem: every simple graph
(possibly containing isolated edges) admits an infinitary total list weighting from any positive
natural-number list assignment with vertex lists of size at least `2` and edge lists of size at
least `3`. -/
theorem thm_list_two_three {V : Type*} (G : SimpleGraph V)
    (L_V : V → Finset ℕ) (L_E : G.edgeSet → Finset ℕ)
    (hpos : IsPositiveWeightLists G L_V L_E)
    (hV : ∀ v, 2 ≤ (L_V v).card) (hE : ∀ e, 3 ≤ (L_E e).card) :
    HasInfTotalListWeighting G L_V L_E := by
  rw [hasInfTotalListWeighting_iff_forall_connectedComponent]
  intro c
  by_cases hk2 : Nonempty (G.induce c.supp ≃g (⊤ : SimpleGraph (Fin 2)))
  · obtain ⟨φ⟩ := hk2
    have hfin : Finite c.supp := Finite.of_equiv (Fin 2) φ.symm.toEquiv
    rw [hasInfTotalListWeighting_iff_hasTotalListWeighting]
    exact ((φ.isTotalListChoosable_iff ℕ 2 3).mpr
      PaperLib.SimpleGraph.isTotalListChoosable_top_fin_two_nat)
      _ _ (fun v ↦ hV v.1) (fun _ ↦ hE _)
  · refine thm_general_of_hasNoIsolatedEdge
      (hasNoIsolatedEdge_induce_of_not_iso_k2 c hk2) _ _ (hpos.induce c.supp) fun _ _ ↦ ?_
    exact thm_listfinite1 _ _ _ (fun v ↦ hV v.1.1) (fun _ ↦ hE _)

/-- Bounded-list variant of `thm_list_two_three` for lists contained in `{1, ..., k}`
(`\label{thm:list1}`, `main.tex` lines 65 and 75–77). -/
theorem thm_list_two_three_of_bound {V : Type*} (G : SimpleGraph V) {k : ℕ}
    (L_V : V → Finset ℕ) (L_E : G.edgeSet → Finset ℕ)
    (hbnd : IsWeightListBound G k L_V L_E)
    (hV : ∀ v, 2 ≤ (L_V v).card) (hE : ∀ e, 3 ≤ (L_E e).card) :
    HasInfTotalListWeighting G L_V L_E :=
  thm_list_two_three G L_V L_E hbnd.isPositiveWeightLists hV hE

/-! ### 3. Non-Vacuity / Intended-Domain Witness -/

/-- A non-locally-finite connected graph on `Option ℕ ⊕ Option ℝ` joining a countable hub
`Sum.inl none` (adjacent to all `Sum.inl (some n)` and `Sum.inr none`) with an uncountable hub
`Sum.inr none` (adjacent to all `Sum.inr (some x)` and `Sum.inl none`). -/
def mixedDegreeGraph : SimpleGraph (Option ℕ ⊕ Option ℝ) where
  Adj u v :=
    (u = Sum.inl none ∧ ((∃ n, v = Sum.inl (some n)) ∨ v = Sum.inr none)) ∨
    (v = Sum.inl none ∧ ((∃ n, u = Sum.inl (some n)) ∨ u = Sum.inr none)) ∨
    (u = Sum.inr none ∧ ∃ x, v = Sum.inr (some x)) ∨
    (v = Sum.inr none ∧ ∃ x, u = Sum.inr (some x))
  symm := ⟨fun _ _ h ↦ by rcases h with h | h | h | h <;> tauto⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with ⟨rfl, ⟨_, h⟩ | h⟩ | ⟨rfl, ⟨_, h⟩ | h⟩ | ⟨rfl, _, h⟩ | ⟨rfl, _, h⟩ <;>
      cases h⟩

/-- Adjacency characterization for `mixedDegreeGraph`. -/
@[simp]
lemma mixedDegreeGraph_adj_iff (u v : Option ℕ ⊕ Option ℝ) :
    mixedDegreeGraph.Adj u v ↔
      (u = Sum.inl none ∧ ((∃ n, v = Sum.inl (some n)) ∨ v = Sum.inr none)) ∨
      (v = Sum.inl none ∧ ((∃ n, u = Sum.inl (some n)) ∨ u = Sum.inr none)) ∨
      (u = Sum.inr none ∧ ∃ x, v = Sum.inr (some x)) ∨
      (v = Sum.inr none ∧ ∃ x, u = Sum.inr (some x)) :=
  Iff.rfl

private lemma mixedDegreeGraph_reachable_inl_none (u : Option ℕ ⊕ Option ℝ) :
    mixedDegreeGraph.Reachable u (Sum.inl none) := by
  rcases u with (_ | n) | (_ | x)
  · exact SimpleGraph.Reachable.refl _
  · exact SimpleGraph.Adj.reachable (Or.inr (Or.inl ⟨rfl, Or.inl ⟨n, rfl⟩⟩))
  · exact SimpleGraph.Adj.reachable (Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩))
  · exact (SimpleGraph.Adj.reachable (Or.inr (Or.inr (Or.inr ⟨rfl, x, rfl⟩)))).trans
      (SimpleGraph.Adj.reachable (Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩)))

/-- Intended-domain witness: `mixedDegreeGraph` is connected. -/
theorem connected_mixedDegreeGraph : mixedDegreeGraph.Connected :=
  SimpleGraph.Connected.mk fun u v ↦
    (mixedDegreeGraph_reachable_inl_none u).trans (mixedDegreeGraph_reachable_inl_none v).symm

/-- Intended-domain witness: `mixedDegreeGraph` has no isolated edge. -/
theorem hasNoIsolatedEdge_mixedDegreeGraph : mixedDegreeGraph.HasNoIsolatedEdge := by
  rw [SimpleGraph.hasNoIsolatedEdge_iff_forall_adj_exists_other_adj]
  rintro u v (⟨rfl, ⟨n, rfl⟩ | rfl⟩ | ⟨rfl, ⟨n, rfl⟩ | rfl⟩ | ⟨rfl, x, rfl⟩ | ⟨rfl, x, rfl⟩)
  · exact Or.inl ⟨Sum.inr none, by simp, Or.inl ⟨rfl, Or.inr rfl⟩⟩
  · exact Or.inl ⟨Sum.inl (some 0), by simp, Or.inl ⟨rfl, Or.inl ⟨0, rfl⟩⟩⟩
  · exact Or.inr ⟨Sum.inr none, by simp, Or.inl ⟨rfl, Or.inr rfl⟩⟩
  · exact Or.inr ⟨Sum.inl (some 0), by simp, Or.inl ⟨rfl, Or.inl ⟨0, rfl⟩⟩⟩
  · exact Or.inl ⟨Sum.inl none, by simp, Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩)⟩
  · exact Or.inr ⟨Sum.inl none, by simp, Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩)⟩

/-- Each leaf `Sum.inl (some n)` has unique neighbor `Sum.inl none`. -/
theorem mixedDegreeGraph_neighborSet_inl_some (n : ℕ) :
    mixedDegreeGraph.neighborSet (Sum.inl (some n)) = {Sum.inl none} := by
  ext v
  simp only [SimpleGraph.mem_neighborSet, mixedDegreeGraph_adj_iff, Set.mem_singleton_iff]
  constructor
  · rintro (⟨h, _⟩ | ⟨rfl, _⟩ | ⟨h, _⟩ | ⟨rfl, x, hx⟩)
    · cases h
    · rfl
    · cases h
    · cases hx
  · rintro rfl
    exact Or.inr (Or.inl ⟨rfl, Or.inl ⟨n, rfl⟩⟩)

/-- Each leaf `Sum.inr (some x)` has unique neighbor `Sum.inr none`. -/
theorem mixedDegreeGraph_neighborSet_inr_some (x : ℝ) :
    mixedDegreeGraph.neighborSet (Sum.inr (some x)) = {Sum.inr none} := by
  ext v
  simp only [SimpleGraph.mem_neighborSet, mixedDegreeGraph_adj_iff, Set.mem_singleton_iff]
  constructor
  · rintro (⟨h, _⟩ | ⟨rfl, ⟨n, hn⟩ | hn⟩ | ⟨h, _⟩ | ⟨rfl, _⟩)
    · cases h
    · cases hn
    · cases hn
    · cases h
    · rfl
  · rintro rfl
    exact Or.inr (Or.inr (Or.inr ⟨rfl, x, rfl⟩))

/-- Every leaf `Sum.inl (some n)` has finite degree. -/
theorem finite_neighborSet_inl_some (n : ℕ) :
    (mixedDegreeGraph.neighborSet (Sum.inl (some n))).Finite := by
  rw [mixedDegreeGraph_neighborSet_inl_some]
  exact Set.finite_singleton _

/-- Every leaf `Sum.inl (some n)` has degree `1`. -/
theorem card_neighborSet_inl_some (n : ℕ) :
    #(mixedDegreeGraph.neighborSet (Sum.inl (some n))) = 1 := by
  rw [mixedDegreeGraph_neighborSet_inl_some, Cardinal.mk_singleton]

/-- Every leaf `Sum.inr (some x)` has finite degree. -/
theorem finite_neighborSet_inr_some (x : ℝ) :
    (mixedDegreeGraph.neighborSet (Sum.inr (some x))).Finite := by
  rw [mixedDegreeGraph_neighborSet_inr_some]
  exact Set.finite_singleton _

/-- Every leaf `Sum.inr (some x)` has degree `1`. -/
theorem card_neighborSet_inr_some (x : ℝ) :
    #(mixedDegreeGraph.neighborSet (Sum.inr (some x))) = 1 := by
  rw [mixedDegreeGraph_neighborSet_inr_some, Cardinal.mk_singleton]

private noncomputable def neighborSetInlNoneEquiv :
    Option ℕ ≃ mixedDegreeGraph.neighborSet (Sum.inl none) where
  toFun
    | none => ⟨Sum.inr none, Or.inl ⟨rfl, Or.inr rfl⟩⟩
    | some n => ⟨Sum.inl (some n), Or.inl ⟨rfl, Or.inl ⟨n, rfl⟩⟩⟩
  invFun w := match w with
    | ⟨Sum.inl (some n), _⟩ => some n
    | ⟨Sum.inr none, _⟩ => none
    | ⟨Sum.inl none, hw⟩ =>
        False.elim (mixedDegreeGraph.loopless.irrefl (Sum.inl none) hw)
    | ⟨Sum.inr (some _), hw⟩ =>
        False.elim (by simp [SimpleGraph.mem_neighborSet] at hw)
  left_inv
    | none => rfl
    | some _ => rfl
  right_inv w := by
    rcases w with ⟨u, hu⟩
    rcases u with (_ | n) | (_ | x)
    · exact False.elim (mixedDegreeGraph.loopless.irrefl (Sum.inl none) hu)
    · rfl
    · rfl
    · exact False.elim (by simp [SimpleGraph.mem_neighborSet] at hu)

private noncomputable def neighborSetInrNoneEquiv :
    Option ℝ ≃ mixedDegreeGraph.neighborSet (Sum.inr none) where
  toFun
    | none => ⟨Sum.inl none, Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩)⟩
    | some x => ⟨Sum.inr (some x), Or.inr (Or.inr (Or.inl ⟨rfl, x, rfl⟩))⟩
  invFun w := match w with
    | ⟨Sum.inl none, _⟩ => none
    | ⟨Sum.inr (some x), _⟩ => some x
    | ⟨Sum.inl (some _), hw⟩ =>
        False.elim (by simp [SimpleGraph.mem_neighborSet] at hw)
    | ⟨Sum.inr none, hw⟩ =>
        False.elim (mixedDegreeGraph.loopless.irrefl (Sum.inr none) hw)
  left_inv
    | none => rfl
    | some _ => rfl
  right_inv w := by
    rcases w with ⟨u, hu⟩
    rcases u with (_ | n) | (_ | x)
    · rfl
    · exact False.elim (by simp [SimpleGraph.mem_neighborSet] at hu)
    · exact False.elim (mixedDegreeGraph.loopless.irrefl (Sum.inr none) hu)
    · rfl

/-- The countable hub `Sum.inl none` has degree `ℵ₀`. -/
theorem card_neighborSet_inl_none :
    #(mixedDegreeGraph.neighborSet (Sum.inl none)) = ℵ₀ := by
  rw [← Cardinal.mk_congr neighborSetInlNoneEquiv, Cardinal.mk_option, Cardinal.mk_nat]
  exact Cardinal.add_one_eq le_rfl

/-- The uncountable hub `Sum.inr none` has degree `#ℝ`. -/
theorem card_neighborSet_inr_none :
    #(mixedDegreeGraph.neighborSet (Sum.inr none)) = #ℝ := by
  rw [← Cardinal.mk_congr neighborSetInrNoneEquiv, Cardinal.mk_option]
  exact Cardinal.add_one_eq (Cardinal.aleph0_le_mk ℝ)

/-- The uncountable hub `Sum.inr none` has strictly more than countably many neighbors. -/
theorem aleph0_lt_card_neighborSet_inr_none :
    ℵ₀ < #(mixedDegreeGraph.neighborSet (Sum.inr none)) := by
  rw [card_neighborSet_inr_none, Cardinal.mk_real]
  exact Cardinal.aleph0_lt_continuum

/-- The adjacent hubs `Sum.inl none` and `Sum.inr none` have unequal infinite degrees
(`ℵ₀ < #ℝ`). -/
theorem card_neighborSet_inl_none_lt_inr_none :
    #(mixedDegreeGraph.neighborSet (Sum.inl none)) <
      #(mixedDegreeGraph.neighborSet (Sum.inr none)) := by
  rw [card_neighborSet_inl_none]
  exact aleph0_lt_card_neighborSet_inr_none

/-- The hub `Sum.inl none` has infinite degree. -/
theorem infinite_neighborSet_inl_none :
    (mixedDegreeGraph.neighborSet (Sum.inl none)).Infinite := by
  rw [← Cardinal.aleph0_le_mk_set, card_neighborSet_inl_none]

/-- The hub `Sum.inr none` has infinite degree. -/
theorem infinite_neighborSet_inr_none :
    (mixedDegreeGraph.neighborSet (Sum.inr none)).Infinite := by
  rw [← Cardinal.aleph0_le_mk_set]
  exact aleph0_lt_card_neighborSet_inr_none.le

/-- `mixedDegreeGraph` is not locally finite. -/
theorem not_isLocallyFinite_mixedDegreeGraph : ¬ mixedDegreeGraph.IsLocallyFinite :=
  fun h ↦ infinite_neighborSet_inl_none (h (Sum.inl none))

/-- Joint witness: `mixedDegreeGraph` satisfies `thm_infinite_one_two_three`. -/
theorem hasInfVertexColoringWeighting_mixedDegreeGraph_three :
    HasInfVertexColoringWeighting mixedDegreeGraph 3 :=
  thm_infinite_one_two_three hasNoIsolatedEdge_mixedDegreeGraph

/-- Joint witness: `mixedDegreeGraph` satisfies `thm_list_one_five_of_bound` (and hence
`thm_list_one_five`) for `({1}, {1, ..., 5})`. -/
theorem hasInfTotalListWeighting_mixedDegreeGraph_one_five :
    HasInfTotalListWeighting mixedDegreeGraph (fun _ ↦ {1}) (fun _ ↦ Finset.Icc 1 5) :=
  thm_list_one_five_of_bound hasNoIsolatedEdge_mixedDegreeGraph _ _
    (isWeightListBound_iff.mpr
      ⟨fun _ ↦ Finset.singleton_subset_iff.mpr (by decide), fun _ ↦ Finset.Subset.rfl⟩)
    (fun _ ↦ Finset.card_singleton 1) (fun _ ↦ by decide)

/-- Joint witness: `mixedDegreeGraph` satisfies `thm_list_two_three_of_bound` (and hence
`thm_list_two_three`) for `({1, 2}, {1, 2, 3})`. -/
theorem hasInfTotalListWeighting_mixedDegreeGraph_two_three :
    HasInfTotalListWeighting mixedDegreeGraph (fun _ ↦ {1, 2}) (fun _ ↦ Finset.Icc 1 3) :=
  thm_list_two_three_of_bound mixedDegreeGraph _ _
    (isWeightListBound_iff.mpr
      ⟨fun _ ↦ Finset.insert_subset_iff.mpr
        ⟨by decide, Finset.singleton_subset_iff.mpr (by decide)⟩,
       fun _ ↦ Finset.Subset.rfl⟩)
    (fun _ ↦ by decide) (fun _ ↦ by decide)

/-- Under any positive total weighting of `mixedDegreeGraph`, the adjacent hubs `Sum.inl none`
and `Sum.inr none` receive strictly different cardinal weighted degrees (`ℵ₀` vs `#ℝ`). -/
theorem cardinalWeightedDegree_inl_none_ne_inr_none
    (ω : mixedDegreeGraph.TotalWeighting ℕ)
    (hpos : ∀ e : mixedDegreeGraph.edgeSet, 1 ≤ ω.edge e) :
    cardinalWeightedDegree ω (Sum.inl none) ≠ cardinalWeightedDegree ω (Sum.inr none) := by
  have hL : cardinalWeightedDegree ω (Sum.inl none) =
      #(mixedDegreeGraph.neighborSet (Sum.inl none)) :=
    cardinalWeightedDegree_eq_mk_neighborSet_of_infinite ω infinite_neighborSet_inl_none
      fun w h ↦ hpos ⟨s(Sum.inl none, w), h⟩
  have hR : cardinalWeightedDegree ω (Sum.inr none) =
      #(mixedDegreeGraph.neighborSet (Sum.inr none)) :=
    cardinalWeightedDegree_eq_mk_neighborSet_of_infinite ω infinite_neighborSet_inr_none
      fun w h ↦ hpos ⟨s(Sum.inr none, w), h⟩
  rw [hL, hR]
  exact card_neighborSet_inl_none_lt_inr_none.ne

end Papers.arxiv_2304_10208
