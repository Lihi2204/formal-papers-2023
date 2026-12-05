module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cory Johnson, Andrew Lavengood-Ryan,
   "Analysis and Algorithmic Construction of Self-Assembled DNA Complexes", arXiv:2310.04398 (v1),
   https://arxiv.org/abs/2310.04398. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_04398.Orders

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Disconnected Realizations, Component Decompositions, and Degree-1 Leaf Bounds

This module formalizes Subsection 3.2 (`Results.tex` lines 392--553) of Cory Johnson and Andrew
Lavengood-Ryan, *Analysis and Algorithmic Construction of Self-Assembled DNA Complexes*
(`arXiv:2310.04398v1`).

We prove the general arbitrary-pot characterization of disconnected realizations in terms of sums
of proper-order realizing tile distributions across connected components (`\label{thm:disc}`),
establish the forward gcd-$d$ disconnected-order decomposition together with a genuine
counterexample ($e_1 = 9$, $e_2 = 7$, $n = 10 = 4 + 6$) to the unguarded converse and a repaired
$\eta / d$ threshold sufficiency theorem, prove the coprime $\zeta$-sum sufficiency criterion
(`\label{cor:DisconnectedGCD1}`) and verify the complete order and disconnected-order structure of
$P = \{\{a^7\}, \{\hat{a}^4\}, \{\hat{a}\}\}$ ($\zeta = 7$, $m_P = 5$, disconnected realizations at
orders $15$ and $12$), and prove the tree/component degree-sum bound showing that every multigraph
realized with $1 + R_2(e_2 - 1) < R_1$ is disconnected (`\label{thm:pathdisc}`).

## Main declarations

* `Papers.«arxiv-2310.04398».RealizesWithDist.exists_component_sum_of_not_connected`,
  `Papers.«arxiv-2310.04398».exists_disconnected_realizesWithDist_iff`,
  `Papers.«arxiv-2310.04398».realizesDisconnectedOrder_range_iff_exists_sum_dist`,
  `Papers.«arxiv-2310.04398».realizesDisconnectedOrder_iff_exists_sum`: connected-component
  decomposition of tile distributions and disconnected-realization characterizations for arbitrary
  pots.
* `Papers.«arxiv-2310.04398».exists_sum_mul_gcd_of_realizesDisconnectedOrder`,
  `Papers.«arxiv-2310.04398».not_realizesDisconnectedOrder_singleBondPot_nine_seven_ten`,
  `Papers.«arxiv-2310.04398».counterexample_disconnected_gcd_converse`,
  `Papers.«arxiv-2310.04398».realizesDisconnectedOrder_of_sum_dvd_of_ge_etaBound_div`,
  `Papers.«arxiv-2310.04398».realizesDisconnectedOrder_singleBondPot_odd_self_iff`: gcd-$d$
  disconnected-order necessity, $(9, 7)$ order-$10$ counterexample, repaired $\eta / d$
  sufficiency, and odd equal-arm characterization.
* `Papers.«arxiv-2310.04398».realizesDisconnectedOrder_of_coprime_of_sum_ge_lowerDensityBound`,
  `Papers.«arxiv-2310.04398».realizesOrder_singleBondPot_seven_four_iff`,
  `Papers.«arxiv-2310.04398».minOrder_singleBondPot_seven_four`,
  `Papers.«arxiv-2310.04398».lowerDensityBound_singleBondPot_seven_four`,
  `Papers.«arxiv-2310.04398».realizesDisconnectedOrder_singleBondPot_seven_four_fifteen`,
  `Papers.«arxiv-2310.04398».realizesDisconnectedOrder_singleBondPot_seven_four_twelve`,
  `Papers.«arxiv-2310.04398».not_exists_sum_ge_lowerDensityBound_seven_four_twelve`: coprime
  $\zeta$-sum sufficiency and $P = \{\{a^7\}, \{\hat{a}^4\}, \{\hat{a}\}\}$ analysis.
* `Papers.«arxiv-2310.04398».le_one_add_mul_of_connected_of_realizesWithDist`,
  `Papers.«arxiv-2310.04398».not_connected_of_one_add_mul_lt`,
  `Papers.«arxiv-2310.04398».not_connected_of_one_add_mul_lt_vec`: disconnectedness whenever
  $1 + R_2(e_2 - 1) < R_1$.

## Source correspondence

Source file: `Results.tex` (`\label{sec:Results}`, lines 392--553):

* `\label{thm:disc}`, `\label{eqn:tileuni}` (`Results.tex` lines 431--455):
  `RealizesWithDist.exists_component_sum_of_not_connected`,
  `exists_disconnected_realizesWithDist_iff`,
  `realizesDisconnectedOrder_range_iff_exists_sum_dist`,
  `realizesDisconnectedOrder_iff_exists_sum`.
* Unlabeled gcd-$d$ disconnected corollary (`Results.tex` lines 465--482):
  `exists_sum_mul_gcd_of_realizesDisconnectedOrder`,
  `not_realizesDisconnectedOrder_singleBondPot_nine_seven_ten`,
  `counterexample_disconnected_gcd_converse`,
  `realizesDisconnectedOrder_of_sum_dvd_of_ge_etaBound_div`,
  `realizesDisconnectedOrder_singleBondPot_odd_self_iff`.
* `\label{cor:DisconnectedGCD1}` and `(7, 4)` example (`\label{fig:714s12}`, `Results.tex` lines
  497--530):
  `realizesDisconnectedOrder_of_coprime_of_sum_ge_lowerDensityBound`,
  `realizesOrder_singleBondPot_seven_four_iff`, `minOrder_singleBondPot_seven_four`,
  `lowerDensityBound_singleBondPot_seven_four`,
  `realizesDisconnectedOrder_singleBondPot_seven_four_fifteen`,
  `realizesDisconnectedOrder_singleBondPot_seven_four_twelve`,
  `not_exists_sum_ge_lowerDensityBound_seven_four_twelve`.
* `\label{thm:pathdisc}` (`Results.tex` lines 535--546):
  `le_one_add_mul_of_connected_of_realizesWithDist`, `not_connected_of_one_add_mul_lt`,
  `not_connected_of_one_add_mul_lt_vec`.

## Formalization notes

* In the unlabeled corollary following `\label{thm:disc}` (`Results.tex` lines 465--482), the
  forward implication (for $\ell \ge 2$ components, each $n_i = k_i d \ge m_P$) holds
  unconditionally, whereas the converse inherits the omitted nonnegativity constraint from
  `\label{mainthm}`: for $e_1 = 9$, $e_2 = 7$, one has $d = \gcd(10, -6) = 2 \ne 1$ and $m_P = 4$,
  yet $n = 10 = 4 + 6$ ($4 = 2 \cdot 2 \ge m_P$, $6 = 3 \cdot 2 \ge m_P$) admits no disconnected
  realization (`counterexample_disconnected_gcd_converse`), because any disconnected order-$10$
  realization would decompose into realized orders $\ge 4$ summing to $10$, requiring the
  unrealized order $6$. Sufficiency holds whenever each summand $n_i$ is a multiple of $d$ with
  $n_i \ge \eta / d$ (`realizesDisconnectedOrder_of_sum_dvd_of_ge_etaBound_div`).
-/

public section

namespace Papers.arxiv_2310_04398

open Set Graph
open scoped BigOperators Graph

universe u v w

/-! ### Arbitrary-Pot Disconnected Realizations and Component Sum Decompositions -/

section DisjointComponents

variable {ι : Type w}

private def sigmaDisjointGraph {m : ℕ} {α : Fin m → Type u} {β : Fin m → Type v}
    (H : ∀ i : Fin m, Graph (α i) (β i))
    (d : ∀ i : Fin m, AssemblyDesign (H i) ι) :
    Graph (Σ i : Fin m, V(H i)) (Σ i : Fin m, E(H i)) :=
  ofDirectedEdges
    (fun e ↦ ⟨e.1, (d e.1).orientation.tail e.2⟩)
    (fun e ↦ ⟨e.1, (d e.1).orientation.head e.2⟩)

private def sigmaDisjointDesign {m : ℕ} {α : Fin m → Type u} {β : Fin m → Type v}
    (H : ∀ i : Fin m, Graph (α i) (β i))
    (d : ∀ i : Fin m, AssemblyDesign (H i) ι) :
    AssemblyDesign (sigmaDisjointGraph H d) ι :=
  ⟨ofDirectedEdgesOrientation _ _, fun e ↦ (d e.1.1).bondType e.1.2⟩

private theorem fst_eq_of_reachable_sigmaDisjointGraph {m : ℕ} {α : Fin m → Type u}
    {β : Fin m → Type v} (H : ∀ i : Fin m, Graph (α i) (β i))
    (d : ∀ i : Fin m, AssemblyDesign (H i) ι)
    {x y : Σ i : Fin m, V(H i)} (h : (sigmaDisjointGraph H d).Reachable x y) :
    x.1 = y.1 := by
  obtain ⟨-, ⟨p⟩⟩ := Graph.reachable_def.mp h
  clear h
  induction p with
  | nil => rfl
  | cons _ hlink _ ih =>
    rcases (ofDirectedEdges_isLink _ _ _ _ _).mp hlink with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;>
      exact (congrArg Sigma.fst hx).trans ((congrArg Sigma.fst hy).symm.trans ih)

private theorem not_connected_sigmaDisjointGraph {m : ℕ} {α : Fin m → Type u}
    {β : Fin m → Type v} (H : ∀ i : Fin m, Graph (α i) (β i))
    (d : ∀ i : Fin m, AssemblyDesign (H i) ι)
    (hm : 2 ≤ m) (hne : ∀ i : Fin m, V(H i).Nonempty) :
    ¬ (sigmaDisjointGraph H d).Connected := by
  intro hconn
  let i₀ : Fin m := ⟨0, by omega⟩
  let i₁ : Fin m := ⟨1, by omega⟩
  obtain ⟨x₀, hx₀⟩ := hne i₀
  obtain ⟨x₁, hx₁⟩ := hne i₁
  have hr := hconn.reachable (x := ⟨i₀, ⟨x₀, hx₀⟩⟩) (y := ⟨i₁, ⟨x₁, hx₁⟩⟩) trivial trivial
  have h01 : (0 : ℕ) = 1 := congrArg Fin.val (fst_eq_of_reachable_sigmaDisjointGraph H d hr)
  omega

private def castSigmaEdge {m : ℕ} {α : Fin m → Type u} {β : Fin m → Type v}
    {H : ∀ i : Fin m, Graph (α i) (β i)} {i j : Fin m} (hji : j = i) (e : E(H j)) : E(H i) :=
  hji ▸ e

private theorem tileAt_sigmaDisjointDesign {m : ℕ} {α : Fin m → Type u}
    {β : Fin m → Type v} (H : ∀ i : Fin m, Graph (α i) (β i))
    (d : ∀ i : Fin m, AssemblyDesign (H i) ι)
    (hEf : ∀ i : Fin m, E(H i).Finite) (u : V(sigmaDisjointGraph H d)) :
    (sigmaDisjointDesign H d).tileAt u = (d u.1.1).tileAt u.1.2 := by
  have _ : ∀ i : Fin m, Finite E(H i) := fun i ↦ (hEf i).to_subtype
  have hE : E(sigmaDisjointGraph H d).Finite := Set.toFinite _
  rcases u with ⟨⟨i, v⟩, _⟩
  apply Tile.ext_of_counts <;> intro b
  · rw [(sigmaDisjointDesign H d).unhatCount_tileAt hE, (d i).unhatCount_tileAt (hEf i)]
    refine Set.ncard_congr
      (fun e he ↦
        castSigmaEdge (congrArg Sigma.fst (Subtype.ext_iff.mp he.1) : e.1.1 = i) e.1.2)
      (fun e ⟨ht, hb⟩ ↦ by
        rcases e with ⟨⟨j, e'⟩, _⟩
        have hji : j = i := congrArg Sigma.fst (Subtype.ext_iff.mp ht)
        subst hji
        have hv' : (d j).orientation.tail e' = v :=
          eq_of_heq (Sigma.ext_iff.mp (Subtype.ext_iff.mp ht)).2
        exact ⟨hv', hb⟩)
      (fun e₁ e₂ ⟨ht₁, _⟩ ⟨ht₂, _⟩ h ↦ by
        rcases e₁ with ⟨⟨j₁, e₁'⟩, _⟩
        rcases e₂ with ⟨⟨j₂, e₂'⟩, _⟩
        have hj₁ : j₁ = i := congrArg Sigma.fst (Subtype.ext_iff.mp ht₁)
        have hj₂ : j₂ = i := congrArg Sigma.fst (Subtype.ext_iff.mp ht₂)
        subst hj₁; subst hj₂
        exact Subtype.ext (Sigma.ext rfl (heq_of_eq h)))
      (fun e' ⟨ht, hb⟩ ↦
        ⟨⟨⟨i, e'⟩, trivial⟩, ⟨Subtype.ext (Sigma.ext rfl (heq_of_eq ht)), hb⟩, rfl⟩)
  · rw [(sigmaDisjointDesign H d).hatCount_tileAt hE, (d i).hatCount_tileAt (hEf i)]
    refine Set.ncard_congr
      (fun e he ↦
        castSigmaEdge (congrArg Sigma.fst (Subtype.ext_iff.mp he.1) : e.1.1 = i) e.1.2)
      (fun e ⟨hh, hb⟩ ↦ by
        rcases e with ⟨⟨j, e'⟩, _⟩
        have hji : j = i := congrArg Sigma.fst (Subtype.ext_iff.mp hh)
        subst hji
        have hv' : (d j).orientation.head e' = v :=
          eq_of_heq (Sigma.ext_iff.mp (Subtype.ext_iff.mp hh)).2
        exact ⟨hv', hb⟩)
      (fun e₁ e₂ ⟨hh₁, _⟩ ⟨hh₂, _⟩ h ↦ by
        rcases e₁ with ⟨⟨j₁, e₁'⟩, _⟩
        rcases e₂ with ⟨⟨j₂, e₂'⟩, _⟩
        have hj₁ : j₁ = i := congrArg Sigma.fst (Subtype.ext_iff.mp hh₁)
        have hj₂ : j₂ = i := congrArg Sigma.fst (Subtype.ext_iff.mp hh₂)
        subst hj₁; subst hj₂
        exact Subtype.ext (Sigma.ext rfl (heq_of_eq h)))
      (fun e' ⟨hh, hb⟩ ↦
        ⟨⟨⟨i, e'⟩, trivial⟩, ⟨Subtype.ext (Sigma.ext rfl (heq_of_eq hh)), hb⟩, rfl⟩)

private theorem sigma_set_ncard_eq_sum {m : ℕ} {X : Fin m → Type*} [∀ i, Finite (X i)]
    (P : ∀ i : Fin m, X i → Prop) :
    {u : Σ i : Fin m, X i | P u.1 u.2}.ncard =
      ∑ i : Fin m, {x : X i | P i x}.ncard := by
  classical
  let _ : ∀ i, Fintype (X i) := fun i ↦ Fintype.ofFinite (X i)
  have hL : {u : Σ i : Fin m, X i | P u.1 u.2}.ncard =
      (Finset.univ.filter fun u : Σ i : Fin m, X i ↦ P u.1 u.2).card := by
    rw [← Set.ncard_coe_finset]; congr 1; ext u; simp
  have hR : ∀ i : Fin m, {x : X i | P i x}.ncard = (Finset.univ.filter (P i)).card := fun i ↦ by
    rw [← Set.ncard_coe_finset]; congr 1; ext x; simp
  simp_rw [hL, hR, Finset.card_filter, Fintype.sum_sigma]

private theorem ncard_vertexSet_sigmaDisjointGraph {m : ℕ} {α : Fin m → Type u}
    {β : Fin m → Type v} (H : ∀ i : Fin m, Graph (α i) (β i))
    (d : ∀ i : Fin m, AssemblyDesign (H i) ι) (hVf : ∀ i : Fin m, V(H i).Finite) :
    V(sigmaDisjointGraph H d).ncard = ∑ i : Fin m, V(H i).ncard := by
  classical
  let _ : ∀ i : Fin m, Fintype V(H i) := fun i ↦ (hVf i).fintype
  change (Set.univ : Set (Σ i : Fin m, V(H i))).ncard = ∑ i : Fin m, V(H i).ncard
  rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_sigma]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]

private theorem tileCount_sigmaDisjointDesign {m : ℕ} {α : Fin m → Type u}
    {β : Fin m → Type v} (H : ∀ i : Fin m, Graph (α i) (β i))
    (d : ∀ i : Fin m, AssemblyDesign (H i) ι)
    (hVf : ∀ i : Fin m, V(H i).Finite) (hEf : ∀ i : Fin m, E(H i).Finite) (t : Tile ι) :
    (sigmaDisjointDesign H d).tileCount t = ∑ i : Fin m, (d i).tileCount t := by
  classical
  let _ : ∀ i : Fin m, Finite V(H i) := fun i ↦ (hVf i).to_subtype
  simp only [AssemblyDesign.tileCount_def]
  have hcongr :
      {u : V(sigmaDisjointGraph H d) | (sigmaDisjointDesign H d).tileAt u = t}.ncard =
        {w : Σ i : Fin m, V(H i) | (d w.1).tileAt w.2 = t}.ncard :=
    Set.ncard_congr (fun u _ ↦ u.1)
      (fun u hu ↦ by simpa only [Set.mem_ofPred_eq, tileAt_sigmaDisjointDesign H d hEf u] using hu)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun w hw ↦ ⟨⟨w, trivial⟩,
        by simpa only [Set.mem_ofPred_eq, tileAt_sigmaDisjointDesign H d hEf] using hw, rfl⟩)
  rw [hcongr, sigma_set_ncard_eq_sum (fun i v ↦ (d i).tileAt v = t)]

private noncomputable def componentVertexEquiv {α : Type u} {β : Type v} {G : Graph α β}
    {m : ℕ} (eC : Fin m ≃ G.ConnectedComponent) :
    (Σ i : Fin m, V((eC i).1)) ≃ V(G) where
  toFun u := ⟨u.2.1, (eC u.1).property.le.vertexSet_mono u.2.2⟩
  invFun v :=
    ⟨eC.symm (G.connectedComponentOf v.1 v.2),
      ⟨v.1, by
        rw [eC.apply_symm_apply]
        exact G.mem_vertexSet_connectedComponentOf_self v.2⟩⟩
  left_inv := fun ⟨i, ⟨x, hx⟩⟩ ↦ by
    have hC : eC i = G.connectedComponentOf x ((eC i).property.le.vertexSet_mono hx) :=
      (eC i).eq_connectedComponentOf hx
    have hi : eC.symm (G.connectedComponentOf x ((eC i).property.le.vertexSet_mono hx)) = i :=
      eC.symm_apply_eq.mpr hC.symm
    have hsub : ∀ {j : Fin m} (hj : j = i) (hx' : x ∈ V((eC j).1)),
        (⟨j, ⟨x, hx'⟩⟩ : Σ k : Fin m, V((eC k).1)) = ⟨i, ⟨x, hx⟩⟩ := by
      intro j hj hx'; subst hj; rfl
    exact hsub hi _
  right_inv _ := rfl

/-- Connected-component decomposition of a disconnected multigraph `G` realized by `tiles` with
tile distribution `R`: the `m = G.componentCount ≥ 2` connected components of `G` are closed
connected subgraphs realizing proper-order tile distributions `R_part i` that sum to `R`. -/
theorem RealizesWithDist.exists_component_sum_of_not_connected {α : Type u} {β : Type v}
    {p : ℕ} {tiles : Fin p → Tile ι} {G : Graph α β} {R : Fin p → ℕ}
    (hR : RealizesWithDist tiles G R) (hdisc : ¬ G.Connected) :
    ∃ (m : ℕ) (H : Fin m → Graph α β) (R_part : Fin m → Fin p → ℕ),
      2 ≤ m ∧ R = ∑ i : Fin m, R_part i ∧
      (∑ i : Fin m, V(H i).ncard = V(G).ncard) ∧
      ∀ i : Fin m, H i ≤c G ∧ (H i).Connected ∧
        RealizesWithDist tiles (H i) (R_part i) ∧ V(H i).ncard < V(G).ncard := by
  classical
  obtain ⟨hVf, hVne, hEf, d, hv, hcount⟩ := (realizesWithDist_def tiles G R).mp hR
  let _ : Fintype V(G) := hVf.fintype
  have _ : Finite G.ConnectedComponent := inferInstance
  let _ : Fintype G.ConnectedComponent := Fintype.ofFinite G.ConnectedComponent
  let m := Fintype.card G.ConnectedComponent
  have hm_eq : m = G.componentCount := by
    rw [componentCount_def, Nat.card_eq_fintype_card]
  have hm_ne_zero : m ≠ 0 := by
    rw [hm_eq, ne_eq, componentCount_eq_zero_iff]
    exact hVne.ne_empty
  have hm_ne_one : m ≠ 1 := by
    rw [hm_eq, ne_eq, componentCount_eq_one_iff]
    exact hdisc
  have hm2 : 2 ≤ m := by omega
  let eC : Fin m ≃ G.ConnectedComponent := (Fintype.equivFin G.ConnectedComponent).symm
  let H : Fin m → Graph α β := fun i ↦ (eC i).1
  have hClosed : ∀ i : Fin m, H i ≤c G := fun i ↦ (eC i).property.isClosedSubgraph
  have hConn : ∀ i : Fin m, (H i).Connected := fun i ↦ (eC i).property.connected
  have hHne : ∀ i : Fin m, V(H i).Nonempty := fun i ↦ (eC i).property.nonempty
  have hHVf : ∀ i : Fin m, V(H i).Finite := fun i ↦ hVf.subset (hClosed i).le.vertexSet_mono
  have hHEf : ∀ i : Fin m, E(H i).Finite := fun i ↦ hEf.subset (hClosed i).le.edgeSet_mono
  let _ : ∀ i : Fin m, Fintype V(H i) := fun i ↦ (hHVf i).fintype
  let _ : ∀ i : Fin m, Finite V(H i) := fun i ↦ (hHVf i).to_subtype
  let d_part : ∀ i : Fin m, AssemblyDesign (H i) ι := fun i ↦ d.restrictClosed (hClosed i)
  let R_part : Fin m → Fin p → ℕ := fun i k ↦ (d_part i).tileCount (tiles k)
  let eV := componentVertexEquiv eC
  have hsum_V : ∑ i : Fin m, V(H i).ncard = V(G).ncard := by
    have hcard_sigma : Fintype.card (Σ i : Fin m, V(H i)) = Fintype.card V(G) :=
      Fintype.card_congr eV
    rw [Fintype.card_sigma] at hcard_sigma
    have hVi : ∀ i : Fin m, V(H i).ncard = Fintype.card V(H i) := fun i ↦ by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    have hVG : V(G).ncard = Fintype.card V(G) := by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    simp_rw [hVi, hVG, hcard_sigma]
  have hsum_R : R = ∑ i : Fin m, R_part i := by
    funext k
    rw [Finset.sum_apply, ← hcount k, AssemblyDesign.tileCount_def]
    simp only [R_part, AssemblyDesign.tileCount_def]
    have hbij :
        {v : V(G) | d.tileAt v = tiles k}.ncard =
          {u : Σ i : Fin m, V(H i) | (d_part u.1).tileAt u.2 = tiles k}.ncard :=
      Set.ncard_congr (fun v _ ↦ eV.symm v)
        (fun v hv_eq ↦ by
          have hu := eV.apply_symm_apply v
          have ht := d.tileAt_restrictClosed (hClosed (eV.symm v).1) hEf (eV.symm v).2
          change (d_part (eV.symm v).1).tileAt (eV.symm v).2 = tiles k
          rw [ht]
          exact (congrArg d.tileAt hu).trans hv_eq)
        (fun _ _ _ _ h ↦ eV.symm.injective h)
        (fun u hu_eq ↦
          ⟨eV u, by
            have ht := d.tileAt_restrictClosed (hClosed u.1) hEf u.2
            exact ht.symm.trans hu_eq, eV.symm_apply_apply u⟩)
    rw [hbij, sigma_set_ncard_eq_sum (fun i v ↦ (d_part i).tileAt v = tiles k)]
  refine ⟨m, H, R_part, hm2, hsum_R, hsum_V, fun i ↦ ⟨hClosed i, hConn i, ?_, ?_⟩⟩
  · rw [realizesWithDist_def]
    refine ⟨hHVf i, hHne i, hHEf i, d_part i, fun w ↦ ?_, fun _ ↦ rfl⟩
    rw [d.tileAt_restrictClosed (hClosed i) hEf w]
    exact hv ⟨w.1, (hClosed i).le.vertexSet_mono w.2⟩
  · let j : Fin m := if i.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hij : i ≠ j := by
      intro h; have hv_eq := congrArg Fin.val h; dsimp [j] at hv_eq
      split_ifs at hv_eq <;> dsimp at hv_eq <;> omega
    have hj_pos : 0 < V(H j).ncard := (Set.ncard_pos (hHVf j)).mpr (hHne j)
    have hpair : V(H i).ncard + V(H j).ncard ≤ ∑ l : Fin m, V(H l).ncard := by
      simpa [Finset.sum_pair hij] using
        Finset.sum_le_sum_of_subset (f := fun l ↦ V(H l).ncard) (Finset.subset_univ {i, j})
    omega

/-- Arbitrary-pot tile-distribution characterization of disconnected realizations: for an injective
tile family `tiles : Fin p → Tile ι`, `R` realizes a disconnected multigraph of order `n` if and
only if `∑ k, R k = n` and `R` decomposes as a nonempty sum `∑ i : Fin m, R_part i` (`1 ≤ m`) of
tile distributions `R_part i` each realizing a multigraph of order strictly less than `n`. -/
theorem exists_disconnected_realizesWithDist_iff {p : ℕ} {tiles : Fin p → Tile ι}
    (htiles : Function.Injective tiles) (R : Fin p → ℕ) (n : ℕ) :
    (∃ (α β : Type) (G : Graph α β),
      RealizesWithDist tiles G R ∧ ¬ G.Connected ∧ V(G).ncard = n) ↔
      ∑ k : Fin p, R k = n ∧
        ∃ (m : ℕ) (R_part : Fin m → Fin p → ℕ),
          1 ≤ m ∧ R = ∑ i : Fin m, R_part i ∧
          ∀ i : Fin m, ∃ (α β : Type) (H : Graph α β),
            RealizesWithDist tiles H (R_part i) ∧ V(H).ncard < n := by
  constructor
  · rintro ⟨α, β, G, hR, hdisc, rfl⟩
    refine ⟨sum_eq_ncard_of_realizesWithDist htiles hR, ?_⟩
    obtain ⟨m, H, R_part, hm2, hsum_R, _, hparts⟩ :=
      hR.exists_component_sum_of_not_connected hdisc
    refine ⟨m, R_part, by omega, hsum_R, fun i ↦ ?_⟩
    obtain ⟨_, _, hRi, hlt⟩ := hparts i
    exact ⟨α, β, H i, hRi, hlt⟩
  · rintro ⟨hsum_n, m, R_part, hm1, hsum_R, hparts⟩
    choose α β H hH using hparts
    have hH_ex : ∀ i : Fin m, V(H i).Finite ∧ V(H i).Nonempty ∧ E(H i).Finite ∧
        ∃ d : AssemblyDesign (H i) ι,
          (∀ v : V(H i), d.tileAt v ∈ Set.range tiles) ∧
            ∀ k : Fin p, d.tileCount (tiles k) = R_part i k :=
      fun i ↦ (realizesWithDist_def tiles (H i) (R_part i)).mp (hH i).1
    have hm2 : 2 ≤ m := by
      rcases eq_or_ne m 1 with rfl | hm_ne
      · obtain ⟨hR₀, hlt₀⟩ := hH 0
        have hsum₀ := sum_eq_ncard_of_realizesWithDist htiles hR₀
        have hR_eq : R = R_part 0 := by
          funext k; simp [hsum_R]
        rw [← hR_eq, hsum_n] at hsum₀
        omega
      · omega
    have hVf : ∀ i : Fin m, V(H i).Finite := fun i ↦ (hH_ex i).1
    have hVne : ∀ i : Fin m, V(H i).Nonempty := fun i ↦ (hH_ex i).2.1
    have hEf : ∀ i : Fin m, E(H i).Finite := fun i ↦ (hH_ex i).2.2.1
    choose d hv hcount using fun i ↦ (hH_ex i).2.2.2
    let G := sigmaDisjointGraph H d
    let D := sigmaDisjointDesign H d
    have _ : ∀ i : Fin m, Finite V(H i) := fun i ↦ (hVf i).to_subtype
    have _ : ∀ i : Fin m, Finite E(H i) := fun i ↦ (hEf i).to_subtype
    obtain ⟨x₀, hx₀⟩ := hVne ⟨0, by omega⟩
    have hdisc : ¬ G.Connected := not_connected_sigmaDisjointGraph H d hm2 hVne
    have hcard_G : V(G).ncard = n := by
      rw [ncard_vertexSet_sigmaDisjointGraph H d hVf]
      have hpart_sum : ∀ i : Fin m, V(H i).ncard = ∑ k : Fin p, R_part i k := fun i ↦
        (sum_eq_ncard_of_realizesWithDist htiles (hH i).1).symm
      simp_rw [hpart_sum]
      rw [Finset.sum_comm, ← hsum_n]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simpa [Finset.sum_apply] using (congrFun hsum_R k).symm
    have hdist_G : RealizesWithDist tiles G R := by
      rw [realizesWithDist_def]
      refine ⟨Set.toFinite _, ⟨⟨⟨0, by omega⟩, ⟨x₀, hx₀⟩⟩, trivial⟩, Set.toFinite _, D,
        fun u ↦ ?_, fun k ↦ ?_⟩
      · rw [tileAt_sigmaDisjointDesign H d hEf u]
        exact hv u.1.1 u.1.2
      · rw [tileCount_sigmaDisjointDesign H d hVf hEf (tiles k)]
        simp_rw [hcount _ k]
        simpa [Finset.sum_apply] using (congrFun hsum_R k).symm
    exact ⟨_, _, G, hdist_G, hdisc, hcard_G⟩

/-- Pot-level characterization of disconnected orders for an injective finite tile family `tiles`:
`Set.range tiles` realizes a disconnected multigraph of order `n` if and only if for at least one
tile distribution `R` summing to `n`, `R` is a nonempty sum of proper-order realizing tile
distributions. -/
theorem realizesDisconnectedOrder_range_iff_exists_sum_dist {p : ℕ} {tiles : Fin p → Tile ι}
    (htiles : Function.Injective tiles) (n : ℕ) :
    RealizesDisconnectedOrder (Set.range tiles) n ↔
      ∃ R : Fin p → ℕ, ∑ k : Fin p, R k = n ∧
        ∃ (m : ℕ) (R_part : Fin m → Fin p → ℕ),
          1 ≤ m ∧ R = ∑ i : Fin m, R_part i ∧
          ∀ i : Fin m, ∃ (α β : Type) (H : Graph α β),
            RealizesWithDist tiles H (R_part i) ∧ V(H).ncard < n := by
  rw [realizesDisconnectedOrder_def]
  constructor
  · rintro ⟨α, β, G, hG, hdisc, hn⟩
    obtain ⟨R, hR⟩ := hG.exists_realizesWithDist
    exact ⟨R, (exists_disconnected_realizesWithDist_iff htiles R n).mp ⟨α, β, G, hR, hdisc, hn⟩⟩
  · rintro ⟨R, hR_rhs⟩
    obtain ⟨α, β, G, hR, hdisc, hn⟩ :=
      (exists_disconnected_realizesWithDist_iff htiles R n).mpr hR_rhs
    exact ⟨α, β, G, hR.realizes, hdisc, hn⟩

/-- General pot-order decomposition of disconnected realizations for an arbitrary pot `P`: `P`
realizes a disconnected multigraph of order `n` if and only if `n` is the sum of `ℓ ≥ 2` orders each
realized by `P`. -/
theorem realizesDisconnectedOrder_iff_exists_sum (P : Set (Tile ι)) (n : ℕ) :
    RealizesDisconnectedOrder P n ↔
      ∃ (ℓ : ℕ) (n_part : Fin ℓ → ℕ),
        2 ≤ ℓ ∧ ∑ i : Fin ℓ, n_part i = n ∧ ∀ i : Fin ℓ, RealizesOrder P (n_part i) := by
  classical
  constructor
  · rw [realizesDisconnectedOrder_def]
    rintro ⟨α, β, G, hG, hdisc, rfl⟩
    obtain ⟨hVf, hVne, hEf, d, hv⟩ := (realizes_def P G).mp hG
    let _ : Fintype V(G) := hVf.fintype
    have _ : Finite G.ConnectedComponent := inferInstance
    let _ : Fintype G.ConnectedComponent := Fintype.ofFinite G.ConnectedComponent
    let ℓ := Fintype.card G.ConnectedComponent
    have hℓ_eq : ℓ = G.componentCount := by
      rw [componentCount_def, Nat.card_eq_fintype_card]
    have hℓ0 : ℓ ≠ 0 := by rw [hℓ_eq, ne_eq, componentCount_eq_zero_iff]; exact hVne.ne_empty
    have hℓ1 : ℓ ≠ 1 := by rw [hℓ_eq, ne_eq, componentCount_eq_one_iff]; exact hdisc
    let eC : Fin ℓ ≃ G.ConnectedComponent := (Fintype.equivFin G.ConnectedComponent).symm
    let H : Fin ℓ → Graph α β := fun i ↦ (eC i).1
    have hClosed : ∀ i : Fin ℓ, H i ≤c G := fun i ↦ (eC i).property.isClosedSubgraph
    have hHVf : ∀ i : Fin ℓ, V(H i).Finite := fun i ↦ hVf.subset (hClosed i).le.vertexSet_mono
    let _ : ∀ i : Fin ℓ, Fintype V(H i) := fun i ↦ (hHVf i).fintype
    have hsum : ∑ i : Fin ℓ, V(H i).ncard = V(G).ncard := by
      have hcard_sigma : Fintype.card (Σ i : Fin ℓ, V(H i)) = Fintype.card V(G) :=
        Fintype.card_congr (componentVertexEquiv eC)
      rw [Fintype.card_sigma] at hcard_sigma
      have hVi : ∀ i : Fin ℓ, V(H i).ncard = Fintype.card V(H i) := fun i ↦ by
        rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
      have hVG : V(G).ncard = Fintype.card V(G) := by
        rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
      simp_rw [hVi, hVG, hcard_sigma]
    refine ⟨ℓ, fun i ↦ V(H i).ncard, by omega, hsum, fun i ↦ ?_⟩
    have hHi : Realizes P (H i) :=
      (realizes_def P (H i)).mpr
        ⟨hHVf i, (eC i).property.nonempty, hEf.subset (hClosed i).le.edgeSet_mono,
          d.restrictClosed (hClosed i), fun w ↦ by
            rw [d.tileAt_restrictClosed (hClosed i) hEf w]
            exact hv ⟨w.1, (hClosed i).le.vertexSet_mono w.2⟩⟩
    exact hHi.realizesOrder
  · rintro ⟨ℓ, n_part, hℓ, hsum, hreal⟩
    choose α β H hH hcard using fun i ↦ (realizesOrder_def P (n_part i)).mp (hreal i)
    have hH_ex : ∀ i : Fin ℓ, V(H i).Finite ∧ V(H i).Nonempty ∧ E(H i).Finite ∧
        ∃ d : AssemblyDesign (H i) ι, ∀ v : V(H i), d.tileAt v ∈ P :=
      fun i ↦ (realizes_def P (H i)).mp (hH i)
    have hVf : ∀ i : Fin ℓ, V(H i).Finite := fun i ↦ (hH_ex i).1
    have hVne : ∀ i : Fin ℓ, V(H i).Nonempty := fun i ↦ (hH_ex i).2.1
    have hEf : ∀ i : Fin ℓ, E(H i).Finite := fun i ↦ (hH_ex i).2.2.1
    choose d hv using fun i ↦ (hH_ex i).2.2.2
    let G := sigmaDisjointGraph H d
    let D := sigmaDisjointDesign H d
    have _ : ∀ i : Fin ℓ, Finite V(H i) := fun i ↦ (hVf i).to_subtype
    have _ : ∀ i : Fin ℓ, Finite E(H i) := fun i ↦ (hEf i).to_subtype
    obtain ⟨x₀, hx₀⟩ := hVne ⟨0, by omega⟩
    have hG : Realizes P G :=
      (realizes_def P G).mpr
        ⟨Set.toFinite _, ⟨⟨⟨0, by omega⟩, ⟨x₀, hx₀⟩⟩, trivial⟩, Set.toFinite _, D, fun u ↦ by
          rw [tileAt_sigmaDisjointDesign H d hEf u]; exact hv u.1.1 u.1.2⟩
    have hn : V(G).ncard = n := by
      rw [ncard_vertexSet_sigmaDisjointGraph H d hVf]
      simp_rw [hcard]
      exact hsum
    exact hG.realizesDisconnectedOrder_of_eq (not_connected_sigmaDisjointGraph H d hℓ hVne) hn

end DisjointComponents

/-! ### Disconnected Orders of `singleBondPot`, Counterexample, Repair, and `(7, 4)` Example -/

/-- Forward necessity of gcd-$d$ component divisibility for disconnected realizations (`0 < e₁`,
`1 < e₂`): every disconnected order `n` realized by `singleBondPot e₁ e₂` decomposes into `ℓ ≥ 2`
summands `n_part i = k_part i * d` (`0 < k_part i`, `minOrder ≤ n_part i`). -/
theorem exists_sum_mul_gcd_of_realizesDisconnectedOrder {e₁ e₂ : ℕ} (he₁ : 0 < e₁) (he₂ : 1 < e₂)
    {n : ℕ} (hn : RealizesDisconnectedOrder (singleBondPot e₁ e₂) n) :
    ∃ (ℓ : ℕ) (n_part k_part : Fin ℓ → ℕ),
      2 ≤ ℓ ∧ n = ∑ i : Fin ℓ, n_part i ∧
      ∀ i : Fin ℓ, 0 < k_part i ∧
        n_part i = k_part i * Int.gcd ((e₁ : ℤ) + 1) (-(e₂ : ℤ) + 1) ∧
        minOrder (singleBondPot e₁ e₂) ≤ n_part i := by
  obtain ⟨ℓ, n_part, hℓ, hsum, hreal⟩ :=
    (realizesDisconnectedOrder_iff_exists_sum (singleBondPot e₁ e₂) n).mp hn
  choose k_part hk_pos hk_eq hk_min using fun i ↦
    exists_mul_gcd_and_minOrder_le_of_realizesOrder he₁ he₂ (hreal i)
  exact ⟨ℓ, n_part, k_part, hℓ, hsum.symm, fun i ↦ ⟨hk_pos i, hk_eq i, hk_min i⟩⟩

/-- Order `10` is realized by `singleBondPot 9 7` (e.g. star distribution `(1, 0, 9)`), yet
`singleBondPot 9 7` realizes no disconnected multigraph of order `10`. -/
theorem not_realizesDisconnectedOrder_singleBondPot_nine_seven_ten :
    RealizesOrder (singleBondPot 9 7) 10 ∧ ¬ RealizesDisconnectedOrder (singleBondPot 9 7) 10 := by
  refine ⟨by simpa using
      realizesOrder_singleBondPot_one_add (by decide : 0 < 9) (by decide : 1 < 7),
    fun hdisc ↦ ?_⟩
  obtain ⟨ℓ, n_part, hℓ, hsum, hreal⟩ :=
    (realizesDisconnectedOrder_iff_exists_sum (singleBondPot 9 7) 10).mp hdisc
  let i₀ : Fin ℓ := ⟨0, by omega⟩
  let i₁ : Fin ℓ := ⟨1, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := Fin.ne_of_val_ne Nat.zero_ne_one
  have hpair : n_part i₀ + n_part i₁ ≤ 10 := by
    rw [← hsum]
    simpa [Finset.sum_pair hi₀₁] using
      Finset.sum_le_sum_of_subset (f := n_part) (Finset.subset_univ {i₀, i₁})
  have hpos₁ : 0 < n_part i₁ := (hreal i₁).pos
  have hpos₀ : 0 < n_part i₀ := (hreal i₀).pos
  have hmem₀ : n_part i₀ ∈ ({4, 8} : Set ℕ) :=
    realizesOrder_singleBondPot_nine_seven_lt_ten ▸ ⟨by omega, hreal i₀⟩
  have hmem₁ : n_part i₁ ∈ ({4, 8} : Set ℕ) :=
    realizesOrder_singleBondPot_nine_seven_lt_ten ▸ ⟨by omega, hreal i₁⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem₀ hmem₁
  rcases eq_or_lt_of_le hℓ with rfl | hℓ3
  · rw [Fin.sum_univ_two] at hsum
    change n_part i₀ + n_part i₁ = 10 at hsum
    rcases hmem₀ with h0 | h0 <;> rcases hmem₁ with h1 | h1 <;> omega
  · let i₂ : Fin ℓ := ⟨2, by omega⟩
    have hmin₀ : 4 ≤ n_part i₀ :=
      minOrder_singleBondPot_nine_seven ▸ minOrder_le_of_realizesOrder (hreal i₀)
    have hmin₁ : 4 ≤ n_part i₁ :=
      minOrder_singleBondPot_nine_seven ▸ minOrder_le_of_realizesOrder (hreal i₁)
    have hmin₂ : 4 ≤ n_part i₂ :=
      minOrder_singleBondPot_nine_seven ▸ minOrder_le_of_realizesOrder (hreal i₂)
    have h3 : n_part i₀ + n_part i₁ + n_part i₂ ≤ 10 := by
      rw [← hsum]
      have hsub : ({i₀, i₁, i₂} : Finset (Fin ℓ)) ⊆ Finset.univ := Finset.subset_univ _
      have hs := Finset.sum_le_sum_of_subset (f := n_part) hsub
      have hcard3 : ({i₀, i₁, i₂} : Finset (Fin ℓ)).sum n_part =
          n_part i₀ + n_part i₁ + n_part i₂ := by
        rw [Finset.sum_insert (by simp [i₀, i₁, i₂]),
          Finset.sum_insert (by simp [i₁, i₂]), Finset.sum_singleton, add_assoc]
      linarith
    omega

/-- Counterexample to the unguarded converse of the gcd-$d$ disconnected-order corollary: at
`e₁ = 9`, `e₂ = 7` (`0 < e₁`, `1 < e₂`, `e₂ ≤ e₁`), `d = Int.gcd (9 + 1) (-7 + 1) = 2 ≠ 1` and
`minOrder (singleBondPot 9 7) = 4`, and `10 = 4 + 6` has `ℓ = 2` summands `4 = 2 * 2 ≥ 4` and
`6 = 3 * 2 ≥ 4`, yet `singleBondPot 9 7` realizes no disconnected multigraph of order `10`. -/
theorem counterexample_disconnected_gcd_converse :
    ∃ (e₁ e₂ d ℓ n : ℕ) (n_part k_part : Fin ℓ → ℕ),
      0 < e₁ ∧ 1 < e₂ ∧ e₂ ≤ e₁ ∧ 2 ≤ ℓ ∧
      Int.gcd ((e₁ : ℤ) + 1) (-(e₂ : ℤ) + 1) = d ∧ d ≠ 1 ∧
      n = ∑ i : Fin ℓ, n_part i ∧
      (∀ i : Fin ℓ, 0 < k_part i ∧ n_part i = k_part i * d ∧
        minOrder (singleBondPot e₁ e₂) ≤ n_part i) ∧
      ¬ RealizesDisconnectedOrder (singleBondPot e₁ e₂) n := by
  refine ⟨9, 7, 2, 2, 10, ![4, 6], ![2, 3], by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, fun i ↦ ?_,
    not_realizesDisconnectedOrder_singleBondPot_nine_seven_ten.2⟩
  fin_cases i <;>
    exact ⟨by decide, by decide, minOrder_singleBondPot_nine_seven.le.trans (by decide)⟩

/-- Repaired gcd-$d$ disconnected-order threshold sufficiency theorem: if `0 < e₁`, `1 < e₂`,
`2 ≤ ℓ`, `n = ∑ i : Fin ℓ, n_part i`, and every `n_part i` is a multiple of
`d = Int.gcd ((e₁ : ℤ) + 1) (-(e₂ : ℤ) + 1)` satisfying `etaBound e₁ e₂ / d ≤ n_part i`, then
`singleBondPot e₁ e₂` realizes a disconnected multigraph of order `n`. -/
theorem realizesDisconnectedOrder_of_sum_dvd_of_ge_etaBound_div {e₁ e₂ ℓ : ℕ}
    (he₁ : 0 < e₁) (he₂ : 1 < e₂) (hℓ : 2 ≤ ℓ) {n : ℕ} {n_part : Fin ℓ → ℕ}
    (hn : n = ∑ i : Fin ℓ, n_part i)
    (hdvd : ∀ i : Fin ℓ, Int.gcd ((e₁ : ℤ) + 1) (-(e₂ : ℤ) + 1) ∣ n_part i)
    (hη : ∀ i : Fin ℓ,
      etaBound e₁ e₂ / (Int.gcd ((e₁ : ℤ) + 1) (-(e₂ : ℤ) + 1) : ℝ) ≤ (n_part i : ℝ)) :
    RealizesDisconnectedOrder (singleBondPot e₁ e₂) n :=
  (realizesDisconnectedOrder_iff_exists_sum (singleBondPot e₁ e₂) n).mpr
    ⟨ℓ, n_part, hℓ, hn.symm, fun i ↦
      realizesOrder_of_dvd_of_ge_etaBound_div he₁ he₂ (hdvd i) (hη i)⟩

/-- Exact disconnected-order characterization when `1 < e₁`, `Odd e₁`, and `e₁ = e₂`:
`singleBondPot e₁ e₂` realizes a disconnected multigraph of order `n` if and only if `4 ≤ n` and
`Even n`. -/
theorem realizesDisconnectedOrder_singleBondPot_odd_self_iff {e₁ e₂ : ℕ}
    (he₁ : 1 < e₁) (hodd : Odd e₁) (heq : e₁ = e₂) (n : ℕ) :
    RealizesDisconnectedOrder (singleBondPot e₁ e₂) n ↔ 4 ≤ n ∧ Even n := by
  rw [realizesDisconnectedOrder_iff_exists_sum]
  constructor
  · rintro ⟨ℓ, n_part, hℓ, rfl, hreal⟩
    have h2 : ∀ i : Fin ℓ, 2 ≤ n_part i ∧ Even (n_part i) := fun i ↦ by
      obtain ⟨hpos, hev⟩ := (realizesOrder_singleBondPot_odd_self_iff he₁ hodd heq _).mp (hreal i)
      obtain ⟨k, hk⟩ := hev
      exact ⟨by omega, ⟨k, hk⟩⟩
    let i₀ : Fin ℓ := ⟨0, by omega⟩
    let i₁ : Fin ℓ := ⟨1, by omega⟩
    have hi₀₁ : i₀ ≠ i₁ := Fin.ne_of_val_ne Nat.zero_ne_one
    have hpair : n_part i₀ + n_part i₁ ≤ ∑ i : Fin ℓ, n_part i := by
      simpa [Finset.sum_pair hi₀₁] using
        Finset.sum_le_sum_of_subset (f := n_part) (Finset.subset_univ {i₀, i₁})
    have h4 : 4 ≤ ∑ i : Fin ℓ, n_part i := by linarith [(h2 i₀).1, (h2 i₁).1]
    refine ⟨h4, ?_⟩
    rw [even_iff_two_dvd]
    exact Finset.dvd_sum fun i _ ↦ even_iff_two_dvd.mp (h2 i).2
  · rintro ⟨h4, k, rfl⟩
    refine ⟨2, ![2, 2 * k - 2], le_rfl, by simp [Fin.sum_univ_two]; omega, fun i ↦ ?_⟩
    fin_cases i
    · exact (realizesOrder_singleBondPot_odd_self_iff he₁ hodd heq 2).mpr ⟨by decide, ⟨1, rfl⟩⟩
    · exact (realizesOrder_singleBondPot_odd_self_iff he₁ hodd heq (2 * k - 2)).mpr
        ⟨by omega, ⟨k - 1, by omega⟩⟩

/-- Coprime $\zeta$-sum disconnected-order theorem: if `0 < e₁`, `1 < e₂`,
$\gcd(e_1 + 1, -e_2 + 1) = 1$, `2 ≤ ℓ`, `n = ∑ i : Fin ℓ, n_part i`, and every summand satisfies
`lowerDensityBound (singleBondPot e₁ e₂) ≤ n_part i`, then `singleBondPot e₁ e₂` realizes a
disconnected multigraph of order `n`. -/
theorem realizesDisconnectedOrder_of_coprime_of_sum_ge_lowerDensityBound {e₁ e₂ ℓ : ℕ}
    (he₁ : 0 < e₁) (he₂ : 1 < e₂)
    (hcop : Int.gcd ((e₁ : ℤ) + 1) (-(e₂ : ℤ) + 1) = 1) (hℓ : 2 ≤ ℓ)
    {n : ℕ} {n_part : Fin ℓ → ℕ} (hn : n = ∑ i : Fin ℓ, n_part i)
    (hζ : ∀ i : Fin ℓ, lowerDensityBound (singleBondPot e₁ e₂) ≤ n_part i) :
    RealizesDisconnectedOrder (singleBondPot e₁ e₂) n := by
  have hne := lowerDensitySet_nonempty_of_coprime he₁ he₂ hcop
  exact (realizesDisconnectedOrder_iff_exists_sum (singleBondPot e₁ e₂) n).mpr
    ⟨ℓ, n_part, hℓ, hn.symm, fun i ↦ realizesOrder_of_lowerDensityBound_le hne (hζ i)⟩

/-- Complete classification of orders realized by `singleBondPot 7 4`
($P = \{\{a^7\}, \{\hat{a}^4\}, \{\hat{a}\}\}$): order `n` is realized if and only if `n = 5` or
`7 ≤ n`. -/
theorem realizesOrder_singleBondPot_seven_four_iff (n : ℕ) :
    RealizesOrder (singleBondPot 7 4) n ↔ n = 5 ∨ 7 ≤ n := by
  rw [realizesOrder_singleBondPot_iff_diophantine (by decide : 0 < 7) (by decide : 1 < 4) n]
  constructor
  · rintro ⟨_, x, y, hdio, hle⟩
    rcases x with _ | _ | _ | x <;> omega
  · rintro (rfl | h7)
    · exact ⟨by decide, 1, 1, by decide, by decide⟩
    · set q : ℕ := (n - 7) / 5
      rcases (show n = 5 * q + 7 ∨ n = 5 * q + 8 ∨ n = 5 * q + 9 ∨ n = 5 * q + 10 ∨
          n = 5 * q + 11 by omega) with h0 | h1 | h2 | h3 | h4
      exacts [⟨by omega, q + 2, q + 3, by omega, by omega⟩,
        ⟨by omega, q + 1, q, by omega, by omega⟩,
        ⟨by omega, q + 3, q + 5, by omega, by omega⟩,
        ⟨by omega, q + 2, q + 2, by omega, by omega⟩,
        ⟨by omega, q + 4, q + 7, by omega, by omega⟩]

/-- The pot `singleBondPot 7 4` has minimum realized order `5`. -/
theorem minOrder_singleBondPot_seven_four : minOrder (singleBondPot 7 4) = 5 := by
  have h5 : RealizesOrder (singleBondPot 7 4) 5 :=
    (realizesOrder_singleBondPot_seven_four_iff 5).mpr (.inl rfl)
  have hle := minOrder_le_of_realizesOrder h5
  have hmem := (realizesOrder_singleBondPot_seven_four_iff _).mp (minOrder_mem ⟨5, h5⟩)
  rcases hmem with h | h <;> omega

/-- The pot `singleBondPot 7 4` has lower density bound `7`. -/
theorem lowerDensityBound_singleBondPot_seven_four :
    lowerDensityBound (singleBondPot 7 4) = 7 :=
  lowerDensityBound_eq_of_mem_of_not_realizesOrder_pred
    (fun k ↦ (realizesOrder_singleBondPot_seven_four_iff (7 + k)).mpr (.inr (by omega)))
    (by rw [realizesOrder_singleBondPot_seven_four_iff]; omega)

/-- `singleBondPot 7 4` realizes a disconnected multigraph of order `15` via components of orders
`7` and `8`. -/
theorem realizesDisconnectedOrder_singleBondPot_seven_four_fifteen :
    RealizesDisconnectedOrder (singleBondPot 7 4) 15 :=
  realizesDisconnectedOrder_of_coprime_of_sum_ge_lowerDensityBound
    (by decide : 0 < 7) (by decide : 1 < 4) (by decide) (by decide : 2 ≤ 2)
    (n_part := ![7, 8]) (by decide)
    (fun i ↦ by rw [lowerDensityBound_singleBondPot_seven_four]; fin_cases i <;> decide)

/-- `singleBondPot 7 4` realizes a disconnected multigraph of order `12` (via components of orders
`5` and `7`, or `6` is excluded while `5 + 7 = 12`). -/
theorem realizesDisconnectedOrder_singleBondPot_seven_four_twelve :
    RealizesDisconnectedOrder (singleBondPot 7 4) 12 :=
  (realizesDisconnectedOrder_iff_exists_sum (singleBondPot 7 4) 12).mpr
    ⟨2, ![5, 7], le_rfl, by decide, fun i ↦ by
      fin_cases i <;> rw [realizesOrder_singleBondPot_seven_four_iff] <;> simp⟩

/-- Order `12` cannot be decomposed into `ℓ ≥ 2` summands each at least
`lowerDensityBound (singleBondPot 7 4) = 7`, demonstrating that the converse of
`realizesDisconnectedOrder_of_coprime_of_sum_ge_lowerDensityBound` does not hold. -/
theorem not_exists_sum_ge_lowerDensityBound_seven_four_twelve :
    ¬ ∃ (ℓ : ℕ) (n_part : Fin ℓ → ℕ),
      2 ≤ ℓ ∧ ∑ i : Fin ℓ, n_part i = 12 ∧
      ∀ i : Fin ℓ, lowerDensityBound (singleBondPot 7 4) ≤ n_part i := by
  rintro ⟨ℓ, n_part, hℓ, hsum, hζ⟩
  let i₀ : Fin ℓ := ⟨0, by omega⟩
  let i₁ : Fin ℓ := ⟨1, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := Fin.ne_of_val_ne Nat.zero_ne_one
  have hpair : n_part i₀ + n_part i₁ ≤ 12 := by
    rw [← hsum]
    simpa [Finset.sum_pair hi₀₁] using
      Finset.sum_le_sum_of_subset (f := n_part) (Finset.subset_univ {i₀, i₁})
  have h₀ := lowerDensityBound_singleBondPot_seven_four ▸ hζ i₀
  have h₁ := lowerDensityBound_singleBondPot_seven_four ▸ hζ i₁
  omega

/-! ### Tile-Distribution Disconnectedness Criterion (`1 + R₂ * (e₂ - 1) < R₁`) -/

section PathDisconnected

private theorem exists_two_inc_of_isPath_mem {α : Type u} {β : Type v} {G : Graph α β}
    {u w z : α} {p : G.Walk u w} (hp : p.IsPath) (hz : z ∈ p.support)
    (hzu : z ≠ u) (hzw : z ≠ w) :
    ∃ e₁ e₂ : β, e₁ ≠ e₂ ∧ G.Inc e₁ z ∧ G.Inc e₂ z := by
  induction p with
  | nil =>
    simp only [Walk.support_nil, List.mem_singleton] at hz
    exact absurd hz hzu
  | @cons x y w e₁ h₁ q ih =>
    cases q with
    | nil =>
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hz
      rcases hz with rfl | rfl
      exacts [absurd rfl hzu, absurd rfl hzw]
    | @cons y v w e₂ h₂ r =>
      have hp' := hp
      rw [Walk.isPath_cons] at hp'
      obtain ⟨hq_path, hx_not⟩ := hp'
      have hq' := hq_path
      rw [Walk.isPath_cons] at hq'
      obtain ⟨-, hy_not⟩ := hq'
      simp only [Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | rfl | hzr
      · exact absurd rfl hzu
      · refine ⟨e₁, e₂, ?_, h₁.symm.inc_left, h₂.inc_left⟩
        intro heq; subst heq
        rcases h₁.symm.eq_and_eq_or_eq_and_eq h₂ with ⟨-, hxv⟩ | ⟨hyv, -⟩
        · exact hx_not (by simp [hxv])
        · exact hy_not (by simp [hyv])
      · refine ih hq_path (by rw [Walk.support_cons]; exact List.mem_cons_of_mem _ hzr)
          (fun hzy ↦ hy_not (hzy ▸ hzr)) hzw

private def liftWalkDeleteVerts {α : Type u} {β : Type v} {G : Graph α β} (X : Set α) :
    {u w : α} → (p : G.Walk u w) → (∀ z ∈ p.support, z ∉ X) → (G.deleteVerts X).Walk u w
  | _, _, .nil, _ => .nil
  | _, _, .cons e h q, hno =>
    have hu : _ ∉ X := hno _ (by simp)
    have hv : _ ∉ X := hno _ <| by
      rw [Walk.support_cons]; exact List.mem_cons_of_mem _ q.start_mem_support
    .cons e ((G.deleteVerts_isLink X).mpr ⟨h, hu, hv⟩)
      (liftWalkDeleteVerts X q fun z hz ↦
        hno z (by rw [Walk.support_cons]; exact List.mem_cons_of_mem _ hz))

/-- Connectedness degree-sum upper bound for `singleBondTiles e₁ e₂` (`0 < e₁`, `1 < e₂`): if a
connected multigraph `G` is realized with tile distribution `R`, then
`R 0 ≤ 1 + R 1 * (e₂ - 1)`. -/
theorem le_one_add_mul_of_connected_of_realizesWithDist {α : Type u} {β : Type v}
    {e₁ e₂ : ℕ} (he₁ : 0 < e₁) (he₂ : 1 < e₂) {G : Graph α β} {R : Fin 3 → ℕ}
    (hR : RealizesWithDist (singleBondTiles e₁ e₂) G R) (hconn : G.Connected) :
    R 0 ≤ 1 + R 1 * (e₂ - 1) := by
  classical
  rcases Nat.eq_zero_or_pos (R 0) with hR0 | hR0
  · omega
  obtain ⟨hVf, _, hEf, d, hv, hcount⟩ :=
    (realizesWithDist_def (singleBondTiles e₁ e₂) G R).mp hR
  let _ : Fintype V(G) := hVf.fintype
  let _ : Fintype E(G) := hEf.fintype
  have hinj := injective_singleBondTiles he₁ he₂
  let t₀ := singleBondTiles e₁ e₂ 0
  let t₁ := singleBondTiles e₁ e₂ 1
  let t₂ := singleBondTiles e₁ e₂ 2
  let X : Set α := {x | ∃ hx : x ∈ V(G), d.tileAt ⟨x, hx⟩ = t₂}
  let H' : Graph α β := G.deleteVerts X
  have hmem_H' : ∀ x : α, x ∈ V(H') ↔
      ∃ hx : x ∈ V(G), d.tileAt ⟨x, hx⟩ = t₀ ∨ d.tileAt ⟨x, hx⟩ = t₁ := fun x ↦ by
    rw [vertexSet_deleteVerts, Set.mem_sdiff]
    constructor
    · rintro ⟨hx, hnotX⟩
      obtain ⟨j, hj⟩ := hv ⟨x, hx⟩
      fin_cases j
      · exact ⟨hx, .inl hj.symm⟩
      · exact ⟨hx, .inr hj.symm⟩
      · exact absurd ⟨hx, hj.symm⟩ hnotX
    · rintro ⟨hx, h01⟩
      refine ⟨hx, fun ⟨_, h2⟩ ↦ ?_⟩
      rcases h01 with h0 | h1
      · exact absurd (hinj (h0.symm.trans h2)) (by decide)
      · exact absurd (hinj (h1.symm.trans h2)) (by decide)
  have hX_unique_inc : ∀ z ∈ X, ∀ e₁' e₂' : β, G.Inc e₁' z → G.Inc e₂' z → e₁' = e₂' := by
    rintro z ⟨hz, htile_z⟩ e₁' e₂' hinc₁ hinc₂
    have hu0 : (d.tileAt ⟨z, hz⟩).unhatCount () = 0 := by rw [htile_z]; simp [t₂]
    have hh1 : (d.tileAt ⟨z, hz⟩).hatCount () = 1 := by rw [htile_z]; simp [t₂]
    rw [d.unhatCount_tileAt hEf] at hu0
    rw [d.hatCount_tileAt hEf] at hh1
    have hhead_of_inc : ∀ {e : β} (hi : G.Inc e z),
        d.orientation.head ⟨e, hi.edge_mem⟩ = ⟨z, hz⟩ := fun {e} hi ↦ by
      have ⟨y, hl⟩ := hi
      rcases (d.orientation.isLink ⟨e, hi.edge_mem⟩).eq_and_eq_or_eq_and_eq hl with
        ⟨ht, _⟩ | ⟨_, hh⟩
      · have hpos :
            0 < {e' : E(G) | d.orientation.tail e' = ⟨z, hz⟩ ∧ d.bondType e' = ()}.ncard :=
          (Set.ncard_pos (Set.toFinite _)).mpr ⟨⟨e, hi.edge_mem⟩, Subtype.ext ht, rfl⟩
        omega
      · exact Subtype.ext hh
    obtain ⟨e₀, he₀⟩ := Set.ncard_eq_one.mp hh1
    have h₁_mem : (⟨e₁', hinc₁.edge_mem⟩ : E(G)) ∈
        {e' : E(G) | d.orientation.head e' = ⟨z, hz⟩ ∧ d.bondType e' = ()} :=
      ⟨hhead_of_inc hinc₁, rfl⟩
    have h₂_mem : (⟨e₂', hinc₂.edge_mem⟩ : E(G)) ∈
        {e' : E(G) | d.orientation.head e' = ⟨z, hz⟩ ∧ d.bondType e' = ()} :=
      ⟨hhead_of_inc hinc₂, rfl⟩
    have he₁_eq : (⟨e₁', hinc₁.edge_mem⟩ : E(G)) = e₀ :=
      Set.mem_singleton_iff.mp (he₀ ▸ h₁_mem)
    have he₂_eq : (⟨e₂', hinc₂.edge_mem⟩ : E(G)) = e₀ :=
      Set.mem_singleton_iff.mp (he₀ ▸ h₂_mem)
    exact congrArg Subtype.val (he₁_eq.trans he₂_eq.symm)
  have hV_H'_card : V(H').ncard = R 0 + R 1 := by
    have h0_card : {v : V(G) | d.tileAt v = t₀}.ncard = R 0 := by
      simpa only [AssemblyDesign.tileCount_def] using hcount 0
    have h1_card : {v : V(G) | d.tileAt v = t₁}.ncard = R 1 := by
      simpa only [AssemblyDesign.tileCount_def] using hcount 1
    have hdisj : Disjoint {v : V(G) | d.tileAt v = t₀} {v : V(G) | d.tileAt v = t₁} := by
      rw [Set.disjoint_left]; intro v hv0 hv1
      exact absurd (hinj (hv0.symm.trans hv1)) (by decide)
    rw [← h0_card, ← h1_card, ← Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)]
    exact Set.ncard_congr
      (fun x hx ↦ ⟨x, ((hmem_H' x).mp hx).1⟩)
      (fun x hx ↦ ((hmem_H' x).mp hx).2)
      (fun _ _ _ _ h ↦ Subtype.mk.inj h)
      (fun v hv01 ↦ ⟨v.1, (hmem_H' v.1).mpr ⟨v.2, hv01⟩, rfl⟩)
  have hH'_ne : V(H').Nonempty :=
    (Set.ncard_pos (hVf.subset (vertexSet_deleteVerts G X ▸ Set.sdiff_subset))).mp
      (by rw [hV_H'_card]; omega)
  have hH'_conn : H'.Connected := by
    rw [connected_iff_forall_reachable]
    refine ⟨hH'_ne, fun u w hu hw ↦ ?_⟩
    have huG : u ∈ V(G) := (vertexSet_deleteVerts G X ▸ hu).1
    have hwG : w ∈ V(G) := (vertexSet_deleteVerts G X ▸ hw).1
    have huX : u ∉ X := (vertexSet_deleteVerts G X ▸ hu).2
    have hwX : w ∉ X := (vertexSet_deleteVerts G X ▸ hw).2
    obtain ⟨p, hp⟩ := (hconn.reachable huG hwG).exists_isPath
    have hnoX : ∀ z ∈ p.support, z ∉ X := fun z hz hzX ↦ by
      have hzu : z ≠ u := fun h ↦ huX (h ▸ hzX)
      have hzw : z ≠ w := fun h ↦ hwX (h ▸ hzX)
      obtain ⟨e₁', e₂', hne_e, hinc₁, hinc₂⟩ := exists_two_inc_of_isPath_mem hp hz hzu hzw
      exact hne_e (hX_unique_inc z hzX e₁' e₂' hinc₁ hinc₂)
    exact Graph.reachable_def.mpr ⟨hu, ⟨liftWalkDeleteVerts X p hnoX⟩⟩
  have htail_not_X : ∀ e : E(G), (d.orientation.tail e).1 ∉ X := by
    rintro e ⟨_, htile_t⟩
    have hsub : d.tileAt (d.orientation.tail e) = t₂ := htile_t
    have hu_pos : 0 < (d.tileAt (d.orientation.tail e)).unhatCount () := by
      rw [d.unhatCount_tileAt hEf]
      exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨e, rfl, rfl⟩
    rw [hsub] at hu_pos; simp [t₂] at hu_pos
  have hhead_t₁_iff : ∀ e : E(G), (d.orientation.head e).1 ∉ X ↔
      d.tileAt (d.orientation.head e) = t₁ := fun e ↦ by
    have hh_pos : 0 < (d.orientation.head e |> d.tileAt).hatCount () := by
      rw [d.hatCount_tileAt hEf]
      exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨e, rfl, rfl⟩
    obtain ⟨j, hj⟩ := hv (d.orientation.head e)
    fin_cases j
    · rw [← hj] at hh_pos; simp [singleBondTiles_zero] at hh_pos
    · refine ⟨fun _ ↦ hj.symm, fun _ ⟨_, h2⟩ ↦ ?_⟩
      exact absurd (hinj (hj.trans h2)) (by decide)
    · refine ⟨fun hnotX ↦ absurd ⟨(d.orientation.head e).2, hj.symm⟩ hnotX, fun h1 ↦ ?_⟩
      exact absurd (hinj (hj.trans h1)) (by decide)
  have hE_H'_iff : ∀ e : β, e ∈ E(H') ↔
      ∃ he : e ∈ E(G), d.tileAt (d.orientation.head ⟨e, he⟩) = t₁ := by
    intro e; rw [edgeSet_deleteVerts, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨x, y, hl, hxX, hyX⟩
      let e' : E(G) := ⟨e, hl.edge_mem⟩
      rcases (d.orientation.isLink e').eq_and_eq_or_eq_and_eq hl with ⟨_, hhd⟩ | ⟨_, hhd⟩
      · exact ⟨hl.edge_mem, (hhead_t₁_iff e').mp (hhd.symm ▸ hyX)⟩
      · exact ⟨hl.edge_mem, (hhead_t₁_iff e').mp (hhd.symm ▸ hxX)⟩
    · rintro ⟨he, hhd₁⟩
      let e' : E(G) := ⟨e, he⟩
      exact ⟨(d.orientation.tail e').1, (d.orientation.head e').1, d.orientation.isLink e',
        htail_not_X e', (hhead_t₁_iff e').mpr hhd₁⟩
  have hE_H'_card : E(H').ncard = e₂ * R 1 := by
    have hbij : E(H').ncard = {e : E(G) | d.tileAt (d.orientation.head e) = t₁}.ncard :=
      Set.ncard_congr
        (fun e he ↦ ⟨e, ((hE_H'_iff e).mp he).1⟩)
        (fun e he ↦ ((hE_H'_iff e).mp he).2)
        (fun _ _ _ _ h ↦ Subtype.mk.inj h)
        (fun e he ↦ ⟨e.1, (hE_H'_iff e.1).mpr ⟨e.2, he⟩, rfl⟩)
    rw [hbij]
    have hcard_fin :
        {e : E(G) | d.tileAt (d.orientation.head e) = t₁}.ncard =
          (Finset.univ.filter fun e : E(G) ↦ d.tileAt (d.orientation.head e) = t₁).card := by
      rw [← Set.ncard_coe_finset]; congr 1; ext e; simp
    rw [hcard_fin]
    have hpart :
        (Finset.univ.filter fun e : E(G) ↦ d.tileAt (d.orientation.head e) = t₁).card =
          ∑ v ∈ Finset.univ.filter (fun v : V(G) ↦ d.tileAt v = t₁),
            (Finset.univ.filter fun e : E(G) ↦ d.orientation.head e = v).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext e; simp
      · intro v₁ _ v₂ _ hne
        dsimp [Function.onFun]
        rw [Finset.disjoint_left]; intro e he₁ he₂
        exact hne ((Finset.mem_filter.mp he₁).2.symm.trans (Finset.mem_filter.mp he₂).2)
    rw [hpart]
    have hfiber : ∀ v ∈ Finset.univ.filter (fun v : V(G) ↦ d.tileAt v = t₁),
        (Finset.univ.filter fun e : E(G) ↦ d.orientation.head e = v).card = e₂ := by
      intro v hv_mem
      have hv_t₁ : d.tileAt v = t₁ := (Finset.mem_filter.mp hv_mem).2
      have hhat : (d.tileAt v).hatCount () = e₂ := by rw [hv_t₁]; simp [t₁]
      rw [d.hatCount_tileAt hEf v ()] at hhat
      rw [← hhat, ← Set.ncard_coe_finset]; congr 1; ext e; simp
    rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul, mul_comm]
    have hR1 : (Finset.univ.filter fun v : V(G) ↦ d.tileAt v = t₁).card = R 1 := by
      rw [← Set.ncard_coe_finset, ← hcount 1, AssemblyDesign.tileCount_def]
      congr 1; ext v; simp [t₁]
    rw [hR1]
  have _ : Finite V(H') := (hVf.subset (vertexSet_deleteVerts G X ▸ Set.sdiff_subset)).to_subtype
  have _ : Finite E(H') :=
    (hEf.subset fun e he ↦ ((hE_H'_iff e).mp he).1).to_subtype
  have htree_bound := H'.ncard_vertexSet_le_ncard_edgeSet_add_componentCount
  rw [hV_H'_card, hE_H'_card, H'.componentCount_eq_one_iff.mpr hH'_conn] at htree_bound
  have hmul : R 1 * (e₂ - 1) = e₂ * R 1 - R 1 := by rw [Nat.mul_comm, Nat.sub_mul, one_mul]
  have hle_mul : R 1 ≤ e₂ * R 1 := Nat.le_mul_of_pos_left _ (by omega)
  omega

/-- Disconnectedness criterion (`\label{thm:pathdisc}`): for `0 < e₁` and `1 < e₂`, if `G` is
realized by `singleBondTiles e₁ e₂` with tile distribution `R` satisfying
`1 + R 1 * (e₂ - 1) < R 0`, then `G` is disconnected. -/
theorem not_connected_of_one_add_mul_lt {α : Type u} {β : Type v}
    {e₁ e₂ : ℕ} (he₁ : 0 < e₁) (he₂ : 1 < e₂) {G : Graph α β} {R : Fin 3 → ℕ}
    (hR : RealizesWithDist (singleBondTiles e₁ e₂) G R)
    (hlt : 1 + R 1 * (e₂ - 1) < R 0) :
    ¬ G.Connected := fun hconn ↦
  Nat.not_le_of_gt hlt (le_one_add_mul_of_connected_of_realizesWithDist he₁ he₂ hR hconn)

/-- Vector-form disconnectedness criterion for `![R₁, R₂, R₃]`: if `0 < e₁`, `1 < e₂`, `G` is
realized by `singleBondTiles e₁ e₂` with distribution `![R₁, R₂, R₃]`, and
`1 + R₂ * (e₂ - 1) < R₁`, then `G` is disconnected. -/
theorem not_connected_of_one_add_mul_lt_vec {α : Type u} {β : Type v}
    {e₁ e₂ R₁ R₂ R₃ : ℕ} (he₁ : 0 < e₁) (he₂ : 1 < e₂) {G : Graph α β}
    (hR : RealizesWithDist (singleBondTiles e₁ e₂) G ![R₁, R₂, R₃])
    (hlt : 1 + R₂ * (e₂ - 1) < R₁) :
    ¬ G.Connected :=
  not_connected_of_one_add_mul_lt he₁ he₂ hR (by simpa using hlt)

end PathDisconnected

end Papers.arxiv_2310_04398
