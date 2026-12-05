module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michitaka Furuya, Shoichi Tsuchiya, "A New
   Strategy for Finding Spanning Trees without Small Degree Stems", arXiv:2303.03762v2,
   https://arxiv.org/abs/2303.03762, DOI: https://doi.org/10.37236/13074. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_03762.SmallCliqueSetup

import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Optimal Dominating Sets, Case 1 (`|\tilde{S}| = 1`), and Two-Component Small-Degree Case

Minimal and optimal component-dominating subsets `S_tilde ⊆ S` satisfying `(S1)`–`(S3)`, the full
Case 1 (`|S_tilde| = 1`) reduction via `(L1)`–`(L5)` and `exists_isSpanningGoodTree`, and Claim
3.3 for the two-component small-degree configuration in Case 2:

1. **Minimal and optimal dominating subsets (`IsMinDomSet`, `degSum`, `IsOptimalDomSet`)**:
   component-domination minimality, injectivity into `(G.induce Sᶜ).ConnectedComponent`,
   extraction from finite dominating sets, degree-sum API, and existence of optimal sets.
2. **Case 1 (`|S_tilde| = 1`)**: single-component reduction, full neighborhood coverage
   `A_{Q₁} = S`, and `[2, k]`-spanning tree existence.
3. **Two-component small-degree configuration (Claim 3.3)**: `[2, k]`-spanning tree existence
   via a double-star core tree on `S` glued to spanning good forests on `Q₀` and `Q₁`.

## Main declarations

- `IsMinDomSet`, `IsMinDomSet.exists_private_component`, `IsMinDomSet.ncard_le_card_component`,
  `IsMinDomSet.nonempty`, `IsMinDomSet.one_le_ncard`, `exists_isMinDomSet_subset`
- `degSum`, `degSum_empty`, `degSum_singleton`, `degSum_insert_of_notMem`, `degSum_pair`,
  `degSum_union_eq`, `degSum_eq_sum_degree`
- `IsOptimalDomSet`, `exists_isOptimalDomSet`
- `card_component_eq_one_of_optimal_ncard_eq_one`,
  `compNeighbors_eq_of_optimal_ncard_eq_one`,
  `exists_isSpanningStemFreeTree_of_optimal_ncard_eq_one`
- `exists_isSpanningStemFreeTree_of_two_comps_all_le`

## Source correspondence

Corresponds to `arXiv:2303.03762v2` (`Part2_202412.tex`, lines 773–1019): `(S1)`–`(S3)`
(`IsMinDomSet`, `IsOptimalDomSet`),
`\label{cl-3-case1-1}` (`card_component_eq_one_of_optimal_ncard_eq_one`), `\label{cl-3-case1-2}`
(`compNeighbors_eq_of_optimal_ncard_eq_one`), Case 1 conclusion
(`exists_isSpanningStemFreeTree_of_optimal_ncard_eq_one`), and `\label{cl-3-3}`
(`exists_isSpanningStemFreeTree_of_two_comps_all_le`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_03762

open SimpleGraph

/-! ### 1. Minimal and Optimal Component-Dominating Sets `(S1)`–`(S3)` -/

section OptimalDomSet

/-- A subset `T ⊆ S` is a minimal component-dominating subset of `S` (condition `(S1)`) if `T`
dominates all connected components of `G - S` and no proper subset `T \ {u}` (`u ∈ T`) does. -/
def IsMinDomSet {V : Type*} (G : SimpleGraph V) (S T : Set V) : Prop :=
  DominatesComps G S T ∧ ∀ u ∈ T, ¬ DominatesComps G S (T \ {u})

theorem isMinDomSet_def {V : Type*} (G : SimpleGraph V) (S T : Set V) :
    IsMinDomSet G S T = (DominatesComps G S T ∧ ∀ u ∈ T, ¬ DominatesComps G S (T \ {u})) := by
  rfl

@[simp, grind =]
theorem isMinDomSet_iff {V : Type*} {G : SimpleGraph V} {S T : Set V} :
    IsMinDomSet G S T ↔ DominatesComps G S T ∧ ∀ u ∈ T, ¬ DominatesComps G S (T \ {u}) :=
  Iff.rfl

theorem IsMinDomSet.subset {V : Type*} {G : SimpleGraph V} {S T : Set V}
    (hT : IsMinDomSet G S T) : T ⊆ S :=
  (dominatesComps_iff.mp hT.1).1

theorem IsMinDomSet.dominates {V : Type*} {G : SimpleGraph V} {S T : Set V}
    (hT : IsMinDomSet G S T) : DominatesComps G S T :=
  hT.1

/-- Each vertex `u ∈ T` of a minimal component-dominating set has a private component `Q` of
`G - S` adjacent in `T` exclusively to `u`. -/
theorem IsMinDomSet.exists_private_component {V : Type*} {G : SimpleGraph V} {S T : Set V}
    (hT : IsMinDomSet G S T) {u : V} (hu : u ∈ T) :
    ∃ Q : (G.induce Sᶜ).ConnectedComponent,
      (∃ v ∈ Q.supp, G.Adj u v.1) ∧ ∀ w ∈ T, w ≠ u → ∀ v ∈ Q.supp, ¬ G.Adj w v.1 := by
  have hnot := hT.2 u hu
  rw [dominatesComps_iff] at hnot
  push Not at hnot
  obtain ⟨Q, hQ⟩ := hnot (Set.sdiff_subset.trans hT.subset)
  obtain ⟨w, hwT, v, hvQ, hadj⟩ := (dominatesComps_iff.mp hT.1).2 Q
  have hwu : w = u := by
    by_contra hne
    exact hQ w ⟨hwT, hne⟩ v hvQ hadj
  exact ⟨Q, ⟨v, hvQ, hwu ▸ hadj⟩, fun w hwT hne z hzQ ↦ hQ w ⟨hwT, hne⟩ z hzQ⟩

/-- Any minimal component-dominating set `T` has cardinality at most the number of connected
components of `G - S`. -/
theorem IsMinDomSet.ncard_le_card_component {V : Type*} [Finite V] {G : SimpleGraph V}
    {S T : Set V} (hT : IsMinDomSet G S T) :
    T.ncard ≤ Nat.card (G.induce Sᶜ).ConnectedComponent := by
  classical
  let f : ↥T → (G.induce Sᶜ).ConnectedComponent := fun u ↦ (hT.exists_private_component u.2).choose
  have hinj : Function.Injective f := fun u₁ u₂ heq ↦ by
    have h1 := (hT.exists_private_component u₁.2).choose_spec
    have h2 := (hT.exists_private_component u₂.2).choose_spec
    by_contra hne
    obtain ⟨v, hvQ₁, hadj⟩ := h1.1
    have hvQ₂ : v ∈ (f u₂).supp := heq ▸ (hvQ₁ : v ∈ (f u₁).supp)
    exact h2.2 u₁.1 u₁.2 (fun h ↦ hne (Subtype.ext h)) v hvQ₂ hadj
  rw [← Nat.card_coe_set_eq]
  exact Nat.card_le_card_of_injective f hinj

/-- When `G - S` has at least one connected component, every minimal component-dominating set is
nonempty. -/
theorem IsMinDomSet.nonempty {V : Type*} {G : SimpleGraph V} {S T : Set V}
    (hne : Nonempty (G.induce Sᶜ).ConnectedComponent) (hT : IsMinDomSet G S T) : T.Nonempty := by
  obtain ⟨Q⟩ := hne
  obtain ⟨u, huT, _⟩ := (dominatesComps_iff.mp hT.1).2 Q
  exact ⟨u, huT⟩

/-- When `G - S` has at least one connected component, every minimal component-dominating set has
cardinality at least `1`. -/
theorem IsMinDomSet.one_le_ncard {V : Type*} [Finite V] {G : SimpleGraph V} {S T : Set V}
    (hne : Nonempty (G.induce Sᶜ).ConnectedComponent) (hT : IsMinDomSet G S T) : 1 ≤ T.ncard :=
  (Set.ncard_pos).mpr (hT.nonempty hne)

/-- Every finite component-dominating subset `U₀ ⊆ S` contains a minimal component-dominating
subset `T ⊆ U₀`. -/
theorem exists_isMinDomSet_subset {V : Type*} {G : SimpleGraph V} {S U₀ : Set V}
    (hfin : U₀.Finite) (hdom : DominatesComps G S U₀) :
    ∃ T ⊆ U₀, IsMinDomSet G S T := by
  classical
  let F₀ : Finset V := hfin.toFinset
  let cands : Finset (Finset V) :=
    F₀.powerset.filter fun A : Finset V ↦ DominatesComps G S (A : Set V)
  have hF₀ : F₀ ∈ cands := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr Finset.Subset.rfl, by simpa [F₀] using hdom⟩
  obtain ⟨A, hA_mem, hA_min⟩ := Finset.exists_min_image cands Finset.card ⟨F₀, hF₀⟩
  have hA_filt := Finset.mem_filter.mp hA_mem
  have hA_sub : (A : Set V) ⊆ U₀ := by
    simpa [F₀] using Finset.mem_powerset.mp hA_filt.1
  refine ⟨(A : Set V), hA_sub, hA_filt.2, fun u hu hdom_erase ↦ ?_⟩
  have hmem_erase : A.erase u ∈ cands := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
      ((A.erase_subset u).trans (Finset.mem_powerset.mp hA_filt.1)), ?_⟩
    simpa [Finset.coe_erase] using hdom_erase
  have hcard_le := hA_min (A.erase u) hmem_erase
  have hcard_lt : (A.erase u).card < A.card := Finset.card_erase_lt_of_mem hu
  omega

/-- Sum of `G`-degrees (neighborhood cardinalities) over a subset `T` of a finite vertex type. -/
noncomputable def degSum {V : Type*} [Finite V] (G : SimpleGraph V) (T : Set V) : ℕ :=
  ∑ u ∈ (Set.toFinite T).toFinset, (G.neighborSet u).ncard

theorem degSum_def {V : Type*} [Finite V] (G : SimpleGraph V) (T : Set V) :
    degSum G T = ∑ u ∈ (Set.toFinite T).toFinset, (G.neighborSet u).ncard := by rfl

@[simp]
theorem degSum_empty {V : Type*} [Finite V] (G : SimpleGraph V) : degSum G ∅ = 0 := by
  simp [degSum_def]

@[simp]
theorem degSum_singleton {V : Type*} [Finite V] (G : SimpleGraph V) (u : V) :
    degSum G {u} = (G.neighborSet u).ncard := by
  simp [degSum_def]

theorem degSum_insert_of_notMem {V : Type*} [Finite V] (G : SimpleGraph V) {T : Set V} {u : V}
    (hu : u ∉ T) : degSum G (insert u T) = (G.neighborSet u).ncard + degSum G T := by
  classical
  have heq : (Set.toFinite (insert u T)).toFinset = insert u (Set.toFinite T).toFinset := by
    ext x; simp
  have hnot : u ∉ (Set.toFinite T).toFinset := by simpa using hu
  rw [degSum_def, degSum_def, heq, Finset.sum_insert hnot]

theorem degSum_pair {V : Type*} [Finite V] (G : SimpleGraph V) {u v : V} (huv : u ≠ v) :
    degSum G {u, v} = (G.neighborSet u).ncard + (G.neighborSet v).ncard := by
  rw [degSum_insert_of_notMem G (Set.notMem_singleton_iff.mpr huv), degSum_singleton]

theorem degSum_union_eq {V : Type*} [Finite V] (G : SimpleGraph V) {A B : Set V}
    (hd : Disjoint A B) : degSum G (A ∪ B) = degSum G A + degSum G B := by
  classical
  have heq : (Set.toFinite (A ∪ B)).toFinset =
      (Set.toFinite A).toFinset ∪ (Set.toFinite B).toFinset := by
    ext x; simp
  have hd_fin : Disjoint (Set.toFinite A).toFinset (Set.toFinite B).toFinset := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    exact hd.le_bot ⟨by simpa using hxA, by simpa using hxB⟩
  rw [degSum_def, degSum_def, degSum_def, heq, Finset.sum_union hd_fin]

theorem degSum_eq_sum_degree {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : Set V) [DecidablePred (· ∈ T)] :
    degSum G T = ∑ u ∈ Finset.univ.filter (· ∈ T), G.degree u := by
  have heq : (Set.toFinite T).toFinset = Finset.univ.filter (· ∈ T) := by ext x; simp
  rw [degSum_def, heq]
  exact Finset.sum_congr rfl fun u _ ↦ G.ncard_neighborSet u

/-- A subset `T ⊆ S` is an optimal component-dominating subset (conditions `(S1)`–`(S3)`) if it
is minimal among component-dominating subsets of `S`, maximizes `T.ncard` among minimal ones, and
maximizes `degSum G T` among minimal ones of maximum cardinality. -/
def IsOptimalDomSet {V : Type*} [Finite V] (G : SimpleGraph V) (S T : Set V) : Prop :=
  IsMinDomSet G S T ∧
    (∀ T', IsMinDomSet G S T' → T'.ncard ≤ T.ncard) ∧
    (∀ T', IsMinDomSet G S T' → T'.ncard = T.ncard → degSum G T' ≤ degSum G T)

theorem isOptimalDomSet_def {V : Type*} [Finite V] (G : SimpleGraph V) (S T : Set V) :
    IsOptimalDomSet G S T =
      (IsMinDomSet G S T ∧
        (∀ T', IsMinDomSet G S T' → T'.ncard ≤ T.ncard) ∧
        (∀ T', IsMinDomSet G S T' → T'.ncard = T.ncard → degSum G T' ≤ degSum G T)) := by
  rfl

@[simp, grind =]
theorem isOptimalDomSet_iff {V : Type*} [Finite V] {G : SimpleGraph V} {S T : Set V} :
    IsOptimalDomSet G S T ↔
      IsMinDomSet G S T ∧
        (∀ T', IsMinDomSet G S T' → T'.ncard ≤ T.ncard) ∧
        (∀ T', IsMinDomSet G S T' → T'.ncard = T.ncard → degSum G T' ≤ degSum G T) :=
  Iff.rfl

theorem IsOptimalDomSet.isMinDomSet {V : Type*} [Finite V] {G : SimpleGraph V} {S T : Set V}
    (h : IsOptimalDomSet G S T) : IsMinDomSet G S T :=
  h.1

theorem IsOptimalDomSet.ncard_le {V : Type*} [Finite V] {G : SimpleGraph V} {S T : Set V}
    (h : IsOptimalDomSet G S T) {T' : Set V} (hT' : IsMinDomSet G S T') :
    T'.ncard ≤ T.ncard :=
  h.2.1 T' hT'

theorem IsOptimalDomSet.degSum_le {V : Type*} [Finite V] {G : SimpleGraph V} {S T : Set V}
    (h : IsOptimalDomSet G S T) {T' : Set V} (hT' : IsMinDomSet G S T')
    (hcard : T'.ncard = T.ncard) : degSum G T' ≤ degSum G T :=
  h.2.2 T' hT' hcard

/-- If `G` is finite and connected and `S` is nonempty, then `S` contains an optimal
component-dominating subset satisfying `(S1)`–`(S3)`. -/
theorem exists_isOptimalDomSet {V : Type*} [Finite V] {G : SimpleGraph V} (hconn : G.Connected)
    {S : Set V} (hS : S.Nonempty) : ∃ T : Set V, IsOptimalDomSet G S T := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨T₀, _, hT₀_min⟩ :=
    exists_isMinDomSet_subset (Set.toFinite S) (dominatesComps_self hconn hS)
  let minSets : Finset (Finset V) :=
    Finset.univ.powerset.filter fun A : Finset V ↦ IsMinDomSet G S (A : Set V)
  have hne_min : minSets.Nonempty := ⟨T₀.toFinset, Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), by simpa using hT₀_min⟩⟩
  obtain ⟨A_max, hA_mem, hA_max⟩ := Finset.exists_max_image minSets Finset.card hne_min
  let maxCardSets : Finset (Finset V) :=
    minSets.filter fun A : Finset V ↦ A.card = A_max.card
  have hne_max : maxCardSets.Nonempty := ⟨A_max, Finset.mem_filter.mpr ⟨hA_mem, rfl⟩⟩
  obtain ⟨A_opt, hOpt_mem, hOpt_max⟩ :=
    Finset.exists_max_image maxCardSets (fun A : Finset V ↦ degSum G (A : Set V)) hne_max
  have hOpt_filt := Finset.mem_filter.mp hOpt_mem
  have hOpt_min := Finset.mem_filter.mp hOpt_filt.1
  refine ⟨(A_opt : Set V), hOpt_min.2, fun T' hT' ↦ ?_, fun T' hT' hcard ↦ ?_⟩
  · have hT'_mem : T'.toFinset ∈ minSets :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), by simpa using hT'⟩
    have hle := hA_max T'.toFinset hT'_mem
    rw [← Set.ncard_coe_finset (s := T'.toFinset), Set.coe_toFinset] at hle
    rw [Set.ncard_coe_finset, hOpt_filt.2]
    exact hle
  · have hT'_mem : T'.toFinset ∈ maxCardSets := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), by simpa using hT'⟩, ?_⟩
      rw [← Set.ncard_coe_finset (s := T'.toFinset), Set.coe_toFinset, hcard,
        Set.ncard_coe_finset, hOpt_filt.2]
    simpa using hOpt_max T'.toFinset hT'_mem

end OptimalDomSet

/-! ### 2. Shared Helpers and Case 1 (`|S_tilde| = 1`) -/

section Helpers

private lemma ncard_neighborSet_compl_add_of_isClique {V : Type*} [Finite V] {G : SimpleGraph V}
    {S : Set V} (hcl : G.IsClique S) {u : V} (huS : u ∈ S) :
    (S.ncard - 1) + (G.neighborSet u ∩ Sᶜ).ncard = (G.neighborSet u).ncard := by
  have hnb_S : G.neighborSet u ∩ S = S \ {u} := by
    ext x
    simp only [Set.mem_inter_iff, mem_neighborSet, Set.mem_sdiff, Set.mem_singleton_iff]
    exact ⟨fun ⟨hadj, hxS⟩ ↦ ⟨hxS, hadj.ne'⟩,
      fun ⟨hxS, hne⟩ ↦ ⟨hcl huS hxS (Ne.symm hne), hxS⟩⟩
  have hunion : (G.neighborSet u ∩ S) ∪ (G.neighborSet u ∩ Sᶜ) = G.neighborSet u := by
    ext x; simp
  have hdisj : Disjoint (G.neighborSet u ∩ S) (G.neighborSet u ∩ Sᶜ) :=
    Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hx₂.2 hx₁.2
  conv_rhs => rw [← hunion]
  rw [Set.ncard_union_eq hdisj, hnb_S, Set.ncard_sdiff_singleton_of_mem huS]

private lemma ncard_biUnion_inter_le {V : Type*} [Finite V] (A : Set V) (f : V → Set V)
    {m : ℕ} (hm : ∀ u ∈ A, (f u).ncard ≤ m) :
    (⋃ u ∈ A, f u).ncard ≤ A.ncard * m := by
  classical
  have hfin_eq : (⋃ u ∈ A, f u) =
      ↑((Set.toFinite A).toFinset.biUnion fun u ↦ (Set.toFinite (f u)).toFinset) := by
    ext x
    simp only [Set.mem_iUnion, exists_prop, Finset.mem_coe, Finset.mem_biUnion,
      Set.Finite.mem_toFinset]
  rw [hfin_eq, Set.ncard_coe_finset]
  calc
    ((Set.toFinite A).toFinset.biUnion fun u ↦ (Set.toFinite (f u)).toFinset).card
      ≤ ∑ u ∈ (Set.toFinite A).toFinset, ((Set.toFinite (f u)).toFinset).card :=
          Finset.card_biUnion_le
    _ = ∑ u ∈ (Set.toFinite A).toFinset, (f u).ncard := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
    _ ≤ ∑ _u ∈ (Set.toFinite A).toFinset, m :=
          Finset.sum_le_sum fun u hu ↦ hm u ((Set.Finite.mem_toFinset _).mp hu)
    _ = A.ncard * m := by
          rw [Finset.sum_const, smul_eq_mul, ← Set.ncard_coe_finset, Set.Finite.coe_toFinset]

private lemma reachable_induce_supp {W : Type*} {H : SimpleGraph W}
    (C : H.ConnectedComponent) : ∀ {a b : W} (ha : a ∈ C.supp) (hb : b ∈ C.supp),
      H.Walk a b → (H.induce C.supp).Reachable ⟨a, ha⟩ ⟨b, hb⟩
  | _, _, _, _, .nil => Reachable.rfl
  | a, _, ha, hb, .cons (v := w) hadj q => by
    let hw : w ∈ C.supp := C.mem_supp_of_adj_mem_supp ha hadj
    exact (Adj.reachable (G := H.induce C.supp) (u := ⟨a, ha⟩) (v := ⟨w, hw⟩) hadj).trans
      (reachable_induce_supp C hw hb q)

private lemma connected_induce_supp {W : Type*} {H : SimpleGraph W}
    (C : H.ConnectedComponent) : (H.induce C.supp).Connected := by
  have : Nonempty C.supp := C.nonempty_supp.to_subtype
  refine ⟨fun x y ↦ ?_⟩
  obtain ⟨p⟩ := ConnectedComponent.exact
    (((ConnectedComponent.mem_supp_iff C x.1).mp x.2).trans
      ((ConnectedComponent.mem_supp_iff C y.1).mp y.2).symm)
  exact reachable_induce_supp C x.2 y.2 p

end Helpers

section CaseOne

private lemma minDegree_induce_compl_smallDegSet_ge {k : ℕ} {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hne : Nonempty ↥((smallDegSet G (degSumThreshold k G))ᶜ : Set V))
    [Fintype ↥((smallDegSet G (degSumThreshold k G))ᶜ : Set V)]
    [DecidableRel (G.induce (smallDegSet G (degSumThreshold k G))ᶜ).Adj] :
    degSumThreshold k G / 2 - ((smallDegSet G (degSumThreshold k G)).ncard : ℝ) ≤
      ((G.induce (smallDegSet G (degSumThreshold k G))ᶜ).minDegree : ℝ) := by
  let S := smallDegSet G (degSumThreshold k G)
  let H := G.induce Sᶜ
  obtain ⟨x, hx⟩ := H.exists_minimal_degree_vertex
  have hnc_H : (H.neighborSet x).ncard = H.minDegree := by rw [H.ncard_neighborSet, ← hx]
  have hx_ge : degSumThreshold k G / 2 ≤ ((G.neighborSet x.1).ncard : ℝ) :=
    not_lt.mp fun h ↦ x.2 (mem_smallDegSet_iff.mpr h)
  have hsub : G.neighborSet x.1 ⊆ Subtype.val '' H.neighborSet x ∪ S := by
    intro y hy
    by_cases hyS : y ∈ S
    · exact Or.inr hyS
    · exact Or.inl ⟨⟨y, hyS⟩, hy, rfl⟩
  have hcard_le : (G.neighborSet x.1).ncard ≤ H.minDegree + S.ncard := by
    calc
      (G.neighborSet x.1).ncard
        ≤ (Subtype.val '' H.neighborSet x ∪ S).ncard := Set.ncard_le_ncard hsub
      _ ≤ (Subtype.val '' H.neighborSet x).ncard + S.ncard := Set.ncard_union_le _ _
      _ = H.minDegree + S.ncard := by
          rw [Set.ncard_image_of_injective _ Subtype.val_injective, hnc_H]
  have hcast : ((G.neighborSet x.1).ncard : ℝ) ≤ (H.minDegree : ℝ) + (S.ncard : ℝ) := by
    exact_mod_cast hcard_le
  linarith

private lemma singleton_dominates_of_optimal {V : Type*} [Finite V] {G : SimpleGraph V}
    {S S_tilde : Set V} (htil : IsOptimalDomSet G S S_tilde) (hcard1 : S_tilde.ncard = 1) :
    ∃ u ∈ S, S_tilde = {u} ∧ DominatesComps G S {u} := by
  obtain ⟨u, hu⟩ := Set.ncard_eq_one.mp hcard1
  have huS : u ∈ S := htil.isMinDomSet.subset (by simp [hu])
  exact ⟨u, huS, hu, hu ▸ htil.isMinDomSet.dominates⟩

/-- If `|S_tilde| = 1` and every singleton dominating vertex in `S` has degree at most `k`, then
`G - S` has exactly one connected component. -/
theorem card_component_eq_one_of_optimal_ncard_eq_one {k : ℕ} (hk : 2 ≤ k) {V : Type*}
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    (hcase : DegSumCase1 k G ∨ DegSumCase2 k G)
    (hδ : (G.minDegree : ℝ) < stemFreeConst k * Real.sqrt (Fintype.card V))
    {S_tilde : Set V}
    (htil : IsOptimalDomSet G (smallDegSet G (degSumThreshold k G)) S_tilde)
    (hcard1 : S_tilde.ncard = 1)
    (hsmall : ∀ u ∈ smallDegSet G (degSumThreshold k G),
      DominatesComps G (smallDegSet G (degSumThreshold k G)) {u} →
      (G.neighborSet u).ncard ≤ k) :
    Nat.card (G.induce (smallDegSet G (degSumThreshold k G))ᶜ).ConnectedComponent = 1 := by
  classical
  rcases hcase with h1 | h2
  · exact card_component_eq_one_of_case1 h1 hδ
  · let S := smallDegSet G (degSumThreshold k G)
    let H := G.induce Sᶜ
    obtain ⟨u_tilde, hu_tilde_S, hS_tilde, hdom_tilde⟩ :=
      singleton_dominates_of_optimal htil hcard1
    have hdeg_tilde : (G.neighborSet u_tilde).ncard ≤ k :=
      hsmall u_tilde hu_tilde_S hdom_tilde
    by_cases hQ_exists : ∃ Q : H.ConnectedComponent,
        ∀ u ∈ compNeighbors G S Q, (G.neighborSet u).ncard ≤ k
    · obtain ⟨Q, hle⟩ := hQ_exists
      exact (card_component_eq_one_and_compNeighbors_eq_of_case2 hk hconn h2 hδ Q hle).1
    · push Not at hQ_exists
      have hne : Nonempty H.ConnectedComponent := compl_smallDegSet_nonempty hk (Or.inr h2) hδ
      let uQ : H.ConnectedComponent → V := fun Q ↦ (hQ_exists Q).choose
      have huQ_mem : ∀ Q, uQ Q ∈ compNeighbors G S Q ∧ k + 1 ≤ (G.neighborSet (uQ Q)).ncard :=
        fun Q ↦ ⟨(hQ_exists Q).choose_spec.1, (hQ_exists Q).choose_spec.2⟩
      let U₀ : Set V := Set.range uQ
      have hdom_U₀ : DominatesComps G S U₀ := dominatesComps_iff.mpr ⟨by
        rintro _ ⟨Q, rfl⟩; exact (mem_compNeighbors_iff.mp (huQ_mem Q).1).1,
        fun Q ↦ by
          obtain ⟨v, hvQ, hadj⟩ := (mem_compNeighbors_iff.mp (huQ_mem Q).1).2
          exact ⟨uQ Q, ⟨Q, rfl⟩, v, hvQ, hadj⟩⟩
      obtain ⟨T₀, hT₀_sub, hT₀_min⟩ := exists_isMinDomSet_subset (Set.toFinite U₀) hdom_U₀
      have hT₀_ge : 1 ≤ T₀.ncard := hT₀_min.one_le_ncard hne
      have hT₀_le : T₀.ncard ≤ S_tilde.ncard := htil.ncard_le hT₀_min
      have hT₀_eq : T₀.ncard = 1 := by omega
      obtain ⟨u', hu'⟩ := Set.ncard_eq_one.mp hT₀_eq
      obtain ⟨Q', hQ'⟩ := hT₀_sub (show u' ∈ T₀ by rw [hu']; exact rfl)
      have hdeg_T₀ : k + 1 ≤ (G.neighborSet u').ncard := hQ' ▸ (huQ_mem Q').2
      have hsum_le : degSum G T₀ ≤ degSum G S_tilde :=
        htil.degSum_le hT₀_min (by rw [hT₀_eq, hcard1])
      rw [hu', hS_tilde, degSum_singleton, degSum_singleton] at hsum_le
      omega

/-- Under the hypotheses of Case 1 (`|S_tilde| = 1`), the neighborhood `A_{Q₁}` of the unique
component `Q₁` of `G - S` equals all of `S`. -/
theorem compNeighbors_eq_of_optimal_ncard_eq_one {k : ℕ} (hk : 2 ≤ k) {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    (hcase : DegSumCase1 k G ∨ DegSumCase2 k G)
    (hδ : (G.minDegree : ℝ) < stemFreeConst k * Real.sqrt (Fintype.card V))
    {S_tilde : Set V}
    (htil : IsOptimalDomSet G (smallDegSet G (degSumThreshold k G)) S_tilde)
    (hcard1 : S_tilde.ncard = 1)
    (hsmall : ∀ u ∈ smallDegSet G (degSumThreshold k G),
      DominatesComps G (smallDegSet G (degSumThreshold k G)) {u} →
      (G.neighborSet u).ncard ≤ k)
    (Q₁ : (G.induce (smallDegSet G (degSumThreshold k G))ᶜ).ConnectedComponent) :
    compNeighbors G (smallDegSet G (degSumThreshold k G)) Q₁ =
      smallDegSet G (degSumThreshold k G) := by
  classical
  let S := smallDegSet G (degSumThreshold k G)
  let H := G.induce Sᶜ
  have hq1 : Nat.card H.ConnectedComponent = 1 :=
    card_component_eq_one_of_optimal_ncard_eq_one hk hconn hcase hδ htil hcard1 hsmall
  have hsub_comp : Subsingleton H.ConnectedComponent := by
    let _ : Fintype H.ConnectedComponent := Fintype.ofFinite _
    exact Fintype.card_le_one_iff_subsingleton.mp (by rw [← Nat.card_eq_fintype_card, hq1])
  have hQ₁_univ : ∀ x : ↥(Sᶜ : Set V), x ∈ Q₁.supp := fun x ↦
    (ConnectedComponent.mem_supp_iff Q₁ x).mpr (Subsingleton.elim _ _)
  have hle_AQ₁ : ∀ u ∈ compNeighbors G S Q₁, (G.neighborSet u).ncard ≤ k := fun u hu ↦ by
    obtain ⟨huS, v, hvQ₁, hadj⟩ := mem_compNeighbors_iff.mp hu
    exact hsmall u huS (dominatesComps_iff.mpr ⟨Set.singleton_subset_iff.mpr huS,
      fun Q ↦ ⟨u, rfl, v, Subsingleton.elim Q₁ Q ▸ hvQ₁, hadj⟩⟩)
  rcases hcase with h1 | h2
  · have h1_iff := degSumCase1_iff.mp h1
    by_contra hne_AS
    let L₁ : Set V := S \ compNeighbors G S Q₁
    let L₂ : Set V := compNeighbors G S Q₁
    let L₃ : Set V := ⋃ u ∈ L₂, G.neighborSet u ∩ Sᶜ
    let L₄ : Set V := Sᶜ \ L₃
    have hL₁_ne : L₁.Nonempty := by
      by_contra! hemp
      refine hne_AS (Set.Subset.antisymm compNeighbors_subset fun x hxS ↦ ?_)
      by_contra hxL₂
      exact Set.notMem_empty x (hemp ▸ ⟨hxS, hxL₂⟩)
    have hL₂_ne : L₂.Nonempty := by
      obtain ⟨u, huS, _, hdom_u⟩ := singleton_dominates_of_optimal htil hcard1
      obtain ⟨w, hw, v, hvQ, hadj⟩ := (dominatesComps_iff.mp hdom_u).2 Q₁
      rw [Set.mem_singleton_iff.mp hw] at hadj
      exact ⟨u, mem_compNeighbors_iff.mpr ⟨huS, v, hvQ, hadj⟩⟩
    have hL₃_ne : L₃.Nonempty := by
      obtain ⟨u₂, hu₂⟩ := hL₂_ne
      obtain ⟨_, v, _, hadj⟩ := mem_compNeighbors_iff.mp hu₂
      exact ⟨v.1, Set.mem_biUnion hu₂ ⟨hadj, v.2⟩⟩
    have hcl : G.IsClique S := isClique_smallDegSet (degSumThreshold_le_sigmaTwo (Or.inl h1))
    have hL₁_union_L₂ : L₁ ∪ L₂ = S := Set.sdiff_union_of_subset compNeighbors_subset
    have hL₁_disj_L₂ : Disjoint L₁ L₂ := disjoint_sdiff_self_left
    have hL₁_pos : 1 ≤ L₁.ncard := (Set.ncard_pos).mpr hL₁_ne
    have hL₂_pos : 1 ≤ L₂.ncard := (Set.ncard_pos).mpr hL₂_ne
    have hS_eq : S.ncard = L₁.ncard + L₂.ncard := by
      rw [← hL₁_union_L₂, Set.ncard_union_eq hL₁_disj_L₂]
    have hu₂_bounds : ∀ u₂ ∈ L₂,
        (G.neighborSet u₂ ∩ Sᶜ).ncard ≤ k - 1 ∧ S.ncard ≤ k := fun u₂ hu₂ ↦ by
      have hle_k : (G.neighborSet u₂).ncard ≤ k := hle_AQ₁ u₂ hu₂
      obtain ⟨hu₂S, v, _, hadj⟩ := mem_compNeighbors_iff.mp hu₂
      have hsp := ncard_neighborSet_compl_add_of_isClique hcl hu₂S
      have hpos_sc : 1 ≤ (G.neighborSet u₂ ∩ Sᶜ).ncard :=
        (Set.ncard_pos).mpr ⟨v.1, hadj, v.2⟩
      omega
    have ⟨u₂₀, hu₂₀⟩ := hL₂_ne
    have hS_le_k : S.ncard ≤ k := (hu₂_bounds u₂₀ hu₂₀).2
    have hL₂_le_k1 : L₂.ncard ≤ k - 1 := by omega
    have hL₃_le : L₃.ncard ≤ (k - 1) * (k - 1) :=
      (ncard_biUnion_inter_le L₂ (fun u ↦ G.neighborSet u ∩ Sᶜ)
        fun u hu ↦ (hu₂_bounds u hu).1).trans (Nat.mul_le_mul_right _ hL₂_le_k1)
    have hN1 := sub_ge_zero_of_degSumOrderThreshold0_le h1_iff.1
    have hc4 := four_le_stemFreeConst hk
    have hsqrt_nn : 0 ≤ Real.sqrt (Fintype.card V) := Real.sqrt_nonneg _
    have hn_ge : 2 * k * k + 4 * k + 4 ≤ Fintype.card V := by
      have hcast : (2 * (k : ℝ) * (k : ℝ) + 4 * (k : ℝ) + 4) ≤ (Fintype.card V : ℝ) := by
        nlinarith
      exact_mod_cast hcast
    have hL₃_sub : L₃ ⊆ Sᶜ := by
      rintro x hx; simp only [L₃, Set.mem_iUnion] at hx; obtain ⟨_, _, _, hxSc⟩ := hx; exact hxSc
    have hL₄_ne : L₄.Nonempty := by
      have hsum : L₃.ncard + L₄.ncard = (Sᶜ : Set V).ncard := by
        rw [← Set.ncard_union_eq disjoint_sdiff_self_right, Set.union_sdiff_cancel hL₃_sub]
      rw [Set.ncard_compl, Nat.card_eq_fintype_card] at hsum
      have hL₃_kk : L₃.ncard ≤ k * k :=
        hL₃_le.trans (Nat.mul_le_mul (Nat.sub_le k 1) (Nat.sub_le k 1))
      have hlt : S.ncard + L₃.ncard < Fintype.card V := by nlinarith
      exact (Set.ncard_pos).mp (by omega)
    have ⟨u₁, hu₁⟩ := hL₁_ne
    have hu₁_disj : Disjoint (G.neighborSet u₁) Sᶜ :=
      Set.disjoint_left.mpr fun w hwu₁ hwSc ↦
        hu₁.2 (mem_compNeighbors_iff.mpr ⟨hu₁.1, ⟨w, hwSc⟩, hQ₁_univ ⟨w, hwSc⟩, hwu₁⟩)
    have hu₁_deg : (G.neighborSet u₁).ncard = S.ncard - 1 := by
      have hsp := ncard_neighborSet_compl_add_of_isClique hcl hu₁.1
      rw [hu₁_disj.inter_eq, Set.ncard_empty, add_zero] at hsp
      exact hsp.symm
    have hS_lt_n : S.ncard < Fintype.card V := by
      obtain ⟨v₄, hv₄⟩ := hL₄_ne
      have hle := Set.ncard_le_ncard (show S ⊆ Set.univ \ {v₄} from fun x hx ↦
        ⟨Set.mem_univ x, fun hxv ↦ hv₄.1 (Set.mem_singleton_iff.mp hxv ▸ hx)⟩)
      rw [Set.ncard_sdiff (Set.subset_univ _), Set.ncard_univ, Set.ncard_singleton,
        Nat.card_eq_fintype_card] at hle
      omega
    have hv₄_nb : ∀ v₄ ∈ L₄, G.neighborSet v₄ = Sᶜ \ {v₄} := fun v₄ hv₄ ↦ by
      have hsub : G.neighborSet v₄ ⊆ Sᶜ \ {v₄} := fun w hwa ↦ ⟨fun hwS ↦ by
        by_cases hwL₂ : w ∈ L₂
        · exact hv₄.2 (Set.mem_biUnion hwL₂ ⟨hwa.symm, hv₄.1⟩)
        · exact hwL₂ (mem_compNeighbors_iff.mpr ⟨hwS, ⟨v₄, hv₄.1⟩, hQ₁_univ ⟨v₄, hv₄.1⟩, hwa.symm⟩),
        hwa.ne'⟩
      have hle_card : (G.neighborSet v₄).ncard ≤ Fintype.card V - S.ncard - 1 := by
        have hnc := Set.ncard_le_ncard hsub
        rwa [Set.ncard_sdiff_singleton_of_mem hv₄.1, Set.ncard_compl,
          Nat.card_eq_fintype_card] at hnc
      have hsig := le_sigmaTwo_iff_ncard.mp h1_iff.2.1 u₁ v₄ (fun h ↦ hv₄.1 (h ▸ hu₁.1))
        (fun hadj ↦ hu₁_disj.le_bot ⟨hadj, hv₄.1⟩)
      have hsig_nat : Fintype.card V - 2 ≤
          (G.neighborSet u₁).ncard + (G.neighborSet v₄).ncard := by
        have hcast : ((Fintype.card V - 2 : ℕ) : ℝ) ≤
            (((G.neighborSet u₁).ncard + (G.neighborSet v₄).ncard : ℕ) : ℝ) := by
          rw [Nat.cast_sub (by omega)]; push_cast; linarith
        exact_mod_cast hcast
      have heq_card : (G.neighborSet v₄).ncard = (Sᶜ \ {v₄}).ncard := by
        rw [Set.ncard_sdiff_singleton_of_mem hv₄.1, Set.ncard_compl, Nat.card_eq_fintype_card]
        omega
      exact Set.eq_of_subset_of_ncard_le hsub heq_card.ge (Set.toFinite _)
    refine h1_iff.2.2 (isExceptionalGraph_iff.mpr
      ⟨L₁, L₂, L₃, L₄, isExceptionalPartition_iff.mpr ⟨?_, ?_, ?_, ?_, ?_⟩⟩)
    · refine ⟨hL₁_ne, hL₂_ne, hL₃_ne, hL₄_ne, hL₁_disj_L₂,
        Set.disjoint_left.mpr fun _ hx₁ hx₃ ↦ hL₃_sub hx₃ hx₁.1,
        Set.disjoint_left.mpr fun _ hx₁ hx₄ ↦ hx₄.1 hx₁.1,
        Set.disjoint_left.mpr fun _ hx₂ hx₃ ↦ hL₃_sub hx₃ (mem_compNeighbors_iff.mp hx₂).1,
        Set.disjoint_left.mpr fun _ hx₂ hx₄ ↦ hx₄.1 (mem_compNeighbors_iff.mp hx₂).1,
        disjoint_sdiff_self_right, ?_⟩
      rw [hL₁_union_L₂, Set.union_assoc, Set.union_sdiff_cancel hL₃_sub, Set.union_compl_self]
    · refine ⟨hL₁_union_L₂ ▸ hcl, fun a ha b hb hab ↦ ?_⟩
      have hmem : b ∈ G.neighborSet a := by rw [hv₄_nb a ha]; exact ⟨hb.1, hab.symm⟩
      exact hmem
    · intro u hu₁'
      rw [Set.union_sdiff_cancel hL₃_sub]
      exact Set.disjoint_left.mpr fun w hwu hwSc ↦
        hu₁'.2 (mem_compNeighbors_iff.mpr ⟨hu₁'.1, ⟨w, hwSc⟩, hQ₁_univ ⟨w, hwSc⟩, hwu⟩)
    · intro u₂ hu₂
      obtain ⟨_, v, _, hadj⟩ := mem_compNeighbors_iff.mp hu₂
      exact ⟨⟨v.1, hadj, Set.mem_biUnion hu₂ ⟨hadj, v.2⟩⟩,
        Set.disjoint_left.mpr fun _ hwu hw₄ ↦ hw₄.2 (Set.mem_biUnion hu₂ ⟨hwu, hw₄.1⟩),
        hle_AQ₁ u₂ hu₂⟩
    · intro v₃ hv₃
      have hv₃_Sc : v₃ ∈ Sᶜ := hL₃_sub hv₃
      simp only [L₃, Set.mem_iUnion] at hv₃
      obtain ⟨u₂, hu₂, hwu₂, _⟩ := hv₃
      refine ⟨⟨u₂, hwu₂.symm, hu₂⟩, fun v₄ hv₄ ↦ ?_, ?_⟩
      · have hne34 : v₃ ≠ v₄ := fun h ↦ hv₄.2 (h ▸ Set.mem_biUnion hu₂ ⟨hwu₂, hv₃_Sc⟩)
        have hmem : v₃ ∈ G.neighborSet v₄ := by rw [hv₄_nb v₄ hv₄]; exact ⟨hv₃_Sc, hne34⟩
        exact hmem.symm
      · have hsig := le_sigmaTwo_iff_ncard.mp h1_iff.2.1 u₁ v₃ (fun h ↦ hv₃_Sc (h ▸ hu₁.1))
          (fun hadj ↦ hu₁_disj.le_bot ⟨hadj, hv₃_Sc⟩)
        have hsig_nat : Fintype.card V - 2 ≤
            (G.neighborSet u₁).ncard + (G.neighborSet v₃).ncard := by
          have hcast : ((Fintype.card V - 2 : ℕ) : ℝ) ≤
              (((G.neighborSet u₁).ncard + (G.neighborSet v₃).ncard : ℕ) : ℝ) := by
            rw [Nat.cast_sub (by omega)]; push_cast; linarith
          exact_mod_cast hcast
        rw [hL₁_union_L₂]; omega
  · exact (card_component_eq_one_and_compNeighbors_eq_of_case2 hk hconn h2 hδ Q₁ hle_AQ₁).2

/-- **Case 1 (`|S_tilde| = 1`)**: under `(G1)` or `(G2)` with `2 ≤ k`, `G` connected,
`δ(G) < c_k √n`, an optimal dominating set `S_tilde` of size `1`, and `d_G(u) ≤ k` for every
singleton dominating vertex `u ∈ S`, `G` admits a `[2, k]`-spanning tree. -/
theorem exists_isSpanningStemFreeTree_of_optimal_ncard_eq_one {k : ℕ} (hk : 2 ≤ k) {V : Type*}
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    (hcase : DegSumCase1 k G ∨ DegSumCase2 k G)
    (hδ : (G.minDegree : ℝ) < stemFreeConst k * Real.sqrt (Fintype.card V))
    {S_tilde : Set V}
    (htil : IsOptimalDomSet G (smallDegSet G (degSumThreshold k G)) S_tilde)
    (hcard1 : S_tilde.ncard = 1)
    (hsmall : ∀ u ∈ smallDegSet G (degSumThreshold k G),
      DominatesComps G (smallDegSet G (degSumThreshold k G)) {u} →
      (G.neighborSet u).ncard ≤ k) :
    ∃ T : SimpleGraph V, G.IsSpanningStemFreeTree k T := by
  classical
  let S := smallDegSet G (degSumThreshold k G)
  let H := G.induce Sᶜ
  obtain ⟨Q₁⟩ := compl_smallDegSet_nonempty hk hcase hδ
  have hq1 : Nat.card H.ConnectedComponent = 1 :=
    card_component_eq_one_of_optimal_ncard_eq_one hk hconn hcase hδ htil hcard1 hsmall
  have hAQ₁ : compNeighbors G S Q₁ = S :=
    compNeighbors_eq_of_optimal_ncard_eq_one hk hconn hcase hδ htil hcard1 hsmall Q₁
  have hsub_comp : Subsingleton H.ConnectedComponent := by
    let _ : Fintype H.ConnectedComponent := Fintype.ofFinite _
    exact Fintype.card_le_one_iff_subsingleton.mp (by rw [← Nat.card_eq_fintype_card, hq1])
  have hcompl_conn : H.Connected := by
    have : Nonempty ↥(Sᶜ : Set V) := ⟨Q₁.nonempty_supp.some⟩
    exact ⟨fun _ _ ↦ ConnectedComponent.exact (Subsingleton.elim _ _)⟩
  obtain ⟨u_tilde, hu_tilde_S, _, hdom_tilde⟩ := singleton_dominates_of_optimal htil hcard1
  have hS_le_k : S.ncard ≤ k := by
    have hcl : G.IsClique S := isClique_smallDegSet (degSumThreshold_le_sigmaTwo hcase)
    obtain ⟨w, hw, v, _, hadj⟩ := (dominatesComps_iff.mp hdom_tilde).2 Q₁
    rw [Set.mem_singleton_iff.mp hw] at hadj
    have hpos_sc : 1 ≤ (G.neighborSet u_tilde ∩ Sᶜ).ncard :=
      (Set.ncard_pos).mpr ⟨v.1, hadj, v.2⟩
    have hle_k : (G.neighborSet u_tilde).ncard ≤ k := hsmall u_tilde hu_tilde_S hdom_tilde
    have hsum := ncard_neighborSet_compl_add_of_isClique hcl hu_tilde_S
    omega
  have hex_attach : ∀ s : S, ∃ v : ↥(Sᶜ : Set V), G.Adj s.1 v.1 := fun s ↦ by
    have hsA : s.1 ∈ compNeighbors G S Q₁ := hAQ₁.symm ▸ s.2
    obtain ⟨_, v, _, hadj⟩ := mem_compNeighbors_iff.mp hsA
    exact ⟨v, hadj⟩
  let attach : S → ↥(Sᶜ : Set V) := fun s ↦ (hex_attach s).choose
  have hadj_att : ∀ s : S, G.Adj s.1 (attach s).1 := fun s ↦ (hex_attach s).choose_spec
  let W : Set ↥(Sᶜ : Set V) := Set.range attach
  have hW_ne : W.Nonempty := ⟨attach ⟨u_tilde, hu_tilde_S⟩, ⟨u_tilde, hu_tilde_S⟩, rfl⟩
  have hW_le_k : W.ncard ≤ k := by
    have hrange : W.ncard ≤ S.ncard := by
      rw [show W = attach '' Set.univ by simp [W]]
      exact (Set.ncard_image_le (Set.toFinite _)).trans_eq
        (by rw [Set.ncard_univ, Nat.card_coe_set_eq])
    exact hrange.trans hS_le_k
  let _ : Fintype ↥(Sᶜ : Set V) := Fintype.ofFinite _
  have hmd_compl : degSumThreshold k G / 2 - (S.ncard : ℝ) ≤ (H.minDegree : ℝ) :=
    minDegree_induce_compl_smallDegSet_ge ⟨Q₁.nonempty_supp.some⟩
  have hsqrt_le : Real.sqrt (Fintype.card ↥(Sᶜ : Set V)) ≤ Real.sqrt (Fintype.card V) :=
    Real.sqrt_le_sqrt (Nat.cast_le.mpr (Fintype.card_le_of_injective _ Subtype.val_injective))
  have hmul_le := mul_le_mul_of_nonneg_left hsqrt_le (stemFreeConst_nonneg k)
  have hS_r : (S.ncard : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hS_le_k
  have hW_r : (W.ncard : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hW_le_k
  have hk_r : (2 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk
  have hW_mul : (k : ℝ) * (W.ncard : ℝ) ≤ (k : ℝ) ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hW_r (by positivity : (0 : ℝ) ≤ k)
    rwa [← sq] at h
  have hdeg_compl : stemFreeConst k * Real.sqrt (Fintype.card ↥(Sᶜ : Set V)) +
      (k : ℝ) * (W.ncard : ℝ) - 1 ≤ (H.minDegree : ℝ) := by
    rcases hcase with h1 | h2
    · have hN1 := sub_ge_zero_of_degSumOrderThreshold0_le (degSumCase1_iff.mp h1).1
      have hck_nn : 0 ≤ stemFreeConst k * Real.sqrt (Fintype.card V) :=
        mul_nonneg (stemFreeConst_nonneg k) (Real.sqrt_nonneg _)
      have h_eq := degSumThreshold_eq_of_case1 h1
      have hmd' : ((Fintype.card V : ℝ) - 2) / 2 - (S.ncard : ℝ) ≤ (H.minDegree : ℝ) := by
        linarith only [hmd_compl, show degSumThreshold k G / 2 = ((Fintype.card V : ℝ) - 2) / 2 by
          rw [h_eq]]
      linarith only [hmd', hN1, hck_nn, hmul_le, hS_r, hk_r, hW_mul]
    · have hN2 := add_lt_div_four_of_degSumOrderThreshold1_le hk (degSumCase2_iff.mp h2).2.1
      have h_eq := degSumThreshold_eq_of_case2 h2
      have hmd' : ((Fintype.card V : ℝ) + 2 * (k : ℝ) - 2) / 4 - (S.ncard : ℝ) ≤
          (H.minDegree : ℝ) := by
        linarith only [hmd_compl,
          show degSumThreshold k G / 2 = ((Fintype.card V : ℝ) + 2 * (k : ℝ) - 2) / 4 by
            rw [h_eq]; ring]
      linarith only [hmd', hN2, hmul_le, hS_r, hk_r, hW_mul, sq_nonneg (k : ℝ)]
  obtain ⟨T_R, hT_R⟩ := exists_isSpanningGoodTree hk hcompl_conn hW_ne hdeg_compl
  exact exists_isSpanningStemFreeTree_of_goodTree_compl attach hadj_att hT_R

end CaseOne

/-! ### 3. Two-Component Small-Degree Configuration (Claim 3.3) -/

section ClaimThreeThree

/-- **Claim 3.3**: under `(G2)` with `2 ≤ k`, if `G - S` has exactly two
connected components `Q₀` and `Q₁` with `|V(Q₀)| ≤ |V(Q₁)|`, `u₀, u₁ ∈ S` satisfy
`N_G(u_i) ∩ V(Q_{1-i}) = ∅` and `N_G(u_i) ∩ V(Q_i) ≠ ∅`, `|S| ≤ 2k - 1`, and every `u ∈ S` has
degree at most `2k - 1`, then `G` admits a `[2, k]`-spanning tree. -/
theorem exists_isSpanningStemFreeTree_of_two_comps_all_le {k : ℕ} (hk : 2 ≤ k) {V : Type*}
    [Fintype V] {G : SimpleGraph V} (hG2 : DegSumCase2 k G)
    (Q₀ Q₁ : (G.induce (smallDegSet G (degSumThreshold k G))ᶜ).ConnectedComponent)
    (hQ_ne : Q₀ ≠ Q₁)
    (hQ_univ : ∀ Q : (G.induce (smallDegSet G (degSumThreshold k G))ᶜ).ConnectedComponent,
      Q = Q₀ ∨ Q = Q₁)
    (hQ_le : Q₀.supp.ncard ≤ Q₁.supp.ncard)
    {u₀ u₁ : V} (hu₀S : u₀ ∈ smallDegSet G (degSumThreshold k G))
    (hu₁S : u₁ ∈ smallDegSet G (degSumThreshold k G)) (hu_ne : u₀ ≠ u₁)
    (hdisj_adj : (∀ v ∈ Q₀.supp, ¬ G.Adj u₁ v.1) ∧ (∀ v ∈ Q₁.supp, ¬ G.Adj u₀ v.1))
    (hdom₀ : ∃ v ∈ Q₀.supp, G.Adj u₀ v.1) (hdom₁ : ∃ v ∈ Q₁.supp, G.Adj u₁ v.1)
    (hS_le : (smallDegSet G (degSumThreshold k G)).ncard ≤ 2 * k - 1)
    (hle_deg : ∀ u ∈ smallDegSet G (degSumThreshold k G), (G.neighborSet u).ncard ≤ 2 * k - 1) :
    ∃ T : SimpleGraph V, G.IsSpanningStemFreeTree k T := by
  classical
  let S := smallDegSet G (degSumThreshold k G)
  let H := G.induce Sᶜ
  have hG2_iff := degSumCase2_iff.mp hG2
  have hS_le' : S.ncard ≤ 2 * k - 1 := hS_le
  have hcl : G.IsClique S := isClique_smallDegSet (degSumThreshold_le_sigmaTwo (Or.inr hG2))
  have hS_ge2 : 2 ≤ S.ncard := by
    have hsub : ({u₀, u₁} : Set V) ⊆ S := by rintro z (rfl | rfl) <;> assumption
    exact (Set.ncard_pair hu_ne).symm.trans_le (Set.ncard_le_ncard hsub)
  let V₀ : Set V := (fun z : ↥(Sᶜ : Set V) ↦ z.1) '' Q₀.supp
  let V₁ : Set V := (fun z : ↥(Sᶜ : Set V) ↦ z.1) '' Q₁.supp
  have hV₀_sub : V₀ ⊆ Sᶜ := by rintro _ ⟨z, _, rfl⟩; exact z.2
  have hV₁_sub : V₁ ⊆ Sᶜ := by rintro _ ⟨z, _, rfl⟩; exact z.2
  have hV_disj : Disjoint V₀ V₁ := by
    refine Set.disjoint_left.mpr fun _ ⟨z₀, hz₀, hzx⟩ ⟨z₁, hz₁, hzy⟩ ↦ hQ_ne ?_
    have hz_eq : z₀ = z₁ := Subtype.ext (hzx.trans hzy.symm)
    exact ((ConnectedComponent.mem_supp_iff Q₀ z₀).mp hz₀).symm.trans
      (hz_eq ▸ (ConnectedComponent.mem_supp_iff Q₁ z₁).mp hz₁)
  have hV_union : V₀ ∪ V₁ = Sᶜ := by
    refine Set.Subset.antisymm (Set.union_subset hV₀_sub hV₁_sub) fun x hx ↦ ?_
    let z : ↥(Sᶜ : Set V) := ⟨x, hx⟩
    rcases hQ_univ (H.connectedComponentMk z) with h0 | h1
    · exact Or.inl ⟨z, (ConnectedComponent.mem_supp_iff Q₀ z).mpr h0, rfl⟩
    · exact Or.inr ⟨z, (ConnectedComponent.mem_supp_iff Q₁ z).mpr h1, rfl⟩
  have hV₀_nc : V₀.ncard = Q₀.supp.ncard := Set.ncard_image_of_injective _ Subtype.val_injective
  have hV₁_nc : V₁.ncard = Q₁.supp.ncard := Set.ncard_image_of_injective _ Subtype.val_injective
  have hV_sum : Q₀.supp.ncard + Q₁.supp.ncard = Fintype.card V - S.ncard := by
    rw [← hV₀_nc, ← hV₁_nc, ← Set.ncard_union_eq hV_disj, hV_union, Set.ncard_compl,
      Nat.card_eq_fintype_card]
  have hnb_V₀_le : ∀ u ∈ S \ {u₁}, (G.neighborSet u ∩ V₀).ncard ≤ 2 * k - S.ncard := fun u hu ↦ by
    have hsp := ncard_neighborSet_compl_add_of_isClique hcl hu.1
    have hle1 : (G.neighborSet u ∩ V₀).ncard ≤ (G.neighborSet u ∩ Sᶜ).ncard :=
      Set.ncard_le_ncard (Set.inter_subset_inter_right _ hV₀_sub)
    have hle2 := hle_deg u hu.1
    omega
  have hunion_nb_V₀ : (⋃ u ∈ S, G.neighborSet u ∩ V₀) =
      ⋃ u ∈ S \ {u₁}, G.neighborSet u ∩ V₀ := by
    ext x; simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_singleton_iff]
    refine ⟨fun ⟨u, huS, hax, hxV₀⟩ ↦ ⟨u, ⟨huS, fun hu_eq ↦ ?_⟩, hax, hxV₀⟩,
      fun ⟨u, ⟨huS, _⟩, hax, hxV₀⟩ ↦ ⟨u, huS, hax, hxV₀⟩⟩
    obtain ⟨v, hvQ₀, hvx⟩ := hxV₀
    subst hu_eq
    rw [← hvx] at hax
    exact hdisj_adj.1 v hvQ₀ hax
  have hnb_union_le : (⋃ u ∈ S, G.neighborSet u ∩ V₀).ncard ≤ (2 * k - 2) * (2 * k - 2) := by
    rw [hunion_nb_V₀]
    calc
      (⋃ u ∈ S \ {u₁}, G.neighborSet u ∩ V₀).ncard
        ≤ (S \ {u₁}).ncard * (2 * k - S.ncard) := ncard_biUnion_inter_le _ _ hnb_V₀_le
      _ = (S.ncard - 1) * (2 * k - S.ncard) := by rw [Set.ncard_sdiff_singleton_of_mem hu₁S]
      _ ≤ (2 * k - 2) * (2 * k - 2) := Nat.mul_le_mul (by omega) (by omega)
  let _ : Fintype Q₀.supp := Fintype.ofFinite _
  let _ : DecidableRel (H.induce Q₀.supp).Adj := Classical.decRel _
  have hQ₀_md := minDegree_induce_component_ge (degSumThreshold k G) Q₀
  have hQ₀_md' : ((Fintype.card V : ℝ) + 2 * (k : ℝ) - 2) / 4 - (S.ncard : ℝ) ≤
      ((H.induce Q₀.supp).minDegree : ℝ) := by
    have h_eq := degSumThreshold_eq_of_case2 hG2
    linarith only [hQ₀_md, show degSumThreshold k G / 2 =
      ((Fintype.card V : ℝ) + 2 * (k : ℝ) - 2) / 4 by rw [h_eq]; ring]
  have hQ₀_md_lt : (H.induce Q₀.supp).minDegree + 1 ≤ Q₀.supp.ncard := by
    obtain ⟨x₀, hx₀⟩ := Q₀.nonempty_supp
    have h1 := (H.induce Q₀.supp).minDegree_le_degree ⟨x₀, hx₀⟩
    have h2 := (H.induce Q₀.supp).degree_lt_card_verts ⟨x₀, hx₀⟩
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] at h2
    omega
  have hN3 := five_mul_sq_add_lt_div_four_of_degSumOrderThreshold1_le hk hG2_iff.2.1
  have hQ₀_gt : (2 * k - 2) * (2 * k - 2) < Q₀.supp.ncard := by
    have hS_r : (S.ncard : ℝ) ≤ 2 * (k : ℝ) - 1 := by
      have hc : (S.ncard : ℝ) ≤ ((2 * k - 1 : ℕ) : ℝ) := Nat.cast_le.mpr hS_le'
      rw [Nat.cast_sub (by omega)] at hc; push_cast at hc; exact hc
    have hQ₀_md_r : ((H.induce Q₀.supp).minDegree : ℝ) + 1 ≤ (Q₀.supp.ncard : ℝ) := by
      exact_mod_cast hQ₀_md_lt
    have hk_r : (2 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk
    have hdiff : (2 * (k : ℝ) - 2) * (2 * (k : ℝ) - 2) ≤ 5 * (k : ℝ) ^ 2 + 3 := by
      nlinarith only [hk_r]
    have hcast_sq : (((2 * k - 2) * (2 * k - 2) : ℕ) : ℝ) < (Q₀.supp.ncard : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_sub (by omega)]; push_cast
      linarith only [hQ₀_md', hQ₀_md_r, hN3, hS_r, hdiff]
    exact_mod_cast hcast_sq
  have hex_vstar : ∃ v_star ∈ V₀, v_star ∉ ⋃ u ∈ S, G.neighborSet u := by
    by_contra! hall
    have hsub : V₀ ⊆ ⋃ u ∈ S, G.neighborSet u ∩ V₀ := fun x hxV₀ ↦ by
      obtain ⟨u, huS, hax⟩ := Set.mem_iUnion₂.mp (hall x hxV₀)
      exact Set.mem_biUnion huS ⟨hax, hxV₀⟩
    have hle := Set.ncard_le_ncard hsub
    rw [hV₀_nc] at hle; omega
  obtain ⟨_, ⟨v_star, hv_star_Q₀, rfl⟩, hv_star_nadj⟩ := hex_vstar
  have hv_star_deg : (G.neighborSet v_star.1).ncard ≤ Q₀.supp.ncard - 1 := by
    have hsub : G.neighborSet v_star.1 ⊆
        (fun z : ↥(Sᶜ : Set V) ↦ z.1) '' (Q₀.supp \ {v_star}) := fun y hy ↦ by
      have hyS : y ∉ S := fun hyS ↦ hv_star_nadj (Set.mem_biUnion hyS hy.symm)
      exact ⟨⟨y, hyS⟩, ⟨Q₀.mem_supp_of_adj_mem_supp hv_star_Q₀ hy,
        fun heq ↦ hy.ne' (congrArg Subtype.val heq)⟩, rfl⟩
    have hle := Set.ncard_le_ncard hsub
    rwa [Set.ncard_image_of_injective _ Subtype.val_injective,
      Set.ncard_sdiff_singleton_of_mem hv_star_Q₀] at hle
  have hS_lt_n : S.ncard ≤ Fintype.card V := by
    simpa [Set.ncard_univ, Nat.card_eq_fintype_card] using Set.ncard_le_ncard (Set.subset_univ S)
  have hv_star_real : ((G.neighborSet v_star.1).ncard : ℝ) ≤
      ((Fintype.card V : ℝ) - (S.ncard : ℝ)) / 2 - 1 := by
    have hQ₀_pos : 1 ≤ Q₀.supp.ncard := (Set.ncard_pos).mpr ⟨v_star, hv_star_Q₀⟩
    have h2Q₀ : 2 * Q₀.supp.ncard ≤ Fintype.card V - S.ncard := by omega
    have h2Q₀_r : 2 * (Q₀.supp.ncard : ℝ) ≤ (Fintype.card V : ℝ) - (S.ncard : ℝ) := by
      have hc : ((2 * Q₀.supp.ncard : ℕ) : ℝ) ≤ ((Fintype.card V - S.ncard : ℕ) : ℝ) :=
        Nat.cast_le.mpr h2Q₀
      rw [Nat.cast_mul, Nat.cast_sub hS_lt_n] at hc; push_cast at hc; exact hc
    have hd_r : ((G.neighborSet v_star.1).ncard : ℝ) ≤ (Q₀.supp.ncard : ℝ) - 1 := by
      have hc : ((G.neighborSet v_star.1).ncard : ℝ) ≤ ((Q₀.supp.ncard - 1 : ℕ) : ℝ) :=
        Nat.cast_le.mpr hv_star_deg
      rw [Nat.cast_sub hQ₀_pos] at hc; push_cast at hc; exact hc
    linarith
  let U₀ : Set V := G.neighborSet u₀ ∩ V₀
  let U₁ : Set V := G.neighborSet u₁ ∩ V₁
  have hU₀_eq : G.neighborSet u₀ ∩ Sᶜ = U₀ := by
    ext x; refine ⟨fun ⟨ha, hxSc⟩ ↦ ?_, fun ⟨ha, hxV₀⟩ ↦ ⟨ha, hV₀_sub hxV₀⟩⟩
    rcases (hV_union.symm ▸ hxSc : x ∈ V₀ ∪ V₁) with hx0 | ⟨v, hvQ₁, rfl⟩
    · exact ⟨ha, hx0⟩
    · exact absurd ha (hdisj_adj.2 v hvQ₁)
  have hU₁_eq : G.neighborSet u₁ ∩ Sᶜ = U₁ := by
    ext x; refine ⟨fun ⟨ha, hxSc⟩ ↦ ?_, fun ⟨ha, hxV₁⟩ ↦ ⟨ha, hV₁_sub hxV₁⟩⟩
    rcases (hV_union.symm ▸ hxSc : x ∈ V₀ ∪ V₁) with ⟨v, hvQ₀, rfl⟩ | hx1
    · exact absurd ha (hdisj_adj.1 v hvQ₀)
    · exact ⟨ha, hx1⟩
  have hU_lb : ∀ {u : V} {Uᵢ : Set V}, u ∈ S → G.neighborSet u ∩ Sᶜ = Uᵢ →
      (k : ℝ) - (S.ncard : ℝ) / 2 + 1 ≤ (Uᵢ.ncard : ℝ) := fun {u Uᵢ} huS hUeq ↦ by
    have hsig := le_sigmaTwo_iff_ncard.mp hG2_iff.2.2.1 u v_star.1 (fun h ↦ v_star.2 (h ▸ huS))
      (fun ha ↦ hv_star_nadj (Set.mem_biUnion huS ha))
    have hsp := ncard_neighborSet_compl_add_of_isClique hcl huS
    rw [hUeq] at hsp
    have hsp_r : ((S.ncard : ℝ) - 1) + (Uᵢ.ncard : ℝ) = ((G.neighborSet u).ncard : ℝ) := by
      have hc : ((S.ncard - 1 + Uᵢ.ncard : ℕ) : ℝ) = ((G.neighborSet u).ncard : ℝ) := by
        exact_mod_cast hsp
      rw [Nat.cast_add, Nat.cast_sub (by omega)] at hc; push_cast at hc; exact hc
    linarith
  have hp₀_lb := hU_lb hu₀S hU₀_eq
  have hp₁_lb := hU_lb hu₁S hU₁_eq
  have hp₀_ub : U₀.ncard ≤ 2 * k - 2 := by
    have hsp := ncard_neighborSet_compl_add_of_isClique hcl hu₀S
    rw [hU₀_eq] at hsp; have := hle_deg u₀ hu₀S; omega
  have hp₁_ub : U₁.ncard ≤ 2 * k - 2 := by
    have hsp := ncard_neighborSet_compl_add_of_isClique hcl hu₁S
    rw [hU₁_eq] at hsp; have := hle_deg u₁ hu₁S; omega
  have hp₀_pos : 1 ≤ U₀.ncard := by
    obtain ⟨v, hvQ₀, hadj⟩ := hdom₀; exact (Set.ncard_pos).mpr ⟨v.1, hadj, ⟨v, hvQ₀, rfl⟩⟩
  have hp₁_pos : 1 ≤ U₁.ncard := by
    obtain ⟨v, hvQ₁, hadj⟩ := hdom₁; exact (Set.ncard_pos).mpr ⟨v.1, hadj, ⟨v, hvQ₁, rfl⟩⟩
  let S_rem : Set V := S \ {u₀, u₁}
  have hS_rem_nc : S_rem.ncard = S.ncard - 2 := by
    have hsub : ({u₀, u₁} : Set V) ⊆ S := by rintro z (rfl | rfl) <;> assumption
    rw [Set.ncard_sdiff hsub, Set.ncard_pair hu_ne]
  have hceil_le : (S_rem.ncard + 1) / 2 ≤ (Set.toFinite S_rem).toFinset.card := by
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]; omega
  obtain ⟨S'₀fin, hS'₀_sub, hS'₀_card⟩ := Finset.exists_subset_card_eq hceil_le
  let S'₀ : Set V := S'₀fin
  let S'₁ : Set V := S_rem \ S'₀
  have hS'₀_sub_rem : S'₀ ⊆ S_rem := fun _ hx ↦ (Set.Finite.mem_toFinset _).mp (hS'₀_sub hx)
  have hS'₀_nc : S'₀.ncard = (S_rem.ncard + 1) / 2 := by rw [Set.ncard_coe_finset, hS'₀_card]
  have hS'₁_nc : S'₁.ncard = S_rem.ncard / 2 := by
    rw [Set.ncard_sdiff hS'₀_sub_rem, hS'₀_nc]; omega
  have hS'₀_ge_S'₁ : S'₁.ncard ≤ S'₀.ncard := by rw [hS'₁_nc, hS'₀_nc]; omega
  have hS'₁_lb : ((S.ncard : ℝ) - 3) / 2 ≤ (S'₁.ncard : ℝ) := by
    have hnat : S.ncard - 3 ≤ 2 * S'₁.ncard := by rw [hS'₁_nc, hS_rem_nc]; omega
    by_cases h3 : 3 ≤ S.ncard
    · have hc : ((S.ncard - 3 : ℕ) : ℝ) ≤ ((2 * S'₁.ncard : ℕ) : ℝ) := Nat.cast_le.mpr hnat
      rw [Nat.cast_sub h3, Nat.cast_mul] at hc; push_cast at hc; linarith
    · have hS2 : S.ncard = 2 := by omega
      rw [hS2]; linarith [Nat.cast_nonneg (α := ℝ) S'₁.ncard]
  have hcore₀ : k ≤ S'₀.ncard + U₀.ncard := by
    have hS'₀_r : (S'₁.ncard : ℝ) ≤ (S'₀.ncard : ℝ) := Nat.cast_le.mpr hS'₀_ge_S'₁
    have hc : ((k - 1 : ℕ) : ℝ) < ((S'₀.ncard + U₀.ncard : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega)]; push_cast; linarith
    have hlt : k - 1 < S'₀.ncard + U₀.ncard := by exact_mod_cast hc
    omega
  have hcore₁ : k ≤ S'₁.ncard + U₁.ncard := by
    have hc : ((k - 1 : ℕ) : ℝ) < ((S'₁.ncard + U₁.ncard : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega)]; push_cast; linarith
    have hlt : k - 1 < S'₁.ncard + U₁.ncard := by exact_mod_cast hc
    omega
  let r₀ : S := ⟨u₀, hu₀S⟩
  let r₁ : S := ⟨u₁, hu₁S⟩
  let p_S : S → S := fun s ↦
    if s.1 = u₀ then r₀ else if s.1 = u₁ then r₀ else if s.1 ∈ S'₀ then r₀ else r₁
  let ρ_S : S → ℕ := fun s ↦
    if s.1 = u₀ then 0 else if s.1 = u₁ ∨ s.1 ∈ S'₀ then 1 else 2
  have hu₁_not_S'₀ : u₁ ∉ S'₀ := fun h ↦ (hS'₀_sub_rem h).2 (Or.inr rfl)
  have hu₀_not_S'₀ : u₀ ∉ S'₀ := fun h ↦ (hS'₀_sub_rem h).2 (Or.inl rfl)
  have hu₀_not_S'₁ : u₀ ∉ S'₁ := fun h ↦ h.1.2 (Or.inl rfl)
  have hu₁_not_S'₁ : u₁ ∉ S'₁ := fun h ↦ h.1.2 (Or.inr rfl)
  have hp_r₁ : p_S r₁ = r₀ := by
    dsimp only [p_S, r₁]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hu_ne.symm),
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
  have hp_S0 : ∀ {w : S}, w.1 ∈ S'₀ → p_S w = r₀ := fun {w} hw ↦ by
    have hw0 : w.1 ≠ u₀ := fun h ↦ hu₀_not_S'₀ (h ▸ hw)
    have hw1 : w.1 ≠ u₁ := fun h ↦ hu₁_not_S'₀ (h ▸ hw)
    dsimp only [p_S]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hw0),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hw1),
      ite_eq_left_iff.mpr (fun h ↦ absurd hw h)]
  have hp_S1 : ∀ {w : S}, w.1 ∈ S'₁ → p_S w = r₁ := fun {w} hw ↦ by
    have hw0 : w.1 ≠ u₀ := fun h ↦ hu₀_not_S'₁ (h ▸ hw)
    have hw1 : w.1 ≠ u₁ := fun h ↦ hu₁_not_S'₁ (h ▸ hw)
    dsimp only [p_S]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hw0),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hw1),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hw.2)]
  have hρ_r₀ : ρ_S r₀ = 0 := by
    dsimp only [ρ_S, r₀]; exact ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)
  have hρ_r₁ : ρ_S r₁ = 1 := by
    dsimp only [ρ_S, r₁]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hu_ne.symm),
      ite_eq_left_iff.mpr (fun h ↦ absurd (Or.inl rfl) h)]
  have hρ_S0 : ∀ {w : S}, w.1 ∈ S'₀ → ρ_S w = 1 := fun {w} hw ↦ by
    have hw0 : w.1 ≠ u₀ := fun h ↦ hu₀_not_S'₀ (h ▸ hw)
    dsimp only [ρ_S]
    split_ifs with h0 h1
    · exact absurd h0 hw0
    · rfl
    · exact absurd (Or.inr hw) h1
  have hρ_S1 : ∀ {w : S}, w.1 ∈ S'₁ → ρ_S w = 2 := fun {w} hw ↦ by
    have hw0 : w.1 ≠ u₀ := fun h ↦ hu₀_not_S'₁ (h ▸ hw)
    have hw1 : w.1 ≠ u₁ := fun h ↦ hu₁_not_S'₁ (h ▸ hw)
    dsimp only [ρ_S]
    split_ifs with h0 h1
    · exact absurd h0 hw0
    · rcases h1 with h1 | h1
      · exact absurd h1 hw1
      · exact absurd h1 hw.2
    · rfl
  have hρ_S : ∀ s : S, s ≠ r₀ → ρ_S (p_S s) < ρ_S s := fun s hs ↦ by
    have hs0 : s.1 ≠ u₀ := fun h ↦ hs (Subtype.ext h)
    by_cases hs1 : s.1 = u₁
    · have hs_r₁ : s = r₁ := Subtype.ext hs1
      rw [hs_r₁, hp_r₁, hρ_r₀, hρ_r₁]; omega
    · by_cases hs'0 : s.1 ∈ S'₀
      · rw [hp_S0 hs'0, hρ_r₀, hρ_S0 hs'0]; omega
      · have hs'1 : s.1 ∈ S'₁ := ⟨⟨s.2, fun h ↦ h.elim hs0 hs1⟩, hs'0⟩
        rw [hp_S1 hs'1, hρ_r₁, hρ_S1 hs'1]; omega
  let H_S : SimpleGraph S := parentTree r₀ p_S
  have hHS_tree : H_S.IsTree := isTree_parentTree_of_lt hρ_S
  have hHS_le : H_S ≤ G.induce S := parentTree_le fun s hs ↦ by
    have hs0 : s.1 ≠ u₀ := fun h ↦ hs (Subtype.ext h)
    by_cases hs1 : s.1 = u₁
    · have hs_r₁ : s = r₁ := Subtype.ext hs1
      rw [hs_r₁, hp_r₁]; exact hcl hu₁S hu₀S hu_ne.symm
    · by_cases hs'0 : s.1 ∈ S'₀
      · rw [hp_S0 hs'0]; exact hcl s.2 hu₀S hs0
      · have hs'1 : s.1 ∈ S'₁ := ⟨⟨s.2, fun h ↦ h.elim hs0 hs1⟩, hs'0⟩
        rw [hp_S1 hs'1]; exact hcl s.2 hu₁S hs1
  have hHS_deg_r₀ : (H_S.neighborSet r₀).ncard = 1 + S'₀.ncard := by
    rw [ncard_neighborSet_parentTree_root]
    have heq : {w : S | w ≠ r₀ ∧ p_S w = r₀} = insert r₁ {w : S | w.1 ∈ S'₀} := by
      ext w; simp only [Set.mem_ofPred, Set.mem_insert_iff]
      refine ⟨fun ⟨hwr, hpw⟩ ↦ ?_, fun h ↦ ?_⟩
      · have hw0 : w.1 ≠ u₀ := fun h ↦ hwr (Subtype.ext h)
        by_cases hw1 : w.1 = u₁
        · exact Or.inl (Subtype.ext hw1)
        · by_cases hw'0 : w.1 ∈ S'₀
          · exact Or.inr hw'0
          · have hw'1 : w.1 ∈ S'₁ := ⟨⟨w.2, fun h ↦ h.elim hw0 hw1⟩, hw'0⟩
            rw [hp_S1 hw'1] at hpw
            exact absurd (congrArg Subtype.val hpw) hu_ne.symm
      · rcases h with rfl | hw'0
        · exact ⟨fun h ↦ hu_ne.symm (congrArg Subtype.val h), hp_r₁⟩
        · have hw0 : w.1 ≠ u₀ := fun h ↦ hu₀_not_S'₀ (h ▸ hw'0)
          exact ⟨fun h ↦ hw0 (congrArg Subtype.val h), hp_S0 hw'0⟩
    have hr₁_not : r₁ ∉ {w : S | w.1 ∈ S'₀} := fun h ↦ hu₁_not_S'₀ h
    have himg : Subtype.val '' {w : S | w.1 ∈ S'₀} = S'₀ := by
      ext x; simp only [Set.mem_image, Set.mem_ofPred]
      exact ⟨fun ⟨w, hw, hwx⟩ ↦ hwx ▸ hw, fun hx ↦ ⟨⟨x, (hS'₀_sub_rem hx).1⟩, hx, rfl⟩⟩
    rw [heq, Set.ncard_insert_of_notMem hr₁_not,
      ← Set.ncard_image_of_injective _ Subtype.val_injective, himg, Nat.add_comm]
  have hHS_deg_r₁ : (H_S.neighborSet r₁).ncard = 1 + S'₁.ncard := by
    rw [ncard_neighborSet_parentTree_of_ne hρ_S (fun h ↦ hu_ne.symm (congrArg Subtype.val h))]
    have heq : {w : S | w ≠ r₀ ∧ p_S w = r₁} = {w : S | w.1 ∈ S'₁} := by
      ext w; simp only [Set.mem_ofPred]
      refine ⟨fun ⟨hwr, hpw⟩ ↦ ?_, fun hw'1 ↦ ?_⟩
      · have hw0 : w.1 ≠ u₀ := fun h ↦ hwr (Subtype.ext h)
        by_cases hw1 : w.1 = u₁
        · have hw_r₁ : w = r₁ := Subtype.ext hw1
          rw [hw_r₁, hp_r₁] at hpw
          exact absurd (congrArg Subtype.val hpw) hu_ne
        · by_cases hw'0 : w.1 ∈ S'₀
          · rw [hp_S0 hw'0] at hpw; exact absurd (congrArg Subtype.val hpw) hu_ne
          · exact ⟨⟨w.2, fun h ↦ h.elim hw0 hw1⟩, hw'0⟩
      · have hw0 : w.1 ≠ u₀ := fun h ↦ hu₀_not_S'₁ (h ▸ hw'1)
        exact ⟨fun h ↦ hw0 (congrArg Subtype.val h), hp_S1 hw'1⟩
    have himg : Subtype.val '' {w : S | w.1 ∈ S'₁} = S'₁ := by
      ext x; simp only [Set.mem_image, Set.mem_ofPred]
      exact ⟨fun ⟨w, hw, hwx⟩ ↦ hwx ▸ hw, fun hx ↦ ⟨⟨x, hx.1.1⟩, hx, rfl⟩⟩
    rw [heq, ← Set.ncard_image_of_injective _ Subtype.val_injective, himg]
  have hHS_deg_other : ∀ s : S, s ≠ r₀ → s ≠ r₁ → (H_S.neighborSet s).ncard = 1 := by
    intro s hs0 hs1
    rw [ncard_neighborSet_parentTree_of_ne hρ_S hs0]
    have hemp : {w : S | w ≠ r₀ ∧ p_S w = s} = ∅ :=
      Set.eq_empty_of_forall_notMem fun w ⟨_, hpw⟩ ↦ by
        dsimp only [p_S] at hpw; split_ifs at hpw <;> [exact hs0 hpw.symm;
          exact hs0 hpw.symm; exact hs0 hpw.symm; exact hs1 hpw.symm]
    rw [hemp, Set.ncard_empty]
  let U : Set V := U₀ ∪ U₁
  have hU_disj : Disjoint U₀ U₁ := hV_disj.mono Set.inter_subset_right Set.inter_subset_right
  have hUS : U ⊆ Sᶜ := Set.union_subset (Set.inter_subset_right.trans hV₀_sub)
    (Set.inter_subset_right.trans hV₁_sub)
  let attach : U → S := fun x ↦ if x.1 ∈ U₀ then r₀ else r₁
  have hadj_att : ∀ x : U, G.Adj x.1 (attach x).1 := fun x ↦ by
    dsimp only [attach]; split_ifs with hx0
    · exact hx0.1.symm
    · exact ((x.2.resolve_left hx0).1).symm
  have hinj_supp : ∀ Q : H.ConnectedComponent,
      Function.Injective (fun z : Q.supp ↦ z.1.1) := fun _ _ _ h ↦ Subtype.ext (Subtype.ext h)
  have hFQ_ex : ∀ Q : H.ConnectedComponent, ∃ F_Q : SimpleGraph Q.supp,
      F_Q ≤ H.induce Q.supp ∧ F_Q.IsAcyclic ∧ Nat.card F_Q.ConnectedComponent =
        {z : Q.supp | z.1.1 ∈ U}.ncard ∧
      ∀ C : F_Q.ConnectedComponent, (C.supp ∩ {z : Q.supp | z.1.1 ∈ U}).ncard = 1 ∧
        IsGoodTree k {x : C.supp | x.1.1.1 ∈ U} (F_Q.induce C.supp) := fun Q ↦ by
    let U_Q : Set Q.supp := {z : Q.supp | z.1.1 ∈ U}
    have hUQ_bounds : U_Q.Nonempty ∧ U_Q.ncard ≤ 2 * k - 2 := by
      rcases hQ_univ Q with hQ | hQ
      · have himg : (fun z : Q.supp ↦ z.1.1) '' U_Q = U₀ := by
          ext x; simp only [Set.mem_image, Set.mem_ofPred, U_Q, U, Set.mem_union]
          refine ⟨fun ⟨z, hz, hzx⟩ ↦ hzx ▸ hz.elim id (fun hx1 ↦ False.elim ?_), fun hx ↦ ?_⟩
          · exact hV_disj.le_bot ⟨⟨z.1, hQ ▸ z.2, rfl⟩, hx1.2⟩
          · obtain ⟨z, hzQ₀, hzx⟩ := hx.2
            exact ⟨⟨z, hQ ▸ hzQ₀⟩, Or.inl (by simpa [hzx] using hx), hzx⟩
        have hnc : U_Q.ncard = U₀.ncard := by
          rw [← Set.ncard_image_of_injective _ (hinj_supp Q), himg]
        obtain ⟨x, hx⟩ := (Set.ncard_pos).mp (hnc ▸ hp₀_pos)
        exact ⟨⟨x, hx⟩, hnc ▸ hp₀_ub⟩
      · have himg : (fun z : Q.supp ↦ z.1.1) '' U_Q = U₁ := by
          ext x; simp only [Set.mem_image, Set.mem_ofPred, U_Q, U, Set.mem_union]
          refine ⟨fun ⟨z, hz, hzx⟩ ↦ hzx ▸ hz.elim (fun hx0 ↦ False.elim ?_) id, fun hx ↦ ?_⟩
          · exact hV_disj.le_bot ⟨hx0.2, ⟨z.1, hQ ▸ z.2, rfl⟩⟩
          · obtain ⟨z, hzQ₁, hzx⟩ := hx.2
            exact ⟨⟨z, hQ ▸ hzQ₁⟩, Or.inr (by simpa [hzx] using hx), hzx⟩
        have hnc : U_Q.ncard = U₁.ncard := by
          rw [← Set.ncard_image_of_injective _ (hinj_supp Q), himg]
        obtain ⟨x, hx⟩ := (Set.ncard_pos).mp (hnc ▸ hp₁_pos)
        exact ⟨⟨x, hx⟩, hnc ▸ hp₁_ub⟩
    have hmd_Q := minDegree_induce_component_ge (degSumThreshold k G) Q
    have hmd_Q' : ((Fintype.card V : ℝ) + 2 * (k : ℝ) - 2) / 4 - (S.ncard : ℝ) ≤
        ((H.induce Q.supp).minDegree : ℝ) := by
      have h_eq := degSumThreshold_eq_of_case2 hG2
      linarith only [hmd_Q, show degSumThreshold k G / 2 =
        ((Fintype.card V : ℝ) + 2 * (k : ℝ) - 2) / 4 by rw [h_eq]; ring]
    have hsqrt_le : Real.sqrt (Fintype.card Q.supp) ≤ Real.sqrt (Fintype.card V) :=
      Real.sqrt_le_sqrt (Nat.cast_le.mpr (Fintype.card_le_of_injective _ (hinj_supp Q)))
    have hmul_le := mul_le_mul_of_nonneg_left hsqrt_le (stemFreeConst_nonneg k)
    have hN2 := add_lt_div_four_of_degSumOrderThreshold1_le hk hG2_iff.2.1
    have hS_r : (S.ncard : ℝ) ≤ 2 * (k : ℝ) - 1 := by
      have hc : (S.ncard : ℝ) ≤ ((2 * k - 1 : ℕ) : ℝ) := Nat.cast_le.mpr hS_le'
      rw [Nat.cast_sub (by omega)] at hc; push_cast at hc; exact hc
    have hUQ_r : (U_Q.ncard : ℝ) ≤ 2 * (k : ℝ) - 2 := by
      have hc : (U_Q.ncard : ℝ) ≤ ((2 * k - 2 : ℕ) : ℝ) := Nat.cast_le.mpr hUQ_bounds.2
      rw [Nat.cast_sub (by omega)] at hc; push_cast at hc; exact hc
    have hmul_U : ((k : ℝ) + 1) * (U_Q.ncard : ℝ) ≤ 2 * (k : ℝ) ^ 2 - 2 := by
      have h1 := mul_le_mul_of_nonneg_left hUQ_r (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)
      linarith only [h1]
    have hdeg_Q : stemFreeConst k * Real.sqrt (Fintype.card Q.supp) +
        ((k : ℝ) + 1) * (U_Q.ncard : ℝ) - 1 ≤ ((H.induce Q.supp).minDegree : ℝ) := by
      linarith only [hmd_Q', hmul_le, hN2, hS_r, hmul_U, sq_nonneg (k : ℝ)]
    exact exists_spanningGoodForest hk (connected_induce_supp Q) hUQ_bounds.1 hdeg_Q
  let F_Q : ∀ Q : H.ConnectedComponent, SimpleGraph Q.supp := fun Q ↦ (hFQ_ex Q).choose
  refine exists_isSpanningStemFreeTree_of_coreTree_and_componentForests ⟨u₀, hu₀S⟩ hHS_le hHS_tree
    hUS attach hadj_att F_Q (fun Q ↦ (hFQ_ex Q).choose_spec.1)
    (fun Q ↦ (hFQ_ex Q).choose_spec.2.2.2) fun s ↦ ?_
  have hfib_r₀ : {u : U | attach u = r₀}.ncard = U₀.ncard := by
    have himg : Subtype.val '' {u : U | attach u = r₀} = U₀ := by
      ext x; simp only [Set.mem_image, Set.mem_ofPred, attach]
      refine ⟨fun ⟨u, hu, hux⟩ ↦ ?_, fun hx ↦ ⟨⟨x, Or.inl hx⟩, by simp [hx], rfl⟩⟩
      subst hux; by_contra hx0; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hx0)] at hu
      exact absurd (congrArg Subtype.val hu) hu_ne.symm
    rw [← Set.ncard_image_of_injective _ Subtype.val_injective, himg]
  have hfib_r₁ : {u : U | attach u = r₁}.ncard = U₁.ncard := by
    have himg : Subtype.val '' {u : U | attach u = r₁} = U₁ := by
      ext x; simp only [Set.mem_image, Set.mem_ofPred, attach]
      refine ⟨fun ⟨u, hu, hux⟩ ↦ ?_,
        fun hx ↦ ⟨⟨x, Or.inr hx⟩, by simp [show x ∉ U₀ from fun h ↦ hU_disj.le_bot ⟨h, hx⟩], rfl⟩⟩
      subst hux; by_cases hx0 : u.1 ∈ U₀
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hx0 h)] at hu
        exact absurd (congrArg Subtype.val hu) hu_ne
      · exact u.2.resolve_left hx0
    rw [← Set.ncard_image_of_injective _ Subtype.val_injective, himg]
  by_cases hs0 : s = r₀
  · subst hs0; rw [hHS_deg_r₀, hfib_r₀]; exact Or.inr (by omega)
  · by_cases hs1 : s = r₁
    · subst hs1; rw [hHS_deg_r₁, hfib_r₁]; exact Or.inr (by omega)
    · have hemp : {u : U | attach u = s} = ∅ :=
        Set.eq_empty_of_forall_notMem fun u hu ↦ by
          change (if u.1 ∈ U₀ then r₀ else r₁) = s at hu
          split_ifs at hu <;> [exact hs0 hu.symm; exact hs1 hu.symm]
      rw [hHS_deg_other s hs0 hs1, hemp, Set.ncard_empty]
      exact Or.inl rfl

end ClaimThreeThree

end Papers.arxiv_2303_03762
