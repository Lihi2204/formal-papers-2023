module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nemanja Draganić, Marc Kaufmann, David
   Munhá Correia, Kalina Petrova, Raphael Steiner, "Size‐Ramsey Numbers of Structurally Sparse
   Graphs", arXiv:2307.12028 (v2), https://arxiv.org/abs/2307.12028v2, DOI:
   https://doi.org/10.1002/rsa.70059. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphMinor.Bramble
public import PaperLib.Topology.BorsukUlam.NecklaceSplitting
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Balanced Treewidth Separators, Necklace Splitting, and Colored Vertex Separations

This module formalizes the structural separator and vertex-ordering machinery from Section 2
(`main.tex`, lines 432–466) of Draganić, Kaufmann, Munhá Correia,
Petrova, and Steiner, *Size-Ramsey numbers of structurally sparse graphs* (`arXiv:2307.12028`),
under standard Lean axioms:

1. **Robertson–Seymour $\frac{2}{3}$-balanced separation**: every finite simple graph of treewidth
   at most `t` admits a separator `S` of size at most `t + 1` partitioning `V \ S` into `A` and `B`
   with no edges between `A` and `B` and `#A, #B ≤ (2 / 3) * |V|`.
2. **Goldberg–West partial-coloring necklace splitting**: any partial `k`-coloring `c : R → Fin k`
   on a finite linear order `V` (and in particular `Fin n`) admits a partition into `k + 1`
   pairwise disjoint order-convex intervals whose first `r` and last `k + 1 - r` intervals split
   every color fiber within `⌈|c⁻¹(i)| / 2⌉`.
3. **Logarithmic treewidth separator ordering**: when subgraphs (or induced subgraphs) of `G` on
   `x` vertices have treewidth bounded by a monotone nonnegative function `t(x)`, `V` admits a
   linear ordering `v : Fin |V| ≃ V` and vertex neighborhoods `S(v_i) ∋ v_i` of size at most
   `∑_{j = 0}^{⌈log_{3/2}(|V|)⌉} (t((2/3)^j |V|) + 1)` separating strict predecessors from strict
   successors.
4. **Multi-color $\frac{1}{2}$-balanced vertex separation**: combining the separator ordering with
   Goldberg–West necklace splitting and single-vertex parity trimming yields a separator `S` of
   size at most `k + k * ∑_{j = 0}^{⌈log_{3/2}(|V|)⌉} (t((2/3)^j |V|) + 1)` whose complement splits
   into non-adjacent parts `(A, B)` halving every color class (`|A ∩ C_i|, |B ∩ C_i| ≤ |C_i| / 2`).

## Main declarations

* `Papers.arxiv_2307_12028.exists_balanced_separation_of_treewidth_le`
* `Papers.arxiv_2307_12028.exists_interval_partition_necklace_splitting`
* `Papers.arxiv_2307_12028.exists_interval_partition_necklace_splitting_fin`
* `Papers.arxiv_2307_12028.exists_separator_ordering_of_induce`
* `Papers.arxiv_2307_12028.exists_separator_ordering`
* `Papers.arxiv_2307_12028.exists_colored_balanced_separation_disjoint_of_induce`
* `Papers.arxiv_2307_12028.exists_colored_balanced_separation_disjoint`
* `Papers.arxiv_2307_12028.exists_colored_balanced_separation_of_induce`
* `Papers.arxiv_2307_12028.exists_colored_balanced_separation`
* `Papers.arxiv_2307_12028.exists_colored_balanced_separation_cycleGraph_five`

## Source correspondence

Corresponds to Section 2 of `main.tex` (`arXiv:2307.12028`,
lines 432–466):

* `\label{lem:balancedseps}` —
  `Papers.arxiv_2307_12028.exists_balanced_separation_of_treewidth_le`.
* `\label{thm:neclacesplitting}` —
  `Papers.arxiv_2307_12028.exists_interval_partition_necklace_splitting`,
  `Papers.arxiv_2307_12028.exists_interval_partition_necklace_splitting_fin`.
* `\label{lem:ordering}` —
  `Papers.arxiv_2307_12028.exists_separator_ordering`,
  `Papers.arxiv_2307_12028.exists_separator_ordering_of_induce`.
* `\label{cor:coloredseparation}` —
  `Papers.arxiv_2307_12028.exists_colored_balanced_separation`,
  `Papers.arxiv_2307_12028.exists_colored_balanced_separation_of_induce`,
  `Papers.arxiv_2307_12028.exists_colored_balanced_separation_disjoint`,
  `Papers.arxiv_2307_12028.exists_colored_balanced_separation_disjoint_of_induce`,
  `Papers.arxiv_2307_12028.exists_colored_balanced_separation_cycleGraph_five`.

## Formalization Notes

None.
-/

public section

open scoped Finset Function

namespace Papers.arxiv_2307_12028

open BorsukUlam

/-! ### Balanced separation in bounded-treewidth graphs -/

section BalancedSeparation

private lemma exists_subset_sum_le_two_thirds_of_lt_third {ι : Type*}
    (s : Finset ι) (w : ι → ℕ) {n : ℕ} (hlt : ∀ c ∈ s, 3 * w c < n) :
    ∃ J ⊆ s, 3 * (∑ c ∈ J, w c) ≤ 2 * n ∧ (J = s ∨ n ≤ 3 * (∑ c ∈ J, w c)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨∅, Finset.Subset.refl _, by simp, Or.inl rfl⟩
  | @insert a s' ha ih =>
    obtain ⟨J', hJ'sub, hJ'le, hJ'cases⟩ :=
      ih (fun c hc ↦ hlt c (Finset.mem_insert_of_mem hc))
    by_cases hge : n ≤ 3 * (∑ c ∈ J', w c)
    · exact ⟨J', hJ'sub.trans (Finset.subset_insert a s'), hJ'le, Or.inr hge⟩
    · have hJ'eq : J' = s' := hJ'cases.resolve_right hge
      subst hJ'eq
      have ha_lt : 3 * w a < n := hlt a (Finset.mem_insert_self a J')
      refine ⟨insert a J', Finset.Subset.refl _, ?_, Or.inl rfl⟩
      rw [Finset.sum_insert ha]
      omega

private lemma exists_balanced_subset_of_le_half {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (w : ι → ℕ) {n : ℕ}
    (hsum : ∑ c ∈ s, w c ≤ n) (hhalf : ∀ c ∈ s, 2 * w c ≤ n) :
    ∃ J ⊆ s, 3 * (∑ c ∈ J, w c) ≤ 2 * n ∧ 3 * (∑ c ∈ s \ J, w c) ≤ 2 * n := by
  by_cases hbig : ∃ c₀ ∈ s, n ≤ 3 * w c₀
  · obtain ⟨c₀, hc₀, hge⟩ := hbig
    refine ⟨{c₀}, Finset.singleton_subset_iff.mpr hc₀, ?_, ?_⟩
    · have hhalf₀ := hhalf c₀ hc₀
      rw [Finset.sum_singleton]
      omega
    · have hsplit : ∑ c ∈ s \ {c₀}, w c + ∑ c ∈ ({c₀} : Finset ι), w c = ∑ c ∈ s, w c :=
        Finset.sum_sdiff (Finset.singleton_subset_iff.mpr hc₀)
      rw [Finset.sum_singleton] at hsplit
      omega
  · push Not at hbig
    obtain ⟨J, hJsub, hJle, hJcases⟩ := exists_subset_sum_le_two_thirds_of_lt_third s w hbig
    refine ⟨J, hJsub, hJle, ?_⟩
    rcases hJcases with rfl | hge
    · simp
    · have hpart : ∑ c ∈ s \ J, w c + ∑ c ∈ J, w c = ∑ c ∈ s, w c :=
        Finset.sum_sdiff hJsub
      omega

private noncomputable def compVertexFinset {V : Type*} [Finite V] (G : SimpleGraph V) (S₀ : Set V)
    (c : (G.induce S₀ᶜ).ConnectedComponent) : Finset V :=
  (Set.toFinite (Subtype.val '' c.supp)).toFinset

private lemma mem_compVertexFinset_iff {V : Type*} [Finite V] {G : SimpleGraph V} {S₀ : Set V}
    {c : (G.induce S₀ᶜ).ConnectedComponent} {v : V} :
    v ∈ compVertexFinset G S₀ c ↔ ∃ x : ↑S₀ᶜ, x ∈ c.supp ∧ x.1 = v := by
  simp [compVertexFinset]

private lemma disjoint_compVertexFinset_of_ne {V : Type*} [Finite V] {G : SimpleGraph V}
    {S₀ : Set V} {c₁ c₂ : (G.induce S₀ᶜ).ConnectedComponent} (hne : c₁ ≠ c₂) :
    Disjoint (compVertexFinset G S₀ c₁) (compVertexFinset G S₀ c₂) := by
  rw [Finset.disjoint_left]
  intro v hv₁ hv₂
  obtain ⟨x₁, hx₁, rfl⟩ := mem_compVertexFinset_iff.mp hv₁
  obtain ⟨x₂, hx₂, heq⟩ := mem_compVertexFinset_iff.mp hv₂
  have hx : x₁ = x₂ := Subtype.ext heq.symm
  subst hx
  rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hx₁ hx₂
  exact hne (hx₁.symm.trans hx₂)

private lemma not_adj_of_mem_compVertexFinset_ne {V : Type*} [Finite V] {G : SimpleGraph V}
    {S₀ : Set V} {c₁ c₂ : (G.induce S₀ᶜ).ConnectedComponent} (hne : c₁ ≠ c₂)
    {u v : V} (hu : u ∈ compVertexFinset G S₀ c₁) (hv : v ∈ compVertexFinset G S₀ c₂) :
    ¬ G.Adj u v := by
  intro hadj
  obtain ⟨x₁, hx₁, rfl⟩ := mem_compVertexFinset_iff.mp hu
  obtain ⟨x₂, hx₂, rfl⟩ := mem_compVertexFinset_iff.mp hv
  have hadj' : (G.induce S₀ᶜ).Adj x₁ x₂ := hadj
  rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hx₁ hx₂
  have hcomp : (G.induce S₀ᶜ).connectedComponentMk x₁ = (G.induce S₀ᶜ).connectedComponentMk x₂ :=
    SimpleGraph.ConnectedComponent.eq.mpr hadj'.reachable
  exact hne (hx₁.symm.trans (hcomp.trans hx₂))

/-- Robertson–Seymour balanced separation for finite graphs of bounded treewidth: every finite
simple graph `G` with `G.treewidth ≤ t` admits a vertex subset `S` of cardinality at most `t + 1`
and a partition `(A, B)` of `V \ S` with no edges of `G` between `A` and `B` such that both `#A`
and `#B` are at most `(2 / 3) * Fintype.card V`. -/
theorem exists_balanced_separation_of_treewidth_le
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) {t : ℕ}
    (htw : G.treewidth ≤ t) :
    ∃ S A B : Finset V,
      #S ≤ t + 1 ∧
      Disjoint S A ∧ Disjoint S B ∧ Disjoint A B ∧
      S ∪ A ∪ B = Finset.univ ∧
      (∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v) ∧
      3 * #A ≤ 2 * Fintype.card V ∧
      3 * #B ≤ 2 * Fintype.card V ∧
      (#A : ℝ) ≤ (2 / 3 : ℝ) * (Fintype.card V : ℝ) ∧
      (#B : ℝ) ≤ (2 / 3 : ℝ) * (Fintype.card V : ℝ) := by
  classical
  obtain ⟨S₀, hS₀⟩ :=
    PaperLib.SimpleGraph.Bramble.exists_isWeightedBalancedSeparator_le_treewidth_add_one G
      (μ := fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_le_one)
  rw [PaperLib.SimpleGraph.Bramble.isWeightedBalancedSeparator_iff] at hS₀
  rcases hS₀ with ⟨hS₀_ncard, hS₀_bal⟩
  let S : Finset V := (Set.toFinite S₀).toFinset
  have hS_card : #S ≤ t + 1 := by
    have heq : #S = S₀.ncard := by
      rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
    omega
  let _ : Finite (G.induce S₀ᶜ).ConnectedComponent :=
    Finite.of_surjective (G.induce S₀ᶜ).connectedComponentMk
      (fun c ↦ c.ind fun x ↦ ⟨x, rfl⟩)
  let _ : Fintype (G.induce S₀ᶜ).ConnectedComponent := Fintype.ofFinite _
  let comp := compVertexFinset G S₀
  have hcomp_biUnion : Finset.univ.biUnion comp = Finset.univ \ S := by
    ext v
    simp only [comp, Finset.mem_biUnion, Finset.mem_univ, true_and, mem_compVertexFinset_iff,
      Finset.mem_sdiff, S, Set.Finite.mem_toFinset]
    constructor
    · rintro ⟨_, x, _, rfl⟩
      exact x.2
    · intro hv
      refine ⟨(G.induce S₀ᶜ).connectedComponentMk ⟨v, hv⟩, ⟨v, hv⟩, ?_, rfl⟩
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff]
  have hpair_disj :
      (↑(Finset.univ : Finset (G.induce S₀ᶜ).ConnectedComponent) :
        Set (G.induce S₀ᶜ).ConnectedComponent).PairwiseDisjoint comp :=
    fun _ _ _ _ hne ↦ disjoint_compVertexFinset_of_ne hne
  have hsum_le : ∑ c : (G.induce S₀ᶜ).ConnectedComponent, #(comp c) ≤ Fintype.card V := by
    have hcard_eq : ∑ c : (G.induce S₀ᶜ).ConnectedComponent, #(comp c) = #(Finset.univ \ S) := by
      rw [← Finset.card_biUnion hpair_disj, hcomp_biUnion]
    rw [hcard_eq]
    exact Finset.card_le_univ _
  have hhalf : ∀ c ∈ (Finset.univ : Finset (G.induce S₀ᶜ).ConnectedComponent),
      2 * #(comp c) ≤ Fintype.card V := by
    intro c _
    have hle := hS₀_bal c
    rw [PaperLib.SimpleGraph.Bramble.vertexWeightSum_univ,
      PaperLib.SimpleGraph.Bramble.vertexWeightSum_def] at hle
    have h1 : ((Set.toFinite (Subtype.val '' c.supp)).toFinset.sum fun _ ↦ (1 : ℝ)) =
        (#(comp c) : ℝ) := by
      simp [comp, compVertexFinset]
    have h2 : (∑ _v : V, (1 : ℝ)) = (Fintype.card V : ℝ) := by simp
    rw [h1, h2] at hle
    have hle' : (2 : ℝ) * (#(comp c) : ℝ) ≤ (Fintype.card V : ℝ) := by linarith
    exact_mod_cast hle'
  obtain ⟨J, _, hJA, hJB⟩ := exists_balanced_subset_of_le_half Finset.univ (fun c ↦ #(comp c))
    hsum_le hhalf
  let A : Finset V := J.biUnion comp
  let B : Finset V := (Finset.univ \ J).biUnion comp
  have hA_card : #A = ∑ c ∈ J, #(comp c) :=
    Finset.card_biUnion (hpair_disj.subset (Finset.coe_subset.mpr (Finset.subset_univ J)))
  have hB_card : #B = ∑ c ∈ Finset.univ \ J, #(comp c) :=
    Finset.card_biUnion (hpair_disj.subset (Finset.coe_subset.mpr (Finset.subset_univ _)))
  have hAB_union : A ∪ B = Finset.univ \ S := by
    dsimp only [A, B]
    rw [← Finset.union_biUnion, Finset.union_sdiff_of_subset (Finset.subset_univ J), hcomp_biUnion]
  have hA_sub : A ⊆ Finset.univ \ S := hAB_union ▸ Finset.subset_union_left
  have hB_sub : B ⊆ Finset.univ \ S := hAB_union ▸ Finset.subset_union_right
  have hSA : Disjoint S A := Disjoint.mono_right hA_sub disjoint_sdiff_self_right
  have hSB : Disjoint S B := Disjoint.mono_right hB_sub disjoint_sdiff_self_right
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_biUnion_left]
    intro c₁ hc₁
    rw [Finset.disjoint_biUnion_right]
    intro c₂ hc₂
    exact disjoint_compVertexFinset_of_ne (by rintro rfl; exact (Finset.mem_sdiff.mp hc₂).2 hc₁)
  have hcov : S ∪ A ∪ B = Finset.univ := by
    rw [Finset.union_assoc, hAB_union, Finset.union_sdiff_of_subset (Finset.subset_univ S)]
  have hno_adj : ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v := by
    intro u hu v hv
    obtain ⟨c₁, hc₁, hu₁⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨c₂, hc₂, hv₂⟩ := Finset.mem_biUnion.mp hv
    exact not_adj_of_mem_compVertexFinset_ne
      (by rintro rfl; exact (Finset.mem_sdiff.mp hc₂).2 hc₁) hu₁ hv₂
  have h3A : 3 * #A ≤ 2 * Fintype.card V := hA_card ▸ hJA
  have h3B : 3 * #B ≤ 2 * Fintype.card V := hB_card ▸ hJB
  have h3A_real : (3 : ℝ) * (#A : ℝ) ≤ 2 * (Fintype.card V : ℝ) := by exact_mod_cast h3A
  have h3B_real : (3 : ℝ) * (#B : ℝ) ≤ 2 * (Fintype.card V : ℝ) := by exact_mod_cast h3B
  exact ⟨S, A, B, hS_card, hSA, hSB, hAB, hcov, hno_adj, h3A, h3B, by linarith, by linarith⟩

end BalancedSeparation

/-! ### Partial-coloring necklace splitting -/

section NecklaceSplitting

private lemma nat_add_one_div_two_eq_ceil_half (m : ℕ) :
    (m + 1) / 2 = ⌈(m : ℝ) / 2⌉₊ := by
  apply le_antisymm
  · have hle : (m : ℝ) / 2 ≤ (⌈(m : ℝ) / 2⌉₊ : ℝ) := Nat.le_ceil _
    have hle2 : (m : ℝ) ≤ 2 * (⌈(m : ℝ) / 2⌉₊ : ℝ) := by linarith
    have hnat : m ≤ 2 * ⌈(m : ℝ) / 2⌉₊ := by exact_mod_cast hle2
    omega
  · refine Nat.ceil_le.mpr ?_
    have hnat : m ≤ 2 * ((m + 1) / 2) := by omega
    have hreal : (m : ℝ) ≤ 2 * (((m + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith

private lemma card_filter_val_lt {m r : ℕ} (hr : r ≤ m) :
    #(Finset.univ.filter (fun j : Fin m ↦ j.1 < r)) = r := by
  have heq : Finset.univ.filter (fun j : Fin m ↦ j.1 < r) =
      Finset.univ.map (Fin.castLEEmb hr) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.castLEEmb_apply]
    exact ⟨fun hj ↦ ⟨⟨j.1, hj⟩, rfl⟩, fun ⟨i, hi⟩ ↦ hi ▸ i.2⟩
  rw [heq, Finset.card_map, Finset.card_fin]

private noncomputable def bipartitionReindexEquiv {m : ℕ} {P_A P_B : Finset (Fin m)}
    (hdisj : Disjoint P_A P_B) (hcov : P_A ∪ P_B = Finset.univ) :
    Fin m ≃ Fin m := by
  classical
  let r : ℕ := #P_A
  have hr : r ≤ m := by
    simpa [r] using Finset.card_le_univ P_A
  let L : Finset (Fin m) := Finset.univ.filter (fun j : Fin m ↦ j.1 < r)
  let U : Finset (Fin m) := Finset.univ.filter (fun j : Fin m ↦ r ≤ j.1)
  have hLU_disj : Disjoint L U := by
    rw [Finset.disjoint_filter]
    intro _ _ h1 h2; omega
  have hLU_cov : L ∪ U = Finset.univ := by
    ext j
    simp only [L, U, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    omega
  have hcardL : #L = #P_A := card_filter_val_lt hr
  have hcardU : #U = #P_B := by
    have h1 : #L + #U = m := by
      rw [← Finset.card_union_of_disjoint hLU_disj, hLU_cov, Finset.card_fin]
    have h2 : #P_A + #P_B = m := by
      rw [← Finset.card_union_of_disjoint hdisj, hcov, Finset.card_fin]
    omega
  let e₁ : {j : Fin m // j ∈ L} ≃ {j : Fin m // j ∈ P_A} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hcardL])
  let e₂ : {j : Fin m // j ∈ U} ≃ {j : Fin m // j ∈ P_B} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hcardU])
  have hmemB : ∀ {a : Fin m}, a ∉ P_A → a ∈ P_B := fun {a} hna ↦
    (Finset.mem_union.mp (hcov ▸ Finset.mem_univ a)).resolve_left hna
  refine
    { toFun := fun j ↦
        if hj : j.1 < r then
          (e₁ ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩).1
        else
          (e₂ ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, Nat.le_of_not_lt hj⟩⟩).1
      invFun := fun a ↦
        if ha : a ∈ P_A then
          (e₁.symm ⟨a, ha⟩).1
        else
          (e₂.symm ⟨a, hmemB ha⟩).1
      left_inv := fun j ↦ by
        by_cases hj : j.1 < r
        · simp only [hj, ↓reduceDIte]
          have hmemA : (e₁ ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩).1 ∈ P_A :=
            (e₁ _).2
          simp only [hmemA, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]
        · simp only [hj, ↓reduceDIte]
          have hmemB' : (e₂ ⟨j, Finset.mem_filter.mpr
              ⟨Finset.mem_univ j, Nat.le_of_not_lt hj⟩⟩).1 ∈ P_B := (e₂ _).2
          have hnotA : (e₂ ⟨j, Finset.mem_filter.mpr
              ⟨Finset.mem_univ j, Nat.le_of_not_lt hj⟩⟩).1 ∉ P_A :=
            Finset.disjoint_right.mp hdisj hmemB'
          simp only [hnotA, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]
      right_inv := fun a ↦ by
        by_cases ha : a ∈ P_A
        · simp only [ha, ↓reduceDIte]
          have hj : ((e₁.symm ⟨a, ha⟩).1).1 < r :=
            (Finset.mem_filter.mp (e₁.symm ⟨a, ha⟩).2).2
          simp only [hj, ↓reduceDIte, Subtype.coe_eta, Equiv.apply_symm_apply]
        · simp only [ha, ↓reduceDIte]
          have hj_ge : r ≤ ((e₂.symm ⟨a, hmemB ha⟩).1).1 :=
            (Finset.mem_filter.mp (e₂.symm ⟨a, hmemB ha⟩).2).2
          have hj : ¬ ((e₂.symm ⟨a, hmemB ha⟩).1).1 < r := not_lt_of_ge hj_ge
          simp only [hj, ↓reduceDIte, Subtype.coe_eta, Equiv.apply_symm_apply] }

private lemma bipartitionReindexEquiv_mem_left {m : ℕ} {P_A P_B : Finset (Fin m)}
    (hdisj : Disjoint P_A P_B) (hcov : P_A ∪ P_B = Finset.univ)
    {j : Fin m} (hj : j.1 < #P_A) :
    bipartitionReindexEquiv hdisj hcov j ∈ P_A := by
  dsimp only [bipartitionReindexEquiv]
  simp only [Equiv.coe_fn_mk, hj, ↓reduceDIte]
  exact Subtype.prop _

private lemma bipartitionReindexEquiv_mem_right {m : ℕ} {P_A P_B : Finset (Fin m)}
    (hdisj : Disjoint P_A P_B) (hcov : P_A ∪ P_B = Finset.univ)
    {j : Fin m} (hj : ¬ j.1 < #P_A) :
    bipartitionReindexEquiv hdisj hcov j ∈ P_B := by
  dsimp only [bipartitionReindexEquiv]
  simp only [Equiv.coe_fn_mk, hj, ↓reduceDIte]
  exact Subtype.prop _

private lemma map_bipartitionReindexEquiv_lt {m : ℕ} {P_A P_B : Finset (Fin m)}
    (hdisj : Disjoint P_A P_B) (hcov : P_A ∪ P_B = Finset.univ) :
    (Finset.univ.filter (fun j : Fin m ↦ j.1 < #P_A)).map
      (bipartitionReindexEquiv hdisj hcov).toEmbedding = P_A := by
  classical
  let σ := bipartitionReindexEquiv hdisj hcov
  ext a
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact bipartitionReindexEquiv_mem_left hdisj hcov hj
  · intro ha
    refine ⟨σ.symm a, ?_, σ.apply_symm_apply a⟩
    by_contra hge
    have haB : σ (σ.symm a) ∈ P_B := bipartitionReindexEquiv_mem_right hdisj hcov hge
    rw [σ.apply_symm_apply] at haB
    exact Finset.disjoint_left.mp hdisj ha haB

private lemma map_bipartitionReindexEquiv_ge {m : ℕ} {P_A P_B : Finset (Fin m)}
    (hdisj : Disjoint P_A P_B) (hcov : P_A ∪ P_B = Finset.univ) :
    (Finset.univ.filter (fun j : Fin m ↦ #P_A ≤ j.1)).map
      (bipartitionReindexEquiv hdisj hcov).toEmbedding = P_B := by
  classical
  let σ := bipartitionReindexEquiv hdisj hcov
  ext a
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact bipartitionReindexEquiv_mem_right hdisj hcov (not_lt_of_ge hj)
  · intro hb
    refine ⟨σ.symm a, ?_, σ.apply_symm_apply a⟩
    by_contra! hlt
    have haA : σ (σ.symm a) ∈ P_A := bipartitionReindexEquiv_mem_left hdisj hcov hlt
    rw [σ.apply_symm_apply] at haA
    exact Finset.disjoint_left.mp hdisj haA hb

private lemma pairwise_disjoint_partialColorFiber {V : Type*} {k : ℕ}
    (R : Finset V) (c : R → Fin k) :
    Pairwise (Disjoint on fun i : Fin k ↦
      (R.attach.filter (fun x ↦ c x = i)).map ⟨Subtype.val, Subtype.val_injective⟩) := by
  intro i₁ i₂ hne
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro v hv₁ hv₂
  obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_map.mp hv₁
  obtain ⟨x₂, hx₂, heq⟩ := Finset.mem_map.mp hv₂
  have hx : x₁ = x₂ := Subtype.ext heq.symm
  subst hx
  exact hne ((Finset.mem_filter.mp hx₁).2.symm.trans (Finset.mem_filter.mp hx₂).2)

/-- Goldberg–West discrete necklace-splitting theorem for a partial `k`-coloring on a finite linear
order `V`: for any `R : Finset V` and `c : R → Fin k`, `V` can be partitioned into `k + 1` pairwise
disjoint order-convex intervals `I : Fin (k + 1) → Finset V` such that, for some `r ≤ k + 1`,
the union `X` of the first `r` intervals and the union `Y` of the remaining intervals each contain
at most `⌈|c⁻¹(i)| / 2⌉ = (|c⁻¹(i)| + 1) / 2` vertices of every color `i : Fin k`. -/
theorem exists_interval_partition_necklace_splitting
    {V : Type*} [Fintype V] [LinearOrder V] {k : ℕ} (R : Finset V) (c : R → Fin k) :
    ∃ (I : Fin (k + 1) → Finset V) (r : ℕ),
      r ≤ k + 1 ∧
      (Finset.univ : Finset (Fin (k + 1))).SupIndep I ∧
      Finset.univ.biUnion I = Finset.univ ∧
      (∀ j : Fin (k + 1), Set.OrdConnected (I j : Set V)) ∧
      let X := (Finset.univ.filter (fun j : Fin (k + 1) ↦ j.1 < r)).biUnion I
      let Y := (Finset.univ.filter (fun j : Fin (k + 1) ↦ r ≤ j.1)).biUnion I
      ∀ i : Fin k,
        let C_i := (R.attach.filter (fun x ↦ c x = i)).map ⟨Subtype.val, Subtype.val_injective⟩
        max #(X ∩ C_i) #(Y ∩ C_i) ≤ (#C_i + 1) / 2 ∧
        max #(X ∩ C_i) #(Y ∩ C_i) ≤ ⌈(#C_i : ℝ) / 2⌉₊ := by
  let C : Fin k → Finset V := fun i ↦
    (R.attach.filter (fun x ↦ c x = i)).map ⟨Subtype.val, Subtype.val_injective⟩
  obtain ⟨J, P_A, P_B, hJ, hJ_ord, hdisj, hcov, hbounds⟩ :=
    exists_orderedIntervalPartition_necklace_splitting (pairwise_disjoint_partialColorFiber R c)
  let σ : Fin (k + 1) ≃ Fin (k + 1) := bipartitionReindexEquiv hdisj hcov
  let I : Fin (k + 1) → Finset V := fun j ↦ J (σ j)
  have hr : #P_A ≤ k + 1 := by
    simpa using Finset.card_le_univ P_A
  have hsup : (Finset.univ : Finset (Fin (k + 1))).SupIndep I := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro j₁ _ j₂ _ hne
    exact hJ.disjoint_of_ne (σ.injective.ne hne)
  have hbiU : Finset.univ.biUnion I = Finset.univ := by
    ext v
    simp only [I, Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    obtain ⟨a, ha⟩ := hJ.exists_mem v
    exact ⟨σ.symm a, by simpa using ha⟩
  have hX_eq : (Finset.univ.filter (fun j : Fin (k + 1) ↦ j.1 < #P_A)).biUnion I =
      P_A.biUnion J := by
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, I]
    constructor
    · rintro ⟨j, hj, hv⟩
      exact ⟨σ j, bipartitionReindexEquiv_mem_left hdisj hcov hj, hv⟩
    · rintro ⟨a, ha, hv⟩
      have hmem : a ∈ (Finset.univ.filter (fun j : Fin (k + 1) ↦ j.1 < #P_A)).map σ.toEmbedding :=
        by rwa [map_bipartitionReindexEquiv_lt hdisj hcov]
      rcases Finset.mem_map.mp hmem with ⟨j, hj, rfl⟩
      exact ⟨j, (Finset.mem_filter.mp hj).2, hv⟩
  have hY_eq : (Finset.univ.filter (fun j : Fin (k + 1) ↦ #P_A ≤ j.1)).biUnion I =
      P_B.biUnion J := by
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, I]
    constructor
    · rintro ⟨j, hj, hv⟩
      exact ⟨σ j, bipartitionReindexEquiv_mem_right hdisj hcov (not_lt_of_ge hj), hv⟩
    · rintro ⟨a, ha, hv⟩
      have hmem : a ∈ (Finset.univ.filter (fun j : Fin (k + 1) ↦ #P_A ≤ j.1)).map σ.toEmbedding :=
        by rwa [map_bipartitionReindexEquiv_ge hdisj hcov]
      rcases Finset.mem_map.mp hmem with ⟨j, hj, rfl⟩
      exact ⟨j, (Finset.mem_filter.mp hj).2, hv⟩
  refine ⟨I, #P_A, hr, hsup, hbiU, fun j ↦ hJ_ord (σ j), fun i ↦ ?_⟩
  dsimp only
  rw [hX_eq, hY_eq]
  have hi := hbounds i
  have hmax : max #((P_A.biUnion J) ∩ C i) #((P_B.biUnion J) ∩ C i) ≤ (#(C i) + 1) / 2 :=
    max_le hi.2.1 hi.2.2.2
  exact ⟨hmax, nat_add_one_div_two_eq_ceil_half #(C i) ▸ hmax⟩

/-- Goldberg–West discrete necklace-splitting theorem for a partial `k`-coloring of `Fin n`:
given `R : Finset (Fin n)` and `c : R → Fin k`, `Fin n` can be partitioned into `k + 1` pairwise
disjoint order-convex intervals `I : Fin (k + 1) → Finset (Fin n)` such that, for some
`r ≤ k + 1`, the union `X` of the first `r` intervals and the union `Y` of the remaining intervals
each contain at most `⌈|c⁻¹(i)| / 2⌉ = (|c⁻¹(i)| + 1) / 2` elements of every color `i : Fin k`. -/
theorem exists_interval_partition_necklace_splitting_fin
    {n k : ℕ} (R : Finset (Fin n)) (c : R → Fin k) :
    ∃ (I : Fin (k + 1) → Finset (Fin n)) (r : ℕ),
      r ≤ k + 1 ∧
      (Finset.univ : Finset (Fin (k + 1))).SupIndep I ∧
      Finset.univ.biUnion I = Finset.univ ∧
      (∀ j : Fin (k + 1), Set.OrdConnected (I j : Set (Fin n))) ∧
      let X := (Finset.univ.filter (fun j : Fin (k + 1) ↦ j.1 < r)).biUnion I
      let Y := (Finset.univ.filter (fun j : Fin (k + 1) ↦ r ≤ j.1)).biUnion I
      ∀ i : Fin k,
        let C_i := (R.attach.filter (fun x ↦ c x = i)).map ⟨Subtype.val, Subtype.val_injective⟩
        max #(X ∩ C_i) #(Y ∩ C_i) ≤ (#C_i + 1) / 2 ∧
        max #(X ∩ C_i) #(Y ∩ C_i) ≤ ⌈(#C_i : ℝ) / 2⌉₊ :=
  exists_interval_partition_necklace_splitting R c

end NecklaceSplitting

/-! ### Vertex ordering with bounded treewidth separators -/

section SeparatorOrdering

private lemma ceil_add_one_le_of_nonneg_of_add_one_le {x y : ℝ} (hx : 0 ≤ x) (hxy : x + 1 ≤ y) :
    ⌈x⌉₊ + 1 ≤ ⌈y⌉₊ := by
  have hlt : (⌈x⌉₊ : ℝ) < x + 1 := by
    by_contra! hge
    have hpos : 1 ≤ ⌈x⌉₊ := by
      have h1 : (1 : ℝ) ≤ (⌈x⌉₊ : ℝ) := by linarith
      exact_mod_cast h1
    have hle : x ≤ ((⌈x⌉₊ - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hpos, Nat.cast_one]
      linarith
    have hc := Nat.ceil_le.mpr hle
    omega
  have hlt_y : (⌈x⌉₊ : ℝ) < (⌈y⌉₊ : ℝ) := lt_of_lt_of_le hlt (hxy.trans (Nat.le_ceil y))
  have hlt_nat : ⌈x⌉₊ < ⌈y⌉₊ := Nat.cast_lt.mp hlt_y
  omega

private lemma ceil_logb_three_halves_succ_le {m n : ℕ} (hm : 1 ≤ m) (hmn : 3 * m ≤ 2 * n) :
    ⌈Real.logb (3 / 2) (m : ℝ)⌉₊ + 1 ≤ ⌈Real.logb (3 / 2) (n : ℝ)⌉₊ := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have h3m_le : (3 : ℝ) * (m : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hmn
  have hmul_le : (3 / 2 : ℝ) * (m : ℝ) ≤ (n : ℝ) := by linarith
  have hb : (1 : ℝ) < 3 / 2 := by norm_num
  have hx_nonneg : 0 ≤ Real.logb (3 / 2) (m : ℝ) :=
    Real.logb_nonneg hb hm_ge1
  have hlog_add : Real.logb (3 / 2) (m : ℝ) + 1 ≤ Real.logb (3 / 2) (n : ℝ) := by
    have h1 : Real.logb (3 / 2) ((3 / 2 : ℝ) * (m : ℝ)) =
        1 + Real.logb (3 / 2) (m : ℝ) := by
      rw [Real.logb_mul (by norm_num) (ne_of_gt hm_pos), Real.logb_self_eq_one hb]
    have h2 : Real.logb (3 / 2) ((3 / 2 : ℝ) * (m : ℝ)) ≤ Real.logb (3 / 2) (n : ℝ) :=
      Real.logb_le_logb_of_le hb (by positivity) hmul_le
    linarith
  exact ceil_add_one_le_of_nonneg_of_add_one_le hx_nonneg hlog_add

private lemma separator_sum_step_le {t : ℝ → ℝ}
    (ht_nonneg : ∀ ⦃x : ℝ⦄, 0 < x → 0 ≤ t x)
    (ht_mono : ∀ ⦃x y : ℝ⦄, 0 < x → x ≤ y → t x ≤ t y)
    {m n : ℕ} (hm : 1 ≤ m) (hmn : 3 * m ≤ 2 * n) :
    (t (n : ℝ) + 1) +
      ∑ k ∈ Finset.range (⌈Real.logb (3 / 2) (m : ℝ)⌉₊ + 1),
        (t ((2 / 3 : ℝ) ^ k * (m : ℝ)) + 1) ≤
      ∑ j ∈ Finset.range (⌈Real.logb (3 / 2) (n : ℝ)⌉₊ + 1),
        (t ((2 / 3 : ℝ) ^ j * (n : ℝ)) + 1) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 1 ≤ n := by omega
    exact_mod_cast this
  have hm_le : (m : ℝ) ≤ (2 / 3 : ℝ) * (n : ℝ) := by
    have h3 : (3 : ℝ) * (m : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hmn
    linarith
  let d : ℕ := ⌈Real.logb (3 / 2) (m : ℝ)⌉₊ + 1
  have hshift :
      ∑ k ∈ Finset.range d, (t ((2 / 3 : ℝ) ^ k * (m : ℝ)) + 1) ≤
        ∑ k ∈ Finset.range d, (t ((2 / 3 : ℝ) ^ (k + 1) * (n : ℝ)) + 1) := by
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hk_pos : 0 < (2 / 3 : ℝ) ^ k := by positivity
    have harg_le : (2 / 3 : ℝ) ^ k * (m : ℝ) ≤ (2 / 3 : ℝ) ^ (k + 1) * (n : ℝ) := by
      calc (2 / 3 : ℝ) ^ k * (m : ℝ)
        _ ≤ (2 / 3 : ℝ) ^ k * ((2 / 3 : ℝ) * (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hm_le (le_of_lt hk_pos)
        _ = (2 / 3 : ℝ) ^ (k + 1) * (n : ℝ) := by ring
    linarith [ht_mono (mul_pos hk_pos hm_pos) harg_le]
  have hcombine :
      (t (n : ℝ) + 1) + ∑ k ∈ Finset.range d, (t ((2 / 3 : ℝ) ^ (k + 1) * (n : ℝ)) + 1) =
        ∑ j ∈ Finset.range (d + 1), (t ((2 / 3 : ℝ) ^ j * (n : ℝ)) + 1) := by
    rw [Finset.sum_range_succ' (fun j ↦ t ((2 / 3 : ℝ) ^ j * (n : ℝ)) + 1) d]
    simp [add_comm]
  have hd_le : d + 1 ≤ ⌈Real.logb (3 / 2) (n : ℝ)⌉₊ + 1 :=
    Nat.add_le_add_right (ceil_logb_three_halves_succ_le hm hmn) 1
  have hsub_sum :
      ∑ j ∈ Finset.range (d + 1), (t ((2 / 3 : ℝ) ^ j * (n : ℝ)) + 1) ≤
        ∑ j ∈ Finset.range (⌈Real.logb (3 / 2) (n : ℝ)⌉₊ + 1),
          (t ((2 / 3 : ℝ) ^ j * (n : ℝ)) + 1) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hd_le) fun j _ _ ↦ ?_
    have hj_pos : 0 < (2 / 3 : ℝ) ^ j * (n : ℝ) := by positivity
    linarith [ht_nonneg hj_pos]
  linarith

private def induceUnivIso {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G ≃g G.induce ((Finset.univ : Finset V) : Set V) where
  toFun v := ⟨v, Finset.mem_coe.mpr (Finset.mem_univ v)⟩
  invFun x := x.1
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

private def induceSubsetIso {V : Type*} (G : SimpleGraph V) (X : Finset V) (U' : Finset X) :
    (G.induce (X : Set V)).induce (U' : Set X) ≃g
      G.induce ((U'.map ⟨Subtype.val, Subtype.val_injective⟩ : Finset V) : Set V) where
  toFun z := ⟨z.1.1, Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨z.1, Finset.mem_coe.mp z.2, rfl⟩)⟩
  invFun w :=
    have hw : ∃ x ∈ U', x.1 = w.1 := Finset.mem_map.mp (Finset.mem_coe.mp w.2)
    have hwX : w.1 ∈ X := by
      obtain ⟨x, _, hx⟩ := hw
      exact hx ▸ x.2
    have hwU' : (⟨w.1, hwX⟩ : X) ∈ U' := by
      obtain ⟨x, hxU, hx⟩ := hw
      have hxeq : x = ⟨w.1, hwX⟩ := Subtype.ext hx
      exact hxeq ▸ hxU
    ⟨⟨w.1, hwX⟩, Finset.mem_coe.mpr hwU'⟩
  left_inv z := by ext; rfl
  right_inv w := by ext; rfl
  map_rel_iff' := Iff.rfl

private noncomputable def threeBlockEquiv {V : Type*} [Fintype V] [DecidableEq V]
    {S₀ A B : Finset V} (hSA : Disjoint S₀ A) (hSB : Disjoint S₀ B) (hAB : Disjoint A B)
    (hcov : S₀ ∪ A ∪ B = Finset.univ)
    (v_A : Fin #A ≃ A) (v_S : Fin #S₀ ≃ S₀) (v_B : Fin #B ≃ B) :
    Fin (Fintype.card V) ≃ V := by
  have hsum : #A + #S₀ + #B = Fintype.card V := by
    have hd1 : Disjoint (S₀ ∪ A) B := Finset.disjoint_union_left.mpr ⟨hSB, hAB⟩
    have hc : #(S₀ ∪ A ∪ B) = Fintype.card V := by rw [hcov, Finset.card_univ]
    rw [Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hSA] at hc
    omega
  have hmemB : ∀ {u : V}, u ∉ A → u ∉ S₀ → u ∈ B := fun {u} hnA hnS ↦ by
    have hu : u ∈ S₀ ∪ A ∪ B := hcov ▸ Finset.mem_univ u
    rcases Finset.mem_union.mp hu with hSA' | hB
    · rcases Finset.mem_union.mp hSA' with hS | hA
      · exact False.elim (hnS hS)
      · exact False.elim (hnA hA)
    · exact hB
  refine
    { toFun := fun k ↦
        if hkA : k.1 < #A then
          (v_A ⟨k.1, hkA⟩).1
        else if hkS : k.1 < #A + #S₀ then
          (v_S ⟨k.1 - #A, by omega⟩).1
        else
          (v_B ⟨k.1 - (#A + #S₀), by omega⟩).1
      invFun := fun u ↦
        if huA : u ∈ A then
          ⟨(v_A.symm ⟨u, huA⟩).1, by have := (v_A.symm ⟨u, huA⟩).2; omega⟩
        else if huS : u ∈ S₀ then
          ⟨#A + (v_S.symm ⟨u, huS⟩).1, by have := (v_S.symm ⟨u, huS⟩).2; omega⟩
        else
          ⟨#A + #S₀ + (v_B.symm ⟨u, hmemB huA huS⟩).1,
            by have := (v_B.symm ⟨u, hmemB huA huS⟩).2; omega⟩
      left_inv := fun k ↦ by
        by_cases hkA : k.1 < #A
        · simp only [hkA, ↓reduceDIte]
          have hmA : (v_A ⟨k.1, hkA⟩).1 ∈ A := (v_A _).2
          simp only [hmA, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]
        · by_cases hkS : k.1 < #A + #S₀
          · simp only [hkA, hkS, ↓reduceDIte]
            have hmS : (v_S ⟨k.1 - #A, by omega⟩).1 ∈ S₀ := (v_S _).2
            have hnA : (v_S ⟨k.1 - #A, by omega⟩).1 ∉ A := Finset.disjoint_left.mp hSA hmS
            simp only [hnA, hmS, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]
            ext; dsimp; omega
          · simp only [hkA, hkS, ↓reduceDIte]
            have hmB : (v_B ⟨k.1 - (#A + #S₀), by omega⟩).1 ∈ B := (v_B _).2
            have hnA : (v_B ⟨k.1 - (#A + #S₀), by omega⟩).1 ∉ A :=
              Finset.disjoint_right.mp hAB hmB
            have hnS : (v_B ⟨k.1 - (#A + #S₀), by omega⟩).1 ∉ S₀ :=
              Finset.disjoint_right.mp hSB hmB
            simp only [hnA, hnS, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]
            ext; dsimp; omega
      right_inv := fun u ↦ by
        by_cases huA : u ∈ A
        · simp only [huA, ↓reduceDIte]
          have hlt : (v_A.symm ⟨u, huA⟩).1 < #A := (v_A.symm ⟨u, huA⟩).2
          simp only [hlt, ↓reduceDIte, Fin.eta, Equiv.apply_symm_apply]
        · by_cases huS : u ∈ S₀
          · simp only [huA, huS, ↓reduceDIte]
            have hltS : #A + (v_S.symm ⟨u, huS⟩).1 < #A + #S₀ := by
              have := (v_S.symm ⟨u, huS⟩).2; omega
            have hnltA : ¬ #A + (v_S.symm ⟨u, huS⟩).1 < #A := by omega
            simp only [hnltA, hltS, ↓reduceDIte]
            have heq : (⟨#A + (v_S.symm ⟨u, huS⟩).1 - #A, by omega⟩ : Fin #S₀) =
                v_S.symm ⟨u, huS⟩ := by ext; dsimp; omega
            rw [heq, Equiv.apply_symm_apply]
          · simp only [huA, huS, ↓reduceDIte]
            have hnltA : ¬ #A + #S₀ + (v_B.symm ⟨u, hmemB huA huS⟩).1 < #A := by omega
            have hnltS : ¬ #A + #S₀ + (v_B.symm ⟨u, hmemB huA huS⟩).1 < #A + #S₀ := by omega
            simp only [hnltA, hnltS, ↓reduceDIte]
            have heq :
                (⟨#A + #S₀ + (v_B.symm ⟨u, hmemB huA huS⟩).1 - (#A + #S₀), by omega⟩ : Fin #B) =
                  v_B.symm ⟨u, hmemB huA huS⟩ := by ext; dsimp; omega
            rw [heq, Equiv.apply_symm_apply] }

private lemma separator_ordering_aux {t : ℝ → ℝ}
    (ht_nonneg : ∀ ⦃x : ℝ⦄, 0 < x → 0 ≤ t x)
    (ht_mono : ∀ ⦃x y : ℝ⦄, 0 < x → x ≤ y → t x ≤ t y) :
    ∀ (n : ℕ) {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V),
      Fintype.card V = n →
      (∀ U : Finset V, 1 ≤ #U → ((G.induce (U : Set V)).treewidth : ℝ) ≤ t (#U : ℝ)) →
      ∃ (v : Fin (Fintype.card V) ≃ V) (S : V → Finset V),
        (∀ i : Fin (Fintype.card V), v i ∈ S (v i)) ∧
        (∀ i : Fin (Fintype.card V),
          (#(S (v i)) : ℝ) ≤
            ∑ j ∈ Finset.range (⌈Real.logb (3 / 2) (Fintype.card V : ℝ)⌉₊ + 1),
              (t ((2 / 3 : ℝ) ^ j * (Fintype.card V : ℝ)) + 1)) ∧
        (∀ i a b : Fin (Fintype.card V),
          a < i → i < b → v a ∉ S (v i) → v b ∉ S (v i) → ¬ G.Adj (v a) (v b)) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro V _ _ G hcard htw
    classical
    by_cases hn1 : n ≤ 1
    · have hn_eq : Fintype.card V = 1 := by
        have hpos : 0 < Fintype.card V := Fintype.card_pos
        omega
      let v : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
      refine ⟨v, fun u ↦ {u}, fun i ↦ Finset.mem_singleton_self _, fun i ↦ ?_,
        fun i a b hai hib _ _ ↦ by omega⟩
      rw [Finset.card_singleton, Nat.cast_one, hn_eq, Nat.cast_one]
      have h0mem : 0 ∈ Finset.range (⌈Real.logb (3 / 2) (1 : ℝ)⌉₊ + 1) := by simp
      have hnonneg : ∀ j ∈ Finset.range (⌈Real.logb (3 / 2) (1 : ℝ)⌉₊ + 1),
          0 ≤ t ((2 / 3 : ℝ) ^ j * (1 : ℝ)) + 1 := fun j _ ↦ by
        have hj_pos : 0 < (2 / 3 : ℝ) ^ j * (1 : ℝ) := by positivity
        linarith [ht_nonneg hj_pos]
      have hterm0 : (1 : ℝ) ≤ t ((2 / 3 : ℝ) ^ (0 : ℕ) * (1 : ℝ)) + 1 := by
        simpa using ht_nonneg zero_lt_one
      exact hterm0.trans (Finset.single_le_sum hnonneg h0mem)
    · have hn2 : 2 ≤ n := by omega
      have htw_G : (G.treewidth : ℝ) ≤ t (n : ℝ) := by
        have hiso : G.treewidth = (G.induce ((Finset.univ : Finset V) : Set V)).treewidth :=
          (induceUnivIso G).treewidth_eq
        have hcardU : #(Finset.univ : Finset V) = n := by simpa using hcard
        simpa [hiso, hcardU] using htw Finset.univ (by omega)
      obtain ⟨S₀, A, B, hS₀_card, hSA, hSB, hAB, hcov, hno_adj, h3A, h3B, -, -⟩ :=
        exists_balanced_separation_of_treewidth_le G (le_rfl : G.treewidth ≤ G.treewidth)
      rw [hcard] at h3A h3B
      have hS₀_real : (#S₀ : ℝ) ≤ t (n : ℝ) + 1 := by
        have hc : (#S₀ : ℝ) ≤ (G.treewidth : ℝ) + 1 := by exact_mod_cast hS₀_card
        linarith
      -- Apply strong IH to any vertex part `X` with `3 * #X ≤ 2 * n`.
      have hpart : ∀ (X : Finset V), 3 * #X ≤ 2 * n →
          ∃ (v_X : Fin #X ≃ X) (S_X : X → Finset V),
            (∀ x : X, x.1 ∈ S_X x) ∧
            (∀ x : X, (#(S_X x) + #S₀ : ℝ) ≤
              ∑ j ∈ Finset.range (⌈Real.logb (3 / 2) (n : ℝ)⌉₊ + 1),
                (t ((2 / 3 : ℝ) ^ j * (n : ℝ)) + 1)) ∧
            (∀ i a b : Fin #X, a < i → i < b →
              (v_X a).1 ∉ S_X (v_X i) → (v_X b).1 ∉ S_X (v_X i) →
              ¬ G.Adj (v_X a).1 (v_X b).1) := by
        intro X h3X
        by_cases hX0 : #X = 0
        · have hempty : X = ∅ := Finset.card_eq_zero.mp hX0
          let v_X : Fin #X ≃ X :=
            (Fintype.equivFinOfCardEq (Fintype.card_coe X)).symm
          refine ⟨v_X, fun _ ↦ ∅, fun x ↦ False.elim (Finset.notMem_empty x.1 (hempty ▸ x.2)),
            fun x ↦ False.elim (Finset.notMem_empty x.1 (hempty ▸ x.2)),
            fun i _ _ _ _ _ _ ↦ False.elim (by omega)⟩
        · have hX1 : 1 ≤ #X := Nat.pos_of_ne_zero hX0
          have hX_lt : #X < n := by omega
          have hX_ne : Nonempty X := (Finset.card_pos.mp hX1).coe_sort
          have htw_X : ∀ U' : Finset X, 1 ≤ #U' →
              (((G.induce (X : Set V)).induce (U' : Set X)).treewidth : ℝ) ≤ t (#U' : ℝ) := by
            intro U' hU'
            let U : Finset V := U'.map ⟨Subtype.val, Subtype.val_injective⟩
            have hiso := (induceSubsetIso G X U').treewidth_eq
            have hcardU : #U = #U' := Finset.card_map _
            rw [hiso, ← hcardU]
            exact htw U (hcardU ▸ hU')
          obtain ⟨v_X', S_X', hmem_X', hcard_X', hsep_X'⟩ :=
            ih #X hX_lt (G.induce (X : Set V)) (Fintype.card_coe X) htw_X
          let e_card : Fin #X ≃ Fin (Fintype.card X) := finCongr (Fintype.card_coe X).symm
          let v_X : Fin #X ≃ X := e_card.trans v_X'
          let S_X : X → Finset V := fun x ↦ (S_X' x).map ⟨Subtype.val, Subtype.val_injective⟩
          refine ⟨v_X, S_X, ?_, ?_, ?_⟩
          · intro x
            obtain ⟨i', hi'⟩ := v_X'.surjective x
            have hm := hmem_X' i'
            rw [hi'] at hm
            exact Finset.mem_map.mpr ⟨x, hm, rfl⟩
          · intro x
            obtain ⟨i', hi'⟩ := v_X'.surjective x
            have hc := hcard_X' i'
            have hcardX : Fintype.card (X : Set V) = #X := Fintype.card_coe X
            rw [hi', hcardX] at hc
            have hmap_card : #(S_X x) = #(S_X' x) := Finset.card_map _
            have hstep := separator_sum_step_le ht_nonneg ht_mono hX1 h3X
            rw [hmap_card]
            linarith
          · intro i a b hai hib hna hnb hadj
            have hai' : e_card a < e_card i := hai
            have hib' : e_card i < e_card b := hib
            have hna' : v_X' (e_card a) ∉ S_X' (v_X' (e_card i)) := fun hm ↦
              hna (Finset.mem_map.mpr ⟨v_X' (e_card a), hm, rfl⟩)
            have hnb' : v_X' (e_card b) ∉ S_X' (v_X' (e_card i)) := fun hm ↦
              hnb (Finset.mem_map.mpr ⟨v_X' (e_card b), hm, rfl⟩)
            exact hsep_X' (e_card i) (e_card a) (e_card b) hai' hib' hna' hnb' hadj
      obtain ⟨v_A, S_A, hmem_A, hcard_A, hsep_A⟩ := hpart A h3A
      obtain ⟨v_B, S_B, hmem_B, hcard_B, hsep_B⟩ := hpart B h3B
      let v_S : Fin #S₀ ≃ S₀ := (Fintype.equivFinOfCardEq (Fintype.card_coe S₀)).symm
      let v : Fin (Fintype.card V) ≃ V := threeBlockEquiv hSA hSB hAB hcov v_A v_S v_B
      let S : V → Finset V := fun u ↦
        if huA : u ∈ A then
          S_A ⟨u, huA⟩ ∪ S₀
        else if _ : u ∈ S₀ then
          S₀
        else if huB : u ∈ B then
          S_B ⟨u, huB⟩ ∪ S₀
        else
          S₀
      have hS₀_sub : ∀ u : V, S₀ ⊆ S u := fun u ↦ by
        dsimp only [S]
        split_ifs <;> simp
      have hv_A : ∀ {k : Fin (Fintype.card V)} (hk : k.1 < #A),
          v k = (v_A ⟨k.1, hk⟩).1 := fun {k} hk ↦ by
        simp [v, threeBlockEquiv, hk]
      have hv_S : ∀ {k : Fin (Fintype.card V)} (hk1 : ¬ k.1 < #A) (hk2 : k.1 < #A + #S₀),
          v k = (v_S ⟨k.1 - #A, by omega⟩).1 := fun {k} hk1 hk2 ↦ by
        simp [v, threeBlockEquiv, hk1, hk2]
      have hsum_card : #A + #S₀ + #B = Fintype.card V := by
        have hd1 : Disjoint (S₀ ∪ A) B := Finset.disjoint_union_left.mpr ⟨hSB, hAB⟩
        have hc : #(S₀ ∪ A ∪ B) = Fintype.card V := by rw [hcov, Finset.card_univ]
        rw [Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hSA] at hc
        omega
      have hv_B : ∀ {k : Fin (Fintype.card V)} (hk1 : ¬ k.1 < #A) (hk2 : ¬ k.1 < #A + #S₀),
          v k = (v_B ⟨k.1 - (#A + #S₀), by omega⟩).1 := fun {k} hk1 hk2 ↦ by
        simp [v, threeBlockEquiv, hk1, hk2]
      refine ⟨v, S, ?_, ?_, ?_⟩
      · intro i
        by_cases hiA : i.1 < #A
        · rw [hv_A hiA]
          have hmA : (v_A ⟨i.1, hiA⟩).1 ∈ A := (v_A _).2
          dsimp only [S]
          simp only [hmA, ↓reduceDIte, Subtype.coe_eta]
          exact Finset.mem_union_left _ (hmem_A _)
        · by_cases hiS : i.1 < #A + #S₀
          · rw [hv_S hiA hiS]
            have hmS : (v_S ⟨i.1 - #A, by omega⟩).1 ∈ S₀ := (v_S _).2
            exact hS₀_sub _ hmS
          · rw [hv_B hiA hiS]
            have hmB : (v_B ⟨i.1 - (#A + #S₀), by omega⟩).1 ∈ B := (v_B _).2
            have hnA : (v_B ⟨i.1 - (#A + #S₀), by omega⟩).1 ∉ A :=
              Finset.disjoint_right.mp hAB hmB
            have hnS : (v_B ⟨i.1 - (#A + #S₀), by omega⟩).1 ∉ S₀ :=
              Finset.disjoint_right.mp hSB hmB
            dsimp only [S]
            simp only [hnA, hnS, hmB, ↓reduceDIte, Subtype.coe_eta]
            exact Finset.mem_union_left _ (hmem_B _)
      · intro i
        let u : V := v i
        suffices (#(S u) : ℝ) ≤
            ∑ j ∈ Finset.range (⌈Real.logb (3 / 2) (n : ℝ)⌉₊ + 1),
              (t ((2 / 3 : ℝ) ^ j * (n : ℝ)) + 1) by
          simpa only [u, hcard]
        dsimp only [S]
        split_ifs with huA huS huB
        · have hle : (#(S_A ⟨u, huA⟩ ∪ S₀) : ℝ) ≤ (#(S_A ⟨u, huA⟩) + #S₀ : ℝ) := by
            exact_mod_cast Finset.card_union_le _ _
          exact hle.trans (hcard_A ⟨u, huA⟩)
        · have h0mem : 0 ∈ Finset.range (⌈Real.logb (3 / 2) (n : ℝ)⌉₊ + 1) := by simp
          have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
          have hnonneg : ∀ j ∈ Finset.range (⌈Real.logb (3 / 2) (n : ℝ)⌉₊ + 1),
              0 ≤ t ((2 / 3 : ℝ) ^ j * (n : ℝ)) + 1 := fun j _ ↦ by
            have hj_pos : 0 < (2 / 3 : ℝ) ^ j * (n : ℝ) := by positivity
            linarith [ht_nonneg hj_pos]
          have hterm0 : (#S₀ : ℝ) ≤ t ((2 / 3 : ℝ) ^ (0 : ℕ) * (n : ℝ)) + 1 := by
            simpa using hS₀_real
          exact hterm0.trans (Finset.single_le_sum hnonneg h0mem)
        · have hle : (#(S_B ⟨u, huB⟩ ∪ S₀) : ℝ) ≤ (#(S_B ⟨u, huB⟩) + #S₀ : ℝ) := by
            exact_mod_cast Finset.card_union_le _ _
          exact hle.trans (hcard_B ⟨u, huB⟩)
        · exfalso
          have hu_univ : u ∈ S₀ ∪ A ∪ B := hcov ▸ Finset.mem_univ u
          rcases Finset.mem_union.mp hu_univ with h1 | h2
          · rcases Finset.mem_union.mp h1 with hS' | hA'
            · exact huS hS'
            · exact huA hA'
          · exact huB h2
      · intro i a b hai hib hna hnb hadj
        have hna_S₀ : v a ∉ S₀ := fun hm ↦ hna (hS₀_sub (v i) hm)
        have hnb_S₀ : v b ∉ S₀ := fun hm ↦ hnb (hS₀_sub (v i) hm)
        have ha_not_mid : ¬ (#A ≤ a.1 ∧ a.1 < #A + #S₀) := by
          rintro ⟨h1, h2⟩
          apply hna_S₀
          rw [hv_S (not_lt_of_ge h1) h2]
          exact (v_S _).2
        have hb_not_mid : ¬ (#A ≤ b.1 ∧ b.1 < #A + #S₀) := by
          rintro ⟨h1, h2⟩
          apply hnb_S₀
          rw [hv_S (not_lt_of_ge h1) h2]
          exact (v_S _).2
        by_cases haA : a.1 < #A
        · by_cases hbA : b.1 < #A
          · have hiA : i.1 < #A := Nat.lt_trans hib hbA
            have hviA : v i ∈ A := by rw [hv_A hiA]; exact (v_A _).2
            have hSi : S (v i) = S_A (v_A ⟨i.1, hiA⟩) ∪ S₀ := by
              dsimp only [S]
              simp only [hviA, ↓reduceDIte]
              have hsub_eq : (⟨v i, hviA⟩ : A) = v_A ⟨i.1, hiA⟩ := Subtype.ext (hv_A hiA)
              rw [hsub_eq]
            rw [hSi] at hna hnb
            rw [hv_A haA] at hadj hna
            rw [hv_A hbA] at hadj hnb
            exact hsep_A ⟨i.1, hiA⟩ ⟨a.1, haA⟩ ⟨b.1, hbA⟩ hai hib
              (fun hm ↦ hna (Finset.mem_union_left _ hm))
              (fun hm ↦ hnb (Finset.mem_union_left _ hm)) hadj
          · have hbB : ¬ b.1 < #A + #S₀ := fun hlt ↦ hb_not_mid ⟨Nat.le_of_not_lt hbA, hlt⟩
            have hva_mem : v a ∈ A := by rw [hv_A haA]; exact (v_A _).2
            have hvb_mem : v b ∈ B := by rw [hv_B hbA hbB]; exact (v_B _).2
            exact hno_adj (v a) hva_mem (v b) hvb_mem hadj
        · have haB : ¬ a.1 < #A + #S₀ := fun hlt ↦ ha_not_mid ⟨Nat.le_of_not_lt haA, hlt⟩
          have hiA : ¬ i.1 < #A := by omega
          have hiB : ¬ i.1 < #A + #S₀ := by omega
          have hbA : ¬ b.1 < #A := by omega
          have hbB : ¬ b.1 < #A + #S₀ := by omega
          have hviB : v i ∈ B := by rw [hv_B hiA hiB]; exact (v_B _).2
          have hvi_nA : v i ∉ A := Finset.disjoint_right.mp hAB hviB
          have hvi_nS : v i ∉ S₀ := Finset.disjoint_right.mp hSB hviB
          have hSi : S (v i) = S_B (v_B ⟨i.1 - (#A + #S₀), by omega⟩) ∪ S₀ := by
            dsimp only [S]
            simp only [hvi_nA, hvi_nS, hviB, ↓reduceDIte]
            have hsub_eq : (⟨v i, hviB⟩ : B) = v_B ⟨i.1 - (#A + #S₀), by omega⟩ :=
              Subtype.ext (hv_B hiA hiB)
            rw [hsub_eq]
          rw [hSi] at hna hnb
          rw [hv_B haA haB] at hadj hna
          rw [hv_B hbA hbB] at hadj hnb
          exact hsep_B ⟨i.1 - (#A + #S₀), by omega⟩ ⟨a.1 - (#A + #S₀), by omega⟩
            ⟨b.1 - (#A + #S₀), by omega⟩
            (by simp [Fin.lt_def]; omega)
            (by simp [Fin.lt_def]; omega)
            (fun hm ↦ hna (Finset.mem_union_left _ hm))
            (fun hm ↦ hnb (Finset.mem_union_left _ hm)) hadj

/-- Vertex separator ordering under an induced-subgraph treewidth bound: if `t : ℝ → ℝ` is
nonnegative and monotone on `(0, ∞)` and every nonempty induced subgraph `G[U]` has treewidth at
most `t(#U)`, then `V` admits an ordering `v : Fin (Fintype.card V) ≃ V` and vertex sets
`S(v_i) ∋ v_i` of size bounded by `∑_{j = 0}^{⌈log_{3/2}(|V|)⌉} (t((2/3)^j |V|) + 1)` such that
`S(v_i)` separates all predecessors `{v_a | a < i}` from all successors `{v_b | i < b}` in `G`. -/
theorem exists_separator_ordering_of_induce
    {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) {t : ℝ → ℝ}
    (ht_nonneg : ∀ ⦃x : ℝ⦄, 0 < x → 0 ≤ t x)
    (ht_mono : ∀ ⦃x y : ℝ⦄, 0 < x → x ≤ y → t x ≤ t y)
    (htw : ∀ U : Finset V, 1 ≤ #U → ((G.induce (U : Set V)).treewidth : ℝ) ≤ t (#U : ℝ)) :
    ∃ (v : Fin (Fintype.card V) ≃ V) (S : V → Finset V),
      (∀ i : Fin (Fintype.card V), v i ∈ S (v i)) ∧
      (∀ i : Fin (Fintype.card V),
        (#(S (v i)) : ℝ) ≤
          ∑ j ∈ Finset.range (⌈Real.logb (3 / 2) (Fintype.card V : ℝ)⌉₊ + 1),
            (t ((2 / 3 : ℝ) ^ j * (Fintype.card V : ℝ)) + 1)) ∧
      (∀ i a b : Fin (Fintype.card V),
        a < i → i < b → v a ∉ S (v i) → v b ∉ S (v i) → ¬ G.Adj (v a) (v b)) :=
  separator_ordering_aux ht_nonneg ht_mono (Fintype.card V) G rfl htw

/-- Vertex separator ordering under a hereditary subgraph treewidth bound: if `t : ℝ → ℝ` is
nonnegative and monotone on `(0, ∞)` and every subgraph `H` of `G` on `1 ≤ #U` vertices has
treewidth at most `t(#U)`, then `V` admits an ordering `v : Fin (Fintype.card V) ≃ V` and vertex
sets `S(v_i) ∋ v_i` of size at most `∑_{j = 0}^{⌈log_{3/2}(|V|)⌉} (t((2/3)^j |V|) + 1)` such that
`S(v_i)` separates `{v_a | a < i}` from `{v_b | i < b}` in `G`. -/
theorem exists_separator_ordering
    {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) {t : ℝ → ℝ}
    (ht_nonneg : ∀ ⦃x : ℝ⦄, 0 < x → 0 ≤ t x)
    (ht_mono : ∀ ⦃x y : ℝ⦄, 0 < x → x ≤ y → t x ≤ t y)
    (htw : ∀ (U : Finset V) (H : SimpleGraph U),
      (∀ a b : U, H.Adj a b → G.Adj a.1 b.1) → 1 ≤ #U → (H.treewidth : ℝ) ≤ t (#U : ℝ)) :
    ∃ (v : Fin (Fintype.card V) ≃ V) (S : V → Finset V),
      (∀ i : Fin (Fintype.card V), v i ∈ S (v i)) ∧
      (∀ i : Fin (Fintype.card V),
        (#(S (v i)) : ℝ) ≤
          ∑ j ∈ Finset.range (⌈Real.logb (3 / 2) (Fintype.card V : ℝ)⌉₊ + 1),
            (t ((2 / 3 : ℝ) ^ j * (Fintype.card V : ℝ)) + 1)) ∧
      (∀ i a b : Fin (Fintype.card V),
        a < i → i < b → v a ∉ S (v i) → v b ∉ S (v i) → ¬ G.Adj (v a) (v b)) :=
  exists_separator_ordering_of_induce G ht_nonneg ht_mono fun U hU ↦
    htw U (G.induce (U : Set V)) (fun _ _ hadj ↦ hadj) hU

end SeparatorOrdering

/-! ### Balanced multi-color vertex separation -/

section ColoredSeparation

private lemma exists_extra_trim_set {V : Type*} [DecidableEq V] {k : ℕ}
    {A₀ B₀ : Finset V} (hAB₀ : Disjoint A₀ B₀) (C : Fin k → Finset V)
    (hceil : ∀ i : Fin k,
      #(A₀ ∩ C i) ≤ (#(C i) + 1) / 2 ∧ #(B₀ ∩ C i) ≤ (#(C i) + 1) / 2) :
    ∃ E : Finset V,
      #E ≤ k ∧
      ∀ i : Fin k, 2 * #((A₀ \ E) ∩ C i) ≤ #(C i) ∧ 2 * #((B₀ \ E) ∩ C i) ≤ #(C i) := by
  classical
  have hsingle : ∀ i : Fin k,
      ∃ X_i : Finset V, #X_i ≤ 1 ∧
        2 * #((A₀ \ X_i) ∩ C i) ≤ #(C i) ∧ 2 * #((B₀ \ X_i) ∩ C i) ≤ #(C i) := by
    intro i
    have hdisj_i : Disjoint (A₀ ∩ C i) (B₀ ∩ C i) :=
      hAB₀.mono Finset.inter_subset_left Finset.inter_subset_left
    have hsum_i : #(A₀ ∩ C i) + #(B₀ ∩ C i) ≤ #(C i) := by
      rw [← Finset.card_union_of_disjoint hdisj_i]
      exact Finset.card_le_card (Finset.union_subset Finset.inter_subset_right
        Finset.inter_subset_right)
    obtain ⟨ha_le, hb_le⟩ := hceil i
    by_cases ha_gt : #(C i) < 2 * #(A₀ ∩ C i)
    · have hne : (A₀ ∩ C i).Nonempty := Finset.card_pos.mp (by omega)
      refine ⟨{hne.choose}, by simp, ?_, ?_⟩
      · have heq : (A₀ \ {hne.choose}) ∩ C i = (A₀ ∩ C i).erase hne.choose := by
          ext x; simp [and_left_comm, and_assoc]
        rw [heq, Finset.card_erase_of_mem hne.choose_spec]
        omega
      · have hsub : (B₀ \ {hne.choose}) ∩ C i ⊆ B₀ ∩ C i :=
          Finset.inter_subset_inter_right Finset.sdiff_subset
        have hle := Finset.card_le_card hsub
        omega
    · by_cases hb_gt : #(C i) < 2 * #(B₀ ∩ C i)
      · have hne : (B₀ ∩ C i).Nonempty := Finset.card_pos.mp (by omega)
        refine ⟨{hne.choose}, by simp, ?_, ?_⟩
        · have hsub : (A₀ \ {hne.choose}) ∩ C i ⊆ A₀ ∩ C i :=
            Finset.inter_subset_inter_right Finset.sdiff_subset
          have hle := Finset.card_le_card hsub
          omega
        · have heq : (B₀ \ {hne.choose}) ∩ C i = (B₀ ∩ C i).erase hne.choose := by
            ext x; simp [and_left_comm, and_assoc]
          rw [heq, Finset.card_erase_of_mem hne.choose_spec]
          omega
      · exact ⟨∅, by simp, by simp; omega, by simp; omega⟩
  choose X hX_card hX_A hX_B using hsingle
  let E : Finset V := Finset.univ.biUnion X
  have hE_card : #E ≤ k := by
    calc #E ≤ ∑ i : Fin k, #(X i) := Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin k, 1 := Finset.sum_le_sum fun i _ ↦ hX_card i
      _ = k := by simp
  refine ⟨E, hE_card, fun i ↦ ?_⟩
  have hXi_sub : X i ⊆ E := Finset.subset_biUnion_of_mem X (Finset.mem_univ i)
  have hA_sub : (A₀ \ E) ∩ C i ⊆ (A₀ \ X i) ∩ C i :=
    Finset.inter_subset_inter_right (Finset.sdiff_subset_sdiff (Finset.Subset.refl _) hXi_sub)
  have hB_sub : (B₀ \ E) ∩ C i ⊆ (B₀ \ X i) ∩ C i :=
    Finset.inter_subset_inter_right (Finset.sdiff_subset_sdiff (Finset.Subset.refl _) hXi_sub)
  exact ⟨(Nat.mul_le_mul_left 2 (Finset.card_le_card hA_sub)).trans (hX_A i),
    (Nat.mul_le_mul_left 2 (Finset.card_le_card hB_sub)).trans (hX_B i)⟩

/-- Multi-color $\frac{1}{2}$-balanced vertex separation for pairwise disjoint color classes under
an induced-subgraph treewidth bound: given `k` pairwise disjoint vertex subsets
`C : Fin k → Finset V`, there exist `S A B : Finset V` partitioning `V` with no edges between `A`
and `B`, `#S ≤ k + k * ∑_{j = 0}^{⌈log_{3/2}(|V|)⌉} (t((2/3)^j |V|) + 1)`, and
`#(A ∩ C i), #(B ∩ C i) ≤ #(C i) / 2` for every color `i : Fin k`. -/
theorem exists_colored_balanced_separation_disjoint_of_induce
    {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V] (G : SimpleGraph V) {k : ℕ}
    {C : Fin k → Finset V} (hC : Pairwise (Disjoint on C)) {t : ℝ → ℝ}
    (ht_nonneg : ∀ ⦃x : ℝ⦄, 0 < x → 0 ≤ t x)
    (ht_mono : ∀ ⦃x y : ℝ⦄, 0 < x → x ≤ y → t x ≤ t y)
    (htw : ∀ U : Finset V, 1 ≤ #U → ((G.induce (U : Set V)).treewidth : ℝ) ≤ t (#U : ℝ)) :
    ∃ S A B : Finset V,
      Disjoint S A ∧ Disjoint S B ∧ Disjoint A B ∧
      S ∪ A ∪ B = Finset.univ ∧
      (#S : ℝ) ≤ (k : ℝ) + (k : ℝ) *
        ∑ j ∈ Finset.range (⌈Real.logb (3 / 2) (Fintype.card V : ℝ)⌉₊ + 1),
          (t ((2 / 3 : ℝ) ^ j * (Fintype.card V : ℝ)) + 1) ∧
      (∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v) ∧
      ∀ i : Fin k,
        2 * #(A ∩ C i) ≤ #(C i) ∧
        2 * #(B ∩ C i) ≤ #(C i) ∧
        (#(A ∩ C i) : ℝ) ≤ (#(C i) : ℝ) / 2 ∧
        (#(B ∩ C i) : ℝ) ≤ (#(C i) : ℝ) / 2 := by
  classical
  obtain ⟨v, S_ord, hmem_ord, hcard_ord, hsep_ord⟩ :=
    exists_separator_ordering_of_induce G ht_nonneg ht_mono htw
  let C' : Fin k → Finset (Fin (Fintype.card V)) :=
    fun i ↦ (C i).map v.symm.toEmbedding
  have hC' : Pairwise (Disjoint on C') := fun i₁ i₂ hne ↦
    (Finset.disjoint_map v.symm.toEmbedding).mpr (hC hne)
  obtain ⟨I, P_A, P_B, hI, _, hP_disj, hP_cov, hP_bounds⟩ :=
    exists_orderedIntervalPartition_necklace_splitting_fin hC'
  let NE : Finset (Fin (k + 1)) := Finset.univ.filter (fun a : Fin (k + 1) ↦ (I a).Nonempty)
  have hNE : NE.Nonempty := by
    let idx0 : Fin (Fintype.card V) := ⟨0, Fintype.card_pos⟩
    obtain ⟨a₀, ha₀⟩ := hI.exists_mem idx0
    exact ⟨a₀, Finset.mem_filter.mpr ⟨Finset.mem_univ a₀, ⟨idx0, ha₀⟩⟩⟩
  let NE_init : Finset (Fin (k + 1)) := NE.erase (NE.max' hNE)
  have hNE_init_card : #NE_init ≤ k := by
    have hmem_max : NE.max' hNE ∈ NE := Finset.max'_mem NE hNE
    have hle_univ : #NE ≤ k + 1 := by
      simpa using Finset.card_le_univ NE
    have herase : #NE_init = #NE - 1 := Finset.card_erase_of_mem hmem_max
    omega
  let cutOf : Fin (k + 1) → Finset V := fun a ↦
    if ha : (I a).Nonempty then S_ord (v ((I a).max' ha)) else ∅
  let S₀ : Finset V := NE_init.biUnion cutOf
  let B_sum : ℝ := ∑ j ∈ Finset.range (⌈Real.logb (3 / 2) (Fintype.card V : ℝ)⌉₊ + 1),
    (t ((2 / 3 : ℝ) ^ j * (Fintype.card V : ℝ)) + 1)
  have hB_sum_nonneg : 0 ≤ B_sum := by
    refine Finset.sum_nonneg fun j _ ↦ ?_
    have hj_pos : 0 < (2 / 3 : ℝ) ^ j * (Fintype.card V : ℝ) := by
      have : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
      positivity
    linarith [ht_nonneg hj_pos]
  have hS₀_card : (#S₀ : ℝ) ≤ (k : ℝ) * B_sum := by
    have h1 : (#S₀ : ℝ) ≤ ∑ a ∈ NE_init, (#(cutOf a) : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    have h2 : ∑ a ∈ NE_init, (#(cutOf a) : ℝ) ≤ ∑ _a ∈ NE_init, B_sum := by
      refine Finset.sum_le_sum fun a _ ↦ ?_
      dsimp only [cutOf]
      split_ifs with ha
      · exact hcard_ord ((I a).max' ha)
      · simp [hB_sum_nonneg]
    have h3 : (∑ _a ∈ NE_init, B_sum) = (#NE_init : ℝ) * B_sum := by simp
    have h4 : (#NE_init : ℝ) * B_sum ≤ (k : ℝ) * B_sum :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hNE_init_card) hB_sum_nonneg
    linarith
  let X_raw : Finset V := (P_A.biUnion I).map v.toEmbedding
  let Y_raw : Finset V := (P_B.biUnion I).map v.toEmbedding
  have hXY_disj : Disjoint X_raw Y_raw :=
    (Finset.disjoint_map v.toEmbedding).mpr (hI.disjoint_biUnion_of_disjoint hP_disj)
  have hXY_cov : X_raw ∪ Y_raw = Finset.univ := by
    ext u
    simp only [X_raw, Y_raw, Finset.mem_union, Finset.mem_map_equiv, Finset.mem_univ, iff_true]
    exact Finset.mem_union.mp
      (hI.biUnion_union_biUnion_eq_univ hP_cov ▸ Finset.mem_univ (v.symm u))
  let A₀ : Finset V := X_raw \ S₀
  let B₀ : Finset V := Y_raw \ S₀
  have hAB₀_disj : Disjoint A₀ B₀ :=
    hXY_disj.mono Finset.sdiff_subset Finset.sdiff_subset
  have hno_adj₀ : ∀ u ∈ A₀, ∀ w ∈ B₀, ¬ G.Adj u w := by
    intro u hu w hw hadj
    obtain ⟨huX, huS₀⟩ := Finset.mem_sdiff.mp hu
    obtain ⟨hwY, hwS₀⟩ := Finset.mem_sdiff.mp hw
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp huX
    obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hwY
    obtain ⟨a_y, ha_yP, hyI⟩ := Finset.mem_biUnion.mp hy
    obtain ⟨a_z, ha_zP, hzI⟩ := Finset.mem_biUnion.mp hz
    have hne_a : a_y ≠ a_z := fun h ↦ Finset.disjoint_left.mp hP_disj ha_yP (h ▸ ha_zP)
    have hcut_sep : ∀ {a b : Fin (k + 1)} {p q : Fin (Fintype.card V)},
        a < b → p ∈ I a → q ∈ I b → v p ∉ S₀ → v q ∉ S₀ → ¬ G.Adj (v p) (v q) := by
      intro a b p q hab hp hq hnp hnq
      have ha_ne : (I a).Nonempty := ⟨p, hp⟩
      have hb_mem : b ∈ NE := Finset.mem_filter.mpr ⟨Finset.mem_univ b, ⟨q, hq⟩⟩
      have ha_mem : a ∈ NE := Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha_ne⟩
      have ha_lt_max : a < NE.max' hNE := lt_of_lt_of_le hab (Finset.le_max' NE b hb_mem)
      have ha_init : a ∈ NE_init := Finset.mem_erase.mpr ⟨ne_of_lt ha_lt_max, ha_mem⟩
      let x_a : Fin (Fintype.card V) := (I a).max' ha_ne
      have hsub_cut : S_ord (v x_a) ⊆ S₀ := by
        have hcut_eq : cutOf a = S_ord (v x_a) := by simp only [cutOf, ha_ne, ↓reduceDIte]; rfl
        exact hcut_eq ▸ Finset.subset_biUnion_of_mem cutOf ha_init
      have hp_le : p ≤ x_a := Finset.le_max' (I a) p hp
      have hp_ne : p ≠ x_a := fun h ↦ hnp (hsub_cut (h ▸ hmem_ord x_a))
      have hp_lt : p < x_a := lt_of_le_of_ne hp_le hp_ne
      have hq_gt : x_a < q := hI.lt_of_lt hab (Finset.max'_mem (I a) ha_ne) hq
      exact hsep_ord x_a p q hp_lt hq_gt (fun hm ↦ hnp (hsub_cut hm))
        (fun hm ↦ hnq (hsub_cut hm))
    rcases lt_or_gt_of_ne hne_a with hlt | hgt
    · exact hcut_sep hlt hyI hzI huS₀ hwS₀ hadj
    · exact hcut_sep hgt hzI hyI hwS₀ huS₀ hadj.symm
  have hceil₀ : ∀ i : Fin k,
      #(A₀ ∩ C i) ≤ (#(C i) + 1) / 2 ∧ #(B₀ ∩ C i) ≤ (#(C i) + 1) / 2 := by
    intro i
    have hcard_C' : #(C' i) = #(C i) := Finset.card_map _
    have hmap_inter : ∀ P : Finset (Fin (k + 1)),
        #(((P.biUnion I).map v.toEmbedding) ∩ C i) = #((P.biUnion I) ∩ C' i) := fun P ↦ by
      have himg : ((P.biUnion I) ∩ C' i).map v.toEmbedding =
          ((P.biUnion I).map v.toEmbedding) ∩ C i := by
        ext u; simp [C']
      rw [← himg, Finset.card_map]
    have hA_le : #(A₀ ∩ C i) ≤ #(X_raw ∩ C i) :=
      Finset.card_le_card (Finset.inter_subset_inter_right Finset.sdiff_subset)
    have hB_le : #(B₀ ∩ C i) ≤ #(Y_raw ∩ C i) :=
      Finset.card_le_card (Finset.inter_subset_inter_right Finset.sdiff_subset)
    have hb_i := hP_bounds i
    rw [← hmap_inter P_A, ← hmap_inter P_B, hcard_C'] at hb_i
    exact ⟨hA_le.trans hb_i.2.1, hB_le.trans hb_i.2.2.2⟩
  obtain ⟨E, hE_card, hE_bounds⟩ := exists_extra_trim_set hAB₀_disj C hceil₀
  let S : Finset V := S₀ ∪ E
  let A : Finset V := A₀ \ E
  let B : Finset V := B₀ \ E
  have hSA : Disjoint S A := by
    rw [Finset.disjoint_union_left]
    exact ⟨(Disjoint.mono_right Finset.sdiff_subset disjoint_sdiff_self_right),
      disjoint_sdiff_self_right⟩
  have hSB : Disjoint S B := by
    rw [Finset.disjoint_union_left]
    exact ⟨(Disjoint.mono_right Finset.sdiff_subset disjoint_sdiff_self_right),
      disjoint_sdiff_self_right⟩
  have hAB : Disjoint A B :=
    hAB₀_disj.mono Finset.sdiff_subset Finset.sdiff_subset
  have hcov_all : S ∪ A ∪ B = Finset.univ := by
    ext u
    simp only [S, A, B, A₀, B₀, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, iff_true]
    by_cases hS₀ : u ∈ S₀
    · exact Or.inl (Or.inl (Or.inl hS₀))
    · by_cases hE : u ∈ E
      · exact Or.inl (Or.inl (Or.inr hE))
      · rcases Finset.mem_union.mp (hXY_cov ▸ Finset.mem_univ u) with hX | hY
        · exact Or.inl (Or.inr ⟨⟨hX, hS₀⟩, hE⟩)
        · exact Or.inr ⟨⟨hY, hS₀⟩, hE⟩
  have hS_real : (#S : ℝ) ≤ (k : ℝ) + (k : ℝ) * B_sum := by
    have h1 : (#S : ℝ) ≤ (#S₀ : ℝ) + (#E : ℝ) := by
      exact_mod_cast Finset.card_union_le S₀ E
    have h2 : (#E : ℝ) ≤ (k : ℝ) := by exact_mod_cast hE_card
    linarith
  have hno_adj : ∀ u ∈ A, ∀ w ∈ B, ¬ G.Adj u w :=
    fun u hu w hw ↦ hno_adj₀ u (Finset.sdiff_subset hu) w (Finset.sdiff_subset hw)
  refine ⟨S, A, B, hSA, hSB, hAB, hcov_all, hS_real, hno_adj, fun i ↦ ?_⟩
  obtain ⟨h2A, h2B⟩ := hE_bounds i
  have h2A_real : (2 : ℝ) * (#(A ∩ C i) : ℝ) ≤ (#(C i) : ℝ) := by exact_mod_cast h2A
  have h2B_real : (2 : ℝ) * (#(B ∩ C i) : ℝ) ≤ (#(C i) : ℝ) := by exact_mod_cast h2B
  exact ⟨h2A, h2B, by linarith, by linarith⟩

/-- Multi-color $\frac{1}{2}$-balanced vertex separation for pairwise disjoint color classes under
a hereditary subgraph treewidth bound: given `k` pairwise disjoint vertex subsets
`C : Fin k → Finset V`, there exist `S A B : Finset V` partitioning `V` with no edges between `A`
and `B`, `#S ≤ k + k * ∑_{j = 0}^{⌈log_{3/2}(|V|)⌉} (t((2/3)^j |V|) + 1)`, and
`#(A ∩ C i), #(B ∩ C i) ≤ #(C i) / 2` for every color `i : Fin k`. -/
theorem exists_colored_balanced_separation_disjoint
    {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V] (G : SimpleGraph V) {k : ℕ}
    {C : Fin k → Finset V} (hC : Pairwise (Disjoint on C)) {t : ℝ → ℝ}
    (ht_nonneg : ∀ ⦃x : ℝ⦄, 0 < x → 0 ≤ t x)
    (ht_mono : ∀ ⦃x y : ℝ⦄, 0 < x → x ≤ y → t x ≤ t y)
    (htw : ∀ (U : Finset V) (H : SimpleGraph U),
      (∀ a b : U, H.Adj a b → G.Adj a.1 b.1) → 1 ≤ #U → (H.treewidth : ℝ) ≤ t (#U : ℝ)) :
    ∃ S A B : Finset V,
      Disjoint S A ∧ Disjoint S B ∧ Disjoint A B ∧
      S ∪ A ∪ B = Finset.univ ∧
      (#S : ℝ) ≤ (k : ℝ) + (k : ℝ) *
        ∑ j ∈ Finset.range (⌈Real.logb (3 / 2) (Fintype.card V : ℝ)⌉₊ + 1),
          (t ((2 / 3 : ℝ) ^ j * (Fintype.card V : ℝ)) + 1) ∧
      (∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v) ∧
      ∀ i : Fin k,
        2 * #(A ∩ C i) ≤ #(C i) ∧
        2 * #(B ∩ C i) ≤ #(C i) ∧
        (#(A ∩ C i) : ℝ) ≤ (#(C i) : ℝ) / 2 ∧
        (#(B ∩ C i) : ℝ) ≤ (#(C i) : ℝ) / 2 :=
  exists_colored_balanced_separation_disjoint_of_induce G hC ht_nonneg ht_mono fun U hU ↦
    htw U (G.induce (U : Set V)) (fun _ _ hadj ↦ hadj) hU

/-- Multi-color $\frac{1}{2}$-balanced vertex separation for a partial `k`-coloring `c : R → Fin k`
under an induced-subgraph treewidth bound: there exist `S A B : Finset V` partitioning `V` with no
edges between `A` and `B`, `#S ≤ k + k * ∑_{j = 0}^{⌈log_{3/2}(|V|)⌉} (t((2/3)^j |V|) + 1)`, and
each color fiber `c⁻¹(i)` halved across `A` and `B`. -/
theorem exists_colored_balanced_separation_of_induce
    {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V] (G : SimpleGraph V) {k : ℕ}
    (R : Finset V) (c : R → Fin k) {t : ℝ → ℝ}
    (ht_nonneg : ∀ ⦃x : ℝ⦄, 0 < x → 0 ≤ t x)
    (ht_mono : ∀ ⦃x y : ℝ⦄, 0 < x → x ≤ y → t x ≤ t y)
    (htw : ∀ U : Finset V, 1 ≤ #U → ((G.induce (U : Set V)).treewidth : ℝ) ≤ t (#U : ℝ)) :
    ∃ S A B : Finset V,
      Disjoint S A ∧ Disjoint S B ∧ Disjoint A B ∧
      S ∪ A ∪ B = Finset.univ ∧
      (#S : ℝ) ≤ (k : ℝ) + (k : ℝ) *
        ∑ j ∈ Finset.range (⌈Real.logb (3 / 2) (Fintype.card V : ℝ)⌉₊ + 1),
          (t ((2 / 3 : ℝ) ^ j * (Fintype.card V : ℝ)) + 1) ∧
      (∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v) ∧
      ∀ i : Fin k,
        let C_i := (R.attach.filter (fun x ↦ c x = i)).map ⟨Subtype.val, Subtype.val_injective⟩
        2 * #(A ∩ C_i) ≤ #C_i ∧
        2 * #(B ∩ C_i) ≤ #C_i ∧
        (#(A ∩ C_i) : ℝ) ≤ (#C_i : ℝ) / 2 ∧
        (#(B ∩ C_i) : ℝ) ≤ (#C_i : ℝ) / 2 :=
  exists_colored_balanced_separation_disjoint_of_induce G
    (pairwise_disjoint_partialColorFiber R c) ht_nonneg ht_mono htw

/-- Multi-color $\frac{1}{2}$-balanced vertex separation for a partial `k`-coloring `c : R → Fin k`
under a hereditary subgraph treewidth bound: if `t : ℝ → ℝ` is nonnegative and monotone on
`(0, ∞)` and every subgraph `H` of `G` on `1 ≤ #U` vertices has treewidth at most `t(#U)`, then
there exist `S A B : Finset V` partitioning `V` with no edges between `A` and `B`,
`#S ≤ k + k * ∑_{j = 0}^{⌈log_{3/2}(|V|)⌉} (t((2/3)^j |V|) + 1)`, and
`max(|A ∩ c⁻¹(i)|, |B ∩ c⁻¹(i)|) ≤ |c⁻¹(i)| / 2` for every color `i : Fin k`. -/
theorem exists_colored_balanced_separation
    {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V] (G : SimpleGraph V) {k : ℕ}
    (R : Finset V) (c : R → Fin k) {t : ℝ → ℝ}
    (ht_nonneg : ∀ ⦃x : ℝ⦄, 0 < x → 0 ≤ t x)
    (ht_mono : ∀ ⦃x y : ℝ⦄, 0 < x → x ≤ y → t x ≤ t y)
    (htw : ∀ (U : Finset V) (H : SimpleGraph U),
      (∀ a b : U, H.Adj a b → G.Adj a.1 b.1) → 1 ≤ #U → (H.treewidth : ℝ) ≤ t (#U : ℝ)) :
    ∃ S A B : Finset V,
      Disjoint S A ∧ Disjoint S B ∧ Disjoint A B ∧
      S ∪ A ∪ B = Finset.univ ∧
      (#S : ℝ) ≤ (k : ℝ) + (k : ℝ) *
        ∑ j ∈ Finset.range (⌈Real.logb (3 / 2) (Fintype.card V : ℝ)⌉₊ + 1),
          (t ((2 / 3 : ℝ) ^ j * (Fintype.card V : ℝ)) + 1) ∧
      (∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v) ∧
      ∀ i : Fin k,
        let C_i := (R.attach.filter (fun x ↦ c x = i)).map ⟨Subtype.val, Subtype.val_injective⟩
        2 * #(A ∩ C_i) ≤ #C_i ∧
        2 * #(B ∩ C_i) ≤ #C_i ∧
        (#(A ∩ C_i) : ℝ) ≤ (#C_i : ℝ) / 2 ∧
        (#(B ∩ C_i) : ℝ) ≤ (#C_i : ℝ) / 2 :=
  exists_colored_balanced_separation_of_induce G R c ht_nonneg ht_mono fun U hU ↦
    htw U (G.induce (U : Set V)) (fun _ _ hadj ↦ hadj) hU

end ColoredSeparation

/-! ### Intended-domain non-vacuity witness on the $5$-cycle -/

section NonVacuity

/-- Intended-domain joint non-vacuity witness on `SimpleGraph.cycleGraph 5` (connected, cyclic,
non-complete, exact treewidth `2`) with two nonempty disjoint color classes `{0, 1}` and
`{2, 3, 4}`: verifies that the hereditary subgraph treewidth hypothesis, separator ordering, and
multi-color $\frac{1}{2}$-balanced vertex separation hold jointly on a genuine bounded-treewidth
graph. -/
theorem exists_colored_balanced_separation_cycleGraph_five :
    let C : Fin 2 → Finset (Fin 5) := ![{0, 1}, {2, 3, 4}]
    ∃ S A B : Finset (Fin 5),
      Disjoint S A ∧ Disjoint S B ∧ Disjoint A B ∧
      S ∪ A ∪ B = Finset.univ ∧
      (∀ u ∈ A, ∀ v ∈ B, ¬ (SimpleGraph.cycleGraph 5).Adj u v) ∧
      ∀ i : Fin 2, 2 * #(A ∩ C i) ≤ #(C i) ∧ 2 * #(B ∩ C i) ≤ #(C i) := by
  let C : Fin 2 → Finset (Fin 5) := ![{0, 1}, {2, 3, 4}]
  have hC : Pairwise (Disjoint on C) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact False.elim (hij rfl)
    · decide
    · decide
    · exact False.elim (hij rfl)
  have htw : ∀ (U : Finset (Fin 5)) (H : SimpleGraph U),
      (∀ a b : U, H.Adj a b → (SimpleGraph.cycleGraph 5).Adj a.1 b.1) →
      1 ≤ #U → (H.treewidth : ℝ) ≤ (2 : ℝ) := by
    intro U H hadj _
    have hmin : SimpleGraph.IsMinor H (SimpleGraph.cycleGraph 5) :=
      SimpleGraph.IsMinor.of_injective_of_adj Subtype.val_injective fun a b h ↦ hadj a b h
    have hle : H.treewidth ≤ (SimpleGraph.cycleGraph 5).treewidth := hmin.treewidth_le
    rw [PaperLib.SimpleGraph.Bramble.treewidth_cycleGraph_five] at hle
    exact_mod_cast hle
  obtain ⟨S, A, B, hSA, hSB, hAB, hcov, _, hno_adj, hbal⟩ :=
    exists_colored_balanced_separation_disjoint (SimpleGraph.cycleGraph 5) hC
      (t := fun _ ↦ (2 : ℝ)) (fun _ _ ↦ by norm_num) (fun _ _ _ _ ↦ le_rfl) htw
  exact ⟨S, A, B, hSA, hSB, hAB, hcov, hno_adj, fun i ↦ ⟨(hbal i).1, (hbal i).2.1⟩⟩

end NonVacuity

end Papers.arxiv_2307_12028
