module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiya Duan, Guangjun Zhu, Yijun Cui, Jiaxin
   Li, "Integral closure and normality of edge ideals of some edge-weighted graphs",
   arXiv:2308.06016v1, https://arxiv.org/abs/2308.06016v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_06016.IntegralClosure

import Papers.arxiv_2308_06016.PathDivisibility

/-!
# Normality of Edge Ideals of Edge-Weighted Cycles with Three Non-Trivial Edges

This module proves that the weighted edge ideal `G.edgeIdeal R` of an edge-weighted cycle
`SimpleGraph.cycleGraph n` (`3 ≤ n`) having exactly three non-trivially weighted edges over a
commutative integral domain `R` is normal whenever it is integrally closed.

The argument proceeds in two stages:

1. **Structural classification of non-trivial edges on an integrally closed cycle**:
   Indexing the edges of `SimpleGraph.cycleGraph (m + 3)` bijectively by `i ↦ {i, i + 1}` on
   `Fin (m + 3)`, the forbidden-subgraph characterization
   `SimpleGraph.EdgeWeightedGraph.isIntegrallyClosedIdeal_edgeIdeal_iff` forces any two distinct
   non-trivially weighted edges `i ≠ j` to be separated by a single weight-`1` edge, i.e.,
   `j = i + 2` with `i + 1` of weight `1`, or `j = i - 2` with `i - 1` of weight `1`.
   In particular, every integrally closed edge-weighted cycle (`3 ≤ n`) has at most `3`
   non-trivially weighted edges (`nonTrivialEdgeSet_ncard_le_three_of_cycleGraph`), and equality
   `G.nonTrivialEdgeSet.ncard = 3` forces `n = 6` with alternating non-trivial and weight-`1` edges
   around `cycleGraph 6`, isomorphic up to a one-step cycle rotation to having non-trivial edges
   `{0, 1}`, `{2, 3}`, `{4, 5}` (`eq_six_of_cycleGraph_nonTrivialEdgeSet_ncard_three`).
2. **Integer LP rounding on the alternatingly weighted 6-cycle**:
   For `cycleGraph 6` with weights `w₀, w₂, w₄ ≥ 2` on `{0, 1}`, `{2, 3}`, `{4, 5}` and weight `1`
   on `{1, 2}`, `{3, 4}`, `{5, 0}`, every feasible real packing `y : G.graph.edgeSet → ℝ` of total
   weight at least `k` beneath an exponent vector `a : Fin 6 →₀ ℕ` rounds to an integer packing
   `z : G.graph.edgeSet → ℕ` of total weight at least `k`. Checking the balanced regime (Case I)
   across all three weight-`1` edge pairs and applying dihedral (`D₃`) symmetry to the unbalanced
   regime (Case II) yields normality of `G.edgeIdeal R`
   (`isNormalIdeal_edgeIdeal_of_cycleGraph_six_alternating`), and hence normality for any integrally
   closed weighted cycle with three non-trivial edges
   (`isNormalIdeal_edgeIdeal_of_cycleGraph_three_nonTrivial`).

## Main declarations

- `SimpleGraph.EdgeWeightedGraph.nonTrivialEdgeSet_ncard_le_three_of_cycleGraph`: an integrally
  closed edge-weighted cycle `cycleGraph n` (`3 ≤ n`) has at most `3` non-trivially weighted edges.
- `SimpleGraph.EdgeWeightedGraph.eq_six_of_cycleGraph_nonTrivialEdgeSet_ncard_three`: an integrally
  closed edge-weighted cycle `cycleGraph n` (`3 ≤ n`) with `3` non-trivially weighted edges must
  have `n = 6` and is isomorphic to an alternatingly weighted `cycleGraph 6` whose non-trivial
  edges are `{0, 1}`, `{2, 3}`, and `{4, 5}`.
- `SimpleGraph.EdgeWeightedGraph.isNormalIdeal_edgeIdeal_of_cycleGraph_six_alternating`: normality
  of the weighted edge ideal of `cycleGraph 6` with non-trivial edges `{0, 1}`, `{2, 3}`, `{4, 5}`
  and weight-`1` edges `{1, 2}`, `{3, 4}`, `{5, 0}`.
- `SimpleGraph.EdgeWeightedGraph.isNormalIdeal_edgeIdeal_of_cycleGraph_three_nonTrivial`:
  normality of any integrally closed weighted edge ideal of a cycle `cycleGraph n` (`3 ≤ n`) with
  exactly `3` non-trivially weighted edges.

## Source correspondence

Corresponds to Section 4 of `arXiv:2308.06016` (`main.tex`,
lines 1073–1136):

- `\label{cycle1}`:
  `SimpleGraph.EdgeWeightedGraph.isNormalIdeal_edgeIdeal_of_cycleGraph_three_nonTrivial`,
  with structural classification
  `SimpleGraph.EdgeWeightedGraph.eq_six_of_cycleGraph_nonTrivialEdgeSet_ncard_three`, cardinality
  bound `SimpleGraph.EdgeWeightedGraph.nonTrivialEdgeSet_ncard_le_three_of_cycleGraph`, and 6-cycle
  LP rounding `SimpleGraph.EdgeWeightedGraph.isNormalIdeal_edgeIdeal_of_cycleGraph_six_alternating`.

-/

@[expose] public section

namespace Papers.arxiv_2308_06016

namespace SimpleGraph

open _root_.SimpleGraph

namespace EdgeWeightedGraph

/-! ### 1. Edge indexing and structural classification on cycles -/

section CycleStructure

private def cycleEdge {m : ℕ} {G : EdgeWeightedGraph (Fin (m + 3))}
    (hG : G.graph = cycleGraph (m + 3)) (i : Fin (m + 3)) : G.graph.edgeSet :=
  ⟨s(i, i + 1), by
    rw [hG, mem_edgeSet, cycleGraph_adj]
    right
    exact add_sub_cancel_left i 1⟩

private lemma cycleEdge_val {m : ℕ} {G : EdgeWeightedGraph (Fin (m + 3))}
    (hG : G.graph = cycleGraph (m + 3)) (i : Fin (m + 3)) :
    (cycleEdge hG i).1 = s(i, i + 1) := rfl

private lemma fin_one_ne_zero (m : ℕ) : (1 : Fin (m + 3)) ≠ 0 := by
  intro h
  have hv : ((1 : Fin (m + 3)) : ℕ) = 0 := congrArg Fin.val h
  rw [Fin.coe_ofNat_eq_mod, Nat.mod_eq_of_lt (by omega)] at hv
  omega

private lemma fin_two_ne_zero (m : ℕ) : (2 : Fin (m + 3)) ≠ 0 := by
  intro h
  have hv : ((2 : Fin (m + 3)) : ℕ) = 0 := congrArg Fin.val h
  rw [Fin.coe_ofNat_eq_mod, Nat.mod_eq_of_lt (by omega)] at hv
  omega

private lemma fin_one_add_one (m : ℕ) : (1 : Fin (m + 3)) + 1 = 2 := by
  apply Fin.ext
  simp only [Fin.val_add, Fin.coe_ofNat_eq_mod, Nat.mod_add_mod, Nat.add_mod_mod]

private lemma cycleEdge_injective {m : ℕ} {G : EdgeWeightedGraph (Fin (m + 3))}
    (hG : G.graph = cycleGraph (m + 3)) :
    Function.Injective (cycleEdge hG) := by
  intro i j hij
  have hsym : s(i, i + 1) = s(j, j + 1) := congrArg Subtype.val hij
  rcases Sym2.eq_iff.mp hsym with ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact h1
  · exfalso
    have h2' : j + (1 + 1) = j + 0 := by
      calc
        j + (1 + 1) = (j + 1) + 1 := (add_assoc j 1 1).symm
        _ = i + 1 := by rw [h1]
        _ = j := h2
        _ = j + 0 := (add_zero j).symm
    exact fin_two_ne_zero m (add_left_cancel h2')

private lemma cycleEdge_surjective {m : ℕ} {G : EdgeWeightedGraph (Fin (m + 3))}
    (hG : G.graph = cycleGraph (m + 3)) :
    Function.Surjective (cycleEdge hG) := by
  rintro ⟨e, he⟩
  induction e using Sym2.ind with
  | _ u v =>
    have hadj : (cycleGraph (m + 3)).Adj u v := hG ▸ he
    rw [cycleGraph_adj] at hadj
    rcases hadj with h | h
    · refine ⟨v, Subtype.ext ?_⟩
      dsimp only
      have hu : u = v + 1 := eq_add_of_sub_eq' h
      rw [cycleEdge_val, hu, Sym2.eq_swap]
    · refine ⟨u, Subtype.ext ?_⟩
      dsimp only
      have hv : v = u + 1 := eq_add_of_sub_eq' h
      rw [cycleEdge_val, hv]

private noncomputable def cycleEdgeEquiv {m : ℕ} {G : EdgeWeightedGraph (Fin (m + 3))}
    (hG : G.graph = cycleGraph (m + 3)) : Fin (m + 3) ≃ G.graph.edgeSet :=
  Equiv.ofBijective (cycleEdge hG) ⟨cycleEdge_injective hG, cycleEdge_surjective hG⟩

private lemma mem_cycleEdge_iff {m : ℕ} {G : EdgeWeightedGraph (Fin (m + 3))}
    (hG : G.graph = cycleGraph (m + 3)) (i v : Fin (m + 3)) :
    v ∈ (cycleEdge hG i).1 ↔ i = v - 1 ∨ i = v := by
  rw [cycleEdge_val, Sym2.mem_iff]
  constructor
  · rintro (rfl | rfl)
    · exact Or.inr rfl
    · exact Or.inl (add_sub_cancel_right i 1).symm
  · rintro (rfl | rfl)
    · exact Or.inr (sub_add_cancel v 1).symm
    · exact Or.inl rfl

private lemma sum_edgeExponent_mul_cycleGraph {m : ℕ} {α : Type*} [Semiring α]
    {G : EdgeWeightedGraph (Fin (m + 3))} [Fintype G.graph.edgeSet]
    (hG : G.graph = cycleGraph (m + 3)) (f : G.graph.edgeSet → α) (v : Fin (m + 3)) :
    ∑ e : G.graph.edgeSet, (G.edgeExponent e v : α) * f e =
      ((G.weight (cycleEdge hG (v - 1)) : ℕ) : α) * f (cycleEdge hG (v - 1)) +
        ((G.weight (cycleEdge hG v) : ℕ) : α) * f (cycleEdge hG v) := by
  have heq :
      ∑ e : G.graph.edgeSet, (G.edgeExponent e v : α) * f e =
        ∑ i : Fin (m + 3), (G.edgeExponent (cycleEdge hG i) v : α) * f (cycleEdge hG i) :=
    (Fintype.sum_equiv (cycleEdgeEquiv hG) _ _ fun _ ↦ rfl).symm
  rw [heq]
  have hsub : ({v - 1, v} : Finset (Fin (m + 3))) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset hsub]
  · have hne : v - 1 ≠ v := by
      intro h
      have hv : v = v + 1 := eq_add_of_sub_eq h
      have h1 : (1 : Fin (m + 3)) = 0 :=
        add_left_cancel (a := v) (by simpa [add_zero] using hv.symm)
      exact fin_one_ne_zero m h1
    rw [Finset.sum_pair hne,
      G.edgeExponent_apply_of_mem ((mem_cycleEdge_iff hG (v - 1) v).mpr (Or.inl rfl)),
      G.edgeExponent_apply_of_mem ((mem_cycleEdge_iff hG v v).mpr (Or.inr rfl))]
  · intro i _ hi
    have hnot : v ∉ (cycleEdge hG i).1 := by
      rw [mem_cycleEdge_iff hG i v]
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hi
    rw [G.edgeExponent_apply_of_notMem hnot, Nat.cast_zero, zero_mul]

private lemma cycleEdge_share_vertex_offset {m : ℕ} {G : EdgeWeightedGraph (Fin (m + 3))}
    (hG : G.graph = cycleGraph (m + 3)) {i k u : Fin (m + 3)} (hne : k ≠ i)
    (hi : u ∈ (cycleEdge hG i).1) (hk : u ∈ (cycleEdge hG k).1) :
    k = i - 1 ∨ k = i + 1 := by
  rw [cycleEdge_val, Sym2.mem_iff] at hi hk
  rcases hi with rfl | rfl <;> rcases hk with h | h
  · exact (hne h.symm).elim
  · exact Or.inl (eq_sub_of_add_eq h.symm)
  · exact Or.inr h.symm
  · exact (hne (add_right_cancel h).symm).elim

private lemma cycle_nonTrivial_pair_offset {m : ℕ} {G : EdgeWeightedGraph (Fin (m + 3))}
    (hG : G.graph = cycleGraph (m + 3)) (hnf : ¬ G.HasForbiddenInducedSubgraph)
    {i j : Fin (m + 3)} (hne : i ≠ j)
    (hi : cycleEdge hG i ∈ G.nonTrivialEdgeSet)
    (hj : cycleEdge hG j ∈ G.nonTrivialEdgeSet) :
    ∃ k : Fin (m + 3), cycleEdge hG k ∉ G.nonTrivialEdgeSet ∧
      ((j = i + 2 ∧ k = i + 1) ∨ (j = i - 2 ∧ k = i - 1)) := by
  have hene : cycleEdge hG i ≠ cycleEdge hG j := fun h ↦ hne (cycleEdge_injective hG h)
  obtain ⟨u, hu, v, hv, hadj, hw1⟩ :=
    (not_hasForbiddenInducedSubgraph_iff_forall_nonTrivial_pair G).mp hnf
      (cycleEdge hG i) (cycleEdge hG j) hene hi hj
  obtain ⟨k, hk⟩ := cycleEdge_surjective hG ⟨s(u, v), hadj⟩
  have hk_not : cycleEdge hG k ∉ G.nonTrivialEdgeSet := by
    rw [mem_nonTrivialEdgeSet_iff, hk]
    have hval : (G.weight ⟨s(u, v), hadj⟩ : ℕ) = 1 := congrArg PNat.val hw1
    omega
  have hki : k ≠ i := fun h ↦ hk_not (h ▸ hi)
  have hkj : k ≠ j := fun h ↦ hk_not (h ▸ hj)
  have hu_k : u ∈ (cycleEdge hG k).1 := by rw [hk]; exact Sym2.mem_mk_left u v
  have hv_k : v ∈ (cycleEdge hG k).1 := by rw [hk]; exact Sym2.mem_mk_right u v
  have h1 := cycleEdge_share_vertex_offset hG hki hu hu_k
  have h2 := cycleEdge_share_vertex_offset hG hkj hv hv_k
  refine ⟨k, hk_not, ?_⟩
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exfalso
    exact hne (sub_left_inj.mp (h1.symm.trans h2))
  · right
    refine ⟨?_, h1⟩
    calc
      j = (j + 1) - 1 := (add_sub_cancel_right j 1).symm
      _ = (i - 1) - 1 := by rw [← h2, h1]
      _ = i - 2 := by rw [sub_sub, fin_one_add_one]
  · left
    refine ⟨?_, h1⟩
    calc
      j = (j - 1) + 1 := (sub_add_cancel j 1).symm
      _ = (i + 1) + 1 := by rw [← h2, h1]
      _ = i + 2 := by rw [add_assoc, fin_one_add_one]
  · exfalso
    exact hne (add_right_cancel (h1.symm.trans h2))

private lemma ncard_preimage_cycleEdge {m : ℕ} {G : EdgeWeightedGraph (Fin (m + 3))}
    (hG : G.graph = cycleGraph (m + 3)) :
    (cycleEdge hG ⁻¹' G.nonTrivialEdgeSet).ncard = G.nonTrivialEdgeSet.ncard := by
  calc
    (cycleEdge hG ⁻¹' G.nonTrivialEdgeSet).ncard
      = (cycleEdge hG '' (cycleEdge hG ⁻¹' G.nonTrivialEdgeSet)).ncard :=
        (Set.ncard_image_of_injective _ (cycleEdge_injective hG)).symm
    _ = G.nonTrivialEdgeSet.ncard := by
        rw [Set.image_preimage_eq _ (cycleEdge_surjective hG)]

private lemma ncard_triple_le {α : Type*} (a b c : α) :
    ({a, b, c} : Set α).ncard ≤ 3 := by
  have h1 := Set.ncard_insert_le a ({b, c} : Set α)
  have h2 := Set.ncard_insert_le b ({c} : Set α)
  rw [Set.ncard_singleton] at h2
  omega

/-- Over a commutative integral domain `R`, an integrally closed weighted edge ideal on
`SimpleGraph.cycleGraph n` (`3 ≤ n`) has at most `3` non-trivially weighted edges. -/
theorem nonTrivialEdgeSet_ncard_le_three_of_cycleGraph
    {n : ℕ} (hn : 3 ≤ n) {R : Type*} [CommRing R] [IsDomain R]
    {G : EdgeWeightedGraph (Fin n)} (hG : G.graph = cycleGraph n)
    (hic : (G.edgeIdeal R).IsIntegrallyClosedIdeal) :
    G.nonTrivialEdgeSet.ncard ≤ 3 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have hnf : ¬ G.HasForbiddenInducedSubgraph :=
    (isIntegrallyClosedIdeal_edgeIdeal_iff (R := R) G).mp hic
  let S : Set (Fin (m + 3)) := cycleEdge hG ⁻¹' G.nonTrivialEdgeSet
  rw [← ncard_preimage_cycleEdge hG]
  change S.ncard ≤ 3
  rcases S.eq_empty_or_nonempty with hS | ⟨i₀, hi₀⟩
  · simp [hS]
  · have hsub : S ⊆ ({i₀, i₀ + 2, i₀ - 2} : Set (Fin (m + 3))) := by
      intro j hj
      by_cases hji : i₀ = j
      · subst hji; simp
      · obtain ⟨_, _, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ :=
          cycle_nonTrivial_pair_offset hG hnf hji hi₀ hj
        · simp
        · simp
    have hle1 : S.ncard ≤ ({i₀, i₀ + 2, i₀ - 2} : Set (Fin (m + 3))).ncard :=
      Set.ncard_le_ncard hsub (Set.toFinite _)
    exact hle1.trans (ncard_triple_le i₀ (i₀ + 2) (i₀ - 2))

private lemma cycle_len_eq_six_of_ncard_three {m : ℕ} {G : EdgeWeightedGraph (Fin (m + 3))}
    (hG : G.graph = cycleGraph (m + 3)) (hnf : ¬ G.HasForbiddenInducedSubgraph)
    (h3 : G.nonTrivialEdgeSet.ncard = 3) :
    m + 3 = 6 := by
  let S : Set (Fin (m + 3)) := cycleEdge hG ⁻¹' G.nonTrivialEdgeSet
  have hS3 : S.ncard = 3 := (ncard_preimage_cycleEdge hG).trans h3
  have hneS : S.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
  obtain ⟨i₀, hi₀⟩ := hneS
  set T : Set (Fin (m + 3)) := {i₀, i₀ + 2, i₀ - 2}
  have hsub : S ⊆ T := by
    intro j hj
    by_cases hji : i₀ = j
    · subst hji; simp [T]
    · obtain ⟨_, _, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ :=
        cycle_nonTrivial_pair_offset hG hnf hji hi₀ hj
      · simp [T]
      · simp [T]
  have hT_le : T.ncard ≤ 3 := ncard_triple_le i₀ (i₀ + 2) (i₀ - 2)
  have hST : S = T := Set.eq_of_subset_of_ncard_le hsub (by omega) (Set.toFinite T)
  have hT3 : T.ncard = 3 := hST ▸ hS3
  have hne01 : i₀ ≠ i₀ + 2 := by
    intro h
    have h2 : (2 : Fin (m + 3)) = 0 :=
      add_left_cancel (a := i₀) (by simpa [add_zero] using h.symm)
    exact fin_two_ne_zero m h2
  have hne02 : i₀ ≠ i₀ - 2 := by
    intro h
    have h' : i₀ + 2 = i₀ := (eq_add_of_sub_eq h.symm).symm
    have h2 : (2 : Fin (m + 3)) = 0 :=
      add_left_cancel (a := i₀) (by simpa [add_zero] using h')
    exact fin_two_ne_zero m h2
  have hne12 : i₀ + 2 ≠ i₀ - 2 := by
    intro h
    have hT_eq : T = {i₀, i₀ + 2} := by
      ext x
      simp [T, h]
    have hle2 : T.ncard ≤ 2 := by
      rw [hT_eq]
      have := Set.ncard_insert_le i₀ ({i₀ + 2} : Set (Fin (m + 3)))
      rw [Set.ncard_singleton] at this
      omega
    omega
  have hi1 : i₀ + 2 ∈ S := by rw [hST]; simp [T]
  have hi2 : i₀ - 2 ∈ S := by rw [hST]; simp [T]
  obtain ⟨k, hk_not, _⟩ := cycle_nonTrivial_pair_offset hG hnf hne01 hi₀ hi1
  have hS_ssub : S ⊂ Set.univ := by
    rw [Set.ssubset_iff_subset_ne]
    refine ⟨Set.subset_univ S, fun h ↦ ?_⟩
    have hmem : k ∈ S := h.symm ▸ Set.mem_univ k
    exact hk_not hmem
  have hlt_univ : S.ncard < (Set.univ : Set (Fin (m + 3))).ncard :=
    Set.ncard_lt_ncard hS_ssub (Set.toFinite _)
  rw [Set.ncard_univ, Nat.card_fin] at hlt_univ
  have hm4 : 4 ≤ m + 3 := by omega
  obtain ⟨_, _, ⟨hcase, _⟩ | ⟨hcase, _⟩⟩ :=
    cycle_nonTrivial_pair_offset hG hnf hne12 hi1 hi2
  · have h6 : (6 : Fin (m + 3)) = 0 := by
      have hval : (((i₀ + 2) + 2) + 2 : Fin (m + 3)) = i₀ := by
        rw [← hcase, sub_add_cancel]
      have h222 : (2 : Fin (m + 3)) + 2 + 2 = 6 := by
        apply Fin.ext
        simp only [Fin.val_add, Fin.coe_ofNat_eq_mod, Nat.mod_add_mod, Nat.add_mod_mod]
      have h' : i₀ + 6 = i₀ + 0 := by
        rw [← h222, ← add_assoc, ← add_assoc, hval, add_zero]
      exact add_left_cancel h'
    have h6val : 6 % (m + 3) = 0 := by
      have hv := congrArg Fin.val h6
      rwa [Fin.coe_ofNat_eq_mod, Fin.val_zero] at hv
    have hdvd : (m + 3) ∣ 6 := Nat.dvd_of_mod_eq_zero h6val
    rcases hdvd with ⟨q, hq⟩
    rcases q with _ | _ | q
    · omega
    · omega
    · have h8 : 4 * 2 ≤ (m + 3) * (q + 2) := Nat.mul_le_mul hm4 (by omega)
      rw [← hq] at h8
      omega
  · exfalso
    have h' : i₀ - 2 = i₀ := hcase.trans (add_sub_cancel_right i₀ 2)
    exact hne02 h'.symm

private lemma fin6_triple_eq_even_or_odd (i₀ : Fin 6) :
    ({i₀, i₀ + 2, i₀ - 2} : Set (Fin 6)) = {0, 2, 4} ∨
      ({i₀, i₀ + 2, i₀ - 2} : Set (Fin 6)) = {1, 3, 5} := by
  fin_cases i₀
  · left; ext x; fin_cases x <;> decide
  · right; ext x; fin_cases x <;> decide
  · left; ext x; fin_cases x <;> decide
  · right; ext x; fin_cases x <;> decide
  · left; ext x; fin_cases x <;> decide
  · right; ext x; fin_cases x <;> decide

/-- Over a commutative integral domain `R`, if an edge-weighted cycle `SimpleGraph.cycleGraph n`
(`3 ≤ n`) has exactly `3` non-trivially weighted edges and its weighted edge ideal `G.edgeIdeal R`
is integrally closed, then `n = 6` and `G` is isomorphic to an edge-weighted `cycleGraph 6` whose
non-trivial edges are precisely `{0, 1}`, `{2, 3}`, and `{4, 5}`. -/
theorem eq_six_of_cycleGraph_nonTrivialEdgeSet_ncard_three
    {n : ℕ} (hn : 3 ≤ n) {R : Type*} [CommRing R] [IsDomain R]
    {G : EdgeWeightedGraph (Fin n)} (hG : G.graph = cycleGraph n)
    (h3 : G.nonTrivialEdgeSet.ncard = 3) (hic : (G.edgeIdeal R).IsIntegrallyClosedIdeal) :
    n = 6 ∧ ∃ H : EdgeWeightedGraph (Fin 6),
      H.graph = cycleGraph 6 ∧
      (∀ e : H.graph.edgeSet,
        e ∈ H.nonTrivialEdgeSet ↔ e.1 = s(0, 1) ∨ e.1 = s(2, 3) ∨ e.1 = s(4, 5)) ∧
      Nonempty (G.Iso H) := by
  have hn6 : n = 6 := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    have hnf : ¬ G.HasForbiddenInducedSubgraph :=
      (isIntegrallyClosedIdeal_edgeIdeal_iff (R := R) G).mp hic
    exact cycle_len_eq_six_of_ncard_three hG hnf h3
  subst hn6
  refine ⟨rfl, ?_⟩
  have hnf : ¬ G.HasForbiddenInducedSubgraph :=
    (isIntegrallyClosedIdeal_edgeIdeal_iff (R := R) G).mp hic
  let S : Set (Fin 6) := cycleEdge hG ⁻¹' G.nonTrivialEdgeSet
  have hS3 : S.ncard = 3 := (ncard_preimage_cycleEdge hG).trans h3
  obtain ⟨i₀, hi₀⟩ : S.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
  set T : Set (Fin 6) := {i₀, i₀ + 2, i₀ - 2}
  have hsub : S ⊆ T := by
    intro j hj
    by_cases hji : i₀ = j
    · subst hji; simp [T]
    · obtain ⟨_, _, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ :=
        cycle_nonTrivial_pair_offset hG hnf hji hi₀ hj
      · simp [T]
      · simp [T]
  have hT_le : T.ncard ≤ 3 := ncard_triple_le i₀ (i₀ + 2) (i₀ - 2)
  have hST : S = T := Set.eq_of_subset_of_ncard_le hsub (by omega) (Set.toFinite T)
  rcases fin6_triple_eq_even_or_odd i₀ with heven | hodd
  · refine ⟨G, hG, fun e ↦ ?_, ⟨Iso.refl G⟩⟩
    obtain ⟨j, rfl⟩ := cycleEdge_surjective hG e
    have hj_iff : cycleEdge hG j ∈ G.nonTrivialEdgeSet ↔ j ∈ ({0, 2, 4} : Set (Fin 6)) := by
      change j ∈ S ↔ j ∈ ({0, 2, 4} : Set (Fin 6))
      rw [hST]
      exact heven ▸ Iff.rfl
    rw [hj_iff, cycleEdge_val]
    fin_cases j <;> decide
  · let shift : Fin 6 ≃ Fin 6 := Equiv.addRight (1 : Fin 6)
    have hrel : ∀ u v : Fin 6, G.graph.Adj u v ↔ (cycleGraph 6).Adj (shift u) (shift v) := by
      intro u v
      rw [hG, cycleGraph_adj, cycleGraph_adj]
      simp [shift]
    let H : EdgeWeightedGraph (Fin 6) :=
      { graph := cycleGraph 6
        weight := fun e ↦ G.weight ⟨e.1.map shift.symm, by
          rcases e with ⟨e, he⟩
          induction e using Sym2.ind with
          | _ u v =>
            have hadj : (cycleGraph 6).Adj (shift (shift.symm u)) (shift (shift.symm v)) := by
              simpa using he
            exact (hrel _ _).mpr hadj⟩ }
    let iso : G.Iso H :=
      { toRelIso :=
          { toEquiv := shift
            map_rel_iff' := fun {u v} ↦ (hrel u v).symm }
        weight_eq := fun {u v} h ↦ by
          rw [edgeWeight_def, edgeWeight_def]
          change G.weight ⟨s(shift u, shift v).map shift.symm, _⟩ = G.weight ⟨s(u, v), h⟩
          congr 1
          apply Subtype.ext
          simp }
    refine ⟨H, rfl, fun e ↦ ?_, ⟨iso⟩⟩
    obtain ⟨j, rfl⟩ := cycleEdge_surjective (G := H) rfl e
    have hpre : iso.edgeSetEquiv (cycleEdge hG (j - 1)) = cycleEdge (G := H) rfl j := by
      apply Subtype.ext
      rw [Iso.coe_edgeSetEquiv_apply]
      change (s(j - 1, (j - 1) + 1)).map shift = s(j, j + 1)
      simp [shift, sub_add_cancel]
    have hmem_iff :
        cycleEdge (G := H) rfl j ∈ H.nonTrivialEdgeSet ↔
          cycleEdge hG (j - 1) ∈ G.nonTrivialEdgeSet := by
      rw [← hpre, mem_nonTrivialEdgeSet_iff, mem_nonTrivialEdgeSet_iff, iso.weight_edgeSetEquiv]
    have hj_iff :
        cycleEdge hG (j - 1) ∈ G.nonTrivialEdgeSet ↔ j - 1 ∈ ({1, 3, 5} : Set (Fin 6)) := by
      change j - 1 ∈ S ↔ j - 1 ∈ ({1, 3, 5} : Set (Fin 6))
      rw [hST]
      exact hodd ▸ Iff.rfl
    rw [hmem_iff, hj_iff, cycleEdge_val]
    fin_cases j <;> decide

end CycleStructure

/-! ### 2. Integer LP rounding for the alternatingly weighted 6-cycle -/

section CycleSixRounding

private lemma cycleSix_caseI
    {w₀ w₂ w₄ k a₀ a₁ a₂ a₃ a₄ a₅ : ℕ}
    {y₀ y₁ y₂ y₃ y₄ y₅ : ℝ}
    (hy₀ : 0 ≤ y₀) (hy₂ : 0 ≤ y₂)
    (hy₃ : 0 ≤ y₃) (hy₄ : 0 ≤ y₄) (hy₅ : 0 ≤ y₅)
    (hsum : (k : ℝ) ≤ y₀ + y₁ + y₂ + y₃ + y₄ + y₅)
    (ha₀ : (w₀ : ℝ) * y₀ + y₅ ≤ a₀)
    (ha₃ : (w₂ : ℝ) * y₂ + y₃ ≤ a₃)
    (ha₄ : y₃ + (w₄ : ℝ) * y₄ ≤ a₄)
    (ha₅ : (w₄ : ℝ) * y₄ + y₅ ≤ a₅)
    (hS₁ : y₀ + y₁ + y₂ ≤ a₁) (hS₂ : y₀ + y₁ + y₂ ≤ a₂) :
    ∃ z₀ z₁ z₂ z₃ z₄ z₅ : ℕ,
      k ≤ z₀ + z₁ + z₂ + z₃ + z₄ + z₅ ∧
      w₀ * z₀ + z₅ ≤ a₀ ∧
      w₀ * z₀ + z₁ ≤ a₁ ∧
      z₁ + w₂ * z₂ ≤ a₂ ∧
      w₂ * z₂ + z₃ ≤ a₃ ∧
      z₃ + w₄ * z₄ ≤ a₄ ∧
      w₄ * z₄ + z₅ ≤ a₅ := by
  refine ⟨0, ⌈y₀ + y₁ + y₂⌉₊, 0, ⌈y₃⌉₊, ⌊y₄⌋₊, ⌈y₅⌉₊, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hM : (k : ℝ) ≤ ((⌈y₀ + y₁ + y₂⌉₊ + ⌈y₃⌉₊ + ⌈y₅⌉₊ : ℕ) : ℝ) + y₄ := by
      have h1 : y₀ + y₁ + y₂ ≤ (⌈y₀ + y₁ + y₂⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : y₃ ≤ (⌈y₃⌉₊ : ℝ) := Nat.le_ceil _
      have h3 : y₅ ≤ (⌈y₅⌉₊ : ℝ) := Nat.le_ceil _
      push_cast
      linarith
    have hfl := Real.le_natCeil_add_natFloor_of_le_add (Nat.cast_nonneg _) hy₄ hM
    rw [Nat.ceil_natCast] at hfl
    omega
  · simp only [mul_zero, zero_add]
    have hw0y0 : 0 ≤ (w₀ : ℝ) * y₀ := mul_nonneg (Nat.cast_nonneg w₀) hy₀
    exact Nat.ceil_le.mpr (by linarith)
  · simp only [mul_zero, zero_add]
    exact Nat.ceil_le.mpr hS₁
  · simp only [mul_zero, add_zero]
    exact Nat.ceil_le.mpr hS₂
  · simp only [mul_zero, zero_add]
    have hw2y2 : 0 ≤ (w₂ : ℝ) * y₂ := mul_nonneg (Nat.cast_nonneg w₂) hy₂
    exact Nat.ceil_le.mpr (by linarith)
  · have h := Real.mul_natFloor_add_natCeil_le hy₃ hy₄ (by linarith : (w₄ : ℝ) * y₄ + y₃ ≤ a₄)
    omega
  · exact Real.mul_natFloor_add_natCeil_le hy₅ hy₄ ha₅

private lemma cycleSix_caseII_core
    {w₀ w₂ w₄ k a₀ a₁ a₂ a₃ a₄ a₅ : ℕ}
    (hw₀ : 2 ≤ w₀) (hw₂ : 2 ≤ w₂) (hw₄ : 2 ≤ w₄)
    {y₀ y₁ y₂ y₃ y₄ y₅ : ℝ}
    (hy₂ : 0 ≤ y₂) (hy₄ : 0 ≤ y₄) (hy₅ : 0 ≤ y₅)
    (hsum : (k : ℝ) ≤ y₀ + y₁ + y₂ + y₃ + y₄ + y₅)
    (ha₀ : (w₀ : ℝ) * y₀ + y₅ ≤ a₀)
    (ha₁ : (w₀ : ℝ) * y₀ + y₁ ≤ a₁)
    (ha₂ : y₁ + (w₂ : ℝ) * y₂ ≤ a₂)
    (ha₄ : y₃ + (w₄ : ℝ) * y₄ ≤ a₄)
    (ha₅ : (w₄ : ℝ) * y₄ + y₅ ≤ a₅)
    (hδ : (a₂ : ℝ) ≤ y₀ + y₁ + y₂) (ha₄₃ : a₄ ≤ a₃) :
    ∃ z₀ z₁ z₂ z₃ z₄ z₅ : ℕ,
      k ≤ z₀ + z₁ + z₂ + z₃ + z₄ + z₅ ∧
      w₀ * z₀ + z₅ ≤ a₀ ∧
      w₀ * z₀ + z₁ ≤ a₁ ∧
      z₁ + w₂ * z₂ ≤ a₂ ∧
      w₂ * z₂ + z₃ ≤ a₃ ∧
      z₃ + w₄ * z₄ ≤ a₄ ∧
      w₄ * z₄ + z₅ ≤ a₅ := by
  set δ : ℝ := y₀ + y₁ + y₂ - a₂
  have hδ0 : 0 ≤ δ := sub_nonneg.mpr hδ
  have hw₀R : (2 : ℝ) ≤ (w₀ : ℝ) := by exact_mod_cast hw₀
  have hw₂R : (2 : ℝ) ≤ (w₂ : ℝ) := by exact_mod_cast hw₂
  have hw₄R : (2 : ℝ) ≤ (w₄ : ℝ) := by exact_mod_cast hw₄
  have hy₁₂_le : y₁ + y₂ ≤ (a₂ : ℝ) := by nlinarith
  have hδ_le_y₀ : δ ≤ y₀ := by linarith
  refine ⟨⌊δ⌋₊, a₂, 0, a₄, 0, ⌈y₅⌉₊, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have ha₄_ge : y₃ + y₄ ≤ (a₄ : ℝ) := by nlinarith
    have hM : (k : ℝ) ≤ ((a₂ + a₄ + ⌈y₅⌉₊ : ℕ) : ℝ) + δ := by
      have hceil : y₅ ≤ (⌈y₅⌉₊ : ℝ) := Nat.le_ceil _
      push_cast
      linarith
    have hfl := Real.le_natCeil_add_natFloor_of_le_add (Nat.cast_nonneg _) hδ0 hM
    rw [Nat.ceil_natCast] at hfl
    omega
  · have hbound : (w₀ : ℝ) * δ + y₅ ≤ (a₀ : ℝ) := by nlinarith
    exact Real.mul_natFloor_add_natCeil_le hy₅ hδ0 hbound
  · have hfl : (⌊δ⌋₊ : ℝ) ≤ δ := Nat.floor_le hδ0
    have hgap : 0 ≤ (a₂ : ℝ) - y₁ - y₂ := by linarith
    have h1 : (w₀ : ℝ) * δ + (a₂ : ℝ) ≤ (a₁ : ℝ) := by nlinarith
    have h2 : ((w₀ * ⌊δ⌋₊ + a₂ : ℕ) : ℝ) ≤ (a₁ : ℝ) := by
      push_cast
      nlinarith
    exact_mod_cast h2
  · simp
  · simpa using ha₄₃
  · simp
  · simp only [mul_zero, zero_add]
    have hw4y4 : 0 ≤ (w₄ : ℝ) * y₄ := mul_nonneg (Nat.cast_nonneg w₄) hy₄
    exact Nat.ceil_le.mpr (by linarith)

private lemma cycleSix_of_rot2
    {w₀ w₂ w₄ k a₀ a₁ a₂ a₃ a₄ a₅ : ℕ}
    (h : ∃ z₀ z₁ z₂ z₃ z₄ z₅ : ℕ,
      k ≤ z₀ + z₁ + z₂ + z₃ + z₄ + z₅ ∧
      w₂ * z₀ + z₅ ≤ a₂ ∧
      w₂ * z₀ + z₁ ≤ a₃ ∧
      z₁ + w₄ * z₂ ≤ a₄ ∧
      w₄ * z₂ + z₃ ≤ a₅ ∧
      z₃ + w₀ * z₄ ≤ a₀ ∧
      w₀ * z₄ + z₅ ≤ a₁) :
    ∃ z₀ z₁ z₂ z₃ z₄ z₅ : ℕ,
      k ≤ z₀ + z₁ + z₂ + z₃ + z₄ + z₅ ∧
      w₀ * z₀ + z₅ ≤ a₀ ∧
      w₀ * z₀ + z₁ ≤ a₁ ∧
      z₁ + w₂ * z₂ ≤ a₂ ∧
      w₂ * z₂ + z₃ ≤ a₃ ∧
      z₃ + w₄ * z₄ ≤ a₄ ∧
      w₄ * z₄ + z₅ ≤ a₅ := by
  rcases h with ⟨z₀, z₁, z₂, z₃, z₄, z₅, hsum, h2, h3, h4, h5, h0, h1⟩
  exact ⟨z₄, z₅, z₀, z₁, z₂, z₃, by omega, by omega, h1, by omega, h3, h4, h5⟩

private lemma cycleSix_of_refl
    {w₀ w₂ w₄ k a₀ a₁ a₂ a₃ a₄ a₅ : ℕ}
    (h : ∃ z₀ z₁ z₂ z₃ z₄ z₅ : ℕ,
      k ≤ z₀ + z₁ + z₂ + z₃ + z₄ + z₅ ∧
      w₂ * z₀ + z₅ ≤ a₃ ∧
      w₂ * z₀ + z₁ ≤ a₂ ∧
      z₁ + w₀ * z₂ ≤ a₁ ∧
      w₀ * z₂ + z₃ ≤ a₀ ∧
      z₃ + w₄ * z₄ ≤ a₅ ∧
      w₄ * z₄ + z₅ ≤ a₄) :
    ∃ z₀ z₁ z₂ z₃ z₄ z₅ : ℕ,
      k ≤ z₀ + z₁ + z₂ + z₃ + z₄ + z₅ ∧
      w₀ * z₀ + z₅ ≤ a₀ ∧
      w₀ * z₀ + z₁ ≤ a₁ ∧
      z₁ + w₂ * z₂ ≤ a₂ ∧
      w₂ * z₂ + z₃ ≤ a₃ ∧
      z₃ + w₄ * z₄ ≤ a₄ ∧
      w₄ * z₄ + z₅ ≤ a₅ := by
  rcases h with ⟨z₀, z₁, z₂, z₃, z₄, z₅, hsum, h3, h2, h1, h0, h5, h4⟩
  exact ⟨z₂, z₁, z₀, z₅, z₄, z₃, by omega, h0, by omega, by omega, h3, by omega, by omega⟩

private lemma cycleSix_two_cw
    {w₀ w₂ w₄ k a₀ a₁ a₂ a₃ a₄ a₅ : ℕ}
    (hw₀ : 2 ≤ w₀) (hw₂ : 2 ≤ w₂) (hw₄ : 2 ≤ w₄)
    {y₀ y₁ y₂ y₃ y₄ y₅ : ℝ}
    (hy₀ : 0 ≤ y₀) (hy₁ : 0 ≤ y₁) (hy₂ : 0 ≤ y₂)
    (hy₃ : 0 ≤ y₃) (hy₄ : 0 ≤ y₄) (hy₅ : 0 ≤ y₅)
    (hsum : (k : ℝ) ≤ y₀ + y₁ + y₂ + y₃ + y₄ + y₅)
    (ha₀ : (w₀ : ℝ) * y₀ + y₅ ≤ a₀)
    (ha₁ : (w₀ : ℝ) * y₀ + y₁ ≤ a₁)
    (ha₂ : y₁ + (w₂ : ℝ) * y₂ ≤ a₂)
    (ha₃ : (w₂ : ℝ) * y₂ + y₃ ≤ a₃)
    (ha₄ : y₃ + (w₄ : ℝ) * y₄ ≤ a₄)
    (ha₅ : (w₄ : ℝ) * y₄ + y₅ ≤ a₅)
    (hcw :
      ((a₂ : ℝ) ≤ y₀ + y₁ + y₂ ∧ a₄ ≤ a₃) ∨
      ((a₄ : ℝ) ≤ y₂ + y₃ + y₄ ∧ a₀ ≤ a₅) ∨
      ((a₀ : ℝ) ≤ y₄ + y₅ + y₀ ∧ a₂ ≤ a₁)) :
    ∃ z₀ z₁ z₂ z₃ z₄ z₅ : ℕ,
      k ≤ z₀ + z₁ + z₂ + z₃ + z₄ + z₅ ∧
      w₀ * z₀ + z₅ ≤ a₀ ∧
      w₀ * z₀ + z₁ ≤ a₁ ∧
      z₁ + w₂ * z₂ ≤ a₂ ∧
      w₂ * z₂ + z₃ ≤ a₃ ∧
      z₃ + w₄ * z₄ ≤ a₄ ∧
      w₄ * z₄ + z₅ ≤ a₅ := by
  rcases hcw with ⟨hδ, hle⟩ | ⟨hδ, hle⟩ | ⟨hδ, hle⟩
  · exact cycleSix_caseII_core hw₀ hw₂ hw₄ hy₂ hy₄ hy₅
      hsum ha₀ ha₁ ha₂ ha₄ ha₅ hδ hle
  · refine cycleSix_of_rot2 ?_
    exact cycleSix_caseII_core hw₂ hw₄ hw₀ hy₄ hy₀ hy₁
      (by linarith) (by linarith) ha₃ ha₄ (by linarith) ha₁ hδ hle
  · refine cycleSix_of_rot2 (cycleSix_of_rot2 ?_)
    exact cycleSix_caseII_core hw₄ hw₀ hw₂ hy₀ hy₂ hy₃
      (by linarith) (by linarith) ha₅ (by linarith) ha₂ ha₃ hδ hle

private lemma exists_nat_cycleSix_system
    {w₀ w₂ w₄ k a₀ a₁ a₂ a₃ a₄ a₅ : ℕ}
    (hw₀ : 2 ≤ w₀) (hw₂ : 2 ≤ w₂) (hw₄ : 2 ≤ w₄)
    {y₀ y₁ y₂ y₃ y₄ y₅ : ℝ}
    (hy₀ : 0 ≤ y₀) (hy₁ : 0 ≤ y₁) (hy₂ : 0 ≤ y₂)
    (hy₃ : 0 ≤ y₃) (hy₄ : 0 ≤ y₄) (hy₅ : 0 ≤ y₅)
    (hsum : (k : ℝ) ≤ y₀ + y₁ + y₂ + y₃ + y₄ + y₅)
    (ha₀ : (w₀ : ℝ) * y₀ + y₅ ≤ a₀)
    (ha₁ : (w₀ : ℝ) * y₀ + y₁ ≤ a₁)
    (ha₂ : y₁ + (w₂ : ℝ) * y₂ ≤ a₂)
    (ha₃ : (w₂ : ℝ) * y₂ + y₃ ≤ a₃)
    (ha₄ : y₃ + (w₄ : ℝ) * y₄ ≤ a₄)
    (ha₅ : (w₄ : ℝ) * y₄ + y₅ ≤ a₅) :
    ∃ z₀ z₁ z₂ z₃ z₄ z₅ : ℕ,
      k ≤ z₀ + z₁ + z₂ + z₃ + z₄ + z₅ ∧
      w₀ * z₀ + z₅ ≤ a₀ ∧
      w₀ * z₀ + z₁ ≤ a₁ ∧
      z₁ + w₂ * z₂ ≤ a₂ ∧
      w₂ * z₂ + z₃ ≤ a₃ ∧
      z₃ + w₄ * z₄ ≤ a₄ ∧
      w₄ * z₄ + z₅ ≤ a₅ := by
  by_cases hI₁ : y₀ + y₁ + y₂ ≤ (a₁ : ℝ) ∧ y₀ + y₁ + y₂ ≤ (a₂ : ℝ)
  · exact cycleSix_caseI hy₀ hy₂ hy₃ hy₄ hy₅ hsum ha₀ ha₃ ha₄ ha₅ hI₁.1 hI₁.2
  by_cases hI₂ : y₂ + y₃ + y₄ ≤ (a₃ : ℝ) ∧ y₂ + y₃ + y₄ ≤ (a₄ : ℝ)
  · refine cycleSix_of_rot2 ?_
    exact cycleSix_caseI hy₂ hy₄ hy₅ hy₀ hy₁ (by linarith) (by linarith) ha₅
      (by linarith) ha₁ hI₂.1 hI₂.2
  by_cases hI₃ : y₄ + y₅ + y₀ ≤ (a₅ : ℝ) ∧ y₄ + y₅ + y₀ ≤ (a₀ : ℝ)
  · refine cycleSix_of_rot2 (cycleSix_of_rot2 ?_)
    exact cycleSix_caseI hy₄ hy₀ hy₁ hy₂ hy₃ (by linarith) (by linarith) ha₁
      ha₂ ha₃ hI₃.1 hI₃.2
  have hw₀R : (2 : ℝ) ≤ (w₀ : ℝ) := by exact_mod_cast hw₀
  have hw₂R : (2 : ℝ) ≤ (w₂ : ℝ) := by exact_mod_cast hw₂
  have hw₄R : (2 : ℝ) ≤ (w₄ : ℝ) := by exact_mod_cast hw₄
  have hsum₁ : 2 * (y₀ + y₁ + y₂) ≤ (a₁ : ℝ) + a₂ := by nlinarith
  have hsum₂ : 2 * (y₂ + y₃ + y₄) ≤ (a₃ : ℝ) + a₄ := by nlinarith
  have hsum₃ : 2 * (y₄ + y₅ + y₀) ≤ (a₅ : ℝ) + a₀ := by nlinarith
  have hpair : ∀ {S : ℝ} {u v : ℕ}, 2 * S ≤ (u : ℝ) + v → ¬ (S ≤ u ∧ S ≤ v) →
      ((v : ℝ) ≤ S ∧ v ≤ u) ∨ ((u : ℝ) ≤ S ∧ u ≤ v) := by
    intro S u v h2 hnot
    by_cases hv : (v : ℝ) < S
    · left
      have hu : (v : ℝ) ≤ (u : ℝ) := by linarith
      exact ⟨hv.le, by exact_mod_cast hu⟩
    · right
      have hu : (u : ℝ) < S := by
        by_contra hu'
        exact hnot ⟨not_lt.mp hu', not_lt.mp hv⟩
      have huv : (u : ℝ) ≤ (v : ℝ) := by linarith
      exact ⟨hu.le, by exact_mod_cast huv⟩
  have hp₁ := hpair hsum₁ hI₁
  have hp₂ := hpair hsum₂ hI₂
  have hp₃ := hpair hsum₃ hI₃
  have hcw := cycleSix_two_cw hw₀ hw₂ hw₄ hy₀ hy₁ hy₂ hy₃ hy₄ hy₅
    hsum ha₀ ha₁ ha₂ ha₃ ha₄ ha₅
  have hccw := fun h ↦ cycleSix_of_refl
    (cycleSix_two_cw (k := k) (a₀ := a₃) (a₁ := a₂) (a₂ := a₁) (a₃ := a₀) (a₄ := a₅) (a₅ := a₄)
      hw₂ hw₀ hw₄ hy₂ hy₁ hy₀ hy₅ hy₄ hy₃
      (by linarith) ha₃ (by linarith) (by linarith) ha₀ (by linarith) (by linarith) h)
  rcases hp₁ with ⟨h1s, h1o⟩ | ⟨h1s, h1o⟩ <;>
    rcases hp₂ with ⟨h2s, h2o⟩ | ⟨h2s, h2o⟩ <;>
    rcases hp₃ with ⟨h3s, h3o⟩ | ⟨h3s, h3o⟩
  · exact hcw (Or.inl ⟨h1s, h2o⟩)
  · exact hcw (Or.inl ⟨h1s, h2o⟩)
  · exact hcw (Or.inr (Or.inr ⟨h3s, h1o⟩))
  · exact hccw (Or.inr (Or.inl ⟨by linarith, h2o⟩))
  · exact hcw (Or.inr (Or.inl ⟨h2s, h3o⟩))
  · exact hccw (Or.inl ⟨by linarith, h3o⟩)
  · exact hccw (Or.inr (Or.inr ⟨by linarith, h1o⟩))
  · exact hccw (Or.inl ⟨by linarith, h3o⟩)

end CycleSixRounding

/-! ### 3. Normality of edge-weighted cycles with three non-trivial edges -/

section CycleSixNormality

variable {R : Type*} [CommRing R] [IsDomain R]

private lemma weight_eq_one_of_notMem_nonTrivialEdgeSet {V : Type*}
    {G : EdgeWeightedGraph V} {e : G.graph.edgeSet} (h : e ∉ G.nonTrivialEdgeSet) :
    (G.weight e : ℕ) = 1 := by
  rw [mem_nonTrivialEdgeSet_iff] at h
  have hpos := (G.weight e).pos
  omega

/-- Over a commutative integral domain `R`, if `G : EdgeWeightedGraph (Fin 6)` has underlying graph
`SimpleGraph.cycleGraph 6` with non-trivially weighted edges precisely `{0, 1}`, `{2, 3}`, and
`{4, 5}` (and weight `1` on `{1, 2}`, `{3, 4}`, `{5, 0}`), then `G.edgeIdeal R` is normal. -/
theorem isNormalIdeal_edgeIdeal_of_cycleGraph_six_alternating
    {G : EdgeWeightedGraph (Fin 6)} (hG : G.graph = cycleGraph 6)
    (hnt : ∀ e : G.graph.edgeSet,
      e ∈ G.nonTrivialEdgeSet ↔ e.1 = s(0, 1) ∨ e.1 = s(2, 3) ∨ e.1 = s(4, 5)) :
    (G.edgeIdeal R).IsNormalIdeal := by
  classical
  have := Fintype.ofFinite G.graph.edgeSet
  set e : Fin 6 → G.graph.edgeSet := cycleEdge hG
  set w₀ : ℕ := (G.weight (e 0) : ℕ)
  set w₂ : ℕ := (G.weight (e 2) : ℕ)
  set w₄ : ℕ := (G.weight (e 4) : ℕ)
  have hw₀ : 2 ≤ w₀ := (hnt (e 0)).mpr (Or.inl rfl)
  have hw₂ : 2 ≤ w₂ := (hnt (e 2)).mpr (Or.inr (Or.inl rfl))
  have hw₄ : 2 ≤ w₄ := (hnt (e 4)).mpr (Or.inr (Or.inr rfl))
  have hw_odd : ∀ i : Fin 6, i = 1 ∨ i = 3 ∨ i = 5 → (G.weight (e i) : ℕ) = 1 := fun i hi ↦
    weight_eq_one_of_notMem_nonTrivialEdgeSet fun h ↦ by
      have hmem := (hnt (e i)).mp h
      rw [cycleEdge_val] at hmem
      rcases hi with rfl | rfl | rfl <;> exact absurd hmem (by decide)
  have hw₁ : (G.weight (e 1) : ℕ) = 1 := hw_odd 1 (Or.inl rfl)
  have hw₃ : (G.weight (e 3) : ℕ) = 1 := hw_odd 3 (Or.inr (Or.inl rfl))
  have hw₅ : (G.weight (e 5) : ℕ) = 1 := hw_odd 5 (Or.inr (Or.inr rfl))
  rw [Ideal.isNormalIdeal_iff]
  intro k _
  rw [G.isIntegrallyClosedIdeal_edgeIdeal_pow_iff_forall_monomial k]
  intro a ha
  obtain ⟨y, hy0, hyle, hysum⟩ :=
    (G.monomial_mem_integralClosureIdeal_edgeIdeal_pow_iff k a).mp ha
  have hysum' : (k : ℝ) ≤ y (e 0) + y (e 1) + y (e 2) + y (e 3) + y (e 4) + y (e 5) := by
    have hsum_eq : ∑ x : G.graph.edgeSet, y x = ∑ i : Fin 6, y (e i) :=
      (Fintype.sum_equiv (cycleEdgeEquiv hG) _ _ fun _ ↦ rfl).symm
    rw [hsum_eq, Fin.sum_univ_six] at hysum
    exact hysum
  have ha_v : ∀ v : Fin 6,
      ((G.weight (e (v - 1)) : ℕ) : ℝ) * y (e (v - 1)) +
        ((G.weight (e v) : ℕ) : ℝ) * y (e v) ≤ (a v : ℝ) := fun v ↦ by
    have hv := hyle v
    rwa [sum_edgeExponent_mul_cycleGraph hG y v] at hv
  have ha₀ : (w₀ : ℝ) * y (e 0) + y (e 5) ≤ (a 0 : ℝ) := by
    have h := ha_v 0
    change ((G.weight (e 5) : ℕ) : ℝ) * y (e 5) + ((G.weight (e 0) : ℕ) : ℝ) * y (e 0) ≤ a 0 at h
    rw [hw₅, Nat.cast_one, one_mul] at h
    linarith
  have ha₁ : (w₀ : ℝ) * y (e 0) + y (e 1) ≤ (a 1 : ℝ) := by
    have h := ha_v 1
    change ((G.weight (e 0) : ℕ) : ℝ) * y (e 0) + ((G.weight (e 1) : ℕ) : ℝ) * y (e 1) ≤ a 1 at h
    rw [hw₁, Nat.cast_one, one_mul] at h
    exact h
  have ha₂ : y (e 1) + (w₂ : ℝ) * y (e 2) ≤ (a 2 : ℝ) := by
    have h := ha_v 2
    change ((G.weight (e 1) : ℕ) : ℝ) * y (e 1) + ((G.weight (e 2) : ℕ) : ℝ) * y (e 2) ≤ a 2 at h
    rw [hw₁, Nat.cast_one, one_mul] at h
    exact h
  have ha₃ : (w₂ : ℝ) * y (e 2) + y (e 3) ≤ (a 3 : ℝ) := by
    have h := ha_v 3
    change ((G.weight (e 2) : ℕ) : ℝ) * y (e 2) + ((G.weight (e 3) : ℕ) : ℝ) * y (e 3) ≤ a 3 at h
    rw [hw₃, Nat.cast_one, one_mul] at h
    exact h
  have ha₄ : y (e 3) + (w₄ : ℝ) * y (e 4) ≤ (a 4 : ℝ) := by
    have h := ha_v 4
    change ((G.weight (e 3) : ℕ) : ℝ) * y (e 3) + ((G.weight (e 4) : ℕ) : ℝ) * y (e 4) ≤ a 4 at h
    rw [hw₃, Nat.cast_one, one_mul] at h
    exact h
  have ha₅ : (w₄ : ℝ) * y (e 4) + y (e 5) ≤ (a 5 : ℝ) := by
    have h := ha_v 5
    change ((G.weight (e 4) : ℕ) : ℝ) * y (e 4) + ((G.weight (e 5) : ℕ) : ℝ) * y (e 5) ≤ a 5 at h
    rw [hw₅, Nat.cast_one, one_mul] at h
    exact h
  obtain ⟨z₀, z₁, z₂, z₃, z₄, z₅, hzsum, hz0, hz1, hz2, hz3, hz4, hz5⟩ :=
    exists_nat_cycleSix_system hw₀ hw₂ hw₄ (hy0 (e 0)) (hy0 (e 1)) (hy0 (e 2))
      (hy0 (e 3)) (hy0 (e 4)) (hy0 (e 5)) hysum' ha₀ ha₁ ha₂ ha₃ ha₄ ha₅
  let zFin : Fin 6 → ℕ := fun i ↦
    match i.1 with
    | 0 => z₀
    | 1 => z₁
    | 2 => z₂
    | 3 => z₃
    | 4 => z₄
    | _ => z₅
  let z : G.graph.edgeSet → ℕ := fun x ↦ zFin ((cycleEdgeEquiv hG).symm x)
  have hz_e : ∀ i : Fin 6, z (e i) = zFin i := fun i ↦ by
    change zFin ((cycleEdgeEquiv hG).symm (cycleEdgeEquiv hG i)) = zFin i
    rw [Equiv.symm_apply_apply]
  rw [G.monomial_mem_edgeIdeal_pow_iff k a]
  refine ⟨z, fun v ↦ ?_, ?_⟩
  · have hsum_v := sum_edgeExponent_mul_cycleGraph (α := ℕ) hG z v
    simp only [Nat.cast_id] at hsum_v
    rw [hsum_v]
    fin_cases v
    · change (G.weight (e 5) : ℕ) * z (e 5) + (G.weight (e 0) : ℕ) * z (e 0) ≤ a 0
      rw [hw₅, one_mul, hz_e 5, hz_e 0]
      change z₅ + w₀ * z₀ ≤ a 0
      omega
    · change (G.weight (e 0) : ℕ) * z (e 0) + (G.weight (e 1) : ℕ) * z (e 1) ≤ a 1
      rw [hw₁, one_mul, hz_e 0, hz_e 1]
      exact hz1
    · change (G.weight (e 1) : ℕ) * z (e 1) + (G.weight (e 2) : ℕ) * z (e 2) ≤ a 2
      rw [hw₁, one_mul, hz_e 1, hz_e 2]
      exact hz2
    · change (G.weight (e 2) : ℕ) * z (e 2) + (G.weight (e 3) : ℕ) * z (e 3) ≤ a 3
      rw [hw₃, one_mul, hz_e 2, hz_e 3]
      exact hz3
    · change (G.weight (e 3) : ℕ) * z (e 3) + (G.weight (e 4) : ℕ) * z (e 4) ≤ a 4
      rw [hw₃, one_mul, hz_e 3, hz_e 4]
      exact hz4
    · change (G.weight (e 4) : ℕ) * z (e 4) + (G.weight (e 5) : ℕ) * z (e 5) ≤ a 5
      rw [hw₅, one_mul, hz_e 4, hz_e 5]
      exact hz5
  · have hsum_z : ∑ x : G.graph.edgeSet, z x = ∑ i : Fin 6, zFin i := by
      refine (Fintype.sum_equiv (cycleEdgeEquiv hG) zFin z fun i ↦ ?_).symm
      exact (hz_e i).symm
    rw [hsum_z, Fin.sum_univ_six]
    exact hzsum

/-- **Normality of integrally closed edge-weighted cycles with three non-trivial edges**:
over a commutative integral domain `R`, if `G : EdgeWeightedGraph (Fin n)` has underlying graph
`SimpleGraph.cycleGraph n` (`3 ≤ n`) with exactly `3` non-trivially weighted edges and
`G.edgeIdeal R` is integrally closed, then `G.edgeIdeal R` is normal. -/
theorem isNormalIdeal_edgeIdeal_of_cycleGraph_three_nonTrivial
    {n : ℕ} (hn : 3 ≤ n) {G : EdgeWeightedGraph (Fin n)} (hG : G.graph = cycleGraph n)
    (h3 : G.nonTrivialEdgeSet.ncard = 3) (hic : (G.edgeIdeal R).IsIntegrallyClosedIdeal) :
    (G.edgeIdeal R).IsNormalIdeal := by
  obtain ⟨_, H, hH, hnt, ⟨iso⟩⟩ :=
    eq_six_of_cycleGraph_nonTrivialEdgeSet_ncard_three hn hG h3 hic
  exact (iso.isNormalIdeal_iff R).mpr
    (isNormalIdeal_edgeIdeal_of_cycleGraph_six_alternating hH hnt)

end CycleSixNormality

end EdgeWeightedGraph

end SimpleGraph

end Papers.arxiv_2308_06016
