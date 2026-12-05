module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prativa Biswas, Mousumi Mandal, "A study of
   $v$-number for some monomial ideals", arXiv:2308.08604 (v1),
   https://arxiv.org/abs/2308.08604. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Papers.arxiv_2308_08604.Combinatorial

/-!
# $v$-Number of Paths and Cycles

Explicit formulas and structural properties for the combinatorial and algebraic $v$-numbers of path
graphs `SimpleGraph.pathGraph n` and cycle graphs `SimpleGraph.cycleGraph n` from Section 3 of
Biswas and Mandal (`arXiv:2308.08604v1`):

- explicit optimal stable sets `pathGraphWitness n` and the closed formula `vNumber_pathGraph` /
  `vNumber_pathGraph_edgeIdeal` for $v(P_n) = v(I(P_n))$ via edge-coverage counting;
- alternative optimal stable sets `pathGraphAltWitness n` for $n \not\equiv 1 \pmod{4}$ and
  boundary failure `pathGraphAltWitness_not_mem_graphVSet` for $n = 4t + 1 \ge 5$;
- endpoint exclusion `not_both_endpoints_mem_of_optimal_pathGraph` for optimal sets in
  $\mathcal{A}_{P_n}$;
- the cycle-path relation `vNumber_cycleGraph` / `vNumber_cycleGraph_edgeIdeal` showing
  $v(C_n) = v(I(C_n)) = v(P_{n-3}) + 1$ for all $n \ge 5$.

## Main declarations

- `pathGraphWitness`, `pathGraphWitness_mem_graphVSet`, `ncard_pathGraphWitness`,
  `vNumber_pathGraph`, `vNumber_pathGraph_edgeIdeal`: closed formula for the $v$-number of path
  graphs and their edge ideals.
- `pathGraphAltWitness`, `ncard_pathGraphAltWitness`, `pathGraphAltWitness_isIndepSet`,
  `pathGraphAltWitness_mem_graphVSet`, `pathGraphAltWitness_not_mem_graphVSet`: alternative
  optimal stable sets for paths.
- `not_both_endpoints_mem_of_optimal_pathGraph`: no element of $\mathcal{A}_{P_n}$ of minimum
  cardinality contains both endpoints of $P_n$.
- `vNumber_cycleGraph`, `vNumber_cycleGraph_edgeIdeal`: $v$-number of cycle graphs and their edge
  ideals for $n \ge 5$.

## Source correspondence

- `main.tex` Theorem 3.1 (`\label{a}`, lines 500–609):
  `pathGraphWitness`, `pathGraphWitness_mem_graphVSet`, `ncard_pathGraphWitness`,
  `vNumber_pathGraph`, `vNumber_pathGraph_edgeIdeal`.
- `main.tex` Remark 3.2 (lines 611–617): `pathGraphAltWitness`,
  `ncard_pathGraphAltWitness`, `pathGraphAltWitness_isIndepSet`,
  `pathGraphAltWitness_mem_graphVSet`, `pathGraphAltWitness_not_mem_graphVSet`.
- `main.tex` Lemma 3.3 (`\label{b}`, lines 620–648):
  `not_both_endpoints_mem_of_optimal_pathGraph`.
- `main.tex` Proposition 3.4 (`\label{c}`, lines 652–696):
  `vNumber_cycleGraph`, `vNumber_cycleGraph_edgeIdeal`.

## Formalization Notes

- In `main.tex` Remark 3.2 (line 613, `arXiv:2308.08604v1`), the
  alternative stable set $\{x_2, x_6, \dots, x_{4t-2}\}$ for $n = 4t + 1$ has open neighbor set
  $\{x_1, x_3, x_5, \dots, x_{4t-1}\}$, which does not cover the terminal edge
  $\{x_{4t}, x_{4t+1}\}$ when $t \ge 1$ ($n \ge 5$). Thus
  `pathGraphAltWitness n ∈ graphVSet (SimpleGraph.pathGraph n)` holds iff $n \not\equiv 1 \pmod 4$
  (or $n = 1$), as formalized in `pathGraphAltWitness_mem_graphVSet` and
  `pathGraphAltWitness_not_mem_graphVSet`.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2308_08604

/-! ### 1. General helpers for `graphVSet` and `graphVNumber` -/

section GraphVHelpers

variable {V W : Type*}

private lemma isMinimalVertexCover_openNeighborSet_of_isIndepSet {G : SimpleGraph V} {A : Set V}
    (hA : G.IsIndepSet A) (hcov : G.IsVertexCover (openNeighborSet G A)) :
    G.IsMinimalVertexCover (openNeighborSet G A) := by
  rw [SimpleGraph.isMinimalVertexCover_iff]
  refine ⟨hcov, fun D hD hDC x hxN ↦ ?_⟩
  rw [openNeighborSet_def, Set.mem_ofPred_eq] at hxN
  obtain ⟨a, haA, hadj⟩ := hxN
  rcases hD hadj with hxD | haD
  · exact hxD
  · exfalso
    have haN : a ∈ openNeighborSet G A := hDC haD
    rw [openNeighborSet_def, Set.mem_ofPred_eq] at haN
    obtain ⟨b, hbA, hadj2⟩ := haN
    exact hA haA hbA (G.ne_of_adj hadj2) hadj2

private lemma mem_graphVSet_of_isIndepSet_of_isVertexCover {G : SimpleGraph V} {A : Set V}
    (hA : G.IsIndepSet A) (hcov : G.IsVertexCover (openNeighborSet G A)) :
    A ∈ graphVSet G := by
  rw [graphVSet_def]
  exact ⟨hA, isMinimalVertexCover_openNeighborSet_of_isIndepSet hA hcov⟩

private lemma image_mem_graphVSet_iso {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {A : Set V} (hA : A ∈ graphVSet G) :
    e '' A ∈ graphVSet H := by
  rw [graphVSet_def] at hA
  have hind : H.IsIndepSet (e '' A) := by
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ hne hadj
    exact hA.1 hu hv (fun huv ↦ hne (congrArg e huv)) (e.map_rel_iff.mp hadj)
  have hN : openNeighborSet H (e '' A) = e '' openNeighborSet G A := by
    ext y
    simp only [openNeighborSet_def, Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨_, ⟨a, haA, rfl⟩, hadj⟩
      refine ⟨e.symm y, ⟨a, haA, ?_⟩, e.apply_symm_apply y⟩
      rw [← e.map_rel_iff, e.apply_symm_apply]
      exact hadj
    · rintro ⟨x, ⟨a, haA, hadj⟩, rfl⟩
      exact ⟨e a, ⟨a, haA, rfl⟩, e.map_rel_iff.mpr hadj⟩
  have hcov : H.IsVertexCover (openNeighborSet H (e '' A)) := by
    rw [hN]
    exact (SimpleGraph.isVertexCover_image_iso e).mpr hA.2.isVertexCover
  exact mem_graphVSet_of_isIndepSet_of_isVertexCover hind hcov

private lemma graphVNumber_le_ncard_of_mem {G : SimpleGraph V} {A : Set V}
    (hA : A ∈ graphVSet G) :
    graphVNumber G ≤ A.ncard := by
  rw [graphVNumber_def]
  exact Nat.sInf_le ⟨A, hA, rfl⟩

private lemma le_graphVNumber_of_forall [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hk : ∀ A ∈ graphVSet G, k ≤ A.ncard) :
    k ≤ graphVNumber G := by
  obtain ⟨A, hA, hopt⟩ := exists_optimal_indepSet_of_graphVNumber G
  rw [← hopt]
  exact hk A hA

private lemma finset_card_triple_le {α : Type*} [DecidableEq α] (a b c : α) :
    ({a, b, c} : Finset α).card ≤ 3 :=
  (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two 1)

end GraphVHelpers

/-! ### 2. $v$-Number of path graphs -/

section PathGraph

private lemma isVertexCover_pathGraph_iff {n : ℕ} {C : Set (Fin n)} :
    (SimpleGraph.pathGraph n).IsVertexCover C ↔
      ∀ (k : ℕ) (hk : k + 1 < n), ⟨k, by omega⟩ ∈ C ∨ ⟨k + 1, hk⟩ ∈ C := by
  constructor
  · intro h k hk
    exact h (SimpleGraph.pathGraph_adj.mpr (Or.inl rfl))
  · intro h u v hadj
    rw [SimpleGraph.pathGraph_adj] at hadj
    rcases hadj with h1 | h2
    · exact (h u.val (by omega)).imp (fun hx ↦ (Fin.ext rfl : (⟨u.val, _⟩ : Fin n) = u) ▸ hx)
        (fun hx ↦ (Fin.ext h1 : (⟨u.val + 1, _⟩ : Fin n) = v) ▸ hx)
    · exact (h v.val (by omega)).symm.imp
        (fun hx ↦ (Fin.ext h2 : (⟨v.val + 1, _⟩ : Fin n) = u) ▸ hx)
        (fun hx ↦ (Fin.ext rfl : (⟨v.val, _⟩ : Fin n) = v) ▸ hx)

private lemma isIndepSet_pathGraph_mod_four (n r : ℕ) :
    (SimpleGraph.pathGraph n).IsIndepSet {i : Fin n | i.val % 4 = r} := by
  intro u hu v hv _ hadj
  simp only [Set.mem_ofPred_eq] at hu hv
  rw [SimpleGraph.pathGraph_adj] at hadj
  omega

private lemma ncard_fin_mod_four (n m r : ℕ) (hr : r < 4)
    (hiff : ∀ k : ℕ, 4 * k + r < n ↔ k < m) :
    ({i : Fin n | i.val % 4 = r} : Set (Fin n)).ncard = m := by
  let f : Fin m → Fin n := fun k ↦ ⟨4 * k.val + r, (hiff k.val).mpr k.isLt⟩
  have hinj : Function.Injective f := fun a b hab ↦ by
    ext; have := congrArg Fin.val hab; dsimp [f] at this; omega
  have himg : f '' Set.univ = {i : Fin n | i.val % 4 = r} := by
    ext i
    simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_ofPred_eq]
    refine ⟨?_, fun hi ↦ ?_⟩
    · rintro ⟨k, rfl⟩
      have hk := (hiff k.val).mpr k.isLt
      dsimp [f]
      omega
    · have hi_lt := i.isLt
      refine ⟨⟨i.val / 4, (hiff (i.val / 4)).mp (by omega)⟩, Fin.ext ?_⟩
      dsimp [f]
      omega
  rw [← himg, Set.ncard_image_of_injective _ hinj, Set.ncard_univ, Nat.card_eq_fintype_card,
    Fintype.card_fin]

/-- Explicit optimal independent witness in `\mathcal{A}_{P_n}` for the path graph on `n`
vertices: `{i | i ≡ 2 (mod 4)}` when `n ≡ 0, 1 (mod 4)`, and `{i | i ≡ 1 (mod 4)}` when
`n ≡ 2, 3 (mod 4)`. -/
def pathGraphWitness (n : ℕ) : Set (Fin n) :=
  if n % 4 = 0 ∨ n % 4 = 1 then {i : Fin n | i.val % 4 = 2}
  else {i : Fin n | i.val % 4 = 1}

/-- The witness `pathGraphWitness n` is an independent set of `SimpleGraph.pathGraph n` whose open
neighbor set is a minimal vertex cover. -/
theorem pathGraphWitness_mem_graphVSet (n : ℕ) :
    pathGraphWitness n ∈ graphVSet (SimpleGraph.pathGraph n) := by
  by_cases hn : n % 4 = 0 ∨ n % 4 = 1
  · have hind : (SimpleGraph.pathGraph n).IsIndepSet (pathGraphWitness n) := by
      simpa only [pathGraphWitness, hn, ↓reduceIte] using isIndepSet_pathGraph_mod_four n 2
    have hcov : (SimpleGraph.pathGraph n).IsVertexCover
        (openNeighborSet (SimpleGraph.pathGraph n) (pathGraphWitness n)) := by
      rw [isVertexCover_pathGraph_iff]
      intro k hk
      simp only [openNeighborSet_def, pathGraphWitness, hn, ↓reduceIte, Set.mem_ofPred_eq,
        SimpleGraph.pathGraph_adj]
      have hmod : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
      rcases hmod with h0 | h1 | h2 | h3
      · have := hn
        refine Or.inr ⟨⟨k + 2, by omega⟩, by dsimp; omega, Or.inl rfl⟩
      · refine Or.inl ⟨⟨k + 1, hk⟩, by dsimp; omega, Or.inl rfl⟩
      · refine Or.inr ⟨⟨k, by omega⟩, by dsimp; omega, Or.inr rfl⟩
      · refine Or.inl ⟨⟨k - 1, by omega⟩, by dsimp; omega, Or.inr (by dsimp; omega)⟩
    exact mem_graphVSet_of_isIndepSet_of_isVertexCover hind hcov
  · have hind : (SimpleGraph.pathGraph n).IsIndepSet (pathGraphWitness n) := by
      simpa only [pathGraphWitness, hn, ↓reduceIte] using isIndepSet_pathGraph_mod_four n 1
    have hcov : (SimpleGraph.pathGraph n).IsVertexCover
        (openNeighborSet (SimpleGraph.pathGraph n) (pathGraphWitness n)) := by
      rw [isVertexCover_pathGraph_iff]
      intro k hk
      simp only [openNeighborSet_def, pathGraphWitness, hn, ↓reduceIte, Set.mem_ofPred_eq,
        SimpleGraph.pathGraph_adj]
      have hmod : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
      rcases hmod with h0 | h1 | h2 | h3
      · refine Or.inl ⟨⟨k + 1, hk⟩, by dsimp; omega, Or.inl rfl⟩
      · refine Or.inr ⟨⟨k, by omega⟩, by dsimp; omega, Or.inr rfl⟩
      · refine Or.inl ⟨⟨k - 1, by omega⟩, by dsimp; omega, Or.inr (by dsimp; omega)⟩
      · have := hn
        refine Or.inr ⟨⟨k + 2, by omega⟩, by dsimp; omega, Or.inl rfl⟩
    exact mem_graphVSet_of_isIndepSet_of_isVertexCover hind hcov

/-- Cardinality of `pathGraphWitness n`: `⌊n / 4⌋` when `n ≡ 0, 1 (mod 4)` and `⌊n / 4⌋ + 1` when
`n ≡ 2, 3 (mod 4)`. -/
theorem ncard_pathGraphWitness (n : ℕ) :
    (pathGraphWitness n).ncard = if n % 4 = 0 ∨ n % 4 = 1 then n / 4 else n / 4 + 1 := by
  by_cases hn : n % 4 = 0 ∨ n % 4 = 1
  · simp only [pathGraphWitness, hn, ↓reduceIte]
    exact ncard_fin_mod_four n (n / 4) 2 (by decide)
      (fun k ↦ by rcases hn with h0 | h1 <;> omega)
  · simp only [pathGraphWitness, hn, ↓reduceIte]
    exact ncard_fin_mod_four n (n / 4 + 1) 1 (by decide) (fun k ↦ by omega)

private def pathCoveredEdges (n : ℕ) (a : Fin n) : Finset ℕ :=
  (Finset.range (n - 1)).filter fun e ↦
    e + 2 = a.val ∨ e + 1 = a.val ∨ e = a.val ∨ a.val + 1 = e

private lemma pathCoveredEdges_card_le_four (n : ℕ) (a : Fin n) :
    (pathCoveredEdges n a).card ≤ 4 := by
  have hsub : pathCoveredEdges n a ⊆ {a.val - 2, a.val - 1, a.val, a.val + 1} := by
    intro e he
    simp only [pathCoveredEdges, Finset.mem_filter, Finset.mem_range, Finset.mem_insert,
      Finset.mem_singleton] at he ⊢
    omega
  exact (Finset.card_le_card hsub).trans
    ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right (finset_card_triple_le _ _ _) 1))

private lemma pathCoveredEdges_card_le_three_of_near_endpoint {n : ℕ} (a : Fin n)
    (ha : a.val ≤ 1 ∨ n - 2 ≤ a.val) :
    (pathCoveredEdges n a).card ≤ 3 := by
  rcases ha with hleft | hright
  · have hsub : pathCoveredEdges n a ⊆ {0, 1, 2} := by
      intro e he
      simp only [pathCoveredEdges, Finset.mem_filter, Finset.mem_range, Finset.mem_insert,
        Finset.mem_singleton] at he ⊢
      omega
    exact (Finset.card_le_card hsub).trans (finset_card_triple_le _ _ _)
  · have hsub : pathCoveredEdges n a ⊆ {a.val - 2, a.val - 1, a.val} := by
      intro e he
      simp only [pathCoveredEdges, Finset.mem_filter, Finset.mem_range, Finset.mem_insert,
        Finset.mem_singleton] at he ⊢
      omega
    exact (Finset.card_le_card hsub).trans (finset_card_triple_le _ _ _)

private lemma range_sub_one_subset_biUnion_pathCoveredEdges {n : ℕ} {A : Set (Fin n)}
    (hcov : (SimpleGraph.pathGraph n).IsVertexCover
      (openNeighborSet (SimpleGraph.pathGraph n) A)) :
    Finset.range (n - 1) ⊆ (Set.toFinite A).toFinset.biUnion (pathCoveredEdges n) := by
  intro e he
  rw [Finset.mem_range] at he
  rw [Finset.mem_biUnion]
  rcases (isVertexCover_pathGraph_iff.mp hcov) e (by omega) with ⟨a, haA, hadj⟩ | ⟨a, haA, hadj⟩
  · rw [SimpleGraph.pathGraph_adj] at hadj
    refine ⟨a, (Set.Finite.mem_toFinset _).mpr haA, ?_⟩
    simp only [pathCoveredEdges, Finset.mem_filter, Finset.mem_range]
    dsimp at hadj
    omega
  · rw [SimpleGraph.pathGraph_adj] at hadj
    refine ⟨a, (Set.Finite.mem_toFinset _).mpr haA, ?_⟩
    simp only [pathCoveredEdges, Finset.mem_filter, Finset.mem_range]
    dsimp at hadj
    omega

private lemma pathGraph_lower_bound {n : ℕ} {A : Set (Fin n)}
    (hcov : (SimpleGraph.pathGraph n).IsVertexCover
      (openNeighborSet (SimpleGraph.pathGraph n) A)) :
    (if n % 4 = 0 ∨ n % 4 = 1 then n / 4 else n / 4 + 1) ≤ A.ncard := by
  let Af : Finset (Fin n) := (Set.toFinite A).toFinset
  have hcard : Af.card = A.ncard := by
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
  have hmem_biUnion : Finset.range (n - 1) ⊆ Af.biUnion (pathCoveredEdges n) :=
    range_sub_one_subset_biUnion_pathCoveredEdges hcov
  have hsum : n - 1 ≤ ∑ a ∈ Af, (pathCoveredEdges n a).card := by
    calc n - 1
        = (Finset.range (n - 1)).card := (Finset.card_range _).symm
      _ ≤ (Af.biUnion (pathCoveredEdges n)).card := Finset.card_le_card hmem_biUnion
      _ ≤ ∑ a ∈ Af, (pathCoveredEdges n a).card := Finset.card_biUnion_le
  have hfour : n - 1 ≤ 4 * A.ncard := by
    calc n - 1
        ≤ ∑ a ∈ Af, (pathCoveredEdges n a).card := hsum
      _ ≤ ∑ _a ∈ Af, 4 := Finset.sum_le_sum fun a _ ↦ pathCoveredEdges_card_le_four n a
      _ = 4 * A.ncard := by simp [Af, hcard, Nat.mul_comm]
  by_cases hmod2 : n % 4 = 2
  · have hcond : ¬ (n % 4 = 0 ∨ n % 4 = 1) := by omega
    simp only [hcond, ↓reduceIte]
    by_contra! hlt
    have hle_t : Af.card ≤ n / 4 := by omega
    by_cases hnear : ∃ a ∈ Af, a.val ≤ 1 ∨ n - 2 ≤ a.val
    · obtain ⟨a, haAf, ha_near⟩ := hnear
      have herase := Finset.add_sum_erase Af (fun x ↦ (pathCoveredEdges n x).card) haAf
      have hrest : ∑ x ∈ Af.erase a, (pathCoveredEdges n x).card ≤ 4 * (Af.card - 1) := by
        calc ∑ x ∈ Af.erase a, (pathCoveredEdges n x).card
            ≤ ∑ _x ∈ Af.erase a, 4 :=
              Finset.sum_le_sum fun x _ ↦ pathCoveredEdges_card_le_four n x
          _ = 4 * (Af.card - 1) := by
              rw [Finset.sum_const, Finset.card_erase_of_mem haAf, smul_eq_mul, Nat.mul_comm]
      have ha3 := pathCoveredEdges_card_le_three_of_near_endpoint a ha_near
      have hpos_card : 1 ≤ Af.card := Finset.card_pos.mpr ⟨a, haAf⟩
      omega
    · push Not at hnear
      have edge_cov : ∀ e < n - 1, ∃ w ∈ Af, e ∈ pathCoveredEdges n w := fun e he ↦
        Finset.mem_biUnion.mp (hmem_biUnion (Finset.mem_range.mpr he))
      have hu_mem : ⟨2, by omega⟩ ∈ Af := by
        obtain ⟨u, huAf, h0u⟩ := edge_cov 0 (by omega)
        have hu_int := hnear u huAf
        simp only [pathCoveredEdges, Finset.mem_filter, Finset.mem_range] at h0u
        have hu2 : u = ⟨2, by omega⟩ := Fin.ext (by omega)
        rwa [← hu2]
      have hv_mem : ⟨n - 3, by omega⟩ ∈ Af := by
        obtain ⟨v, hvAf, hlastv⟩ := edge_cov (n - 2) (by omega)
        have hv_int := hnear v hvAf
        simp only [pathCoveredEdges, Finset.mem_filter, Finset.mem_range] at hlastv
        have hv3 : v = ⟨n - 3, by omega⟩ := Fin.ext (by omega)
        rwa [← hv3]
      by_cases hn6 : n < 10
      · have huv_ne : (⟨2, by omega⟩ : Fin n) ≠ ⟨n - 3, by omega⟩ := fun heq ↦ by
          have := congrArg Fin.val heq; dsimp at this; omega
        have hpair : ({⟨2, by omega⟩, ⟨n - 3, by omega⟩} : Finset (Fin n)) ⊆ Af := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have h2 : 2 ≤ Af.card := by
          simpa [Finset.card_pair huv_ne] using Finset.card_le_card hpair
        omega
      · let u : Fin n := ⟨2, by omega⟩
        let v : Fin n := ⟨n - 3, by omega⟩
        have huv_ne : u ≠ v := fun heq ↦ by
          have := congrArg Fin.val heq; dsimp [u, v] at this; omega
        let R := (Finset.range (n - 1)) \ (pathCoveredEdges n u ∪ pathCoveredEdges n v)
        have hR_sub : R ⊆ ((Af.erase u).erase v).biUnion (pathCoveredEdges n) := by
          intro e he
          simp only [R, Finset.mem_sdiff, Finset.mem_union] at he
          obtain ⟨w, hwAf, hew⟩ := Finset.mem_biUnion.mp (hmem_biUnion he.1)
          rw [Finset.mem_biUnion]
          refine ⟨w, Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hwAf⟩⟩, hew⟩
          · rintro rfl; exact he.2 (Or.inr hew)
          · rintro rfl; exact he.2 (Or.inl hew)
        have hR_card_upper : R.card ≤ 4 * (Af.card - 2) := by
          calc R.card
              ≤ (((Af.erase u).erase v).biUnion (pathCoveredEdges n)).card :=
                Finset.card_le_card hR_sub
            _ ≤ ∑ w ∈ (Af.erase u).erase v, (pathCoveredEdges n w).card :=
                Finset.card_biUnion_le
            _ ≤ ∑ _w ∈ (Af.erase u).erase v, 4 :=
                Finset.sum_le_sum fun w _ ↦ pathCoveredEdges_card_le_four n w
            _ = 4 * (Af.card - 2) := by
                have hv_er : v ∈ Af.erase u := Finset.mem_erase.mpr ⟨huv_ne.symm, hv_mem⟩
                rw [Finset.sum_const, Finset.card_erase_of_mem hv_er,
                  Finset.card_erase_of_mem hu_mem, smul_eq_mul]; omega
        have hR_card_lower : n - 9 ≤ R.card := by
          have hunion_le : (pathCoveredEdges n u ∪ pathCoveredEdges n v).card ≤ 8 :=
            (Finset.card_union_le _ _).trans
              (Nat.add_le_add (pathCoveredEdges_card_le_four n u)
                (pathCoveredEdges_card_le_four n v))
          have hsub_le := Finset.le_card_sdiff (pathCoveredEdges n u ∪ pathCoveredEdges n v)
            (Finset.range (n - 1))
          rw [Finset.card_range] at hsub_le; omega
        omega
  · split_ifs with hn01 <;> omega

/-- The combinatorial $v$-number of the path graph `SimpleGraph.pathGraph n` equals `⌊n / 4⌋`
when `n ≡ 0, 1 (mod 4)` and `⌊n / 4⌋ + 1` when `n ≡ 2, 3 (mod 4)`. -/
theorem vNumber_pathGraph (n : ℕ) :
    graphVNumber (SimpleGraph.pathGraph n) =
      if n % 4 = 0 ∨ n % 4 = 1 then n / 4 else n / 4 + 1 := by
  apply le_antisymm
  · rw [← ncard_pathGraphWitness n]
    exact graphVNumber_le_ncard_of_mem (pathGraphWitness_mem_graphVSet n)
  · exact le_graphVNumber_of_forall fun A hA ↦ pathGraph_lower_bound hA.2.isVertexCover

/-- Over any field `K`, the $v$-number of the edge ideal of `SimpleGraph.pathGraph n` equals
`⌊n / 4⌋` when `n ≡ 0, 1 (mod 4)` and `⌊n / 4⌋ + 1` when `n ≡ 2, 3 (mod 4)`. -/
theorem vNumber_pathGraph_edgeIdeal (K : Type*) [Field K] (n : ℕ) :
    vNumber ((SimpleGraph.pathGraph n).edgeIdeal K) =
      if n % 4 = 0 ∨ n % 4 = 1 then n / 4 else n / 4 + 1 := by
  rw [vNumber_simpleGraph_edgeIdeal_eq_graphVNumber, vNumber_pathGraph]

end PathGraph

/-! ### 3. Alternative optimal stable sets for paths -/

section PathGraphAlt

/-- Alternative stable set witness for `SimpleGraph.pathGraph n`: `{i | i ≡ 1 (mod 4) ∧ i + 2 < n}`
when `n ≡ 0, 1 (mod 4)`, and `{i | i ≡ 0 (mod 4)}` when `n ≡ 2, 3 (mod 4)`. -/
def pathGraphAltWitness (n : ℕ) : Set (Fin n) :=
  if n % 4 = 0 ∨ n % 4 = 1 then {i : Fin n | i.val % 4 = 1 ∧ i.val + 2 < n}
  else {i : Fin n | i.val % 4 = 0}

/-- Cardinality of `pathGraphAltWitness n`: `⌊n / 4⌋` when `n ≡ 0, 1 (mod 4)` and `⌊n / 4⌋ + 1`
when `n ≡ 2, 3 (mod 4)`. -/
theorem ncard_pathGraphAltWitness (n : ℕ) :
    (pathGraphAltWitness n).ncard = if n % 4 = 0 ∨ n % 4 = 1 then n / 4 else n / 4 + 1 := by
  by_cases hn : n % 4 = 0 ∨ n % 4 = 1
  · have heq : pathGraphAltWitness n = {i : Fin n | i.val % 4 = 1} := by
      ext i
      have hi := i.isLt
      simp only [pathGraphAltWitness, hn, ↓reduceIte, Set.mem_ofPred_eq]
      rcases hn with h0 | h1 <;> omega
    rw [heq]
    simp only [hn, ↓reduceIte]
    exact ncard_fin_mod_four n (n / 4) 1 (by decide) fun k ↦
      ⟨fun h ↦ by rcases hn with h0 | h1 <;> omega, fun h ↦ by rcases hn with h0 | h1 <;> omega⟩
  · simp only [pathGraphAltWitness, hn, ↓reduceIte]
    exact ncard_fin_mod_four n (n / 4 + 1) 0 (by decide) fun k ↦
      ⟨fun h ↦ by omega, fun h ↦ by omega⟩

/-- For every `n`, `pathGraphAltWitness n` is an independent set of `SimpleGraph.pathGraph n`. -/
theorem pathGraphAltWitness_isIndepSet (n : ℕ) :
    (SimpleGraph.pathGraph n).IsIndepSet (pathGraphAltWitness n) := by
  by_cases hn : n % 4 = 0 ∨ n % 4 = 1
  · intro u hu v hv _ hadj
    simp only [pathGraphAltWitness, hn, ↓reduceIte, Set.mem_ofPred_eq] at hu hv
    rw [SimpleGraph.pathGraph_adj] at hadj
    omega
  · simpa only [pathGraphAltWitness, hn, ↓reduceIte] using isIndepSet_pathGraph_mod_four n 0

/-- Whenever `n % 4 ≠ 1`, `pathGraphAltWitness n` belongs to
`graphVSet (SimpleGraph.pathGraph n)`. -/
theorem pathGraphAltWitness_mem_graphVSet {n : ℕ} (hn : n % 4 ≠ 1) :
    pathGraphAltWitness n ∈ graphVSet (SimpleGraph.pathGraph n) := by
  by_cases hn0 : n % 4 = 0
  · have hcond : n % 4 = 0 ∨ n % 4 = 1 := Or.inl hn0
    have hcov : (SimpleGraph.pathGraph n).IsVertexCover
        (openNeighborSet (SimpleGraph.pathGraph n) (pathGraphAltWitness n)) := by
      rw [isVertexCover_pathGraph_iff]
      intro k hk
      simp only [openNeighborSet_def, pathGraphAltWitness, hcond, ↓reduceIte, Set.mem_ofPred_eq,
        SimpleGraph.pathGraph_adj]
      have hmod : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
      rcases hmod with h0 | h1 | h2 | h3
      · refine Or.inl ⟨⟨k + 1, hk⟩,
          ⟨by dsimp; omega, by dsimp; have := hn0; have := h0; omega⟩, Or.inl rfl⟩
      · refine Or.inr ⟨⟨k, by omega⟩, ⟨by dsimp; omega, by dsimp; omega⟩, Or.inr rfl⟩
      · refine Or.inl ⟨⟨k - 1, by omega⟩, ⟨by dsimp; omega, by dsimp; omega⟩,
          Or.inr (by dsimp; omega)⟩
      · refine Or.inr ⟨⟨k + 2, by have := hn0; have := h3; omega⟩,
          ⟨by dsimp; omega, by dsimp; have := hn0; have := h3; omega⟩, Or.inl rfl⟩
    exact mem_graphVSet_of_isIndepSet_of_isVertexCover (pathGraphAltWitness_isIndepSet n) hcov
  · have hcond : ¬ (n % 4 = 0 ∨ n % 4 = 1) := by omega
    have hcov : (SimpleGraph.pathGraph n).IsVertexCover
        (openNeighborSet (SimpleGraph.pathGraph n) (pathGraphAltWitness n)) := by
      rw [isVertexCover_pathGraph_iff]
      intro k hk
      simp only [openNeighborSet_def, pathGraphAltWitness, hcond, ↓reduceIte, Set.mem_ofPred_eq,
        SimpleGraph.pathGraph_adj]
      have hmod : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
      rcases hmod with h0 | h1 | h2 | h3
      · refine Or.inr ⟨⟨k, by omega⟩, by dsimp; omega, Or.inr rfl⟩
      · refine Or.inl ⟨⟨k - 1, by omega⟩, by dsimp; omega, Or.inr (by dsimp; omega)⟩
      · have := hcond
        refine Or.inr ⟨⟨k + 2, by omega⟩, by dsimp; omega, Or.inl rfl⟩
      · refine Or.inl ⟨⟨k + 1, hk⟩, by dsimp; omega, Or.inl rfl⟩
    exact mem_graphVSet_of_isIndepSet_of_isVertexCover (pathGraphAltWitness_isIndepSet n) hcov

/-- When `5 ≤ n` and `n % 4 = 1`, `pathGraphAltWitness n` fails to cover the final edge
`{n - 2, n - 1}` of `SimpleGraph.pathGraph n` and therefore does not belong to
`graphVSet (SimpleGraph.pathGraph n)`. -/
theorem pathGraphAltWitness_not_mem_graphVSet {n : ℕ} (hn5 : 5 ≤ n) (hn1 : n % 4 = 1) :
    pathGraphAltWitness n ∉ graphVSet (SimpleGraph.pathGraph n) := by
  intro hmem
  rw [graphVSet_def] at hmem
  have hadj : (SimpleGraph.pathGraph n).Adj ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩ :=
    SimpleGraph.pathGraph_adj.mpr (Or.inl (by dsimp; omega))
  have hcond : n % 4 = 0 ∨ n % 4 = 1 := Or.inr hn1
  rcases hmem.2.isVertexCover hadj with ⟨a, ha, hadj2⟩ | ⟨a, ha, hadj2⟩
  · simp only [pathGraphAltWitness, hcond, ↓reduceIte, Set.mem_ofPred_eq] at ha
    rw [SimpleGraph.pathGraph_adj] at hadj2
    dsimp at hadj2
    omega
  · simp only [pathGraphAltWitness, hcond, ↓reduceIte, Set.mem_ofPred_eq] at ha
    rw [SimpleGraph.pathGraph_adj] at hadj2
    dsimp at hadj2
    omega

end PathGraphAlt

/-! ### 4. Endpoint exclusion for optimal sets of paths -/

section PathEndpointExclusion

/-- No minimum-cardinality set `A ∈ graphVSet (SimpleGraph.pathGraph n)` contains both endpoints
`0` and `n - 1` of the path graph. -/
theorem not_both_endpoints_mem_of_optimal_pathGraph {n : ℕ} (hn : 0 < n) {A : Set (Fin n)}
    (hA : A ∈ graphVSet (SimpleGraph.pathGraph n))
    (hopt : A.ncard = graphVNumber (SimpleGraph.pathGraph n)) :
    ¬ (⟨0, hn⟩ ∈ A ∧ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ ∈ A) := by
  rintro ⟨h0, hlast⟩
  rw [graphVSet_def] at hA
  by_cases hn1 : n = 1
  · subst hn1
    have hv0 : graphVNumber (SimpleGraph.pathGraph 1) = 0 := by simp [vNumber_pathGraph]
    have hA_empty : A = ∅ := (Set.ncard_eq_zero (Set.toFinite A)).mp (hopt.trans hv0)
    rw [hA_empty] at h0
    exact h0
  by_cases hn2 : n = 2
  · subst hn2
    have hne : (⟨0, hn⟩ : Fin 2) ≠ ⟨1, by omega⟩ := fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega
    exact hA.1 h0 hlast hne (SimpleGraph.pathGraph_adj.mpr (Or.inl rfl))
  by_cases hn3 : n = 3
  · subst hn3
    have hne : (⟨0, hn⟩ : Fin 3) ≠ ⟨2, by omega⟩ := fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega
    have hpair : ({⟨0, hn⟩, ⟨2, by omega⟩} : Set (Fin 3)) ⊆ A := by
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl <;> assumption
    have h2 : 2 ≤ A.ncard := by
      rw [← Set.ncard_pair hne]
      exact Set.ncard_le_ncard hpair (Set.toFinite A)
    have hv1 : graphVNumber (SimpleGraph.pathGraph 3) = 1 := by simp [vNumber_pathGraph]
    omega
  have h1_not : (⟨1, by omega⟩ : Fin n) ∉ A := fun h1 ↦
    hA.1 h0 h1 (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
      (SimpleGraph.pathGraph_adj.mpr (Or.inl rfl))
  have hn2_not : (⟨n - 2, by omega⟩ : Fin n) ∉ A := fun hn2_mem ↦
    hA.1 hn2_mem hlast (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
      (SimpleGraph.pathGraph_adj.mpr (Or.inl (by dsimp; omega)))
  let shiftTwo : Fin (n - 4) → Fin n := fun i ↦ ⟨i.val + 2, by omega⟩
  have hinj : Function.Injective shiftTwo := fun a b hab ↦ by
    ext; have := congrArg Fin.val hab; dsimp [shiftTwo] at this; omega
  let B : Set (Fin (n - 4)) := shiftTwo ⁻¹' A
  have hA_eq : A = insert ⟨0, hn⟩ (insert ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ (shiftTwo '' B)) := by
    ext x
    simp only [Set.mem_insert_iff, Set.mem_image, Set.mem_preimage, B]
    refine ⟨fun hxA ↦ ?_, ?_⟩
    · by_cases hx0 : x = ⟨0, hn⟩
      · exact Or.inl hx0
      by_cases hxlast : x = ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
      · exact Or.inr (Or.inl hxlast)
      have hx_val0 : x.val ≠ 0 := fun h ↦ hx0 (Fin.ext h)
      have hx_vallast : x.val ≠ n - 1 := fun h ↦ hxlast (Fin.ext h)
      have hx_val1 : x.val ≠ 1 := fun h ↦ h1_not ((Fin.ext h : x = ⟨1, by omega⟩) ▸ hxA)
      have hx_valn2 : x.val ≠ n - 2 :=
        fun h ↦ hn2_not ((Fin.ext h : x = ⟨n - 2, by omega⟩) ▸ hxA)
      refine Or.inr (Or.inr ⟨⟨x.val - 2, by omega⟩, ?_, Fin.ext (by dsimp [shiftTwo]; omega)⟩)
      have hxeq : shiftTwo ⟨x.val - 2, by omega⟩ = x := Fin.ext (by dsimp [shiftTwo]; omega)
      rwa [hxeq]
    · rintro (rfl | rfl | ⟨i, hiA, rfl⟩) <;> assumption
  have h0_not_mem : (⟨0, hn⟩ : Fin n) ∉
      insert ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ (shiftTwo '' B) := by
    simp only [Set.mem_insert_iff, Set.mem_image, not_or]
    refine ⟨fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega, ?_⟩
    rintro ⟨i, _, hi⟩
    have := congrArg Fin.val hi; dsimp [shiftTwo] at this; omega
  have hlast_not_mem : (⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ : Fin n) ∉ shiftTwo '' B := by
    rintro ⟨i, _, hi⟩
    have := congrArg Fin.val hi; dsimp [shiftTwo] at this; omega
  have hcard_A : A.ncard = B.ncard + 2 := by
    rw [hA_eq, Set.ncard_insert_of_notMem h0_not_mem (Set.toFinite _),
      Set.ncard_insert_of_notMem hlast_not_mem (Set.toFinite _),
      Set.ncard_image_of_injective _ hinj]
  have hB_indep : (SimpleGraph.pathGraph (n - 4)).IsIndepSet B := by
    intro i hi j hj hij hadj
    apply hA.1 hi hj (fun h ↦ hij (hinj h))
    rw [SimpleGraph.pathGraph_adj] at hadj ⊢
    dsimp [shiftTwo]; omega
  have hB_cov : (SimpleGraph.pathGraph (n - 4)).IsVertexCover
      (openNeighborSet (SimpleGraph.pathGraph (n - 4)) B) := by
    rw [isVertexCover_pathGraph_iff]
    intro k hk
    have lift_mem : ∀ {x a : Fin n}, a ∈ A → (SimpleGraph.pathGraph n).Adj x a →
        ∀ (hx2 : 2 ≤ x.val) (hxn3 : x.val ≤ n - 3),
        ∃ b ∈ B, (SimpleGraph.pathGraph (n - 4)).Adj ⟨x.val - 2, by omega⟩ b := by
      intro x a haA hadj hx2 hxn3
      have ha := a.isLt
      have hn4 : 4 ≤ n := by omega
      rw [SimpleGraph.pathGraph_adj] at hadj
      have ha_ne0 : a.val ≠ 0 := by omega
      have ha_nelast : a.val ≠ n - 1 := by omega
      have ha_ne1 : a.val ≠ 1 := fun h ↦ h1_not ((Fin.ext h : a = ⟨1, by omega⟩) ▸ haA)
      have ha_nen2 : a.val ≠ n - 2 :=
        fun h ↦ hn2_not ((Fin.ext h : a = ⟨n - 2, by omega⟩) ▸ haA)
      let b : Fin (n - 4) := ⟨a.val - 2, by omega⟩
      have hbB : b ∈ B := by
        change shiftTwo b ∈ A
        have : shiftTwo b = a := Fin.ext (by dsimp [shiftTwo, b]; omega)
        rwa [this]
      exact ⟨b, hbB, SimpleGraph.pathGraph_adj.mpr (by dsimp [b]; omega)⟩
    rcases (isVertexCover_pathGraph_iff.mp hA.2.isVertexCover) (k + 2) (by omega) with
      ⟨a, haA, hadj⟩ | ⟨a, haA, hadj⟩
    · exact Or.inl (lift_mem haA hadj (by dsimp; omega) (by dsimp; omega))
    · obtain ⟨b, hbB, hadjb⟩ := lift_mem haA hadj (by dsimp; omega) (by dsimp; omega)
      have heq : (⟨k + 3 - 2, by omega⟩ : Fin (n - 4)) = ⟨k + 1, hk⟩ := Fin.ext (by dsimp; omega)
      exact Or.inr ⟨b, hbB, heq ▸ hadjb⟩
  have hB_le : graphVNumber (SimpleGraph.pathGraph (n - 4)) ≤ B.ncard :=
    graphVNumber_le_ncard_of_mem (mem_graphVSet_of_isIndepSet_of_isVertexCover hB_indep hB_cov)
  have hv_n := vNumber_pathGraph n
  have hv_n4 := vNumber_pathGraph (n - 4)
  split_ifs at hv_n hv_n4 <;> omega

end PathEndpointExclusion

/-! ### 5. $v$-Number of cycle graphs -/

section CycleGraph

private lemma fin_sub_val_of_gt {k : ℕ} {a b : Fin (k + 1)} (hab : a < b) :
    (a - b).val = k + 1 + a.val - b.val := by
  have hlt1 := a.isLt
  have hlt2 := b.isLt
  rw [Fin.val_sub, Nat.mod_eq_of_lt (by omega)]
  omega

private lemma cycleGraph_adj_iff_nat {n : ℕ} (hn : 3 ≤ n) {u v : Fin n} :
    (SimpleGraph.cycleGraph n).Adj u v ↔
      u.val + 1 = v.val ∨ v.val + 1 = u.val ∨
        (u.val = 0 ∧ v.val = n - 1) ∨ (u.val = n - 1 ∧ v.val = 0) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  rw [SimpleGraph.cycleGraph_adj']
  have hu := u.isLt
  have hv := v.isLt
  rcases lt_trichotomy u v with huv | rfl | hvu
  · rw [fin_sub_val_of_gt huv, Fin.sub_val_of_le huv.le]; omega
  · rw [sub_self]; dsimp; omega
  · rw [Fin.sub_val_of_le hvu.le, fin_sub_val_of_gt hvu]; omega

private def cycleShift : (n : ℕ) → Fin n →
    SimpleGraph.cycleGraph n ≃g SimpleGraph.cycleGraph n
  | 0, i => i.elim0
  | 1, _ => RelIso.refl _
  | m + 2, k =>
    { toFun := fun i ↦ i + k
      invFun := fun i ↦ i - k
      left_inv := fun i ↦ add_sub_cancel_right i k
      right_inv := fun i ↦ sub_add_cancel i k
      map_rel_iff' := by simp [SimpleGraph.cycleGraph_adj] }

private lemma exists_shift_disjoint_last_three {n : ℕ} (hn : 5 ≤ n) {B : Set (Fin n)}
    (hB : 3 * B.ncard < n) :
    ∃ e : SimpleGraph.cycleGraph n ≃g SimpleGraph.cycleGraph n,
      ∀ j ∈ ({⟨n - 3, by omega⟩, ⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩} : Set (Fin n)),
        j ∉ e '' B := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
  let Bf : Finset (Fin (m + 5)) := (Set.toFinite B).toFinset
  have hBf_card : Bf.card = B.ncard := by
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
  let bad : Fin (m + 5) → Finset (Fin (m + 5)) := fun b ↦
    {⟨m + 2, by omega⟩ - b, ⟨m + 3, by omega⟩ - b, ⟨m + 4, by omega⟩ - b}
  have hunion_lt : (Bf.biUnion bad).card < (Finset.univ : Finset (Fin (m + 5))).card := by
    calc (Bf.biUnion bad).card
        ≤ ∑ b ∈ Bf, (bad b).card := Finset.card_biUnion_le
      _ ≤ ∑ _b ∈ Bf, 3 := Finset.sum_le_sum fun b _ ↦ finset_card_triple_le _ _ _
      _ = 3 * B.ncard := by simp [hBf_card, Nat.mul_comm]
      _ < (Finset.univ : Finset (Fin (m + 5))).card := by simpa using hB
  obtain ⟨k, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card hunion_lt
  refine ⟨cycleShift (m + 5) k, ?_⟩
  rintro j hj ⟨b, hbB, rfl⟩
  apply hk.2
  rw [Finset.mem_biUnion]
  refine ⟨b, (Set.Finite.mem_toFinset _).mpr hbB, ?_⟩
  have hkb : k = cycleShift (m + 5) k b - b := (add_sub_cancel_left b k).symm
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hj
  simp only [bad, Finset.mem_insert, Finset.mem_singleton]
  rcases hj with hj1 | hj2 | hj3
  · exact Or.inl (hj1 ▸ hkb)
  · exact Or.inr (Or.inl (hj2 ▸ hkb))
  · exact Or.inr (Or.inr (hj3 ▸ hkb))

private def embedPathToCycle {n : ℕ} (hn : 5 ≤ n) (i : Fin (n - 3)) : Fin n :=
  ⟨i.val, by omega⟩

private lemma injective_embedPathToCycle {n : ℕ} (hn : 5 ≤ n) :
    Function.Injective (embedPathToCycle hn) := fun a b hab ↦ by
  ext; have := congrArg Fin.val hab; dsimp [embedPathToCycle] at this; exact this

private lemma cycleGraph_adj_embedPath_iff {n : ℕ} (hn : 5 ≤ n) (i j : Fin (n - 3)) :
    (SimpleGraph.cycleGraph n).Adj (embedPathToCycle hn i) (embedPathToCycle hn j) ↔
      (SimpleGraph.pathGraph (n - 3)).Adj i j := by
  rw [cycleGraph_adj_iff_nat (by omega), SimpleGraph.pathGraph_adj]
  have hi := i.isLt
  have hj := j.isLt
  dsimp [embedPathToCycle]
  omega

/-- For every `n ≥ 5`, the combinatorial $v$-number of the cycle graph `SimpleGraph.cycleGraph n`
equals `graphVNumber (SimpleGraph.pathGraph (n - 3)) + 1`. -/
theorem vNumber_cycleGraph {n : ℕ} (hn : 5 ≤ n) :
    graphVNumber (SimpleGraph.cycleGraph n) =
      graphVNumber (SimpleGraph.pathGraph (n - 3)) + 1 := by
  apply le_antisymm
  · obtain ⟨A, hA, hopt⟩ := exists_optimal_indepSet_of_graphVNumber (SimpleGraph.pathGraph (n - 3))
    rw [graphVSet_def] at hA
    let B : Set (Fin n) := insert ⟨n - 2, by omega⟩ (embedPathToCycle hn '' A)
    have hB_indep : (SimpleGraph.cycleGraph n).IsIndepSet B := by
      have hadj_n2 : ∀ i : Fin (n - 3),
          ¬ (SimpleGraph.cycleGraph n).Adj ⟨n - 2, by omega⟩ (embedPathToCycle hn i) := by
        intro i hadj
        rw [cycleGraph_adj_iff_nat (by omega)] at hadj
        have hi := i.isLt; dsimp [embedPathToCycle] at hadj; omega
      intro x hx y hy hne hadj
      simp only [B, Set.mem_insert_iff, Set.mem_image] at hx hy
      rcases hx with rfl | ⟨i, hiA, rfl⟩ <;> rcases hy with rfl | ⟨j, hjA, rfl⟩
      · exact hne rfl
      · exact hadj_n2 j hadj
      · exact hadj_n2 i hadj.symm
      · exact hA.1 hiA hjA (fun h ↦ hne (congrArg _ h))
          ((cycleGraph_adj_embedPath_iff hn i j).mp hadj)
    have hB_cov : (SimpleGraph.cycleGraph n).IsVertexCover
        (openNeighborSet (SimpleGraph.cycleGraph n) B) := by
      intro u v hadj
      rw [cycleGraph_adj_iff_nat (by omega)] at hadj
      by_cases huv_in : u.val < n - 3 ∧ v.val < n - 3
      · let i : Fin (n - 3) := ⟨u.val, huv_in.1⟩
        let j : Fin (n - 3) := ⟨v.val, huv_in.2⟩
        have hadjP : (SimpleGraph.pathGraph (n - 3)).Adj i j :=
          SimpleGraph.pathGraph_adj.mpr (by dsimp [i, j]; omega)
        rcases hA.2.isVertexCover hadjP with ⟨a, haA, hadja⟩ | ⟨a, haA, hadja⟩
        · exact Or.inl ⟨embedPathToCycle hn a, Set.mem_insert_of_mem _ ⟨a, haA, rfl⟩,
            (Fin.ext rfl : embedPathToCycle hn i = u) ▸
              (cycleGraph_adj_embedPath_iff hn i a).mpr hadja⟩
        · exact Or.inr ⟨embedPathToCycle hn a, Set.mem_insert_of_mem _ ⟨a, haA, rfl⟩,
            (Fin.ext rfl : embedPathToCycle hn j = v) ▸
              (cycleGraph_adj_embedPath_iff hn j a).mpr hadja⟩
      · have hn3_mem : (⟨n - 3, by omega⟩ : Fin n) ∈
            openNeighborSet (SimpleGraph.cycleGraph n) B :=
          ⟨⟨n - 2, by omega⟩, Set.mem_insert _ _,
            (cycleGraph_adj_iff_nat (by omega)).mpr (Or.inl (by dsimp; omega))⟩
        have hn1_mem : (⟨n - 1, by omega⟩ : Fin n) ∈
            openNeighborSet (SimpleGraph.cycleGraph n) B :=
          ⟨⟨n - 2, by omega⟩, Set.mem_insert _ _,
            (cycleGraph_adj_iff_nat (by omega)).mpr (Or.inr (Or.inl (by dsimp; omega)))⟩
        have hcases : (u = ⟨n - 3, by omega⟩ ∨ u = ⟨n - 1, by omega⟩) ∨
            (v = ⟨n - 3, by omega⟩ ∨ v = ⟨n - 1, by omega⟩) := by
          have hu := u.isLt; have hv := v.isLt; have := hn
          rcases eq_or_ne u.val (n - 3) with h | h
          · exact Or.inl (Or.inl (Fin.ext h))
          rcases eq_or_ne u.val (n - 1) with h | h
          · exact Or.inl (Or.inr (Fin.ext h))
          rcases eq_or_ne v.val (n - 3) with h | h
          · exact Or.inr (Or.inl (Fin.ext h))
          rcases eq_or_ne v.val (n - 1) with h | h
          · exact Or.inr (Or.inr (Fin.ext h))
          omega
        rcases hcases with (hu_eq | hu_eq) | (hv_eq | hv_eq)
        · rw [hu_eq]; exact Or.inl hn3_mem
        · rw [hu_eq]; exact Or.inl hn1_mem
        · rw [hv_eq]; exact Or.inr hn3_mem
        · rw [hv_eq]; exact Or.inr hn1_mem
    have hnot_mem : (⟨n - 2, by omega⟩ : Fin n) ∉ embedPathToCycle hn '' A := by
      rintro ⟨i, _, hi⟩
      have := congrArg Fin.val hi; dsimp [embedPathToCycle] at this; omega
    have hB_card : B.ncard = graphVNumber (SimpleGraph.pathGraph (n - 3)) + 1 := by
      rw [Set.ncard_insert_of_notMem hnot_mem (Set.toFinite _),
        Set.ncard_image_of_injective _ (injective_embedPathToCycle hn), hopt]
    rw [← hB_card]
    exact graphVNumber_le_ncard_of_mem
      (mem_graphVSet_of_isIndepSet_of_isVertexCover hB_indep hB_cov)
  · refine le_graphVNumber_of_forall fun B hB ↦ ?_
    by_contra! hlt
    have hv_p := vNumber_pathGraph (n - 3)
    rw [hv_p] at hlt
    have h3 : 3 * B.ncard < n := by
      have := hn
      split_ifs at hlt <;> omega
    obtain ⟨e, he_disj⟩ := exists_shift_disjoint_last_three hn h3
    let B' : Set (Fin n) := e '' B
    have hB'_mem : B' ∈ graphVSet (SimpleGraph.cycleGraph n) := image_mem_graphVSet_iso e hB
    rw [graphVSet_def] at hB'_mem
    have hB'_card : B'.ncard = B.ncard := Set.ncard_image_of_injective _ e.injective
    let A : Set (Fin (n - 3)) := embedPathToCycle hn ⁻¹' B'
    have hA_image : embedPathToCycle hn '' A = B' := by
      ext x
      simp only [Set.mem_image, Set.mem_preimage, A]
      refine ⟨fun ⟨i, hi, heq⟩ ↦ heq ▸ hi, fun hxB' ↦ ?_⟩
      have hx_lt : x.val < n - 3 := by
        by_contra! hge
        have hx3 : x ∈ ({⟨n - 3, by omega⟩, ⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩} :
            Set (Fin n)) := by
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
          rcases (by omega : x.val = n - 3 ∨ x.val = n - 2 ∨ x.val = n - 1) with h | h | h
          · exact Or.inl (Fin.ext h)
          · exact Or.inr (Or.inl (Fin.ext h))
          · exact Or.inr (Or.inr (Fin.ext h))
        exact he_disj x hx3 hxB'
      exact ⟨⟨x.val, hx_lt⟩, hxB', rfl⟩
    have hA_card : A.ncard = B.ncard := by
      rw [← hB'_card, ← hA_image, Set.ncard_image_of_injective _ (injective_embedPathToCycle hn)]
    have hA_indep : (SimpleGraph.pathGraph (n - 3)).IsIndepSet A := by
      intro i hi j hj hij hadj
      exact hB'_mem.1 hi hj (fun h ↦ hij (injective_embedPathToCycle hn h))
        ((cycleGraph_adj_embedPath_iff hn i j).mpr hadj)
    have hA_cov : (SimpleGraph.pathGraph (n - 3)).IsVertexCover
        (openNeighborSet (SimpleGraph.pathGraph (n - 3)) A) := by
      rw [isVertexCover_pathGraph_iff]
      intro k hk
      have hadjC : (SimpleGraph.cycleGraph n).Adj
          (embedPathToCycle hn ⟨k, by omega⟩) (embedPathToCycle hn ⟨k + 1, hk⟩) :=
        (cycleGraph_adj_embedPath_iff hn ⟨k, by omega⟩ ⟨k + 1, hk⟩).mpr
          (SimpleGraph.pathGraph_adj.mpr (Or.inl rfl))
      rcases hB'_mem.2.isVertexCover hadjC with ⟨b, hbB', hadjb⟩ | ⟨b, hbB', hadjb⟩
      · rw [← hA_image] at hbB'; obtain ⟨a, haA, rfl⟩ := hbB'
        exact Or.inl ⟨a, haA, (cycleGraph_adj_embedPath_iff hn ⟨k, by omega⟩ a).mp hadjb⟩
      · rw [← hA_image] at hbB'; obtain ⟨a, haA, rfl⟩ := hbB'
        exact Or.inr ⟨a, haA, (cycleGraph_adj_embedPath_iff hn ⟨k + 1, hk⟩ a).mp hadjb⟩
    have hA_mem : A ∈ graphVSet (SimpleGraph.pathGraph (n - 3)) :=
      mem_graphVSet_of_isIndepSet_of_isVertexCover hA_indep hA_cov
    have hA_ge : graphVNumber (SimpleGraph.pathGraph (n - 3)) ≤ A.ncard :=
      graphVNumber_le_ncard_of_mem hA_mem
    have hA_opt : A.ncard = graphVNumber (SimpleGraph.pathGraph (n - 3)) := by
      rw [hv_p] at hA_ge ⊢; omega
    have hn2_not_N : (⟨n - 2, by omega⟩ : Fin n) ∉
        openNeighborSet (SimpleGraph.cycleGraph n) B' := by
      rintro ⟨b, hbB', hadj⟩
      rw [← hA_image] at hbB'; obtain ⟨a, _, rfl⟩ := hbB'
      rw [cycleGraph_adj_iff_nat (by omega)] at hadj
      have ha := a.isLt; dsimp [embedPathToCycle] at hadj; omega
    have cov_adj_n2 : ∀ (x : Fin n),
        (SimpleGraph.cycleGraph n).Adj x ⟨n - 2, by omega⟩ →
        ∃ a ∈ A, (SimpleGraph.cycleGraph n).Adj x (embedPathToCycle hn a) := by
      intro x hadj
      rcases hB'_mem.2.isVertexCover hadj with ⟨b, hbB', hadjb⟩ | hn2N
      · rw [← hA_image] at hbB'; obtain ⟨a, haA, rfl⟩ := hbB'
        exact ⟨a, haA, hadjb⟩
      · exact absurd hn2N hn2_not_N
    have h0_mem_A : (⟨0, by omega⟩ : Fin (n - 3)) ∈ A := by
      obtain ⟨a, haA, hadj⟩ := cov_adj_n2 ⟨n - 1, by omega⟩
        ((cycleGraph_adj_iff_nat (by omega)).mpr (Or.inr (Or.inl (by dsimp; omega))))
      rw [cycleGraph_adj_iff_nat (by omega)] at hadj
      have ha := a.isLt; dsimp [embedPathToCycle] at hadj
      exact (Fin.ext (by dsimp; omega) : a = ⟨0, by omega⟩) ▸ haA
    have hlast_mem_A : (⟨(n - 3) - 1, by omega⟩ : Fin (n - 3)) ∈ A := by
      obtain ⟨a, haA, hadj⟩ := cov_adj_n2 ⟨n - 3, by omega⟩
        ((cycleGraph_adj_iff_nat (by omega)).mpr (Or.inl (by dsimp; omega)))
      rw [cycleGraph_adj_iff_nat (by omega)] at hadj
      have ha := a.isLt; dsimp [embedPathToCycle] at hadj
      exact (Fin.ext (by dsimp; omega) : a = ⟨(n - 3) - 1, by omega⟩) ▸ haA
    exact not_both_endpoints_mem_of_optimal_pathGraph (by omega) hA_mem hA_opt
      ⟨h0_mem_A, hlast_mem_A⟩

/-- Over any field `K` and for any `n ≥ 5`, the $v$-number of the edge ideal of
`SimpleGraph.cycleGraph n` equals `graphVNumber (SimpleGraph.pathGraph (n - 3)) + 1`. -/
theorem vNumber_cycleGraph_edgeIdeal (K : Type*) [Field K] {n : ℕ} (hn : 5 ≤ n) :
    vNumber ((SimpleGraph.cycleGraph n).edgeIdeal K) =
      graphVNumber (SimpleGraph.pathGraph (n - 3)) + 1 := by
  rw [vNumber_simpleGraph_edgeIdeal_eq_graphVNumber, vNumber_cycleGraph hn]

end CycleGraph

end Papers.arxiv_2308_08604
