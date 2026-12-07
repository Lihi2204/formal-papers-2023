module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michitaka Furuya, Shoichi Tsuchiya, "A New
   Strategy for Finding Spanning Trees without Small Degree Stems", arXiv:2303.03762v4,
   https://arxiv.org/abs/2303.03762, DOI: https://doi.org/10.37236/13074. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_03762.Defs
public import Papers.arxiv_2303_03762.Thresholds
public import Papers.arxiv_2303_03762.KeyLemmas

import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shared Small-Degree Clique Setup for Degree-Sum Theorems

Shared setup and Claims 3.0–3.2 for the Section 3 degree-sum proofs:

1. **Degree-sum case predicates and thresholds (`DegSumCase1`, `DegSumCase2`, `degSumBound`,
   `degSumThreshold`)**: unified conditions `(G1)` and `(G2)`, cutoff `s₀`, and comparisons with
   `c_k √n`.
2. **Small-degree clique `S` and components of `G - S` (`smallDegSet`, `isClique_smallDegSet`,
   `smallDegSet_nonempty`, `ncard_smallDegSet_lt`, `compl_smallDegSet_nonempty`,
   `minDegree_induce_component_ge`)**: clique property, minimum-degree vertex `u₀ ∈ S`, upper bound
   `|S| < c_k √n + 1`, nonemptiness of `G - S`, and component minimum-degree lower bounds.
3. **Domination and Claims 3.0, 3.1, 3.1b, and 3.2 (`DominatesComps`, `compNeighbors`,
   `exists_mem_component_not_adj_of_mem_smallDegSet`, `card_component_eq_one_of_case1`,
   `card_component_le_three_of_case2`, `card_component_le_two_of_case2_of_ncard_le`,
   `exists_isSpanningStemFreeTree_of_singleton_dominates`,
   `card_component_eq_one_and_compNeighbors_eq_of_case2`)**.

## Main declarations

- `DegSumCase1`, `DegSumCase2`, `degSumBound`, `degSumThreshold`
- `smallDegSet`, `isClique_smallDegSet`, `smallDegSet_nonempty`, `ncard_smallDegSet_lt`,
  `compl_smallDegSet_nonempty`, `minDegree_induce_component_ge`,
  `stemFreeConst_mul_sqrt_add_sq_sub_one_lt_minDegree_component`
- `DominatesComps`, `dominatesComps_self`,
  `exists_mem_component_not_adj_of_mem_smallDegSet`, `card_component_eq_one_of_case1`,
  `card_component_le_three_of_case2`, `card_component_le_two_of_case2_of_ncard_le`,
  `exists_isSpanningStemFreeTree_of_singleton_dominates`, `compNeighbors`,
  `card_component_eq_one_and_compNeighbors_eq_of_case2`

## Source correspondence

Corresponds to `arXiv:2303.03762v4` (`Part2_202412.tex`, lines 567–803): `(G1)`/`(G2)`
(`DegSumCase1`, `DegSumCase2`), `s₀` and
`S` (`degSumBound`, `degSumThreshold`, `smallDegSet`), and
`\label{cl-3-2}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_03762

open SimpleGraph

/-! ### 1. Degree-Sum Case Predicates `(G1)` and `(G2)` and Threshold `s₀` -/

section CasePredicates

/-- Degree-sum hypothesis `(G1)` for the sharp characterization of `[2, k]`-spanning trees above
`n₀(k)`: `n ≥ n₀(k)`, `σ₂(G) ≥ n - 2`, and `G` is not `k`-exceptional. -/
def DegSumCase1 (k : ℕ) {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  degSumOrderThreshold0 k ≤ Fintype.card V ∧
    (((Fintype.card V : ℝ) - 2 : ℝ) : WithTop ℝ) ≤ G.sigmaTwo ∧
    ¬ IsExceptionalGraph k G

theorem degSumCase1_def (k : ℕ) {V : Type*} [Fintype V] (G : SimpleGraph V) :
    DegSumCase1 k G = (degSumOrderThreshold0 k ≤ Fintype.card V ∧
      (((Fintype.card V : ℝ) - 2 : ℝ) : WithTop ℝ) ≤ G.sigmaTwo ∧
      ¬ IsExceptionalGraph k G) := by rfl

theorem degSumCase1_iff {k : ℕ} {V : Type*} [Fintype V] {G : SimpleGraph V} :
    DegSumCase1 k G ↔ degSumOrderThreshold0 k ≤ Fintype.card V ∧
      (((Fintype.card V : ℝ) - 2 : ℝ) : WithTop ℝ) ≤ G.sigmaTwo ∧
      ¬ IsExceptionalGraph k G := Iff.rfl

/-- Degree-sum hypothesis `(G2)` for blocking-set-free graphs above `n₁(k)`: `(G1)` fails,
`n ≥ n₁(k)`, `σ₂(G) ≥ (n + 2k - 2) / 2`, and `G` has no `k`-blocking set. -/
def DegSumCase2 (k : ℕ) {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  ¬ DegSumCase1 k G ∧ degSumOrderThreshold1 k ≤ Fintype.card V ∧
    ((((Fintype.card V : ℝ) + 2 * (k : ℝ) - 2) / 2 : ℝ) : WithTop ℝ) ≤ G.sigmaTwo ∧
    ¬ ∃ U, IsBlockingSet k G U

theorem degSumCase2_def (k : ℕ) {V : Type*} [Fintype V] (G : SimpleGraph V) :
    DegSumCase2 k G = (¬ DegSumCase1 k G ∧ degSumOrderThreshold1 k ≤ Fintype.card V ∧
      ((((Fintype.card V : ℝ) + 2 * (k : ℝ) - 2) / 2 : ℝ) : WithTop ℝ) ≤ G.sigmaTwo ∧
      ¬ ∃ U, IsBlockingSet k G U) := by rfl

theorem degSumCase2_iff {k : ℕ} {V : Type*} [Fintype V] {G : SimpleGraph V} :
    DegSumCase2 k G ↔ ¬ DegSumCase1 k G ∧ degSumOrderThreshold1 k ≤ Fintype.card V ∧
      ((((Fintype.card V : ℝ) + 2 * (k : ℝ) - 2) / 2 : ℝ) : WithTop ℝ) ≤ G.sigmaTwo ∧
      ¬ ∃ U, IsBlockingSet k G U := Iff.rfl

/-- Parameterized degree-sum lower bound `s₀`: `n - 2` in `(G1)` (`isG1 = true`) and
`(n + 2k - 2) / 2` in `(G2)` (`isG1 = false`). -/
noncomputable def degSumBound (isG1 : Bool) (k n : ℕ) : ℝ :=
  if isG1 then (n : ℝ) - 2 else ((n : ℝ) + 2 * (k : ℝ) - 2) / 2

theorem degSumBound_def (isG1 : Bool) (k n : ℕ) :
    degSumBound isG1 k n = if isG1 then (n : ℝ) - 2 else ((n : ℝ) + 2 * (k : ℝ) - 2) / 2 := by
  rfl

@[simp, grind =]
theorem degSumBound_true (k n : ℕ) : degSumBound true k n = (n : ℝ) - 2 := by
  rw [degSumBound_def]; simp

@[simp, grind =]
theorem degSumBound_false (k n : ℕ) :
    degSumBound false k n = ((n : ℝ) + 2 * (k : ℝ) - 2) / 2 := by
  rw [degSumBound_def]; simp

/-- In both `(G1)` and `(G2)`, the half-cutoff `s₀ / 2` strictly exceeds `c_k √n`. -/
theorem degSumBound_half_gt_stemFreeConst_mul_sqrt {isG1 : Bool} {k n : ℕ}
    (hn : if isG1 then degSumOrderThreshold0 k ≤ n else degSumOrderThreshold1 k ≤ n) :
    stemFreeConst k * Real.sqrt (n : ℝ) < degSumBound isG1 k n / 2 := by
  have hc_nn : 0 ≤ stemFreeConst k * Real.sqrt (n : ℝ) :=
    mul_nonneg (stemFreeConst_nonneg k) (Real.sqrt_nonneg _)
  cases isG1
  · have hN1 := sub_ge_zero_of_degSumOrderThreshold1_le hn
    rw [degSumBound_false]
    linarith [sq_nonneg (k : ℝ), Nat.cast_nonneg (α := ℝ) k]
  · have hN0 := sub_ge_zero_of_degSumOrderThreshold0_le hn
    rw [degSumBound_true]
    linarith [sq_nonneg (k : ℝ), Nat.cast_nonneg (α := ℝ) k]

/-- The unified degree-sum threshold `s₀(G, k)` selecting `n - 2` under `(G1)` and
`(n + 2k - 2) / 2` otherwise. -/
noncomputable def degSumThreshold (k : ℕ) {V : Type*} [Fintype V] (G : SimpleGraph V) : ℝ := by
  classical exact if DegSumCase1 k G then degSumBound true k (Fintype.card V)
    else degSumBound false k (Fintype.card V)

theorem degSumThreshold_eq_ite (k : ℕ) {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Decidable (DegSumCase1 k G)] :
    degSumThreshold k G =
      if DegSumCase1 k G then degSumBound true k (Fintype.card V)
      else degSumBound false k (Fintype.card V) := by
  classical
  dsimp [degSumThreshold]
  split_ifs <;> simp

/-- Under `(G1)`, `degSumThreshold k G = Fintype.card V - 2`. -/
theorem degSumThreshold_eq_of_case1 {k : ℕ} {V : Type*} [Fintype V] {G : SimpleGraph V}
    (h1 : DegSumCase1 k G) : degSumThreshold k G = (Fintype.card V : ℝ) - 2 := by
  classical simp [degSumThreshold, h1]

/-- Under `(G2)`, `degSumThreshold k G = (Fintype.card V + 2k - 2) / 2`. -/
theorem degSumThreshold_eq_of_case2 {k : ℕ} {V : Type*} [Fintype V] {G : SimpleGraph V}
    (h2 : DegSumCase2 k G) :
    degSumThreshold k G = ((Fintype.card V : ℝ) + 2 * (k : ℝ) - 2) / 2 := by
  classical simp [degSumThreshold, h2.1]

/-- Under `(G1)` or `(G2)`, `degSumThreshold k G ≤ G.sigmaTwo`. -/
theorem degSumThreshold_le_sigmaTwo {k : ℕ} {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hcase : DegSumCase1 k G ∨ DegSumCase2 k G) :
    ((degSumThreshold k G : ℝ) : WithTop ℝ) ≤ G.sigmaTwo := by
  rcases hcase with h1 | h2
  · rw [degSumThreshold_eq_of_case1 h1]; exact h1.2.1
  · rw [degSumThreshold_eq_of_case2 h2]; exact h2.2.2.1

/-- Under `(G1)` or `(G2)`, `2 c_k √n + (k + 1)² ≤ s₀ / 2`. -/
theorem two_mul_stemFreeConst_mul_sqrt_add_sq_le_degSumThreshold_half {k : ℕ} {V : Type*}
    [Fintype V] {G : SimpleGraph V} (hcase : DegSumCase1 k G ∨ DegSumCase2 k G) :
    2 * stemFreeConst k * Real.sqrt (Fintype.card V) + ((k : ℝ) + 1) ^ 2 ≤
      degSumThreshold k G / 2 := by
  rcases hcase with h1 | h2
  · rw [degSumThreshold_eq_of_case1 h1]
    linarith [sub_ge_zero_of_degSumOrderThreshold0_le h1.1]
  · rw [degSumThreshold_eq_of_case2 h2]
    linarith [sub_ge_zero_of_degSumOrderThreshold1_le h2.2.1]

/-- Under `(G1)` or `(G2)`, `c_k √n < s₀ / 2`. -/
theorem degSumThreshold_half_gt_stemFreeConst_mul_sqrt {k : ℕ} {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hcase : DegSumCase1 k G ∨ DegSumCase2 k G) :
    stemFreeConst k * Real.sqrt (Fintype.card V) < degSumThreshold k G / 2 := by
  rcases hcase with h1 | h2
  · rw [degSumThreshold_eq_of_case1 h1]
    exact degSumBound_half_gt_stemFreeConst_mul_sqrt (isG1 := true) h1.1
  · rw [degSumThreshold_eq_of_case2 h2]
    exact degSumBound_half_gt_stemFreeConst_mul_sqrt (isG1 := false) h2.2.1

private lemma nonempty_of_degSumCase {k : ℕ} {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hcase : DegSumCase1 k G ∨ DegSumCase2 k G) : Nonempty V := by
  refine Fintype.card_pos_iff.mp ?_
  rcases hcase with h1 | h2
  · exact lt_of_lt_of_le (one_le_degSumOrderThreshold0 k) h1.1
  · exact lt_of_lt_of_le (one_le_degSumOrderThreshold1 k) h2.2.1

end CasePredicates

/-! ### 2. Small-Degree Clique `S` and Components of `G - S` -/

section SmallDegSet

/-- The set `S = {u ∈ V | d_G(u) < s₀ / 2}` of small-degree vertices relative to `s₀`. -/
def smallDegSet {V : Type*} (G : SimpleGraph V) (s₀ : ℝ) : Set V :=
  {u : V | ((G.neighborSet u).ncard : ℝ) < s₀ / 2}

theorem smallDegSet_def {V : Type*} (G : SimpleGraph V) (s₀ : ℝ) :
    smallDegSet G s₀ = {u : V | ((G.neighborSet u).ncard : ℝ) < s₀ / 2} := by rfl

@[simp, grind =]
theorem mem_smallDegSet_iff {V : Type*} {G : SimpleGraph V} {s₀ : ℝ} {u : V} :
    u ∈ smallDegSet G s₀ ↔ ((G.neighborSet u).ncard : ℝ) < s₀ / 2 := Iff.rfl

/-- Degree characterization of `smallDegSet` on a finite graph. -/
theorem mem_smallDegSet_iff_degree {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {s₀ : ℝ} {u : V} :
    u ∈ smallDegSet G s₀ ↔ (G.degree u : ℝ) < s₀ / 2 := by
  simp [smallDegSet]

/-- Whenever `s₀ ≤ σ₂(G)`, the small-degree vertex set `smallDegSet G s₀` is a clique of `G`. -/
theorem isClique_smallDegSet {V : Type*} [Fintype V] {G : SimpleGraph V} {s₀ : ℝ}
    (hsig : (s₀ : WithTop ℝ) ≤ G.sigmaTwo) : G.IsClique (smallDegSet G s₀) := by
  intro u hu v hv hne
  by_contra hnadj
  have hle := le_sigmaTwo_iff_ncard.mp hsig u v hne hnadj
  rw [mem_smallDegSet_iff] at hu hv
  linarith

/-- Under `(G1)` or `(G2)` and `δ(G) < c_k √n`, there exists a minimum-degree vertex `u₀ ∈ S`. -/
theorem smallDegSet_nonempty {k : ℕ} {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hcase : DegSumCase1 k G ∨ DegSumCase2 k G)
    (hδ : (G.minDegree : ℝ) < stemFreeConst k * Real.sqrt (Fintype.card V)) :
    ∃ u₀ ∈ smallDegSet G (degSumThreshold k G), (G.neighborSet u₀).ncard = G.minDegree := by
  have : Nonempty V := nonempty_of_degSumCase hcase
  obtain ⟨u₀, hu₀⟩ := G.exists_minimal_degree_vertex
  have hnc : (G.neighborSet u₀).ncard = G.minDegree := by rw [G.ncard_neighborSet, hu₀]
  have hlt : ((G.neighborSet u₀).ncard : ℝ) < degSumThreshold k G / 2 := by
    rw [hnc]
    exact lt_trans hδ (degSumThreshold_half_gt_stemFreeConst_mul_sqrt hcase)
  exact ⟨u₀, mem_smallDegSet_iff.mpr hlt, hnc⟩

/-- Inequality `\label{cond-3-1}`: under `(G1)` or `(G2)` and `δ(G) < c_k √n`,
`|S| < c_k √n + 1`. -/
theorem ncard_smallDegSet_lt {k : ℕ} {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hcase : DegSumCase1 k G ∨ DegSumCase2 k G)
    (hδ : (G.minDegree : ℝ) < stemFreeConst k * Real.sqrt (Fintype.card V)) :
    ((smallDegSet G (degSumThreshold k G)).ncard : ℝ) <
      stemFreeConst k * Real.sqrt (Fintype.card V) + 1 := by
  classical
  obtain ⟨u₀, hu₀S, hu₀_deg⟩ := smallDegSet_nonempty hcase hδ
  have hcl : G.IsClique (smallDegSet G (degSumThreshold k G)) :=
    isClique_smallDegSet (degSumThreshold_le_sigmaTwo hcase)
  have hsub : smallDegSet G (degSumThreshold k G) ⊆ insert u₀ (G.neighborSet u₀) := fun x hx ↦
    if hxu : x = u₀ then Or.inl hxu else Or.inr (hcl hu₀S hx (Ne.symm hxu))
  have hnc_le : (smallDegSet G (degSumThreshold k G)).ncard ≤ G.minDegree + 1 := by
    calc
      (smallDegSet G (degSumThreshold k G)).ncard
        ≤ (insert u₀ (G.neighborSet u₀)).ncard := Set.ncard_le_ncard hsub
      _ = (G.neighborSet u₀).ncard + 1 :=
          Set.ncard_insert_of_notMem fun h ↦ G.loopless.irrefl u₀ h
      _ = G.minDegree + 1 := by rw [hu₀_deg]
  have hcast : ((smallDegSet G (degSumThreshold k G)).ncard : ℝ) ≤ (G.minDegree : ℝ) + 1 := by
    exact_mod_cast hnc_le
  linarith

private lemma compl_smallDegSet_nonempty_of_case1 {k : ℕ} {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (h1 : DegSumCase1 k G)
    (hδ : (G.minDegree : ℝ) < stemFreeConst k * Real.sqrt (Fintype.card V)) :
    Nonempty (G.induce (smallDegSet G (degSumThreshold k G))ᶜ).ConnectedComponent := by
  by_contra hne
  rw [not_nonempty_iff] at hne
  have hS_univ : smallDegSet G (degSumThreshold k G) = Set.univ := Set.eq_univ_of_forall fun v ↦ by
    by_contra hv
    exact hne.false ((G.induce (smallDegSet G (degSumThreshold k G))ᶜ).connectedComponentMk ⟨v, hv⟩)
  have hlt := ncard_smallDegSet_lt (Or.inl h1) hδ
  rw [hS_univ, Set.ncard_univ, Nat.card_eq_fintype_card] at hlt
  have hN1 := sub_ge_zero_of_degSumOrderThreshold0_le h1.1
  have hnn := mul_nonneg (stemFreeConst_nonneg k) (Real.sqrt_nonneg (Fintype.card V))
  linarith [sq_nonneg (k : ℝ), Nat.cast_nonneg (α := ℝ) k]

/-- Under `(G1)` or `(G2)` with `2 ≤ k` and `δ(G) < c_k √n`, `G - S` has at least one connected
component. -/
theorem compl_smallDegSet_nonempty {k : ℕ} (hk : 2 ≤ k) {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcase : DegSumCase1 k G ∨ DegSumCase2 k G)
    (hδ : (G.minDegree : ℝ) < stemFreeConst k * Real.sqrt (Fintype.card V)) :
    Nonempty (G.induce (smallDegSet G (degSumThreshold k G))ᶜ).ConnectedComponent := by
  rcases hcase with h1 | h2
  · exact compl_smallDegSet_nonempty_of_case1 h1 hδ
  · by_contra hne
    rw [not_nonempty_iff] at hne
    have hS_univ : smallDegSet G (degSumThreshold k G) = Set.univ :=
      Set.eq_univ_of_forall fun v ↦ by
        by_contra hv
        exact hne.false
          ((G.induce (smallDegSet G (degSumThreshold k G))ᶜ).connectedComponentMk ⟨v, hv⟩)
    have hlt := ncard_smallDegSet_lt (Or.inr h2) hδ
    rw [hS_univ, Set.ncard_univ, Nat.card_eq_fintype_card] at hlt
    have hN2a := add_lt_div_four_of_degSumOrderThreshold1_le hk h2.2.1
    have hN2b := div_four_lt_of_degSumOrderThreshold1_le hk h2.2.1
    linarith [sq_nonneg (k : ℝ), Nat.cast_nonneg (α := ℝ) k]

/-- Inequality `\label{cond-Q-s0}`: every connected component `Q` of `G - S` satisfies
`s₀ / 2 - |S| ≤ δ(Q)`. -/
theorem minDegree_induce_component_ge {V : Type*} [Finite V] {G : SimpleGraph V} (s₀ : ℝ)
    (Q : (G.induce (smallDegSet G s₀)ᶜ).ConnectedComponent)
    [Fintype Q.supp] [DecidableRel ((G.induce (smallDegSet G s₀)ᶜ).induce Q.supp).Adj] :
    s₀ / 2 - ((smallDegSet G s₀).ncard : ℝ) ≤
      (((G.induce (smallDegSet G s₀)ᶜ).induce Q.supp).minDegree : ℝ) := by
  let S := smallDegSet G s₀
  let H := G.induce Sᶜ
  let HQ := H.induce Q.supp
  have : Nonempty Q.supp := Q.nonempty_supp.to_subtype
  obtain ⟨x, hx⟩ := HQ.exists_minimal_degree_vertex
  have hnc_HQ : (HQ.neighborSet x).ncard = HQ.minDegree := by rw [HQ.ncard_neighborSet, ← hx]
  have hxS : x.1.1 ∉ S := x.1.2
  have hx_ge : s₀ / 2 ≤ ((G.neighborSet x.1.1).ncard : ℝ) := by
    simpa [S, smallDegSet] using hxS
  have hsub : G.neighborSet x.1.1 ⊆ (fun z : Q.supp ↦ z.1.1) '' HQ.neighborSet x ∪ S := by
    intro y hy
    by_cases hyS : y ∈ S
    · exact Or.inr hyS
    · have hadjH : H.Adj x.1 ⟨y, hyS⟩ := hy
      have hyQ : ⟨y, hyS⟩ ∈ Q.supp := Q.mem_supp_of_adj_mem_supp x.2 hadjH
      exact Or.inl ⟨⟨⟨y, hyS⟩, hyQ⟩, hadjH, rfl⟩
  have hinj : Function.Injective (fun z : Q.supp ↦ z.1.1) := fun _ _ h ↦
    Subtype.ext (Subtype.ext h)
  have hcard_le : (G.neighborSet x.1.1).ncard ≤ HQ.minDegree + S.ncard := by
    calc
      (G.neighborSet x.1.1).ncard
        ≤ ((fun z : Q.supp ↦ z.1.1) '' HQ.neighborSet x ∪ S).ncard := Set.ncard_le_ncard hsub
      _ ≤ ((fun z : Q.supp ↦ z.1.1) '' HQ.neighborSet x).ncard + S.ncard :=
          Set.ncard_union_le _ _
      _ = HQ.minDegree + S.ncard := by
          rw [Set.ncard_image_of_injective _ hinj, hnc_HQ]
  have hcast : ((G.neighborSet x.1.1).ncard : ℝ) ≤ (HQ.minDegree : ℝ) + (S.ncard : ℝ) := by
    exact_mod_cast hcard_le
  linarith

/-- Under `(G1)` or `(G2)` and `δ(G) < c_k √n`, every connected component `Q` of `G - S` satisfies
`c_k √|V(Q)| + (k + 1)² - 1 < δ(Q)`. -/
theorem stemFreeConst_mul_sqrt_add_sq_sub_one_lt_minDegree_component {k : ℕ} {V : Type*}
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcase : DegSumCase1 k G ∨ DegSumCase2 k G)
    (hδ : (G.minDegree : ℝ) < stemFreeConst k * Real.sqrt (Fintype.card V))
    (Q : (G.induce (smallDegSet G (degSumThreshold k G))ᶜ).ConnectedComponent)
    [Fintype Q.supp]
    [DecidableRel ((G.induce (smallDegSet G (degSumThreshold k G))ᶜ).induce Q.supp).Adj] :
    stemFreeConst k * Real.sqrt (Fintype.card Q.supp) + ((k : ℝ) + 1) ^ 2 - 1 <
      (((G.induce (smallDegSet G (degSumThreshold k G))ᶜ).induce Q.supp).minDegree : ℝ) := by
  have h1 := minDegree_induce_component_ge (degSumThreshold k G) Q
  have h2 := ncard_smallDegSet_lt hcase hδ
  have h3 := two_mul_stemFreeConst_mul_sqrt_add_sq_le_degSumThreshold_half hcase
  have hinj : Function.Injective (fun z : Q.supp ↦ z.1.1) := fun _ _ h ↦
    Subtype.ext (Subtype.ext h)
  have hcard_le : Fintype.card Q.supp ≤ Fintype.card V := Fintype.card_le_of_injective _ hinj
  have hsqrt_le : Real.sqrt (Fintype.card Q.supp) ≤ Real.sqrt (Fintype.card V) :=
    Real.sqrt_le_sqrt (Nat.cast_le.mpr hcard_le)
  have hmul_le := mul_le_mul_of_nonneg_left hsqrt_le (stemFreeConst_nonneg k)
  linarith

end SmallDegSet

/-! ### 3. Domination and Claims 3.0, 3.1, 3.1b, and 3.2 -/

section DominationAndClaims

/-- A subset `S' ⊆ S` dominates the connected components of `G - S` if every component `Q` has a
vertex adjacent to some vertex of `S'`. -/
def DominatesComps {V : Type*} (G : SimpleGraph V) (S S' : Set V) : Prop :=
  S' ⊆ S ∧ ∀ Q : (G.induce Sᶜ).ConnectedComponent, ∃ u ∈ S', ∃ v ∈ Q.supp, G.Adj u v.1

theorem dominatesComps_def {V : Type*} (G : SimpleGraph V) (S S' : Set V) :
    DominatesComps G S S' =
      (S' ⊆ S ∧ ∀ Q : (G.induce Sᶜ).ConnectedComponent, ∃ u ∈ S', ∃ v ∈ Q.supp, G.Adj u v.1) := by
  rfl

@[simp, grind =]
theorem dominatesComps_iff {V : Type*} {G : SimpleGraph V} {S S' : Set V} :
    DominatesComps G S S' ↔
      S' ⊆ S ∧ ∀ Q : (G.induce Sᶜ).ConnectedComponent, ∃ u ∈ S', ∃ v ∈ Q.supp, G.Adj u v.1 :=
  Iff.rfl

/-- Monotonicity of `DominatesComps` in the dominating subset. -/
theorem DominatesComps.mono {V : Type*} {G : SimpleGraph V} {S S₁ S₂ : Set V}
    (h12 : S₁ ⊆ S₂) (h2S : S₂ ⊆ S) (hdom : DominatesComps G S S₁) : DominatesComps G S S₂ :=
  ⟨h2S, fun Q ↦ let ⟨u, hu, v, hv, hadj⟩ := hdom.2 Q; ⟨u, h12 hu, v, hv, hadj⟩⟩

private lemma exists_adj_of_walk_to_set {V : Type*} {G : SimpleGraph V} {S : Set V}
    (Q : (G.induce Sᶜ).ConnectedComponent) :
    ∀ {a b : V}, G.Walk a b → ∀ (ha : a ∉ S), (⟨a, ha⟩ : ↥(Sᶜ : Set V)) ∈ Q.supp → b ∈ S →
      ∃ u ∈ S, ∃ v ∈ Q.supp, G.Adj u v.1
  | _, _, .nil, ha, _, hb => absurd hb ha
  | a, _, .cons (v := w) hadj q, ha, haQ, hb => by
    by_cases hw : w ∈ S
    · exact ⟨w, hw, ⟨a, ha⟩, haQ, hadj.symm⟩
    · exact exists_adj_of_walk_to_set Q q hw (Q.mem_supp_of_adj_mem_supp haQ hadj) hb

/-- If `G` is connected and `S` is nonempty, then `S` dominates all components of `G - S`. -/
theorem dominatesComps_self {V : Type*} {G : SimpleGraph V} (hconn : G.Connected) {S : Set V}
    (hS : S.Nonempty) : DominatesComps G S S := by
  refine ⟨Set.Subset.rfl, fun Q ↦ ?_⟩
  obtain ⟨v, hvQ⟩ := Q.nonempty_supp
  obtain ⟨s, hs⟩ := hS
  obtain ⟨p⟩ := hconn v.1 s
  exact exists_adj_of_walk_to_set Q p v.2 hvQ hs

/-- **Claim 3.0**: for every `u ∈ S` and every connected component `Q` of `G - S`, there exists
`v ∈ Q.supp` not adjacent to `u`. -/
theorem exists_mem_component_not_adj_of_mem_smallDegSet {V : Type*} [Fintype V]
    {G : SimpleGraph V} {s₀ : ℝ} (hsig : (s₀ : WithTop ℝ) ≤ G.sigmaTwo)
    {u : V} (hu : u ∈ smallDegSet G s₀) (Q : (G.induce (smallDegSet G s₀)ᶜ).ConnectedComponent) :
    ∃ v ∈ Q.supp, ¬ G.Adj u v.1 := by
  by_contra! hall
  let S := smallDegSet G s₀
  have hcl : G.IsClique S := isClique_smallDegSet hsig
  have hu_lt : ((G.neighborSet u).ncard : ℝ) < s₀ / 2 := mem_smallDegSet_iff.mp hu
  have hsub_u : (fun z : ↥(Sᶜ : Set V) ↦ z.1) '' Q.supp ∪ (S \ {u}) ⊆ G.neighborSet u := by
    rintro x (⟨z, hz, rfl⟩ | ⟨hxS, hxu⟩)
    · exact hall z hz
    · exact hcl hu hxS (Ne.symm (Set.mem_singleton_iff.not.mp hxu))
  have hdisj_u : Disjoint ((fun z : ↥(Sᶜ : Set V) ↦ z.1) '' Q.supp) (S \ {u}) :=
    Set.disjoint_left.mpr fun _ ⟨z, _, hzx⟩ ⟨hxS, _⟩ ↦ z.2 (by rw [← hzx] at hxS; exact hxS)
  have hle_u : Q.supp.ncard + (S.ncard - 1) ≤ (G.neighborSet u).ncard := by
    have hnc := Set.ncard_le_ncard hsub_u
    rw [Set.ncard_union_eq hdisj_u, Set.ncard_image_of_injective _ Subtype.val_injective,
      Set.ncard_sdiff_singleton_of_mem hu] at hnc
    exact hnc
  obtain ⟨v, hvQ⟩ := Q.nonempty_supp
  have hv_ge : s₀ / 2 ≤ ((G.neighborSet v.1).ncard : ℝ) := by
    simpa [S, smallDegSet] using v.2
  have hsub_v : G.neighborSet v.1 ⊆
      (fun z : ↥(Sᶜ : Set V) ↦ z.1) '' (Q.supp \ {v}) ∪ S := by
    intro y hy
    by_cases hyS : y ∈ S
    · exact Or.inr hyS
    · have hadjH : (G.induce Sᶜ).Adj v ⟨y, hyS⟩ := hy
      have hyQ : ⟨y, hyS⟩ ∈ Q.supp := Q.mem_supp_of_adj_mem_supp hvQ hadjH
      have hne : ⟨y, hyS⟩ ≠ v := fun h ↦ hy.ne' (congrArg Subtype.val h)
      exact Or.inl ⟨⟨y, hyS⟩, ⟨hyQ, hne⟩, rfl⟩
  have hle_v : (G.neighborSet v.1).ncard ≤ Q.supp.ncard - 1 + S.ncard := by
    calc
      (G.neighborSet v.1).ncard
        ≤ ((fun z : ↥(Sᶜ : Set V) ↦ z.1) '' (Q.supp \ {v}) ∪ S).ncard := Set.ncard_le_ncard hsub_v
      _ ≤ ((fun z : ↥(Sᶜ : Set V) ↦ z.1) '' (Q.supp \ {v})).ncard + S.ncard :=
          Set.ncard_union_le _ _
      _ = Q.supp.ncard - 1 + S.ncard := by
          rw [Set.ncard_image_of_injective _ Subtype.val_injective,
            Set.ncard_sdiff_singleton_of_mem hvQ]
  have hS_pos : 1 ≤ S.ncard := (Set.ncard_pos).mpr ⟨u, hu⟩
  have hQ_pos : 1 ≤ Q.supp.ncard := (Set.ncard_pos).mpr ⟨v, hvQ⟩
  have hlt_nat : (G.neighborSet v.1).ncard ≤ (G.neighborSet u).ncard := by omega
  have hlt_real : ((G.neighborSet v.1).ncard : ℝ) ≤ ((G.neighborSet u).ncard : ℝ) := by
    exact_mod_cast hlt_nat
  linarith

private lemma component_sum_ncard_eq {V : Type*} [Fintype V] (G : SimpleGraph V) (S : Set V)
    [Fintype (G.induce Sᶜ).ConnectedComponent]
    (hQ : ∀ Q : (G.induce Sᶜ).ConnectedComponent, Fintype Q.supp) :
    ∑ Q : (G.induce Sᶜ).ConnectedComponent, Q.supp.ncard = Fintype.card V - S.ncard := by
  classical
  let H := G.induce Sᶜ
  let e : (Σ Q : H.ConnectedComponent, Q.supp) ≃ ↥(Sᶜ : Set V) :=
    { toFun p := p.2.1
      invFun x := ⟨H.connectedComponentMk x, ⟨x, ConnectedComponent.connectedComponentMk_mem⟩⟩
      left_inv := by
        rintro ⟨Q, ⟨x, hx⟩⟩
        cases (ConnectedComponent.mem_supp_iff Q x).mp hx
        rfl
      right_inv _ := rfl }
  have hcard_sig :
      ∑ Q : H.ConnectedComponent, Fintype.card Q.supp = Fintype.card ↥(Sᶜ : Set V) := by
    rw [← Fintype.card_sigma, Fintype.card_congr e]
  have hsum_nc : ∑ Q : H.ConnectedComponent, Q.supp.ncard =
      ∑ Q : H.ConnectedComponent, Fintype.card Q.supp := by
    refine Finset.sum_congr rfl fun Q _ ↦ ?_
    let _ := hQ Q
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  rw [hsum_nc, hcard_sig, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_compl,
    Nat.card_eq_fintype_card]

private lemma min_component_degree_sum_bound {k : ℕ} {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hcase : DegSumCase1 k G ∨ DegSumCase2 k G)
    (hδ : (G.minDegree : ℝ) < stemFreeConst k * Real.sqrt (Fintype.card V))
    (hne : Nonempty (G.induce (smallDegSet G (degSumThreshold k G))ᶜ).ConnectedComponent) :
    let S := smallDegSet G (degSumThreshold k G)
    let q := Nat.card (G.induce Sᶜ).ConnectedComponent
    (degSumThreshold k G : ℝ) <
      stemFreeConst k * Real.sqrt (Fintype.card V) +
        (((Fintype.card V : ℝ) + ((q : ℝ) - 1) * (S.ncard : ℝ)) / (q : ℝ) - 2) := by
  classical
  let s₀ := degSumThreshold k G
  let S := smallDegSet G s₀
  let H := G.induce Sᶜ
  let q := Nat.card H.ConnectedComponent
  obtain ⟨u₀, hu₀S, hu₀_deg⟩ := smallDegSet_nonempty hcase hδ
  have hu₀_lt : ((G.neighborSet u₀).ncard : ℝ) < stemFreeConst k * Real.sqrt (Fintype.card V) := by
    rwa [hu₀_deg]
  let _ : Fintype H.ConnectedComponent := Fintype.ofFinite _
  obtain ⟨Q₁, _, hQ₁_min⟩ :=
    Finset.exists_min_image Finset.univ (fun Q : H.ConnectedComponent ↦ Q.supp.ncard)
      Finset.univ_nonempty
  have hq_pos : 1 ≤ q := by dsimp only [q]; rw [Nat.card_eq_fintype_card]; exact Fintype.card_pos
  have hq_mul : q * Q₁.supp.ncard ≤ Fintype.card V - S.ncard := by
    have hsum_ge : q * Q₁.supp.ncard ≤ ∑ Q : H.ConnectedComponent, Q.supp.ncard := by
      have hle : ∑ _Q ∈ (Finset.univ : Finset H.ConnectedComponent), Q₁.supp.ncard ≤
          ∑ Q : H.ConnectedComponent, Q.supp.ncard :=
        Finset.sum_le_sum fun Q hQ ↦ hQ₁_min Q hQ
      simpa [q, Nat.card_eq_fintype_card, Finset.sum_const, smul_eq_mul] using hle
    exact hsum_ge.trans_eq (component_sum_ncard_eq G S fun Q ↦ Fintype.ofFinite _)
  obtain ⟨v₁, hv₁Q, hnadj⟩ :=
    exists_mem_component_not_adj_of_mem_smallDegSet (degSumThreshold_le_sigmaTwo hcase) hu₀S Q₁
  have hne_uv : u₀ ≠ v₁.1 := fun h ↦ v₁.2 (h ▸ hu₀S)
  have hsub_v₁ : G.neighborSet v₁.1 ⊆
      (fun z : ↥(Sᶜ : Set V) ↦ z.1) '' (Q₁.supp \ {v₁}) ∪ (S \ {u₀}) := by
    intro y hy
    by_cases hyS : y ∈ S
    · exact Or.inr ⟨hyS, fun hyu ↦ hnadj (hyu ▸ hy.symm)⟩
    · have hadjH : H.Adj v₁ ⟨y, hyS⟩ := hy
      have hyQ : ⟨y, hyS⟩ ∈ Q₁.supp := Q₁.mem_supp_of_adj_mem_supp hv₁Q hadjH
      have hney : ⟨y, hyS⟩ ≠ v₁ := fun h ↦ hy.ne' (congrArg Subtype.val h)
      exact Or.inl ⟨⟨y, hyS⟩, ⟨hyQ, hney⟩, rfl⟩
  have hle_v₁ : (G.neighborSet v₁.1).ncard ≤ (Q₁.supp.ncard - 1) + (S.ncard - 1) := by
    calc
      (G.neighborSet v₁.1).ncard
        ≤ ((fun z : ↥(Sᶜ : Set V) ↦ z.1) '' (Q₁.supp \ {v₁}) ∪ (S \ {u₀})).ncard :=
          Set.ncard_le_ncard hsub_v₁
      _ ≤ ((fun z : ↥(Sᶜ : Set V) ↦ z.1) '' (Q₁.supp \ {v₁})).ncard + (S \ {u₀}).ncard :=
          Set.ncard_union_le _ _
      _ = (Q₁.supp.ncard - 1) + (S.ncard - 1) := by
          rw [Set.ncard_image_of_injective _ Subtype.val_injective,
            Set.ncard_sdiff_singleton_of_mem hv₁Q, Set.ncard_sdiff_singleton_of_mem hu₀S]
  have hQ₁_pos : 1 ≤ Q₁.supp.ncard := (Set.ncard_pos).mpr ⟨v₁, hv₁Q⟩
  have hS_pos : 1 ≤ S.ncard := (Set.ncard_pos).mpr ⟨u₀, hu₀S⟩
  have hS_le_n : S.ncard ≤ Fintype.card V := by
    simpa [Set.ncard_univ, Nat.card_eq_fintype_card] using Set.ncard_le_ncard (Set.subset_univ S)
  have hq_real_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos
  have hQ₁_real : (Q₁.supp.ncard : ℝ) ≤ ((Fintype.card V : ℝ) - (S.ncard : ℝ)) / (q : ℝ) := by
    rw [le_div_iff₀ hq_real_pos]
    have hmul_cast : ((q * Q₁.supp.ncard : ℕ) : ℝ) ≤ ((Fintype.card V - S.ncard : ℕ) : ℝ) :=
      Nat.cast_le.mpr hq_mul
    rw [Nat.cast_mul, Nat.cast_sub hS_le_n] at hmul_cast
    linarith
  have hv₁_real : ((G.neighborSet v₁.1).ncard : ℝ) ≤
      ((Fintype.card V : ℝ) + ((q : ℝ) - 1) * (S.ncard : ℝ)) / (q : ℝ) - 2 := by
    have hnat : ((G.neighborSet v₁.1).ncard : ℝ) ≤
        ((Q₁.supp.ncard - 1 + (S.ncard - 1) : ℕ) : ℝ) := Nat.cast_le.mpr hle_v₁
    rw [Nat.cast_add, Nat.cast_sub hQ₁_pos, Nat.cast_sub hS_pos, Nat.cast_one] at hnat
    have hrew : ((Fintype.card V : ℝ) - (S.ncard : ℝ)) / (q : ℝ) - 1 + ((S.ncard : ℝ) - 1) =
        ((Fintype.card V : ℝ) + ((q : ℝ) - 1) * (S.ncard : ℝ)) / (q : ℝ) - 2 := by
      have hq_ne : (q : ℝ) ≠ 0 := ne_of_gt hq_real_pos
      field_simp [hq_ne]
      ring
    linarith
  have hsig_le :=
    le_sigmaTwo_iff_ncard.mp (degSumThreshold_le_sigmaTwo hcase) u₀ v₁.1 hne_uv hnadj
  linarith

/-- **Claim 3.1 (i)**: under `(G1)` and `δ(G) < c_k √n`, `G - S` has exactly one connected
component. -/
theorem card_component_eq_one_of_case1 {k : ℕ} {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG1 : DegSumCase1 k G)
    (hδ : (G.minDegree : ℝ) < stemFreeConst k * Real.sqrt (Fintype.card V)) :
    Nat.card (G.induce (smallDegSet G (degSumThreshold k G))ᶜ).ConnectedComponent = 1 := by
  have hne := compl_smallDegSet_nonempty_of_case1 hG1 hδ
  let q := Nat.card (G.induce (smallDegSet G (degSumThreshold k G))ᶜ).ConnectedComponent
  have hq_pos : 1 ≤ q := Nat.card_pos_iff.mpr ⟨hne, inferInstance⟩
  by_contra hq_ne
  have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 2 ≤ q)
  have hbound := min_component_degree_sum_bound (Or.inl hG1) hδ hne
  dsimp only at hbound
  conv_lhs at hbound => rw [degSumThreshold_eq_of_case1 hG1]
  have hS_lt := ncard_smallDegSet_lt (Or.inl hG1) hδ
  have hS_le_n : ((smallDegSet G (degSumThreshold k G)).ncard : ℝ) ≤ (Fintype.card V : ℝ) := by
    exact_mod_cast (by
      simpa [Set.ncard_univ, Nat.card_eq_fintype_card] using
        Set.ncard_le_ncard (Set.subset_univ (smallDegSet G (degSumThreshold k G))))
  have hfrac : ((Fintype.card V : ℝ) + ((q : ℝ) - 1) *
        ((smallDegSet G (degSumThreshold k G)).ncard : ℝ)) / (q : ℝ) <
      ((Fintype.card V : ℝ) + stemFreeConst k * Real.sqrt (Fintype.card V) + 1) / 2 := by
    have hq_pos_r : (0 : ℝ) < (q : ℝ) := by linarith
    have h1 : ((Fintype.card V : ℝ) + ((q : ℝ) - 1) *
          ((smallDegSet G (degSumThreshold k G)).ncard : ℝ)) / (q : ℝ) ≤
        ((Fintype.card V : ℝ) + ((smallDegSet G (degSumThreshold k G)).ncard : ℝ)) / 2 := by
      rw [div_le_div_iff₀ hq_pos_r (by norm_num)]
      nlinarith
    linarith
  have hN1 := sub_ge_zero_of_degSumOrderThreshold0_le hG1.1
  have hnn := mul_nonneg (stemFreeConst_nonneg k) (Real.sqrt_nonneg (Fintype.card V))
  linarith [sq_nonneg (k : ℝ), Nat.cast_nonneg (α := ℝ) k]

/-- **Claim 3.1 (ii)**: under `(G2)` with `2 ≤ k` and `δ(G) < c_k √n`, `G - S` has at most three
connected components. -/
theorem card_component_le_three_of_case2 {k : ℕ} (hk : 2 ≤ k) {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG2 : DegSumCase2 k G)
    (hδ : (G.minDegree : ℝ) < stemFreeConst k * Real.sqrt (Fintype.card V)) :
    Nat.card (G.induce (smallDegSet G (degSumThreshold k G))ᶜ).ConnectedComponent ≤ 3 := by
  have hne := compl_smallDegSet_nonempty hk (Or.inr hG2) hδ
  by_contra! hq_gt
  have hq4 : (4 : ℝ) ≤ (Nat.card (G.induce
      (smallDegSet G (degSumThreshold k G))ᶜ).ConnectedComponent : ℝ) := by
    exact_mod_cast hq_gt
  have hbound := min_component_degree_sum_bound (Or.inr hG2) hδ hne
  dsimp only at hbound
  conv_lhs at hbound => rw [degSumThreshold_eq_of_case2 hG2]
  have hS_lt := ncard_smallDegSet_lt (Or.inr hG2) hδ
  have hS_le_n : ((smallDegSet G (degSumThreshold k G)).ncard : ℝ) ≤ (Fintype.card V : ℝ) := by
    exact_mod_cast (by
      simpa [Set.ncard_univ, Nat.card_eq_fintype_card] using
        Set.ncard_le_ncard (Set.subset_univ (smallDegSet G (degSumThreshold k G))))
  have hfrac : ((Fintype.card V : ℝ) +
        ((Nat.card (G.induce (smallDegSet G (degSumThreshold k G))ᶜ).ConnectedComponent : ℝ) - 1) *
          ((smallDegSet G (degSumThreshold k G)).ncard : ℝ)) /
        (Nat.card (G.induce (smallDegSet G (degSumThreshold k G))ᶜ).ConnectedComponent : ℝ) <
      ((Fintype.card V : ℝ) + 3 * (stemFreeConst k * Real.sqrt (Fintype.card V) + 1)) / 4 := by
    have hq_pos_r : (0 : ℝ) <
        (Nat.card (G.induce (smallDegSet G (degSumThreshold k G))ᶜ).ConnectedComponent : ℝ) := by
      linarith
    have h1 : ((Fintype.card V : ℝ) +
          ((Nat.card (G.induce
            (smallDegSet G (degSumThreshold k G))ᶜ).ConnectedComponent : ℝ) - 1) *
            ((smallDegSet G (degSumThreshold k G)).ncard : ℝ)) /
          (Nat.card (G.induce (smallDegSet G (degSumThreshold k G))ᶜ).ConnectedComponent : ℝ) ≤
        ((Fintype.card V : ℝ) + 3 * ((smallDegSet G (degSumThreshold k G)).ncard : ℝ)) / 4 := by
      rw [div_le_div_iff₀ hq_pos_r (by norm_num)]
      nlinarith
    linarith
  have hN1 := sub_ge_zero_of_degSumOrderThreshold1_le hG2.2.1
  have hnn := mul_nonneg (stemFreeConst_nonneg k) (Real.sqrt_nonneg (Fintype.card V))
  linarith [sq_nonneg (k : ℝ), Nat.cast_nonneg (α := ℝ) k]

/-- **Claim 3.1 (iii)**: under `(G2)` with `2 ≤ k`, `δ(G) < c_k √n`, and `|S| ≤ 3k - 2`, `G - S`
has at most two connected components. -/
theorem card_component_le_two_of_case2_of_ncard_le {k : ℕ} (hk : 2 ≤ k) {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG2 : DegSumCase2 k G)
    (hδ : (G.minDegree : ℝ) < stemFreeConst k * Real.sqrt (Fintype.card V))
    (hS : (smallDegSet G (degSumThreshold k G)).ncard ≤ 3 * k - 2) :
    Nat.card (G.induce (smallDegSet G (degSumThreshold k G))ᶜ).ConnectedComponent ≤ 2 := by
  have hne := compl_smallDegSet_nonempty hk (Or.inr hG2) hδ
  by_contra! hq_gt
  have hq3 : (3 : ℝ) ≤ (Nat.card (G.induce
      (smallDegSet G (degSumThreshold k G))ᶜ).ConnectedComponent : ℝ) := by
    exact_mod_cast hq_gt
  have hbound := min_component_degree_sum_bound (Or.inr hG2) hδ hne
  dsimp only at hbound
  conv_lhs at hbound => rw [degSumThreshold_eq_of_case2 hG2]
  have hS_le_r : ((smallDegSet G (degSumThreshold k G)).ncard : ℝ) ≤ 3 * (k : ℝ) - 2 := by
    have hc : ((smallDegSet G (degSumThreshold k G)).ncard : ℝ) ≤ ((3 * k - 2 : ℕ) : ℝ) :=
      Nat.cast_le.mpr hS
    rw [Nat.cast_sub (by omega)] at hc
    push_cast at hc
    exact hc
  have hS_le_n : ((smallDegSet G (degSumThreshold k G)).ncard : ℝ) ≤ (Fintype.card V : ℝ) := by
    exact_mod_cast (by
      simpa [Set.ncard_univ, Nat.card_eq_fintype_card] using
        Set.ncard_le_ncard (Set.subset_univ (smallDegSet G (degSumThreshold k G))))
  have hfrac : ((Fintype.card V : ℝ) +
        ((Nat.card (G.induce (smallDegSet G (degSumThreshold k G))ᶜ).ConnectedComponent : ℝ) - 1) *
          ((smallDegSet G (degSumThreshold k G)).ncard : ℝ)) /
        (Nat.card (G.induce (smallDegSet G (degSumThreshold k G))ᶜ).ConnectedComponent : ℝ) ≤
      ((Fintype.card V : ℝ) + 6 * (k : ℝ) - 4) / 3 := by
    have hq_pos_r : (0 : ℝ) <
        (Nat.card (G.induce (smallDegSet G (degSumThreshold k G))ᶜ).ConnectedComponent : ℝ) := by
      linarith
    have h1 : ((Fintype.card V : ℝ) +
          ((Nat.card (G.induce
            (smallDegSet G (degSumThreshold k G))ᶜ).ConnectedComponent : ℝ) - 1) *
            ((smallDegSet G (degSumThreshold k G)).ncard : ℝ)) /
          (Nat.card (G.induce (smallDegSet G (degSumThreshold k G))ᶜ).ConnectedComponent : ℝ) ≤
        ((Fintype.card V : ℝ) + 2 * ((smallDegSet G (degSumThreshold k G)).ncard : ℝ)) / 3 := by
      rw [div_le_div_iff₀ hq_pos_r (by norm_num)]
      nlinarith
    linarith
  have hN1 := sub_ge_zero_of_degSumOrderThreshold1_le hG2.2.1
  have hnn := mul_nonneg (stemFreeConst_nonneg k) (Real.sqrt_nonneg (Fintype.card V))
  linarith [sq_nonneg (k : ℝ), Nat.cast_nonneg (α := ℝ) k]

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

/-- **Claim 3.1b**: under `(G1)` or `(G2)` with `2 ≤ k` and
`δ(G) < c_k √n`, if `{u}` (`u ∈ S`) dominates `G - S` and `d_G(u) ≥ k + 1`, then `G` admits a
`[2, k]`-spanning tree. -/
theorem exists_isSpanningStemFreeTree_of_singleton_dominates {k : ℕ} (hk : 2 ≤ k) {V : Type*}
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcase : DegSumCase1 k G ∨ DegSumCase2 k G)
    (hδ : (G.minDegree : ℝ) < stemFreeConst k * Real.sqrt (Fintype.card V))
    {u : V} (huS : u ∈ smallDegSet G (degSumThreshold k G))
    (hdom : DominatesComps G (smallDegSet G (degSumThreshold k G)) {u})
    (hdeg : k + 1 ≤ (G.neighborSet u).ncard) :
    ∃ T : SimpleGraph V, G.IsSpanningStemFreeTree k T := by
  classical
  let s₀ := degSumThreshold k G
  let S := smallDegSet G s₀
  let H := G.induce Sᶜ
  have hcl : G.IsClique S := isClique_smallDegSet (degSumThreshold_le_sigmaTwo hcase)
  have hq_le_three : Nat.card H.ConnectedComponent ≤ 3 := by
    rcases hcase with h1 | h2
    · rw [card_component_eq_one_of_case1 h1 hδ]; omega
    · exact card_component_le_three_of_case2 hk h2 hδ
  have hex_rep : ∀ Q : H.ConnectedComponent, ∃ v : Q.supp, G.Adj u v.1.1 := fun Q ↦ by
    obtain ⟨w, hw, v, hvQ, hadj⟩ := hdom.2 Q
    rw [Set.mem_singleton_iff.mp hw] at hadj
    exact ⟨⟨v, hvQ⟩, hadj⟩
  let vQ : ∀ Q : H.ConnectedComponent, Q.supp := fun Q ↦ (hex_rep Q).choose
  have hvQ_adj : ∀ Q : H.ConnectedComponent, G.Adj u (vQ Q).1.1 := fun Q ↦ (hex_rep Q).choose_spec
  let X₀ : Set V := Set.range fun Q : H.ConnectedComponent ↦ (vQ Q).1.1
  have hinj_vQ : Function.Injective (fun Q : H.ConnectedComponent ↦ (vQ Q).1.1) := fun Q₁ Q₂ h ↦
    ((ConnectedComponent.mem_supp_iff Q₁ _).mp (vQ Q₁).2).symm.trans
      (Subtype.ext h ▸ (ConnectedComponent.mem_supp_iff Q₂ _).mp (vQ Q₂).2)
  have hX₀_sub : X₀ ⊆ G.neighborSet u ∩ Sᶜ := by
    rintro _ ⟨Q, rfl⟩
    exact ⟨hvQ_adj Q, (vQ Q).1.2⟩
  have hX₀_card : X₀.ncard = Nat.card H.ConnectedComponent := by
    rw [Set.ncard_range_of_injective hinj_vQ]
  have hnb_S : G.neighborSet u ∩ S = S \ {u} := by
    ext x
    simp only [Set.mem_inter_iff, mem_neighborSet, Set.mem_sdiff, Set.mem_singleton_iff]
    exact ⟨fun ⟨hadj, hxS⟩ ↦ ⟨hxS, hadj.ne'⟩, fun ⟨hxS, hne⟩ ↦ ⟨hcl huS hxS (Ne.symm hne), hxS⟩⟩
  have hnb_split : (G.neighborSet u ∩ S).ncard + (G.neighborSet u ∩ Sᶜ).ncard =
      (G.neighborSet u).ncard := by
    have hunion : (G.neighborSet u ∩ S) ∪ (G.neighborSet u ∩ Sᶜ) = G.neighborSet u := by
      ext x; simp
    have hdisj : Disjoint (G.neighborSet u ∩ S) (G.neighborSet u ∩ Sᶜ) :=
      Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hx₂.2 hx₁.2
    rw [← Set.ncard_union_eq hdisj, hunion]
  have hnb_compl : (S.ncard - 1) + (G.neighborSet u ∩ Sᶜ).ncard = (G.neighborSet u).ncard := by
    rwa [hnb_S, Set.ncard_sdiff_singleton_of_mem huS] at hnb_split
  let need : ℕ := (k + 1) - (S.ncard - 1)
  have hrem_card : need - X₀.ncard ≤ ((G.neighborSet u ∩ Sᶜ) \ X₀).toFinset.card := by
    rw [Set.toFinset_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq,
      Set.ncard_sdiff hX₀_sub]
    omega
  obtain ⟨X₁fin, hX₁_sub, hX₁_card⟩ := Finset.exists_subset_card_eq hrem_card
  let X₁ : Set V := X₁fin
  let X : Set V := X₀ ∪ X₁
  have hX₁_sub_set : X₁ ⊆ (G.neighborSet u ∩ Sᶜ) \ X₀ := fun _ hx ↦
    Set.mem_toFinset.mp (hX₁_sub hx)
  have hX_sub : X ⊆ G.neighborSet u ∩ Sᶜ :=
    Set.union_subset hX₀_sub (hX₁_sub_set.trans Set.sdiff_subset)
  have hX_disj : Disjoint X₀ X₁ :=
    Set.disjoint_left.mpr fun _ hx₀ hx₁ ↦ (hX₁_sub_set hx₁).2 hx₀
  have hX_card : X.ncard = max X₀.ncard need := by
    rw [Set.ncard_union_eq hX_disj, Set.ncard_coe_finset, hX₁_card]
    omega
  have hX_le_k1 : X.ncard ≤ k + 1 := by
    rw [hX_card, hX₀_card]
    exact max_le (hq_le_three.trans (by omega)) (Nat.sub_le _ _)
  have hsum_ge : k + 1 ≤ (S.ncard - 1) + X.ncard := by rw [hX_card]; omega
  let U_Q : ∀ Q : H.ConnectedComponent, Set Q.supp := fun Q ↦ {z : Q.supp | z.1.1 ∈ X}
  have hex_FQ : ∀ Q : H.ConnectedComponent, ∃ F_Q : SimpleGraph Q.supp,
      F_Q ≤ H.induce Q.supp ∧ F_Q.IsAcyclic ∧ Nat.card F_Q.ConnectedComponent = (U_Q Q).ncard ∧
      ∀ C : F_Q.ConnectedComponent,
        (C.supp ∩ U_Q Q).ncard = 1 ∧ IsGoodTree k {x : C.supp | x.1 ∈ U_Q Q} (F_Q.induce C.supp) :=
    fun Q ↦ by
    have hUQ_ne : (U_Q Q).Nonempty := ⟨vQ Q, Or.inl ⟨Q, rfl⟩⟩
    have hinj_Q : Function.Injective (fun z : Q.supp ↦ z.1.1) := fun _ _ h ↦
      Subtype.ext (Subtype.ext h)
    have hUQ_le : (U_Q Q).ncard ≤ k + 1 := by
      have hsub_Q : (fun z : Q.supp ↦ z.1.1) '' U_Q Q ⊆ X := by
        rintro _ ⟨z, hz, rfl⟩; exact hz
      rw [← Set.ncard_image_of_injective _ hinj_Q]
      exact (Set.ncard_le_ncard hsub_Q).trans hX_le_k1
    have hdeg_Q : stemFreeConst k * Real.sqrt (Fintype.card Q.supp) +
        ((k : ℝ) + 1) * ((U_Q Q).ncard : ℝ) - 1 ≤ ((H.induce Q.supp).minDegree : ℝ) := by
      have hlt := stemFreeConst_mul_sqrt_add_sq_sub_one_lt_minDegree_component hcase hδ Q
      have hUQ_r : ((U_Q Q).ncard : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast hUQ_le
      nlinarith [show (0 : ℝ) ≤ (k : ℝ) + 1 by positivity]
    exact exists_spanningGoodForest hk (connected_induce_supp Q) hUQ_ne hdeg_Q
  let F_Q : ∀ Q : H.ConnectedComponent, SimpleGraph Q.supp := fun Q ↦ (hex_FQ Q).choose
  let _ : Fintype S := Fintype.ofFinite S
  let H_S : SimpleGraph S := starGraph ⟨u, huS⟩
  have hHS_le : H_S ≤ G.induce S := starGraph_le_iff.mpr fun s hne ↦ hcl huS s.2 (by
    intro h; exact hne (Subtype.ext h))
  have hUS : X ⊆ Sᶜ := fun x hx ↦ (hX_sub hx).2
  let attach : X → S := fun _ ↦ ⟨u, huS⟩
  have hadj_att : ∀ x : X, G.Adj x.1 (attach x).1 := fun x ↦ (hX_sub x.2).1.symm
  refine exists_isSpanningStemFreeTree_of_coreTree_and_componentForests ⟨u, huS⟩ hHS_le
    (isTree_starGraph (⟨u, huS⟩ : S)) hUS attach hadj_att F_Q (fun Q ↦ (hex_FQ Q).choose_spec.1)
    (fun Q ↦ (hex_FQ Q).choose_spec.2.2.2) fun s ↦ ?_
  by_cases hsu : s = ⟨u, huS⟩
  · subst hsu
    have h1 : (H_S.neighborSet ⟨u, huS⟩).ncard = S.ncard - 1 := by
      rw [H_S.ncard_neighborSet, degree_starGraph_center, ← Nat.card_eq_fintype_card,
        Nat.card_coe_set_eq]
    have h2 : {x : X | attach x = ⟨u, huS⟩}.ncard = X.ncard := by
      have huniv : {x : X | attach x = ⟨u, huS⟩} = Set.univ := Set.eq_univ_of_forall fun _ ↦ rfl
      rw [huniv, Set.ncard_univ, Nat.card_coe_set_eq]
    rw [h1, h2]
    exact Or.inr hsum_ge
  · have h1 : (H_S.neighborSet s).ncard = 1 := by
      rw [H_S.ncard_neighborSet, degree_starGraph_of_ne_center hsu]
    have h2 : {x : X | attach x = s}.ncard = 0 := by
      have hemp : {x : X | attach x = s} = ∅ :=
        Set.eq_empty_of_forall_notMem fun _ h ↦ hsu h.symm
      rw [hemp, Set.ncard_empty]
    rw [h1, h2]
    exact Or.inl rfl

/-- The neighborhood `A_Q = {u ∈ S | N_G(u) ∩ V(Q) ≠ ∅}` of a component `Q` of `G - S` inside
`S`. -/
def compNeighbors {V : Type*} (G : SimpleGraph V) (S : Set V)
    (Q : (G.induce Sᶜ).ConnectedComponent) : Set V :=
  {u ∈ S | ∃ v ∈ Q.supp, G.Adj u v.1}

theorem compNeighbors_def {V : Type*} (G : SimpleGraph V) (S : Set V)
    (Q : (G.induce Sᶜ).ConnectedComponent) :
    compNeighbors G S Q = {u ∈ S | ∃ v ∈ Q.supp, G.Adj u v.1} := by rfl

@[simp, grind =]
theorem mem_compNeighbors_iff {V : Type*} {G : SimpleGraph V} {S : Set V}
    {Q : (G.induce Sᶜ).ConnectedComponent} {u : V} :
    u ∈ compNeighbors G S Q ↔ u ∈ S ∧ ∃ v ∈ Q.supp, G.Adj u v.1 := Iff.rfl

theorem compNeighbors_subset {V : Type*} {G : SimpleGraph V} {S : Set V}
    {Q : (G.induce Sᶜ).ConnectedComponent} : compNeighbors G S Q ⊆ S := fun _ h ↦ h.1

private lemma walk_meets_compNeighbors {V : Type*} {G : SimpleGraph V} {S : Set V}
    (Q : (G.induce Sᶜ).ConnectedComponent) :
    ∀ {a b : V} (p : G.Walk a b) (ha : a ∉ S), (⟨a, ha⟩ : ↥(Sᶜ : Set V)) ∈ Q.supp →
      (b ∈ S ∨ ∃ hb : b ∉ S, (⟨b, hb⟩ : ↥(Sᶜ : Set V)) ∉ Q.supp) →
      ∃ w ∈ p.support, w ∈ compNeighbors G S Q
  | a, _, .nil, ha, haQ, hor => by
    rcases hor with hbS | ⟨hb, hbQ⟩
    · exact absurd hbS ha
    · exact absurd haQ hbQ
  | a, _, .cons (v := z) hadj q, ha, haQ, hor => by
    by_cases hzS : z ∈ S
    · exact ⟨z, List.mem_cons_of_mem a q.start_mem_support, hzS, ⟨a, ha⟩, haQ, hadj.symm⟩
    · obtain ⟨w, hw, hwA⟩ :=
        walk_meets_compNeighbors Q q hzS (Q.mem_supp_of_adj_mem_supp haQ hadj) hor
      exact ⟨w, List.mem_cons_of_mem a hw, hwA⟩

/-- **Claim 3.2**: under `(G2)` with `2 ≤ k`, `G` connected, and
`δ(G) < c_k √n`, if every vertex in `A_Q` has degree at most `k`, then `|𝒬| = 1` and `A_Q = S`. -/
theorem card_component_eq_one_and_compNeighbors_eq_of_case2 {k : ℕ} (hk : 2 ≤ k) {V : Type*}
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    (hG2 : DegSumCase2 k G)
    (hδ : (G.minDegree : ℝ) < stemFreeConst k * Real.sqrt (Fintype.card V))
    (Q : (G.induce (smallDegSet G (degSumThreshold k G))ᶜ).ConnectedComponent)
    (hle : ∀ u ∈ compNeighbors G (smallDegSet G (degSumThreshold k G)) Q,
      (G.neighborSet u).ncard ≤ k) :
    Nat.card (G.induce (smallDegSet G (degSumThreshold k G))ᶜ).ConnectedComponent = 1 ∧
      compNeighbors G (smallDegSet G (degSumThreshold k G)) Q =
        smallDegSet G (degSumThreshold k G) := by
  classical
  let s₀ := degSumThreshold k G
  let S := smallDegSet G s₀
  let H := G.induce Sᶜ
  let A_Q := compNeighbors G S Q
  have hcl : G.IsClique S := isClique_smallDegSet (degSumThreshold_le_sigmaTwo (Or.inr hG2))
  have hq_pos : 1 ≤ Nat.card H.ConnectedComponent := by
    have hne := compl_smallDegSet_nonempty hk (Or.inr hG2) hδ
    exact Nat.card_pos_iff.mpr ⟨hne, inferInstance⟩
  by_contra hnot
  have hdisj_or : 2 ≤ Nat.card H.ConnectedComponent ∨ A_Q ≠ S := by
    by_contra hno
    push Not at hno
    have hq1 :
        Nat.card (G.induce (smallDegSet G (degSumThreshold k G))ᶜ).ConnectedComponent = 1 := by
      dsimp only [H, S, s₀] at hq_pos hno
      omega
    exact hnot ⟨hq1, hno.2⟩
  obtain ⟨v₀, hv₀Q⟩ := Q.nonempty_supp
  have hcut : IsCutset G A_Q := by
    rcases hdisj_or with hq2 | hAS
    · have hnt : Nontrivial H.ConnectedComponent := by
        let _ : Fintype H.ConnectedComponent := Fintype.ofFinite _
        rw [Nat.card_eq_fintype_card] at hq2
        exact Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨Q', hQ'ne⟩ := exists_ne Q
      obtain ⟨v', hv'Q'⟩ := Q'.nonempty_supp
      refine isCutset_iff.mpr ⟨v₀.1, v'.1, isVertexSep_iff.mpr ⟨?_, ?_, fun p ↦ ?_⟩⟩
      · exact fun hvA ↦ v₀.2 (compNeighbors_subset hvA)
      · exact fun hvA ↦ v'.2 (compNeighbors_subset hvA)
      · refine walk_meets_compNeighbors Q p v₀.2 hv₀Q (Or.inr ⟨v'.2, fun hmem ↦ hQ'ne ?_⟩)
        exact ((ConnectedComponent.mem_supp_iff Q' v').mp hv'Q').symm.trans
          ((ConnectedComponent.mem_supp_iff Q v').mp hmem)
    · have hex : ∃ u₁ ∈ S, u₁ ∉ A_Q := by
        by_contra! hall
        exact hAS (Set.Subset.antisymm compNeighbors_subset hall)
      obtain ⟨u₁, hu₁S, hu₁A⟩ := hex
      refine isCutset_iff.mpr ⟨v₀.1, u₁, isVertexSep_iff.mpr ⟨?_, hu₁A, fun p ↦ ?_⟩⟩
      · exact fun hvA ↦ v₀.2 (compNeighbors_subset hvA)
      · exact walk_meets_compNeighbors Q p v₀.2 hv₀Q (Or.inl hu₁S)
  have hdeg2 : ∀ u ∈ A_Q, 2 ≤ (G.neighborSet u).ncard := fun u huA ↦ by
    obtain ⟨v, hvQ, hadj_v⟩ := (mem_compNeighbors_iff.mp huA).2
    by_cases hS2 : 2 ≤ S.ncard
    · have hex_w : ∃ w ∈ S, w ≠ u := by
        by_contra! hall
        have hsub : S ⊆ {u} := fun w hw ↦ hall w hw
        have := Set.ncard_le_ncard hsub
        rw [Set.ncard_singleton] at this
        omega
      obtain ⟨w, hwS, hwu⟩ := hex_w
      have hpair : ({v.1, w} : Set V) ⊆ G.neighborSet u := by
        rintro x (rfl | rfl)
        · exact hadj_v
        · exact hcl huA.1 hwS hwu.symm
      have hne_vw : v.1 ≠ w := fun h ↦ v.2 (h ▸ hwS)
      exact (Set.ncard_pair hne_vw).symm.trans_le (Set.ncard_le_ncard hpair)
    · have hSu : S = {u} := by
        ext w
        refine ⟨fun hwS ↦ ?_, fun hwu ↦ hwu ▸ huA.1⟩
        by_contra hne
        have hsub : ({u, w} : Set V) ⊆ S := by rintro z (rfl | rfl) <;> [exact huA.1; exact hwS]
        have := Set.ncard_le_ncard hsub
        rw [Set.ncard_pair (Ne.symm hne)] at this
        omega
      have hAS : A_Q = S := Set.Subset.antisymm compNeighbors_subset (fun w hw ↦ by
        rw [hSu, Set.mem_singleton_iff] at hw; exact hw ▸ huA)
      have hq2 : 2 ≤ Nat.card H.ConnectedComponent := hdisj_or.resolve_right (not_not.mpr hAS)
      have hnt : Nontrivial H.ConnectedComponent := by
        let _ : Fintype H.ConnectedComponent := Fintype.ofFinite _
        rw [Nat.card_eq_fintype_card] at hq2
        exact Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨Q', hQ'ne⟩ := exists_ne Q
      obtain ⟨w, hwS, v', hv'Q', hadj_v'⟩ := (dominatesComps_self hconn ⟨u, huA.1⟩).2 Q'
      have hwu : w = u := by rwa [hSu, Set.mem_singleton_iff] at hwS
      rw [hwu] at hadj_v'
      have hne_vv' : v.1 ≠ v'.1 := fun h ↦ hQ'ne
        (((ConnectedComponent.mem_supp_iff Q' v').mp hv'Q').symm.trans
          (Subtype.ext h ▸ (ConnectedComponent.mem_supp_iff Q v).mp hvQ))
      have hpair : ({v.1, v'.1} : Set V) ⊆ G.neighborSet u := by
        rintro x (rfl | rfl) <;> assumption
      exact (Set.ncard_pair hne_vv').symm.trans_le (Set.ncard_le_ncard hpair)
  exact hG2.2.2.2 ⟨A_Q, isBlockingSet_iff.mpr ⟨hcut, fun u hu ↦ ⟨hdeg2 u hu, hle u hu⟩⟩⟩

end DominationAndClaims

end Papers.arxiv_2303_03762
