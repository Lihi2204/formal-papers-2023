module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anupam Mondal, Pritam Chandra Pramanik, "A
   note on an application of discrete Morse theoretic techniques on the complex of disconnected
   graphs", arXiv:2305.08086, https://arxiv.org/abs/2305.08086, DOI:
   https://doi.org/10.1016/j.exco.2025.100174. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.DiscreteMorse.Basic
public import Papers.arxiv_2305_08086.Complex
public import Papers.arxiv_2305_08086.VectorField

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Papers.arxiv_2305_08086.IncreasingForest

/-!
# Counterexamples to Forman's Stage-Monotonicity Claim

Formalizes Section 4 of Mondal and Pramanik (`arXiv:2305.08086`), giving Forman's stage-monotonicity
claim (`FormanClaim`) and both explicit counterexamples showing that `FormanClaim` fails on the
complex of disconnected labelled graphs (`n = 5` and `n = 4`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2305_08086.FormanClaim`, `Papers.arxiv_2305_08086.formanClaim_iff`:
  the claim that if `(α₀, β₀)` in a `VPath 0` (`α₀, β₀, α₁`) is first paired at stage `i ≥ 3`, then
  either `α₁` is a head in stage `i` or `α₁` is paired in stage `i - 1`.
- `Papers.arxiv_2305_08086.counter1Alpha0`, `Papers.arxiv_2305_08086.counter1Beta0`,
  `Papers.arxiv_2305_08086.counter1Alpha1`, `Papers.arxiv_2305_08086.counter1Beta1`,
  `Papers.arxiv_2305_08086.counter1VPath`, `Papers.arxiv_2305_08086.not_formanClaim_five`:
  the `n = 5` counterexample where `(α₀, β₀)` is first paired at stage `3`, while `α₁` is not a
  head and `(α₁, β₁)` is first paired at stage `4`.
- `Papers.arxiv_2305_08086.counter2Alpha0`, `Papers.arxiv_2305_08086.counter2Beta0`,
  `Papers.arxiv_2305_08086.counter2Alpha1Left`,
  `Papers.arxiv_2305_08086.counter2Alpha1Right`,
  `Papers.arxiv_2305_08086.counter2VPathLeft`,
  `Papers.arxiv_2305_08086.counter2VPathRight`,
  `Papers.arxiv_2305_08086.counter2_alpha1_cases`,
  `Papers.arxiv_2305_08086.not_formanClaim_four`:
  the `n = 4` counterexample where `(α₀, β₀)` is first paired at stage `3`, and both possible
  successors `α₁` are critical (unpaired in `vf`).

## Source correspondence

- `main.tex`, Section 4 (L149--333):
  - `Claim` `\label{claim-forman}` (L151--153): `FormanClaim`, `formanClaim_iff`.
  - `Counterexample 1` (`n = 5`, Figure `\ref{counter}`, L155--246): `counter1Alpha0`,
    `counter1Beta0`, `counter1Alpha1`, `counter1Beta1`, `counter1_pair0_mem_vfThree`,
    `counter1_pair0_notMem_vfTwo`, `counter1VPath`, `counter1_alpha1_not_isHead`,
    `counter1_pair1_mem_vfFour`, `counter1_pair1_notMem_vfThree`, `not_formanClaim_five`.
  - `Counterexample 2` (`n = 4`, Figure `\ref{counter2}`, L248--333): `counter2Alpha0`,
    `counter2Beta0`, `counter2Alpha1Left`, `counter2Alpha1Right`, `counter2_pair0_mem_vfThree`,
    `counter2_pair0_notMem_vfTwo`, `counter2_alpha1_cases`, `counter2_isCritical_left`,
    `counter2_isCritical_right`, `counter2VPathLeft`, `counter2VPathRight`,
    `not_formanClaim_four`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_08086

open Finset SimpleGraph PreAbstractSimplicialComplex DiscreteVectorField

/-! ### 1. Forman's stage-monotonicity claim -/

/-- Forman's stage-monotonicity claim for `vf`: for every `V`-path `α₀, β₀, α₁` of length `1` and
every stage `i ≥ 3` (`i ≤ n`), if `(α₀, β₀)` is first paired at stage `i` (i.e., belongs to
`vfStage hn i _` and not to `vfStage hn (i - 1) _`), then either `α₁` is the head of a pair in
stage `i` or `α₁` is already paired in stage `i - 1`. -/
def FormanClaim {n : ℕ} (hn : 3 ≤ n) : Prop :=
  ∀ (γ : (vf hn).VPath 0) (i : ℕ) (hi : 3 ≤ i ∧ i ≤ n),
    (γ.alpha 0, γ.beta 0) ∈ vfStage hn i ⟨by omega, hi.2⟩ →
    (γ.alpha 0, γ.beta 0) ∉ vfStage hn (i - 1) ⟨by omega, by omega⟩ →
    (vfStage hn i ⟨by omega, hi.2⟩).IsHead (γ.alpha 1) ∨
      (vfStage hn (i - 1) ⟨by omega, by omega⟩).IsPaired (γ.alpha 1)

/-- Definitional characterization of `FormanClaim`. -/
@[grind =]
theorem formanClaim_iff {n : ℕ} (hn : 3 ≤ n) :
    FormanClaim hn ↔
      ∀ (γ : (vf hn).VPath 0) (i : ℕ) (hi : 3 ≤ i ∧ i ≤ n),
        (γ.alpha 0, γ.beta 0) ∈ vfStage hn i ⟨by omega, hi.2⟩ →
        (γ.alpha 0, γ.beta 0) ∉ vfStage hn (i - 1) ⟨by omega, by omega⟩ →
        (vfStage hn i ⟨by omega, hi.2⟩).IsHead (γ.alpha 1) ∨
          (vfStage hn (i - 1) ⟨by omega, by omega⟩).IsPaired (γ.alpha 1) := by
  rfl

/-! ### 2. Small-graph component counting and `VPath 0` helpers -/

private theorem eq_of_reachable_of_isolated {V : Type*} {G : SimpleGraph V} {u v : V}
    (hisol : ∀ w : V, ¬ G.Adj u w) (hr : G.Reachable u v) : u = v := by
  rcases hr with ⟨p⟩
  cases p with
  | nil => rfl
  | cons hadj _ => exact (hisol _ hadj).elim

private theorem not_reachable_of_isolated {V : Type*} {G : SimpleGraph V} {u v : V}
    (hisol : ∀ w : V, ¬ G.Adj u w) (hne : u ≠ v) : ¬ G.Reachable u v :=
  fun hr ↦ hne (eq_of_reachable_of_isolated hisol hr)

private theorem numComponents_eq_two_of_cover {n : ℕ} (G : SimpleGraph (Fin n)) {r₀ r₁ : Fin n}
    (hnot : ¬ G.Reachable r₀ r₁) (hcov : ∀ v : Fin n, G.Reachable r₀ v ∨ G.Reachable r₁ v) :
    numComponents G = 2 := by
  classical
  let _ : Fintype G.ConnectedComponent := Fintype.ofFinite _
  let c0 := G.connectedComponentMk r₀; let c1 := G.connectedComponentMk r₁
  have hc01 : c0 ≠ c1 := fun h ↦ hnot (ConnectedComponent.eq.mp h)
  have huniv : (Finset.univ : Finset G.ConnectedComponent) = {c0, c1} := by
    ext c; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    refine ConnectedComponent.ind (fun v ↦ ?_) c
    simp only [c0, c1, ConnectedComponent.eq]; exact (hcov v).imp Reachable.symm Reachable.symm
  rw [numComponents_def, Nat.card_eq_fintype_card, ← Finset.card_univ, huniv,
    Finset.card_pair hc01]

private theorem numComponents_eq_three_of_cover {n : ℕ} (G : SimpleGraph (Fin n))
    {r₀ r₁ r₂ : Fin n} (h01 : ¬ G.Reachable r₀ r₁) (h02 : ¬ G.Reachable r₀ r₂)
    (h12 : ¬ G.Reachable r₁ r₂)
    (hcov : ∀ v : Fin n, G.Reachable r₀ v ∨ G.Reachable r₁ v ∨ G.Reachable r₂ v) :
    numComponents G = 3 := by
  classical
  let _ : Fintype G.ConnectedComponent := Fintype.ofFinite _
  let c0 := G.connectedComponentMk r₀
  let c1 := G.connectedComponentMk r₁; let c2 := G.connectedComponentMk r₂
  have hc01 : c0 ≠ c1 := fun h ↦ h01 (ConnectedComponent.eq.mp h)
  have hc02 : c0 ≠ c2 := fun h ↦ h02 (ConnectedComponent.eq.mp h)
  have hc12 : c1 ≠ c2 := fun h ↦ h12 (ConnectedComponent.eq.mp h)
  have hnot0 : c0 ∉ ({c1, c2} : Finset G.ConnectedComponent) := by
    simp [Finset.mem_insert, Finset.mem_singleton, hc01, hc02]
  have huniv : (Finset.univ : Finset G.ConnectedComponent) = {c0, c1, c2} := by
    ext c; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    refine ConnectedComponent.ind (fun v ↦ ?_) c
    simp only [c0, c1, c2, ConnectedComponent.eq]
    rcases hcov v with h | h | h
    · exact Or.inl h.symm
    · exact Or.inr (Or.inl h.symm)
    · exact Or.inr (Or.inr h.symm)
  rw [numComponents_def, Nat.card_eq_fintype_card, ← Finset.card_univ, huniv,
    Finset.card_insert_of_notMem hnot0, Finset.card_pair hc12]

private theorem mem_and_not_isPaired_vfTwo_of_cover {n : ℕ} (hn : 3 ≤ n)
    {E : Finset (GraphEdge n)} (hne : E.Nonempty)
    (hisol : ∀ w : Fin n, ¬ (graphOfEdges E).Adj ⟨0, by omega⟩ w)
    (hcov : ∀ v : Fin n, (graphOfEdges E).Reachable ⟨0, by omega⟩ v ∨
      (graphOfEdges E).Reachable ⟨1, by omega⟩ v) :
    E ∈ disconnectedGraphComplex n ∧ ¬ (vfStage hn 2 ⟨le_rfl, by omega⟩).IsPaired E := by
  have hnot01 : ¬ (graphOfEdges E).Reachable ⟨0, by omega⟩ ⟨1, by omega⟩ :=
    not_reachable_of_isolated hisol (by simp [Fin.ext_iff])
  have hnum := numComponents_eq_two_of_cover (graphOfEdges E) hnot01 hcov
  have hmem : E ∈ disconnectedGraphComplex n :=
    mem_disconnectedGraphComplex_iff.mpr
      ⟨hne, by rw [connected_iff_numComponents_eq_one, hnum]; omega⟩
  rw [vfStage_two, not_isPaired_vfTwo_iff_of_mem hn hmem]
  exact ⟨hmem, hnum, hnot01⟩

private theorem cover_two_of_subset {n : ℕ} {E₁ E₂ : Finset (GraphEdge n)} (hsub : E₁ ⊆ E₂)
    {r₀ r₁ : Fin n} (hcov : ∀ v : Fin n, (graphOfEdges E₁).Reachable r₀ v ∨
      (graphOfEdges E₁).Reachable r₁ v) (v : Fin n) :
    (graphOfEdges E₂).Reachable r₀ v ∨ (graphOfEdges E₂).Reachable r₁ v :=
  (hcov v).imp (fun h ↦ h.mono (graphOfEdges_mono hsub))
    (fun h ↦ h.mono (graphOfEdges_mono hsub))

private theorem notMem_vfTwo_of_not_adj_zero_one {n : ℕ} (hn : 3 ≤ n)
    {α β : Finset (GraphEdge n)} (hnot : ¬ (graphOfEdges β).Adj ⟨0, by omega⟩ ⟨1, by omega⟩) :
    (α, β) ∉ vfStage hn 2 ⟨le_rfl, by omega⟩ := by
  rw [vfStage_two, mem_vfTwo_iff]
  rintro ⟨_, _, hβ, _⟩
  have hmem : edgeZeroOne (by omega) ∈ β := by
    dsimp only at hβ; rw [hβ]; exact Finset.mem_insert_self _ _
  rw [edgeZeroOne_def] at hmem
  exact hnot ((graphOfEdges_adj_of_ne β (by simp [Fin.ext_iff])).mpr hmem)

private def mkVPathZero {n : ℕ} (hn : 3 ≤ n) (α₀ β₀ α₁ : Finset (GraphEdge n))
    (hp : (α₀, β₀) ∈ vfStage hn 3 ⟨by omega, hn⟩)
    (hsub : α₁ ⊆ β₀) (hcard : α₁.card = α₀.card) (hne : α₁ ≠ α₀) : (vf hn).VPath 0 where
  alpha i := if i.val = 0 then α₀ else α₁
  beta _ := β₀
  paired i := by
    fin_cases i; rw [vf_def]
    exact vfStage_mono hn ⟨by omega, hn⟩ ⟨by omega, le_rfl⟩ hn hp
  next_ssubset i := by
    fin_cases i; change α₁ ⊂ β₀
    refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq ↦ ?_⟩
    have hpair : (α₀, β₀) ∈ vf hn := by
      rw [vf_def]; exact vfStage_mono hn ⟨by omega, hn⟩ ⟨by omega, le_rfl⟩ hn hp
    have hc := (vf hn).card_eq_succ hpair
    rw [← heq, hcard] at hc; omega
  next_card i := by fin_cases i; exact hcard
  next_ne i := by fin_cases i; exact hne

/-! ### 3. Counterexample 1 (`n = 5`) -/

/-- First `2`-simplex `α₀ = {(1, 3), (3, 4), (4, 2)}` on `Fin 5` in the `n = 5` counterexample. -/
def counter1Alpha0 : Finset (GraphEdge 5) :=
  { edgeMk 1 3 (by decide), edgeMk 3 4 (by decide), edgeMk 4 2 (by decide) }

/-- Definitional equation for `counter1Alpha0`. -/
theorem counter1Alpha0_def :
    counter1Alpha0 =
      { edgeMk 1 3 (by decide), edgeMk 3 4 (by decide), edgeMk 4 2 (by decide) } := by
  rfl

/-- Paired `3`-simplex `β₀ = {(1, 3), (3, 4), (4, 2), (2, 1)}` on `Fin 5` in the `n = 5`
counterexample. -/
def counter1Beta0 : Finset (GraphEdge 5) :=
  { edgeMk 1 3 (by decide), edgeMk 3 4 (by decide), edgeMk 4 2 (by decide),
    edgeMk 2 1 (by decide) }

/-- Definitional equation for `counter1Beta0`. -/
theorem counter1Beta0_def :
    counter1Beta0 =
      { edgeMk 1 3 (by decide), edgeMk 3 4 (by decide), edgeMk 4 2 (by decide),
        edgeMk 2 1 (by decide) } := by
  rfl

/-- Second `2`-simplex `α₁ = {(3, 4), (4, 2), (2, 1)}` on `Fin 5` in the `n = 5`
counterexample. -/
def counter1Alpha1 : Finset (GraphEdge 5) :=
  { edgeMk 3 4 (by decide), edgeMk 4 2 (by decide), edgeMk 2 1 (by decide) }

/-- Definitional equation for `counter1Alpha1`. -/
theorem counter1Alpha1_def :
    counter1Alpha1 =
      { edgeMk 3 4 (by decide), edgeMk 4 2 (by decide), edgeMk 2 1 (by decide) } := by
  rfl

/-- Paired `3`-simplex `β₁ = {(3, 4), (4, 2), (2, 1), (2, 3)}` on `Fin 5` in the `n = 5`
counterexample. -/
def counter1Beta1 : Finset (GraphEdge 5) :=
  { edgeMk 3 4 (by decide), edgeMk 4 2 (by decide), edgeMk 2 1 (by decide),
    edgeMk 2 3 (by decide) }

/-- Definitional equation for `counter1Beta1`. -/
theorem counter1Beta1_def :
    counter1Beta1 =
      { edgeMk 3 4 (by decide), edgeMk 4 2 (by decide), edgeMk 2 1 (by decide),
        edgeMk 2 3 (by decide) } := by
  rfl

private theorem counter1Alpha0_reach_one (v : Fin 5) :
    (graphOfEdges counter1Alpha0).Reachable 0 v ∨
      (graphOfEdges counter1Alpha0).Reachable 1 v := by
  have h13 : (graphOfEdges counter1Alpha0).Adj 1 3 :=
    (graphOfEdges_adj_of_ne _ (by decide)).mpr (by simp [counter1Alpha0_def])
  have h34 : (graphOfEdges counter1Alpha0).Adj 3 4 :=
    (graphOfEdges_adj_of_ne _ (by decide)).mpr (by simp [counter1Alpha0_def])
  have h42 : (graphOfEdges counter1Alpha0).Adj 4 2 :=
    (graphOfEdges_adj_of_ne _ (by decide)).mpr (by simp [counter1Alpha0_def])
  fin_cases v
  · exact Or.inl Reachable.rfl
  · exact Or.inr Reachable.rfl
  · exact Or.inr ((h13.reachable.trans h34.reachable).trans h42.reachable)
  · exact Or.inr h13.reachable
  · exact Or.inr (h13.reachable.trans h34.reachable)

private theorem counter1Beta0_zero_isolated (w : Fin 5) :
    ¬ (graphOfEdges counter1Beta0).Adj 0 w := by
  intro hadj; rw [graphOfEdges_adj] at hadj; obtain ⟨_, hw⟩ := hadj
  simp [counter1Beta0_def, Fin.ext_iff] at hw

/-- In the `n = 5` counterexample, `(α₀, β₀)` is paired at stage `3`. -/
theorem counter1_pair0_mem_vfThree :
    (counter1Alpha0, counter1Beta0) ∈ vfStage (by omega : 3 ≤ 5) 3 ⟨by omega, by omega⟩ := by
  have h0α : ∀ w : Fin 5, ¬ (graphOfEdges counter1Alpha0).Adj 0 w := fun w hadj ↦ by
    rw [graphOfEdges_adj] at hadj; obtain ⟨_, hw⟩ := hadj
    simp [counter1Alpha0_def, Fin.ext_iff] at hw
  have hα := mem_and_not_isPaired_vfTwo_of_cover (by omega : 3 ≤ 5)
    ⟨edgeMk 1 3 (by decide), by simp [counter1Alpha0_def]⟩ h0α counter1Alpha0_reach_one
  have hsub : counter1Alpha0 ⊆ counter1Beta0 := by
    intro e he; rw [counter1Alpha0_def] at he; rw [counter1Beta0_def]
    simp only [Finset.mem_insert, Finset.mem_singleton] at he ⊢; tauto
  have hβ := mem_and_not_isPaired_vfTwo_of_cover (by omega : 3 ≤ 5)
    ⟨edgeMk 1 3 (by decide), by simp [counter1Beta0_def]⟩
    counter1Beta0_zero_isolated (cover_two_of_subset hsub counter1Alpha0_reach_one)
  rw [mem_vfStage_succ_iff (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩]
  refine Or.inr ⟨(1 : Fin 5), by decide, hα.1, hα.2,
    by simp [counter1Alpha0_def, Fin.ext_iff], ?_, hβ.1, hβ.2⟩
  have he : edgeMk (1 : Fin 5) ⟨2, by omega⟩ (by simp [Fin.ext_iff]) =
      edgeMk 2 1 (by decide) := by simp [Fin.ext_iff]
  rw [he, counter1Beta0_def, counter1Alpha0_def]
  ext e; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

/-- In the `n = 5` counterexample, `(α₀, β₀)` is not paired at stage `2` (`vfTwo`). -/
theorem counter1_pair0_notMem_vfTwo :
    (counter1Alpha0, counter1Beta0) ∉ vfStage (by omega : 3 ≤ 5) 2 ⟨by omega, by omega⟩ :=
  notMem_vfTwo_of_not_adj_zero_one (by omega) (counter1Beta0_zero_isolated 1)

private theorem counter1Alpha1_reach_one (v : Fin 5) :
    (graphOfEdges counter1Alpha1).Reachable 0 v ∨
      (graphOfEdges counter1Alpha1).Reachable 1 v := by
  have h12 : (graphOfEdges counter1Alpha1).Adj 1 2 :=
    (graphOfEdges_adj_of_ne _ (by decide)).mpr (by simp [counter1Alpha1_def])
  have h24 : (graphOfEdges counter1Alpha1).Adj 2 4 :=
    (graphOfEdges_adj_of_ne _ (by decide)).mpr (by simp [counter1Alpha1_def])
  have h43 : (graphOfEdges counter1Alpha1).Adj 4 3 :=
    (graphOfEdges_adj_of_ne _ (by decide)).mpr (by simp [counter1Alpha1_def])
  fin_cases v
  · exact Or.inl Reachable.rfl
  · exact Or.inr Reachable.rfl
  · exact Or.inr h12.reachable
  · exact Or.inr ((h12.reachable.trans h24.reachable).trans h43.reachable)
  · exact Or.inr (h12.reachable.trans h24.reachable)

private theorem counter1Alpha1_mem : counter1Alpha1 ∈ disconnectedGraphComplex 5 := by
  have h0 : ∀ w : Fin 5, ¬ (graphOfEdges counter1Alpha1).Adj 0 w := fun w hadj ↦ by
    rw [graphOfEdges_adj] at hadj; obtain ⟨_, hw⟩ := hadj
    simp [counter1Alpha1_def, Fin.ext_iff] at hw
  exact (mem_and_not_isPaired_vfTwo_of_cover (by omega : 3 ≤ 5)
    ⟨edgeMk 3 4 (by decide), by simp [counter1Alpha1_def]⟩ h0 counter1Alpha1_reach_one).1

private theorem counter1Alpha1_erase_eq :
    counter1Alpha1.erase (edgeMk 1 2 (by decide)) =
      { edgeMk 3 4 (by decide), edgeMk 4 2 (by decide) } := by
  rw [counter1Alpha1_def, Finset.erase_insert_of_ne (by simp [Fin.ext_iff]),
    Finset.erase_insert_of_ne (by simp [Fin.ext_iff]),
    ← edgeMk_comm (1 : Fin 5) 2 (by decide), Finset.erase_singleton]
  simp

private theorem counter1Alpha1_erase_reach (v : Fin 5) :
    let G := graphOfEdges (counter1Alpha1.erase (edgeMk 1 2 (by decide)))
    G.Reachable 0 v ∨ G.Reachable 1 v ∨ G.Reachable 2 v := by
  have h24 : (graphOfEdges (counter1Alpha1.erase (edgeMk 1 2 (by decide)))).Adj 2 4 :=
    (graphOfEdges_adj_of_ne _ (by decide)).mpr (by simp [counter1Alpha1_erase_eq])
  have h43 : (graphOfEdges (counter1Alpha1.erase (edgeMk 1 2 (by decide)))).Adj 4 3 :=
    (graphOfEdges_adj_of_ne _ (by decide)).mpr (by simp [counter1Alpha1_erase_eq])
  fin_cases v
  · exact Or.inl Reachable.rfl
  · exact Or.inr (Or.inl Reachable.rfl)
  · exact Or.inr (Or.inr Reachable.rfl)
  · exact Or.inr (Or.inr (h24.reachable.trans h43.reachable))
  · exact Or.inr (Or.inr h24.reachable)

private theorem counter1Alpha1_not_isPaired_vfThree :
    ¬ (vfStage (by omega : 3 ≤ 5) 3 ⟨by omega, by omega⟩).IsPaired counter1Alpha1 := by
  rw [not_isPaired_vfStage_three_iff (by omega) counter1Alpha1_mem]; right
  let e12 := edgeMk (1 : Fin 5) (2 : Fin 5) (by decide)
  let G := graphOfEdges (counter1Alpha1.erase e12)
  have h0isol : ∀ w : Fin 5, ¬ G.Adj 0 w := fun w hadj ↦ by
    rw [graphOfEdges_adj] at hadj; obtain ⟨_, hw⟩ := hadj
    simp [e12, counter1Alpha1_erase_eq, Fin.ext_iff] at hw
  have h1isol : ∀ w : Fin 5, ¬ G.Adj 1 w := fun w hadj ↦ by
    rw [graphOfEdges_adj] at hadj; obtain ⟨_, hw⟩ := hadj
    simp [e12, counter1Alpha1_erase_eq, Fin.ext_iff] at hw
  have h01 := not_reachable_of_isolated h0isol (by decide : (0 : Fin 5) ≠ 1)
  have h02 := not_reachable_of_isolated h0isol (by decide : (0 : Fin 5) ≠ 2)
  have h12 := not_reachable_of_isolated h1isol (by decide : (1 : Fin 5) ≠ 2)
  refine ⟨by simp [counter1Alpha1_def], by simp [counter1Alpha1_def, Fin.ext_iff],
    numComponents_eq_three_of_cover G h01 h02 h12 counter1Alpha1_erase_reach, h01, h02, h12⟩

private theorem counter1Alpha1_subset_counter1Beta1 : counter1Alpha1 ⊆ counter1Beta1 := by
  intro e he; rw [counter1Alpha1_def] at he; rw [counter1Beta1_def]
  simp only [Finset.mem_insert, Finset.mem_singleton] at he ⊢; tauto

private theorem counter1Beta1_mem : counter1Beta1 ∈ disconnectedGraphComplex 5 := by
  have h0 : ∀ w : Fin 5, ¬ (graphOfEdges counter1Beta1).Adj 0 w := fun w hadj ↦ by
    rw [graphOfEdges_adj] at hadj; obtain ⟨_, hw⟩ := hadj
    simp [counter1Beta1_def, Fin.ext_iff] at hw
  exact (mem_and_not_isPaired_vfTwo_of_cover (by omega : 3 ≤ 5)
    ⟨edgeMk 3 4 (by decide), by simp [counter1Beta1_def]⟩
    h0 (cover_two_of_subset counter1Alpha1_subset_counter1Beta1 counter1Alpha1_reach_one)).1

private theorem counter1Beta1_erase_eq :
    counter1Beta1.erase (edgeMk 1 2 (by decide)) =
      { edgeMk 3 4 (by decide), edgeMk 4 2 (by decide), edgeMk 2 3 (by decide) } := by
  rw [counter1Beta1_def, Finset.erase_insert_of_ne (by simp [Fin.ext_iff]),
    Finset.erase_insert_of_ne (by simp [Fin.ext_iff]),
    ← edgeMk_comm (1 : Fin 5) 2 (by decide), Finset.erase_insert (by simp [Fin.ext_iff])]

private theorem counter1Beta1_not_isPaired_vfThree :
    ¬ (vfStage (by omega : 3 ≤ 5) 3 ⟨by omega, by omega⟩).IsPaired counter1Beta1 := by
  rw [not_isPaired_vfStage_three_iff (by omega) counter1Beta1_mem]; right
  let e12 := edgeMk (1 : Fin 5) (2 : Fin 5) (by decide)
  let G := graphOfEdges (counter1Beta1.erase e12)
  have h0isol : ∀ w : Fin 5, ¬ G.Adj 0 w := fun w hadj ↦ by
    rw [graphOfEdges_adj] at hadj; obtain ⟨_, hw⟩ := hadj
    simp [e12, counter1Beta1_erase_eq, Fin.ext_iff] at hw
  have h1isol : ∀ w : Fin 5, ¬ G.Adj 1 w := fun w hadj ↦ by
    rw [graphOfEdges_adj] at hadj; obtain ⟨_, hw⟩ := hadj
    simp [e12, counter1Beta1_erase_eq, Fin.ext_iff] at hw
  have h01 := not_reachable_of_isolated h0isol (by decide : (0 : Fin 5) ≠ 1)
  have h02 := not_reachable_of_isolated h0isol (by decide : (0 : Fin 5) ≠ 2)
  have h12 := not_reachable_of_isolated h1isol (by decide : (1 : Fin 5) ≠ 2)
  have hle : graphOfEdges (counter1Alpha1.erase e12) ≤ G :=
    graphOfEdges_mono (Finset.erase_subset_erase _ counter1Alpha1_subset_counter1Beta1)
  have hcov : ∀ v : Fin 5, G.Reachable 0 v ∨ G.Reachable 1 v ∨ G.Reachable 2 v := fun v ↦
    (counter1Alpha1_erase_reach v).imp (fun h ↦ h.mono hle)
      (fun h ↦ h.imp (fun h' ↦ h'.mono hle) (fun h' ↦ h'.mono hle))
  refine ⟨by simp [counter1Beta1_def], by simp [counter1Beta1_def, Fin.ext_iff],
    numComponents_eq_three_of_cover G h01 h02 h12 hcov, h01, h02, h12⟩

/-- In the `n = 5` counterexample, `(α₁, β₁)` is paired at stage `4`. -/
theorem counter1_pair1_mem_vfFour :
    (counter1Alpha1, counter1Beta1) ∈ vfStage (by omega : 3 ≤ 5) 4 ⟨by omega, by omega⟩ := by
  rw [mem_vfStage_succ_iff (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩]
  refine Or.inr ⟨(2 : Fin 5), by decide, counter1Alpha1_mem, counter1Alpha1_not_isPaired_vfThree,
    by simp [counter1Alpha1_def, Fin.ext_iff], ?_,
    counter1Beta1_mem, counter1Beta1_not_isPaired_vfThree⟩
  have he : edgeMk (2 : Fin 5) ⟨3, by omega⟩ (by simp [Fin.ext_iff]) =
      edgeMk 2 3 (by decide) := by simp
  rw [he, counter1Beta1_def, counter1Alpha1_def]
  ext e; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

/-- In the `n = 5` counterexample, `(α₁, β₁)` is not paired at stage `3`. -/
theorem counter1_pair1_notMem_vfThree :
    (counter1Alpha1, counter1Beta1) ∉ vfStage (by omega : 3 ≤ 5) 3 ⟨by omega, by omega⟩ := by
  intro hp; apply counter1Alpha1_not_isPaired_vfThree
  rw [isPaired_def, isTail_def]; exact Or.inl ⟨counter1Beta1, hp⟩

/-- In the `n = 5` counterexample, `α₁` is not the head of any pair in `vf`. -/
theorem counter1_alpha1_not_isHead : ¬ (vf (by omega : 3 ≤ 5)).IsHead counter1Alpha1 := by
  rw [vf_def]
  have hp : (counter1Alpha1, counter1Beta1) ∈ vfStage (by omega : 3 ≤ 5) 5 ⟨by omega, le_rfl⟩ :=
    vfStage_mono (by omega) ⟨by omega, by omega⟩ ⟨by omega, le_rfl⟩ (by omega)
      counter1_pair1_mem_vfFour
  apply not_isHead_of_isTail; rw [isTail_def]; exact ⟨counter1Beta1, hp⟩

/-- In the `n = 5` counterexample, `α₁` is not the head of any pair at stage `3`. -/
theorem counter1_alpha1_not_isHead_vfThree :
    ¬ (vfStage (by omega : 3 ≤ 5) 3 ⟨by omega, by omega⟩).IsHead counter1Alpha1 := by
  intro hh; apply counter1Alpha1_not_isPaired_vfThree; rw [isPaired_def]; exact Or.inr hh

/-- Explicit `VPath 0` witnessing `α₀, β₀, α₁` in the `n = 5` counterexample. -/
def counter1VPath : (vf (by omega : 3 ≤ 5)).VPath 0 :=
  mkVPathZero (by omega) counter1Alpha0 counter1Beta0 counter1Alpha1 counter1_pair0_mem_vfThree
    (by
      intro e he; rw [counter1Alpha1_def] at he; rw [counter1Beta0_def]
      simp only [Finset.mem_insert, Finset.mem_singleton] at he ⊢; tauto)
    (by
      rw [counter1Alpha1_def, counter1Alpha0_def,
        Finset.card_insert_of_notMem (by simp [Fin.ext_iff]),
        Finset.card_insert_of_notMem (by simp [Fin.ext_iff]), Finset.card_singleton,
        Finset.card_insert_of_notMem (by simp [Fin.ext_iff]),
        Finset.card_insert_of_notMem (by simp [Fin.ext_iff]), Finset.card_singleton])
    (by
      intro heq
      have hmem : edgeMk (1 : Fin 5) (3 : Fin 5) (by decide) ∈ counter1Alpha1 := by
        rw [heq, counter1Alpha0_def]; simp
      simp [counter1Alpha1_def, Fin.ext_iff] at hmem)

@[simp]
theorem counter1VPath_alpha_zero : counter1VPath.alpha 0 = counter1Alpha0 := by
  rfl

@[simp]
theorem counter1VPath_beta_zero : counter1VPath.beta 0 = counter1Beta0 := by
  rfl

@[simp]
theorem counter1VPath_alpha_one : counter1VPath.alpha 1 = counter1Alpha1 := by
  rfl

/-- Refutation of `FormanClaim` for `n = 5`: `counter1VPath` satisfies the hypotheses at stage
`i = 3`, yet `α₁` is neither a head in stage `3` nor paired in stage `2`. -/
theorem not_formanClaim_five : ¬ FormanClaim (by omega : 3 ≤ 5) := by
  intro hclaim
  rcases hclaim counter1VPath 3 ⟨le_rfl, by omega⟩ counter1_pair0_mem_vfThree
      counter1_pair0_notMem_vfTwo with hhead | hpaired
  · rw [counter1VPath_alpha_one] at hhead
    exact counter1_alpha1_not_isHead_vfThree hhead
  · rw [counter1VPath_alpha_one] at hpaired
    exact counter1Alpha1_not_isPaired_vfThree
      (isPaired_vfStage_mono (by omega) (k₁ := 2) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
        (by omega) hpaired)

/-! ### 4. Counterexample 2 (`n = 4`) -/

/-- First `1`-simplex `α₀ = {(1, 3), (3, 2)}` on `Fin 4` in the `n = 4` counterexample. -/
def counter2Alpha0 : Finset (GraphEdge 4) :=
  { edgeMk 1 3 (by decide), edgeMk 3 2 (by decide) }

/-- Definitional equation for `counter2Alpha0`. -/
theorem counter2Alpha0_def :
    counter2Alpha0 = { edgeMk 1 3 (by decide), edgeMk 3 2 (by decide) } := by
  rfl

/-- Paired `2`-simplex `β₀ = {(1, 3), (3, 2), (2, 1)}` on `Fin 4` in the `n = 4`
counterexample. -/
def counter2Beta0 : Finset (GraphEdge 4) :=
  { edgeMk 1 3 (by decide), edgeMk 3 2 (by decide), edgeMk 2 1 (by decide) }

/-- Definitional equation for `counter2Beta0`. -/
theorem counter2Beta0_def :
    counter2Beta0 =
      { edgeMk 1 3 (by decide), edgeMk 3 2 (by decide), edgeMk 2 1 (by decide) } := by
  rfl

/-- First successor `1`-simplex `{(1, 3), (2, 1)}` on `Fin 4` in the `n = 4` counterexample. -/
def counter2Alpha1Left : Finset (GraphEdge 4) :=
  { edgeMk 1 3 (by decide), edgeMk 2 1 (by decide) }

/-- Definitional equation for `counter2Alpha1Left`. -/
theorem counter2Alpha1Left_def :
    counter2Alpha1Left = { edgeMk 1 3 (by decide), edgeMk 2 1 (by decide) } := by
  rfl

/-- Second successor `1`-simplex `{(3, 2), (2, 1)}` on `Fin 4` in the `n = 4` counterexample. -/
def counter2Alpha1Right : Finset (GraphEdge 4) :=
  { edgeMk 3 2 (by decide), edgeMk 2 1 (by decide) }

/-- Definitional equation for `counter2Alpha1Right`. -/
theorem counter2Alpha1Right_def :
    counter2Alpha1Right = { edgeMk 3 2 (by decide), edgeMk 2 1 (by decide) } := by
  rfl

private theorem counter2Alpha0_reach_one (v : Fin 4) :
    (graphOfEdges counter2Alpha0).Reachable 0 v ∨
      (graphOfEdges counter2Alpha0).Reachable 1 v := by
  have h13 : (graphOfEdges counter2Alpha0).Adj 1 3 :=
    (graphOfEdges_adj_of_ne _ (by decide)).mpr (by simp [counter2Alpha0_def])
  have h32 : (graphOfEdges counter2Alpha0).Adj 3 2 :=
    (graphOfEdges_adj_of_ne _ (by decide)).mpr (by simp [counter2Alpha0_def])
  fin_cases v
  · exact Or.inl Reachable.rfl
  · exact Or.inr Reachable.rfl
  · exact Or.inr (h13.reachable.trans h32.reachable)
  · exact Or.inr h13.reachable

private theorem counter2Beta0_zero_isolated (w : Fin 4) :
    ¬ (graphOfEdges counter2Beta0).Adj 0 w := by
  intro hadj; rw [graphOfEdges_adj] at hadj; obtain ⟨_, hw⟩ := hadj
  simp [counter2Beta0_def, Fin.ext_iff] at hw

/-- In the `n = 4` counterexample, `(α₀, β₀)` is paired at stage `3`. -/
theorem counter2_pair0_mem_vfThree :
    (counter2Alpha0, counter2Beta0) ∈ vfStage (by omega : 3 ≤ 4) 3 ⟨by omega, by omega⟩ := by
  have h0α : ∀ w : Fin 4, ¬ (graphOfEdges counter2Alpha0).Adj 0 w := fun w hadj ↦ by
    rw [graphOfEdges_adj] at hadj; obtain ⟨_, hw⟩ := hadj
    simp [counter2Alpha0_def, Fin.ext_iff] at hw
  have hα := mem_and_not_isPaired_vfTwo_of_cover (by omega : 3 ≤ 4)
    ⟨edgeMk 1 3 (by decide), by simp [counter2Alpha0_def]⟩ h0α counter2Alpha0_reach_one
  have hsub : counter2Alpha0 ⊆ counter2Beta0 := by
    intro e he; rw [counter2Alpha0_def] at he; rw [counter2Beta0_def]
    simp only [Finset.mem_insert, Finset.mem_singleton] at he ⊢; tauto
  have hβ := mem_and_not_isPaired_vfTwo_of_cover (by omega : 3 ≤ 4)
    ⟨edgeMk 1 3 (by decide), by simp [counter2Beta0_def]⟩
    counter2Beta0_zero_isolated (cover_two_of_subset hsub counter2Alpha0_reach_one)
  rw [mem_vfStage_succ_iff (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩]
  refine Or.inr ⟨(1 : Fin 4), by decide, hα.1, hα.2,
    by simp [counter2Alpha0_def, Fin.ext_iff], ?_, hβ.1, hβ.2⟩
  have he : edgeMk (1 : Fin 4) ⟨2, by omega⟩ (by simp [Fin.ext_iff]) =
      edgeMk 2 1 (by decide) := by simp [Fin.ext_iff]
  rw [he, counter2Beta0_def, counter2Alpha0_def]
  ext e; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

/-- In the `n = 4` counterexample, `(α₀, β₀)` is not paired at stage `2` (`vfTwo`). -/
theorem counter2_pair0_notMem_vfTwo :
    (counter2Alpha0, counter2Beta0) ∉ vfStage (by omega : 3 ≤ 4) 2 ⟨by omega, by omega⟩ :=
  notMem_vfTwo_of_not_adj_zero_one (by omega) (counter2Beta0_zero_isolated 1)

private theorem counter2Alpha0_card : counter2Alpha0.card = 2 := by
  rw [counter2Alpha0_def, Finset.card_pair (by simp [Fin.ext_iff])]

/-- In the `n = 4` counterexample, the only proper faces `σ ⊂ β₀` with `|σ| = |α₀|` and `σ ≠ α₀`
are `counter2Alpha1Left` and `counter2Alpha1Right`. -/
theorem counter2_alpha1_cases {σ : Finset (GraphEdge 4)} (hss : σ ⊂ counter2Beta0)
    (hcard : σ.card = counter2Alpha0.card) (hne : σ ≠ counter2Alpha0) :
    σ = counter2Alpha1Left ∨ σ = counter2Alpha1Right := by
  have hβ_card : counter2Beta0.card = 3 := by
    rw [counter2Beta0_def, Finset.card_insert_of_notMem (by simp [Fin.ext_iff]),
      Finset.card_pair (by simp [Fin.ext_iff])]
  have hsdiff_card : (counter2Beta0 \ σ).card = 1 := by
    rw [Finset.card_sdiff_of_subset hss.subset, hβ_card, hcard, counter2Alpha0_card]
  obtain ⟨e, he_eq⟩ := Finset.card_eq_one.mp hsdiff_card
  have he_sdiff : e ∈ counter2Beta0 \ σ := by rw [he_eq]; exact Finset.mem_singleton_self e
  have hσ_eq : σ = counter2Beta0.erase e := by
    ext z; simp only [Finset.mem_erase]
    refine ⟨fun hz ↦ ⟨fun hze ↦ (Finset.mem_sdiff.mp he_sdiff).2 (hze ▸ hz), hss.subset hz⟩,
      fun ⟨hze, hzβ⟩ ↦ ?_⟩
    by_contra hzσ
    have hzs : z ∈ counter2Beta0 \ σ := Finset.mem_sdiff.mpr ⟨hzβ, hzσ⟩
    rw [he_eq, Finset.mem_singleton] at hzs; exact hze hzs
  have he_β := (Finset.mem_sdiff.mp he_sdiff).1
  rw [counter2Beta0_def] at he_β
  simp only [Finset.mem_insert, Finset.mem_singleton] at he_β
  rcases he_β with rfl | rfl | rfl
  · right; rw [hσ_eq, counter2Beta0_def, Finset.erase_insert (by simp [Fin.ext_iff]),
      counter2Alpha1Right_def]
  · left; rw [hσ_eq, counter2Beta0_def, Finset.insert_comm,
      Finset.erase_insert (by simp [Fin.ext_iff]), counter2Alpha1Left_def]
  · exfalso; apply hne
    rw [hσ_eq, counter2Beta0_def, Finset.erase_insert_of_ne (by simp [Fin.ext_iff]),
      Finset.erase_insert_of_ne (by simp [Fin.ext_iff]), Finset.erase_singleton,
      counter2Alpha0_def]
    simp

private theorem counter2Alpha1Left_isForest :
    IsIncreasingTwoForest (by omega : 2 ≤ 4) (graphOfEdges counter2Alpha1Left) := by
  rw [isIncreasingTwoForest_iff_parent]
  refine ⟨fun hadj ↦ ?_, fun v hv ↦ ?_⟩
  · rw [graphOfEdges_adj] at hadj; obtain ⟨_, hw⟩ := hadj
    simp [counter2Alpha1Left_def, Fin.ext_iff] at hw
  · fin_cases v
    · simp at hv
    · simp at hv
    · refine ⟨1, ⟨by decide, (graphOfEdges_adj_of_ne _ (by decide)).mpr
        (by simp [counter2Alpha1Left_def, Fin.ext_iff])⟩, fun u ⟨hu, hadj⟩ ↦ ?_⟩
      rw [graphOfEdges_adj] at hadj; obtain ⟨_, hw⟩ := hadj
      simp [counter2Alpha1Left_def, Fin.ext_iff] at hw
      ext; change u.val = 1; change u.val < 2 at hu; omega
    · refine ⟨1, ⟨by decide, (graphOfEdges_adj_of_ne _ (by decide)).mpr
        (by simp [counter2Alpha1Left_def, Fin.ext_iff])⟩, fun u ⟨hu, hadj⟩ ↦ ?_⟩
      rw [graphOfEdges_adj] at hadj; obtain ⟨_, hw⟩ := hadj
      simp [counter2Alpha1Left_def, Fin.ext_iff] at hw
      ext; change u.val = 1; change u.val < 3 at hu; omega

private theorem counter2Alpha1Right_isForest :
    IsIncreasingTwoForest (by omega : 2 ≤ 4) (graphOfEdges counter2Alpha1Right) := by
  rw [isIncreasingTwoForest_iff_parent]
  refine ⟨fun hadj ↦ ?_, fun v hv ↦ ?_⟩
  · rw [graphOfEdges_adj] at hadj; obtain ⟨_, hw⟩ := hadj
    simp [counter2Alpha1Right_def, Fin.ext_iff] at hw
  · fin_cases v
    · simp at hv
    · simp at hv
    · refine ⟨1, ⟨by decide, (graphOfEdges_adj_of_ne _ (by decide)).mpr
        (by simp [counter2Alpha1Right_def, Fin.ext_iff])⟩, fun u ⟨hu, hadj⟩ ↦ ?_⟩
      rw [graphOfEdges_adj] at hadj; obtain ⟨_, hw⟩ := hadj
      simp [counter2Alpha1Right_def, Fin.ext_iff] at hw
      ext; change u.val = 1; change u.val < 2 at hu; omega
    · refine ⟨2, ⟨by decide, (graphOfEdges_adj_of_ne _ (by decide)).mpr
        (by simp [counter2Alpha1Right_def, Fin.ext_iff])⟩, fun u ⟨hu, hadj⟩ ↦ ?_⟩
      rw [graphOfEdges_adj] at hadj; obtain ⟨_, hw⟩ := hadj
      simp [counter2Alpha1Right_def, Fin.ext_iff] at hw
      ext; change u.val = 2; change u.val < 3 at hu; omega

private theorem counter2Alpha1Left_mem : counter2Alpha1Left ∈ disconnectedGraphComplex 4 := by
  simpa using edgesOfGraph_mem_disconnectedGraphComplex_of_isIncreasingTwoForest (by omega : 3 ≤ 4)
    counter2Alpha1Left_isForest

private theorem counter2Alpha1Right_mem : counter2Alpha1Right ∈ disconnectedGraphComplex 4 := by
  simpa using edgesOfGraph_mem_disconnectedGraphComplex_of_isIncreasingTwoForest (by omega : 3 ≤ 4)
    counter2Alpha1Right_isForest

/-- In the `n = 4` counterexample, the first successor `counter2Alpha1Left` is critical in `vf`. -/
theorem counter2_isCritical_left : (vf (by omega : 3 ≤ 4)).IsCritical counter2Alpha1Left :=
  (isCritical_vf_iff (by omega)).mpr (Or.inr ⟨counter2Alpha1Left_mem, counter2Alpha1Left_isForest⟩)

/-- In the `n = 4` counterexample, the second successor `counter2Alpha1Right` is critical in
`vf`. -/
theorem counter2_isCritical_right : (vf (by omega : 3 ≤ 4)).IsCritical counter2Alpha1Right :=
  (isCritical_vf_iff (by omega)).mpr
    (Or.inr ⟨counter2Alpha1Right_mem, counter2Alpha1Right_isForest⟩)

/-- Explicit `VPath 0` using the first successor `counter2Alpha1Left` in the `n = 4`
counterexample. -/
def counter2VPathLeft : (vf (by omega : 3 ≤ 4)).VPath 0 :=
  mkVPathZero (by omega) counter2Alpha0 counter2Beta0 counter2Alpha1Left
    counter2_pair0_mem_vfThree
    (by
      intro e he; rw [counter2Alpha1Left_def] at he; rw [counter2Beta0_def]
      simp only [Finset.mem_insert, Finset.mem_singleton] at he ⊢; tauto)
    (by
      rw [counter2Alpha1Left_def, Finset.card_pair (by simp [Fin.ext_iff]), counter2Alpha0_card])
    (by
      intro heq
      have hmem : edgeMk (3 : Fin 4) (2 : Fin 4) (by decide) ∈ counter2Alpha1Left := by
        rw [heq, counter2Alpha0_def]; simp
      simp [counter2Alpha1Left_def, Fin.ext_iff] at hmem)

@[simp]
theorem counter2VPathLeft_alpha_zero : counter2VPathLeft.alpha 0 = counter2Alpha0 := by
  rfl

@[simp]
theorem counter2VPathLeft_beta_zero : counter2VPathLeft.beta 0 = counter2Beta0 := by
  rfl

@[simp]
theorem counter2VPathLeft_alpha_one : counter2VPathLeft.alpha 1 = counter2Alpha1Left := by
  rfl

/-- Explicit `VPath 0` using the second successor `counter2Alpha1Right` in the `n = 4`
counterexample. -/
def counter2VPathRight : (vf (by omega : 3 ≤ 4)).VPath 0 :=
  mkVPathZero (by omega) counter2Alpha0 counter2Beta0 counter2Alpha1Right
    counter2_pair0_mem_vfThree
    (by
      intro e he; rw [counter2Alpha1Right_def] at he; rw [counter2Beta0_def]
      simp only [Finset.mem_insert, Finset.mem_singleton] at he ⊢; tauto)
    (by
      rw [counter2Alpha1Right_def, Finset.card_pair (by simp [Fin.ext_iff]), counter2Alpha0_card])
    (by
      intro heq
      have hmem : edgeMk (1 : Fin 4) (3 : Fin 4) (by decide) ∈ counter2Alpha1Right := by
        rw [heq, counter2Alpha0_def]; simp
      simp [counter2Alpha1Right_def, Fin.ext_iff] at hmem)

@[simp]
theorem counter2VPathRight_alpha_zero : counter2VPathRight.alpha 0 = counter2Alpha0 := by
  rfl

@[simp]
theorem counter2VPathRight_beta_zero : counter2VPathRight.beta 0 = counter2Beta0 := by
  rfl

@[simp]
theorem counter2VPathRight_alpha_one : counter2VPathRight.alpha 1 = counter2Alpha1Right := by
  rfl

/-- Refutation of `FormanClaim` for `n = 4`: `counter2VPathLeft` (and symmetrically
`counter2VPathRight`) satisfies the hypotheses at stage `i = 3`, yet its successor is critical
(unpaired in `vf`), so it is neither a head in stage `3` nor paired in stage `2`. -/
theorem not_formanClaim_four : ¬ FormanClaim (by omega : 3 ≤ 4) := by
  have hnp : ¬ (vf (by omega : 3 ≤ 4)).IsPaired counter2Alpha1Left :=
    (not_isPaired_vf_iff (by omega) counter2Alpha1Left_mem).mpr counter2Alpha1Left_isForest
  intro hclaim
  rcases hclaim counter2VPathLeft 3 ⟨le_rfl, by omega⟩ counter2_pair0_mem_vfThree
      counter2_pair0_notMem_vfTwo with hhead | hpaired
  · rw [counter2VPathLeft_alpha_one] at hhead
    apply hnp; rw [vf_def]
    refine isPaired_vfStage_mono (by omega) (k₁ := 3) ⟨by omega, by omega⟩ ⟨by omega, le_rfl⟩
      (by omega) ?_
    rw [isPaired_def]; exact Or.inr hhead
  · rw [counter2VPathLeft_alpha_one] at hpaired
    apply hnp; rw [vf_def]
    exact isPaired_vfStage_mono (by omega) (k₁ := 2) ⟨by omega, by omega⟩ ⟨by omega, le_rfl⟩
      (by omega) hpaired

end Papers.arxiv_2305_08086
