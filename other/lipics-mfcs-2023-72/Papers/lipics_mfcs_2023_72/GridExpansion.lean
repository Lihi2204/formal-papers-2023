module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergei Ovcharov, "OBDD(Join) Proofs Cannot Be
   Balanced", lipics-mfcs-2023-72, DOI: https://doi.org/10.4230/LIPIcs.MFCS.2023.72. Original
   paper copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.lipics_mfcs_2023_72.Pebbling
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Order.Lattice.Nat
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Grid Graphs, Pebbling Upper Bound, and Grid Expansion

This module defines the directed grid graph `Grid_n` (Definition 6), derives Corollary 7 (the
`O(n⁴)`-size, `O(n²)`-depth tree-like `π-OBDD(∧)` refutation of `Peb(Grid_n)`), defines cut
edges (Notation 9) and graph expansion (Definition 10), and proves `e(Grid_n) ≥ n / 4` (Lemma 11).

## Main definitions

* `Papers.«lipics-mfcs-2023-72».gridDigraph`: Definition 6 (`Grid_n`).
* `Papers.«lipics-mfcs-2023-72».cutEdges`: Notation 9 (`E(A, B)`).
* `Papers.«lipics-mfcs-2023-72».graphExpansion`: Definition 10 (`e(G)`).

## Main results

* `Papers.«lipics-mfcs-2023-72».exists_treeLike_obddJoin_refutation_grid`: Corollary 7.
* `Papers.«lipics-mfcs-2023-72».gridDigraph_cutEdges_lower_bound`: exact integer form of Lemma 11.
* `Papers.«lipics-mfcs-2023-72».gridDigraph_expansion`: Lemma 11 (`e(Grid_n) ≥ n / 4`).
-/

public section

namespace Papers.lipics_mfcs_2023_72

/-- **Definition 6 (`Grid_n`)**: the `n × n` grid graph on `Fin n × Fin n` with edges directed
top-to-bottom `(i, j) → (i + 1, j)` and left-to-right `(i, j) → (i, j + 1)`. -/
@[expose] def gridDigraph (n : ℕ) : Digraph (Fin n × Fin n) where
  Adj u v :=
    (u.1.val + 1 = v.1.val ∧ u.2 = v.2) ∨ (u.1 = v.1 ∧ u.2.val + 1 = v.2.val)

/-- Every edge of `gridDigraph n` strictly increases the coordinate sum `i + j`. -/
theorem gridDigraph_adj_sum_lt {n : ℕ} {u v : Fin n × Fin n} (h : (gridDigraph n).Adj u v) :
    u.1.val + u.2.val < v.1.val + v.2.val := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h2]; omega
  · rw [h1]; omega

/-- `gridDigraph n` is acyclic (`WellFounded`). -/
theorem gridDigraph_wellFounded (n : ℕ) : WellFounded (gridDigraph n).Adj :=
  Subrelation.wf (fun h => gridDigraph_adj_sum_lt h)
    (InvImage.wf (fun v : Fin n × Fin n => v.1.val + v.2.val) Nat.lt_wfRel.wf)

/-- For `1 ≤ n`, `gridDigraph n` has the unique sink `(n - 1, n - 1)`. -/
theorem gridDigraph_sink_iff {n : ℕ} (hn : 1 ≤ n) (v : Fin n × Fin n) :
    IsSink (gridDigraph n) v ↔ v = (⟨n - 1, by omega⟩, ⟨n - 1, by omega⟩) := by
  constructor
  · intro hs
    have hv1 : v.1.val = n - 1 := by
      by_contra hne
      have hlt : v.1.val + 1 < n := by have := v.1.isLt; omega
      exact hs (⟨v.1.val + 1, hlt⟩, v.2) (Or.inl ⟨rfl, rfl⟩)
    have hv2 : v.2.val = n - 1 := by
      by_contra hne
      have hlt : v.2.val + 1 < n := by have := v.2.isLt; omega
      exact hs (v.1, ⟨v.2.val + 1, hlt⟩) (Or.inr ⟨rfl, rfl⟩)
    exact Prod.ext (Fin.ext hv1) (Fin.ext hv2)
  · rintro rfl w hw
    rcases hw with ⟨h1, _⟩ | ⟨_, h2⟩
    · have := w.1.isLt; dsimp at h1; omega
    · have := w.2.isLt; dsimp at h2; omega

/-- **Corollary 7**: For every `n ≥ 1` and every variable ordering `π`, `Peb(Grid_n)` has a
tree-like `π-OBDD(∧)` refutation of depth `n²` (i.e. `O(n²)`) and size at most `7 * n⁴`
(i.e. `O(n⁴)`). -/
theorem exists_treeLike_obddJoin_refutation_grid {n : ℕ} (hn : 1 ≤ n)
    (π : LinearOrder (Fin n × Fin n)) :
    ∃ R : OBDDRefutation (Fin n × Fin n) (pebblingCNF (gridDigraph n)),
      R.IsTreeLike ∧ R.IsPiOBDDJoin π ∧ R.depth = n ^ 2 ∧ R.size ≤ 7 * n ^ 4 := by
  have : Nonempty (Fin n × Fin n) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
  obtain ⟨R, htree, hpi, hdep, hsz⟩ :=
    exists_treeLike_obddJoin_refutation_pebbling (gridDigraph n) (gridDigraph_wellFounded n) π
  have hcard : Fintype.card (Fin n × Fin n) = n ^ 2 := by
    rw [Fintype.card_prod, Fintype.card_fin, sq]
  refine ⟨R, htree, hpi, ?_, ?_⟩
  · rw [hdep, hcard]
  · rw [hcard] at hsz
    have hpow : (n ^ 2) ^ 2 = n ^ 4 := by rw [← pow_mul]
    rwa [hpow] at hsz

/-! ### Notation 9, Definition 10, and Lemma 11 (Grid Expansion) -/

/-- **Notation 9 (`E(A, B)`)**: the set of directed edges of `G` with one endpoint in `A` and the
other endpoint in `B` (in either direction). -/
noncomputable def cutEdges {V : Type*} [Fintype V] (G : Digraph V) (A B : Finset V) :
    Finset (V × V) := by
  classical
  exact Finset.univ.filter fun e => G.Adj e.1 e.2 ∧ ((e.1 ∈ A ∧ e.2 ∈ B) ∨ (e.1 ∈ B ∧ e.2 ∈ A))

/-- Membership characterization for `cutEdges`. -/
theorem mem_cutEdges_iff {V : Type*} [Fintype V] {G : Digraph V} {A B : Finset V}
    {e : V × V} :
    e ∈ cutEdges G A B ↔ G.Adj e.1 e.2 ∧ ((e.1 ∈ A ∧ e.2 ∈ B) ∨ (e.1 ∈ B ∧ e.2 ∈ A)) := by
  classical
  simp [cutEdges]

/-- **Definition 10 (Graph expansion `e(G)`)**: minimum of `|E(U, V \ U)|` over all balanced
subsets `U ⊆ V` satisfying `|V| / 3 ≤ |U| ≤ 2|V| / 3`. -/
noncomputable def graphExpansion {V : Type*} [Fintype V] [DecidableEq V] (G : Digraph V) : ℕ :=
  sInf { m : ℕ | ∃ U : Finset V,
    Fintype.card V ≤ 3 * U.card ∧ 3 * U.card ≤ 2 * Fintype.card V ∧ m = (cutEdges G U Uᶜ).card }

/-- If a column `j` contains vertices in both `U` and `Uᶜ`, it contains a vertical cut edge. -/
private theorem exists_vertical_cutEdge {n : ℕ} (U : Finset (Fin n × Fin n)) (j : Fin n)
    (h1 : ∃ i : Fin n, (i, j) ∈ U) (h2 : ∃ i : Fin n, (i, j) ∉ U) :
    ∃ (i : Fin n) (hi : i.val + 1 < n),
      ((i, j), (⟨i.val + 1, hi⟩, j)) ∈ cutEdges (gridDigraph n) U Uᶜ := by
  classical
  by_contra hno
  push Not at hno
  obtain ⟨i₁, hi₁⟩ := h1
  obtain ⟨i₂, hi₂⟩ := h2
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) i₁.isLt
  have hconst : ∀ k : ℕ, (hk : k < n) → ((⟨k, hk⟩, j) ∈ U ↔ (⟨0, hn⟩, j) ∈ U) := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      have hstep := hno ⟨k, by omega⟩ hk
      unfold cutEdges at hstep
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl] at hstep
      have hadj : (gridDigraph n).Adj (⟨k, by omega⟩, j) (⟨k + 1, hk⟩, j) := Or.inl ⟨rfl, rfl⟩
      have hsame : (⟨k, by omega⟩, j) ∈ U ↔ (⟨k + 1, hk⟩, j) ∈ U := by
        constructor
        · intro hmem
          by_contra hnot
          exact hstep ⟨hadj, Or.inl ⟨hmem, hnot⟩⟩
        · intro hmem
          by_contra hnot
          exact hstep ⟨hadj, Or.inr ⟨hnot, hmem⟩⟩
      exact hsame.symm.trans (ih (by omega))
  have h1' := (hconst i₁.val i₁.isLt).mp (by simpa using hi₁)
  have h2' := (hconst i₂.val i₂.isLt).mpr h1'
  exact hi₂ (by simpa using h2')

/-- If a row `i` contains vertices in both `U` and `Uᶜ`, it contains a horizontal cut edge. -/
private theorem exists_horizontal_cutEdge {n : ℕ} (U : Finset (Fin n × Fin n)) (i : Fin n)
    (h1 : ∃ j : Fin n, (i, j) ∈ U) (h2 : ∃ j : Fin n, (i, j) ∉ U) :
    ∃ (j : Fin n) (hj : j.val + 1 < n),
      ((i, j), (i, ⟨j.val + 1, hj⟩)) ∈ cutEdges (gridDigraph n) U Uᶜ := by
  classical
  by_contra hno
  push Not at hno
  obtain ⟨j₁, hj₁⟩ := h1
  obtain ⟨j₂, hj₂⟩ := h2
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) j₁.isLt
  have hconst : ∀ k : ℕ, (hk : k < n) → ((i, ⟨k, hk⟩) ∈ U ↔ (i, ⟨0, hn⟩) ∈ U) := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      have hstep := hno ⟨k, by omega⟩ hk
      unfold cutEdges at hstep
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl] at hstep
      have hadj : (gridDigraph n).Adj (i, ⟨k, by omega⟩) (i, ⟨k + 1, hk⟩) := Or.inr ⟨rfl, rfl⟩
      have hsame : (i, ⟨k, by omega⟩) ∈ U ↔ (i, ⟨k + 1, hk⟩) ∈ U := by
        constructor
        · intro hmem
          by_contra hnot
          exact hstep ⟨hadj, Or.inl ⟨hmem, hnot⟩⟩
        · intro hmem
          by_contra hnot
          exact hstep ⟨hadj, Or.inr ⟨hnot, hmem⟩⟩
      exact hsame.symm.trans (ih (by omega))
  have h1' := (hconst j₁.val j₁.isLt).mp (by simpa using hj₁)
  have h2' := (hconst j₂.val j₂.isLt).mpr h1'
  exact hj₂ (by simpa using h2')

/-- **Lemma 11 (exact integer form)**: For every balanced subset `U ⊆ V(Grid_n)` with
`n² / 3 ≤ |U| ≤ 2n² / 3`, we have `n ≤ 4 * |E(U, V \ U)|`. -/
theorem gridDigraph_cutEdges_lower_bound {n : ℕ} (U : Finset (Fin n × Fin n))
    (hlo : n ^ 2 ≤ 3 * U.card) (hhi : 3 * U.card ≤ 2 * n ^ 2) :
    n ≤ 4 * (cutEdges (gridDigraph n) U Uᶜ).card := by
  classical
  by_cases hn0 : n = 0
  · omega
  have hn : 1 ≤ n := by omega
  let mixedCols : Finset (Fin n) :=
    Finset.univ.filter fun j => (∃ i : Fin n, (i, j) ∈ U) ∧ (∃ i : Fin n, (i, j) ∉ U)
  by_cases hmix : n ≤ 4 * mixedCols.card
  · -- Case 1: at least `n / 4` columns are mixed, each contributing a distinct vertical cut edge
    have hex : ∀ j ∈ mixedCols, ∃ e ∈ cutEdges (gridDigraph n) U Uᶜ, e.1.2 = j := by
      intro j hj
      rw [Finset.mem_filter] at hj
      obtain ⟨i, hi, hmem⟩ := exists_vertical_cutEdge U j hj.2.1 hj.2.2
      exact ⟨((i, j), (⟨i.val + 1, hi⟩, j)), hmem, rfl⟩
    let f : Fin n → (Fin n × Fin n) × (Fin n × Fin n) := fun j =>
      if hj : j ∈ mixedCols then (hex j hj).choose else ((⟨0, by omega⟩, j), (⟨0, by omega⟩, j))
    have hcard_le : mixedCols.card ≤ (cutEdges (gridDigraph n) U Uᶜ).card := by
      refine Finset.card_le_card_of_injOn f (fun j hj => ?_) (fun j₁ hj₁ j₂ hj₂ heq => ?_)
      · rw [Finset.mem_coe] at hj
        simp only [f, hj, ↓reduceDIte]
        exact (hex j hj).choose_spec.1
      · rw [Finset.mem_coe] at hj₁ hj₂
        simp only [f, hj₁, hj₂, ↓reduceDIte] at heq
        have h1 := (hex j₁ hj₁).choose_spec.2
        have h2 := (hex j₂ hj₂).choose_spec.2
        rw [← h1, ← h2, heq]
    omega
  · -- Case 2: fewer than `n / 4` columns are mixed; show both a full and an empty column exist
    have hmix_lt : 4 * mixedCols.card < n := by omega
    have hfull : ∃ j₁ : Fin n, ∀ i : Fin n, (i, j₁) ∈ U := by
      by_contra hno
      push Not at hno
      have hsub : U ⊆ Finset.univ ×ˢ mixedCols := by
        intro p hp
        refine Finset.mem_product.mpr
          ⟨Finset.mem_univ p.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        exact ⟨⟨p.1, hp⟩, hno p.2⟩
      have hle : U.card ≤ n * mixedCols.card := by
        calc U.card ≤ (Finset.univ ×ˢ mixedCols).card := Finset.card_le_card hsub
          _ = n * mixedCols.card := by rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
      nlinarith
    have hempty : ∃ j₂ : Fin n, ∀ i : Fin n, (i, j₂) ∉ U := by
      by_contra hno
      push Not at hno
      have hsub : Uᶜ ⊆ Finset.univ ×ˢ mixedCols := by
        intro p hp
        rw [Finset.mem_compl] at hp
        refine Finset.mem_product.mpr
          ⟨Finset.mem_univ p.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        exact ⟨hno p.2, ⟨p.1, hp⟩⟩
      have hle : Uᶜ.card ≤ n * mixedCols.card := by
        calc Uᶜ.card ≤ (Finset.univ ×ˢ mixedCols).card := Finset.card_le_card hsub
          _ = n * mixedCols.card := by rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
      have hcompl : U.card + Uᶜ.card = n ^ 2 := by
        have h := Finset.card_add_card_compl U
        rw [Fintype.card_prod, Fintype.card_fin, ← sq] at h
        exact h
      nlinarith
    obtain ⟨j₁, hj₁⟩ := hfull
    obtain ⟨j₂, hj₂⟩ := hempty
    have hex : ∀ i : Fin n, ∃ e ∈ cutEdges (gridDigraph n) U Uᶜ, e.1.1 = i := by
      intro i
      obtain ⟨j, hj, hmem⟩ := exists_horizontal_cutEdge U i ⟨j₁, hj₁ i⟩ ⟨j₂, hj₂ i⟩
      exact ⟨((i, j), (i, ⟨j.val + 1, hj⟩)), hmem, rfl⟩
    let f : Fin n → (Fin n × Fin n) × (Fin n × Fin n) := fun i => (hex i).choose
    have hcard_le : n ≤ (cutEdges (gridDigraph n) U Uᶜ).card := by
      calc n = (Finset.univ : Finset (Fin n)).card := by rw [Finset.card_univ, Fintype.card_fin]
        _ ≤ (cutEdges (gridDigraph n) U Uᶜ).card := by
          refine Finset.card_le_card_of_injOn f (fun i _ => (hex i).choose_spec.1)
            (fun i₁ _ i₂ _ heq => ?_)
          dsimp only [f] at heq
          have h1 := (hex i₁).choose_spec.2
          have h2 := (hex i₂).choose_spec.2
          rw [← h1, ← h2, heq]
    omega

/-- **Lemma 11**: For every `n ≥ 2`, `e(Grid_n) ≥ n / 4`. -/
theorem gridDigraph_expansion {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) / 4 ≤ (graphExpansion (gridDigraph n) : ℝ) := by
  classical
  let S : Set ℕ := { m : ℕ | ∃ U : Finset (Fin n × Fin n),
    Fintype.card (Fin n × Fin n) ≤ 3 * U.card ∧
    3 * U.card ≤ 2 * Fintype.card (Fin n × Fin n) ∧
    m = (cutEdges (gridDigraph n) U Uᶜ).card }
  have hcardV : Fintype.card (Fin n × Fin n) = n ^ 2 := by
    rw [Fintype.card_prod, Fintype.card_fin, sq]
  have hS_ne : S.Nonempty := by
    have hle : n ^ 2 / 2 ≤ (Finset.univ : Finset (Fin n × Fin n)).card := by
      rw [Finset.card_univ, hcardV]; omega
    obtain ⟨U, -, hUcard⟩ := Finset.exists_subset_card_eq hle
    refine ⟨(cutEdges (gridDigraph n) U Uᶜ).card, U, ?_, ?_, rfl⟩
    · rw [hcardV, hUcard]
      have hsq : 4 ≤ n ^ 2 := by nlinarith
      omega
    · rw [hcardV, hUcard]; omega
  have hmem : graphExpansion (gridDigraph n) ∈ S := Nat.sInf_mem hS_ne
  obtain ⟨U, hlo, hhi, heq⟩ := hmem
  rw [hcardV] at hlo hhi
  have hnat : n ≤ 4 * graphExpansion (gridDigraph n) := by
    rw [heq]
    exact gridDigraph_cutEdges_lower_bound U hlo hhi
  have hreal : (n : ℝ) ≤ 4 * (graphExpansion (gridDigraph n) : ℝ) := by exact_mod_cast hnat
  linarith

end Papers.lipics_mfcs_2023_72
