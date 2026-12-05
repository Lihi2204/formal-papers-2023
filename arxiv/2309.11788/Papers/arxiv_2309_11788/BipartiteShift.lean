module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Selig, Haoyue Zhu, "New
   combinatorial perspectives on MVP parking functions and their outcome map", arXiv:2309.11788,
   https://arxiv.org/abs/2309.11788. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_11788.Defs
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Logic.Equiv.Fin.Basic

import Mathlib.Tactic.FinCases

/-!
# Complete Bipartite Permutations and the Isolated-Vertex Shift Equivalence

This module formalizes the complete bipartite permutation `bipartPerm m n`, proves that its
inversion graph is isomorphic to `completeBipartiteGraph (Fin m) (Fin n)`, characterizes its
`1`-subgraphs, formalizes Example 4.1 (`ex:m_n`), proves the vertex-insertion and relabelling
bijection of Lemma 4.3 (`lem:addfirst_valid`) for `n = 2`, and verifies Example 4.4
(`ex:insert_valid`). All proofs use only standard Lean axioms.

## Source correspondence

* Thomas Selig and Haoyue Zhu, *New combinatorial perspectives on MVP parking functions and their
  outcome map*, `arXiv:2309.11788` (`MVP_article.tex`):
  Section 4 (`\label{sec:m_n}`, and
  `\label{ex:insert_valid}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2309_11788

/-! ### Complete bipartite permutations and graph isomorphism -/

/-- The complete bipartite permutation `bipart^{m, n}` on `Fin (m + n)` (`0`-indexed), sending
`i < m` to `n + i` and `m ≤ i` to `i - m`. -/
def bipartPerm (m n : ℕ) : Equiv.Perm (Fin (m + n)) where
  toFun i :=
    if h : i.1 < m then ⟨n + i.1, by omega⟩ else ⟨i.1 - m, by have := i.2; omega⟩
  invFun v :=
    if h : v.1 < n then ⟨m + v.1, by omega⟩ else ⟨v.1 - n, by have := v.2; omega⟩
  left_inv i := by
    ext
    dsimp only
    by_cases hi : i.1 < m
    · have hnot : ¬ n + i.1 < n := by omega
      simp [hi, hnot]
    · have hlt : i.1 - m < n := by have := i.2; omega
      simp [hi, hlt]
      omega
  right_inv v := by
    ext
    dsimp only
    by_cases hv : v.1 < n
    · have hnot : ¬ m + v.1 < m := by omega
      simp [hv, hnot]
    · have hlt : v.1 - n < m := by have := v.2; omega
      simp [hv, hlt]
      omega

/-- Value of `bipartPerm m n` on indices `i < m`. -/
theorem bipartPerm_apply_of_lt {m n : ℕ} {i : Fin (m + n)} (hi : i.1 < m) :
    (bipartPerm m n i).1 = n + i.1 := by
  simp [bipartPerm, hi]

/-- Value of `bipartPerm m n` on indices `m ≤ i`. -/
theorem bipartPerm_apply_of_ge {m n : ℕ} {i : Fin (m + n)} (hi : m ≤ i.1) :
    (bipartPerm m n i).1 = i.1 - m := by
  simp [bipartPerm, not_lt_of_ge hi]

/-- Value of `(bipartPerm m n).symm` on values `v < n`. -/
theorem bipartPerm_symm_apply_of_lt {m n : ℕ} {v : Fin (m + n)} (hv : v.1 < n) :
    ((bipartPerm m n).symm v).1 = m + v.1 := by
  dsimp [bipartPerm]
  simp [hv]

/-- Value of `(bipartPerm m n).symm` on values `n ≤ v`. -/
theorem bipartPerm_symm_apply_of_ge {m n : ℕ} {v : Fin (m + n)} (hv : n ≤ v.1) :
    ((bipartPerm m n).symm v).1 = v.1 - n := by
  dsimp [bipartPerm]
  simp [not_lt_of_ge hv]

/-- Exact characterization of the inversions of `bipartPerm m n`. -/
theorem mem_invSet_bipartPerm {m n : ℕ} {e : Fin (m + n) × Fin (m + n)} :
    e ∈ invSet (bipartPerm m n) ↔ e.1.1 < m ∧ m ≤ e.2.1 := by
  rw [mem_invSet]
  constructor
  · rintro ⟨hlt, hgt⟩
    have hlt' : e.1.1 < e.2.1 := hlt
    have hgt' : (bipartPerm m n e.2).1 < (bipartPerm m n e.1).1 := hgt
    have h1 : e.1.1 < m := by
      by_contra hge
      have hge1 : m ≤ e.1.1 := le_of_not_gt hge
      have hge2 : m ≤ e.2.1 := hge1.trans (le_of_lt hlt')
      rw [bipartPerm_apply_of_ge hge1, bipartPerm_apply_of_ge hge2] at hgt'
      omega
    have h2 : m ≤ e.2.1 := by
      by_contra hlt2
      have hlt2' : e.2.1 < m := lt_of_not_ge hlt2
      rw [bipartPerm_apply_of_lt h1, bipartPerm_apply_of_lt hlt2'] at hgt'
      omega
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    have hlt : e.1 < e.2 := Fin.lt_def.mpr (lt_of_lt_of_le h1 h2)
    have hgt : bipartPerm m n e.2 < bipartPerm m n e.1 := by
      rw [Fin.lt_def, bipartPerm_apply_of_lt h1, bipartPerm_apply_of_ge h2]
      have := e.2.2
      omega
    exact ⟨hlt, hgt⟩

/-- Explicit graph isomorphism from the inversion graph of `bipartPerm m n` to
`completeBipartiteGraph (Fin m) (Fin n)` via `finSumFinEquiv.symm`. -/
def inversionGraph_bipartPerm_iso (m n : ℕ) :
    SimpleGraph.inversionGraph (bipartPerm m n) ≃g completeBipartiteGraph (Fin m) (Fin n) where
  toEquiv := finSumFinEquiv.symm
  map_rel_iff' {u v} := by
    rw [Equiv.coe_fn_mk, inversionGraph_adj_iff_mem_invSet, mem_invSet_bipartPerm,
      mem_invSet_bipartPerm, completeBipartiteGraph_adj]
    rcases hx : finSumFinEquiv.symm u with i | j <;>
      rcases hy : finSumFinEquiv.symm v with i' | j'
    · have hu : u = Fin.castAdd n i := by
        simpa [finSumFinEquiv_apply_left] using (finSumFinEquiv.symm_apply_eq.mp hx)
      have hv : v = Fin.castAdd n i' := by
        simpa [finSumFinEquiv_apply_left] using (finSumFinEquiv.symm_apply_eq.mp hy)
      simp [hu, hv, not_le_of_gt i.2, not_le_of_gt i'.2]
    · have hu : u = Fin.castAdd n i := by
        simpa [finSumFinEquiv_apply_left] using (finSumFinEquiv.symm_apply_eq.mp hx)
      have hv : v = Fin.natAdd m j' := by
        simpa [finSumFinEquiv_apply_right] using (finSumFinEquiv.symm_apply_eq.mp hy)
      simp [hu, hv, i.2]
    · have hu : u = Fin.natAdd m j := by
        simpa [finSumFinEquiv_apply_right] using (finSumFinEquiv.symm_apply_eq.mp hx)
      have hv : v = Fin.castAdd n i' := by
        simpa [finSumFinEquiv_apply_left] using (finSumFinEquiv.symm_apply_eq.mp hy)
      simp [hu, hv, i'.2]
    · have hu : u = Fin.natAdd m j := by
        simpa [finSumFinEquiv_apply_right] using (finSumFinEquiv.symm_apply_eq.mp hx)
      have hv : v = Fin.natAdd m j' := by
        simpa [finSumFinEquiv_apply_right] using (finSumFinEquiv.symm_apply_eq.mp hy)
      simp [hu, hv]

/-- Underlying vertex bijection of `inversionGraph_bipartPerm_iso`. -/
@[simp]
theorem inversionGraph_bipartPerm_iso_apply (m n : ℕ) (v : Fin (m + n)) :
    inversionGraph_bipartPerm_iso m n v = finSumFinEquiv.symm v := by
  rfl

/-- Characterization of `1`-subgraphs of `SimpleGraph.inversionGraph (bipartPerm m n)`. -/
theorem isOneSubgraph_bipartPerm_iff {m n : ℕ} {S : Finset (Fin (m + n) × Fin (m + n))} :
    IsOneSubgraph (bipartPerm m n) S ↔
      (∀ e ∈ S, e.1.1 < m ∧ m ≤ e.2.1) ∧
        ∀ i : Fin (m + n), m ≤ i.1 → (S.filter fun e ↦ e.2 = i).card ≤ 1 := by
  rw [isOneSubgraph_iff, Finset.subset_iff]
  constructor
  · rintro ⟨hsub, hdeg⟩
    exact ⟨fun e he ↦ mem_invSet_bipartPerm.mp (hsub he), fun i _ ↦ hdeg i⟩
  · rintro ⟨hsub, hdeg⟩
    refine ⟨fun e he ↦ mem_invSet_bipartPerm.mpr (hsub e he), fun i ↦ ?_⟩
    by_cases hi : m ≤ i.1
    · exact hdeg i hi
    · have hemp : S.filter (fun e ↦ e.2 = i) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro e he
        rcases Finset.mem_filter.mp he with ⟨heS, rfl⟩
        exact hi (hsub e heS).2
      simp [hemp]

/-- Paper Example 4.1: `bipartPerm 4 3 = 4567123` (`![3, 4, 5, 6, 0, 1, 2]`),
and `{(1, 6), (3, 5)}` (`1`-indexed `{(2, 7), (4, 6)}`) is a `1`-subgraph of its inversion
graph. -/
theorem example_bipartPerm_4_3 :
    ⇑(bipartPerm 4 3) = (![3, 4, 5, 6, 0, 1, 2] : Fin 7 → Fin 7) ∧
      IsOneSubgraph (bipartPerm 4 3) {(1, 6), (3, 5)} := by
  constructor
  · funext i
    fin_cases i <;> apply Fin.ext <;>
      first
      | exact bipartPerm_apply_of_lt (by decide)
      | exact bipartPerm_apply_of_ge (by decide)
  · rw [isOneSubgraph_bipartPerm_iff]
    refine ⟨by simp, fun i _ ↦ ?_⟩
    fin_cases i <;> decide

/-! ### Shifting edges and `1`-subgraphs (Lemma 4.3) -/

/-- Shifts an edge `(j, i)` of `Fin k × Fin k` forward by one position in both coordinates. -/
def shiftEdge {k : ℕ} (e : Fin k × Fin k) : Fin (k + 1) × Fin (k + 1) :=
  (e.1.succ, e.2.succ)

/-- Definitional unfolding of `shiftEdge`. -/
theorem shiftEdge_def {k : ℕ} (e : Fin k × Fin k) :
    shiftEdge e = (e.1.succ, e.2.succ) := by
  rfl

/-- First coordinate of `shiftEdge e`. -/
@[simp]
theorem shiftEdge_fst {k : ℕ} (e : Fin k × Fin k) : (shiftEdge e).1 = e.1.succ := by
  rfl

/-- Second coordinate of `shiftEdge e`. -/
@[simp]
theorem shiftEdge_snd {k : ℕ} (e : Fin k × Fin k) : (shiftEdge e).2 = e.2.succ := by
  rfl

/-- `shiftEdge` is injective. -/
theorem shiftEdge_injective {k : ℕ} : Function.Injective (shiftEdge (k := k)) := by
  rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
  have h1 : a₁.succ = a₂.succ := congrArg Prod.fst h
  have h2 : b₁.succ = b₂.succ := congrArg Prod.snd h
  exact Prod.ext (Fin.succ_injective _ h1) (Fin.succ_injective _ h2)

/-- Shifts all edges of `S` forward by one index, inserting vertex `0` as an isolated vertex. -/
def shiftOneSubgraph {k : ℕ} (S : Finset (Fin k × Fin k)) : Finset (Fin (k + 1) × Fin (k + 1)) :=
  S.image shiftEdge

/-- Definitional unfolding of `shiftOneSubgraph`. -/
theorem shiftOneSubgraph_def {k : ℕ} (S : Finset (Fin k × Fin k)) :
    shiftOneSubgraph S = S.image shiftEdge := by
  rfl

/-- Membership characterization for `shiftOneSubgraph`. -/
@[simp]
theorem mem_shiftOneSubgraph {k : ℕ} {S : Finset (Fin k × Fin k)}
    {e : Fin (k + 1) × Fin (k + 1)} :
    e ∈ shiftOneSubgraph S ↔ ∃ e₀ ∈ S, shiftEdge e₀ = e := by
  rw [shiftOneSubgraph_def, Finset.mem_image]

/-- Shifted-edge membership characterization for `shiftOneSubgraph`. -/
theorem shiftEdge_mem_shiftOneSubgraph_iff {k : ℕ} {S : Finset (Fin k × Fin k)}
    {e : Fin k × Fin k} :
    shiftEdge e ∈ shiftOneSubgraph S ↔ e ∈ S := by
  rw [mem_shiftOneSubgraph]
  exact ⟨fun ⟨e₀, he₀, heq⟩ ↦ (shiftEdge_injective heq) ▸ he₀, fun he ↦ ⟨e, he, rfl⟩⟩

/-- Every edge in `shiftOneSubgraph S` has nonzero first coordinate. -/
theorem fst_ne_zero_of_mem_shiftOneSubgraph {k : ℕ} {S : Finset (Fin k × Fin k)}
    {e : Fin (k + 1) × Fin (k + 1)} (he : e ∈ shiftOneSubgraph S) :
    e.1 ≠ 0 := by
  obtain ⟨e₀, _, rfl⟩ := mem_shiftOneSubgraph.mp he
  exact Fin.succ_ne_zero e₀.1

/-- Preimage of a shifted edge set `S'` along `Fin.succ` in both coordinates. -/
def unshiftOneSubgraph {k : ℕ} (S' : Finset (Fin (k + 1) × Fin (k + 1))) :
    Finset (Fin k × Fin k) :=
  Finset.univ.filter fun e ↦ shiftEdge e ∈ S'

/-- Definitional unfolding of `unshiftOneSubgraph`. -/
theorem unshiftOneSubgraph_def {k : ℕ} (S' : Finset (Fin (k + 1) × Fin (k + 1))) :
    unshiftOneSubgraph S' = Finset.univ.filter fun e ↦ shiftEdge e ∈ S' := by
  rfl

/-- Membership characterization for `unshiftOneSubgraph`. -/
@[simp]
theorem mem_unshiftOneSubgraph {k : ℕ} {S' : Finset (Fin (k + 1) × Fin (k + 1))}
    {e : Fin k × Fin k} :
    e ∈ unshiftOneSubgraph S' ↔ shiftEdge e ∈ S' := by
  rw [unshiftOneSubgraph_def, Finset.mem_filter]
  simp

/-- `unshiftOneSubgraph` is left inverse to `shiftOneSubgraph`. -/
@[simp]
theorem unshiftOneSubgraph_shiftOneSubgraph {k : ℕ} (S : Finset (Fin k × Fin k)) :
    unshiftOneSubgraph (shiftOneSubgraph S) = S := by
  ext e
  rw [mem_unshiftOneSubgraph, shiftEdge_mem_shiftOneSubgraph_iff]

/-- `shiftOneSubgraph` is right inverse to `unshiftOneSubgraph` on edge sets whose endpoints are
all nonzero. -/
theorem shiftOneSubgraph_unshiftOneSubgraph {k : ℕ}
    {S' : Finset (Fin (k + 1) × Fin (k + 1))}
    (h1 : ∀ e ∈ S', e.1 ≠ 0) (h2 : ∀ e ∈ S', e.2 ≠ 0) :
    shiftOneSubgraph (unshiftOneSubgraph S') = S' := by
  ext ⟨a, b⟩
  rw [mem_shiftOneSubgraph]
  constructor
  · rintro ⟨e₀, he₀, heq⟩
    have he' : shiftEdge e₀ ∈ S' := mem_unshiftOneSubgraph.mp he₀
    rwa [heq] at he'
  · intro hab
    have ha : a ≠ 0 := h1 (a, b) hab
    have hb : b ≠ 0 := h2 (a, b) hab
    refine ⟨(a.pred ha, b.pred hb), mem_unshiftOneSubgraph.mpr ?_, ?_⟩
    · simpa [shiftEdge_def] using hab
    · simp [shiftEdge_def]

/-- For `n = 2`, `shiftOneSubgraph` preserves and reflects `1`-subgraphs of `bipartPerm`. -/
theorem isOneSubgraph_shiftOneSubgraph_iff {m : ℕ}
    {S : Finset (Fin (m + 2) × Fin (m + 2))} :
    IsOneSubgraph (bipartPerm (m + 1) 2) (shiftOneSubgraph S) ↔
      IsOneSubgraph (bipartPerm m 2) S := by
  rw [isOneSubgraph_bipartPerm_iff, isOneSubgraph_bipartPerm_iff]
  have h1 : (∀ e' ∈ shiftOneSubgraph S, e'.1.1 < m + 1 ∧ m + 1 ≤ e'.2.1) ↔
      ∀ e ∈ S, e.1.1 < m ∧ m ≤ e.2.1 := by
    simp only [mem_shiftOneSubgraph]
    constructor
    · intro h e he
      have := h (shiftEdge e) ⟨e, he, rfl⟩
      simpa [shiftEdge_fst, shiftEdge_snd] using this
    · rintro h _ ⟨e, he, rfl⟩
      have := h e he
      simpa [shiftEdge_fst, shiftEdge_snd] using this
  have hcard : ∀ i : Fin (m + 2),
      ((shiftOneSubgraph S).filter fun e' ↦ e'.2 = i.succ).card =
        (S.filter fun e ↦ e.2 = i).card := by
    intro i
    symm
    refine Finset.card_bij (fun e _ ↦ shiftEdge e) ?_ ?_ ?_
    · intro e he
      rcases Finset.mem_filter.mp he with ⟨heS, rfl⟩
      exact Finset.mem_filter.mpr
        ⟨shiftEdge_mem_shiftOneSubgraph_iff.mpr heS, shiftEdge_snd e⟩
    · intro _ _ _ _ h
      exact shiftEdge_injective h
    · intro e' he'
      rcases Finset.mem_filter.mp he' with ⟨he'S, he'2⟩
      obtain ⟨e₀, he₀, rfl⟩ := mem_shiftOneSubgraph.mp he'S
      have h2 : e₀.2 = i := Fin.succ_injective _ he'2
      exact ⟨e₀, Finset.mem_filter.mpr ⟨he₀, h2⟩, rfl⟩
  have h2 : (∀ i' : Fin (m + 1 + 2), m + 1 ≤ i'.1 →
        ((shiftOneSubgraph S).filter fun e' ↦ e'.2 = i').card ≤ 1) ↔
      ∀ i : Fin (m + 2), m ≤ i.1 → (S.filter fun e ↦ e.2 = i).card ≤ 1 := by
    constructor
    · intro h i hi
      have hsucc := h i.succ (Nat.succ_le_succ hi)
      rwa [hcard i] at hsucc
    · intro h i' hi'
      let i : Fin (m + 2) := ⟨i'.1 - 1, by have := i'.2; omega⟩
      have hisucc : i.succ = i' := Fin.ext (by dsimp [i]; omega)
      have hi : m ≤ i.1 := by dsimp [i]; omega
      rw [← hisucc, hcard i]
      exact h i hi
  exact and_congr h1 h2

/-! ### Exact MVP prefix correspondence for Lemma 4.3 -/

private def shiftCar {m : ℕ} (c : Fin (m + 2)) : Fin (m + 3) :=
  if c.1 < 2 then c.castSucc else c.succ

private theorem shiftCar_strictMono {m : ℕ} : StrictMono (shiftCar (m := m)) := by
  intro a b hab
  dsimp [shiftCar]
  split_ifs with ha hb hb
  · exact Fin.castSucc_lt_castSucc_iff.mpr hab
  · exact Fin.lt_def.mpr (by dsimp; omega)
  · exact absurd (lt_trans (Fin.lt_def.mp hab) hb) ha
  · exact Fin.succ_lt_succ_iff.mpr hab

private theorem shiftCar_injective {m : ℕ} : Function.Injective (shiftCar (m := m)) :=
  shiftCar_strictMono.injective

private theorem shiftCar_of_lt_two {m : ℕ} {c : Fin (m + 2)} (hc : c.1 < 2) :
    shiftCar c = c.castSucc := by
  simp [shiftCar, hc]

private theorem shiftCar_of_two_le {m : ℕ} {c : Fin (m + 2)} (hc : 2 ≤ c.1) :
    shiftCar c = c.succ := by
  simp [shiftCar, not_lt_of_ge hc]

private theorem bipartPerm_succ_zero (m : ℕ) :
    bipartPerm (m + 1) 2 0 = ⟨2, by omega⟩ := by
  apply Fin.ext
  exact bipartPerm_apply_of_lt (Nat.zero_lt_succ m)

private theorem bipartPerm_succ_succ (m : ℕ) (i : Fin (m + 2)) :
    bipartPerm (m + 1) 2 i.succ = shiftCar (bipartPerm m 2 i) := by
  apply Fin.ext
  by_cases hi : i.1 < m
  · have hi' : i.succ.1 < m + 1 := Nat.succ_lt_succ hi
    have h2 : ¬ (bipartPerm m 2 i).1 < 2 := by
      rw [bipartPerm_apply_of_lt hi]
      omega
    rw [bipartPerm_apply_of_lt hi', shiftCar_of_two_le (le_of_not_gt h2)]
    simp [Fin.val_succ, bipartPerm_apply_of_lt hi]
    omega
  · have hge : m ≤ i.1 := le_of_not_gt hi
    have hge' : m + 1 ≤ i.succ.1 := Nat.succ_le_succ hge
    have h2 : (bipartPerm m 2 i).1 < 2 := by
      rw [bipartPerm_apply_of_ge hge]
      have := i.2
      omega
    rw [bipartPerm_apply_of_ge hge', shiftCar_of_lt_two h2]
    simp [bipartPerm_apply_of_ge hge]

private theorem subToPF_shiftOneSubgraph_two (m : ℕ)
    (S : Finset (Fin (m + 2) × Fin (m + 2))) :
    subToPF (bipartPerm (m + 1) 2) (shiftOneSubgraph S) ⟨2, by omega⟩ = 0 := by
  rw [← bipartPerm_succ_zero m]
  refine subToPF_apply_of_not_mem fun j hj ↦ ?_
  obtain ⟨e₀, _, heq⟩ := mem_shiftOneSubgraph.mp hj
  exact Fin.succ_ne_zero e₀.2 (congrArg Prod.snd heq)

private theorem subToPF_shiftOneSubgraph_shiftCar {m : ℕ}
    {S : Finset (Fin (m + 2) × Fin (m + 2))} (hS : IsOneSubgraph (bipartPerm m 2) S)
    (c : Fin (m + 2)) :
    subToPF (bipartPerm (m + 1) 2) (shiftOneSubgraph S) (shiftCar c) =
      (subToPF (bipartPerm m 2) S c).succ := by
  have hS' : IsOneSubgraph (bipartPerm (m + 1) 2) (shiftOneSubgraph S) :=
    isOneSubgraph_shiftOneSubgraph_iff.mpr hS
  let i := (bipartPerm m 2).symm c
  have hc : c = bipartPerm m 2 i := ((bipartPerm m 2).apply_symm_apply c).symm
  rw [hc, ← bipartPerm_succ_succ m i]
  by_cases hex : ∃ j : Fin (m + 2), (j, i) ∈ S
  · obtain ⟨j, hj⟩ := hex
    have hj' : (j.succ, i.succ) ∈ shiftOneSubgraph S :=
      shiftEdge_mem_shiftOneSubgraph_iff.mpr hj
    rw [subToPF_apply_of_mem hS' hj', subToPF_apply_of_mem hS hj]
  · push Not at hex
    have hex' : ∀ j' : Fin (m + 3), (j', i.succ) ∉ shiftOneSubgraph S := by
      intro j' hj'
      obtain ⟨e₀, he₀, heq⟩ := mem_shiftOneSubgraph.mp hj'
      have he2 : e₀.2 = i := Fin.succ_injective _ (congrArg Prod.snd heq)
      exact hex e₀.1 (by rwa [← he2])
    rw [subToPF_apply_of_not_mem hex', subToPF_apply_of_not_mem hex]

private def liftSpots {m : ℕ} (s0 : Option (Fin (m + 3)))
    (spots : Fin (m + 2) → Option (Fin (m + 2))) :
    Fin (m + 3) → Option (Fin (m + 3)) :=
  Fin.cons s0 fun s ↦ (spots s).map shiftCar

private theorem liftSpots_injective {m : ℕ} (s0 : Option (Fin (m + 3))) :
    Function.Injective (liftSpots (m := m) s0) := by
  intro spots₁ spots₂ h
  funext s
  have hs := congrFun h s.succ
  simp only [liftSpots, Fin.cons_succ] at hs
  exact Option.map_injective shiftCar_injective hs

private theorem liftSpots_zero {m : ℕ} (s0 : Option (Fin (m + 3)))
    (spots : Fin (m + 2) → Option (Fin (m + 2))) :
    liftSpots s0 spots 0 = s0 :=
  rfl

private theorem liftSpots_succ {m : ℕ} (s0 : Option (Fin (m + 3)))
    (spots : Fin (m + 2) → Option (Fin (m + 2))) (s : Fin (m + 2)) :
    liftSpots s0 spots s.succ = (spots s).map shiftCar :=
  rfl

private theorem update_liftSpots_zero {m : ℕ} (s0 v0 : Option (Fin (m + 3)))
    (spots : Fin (m + 2) → Option (Fin (m + 2))) :
    Function.update (liftSpots s0 spots) 0 v0 = liftSpots v0 spots := by
  funext t
  refine Fin.cases ?_ (fun s ↦ ?_) t
  · simp [liftSpots_zero]
  · simp [liftSpots_succ, Fin.succ_ne_zero]

private theorem update_liftSpots_succ {m : ℕ} (s0 : Option (Fin (m + 3)))
    (spots : Fin (m + 2) → Option (Fin (m + 2))) (s car : Fin (m + 2)) :
    Function.update (liftSpots s0 spots) s.succ (some (shiftCar car)) =
      liftSpots s0 (Function.update spots s (some car)) := by
  funext t
  refine Fin.cases ?_ (fun u ↦ ?_) t
  · simp [liftSpots_zero, (Fin.succ_ne_zero s).symm]
  · by_cases hus : u = s
    · subst hus
      simp [liftSpots_succ]
    · have hne : u.succ ≠ s.succ := fun h ↦ hus (Fin.succ_injective _ h)
      simp [liftSpots_succ, Function.update_of_ne hne, Function.update_of_ne hus]

private theorem firstFreeSpotFrom_liftSpots {m : ℕ} (s0 : Option (Fin (m + 3)))
    (spots : Fin (m + 2) → Option (Fin (m + 2))) (pref : Fin (m + 2)) :
    Combinatorics.firstFreeSpotFrom (liftSpots s0 spots) pref.succ =
      (Combinatorics.firstFreeSpotFrom spots pref).map Fin.succ := by
  cases hff : Combinatorics.firstFreeSpotFrom spots pref with
  | none =>
    rw [Combinatorics.firstFreeSpotFrom_eq_none_iff] at hff
    rw [Option.map_none, Combinatorics.firstFreeSpotFrom_eq_none_iff]
    intro t' ht'
    have hne : t' ≠ 0 := Fin.ne_of_gt (lt_of_lt_of_le (Fin.succ_pos pref) ht')
    let t := t'.pred hne
    have htsucc : t.succ = t' := Fin.succ_pred t' hne
    have hpt : pref ≤ t := Fin.succ_le_succ_iff.mp (htsucc.symm ▸ ht')
    rw [← htsucc, liftSpots_succ]
    intro hmap
    exact hff t hpt (Option.map_eq_none_iff.mp hmap)
  | some s =>
    rw [Combinatorics.firstFreeSpotFrom_eq_some_iff] at hff
    obtain ⟨hps, hsnone, hmin⟩ := hff
    rw [Option.map_some, Combinatorics.firstFreeSpotFrom_eq_some_iff]
    refine ⟨Fin.succ_le_succ_iff.mpr hps, ?_, fun t' hpt' ht's ↦ ?_⟩
    · rw [liftSpots_succ, hsnone, Option.map_none]
    · have hne : t' ≠ 0 := Fin.ne_of_gt (lt_of_lt_of_le (Fin.succ_pos pref) hpt')
      let t := t'.pred hne
      have htsucc : t.succ = t' := Fin.succ_pred t' hne
      have hpt : pref ≤ t := Fin.succ_le_succ_iff.mp (htsucc.symm ▸ hpt')
      have hts : t < s := Fin.succ_lt_succ_iff.mp (htsucc.symm ▸ ht's)
      rw [← htsucc, liftSpots_succ]
      intro hmap
      exact hmin t hpt hts (Option.map_eq_none_iff.mp hmap)

private theorem mvpParkStep_liftSpots {m : ℕ} (s0 : Option (Fin (m + 3)))
    (spots : Fin (m + 2) → Option (Fin (m + 2))) (car pref : Fin (m + 2)) :
    Combinatorics.mvpParkStep (liftSpots s0 spots) (shiftCar car) pref.succ =
      (Combinatorics.mvpParkStep spots car pref).map (liftSpots s0) := by
  rw [Combinatorics.mvpParkStep_def, Combinatorics.mvpParkStep_def, liftSpots_succ]
  cases hsp : spots pref with
  | none =>
    simp [update_liftSpots_succ]
  | some bumped =>
    simp only [Option.map_some, update_liftSpots_succ, firstFreeSpotFrom_liftSpots,
      Option.map_map]
    refine Option.map_congr fun u _ ↦ ?_
    exact update_liftSpots_succ s0 (Function.update spots pref (some car)) u bumped

private theorem mvpParkPrefix_shiftOneSubgraph_lt_two {m : ℕ}
    {S : Finset (Fin (m + 2) × Fin (m + 2))} (hS : IsOneSubgraph (bipartPerm m 2) S) :
    ∀ (k : ℕ) (hk : k ≤ 2),
      Combinatorics.mvpParkPrefix (subToPF (bipartPerm (m + 1) 2) (shiftOneSubgraph S)) k
          (by omega) =
        (Combinatorics.mvpParkPrefix (subToPF (bipartPerm m 2) S) k (by omega)).map
          (liftSpots none)
  | 0, _ => by
    rw [Combinatorics.mvpParkPrefix_zero, Combinatorics.mvpParkPrefix_zero, Option.map_some]
    congr 1
    funext t
    refine Fin.cases rfl (fun _ ↦ rfl) t
  | k + 1, hk => by
    have hk2 : k < 2 := Nat.lt_of_succ_le hk
    rw [Combinatorics.mvpParkPrefix_succ, Combinatorics.mvpParkPrefix_succ,
      mvpParkPrefix_shiftOneSubgraph_lt_two hS k (Nat.le_of_succ_le hk)]
    rcases Combinatorics.mvpParkPrefix (subToPF (bipartPerm m 2) S) k (by omega) with _ | spots
    · rfl
    · simp only [Option.map_some, Option.bind_some]
      have hcar : (⟨k, by omega⟩ : Fin (m + 3)) = shiftCar ⟨k, by omega⟩ := by
        rw [shiftCar_of_lt_two hk2]
        rfl
      rw [hcar, subToPF_shiftOneSubgraph_shiftCar hS ⟨k, by omega⟩]
      exact mvpParkStep_liftSpots none spots ⟨k, by omega⟩ _

private theorem mvpParkPrefix_shiftOneSubgraph_ge_two {m : ℕ}
    {S : Finset (Fin (m + 2) × Fin (m + 2))} (hS : IsOneSubgraph (bipartPerm m 2) S) :
    ∀ (d : ℕ) (hd : d ≤ m),
      Combinatorics.mvpParkPrefix (subToPF (bipartPerm (m + 1) 2) (shiftOneSubgraph S))
          (3 + d) (by omega) =
        (Combinatorics.mvpParkPrefix (subToPF (bipartPerm m 2) S) (2 + d) (by omega)).map
          (liftSpots (some ⟨2, by omega⟩))
  | 0, _ => by
    rw [Combinatorics.mvpParkPrefix_succ, mvpParkPrefix_shiftOneSubgraph_lt_two hS 2 le_rfl]
    rcases Combinatorics.mvpParkPrefix (subToPF (bipartPerm m 2) S) 2 (by omega) with _ | spots
    · rfl
    · simp only [Option.map_some, Option.bind_some]
      rw [show (⟨2, by omega⟩ : Fin (m + 3)) = ⟨2, by omega⟩ from rfl,
        subToPF_shiftOneSubgraph_two m S, Combinatorics.mvpParkStep_def, liftSpots_zero,
        update_liftSpots_zero]
  | d + 1, hd => by
    have hdm : d ≤ m := Nat.le_of_succ_le hd
    simp only [Nat.add_succ, Combinatorics.mvpParkPrefix_succ,
      mvpParkPrefix_shiftOneSubgraph_ge_two hS d hdm]
    rcases Combinatorics.mvpParkPrefix (subToPF (bipartPerm m 2) S) (2 + d) (by omega) with
      _ | spots
    · rfl
    · simp only [Option.map_some, Option.bind_some]
      have hcar : (⟨3 + d, by omega⟩ : Fin (m + 3)) = shiftCar ⟨2 + d, by omega⟩ := by
        rw [shiftCar_of_two_le (by dsimp; omega)]
        exact Fin.ext (by dsimp; omega)
      rw [hcar, subToPF_shiftOneSubgraph_shiftCar hS ⟨2 + d, by omega⟩]
      exact mvpParkStep_liftSpots (some ⟨2, by omega⟩) spots ⟨2 + d, by omega⟩ _

private theorem liftSpots_bipartPerm {m : ℕ} :
    liftSpots (some ⟨2, by omega⟩) (fun s : Fin (m + 2) ↦ some (bipartPerm m 2 s)) =
      fun s' : Fin (m + 3) ↦ some (bipartPerm (m + 1) 2 s') := by
  funext s'
  refine Fin.cases ?_ (fun s ↦ ?_) s'
  · rw [liftSpots_zero, bipartPerm_succ_zero]
  · rw [liftSpots_succ, bipartPerm_succ_succ, Option.map_some]

private theorem mvpParkPrefix_eq_of_eq {n : ℕ} {p : Fin n → Fin n} {k₁ k₂ : ℕ}
    (hk₁ : k₁ ≤ n) (hk₂ : k₂ ≤ n) (h : k₁ = k₂) :
    Combinatorics.mvpParkPrefix p k₁ hk₁ = Combinatorics.mvpParkPrefix p k₂ hk₂ := by
  subst h
  rfl

/-- For `n = 2`, shifting a `1`-subgraph preserves and reflects validity (`IsValidOneSubgraph`),
proving Lemma 4.3. -/
theorem isValidOneSubgraph_shiftOneSubgraph_iff {m : ℕ}
    {S : Finset (Fin (m + 2) × Fin (m + 2))} :
    IsValidOneSubgraph (bipartPerm (m + 1) 2) (shiftOneSubgraph S) ↔
      IsValidOneSubgraph (bipartPerm m 2) S := by
  rw [isValidOneSubgraph_iff, isValidOneSubgraph_iff, isOneSubgraph_shiftOneSubgraph_iff]
  constructor
  · rintro ⟨hS, hmvp'⟩
    refine ⟨hS, ?_⟩
    rw [Combinatorics.mvpOutcome?_eq_some_iff_mvpParkProcess, Combinatorics.mvpParkProcess_def]
      at hmvp' ⊢
    have hproc := mvpParkPrefix_shiftOneSubgraph_ge_two hS m le_rfl
    rw [mvpParkPrefix_eq_of_eq (by omega) le_rfl (by omega : 3 + m = m + 1 + 2),
      mvpParkPrefix_eq_of_eq (by omega) le_rfl (by omega : 2 + m = m + 2)] at hproc
    rw [hmvp'] at hproc
    obtain ⟨spots, hspots, heq⟩ := Option.map_eq_some_iff.mp hproc.symm
    have heq' : liftSpots (some ⟨2, by omega⟩) spots =
        liftSpots (some ⟨2, by omega⟩) (fun s ↦ some (bipartPerm m 2 s)) :=
      heq.trans liftSpots_bipartPerm.symm
    rw [liftSpots_injective (some ⟨2, by omega⟩) heq'] at hspots
    exact hspots
  · rintro ⟨hS, hmvp⟩
    refine ⟨hS, ?_⟩
    rw [Combinatorics.mvpOutcome?_eq_some_iff_mvpParkProcess, Combinatorics.mvpParkProcess_def]
      at hmvp ⊢
    have hproc := mvpParkPrefix_shiftOneSubgraph_ge_two hS m le_rfl
    rw [mvpParkPrefix_eq_of_eq (by omega) le_rfl (by omega : 3 + m = m + 1 + 2),
      mvpParkPrefix_eq_of_eq (by omega) le_rfl (by omega : 2 + m = m + 2)] at hproc
    rw [hmvp, Option.map_some, liftSpots_bipartPerm] at hproc
    exact hproc

/-- Bijection from `validOneSubgraphs (bipartPerm m 2)` onto the subtype of
`validOneSubgraphs (bipartPerm (m + 1) 2)` where vertex `0` has no incident edge
(Lemma 4.3). -/
def addFirstValidEquiv (m : ℕ) :
    validOneSubgraphs (bipartPerm m 2) ≃
      { S' : validOneSubgraphs (bipartPerm (m + 1) 2) // ∀ e ∈ S'.1, e.1 ≠ 0 } where
  toFun S :=
    ⟨⟨shiftOneSubgraph S.1,
        mem_validOneSubgraphs.mpr
          (isValidOneSubgraph_shiftOneSubgraph_iff.mpr (mem_validOneSubgraphs.mp S.2))⟩,
      fun _ he ↦ fst_ne_zero_of_mem_shiftOneSubgraph he⟩
  invFun S' :=
    ⟨unshiftOneSubgraph S'.1.1, by
      have hS' := mem_validOneSubgraphs.mp S'.1.2
      have h2 : ∀ e ∈ S'.1.1, e.2 ≠ 0 := by
        intro e he
        have hge : m + 1 ≤ e.2.1 :=
          (isOneSubgraph_bipartPerm_iff.mp hS'.isOneSubgraph).1 e he |>.2
        exact Fin.ne_of_gt (Fin.lt_def.mpr (by dsimp; omega))
      have hshift : shiftOneSubgraph (unshiftOneSubgraph S'.1.1) = S'.1.1 :=
        shiftOneSubgraph_unshiftOneSubgraph S'.2 h2
      rw [mem_validOneSubgraphs, ← isValidOneSubgraph_shiftOneSubgraph_iff, hshift]
      exact hS'⟩
  left_inv S := Subtype.ext (unshiftOneSubgraph_shiftOneSubgraph S.1)
  right_inv S' := by
    apply Subtype.ext
    apply Subtype.ext
    have hS' := (mem_validOneSubgraphs.mp S'.1.2).isOneSubgraph
    have h2 : ∀ e ∈ S'.1.1, e.2 ≠ 0 := by
      intro e he
      have hge : m + 1 ≤ e.2.1 := (isOneSubgraph_bipartPerm_iff.mp hS').1 e he |>.2
      exact Fin.ne_of_gt (Fin.lt_def.mpr (by dsimp; omega))
    exact shiftOneSubgraph_unshiftOneSubgraph S'.2 h2

/-- Evaluation of `addFirstValidEquiv` on the underlying edge set. -/
@[simp]
theorem addFirstValidEquiv_apply (m : ℕ) (S : validOneSubgraphs (bipartPerm m 2)) :
    (addFirstValidEquiv m S).1.1 = shiftOneSubgraph S.1 := by
  rfl

/-- Evaluation of `(addFirstValidEquiv m).symm` on the underlying edge set. -/
@[simp]
theorem addFirstValidEquiv_symm_apply (m : ℕ)
    (S' : { S' : validOneSubgraphs (bipartPerm (m + 1) 2) // ∀ e ∈ S'.1, e.1 ≠ 0 }) :
    ((addFirstValidEquiv m).symm S').1 = unshiftOneSubgraph S'.1.1 := by
  rfl

/-- Counting split of `validOneSubgraphs (bipartPerm (m + 1) 2)` into subgraphs where vertex `0`
is isolated (counted by `validOneSubgraphs (bipartPerm m 2)`) and those with an edge incident to
vertex `0`. -/
theorem card_validOneSubgraphs_bipartPerm_two_eq (m : ℕ) :
    (validOneSubgraphs (bipartPerm (m + 1) 2)).card =
      (validOneSubgraphs (bipartPerm m 2)).card +
        ((validOneSubgraphs (bipartPerm (m + 1) 2)).filter
          fun S ↦ ∃ e ∈ S, e.1 = 0).card := by
  have hpart := Finset.card_filter_add_card_filter_not
    (s := validOneSubgraphs (bipartPerm (m + 1) 2))
    (p := fun S ↦ ∀ e ∈ S, e.1 ≠ 0)
  have hiso :
      ((validOneSubgraphs (bipartPerm (m + 1) 2)).filter fun S ↦ ∀ e ∈ S, e.1 ≠ 0).card =
        (validOneSubgraphs (bipartPerm m 2)).card := by
    symm
    refine Finset.card_bij (fun S _ ↦ shiftOneSubgraph S) ?_ ?_ ?_
    · intro S hS
      rw [Finset.mem_filter, mem_validOneSubgraphs]
      exact ⟨isValidOneSubgraph_shiftOneSubgraph_iff.mpr (mem_validOneSubgraphs.mp hS),
        fun _ he ↦ fst_ne_zero_of_mem_shiftOneSubgraph he⟩
    · intro S₁ _ S₂ _ heq
      have h := congrArg unshiftOneSubgraph heq
      simpa using h
    · intro S' hS'
      rw [Finset.mem_filter, mem_validOneSubgraphs] at hS'
      rcases hS' with ⟨hval, h1⟩
      have h2 : ∀ e ∈ S', e.2 ≠ 0 := by
        intro e he
        have hge : m + 1 ≤ e.2.1 :=
          (isOneSubgraph_bipartPerm_iff.mp hval.isOneSubgraph).1 e he |>.2
        exact Fin.ne_of_gt (Fin.lt_def.mpr (by dsimp; omega))
      have hshift : shiftOneSubgraph (unshiftOneSubgraph S') = S' :=
        shiftOneSubgraph_unshiftOneSubgraph h1 h2
      refine ⟨unshiftOneSubgraph S', mem_validOneSubgraphs.mpr ?_, hshift⟩
      rwa [← isValidOneSubgraph_shiftOneSubgraph_iff, hshift]
  have hnoniso :
      ((validOneSubgraphs (bipartPerm (m + 1) 2)).filter fun S ↦ ¬ ∀ e ∈ S, e.1 ≠ 0) =
        (validOneSubgraphs (bipartPerm (m + 1) 2)).filter fun S ↦ ∃ e ∈ S, e.1 = 0 := by
    ext S
    simp
  rw [← hpart, hiso, hnoniso]

/-- Paper Example 4.4: for `m = 3` and `S = {(0, 4), (1, 3)}`, both
`S` and `shiftOneSubgraph S = {(1, 5), (2, 4)}` are valid `1`-subgraphs, with parking functions
`![1, 0, 0, 1, 2]` (`(2, 1, 1, 2, 3)`) and `![2, 1, 0, 1, 2, 3]` (`(3, 2, 1, 2, 3, 4)`). -/
theorem example_insert_valid :
    let S : Finset (Fin 5 × Fin 5) := {(0, 4), (1, 3)}
    subToPF (bipartPerm 3 2) S = ![1, 0, 0, 1, 2] ∧
      IsValidOneSubgraph (bipartPerm 3 2) S ∧
      shiftOneSubgraph S = {(1, 5), (2, 4)} ∧
      subToPF (bipartPerm 4 2) (shiftOneSubgraph S) = ![2, 1, 0, 1, 2, 3] ∧
      IsValidOneSubgraph (bipartPerm 4 2) (shiftOneSubgraph S) := by
  intro S
  have hb3 : ⇑(bipartPerm 3 2) = (![2, 3, 4, 0, 1] : Fin 5 → Fin 5) := by
    funext i
    fin_cases i <;> apply Fin.ext <;>
      first
      | exact bipartPerm_apply_of_lt (by decide)
      | exact bipartPerm_apply_of_ge (by decide)
  have h1S : IsOneSubgraph (bipartPerm 3 2) S := by
    rw [isOneSubgraph_bipartPerm_iff]
    refine ⟨by simp [S], fun i _ ↦ ?_⟩
    fin_cases i <;> decide
  have hp : subToPF (bipartPerm 3 2) S = ![1, 0, 0, 1, 2] := by
    funext c
    fin_cases c
    · change subToPF (bipartPerm 3 2) S (bipartPerm 3 2 3) = 1
      exact subToPF_apply_of_mem h1S (by decide)
    · change subToPF (bipartPerm 3 2) S (bipartPerm 3 2 4) = 0
      exact subToPF_apply_of_mem h1S (by decide)
    · change subToPF (bipartPerm 3 2) S (bipartPerm 3 2 0) = 0
      exact subToPF_apply_of_not_mem (by decide)
    · change subToPF (bipartPerm 3 2) S (bipartPerm 3 2 1) = 1
      exact subToPF_apply_of_not_mem (by decide)
    · change subToPF (bipartPerm 3 2) S (bipartPerm 3 2 2) = 2
      exact subToPF_apply_of_not_mem (by decide)
  let g3 : Fin 6 → Fin 5 → Option (Fin 5) := ![
    ![none, none, none, none, none],
    ![none, some 0, none, none, none],
    ![some 1, some 0, none, none, none],
    ![some 2, some 0, some 1, none, none],
    ![some 2, some 3, some 1, some 0, none],
    ![some 2, some 3, some 4, some 0, some 1]
  ]
  have hval3 : IsValidOneSubgraph (bipartPerm 3 2) S := by
    rw [isValidOneSubgraph_iff, hp]
    refine ⟨h1S, mvpOutcome?_eq_some_of_trace g3 (by decide)
      (fun k ↦ by rw [mvpParkStep_eq_some_iff]; fin_cases k <;> decide) (fun s ↦ ?_)⟩
    fin_cases s <;> simp [g3, hb3]
  have hshift : shiftOneSubgraph S = ({(1, 5), (2, 4)} : Finset (Fin 6 × Fin 6)) := by
    ext ⟨a, b⟩
    simp [S, shiftEdge_def]
    aesop
  have hb4 : ⇑(bipartPerm 4 2) = (![2, 3, 4, 5, 0, 1] : Fin 6 → Fin 6) := by
    funext i
    fin_cases i <;> apply Fin.ext <;>
      first
      | exact bipartPerm_apply_of_lt (by decide)
      | exact bipartPerm_apply_of_ge (by decide)
  have h1S' : IsOneSubgraph (bipartPerm 4 2) (shiftOneSubgraph S) :=
    isOneSubgraph_shiftOneSubgraph_iff.mpr h1S
  have hp' : subToPF (bipartPerm 4 2) (shiftOneSubgraph S) = ![2, 1, 0, 1, 2, 3] := by
    rw [hshift]
    have h1S'' : IsOneSubgraph (bipartPerm 4 2) {(1, 5), (2, 4)} := hshift ▸ h1S'
    funext c
    fin_cases c
    · change subToPF (bipartPerm 4 2) {(1, 5), (2, 4)} (bipartPerm 4 2 4) = 2
      exact subToPF_apply_of_mem h1S'' (by decide)
    · change subToPF (bipartPerm 4 2) {(1, 5), (2, 4)} (bipartPerm 4 2 5) = 1
      exact subToPF_apply_of_mem h1S'' (by decide)
    · change subToPF (bipartPerm 4 2) {(1, 5), (2, 4)} (bipartPerm 4 2 0) = 0
      exact subToPF_apply_of_not_mem (by decide)
    · change subToPF (bipartPerm 4 2) {(1, 5), (2, 4)} (bipartPerm 4 2 1) = 1
      exact subToPF_apply_of_not_mem (by decide)
    · change subToPF (bipartPerm 4 2) {(1, 5), (2, 4)} (bipartPerm 4 2 2) = 2
      exact subToPF_apply_of_not_mem (by decide)
    · change subToPF (bipartPerm 4 2) {(1, 5), (2, 4)} (bipartPerm 4 2 3) = 3
      exact subToPF_apply_of_not_mem (by decide)
  let g4 : Fin 7 → Fin 6 → Option (Fin 6) := ![
    ![none, none, none, none, none, none],
    ![none, none, some 0, none, none, none],
    ![none, some 1, some 0, none, none, none],
    ![some 2, some 1, some 0, none, none, none],
    ![some 2, some 3, some 0, some 1, none, none],
    ![some 2, some 3, some 4, some 1, some 0, none],
    ![some 2, some 3, some 4, some 5, some 0, some 1]
  ]
  have hval4 : IsValidOneSubgraph (bipartPerm 4 2) (shiftOneSubgraph S) := by
    rw [isValidOneSubgraph_iff, hp']
    refine ⟨h1S', mvpOutcome?_eq_some_of_trace g4 (by decide)
      (fun k ↦ by rw [mvpParkStep_eq_some_iff]; fin_cases k <;> decide) (fun s ↦ ?_)⟩
    fin_cases s <;> simp [g4, hb4]
  exact ⟨hp, hval3, hshift, hp', hval4⟩

end Papers.arxiv_2309_11788
