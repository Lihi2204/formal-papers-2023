module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arthur Braida, Simon Martiel, Ioan Todinca,
   "Anti-crossings occurrence as exponentially closing gaps in Quantum Annealing",
   arXiv:2304.12872, https://arxiv.org/abs/2304.12872, DOI:
   https://doi.org/10.1103/PhysRevA.109.022415. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2304_12872.IrregularBipartiteDefs

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PaperLib.Combinatorics.SpectralGraph.Nosal
import PaperLib.Combinatorics.SpectralGraph.SpectralRadius

/-!
# Section 4.2 Main Theorems: Grid Component Embedding and Anti-Crossing Existence

Completes Section 4.2 of Braida–Martiel–Todinca (`arXiv:2304.12872`) on
top of `IrregularBipartiteDefs`:

## Main definitions

* `Papers.arxiv_2304_12872.irregGridConfig`: first-excited MaxCut configurations on
  `irregBipartiteGraph r l k₁ k₂` indexed by `(a, b) : Fin (k₁ + 1) × Fin (k₂ + 1)`.

## Main results

* `Papers.arxiv_2304_12872.firstExcitedGap_irregBipartiteGraph`: `ΔH₁(G(r, l, k₁, k₂)) = 2`.
* `Papers.arxiv_2304_12872.irregBipartiteGraph_grid_embedding_and_lambdaLoc_ge`: injective
  homomorphism `rectGrid (k₁ + 1) (k₂ + 1) →g maxCutLocGraph G (leftA 0)` at Hamming distance
  `≥ 2r` from `y_gs`, yielding `(4 k₁ k₂ + 2(k₁ + k₂)) / ((k₁ + 1)(k₂ + 1)) ≤ λ₀(G_loc)`.
* `Papers.arxiv_2304_12872.irreg_grid_avgDegree_gt_n_alphaT_iff`: exact algebraic equivalence
  `4(1 - 1/(k + 1)) > 4 · 2 / d_avg(G) ↔ k > 2(r + l) / (r(r - 2) + l(l - 2))` (L399–L408).
* `Papers.arxiv_2304_12872.theorem_irregular_bipartite_ac`: full AC existence theorem
  (`λ₀(G_loc) > n · α_T > (n - 1) · α_T` and `0 < s_dl < s_dg < s_lg < 1`).
* `Papers.arxiv_2304_12872.irreg_boundary_16_and_minimal_18`: boundary `(3, 3, 2)` (`16`
  nodes) and minimal AC instances `(3, 3, 3)` and `(4, 3, 2)` (`18` nodes, L408).
-/

public section

open Finset SimpleGraph

namespace Papers.arxiv_2304_12872

section IrregularBipartiteACProofs

/-- Complete-bipartite rigidity helper: if `fA, fB : Fin m → Bool` (`3 ≤ m`) have fewer than `m`
pairs `(i, j)` with `fA i ≠ fB j`, then `fA` and `fB` are constant and equal. -/
private lemma complete_bipartite_rigidity {m : ℕ} (hm : 3 ≤ m) (fA fB : Fin m → Bool)
    (hcard : ((Finset.univ ×ˢ Finset.univ : Finset (Fin m × Fin m)).filter
      fun p ↦ fA p.1 ≠ fB p.2).card < m) :
    ∃ c : Bool, (∀ i, fA i = c) ∧ (∀ j, fB j = c) := by
  let a := (Finset.univ.filter fun i : Fin m ↦ fA i = true).card
  let b := (Finset.univ.filter fun j : Fin m ↦ fB j = true).card
  let a0 := (Finset.univ.filter fun i : Fin m ↦ fA i = false).card
  let b0 := (Finset.univ.filter fun j : Fin m ↦ fB j = false).card
  have ha_sum : a + a0 = m := by
    have h := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin m))
      (fun i ↦ fA i = true) (fun _ ↦ (1 : ℕ))
    have hneg : (Finset.univ.filter fun i : Fin m ↦ ¬ fA i = true) =
        (Finset.univ.filter fun i : Fin m ↦ fA i = false) := by
      ext i; simp only [mem_filter, mem_univ, true_and]; cases fA i <;> simp
    rw [hneg] at h
    simpa [a, a0] using h
  have hb_sum : b + b0 = m := by
    have h := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin m))
      (fun j ↦ fB j = true) (fun _ ↦ (1 : ℕ))
    have hneg : (Finset.univ.filter fun j : Fin m ↦ ¬ fB j = true) =
        (Finset.univ.filter fun j : Fin m ↦ fB j = false) := by
      ext j; simp only [mem_filter, mem_univ, true_and]; cases fB j <;> simp
    rw [hneg] at h
    simpa [b, b0] using h
  have hprod_card : ((Finset.univ ×ˢ Finset.univ : Finset (Fin m × Fin m)).filter
      fun p ↦ fA p.1 ≠ fB p.2).card = a * b0 + a0 * b := by
    let S1 := (Finset.univ.filter fun i : Fin m ↦ fA i = true) ×ˢ
      (Finset.univ.filter fun j : Fin m ↦ fB j = false)
    let S2 := (Finset.univ.filter fun i : Fin m ↦ fA i = false) ×ˢ
      (Finset.univ.filter fun j : Fin m ↦ fB j = true)
    have heq : ((Finset.univ ×ˢ Finset.univ : Finset (Fin m × Fin m)).filter
        fun p ↦ fA p.1 ≠ fB p.2) = S1 ∪ S2 := by
      ext ⟨i, j⟩
      simp only [S1, S2, mem_filter, mem_product, mem_univ, true_and, mem_union]
      cases fA i <;> cases fB j <;> simp
    have hdisj : Disjoint S1 S2 := Finset.disjoint_left.mpr fun ⟨i, j⟩ h1 h2 ↦ by
      simp only [S1, S2, mem_product, mem_filter] at h1 h2
      rw [h1.1.2] at h2; simp at h2
    rw [heq, Finset.card_union_of_disjoint hdisj, Finset.card_product, Finset.card_product]
  rw [hprod_card] at hcard
  have hcases : (a = 0 ∧ b = 0) ∨ (a = m ∧ b = m) := by
    by_cases ha0 : a = 0
    · left
      have ha0_eq : a0 = m := by omega
      rw [ha0, ha0_eq, zero_mul, zero_add] at hcard
      have hb0' : b = 0 := by
        by_contra hbpos
        have : m * 1 ≤ m * b := Nat.mul_le_mul_left m (Nat.pos_of_ne_zero hbpos)
        omega
      exact ⟨ha0, hb0'⟩
    · by_cases ham : a = m
      · right
        have ha0_eq : a0 = 0 := by omega
        rw [ham, ha0_eq, zero_mul, add_zero] at hcard
        have hb0' : b0 = 0 := by
          by_contra hbpos
          have : m * 1 ≤ m * b0 := Nat.mul_le_mul_left m (Nat.pos_of_ne_zero hbpos)
          omega
        exact ⟨ham, by omega⟩
      · exfalso
        have h1 : 1 * b0 ≤ a * b0 := Nat.mul_le_mul_right b0 (by omega)
        have h2 : 1 * b ≤ a0 * b := Nat.mul_le_mul_right b (by omega)
        omega
  rcases hcases with ⟨ha0, hb0⟩ | ⟨ham, hbm⟩
  · refine ⟨false, fun i ↦ ?_, fun j ↦ ?_⟩
    · by_contra hne
      have hi : fA i = true := by cases h : fA i <;> simp_all
      have : 0 < a := Finset.card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
      omega
    · by_contra hne
      have hj : fB j = true := by cases h : fB j <;> simp_all
      have : 0 < b := Finset.card_pos.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩⟩
      omega
  · refine ⟨true, fun i ↦ ?_, fun j ↦ ?_⟩
    · by_contra hne
      have hi : fA i = false := by cases h : fA i <;> simp_all
      have : 0 < a0 := Finset.card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
      omega
    · by_contra hne
      have hj : fB j = false := by cases h : fB j <;> simp_all
      have : 0 < b0 := Finset.card_pos.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩⟩
      omega

/-- Path transition parity lemma: for a Boolean sequence `z : Fin (k + 2) → Bool`, the number of
adjacent transitions `z i ≠ z (i + 1)` has the same parity as `z 0 ≠ z (k + 1)`. -/
private lemma path_transitions_parity {k : ℕ} (z : Fin (k + 2) → Bool) :
    (Finset.univ.filter fun i : Fin (k + 1) ↦
      z ⟨i.1, by omega⟩ ≠ z ⟨i.1 + 1, by omega⟩).card % 2 =
      if z 0 = z ⟨k + 1, by omega⟩ then 0 else 1 := by
  induction k with
  | zero =>
    have h1 : (Finset.univ.filter fun i : Fin 1 ↦
        z ⟨i.1, by omega⟩ ≠ z ⟨i.1 + 1, by omega⟩).card =
        if z 0 = z ⟨1, by omega⟩ then 0 else 1 := by
      by_cases h : z 0 = z ⟨1, by omega⟩
      · simp only [h, ↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro i _; fin_cases i; exact not_not.mpr h
      · simp only [h, ↓reduceIte]
        have heq : (Finset.univ.filter fun i : Fin 1 ↦
            z ⟨i.1, by omega⟩ ≠ z ⟨i.1 + 1, by omega⟩) = {0} := by
          ext i; fin_cases i
          simp only [mem_filter, mem_univ, true_and, mem_singleton]
          exact ⟨fun _ ↦ rfl, fun _ ↦ h⟩
        rw [heq, Finset.card_singleton]
    rw [h1]; split_ifs <;> rfl
  | succ k ih =>
    let z' : Fin (k + 2) → Bool := fun i ↦ z ⟨i.1, by omega⟩
    have hsplit : (Finset.univ.filter fun i : Fin (k + 2) ↦
        z ⟨i.1, by omega⟩ ≠ z ⟨i.1 + 1, by omega⟩).card =
        (Finset.univ.filter fun i : Fin (k + 1) ↦
          z' ⟨i.1, by omega⟩ ≠ z' ⟨i.1 + 1, by omega⟩).card +
        if z ⟨k + 1, by omega⟩ ≠ z ⟨k + 2, by omega⟩ then 1 else 0 := by
      rw [Finset.card_filter, Fin.sum_univ_castSucc, ← Finset.card_filter]
      rfl
    rw [hsplit, Nat.add_mod]
    have hih := ih z'
    have h0 : z' 0 = z 0 := rfl
    have hlast : z' ⟨k + 1, by omega⟩ = z ⟨k + 1, by omega⟩ := rfl
    rw [h0, hlast] at hih
    rw [hih]
    cases z 0 <;> cases z ⟨k + 1, by omega⟩ <;> cases z ⟨k + 2, by omega⟩ <;> rfl

/-- **Section 4.2 first excited gap**: for `3 ≤ r`, `3 ≤ l`, `1 ≤ k₁`, `1 ≤ k₂`,
`firstExcitedGap (irregBipartiteGraph r l k₁ k₂) = 2` (equals `minDegree`). -/
theorem firstExcitedGap_irregBipartiteGraph {r l k₁ k₂ : ℕ}
    (hr : 3 ≤ r) (hl : 3 ≤ l) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) :
    firstExcitedGap (irregBipartiteGraph r l k₁ k₂) = 2 := by
  let G := irregBipartiteGraph r l k₁ k₂
  have ⟨hE, hmin⟩ := card_edgeFinset_and_minDegree_irregBipartiteGraph hr hl hk₁ hk₂
  have hE_pos : 0 < G.edgeFinset.card := by rw [hE]; positivity
  have hconn := connected_irregBipartiteGraph (k₂ := k₂) hr hl hk₁
  have hbip := isBipartite_irregBipartiteGraph r l k₁ k₂
  obtain ⟨y_gs, hy_gs, _⟩ := existsUnique_fixed_groundState hconn hbip (.leftA ⟨0, by omega⟩)
  have ⟨hge1, hle_min, _⟩ := general_bipartite_n_mul_alphaT hconn hbip hE_pos _ hy_gs
  rw [hmin] at hle_min
  have hno1 : ∀ x : IrregVert r l k₁ k₂ → Bool, uncutCard G x ≠ 1 := by
    intro x hx1
    let z : IrregVert r l k₁ k₂ → Bool := fun v ↦ xor (x v) (irregColor v)
    have huncut_iff : ∀ u v : IrregVert r l k₁ k₂, G.Adj u v → (x u = x v ↔ z u ≠ z v) := by
      intro u v hadj
      have hc := (uncutCard_eq_zero_iff G irregColor).mp
        (uncutCard_irregColor_eq_zero r l k₁ k₂) u v hadj
      dsimp only [z]
      revert hc
      generalize x u = a; generalize x v = b
      generalize irregColor u = c; generalize irregColor v = d
      cases a <;> cases b <;> cases c <;> cases d <;> decide
    have hKL_lt : ((Finset.univ ×ˢ Finset.univ : Finset (Fin l × Fin l)).filter
        fun p ↦ z (.leftA p.1) ≠ z (.leftB p.2)).card < l := by
      have hle : ((Finset.univ ×ˢ Finset.univ : Finset (Fin l × Fin l)).filter
          fun p ↦ z (.leftA p.1) ≠ z (.leftB p.2)).card ≤ uncutCard G x := by
        rw [uncutCard_eq]
        refine Finset.card_le_card_of_injOn (fun p ↦ s(IrregVert.leftA p.1, IrregVert.leftB p.2))
          ?_ ?_
        · intro ⟨i, j⟩ hp
          rw [Finset.mem_coe, mem_filter] at hp
          rw [Finset.mem_coe, mem_uncutEdges_iff, mem_edgeFinset]
          have hadj : G.Adj (.leftA i) (.leftB j) := by
            rw [irregBipartiteGraph_adj, irregAdj_eq]; trivial
          exact ⟨hadj, (isCutEdge_eq_false_iff x _ _).mpr ((huncut_iff _ _ hadj).mpr hp.2)⟩
        · intro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ heq
          rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, _⟩
          · exact Prod.ext (IrregVert.leftA.inj h1) (IrregVert.leftB.inj h2)
          · simp at h1
      omega
    have hKR_lt : ((Finset.univ ×ˢ Finset.univ : Finset (Fin r × Fin r)).filter
        fun p ↦ z (.rightA p.1) ≠ z (.rightB p.2)).card < r := by
      have hle : ((Finset.univ ×ˢ Finset.univ : Finset (Fin r × Fin r)).filter
          fun p ↦ z (.rightA p.1) ≠ z (.rightB p.2)).card ≤ uncutCard G x := by
        rw [uncutCard_eq]
        refine Finset.card_le_card_of_injOn
          (fun p ↦ s(IrregVert.rightA p.1, IrregVert.rightB p.2)) ?_ ?_
        · intro ⟨i, j⟩ hp
          rw [Finset.mem_coe, mem_filter] at hp
          rw [Finset.mem_coe, mem_uncutEdges_iff, mem_edgeFinset]
          have hadj : G.Adj (.rightA i) (.rightB j) := by
            rw [irregBipartiteGraph_adj, irregAdj_eq]; trivial
          exact ⟨hadj, (isCutEdge_eq_false_iff x _ _).mpr ((huncut_iff _ _ hadj).mpr hp.2)⟩
        · intro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ heq
          rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, _⟩
          · exact Prod.ext (IrregVert.rightA.inj h1) (IrregVert.rightB.inj h2)
          · simp at h1
      omega
    obtain ⟨cL, hcLA, hcLB⟩ := complete_bipartite_rigidity hl
      (fun i ↦ z (.leftA i)) (fun j ↦ z (.leftB j)) hKL_lt
    obtain ⟨cR, hcRA, hcRB⟩ := complete_bipartite_rigidity hr
      (fun i ↦ z (.rightA i)) (fun j ↦ z (.rightB j)) hKR_lt
    let vP1 : Fin (k₁ + 2) → IrregVert r l k₁ k₂ := fun i ↦
      if h0 : i.1 = 0 then .leftA ⟨0, by omega⟩
      else if hk : i.1 = k₁ + 1 then
        if Even k₁ then .rightB ⟨0, by omega⟩ else .rightA ⟨0, by omega⟩
      else .path1 ⟨i.1 - 1, by omega⟩
    let vP2 : Fin (k₂ + 2) → IrregVert r l k₁ k₂ := fun i ↦
      if h0 : i.1 = 0 then .leftA ⟨1, by omega⟩
      else if hk : i.1 = k₂ + 1 then
        if Even k₂ then .rightB ⟨1, by omega⟩ else .rightA ⟨1, by omega⟩
      else .path2 ⟨i.1 - 1, by omega⟩
    have hvP1_0 : vP1 ⟨0, by omega⟩ = .leftA ⟨0, by omega⟩ := by dsimp only [vP1]; rfl
    have hvP1_1 : vP1 ⟨1, by omega⟩ = .path1 ⟨0, by omega⟩ := by
      dsimp only [vP1]; simp only [show (1 : ℕ) ≠ 0 by omega, show (1 : ℕ) ≠ k₁ + 1 by omega,
        ↓reduceDIte]
    have hvP1_k : vP1 ⟨k₁, by omega⟩ = .path1 ⟨k₁ - 1, by omega⟩ := by
      dsimp only [vP1]; simp only [show k₁ ≠ 0 by omega, show k₁ ≠ k₁ + 1 by omega, ↓reduceDIte]
    have hvP1_k1 : vP1 ⟨k₁ + 1, by omega⟩ =
        if Even k₁ then .rightB ⟨0, by omega⟩ else .rightA ⟨0, by omega⟩ := by
      dsimp only [vP1]; simp only [show k₁ + 1 ≠ 0 by omega, ↓reduceDIte]
    have hvP1_mid : ∀ (m : ℕ) (h1 : 1 ≤ m) (h2 : m ≤ k₁),
        vP1 ⟨m, by omega⟩ = .path1 ⟨m - 1, by omega⟩ := fun m h1 h2 ↦ by
      dsimp only [vP1]; simp only [show m ≠ 0 by omega, show m ≠ k₁ + 1 by omega, ↓reduceDIte]
    have hvP2_0 : vP2 ⟨0, by omega⟩ = .leftA ⟨1, by omega⟩ := by dsimp only [vP2]; rfl
    have hvP2_1 : vP2 ⟨1, by omega⟩ = .path2 ⟨0, by omega⟩ := by
      dsimp only [vP2]; simp only [show (1 : ℕ) ≠ 0 by omega, show (1 : ℕ) ≠ k₂ + 1 by omega,
        ↓reduceDIte]
    have hvP2_k : vP2 ⟨k₂, by omega⟩ = .path2 ⟨k₂ - 1, by omega⟩ := by
      dsimp only [vP2]; simp only [show k₂ ≠ 0 by omega, show k₂ ≠ k₂ + 1 by omega, ↓reduceDIte]
    have hvP2_k1 : vP2 ⟨k₂ + 1, by omega⟩ =
        if Even k₂ then .rightB ⟨1, by omega⟩ else .rightA ⟨1, by omega⟩ := by
      dsimp only [vP2]; simp only [show k₂ + 1 ≠ 0 by omega, ↓reduceDIte]
    have hvP2_mid : ∀ (m : ℕ) (h1 : 1 ≤ m) (h2 : m ≤ k₂),
        vP2 ⟨m, by omega⟩ = .path2 ⟨m - 1, by omega⟩ := fun m h1 h2 ↦ by
      dsimp only [vP2]; simp only [show m ≠ 0 by omega, show m ≠ k₂ + 1 by omega, ↓reduceDIte]
    have hvP1_adj : ∀ i : Fin (k₁ + 1), G.Adj (vP1 ⟨i.1, by omega⟩) (vP1 ⟨i.1 + 1, by omega⟩) := by
      intro i
      rw [irregBipartiteGraph_adj, irregAdj_eq]
      by_cases h0 : i.1 = 0
      · have hL : vP1 ⟨i.1, by omega⟩ = .leftA ⟨0, by omega⟩ := by simp only [h0]; exact hvP1_0
        have hR : vP1 ⟨i.1 + 1, by omega⟩ = .path1 ⟨0, by omega⟩ := by simp only [h0]; exact hvP1_1
        rw [hL, hR]; exact ⟨rfl, rfl⟩
      · by_cases hk : i.1 + 1 = k₁ + 1
        · have hL : vP1 ⟨i.1, by omega⟩ = .path1 ⟨k₁ - 1, by omega⟩ := by
            have hi : i.1 = k₁ := by omega
            simp only [hi]; exact hvP1_k
          have hR : vP1 ⟨i.1 + 1, by omega⟩ =
              if Even k₁ then .rightB ⟨0, by omega⟩ else .rightA ⟨0, by omega⟩ := by
            simp only [hk]; exact hvP1_k1
          rw [hL, hR]
          by_cases hev : Even k₁
          · simp [hev]; omega
          · simp [hev, Nat.not_even_iff_odd.mp hev]; omega
        · rw [hvP1_mid i.1 (by omega) (by omega), hvP1_mid (i.1 + 1) (by omega) (by omega)]
          exact Or.inl (by dsimp; omega)
    have hvP2_adj : ∀ i : Fin (k₂ + 1), G.Adj (vP2 ⟨i.1, by omega⟩) (vP2 ⟨i.1 + 1, by omega⟩) := by
      intro i
      rw [irregBipartiteGraph_adj, irregAdj_eq]
      by_cases h0 : i.1 = 0
      · have hL : vP2 ⟨i.1, by omega⟩ = .leftA ⟨1, by omega⟩ := by simp only [h0]; exact hvP2_0
        have hR : vP2 ⟨i.1 + 1, by omega⟩ = .path2 ⟨0, by omega⟩ := by simp only [h0]; exact hvP2_1
        rw [hL, hR]; exact ⟨rfl, rfl⟩
      · by_cases hk : i.1 + 1 = k₂ + 1
        · have hL : vP2 ⟨i.1, by omega⟩ = .path2 ⟨k₂ - 1, by omega⟩ := by
            have hi : i.1 = k₂ := by omega
            simp only [hi]; exact hvP2_k
          have hR : vP2 ⟨i.1 + 1, by omega⟩ =
              if Even k₂ then .rightB ⟨1, by omega⟩ else .rightA ⟨1, by omega⟩ := by
            simp only [hk]; exact hvP2_k1
          rw [hL, hR]
          by_cases hev : Even k₂
          · simp [hev]; omega
          · simp [hev, Nat.not_even_iff_odd.mp hev]; omega
        · rw [hvP2_mid i.1 (by omega) (by omega), hvP2_mid (i.1 + 1) (by omega) (by omega)]
          exact Or.inl (by dsimp; omega)
    let E1 := (Finset.univ.filter fun i : Fin (k₁ + 1) ↦
        z (vP1 ⟨i.1, by omega⟩) ≠ z (vP1 ⟨i.1 + 1, by omega⟩)).image
      fun i ↦ s(vP1 ⟨i.1, by omega⟩, vP1 ⟨i.1 + 1, by omega⟩)
    let E2 := (Finset.univ.filter fun i : Fin (k₂ + 1) ↦
        z (vP2 ⟨i.1, by omega⟩) ≠ z (vP2 ⟨i.1 + 1, by omega⟩)).image
      fun i ↦ s(vP2 ⟨i.1, by omega⟩, vP2 ⟨i.1 + 1, by omega⟩)
    have hE1_card : E1.card = (Finset.univ.filter fun i : Fin (k₁ + 1) ↦
        z (vP1 ⟨i.1, by omega⟩) ≠ z (vP1 ⟨i.1 + 1, by omega⟩)).card := by
      apply Finset.card_image_of_injective
      intro i j heq
      have hv_inj : Function.Injective vP1 := by
        intro a b hab
        apply Fin.ext
        dsimp only [vP1] at hab
        split_ifs at hab
        all_goals first
          | omega
          | (have h := congrArg Fin.val (IrregVert.path1.inj hab); dsimp at h; omega)
      rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, h2⟩
      · have h := congrArg Fin.val (hv_inj h1); dsimp at h; exact Fin.ext h
      · have ha := congrArg Fin.val (hv_inj h1)
        have hb := congrArg Fin.val (hv_inj h2)
        dsimp at ha hb; omega
    have hE2_card : E2.card = (Finset.univ.filter fun i : Fin (k₂ + 1) ↦
        z (vP2 ⟨i.1, by omega⟩) ≠ z (vP2 ⟨i.1 + 1, by omega⟩)).card := by
      apply Finset.card_image_of_injective
      intro i j heq
      have hv_inj : Function.Injective vP2 := by
        intro a b hab
        apply Fin.ext
        dsimp only [vP2] at hab
        split_ifs at hab
        all_goals first
          | omega
          | (have h := congrArg Fin.val (IrregVert.path2.inj hab); dsimp at h; omega)
      rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, h2⟩
      · have h := congrArg Fin.val (hv_inj h1); dsimp at h; exact Fin.ext h
      · have ha := congrArg Fin.val (hv_inj h1)
        have hb := congrArg Fin.val (hv_inj h2)
        dsimp at ha hb; omega
    have hdisj : Disjoint E1 E2 := Finset.disjoint_left.mpr fun e h1 h2 ↦ by
      obtain ⟨i, _, rfl⟩ := mem_image.mp h1
      obtain ⟨j, _, heq⟩ := mem_image.mp h2
      have hp1 : ∃ t : Fin k₁,
          IrregVert.path1 t ∈ s(vP1 ⟨i.1, by omega⟩, vP1 ⟨i.1 + 1, by omega⟩) := by
        by_cases h0 : i.1 = 0
        · refine ⟨⟨0, by omega⟩, ?_⟩
          have : vP1 ⟨i.1 + 1, by omega⟩ = .path1 ⟨0, by omega⟩ := by simp only [h0]; exact hvP1_1
          rw [this]; exact Sym2.mem_mk_right _ _
        · refine ⟨⟨i.1 - 1, by omega⟩, ?_⟩
          rw [hvP1_mid i.1 (by omega) (by omega)]
          exact Sym2.mem_mk_left _ _
      obtain ⟨t, ht⟩ := hp1
      rw [← heq, Sym2.mem_iff] at ht
      rcases ht with h | h <;> (dsimp only [vP2] at h; split_ifs at h)
    have huncut_eq : uncutEdges G x = E1 ∪ E2 := by
      ext e
      rw [mem_uncutEdges_iff, mem_edgeFinset, mem_union]
      induction e using Sym2.ind with
      | _ u v =>
        rw [SimpleGraph.mem_edgeSet]
        constructor
        · rintro ⟨hadj, hcutf⟩
          have hzne : z u ≠ z v :=
            (huncut_iff u v hadj).mp ((isCutEdge_eq_false_iff x u v).mp hcutf)
          have hmem1 : ∀ i : Fin (k₁ + 1),
              s(u, v) = s(vP1 ⟨i.1, by omega⟩, vP1 ⟨i.1 + 1, by omega⟩) →
              s(u, v) ∈ E1 := fun i hs ↦ by
            refine mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, ?_⟩, hs.symm⟩
            rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hzne
            · exact hzne.symm
          have hmem2 : ∀ j : Fin (k₂ + 1),
              s(u, v) = s(vP2 ⟨j.1, by omega⟩, vP2 ⟨j.1 + 1, by omega⟩) →
              s(u, v) ∈ E2 := fun j hs ↦ by
            refine mem_image.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, ?_⟩, hs.symm⟩
            rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hzne
            · exact hzne.symm
          rw [irregBipartiteGraph_adj, irregAdj_eq] at hadj
          cases u with
          | leftA a =>
            cases v with
            | leftB b => exact (hzne ((hcLA a).trans (hcLB b).symm)).elim
            | path1 b =>
              left; apply hmem1 ⟨0, by omega⟩
              rw [hvP1_0, hvP1_1]
              have ha : a = ⟨0, by omega⟩ := Fin.ext hadj.1
              have hb : b = ⟨0, by omega⟩ := Fin.ext hadj.2
              simp only [ha, hb]
            | path2 b =>
              right; apply hmem2 ⟨0, by omega⟩
              rw [hvP2_0, hvP2_1]
              have ha : a = ⟨1, by omega⟩ := Fin.ext hadj.1
              have hb : b = ⟨0, by omega⟩ := Fin.ext hadj.2
              simp only [ha, hb]
            | _ => exact hadj.elim
          | leftB a =>
            cases v with
            | leftA b => exact (hzne ((hcLB a).trans (hcLA b).symm)).elim
            | _ => exact hadj.elim
          | rightA a =>
            cases v with
            | rightB b => exact (hzne ((hcRA a).trans (hcRB b).symm)).elim
            | path1 b =>
              left; apply hmem1 ⟨k₁, by omega⟩
              rw [hvP1_k, hvP1_k1]
              simp only [Nat.not_even_iff_odd.mpr hadj.1, ↓reduceIte]
              have ha : a = ⟨0, by omega⟩ := Fin.ext hadj.2.2
              have hb : b = ⟨k₁ - 1, by omega⟩ := Fin.ext (by dsimp; omega)
              simp only [ha, hb]; exact Sym2.eq_swap
            | path2 b =>
              right; apply hmem2 ⟨k₂, by omega⟩
              rw [hvP2_k, hvP2_k1]
              simp only [Nat.not_even_iff_odd.mpr hadj.1, ↓reduceIte]
              have ha : a = ⟨1, by omega⟩ := Fin.ext hadj.2.2
              have hb : b = ⟨k₂ - 1, by omega⟩ := Fin.ext (by dsimp; omega)
              simp only [ha, hb]; exact Sym2.eq_swap
            | _ => exact hadj.elim
          | rightB a =>
            cases v with
            | rightA b => exact (hzne ((hcRB a).trans (hcRA b).symm)).elim
            | path1 b =>
              left; apply hmem1 ⟨k₁, by omega⟩
              rw [hvP1_k, hvP1_k1]
              simp only [hadj.1, ↓reduceIte]
              have ha : a = ⟨0, by omega⟩ := Fin.ext hadj.2.2
              have hb : b = ⟨k₁ - 1, by omega⟩ := Fin.ext (by dsimp; omega)
              simp only [ha, hb]; exact Sym2.eq_swap
            | path2 b =>
              right; apply hmem2 ⟨k₂, by omega⟩
              rw [hvP2_k, hvP2_k1]
              simp only [hadj.1, ↓reduceIte]
              have ha : a = ⟨1, by omega⟩ := Fin.ext hadj.2.2
              have hb : b = ⟨k₂ - 1, by omega⟩ := Fin.ext (by dsimp; omega)
              simp only [ha, hb]; exact Sym2.eq_swap
            | _ => exact hadj.elim
          | path1 a =>
            cases v with
            | leftA b =>
              left; apply hmem1 ⟨0, by omega⟩
              rw [hvP1_0, hvP1_1]
              have ha : a = ⟨0, by omega⟩ := Fin.ext hadj.2
              have hb : b = ⟨0, by omega⟩ := Fin.ext hadj.1
              simp only [ha, hb]; exact Sym2.eq_swap
            | rightA b =>
              left; apply hmem1 ⟨k₁, by omega⟩
              rw [hvP1_k, hvP1_k1]
              simp only [Nat.not_even_iff_odd.mpr hadj.1, ↓reduceIte]
              have ha : a = ⟨k₁ - 1, by omega⟩ := Fin.ext (by dsimp; omega)
              have hb : b = ⟨0, by omega⟩ := Fin.ext hadj.2.2
              simp only [ha, hb]
            | rightB b =>
              left; apply hmem1 ⟨k₁, by omega⟩
              rw [hvP1_k, hvP1_k1]
              simp only [hadj.1, ↓reduceIte]
              have ha : a = ⟨k₁ - 1, by omega⟩ := Fin.ext (by dsimp; omega)
              have hb : b = ⟨0, by omega⟩ := Fin.ext hadj.2.2
              simp only [ha, hb]
            | path1 b =>
              left
              rcases hadj with h | h
              · apply hmem1 ⟨a.1 + 1, by omega⟩
                rw [hvP1_mid (a.1 + 1) (by omega) (by omega),
                  hvP1_mid (a.1 + 2) (by omega) (by omega)]
                have ha : (⟨a.1 + 1 - 1, by omega⟩ : Fin k₁) = a := Fin.ext rfl
                have hb : (⟨a.1 + 2 - 1, by omega⟩ : Fin k₁) = b := Fin.ext (by dsimp; omega)
                simp only [ha, hb]
              · apply hmem1 ⟨b.1 + 1, by omega⟩
                rw [hvP1_mid (b.1 + 1) (by omega) (by omega),
                  hvP1_mid (b.1 + 2) (by omega) (by omega)]
                have hb : (⟨b.1 + 1 - 1, by omega⟩ : Fin k₁) = b := Fin.ext rfl
                have ha : (⟨b.1 + 2 - 1, by omega⟩ : Fin k₁) = a := Fin.ext (by dsimp; omega)
                simp only [ha, hb]; exact Sym2.eq_swap
            | _ => exact hadj.elim
          | path2 a =>
            cases v with
            | leftA b =>
              right; apply hmem2 ⟨0, by omega⟩
              rw [hvP2_0, hvP2_1]
              have ha : a = ⟨0, by omega⟩ := Fin.ext hadj.2
              have hb : b = ⟨1, by omega⟩ := Fin.ext hadj.1
              simp only [ha, hb]; exact Sym2.eq_swap
            | rightA b =>
              right; apply hmem2 ⟨k₂, by omega⟩
              rw [hvP2_k, hvP2_k1]
              simp only [Nat.not_even_iff_odd.mpr hadj.1, ↓reduceIte]
              have ha : a = ⟨k₂ - 1, by omega⟩ := Fin.ext (by dsimp; omega)
              have hb : b = ⟨1, by omega⟩ := Fin.ext hadj.2.2
              simp only [ha, hb]
            | rightB b =>
              right; apply hmem2 ⟨k₂, by omega⟩
              rw [hvP2_k, hvP2_k1]
              simp only [hadj.1, ↓reduceIte]
              have ha : a = ⟨k₂ - 1, by omega⟩ := Fin.ext (by dsimp; omega)
              have hb : b = ⟨1, by omega⟩ := Fin.ext hadj.2.2
              simp only [ha, hb]
            | path2 b =>
              right
              rcases hadj with h | h
              · apply hmem2 ⟨a.1 + 1, by omega⟩
                rw [hvP2_mid (a.1 + 1) (by omega) (by omega),
                  hvP2_mid (a.1 + 2) (by omega) (by omega)]
                have ha : (⟨a.1 + 1 - 1, by omega⟩ : Fin k₂) = a := Fin.ext rfl
                have hb : (⟨a.1 + 2 - 1, by omega⟩ : Fin k₂) = b := Fin.ext (by dsimp; omega)
                simp only [ha, hb]
              · apply hmem2 ⟨b.1 + 1, by omega⟩
                rw [hvP2_mid (b.1 + 1) (by omega) (by omega),
                  hvP2_mid (b.1 + 2) (by omega) (by omega)]
                have hb : (⟨b.1 + 1 - 1, by omega⟩ : Fin k₂) = b := Fin.ext rfl
                have ha : (⟨b.1 + 2 - 1, by omega⟩ : Fin k₂) = a := Fin.ext (by dsimp; omega)
                simp only [ha, hb]; exact Sym2.eq_swap
            | _ => exact hadj.elim
        · rintro (h1 | h2)
          · obtain ⟨i, hi, hs⟩ := mem_image.mp h1
            rw [mem_filter] at hi
            have hadj := hvP1_adj i
            rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨hadj, (isCutEdge_eq_false_iff x _ _).mpr ((huncut_iff _ _ hadj).mpr hi.2)⟩
            · exact ⟨hadj.symm, (isCutEdge_eq_false_iff x _ _).mpr
                ((huncut_iff _ _ hadj.symm).mpr hi.2.symm)⟩
          · obtain ⟨j, hj, hs⟩ := mem_image.mp h2
            rw [mem_filter] at hj
            have hadj := hvP2_adj j
            rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨hadj, (isCutEdge_eq_false_iff x _ _).mpr ((huncut_iff _ _ hadj).mpr hj.2)⟩
            · exact ⟨hadj.symm, (isCutEdge_eq_false_iff x _ _).mpr
                ((huncut_iff _ _ hadj.symm).mpr hj.2.symm)⟩
    have hcard_eq : uncutCard G x = E1.card + E2.card := by
      rw [uncutCard_eq, huncut_eq, Finset.card_union_of_disjoint hdisj]
    have hpar1 := path_transitions_parity (fun i : Fin (k₁ + 2) ↦ z (vP1 i))
    have hpar2 := path_transitions_parity (fun i : Fin (k₂ + 2) ↦ z (vP2 i))
    have hz1_0 : z (vP1 0) = cL := hcLA ⟨0, by omega⟩
    have hz2_0 : z (vP2 0) = cL := hcLA ⟨1, by omega⟩
    have hz1_end : z (vP1 ⟨k₁ + 1, by omega⟩) = cR := by
      rw [hvP1_k1]; split_ifs
      · exact hcRB ⟨0, by omega⟩
      · exact hcRA ⟨0, by omega⟩
    have hz2_end : z (vP2 ⟨k₂ + 1, by omega⟩) = cR := by
      rw [hvP2_k1]; split_ifs
      · exact hcRB ⟨1, by omega⟩
      · exact hcRA ⟨1, by omega⟩
    rw [hz1_0, hz1_end] at hpar1
    rw [hz2_0, hz2_end] at hpar2
    rw [hE1_card, hE2_card] at hcard_eq
    by_cases hcc : cL = cR <;> simp only [hcc, ↓reduceIte] at hpar1 hpar2 <;> omega
  obtain ⟨x, hx⟩ := exists_uncutCard_eq_firstExcitedGap hE_pos
  have hne1 : firstExcitedGap (irregBipartiteGraph r l k₁ k₂) ≠ 1 := fun h ↦ hno1 x (hx.trans h)
  omega

/-- Grid configuration in `FixedConfig (.leftA ⟨0, _⟩)` corresponding to grid coordinate
`(a, b) : Fin (k₁ + 1) × Fin (k₂ + 1)`: `K_{l,l}` stays in ground state, `K_{r,r}` is flipped,
path `P₁` flips at edge `a`, and path `P₂` flips at edge `b`. -/
def irregGridConfig {r l k₁ k₂ : ℕ} (hl : 3 ≤ l) (p : Fin (k₁ + 1) × Fin (k₂ + 1)) :
    FixedConfig (IrregVert.leftA ⟨0, by omega⟩ : IrregVert r l k₁ k₂) :=
  fun w ↦
    match w.1 with
    | .leftA _ => false
    | .leftB _ => true
    | .rightA _ => true
    | .rightB _ => false
    | .path1 i => xor (decide (p.1.1 ≤ i.1)) (decide (Even i.1))
    | .path2 j => xor (decide (p.2.1 ≤ j.1)) (decide (Even j.1))

/-- **Section 4.2 large grid component embedding (`(k₁ + 1) × (k₂ + 1)`)**:
1. Every `irregGridConfig hl p` lies in `locSet` (`uncutCard = 2`), at Hamming distance `≥ 2r`
   from the ground state `y_gs`.
2. `p ↦ irregGridConfig hl p` defines an injective graph homomorphism
   `rectGrid (k₁ + 1) (k₂ + 1) →g maxCutLocGraph G (.leftA 0)`.
3. Consequently,
   `(4 k₁ k₂ + 2(k₁ + k₂)) / ((k₁ + 1)(k₂ + 1)) ≤ λ₀(G_loc)`. -/
theorem irregBipartiteGraph_grid_embedding_and_lambdaLoc_ge {r l k₁ k₂ : ℕ}
    (hr : 3 ≤ r) (hl : 3 ≤ l) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) :
    let G := irregBipartiteGraph r l k₁ k₂
    let v₀ : IrregVert r l k₁ k₂ := .leftA ⟨0, by omega⟩
    let E := maxCutFixedEnergy G v₀
    let E_fs := maxCutFirstExcitedEnergy G
    (∀ p : Fin (k₁ + 1) × Fin (k₂ + 1),
      irregGridConfig (r := r) (k₁ := k₁) (k₂ := k₂) hl p ∈ locSet E E_fs ∧
      2 * r ≤ (Finset.univ.filter fun w : {v : IrregVert r l k₁ k₂ // v ≠ v₀} ↦
        irregGridConfig (r := r) (k₁ := k₁) (k₂ := k₂) hl p w ≠ irregColor w.1).card) ∧
    (4 * (k₁ : ℝ) * (k₂ : ℝ) + 2 * ((k₁ : ℝ) + (k₂ : ℝ))) /
        (((k₁ : ℝ) + 1) * ((k₂ : ℝ) + 1)) ≤ lambdaLoc E E_fs := by
  classical
  let G := irregBipartiteGraph r l k₁ k₂
  let v₀ : IrregVert r l k₁ k₂ := .leftA ⟨0, by omega⟩
  let E := maxCutFixedEnergy G v₀
  let E_fs := maxCutFirstExcitedEnergy G
  have hgap : firstExcitedGap G = 2 := firstExcitedGap_irregBipartiteGraph hr hl hk₁ hk₂
  have hgrid_z : ∀ (p : Fin (k₁ + 1) × Fin (k₂ + 1)) (v : IrregVert r l k₁ k₂),
      xor (extendFixed v₀ (irregGridConfig (r := r) (k₁ := k₁) (k₂ := k₂) hl p) v)
          (irregColor v) =
        match v with
        | .leftA _ => false
        | .leftB _ => false
        | .rightA _ => true
        | .rightB _ => true
        | .path1 i => decide (p.1.1 ≤ i.1)
        | .path2 j => decide (p.2.1 ≤ j.1) := by
    intro p v
    by_cases hv : v = v₀
    · subst hv; simp [v₀]
    · rw [extendFixed_of_ne v₀ _ hv]
      cases v with
      | leftA _ => simp [irregGridConfig]
      | leftB _ => simp [irregGridConfig]
      | rightA _ => simp [irregGridConfig]
      | rightB _ => simp [irregGridConfig]
      | path1 i =>
        simp only [irregGridConfig, irregColor_path1]
        cases decide (p.1.1 ≤ i.1) <;> cases decide (Even i.1) <;> rfl
      | path2 j =>
        simp only [irregGridConfig, irregColor_path2]
        cases decide (p.2.1 ≤ j.1) <;> cases decide (Even j.1) <;> rfl
  have hmem_loc : ∀ p : Fin (k₁ + 1) × Fin (k₂ + 1),
      irregGridConfig (r := r) (k₁ := k₁) (k₂ := k₂) hl p ∈ locSet E E_fs := by
    intro p
    rw [mem_maxCutLocSet_iff, hgap, uncutCard_eq]
    let e₁ : Sym2 (IrregVert r l k₁ k₂) :=
      if h0 : p.1.1 = 0 then s(.leftA ⟨0, by omega⟩, .path1 ⟨0, by omega⟩)
      else if hk : p.1.1 = k₁ then
        s(.path1 ⟨k₁ - 1, by omega⟩,
          if Even k₁ then .rightB ⟨0, by omega⟩ else .rightA ⟨0, by omega⟩)
      else s(.path1 ⟨p.1.1 - 1, by omega⟩, .path1 ⟨p.1.1, by omega⟩)
    let e₂ : Sym2 (IrregVert r l k₁ k₂) :=
      if h0 : p.2.1 = 0 then s(.leftA ⟨1, by omega⟩, .path2 ⟨0, by omega⟩)
      else if hk : p.2.1 = k₂ then
        s(.path2 ⟨k₂ - 1, by omega⟩,
          if Even k₂ then .rightB ⟨1, by omega⟩ else .rightA ⟨1, by omega⟩)
      else s(.path2 ⟨p.2.1 - 1, by omega⟩, .path2 ⟨p.2.1, by omega⟩)
    have he_ne : e₁ ≠ e₂ := by
      dsimp only [e₁, e₂]
      split_ifs <;> simp
    let x := extendFixed v₀ (irregGridConfig (r := r) (k₁ := k₁) (k₂ := k₂) hl p)
    have huncut_iff : ∀ u v : IrregVert r l k₁ k₂, G.Adj u v →
        (x u = x v ↔ xor (x u) (irregColor u) ≠ xor (x v) (irregColor v)) := by
      intro u v hadj
      have hc := (uncutCard_eq_zero_iff G irregColor).mp
        (uncutCard_irregColor_eq_zero r l k₁ k₂) u v hadj
      revert hc
      generalize x u = a; generalize x v = b
      generalize irregColor u = c; generalize irregColor v = d
      cases a <;> cases b <;> cases c <;> cases d <;> decide
    have hEq : uncutEdges G x = {e₁, e₂} := by
      ext e
      rw [mem_uncutEdges_iff, mem_edgeFinset, mem_insert, mem_singleton]
      induction e using Sym2.ind with
      | _ u v =>
        rw [SimpleGraph.mem_edgeSet]
        constructor
        · rintro ⟨hadj, hcutf⟩
          have hzne : xor (x u) (irregColor u) ≠ xor (x v) (irregColor v) :=
            (huncut_iff u v hadj).mp ((isCutEdge_eq_false_iff x u v).mp hcutf)
          rw [hgrid_z p u, hgrid_z p v] at hzne
          rw [irregBipartiteGraph_adj, irregAdj_eq] at hadj
          cases u with
          | leftA a =>
            cases v with
            | leftB _ => simp at hzne
            | path1 b =>
              have hp0 : p.1.1 = 0 := by
                by_contra hne
                have hnot : ¬ (p.1.1 ≤ b.1) := by omega
                simp [hnot] at hzne
              left; dsimp only [e₁]; simp only [hp0, ↓reduceDIte]
              have ha : a = ⟨0, by omega⟩ := Fin.ext hadj.1
              have hb : b = ⟨0, by omega⟩ := Fin.ext hadj.2
              rw [ha, hb]
            | path2 b =>
              have hp0 : p.2.1 = 0 := by
                by_contra hne
                have hnot : ¬ (p.2.1 ≤ b.1) := by omega
                simp [hnot] at hzne
              right; dsimp only [e₂]; simp only [hp0, ↓reduceDIte]
              have ha : a = ⟨1, by omega⟩ := Fin.ext hadj.1
              have hb : b = ⟨0, by omega⟩ := Fin.ext hadj.2
              rw [ha, hb]
            | _ => exact hadj.elim
          | leftB _ =>
            cases v with
            | leftA _ => simp at hzne
            | _ => exact hadj.elim
          | rightA a =>
            cases v with
            | rightB _ => simp at hzne
            | path1 b =>
              have hpk : p.1.1 = k₁ := by
                by_contra hne
                have hle : p.1.1 ≤ b.1 := by omega
                simp [hle] at hzne
              have hne : ¬ Even k₁ := Nat.not_even_iff_odd.mpr hadj.1
              left; dsimp only [e₁]
              simp only [hpk, show k₁ ≠ 0 by omega, hne, ↓reduceDIte, ↓reduceIte]
              have ha : a = ⟨0, by omega⟩ := Fin.ext hadj.2.2
              have hb : b = ⟨k₁ - 1, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [ha, hb]; exact Sym2.eq_swap
            | path2 b =>
              have hpk : p.2.1 = k₂ := by
                by_contra hne
                have hle : p.2.1 ≤ b.1 := by omega
                simp [hle] at hzne
              have hne : ¬ Even k₂ := Nat.not_even_iff_odd.mpr hadj.1
              right; dsimp only [e₂]
              simp only [hpk, show k₂ ≠ 0 by omega, hne, ↓reduceDIte, ↓reduceIte]
              have ha : a = ⟨1, by omega⟩ := Fin.ext hadj.2.2
              have hb : b = ⟨k₂ - 1, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [ha, hb]; exact Sym2.eq_swap
            | _ => exact hadj.elim
          | rightB a =>
            cases v with
            | rightA _ => simp at hzne
            | path1 b =>
              have hpk : p.1.1 = k₁ := by
                by_contra hne
                have hle : p.1.1 ≤ b.1 := by omega
                simp [hle] at hzne
              have hev : Even k₁ := hadj.1
              left; dsimp only [e₁]
              simp only [hpk, show k₁ ≠ 0 by omega, hev, ↓reduceDIte, ↓reduceIte]
              have ha : a = ⟨0, by omega⟩ := Fin.ext hadj.2.2
              have hb : b = ⟨k₁ - 1, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [ha, hb]; exact Sym2.eq_swap
            | path2 b =>
              have hpk : p.2.1 = k₂ := by
                by_contra hne
                have hle : p.2.1 ≤ b.1 := by omega
                simp [hle] at hzne
              have hev : Even k₂ := hadj.1
              right; dsimp only [e₂]
              simp only [hpk, show k₂ ≠ 0 by omega, hev, ↓reduceDIte, ↓reduceIte]
              have ha : a = ⟨1, by omega⟩ := Fin.ext hadj.2.2
              have hb : b = ⟨k₂ - 1, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [ha, hb]; exact Sym2.eq_swap
            | _ => exact hadj.elim
          | path1 a =>
            cases v with
            | leftA b =>
              have hp0 : p.1.1 = 0 := by
                by_contra hne
                have hnot : ¬ (p.1.1 ≤ a.1) := by omega
                simp [hnot] at hzne
              left; dsimp only [e₁]; simp only [hp0, ↓reduceDIte]
              have ha : a = ⟨0, by omega⟩ := Fin.ext hadj.2
              have hb : b = ⟨0, by omega⟩ := Fin.ext hadj.1
              rw [ha, hb]; exact Sym2.eq_swap
            | rightA b =>
              have hpk : p.1.1 = k₁ := by
                by_contra hne
                have hle : p.1.1 ≤ a.1 := by omega
                simp [hle] at hzne
              have hne : ¬ Even k₁ := Nat.not_even_iff_odd.mpr hadj.1
              left; dsimp only [e₁]
              simp only [hpk, show k₁ ≠ 0 by omega, hne, ↓reduceDIte, ↓reduceIte]
              have ha : a = ⟨k₁ - 1, by omega⟩ := Fin.ext (by dsimp; omega)
              have hb : b = ⟨0, by omega⟩ := Fin.ext hadj.2.2
              simp only [ha, hb]
            | rightB b =>
              have hpk : p.1.1 = k₁ := by
                by_contra hne
                have hle : p.1.1 ≤ a.1 := by omega
                simp [hle] at hzne
              have hev : Even k₁ := hadj.1
              left; dsimp only [e₁]
              simp only [hpk, show k₁ ≠ 0 by omega, hev, ↓reduceDIte, ↓reduceIte]
              have ha : a = ⟨k₁ - 1, by omega⟩ := Fin.ext (by dsimp; omega)
              have hb : b = ⟨0, by omega⟩ := Fin.ext hadj.2.2
              simp only [ha, hb]
            | path1 b =>
              simp only [ne_eq, decide_eq_decide] at hzne
              left; dsimp only [e₁]
              rcases hadj with h | h
              · have hp_eq : p.1.1 = b.1 := by omega
                have h0 : p.1.1 ≠ 0 := by omega
                have hk : p.1.1 ≠ k₁ := by omega
                simp only [h0, hk, ↓reduceDIte]
                have ha : a = ⟨p.1.1 - 1, by omega⟩ := Fin.ext (by dsimp; omega)
                have hb : b = ⟨p.1.1, by omega⟩ := Fin.ext hp_eq.symm
                simp only [ha, hb]
              · have hp_eq : p.1.1 = a.1 := by omega
                have h0 : p.1.1 ≠ 0 := by omega
                have hk : p.1.1 ≠ k₁ := by omega
                simp only [h0, hk, ↓reduceDIte]
                have hb : b = ⟨p.1.1 - 1, by omega⟩ := Fin.ext (by dsimp; omega)
                have ha : a = ⟨p.1.1, by omega⟩ := Fin.ext hp_eq.symm
                simp only [ha, hb]; exact Sym2.eq_swap
            | _ => exact hadj.elim
          | path2 a =>
            cases v with
            | leftA b =>
              have hp0 : p.2.1 = 0 := by
                by_contra hne
                have hnot : ¬ (p.2.1 ≤ a.1) := by omega
                simp [hnot] at hzne
              right; dsimp only [e₂]; simp only [hp0, ↓reduceDIte]
              have ha : a = ⟨0, by omega⟩ := Fin.ext hadj.2
              have hb : b = ⟨1, by omega⟩ := Fin.ext hadj.1
              simp only [ha, hb]; exact Sym2.eq_swap
            | rightA b =>
              have hpk : p.2.1 = k₂ := by
                by_contra hne
                have hle : p.2.1 ≤ a.1 := by omega
                simp [hle] at hzne
              have hne : ¬ Even k₂ := Nat.not_even_iff_odd.mpr hadj.1
              right; dsimp only [e₂]
              simp only [hpk, show k₂ ≠ 0 by omega, hne, ↓reduceDIte, ↓reduceIte]
              have ha : a = ⟨k₂ - 1, by omega⟩ := Fin.ext (by dsimp; omega)
              have hb : b = ⟨1, by omega⟩ := Fin.ext hadj.2.2
              simp only [ha, hb]
            | rightB b =>
              have hpk : p.2.1 = k₂ := by
                by_contra hne
                have hle : p.2.1 ≤ a.1 := by omega
                simp [hle] at hzne
              have hev : Even k₂ := hadj.1
              right; dsimp only [e₂]
              simp only [hpk, show k₂ ≠ 0 by omega, hev, ↓reduceDIte, ↓reduceIte]
              have ha : a = ⟨k₂ - 1, by omega⟩ := Fin.ext (by dsimp; omega)
              have hb : b = ⟨1, by omega⟩ := Fin.ext hadj.2.2
              simp only [ha, hb]
            | path2 b =>
              simp only [ne_eq, decide_eq_decide] at hzne
              right; dsimp only [e₂]
              rcases hadj with h | h
              · have hp_eq : p.2.1 = b.1 := by omega
                have h0 : p.2.1 ≠ 0 := by omega
                have hk : p.2.1 ≠ k₂ := by omega
                simp only [h0, hk, ↓reduceDIte]
                have ha : a = ⟨p.2.1 - 1, by omega⟩ := Fin.ext (by dsimp; omega)
                have hb : b = ⟨p.2.1, by omega⟩ := Fin.ext hp_eq.symm
                simp only [ha, hb]
              · have hp_eq : p.2.1 = a.1 := by omega
                have h0 : p.2.1 ≠ 0 := by omega
                have hk : p.2.1 ≠ k₂ := by omega
                simp only [h0, hk, ↓reduceDIte]
                have hb : b = ⟨p.2.1 - 1, by omega⟩ := Fin.ext (by dsimp; omega)
                have ha : a = ⟨p.2.1, by omega⟩ := Fin.ext hp_eq.symm
                simp only [ha, hb]; exact Sym2.eq_swap
            | _ => exact hadj.elim
        · have hgoal : ∀ a b : IrregVert r l k₁ k₂,
              s(u, v) = s(a, b) → G.Adj a b →
              xor (x a) (irregColor a) ≠ xor (x b) (irregColor b) →
              G.Adj u v ∧ isCutEdge x s(u, v) = false := by
            intro a b hs hadj hzne
            rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨hadj, (isCutEdge_eq_false_iff x _ _).mpr ((huncut_iff _ _ hadj).mpr hzne)⟩
            · exact ⟨hadj.symm, (isCutEdge_eq_false_iff x _ _).mpr
                ((huncut_iff _ _ hadj.symm).mpr hzne.symm)⟩
          rintro (he | he)
          · dsimp only [e₁] at he
            split_ifs at he with h0 hk hev
            · exact hgoal _ _ he (by rw [irregBipartiteGraph_adj, irregAdj_eq]; exact ⟨rfl, rfl⟩)
                (by rw [hgrid_z, hgrid_z]; simp [h0])
            · exact hgoal _ _ he
                (by rw [irregBipartiteGraph_adj, irregAdj_eq]; exact ⟨hev, by dsimp; omega, rfl⟩)
                (by rw [hgrid_z, hgrid_z]; dsimp only; simp only [hk, ne_eq, decide_eq_true_eq]
                    omega)
            · exact hgoal _ _ he
                (by rw [irregBipartiteGraph_adj, irregAdj_eq]
                    exact ⟨Nat.not_even_iff_odd.mp hev, by dsimp; omega, rfl⟩)
                (by rw [hgrid_z, hgrid_z]; dsimp only; simp only [hk, ne_eq, decide_eq_true_eq]
                    omega)
            · exact hgoal _ _ he
                (by rw [irregBipartiteGraph_adj, irregAdj_eq]; exact Or.inl (by dsimp; omega))
                (by rw [hgrid_z, hgrid_z]; dsimp only; simp only [ne_eq, decide_eq_decide]; omega)
          · dsimp only [e₂] at he
            split_ifs at he with h0 hk hev
            · exact hgoal _ _ he (by rw [irregBipartiteGraph_adj, irregAdj_eq]; exact ⟨rfl, rfl⟩)
                (by rw [hgrid_z, hgrid_z]; simp [h0])
            · exact hgoal _ _ he
                (by rw [irregBipartiteGraph_adj, irregAdj_eq]; exact ⟨hev, by dsimp; omega, rfl⟩)
                (by rw [hgrid_z, hgrid_z]; dsimp only; simp only [hk, ne_eq, decide_eq_true_eq]
                    omega)
            · exact hgoal _ _ he
                (by rw [irregBipartiteGraph_adj, irregAdj_eq]
                    exact ⟨Nat.not_even_iff_odd.mp hev, by dsimp; omega, rfl⟩)
                (by rw [hgrid_z, hgrid_z]; dsimp only; simp only [hk, ne_eq, decide_eq_true_eq]
                    omega)
            · exact hgoal _ _ he
                (by rw [irregBipartiteGraph_adj, irregAdj_eq]; exact Or.inl (by dsimp; omega))
                (by rw [hgrid_z, hgrid_z]; dsimp only; simp only [ne_eq, decide_eq_decide]; omega)
    rw [hEq, Finset.card_pair he_ne]
  have hdist : ∀ p : Fin (k₁ + 1) × Fin (k₂ + 1),
      2 * r ≤ (Finset.univ.filter fun w : {v : IrregVert r l k₁ k₂ // v ≠ v₀} ↦
        irregGridConfig (r := r) (k₁ := k₁) (k₂ := k₂) hl p w ≠ irregColor w.1).card := by
    intro p
    let f : Fin r ⊕ Fin r → {v : IrregVert r l k₁ k₂ // v ≠ v₀} := fun s ↦
      match s with
      | Sum.inl i => ⟨.rightA i, by simp [v₀]⟩
      | Sum.inr i => ⟨.rightB i, by simp [v₀]⟩
    have hf_inj : Function.Injective f := by
      rintro (i | i) (j | j) h
      · exact congrArg Sum.inl (IrregVert.rightA.inj (congrArg Subtype.val h))
      · exact absurd (congrArg Subtype.val h) (by simp)
      · exact absurd (congrArg Subtype.val h) (by simp)
      · exact congrArg Sum.inr (IrregVert.rightB.inj (congrArg Subtype.val h))
    have hcard_dom : (Finset.univ : Finset (Fin r ⊕ Fin r)).card = 2 * r := by
      simp [Fintype.card_sum, Fintype.card_fin, two_mul]
    rw [← hcard_dom]
    refine Finset.card_le_card_of_injOn f (fun s _ ↦ ?_) (fun _ _ _ _ h ↦ hf_inj h)
    rw [Finset.mem_coe, mem_filter]
    refine ⟨mem_univ _, ?_⟩
    cases s <;> simp [f, irregGridConfig]
  let φ : rectGrid (k₁ + 1) (k₂ + 1) →g maxCutLocGraph G v₀ :=
    { toFun := fun p ↦ ⟨irregGridConfig (r := r) (k₁ := k₁) (k₂ := k₂) hl p, hmem_loc p⟩
      map_rel' := fun {p q} hpq ↦ by
        rw [maxCutLocGraph_adj, indexedHypercubeGraph_adj_iff_exists_update_not]
        rw [rectGrid_adj] at hpq
        rcases hpq with ⟨h1, h2 | h2⟩ | ⟨h2, h1 | h1⟩
        · let w : {v : IrregVert r l k₁ k₂ // v ≠ v₀} := ⟨.path2 ⟨p.2.1, by omega⟩, by simp [v₀]⟩
          refine ⟨w, funext fun u ↦ ?_⟩
          by_cases hu : u = w
          · subst hu
            rw [Function.update_self]
            dsimp only [irregGridConfig, w]
            have hlt : ¬ (q.2.1 ≤ p.2.1) := by omega
            simp only [le_refl, decide_true, hlt, decide_false]
            cases decide (Even p.2.1) <;> rfl
          · rw [Function.update_of_ne hu]
            cases hv : u.1 with
            | path1 i => simp [irregGridConfig, hv, h1]
            | path2 j =>
              have hj : j.1 ≠ p.2.1 := fun heq ↦
                hu (Subtype.ext (by rw [hv]; congr 1; exact Fin.ext heq))
              have hiff : (q.2.1 ≤ j.1) ↔ (p.2.1 ≤ j.1) := by omega
              simp [irregGridConfig, hv, hiff]
            | _ => simp [irregGridConfig, hv]
        · let w : {v : IrregVert r l k₁ k₂ // v ≠ v₀} := ⟨.path2 ⟨q.2.1, by omega⟩, by simp [v₀]⟩
          refine ⟨w, funext fun u ↦ ?_⟩
          by_cases hu : u = w
          · subst hu
            rw [Function.update_self]
            dsimp only [irregGridConfig, w]
            have hlt : ¬ (p.2.1 ≤ q.2.1) := by omega
            simp only [le_refl, decide_true, hlt, decide_false]
            cases decide (Even q.2.1) <;> rfl
          · rw [Function.update_of_ne hu]
            cases hv : u.1 with
            | path1 i => simp [irregGridConfig, hv, h1]
            | path2 j =>
              have hj : j.1 ≠ q.2.1 := fun heq ↦
                hu (Subtype.ext (by rw [hv]; congr 1; exact Fin.ext heq))
              have hiff : (q.2.1 ≤ j.1) ↔ (p.2.1 ≤ j.1) := by omega
              simp [irregGridConfig, hv, hiff]
            | _ => simp [irregGridConfig, hv]
        · let w : {v : IrregVert r l k₁ k₂ // v ≠ v₀} := ⟨.path1 ⟨p.1.1, by omega⟩, by simp [v₀]⟩
          refine ⟨w, funext fun u ↦ ?_⟩
          by_cases hu : u = w
          · subst hu
            rw [Function.update_self]
            dsimp only [irregGridConfig, w]
            have hlt : ¬ (q.1.1 ≤ p.1.1) := by omega
            simp only [le_refl, decide_true, hlt, decide_false]
            cases decide (Even p.1.1) <;> rfl
          · rw [Function.update_of_ne hu]
            cases hv : u.1 with
            | path2 j => simp [irregGridConfig, hv, h2]
            | path1 i =>
              have hi : i.1 ≠ p.1.1 := fun heq ↦
                hu (Subtype.ext (by rw [hv]; congr 1; exact Fin.ext heq))
              have hiff : (q.1.1 ≤ i.1) ↔ (p.1.1 ≤ i.1) := by omega
              simp [irregGridConfig, hv, hiff]
            | _ => simp [irregGridConfig, hv]
        · let w : {v : IrregVert r l k₁ k₂ // v ≠ v₀} := ⟨.path1 ⟨q.1.1, by omega⟩, by simp [v₀]⟩
          refine ⟨w, funext fun u ↦ ?_⟩
          by_cases hu : u = w
          · subst hu
            rw [Function.update_self]
            dsimp only [irregGridConfig, w]
            have hlt : ¬ (p.1.1 ≤ q.1.1) := by omega
            simp only [le_refl, decide_true, hlt, decide_false]
            cases decide (Even q.1.1) <;> rfl
          · rw [Function.update_of_ne hu]
            cases hv : u.1 with
            | path2 j => simp [irregGridConfig, hv, h2]
            | path1 i =>
              have hi : i.1 ≠ q.1.1 := fun heq ↦
                hu (Subtype.ext (by rw [hv]; congr 1; exact Fin.ext heq))
              have hiff : (q.1.1 ≤ i.1) ↔ (p.1.1 ≤ i.1) := by omega
              simp [irregGridConfig, hv, hiff]
            | _ => simp [irregGridConfig, hv] }
  have hφ_inj : Function.Injective φ := by
    intro p q heq
    have hfun : irregGridConfig (r := r) (k₁ := k₁) (k₂ := k₂) hl p =
        irregGridConfig (r := r) (k₁ := k₁) (k₂ := k₂) hl q := congrArg Subtype.val heq
    have hp1 : p.1 = q.1 := by
      apply Fin.ext
      by_contra hne
      wlog hlt : p.1.1 < q.1.1 generalizing p q
      · exact this heq.symm hfun.symm (Ne.symm hne) (by omega)
      have hc := congrFun hfun ⟨.path1 ⟨p.1.1, by omega⟩, by simp⟩
      dsimp only [irregGridConfig] at hc
      have hnot : ¬ (q.1.1 ≤ p.1.1) := by omega
      simp only [le_refl, decide_true, hnot, decide_false] at hc
      cases decide (Even p.1.1) <;> simp at hc
    have hp2 : p.2 = q.2 := by
      apply Fin.ext
      by_contra hne
      wlog hlt : p.2.1 < q.2.1 generalizing p q
      · exact this heq.symm hfun.symm hp1.symm (Ne.symm hne) (by omega)
      have hc := congrFun hfun ⟨.path2 ⟨p.2.1, by omega⟩, by simp⟩
      dsimp only [irregGridConfig] at hc
      have hnot : ¬ (q.2.1 ≤ p.2.1) := by omega
      simp only [le_refl, decide_true, hnot, decide_false] at hc
      cases decide (Even p.2.1) <;> simp at hc
    exact Prod.ext hp1 hp2
  refine ⟨fun p ↦ ⟨hmem_loc p, hdist p⟩, ?_⟩
  rw [lambdaLoc_eq_adjSpectralRadius]
  exact (avgDegree_rectGrid_and_spectralRadius_le k₁ k₂).2.trans
    (φ.adjSpectralRadius_le_of_injective hφ_inj)

/-- **Section 4.2 exact algebraic equivalence (L399–L408)**: for `r, l ≥ 3` and `k ≥ 1`,
`4 * (1 - 1 / (k + 1)) > 4 * 2 / ((2k + r² + l² + 2) / (k + r + l))`
holds if and only if `k > 2(r + l) / (r(r - 2) + l(l - 2))`. -/
theorem irreg_grid_avgDegree_gt_n_alphaT_iff {r l k : ℕ} (hr : 3 ≤ r) (hl : 3 ≤ l) :
    4 * (1 - 1 / ((k : ℝ) + 1)) >
      4 * 2 / ((2 * (k : ℝ) + (r : ℝ) ^ 2 + (l : ℝ) ^ 2 + 2) / ((k : ℝ) + (r : ℝ) + (l : ℝ))) ↔
    (k : ℝ) > 2 * ((r : ℝ) + (l : ℝ)) / ((r : ℝ) * ((r : ℝ) - 2) + (l : ℝ) * ((l : ℝ) - 2)) := by
  have hrR : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hlR : (3 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hdenG_pos : (0 : ℝ) < 2 * (k : ℝ) + (r : ℝ) ^ 2 + (l : ℝ) ^ 2 + 2 := by positivity
  have hsum_pos : (0 : ℝ) < (k : ℝ) + (r : ℝ) + (l : ℝ) := by positivity
  have hquad_pos : (0 : ℝ) < (r : ℝ) * ((r : ℝ) - 2) + (l : ℝ) * ((l : ℝ) - 2) := by nlinarith
  have hlhs_eq : 4 * (1 - 1 / ((k : ℝ) + 1)) = 4 * (k : ℝ) / ((k : ℝ) + 1) := by
    field_simp [hk1_pos.ne']; ring
  have hrhs_eq :
      4 * 2 / ((2 * (k : ℝ) + (r : ℝ) ^ 2 + (l : ℝ) ^ 2 + 2) / ((k : ℝ) + (r : ℝ) + (l : ℝ))) =
      8 * ((k : ℝ) + (r : ℝ) + (l : ℝ)) / (2 * (k : ℝ) + (r : ℝ) ^ 2 + (l : ℝ) ^ 2 + 2) := by
    field_simp [hdenG_pos.ne', hsum_pos.ne']; ring
  rw [hlhs_eq, hrhs_eq, gt_iff_lt, gt_iff_lt, div_lt_div_iff₀ hdenG_pos hk1_pos,
    div_lt_iff₀ hquad_pos]
  constructor <;> intro h <;> nlinarith

/-- **Section 4.2 Main Anti-Crossing Existence Theorem**:
For any `r, l ≥ 3` and `k ≥ 1` satisfying `k > 2(r + l) / (r(r - 2) + l(l - 2))`, the connected
bipartite graph `G = irregBipartiteGraph r l k k` (with pinned vertex `v₀ = leftA 0` and unique
ground state `y_gs`) satisfies:
1. `IsUniqueGroundAndFirstExcited` on `FixedConfig v₀`.
2. `λ₀(G_loc) > n · α_T` (and `λ₀(G_loc) > (n - 1) · α_T`).
3. Full Theorem 3.1 AC crossing chain `0 < s_dl < s_dg < s_lg < 1`. -/
theorem theorem_irregular_bipartite_ac {r l k : ℕ} (hr : 3 ≤ r) (hl : 3 ≤ l) (hk : 1 ≤ k)
    (hcond : (k : ℝ) >
      2 * ((r : ℝ) + (l : ℝ)) / ((r : ℝ) * ((r : ℝ) - 2) + (l : ℝ) * ((l : ℝ) - 2))) :
    let G := irregBipartiteGraph r l k k
    let v₀ : IrregVert r l k k := .leftA ⟨0, by omega⟩
    let E := maxCutFixedEnergy G v₀
    let E_fs := maxCutFirstExcitedEnergy G
    let y_gs : FixedConfig v₀ := fun w ↦ irregColor w.1
    G.Connected ∧
    G.IsBipartite ∧
    IsUniqueGroundAndFirstExcited E y_gs E_fs ∧
    (Fintype.card (IrregVert r l k k) : ℝ) * alphaT E y_gs E_fs < lambdaLoc E E_fs ∧
    ((Fintype.card (IrregVert r l k k) - 1 : ℕ) : ℝ) * alphaT E y_gs E_fs < lambdaLoc E E_fs ∧
    0 < sDL E E_fs ∧
    sDL E E_fs < sDG E y_gs ∧
    sDG E y_gs < sLG E y_gs E_fs ∧
    sLG E y_gs E_fs < 1 := by
  let G := irregBipartiteGraph r l k k
  let v₀ : IrregVert r l k k := .leftA ⟨0, by omega⟩
  let E := maxCutFixedEnergy G v₀
  let E_fs := maxCutFirstExcitedEnergy G
  let y_gs : FixedConfig v₀ := fun w ↦ irregColor w.1
  have hconn := connected_irregBipartiteGraph (k₂ := k) hr hl hk
  have hbip := isBipartite_irregBipartiteGraph r l k k
  have ⟨hE_card, _⟩ := card_edgeFinset_and_minDegree_irregBipartiteGraph hr hl hk hk
  have hE_pos : 0 < G.edgeFinset.card := by rw [hE_card]; positivity
  have hgap : firstExcitedGap G = 2 := firstExcitedGap_irregBipartiteGraph hr hl hk hk
  have hy_gs_ext : extendFixed v₀ y_gs = irregColor := by
    funext v
    by_cases hv : v = v₀
    · subst hv; simp [v₀]
    · simp [extendFixed_of_ne v₀ _ hv, y_gs]
  have hgs : uncutCard G (extendFixed v₀ y_gs) = 0 := by
    rw [hy_gs_ext]; exact uncutCard_irregColor_eq_zero r l k k
  have hgrid := irregBipartiteGraph_grid_embedding_and_lambdaLoc_ge hr hl hk hk
  have hspec : IsUniqueGroundAndFirstExcited E y_gs E_fs := by
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [E, E_fs]
      rw [maxCutFixedEnergy_eq, maxCutEnergy_eq_uncut, hgs, maxCutFirstExcitedEnergy_eq, hgap]
      norm_num
    · intro y hy
      dsimp only [E, E_fs]
      rw [maxCutFixedEnergy_eq, maxCutEnergy_eq_uncut, maxCutFirstExcitedEnergy_eq]
      have hpos : 0 < uncutCard G (extendFixed v₀ y) := by
        by_contra h0
        have hz : uncutCard G (extendFixed v₀ y) = 0 := by omega
        have heq := existsUnique_fixed_groundState hconn hbip v₀
        exact hy (heq.unique hz hgs)
      have hle := firstExcitedGap_le_of_pos hpos
      have hleR : (firstExcitedGap G : ℝ) ≤ (uncutCard G (extendFixed v₀ y) : ℝ) := by
        exact_mod_cast hle
      linarith
    · let p0 : Fin (k + 1) × Fin (k + 1) := (⟨0, by omega⟩, ⟨0, by omega⟩)
      let p1 : Fin (k + 1) × Fin (k + 1) := (⟨1, by omega⟩, ⟨0, by omega⟩)
      refine ⟨irregGridConfig hl p0, irregGridConfig hl p1, ?_,
        (mem_locSet_iff E E_fs _).mp (hgrid.1 p0).1,
        (mem_locSet_iff E E_fs _).mp (hgrid.1 p1).1⟩
      intro heq
      have hc := congrFun heq ⟨.path1 ⟨0, by omega⟩, by simp⟩
      simp [irregGridConfig, p0, p1] at hc
  have ⟨_, _, hnaT⟩ := general_bipartite_n_mul_alphaT hconn hbip hE_pos v₀ hgs
  have hcardV : Fintype.card (IrregVert r l k k) = 2 * (k + r + l) := by
    rw [card_irregVert]; omega
  have hnaT_eq : (Fintype.card (IrregVert r l k k) : ℝ) * alphaT E y_gs E_fs =
      4 * 2 / ((2 * (k : ℝ) + (r : ℝ) ^ 2 + (l : ℝ) ^ 2 + 2) / ((k : ℝ) + (r : ℝ) + (l : ℝ))) := by
    rw [hnaT, hgap, hE_card, hcardV]
    push_cast
    have hsum_ne : (k : ℝ) + (r : ℝ) + (l : ℝ) ≠ 0 := by positivity
    have hden_ne : 2 * (k : ℝ) + (r : ℝ) ^ 2 + (l : ℝ) ^ 2 + 2 ≠ 0 := by positivity
    field_simp [hsum_ne, hden_ne]
    ring
  have hgrid_eq : (4 * (k : ℝ) * (k : ℝ) + 2 * ((k : ℝ) + (k : ℝ))) /
      (((k : ℝ) + 1) * ((k : ℝ) + 1)) = 4 * (1 - 1 / ((k : ℝ) + 1)) := by
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hk1]
    ring
  have hgt_n : (Fintype.card (IrregVert r l k k) : ℝ) * alphaT E y_gs E_fs < lambdaLoc E E_fs := by
    have hstrict := (irreg_grid_avgDegree_gt_n_alphaT_iff hr hl).mpr hcond
    have hle_lam : 4 * (1 - 1 / ((k : ℝ) + 1)) ≤ lambdaLoc E E_fs := by
      rw [← hgrid_eq]; exact hgrid.2
    rw [hnaT_eq]
    linarith
  have halpha_pos : 0 < alphaT E y_gs E_fs := by
    have hn_pos : (0 : ℝ) < (Fintype.card (IrregVert r l k k) : ℝ) := by
      rw [hcardV]; positivity
    have hrhs_pos : (0 : ℝ) <
        4 * 2 / ((2 * (k : ℝ) + (r : ℝ) ^ 2 + (l : ℝ) ^ 2 + 2) /
          ((k : ℝ) + (r : ℝ) + (l : ℝ))) := by
      positivity
    nlinarith [hnaT_eq]
  have hgt_n1 : ((Fintype.card (IrregVert r l k k) - 1 : ℕ) : ℝ) * alphaT E y_gs E_fs <
      lambdaLoc E E_fs := by
    have hsub : ((Fintype.card (IrregVert r l k k) - 1 : ℕ) : ℝ) <
        (Fintype.card (IrregVert r l k k) : ℝ) := by
      rw [Nat.cast_sub (by rw [hcardV]; omega), Nat.cast_one]; linarith
    nlinarith
  have hcard_sub : Fintype.card {v : IrregVert r l k k // v ≠ v₀} =
      Fintype.card (IrregVert r l k k) - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  have hgt_sub : (Fintype.card {v : IrregVert r l k k // v ≠ v₀} : ℝ) * alphaT E y_gs E_fs <
      lambdaLoc E E_fs := by
    rw [hcard_sub]; exact hgt_n1
  have hmain := (theorem_main_crossing hspec).1.2.2.2 hgt_sub
  exact ⟨hconn, hbip, hspec, hgt_n, hgt_n1, hmain.2.1, hmain.2.2.1, hmain.2.2.2.1,
    hmain.2.2.2.2.1⟩

/-- **Section 4.2 concrete boundary & minimal AC instances (L408)**:
1. Boundary `(r, l, k) = (3, 3, 2)` (`16` nodes): exact equality `4(1 - 1/3) = 8/3 = n · α_T`.
2. Minimal AC instance `(r, l, k) = (3, 3, 3)` (`18` nodes): `3 > 2(3 + 3)/(3 + 3) = 2`, hence
   strict AC `0 < s_dl < s_dg < s_lg < 1`.
3. Minimal AC instance `(r, l, k) = (4, 3, 2)` (`18` nodes): `2 > 2(4 + 3)/(8 + 3) = 14/11`, hence
   strict AC `0 < s_dl < s_dg < s_lg < 1`. -/
theorem irreg_boundary_16_and_minimal_18 :
    Fintype.card (IrregVert 3 3 2 2) = 16 ∧
    4 * (1 - 1 / ((2 : ℝ) + 1)) =
      4 * 2 / ((2 * (2 : ℝ) + (3 : ℝ) ^ 2 + (3 : ℝ) ^ 2 + 2) / ((2 : ℝ) + (3 : ℝ) + (3 : ℝ))) ∧
    Fintype.card (IrregVert 3 3 3 3) = 18 ∧
    Fintype.card (IrregVert 4 3 2 2) = 18 ∧
    ((3 : ℝ) > 2 * ((3 : ℝ) + (3 : ℝ)) / ((3 : ℝ) * ((3 : ℝ) - 2) + (3 : ℝ) * ((3 : ℝ) - 2))) ∧
    ((2 : ℝ) > 2 * ((4 : ℝ) + (3 : ℝ)) / ((4 : ℝ) * ((4 : ℝ) - 2) + (3 : ℝ) * ((3 : ℝ) - 2))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [card_irregVert]
  · norm_num
  · rw [card_irregVert]
  · rw [card_irregVert]
  · norm_num
  · norm_num

end IrregularBipartiteACProofs

end Papers.arxiv_2304_12872
