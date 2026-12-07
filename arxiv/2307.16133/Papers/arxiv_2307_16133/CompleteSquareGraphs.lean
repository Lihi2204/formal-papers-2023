module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qingwen Wang, Ying Jiang, Shiguang Feng,
   Lvzhou Li, "Universal approach to deterministic spatial search via alternating quantum
   walks", arXiv:2307.16133v4, https://arxiv.org/abs/2307.16133. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_16133.ProductGraphs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Complete-Square Graphs `K_n □ Q_2` (Applications, `main.tex:378`)

Formalizes the complete-square graph analysis of Wang, Jiang, Feng, and Li (`arXiv:2307.16133v4`,
`main.tex:378`):

* Connectedness, vertex-transitivity, and exact integer Laplacian spectrum (`≤ 6` distinct
  eigenvalues `{0, 2, 4, n, n + 2, n + 4}`) of `K_n □ Q_2`.
* Proof (`completeSquareGraph_hits_half_split`) that for **every** `n ≥ 1`, the Definition 1
  spectral partition tree of `K_n □ Q_2` hits a non-final `1/2` split, plus
  `completeSquareGraph_even_no_nonhalf_reflection` for all even `n ≥ 2`.
* Concrete Eq. (7) fixed-time counterexample on `Q_2 = C_4`
  (`squareGraph_eq16_fixed_time_counterexample`).
* Direct deterministic `p = 7` solution on `Q_2` (`squareGraph_deterministic_search`) and direct
  deterministic `O(√(4n))` search on `K_n □ Q_2` for every odd `n ≥ 1`
  (`completeSquareGraph_odd_deterministic_search`).
-/

public section

open scoped BigOperators ComplexConjugate Matrix InnerProductSpace
open Cslib.Quantum SimpleGraph

namespace Papers.arxiv_2307_16133


section CompleteSquareGraphs

/-- The square graph `Q_2 = K_2 □ K_2 ≅ C_4` (`main.tex:378`). -/
abbrev squareGraph : SimpleGraph (Fin 2 × Fin 2) := rookGraph 2 2

/-- The complete-square graph `K_n □ Q_2` (`main.tex:378`). -/
abbrev completeSquareGraph (n : ℕ) : SimpleGraph (Fin n × (Fin 2 × Fin 2)) :=
  (⊤ : SimpleGraph (Fin n)) □ squareGraph

/-- Decidable adjacency instance for `squareGraph`. -/
local instance instDecidableRelSquareGraph : DecidableRel squareGraph.Adj :=
  fun p q ↦ by
    simp only [squareGraph, rookGraph, SimpleGraph.boxProd_adj, SimpleGraph.top_adj]
    infer_instance

/-- Decidable adjacency instance for `completeSquareGraph n`. -/
local instance instDecidableRelCompleteSquareGraph (n : ℕ) :
    DecidableRel (completeSquareGraph n).Adj :=
  fun p q ↦ by
    simp only [completeSquareGraph, SimpleGraph.boxProd_adj, SimpleGraph.top_adj]
    infer_instance

theorem connected_squareGraph : squareGraph.Connected :=
  connected_rookGraph (by omega) (by omega)

theorem isVertexTransitive_squareGraph : squareGraph.IsVertexTransitive :=
  isVertexTransitive_rookGraph 2 2

theorem connected_completeSquareGraph {n : ℕ} (hn : 0 < n) : (completeSquareGraph n).Connected :=
  connected_boxProd (connected_completeGraph hn) connected_squareGraph

theorem isVertexTransitive_completeSquareGraph (n : ℕ) :
    (completeSquareGraph n).IsVertexTransitive :=
  isVertexTransitive_boxProd (isVertexTransitive_completeGraph n) isVertexTransitive_squareGraph

/-- Exact Laplacian spectrum of `Q_2 = K_2 □ K_2`: `{0 (1), 2 (2), 4 (1)}`. -/
theorem lapMatrix_squareGraph_eigenvalues :
    ∃ lam : Fin 2 × Fin 2 → ℤ,
      (∀ p, (squareGraph.isHermitian_lapMatrix ℝ).eigenvalues p = (lam p : ℝ)) ∧
      (∀ p, lam p = 0 ∨ lam p = 2 ∨ lam p = 4) ∧
      ∀ (P : ℤ → Prop) [DecidablePred P],
        (Finset.univ.filter fun p : Fin 2 × Fin 2 ↦ P (lam p)).card =
          (if P 0 then 1 else 0) + (if P 2 then 2 else 0) + (if P 4 then 1 else 0) := by
  obtain ⟨lam, hlam, hmem, _, hP⟩ := lapMatrix_rookGraph_eigenvalues (m := 2) (n := 2)
    (by omega) (by omega)
  simp only [Nat.cast_ofNat] at hmem hP
  refine ⟨lam, hlam, fun p ↦ ?_, fun P _ ↦ ?_⟩
  · rcases hmem p with h | h | h | h <;> [exact Or.inl h; exact Or.inr (Or.inl h);
      exact Or.inr (Or.inl h); exact Or.inr (Or.inr (by omega))]
  · rw [hP P]
    by_cases h0 : P 0 <;> by_cases h2 : P 2 <;> by_cases h4 : P 4 <;> simp [h0, h2, h4]

/-- **Complete-square graph Laplacian spectrum (`main.tex:378`)**: `K_n □ Q_2` (`n ≥ 1`) has at
most `6` distinct integer Laplacian eigenvalues `{0, 2, 4, n, n + 2, n + 4}`. -/
theorem lapMatrix_completeSquareGraph_eigenvalues {n : ℕ} (hn : 0 < n) :
    ∃ lam : Fin n × (Fin 2 × Fin 2) → ℤ,
      (∀ p, ((completeSquareGraph n).isHermitian_lapMatrix ℝ).eigenvalues p = (lam p : ℝ)) ∧
      (∀ p, lam p = 0 ∨ lam p = 2 ∨ lam p = 4 ∨
            lam p = (n : ℤ) ∨ lam p = (n : ℤ) + 2 ∨ lam p = (n : ℤ) + 4) ∧
      (Finset.univ.image lam).card ≤ 6 ∧
      ∀ (P : ℤ → Prop) [DecidablePred P],
        (Finset.univ.filter fun p : Fin n × (Fin 2 × Fin 2) ↦ P (lam p)).card =
          (if P 0 then 1 else 0) + (if P 2 then 2 else 0) + (if P 4 then 1 else 0) +
          (if P (n : ℤ) then n - 1 else 0) + (if P ((n : ℤ) + 2) then 2 * (n - 1) else 0) +
          (if P ((n : ℤ) + 4) then n - 1 else 0) := by
  obtain ⟨lamG, hlamG, hmemG, hcG0, hcGn⟩ := lapMatrix_completeGraph_eigenvalues hn
  obtain ⟨lamQ, hlamQ, hmemQ, hPQ⟩ := lapMatrix_squareGraph_eigenvalues
  obtain ⟨lam, hlam, hcount⟩ := lapMatrix_boxProd_eigenvalues
    (G := (⊤ : SimpleGraph (Fin n))) (H := squareGraph) hlamG hlamQ
  have hP_formula : ∀ (P : ℤ → Prop) [DecidablePred P],
      (Finset.univ.filter fun p : Fin n × (Fin 2 × Fin 2) ↦ P (lam p)).card =
        (if P 0 then 1 else 0) + (if P 2 then 2 else 0) + (if P 4 then 1 else 0) +
        (if P (n : ℤ) then n - 1 else 0) + (if P ((n : ℤ) + 2) then 2 * (n - 1) else 0) +
        (if P ((n : ℤ) + 4) then n - 1 else 0) := by
    intro P _
    rw [filter_card_eq_of_count_eq hcount P, Finset.card_filter, Fintype.sum_prod_type]
    let A0 := Finset.univ.filter fun a : Fin n ↦ lamG a = 0
    let An := Finset.univ.filter fun a : Fin n ↦ lamG a = (n : ℤ)
    have hA_disj : Disjoint A0 An := Finset.disjoint_filter.mpr fun a _ h0 hn' ↦ by
      have : (n : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hn.ne'
      exact this (hn'.symm.trans h0)
    have hA_univ : A0 ∪ An = Finset.univ := by
      ext a; simp only [A0, An, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]; exact hmemG a
    rw [← hA_univ, Finset.sum_union hA_disj]
    have h1 : ∑ a ∈ A0, ∑ b : Fin 2 × Fin 2, (if P (lamG a + lamQ b) then 1 else 0) =
        (if P 0 then 1 else 0) + (if P 2 then 2 else 0) + (if P 4 then 1 else 0) := by
      have hc : ∀ a ∈ A0, ∑ b : Fin 2 × Fin 2, (if P (lamG a + lamQ b) then 1 else 0) =
          (if P 0 then 1 else 0) + (if P 2 then 2 else 0) + (if P 4 then 1 else 0) := by
        intro a ha
        have ha0 : lamG a = 0 := (Finset.mem_filter.mp ha).2
        simp_rw [ha0, zero_add]
        rw [← Finset.card_filter, hPQ P]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, hcG0, one_smul]
    have h2 : ∑ a ∈ An, ∑ b : Fin 2 × Fin 2, (if P (lamG a + lamQ b) then 1 else 0) =
        (if P (n : ℤ) then n - 1 else 0) + (if P ((n : ℤ) + 2) then 2 * (n - 1) else 0) +
        (if P ((n : ℤ) + 4) then n - 1 else 0) := by
      have hc : ∀ a ∈ An, ∑ b : Fin 2 × Fin 2, (if P (lamG a + lamQ b) then 1 else 0) =
          (if P (n : ℤ) then 1 else 0) + (if P ((n : ℤ) + 2) then 2 else 0) +
          (if P ((n : ℤ) + 4) then 1 else 0) := by
        intro a ha
        have han : lamG a = (n : ℤ) := (Finset.mem_filter.mp ha).2
        simp_rw [han]
        have h := hPQ (fun z ↦ P ((n : ℤ) + z))
        rw [Finset.card_filter, add_zero] at h
        exact h
      rw [Finset.sum_congr rfl hc, Finset.sum_const, hcGn, smul_eq_mul]
      by_cases p0 : P (n : ℤ) <;> by_cases p2 : P ((n : ℤ) + 2) <;>
        by_cases p4 : P ((n : ℤ) + 4) <;> simp [p0, p2, p4] <;> ring
    rw [h1, h2]
    ring
  have hmem : ∀ p, lam p = 0 ∨ lam p = 2 ∨ lam p = 4 ∨
      lam p = (n : ℤ) ∨ lam p = (n : ℤ) + 2 ∨ lam p = (n : ℤ) + 4 := by
    intro p
    have h0 := hP_formula (fun z ↦ ¬ (z = 0 ∨ z = 2 ∨ z = 4 ∨
      z = (n : ℤ) ∨ z = (n : ℤ) + 2 ∨ z = (n : ℤ) + 4))
    simp only [true_or, or_true, not_true_eq_false, ↓reduceIte, add_zero] at h0
    by_contra hnot
    have hpos : 0 < (Finset.univ.filter fun q ↦ ¬ (lam q = 0 ∨ lam q = 2 ∨ lam q = 4 ∨
        lam q = (n : ℤ) ∨ lam q = (n : ℤ) + 2 ∨ lam q = (n : ℤ) + 4)).card :=
      Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hnot⟩⟩
    rw [h0] at hpos; exact lt_irrefl 0 hpos
  have hcard_le : (Finset.univ.image lam).card ≤ 6 := by
    have hsub : Finset.univ.image lam ⊆
        ({0, 2, 4, (n : ℤ), (n : ℤ) + 2, (n : ℤ) + 4} : Finset ℤ) := by
      intro z hz
      obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hz
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact hmem p
    have h6 : ({0, 2, 4, (n : ℤ), (n : ℤ) + 2, (n : ℤ) + 4} : Finset ℤ).card ≤ 6 :=
      le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ
        (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ
          (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ
            (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ
              (le_trans (Finset.card_insert_le _ _) (by simp)))))))))
    exact le_trans (Finset.card_le_card hsub) h6
  exact ⟨lam, hlam, hmem, hcard_le, hP_formula⟩

/-- **Structural obstruction on complete-square graphs (`main.tex:378`)**:
For **every** `n ≥ 1`, the paper's Definition 1 spectral partition tree on `K_n □ Q_2` hits a
**non-final** `1/2` split (`k + 1 < d_L` and `2 * |Λ_{k+1}| = |Λ_k|`), so the literal Theorem 1
recursion (which invokes Lemma 1 at every level with `t_k = π / gcd(Λ_k)`) fails for all `n ≥ 1`. -/
theorem completeSquareGraph_hits_half_split {n : ℕ} (hn : 0 < n) :
    ∃ lam : Fin n × (Fin 2 × Fin 2) → ℤ,
      (∀ p, ((completeSquareGraph n).isHermitian_lapMatrix ℝ).eigenvalues p = (lam p : ℝ)) ∧
      ∃ k : ℕ, k + 1 < spectralDepth lam ∧
        2 * (lambdaIdx lam (k + 1)).card = (lambdaIdx lam k).card := by
  obtain ⟨lam, hlam, hmem, _, hP⟩ := lapMatrix_completeSquareGraph_eigenvalues hn
  refine ⟨lam, hlam, ?_⟩
  have hcard0 : (lambdaIdx lam 0).card = 4 * n := by
    rw [lambdaIdx_zero, Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin]
    ring
  have hex_z : ∀ z : ℤ, (0 < (Finset.univ.filter fun p ↦ lam p = z).card) →
      ∃ p, lam p = z := fun z h ↦ by
    obtain ⟨p, hp⟩ := Finset.card_pos.mp h; exact ⟨p, (Finset.mem_filter.mp hp).2⟩
  have hex2 : ∃ p, lam p = 2 := hex_z 2 (by rw [hP (· = 2)]; simp only [↓reduceIte]; omega)
  have hex4 : ∃ p, lam p = 4 := hex_z 4 (by rw [hP (· = 4)]; simp only [↓reduceIte]; omega)
  by_cases hn1 : n = 1
  · -- `n = 1`: eigenvalues `{0(1), 2(2), 4(1)}`, `g0 = 2`, `Λ_1 = {0(1), 4(1)}`, `d_L = 2`.
    subst hn1
    have hg0 : setGcd ((lambdaIdx lam 0).image lam) = 2 := by
      have himg : (lambdaIdx lam 0).image lam = {0, 2, 4} := by
        ext z; simp only [lambdaIdx_zero, Finset.mem_image, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨p, rfl⟩
          have h0 := hP (fun w ↦ ¬ (w = 0 ∨ w = 2 ∨ w = 4))
          simp only [Nat.sub_self, mul_zero, ite_self, add_zero, true_or, or_true,
            not_true_eq_false, ↓reduceIte] at h0
          by_contra hnot
          have hpos : 0 < (Finset.univ.filter fun q ↦ ¬ (lam q = 0 ∨ lam q = 2 ∨ lam q = 4)).card :=
            Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hnot⟩⟩
          omega
        · rintro (rfl | rfl | rfl)
          · exact hex_z 0 (by rw [hP (· = 0)]; simp only [↓reduceIte]; omega)
          · exact hex2
          · exact hex4
      rw [himg, setGcd_eq]; decide
    have hL1 : ∀ p, p ∈ lambdaIdx lam 1 ↔ lam p = 0 ∨ lam p = 4 := by
      intro p
      have h024 : lam p = 0 ∨ lam p = 2 ∨ lam p = 4 := by
        have h0 := hP (fun w ↦ ¬ (w = 0 ∨ w = 2 ∨ w = 4))
        simp only [Nat.sub_self, mul_zero, ite_self, add_zero, true_or, or_true,
          not_true_eq_false, ↓reduceIte] at h0
        by_contra hnot
        have hpos : 0 < (Finset.univ.filter fun q ↦ ¬ (lam q = 0 ∨ lam q = 2 ∨ lam q = 4)).card :=
          Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hnot⟩⟩
        omega
      rw [lambdaIdx_succ, hg0, lambdaIdx_zero, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and]
      rcases h024 with h | h | h <;> simp [h]
    have hc1 : (lambdaIdx lam 1).card = 2 := by
      have heq : lambdaIdx lam 1 = Finset.univ.filter fun p ↦ lam p = 0 ∨ lam p = 4 := by
        ext p; simp [hL1 p]
      rw [heq, hP (fun z ↦ z = 0 ∨ z = 4)]; norm_num
    have hd_gt1' : 1 < spectralDepth lam := by
      by_contra hle
      obtain ⟨p4, hp4⟩ := hex4
      have hmem1 : p4 ∈ lambdaIdx lam 1 := (hL1 p4).mpr (Or.inr hp4)
      have hmemd : p4 ∈ lambdaIdx lam (spectralDepth lam) := by
        interval_cases h : spectralDepth lam
        · rw [lambdaIdx_zero]; exact Finset.mem_univ p4
        · exact hmem1
      have h0 := lambdaIdx_spectralDepth_all_zero lam p4 hmemd
      omega
    exact ⟨0, hd_gt1', by change 2 * (lambdaIdx lam 1).card = (lambdaIdx lam 0).card; omega⟩
  · by_cases hpar : n % 2 = 1
    · -- Odd `n ≥ 3`: `g0 = 1`, `Λ_1 = {0, 2, 4}` (`|Λ_1| = 4`), `g1 = 2`, `Λ_2 = {0, 4}`,
      -- so `k = 1` hits `2 * |Λ_2| = |Λ_1|` with `2 < d_L` (`d_L = 3`).
      have hex_n : ∃ p, lam p = (n : ℤ) :=
        hex_z (n : ℤ) (by rw [hP (· = (n : ℤ))]; simp only [↓reduceIte]; omega)
      have hg0 : setGcd ((lambdaIdx lam 0).image lam) = 1 := by
        have h2d : setGcd ((lambdaIdx lam 0).image lam) ∣ 2 := by
          obtain ⟨p2, hp2⟩ := hex2
          have hm2 : (2 : ℤ) ∈ (lambdaIdx lam 0).image lam :=
            Finset.mem_image.mpr ⟨p2, by rw [lambdaIdx_zero]; exact Finset.mem_univ p2, hp2⟩
          exact Int.natCast_dvd_natCast.mp (setGcd_dvd hm2)
        have hnd : setGcd ((lambdaIdx lam 0).image lam) ∣ n := by
          obtain ⟨pn, hpn⟩ := hex_n
          have hmn : (n : ℤ) ∈ (lambdaIdx lam 0).image lam :=
            Finset.mem_image.mpr ⟨pn, by rw [lambdaIdx_zero]; exact Finset.mem_univ pn, hpn⟩
          exact Int.natCast_dvd_natCast.mp (setGcd_dvd hmn)
        have hg_le : setGcd ((lambdaIdx lam 0).image lam) ≤ 2 := Nat.le_of_dvd (by omega) h2d
        have hg_pos : 0 < setGcd ((lambdaIdx lam 0).image lam) :=
          Nat.pos_of_ne_zero fun h0 ↦ by
            rw [h0] at h2d; exact absurd (zero_dvd_iff.mp h2d) (by omega)
        have hg_ne2 : setGcd ((lambdaIdx lam 0).image lam) ≠ 2 := fun h2 ↦ by
          rw [h2] at hnd; obtain ⟨c, hc⟩ := hnd; omega
        omega
      have hL1 : ∀ p, p ∈ lambdaIdx lam 1 ↔ lam p = 0 ∨ lam p = 2 ∨ lam p = 4 := by
        intro p
        rw [lambdaIdx_succ, hg0, lambdaIdx_zero, Finset.mem_filter]
        simp only [Finset.mem_univ, true_and, mul_one, Nat.cast_ofNat]
        rcases hmem p with h | h | h | h | h | h
        · simp [h]
        · simp [h]
        · simp [h]
        · have hnd : ¬ (2 : ℤ) ∣ (n : ℤ) := fun ⟨c, hc⟩ ↦ by omega
          simp [h, hnd, show n ≠ 0 by omega, show (n : ℤ) ≠ 2 by omega,
            show (n : ℤ) ≠ 4 by omega]
        · have hnd : ¬ (2 : ℤ) ∣ ((n : ℤ) + 2) := fun ⟨c, hc⟩ ↦ by omega
          simp [h, hnd, show (n : ℤ) + 2 ≠ 0 by omega, show (n : ℤ) + 2 ≠ 2 by omega,
            show (n : ℤ) + 2 ≠ 4 by omega]
        · have hnd : ¬ (2 : ℤ) ∣ ((n : ℤ) + 4) := fun ⟨c, hc⟩ ↦ by omega
          simp [h, hnd, show (n : ℤ) + 4 ≠ 0 by omega, show (n : ℤ) + 4 ≠ 2 by omega,
            show (n : ℤ) + 4 ≠ 4 by omega]
      have himg1 : (lambdaIdx lam 1).image lam = {0, 2, 4} := by
        ext z; simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨p, hp, rfl⟩; exact (hL1 p).mp hp
        · rintro (rfl | rfl | rfl)
          · obtain ⟨p, hp⟩ := hex_z 0 (by rw [hP (· = 0)]; simp only [↓reduceIte]; omega)
            exact ⟨p, (hL1 p).mpr (Or.inl hp), hp⟩
          · obtain ⟨p, hp⟩ := hex2; exact ⟨p, (hL1 p).mpr (Or.inr (Or.inl hp)), hp⟩
          · obtain ⟨p, hp⟩ := hex4; exact ⟨p, (hL1 p).mpr (Or.inr (Or.inr hp)), hp⟩
      have hg1 : setGcd ((lambdaIdx lam 1).image lam) = 2 := by
        rw [himg1, setGcd_eq]; decide
      have hL2 : ∀ p, p ∈ lambdaIdx lam 2 ↔ lam p = 0 ∨ lam p = 4 := by
        intro p
        rw [lambdaIdx_succ, hg1, Finset.mem_filter, hL1 p]
        rcases hmem p with h | h | h | h | h | h
        · simp [h]
        · simp [h]
        · simp [h]
        · simp [h, show n ≠ 0 by omega, show (n : ℤ) ≠ 2 by omega, show (n : ℤ) ≠ 4 by omega]
        · simp [h, show (n : ℤ) + 2 ≠ 0 by omega, show (n : ℤ) + 2 ≠ 2 by omega,
            show (n : ℤ) + 2 ≠ 4 by omega]
        · simp [h, show (n : ℤ) + 4 ≠ 0 by omega, show (n : ℤ) + 4 ≠ 2 by omega,
            show (n : ℤ) + 4 ≠ 4 by omega]
      have hc1 : (lambdaIdx lam 1).card = 4 := by
        have heq : lambdaIdx lam 1 =
            Finset.univ.filter fun p ↦ lam p = 0 ∨ lam p = 2 ∨ lam p = 4 := by
          ext p; simp [hL1 p]
        rw [heq, hP (fun z ↦ z = 0 ∨ z = 2 ∨ z = 4)]
        have h1 : ¬ ((n : ℤ) = 0 ∨ (n : ℤ) = 2 ∨ (n : ℤ) = 4) := by omega
        have h2 : ¬ ((n : ℤ) + 2 = 0 ∨ (n : ℤ) + 2 = 2 ∨ (n : ℤ) + 2 = 4) := by omega
        have h3 : ¬ ((n : ℤ) + 4 = 0 ∨ (n : ℤ) + 4 = 2 ∨ (n : ℤ) + 4 = 4) := by omega
        simp only [true_or, or_true, h1, h2, h3, ↓reduceIte, add_zero]
      have hc2 : (lambdaIdx lam 2).card = 2 := by
        have heq : lambdaIdx lam 2 = Finset.univ.filter fun p ↦ lam p = 0 ∨ lam p = 4 := by
          ext p; simp [hL2 p]
        rw [heq, hP (fun z ↦ z = 0 ∨ z = 4)]
        have h1 : ¬ ((n : ℤ) = 0 ∨ (n : ℤ) = 4) := by omega
        have h2 : ¬ ((n : ℤ) + 2 = 0 ∨ (n : ℤ) + 2 = 4) := by omega
        have h3 : ¬ ((n : ℤ) + 4 = 0 ∨ (n : ℤ) + 4 = 4) := by omega
        have h204 : ¬ ((2 : ℤ) = 0 ∨ (2 : ℤ) = 4) := by decide
        simp only [true_or, or_true, h1, h2, h3, h204, ↓reduceIte, add_zero]
      have hd_gt2 : 2 < spectralDepth lam := by
        by_contra hle
        obtain ⟨p4, hp4⟩ := hex4
        have hmemd : p4 ∈ lambdaIdx lam (spectralDepth lam) := by
          interval_cases h : spectralDepth lam
          · rw [lambdaIdx_zero]; exact Finset.mem_univ p4
          · exact (hL1 p4).mpr (Or.inr (Or.inr hp4))
          · exact (hL2 p4).mpr (Or.inr hp4)
        have h0 := lambdaIdx_spectralDepth_all_zero lam p4 hmemd
        omega
      exact ⟨1, hd_gt2, by change 2 * (lambdaIdx lam 2).card = (lambdaIdx lam 1).card; omega⟩
    · -- Even `n ≥ 2`: `g0 = 2`, `Λ_1 = {p | 4 ∣ lam p}`, and `|Λ_1| = 2n = |Λ_0| / 2`,
      -- while `4 ∈ Λ_1` so `1 < d_L`.
      have heven : n % 2 = 0 := by omega
      have hg0 : setGcd ((lambdaIdx lam 0).image lam) = 2 := by
        have h2d_all : ∀ z ∈ (lambdaIdx lam 0).image lam, (2 : ℤ) ∣ z := by
          intro z hz
          obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hz
          rcases hmem p with h | h | h | h | h | h
          · rw [h]; exact dvd_zero _
          · rw [h]
          · rw [h]; exact ⟨2, by norm_num⟩
          · rw [h]; exact ⟨(n / 2 : ℕ), by omega⟩
          · rw [h]; exact ⟨(n / 2 + 1 : ℕ), by omega⟩
          · rw [h]; exact ⟨(n / 2 + 2 : ℕ), by omega⟩
        have h2_le : 2 ∣ setGcd ((lambdaIdx lam 0).image lam) := by
          obtain ⟨p2, hp2⟩ := hex2
          have hne2 : (((lambdaIdx lam 0).image lam).filter (· ≠ 0)).Nonempty :=
            ⟨2, Finset.mem_filter.mpr
              ⟨Finset.mem_image.mpr ⟨p2, by rw [lambdaIdx_zero]; exact Finset.mem_univ p2, hp2⟩,
                by decide⟩⟩
          rw [setGcd_eq]; simp only [hne2, ↓reduceIte]
          exact Finset.dvd_gcd fun z hz ↦ Int.natCast_dvd.mp (h2d_all z (Finset.mem_filter.mp hz).1)
        have h2_ge : setGcd ((lambdaIdx lam 0).image lam) ∣ 2 := by
          obtain ⟨p2, hp2⟩ := hex2
          exact Int.natCast_dvd_natCast.mp (setGcd_dvd
            (Finset.mem_image.mpr ⟨p2, by rw [lambdaIdx_zero]; exact Finset.mem_univ p2, hp2⟩))
        exact Nat.dvd_antisymm h2_ge h2_le
      have hL1 : ∀ p, p ∈ lambdaIdx lam 1 ↔ (4 : ℤ) ∣ lam p := by
        intro p
        rw [lambdaIdx_succ, hg0, lambdaIdx_zero, Finset.mem_filter]
        simp only [Finset.mem_univ, true_and]
        norm_num
      have hc1 : (lambdaIdx lam 1).card = 2 * n := by
        have heq : lambdaIdx lam 1 = Finset.univ.filter fun p ↦ (4 : ℤ) ∣ lam p := by
          ext p; simp [hL1 p]
        rw [heq, hP (fun z ↦ (4 : ℤ) ∣ z)]
        have h0 : (4 : ℤ) ∣ 0 := dvd_zero _
        have h2 : ¬ (4 : ℤ) ∣ 2 := by decide
        have h4 : (4 : ℤ) ∣ 4 := dvd_refl _
        by_cases h4n : n % 4 = 0
        · have hd1 : (4 : ℤ) ∣ (n : ℤ) := ⟨(n / 4 : ℕ), by omega⟩
          have hd2 : ¬ (4 : ℤ) ∣ ((n : ℤ) + 2) := fun ⟨c, hc⟩ ↦ by omega
          have hd3 : (4 : ℤ) ∣ ((n : ℤ) + 4) := ⟨(n / 4 + 1 : ℕ), by omega⟩
          simp only [h0, h2, h4, hd1, hd2, hd3, ↓reduceIte]; omega
        · have h4n2 : n % 4 = 2 := by omega
          have hd1 : ¬ (4 : ℤ) ∣ (n : ℤ) := fun ⟨c, hc⟩ ↦ by omega
          have hd2 : (4 : ℤ) ∣ ((n : ℤ) + 2) := ⟨((n + 2) / 4 : ℕ), by omega⟩
          have hd3 : ¬ (4 : ℤ) ∣ ((n : ℤ) + 4) := fun ⟨c, hc⟩ ↦ by omega
          simp only [h0, h2, h4, hd1, hd2, hd3, ↓reduceIte]; omega
      have hd_gt1 : 1 < spectralDepth lam := by
        by_contra hle
        obtain ⟨p4, hp4⟩ := hex4
        have hmemd : p4 ∈ lambdaIdx lam (spectralDepth lam) := by
          interval_cases h : spectralDepth lam
          · rw [lambdaIdx_zero]; exact Finset.mem_univ p4
          · exact (hL1 p4).mpr (by rw [hp4])
        have h0 := lambdaIdx_spectralDepth_all_zero lam p4 hmemd
        omega
      exact ⟨0, hd_gt1, by change 2 * (lambdaIdx lam 1).card = (lambdaIdx lam 0).card; omega⟩

/-- **Stronger structural obstruction for even `n`**: on `K_n □ Q_2` with even `n ≥ 2`, there is
**no** walk time `t : ℝ` for which `walkOp L t` is a nontrivial 2-eigenvalue reflection avoiding a
`1/2` split: every `t` yields either the trivial identity (`e^{-i λ t} = 1` for all `λ`), at least
`3` distinct eigenvalues (`{1, e^{-2it}, e^{-4it}}`), or a `±1` reflection whose `+1` eigenspace
has exact dimension `2n = N / 2`. -/
theorem completeSquareGraph_even_no_nonhalf_reflection {n : ℕ} (hn : 2 ≤ n) (heven : n % 2 = 0)
    (t : ℝ) :
    let z : ℂ := Complex.exp (-Complex.I * (t : ℂ) * 2)
    (z = 1 ∧ ∀ μ ∈ ({0, 2, 4, (n : ℤ), (n : ℤ) + 2, (n : ℤ) + 4} : Finset ℤ),
        Complex.exp (-Complex.I * (t : ℂ) * (μ : ℂ)) = 1) ∨
    (z = -1 ∧ ∀ (lam : Fin n × (Fin 2 × Fin 2) → ℤ),
        (∀ p, ((completeSquareGraph n).isHermitian_lapMatrix ℝ).eigenvalues p = (lam p : ℝ)) →
        2 * (Finset.univ.filter fun p ↦
          Complex.exp (-Complex.I * (t : ℂ) * (lam p : ℂ)) = 1).card = 4 * n) ∨
    (1 ≠ z ∧ z ≠ z ^ 2 ∧ 1 ≠ z ^ 2) := by
  intro z
  have hexp_mul : ∀ k : ℕ, Complex.exp (-Complex.I * (t : ℂ) * ((2 * k : ℕ) : ℂ)) = z ^ k := by
    intro k
    rw [show -Complex.I * (t : ℂ) * ((2 * k : ℕ) : ℂ) = (k : ℂ) * (-Complex.I * (t : ℂ) * 2) by
      push_cast; ring, Complex.exp_nat_mul]
  by_cases hz1 : z = 1
  · left
    refine ⟨hz1, fun μ hμ ↦ ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hμ
    rcases hμ with rfl | rfl | rfl | rfl | rfl | rfl
    · simp
    · simpa [z] using hz1
    · have := hexp_mul 2; rw [hz1, one_pow] at this; simpa using this
    · have hk : 2 * (n / 2) = n := by omega
      have := hexp_mul (n / 2); rw [hk, hz1, one_pow] at this; simpa using this
    · have hk : 2 * (n / 2 + 1) = n + 2 := by omega
      have := hexp_mul (n / 2 + 1); rw [hk, hz1, one_pow] at this
      simpa [Nat.cast_add] using this
    · have hk : 2 * (n / 2 + 2) = n + 4 := by omega
      have := hexp_mul (n / 2 + 2); rw [hk, hz1, one_pow] at this
      simpa [Nat.cast_add] using this
  · by_cases hzm1 : z = -1
    · right; left
      refine ⟨hzm1, fun lam hlam ↦ ?_⟩
      obtain ⟨lam', hlam', _, _, hP'⟩ :=
        lapMatrix_completeSquareGraph_eigenvalues (n := n) (by omega)
      have hlam_eq : ∀ p, lam p = lam' p := fun p ↦
        Int.cast_injective ((hlam p).symm.trans (hlam' p))
      simp_rw [hlam_eq]
      rw [hP' (fun μ ↦ Complex.exp (-Complex.I * (t : ℂ) * (μ : ℂ)) = 1)]
      have h0 : Complex.exp (-Complex.I * (t : ℂ) * (0 : ℤ)) = 1 := by simp
      have h2 : Complex.exp (-Complex.I * (t : ℂ) * (2 : ℤ)) ≠ 1 := by
        change z ≠ 1; exact hz1
      have h4 : Complex.exp (-Complex.I * (t : ℂ) * (4 : ℤ)) = 1 := by
        have := hexp_mul 2; rw [hzm1] at this; norm_num at this; simpa using this
      have hn_pow : Complex.exp (-Complex.I * (t : ℂ) * ((n : ℤ) : ℂ)) = (-1 : ℂ) ^ (n / 2) := by
        have hk : 2 * (n / 2) = n := by omega
        have := hexp_mul (n / 2); rw [hk, hzm1] at this; simpa using this
      have hn2_pow : Complex.exp (-Complex.I * (t : ℂ) * (((n : ℤ) + 2 : ℤ) : ℂ)) =
          (-1 : ℂ) ^ (n / 2 + 1) := by
        have hk : 2 * (n / 2 + 1) = n + 2 := by omega
        have := hexp_mul (n / 2 + 1); rw [hk, hzm1] at this; simpa [Nat.cast_add] using this
      have hn4_pow : Complex.exp (-Complex.I * (t : ℂ) * (((n : ℤ) + 4 : ℤ) : ℂ)) =
          (-1 : ℂ) ^ (n / 2 + 2) := by
        have hk : 2 * (n / 2 + 2) = n + 4 := by omega
        have := hexp_mul (n / 2 + 2); rw [hk, hzm1] at this; simpa [Nat.cast_add] using this
      by_cases h4n : (n / 2) % 2 = 0
      · have he : Even (n / 2) := Nat.even_iff.mpr h4n
        have he2 : Even (n / 2 + 2) := by exact he.add (by decide)
        have ho1 : Odd (n / 2 + 1) := he.add_odd (by decide)
        simp only [h0, h2, h4, hn_pow, hn2_pow, hn4_pow, he.neg_one_pow, he2.neg_one_pow,
          ho1.neg_one_pow, ↓reduceIte]
        have hne : (-1 : ℂ) ≠ 1 := by norm_num
        simp only [hne, ↓reduceIte]
        omega
      · have ho : Odd (n / 2) := Nat.odd_iff.mpr (by omega)
        have ho2 : Odd (n / 2 + 2) := ho.add_even (by decide)
        have he1 : Even (n / 2 + 1) := ho.add_odd (by decide)
        simp only [h0, h2, h4, hn_pow, hn2_pow, hn4_pow, ho.neg_one_pow, ho2.neg_one_pow,
          he1.neg_one_pow, ↓reduceIte]
        have hne : (-1 : ℂ) ≠ 1 := by norm_num
        simp only [hne, ↓reduceIte]
        omega
    · right; right
      have hz_ne0 : z ≠ 0 := Complex.exp_ne_zero _
      refine ⟨Ne.symm hz1, fun h ↦ hz1 ?_, fun h ↦ ?_⟩
      · have hmul : z * 1 = z * z := by rw [mul_one, ← sq]; exact h
        exact (mul_left_cancel₀ hz_ne0 hmul).symm
      · have hfac : (z - 1) * (z + 1) = 0 := by linear_combination -h
        rcases mul_eq_zero.mp hfac with h1 | h2
        · exact hz1 (sub_eq_zero.mp h1)
        · exact hzm1 (eq_neg_of_add_eq_zero_left h2)

/-- **Fixed-time Eq. (7) counterexample on `Q_2 = C_4` (`main.tex:287-290, 378`)**:
On `Q_2` (`|Λ_0| = 4`, `|Λ_1| = 2`, `gcd(Λ_0) = 2`), the paper's literal Eq. (7) schedule with
`t = π / gcd(Λ_0) = π / 2` cannot prepare `|w_1⟩` from `|m⟩` for any `(p, γ, θ)`. -/
theorem squareGraph_eq16_fixed_time_counterexample :
    ∃ lam : Fin 2 × Fin 2 → ℤ,
      (∀ i, (squareGraph.isHermitian_lapMatrix ℝ).eigenvalues i = (lam i : ℝ)) ∧
      let hL := squareGraph.isHermitian_lapMatrix ℝ
      let η : Fin 2 × Fin 2 → EuclideanSpace ℂ (Fin 2 × Fin 2) :=
        fun i ↦ realToComplexVec (hL.eigenvectorBasis i)
      ∀ (m : Fin 2 × Fin 2) (p : ℕ) (γ : ℝ) (θ : Fin p → ℝ),
        let α : Fin 2 × Fin 2 → ℝ := fun i ↦ (hL.eigenvectorBasis i).ofLp m
        let t : ℝ := Real.pi / (setGcd ((lambdaIdx lam 0).image lam) : ℝ)
        wVec lam η α 1 ≠
          Complex.exp (-Complex.I * (γ : ℂ)) •
            Matrix.toEuclideanLin
              (altWalkProd (squareGraph.lapMatrix ℂ) m θ (fun _ ↦ t)) (ket m) := by
  obtain ⟨lam, hlam, hmem, hP⟩ := lapMatrix_squareGraph_eigenvalues
  refine ⟨lam, hlam, fun m p γ θ heq ↦ ?_⟩
  let hL := squareGraph.isHermitian_lapMatrix ℝ
  let η : Fin 2 × Fin 2 → EuclideanSpace ℂ (Fin 2 × Fin 2) :=
    fun i ↦ realToComplexVec (hL.eigenvectorBasis i)
  let α : Fin 2 × Fin 2 → ℝ := fun i ↦ (hL.eigenvectorBasis i).ofLp m
  let t : ℝ := Real.pi / (setGcd ((lambdaIdx lam 0).image lam) : ℝ)
  have hg0 : setGcd ((lambdaIdx lam 0).image lam) = 2 := by
    have himg : (lambdaIdx lam 0).image lam = {0, 2, 4} := by
      ext z; simp only [lambdaIdx_zero, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨i, rfl⟩; exact hmem i
      · rintro (rfl | rfl | rfl)
        · obtain ⟨i, hi⟩ := Finset.card_pos.mp
            (by rw [hP (· = 0)]; norm_num : 0 < (Finset.univ.filter fun i ↦ lam i = 0).card)
          exact ⟨i, (Finset.mem_filter.mp hi).2⟩
        · obtain ⟨i, hi⟩ := Finset.card_pos.mp
            (by rw [hP (· = 2)]; norm_num : 0 < (Finset.univ.filter fun i ↦ lam i = 2).card)
          exact ⟨i, (Finset.mem_filter.mp hi).2⟩
        · obtain ⟨i, hi⟩ := Finset.card_pos.mp
            (by rw [hP (· = 4)]; norm_num : 0 < (Finset.univ.filter fun i ↦ lam i = 4).card)
          exact ⟨i, (Finset.mem_filter.mp hi).2⟩
    rw [himg, setGcd_eq]; decide
  have hL1 : ∀ i, i ∈ lambdaIdx lam 1 ↔ lam i = 0 ∨ lam i = 4 := by
    intro i
    rw [lambdaIdx_succ, hg0, lambdaIdx_zero, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    rcases hmem i with h | h | h <;> simp [h]
  have hc1 : (lambdaIdx lam 1).card = 2 := by
    have heq1 : lambdaIdx lam 1 = Finset.univ.filter fun i ↦ lam i = 0 ∨ lam i = 4 := by
      ext i; simp [hL1 i]
    rw [heq1, hP (fun z ↦ z = 0 ∨ z = 4)]; norm_num
  have hc0 : (lambdaIdx lam 0).card = 4 := by
    rw [lambdaIdx_zero, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  obtain ⟨hnorm, horth, heig_real, _, _⟩ := lemma2_ii_real_eigenbasis squareGraph
  have heig : ∀ i, Matrix.toEuclideanLin (squareGraph.lapMatrix ℂ) (η i) = (lam i : ℂ) • η i :=
    fun i ↦ by simpa [hlam i] using heig_real i
  have hsum1 : subsetWeight α Finset.univ = 1 := by
    have h := vertexTransitive_subsetWeight_lambdaIdx isVertexTransitive_squareGraph hlam m 0
    rw [lambdaIdx_zero, Finset.card_univ] at h
    simpa using h
  have hw0_eq : wVec lam η α 0 = ket m := by
    rw [wVec_zero]; exact (ket_eq_sum_real_eigenbasis squareGraph m).symm
  have hw1_norm : ‖wVec lam η α 1‖ = 1 := by
    rw [wVec_eq_subsetState lam η hsum1 1]
    refine norm_subsetState hnorm horth ?_
    rw [vertexTransitive_subsetWeight_lambdaIdx isVertexTransitive_squareGraph hlam m 1, hc1]
    norm_num
  have hw1_pos : 0 < subsetWeight α (lambdaIdx lam 1) := by
    rw [vertexTransitive_subsetWeight_lambdaIdx isVertexTransitive_squareGraph hlam m 1, hc1]
    norm_num
  have hwbar1_pos : 0 < subsetWeight α (lambdaBarIdx lam 1) := by
    rw [vertexTransitive_subsetWeight_lambdaBarIdx isVertexTransitive_squareGraph hlam m 1]
    have hcb : (lambdaBarIdx lam 1).card = 2 := by
      have hu := lambdaIdx_union_lambdaBarIdx lam 0
      have hd := disjoint_lambdaIdx_lambdaBarIdx lam 0
      have hs := congrArg Finset.card hu
      rw [Finset.card_union_of_disjoint hd] at hs
      simp only [zero_add] at hs
      omega
    rw [hcb]; norm_num
  have hR_w1 : Matrix.toEuclideanLin (walkOp (squareGraph.lapMatrix ℂ) t) (wVec lam η α 1) =
      wVec lam η α 1 := (toEuclideanLin_walkOp_wVec_succ heig α 0).1
  have hR_w0 : Matrix.toEuclideanLin (walkOp (squareGraph.lapMatrix ℂ) t) (ket m) =
      (2 * ⟪wVec lam η α 1, ket m⟫_ℂ) • wVec lam η α 1 - ket m := by
    rw [← hw0_eq]
    exact toEuclideanLin_walkOp_wVec_reflect hnorm horth heig hsum1 0 hw1_pos hwbar1_pos
  -- On `span{|m⟩, |w_1⟩}`, `walkOp L t = - phaseOp |w_1⟩ π`, so `altWalkProd` stays in `span` and
  -- matches `(-1)^p * groverPhaseProd |m⟩ |w_1⟩` up to phase, contradicting Lemma 1 at `1/√2`.
  have hinner : ‖⟪wVec lam η α 1, ket m⟫_ℂ‖ = (Real.sqrt 2)⁻¹ := by
    rw [← hw0_eq, ← inner_conj_symm, RCLike.norm_conj,
      vertexTransitive_inner_wVec_succ connected_squareGraph isVertexTransitive_squareGraph
        hlam m 0,
      hc1, hc0, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    have hdiv : ((2 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) = 2⁻¹ := by norm_num
    rw [hdiv, Real.sqrt_inv]
  -- On `span{|m⟩, |w_1⟩}`, `W(t) = - phaseOp w_1 π`, so by induction `altWalkProd` matches
  -- `(-1)^q • finProd (fun k ↦ S_m(θ_k) * phaseOp w_1 π)`.
  have hact_neg : ∀ (a b : ℂ),
      Matrix.toEuclideanLin (walkOp (squareGraph.lapMatrix ℂ) t)
        (a • ket m + b • wVec lam η α 1) =
      -(Matrix.toEuclideanLin (phaseOp (wVec lam η α 1) Real.pi)
        (a • ket m + b • wVec lam η α 1)) := by
    intro a b
    rw [map_add, map_smul, map_smul, hR_w0, hR_w1, phaseOp_pi, map_sub, map_smul,
      LinearMap.sub_apply, toEuclideanLin_one_apply, LinearMap.smul_apply, toEuclideanLin_rankOneOp,
      inner_add_right, inner_smul_right, inner_smul_right]
    have hw11 : ⟪wVec lam η α 1, wVec lam η α 1⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, hw1_norm]; norm_num
    rw [hw11, mul_one]
    ext u
    simp only [WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_neg, WithLp.ofLp_smul,
      Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hspan : ∀ (q : ℕ) (θs : Fin q → ℝ) (a b : ℂ),
      ∃ c d : ℂ,
        Matrix.toEuclideanLin (altWalkProd (squareGraph.lapMatrix ℂ) m θs (fun _ ↦ t))
          (a • ket m + b • wVec lam η α 1) = c • ket m + d • wVec lam η α 1 ∧
        Matrix.toEuclideanLin (altWalkProd (squareGraph.lapMatrix ℂ) m θs (fun _ ↦ t))
          (a • ket m + b • wVec lam η α 1) =
        ((-1 : ℂ) ^ q) • Matrix.toEuclideanLin
          (finProd fun k : Fin q ↦ phaseOp (ket m) (θs k) * phaseOp (wVec lam η α 1) Real.pi)
          (a • ket m + b • wVec lam η α 1) := by
    intro q
    induction q with
    | zero =>
      intro θs a b
      exact ⟨a, b, by rw [altWalkProd_zero, toEuclideanLin_one_apply],
        by rw [altWalkProd_zero, finProd_zero, pow_zero, one_smul]⟩
    | succ q ih =>
      intro θs a b
      obtain ⟨c₁, d₁, hsp₁, heq₁⟩ := ih (fun k ↦ θs k.succ) a b
      have hP_W : Matrix.toEuclideanLin
          (phaseOp (ket m) (θs 0) * walkOp (squareGraph.lapMatrix ℂ) t)
          (c₁ • ket m + d₁ • wVec lam η α 1) =
          -(Matrix.toEuclideanLin (phaseOp (ket m) (θs 0) * phaseOp (wVec lam η α 1) Real.pi)
            (c₁ • ket m + d₁ • wVec lam η α 1)) := by
        rw [toEuclideanLin_mul_apply, toEuclideanLin_mul_apply, hact_neg, map_neg]
      have hspan_step : ∃ c₂ d₂ : ℂ,
          Matrix.toEuclideanLin (phaseOp (ket m) (θs 0) * walkOp (squareGraph.lapMatrix ℂ) t)
            (c₁ • ket m + d₁ • wVec lam η α 1) = c₂ • ket m + d₂ • wVec lam η α 1 := by
        rw [toEuclideanLin_mul_apply, hact_neg, map_neg, phaseOp_pi, map_sub, map_smul,
          LinearMap.sub_apply, toEuclideanLin_one_apply, LinearMap.smul_apply,
          toEuclideanLin_rankOneOp, smul_smul, map_sub, toEuclideanLin_phaseOp,
          toEuclideanLin_phaseOp]
        let v := c₁ • ket m + d₁ • wVec lam η α 1
        let k0 : ℂ := 1 - Complex.exp (-Complex.I * (θs 0 : ℂ))
        let w2 : ℂ := 2 * ⟪wVec lam η α 1, v⟫_ℂ
        refine ⟨-(c₁ - k0 * ⟪ket m, v⟫_ℂ + k0 * ⟪ket m, w2 • wVec lam η α 1⟫_ℂ), -(d₁ - w2), ?_⟩
        ext u
        simp only [v, k0, w2, WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_neg, WithLp.ofLp_smul,
          Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
        ring
      obtain ⟨c₂, d₂, hsp₂⟩ := hspan_step
      refine ⟨c₂, d₂, ?_, ?_⟩
      · rw [altWalkProd_succ, toEuclideanLin_mul_apply, hsp₁]; exact hsp₂
      · rw [altWalkProd_succ, toEuclideanLin_mul_apply, hsp₁, hP_W, ← hsp₁, heq₁, map_smul,
          ← neg_smul, pow_succ, mul_neg_one, finProd_succ, toEuclideanLin_mul_apply]
        simp only [toEuclideanLin_mul_apply]
  obtain ⟨_, _, _, hprod_eq⟩ := hspan p θ 1 0
  simp only [one_smul, zero_smul, add_zero] at hprod_eq
  rw [hprod_eq] at heq
  -- Conjugate `heq` to get `|m⟩ = e^{-i γ'} groverPhaseProd |w_1⟩ |m⟩ (-θ.rev) |w_1⟩`.
  let U := finProd fun k : Fin p ↦ phaseOp (ket m) (θ k) * phaseOp (wVec lam η α 1) Real.pi
  have hU_unit : U * Uᴴ = 1 ∧ Uᴴ * U = 1 := by
    refine finProd_unitary (fun k ↦ ?_) (fun k ↦ ?_)
    · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc,
        ← Matrix.mul_assoc (phaseOp (wVec lam η α 1) Real.pi),
        phaseOp_mul_conjTranspose hw1_norm, Matrix.one_mul,
        phaseOp_mul_conjTranspose (norm_ket m)]
    · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (phaseOp (ket m) (θ k))ᴴ,
        phaseOp_conjTranspose_mul (norm_ket m), Matrix.one_mul,
        phaseOp_conjTranspose_mul hw1_norm]
  have hU_adj : Uᴴ = groverPhaseProd (wVec lam η α 1) (ket m) (fun k ↦ -θ k.rev) := by
    rw [finProd_conjTranspose]
    have heq_f : (fun k : Fin p ↦ (phaseOp (ket m) (θ k.rev) * phaseOp (wVec lam η α 1) Real.pi)ᴴ) =
        fun k : Fin p ↦ phaseOp (wVec lam η α 1) Real.pi * phaseOp (ket m) (-θ k.rev) := by
      funext k
      rw [Matrix.conjTranspose_mul, phaseOp_conjTranspose, phaseOp_conjTranspose, phaseOp_neg_pi]
    rw [heq_f]
    have hfg : ∀ (k : ℕ) (φ : Fin k → ℝ),
        (finProd fun j : Fin k ↦ phaseOp (wVec lam η α 1) Real.pi * phaseOp (ket m) (φ j)) =
          groverPhaseProd (wVec lam η α 1) (ket m) φ := by
      intro k
      induction k with
      | zero => intro φ; rw [finProd_zero, groverPhaseProd_zero]
      | succ k ih => intro φ; rw [finProd_succ, groverPhaseProd_succ, ih]
    exact hfg p (fun k ↦ -θ k.rev)
  -- Apply `Uᴴ` to `heq`: `Uᴴ |w_1⟩ = e^{-i γ} (-1)^p |m⟩`, hence `|m⟩ = e^{-i(-γ + pπ)} Uᴴ |w_1⟩`!
  have hstep1 := congrArg (Matrix.toEuclideanLin Uᴴ) heq
  rw [map_smul, map_smul, ← toEuclideanLin_mul_apply, hU_unit.2, toEuclideanLin_one_apply,
    hU_adj] at hstep1
  have hneg1 : (-1 : ℂ) ^ p = Complex.exp (-Complex.I * ((p : ℝ) * Real.pi : ℂ)) := by
    rw [show -Complex.I * ((p : ℝ) * Real.pi : ℂ) = (p : ℂ) * (-((Real.pi : ℂ) * Complex.I)) by
      push_cast; ring, Complex.exp_nat_mul, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
  have hket_eq : ket m =
      Complex.exp (-Complex.I * ((-γ - (p : ℝ) * Real.pi : ℝ) : ℂ)) •
        Matrix.toEuclideanLin (groverPhaseProd (wVec lam η α 1) (ket m) (fun k ↦ -θ k.rev))
          (wVec lam η α 1) := by
    rw [hstep1, smul_smul, smul_smul, hneg1, ← Complex.exp_add, ← Complex.exp_add]
    have hzero : -Complex.I * ((-γ - (p : ℝ) * Real.pi : ℝ) : ℂ) +
        -Complex.I * (γ : ℂ) + -Complex.I * ((p : ℝ) * Real.pi : ℂ) = 0 := by
      push_cast; ring
    rw [hzero, Complex.exp_zero, one_smul]
  have hinner_m : ‖⟪ket m, wVec lam η α 1⟫_ℂ‖ = (Real.sqrt 2)⁻¹ := by
    rw [← inner_conj_symm, RCLike.norm_conj]; exact hinner
  exact lemma1_impossible_of_inner_eq_inv_sqrt_two hw1_norm (norm_ket m) hinner_m
    p (-γ - (p : ℝ) * Real.pi) (fun k ↦ -θ k.rev) hket_eq

/-- **General 2-step `Q_2` collapse gadget**: if `A = altWalkProd H m θ t` prepares
`w₁ = (1/2) u₀ + (1/√2) u₂ + (1/2) u₄` from `|m⟩`, where `{u₀, u₂, u₄}` are orthonormal
eigenvectors of `H` with eigenvalues `0, 2, 4`, then `S(0) W(π/8) (A S(π) Aᴴ) W(π/4) A` flattens
to a single `altWalkProd` of length `3 * p + 2` preparing `((1/√2) u₀ + (1/√2) u₄)` from `|m⟩`! -/
private lemma q2_collapse_step {V : Type*} [Fintype V] [DecidableEq V]
    {H : Matrix V V ℂ} (hH : H.IsHermitian) (m : V)
    {u₀ u₂ u₄ : EuclideanSpace ℂ V}
    (h0 : ‖u₀‖ = 1) (h2 : ‖u₂‖ = 1) (h4 : ‖u₄‖ = 1)
    (h02 : ⟪u₀, u₂⟫_ℂ = 0) (h04 : ⟪u₀, u₄⟫_ℂ = 0) (h24 : ⟪u₂, u₄⟫_ℂ = 0)
    (he0 : Matrix.toEuclideanLin H u₀ = (0 : ℂ) • u₀)
    (he2 : Matrix.toEuclideanLin H u₂ = (2 : ℂ) • u₂)
    (he4 : Matrix.toEuclideanLin H u₄ = (4 : ℂ) • u₄)
    {p : ℕ} {γ : ℝ} {θ t : Fin p → ℝ}
    (hA : ((2 : ℂ)⁻¹ • u₀ + ((Real.sqrt 2)⁻¹ : ℂ) • u₂ + (2 : ℂ)⁻¹ • u₄) =
      Complex.exp (-Complex.I * (γ : ℂ)) • Matrix.toEuclideanLin (altWalkProd H m θ t) (ket m)) :
    ∃ (γ' : ℝ) (θ' t' : Fin (3 * p + 2) → ℝ),
      (((Real.sqrt 2)⁻¹ : ℂ) • u₀ + ((Real.sqrt 2)⁻¹ : ℂ) • u₄) =
        Complex.exp (-Complex.I * (γ' : ℂ)) •
          Matrix.toEuclideanLin (altWalkProd H m θ' t') (ket m) := by
  set w₁ : EuclideanSpace ℂ V :=
    (2 : ℂ)⁻¹ • u₀ + ((Real.sqrt 2)⁻¹ : ℂ) • u₂ + (2 : ℂ)⁻¹ • u₄
  set r : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
  have hr2 : r * r = (2 : ℂ)⁻¹ := by
    simp only [r, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have h20 : ⟪u₂, u₀⟫_ℂ = 0 := by rw [← inner_conj_symm, h02]; simp
  have h40 : ⟪u₄, u₀⟫_ℂ = 0 := by rw [← inner_conj_symm, h04]; simp
  have h42 : ⟪u₄, u₂⟫_ℂ = 0 := by rw [← inner_conj_symm, h24]; simp
  have h00 : ⟪u₀, u₀⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, h0]; norm_num
  have h22 : ⟪u₂, u₂⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, h2]; norm_num
  have h44 : ⟪u₄, u₄⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, h4]; norm_num
  have hW4_0 : Matrix.toEuclideanLin (walkOp H (Real.pi / 4)) u₀ = u₀ := by
    rw [toEuclideanLin_walkOp_of_eigenvector he0]; simp
  have hW4_2 : Matrix.toEuclideanLin (walkOp H (Real.pi / 4)) u₂ = (-Complex.I) • u₂ := by
    rw [toEuclideanLin_walkOp_of_eigenvector he2]
    have ha : -Complex.I * ((Real.pi / 4 : ℝ) : ℂ) * 2 = -((Real.pi : ℂ) / 2 * Complex.I) := by
      push_cast; ring
    rw [ha, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
  have hW4_4 : Matrix.toEuclideanLin (walkOp H (Real.pi / 4)) u₄ = (-1 : ℂ) • u₄ := by
    rw [toEuclideanLin_walkOp_of_eigenvector he4]
    have ha : -Complex.I * ((Real.pi / 4 : ℝ) : ℂ) * 4 = -((Real.pi : ℂ) * Complex.I) := by
      push_cast; ring
    rw [ha, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
  have hW8_0 : Matrix.toEuclideanLin (walkOp H (Real.pi / 8)) u₀ = u₀ := by
    rw [toEuclideanLin_walkOp_of_eigenvector he0]; simp
  have hW8_4 : Matrix.toEuclideanLin (walkOp H (Real.pi / 8)) u₄ = (-Complex.I) • u₄ := by
    rw [toEuclideanLin_walkOp_of_eigenvector he4]
    have ha : -Complex.I * ((Real.pi / 8 : ℝ) : ℂ) * 4 = -((Real.pi : ℂ) / 2 * Complex.I) := by
      push_cast; ring
    rw [ha, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
  have hstep1 : Matrix.toEuclideanLin (walkOp H (Real.pi / 4)) w₁ =
      (2 : ℂ)⁻¹ • u₀ + ((-Complex.I) * r) • u₂ + (-(2 : ℂ)⁻¹) • u₄ := by
    simp only [w₁, map_add, map_smul, hW4_0, hW4_2, hW4_4, smul_smul, r]
    ext v
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hinner_w : ⟪w₁, Matrix.toEuclideanLin (walkOp H (Real.pi / 4)) w₁⟫_ℂ = -(Complex.I / 2) := by
    rw [hstep1]
    simp only [w₁, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      h00, h22, h44, h02, h04, h24, h20, h40, h42, map_inv₀, map_ofNat, Complex.conj_ofReal]
    linear_combination (-Complex.I) * hr2
  have hstep2 : Matrix.toEuclideanLin (phaseOp w₁ Real.pi)
      (Matrix.toEuclideanLin (walkOp H (Real.pi / 4)) w₁) =
      (((1 + Complex.I) / 2 : ℂ)) • u₀ + (((-1 + Complex.I) / 2 : ℂ)) • u₄ := by
    rw [phaseOp_pi, map_sub, map_smul, LinearMap.sub_apply, toEuclideanLin_one_apply,
      LinearMap.smul_apply, toEuclideanLin_rankOneOp, hinner_w, hstep1]
    ext v
    simp only [w₁, r, WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hstep3 : Matrix.toEuclideanLin (walkOp H (Real.pi / 8))
      (Matrix.toEuclideanLin (phaseOp w₁ Real.pi)
        (Matrix.toEuclideanLin (walkOp H (Real.pi / 4)) w₁)) =
      Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) • (r • u₀ + r • u₄) := by
    rw [hstep2, map_add, map_smul, map_smul, hW8_0, hW8_4, smul_smul]
    have hexp4 : Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) =
        r * (1 + Complex.I) := by
      rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_pi_div_four, Real.sin_pi_div_four]
      have hsq : ((Real.sqrt 2 / 2 : ℝ) : ℂ) = r := by
        have h2ne : Real.sqrt 2 ≠ 0 := by positivity
        have hreal : Real.sqrt 2 / 2 = (Real.sqrt 2)⁻¹ := by
          field_simp; rw [Real.sq_sqrt (by norm_num)]
        simp [r, hreal]
      rw [hsq]; ring
    rw [hexp4]
    ext v
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination -((1 + Complex.I) * (u₀.ofLp v + u₄.ofLp v)) * hr2 -
      (u₄.ofLp v / 2) * Complex.I_sq
  -- Flatten `W(π/8) (A S(π) Aᴴ W(π/4)) A` into `altWalkProd H m θ' t'` of length `3p + 2`.
  let blk := flattenBlock θ t Real.pi (Real.pi / 4)
  have hlen : 1 + ((2 * p + 1) + p) = 3 * p + 2 := by omega
  let θ_raw : Fin (1 + ((2 * p + 1) + p)) → ℝ :=
    Fin.append (fun _ : Fin 1 ↦ (0 : ℝ)) (Fin.append blk.1 θ)
  let t_raw : Fin (1 + ((2 * p + 1) + p)) → ℝ :=
    Fin.append (fun _ : Fin 1 ↦ Real.pi / 8) (Fin.append blk.2 t)
  refine ⟨Real.pi / 4 + γ, fun k ↦ θ_raw (k.cast hlen.symm), fun k ↦ t_raw (k.cast hlen.symm), ?_⟩
  have hcongr_aux : ∀ {N : ℕ} (h : 1 + ((2 * p + 1) + p) = N),
      altWalkProd H m (fun k ↦ θ_raw (k.cast h.symm)) (fun k ↦ t_raw (k.cast h.symm)) =
        altWalkProd H m θ_raw t_raw := by
    rintro _ rfl; rfl
  rw [hcongr_aux hlen]
  have hprod : altWalkProd H m θ_raw t_raw =
      walkOp H (Real.pi / 8) *
        (altWalkProd H m θ t * phaseOp (ket m) Real.pi * (altWalkProd H m θ t)ᴴ *
          walkOp H (Real.pi / 4)) *
        altWalkProd H m θ t := by
    simp only [θ_raw, t_raw]
    rw [altWalkProd_append, altWalkProd_append, altWalkProd_one, phaseOp_zero, Matrix.one_mul,
      altWalkProd_flattenBlock hH m θ t Real.pi (Real.pi / 4)]
    simp only [Matrix.mul_assoc]
  -- Conjugation identity `A * phaseOp (ket m) π * Aᴴ = phaseOp w₁ π`.
  have hconj : altWalkProd H m θ t * phaseOp (ket m) Real.pi * (altWalkProd H m θ t)ᴴ =
      phaseOp w₁ Real.pi := by
    have hA_unit := altWalkProd_unitary hH m θ t
    have hket_w : Matrix.toEuclideanLin (altWalkProd H m θ t) (ket m) =
        Complex.exp (Complex.I * (γ : ℂ)) • w₁ := by
      have h1 := congrArg (Complex.exp (Complex.I * (γ : ℂ)) • ·) hA
      rw [smul_smul, ← Complex.exp_add] at h1
      have hz : Complex.I * (γ : ℂ) + -Complex.I * (γ : ℂ) = 0 := by ring
      rw [hz, Complex.exp_zero, one_smul] at h1
      exact h1.symm
    have hphase_conj : altWalkProd H m θ t * phaseOp (ket m) Real.pi * (altWalkProd H m θ t)ᴴ =
        phaseOp (Matrix.toEuclideanLin (altWalkProd H m θ t) (ket m)) Real.pi :=
      conj_phaseOp_eq_phaseOp hA_unit.1 hA_unit.2 (ket m) Real.pi
    rw [hphase_conj, hket_w]
    exact phaseOp_smul_unit (by rw [Complex.norm_exp_I_mul_ofReal]) Real.pi
  rw [hprod, hconj, toEuclideanLin_mul_apply, toEuclideanLin_mul_apply, toEuclideanLin_mul_apply]
  have hA_ket : Matrix.toEuclideanLin (altWalkProd H m θ t) (ket m) =
      Complex.exp (Complex.I * (γ : ℂ)) • w₁ := by
    have h1 := congrArg (Complex.exp (Complex.I * (γ : ℂ)) • ·) hA
    rw [smul_smul, ← Complex.exp_add] at h1
    have hz : Complex.I * (γ : ℂ) + -Complex.I * (γ : ℂ) = 0 := by ring
    rw [hz, Complex.exp_zero, one_smul] at h1
    exact h1.symm
  rw [hA_ket, map_smul, map_smul, map_smul, hstep3, smul_smul, smul_smul, ← Complex.exp_add,
    ← Complex.exp_add]
  have hzero : -Complex.I * ((Real.pi / 4 + γ : ℝ) : ℂ) + Complex.I * (γ : ℂ) +
      Complex.I * ((Real.pi / 4 : ℝ) : ℂ) = 0 := by
    push_cast; ring
  rw [hzero, Complex.exp_zero, one_smul]

/-- **Direct deterministic search on `Q_2 = C_4` (`p = 7`)**: repairs the Eq. (7) obstruction on
`Q_2` with marked-vertex-independent schedules of exact length `p = 7` and probability `1`. -/
theorem squareGraph_deterministic_search :
    ∃ (γ : ℝ) (θ t : Fin 7 → ℝ),
      ∀ m : Fin 2 × Fin 2,
        let ψ := Matrix.toEuclideanLin
          (altSearchProd (squareGraph.lapMatrix ℂ) m θ t) (uniformState (Fin 2 × Fin 2))
        ket m = Complex.exp (-Complex.I * (γ : ℂ)) • ψ ∧ measureProb ψ {m} = 1 := by
  obtain ⟨lam, hlam, hmem, hP⟩ := lapMatrix_squareGraph_eigenvalues
  let hL := squareGraph.isHermitian_lapMatrix ℝ
  let m₀ : Fin 2 × Fin 2 := (0, 0)
  let η : Fin 2 × Fin 2 → EuclideanSpace ℂ (Fin 2 × Fin 2) :=
    fun i ↦ realToComplexVec (hL.eigenvectorBasis i)
  let α : Fin 2 × Fin 2 → ℝ := fun i ↦ (hL.eigenvectorBasis i).ofLp m₀
  obtain ⟨hnorm, horth, heig_real, _, _⟩ := lemma2_ii_real_eigenbasis squareGraph
  have heig : ∀ i, Matrix.toEuclideanLin (squareGraph.lapMatrix ℂ) (η i) = (lam i : ℂ) • η i :=
    fun i ↦ by simpa [hlam i] using heig_real i
  let S0 := Finset.univ.filter fun i : Fin 2 × Fin 2 ↦ lam i = 0
  let S2 := Finset.univ.filter fun i : Fin 2 × Fin 2 ↦ lam i = 2
  let S4 := Finset.univ.filter fun i : Fin 2 × Fin 2 ↦ lam i = 4
  have hc0 : S0.card = 1 := by simp only [S0]; rw [hP (· = 0)]; norm_num
  have hc2 : S2.card = 2 := by simp only [S2]; rw [hP (· = 2)]; norm_num
  have hc4 : S4.card = 1 := by simp only [S4]; rw [hP (· = 4)]; norm_num
  have hw0 : subsetWeight α S0 = 1 / 4 := by
    have h := IsVertexTransitive.subsetWeight_eq_card_div isVertexTransitive_squareGraph hlam m₀
      (S := S0) (fun i j hij ↦ by simp [S0, hij])
    rw [hc0, Fintype.card_prod, Fintype.card_fin] at h; norm_num at h ⊢; exact h
  have hw2 : subsetWeight α S2 = 1 / 2 := by
    have h := IsVertexTransitive.subsetWeight_eq_card_div isVertexTransitive_squareGraph hlam m₀
      (S := S2) (fun i j hij ↦ by simp [S2, hij])
    rw [hc2, Fintype.card_prod, Fintype.card_fin] at h; norm_num at h ⊢; exact h
  have hw4 : subsetWeight α S4 = 1 / 4 := by
    have h := IsVertexTransitive.subsetWeight_eq_card_div isVertexTransitive_squareGraph hlam m₀
      (S := S4) (fun i j hij ↦ by simp [S4, hij])
    rw [hc4, Fintype.card_prod, Fintype.card_fin] at h; norm_num at h ⊢; exact h
  let u₀ := subsetState η α S0
  let u₂ := subsetState η α S2
  let u₄ := subsetState η α S4
  have hu0_norm : ‖u₀‖ = 1 := norm_subsetState hnorm horth (by rw [hw0]; norm_num)
  have hu2_norm : ‖u₂‖ = 1 := norm_subsetState hnorm horth (by rw [hw2]; norm_num)
  have hu4_norm : ‖u₄‖ = 1 := norm_subsetState hnorm horth (by rw [hw4]; norm_num)
  have h02 : ⟪u₀, u₂⟫_ℂ = 0 := inner_subsetState_of_disjoint hnorm horth
    (Finset.disjoint_filter.mpr fun i _ h1 h2 ↦ by omega)
  have h04 : ⟪u₀, u₄⟫_ℂ = 0 := inner_subsetState_of_disjoint hnorm horth
    (Finset.disjoint_filter.mpr fun i _ h1 h2 ↦ by omega)
  have h24 : ⟪u₂, u₄⟫_ℂ = 0 := inner_subsetState_of_disjoint hnorm horth
    (Finset.disjoint_filter.mpr fun i _ h1 h2 ↦ by omega)
  have heig_sub : ∀ (z : ℤ) (S : Finset (Fin 2 × Fin 2)),
      (∀ i ∈ S, lam i = z) →
      Matrix.toEuclideanLin (squareGraph.lapMatrix ℂ) (subsetState η α S) =
        (z : ℂ) • subsetState η α S := by
    intro z S hS
    rw [subsetState_eq, map_smul, map_sum, smul_comm]
    congr 1
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [map_smul, heig i, hS i hi, smul_comm]
  have he0 : Matrix.toEuclideanLin (squareGraph.lapMatrix ℂ) u₀ = (0 : ℂ) • u₀ := by
    simpa using heig_sub 0 S0 fun i hi ↦ (Finset.mem_filter.mp hi).2
  have he2 : Matrix.toEuclideanLin (squareGraph.lapMatrix ℂ) u₂ = (2 : ℂ) • u₂ := by
    simpa using heig_sub 2 S2 fun i hi ↦ (Finset.mem_filter.mp hi).2
  have he4 : Matrix.toEuclideanLin (squareGraph.lapMatrix ℂ) u₄ = (4 : ℂ) • u₄ := by
    simpa using heig_sub 4 S4 fun i hi ↦ (Finset.mem_filter.mp hi).2
  have hL_herm : (squareGraph.lapMatrix ℂ).IsHermitian := by
    rw [← lapMatrix_real_map_ofReal squareGraph]
    ext a b; simp [Matrix.conjTranspose_apply, (squareGraph.isSymm_lapMatrix ℝ).apply a b]
  have hket_decomp : (2 : ℂ)⁻¹ • u₀ + ((Real.sqrt 2)⁻¹ : ℂ) • u₂ + (2 : ℂ)⁻¹ • u₄ =
      Complex.exp (-Complex.I * ((0 : ℝ) : ℂ)) •
        Matrix.toEuclideanLin (altWalkProd (squareGraph.lapMatrix ℂ) m₀ Fin.elim0 Fin.elim0)
          (ket m₀) := by
    rw [altWalkProd_zero, toEuclideanLin_one_apply]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul]
    rw [ket_eq_sum_real_eigenbasis squareGraph m₀]
    have hdisj02 : Disjoint S0 S2 := Finset.disjoint_filter.mpr fun i _ h1 h2 ↦ by omega
    have hdisj024 : Disjoint (S0 ∪ S2) S4 := Finset.disjoint_left.mpr fun i hi h4 ↦ by
      rw [Finset.mem_union] at hi
      have := (Finset.mem_filter.mp h4).2
      rcases hi with h0 | h2
      · have := (Finset.mem_filter.mp h0).2; omega
      · have := (Finset.mem_filter.mp h2).2; omega
    have huniv : (S0 ∪ S2) ∪ S4 = Finset.univ := by
      ext i; simp only [S0, S2, S4, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      rcases hmem i with h | h | h <;> tauto
    rw [← huniv, Finset.sum_union hdisj024, Finset.sum_union hdisj02]
    have hs0 : (2 : ℂ)⁻¹ • u₀ = ∑ i ∈ S0, (α i : ℂ) • η i := by
      simp only [u₀, subsetState_eq, hw0, smul_smul]
      have hsq : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
        rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [hsq]; norm_num
    have hs2 : ((Real.sqrt 2)⁻¹ : ℂ) • u₂ = ∑ i ∈ S2, (α i : ℂ) • η i := by
      simp only [u₂, subsetState_eq, hw2, smul_smul]
      have hsq : Real.sqrt (1 / 2 : ℝ) = (Real.sqrt 2)⁻¹ := by
        rw [one_div, Real.sqrt_inv]
      have hne : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
      rw [hsq, Complex.ofReal_inv, inv_inv, inv_mul_cancel₀ hne, one_smul]
    have hs4 : (2 : ℂ)⁻¹ • u₄ = ∑ i ∈ S4, (α i : ℂ) • η i := by
      simp only [u₄, subsetState_eq, hw4, smul_smul]
      have hsq : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
        rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [hsq]; norm_num
    rw [hs0, hs2, hs4]
  obtain ⟨γ₁, θ₁, t₁, hA₁⟩ := q2_collapse_step hL_herm m₀ hu0_norm hu2_norm hu4_norm h02 h04 h24
    he0 he2 he4 hket_decomp
  -- Now finish via `lemma3_last_level_bypass` (`p₁ = 2`, so `1 * (2*2 + 1) + 2 = 7`)!
  have hg0 : setGcd ((lambdaIdx lam 0).image lam) = 2 := by
    have himg : (lambdaIdx lam 0).image lam = {0, 2, 4} := by
      ext z; simp only [lambdaIdx_zero, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨i, rfl⟩; exact hmem i
      · rintro (rfl | rfl | rfl)
        · obtain ⟨i, hi⟩ := Finset.card_pos.mp (by rw [hc0]; omega : 0 < S0.card)
          exact ⟨i, (Finset.mem_filter.mp hi).2⟩
        · obtain ⟨i, hi⟩ := Finset.card_pos.mp (by rw [hc2]; omega : 0 < S2.card)
          exact ⟨i, (Finset.mem_filter.mp hi).2⟩
        · obtain ⟨i, hi⟩ := Finset.card_pos.mp (by rw [hc4]; omega : 0 < S4.card)
          exact ⟨i, (Finset.mem_filter.mp hi).2⟩
    rw [himg, setGcd_eq]; decide
  have hL1 : lambdaIdx lam 1 = S0 ∪ S4 := by
    ext i
    rw [lambdaIdx_succ, hg0, lambdaIdx_zero, Finset.mem_filter, Finset.mem_union]
    simp only [S0, S4, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hmem i with h | h | h <;> simp [h]
  have hL1_card : (lambdaIdx lam 1).card = 2 := by
    rw [hL1, Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun i _ h1 h2 ↦ by omega),
      hc0, hc4]
  have hg1 : setGcd ((lambdaIdx lam 1).image lam) = 4 := by
    have himg : (lambdaIdx lam 1).image lam = {0, 4} := by
      ext z; simp only [hL1, Finset.mem_image, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨i, hi | hi, rfl⟩
        · left; exact (Finset.mem_filter.mp hi).2
        · right; exact (Finset.mem_filter.mp hi).2
      · rintro (rfl | rfl)
        · obtain ⟨i, hi⟩ := Finset.card_pos.mp (by rw [hc0]; omega : 0 < S0.card)
          exact ⟨i, Or.inl hi, (Finset.mem_filter.mp hi).2⟩
        · obtain ⟨i, hi⟩ := Finset.card_pos.mp (by rw [hc4]; omega : 0 < S4.card)
          exact ⟨i, Or.inr hi, (Finset.mem_filter.mp hi).2⟩
    rw [himg, setGcd_eq]; decide
  have hL2 : lambdaIdx lam 2 = S0 := by
    ext i
    rw [lambdaIdx_succ, hg1, hL1, Finset.mem_filter, Finset.mem_union]
    simp only [S0, S4, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hmem i with h | h | h <;> simp [h]
  have hd : spectralDepth lam = 2 := by
    rw [spectralDepth_eq_iff]
    refine ⟨fun i hi ↦ by rw [hL2] at hi; exact (Finset.mem_filter.mp hi).2, fun r hr ↦ ?_⟩
    obtain ⟨i4, hi4⟩ := Finset.card_pos.mp (by rw [hc4]; omega : 0 < S4.card)
    have h4 := (Finset.mem_filter.mp hi4).2
    interval_cases r
    · exact ⟨i4, by rw [lambdaIdx_zero]; exact Finset.mem_univ i4, by omega⟩
    · exact ⟨i4, by rw [hL1]; exact Finset.mem_union_right _ hi4, by omega⟩
  have hw1_eq : wVec lam η α 1 = ((Real.sqrt 2)⁻¹ : ℂ) • u₀ + ((Real.sqrt 2)⁻¹ : ℂ) • u₄ := by
    rw [wVec_succ, hL1]
    have hdisj : Disjoint S0 S4 := Finset.disjoint_filter.mpr fun i _ h1 h2 ↦ by omega
    have hdec := subsetState_union_decomp η hdisj (by rw [hw0]; norm_num) (by rw [hw4]; norm_num)
    rw [subsetWeight_union hdisj, hw0, hw4] at hdec
    have hr : (Real.sqrt ((1 / 4 : ℝ) / (1 / 4 + 1 / 4)) : ℂ) = ((Real.sqrt 2)⁻¹ : ℂ) := by
      rw [show (1 / 4 : ℝ) / (1 / 4 + 1 / 4) = 2⁻¹ by norm_num, Real.sqrt_inv, Complex.ofReal_inv]
    rw [hr] at hdec
    exact hdec
  rw [← hw1_eq] at hA₁
  obtain ⟨γ₂, θ₂, t₂, hA₂⟩ := lemma3_last_level_bypass connected_squareGraph
    isVertexTransitive_squareGraph hlam m₀ (i := 1) hd.symm
    (by rw [hL2, hc0, hL1_card]) hA₁
  obtain ⟨sgn, hsgn, hw_unif⟩ := connected_wVec_spectralDepth_eq_uniformState connected_squareGraph
    hlam m₀
  rw [hd] at hw_unif
  have hprep₀ : ∃ γ_f : ℝ, uniformState (Fin 2 × Fin 2) =
      Complex.exp (-Complex.I * (γ_f : ℂ)) •
        Matrix.toEuclideanLin (altWalkProd (squareGraph.lapMatrix ℂ) m₀ θ₂ t₂) (ket m₀) := by
    rcases hsgn with rfl | rfl
    · refine ⟨γ₂, ?_⟩; simpa [hw_unif] using hA₂
    · refine ⟨γ₂ + Real.pi, ?_⟩
      rw [hw_unif] at hA₂
      have h1 := congrArg ((-1 : ℂ) • ·) hA₂
      have hexp : Complex.exp (-Complex.I * ((γ₂ + Real.pi : ℝ) : ℂ)) =
          (-1 : ℂ) * Complex.exp (-Complex.I * (γ₂ : ℂ)) := by
        rw [show -Complex.I * ((γ₂ + Real.pi : ℝ) : ℂ) =
          -Complex.I * (γ₂ : ℂ) + -((Real.pi : ℂ) * Complex.I) by push_cast; ring,
          Complex.exp_add, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]; ring
      rw [hexp, ← smul_smul]
      simpa [smul_smul] using h1
  obtain ⟨γ_f, h₀⟩ := hprep₀
  have hall := transport_altWalkProd_of_vertexTransitive isVertexTransitive_squareGraph h₀
  refine ⟨-γ_f, fun k ↦ -θ₂ k.rev, fun k ↦ -t₂ k.rev, fun m ↦ ?_⟩
  have hrev := altSearchProd_of_altWalkProd hL_herm (hall m)
  exact ⟨hrev, measureProb_singleton_eq_one_of_phase hrev⟩


/-- Helper: direct deterministic search on `K_n □ Q_2` for every odd `n ≥ 3`, producing a schedule
of length `9 * p1 + 7` with `2 * p1 + 1 ≤ (5 / 2) * √n` whenever `n ≥ 5`. -/
private lemma completeSquareGraph_odd_ge3_search {n : ℕ} (hn3 : 3 ≤ n) (hodd : n % 2 = 1) :
    ∃ (p1 : ℕ) (γ : ℝ) (θ t : Fin (9 * p1 + 7) → ℝ),
      (5 ≤ n → ((2 * p1 + 1 : ℕ) : ℝ) ≤ (5 / 2 : ℝ) * Real.sqrt (n : ℝ)) ∧
      ∀ m : Fin n × (Fin 2 × Fin 2),
        let ψ := Matrix.toEuclideanLin
          (altSearchProd ((completeSquareGraph n).lapMatrix ℂ) m θ t)
          (uniformState (Fin n × (Fin 2 × Fin 2)))
        ket m = Complex.exp (-Complex.I * (γ : ℂ)) • ψ ∧ measureProb ψ {m} = 1 := by
  have hn : 0 < n := by omega
  obtain ⟨lam, hlam, hmem, _, hP⟩ := lapMatrix_completeSquareGraph_eigenvalues hn
  let G := completeSquareGraph n
  let hL := G.isHermitian_lapMatrix ℝ
  let m₀ : Fin n × (Fin 2 × Fin 2) := (⟨0, hn⟩, (0, 0))
  let η := fun i ↦ realToComplexVec (hL.eigenvectorBasis i)
  let α := fun i ↦ (hL.eigenvectorBasis i).ofLp m₀
  obtain ⟨hnorm, horth, heig_real, _, _⟩ := lemma2_ii_real_eigenbasis G
  have heig : ∀ i, Matrix.toEuclideanLin (G.lapMatrix ℂ) (η i) = (lam i : ℂ) • η i :=
    fun i ↦ by simpa [hlam i] using heig_real i
  have hL_herm : (G.lapMatrix ℂ).IsHermitian := by
    rw [← lapMatrix_real_map_ofReal G]
    ext a b; simp [Matrix.conjTranspose_apply, (G.isSymm_lapMatrix ℝ).apply a b]
  let S0 := Finset.univ.filter fun i : Fin n × (Fin 2 × Fin 2) ↦ lam i = 0
  let S2 := Finset.univ.filter fun i : Fin n × (Fin 2 × Fin 2) ↦ lam i = 2
  let S4 := Finset.univ.filter fun i : Fin n × (Fin 2 × Fin 2) ↦ lam i = 4
  have hc0 : S0.card = 1 := by
    simp only [S0]; rw [hP (· = 0)]
    have h1 : (n : ℤ) ≠ 0 := by omega
    have h2 : (n : ℤ) + 2 ≠ 0 := by omega
    have h3 : (n : ℤ) + 4 ≠ 0 := by omega
    simp only [h1, h2, h3, ↓reduceIte]; norm_num
  have hc2 : S2.card = 2 := by
    simp only [S2]; rw [hP (· = 2)]
    have h1 : (n : ℤ) ≠ 2 := by omega
    have h2 : (n : ℤ) + 2 ≠ 2 := by omega
    have h3 : (n : ℤ) + 4 ≠ 2 := by omega
    simp only [h1, h2, h3, ↓reduceIte]; norm_num
  have hc4 : S4.card = 1 := by
    simp only [S4]; rw [hP (· = 4)]
    have h1 : (n : ℤ) ≠ 4 := by omega
    have h2 : (n : ℤ) + 2 ≠ 4 := by omega
    have h3 : (n : ℤ) + 4 ≠ 4 := by omega
    simp only [h1, h2, h3, ↓reduceIte]; norm_num
  have hg0 : setGcd ((lambdaIdx lam 0).image lam) = 1 := by
    obtain ⟨i2, hi2⟩ := Finset.card_pos.mp (by rw [hc2]; omega : 0 < S2.card)
    have h2_mem : (2 : ℤ) ∈ (lambdaIdx lam 0).image lam :=
      Finset.mem_image.mpr ⟨i2, by rw [lambdaIdx_zero]; exact Finset.mem_univ i2,
        (Finset.mem_filter.mp hi2).2⟩
    have h2d : setGcd ((lambdaIdx lam 0).image lam) ∣ 2 :=
      Int.natCast_dvd_natCast.mp (setGcd_dvd h2_mem)
    have hcn : 0 < (Finset.univ.filter fun i ↦ lam i = (n : ℤ)).card := by
      rw [hP (· = (n : ℤ))]; simp only [↓reduceIte]; omega
    obtain ⟨in_, hin⟩ := Finset.card_pos.mp hcn
    have hn_mem : (n : ℤ) ∈ (lambdaIdx lam 0).image lam :=
      Finset.mem_image.mpr ⟨in_, by rw [lambdaIdx_zero]; exact Finset.mem_univ in_,
        (Finset.mem_filter.mp hin).2⟩
    have hnd : setGcd ((lambdaIdx lam 0).image lam) ∣ n :=
      Int.natCast_dvd_natCast.mp (setGcd_dvd hn_mem)
    have hle := Nat.le_of_dvd (by omega) h2d
    have hpos : 0 < setGcd ((lambdaIdx lam 0).image lam) :=
      Nat.pos_of_ne_zero fun h0 ↦ by rw [h0] at h2d; exact absurd (zero_dvd_iff.mp h2d) (by omega)
    have hne2 : setGcd ((lambdaIdx lam 0).image lam) ≠ 2 := fun h2 ↦ by
      rw [h2] at hnd; obtain ⟨c, hc⟩ := hnd; omega
    omega
  have hdisj02 : Disjoint S0 S2 := Finset.disjoint_filter.mpr fun i _ h1 h2 ↦ by omega
  have hdisj024 : Disjoint (S0 ∪ S2) S4 := Finset.disjoint_left.mpr fun i hi h4 ↦ by
    rw [Finset.mem_union] at hi; have := (Finset.mem_filter.mp h4).2
    rcases hi with h | h <;> (have := (Finset.mem_filter.mp h).2; omega)
  have hL1 : lambdaIdx lam 1 = (S0 ∪ S2) ∪ S4 := by
    ext i; rw [lambdaIdx_succ, hg0, lambdaIdx_zero, Finset.mem_filter]
    simp only [S0, S2, S4, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      mul_one, Nat.cast_ofNat]
    rcases hmem i with h | h | h | h | h | h
    · simp [h]
    · simp [h]
    · simp [h]
    · have hnd : ¬ (2 : ℤ) ∣ (n : ℤ) := fun ⟨c, hc⟩ ↦ by omega
      simp [h, hnd, show n ≠ 0 by omega, show (n : ℤ) ≠ 2 by omega,
        show (n : ℤ) ≠ 4 by omega]
    · have hnd : ¬ (2 : ℤ) ∣ ((n : ℤ) + 2) := fun ⟨c, hc⟩ ↦ by omega
      simp [h, hnd, show (n : ℤ) + 2 ≠ 0 by omega, show (n : ℤ) + 2 ≠ 2 by omega,
        show (n : ℤ) + 2 ≠ 4 by omega]
    · have hnd : ¬ (2 : ℤ) ∣ ((n : ℤ) + 4) := fun ⟨c, hc⟩ ↦ by omega
      simp [h, hnd, show (n : ℤ) + 4 ≠ 0 by omega, show (n : ℤ) + 4 ≠ 2 by omega,
        show (n : ℤ) + 4 ≠ 4 by omega]
  have hL1_card : (lambdaIdx lam 1).card = 4 := by
    rw [hL1, Finset.card_union_of_disjoint hdisj024, Finset.card_union_of_disjoint hdisj02,
      hc0, hc2, hc4]
  have hL0_card : (lambdaIdx lam 0).card = 4 * n := by
    rw [lambdaIdx_zero, Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin]
    ring
  have hg1 : setGcd ((lambdaIdx lam 1).image lam) = 2 := by
    have himg : (lambdaIdx lam 1).image lam = {0, 2, 4} := by
      ext z; simp only [hL1, Finset.mem_image, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨i, (hi | hi) | hi, rfl⟩
        · left; exact (Finset.mem_filter.mp hi).2
        · right; left; exact (Finset.mem_filter.mp hi).2
        · right; right; exact (Finset.mem_filter.mp hi).2
      · rintro (rfl | rfl | rfl)
        · obtain ⟨i, hi⟩ := Finset.card_pos.mp (by rw [hc0]; omega : 0 < S0.card)
          exact ⟨i, Or.inl (Or.inl hi), (Finset.mem_filter.mp hi).2⟩
        · obtain ⟨i, hi⟩ := Finset.card_pos.mp (by rw [hc2]; omega : 0 < S2.card)
          exact ⟨i, Or.inl (Or.inr hi), (Finset.mem_filter.mp hi).2⟩
        · obtain ⟨i, hi⟩ := Finset.card_pos.mp (by rw [hc4]; omega : 0 < S4.card)
          exact ⟨i, Or.inr hi, (Finset.mem_filter.mp hi).2⟩
    rw [himg, setGcd_eq]; decide
  have hL2 : lambdaIdx lam 2 = S0 ∪ S4 := by
    ext i; rw [lambdaIdx_succ, hg1, hL1, Finset.mem_filter]
    simp only [S0, S2, S4, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hmem i with h | h | h | h | h | h
    · simp [h]
    · simp [h]
    · simp [h]
    · simp [h, show n ≠ 0 by omega, show (n : ℤ) ≠ 2 by omega, show (n : ℤ) ≠ 4 by omega]
    · simp [h, show (n : ℤ) + 2 ≠ 0 by omega, show (n : ℤ) + 2 ≠ 2 by omega,
        show (n : ℤ) + 2 ≠ 4 by omega]
    · simp [h, show (n : ℤ) + 4 ≠ 0 by omega, show (n : ℤ) + 4 ≠ 2 by omega,
        show (n : ℤ) + 4 ≠ 4 by omega]
  have hL2_card : (lambdaIdx lam 2).card = 2 := by
    rw [hL2, Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun i _ h1 h2 ↦ by omega),
      hc0, hc4]
  have hg2 : setGcd ((lambdaIdx lam 2).image lam) = 4 := by
    have himg : (lambdaIdx lam 2).image lam = {0, 4} := by
      ext z; simp only [hL2, Finset.mem_image, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨i, hi | hi, rfl⟩
        · left; exact (Finset.mem_filter.mp hi).2
        · right; exact (Finset.mem_filter.mp hi).2
      · rintro (rfl | rfl)
        · obtain ⟨i, hi⟩ := Finset.card_pos.mp (by rw [hc0]; omega : 0 < S0.card)
          exact ⟨i, Or.inl hi, (Finset.mem_filter.mp hi).2⟩
        · obtain ⟨i, hi⟩ := Finset.card_pos.mp (by rw [hc4]; omega : 0 < S4.card)
          exact ⟨i, Or.inr hi, (Finset.mem_filter.mp hi).2⟩
    rw [himg, setGcd_eq]; decide
  have hL3 : lambdaIdx lam 3 = S0 := by
    ext i; rw [lambdaIdx_succ, hg2, hL2, Finset.mem_filter]
    simp only [S0, S4, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hmem i with h | h | h | h | h | h
    · simp [h]
    · simp [h]
    · simp [h]
    · simp [h, show n ≠ 0 by omega, show (n : ℤ) ≠ 4 by omega]
    · simp [h, show (n : ℤ) + 2 ≠ 0 by omega, show (n : ℤ) + 2 ≠ 4 by omega]
    · simp [h, show (n : ℤ) + 4 ≠ 0 by omega, show (n : ℤ) + 4 ≠ 4 by omega]
  have hd : spectralDepth lam = 3 := by
    rw [spectralDepth_eq_iff]
    refine ⟨fun i hi ↦ by rw [hL3] at hi; exact (Finset.mem_filter.mp hi).2, fun r hr ↦ ?_⟩
    obtain ⟨i4, hi4⟩ := Finset.card_pos.mp (by rw [hc4]; omega : 0 < S4.card)
    have h4 := (Finset.mem_filter.mp hi4).2
    interval_cases r
    · exact ⟨i4, by rw [lambdaIdx_zero]; exact Finset.mem_univ i4, by omega⟩
    · exact ⟨i4, by rw [hL1]; exact Finset.mem_union_right _ hi4, by omega⟩
    · exact ⟨i4, by rw [hL2]; exact Finset.mem_union_right _ hi4, by omega⟩
  have hA0 : wVec lam η α 0 = Complex.exp (-Complex.I * ((0 : ℝ) : ℂ)) •
      Matrix.toEuclideanLin (altWalkProd (G.lapMatrix ℂ) m₀ Fin.elim0 Fin.elim0) (ket m₀) := by
    rw [altWalkProd_zero, toEuclideanLin_one_apply, wVec_zero]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul]
    exact (ket_eq_sum_real_eigenbasis G m₀).symm
  obtain ⟨p1, γ1, θ1, t1, _, h52, _, _, hA1⟩ := lemma3_of_ne_half
    (connected_completeSquareGraph hn) (isVertexTransitive_completeSquareGraph n) hlam m₀
    (i := 0) (by omega) (by rw [hL1_card, hL0_card]; omega) hA0
  have hp1_bd : 5 ≤ n → ((2 * p1 + 1 : ℕ) : ℝ) ≤ (5 / 2 : ℝ) * Real.sqrt (n : ℝ) := fun hge5 ↦ by
    have h := h52 (by rw [hL1_card, hL0_card]; omega)
    rw [hL1_card, hL0_card] at h
    have hdiv : ((4 : ℕ) : ℝ) / ((4 * n : ℕ) : ℝ) = (n : ℝ)⁻¹ := by
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      push_cast; field_simp
    rw [hdiv, Real.sqrt_inv] at h
    have hsqn : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne'
    have hsimp : 5 / (2 * (Real.sqrt (n : ℝ))⁻¹) = (5 / 2 : ℝ) * Real.sqrt (n : ℝ) := by
      field_simp
    rwa [hsimp] at h
  -- Express `|w_1⟩` in `{u₀, u₂, u₄}` and apply `q2_collapse_step` + `lemma3_last_level_bypass`.
  have hN_card : (Fintype.card (Fin n × (Fin 2 × Fin 2)) : ℝ) = 4 * (n : ℝ) := by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    push_cast; ring
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have : Nonempty (Fin n × (Fin 2 × Fin 2)) := ⟨m₀⟩
  have hw0 : subsetWeight α S0 = 1 / (4 * (n : ℝ)) := by
    have h := IsVertexTransitive.subsetWeight_eq_card_div (isVertexTransitive_completeSquareGraph n)
      hlam m₀ (S := S0) (fun i j hij ↦ by simp [S0, hij])
    rw [hc0, hN_card] at h; simpa using h
  have hw2 : subsetWeight α S2 = 2 / (4 * (n : ℝ)) := by
    have h := IsVertexTransitive.subsetWeight_eq_card_div (isVertexTransitive_completeSquareGraph n)
      hlam m₀ (S := S2) (fun i j hij ↦ by simp [S2, hij])
    rw [hc2, hN_card] at h; simpa using h
  have hw4 : subsetWeight α S4 = 1 / (4 * (n : ℝ)) := by
    have h := IsVertexTransitive.subsetWeight_eq_card_div (isVertexTransitive_completeSquareGraph n)
      hlam m₀ (S := S4) (fun i j hij ↦ by simp [S4, hij])
    rw [hc4, hN_card] at h; simpa using h
  let u₀ := subsetState η α S0
  let u₂ := subsetState η α S2
  let u₄ := subsetState η α S4
  have hw1_decomp : wVec lam η α 1 =
      (2 : ℂ)⁻¹ • u₀ + ((Real.sqrt 2)⁻¹ : ℂ) • u₂ + (2 : ℂ)⁻¹ • u₄ := by
    rw [wVec_succ, hL1, subsetState_eq, Finset.sum_union hdisj024, Finset.sum_union hdisj02,
      subsetWeight_union hdisj024, subsetWeight_union hdisj02, hw0, hw2, hw4]
    simp only [u₀, u₂, u₄, subsetState_eq, hw0, hw2, hw4, smul_add, smul_smul]
    have htot : 1 / (4 * (n : ℝ)) + 2 / (4 * (n : ℝ)) + 1 / (4 * (n : ℝ)) = (n : ℝ)⁻¹ := by
      field_simp; ring
    have hsq_n : Real.sqrt ((n : ℝ)⁻¹) = (Real.sqrt (n : ℝ))⁻¹ := Real.sqrt_inv _
    have hsq_4n : Real.sqrt (1 / (4 * (n : ℝ))) = (2 * Real.sqrt (n : ℝ))⁻¹ := by
      rw [one_div, Real.sqrt_inv, Real.sqrt_mul (by norm_num),
        show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    have hsq_2n : Real.sqrt (2 / (4 * (n : ℝ))) = (Real.sqrt 2 * Real.sqrt (n : ℝ))⁻¹ := by
      rw [show (2 / (4 * (n : ℝ))) = (2 * (n : ℝ))⁻¹ by field_simp; ring,
        Real.sqrt_inv, Real.sqrt_mul (by norm_num)]
    have h2ne : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    have hnne : (Real.sqrt (n : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hn_pos).ne'
    rw [htot, hsq_n, hsq_4n, hsq_2n]
    congr 1
    · congr 1
      · congr 1; push_cast; field_simp
      · congr 1; push_cast; field_simp
    · congr 1; push_cast; field_simp
  have heig_sub : ∀ (z : ℤ) (S : Finset (Fin n × (Fin 2 × Fin 2))),
      (∀ i ∈ S, lam i = z) →
      Matrix.toEuclideanLin (G.lapMatrix ℂ) (subsetState η α S) = (z : ℂ) • subsetState η α S := by
    intro z S hS
    rw [subsetState_eq, map_smul, map_sum, smul_comm]
    congr 1
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ by rw [map_smul, heig i, hS i hi, smul_comm]
  rw [hw1_decomp] at hA1
  obtain ⟨γ2, θ2, t2, hA2⟩ := q2_collapse_step hL_herm m₀
    (norm_subsetState hnorm horth (by rw [hw0]; positivity))
    (norm_subsetState hnorm horth (by rw [hw2]; positivity))
    (norm_subsetState hnorm horth (by rw [hw4]; positivity))
    (inner_subsetState_of_disjoint hnorm horth hdisj02)
    (inner_subsetState_of_disjoint hnorm horth
      (Finset.disjoint_filter.mpr fun i _ h1 h2 ↦ by omega))
    (inner_subsetState_of_disjoint hnorm horth
      (Finset.disjoint_filter.mpr fun i _ h1 h2 ↦ by omega))
    (by simpa using heig_sub 0 S0 fun i hi ↦ (Finset.mem_filter.mp hi).2)
    (by simpa using heig_sub 2 S2 fun i hi ↦ (Finset.mem_filter.mp hi).2)
    (by simpa using heig_sub 4 S4 fun i hi ↦ (Finset.mem_filter.mp hi).2) hA1
  have hw2_eq : wVec lam η α 2 = ((Real.sqrt 2)⁻¹ : ℂ) • u₀ + ((Real.sqrt 2)⁻¹ : ℂ) • u₄ := by
    rw [wVec_succ, hL2]
    have hdisj : Disjoint S0 S4 := Finset.disjoint_filter.mpr fun i _ h1 h2 ↦ by omega
    have hdec := subsetState_union_decomp η hdisj (by rw [hw0]; positivity)
      (by rw [hw4]; positivity)
    rw [subsetWeight_union hdisj, hw0, hw4] at hdec
    have hr : (Real.sqrt ((1 / (4 * (n : ℝ))) / (1 / (4 * (n : ℝ)) + 1 / (4 * (n : ℝ)))) : ℂ) =
        ((Real.sqrt 2)⁻¹ : ℂ) := by
      rw [show (1 / (4 * (n : ℝ))) / (1 / (4 * (n : ℝ)) + 1 / (4 * (n : ℝ))) = 2⁻¹ by
          field_simp; ring,
        Real.sqrt_inv, Complex.ofReal_inv]
    rw [hr] at hdec
    exact hdec
  rw [← hw2_eq] at hA2
  obtain ⟨γ3, θ3, t3, hA3⟩ := lemma3_last_level_bypass (connected_completeSquareGraph hn)
    (isVertexTransitive_completeSquareGraph n) hlam m₀ (i := 2) hd.symm
    (by rw [hL3, hc0, hL2_card]) hA2
  obtain ⟨sgn, hsgn, hw_unif⟩ := connected_wVec_spectralDepth_eq_uniformState
    (connected_completeSquareGraph hn) hlam m₀
  rw [hd] at hw_unif
  have hprep₀ : ∃ γ_f : ℝ, uniformState (Fin n × (Fin 2 × Fin 2)) =
      Complex.exp (-Complex.I * (γ_f : ℂ)) •
        Matrix.toEuclideanLin (altWalkProd (G.lapMatrix ℂ) m₀ θ3 t3) (ket m₀) := by
    rcases hsgn with rfl | rfl
    · exact ⟨γ3, by simpa [hw_unif] using hA3⟩
    · refine ⟨γ3 + Real.pi, ?_⟩
      rw [hw_unif] at hA3
      have h1 := congrArg ((-1 : ℂ) • ·) hA3
      have hexp : Complex.exp (-Complex.I * ((γ3 + Real.pi : ℝ) : ℂ)) =
          (-1 : ℂ) * Complex.exp (-Complex.I * (γ3 : ℂ)) := by
        rw [show -Complex.I * ((γ3 + Real.pi : ℝ) : ℂ) =
          -Complex.I * (γ3 : ℂ) + -((Real.pi : ℂ) * Complex.I) by push_cast; ring,
          Complex.exp_add, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]; ring
      rw [hexp, ← smul_smul]; simpa [smul_smul] using h1
  obtain ⟨γ_f, h₀⟩ := hprep₀
  have hall := transport_altWalkProd_of_vertexTransitive
    (isVertexTransitive_completeSquareGraph n) h₀
  have hlen : 1 * (2 * (3 * (p1 * (2 * 0 + 1) + 0) + 2) + 1) +
      (3 * (p1 * (2 * 0 + 1) + 0) + 2) = 9 * p1 + 7 := by ring
  refine ⟨p1, -γ_f, fun k ↦ -θ3 (k.cast hlen.symm).rev, fun k ↦ -t3 (k.cast hlen.symm).rev,
    hp1_bd, fun m ↦ ?_⟩
  have hrev := altSearchProd_of_altWalkProd hL_herm (hall m)
  have hcongr_aux : ∀ {N : ℕ}
      (h : 1 * (2 * (3 * (p1 * (2 * 0 + 1) + 0) + 2) + 1) + (3 * (p1 * (2 * 0 + 1) + 0) + 2) = N),
      altSearchProd (G.lapMatrix ℂ) m
        (fun k ↦ -θ3 (k.cast h.symm).rev) (fun k ↦ -t3 (k.cast h.symm).rev) =
      altSearchProd (G.lapMatrix ℂ) m (fun k ↦ -θ3 k.rev) (fun k ↦ -t3 k.rev) := by
    rintro _ rfl; rfl
  rw [hcongr_aux hlen]
  exact ⟨hrev, measureProb_singleton_eq_one_of_phase hrev⟩

/-- **Deterministic `O(√(4n))` spatial search on `K_n □ Q_2` for every odd `n ≥ 1`**:
Repairs the `1/2`-split obstruction on all odd complete-square graphs by combining Level 0
(`|m⟩ → |w_1⟩`, `|Λ_1|/|Λ_0| = 1/n`) with `q2_collapse_step` (`|w_1⟩ → |w_2⟩`, length `3p₁ + 2`)
and `lemma3_last_level_bypass` (`|w_2⟩ → |s⟩`, length `9p₁ + 7`). -/
theorem completeSquareGraph_odd_deterministic_search :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ}, 0 < n → n % 2 = 1 →
      ∃ (p : ℕ) (γ : ℝ) (θ t : Fin p → ℝ),
        (p : ℝ) ≤ C * Real.sqrt ((4 * n : ℕ) : ℝ) ∧
        ∀ m : Fin n × (Fin 2 × Fin 2),
          let ψ := Matrix.toEuclideanLin
            (altSearchProd ((completeSquareGraph n).lapMatrix ℂ) m θ t)
            (uniformState (Fin n × (Fin 2 × Fin 2)))
          ket m = Complex.exp (-Complex.I * (γ : ℂ)) • ψ ∧ measureProb ψ {m} = 1 := by
  obtain ⟨p3_inner, γ3, θ3, t3, _, h3⟩ :=
    completeSquareGraph_odd_ge3_search (n := 3) (by omega) (by decide)
  let p3 : ℕ := 9 * p3_inner + 7
  refine ⟨max 10 ((p3 : ℝ) / Real.sqrt 12),
    lt_of_lt_of_le (by norm_num) (le_max_left _ _), fun {n} hn hodd ↦ ?_⟩
  by_cases hn1 : n = 1
  · subst hn1
    obtain ⟨γQ, θQ, tQ, hQ⟩ := squareGraph_deterministic_search
    -- Transport `Q_2` solution across `squareGraph ≃g completeSquareGraph 1`.
    let e : squareGraph ≃g completeSquareGraph 1 :=
      { toEquiv := {
          toFun := fun q ↦ (0, q)
          invFun := fun p ↦ p.2
          left_inv := fun _ ↦ rfl
          right_inv := fun ⟨a, b⟩ ↦ Prod.ext (Subsingleton.elim 0 a) rfl }
        map_rel_iff' := by
          intro a b
          simp [completeSquareGraph, SimpleGraph.boxProd_adj] }
    have hQ_prep : ∀ m : Fin 2 × Fin 2,
        uniformState (Fin 2 × Fin 2) = Complex.exp (-Complex.I * (-γQ : ℂ)) •
          Matrix.toEuclideanLin
            (altWalkProd (squareGraph.lapMatrix ℂ) m (fun k ↦ -θQ k.rev) (fun k ↦ -tQ k.rev))
            (ket m) := by
      intro m
      have hL_herm : (squareGraph.lapMatrix ℂ).IsHermitian := by
        rw [← lapMatrix_real_map_ofReal squareGraph]
        ext a b; simp [Matrix.conjTranspose_apply, (squareGraph.isSymm_lapMatrix ℝ).apply a b]
      have hsearch := (hQ m).1
      -- Invert `altSearchProd`: `altSearchProd = (altWalkProd rev neg)ᴴ`.
      have hadj :
          (altWalkProd (squareGraph.lapMatrix ℂ) m (fun k ↦ -θQ k.rev) (fun k ↦ -tQ k.rev))ᴴ =
          altSearchProd (squareGraph.lapMatrix ℂ) m θQ tQ := by
        have hrev_eq : altSearchProd (squareGraph.lapMatrix ℂ) m θQ tQ =
            (altWalkProd (squareGraph.lapMatrix ℂ) m (fun k ↦ -θQ k.rev) (fun k ↦ -tQ k.rev))ᴴ := by
          have := altWalkProd_conjTranspose_eq_altSearchProd hL_herm m
            (fun k ↦ -θQ k.rev) (fun k ↦ -tQ k.rev)
          simpa [neg_neg, Fin.rev_rev] using this.symm
        exact hrev_eq.symm
      have hU := (altWalkProd_unitary hL_herm m
        (fun k ↦ -θQ k.rev) (fun k ↦ -tQ k.rev)).1
      have hstep := congrArg (Matrix.toEuclideanLin
        (altWalkProd (squareGraph.lapMatrix ℂ) m (fun k ↦ -θQ k.rev) (fun k ↦ -tQ k.rev))) hsearch
      rw [map_smul, ← hadj, ← toEuclideanLin_mul_apply, hU, toEuclideanLin_one_apply] at hstep
      have h1 := congrArg (Complex.exp (-Complex.I * -(γQ : ℂ)) • ·) hstep
      rw [smul_smul, ← Complex.exp_add] at h1
      have hz : -Complex.I * -(γQ : ℂ) + -Complex.I * (γQ : ℂ) = 0 := by ring
      rw [hz, Complex.exp_zero, one_smul] at h1
      exact h1.symm
    have hL1_herm : ((completeSquareGraph 1).lapMatrix ℂ).IsHermitian := by
      rw [← lapMatrix_real_map_ofReal (completeSquareGraph 1)]
      ext a b
      simp [Matrix.conjTranspose_apply, ((completeSquareGraph 1).isSymm_lapMatrix ℝ).apply a b]
    refine ⟨7, γQ, θQ, tQ, ?_, fun m ↦ ?_⟩
    · have hmax : (10 : ℝ) ≤ max 10 ((p3 : ℝ) / Real.sqrt 12) := le_max_left _ _
      have hsq4 : Real.sqrt ((4 * 1 : ℕ) : ℝ) = 2 := by
        rw [show ((4 * 1 : ℕ) : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [hsq4]; linarith
    · have hm_eq : m = e m.2 := Prod.ext (Subsingleton.elim m.1 0) rfl
      have hperm := congrArg (permVec e.toEquiv) (hQ_prep m.2)
      have hsmul : permVec e.toEquiv (Complex.exp (-Complex.I * (-γQ : ℂ)) •
          Matrix.toEuclideanLin (altWalkProd (squareGraph.lapMatrix ℂ) m.2
            (fun k ↦ -θQ k.rev) (fun k ↦ -tQ k.rev)) (ket m.2)) =
          Complex.exp (-Complex.I * (-γQ : ℂ)) • permVec e.toEquiv
            (Matrix.toEuclideanLin (altWalkProd (squareGraph.lapMatrix ℂ) m.2
              (fun k ↦ -θQ k.rev) (fun k ↦ -tQ k.rev)) (ket m.2)) := by
        ext u; simp [permVec_apply]
      rw [permVec_uniformState, hsmul, ← altWalkProd_lapMatrix_permVec e, permVec_ket] at hperm
      have he_m : e.toEquiv m.2 = m := hm_eq.symm
      have he_m' : e m.2 = m := hm_eq.symm
      rw [he_m, he_m', ← Complex.ofReal_neg] at hperm
      have hrev := altSearchProd_of_altWalkProd hL1_herm hperm
      have hrev' : ket m = Complex.exp (-Complex.I * (γQ : ℂ)) •
          Matrix.toEuclideanLin (altSearchProd ((completeSquareGraph 1).lapMatrix ℂ) m θQ tQ)
            (uniformState (Fin 1 × (Fin 2 × Fin 2))) := by
        simpa [neg_neg, Fin.rev_rev] using hrev
      exact ⟨hrev', measureProb_singleton_eq_one_of_phase hrev'⟩
  · by_cases hn3 : n = 3
    · subst hn3
      refine ⟨p3, γ3, θ3, t3, ?_, h3⟩
      have hmax : (p3 : ℝ) / Real.sqrt 12 ≤ max 10 ((p3 : ℝ) / Real.sqrt 12) := le_max_right _ _
      have hpos : (0 : ℝ) < Real.sqrt 12 := by positivity
      calc (p3 : ℝ) = ((p3 : ℝ) / Real.sqrt 12) * Real.sqrt 12 :=
            (div_mul_cancel₀ _ hpos.ne').symm
        _ ≤ max 10 ((p3 : ℝ) / Real.sqrt 12) * Real.sqrt ((4 * 3 : ℕ) : ℝ) := by
            rw [show ((4 * 3 : ℕ) : ℝ) = 12 by norm_num]
            exact mul_le_mul_of_nonneg_right hmax hpos.le
    · have hge5 : 5 ≤ n := by omega
      obtain ⟨p1, γ, θ, t, hp1_bd, hsearch⟩ :=
        completeSquareGraph_odd_ge3_search (n := n) (by omega) hodd
      refine ⟨9 * p1 + 7, γ, θ, t, ?_, hsearch⟩
      have hbd := hp1_bd hge5
      have hsq4n : Real.sqrt ((4 * n : ℕ) : ℝ) = 2 * Real.sqrt (n : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_ofNat, Real.sqrt_mul (by norm_num),
          show Real.sqrt 4 = 2 by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      have hsq_ge2 : (2 : ℝ) ≤ Real.sqrt (n : ℝ) := by
        rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)]
        have : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hge5
        linarith
      have hmax : (10 : ℝ) ≤ max 10 ((p3 : ℝ) / Real.sqrt 12) := le_max_left _ _
      have hp1_cast : ((2 * p1 + 1 : ℕ) : ℝ) = 2 * (p1 : ℝ) + 1 := by push_cast; ring
      rw [hp1_cast] at hbd
      rw [hsq4n]
      have hlen_cast : ((9 * p1 + 7 : ℕ) : ℝ) = 9 * (p1 : ℝ) + 7 := by push_cast; ring
      rw [hlen_cast]
      nlinarith

end CompleteSquareGraphs

end Papers.arxiv_2307_16133
