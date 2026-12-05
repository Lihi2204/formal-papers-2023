module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tiago Amorim, Miriam Manoel, "Synchrony
   patterns in Laplacian networks", arXiv:2308.09097, https://arxiv.org/abs/2308.09097, DOI:
   https://doi.org/10.1007/s40687-024-00428-z. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.SignedLaplacianInertia
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2308_09097.Defs
public import Papers.arxiv_2308_09097.KuramotoG6
public import Papers.arxiv_2308_09097.LaplacianMaps

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Kuramoto Network on $G_6$: Jacobian Inertia Bounds, Table 1, and Universal Instability

Continuation of Section 5.2 of Tiago Amorim and Miriam Manoel, *Synchrony patterns in Laplacian
networks* (`arXiv:2308.09097`, `Laplacian_network.tex`,
lines 688–737), proved under standard Lean axioms.

## Main declarations

- **Disconnected Jacobian example**: `kuramotoG6_disconnected_example`.
- **Table 1 signed-component counts and Bronski–DeVille inertia bounds**: `table1_row2`,
  `table1_row3a`, `table1_row3b`, `table1_row4a`, `table1_row4a_erratum_counterexample`,
  `table1_row4b`, `table1_row4c`, `table1_row4c_erratum_counterexample`, `table1_row5`,
  `table1_row6`, `table1_row7`, `table1_row8`.
- **Universal instability of Table 1 equilibria**: `table1_all_unstable`.

## Source correspondence

- `Laplacian_network.tex`, Subsection 5.2
  (`\label{subsec:G6}`, lines 688–736, Fig. 2 `\label{fig:disconneted}`, and Table 1):
  `kuramotoG6_disconnected_example`, `table1_row2`..`table1_row8`, `table1_all_unstable`.

## Formalization Notes

1. Table 1 row 4a (line 720): `(0, π, α, 0, π, α + π)` (`cos α ≠ 0`) has
   `(c(G_+), c(G_-), c(G)) = (2, 1, 1)` (`1 ≤ n_+ ≤ 5`), whereas `(0, π, α, 0, π, -α)` has
   `c(G_+) = 3` and `c(G_-) = 1`, giving `2 ≤ n_+ ≤ 5` (hence still `1 ≤ n_+ ≤ 5`; see
   `table1_row4a_erratum_counterexample`).
2. Table 1 row 4c (line 724): `(0, π, π, 0, π, 0)` has `c(G_-) = 1` rather than `2`, because the
   negative-weight edges form the connected complete bipartite subgraph between `{0, 3, 5}` and
   `{1, 2, 4}`, giving `1 ≤ n_+ ≤ 5` (still `1 ≤ n_+`; see
   `table1_row4c_erratum_counterexample`).
-/

@[expose] public section

namespace Papers.arxiv_2308_09097

open scoped Fin.CommRing Fin.NatCast Fin.IntCast

/-! ### Disconnected Jacobian Example, Table 1 Inertia Bounds, and Universal Instability -/

section JacobianAndInstability

private lemma eq_of_walk_adj_eq {V α : Type*} {G : SimpleGraph V} {f : V → α}
    (hf : ∀ u v, G.Adj u v → f u = f v) : ∀ {u v}, G.Walk u v → f u = f v
  | _, _, .nil => rfl
  | _, _, .cons hadj w => (hf _ _ hadj).trans (eq_of_walk_adj_eq hf w)

private lemma connectedComponentCount_eq_of_partition {V : Type*} {k : ℕ} (G : SimpleGraph V)
    (col : V → Fin k) (hadj : ∀ u v, G.Adj u v → col u = col v)
    (rep : Fin k → V) (hcol : ∀ c, col (rep c) = c) (hreach : ∀ v, G.Reachable v (rep (col v))) :
    G.connectedComponentCount = k := by
  let e : G.ConnectedComponent ≃ Fin k :=
    { toFun := Quot.lift col fun _ _ ⟨w⟩ ↦ eq_of_walk_adj_eq hadj w
      invFun := fun c ↦ G.connectedComponentMk (rep c)
      left_inv := SimpleGraph.ConnectedComponent.ind fun v ↦
        (SimpleGraph.ConnectedComponent.sound (hreach v)).symm
      right_inv := hcol }
  rw [SimpleGraph.connectedComponentCount_def, Nat.card_congr e, Nat.card_fin]

private lemma bronski_kuramotoG6_bounds (x : Fin 6 → ℝ) :
    let hJ := (isLaplacianMap_kuramotoG6.isLaplacian_jacobianMatrix x).isHermitian
    let hw := kuramotoG6Weight_symm x
    (SimpleGraph.posWeightGraph (kuramotoG6Weight x) hw).connectedComponentCount -
        (SimpleGraph.supportGraph (kuramotoG6Weight x) hw).connectedComponentCount ≤
      hJ.posEigenvalueCount ∧
    hJ.posEigenvalueCount ≤
      6 - (SimpleGraph.negWeightGraph (kuramotoG6Weight x) hw).connectedComponentCount := by
  intro hJ hw
  have hbr := (bronski_inertia_bounds hw).1
  have hL := Matrix.isHermitian_signedGraphLaplacian hw
  have hpos : hJ.posEigenvalueCount = hL.posEigenvalueCount := by
    have hmat := jacobianMatrix_kuramotoG6 x; congr 1
  have hcard : Fintype.card (Fin 6) = 6 := Fintype.card_fin 6
  rwa [hcard, ← hpos] at hbr

private lemma exists_pos_eigenpair_of_posEigenvalueCount_pos {A : Matrix (Fin 6) (Fin 6) ℝ}
    (hA : A.IsHermitian) (hpos : 0 < hA.posEigenvalueCount) :
    ∃ r : ℝ, 0 < r ∧ ∃ v : Fin 6 → ℝ, v ≠ 0 ∧ A.mulVec v = r • v := by
  rw [Matrix.IsHermitian.posEigenvalueCount_def, Finset.card_pos] at hpos
  obtain ⟨i, hi⟩ := hpos
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
  refine ⟨hA.eigenvalues i, hi, (hA.eigenvectorBasis i : Fin 6 → ℝ), fun hv ↦ ?_,
    hA.mulVec_eigenvectorBasis i⟩
  exact hA.eigenvectorBasis.orthonormal.ne_zero i (PiLp.ext fun k ↦ congrFun hv k)

private lemma fin6AdjToRep {G : SimpleGraph (Fin 6)} {k : ℕ} (col : Fin 6 → Fin k)
    (rep : Fin k → Fin 6) (parent : Fin 6 → Fin 6)
    (hstep : ∀ v : Fin 6, parent v = v ∨ G.Adj v (parent v))
    (hstep3 : ∀ v : Fin 6, parent (parent (parent v)) = rep (col v)) (v : Fin 6) :
    G.Reachable v (rep (col v)) := by
  have h1 (u : Fin 6) : G.Reachable u (parent u) := by
    rcases hstep u with h | h
    · rw [h]
    · exact h.reachable
  rw [← hstep3 v]
  exact ((h1 v).trans (h1 (parent v))).trans (h1 (parent (parent v)))

private def isSignPartB (S : Fin 6 → Fin 6 → Bool) {k : ℕ}
    (col : Fin 6 → Fin k) (rep : Fin k → Fin 6) (par : Fin 6 → Fin 6) : Bool :=
  (decide (∀ c, col (rep c) = c)) &&
  (decide (∀ u v : Fin 6, u ≠ v → S u v = true → col u = col v)) &&
  (decide (∀ v : Fin 6, par v = v ∨ (v ≠ par v ∧ S v (par v) = true))) &&
  (decide (∀ v : Fin 6, par (par (par v)) = rep (col v)))

private lemma count_of_isSignPart {x : Fin 6 → ℝ} {Spos Sneg Ssup : Fin 6 → Fin 6 → Bool}
    (hP : ∀ u v : Fin 6, 0 < kuramotoG6Weight x u v ↔ Spos u v = true)
    (hN : ∀ u v : Fin 6, kuramotoG6Weight x u v < 0 ↔ Sneg u v = true)
    (hU : ∀ u v : Fin 6, kuramotoG6Weight x u v ≠ 0 ↔ Ssup u v = true)
    {kPos kNeg kSup : ℕ}
    {colPos : Fin 6 → Fin kPos} {repPos : Fin kPos → Fin 6} {parPos : Fin 6 → Fin 6}
    (hPos : isSignPartB Spos colPos repPos parPos = true)
    {colNeg : Fin 6 → Fin kNeg} {repNeg : Fin kNeg → Fin 6} {parNeg : Fin 6 → Fin 6}
    (hNeg : isSignPartB Sneg colNeg repNeg parNeg = true)
    {colSup : Fin 6 → Fin kSup} {repSup : Fin kSup → Fin 6} {parSup : Fin 6 → Fin 6}
    (hSup : isSignPartB Ssup colSup repSup parSup = true) :
    (SimpleGraph.posWeightGraph (kuramotoG6Weight x)
      (kuramotoG6Weight_symm x)).connectedComponentCount = kPos ∧
    (SimpleGraph.negWeightGraph (kuramotoG6Weight x)
      (kuramotoG6Weight_symm x)).connectedComponentCount = kNeg ∧
    (SimpleGraph.supportGraph (kuramotoG6Weight x)
      (kuramotoG6Weight_symm x)).connectedComponentCount = kSup := by
  simp only [isSignPartB, Bool.and_eq_true, decide_eq_true_eq] at hPos hNeg hSup
  refine ⟨connectedComponentCount_eq_of_partition _ colPos (fun u v huv ↦ ?_) repPos hPos.1.1.1
      (fin6AdjToRep colPos repPos parPos (fun v ↦ ?_) hPos.2),
    connectedComponentCount_eq_of_partition _ colNeg (fun u v huv ↦ ?_) repNeg hNeg.1.1.1
      (fin6AdjToRep colNeg repNeg parNeg (fun v ↦ ?_) hNeg.2),
    connectedComponentCount_eq_of_partition _ colSup (fun u v huv ↦ ?_) repSup hSup.1.1.1
      (fin6AdjToRep colSup repSup parSup (fun v ↦ ?_) hSup.2)⟩
  · rw [SimpleGraph.posWeightGraph_adj] at huv; exact hPos.1.1.2 u v huv.1 ((hP u v).mp huv.2)
  · rcases hPos.1.2 v with h | ⟨hne, hs⟩
    · exact Or.inl h
    · exact Or.inr ((SimpleGraph.posWeightGraph_adj _ _ v (parPos v)).mpr
        ⟨hne, (hP v (parPos v)).mpr hs⟩)
  · rw [SimpleGraph.negWeightGraph_adj] at huv; exact hNeg.1.1.2 u v huv.1 ((hN u v).mp huv.2)
  · rcases hNeg.1.2 v with h | ⟨hne, hs⟩
    · exact Or.inl h
    · exact Or.inr ((SimpleGraph.negWeightGraph_adj _ _ v (parNeg v)).mpr
        ⟨hne, (hN v (parNeg v)).mpr hs⟩)
  · rw [SimpleGraph.supportGraph_adj] at huv; exact hSup.1.1.2 u v huv.1 ((hU u v).mp huv.2)
  · rcases hSup.1.2 v with h | ⟨hne, hs⟩
    · exact Or.inl h
    · exact Or.inr ((SimpleGraph.supportGraph_adj _ _ v (parSup v)).mpr
        ⟨hne, (hU v (parSup v)).mpr hs⟩)

private lemma kuramotoG6Weight_eq_product_cos {x : Fin 6 → ℝ} {c : ℝ} {s : Fin 6 → ℤ}
    (hsin : ∀ i : Fin 6, i ≠ 2 → i ≠ 5 → Real.sin (x i) = 0)
    (hcos : ∀ i : Fin 6, Real.cos (x i) = (s i : ℝ) * (if i = 2 ∨ i = 5 then c else 1))
    (u v : Fin 6) :
    kuramotoG6Weight x u v =
      ((if u ≠ v ∧ v ≠ u + 3 then s u * s v else 0 : ℤ) : ℝ) *
        (if u = 2 ∨ u = 5 ∨ v = 2 ∨ v = 5 then c else 1) := by
  rw [kuramotoG6Weight_apply]
  by_cases hadjG : (gnSimpleGraph 6).Adj u v
  · have hadj : u ≠ v ∧ v ≠ u + 3 := (gnSimpleGraph_six_adj_iff u v).mp hadjG
    have hn25 : ¬ ((u = 2 ∨ u = 5) ∧ (v = 2 ∨ v = 5)) := by revert u v hadj; decide
    have hsin_prod : Real.sin (x v) * Real.sin (x u) = 0 := by
      by_cases hu : u = 2 ∨ u = 5
      · have hv : v ≠ 2 ∧ v ≠ 5 := ⟨fun h ↦ hn25 ⟨hu, Or.inl h⟩, fun h ↦ hn25 ⟨hu, Or.inr h⟩⟩
        rw [hsin v hv.1 hv.2, zero_mul]
      · have hu' : u ≠ 2 ∧ u ≠ 5 := ⟨fun h ↦ hu (Or.inl h), fun h ↦ hu (Or.inr h)⟩
        rw [hsin u hu'.1 hu'.2, mul_zero]
    rw [ite_eq_left_iff.mpr fun h ↦ (h hadjG).elim,
      ite_eq_left_iff.mpr fun h ↦ (h hadj).elim,
      Real.cos_sub, hsin_prod, add_zero, hcos v, hcos u]
    by_cases hu : u = 2 ∨ u = 5 <;> by_cases hv : v = 2 ∨ v = 5
    · exact (hn25 ⟨hu, hv⟩).elim
    · have h1 : u = 2 ∨ u = 5 ∨ v = 2 ∨ v = 5 := Or.elim hu Or.inl (fun h ↦ Or.inr (Or.inl h))
      rw [ite_eq_left_iff.mpr fun h ↦ (h hu).elim, ite_eq_right_iff.mpr fun h ↦ (hv h).elim,
        ite_eq_left_iff.mpr fun h ↦ (h h1).elim]
      push_cast; ring
    · have h1 : u = 2 ∨ u = 5 ∨ v = 2 ∨ v = 5 := Or.inr (Or.inr hv)
      rw [ite_eq_right_iff.mpr fun h ↦ (hu h).elim, ite_eq_left_iff.mpr fun h ↦ (h hv).elim,
        ite_eq_left_iff.mpr fun h ↦ (h h1).elim]
      push_cast; ring
    · have h1 : ¬ (u = 2 ∨ u = 5 ∨ v = 2 ∨ v = 5) := by tauto
      rw [ite_eq_right_iff.mpr fun h ↦ (hu h).elim, ite_eq_right_iff.mpr fun h ↦ (hv h).elim,
        ite_eq_right_iff.mpr fun h ↦ (h1 h).elim]
      push_cast; ring
  · have hadj : ¬ (u ≠ v ∧ v ≠ u + 3) := fun h ↦ hadjG ((gnSimpleGraph_six_adj_iff u v).mpr h)
    rw [ite_eq_right_iff.mpr fun h ↦ (hadjG h).elim,
      ite_eq_right_iff.mpr fun h ↦ (hadj h).elim, Int.cast_zero, zero_mul]

private lemma kuramotoG6Weight_pm_pi_div_two_entry {x : Fin 6 → ℝ} {s : Fin 6 → ℤ}
    (hcos0134 : ∀ i : Fin 6, i ≠ 2 → i ≠ 5 → Real.cos (x i) = (s i : ℝ))
    (hsin0134 : ∀ i : Fin 6, i ≠ 2 → i ≠ 5 → Real.sin (x i) = 0)
    (hcos25 : Real.cos (x 2) = 0 ∧ Real.cos (x 5) = 0)
    (hs25 : s 2 = 0 ∧ s 5 = 0) (u v : Fin 6) :
    kuramotoG6Weight x u v =
      ((if u ≠ v ∧ v ≠ u + 3 then s u * s v else 0 : ℤ) : ℝ) := by
  rw [kuramotoG6Weight_apply]
  by_cases hadjG : (gnSimpleGraph 6).Adj u v
  · have hadj : u ≠ v ∧ v ≠ u + 3 := (gnSimpleGraph_six_adj_iff u v).mp hadjG
    rw [ite_eq_left_iff.mpr fun h ↦ (h hadjG).elim,
      ite_eq_left_iff.mpr fun h ↦ (h hadj).elim, Real.cos_sub]
    have hzero : ∀ a b : Fin 6, (a = 2 ∨ a = 5) → ¬ (b = 2 ∨ b = 5) →
        Real.cos (x a) * Real.cos (x b) + Real.sin (x a) * Real.sin (x b) = 0 := by
      intro a b ha hb
      have hb' : b ≠ 2 ∧ b ≠ 5 := ⟨fun h ↦ hb (Or.inl h), fun h ↦ hb (Or.inr h)⟩
      rcases ha with rfl | rfl <;> simp [hcos25.1, hcos25.2, hsin0134 b hb'.1 hb'.2]
    by_cases hu : u = 2 ∨ u = 5 <;> by_cases hv : v = 2 ∨ v = 5
    · exfalso; revert u v hu hv hadj; decide
    · have hs_u : s u = 0 := by rcases hu with rfl | rfl <;> [exact hs25.1; exact hs25.2]
      rw [hs_u, zero_mul, Int.cast_zero, mul_comm (Real.cos _), mul_comm (Real.sin _)]
      exact hzero u v hu hv
    · have hs_v : s v = 0 := by rcases hv with rfl | rfl <;> [exact hs25.1; exact hs25.2]
      rw [hs_v, mul_zero, Int.cast_zero]; exact hzero v u hv hu
    · have hu' : u ≠ 2 ∧ u ≠ 5 := ⟨fun h ↦ hu (Or.inl h), fun h ↦ hu (Or.inr h)⟩
      have hv' : v ≠ 2 ∧ v ≠ 5 := ⟨fun h ↦ hv (Or.inl h), fun h ↦ hv (Or.inr h)⟩
      rw [hsin0134 v hv'.1 hv'.2, hsin0134 u hu'.1 hu'.2, mul_zero, add_zero,
        hcos0134 v hv'.1 hv'.2, hcos0134 u hu'.1 hu'.2, mul_comm]; push_cast; rfl
  · have hadj : ¬ (u ≠ v ∧ v ≠ u + 3) := fun h ↦ hadjG ((gnSimpleGraph_six_adj_iff u v).mpr h)
    rw [ite_eq_right_iff.mpr fun h ↦ (hadjG h).elim,
      ite_eq_right_iff.mpr fun h ↦ (hadj h).elim, Int.cast_zero]

private def discMat (i j : Fin 6) : ℤ :=
  if i ≠ j ∧ j ≠ i + 3 then
    (![1, 1, 0, -1, -1, 0] i : ℤ) * (![1, 1, 0, -1, -1, 0] j : ℤ)
  else 0

private lemma kuramotoG6Weight_disconnected_entry (u v : Fin 6) :
    kuramotoG6Weight ![0, 0, Real.pi / 2, Real.pi, Real.pi, 3 * Real.pi / 2] u v =
      (discMat u v : ℝ) := by
  have hc3 : Real.cos (3 * Real.pi / 2) = 0 := by
    rw [show (3 * Real.pi / 2 : ℝ) = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi,
      Real.cos_pi_div_two, neg_zero]
  exact kuramotoG6Weight_pm_pi_div_two_entry (s := ![1, 1, 0, -1, -1, 0])
    (fun i h2 h5 ↦ by fin_cases i <;> simp_all)
    (fun i h2 h5 ↦ by fin_cases i <;> simp_all)
    ⟨Real.cos_pi_div_two, hc3⟩ ⟨rfl, rfl⟩ u v

/-- Explicit disconnected Jacobian example at `x = ![0, 0, π/2, π, π, 3π/2]` (lines 692–695):
exact `6 × 6` Jacobian matrix matching line 694, `(c(G_+), c(G_-), c(G)) = (4, 4, 3)`, and
`1 ≤ posEigenvalueCount ≤ 2`. -/
theorem kuramotoG6_disconnected_example :
    let x : Fin 6 → ℝ := ![0, 0, Real.pi / 2, Real.pi, Real.pi, 3 * Real.pi / 2]
    let hw := kuramotoG6Weight_symm x
    let hJ := (isLaplacianMap_kuramotoG6.isLaplacian_jacobianMatrix x).isHermitian
    kuramotoG6 x = 0 ∧
    jacobianMatrix kuramotoG6 x = Matrix.of (fun i j : Fin 6 ↦
      ![![0, 1, 0, 0, -1, 0], ![1, 0, 0, -1, 0, 0], ![0, 0, 0, 0, 0, 0],
        ![0, -1, 0, 0, 1, 0], ![-1, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0]] i j) ∧
    (SimpleGraph.supportGraph (kuramotoG6Weight x) hw).connectedComponentCount = 3 ∧
    (SimpleGraph.posWeightGraph (kuramotoG6Weight x) hw).connectedComponentCount = 4 ∧
    (SimpleGraph.negWeightGraph (kuramotoG6Weight x) hw).connectedComponentCount = 4 ∧
    1 ≤ hJ.posEigenvalueCount ∧ hJ.posEigenvalueCount ≤ 2 := by
  intro x hw hJ
  have hcrit : kuramotoG6 x = 0 := by
    rw [kuramotoG6_eq_zero_on_pattern3_iff]; refine Or.inl ⟨Real.pi / 2, fun i ↦ ?_⟩
    fin_cases i <;> [exact ⟨0, by simp⟩; exact ⟨0, by simp⟩; exact ⟨0, by simp⟩;
      exact ⟨0, by simp⟩; exact ⟨0, by simp⟩; exact ⟨1, by dsimp [x]; ring⟩]
  have heval := kuramotoG6Weight_disconnected_entry
  have hjac : jacobianMatrix kuramotoG6 x = Matrix.of (fun i j : Fin 6 ↦
      ![![0, 1, 0, 0, -1, 0], ![1, 0, 0, -1, 0, 0], ![0, 0, 0, 0, 0, 0],
        ![0, -1, 0, 0, 1, 0], ![-1, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0]] i j) := by
    rw [jacobianMatrix_kuramotoG6]; ext i j
    by_cases hij : i = j
    · subst hij; rw [Matrix.signedGraphLaplacian_apply_diag]
      have hsum : (∑ k ∈ Finset.univ.erase i, kuramotoG6Weight x i k) =
          ∑ k : Fin 6, if k = i then 0 else (discMat i k : ℝ) := by
        rw [Finset.sum_erase_eq_sub (Finset.mem_univ i)]
        have h0 : kuramotoG6Weight x i i = 0 := by
          rw [heval i i]; fin_cases i <;> simp [discMat]
        rw [h0, sub_zero]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases hki : k = i
        · subst hki; simp
        · rw [ite_eq_right_iff.mpr fun h ↦ (hki h).elim, heval i k]
      rw [hsum]; fin_cases i <;> simp [Fin.sum_univ_six, discMat]
    · rw [Matrix.signedGraphLaplacian_apply_ne _ hij, heval i j]
      fin_cases i <;> fin_cases j <;> simp [discMat] at hij ⊢
  have hS : ∀ u v : Fin 6,
      (0 < kuramotoG6Weight x u v ↔ decide (0 < discMat u v) = true) ∧
      (kuramotoG6Weight x u v < 0 ↔ decide (discMat u v < 0) = true) ∧
      (kuramotoG6Weight x u v ≠ 0 ↔ decide (discMat u v ≠ 0) = true) := fun u v ↦ by
    rw [heval u v]; simp [Int.cast_pos, Int.cast_lt_zero]
  have hcts := count_of_isSignPart (fun u v ↦ (hS u v).1) (fun u v ↦ (hS u v).2.1)
    (fun u v ↦ (hS u v).2.2)
    (colPos := ![0, 0, 1, 2, 2, 3]) (repPos := ![0, 2, 3, 5]) (parPos := ![0, 0, 2, 3, 3, 5])
    (by decide)
    (colNeg := ![0, 1, 2, 1, 0, 3]) (repNeg := ![0, 1, 2, 5]) (parNeg := ![0, 1, 2, 1, 0, 5])
    (by decide)
    (colSup := ![0, 0, 1, 0, 0, 2]) (repSup := ![0, 2, 5]) (parSup := ![0, 0, 2, 1, 0, 5])
    (by decide)
  have hbr := bronski_kuramotoG6_bounds x
  change _ ≤ hJ.posEigenvalueCount ∧ hJ.posEigenvalueCount ≤ _ at hbr
  rw [hcts.1, hcts.2.1, hcts.2.2] at hbr
  exact ⟨hcrit, hjac, hcts.2.2, hcts.1, hcts.2.1, by omega, by omega⟩

private lemma counts_of_intSign {x : Fin 6 → ℝ} (s : Fin 6 → ℤ)
    (hS : ∀ u v : Fin 6,
      let S := if u ≠ v ∧ v ≠ u + 3 then s u * s v else 0
      (0 < kuramotoG6Weight x u v ↔ decide (0 < S) = true) ∧
      (kuramotoG6Weight x u v < 0 ↔ decide (S < 0) = true) ∧
      (kuramotoG6Weight x u v ≠ 0 ↔ decide (S ≠ 0) = true))
    {kPos kNeg kSup : ℕ}
    (colPos : Fin 6 → Fin kPos) (repPos : Fin kPos → Fin 6) (parPos : Fin 6 → Fin 6)
    (hPos : isSignPartB (fun u v ↦ decide (0 < if u ≠ v ∧ v ≠ u + 3 then s u * s v else 0))
      colPos repPos parPos = true)
    (colNeg : Fin 6 → Fin kNeg) (repNeg : Fin kNeg → Fin 6) (parNeg : Fin 6 → Fin 6)
    (hNeg : isSignPartB (fun u v ↦ decide ((if u ≠ v ∧ v ≠ u + 3 then s u * s v else 0) < 0))
      colNeg repNeg parNeg = true)
    (colSup : Fin 6 → Fin kSup) (repSup : Fin kSup → Fin 6) (parSup : Fin 6 → Fin 6)
    (hSup : isSignPartB (fun u v ↦ decide ((if u ≠ v ∧ v ≠ u + 3 then s u * s v else 0) ≠ 0))
      colSup repSup parSup = true) :
    let hw := kuramotoG6Weight_symm x
    let hJ := (isLaplacianMap_kuramotoG6.isLaplacian_jacobianMatrix x).isHermitian
    (SimpleGraph.posWeightGraph (kuramotoG6Weight x) hw).connectedComponentCount = kPos ∧
    (SimpleGraph.negWeightGraph (kuramotoG6Weight x) hw).connectedComponentCount = kNeg ∧
    (SimpleGraph.supportGraph (kuramotoG6Weight x) hw).connectedComponentCount = kSup ∧
    kPos - kSup ≤ hJ.posEigenvalueCount ∧ hJ.posEigenvalueCount ≤ 6 - kNeg := by
  intro hw hJ
  have hcts := count_of_isSignPart (fun u v ↦ (hS u v).1) (fun u v ↦ (hS u v).2.1)
    (fun u v ↦ (hS u v).2.2) hPos hNeg hSup
  have hbr := bronski_kuramotoG6_bounds x
  change _ ≤ hJ.posEigenvalueCount ∧ hJ.posEigenvalueCount ≤ _ at hbr
  rw [hcts.1, hcts.2.1, hcts.2.2] at hbr
  exact ⟨hcts.1, hcts.2.1, hcts.2.2, hbr.1, hbr.2⟩

private lemma sign_of_int_entry {x : Fin 6 → ℝ} {s : Fin 6 → ℤ} {u v : Fin 6}
    (heq : kuramotoG6Weight x u v = ((if u ≠ v ∧ v ≠ u + 3 then s u * s v else 0 : ℤ) : ℝ)) :
    let S := if u ≠ v ∧ v ≠ u + 3 then s u * s v else 0
    (0 < kuramotoG6Weight x u v ↔ decide (0 < S) = true) ∧
    (kuramotoG6Weight x u v < 0 ↔ decide (S < 0) = true) ∧
    (kuramotoG6Weight x u v ≠ 0 ↔ decide (S ≠ 0) = true) := by
  intro S; rw [heq]
  exact ⟨by rw [Int.cast_pos, decide_eq_true_eq], by rw [Int.cast_lt_zero, decide_eq_true_eq],
    by rw [ne_eq, Int.cast_eq_zero, decide_eq_true_eq]⟩

private lemma sign_of_zero_cos25 {x : Fin 6 → ℝ} {s : Fin 6 → ℤ}
    (hcos : ∀ i : Fin 6, Real.cos (x i) = (s i : ℝ))
    (hsin : ∀ i : Fin 6, i ≠ 2 → i ≠ 5 → Real.sin (x i) = 0) (u v : Fin 6) :
    let S := if u ≠ v ∧ v ≠ u + 3 then s u * s v else 0
    (0 < kuramotoG6Weight x u v ↔ decide (0 < S) = true) ∧
    (kuramotoG6Weight x u v < 0 ↔ decide (S < 0) = true) ∧
    (kuramotoG6Weight x u v ≠ 0 ↔ decide (S ≠ 0) = true) :=
  sign_of_int_entry (by
    simpa [one_mul, mul_one] using
      kuramotoG6Weight_eq_product_cos (c := 1) hsin (fun i ↦ by simp [hcos i]) u v)

private lemma sign_of_product_cos {x : Fin 6 → ℝ} {c : ℝ} (hc : 0 < c) {s : Fin 6 → ℤ}
    (hsin : ∀ i : Fin 6, i ≠ 2 → i ≠ 5 → Real.sin (x i) = 0)
    (hcos : ∀ i : Fin 6, Real.cos (x i) = (s i : ℝ) * (if i = 2 ∨ i = 5 then c else 1))
    (u v : Fin 6) :
    let S := if u ≠ v ∧ v ≠ u + 3 then s u * s v else 0
    (0 < kuramotoG6Weight x u v ↔ decide (0 < S) = true) ∧
    (kuramotoG6Weight x u v < 0 ↔ decide (S < 0) = true) ∧
    (kuramotoG6Weight x u v ≠ 0 ↔ decide (S ≠ 0) = true) := by
  intro S; rw [kuramotoG6Weight_eq_product_cos hsin hcos u v]
  let f : ℝ := if u = 2 ∨ u = 5 ∨ v = 2 ∨ v = 5 then c else 1
  have hf : 0 < f := by dsimp [f]; split_ifs <;> linarith
  change (0 < (S : ℝ) * f ↔ decide (0 < S) = true) ∧
    ((S : ℝ) * f < 0 ↔ decide (S < 0) = true) ∧
    ((S : ℝ) * f ≠ 0 ↔ decide (S ≠ 0) = true)
  refine ⟨?_, ?_, ?_⟩
  · rw [mul_pos_iff_of_pos_right hf, Int.cast_pos, decide_eq_true_eq]
  · exact ⟨fun h ↦ decide_eq_true (Int.cast_lt_zero.mp (neg_of_mul_neg_left h hf.le)),
      fun h ↦ mul_neg_of_neg_of_pos (Int.cast_lt_zero.mpr (of_decide_eq_true h)) hf⟩
  · simp only [ne_eq, mul_eq_zero, hf.ne', or_false, Int.cast_eq_zero, decide_eq_true_eq]

private lemma sign_of_pm_pi_div_two {x : Fin 6 → ℝ} {s : Fin 6 → ℤ}
    (hcos0134 : ∀ i : Fin 6, i ≠ 2 → i ≠ 5 → Real.cos (x i) = (s i : ℝ))
    (hsin0134 : ∀ i : Fin 6, i ≠ 2 → i ≠ 5 → Real.sin (x i) = 0)
    (hcos25 : Real.cos (x 2) = 0 ∧ Real.cos (x 5) = 0) (hs25 : s 2 = 0 ∧ s 5 = 0)
    (u v : Fin 6) :
    let S := if u ≠ v ∧ v ≠ u + 3 then s u * s v else 0
    (0 < kuramotoG6Weight x u v ↔ decide (0 < S) = true) ∧
    (kuramotoG6Weight x u v < 0 ↔ decide (S < 0) = true) ∧
    (kuramotoG6Weight x u v ≠ 0 ↔ decide (S ≠ 0) = true) :=
  sign_of_int_entry (kuramotoG6Weight_pm_pi_div_two_entry hcos0134 hsin0134 hcos25 hs25 u v)

private lemma counts_congr_modTwoPiEq {x y : Fin 6 → ℝ} (hmod : ModTwoPiEq x y) :
    (SimpleGraph.posWeightGraph (kuramotoG6Weight x)
      (kuramotoG6Weight_symm x)).connectedComponentCount =
    (SimpleGraph.posWeightGraph (kuramotoG6Weight y)
      (kuramotoG6Weight_symm y)).connectedComponentCount ∧
    (SimpleGraph.negWeightGraph (kuramotoG6Weight x)
      (kuramotoG6Weight_symm x)).connectedComponentCount =
    (SimpleGraph.negWeightGraph (kuramotoG6Weight y)
      (kuramotoG6Weight_symm y)).connectedComponentCount ∧
    (SimpleGraph.supportGraph (kuramotoG6Weight x)
      (kuramotoG6Weight_symm x)).connectedComponentCount =
    (SimpleGraph.supportGraph (kuramotoG6Weight y)
      (kuramotoG6Weight_symm y)).connectedComponentCount ∧
    ((isLaplacianMap_kuramotoG6.isLaplacian_jacobianMatrix x).isHermitian).posEigenvalueCount =
    ((isLaplacianMap_kuramotoG6.isLaplacian_jacobianMatrix
      y).isHermitian).posEigenvalueCount := by
  have hw := kuramotoG6Weight_congr_modTwoPiEq hmod
  have hj : jacobianMatrix kuramotoG6 x = jacobianMatrix kuramotoG6 y := by
    rw [jacobianMatrix_kuramotoG6, jacobianMatrix_kuramotoG6, hw]
  refine ⟨by congr 1; simp [hw], by congr 1; simp [hw], by congr 1; simp [hw], ?_⟩
  congr 1

/-- Table 1, Row 2 (line 715): `(0, 0, π, 0, 0, 0)` has `(c(G_+), c(G_-), c(G)) = (2, 2, 1)`
and `1 ≤ n_+ ≤ 4`. -/
theorem table1_row2 :
    let x : Fin 6 → ℝ := ![0, 0, Real.pi, 0, 0, 0]
    let hw := kuramotoG6Weight_symm x
    let hJ := (isLaplacianMap_kuramotoG6.isLaplacian_jacobianMatrix x).isHermitian
    kuramotoG6 x = 0 ∧
    (SimpleGraph.posWeightGraph (kuramotoG6Weight x) hw).connectedComponentCount = 2 ∧
    (SimpleGraph.negWeightGraph (kuramotoG6Weight x) hw).connectedComponentCount = 2 ∧
    (SimpleGraph.supportGraph (kuramotoG6Weight x) hw).connectedComponentCount = 1 ∧
    1 ≤ hJ.posEigenvalueCount ∧ hJ.posEigenvalueCount ≤ 4 :=
  ⟨kuramotoG6_zero_pi_eq_zero Real.sin_zero Real.sin_pi Real.sin_zero Real.sin_zero,
   counts_of_intSign ![1, 1, -1, 1, 1, 1]
    (sign_of_zero_cos25 (fun i ↦ by fin_cases i <;> simp)
      (fun i _ _ ↦ by fin_cases i <;> simp))
    (![0, 0, 1, 0, 0, 0] : Fin 6 → Fin 2) ![0, 2] ![0, 0, 2, 1, 0, 0] (by decide)
    (![0, 0, 0, 0, 0, 1] : Fin 6 → Fin 2) ![0, 5] ![0, 2, 0, 2, 2, 5] (by decide)
    (fun _ ↦ (0 : Fin 1)) (fun _ ↦ 0) ![0, 0, 0, 1, 0, 0] (by decide)⟩

/-- Table 1, Row 3a (line 716): for `cos α ≠ 0` (in particular for `α ≠ 0, π, ±π/2`), both
`(0, 0, α, π, π, -α)` and `(0, 0, α, π, π, α + π)` are critical points with
`(c(G_+), c(G_-), c(G)) = (2, 1, 1)` and `1 ≤ n_+ ≤ 5`. -/
theorem table1_row3a (α : ℝ) (hcos : Real.cos α ≠ 0) :
    (let x : Fin 6 → ℝ := ![0, 0, α, Real.pi, Real.pi, -α]
     let hw := kuramotoG6Weight_symm x
     let hJ := (isLaplacianMap_kuramotoG6.isLaplacian_jacobianMatrix x).isHermitian
     kuramotoG6 x = 0 ∧
     (SimpleGraph.posWeightGraph (kuramotoG6Weight x) hw).connectedComponentCount = 2 ∧
     (SimpleGraph.negWeightGraph (kuramotoG6Weight x) hw).connectedComponentCount = 1 ∧
     (SimpleGraph.supportGraph (kuramotoG6Weight x) hw).connectedComponentCount = 1 ∧
     1 ≤ hJ.posEigenvalueCount ∧ hJ.posEigenvalueCount ≤ 5) ∧
    (let x : Fin 6 → ℝ := ![0, 0, α, Real.pi, Real.pi, α + Real.pi]
     let hw := kuramotoG6Weight_symm x
     let hJ := (isLaplacianMap_kuramotoG6.isLaplacian_jacobianMatrix x).isHermitian
     kuramotoG6 x = 0 ∧
     (SimpleGraph.posWeightGraph (kuramotoG6Weight x) hw).connectedComponentCount = 2 ∧
     (SimpleGraph.negWeightGraph (kuramotoG6Weight x) hw).connectedComponentCount = 1 ∧
     (SimpleGraph.supportGraph (kuramotoG6Weight x) hw).connectedComponentCount = 1 ∧
     1 ≤ hJ.posEigenvalueCount ∧ hJ.posEigenvalueCount ≤ 5) := by
  refine ⟨?_, ?_⟩
  · intro x hw hJ
    refine ⟨(kuramotoG6_eq_zero_on_pattern3_iff α Real.pi (-α)).mpr
      (Or.inl ⟨α, modTwoPiEq_refl _⟩), ?_⟩
    rcases lt_or_gt_of_ne hcos with hc | hc
    · simpa using counts_of_intSign ![1, 1, -1, -1, -1, -1]
        (sign_of_product_cos (by linarith : 0 < -Real.cos α)
          (fun i h2 h5 ↦ by fin_cases i <;> simp_all [x])
          (fun i ↦ by fin_cases i <;> simp [x, Real.cos_neg]))
        (![0, 0, 1, 1, 1, 1] : Fin 6 → Fin 2) ![0, 2] ![0, 0, 2, 2, 2, 3] (by decide)
        (fun _ ↦ (0 : Fin 1)) (fun _ ↦ 0) ![0, 2, 0, 1, 0, 0] (by decide)
        (fun _ ↦ (0 : Fin 1)) (fun _ ↦ 0) ![0, 0, 0, 1, 0, 0] (by decide)
    · simpa using counts_of_intSign ![1, 1, 1, -1, -1, 1]
        (sign_of_product_cos hc
          (fun i h2 h5 ↦ by fin_cases i <;> simp_all [x])
          (fun i ↦ by fin_cases i <;> simp [x, Real.cos_neg]))
        (![0, 0, 0, 1, 1, 0] : Fin 6 → Fin 2) ![0, 3] ![0, 0, 0, 3, 3, 0] (by decide)
        (fun _ ↦ (0 : Fin 1)) (fun _ ↦ 2) ![4, 3, 2, 2, 2, 3] (by decide)
        (fun _ ↦ (0 : Fin 1)) (fun _ ↦ 0) ![0, 0, 0, 1, 0, 0] (by decide)
  · intro x hw hJ
    refine ⟨(kuramotoG6_eq_zero_on_pattern3_iff α Real.pi (α + Real.pi)).mpr
      (Or.inr <| Or.inl ⟨α, modTwoPiEq_refl _⟩), ?_⟩
    rcases lt_or_gt_of_ne hcos with hc | hc
    · simpa using counts_of_intSign ![1, 1, -1, -1, -1, 1]
        (sign_of_product_cos (by linarith : 0 < -Real.cos α)
          (fun i h2 h5 ↦ by fin_cases i <;> simp_all [x])
          (fun i ↦ by fin_cases i <;> simp [x, Real.cos_add_pi]))
        (![0, 0, 1, 1, 1, 0] : Fin 6 → Fin 2) ![0, 2] ![0, 0, 2, 2, 2, 0] (by decide)
        (fun _ ↦ (0 : Fin 1)) (fun _ ↦ 0) ![0, 2, 0, 1, 0, 4] (by decide)
        (fun _ ↦ (0 : Fin 1)) (fun _ ↦ 0) ![0, 0, 0, 1, 0, 0] (by decide)
    · simpa using counts_of_intSign ![1, 1, 1, -1, -1, -1]
        (sign_of_product_cos hc
          (fun i h2 h5 ↦ by fin_cases i <;> simp_all [x])
          (fun i ↦ by fin_cases i <;> simp [x, Real.cos_add_pi]))
        (![0, 0, 0, 1, 1, 1] : Fin 6 → Fin 2) ![0, 3] ![0, 0, 0, 3, 3, 3] (by decide)
        (fun _ ↦ (0 : Fin 1)) (fun _ ↦ 0) ![0, 5, 4, 2, 0, 0] (by decide)
        (fun _ ↦ (0 : Fin 1)) (fun _ ↦ 0) ![0, 0, 0, 1, 0, 0] (by decide)

/-- Table 1, Row 3b (line 718): for `s ∈ {1, -1}`, both
`(0, 0, s * π/2, π, π, -s * π/2)` and `(0, 0, s * π/2, π, π, s * π/2 + π)` are critical
points with `(c(G_+), c(G_-), c(G)) = (4, 4, 3)` and `1 ≤ n_+ ≤ 2`. -/
theorem table1_row3b (s : ℝ) (hs : s = 1 ∨ s = -1) :
    (let x : Fin 6 → ℝ := ![0, 0, s * (Real.pi / 2), Real.pi, Real.pi, (-s) * (Real.pi / 2)]
     let hw := kuramotoG6Weight_symm x
     let hJ := (isLaplacianMap_kuramotoG6.isLaplacian_jacobianMatrix x).isHermitian
     kuramotoG6 x = 0 ∧
     (SimpleGraph.posWeightGraph (kuramotoG6Weight x) hw).connectedComponentCount = 4 ∧
     (SimpleGraph.negWeightGraph (kuramotoG6Weight x) hw).connectedComponentCount = 4 ∧
     (SimpleGraph.supportGraph (kuramotoG6Weight x) hw).connectedComponentCount = 3 ∧
     1 ≤ hJ.posEigenvalueCount ∧ hJ.posEigenvalueCount ≤ 2) ∧
    (let x : Fin 6 → ℝ :=
       ![0, 0, s * (Real.pi / 2), Real.pi, Real.pi, s * (Real.pi / 2) + Real.pi]
     let hw := kuramotoG6Weight_symm x
     let hJ := (isLaplacianMap_kuramotoG6.isLaplacian_jacobianMatrix x).isHermitian
     kuramotoG6 x = 0 ∧
     (SimpleGraph.posWeightGraph (kuramotoG6Weight x) hw).connectedComponentCount = 4 ∧
     (SimpleGraph.negWeightGraph (kuramotoG6Weight x) hw).connectedComponentCount = 4 ∧
     (SimpleGraph.supportGraph (kuramotoG6Weight x) hw).connectedComponentCount = 3 ∧
     1 ≤ hJ.posEigenvalueCount ∧ hJ.posEigenvalueCount ≤ 2) := by
  have helper : ∀ t₁ t₂ : ℝ, (t₁ = 1 ∨ t₁ = -1) → (t₂ = 1 ∨ t₂ = -1) →
      (let x : Fin 6 → ℝ := ![0, 0, t₁ * (Real.pi / 2), Real.pi, Real.pi, t₂ * (Real.pi / 2)]
       let hw := kuramotoG6Weight_symm x
       let hJ := (isLaplacianMap_kuramotoG6.isLaplacian_jacobianMatrix x).isHermitian
       (SimpleGraph.posWeightGraph (kuramotoG6Weight x) hw).connectedComponentCount = 4 ∧
       (SimpleGraph.negWeightGraph (kuramotoG6Weight x) hw).connectedComponentCount = 4 ∧
       (SimpleGraph.supportGraph (kuramotoG6Weight x) hw).connectedComponentCount = 3 ∧
       1 ≤ hJ.posEigenvalueCount ∧ hJ.posEigenvalueCount ≤ 2) := fun t₁ t₂ ht₁ ht₂ ↦ by
    have hc1 : Real.cos (t₁ * (Real.pi / 2)) = 0 := by rcases ht₁ with rfl | rfl <;> simp
    have hc2 : Real.cos (t₂ * (Real.pi / 2)) = 0 := by rcases ht₂ with rfl | rfl <;> simp
    have h := counts_of_intSign ![1, 1, 0, -1, -1, 0]
      (sign_of_pm_pi_div_two
        (x := ![0, 0, t₁ * (Real.pi / 2), Real.pi, Real.pi, t₂ * (Real.pi / 2)])
        (fun i h2 h5 ↦ by fin_cases i <;> simp_all)
        (fun i h2 h5 ↦ by fin_cases i <;> simp_all) ⟨hc1, hc2⟩ ⟨rfl, rfl⟩)
      (![0, 0, 1, 2, 2, 3] : Fin 6 → Fin 4) ![0, 2, 3, 5] ![0, 0, 2, 3, 3, 5] (by decide)
      (![0, 1, 2, 1, 0, 3] : Fin 6 → Fin 4) ![0, 1, 2, 5] ![0, 1, 2, 1, 0, 5] (by decide)
      (![0, 0, 1, 0, 0, 2] : Fin 6 → Fin 3) ![0, 2, 5] ![0, 0, 2, 1, 0, 5] (by decide)
    exact ⟨h.1, h.2.1, h.2.2.1, by omega, by omega⟩
  have hzero1 :
      kuramotoG6 ![0, 0, s * (Real.pi / 2), Real.pi, Real.pi, (-s) * (Real.pi / 2)] = 0 := by
    rw [show (-s) * (Real.pi / 2) = -(s * (Real.pi / 2)) from neg_mul s _]
    exact (kuramotoG6_eq_zero_on_pattern3_iff (s * (Real.pi / 2)) Real.pi
      (-(s * (Real.pi / 2)))).mpr (Or.inl ⟨s * (Real.pi / 2), modTwoPiEq_refl _⟩)
  have hs_neg : -s = 1 ∨ -s = -1 := by rcases hs with rfl | rfl <;> simp
  refine ⟨⟨hzero1, helper s (-s) hs hs_neg⟩, ?_⟩
  intro x hw hJ
  have hcrit : kuramotoG6 x = 0 :=
    (kuramotoG6_eq_zero_on_pattern3_iff (s * (Real.pi / 2)) Real.pi
      (s * (Real.pi / 2) + Real.pi)).mpr
      (Or.inr <| Or.inl ⟨s * (Real.pi / 2), modTwoPiEq_refl _⟩)
  have hmod : ModTwoPiEq x
      ![0, 0, s * (Real.pi / 2), Real.pi, Real.pi, (-s) * (Real.pi / 2)] := fun i ↦ by
    rcases hs with rfl | rfl <;> fin_cases i <;>
      [exact ⟨0, by simp [x]⟩; exact ⟨0, by simp [x]⟩; exact ⟨0, by simp [x]⟩;
       exact ⟨0, by simp [x]⟩; exact ⟨0, by simp [x]⟩; exact ⟨1, by simp [x]; ring⟩;
       exact ⟨0, by simp [x]⟩; exact ⟨0, by simp [x]⟩; exact ⟨0, by simp [x]⟩;
       exact ⟨0, by simp [x]⟩; exact ⟨0, by simp [x]⟩; exact ⟨0, by simp [x]; ring⟩]
  obtain ⟨hc1, hc2, hc3, hc4⟩ := counts_congr_modTwoPiEq hmod
  obtain ⟨r1, r2, r3, r4, r5⟩ := helper s (-s) hs hs_neg
  exact ⟨hcrit, hc1.trans r1, hc2.trans r2, hc3.trans r3, hc4.symm ▸ r4, hc4.symm ▸ r5⟩

/-- Table 1, Row 4a (line 720): for `cos α ≠ 0` (in particular for `α ≠ 0, π, ±π/2`),
(i) `(0, π, α, 0, π, α + π)` has `(c(G_+), c(G_-), c(G)) = (2, 1, 1)` and `1 ≤ n_+ ≤ 5`;
(ii) `(0, π, α, 0, π, -α)` has `c(G_+) = 3` (refining the printed `2`; see
`table1_row4a_erratum_counterexample`), `c(G_-) = 1`, `c(G) = 1`, giving `2 ≤ n_+ ≤ 5` (hence
`1 ≤ n_+ ≤ 5`). -/
theorem table1_row4a (α : ℝ) (hcos : Real.cos α ≠ 0) :
    (let x : Fin 6 → ℝ := ![0, Real.pi, α, 0, Real.pi, α + Real.pi]
     let hw := kuramotoG6Weight_symm x
     let hJ := (isLaplacianMap_kuramotoG6.isLaplacian_jacobianMatrix x).isHermitian
     kuramotoG6 x = 0 ∧
     (SimpleGraph.posWeightGraph (kuramotoG6Weight x) hw).connectedComponentCount = 2 ∧
     (SimpleGraph.negWeightGraph (kuramotoG6Weight x) hw).connectedComponentCount = 1 ∧
     (SimpleGraph.supportGraph (kuramotoG6Weight x) hw).connectedComponentCount = 1 ∧
     1 ≤ hJ.posEigenvalueCount ∧ hJ.posEigenvalueCount ≤ 5) ∧
    (let x : Fin 6 → ℝ := ![0, Real.pi, α, 0, Real.pi, -α]
     let hw := kuramotoG6Weight_symm x
     let hJ := (isLaplacianMap_kuramotoG6.isLaplacian_jacobianMatrix x).isHermitian
     kuramotoG6 x = 0 ∧
     (SimpleGraph.posWeightGraph (kuramotoG6Weight x) hw).connectedComponentCount = 3 ∧
     (SimpleGraph.negWeightGraph (kuramotoG6Weight x) hw).connectedComponentCount = 1 ∧
     (SimpleGraph.supportGraph (kuramotoG6Weight x) hw).connectedComponentCount = 1 ∧
     2 ≤ hJ.posEigenvalueCount ∧ hJ.posEigenvalueCount ≤ 5) := by
  refine ⟨?_, ?_⟩
  · intro x hw hJ
    refine ⟨(kuramotoG6_eq_zero_on_pattern1_iff Real.pi α Real.pi (α + Real.pi)).mpr
      (Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨α, modTwoPiEq_refl _⟩), ?_⟩
    rcases lt_or_gt_of_ne hcos with hc | hc
    · simpa using counts_of_intSign ![1, -1, -1, 1, -1, 1]
        (sign_of_product_cos (by linarith : 0 < -Real.cos α)
          (fun i h2 h5 ↦ by fin_cases i <;> simp_all [x])
          (fun i ↦ by fin_cases i <;> simp [x, Real.cos_add_pi]))
        (![0, 1, 1, 0, 1, 0] : Fin 6 → Fin 2) ![0, 1] ![0, 1, 1, 5, 2, 0] (by decide)
        (fun _ ↦ (0 : Fin 1)) (fun _ ↦ 0) ![0, 0, 0, 1, 0, 1] (by decide)
        (fun _ ↦ (0 : Fin 1)) (fun _ ↦ 0) ![0, 0, 0, 1, 0, 0] (by decide)
    · simpa using counts_of_intSign ![1, -1, 1, 1, -1, -1]
        (sign_of_product_cos hc
          (fun i h2 h5 ↦ by fin_cases i <;> simp_all [x])
          (fun i ↦ by fin_cases i <;> simp [x, Real.cos_add_pi]))
        (![0, 1, 0, 0, 1, 1] : Fin 6 → Fin 2) ![0, 1] ![0, 1, 0, 2, 5, 1] (by decide)
        (fun _ ↦ (0 : Fin 1)) (fun _ ↦ 0) ![0, 0, 1, 1, 0, 0] (by decide)
        (fun _ ↦ (0 : Fin 1)) (fun _ ↦ 0) ![0, 0, 0, 1, 0, 0] (by decide)
  · intro x hw hJ
    refine ⟨(kuramotoG6_eq_zero_on_pattern1_iff Real.pi α Real.pi (-α)).mpr
      (Or.inr <| Or.inr <| Or.inl ⟨α, modTwoPiEq_refl _⟩), ?_⟩
    rcases lt_or_gt_of_ne hcos with hc | hc
    · simpa using counts_of_intSign ![1, -1, -1, 1, -1, -1]
        (sign_of_product_cos (by linarith : 0 < -Real.cos α)
          (fun i h2 h5 ↦ by fin_cases i <;> simp_all [x])
          (fun i ↦ by fin_cases i <;> simp [x, Real.cos_neg]))
        (![0, 1, 1, 2, 1, 1] : Fin 6 → Fin 3) ![0, 1, 3] ![0, 1, 1, 3, 2, 1] (by decide)
        (fun _ ↦ (0 : Fin 1)) (fun _ ↦ 0) ![0, 0, 0, 1, 0, 0] (by decide)
        (fun _ ↦ (0 : Fin 1)) (fun _ ↦ 0) ![0, 0, 0, 1, 0, 0] (by decide)
    · simpa using counts_of_intSign ![1, -1, 1, 1, -1, 1]
        (sign_of_product_cos hc
          (fun i h2 h5 ↦ by fin_cases i <;> simp_all [x])
          (fun i ↦ by fin_cases i <;> simp [x, Real.cos_neg]))
        (![0, 1, 0, 0, 2, 0] : Fin 6 → Fin 3) ![0, 1, 4] ![0, 1, 0, 2, 4, 0] (by decide)
        (fun _ ↦ (0 : Fin 1)) (fun _ ↦ 0) ![0, 0, 1, 1, 0, 1] (by decide)
        (fun _ ↦ (0 : Fin 1)) (fun _ ↦ 0) ![0, 0, 0, 1, 0, 0] (by decide)

/-- Concrete counterexample to `c(G_+) = 2` printed in Table 1 row 4a (line 720): at
`x = ![0, π, π/3, 0, π, -π/3]`, `kuramotoG6 x = 0` yet `c(G_+) = 3 ≠ 2`. -/
theorem table1_row4a_erratum_counterexample :
    let x : Fin 6 → ℝ := ![0, Real.pi, Real.pi / 3, 0, Real.pi, -(Real.pi / 3)]
    kuramotoG6 x = 0 ∧
    (SimpleGraph.posWeightGraph (kuramotoG6Weight x)
      (kuramotoG6Weight_symm x)).connectedComponentCount ≠ 2 := by
  have h := (table1_row4a (Real.pi / 3) (by simp [Real.cos_pi_div_three])).2
  exact ⟨h.1, by omega⟩

/-- Table 1, Row 4b (line 722): for `s ∈ {1, -1}`, both
`(0, π, s * π/2, 0, π, -s * π/2)` and `(0, π, s * π/2, 0, π, s * π/2 + π)` have
`(c(G_+), c(G_-), c(G)) = (6, 3, 3)` and exact positive-eigenvalue count `n_+ = 3`. -/
theorem table1_row4b (s : ℝ) (hs : s = 1 ∨ s = -1) :
    (let x : Fin 6 → ℝ := ![0, Real.pi, s * (Real.pi / 2), 0, Real.pi, (-s) * (Real.pi / 2)]
     let hw := kuramotoG6Weight_symm x
     let hJ := (isLaplacianMap_kuramotoG6.isLaplacian_jacobianMatrix x).isHermitian
     kuramotoG6 x = 0 ∧
     (SimpleGraph.posWeightGraph (kuramotoG6Weight x) hw).connectedComponentCount = 6 ∧
     (SimpleGraph.negWeightGraph (kuramotoG6Weight x) hw).connectedComponentCount = 3 ∧
     (SimpleGraph.supportGraph (kuramotoG6Weight x) hw).connectedComponentCount = 3 ∧
     hJ.posEigenvalueCount = 3) ∧
    (let x : Fin 6 → ℝ :=
       ![0, Real.pi, s * (Real.pi / 2), 0, Real.pi, s * (Real.pi / 2) + Real.pi]
     let hw := kuramotoG6Weight_symm x
     let hJ := (isLaplacianMap_kuramotoG6.isLaplacian_jacobianMatrix x).isHermitian
     kuramotoG6 x = 0 ∧
     (SimpleGraph.posWeightGraph (kuramotoG6Weight x) hw).connectedComponentCount = 6 ∧
     (SimpleGraph.negWeightGraph (kuramotoG6Weight x) hw).connectedComponentCount = 3 ∧
     (SimpleGraph.supportGraph (kuramotoG6Weight x) hw).connectedComponentCount = 3 ∧
     hJ.posEigenvalueCount = 3) := by
  have helper : ∀ t₁ t₂ : ℝ, (t₁ = 1 ∨ t₁ = -1) → (t₂ = 1 ∨ t₂ = -1) →
      (let x : Fin 6 → ℝ := ![0, Real.pi, t₁ * (Real.pi / 2), 0, Real.pi, t₂ * (Real.pi / 2)]
       let hw := kuramotoG6Weight_symm x
       let hJ := (isLaplacianMap_kuramotoG6.isLaplacian_jacobianMatrix x).isHermitian
       (SimpleGraph.posWeightGraph (kuramotoG6Weight x) hw).connectedComponentCount = 6 ∧
       (SimpleGraph.negWeightGraph (kuramotoG6Weight x) hw).connectedComponentCount = 3 ∧
       (SimpleGraph.supportGraph (kuramotoG6Weight x) hw).connectedComponentCount = 3 ∧
       hJ.posEigenvalueCount = 3) := fun t₁ t₂ ht₁ ht₂ ↦ by
    have hc1 : Real.cos (t₁ * (Real.pi / 2)) = 0 := by rcases ht₁ with rfl | rfl <;> simp
    have hc2 : Real.cos (t₂ * (Real.pi / 2)) = 0 := by rcases ht₂ with rfl | rfl <;> simp
    have h := counts_of_intSign ![1, -1, 0, 1, -1, 0]
      (sign_of_pm_pi_div_two
        (x := ![0, Real.pi, t₁ * (Real.pi / 2), 0, Real.pi, t₂ * (Real.pi / 2)])
        (fun i h2 h5 ↦ by fin_cases i <;> simp_all)
        (fun i h2 h5 ↦ by fin_cases i <;> simp_all) ⟨hc1, hc2⟩ ⟨rfl, rfl⟩)
      (![0, 1, 2, 3, 4, 5] : Fin 6 → Fin 6) ![0, 1, 2, 3, 4, 5] ![0, 1, 2, 3, 4, 5] (by decide)
      (![0, 0, 1, 0, 0, 2] : Fin 6 → Fin 3) ![0, 2, 5] ![0, 0, 2, 1, 0, 5] (by decide)
      (![0, 0, 1, 0, 0, 2] : Fin 6 → Fin 3) ![0, 2, 5] ![0, 0, 2, 1, 0, 5] (by decide)
    exact ⟨h.1, h.2.1, h.2.2.1, by omega⟩
  have hzero1 :
      kuramotoG6 ![0, Real.pi, s * (Real.pi / 2), 0, Real.pi, (-s) * (Real.pi / 2)] = 0 := by
    rw [show (-s) * (Real.pi / 2) = -(s * (Real.pi / 2)) from neg_mul s _]
    exact (kuramotoG6_eq_zero_on_pattern1_iff Real.pi (s * (Real.pi / 2)) Real.pi
      (-(s * (Real.pi / 2)))).mpr
      (Or.inr <| Or.inr <| Or.inl ⟨s * (Real.pi / 2), modTwoPiEq_refl _⟩)
  have hs_neg : -s = 1 ∨ -s = -1 := by rcases hs with rfl | rfl <;> simp
  refine ⟨⟨hzero1, helper s (-s) hs hs_neg⟩, ?_⟩
  intro x hw hJ
  have hcrit : kuramotoG6 x = 0 :=
    (kuramotoG6_eq_zero_on_pattern1_iff Real.pi (s * (Real.pi / 2)) Real.pi
      (s * (Real.pi / 2) + Real.pi)).mpr
      (Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨s * (Real.pi / 2), modTwoPiEq_refl _⟩)
  have hmod : ModTwoPiEq x
      ![0, Real.pi, s * (Real.pi / 2), 0, Real.pi, (-s) * (Real.pi / 2)] := fun i ↦ by
    rcases hs with rfl | rfl <;> fin_cases i <;>
      [exact ⟨0, by simp [x]⟩; exact ⟨0, by simp [x]⟩; exact ⟨0, by simp [x]⟩;
       exact ⟨0, by simp [x]⟩; exact ⟨0, by simp [x]⟩; exact ⟨1, by simp [x]; ring⟩;
       exact ⟨0, by simp [x]⟩; exact ⟨0, by simp [x]⟩; exact ⟨0, by simp [x]⟩;
       exact ⟨0, by simp [x]⟩; exact ⟨0, by simp [x]⟩; exact ⟨0, by simp [x]; ring⟩]
  obtain ⟨hc1, hc2, hc3, hc4⟩ := counts_congr_modTwoPiEq hmod
  obtain ⟨r1, r2, r3, r4⟩ := helper s (-s) hs hs_neg
  exact ⟨hcrit, hc1.trans r1, hc2.trans r2, hc3.trans r3, hc4.trans r4⟩

private lemma table1_zero_pi_bounds {x : Fin 6 → ℝ} (s : Fin 6 → ℤ)
    (hx : ∀ i : Fin 6, Real.cos (x i) = (s i : ℝ))
    (hsin : ∀ i : Fin 6, i ≠ 2 → i ≠ 5 → Real.sin (x i) = 0)
    (hzero : kuramotoG6 x = 0)
    {kPos kNeg kSup : ℕ}
    (colPos : Fin 6 → Fin kPos) (repPos : Fin kPos → Fin 6) (parPos : Fin 6 → Fin 6)
    (hPos : isSignPartB (fun u v ↦ decide (0 < if u ≠ v ∧ v ≠ u + 3 then s u * s v else 0))
      colPos repPos parPos = true)
    (colNeg : Fin 6 → Fin kNeg) (repNeg : Fin kNeg → Fin 6) (parNeg : Fin 6 → Fin 6)
    (hNeg : isSignPartB (fun u v ↦ decide ((if u ≠ v ∧ v ≠ u + 3 then s u * s v else 0) < 0))
      colNeg repNeg parNeg = true)
    (colSup : Fin 6 → Fin kSup) (repSup : Fin kSup → Fin 6) (parSup : Fin 6 → Fin 6)
    (hSup : isSignPartB (fun u v ↦ decide ((if u ≠ v ∧ v ≠ u + 3 then s u * s v else 0) ≠ 0))
      colSup repSup parSup = true) :
    let hw := kuramotoG6Weight_symm x
    let hJ := (isLaplacianMap_kuramotoG6.isLaplacian_jacobianMatrix x).isHermitian
    kuramotoG6 x = 0 ∧
    (SimpleGraph.posWeightGraph (kuramotoG6Weight x) hw).connectedComponentCount = kPos ∧
    (SimpleGraph.negWeightGraph (kuramotoG6Weight x) hw).connectedComponentCount = kNeg ∧
    (SimpleGraph.supportGraph (kuramotoG6Weight x) hw).connectedComponentCount = kSup ∧
    kPos - kSup ≤ hJ.posEigenvalueCount ∧ hJ.posEigenvalueCount ≤ 6 - kNeg :=
  ⟨hzero, counts_of_intSign s (sign_of_zero_cos25 hx hsin)
    colPos repPos parPos hPos colNeg repNeg parNeg hNeg colSup repSup parSup hSup⟩

/-- Critical-point and Bronski–DeVille inertia certificate for a configuration `x : Fin 6 → ℝ`
under `kuramotoG6`: `kuramotoG6 x = 0`, exact signed-component counts `(cPos, cNeg, cSup)`, and
positive-eigenvalue bounds `nLo ≤ n_+ ≤ nHi`. -/
def KuramotoG6InertiaCert (x : Fin 6 → ℝ) (cPos cNeg cSup nLo nHi : ℕ) : Prop :=
  let hw := kuramotoG6Weight_symm x
  let hJ := (isLaplacianMap_kuramotoG6.isLaplacian_jacobianMatrix x).isHermitian
  kuramotoG6 x = 0 ∧
  (SimpleGraph.posWeightGraph (kuramotoG6Weight x) hw).connectedComponentCount = cPos ∧
  (SimpleGraph.negWeightGraph (kuramotoG6Weight x) hw).connectedComponentCount = cNeg ∧
  (SimpleGraph.supportGraph (kuramotoG6Weight x) hw).connectedComponentCount = cSup ∧
  nLo ≤ hJ.posEigenvalueCount ∧ hJ.posEigenvalueCount ≤ nHi

@[simp]
theorem kuramotoG6InertiaCert_iff (x : Fin 6 → ℝ) (cPos cNeg cSup nLo nHi : ℕ) :
    KuramotoG6InertiaCert x cPos cNeg cSup nLo nHi ↔
      let hw := kuramotoG6Weight_symm x
      let hJ := (isLaplacianMap_kuramotoG6.isLaplacian_jacobianMatrix x).isHermitian
      kuramotoG6 x = 0 ∧
      (SimpleGraph.posWeightGraph (kuramotoG6Weight x) hw).connectedComponentCount = cPos ∧
      (SimpleGraph.negWeightGraph (kuramotoG6Weight x) hw).connectedComponentCount = cNeg ∧
      (SimpleGraph.supportGraph (kuramotoG6Weight x) hw).connectedComponentCount = cSup ∧
      nLo ≤ hJ.posEigenvalueCount ∧ hJ.posEigenvalueCount ≤ nHi :=
  Iff.rfl

/-- Table 1, Row 4c (line 724): `(0, π, π, 0, π, 0)` has `c(G_+) = 2`, `c(G_-) = 1` (refining
the printed `2`, since negative edges connect `{0, 3, 5}` and `{1, 2, 4}`), and `c(G) = 1`,
giving `1 ≤ n_+ ≤ 5`. -/
theorem table1_row4c :
    KuramotoG6InertiaCert ![0, Real.pi, Real.pi, 0, Real.pi, 0] 2 1 1 1 5 :=
  table1_zero_pi_bounds ![1, -1, -1, 1, -1, 1]
    (fun i ↦ by fin_cases i <;> simp) (fun i _ _ ↦ by fin_cases i <;> simp)
    (kuramotoG6_zero_pi_eq_zero Real.sin_pi Real.sin_pi Real.sin_pi Real.sin_zero)
    ![0, 1, 1, 0, 1, 0] ![0, 1] ![0, 1, 1, 5, 2, 0] (by decide)
    (fun _ ↦ 0) (fun _ ↦ 0) ![0, 0, 0, 1, 0, 1] (by decide)
    (fun _ ↦ 0) (fun _ ↦ 0) ![0, 0, 0, 1, 0, 0] (by decide)

/-- Counterexample to `c(G_-) = 2` printed in Table 1 row 4c (line 724): at
`x = ![0, π, π, 0, π, 0]`, `kuramotoG6 x = 0` yet `c(G_-) = 1 ≠ 2`. -/
theorem table1_row4c_erratum_counterexample :
    let x : Fin 6 → ℝ := ![0, Real.pi, Real.pi, 0, Real.pi, 0]
    kuramotoG6 x = 0 ∧
    (SimpleGraph.negWeightGraph (kuramotoG6Weight x)
      (kuramotoG6Weight_symm x)).connectedComponentCount ≠ 2 := by
  have h := (kuramotoG6InertiaCert_iff _ 2 1 1 1 5).mp table1_row4c
  have hneg := h.2.2.1
  exact ⟨h.1, by omega⟩

/-- Table 1, Row 5 (line 726): `(0, π, 0, 0, π, 0)` has `(c(G_+), c(G_-), c(G)) = (3, 1, 1)`
and `2 ≤ n_+ ≤ 5`. -/
theorem table1_row5 :
    KuramotoG6InertiaCert ![0, Real.pi, 0, 0, Real.pi, 0] 3 1 1 2 5 :=
  table1_zero_pi_bounds ![1, -1, 1, 1, -1, 1]
    (fun i ↦ by fin_cases i <;> simp) (fun i _ _ ↦ by fin_cases i <;> simp)
    (kuramotoG6_zero_pi_eq_zero Real.sin_pi Real.sin_zero Real.sin_pi Real.sin_zero)
    (![0, 1, 0, 0, 2, 0] : Fin 6 → Fin 3) ![0, 1, 4] ![0, 1, 0, 2, 4, 0] (by decide)
    (fun _ ↦ (0 : Fin 1)) (fun _ ↦ 0) ![0, 0, 1, 1, 0, 1] (by decide)
    (fun _ ↦ (0 : Fin 1)) (fun _ ↦ 0) ![0, 0, 0, 1, 0, 0] (by decide)

/-- Table 1, Row 6 (line 728): `(0, 0, 0, π, π, π)` has `(c(G_+), c(G_-), c(G)) = (2, 1, 1)`
and `1 ≤ n_+ ≤ 5`. -/
theorem table1_row6 :
    KuramotoG6InertiaCert ![0, 0, 0, Real.pi, Real.pi, Real.pi] 2 1 1 1 5 :=
  table1_zero_pi_bounds ![1, 1, 1, -1, -1, -1]
    (fun i ↦ by fin_cases i <;> simp) (fun i _ _ ↦ by fin_cases i <;> simp)
    (by ext i; rw [kuramotoG6_apply_eq_sum_offsets]; fin_cases i <;> simp)
    ![0, 0, 0, 1, 1, 1] ![0, 3] ![0, 0, 0, 3, 3, 3] (by decide)
    (fun _ ↦ 0) (fun _ ↦ 0) ![0, 5, 4, 2, 0, 0] (by decide)
    (fun _ ↦ 0) (fun _ ↦ 0) ![0, 0, 0, 1, 0, 0] (by decide)

/-- Table 1, Row 7 (line 730): `(0, 0, 0, π, π, 0)` has `(c(G_+), c(G_-), c(G)) = (2, 1, 1)`
and `1 ≤ n_+ ≤ 5`. -/
theorem table1_row7 :
    KuramotoG6InertiaCert ![0, 0, 0, Real.pi, Real.pi, 0] 2 1 1 1 5 :=
  table1_zero_pi_bounds ![1, 1, 1, -1, -1, 1]
    (fun i ↦ by fin_cases i <;> simp) (fun i _ _ ↦ by fin_cases i <;> simp)
    (by ext i; rw [kuramotoG6_apply_eq_sum_offsets]; fin_cases i <;> simp)
    ![0, 0, 0, 1, 1, 0] ![0, 3] ![0, 0, 0, 3, 3, 0] (by decide)
    (fun _ ↦ 0) (fun _ ↦ 2) ![4, 3, 2, 2, 2, 3] (by decide)
    (fun _ ↦ 0) (fun _ ↦ 0) ![0, 0, 0, 1, 0, 0] (by decide)

private lemma row8_weight_entry (u v : Fin 6) :
    kuramotoG6Weight
      ![0, 4 * Real.pi / 3, 2 * Real.pi / 3, 0, 4 * Real.pi / 3, 2 * Real.pi / 3] u v =
    ((if u ≠ v ∧ v ≠ u + 3 then (if u.val % 3 = v.val % 3 then (1 : ℤ) else -1) else 0 : ℤ) :
      ℝ) / 2 := by
  let x : Fin 6 → ℝ :=
    ![0, 4 * Real.pi / 3, 2 * Real.pi / 3, 0, 4 * Real.pi / 3, 2 * Real.pi / 3]
  have h43c : Real.cos (4 * Real.pi / 3) = -(1 / 2) := by
    rw [show (4 * Real.pi / 3 : ℝ) = Real.pi / 3 + Real.pi by ring, Real.cos_add_pi,
      Real.cos_pi_div_three]
  have h23c : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
    rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
  have h43s : Real.sin (4 * Real.pi / 3) = -(Real.sqrt 3 / 2) := by
    rw [show (4 * Real.pi / 3 : ℝ) = Real.pi / 3 + Real.pi by ring, Real.sin_add_pi,
      Real.sin_pi_div_three]
  have h23s : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_three]
  have hc (i : Fin 6) : Real.cos (x i) = if i.val % 3 = 0 then 1 else -(1 / 2) := by
    fin_cases i <;> simp [x, h43c, h23c]
  have hs (i : Fin 6) : Real.sin (x i) =
      if i.val % 3 = 0 then 0 else if i.val % 3 = 1 then -(Real.sqrt 3 / 2)
      else Real.sqrt 3 / 2 := by
    fin_cases i <;> simp [x, h43s, h23s]
  rw [kuramotoG6Weight_apply]
  by_cases hadj : (gnSimpleGraph 6).Adj u v
  · have h' := (gnSimpleGraph_six_adj_iff u v).mp hadj
    rw [ite_eq_left_iff.mpr fun h ↦ (h hadj).elim, ite_eq_left_iff.mpr fun h ↦ (h h').elim,
      Real.cos_sub, hc u, hc v, hs u, hs v]
    have hsq : Real.sqrt 3 / 2 * (Real.sqrt 3 / 2) = 3 / 4 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    have hnotmod : ∀ a b : Fin 6, (a ≠ b ∧ b ≠ a + 3) → ¬ (a.val % 3 = b.val % 3) := by decide
    have hmod : u.val % 3 < 3 ∧ v.val % 3 < 3 := ⟨Nat.mod_lt _ (by omega), Nat.mod_lt _ (by omega)⟩
    have hne := hnotmod u v h'
    rcases (by omega : u.val % 3 = 0 ∨ u.val % 3 = 1 ∨ u.val % 3 = 2) with hu | hu | hu <;>
        rcases (by omega : v.val % 3 = 0 ∨ v.val % 3 = 1 ∨ v.val % 3 = 2) with hv | hv | hv <;>
        simp only [hu, hv, OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat, ↓reduceIte, one_div, mul_ite,
          mul_one, mul_neg, ite_mul, one_mul, neg_mul, mul_zero, zero_mul, Int.reduceNeg,
          Int.cast_ite, Int.cast_one, Int.cast_neg]
    all_goals first | exact (hne (hu.trans hv.symm)).elim | norm_num [hsq]
  · have h' : ¬ (u ≠ v ∧ v ≠ u + 3) := fun h ↦ hadj ((gnSimpleGraph_six_adj_iff u v).mpr h)
    rw [ite_eq_right_iff.mpr fun h ↦ (hadj h).elim, ite_eq_right_iff.mpr fun h ↦ (h' h).elim]
    simp

/-- Table 1, Row 8 (line 732): `(0, 4π/3, 2π/3, 0, 4π/3, 2π/3)` has
`(c(G_+), c(G_-), c(G)) = (6, 1, 1)` and exact positive-eigenvalue count `n_+ = 5`. -/
theorem table1_row8 :
    let x : Fin 6 → ℝ :=
      ![0, 4 * Real.pi / 3, 2 * Real.pi / 3, 0, 4 * Real.pi / 3, 2 * Real.pi / 3]
    let hw := kuramotoG6Weight_symm x
    let hJ := (isLaplacianMap_kuramotoG6.isLaplacian_jacobianMatrix x).isHermitian
    kuramotoG6 x = 0 ∧
    (SimpleGraph.posWeightGraph (kuramotoG6Weight x) hw).connectedComponentCount = 6 ∧
    (SimpleGraph.negWeightGraph (kuramotoG6Weight x) hw).connectedComponentCount = 1 ∧
    (SimpleGraph.supportGraph (kuramotoG6Weight x) hw).connectedComponentCount = 1 ∧
    hJ.posEigenvalueCount = 5 := by
  intro x hw hJ
  have hcrit : kuramotoG6 x = 0 := by
    rw [kuramotoG6_eq_zero_on_pattern1_iff]
    iterate 15 right
    exact Or.inl (modTwoPiEq_refl _)
  let S : Fin 6 → Fin 6 → ℤ := fun u v ↦
    if u ≠ v ∧ v ≠ u + 3 then (if u.val % 3 = v.val % 3 then 1 else -1) else 0
  have hS : ∀ u v : Fin 6,
      (0 < kuramotoG6Weight x u v ↔ decide (0 < S u v) = true) ∧
      (kuramotoG6Weight x u v < 0 ↔ decide (S u v < 0) = true) ∧
      (kuramotoG6Weight x u v ≠ 0 ↔ decide (S u v ≠ 0) = true) := fun u v ↦ by
    rw [row8_weight_entry u v]
    refine ⟨?_, ?_, ?_⟩
    · rw [div_pos_iff_of_pos_right (by norm_num), Int.cast_pos, decide_eq_true_eq]
    · simp only [div_lt_iff₀ (by norm_num : (0 : ℝ) < 2), zero_mul, Int.cast_lt_zero,
        decide_eq_true_eq]; rfl
    · simp only [ne_eq, div_eq_zero_iff, OfNat.ofNat_ne_zero, or_false, Int.cast_eq_zero,
        decide_eq_true_eq]; rfl
  have hcts := count_of_isSignPart (fun u v ↦ (hS u v).1) (fun u v ↦ (hS u v).2.1)
    (fun u v ↦ (hS u v).2.2)
    (colPos := ![0, 1, 2, 3, 4, 5]) (repPos := ![0, 1, 2, 3, 4, 5]) (parPos := ![0, 1, 2, 3, 4, 5])
    (by decide)
    (colNeg := fun _ ↦ (0 : Fin 1)) (repNeg := fun _ ↦ 0) (parNeg := ![0, 0, 0, 1, 0, 0])
    (by decide)
    (colSup := fun _ ↦ (0 : Fin 1)) (repSup := fun _ ↦ 0) (parSup := ![0, 0, 0, 1, 0, 0])
    (by decide)
  have hbr := bronski_kuramotoG6_bounds x
  change _ ≤ hJ.posEigenvalueCount ∧ hJ.posEigenvalueCount ≤ _ at hbr
  rw [hcts.1, hcts.2.1, hcts.2.2] at hbr
  exact ⟨hcrit, hcts.1, hcts.2.1, hcts.2.2, by omega⟩

/-- Universal linear instability of all non-synchronous Table 1 equilibrium representatives
(line 703): every such critical point `x` satisfies `1 ≤ n_+(Jf(x))`, and therefore admits a
strictly positive eigenvalue `r > 0` with nonzero eigenvector `v`. -/
theorem table1_all_unstable :
    ∀ x : Fin 6 → ℝ,
      (x = ![0, 0, Real.pi, 0, 0, 0] ∨
       (∃ α : ℝ, Real.cos α ≠ 0 ∧
         (x = ![0, 0, α, Real.pi, Real.pi, -α] ∨
          x = ![0, 0, α, Real.pi, Real.pi, α + Real.pi] ∨
          x = ![0, Real.pi, α, 0, Real.pi, α + Real.pi] ∨
          x = ![0, Real.pi, α, 0, Real.pi, -α])) ∨
       (∃ s : ℝ, (s = 1 ∨ s = -1) ∧
         (x = ![0, 0, s * (Real.pi / 2), Real.pi, Real.pi, (-s) * (Real.pi / 2)] ∨
          x = ![0, 0, s * (Real.pi / 2), Real.pi, Real.pi, s * (Real.pi / 2) + Real.pi] ∨
          x = ![0, Real.pi, s * (Real.pi / 2), 0, Real.pi, (-s) * (Real.pi / 2)] ∨
          x = ![0, Real.pi, s * (Real.pi / 2), 0, Real.pi, s * (Real.pi / 2) + Real.pi])) ∨
       x = ![0, Real.pi, Real.pi, 0, Real.pi, 0] ∨
       x = ![0, Real.pi, 0, 0, Real.pi, 0] ∨
       x = ![0, 0, 0, Real.pi, Real.pi, Real.pi] ∨
       x = ![0, 0, 0, Real.pi, Real.pi, 0] ∨
       x = ![0, 4 * Real.pi / 3, 2 * Real.pi / 3, 0, 4 * Real.pi / 3, 2 * Real.pi / 3]) →
      kuramotoG6 x = 0 ∧
      1 ≤ ((isLaplacianMap_kuramotoG6.isLaplacian_jacobianMatrix
        x).isHermitian).posEigenvalueCount ∧
      ∃ r : ℝ, 0 < r ∧ ∃ v : Fin 6 → ℝ, v ≠ 0 ∧
        (jacobianMatrix kuramotoG6 x).mulVec v = r • v := by
  intro x hx
  have hdone : kuramotoG6 x = 0 ∧
      1 ≤ ((isLaplacianMap_kuramotoG6.isLaplacian_jacobianMatrix
        x).isHermitian).posEigenvalueCount := by
    rcases hx with rfl | ⟨α, hcos, rfl | rfl | rfl | rfl⟩ |
        ⟨s, hs, rfl | rfl | rfl | rfl⟩ | rfl | rfl | rfl | rfl | rfl
    · have h := table1_row2; exact ⟨h.1, h.2.2.2.2.1⟩
    · have h := (table1_row3a α hcos).1; exact ⟨h.1, h.2.2.2.2.1⟩
    · have h := (table1_row3a α hcos).2; exact ⟨h.1, h.2.2.2.2.1⟩
    · have h := (table1_row4a α hcos).1; exact ⟨h.1, h.2.2.2.2.1⟩
    · have h := (table1_row4a α hcos).2; exact ⟨h.1, by omega⟩
    · have h := (table1_row3b s hs).1; exact ⟨h.1, h.2.2.2.2.1⟩
    · have h := (table1_row3b s hs).2; exact ⟨h.1, h.2.2.2.2.1⟩
    · have h := (table1_row4b s hs).1; exact ⟨h.1, by omega⟩
    · have h := (table1_row4b s hs).2; exact ⟨h.1, by omega⟩
    · have h := (kuramotoG6InertiaCert_iff _ 2 1 1 1 5).mp table1_row4c; exact ⟨h.1, h.2.2.2.2.1⟩
    · have h := (kuramotoG6InertiaCert_iff _ 3 1 1 2 5).mp table1_row5
      exact ⟨h.1, le_trans (by decide : 1 ≤ 2) h.2.2.2.2.1⟩
    · have h := (kuramotoG6InertiaCert_iff _ 2 1 1 1 5).mp table1_row6; exact ⟨h.1, h.2.2.2.2.1⟩
    · have h := (kuramotoG6InertiaCert_iff _ 2 1 1 1 5).mp table1_row7; exact ⟨h.1, h.2.2.2.2.1⟩
    · have h := table1_row8; exact ⟨h.1, by omega⟩
  exact ⟨hdone.1, hdone.2, exists_pos_eigenpair_of_posEigenvalueCount_pos
    (isLaplacianMap_kuramotoG6.isLaplacian_jacobianMatrix x).isHermitian hdone.2⟩

end JacobianAndInstability

end Papers.arxiv_2308_09097
