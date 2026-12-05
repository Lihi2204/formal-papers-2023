module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marios Papachristou, M. Amin Rahimian,
   "Differentially Private Distributed Estimation and Learning", arXiv:2306.15865 (v1),
   https://arxiv.org/abs/2306.15865v1, DOI: https://doi.org/10.1080/24725854.2024.2337068.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_15865.Defs
public import PaperLib.LinearAlgebra.Matrix.Substochastic

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths

/-!
# Dynamic and Directed Networks

This module formalizes Appendix C.1 (Dynamic Networks, Proposition C.1) and Appendix C.2
(Directed Networks) of Marios Papachristou and M. Amin Rahimian, *Differentially Private
Distributed Estimation and Learning* (`arXiv:2306.15865v1`), together with genuine
counterexamples and repaired convergence theorems proved under standard Lean axioms.
(Proposition C.2 lives in `Papers/arxiv_2306_15865/DynamicOnlineLearning.lean`.)

## Main declarations

- `Papers.arxiv_2306_15865.timeVaryingMVUE`,
  `Papers.arxiv_2306_15865.GraphSequenceBConnected`: time-varying MVUE consensus dynamics
  and $B$-step uniform connectivity of dynamic graph sequences.
- `Papers.arxiv_2306_15865.erratum_propC1_no_isolated_disconnected`,
  `Papers.arxiv_2306_15865.erratum_propC1_private_noise_offset`: counterexamples showing
  Proposition C.1 fails when $G_t$ is disconnected without isolated nodes or when private noise
  has nonzero network sum.
- `Papers.arxiv_2306_15865.modifiedMHMatrix_energy_dissipation`,
  `Papers.arxiv_2306_15865.modifiedMHMatrix_step_sq_le_energy_dissipation`,
  `Papers.arxiv_2306_15865.dynamic_mvue_connected_contraction`,
  `Papers.arxiv_2306_15865.dynamic_mvue_B_connected_contraction`,
  `Papers.arxiv_2306_15865.dynamic_mvue_finite_time_convergence`,
  `Papers.arxiv_2306_15865.dynamic_mvue_finite_time_witness`: energy dissipation bounds,
  geometric $B$-block contraction, explicit finite-time consensus convergence, and a concrete
  non-vacuous convergence witness.
- `Papers.arxiv_2306_15865.directed_mvue_tendsto_stationary`,
  `Papers.arxiv_2306_15865.directed_private_mvue_tendsto_stationary`,
  `Papers.arxiv_2306_15865.directed_mvue_variance_ge_uniform`,
  `Papers.arxiv_2306_15865.erratum_directed_left_vs_right_eigenvector`: convergence to the
  stationary weighted average on primitive irreducible directed networks, strict variance loss for
  non-uniform stationary weights, and left-vs-right eigenvector witness.

## Source correspondence

From `linear_updates.tex` (`arXiv:2306.15865v1`):

- Appendix `\label{app:extensions-dynamic}` (lines 890--912): dynamic MVUE with modified
  Metropolis--Hastings weights (Proposition C.1; Proposition C.2 and
  `\label{supp:eq:time_varying}` live in `Papers/arxiv_2306_15865/DynamicOnlineLearning.lean`).
- Appendix `\label{app:extensions-directed}` (lines 935--938): directed-network stationary limit,
  suboptimal variance, and stationary eigenvector equation.

## Formalization Notes

- Proposition C.1 (`\label{app:extensions-dynamic}`, lines 906--912) omits connectivity and
  zero-mean-noise hypotheses: having no isolated nodes allows disconnected components to freeze at
  distinct averages (`erratum_propC1_no_isolated_disconnected`), and nonzero-sum noise shifts the
  limit away from $\hat{m}_\theta$ (`erratum_propC1_private_noise_offset`). Repaired under
  `GraphSequenceBConnected` in `dynamic_mvue_finite_time_convergence`.
- Appendix `\label{app:extensions-directed}` (line 937) writes $A \mathbf{q}_1 = \mathbf{q}_1$
  instead of $\mathbf{q}_1^\top A = \mathbf{q}_1^\top$
  (`erratum_directed_left_vs_right_eigenvector`).
-/

public section

namespace Papers.arxiv_2306_15865

open Filter MeasureTheory ProbabilityTheory Matrix SimpleGraph
open scoped Topology

/-! ### Appendix C.1: Dynamic MVUE and Proposition C.1 Errata & Repair -/

/-- Time-varying distributed MVUE consensus dynamics $x_0 \in \mathbb{R}^n$ and
$x_{t+1} = A(t+1) x_t$. -/
def timeVaryingMVUE {n : ℕ} (A : ℕ → Matrix (Fin n) (Fin n) ℝ) (x₀ : Fin n → ℝ) :
    ℕ → Fin n → ℝ
  | 0 => x₀
  | t + 1 => A (t + 1) *ᵥ timeVaryingMVUE A x₀ t

lemma timeVaryingMVUE_def {n : ℕ} (A : ℕ → Matrix (Fin n) (Fin n) ℝ) (x₀ : Fin n → ℝ) :
    timeVaryingMVUE A x₀ = fun t ↦
      match t with
      | 0 => x₀
      | k + 1 => A (k + 1) *ᵥ timeVaryingMVUE A x₀ k := by
  funext t; cases t <;> rfl

@[simp] lemma timeVaryingMVUE_zero {n : ℕ} (A : ℕ → Matrix (Fin n) (Fin n) ℝ) (x₀ : Fin n → ℝ) :
    timeVaryingMVUE A x₀ 0 = x₀ := by rfl

@[simp] lemma timeVaryingMVUE_succ {n : ℕ} (A : ℕ → Matrix (Fin n) (Fin n) ℝ) (x₀ : Fin n → ℝ)
    (t : ℕ) :
    timeVaryingMVUE A x₀ (t + 1) = A (t + 1) *ᵥ timeVaryingMVUE A x₀ t := by rfl

/-- Conservation of total belief sum along `timeVaryingMVUE` whenever every mixing matrix is
column-stochastic (`1 ᵥ* A (k + 1) = 1`). -/
theorem sum_timeVaryingMVUE {n : ℕ} {A : ℕ → Matrix (Fin n) (Fin n) ℝ}
    (hcol : ∀ k : ℕ, 1 ᵥ* A (k + 1) = 1) (x₀ : Fin n → ℝ) (t : ℕ) :
    ∑ i : Fin n, timeVaryingMVUE A x₀ t i = ∑ i : Fin n, x₀ i := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [timeVaryingMVUE_succ]
    calc
      ∑ i : Fin n, (A (t + 1) *ᵥ timeVaryingMVUE A x₀ t) i
          = 1 ⬝ᵥ (A (t + 1) *ᵥ timeVaryingMVUE A x₀ t) := by simp [dotProduct]
      _ = (1 ᵥ* A (t + 1)) ⬝ᵥ timeVaryingMVUE A x₀ t := dotProduct_mulVec 1 (A (t + 1)) _
      _ = 1 ⬝ᵥ timeVaryingMVUE A x₀ t := by rw [hcol t]
      _ = ∑ i : Fin n, timeVaryingMVUE A x₀ t i := by simp [dotProduct]
      _ = ∑ i : Fin n, x₀ i := ih

/-- Two-edge matching graph on `Fin 4` with edges `0 ~ 1` and `2 ~ 3` (no isolated vertices, yet
disconnected). -/
private def matchingFinFour : SimpleGraph (Fin 4) where
  Adj i j := (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2)
  symm := ⟨fun _ _ h ↦ by rcases h with h | h | h | h <;> simp [h]⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> simp at h⟩

private instance : DecidableRel matchingFinFour.Adj := fun i j ↦ inferInstanceAs
  (Decidable ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2)))

private lemma matchingFinFour_neighborFinset (i : Fin 4) :
    matchingFinFour.neighborFinset i =
      match i with
      | 0 => {1}
      | 1 => {0}
      | 2 => {3}
      | 3 => {2} := by
  ext j
  rw [SimpleGraph.mem_neighborFinset]
  fin_cases i <;> fin_cases j <;> simp [matchingFinFour]

private lemma matchingFinFour_degree (i : Fin 4) : matchingFinFour.degree i = 1 := by
  rw [← matchingFinFour.card_neighborFinset_eq_degree, matchingFinFour_neighborFinset]
  fin_cases i <;> simp

private lemma matchingFinFour_timeVaryingMVUE_eq (t : ℕ) :
    timeVaryingMVUE (fun _ ↦ modifiedMHMatrix matchingFinFour) ![1, 1, -1, -1] t =
      ![1, 1, -1, -1] := by
  have hfix : modifiedMHMatrix matchingFinFour *ᵥ ![1, 1, -1, -1] = ![1, 1, -1, -1] := by
    ext i
    rw [mulVec_eq_diag_add_sum_neighborFinset
      (isGraphCompatible_modifiedMHMatrix matchingFinFour), matchingFinFour_neighborFinset i]
    fin_cases i
    · have hadj : matchingFinFour.Adj 0 1 := by simp [matchingFinFour]
      simp [modifiedMHMatrix_diag, modifiedMHMatrix_of_adj hadj, matchingFinFour_neighborFinset,
        matchingFinFour_degree]
    · have hadj : matchingFinFour.Adj 1 0 := by simp [matchingFinFour]
      simp [modifiedMHMatrix_diag, modifiedMHMatrix_of_adj hadj, matchingFinFour_neighborFinset,
        matchingFinFour_degree]
    · have hadj : matchingFinFour.Adj 2 3 := by simp [matchingFinFour]
      simp [modifiedMHMatrix_diag, modifiedMHMatrix_of_adj hadj, matchingFinFour_neighborFinset,
        matchingFinFour_degree]; norm_num
    · have hadj : matchingFinFour.Adj 3 2 := by simp [matchingFinFour]
      simp [modifiedMHMatrix_diag, modifiedMHMatrix_of_adj hadj, matchingFinFour_neighborFinset,
        matchingFinFour_degree]; norm_num
  induction t with
  | zero => rfl
  | succ t ih => rw [timeVaryingMVUE_succ, ih, hfix]

/-- **Erratum counterexample for Proposition C.1 (disconnected graph without isolated nodes)**:
on `n = 4` with the 2-edge matching `0 ~ 1, 2 ~ 3` (every vertex has degree `1 > 0` for all `t`)
and balanced initial vector `x₀ = ![1, 1, -1, -1]` (`centralizedMVUE id x₀ = 0`), the modified
Metropolis--Hastings trajectory remains stuck at `x₀` forever with constant consensus error
`2`. -/
theorem erratum_propC1_no_isolated_disconnected :
    ∃ (G : SimpleGraph (Fin 4)) (_ : DecidableRel G.Adj) (x₀ : Fin 4 → ℝ),
      (∀ i : Fin 4, G.degree i = 1) ∧
      centralizedMVUE id x₀ = 0 ∧
      (∀ t : ℕ, timeVaryingMVUE (fun _ ↦ modifiedMHMatrix G) x₀ t = x₀) ∧
      (∀ t : ℕ,
        ‖toEuclid (timeVaryingMVUE (fun _ ↦ modifiedMHMatrix G) x₀ t) -
          consensusVec 4 (centralizedMVUE id x₀)‖ = 2) ∧
      (∀ t : ℕ, ∀ i : Fin 4,
        |timeVaryingMVUE (fun _ ↦ modifiedMHMatrix G) x₀ t i - centralizedMVUE id x₀| = 1) := by
  have hcm : centralizedMVUE id (![1, 1, -1, -1] : Fin 4 → ℝ) = 0 := by
    simp [centralizedMVUE_def, Fin.sum_univ_four]
  refine ⟨matchingFinFour, inferInstance, ![1, 1, -1, -1], matchingFinFour_degree, hcm,
    matchingFinFour_timeVaryingMVUE_eq, fun t ↦ ?_, fun t i ↦ ?_⟩
  · rw [matchingFinFour_timeVaryingMVUE_eq, hcm, consensusVec_eq_toEuclid, ← toEuclid_sub]
    have hsq : ‖toEuclid ((![1, 1, -1, -1] : Fin 4 → ℝ) - fun _ ↦ 0)‖ ^ 2 = (2 : ℝ) ^ 2 := by
      rw [norm_toEuclid_sq]
      simp [Fin.sum_univ_four]
      norm_num
    nlinarith [norm_nonneg (toEuclid ((![1, 1, -1, -1] : Fin 4 → ℝ) - fun _ ↦ (0 : ℝ)))]
  · rw [matchingFinFour_timeVaryingMVUE_eq, hcm, sub_zero]
    fin_cases i <;> norm_num

/-- **Erratum counterexample for Proposition C.1 (nonzero private noise average)**: even on the
connected complete graph `K_2`, adding private noise `d = ![1, 1]` shifts the stationary limit of
the modified Metropolis--Hastings MVUE trajectory to
`centralizedMVUE ξ s + 1 ≠ centralizedMVUE ξ s`. -/
theorem erratum_propC1_private_noise_offset {S : Type*} (ξ : S → ℝ) (s : Fin 2 → S) :
    (⊤ : SimpleGraph (Fin 2)).Connected ∧
      let d : Fin 2 → ℝ := ![1, 1]
      let G : SimpleGraph (Fin 2) := ⊤
      (∀ t ≥ 1, timeVaryingMVUE (fun _ ↦ modifiedMHMatrix G) (statVec ξ s + d) t =
        fun _ ↦ centralizedMVUE ξ s + 1) ∧
      Tendsto (fun t ↦ timeVaryingMVUE (fun _ ↦ modifiedMHMatrix G) (statVec ξ s + d) t)
        atTop (𝓝 (fun _ ↦ centralizedMVUE ξ s + 1)) ∧
      (∀ t ≥ 1,
        ‖toEuclid (timeVaryingMVUE (fun _ ↦ modifiedMHMatrix G) (statVec ξ s + d) t) -
          consensusVec 2 (centralizedMVUE ξ s)‖ = Real.sqrt 2) := by
  have hconn : (⊤ : SimpleGraph (Fin 2)).Connected :=
    (SimpleGraph.connected_iff_exists_forall_reachable (G := (⊤ : SimpleGraph (Fin 2)))).mpr
      ⟨0, fun w ↦ by
        fin_cases w
        · exact SimpleGraph.Reachable.refl 0
        · exact SimpleGraph.Adj.reachable (by simp)⟩
  refine ⟨hconn, ?_⟩
  dsimp only
  have hdeg : ∀ i : Fin 2, (⊤ : SimpleGraph (Fin 2)).degree i = 1 := fun i ↦ by
    rw [← (⊤ : SimpleGraph (Fin 2)).card_neighborFinset_eq_degree]
    fin_cases i
    · have : (⊤ : SimpleGraph (Fin 2)).neighborFinset 0 = {1} := by ext j; fin_cases j <;> simp
      simp [this]
    · have : (⊤ : SimpleGraph (Fin 2)).neighborFinset 1 = {0} := by ext j; fin_cases j <;> simp
      simp [this]
  have hstep1 : modifiedMHMatrix (⊤ : SimpleGraph (Fin 2)) *ᵥ (statVec ξ s + ![1, 1]) =
      fun _ ↦ centralizedMVUE ξ s + 1 := by
    ext i
    rw [mulVec_eq_diag_add_sum_neighborFinset
      (isGraphCompatible_modifiedMHMatrix (⊤ : SimpleGraph (Fin 2)))]
    fin_cases i
    · have hnbr : (⊤ : SimpleGraph (Fin 2)).neighborFinset 0 = {1} := by
        ext j; fin_cases j <;> simp
      simp [hnbr, modifiedMHMatrix_diag, modifiedMHMatrix_of_adj, hdeg, centralizedMVUE_def,
        Fin.sum_univ_two]
      ring
    · have hnbr : (⊤ : SimpleGraph (Fin 2)).neighborFinset 1 = {0} := by
        ext j; fin_cases j <;> simp
      simp [hnbr, modifiedMHMatrix_diag, modifiedMHMatrix_of_adj, hdeg, centralizedMVUE_def,
        Fin.sum_univ_two]
      ring
  have hconst : modifiedMHMatrix (⊤ : SimpleGraph (Fin 2)) *ᵥ (fun _ ↦ centralizedMVUE ξ s + 1) =
      fun _ ↦ centralizedMVUE ξ s + 1 := by
    have hrow := sum_row_of_mem_doublyStochastic
      (modifiedMHMatrix_mem_doublyStochastic (⊤ : SimpleGraph (Fin 2)))
    ext i; simp [Matrix.mulVec, dotProduct, ← Finset.sum_mul, hrow i]
  have heq : ∀ t ≥ 1,
      timeVaryingMVUE (fun _ ↦ modifiedMHMatrix (⊤ : SimpleGraph (Fin 2)))
        (statVec ξ s + ![1, 1]) t = fun _ ↦ centralizedMVUE ξ s + 1 := by
    intro t ht
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
    induction k with
    | zero => simpa using hstep1
    | succ k ih =>
      rw [Nat.add_assoc, timeVaryingMVUE_succ, ih (by omega), hconst]
  refine ⟨heq, ?_, fun t ht ↦ ?_⟩
  · exact tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨1, fun t ht ↦ (heq t ht).symm⟩)
  · rw [heq t ht, consensusVec_eq_toEuclid, ← toEuclid_sub, norm_toEuclid]
    simp

/-- Uniform $B$-step connectivity of a graph sequence `G : ℕ → SimpleGraph (Fin n)`:
`1 ≤ B` and over every block `[m*B + 1, (m+1)*B]` of length `B`, the union graph is connected. -/
def GraphSequenceBConnected {n : ℕ} (G : ℕ → SimpleGraph (Fin n)) (B : ℕ) : Prop :=
  1 ≤ B ∧ ∀ m : ℕ, (⨆ r ∈ Finset.Ico (m * B + 1) ((m + 1) * B + 1), G r).Connected

lemma graphSequenceBConnected_def {n : ℕ} (G : ℕ → SimpleGraph (Fin n)) (B : ℕ) :
    GraphSequenceBConnected G B =
      (1 ≤ B ∧ ∀ m : ℕ, (⨆ r ∈ Finset.Ico (m * B + 1) ((m + 1) * B + 1), G r).Connected) := by
  rfl

@[simp] lemma graphSequenceBConnected_iff {n : ℕ} {G : ℕ → SimpleGraph (Fin n)} {B : ℕ} :
    GraphSequenceBConnected G B ↔
      1 ≤ B ∧ ∀ m : ℕ, (⨆ r ∈ Finset.Ico (m * B + 1) ((m + 1) * B + 1), G r).Connected := by
  rfl

/-- For `B = 1`, `GraphSequenceBConnected G 1` holds iff `G (t + 1)` is connected at every
step. -/
theorem graphSequenceBConnected_one_iff {n : ℕ} {G : ℕ → SimpleGraph (Fin n)} :
    GraphSequenceBConnected G 1 ↔ ∀ t : ℕ, (G (t + 1)).Connected := by
  simp only [graphSequenceBConnected_iff, le_refl, true_and, mul_one]
  refine ⟨fun h t ↦ ?_, fun h m ↦ ?_⟩
  · have hEq : (⨆ r ∈ Finset.Ico (t + 1) (t + 2), G r) = G (t + 1) := by
      ext u v
      simp only [SimpleGraph.iSup_adj, Finset.mem_Ico]
      exact ⟨fun ⟨r, hr, hadj⟩ ↦ by
        have : r = t + 1 := by omega
        subst this; exact hadj,
        fun hadj ↦ ⟨t + 1, by omega, hadj⟩⟩
    exact hEq ▸ h t
  · have hEq : (⨆ r ∈ Finset.Ico (m + 1) (m + 1 + 1), G r) = G (m + 1) := by
      ext u v
      simp only [SimpleGraph.iSup_adj, Finset.mem_Ico]
      exact ⟨fun ⟨r, hr, hadj⟩ ↦ by
        have : r = m + 1 := by omega
        subst this; exact hadj,
        fun hadj ↦ ⟨m + 1, by omega, hadj⟩⟩
    exact hEq ▸ h m

/-- Exact quadratic-form energy dissipation identity for any doubly stochastic matrix `A`:
`‖toEuclid y‖^2 - ‖toEuclid (A *ᵥ y)‖^2 = (1 / 2) * ∑ i, ∑ j, (Aᵀ * A) i j * (y i - y j)^2`. -/
theorem norm_toEuclid_sq_sub_mulVec {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hDS : A ∈ doublyStochastic ℝ (Fin n)) (y : Fin n → ℝ) :
    ‖toEuclid y‖ ^ 2 - ‖toEuclid (A *ᵥ y)‖ ^ 2 =
      (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, (Aᵀ * A) i j * (y i - y j) ^ 2 := by
  have hcolW : ∀ j : Fin n, ∑ i : Fin n, (Aᵀ * A) i j = 1 := by
    intro j
    calc
      ∑ i : Fin n, (Aᵀ * A) i j
          = ∑ i : Fin n, ∑ k : Fin n, A k i * A k j := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp [Matrix.mul_apply, Matrix.transpose_apply]
      _ = ∑ k : Fin n, (∑ i : Fin n, A k i) * A k j := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun k _ ↦ by rw [← Finset.sum_mul]
      _ = ∑ k : Fin n, A k j := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [sum_row_of_mem_doublyStochastic hDS k, one_mul]
      _ = 1 := sum_col_of_mem_doublyStochastic hDS j
  have hrowW : ∀ i : Fin n, ∑ j : Fin n, (Aᵀ * A) i j = 1 := by
    intro i
    calc
      ∑ j : Fin n, (Aᵀ * A) i j
          = ∑ j : Fin n, (Aᵀ * A) j i := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp [Matrix.mul_apply, Matrix.transpose_apply, mul_comm]
      _ = 1 := hcolW i
  have hsq : ∑ i : Fin n, ∑ j : Fin n, (Aᵀ * A) i j * (y i - y j) ^ 2 =
      2 * ∑ i : Fin n, (y i) ^ 2 - 2 * ∑ k : Fin n, ((A *ᵥ y) k) ^ 2 := by
    have hsplit : ∑ i : Fin n, ∑ j : Fin n, (Aᵀ * A) i j * (y i - y j) ^ 2 =
        ∑ i : Fin n, ∑ j : Fin n,
          ((Aᵀ * A) i j * (y i) ^ 2 + (Aᵀ * A) i j * (y j) ^ 2 -
            2 * ((Aᵀ * A) i j * y i * y j)) := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsplit]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have h1 : ∑ i : Fin n, ∑ j : Fin n, (Aᵀ * A) i j * (y i) ^ 2 = ∑ i : Fin n, (y i) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_mul, hrowW i, one_mul]
    have h2 : ∑ i : Fin n, ∑ j : Fin n, (Aᵀ * A) i j * (y j) ^ 2 = ∑ j : Fin n, (y j) ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_mul, hcolW j, one_mul]
    have h3 : ∑ i : Fin n, ∑ j : Fin n, 2 * ((Aᵀ * A) i j * y i * y j) =
        2 * ∑ k : Fin n, ((A *ᵥ y) k) ^ 2 := by
      simp_rw [← Finset.mul_sum]
      congr 1
      calc
        ∑ i : Fin n, ∑ j : Fin n, (Aᵀ * A) i j * y i * y j
            = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, (A k i * y i) * (A k j * y j) := by
              refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
              simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
              exact Finset.sum_congr rfl fun k _ ↦ by ring
        _ = ∑ i : Fin n, ∑ k : Fin n, ∑ j : Fin n, (A k i * y i) * (A k j * y j) :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n, (A k i * y i) * (A k j * y j) :=
              Finset.sum_comm
        _ = ∑ k : Fin n, (∑ i : Fin n, A k i * y i) * (∑ j : Fin n, A k j * y j) :=
              Finset.sum_congr rfl fun k _ ↦ by simp_rw [Finset.sum_mul, Finset.mul_sum]
        _ = ∑ k : Fin n, ((A *ᵥ y) k) ^ 2 := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              simp [Matrix.mulVec, dotProduct, sq]
    rw [h1, h2, h3]; ring
  rw [norm_toEuclid_sq, norm_toEuclid_sq, hsq]; ring

/-- Every doubly stochastic matrix is nonexpansive in Euclidean norm. -/
theorem norm_toEuclid_mulVec_le {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hDS : A ∈ doublyStochastic ℝ (Fin n)) (y : Fin n → ℝ) :
    ‖toEuclid (A *ᵥ y)‖ ≤ ‖toEuclid y‖ := by
  have hnonneg : 0 ≤ (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, (Aᵀ * A) i j * (y i - y j) ^ 2 := by
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_)
    have hW : 0 ≤ (Aᵀ * A) i j := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      exact Finset.sum_nonneg fun k _ ↦
        mul_nonneg (nonneg_of_mem_doublyStochastic hDS) (nonneg_of_mem_doublyStochastic hDS)
    exact mul_nonneg hW (sq_nonneg _)
  have hsq : ‖toEuclid (A *ᵥ y)‖ ^ 2 ≤ ‖toEuclid y‖ ^ 2 := by
    linarith [norm_toEuclid_sq_sub_mulVec hDS y]
  nlinarith [norm_nonneg (toEuclid (A *ᵥ y)), norm_nonneg (toEuclid y)]

/-- Exact lower bound on one-step energy dissipation for the modified Metropolis--Hastings
matrix `modifiedMHMatrix G`. -/
theorem modifiedMHMatrix_energy_dissipation {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (y : Fin n → ℝ) :
    (1 / (4 * (n : ℝ))) * ∑ i : Fin n, ∑ j ∈ G.neighborFinset i, (y i - y j) ^ 2 ≤
      ‖toEuclid y‖ ^ 2 - ‖toEuclid (modifiedMHMatrix G *ᵥ y)‖ ^ 2 := by
  let A := modifiedMHMatrix G
  have hDS : A ∈ doublyStochastic ℝ (Fin n) := modifiedMHMatrix_mem_doublyStochastic G
  have hW_nn : ∀ i j : Fin n, 0 ≤ (Aᵀ * A) i j := fun i j ↦ by
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.sum_nonneg fun k _ ↦
      mul_nonneg (nonneg_of_mem_doublyStochastic hDS) (nonneg_of_mem_doublyStochastic hDS)
  rw [norm_toEuclid_sq_sub_mulVec hDS y]
  have hsub : ∑ i : Fin n, ∑ j ∈ G.neighborFinset i, (1 / (2 * (n : ℝ))) * (y i - y j) ^ 2 ≤
      ∑ i : Fin n, ∑ j : Fin n, (Aᵀ * A) i j * (y i - y j) ^ 2 := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    calc
      ∑ j ∈ G.neighborFinset i, (1 / (2 * (n : ℝ))) * (y i - y j) ^ 2
          ≤ ∑ j ∈ G.neighborFinset i, (Aᵀ * A) i j * (y i - y j) ^ 2 := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hadj : G.Adj i j := (G.mem_neighborFinset i j).mp hj
            have hne : i ≠ j := G.ne_of_adj hadj
            have h1 : (1 / 2 : ℝ) ≤ A i i := half_le_modifiedMHMatrix_diag G i
            have h2 : (1 / 2 : ℝ) ≤ A j j := half_le_modifiedMHMatrix_diag G j
            have h3 : 1 / (2 * (n : ℝ)) ≤ A i j := one_div_two_mul_le_modifiedMHMatrix_of_adj hadj
            have h4 : 1 / (2 * (n : ℝ)) ≤ A j i :=
              one_div_two_mul_le_modifiedMHMatrix_of_adj hadj.symm
            have hW_ge : 1 / (2 * (n : ℝ)) ≤ (Aᵀ * A) i j := by
              have hpair : A i i * A i j + A j i * A j j ≤ ∑ k : Fin n, A k i * A k j := by
                have hmem : ({i, j} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
                have hle := Finset.sum_le_sum_of_subset_of_nonneg
                  (f := fun k : Fin n ↦ A k i * A k j) hmem (fun k _ _ ↦
                    mul_nonneg (nonneg_of_mem_doublyStochastic hDS)
                      (nonneg_of_mem_doublyStochastic hDS))
                rw [Finset.sum_pair hne] at hle
                exact hle
              have hn_pos : (0 : ℝ) < n := by
                have : 0 < n := Nat.zero_lt_of_lt i.isLt
                exact_mod_cast this
              have ha : (1 / 2 : ℝ) * (1 / (2 * (n : ℝ))) ≤ A i i * A i j :=
                mul_le_mul h1 h3 (by positivity) (by positivity)
              have hb : (1 / (2 * (n : ℝ))) * (1 / 2 : ℝ) ≤ A j i * A j j :=
                mul_le_mul h4 h2 (by positivity) (nonneg_of_mem_doublyStochastic hDS)
              simp only [Matrix.mul_apply, Matrix.transpose_apply]
              linarith
            exact mul_le_mul_of_nonneg_right hW_ge (sq_nonneg _)
      _ ≤ ∑ j : Fin n, (Aᵀ * A) i j * (y i - y j) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              (fun j _ _ ↦ mul_nonneg (hW_nn i j) (sq_nonneg _))
  have hfac : ∑ i : Fin n, ∑ j ∈ G.neighborFinset i, (1 / (2 * (n : ℝ))) * (y i - y j) ^ 2 =
      (1 / (2 * (n : ℝ))) * ∑ i : Fin n, ∑ j ∈ G.neighborFinset i, (y i - y j) ^ 2 := by
    simp_rw [← Finset.mul_sum]
  have hconst : (1 / (4 * (n : ℝ))) * ∑ i : Fin n, ∑ j ∈ G.neighborFinset i, (y i - y j) ^ 2 =
      (1 / 2 : ℝ) * ((1 / (2 * (n : ℝ))) *
        ∑ i : Fin n, ∑ j ∈ G.neighborFinset i, (y i - y j) ^ 2) := by
    ring
  rw [hconst, ← hfac]
  exact mul_le_mul_of_nonneg_left hsub (by norm_num)

/-- Step-displacement bound `‖A *ᵥ y - y‖₂² ≤ ‖y‖₂² - ‖A *ᵥ y‖₂²` for `A = modifiedMHMatrix G`,
derived from the lazy representation `A = (1/2)I + (1/2)M` and nonexpansiveness of `M`. -/
theorem modifiedMHMatrix_step_sq_le_energy_dissipation {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (y : Fin n → ℝ) :
    ‖toEuclid (modifiedMHMatrix G *ᵥ y - y)‖ ^ 2 ≤
      ‖toEuclid y‖ ^ 2 - ‖toEuclid (modifiedMHMatrix G *ᵥ y)‖ ^ 2 := by
  let M := metropolisHastingsMatrix G
  have hM_DS : M ∈ doublyStochastic ℝ (Fin n) := metropolisHastingsMatrix_mem_doublyStochastic G
  have hM_le : ‖toEuclid (M *ᵥ y)‖ ^ 2 ≤ ‖toEuclid y‖ ^ 2 := by
    have := norm_toEuclid_mulVec_le hM_DS y
    nlinarith [norm_nonneg (toEuclid (M *ᵥ y)), norm_nonneg (toEuclid y)]
  have hA_eq : modifiedMHMatrix G *ᵥ y = (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • (M *ᵥ y) := by
    rw [modifiedMHMatrix_eq_lazy G, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec]
  have hpar : ‖toEuclid (modifiedMHMatrix G *ᵥ y)‖ ^ 2 +
      ‖toEuclid (modifiedMHMatrix G *ᵥ y - y)‖ ^ 2 =
      (1 / 2 : ℝ) * ‖toEuclid y‖ ^ 2 + (1 / 2 : ℝ) * ‖toEuclid (M *ᵥ y)‖ ^ 2 := by
    rw [hA_eq, norm_toEuclid_sq, norm_toEuclid_sq, norm_toEuclid_sq, norm_toEuclid_sq,
      ← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  linarith

private lemma abs_sub_le_length_mul_of_walk {n : ℕ} {H : SimpleGraph (Fin n)} {y : Fin n → ℝ}
    {M : ℝ} (hM : ∀ u v : Fin n, H.Adj u v → |y u - y v| ≤ M) :
    ∀ {a b : Fin n} (q : H.Walk a b), |y a - y b| ≤ (q.length : ℝ) * M
  | _, _, .nil => by simp
  | a, b, .cons (v := c) hadj q' => by
    have ih := abs_sub_le_length_mul_of_walk hM q'
    have htri : |y a - y b| ≤ |y a - y c| + |y c - y b| := abs_sub_le _ _ _
    have h1 : |y a - y c| ≤ M := hM a c hadj
    simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

private lemma exists_adj_of_connected {n : ℕ} (hn : 2 ≤ n) {H : SimpleGraph (Fin n)}
    (hconn : H.Connected) : ∃ u v : Fin n, H.Adj u v := by
  obtain ⟨w⟩ := hconn ⟨0, by omega⟩ ⟨1, by omega⟩
  cases w with
  | cons hadj _ => exact ⟨_, _, hadj⟩

private lemma exists_adj_sq_diff_ge_of_connected_sum_zero {n : ℕ} (hn : 2 ≤ n)
    {H : SimpleGraph (Fin n)} (hconn : H.Connected) (y : Fin n → ℝ) (hy : ∑ i, y i = 0) :
    ∃ u v : Fin n, H.Adj u v ∧ ‖toEuclid y‖ ^ 2 ≤ (n : ℝ) ^ 3 * (y u - y v) ^ 2 := by
  by_cases hy0 : ‖toEuclid y‖ = 0
  · obtain ⟨u, v, hadj⟩ := exists_adj_of_connected hn hconn
    exact ⟨u, v, hadj, by rw [hy0, zero_pow two_ne_zero]; positivity⟩
  have hynorm_pos : 0 < ‖toEuclid y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hy0)
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨imax, _, himax⟩ := Finset.exists_max_image Finset.univ y hne
  obtain ⟨imin, _, himin⟩ := Finset.exists_min_image Finset.univ y hne
  have himin_le0 : y imin ≤ 0 := by
    by_contra hlt; push Not at hlt
    have hpos : 0 < ∑ i : Fin n, y i :=
      Finset.sum_pos (fun i _ ↦ lt_of_lt_of_le hlt (himin i (Finset.mem_univ i))) hne
    linarith
  have himax_ge0 : 0 ≤ y imax := by
    by_contra hlt; push Not at hlt
    have hneg : ∑ i : Fin n, y i < 0 := by
      have : 0 < ∑ i : Fin n, (-y i) :=
        Finset.sum_pos
          (fun i _ ↦ neg_pos.mpr (lt_of_le_of_lt (himax i (Finset.mem_univ i)) hlt)) hne
      simp only [Finset.sum_neg_distrib] at this; linarith
    linarith
  have hnorm_le : ‖toEuclid y‖ ^ 2 ≤ (n : ℝ) * (y imax - y imin) ^ 2 := by
    rw [norm_toEuclid_sq]
    calc
      ∑ i : Fin n, (y i) ^ 2 ≤ ∑ _i : Fin n, (y imax - y imin) ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have ha : |y i| ≤ y imax - y imin := abs_le.mpr
          ⟨by linarith [himin i (Finset.mem_univ i)], by linarith [himax i (Finset.mem_univ i)]⟩
        rw [← sq_abs (y i)]
        exact pow_le_pow_left₀ (abs_nonneg _) ha 2
      _ = (n : ℝ) * (y imax - y imin) ^ 2 := by simp
  by_contra hcon
  push Not at hcon
  have hM : ∀ u v : Fin n, H.Adj u v → |y u - y v| ≤ ‖toEuclid y‖ / ((n : ℝ) * Real.sqrt n) := by
    intro u v hadj
    have hlt := hcon u v hadj
    have hn_pos : (0 : ℝ) < n := by positivity
    have hsq_lt : |y u - y v| ^ 2 < (‖toEuclid y‖ / ((n : ℝ) * Real.sqrt n)) ^ 2 := by
      rw [sq_abs, div_pow, mul_pow, Real.sq_sqrt hn_pos.le]
      rw [lt_div_iff₀ (by positivity)]
      linarith
    have hrhs_pos : 0 ≤ ‖toEuclid y‖ / ((n : ℝ) * Real.sqrt n) := by positivity
    nlinarith [abs_nonneg (y u - y v)]
  obtain ⟨w⟩ := hconn imin imax
  let p := w.toPath
  have hlen : (p.1.length : ℝ) ≤ (n : ℝ) - 1 := by
    have hlt : p.1.length < Fintype.card (Fin n) := p.2.length_lt
    rw [Fintype.card_fin] at hlt
    have hle_nat : p.1.length + 1 ≤ n := hlt
    have hle_real : (p.1.length : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hle_nat
    linarith
  have hwalk := abs_sub_le_length_mul_of_walk hM p.1
  have hM_pos : 0 < ‖toEuclid y‖ / ((n : ℝ) * Real.sqrt n) := by positivity
  have hdiff_lt : y imax - y imin < ‖toEuclid y‖ / Real.sqrt n := by
    have h1 : y imax - y imin ≤ |y imin - y imax| := by rw [abs_sub_comm]; exact le_abs_self _
    have h2 : (p.1.length : ℝ) * (‖toEuclid y‖ / ((n : ℝ) * Real.sqrt n)) <
        (n : ℝ) * (‖toEuclid y‖ / ((n : ℝ) * Real.sqrt n)) :=
      mul_lt_mul_of_pos_right (lt_of_le_of_lt hlen (by linarith)) hM_pos
    have h3 :
        (n : ℝ) * (‖toEuclid y‖ / ((n : ℝ) * Real.sqrt n)) = ‖toEuclid y‖ / Real.sqrt n := by
      have hn0 : (n : ℝ) ≠ 0 := by positivity
      field_simp [hn0]
    linarith
  have hsq_lt : (y imax - y imin) ^ 2 < ‖toEuclid y‖ ^ 2 / (n : ℝ) := by
    have hn_pos : (0 : ℝ) < n := by positivity
    have hdiff_nn : 0 ≤ y imax - y imin := by linarith
    have hrhs_nn : 0 ≤ ‖toEuclid y‖ / Real.sqrt n := by positivity
    have hsq : (y imax - y imin) ^ 2 < (‖toEuclid y‖ / Real.sqrt n) ^ 2 := by nlinarith
    rwa [div_pow, Real.sq_sqrt hn_pos.le] at hsq
  have hn_pos : (0 : ℝ) < n := by positivity
  have hcontra : (n : ℝ) * (y imax - y imin) ^ 2 < ‖toEuclid y‖ ^ 2 := by
    rwa [lt_div_iff₀ hn_pos, mul_comm] at hsq_lt
  linarith

/-- One-step quadratic consensus contraction of `modifiedMHMatrix G` on a connected graph `G`. -/
theorem dynamic_mvue_connected_contraction {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hconn : G.Connected) (y : Fin n → ℝ) (hy : ∑ i : Fin n, y i = 0) :
    ‖toEuclid (modifiedMHMatrix G *ᵥ y)‖ ^ 2 ≤
      (1 - 1 / (2 * (n : ℝ) ^ 4)) * ‖toEuclid y‖ ^ 2 := by
  obtain ⟨u, v, hadj, hgap⟩ := exists_adj_sq_diff_ge_of_connected_sum_zero hn hconn y hy
  have hne : u ≠ v := G.ne_of_adj hadj
  have hpair_le : 2 * (y u - y v) ^ 2 ≤
      ∑ i : Fin n, ∑ j ∈ G.neighborFinset i, (y i - y j) ^ 2 := by
    have huv : ({u, v} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
    have hsum_uv : (∑ j ∈ G.neighborFinset u, (y u - y j) ^ 2) +
        (∑ j ∈ G.neighborFinset v, (y v - y j) ^ 2) ≤
        ∑ i : Fin n, ∑ j ∈ G.neighborFinset i, (y i - y j) ^ 2 := by
      have := Finset.sum_le_sum_of_subset_of_nonneg
        (f := fun i : Fin n ↦ ∑ j ∈ G.neighborFinset i, (y i - y j) ^ 2) huv
        (fun i _ _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg (y i - y j))
      rwa [Finset.sum_pair hne] at this
    have hu_term : (y u - y v) ^ 2 ≤ ∑ j ∈ G.neighborFinset u, (y u - y j) ^ 2 :=
      Finset.single_le_sum (f := fun j ↦ (y u - y j) ^ 2)
        (fun j _ ↦ sq_nonneg _) ((G.mem_neighborFinset u v).mpr hadj)
    have hv_term : (y v - y u) ^ 2 ≤ ∑ j ∈ G.neighborFinset v, (y v - y j) ^ 2 :=
      Finset.single_le_sum (f := fun j ↦ (y v - y j) ^ 2)
        (fun j _ ↦ sq_nonneg _) ((G.mem_neighborFinset v u).mpr hadj.symm)
    have hsym : (y v - y u) ^ 2 = (y u - y v) ^ 2 := by ring
    linarith
  have hdiss := modifiedMHMatrix_energy_dissipation G y
  have hstep1 : 1 / (2 * (n : ℝ)) * (y u - y v) ^ 2 ≤
      ‖toEuclid y‖ ^ 2 - ‖toEuclid (modifiedMHMatrix G *ᵥ y)‖ ^ 2 := by
    have hn_pos : (0 : ℝ) < n := by positivity
    have hmul := mul_le_mul_of_nonneg_left hpair_le (show 0 ≤ 1 / (4 * (n : ℝ)) by positivity)
    have hring :
        (1 / (4 * (n : ℝ))) * (2 * (y u - y v) ^ 2) = 1 / (2 * (n : ℝ)) * (y u - y v) ^ 2 := by
      field_simp [hn_pos.ne']; ring
    linarith
  have hn_pos : (0 : ℝ) < n := by positivity
  have hstep2 :
      1 / (2 * (n : ℝ) ^ 4) * ‖toEuclid y‖ ^ 2 ≤ 1 / (2 * (n : ℝ)) * (y u - y v) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hgap (show 0 ≤ 1 / (2 * (n : ℝ) ^ 4) by positivity)
    have hring : (1 / (2 * (n : ℝ) ^ 4)) * ((n : ℝ) ^ 3 * (y u - y v) ^ 2) =
        1 / (2 * (n : ℝ)) * (y u - y v) ^ 2 := by
      field_simp [hn_pos.ne']
    linarith
  linarith

private lemma sum_Ico_telescope (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ k ∈ Finset.Ico a b, (f k - f (k + 1)) = f a - f b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, Finset.sum_Ico_succ_top (by omega), ih (by omega)]
    ring

/-- Geometric $B$-block quadratic contraction of `timeVaryingMVUE` under
`GraphSequenceBConnected G B`. -/
theorem dynamic_mvue_B_connected_contraction {n B : ℕ} (hn : 2 ≤ n)
    {G : ℕ → SimpleGraph (Fin n)} [∀ t, DecidableRel (G t).Adj]
    (hB : GraphSequenceBConnected G B) (x₀ : Fin n → ℝ) (m : ℕ) :
    let xbar := (n : ℝ)⁻¹ * ∑ i : Fin n, x₀ i
    ‖toEuclid (timeVaryingMVUE (fun t ↦ modifiedMHMatrix (G t)) x₀ ((m + 1) * B)) -
        consensusVec n xbar‖ ^ 2 ≤
      (1 - 1 / (4 * (n : ℝ) ^ 3 * ((n : ℝ) + (B : ℝ)))) *
        ‖toEuclid (timeVaryingMVUE (fun t ↦ modifiedMHMatrix (G t)) x₀ (m * B)) -
          consensusVec n xbar‖ ^ 2 := by
  intro xbar
  let A : ℕ → Matrix (Fin n) (Fin n) ℝ := fun t ↦ modifiedMHMatrix (G t)
  let x := timeVaryingMVUE A x₀
  let y : ℕ → Fin n → ℝ := fun t i ↦ x t i - xbar
  have hy_toEuclid : ∀ t, toEuclid (y t) = toEuclid (x t) - consensusVec n xbar := fun t ↦ by
    rw [consensusVec_eq_toEuclid, ← toEuclid_sub]; rfl
  rw [← hy_toEuclid ((m + 1) * B), ← hy_toEuclid (m * B)]
  have hcol : ∀ k : ℕ, 1 ᵥ* A (k + 1) = 1 := fun k ↦
    one_vecMul_of_mem_doublyStochastic (modifiedMHMatrix_mem_doublyStochastic (G (k + 1)))
  have hy_step : ∀ k : ℕ, y (k + 1) = A (k + 1) *ᵥ y k := fun k ↦ by
    ext i
    have hrow :=
      sum_row_of_mem_doublyStochastic (modifiedMHMatrix_mem_doublyStochastic (G (k + 1))) i
    have hmul : (A (k + 1) *ᵥ (fun _ ↦ xbar)) i = xbar := by
      simp only [Matrix.mulVec, dotProduct, ← Finset.sum_mul]
      dsimp only [A]
      rw [hrow, one_mul]
    have hydef : y k = x k - fun _ ↦ xbar := rfl
    rw [hydef, Matrix.mulVec_sub, Pi.sub_apply, hmul]
    rfl
  have hy_sum : ∀ t : ℕ, ∑ i : Fin n, y t i = 0 := fun t ↦ by
    have hsum := sum_timeVaryingMVUE hcol x₀ t
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    simp only [y, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, xbar]
    rw [hsum, ← mul_assoc, mul_inv_cancel₀ hn_ne, one_mul, sub_self]
  let t₀ := m * B
  let t₁ := (m + 1) * B
  have ht_le : t₀ ≤ t₁ := Nat.mul_le_mul_right B (Nat.le_succ m)
  let Δ := ‖toEuclid (y t₀)‖ ^ 2 - ‖toEuclid (y t₁)‖ ^ 2
  have hΔ_eq : ∑ k ∈ Finset.Ico t₀ t₁, (‖toEuclid (y k)‖ ^ 2 - ‖toEuclid (y (k + 1))‖ ^ 2) = Δ :=
    sum_Ico_telescope (fun k ↦ ‖toEuclid (y k)‖ ^ 2) ht_le
  have hΔ_terms_nn : ∀ k : ℕ, 0 ≤ ‖toEuclid (y k)‖ ^ 2 - ‖toEuclid (y (k + 1))‖ ^ 2 := fun k ↦ by
    rw [hy_step k]
    have hle := norm_toEuclid_mulVec_le (modifiedMHMatrix_mem_doublyStochastic (G (k + 1))) (y k)
    nlinarith [norm_nonneg (toEuclid (A (k + 1) *ᵥ y k)), norm_nonneg (toEuclid (y k))]
  let H := ⨆ r ∈ Finset.Ico (m * B + 1) ((m + 1) * B + 1), G r
  have hH_conn : H.Connected := hB.2 m
  obtain ⟨u, v, hadjH, hgap⟩ :=
    exists_adj_sq_diff_ge_of_connected_sum_zero hn hH_conn (y t₀) (hy_sum t₀)
  have hadj_ex : ∃ r ∈ Finset.Ico (m * B + 1) ((m + 1) * B + 1), (G r).Adj u v := by
    simpa [H, SimpleGraph.iSup_adj] using hadjH
  obtain ⟨r, hr_mem, hr_adj⟩ := hadj_ex
  have hr_bounds := Finset.mem_Ico.mp hr_mem
  let k₀ := r - 1
  have hk₀_eq : k₀ + 1 = r := by omega
  have hk₀_mem : k₀ ∈ Finset.Ico t₀ t₁ := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  have hne_uv : u ≠ v := (G r).ne_of_adj hr_adj
  have hk₀_diss : 1 / (2 * (n : ℝ)) * (y k₀ u - y k₀ v) ^ 2 ≤
      ‖toEuclid (y k₀)‖ ^ 2 - ‖toEuclid (y (k₀ + 1))‖ ^ 2 := by
    have hd := modifiedMHMatrix_energy_dissipation (G (k₀ + 1)) (y k₀)
    have hA_eq : modifiedMHMatrix (G (k₀ + 1)) *ᵥ y k₀ = y (k₀ + 1) := (hy_step k₀).symm
    rw [hA_eq] at hd
    have hpair : 2 * (y k₀ u - y k₀ v) ^ 2 ≤
        ∑ i : Fin n, ∑ j ∈ (G (k₀ + 1)).neighborFinset i, (y k₀ i - y k₀ j) ^ 2 := by
      have huv : ({u, v} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
      have hsum_uv : (∑ j ∈ (G (k₀ + 1)).neighborFinset u, (y k₀ u - y k₀ j) ^ 2) +
          (∑ j ∈ (G (k₀ + 1)).neighborFinset v, (y k₀ v - y k₀ j) ^ 2) ≤
          ∑ i : Fin n, ∑ j ∈ (G (k₀ + 1)).neighborFinset i, (y k₀ i - y k₀ j) ^ 2 := by
        have := Finset.sum_le_sum_of_subset_of_nonneg
          (f := fun i : Fin n ↦ ∑ j ∈ (G (k₀ + 1)).neighborFinset i, (y k₀ i - y k₀ j) ^ 2) huv
          (fun i _ _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg (y k₀ i - y k₀ j))
        rwa [Finset.sum_pair hne_uv] at this
      have hadj' : (G (k₀ + 1)).Adj u v := hk₀_eq.symm ▸ hr_adj
      have hu_t : (y k₀ u - y k₀ v) ^ 2 ≤
          ∑ j ∈ (G (k₀ + 1)).neighborFinset u, (y k₀ u - y k₀ j) ^ 2 :=
        Finset.single_le_sum (f := fun j ↦ (y k₀ u - y k₀ j) ^ 2)
          (fun _ _ ↦ sq_nonneg _) (((G (k₀ + 1)).mem_neighborFinset u v).mpr hadj')
      have hv_t : (y k₀ v - y k₀ u) ^ 2 ≤
          ∑ j ∈ (G (k₀ + 1)).neighborFinset v, (y k₀ v - y k₀ j) ^ 2 :=
        Finset.single_le_sum (f := fun j ↦ (y k₀ v - y k₀ j) ^ 2)
          (fun _ _ ↦ sq_nonneg _) (((G (k₀ + 1)).mem_neighborFinset v u).mpr hadj'.symm)
      have hsym : (y k₀ v - y k₀ u) ^ 2 = (y k₀ u - y k₀ v) ^ 2 := by ring
      linarith
    have hn_pos : (0 : ℝ) < n := by positivity
    have hmul := mul_le_mul_of_nonneg_left hpair (show 0 ≤ 1 / (4 * (n : ℝ)) by positivity)
    have hring : (1 / (4 * (n : ℝ))) * (2 * (y k₀ u - y k₀ v) ^ 2) =
        1 / (2 * (n : ℝ)) * (y k₀ u - y k₀ v) ^ 2 := by
      field_simp [hn_pos.ne']; ring
    linarith
  have hk₀_le_Δ : ‖toEuclid (y k₀)‖ ^ 2 - ‖toEuclid (y (k₀ + 1))‖ ^ 2 ≤ Δ := by
    rw [← hΔ_eq]
    exact Finset.single_le_sum (fun k _ ↦ hΔ_terms_nn k) hk₀_mem
  have hedge_k₀ : 2 * (y k₀ u - y k₀ v) ^ 2 ≤ 4 * (n : ℝ) * Δ := by
    have hn_pos : (0 : ℝ) < n := by positivity
    have hcomb := le_trans hk₀_diss hk₀_le_Δ
    have hmul := mul_le_mul_of_nonneg_left hcomb (show 0 ≤ 4 * (n : ℝ) by positivity)
    have hring : 4 * (n : ℝ) * (1 / (2 * (n : ℝ)) * (y k₀ u - y k₀ v) ^ 2) =
        2 * (y k₀ u - y k₀ v) ^ 2 := by
      field_simp [hn_pos.ne']; ring
    linarith
  have hdrift : ‖toEuclid (y k₀ - y t₀)‖ ^ 2 ≤ (B : ℝ) * Δ := by
    have hsum_vec :
        toEuclid (y k₀ - y t₀) = ∑ k ∈ Finset.Ico t₀ k₀, toEuclid (y (k + 1) - y k) := by
      have hsub : y k₀ - y t₀ = ∑ k ∈ Finset.Ico t₀ k₀, (y (k + 1) - y k) := by
        ext i; simp only [Finset.sum_apply, Pi.sub_apply]
        have := sum_Ico_telescope (fun k ↦ -y k i) (show t₀ ≤ k₀ by omega)
        simpa [sub_eq_add_neg, add_comm] using this.symm
      rw [hsub]
      clear hsub
      induction (Finset.Ico t₀ k₀) using Finset.induction with
      | empty => simp
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, toEuclid_add, ih]
    have hnorm_tri : ‖toEuclid (y k₀ - y t₀)‖ ≤
        ∑ k ∈ Finset.Ico t₀ k₀, ‖toEuclid (y (k + 1) - y k)‖ := by
      rw [hsum_vec]; exact norm_sum_le _ _
    have hcs : (∑ k ∈ Finset.Ico t₀ k₀, ‖toEuclid (y (k + 1) - y k)‖) ^ 2 ≤
        ((Finset.Ico t₀ k₀).card : ℝ) *
          ∑ k ∈ Finset.Ico t₀ k₀, ‖toEuclid (y (k + 1) - y k)‖ ^ 2 := by
      simpa using Finset.sum_mul_sq_le_sq_mul_sq (Finset.Ico t₀ k₀)
        (fun _ ↦ (1 : ℝ)) (fun k ↦ ‖toEuclid (y (k + 1) - y k)‖)
    have hcard : ((Finset.Ico t₀ k₀).card : ℝ) ≤ (B : ℝ) := by
      rw [Nat.card_Ico]
      have hle : k₀ - t₀ ≤ B := by
        dsimp [k₀, t₀]
        have ht1_eq : (m + 1) * B = m * B + B := Nat.succ_mul m B
        omega
      exact_mod_cast hle
    have hstep_sum : ∑ k ∈ Finset.Ico t₀ k₀, ‖toEuclid (y (k + 1) - y k)‖ ^ 2 ≤ Δ := by
      calc
        ∑ k ∈ Finset.Ico t₀ k₀, ‖toEuclid (y (k + 1) - y k)‖ ^ 2
            ≤ ∑ k ∈ Finset.Ico t₀ k₀, (‖toEuclid (y k)‖ ^ 2 - ‖toEuclid (y (k + 1))‖ ^ 2) := by
              refine Finset.sum_le_sum fun k _ ↦ ?_
              rw [hy_step k]
              exact modifiedMHMatrix_step_sq_le_energy_dissipation (G (k + 1)) (y k)
        _ ≤ ∑ k ∈ Finset.Ico t₀ t₁, (‖toEuclid (y k)‖ ^ 2 - ‖toEuclid (y (k + 1))‖ ^ 2) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right (by omega))
                (fun k _ _ ↦ hΔ_terms_nn k)
        _ = Δ := hΔ_eq
    have hnorm_sq_le : ‖toEuclid (y k₀ - y t₀)‖ ^ 2 ≤
        (∑ k ∈ Finset.Ico t₀ k₀, ‖toEuclid (y (k + 1) - y k)‖) ^ 2 := by
      have h1 : 0 ≤ ‖toEuclid (y k₀ - y t₀)‖ := norm_nonneg _
      have h2 : 0 ≤ ∑ k ∈ Finset.Ico t₀ k₀, ‖toEuclid (y (k + 1) - y k)‖ :=
        Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      nlinarith
    have hsub_nn : 0 ≤ ∑ k ∈ Finset.Ico t₀ k₀, ‖toEuclid (y (k + 1) - y k)‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    exact hnorm_sq_le.trans (hcs.trans (le_trans (mul_le_mul_of_nonneg_right hcard hsub_nn)
      (mul_le_mul_of_nonneg_left hstep_sum (by positivity))))
  have hdiff_bound : (y t₀ u - y t₀ v) ^ 2 ≤ 4 * ((n : ℝ) + (B : ℝ)) * Δ := by
    let z := y k₀ - y t₀
    have hsplit : y t₀ u - y t₀ v = (y k₀ u - y k₀ v) - (z u - z v) := by
      simp only [z, Pi.sub_apply]; ring
    have hsq1 : (y t₀ u - y t₀ v) ^ 2 ≤ 2 * (y k₀ u - y k₀ v) ^ 2 + 2 * (z u - z v) ^ 2 := by
      rw [hsplit]; nlinarith [sq_nonneg ((y k₀ u - y k₀ v) + (z u - z v))]
    have hz_uv : (z u - z v) ^ 2 ≤ 2 * ((z u) ^ 2 + (z v) ^ 2) := by
      nlinarith [sq_nonneg (z u + z v)]
    have hz_sum : (z u) ^ 2 + (z v) ^ 2 ≤ ‖toEuclid z‖ ^ 2 := by
      rw [norm_toEuclid_sq]
      have hle := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ ({u, v} : Finset (Fin n))) (fun w _ _ ↦ sq_nonneg (z w))
      rwa [Finset.sum_pair hne_uv] at hle
    linarith
  have hn_pos : (0 : ℝ) < n := by positivity
  have hB_pos : (0 : ℝ) < B := by exact_mod_cast hB.1
  have hden_pos : (0 : ℝ) < 4 * (n : ℝ) ^ 3 * ((n : ℝ) + (B : ℝ)) := by positivity
  have hΔ_ge : 1 / (4 * (n : ℝ) ^ 3 * ((n : ℝ) + (B : ℝ))) * ‖toEuclid (y t₀)‖ ^ 2 ≤ Δ := by
    have h1 := hgap.trans (mul_le_mul_of_nonneg_left hdiff_bound (by positivity))
    have hmul := mul_le_mul_of_nonneg_left h1
      (show 0 ≤ 1 / (4 * (n : ℝ) ^ 3 * ((n : ℝ) + (B : ℝ))) by positivity)
    have hring : (1 / (4 * (n : ℝ) ^ 3 * ((n : ℝ) + (B : ℝ)))) *
        ((n : ℝ) ^ 3 * (4 * ((n : ℝ) + (B : ℝ)) * Δ)) = Δ := by
      field_simp [hn_pos.ne', (show (n : ℝ) + (B : ℝ) ≠ 0 by positivity)]
    linarith
  dsimp only [Δ, t₀, t₁] at hΔ_ge
  linarith

/-- Explicit finite-time convergence rate for dynamic MVUE under `GraphSequenceBConnected G B`. -/
theorem dynamic_mvue_finite_time_convergence {n B : ℕ} (hn : 2 ≤ n)
    {G : ℕ → SimpleGraph (Fin n)} [∀ t, DecidableRel (G t).Adj]
    (hB : GraphSequenceBConnected G B) (x₀ : Fin n → ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    let xbar := (n : ℝ)⁻¹ * ∑ i : Fin n, x₀ i
    let c := 1 / (4 * (n : ℝ) ^ 3 * ((n : ℝ) + (B : ℝ)))
    let T := B * Nat.ceil (Real.log ((‖toEuclid x₀ - consensusVec n xbar‖ ^ 2 + 1) / ρ ^ 2) / c)
    ∀ t ≥ T,
      ‖toEuclid (timeVaryingMVUE (fun k ↦ modifiedMHMatrix (G k)) x₀ t) -
        consensusVec n xbar‖ ≤ ρ := by
  intro xbar c T t ht
  let A : ℕ → Matrix (Fin n) (Fin n) ℝ := fun k ↦ modifiedMHMatrix (G k)
  let x := timeVaryingMVUE A x₀
  let y : ℕ → Fin n → ℝ := fun k i ↦ x k i - xbar
  have hy_toEuclid : ∀ k, toEuclid (y k) = toEuclid (x k) - consensusVec n xbar := fun k ↦ by
    rw [consensusVec_eq_toEuclid, ← toEuclid_sub]; rfl
  rw [← hy_toEuclid t]
  have hy_anti : Antitone (fun k : ℕ ↦ ‖toEuclid (y k)‖) := by
    refine antitone_nat_of_succ_le fun k ↦ ?_
    have hy_step : y (k + 1) = A (k + 1) *ᵥ y k := by
      ext i
      have hrow :=
        sum_row_of_mem_doublyStochastic (modifiedMHMatrix_mem_doublyStochastic (G (k + 1))) i
      have hmul : (A (k + 1) *ᵥ (fun _ ↦ xbar)) i = xbar := by
        simp only [Matrix.mulVec, dotProduct, ← Finset.sum_mul]
        dsimp only [A]
        rw [hrow, one_mul]
      have hydef : y k = x k - fun _ ↦ xbar := rfl
      rw [hydef, Matrix.mulVec_sub, Pi.sub_apply, hmul]
      rfl
    rw [hy_step]
    exact norm_toEuclid_mulVec_le (modifiedMHMatrix_mem_doublyStochastic (G (k + 1))) (y k)
  let M := Nat.ceil (Real.log ((‖toEuclid x₀ - consensusVec n xbar‖ ^ 2 + 1) / ρ ^ 2) / c)
  have hTM : M * B ≤ t := by
    have : T = M * B := Nat.mul_comm B M
    omega
  have hnorm_t : ‖toEuclid (y t)‖ ≤ ‖toEuclid (y (M * B))‖ := hy_anti hTM
  have hden_ge : (1 : ℝ) ≤ 4 * (n : ℝ) ^ 3 * ((n : ℝ) + (B : ℝ)) := by
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast hB.1
    have hsq : (4 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    have hn3 : (8 : ℝ) ≤ (n : ℝ) ^ 3 := by nlinarith
    nlinarith
  have hc_le : c ≤ 1 := div_le_one_of_le₀ hden_ge (by positivity)
  have hpow : ‖toEuclid (y (M * B))‖ ^ 2 ≤ (1 - c) ^ M * ‖toEuclid (y 0)‖ ^ 2 := by
    induction M with
    | zero => simp
    | succ k ih =>
      have hstep := dynamic_mvue_B_connected_contraction hn hB x₀ k
      dsimp only at hstep
      rw [← hy_toEuclid ((k + 1) * B), ← hy_toEuclid (k * B)] at hstep
      have h1 : ‖toEuclid (y ((k + 1) * B))‖ ^ 2 ≤ (1 - c) * ‖toEuclid (y (k * B))‖ ^ 2 := hstep
      have h2 := mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hc_le)
      calc
        ‖toEuclid (y ((k + 1) * B))‖ ^ 2 ≤ (1 - c) * ((1 - c) ^ k * ‖toEuclid (y 0)‖ ^ 2) :=
          h1.trans h2
        _ = (1 - c) ^ (k + 1) * ‖toEuclid (y 0)‖ ^ 2 := by rw [pow_succ']; ring
  have hc_pos : 0 < c := by
    have hn_pos : (0 : ℝ) < n := by positivity
    have hB_pos : (0 : ℝ) < B := by exact_mod_cast hB.1
    positivity
  have h1mc_nn : 0 ≤ 1 - c := sub_nonneg.mpr hc_le
  have hexp : (1 - c) ^ M ≤ Real.exp (-(M : ℝ) * c) := by
    have hbase : 1 - c ≤ Real.exp (-c) := by linarith [Real.add_one_le_exp (-c)]
    calc
      (1 - c) ^ M ≤ (Real.exp (-c)) ^ M := pow_le_pow_left₀ h1mc_nn hbase M
      _ = Real.exp (-(M : ℝ) * c) := by rw [← Real.exp_nat_mul]; ring_nf
  have hlog_le :
      Real.log ((‖toEuclid x₀ - consensusVec n xbar‖ ^ 2 + 1) / ρ ^ 2) ≤ (M : ℝ) * c := by
    have hceil := Nat.le_ceil
      (Real.log ((‖toEuclid x₀ - consensusVec n xbar‖ ^ 2 + 1) / ρ ^ 2) / c)
    exact (div_le_iff₀ hc_pos).mp hceil
  have hexp_le : Real.exp (-(M : ℝ) * c) ≤
      ρ ^ 2 / (‖toEuclid x₀ - consensusVec n xbar‖ ^ 2 + 1) := by
    have hpos : 0 < (‖toEuclid x₀ - consensusVec n xbar‖ ^ 2 + 1) / ρ ^ 2 := by positivity
    calc
      Real.exp (-(M : ℝ) * c)
          ≤ Real.exp (-Real.log ((‖toEuclid x₀ - consensusVec n xbar‖ ^ 2 + 1) / ρ ^ 2)) :=
            Real.exp_le_exp.mpr (by linarith)
      _ = ((‖toEuclid x₀ - consensusVec n xbar‖ ^ 2 + 1) / ρ ^ 2)⁻¹ := by
            rw [Real.exp_neg, Real.exp_log hpos]
      _ = ρ ^ 2 / (‖toEuclid x₀ - consensusVec n xbar‖ ^ 2 + 1) := by rw [inv_div]
  have hy0_eq : ‖toEuclid (y 0)‖ ^ 2 = ‖toEuclid x₀ - consensusVec n xbar‖ ^ 2 := by
    rw [hy_toEuclid 0]; rfl
  have hsq_le : ‖toEuclid (y t)‖ ^ 2 ≤ ρ ^ 2 := by
    have ht_sq : ‖toEuclid (y t)‖ ^ 2 ≤ ‖toEuclid (y (M * B))‖ ^ 2 := by
      nlinarith [norm_nonneg (toEuclid (y t)), norm_nonneg (toEuclid (y (M * B)))]
    have h0_le : ‖toEuclid (y 0)‖ ^ 2 ≤ ‖toEuclid x₀ - consensusVec n xbar‖ ^ 2 + 1 := by
      rw [hy0_eq]; linarith
    calc
      ‖toEuclid (y t)‖ ^ 2 ≤ ‖toEuclid (y (M * B))‖ ^ 2 := ht_sq
      _ ≤ (1 - c) ^ M * ‖toEuclid (y 0)‖ ^ 2 := hpow
      _ ≤ Real.exp (-(M : ℝ) * c) * (‖toEuclid x₀ - consensusVec n xbar‖ ^ 2 + 1) :=
            mul_le_mul hexp h0_le (sq_nonneg _) (Real.exp_pos _).le
      _ ≤ (ρ ^ 2 / (‖toEuclid x₀ - consensusVec n xbar‖ ^ 2 + 1)) *
            (‖toEuclid x₀ - consensusVec n xbar‖ ^ 2 + 1) :=
            mul_le_mul_of_nonneg_right hexp_le (by positivity)
      _ = ρ ^ 2 := by
            have : ‖toEuclid x₀ - consensusVec n xbar‖ ^ 2 + 1 ≠ 0 := by positivity
            field_simp [this]
  nlinarith [norm_nonneg (toEuclid (y t)), hρ]

/-- Non-vacuous intended-domain witness instantiating `GraphSequenceBConnected` and
`dynamic_mvue_finite_time_convergence` on `K_2` (`n = 2`, `B = 1`, `x₀ = ![1, -1]`,
`ρ = 1 / 2`). -/
theorem dynamic_mvue_finite_time_witness :
    let G : ℕ → SimpleGraph (Fin 2) := fun _ ↦ ⊤
    let x₀ : Fin 2 → ℝ := ![1, -1]
    let xbar : ℝ := ((2 : ℕ) : ℝ)⁻¹ * ∑ i : Fin 2, x₀ i
    let c : ℝ := 1 / (4 * ((2 : ℕ) : ℝ) ^ 3 * (((2 : ℕ) : ℝ) + ((1 : ℕ) : ℝ)))
    let T : ℕ :=
      1 * Nat.ceil (Real.log ((‖toEuclid x₀ - consensusVec 2 xbar‖ ^ 2 + 1) /
        (1 / 2 : ℝ) ^ 2) / c)
    GraphSequenceBConnected G 1 ∧
      xbar = 0 ∧
      ‖toEuclid x₀ - consensusVec 2 xbar‖ = Real.sqrt 2 ∧
      ∀ t ≥ T,
        ‖toEuclid (timeVaryingMVUE (fun k ↦ modifiedMHMatrix (G k)) x₀ t) -
          consensusVec 2 xbar‖ ≤ 1 / 2 := by
  dsimp only
  have hconn : (⊤ : SimpleGraph (Fin 2)).Connected :=
    (SimpleGraph.connected_iff_exists_forall_reachable (G := (⊤ : SimpleGraph (Fin 2)))).mpr
      ⟨0, fun w ↦ by
        fin_cases w
        · exact SimpleGraph.Reachable.refl 0
        · exact SimpleGraph.Adj.reachable (by simp)⟩
  have hB : GraphSequenceBConnected (fun _ : ℕ ↦ (⊤ : SimpleGraph (Fin 2))) 1 :=
    graphSequenceBConnected_one_iff.mpr fun _ ↦ hconn
  have hxbar : ((2 : ℕ) : ℝ)⁻¹ * ∑ i : Fin 2, (![1, -1] : Fin 2 → ℝ) i = 0 := by
    simp [Fin.sum_univ_two]
  have herr :
      ‖toEuclid (![1, -1] : Fin 2 → ℝ) -
        consensusVec 2 (((2 : ℕ) : ℝ)⁻¹ * ∑ i : Fin 2, (![1, -1] : Fin 2 → ℝ) i)‖ =
      Real.sqrt 2 := by
    rw [hxbar, consensusVec_eq_toEuclid, ← toEuclid_sub, norm_toEuclid]
    simp [Fin.sum_univ_two]
    norm_num
  refine ⟨hB, hxbar, herr, ?_⟩
  exact dynamic_mvue_finite_time_convergence (by decide : 2 ≤ 2) hB
    (![1, -1] : Fin 2 → ℝ) (by norm_num : (0 : ℝ) < 1 / 2)

/-! ### Appendix C.2: Directed Networks -/

private lemma tendsto_finset_sum_real {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ) (g : ι → ℝ)
    (hf : ∀ j ∈ s, Tendsto (f j) atTop (𝓝 (g j))) :
    Tendsto (fun t ↦ ∑ j ∈ s, f j t) atTop (𝓝 (∑ j ∈ s, g j)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    simpa [Finset.sum_insert ha] using h1.add h2

/-- Convergence of `nonPrivateMVUE` on a primitive irreducible row-stochastic directed network `A`
to the stationary-weighted average `q₁ ⬝ᵥ statVec ξ s`. -/
theorem directed_mvue_tendsto_stationary {S : Type*} {n : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A ∈ rowStochastic ℝ (Fin n)) (hirr : A.IsIrreducible)
    (hper : Matrix.matrixPeriod A = 1) {q₁ : Fin n → ℝ} (hq_pos : ∀ i : Fin n, 0 < q₁ i)
    (hq_sum : ∑ i : Fin n, q₁ i = 1) (hqA : q₁ ᵥ* A = q₁) (ξ : S → ℝ) (s : Fin n → S) :
    Tendsto (fun t ↦ nonPrivateMVUE A ξ s t) atTop (𝓝 (fun _ ↦ q₁ ⬝ᵥ statVec ξ s)) := by
  have hpow := Matrix.tendsto_pow_of_isIrreducible_rowStochastic_of_matrixPeriod_eq_one
    hA hirr hper hq_pos hq_sum hqA
  refine tendsto_pi_nhds.mpr fun i ↦ ?_
  have hlim_vec :
      Tendsto (fun t : ℕ ↦ ∑ j : Fin n, (A ^ t) i j * statVec ξ s j) atTop
        (𝓝 (∑ j : Fin n, Matrix.vecMulVec (fun _ ↦ (1 : ℝ)) q₁ i j * statVec ξ s j)) :=
    tendsto_finset_sum_real Finset.univ
      (fun j t ↦ (A ^ t) i j * statVec ξ s j)
      (fun j ↦ Matrix.vecMulVec (fun _ ↦ (1 : ℝ)) q₁ i j * statVec ξ s j)
      fun j _ ↦ ((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hpow i) j).mul_const (statVec ξ s j))
  have hlim_eq :
      (∑ j : Fin n, Matrix.vecMulVec (fun _ ↦ (1 : ℝ)) q₁ i j * statVec ξ s j) =
        q₁ ⬝ᵥ statVec ξ s := by
    simp [Matrix.vecMulVec_apply, dotProduct]
  rw [hlim_eq] at hlim_vec
  refine hlim_vec.congr fun t ↦ ?_
  rw [nonPrivateMVUE_eq_pow_mulVec]
  rfl

/-- Convergence of `privateMVUE` on a primitive irreducible row-stochastic directed network `A` to
the stationary-weighted average `q₁ ⬝ᵥ (statVec ξ s + d)`. -/
theorem directed_private_mvue_tendsto_stationary {S : Type*} {n : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A ∈ rowStochastic ℝ (Fin n)) (hirr : A.IsIrreducible)
    (hper : Matrix.matrixPeriod A = 1) {q₁ : Fin n → ℝ} (hq_pos : ∀ i : Fin n, 0 < q₁ i)
    (hq_sum : ∑ i : Fin n, q₁ i = 1) (hqA : q₁ ᵥ* A = q₁) (ξ : S → ℝ) (s : Fin n → S)
    (d : Fin n → ℝ) :
    Tendsto (fun t ↦ privateMVUE A ξ s d t) atTop (𝓝 (fun _ ↦ q₁ ⬝ᵥ (statVec ξ s + d))) := by
  have hpow := Matrix.tendsto_pow_of_isIrreducible_rowStochastic_of_matrixPeriod_eq_one
    hA hirr hper hq_pos hq_sum hqA
  refine tendsto_pi_nhds.mpr fun i ↦ ?_
  have hlim_vec :
      Tendsto (fun t : ℕ ↦ ∑ j : Fin n, (A ^ t) i j * (statVec ξ s + d) j) atTop
        (𝓝 (∑ j : Fin n, Matrix.vecMulVec (fun _ ↦ (1 : ℝ)) q₁ i j * (statVec ξ s + d) j)) :=
    tendsto_finset_sum_real Finset.univ
      (fun j t ↦ (A ^ t) i j * (statVec ξ s + d) j)
      (fun j ↦ Matrix.vecMulVec (fun _ ↦ (1 : ℝ)) q₁ i j * (statVec ξ s + d) j)
      fun j _ ↦
        ((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hpow i) j).mul_const ((statVec ξ s + d) j))
  have hlim_eq :
      (∑ j : Fin n, Matrix.vecMulVec (fun _ ↦ (1 : ℝ)) q₁ i j * (statVec ξ s + d) j) =
        q₁ ⬝ᵥ (statVec ξ s + d) := by
    simp [Matrix.vecMulVec_apply, dotProduct]
  rw [hlim_eq] at hlim_vec
  refine hlim_vec.congr fun t ↦ ?_
  rw [privateMVUE_eq_pow_mulVec]
  rfl

/-- Variance of any normalized weighted average `∑ i, q₁ i * ξ (s i)` (`∑ i, q₁ i = 1`) for
pairwise independent statistics with common variance `v ≥ 0` equals `v * ∑ i, (q₁ i)^2`, which
is at least `v / n = Var(centralizedMVUE)`, and strictly greater whenever `v > 0` and
`q₁ ≠ fun _ ↦ (n : ℝ)⁻¹`. -/
theorem directed_mvue_variance_ge_uniform {Ω S : Type*} [MeasurableSpace Ω] {n : ℕ} [NeZero n]
    (P : Measure Ω) [IsProbabilityMeasure P] (ξ : S → ℝ) (s : Fin n → Ω → S) {v : ℝ}
    (hv : 0 ≤ v) (hL2 : ∀ i : Fin n, MemLp (fun ω ↦ ξ (s i ω)) 2 P)
    (hindep : Pairwise fun i j : Fin n ↦ (fun ω ↦ ξ (s i ω)) ⟂ᵢ[P] (fun ω ↦ ξ (s j ω)))
    (hvar : ∀ i : Fin n, variance (fun ω ↦ ξ (s i ω)) P = v)
    {q₁ : Fin n → ℝ} (hq_sum : ∑ i : Fin n, q₁ i = 1) :
    variance (fun ω ↦ ∑ i : Fin n, q₁ i * ξ (s i ω)) P = v * ∑ i : Fin n, (q₁ i) ^ 2 ∧
      variance (fun ω ↦ centralizedMVUE ξ (fun i ↦ s i ω)) P ≤
        variance (fun ω ↦ ∑ i : Fin n, q₁ i * ξ (s i ω)) P ∧
      (0 < v → q₁ ≠ (fun _ ↦ (n : ℝ)⁻¹) →
        variance (fun ω ↦ centralizedMVUE ξ (fun i ↦ s i ω)) P <
          variance (fun ω ↦ ∑ i : Fin n, q₁ i * ξ (s i ω)) P) := by
  have hqL2 : ∀ i : Fin n, MemLp (fun ω ↦ q₁ i * ξ (s i ω)) 2 P :=
    fun i ↦ (hL2 i).const_mul (q₁ i)
  have hvar_eq : variance (fun ω ↦ ∑ i : Fin n, q₁ i * ξ (s i ω)) P =
      v * ∑ i : Fin n, (q₁ i) ^ 2 := by
    rw [variance_fun_sum hqL2]
    have hdiag : ∀ i : Fin n,
        ∑ j : Fin n, cov[fun ω ↦ q₁ i * ξ (s i ω), fun ω ↦ q₁ j * ξ (s j ω); P] =
          v * (q₁ i) ^ 2 := by
      intro i
      rw [Finset.sum_eq_single i]
      · rw [covariance_self (hqL2 i).aemeasurable, variance_const_mul, hvar i]; ring
      · intro j _ hji
        have hind_q : (fun ω ↦ q₁ i * ξ (s i ω)) ⟂ᵢ[P] (fun ω ↦ q₁ j * ξ (s j ω)) :=
          (hindep hji.symm).comp (measurable_const.mul measurable_id)
            (measurable_const.mul measurable_id)
        exact hind_q.covariance_eq_zero (hqL2 i) (hqL2 j)
      · intro hi; exact False.elim (hi (Finset.mem_univ i))
    simp_rw [hdiag, ← Finset.mul_sum]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hid : ∑ i : Fin n, (q₁ i - (n : ℝ)⁻¹) ^ 2 = ∑ i : Fin n, (q₁ i) ^ 2 - 1 / (n : ℝ) := by
    have hsplit : ∑ i : Fin n, (q₁ i - (n : ℝ)⁻¹) ^ 2 =
        ∑ i : Fin n, ((q₁ i) ^ 2 - 2 * (n : ℝ)⁻¹ * q₁ i + ((n : ℝ)⁻¹) ^ 2) :=
      Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hq_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hn_ne]; ring
  have hsum_sq_ge : 1 / (n : ℝ) ≤ ∑ i : Fin n, (q₁ i) ^ 2 := by
    have hnn : 0 ≤ ∑ i : Fin n, (q₁ i - (n : ℝ)⁻¹) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith
  have hcent := variance_centralizedMVUE P ξ s hL2 hindep hvar
  refine ⟨hvar_eq, ?_, fun hv_pos hq_ne ↦ ?_⟩
  · rw [hcent, hvar_eq]
    calc
      v / (n : ℝ) = v * (1 / (n : ℝ)) := by ring
      _ ≤ v * ∑ i : Fin n, (q₁ i) ^ 2 := mul_le_mul_of_nonneg_left hsum_sq_ge hv
  · have hex : ∃ i : Fin n, q₁ i ≠ (n : ℝ)⁻¹ := by
      by_contra hcon; push Not at hcon; exact hq_ne (funext hcon)
    obtain ⟨i₀, hi₀⟩ := hex
    have hpos_sum : 0 < ∑ i : Fin n, (q₁ i - (n : ℝ)⁻¹) ^ 2 :=
      Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
        ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero (sub_ne_zero.mpr hi₀)⟩
    have hsum_sq_gt : 1 / (n : ℝ) < ∑ i : Fin n, (q₁ i) ^ 2 := by linarith
    rw [hcent, hvar_eq]
    calc
      v / (n : ℝ) = v * (1 / (n : ℝ)) := by ring
      _ < v * ∑ i : Fin n, (q₁ i) ^ 2 := mul_lt_mul_of_pos_left hsum_sq_gt hv_pos

/-- **Erratum witness for Appendix C.2 (left vs. right eigenvector)**: on the primitive
irreducible row-stochastic matrix `A = !![(1/2 : ℝ), 1/2; 1/4, 3/4]`, the stationary distribution
`q₁ = ![(1/3 : ℝ), 2/3]` satisfies the left eigenvector equation `q₁ ᵥ* A = q₁` (i.e.
`Aᵀ *ᵥ q₁ = q₁`) and `∑ i, q₁ i = 1`, whereas `A *ᵥ q₁ ≠ q₁`. -/
theorem erratum_directed_left_vs_right_eigenvector (s : Fin 2 → ℝ) :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![(1 / 2 : ℝ), 1 / 2; 1 / 4, 3 / 4]
    let q₁ : Fin 2 → ℝ := ![(1 / 3 : ℝ), 2 / 3]
    A ∈ rowStochastic ℝ (Fin 2) ∧
      A.IsIrreducible ∧
      Matrix.matrixPeriod A = 1 ∧
      (∀ i : Fin 2, 0 < q₁ i) ∧
      ∑ i : Fin 2, q₁ i = 1 ∧
      q₁ ᵥ* A = q₁ ∧
      A *ᵥ q₁ ≠ q₁ ∧
      Tendsto (fun t ↦ nonPrivateMVUE A id s t) atTop (𝓝 (fun _ ↦ q₁ ⬝ᵥ statVec id s)) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![(1 / 2 : ℝ), 1 / 2; 1 / 4, 3 / 4]
  let q₁ : Fin 2 → ℝ := ![(1 / 3 : ℝ), 2 / 3]
  have hA_eq : A = Matrix.finTwoStochasticAsymm := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  obtain ⟨hsto, hirr, hper, _, _, _, _⟩ := Matrix.finTwoStochasticAsymm_properties
  rw [← hA_eq] at hsto hirr hper
  have hq_pos : ∀ i : Fin 2, 0 < q₁ i := fun i ↦ by fin_cases i <;> norm_num [q₁]
  have hq_sum : ∑ i : Fin 2, q₁ i = 1 := by simp [q₁, Fin.sum_univ_two]; norm_num
  have hqA : q₁ ᵥ* A = q₁ := by
    ext j; fin_cases j <;> simp [q₁, A, Matrix.vecMul, dotProduct, Fin.sum_univ_two] <;> norm_num
  have hAq_ne : A *ᵥ q₁ ≠ q₁ := by
    intro h
    have h0 := congrFun h 0
    simp [A, q₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0
    norm_num at h0
  exact ⟨hsto, hirr, hper, hq_pos, hq_sum, hqA, hAq_ne,
    directed_mvue_tendsto_stationary hsto hirr hper hq_pos hq_sum hqA id s⟩

end Papers.arxiv_2306_15865
