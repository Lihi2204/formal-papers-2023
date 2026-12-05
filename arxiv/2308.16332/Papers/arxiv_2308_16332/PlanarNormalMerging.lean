module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marsha Berger, Andrew Giuliani, "A new
   provably stable weighted state redistribution algorithm", arXiv:2308.16332v2,
   https://arxiv.org/abs/2308.16332v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteVolume.StateRedistribution

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-!
# Planar Normal-Merging State Redistribution Monotonicity

Formalization of Section 4.1 (`eqn:upwind2d`, `eqn:cfl1`, `eqn:weights_normalA`, Properties 1–3
with overlap count $\le 2$) and full Appendix A (`sec:mla`: `sec:aderiv` `(A.1)–(A.7)`,
`sec:aprop3` `(A.8)–(A.17)` including original SRD `0.94`/`0.95`/`CFL=1, l=1/6` and the
$\alpha\beta$ scheme, and `sec:aprop2` `(A.19)–(A.22)`) of Berger–Giuliani, *A new provably stable
weighted state redistribution algorithm* (`main.tex`).

Built directly over `PaperLib.NumericalAnalysis.FiniteVolume.StateRedistribution`.

## Main declarations

- **Property 1 (2D Cartesian first-order upwind)**: `upwindStep2D`, `upwindStep2D_def`,
  `upwindStep2D_apply`, `upwindStep2D_eq_fluxDiff`, `upwindStep2D_const`, `upwindStep2D_mono`,
  `upwindStep2D_mem_Icc`, `upwindStep2D_iterate_mem_Icc`,
  `exists_upwindStep2D_not_mem_Icc_of_one_lt`.
- **Appendix A.1 (General `(A.1)–(A.7)` decomposition and stability)**: `srdInflowStep`,
  `srdInflowStep_def`, `srdInflowStep_apply`, `stateRedistribute_eq_add_restAvg_of_ne_one`,
  `srd_advectStep_inflow_of_outflow`, `srd_general_update_eq`, `srd_general_update_mem_Icc`.
- **Appendix A.2.1 (Normal merging general `(A.8)` on `Fin 6`)**: `normalMergeM`,
  `normalMergeW`, `normalMergeInflow`, `origSRDNormalW`, `normalMergeQuadCoeff`,
  `normalMergeW_eq_thresholdRedistWeight`, `normalMerge_neighborhoodAvg_zero_eq`,
  `normalMerge_neighborhoodAvg_one_eq`, `normalMerge_monotoneReq_mem_Icc`.
- **Property 3 — Cut Cell Configuration 1**: `cfg1Alpha`, `cfg1Lam`, `cfg1_alpha1_sub_lam1`,
  `cfg1_threshold_monotoneReq_nonneg`, `cfg1_threshold_mem_Icc`,
  `cfg1_origSRD_monotoneReq_nonneg`, `cfg1_origSRD_mem_Icc`,
  `cfg1_threshold_ratio_eq_of_cfl_one`, `cfg1_alphaBeta_lt_ratio_and_monotoneReq_neg`,
  `cfg1_alphaBeta_concrete_witness`.
- **Property 3 — Cut Cell Configuration 2**: `cfg2Alpha`, `cfg2Lam`,
  `cfg2_alpha1_sub_lam1_nonneg`, `cfg2_A16_ineq`, `cfg2_ratio_eq_of_cfl_one`,
  `cfg2_ratio_le_threshold`, `cfg2_threshold_monotoneReq_nonneg`, `cfg2_threshold_mem_Icc`,
  `cfg2_origSRD_quadCoeff_identity`, `cfg2_origSRD_disc_identity`,
  `cfg2_origSRD_monotoneReq_pos_of_le_094`, `cfg2_origSRD_mem_Icc_of_le_094`,
  `cfg2_origSRD_cfl_095_neg`, `cfg2_origSRD_cfl_1_footnote_neg`.
- **Property 2 — Unmerged Large Cut Cells (`sec:aprop2`)**:
  `unmergedOne_neighborhoodAvg_one_mem_Icc`, `unmergedLargeZero_neighborhoodAvg_eq`,
  `unmergedLargeZero_alpha0_sub_lam0_nonneg`, `unmergedLargeZero_mem_Icc`,
  `unmergedLargeZero_sharpness_lt_half`.

## Source correspondence

- `main.tex`:
  - `\label{eqn:upwind2d}`, `\label{eqn:cfl1}` (Property 1): `upwindStep2D`,
    `upwindStep2D_eq_fluxDiff`, `upwindStep2D_mem_Icc`, `upwindStep2D_iterate_mem_Icc`,
    `exists_upwindStep2D_not_mem_Icc_of_one_lt`.
  - `\label{sec:aderiv}`, `\label{eqn:step1}`, `\label{eqn:qtilde}`, `\label{eqn:inflow}`,
    `\label{eqn:onestep}`, `\label{eqn:qnp1}`, `\label{eqn:qnp12_appendix}`:
    `srdInflowStep`, `stateRedistribute_eq_add_restAvg_of_ne_one`,
    `srd_advectStep_inflow_of_outflow`, `srd_general_update_eq`, `srd_general_update_mem_Icc`.
  - `\label{eqn:weights_normalA}`, `\label{eqn:A8}`, `\label{eq:monotone_req}`:
    `normalMergeW_eq_thresholdRedistWeight`, `normalMerge_neighborhoodAvg_zero_eq`,
    `normalMerge_neighborhoodAvg_one_eq`, `normalMerge_monotoneReq_mem_Icc`.
  - `\label{sec:aprop3}` Configuration 1 (`\label{eqn:ineq}`, `\label{eqn:ineq2}`):
    `cfg1_alpha1_sub_lam1`, `cfg1_threshold_monotoneReq_nonneg`, `cfg1_threshold_mem_Icc`,
    `cfg1_origSRD_monotoneReq_nonneg`, `cfg1_origSRD_mem_Icc`,
    `cfg1_threshold_ratio_eq_of_cfl_one`, `cfg1_alphaBeta_lt_ratio_and_monotoneReq_neg`,
    `cfg1_alphaBeta_concrete_witness`.
  - `\label{sec:aprop3}` Configuration 2 (`\label{eqn:case2}`, `\label{eqn:A14}`, `(A.15)`,
    `\label{eqn:A16}`):
    `cfg2_alpha1_sub_lam1_nonneg`, `cfg2_A16_ineq`, `cfg2_ratio_eq_of_cfl_one`,
    `cfg2_ratio_le_threshold`, `cfg2_threshold_monotoneReq_nonneg`, `cfg2_threshold_mem_Icc`,
    `cfg2_origSRD_quadCoeff_identity`, `cfg2_origSRD_disc_identity`,
    `cfg2_origSRD_monotoneReq_pos_of_le_094`, `cfg2_origSRD_mem_Icc_of_le_094`,
    `cfg2_origSRD_cfl_095_neg`, `cfg2_origSRD_cfl_1_footnote_neg`.
  - `\label{sec:aprop2}` (`\label{eqn:A19}`–`\label{eqn:A22}`):
    `unmergedOne_neighborhoodAvg_one_mem_Icc`, `unmergedLargeZero_neighborhoodAvg_eq`,
    `unmergedLargeZero_alpha0_sub_lam0_nonneg`, `unmergedLargeZero_mem_Icc`,
    `unmergedLargeZero_sharpness_lt_half`.

## Formalization notes

Minor typographical notes in `main.tex`:
- Line 995 cites Eq. (A.16) instead of Eq. (A.18) (`eqn:A19`).
- Line 940 (Eq. (A.16)) divides by $s^2$, requiring $s = 1 - l_{1,4} > 0$, whereas the
  cleared-denominator form Eq. (A.14) holds for all $s \in [0, 1]$.
- Lines 901–905 (Eq. (A.12)) divide by $\lambda_{1,0}$, requiring $l_{0,3} < l_{0,2}$
  and $\mathrm{CFL} > 0$, whereas the cleared-denominator form holds for all $l_{0,3} \le l_{0,2}$.
-/

@[expose] public section

namespace Papers.arxiv_2308_16332

open NumericalAnalysis.FiniteVolume

/-! ### 1. Property 1: 2D Cartesian First-Order Upwind (`eqn:upwind2d`, `eqn:cfl1`) -/

section Upwind2D

/-- One explicit forward-Euler step of the 2D first-order upwind scheme
`u_{i,j}^{n+1} = (1 - λ_x - λ_y) u_{i,j} + λ_x u_{i-1,j} + λ_y u_{i,j-1}`
on `ℤ × ℤ → ℝ`. -/
def upwindStep2D (lamX lamY : ℝ) (u : ℤ × ℤ → ℝ) (ij : ℤ × ℤ) : ℝ :=
  (1 - lamX - lamY) * u ij + lamX * u (ij.1 - 1, ij.2) + lamY * u (ij.1, ij.2 - 1)

theorem upwindStep2D_def (lamX lamY : ℝ) (u : ℤ × ℤ → ℝ) :
    upwindStep2D lamX lamY u = fun ij ↦
      (1 - lamX - lamY) * u ij + lamX * u (ij.1 - 1, ij.2) + lamY * u (ij.1, ij.2 - 1) := rfl

@[simp, grind =]
theorem upwindStep2D_apply (lamX lamY : ℝ) (u : ℤ × ℤ → ℝ) (ij : ℤ × ℤ) :
    upwindStep2D lamX lamY u ij =
      (1 - lamX - lamY) * u ij + lamX * u (ij.1 - 1, ij.2) + lamY * u (ij.1, ij.2 - 1) := rfl

/-- Equivalence between convex-combination and flux-difference forms (`\label{eqn:upwind2d}`). -/
theorem upwindStep2D_eq_fluxDiff (lamX lamY : ℝ) (u : ℤ × ℤ → ℝ) (ij : ℤ × ℤ) :
    upwindStep2D lamX lamY u ij =
      u ij - lamX * (u ij - u (ij.1 - 1, ij.2)) - lamY * (u ij - u (ij.1, ij.2 - 1)) := by
  rw [upwindStep2D_apply]; ring

/-- Constant fields are fixed by `upwindStep2D`. -/
theorem upwindStep2D_const (lamX lamY c : ℝ) (ij : ℤ × ℤ) :
    upwindStep2D lamX lamY (fun _ ↦ c) ij = c := by
  rw [upwindStep2D_apply]; ring

/-- Pointwise monotonicity of `upwindStep2D` under the 2D CFL condition (`\label{eqn:cfl1}`). -/
theorem upwindStep2D_mono {lamX lamY : ℝ} (hx : 0 ≤ lamX) (hy : 0 ≤ lamY)
    (hcfl : lamX + lamY ≤ 1) {u₁ u₂ : ℤ × ℤ → ℝ} (h : ∀ p, u₁ p ≤ u₂ p) (ij : ℤ × ℤ) :
    upwindStep2D lamX lamY u₁ ij ≤ upwindStep2D lamX lamY u₂ ij := by
  rw [upwindStep2D_apply, upwindStep2D_apply]
  have hc : 0 ≤ 1 - lamX - lamY := by linarith
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (h ij) hc)
    (mul_le_mul_of_nonneg_left (h (ij.1 - 1, ij.2)) hx))
    (mul_le_mul_of_nonneg_left (h (ij.1, ij.2 - 1)) hy)

/-- Single-step invariant-domain (`Set.Icc lo hi`) monotonicity of `upwindStep2D`
(`\label{eqn:cfl1}`). -/
theorem upwindStep2D_mem_Icc {lamX lamY lo hi : ℝ} (hx : 0 ≤ lamX) (hy : 0 ≤ lamY)
    (hcfl : lamX + lamY ≤ 1) {u : ℤ × ℤ → ℝ} (hu : ∀ p, u p ∈ Set.Icc lo hi) (ij : ℤ × ℤ) :
    upwindStep2D lamX lamY u ij ∈ Set.Icc lo hi :=
  ⟨by rw [← upwindStep2D_const lamX lamY lo ij]
      exact upwindStep2D_mono hx hy hcfl (fun p ↦ (hu p).1) ij,
   by rw [← upwindStep2D_const lamX lamY hi ij]
      exact upwindStep2D_mono hx hy hcfl (fun p ↦ (hu p).2) ij⟩

/-- Multi-step (`^[n]`) invariant-domain (`Set.Icc lo hi`) monotonicity of `upwindStep2D`
(`\label{eqn:cfl1}`). -/
theorem upwindStep2D_iterate_mem_Icc {lamX lamY lo hi : ℝ} (hx : 0 ≤ lamX) (hy : 0 ≤ lamY)
    (hcfl : lamX + lamY ≤ 1) {u : ℤ × ℤ → ℝ} (hu : ∀ p, u p ∈ Set.Icc lo hi) :
    ∀ n : ℕ, ∀ ij : ℤ × ℤ, (upwindStep2D lamX lamY)^[n] u ij ∈ Set.Icc lo hi
  | 0, ij => hu ij
  | n + 1, ij => by
      rw [Function.iterate_succ_apply']
      exact upwindStep2D_mem_Icc hx hy hcfl (upwindStep2D_iterate_mem_Icc hx hy hcfl hu n) ij

/-- Sharpness witness for the 2D CFL condition: whenever `1 < lamX + lamY`, a profile valued in
`[0, 1]` exits `[0, 1]` after one upwind step. -/
theorem exists_upwindStep2D_not_mem_Icc_of_one_lt {lamX lamY : ℝ} (h : 1 < lamX + lamY) :
    ∃ u : ℤ × ℤ → ℝ, (∀ p, u p ∈ Set.Icc (0 : ℝ) 1) ∧
      upwindStep2D lamX lamY u (0, 0) ∉ Set.Icc (0 : ℝ) 1 := by
  let u : ℤ × ℤ → ℝ := fun p ↦
    if p = (-1, 0) then (if 0 ≤ lamX then 1 else 0)
    else if p = (0, -1) then (if 0 ≤ lamY then 1 else 0) else 0
  refine ⟨u, fun p ↦ by dsimp only [u]; split_ifs <;> norm_num, fun hmem ↦ ?_⟩
  have hval : upwindStep2D lamX lamY u (0, 0) =
      lamX * (if 0 ≤ lamX then 1 else 0) + lamY * (if 0 ≤ lamY then 1 else 0) := by
    rw [upwindStep2D_apply]
    have h0 : u (0, 0) = 0 := by simp [u]
    have h1 : u (0 - 1, 0) = if 0 ≤ lamX then 1 else 0 := by simp [u]
    have h2 : u (0, 0 - 1) = if 0 ≤ lamY then 1 else 0 := by simp [u]
    rw [h0, h1, h2]; ring
  have hx_le : lamX ≤ lamX * (if 0 ≤ lamX then 1 else 0) := by split_ifs <;> linarith
  have hy_le : lamY ≤ lamY * (if 0 ≤ lamY then 1 else 0) := by split_ifs <;> linarith
  exact (by linarith : 1 < upwindStep2D lamX lamY u (0, 0)).not_ge hmem.2

end Upwind2D

/-! ### 2. Appendix A.1: General `(A.1)–(A.7)` Update Formula (`sec:aderiv`) -/

section AppendixA1

variable {ι : Type*} {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- One-step finite-volume advection update (`\label{eqn:onestep}`) on redistributed states
`U_i^n = stateRedistribute W w Q i`. -/
noncomputable def srdInflowStep (inflow : ι → Finset ι) (lam : ι → ι → ℝ) (α : ι → ℝ)
    (W : ι → Finset ι) (w : ι → ι → ℝ) (Q : ι → E) (i : ι) : E :=
  (1 - (∑ k ∈ inflow i, lam i k) / α i) • stateRedistribute W w Q i +
    ∑ k ∈ inflow i, (lam i k / α i) • stateRedistribute W w Q k

theorem srdInflowStep_def (inflow : ι → Finset ι) (lam : ι → ι → ℝ) (α : ι → ℝ)
    (W : ι → Finset ι) (w : ι → ι → ℝ) (Q : ι → E) :
    srdInflowStep inflow lam α W w Q = fun i ↦
      (1 - (∑ k ∈ inflow i, lam i k) / α i) • stateRedistribute W w Q i +
        ∑ k ∈ inflow i, (lam i k / α i) • stateRedistribute W w Q k := rfl

@[simp, grind =]
theorem srdInflowStep_apply (inflow : ι → Finset ι) (lam : ι → ι → ℝ) (α : ι → ℝ)
    (W : ι → Finset ι) (w : ι → ι → ℝ) (Q : ι → E) (i : ι) :
    srdInflowStep inflow lam α W w Q i =
      (1 - (∑ k ∈ inflow i, lam i k) / α i) • stateRedistribute W w Q i +
        ∑ k ∈ inflow i, (lam i k / α i) • stateRedistribute W w Q k := rfl

/-- `(A.1)–(A.2)` decomposition (`\label{eqn:step1}`, `\label{eqn:qtilde}`): expresses
`stateRedistribute W w Q i` via `restNeighborhoodAvg` and, when `w i j ≠ 1`, proves equivalence
with the divided sum `(1 / (1 - w i j)) • ∑ m ∈ (W i).erase j, w i m • Q m`. -/
theorem stateRedistribute_eq_add_restAvg_of_ne_one [DecidableEq ι] {W : ι → Finset ι}
    {w : ι → ι → ℝ} {j i : ι} (hw_nn : ∀ m ∈ W i, 0 ≤ w i m) (hsum : ∑ m ∈ W i, w i m = 1)
    (hj : j ∈ W i) (hw1 : w i j ≠ 1) (Q : ι → E) :
    stateRedistribute W w Q i =
        w i j • Q j + (1 - w i j) • restNeighborhoodAvg W w Q j i ∧
      stateRedistribute W w Q i =
        w i j • Q j + (1 - w i j) • ((1 / (1 - w i j)) • ∑ m ∈ (W i).erase j, w i m • Q m) ∧
      restNeighborhoodAvg W w Q j i =
        (1 / (1 - w i j)) • ∑ m ∈ (W i).erase j, w i m • Q m := by
  have hsub : 1 - w i j ≠ 0 := sub_ne_zero.mpr hw1.symm
  refine ⟨stateRedistribute_eq_add_smul_restNeighborhoodAvg hw_nn hsum hj Q, ?_, ?_⟩
  · rw [stateRedistribute_eq_add_restStateRedistribute hj, restStateRedistribute_def,
      smul_smul, mul_one_div_cancel hsub, one_smul]
  · rw [restNeighborhoodAvg_def, restStateRedistribute_def, one_div]

/-- Equivalence between outflow-based and inflow-based finite-volume step (`\label{eqn:inflow}`,
`\label{eqn:onestep}`) under divergence-theorem flux balance and `V_i = α_i * h^2`. -/
theorem srd_advectStep_inflow_of_outflow {outflow inflow : ι → Finset ι} {l : ι → ι → ℝ}
    {an_out an_in : ι → ι → ℝ} {α : ι → ℝ} {lam : ι → ι → ℝ} {U : ι → E} {dt h : ℝ} {i : ι}
    (hh : h ≠ 0) (hα : α i ≠ 0)
    (hdiv : ∑ k ∈ outflow i, l i k * h * an_out i k =
      ∑ k ∈ inflow i, l i k * h * |an_in i k|)
    (hlam : ∀ k ∈ inflow i, lam i k = dt * l i k * |an_in i k| / h) :
    (1 - (dt / (α i * h ^ 2)) * ∑ k ∈ outflow i, l i k * h * an_out i k) • U i +
        ∑ k ∈ inflow i, ((dt / (α i * h ^ 2)) * (l i k * h * |an_in i k|)) • U k =
      (1 - (∑ k ∈ inflow i, lam i k) / α i) • U i +
        ∑ k ∈ inflow i, (lam i k / α i) • U k := by
  have h1 : (dt / (α i * h ^ 2)) * ∑ k ∈ outflow i, l i k * h * an_out i k =
      (∑ k ∈ inflow i, lam i k) / α i := by
    rw [hdiv, Finset.mul_sum, eq_div_iff hα, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [hlam k hk]; field_simp [hh]
  have h2 : ∑ k ∈ inflow i, ((dt / (α i * h ^ 2)) * (l i k * h * |an_in i k|)) • U k =
      ∑ k ∈ inflow i, (lam i k / α i) • U k := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [hlam k hk]; congr 1; field_simp [hα, hh]
  rw [h1, h2]

/-- General `(A.7)` (`\label{eqn:qnp12_appendix}`) neighborhood-average update identity and discrete
conservation on any finite index type `ι` and real module `E`. -/
theorem srd_general_update_eq [Fintype ι] [DecidableEq ι] {W M inflow : ι → Finset ι}
    {w : ι → ι → ℝ} {α : ι → ℝ} {lam : ι → ι → ℝ} {Q U_hat : ι → E} {j : ι}
    (hrec : ∀ i m, m ∈ W i ↔ i ∈ M m) (hV : ∀ m, weightedNeighborhoodVol M w α m ≠ 0)
    (hα : ∀ i ∈ M j, α i ≠ 0) (hw_nn : ∀ m, ∀ l ∈ W m, 0 ≤ w m l)
    (hsum : ∀ m, ∑ l ∈ W m, w m l = 1) (hsupp : ∀ m, j ∉ W m → w m j = 0)
    (hU_hat : ∀ i ∈ M j, U_hat i = srdInflowStep inflow lam α W w Q i) :
    weightedNeighborhoodVol M w α j • neighborhoodAvg M w α U_hat j =
        (∑ i ∈ M j, (w i j ^ 2 * (α i - ∑ k ∈ inflow i, lam i k) +
            w i j * ∑ k ∈ inflow i, w k j * lam i k)) • Q j +
          ∑ i ∈ M j, ((w i j - w i j ^ 2) * (α i - ∑ k ∈ inflow i, lam i k)) •
            restNeighborhoodAvg W w Q j i +
          ∑ i ∈ M j, w i j • ∑ k ∈ inflow i, (lam i k * (1 - w k j)) •
            restNeighborhoodAvg W w Q j k ∧
      ∑ i : ι, α i • stateRedistribute W w (neighborhoodAvg M w α U_hat) i =
        ∑ m : ι, α m • U_hat m :=
  ⟨neighborhoodAvg_advectStep_eq_restAvg (hV j) hα hw_nn hsum hsupp
      (fun i hi ↦ by simpa [srdInflowStep_apply] using hU_hat i hi),
    sum_smul_stateRedistribute_neighborhoodAvg hrec hsum hV U_hat⟩

/-- General `(A.7)` scalar `[lo, hi]` monotonicity (`\label{eqn:qnp12_appendix}`). -/
theorem srd_general_update_mem_Icc {W M inflow : ι → Finset ι} {w : ι → ι → ℝ} {α : ι → ℝ}
    {lam : ι → ι → ℝ} {Q U_hat : ι → ℝ} {j : ι} {lo hi : ℝ}
    (hV : 0 < weightedNeighborhoodVol M w α j) (hα : ∀ i ∈ M j, α i ≠ 0)
    (hw_nn : ∀ m, ∀ l ∈ W m, 0 ≤ w m l) (hsum : ∀ m, ∑ l ∈ W m, w m l = 1)
    (hsupp : ∀ m, j ∉ W m → w m j = 0)
    (hU_hat : ∀ i ∈ M j, U_hat i = srdInflowStep inflow lam α W w Q i)
    (hcQ : 0 ≤ ∑ i ∈ M j, (w i j ^ 2 * (α i - ∑ k ∈ inflow i, lam i k) +
      w i j * ∑ k ∈ inflow i, w k j * lam i k))
    (hcR : ∀ i ∈ M j, 0 ≤ (w i j - w i j ^ 2) * (α i - ∑ k ∈ inflow i, lam i k))
    (hcK : ∀ i ∈ M j, ∀ k ∈ inflow i, 0 ≤ w i j * (lam i k * (1 - w k j)))
    (hQ : ∀ m, Q m ∈ Set.Icc lo hi) :
    neighborhoodAvg M w α U_hat j ∈ Set.Icc lo hi :=
  neighborhoodAvg_advectStep_mem_Icc hV hα hw_nn hsum hsupp
    (fun i hi ↦ by simpa [srdInflowStep_apply, smul_eq_mul] using hU_hat i hi) hcQ hcR hcK hQ

end AppendixA1

/-! ### 3. Normal Merging General `(A.8)` on `Fin 6` (`eqn:weights_normalA`, `eqn:A8`) -/

section NormalMergeGeneral

/-- Canonical merging neighborhoods `M_j` on `Fin 6` (`M_0 = {0, 1}`, `M_j = {j}` otherwise). -/
def normalMergeM (j : Fin 6) : Finset (Fin 6) := if j = 0 then {0, 1} else {j}

theorem normalMergeM_def (j : Fin 6) :
    normalMergeM j = if j = 0 then {0, 1} else {j} := rfl

@[simp, grind =] theorem normalMergeM_zero : normalMergeM 0 = {0, 1} := rfl
@[simp, grind =] theorem normalMergeM_of_ne_zero {j : Fin 6} (hj : j ≠ 0) :
    normalMergeM j = {j} := by simp [normalMergeM_def, hj]

/-- Canonical update sets `W_i` on `Fin 6` (`W_1 = {0, 1}`, `W_i = {i}` otherwise). -/
def normalMergeW (i : Fin 6) : Finset (Fin 6) := if i = 1 then {0, 1} else {i}

theorem normalMergeW_def (i : Fin 6) :
    normalMergeW i = if i = 1 then {0, 1} else {i} := rfl

@[simp, grind =] theorem normalMergeW_one : normalMergeW 1 = {0, 1} := rfl
@[simp, grind =] theorem normalMergeW_of_ne_one {i : Fin 6} (hi : i ≠ 1) :
    normalMergeW i = {i} := by simp [normalMergeW_def, hi]

/-- Reciprocity between `normalMergeW` and `normalMergeM` on `Fin 6`. -/
theorem normalMerge_mem_W_iff (i j : Fin 6) : j ∈ normalMergeW i ↔ i ∈ normalMergeM j := by
  fin_cases i <;> fin_cases j <;> decide

/-- Canonical inflow neighbor sets on `Fin 6` (`inflow_0 = {2}`, `inflow_1 = {0, 5}`). -/
def normalMergeInflow (i : Fin 6) : Finset (Fin 6) :=
  if i = 0 then {2} else if i = 1 then {0, 5} else ∅

theorem normalMergeInflow_def (i : Fin 6) :
    normalMergeInflow i = if i = 0 then {2} else if i = 1 then {0, 5} else ∅ := rfl

@[simp, grind =] theorem normalMergeInflow_zero : normalMergeInflow 0 = {2} := rfl
@[simp, grind =] theorem normalMergeInflow_one : normalMergeInflow 1 = {0, 5} := rfl

/-- Original SRD weights `1 / |W_i|` on `normalMergeW` (`1` on `i ≠ 1`, `1/2` on `i = 1`). -/
noncomputable def origSRDNormalW (i j : Fin 6) : ℝ :=
  if j ∈ normalMergeW i then 1 / ((normalMergeW i).card : ℝ) else 0

theorem origSRDNormalW_def (i j : Fin 6) :
    origSRDNormalW i j = if j ∈ normalMergeW i then 1 / ((normalMergeW i).card : ℝ) else 0 := rfl

@[simp, grind =]
theorem origSRDNormalW_apply (i j : Fin 6) :
    origSRDNormalW i j =
      if j ∈ normalMergeW i then 1 / ((normalMergeW i).card : ℝ) else 0 := rfl

/-- Quadratic monotonicity multiplier `\label{eq:monotone_req}` for `Q 0` in `(A.8)`. -/
def normalMergeQuadCoeff (α0 α1 lam0 lam10 lam15 w10 : ℝ) : ℝ :=
  α0 - lam0 + w10 ^ 2 * (α1 - (lam10 + lam15)) + w10 * lam10

theorem normalMergeQuadCoeff_def (α0 α1 lam0 lam10 lam15 w10 : ℝ) :
    normalMergeQuadCoeff α0 α1 lam0 lam10 lam15 w10 =
      α0 - lam0 + w10 ^ 2 * (α1 - (lam10 + lam15)) + w10 * lam10 := rfl

@[simp, grind =]
theorem normalMergeQuadCoeff_apply (α0 α1 lam0 lam10 lam15 w10 : ℝ) :
    normalMergeQuadCoeff α0 α1 lam0 lam10 lam15 w10 =
      α0 - lam0 + w10 ^ 2 * (α1 - (lam10 + lam15)) + w10 * lam10 := rfl

/-- Exact identification of `(4.3)` (`\label{eqn:weights_normalA}`) with
`thresholdRedistWeight normalMergeW α (1 / 2)` on `Fin 6`. -/
theorem normalMergeW_eq_thresholdRedistWeight (α : Fin 6 → ℝ) :
    thresholdRedistWeight normalMergeW α (1 / 2) 0 0 = 1 ∧
      thresholdRedistWeight normalMergeW α (1 / 2) 1 0 = 1 - 2 * α 0 ∧
      thresholdRedistWeight normalMergeW α (1 / 2) 1 1 = 2 * α 0 ∧
      thresholdRedistWeight normalMergeW α (1 / 2) 0 1 = 0 ∧
      thresholdRedistWeight normalMergeW α (1 / 2) 2 0 = 0 ∧
      thresholdRedistWeight normalMergeW α (1 / 2) 5 0 = 0 ∧
      thresholdRedistWeight normalMergeW α (1 / 2) 5 1 = 0 := by
  have hW0 : normalMergeW 0 = {0} := normalMergeW_of_ne_one (by decide)
  have hW1 : normalMergeW 1 = {1, 0} := by rw [normalMergeW_one, Finset.pair_comm]
  have htwo := thresholdRedistWeight_two α (1 / 2) hW1 (by decide : (0 : Fin 6) ≠ 1)
  refine ⟨thresholdRedistWeight_singleton α (1 / 2) hW0, ?_, ?_,
    thresholdRedistWeight_of_notMem (by decide), thresholdRedistWeight_of_notMem (by decide),
    thresholdRedistWeight_of_notMem (by decide), thresholdRedistWeight_of_notMem (by decide)⟩
  · linarith [htwo.1]
  · linarith [htwo.2]

private lemma w_zero_zero_eq_one {W : Fin 6 → Finset (Fin 6)} {w : Fin 6 → Fin 6 → ℝ}
    (hW0 : W 0 = {0}) (hsum0 : ∑ l ∈ W 0, w 0 l = 1) : w 0 0 = 1 := by
  simpa [hW0] using hsum0

private lemma w_one_add_eq_one {W : Fin 6 → Finset (Fin 6)} {w : Fin 6 → Fin 6 → ℝ}
    (hW1 : W 1 = {0, 1}) (hsum1 : ∑ l ∈ W 1, w 1 l = 1) : w 1 0 + w 1 1 = 1 := by
  rw [hW1, Finset.sum_pair (by decide : (0 : Fin 6) ≠ 1)] at hsum1; exact hsum1

private lemma smul_sub_sq_restAvg_one {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {W : Fin 6 → Finset (Fin 6)} {w : Fin 6 → Fin 6 → ℝ}
    (hw1 : ∀ l ∈ W 1, 0 ≤ w 1 l) (hsum1 : ∑ l ∈ W 1, w 1 l = 1) (hW1 : W 1 = {0, 1})
    (Q : Fin 6 → E) :
    (w 1 0 - w 1 0 ^ 2) • restNeighborhoodAvg W w Q 0 1 = (w 1 0 - w 1 0 ^ 2) • Q 1 ∧
      (w 1 1 - w 1 1 ^ 2) • restNeighborhoodAvg W w Q 1 1 = (w 1 1 - w 1 1 ^ 2) • Q 0 := by
  have hw_add := w_one_add_eq_one hW1 hsum1
  have hsmul0 := smul_restNeighborhoodAvg (j := (0 : Fin 6)) (i := 1) hw1 hsum1 (by simp [hW1]) Q
  have hsmul1 := smul_restNeighborhoodAvg (j := (1 : Fin 6)) (i := 1) hw1 hsum1 (by simp [hW1]) Q
  have her0 : (W 1).erase 0 = {1} := by rw [hW1]; decide
  have her1 : (W 1).erase 1 = {0} := by rw [hW1]; decide
  rw [restStateRedistribute_def, her0, Finset.sum_singleton, show w 1 1 = 1 - w 1 0 by linarith]
    at hsmul0
  rw [restStateRedistribute_def, her1, Finset.sum_singleton, show w 1 0 = 1 - w 1 1 by linarith]
    at hsmul1
  refine ⟨?_, ?_⟩
  · calc (w 1 0 - w 1 0 ^ 2) • restNeighborhoodAvg W w Q 0 1
        = w 1 0 • ((1 - w 1 0) • restNeighborhoodAvg W w Q 0 1) := by rw [smul_smul]; congr 1; ring
      _ = (w 1 0 - w 1 0 ^ 2) • Q 1 := by rw [hsmul0, smul_smul]; congr 1; ring
  · calc (w 1 1 - w 1 1 ^ 2) • restNeighborhoodAvg W w Q 1 1
        = w 1 1 • ((1 - w 1 1) • restNeighborhoodAvg W w Q 1 1) := by rw [smul_smul]; congr 1; ring
      _ = (w 1 1 - w 1 1 ^ 2) • Q 0 := by rw [hsmul1, smul_smul]; congr 1; ring

/-- First equation of `(A.8)` (`\label{eqn:A8}`) on `Fin 6` for neighborhood `0`. -/
theorem normalMerge_neighborhoodAvg_zero_eq {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {W : Fin 6 → Finset (Fin 6)} {w : Fin 6 → Fin 6 → ℝ} {α : Fin 6 → ℝ}
    {lam : Fin 6 → Fin 6 → ℝ} {Q U_hat : Fin 6 → E}
    (hV0 : weightedNeighborhoodVol normalMergeM w α 0 ≠ 0) (hα0 : α 0 ≠ 0) (hα1 : α 1 ≠ 0)
    (hw_nn : ∀ m, ∀ l ∈ W m, 0 ≤ w m l) (hsum : ∀ m, ∑ l ∈ W m, w m l = 1)
    (hW0 : W 0 = {0}) (hW1 : W 1 = {0, 1}) (h02 : 0 ∉ W 2) (h05 : 0 ∉ W 5)
    (hsupp0 : ∀ m, 0 ∉ W m → w m 0 = 0)
    (hU_hat : ∀ i ∈ normalMergeM 0, U_hat i = srdInflowStep normalMergeInflow lam α W w Q i) :
    weightedNeighborhoodVol normalMergeM w α 0 • neighborhoodAvg normalMergeM w α U_hat 0 =
      normalMergeQuadCoeff (α 0) (α 1) (lam 0 2) (lam 1 0) (lam 1 5) (w 1 0) • Q 0 +
        ((w 1 0 - w 1 0 ^ 2) * (α 1 - (lam 1 0 + lam 1 5))) • Q 1 +
        lam 0 2 • stateRedistribute W w Q 2 +
        (w 1 0 * lam 1 5) • stateRedistribute W w Q 5 := by
  have hα : ∀ i ∈ normalMergeM 0, α i ≠ 0 := fun i hi ↦ by
    rw [normalMergeM_zero, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> assumption
  have heq := neighborhoodAvg_advectStep_eq_restAvg hV0 hα hw_nn hsum hsupp0
    (fun i hi ↦ by simpa [srdInflowStep_apply] using hU_hat i hi)
  have hw00 : w 0 0 = 1 := w_zero_zero_eq_one hW0 (hsum 0)
  have hw20 : w 2 0 = 0 := hsupp0 2 h02
  have hw50 : w 5 0 = 0 := hsupp0 5 h05
  have hrest1 := (smul_sub_sq_restAvg_one (hw_nn 1) (hsum 1) hW1 Q).1
  have hrest2 := restNeighborhoodAvg_of_notMem h02 hw20 Q
  have hrest5 := restNeighborhoodAvg_of_notMem h05 hw50 Q
  rw [heq, normalMergeM_zero, Finset.sum_pair (by decide : (0 : Fin 6) ≠ 1),
    Finset.sum_pair (by decide : (0 : Fin 6) ≠ 1),
    Finset.sum_pair (by decide : (0 : Fin 6) ≠ 1)]
  simp only [normalMergeInflow_zero, normalMergeInflow_one, Finset.sum_singleton,
    Finset.sum_pair (by decide : (0 : Fin 6) ≠ 5), hw00, hw20, hw50, hrest2, hrest5,
    normalMergeQuadCoeff_apply]
  have hr1 : ((w 1 0 - w 1 0 ^ 2) * (α 1 - (lam 1 0 + lam 1 5))) •
      restNeighborhoodAvg W w Q 0 1 =
      ((w 1 0 - w 1 0 ^ 2) * (α 1 - (lam 1 0 + lam 1 5))) • Q 1 := by
    rw [mul_comm, ← smul_smul, hrest1, smul_smul]
  rw [hr1]; module

/-- Second equation of `(A.8)` (`\label{eqn:A8}`) on `Fin 6` for neighborhood `1`. -/
theorem normalMerge_neighborhoodAvg_one_eq {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {W : Fin 6 → Finset (Fin 6)} {w : Fin 6 → Fin 6 → ℝ} {α : Fin 6 → ℝ}
    {lam : Fin 6 → Fin 6 → ℝ} {Q U_hat : Fin 6 → E}
    (hV1 : weightedNeighborhoodVol normalMergeM w α 1 ≠ 0) (hα1 : α 1 ≠ 0)
    (hw_nn : ∀ m, ∀ l ∈ W m, 0 ≤ w m l) (hsum : ∀ m, ∑ l ∈ W m, w m l = 1)
    (hW0 : W 0 = {0}) (hW1 : W 1 = {0, 1}) (h15 : 1 ∉ W 5)
    (hsupp1 : ∀ m, 1 ∉ W m → w m 1 = 0)
    (hU_hat : ∀ i ∈ normalMergeM 1, U_hat i = srdInflowStep normalMergeInflow lam α W w Q i) :
    weightedNeighborhoodVol normalMergeM w α 1 • neighborhoodAvg normalMergeM w α U_hat 1 =
      (w 1 1 ^ 2 * (α 1 - (lam 1 0 + lam 1 5))) • Q 1 +
        ((w 1 1 - w 1 1 ^ 2) * (α 1 - (lam 1 0 + lam 1 5)) + w 1 1 * lam 1 0) • Q 0 +
        (w 1 1 * lam 1 5) • stateRedistribute W w Q 5 := by
  have hα : ∀ i ∈ normalMergeM 1, α i ≠ 0 := fun i hi ↦ by
    rw [normalMergeM_of_ne_zero (by decide), Finset.mem_singleton] at hi; rw [hi]; exact hα1
  have heq := neighborhoodAvg_advectStep_eq_restAvg hV1 hα hw_nn hsum hsupp1
    (fun i hi ↦ by simpa [srdInflowStep_apply] using hU_hat i hi)
  have h10 : (1 : Fin 6) ∉ W 0 := by rw [hW0]; decide
  have hw00 : w 0 0 = 1 := w_zero_zero_eq_one hW0 (hsum 0)
  have hw01 : w 0 1 = 0 := hsupp1 0 h10
  have hw51 : w 5 1 = 0 := hsupp1 5 h15
  have hrest1 := (smul_sub_sq_restAvg_one (hw_nn 1) (hsum 1) hW1 Q).2
  have hrest0 : restNeighborhoodAvg W w Q 1 0 = Q 0 := by
    rw [restNeighborhoodAvg_of_notMem h10 hw01 Q, stateRedistribute_def, hW0,
      Finset.sum_singleton, hw00, one_smul]
  have hrest5 := restNeighborhoodAvg_of_notMem h15 hw51 Q
  rw [heq, normalMergeM_of_ne_zero (by decide), Finset.sum_singleton, Finset.sum_singleton,
    Finset.sum_singleton]
  simp only [normalMergeInflow_one, Finset.sum_pair (by decide : (0 : Fin 6) ≠ 5),
    hw01, hw51, hrest0, hrest5]
  have hr1 : ((w 1 1 - w 1 1 ^ 2) * (α 1 - (lam 1 0 + lam 1 5))) •
      restNeighborhoodAvg W w Q 1 1 =
      ((w 1 1 - w 1 1 ^ 2) * (α 1 - (lam 1 0 + lam 1 5))) • Q 0 := by
    rw [mul_comm, ← smul_smul, hrest1, smul_smul]
  rw [hr1]; module

/-- Invariant-domain (`Set.Icc lo hi`) monotonicity for BOTH neighborhoods `0` and `1` in `(A.8)`
(`\label{eq:monotone_req}`), proved via `neighborhoodAvg_advectStep_mem_Icc`. -/
theorem normalMerge_monotoneReq_mem_Icc {W : Fin 6 → Finset (Fin 6)} {w : Fin 6 → Fin 6 → ℝ}
    {α : Fin 6 → ℝ} {lam : Fin 6 → Fin 6 → ℝ} {Q U_hat : Fin 6 → ℝ} {lo hi : ℝ}
    (hα0 : 0 < α 0) (hα1 : 0 < α 1) (hcfl1 : lam 1 0 + lam 1 5 ≤ α 1)
    (hlam02 : 0 ≤ lam 0 2) (hlam10 : 0 ≤ lam 1 0) (hlam15 : 0 ≤ lam 1 5)
    (hw_nn : ∀ m, ∀ l ∈ W m, 0 ≤ w m l) (hsum : ∀ m, ∑ l ∈ W m, w m l = 1)
    (hW0 : W 0 = {0}) (hW1 : W 1 = {0, 1}) (hw11_pos : 0 < w 1 1)
    (h02 : 0 ∉ W 2) (h05 : 0 ∉ W 5) (h15 : 1 ∉ W 5)
    (hsupp0 : ∀ m, 0 ∉ W m → w m 0 = 0) (hsupp1 : ∀ m, 1 ∉ W m → w m 1 = 0)
    (hU_hat : ∀ i ∈ normalMergeM 0, U_hat i = srdInflowStep normalMergeInflow lam α W w Q i)
    (hmono : 0 ≤ normalMergeQuadCoeff (α 0) (α 1) (lam 0 2) (lam 1 0) (lam 1 5) (w 1 0))
    (hQ : ∀ m, Q m ∈ Set.Icc lo hi) :
    neighborhoodAvg normalMergeM w α U_hat 0 ∈ Set.Icc lo hi ∧
      neighborhoodAvg normalMergeM w α U_hat 1 ∈ Set.Icc lo hi := by
  have hw00 : w 0 0 = 1 := w_zero_zero_eq_one hW0 (hsum 0)
  have hw_add : w 1 0 + w 1 1 = 1 := w_one_add_eq_one hW1 (hsum 1)
  have hw10_nn : 0 ≤ w 1 0 := hw_nn 1 0 (by simp [hW1])
  have hw10_le : w 1 0 ≤ 1 := by linarith [hw11_pos]
  have hw11_le : w 1 1 ≤ 1 := by linarith
  have h10 : (1 : Fin 6) ∉ W 0 := by rw [hW0]; decide
  have hm10 : normalMergeM 1 ⊆ normalMergeM 0 := by decide
  have hα_nz : ∀ i ∈ normalMergeM 0, α i ≠ 0 := fun i hi ↦ by
    rw [normalMergeM_zero, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> linarith
  have hU_m0 : ∀ i ∈ normalMergeM 0,
      U_hat i = (1 - (∑ k ∈ normalMergeInflow i, lam i k) / α i) * stateRedistribute W w Q i +
        ∑ k ∈ normalMergeInflow i, (lam i k / α i) * stateRedistribute W w Q k :=
    fun i hi ↦ by simpa [srdInflowStep_apply, smul_eq_mul] using hU_hat i hi
  have hV0 : 0 < weightedNeighborhoodVol normalMergeM w α 0 := by
    rw [weightedNeighborhoodVol_def, normalMergeM_zero, Finset.sum_pair (by decide), hw00, one_mul]
    nlinarith
  have hV1 : 0 < weightedNeighborhoodVol normalMergeM w α 1 := by
    rw [weightedNeighborhoodVol_def, normalMergeM_of_ne_zero (by decide), Finset.sum_singleton]
    exact mul_pos hw11_pos hα1
  constructor
  · refine neighborhoodAvg_advectStep_mem_Icc hV0 hα_nz hw_nn hsum hsupp0 hU_m0 ?_ ?_ ?_ hQ
    · rw [normalMergeM_zero, Finset.sum_pair (by decide)]
      simp only [normalMergeInflow_zero, normalMergeInflow_one, Finset.sum_singleton,
        Finset.sum_pair (by decide : (0 : Fin 6) ≠ 5), hw00, hsupp0 2 h02, hsupp0 5 h05]
      linarith [normalMergeQuadCoeff_apply (α 0) (α 1) (lam 0 2) (lam 1 0) (lam 1 5) (w 1 0)]
    · intro i hi; rw [normalMergeM_zero, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl
      · simp [hw00]
      · simp only [normalMergeInflow_one, Finset.sum_pair (by decide : (0 : Fin 6) ≠ 5)]
        nlinarith [show 0 ≤ w 1 0 - w 1 0 ^ 2 by nlinarith]
    · intro i hi k hk; rw [normalMergeM_zero, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl
      · simp only [normalMergeInflow_zero, Finset.mem_singleton] at hk
        subst hk; rw [hw00, hsupp0 2 h02]; linarith
      · simp only [normalMergeInflow_one, Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl
        · rw [hw00]; simp
        · rw [hsupp0 5 h05]; nlinarith
  · refine neighborhoodAvg_advectStep_mem_Icc hV1 (fun i hi ↦ hα_nz i (hm10 hi))
      hw_nn hsum hsupp1 (fun i hi ↦ hU_m0 i (hm10 hi)) ?_ ?_ ?_ hQ
    · rw [normalMergeM_of_ne_zero (by decide), Finset.sum_singleton]
      simp only [normalMergeInflow_one, Finset.sum_pair (by decide : (0 : Fin 6) ≠ 5),
        hsupp1 0 h10, hsupp1 5 h15]
      nlinarith [hw11_pos]
    · intro i hi; rw [normalMergeM_of_ne_zero (by decide), Finset.mem_singleton] at hi; subst hi
      simp only [normalMergeInflow_one, Finset.sum_pair (by decide : (0 : Fin 6) ≠ 5)]
      nlinarith [show 0 ≤ w 1 1 - w 1 1 ^ 2 by nlinarith [hw11_pos]]
    · intro i hi k hk; rw [normalMergeM_of_ne_zero (by decide), Finset.mem_singleton] at hi
      subst hi; simp only [normalMergeInflow_one, Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl
      · rw [hsupp1 0 h10]; nlinarith [hw11_pos]
      · rw [hsupp1 5 h15]; nlinarith [hw11_pos]

private lemma normalMerge_threshold_props (α : Fin 6 → ℝ) (h0 : 0 < α 0) (hle : α 0 ≤ 1 / 2) :
    (∀ m, ∀ l ∈ normalMergeW m, 0 ≤ thresholdRedistWeight normalMergeW α (1 / 2) m l) ∧
      (∀ m, ∑ l ∈ normalMergeW m, thresholdRedistWeight normalMergeW α (1 / 2) m l = 1) ∧
      0 < thresholdRedistWeight normalMergeW α (1 / 2) 1 1 ∧
      (∀ m j, j ∉ normalMergeW m → thresholdRedistWeight normalMergeW α (1 / 2) m j = 0) := by
  refine ⟨fun m l _ ↦ thresholdRedistWeight_nonneg (by fin_cases m <;> decide) (by norm_num) ?_ l,
    fun m ↦ sum_thresholdRedistWeight_eq_one α (1 / 2) (by fin_cases m <;> decide),
    ?_, fun _ _ hj ↦ thresholdRedistWeight_of_notMem hj⟩
  · intro k hk
    have hk0 : k = 0 := by revert hk; revert k; fin_cases m <;> decide
    subst hk0; exact ⟨h0.le, hle⟩
  · rw [(normalMergeW_eq_thresholdRedistWeight α).2.2.1]; linarith

private lemma origSRDNormalW_props :
    (∀ m, ∀ l ∈ normalMergeW m, 0 ≤ origSRDNormalW m l) ∧
      (∀ m, ∑ l ∈ normalMergeW m, origSRDNormalW m l = 1) ∧
      0 < origSRDNormalW 1 1 ∧
      (∀ m j, j ∉ normalMergeW m → origSRDNormalW m j = 0) :=
  ⟨fun _ _ hl ↦ by simp [origSRDNormalW_apply, hl],
   fun m ↦ by fin_cases m <;> simp [origSRDNormalW_apply, normalMergeW_def]; norm_num,
   by simp [origSRDNormalW_apply],
   fun _ _ hj ↦ by simp [origSRDNormalW_apply, hj]⟩

private lemma normalMerge_cfg_mem_Icc {w : Fin 6 → Fin 6 → ℝ} {α : Fin 6 → ℝ}
    {lam : Fin 6 → Fin 6 → ℝ} {Q U_hat : Fin 6 → ℝ} {lo hi : ℝ}
    (hα0 : 0 < α 0) (hα1 : 0 < α 1) (hcfl1 : lam 1 0 + lam 1 5 ≤ α 1)
    (hlam02 : 0 ≤ lam 0 2) (hlam10 : 0 ≤ lam 1 0) (hlam15 : 0 ≤ lam 1 5)
    (hw_nn : ∀ m, ∀ l ∈ normalMergeW m, 0 ≤ w m l)
    (hsum : ∀ m, ∑ l ∈ normalMergeW m, w m l = 1) (hw11_pos : 0 < w 1 1)
    (hsupp : ∀ m j, j ∉ normalMergeW m → w m j = 0)
    (hU_hat : ∀ i ∈ normalMergeM 0,
      U_hat i = srdInflowStep normalMergeInflow lam α normalMergeW w Q i)
    (hmono : 0 ≤ normalMergeQuadCoeff (α 0) (α 1) (lam 0 2) (lam 1 0) (lam 1 5) (w 1 0))
    (hQ : ∀ m, Q m ∈ Set.Icc lo hi) :
    neighborhoodAvg normalMergeM w α U_hat 0 ∈ Set.Icc lo hi ∧
      neighborhoodAvg normalMergeM w α U_hat 1 ∈ Set.Icc lo hi :=
  normalMerge_monotoneReq_mem_Icc hα0 hα1 hcfl1 hlam02 hlam10 hlam15 hw_nn hsum
    (normalMergeW_of_ne_one (by decide)) normalMergeW_one hw11_pos
    (by decide) (by decide) (by decide)
    (fun m hm ↦ hsupp m 0 hm) (fun m hm ↦ hsupp m 1 hm) hU_hat hmono hQ

private lemma normalMerge_zero_neg_witness {w : Fin 6 → Fin 6 → ℝ} {α : Fin 6 → ℝ}
    {lamM : Fin 6 → Fin 6 → ℝ}
    (hα0 : 0 < α 0) (hα1 : 0 < α 1) (hV0 : 0 < weightedNeighborhoodVol normalMergeM w α 0)
    (hw_nn : ∀ m, ∀ l ∈ normalMergeW m, 0 ≤ w m l)
    (hsum : ∀ m, ∑ l ∈ normalMergeW m, w m l = 1)
    (hsupp0 : ∀ m, 0 ∉ normalMergeW m → w m 0 = 0)
    (hneg_c : normalMergeQuadCoeff (α 0) (α 1) (lamM 0 2) (lamM 1 0) (lamM 1 5) (w 1 0) < 0) :
    let Q : Fin 6 → ℝ := fun m ↦ if m = 0 then 1 else 0
    (∀ m, Q m ∈ Set.Icc (0 : ℝ) 1) ∧
      neighborhoodAvg normalMergeM w α
        (srdInflowStep normalMergeInflow lamM α normalMergeW w Q) 0 < 0 ∧
      neighborhoodAvg normalMergeM w α
        (srdInflowStep normalMergeInflow lamM α normalMergeW w Q) 0 ∉ Set.Icc (0 : ℝ) 1 := by
  intro Q
  have hQ : ∀ m, Q m ∈ Set.Icc (0 : ℝ) 1 := fun m ↦ by dsimp only [Q]; split_ifs <;> norm_num
  have havg := normalMerge_neighborhoodAvg_zero_eq (E := ℝ) (lam := lamM) (Q := Q)
    (U_hat := srdInflowStep normalMergeInflow lamM α normalMergeW w Q)
    hV0.ne' hα0.ne' hα1.ne' hw_nn hsum
    (normalMergeW_of_ne_one (by decide)) normalMergeW_one (by decide) (by decide) hsupp0
    (fun _ _ ↦ rfl)
  have hst2 : stateRedistribute normalMergeW w Q 2 = 0 := by
    rw [stateRedistribute_def, normalMergeW_of_ne_one (by decide), Finset.sum_singleton]; simp [Q]
  have hst5 : stateRedistribute normalMergeW w Q 5 = 0 := by
    rw [stateRedistribute_def, normalMergeW_of_ne_one (by decide), Finset.sum_singleton]; simp [Q]
  simp only [smul_eq_mul, hst2, hst5] at havg
  have hQ0 : Q 0 = 1 := rfl
  have hQ1 : Q 1 = 0 := by simp [Q]
  rw [hQ0, hQ1] at havg
  have hneg : neighborhoodAvg normalMergeM w α
      (srdInflowStep normalMergeInflow lamM α normalMergeW w Q) 0 < 0 := by nlinarith
  exact ⟨hQ, hneg, fun hm ↦ hneg.not_ge hm.1⟩

end NormalMergeGeneral

/-! ### 4. Property 3: Cut Cell Configuration 1 (`sec:aprop3`, `eqn:ineq`, `eqn:ineq2`) -/

section CutCellConfig1

/-- Cut-cell volume fractions `α` for Configuration 1 (`α_0 = (l02 + l03)/2`, `α_1 = 1`). -/
noncomputable def cfg1Alpha (l02 l03 : ℝ) (i : Fin 6) : ℝ :=
  if i = 0 then (l02 + l03) / 2 else 1

theorem cfg1Alpha_def (l02 l03 : ℝ) :
    cfg1Alpha l02 l03 = fun i ↦ if i = 0 then (l02 + l03) / 2 else 1 := rfl

@[simp, grind =]
theorem cfg1Alpha_apply (l02 l03 : ℝ) (i : Fin 6) :
    cfg1Alpha l02 l03 i = if i = 0 then (l02 + l03) / 2 else 1 := rfl

/-- Inflow CFL numbers `λ_{i, k}` for Configuration 1 with `dt_h = cfl / (1 + l02 - l03)`. -/
noncomputable def cfg1Lam (l02 l03 cfl : ℝ) (i k : Fin 6) : ℝ :=
  if i = 0 then (if k = 2 then cfl / (1 + l02 - l03) * l02 else 0)
  else if i = 1 then
    if k = 0 then cfl / (1 + l02 - l03) * (l02 - l03)
    else if k = 5 then cfl / (1 + l02 - l03) else 0
  else 0

theorem cfg1Lam_def (l02 l03 cfl : ℝ) :
    cfg1Lam l02 l03 cfl = fun i k ↦
      if i = 0 then (if k = 2 then cfl / (1 + l02 - l03) * l02 else 0)
      else if i = 1 then
        if k = 0 then cfl / (1 + l02 - l03) * (l02 - l03)
        else if k = 5 then cfl / (1 + l02 - l03) else 0
      else 0 := rfl

@[simp, grind =]
theorem cfg1Lam_apply (l02 l03 cfl : ℝ) (i k : Fin 6) :
    cfg1Lam l02 l03 cfl i k =
      if i = 0 then (if k = 2 then cfl / (1 + l02 - l03) * l02 else 0)
      else if i = 1 then
        if k = 0 then cfl / (1 + l02 - l03) * (l02 - l03)
        else if k = 5 then cfl / (1 + l02 - l03) else 0
      else 0 := rfl

/-- Exact identity `α_1 - λ_1 = 1 - cfl ≥ 0` in Configuration 1. -/
theorem cfg1_alpha1_sub_lam1 {l02 l03 cfl : ℝ} (hl : l03 ≤ l02) (hcfl1 : cfl ≤ 1) :
    cfg1Alpha l02 l03 1 - (cfg1Lam l02 l03 cfl 1 0 + cfg1Lam l02 l03 cfl 1 5) = 1 - cfl ∧
      0 ≤ cfg1Alpha l02 l03 1 - (cfg1Lam l02 l03 cfl 1 0 + cfg1Lam l02 l03 cfl 1 5) := by
  have hden : 1 + l02 - l03 ≠ 0 := by linarith
  have heq : cfg1Alpha l02 l03 1 - (cfg1Lam l02 l03 cfl 1 0 + cfg1Lam l02 l03 cfl 1 5) =
      1 - cfl := by
    simp only [cfg1Alpha_apply, cfg1Lam_apply]; norm_num; field_simp [hden]; ring
  exact ⟨heq, by linarith⟩

/-- Nonnegativity of `\label{eq:monotone_req}` for Configuration 1 with `N_1 = 2` threshold weights
without dividing by `l02 - l03`. -/
theorem cfg1_threshold_monotoneReq_nonneg {l02 l03 cfl : ℝ} (hl3 : 0 ≤ l03) (hl : l03 ≤ l02)
    (hlsum : l02 + l03 ≤ 1) (hcfl0 : 0 ≤ cfl) (hcfl1 : cfl ≤ 1) :
    0 ≤ normalMergeQuadCoeff (cfg1Alpha l02 l03 0) (cfg1Alpha l02 l03 1)
      (cfg1Lam l02 l03 cfl 0 2) (cfg1Lam l02 l03 cfl 1 0) (cfg1Lam l02 l03 cfl 1 5)
      (thresholdRedistWeight normalMergeW (cfg1Alpha l02 l03) (1 / 2) 1 0) := by
  have hw10 := (normalMergeW_eq_thresholdRedistWeight (cfg1Alpha l02 l03)).2.1
  have hden : 0 < 1 + l02 - l03 := by linarith
  have hsub := cfg1_alpha1_sub_lam1 hl hcfl1
  have hid : (1 + l02 - l03) * (cfg1Alpha l02 l03 0 - cfg1Lam l02 l03 cfl 0 2 +
        (1 - 2 * cfg1Alpha l02 l03 0) * cfg1Lam l02 l03 cfl 1 0) =
      (1 - cfl) * ((1 + l02 - l03) * (l02 + l03) / 2) +
        cfl * ((l02 - l03) * (1 - l02 - l03) / 2) := by
    simp only [cfg1Alpha_apply, cfg1Lam_apply]; norm_num; field_simp [hden.ne']; ring
  have hrhs : 0 ≤ (1 - cfl) * ((1 + l02 - l03) * (l02 + l03) / 2) +
      cfl * ((l02 - l03) * (1 - l02 - l03) / 2) :=
    add_nonneg
      (mul_nonneg (by linarith) (div_nonneg (mul_nonneg hden.le (by linarith)) (by norm_num)))
      (mul_nonneg hcfl0 (div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num)))
  rw [normalMergeQuadCoeff_apply, hw10]
  have hq : 0 ≤ (1 - 2 * cfg1Alpha l02 l03 0) ^ 2 *
      (cfg1Alpha l02 l03 1 - (cfg1Lam l02 l03 cfl 1 0 + cfg1Lam l02 l03 cfl 1 5)) :=
    mul_nonneg (sq_nonneg _) hsub.2
  nlinarith

/-- Full `Set.Icc lo hi` monotonicity for Configuration 1 with `N_1 = 2` threshold weights. -/
theorem cfg1_threshold_mem_Icc {l02 l03 cfl lo hi : ℝ} (hl3 : 0 ≤ l03) (hl : l03 ≤ l02)
    (hlpos : 0 < l02 + l03) (hlsum : l02 + l03 ≤ 1) (hcfl0 : 0 ≤ cfl) (hcfl1 : cfl ≤ 1)
    {Q U_hat : Fin 6 → ℝ}
    (hU_hat : ∀ i ∈ normalMergeM 0, U_hat i = srdInflowStep normalMergeInflow (cfg1Lam l02 l03 cfl)
      (cfg1Alpha l02 l03) normalMergeW (thresholdRedistWeight normalMergeW (cfg1Alpha l02 l03)
      (1 / 2)) Q i)
    (hQ : ∀ m, Q m ∈ Set.Icc lo hi) :
    neighborhoodAvg normalMergeM (thresholdRedistWeight normalMergeW (cfg1Alpha l02 l03) (1 / 2))
        (cfg1Alpha l02 l03) U_hat 0 ∈ Set.Icc lo hi ∧
      neighborhoodAvg normalMergeM (thresholdRedistWeight normalMergeW (cfg1Alpha l02 l03) (1 / 2))
        (cfg1Alpha l02 l03) U_hat 1 ∈ Set.Icc lo hi := by
  have hw := normalMerge_threshold_props (cfg1Alpha l02 l03) (by simp; linarith) (by simp; linarith)
  have hden : 0 < 1 + l02 - l03 := by linarith
  have hdt : 0 ≤ cfl / (1 + l02 - l03) := div_nonneg hcfl0 hden.le
  refine normalMerge_cfg_mem_Icc (by simp; linarith) (by simp)
    (by linarith [(cfg1_alpha1_sub_lam1 hl hcfl1).2])
    (by simp only [cfg1Lam_apply]; norm_num; exact mul_nonneg hdt (by linarith))
    (by simp only [cfg1Lam_apply]; norm_num; exact mul_nonneg hdt (by linarith))
    (by simp only [cfg1Lam_apply]; norm_num; exact hdt)
    hw.1 hw.2.1 hw.2.2.1 hw.2.2.2 hU_hat
    (cfg1_threshold_monotoneReq_nonneg hl3 hl hlsum hcfl0 hcfl1) hQ

/-- Nonnegativity of `\label{eq:monotone_req}` for Configuration 1 with original SRD weights
(`w_{1,0} = 1/2`) across all `0 ≤ l03 ≤ l02 ≤ 1`, `0 < l02 + l03`, `0 ≤ cfl ≤ 1`. -/
theorem cfg1_origSRD_monotoneReq_nonneg {l02 l03 cfl : ℝ} (hl3 : 0 ≤ l03) (hl : l03 ≤ l02)
    (hcfl0 : 0 ≤ cfl) (hcfl1 : cfl ≤ 1) :
    0 ≤ normalMergeQuadCoeff (cfg1Alpha l02 l03 0) (cfg1Alpha l02 l03 1)
      (cfg1Lam l02 l03 cfl 0 2) (cfg1Lam l02 l03 cfl 1 0) (cfg1Lam l02 l03 cfl 1 5)
      (origSRDNormalW 1 0) := by
  have hw10 : origSRDNormalW 1 0 = 1 / 2 := by simp [origSRDNormalW_apply]
  have hden : 0 < 1 + l02 - l03 := by linarith
  have hsub := cfg1_alpha1_sub_lam1 hl hcfl1
  have hid : (1 + l02 - l03) * (cfg1Alpha l02 l03 0 - cfg1Lam l02 l03 cfl 0 2 +
        (1 / 2) * cfg1Lam l02 l03 cfl 1 0) =
      (1 - cfl) * ((1 + l02 - l03) * (l02 + l03) / 2) +
        cfl * ((l02 - l03) * (l02 + l03) / 2) := by
    simp only [cfg1Alpha_apply, cfg1Lam_apply]; norm_num; field_simp [hden.ne']; ring
  have hrhs : 0 ≤ (1 - cfl) * ((1 + l02 - l03) * (l02 + l03) / 2) +
      cfl * ((l02 - l03) * (l02 + l03) / 2) :=
    add_nonneg
      (mul_nonneg (by linarith) (div_nonneg (mul_nonneg hden.le (by linarith)) (by norm_num)))
      (mul_nonneg hcfl0 (div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num)))
  rw [normalMergeQuadCoeff_apply, hw10]
  have hq : 0 ≤ (1 / 2 : ℝ) ^ 2 *
      (cfg1Alpha l02 l03 1 - (cfg1Lam l02 l03 cfl 1 0 + cfg1Lam l02 l03 cfl 1 5)) :=
    mul_nonneg (by norm_num) hsub.2
  nlinarith

/-- Full `Set.Icc lo hi` monotonicity for Configuration 1 with original SRD weights. -/
theorem cfg1_origSRD_mem_Icc {l02 l03 cfl lo hi : ℝ} (hl3 : 0 ≤ l03) (hl : l03 ≤ l02)
    (hlpos : 0 < l02 + l03) (hcfl0 : 0 ≤ cfl) (hcfl1 : cfl ≤ 1) {Q U_hat : Fin 6 → ℝ}
    (hU_hat : ∀ i ∈ normalMergeM 0, U_hat i = srdInflowStep normalMergeInflow (cfg1Lam l02 l03 cfl)
      (cfg1Alpha l02 l03) normalMergeW origSRDNormalW Q i)
    (hQ : ∀ m, Q m ∈ Set.Icc lo hi) :
    neighborhoodAvg normalMergeM origSRDNormalW (cfg1Alpha l02 l03) U_hat 0 ∈ Set.Icc lo hi ∧
      neighborhoodAvg normalMergeM origSRDNormalW (cfg1Alpha l02 l03) U_hat 1 ∈ Set.Icc lo hi := by
  have hw := origSRDNormalW_props
  have hden : 0 < 1 + l02 - l03 := by linarith
  have hdt : 0 ≤ cfl / (1 + l02 - l03) := div_nonneg hcfl0 hden.le
  refine normalMerge_cfg_mem_Icc (by simp; linarith) (by simp)
    (by linarith [(cfg1_alpha1_sub_lam1 hl hcfl1).2])
    (by simp only [cfg1Lam_apply]; norm_num; exact mul_nonneg hdt (by linarith))
    (by simp only [cfg1Lam_apply]; norm_num; exact mul_nonneg hdt (by linarith))
    (by simp only [cfg1Lam_apply]; norm_num; exact hdt)
    hw.1 hw.2.1 hw.2.2.1 hw.2.2.2 hU_hat
    (cfg1_origSRD_monotoneReq_nonneg hl3 hl hcfl0 hcfl1) hQ

/-- Exact equality `(λ_0 - α_0) / λ_{1,0} = 1 / 2 - α_0` (`\label{eqn:ineq2}`) when `l03 < l02`
and `cfl = 1`. -/
theorem cfg1_threshold_ratio_eq_of_cfl_one {l02 l03 : ℝ} (hl : l03 < l02) :
    (cfg1Lam l02 l03 1 0 2 - cfg1Alpha l02 l03 0) / cfg1Lam l02 l03 1 1 0 =
      1 / 2 - cfg1Alpha l02 l03 0 := by
  have hdiff : l02 - l03 ≠ 0 := sub_ne_zero.mpr hl.ne'
  have hden : 1 + l02 - l03 ≠ 0 := by linarith
  simp only [cfg1Alpha_apply, cfg1Lam_apply]; norm_num; field_simp [hdiff, hden]; ring

/-- Negative witness for the `αβ` scheme in Configuration 1 (`w_{1,0} = (1/2) * (1/2 - α_0)`). -/
theorem cfg1_alphaBeta_lt_ratio_and_monotoneReq_neg {l02 l03 : ℝ} (hl : l03 < l02)
    (hlsum : l02 + l03 < 1) :
    let α0 := cfg1Alpha l02 l03 0
    let w10 := (1 / 2 : ℝ) * (1 / 2 - α0)
    w10 < (cfg1Lam l02 l03 1 0 2 - α0) / cfg1Lam l02 l03 1 1 0 ∧
      normalMergeQuadCoeff α0 (cfg1Alpha l02 l03 1) (cfg1Lam l02 l03 1 0 2)
        (cfg1Lam l02 l03 1 1 0) (cfg1Lam l02 l03 1 1 5) w10 < 0 := by
  dsimp only
  have hratio := cfg1_threshold_ratio_eq_of_cfl_one hl
  have hα0_lt : cfg1Alpha l02 l03 0 < 1 / 2 := by simp; linarith
  have hden : 0 < 1 + l02 - l03 := by linarith
  have hlam10_pos : 0 < cfg1Lam l02 l03 1 1 0 := by
    simp only [cfg1Lam_apply]; norm_num
    exact mul_pos (inv_pos.mpr hden) (sub_pos.mpr hl)
  have hlt : (1 / 2 : ℝ) * (1 / 2 - cfg1Alpha l02 l03 0) <
      (cfg1Lam l02 l03 1 0 2 - cfg1Alpha l02 l03 0) / cfg1Lam l02 l03 1 1 0 := by
    rw [hratio]; linarith
  refine ⟨hlt, ?_⟩
  rw [normalMergeQuadCoeff_apply, (cfg1_alpha1_sub_lam1 hl.le (le_refl 1)).1,
    show (1 : ℝ) - 1 = 0 by norm_num, mul_zero, add_zero]
  rw [lt_div_iff₀ hlam10_pos] at hlt; linarith

/-- Concrete negative witness for the `αβ` scheme in Configuration 1 at
`l02 = 1 / 4`, `l03 = 0`, `cfl = 1`: `normalMergeQuadCoeff = -3 / 80 < 0` and `[0, 1]` exit. -/
theorem cfg1_alphaBeta_concrete_witness :
    let α := cfg1Alpha (1 / 4) 0
    let lam := cfg1Lam (1 / 4) 0 1
    let w : Fin 6 → Fin 6 → ℝ := fun i j ↦
      if i = 1 then (if j = 0 then (1 / 2 : ℝ) * (1 / 2 - α 0)
        else if j = 1 then 1 - (1 / 2 : ℝ) * (1 / 2 - α 0) else 0)
      else if j = i then 1 else 0
    let Q : Fin 6 → ℝ := fun m ↦ if m = 0 then 1 else 0
    let U_hat := srdInflowStep normalMergeInflow lam α normalMergeW w Q
    normalMergeQuadCoeff (α 0) (α 1) (lam 0 2) (lam 1 0) (lam 1 5) (w 1 0) = -3 / 80 ∧
      (∀ m, Q m ∈ Set.Icc (0 : ℝ) 1) ∧
      neighborhoodAvg normalMergeM w α U_hat 0 < 0 ∧
      neighborhoodAvg normalMergeM w α U_hat 0 ∉ Set.Icc (0 : ℝ) 1 := by
  intro α lam w Q U_hat
  have hα0 : α 0 = 1 / 8 := by simp [α]; norm_num
  have hcoeff : normalMergeQuadCoeff (α 0) (α 1) (lam 0 2) (lam 1 0) (lam 1 5) (w 1 0) =
      -3 / 80 := by
    simp [normalMergeQuadCoeff_apply, w, α, lam]; norm_num
  have hV0_pos : 0 < weightedNeighborhoodVol normalMergeM w α 0 := by
    rw [weightedNeighborhoodVol_def, normalMergeM_zero, Finset.sum_pair (by decide)]
    simp [w, α]; norm_num
  have hw_nn : ∀ m, ∀ l ∈ normalMergeW m, 0 ≤ w m l := fun m l hl ↦ by
    fin_cases m <;> fin_cases l <;> simp_all [w] <;> norm_num
  have hsum : ∀ m, ∑ l ∈ normalMergeW m, w m l = 1 := fun m ↦ by
    fin_cases m <;> simp [w, normalMergeW_def, hα0]
  have hsupp0 : ∀ m, 0 ∉ normalMergeW m → w m 0 = 0 := fun m hm ↦ by
    fin_cases m <;> simp_all [w, normalMergeW_def]
  have hwit := normalMerge_zero_neg_witness (by linarith : 0 < α 0) (by simp [α] : 0 < α 1)
    hV0_pos hw_nn hsum hsupp0 (by linarith)
  exact ⟨hcoeff, hwit.1, hwit.2.1, hwit.2.2⟩

end CutCellConfig1

/-! ### 5. Property 3: Cut Cell Configuration 2 (`sec:aprop3`, `eqn:case2`, `eqn:A14`–`eqn:A16`) -/

section CutCellConfig2

/-- Cut-cell volume fractions `α` for Configuration 2 with `s = 1 - l14`. -/
noncomputable def cfg2Alpha (l02 l14 : ℝ) (i : Fin 6) : ℝ :=
  if i = 0 then l02 ^ 2 / (2 * (l02 + (1 - l14)))
  else if i = 1 then 1 - (1 - l14) ^ 2 / (2 * (l02 + (1 - l14)))
  else 1

theorem cfg2Alpha_def (l02 l14 : ℝ) :
    cfg2Alpha l02 l14 = fun i ↦
      if i = 0 then l02 ^ 2 / (2 * (l02 + (1 - l14)))
      else if i = 1 then 1 - (1 - l14) ^ 2 / (2 * (l02 + (1 - l14)))
      else 1 := rfl

@[simp, grind =]
theorem cfg2Alpha_apply (l02 l14 : ℝ) (i : Fin 6) :
    cfg2Alpha l02 l14 i =
      if i = 0 then l02 ^ 2 / (2 * (l02 + (1 - l14)))
      else if i = 1 then 1 - (1 - l14) ^ 2 / (2 * (l02 + (1 - l14)))
      else 1 := rfl

/-- Inflow CFL numbers `λ_{i, k}` for Configuration 2 with `dt_h = cfl / (1 + l02 + (1 - l14))`. -/
noncomputable def cfg2Lam (l02 l14 cfl : ℝ) (i k : Fin 6) : ℝ :=
  if i = 0 then (if k = 2 then cfl / (1 + l02 + (1 - l14)) * l02 else 0)
  else if i = 1 then
    if k = 0 then cfl / (1 + l02 + (1 - l14)) * l02
    else if k = 5 then cfl / (1 + l02 + (1 - l14)) else 0
  else 0

theorem cfg2Lam_def (l02 l14 cfl : ℝ) :
    cfg2Lam l02 l14 cfl = fun i k ↦
      if i = 0 then (if k = 2 then cfl / (1 + l02 + (1 - l14)) * l02 else 0)
      else if i = 1 then
        if k = 0 then cfl / (1 + l02 + (1 - l14)) * l02
        else if k = 5 then cfl / (1 + l02 + (1 - l14)) else 0
      else 0 := rfl

@[simp, grind =]
theorem cfg2Lam_apply (l02 l14 cfl : ℝ) (i k : Fin 6) :
    cfg2Lam l02 l14 cfl i k =
      if i = 0 then (if k = 2 then cfl / (1 + l02 + (1 - l14)) * l02 else 0)
      else if i = 1 then
        if k = 0 then cfl / (1 + l02 + (1 - l14)) * l02
        else if k = 5 then cfl / (1 + l02 + (1 - l14)) else 0
      else 0 := rfl

private lemma cfg2_alpha0_pos {l02 l14 : ℝ} (hl02 : 0 < l02) (hl14_le : l14 ≤ 1) :
    0 < cfg2Alpha l02 l14 0 := by
  have hu : 0 < l02 + (1 - l14) := by linarith
  have hpos : 0 < l02 ^ 2 / (2 * (l02 + (1 - l14))) := div_pos (sq_pos_of_pos hl02) (by linarith)
  simpa [cfg2Alpha_apply] using hpos

private lemma cfg2_alpha0_le_half {l02 l14 : ℝ} (hl02 : 0 < l02) (hl02_le : l02 ≤ 1)
    (hl14_le : l14 ≤ 1) : cfg2Alpha l02 l14 0 ≤ 1 / 2 := by
  have hu : 0 < l02 + (1 - l14) := by linarith
  have hle : l02 ^ 2 / (2 * (l02 + (1 - l14))) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; nlinarith
  simpa [cfg2Alpha_apply] using hle

private lemma cfg2_alpha1_ge_half {l02 l14 : ℝ} (hl02 : 0 < l02) (hl14 : 0 ≤ l14)
    (hl14_le : l14 ≤ 1) : 1 / 2 ≤ cfg2Alpha l02 l14 1 := by
  have hu : 0 < l02 + (1 - l14) := by linarith
  have hs_le : (1 - l14) ^ 2 / (2 * (l02 + (1 - l14))) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; nlinarith
  have hge : 1 / 2 ≤ 1 - (1 - l14) ^ 2 / (2 * (l02 + (1 - l14))) := by linarith
  simpa [cfg2Alpha_apply] using hge

/-- Cleared-denominator identity and nonnegativity `α_1 - λ_1 ≥ 0`
(`\label{eqn:A14}`, `(A.15)` at `main.tex:928–937`) for all `0 < l02 ≤ 1`, `0 ≤ l14 ≤ 1`, `cfl ≤ 1`,
without dividing by `s = 1 - l14`. -/
theorem cfg2_alpha1_sub_lam1_nonneg {l02 l14 cfl : ℝ} (hl02 : 0 < l02) (hl14 : 0 ≤ l14)
    (hl14_le : l14 ≤ 1) (hcfl1 : cfl ≤ 1) :
    let s := 1 - l14
    2 * (l02 + s) * (1 + l02 + s) * (cfg2Alpha l02 l14 1 - (1 + l02) / (1 + l02 + s)) =
        s * (1 - s) * (s + 2 * l02) + s ^ 2 * l02 ∧
      0 ≤ cfg2Alpha l02 l14 1 - (cfg2Lam l02 l14 cfl 1 0 + cfg2Lam l02 l14 cfl 1 5) := by
  intro s
  have hu : 0 < l02 + s := by dsimp only [s]; linarith
  have hden : 0 < 1 + l02 + s := by dsimp only [s]; linarith
  have hid : 2 * (l02 + s) * (1 + l02 + s) * (cfg2Alpha l02 l14 1 - (1 + l02) / (1 + l02 + s)) =
      s * (1 - s) * (s + 2 * l02) + s ^ 2 * l02 := by
    simp only [cfg2Alpha_apply]; norm_num; dsimp only [s]; field_simp [hu.ne', hden.ne']; ring
  have hrhs_nn : 0 ≤ s * (1 - s) * (s + 2 * l02) + s ^ 2 * l02 :=
    add_nonneg (mul_nonneg (mul_nonneg (by dsimp only [s]; linarith) (by dsimp only [s]; linarith))
      (by dsimp only [s]; linarith)) (mul_nonneg (sq_nonneg _) hl02.le)
  have h1_nn : 0 ≤ cfg2Alpha l02 l14 1 - (1 + l02) / (1 + l02 + s) := by
    have hmul : 0 < 2 * (l02 + s) * (1 + l02 + s) := mul_pos (by linarith) hden
    nlinarith
  have hlam_le : cfg2Lam l02 l14 cfl 1 0 + cfg2Lam l02 l14 cfl 1 5 ≤
      (1 + l02) / (1 + l02 + s) := by
    simp only [cfg2Lam_apply]; norm_num
    have heq : cfl / (1 + l02 + (1 - l14)) * l02 + cfl / (1 + l02 + (1 - l14)) =
        cfl * (1 + l02) / (1 + l02 + s) := by dsimp only [s]; ring
    rw [heq]; exact div_le_div_of_nonneg_right (by nlinarith) hden.le
  exact ⟨hid, by linarith⟩

/-- Divided comparison inequality `\label{eqn:A16}` when `s = 1 - l14 > 0`. -/
theorem cfg2_A16_ineq {l02 l14 : ℝ} (hl02 : 0 < l02) (hl14 : 0 ≤ l14) (hl14_lt : l14 < 1) :
    let s := 1 - l14
    (s + l02) / (s + 2 * l02) ≤ s / s ^ 2 := by
  intro s
  have hs0 : 0 < s := by dsimp only [s]; linarith
  have hs1 : s ≤ 1 := by dsimp only [s]; linarith
  refine (div_le_one_of_le₀ (by linarith) (by linarith)).trans ?_
  rw [le_div_iff₀ (sq_pos_of_pos hs0)]; nlinarith

/-- Exact CFL = 1 formula for `(λ_0 - α_0) / λ_{1,0}` in Configuration 2 (`main.tex:959`). -/
theorem cfg2_ratio_eq_of_cfl_one {l02 l14 : ℝ} (hl02 : 0 < l02) (hl14_le : l14 ≤ 1) :
    (cfg2Lam l02 l14 1 0 2 - cfg2Alpha l02 l14 0) / cfg2Lam l02 l14 1 1 0 =
      1 - cfg2Alpha l02 l14 0 - cfg2Alpha l02 l14 0 * (2 - l14) / l02 := by
  have hu : l02 + (1 - l14) ≠ 0 := by linarith
  have hden : 1 + l02 + (1 - l14) ≠ 0 := by linarith
  simp only [cfg2Lam_apply, cfg2Alpha_apply]; norm_num; field_simp [hl02.ne', hu, hden]; ring

/-- Threshold weight dominance `(λ_0 - α_0) / λ_{1,0} ≤ 1 - 2 * α_0` for ALL `0 ≤ cfl ≤ 1`. -/
theorem cfg2_ratio_le_threshold {l02 l14 cfl : ℝ} (hl02 : 0 < l02) (hl02_le : l02 ≤ 1)
    (hl14_le : l14 ≤ 1) (hcfl0 : 0 ≤ cfl) (hcfl1 : cfl ≤ 1) :
    (cfg2Lam l02 l14 cfl 0 2 - cfg2Alpha l02 l14 0) / cfg2Lam l02 l14 cfl 1 0 ≤
      1 - 2 * cfg2Alpha l02 l14 0 := by
  have hα0_pos := cfg2_alpha0_pos hl02 hl14_le
  have hα0_le := cfg2_alpha0_le_half hl02 hl02_le hl14_le
  have hden : 0 < 1 + l02 + (1 - l14) := by linarith
  rcases eq_or_lt_of_le hcfl0 with rfl | hcfl_pos
  · rw [cfg2Lam_apply, cfg2Lam_apply, cfg2Alpha_apply]
    norm_num
    rw [cfg2Alpha_apply] at hα0_le
    norm_num at hα0_le
    linarith
  · have hlam10_pos : 0 < cfg2Lam l02 l14 cfl 1 0 := by
      simp only [cfg2Lam_apply]; norm_num; exact mul_pos (div_pos hcfl_pos hden) hl02
    have hlam_eq : cfg2Lam l02 l14 cfl 0 2 = cfg2Lam l02 l14 cfl 1 0 := by simp [cfg2Lam_apply]
    have h2lam_le : 2 * cfg2Lam l02 l14 cfl 1 0 ≤ 1 := by
      simp only [cfg2Lam_apply]; norm_num
      rw [show 2 * (cfl / (1 + l02 + (1 - l14)) * l02) =
        (2 * cfl * l02) / (1 + l02 + (1 - l14)) by ring, div_le_one hden]
      nlinarith
    rw [div_le_iff₀ hlam10_pos, hlam_eq]; nlinarith

/-- Nonnegativity of `\label{eq:monotone_req}` for Configuration 2 with `N_1 = 2` threshold weights
for ALL `0 ≤ cfl ≤ 1`. -/
theorem cfg2_threshold_monotoneReq_nonneg {l02 l14 cfl : ℝ} (hl02 : 0 < l02) (hl02_le : l02 ≤ 1)
    (hl14 : 0 ≤ l14) (hl14_le : l14 ≤ 1) (hcfl1 : cfl ≤ 1) :
    0 ≤ normalMergeQuadCoeff (cfg2Alpha l02 l14 0) (cfg2Alpha l02 l14 1)
      (cfg2Lam l02 l14 cfl 0 2) (cfg2Lam l02 l14 cfl 1 0) (cfg2Lam l02 l14 cfl 1 5)
      (thresholdRedistWeight normalMergeW (cfg2Alpha l02 l14) (1 / 2) 1 0) := by
  have hα0_pos := cfg2_alpha0_pos hl02 hl14_le
  have hw10 := (normalMergeW_eq_thresholdRedistWeight (cfg2Alpha l02 l14)).2.1
  have hsub := (cfg2_alpha1_sub_lam1_nonneg hl02 hl14 hl14_le hcfl1).2
  have hden : 0 < 1 + l02 + (1 - l14) := by linarith
  have hlam_eq : cfg2Lam l02 l14 cfl 0 2 = cfg2Lam l02 l14 cfl 1 0 := by simp [cfg2Lam_apply]
  have h2lam_le : 2 * cfg2Lam l02 l14 cfl 1 0 ≤ 1 := by
    simp only [cfg2Lam_apply]; norm_num
    rw [show 2 * (cfl / (1 + l02 + (1 - l14)) * l02) =
      (2 * cfl * l02) / (1 + l02 + (1 - l14)) by ring, div_le_one hden]
    nlinarith
  rw [normalMergeQuadCoeff_apply, hw10, hlam_eq]
  have hq : 0 ≤ (1 - 2 * cfg2Alpha l02 l14 0) ^ 2 *
      (cfg2Alpha l02 l14 1 - (cfg2Lam l02 l14 cfl 1 0 + cfg2Lam l02 l14 cfl 1 5)) :=
    mul_nonneg (sq_nonneg _) hsub
  nlinarith

private lemma cfg2_lam_nonneg {l02 l14 cfl : ℝ} (hl02 : 0 < l02) (hl14_le : l14 ≤ 1)
    (hcfl0 : 0 ≤ cfl) :
    0 ≤ cfg2Lam l02 l14 cfl 0 2 ∧ 0 ≤ cfg2Lam l02 l14 cfl 1 0 ∧ 0 ≤ cfg2Lam l02 l14 cfl 1 5 := by
  have hdt : 0 ≤ cfl / (1 + l02 + (1 - l14)) := div_nonneg hcfl0 (by linarith)
  refine ⟨?_, ?_, ?_⟩ <;> simp only [cfg2Lam_apply] <;> norm_num
  · exact mul_nonneg hdt hl02.le
  · exact mul_nonneg hdt hl02.le
  · exact hdt

/-- Full `Set.Icc lo hi` monotonicity for Configuration 2 with `N_1 = 2` threshold weights. -/
theorem cfg2_threshold_mem_Icc {l02 l14 cfl lo hi : ℝ} (hl02 : 0 < l02) (hl02_le : l02 ≤ 1)
    (hl14 : 0 ≤ l14) (hl14_le : l14 ≤ 1) (hcfl0 : 0 ≤ cfl) (hcfl1 : cfl ≤ 1)
    {Q U_hat : Fin 6 → ℝ}
    (hU_hat : ∀ i ∈ normalMergeM 0, U_hat i = srdInflowStep normalMergeInflow (cfg2Lam l02 l14 cfl)
      (cfg2Alpha l02 l14) normalMergeW (thresholdRedistWeight normalMergeW (cfg2Alpha l02 l14)
      (1 / 2)) Q i)
    (hQ : ∀ m, Q m ∈ Set.Icc lo hi) :
    neighborhoodAvg normalMergeM (thresholdRedistWeight normalMergeW (cfg2Alpha l02 l14) (1 / 2))
        (cfg2Alpha l02 l14) U_hat 0 ∈ Set.Icc lo hi ∧
      neighborhoodAvg normalMergeM (thresholdRedistWeight normalMergeW (cfg2Alpha l02 l14) (1 / 2))
        (cfg2Alpha l02 l14) U_hat 1 ∈ Set.Icc lo hi := by
  have hα0_pos := cfg2_alpha0_pos hl02 hl14_le
  have hα0_le := cfg2_alpha0_le_half hl02 hl02_le hl14_le
  have hα1_ge := cfg2_alpha1_ge_half hl02 hl14 hl14_le
  have hw := normalMerge_threshold_props (cfg2Alpha l02 l14) hα0_pos hα0_le
  have hlam := cfg2_lam_nonneg hl02 hl14_le hcfl0
  refine normalMerge_cfg_mem_Icc hα0_pos (by linarith)
    (by linarith [(cfg2_alpha1_sub_lam1_nonneg hl02 hl14 hl14_le hcfl1).2])
    hlam.1 hlam.2.1 hlam.2.2 hw.1 hw.2.1 hw.2.2.1 hw.2.2.2 hU_hat
    (cfg2_threshold_monotoneReq_nonneg hl02 hl02_le hl14 hl14_le hcfl1) hQ

/-- Exact cleared-denominator polynomial identity for original SRD (`w_{1,0} = 1 / 2`) in
Configuration 2 with `u = l02 + (1 - l14)` and `x = l02`. -/
theorem cfg2_origSRD_quadCoeff_identity {l02 l14 cfl : ℝ} (hu : l02 + (1 - l14) ≠ 0)
    (hden : 1 + l02 + (1 - l14) ≠ 0) :
    let u := l02 + (1 - l14)
    let x := l02
    8 * u * (1 + u) * normalMergeQuadCoeff (cfg2Alpha l02 l14 0) (cfg2Alpha l02 l14 1)
        (cfg2Lam l02 l14 cfl 0 2) (cfg2Lam l02 l14 cfl 1 0) (cfg2Lam l02 l14 cfl 1 5)
        (origSRDNormalW 1 0) =
      3 * (1 + u) * x ^ 2 + (2 * u * (1 + u) - 6 * cfl * u) * x +
        u * ((1 + u) * (2 - u) - 2 * cfl) := by
  intro u x
  simp only [normalMergeQuadCoeff_apply, origSRDNormalW_apply, cfg2Alpha_apply, cfg2Lam_apply]
  norm_num; dsimp only [u, x]; field_simp [hu, hden]; ring

/-- Exact discriminant identity at `cfl = 94 / 100` for original SRD in Configuration 2. -/
theorem cfg2_origSRD_disc_identity (u : ℝ) :
    3 * (1 + u) * ((1 + u) * (2 - u) - 47 / 25) - u * (1 + u - 141 / 50) ^ 2 =
      (9 / 25) * (1 - u ^ 2) + (119 / 2500) * u + 4 * u ^ 2 * (1 - u) := by
  ring

/-- Strict positivity of `\label{eq:monotone_req}` for original SRD (`w_{1,0} = 1 / 2`) in
Configuration 2 across all `0 ≤ cfl ≤ 94 / 100`. -/
theorem cfg2_origSRD_monotoneReq_pos_of_le_094 {l02 l14 cfl : ℝ} (hl02 : 0 < l02)
    (hl14_le : l14 ≤ 1) (hsum_le : l02 + (1 - l14) ≤ 1) (hcfl : cfl ≤ 94 / 100) :
    0 < normalMergeQuadCoeff (cfg2Alpha l02 l14 0) (cfg2Alpha l02 l14 1)
      (cfg2Lam l02 l14 cfl 0 2) (cfg2Lam l02 l14 cfl 1 0) (cfg2Lam l02 l14 cfl 1 5)
      (origSRDNormalW 1 0) := by
  have hu_nz : l02 + (1 - l14) ≠ 0 := by linarith
  have hden_nz : 1 + l02 + (1 - l14) ≠ 0 := by linarith
  have hid := cfg2_origSRD_quadCoeff_identity (cfl := cfl) hu_nz hden_nz
  dsimp only at hid
  set u := l02 + (1 - l14)
  set x := l02
  have hu_pos : 0 < u := by dsimp only [u]; linarith
  have h1u_pos : 0 < 1 + u := by linarith
  have hge_94 : 3 * (1 + u) * x ^ 2 + 2 * u * (1 + u - 141 / 50) * x +
      u * ((1 + u) * (2 - u) - 47 / 25) ≤
      8 * u * (1 + u) * normalMergeQuadCoeff (cfg2Alpha l02 l14 0) (cfg2Alpha l02 l14 1)
        (cfg2Lam l02 l14 cfl 0 2) (cfg2Lam l02 l14 cfl 1 0) (cfg2Lam l02 l14 cfl 1 5)
        (origSRDNormalW 1 0) := by
    rw [hid]
    have h1 : 6 * cfl * u * x ≤ 6 * (94 / 100) * u * x := by
      have hux : 0 ≤ u * x := mul_nonneg hu_pos.le hl02.le; nlinarith
    have h2 : 2 * cfl * u ≤ 2 * (94 / 100) * u := by nlinarith
    linarith
  have hdisc_pos : 0 < 3 * (1 + u) * ((1 + u) * (2 - u) - 47 / 25) -
      u * (1 + u - 141 / 50) ^ 2 := by
    rw [cfg2_origSRD_disc_identity]
    have h1 : 0 ≤ (9 / 25 : ℝ) * (1 - u ^ 2) := by nlinarith
    have h2 : 0 < (119 / 2500 : ℝ) * u := mul_pos (by norm_num) hu_pos
    have h3 : 0 ≤ 4 * u ^ 2 * (1 - u) := mul_nonneg (by positivity) (by linarith)
    linarith
  have hsq : 12 * (1 + u) * (3 * (1 + u) * x ^ 2 + 2 * u * (1 + u - 141 / 50) * x +
      u * ((1 + u) * (2 - u) - 47 / 25)) =
      (6 * (1 + u) * x + 2 * u * (1 + u - 141 / 50)) ^ 2 +
        4 * u * (3 * (1 + u) * ((1 + u) * (2 - u) - 47 / 25) - u * (1 + u - 141 / 50) ^ 2) := by
    ring
  have hpos_scaled : 0 < 12 * (1 + u) * (3 * (1 + u) * x ^ 2 + 2 * u * (1 + u - 141 / 50) * x +
      u * ((1 + u) * (2 - u) - 47 / 25)) := by
    rw [hsq]; nlinarith [sq_nonneg (6 * (1 + u) * x + 2 * u * (1 + u - 141 / 50)),
      mul_pos (by linarith : 0 < 4 * u) hdisc_pos]
  have h94_pos : 0 < 3 * (1 + u) * x ^ 2 + 2 * u * (1 + u - 141 / 50) * x +
      u * ((1 + u) * (2 - u) - 47 / 25) := by nlinarith
  have hm_pos : 0 < 8 * u * (1 + u) := mul_pos (by linarith) h1u_pos
  nlinarith

/-- Full `Set.Icc lo hi` monotonicity for Configuration 2 with original SRD weights
(`w_{1,0} = 1 / 2`) across all `0 ≤ cfl ≤ 94 / 100`. -/
theorem cfg2_origSRD_mem_Icc_of_le_094 {l02 l14 cfl lo hi : ℝ} (hl02 : 0 < l02)
    (hl14 : 0 ≤ l14) (hl14_le : l14 ≤ 1)
    (hsum_le : l02 + (1 - l14) ≤ 1) (hcfl0 : 0 ≤ cfl) (hcfl1 : cfl ≤ 94 / 100)
    {Q U_hat : Fin 6 → ℝ}
    (hU_hat : ∀ i ∈ normalMergeM 0, U_hat i = srdInflowStep normalMergeInflow (cfg2Lam l02 l14 cfl)
      (cfg2Alpha l02 l14) normalMergeW origSRDNormalW Q i)
    (hQ : ∀ m, Q m ∈ Set.Icc lo hi) :
    neighborhoodAvg normalMergeM origSRDNormalW (cfg2Alpha l02 l14) U_hat 0 ∈ Set.Icc lo hi ∧
      neighborhoodAvg normalMergeM origSRDNormalW (cfg2Alpha l02 l14) U_hat 1 ∈ Set.Icc lo hi := by
  have hw := origSRDNormalW_props
  have hα0_pos := cfg2_alpha0_pos hl02 hl14_le
  have hα1_ge := cfg2_alpha1_ge_half hl02 hl14 hl14_le
  have hlam := cfg2_lam_nonneg hl02 hl14_le hcfl0
  refine normalMerge_cfg_mem_Icc hα0_pos (by linarith)
    (by linarith [(cfg2_alpha1_sub_lam1_nonneg hl02 hl14 hl14_le (by linarith : cfl ≤ 1)).2])
    hlam.1 hlam.2.1 hlam.2.2 hw.1 hw.2.1 hw.2.2.1 hw.2.2.2 hU_hat
    (cfg2_origSRD_monotoneReq_pos_of_le_094 hl02 hl14_le hsum_le hcfl1).le hQ

/-- Failure witness for original SRD in Configuration 2 at `cfl = 95 / 100`, `l02 = 7 / 50`,
`l14 = 7 / 50`: `\label{eq:monotone_req}` evaluates to `-51 / 40000 < 0` and `[0, 1]` exits. -/
theorem cfg2_origSRD_cfl_095_neg :
    let α := cfg2Alpha (7 / 50) (7 / 50)
    let lam := cfg2Lam (7 / 50) (7 / 50) (95 / 100)
    let Q : Fin 6 → ℝ := fun m ↦ if m = 0 then 1 else 0
    let U_hat := srdInflowStep normalMergeInflow lam α normalMergeW origSRDNormalW Q
    normalMergeQuadCoeff (α 0) (α 1) (lam 0 2) (lam 1 0) (lam 1 5) (origSRDNormalW 1 0) =
        -51 / 40000 ∧
      normalMergeQuadCoeff (α 0) (α 1) (lam 0 2) (lam 1 0) (lam 1 5) (origSRDNormalW 1 0) < 0 ∧
      (∀ m, Q m ∈ Set.Icc (0 : ℝ) 1) ∧
      neighborhoodAvg normalMergeM origSRDNormalW α U_hat 0 < 0 ∧
      neighborhoodAvg normalMergeM origSRDNormalW α U_hat 0 ∉ Set.Icc (0 : ℝ) 1 := by
  intro α lam Q U_hat
  have hw := origSRDNormalW_props
  have hcoeff : normalMergeQuadCoeff (α 0) (α 1) (lam 0 2) (lam 1 0) (lam 1 5)
      (origSRDNormalW 1 0) = -51 / 40000 := by
    simp [α, lam, normalMergeQuadCoeff_apply, origSRDNormalW_apply]; norm_num
  have hα0 : α 0 = 49 / 5000 := by simp [α]; norm_num
  have hα1 : α 1 = 3151 / 5000 := by simp [α]; norm_num
  have hV0_pos : 0 < weightedNeighborhoodVol normalMergeM origSRDNormalW α 0 := by
    rw [weightedNeighborhoodVol_def, normalMergeM_zero, Finset.sum_pair (by decide)]
    simp [origSRDNormalW_apply, hα0, hα1]; norm_num
  have hwit := normalMerge_zero_neg_witness (by linarith : 0 < α 0) (by linarith : 0 < α 1)
    hV0_pos hw.1 hw.2.1 (fun m hm ↦ hw.2.2.2 m 0 hm) (by linarith)
  exact ⟨hcoeff, by linarith, hwit.1, hwit.2.1, hwit.2.2⟩

/-- Footnote failure witness (`main.tex:970`) at `cfl = 1`, `l02 = 1 / 6`, `l14 = 1 / 6`:
`\label{eq:monotone_req}` equals `-1 / 96 < 0`, and `Q` valued in `[0, 1]` exits `[0, 1]`. -/
theorem cfg2_origSRD_cfl_1_footnote_neg :
    let α := cfg2Alpha (1 / 6) (1 / 6)
    let lam := cfg2Lam (1 / 6) (1 / 6) 1
    let Q : Fin 6 → ℝ := fun m ↦ if m = 0 then 1 else 0
    let U_hat := srdInflowStep normalMergeInflow lam α normalMergeW origSRDNormalW Q
    normalMergeQuadCoeff (α 0) (α 1) (lam 0 2) (lam 1 0) (lam 1 5) (origSRDNormalW 1 0) =
        -1 / 96 ∧
      (∀ m, Q m ∈ Set.Icc (0 : ℝ) 1) ∧
      neighborhoodAvg normalMergeM origSRDNormalW α U_hat 0 < 0 ∧
      neighborhoodAvg normalMergeM origSRDNormalW α U_hat 0 ∉ Set.Icc (0 : ℝ) 1 := by
  intro α lam Q U_hat
  have hw := origSRDNormalW_props
  have hcoeff : normalMergeQuadCoeff (α 0) (α 1) (lam 0 2) (lam 1 0) (lam 1 5)
      (origSRDNormalW 1 0) = -1 / 96 := by
    simp [α, lam, normalMergeQuadCoeff_apply, origSRDNormalW_apply]; norm_num
  have hα0 : α 0 = 1 / 72 := by simp [α]; norm_num
  have hα1 : α 1 = 47 / 72 := by simp [α]; norm_num
  have hV0_pos : 0 < weightedNeighborhoodVol normalMergeM origSRDNormalW α 0 := by
    rw [weightedNeighborhoodVol_def, normalMergeM_zero, Finset.sum_pair (by decide)]
    simp [origSRDNormalW_apply, hα0, hα1]; norm_num
  have hwit := normalMerge_zero_neg_witness (by linarith : 0 < α 0) (by linarith : 0 < α 1)
    hV0_pos hw.1 hw.2.1 (fun m hm ↦ hw.2.2.2 m 0 hm) (by linarith)
  exact ⟨hcoeff, hwit.1, hwit.2.1, hwit.2.2⟩

end CutCellConfig2

/-! ### 6. Property 2: Unmerged Large Cut Cells (`sec:aprop2`, `eqn:A19`–`eqn:A22`) -/

section UnmergedLargeCells

/-- Property 2 for unmerged cut cell `C_1` (`M_1 = {1}`, `W_1 = {1}`, Configuration 2 geometry). -/
theorem unmergedOne_neighborhoodAvg_one_mem_Icc {M W : Fin 6 → Finset (Fin 6)}
    {w : Fin 6 → Fin 6 → ℝ} {l02 l14 cfl lo hi : ℝ} (hl02 : 0 < l02)
    (hl14 : 0 ≤ l14) (hl14_le : l14 ≤ 1) (hcfl0 : 0 ≤ cfl) (hcfl1 : cfl ≤ 1)
    (hM1 : M 1 = {1}) (hW1 : W 1 = {1}) (h10 : (1 : Fin 6) ∉ W 0) (h15 : (1 : Fin 6) ∉ W 5)
    (hw_nn : ∀ m, ∀ l ∈ W m, 0 ≤ w m l) (hsum : ∀ m, ∑ l ∈ W m, w m l = 1)
    (hsupp1 : ∀ m, 1 ∉ W m → w m 1 = 0) {Q U_hat : Fin 6 → ℝ}
    (hU_hat : ∀ i ∈ M 1, U_hat i = srdInflowStep normalMergeInflow (cfg2Lam l02 l14 cfl)
      (cfg2Alpha l02 l14) W w Q i)
    (hQ : ∀ m, Q m ∈ Set.Icc lo hi) :
    neighborhoodAvg M w (cfg2Alpha l02 l14) U_hat 1 ∈ Set.Icc lo hi := by
  have hα1_ge := cfg2_alpha1_ge_half hl02 hl14 hl14_le
  have hα1_pos : 0 < cfg2Alpha l02 l14 1 := by linarith
  have hsub := (cfg2_alpha1_sub_lam1_nonneg hl02 hl14 hl14_le hcfl1).2
  have hlam := cfg2_lam_nonneg hl02 hl14_le hcfl0
  have hw11 : w 1 1 = 1 := by simpa [hW1] using hsum 1
  have hV1 : 0 < weightedNeighborhoodVol M w (cfg2Alpha l02 l14) 1 := by
    rw [weightedNeighborhoodVol_def, hM1, Finset.sum_singleton, hw11, one_mul]; exact hα1_pos
  have hα_nz : ∀ i ∈ M 1, cfg2Alpha l02 l14 i ≠ 0 := fun i hi ↦ by
    rw [hM1, Finset.mem_singleton] at hi; rw [hi]; exact hα1_pos.ne'
  have hU_m : ∀ i ∈ M 1,
      U_hat i = (1 - (∑ k ∈ normalMergeInflow i, cfg2Lam l02 l14 cfl i k) /
            cfg2Alpha l02 l14 i) * stateRedistribute W w Q i +
        ∑ k ∈ normalMergeInflow i, (cfg2Lam l02 l14 cfl i k / cfg2Alpha l02 l14 i) *
          stateRedistribute W w Q k :=
    fun i hi ↦ by simpa [srdInflowStep_apply, smul_eq_mul] using hU_hat i hi
  refine neighborhoodAvg_advectStep_mem_Icc hV1 hα_nz hw_nn hsum hsupp1 hU_m ?_ ?_ ?_ hQ
  · rw [hM1, Finset.sum_singleton]
    simp only [normalMergeInflow_one, Finset.sum_pair (by decide : (0 : Fin 6) ≠ 5),
      hw11, hsupp1 0 h10, hsupp1 5 h15]
    linarith
  · intro i hi; rw [hM1, Finset.mem_singleton] at hi; subst hi; simp [hw11]
  · intro i hi k hk; rw [hM1, Finset.mem_singleton] at hi; subst hi
    simp only [normalMergeInflow_one, Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl
    · rw [hw11, hsupp1 0 h10]; linarith
    · rw [hw11, hsupp1 5 h15]; linarith

/-- Specialization `\label{eqn:A19}` (`sec:aprop2`) for unmerged large cut cell `C_0`. -/
theorem unmergedLargeZero_neighborhoodAvg_eq {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {M W : Fin 6 → Finset (Fin 6)} {w : Fin 6 → Fin 6 → ℝ} {α : Fin 6 → ℝ}
    {lam : Fin 6 → Fin 6 → ℝ} {Q U_hat : Fin 6 → E}
    (hV0 : weightedNeighborhoodVol M w α 0 ≠ 0) (hα0 : α 0 ≠ 0)
    (hM0 : M 0 = {0}) (hW0 : W 0 = {0}) (h02 : (0 : Fin 6) ∉ W 2)
    (hw_nn : ∀ m, ∀ l ∈ W m, 0 ≤ w m l) (hsum : ∀ m, ∑ l ∈ W m, w m l = 1)
    (hsupp0 : ∀ m, 0 ∉ W m → w m 0 = 0)
    (hU_hat : ∀ i ∈ M 0, U_hat i = srdInflowStep normalMergeInflow lam α W w Q i) :
    α 0 • neighborhoodAvg M w α U_hat 0 =
      (α 0 - lam 0 2) • Q 0 + lam 0 2 • stateRedistribute W w Q 2 := by
  have hw00 : w 0 0 = 1 := w_zero_zero_eq_one hW0 (hsum 0)
  have hV_eq : weightedNeighborhoodVol M w α 0 = α 0 := by
    rw [weightedNeighborhoodVol_def, hM0, Finset.sum_singleton, hw00, one_mul]
  have hα_nz : ∀ i ∈ M 0, α i ≠ 0 := fun i hi ↦ by
    rw [hM0, Finset.mem_singleton] at hi; rw [hi]; exact hα0
  have heq := neighborhoodAvg_advectStep_eq_restAvg hV0 hα_nz hw_nn hsum hsupp0
    (fun i hi ↦ by simpa [srdInflowStep_apply] using hU_hat i hi)
  rw [hV_eq, hM0, Finset.sum_singleton, Finset.sum_singleton, Finset.sum_singleton] at heq
  have hw20 : w 2 0 = 0 := hsupp0 2 h02
  have hrest2 := restNeighborhoodAvg_of_notMem h02 hw20 Q
  simp only [normalMergeInflow_zero, Finset.sum_singleton, hw00, hw20, hrest2] at heq
  rw [heq]; module

/-- Exact identities `(A.20)–(A.22)` and `α_0 - λ_0 ≥ 0` for unmerged large cut cell `C_0` when
`α_0 ≥ 1/2` (`1 ≤ l02 + l03`), `l03 ≤ l02`, `0 ≤ cfl ≤ 1`. -/
theorem unmergedLargeZero_alpha0_sub_lam0_nonneg {l02 l03 cfl : ℝ}
    (hl : l03 ≤ l02) (hl_ge : 1 ≤ l02 + l03) (hcfl0 : 0 ≤ cfl) (hcfl1 : cfl ≤ 1) :
    2 * (1 + l02 - l03) * (cfg1Alpha l02 l03 0 - cfg1Lam l02 l03 cfl 0 2) =
        (1 - cfl) * ((l02 + l03) * (1 + l02 - l03)) +
          cfl * ((l02 - l03) * (l02 + l03 - 1)) ∧
      2 * (1 + l02 - l03) * (cfg1Alpha l02 l03 0 - cfg1Lam l02 l03 1 0 2) =
        (l02 - l03) * (l02 + l03 - 1) ∧
      0 ≤ cfg1Alpha l02 l03 0 - cfg1Lam l02 l03 cfl 0 2 := by
  have hden_pos : 0 < 1 + l02 - l03 := by linarith
  have hid : 2 * (1 + l02 - l03) * (cfg1Alpha l02 l03 0 - cfg1Lam l02 l03 cfl 0 2) =
      (1 - cfl) * ((l02 + l03) * (1 + l02 - l03)) +
        cfl * ((l02 - l03) * (l02 + l03 - 1)) := by
    simp only [cfg1Alpha_apply, cfg1Lam_apply]; norm_num; field_simp [hden_pos.ne']; ring
  have hid1 : 2 * (1 + l02 - l03) * (cfg1Alpha l02 l03 0 - cfg1Lam l02 l03 1 0 2) =
      (l02 - l03) * (l02 + l03 - 1) := by
    simp only [cfg1Alpha_apply, cfg1Lam_apply]; norm_num; field_simp [hden_pos.ne']; ring
  have hrhs_nn : 0 ≤ (1 - cfl) * ((l02 + l03) * (1 + l02 - l03)) +
      cfl * ((l02 - l03) * (l02 + l03 - 1)) :=
    add_nonneg (mul_nonneg (by linarith) (mul_nonneg (by linarith) hden_pos.le))
      (mul_nonneg hcfl0 (mul_nonneg (by linarith) (by linarith)))
  exact ⟨hid, hid1, by nlinarith⟩

/-- Full `Set.Icc lo hi` monotonicity for unmerged large cut cell `C_0` (`sec:aprop2`). -/
theorem unmergedLargeZero_mem_Icc {M W : Fin 6 → Finset (Fin 6)} {w : Fin 6 → Fin 6 → ℝ}
    {l02 l03 cfl lo hi : ℝ} (hl : l03 ≤ l02) (hl_ge : 1 ≤ l02 + l03)
    (hcfl0 : 0 ≤ cfl) (hcfl1 : cfl ≤ 1)
    (hM0 : M 0 = {0}) (hW0 : W 0 = {0}) (h02 : (0 : Fin 6) ∉ W 2)
    (hw_nn : ∀ m, ∀ l ∈ W m, 0 ≤ w m l) (hsum : ∀ m, ∑ l ∈ W m, w m l = 1)
    (hsupp0 : ∀ m, 0 ∉ W m → w m 0 = 0) {Q U_hat : Fin 6 → ℝ}
    (hU_hat : ∀ i ∈ M 0, U_hat i = srdInflowStep normalMergeInflow (cfg1Lam l02 l03 cfl)
      (cfg1Alpha l02 l03) W w Q i)
    (hQ : ∀ m, Q m ∈ Set.Icc lo hi) :
    neighborhoodAvg M w (cfg1Alpha l02 l03) U_hat 0 ∈ Set.Icc lo hi := by
  have hw00 : w 0 0 = 1 := w_zero_zero_eq_one hW0 (hsum 0)
  have hα0_pos : 0 < cfg1Alpha l02 l03 0 := by simp [cfg1Alpha_apply]; linarith
  have hV0 : 0 < weightedNeighborhoodVol M w (cfg1Alpha l02 l03) 0 := by
    rw [weightedNeighborhoodVol_def, hM0, Finset.sum_singleton, hw00, one_mul]; exact hα0_pos
  have hα_nz : ∀ i ∈ M 0, cfg1Alpha l02 l03 i ≠ 0 := fun i hi ↦ by
    rw [hM0, Finset.mem_singleton] at hi; rw [hi]; exact hα0_pos.ne'
  have hsub := (unmergedLargeZero_alpha0_sub_lam0_nonneg hl hl_ge hcfl0 hcfl1).2.2
  have hlam02_nn : 0 ≤ cfg1Lam l02 l03 cfl 0 2 := by
    simp only [cfg1Lam_apply]; norm_num
    exact mul_nonneg (div_nonneg hcfl0 (by linarith : 0 ≤ 1 + l02 - l03)) (by linarith)
  have hU_m : ∀ i ∈ M 0,
      U_hat i = (1 - (∑ k ∈ normalMergeInflow i, cfg1Lam l02 l03 cfl i k) /
            cfg1Alpha l02 l03 i) * stateRedistribute W w Q i +
        ∑ k ∈ normalMergeInflow i, (cfg1Lam l02 l03 cfl i k / cfg1Alpha l02 l03 i) *
          stateRedistribute W w Q k :=
    fun i hi ↦ by simpa [srdInflowStep_apply, smul_eq_mul] using hU_hat i hi
  refine neighborhoodAvg_advectStep_mem_Icc hV0 hα_nz hw_nn hsum hsupp0 hU_m ?_ ?_ ?_ hQ
  · rw [hM0, Finset.sum_singleton]
    simp only [normalMergeInflow_zero, Finset.sum_singleton, hw00, hsupp0 2 h02]; linarith
  · intro i hi; rw [hM0, Finset.mem_singleton] at hi; subst hi; simp [hw00]
  · intro i hi k hk; rw [hM0, Finset.mem_singleton] at hi; subst hi
    simp only [normalMergeInflow_zero, Finset.mem_singleton] at hk; subst hk
    rw [hw00, hsupp0 2 h02]; linarith

/-- Sharpness witness for Property 2 (`α_0 < 1/2` fails without merging): at `l02 = 1 / 3`,
`l03 = 0`, `cfl = 1`, `α_0 = 1 / 6 < 1 / 2`, `α_0 - λ_0 = -1 / 12 < 0`, exiting `[0, 1]`. -/
theorem unmergedLargeZero_sharpness_lt_half :
    let α := cfg1Alpha (1 / 3) 0
    let lam := cfg1Lam (1 / 3) 0 1
    let M : Fin 6 → Finset (Fin 6) := fun j ↦ {j}
    let W : Fin 6 → Finset (Fin 6) := fun i ↦ {i}
    let w : Fin 6 → Fin 6 → ℝ := fun i j ↦ if j = i then 1 else 0
    let Q : Fin 6 → ℝ := fun m ↦ if m = 0 then 1 else 0
    let U_hat := srdInflowStep normalMergeInflow lam α W w Q
    α 0 = 1 / 6 ∧ α 0 < 1 / 2 ∧ α 0 - lam 0 2 = -1 / 12 ∧
      (∀ m, Q m ∈ Set.Icc (0 : ℝ) 1) ∧
      neighborhoodAvg M w α U_hat 0 = -1 / 2 ∧
      neighborhoodAvg M w α U_hat 0 ∉ Set.Icc (0 : ℝ) 1 := by
  intro α lam M W w Q U_hat
  have hα0 : α 0 = 1 / 6 := by simp [α]; norm_num
  have hlam02 : lam 0 2 = 1 / 4 := by simp [lam]; norm_num
  have hQ_mem : ∀ m, Q m ∈ Set.Icc (0 : ℝ) 1 := fun m ↦ by dsimp only [Q]; split_ifs <;> norm_num
  have hw_nn : ∀ m, ∀ l ∈ W m, 0 ≤ w m l := fun m l hl ↦ by
    simp only [W, Finset.mem_singleton] at hl; simp [w, hl]
  have hsum : ∀ m, ∑ l ∈ W m, w m l = 1 := fun m ↦ by simp [W, w]
  have hsupp0 : ∀ m, 0 ∉ W m → w m 0 = 0 := fun m hm ↦ by
    rw [Finset.mem_singleton] at hm; simp [w, hm]
  have hV0 : weightedNeighborhoodVol M w α 0 = 1 / 6 := by
    rw [weightedNeighborhoodVol_def]; simp [M, w, hα0]
  have heq := unmergedLargeZero_neighborhoodAvg_eq (E := ℝ) (lam := lam) (Q := Q) (U_hat := U_hat)
    (by rw [hV0]; norm_num) (by linarith)
    (rfl : M 0 = {0}) (rfl : W 0 = {0}) (by decide : (0 : Fin 6) ∉ W 2) hw_nn hsum hsupp0
    (fun _ _ ↦ rfl)
  have hst2 : stateRedistribute W w Q 2 = 0 := by rw [stateRedistribute_def]; simp [W, w, Q]
  rw [hst2, smul_zero, add_zero, hα0, hlam02] at heq
  have havg : neighborhoodAvg M w α U_hat 0 = -1 / 2 := by
    have hQ0 : Q 0 = 1 := rfl
    rw [hQ0, smul_eq_mul, smul_eq_mul] at heq; linarith
  exact ⟨hα0, by linarith, by linarith, hQ_mem, havg, fun hm ↦ by linarith [hm.1]⟩

end UnmergedLargeCells

end Papers.arxiv_2308_16332
