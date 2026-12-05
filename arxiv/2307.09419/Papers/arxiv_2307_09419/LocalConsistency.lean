module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. R. A. Sakran, "On the Approximate
   Solution of Integral Equations with Logarithmic Kernels Using the Third Kind of Chebyshev
   Polynomials", arXiv:2307.09419 (2023-07-18), https://arxiv.org/abs/2307.09419.
   Original paper copyright (c) 2023 M. R. A. Sakran, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Papers.arxiv_2307_09419.Defs
public import Papers.arxiv_2307_09419.LogIntegrals
public import Papers.arxiv_2307_09419.LobattoMoments
public import Papers.arxiv_2307_09419.Scheme
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Topology.Algebra.Polynomial

/-!
# Subinterval Splitting, Nodal Error Equation, and Local Consistency (`arXiv:2307.09419`)

Formalizes the nonlinear and linear subinterval decompositions, nodal collocation error norms and
exact error equation, exact logarithmic binomial moment identities, Chebyshev–Lobatto stability,
polynomial interpolation error bounds, and `O(hMax ^ ν)` local consistency estimates from Sections
2 and 3 of M. R. A. Sakran, *On the Approximate Solution of Integral Equations with Logarithmic
Kernels Using the Third Kind of Chebyshev Polynomials* (`arXiv:2307.09419v1`). All results are
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* Subinterval splitting (nonlinear and linear):
  `Papers.«arxiv-2307.09419».MeshPartition.integral_zero_to_node_eq_sum`,
  `Papers.«arxiv-2307.09419».logVolterra_subinterval_split`,
  `Papers.«arxiv-2307.09419».logVolterra_collocPoint_split`,
  `Papers.«arxiv-2307.09419».linearLogVolterra_subinterval_split`,
  `Papers.«arxiv-2307.09419».linearLogVolterra_collocPoint_split`.
* Nodal error, norms, residuals, and exact error equation:
  `Papers.«arxiv-2307.09419».collocError`, `Papers.«arxiv-2307.09419».collocError_def`,
  `Papers.«arxiv-2307.09419».subintervalMaxError`,
  `Papers.«arxiv-2307.09419».subintervalMaxError_def`,
  `Papers.«arxiv-2307.09419».subintervalMaxError_nonneg`,
  `Papers.«arxiv-2307.09419».abs_collocError_le_subintervalMaxError`,
  `Papers.«arxiv-2307.09419».maxCollocError`, `Papers.«arxiv-2307.09419».maxCollocError_def`,
  `Papers.«arxiv-2307.09419».maxCollocError_nonneg`,
  `Papers.«arxiv-2307.09419».abs_collocError_le_maxCollocError`,
  `Papers.«arxiv-2307.09419».maxCollocError_le_iff`,
  `Papers.«arxiv-2307.09419».localLogResidual`, `Papers.«arxiv-2307.09419».localLogResidual_def`,
  `Papers.«arxiv-2307.09419».localLogResidual_eq_cMatrix`,
  `Papers.«arxiv-2307.09419».localLogResidualCorr`,
  `Papers.«arxiv-2307.09419».localLogResidualCorr_def`,
  `Papers.«arxiv-2307.09419».continuous_chebThirdApproxCorr`,
  `Papers.«arxiv-2307.09419».localLogResidualCorr_eq_integral`,
  `Papers.«arxiv-2307.09419».collocError_zero_zero`,
  `Papers.«arxiv-2307.09419».collocError_succ_zero`,
  `Papers.«arxiv-2307.09419».collocError_eq_of_isProductInt`.
* Logarithmic moments, Chebyshev stability, and local consistency:
  `Papers.«arxiv-2307.09419».log_pow_sub_integral_eq`,
  `Papers.«arxiv-2307.09419».sum_beta_pow_mul_cMatrixEntryCorr_eq`,
  `Papers.«arxiv-2307.09419».sum_beta_pow_mul_cMatrixEntry_eq_momentSum`,
  `Papers.«arxiv-2307.09419».sum_beta_pow_mul_cMatrixEntry_eq_corr_of_le_sub_two`,
  `Papers.«arxiv-2307.09419».sum_beta_pow_mul_cMatrixEntry_eq_of_le_sub_two`,
  `Papers.«arxiv-2307.09419».sum_beta_pow_mul_cMatrixEntry_sub_one_eq`,
  `Papers.«arxiv-2307.09419».abs_chebThirdApproxCorr_le`,
  `Papers.«arxiv-2307.09419».abs_sub_chebThirdApproxCorr_le_of_contDiffOn`,
  `Papers.«arxiv-2307.09419».localLogResidualCorr_step_bound`,
  `Papers.«arxiv-2307.09419».localLogResidualCorr_bound_of_deriv_bound`,
  `Papers.«arxiv-2307.09419».localLogResidualCorr_bound`.

## Source correspondence

* `main.tex` (`arXiv:2307.09419v1`):
  - Section 2, Eq. (19) (lines 160–162): `logVolterra_subinterval_split`,
    `logVolterra_collocPoint_split`.
  - Section 3, Eqs. (23)–(24) (lines 195–202): `linearLogVolterra_subinterval_split`,
    `linearLogVolterra_collocPoint_split`.
  - Section 3, Eqs. (25)–(26) and nodal error norm (lines 203–226, 341): `collocError`,
    `subintervalMaxError`, `maxCollocError`, `localLogResidual`, `localLogResidualCorr`,
    `collocError_zero_zero`, `collocError_succ_zero`, `collocError_eq_of_isProductInt`.
  - Section 3, Lemma 3.3 and Eqs. (30)–(37) (lines 256–333): `log_pow_sub_integral_eq`,
    `sum_beta_pow_mul_cMatrixEntryCorr_eq`, `sum_beta_pow_mul_cMatrixEntry_eq_momentSum`,
    `sum_beta_pow_mul_cMatrixEntry_eq_of_le_sub_two`,
    `sum_beta_pow_mul_cMatrixEntry_sub_one_eq`, `abs_chebThirdApproxCorr_le`,
    `abs_sub_chebThirdApproxCorr_le_of_contDiffOn`, `localLogResidualCorr_bound`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2307_09419

open scoped Polynomial

/-! ### Section 1: Subinterval Splitting of Logarithmic Volterra Equations -/

section SubintervalSplit

private lemma intervalIntegrable_subinterval_of_logVolterraSol {X : ℝ} {f : ℝ → ℝ}
    {k : ℝ → ℝ → ℝ → ℝ} {y : ℝ → ℝ} (hy : IsLogVolterraSol X f k y) {x a b : ℝ}
    (hx : x ∈ Set.Icc 0 X) (ha : 0 ≤ a) (hab : a ≤ b) (hbx : b ≤ x) :
    IntervalIntegrable (fun s ↦ Real.log (x - s) * k x s (y s)) MeasureTheory.volume a b := by
  refine (hy.intervalIntegrable hx).mono_set ?_
  rw [Set.uIcc_of_le hab, Set.uIcc_of_le hx.1]
  exact Set.Icc_subset_Icc ha hbx

/-- Additivity of interval integrals across prefix subintervals `[P.x l, P.x (l + 1)]` (`l < m`)
of a mesh partition `P`. -/
theorem MeshPartition.integral_zero_to_node_eq_sum {X : ℝ} (P : MeshPartition X) {g : ℝ → ℝ}
    {x : ℝ} (hx : 0 ≤ x) (hint : IntervalIntegrable g MeasureTheory.volume 0 x) :
    ∀ (m : ℕ) (hm : m ≤ P.N), P.x ⟨m, Nat.lt_succ_of_le hm⟩ ≤ x →
      ∫ s in (0 : ℝ)..(P.x ⟨m, Nat.lt_succ_of_le hm⟩), g s =
        ∑ l : Fin P.N, if (l : ℕ) < m then ∫ s in (P.x l.castSucc)..(P.x l.succ), g s else 0 := by
  intro m hm hmx
  induction m with
  | zero =>
    rw [show P.x ⟨0, Nat.lt_succ_of_le hm⟩ = 0 from P.x_zero, intervalIntegral.integral_same]
    exact (Finset.sum_eq_zero fun _ _ ↦ by simp).symm
  | succ m ih =>
    let l₀ : Fin P.N := ⟨m, hm⟩
    have hm_le : m ≤ P.N := Nat.le_of_succ_le hm
    have hcast : (⟨m, Nat.lt_succ_of_le hm_le⟩ : Fin (P.N + 1)) = l₀.castSucc := rfl
    have hsucc : (⟨m + 1, Nat.lt_succ_of_le hm⟩ : Fin (P.N + 1)) = l₀.succ := rfl
    have hle_step : P.x l₀.castSucc ≤ P.x l₀.succ := by
      have hp := P.step_pos l₀; rw [MeshPartition.step_def] at hp; linarith
    have hm_le_x : P.x ⟨m, Nat.lt_succ_of_le hm_le⟩ ≤ x := hcast ▸ hle_step.trans (hsucc ▸ hmx)
    have hint1 : IntervalIntegrable g MeasureTheory.volume 0 (P.x l₀.castSucc) :=
      hint.mono_set (by
        rw [Set.uIcc_of_le (P.x_castSucc_mem_Icc l₀).1, Set.uIcc_of_le hx]
        exact Set.Icc_subset_Icc le_rfl (hcast ▸ hm_le_x))
    have hint2 : IntervalIntegrable g MeasureTheory.volume (P.x l₀.castSucc) (P.x l₀.succ) :=
      hint.mono_set (by
        rw [Set.uIcc_of_le hle_step, Set.uIcc_of_le hx]
        exact Set.Icc_subset_Icc (P.x_castSucc_mem_Icc l₀).1 (hsucc ▸ hmx))
    have hsum_diff :
        (∑ l : Fin P.N,
            if (l : ℕ) < m + 1 then ∫ s in (P.x l.castSucc)..(P.x l.succ), g s else 0) -
          (∑ l : Fin P.N,
            if (l : ℕ) < m then ∫ s in (P.x l.castSucc)..(P.x l.succ), g s else 0) =
          ∫ s in (P.x l₀.castSucc)..(P.x l₀.succ), g s := by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single l₀]
      · simp [l₀]
      · intro l _ hl_ne
        have hval_ne : (l : ℕ) ≠ m := fun h ↦ hl_ne (Fin.ext h)
        by_cases hlm : (l : ℕ) < m
        · simp [hlm, Nat.lt_succ_of_lt hlm]
        · simp [hlm, show ¬ (l : ℕ) < m + 1 by omega]
      · exact fun hnot ↦ absurd (Finset.mem_univ l₀) hnot
    rw [hsucc, ← intervalIntegral.integral_add_adjacent_intervals hint1 hint2,
      ← hcast, ih hm_le hm_le_x, hcast]; linarith

/-- Subinterval decomposition of a general nonlinear logarithmic Volterra solution on
`[P.x i, P.x (i + 1)]`, splitting `∫_{0}^{x}` into history subinterval integrals plus the local
integral from `P.x i` to `x`. -/
theorem logVolterra_subinterval_split {X : ℝ} (P : MeshPartition X) {f : ℝ → ℝ}
    {k : ℝ → ℝ → ℝ → ℝ} {y : ℝ → ℝ} (hy : IsLogVolterraSol X f k y) (i : Fin P.N)
    {x : ℝ} (hx : x ∈ Set.Icc (P.x i.castSucc) (P.x i.succ)) :
    y x = f x +
      (∑ l : Fin P.N,
        if (l : ℕ) < (i : ℕ) then
          ∫ s in (P.x l.castSucc)..(P.x l.succ), Real.log (x - s) * k x s (y s)
        else 0) +
      ∫ s in (P.x i.castSucc)..x, Real.log (x - s) * k x s (y s) := by
  have hx_Icc : x ∈ Set.Icc 0 X :=
    ⟨(P.x_castSucc_mem_Icc i).1.trans hx.1, hx.2.trans (P.x_succ_mem_Icc i).2⟩
  have hint_l := intervalIntegrable_subinterval_of_logVolterraSol hy hx_Icc le_rfl
    (P.x_castSucc_mem_Icc i).1 hx.1
  have hint_r := intervalIntegrable_subinterval_of_logVolterraSol hy hx_Icc
    (P.x_castSucc_mem_Icc i).1 hx.1 le_rfl
  have hcast : P.x i.castSucc = P.x ⟨(i : ℕ), Nat.lt_succ_of_le i.isLt.le⟩ := rfl
  have hhist := P.integral_zero_to_node_eq_sum hx_Icc.1 (hy.intervalIntegrable hx_Icc)
    (i : ℕ) i.isLt.le (hcast ▸ hx.1)
  rw [hy.eq_add_integral hx_Icc,
    ← intervalIntegral.integral_add_adjacent_intervals hint_l hint_r, hcast, hhist, add_assoc]

/-- Collocation-point decomposition (Eq. (19)) of a nonlinear logarithmic Volterra solution at
`P.collocPoint ν i j`. -/
theorem logVolterra_collocPoint_split {X : ℝ} (P : MeshPartition X) (ν : ℕ) {f : ℝ → ℝ}
    {k : ℝ → ℝ → ℝ → ℝ} {y : ℝ → ℝ} (hy : IsLogVolterraSol X f k y) (i : Fin P.N) (j : ℕ) :
    y (P.collocPoint ν i j) = f (P.collocPoint ν i j) +
      (∑ l : Fin P.N,
        if (l : ℕ) < (i : ℕ) then
          ∫ s in (P.x l.castSucc)..(P.x l.succ),
            Real.log (P.collocPoint ν i j - s) * k (P.collocPoint ν i j) s (y s)
        else 0) +
      ∫ s in (P.x i.castSucc)..(P.collocPoint ν i j),
        Real.log (P.collocPoint ν i j - s) * k (P.collocPoint ν i j) s (y s) :=
  logVolterra_subinterval_split P hy i (P.collocPoint_mem_subinterval ν i j)

/-- Subinterval decomposition (Eq. (23)) of a linear logarithmic Volterra solution on
`[P.x i, P.x (i + 1)]`. -/
theorem linearLogVolterra_subinterval_split {X : ℝ} (P : MeshPartition X) {f : ℝ → ℝ}
    {K : ℝ → ℝ → ℝ} {y : ℝ → ℝ} (hy : IsLinearLogVolterraSol X f K y) (i : Fin P.N)
    {x : ℝ} (hx : x ∈ Set.Icc (P.x i.castSucc) (P.x i.succ)) :
    y x = f x +
      (∑ l : Fin P.N,
        if (l : ℕ) < (i : ℕ) then
          ∫ s in (P.x l.castSucc)..(P.x l.succ), Real.log (x - s) * (K x s * y s)
        else 0) +
      ∫ s in (P.x i.castSucc)..x, Real.log (x - s) * (K x s * y s) :=
  logVolterra_subinterval_split P
    ((isLinearLogVolterraSol_iff_isLogVolterraSol X f K y).mp hy) i hx

/-- Specialization of `linearLogVolterra_subinterval_split` (Eq. (24)) to a mapped collocation
point `P.collocPoint ν i j`. -/
theorem linearLogVolterra_collocPoint_split {X : ℝ} (P : MeshPartition X) (ν : ℕ) {f : ℝ → ℝ}
    {K : ℝ → ℝ → ℝ} {y : ℝ → ℝ} (hy : IsLinearLogVolterraSol X f K y) (i : Fin P.N) (j : ℕ) :
    y (P.collocPoint ν i j) = f (P.collocPoint ν i j) +
      (∑ l : Fin P.N,
        if (l : ℕ) < (i : ℕ) then
          ∫ s in (P.x l.castSucc)..(P.x l.succ),
            Real.log (P.collocPoint ν i j - s) * (K (P.collocPoint ν i j) s * y s)
        else 0) +
      ∫ s in (P.x i.castSucc)..(P.collocPoint ν i j),
        Real.log (P.collocPoint ν i j - s) * (K (P.collocPoint ν i j) s * y s) :=
  linearLogVolterra_subinterval_split P hy i (P.collocPoint_mem_subinterval ν i j)

end SubintervalSplit

/-! ### Section 2: Nodal Error, Maximum Norms, Local Residuals, and Exact Error Equation -/

section NodalErrorAndResiduals

/-- Nodal collocation error `e_{i, j} = y(x_{i, j}) - u_{i, j}` on the `i`-th subinterval. -/
def collocError {X : ℝ} (P : MeshPartition X) (ν : ℕ) (y : ℝ → ℝ) (u : Fin P.N → ℕ → ℝ)
    (i : Fin P.N) (j : ℕ) : ℝ := y (P.collocPoint ν i j) - u i j

/-- Definitional unfolding of `collocError`. -/
theorem collocError_def {X : ℝ} (P : MeshPartition X) (ν : ℕ) (y : ℝ → ℝ)
    (u : Fin P.N → ℕ → ℝ) (i : Fin P.N) (j : ℕ) :
    collocError P ν y u i j = y (P.collocPoint ν i j) - u i j := rfl

/-- Maximum absolute collocation error `max_{0 ≤ j ≤ ν} |e_{i, j}|` on subinterval `i`. -/
def subintervalMaxError {X : ℝ} (P : MeshPartition X) (ν : ℕ) (y : ℝ → ℝ)
    (u : Fin P.N → ℕ → ℝ) (i : Fin P.N) : ℝ :=
  (Finset.range (ν + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ ν)⟩
    fun j ↦ |collocError P ν y u i j|

/-- Definitional unfolding of `subintervalMaxError`. -/
theorem subintervalMaxError_def {X : ℝ} (P : MeshPartition X) (ν : ℕ) (y : ℝ → ℝ)
    (u : Fin P.N → ℕ → ℝ) (i : Fin P.N) :
    subintervalMaxError P ν y u i =
      (Finset.range (ν + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ ν)⟩
        fun j ↦ |collocError P ν y u i j| := rfl

/-- Nonnegativity of `subintervalMaxError`. -/
theorem subintervalMaxError_nonneg {X : ℝ} (P : MeshPartition X) (ν : ℕ) (y : ℝ → ℝ)
    (u : Fin P.N → ℕ → ℝ) (i : Fin P.N) : 0 ≤ subintervalMaxError P ν y u i :=
  le_trans (abs_nonneg _) (Finset.le_sup' (fun j ↦ |collocError P ν y u i j|)
    (Finset.mem_range.mpr (Nat.zero_lt_succ ν)))

/-- Pointwise bound `|collocError P ν y u i j| ≤ subintervalMaxError P ν y u i` for `j ≤ ν`. -/
theorem abs_collocError_le_subintervalMaxError {X : ℝ} (P : MeshPartition X) (ν : ℕ)
    (y : ℝ → ℝ) (u : Fin P.N → ℕ → ℝ) (i : Fin P.N) {j : ℕ} (hj : j ≤ ν) :
    |collocError P ν y u i j| ≤ subintervalMaxError P ν y u i :=
  Finset.le_sup' (fun m ↦ |collocError P ν y u i m|) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))

/-- Global maximum nodal collocation error `max_{0 ≤ i < N, 0 ≤ j ≤ ν} |e_{i, j}|`. -/
def maxCollocError {X : ℝ} (P : MeshPartition X) (ν : ℕ) (y : ℝ → ℝ)
    (u : Fin P.N → ℕ → ℝ) : ℝ :=
  Finset.univ.sup' ⟨⟨0, P.one_le_N⟩, Finset.mem_univ _⟩ (subintervalMaxError P ν y u)

/-- Definitional unfolding of `maxCollocError`. -/
theorem maxCollocError_def {X : ℝ} (P : MeshPartition X) (ν : ℕ) (y : ℝ → ℝ)
    (u : Fin P.N → ℕ → ℝ) :
    maxCollocError P ν y u =
      Finset.univ.sup' ⟨⟨0, P.one_le_N⟩, Finset.mem_univ _⟩ (subintervalMaxError P ν y u) := rfl

/-- Nonnegativity of `maxCollocError`. -/
theorem maxCollocError_nonneg {X : ℝ} (P : MeshPartition X) (ν : ℕ) (y : ℝ → ℝ)
    (u : Fin P.N → ℕ → ℝ) : 0 ≤ maxCollocError P ν y u :=
  (subintervalMaxError_nonneg P ν y u ⟨0, P.one_le_N⟩).trans
    (Finset.le_sup' (subintervalMaxError P ν y u) (Finset.mem_univ _))

/-- Every nodal error `|collocError P ν y u i j|` (`j ≤ ν`) is bounded by `maxCollocError`. -/
theorem abs_collocError_le_maxCollocError {X : ℝ} (P : MeshPartition X) (ν : ℕ) (y : ℝ → ℝ)
    (u : Fin P.N → ℕ → ℝ) (i : Fin P.N) {j : ℕ} (hj : j ≤ ν) :
    |collocError P ν y u i j| ≤ maxCollocError P ν y u :=
  (abs_collocError_le_subintervalMaxError P ν y u i hj).trans
    (Finset.le_sup' (subintervalMaxError P ν y u) (Finset.mem_univ i))

/-- Upper-bound characterization of `maxCollocError`. -/
theorem maxCollocError_le_iff {X : ℝ} (P : MeshPartition X) (ν : ℕ) (y : ℝ → ℝ)
    (u : Fin P.N → ℕ → ℝ) {B : ℝ} :
    maxCollocError P ν y u ≤ B ↔ ∀ i : Fin P.N, ∀ j ≤ ν, |collocError P ν y u i j| ≤ B := by
  refine ⟨fun hB i j hj ↦ (abs_collocError_le_maxCollocError P ν y u i hj).trans hB, fun hB ↦ ?_⟩
  rw [maxCollocError_def]
  refine Finset.sup'_le _ _ fun i _ ↦ ?_
  rw [subintervalMaxError_def]
  exact Finset.sup'_le _ _ fun j hj ↦ hB i j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))

/-- Uncorrected local logarithmic quadrature residual `ρ_{i, j}` comparing `y` against its
nodal `chebThirdApprox` expansion on `[x_i, x_{i, j}]`. -/
def localLogResidual {X : ℝ} (P : MeshPartition X) (ν : ℕ) (y : ℝ → ℝ) (i : Fin P.N)
    (j : ℕ) : ℝ :=
  (∫ s in (P.x i.castSucc)..(P.collocPoint ν i j), Real.log (P.collocPoint ν i j - s) * y s) -
    ∫ s in (P.x i.castSucc)..(P.collocPoint ν i j),
      Real.log (P.collocPoint ν i j - s) *
        chebThirdApprox ν (P.x i.castSucc) (P.step i) (fun k ↦ y (P.collocPoint ν i k)) s

/-- Definitional unfolding of `localLogResidual`. -/
theorem localLogResidual_def {X : ℝ} (P : MeshPartition X) (ν : ℕ) (y : ℝ → ℝ)
    (i : Fin P.N) (j : ℕ) :
    localLogResidual P ν y i j =
      (∫ s in (P.x i.castSucc)..(P.collocPoint ν i j),
        Real.log (P.collocPoint ν i j - s) * y s) -
      ∫ s in (P.x i.castSucc)..(P.collocPoint ν i j),
        Real.log (P.collocPoint ν i j - s) *
          chebThirdApprox ν (P.x i.castSucc) (P.step i) (fun k ↦ y (P.collocPoint ν i k)) s := rfl

/-- Matrix representation of `localLogResidual` via `cMatrixEntry` for `1 ≤ ν` and `j ≤ ν`. -/
theorem localLogResidual_eq_cMatrix {X : ℝ} (P : MeshPartition X) {ν : ℕ} (hν : 1 ≤ ν)
    (y : ℝ → ℝ) (i : Fin P.N) {j : ℕ} (hj : j ≤ ν) :
    localLogResidual P ν y i j =
      (∫ s in (P.x i.castSucc)..(P.collocPoint ν i j),
        Real.log (P.collocPoint ν i j - s) * y s) -
      P.step i * ∑ k ∈ Finset.range (ν + 1),
        cMatrixEntry ν (P.step i) j k * y (P.collocPoint ν i k) := by
  rw [localLogResidual_def, MeshPartition.collocPoint_def,
    integral_log_mul_chebThirdApprox_eq_cMatrix hν (P.x i.castSucc) (P.step_pos i) _ hj]

/-- Corrected local logarithmic quadrature residual comparing `g` against its degree-`< ν`
collocation interpolant via `cMatrixEntryCorr` on `[x_i, x_{i, j}]`. -/
def localLogResidualCorr {X : ℝ} (P : MeshPartition X) (ν : ℕ) (g : ℝ → ℝ) (i : Fin P.N)
    (j : ℕ) : ℝ :=
  (∫ s in (P.x i.castSucc)..(P.collocPoint ν i j), Real.log (P.collocPoint ν i j - s) * g s) -
    P.step i * ∑ k ∈ Finset.range (ν + 1),
      cMatrixEntryCorr ν (P.step i) j k * g (P.collocPoint ν i k)

/-- Definitional unfolding of `localLogResidualCorr`. -/
theorem localLogResidualCorr_def {X : ℝ} (P : MeshPartition X) (ν : ℕ) (g : ℝ → ℝ)
    (i : Fin P.N) (j : ℕ) :
    localLogResidualCorr P ν g i j =
      (∫ s in (P.x i.castSucc)..(P.collocPoint ν i j),
        Real.log (P.collocPoint ν i j - s) * g s) -
      P.step i * ∑ k ∈ Finset.range (ν + 1),
        cMatrixEntryCorr ν (P.step i) j k * g (P.collocPoint ν i k) := rfl

private lemma intervalIntegrable_log_sub_mul_continuousOn {a c : ℝ} (hac : a ≤ c) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc a c)) :
    IntervalIntegrable (fun s ↦ Real.log (c - s) * g s) MeasureTheory.volume a c := by
  have hlog : IntervalIntegrable (fun t ↦ Real.log t) MeasureTheory.volume 0 (c - a) :=
    intervalIntegral.intervalIntegrable_log'
  have hlog_sub : IntervalIntegrable (fun s ↦ Real.log (c - s)) MeasureTheory.volume a c := by
    simpa [sub_self] using (hlog.comp_sub_left c).symm
  exact hlog_sub.mul_continuousOn (by rwa [Set.uIcc_of_le hac])

/-- Continuity of the polynomial approximant `chebThirdApproxCorr ν x₀ h u`. -/
theorem continuous_chebThirdApproxCorr (ν : ℕ) (x₀ h : ℝ) (u : ℕ → ℝ) :
    Continuous (chebThirdApproxCorr ν x₀ h u) := by
  rw [funext (chebThirdApproxCorr_def ν x₀ h u)]
  exact continuous_finsetSum _ fun r _ ↦ continuous_const.mul
    ((Polynomial.Chebyshev.V ℝ r).continuous.comp
      ((continuous_const.mul (continuous_id.sub continuous_const)).sub continuous_const))

/-- Integral representation of `localLogResidualCorr` as `∫ log(x_{ij} - s) * (g(s) - I_ν g(s))`
for `1 ≤ ν`, `j ≤ ν`, and `g` continuous on `[x_i, x_{i+1}]`. -/
theorem localLogResidualCorr_eq_integral {X : ℝ} (P : MeshPartition X) {ν : ℕ} (hν : 1 ≤ ν)
    {g : ℝ → ℝ} (i : Fin P.N) (hg : ContinuousOn g (Set.Icc (P.x i.castSucc) (P.x i.succ)))
    {j : ℕ} (hj : j ≤ ν) :
    localLogResidualCorr P ν g i j =
      ∫ s in (P.x i.castSucc)..(P.collocPoint ν i j),
        Real.log (P.collocPoint ν i j - s) *
          (g s - chebThirdApproxCorr ν (P.x i.castSucc) (P.step i)
            (fun k ↦ g (P.collocPoint ν i k)) s) := by
  have hsub := P.collocPoint_mem_subinterval ν i j
  have hint1 := intervalIntegrable_log_sub_mul_continuousOn hsub.1
    (hg.mono (Set.Icc_subset_Icc le_rfl hsub.2))
  have hint2 := intervalIntegrable_log_sub_mul_continuousOn hsub.1
    (continuous_chebThirdApproxCorr ν (P.x i.castSucc) (P.step i)
      (fun k ↦ g (P.collocPoint ν i k))).continuousOn
  have hcmat := integral_log_mul_chebThirdApproxCorr_eq_cMatrixCorr hν (P.x i.castSucc)
    (P.step_pos i) (fun k ↦ g (P.collocPoint ν i k)) hj
  rw [← MeshPartition.collocPoint_def] at hcmat
  rw [localLogResidualCorr_def, ← hcmat, ← intervalIntegral.integral_sub hint1 hint2]
  exact intervalIntegral.integral_congr fun s _ ↦ (mul_sub _ _ _).symm

/-- Exact initial value `collocError P ν y u ⟨0, _⟩ 0 = 0` for the product-integration scheme. -/
theorem collocError_zero_zero {X : ℝ} (P : MeshPartition X) (ν : ℕ) {f : ℝ → ℝ}
    {K : ℝ → ℝ → ℝ} {y : ℝ → ℝ} (hy : IsLinearLogVolterraSol X f K y)
    {u : Fin P.N → ℕ → ℝ} (hu : IsProductIntLinearChebyshevVIESol P ν f K u) :
    collocError P ν y u ⟨0, P.one_le_N⟩ 0 = 0 := by
  have hy0 := ((isLinearLogVolterraSol_iff_isLogVolterraSol X f K y).mp hy).eq_add_integral
    ⟨le_rfl, P.pos.le⟩
  rw [intervalIntegral.integral_same, add_zero] at hy0
  have hcol0 : P.collocPoint ν ⟨0, P.one_le_N⟩ 0 = 0 := by
    rw [MeshPartition.collocPoint_zero]; exact P.x_zero
  rw [collocError_def, hcol0, hy0,
    ((isProductIntLinearChebyshevVIESol_iff P ν f K u).mp hu).1, sub_self]

/-- Continuity propagation `collocError P ν y u ⟨i + 1, _⟩ 0 = collocError P ν y u i ν` across
subinterval interfaces for `1 ≤ ν`. -/
theorem collocError_succ_zero {X : ℝ} (P : MeshPartition X) {ν : ℕ} (hν : 1 ≤ ν)
    (y : ℝ → ℝ) {f : ℝ → ℝ} {K : ℝ → ℝ → ℝ} {u : Fin P.N → ℕ → ℝ}
    (hu : IsProductIntLinearChebyshevVIESol P ν f K u) (i : Fin P.N)
    (hi : (i : ℕ) + 1 < P.N) :
    collocError P ν y u ⟨(i : ℕ) + 1, hi⟩ 0 = collocError P ν y u i ν := by
  have hcast : (⟨(i : ℕ) + 1, hi⟩ : Fin P.N).castSucc = i.succ := rfl
  have hcol : P.collocPoint ν ⟨(i : ℕ) + 1, hi⟩ 0 = P.collocPoint ν i ν := by
    rw [MeshPartition.collocPoint_zero, MeshPartition.collocPoint_self P hν i, hcast]
  rw [collocError_def, collocError_def, hcol,
    ((isProductIntLinearChebyshevVIESol_iff P ν f K u).mp hu).2.1 i hi]

private lemma chebThirdCoeff_sub (ν : ℕ) (u₁ u₂ : ℕ → ℝ) (r : ℕ) :
    chebThirdCoeff ν (fun k ↦ u₁ k - u₂ k) r =
      chebThirdCoeff ν u₁ r - chebThirdCoeff ν u₂ r := by
  have hneg : ∀ k, (1 - chebLobattoEta ν k) *
      (Polynomial.Chebyshev.V ℝ r).eval (chebLobattoNode ν k) * (u₁ k - u₂ k) =
      (1 - chebLobattoEta ν k) *
        (Polynomial.Chebyshev.V ℝ r).eval (chebLobattoNode ν k) * u₁ k +
      (-1 : ℝ) * ((1 - chebLobattoEta ν k) *
        (Polynomial.Chebyshev.V ℝ r).eval (chebLobattoNode ν k) * u₂ k) := fun _ ↦ by ring
  rw [chebThirdCoeff_def, chebThirdCoeff_def, chebThirdCoeff_def]
  simp_rw [hneg]; rw [doublePrimeSum_add, doublePrimeSum_const_mul]; ring

private lemma chebThirdApproxCorr_sub (ν : ℕ) (x₀ h : ℝ) (u₁ u₂ : ℕ → ℝ) (s : ℝ) :
    chebThirdApproxCorr ν x₀ h u₁ s - chebThirdApproxCorr ν x₀ h u₂ s =
      chebThirdApproxCorr ν x₀ h (fun k ↦ u₁ k - u₂ k) s := by
  rw [chebThirdApproxCorr_def, chebThirdApproxCorr_def, chebThirdApproxCorr_def,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun r _ ↦ by rw [chebThirdCoeff_sub]; ring

private lemma continuousOn_log_sub_history {X : ℝ} (P : MeshPartition X) {ν : ℕ}
    {i l : Fin P.N} (hl : (l : ℕ) < (i : ℕ)) {j : ℕ} (hj1 : 1 ≤ j) (hjν : j ≤ ν) :
    ContinuousOn (fun s ↦ Real.log (P.collocPoint ν i j - s))
      (Set.Icc (P.x l.castSucc) (P.x l.succ)) := by
  have hle_xi : P.x l.succ ≤ P.x i.castSucc :=
    P.strictMono.monotone (by rw [Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_castSucc]; omega)
  have hxij_gt : P.x i.castSucc < P.collocPoint ν i j := by
    rw [MeshPartition.collocPoint_def]
    linarith [mul_pos (chebLobattoBeta_pos (hj1.trans hjν) hj1 hjν) (P.step_pos i)]
  exact (continuousOn_const.sub continuousOn_id).log fun s hs ↦ by
    change P.collocPoint ν i j - s ≠ 0; linarith [hs.2]

/-- Exact nodal error equation for `IsProductIntLinearChebyshevVIESol`, decomposing `e_{i, j}`
(`1 ≤ j ≤ ν`) into history interpolation residuals, history nodal error propagation, the local
consistency residual `localLogResidualCorr`, and the local collocation matrix coupling. -/
theorem collocError_eq_of_isProductInt {X : ℝ} (P : MeshPartition X) (ν : ℕ)
    {f : ℝ → ℝ} {K : ℝ → ℝ → ℝ} {y : ℝ → ℝ} (hy : IsLinearLogVolterraSol X f K y)
    (hK_cont : ∀ x ∈ Set.Icc 0 X, ContinuousOn (K x) (Set.Icc 0 X))
    {u : Fin P.N → ℕ → ℝ} (hu : IsProductIntLinearChebyshevVIESol P ν f K u)
    (i : Fin P.N) {j : ℕ} (hj1 : 1 ≤ j) (hjν : j ≤ ν) :
    let xij : ℝ := P.collocPoint ν i j
    collocError P ν y u i j =
      (∑ l : Fin P.N,
        if (l : ℕ) < (i : ℕ) then
          (∫ s in (P.x l.castSucc)..(P.x l.succ),
            Real.log (xij - s) *
              (K xij s * y s - chebThirdApproxCorr ν (P.x l.castSucc) (P.step l)
                (fun m ↦ K xij (P.collocPoint ν l m) * y (P.collocPoint ν l m)) s)) +
          ∫ s in (P.x l.castSucc)..(P.x l.succ),
            Real.log (xij - s) *
              chebThirdApproxCorr ν (P.x l.castSucc) (P.step l)
                (fun m ↦ K xij (P.collocPoint ν l m) * collocError P ν y u l m) s
        else 0) +
      localLogResidualCorr P ν (fun s ↦ K xij s * y s) i j +
      P.step i * ∑ m ∈ Finset.range (ν + 1),
        cMatrixEntryCorr ν (P.step i) j m *
          (K xij (P.collocPoint ν i m) * collocError P ν y u i m) := by
  intro xij
  have hxij_mem : xij ∈ Set.Icc 0 X := P.collocPoint_mem_Icc ν i j
  have hy_cont : ContinuousOn y (Set.Icc 0 X) :=
    ((isLinearLogVolterraSol_iff_isLogVolterraSol X f K y).mp hy).continuousOn
  have hy_eq := linearLogVolterra_collocPoint_split P ν hy i j
  have hu_eq := ((isProductIntLinearChebyshevVIESol_iff P ν f K u).mp hu).2.2 i j hj1 hjν
  have hhist_sum :
      (∑ l : Fin P.N,
          if (l : ℕ) < (i : ℕ) then
            ∫ s in (P.x l.castSucc)..(P.x l.succ), Real.log (xij - s) * (K xij s * y s)
          else 0) -
        (∑ l : Fin P.N,
          if (l : ℕ) < (i : ℕ) then
            ∫ s in (P.x l.castSucc)..(P.x l.succ), Real.log (xij - s) *
              chebThirdApproxCorr ν (P.x l.castSucc) (P.step l)
                (fun m ↦ K xij (P.collocPoint ν l m) * u l m) s
          else 0) =
      ∑ l : Fin P.N,
        if (l : ℕ) < (i : ℕ) then
          (∫ s in (P.x l.castSucc)..(P.x l.succ),
            Real.log (xij - s) *
              (K xij s * y s - chebThirdApproxCorr ν (P.x l.castSucc) (P.step l)
                (fun m ↦ K xij (P.collocPoint ν l m) * y (P.collocPoint ν l m)) s)) +
          ∫ s in (P.x l.castSucc)..(P.x l.succ),
            Real.log (xij - s) *
              chebThirdApproxCorr ν (P.x l.castSucc) (P.step l)
                (fun m ↦ K xij (P.collocPoint ν l m) * collocError P ν y u l m) s
        else 0 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    split_ifs with hl
    · have hlog_cont := continuousOn_log_sub_history P hl hj1 hjν
      have hsub := Set.Icc_subset_Icc (P.x_castSucc_mem_Icc l).1 (P.x_succ_mem_Icc l).2
      have hle_l : P.x l.castSucc ≤ P.x l.succ := by
        have hp := P.step_pos l; rw [MeshPartition.step_def] at hp; linarith
      let vy : ℕ → ℝ := fun m ↦ K xij (P.collocPoint ν l m) * y (P.collocPoint ν l m)
      let vu : ℕ → ℝ := fun m ↦ K xij (P.collocPoint ν l m) * u l m
      let ve : ℕ → ℝ := fun m ↦ K xij (P.collocPoint ν l m) * collocError P ν y u l m
      let Iy : ℝ → ℝ := chebThirdApproxCorr ν (P.x l.castSucc) (P.step l) vy
      let Iu : ℝ → ℝ := chebThirdApproxCorr ν (P.x l.castSucc) (P.step l) vu
      let Ie : ℝ → ℝ := chebThirdApproxCorr ν (P.x l.castSucc) (P.step l) ve
      have hKy : ContinuousOn (fun s ↦ K xij s * y s) (Set.Icc (P.x l.castSucc) (P.x l.succ)) :=
        ((hK_cont xij hxij_mem).mono hsub).mul (hy_cont.mono hsub)
      have hIy_cont : ContinuousOn Iy (Set.Icc (P.x l.castSucc) (P.x l.succ)) :=
        (continuous_chebThirdApproxCorr ν (P.x l.castSucc) (P.step l) vy).continuousOn
      have hIu_cont : ContinuousOn Iu (Set.Icc (P.x l.castSucc) (P.x l.succ)) :=
        (continuous_chebThirdApproxCorr ν (P.x l.castSucc) (P.step l) vu).continuousOn
      have hIe_cont : ContinuousOn Ie (Set.Icc (P.x l.castSucc) (P.x l.succ)) :=
        (continuous_chebThirdApproxCorr ν (P.x l.castSucc) (P.step l) ve).continuousOn
      have hint_Ky : IntervalIntegrable
          (fun s ↦ Real.log (xij - s) * (K xij s * y s))
          MeasureTheory.volume (P.x l.castSucc) (P.x l.succ) :=
        (hlog_cont.mul hKy).intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hle_l
      have hint_Iu : IntervalIntegrable (fun s ↦ Real.log (xij - s) * Iu s)
          MeasureTheory.volume (P.x l.castSucc) (P.x l.succ) :=
        (hlog_cont.mul hIu_cont).intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hle_l
      have hint_diff : IntervalIntegrable
          (fun s ↦ Real.log (xij - s) * (K xij s * y s - Iy s))
          MeasureTheory.volume (P.x l.castSucc) (P.x l.succ) :=
        (hlog_cont.mul (hKy.sub hIy_cont)).intervalIntegrable_of_Icc
          (μ := MeasureTheory.volume) hle_l
      have hint_Ie : IntervalIntegrable (fun s ↦ Real.log (xij - s) * Ie s)
          MeasureTheory.volume (P.x l.castSucc) (P.x l.succ) :=
        (hlog_cont.mul hIe_cont).intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hle_l
      change (∫ s in (P.x l.castSucc)..(P.x l.succ), Real.log (xij - s) * (K xij s * y s)) -
          (∫ s in (P.x l.castSucc)..(P.x l.succ), Real.log (xij - s) * Iu s) =
        (∫ s in (P.x l.castSucc)..(P.x l.succ), Real.log (xij - s) * (K xij s * y s - Iy s)) +
          ∫ s in (P.x l.castSucc)..(P.x l.succ), Real.log (xij - s) * Ie s
      rw [← intervalIntegral.integral_sub hint_Ky hint_Iu,
        ← intervalIntegral.integral_add hint_diff hint_Ie]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      have hIy_sub_Iu : Iy s - Iu s = Ie s := by
        dsimp only [Iy, Iu, Ie, vy, vu, ve]
        rw [chebThirdApproxCorr_sub]
        simp_rw [collocError_def, mul_sub]
      linear_combination Real.log (xij - s) * hIy_sub_Iu
    · ring
  have hsum_diff :
      (∑ m ∈ Finset.range (ν + 1), cMatrixEntryCorr ν (P.step i) j m *
          (K xij (P.collocPoint ν i m) * y (P.collocPoint ν i m))) -
        (∑ m ∈ Finset.range (ν + 1), cMatrixEntryCorr ν (P.step i) j m *
          (K xij (P.collocPoint ν i m) * u i m)) =
      ∑ m ∈ Finset.range (ν + 1), cMatrixEntryCorr ν (P.step i) j m *
        (K xij (P.collocPoint ν i m) * collocError P ν y u i m) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [collocError_def]; ring
  rw [collocError_def, localLogResidualCorr_def]
  change y xij - u i j = _
  dsimp only [xij] at hy_eq hu_eq hhist_sum hsum_diff ⊢
  rw [hy_eq, hu_eq]; linear_combination hhist_sum + P.step i * hsum_diff

end NodalErrorAndResiduals

/-! ### Section 3: Exact Logarithmic Moments, Chebyshev Stability, and Local Consistency -/

section LocalConsistency

/-- Exact shifted logarithmic binomial moment: for `0 < h`, `0 < β`, and `n : ℕ`,
`∫ t in 0..β, log (h * t) * (β - t) ^ n` equals
`β ^ (n + 1) * ∑ ℓ ∈ range (n + 1), C(n, ℓ) * (-1) ^ ℓ / (ℓ + 1) ^ 2 * ((ℓ + 1) * log (h * β) - 1)`.
-/
theorem log_pow_sub_integral_eq {h β : ℝ} (hh : 0 < h) (hβ : 0 < β) (n : ℕ) :
    ∫ t in (0 : ℝ)..β, Real.log (h * t) * (β - t) ^ n =
      β ^ (n + 1) * ∑ ℓ ∈ Finset.range (n + 1),
        (Nat.choose n ℓ : ℝ) * ((-1 : ℝ) ^ ℓ / ((ℓ : ℝ) + 1) ^ 2) *
          (((ℓ : ℝ) + 1) * Real.log (h * β) - 1) := by
  have hbinom : ∀ t : ℝ, Real.log (h * t) * (β - t) ^ n =
      ∑ ℓ ∈ Finset.range (n + 1),
        ((Nat.choose n ℓ : ℝ) * (-1 : ℝ) ^ ℓ * β ^ (n - ℓ)) * (Real.log (h * t) * t ^ ℓ) := by
    intro t; rw [sub_eq_neg_add, add_pow, Finset.mul_sum]
    exact Finset.sum_congr rfl fun ℓ _ ↦ by rw [neg_pow]; ring
  have hint : ∀ ℓ ∈ Finset.range (n + 1), IntervalIntegrable
      (fun t : ℝ ↦ ((Nat.choose n ℓ : ℝ) * (-1 : ℝ) ^ ℓ * β ^ (n - ℓ)) *
        (Real.log (h * t) * t ^ ℓ)) MeasureTheory.volume 0 β := fun ℓ _ ↦
    (by simpa using intervalIntegrable_log_mul_poly h 0 β (Polynomial.X ^ ℓ) :
      IntervalIntegrable (fun t : ℝ ↦ Real.log (h * t) * t ^ ℓ)
        MeasureTheory.volume 0 β).const_mul _
  simp_rw [hbinom]
  rw [intervalIntegral.integral_finsetSum hint, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
  have hℓ_le : ℓ ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ)
  rw [intervalIntegral.integral_const_mul, integral_log_mul_pow h β hh hβ ℓ]
  have hpow : β ^ (n - ℓ) * β ^ (ℓ + 1) = β ^ (n + 1) := by
    rw [← pow_add, show n - ℓ + (ℓ + 1) = n + 1 by omega]
  have hden : (ℓ : ℝ) + 1 ≠ 0 := by positivity
  calc ((Nat.choose n ℓ : ℝ) * (-1 : ℝ) ^ ℓ * β ^ (n - ℓ)) *
        (β ^ (ℓ + 1) / ((ℓ : ℝ) + 1) * (Real.log (h * β) - 1 / ((ℓ : ℝ) + 1)))
      = (β ^ (n - ℓ) * β ^ (ℓ + 1)) * (Nat.choose n ℓ : ℝ) * (-1 : ℝ) ^ ℓ *
          ((1 / ((ℓ : ℝ) + 1)) * (Real.log (h * β) - 1 / ((ℓ : ℝ) + 1))) := by ring
    _ = β ^ (n + 1) * ((Nat.choose n ℓ : ℝ) * ((-1 : ℝ) ^ ℓ / ((ℓ : ℝ) + 1) ^ 2) *
          (((ℓ : ℝ) + 1) * Real.log (h * β) - 1)) := by rw [hpow]; field_simp [hden]

/-- Exact monomial moment identity for `cMatrixEntryCorr`: for `1 ≤ ν`, `0 < h`, `1 ≤ j ≤ ν`,
and every `n < ν`, `∑ k ∈ range (ν + 1), β_k ^ n * cMatrixEntryCorr ν h j k` equals the exact
logarithmic binomial moment `Ω(n)`. -/
theorem sum_beta_pow_mul_cMatrixEntryCorr_eq {ν : ℕ} (hν : 1 ≤ ν) {h : ℝ} (hh : 0 < h)
    {j : ℕ} (hj1 : 1 ≤ j) (hjν : j ≤ ν) {n : ℕ} (hn : n < ν) :
    ∑ k ∈ Finset.range (ν + 1), (chebLobattoBeta ν k) ^ n * cMatrixEntryCorr ν h j k =
      (chebLobattoBeta ν j) ^ (n + 1) * ∑ ℓ ∈ Finset.range (n + 1),
        (Nat.choose n ℓ : ℝ) * ((-1 : ℝ) ^ ℓ / ((ℓ : ℝ) + 1) ^ 2) *
          (((ℓ : ℝ) + 1) * Real.log (h * chebLobattoBeta ν j) - 1) := by
  let p : ℝ[X] := (Polynomial.C h⁻¹ * Polynomial.X) ^ n
  have hp_deg : p.degree < ν := by
    have hdeg_le : p.natDegree ≤ n :=
      (Polynomial.natDegree_pow_le).trans <| (Nat.mul_le_mul_left n
        ((Polynomial.natDegree_C_mul_le h⁻¹ _).trans Polynomial.natDegree_X_le)).trans_eq
        (Nat.mul_one n)
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree
      (WithBot.coe_lt_coe.mpr (hdeg_le.trans_lt hn))
  have hcmat := integral_log_mul_poly_eq_cMatrixCorr hν 0 hh hjν hp_deg
  rw [zero_add] at hcmat
  have hrhs : h * ∑ k ∈ Finset.range (ν + 1),
        cMatrixEntryCorr ν h j k * p.eval (0 + chebLobattoBeta ν k * h) =
      h * ∑ k ∈ Finset.range (ν + 1), (chebLobattoBeta ν k) ^ n * cMatrixEntryCorr ν h j k := by
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show p.eval (0 + chebLobattoBeta ν k * h) = (chebLobattoBeta ν k) ^ n by
      dsimp only [p]; simp [zero_add, mul_comm (chebLobattoBeta ν k) h,
        inv_mul_cancel_left₀ hh.ne'], mul_comm]
  have hlhs : ∫ x in (0 : ℝ)..(chebLobattoBeta ν j * h),
        Real.log (chebLobattoBeta ν j * h - x) * p.eval x =
      h * ∫ t in (0 : ℝ)..(chebLobattoBeta ν j),
        Real.log (h * t) * (chebLobattoBeta ν j - t) ^ n := by
    let g : ℝ → ℝ := fun u ↦ Real.log u * p.eval (chebLobattoBeta ν j * h - u)
    have h1 : (∫ x in (0 : ℝ)..(chebLobattoBeta ν j * h),
          Real.log (chebLobattoBeta ν j * h - x) * p.eval x) =
        ∫ u in (0 : ℝ)..(chebLobattoBeta ν j * h), g u := by
      have heq : (fun x : ℝ ↦ Real.log (chebLobattoBeta ν j * h - x) * p.eval x) =
          fun x ↦ g (chebLobattoBeta ν j * h - x) := by ext x; simp [g]
      rw [heq, intervalIntegral.integral_comp_sub_left g (chebLobattoBeta ν j * h),
        sub_self, sub_zero]
    have h2 := intervalIntegral.integral_comp_mul_left g (a := (0 : ℝ))
      (b := chebLobattoBeta ν j) hh.ne'
    rw [mul_zero, mul_comm h (chebLobattoBeta ν j), smul_eq_mul] at h2
    rw [h1, show ∫ u in (0 : ℝ)..(chebLobattoBeta ν j * h), g u =
        h * ∫ t in (0 : ℝ)..(chebLobattoBeta ν j), g (h * t) by
      rw [h2, ← mul_assoc, mul_inv_cancel₀ hh.ne', one_mul]]
    congr 1; refine intervalIntegral.integral_congr fun t _ ↦ ?_
    dsimp only [g, p]
    simp only [Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    congr 2; field_simp [hh.ne']
  rw [hlhs, hrhs, log_pow_sub_integral_eq hh (chebLobattoBeta_pos hν hj1 hjν) n] at hcmat
  exact mul_left_cancel₀ hh.ne' hcmat.symm

private lemma doublePrimeSum_eq_sum_range_weights {ν : ℕ} (hν : 1 ≤ ν) (g : ℕ → ℝ) :
    doublePrimeSum ν g =
      ∑ k ∈ Finset.range (ν + 1),
        (1 / (1 + (if k = 0 then (1 : ℝ) else 0) + (if k = ν then 1 else 0))) * g k := by
  have hw0 : (1 / (1 + (if (0 : ℕ) = 0 then (1 : ℝ) else 0) +
      (if (0 : ℕ) = ν then 1 else 0))) = 1 / 2 := by
    simp [show (0 : ℕ) ≠ ν by omega]; norm_num
  have hwnu : (1 / (1 + (if ν = 0 then (1 : ℝ) else 0) +
      (if ν = ν then 1 else 0))) = 1 / 2 := by
    simp [show ν ≠ 0 by omega]; norm_num
  have hrange : Finset.range ν = insert 0 (Finset.Ioo 0 ν) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioo]; omega
  rw [Finset.sum_range_succ, hrange, Finset.sum_insert (by simp), hw0, hwnu, doublePrimeSum_def]
  congr 1; congr 1
  exact Finset.sum_congr rfl fun k hk ↦ by
    rw [Finset.mem_Ioo] at hk; simp [show k ≠ 0 by omega, show k ≠ ν by omega]

/-- Expansion of the weighted row sum `∑ k ∈ range (ν + 1), β_k ^ n * cMatrixEntry ν h j k`
in terms of `logChebMoment` and `chebLobattoMomentSum` for `1 ≤ ν`. -/
theorem sum_beta_pow_mul_cMatrixEntry_eq_momentSum {ν : ℕ} (hν : 1 ≤ ν) (h : ℝ) (j n : ℕ) :
    ∑ k ∈ Finset.range (ν + 1), (chebLobattoBeta ν k) ^ n * cMatrixEntry ν h j k =
      (1 / (ν : ℝ)) * ∑ r ∈ Finset.range (ν + 1),
        (-1 : ℝ) ^ r * logChebMoment h (chebLobattoEta ν j) r *
          chebLobattoMomentSum ν (n + 1) r := by
  have hν0 : (ν : ℝ) ≠ 0 := by positivity
  have hentry : ∀ k : ℕ,
      (chebLobattoBeta ν k) ^ n * cMatrixEntry ν h j k =
        ∑ r ∈ Finset.range (ν + 1),
          ((1 / (ν : ℝ)) * ((-1 : ℝ) ^ r * logChebMoment h (chebLobattoEta ν j) r)) *
            ((1 / (1 + (if k = 0 then (1 : ℝ) else 0) + (if k = ν then 1 else 0))) *
              ((chebLobattoBeta ν k) ^ (n + 1) *
                (Polynomial.Chebyshev.V ℝ r).eval (chebLobattoNode ν k))) := fun k ↦ by
    rw [cMatrixEntry_def, ← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [pow_succ', chebLobattoBeta_eq_one_sub_eta_div_two ν k]
    have hd : 1 + (if k = 0 then (1 : ℝ) else 0) + (if k = ν then 1 else 0) ≠ 0 := by
      split_ifs <;> positivity
    field_simp [hν0, hd]
  rw [Finset.sum_congr rfl (fun k _ ↦ hentry k), Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← Finset.mul_sum, ← doublePrimeSum_eq_sum_range_weights hν,
    ← chebLobattoMomentSum_def, mul_assoc]

private lemma sum_beta_pow_mul_cMatrixEntry_sub_corr {ν : ℕ} (hν : 1 ≤ ν) (h : ℝ) (j n : ℕ) :
    (∑ k ∈ Finset.range (ν + 1), (chebLobattoBeta ν k) ^ n * cMatrixEntry ν h j k) -
      (∑ k ∈ Finset.range (ν + 1), (chebLobattoBeta ν k) ^ n * cMatrixEntryCorr ν h j k) =
      ((-1 : ℝ) ^ ν * logChebMoment h (chebLobattoEta ν j) ν / (ν : ℝ)) *
        chebLobattoMomentSum ν (n + 1) ν := by
  have hν0 : (ν : ℝ) ≠ 0 := by positivity
  have hdiff_entry : ∀ k : ℕ,
      (chebLobattoBeta ν k) ^ n * cMatrixEntry ν h j k -
        (chebLobattoBeta ν k) ^ n * cMatrixEntryCorr ν h j k =
      ((-1 : ℝ) ^ ν * logChebMoment h (chebLobattoEta ν j) ν / (ν : ℝ)) *
        ((1 / (1 + (if k = 0 then (1 : ℝ) else 0) + (if k = ν then 1 else 0))) *
          ((chebLobattoBeta ν k) ^ (n + 1) *
            (Polynomial.Chebyshev.V ℝ ν).eval (chebLobattoNode ν k))) := fun k ↦ by
    rw [cMatrixEntry_def, cMatrixEntryCorr_def, Finset.sum_range_succ,
      chebLobattoBeta_eq_one_sub_eta_div_two ν k, pow_succ']
    have hd : 1 + (if k = 0 then (1 : ℝ) else 0) + (if k = ν then 1 else 0) ≠ 0 := by
      split_ifs <;> positivity
    field_simp [hν0, hd]; ring
  rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl (fun k _ ↦ hdiff_entry k),
    ← Finset.mul_sum, ← doublePrimeSum_eq_sum_range_weights hν, ← chebLobattoMomentSum_def]

/-- Agreement of uncorrected `cMatrixEntry` and corrected `cMatrixEntryCorr` monomial moments
for `n + 2 ≤ ν`, proved via `chebLobattoMomentSum_paper_eq`. -/
theorem sum_beta_pow_mul_cMatrixEntry_eq_corr_of_le_sub_two {ν : ℕ} (h : ℝ) (j : ℕ)
    {n : ℕ} (hn : n + 2 ≤ ν) :
    ∑ k ∈ Finset.range (ν + 1), (chebLobattoBeta ν k) ^ n * cMatrixEntry ν h j k =
      ∑ k ∈ Finset.range (ν + 1), (chebLobattoBeta ν k) ^ n * cMatrixEntryCorr ν h j k := by
  have hν1 : 1 ≤ ν := by omega
  have hsum_diff := sum_beta_pow_mul_cMatrixEntry_sub_corr hν1 h j n
  have hmom_zero : chebLobattoMomentSum ν (n + 1) ν = 0 := by
    rw [chebLobattoMomentSum_paper_eq hν1 (by omega : 1 ≤ n + 1) (Or.inr ⟨le_rfl, by omega⟩),
      ite_eq_right (by omega : ν ≠ 1),
      ite_eq_left (Or.inl (by omega) : ν > n + 1 ∨ (ν = n + 1 ∧ ν ≠ ν))]
  rw [hmom_zero, mul_zero] at hsum_diff; linarith

/-- Exact monomial moment identity for the uncorrected matrix `cMatrixEntry` when `n + 2 ≤ ν`:
`∑ k ∈ range (ν + 1), β_k ^ n * cMatrixEntry ν h j k = Ω(n)` for `0 < h` and `1 ≤ j ≤ ν`. -/
theorem sum_beta_pow_mul_cMatrixEntry_eq_of_le_sub_two {ν : ℕ} {h : ℝ} (hh : 0 < h)
    {j : ℕ} (hj1 : 1 ≤ j) (hjν : j ≤ ν) {n : ℕ} (hn : n + 2 ≤ ν) :
    ∑ k ∈ Finset.range (ν + 1), (chebLobattoBeta ν k) ^ n * cMatrixEntry ν h j k =
      (chebLobattoBeta ν j) ^ (n + 1) * ∑ ℓ ∈ Finset.range (n + 1),
        (Nat.choose n ℓ : ℝ) * ((-1 : ℝ) ^ ℓ / ((ℓ : ℝ) + 1) ^ 2) *
          (((ℓ : ℝ) + 1) * Real.log (h * chebLobattoBeta ν j) - 1) := by
  rw [sum_beta_pow_mul_cMatrixEntry_eq_corr_of_le_sub_two h j hn]
  exact sum_beta_pow_mul_cMatrixEntryCorr_eq (by omega) hh hj1 hjν (by omega)

/-- Exact boundary-mode moment discrepancy at `n = ν - 1` (`1 ≤ ν`, `0 < h`, `1 ≤ j ≤ ν`):
`∑ k ∈ range (ν + 1), β_k ^ (ν - 1) * cMatrixEntry ν h j k` equals the exact moment `Ω(ν - 1)`
plus `((-1) ^ ν / 2 ^ (2 * ν - 1)) * logChebMoment h (chebLobattoEta ν j) ν`. -/
theorem sum_beta_pow_mul_cMatrixEntry_sub_one_eq {ν : ℕ} (hν : 1 ≤ ν) {h : ℝ} (hh : 0 < h)
    {j : ℕ} (hj1 : 1 ≤ j) (hjν : j ≤ ν) :
    ∑ k ∈ Finset.range (ν + 1), (chebLobattoBeta ν k) ^ (ν - 1) * cMatrixEntry ν h j k =
      (chebLobattoBeta ν j) ^ ν * ∑ ℓ ∈ Finset.range ν,
        (Nat.choose (ν - 1) ℓ : ℝ) * ((-1 : ℝ) ^ ℓ / ((ℓ : ℝ) + 1) ^ 2) *
          (((ℓ : ℝ) + 1) * Real.log (h * chebLobattoBeta ν j) - 1) +
        ((-1 : ℝ) ^ ν / (2 : ℝ) ^ (2 * ν - 1)) * logChebMoment h (chebLobattoEta ν j) ν := by
  have hν0 : (ν : ℝ) ≠ 0 := by positivity
  have hsub := sum_beta_pow_mul_cMatrixEntry_sub_corr hν h j (ν - 1)
  have hcorr := sum_beta_pow_mul_cMatrixEntryCorr_eq hν hh hj1 hjν (by omega : ν - 1 < ν)
  rw [show ν - 1 + 1 = ν by omega] at hsub hcorr
  have hmom : chebLobattoMomentSum ν ν ν = (ν : ℝ) / (2 : ℝ) ^ (2 * ν - 1) := by
    by_cases hν1 : ν = 1
    · subst hν1; norm_num [chebLobattoMomentSum_one le_rfl 1]
    · rw [chebLobattoMomentSum_paper_eq hν hν (Or.inr ⟨le_rfl, by omega⟩),
        ite_eq_right hν1, ite_eq_right (by omega),
        ite_eq_right (by omega : ¬ ν + 1 ≤ ν),
        ite_eq_right (by omega : ¬ (ν = ν - 1 ∧ ν + 2 ≤ ν)),
        ite_eq_left ⟨rfl, le_rfl⟩, Nat.sub_self, Nat.choose_zero_right]
      simp
  rw [hcorr, hmom] at hsub
  have hprod : ((-1 : ℝ) ^ ν * logChebMoment h (chebLobattoEta ν j) ν / (ν : ℝ)) *
      ((ν : ℝ) / (2 : ℝ) ^ (2 * ν - 1)) =
      ((-1 : ℝ) ^ ν / (2 : ℝ) ^ (2 * ν - 1)) * logChebMoment h (chebLobattoEta ν j) ν := by
    field_simp [hν0]
  linarith

private lemma abs_eval_U_le_of_mem_Icc (n : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |(Polynomial.Chebyshev.U ℝ (n : ℤ)).eval x| ≤ (n : ℝ) + 1 := by
  let θ : ℝ := Real.arccos x
  rw [← Real.cos_arccos hx.1 hx.2]
  by_cases hsin : Real.sin θ = 0
  · have hcos_sq : (Real.cos θ) ^ 2 = 1 := by
      have hsq := Real.sin_sq_add_cos_sq θ
      rw [hsin, zero_pow two_ne_zero, zero_add] at hsq; exact hsq
    rcases sq_eq_one_iff.mp hcos_sq with h1 | hm1
    · rw [h1, Polynomial.Chebyshev.U_eval_one, abs_of_nonneg (by positivity)]; simp
    · rw [hm1, Polynomial.Chebyshev.U_eval_neg_one, Int.cast_negOnePow_natCast, abs_mul, abs_pow,
        abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (by positivity)]; simp
  · induction n with
    | zero => simp
    | succ k ih =>
      have hsin_step : (Polynomial.Chebyshev.U ℝ ((k + 1 : ℕ) : ℤ)).eval (Real.cos θ) =
          (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval (Real.cos θ) * Real.cos θ +
            Real.cos (((k : ℝ) + 1) * θ) := by
        apply mul_right_cancel₀ hsin
        have hU0 := Polynomial.Chebyshev.U_real_cos θ (k : ℤ)
        have hU1 := Polynomial.Chebyshev.U_real_cos θ ((k + 1 : ℕ) : ℤ)
        rw [show (((k + 1 : ℕ) : ℤ) + 1 : ℝ) * θ = ((k : ℝ) + 1) * θ + θ by push_cast; ring]
          at hU1
        rw [show ((k : ℤ) + 1 : ℝ) * θ = ((k : ℝ) + 1) * θ by push_cast; ring] at hU0
        rw [hU1, Real.sin_add, ← hU0]; ring
      rw [hsin_step]
      have htri := abs_add_le
        ((Polynomial.Chebyshev.U ℝ (k : ℤ)).eval (Real.cos θ) * Real.cos θ)
        (Real.cos (((k : ℝ) + 1) * θ))
      have hterm1 : |(Polynomial.Chebyshev.U ℝ (k : ℤ)).eval (Real.cos θ) * Real.cos θ| ≤
          (k : ℝ) + 1 := by
        rw [abs_mul]
        exact (mul_le_mul ih (Real.abs_cos_le_one θ) (abs_nonneg _) (by positivity)).trans_eq
          (mul_one _)
      push_cast; linarith [Real.abs_cos_le_one (((k : ℝ) + 1) * θ)]

private lemma abs_eval_V_le_of_mem_Icc (r : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |(Polynomial.Chebyshev.V ℝ r).eval x| ≤ 2 * (r : ℝ) + 1 := by
  have heq : (Polynomial.Chebyshev.V ℝ r).eval x =
      (-1 : ℝ) ^ r * (Polynomial.Chebyshev.W ℝ r).eval (-x) := by
    simpa [neg_neg] using Polynomial.Chebyshev.V_eval_neg ℝ r (-x)
  rw [heq, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  cases r with
  | zero => simp
  | succ k =>
    rw [Polynomial.Chebyshev.W_eq_U_add, Polynomial.eval_add]
    have htri := abs_add_le ((Polynomial.Chebyshev.U ℝ ((k + 1 : ℕ) : ℤ)).eval (-x))
      ((Polynomial.Chebyshev.U ℝ (k : ℤ)).eval (-x))
    have hnx : -x ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have h1 := abs_eval_U_le_of_mem_Icc (k + 1) hnx
    have h0 := abs_eval_U_le_of_mem_Icc k hnx
    push_cast at htri h1 ⊢; linarith

/-- Uniform Lebesgue-type operator bound for `chebThirdApproxCorr` on `[x₀, x₀ + h]` depending
only on nodal values `1 ≤ k ≤ ν` (since `1 - chebLobattoEta ν 0 = 0`). -/
theorem abs_chebThirdApproxCorr_le {ν : ℕ} (hν : 1 ≤ ν) (x₀ : ℝ) {h : ℝ} (hh : 0 < h)
    (u : ℕ → ℝ) {M : ℝ} (hM0 : 0 ≤ M) (hu : ∀ k, 1 ≤ k → k ≤ ν → |u k| ≤ M)
    {x : ℝ} (hx : x ∈ Set.Icc x₀ (x₀ + h)) :
    |chebThirdApproxCorr ν x₀ h u x| ≤
      (2 * ∑ r ∈ Finset.range ν, (2 * (r : ℝ) + 1) ^ 2) * M := by
  have ht_mem : 2 / h * (x - x₀) - 1 ∈ Set.Icc (-1 : ℝ) 1 := by
    have h0 : 0 ≤ x - x₀ := sub_nonneg.mpr hx.1
    refine ⟨by linarith [show 0 ≤ 2 / h * (x - x₀) by positivity], ?_⟩
    have hle2 : 2 / h * (x - x₀) ≤ 2 :=
      (mul_le_mul_of_nonneg_left (by linarith [hx.2]) (by positivity)).trans_eq
        (div_mul_cancel₀ 2 hh.ne')
    linarith
  have hcoeff_le : ∀ r : ℕ, |chebThirdCoeff ν u r| ≤ 2 * (2 * (r : ℝ) + 1) * M := fun r ↦ by
    rw [chebThirdCoeff_def, doublePrimeSum_eq_sum_range_weights hν]
    have hν_pos : (0 : ℝ) < (ν : ℝ) := Nat.cast_pos.mpr hν
    rw [abs_mul, abs_of_pos (one_div_pos.mpr hν_pos)]
    have hterm_le : ∀ k ∈ Finset.range (ν + 1),
        |(1 / (1 + (if k = 0 then (1 : ℝ) else 0) + (if k = ν then 1 else 0))) *
          ((1 - chebLobattoEta ν k) *
            (Polynomial.Chebyshev.V ℝ r).eval (chebLobattoNode ν k) * u k)| ≤
          2 * (2 * (r : ℝ) + 1) * M := fun k hk ↦ by
      rcases Nat.eq_zero_or_pos k with rfl | hk1
      · simp only [↓reduceIte, one_div, chebLobattoEta_zero, sub_self, chebLobattoNode_zero,
          zero_mul, mul_zero, abs_zero]
        positivity
      · have hw_le : |(1 / (1 + (if k = 0 then (1 : ℝ) else 0) +
            (if k = ν then 1 else 0)))| ≤ 1 := by
          have hden : (1 : ℝ) ≤ 1 + (if k = 0 then (1 : ℝ) else 0) +
              (if k = ν then 1 else 0) := by split_ifs <;> norm_num
          rw [abs_of_nonneg (by positivity)]; exact div_le_one_of_le₀ hden (by positivity)
        have heta := chebLobattoEta_mem_Icc ν k
        have h1eta : |1 - chebLobattoEta ν k| ≤ 2 := by
          rw [abs_of_nonneg (by linarith [heta.2])]; linarith [heta.1]
        have hprod1 := mul_le_mul h1eta
          (abs_eval_V_le_of_mem_Icc r (chebLobattoNode_mem_Icc ν k)) (abs_nonneg _) zero_le_two
        have hprod2 := mul_le_mul hprod1 (hu k hk1 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
          (abs_nonneg _) (by positivity)
        rw [abs_mul, abs_mul, abs_mul]
        exact (mul_le_mul hw_le hprod2 (by positivity) zero_le_one).trans_eq (one_mul _)
    have hsum_bound : |∑ k ∈ Finset.range (ν + 1),
        (1 / (1 + (if k = 0 then (1 : ℝ) else 0) + (if k = ν then 1 else 0))) *
          ((1 - chebLobattoEta ν k) *
            (Polynomial.Chebyshev.V ℝ r).eval (chebLobattoNode ν k) * u k)| ≤
        (ν : ℝ) * (2 * (2 * (r : ℝ) + 1) * M) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.sum_range_succ', show |(1 / (1 + (if (0 : ℕ) = 0 then (1 : ℝ) else 0) +
          (if (0 : ℕ) = ν then 1 else 0))) * ((1 - chebLobattoEta ν 0) *
          (Polynomial.Chebyshev.V ℝ r).eval (chebLobattoNode ν 0) * u 0)| = 0 by
        simp [chebLobattoEta_zero], add_zero]
      refine (Finset.sum_le_sum fun k hk ↦ hterm_le (k + 1)
        (Finset.mem_range.mpr (Nat.succ_lt_succ (Finset.mem_range.mp hk)))).trans_eq ?_
      simp [Finset.sum_const, nsmul_eq_mul]
    calc 1 / (ν : ℝ) * |∑ k ∈ Finset.range (ν + 1), _|
        ≤ 1 / (ν : ℝ) * ((ν : ℝ) * (2 * (2 * (r : ℝ) + 1) * M)) :=
          mul_le_mul_of_nonneg_left hsum_bound (by positivity)
      _ = 2 * (2 * (r : ℝ) + 1) * M := by field_simp [hν_pos.ne']
  rw [chebThirdApproxCorr_def]
  calc |∑ r ∈ Finset.range ν,
        chebThirdCoeff ν u r * (Polynomial.Chebyshev.V ℝ r).eval (2 / h * (x - x₀) - 1)|
      ≤ ∑ r ∈ Finset.range ν,
          |chebThirdCoeff ν u r * (Polynomial.Chebyshev.V ℝ r).eval (2 / h * (x - x₀) - 1)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ r ∈ Finset.range ν, (2 * (2 * (r : ℝ) + 1) ^ 2 * M) :=
        Finset.sum_le_sum fun r _ ↦ by
          rw [abs_mul]
          exact (mul_le_mul (hcoeff_le r) (abs_eval_V_le_of_mem_Icc r ht_mem) (abs_nonneg _)
            (by positivity)).trans_eq (by ring)
    _ = (2 * ∑ r ∈ Finset.range ν, (2 * (r : ℝ) + 1) ^ 2) * M := by
        rw [Finset.mul_sum, ← Finset.sum_mul]

/-- Order-`O(h ^ ν)` uniform interpolation error bound on `[x₀, x₀ + h]` for
`chebThirdApproxCorr` applied to any `C^ν` function `g` with `ν`-th derivative bounded by `M`. -/
theorem abs_sub_chebThirdApproxCorr_le_of_contDiffOn {ν : ℕ} (hν : 1 ≤ ν) (x₀ : ℝ)
    {h : ℝ} (hh : 0 < h) {g : ℝ → ℝ} (hg : ContDiffOn ℝ ν g (Set.Icc x₀ (x₀ + h)))
    {M : ℝ} (hM : ∀ y ∈ Set.Icc x₀ (x₀ + h),
      |iteratedDerivWithin ν g (Set.Icc x₀ (x₀ + h)) y| ≤ M)
    {x : ℝ} (hx : x ∈ Set.Icc x₀ (x₀ + h)) :
    |g x - chebThirdApproxCorr ν x₀ h (fun k ↦ g (x₀ + chebLobattoBeta ν k * h)) x| ≤
      ((1 + 2 * ∑ r ∈ Finset.range ν, (2 * (r : ℝ) + 1) ^ 2) /
        (Nat.factorial (ν - 1) : ℝ)) * M * h ^ ν := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM x₀ ⟨le_rfl, by linarith⟩)
  let m : ℕ := ν - 1
  have hm_succ : m + 1 = ν := Nat.sub_add_cancel hν
  let Tpoly : ℝ[X] := ∑ k ∈ Finset.range (m + 1),
    Polynomial.C ((Nat.factorial k : ℝ)⁻¹ *
      iteratedDerivWithin k g (Set.Icc x₀ (x₀ + h)) x₀) * (Polynomial.X - Polynomial.C x₀) ^ k
  have hT_eval : ∀ z : ℝ, Tpoly.eval z = taylorWithinEval g m (Set.Icc x₀ (x₀ + h)) x₀ z := by
    intro z; rw [taylor_within_apply]; dsimp only [Tpoly]; rw [Polynomial.eval_finsetSum]
    exact Finset.sum_congr rfl fun k _ ↦ by
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_sub,
        Polynomial.eval_X, smul_eq_mul]; ring
  have hT_deg : Tpoly.degree < ν := by
    refine (Polynomial.degree_sum_le _ _).trans_lt
      ((Finset.sup_lt_iff (WithBot.bot_lt_coe ν)).mpr fun k hk ↦ ?_)
    have hk_lt : k < ν := by rw [Finset.mem_range, hm_succ] at hk; exact hk
    calc (Polynomial.C ((Nat.factorial k : ℝ)⁻¹ *
            iteratedDerivWithin k g (Set.Icc x₀ (x₀ + h)) x₀) *
            (Polynomial.X - Polynomial.C x₀) ^ k).degree
        ≤ (Polynomial.C _).degree + ((Polynomial.X - Polynomial.C x₀) ^ k).degree :=
          Polynomial.degree_mul_le _ _
      _ ≤ 0 + k • (Polynomial.X - Polynomial.C x₀).degree :=
          add_le_add Polynomial.degree_C_le (Polynomial.degree_pow_le _ _)
      _ = (k : WithBot ℕ) := by rw [Polynomial.degree_X_sub_C, zero_add, nsmul_one]
      _ < (ν : WithBot ℕ) := WithBot.coe_lt_coe.mpr hk_lt
  have hrem : ∀ z ∈ Set.Icc x₀ (x₀ + h),
      |g z - Tpoly.eval z| ≤ M * h ^ ν / (Nat.factorial m : ℝ) := fun z hz ↦ by
    have hg_m : ContDiffOn ℝ ((m : WithTop ℕ∞) + 1) g (Set.Icc x₀ (x₀ + h)) := by
      have hcast : ((m : WithTop ℕ∞) + 1) = (ν : WithTop ℕ∞) := by exact_mod_cast hm_succ
      rwa [hcast]
    have htb := taylor_mean_remainder_bound hg_m hz fun y hy ↦ by
      rw [hm_succ, Real.norm_eq_abs]; exact hM y hy
    rw [Real.norm_eq_abs, ← hT_eval z, hm_succ] at htb
    have hpow : (z - x₀) ^ ν ≤ h ^ ν :=
      pow_le_pow_left₀ (sub_nonneg.mpr hz.1) (by linarith [hz.2] : z - x₀ ≤ h) ν
    exact htb.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hM0)
      (Nat.cast_nonneg _))
  have hrepro := chebThirdApproxCorr_eq_of_degree_lt (x₀ := x₀) hν hh.ne' hT_deg x
  have hdecomp : g x - chebThirdApproxCorr ν x₀ h (fun k ↦ g (x₀ + chebLobattoBeta ν k * h)) x =
      (g x - Tpoly.eval x) - chebThirdApproxCorr ν x₀ h
        (fun k ↦ g (x₀ + chebLobattoBeta ν k * h) - Tpoly.eval (x₀ + chebLobattoBeta ν k * h))
        x := by rw [← chebThirdApproxCorr_sub, hrepro]; ring
  have hcheb := abs_chebThirdApproxCorr_le hν x₀ hh
    (fun k ↦ g (x₀ + chebLobattoBeta ν k * h) - Tpoly.eval (x₀ + chebLobattoBeta ν k * h))
    (M := M * h ^ ν / (Nat.factorial m : ℝ))
    (by positivity) (fun k _ _ ↦ by
      have hβ := chebLobattoBeta_mem_Icc ν k
      exact hrem _ ⟨le_add_of_nonneg_right (mul_nonneg hβ.1 hh.le),
        by linarith [mul_le_mul_of_nonneg_right hβ.2 hh.le]⟩) hx
  rw [hdecomp]
  exact (abs_sub _ _).trans ((add_le_add (hrem x hx) hcheb).trans_eq (by dsimp only [m]; ring))

private lemma integral_abs_log_zero_le {d : ℝ} (hd : 0 ≤ d) :
    ∫ t in (0 : ℝ)..d, |Real.log t| ≤ d * (1 + |Real.log d|) := by
  rcases eq_or_lt_of_le hd with rfl | hd_pos
  · simp
  · by_cases hd1 : d ≤ 1
    · have heq_neg : ∫ t in (0 : ℝ)..d, |Real.log t| =
          -(∫ t in (0 : ℝ)..d, Real.log (1 * t) * t ^ 0) := by
        rw [← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [(by rw [MeasureTheory.ae_iff]; simp :
          ∀ᵐ t ∂MeasureTheory.volume, t ≠ (0 : ℝ))] with t _ ht_mem
        rw [Set.uIoc_of_le hd_pos.le] at ht_mem
        rw [abs_of_nonpos (Real.log_nonpos ht_mem.1.le (ht_mem.2.trans hd1)),
          one_mul, pow_zero, mul_one]
      rw [heq_neg, integral_log_mul_pow 1 d zero_lt_one hd_pos 0]
      simp only [Nat.cast_zero, zero_add, pow_one, div_one, one_mul]
      rw [abs_of_nonpos (Real.log_nonpos hd_pos.le hd1)]; linarith
    · push Not at hd1
      have hint1 : IntervalIntegrable (fun t : ℝ ↦ |Real.log t|) MeasureTheory.volume 0 1 :=
        intervalIntegral.intervalIntegrable_log'.norm
      have hint2 : IntervalIntegrable (fun t : ℝ ↦ |Real.log t|) MeasureTheory.volume 1 d :=
        intervalIntegral.intervalIntegrable_log'.norm
      rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
      have hpart1 : ∫ t in (0 : ℝ)..1, |Real.log t| = 1 := by
        have heq_neg : ∫ t in (0 : ℝ)..1, |Real.log t| =
            -(∫ t in (0 : ℝ)..1, Real.log (1 * t) * t ^ 0) := by
          rw [← intervalIntegral.integral_neg]
          refine intervalIntegral.integral_congr_ae ?_
          filter_upwards [(by rw [MeasureTheory.ae_iff]; simp :
            ∀ᵐ t ∂MeasureTheory.volume, t ≠ (0 : ℝ))] with t _ ht_mem
          rw [Set.uIoc_of_le zero_le_one] at ht_mem
          rw [abs_of_nonpos (Real.log_nonpos ht_mem.1.le ht_mem.2), one_mul, pow_zero, mul_one]
        rw [heq_neg, integral_log_mul_pow 1 1 zero_lt_one zero_lt_one 0]; simp
      have hpart2 : ∫ t in (1 : ℝ)..d, |Real.log t| ≤ (d - 1) * Real.log d := by
        simpa [smul_eq_mul] using intervalIntegral.integral_mono_on hd1.le hint2
          intervalIntegrable_const fun t ht ↦ by
            rw [abs_of_nonneg (Real.log_nonneg ht.1)]
            exact Real.log_le_log (zero_lt_one.trans_le ht.1) ht.2
      rw [hpart1, abs_of_nonneg (Real.log_nonneg hd1.le)]; nlinarith [Real.log_nonneg hd1.le]

private lemma integral_abs_log_sub_le_step {a c h : ℝ} (hac : a ≤ c) (hh : 0 < h)
    (hca : c - a ≤ h) :
    ∫ s in a..c, |Real.log (c - s)| ≤ h * (1 + |Real.log h|) := by
  have hcomp : ∫ s in a..c, |Real.log (c - s)| = ∫ t in (0 : ℝ)..(c - a), |Real.log t| := by
    simpa [sub_self] using intervalIntegral.integral_comp_sub_left (fun t : ℝ ↦ |Real.log t|) c
      (a := a) (b := c)
  rw [hcomp]
  exact (intervalIntegral.integral_mono_interval le_rfl (sub_nonneg.mpr hac) hca
    (MeasureTheory.ae_of_all _ fun _ ↦ abs_nonneg _)
    intervalIntegral.intervalIntegrable_log'.norm).trans (integral_abs_log_zero_le hh.le)

private lemma mul_one_add_abs_log_le {h X : ℝ} (hh : 0 < h) (hhX : h ≤ X) :
    h * (1 + |Real.log h|) ≤ 2 + X ^ 2 := by
  by_cases hh1 : h ≤ 1
  · rw [abs_of_nonpos (Real.log_nonpos hh.le hh1)]
    nlinarith [Real.self_sub_one_le_mul_log hh.le, sq_nonneg X]
  · push Not at hh1
    rw [abs_of_nonneg (Real.log_nonneg hh1.le)]
    nlinarith [Real.log_le_sub_one_of_pos hh, pow_le_pow_left₀ hh.le hhX 2]

/-- Subinterval consistency bound `O(h_i ^ (ν + 1) * (1 + |log h_i|))` for
`localLogResidualCorr`. -/
theorem localLogResidualCorr_step_bound {X : ℝ} (P : MeshPartition X) {ν : ℕ} (hν : 1 ≤ ν)
    {g : ℝ → ℝ} (i : Fin P.N) (hg : ContDiffOn ℝ ν g (Set.Icc (P.x i.castSucc) (P.x i.succ)))
    {M : ℝ} (hM : ∀ y ∈ Set.Icc (P.x i.castSucc) (P.x i.succ),
      |iteratedDerivWithin ν g (Set.Icc (P.x i.castSucc) (P.x i.succ)) y| ≤ M)
    {j : ℕ} (hj : j ≤ ν) :
    |localLogResidualCorr P ν g i j| ≤
      ((1 + 2 * ∑ r ∈ Finset.range ν, (2 * (r : ℝ) + 1) ^ 2) /
        (Nat.factorial (ν - 1) : ℝ)) * M *
        (P.step i) ^ (ν + 1) * (1 + |Real.log (P.step i)|) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM (P.x i.castSucc) ⟨le_rfl, by
    have hp := P.step_pos i; rw [MeshPartition.step_def] at hp; linarith⟩)
  rw [localLogResidualCorr_eq_integral P hν i hg.continuousOn hj]
  let a : ℝ := P.x i.castSucc
  let c : ℝ := P.collocPoint ν i j
  have hsub := P.collocPoint_mem_subinterval ν i j
  have hstep_pos := P.step_pos i
  have ha_add_h : a + P.step i = P.x i.succ := by dsimp only [a]; rw [MeshPartition.step_def]; ring
  let K_nu : ℝ := ((1 + 2 * ∑ r ∈ Finset.range ν, (2 * (r : ℝ) + 1) ^ 2) /
    (Nat.factorial (ν - 1) : ℝ))
  let E_bound : ℝ := K_nu * M * (P.step i) ^ ν
  have hE_nn : 0 ≤ E_bound := by dsimp only [E_bound, K_nu]; positivity
  have hinterp : ∀ s ∈ Set.Icc a c,
      |g s - chebThirdApproxCorr ν a (P.step i) (fun k ↦ g (P.collocPoint ν i k)) s| ≤
        E_bound := fun s hs ↦ by
    have hs_full : s ∈ Set.Icc a (a + P.step i) := ⟨hs.1, hs.2.trans (ha_add_h ▸ hsub.2)⟩
    have hg' : ContDiffOn ℝ ν g (Set.Icc a (a + P.step i)) := by rwa [ha_add_h]
    have hM' : ∀ y ∈ Set.Icc a (a + P.step i),
        |iteratedDerivWithin ν g (Set.Icc a (a + P.step i)) y| ≤ M := by rw [ha_add_h]; exact hM
    simpa only [MeshPartition.collocPoint_def] using
      abs_sub_chebThirdApproxCorr_le_of_contDiffOn hν a hstep_pos hg' hM' hs_full
  have hint_prod := (intervalIntegrable_log_sub_mul_continuousOn hsub.1
    ((hg.continuousOn.mono (Set.Icc_subset_Icc le_rfl hsub.2)).sub
      (continuous_chebThirdApproxCorr ν a (P.step i)
        (fun k ↦ g (P.collocPoint ν i k))).continuousOn)).norm
  have hlog_base : IntervalIntegrable (fun s ↦ |Real.log (c - s)|) MeasureTheory.volume a c := by
    have h0 : IntervalIntegrable (fun t : ℝ ↦ |Real.log t|) MeasureTheory.volume 0 (c - a) :=
      intervalIntegral.intervalIntegrable_log'.norm
    simpa [sub_self] using (h0.comp_sub_left c).symm
  have hint_log : IntervalIntegrable (fun s ↦ |Real.log (c - s)| * E_bound)
      MeasureTheory.volume a c := hlog_base.mul_const E_bound
  have hca_le : c - a ≤ P.step i := by
    dsimp only [a, c]; rw [MeshPartition.step_def]; linarith [hsub.2]
  calc |∫ s in a..c, Real.log (c - s) *
        (g s - chebThirdApproxCorr ν a (P.step i) (fun k ↦ g (P.collocPoint ν i k)) s)|
      ≤ ∫ s in a..c, |Real.log (c - s) *
          (g s - chebThirdApproxCorr ν a (P.step i) (fun k ↦ g (P.collocPoint ν i k)) s)| :=
        intervalIntegral.abs_integral_le_integral_abs hsub.1
    _ ≤ ∫ s in a..c, |Real.log (c - s)| * E_bound :=
        intervalIntegral.integral_mono_on hsub.1 hint_prod hint_log fun s hs ↦ by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hinterp s hs) (abs_nonneg _)
    _ = E_bound * ∫ s in a..c, |Real.log (c - s)| := by
        rw [intervalIntegral.integral_mul_const, mul_comm]
    _ ≤ E_bound * (P.step i * (1 + |Real.log (P.step i)|)) :=
        mul_le_mul_of_nonneg_left (integral_abs_log_sub_le_step hsub.1 hstep_pos hca_le) hE_nn
    _ = K_nu * M * (P.step i) ^ (ν + 1) * (1 + |Real.log (P.step i)|) := by
        dsimp only [E_bound]; rw [pow_succ]; ring

/-- Uniform `O(hMax ^ ν)` bound on `localLogResidualCorr` across any partition `P` of `[0, X]`
given a bound `M` on the `ν`-th derivative of `g`. -/
theorem localLogResidualCorr_bound_of_deriv_bound {X : ℝ} (P : MeshPartition X) {ν : ℕ}
    (hν : 1 ≤ ν) {g : ℝ → ℝ} (i : Fin P.N)
    (hg : ContDiffOn ℝ ν g (Set.Icc (P.x i.castSucc) (P.x i.succ)))
    {M : ℝ} (hM : ∀ y ∈ Set.Icc (P.x i.castSucc) (P.x i.succ),
      |iteratedDerivWithin ν g (Set.Icc (P.x i.castSucc) (P.x i.succ)) y| ≤ M)
    {j : ℕ} (hj : j ≤ ν) :
    |localLogResidualCorr P ν g i j| ≤
      ((1 + 2 * ∑ r ∈ Finset.range ν, (2 * (r : ℝ) + 1) ^ 2) /
        (Nat.factorial (ν - 1) : ℝ)) * (2 + X ^ 2) * M * P.hMax ^ ν := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM (P.x i.castSucc) ⟨le_rfl, by
    have hp := P.step_pos i; rw [MeshPartition.step_def] at hp; linarith⟩)
  have hstep_pos := P.step_pos i
  have hstep_le_X : P.step i ≤ X := by
    rw [MeshPartition.step_def]; linarith [(P.x_castSucc_mem_Icc i).1, (P.x_succ_mem_Icc i).2]
  let K_nu : ℝ := ((1 + 2 * ∑ r ∈ Finset.range ν, (2 * (r : ℝ) + 1) ^ 2) /
    (Nat.factorial (ν - 1) : ℝ))
  have hK_nn : 0 ≤ K_nu := by dsimp only [K_nu]; positivity
  have hterm_nn : 0 ≤ K_nu * M * P.hMax ^ ν :=
    mul_nonneg (mul_nonneg hK_nn hM0) (pow_nonneg P.hMax_pos.le ν)
  calc |localLogResidualCorr P ν g i j|
      ≤ K_nu * M * (P.step i) ^ (ν + 1) * (1 + |Real.log (P.step i)|) :=
        localLogResidualCorr_step_bound P hν i hg hM hj
    _ = K_nu * M * (P.step i) ^ ν * (P.step i * (1 + |Real.log (P.step i)|)) := by
        rw [pow_succ]; ring
    _ ≤ K_nu * M * P.hMax ^ ν * (2 + X ^ 2) :=
        mul_le_mul
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hstep_pos.le (P.step_le_hMax i) ν)
            (mul_nonneg hK_nn hM0))
          (mul_one_add_abs_log_le hstep_pos hstep_le_X) (by positivity) hterm_nn
    _ = K_nu * (2 + X ^ 2) * M * P.hMax ^ ν := by ring

/-- Mesh-independent `O(hMax ^ ν)` consistency bound for `localLogResidualCorr P ν y i j`
whenever `y` is `C^ν` on `[0, X]`. -/
theorem localLogResidualCorr_bound {X : ℝ} (hX : 0 < X) {ν : ℕ} (hν : 1 ≤ ν) {y : ℝ → ℝ}
    (hy : ContDiffOn ℝ ν y (Set.Icc 0 X)) :
    ∃ P_const > 0, ∀ (P : MeshPartition X) (i : Fin P.N) {j : ℕ}, j ≤ ν →
      |localLogResidualCorr P ν y i j| ≤ P_const * P.hMax ^ ν := by
  have huX : UniqueDiffOn ℝ (Set.Icc 0 X) := uniqueDiffOn_Icc hX
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.bddAbove_image
    (hy.continuousOn_iteratedDerivWithin le_rfl huX).norm
  let M : ℝ := max M₀ 0 + 1
  have hM_pos : 0 < M := by linarith [le_max_right M₀ 0]
  let K_nu : ℝ := ((1 + 2 * ∑ r ∈ Finset.range ν, (2 * (r : ℝ) + 1) ^ 2) /
    (Nat.factorial (ν - 1) : ℝ))
  have hK_pos : 0 < K_nu := by dsimp only [K_nu]; positivity
  refine ⟨K_nu * (2 + X ^ 2) * M, by positivity, fun P i {j} hj ↦ ?_⟩
  have hab_lt : P.x i.castSucc < P.x i.succ := by
    have hp := P.step_pos i; rw [MeshPartition.step_def] at hp; linarith
  have hsub_Icc : Set.Icc (P.x i.castSucc) (P.x i.succ) ⊆ Set.Icc 0 X :=
    Set.Icc_subset_Icc (P.x_castSucc_mem_Icc i).1 (P.x_succ_mem_Icc i).2
  have hM_sub : ∀ s ∈ Set.Icc (P.x i.castSucc) (P.x i.succ),
      |iteratedDerivWithin ν y (Set.Icc (P.x i.castSucc) (P.x i.succ)) s| ≤ M := fun s hs ↦ by
    rw [← Real.norm_eq_abs, ← norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin,
      iteratedFDerivWithin_subset hsub_Icc (uniqueDiffOn_Icc hab_lt) huX hy hs,
      norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin]
    linarith [hM₀ ⟨s, hsub_Icc hs, rfl⟩, le_max_left M₀ 0]
  exact localLogResidualCorr_bound_of_deriv_bound P hν i (hy.mono hsub_Icc) hM_sub hj

end LocalConsistency

end Papers.arxiv_2307_09419
