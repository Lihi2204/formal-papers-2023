module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tan Van Vu, Tomotaka Kuwahara, Keiji Saito,
   "Optimal light cone for macroscopic particle transport in long-range systems: A quantum speed
   limit approach", arXiv:2307.01059 (v2), https://arxiv.org/abs/2307.01059, DOI:
   https://doi.org/10.22331/q-2024-09-25-1483. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_01059.Defs
public import TauCeti.MeasureTheory.OptimalTransport.Finite.Duality
public import PaperLib.MeasureTheory.OptimalTransport.FiniteKantorovich
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Discrete Kantorovich--Rubinstein Duality, Unified Speed Limit, and Fock-Graph Transport Cost

Formalizes the optimal-transport foundations from `main.tex`
(`arXiv:2307.01059v2`), Appendix `\label{app:method}`.

## Main declarations

- `IsAdmissibleCoupling`, `transportCost`, `wassersteinDist`, `IsOneLipschitz`,
  `lemma5_kantorovich_rubinstein`, `wassersteinDist_eq_sSup_oneLipschitz`,
  `wassersteinDist_eq_dist_finiteProbMeasure`: discrete $L^1$-Wasserstein distance and Lemma 5
  bridged through `TauCeti.exists_cost_eq_finiteDualValue` and `OptimalTransport.FiniteProbMeasure`.
- `unified_speed_limit_integral`, `unified_speed_limit`: mass conservation and integral /
  time-averaged speed limits for antisymmetric flows on undirected graphs.
- `rpow_add_le_add_rpow`, `dist_rpow_triangle`, `FockPathCost`, `fockPathDist`,
  `fockPathDist_transfer_lower_bound`: snowflake metric and shortest-path Fock-graph metric.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2307.01059v2`), Lemma 5
(`\label{lem:KR.dual}`, Eq. `\label{eq:lem.dual}`) and Appendix `\label{app:method}`
(Eq. `\label{eq:prim.sl}` and Eqs. (35)--(38)).

## Formalization Notes

See `README.md#formalization-notes` §1.2 (explicit `c_{ii} = 0` requirement in Lemma 5).
-/

public section

noncomputable section

open Filter Set MeasureTheory
open scoped BigOperators

namespace Papers.arxiv_2307_01059

/-! ### 1. Discrete $L^1$-Wasserstein Distance and Lemma 5 (Kantorovich--Rubinstein Duality) -/

section Wasserstein

/-- An admissible discrete transport plan `π` redistributing `x` to `y`: `π i j ≥ 0`,
row sums `∑ j, π i j = y i`, and column sums `∑ i, π i j = x j`. -/
def IsAdmissibleCoupling {ι : Type*} [Fintype ι] (x y : ι → ℝ) (π : ι → ι → ℝ) : Prop :=
  (∀ i j, 0 ≤ π i j) ∧ (∀ i, ∑ j, π i j = y i) ∧ (∀ j, ∑ i, π i j = x j)

lemma isAdmissibleCoupling_def {ι : Type*} [Fintype ι] (x y : ι → ℝ) (π : ι → ι → ℝ) :
    IsAdmissibleCoupling x y π =
      ((∀ i j, 0 ≤ π i j) ∧ (∀ i, ∑ j, π i j = y i) ∧ (∀ j, ∑ i, π i j = x j)) := by rfl

@[simp, grind =]
lemma isAdmissibleCoupling_iff {ι : Type*} [Fintype ι] (x y : ι → ℝ) (π : ι → ι → ℝ) :
    IsAdmissibleCoupling x y π ↔
      (∀ i j, 0 ≤ π i j) ∧ (∀ i, ∑ j, π i j = y i) ∧ (∀ j, ∑ i, π i j = x j) := by rfl

/-- Total transport cost `∑ i, ∑ j, c i j * π i j` of a discrete transport plan `π`. -/
def transportCost {ι : Type*} [Fintype ι] (c : ι → ι → ℝ) (π : ι → ι → ℝ) : ℝ :=
  ∑ i, ∑ j, c i j * π i j

lemma transportCost_def {ι : Type*} [Fintype ι] (c : ι → ι → ℝ) (π : ι → ι → ℝ) :
    transportCost c π = ∑ i, ∑ j, c i j * π i j := by rfl

/-- Discrete $L^1$-Wasserstein distance `W(x, y)` defined as the infimum of
`transportCost c π` over admissible couplings `IsAdmissibleCoupling x y π`. -/
def wassersteinDist {ι : Type*} [Fintype ι] (c : ι → ι → ℝ) (x y : ι → ℝ) : ℝ :=
  sInf {r : ℝ | ∃ π, IsAdmissibleCoupling x y π ∧ transportCost c π = r}

lemma wassersteinDist_def {ι : Type*} [Fintype ι] (c : ι → ι → ℝ) (x y : ι → ℝ) :
    wassersteinDist c x y =
      sInf {r : ℝ | ∃ π, IsAdmissibleCoupling x y π ∧ transportCost c π = r} := by rfl

/-- Discrete `1`-Lipschitz condition `|φ i - φ j| ≤ c i j` with respect to cost `c`. -/
def IsOneLipschitz {ι : Type*} (c : ι → ι → ℝ) (φ : ι → ℝ) : Prop :=
  ∀ i j, |φ i - φ j| ≤ c i j

lemma isOneLipschitz_def {ι : Type*} (c : ι → ι → ℝ) (φ : ι → ℝ) :
    IsOneLipschitz c φ = (∀ i j, |φ i - φ j| ≤ c i j) := by rfl

@[simp, grind =]
lemma isOneLipschitz_iff {ι : Type*} (c : ι → ι → ℝ) (φ : ι → ℝ) :
    IsOneLipschitz c φ ↔ ∀ i j, |φ i - φ j| ≤ c i j := by rfl

lemma IsOneLipschitz.neg {ι : Type*} {c : ι → ι → ℝ} (hc_symm : ∀ i j, c i j = c j i)
    {φ : ι → ℝ} (hφ : IsOneLipschitz c φ) : IsOneLipschitz c (-φ) := by
  rw [isOneLipschitz_iff] at hφ ⊢
  intro i j
  have h := hφ j i
  rw [hc_symm j i] at h
  simpa [Pi.neg_apply, sub_eq_add_neg, add_comm] using h

lemma isOneLipschitz_zero {ι : Type*} {c : ι → ι → ℝ} (hc : ∀ i j, 0 ≤ c i j) :
    IsOneLipschitz c (fun _ ↦ 0) := by
  rw [isOneLipschitz_iff]; intro i j; simpa using hc i j

private lemma cost_nonneg_of_metric {ι : Type*} {c : ι → ι → ℝ}
    (hc_zero : ∀ i, c i i = 0) (hc_symm : ∀ i j, c i j = c j i)
    (hc_tri : ∀ i j k, c i k ≤ c i j + c j k) (i j : ι) : 0 ≤ c i j := by
  have h := hc_tri i j i; rw [hc_zero i, hc_symm j i] at h; linarith

lemma transportCost_nonneg {ι : Type*} [Fintype ι] {c π : ι → ι → ℝ}
    (hc : ∀ i j, 0 ≤ c i j) (hπ : ∀ i j, 0 ≤ π i j) : 0 ≤ transportCost c π := by
  rw [transportCost_def]
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg (hc i j) (hπ i j)

private lemma couplingCostSet_bddBelow {ι : Type*} [Fintype ι] {c : ι → ι → ℝ}
    (hc : ∀ i j, 0 ≤ c i j) (x y : ι → ℝ) :
    BddBelow {r : ℝ | ∃ π, IsAdmissibleCoupling x y π ∧ transportCost c π = r} :=
  ⟨0, by rintro _ ⟨π, hπ, rfl⟩; exact transportCost_nonneg hc hπ.1⟩

lemma exists_isAdmissibleCoupling {ι : Type*} [Fintype ι] {x y : ι → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) (hsum : ∑ i, x i = ∑ i, y i) :
    ∃ π, IsAdmissibleCoupling x y π := by
  let M : ℝ := ∑ i, x i
  by_cases hM : M = 0
  · have hx0 : ∀ i, x i = 0 := fun i ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hx k).1 hM i (Finset.mem_univ i)
    have hy0 : ∀ i, y i = 0 := fun i ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hy k).1 (hsum.symm.trans hM) i (Finset.mem_univ i)
    exact ⟨fun _ _ ↦ 0, fun _ _ ↦ le_rfl, fun i ↦ by simp [hy0 i], fun j ↦ by simp [hx0 j]⟩
  · have hMpos : 0 < M := lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ hx i) (Ne.symm hM)
    refine ⟨fun i j ↦ y i * x j / M, fun i j ↦ div_nonneg (mul_nonneg (hy i) (hx j)) hMpos.le,
      fun i ↦ ?_, fun j ↦ ?_⟩
    · simp_rw [← Finset.sum_div, ← Finset.mul_sum]; change y i * M / M = y i; field_simp [hM]
    · simp_rw [← Finset.sum_div, ← Finset.sum_mul]; rw [← hsum]
      change M * x j / M = x j; field_simp [hM]

lemma wassersteinDist_nonneg {ι : Type*} [Fintype ι] {c : ι → ι → ℝ}
    (hc : ∀ i j, 0 ≤ c i j) (x y : ι → ℝ) : 0 ≤ wassersteinDist c x y := by
  rw [wassersteinDist_def]
  exact Real.sInf_nonneg fun _ ⟨π, hπ, hr⟩ ↦ hr ▸ transportCost_nonneg hc hπ.1

lemma wassersteinDist_le_transportCost {ι : Type*} [Fintype ι] {c : ι → ι → ℝ}
    (hc : ∀ i j, 0 ≤ c i j) {x y : ι → ℝ} {π : ι → ι → ℝ} (hπ : IsAdmissibleCoupling x y π) :
    wassersteinDist c x y ≤ transportCost c π :=
  csInf_le (couplingCostSet_bddBelow hc x y) ⟨π, hπ, rfl⟩

/-- Weak Kantorovich--Rubinstein inequality: every `1`-Lipschitz potential gives a lower bound
on the cost of any admissible coupling (`(x - y)` orientation). -/
lemma sum_mul_sub_le_transportCost {ι : Type*} [Fintype ι] {c : ι → ι → ℝ} {x y : ι → ℝ}
    {π : ι → ι → ℝ} (hπ : IsAdmissibleCoupling x y π) {φ : ι → ℝ} (hφ : IsOneLipschitz c φ) :
    ∑ i, φ i * (x i - y i) ≤ transportCost c π := by
  rw [isAdmissibleCoupling_iff] at hπ; rw [isOneLipschitz_iff] at hφ
  have hx_eq : ∑ j, φ j * x j = ∑ i, ∑ j, φ j * π i j := by
    calc ∑ j, φ j * x j = ∑ j, φ j * ∑ i, π i j := by simp_rw [hπ.2.2]
      _ = ∑ j, ∑ i, φ j * π i j := Finset.sum_congr rfl fun j _ ↦ Finset.mul_sum _ _ _
      _ = ∑ i, ∑ j, φ j * π i j := Finset.sum_comm
  have hy_eq : ∑ i, φ i * y i = ∑ i, ∑ j, φ i * π i j := by
    calc ∑ i, φ i * y i = ∑ i, φ i * ∑ j, π i j := by simp_rw [hπ.2.1]
      _ = ∑ i, ∑ j, φ i * π i j := Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
  calc ∑ i, φ i * (x i - y i) = ∑ i, φ i * x i - ∑ i, φ i * y i := by
        simp_rw [mul_sub, Finset.sum_sub_distrib]
    _ = ∑ i, ∑ j, (φ j - φ i) * π i j := by
        rw [hx_eq, hy_eq, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ ≤ ∑ i, ∑ j, c i j * π i j :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_right
            ((le_abs_self _).trans (by simpa [abs_sub_comm] using hφ i j)) (hπ.1 i j)
    _ = transportCost c π := (transportCost_def c π).symm

/-- Weak Kantorovich--Rubinstein inequality in `(y - x)` orientation. -/
lemma sum_mul_sub_le_transportCost' {ι : Type*} [Fintype ι] {c : ι → ι → ℝ} {x y : ι → ℝ}
    {π : ι → ι → ℝ} (hπ : IsAdmissibleCoupling x y π) {φ : ι → ℝ} (hφ : IsOneLipschitz c φ) :
    ∑ i, φ i * (y i - x i) ≤ transportCost c π := by
  rw [isAdmissibleCoupling_iff] at hπ; rw [isOneLipschitz_iff] at hφ
  have hx_eq : ∑ j, φ j * x j = ∑ i, ∑ j, φ j * π i j := by
    calc ∑ j, φ j * x j = ∑ j, φ j * ∑ i, π i j := by simp_rw [hπ.2.2]
      _ = ∑ j, ∑ i, φ j * π i j := Finset.sum_congr rfl fun j _ ↦ Finset.mul_sum _ _ _
      _ = ∑ i, ∑ j, φ j * π i j := Finset.sum_comm
  have hy_eq : ∑ i, φ i * y i = ∑ i, ∑ j, φ i * π i j := by
    calc ∑ i, φ i * y i = ∑ i, φ i * ∑ j, π i j := by simp_rw [hπ.2.1]
      _ = ∑ i, ∑ j, φ i * π i j := Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
  calc ∑ i, φ i * (y i - x i) = ∑ i, φ i * y i - ∑ i, φ i * x i := by
        simp_rw [mul_sub, Finset.sum_sub_distrib]
    _ = ∑ i, ∑ j, (φ i - φ j) * π i j := by
        rw [hy_eq, hx_eq, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ ≤ ∑ i, ∑ j, c i j * π i j :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hφ i j)) (hπ.1 i j)
    _ = transportCost c π := (transportCost_def c π).symm

/-- Lower bound on `wassersteinDist` from a uniform lower bound over all admissible couplings. -/
theorem le_wassersteinDist_of_couplings {ι : Type*} [Fintype ι] {c : ι → ι → ℝ}
    {x y : ι → ℝ} (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) (hsum : ∑ i, x i = ∑ i, y i)
    {L : ℝ} (hL : ∀ π, IsAdmissibleCoupling x y π → L ≤ transportCost c π) :
    L ≤ wassersteinDist c x y := by
  obtain ⟨π₀, hπ₀⟩ := exists_isAdmissibleCoupling hx hy hsum
  rw [wassersteinDist_def]
  exact le_csInf ⟨transportCost c π₀, π₀, hπ₀, rfl⟩ fun _ ⟨π, hπ, hr⟩ ↦ hr ▸ hL π hπ

/-- Weak Kantorovich--Rubinstein lower bound: for any `1`-Lipschitz potential `φ`,
`∑ i, φ i * (y i - x i) ≤ wassersteinDist c x y`. -/
theorem wassersteinDist_ge_of_oneLipschitz {ι : Type*} [Fintype ι] {c : ι → ι → ℝ}
    {x y : ι → ℝ} (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) (hsum : ∑ i, x i = ∑ i, y i)
    {φ : ι → ℝ} (hφ : IsOneLipschitz c φ) :
    ∑ i, φ i * (y i - x i) ≤ wassersteinDist c x y :=
  le_wassersteinDist_of_couplings hx hy hsum fun _ hπ ↦ sum_mul_sub_le_transportCost' hπ hφ

/-- Weak Kantorovich--Rubinstein lower bound in `(x - y)` orientation. -/
theorem wassersteinDist_ge_of_oneLipschitz_sub {ι : Type*} [Fintype ι] {c : ι → ι → ℝ}
    {x y : ι → ℝ} (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) (hsum : ∑ i, x i = ∑ i, y i)
    {φ : ι → ℝ} (hφ : IsOneLipschitz c φ) :
    ∑ i, φ i * (x i - y i) ≤ wassersteinDist c x y :=
  le_wassersteinDist_of_couplings hx hy hsum fun _ hπ ↦ sum_mul_sub_le_transportCost hπ hφ

/-- Region-transfer lower bound on the Wasserstein distance (Methods Eq. `\label{eq:tmp2}`). -/
theorem region_transfer_le_wassersteinDist {ι : Type*} [Fintype ι] [DecidableEq ι]
    {c : ι → ι → ℝ} (hc : ∀ i j, 0 ≤ c i j) {x y : ι → ℝ} (hx : ∀ i, 0 ≤ x i)
    (hy : ∀ i, 0 ≤ y i) (hsum : ∑ i, x i = ∑ i, y i) (X Y : Finset ι) {d : ℝ}
    (hd0 : 0 ≤ d) (hd : ∀ i ∈ Y, ∀ j ∈ X, d ≤ c i j) :
    d * (∑ i ∈ Y, y i - ∑ j ∈ Finset.univ \ X, x j) ≤ wassersteinDist c x y := by
  refine le_wassersteinDist_of_couplings hx hy hsum fun π hπ ↦ ?_
  rw [isAdmissibleCoupling_iff] at hπ
  have hy_split : ∑ i ∈ Y, y i =
      (∑ i ∈ Y, ∑ j ∈ X, π i j) + ∑ i ∈ Y, ∑ j ∈ Finset.univ \ X, π i j := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← hπ.2.1 i, add_comm, Finset.sum_sdiff (Finset.subset_univ X)]
  have hx_split : ∑ j ∈ Finset.univ \ X, x j =
      (∑ j ∈ Finset.univ \ X, ∑ i ∈ Y, π i j) +
        ∑ j ∈ Finset.univ \ X, ∑ i ∈ Finset.univ \ Y, π i j := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← hπ.2.2 j, add_comm, Finset.sum_sdiff (Finset.subset_univ Y)]
  have hcomm : ∑ i ∈ Y, ∑ j ∈ Finset.univ \ X, π i j =
      ∑ j ∈ Finset.univ \ X, ∑ i ∈ Y, π i j := Finset.sum_comm
  have hnonneg_rest : 0 ≤ ∑ j ∈ Finset.univ \ X, ∑ i ∈ Finset.univ \ Y, π i j :=
    Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun i _ ↦ hπ.1 i j
  have hmass_le : ∑ i ∈ Y, y i - ∑ j ∈ Finset.univ \ X, x j ≤ ∑ i ∈ Y, ∑ j ∈ X, π i j := by
    linarith [hy_split, hx_split, hcomm, hnonneg_rest]
  calc d * (∑ i ∈ Y, y i - ∑ j ∈ Finset.univ \ X, x j) ≤ d * ∑ i ∈ Y, ∑ j ∈ X, π i j :=
        mul_le_mul_of_nonneg_left hmass_le hd0
    _ = ∑ i ∈ Y, ∑ j ∈ X, d * π i j := by simp_rw [Finset.mul_sum]
    _ ≤ ∑ i ∈ Y, ∑ j ∈ X, c i j * π i j := Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum
        fun j hj ↦ mul_le_mul_of_nonneg_right (hd i hi j hj) (hπ.1 i j)
    _ ≤ ∑ i ∈ Y, ∑ j : ι, c i j * π i j := Finset.sum_le_sum fun i _ ↦
        Finset.sum_le_univ_sum_of_nonneg fun j ↦ mul_nonneg (hc i j) (hπ.1 i j)
    _ ≤ transportCost c π := by
        rw [transportCost_def]
        exact Finset.sum_le_univ_sum_of_nonneg fun i ↦
          Finset.sum_nonneg fun j _ ↦ mul_nonneg (hc i j) (hπ.1 i j)

/-- Support-restricted lower bound on the Wasserstein distance
(Methods Eq. `\label{eq:thm2.tmp3}`). -/
theorem subset_support_le_wassersteinDist {ι : Type*} [Fintype ι] {c : ι → ι → ℝ}
    (hc : ∀ i j, 0 ≤ c i j) {x y : ι → ℝ} (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hsum : ∑ i, x i = ∑ i, y i) {S₀ T : Finset ι} (hx0 : ∀ j, j ∉ S₀ → x j = 0)
    {d : ℝ} (hd : ∀ i ∈ T, ∀ j ∈ S₀, d ≤ c i j) :
    d * ∑ i ∈ T, y i ≤ wassersteinDist c x y := by
  refine le_wassersteinDist_of_couplings hx hy hsum fun π hπ ↦ ?_
  rw [isAdmissibleCoupling_iff] at hπ
  have hpi_zero : ∀ i, ∀ j, j ∉ S₀ → π i j = 0 := fun i j hj ↦ by
    have hsumj : ∑ a : ι, π a j = 0 := (hπ.2.2 j).trans (hx0 j hj)
    exact (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦ hπ.1 a j).1 hsumj i (Finset.mem_univ i)
  have hy_eq : ∑ i ∈ T, y i = ∑ i ∈ T, ∑ j ∈ S₀, π i j := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← hπ.2.1 i]
    exact (Finset.sum_subset (Finset.subset_univ S₀) fun j _ hj ↦ hpi_zero i j hj).symm
  calc d * ∑ i ∈ T, y i = ∑ i ∈ T, ∑ j ∈ S₀, d * π i j := by rw [hy_eq]; simp_rw [Finset.mul_sum]
    _ ≤ ∑ i ∈ T, ∑ j ∈ S₀, c i j * π i j := Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum
        fun j hj ↦ mul_le_mul_of_nonneg_right (hd i hi j hj) (hπ.1 i j)
    _ ≤ ∑ i ∈ T, ∑ j : ι, c i j * π i j := Finset.sum_le_sum fun i _ ↦
        Finset.sum_le_univ_sum_of_nonneg fun j ↦ mul_nonneg (hc i j) (hπ.1 i j)
    _ ≤ transportCost c π := by
        rw [transportCost_def]
        exact Finset.sum_le_univ_sum_of_nonneg fun i ↦
          Finset.sum_nonneg fun j _ ↦ mul_nonneg (hc i j) (hπ.1 i j)

private lemma exists_optimal_coupling_and_oneLipschitz {ι : Type*} [Fintype ι] {c : ι → ι → ℝ}
    (hc_zero : ∀ i, c i i = 0) (hc_symm : ∀ i j, c i j = c j i)
    (hc_tri : ∀ i j k, c i k ≤ c i j + c j k) {x y : ι → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) (hsum : ∑ i, x i = ∑ i, y i) :
    ∃ (π : ι → ι → ℝ) (φ : ι → ℝ),
      IsAdmissibleCoupling x y π ∧ IsOneLipschitz c φ ∧
        transportCost c π = ∑ i, φ i * (x i - y i) := by
  have hc_nonneg : ∀ i j, 0 ≤ c i j := cost_nonneg_of_metric hc_zero hc_symm hc_tri
  let M : ℝ := ∑ i, x i
  by_cases hM : M = 0
  · have hx0 : ∀ i, x i = 0 := fun i ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hx k).1 hM i (Finset.mem_univ i)
    have hy0 : ∀ i, y i = 0 := fun i ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hy k).1 (hsum.symm.trans hM) i (Finset.mem_univ i)
    refine ⟨fun _ _ ↦ 0, fun _ ↦ 0, ?_, isOneLipschitz_zero hc_nonneg, ?_⟩
    · rw [isAdmissibleCoupling_iff]
      exact ⟨fun _ _ ↦ le_rfl, fun i ↦ by simp [hy0 i], fun j ↦ by simp [hx0 j]⟩
    · simp [transportCost_def]
  · have hMpos : 0 < M := lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ hx i) (Ne.symm hM)
    have hμ_sum : ∑ i : ι, ENNReal.ofReal (y i / M) = 1 := by
      rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ div_nonneg (hy i) hMpos.le,
        ← Finset.sum_div, ← hsum]
      change ENNReal.ofReal (M / M) = 1; rw [div_self hM, ENNReal.ofReal_one]
    have hν_sum : ∑ i : ι, ENNReal.ofReal (x i / M) = 1 := by
      rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ div_nonneg (hx i) hMpos.le, ← Finset.sum_div]
      change ENNReal.ofReal (M / M) = 1; rw [div_self hM, ENNReal.ofReal_one]
    let μ : PMF ι := PMF.ofFintype (fun i ↦ ENNReal.ofReal (y i / M)) hμ_sum
    let ν : PMF ι := PMF.ofFintype (fun i ↦ ENNReal.ofReal (x i / M)) hν_sum
    let c' : ι × ι → ℝ := fun p ↦ c p.1 p.2
    obtain ⟨A, f, g, -, hfeas, hdual_eq⟩ := TauCeti.exists_cost_eq_finiteDualValue c' μ ν
    have hne : (Finset.univ : Finset ι).Nonempty := ⟨μ.support_nonempty.some, Finset.mem_univ _⟩
    let π : ι → ι → ℝ := fun i j ↦ M * A.toRealFun (i, j)
    let φ : ι → ℝ := fun j ↦ Finset.inf' Finset.univ hne (fun i : ι ↦ c i j - f i)
    have hμ_real : ∀ i, (μ i).toReal = y i / M := fun i ↦ by
      simp [μ, ENNReal.toReal_ofReal (div_nonneg (hy i) hMpos.le)]
    have hν_real : ∀ j, (ν j).toReal = x j / M := fun j ↦ by
      simp [ν, ENNReal.toReal_ofReal (div_nonneg (hx j) hMpos.le)]
    have hπ : IsAdmissibleCoupling x y π := by
      rw [isAdmissibleCoupling_iff]
      refine ⟨fun i j ↦ mul_nonneg hMpos.le (A.toRealFun_nonneg (i, j)), fun i ↦ ?_, fun j ↦ ?_⟩
      · rw [← Finset.mul_sum, A.sum_toRealFun_row i, hμ_real]; field_simp [hM]
      · rw [← Finset.mul_sum, A.sum_toRealFun_col j, hν_real]; field_simp [hM]
    have hφ_lip : IsOneLipschitz c φ := by
      have hdiff : ∀ j k, φ j - φ k ≤ c j k := fun j k ↦ by
        suffices h : φ j - c j k ≤ φ k by linarith
        refine Finset.le_inf' hne _ fun i _ ↦ ?_
        have h1 : φ j ≤ c i j - f i := Finset.inf'_le _ (Finset.mem_univ i)
        have h2 : c i j ≤ c i k + c k j := hc_tri i k j
        linarith [hc_symm j k]
      rw [isOneLipschitz_iff]; intro j k
      exact abs_le.2 ⟨by linarith [hdiff k j, hc_symm j k], hdiff j k⟩
    have hg_le : ∀ j, g j ≤ φ j := fun j ↦ Finset.le_inf' hne _ fun i _ ↦ by
      linarith [hfeas i j]
    have hf_le : ∀ i, f i ≤ -φ i := fun i ↦ by
      have hself : φ i ≤ c i i - f i := Finset.inf'_le _ (Finset.mem_univ i)
      rw [hc_zero i, zero_sub] at hself; linarith
    have hcost_eq : transportCost c π = M * A.cost c' := by
      rw [transportCost_def, A.cost_def, Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by simp only [π, c']; ring
    have hdual_le : M * A.cost c' ≤ ∑ i, φ i * (x i - y i) := by
      rw [hdual_eq, TauCeti.finiteDualValue_def, mul_add]
      have h1 : M * ∑ i, (μ i).toReal * f i ≤ ∑ i, (-φ i) * y i := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [hμ_real, show M * (y i / M * f i) = y i * f i by field_simp [hM], mul_comm (-φ i)]
        exact mul_le_mul_of_nonneg_left (hf_le i) (hy i)
      have h2 : M * ∑ j, (ν j).toReal * g j ≤ ∑ j, φ j * x j := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [hν_real, show M * (x j / M * g j) = x j * g j by field_simp [hM], mul_comm (φ j)]
        exact mul_le_mul_of_nonneg_left (hg_le j) (hx j)
      have hsum_eq : ∑ i, (-φ i) * y i + ∑ j, φ j * x j = ∑ i, φ i * (x i - y i) := by
        rw [add_comm, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      linarith
    exact ⟨π, φ, hπ, hφ_lip,
      le_antisymm (hcost_eq ▸ hdual_le) (sum_mul_sub_le_transportCost hπ hφ_lip)⟩

/-- Primal attainment for the discrete $L^1$-Wasserstein distance. -/
theorem exists_optimal_admissibleCoupling {ι : Type*} [Fintype ι] {c : ι → ι → ℝ}
    (hc_zero : ∀ i, c i i = 0) (hc_symm : ∀ i j, c i j = c j i)
    (hc_tri : ∀ i j k, c i k ≤ c i j + c j k) {x y : ι → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) (hsum : ∑ i, x i = ∑ i, y i) :
    ∃ π, IsAdmissibleCoupling x y π ∧ wassersteinDist c x y = transportCost c π := by
  have hc_nonneg := cost_nonneg_of_metric hc_zero hc_symm hc_tri
  obtain ⟨π, φ, hπ, hφ, heq⟩ :=
    exists_optimal_coupling_and_oneLipschitz hc_zero hc_symm hc_tri hx hy hsum
  refine ⟨π, hπ, le_antisymm (wassersteinDist_le_transportCost hc_nonneg hπ) ?_⟩
  rw [heq]; exact wassersteinDist_ge_of_oneLipschitz_sub hx hy hsum hφ

/-- Dual attainment for the discrete $L^1$-Wasserstein distance (`(x - y)` orientation). -/
theorem exists_optimal_oneLipschitz {ι : Type*} [Fintype ι] {c : ι → ι → ℝ}
    (hc_zero : ∀ i, c i i = 0) (hc_symm : ∀ i j, c i j = c j i)
    (hc_tri : ∀ i j k, c i k ≤ c i j + c j k) {x y : ι → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) (hsum : ∑ i, x i = ∑ i, y i) :
    ∃ φ, IsOneLipschitz c φ ∧ wassersteinDist c x y = ∑ i, φ i * (x i - y i) := by
  have hc_nonneg := cost_nonneg_of_metric hc_zero hc_symm hc_tri
  obtain ⟨π, φ, hπ, hφ, heq⟩ :=
    exists_optimal_coupling_and_oneLipschitz hc_zero hc_symm hc_tri hx hy hsum
  refine ⟨φ, hφ, le_antisymm ?_ (wassersteinDist_ge_of_oneLipschitz_sub hx hy hsum hφ)⟩
  exact (wassersteinDist_le_transportCost hc_nonneg hπ).trans_eq heq

/-- Dual attainment for the discrete $L^1$-Wasserstein distance (`(y - x)` orientation). -/
theorem exists_optimal_oneLipschitz_sub {ι : Type*} [Fintype ι] {c : ι → ι → ℝ}
    (hc_zero : ∀ i, c i i = 0) (hc_symm : ∀ i j, c i j = c j i)
    (hc_tri : ∀ i j k, c i k ≤ c i j + c j k) {x y : ι → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) (hsum : ∑ i, x i = ∑ i, y i) :
    ∃ φ, IsOneLipschitz c φ ∧ wassersteinDist c x y = ∑ i, φ i * (y i - x i) := by
  obtain ⟨φ, hφ, heq⟩ := exists_optimal_oneLipschitz hc_zero hc_symm hc_tri hx hy hsum
  refine ⟨-φ, hφ.neg hc_symm, heq.trans (Finset.sum_congr rfl fun i _ ↦ ?_)⟩
  simp only [Pi.neg_apply]; ring

/-- Supremum form of Kantorovich--Rubinstein duality (`(x - y)` orientation). -/
theorem wassersteinDist_eq_sSup_oneLipschitz {ι : Type*} [Fintype ι] {c : ι → ι → ℝ}
    (hc_zero : ∀ i, c i i = 0) (hc_symm : ∀ i j, c i j = c j i)
    (hc_tri : ∀ i j k, c i k ≤ c i j + c j k) {x y : ι → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) (hsum : ∑ i, x i = ∑ i, y i) :
    wassersteinDist c x y =
      sSup {r : ℝ | ∃ φ, IsOneLipschitz c φ ∧ ∑ i, φ i * (x i - y i) = r} := by
  have hc_nonneg := cost_nonneg_of_metric hc_zero hc_symm hc_tri
  obtain ⟨φ, hφ, heq⟩ := exists_optimal_oneLipschitz hc_zero hc_symm hc_tri hx hy hsum
  refine le_antisymm ?_ ?_
  · rw [heq]; refine le_csSup ⟨wassersteinDist c x y, ?_⟩ ⟨φ, hφ, rfl⟩
    rintro _ ⟨ψ, hψ, rfl⟩; exact wassersteinDist_ge_of_oneLipschitz_sub hx hy hsum hψ
  · refine csSup_le ⟨0, fun _ ↦ 0, isOneLipschitz_zero hc_nonneg, by simp⟩ ?_
    rintro _ ⟨ψ, hψ, rfl⟩; exact wassersteinDist_ge_of_oneLipschitz_sub hx hy hsum hψ

/-- Supremum form of Kantorovich--Rubinstein duality (`(y - x)` orientation). -/
theorem wassersteinDist_eq_sSup_oneLipschitz_sub {ι : Type*} [Fintype ι] {c : ι → ι → ℝ}
    (hc_zero : ∀ i, c i i = 0) (hc_symm : ∀ i j, c i j = c j i)
    (hc_tri : ∀ i j k, c i k ≤ c i j + c j k) {x y : ι → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) (hsum : ∑ i, x i = ∑ i, y i) :
    wassersteinDist c x y =
      sSup {r : ℝ | ∃ φ, IsOneLipschitz c φ ∧ ∑ i, φ i * (y i - x i) = r} := by
  have hc_nonneg := cost_nonneg_of_metric hc_zero hc_symm hc_tri
  obtain ⟨φ, hφ, heq⟩ := exists_optimal_oneLipschitz_sub hc_zero hc_symm hc_tri hx hy hsum
  refine le_antisymm ?_ ?_
  · rw [heq]; refine le_csSup ⟨wassersteinDist c x y, ?_⟩ ⟨φ, hφ, rfl⟩
    rintro _ ⟨ψ, hψ, rfl⟩; exact wassersteinDist_ge_of_oneLipschitz hx hy hsum hψ
  · refine csSup_le ⟨0, fun _ ↦ 0, isOneLipschitz_zero hc_nonneg, by simp⟩ ?_
    rintro _ ⟨ψ, hψ, rfl⟩; exact wassersteinDist_ge_of_oneLipschitz hx hy hsum hψ

/-- **Lemma 5 (Kantorovich--Rubinstein duality, Eq. `\label{eq:lem.dual}`)**:
for a symmetric cost satisfying `c i i = 0` and the triangle inequality and nonnegative vectors
`x, y` with equal total mass, the primal coupling infimum and dual `1`-Lipschitz supremum are
both attained and equal. -/
theorem lemma5_kantorovich_rubinstein {ι : Type*} [Fintype ι] {c : ι → ι → ℝ}
    (hc_zero : ∀ i, c i i = 0) (hc_symm : ∀ i j, c i j = c j i)
    (hc_tri : ∀ i j k, c i k ≤ c i j + c j k) {x y : ι → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) (hsum : ∑ i, x i = ∑ i, y i) :
    (∃ π, IsAdmissibleCoupling x y π ∧ wassersteinDist c x y = transportCost c π) ∧
      (∃ φ, IsOneLipschitz c φ ∧ wassersteinDist c x y = ∑ i, φ i * (x i - y i)) ∧
      wassersteinDist c x y =
        sSup {r : ℝ | ∃ φ, IsOneLipschitz c φ ∧ ∑ i, φ i * (x i - y i) = r} :=
  ⟨exists_optimal_admissibleCoupling hc_zero hc_symm hc_tri hx hy hsum,
    exists_optimal_oneLipschitz hc_zero hc_symm hc_tri hx hy hsum,
    wassersteinDist_eq_sSup_oneLipschitz hc_zero hc_symm hc_tri hx hy hsum⟩

/-- Comparison between `wassersteinDist dist μ.toFun ν.toFun` and the canonical `MetricSpace`
distance on `OptimalTransport.FiniteProbMeasure ι`. -/
theorem wassersteinDist_eq_dist_finiteProbMeasure {ι : Type*} [Fintype ι] [MetricSpace ι]
    (μ ν : OptimalTransport.FiniteProbMeasure ι) :
    wassersteinDist dist μ.toFun ν.toFun = dist μ ν := by
  have hlip_iff : ∀ φ : ι → ℝ, IsOneLipschitz dist φ ↔ LipschitzWith 1 φ := fun φ ↦ by
    rw [isOneLipschitz_iff, lipschitzWith_iff_dist_le_mul]; simp [Real.dist_eq]
  have hint_sub : ∀ φ : ι → ℝ,
      ∑ i : ι, φ i * (μ.toFun i - ν.toFun i) = μ.integral φ - ν.integral φ := fun φ ↦ by
    rw [OptimalTransport.FiniteProbMeasure.integral_def,
      OptimalTransport.FiniteProbMeasure.integral_def,
      Finsupp.sum_fintype μ.toFun (fun i w ↦ w * φ i) (fun _ ↦ by simp),
      Finsupp.sum_fintype ν.toFun (fun i w ↦ w * φ i) (fun _ ↦ by simp),
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hμ_sum : ∑ i : ι, μ.toFun i = 1 := by
    rw [← Finsupp.sum_fintype μ.toFun (fun _ w ↦ w) (fun _ ↦ rfl)]; exact μ.sum_eq_one
  have hν_sum : ∑ i : ι, ν.toFun i = 1 := by
    rw [← Finsupp.sum_fintype ν.toFun (fun _ w ↦ w) (fun _ ↦ rfl)]; exact ν.sum_eq_one
  refine le_antisymm ?_ ?_
  · obtain ⟨φ, hφ, heq⟩ := exists_optimal_oneLipschitz (c := (dist : ι → ι → ℝ))
      dist_self dist_comm dist_triangle μ.nonneg ν.nonneg (hμ_sum.trans hν_sum.symm)
    rw [heq, hint_sub φ]
    exact (le_abs_self _).trans
      (OptimalTransport.FiniteProbMeasure.abs_integral_sub_le_dist μ ν ((hlip_iff φ).1 hφ))
  · obtain ⟨q, -, hq, heq⟩ := OptimalTransport.FiniteProbMeasure.exists_optimal_short_factor μ ν
    have hq_lip : IsOneLipschitz dist q := (hlip_iff q).2 hq
    rcases le_total 0 (μ.integral q - ν.integral q) with hpos | hneg
    · rw [← heq, abs_of_nonneg hpos, ← hint_sub q]
      exact wassersteinDist_ge_of_oneLipschitz_sub μ.nonneg ν.nonneg
        (hμ_sum.trans hν_sum.symm) hq_lip
    · have hneg_eq : ∑ i : ι, (-q) i * (μ.toFun i - ν.toFun i) =
          -(μ.integral q - ν.integral q) := by
        calc ∑ i : ι, (-q) i * (μ.toFun i - ν.toFun i)
              = -(∑ i : ι, q i * (μ.toFun i - ν.toFun i)) := by
                rw [← Finset.sum_neg_distrib]
                exact Finset.sum_congr rfl fun i _ ↦ by simp only [Pi.neg_apply]; ring
          _ = -(μ.integral q - ν.integral q) := by rw [hint_sub q]
      rw [← heq, abs_of_nonpos hneg, ← hneg_eq]
      exact wassersteinDist_ge_of_oneLipschitz_sub μ.nonneg ν.nonneg
        (hμ_sum.trans hν_sum.symm) (hq_lip.neg dist_comm)

end Wasserstein

/-! ### 2. Unified Speed Limit (Methods §A.1, Eq. `\label{eq:prim.sl}`) -/

section UnifiedSpeedLimit

private lemma sum_antisymm_eq_zero {ι : Type*} [Fintype ι] (B : ι → Finset ι)
    (hB_symm : ∀ i j, j ∈ B i ↔ i ∈ B j) {g : ι → ι → ℝ} (hg : ∀ i j, g i j = -g j i) :
    ∑ i : ι, ∑ j ∈ B i, g i j = 0 := by
  classical
  have h1 : ∑ i : ι, ∑ j ∈ B i, g i j = ∑ i : ι, ∑ j : ι, if j ∈ B i then g i j else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [← Finset.sum_filter]; simp
  have h2 : (∑ i : ι, ∑ j : ι, if j ∈ B i then g i j else 0) =
      -(∑ i : ι, ∑ j : ι, if j ∈ B i then g i j else 0) := by
    calc ∑ i : ι, ∑ j : ι, (if j ∈ B i then g i j else 0)
          = ∑ j : ι, ∑ i : ι, (if j ∈ B i then g i j else 0) := Finset.sum_comm
      _ = ∑ j : ι, ∑ i : ι, -(if i ∈ B j then g j i else 0) := by
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
          by_cases h : i ∈ B j
          · simp [h, (hB_symm i j).2 h, hg i j]
          · have h' : j ∉ B i := fun hm ↦ h ((hB_symm i j).1 hm); simp [h, h']
      _ = -(∑ j : ι, ∑ i : ι, if i ∈ B j then g j i else 0) := by simp_rw [Finset.sum_neg_distrib]
  linarith

private lemma sum_mul_antisymm_eq {ι : Type*} [Fintype ι] (B : ι → Finset ι)
    (hB_symm : ∀ i j, j ∈ B i ↔ i ∈ B j) (φ : ι → ℝ) {g : ι → ι → ℝ}
    (hg : ∀ i j, g i j = -g j i) :
    ∑ i : ι, φ i * ∑ j ∈ B i, g i j =
      (1 / 2 : ℝ) * ∑ i : ι, ∑ j ∈ B i, (φ i - φ j) * g i j := by
  classical
  have hL : ∑ i : ι, φ i * ∑ j ∈ B i, g i j =
      ∑ i : ι, ∑ j : ι, if j ∈ B i then φ i * g i j else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.mul_sum, ← Finset.sum_filter]; simp
  have hswap : (∑ i : ι, ∑ j : ι, if j ∈ B i then φ i * g i j else 0) =
      ∑ i : ι, ∑ j : ι, if j ∈ B i then (-φ j) * g i j else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h : i ∈ B j
    · simp [h, (hB_symm i j).2 h, hg i j]
    · have h' : j ∉ B i := fun hm ↦ h ((hB_symm i j).1 hm); simp [h, h']
  have hR : ∑ i : ι, ∑ j ∈ B i, (φ i - φ j) * g i j =
      ∑ i : ι, ∑ j : ι, if j ∈ B i then (φ i - φ j) * g i j else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [← Finset.sum_filter]; simp
  have hdouble : (∑ i : ι, ∑ j : ι, if j ∈ B i then φ i * g i j else 0) +
      (∑ i : ι, ∑ j : ι, if j ∈ B i then (-φ j) * g i j else 0) =
      ∑ i : ι, ∑ j : ι, if j ∈ B i then (φ i - φ j) * g i j else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
  rw [hL, hR]; linarith [hswap, hdouble]

/-- **Unified speed limit (integral form, Methods §A.1, Eq. `\label{eq:prim.sl}`)**:
for an antisymmetric flow `f t i j = -f t j i` on an undirected graph `B`, total mass
`∑ i, x t i` is conserved on `[0, τ]` and
`wassersteinDist c (x 0) (x τ) ≤ (1 / 2) * ∫ t in 0..τ, ∑ i, ∑ j ∈ B i, c i j * |f t i j|`. -/
theorem unified_speed_limit_integral {ι : Type*} [Fintype ι] (B : ι → Finset ι)
    (hB_symm : ∀ i j, j ∈ B i ↔ i ∈ B j) (c : ι → ι → ℝ)
    (hc_zero : ∀ i, c i i = 0) (hc_symm : ∀ i j, c i j = c j i)
    (hc_tri : ∀ i j k, c i k ≤ c i j + c j k) (x : ℝ → ι → ℝ) (f : ℝ → ι → ι → ℝ)
    {τ : ℝ} (hτ : 0 ≤ τ) (hx0 : ∀ i, 0 ≤ x 0 i) (hxτ : ∀ i, 0 ≤ x τ i)
    (hf_anti : ∀ t ∈ Set.Icc 0 τ, ∀ i j, f t i j = -f t j i)
    (hx_deriv : ∀ t ∈ Set.Icc 0 τ, ∀ i, HasDerivAt (fun s ↦ x s i) (∑ j ∈ B i, f t i j) t)
    (hf_cont : ∀ i j, ContinuousOn (fun t ↦ f t i j) (Set.Icc 0 τ)) :
    (∀ t ∈ Set.Icc 0 τ, ∑ i, x t i = ∑ i, x 0 i) ∧
      wassersteinDist c (x 0) (x τ) ≤
        (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..τ, ∑ i : ι, ∑ j ∈ B i, c i j * |f t i j| := by
  have hmass : ∀ t ∈ Set.Icc 0 τ, ∑ i, x t i = ∑ i, x 0 i := by
    intro t ht
    have hderiv : ∀ s ∈ Set.uIcc 0 t,
        HasDerivAt (fun r ↦ ∑ i : ι, x r i) (0 : ℝ) s := fun s hs ↦ by
      rw [Set.uIcc_of_le ht.1] at hs
      have hsτ : s ∈ Set.Icc 0 τ := ⟨hs.1, hs.2.trans ht.2⟩
      have hd := HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hx_deriv s hsτ i
      rwa [sum_antisymm_eq_zero B hB_symm (hf_anti s hsτ)] at hd
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv intervalIntegrable_const
    rw [intervalIntegral.integral_zero] at hftc; linarith
  refine ⟨hmass, ?_⟩
  have hsum_eq : ∑ i, x 0 i = ∑ i, x τ i := (hmass τ ⟨hτ, le_rfl⟩).symm
  obtain ⟨φ, hφ, hW⟩ :=
    exists_optimal_oneLipschitz_sub hc_zero hc_symm hc_tri hx0 hxτ hsum_eq
  have hcont_sum : ∀ i, ContinuousOn (fun t ↦ ∑ j ∈ B i, f t i j) (Set.Icc 0 τ) := fun i ↦
    continuousOn_finsetSum (B i) fun j _ ↦ hf_cont i j
  have hint_sum : ∀ i, IntervalIntegrable (fun t ↦ ∑ j ∈ B i, f t i j) volume 0 τ := fun i ↦
    (hcont_sum i).intervalIntegrable_of_Icc hτ
  have hftc : ∀ i, x τ i - x 0 i = ∫ t in (0 : ℝ)..τ, ∑ j ∈ B i, f t i j := fun i ↦
    (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht ↦ hx_deriv t (Set.uIcc_of_le hτ ▸ ht) i) (hint_sum i)).symm
  have hlhs_eq : ∑ i, φ i * (x τ i - x 0 i) =
      ∫ t in (0 : ℝ)..τ, ∑ i : ι, φ i * ∑ j ∈ B i, f t i j := by
    simp_rw [hftc, ← intervalIntegral.integral_const_mul]
    exact (intervalIntegral.integral_finsetSum fun i _ ↦ (hint_sum i).const_mul (φ i)).symm
  have hcont_L : ContinuousOn (fun t ↦ ∑ i : ι, φ i * ∑ j ∈ B i, f t i j) (Set.Icc 0 τ) :=
    continuousOn_finsetSum Finset.univ fun i _ ↦ continuousOn_const.mul (hcont_sum i)
  have hcont_R : ContinuousOn
      (fun t ↦ (1 / 2 : ℝ) * ∑ i : ι, ∑ j ∈ B i, c i j * |f t i j|) (Set.Icc 0 τ) :=
    continuousOn_const.mul <| continuousOn_finsetSum Finset.univ fun i _ ↦
      continuousOn_finsetSum (B i) fun j _ ↦ continuousOn_const.mul (hf_cont i j).abs
  have hpt : ∀ t ∈ Set.Icc 0 τ,
      ∑ i : ι, φ i * ∑ j ∈ B i, f t i j ≤
        (1 / 2 : ℝ) * ∑ i : ι, ∑ j ∈ B i, c i j * |f t i j| := fun t ht ↦ by
    rw [sum_mul_antisymm_eq B hB_symm φ (hf_anti t ht)]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_)
      (by norm_num)
    have h1 : (φ i - φ j) * f t i j ≤ |(φ i - φ j) * f t i j| := le_abs_self _
    rw [abs_mul] at h1; rw [isOneLipschitz_iff] at hφ
    exact h1.trans (mul_le_mul_of_nonneg_right (hφ i j) (abs_nonneg _))
  calc wassersteinDist c (x 0) (x τ) = ∑ i, φ i * (x τ i - x 0 i) := hW
    _ = ∫ t in (0 : ℝ)..τ, ∑ i : ι, φ i * ∑ j ∈ B i, f t i j := hlhs_eq
    _ ≤ ∫ t in (0 : ℝ)..τ, (1 / 2 : ℝ) * ∑ i : ι, ∑ j ∈ B i, c i j * |f t i j| :=
        intervalIntegral.integral_mono_on hτ (hcont_L.intervalIntegrable_of_Icc hτ)
          (hcont_R.intervalIntegrable_of_Icc hτ) hpt
    _ = (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..τ, ∑ i : ι, ∑ j ∈ B i, c i j * |f t i j| :=
        intervalIntegral.integral_const_mul _ _

/-- **Unified speed limit (time-averaged division form, Methods Eq. `\label{eq:prim.sl}`)**:
`W(x_0, x_τ) / ⟨(1 / 2) ∑_{i, j ∈ B_i} c_{ij} |f_{ij}(t)|⟩_τ ≤ τ` when `0 < τ` and the
time-averaged flux is positive. -/
theorem unified_speed_limit {ι : Type*} [Fintype ι] (B : ι → Finset ι)
    (hB_symm : ∀ i j, j ∈ B i ↔ i ∈ B j) (c : ι → ι → ℝ)
    (hc_zero : ∀ i, c i i = 0) (hc_symm : ∀ i j, c i j = c j i)
    (hc_tri : ∀ i j k, c i k ≤ c i j + c j k) (x : ℝ → ι → ℝ) (f : ℝ → ι → ι → ℝ)
    {τ : ℝ} (hτ : 0 < τ) (hx0 : ∀ i, 0 ≤ x 0 i) (hxτ : ∀ i, 0 ≤ x τ i)
    (hf_anti : ∀ t ∈ Set.Icc 0 τ, ∀ i j, f t i j = -f t j i)
    (hx_deriv : ∀ t ∈ Set.Icc 0 τ, ∀ i, HasDerivAt (fun s ↦ x s i) (∑ j ∈ B i, f t i j) t)
    (hf_cont : ∀ i j, ContinuousOn (fun t ↦ f t i j) (Set.Icc 0 τ))
    (hflux : 0 < (1 / 2 : ℝ) * τ⁻¹ * ∫ t in (0 : ℝ)..τ, ∑ i : ι, ∑ j ∈ B i, c i j * |f t i j|) :
    wassersteinDist c (x 0) (x τ) /
      ((1 / 2 : ℝ) * τ⁻¹ * ∫ t in (0 : ℝ)..τ, ∑ i : ι, ∑ j ∈ B i, c i j * |f t i j|) ≤ τ := by
  have hint := (unified_speed_limit_integral B hB_symm c hc_zero hc_symm hc_tri x f
    hτ.le hx0 hxτ hf_anti hx_deriv hf_cont).2
  rw [div_le_iff₀ hflux]
  have hmul : ((1 / 2 : ℝ) * τ⁻¹ *
      ∫ t in (0 : ℝ)..τ, ∑ i : ι, ∑ j ∈ B i, c i j * |f t i j|) * τ =
      (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..τ, ∑ i : ι, ∑ j ∈ B i, c i j * |f t i j| := by
    calc ((1 / 2 : ℝ) * τ⁻¹ * ∫ t in (0 : ℝ)..τ, ∑ i : ι, ∑ j ∈ B i, c i j * |f t i j|) * τ
          = (1 / 2 : ℝ) * (τ⁻¹ * τ) *
            ∫ t in (0 : ℝ)..τ, ∑ i : ι, ∑ j ∈ B i, c i j * |f t i j| := by ring
      _ = (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..τ, ∑ i : ι, ∑ j ∈ B i, c i j * |f t i j| := by
          rw [inv_mul_cancel₀ hτ.ne', mul_one]
  linarith [hint, hmul]

end UnifiedSpeedLimit

/-! ### 3. Snowflake Metric `‖i - j‖^z` and Fock-Graph Shortest-Path Cost -/

section SnowflakeAndFockPath

/-- Subadditivity of `x ↦ x ^ z` for `0 ≤ z ≤ 1` and `0 ≤ a, b`. -/
theorem rpow_add_le_add_rpow {a b z : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    (a + b) ^ z ≤ a ^ z + b ^ z :=
  Real.rpow_add_le_add_rpow ha hb hz0 hz1

/-- Snowflake triangle inequality `‖i - k‖ ^ z ≤ ‖i - j‖ ^ z + ‖j - k‖ ^ z` for `0 ≤ z ≤ 1`. -/
theorem dist_rpow_triangle {D : ℕ} {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1)
    (i j k : EuclideanSpace ℝ (Fin D)) :
    dist i k ^ z ≤ dist i j ^ z + dist j k ^ z :=
  (Real.rpow_le_rpow dist_nonneg (dist_triangle i j k) hz0).trans
    (rpow_add_le_add_rpow dist_nonneg dist_nonneg hz0 hz1)

/-- Inductive judgment witnessing a sequence of single-boson hops from configuration `u` to `v`
with total snowflake cost `r`. -/
inductive FockPathCost {D : ℕ} {Λ : Finset (EuclideanSpace ℝ (Fin D))} [DecidableEq Λ]
    {N : ℕ} (z : ℝ) : FockConfig Λ N → FockConfig Λ N → ℝ → Prop
  | nil (u : FockConfig Λ N) : FockPathCost z u u 0
  | cons {u v w : FockConfig Λ N} {r : ℝ} (i j : Λ) (hij : i ≠ j) (hj : 0 < u.occ j)
      (huv : v = FockConfig.hopConfig u i j hij hj) (hr : FockPathCost z v w r) :
      FockPathCost z u w (dist i.1 j.1 ^ z + r)

/-- Shortest-path transport cost `c_{u,v}` on the `N`-boson Fock graph with step weights
`‖i - j‖ ^ z`. -/
def fockPathDist {D : ℕ} {Λ : Finset (EuclideanSpace ℝ (Fin D))} [DecidableEq Λ]
    {N : ℕ} (z : ℝ) (u v : FockConfig Λ N) : ℝ :=
  sInf {r : ℝ | FockPathCost z u v r}

lemma fockPathDist_def {D : ℕ} {Λ : Finset (EuclideanSpace ℝ (Fin D))} [DecidableEq Λ]
    {N : ℕ} (z : ℝ) (u v : FockConfig Λ N) :
    fockPathDist z u v = sInf {r : ℝ | FockPathCost z u v r} := by rfl

lemma FockPathCost.nonneg {D : ℕ} {Λ : Finset (EuclideanSpace ℝ (Fin D))} [DecidableEq Λ]
    {N : ℕ} {z : ℝ} {u v : FockConfig Λ N} {r : ℝ} (h : FockPathCost z u v r) : 0 ≤ r := by
  induction h with
  | nil => exact le_rfl
  | cons i j _ _ _ _ ih => exact add_nonneg (Real.rpow_nonneg dist_nonneg z) ih

lemma FockPathCost.trans {D : ℕ} {Λ : Finset (EuclideanSpace ℝ (Fin D))} [DecidableEq Λ]
    {N : ℕ} {z : ℝ} {u v w : FockConfig Λ N} {r₁ r₂ : ℝ}
    (h₁ : FockPathCost z u v r₁) (h₂ : FockPathCost z v w r₂) :
    FockPathCost z u w (r₁ + r₂) := by
  induction h₁ with
  | nil => simpa using h₂
  | cons i j hij hj huv _ ih => rw [add_assoc]; exact FockPathCost.cons i j hij hj huv (ih h₂)

lemma FockPathCost.symm {D : ℕ} {Λ : Finset (EuclideanSpace ℝ (Fin D))} [DecidableEq Λ]
    {N : ℕ} {z : ℝ} {u v : FockConfig Λ N} {r : ℝ} (h : FockPathCost z u v r) :
    FockPathCost z v u r := by
  induction h with
  | nil u => exact FockPathCost.nil u
  | @cons u v w r' i j hij hj huv hr' ih =>
      have hback : u = FockConfig.hopConfig v j i hij.symm (by subst huv; simp) := by
        subst huv; exact (FockConfig.hopConfig_hopConfig u i j hij hj).symm
      have hstep : FockPathCost z v u (dist i.1 j.1 ^ z + 0) := by
        rw [dist_comm]
        exact FockPathCost.cons j i hij.symm (by subst huv; simp) hback (FockPathCost.nil u)
      simpa [add_comm] using ih.trans hstep

private lemma nat_sum_sub_eq_zero_imp_eq {α : Type*} [Fintype α] {a b : α → ℕ}
    (hsum : ∑ k, a k = ∑ k, b k) (hdiff : ∑ k, (a k - b k) = 0) : a = b := by
  have hle : ∀ k, a k ≤ b k := fun k ↦ by
    have hk : a k - b k = 0 := Finset.sum_eq_zero_iff.1 hdiff k (Finset.mem_univ k)
    omega
  funext k; by_contra hne
  have hlt : a k < b k := lt_of_le_of_ne (hle k) hne
  have hstrict : ∑ m, a m < ∑ m, b m :=
    Finset.sum_lt_sum (fun m _ ↦ hle m) ⟨k, Finset.mem_univ k, hlt⟩
  omega

/-- Every pair of configurations in the same `N`-boson Fock sector is connected by a finite
sequence of single-boson hops. -/
theorem exists_fockPathCost {D : ℕ} {Λ : Finset (EuclideanSpace ℝ (Fin D))} [DecidableEq Λ]
    {N : ℕ} (z : ℝ) (u v : FockConfig Λ N) :
    ∃ r, FockPathCost z u v r := by
  suffices h : ∀ m : ℕ, ∀ u : FockConfig Λ N,
      ∑ k : Λ, (u.occ k - v.occ k) = m → ∃ r, FockPathCost z u v r from
    h (∑ k : Λ, (u.occ k - v.occ k)) u rfl
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
      intro u hm
      by_cases hm0 : m = 0
      · subst hm0
        have heq : u = v := FockConfig.ext
          (nat_sum_sub_eq_zero_imp_eq (u.sum_eq.trans v.sum_eq.symm) hm)
        subst heq; exact ⟨0, FockPathCost.nil u⟩
      · have hmpos : 0 < ∑ k : Λ, (u.occ k - v.occ k) := hm ▸ Nat.pos_of_ne_zero hm0
        obtain ⟨j, -, hjdiff⟩ := Finset.exists_ne_zero_of_sum_ne_zero hmpos.ne'
        have hjlt : v.occ j < u.occ j := by omega
        have hjpos : 0 < u.occ j := Nat.lt_of_le_of_lt (Nat.zero_le _) hjlt
        have hex_i : ∃ i : Λ, u.occ i < v.occ i := by
          by_contra hno; push Not at hno
          have hsum_lt : ∑ k : Λ, v.occ k < ∑ k : Λ, u.occ k :=
            Finset.sum_lt_sum (fun k _ ↦ hno k) ⟨j, Finset.mem_univ j, hjlt⟩
          have hu := u.sum_eq; have hv := v.sum_eq; omega
        obtain ⟨i, hilt⟩ := hex_i
        have hij : i ≠ j := by intro h; subst h; omega
        let u' : FockConfig Λ N := FockConfig.hopConfig u i j hij hjpos
        have hm' : ∑ k : Λ, (u'.occ k - v.occ k) < m := by
          have hdrop : ∑ k : Λ, (u'.occ k - v.occ k) + 1 = ∑ k : Λ, (u.occ k - v.occ k) := by
            have hpoint : ∀ k : Λ,
                u'.occ k - v.occ k + (if k = j then 1 else 0) = u.occ k - v.occ k := fun k ↦ by
              by_cases hki : k = i
              · subst hki; simp only [u', FockConfig.hopConfig_occ, ↓reduceIte, hij]; omega
              · by_cases hkj : k = j
                · subst hkj; simp only [u', FockConfig.hopConfig_occ, hki, ↓reduceIte]; omega
                · simp only [u', FockConfig.hopConfig_occ, hki, hkj, ↓reduceIte, add_zero]
            have hsum_pt := Finset.sum_congr rfl fun k (_ : k ∈ Finset.univ) ↦ hpoint k
            rw [Finset.sum_add_distrib] at hsum_pt; simpa using hsum_pt
          omega
        obtain ⟨r, hr⟩ := ih _ hm' u' rfl
        exact ⟨dist i.1 j.1 ^ z + r, FockPathCost.cons i j hij hjpos rfl hr⟩

lemma fockPathDist_nonneg {D : ℕ} {Λ : Finset (EuclideanSpace ℝ (Fin D))} [DecidableEq Λ]
    {N : ℕ} (z : ℝ) (u v : FockConfig Λ N) : 0 ≤ fockPathDist z u v := by
  rw [fockPathDist_def]; exact Real.sInf_nonneg fun _ h ↦ h.nonneg

lemma fockPathDist_le {D : ℕ} {Λ : Finset (EuclideanSpace ℝ (Fin D))} [DecidableEq Λ]
    {N : ℕ} {z : ℝ} {u v : FockConfig Λ N} {r : ℝ} (h : FockPathCost z u v r) :
    fockPathDist z u v ≤ r := by
  rw [fockPathDist_def]; exact csInf_le ⟨0, fun _ hr ↦ hr.nonneg⟩ h

@[simp]
lemma fockPathDist_self {D : ℕ} {Λ : Finset (EuclideanSpace ℝ (Fin D))} [DecidableEq Λ]
    {N : ℕ} (z : ℝ) (u : FockConfig Λ N) : fockPathDist z u u = 0 :=
  le_antisymm (fockPathDist_le (FockPathCost.nil u)) (fockPathDist_nonneg z u u)

lemma fockPathDist_symm {D : ℕ} {Λ : Finset (EuclideanSpace ℝ (Fin D))} [DecidableEq Λ]
    {N : ℕ} (z : ℝ) (u v : FockConfig Λ N) :
    fockPathDist z u v = fockPathDist z v u := by
  rw [fockPathDist_def, fockPathDist_def]; congr 1; ext r
  exact ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩

theorem fockPathDist_triangle {D : ℕ} {Λ : Finset (EuclideanSpace ℝ (Fin D))} [DecidableEq Λ]
    {N : ℕ} (z : ℝ) (u v w : FockConfig Λ N) :
    fockPathDist z u w ≤ fockPathDist z u v + fockPathDist z v w := by
  obtain ⟨r₁₀, hr₁₀⟩ := exists_fockPathCost z u v
  obtain ⟨r₂₀, hr₂₀⟩ := exists_fockPathCost z v w
  have h1 : ∀ r₂, FockPathCost z v w r₂ → fockPathDist z u w - r₂ ≤ fockPathDist z u v :=
    fun r₂ hr₂ ↦ by
      rw [fockPathDist_def (u := u) (v := v)]
      refine le_csInf ⟨r₁₀, hr₁₀⟩ fun r₁ hr₁ ↦ ?_
      change FockPathCost z u v r₁ at hr₁
      linarith [fockPathDist_le (hr₁.trans hr₂)]
  rw [fockPathDist_def (u := v) (v := w)]
  have h2 : fockPathDist z u w - fockPathDist z u v ≤ sInf {r : ℝ | FockPathCost z v w r} :=
    le_csInf ⟨r₂₀, hr₂₀⟩ fun r₂ hr₂ ↦ by
      change FockPathCost z v w r₂ at hr₂; linarith [h1 r₂ hr₂]
  linarith

lemma fockPathDist_hop_le {D : ℕ} {Λ : Finset (EuclideanSpace ℝ (Fin D))} [DecidableEq Λ]
    {N : ℕ} (z : ℝ) (u : FockConfig Λ N) (i j : Λ) (hij : i ≠ j) (hj : 0 < u.occ j) :
    fockPathDist z u (FockConfig.hopConfig u i j hij hj) ≤ dist i.1 j.1 ^ z := by
  have h := fockPathDist_le (z := z)
    (FockPathCost.cons (z := z) i j hij hj rfl
      (FockPathCost.nil (z := z) (FockConfig.hopConfig u i j hij hj)))
  simpa using h

lemma fockPathDist_hop_le' {D : ℕ} {Λ : Finset (EuclideanSpace ℝ (Fin D))} [DecidableEq Λ]
    {N : ℕ} (z : ℝ) (u : FockConfig Λ N) (i j : Λ) (hij : i ≠ j) (hj : 0 < u.occ j) :
    fockPathDist z (FockConfig.hopConfig u i j hij hj) u ≤ dist i.1 j.1 ^ z := by
  rw [fockPathDist_symm]; exact fockPathDist_hop_le z u i j hij hj

/-- Transfer lower bound on the Fock-graph shortest-path cost (Methods L990–996):
if `u` has at most `N₀` bosons outside `X` and `v` has at least `N₀ + ΔN₀` bosons in `Y`
(with `X ∩ Y = ∅`), then `fockPathDist z u v ≥ ΔN₀ * d_{XY} ^ z`. -/
theorem fockPathDist_transfer_lower_bound {D : ℕ} {Λ : Finset (EuclideanSpace ℝ (Fin D))}
    [DecidableEq Λ] {N : ℕ} {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1)
    {X Y : Finset Λ} (hX : X.Nonempty) (hY : Y.Nonempty) (hdisj : Disjoint X Y)
    {N₀ ΔN₀ : ℕ} {u v : FockConfig Λ N}
    (hu : u.regionOcc (Finset.univ \ X) ≤ N₀) (hv : N₀ + ΔN₀ ≤ v.regionOcc Y) :
    (ΔN₀ : ℝ) * regionDist X Y hX hY ^ z ≤ fockPathDist z u v := by
  have hregion_nonneg : 0 ≤ regionDist X Y hX hY := by
    rw [regionDist_def]; exact Finset.le_inf' (hX.product hY) _ fun _ _ ↦ dist_nonneg
  let dXY : ℝ := regionDist X Y hX hY ^ z
  let ψ : Λ → ℝ := fun k ↦
    if k ∈ X then 0 else min dXY ((X.image fun x ↦ dist k.1 x.1 ^ z).min' (hX.image _))
  have hdXY_nonneg : 0 ≤ dXY := Real.rpow_nonneg hregion_nonneg z
  have hψ_nonneg : ∀ k, 0 ≤ ψ k := fun k ↦ by
    dsimp only [ψ]; split_ifs
    · exact le_rfl
    · refine le_min hdXY_nonneg ?_; rw [Finset.le_min'_iff]; intro y hy
      rcases Finset.mem_image.1 hy with ⟨x, _, rfl⟩; exact Real.rpow_nonneg dist_nonneg z
  have hψ_le_dXY : ∀ k, ψ k ≤ dXY := fun k ↦ by
    dsimp only [ψ]; split_ifs; exacts [hdXY_nonneg, min_le_left _ _]
  have hψ_X : ∀ k ∈ X, ψ k = 0 := fun k hk ↦ by simp [ψ, hk]
  have hψ_Y : ∀ k ∈ Y, ψ k = dXY := fun k hk ↦ by
    have hkX : k ∉ X := Finset.disjoint_right.1 hdisj hk
    simp only [ψ, hkX, ↓reduceIte, min_eq_left_iff, Finset.le_min'_iff]; intro y hy
    rcases Finset.mem_image.1 hy with ⟨x, hx, rfl⟩
    refine Real.rpow_le_rpow hregion_nonneg ?_ hz0
    simpa [dist_comm] using regionDist_le hX hY hx hk
  have hψ_lip : ∀ i j : Λ, ψ i - ψ j ≤ dist i.1 j.1 ^ z := fun i j ↦ by
    by_cases hi : i ∈ X
    · rw [hψ_X i hi, zero_sub]
      linarith [hψ_nonneg j, Real.rpow_nonneg (dist_nonneg (x := i.1) (y := j.1)) z]
    · by_cases hj : j ∈ X
      · rw [hψ_X j hj, sub_zero]; dsimp only [ψ]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi]
        exact (min_le_right _ _).trans (Finset.min'_le _ _ (Finset.mem_image_of_mem _ hj))
      · dsimp only [ψ]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi, ite_eq_right_iff.mpr fun h ↦ absurd h hj]
        suffices h : min dXY ((X.image fun a ↦ dist i.1 a.1 ^ z).min' (hX.image _)) -
            dist i.1 j.1 ^ z ≤
            min dXY ((X.image fun a ↦ dist j.1 a.1 ^ z).min' (hX.image _)) by linarith
        refine le_min ?_ ?_
        · have h1 : min dXY ((X.image fun a ↦ dist i.1 a.1 ^ z).min' (hX.image _)) ≤ dXY :=
            min_le_left _ _
          have h2 : 0 ≤ dist i.1 j.1 ^ z := Real.rpow_nonneg dist_nonneg z
          linarith
        · rw [Finset.le_min'_iff]; intro y hy
          rcases Finset.mem_image.1 hy with ⟨x, hx, rfl⟩
          have h1 : min dXY ((X.image fun a ↦ dist i.1 a.1 ^ z).min' (hX.image _)) ≤
              dist i.1 x.1 ^ z :=
            (min_le_right _ _).trans (Finset.min'_le _ _ (Finset.mem_image_of_mem _ hx))
          linarith [h1.trans (dist_rpow_triangle hz0 hz1 i.1 j.1 x.1)]
  let Φ : FockConfig Λ N → ℝ := fun w ↦ ∑ k : Λ, (w.occ k : ℝ) * ψ k
  have hΦ_step : ∀ (w : FockConfig Λ N) (i j : Λ) (hij : i ≠ j) (hj : 0 < w.occ j),
      Φ (FockConfig.hopConfig w i j hij hj) - Φ w ≤ dist i.1 j.1 ^ z := fun w i j hij hj ↦ by
    have hdiff : Φ (FockConfig.hopConfig w i j hij hj) - Φ w = ψ i - ψ j := by
      dsimp only [Φ]; rw [← Finset.sum_sub_distrib]
      have hterm : ∀ k : Λ,
          ((FockConfig.hopConfig w i j hij hj).occ k : ℝ) * ψ k - (w.occ k : ℝ) * ψ k =
            (if k = i then ψ i else 0) - (if k = j then ψ j else 0) := fun k ↦ by
        by_cases hki : k = i
        · subst hki; simp [hij]; ring
        · by_cases hkj : k = j
          · subst hkj; simp [hki, Nat.cast_sub (Nat.succ_le_of_lt hj)]; ring
          · simp [hki, hkj]
      simp_rw [hterm, Finset.sum_sub_distrib]; simp
    rw [hdiff]; exact hψ_lip i j
  have hΦ_path : ∀ {w₁ w₂ : FockConfig Λ N} {r : ℝ},
      FockPathCost z w₁ w₂ r → Φ w₂ - Φ w₁ ≤ r := by
    intro w₁ w₂ r h
    induction h with
    | nil => simp
    | @cons a b c r' i j hij hj hab _ ih => subst hab; linarith [hΦ_step a i j hij hj, ih]
  have hΦu : Φ u ≤ (N₀ : ℝ) * dXY := by
    calc Φ u = ∑ k ∈ X, (u.occ k : ℝ) * ψ k + ∑ k ∈ Finset.univ \ X, (u.occ k : ℝ) * ψ k := by
          dsimp only [Φ]; rw [add_comm, Finset.sum_sdiff (Finset.subset_univ X)]
      _ = ∑ k ∈ Finset.univ \ X, (u.occ k : ℝ) * ψ k := by
          rw [Finset.sum_eq_zero (fun k hk ↦ by rw [hψ_X k hk, mul_zero]), zero_add]
      _ ≤ ∑ k ∈ Finset.univ \ X, (u.occ k : ℝ) * dXY :=
          Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hψ_le_dXY k) (Nat.cast_nonneg _)
      _ = (u.regionOcc (Finset.univ \ X) : ℝ) * dXY := by
          rw [← Finset.sum_mul, FockConfig.regionOcc_def, Nat.cast_sum]
      _ ≤ (N₀ : ℝ) * dXY := mul_le_mul_of_nonneg_right (Nat.cast_le.2 hu) hdXY_nonneg
  have hΦv : ((N₀ : ℝ) + (ΔN₀ : ℝ)) * dXY ≤ Φ v := by
    calc ((N₀ : ℝ) + (ΔN₀ : ℝ)) * dXY = ((N₀ + ΔN₀ : ℕ) : ℝ) * dXY := by push_cast; rfl
      _ ≤ (v.regionOcc Y : ℝ) * dXY := mul_le_mul_of_nonneg_right (Nat.cast_le.2 hv) hdXY_nonneg
      _ = ∑ k ∈ Y, (v.occ k : ℝ) * ψ k := by
          rw [FockConfig.regionOcc_def, Nat.cast_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun k hk ↦ by rw [hψ_Y k hk]
      _ ≤ Φ v := by
          dsimp only [Φ]
          exact Finset.sum_le_univ_sum_of_nonneg fun k ↦
            mul_nonneg (Nat.cast_nonneg _) (hψ_nonneg k)
  obtain ⟨r₀, hr₀⟩ := exists_fockPathCost z u v
  rw [fockPathDist_def]; refine le_csInf ⟨r₀, hr₀⟩ fun r hr ↦ ?_; linarith [hΦ_path hr, hΦu, hΦv]

end SnowflakeAndFockPath

end Papers.arxiv_2307_01059
