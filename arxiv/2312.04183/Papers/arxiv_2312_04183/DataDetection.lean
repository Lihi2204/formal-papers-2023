module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amin Radbord, Italo Atzeni, Antti Tölli,
   "Enhanced Uplink Data Detection for Massive MIMO with 1-Bit ADCs: Analysis and Joint
   Detection", arXiv:2312.04183 (v3), https://arxiv.org/abs/2312.04183. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2312_04183.ConstellationAndReceivers
public import TauCeti.Analysis.Complex.Euclidean.Space
public import TauCeti.LinearAlgebra.Matrix.Realify

import TauCeti.Analysis.Complex.Euclidean.Matrix

/-!
# Data Detection Strategies and Robust Maximum Likelihood Formulation

This module formalizes Section V (E-SUD, H-SUD, genie-aided SUD, JD, $N$-JD, and Table I
complexity counts) and Appendix D (realified RML formulation) of Amin Radbord, Italo Atzeni, and
Antti Tölli, *"Enhanced Uplink Data Detection for Massive MIMO with 1-Bit ADCs: Analysis and Joint
Detection"* (`arXiv:2312.04183v3`).

## Main declarations & source correspondence

* Section V-A, Eq. `\eqref{eq:E_kl}` (`\label{sec:DD_A}`): `constellationGrid`,
  `card_constellationGrid`, `esudExpectedSet`, `esudDist`, `IsEsudMinimizer`,
  `exists_isEsudMinimizer`, `interferingSliceGrid`, `card_interferingSliceGrid`,
  `hsudAvgExpectedSymbol`, `hsudDist`, `IsHsudMinimizer`, `exists_isHsudMinimizer`, `genieDist`,
  `IsGenieMinimizer`, `exists_isGenieMinimizer`, `esudDist_le_genieDist_of_isEsudMinimizer`, and
  16-QAM specializations (`card_constellationGrid_qam16`, `card_interferingSliceGrid_qam16`,
  `exists_isEsudMinimizer_qam16`, `exists_isHsudMinimizer_qam16`, `exists_isGenieMinimizer_qam16`).
* Section V-B & V-C, Table I (`\label{sec:DD_B}`, `\label{sec:DD_C}`, `\label{Table:I}`):
  `jdDistSq`, `jdDist`, `IsJdMinimizer`, `exists_isJdMinimizer`, `exists_isJdMinimizer_qam16`,
  `sum_esudDist_sq_le_jdDistSq`, `njdCandidateGrid`, `card_njdCandidateGrid_of_card_eq`,
  `IsNjdMinimizer`, `exists_isNjdMinimizer`, `isNjdMinimizer_const_iff_isJdMinimizer`,
  `njdCandidateGrid_singleton`, `isNjdMinimizer_singleton_iff`, `jdDist_le_of_isNjdMinimizer_mono`,
  `IsNjdClosestSet`, `exists_isNjdClosestSet`, `isHsudMinimizer_of_mem_isNjdClosestSet_one`,
  `isNjdMinimizer_of_isNjdClosestSet_one`, `isNjdClosestSet_card_ge_eq_self`,
  `card_le_card_constellationGrid`, `rmlSearchComplexity`, `rmlSearchComplexity_eq_of_le`.
* Appendix D, Eq. `\eqref{eq:RML}` (`\label{sec:App D}`): `realStackVec`, `rmlChannelMat`,
  `rmlChannelMat_transpose_mulVec`, `rmlTheta`, `rmlTheta_pos`, `rmlObjective`,
  `rmlObjective_eq_sum_realStackVec`, `rmlObjective_eq_sum_col_dotProduct`, `rmlObjective_pos`,
  `IsRmlMinimizer`, `exists_isRmlMinimizer`, `exists_isRmlMinimizer_qam16`.
* Non-vacuity witness: `exists_joint_detectors_qam16_two_by_two` ($K = 2, M = 2$, 16-QAM, $N = 3$).
-/

public section

noncomputable section

namespace Papers.arxiv_2312_04183

open scoped Matrix
open Matrix Complex Real TauCeti

/-! ### Section V-A: Single-UE Data Detection Strategies (E-SUD, H-SUD, Genie-Aided) -/

/-- Full multi-UE transmit constellation grid $\mathcal{S}^K$ of symbol vectors
$\mathbf{x} : K_{\mathrm{idx}} \to \mathbb{C}$ with $x_k \in \mathcal{S}$. -/
def constellationGrid (K_idx : Type*) [Fintype K_idx] [DecidableEq K_idx]
    (S : Finset ℂ) : Finset (K_idx → ℂ) :=
  Fintype.piFinset (fun _ : K_idx ↦ S)

theorem constellationGrid_def (K_idx : Type*) [Fintype K_idx] [DecidableEq K_idx] (S : Finset ℂ) :
    constellationGrid K_idx S = Fintype.piFinset (fun _ : K_idx ↦ S) := (rfl)

@[simp]
theorem mem_constellationGrid {K_idx : Type*} [Fintype K_idx] [DecidableEq K_idx]
    {S : Finset ℂ} {x : K_idx → ℂ} : x ∈ constellationGrid K_idx S ↔ ∀ k, x k ∈ S := by
  rw [constellationGrid_def, Fintype.mem_piFinset]

/-- The full multi-UE constellation grid $\mathcal{S}^K$ has cardinality $L^K$, where
$L = |\mathcal{S}|$ (Section V, Table I). -/
@[simp]
theorem card_constellationGrid (K_idx : Type*) [Fintype K_idx] [DecidableEq K_idx]
    (S : Finset ℂ) : (constellationGrid K_idx S).card = S.card ^ Fintype.card K_idx := by
  rw [constellationGrid_def, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ]

/-- If $\mathcal{S}$ is nonempty, then $\mathcal{S}^K$ is nonempty. -/
theorem constellationGrid_nonempty {K_idx : Type*} [Fintype K_idx] [DecidableEq K_idx]
    {S : Finset ℂ} (hS : S.Nonempty) : (constellationGrid K_idx S).Nonempty :=
  let ⟨s₀, hs₀⟩ := hS
  ⟨fun _ ↦ s₀, mem_constellationGrid.mpr fun _ ↦ hs₀⟩

/-- For 16-QAM, the multi-UE constellation grid $\mathcal{S}^K$ has cardinality $16^K$ (Table I). -/
theorem card_constellationGrid_qam16 (K_idx : Type*) [Fintype K_idx] [DecidableEq K_idx] :
    (constellationGrid K_idx qam16Constellation).card = 16 ^ Fintype.card K_idx := by
  rw [card_constellationGrid, card_qam16Constellation]

/-- Expected soft-estimated symbol set
$\mathcal{E}_k = \{\mathsf{E}_k(\mathbf{x}) : \mathbf{x} \in \mathcal{S}^K\}$ (Section V-A). -/
def esudExpectedSet {K_idx : Type*} [Fintype K_idx] [DecidableEq K_idx] [DecidableEq ℂ]
    (S : Finset ℂ) (E_k : (K_idx → ℂ) → ℂ) : Finset ℂ :=
  (constellationGrid K_idx S).image E_k

theorem esudExpectedSet_def {K_idx : Type*} [Fintype K_idx] [DecidableEq K_idx] [DecidableEq ℂ]
    (S : Finset ℂ) (E_k : (K_idx → ℂ) → ℂ) :
    esudExpectedSet S E_k = (constellationGrid K_idx S).image E_k := (rfl)

/-- The cardinality of $\mathcal{E}_k$ is at most $L^K$. -/
theorem card_esudExpectedSet_le {K_idx : Type*} [Fintype K_idx] [DecidableEq K_idx] [DecidableEq ℂ]
    (S : Finset ℂ) (E_k : (K_idx → ℂ) → ℂ) :
    (esudExpectedSet S E_k).card ≤ S.card ^ Fintype.card K_idx := by
  rw [esudExpectedSet_def, ← card_constellationGrid K_idx S]
  exact Finset.card_image_le

/-- Exhaustive SUD (E-SUD) distance $|\hat{x}_k - \mathsf{E}_k(\mathbf{x})|$ (Section V-A). -/
def esudDist {K_idx : Type*} (x_hat_k : ℂ) (E_k : (K_idx → ℂ) → ℂ) (x : K_idx → ℂ) : ℝ :=
  ‖x_hat_k - E_k x‖

theorem esudDist_def {K_idx : Type*} (x_hat_k : ℂ) (E_k : (K_idx → ℂ) → ℂ) (x : K_idx → ℂ) :
    esudDist x_hat_k E_k x = ‖x_hat_k - E_k x‖ := (rfl)

/-- Predicate characterizing an E-SUD minimizer
$\mathbf{x}^{\star} \in \arg\min_{\mathbf{x} \in \mathcal{S}^K} |\hat{x}_k -
\mathsf{E}_k(\mathbf{x})|$ (Section V-A). -/
def IsEsudMinimizer {K_idx : Type*} [Fintype K_idx] [DecidableEq K_idx]
    (S : Finset ℂ) (x_hat_k : ℂ) (E_k : (K_idx → ℂ) → ℂ) (x_star : K_idx → ℂ) : Prop :=
  x_star ∈ constellationGrid K_idx S ∧
    ∀ x ∈ constellationGrid K_idx S, esudDist x_hat_k E_k x_star ≤ esudDist x_hat_k E_k x

theorem isEsudMinimizer_def {K_idx : Type*} [Fintype K_idx] [DecidableEq K_idx]
    (S : Finset ℂ) (x_hat_k : ℂ) (E_k : (K_idx → ℂ) → ℂ) (x_star : K_idx → ℂ) :
    IsEsudMinimizer S x_hat_k E_k x_star ↔ x_star ∈ constellationGrid K_idx S ∧
      ∀ x ∈ constellationGrid K_idx S, esudDist x_hat_k E_k x_star ≤ esudDist x_hat_k E_k x :=
  Iff.rfl

/-- Existence of an E-SUD minimizer over any nonempty constellation $\mathcal{S}$. -/
theorem exists_isEsudMinimizer {K_idx : Type*} [Fintype K_idx] [DecidableEq K_idx]
    {S : Finset ℂ} (hS : S.Nonempty) (x_hat_k : ℂ) (E_k : (K_idx → ℂ) → ℂ) :
    ∃ x_star, IsEsudMinimizer S x_hat_k E_k x_star :=
  Finset.exists_min_image (constellationGrid K_idx S) (esudDist x_hat_k E_k)
    (constellationGrid_nonempty hS)

/-- Existence of an E-SUD minimizer over the normalized 16-QAM constellation $\mathcal{S}$. -/
theorem exists_isEsudMinimizer_qam16 {K_idx : Type*} [Fintype K_idx] [DecidableEq K_idx]
    (x_hat_k : ℂ) (E_k : (K_idx → ℂ) → ℂ) :
    ∃ x_star, IsEsudMinimizer qam16Constellation x_hat_k E_k x_star :=
  exists_isEsudMinimizer qam16Constellation_nonempty x_hat_k E_k

/-- Slice $\{\mathbf{x} \in \mathcal{S}^K : x_k = s\}$ with UE $k$'s symbol fixed to $s$ and
interfering UEs ranging over $\mathcal{S}^{K-1}$ (Section V-A). -/
def interferingSliceGrid {K_idx : Type*} [Fintype K_idx] [DecidableEq K_idx]
    (S : Finset ℂ) (k : K_idx) (s : ℂ) : Finset (K_idx → ℂ) :=
  Fintype.piFinset (fun i : K_idx ↦ if i = k then {s} else S)

theorem interferingSliceGrid_def {K_idx : Type*} [Fintype K_idx] [DecidableEq K_idx]
    (S : Finset ℂ) (k : K_idx) (s : ℂ) :
    interferingSliceGrid S k s = Fintype.piFinset (fun i : K_idx ↦ if i = k then {s} else S) :=
  (rfl)

/-- Every vector in `interferingSliceGrid S k s` lies in `constellationGrid K_idx S` when
$s \in \mathcal{S}$. -/
theorem interferingSliceGrid_subset_constellationGrid {K_idx : Type*} [Fintype K_idx]
    [DecidableEq K_idx] {S : Finset ℂ} {k : K_idx} {s : ℂ} (hs : s ∈ S) :
    interferingSliceGrid S k s ⊆ constellationGrid K_idx S := by
  intro x hx
  rw [interferingSliceGrid_def, Fintype.mem_piFinset] at hx
  refine mem_constellationGrid.mpr fun i ↦ ?_
  by_cases hik : i = k
  · subst hik; exact (Finset.mem_singleton.mp (by simpa using hx i)) ▸ hs
  · simpa [hik] using hx i

/-- The interfering-UE slice `interferingSliceGrid S k s` has cardinality $L^{K-1}$ (Section V-A).
-/
@[simp]
theorem card_interferingSliceGrid {K_idx : Type*} [Fintype K_idx] [DecidableEq K_idx]
    (S : Finset ℂ) (k : K_idx) (s : ℂ) :
    (interferingSliceGrid S k s).card = S.card ^ (Fintype.card K_idx - 1) := by
  rw [interferingSliceGrid_def, Fintype.card_piFinset,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
  simp only [↓reduceIte, Finset.card_singleton, one_mul]
  have hcongr :
      ∏ i ∈ Finset.univ.erase k, (if i = k then ({s} : Finset ℂ) else S).card =
        ∏ _i ∈ Finset.univ.erase k, S.card :=
    Finset.prod_congr rfl fun i hi ↦ by simp [Finset.ne_of_mem_erase hi]
  rw [hcongr, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ]

/-- For 16-QAM, each interfering-UE slice has cardinality $16^{K-1}$ (Section V-A). -/
theorem card_interferingSliceGrid_qam16 {K_idx : Type*} [Fintype K_idx] [DecidableEq K_idx]
    (k : K_idx) (s : ℂ) :
    (interferingSliceGrid qam16Constellation k s).card = 16 ^ (Fintype.card K_idx - 1) := by
  rw [card_interferingSliceGrid, card_qam16Constellation]

/-- Heuristic SUD (H-SUD) average expected soft-estimated symbol
$\bar{\mathsf{E}}_{k, l_k} = \frac{1}{L^{K-1}} \sum_{\mathbf{x}_{-k} \in \mathcal{S}^{K-1}}
\mathsf{E}_k(s_{l_k}, \mathbf{x}_{-k})$ (Section V-A, Eq. `\eqref{eq:E_kl}`). -/
def hsudAvgExpectedSymbol {K_idx : Type*} [Fintype K_idx] [DecidableEq K_idx]
    (S : Finset ℂ) (E_k : (K_idx → ℂ) → ℂ) (k : K_idx) (s : ℂ) : ℂ :=
  ((1 / ((S.card : ℝ) ^ (Fintype.card K_idx - 1)) : ℝ) : ℂ) *
    ∑ x ∈ interferingSliceGrid S k s, E_k x

theorem hsudAvgExpectedSymbol_def {K_idx : Type*} [Fintype K_idx] [DecidableEq K_idx]
    (S : Finset ℂ) (E_k : (K_idx → ℂ) → ℂ) (k : K_idx) (s : ℂ) :
    hsudAvgExpectedSymbol S E_k k s =
      ((1 / ((S.card : ℝ) ^ (Fintype.card K_idx - 1)) : ℝ) : ℂ) *
        ∑ x ∈ interferingSliceGrid S k s, E_k x := (rfl)

/-- Heuristic SUD (H-SUD) distance $|\hat{x}_k - \bar{\mathsf{E}}_{k, l_k}|$ (Section V-A). -/
def hsudDist {K_idx : Type*} [Fintype K_idx] [DecidableEq K_idx]
    (S : Finset ℂ) (E_k : (K_idx → ℂ) → ℂ) (k : K_idx) (x_hat_k : ℂ) (s : ℂ) : ℝ :=
  ‖x_hat_k - hsudAvgExpectedSymbol S E_k k s‖

theorem hsudDist_def {K_idx : Type*} [Fintype K_idx] [DecidableEq K_idx]
    (S : Finset ℂ) (E_k : (K_idx → ℂ) → ℂ) (k : K_idx) (x_hat_k : ℂ) (s : ℂ) :
    hsudDist S E_k k x_hat_k s = ‖x_hat_k - hsudAvgExpectedSymbol S E_k k s‖ := (rfl)

/-- Predicate characterizing an H-SUD minimizer
$s^{\star} \in \arg\min_{s \in \mathcal{S}} |\hat{x}_k - \bar{\mathsf{E}}_{k}(s)|$
(Section V-A). -/
def IsHsudMinimizer {K_idx : Type*} [Fintype K_idx] [DecidableEq K_idx]
    (S : Finset ℂ) (E_k : (K_idx → ℂ) → ℂ) (k : K_idx) (x_hat_k : ℂ) (s_star : ℂ) : Prop :=
  s_star ∈ S ∧ ∀ s ∈ S, hsudDist S E_k k x_hat_k s_star ≤ hsudDist S E_k k x_hat_k s

theorem isHsudMinimizer_def {K_idx : Type*} [Fintype K_idx] [DecidableEq K_idx]
    (S : Finset ℂ) (E_k : (K_idx → ℂ) → ℂ) (k : K_idx) (x_hat_k : ℂ) (s_star : ℂ) :
    IsHsudMinimizer S E_k k x_hat_k s_star ↔
      s_star ∈ S ∧ ∀ s ∈ S, hsudDist S E_k k x_hat_k s_star ≤ hsudDist S E_k k x_hat_k s :=
  Iff.rfl

/-- Existence of an H-SUD minimizer over any nonempty constellation $\mathcal{S}$. -/
theorem exists_isHsudMinimizer {K_idx : Type*} [Fintype K_idx] [DecidableEq K_idx]
    {S : Finset ℂ} (hS : S.Nonempty) (E_k : (K_idx → ℂ) → ℂ) (k : K_idx) (x_hat_k : ℂ) :
    ∃ s_star, IsHsudMinimizer S E_k k x_hat_k s_star :=
  Finset.exists_min_image S (hsudDist S E_k k x_hat_k) hS

/-- Existence of an H-SUD minimizer over the normalized 16-QAM constellation $\mathcal{S}$. -/
theorem exists_isHsudMinimizer_qam16 {K_idx : Type*} [Fintype K_idx] [DecidableEq K_idx]
    (E_k : (K_idx → ℂ) → ℂ) (k : K_idx) (x_hat_k : ℂ) :
    ∃ s_star, IsHsudMinimizer qam16Constellation E_k k x_hat_k s_star :=
  exists_isHsudMinimizer qam16Constellation_nonempty E_k k x_hat_k

/-- Genie-aided SUD distance $|\hat{x}_k - \mathsf{E}_k(s, \mathbf{x}_{-k})|$ given interfering
symbols `x_true` (Section V-A). -/
def genieDist {K_idx : Type*} [DecidableEq K_idx]
    (E_k : (K_idx → ℂ) → ℂ) (x_true : K_idx → ℂ) (k : K_idx) (x_hat_k : ℂ) (s : ℂ) : ℝ :=
  ‖x_hat_k - E_k (Function.update x_true k s)‖

theorem genieDist_def {K_idx : Type*} [DecidableEq K_idx]
    (E_k : (K_idx → ℂ) → ℂ) (x_true : K_idx → ℂ) (k : K_idx) (x_hat_k : ℂ) (s : ℂ) :
    genieDist E_k x_true k x_hat_k s = ‖x_hat_k - E_k (Function.update x_true k s)‖ := (rfl)

/-- Predicate characterizing a genie-aided SUD minimizer
$s^{\star} \in \arg\min_{s \in \mathcal{S}} |\hat{x}_k - \mathsf{E}_k(s, \mathbf{x}_{-k})|$
(Section V-A). -/
def IsGenieMinimizer {K_idx : Type*} [DecidableEq K_idx]
    (S : Finset ℂ) (E_k : (K_idx → ℂ) → ℂ) (x_true : K_idx → ℂ) (k : K_idx)
    (x_hat_k : ℂ) (s_star : ℂ) : Prop :=
  s_star ∈ S ∧ ∀ s ∈ S, genieDist E_k x_true k x_hat_k s_star ≤ genieDist E_k x_true k x_hat_k s

theorem isGenieMinimizer_def {K_idx : Type*} [DecidableEq K_idx]
    (S : Finset ℂ) (E_k : (K_idx → ℂ) → ℂ) (x_true : K_idx → ℂ) (k : K_idx)
    (x_hat_k : ℂ) (s_star : ℂ) :
    IsGenieMinimizer S E_k x_true k x_hat_k s_star ↔ s_star ∈ S ∧
      ∀ s ∈ S, genieDist E_k x_true k x_hat_k s_star ≤ genieDist E_k x_true k x_hat_k s := Iff.rfl

/-- Existence of a genie-aided SUD minimizer over any nonempty constellation $\mathcal{S}$. -/
theorem exists_isGenieMinimizer {K_idx : Type*} [DecidableEq K_idx]
    {S : Finset ℂ} (hS : S.Nonempty) (E_k : (K_idx → ℂ) → ℂ) (x_true : K_idx → ℂ)
    (k : K_idx) (x_hat_k : ℂ) : ∃ s_star, IsGenieMinimizer S E_k x_true k x_hat_k s_star :=
  Finset.exists_min_image S (genieDist E_k x_true k x_hat_k) hS

/-- Existence of a genie-aided SUD minimizer over 16-QAM $\mathcal{S}$. -/
theorem exists_isGenieMinimizer_qam16 {K_idx : Type*} [DecidableEq K_idx]
    (E_k : (K_idx → ℂ) → ℂ) (x_true : K_idx → ℂ) (k : K_idx) (x_hat_k : ℂ) :
    ∃ s_star, IsGenieMinimizer qam16Constellation E_k x_true k x_hat_k s_star :=
  exists_isGenieMinimizer qam16Constellation_nonempty E_k x_true k x_hat_k

/-- For $\mathbf{x}_{\mathrm{true}} \in \mathcal{S}^K$, the E-SUD minimum distance is at most any
genie-aided candidate distance. -/
theorem esudDist_le_genieDist_of_isEsudMinimizer {K_idx : Type*} [Fintype K_idx]
    [DecidableEq K_idx] {S : Finset ℂ} {x_hat_k : ℂ} {E_k : (K_idx → ℂ) → ℂ}
    {x_star x_true : K_idx → ℂ} (hmin : IsEsudMinimizer S x_hat_k E_k x_star)
    (htrue : x_true ∈ constellationGrid K_idx S) {s : ℂ} (hs : s ∈ S) (k : K_idx) :
    esudDist x_hat_k E_k x_star ≤ genieDist E_k x_true k x_hat_k s := by
  refine hmin.2 (Function.update x_true k s) (mem_constellationGrid.mpr fun i ↦ ?_)
  by_cases hik : i = k
  · subst hik; simpa using hs
  · simpa [hik] using mem_constellationGrid.mp htrue i

/-! ### Section V-B & V-C: Enhanced Multi-UE Data Detection Strategies (JD, $N$-JD) & Table I -/

/-- Squared Euclidean distance $\|\hat{\mathbf{x}} - \boldsymbol{\mathsf{E}}(\mathbf{x})\|^2 =
\sum_{k=1}^K |\hat{x}_k - \mathsf{E}_k(\mathbf{x})|^2$ (Section V-B). -/
def jdDistSq {K_idx : Type*} [Fintype K_idx]
    (x_hat : K_idx → ℂ) (E : (K_idx → ℂ) → K_idx → ℂ) (x : K_idx → ℂ) : ℝ :=
  ∑ k : K_idx, ‖x_hat k - E x k‖ ^ 2

theorem jdDistSq_def {K_idx : Type*} [Fintype K_idx]
    (x_hat : K_idx → ℂ) (E : (K_idx → ℂ) → K_idx → ℂ) (x : K_idx → ℂ) :
    jdDistSq x_hat E x = ∑ k : K_idx, ‖x_hat k - E x k‖ ^ 2 := (rfl)

/-- `jdDistSq` is always nonnegative. -/
theorem jdDistSq_nonneg {K_idx : Type*} [Fintype K_idx]
    (x_hat : K_idx → ℂ) (E : (K_idx → ℂ) → K_idx → ℂ) (x : K_idx → ℂ) :
    0 ≤ jdDistSq x_hat E x := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Joint Euclidean distance $\|\hat{\mathbf{x}} - \boldsymbol{\mathsf{E}}(\mathbf{x})\|$ used in
JD and $N$-JD (Section V-B). -/
def jdDist {K_idx : Type*} [Fintype K_idx]
    (x_hat : K_idx → ℂ) (E : (K_idx → ℂ) → K_idx → ℂ) (x : K_idx → ℂ) : ℝ :=
  √(jdDistSq x_hat E x)

theorem jdDist_def {K_idx : Type*} [Fintype K_idx]
    (x_hat : K_idx → ℂ) (E : (K_idx → ℂ) → K_idx → ℂ) (x : K_idx → ℂ) :
    jdDist x_hat E x = √(jdDistSq x_hat E x) := (rfl)

/-- `jdDist` is always nonnegative. -/
theorem jdDist_nonneg {K_idx : Type*} [Fintype K_idx]
    (x_hat : K_idx → ℂ) (E : (K_idx → ℂ) → K_idx → ℂ) (x : K_idx → ℂ) :
    0 ≤ jdDist x_hat E x := Real.sqrt_nonneg _

/-- Comparing `jdDist` values is equivalent to comparing `jdDistSq`. -/
theorem jdDist_le_jdDist_iff {K_idx : Type*} [Fintype K_idx]
    (x_hat : K_idx → ℂ) (E : (K_idx → ℂ) → K_idx → ℂ) (x₁ x₂ : K_idx → ℂ) :
    jdDist x_hat E x₁ ≤ jdDist x_hat E x₂ ↔ jdDistSq x_hat E x₁ ≤ jdDistSq x_hat E x₂ :=
  Real.sqrt_le_sqrt_iff (jdDistSq_nonneg x_hat E x₂)

/-- Predicate characterizing a JD minimizer
$\mathbf{x}^{\star} \in \arg\min_{\mathbf{x} \in \mathcal{S}^K} \|\hat{\mathbf{x}} -
\boldsymbol{\mathsf{E}}(\mathbf{x})\|$ (Section V-B). -/
def IsJdMinimizer {K_idx : Type*} [Fintype K_idx] [DecidableEq K_idx]
    (S : Finset ℂ) (x_hat : K_idx → ℂ) (E : (K_idx → ℂ) → K_idx → ℂ)
    (x_star : K_idx → ℂ) : Prop :=
  x_star ∈ constellationGrid K_idx S ∧
    ∀ x ∈ constellationGrid K_idx S, jdDist x_hat E x_star ≤ jdDist x_hat E x

theorem isJdMinimizer_def {K_idx : Type*} [Fintype K_idx] [DecidableEq K_idx]
    (S : Finset ℂ) (x_hat : K_idx → ℂ) (E : (K_idx → ℂ) → K_idx → ℂ) (x_star : K_idx → ℂ) :
    IsJdMinimizer S x_hat E x_star ↔ x_star ∈ constellationGrid K_idx S ∧
      ∀ x ∈ constellationGrid K_idx S, jdDist x_hat E x_star ≤ jdDist x_hat E x := Iff.rfl

/-- Existence of a JD minimizer over any nonempty constellation $\mathcal{S}$. -/
theorem exists_isJdMinimizer {K_idx : Type*} [Fintype K_idx] [DecidableEq K_idx]
    {S : Finset ℂ} (hS : S.Nonempty) (x_hat : K_idx → ℂ) (E : (K_idx → ℂ) → K_idx → ℂ) :
    ∃ x_star, IsJdMinimizer S x_hat E x_star :=
  Finset.exists_min_image (constellationGrid K_idx S) (jdDist x_hat E)
    (constellationGrid_nonempty hS)

/-- Existence of a JD minimizer over the normalized 16-QAM constellation $\mathcal{S}$. -/
theorem exists_isJdMinimizer_qam16 {K_idx : Type*} [Fintype K_idx] [DecidableEq K_idx]
    (x_hat : K_idx → ℂ) (E : (K_idx → ℂ) → K_idx → ℂ) :
    ∃ x_star, IsJdMinimizer qam16Constellation x_hat E x_star :=
  exists_isJdMinimizer qam16Constellation_nonempty x_hat E

/-- The sum of squared per-UE E-SUD minimum distances lower-bounds `jdDistSq` on
$\mathcal{S}^K$. -/
theorem sum_esudDist_sq_le_jdDistSq {K_idx : Type*} [Fintype K_idx] [DecidableEq K_idx]
    {S : Finset ℂ} {x_hat : K_idx → ℂ} {E : (K_idx → ℂ) → K_idx → ℂ}
    {x_esud : K_idx → K_idx → ℂ}
    (hesud : ∀ k, IsEsudMinimizer S (x_hat k) (fun x ↦ E x k) (x_esud k))
    {x : K_idx → ℂ} (hx : x ∈ constellationGrid K_idx S) :
    (∑ k : K_idx, esudDist (x_hat k) (fun y ↦ E y k) (x_esud k) ^ 2) ≤ jdDistSq x_hat E x := by
  rw [jdDistSq_def]
  refine Finset.sum_le_sum fun k _ ↦ sq_le_sq.mpr ?_
  have hnonneg : 0 ≤ esudDist (x_hat k) (fun y ↦ E y k) (x_esud k) := norm_nonneg _
  rw [abs_of_nonneg hnonneg, abs_of_nonneg (norm_nonneg _)]
  exact (hesud k).2 x hx

/-- Cartesian product search grid $\prod_{k=1}^K \mathcal{S}'_k$ for $N$-JD (Section V-B). -/
def njdCandidateGrid {K_idx : Type*} [Fintype K_idx] [DecidableEq K_idx]
    (S' : K_idx → Finset ℂ) : Finset (K_idx → ℂ) :=
  Fintype.piFinset S'

theorem njdCandidateGrid_def {K_idx : Type*} [Fintype K_idx] [DecidableEq K_idx]
    (S' : K_idx → Finset ℂ) : njdCandidateGrid S' = Fintype.piFinset S' := (rfl)

@[simp]
theorem mem_njdCandidateGrid {K_idx : Type*} [Fintype K_idx] [DecidableEq K_idx]
    {S' : K_idx → Finset ℂ} {x : K_idx → ℂ} :
    x ∈ njdCandidateGrid S' ↔ ∀ k, x k ∈ S' k := by
  rw [njdCandidateGrid_def, Fintype.mem_piFinset]

/-- Cardinality of the $N$-JD candidate grid $\prod_{k=1}^K \mathcal{S}'_k$. -/
@[simp]
theorem card_njdCandidateGrid {K_idx : Type*} [Fintype K_idx] [DecidableEq K_idx]
    (S' : K_idx → Finset ℂ) :
    (njdCandidateGrid S').card = ∏ k : K_idx, (S' k).card := by
  rw [njdCandidateGrid_def, Fintype.card_piFinset]

/-- When each UE's candidate set $\mathcal{S}'_k$ has cardinality $N$, the $N$-JD search space has
cardinality $N^K$ (Section V-B & Table I). -/
theorem card_njdCandidateGrid_of_card_eq {K_idx : Type*} [Fintype K_idx] [DecidableEq K_idx]
    {S' : K_idx → Finset ℂ} {N : ℕ} (hN : ∀ k, (S' k).card = N) :
    (njdCandidateGrid S').card = N ^ Fintype.card K_idx := by
  rw [card_njdCandidateGrid, Finset.prod_congr rfl fun k _ ↦ hN k, Finset.prod_const,
    Finset.card_univ]

/-- Whenever $\mathcal{S}'_k \subseteq \mathcal{S}$ for all $k$, `njdCandidateGrid S'` is a
subset of `constellationGrid K_idx S`. -/
theorem njdCandidateGrid_subset_constellationGrid {K_idx : Type*} [Fintype K_idx]
    [DecidableEq K_idx] {S' : K_idx → Finset ℂ} {S : Finset ℂ} (hsub : ∀ k, S' k ⊆ S) :
    njdCandidateGrid S' ⊆ constellationGrid K_idx S := fun _ hx ↦
  mem_constellationGrid.mpr fun k ↦ hsub k (mem_njdCandidateGrid.mp hx k)

/-- Predicate characterizing an $N$-JD minimizer
$\mathbf{x}^{\star} \in \arg\min_{\mathbf{x} \in \prod_{k=1}^K \mathcal{S}'_k}
\|\hat{\mathbf{x}} - \boldsymbol{\mathsf{E}}(\mathbf{x})\|$ (Section V-B). -/
def IsNjdMinimizer {K_idx : Type*} [Fintype K_idx] [DecidableEq K_idx]
    (S' : K_idx → Finset ℂ) (x_hat : K_idx → ℂ) (E : (K_idx → ℂ) → K_idx → ℂ)
    (x_star : K_idx → ℂ) : Prop :=
  x_star ∈ njdCandidateGrid S' ∧
    ∀ x ∈ njdCandidateGrid S', jdDist x_hat E x_star ≤ jdDist x_hat E x

theorem isNjdMinimizer_def {K_idx : Type*} [Fintype K_idx] [DecidableEq K_idx]
    (S' : K_idx → Finset ℂ) (x_hat : K_idx → ℂ) (E : (K_idx → ℂ) → K_idx → ℂ)
    (x_star : K_idx → ℂ) :
    IsNjdMinimizer S' x_hat E x_star ↔ x_star ∈ njdCandidateGrid S' ∧
      ∀ x ∈ njdCandidateGrid S', jdDist x_hat E x_star ≤ jdDist x_hat E x := Iff.rfl

/-- Existence of an $N$-JD minimizer when every candidate set $\mathcal{S}'_k$ is nonempty. -/
theorem exists_isNjdMinimizer {K_idx : Type*} [Fintype K_idx] [DecidableEq K_idx]
    {S' : K_idx → Finset ℂ} (hS' : ∀ k, (S' k).Nonempty)
    (x_hat : K_idx → ℂ) (E : (K_idx → ℂ) → K_idx → ℂ) :
    ∃ x_star, IsNjdMinimizer S' x_hat E x_star :=
  Finset.exists_min_image (njdCandidateGrid S') (jdDist x_hat E)
    ⟨fun k ↦ (hS' k).choose, mem_njdCandidateGrid.mpr fun k ↦ (hS' k).choose_spec⟩

/-- When $\mathcal{S}'_k = \mathcal{S}$ for all $k$ ($N = L$), $N$-JD reduces to JD. -/
@[simp]
theorem isNjdMinimizer_const_iff_isJdMinimizer {K_idx : Type*} [Fintype K_idx] [DecidableEq K_idx]
    (S : Finset ℂ) (x_hat : K_idx → ℂ) (E : (K_idx → ℂ) → K_idx → ℂ) (x_star : K_idx → ℂ) :
    IsNjdMinimizer (fun _ ↦ S) x_hat E x_star ↔ IsJdMinimizer S x_hat E x_star := Iff.rfl

/-- For singleton candidate sets $\mathcal{S}'_k = \{s_k^{\star}\}$ ($N = 1$), the $N$-JD grid is
$\{\mathbf{s}^{\star}\}$ (Section VI). -/
@[simp]
theorem njdCandidateGrid_singleton {K_idx : Type*} [Fintype K_idx] [DecidableEq K_idx]
    (s_star : K_idx → ℂ) : njdCandidateGrid (fun k ↦ ({s_star k} : Finset ℂ)) = {s_star} := by
  ext x; simp [funext_iff]

/-- For $N = 1$ with singleton sets $\mathcal{S}'_k = \{s_k^{\star}\}$, the unique $N$-JD
minimizer is $\mathbf{s}^{\star}$ (Section VI). -/
@[simp]
theorem isNjdMinimizer_singleton_iff {K_idx : Type*} [Fintype K_idx] [DecidableEq K_idx]
    (s_star : K_idx → ℂ) (x_hat : K_idx → ℂ) (E : (K_idx → ℂ) → K_idx → ℂ) (x : K_idx → ℂ) :
    IsNjdMinimizer (fun k ↦ ({s_star k} : Finset ℂ)) x_hat E x ↔ x = s_star := by
  rw [isNjdMinimizer_def, njdCandidateGrid_singleton]
  simp only [Finset.mem_singleton, forall_eq]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by rw [h]⟩⟩

/-- Expanding candidate sets $\mathcal{S}'_{1,k} \subseteq \mathcal{S}'_{2,k}$ can only decrease
the optimal `jdDist`. -/
theorem jdDist_le_of_isNjdMinimizer_mono {K_idx : Type*} [Fintype K_idx] [DecidableEq K_idx]
    {S'₁ S'₂ : K_idx → Finset ℂ} (hsub : ∀ k, S'₁ k ⊆ S'₂ k)
    {x_hat : K_idx → ℂ} {E : (K_idx → ℂ) → K_idx → ℂ}
    {x₁ x₂ : K_idx → ℂ} (h₁ : IsNjdMinimizer S'₁ x_hat E x₁)
    (h₂ : IsNjdMinimizer S'₂ x_hat E x₂) : jdDist x_hat E x₂ ≤ jdDist x_hat E x₁ :=
  h₂.2 x₁ (mem_njdCandidateGrid.mpr fun k ↦ hsub k (mem_njdCandidateGrid.mp h₁.1 k))

/-- Predicate characterizing a reduced $N$-JD candidate set $\mathcal{S}'_k \subseteq \mathcal{S}$
of size $\min(N, |\mathcal{S}|)$ containing the $N$ symbols whose H-SUD averages
$\bar{\mathsf{E}}_{k, l_k}$ are closest to $\hat{x}_k$ (Section V-B). -/
def IsNjdClosestSet {K_idx : Type*} [Fintype K_idx] [DecidableEq K_idx]
    (S : Finset ℂ) (E_k : (K_idx → ℂ) → ℂ) (k : K_idx) (x_hat_k : ℂ) (N : ℕ)
    (S'_k : Finset ℂ) : Prop :=
  S'_k ⊆ S ∧ S'_k.card = min N S.card ∧
    ∀ s ∈ S'_k, ∀ t ∈ S, t ∉ S'_k → hsudDist S E_k k x_hat_k s ≤ hsudDist S E_k k x_hat_k t

theorem isNjdClosestSet_def {K_idx : Type*} [Fintype K_idx] [DecidableEq K_idx]
    (S : Finset ℂ) (E_k : (K_idx → ℂ) → ℂ) (k : K_idx) (x_hat_k : ℂ) (N : ℕ)
    (S'_k : Finset ℂ) :
    IsNjdClosestSet S E_k k x_hat_k N S'_k ↔
      S'_k ⊆ S ∧ S'_k.card = min N S.card ∧
        ∀ s ∈ S'_k, ∀ t ∈ S, t ∉ S'_k →
          hsudDist S E_k k x_hat_k s ≤ hsudDist S E_k k x_hat_k t := Iff.rfl

/-- Equivalent form of `IsNjdClosestSet` stated with `S \ S'_k` when `[DecidableEq ℂ]` is in
scope. -/
theorem isNjdClosestSet_iff_sdiff {K_idx : Type*} [Fintype K_idx] [DecidableEq K_idx]
    [DecidableEq ℂ] (S : Finset ℂ) (E_k : (K_idx → ℂ) → ℂ) (k : K_idx) (x_hat_k : ℂ) (N : ℕ)
    (S'_k : Finset ℂ) :
    IsNjdClosestSet S E_k k x_hat_k N S'_k ↔
      S'_k ⊆ S ∧ S'_k.card = min N S.card ∧
        ∀ s ∈ S'_k, ∀ t ∈ S \ S'_k,
          hsudDist S E_k k x_hat_k s ≤ hsudDist S E_k k x_hat_k t := by
  simp only [isNjdClosestSet_def, Finset.mem_sdiff, and_imp]

/-- Existence of an $N$-closest H-SUD candidate set `S'_k` for every constellation $\mathcal{S}$
and candidate budget $N$ (Section V-B). -/
theorem exists_isNjdClosestSet {K_idx : Type*} [Fintype K_idx] [DecidableEq K_idx]
    (S : Finset ℂ) (E_k : (K_idx → ℂ) → ℂ) (k : K_idx) (x_hat_k : ℂ) (N : ℕ) :
    ∃ S'_k, IsNjdClosestSet S E_k k x_hat_k N S'_k := by
  classical
  induction N with
  | zero =>
    exact ⟨∅, Finset.empty_subset S, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨cur, hsub, hcard, hmin⟩ := ih
    by_cases hne : (S \ cur).Nonempty
    · obtain ⟨s₀, hs₀_mem, hs₀_min⟩ :=
        Finset.exists_min_image (S \ cur) (hsudDist S E_k k x_hat_k) hne
      have hs₀_S : s₀ ∈ S := (Finset.mem_sdiff.mp hs₀_mem).1
      have hs₀_not : s₀ ∉ cur := (Finset.mem_sdiff.mp hs₀_mem).2
      have hlt : cur.card < S.card := by
        have hss : cur ⊂ S := Finset.ssubset_iff_subset_ne.mpr
          ⟨hsub, fun heq ↦ hs₀_not (heq ▸ hs₀_S)⟩
        exact Finset.card_lt_card hss
      refine ⟨insert s₀ cur, Finset.insert_subset hs₀_S hsub, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hs₀_not, hcard]
        omega
      · intro s hs t ht ht_not
        have ht_not_cur : t ∉ cur := fun htc ↦ ht_not (Finset.mem_insert_of_mem htc)
        rcases Finset.mem_insert.mp hs with rfl | hs_cur
        · exact hs₀_min t (Finset.mem_sdiff.mpr ⟨ht, ht_not_cur⟩)
        · exact hmin s hs_cur t ht ht_not_cur
    · have hSsub : S ⊆ cur := Finset.sdiff_eq_empty_iff_subset.mp
        (Finset.not_nonempty_iff_eq_empty.mp hne)
      have hcard_eq : cur.card = S.card := le_antisymm (Finset.card_le_card hsub)
        (Finset.card_le_card hSsub)
      refine ⟨cur, hsub, ?_, hmin⟩
      omega

/-- For a nonempty constellation $\mathcal{S}$ and $N = 1$, every symbol in a closest-1 candidate
set `S'_k` is an H-SUD minimizer (Section VI, line 498). -/
theorem isHsudMinimizer_of_mem_isNjdClosestSet_one {K_idx : Type*} [Fintype K_idx]
    [DecidableEq K_idx] {S : Finset ℂ} (hS : S.Nonempty) (E_k : (K_idx → ℂ) → ℂ) (k : K_idx)
    (x_hat_k : ℂ) {S'_k : Finset ℂ} (hN : IsNjdClosestSet S E_k k x_hat_k 1 S'_k)
    {s : ℂ} (hs : s ∈ S'_k) : IsHsudMinimizer S E_k k x_hat_k s := by
  rcases hN with ⟨hsub, hcard, hmin⟩
  have h1 : S'_k.card = 1 := by
    have hpos : 1 ≤ S.card := hS.card_pos
    omega
  refine ⟨hsub hs, fun t ht ↦ ?_⟩
  by_cases ht' : t ∈ S'_k
  · have hts : t = s := Finset.card_le_one.mp h1.le t ht' s hs
    subst hts
    exact le_rfl
  · exact hmin s hs t ht ht'

/-- When $\mathcal{S}$ is nonempty and each $\mathcal{S}'_k$ is a closest-1 candidate set for
UE $k$, $N$-JD reduces to H-SUD: membership in $\prod_k \mathcal{S}'_k$ characterizes $N$-JD
minimality, and every coordinate of an $N$-JD minimizer is an H-SUD minimizer (Section VI,
line 498). -/
theorem isNjdMinimizer_of_isNjdClosestSet_one {K_idx : Type*} [Fintype K_idx]
    [DecidableEq K_idx] {S : Finset ℂ} (hS : S.Nonempty) {x_hat : K_idx → ℂ}
    {E : (K_idx → ℂ) → K_idx → ℂ} {S' : K_idx → Finset ℂ}
    (hclosest : ∀ k, IsNjdClosestSet S (fun x ↦ E x k) k (x_hat k) 1 (S' k))
    (x_star : K_idx → ℂ) :
    (IsNjdMinimizer S' x_hat E x_star ↔ ∀ k, x_star k ∈ S' k) ∧
      (IsNjdMinimizer S' x_hat E x_star →
        ∀ k, IsHsudMinimizer S (fun x ↦ E x k) k (x_hat k) (x_star k)) := by
  have hcard1 : ∀ k, (S' k).card = 1 := fun k ↦ by
    have hpos : 1 ≤ S.card := hS.card_pos
    have hc := (hclosest k).2.1
    omega
  have hiff : IsNjdMinimizer S' x_hat E x_star ↔ ∀ k, x_star k ∈ S' k := by
    refine ⟨fun h k ↦ mem_njdCandidateGrid.mp h.1 k, fun hmem ↦ ⟨mem_njdCandidateGrid.mpr hmem,
      fun x hx ↦ ?_⟩⟩
    have heq : x = x_star := funext fun k ↦
      Finset.card_le_one.mp (hcard1 k).le (x k) (mem_njdCandidateGrid.mp hx k) (x_star k)
        (hmem k)
    rw [heq]
  refine ⟨hiff, fun hmin k ↦ ?_⟩
  exact isHsudMinimizer_of_mem_isNjdClosestSet_one hS (fun x ↦ E x k) k (x_hat k)
    (hclosest k) (hiff.mp hmin k)

/-- When $|\mathcal{S}| \le N$, any $N$-closest candidate set equals the full constellation
$\mathcal{S}$, recovering JD from $N$-JD (Section V-B). -/
theorem isNjdClosestSet_card_ge_eq_self {K_idx : Type*} [Fintype K_idx] [DecidableEq K_idx]
    {S : Finset ℂ} {E_k : (K_idx → ℂ) → ℂ} {k : K_idx} {x_hat_k : ℂ} {N : ℕ}
    {S'_k : Finset ℂ} (hN : S.card ≤ N) (hclosest : IsNjdClosestSet S E_k k x_hat_k N S'_k) :
    S'_k = S :=
  Finset.eq_of_subset_of_card_le hclosest.1 (by rw [hclosest.2.1, min_eq_right hN])

/-- Table I search-space comparison: for nonempty $K_{\mathrm{idx}}$, $L \le L^K$ (Table I). -/
theorem card_le_card_constellationGrid {K_idx : Type*} [Fintype K_idx] [DecidableEq K_idx]
    [Nonempty K_idx] (S : Finset ℂ) : S.card ≤ (constellationGrid K_idx S).card := by
  rw [card_constellationGrid]
  rcases Nat.eq_zero_or_pos S.card with h0 | hpos
  · simp [h0]
  · exact le_trans (pow_one S.card).symm.le (Nat.pow_le_pow_right hpos Fintype.card_pos)

/-- Computational complexity count $N_{\mathrm{NN}} K \max\{N_{\mathrm{NN}}, M\}$ of RML with
nearest-neighbor (NN) search (Section V-C, Table I). -/
def rmlSearchComplexity (N_NN K M : ℕ) : ℕ :=
  N_NN * K * max N_NN M

theorem rmlSearchComplexity_def (N_NN K M : ℕ) :
    rmlSearchComplexity N_NN K M = N_NN * K * max N_NN M := (rfl)

/-- When $N_{\mathrm{NN}} \le M$, $\max\{N_{\mathrm{NN}}, M\} = M$, so RML-with-NN complexity
equals $N_{\mathrm{NN}} K M$ (Section V-C). -/
theorem rmlSearchComplexity_eq_of_le {N_NN K M : ℕ} (h : N_NN ≤ M) :
    rmlSearchComplexity N_NN K M = N_NN * K * M := by
  rw [rmlSearchComplexity_def, max_eq_right h]

/-- The RML-with-NN search complexity is always at least $N_{\mathrm{NN}} K M$. -/
theorem mul_le_rmlSearchComplexity (N_NN K M : ℕ) :
    N_NN * K * M ≤ rmlSearchComplexity N_NN K M := by
  rw [rmlSearchComplexity_def]
  exact Nat.mul_le_mul_left (N_NN * K) (le_max_right N_NN M)

/-! ### Appendix D: Robust Maximum Likelihood (RML) Formulation -/

/-- Real-imaginary stacked vector
$\tilde{\mathbf{v}} = [\Re[\mathbf{v}], \Im[\mathbf{v}]]^{\mathrm{T}}$ on $\iota \oplus \iota$ via
`TauCeti.complexToRealPi` (Appendix D). -/
def realStackVec {ι : Type*} [Fintype ι] (v : ι → ℂ) : ι ⊕ ι → ℝ :=
  TauCeti.complexToRealPi ι v

theorem realStackVec_def {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    realStackVec v = TauCeti.complexToRealPi ι v := (rfl)

@[simp]
theorem realStackVec_inl {ι : Type*} [Fintype ι] (v : ι → ℂ) (i : ι) :
    realStackVec v (Sum.inl i) = (v i).re := by
  rw [realStackVec_def, TauCeti.complexToRealPi_apply, Sum.elim_inl]

@[simp]
theorem realStackVec_inr {ι : Type*} [Fintype ι] (v : ι → ℂ) (i : ι) :
    realStackVec v (Sum.inr i) = (v i).im := by
  rw [realStackVec_def, TauCeti.complexToRealPi_apply, Sum.elim_inr]

/-- Stacked realified channel matrix
$\tilde{\mathbf{G}} = (\mathrm{realify}(\mathbf{H}))^{\mathrm{T}} \in \mathbb{R}^{2K \times 2M}$
for the RML detector (Appendix D). -/
def rmlChannelMat {M_idx K_idx : Type*}
    (H : Matrix M_idx K_idx ℂ) : Matrix (K_idx ⊕ K_idx) (M_idx ⊕ M_idx) ℝ :=
  (Matrix.realify H)ᵀ

theorem rmlChannelMat_def {M_idx K_idx : Type*} (H : Matrix M_idx K_idx ℂ) :
    rmlChannelMat H = (Matrix.realify H)ᵀ := (rfl)

/-- Realification identity $\tilde{\mathbf{G}}^{\mathrm{T}}\tilde{\mathbf{x}} =
\widetilde{\mathbf{H}\mathbf{x}}$ via `TauCeti.complexToRealPi_mulVec` (Appendix D). -/
theorem rmlChannelMat_transpose_mulVec {M_idx K_idx : Type*} [Fintype M_idx] [Fintype K_idx]
    (H : Matrix M_idx K_idx ℂ) (x : K_idx → ℂ) :
    (rmlChannelMat H)ᵀ *ᵥ realStackVec x = realStackVec (H *ᵥ x) := by
  rw [rmlChannelMat_def, Matrix.transpose_transpose, realStackVec_def, realStackVec_def,
    ← TauCeti.complexToRealPi_mulVec]

/-- Logistic scaling parameter $\theta = 1.702 \times \sqrt{\frac{4\rho}{\rho K + 1}}$
(Appendix D). -/
def rmlTheta (ρ : ℝ) (K : ℕ) : ℝ := (1702 / 1000 : ℝ) * √(4 * ρ / (ρ * (K : ℝ) + 1))

theorem rmlTheta_def (ρ : ℝ) (K : ℕ) :
    rmlTheta ρ K = (1702 / 1000 : ℝ) * √(4 * ρ / (ρ * (K : ℝ) + 1)) := (rfl)

/-- For $\rho > 0$, `rmlTheta ρ K` is strictly positive. -/
theorem rmlTheta_pos {ρ : ℝ} (hρ : 0 < ρ) (K : ℕ) : 0 < rmlTheta ρ K := by
  rw [rmlTheta_def]; positivity

/-- RML objective $\sum_{m=1}^{2M} \log\big(1 + \exp(-\theta\,\tilde{r}_m\,
\tilde{\mathbf{g}}_m^{\mathrm{T}}\tilde{\mathbf{x}})\big)$ (Appendix D, Eq. `\eqref{eq:RML}`). -/
def rmlObjective (ρ : ℝ) (K : ℕ) {M_idx K_idx : Type*} [Fintype M_idx] [Fintype K_idx]
    (H : Matrix M_idx K_idx ℂ) (r : M_idx → ℂ) (x : K_idx → ℂ) : ℝ :=
  ∑ m : M_idx ⊕ M_idx,
    Real.log (1 + Real.exp (-rmlTheta ρ K * realStackVec r m *
      ((rmlChannelMat H)ᵀ *ᵥ realStackVec x) m))

theorem rmlObjective_def (ρ : ℝ) (K : ℕ) {M_idx K_idx : Type*} [Fintype M_idx] [Fintype K_idx]
    (H : Matrix M_idx K_idx ℂ) (r : M_idx → ℂ) (x : K_idx → ℂ) :
    rmlObjective ρ K H r x =
      ∑ m : M_idx ⊕ M_idx,
        Real.log (1 + Real.exp (-rmlTheta ρ K * realStackVec r m *
          ((rmlChannelMat H)ᵀ *ᵥ realStackVec x) m)) := (rfl)

/-- Rewriting `rmlObjective` via `rmlChannelMat_transpose_mulVec` in terms of
`realStackVec (H *ᵥ x)`. -/
theorem rmlObjective_eq_sum_realStackVec (ρ : ℝ) (K : ℕ) {M_idx K_idx : Type*}
    [Fintype M_idx] [Fintype K_idx] (H : Matrix M_idx K_idx ℂ) (r : M_idx → ℂ) (x : K_idx → ℂ) :
    rmlObjective ρ K H r x =
      ∑ m : M_idx ⊕ M_idx, Real.log (1 + Real.exp (-rmlTheta ρ K * realStackVec r m *
        realStackVec (H *ᵥ x) m)) := by
  simp_rw [rmlObjective_def, rmlChannelMat_transpose_mulVec]

/-- Column dot-product form of `rmlObjective` matching Eq. `\eqref{eq:RML}`, where
`fun k ↦ rmlChannelMat H k m` is the $m$-th column $\tilde{\mathbf{g}}_m$ of
$\tilde{\mathbf{G}}$. -/
theorem rmlObjective_eq_sum_col_dotProduct (ρ : ℝ) (K : ℕ) {M_idx K_idx : Type*}
    [Fintype M_idx] [Fintype K_idx] (H : Matrix M_idx K_idx ℂ) (r : M_idx → ℂ) (x : K_idx → ℂ) :
    rmlObjective ρ K H r x =
      ∑ m : M_idx ⊕ M_idx, Real.log (1 + Real.exp (-rmlTheta ρ K * realStackVec r m *
        ((fun k ↦ rmlChannelMat H k m) ⬝ᵥ realStackVec x))) := by
  rw [rmlObjective_def]
  rfl

/-- Every summand of `rmlObjective` is strictly positive when $M_{\mathrm{idx}}$ is nonempty. -/
theorem rmlObjective_pos (ρ : ℝ) (K : ℕ) {M_idx K_idx : Type*}
    [Fintype M_idx] [Nonempty M_idx] [Fintype K_idx]
    (H : Matrix M_idx K_idx ℂ) (r : M_idx → ℂ) (x : K_idx → ℂ) :
    0 < rmlObjective ρ K H r x := by
  rw [rmlObjective_def]
  refine Finset.sum_pos (fun m _ ↦ Real.log_pos ?_) Finset.univ_nonempty
  linarith [Real.exp_pos (-rmlTheta ρ K * realStackVec r m *
    ((rmlChannelMat H)ᵀ *ᵥ realStackVec x) m)]

/-- Predicate characterizing an RML minimizer
$\mathbf{x}^{\star} \in \arg\min_{\mathbf{x} \in \mathcal{S}^K} f_{\mathrm{RML}}(\mathbf{x})$
(Appendix D, Eq. `\eqref{eq:RML}`). -/
def IsRmlMinimizer (ρ : ℝ) (K : ℕ) {M_idx K_idx : Type*}
    [Fintype M_idx] [Fintype K_idx] [DecidableEq K_idx]
    (S : Finset ℂ) (H : Matrix M_idx K_idx ℂ) (r : M_idx → ℂ) (x_star : K_idx → ℂ) : Prop :=
  x_star ∈ constellationGrid K_idx S ∧
    ∀ x ∈ constellationGrid K_idx S, rmlObjective ρ K H r x_star ≤ rmlObjective ρ K H r x

theorem isRmlMinimizer_def (ρ : ℝ) (K : ℕ) {M_idx K_idx : Type*}
    [Fintype M_idx] [Fintype K_idx] [DecidableEq K_idx]
    (S : Finset ℂ) (H : Matrix M_idx K_idx ℂ) (r : M_idx → ℂ) (x_star : K_idx → ℂ) :
    IsRmlMinimizer ρ K S H r x_star ↔ x_star ∈ constellationGrid K_idx S ∧
      ∀ x ∈ constellationGrid K_idx S, rmlObjective ρ K H r x_star ≤ rmlObjective ρ K H r x :=
  Iff.rfl

/-- Existence of an RML minimizer over any nonempty constellation $\mathcal{S}$. -/
theorem exists_isRmlMinimizer (ρ : ℝ) (K : ℕ) {M_idx K_idx : Type*}
    [Fintype M_idx] [Fintype K_idx] [DecidableEq K_idx] {S : Finset ℂ} (hS : S.Nonempty)
    (H : Matrix M_idx K_idx ℂ) (r : M_idx → ℂ) : ∃ x_star, IsRmlMinimizer ρ K S H r x_star :=
  Finset.exists_min_image (constellationGrid K_idx S) (rmlObjective ρ K H r)
    (constellationGrid_nonempty hS)

/-- Existence of an RML minimizer over the normalized 16-QAM constellation $\mathcal{S}$. -/
theorem exists_isRmlMinimizer_qam16 (ρ : ℝ) (K : ℕ) {M_idx K_idx : Type*}
    [Fintype M_idx] [Fintype K_idx] [DecidableEq K_idx]
    (H : Matrix M_idx K_idx ℂ) (r : M_idx → ℂ) :
    ∃ x_star, IsRmlMinimizer ρ K qam16Constellation H r x_star :=
  exists_isRmlMinimizer ρ K qam16Constellation_nonempty H r

/-! ### Intended-Domain Non-Vacuity Witness ($K = 2, M = 2$, 16-QAM, $N = 3$) -/

/-- Intended-domain non-vacuity witness for $K = 2$ UEs, $M = 2$ BS antennas, SNR $\rho = 1$
($0\text{ dB}$), and normalized 16-QAM constellation $\mathcal{S}$ with $N = 3$ closest H-SUD
candidate sets (`IsNjdClosestSet qam16Constellation ... 3 (S' k)`): E-SUD, H-SUD, genie-aided
SUD, JD, $N$-JD, and RML simultaneously admit minimizers, with `(njdCandidateGrid S').card = 9`,
`esudDist ≤ genieDist`, `jdDist` monotone from $N$-JD to JD, and `0 < rmlObjective`. -/
theorem exists_joint_detectors_qam16_two_by_two :
    ∃ (H : Matrix (Fin 2) (Fin 2) ℂ) (x_true r x_hat : Fin 2 → ℂ)
      (E : (Fin 2 → ℂ) → Fin 2 → ℂ) (S' : Fin 2 → Finset ℂ),
      x_true ∈ constellationGrid (Fin 2) qam16Constellation ∧
      (∀ k, IsNjdClosestSet qam16Constellation (fun x ↦ E x k) k (x_hat k) 3 (S' k)) ∧
      (∀ k, S' k ⊆ qam16Constellation) ∧ (∀ k, (S' k).card = 3) ∧
      (njdCandidateGrid S').card = 9 ∧
      (∃ x_esud x_jd x_njd x_rml : Fin 2 → ℂ, ∃ s_hsud s_genie : ℂ,
        IsEsudMinimizer qam16Constellation (x_hat 0) (fun x ↦ E x 0) x_esud ∧
        IsHsudMinimizer qam16Constellation (fun x ↦ E x 0) 0 (x_hat 0) s_hsud ∧
        IsGenieMinimizer qam16Constellation (fun x ↦ E x 0) x_true 0 (x_hat 0) s_genie ∧
        IsJdMinimizer qam16Constellation x_hat E x_jd ∧
        IsNjdMinimizer S' x_hat E x_njd ∧
        IsRmlMinimizer 1 2 qam16Constellation H r x_rml ∧
        esudDist (x_hat 0) (fun x ↦ E x 0) x_esud ≤
          genieDist (fun x ↦ E x 0) x_true 0 (x_hat 0) s_genie ∧
        jdDist x_hat E x_jd ≤ jdDist x_hat E x_njd ∧
        0 < rmlObjective 1 2 H r x_rml) := by
  let H : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j ↦ if i = j then (1 : ℂ) else ⟨1 / 2, 1 / 2⟩
  let x_true : Fin 2 → ℂ := fun k ↦ if k = 0 then qam16Point 1 1 else qam16Point 1 (-3)
  let z : Fin 2 → ℂ := fun m ↦ if m = 0 then ⟨1 / 4, -1 / 4⟩ else ⟨-1 / 4, 1 / 4⟩
  let r : Fin 2 → ℂ := quantizedDataVec 1 2 (receivedDataVec 1 H x_true z)
  let x_hat : Fin 2 → ℂ := softEstimatedVec (mrcReceiver H) r
  let E : (Fin 2 → ℂ) → Fin 2 → ℂ :=
    fun x ↦ softEstimatedVec (mrcReceiver H) (quantizedDataVec 1 2 (receivedDataVec 1 H x 0))
  have h11 : qam16Point 1 1 ∈ qam16Constellation := by
    rw [qam16Constellation_def, qam16Shell1_def]; simp
  have h1m3 : qam16Point 1 (-3) ∈ qam16Constellation := by
    rw [qam16Constellation_def, qam16Shell2_def]; simp
  have hx_true : x_true ∈ constellationGrid (Fin 2) qam16Constellation :=
    mem_constellationGrid.mpr fun k ↦ by fin_cases k <;> simp [x_true, h11, h1m3]
  obtain ⟨S0, hS0⟩ := exists_isNjdClosestSet qam16Constellation (fun x ↦ E x 0) 0 (x_hat 0) 3
  obtain ⟨S1, hS1⟩ := exists_isNjdClosestSet qam16Constellation (fun x ↦ E x 1) 1 (x_hat 1) 3
  let S' : Fin 2 → Finset ℂ
    | ⟨0, _⟩ => S0
    | ⟨_ + 1, _⟩ => S1
  have hclosest : ∀ k,
      IsNjdClosestSet qam16Constellation (fun x ↦ E x k) k (x_hat k) 3 (S' k) := by
    rintro ⟨_ | k, hk⟩
    · exact hS0
    · have hk0 : k = 0 := by omega
      subst hk0
      exact hS1
  have hsub : ∀ k, S' k ⊆ qam16Constellation := fun k ↦ (hclosest k).1
  have hcard : ∀ k, (S' k).card = 3 := fun k ↦ by
    rw [(hclosest k).2.1, card_qam16Constellation]
    norm_num
  have hgrid : (njdCandidateGrid S').card = 9 := by
    rw [card_njdCandidateGrid_of_card_eq hcard, Fintype.card_fin]; norm_num
  have hS'_ne : ∀ k, (S' k).Nonempty := fun k ↦ Finset.card_pos.mp (by rw [hcard k]; norm_num)
  obtain ⟨x_esud, hesud⟩ := exists_isEsudMinimizer_qam16 (x_hat 0) (fun x ↦ E x 0)
  obtain ⟨s_hsud, hhsud⟩ := exists_isHsudMinimizer_qam16 (fun x ↦ E x 0) 0 (x_hat 0)
  obtain ⟨s_genie, hgenie⟩ := exists_isGenieMinimizer_qam16 (fun x ↦ E x 0) x_true 0 (x_hat 0)
  obtain ⟨x_jd, hjd⟩ := exists_isJdMinimizer_qam16 x_hat E
  obtain ⟨x_njd, hnjd⟩ := exists_isNjdMinimizer hS'_ne x_hat E
  obtain ⟨x_rml, hrml⟩ := exists_isRmlMinimizer_qam16 1 2 H r
  exact ⟨H, x_true, r, x_hat, E, S', hx_true, hclosest, hsub, hcard, hgrid,
    ⟨x_esud, x_jd, x_njd, x_rml, s_hsud, s_genie, hesud, hhsud, hgenie, hjd, hnjd, hrml,
      esudDist_le_genieDist_of_isEsudMinimizer hesud hx_true hgenie.1 0,
      jdDist_le_of_isNjdMinimizer_mono hsub hnjd hjd, rmlObjective_pos 1 2 H r x_rml⟩⟩

end Papers.arxiv_2312_04183
end
