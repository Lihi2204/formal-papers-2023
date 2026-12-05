module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mevan Wijewardena, Michael J. Neely, "A
   Two-Player Resource-Sharing Game with Asymmetric Information", arXiv:2306.08791 (v3),
   https://arxiv.org/abs/2306.08791. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Order.Filter.Extr
public import Papers.arxiv_2306_08791.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit Worst-Case Solution Under Zero Private Information

This module formalizes Section 4.1 (`subsec:solving_a0b0`) and Appendix C (`app:a0b0explicit`) of
`main_v3.tex` (`arXiv:2306.08791v3`), constructing an explicit
optimal strategy on the probability simplex for player A when neither player holds private reward
observations (`P.A = ∅` and `P.B = ∅`, covering both `a = b = d = 0` and Footnote 1's symmetric
information case `a = b = 0` with arbitrary `d`).

## Main declarations

- `Papers.«arxiv-2306.08791».p2Obj`, `Papers.«arxiv-2306.08791».p2_1Obj`,
  `Papers.«arxiv-2306.08791».p2_2Obj`: objective functions of `(P2)`, epigraph relaxation
  `(P2-1)`, and Lagrangian relaxation `(P2-2)`.
- `Papers.«arxiv-2306.08791».worstCaseObj_eq_p2Obj_of_AB_empty`: reduction of `worstCaseObj` to
  `p2Obj` when `P.A = ∅` and `P.B = ∅`.
- `Papers.«arxiv-2306.08791».isMaxOn_p2Obj_of_p2_1`,
  `Papers.«arxiv-2306.08791».isMaxOn_p2_1_of_p2_2`: epigraph and Lagrangian optimality reductions.
- `Papers.«arxiv-2306.08791».invSum`, `Papers.«arxiv-2306.08791».explicitCutoff`,
  `Papers.«arxiv-2306.08791».explicitMu`, `Papers.«arxiv-2306.08791».explicitSol`: prefix
  harmonic-type sum `S_k`, optimal support cutoff `r`, dual multipliers `μ_k`, and primal solution
  `p^*`.
- `Papers.«arxiv-2306.08791».explicitMu_nonneg`, `Papers.«arxiv-2306.08791».sum_explicitMu`,
  `Papers.«arxiv-2306.08791».mul_one_sub_explicitMu_eq_of_le`,
  `Papers.«arxiv-2306.08791».mul_one_sub_explicitMu_le_of_gt`: KKT dual feasibility and
  stationarity properties of `explicitMu`.
- `Papers.«arxiv-2306.08791».explicitSol_mem_probSimplexSet`,
  `Papers.«arxiv-2306.08791».isMaxOn_p2Obj_explicitSol`: simplex feasibility and global
  optimality of `explicitSol`.
- `Papers.«arxiv-2306.08791».explicitSol_nonunique_finTwo`: non-uniqueness example on `Fin 2`
  with `E = ![2, 1]`.

## Source correspondence

- `main_v3.tex` Section 4.1 (`\label{subsec:solving_a0b0}`, lines 282–310): problem `(P2)`,
  Footnote 1, Lemma `\label{lemma:a0b0explicit}`, and non-uniqueness remark.
- `main_v3.tex` Appendix C (`\label{app:a0b0explicit}`, lines 1111–1233): Lemma
  `\label{lemma:a0b0_1}`, Lemma `\label{lemma:a0b0_2}`, `S_k`, Lemma `\label{lemma:a0b0_3}`, and
  proof of Lemma `\label{lemma:a0b0explicit}`.
-/

public section

namespace Papers.arxiv_2306_08791

open MeasureTheory ProbabilityTheory Finset

/-! ### 1. Reduced Objective `(P2)` and Epigraph / Lagrangian Relaxations -/

/-- Worst-case expected utility objective `∑ k, p_k E_k - (1 / 2) max_k (p_k E_k)` when neither
player observes private resource realizations. -/
noncomputable def p2Obj {n : ℕ} [NeZero n] (E p : Fin n → ℝ) : ℝ :=
  (∑ k : Fin n, p k * E k) -
    (1 / 2 : ℝ) * Finset.univ.sup' Finset.univ_nonempty fun k : Fin n ↦ p k * E k

/-- Unfolding identity for `p2Obj`. -/
theorem p2Obj_def {n : ℕ} [NeZero n] (E p : Fin n → ℝ) :
    p2Obj E p = (∑ k : Fin n, p k * E k) -
      (1 / 2 : ℝ) * Finset.univ.sup' Finset.univ_nonempty fun k : Fin n ↦ p k * E k := (rfl)

/-- Epigraph relaxation objective `f_1(p, γ) = ∑ k, p_k E_k - (1 / 2) γ`. -/
noncomputable def p2_1Obj {n : ℕ} (E p : Fin n → ℝ) (γ : ℝ) : ℝ :=
  (∑ k : Fin n, p k * E k) - (1 / 2 : ℝ) * γ

/-- Unfolding identity for `p2_1Obj`. -/
theorem p2_1Obj_def {n : ℕ} (E p : Fin n → ℝ) (γ : ℝ) :
    p2_1Obj E p γ = (∑ k : Fin n, p k * E k) - (1 / 2 : ℝ) * γ := (rfl)

/-- Lagrangian relaxation objective `f_2(p, γ)` with multiplier vector `μv`. -/
noncomputable def p2_2Obj {n : ℕ} (E μv p : Fin n → ℝ) (γ : ℝ) : ℝ :=
  (∑ k : Fin n, p k * E k) - (1 / 2 : ℝ) * γ + ∑ k : Fin n, μv k * (γ - p k * E k)

/-- Unfolding identity for `p2_2Obj`. -/
theorem p2_2Obj_def {n : ℕ} (E μv p : Fin n → ℝ) (γ : ℝ) :
    p2_2Obj E μv p γ =
      (∑ k : Fin n, p k * E k) - (1 / 2 : ℝ) * γ + ∑ k : Fin n, μv k * (γ - p k * E k) := (rfl)

/-- When neither player has private observations (`P.A = ∅` and `P.B = ∅`, covering both
`a = b = d = 0` and symmetric information `a = b = 0` with arbitrary `d`), the general worst-case
objective `worstCaseObj` reduces to `p2Obj` evaluated at `condMeanReward P μ W z`. -/
theorem worstCaseObj_eq_p2Obj_of_AB_empty {n : ℕ} [NeZero n] {Ω : Type*} [MeasurableSpace Ω]
    (P : ResourcePartition n) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (W : Fin n → Ω → ℝ) (z : P.AB → ℝ) (x : Fin n → ℝ)
    (hA : P.A = ∅) (hB : P.B = ∅) :
    worstCaseObj P μ W z x = p2Obj (condMeanReward P μ W z) x := by
  have hAc_univ : P.Ac = Finset.univ := by
    have h := P.union_A_Ac
    rwa [hA, Finset.empty_union] at h
  have hCAB_univ : P.C ∪ P.AB = Finset.univ := by
    have h := P.union_eq_univ
    rwa [hA, hB, Finset.empty_union, Finset.empty_union] at h
  have hmem_CAB : ∀ j : Fin n, j ∈ P.C ∪ P.AB := by
    intro j
    rw [hCAB_univ]
    exact Finset.mem_univ j
  have hsup_eq : ∀ ω : Ω,
      Finset.univ.sup' Finset.univ_nonempty (fun j : Fin n ↦ worstCaseOmega P μ W z j ω * x j) =
        Finset.univ.sup' Finset.univ_nonempty
          (fun j : Fin n ↦ x j * condMeanReward P μ W z j) := by
    intro ω
    congr 1
    ext j
    rw [worstCaseOmega_of_mem_CAB P μ W z (hmem_CAB j) ω, mul_comm]
  rw [worstCaseObj_def, p2Obj_def, hA, Finset.sum_empty, zero_add, hAc_univ]
  have hsum_comm :
      (∑ j : Fin n, condMeanReward P μ W z j * x j) =
        ∑ j : Fin n, x j * condMeanReward P μ W z j := by
    refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hint_const :
      (∫ ω, Finset.univ.sup' Finset.univ_nonempty
          (fun j : Fin n ↦ worstCaseOmega P μ W z j ω * x j) ∂μ) =
        Finset.univ.sup' Finset.univ_nonempty
          (fun j : Fin n ↦ x j * condMeanReward P μ W z j) := by
    simp_rw [hsup_eq]
    rw [MeasureTheory.integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one,
      one_smul]
  rw [hsum_comm, hint_const]

/-- Epigraph reduction: if `(pStar, γStar)` satisfies `pStar_k E_k ≤ γStar` for all `k` and
maximizes `p2_1Obj E` over `{q | q.1 ∈ probSimplexSet n ∧ ∀ k, q.1 k * E k ≤ q.2}`, then `pStar`
maximizes `p2Obj E` on the probability simplex `probSimplexSet n`. -/
theorem isMaxOn_p2Obj_of_p2_1 {n : ℕ} [NeZero n] {E pStar : Fin n → ℝ} {γStar : ℝ}
    (hγStar : ∀ k : Fin n, pStar k * E k ≤ γStar)
    (hmax : IsMaxOn (fun q : (Fin n → ℝ) × ℝ ↦ p2_1Obj E q.1 q.2)
      {q | q.1 ∈ probSimplexSet n ∧ ∀ k : Fin n, q.1 k * E k ≤ q.2} (pStar, γStar)) :
    IsMaxOn (p2Obj E) (probSimplexSet n) pStar := by
  rw [isMaxOn_iff] at hmax ⊢
  intro p hp
  let m : (Fin n → ℝ) → ℝ :=
    fun v ↦ Finset.univ.sup' Finset.univ_nonempty fun k : Fin n ↦ v k * E k
  have hm_mem : (p, m p) ∈
      {q : (Fin n → ℝ) × ℝ | q.1 ∈ probSimplexSet n ∧ ∀ k : Fin n, q.1 k * E k ≤ q.2} :=
    ⟨hp, fun k ↦ Finset.le_sup' (fun j : Fin n ↦ p j * E j) (Finset.mem_univ k)⟩
  have h1 : p2_1Obj E p (m p) ≤ p2_1Obj E pStar γStar := hmax (p, m p) hm_mem
  have hmStar : m pStar ≤ γStar :=
    Finset.sup'_le Finset.univ_nonempty _ fun k _ ↦ hγStar k
  rw [p2Obj_def, p2Obj_def]
  rw [p2_1Obj_def, p2_1Obj_def] at h1
  linarith

/-- Lagrangian reduction: if `μv ≥ 0`, `(pStar, γStar)` maximizes `p2_2Obj E μv` over
`{q | q.1 ∈ probSimplexSet n}`, and complementary slackness `0 < μv k → pStar k * E k = γStar`
holds, then `(pStar, γStar)` maximizes `p2_1Obj E` over the epigraph-constrained simplex. -/
theorem isMaxOn_p2_1_of_p2_2 {n : ℕ} {E μv pStar : Fin n → ℝ} {γStar : ℝ}
    (hμ : ∀ k : Fin n, 0 ≤ μv k)
    (hmax : IsMaxOn (fun q : (Fin n → ℝ) × ℝ ↦ p2_2Obj E μv q.1 q.2)
      {q | q.1 ∈ probSimplexSet n} (pStar, γStar))
    (heq : ∀ k : Fin n, 0 < μv k → pStar k * E k = γStar) :
    IsMaxOn (fun q : (Fin n → ℝ) × ℝ ↦ p2_1Obj E q.1 q.2)
      {q | q.1 ∈ probSimplexSet n ∧ ∀ k : Fin n, q.1 k * E k ≤ q.2} (pStar, γStar) := by
  rw [isMaxOn_iff] at hmax ⊢
  rintro ⟨p, γ⟩ ⟨hp, hγ⟩
  have h2 : p2_2Obj E μv p γ ≤ p2_2Obj E μv pStar γStar := hmax (p, γ) hp
  have hsum_zero : (∑ k : Fin n, μv k * (γStar - pStar k * E k)) = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rcases (hμ k).eq_or_lt with h0 | hpos
    · rw [← h0, zero_mul]
    · rw [heq k hpos, sub_self, mul_zero]
  have hsum_nonneg : 0 ≤ ∑ k : Fin n, μv k * (γ - p k * E k) :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (hμ k) (sub_nonneg.mpr (hγ k))
  rw [p2_1Obj_def, p2_1Obj_def]
  rw [p2_2Obj_def, p2_2Obj_def, hsum_zero, add_zero] at h2
  linarith

/-! ### 2. Prefix Inverse-Reward Sums, Cutoff Index, and Dual Multipliers -/

/-- Prefix sum `S_k = ∑_{j ≤ k} 1 / E_j` of reciprocal expected rewards. -/
noncomputable def invSum {n : ℕ} (E : Fin n → ℝ) (k : Fin n) : ℝ :=
  ∑ j ∈ Finset.Iic k, 1 / E j

/-- Unfolding identity for `invSum`. -/
theorem invSum_def {n : ℕ} (E : Fin n → ℝ) (k : Fin n) :
    invSum E k = ∑ j ∈ Finset.Iic k, 1 / E j := (rfl)

/-- Cutoff index `r` maximizing `(k + 1 / 2) / S_k` over `k : Fin n` with lowest-index
tie-breaking. -/
noncomputable def explicitCutoff {n : ℕ} [NeZero n] (E : Fin n → ℝ) : Fin n :=
  argMaxFin fun k : Fin n ↦ ((k.1 : ℝ) + 1 / 2) / invSum E k

/-- Unfolding identity for `explicitCutoff`. -/
theorem explicitCutoff_def {n : ℕ} [NeZero n] (E : Fin n → ℝ) :
    explicitCutoff E = argMaxFin fun k : Fin n ↦ ((k.1 : ℝ) + 1 / 2) / invSum E k := (rfl)

/-- Dual multiplier `μ_k` associated with `explicitCutoff E`. -/
noncomputable def explicitMu {n : ℕ} [NeZero n] (E : Fin n → ℝ) (k : Fin n) : ℝ :=
  let r := explicitCutoff E
  if k ≤ r then 1 - (1 / E k) * (((r.1 : ℝ) + 1 / 2) / invSum E r) else 0

/-- Unfolding identity for `explicitMu`. -/
theorem explicitMu_def {n : ℕ} [NeZero n] (E : Fin n → ℝ) (k : Fin n) :
    explicitMu E k =
      if k ≤ explicitCutoff E then
        1 - (1 / E k) * (((explicitCutoff E).1 : ℝ) + 1 / 2) / invSum E (explicitCutoff E)
      else 0 := by
  dsimp only [explicitMu]
  ring_nf

private lemma invSum_pos {n : ℕ} {E : Fin n → ℝ} (hE_pos : ∀ k, 0 < E k) (k : Fin n) :
    0 < invSum E k := by
  rw [invSum_def]
  exact Finset.sum_pos (fun j _ ↦ one_div_pos.mpr (hE_pos j))
    ⟨k, Finset.mem_Iic.mpr le_rfl⟩

private lemma invSum_zero {n : ℕ} [NeZero n] (E : Fin n → ℝ) :
    invSum E 0 = 1 / E 0 := by
  have hIic : (Finset.Iic (0 : Fin n)) = {0} := by
    ext j
    simp
  rw [invSum_def, hIic, Finset.sum_singleton]

private lemma invSum_succ {n : ℕ} (E : Fin n → ℝ) {k : Fin n} (hk : k.1 + 1 < n) :
    invSum E ⟨k.1 + 1, hk⟩ = invSum E k + 1 / E ⟨k.1 + 1, hk⟩ := by
  let k' : Fin n := ⟨k.1 + 1, hk⟩
  have hnot : k' ∉ Finset.Iic k := by
    simp [k', Fin.le_def]
  have hIic : Finset.Iic k' = insert k' (Finset.Iic k) := by
    ext j
    simp only [Finset.mem_Iic, Finset.mem_insert, Fin.le_def, Fin.ext_iff, k']
    omega
  rw [invSum_def, invSum_def, hIic, Finset.sum_insert hnot, add_comm]

/-- Nonnegativity of the dual multipliers `explicitMu E k` when `E` is antitone and positive. -/
theorem explicitMu_nonneg {n : ℕ} [NeZero n] {E : Fin n → ℝ}
    (hE_anti : Antitone E) (hE_pos : ∀ k, 0 < E k) (k : Fin n) :
    0 ≤ explicitMu E k := by
  rw [explicitMu_def]
  split_ifs with hkr
  · let r := explicitCutoff E
    have hr_lt : r.1 < n := r.isLt
    have hEr_pos : 0 < E r := hE_pos r
    have hEk_pos : 0 < E k := hE_pos k
    have hSr_pos : 0 < invSum E r := invSum_pos hE_pos r
    have hr_bound : ((r.1 : ℝ) + 1 / 2) / invSum E r ≤ E r := by
      by_cases hr0 : r.1 = 0
      · have hr_eq : r = 0 := Fin.ext hr0
        rw [hr_eq, invSum_zero]
        simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.cast_zero, zero_add]
        have h0 : 0 < E 0 := hE_pos 0
        rw [div_div_eq_mul_div, div_one]
        linarith
      · have hr_pos : 0 < r.1 := Nat.pos_of_ne_zero hr0
        let r' : Fin n := ⟨r.1 - 1, by omega⟩
        have hr'_lt : r'.1 + 1 < n := by
          dsimp only [r']
          omega
        have hr'_succ : (⟨r'.1 + 1, hr'_lt⟩ : Fin n) = r := by
          ext
          dsimp only [r']
          omega
        have hS_step : invSum E r = invSum E r' + 1 / E r := by
          have hs := invSum_succ E hr'_lt
          rwa [hr'_succ] at hs
        have hSr'_pos : 0 < invSum E r' := invSum_pos hE_pos r'
        have hmax := le_apply_argMaxFin
          (fun j : Fin n ↦ ((j.1 : ℝ) + 1 / 2) / invSum E j) r'
        change ((r'.1 : ℝ) + 1 / 2) / invSum E r' ≤ ((r.1 : ℝ) + 1 / 2) / invSum E r at hmax
        have hr'_cast : (r'.1 : ℝ) = (r.1 : ℝ) - 1 := by
          dsimp only [r']
          rw [Nat.cast_sub hr_pos, Nat.cast_one]
        rw [hr'_cast] at hmax
        have hcross : ((r.1 : ℝ) - 1 + 1 / 2) * invSum E r ≤
            ((r.1 : ℝ) + 1 / 2) * invSum E r' :=
          (div_le_div_iff₀ hSr'_pos hSr_pos).mp hmax
        rw [hS_step] at hcross
        have hdiv_le : ((r.1 : ℝ) + 1 / 2) / E r ≤ invSum E r' + 1 / E r := by
          have hexp :
              ((r.1 : ℝ) + 1 / 2) * (invSum E r' + 1 / E r) -
                ((r.1 : ℝ) + 1 / 2) * invSum E r' =
              ((r.1 : ℝ) + 1 / 2) / E r := by ring
          linarith
        rw [← hS_step] at hdiv_le
        have hmul_le : ((r.1 : ℝ) + 1 / 2) ≤ E r * invSum E r := by
          rw [mul_comm]
          exact (div_le_iff₀ hEr_pos).mp hdiv_le
        exact (div_le_iff₀ hSr_pos).mpr hmul_le
    have hE_le : E r ≤ E k := hE_anti hkr
    have hfrac_le : ((r.1 : ℝ) + 1 / 2) / invSum E r ≤ E k := hr_bound.trans hE_le
    have hmul_le : (1 / E k) * (((r.1 : ℝ) + 1 / 2) / invSum E r) ≤ 1 := by
      rw [one_div, inv_mul_le_iff₀ hEk_pos, mul_one]
      exact hfrac_le
    have hgoal : (1 / E k) * (((r.1 : ℝ) + 1 / 2) / invSum E r) =
        (1 / E k) * ((r.1 : ℝ) + 1 / 2) / invSum E r := by ring
    linarith
  · exact le_rfl

/-- Total mass identity `∑ k, explicitMu E k = 1 / 2` for positive reward means `E`. -/
theorem sum_explicitMu {n : ℕ} [NeZero n] {E : Fin n → ℝ} (hE_pos : ∀ k, 0 < E k) :
    ∑ k : Fin n, explicitMu E k = 1 / 2 := by
  let r := explicitCutoff E
  have hSr_ne : invSum E r ≠ 0 := (invSum_pos hE_pos r).ne'
  have hfilt : Finset.univ.filter (fun k : Fin n ↦ k ≤ r) = Finset.Iic r := by
    ext k
    simp
  calc
    ∑ k : Fin n, explicitMu E k
        = ∑ k : Fin n, (if k ≤ r then
            1 - (1 / E k) * ((r.1 : ℝ) + 1 / 2) / invSum E r else 0) := by
          refine Finset.sum_congr rfl fun k _ ↦ explicitMu_def E k
    _ = ∑ k ∈ Finset.Iic r, (1 - (1 / E k) * ((r.1 : ℝ) + 1 / 2) / invSum E r) := by
          rw [← Finset.sum_filter, hfilt]
    _ = (∑ _k ∈ Finset.Iic r, (1 : ℝ)) -
          (((r.1 : ℝ) + 1 / 2) / invSum E r) * ∑ k ∈ Finset.Iic r, (1 / E k) := by
          rw [Finset.sum_sub_distrib, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          ring
    _ = ((r.1 : ℝ) + 1) - (((r.1 : ℝ) + 1 / 2) / invSum E r) * invSum E r := by
          rw [Finset.sum_const, Fin.card_Iic, nsmul_eq_mul, mul_one, Nat.cast_add,
            Nat.cast_one, ← invSum_def]
    _ = 1 / 2 := by
          rw [div_mul_cancel₀ _ hSr_ne]
          ring

/-- Dual stationarity equality: for `k ≤ explicitCutoff E`,
`E k * (1 - explicitMu E k) = (r + 1 / 2) / S_r`. -/
theorem mul_one_sub_explicitMu_eq_of_le {n : ℕ} [NeZero n] {E : Fin n → ℝ}
    (hE_pos : ∀ k, 0 < E k) {k : Fin n} (hk : k ≤ explicitCutoff E) :
    E k * (1 - explicitMu E k) =
      (((explicitCutoff E).1 : ℝ) + 1 / 2) / invSum E (explicitCutoff E) := by
  rw [explicitMu_def]
  split_ifs
  have hEk_ne : E k ≠ 0 := (hE_pos k).ne'
  field_simp
  ring

/-- Dual stationarity inequality: for `explicitCutoff E < k`,
`E k * (1 - explicitMu E k) ≤ (r + 1 / 2) / S_r`. -/
theorem mul_one_sub_explicitMu_le_of_gt {n : ℕ} [NeZero n] {E : Fin n → ℝ}
    (hE_anti : Antitone E) (hE_pos : ∀ k, 0 < E k) {k : Fin n}
    (hk : explicitCutoff E < k) :
    E k * (1 - explicitMu E k) ≤
      (((explicitCutoff E).1 : ℝ) + 1 / 2) / invSum E (explicitCutoff E) := by
  let r := explicitCutoff E
  have hnot : ¬ k ≤ r := not_le_of_gt hk
  rw [explicitMu_def]
  split_ifs with hle
  · exact absurd hle hnot
  · rw [sub_zero, mul_one]
    have hr_succ_lt : r.1 + 1 < n := by
      have hk_lt : k.1 < n := k.isLt
      have hrk : r.1 < k.1 := hk
      omega
    let r' : Fin n := ⟨r.1 + 1, hr_succ_lt⟩
    have hr'_le_k : r' ≤ k := by
      change r.1 + 1 ≤ k.1
      exact hk
    have hEk_le : E k ≤ E r' := hE_anti hr'_le_k
    have hEr'_pos : 0 < E r' := hE_pos r'
    have hSr_pos : 0 < invSum E r := invSum_pos hE_pos r
    have hSr'_pos : 0 < invSum E r' := invSum_pos hE_pos r'
    have hS_step : invSum E r' = invSum E r + 1 / E r' := invSum_succ E hr_succ_lt
    have hmax := le_apply_argMaxFin (fun j : Fin n ↦ ((j.1 : ℝ) + 1 / 2) / invSum E j) r'
    change ((r'.1 : ℝ) + 1 / 2) / invSum E r' ≤ ((r.1 : ℝ) + 1 / 2) / invSum E r at hmax
    have hr'_cast : (r'.1 : ℝ) = (r.1 : ℝ) + 1 := by
      dsimp only [r']
      rw [Nat.cast_add, Nat.cast_one]
    rw [hr'_cast] at hmax
    have hcross : ((r.1 : ℝ) + 1 + 1 / 2) * invSum E r ≤
        ((r.1 : ℝ) + 1 / 2) * invSum E r' :=
      (div_le_div_iff₀ hSr'_pos hSr_pos).mp hmax
    rw [hS_step] at hcross
    have hinv_le : invSum E r ≤ ((r.1 : ℝ) + 1 / 2) / E r' := by
      have hexp :
          ((r.1 : ℝ) + 1 / 2) * (invSum E r + 1 / E r') -
            ((r.1 : ℝ) + 1 / 2) * invSum E r =
          ((r.1 : ℝ) + 1 / 2) / E r' := by ring
      linarith
    have hmul_le : E r' * invSum E r ≤ (r.1 : ℝ) + 1 / 2 := by
      rw [mul_comm]
      exact (le_div_iff₀ hEr'_pos).mp hinv_le
    have hEr'_le : E r' ≤ ((r.1 : ℝ) + 1 / 2) / invSum E r :=
      (le_div_iff₀ hSr_pos).mpr hmul_le
    exact hEk_le.trans hEr'_le

/-! ### 3. Explicit Primal Solution and Non-Uniqueness Witness -/

/-- Explicit optimal allocation proportional to `1 / (E_k S_r)` for `k ≤ explicitCutoff E` and
`0` beyond the cutoff. -/
noncomputable def explicitSol {n : ℕ} [NeZero n] (E : Fin n → ℝ) (k : Fin n) : ℝ :=
  let r := explicitCutoff E
  if k ≤ r then 1 / (E k * invSum E r) else 0

/-- Unfolding identity for `explicitSol`. -/
theorem explicitSol_def {n : ℕ} [NeZero n] (E : Fin n → ℝ) (k : Fin n) :
    explicitSol E k =
      if k ≤ explicitCutoff E then 1 / (E k * invSum E (explicitCutoff E)) else 0 := (rfl)

/-- Simplex feasibility of `explicitSol E` for any positive vector `E` of expected rewards. -/
theorem explicitSol_mem_probSimplexSet {n : ℕ} [NeZero n] {E : Fin n → ℝ}
    (hE_pos : ∀ k, 0 < E k) :
    explicitSol E ∈ probSimplexSet n := by
  let r := explicitCutoff E
  have hSr_pos : 0 < invSum E r := invSum_pos hE_pos r
  rw [mem_probSimplexSet_iff, isProbDist_iff]
  refine ⟨fun k ↦ ?_, ?_⟩
  · rw [explicitSol_def]
    split_ifs
    · exact div_nonneg zero_le_one (mul_nonneg (hE_pos k).le hSr_pos.le)
    · exact le_rfl
  · have hfilt : Finset.univ.filter (fun k : Fin n ↦ k ≤ r) = Finset.Iic r := by
      ext k
      simp
    calc
      ∑ k : Fin n, explicitSol E k
          = ∑ k : Fin n, (if k ≤ r then 1 / (E k * invSum E r) else 0) := by
            refine Finset.sum_congr rfl fun k _ ↦ explicitSol_def E k
      _ = ∑ k ∈ Finset.Iic r, (1 / E k) / invSum E r := by
            rw [← Finset.sum_filter, hfilt]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            ring
      _ = (∑ k ∈ Finset.Iic r, 1 / E k) / invSum E r := (Finset.sum_div _ _ _).symm
      _ = invSum E r / invSum E r := by rw [← invSum_def]
      _ = 1 := div_self hSr_pos.ne'

/-- Global optimality of `explicitSol E` for `p2Obj E` over `probSimplexSet n` when `E` is antitone
and strictly positive. -/
theorem isMaxOn_p2Obj_explicitSol {n : ℕ} [NeZero n] {E : Fin n → ℝ}
    (hE_anti : Antitone E) (hE_pos : ∀ k, 0 < E k) :
    IsMaxOn (p2Obj E) (probSimplexSet n) (explicitSol E) := by
  let r := explicitCutoff E
  let μv := explicitMu E
  let γStar : ℝ := 1 / invSum E r
  let c : ℝ := ((r.1 : ℝ) + 1 / 2) / invSum E r
  have hSr_pos : 0 < invSum E r := invSum_pos hE_pos r
  have hpStar_mem : explicitSol E ∈ probSimplexSet n := explicitSol_mem_probSimplexSet hE_pos
  have hμ_nonneg : ∀ k : Fin n, 0 ≤ μv k := explicitMu_nonneg hE_anti hE_pos
  have hμ_sum : ∑ k : Fin n, μv k = 1 / 2 := sum_explicitMu hE_pos
  have hp2_2_eq : ∀ (p : Fin n → ℝ) (γ : ℝ),
      p2_2Obj E μv p γ = ∑ k : Fin n, p k * (E k * (1 - μv k)) := by
    intro p γ
    rw [p2_2Obj_def]
    have hsplit : (∑ k : Fin n, μv k * (γ - p k * E k)) =
        γ * (∑ k : Fin n, μv k) - ∑ k : Fin n, p k * E k * μv k := by
      have hterm : ∀ k : Fin n, μv k * (γ - p k * E k) = γ * μv k - p k * E k * μv k :=
        fun k ↦ by ring
      rw [Finset.sum_congr rfl fun k _ ↦ hterm k, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hcomb : (∑ k : Fin n, p k * E k) - ∑ k : Fin n, p k * E k * μv k =
        ∑ k : Fin n, p k * (E k * (1 - μv k)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsplit, hμ_sum]
    linarith
  have hcoeff_le : ∀ k : Fin n, E k * (1 - μv k) ≤ c := by
    intro k
    rcases le_or_gt k r with hk | hk
    · exact (mul_one_sub_explicitMu_eq_of_le hE_pos hk).le
    · exact mul_one_sub_explicitMu_le_of_gt hE_anti hE_pos hk
  have hpStar_val : p2_2Obj E μv (explicitSol E) γStar = c := by
    rw [hp2_2_eq]
    have hterm : ∀ k : Fin n, explicitSol E k * (E k * (1 - μv k)) = explicitSol E k * c := by
      intro k
      by_cases hk : k ≤ r
      · rw [mul_one_sub_explicitMu_eq_of_le hE_pos hk]
      · rw [explicitSol_def]
        split_ifs with hle
        · exact absurd hle hk
        · ring
    rw [Finset.sum_congr rfl fun k _ ↦ hterm k, ← Finset.sum_mul,
      (mem_probSimplexSet_iff.mp hpStar_mem).sum_eq_one, one_mul]
  have hp2_2_max : IsMaxOn (fun q : (Fin n → ℝ) × ℝ ↦ p2_2Obj E μv q.1 q.2)
      {q | q.1 ∈ probSimplexSet n} (explicitSol E, γStar) := by
    rw [isMaxOn_iff]
    rintro ⟨p, γ⟩ hp
    rw [hp2_2_eq, hpStar_val]
    have hp_prob : IsProbDist p := mem_probSimplexSet_iff.mp hp
    calc
      ∑ k : Fin n, p k * (E k * (1 - μv k))
          ≤ ∑ k : Fin n, p k * c :=
            Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hcoeff_le k) (hp_prob.nonneg k)
      _ = (∑ k : Fin n, p k) * c := (Finset.sum_mul _ _ _).symm
      _ = c := by rw [hp_prob.sum_eq_one, one_mul]
  have hle_γStar : ∀ k : Fin n, explicitSol E k * E k ≤ γStar := by
    intro k
    rw [explicitSol_def]
    split_ifs with hk
    · have hEk_ne : E k ≠ 0 := (hE_pos k).ne'
      dsimp only [γStar]
      change (1 / (E k * invSum E r)) * E k ≤ 1 / invSum E r
      rw [show (1 / (E k * invSum E r)) * E k = 1 / invSum E r by field_simp]
    · rw [zero_mul]
      exact div_nonneg zero_le_one hSr_pos.le
  have hcomp_slack : ∀ k : Fin n, 0 < μv k → explicitSol E k * E k = γStar := by
    intro k hμk
    have hk : k ≤ r := by
      by_contra hnot
      have h0 : μv k = 0 := by
        dsimp only [μv]
        rw [explicitMu_def]
        split_ifs with hle
        · exact absurd hle hnot
        · rfl
      exact hμk.ne' h0
    rw [explicitSol_def]
    split_ifs with hle
    · have hEk_ne : E k ≠ 0 := (hE_pos k).ne'
      dsimp only [γStar]
      change (1 / (E k * invSum E r)) * E k = 1 / invSum E r
      field_simp
    · exact absurd hk hle
  exact isMaxOn_p2Obj_of_p2_1 hle_γStar (isMaxOn_p2_1_of_p2_2 hμ_nonneg hp2_2_max hcomp_slack)

private lemma sup'_univ_fin_two (f : Fin 2 → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty f = max (f 0) (f 1) := by
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le Finset.univ_nonempty f fun i _ ↦ ?_
    fin_cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
  · exact max_le (Finset.le_sup' f (Finset.mem_univ 0)) (Finset.le_sup' f (Finset.mem_univ 1))

/-- Non-uniqueness of maximizers of `p2Obj` on `Fin 2` with `E = ![2, 1]`:
`explicitSol E = ![1, 0]`, whereas `![1 / 3, 2 / 3]` also lies in `probSimplexSet 2` and attains
the same optimal objective value `1`. -/
theorem explicitSol_nonunique_finTwo :
    explicitSol ![(2 : ℝ), 1] = ![1, 0] ∧
      ![(1 / 3 : ℝ), 2 / 3] ∈ probSimplexSet 2 ∧
      IsMaxOn (p2Obj ![(2 : ℝ), 1]) (probSimplexSet 2) ![(1 / 3 : ℝ), 2 / 3] ∧
      p2Obj ![(2 : ℝ), 1] (explicitSol ![(2 : ℝ), 1]) = 1 ∧
      p2Obj ![(2 : ℝ), 1] ![(1 / 3 : ℝ), 2 / 3] = 1 := by
  let E : Fin 2 → ℝ := ![2, 1]
  have hS0 : invSum E 0 = 1 / 2 := by
    rw [invSum_zero]
    norm_num [E]
  have hS1 : invSum E 1 = 3 / 2 := by
    have h := invSum_succ E (k := (0 : Fin 2)) (by decide)
    have h01 : (⟨(0 : Fin 2).1 + 1, by decide⟩ : Fin 2) = 1 := rfl
    rw [h01, hS0] at h
    norm_num [E] at h ⊢
    exact h
  have hcut : explicitCutoff E = 0 := by
    rw [explicitCutoff_def, argMaxFin_eq_iff]
    refine ⟨fun j ↦ ?_, fun j hj ↦ ?_⟩
    · fin_cases j
      · exact le_rfl
      · change ((1 : Fin 2).1 + 1 / 2 : ℝ) / invSum E 1 ≤
          ((0 : Fin 2).1 + 1 / 2 : ℝ) / invSum E 0
        rw [hS1, hS0]
        norm_num
    · fin_cases j <;> contradiction
  have hsol : explicitSol E = ![1, 0] := by
    ext k
    rw [explicitSol_def, hcut]
    fin_cases k
    · split_ifs with hle
      · rw [hS0]
        norm_num [E]
      · exact absurd le_rfl hle
    · split_ifs with hle
      · exact absurd hle (by decide)
      · rfl
  have hp'_mem : ![(1 / 3 : ℝ), 2 / 3] ∈ probSimplexSet 2 := by
    rw [mem_probSimplexSet_iff, isProbDist_iff, Fin.sum_univ_two]
    refine ⟨fun k ↦ ?_, by norm_num⟩
    fin_cases k <;> norm_num
  have hval_sol : p2Obj E (explicitSol E) = 1 := by
    rw [hsol, p2Obj_def, Fin.sum_univ_two, sup'_univ_fin_two]
    norm_num [E]
  have hval_p' : p2Obj E ![(1 / 3 : ℝ), 2 / 3] = 1 := by
    rw [p2Obj_def, Fin.sum_univ_two, sup'_univ_fin_two]
    norm_num [E]
  have hE_anti : Antitone E := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [E]
  have hE_pos : ∀ k : Fin 2, 0 < E k := by
    intro k
    fin_cases k <;> norm_num [E]
  have hp'_max : IsMaxOn (p2Obj E) (probSimplexSet 2) ![(1 / 3 : ℝ), 2 / 3] := by
    have hmax := isMaxOn_p2Obj_explicitSol hE_anti hE_pos
    rw [isMaxOn_iff] at hmax ⊢
    intro p hp
    have hle := hmax p hp
    linarith [hval_sol, hval_p']
  exact ⟨hsol, hp'_mem, hp'_max, hval_sol, hval_p'⟩

end Papers.arxiv_2306_08791
