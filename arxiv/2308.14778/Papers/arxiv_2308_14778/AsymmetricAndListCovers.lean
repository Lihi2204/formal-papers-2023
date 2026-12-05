module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie, Penny Haxell, Ross J. Kang,
   Ronen Wdowinski, "A Precise Condition for Independent Transversals in Bipartite Covers",
   arXiv:2308.14778, https://arxiv.org/abs/2308.14778, DOI: https://doi.org/10.1137/23m1600384.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import PaperLib.Combinatorics.SimpleGraph.CoverGraph
public import PaperLib.Combinatorics.SimpleGraph.IndependentTransversal
public import PaperLib.Combinatorics.SimpleGraph.SzaboTardos
public import PaperLib.Combinatorics.SimpleGraph.BipartiteCorrespondenceCover
public import PaperLib.Combinatorics.SimpleGraph.BipartiteListColoring

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Asymmetric Covers, List-Covers, and Colour-Degree Equivalences

Formalization of `conj:AlKr`, `conj1redux`, `thm:coupon`, `prop:CaKa22`, `conj:AlKrcolourdegree`,
and the colour-degree theorem with its `1 + o(1)` variant, together with the asymmetric
`(2D² - 1, 2)` sharpness construction (`pairAuxGraph`, both auxiliary graph claims, and
`prop:CaKa22sharp`) from Cambie, Haxell, Kang, and Wdowinski, *A Precise Condition for
Independent Transversals in Bipartite Covers* (`arXiv:2308.14778`).

## Main declarations

- `Papers.arxiv_2308_14778.conjAlKr_iff_redux`,
  `Papers.arxiv_2308_14778.conjAlKrcolourdegree_def`,
  `Papers.arxiv_2308_14778.conjAlKr_iff_colourDegree`,
  `Papers.arxiv_2308_14778.conjAlKr_asymptotic_iff_colourDegree`: equivalences of the
  Alon--Krivelevich conjecture, its cover-graph redux, and its colour-degree generalizations.
- `Papers.arxiv_2308_14778.alonKrivelevich_implies_colourDegree_paper_bound`,
  `Papers.arxiv_2308_14778.alonKrivelevich_implies_colourDegree`,
  `Papers.arxiv_2308_14778.alonKrivelevichAsymptoticWith_implies_colourDegree_ge`,
  `Papers.arxiv_2308_14778.alonKrivelevich_asymptotic_implies_colourDegree`,
  `Papers.arxiv_2308_14778.thm_alonKrivelevich_colourDegree`: the constant `C' = 2 * D₀` proof,
  the `(1 + o(1))` asymptotic implication (including inequality form), and combined Theorem 1.9.
- `Papers.arxiv_2308_14778.thm_coupon_upper`, `Papers.arxiv_2308_14778.thm_coupon_lower`,
  `Papers.arxiv_2308_14778.thm_coupon`: coupon-collector upper bound and KPV lower bound for
  bipartite correspondence-covers.
- `Papers.arxiv_2308_14778.prop_caka22`, `Papers.arxiv_2308_14778.exists_caka22_witness`:
  Cambie--Kang sufficiency result for `(2D², 2)` bipartite covers without common neighbors of a
  `B`-pair, together with its non-vacuity witness at `D = 1`.
- `Papers.arxiv_2308_14778.pairAuxGraph`, `Papers.arxiv_2308_14778.caka22_claim1`,
  `Papers.arxiv_2308_14778.caka22_claim2`, `Papers.arxiv_2308_14778.prop_caka22sharp`:
  auxiliary pair-neighborhood graph `H'(J)` and sharpness showing `2D²` cannot be lowered to
  `2D² - 1`.

## Source correspondence

Corresponds to `bihaxell.tex`:
- `conj:AlKr` and `conj1redux`: `conjAlKr_iff_redux`.
- `conj:AlKrcolourdegree` and colour-degree implication theorem: `conjAlKrcolourdegree_def`,
  `alonKrivelevich_implies_colourDegree_paper_bound`, `alonKrivelevich_implies_colourDegree`,
  `alonKrivelevichAsymptoticWith_implies_colourDegree`,
  `alonKrivelevichAsymptoticWith_implies_colourDegree_ge`,
  `alonKrivelevich_asymptotic_implies_colourDegree`, `thm_alonKrivelevich_colourDegree`,
  `conjAlKr_iff_colourDegree`, `conjAlKr_asymptotic_iff_colourDegree`.
- `thm:coupon`: `thm_coupon_upper`, `thm_coupon_lower`, `thm_coupon`.
- `prop:CaKa22`: `prop_caka22`, `exists_caka22_witness`.
- `prop:CaKa22sharp` and its two auxiliary claims: `pairAuxGraph`, `caka22UnitGraph`,
  `caka22_claim1`, `caka22CopiesGraph`, `caka22_claim2`, `prop_caka22sharp`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2308_14778

open SimpleGraph

section AlonKrivelevichEquivalences

universe u

/-- Equivalence of the Alon--Krivelevich conjecture and its bipartite list-cover redux
(`conj:AlKr` ↔ `conj1redux`). -/
theorem conjAlKr_iff_redux :
    AlonKrivelevichConjecture.{u} ↔ AlonKrivelevichReduxConjecture.{u} :=
  alonKrivelevichConjecture_iff_redux

/-- Definitional characterization of `conj:AlKrcolourdegree` via the canonical
`SimpleGraph.AlonKrivelevichColourDegreeConjecture` definition. -/
theorem conjAlKrcolourdegree_def :
    AlonKrivelevichColourDegreeConjecture.{u} =
      (∃ C : ℝ, 1 ≤ C ∧ AlonKrivelevichColourDegreeConjectureWith.{u} C) :=
  alonKrivelevichColourDegreeConjecture_def

private lemma one_le_logb_two {n : ℕ} (hn : 2 ≤ n) : (1 : ℝ) ≤ Real.logb 2 n := by
  rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
  exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hn)

private lemma exists_threshold_mul_logb_le_sqrt {C : ℝ} (hC : 0 < C) :
    ∃ D₀ : ℕ, 2 ≤ D₀ ∧ ∀ D : ℕ, D₀ ≤ D → C * Real.logb 2 D ≤ Real.sqrt D := by
  have hc : 0 < Real.log 2 / C := div_pos (Real.log_pos (by norm_num)) hC
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp
    ((isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).bound hc)
  refine ⟨max 2 ⌈X₀⌉₊, le_max_left _ _, fun D hD ↦ ?_⟩
  have hD2 : 2 ≤ D := (le_max_left _ _).trans hD
  have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast (by omega : 1 ≤ D)
  have hDX : X₀ ≤ (D : ℝ) :=
    (Nat.le_ceil X₀).trans (by exact_mod_cast (le_max_right _ _).trans hD)
  have hb := hX₀ (D : ℝ) hDX
  rw [Real.norm_of_nonneg (Real.log_nonneg hD1),
    Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _), ← Real.sqrt_eq_rpow] at hb
  rw [Real.logb, mul_div_assoc', div_le_iff₀ (Real.log_pos (by norm_num))]
  calc C * Real.log (D : ℝ)
      ≤ C * ((Real.log 2 / C) * Real.sqrt D) := mul_le_mul_of_nonneg_left hb hC.le
    _ = Real.sqrt D * Real.log 2 := by field_simp

private lemma hasIndepTransversal_of_minCoveredGraph_listChromaticNumber_le
    {V W : Type*} [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    {L : V → Set W} (hlist : H.IsListCoverGraph G L) {k : ℕ}
    (hcard : ∀ v : V, (L v).ncard = k)
    (hchi_le : (minCoveredGraph H L).listChromaticNumber ≤ k) :
    H.HasIndepTransversal L := by
  rw [(minCoveredGraph H L).listChromaticNumber_le_iff] at hchi_le
  obtain ⟨L₀, hne, hL₀, himp⟩ :=
    hlist.isListCoverGraph_minCoveredGraph.exists_maximalListCoverGraph_hasIndepTransversal_imp
  exact himp ((maximalListCoverGraph_hasIndepTransversal_iff_isListColorable hne).mpr
    (hchi_le L₀ fun v ↦ (hL₀ v).trans (hcard v) |>.ge))

/-- Faithful formalization of the constant-factor theorem: given `C ≥ 1` and
`AlonKrivelevichConjectureWith C`, choose `D₀ ≥ 2` with `C · log₂ D ≤ √D` for all `D ≥ D₀`,
set `C' = 2 * D₀` (satisfying `1 ≤ C'`, `2 * C² ≤ C'`, and `2 * C ≤ C'`), and deduce
`AlonKrivelevichColourDegreeConjectureWith C'`. -/
theorem alonKrivelevich_implies_colourDegree_paper_bound {C : ℝ} (hC : 1 ≤ C)
    (h : AlonKrivelevichConjectureWith.{u} C) :
    ∃ D₀ : ℕ, 2 ≤ D₀ ∧
      (∀ D : ℕ, D₀ ≤ D → C * Real.logb 2 D ≤ Real.sqrt D) ∧
      ∃ C' : ℝ, C' = 2 * (D₀ : ℝ) ∧ 1 ≤ C' ∧ 2 * C ^ 2 ≤ C' ∧ 2 * C ≤ C' ∧
        AlonKrivelevichColourDegreeConjectureWith.{u} C' := by
  classical
  obtain ⟨D₀, hD₀2, hD₀_bound⟩ := exists_threshold_mul_logb_le_sqrt (by linarith : 0 < C)
  have hlog_D₀ : (1 : ℝ) ≤ Real.logb 2 D₀ := one_le_logb_two hD₀2
  have hC_le_sqrt : C ≤ Real.sqrt D₀ := by
    have h1 := hD₀_bound D₀ le_rfl
    nlinarith
  have hCsq_le_D₀ : C ^ 2 ≤ (D₀ : ℝ) := by
    have hsq : C ^ 2 ≤ (Real.sqrt D₀) ^ 2 := by nlinarith [Real.sqrt_nonneg D₀]
    rwa [Real.sq_sqrt (by positivity)] at hsq
  let C' : ℝ := 2 * (D₀ : ℝ)
  have h2Csq : 2 * C ^ 2 ≤ C' := by dsimp [C']; linarith
  have h2C : 2 * C ≤ C' := by
    have : C ≤ C ^ 2 := by nlinarith
    linarith
  have h1C' : 1 ≤ C' := by linarith
  refine ⟨D₀, hD₀2, hD₀_bound, C', rfl, h1C', h2Csq, h2C, ?_⟩
  rw [alonKrivelevichColourDegreeConjectureWith_iff]
  intro D hD V W _ _ G H _ A_G B_G A_H B_H L hbip hlist hmax hcard
  let k : ℕ := ⌈C' * Real.logb 2 D⌉₊
  have hlogD : (1 : ℝ) ≤ Real.logb 2 D := one_le_logb_two hD
  by_cases hD_le : D ≤ D₀
  · refine hasIndepTransversal_of_isCoverGraph_two_mul_maxDegree_le hbip.isCoverGraph fun v ↦ ?_
    rw [hmax, hcard v]
    have hle_real : ((2 * D : ℕ) : ℝ) ≤ (⌈C' * Real.logb 2 D⌉₊ : ℝ) := by
      have h2D : ((2 * D : ℕ) : ℝ) ≤ C' := by
        dsimp [C']
        exact_mod_cast (show 2 * D ≤ 2 * D₀ by omega)
      have hC'log : C' ≤ C' * Real.logb 2 D := by nlinarith
      exact h2D.trans (hC'log.trans (Nat.le_ceil _))
    exact Nat.cast_le.mp hle_real
  · have hD₀_lt : D₀ < D := Nat.lt_of_not_ge hD_le
    cases nonempty_fintype V
    let G' := minCoveredGraph H L
    have hbip' := hbip.isBipartiteCoverGraph_minCoveredGraph
    have hG'bip : G'.IsBipartite := (isBipartiteCoverGraph_iff.mp hbip').2.1.isBipartite
    have hD_le_G' : D ≤ G'.maxDegree :=
      hmax ▸ hlist.isCorrespondenceCoverGraph.maxDegree_le_minCoveredGraph_maxDegree
    have hG'Δ : 2 ≤ G'.maxDegree := hD.trans hD_le_G'
    have hD₀_le_G' : D₀ ≤ G'.maxDegree := hD₀_lt.le.trans hD_le_G'
    have hG'max : G'.maxDegree ≤ k * D :=
      minCoveredGraph_maxDegree_le hlist.isCoverGraph.isPartitionMap
        (fun v ↦ (hcard v).le) hmax.le
    have hsqrt_G' : C * Real.logb 2 G'.maxDegree ≤ Real.sqrt G'.maxDegree :=
      hD₀_bound G'.maxDegree hD₀_le_G'
    have hk_ge : C * Real.logb 2 G'.maxDegree ≤ (k : ℝ) := by
      by_contra hlt
      push Not at hlt
      have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
      have hΔ_pos : (0 : ℝ) < (G'.maxDegree : ℝ) := by
        exact_mod_cast (by omega : 0 < G'.maxDegree)
      have hΔ_lt : (G'.maxDegree : ℝ) < Real.sqrt G'.maxDegree * (D : ℝ) := by
        have h1 : (G'.maxDegree : ℝ) ≤ (k : ℝ) * (D : ℝ) := by exact_mod_cast hG'max
        have h2 : (k : ℝ) * (D : ℝ) < (C * Real.logb 2 G'.maxDegree) * (D : ℝ) :=
          mul_lt_mul_of_pos_right hlt hD_pos
        have h3 : (C * Real.logb 2 G'.maxDegree) * (D : ℝ) ≤ Real.sqrt G'.maxDegree * (D : ℝ) :=
          mul_le_mul_of_nonneg_right hsqrt_G' hD_pos.le
        linarith
      have hsqrt_pos : 0 < Real.sqrt G'.maxDegree := Real.sqrt_pos.mpr hΔ_pos
      have hsqrt_lt_D : Real.sqrt G'.maxDegree < (D : ℝ) := by
        have hsq : Real.sqrt G'.maxDegree * Real.sqrt G'.maxDegree = (G'.maxDegree : ℝ) :=
          Real.mul_self_sqrt hΔ_pos.le
        nlinarith
      have hlog_sqrt : Real.logb 2 (Real.sqrt G'.maxDegree) ≤ Real.logb 2 D :=
        Real.logb_le_logb_of_le (by norm_num) hsqrt_pos hsqrt_lt_D.le
      have hlog_half : Real.logb 2 (Real.sqrt G'.maxDegree) =
          (1 / 2 : ℝ) * Real.logb 2 G'.maxDegree := by
        rw [Real.sqrt_eq_rpow, Real.logb_rpow_eq_mul_logb_of_pos hΔ_pos]
      have hlog_G' : (1 : ℝ) ≤ Real.logb 2 G'.maxDegree := one_le_logb_two hG'Δ
      have hfinal : C * Real.logb 2 G'.maxDegree ≤ (k : ℝ) := by
        calc C * Real.logb 2 G'.maxDegree
            = (2 * C) * ((1 / 2 : ℝ) * Real.logb 2 G'.maxDegree) := by ring
          _ ≤ C' * ((1 / 2 : ℝ) * Real.logb 2 G'.maxDegree) :=
              mul_le_mul_of_nonneg_right h2C (by positivity)
          _ = C' * Real.logb 2 (Real.sqrt G'.maxDegree) := by rw [hlog_half]
          _ ≤ C' * Real.logb 2 D := mul_le_mul_of_nonneg_left hlog_sqrt (by linarith)
          _ ≤ (k : ℝ) := Nat.le_ceil _
      linarith
    have hchi : (G'.listChromaticNumber : ℝ) ≤ C * Real.logb 2 G'.maxDegree :=
      (alonKrivelevichConjectureWith_iff.mp h) G' hG'bip hG'Δ
    exact hasIndepTransversal_of_minCoveredGraph_listChromaticNumber_le hlist hcard
      (Nat.cast_le.mp (hchi.trans hk_ge))

/-- If Conjecture `conj:AlKr` holds for some constant `C ≥ 1`, then Conjecture
`conj:AlKrcolourdegree` holds for some constant `C' ≥ 1`. -/
theorem alonKrivelevich_implies_colourDegree :
    AlonKrivelevichConjecture.{u} → AlonKrivelevichColourDegreeConjecture.{u} := by
  intro h
  rw [alonKrivelevichConjecture_iff] at h
  rw [alonKrivelevichColourDegreeConjecture_iff]
  rcases h with ⟨C, hC, h⟩
  obtain ⟨_, _, _, C', _, hC'1, _, _, hCD⟩ :=
    alonKrivelevich_implies_colourDegree_paper_bound hC h
  exact ⟨C', hC'1, hCD⟩

private lemma exists_threshold_one_add_mul_logb_le_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ D₀ : ℕ, 2 ≤ D₀ ∧ ∀ D : ℕ, D₀ ≤ D → (1 + ε) * Real.logb 2 D ≤ (D : ℝ) ^ ε := by
  have hc : 0 < Real.log 2 / (1 + ε) := div_pos (Real.log_pos (by norm_num)) (by linarith)
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp ((isLittleO_log_rpow_atTop hε).bound hc)
  refine ⟨max 2 ⌈X₀⌉₊, le_max_left _ _, fun D hD ↦ ?_⟩
  have hD2 : 2 ≤ D := (le_max_left _ _).trans hD
  have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast (by omega : 1 ≤ D)
  have hDX : X₀ ≤ (D : ℝ) :=
    (Nat.le_ceil X₀).trans (by exact_mod_cast (le_max_right _ _).trans hD)
  have hb := hX₀ (D : ℝ) hDX
  rw [Real.norm_of_nonneg (Real.log_nonneg hD1),
    Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)] at hb
  rw [Real.logb, mul_div_assoc', div_le_iff₀ (Real.log_pos (by norm_num))]
  calc (1 + ε) * Real.log (D : ℝ)
      ≤ (1 + ε) * ((Real.log 2 / (1 + ε)) * (D : ℝ) ^ ε) :=
        mul_le_mul_of_nonneg_left hb (by linarith)
    _ = (D : ℝ) ^ ε * Real.log 2 := by field_simp

/-- Inequality form of the asymptotic step (`bihaxell.tex`, Section 1): for any `0 < ε < 1`
and `2 ≤ Δ₀`, if `AlonKrivelevichAsymptoticWith ε Δ₀` holds, then there exists `D₀ ≥ 2` such
that for all `D ≥ D₀` and `k : ℕ` with `((1 + ε) / (1 - ε)) * Real.logb 2 D ≤ (k : ℝ)`,
every `k`-fold bipartite list-cover graph of maximum degree `D` admits an independent
transversal. -/
theorem alonKrivelevichAsymptoticWith_implies_colourDegree_ge {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) {Δ₀ : ℕ} (hΔ₀2 : 2 ≤ Δ₀)
    (hAsym : AlonKrivelevichAsymptoticWith.{u} ε Δ₀) :
    ∃ D₀ : ℕ, 2 ≤ D₀ ∧
      ∀ D k : ℕ, D₀ ≤ D → ((1 + ε) / (1 - ε)) * Real.logb 2 D ≤ (k : ℝ) →
        ∀ {V W : Type u} [Finite V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
          [DecidableRel H.Adj] {A_G B_G : Set V} {A_H B_H : Set W} {L : V → Set W},
          H.IsBipartiteCoverGraph G A_G B_G A_H B_H L → H.IsListCoverGraph G L →
          H.maxDegree = D → (∀ v : V, (L v).ncard = k) → H.HasIndepTransversal L := by
  classical
  obtain ⟨X₀, _, hX₀_bound⟩ := exists_threshold_one_add_mul_logb_le_rpow hε0
  refine ⟨max Δ₀ X₀, le_trans hΔ₀2 (le_max_left _ _),
    fun D k hD hk_lower V W _ _ G H _ A_G B_G A_H B_H L hbip hlist hmax hcard ↦ ?_⟩
  cases nonempty_fintype V
  have hDΔ₀ : Δ₀ ≤ D := (le_max_left _ _).trans hD
  have hDX₀ : X₀ ≤ D := (le_max_right _ _).trans hD
  let G' := minCoveredGraph H L
  have hG'bip : G'.IsBipartite :=
    (isBipartiteCoverGraph_iff.mp hbip.isBipartiteCoverGraph_minCoveredGraph).2.1.isBipartite
  have hD_le : D ≤ G'.maxDegree :=
    hmax ▸ hlist.isCorrespondenceCoverGraph.maxDegree_le_minCoveredGraph_maxDegree
  have hG'Δ : Δ₀ ≤ G'.maxDegree := hDΔ₀.trans hD_le
  have hG'X : X₀ ≤ G'.maxDegree := hDX₀.trans hD_le
  have hG'max : G'.maxDegree ≤ k * D :=
    minCoveredGraph_maxDegree_le hlist.isCoverGraph.isPartitionMap
      (fun v ↦ (hcard v).le) hmax.le
  have hrpow_G' : (1 + ε) * Real.logb 2 G'.maxDegree ≤ (G'.maxDegree : ℝ) ^ ε :=
    hX₀_bound G'.maxDegree hG'X
  have hk_ge : (1 + ε) * Real.logb 2 G'.maxDegree ≤ (k : ℝ) := by
    by_contra hlt
    push Not at hlt
    have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
    have hΔ_pos : (0 : ℝ) < (G'.maxDegree : ℝ) := by exact_mod_cast (by omega : 0 < G'.maxDegree)
    have hΔ_lt : (G'.maxDegree : ℝ) < (G'.maxDegree : ℝ) ^ ε * (D : ℝ) := by
      have h1 : (G'.maxDegree : ℝ) ≤ (k : ℝ) * (D : ℝ) := by exact_mod_cast hG'max
      have h2 : (k : ℝ) * (D : ℝ) < ((1 + ε) * Real.logb 2 G'.maxDegree) * (D : ℝ) :=
        mul_lt_mul_of_pos_right hlt hD_pos
      have h3 : ((1 + ε) * Real.logb 2 G'.maxDegree) * (D : ℝ) ≤
          (G'.maxDegree : ℝ) ^ ε * (D : ℝ) :=
        mul_le_mul_of_nonneg_right hrpow_G' hD_pos.le
      linarith
    have hsplit : (G'.maxDegree : ℝ) ^ (1 - ε) * (G'.maxDegree : ℝ) ^ ε =
        (G'.maxDegree : ℝ) := by
      rw [← Real.rpow_add hΔ_pos]
      simp
    have hrpow_pos : 0 < (G'.maxDegree : ℝ) ^ ε := Real.rpow_pos_of_pos hΔ_pos ε
    have h1me_lt_D : (G'.maxDegree : ℝ) ^ (1 - ε) < (D : ℝ) := by
      nlinarith
    have h1me_pos : 0 < (G'.maxDegree : ℝ) ^ (1 - ε) := Real.rpow_pos_of_pos hΔ_pos (1 - ε)
    have hlog_le : Real.logb 2 ((G'.maxDegree : ℝ) ^ (1 - ε)) ≤ Real.logb 2 D :=
      Real.logb_le_logb_of_le (by norm_num) h1me_pos h1me_lt_D.le
    rw [Real.logb_rpow_eq_mul_logb_of_pos hΔ_pos] at hlog_le
    have hcoeff : 0 < (1 + ε) / (1 - ε) := div_pos (by linarith) (by linarith)
    have hfinal : (1 + ε) * Real.logb 2 G'.maxDegree ≤ (k : ℝ) := by
      calc (1 + ε) * Real.logb 2 G'.maxDegree
          = ((1 + ε) / (1 - ε)) * ((1 - ε) * Real.logb 2 G'.maxDegree) := by
            field_simp
        _ ≤ ((1 + ε) / (1 - ε)) * Real.logb 2 D :=
            mul_le_mul_of_nonneg_left hlog_le hcoeff.le
        _ ≤ (k : ℝ) := hk_lower
    linarith
  have hchi : (G'.listChromaticNumber : ℝ) ≤ (1 + ε) * Real.logb 2 G'.maxDegree :=
    (alonKrivelevichAsymptoticWith_iff.mp hAsym) G' hG'bip hG'Δ
  exact hasIndepTransversal_of_minCoveredGraph_listChromaticNumber_le hlist hcard
    (Nat.cast_le.mp (hchi.trans hk_ge))

/-- Faithful asymptotic step: for any `0 < ε < 1`, if
`AlonKrivelevichAsymptoticWith ε Δ₀` holds, then for sufficiently large `D₀ ≥ Δ₀` every bipartite
list-cover graph of maximum degree `D ≥ D₀` and part size `⌈((1 + ε) / (1 - ε)) * log₂ D⌉₊`
admits an independent transversal. -/
theorem alonKrivelevichAsymptoticWith_implies_colourDegree {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {Δ₀ : ℕ} (hΔ₀2 : 2 ≤ Δ₀) (hAsym : AlonKrivelevichAsymptoticWith.{u} ε Δ₀) :
    ∃ D₀ : ℕ, 2 ≤ D₀ ∧
      ∀ D : ℕ, D₀ ≤ D →
        ∀ {V W : Type u} [Finite V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
          [DecidableRel H.Adj] {A_G B_G : Set V} {A_H B_H : Set W} {L : V → Set W},
          H.IsBipartiteCoverGraph G A_G B_G A_H B_H L → H.IsListCoverGraph G L →
          H.maxDegree = D →
          (∀ v : V, (L v).ncard = ⌈((1 + ε) / (1 - ε)) * Real.logb 2 D⌉₊) →
          H.HasIndepTransversal L := by
  obtain ⟨D₀, hD₀2, hge⟩ :=
    alonKrivelevichAsymptoticWith_implies_colourDegree_ge hε0 hε1 hΔ₀2 hAsym
  exact ⟨D₀, hD₀2, fun D hD ↦ hge D _ hD (Nat.le_ceil _)⟩

/-- The `1 + o(1)` asymptotic implication: `AlonKrivelevichAsymptoticConjecture` implies
`AlonKrivelevichColourDegreeAsymptoticConjecture`. -/
theorem alonKrivelevich_asymptotic_implies_colourDegree :
    AlonKrivelevichAsymptoticConjecture.{u} →
      AlonKrivelevichColourDegreeAsymptoticConjecture.{u} := by
  intro h
  rw [alonKrivelevichAsymptoticConjecture_iff] at h
  rw [alonKrivelevichColourDegreeAsymptoticConjecture_iff]
  intro ε' hε'
  let ε : ℝ := ε' / (2 + ε')
  have hε0 : 0 < ε := div_pos hε' (by linarith)
  have hε1 : ε < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hratio : (1 + ε) / (1 - ε) = 1 + ε' := by dsimp [ε]; field_simp; ring
  obtain ⟨Δ₀, hΔ₀2, hAsym⟩ := h ε hε0
  obtain ⟨D₀, hD₀2, hCD⟩ := alonKrivelevichAsymptoticWith_implies_colourDegree hε0 hε1 hΔ₀2 hAsym
  refine ⟨D₀, hD₀2, alonKrivelevichColourDegreeAsymptoticWith_iff.mpr
    fun D hD V W _ _ G H _ A_G B_G A_H B_H L hbip hlist hmax hcard ↦ ?_⟩
  refine hCD D hD hbip hlist hmax fun v ↦ ?_
  rw [hratio]
  exact hcard v

/-- Combined Theorem 1.9 (`bihaxell.tex`, Section 1): if `AlonKrivelevichConjecture` holds
for some constant `C ≥ 1`, then `AlonKrivelevichColourDegreeConjecture` holds for some
constant `C' ≥ 1`; and the same implication holds when `C` and `C'` are replaced by
`1 + o(1)`. -/
theorem thm_alonKrivelevich_colourDegree :
    (∀ C : ℝ, 1 ≤ C → AlonKrivelevichConjectureWith.{u} C →
      ∃ C' : ℝ, 1 ≤ C' ∧ AlonKrivelevichColourDegreeConjectureWith.{u} C') ∧
    (AlonKrivelevichAsymptoticConjecture.{u} →
      AlonKrivelevichColourDegreeAsymptoticConjecture.{u}) :=
  ⟨fun _ hC h ↦
      let ⟨_, _, _, C', _, hC'1, _, _, hCD⟩ :=
        alonKrivelevich_implies_colourDegree_paper_bound hC h
      ⟨C', hC'1, hCD⟩,
    alonKrivelevich_asymptotic_implies_colourDegree⟩

/-- Equivalence of the Alon--Krivelevich conjecture and its colour-degree generalization. -/
theorem conjAlKr_iff_colourDegree :
    AlonKrivelevichConjecture.{u} ↔ AlonKrivelevichColourDegreeConjecture.{u} :=
  alonKrivelevichConjecture_iff_colourDegree

/-- Equivalence of the asymptotic Alon--Krivelevich conjecture and its asymptotic
colour-degree generalization. -/
theorem conjAlKr_asymptotic_iff_colourDegree :
    AlonKrivelevichAsymptoticConjecture.{u} ↔
      AlonKrivelevichColourDegreeAsymptoticConjecture.{u} :=
  alonKrivelevichAsymptoticConjecture_iff_colourDegree

end AlonKrivelevichEquivalences

section CorrespondenceAndPairRight

/-- Upper bound of `thm:coupon` (`CaKa22`): for any `ε > 0` and all sufficiently large `D`,
every `⌈(1 + ε) * D / log D⌉`-fold bipartite correspondence-cover graph of maximum degree at
most `D` admits an independent transversal. -/
theorem thm_coupon_upper (ε : ℝ) (hε : 0 < ε) :
    ∃ D₀ : ℕ, 2 ≤ D₀ ∧ ∀ D : ℕ, D₀ ≤ D →
      ∀ {V W : Type*} [Finite V] [Fintype W]
        {H : SimpleGraph W} [DecidableRel H.Adj] {G : SimpleGraph V}
        {A_G B_G : Set V} {A_H B_H : Set W} {L : V → Set W},
        H.IsBipartiteCoverGraph G A_G B_G A_H B_H L →
        H.IsCorrespondenceCoverGraph G L →
        (∀ v : V, (L v).ncard = ⌈(1 + ε) * (D : ℝ) / Real.log (D : ℝ)⌉₊) →
        H.maxDegree ≤ D →
        H.HasIndepTransversal L :=
  exists_threshold_forall_hasIndepTransversal_of_bipartiteCorrespondenceCover ε hε

/-- Lower bound of `thm:coupon` (`KPV05`/`CaKa22`): for any `0 < ε < 1 / 2` and all sufficiently
large `D`, there exists a `⌈(1 / 2 - ε) * D / log D⌉`-fold bipartite correspondence-cover graph
of maximum degree `D` admitting no independent transversal. -/
theorem thm_coupon_lower (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    ∃ D₀ : ℕ, 2 ≤ D₀ ∧ ∀ D : ℕ, D₀ ≤ D →
      ∃ (V W : Type*) (_ : Fintype V) (_ : Fintype W)
        (G : SimpleGraph V) (H : SimpleGraph W) (_ : DecidableRel H.Adj)
        (A_G B_G : Set V) (A_H B_H : Set W) (L : V → Set W),
        H.IsBipartiteCoverGraph G A_G B_G A_H B_H L ∧
        H.IsCorrespondenceCoverGraph G L ∧
        H.maxDegree = D ∧
        (∀ v : V, (L v).ncard = ⌈(1 / 2 - ε) * (D : ℝ) / Real.log (D : ℝ)⌉₊) ∧
        ¬ H.HasIndepTransversal L :=
  exists_threshold_exists_bipartiteCorrespondenceCover_not_hasIndepTransversal ε hε0 hε1

/-- Combined `thm:coupon` (`CaKa22`): upper and lower thresholds for bipartite
correspondence-cover graphs. -/
theorem thm_coupon (ε : ℝ) (hε : 0 < ε) :
    (∃ D₀ : ℕ, 2 ≤ D₀ ∧ ∀ D : ℕ, D₀ ≤ D →
      ∀ {V W : Type*} [Finite V] [Fintype W]
        {H : SimpleGraph W} [DecidableRel H.Adj] {G : SimpleGraph V}
        {A_G B_G : Set V} {A_H B_H : Set W} {L : V → Set W},
        H.IsBipartiteCoverGraph G A_G B_G A_H B_H L →
        H.IsCorrespondenceCoverGraph G L →
        (∀ v : V, (L v).ncard = ⌈(1 + ε) * (D : ℝ) / Real.log (D : ℝ)⌉₊) →
        H.maxDegree ≤ D →
        H.HasIndepTransversal L) ∧
    (ε < 1 / 2 → ∃ D₀ : ℕ, 2 ≤ D₀ ∧ ∀ D : ℕ, D₀ ≤ D →
      ∃ (V W : Type*) (_ : Fintype V) (_ : Fintype W)
        (G : SimpleGraph V) (H : SimpleGraph W) (_ : DecidableRel H.Adj)
        (A_G B_G : Set V) (A_H B_H : Set W) (L : V → Set W),
        H.IsBipartiteCoverGraph G A_G B_G A_H B_H L ∧
        H.IsCorrespondenceCoverGraph G L ∧
        H.maxDegree = D ∧
        (∀ v : V, (L v).ncard = ⌈(1 / 2 - ε) * (D : ℝ) / Real.log (D : ℝ)⌉₊) ∧
        ¬ H.HasIndepTransversal L) :=
  ⟨thm_coupon_upper ε hε, fun hε1 ↦ thm_coupon_lower ε hε hε1⟩

/-- Asymmetric common-neighbor-free bipartite-cover bound (`prop:CaKa22`): for integers
`k_A = 2 * D ^ 2`, `k_B = 2`, and `D : ℕ`, any bipartite-cover `H = H(A, B, G, L)` of maximum
degree at most `D` (in particular, `D`, generalizing `D ≥ 1`) with `|L v| ≥ k_A` for `v ∈ A_G`,
`|L w| = k_B` for `w ∈ B_G`, and no vertex of `A_H` adjacent to both vertices of `L w` for any
`w ∈ B_G` admits an independent transversal. -/
theorem prop_caka22 {V W : Type*} [Finite V] [Fintype W]
    {H : SimpleGraph W} [DecidableRel H.Adj] {G : SimpleGraph V}
    {A_G B_G : Set V} {A_H B_H : Set W} {L : V → Set W}
    (hcov : H.IsBipartiteCoverGraph G A_G B_G A_H B_H L)
    {k_A k_B D : ℕ} (hkA : k_A = 2 * D ^ 2) (hkB : k_B = 2)
    (hmax : H.maxDegree ≤ D)
    (hA : ∀ v ∈ A_G, k_A ≤ (L v).ncard) (hB : ∀ w ∈ B_G, (L w).ncard = k_B)
    (hnocommon : ∀ w ∈ B_G, ∀ a ∈ A_H, ¬ ∀ y ∈ L w, H.Adj a y) :
    H.HasIndepTransversal L :=
  hcov.hasIndepTransversal_of_pair_right (fun x ↦ (H.degree_le_maxDegree x).trans hmax)
    (fun v hv ↦ hkA ▸ hA v hv) (fun w hw ↦ hkB ▸ hB w hw) hnocommon

/-- Non-vacuity witness instantiating `prop_caka22` (`prop:CaKa22`) at `D = 1` (`k_A = 2`,
`k_B = 2`) on a `1`-regular bipartite-cover graph over `K_2` with no common neighbor in
`A_H` for any `B`-part. -/
theorem exists_caka22_witness :
    ∃ (V W : Type) (_ : Finite V) (_ : Fintype W)
      (H : SimpleGraph W) (_ : DecidableRel H.Adj) (G : SimpleGraph V)
      (A_G B_G : Set V) (A_H B_H : Set W) (L : V → Set W),
      H.IsBipartiteCoverGraph G A_G B_G A_H B_H L ∧
        H.maxDegree = 1 ∧
        (∀ v ∈ A_G, 2 * 1 ^ 2 ≤ (L v).ncard) ∧
        (∀ w ∈ B_G, (L w).ncard = 2) ∧
        (∀ w ∈ B_G, ∀ a ∈ A_H, ¬ ∀ y ∈ L w, H.Adj a y) ∧
        H.HasIndepTransversal L := by
  let G : SimpleGraph Bool := SimpleGraph.mk (fun a b ↦ a ≠ b) ⟨fun _ _ h ↦ h.symm⟩
    ⟨fun _ h ↦ h rfl⟩
  let H : SimpleGraph (Bool × Fin 2) :=
    SimpleGraph.mk (fun p q ↦ p.1 ≠ q.1 ∧ p.2 = q.2) ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
      ⟨fun _ h ↦ h.1 rfl⟩
  let A_G : Set Bool := {false}
  let B_G : Set Bool := {true}
  let A_H : Set (Bool × Fin 2) := {p | p.1 = false}
  let B_H : Set (Bool × Fin 2) := {p | p.1 = true}
  let L : Bool → Set (Bool × Fin 2) := fun b ↦ {p | p.1 = b}
  have hcov : H.IsBipartiteCoverGraph G A_G B_G A_H B_H L := by
    rw [isBipartiteCoverGraph_iff, isCoverGraph_iff, isPartitionMap_iff]
    refine ⟨⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro a b hab
      rw [Set.disjoint_left]
      intro p ha hb
      exact hab (ha.symm.trans hb)
    · intro b
      exact ⟨(b, 0), rfl⟩
    · ext p
      simp [L]
    · intro u v huv x hx y hy hadj
      exact huv (hx ▸ hy ▸ hadj.1)
    · refine ⟨by simp [A_G, B_G], ?_⟩
      intro u v huv
      cases u <;> cases v <;> simp_all [G, A_G, B_G]
    · ext b
      cases b <;> simp [A_G, B_G]
    · refine ⟨Set.disjoint_left.mpr fun p h1 h2 ↦ Bool.false_ne_true (h1.symm.trans h2), ?_⟩
      intro p q hadj
      rcases p with ⟨⟨_ | _⟩, _⟩ <;> rcases q with ⟨⟨_ | _⟩, _⟩ <;> simp_all [H, A_H, B_H]
    · ext p
      cases p.1 <;> simp [A_H, B_H]
    · intro v hv p hp
      rw [Set.mem_singleton_iff.mp hv] at hp
      exact hp
    · intro w hw p hp
      rw [Set.mem_singleton_iff.mp hw] at hp
      exact hp
  have hcard : ∀ b : Bool, (L b).ncard = 2 := by
    intro b
    have hfin : (Set.toFinite (L b)).toFinset =
        Finset.univ.map ⟨fun i : Fin 2 ↦ (b, i), fun i j hij ↦ by simpa using hij⟩ := by
      ext p
      simp only [Set.Finite.mem_toFinset, Finset.mem_map, Finset.mem_univ, true_and, L,
        Set.mem_ofPred_eq]
      exact ⟨fun h ↦ ⟨p.2, Prod.ext h.symm rfl⟩, fun ⟨i, hi⟩ ↦ by subst hi; rfl⟩
    rw [Set.ncard_eq_toFinset_card (L b) (Set.toFinite (L b)), hfin, Finset.card_map,
      Finset.card_univ, Fintype.card_fin]
  have hmax : H.maxDegree = 1 := by
    have hdeg : ∀ p : Bool × Fin 2, H.degree p = 1 := by
      intro ⟨b, i⟩
      have hnf : H.neighborFinset (b, i) = {(!b, i)} := by
        ext ⟨b', i'⟩
        rw [mem_neighborFinset, Finset.mem_singleton]
        change (b ≠ b' ∧ i = i') ↔ (b', i') = (!b, i)
        cases b <;> cases b' <;> simp [eq_comm]
      rw [← card_neighborFinset_eq_degree, hnf, Finset.card_singleton]
    refine le_antisymm (H.maxDegree_le_of_forall_degree_le 1 fun p ↦ (hdeg p).le) ?_
    calc 1 = H.degree (false, 0) := (hdeg (false, 0)).symm
      _ ≤ H.maxDegree := H.degree_le_maxDegree (false, 0)
  have hA : ∀ v ∈ A_G, 2 * 1 ^ 2 ≤ (L v).ncard := fun v _ ↦ by
    rw [hcard v]
    decide
  have hB : ∀ w ∈ B_G, (L w).ncard = 2 := fun w _ ↦ hcard w
  have hnocommon : ∀ w ∈ B_G, ∀ a ∈ A_H, ¬ ∀ y ∈ L w, H.Adj a y := by
    intro w hw a _ hforall
    have hw' : w = true := Set.mem_singleton_iff.mp hw
    subst hw'
    have h0 : H.Adj a (true, 0) := hforall (true, 0) rfl
    have h1 : H.Adj a (true, 1) := hforall (true, 1) rfl
    exact absurd (h0.2.symm.trans h1.2) (by decide)
  have hIT : H.HasIndepTransversal L :=
    prop_caka22 hcov (D := 1) rfl rfl hmax.le hA hB hnocommon
  exact ⟨Bool, Bool × Fin 2, inferInstance, inferInstance, H, inferInstance, G,
    A_G, B_G, A_H, B_H, L, hcov, hmax, hA, hB, hnocommon, hIT⟩

end CorrespondenceAndPairRight

section AsymmetricSharpness

/-- Auxiliary graph `H'(J)` on the vertex subset `A` of a bipartite graph `H` whose `B`-side is
partitioned into designated pairs `pair : ι_B → W × W`: distinct vertices `z, w ∈ A` are
adjacent iff some pair `(x, y)` connects one to `x` and the other to `y`. -/
def pairAuxGraph {W ι_B : Type*} (H : SimpleGraph W) (A : Set W)
    (pair : ι_B → W × W) : SimpleGraph A :=
  SimpleGraph.mk
    (fun z w ↦ z ≠ w ∧ ∃ b : ι_B,
      (H.Adj z.1 (pair b).1 ∧ H.Adj w.1 (pair b).2) ∨
      (H.Adj z.1 (pair b).2 ∧ H.Adj w.1 (pair b).1))
    ⟨by rintro z w ⟨hne, b, h | h⟩
        · exact ⟨hne.symm, b, Or.inr ⟨h.2, h.1⟩⟩
        · exact ⟨hne.symm, b, Or.inl ⟨h.2, h.1⟩⟩⟩
    ⟨by rintro z ⟨hne, _⟩; exact hne rfl⟩

/-- Definitional expansion of `pairAuxGraph`. -/
lemma pairAuxGraph_def {W ι_B : Type*} (H : SimpleGraph W) (A : Set W)
    (pair : ι_B → W × W) :
    pairAuxGraph H A pair =
      SimpleGraph.mk
        (fun z w ↦ z ≠ w ∧ ∃ b : ι_B,
          (H.Adj z.1 (pair b).1 ∧ H.Adj w.1 (pair b).2) ∨
          (H.Adj z.1 (pair b).2 ∧ H.Adj w.1 (pair b).1))
        ⟨by rintro z w ⟨hne, b, h | h⟩
            · exact ⟨hne.symm, b, Or.inr ⟨h.2, h.1⟩⟩
            · exact ⟨hne.symm, b, Or.inl ⟨h.2, h.1⟩⟩⟩
        ⟨by rintro z ⟨hne, _⟩; exact hne rfl⟩ := by
  unfold pairAuxGraph
  rfl

/-- Adjacency characterization for `pairAuxGraph`. -/
@[simp, grind =]
theorem pairAuxGraph_adj {W ι_B : Type*} {H : SimpleGraph W} {A : Set W}
    {pair : ι_B → W × W} {z w : A} :
    (pairAuxGraph H A pair).Adj z w ↔
      z ≠ w ∧ ∃ b : ι_B,
        (H.Adj z.1 (pair b).1 ∧ H.Adj w.1 (pair b).2) ∨
        (H.Adj z.1 (pair b).2 ∧ H.Adj w.1 (pair b).1) := by
  unfold pairAuxGraph
  rfl

/-- Explicit `D`-regular bipartite unit graph `J` on vertex type
`Fin 2 × (Fin D × Fin D) ⊕ (Fin D × Fin D) × Fin 2`.
- Left vertices `.inl (0, (i, r))` form `A_i` and `.inl (1, (j, s))` form `C_j`.
- Right vertices `.inr ((i, j), 0)` and `.inr ((i, j), 1)` form pair `B_{ij} = (x_i, y_j)`. -/
def caka22UnitGraph (D : ℕ) :
    SimpleGraph (Fin 2 × (Fin D × Fin D) ⊕ (Fin D × Fin D) × Fin 2) :=
  SimpleGraph.mk
    (fun u v ↦ match u, v with
      | .inl (s, (k, _)), .inr ((i, j), b) =>
        (s = 0 ∧ b = 0 ∧ k = i) ∨ (s = 1 ∧ b = 1 ∧ k = j)
      | .inr ((i, j), b), .inl (s, (k, _)) =>
        (s = 0 ∧ b = 0 ∧ k = i) ∨ (s = 1 ∧ b = 1 ∧ k = j)
      | _, _ => False)
    ⟨by rintro (⟨s, k, r⟩ | ⟨⟨i, j⟩, b⟩) (⟨s', k', r'⟩ | ⟨⟨i', j'⟩, b'⟩) h <;> exact h⟩
    ⟨by rintro (⟨s, k, r⟩ | ⟨⟨i, j⟩, b⟩) h <;> exact h⟩

/-- Definitional expansion of `caka22UnitGraph`. -/
lemma caka22UnitGraph_def (D : ℕ) :
    caka22UnitGraph D =
      SimpleGraph.mk
        (fun u v ↦ match u, v with
          | .inl (s, (k, _)), .inr ((i, j), b) =>
            (s = 0 ∧ b = 0 ∧ k = i) ∨ (s = 1 ∧ b = 1 ∧ k = j)
          | .inr ((i, j), b), .inl (s, (k, _)) =>
            (s = 0 ∧ b = 0 ∧ k = i) ∨ (s = 1 ∧ b = 1 ∧ k = j)
          | _, _ => False)
        ⟨by rintro (⟨s, k, r⟩ | ⟨⟨i, j⟩, b⟩) (⟨s', k', r'⟩ | ⟨⟨i', j'⟩, b'⟩) h <;> exact h⟩
        ⟨by rintro (⟨s, k, r⟩ | ⟨⟨i, j⟩, b⟩) h <;> exact h⟩ := by
  unfold caka22UnitGraph
  rfl

/-- Adjacency characterization for `caka22UnitGraph`. -/
@[simp, grind =]
theorem caka22UnitGraph_adj {D : ℕ}
    {u v : Fin 2 × (Fin D × Fin D) ⊕ (Fin D × Fin D) × Fin 2} :
    (caka22UnitGraph D).Adj u v ↔
      match u, v with
      | .inl (s, (k, _)), .inr ((i, j), b) =>
        (s = 0 ∧ b = 0 ∧ k = i) ∨ (s = 1 ∧ b = 1 ∧ k = j)
      | .inr ((i, j), b), .inl (s, (k, _)) =>
        (s = 0 ∧ b = 0 ∧ k = i) ∨ (s = 1 ∧ b = 1 ∧ k = j)
      | _, _ => False := by
  unfold caka22UnitGraph
  rfl

/-- Decidable adjacency instance for `caka22UnitGraph`. -/
instance instDecidableRelAdjCaka22UnitGraph (D : ℕ) :
    DecidableRel (caka22UnitGraph D).Adj
  | .inl (s, (k, r)), .inr ((i, j), b) =>
    decidable_of_iff' _ (@caka22UnitGraph_adj D (.inl (s, (k, r))) (.inr ((i, j), b)))
  | .inr ((i, j), b), .inl (s, (k, r)) =>
    decidable_of_iff' _ (@caka22UnitGraph_adj D (.inr ((i, j), b)) (.inl (s, (k, r))))
  | .inl u, .inl v => decidable_of_iff' _ (@caka22UnitGraph_adj D (.inl u) (.inl v))
  | .inr u, .inr v => decidable_of_iff' _ (@caka22UnitGraph_adj D (.inr u) (.inr v))

/-- Designated pairs `B_{ij} = (x_i, y_j)` on the right side of `caka22UnitGraph D`. -/
def caka22UnitPair (D : ℕ) (p : Fin D × Fin D) :
    (Fin 2 × (Fin D × Fin D) ⊕ (Fin D × Fin D) × Fin 2) ×
      (Fin 2 × (Fin D × Fin D) ⊕ (Fin D × Fin D) × Fin 2) :=
  (Sum.inr (p, 0), Sum.inr (p, 1))

/-- Definitional expansion of `caka22UnitPair`. -/
lemma caka22UnitPair_def (D : ℕ) :
    caka22UnitPair D = fun p ↦ (Sum.inr (p, 0), Sum.inr (p, 1)) := by
  unfold caka22UnitPair
  rfl

/-- Evaluation of `caka22UnitPair`. -/
@[simp, grind =]
theorem caka22UnitPair_apply (D : ℕ) (p : Fin D × Fin D) :
    caka22UnitPair D p = (Sum.inr (p, 0), Sum.inr (p, 1)) := by
  unfold caka22UnitPair
  rfl

/-- Every vertex of `caka22UnitGraph D` has degree `D`. -/
theorem caka22UnitGraph_degree (D : ℕ)
    (x : Fin 2 × (Fin D × Fin D) ⊕ (Fin D × Fin D) × Fin 2) :
    (caka22UnitGraph D).degree x = D := by
  rcases x with ⟨s, k, t⟩ | ⟨⟨i, j⟩, b⟩
  · fin_cases s
    · change (caka22UnitGraph D).degree (.inl (0, (k, t))) = D
      have hnf : (caka22UnitGraph D).neighborFinset (.inl (0, (k, t))) =
          Finset.univ.image fun j : Fin D ↦ Sum.inr ((k, j), (0 : Fin 2)) := by
        ext v
        rw [mem_neighborFinset, caka22UnitGraph_adj, Finset.mem_image]
        rcases v with ⟨s', k', t'⟩ | ⟨⟨i', j'⟩, b'⟩
        · simp
        · constructor
          · rintro (⟨_, hb, hki⟩ | ⟨hs, _, _⟩)
            · subst hb hki; exact ⟨j', Finset.mem_univ _, rfl⟩
            · simp at hs
          · rintro ⟨j₀, _, hj₀⟩
            cases hj₀
            exact Or.inl ⟨rfl, rfl, rfl⟩
      rw [← card_neighborFinset_eq_degree, hnf,
        Finset.card_image_of_injective _ (fun _ _ h ↦ by simpa using h),
        Finset.card_univ, Fintype.card_fin]
    · change (caka22UnitGraph D).degree (.inl (1, (k, t))) = D
      have hnf : (caka22UnitGraph D).neighborFinset (.inl (1, (k, t))) =
          Finset.univ.image fun i : Fin D ↦ Sum.inr ((i, k), (1 : Fin 2)) := by
        ext v
        rw [mem_neighborFinset, caka22UnitGraph_adj, Finset.mem_image]
        rcases v with ⟨s', k', t'⟩ | ⟨⟨i', j'⟩, b'⟩
        · simp
        · constructor
          · rintro (⟨hs, _, _⟩ | ⟨_, hb, hkj⟩)
            · simp at hs
            · subst hb hkj; exact ⟨i', Finset.mem_univ _, rfl⟩
          · rintro ⟨i₀, _, hi₀⟩
            cases hi₀
            exact Or.inr ⟨rfl, rfl, rfl⟩
      rw [← card_neighborFinset_eq_degree, hnf,
        Finset.card_image_of_injective _ (fun _ _ h ↦ by simpa using h),
        Finset.card_univ, Fintype.card_fin]
  · fin_cases b
    · change (caka22UnitGraph D).degree (.inr ((i, j), 0)) = D
      have hnf : (caka22UnitGraph D).neighborFinset (.inr ((i, j), 0)) =
          Finset.univ.image fun r : Fin D ↦ Sum.inl ((0 : Fin 2), (i, r)) := by
        ext v
        rw [mem_neighborFinset, caka22UnitGraph_adj, Finset.mem_image]
        rcases v with ⟨s', k', t'⟩ | ⟨⟨i', j'⟩, b'⟩
        · constructor
          · rintro (⟨hs, _, hki⟩ | ⟨_, hb, _⟩)
            · subst hs hki; exact ⟨t', Finset.mem_univ _, rfl⟩
            · simp at hb
          · rintro ⟨r₀, _, hr₀⟩
            cases hr₀
            exact Or.inl ⟨rfl, rfl, rfl⟩
        · simp
      rw [← card_neighborFinset_eq_degree, hnf,
        Finset.card_image_of_injective _ (fun _ _ h ↦ by simpa using h),
        Finset.card_univ, Fintype.card_fin]
    · change (caka22UnitGraph D).degree (.inr ((i, j), 1)) = D
      have hnf : (caka22UnitGraph D).neighborFinset (.inr ((i, j), 1)) =
          Finset.univ.image fun s : Fin D ↦ Sum.inl ((1 : Fin 2), (j, s)) := by
        ext v
        rw [mem_neighborFinset, caka22UnitGraph_adj, Finset.mem_image]
        rcases v with ⟨s', k', t'⟩ | ⟨⟨i', j'⟩, b'⟩
        · constructor
          · rintro (⟨_, hb, _⟩ | ⟨hs, _, hkj⟩)
            · simp at hb
            · subst hs hkj; exact ⟨t', Finset.mem_univ _, rfl⟩
          · rintro ⟨s₀, _, hs₀⟩
            cases hs₀
            exact Or.inr ⟨rfl, rfl, rfl⟩
        · simp
      rw [← card_neighborFinset_eq_degree, hnf,
        Finset.card_image_of_injective _ (fun _ _ h ↦ by simpa using h),
        Finset.card_univ, Fintype.card_fin]

/-- `caka22UnitGraph D` is `D`-regular. -/
theorem caka22UnitGraph_isRegularOfDegree (D : ℕ) :
    (caka22UnitGraph D).IsRegularOfDegree D :=
  caka22UnitGraph_degree D

/-- For `1 ≤ D`, `caka22UnitGraph D` has maximum degree `D`. -/
theorem caka22UnitGraph_maxDegree {D : ℕ} (hD : 1 ≤ D) :
    (caka22UnitGraph D).maxDegree = D := by
  refine le_antisymm
    ((caka22UnitGraph D).maxDegree_le_of_forall_degree_le D
      fun v ↦ (caka22UnitGraph_degree D v).le) ?_
  let v₀ : Fin 2 × (Fin D × Fin D) ⊕ (Fin D × Fin D) × Fin 2 :=
    Sum.inl (0, (⟨0, hD⟩, ⟨0, hD⟩))
  calc D = (caka22UnitGraph D).degree v₀ := (caka22UnitGraph_degree D v₀).symm
    _ ≤ (caka22UnitGraph D).maxDegree := (caka22UnitGraph D).degree_le_maxDegree v₀

/-- `caka22UnitGraph D` is bipartite with sides `Set.range Sum.inl` and `Set.range Sum.inr`. -/
theorem caka22UnitGraph_isBipartiteWith (D : ℕ) :
    (caka22UnitGraph D).IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) := by
  refine ⟨Set.disjoint_left.mpr ?_, fun u v huv ↦ ?_⟩
  · rintro _ ⟨a, rfl⟩ ⟨b, h⟩
    cases h
  · rcases u with a | b <;> rcases v with a' | b'
    · simp at huv
    · exact Or.inl ⟨⟨a, rfl⟩, ⟨b', rfl⟩⟩
    · exact Or.inr ⟨⟨b, rfl⟩, ⟨a', rfl⟩⟩
    · simp at huv

/-- No `A`-vertex of `caka22UnitGraph D` is adjacent to both endpoints of any pair
`caka22UnitPair D p`. -/
theorem caka22UnitGraph_no_common_neighbor (D : ℕ) (p : Fin D × Fin D)
    {a : Fin 2 × (Fin D × Fin D) ⊕ (Fin D × Fin D) × Fin 2}
    (ha : a ∈ Set.range Sum.inl) :
    ¬ ((caka22UnitGraph D).Adj a (caka22UnitPair D p).1 ∧
       (caka22UnitGraph D).Adj a (caka22UnitPair D p).2) := by
  rcases ha with ⟨⟨s, k, t⟩, rfl⟩
  rintro ⟨h1, h2⟩
  fin_cases s <;> simp at h1 h2

private def sqEquiv (D : ℕ) : Fin D × Fin D ≃ Fin (D ^ 2) :=
  finProdFinEquiv.trans (finCongr (sq D).symm)

private def unitSideEquiv (D : ℕ) :
    {a : Fin 2 × (Fin D × Fin D) ⊕ (Fin D × Fin D) × Fin 2 // a ∈ Set.range Sum.inl} ≃
      Fin (D ^ 2) ⊕ Fin (D ^ 2) where
  toFun
    | ⟨.inl (s, p), _⟩ => if s = 0 then Sum.inl (sqEquiv D p) else Sum.inr (sqEquiv D p)
    | ⟨.inr _, ha⟩ => False.elim (by rcases ha with ⟨_, h⟩; cases h)
  invFun
    | Sum.inl q => ⟨Sum.inl (0, (sqEquiv D).symm q), ⟨(0, (sqEquiv D).symm q), rfl⟩⟩
    | Sum.inr q => ⟨Sum.inl (1, (sqEquiv D).symm q), ⟨(1, (sqEquiv D).symm q), rfl⟩⟩
  left_inv := by
    rintro ⟨a, ⟨s, p⟩, rfl⟩
    fin_cases s <;> simp
  right_inv := by
    rintro (q | q) <;> simp

/-- Explicit isomorphism `H'(J) ≃g K_{D², D²}` for `caka22UnitGraph D`. -/
def caka22UnitPairAuxIso (D : ℕ) :
    pairAuxGraph (caka22UnitGraph D) (Set.range Sum.inl) (caka22UnitPair D) ≃g
      completeBipartiteGraph (Fin (D ^ 2)) (Fin (D ^ 2)) where
  toEquiv := unitSideEquiv D
  map_rel_iff' := by
    rintro ⟨a₁, ⟨s₁, k₁, t₁⟩, rfl⟩ ⟨a₂, ⟨s₂, k₂, t₂⟩, rfl⟩
    fin_cases s₁ <;> fin_cases s₂ <;> dsimp [unitSideEquiv]
    · simp only [completeBipartiteGraph, pairAuxGraph_adj, caka22UnitPair_apply,
        caka22UnitGraph_adj, Prod.exists]
      constructor
      · simp
      · rintro ⟨_, i, j, h | h⟩
        · rcases h.2 with ⟨_, h0, _⟩ | ⟨h0, _, _⟩ <;> exact absurd h0 (by decide)
        · rcases h.1 with ⟨_, h0, _⟩ | ⟨h0, _, _⟩ <;> exact absurd h0 (by decide)
    · simp only [completeBipartiteGraph, pairAuxGraph_adj, caka22UnitPair_apply,
        caka22UnitGraph_adj, Prod.exists]
      constructor
      · intro _
        refine ⟨fun h ↦ ?_, k₁, k₂, Or.inl ⟨by simp, by simp⟩⟩
        have hv := congrArg (fun x ↦ match x.1 with | .inl p => p.1.val | .inr _ => 0) h
        dsimp at hv
        omega
      · intro _
        simp
    · simp only [completeBipartiteGraph, pairAuxGraph_adj, caka22UnitPair_apply,
        caka22UnitGraph_adj, Prod.exists]
      constructor
      · intro _
        refine ⟨fun h ↦ ?_, k₂, k₁, Or.inr ⟨by simp, by simp⟩⟩
        have hv := congrArg (fun x ↦ match x.1 with | .inl p => p.1.val | .inr _ => 0) h
        dsimp at hv
        omega
      · intro _
        simp
    · simp only [completeBipartiteGraph, pairAuxGraph_adj, caka22UnitPair_apply,
        caka22UnitGraph_adj, Prod.exists]
      constructor
      · simp
      · rintro ⟨_, i, j, h | h⟩
        · rcases h.1 with ⟨h0, _, _⟩ | ⟨_, h0, _⟩ <;> exact absurd h0 (by decide)
        · rcases h.2 with ⟨h0, _, _⟩ | ⟨_, h0, _⟩ <;> exact absurd h0 (by decide)

/-- Unit-gadget auxiliary-graph properties: for every `D ≥ 1`, `caka22UnitGraph D` is a
`D`-regular bipartite graph of maximum degree `D` with no `A`-vertex adjacent to both vertices of
any pair `caka22UnitPair D p` and auxiliary graph `H'(J) ≃g K_{D², D²}`. -/
theorem caka22_claim1 (D : ℕ) (hD : 1 ≤ D) :
    (caka22UnitGraph D).IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) ∧
    (caka22UnitGraph D).IsRegularOfDegree D ∧
    (caka22UnitGraph D).maxDegree = D ∧
    (∀ p : Fin D × Fin D, ∀ a ∈ Set.range (Sum.inl :
        Fin 2 × (Fin D × Fin D) → Fin 2 × (Fin D × Fin D) ⊕ (Fin D × Fin D) × Fin 2),
      ¬ ((caka22UnitGraph D).Adj a (caka22UnitPair D p).1 ∧
         (caka22UnitGraph D).Adj a (caka22UnitPair D p).2)) ∧
    Nonempty (pairAuxGraph (caka22UnitGraph D) (Set.range Sum.inl) (caka22UnitPair D) ≃g
      completeBipartiteGraph (Fin (D ^ 2)) (Fin (D ^ 2))) :=
  ⟨caka22UnitGraph_isBipartiteWith D,
   caka22UnitGraph_isRegularOfDegree D,
   caka22UnitGraph_maxDegree hD,
   fun p _ ha ↦ caka22UnitGraph_no_common_neighbor D p ha,
   ⟨caka22UnitPairAuxIso D⟩⟩

/-- Disjoint union of `k` copies of `caka22UnitGraph D`. -/
def caka22CopiesGraph (k D : ℕ) :
    SimpleGraph (Fin k × (Fin 2 × (Fin D × Fin D) ⊕ (Fin D × Fin D) × Fin 2)) :=
  SimpleGraph.mk
    (fun u v ↦ u.1 = v.1 ∧ (caka22UnitGraph D).Adj u.2 v.2)
    ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
    ⟨fun _ h ↦ (caka22UnitGraph D).loopless.irrefl _ h.2⟩

/-- Definitional expansion of `caka22CopiesGraph`. -/
lemma caka22CopiesGraph_def (k D : ℕ) :
    caka22CopiesGraph k D =
      SimpleGraph.mk
        (fun u v ↦ u.1 = v.1 ∧ (caka22UnitGraph D).Adj u.2 v.2)
        ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
        ⟨fun _ h ↦ (caka22UnitGraph D).loopless.irrefl _ h.2⟩ := by
  unfold caka22CopiesGraph
  rfl

/-- Adjacency characterization for `caka22CopiesGraph`. -/
@[simp, grind =]
theorem caka22CopiesGraph_adj {k D : ℕ}
    {u v : Fin k × (Fin 2 × (Fin D × Fin D) ⊕ (Fin D × Fin D) × Fin 2)} :
    (caka22CopiesGraph k D).Adj u v ↔
      u.1 = v.1 ∧ (caka22UnitGraph D).Adj u.2 v.2 := by
  unfold caka22CopiesGraph
  rfl

/-- Decidable adjacency instance for `caka22CopiesGraph`. -/
instance instDecidableRelAdjCaka22CopiesGraph (k D : ℕ) :
    DecidableRel (caka22CopiesGraph k D).Adj :=
  fun u v ↦ decidable_of_iff (u.1 = v.1 ∧ (caka22UnitGraph D).Adj u.2 v.2)
    caka22CopiesGraph_adj.symm

/-- Designated pairs on the `B`-side of `caka22CopiesGraph k D`. -/
def caka22CopiesPair (k D : ℕ) (p : Fin k × (Fin D × Fin D)) :
    (Fin k × (Fin 2 × (Fin D × Fin D) ⊕ (Fin D × Fin D) × Fin 2)) ×
      (Fin k × (Fin 2 × (Fin D × Fin D) ⊕ (Fin D × Fin D) × Fin 2)) :=
  ((p.1, (caka22UnitPair D p.2).1), (p.1, (caka22UnitPair D p.2).2))

/-- Definitional expansion of `caka22CopiesPair`. -/
lemma caka22CopiesPair_def (k D : ℕ) :
    caka22CopiesPair k D =
      fun p ↦ ((p.1, (caka22UnitPair D p.2).1), (p.1, (caka22UnitPair D p.2).2)) := by
  unfold caka22CopiesPair
  rfl

/-- Evaluation of `caka22CopiesPair`. -/
@[simp, grind =]
theorem caka22CopiesPair_apply (k D : ℕ) (p : Fin k × (Fin D × Fin D)) :
    caka22CopiesPair k D p =
      ((p.1, (caka22UnitPair D p.2).1), (p.1, (caka22UnitPair D p.2).2)) := by
  unfold caka22CopiesPair
  rfl

/-- Every vertex of `caka22CopiesGraph k D` has degree `D`. -/
theorem caka22CopiesGraph_degree (k D : ℕ)
    (x : Fin k × (Fin 2 × (Fin D × Fin D) ⊕ (Fin D × Fin D) × Fin 2)) :
    (caka22CopiesGraph k D).degree x = D := by
  have hnf : (caka22CopiesGraph k D).neighborFinset x =
      ((caka22UnitGraph D).neighborFinset x.2).map
        ⟨fun v ↦ (x.1, v), fun _ _ h ↦ congrArg Prod.snd h⟩ := by
    ext ⟨c, v⟩
    rw [mem_neighborFinset, caka22CopiesGraph_adj, Finset.mem_map]
    constructor
    · rintro ⟨hc, hv⟩
      exact ⟨v, (mem_neighborFinset _ _ _).mpr hv, by simp [hc]⟩
    · rintro ⟨w, hw, hpair⟩
      rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
      exact ⟨rfl, (mem_neighborFinset _ _ _).mp hw⟩
  rw [← card_neighborFinset_eq_degree, hnf, Finset.card_map, card_neighborFinset_eq_degree,
    caka22UnitGraph_degree D x.2]

/-- `caka22CopiesGraph k D` is `D`-regular. -/
theorem caka22CopiesGraph_isRegularOfDegree (k D : ℕ) :
    (caka22CopiesGraph k D).IsRegularOfDegree D :=
  caka22CopiesGraph_degree k D

/-- For `1 ≤ k` and `1 ≤ D`, `caka22CopiesGraph k D` has maximum degree `D`. -/
theorem caka22CopiesGraph_maxDegree {k D : ℕ} (hk : 1 ≤ k) (hD : 1 ≤ D) :
    (caka22CopiesGraph k D).maxDegree = D := by
  refine le_antisymm
    ((caka22CopiesGraph k D).maxDegree_le_of_forall_degree_le D
      fun v ↦ (caka22CopiesGraph_degree k D v).le) ?_
  let v₀ : Fin k × (Fin 2 × (Fin D × Fin D) ⊕ (Fin D × Fin D) × Fin 2) :=
    (⟨0, hk⟩, Sum.inl (0, (⟨0, hD⟩, ⟨0, hD⟩)))
  calc D = (caka22CopiesGraph k D).degree v₀ := (caka22CopiesGraph_degree k D v₀).symm
    _ ≤ (caka22CopiesGraph k D).maxDegree := (caka22CopiesGraph k D).degree_le_maxDegree v₀

/-- `caka22CopiesGraph k D` is bipartite with left/right sides `{p | p.2.isLeft = true}` and
`{p | p.2.isRight = true}`. -/
theorem caka22CopiesGraph_isBipartiteWith (k D : ℕ) :
    (caka22CopiesGraph k D).IsBipartiteWith
      {p | p.2.isLeft = true} {p | p.2.isRight = true} := by
  refine ⟨Set.disjoint_left.mpr fun p h1 h2 ↦ ?_, fun u v huv ↦ ?_⟩
  · cases hp : p.2 <;> simp_all
  · rw [caka22CopiesGraph_adj, caka22UnitGraph_adj] at huv
    rcases u with ⟨_, _ | _⟩ <;> rcases v with ⟨_, _ | _⟩ <;> simp_all

/-- No `A`-vertex of `caka22CopiesGraph k D` is adjacent to both endpoints of any pair
`caka22CopiesPair k D p`. -/
theorem caka22CopiesGraph_no_common_neighbor (k D : ℕ) (p : Fin k × (Fin D × Fin D))
    {a : Fin k × (Fin 2 × (Fin D × Fin D) ⊕ (Fin D × Fin D) × Fin 2)}
    (ha : a.2.isLeft = true) :
    ¬ ((caka22CopiesGraph k D).Adj a (caka22CopiesPair k D p).1 ∧
       (caka22CopiesGraph k D).Adj a (caka22CopiesPair k D p).2) := by
  rintro ⟨h1, h2⟩
  rcases a with ⟨c, x | y⟩
  · exact caka22UnitGraph_no_common_neighbor D p.2 ⟨x, rfl⟩ ⟨h1.2, h2.2⟩
  · simp at ha

private def copiesSideEquiv (k D : ℕ) :
    {p : Fin k × (Fin 2 × (Fin D × Fin D) ⊕ (Fin D × Fin D) × Fin 2) // p.2.isLeft = true} ≃
      Fin k × (Fin (D ^ 2) ⊕ Fin (D ^ 2)) where
  toFun p :=
    let ha : p.1.2 ∈ Set.range Sum.inl := by
      rcases h : p.1.2 with a | b
      · exact ⟨a, rfl⟩
      · have hp := p.2; simp [h] at hp
    (p.1.1, unitSideEquiv D ⟨p.1.2, ha⟩)
  invFun q :=
    ⟨(q.1, ((unitSideEquiv D).symm q.2).1), by
      rcases ((unitSideEquiv D).symm q.2).2 with ⟨a, ha⟩
      simp [← ha]⟩
  left_inv := by
    rintro ⟨⟨c, a⟩, ha⟩
    apply Subtype.ext
    ext <;> simp
  right_inv := by
    rintro ⟨c, q⟩
    ext
    · rfl
    · simp

/-- Explicit isomorphism from `pairAuxGraph (caka22CopiesGraph k D) ...` to
`disjointCopiesCompleteBipartite k (D ^ 2)`. -/
def caka22CopiesPairAuxIso (k D : ℕ) :
    pairAuxGraph (caka22CopiesGraph k D) {p | p.2.isLeft = true} (caka22CopiesPair k D) ≃g
      disjointCopiesCompleteBipartite k (D ^ 2) where
  toEquiv := copiesSideEquiv k D
  map_rel_iff' := by
    rintro ⟨⟨c₁, a₁⟩, ha₁⟩ ⟨⟨c₂, a₂⟩, ha₂⟩
    have ha₁' : a₁ ∈ Set.range Sum.inl := by
      rcases a₁ with a₁ | b₁
      · exact ⟨a₁, rfl⟩
      · simp at ha₁
    have ha₂' : a₂ ∈ Set.range Sum.inl := by
      rcases a₂ with a₂ | b₂
      · exact ⟨a₂, rfl⟩
      · simp at ha₂
    have hiso := (caka22UnitPairAuxIso D).map_rel_iff'
      (a := ⟨a₁, ha₁'⟩) (b := ⟨a₂, ha₂'⟩)
    have hcomp_iff :
        (completeBipartiteGraph (Fin (D ^ 2)) (Fin (D ^ 2))).Adj
          (unitSideEquiv D ⟨a₁, ha₁'⟩) (unitSideEquiv D ⟨a₂, ha₂'⟩) ↔
        (unitSideEquiv D ⟨a₁, ha₁'⟩).isLeft ≠ (unitSideEquiv D ⟨a₂, ha₂'⟩).isLeft := by
      cases unitSideEquiv D ⟨a₁, ha₁'⟩ <;> cases unitSideEquiv D ⟨a₂, ha₂'⟩ <;>
        simp [completeBipartiteGraph]
    rw [disjointCopiesCompleteBipartite_adj, pairAuxGraph_adj]
    dsimp only [copiesSideEquiv]
    constructor
    · rintro ⟨hc, his⟩
      have hc' : c₁ = c₂ := hc
      subst hc'
      have hunit : (pairAuxGraph (caka22UnitGraph D) (Set.range Sum.inl)
          (caka22UnitPair D)).Adj ⟨a₁, ha₁'⟩ ⟨a₂, ha₂'⟩ :=
        hiso.mp (hcomp_iff.mpr his)
      rw [pairAuxGraph_adj] at hunit
      rcases hunit with ⟨hne, b, hb | hb⟩
      · refine ⟨fun h ↦ hne (Subtype.ext (congrArg (Prod.snd ∘ Subtype.val) h)), (c₁, b),
          Or.inl ⟨⟨rfl, hb.1⟩, ⟨rfl, hb.2⟩⟩⟩
      · refine ⟨fun h ↦ hne (Subtype.ext (congrArg (Prod.snd ∘ Subtype.val) h)), (c₁, b),
          Or.inr ⟨⟨rfl, hb.1⟩, ⟨rfl, hb.2⟩⟩⟩
    · rintro ⟨hne, ⟨c, b⟩, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · have hc₁ : c₁ = c := h1.1
        have hc₂ : c₂ = c := h2.1
        have hc : c₁ = c₂ := hc₁.trans hc₂.symm
        have hunit : (pairAuxGraph (caka22UnitGraph D) (Set.range Sum.inl)
            (caka22UnitPair D)).Adj ⟨a₁, ha₁'⟩ ⟨a₂, ha₂'⟩ := by
          rw [pairAuxGraph_adj]
          refine ⟨fun h ↦ hne (Subtype.ext (Prod.ext hc (congrArg Subtype.val h))),
            b, Or.inl ⟨h1.2, h2.2⟩⟩
        exact ⟨hc, hcomp_iff.mp (hiso.mpr hunit)⟩
      · have hc₁ : c₁ = c := h1.1
        have hc₂ : c₂ = c := h2.1
        have hc : c₁ = c₂ := hc₁.trans hc₂.symm
        have hunit : (pairAuxGraph (caka22UnitGraph D) (Set.range Sum.inl)
            (caka22UnitPair D)).Adj ⟨a₁, ha₁'⟩ ⟨a₂, ha₂'⟩ := by
          rw [pairAuxGraph_adj]
          refine ⟨fun h ↦ hne (Subtype.ext (Prod.ext hc (congrArg Subtype.val h))),
            b, Or.inr ⟨h1.2, h2.2⟩⟩
        exact ⟨hc, hcomp_iff.mp (hiso.mpr hunit)⟩

/-- Taking `2 * m - 1` (`m = D²`) disjoint copies of `caka22UnitGraph D` yields a `D`-regular
bipartite graph `H` of maximum degree `D` whose auxiliary graph `H'(H)` is isomorphic to
`2 * m - 1` disjoint copies of `K_{m, m}`. -/
theorem caka22_claim2 (D : ℕ) (hD : 1 ≤ D) :
    let m := D ^ 2
    let k := 2 * m - 1
    (caka22CopiesGraph k D).IsBipartiteWith {p | p.2.isLeft = true} {p | p.2.isRight = true} ∧
    (caka22CopiesGraph k D).IsRegularOfDegree D ∧
    (caka22CopiesGraph k D).maxDegree = D ∧
    (∀ p : Fin k × (Fin D × Fin D),
      ∀ a ∈ {p : Fin k × (Fin 2 × (Fin D × Fin D) ⊕ (Fin D × Fin D) × Fin 2) |
        p.2.isLeft = true},
      ¬ ((caka22CopiesGraph k D).Adj a (caka22CopiesPair k D p).1 ∧
         (caka22CopiesGraph k D).Adj a (caka22CopiesPair k D p).2)) ∧
    Nonempty (pairAuxGraph (caka22CopiesGraph k D) {p | p.2.isLeft = true}
        (caka22CopiesPair k D) ≃g disjointCopiesCompleteBipartite k m) := by
  intro m k
  have hm : 1 ≤ m := one_le_pow₀ hD
  have hk : 1 ≤ k := by omega
  exact ⟨caka22CopiesGraph_isBipartiteWith k D,
    caka22CopiesGraph_isRegularOfDegree k D,
    caka22CopiesGraph_maxDegree hk hD,
    fun p _ ha ↦ caka22CopiesGraph_no_common_neighbor k D p ha,
    ⟨caka22CopiesPairAuxIso k D⟩⟩

/-- Asymmetric common-neighbor-free sharpness (`prop:CaKa22sharp`): for every positive integer
`D`, there exists a bipartite-cover `H = H(A, B, G, L)` of maximum degree `D` admitting no
independent transversal such that `|L v| = 2 * D² - 1` for all `v ∈ A_G`, `|L w| = 2` for all
`w ∈ B_G`, and no vertex of `A_H` is adjacent to both vertices of `L w` for any `w ∈ B_G`. -/
theorem prop_caka22sharp (D : ℕ) (hD : 1 ≤ D) :
    ∃ (V W : Type*) (_ : Fintype V) (_ : Fintype W)
      (G : SimpleGraph V) (H : SimpleGraph W) (_ : DecidableRel H.Adj)
      (A_G B_G : Set V) (A_H B_H : Set W) (L : V → Set W),
      H.IsBipartiteCoverGraph G A_G B_G A_H B_H L ∧
      H.maxDegree = D ∧
      (∀ v ∈ A_G, (L v).ncard = 2 * D ^ 2 - 1) ∧
      (∀ w ∈ B_G, (L w).ncard = 2) ∧
      (∀ w ∈ B_G, ∀ a ∈ A_H, ¬ ∀ y ∈ L w, H.Adj a y) ∧
      ¬ H.HasIndepTransversal L := by
  classical
  let m := D ^ 2
  have hm : 1 ≤ m := one_le_pow₀ hD
  let k := 2 * m - 1
  have hk : 1 ≤ k := by omega
  let W₀ := Fin k × (Fin 2 × (Fin D × Fin D) ⊕ (Fin D × Fin D) × Fin 2)
  let H₀ := caka22CopiesGraph k D
  let A_H₀ : Set W₀ := {p | p.2.isLeft = true}
  let B_H₀ : Set W₀ := {p | p.2.isRight = true}
  let pair₀ := caka22CopiesPair k D
  let e := caka22CopiesPairAuxIso k D
  let V₀ := Fin (2 * m) ⊕ (Fin k × (Fin D × Fin D))
  let A_G₀ : Set V₀ := Set.range Sum.inl
  let B_G₀ : Set V₀ := Set.range Sum.inr
  let L₀ : V₀ → Set W₀
    | .inl i => Subtype.val '' (e.symm '' szaboTardosPartition m i)
    | .inr b => {(pair₀ b).1, (pair₀ b).2}
  let G₀ := minCoveredGraph H₀ L₀
  have hHbip₀ : H₀.IsBipartiteWith A_H₀ B_H₀ := caka22CopiesGraph_isBipartiteWith k D
  have hpart_st := isPartitionMap_szaboTardosPartition hm
  have hL_left_sub : ∀ i : Fin (2 * m), L₀ (.inl i) ⊆ A_H₀ := by
    rintro i _ ⟨x, _, rfl⟩
    exact x.2
  have hL_right_sub : ∀ b : Fin k × (Fin D × Fin D), L₀ (.inr b) ⊆ B_H₀ := by
    rintro ⟨c, p⟩ _ (rfl | rfl) <;> simp [B_H₀, pair₀]
  have hpair_ne : ∀ b : Fin k × (Fin D × Fin D), (pair₀ b).1 ≠ (pair₀ b).2 := by
    intro ⟨c, p⟩ h
    have hv := congrArg (fun x : W₀ ↦ x.2) h
    simp [pair₀] at hv
  have hpart₀ : IsPartitionMap L₀ := by
    rw [isPartitionMap_iff]
    refine ⟨?_, ?_, ?_⟩
    · rintro (i₁ | b₁) (i₂ | b₂) hne
      · intro S hS1 hS2 x hx
        have hx1 := hS1 hx
        have hx2 := hS2 hx
        rcases hx1 with ⟨a₁, ⟨z₁, hz₁, rfl⟩, rfl⟩
        rcases hx2 with ⟨a₂, ⟨z₂, hz₂, heq⟩, hval⟩
        have ha : a₂ = e.symm z₁ := Subtype.ext hval
        have hz : z₂ = z₁ := e.symm.injective (heq.trans ha)
        have hdisj := hpart_st.pairwiseDisjoint (fun h ↦ hne (congrArg Sum.inl h))
        exact Set.disjoint_left.mp hdisj hz₁ (hz ▸ hz₂)
      · exact Set.disjoint_of_subset (hL_left_sub i₁) (hL_right_sub b₂) hHbip₀.disjoint
      · exact Set.disjoint_of_subset (hL_right_sub b₁) (hL_left_sub i₂) hHbip₀.disjoint.symm
      · rw [Set.disjoint_left]
        rintro x hx1 hx2
        rcases hx1 with rfl | rfl <;> rcases hx2 with h | h <;>
          have h' := congrArg (fun p : W₀ ↦ (p.1, p.2)) h
        · simp only [pair₀, caka22CopiesPair_apply, caka22UnitPair_apply, Prod.mk.injEq,
            Sum.inr.injEq, and_true] at h'
          exact hne (congrArg Sum.inr (Prod.ext h'.1 h'.2))
        · simp only [pair₀, caka22CopiesPair_apply, caka22UnitPair_apply, Prod.mk.injEq,
            Sum.inr.injEq] at h'
          exact absurd h'.2.2 (by decide)
        · simp only [pair₀, caka22CopiesPair_apply, caka22UnitPair_apply, Prod.mk.injEq,
            Sum.inr.injEq] at h'
          exact absurd h'.2.2 (by decide)
        · simp only [pair₀, caka22CopiesPair_apply, caka22UnitPair_apply, Prod.mk.injEq,
            Sum.inr.injEq, and_true] at h'
          exact hne (congrArg Sum.inr (Prod.ext h'.1 h'.2))
    · rintro (i | b)
      · obtain ⟨z, hz⟩ := hpart_st.nonempty i
        exact ⟨(e.symm z).1, e.symm z, ⟨z, hz, rfl⟩, rfl⟩
      · exact ⟨(pair₀ b).1, Or.inl rfl⟩
    · ext w
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      rcases w with ⟨c, ⟨s, p⟩ | ⟨p, t⟩⟩
      · have hwA : (⟨c, Sum.inl (s, p)⟩ : W₀) ∈ A_H₀ := rfl
        obtain ⟨i, hi, _⟩ := hpart_st.existsUnique_mem (e ⟨⟨c, Sum.inl (s, p)⟩, hwA⟩)
        refine ⟨.inl i, ⟨⟨c, Sum.inl (s, p)⟩, hwA⟩,
          ⟨e ⟨⟨c, Sum.inl (s, p)⟩, hwA⟩, hi, e.symm_apply_apply _⟩, rfl⟩
      · refine ⟨.inr (c, p), ?_⟩
        fin_cases t
        · exact Or.inl rfl
        · exact Or.inr rfl
  have hcov₀ : H₀.IsCoverGraph G₀ L₀ := by
    rw [isCoverGraph_iff]
    refine ⟨hpart₀, fun u v huv x hx y hy hxy ↦ ?_⟩
    by_cases heq : u = v
    · subst heq
      rcases u with i | b
      · rcases hHbip₀.mem_of_adj hxy with ⟨_, h⟩ | ⟨h, _⟩
        · exact Set.disjoint_left.mp hHbip₀.disjoint (hL_left_sub i hy) h
        · exact Set.disjoint_left.mp hHbip₀.disjoint (hL_left_sub i hx) h
      · rcases hHbip₀.mem_of_adj hxy with ⟨h, _⟩ | ⟨_, h⟩
        · exact Set.disjoint_left.mp hHbip₀.disjoint h (hL_right_sub b hx)
        · exact Set.disjoint_left.mp hHbip₀.disjoint h (hL_right_sub b hy)
    · exact huv (minCoveredGraph_adj.mpr ⟨heq, x, hx, y, hy, hxy⟩)
  have hbip₀ : H₀.IsBipartiteCoverGraph G₀ A_G₀ B_G₀ A_H₀ B_H₀ L₀ := by
    rw [isBipartiteCoverGraph_iff]
    refine ⟨hcov₀, ?_, ?_, hHbip₀, ?_, ?_, ?_⟩
    · refine ⟨Set.disjoint_left.mpr ?_, fun u v huv ↦ ?_⟩
      · rintro _ ⟨i, rfl⟩ ⟨b, h⟩; cases h
      · obtain ⟨_, x, hx, y, hy, hxy⟩ := minCoveredGraph_adj.mp huv
        rcases hHbip₀.mem_of_adj hxy with ⟨hxA, hyB⟩ | ⟨hxB, hyA⟩
        · rcases u with i | b
          · rcases v with i' | b'
            · exact False.elim (Set.disjoint_left.mp hHbip₀.disjoint (hL_left_sub i' hy) hyB)
            · exact Or.inl ⟨⟨i, rfl⟩, ⟨b', rfl⟩⟩
          · exact False.elim (Set.disjoint_left.mp hHbip₀.disjoint hxA (hL_right_sub b hx))
        · rcases u with i | b
          · exact False.elim (Set.disjoint_left.mp hHbip₀.disjoint (hL_left_sub i hx) hxB)
          · rcases v with i' | b'
            · exact Or.inr ⟨⟨b, rfl⟩, ⟨i', rfl⟩⟩
            · exact False.elim (Set.disjoint_left.mp hHbip₀.disjoint hyA (hL_right_sub b' hy))
    · ext (i | b) <;> simp [A_G₀, B_G₀]
    · ext ⟨c, x | y⟩
      · exact iff_true_intro (Or.inl rfl)
      · exact iff_true_intro (Or.inr rfl)
    · rintro _ ⟨i, rfl⟩ x hx
      exact hL_left_sub i hx
    · rintro _ ⟨b, rfl⟩ y hy
      exact hL_right_sub b hy
  have hno₀ : ¬ H₀.HasIndepTransversal L₀ := by
    rw [hasIndepTransversal_iff]
    rintro ⟨I, hI⟩
    let I_A : Set {p : W₀ // p ∈ A_H₀} := Subtype.val ⁻¹' I
    let L_A : Fin (2 * m) → Set {p : W₀ // p ∈ A_H₀} := fun i ↦ e.symm '' szaboTardosPartition m i
    have hIA : (pairAuxGraph H₀ A_H₀ pair₀).IsIndepTransversal L_A I_A := by
      rw [isIndepTransversal_iff]
      refine ⟨?_, ?_, ?_⟩
      · intro z hz w hw _ hadj
        rw [pairAuxGraph_adj] at hadj
        rcases hadj with ⟨_, b, ⟨hz1, hw2⟩ | ⟨hz2, hw1⟩⟩
        · obtain ⟨y, ⟨hyI, hyL⟩, _⟩ := hI.existsUnique (.inr b)
          rcases hyL with rfl | rfl
          · exact hI.isIndepSet hz hyI (H₀.ne_of_adj hz1) hz1
          · exact hI.isIndepSet hw hyI (H₀.ne_of_adj hw2) hw2
        · obtain ⟨y, ⟨hyI, hyL⟩, _⟩ := hI.existsUnique (.inr b)
          rcases hyL with rfl | rfl
          · exact hI.isIndepSet hw hyI (H₀.ne_of_adj hw1) hw1
          · exact hI.isIndepSet hz hyI (H₀.ne_of_adj hz2) hz2
      · intro z hz
        have hzI : z.1 ∈ I := hz
        have hzu := hI.subset_iUnion hzI
        rw [Set.mem_iUnion] at hzu
        rcases hzu with ⟨i | b, hi⟩
        · rcases hi with ⟨a, ha, hval⟩
          have haz : a = z := Subtype.ext hval
          subst haz
          exact Set.mem_iUnion.mpr ⟨i, ha⟩
        · exact False.elim (Set.disjoint_left.mp hHbip₀.disjoint z.2 (hL_right_sub b hi))
      · intro i
        obtain ⟨x, ⟨hxI, hxL⟩, hxuniq⟩ := hI.existsUnique (.inl i)
        rcases hxL with ⟨a, ha, rfl⟩
        refine ⟨a, ⟨hxI, ha⟩, fun z ⟨hzI, hzL⟩ ↦ ?_⟩
        exact Subtype.ext (hxuniq z.1 ⟨hzI, z, hzL, rfl⟩)
    have hIT_A : (pairAuxGraph H₀ A_H₀ pair₀).HasIndepTransversal L_A :=
      hasIndepTransversal_iff.mpr ⟨I_A, hIA⟩
    have hIT_st := (e.hasIndepTransversal_iff L_A).mp hIT_A
    have heq : (fun i ↦ e '' L_A i) = szaboTardosPartition m := by
      funext i
      ext q
      constructor
      · rintro ⟨a, ⟨q', hq', ha⟩, rfl⟩
        rw [← ha, e.apply_symm_apply]
        exact hq'
      · intro hq
        exact ⟨e.symm q, ⟨q, hq, rfl⟩, e.apply_symm_apply q⟩
    rw [heq] at hIT_st
    exact not_hasIndepTransversal_szaboTardos hm hIT_st
  let V := ULift V₀
  let W := ULift W₀
  let G : SimpleGraph V := SimpleGraph.comap ULift.down G₀
  let H : SimpleGraph W := SimpleGraph.comap ULift.down H₀
  let eH : H ≃g H₀ := ⟨Equiv.ulift, by intro a b; rfl⟩
  let A_G : Set V := ULift.up '' A_G₀
  let B_G : Set V := ULift.up '' B_G₀
  let A_H : Set W := ULift.up '' A_H₀
  let B_H : Set W := ULift.up '' B_H₀
  let L : V → Set W := fun v ↦ ULift.up '' L₀ v.down
  obtain ⟨_, hGbip₀, hGuniv₀, _, hHuniv₀, hLA₀, hLB₀⟩ := isBipartiteCoverGraph_iff.mp hbip₀
  have hpart : IsPartitionMap L := by
    rw [isPartitionMap_iff]
    refine ⟨fun u v huv ↦ Set.disjoint_image_of_injective ULift.up_injective
        (hpart₀.pairwiseDisjoint fun h ↦ huv (ULift.ext h)),
      fun v ↦ (hpart₀.nonempty v.down).image ULift.up, ?_⟩
    ext ⟨p⟩
    simp only [Set.mem_iUnion, Set.mem_image, Set.mem_univ, iff_true, L]
    obtain ⟨i, hi, _⟩ := hpart₀.existsUnique_mem p
    exact ⟨ULift.up i, p, hi, rfl⟩
  have hcov : H.IsCoverGraph G L := by
    rw [isCoverGraph_iff]
    refine ⟨hpart, fun u v huv x ⟨x₀, hx₀, hx⟩ y ⟨y₀, hy₀, hy⟩ hadj ↦ ?_⟩
    subst hx hy
    exact (isCoverGraph_iff.mp hcov₀).2 huv x₀ hx₀ y₀ hy₀ hadj
  have hbip : H.IsBipartiteCoverGraph G A_G B_G A_H B_H L := by
    rw [isBipartiteCoverGraph_iff]
    refine ⟨hcov, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨Set.disjoint_image_of_injective ULift.up_injective hGbip₀.disjoint, ?_⟩
      rintro ⟨u⟩ ⟨v⟩ huv
      rcases hGbip₀.mem_of_adj huv with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · exact Or.inl ⟨⟨u, hu, rfl⟩, ⟨v, hv, rfl⟩⟩
      · exact Or.inr ⟨⟨u, hu, rfl⟩, ⟨v, hv, rfl⟩⟩
    · ext ⟨u⟩
      simp only [Set.mem_union, Set.mem_image, Set.mem_univ, iff_true, A_G, B_G]
      rcases (show u ∈ A_G₀ ∪ B_G₀ by rw [hGuniv₀]; trivial) with hu | hu
      · exact Or.inl ⟨u, hu, rfl⟩
      · exact Or.inr ⟨u, hu, rfl⟩
    · refine ⟨Set.disjoint_image_of_injective ULift.up_injective hHbip₀.disjoint, ?_⟩
      rintro ⟨x⟩ ⟨y⟩ hxy
      rcases hHbip₀.mem_of_adj hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · exact Or.inl ⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩⟩
      · exact Or.inr ⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩⟩
    · ext ⟨x⟩
      simp only [Set.mem_union, Set.mem_image, Set.mem_univ, iff_true, A_H, B_H]
      rcases (show x ∈ A_H₀ ∪ B_H₀ by rw [hHuniv₀]; trivial) with hx | hx
      · exact Or.inl ⟨x, hx, rfl⟩
      · exact Or.inr ⟨x, hx, rfl⟩
    · rintro ⟨u⟩ ⟨u₀, hu₀, hup⟩ x ⟨x₀, hx₀, rfl⟩
      have hu_eq : u = u₀ := ULift.up.inj hup.symm
      subst hu_eq
      exact ⟨x₀, hLA₀ u hu₀ hx₀, rfl⟩
    · rintro ⟨w⟩ ⟨w₀, hw₀, hwp⟩ y ⟨y₀, hy₀, rfl⟩
      have hw_eq : w = w₀ := ULift.up.inj hwp.symm
      subst hw_eq
      exact ⟨y₀, hLB₀ w hw₀ hy₀, rfl⟩
  have hmax : H.maxDegree = D := by
    rw [eH.maxDegree_eq]
    exact caka22CopiesGraph_maxDegree hk hD
  have hA : ∀ v ∈ A_G, (L v).ncard = 2 * D ^ 2 - 1 := by
    rintro ⟨v⟩ ⟨_, ⟨i, rfl⟩, h⟩
    have hv : v = .inl i := ULift.up.inj h.symm
    subst hv
    rw [show L (ULift.up (.inl i)) = ULift.up '' L₀ (.inl i) from rfl,
      Set.ncard_image_of_injective _ ULift.up_injective,
      show L₀ (.inl i) = Subtype.val '' (e.symm '' szaboTardosPartition m i) from rfl,
      Set.ncard_image_of_injective _ Subtype.val_injective,
      Set.ncard_image_of_injective _ e.symm.injective]
    exact ncard_szaboTardosPartition hm i
  have hB : ∀ w ∈ B_G, (L w).ncard = 2 := by
    rintro ⟨w⟩ ⟨_, ⟨b, rfl⟩, h⟩
    have hw : w = .inr b := ULift.up.inj h.symm
    subst hw
    rw [show L (ULift.up (.inr b)) = ULift.up '' L₀ (.inr b) from rfl,
      Set.ncard_image_of_injective _ ULift.up_injective]
    exact Set.ncard_pair (hpair_ne b)
  have hnocommon : ∀ w ∈ B_G, ∀ a ∈ A_H, ¬ ∀ y ∈ L w, H.Adj a y := by
    rintro ⟨w⟩ ⟨_, ⟨b, rfl⟩, hw⟩ ⟨a⟩ ⟨a₀, ha₀, ha⟩ hforall
    have hw_eq : w = .inr b := ULift.up.inj hw.symm
    have ha_eq : a = a₀ := ULift.up.inj ha.symm
    subst hw_eq ha_eq
    have h1 : H₀.Adj a (pair₀ b).1 :=
      hforall (ULift.up (pair₀ b).1) ⟨(pair₀ b).1, Or.inl rfl, rfl⟩
    have h2 : H₀.Adj a (pair₀ b).2 :=
      hforall (ULift.up (pair₀ b).2) ⟨(pair₀ b).2, Or.inr rfl, rfl⟩
    exact caka22CopiesGraph_no_common_neighbor k D b ha₀ ⟨h1, h2⟩
  have hno : ¬ H.HasIndepTransversal L := by
    intro hIT
    have hIT' : H₀.HasIndepTransversal (L₀ ∘ Equiv.ulift) := by
      have h1 := (eH.hasIndepTransversal_iff L).mp hIT
      have heq : (fun v : V ↦ eH '' L v) = L₀ ∘ Equiv.ulift := by
        funext v
        ext p
        dsimp [eH, L]
        constructor
        · rintro ⟨_, ⟨x, hx, rfl⟩, h⟩
          exact (show x = p from h) ▸ hx
        · intro hp
          exact ⟨ULift.up p, ⟨p, hp, rfl⟩, rfl⟩
      exact heq ▸ h1
    exact hno₀ ((hasIndepTransversal_comp_equiv_iff (Equiv.ulift : V ≃ V₀)).mp hIT')
  exact ⟨V, W, inferInstance, inferInstance, G, H, inferInstance, A_G, B_G, A_H, B_H, L,
    hbip, hmax, hA, hB, hnocommon, hno⟩

end AsymmetricSharpness

end Papers.arxiv_2308_14778
