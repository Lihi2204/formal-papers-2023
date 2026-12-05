module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lingyao Meng, Mengqi Lou, Jianyu Lin, Vince
   Lyzinski, Donniell E. Fishkind, "On seeded subgraph-to-subgraph matching: The ssSGM Algorithm
   and matchability information theory", arXiv:2306.04016 (v2),
   https://arxiv.org/abs/2306.04016v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_04016.Defs
public import Papers.arxiv_2306_04016.BernoulliConcentration
public import Papers.arxiv_2306_04016.ConsistencyBounds
public import Papers.arxiv_2306_04016.ConsistencyExpectation

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Active Coordinate Compression and Per-Pair Tail Bound

This module formalizes active-coordinate compression, bounded-differences Lipschitz control, and
the exponential tail bound `(eqn:eighteen)` for each non-identity matrix pair `(P, Q) ≠ (I₀, I₀)`
from Appendix A (`\label{appendixA}`, proof of Lemma 3 `\label{lemma:main}`, Equations
`(eqn:thirteen)`–`(eqn:eighteen)`, lines 1023–1069) of Meng, Lou, Lin, Lyzinski, and Fishkind
(`arXiv:2306.04016v2`), under standard Lean axioms:

- **Active coordinate compression**: `Y_{PQ}`
  depends only on `N ≤ 5 γ ≤ 12 β` independent Bernoulli coordinates whose variance sum
  satisfies `q (1 - q) (β / 2) ≤ ∑ r_i (1 - r_i) ≤ N / 4`.
- **Lipschitz constant `L = 8`**: changing one coupling coordinate shifts `Y_{PQ}` by at most
  `8` (`discrepancyRV_flip_abs_le`).
- **Exponential tail bound**: applying Lemma 4
  at `τ = ε β / (2 σ) < 2 σ / 8` gives
  `P(Y_{PQ} ≤ 0) ≤ 2 exp(-(1 / 6144) ε^2 (K - t_{PQ}) (K - 6))`.

## Main declarations

- `Papers.arxiv_2306_04016.discrepancyRV_tail_le_coupling`: per-pair concentration bound
   under `correlatedBernoulliSampleMeasure θ`.
- `Papers.arxiv_2306_04016.discrepancyRV_tail_le`: per-pair concentration bound
   for any realization `IsCorrelatedBernoulliGraphs P_meas θ G H`.

## Source correspondence

- `ssSGM.tex`, Appendix A (`\label{appendixA}`, proof of Lemma 3
  `\label{lemma:main}`, Equations `(eqn:thirteen)`–`(eqn:eighteen)`, lines 1023–1069).

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2306_04016

section TailBound

private noncomputable def edgeCoordsI (θ : CorrelatedBernoulliParams)
    (p : Fin θ.m × Fin θ.m) : Finset (CouplingCoord θ) :=
  if h : (p.1 : ℕ) ≠ (p.2 : ℕ) then
    let e := unorderedCouplingEdge θ p.1 p.2 h
      (lt_of_lt_of_le p.1.isLt (le_max_left _ _)) (lt_of_lt_of_le p.2.isLt (le_max_left _ _))
    {(e, 0), (e, 1), (e, 2)}
  else ∅

private lemma edgeCoordsI_card_le (θ : CorrelatedBernoulliParams) (p : Fin θ.m × Fin θ.m) :
    (edgeCoordsI θ p).card ≤ 3 := by
  dsimp only [edgeCoordsI]
  split_ifs
  · exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
      ((Finset.card_insert_le _ _).trans (by simp)))
  · exact Nat.zero_le 3

private lemma mem_edgeCoordsI_of_ne (θ : CorrelatedBernoulliParams) {p : Fin θ.m × Fin θ.m}
    (h : (p.1 : ℕ) ≠ (p.2 : ℕ)) (k : Fin 3) :
    (unorderedCouplingEdge θ p.1 p.2 h
      (lt_of_lt_of_le p.1.isLt (le_max_left _ _)) (lt_of_lt_of_le p.2.isLt (le_max_left _ _)), k) ∈
      edgeCoordsI θ p := by
  dsimp only [edgeCoordsI]
  rw [dite_eq_left_of_eq_true (eq_true h)]
  fin_cases k <;> simp

private noncomputable def edgeCoord0 (θ : CorrelatedBernoulliParams)
    (p : Fin θ.m × Fin θ.m) : Finset (CouplingCoord θ) :=
  if h : (p.1 : ℕ) ≠ (p.2 : ℕ) then
    {(unorderedCouplingEdge θ p.1 p.2 h
      (lt_of_lt_of_le p.1.isLt (le_max_left _ _)) (lt_of_lt_of_le p.2.isLt (le_max_left _ _)), 0)}
  else ∅

private lemma edgeCoord0_subset_edgeCoordsI (θ : CorrelatedBernoulliParams)
    (p : Fin θ.m × Fin θ.m) : edgeCoord0 θ p ⊆ edgeCoordsI θ p := by
  dsimp only [edgeCoord0, edgeCoordsI]
  split_ifs with h
  · intro x hx
    simp only [Finset.mem_singleton] at hx
    subst hx
    simp
  · exact Finset.Subset.refl _

private noncomputable def edgeCoordsG (θ : CorrelatedBernoulliParams)
    (p : Fin θ.m × Fin θ.m) : Finset (CouplingCoord θ) :=
  edgeCoord0 θ p

private lemma edgeCoordsG_card_le (θ : CorrelatedBernoulliParams) (p : Fin θ.m × Fin θ.m) :
    (edgeCoordsG θ p).card ≤ 1 := by
  dsimp only [edgeCoordsG, edgeCoord0]
  split_ifs <;> simp

private lemma mem_edgeCoordsG_of_ne (θ : CorrelatedBernoulliParams) {p : Fin θ.m × Fin θ.m}
    (h : (p.1 : ℕ) ≠ (p.2 : ℕ)) :
    (unorderedCouplingEdge θ p.1 p.2 h
      (lt_of_lt_of_le p.1.isLt (le_max_left _ _)) (lt_of_lt_of_le p.2.isLt (le_max_left _ _)), 0) ∈
      edgeCoordsG θ p := by
  dsimp only [edgeCoordsG, edgeCoord0]
  rw [dite_eq_left_of_eq_true (eq_true h)]
  simp

private noncomputable def edgeCoordsH (θ : CorrelatedBernoulliParams)
    (P Q : Matrix (Fin θ.m) (Fin θ.n) ℝ) (p : Fin θ.m × Fin θ.m) :
    Finset (CouplingCoord θ) :=
  if hp : p.1 ∈ permRowSet P ∧ p.2 ∈ permRowSet Q then
    if h : (permMap P hp.1 : ℕ) ≠ (permMap Q hp.2 : ℕ) then
      let e := unorderedCouplingEdge θ (permMap P hp.1) (permMap Q hp.2) h
        (lt_of_lt_of_le (permMap P hp.1).isLt (le_max_right _ _))
        (lt_of_lt_of_le (permMap Q hp.2).isLt (le_max_right _ _))
      if θ.K ≤ (e.1.2 : ℕ) then {(e, 1)} else ∅
    else ∅
  else ∅

private lemma edgeCoordsH_card_le (θ : CorrelatedBernoulliParams)
    (P Q : Matrix (Fin θ.m) (Fin θ.n) ℝ) (p : Fin θ.m × Fin θ.m) :
    (edgeCoordsH θ P Q p).card ≤ 1 := by
  dsimp only [edgeCoordsH]
  split_ifs <;> simp

private lemma mem_edgeCoordsH_of_mem (θ : CorrelatedBernoulliParams)
    {P Q : Matrix (Fin θ.m) (Fin θ.n) ℝ} {p : Fin θ.m × Fin θ.m}
    (hp : p.1 ∈ permRowSet P ∧ p.2 ∈ permRowSet Q)
    (h : (permMap P hp.1 : ℕ) ≠ (permMap Q hp.2 : ℕ))
    (heK : θ.K ≤ ((unorderedCouplingEdge θ (permMap P hp.1) (permMap Q hp.2) h
      (lt_of_lt_of_le (permMap P hp.1).isLt (le_max_right _ _))
      (lt_of_lt_of_le (permMap Q hp.2).isLt (le_max_right _ _))).1.2 : ℕ)) :
    (unorderedCouplingEdge θ (permMap P hp.1) (permMap Q hp.2) h
      (lt_of_lt_of_le (permMap P hp.1).isLt (le_max_right _ _))
      (lt_of_lt_of_le (permMap Q hp.2).isLt (le_max_right _ _)), 1) ∈
      edgeCoordsH θ P Q p := by
  dsimp only [edgeCoordsH]
  rw [dite_eq_left_of_eq_true (eq_true hp), dite_eq_left_of_eq_true (eq_true h),
    ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn heK))]
  simp

private noncomputable def activeCoords (θ : CorrelatedBernoulliParams)
    (P Q : Matrix (Fin θ.m) (Fin θ.n) ℝ) : Finset (CouplingCoord θ) :=
  let U := setSSame P Q ∪ setSSwap P Q
  (setSI θ \ U).biUnion (edgeCoordsI θ) ∪
    ((setSPQ P Q \ U).biUnion (edgeCoordsG θ) ∪
      (setSPQ P Q \ U).biUnion (edgeCoordsH θ P Q))

private lemma permProd_coords_mem_activeCoords (θ : CorrelatedBernoulliParams)
    {P Q : Matrix (Fin θ.m) (Fin θ.n) ℝ}
    (hP : P ∈ partialPermMatrices θ.m θ.n θ.K)
    (hQ : Q ∈ partialPermMatrices θ.m θ.n θ.K)
    {p : Fin θ.m × Fin θ.m}
    (hp : p ∈ setSPQ P Q \ (setSSame P Q ∪ setSSwap P Q)) :
    let hspq := mem_setSPQ_iff.mp (Finset.mem_sdiff.mp hp).1
    let hm1 : (p.1 : ℕ) ≠ (p.2 : ℕ) := fun h ↦ hspq.2.1 (Fin.ext h)
    let hm2 : (permMap P hspq.1.1 : ℕ) ≠ (permMap Q hspq.1.2 : ℕ) :=
      fun h ↦ hspq.2.2 (Fin.ext h)
    let e₁ := unorderedCouplingEdge θ p.1 p.2 hm1
      (lt_of_lt_of_le p.1.isLt (le_max_left _ _)) (lt_of_lt_of_le p.2.isLt (le_max_left _ _))
    let e₂ := unorderedCouplingEdge θ (permMap P hspq.1.1) (permMap Q hspq.1.2) hm2
      (lt_of_lt_of_le (permMap P hspq.1.1).isLt (le_max_right _ _))
      (lt_of_lt_of_le (permMap Q hspq.1.2).isLt (le_max_right _ _))
    (e₁, 0) ∈ activeCoords θ P Q ∧
      (e₂, 1) ∈ activeCoords θ P Q ∧
      ((e₂.1.2 : ℕ) < θ.K → (e₂, 0) ∈ activeCoords θ P Q ∧ (e₂, 2) ∈ activeCoords θ P Q) := by
  intro hspq hm1 hm2 e₁ e₂
  have hcG : (e₁, 0) ∈ activeCoords θ P Q :=
    Finset.mem_union_right _ (Finset.mem_union_left _
      (Finset.mem_biUnion.mpr ⟨p, hp, mem_edgeCoordsG_of_ne θ hm1⟩))
  refine ⟨hcG, ?_⟩
  by_cases heK : θ.K ≤ (e₂.1.2 : ℕ)
  · refine ⟨Finset.mem_union_right _ (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨p, hp, mem_edgeCoordsH_of_mem θ hspq.1 hm2 heK⟩)),
      fun hlt ↦ False.elim ((Nat.not_lt_of_ge heK) hlt)⟩
  · have hlt : (e₂.1.2 : ℕ) < θ.K := Nat.lt_of_not_le heK
    have hmax : max (permMap P hspq.1.1 : ℕ) (permMap Q hspq.1.2 : ℕ) < θ.K := by
      rwa [← unorderedCouplingEdge_snd_val θ _ _ hm2 _ _]
    let a : Fin θ.m := ⟨permMap P hspq.1.1, lt_of_lt_of_le (lt_of_le_of_lt (le_max_left _ _) hmax)
      θ.K_le_m⟩
    let b : Fin θ.m := ⟨permMap Q hspq.1.2, lt_of_lt_of_le (lt_of_le_of_lt (le_max_right _ _) hmax)
      θ.K_le_m⟩
    have haK : (a : ℕ) < θ.K := lt_of_le_of_lt (le_max_left _ _) hmax
    have hbK : (b : ℕ) < θ.K := lt_of_le_of_lt (le_max_right _ _) hmax
    have hab_ne : a ≠ b := fun h ↦ hm2 (congrArg (Fin.val : Fin θ.m → ℕ) h)
    have hab_SI : (a, b) ∈ setSI θ := mem_setSI_iff.mpr ⟨haK, hbK, hab_ne⟩
    have hba_SI : (b, a) ∈ setSI θ := mem_setSI_iff.mpr ⟨hbK, haK, hab_ne.symm⟩
    let U := setSSame P Q ∪ setSSwap P Q
    have hnot_ab_same : (a, b) ∉ setSSame P Q := by
      intro hmem
      rcases mem_setSSame_iff.mp hmem with ⟨_, habPQ, haP, hbQ⟩
      have hi : p.1 = a := permMap_injOn hP hspq.1.1 habPQ.1 (Fin.ext haP.symm)
      have hj : p.2 = b := permMap_injOn hQ hspq.1.2 habPQ.2 (Fin.ext hbQ.symm)
      have hp_eq : p = (a, b) := Prod.ext hi hj
      exact (Finset.mem_sdiff.mp hp).2 (hp_eq ▸ Finset.mem_union_left _ hmem)
    have hnot_ba_swap : (b, a) ∉ setSSwap P Q := by
      intro hmem
      rcases mem_setSSwap_iff.mp hmem with ⟨_, hbaPQ, hbP, haQ⟩
      have hi : p.1 = b := permMap_injOn hP hspq.1.1 hbaPQ.1 (Fin.ext hbP.symm)
      have hj : p.2 = a := permMap_injOn hQ hspq.1.2 hbaPQ.2 (Fin.ext haQ.symm)
      have hp_eq : p = (b, a) := Prod.ext hi hj
      exact (Finset.mem_sdiff.mp hp).2 (hp_eq ▸ Finset.mem_union_right _ hmem)
    have h_or : (a, b) ∈ setSI θ \ U ∨ (b, a) ∈ setSI θ \ U := by
      by_cases h1 : (a, b) ∈ U
      · refine Or.inr (Finset.mem_sdiff.mpr ⟨hba_SI, fun h2 ↦ ?_⟩)
        rcases Finset.mem_union.mp h1 with h1s | h1w
        · exact hnot_ab_same h1s
        · rcases Finset.mem_union.mp h2 with h2s | h2w
          · rcases mem_setSSwap_iff.mp h1w with ⟨_, habPQ, hPa, _⟩
            rcases mem_setSSame_iff.mp h2s with ⟨_, hbaPQ, hPb, _⟩
            exact hab_ne (permMap_injOn hP habPQ.1 hbaPQ.1 (Fin.ext (hPa.trans hPb.symm)))
          · exact hnot_ba_swap h2w
      · exact Or.inl (Finset.mem_sdiff.mpr ⟨hab_SI, h1⟩)
    have hmem_cI : ∀ k : Fin 3, (e₂, k) ∈ activeCoords θ P Q := by
      intro k
      refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ?_)
      rcases h_or with habU | hbaU
      · refine ⟨(a, b), habU, ?_⟩
        have he_eq : unorderedCouplingEdge θ a b hm2
            (lt_of_lt_of_le a.isLt (le_max_left _ _))
            (lt_of_lt_of_le b.isLt (le_max_left _ _)) = e₂ :=
          unorderedCouplingEdge_congr θ _ _ _ _ _ _ (Or.inl ⟨rfl, rfl⟩)
        rw [← he_eq]
        exact mem_edgeCoordsI_of_ne θ hm2 k
      · refine ⟨(b, a), hbaU, ?_⟩
        have he_eq : unorderedCouplingEdge θ b a hm2.symm
            (lt_of_lt_of_le b.isLt (le_max_left _ _))
            (lt_of_lt_of_le a.isLt (le_max_left _ _)) = e₂ :=
          unorderedCouplingEdge_congr θ _ _ _ _ _ _ (Or.inr ⟨rfl, rfl⟩)
        rw [← he_eq]
        exact mem_edgeCoordsI_of_ne θ hm2.symm k
    exact ⟨hmem_cI 1, fun _ ↦ ⟨hmem_cI 0, hmem_cI 2⟩⟩

private lemma discrepancyRV_eq_of_eqOn_activeCoords (θ : CorrelatedBernoulliParams)
    {P Q : Matrix (Fin θ.m) (Fin θ.n) ℝ}
    (hP : P ∈ partialPermMatrices θ.m θ.n θ.K)
    (hQ : Q ∈ partialPermMatrices θ.m θ.n θ.K)
    {ω₁ ω₂ : CouplingCoord θ → Bool}
    (hagree : ∀ c ∈ activeCoords θ P Q, ω₁ c = ω₂ c) :
    discrepancyRV θ P Q ω₁ = discrepancyRV θ P Q ω₂ := by
  classical
  rw [discrepancyRV_eq_diff_sdiff θ hP hQ ω₁, discrepancyRV_eq_diff_sdiff θ hP hQ ω₂]
  congr 1
  · refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hpSI := mem_setSI_iff.mp (Finset.mem_sdiff.mp hp).1
    have hm1 : (p.1 : ℕ) ≠ (p.2 : ℕ) := fun h ↦ hpSI.2.2 (Fin.ext h)
    let e := unorderedCouplingEdge θ p.1 p.2 hm1
      (lt_of_lt_of_le p.1.isLt (le_max_left _ _)) (lt_of_lt_of_le p.2.isLt (le_max_left _ _))
    have hcI : ∀ k : Fin 3, (e, k) ∈ activeCoords θ P Q := fun k ↦
      Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨p, hp, mem_edgeCoordsI_of_ne θ hm1 k⟩)
    have h0 := hagree (e, 0) (hcI 0)
    have h1 := hagree (e, 1) (hcI 1)
    have h2 := hagree (e, 2) (hcI 2)
    rw [coreProd_of_lt _ _ hpSI.1 hpSI.2.1, coreProd_of_lt _ _ hpSI.1 hpSI.2.1,
      zeroDiagSignedAdjMatrix_couplingGraphG_of_ne θ ω₁ hpSI.2.2,
      zeroDiagSignedAdjMatrix_couplingGraphG_of_ne θ ω₂ hpSI.2.2,
      zeroDiagSignedAdjMatrix_couplingGraphH_of_ne θ ω₁
        (fun h ↦ hpSI.2.2 (Fin.ext (congrArg (Fin.val : Fin θ.n → ℕ) h))),
      zeroDiagSignedAdjMatrix_couplingGraphH_of_ne θ ω₂
        (fun h ↦ hpSI.2.2 (Fin.ext (congrArg (Fin.val : Fin θ.n → ℕ) h)))]
    have he_eq : unorderedCouplingEdge θ p.1 p.2 hm1
        (lt_of_lt_of_le (lt_of_lt_of_le hpSI.1 θ.K_le_n) (le_max_right _ _))
        (lt_of_lt_of_le (lt_of_lt_of_le hpSI.2.1 θ.K_le_n) (le_max_right _ _)) = e :=
      unorderedCouplingEdge_congr θ _ _ _ _ _ _ (Or.inl ⟨rfl, rfl⟩)
    rw [he_eq]
    simp [couplingHBool_def, h0, h1, h2]
  · refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hspq := mem_setSPQ_iff.mp (Finset.mem_sdiff.mp hp).1
    have hcoords := permProd_coords_mem_activeCoords θ hP hQ hp
    rcases hcoords with ⟨hc0, hc1, hlt⟩
    rw [permProd_of_mem _ _ hspq.1.1 hspq.1.2, permProd_of_mem _ _ hspq.1.1 hspq.1.2,
      zeroDiagSignedAdjMatrix_couplingGraphG_of_ne θ ω₁ hspq.2.1,
      zeroDiagSignedAdjMatrix_couplingGraphG_of_ne θ ω₂ hspq.2.1,
      zeroDiagSignedAdjMatrix_couplingGraphH_of_ne θ ω₁ hspq.2.2,
      zeroDiagSignedAdjMatrix_couplingGraphH_of_ne θ ω₂ hspq.2.2,
      hagree _ hc0]
    congr 2
    let hm2 : (permMap P hspq.1.1 : ℕ) ≠ (permMap Q hspq.1.2 : ℕ) :=
      fun h ↦ hspq.2.2 (Fin.ext h)
    let e₂ := unorderedCouplingEdge θ (permMap P hspq.1.1) (permMap Q hspq.1.2) hm2
      (lt_of_lt_of_le (permMap P hspq.1.1).isLt (le_max_right _ _))
      (lt_of_lt_of_le (permMap Q hspq.1.2).isLt (le_max_right _ _))
    change couplingHBool θ e₂ ω₁ = couplingHBool θ e₂ ω₂
    have hc1' : (e₂, (1 : Fin 3)) ∈ activeCoords θ P Q := hc1
    rw [couplingHBool_def, couplingHBool_def]
    by_cases heK : (e₂.1.2 : ℕ) < θ.K
    · obtain ⟨h0, h2⟩ := hlt heK
      have h0' : (e₂, (0 : Fin 3)) ∈ activeCoords θ P Q := h0
      have h2' : (e₂, (2 : Fin 3)) ∈ activeCoords θ P Q := h2
      simp only [heK, ↓reduceIte, hagree _ h0', hagree _ hc1', hagree _ h2']
    · simp only [heK, ↓reduceIte, hagree _ hc1']

private lemma activeCoords_card_le_and_branch0_ge (θ : CorrelatedBernoulliParams)
    {q : ℝ} (hq0 : 0 < q) (hqhalf : q < 1 / 2)
    (hp_bnd : ∀ i j, i < j → j < max θ.m θ.n → θ.p i j ∈ Set.Icc q (1 - q))
    (hK : 8 ≤ θ.K)
    {P Q : Matrix (Fin θ.m) (Fin θ.n) ℝ}
    (hP : P ∈ partialPermMatrices θ.m θ.n θ.K)
    (hQ : Q ∈ partialPermMatrices θ.m θ.n θ.K)
    (hne : (P, Q) ≠ (canonicalCoreMatrix θ.m θ.n θ.K, canonicalCoreMatrix θ.m θ.n θ.K)) :
    (activeCoords θ P Q).card ≤ 5 * gammaBound θ P Q ∧
      q * (1 - q) * (betaBound θ P Q / 2) ≤
        ∑ idx : activeCoords θ P Q,
          couplingBernoulliParam θ idx.1 * (1 - couplingBernoulliParam θ idx.1) := by
  classical
  let U := setSSame P Q ∪ setSSwap P Q
  have hSI_bnds := card_setSI_sdiff_bounds θ hP (Q := Q)
  have hSPQ_bnds := card_setSPQ_sdiff_bounds θ hP hQ
  have hbg := beta_pos_and_gamma_le_two_beta θ hK hP hQ hne
  have hcI_le : ((setSI θ \ U).biUnion (edgeCoordsI θ)).card ≤ 3 * (setSI θ \ U).card := by
    calc
      ((setSI θ \ U).biUnion (edgeCoordsI θ)).card
          ≤ ∑ p ∈ setSI θ \ U, (edgeCoordsI θ p).card := Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ setSI θ \ U, 3 := Finset.sum_le_sum fun p _ ↦ edgeCoordsI_card_le θ p
      _ = 3 * (setSI θ \ U).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hcG_le : ((setSPQ P Q \ U).biUnion (edgeCoordsG θ)).card ≤ (setSPQ P Q \ U).card := by
    calc
      ((setSPQ P Q \ U).biUnion (edgeCoordsG θ)).card
          ≤ ∑ p ∈ setSPQ P Q \ U, (edgeCoordsG θ p).card := Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ setSPQ P Q \ U, 1 := Finset.sum_le_sum fun p _ ↦ edgeCoordsG_card_le θ p
      _ = (setSPQ P Q \ U).card := by simp
  have hcH_le : ((setSPQ P Q \ U).biUnion (edgeCoordsH θ P Q)).card ≤ (setSPQ P Q \ U).card := by
    calc
      ((setSPQ P Q \ U).biUnion (edgeCoordsH θ P Q)).card
          ≤ ∑ p ∈ setSPQ P Q \ U, (edgeCoordsH θ P Q p).card := Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ setSPQ P Q \ U, 1 := Finset.sum_le_sum fun p _ ↦ edgeCoordsH_card_le θ P Q p
      _ = (setSPQ P Q \ U).card := by simp
  have hcard_le : ((activeCoords θ P Q).card : ℝ) ≤ 5 * gammaBound θ P Q := by
    have hact_le : (activeCoords θ P Q).card ≤
        3 * (setSI θ \ U).card + 2 * (setSPQ P Q \ U).card := by
      have hu1 := Finset.card_union_le ((setSI θ \ U).biUnion (edgeCoordsI θ))
        ((setSPQ P Q \ U).biUnion (edgeCoordsG θ) ∪ (setSPQ P Q \ U).biUnion (edgeCoordsH θ P Q))
      have hu2 := Finset.card_union_le ((setSPQ P Q \ U).biUnion (edgeCoordsG θ))
        ((setSPQ P Q \ U).biUnion (edgeCoordsH θ P Q))
      change ((setSI θ \ U).biUnion (edgeCoordsI θ) ∪
        ((setSPQ P Q \ U).biUnion (edgeCoordsG θ) ∪
          (setSPQ P Q \ U).biUnion (edgeCoordsH θ P Q))).card ≤ _
      omega
    have hr : ((activeCoords θ P Q).card : ℝ) ≤
        3 * ((setSI θ \ U).card : ℝ) + 2 * ((setSPQ P Q \ U).card : ℝ) := by
      exact_mod_cast hact_le
    linarith [hSI_bnds.2, hSPQ_bnds.2]
  refine ⟨hcard_le, ?_⟩
  let b0 : Finset (CouplingCoord θ) := (setSI θ \ U).biUnion (edgeCoord0 θ)
  have hb0_sub : b0 ⊆ activeCoords θ P Q := by
    intro c hc
    rw [Finset.mem_biUnion] at hc
    rcases hc with ⟨p, hp, hcp⟩
    exact Finset.mem_union_left _
      (Finset.mem_biUnion.mpr ⟨p, hp, edgeCoord0_subset_edgeCoordsI θ p hcp⟩)
  have hSI_le_2b0 : (setSI θ \ U).card ≤ 2 * b0.card := by
    have hsub : setSI θ \ U ⊆ b0.biUnion fun c ↦
        Finset.univ.filter fun p : Fin θ.m × Fin θ.m ↦
          c.2 = 0 ∧ (p.1 : ℕ) = (c.1.1.1 : ℕ) ∧ (p.2 : ℕ) = (c.1.1.2 : ℕ) ∨
          c.2 = 0 ∧ (p.1 : ℕ) = (c.1.1.2 : ℕ) ∧ (p.2 : ℕ) = (c.1.1.1 : ℕ) := by
      intro p hp
      have hpSI := mem_setSI_iff.mp (Finset.mem_sdiff.mp hp).1
      have hm1 : (p.1 : ℕ) ≠ (p.2 : ℕ) := fun h ↦ hpSI.2.2 (Fin.ext h)
      let e := unorderedCouplingEdge θ p.1 p.2 hm1
        (lt_of_lt_of_le p.1.isLt (le_max_left _ _)) (lt_of_lt_of_le p.2.isLt (le_max_left _ _))
      rw [Finset.mem_biUnion]
      refine ⟨(e, 0), ?_, ?_⟩
      · refine Finset.mem_biUnion.mpr ⟨p, hp, ?_⟩
        dsimp only [edgeCoord0]
        rw [dite_eq_left_of_eq_true (eq_true hm1)]
        simp [e]
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ p, ?_⟩
        dsimp only [e]
        rw [unorderedCouplingEdge_def]
        split_ifs <;> simp
    refine (Finset.card_le_card hsub).trans ((Finset.card_biUnion_le).trans ?_)
    calc
      ∑ c ∈ b0, (Finset.univ.filter fun p : Fin θ.m × Fin θ.m ↦
          c.2 = 0 ∧ (p.1 : ℕ) = (c.1.1.1 : ℕ) ∧ (p.2 : ℕ) = (c.1.1.2 : ℕ) ∨
          c.2 = 0 ∧ (p.1 : ℕ) = (c.1.1.2 : ℕ) ∧ (p.2 : ℕ) = (c.1.1.1 : ℕ)).card
          ≤ ∑ _c ∈ b0, 2 := by
            refine Finset.sum_le_sum fun c _ ↦ ?_
            have hsub2 : Finset.univ.filter (fun p : Fin θ.m × Fin θ.m ↦
                c.2 = 0 ∧ (p.1 : ℕ) = (c.1.1.1 : ℕ) ∧ (p.2 : ℕ) = (c.1.1.2 : ℕ) ∨
                c.2 = 0 ∧ (p.1 : ℕ) = (c.1.1.2 : ℕ) ∧ (p.2 : ℕ) = (c.1.1.1 : ℕ)) ⊆
                if h1 : (c.1.1.1 : ℕ) < θ.m ∧ (c.1.1.2 : ℕ) < θ.m then
                  {(⟨c.1.1.1, h1.1⟩, ⟨c.1.1.2, h1.2⟩), (⟨c.1.1.2, h1.2⟩, ⟨c.1.1.1, h1.1⟩)}
                else ∅ := by
              intro p hp
              rw [Finset.mem_filter] at hp
              rcases hp.2 with ⟨_, hp1, hp2⟩ | ⟨_, hp1, hp2⟩
              · have hm1 : (c.1.1.1 : ℕ) < θ.m := hp1 ▸ p.1.isLt
                have hm2 : (c.1.1.2 : ℕ) < θ.m := hp2 ▸ p.2.isLt
                rw [dite_eq_left_of_eq_true (eq_true ⟨hm1, hm2⟩)]
                simp only [Finset.mem_insert, Finset.mem_singleton]
                exact Or.inl (Prod.ext (Fin.ext hp1) (Fin.ext hp2))
              · have hm1 : (c.1.1.1 : ℕ) < θ.m := hp2 ▸ p.2.isLt
                have hm2 : (c.1.1.2 : ℕ) < θ.m := hp1 ▸ p.1.isLt
                rw [dite_eq_left_of_eq_true (eq_true ⟨hm1, hm2⟩)]
                simp only [Finset.mem_insert, Finset.mem_singleton]
                exact Or.inr (Prod.ext (Fin.ext hp1) (Fin.ext hp2))
            refine (Finset.card_le_card hsub2).trans ?_
            split_ifs
            · exact (Finset.card_insert_le _ _).trans (by simp)
            · exact Nat.zero_le 2
      _ = 2 * b0.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hvar_sub : ∑ idx ∈ b0,
      couplingBernoulliParam θ idx * (1 - couplingBernoulliParam θ idx) ≤
      ∑ idx : activeCoords θ P Q,
        couplingBernoulliParam θ idx.1 * (1 - couplingBernoulliParam θ idx.1) := by
    rw [Finset.sum_coe_sort (activeCoords θ P Q)
      (fun idx ↦ couplingBernoulliParam θ idx * (1 - couplingBernoulliParam θ idx))]
    exact Finset.sum_le_sum_of_subset_of_nonneg hb0_sub fun idx _ _ ↦ by
      have h := couplingBernoulliParam_mem_Icc θ idx
      exact mul_nonneg h.1 (sub_nonneg.mpr h.2)
  have hvar_b0 : q * (1 - q) * (b0.card : ℝ) ≤
      ∑ idx ∈ b0, couplingBernoulliParam θ idx * (1 - couplingBernoulliParam θ idx) := by
    calc
      q * (1 - q) * (b0.card : ℝ)
          = ∑ _idx ∈ b0, q * (1 - q) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ idx ∈ b0, couplingBernoulliParam θ idx * (1 - couplingBernoulliParam θ idx) := by
        refine Finset.sum_le_sum fun idx hidx ↦ ?_
        rw [Finset.mem_biUnion] at hidx
        rcases hidx with ⟨p, _, hidxp⟩
        dsimp only [edgeCoord0] at hidxp
        by_cases h : (p.1 : ℕ) ≠ (p.2 : ℕ)
        · rw [dite_eq_left_of_eq_true (eq_true h), Finset.mem_singleton] at hidxp
          subst hidxp
          let e := unorderedCouplingEdge θ p.1 p.2 h
            (lt_of_lt_of_le p.1.isLt (le_max_left _ _))
            (lt_of_lt_of_le p.2.isLt (le_max_left _ _))
          have hp_cc := hp_bnd e.1.1 e.1.2 e.2 e.1.2.isLt
          have hr : couplingBernoulliParam θ (e, 0) = θ.p e.1.1 e.1.2 := rfl
          rw [hr]
          nlinarith [hp_cc.1, hp_cc.2]
        · rw [dite_eq_right_iff.mpr fun h' ↦ False.elim (h h')] at hidxp
          exact False.elim (Finset.notMem_empty idx hidxp)
  have hb0_ge : betaBound θ P Q / 2 ≤ (b0.card : ℝ) := by
    have hr : ((setSI θ \ U).card : ℝ) ≤ 2 * (b0.card : ℝ) := by exact_mod_cast hSI_le_2b0
    linarith [hSI_bnds.1]
  have hqq : 0 ≤ q * (1 - q) := mul_nonneg hq0.le (by linarith)
  calc
    q * (1 - q) * (betaBound θ P Q / 2)
        ≤ q * (1 - q) * (b0.card : ℝ) := mul_le_mul_of_nonneg_left hb0_ge hqq
    _ ≤ ∑ idx ∈ b0, couplingBernoulliParam θ idx * (1 - couplingBernoulliParam θ idx) := hvar_b0
    _ ≤ ∑ idx : activeCoords θ P Q,
          couplingBernoulliParam θ idx.1 * (1 - couplingBernoulliParam θ idx.1) := hvar_sub

private lemma discrepancyRV_eq_diff_full (θ : CorrelatedBernoulliParams)
    {P Q : Matrix (Fin θ.m) (Fin θ.n) ℝ}
    (hP : P ∈ partialPermMatrices θ.m θ.n θ.K)
    (hQ : Q ∈ partialPermMatrices θ.m θ.n θ.K)
    (ω : CouplingCoord θ → Bool) :
    let A := zeroDiagSignedAdjMatrix (couplingGraphG θ ω)
    let B := zeroDiagSignedAdjMatrix (couplingGraphH θ ω)
    discrepancyRV θ P Q ω =
      (∑ p ∈ setSI θ, coreProd θ A B p) - (∑ p ∈ setSPQ P Q, permProd θ A B P Q p) := by
  have h1 := discrepancyRV_eq_diff_sdiff θ hP hQ ω
  have hI_split := Finset.sum_sdiff (setSSame_union_setSSwap_subset_setSI (θ := θ) P Q)
    (f := fun p ↦ coreProd θ (zeroDiagSignedAdjMatrix (couplingGraphG θ ω))
      (zeroDiagSignedAdjMatrix (couplingGraphH θ ω)) p)
  have hPQ_split := Finset.sum_sdiff (setSSame_union_setSSwap_subset_setSPQ (θ := θ) P Q)
    (f := fun p ↦ permProd θ (zeroDiagSignedAdjMatrix (couplingGraphG θ ω))
      (zeroDiagSignedAdjMatrix (couplingGraphH θ ω)) P Q p)
  have hU : (∑ p ∈ setSSame P Q ∪ setSSwap P Q,
      coreProd θ (zeroDiagSignedAdjMatrix (couplingGraphG θ ω))
        (zeroDiagSignedAdjMatrix (couplingGraphH θ ω)) p) =
      ∑ p ∈ setSSame P Q ∪ setSSwap P Q,
        permProd θ (zeroDiagSignedAdjMatrix (couplingGraphG θ ω))
          (zeroDiagSignedAdjMatrix (couplingGraphH θ ω)) P Q p := by
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hpSI := mem_setSI_iff.mp (setSSame_union_setSSwap_subset_setSI P Q hp)
    have hpSPQ := (mem_setSPQ_iff.mp (setSSame_union_setSSwap_subset_setSPQ P Q hp)).1
    rw [coreProd_of_lt _ _ hpSI.1 hpSI.2.1, permProd_of_mem _ _ hpSPQ.1 hpSPQ.2]
    congr 1
    rcases Finset.mem_union.mp hp with hs | hw
    · rcases mem_setSSame_iff.mp hs with ⟨_, _, h1', h2'⟩
      have he1 : permMap P hpSPQ.1 = ⟨p.1, lt_of_lt_of_le hpSI.1 θ.K_le_n⟩ := Fin.ext h1'
      have he2 : permMap Q hpSPQ.2 = ⟨p.2, lt_of_lt_of_le hpSI.2.1 θ.K_le_n⟩ := Fin.ext h2'
      rw [he1, he2]
    · rcases mem_setSSwap_iff.mp hw with ⟨_, _, h1', h2'⟩
      have he1 : permMap P hpSPQ.1 = ⟨p.2, lt_of_lt_of_le hpSI.2.1 θ.K_le_n⟩ := Fin.ext h1'
      have he2 : permMap Q hpSPQ.2 = ⟨p.1, lt_of_lt_of_le hpSI.1 θ.K_le_n⟩ := Fin.ext h2'
      rw [he1, he2]
      exact (zeroDiagSignedAdjMatrix_isSymm (couplingGraphH θ ω)).apply _ _
  linarith

private lemma abs_sum_sub_sum_le_of_eq {θ : CorrelatedBernoulliParams}
    (s : Finset (Fin θ.m × Fin θ.m))
    (f g : Fin θ.m × Fin θ.m → ℝ) (t : Finset (Fin θ.m × Fin θ.m))
    (hf_eq : ∀ p ∈ s, p ∉ t → f p = g p)
    (hdiff : ∀ p ∈ s ∩ t, |f p - g p| ≤ 2) :
    |(∑ p ∈ s, f p) - ∑ p ∈ s, g p| ≤ 2 * (t.card : ℝ) := by
  classical
  have hsub : (∑ p ∈ s, f p) - ∑ p ∈ s, g p = ∑ p ∈ s ∩ t, (f p - g p) := by
    rw [← Finset.sum_sub_distrib]
    symm
    refine Finset.sum_subset (Finset.inter_subset_left) fun p hp hnot ↦ ?_
    have hpnt : p ∉ t := fun hpt ↦ hnot (Finset.mem_inter.mpr ⟨hp, hpt⟩)
    rw [hf_eq p hp hpnt, sub_self]
  rw [hsub]
  calc
    |∑ p ∈ s ∩ t, (f p - g p)| ≤ ∑ p ∈ s ∩ t, |f p - g p| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p ∈ s ∩ t, (2 : ℝ) := Finset.sum_le_sum hdiff
    _ = 2 * ((s ∩ t).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ 2 * (t.card : ℝ) :=
        mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_right))
          zero_le_two

private lemma discrepancyRV_flip_abs_le (θ : CorrelatedBernoulliParams)
    {P Q : Matrix (Fin θ.m) (Fin θ.n) ℝ}
    (hP : P ∈ partialPermMatrices θ.m θ.n θ.K)
    (hQ : Q ∈ partialPermMatrices θ.m θ.n θ.K)
    (idx₀ : CouplingCoord θ) (ω₁ ω₂ : CouplingCoord θ → Bool)
    (hagree : ∀ idx, idx ≠ idx₀ → ω₁ idx = ω₂ idx) :
    |discrepancyRV θ P Q ω₁ - discrepancyRV θ P Q ω₂| ≤ 8 := by
  classical
  rw [discrepancyRV_eq_diff_full θ hP hQ ω₁, discrepancyRV_eq_diff_full θ hP hQ ω₂]
  have hdiff_sub :
      |(∑ p ∈ setSI θ, coreProd θ (zeroDiagSignedAdjMatrix (couplingGraphG θ ω₁))
          (zeroDiagSignedAdjMatrix (couplingGraphH θ ω₁)) p) -
        (∑ p ∈ setSPQ P Q, permProd θ (zeroDiagSignedAdjMatrix (couplingGraphG θ ω₁))
          (zeroDiagSignedAdjMatrix (couplingGraphH θ ω₁)) P Q p) -
        ((∑ p ∈ setSI θ, coreProd θ (zeroDiagSignedAdjMatrix (couplingGraphG θ ω₂))
          (zeroDiagSignedAdjMatrix (couplingGraphH θ ω₂)) p) -
        (∑ p ∈ setSPQ P Q, permProd θ (zeroDiagSignedAdjMatrix (couplingGraphG θ ω₂))
          (zeroDiagSignedAdjMatrix (couplingGraphH θ ω₂)) P Q p))| ≤
      |(∑ p ∈ setSI θ, coreProd θ (zeroDiagSignedAdjMatrix (couplingGraphG θ ω₁))
          (zeroDiagSignedAdjMatrix (couplingGraphH θ ω₁)) p) -
        (∑ p ∈ setSI θ, coreProd θ (zeroDiagSignedAdjMatrix (couplingGraphG θ ω₂))
          (zeroDiagSignedAdjMatrix (couplingGraphH θ ω₂)) p)| +
      |(∑ p ∈ setSPQ P Q, permProd θ (zeroDiagSignedAdjMatrix (couplingGraphG θ ω₁))
          (zeroDiagSignedAdjMatrix (couplingGraphH θ ω₁)) P Q p) -
        (∑ p ∈ setSPQ P Q, permProd θ (zeroDiagSignedAdjMatrix (couplingGraphG θ ω₂))
          (zeroDiagSignedAdjMatrix (couplingGraphH θ ω₂)) P Q p)| := by
    have heq :
        (∑ p ∈ setSI θ, coreProd θ (zeroDiagSignedAdjMatrix (couplingGraphG θ ω₁))
          (zeroDiagSignedAdjMatrix (couplingGraphH θ ω₁)) p) -
        (∑ p ∈ setSPQ P Q, permProd θ (zeroDiagSignedAdjMatrix (couplingGraphG θ ω₁))
          (zeroDiagSignedAdjMatrix (couplingGraphH θ ω₁)) P Q p) -
        ((∑ p ∈ setSI θ, coreProd θ (zeroDiagSignedAdjMatrix (couplingGraphG θ ω₂))
          (zeroDiagSignedAdjMatrix (couplingGraphH θ ω₂)) p) -
        (∑ p ∈ setSPQ P Q, permProd θ (zeroDiagSignedAdjMatrix (couplingGraphG θ ω₂))
          (zeroDiagSignedAdjMatrix (couplingGraphH θ ω₂)) P Q p)) =
        ((∑ p ∈ setSI θ, coreProd θ (zeroDiagSignedAdjMatrix (couplingGraphG θ ω₁))
          (zeroDiagSignedAdjMatrix (couplingGraphH θ ω₁)) p) -
        (∑ p ∈ setSI θ, coreProd θ (zeroDiagSignedAdjMatrix (couplingGraphG θ ω₂))
          (zeroDiagSignedAdjMatrix (couplingGraphH θ ω₂)) p)) -
        ((∑ p ∈ setSPQ P Q, permProd θ (zeroDiagSignedAdjMatrix (couplingGraphG θ ω₁))
          (zeroDiagSignedAdjMatrix (couplingGraphH θ ω₁)) P Q p) -
        (∑ p ∈ setSPQ P Q, permProd θ (zeroDiagSignedAdjMatrix (couplingGraphG θ ω₂))
          (zeroDiagSignedAdjMatrix (couplingGraphH θ ω₂)) P Q p)) := by ring
    rw [heq]
    exact abs_sub _ _
  let e₀ := idx₀.1
  let sameEdge : ℕ → ℕ → Prop := fun u v ↦
    u = (e₀.1.1 : ℕ) ∧ v = (e₀.1.2 : ℕ) ∨ u = (e₀.1.2 : ℕ) ∧ v = (e₀.1.1 : ℕ)
  have hA_eq : ∀ {i j : Fin θ.m} (hij : i ≠ j),
      (idx₀.2 ≠ 0 ∨ ¬sameEdge i j) →
      zeroDiagSignedAdjMatrix (couplingGraphG θ ω₁) i j =
        zeroDiagSignedAdjMatrix (couplingGraphG θ ω₂) i j := by
    intro i j hij hcond
    rw [zeroDiagSignedAdjMatrix_couplingGraphG_of_ne θ ω₁ hij,
      zeroDiagSignedAdjMatrix_couplingGraphG_of_ne θ ω₂ hij]
    have hm : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hij (Fin.ext h)
    let e := unorderedCouplingEdge θ i j hm
      (lt_of_lt_of_le i.isLt (le_max_left _ _)) (lt_of_lt_of_le j.isLt (le_max_left _ _))
    have hne : (e, (0 : Fin 3)) ≠ idx₀ := by
      intro heq
      have hfst : e = e₀ := congrArg Prod.fst heq
      have hsnd : (0 : Fin 3) = idx₀.2 := congrArg Prod.snd heq
      rcases hcond with hk | hpair
      · exact hk hsnd.symm
      · apply hpair
        have hmin := congrArg (fun x : CouplingEdge θ ↦ (x.1.1 : ℕ)) hfst
        have hmax := congrArg (fun x : CouplingEdge θ ↦ (x.1.2 : ℕ)) hfst
        rw [unorderedCouplingEdge_fst_val] at hmin
        rw [unorderedCouplingEdge_snd_val] at hmax
        dsimp only [sameEdge]
        omega
    rw [hagree _ hne]
  have hB_eq : ∀ {i j : Fin θ.n} (hij : i ≠ j),
      ((idx₀.2 = 0 ∧ (θ.K ≤ (e₀.1.2 : ℕ) ∨ ω₁ (e₀, 1) = ω₁ (e₀, 2))) ∨
        ¬sameEdge i j) →
      zeroDiagSignedAdjMatrix (couplingGraphH θ ω₁) i j =
        zeroDiagSignedAdjMatrix (couplingGraphH θ ω₂) i j := by
    intro i j hij hcond
    rw [zeroDiagSignedAdjMatrix_couplingGraphH_of_ne θ ω₁ hij,
      zeroDiagSignedAdjMatrix_couplingGraphH_of_ne θ ω₂ hij]
    have hm : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hij (Fin.ext h)
    let e := unorderedCouplingEdge θ i j hm
      (lt_of_lt_of_le i.isLt (le_max_right _ _)) (lt_of_lt_of_le j.isLt (le_max_right _ _))
    change boolSign (couplingHBool θ e ω₁) = boolSign (couplingHBool θ e ω₂)
    by_cases he : e = e₀
    · rcases hcond with ⟨hk0, hor⟩ | hpair
      · have hk1 : (e, (1 : Fin 3)) ≠ idx₀ := fun h ↦ by
          have hs : (1 : Fin 3) = 0 := (congrArg Prod.snd h).trans hk0
          cases hs
        have hk2 : (e, (2 : Fin 3)) ≠ idx₀ := fun h ↦ by
          have hs : (2 : Fin 3) = 0 := (congrArg Prod.snd h).trans hk0
          cases hs
        have h1_eq : ω₁ (e₀, 1) = ω₂ (e₀, 1) := he ▸ hagree _ hk1
        have h2_eq : ω₁ (e₀, 2) = ω₂ (e₀, 2) := he ▸ hagree _ hk2
        rw [he, couplingHBool_def, couplingHBool_def]
        rcases hor with heK | h12
        · have hnot : ¬((e₀.1.2 : ℕ) < θ.K) := Nat.not_lt_of_ge heK
          simp only [hnot, ↓reduceIte, h1_eq]
        · rw [← h1_eq, ← h2_eq, ← h12]
          split_ifs <;> rfl
      · exfalso
        apply hpair
        have hmin := congrArg (fun x : CouplingEdge θ ↦ (x.1.1 : ℕ)) he
        have hmax := congrArg (fun x : CouplingEdge θ ↦ (x.1.2 : ℕ)) he
        rw [unorderedCouplingEdge_fst_val] at hmin
        rw [unorderedCouplingEdge_snd_val] at hmax
        dsimp only [sameEdge]
        omega
    · have hk0 : (e, (0 : Fin 3)) ≠ idx₀ := fun h ↦ he (congrArg Prod.fst h)
      have hk1 : (e, (1 : Fin 3)) ≠ idx₀ := fun h ↦ he (congrArg Prod.fst h)
      have hk2 : (e, (2 : Fin 3)) ≠ idx₀ := fun h ↦ he (congrArg Prod.fst h)
      rw [couplingHBool_def, couplingHBool_def, hagree _ hk0, hagree _ hk1, hagree _ hk2]
  let tG : Finset (Fin θ.m × Fin θ.m) :=
    if h : (e₀.1.1 : ℕ) < θ.m ∧ (e₀.1.2 : ℕ) < θ.m then
      {(⟨e₀.1.1, h.1⟩, ⟨e₀.1.2, h.2⟩), (⟨e₀.1.2, h.2⟩, ⟨e₀.1.1, h.1⟩)}
    else ∅
  have htG_card : tG.card ≤ 2 := by
    dsimp only [tG]
    split_ifs
    · exact (Finset.card_insert_le _ _).trans (by simp)
    · exact Nat.zero_le 2
  have hmem_tG : ∀ p : Fin θ.m × Fin θ.m, sameEdge p.1 p.2 → p ∈ tG := by
    intro p hp
    dsimp only [tG, sameEdge] at hp ⊢
    rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hm : (e₀.1.1 : ℕ) < θ.m ∧ (e₀.1.2 : ℕ) < θ.m := ⟨h1 ▸ p.1.isLt, h2 ▸ p.2.isLt⟩
      rw [dite_eq_left_of_eq_true (eq_true hm)]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact Or.inl (Prod.ext (Fin.ext (by simp [h1])) (Fin.ext (by simp [h2])))
    · have hm : (e₀.1.1 : ℕ) < θ.m ∧ (e₀.1.2 : ℕ) < θ.m := ⟨h2 ▸ p.2.isLt, h1 ▸ p.1.isLt⟩
      rw [dite_eq_left_of_eq_true (eq_true hm)]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact Or.inr (Prod.ext (Fin.ext (by simp [h1])) (Fin.ext (by simp [h2])))
  let tH : Finset (Fin θ.m × Fin θ.m) :=
    (setSPQ P Q).filter fun p ↦
      if hp : p.1 ∈ permRowSet P ∧ p.2 ∈ permRowSet Q then
        sameEdge (permMap P hp.1) (permMap Q hp.2)
      else False
  have htH_card : tH.card ≤ 2 := by
    have hsub : tH ⊆
        (if h : (e₀.1.1 : ℕ) < θ.n ∧ (e₀.1.2 : ℕ) < θ.n then
          let s1 := (setSPQ P Q).filter fun p ↦
            if hp : p.1 ∈ permRowSet P ∧ p.2 ∈ permRowSet Q then
              permMap P hp.1 = ⟨e₀.1.1, h.1⟩ ∧ permMap Q hp.2 = ⟨e₀.1.2, h.2⟩
            else False
          let s2 := (setSPQ P Q).filter fun p ↦
            if hp : p.1 ∈ permRowSet P ∧ p.2 ∈ permRowSet Q then
              permMap P hp.1 = ⟨e₀.1.2, h.2⟩ ∧ permMap Q hp.2 = ⟨e₀.1.1, h.1⟩
            else False
          s1 ∪ s2
        else ∅) := by
      intro p hp
      obtain ⟨hpS, hcond⟩ := Finset.mem_filter.mp hp
      have hpPQ := (mem_setSPQ_iff.mp hpS).1
      rw [dite_eq_left_of_eq_true (eq_true hpPQ)] at hcond
      rcases hcond with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hn : (e₀.1.1 : ℕ) < θ.n ∧ (e₀.1.2 : ℕ) < θ.n :=
          ⟨h1 ▸ (permMap P hpPQ.1).isLt, h2 ▸ (permMap Q hpPQ.2).isLt⟩
        rw [dite_eq_left_of_eq_true (eq_true hn), Finset.mem_union]
        refine Or.inl (Finset.mem_filter.mpr ⟨hpS, ?_⟩)
        rw [dite_eq_left_of_eq_true (eq_true hpPQ)]
        exact ⟨Fin.ext h1, Fin.ext h2⟩
      · have hn : (e₀.1.1 : ℕ) < θ.n ∧ (e₀.1.2 : ℕ) < θ.n :=
          ⟨h2 ▸ (permMap Q hpPQ.2).isLt, h1 ▸ (permMap P hpPQ.1).isLt⟩
        rw [dite_eq_left_of_eq_true (eq_true hn), Finset.mem_union]
        refine Or.inr (Finset.mem_filter.mpr ⟨hpS, ?_⟩)
        rw [dite_eq_left_of_eq_true (eq_true hpPQ)]
        exact ⟨Fin.ext h1, Fin.ext h2⟩
    refine (Finset.card_le_card hsub).trans ?_
    split_ifs with hn
    · have hcard1 : ((setSPQ P Q).filter fun p ↦
          if hp : p.1 ∈ permRowSet P ∧ p.2 ∈ permRowSet Q then
            permMap P hp.1 = ⟨e₀.1.1, hn.1⟩ ∧ permMap Q hp.2 = ⟨e₀.1.2, hn.2⟩
          else False).card ≤ 1 := Finset.card_le_one.mpr fun p₁ hp₁ p₂ hp₂ ↦ by
        obtain ⟨_, hc₁⟩ := Finset.mem_filter.mp hp₁
        obtain ⟨_, hc₂⟩ := Finset.mem_filter.mp hp₂
        split_ifs at hc₁ hc₂ with h1 h2
        exact Prod.ext (permMap_injOn hP h1.1 h2.1 (hc₁.1.trans hc₂.1.symm))
          (permMap_injOn hQ h1.2 h2.2 (hc₁.2.trans hc₂.2.symm))
      have hcard2 : ((setSPQ P Q).filter fun p ↦
          if hp : p.1 ∈ permRowSet P ∧ p.2 ∈ permRowSet Q then
            permMap P hp.1 = ⟨e₀.1.2, hn.2⟩ ∧ permMap Q hp.2 = ⟨e₀.1.1, hn.1⟩
          else False).card ≤ 1 := Finset.card_le_one.mpr fun p₁ hp₁ p₂ hp₂ ↦ by
        obtain ⟨_, hc₁⟩ := Finset.mem_filter.mp hp₁
        obtain ⟨_, hc₂⟩ := Finset.mem_filter.mp hp₂
        split_ifs at hc₁ hc₂ with h1 h2
        exact Prod.ext (permMap_injOn hP h1.1 h2.1 (hc₁.1.trans hc₂.1.symm))
          (permMap_injOn hQ h1.2 h2.2 (hc₁.2.trans hc₂.2.symm))
      exact (Finset.card_union_le _ _).trans (by omega)
    · exact Nat.zero_le 2
  have hcore_abs : ∀ ω p, p ∈ setSI θ →
      |coreProd θ (zeroDiagSignedAdjMatrix (couplingGraphG θ ω))
        (zeroDiagSignedAdjMatrix (couplingGraphH θ ω)) p| = 1 := fun ω p hp ↦ by
    have hpSI := mem_setSI_iff.mp hp
    rw [coreProd_of_lt _ _ hpSI.1 hpSI.2.1,
      zeroDiagSignedAdjMatrix_couplingGraphG_of_ne θ ω hpSI.2.2,
      zeroDiagSignedAdjMatrix_couplingGraphH_of_ne θ ω
        (fun h ↦ hpSI.2.2 (Fin.ext (congrArg (Fin.val : Fin θ.n → ℕ) h))),
      abs_mul, boolSign_abs_eq_one, boolSign_abs_eq_one, mul_one]
  have hperm_abs : ∀ ω p, p ∈ setSPQ P Q →
      |permProd θ (zeroDiagSignedAdjMatrix (couplingGraphG θ ω))
        (zeroDiagSignedAdjMatrix (couplingGraphH θ ω)) P Q p| = 1 := fun ω p hp ↦ by
    have hspq := mem_setSPQ_iff.mp hp
    rw [permProd_of_mem _ _ hspq.1.1 hspq.1.2,
      zeroDiagSignedAdjMatrix_couplingGraphG_of_ne θ ω hspq.2.1,
      zeroDiagSignedAdjMatrix_couplingGraphH_of_ne θ ω hspq.2.2,
      abs_mul, boolSign_abs_eq_one, boolSign_abs_eq_one, mul_one]
  have hSI_le4 : |(∑ p ∈ setSI θ, coreProd θ (zeroDiagSignedAdjMatrix (couplingGraphG θ ω₁))
        (zeroDiagSignedAdjMatrix (couplingGraphH θ ω₁)) p) -
      ∑ p ∈ setSI θ, coreProd θ (zeroDiagSignedAdjMatrix (couplingGraphG θ ω₂))
        (zeroDiagSignedAdjMatrix (couplingGraphH θ ω₂)) p| ≤ 4 := by
    have h := abs_sum_sub_sum_le_of_eq (setSI θ)
      (coreProd θ (zeroDiagSignedAdjMatrix (couplingGraphG θ ω₁))
        (zeroDiagSignedAdjMatrix (couplingGraphH θ ω₁)))
      (coreProd θ (zeroDiagSignedAdjMatrix (couplingGraphG θ ω₂))
        (zeroDiagSignedAdjMatrix (couplingGraphH θ ω₂))) tG
      (fun p hp hpnot ↦ by
        have hpSI := mem_setSI_iff.mp hp
        have hns : ¬sameEdge p.1 p.2 := fun hs ↦ hpnot (hmem_tG p hs)
        rw [coreProd_of_lt _ _ hpSI.1 hpSI.2.1, coreProd_of_lt _ _ hpSI.1 hpSI.2.1,
          hA_eq hpSI.2.2 (Or.inr hns),
          hB_eq (fun h ↦ hpSI.2.2 (Fin.ext (congrArg (Fin.val : Fin θ.n → ℕ) h))) (Or.inr hns)])
      (fun p hp ↦ (abs_sub _ _).trans (by
        have hpS := (Finset.mem_inter.mp hp).1
        rw [hcore_abs ω₁ p hpS, hcore_abs ω₂ p hpS]; norm_num))
    have ht : (tG.card : ℝ) ≤ 2 := by exact_mod_cast htG_card
    linarith
  have hSPQ_le8 : |(∑ p ∈ setSPQ P Q, permProd θ (zeroDiagSignedAdjMatrix (couplingGraphG θ ω₁))
        (zeroDiagSignedAdjMatrix (couplingGraphH θ ω₁)) P Q p) -
      ∑ p ∈ setSPQ P Q, permProd θ (zeroDiagSignedAdjMatrix (couplingGraphG θ ω₂))
        (zeroDiagSignedAdjMatrix (couplingGraphH θ ω₂)) P Q p| ≤ 8 := by
    have h := abs_sum_sub_sum_le_of_eq (setSPQ P Q)
      (permProd θ (zeroDiagSignedAdjMatrix (couplingGraphG θ ω₁))
        (zeroDiagSignedAdjMatrix (couplingGraphH θ ω₁)) P Q)
      (permProd θ (zeroDiagSignedAdjMatrix (couplingGraphG θ ω₂))
        (zeroDiagSignedAdjMatrix (couplingGraphH θ ω₂)) P Q) (tG ∪ tH)
      (fun p hp hpnot ↦ by
        have hspq := mem_setSPQ_iff.mp hp
        have hnsG : ¬sameEdge p.1 p.2 :=
          fun hs ↦ hpnot (Finset.mem_union_left _ (hmem_tG p hs))
        have hnsH : ¬sameEdge (permMap P hspq.1.1) (permMap Q hspq.1.2) := fun hs ↦ by
          apply hpnot
          refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, ?_⟩)
          rwa [dite_eq_left_of_eq_true (eq_true hspq.1)]
        rw [permProd_of_mem _ _ hspq.1.1 hspq.1.2, permProd_of_mem _ _ hspq.1.1 hspq.1.2,
          hA_eq hspq.2.1 (Or.inr hnsG), hB_eq hspq.2.2 (Or.inr hnsH)])
      (fun p hp ↦ (abs_sub _ _).trans (by
        have hpS := (Finset.mem_inter.mp hp).1
        rw [hperm_abs ω₁ p hpS, hperm_abs ω₂ p hpS]; norm_num))
    have ht : ((tG ∪ tH).card : ℝ) ≤ 4 := by
      have hc : (tG ∪ tH).card ≤ 4 := (Finset.card_union_le tG tH).trans (by omega)
      exact_mod_cast hc
    linarith
  by_cases hk0 : idx₀.2 = 0
  · by_cases heK : θ.K ≤ (e₀.1.2 : ℕ)
    · have hSI0 : (∑ p ∈ setSI θ, coreProd θ (zeroDiagSignedAdjMatrix (couplingGraphG θ ω₁))
            (zeroDiagSignedAdjMatrix (couplingGraphH θ ω₁)) p) -
          ∑ p ∈ setSI θ, coreProd θ (zeroDiagSignedAdjMatrix (couplingGraphG θ ω₂))
            (zeroDiagSignedAdjMatrix (couplingGraphH θ ω₂)) p = 0 := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_eq_zero fun p hp ↦ ?_
        have hpSI := mem_setSI_iff.mp hp
        have hns : ¬sameEdge p.1 p.2 := fun hs ↦ by
          dsimp only [sameEdge] at hs
          rcases hs with ⟨_, h2⟩ | ⟨h1, _⟩ <;> omega
        rw [coreProd_of_lt _ _ hpSI.1 hpSI.2.1, coreProd_of_lt _ _ hpSI.1 hpSI.2.1,
          hA_eq hpSI.2.2 (Or.inr hns),
          hB_eq (fun h ↦ hpSI.2.2 (Fin.ext (congrArg (Fin.val : Fin θ.n → ℕ) h)))
            (Or.inl ⟨hk0, Or.inl heK⟩),
          sub_self]
      rw [hSI0, abs_zero, zero_add] at hdiff_sub
      linarith
    · by_cases h12 : ω₁ (e₀, 1) = ω₁ (e₀, 2)
      · have hSPQ4 : |(∑ p ∈ setSPQ P Q,
            permProd θ (zeroDiagSignedAdjMatrix (couplingGraphG θ ω₁))
              (zeroDiagSignedAdjMatrix (couplingGraphH θ ω₁)) P Q p) -
          ∑ p ∈ setSPQ P Q, permProd θ (zeroDiagSignedAdjMatrix (couplingGraphG θ ω₂))
              (zeroDiagSignedAdjMatrix (couplingGraphH θ ω₂)) P Q p| ≤ 4 := by
          have h := abs_sum_sub_sum_le_of_eq (setSPQ P Q)
            (permProd θ (zeroDiagSignedAdjMatrix (couplingGraphG θ ω₁))
              (zeroDiagSignedAdjMatrix (couplingGraphH θ ω₁)) P Q)
            (permProd θ (zeroDiagSignedAdjMatrix (couplingGraphG θ ω₂))
              (zeroDiagSignedAdjMatrix (couplingGraphH θ ω₂)) P Q) tG
            (fun p hp hpnot ↦ by
              have hspq := mem_setSPQ_iff.mp hp
              have hnsG : ¬sameEdge p.1 p.2 := fun hs ↦ hpnot (hmem_tG p hs)
              rw [permProd_of_mem _ _ hspq.1.1 hspq.1.2, permProd_of_mem _ _ hspq.1.1 hspq.1.2,
                hA_eq hspq.2.1 (Or.inr hnsG), hB_eq hspq.2.2 (Or.inl ⟨hk0, Or.inr h12⟩)])
            (fun p hp ↦ (abs_sub _ _).trans (by
              have hpS := (Finset.mem_inter.mp hp).1
              rw [hperm_abs ω₁ p hpS, hperm_abs ω₂ p hpS]; norm_num))
          have ht : (tG.card : ℝ) ≤ 2 := by exact_mod_cast htG_card
          linarith
        linarith
      · have hlt : (e₀.1.2 : ℕ) < θ.K := Nat.lt_of_not_le heK
        have hSI0 : (∑ p ∈ setSI θ, coreProd θ (zeroDiagSignedAdjMatrix (couplingGraphG θ ω₁))
              (zeroDiagSignedAdjMatrix (couplingGraphH θ ω₁)) p) -
            ∑ p ∈ setSI θ, coreProd θ (zeroDiagSignedAdjMatrix (couplingGraphG θ ω₂))
              (zeroDiagSignedAdjMatrix (couplingGraphH θ ω₂)) p = 0 := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_eq_zero fun p hp ↦ ?_
          have hpSI := mem_setSI_iff.mp hp
          by_cases hs : sameEdge p.1 p.2
          · have hm1 : (p.1 : ℕ) ≠ (p.2 : ℕ) := fun h ↦ hpSI.2.2 (Fin.ext h)
            let e := unorderedCouplingEdge θ p.1 p.2 hm1
              (lt_of_lt_of_le p.1.isLt (le_max_left _ _))
              (lt_of_lt_of_le p.2.isLt (le_max_left _ _))
            have he0 : e = e₀ := by
              refine Subtype.ext (Prod.ext (Fin.ext ?_) (Fin.ext ?_))
              · simp only [e, unorderedCouplingEdge_fst_val]
                rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
                · exact min_eq_left e₀.2.le
                · exact min_eq_right e₀.2.le
              · simp only [e, unorderedCouplingEdge_snd_val]
                rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
                · exact max_eq_right e₀.2.le
                · exact max_eq_left e₀.2.le
            have heR : unorderedCouplingEdge θ p.1 p.2 hm1
                (lt_of_lt_of_le (lt_of_lt_of_le hpSI.1 θ.K_le_n) (le_max_right _ _))
                (lt_of_lt_of_le (lt_of_lt_of_le hpSI.2.1 θ.K_le_n) (le_max_right _ _)) = e₀ :=
              (unorderedCouplingEdge_congr θ _ _ _ _ _ _ (Or.inl ⟨rfl, rfl⟩)).trans he0
            have hk1 : (e₀, (1 : Fin 3)) ≠ idx₀ := fun h ↦ by
              have hs' : (1 : Fin 3) = 0 := (congrArg Prod.snd h).trans hk0
              cases hs'
            have hk2 : (e₀, (2 : Fin 3)) ≠ idx₀ := fun h ↦ by
              have hs' : (2 : Fin 3) = 0 := (congrArg Prod.snd h).trans hk0
              cases hs'
            rw [coreProd_of_lt _ _ hpSI.1 hpSI.2.1, coreProd_of_lt _ _ hpSI.1 hpSI.2.1,
              zeroDiagSignedAdjMatrix_couplingGraphG_of_ne θ ω₁ hpSI.2.2,
              zeroDiagSignedAdjMatrix_couplingGraphG_of_ne θ ω₂ hpSI.2.2,
              zeroDiagSignedAdjMatrix_couplingGraphH_of_ne θ ω₁
                (fun h ↦ hpSI.2.2 (Fin.ext (congrArg (Fin.val : Fin θ.n → ℕ) h))),
              zeroDiagSignedAdjMatrix_couplingGraphH_of_ne θ ω₂
                (fun h ↦ hpSI.2.2 (Fin.ext (congrArg (Fin.val : Fin θ.n → ℕ) h)))]
            change boolSign (ω₁ (e, 0)) * boolSign (couplingHBool θ _ ω₁) -
              boolSign (ω₂ (e, 0)) * boolSign (couplingHBool θ _ ω₂) = 0
            rw [he0, heR]
            rw [couplingHBool_def, couplingHBool_def]
            simp only [hlt, ↓reduceIte, hagree _ hk1, hagree _ hk2]
            cases b1 : ω₂ (e₀, 1) <;> cases b2 : ω₂ (e₀, 2)
            · exfalso; exact h12 ((hagree _ hk1).trans (b1.trans ((hagree _ hk2).trans b2).symm))
            · cases ω₁ (e₀, 0) <;> cases ω₂ (e₀, 0) <;> simp [boolSign_def]
            · cases ω₁ (e₀, 0) <;> cases ω₂ (e₀, 0) <;> simp [boolSign_def]
            · exfalso; exact h12 ((hagree _ hk1).trans (b1.trans ((hagree _ hk2).trans b2).symm))
          · rw [coreProd_of_lt _ _ hpSI.1 hpSI.2.1, coreProd_of_lt _ _ hpSI.1 hpSI.2.1,
              hA_eq hpSI.2.2 (Or.inr hs),
              hB_eq (fun h ↦ hpSI.2.2 (Fin.ext (congrArg (Fin.val : Fin θ.n → ℕ) h))) (Or.inr hs),
              sub_self]
        rw [hSI0, abs_zero, zero_add] at hdiff_sub
        linarith
  · have hSPQ4 : |(∑ p ∈ setSPQ P Q,
        permProd θ (zeroDiagSignedAdjMatrix (couplingGraphG θ ω₁))
          (zeroDiagSignedAdjMatrix (couplingGraphH θ ω₁)) P Q p) -
      ∑ p ∈ setSPQ P Q, permProd θ (zeroDiagSignedAdjMatrix (couplingGraphG θ ω₂))
          (zeroDiagSignedAdjMatrix (couplingGraphH θ ω₂)) P Q p| ≤ 4 := by
      have h := abs_sum_sub_sum_le_of_eq (setSPQ P Q)
        (permProd θ (zeroDiagSignedAdjMatrix (couplingGraphG θ ω₁))
          (zeroDiagSignedAdjMatrix (couplingGraphH θ ω₁)) P Q)
        (permProd θ (zeroDiagSignedAdjMatrix (couplingGraphG θ ω₂))
          (zeroDiagSignedAdjMatrix (couplingGraphH θ ω₂)) P Q) tH
        (fun p hp hpnot ↦ by
          have hspq := mem_setSPQ_iff.mp hp
          have hnsH : ¬sameEdge (permMap P hspq.1.1) (permMap Q hspq.1.2) := fun hs ↦ by
            apply hpnot
            refine Finset.mem_filter.mpr ⟨hp, ?_⟩
            rwa [dite_eq_left_of_eq_true (eq_true hspq.1)]
          rw [permProd_of_mem _ _ hspq.1.1 hspq.1.2, permProd_of_mem _ _ hspq.1.1 hspq.1.2,
            hA_eq hspq.2.1 (Or.inl hk0), hB_eq hspq.2.2 (Or.inr hnsH)])
        (fun p hp ↦ (abs_sub _ _).trans (by
          have hpS := (Finset.mem_inter.mp hp).1
          rw [hperm_abs ω₁ p hpS, hperm_abs ω₂ p hpS]; norm_num))
      have ht : (tH.card : ℝ) ≤ 2 := by exact_mod_cast htH_card
      linarith
    linarith

/-- Equation `(eqn:eighteen)` under the canonical coupling measure: for `8 ≤ θ.K`,
`18 < ε * θ.K`, and `(P, Q) ≠ (I₀, I₀)`,
`P(Y_{PQ} ≤ 0) ≤ 2 * exp(-(1 / 6144) * ε^2 * (K - t_{PQ}) * (K - 6))`. -/
theorem discrepancyRV_tail_le_coupling (θ : CorrelatedBernoulliParams)
    {q ε : ℝ} (hq0 : 0 < q) (hqhalf : q < 1 / 2) (hε_pos : 0 < ε)
    (hp_bnd : ∀ i j, i < j → j < max θ.m θ.n → θ.p i j ∈ Set.Icc q (1 - q))
    (hρ : ∀ i j, i < j → j < θ.K → (1 - 2 * q) ^ 2 + ε ≤ θ.ρ i j)
    (hK : 8 ≤ θ.K) (hεK : 18 < ε * (θ.K : ℝ))
    {P Q : Matrix (Fin θ.m) (Fin θ.n) ℝ}
    (hP : P ∈ partialPermMatrices θ.m θ.n θ.K)
    (hQ : Q ∈ partialPermMatrices θ.m θ.n θ.K)
    (hne : (P, Q) ≠ (canonicalCoreMatrix θ.m θ.n θ.K, canonicalCoreMatrix θ.m θ.n θ.K)) :
    (correlatedBernoulliSampleMeasure θ).real {ω | discrepancyRV θ P Q ω ≤ 0} ≤
      2 * Real.exp
        (-(1 / 6144 : ℝ) * ε ^ 2 * ((θ.K : ℝ) - (coreFixedCount θ P Q : ℝ)) * ((θ.K : ℝ) - 6)) := by
  classical
  let μ := correlatedBernoulliSampleMeasure θ
  let ι := ↥(activeCoords θ P Q)
  let Y : ι → (CouplingCoord θ → Bool) → Bool := fun idx ω ↦ ω idx.1
  let r : ι → ℝ := fun idx ↦ couplingBernoulliParam θ idx.1
  let extend : (ι → Bool) → (CouplingCoord θ → Bool) := fun z c ↦
    if hc : c ∈ activeCoords θ P Q then z ⟨c, hc⟩ else false
  let g : (ι → Bool) → ℝ := fun z ↦ discrepancyRV θ P Q (extend z)
  have hg_eq : ∀ ω, g (fun idx ↦ Y idx ω) = discrepancyRV θ P Q ω := fun ω ↦ by
    refine discrepancyRV_eq_of_eqOn_activeCoords θ hP hQ fun c hc ↦ ?_
    simp [extend, Y, hc]
  have hY_meas : ∀ idx : ι, Measurable (Y idx) := fun idx ↦ measurable_pi_apply idx.1
  have hY_indep : iIndepFun Y μ := by
    let ν : CouplingCoord θ → Measure Bool := fun idx ↦
      bernoulliMeasure true false
        ⟨couplingBernoulliParam θ idx, couplingBernoulliParam_mem_Icc θ idx⟩
    have hν_prob : ∀ idx, IsProbabilityMeasure (ν idx) := fun _ ↦ inferInstance
    let eEmb : ι ↪ CouplingCoord θ := Function.Embedding.subtype _
    have hmp := TauCeti.measurePreserving_pi_comp_embedding ν eEmb
    refine (iIndepFun_iff_map_fun_eq_pi_map fun idx ↦ (hY_meas idx).aemeasurable).2 ?_
    change μ.map (fun ω idx ↦ ω (eEmb idx)) = Measure.pi fun idx ↦ μ.map (fun ω ↦ ω (eEmb idx))
    have hμ_eq : μ = Measure.pi ν := rfl
    rw [hμ_eq, hmp.map_eq]
    congr 1
    funext idx
    have hev : MeasurePreserving (fun ω : CouplingCoord θ → Bool ↦ ω (eEmb idx))
        (Measure.pi ν) (ν (eEmb idx)) :=
      measurePreserving_eval ν (eEmb idx)
    exact hev.map_eq.symm
  have hr0 : ∀ idx : ι, 0 ≤ r idx := fun idx ↦ (couplingBernoulliParam_mem_Icc θ idx.1).1
  have hr1 : ∀ idx : ι, r idx ≤ 1 := fun idx ↦ (couplingBernoulliParam_mem_Icc θ idx.1).2
  have hr_law : ∀ idx : ι, μ.real {ω | Y idx ω = true} = r idx := fun idx ↦ by
    let ν : CouplingCoord θ → Measure Bool := fun i ↦
      bernoulliMeasure true false ⟨couplingBernoulliParam θ i, couplingBernoulliParam_mem_Icc θ i⟩
    have hev : MeasurePreserving (fun ω : CouplingCoord θ → Bool ↦ ω idx.1) μ (ν idx.1) :=
      measurePreserving_eval ν idx.1
    have hset : {ω : CouplingCoord θ → Bool | Y idx ω = true} =
        (fun ω : CouplingCoord θ → Bool ↦ ω idx.1) ⁻¹' {true} := rfl
    rw [hset, hev.measureReal_preimage (MeasurableSet.singleton true).nullMeasurableSet]
    simp [ν, r]
  have hbd : ∀ (i : ι) (y y' : ι → Bool),
      (∀ j, j ≠ i → y j = y' j) → |g y - g y'| ≤ (8 : ℝ) := fun i y y' hy ↦ by
    refine discrepancyRV_flip_abs_le θ hP hQ i.1 (extend y) (extend y') fun c hc ↦ ?_
    dsimp only [extend]
    split_ifs with hcm
    · exact hy ⟨c, hcm⟩ fun heq ↦ hc (congrArg Subtype.val heq)
    · rfl
  have hact := activeCoords_card_le_and_branch0_ge θ hq0 hqhalf hp_bnd hK hP hQ hne
  have hbg := beta_pos_and_gamma_le_two_beta θ hK hP hQ hne
  set β := betaBound θ P Q
  set γ := gammaBound θ P Q
  set V := ∑ idx : ι, r idx * (1 - r idx)
  set σ : ℝ := 8 * Real.sqrt V
  have hV_lb : q * (1 - q) * (β / 2) ≤ V := hact.2
  have hV_ub : V ≤ ((activeCoords θ P Q).card : ℝ) / 4 := by
    calc
      V ≤ ∑ _idx : ι, (1 / 4 : ℝ) := Finset.sum_le_sum fun idx _ ↦ by
        nlinarith [sq_nonneg (r idx - 1 / 2)]
      _ = (Fintype.card ι : ℝ) * (1 / 4) := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
      _ = ((activeCoords θ P Q).card : ℝ) / 4 := by rw [Fintype.card_coe]; ring
  have hN_ub : ((activeCoords θ P Q).card : ℝ) ≤ 12 * β := by
    linarith [hact.1, hbg.2]
  have hV_pos : 0 < V := by
    have hqq : 0 < q * (1 - q) := mul_pos hq0 (by linarith)
    have h1 : 0 < q * (1 - q) * (β / 2) := mul_pos hqq (by linarith [hbg.1])
    linarith
  have hσ_sq : σ ^ 2 = 64 * V := by
    dsimp only [σ]
    rw [mul_pow, Real.sq_sqrt hV_pos.le]
    ring
  have hσ_lb : 32 * q * (1 - q) * β ≤ σ ^ 2 := by linarith
  have hσ_ub : σ ^ 2 ≤ 192 * β := by linarith
  have hσ_pos : 0 < σ := mul_pos (by norm_num) (Real.sqrt_pos.mpr hV_pos)
  have hε_ub : ε ≤ 1 - (1 - 2 * q) ^ 2 := by
    have hρ01 := (θ.ρ_mem_Icc 0 1 Nat.zero_lt_one (by omega)).2
    have hlb01 := hρ 0 1 Nat.zero_lt_one (by omega)
    linarith
  have h12q : 1 - (1 - 2 * q) ^ 2 = 4 * q * (1 - q) := by ring
  let τ : ℝ := ε * β / (2 * σ)
  have hτ0 : 0 ≤ τ := div_nonneg (mul_nonneg hε_pos.le hbg.1.le) (by linarith)
  have hτ_lt : τ < 2 * σ / 8 := by
    have hgap_var : 0 < σ ^ 2 / 2 - ε * β := by
      have h1 : ε * β ≤ 4 * q * (1 - q) * β := mul_le_mul_of_nonneg_right (by linarith) hbg.1.le
      have h2 : 0 < 12 * q * (1 - q) * β := by
        have hqq : 0 < q * (1 - q) := mul_pos hq0 (by linarith)
        nlinarith [hbg.1]
      linarith
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have htail := bernoulli_bounded_differences_tail_fintype hY_meas hY_indep hr0 hr1 hr_law
    (by norm_num : (0 : ℝ) < 8) hbd hτ0 hτ_lt
  have hint_gt := integral_discrepancyRV_gt θ hq0 hqhalf hε_pos hp_bnd hρ hK hεK hP hQ hne
  have hsub_ev : {ω : CouplingCoord θ → Bool | discrepancyRV θ P Q ω ≤ 0} ⊆
      {ω | τ * σ < |g (fun idx ↦ Y idx ω) - ∫ ω', g (fun idx ↦ Y idx ω') ∂μ|} := by
    intro ω hω
    rw [Set.mem_ofPred_eq] at hω ⊢
    simp only [hg_eq]
    have hτσ : τ * σ = ε * β / 2 := by
      dsimp only [τ]
      field_simp [hσ_pos.ne']
    rw [hτσ]
    have hgt : ε * β / 2 < ∫ ω', discrepancyRV θ P Q ω' ∂μ - discrepancyRV θ P Q ω := by linarith
    exact hgt.trans_le (by rw [abs_sub_comm]; exact le_abs_self _)
  have hmono : μ.real {ω | discrepancyRV θ P Q ω ≤ 0} ≤ 2 * Real.exp (-τ ^ 2 / 4) :=
    (measureReal_mono hsub_ev).trans htail
  have hexp_le : -τ ^ 2 / 4 ≤
      -(1 / 6144 : ℝ) * ε ^ 2 * ((θ.K : ℝ) - (coreFixedCount θ P Q : ℝ)) * ((θ.K : ℝ) - 6) := by
    have hten := betaBound_ge_half_mul θ hP hQ
    have hσ_inv : (σ ^ 2)⁻¹ ≥ (192 * β)⁻¹ :=
      (inv_le_inv₀ (mul_pos (by norm_num) hbg.1) (pow_pos hσ_pos 2)).mpr hσ_ub
    have hsq1 : τ ^ 2 / 4 = ε ^ 2 * β ^ 2 * (16 * σ ^ 2)⁻¹ := by
      dsimp only [τ]
      ring
    have hsq2 : ε ^ 2 * β ^ 2 * (16 * σ ^ 2)⁻¹ ≥ ε ^ 2 * β ^ 2 * (16 * (192 * β))⁻¹ := by
      gcongr
    have hsq3 : ε ^ 2 * β ^ 2 * (16 * (192 * β))⁻¹ = ε ^ 2 * β / 3072 := by
      have hβne : β ≠ 0 := hbg.1.ne'
      field_simp [hβne]
      norm_num
    have hsq4 : ε ^ 2 * β / 3072 ≥
        (1 / 6144 : ℝ) * ε ^ 2 * ((θ.K : ℝ) - (coreFixedCount θ P Q : ℝ)) * ((θ.K : ℝ) - 6) := by
      have hε2 : 0 ≤ ε ^ 2 := sq_nonneg ε
      nlinarith
    linarith
  exact hmono.trans (by gcongr)

/-- Equation `(eqn:eighteen)` for any realization `(G, H)` of `IsCorrelatedBernoulliGraphs`. -/
theorem discrepancyRV_tail_le {Ω : Type*} [MeasurableSpace Ω]
    {P_meas : Measure Ω} [IsProbabilityMeasure P_meas]
    (θ : CorrelatedBernoulliParams)
    {G : Ω → SimpleGraph (Fin θ.m)} {H : Ω → SimpleGraph (Fin θ.n)}
    (hGH : IsCorrelatedBernoulliGraphs P_meas θ G H)
    {q ε : ℝ} (hq0 : 0 < q) (hqhalf : q < 1 / 2) (hε_pos : 0 < ε)
    (hp_bnd : ∀ i j, i < j → j < max θ.m θ.n → θ.p i j ∈ Set.Icc q (1 - q))
    (hρ : ∀ i j, i < j → j < θ.K → (1 - 2 * q) ^ 2 + ε ≤ θ.ρ i j)
    (hK : 8 ≤ θ.K) (hεK : 18 < ε * (θ.K : ℝ))
    {P Q : Matrix (Fin θ.m) (Fin θ.n) ℝ}
    (hP : P ∈ partialPermMatrices θ.m θ.n θ.K)
    (hQ : Q ∈ partialPermMatrices θ.m θ.n θ.K)
    (hne : (P, Q) ≠ (canonicalCoreMatrix θ.m θ.n θ.K, canonicalCoreMatrix θ.m θ.n θ.K)) :
    P_meas.real {ω |
      bilinearMatchingTrace (zeroDiagSignedAdjMatrix (G ω))
        (zeroDiagSignedAdjMatrix (H ω)) (canonicalCoreMatrix θ.m θ.n θ.K)
        (canonicalCoreMatrix θ.m θ.n θ.K) -
      bilinearMatchingTrace (zeroDiagSignedAdjMatrix (G ω))
        (zeroDiagSignedAdjMatrix (H ω)) P Q ≤ 0} ≤
      2 * Real.exp
        (-(1 / 6144 : ℝ) * ε ^ 2 * ((θ.K : ℝ) - (coreFixedCount θ P Q : ℝ)) * ((θ.K : ℝ) - 6)) := by
  let S : Set (SimpleGraph (Fin θ.m) × SimpleGraph (Fin θ.n)) :=
    {gh | bilinearMatchingTrace (zeroDiagSignedAdjMatrix gh.1)
        (zeroDiagSignedAdjMatrix gh.2) (canonicalCoreMatrix θ.m θ.n θ.K)
        (canonicalCoreMatrix θ.m θ.n θ.K) -
      bilinearMatchingTrace (zeroDiagSignedAdjMatrix gh.1)
        (zeroDiagSignedAdjMatrix gh.2) P Q ≤ 0}
  have hgoal_eq : {ω : Ω |
      bilinearMatchingTrace (zeroDiagSignedAdjMatrix (G ω))
        (zeroDiagSignedAdjMatrix (H ω)) (canonicalCoreMatrix θ.m θ.n θ.K)
        (canonicalCoreMatrix θ.m θ.n θ.K) -
      bilinearMatchingTrace (zeroDiagSignedAdjMatrix (G ω))
        (zeroDiagSignedAdjMatrix (H ω)) P Q ≤ 0} = {ω | (G ω, H ω) ∈ S} := rfl
  have heq := measureReal_pair_mem_eq_coupling hGH S
  rw [hgoal_eq, heq]
  exact discrepancyRV_tail_le_coupling θ hq0 hqhalf hε_pos hp_bnd hρ hK hεK hP hQ hne

end TailBound

end Papers.arxiv_2306_04016
