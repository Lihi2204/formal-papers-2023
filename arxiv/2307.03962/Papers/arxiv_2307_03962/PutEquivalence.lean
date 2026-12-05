module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seung-Hyun Nam, Hyun-Young Park, Si-Hyeon
   Lee, "Achieving the Exactly Optimal Privacy-Utility Trade-Off with Low Communication Cost via
   Shared Randomness", arXiv:2307.03962, https://arxiv.org/abs/2307.03962. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_03962.Model
public import PaperLib.InformationTheory.Entropy.SourceCoding
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import PaperLib.InformationTheory.DifferentialPrivacy.Basic
import PaperLib.Probability.ProbabilityMassFunction.ProductDistribution

/-!
# Optimal Privacy-Utility Trade-Off, Flattening Equivalence, and Communication Cost

This module formalizes the optimal privacy-utility trade-off (PUT) infima with and without shared
randomness (both unconstrained and over unbiased schemes), the flattening equivalence proving that
shared randomness does not alter the optimal PUT, uncoded communication cost, the base-2 Shannon
entropy bridge, and a concrete binary randomized-response witness on `Fin 2`.

## Main declarations

- `Papers.arxiv_2307_03962.optimalPUT`, `Papers.arxiv_2307_03962.noSharedOptimalPUT`,
  `Papers.arxiv_2307_03962.unbiasedOptimalPUT`,
  `Papers.arxiv_2307_03962.unbiasedNoSharedOptimalPUT`: optimal PUT infima over $\varepsilon$-LDP
  schemes and nonemptiness/boundedness witnesses via $k$-ary randomized response.
- `Papers.arxiv_2307_03962.flattenKernel`, `Papers.arxiv_2307_03962.flattenSuppKernel`,
  `Papers.arxiv_2307_03962.optimalPUT_eq_noSharedOptimalPUT`,
  `Papers.arxiv_2307_03962.unbiasedOptimalPUT_eq_unbiasedNoSharedOptimalPUT`: flattening
  equivalence between shared-randomness and no-shared-randomness mechanisms.
- `Papers.arxiv_2307_03962.commCost`, `Papers.arxiv_2307_03962.commCost_noShared_eq`,
  `Papers.arxiv_2307_03962.pmfEntropyBase_two_eq`: communication cost $C(P_U, Q)$ and base-2
  Shannon entropy formula.
- `Papers.arxiv_2307_03962.binaryRR`, `Papers.arxiv_2307_03962.binaryRREstimator`: binary
  randomized-response witness on `Fin 2` with explicit risk and 1-bit communication cost.

## Source correspondence

From `model.tex`:

- Equation `(6)` (`model.tex:55-58`): `Papers.arxiv_2307_03962.optimalPUT`,
  `Papers.arxiv_2307_03962.noSharedOptimalPUT`, `Papers.arxiv_2307_03962.unbiasedOptimalPUT`,
  `Papers.arxiv_2307_03962.unbiasedNoSharedOptimalPUT`.
- Remark `\label{rmk:shared_rand}` (`model.tex:64-80`):
  `Papers.arxiv_2307_03962.flattenKernel`, `Papers.arxiv_2307_03962.flattenSuppKernel`,
  `Papers.arxiv_2307_03962.optimalPUT_eq_noSharedOptimalPUT`,
  `Papers.arxiv_2307_03962.unbiasedOptimalPUT_eq_unbiasedNoSharedOptimalPUT`.
- Equation `\label{eq:comm_cost}` (`model.tex:91-93`): `Papers.arxiv_2307_03962.commCost`,
  `Papers.arxiv_2307_03962.commCost_noShared_eq`,
  `Papers.arxiv_2307_03962.pmfEntropyBase_two_eq`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2307_03962

open InformationTheory MeasureTheory ProbabilityTheory

section SampleLawAndLoss

variable {U Y Z : Type*}

/-- Optimal privacy-utility trade-off $M_n(v, \varepsilon)$ with shared randomness. -/
noncomputable def optimalPUT (n v : ℕ) (ε : ℝ) : ℝ :=
  sInf { L : ℝ | ∃ (U Y : Type) (_ : Fintype U) (_ : Fintype Y)
    (P_U : U → ℝ) (Q : U → Fin v → Y → ℝ) (P_hat : (Fin n → U × Y) → Fin v → ℝ),
    IsSharedLDP P_U Q ε ∧ L = schemeLoss P_U Q P_hat }
lemma optimalPUT_def (n v : ℕ) (ε : ℝ) :
    optimalPUT n v ε =
      sInf { L : ℝ | ∃ (U Y : Type) (_ : Fintype U) (_ : Fintype Y)
        (P_U : U → ℝ) (Q : U → Fin v → Y → ℝ) (P_hat : (Fin n → U × Y) → Fin v → ℝ),
        IsSharedLDP P_U Q ε ∧ L = schemeLoss P_U Q P_hat } := by rfl
/-- Optimal privacy-utility trade-off $M_n^{\mathrm{no\text{-}shared}}(v, \varepsilon)$ without
shared randomness. -/
noncomputable def noSharedOptimalPUT (n v : ℕ) (ε : ℝ) : ℝ :=
  sInf { L : ℝ | ∃ (Z : Type) (_ : Fintype Z) (tildeQ : Fin v → Z → ℝ)
    (tildeP_hat : (Fin n → Z) → Fin v → ℝ),
    IsNoSharedLDP tildeQ ε ∧ L = noSharedSchemeLoss tildeQ tildeP_hat }
lemma noSharedOptimalPUT_def (n v : ℕ) (ε : ℝ) :
    noSharedOptimalPUT n v ε =
      sInf { L : ℝ | ∃ (Z : Type) (_ : Fintype Z) (tildeQ : Fin v → Z → ℝ)
        (tildeP_hat : (Fin n → Z) → Fin v → ℝ),
        IsNoSharedLDP tildeQ ε ∧ L = noSharedSchemeLoss tildeQ tildeP_hat } := by rfl
/-- Optimal privacy-utility trade-off over unbiased $\varepsilon$-LDP schemes with shared
randomness. -/
noncomputable def unbiasedOptimalPUT (n v : ℕ) (ε : ℝ) : ℝ :=
  sInf { L : ℝ | ∃ (U Y : Type) (_ : Fintype U) (_ : Fintype Y)
    (P_U : U → ℝ) (Q : U → Fin v → Y → ℝ) (P_hat : (Fin n → U × Y) → Fin v → ℝ),
    IsSharedLDP P_U Q ε ∧ IsUnbiasedShared P_U Q P_hat ∧ L = schemeLoss P_U Q P_hat }
lemma unbiasedOptimalPUT_def (n v : ℕ) (ε : ℝ) :
    unbiasedOptimalPUT n v ε =
      sInf { L : ℝ | ∃ (U Y : Type) (_ : Fintype U) (_ : Fintype Y)
        (P_U : U → ℝ) (Q : U → Fin v → Y → ℝ) (P_hat : (Fin n → U × Y) → Fin v → ℝ),
        IsSharedLDP P_U Q ε ∧ IsUnbiasedShared P_U Q P_hat ∧ L = schemeLoss P_U Q P_hat } := by rfl
/-- Optimal privacy-utility trade-off over unbiased $\varepsilon$-LDP schemes without shared
randomness. -/
noncomputable def unbiasedNoSharedOptimalPUT (n v : ℕ) (ε : ℝ) : ℝ :=
  sInf { L : ℝ | ∃ (Z : Type) (_ : Fintype Z) (tildeQ : Fin v → Z → ℝ)
    (tildeP_hat : (Fin n → Z) → Fin v → ℝ),
    IsNoSharedLDP tildeQ ε ∧ IsUnbiasedNoShared tildeQ tildeP_hat ∧
      L = noSharedSchemeLoss tildeQ tildeP_hat }
lemma unbiasedNoSharedOptimalPUT_def (n v : ℕ) (ε : ℝ) :
    unbiasedNoSharedOptimalPUT n v ε =
      sInf { L : ℝ | ∃ (Z : Type) (_ : Fintype Z) (tildeQ : Fin v → Z → ℝ)
        (tildeP_hat : (Fin n → Z) → Fin v → ℝ),
        IsNoSharedLDP tildeQ ε ∧ IsUnbiasedNoShared tildeQ tildeP_hat ∧
          L = noSharedSchemeLoss tildeQ tildeP_hat } := by rfl

private noncomputable def kAryRR (v : ℕ) (ε : ℝ) (x z : Fin v) : ℝ :=
  if x = z then Real.exp ε / (Real.exp ε + (v : ℝ) - 1) else 1 / (Real.exp ε + (v : ℝ) - 1)
private lemma kAryRR_def (v : ℕ) (ε : ℝ) (x z : Fin v) :
    kAryRR v ε x z =
      if x = z then Real.exp ε / (Real.exp ε + (v : ℝ) - 1) else 1 / (Real.exp ε + (v : ℝ) - 1) :=
  by rfl

private lemma kAryRR_denom_pos {v : ℕ} (hv : 0 < v) {ε : ℝ} (hε : 0 < ε) :
    0 < Real.exp ε + (v : ℝ) - 1 := by
  have hv1 : (1 : ℝ) ≤ v := by exact_mod_cast hv
  linarith [Real.one_lt_exp_iff.mpr hε]

private lemma isNoSharedLDP_kAryRR {v : ℕ} (hv : 0 < v) {ε : ℝ} (hε : 0 < ε) :
    IsNoSharedLDP (kAryRR v ε) ε := by
  have hD := kAryRR_denom_pos hv hε
  have hexp1 : 1 ≤ Real.exp ε := Real.one_le_exp hε.le
  rw [isNoSharedLDP_iff_pointwise, isNoSharedMechanism_iff]
  refine ⟨hε, ⟨fun x ↦ isProbDist_iff.mpr ⟨fun z ↦ ?_, ?_⟩, fun z ↦ ⟨z, ?_⟩⟩, fun x x' z ↦ ?_⟩
  · rw [kAryRR_def]; split_ifs <;> positivity
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
    have hconst : ∀ z ∈ Finset.univ.erase x, kAryRR v ε x z = 1 / (Real.exp ε + (v : ℝ) - 1) :=
      fun z hz ↦ by simp [kAryRR, ne_comm.mp (Finset.mem_erase.mp hz).1]
    rw [show kAryRR v ε x x = Real.exp ε / (Real.exp ε + (v : ℝ) - 1) from by simp [kAryRR],
      Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ x),
      Finset.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one]
    field_simp [hD.ne']; ring
  · simp [kAryRR, hD, Real.exp_pos]
  · simp only [kAryRR]; split_ifs
    · exact le_mul_of_one_le_left (by positivity) hexp1
    · rw [mul_div_assoc', mul_one]
    · calc 1 / (Real.exp ε + (v : ℝ) - 1) ≤ Real.exp ε / (Real.exp ε + (v : ℝ) - 1) := by gcongr
        _ ≤ Real.exp ε * (Real.exp ε / (Real.exp ε + (v : ℝ) - 1)) :=
          le_mul_of_one_le_left (by positivity) hexp1
    · exact le_mul_of_one_le_left (by positivity) hexp1

private lemma sum_prodTypeDist_coord {n v : ℕ} {q : Fin v → ℝ} (hq : IsProbDist q)
    (x : Fin v) (i : Fin n) :
    ∑ z : Fin n → Fin v, prodTypeDist (fun _ ↦ q) z * (if z i = x then (1 : ℝ) else 0) = q x := by
  classical
  rw [sum_typeProfile_eq_sum_otherTypes i]
  have hterm : ∀ y : Fin v, ∑ θo : OtherTypes (fun _ : Fin n ↦ Fin v) i,
      prodTypeDist (fun _ ↦ q) (extendProfile i y θo) *
        (if extendProfile i y θo i = x then (1 : ℝ) else 0) =
      q y * (if y = x then (1 : ℝ) else 0) := fun y ↦ by
    have ht : ∀ θo : OtherTypes (fun _ : Fin n ↦ Fin v) i,
        prodTypeDist (fun _ ↦ q) (extendProfile i y θo) *
          (if extendProfile i y θo i = x then (1 : ℝ) else 0) =
        otherTypeDist (fun _ ↦ q) i θo * (q y * (if y = x then (1 : ℝ) else 0)) := fun θo ↦ by
      rw [prodTypeDist_extendProfile, extendProfile_self]; ring
    simp_rw [ht, ← Finset.sum_mul, sum_otherTypeDist (fun _ ↦ hq) i, one_mul]
  simp_rw [hterm, mul_ite, mul_one, mul_zero]; simp

private noncomputable def kAryRRProb {v : ℕ} (P_X : Fin v → ℝ) (ε : ℝ) (y : Fin v) : ℝ :=
  ∑ x' : Fin v, P_X x' * kAryRR v ε x' y

private lemma kAryRRProb_isProbDist {v : ℕ} (hv : 0 < v) {P_X : Fin v → ℝ} (hX : IsProbDist P_X)
    {ε : ℝ} (hε : 0 < ε) : IsProbDist (kAryRRProb P_X ε) := by
  have hLDP := isNoSharedLDP_kAryRR hv hε
  refine isProbDist_iff.mpr ⟨fun y ↦ Finset.sum_nonneg fun x' _ ↦
    mul_nonneg (hX.nonneg x') ((hLDP.isProbDist x').nonneg y), ?_⟩
  simp only [kAryRRProb]; rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, fun x' ↦ (hLDP.isProbDist x').sum_eq_one, mul_one, hX.sum_eq_one]

private lemma kAryRRProb_apply {v : ℕ} (hv : 0 < v) {P_X : Fin v → ℝ} (hX : IsProbDist P_X)
    {ε : ℝ} (hε : 0 < ε) (x : Fin v) :
    kAryRRProb P_X ε x = ((Real.exp ε - 1) * P_X x + 1) / (Real.exp ε + (v : ℝ) - 1) := by
  have hD := kAryRR_denom_pos hv hε
  dsimp [kAryRRProb]; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
  have hterm : ∀ x' ∈ Finset.univ.erase x,
      P_X x' * kAryRR v ε x' x = P_X x' * (1 / (Real.exp ε + (v : ℝ) - 1)) :=
    fun x' hx' ↦ by simp [kAryRR, (Finset.mem_erase.mp hx').1]
  have hrest : ∑ x' ∈ Finset.univ.erase x, P_X x' = 1 - P_X x := by
    linarith [Finset.add_sum_erase Finset.univ P_X (Finset.mem_univ x), hX.sum_eq_one]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, hrest,
    show kAryRR v ε x x = Real.exp ε / (Real.exp ε + (v : ℝ) - 1) from by simp [kAryRR]]
  field_simp [hD.ne']; ring

private noncomputable def kAryRREstimator (n v : ℕ) (hn : 0 < n) (ε : ℝ)
    (z : Fin n → Fin v) (x : Fin v) : ℝ :=
  ((Real.exp ε + (v : ℝ) - 1) * (if z ⟨0, hn⟩ = x then 1 else 0) - 1) / (Real.exp ε - 1)

private lemma isUnbiasedNoShared_kAryRR {n v : ℕ} (hn : 0 < n) (hv : 0 < v) {ε : ℝ}
    (hε : 0 < ε) : IsUnbiasedNoShared (kAryRR v ε) (kAryRREstimator n v hn ε) := by
  classical
  have hD := kAryRR_denom_pos hv hε
  have hexp_sub : Real.exp ε - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr hε)).ne'
  rw [isUnbiasedNoShared_iff]; intro P_X hX x
  let q := kAryRRProb P_X ε
  have hq : IsProbDist q := kAryRRProb_isProbDist hv hX hε
  have hP : IsProbDist (prodTypeDist (fun _ : Fin n ↦ q)) := isProbDist_prodTypeDist fun _ ↦ hq
  let i₀ : Fin n := ⟨0, hn⟩
  have hsw : ∀ z : Fin n → Fin v,
      noSharedSampleWeight n v P_X (kAryRR v ε) z = prodTypeDist (fun _ ↦ q) z := fun _ ↦ by
    simp only [noSharedSampleWeight_apply, prodTypeDist_apply]; rfl
  have hsplit : ∀ z : Fin n → Fin v, prodTypeDist (fun _ ↦ q) z * kAryRREstimator n v hn ε z x =
      ((Real.exp ε + (v : ℝ) - 1) / (Real.exp ε - 1)) *
        (prodTypeDist (fun _ ↦ q) z * (if z i₀ = x then (1 : ℝ) else 0)) -
        prodTypeDist (fun _ ↦ q) z / (Real.exp ε - 1) := fun z ↦ by
    dsimp [kAryRREstimator, i₀]; ring
  simp_rw [hsw, hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div,
    sum_prodTypeDist_coord hq x i₀, hP.sum_eq_one, show q x = _ from kAryRRProb_apply hv hX hε x]
  field_simp [hD.ne', hexp_sub]; ring

lemma noSharedOptimalPUT_nonempty {n v : ℕ} (hv : 0 < v) {ε : ℝ} (hε : 0 < ε) :
    { L : ℝ | ∃ (Z : Type) (_ : Fintype Z) (tildeQ : Fin v → Z → ℝ)
      (tildeP_hat : (Fin n → Z) → Fin v → ℝ),
      IsNoSharedLDP tildeQ ε ∧ L = noSharedSchemeLoss tildeQ tildeP_hat }.Nonempty :=
  ⟨_, Fin v, inferInstance, kAryRR v ε, fun _ _ ↦ 0, isNoSharedLDP_kAryRR hv hε, rfl⟩
lemma noSharedOptimalPUT_bddBelow (n v : ℕ) (ε : ℝ) :
    BddBelow { L : ℝ | ∃ (Z : Type) (_ : Fintype Z) (tildeQ : Fin v → Z → ℝ)
      (tildeP_hat : (Fin n → Z) → Fin v → ℝ),
      IsNoSharedLDP tildeQ ε ∧ L = noSharedSchemeLoss tildeQ tildeP_hat } :=
  ⟨0, by rintro _ ⟨_, _, tildeQ, tildeP_hat, hLDP, rfl⟩
         exact noSharedSchemeLoss_nonneg tildeQ tildeP_hat fun x z ↦ (hLDP.isProbDist x).nonneg z⟩
lemma noSharedOptimalPUT_nonneg (n v : ℕ) (ε : ℝ) : 0 ≤ noSharedOptimalPUT n v ε :=
  Real.sInf_nonneg fun _ ⟨_, _, tildeQ, tildeP_hat, hLDP, hL⟩ ↦
    hL ▸ noSharedSchemeLoss_nonneg tildeQ tildeP_hat fun x z ↦ (hLDP.isProbDist x).nonneg z
lemma noSharedOptimalPUT_le_noSharedSchemeLoss {n v : ℕ} {Z : Type*} [Fintype Z]
    {tildeQ : Fin v → Z → ℝ} {ε : ℝ} (hLDP : IsNoSharedLDP tildeQ ε)
    (tildeP_hat : (Fin n → Z) → Fin v → ℝ) :
    noSharedOptimalPUT n v ε ≤ noSharedSchemeLoss tildeQ tildeP_hat := by
  obtain ⟨Z₀, _, tildeQ₀, tildeP_hat₀, hLDP_iff, _, hloss⟩ :=
    exists_typeZero_equiv_noSharedSchemeLoss tildeQ tildeP_hat ε
  rw [noSharedOptimalPUT_def, ← hloss]
  exact csInf_le (noSharedOptimalPUT_bddBelow n v ε)
    ⟨Z₀, inferInstance, tildeQ₀, tildeP_hat₀, hLDP_iff.mp hLDP, rfl⟩
lemma optimalPUT_nonempty {n v : ℕ} (hv : 0 < v) {ε : ℝ} (hε : 0 < ε) :
    { L : ℝ | ∃ (U Y : Type) (_ : Fintype U) (_ : Fintype Y)
      (P_U : U → ℝ) (Q : U → Fin v → Y → ℝ) (P_hat : (Fin n → U × Y) → Fin v → ℝ),
      IsSharedLDP P_U Q ε ∧ L = schemeLoss P_U Q P_hat }.Nonempty :=
  ⟨_, Unit, Fin v, inferInstance, inferInstance, fun _ ↦ 1, fun _ ↦ kAryRR v ε, fun _ _ ↦ 0,
    isNoSharedLDP_iff_unit.mp (isNoSharedLDP_kAryRR hv hε), rfl⟩
lemma optimalPUT_bddBelow (n v : ℕ) (ε : ℝ) :
    BddBelow { L : ℝ | ∃ (U Y : Type) (_ : Fintype U) (_ : Fintype Y)
      (P_U : U → ℝ) (Q : U → Fin v → Y → ℝ) (P_hat : (Fin n → U × Y) → Fin v → ℝ),
      IsSharedLDP P_U Q ε ∧ L = schemeLoss P_U Q P_hat } :=
  ⟨0, by rintro _ ⟨_, _, _, _, P_U, Q, P_hat, hLDP, rfl⟩
         exact schemeLoss_nonneg P_U Q P_hat hLDP.isProbDist_U.nonneg
           fun u x y ↦ (hLDP.isProbDist_Q u x).nonneg y⟩
lemma optimalPUT_nonneg (n v : ℕ) (ε : ℝ) : 0 ≤ optimalPUT n v ε :=
  Real.sInf_nonneg fun _ ⟨_, _, _, _, P_U, Q, P_hat, hLDP, hL⟩ ↦
    hL ▸ schemeLoss_nonneg P_U Q P_hat hLDP.isProbDist_U.nonneg
      fun u x y ↦ (hLDP.isProbDist_Q u x).nonneg y
lemma optimalPUT_le_schemeLoss {n v : ℕ} {U Y : Type*} [Fintype U] [Fintype Y]
    {P_U : U → ℝ} {Q : U → Fin v → Y → ℝ} {ε : ℝ} (hLDP : IsSharedLDP P_U Q ε)
    (P_hat : (Fin n → U × Y) → Fin v → ℝ) : optimalPUT n v ε ≤ schemeLoss P_U Q P_hat := by
  obtain ⟨U₀, Y₀, _, _, P_U₀, Q₀, P_hat₀, hLDP_iff, _, hloss⟩ :=
    exists_typeZero_equiv_schemeLoss P_U Q P_hat ε
  rw [optimalPUT_def, ← hloss]
  exact csInf_le (optimalPUT_bddBelow n v ε)
    ⟨U₀, Y₀, inferInstance, inferInstance, P_U₀, Q₀, P_hat₀, hLDP_iff.mp hLDP, rfl⟩
lemma unbiasedNoSharedOptimalPUT_nonempty {n v : ℕ} (hn : 0 < n) (hv : 0 < v) {ε : ℝ}
    (hε : 0 < ε) :
    { L : ℝ | ∃ (Z : Type) (_ : Fintype Z) (tildeQ : Fin v → Z → ℝ)
      (tildeP_hat : (Fin n → Z) → Fin v → ℝ),
      IsNoSharedLDP tildeQ ε ∧ IsUnbiasedNoShared tildeQ tildeP_hat ∧
        L = noSharedSchemeLoss tildeQ tildeP_hat }.Nonempty :=
  ⟨_, Fin v, inferInstance, kAryRR v ε, kAryRREstimator n v hn ε,
    isNoSharedLDP_kAryRR hv hε, isUnbiasedNoShared_kAryRR hn hv hε, rfl⟩
lemma unbiasedNoSharedOptimalPUT_bddBelow (n v : ℕ) (ε : ℝ) :
    BddBelow { L : ℝ | ∃ (Z : Type) (_ : Fintype Z) (tildeQ : Fin v → Z → ℝ)
      (tildeP_hat : (Fin n → Z) → Fin v → ℝ),
      IsNoSharedLDP tildeQ ε ∧ IsUnbiasedNoShared tildeQ tildeP_hat ∧
        L = noSharedSchemeLoss tildeQ tildeP_hat } :=
  ⟨0, by rintro _ ⟨_, _, tildeQ, tildeP_hat, hLDP, _, rfl⟩
         exact noSharedSchemeLoss_nonneg tildeQ tildeP_hat fun x z ↦ (hLDP.isProbDist x).nonneg z⟩
lemma unbiasedNoSharedOptimalPUT_nonneg (n v : ℕ) (ε : ℝ) :
    0 ≤ unbiasedNoSharedOptimalPUT n v ε :=
  Real.sInf_nonneg fun _ ⟨_, _, tildeQ, tildeP_hat, hLDP, _, hL⟩ ↦
    hL ▸ noSharedSchemeLoss_nonneg tildeQ tildeP_hat fun x z ↦ (hLDP.isProbDist x).nonneg z
lemma unbiasedNoSharedOptimalPUT_le_noSharedSchemeLoss {n v : ℕ} {Z : Type*} [Fintype Z]
    {tildeQ : Fin v → Z → ℝ} {ε : ℝ} (hLDP : IsNoSharedLDP tildeQ ε)
    {tildeP_hat : (Fin n → Z) → Fin v → ℝ} (hunb : IsUnbiasedNoShared tildeQ tildeP_hat) :
    unbiasedNoSharedOptimalPUT n v ε ≤ noSharedSchemeLoss tildeQ tildeP_hat := by
  obtain ⟨Z₀, _, tildeQ₀, tildeP_hat₀, hLDP_iff, hunb_iff, hloss⟩ :=
    exists_typeZero_equiv_noSharedSchemeLoss tildeQ tildeP_hat ε
  rw [unbiasedNoSharedOptimalPUT_def, ← hloss]
  exact csInf_le (unbiasedNoSharedOptimalPUT_bddBelow n v ε)
    ⟨Z₀, inferInstance, tildeQ₀, tildeP_hat₀, hLDP_iff.mp hLDP, hunb_iff.mp hunb, rfl⟩
lemma unbiasedOptimalPUT_nonempty {n v : ℕ} (hn : 0 < n) (hv : 0 < v) {ε : ℝ} (hε : 0 < ε) :
    { L : ℝ | ∃ (U Y : Type) (_ : Fintype U) (_ : Fintype Y)
      (P_U : U → ℝ) (Q : U → Fin v → Y → ℝ) (P_hat : (Fin n → U × Y) → Fin v → ℝ),
      IsSharedLDP P_U Q ε ∧ IsUnbiasedShared P_U Q P_hat ∧ L = schemeLoss P_U Q P_hat }.Nonempty :=
  ⟨_, Unit, Fin v, inferInstance, inferInstance, fun _ ↦ 1, fun _ ↦ kAryRR v ε,
    fun w ↦ kAryRREstimator n v hn ε (fun i ↦ (w i).2),
    isNoSharedLDP_iff_unit.mp (isNoSharedLDP_kAryRR hv hε),
    isUnbiasedNoShared_iff_unit.mp (isUnbiasedNoShared_kAryRR hn hv hε), rfl⟩
lemma unbiasedOptimalPUT_bddBelow (n v : ℕ) (ε : ℝ) :
    BddBelow { L : ℝ | ∃ (U Y : Type) (_ : Fintype U) (_ : Fintype Y)
      (P_U : U → ℝ) (Q : U → Fin v → Y → ℝ) (P_hat : (Fin n → U × Y) → Fin v → ℝ),
      IsSharedLDP P_U Q ε ∧ IsUnbiasedShared P_U Q P_hat ∧ L = schemeLoss P_U Q P_hat } :=
  ⟨0, by rintro _ ⟨_, _, _, _, P_U, Q, P_hat, hLDP, _, rfl⟩
         exact schemeLoss_nonneg P_U Q P_hat hLDP.isProbDist_U.nonneg
           fun u x y ↦ (hLDP.isProbDist_Q u x).nonneg y⟩
lemma unbiasedOptimalPUT_nonneg (n v : ℕ) (ε : ℝ) : 0 ≤ unbiasedOptimalPUT n v ε :=
  Real.sInf_nonneg fun _ ⟨_, _, _, _, P_U, Q, P_hat, hLDP, _, hL⟩ ↦
    hL ▸ schemeLoss_nonneg P_U Q P_hat hLDP.isProbDist_U.nonneg
      fun u x y ↦ (hLDP.isProbDist_Q u x).nonneg y
lemma unbiasedOptimalPUT_le_schemeLoss {n v : ℕ} {U Y : Type*} [Fintype U] [Fintype Y]
    {P_U : U → ℝ} {Q : U → Fin v → Y → ℝ} {ε : ℝ} (hLDP : IsSharedLDP P_U Q ε)
    {P_hat : (Fin n → U × Y) → Fin v → ℝ} (hunb : IsUnbiasedShared P_U Q P_hat) :
    unbiasedOptimalPUT n v ε ≤ schemeLoss P_U Q P_hat := by
  obtain ⟨U₀, Y₀, _, _, P_U₀, Q₀, P_hat₀, hLDP_iff, hunb_iff, hloss⟩ :=
    exists_typeZero_equiv_schemeLoss P_U Q P_hat ε
  rw [unbiasedOptimalPUT_def, ← hloss]
  exact csInf_le (unbiasedOptimalPUT_bddBelow n v ε)
    ⟨U₀, Y₀, inferInstance, inferInstance, P_U₀, Q₀, P_hat₀,
      hLDP_iff.mp hLDP, hunb_iff.mp hunb, rfl⟩
lemma optimalPUT_le_unbiasedOptimalPUT {n v : ℕ} (hn : 0 < n) (hv : 0 < v) {ε : ℝ}
    (hε : 0 < ε) : optimalPUT n v ε ≤ unbiasedOptimalPUT n v ε :=
  csInf_le_csInf (optimalPUT_bddBelow n v ε) (unbiasedOptimalPUT_nonempty hn hv hε)
    (by rintro _ ⟨U, Y, _, _, P_U, Q, P_hat, hLDP, _, rfl⟩
        exact ⟨U, Y, inferInstance, inferInstance, P_U, Q, P_hat, hLDP, rfl⟩)

end SampleLawAndLoss

section SharedRandomnessReduction

variable {U X Y : Type*}

/-- Flattened joint channel $\tilde{Q}(u, y \mid x) := Q(y \mid u, x) P_U(u)$ on $U \times Y$. -/
def flattenKernel (P_U : U → ℝ) (Q : U → X → Y → ℝ) (x : X) (p : U × Y) : ℝ :=
  Q p.1 x p.2 * P_U p.1
lemma flattenKernel_def (P_U : U → ℝ) (Q : U → X → Y → ℝ) :
    flattenKernel P_U Q = fun x p ↦ Q p.1 x p.2 * P_U p.1 := by rfl
@[simp, grind =]
lemma flattenKernel_apply (P_U : U → ℝ) (Q : U → X → Y → ℝ) (x : X) (p : U × Y) :
    flattenKernel P_U Q x p = Q p.1 x p.2 * P_U p.1 := by rfl

theorem isDiscreteMarkovKernel_flattenKernel [Fintype U] [Fintype Y] {P_U : U → ℝ}
    {Q : U → X → Y → ℝ} (hU : IsProbDist P_U) (hQ : ∀ u x, IsProbDist (Q u x)) :
    IsDiscreteMarkovKernel (flattenKernel P_U Q) := by
  rw [isDiscreteMarkovKernel_iff]; intro x
  refine isProbDist_iff.mpr ⟨fun p ↦ mul_nonneg ((hQ p.1 x).nonneg p.2) (hU.nonneg p.1), ?_⟩
  rw [Fintype.sum_prod_type]
  have hrow : ∀ u : U, ∑ y : Y, Q u x y * P_U u = P_U u := fun u ↦ by
    rw [← Finset.sum_mul, (hQ u x).sum_eq_one, one_mul]
  simpa [flattenKernel_apply] using (Finset.sum_congr rfl fun u _ ↦ hrow u).trans hU.sum_eq_one

theorem isPureDP_flattenKernel [Fintype U] [Fintype Y] {P_U : U → ℝ} {Q : U → X → Y → ℝ}
    {ε : ℝ} (h : IsSharedLDP P_U Q ε) : IsPureDP (fun _ _ : X ↦ True) (flattenKernel P_U Q) ε := by
  rw [isPureDP_iff_pointwise]; intro x x' _ p; simp only [flattenKernel_apply]
  calc Q p.1 x p.2 * P_U p.1 ≤ (Real.exp ε * Q p.1 x' p.2) * P_U p.1 :=
        mul_le_mul_of_nonneg_right (h.pointwise p.1 x x' p.2) (h.isProbDist_U.nonneg p.1)
    _ = Real.exp ε * (Q p.1 x' p.2 * P_U p.1) := by ring

lemma noSharedSampleWeight_flattenKernel {n v : ℕ} (P_X : Fin v → ℝ) (P_U : U → ℝ)
    (Q : U → Fin v → Y → ℝ) (w : Fin n → U × Y) :
    noSharedSampleWeight n v P_X (flattenKernel P_U Q) w = sampleWeight n v P_X P_U Q w := by
  simp only [noSharedSampleWeight_apply, sampleWeight_apply, singleClientWeight_apply,
    flattenKernel_apply]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by ring

theorem noSharedExpectedSqError_flattenKernel {n v : ℕ} [Fintype U] [Fintype Y]
    (P_X : Fin v → ℝ) (P_U : U → ℝ) (Q : U → Fin v → Y → ℝ)
    (P_hat : (Fin n → U × Y) → Fin v → ℝ) :
    noSharedExpectedSqError P_X (flattenKernel P_U Q) P_hat =
      schemeExpectedSqError P_X P_U Q P_hat := by
  simp only [noSharedExpectedSqError_def, schemeExpectedSqError_def,
    noSharedSampleWeight_flattenKernel]
theorem noSharedSchemeLoss_flattenKernel {n v : ℕ} [Fintype U] [Fintype Y]
    (P_U : U → ℝ) (Q : U → Fin v → Y → ℝ) (P_hat : (Fin n → U × Y) → Fin v → ℝ) :
    noSharedSchemeLoss (flattenKernel P_U Q) P_hat = schemeLoss P_U Q P_hat := by
  simp only [noSharedSchemeLoss_def, schemeLoss_def, noSharedExpectedSqError_flattenKernel]
lemma isUnbiasedNoShared_flattenKernel {n v : ℕ} [Fintype U] [Fintype Y]
    {P_U : U → ℝ} {Q : U → Fin v → Y → ℝ} {P_hat : (Fin n → U × Y) → Fin v → ℝ} :
    IsUnbiasedNoShared (flattenKernel P_U Q) P_hat ↔ IsUnbiasedShared P_U Q P_hat := by
  simp only [isUnbiasedNoShared_iff, isUnbiasedShared_iff, noSharedSampleWeight_flattenKernel]

/-- Support-restricted flattened mechanism $\tilde{Q}(u, y \mid x) := Q(y \mid u, x) P_U(u)$ on the
active pairs $\{(u, y) \in U \times Y \mid y \in \mathcal{Y}_u\}$. -/
def flattenSuppKernel [Fintype Y] (P_U : U → ℝ) (Q : U → X → Y → ℝ) (x : X)
    (p : {p : U × Y // p.2 ∈ activeOutputs Q p.1}) : ℝ := Q p.1.1 x p.1.2 * P_U p.1.1
lemma flattenSuppKernel_def [Fintype Y] (P_U : U → ℝ) (Q : U → X → Y → ℝ) :
    flattenSuppKernel P_U Q = fun x p ↦ Q p.1.1 x p.1.2 * P_U p.1.1 := by rfl
@[simp, grind =]
lemma flattenSuppKernel_apply [Fintype Y] (P_U : U → ℝ) (Q : U → X → Y → ℝ) (x : X)
    (p : {p : U × Y // p.2 ∈ activeOutputs Q p.1}) :
    flattenSuppKernel P_U Q x p = Q p.1.1 x p.1.2 * P_U p.1.1 := by rfl

theorem isNoSharedMechanism_flattenSuppKernel [Fintype U] [Fintype Y]
    {P_U : U → ℝ} {Q : U → X → Y → ℝ} [Fintype {p : U × Y // p.2 ∈ activeOutputs Q p.1}]
    (h : IsSharedMechanism P_U Q) : IsNoSharedMechanism (flattenSuppKernel P_U Q) := by
  classical
  have hK := isDiscreteMarkovKernel_flattenKernel h.isProbDist_U h.isProbDist_Q
  rw [isNoSharedMechanism_iff]
  refine ⟨fun x ↦ isProbDist_iff.mpr ⟨fun p ↦ mul_nonneg ((h.isProbDist_Q p.1.1 x).nonneg p.1.2)
    (h.pos_U p.1.1).le, ?_⟩, fun p ↦ ?_⟩
  · have hsub : ∑ p : {p : U × Y // p.2 ∈ activeOutputs Q p.1}, flattenSuppKernel P_U Q x p =
        ∑ p : U × Y, flattenKernel P_U Q x p := by
      calc ∑ p : {p : U × Y // p.2 ∈ activeOutputs Q p.1}, flattenSuppKernel P_U Q x p
          = ∑ p : {p : U × Y // p.2 ∈ activeOutputs Q p.1}, flattenKernel P_U Q x p.1 := by
              refine Finset.sum_congr rfl fun p _ ↦ ?_
              rw [flattenSuppKernel_apply, flattenKernel_apply]
        _ = ∑ p ∈ Finset.univ.filter (fun p : U × Y ↦ p.2 ∈ activeOutputs Q p.1),
              flattenKernel P_U Q x p :=
            (Finset.sum_subtype _ (fun _ ↦ by simp) (fun p ↦ flattenKernel P_U Q x p)).symm
        _ = ∑ p : U × Y, flattenKernel P_U Q x p := by
            refine Finset.sum_subset (Finset.subset_univ _) fun p _ hp ↦ ?_
            have hp' : p.2 ∉ activeOutputs Q p.1 := by simpa using hp
            rw [flattenKernel_apply, eq_zero_of_notMem_activeOutputs
              (fun x₀ ↦ (h.isProbDist_Q p.1 x₀).nonneg p.2) hp' x, zero_mul]
    exact hsub.trans (hK.sum_eq_one x)
  · obtain ⟨x, hx⟩ := mem_activeOutputs_iff.mp p.2; exact ⟨x, mul_pos hx (h.pos_U p.1.1)⟩

theorem isNoSharedLDP_flattenSuppKernel [Fintype U] [Fintype Y]
    {P_U : U → ℝ} {Q : U → X → Y → ℝ} [Fintype {p : U × Y // p.2 ∈ activeOutputs Q p.1}]
    {ε : ℝ} (h : IsSharedLDP P_U Q ε) : IsNoSharedLDP (flattenSuppKernel P_U Q) ε := by
  rw [isNoSharedLDP_iff_pointwise]
  refine ⟨h.pos_eps, isNoSharedMechanism_flattenSuppKernel h.isSharedMechanism, fun x x' p ↦ ?_⟩
  simp only [flattenSuppKernel_apply]
  calc Q p.1.1 x p.1.2 * P_U p.1.1 ≤ (Real.exp ε * Q p.1.1 x' p.1.2) * P_U p.1.1 :=
        mul_le_mul_of_nonneg_right (h.pointwise p.1.1 x x' p.1.2) (h.isProbDist_U.nonneg p.1.1)
    _ = Real.exp ε * (Q p.1.1 x' p.1.2 * P_U p.1.1) := by ring

lemma noSharedSampleWeight_flattenSuppKernel {n v : ℕ} [Fintype Y] (P_X : Fin v → ℝ)
    (P_U : U → ℝ) (Q : U → Fin v → Y → ℝ)
    (z : Fin n → {p : U × Y // p.2 ∈ activeOutputs Q p.1}) :
    noSharedSampleWeight n v P_X (flattenSuppKernel P_U Q) z =
      sampleWeight n v P_X P_U Q (fun i ↦ (z i).1) := by
  simp only [noSharedSampleWeight_apply, sampleWeight_apply, singleClientWeight_apply,
    flattenSuppKernel_apply]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by ring

private lemma sum_flattenSuppKernel_mul {n v : ℕ} [Fintype U] [Fintype Y]
    {Q : U → Fin v → Y → ℝ} [Fintype {p : U × Y // p.2 ∈ activeOutputs Q p.1}]
    (hQnonneg : ∀ u x y, 0 ≤ Q u x y) (P_X : Fin v → ℝ) (P_U : U → ℝ)
    (g : (Fin n → U × Y) → ℝ) :
    ∑ z : Fin n → {p : U × Y // p.2 ∈ activeOutputs Q p.1},
        noSharedSampleWeight n v P_X (flattenSuppKernel P_U Q) z * g (fun i ↦ (z i).1) =
      ∑ w : Fin n → U × Y, sampleWeight n v P_X P_U Q w * g w := by
  classical
  let f : (Fin n → {p : U × Y // p.2 ∈ activeOutputs Q p.1}) → (Fin n → U × Y) :=
    fun z i ↦ (z i).1
  have hf_inj : Function.Injective f := fun _ _ h ↦ funext fun i ↦ Subtype.ext (congrFun h i)
  have hsub :
      ∑ z : Fin n → {p : U × Y // p.2 ∈ activeOutputs Q p.1},
          noSharedSampleWeight n v P_X (flattenSuppKernel P_U Q) z * g (f z) =
        ∑ w ∈ Finset.univ.image f, sampleWeight n v P_X P_U Q w * g w := by
    rw [Finset.sum_image (fun z₁ _ z₂ _ h ↦ hf_inj h)]
    exact Finset.sum_congr rfl fun z _ ↦ by rw [noSharedSampleWeight_flattenSuppKernel]
  rw [hsub]
  refine Finset.sum_subset (Finset.subset_univ _) fun w _ hw ↦ ?_
  have hnot : ¬ ∀ i : Fin n, (w i).2 ∈ activeOutputs Q (w i).1 := fun hall ↦
    hw (Finset.mem_image.mpr ⟨fun i ↦ ⟨w i, hall i⟩, Finset.mem_univ _, rfl⟩)
  push Not at hnot; obtain ⟨i₀, hi₀⟩ := hnot
  have hsingle0 : singleClientWeight v P_X P_U Q (w i₀) = 0 := by
    rw [singleClientWeight_apply, Finset.sum_eq_zero fun x _ ↦ by
      rw [eq_zero_of_notMem_activeOutputs (fun x' ↦ hQnonneg (w i₀).1 x' (w i₀).2) hi₀ x, mul_zero],
      mul_zero]
  rw [sampleWeight_apply, Finset.prod_eq_zero (Finset.mem_univ i₀) hsingle0, zero_mul]

theorem noSharedExpectedSqError_flattenSuppKernel {n v : ℕ} [Fintype U] [Fintype Y]
    {Q : U → Fin v → Y → ℝ} [Fintype {p : U × Y // p.2 ∈ activeOutputs Q p.1}]
    (hQnonneg : ∀ u x y, 0 ≤ Q u x y) (P_X : Fin v → ℝ) (P_U : U → ℝ)
    (P_hat : (Fin n → U × Y) → Fin v → ℝ) :
    noSharedExpectedSqError P_X (flattenSuppKernel P_U Q) (fun z ↦ P_hat (fun i ↦ (z i).1)) =
      schemeExpectedSqError P_X P_U Q P_hat := by
  rw [noSharedExpectedSqError_def, schemeExpectedSqError_def]
  exact sum_flattenSuppKernel_mul hQnonneg P_X P_U fun w ↦
    ‖(WithLp.equiv 2 (Fin v → ℝ)).symm P_X - (WithLp.equiv 2 (Fin v → ℝ)).symm (P_hat w)‖ ^ 2
theorem noSharedSchemeLoss_flattenSuppKernel {n v : ℕ} [Fintype U] [Fintype Y]
    {Q : U → Fin v → Y → ℝ} [Fintype {p : U × Y // p.2 ∈ activeOutputs Q p.1}]
    (hQnonneg : ∀ u x y, 0 ≤ Q u x y) (P_U : U → ℝ) (P_hat : (Fin n → U × Y) → Fin v → ℝ) :
    noSharedSchemeLoss (flattenSuppKernel P_U Q) (fun z ↦ P_hat (fun i ↦ (z i).1)) =
      schemeLoss P_U Q P_hat := by
  simp_rw [noSharedSchemeLoss_def, schemeLoss_def,
    noSharedExpectedSqError_flattenSuppKernel hQnonneg]
theorem isUnbiasedNoShared_flattenSuppKernel {n v : ℕ} [Fintype U] [Fintype Y]
    {Q : U → Fin v → Y → ℝ} [Fintype {p : U × Y // p.2 ∈ activeOutputs Q p.1}]
    (hQnonneg : ∀ u x y, 0 ≤ Q u x y) (P_U : U → ℝ) (P_hat : (Fin n → U × Y) → Fin v → ℝ) :
    IsUnbiasedNoShared (flattenSuppKernel P_U Q) (fun z ↦ P_hat (fun i ↦ (z i).1)) ↔
      IsUnbiasedShared P_U Q P_hat := by
  simp only [isUnbiasedNoShared_iff, isUnbiasedShared_iff]
  exact forall₃_congr fun P_X _ x ↦ by
    rw [sum_flattenSuppKernel_mul hQnonneg P_X P_U fun w ↦ P_hat w x]

/-- Equivalence of optimal privacy-utility trade-off between shared-randomness and
no-shared-randomness $\varepsilon$-LDP schemes: $M_n(v, \varepsilon) =
M_n^{\mathrm{no\text{-}shared}}(v, \varepsilon)$. -/
theorem optimalPUT_eq_noSharedOptimalPUT (n v : ℕ) (ε : ℝ) :
    optimalPUT n v ε = noSharedOptimalPUT n v ε := by
  classical
  rw [optimalPUT_def, noSharedOptimalPUT_def]
  congr 1; ext L; constructor
  · rintro ⟨U, Y, _, _, P_U, Q, P_hat, hLDP, rfl⟩
    exact ⟨{p : U × Y // p.2 ∈ activeOutputs Q p.1}, inferInstance,
      flattenSuppKernel P_U Q, fun z ↦ P_hat (fun i ↦ (z i).1),
      isNoSharedLDP_flattenSuppKernel hLDP,
      (noSharedSchemeLoss_flattenSuppKernel (fun u x y ↦ (hLDP.isProbDist_Q u x).nonneg y)
        P_U P_hat).symm⟩
  · rintro ⟨Z, _, tildeQ, tildeP_hat, hLDP, rfl⟩
    exact ⟨Unit, Z, inferInstance, inferInstance, fun _ ↦ 1, fun _ ↦ tildeQ,
      fun w ↦ tildeP_hat (fun i ↦ (w i).2), isNoSharedLDP_iff_unit.mp hLDP,
      noSharedSchemeLoss_eq_schemeLoss_unit tildeQ tildeP_hat⟩

/-- Equivalence of optimal privacy-utility trade-off over unbiased $\varepsilon$-LDP schemes
with and without shared randomness. -/
theorem unbiasedOptimalPUT_eq_unbiasedNoSharedOptimalPUT (n v : ℕ) (ε : ℝ) :
    unbiasedOptimalPUT n v ε = unbiasedNoSharedOptimalPUT n v ε := by
  classical
  rw [unbiasedOptimalPUT_def, unbiasedNoSharedOptimalPUT_def]
  congr 1; ext L; constructor
  · rintro ⟨U, Y, _, _, P_U, Q, P_hat, hLDP, hunb, rfl⟩
    have hnn : ∀ u x y, 0 ≤ Q u x y := fun u x y ↦ (hLDP.isProbDist_Q u x).nonneg y
    exact ⟨{p : U × Y // p.2 ∈ activeOutputs Q p.1}, inferInstance,
      flattenSuppKernel P_U Q, fun z ↦ P_hat (fun i ↦ (z i).1),
      isNoSharedLDP_flattenSuppKernel hLDP,
      (isUnbiasedNoShared_flattenSuppKernel hnn P_U P_hat).mpr hunb,
      (noSharedSchemeLoss_flattenSuppKernel hnn P_U P_hat).symm⟩
  · rintro ⟨Z, _, tildeQ, tildeP_hat, hLDP, hunb, rfl⟩
    exact ⟨Unit, Z, inferInstance, inferInstance, fun _ ↦ 1, fun _ ↦ tildeQ,
      fun w ↦ tildeP_hat (fun i ↦ (w i).2), isNoSharedLDP_iff_unit.mp hLDP,
      isUnbiasedNoShared_iff_unit.mp hunb, noSharedSchemeLoss_eq_schemeLoss_unit tildeQ tildeP_hat⟩

end SharedRandomnessReduction

section CommunicationCostAndEntropy

variable {U X Y Z : Type*}

/-- Average uncoded communication cost $C(P_U, Q) = \sum_{u \in U} P_U(u) \log_2 |\mathcal{Y}_u|$
(in bits) of a shared-randomness mechanism $(P_U, Q)$. -/
noncomputable def commCost [Fintype U] [Fintype Y] (P_U : U → ℝ) (Q : U → X → Y → ℝ) : ℝ :=
  ∑ u : U, P_U u * Real.logb 2 (activeOutputs Q u).card
lemma commCost_def [Fintype U] [Fintype Y] (P_U : U → ℝ) (Q : U → X → Y → ℝ) :
    commCost P_U Q = ∑ u : U, P_U u * Real.logb 2 (activeOutputs Q u).card := by rfl
lemma commCost_nonneg [Fintype U] [Fintype Y] {P_U : U → ℝ} (Q : U → X → Y → ℝ)
    (hU : ∀ u, 0 ≤ P_U u) : 0 ≤ commCost P_U Q := by
  refine Finset.sum_nonneg fun u _ ↦ mul_nonneg (hU u) ?_
  rcases Nat.eq_zero_or_pos (activeOutputs Q u).card with h0 | hpos
  · simp [h0]
  · exact Real.logb_nonneg (by norm_num) (by exact_mod_cast hpos)
lemma commCost_le_logb_card [Fintype U] [Fintype Y] [Nonempty X] {P_U : U → ℝ}
    {Q : U → X → Y → ℝ} (hU : IsProbDist P_U) (hQ : ∀ u x, IsProbDist (Q u x)) :
    commCost P_U Q ≤ Real.logb 2 (Fintype.card Y) := by
  calc
    commCost P_U Q ≤ ∑ u : U, P_U u * Real.logb 2 (Fintype.card Y) := by
      refine Finset.sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_left ?_ (hU.nonneg u)
      exact Real.logb_le_logb_of_le (by norm_num)
        (Nat.cast_pos.mpr (activeOutputs_nonempty (hQ u)).card_pos)
        (by exact_mod_cast (activeOutputs Q u).card_le_univ)
    _ = Real.logb 2 (Fintype.card Y) := by rw [← Finset.sum_mul, hU.sum_eq_one, one_mul]
/-- Communication cost of a mechanism without shared randomness $\tilde{Q} : X \to Z \to
\mathbb{R}$ equals $\log_2 |Z|$. -/
lemma commCost_noShared_eq [Fintype Z] {tildeQ : X → Z → ℝ} (htildeQ : IsNoSharedMechanism tildeQ) :
    commCost (fun _ : Unit ↦ (1 : ℝ)) (fun _ ↦ tildeQ) = Real.logb 2 (Fintype.card Z) := by
  rw [commCost_def, Fintype.sum_unique, one_mul,
    activeOutputs_eq_univ_of_forall_exists_pos htildeQ.exists_pos, Finset.card_univ]
lemma commCost_comp_equiv {U₁ U₂ Y₁ Y₂ : Type*} [Fintype U₁] [Fintype U₂]
    [Fintype Y₁] [Fintype Y₂] (eU : U₂ ≃ U₁) (eY : Y₂ ≃ Y₁) (P_U : U₁ → ℝ)
    (Q : U₁ → X → Y₁ → ℝ) :
    commCost (P_U ∘ eU) (fun u x y ↦ Q (eU u) x (eY y)) = commCost P_U Q := by
  simp only [commCost_def, Function.comp_apply]
  have hcard : ∀ u : U₂,
      (activeOutputs (fun u' x y ↦ Q (eU u') x (eY y)) u).card =
        (activeOutputs Q (eU u)).card := fun u ↦ by
    classical
    exact Finset.card_bij (fun y _ ↦ eY y) (fun y hy ↦ by simpa using hy)
      (fun _ _ _ _ h ↦ eY.injective h) (fun y hy ↦ ⟨eY.symm y, by simpa using hy, by simp⟩)
  simp_rw [hcard]; exact eU.sum_comp fun u ↦ P_U u * Real.logb 2 (activeOutputs Q u).card
/-- Base-2 Shannon entropy formula $H_2(P_U) = -\sum_{u \in U} P_U(u) \log_2 P_U(u)$. -/
theorem pmfEntropyBase_two_eq [Fintype U] {P_U : U → ℝ} (hPU : IsProbDist P_U) :
    pmfEntropyBase 2 hPU.toPMF = -∑ u : U, P_U u * Real.logb 2 (P_U u) := by
  rw [pmfEntropyBase_def, Finset.sum_div, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [hPU.toReal_toPMF_apply]; simp [Real.negMulLog_def, Real.logb]; ring

end CommunicationCostAndEntropy

section BinaryRRWitness

/-- Binary randomized response mechanism on $\mathrm{Fin}\,2$ with privacy parameter
$\varepsilon > 0$. -/
noncomputable def binaryRR (ε : ℝ) (x z : Fin 2) : ℝ :=
  if x = z then Real.exp ε / (Real.exp ε + 1) else 1 / (Real.exp ε + 1)
lemma binaryRR_def (ε : ℝ) :
    binaryRR ε = fun x z ↦ if x = z then Real.exp ε / (Real.exp ε + 1) else 1 / (Real.exp ε + 1) :=
  by rfl

/-- Canonical unbiased estimator for binary randomized response on $n$ i.i.d. reports. -/
noncomputable def binaryRREstimator (n : ℕ) (ε : ℝ) (z : Fin n → Fin 2) (x : Fin 2) : ℝ :=
  ((Real.exp ε + 1) * (∑ i : Fin n, if z i = x then (1 : ℝ) else 0) / n - 1) / (Real.exp ε - 1)
lemma binaryRREstimator_def (n : ℕ) (ε : ℝ) :
    binaryRREstimator n ε = fun z x ↦
      ((Real.exp ε + 1) * (∑ i : Fin n, if z i = x then (1 : ℝ) else 0) / n - 1) /
        (Real.exp ε - 1) := by rfl

private lemma binaryRR_eq_kAryRR (ε : ℝ) : binaryRR ε = kAryRR 2 ε := by
  ext x z; simp only [binaryRR, kAryRR, Nat.cast_ofNat]; ring_nf

lemma isNoSharedMechanism_binaryRR {ε : ℝ} : IsNoSharedMechanism (binaryRR ε) := by
  have hD : 0 < Real.exp ε + 1 := by positivity
  rw [isNoSharedMechanism_iff]
  refine ⟨fun x ↦ isProbDist_iff.mpr ⟨fun z ↦ ?_, ?_⟩, fun z ↦ ⟨z, ?_⟩⟩
  · dsimp [binaryRR]; split_ifs <;> positivity
  · rw [Fin.sum_univ_two]; fin_cases x
    · simp [binaryRR]; field_simp [hD.ne']
    · simp [binaryRR]; field_simp [hD.ne']; ring
  · simp [binaryRR, hD, Real.exp_pos]
theorem isNoSharedLDP_binaryRR {ε : ℝ} (hε : 0 < ε) : IsNoSharedLDP (binaryRR ε) ε := by
  simpa [binaryRR_eq_kAryRR] using isNoSharedLDP_kAryRR (v := 2) (by norm_num) hε
theorem isSharedLDP_binaryRR_unit {ε : ℝ} (hε : 0 < ε) :
    IsSharedLDP (fun _ : Unit ↦ 1) (fun _ ↦ binaryRR ε) ε :=
  isNoSharedLDP_iff_unit.mp (isNoSharedLDP_binaryRR hε)
/-- Binary randomized response on $\mathrm{Fin}\,2$ has communication cost $1$ bit. -/
theorem commCost_binaryRR_unit (ε : ℝ) :
    commCost (fun _ : Unit ↦ 1) (fun _ ↦ binaryRR ε) = 1 := by
  rw [commCost_noShared_eq isNoSharedMechanism_binaryRR, Fintype.card_fin]
  norm_num [Real.logb_self_eq_one]
private lemma binaryRRProb_apply {P_X : Fin 2 → ℝ} (hX : IsProbDist P_X) {ε : ℝ} (hε : 0 < ε)
    (x : Fin 2) :
    kAryRRProb P_X ε x = ((Real.exp ε - 1) * P_X x + 1) / (Real.exp ε + 1) := by
  have h := kAryRRProb_apply (v := 2) (by norm_num) hX hε x
  rw [show Real.exp ε + ((2 : ℕ) : ℝ) - 1 = Real.exp ε + 1 by norm_num; ring] at h
  exact h

private lemma sum_prodTypeDist_centered_pair {n : ℕ} {q : Fin 2 → ℝ} (hq : IsProbDist q)
    (x : Fin 2) {i k : Fin n} (hik : i ≠ k) :
    ∑ z : Fin n → Fin 2, prodTypeDist (fun _ ↦ q) z *
        (((if z i = x then (1 : ℝ) else 0) - q x) * ((if z k = x then (1 : ℝ) else 0) - q x)) =
      0 := by
  rw [sum_typeProfile_eq_sum_otherTypes i, Finset.sum_comm]
  refine Finset.sum_eq_zero fun θo _ ↦ ?_
  have hsub : ∀ y : Fin 2,
      prodTypeDist (fun _ ↦ q) (extendProfile i y θo) *
          (((if extendProfile i y θo i = x then (1 : ℝ) else 0) - q x) *
            ((if extendProfile i y θo k = x then (1 : ℝ) else 0) - q x)) =
        (otherTypeDist (fun _ ↦ q) i θo * ((if θo ⟨k, hik.symm⟩ = x then (1 : ℝ) else 0) - q x)) *
          (q y * ((if y = x then (1 : ℝ) else 0) - q x)) := fun y ↦ by
    rw [prodTypeDist_extendProfile, extendProfile_self, extendProfile_ne hik.symm]; ring
  simp_rw [hsub, ← Finset.mul_sum]
  have hzero : ∑ y : Fin 2, q y * ((if y = x then (1 : ℝ) else 0) - q x) = 0 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero]
    simp [← Finset.sum_mul, hq.sum_eq_one]
  rw [hzero, mul_zero]

private lemma sum_prodTypeDist_centered_sq {n : ℕ} {q : Fin 2 → ℝ} (hq : IsProbDist q)
    (x : Fin 2) (i : Fin n) :
    ∑ z : Fin n → Fin 2, prodTypeDist (fun _ ↦ q) z *
        ((if z i = x then (1 : ℝ) else 0) - q x) ^ 2 = q x * (1 - q x) := by
  rw [sum_typeProfile_eq_sum_otherTypes i]
  have hterm : ∀ y : Fin 2, ∑ θo : OtherTypes (fun _ : Fin n ↦ Fin 2) i,
      prodTypeDist (fun _ ↦ q) (extendProfile i y θo) *
        ((if extendProfile i y θo i = x then (1 : ℝ) else 0) - q x) ^ 2 =
      q y * ((if y = x then (1 : ℝ) else 0) - q x) ^ 2 := fun y ↦ by
    have ht : ∀ θo : OtherTypes (fun _ : Fin n ↦ Fin 2) i,
        prodTypeDist (fun _ ↦ q) (extendProfile i y θo) *
          ((if extendProfile i y θo i = x then (1 : ℝ) else 0) - q x) ^ 2 =
        otherTypeDist (fun _ ↦ q) i θo * (q y * ((if y = x then (1 : ℝ) else 0) - q x) ^ 2) :=
      fun θo ↦ by rw [prodTypeDist_extendProfile, extendProfile_self]; ring
    simp_rw [ht, ← Finset.sum_mul, sum_otherTypeDist (fun _ ↦ hq) i, one_mul]
  simp_rw [hterm, Fin.sum_univ_two]
  have hq1 : q 1 = 1 - q 0 := by
    linarith [show q 0 + q 1 = 1 from by simpa [Fin.sum_univ_two] using hq.sum_eq_one]
  fin_cases x <;> · simp [hq1]; ring

private lemma sum_prodTypeDist_sum_centered_sq {n : ℕ} {q : Fin 2 → ℝ} (hq : IsProbDist q)
    (x : Fin 2) :
    ∑ z : Fin n → Fin 2, prodTypeDist (fun _ ↦ q) z *
        (∑ i : Fin n, ((if z i = x then (1 : ℝ) else 0) - q x)) ^ 2 =
      (n : ℝ) * (q x * (1 - q x)) := by
  have hsq : ∀ z : Fin n → Fin 2,
      prodTypeDist (fun _ ↦ q) z * (∑ i : Fin n, ((if z i = x then (1 : ℝ) else 0) - q x)) ^ 2 =
        ∑ i : Fin n, ∑ k : Fin n, prodTypeDist (fun _ ↦ q) z *
          (((if z i = x then (1 : ℝ) else 0) - q x) *
            ((if z k = x then (1 : ℝ) else 0) - q x)) := fun z ↦ by
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
  simp_rw [hsq]; rw [Finset.sum_comm]
  have hinner : ∀ i : Fin n, ∑ z : Fin n → Fin 2, ∑ k : Fin n, prodTypeDist (fun _ ↦ q) z *
      (((if z i = x then (1 : ℝ) else 0) - q x) *
        ((if z k = x then (1 : ℝ) else 0) - q x)) = q x * (1 - q x) := fun i ↦ by
    rw [Finset.sum_comm, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hdiag : ∑ z : Fin n → Fin 2, prodTypeDist (fun _ ↦ q) z *
        (((if z i = x then (1 : ℝ) else 0) - q x) *
          ((if z i = x then (1 : ℝ) else 0) - q x)) = q x * (1 - q x) := by
      simp_rw [← sq]; exact sum_prodTypeDist_centered_sq hq x i
    have hoff : ∑ k ∈ Finset.univ.erase i, ∑ z : Fin n → Fin 2, prodTypeDist (fun _ ↦ q) z *
        (((if z i = x then (1 : ℝ) else 0) - q x) *
          ((if z k = x then (1 : ℝ) else 0) - q x)) = 0 :=
      Finset.sum_eq_zero fun k hk ↦
        sum_prodTypeDist_centered_pair hq x (Finset.mem_erase.mp hk).1.symm
    rw [hdiag, hoff, add_zero]
  simp_rw [hinner, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]

/-- `binaryRREstimator` is unbiased for `binaryRR` whenever $n > 0$ and $\varepsilon > 0$. -/
theorem isUnbiasedNoShared_binaryRR {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) :
    IsUnbiasedNoShared (binaryRR ε) (binaryRREstimator n ε) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hexp_sub : Real.exp ε - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr hε)).ne'
  have hD : Real.exp ε + 1 ≠ 0 := (add_pos (Real.exp_pos ε) one_pos).ne'
  rw [isUnbiasedNoShared_iff]; intro P_X hX x
  let q := kAryRRProb P_X ε
  have hq : IsProbDist q := kAryRRProb_isProbDist (by norm_num) hX hε
  have hP : IsProbDist (prodTypeDist (fun _ : Fin n ↦ q)) := isProbDist_prodTypeDist fun _ ↦ hq
  have hsw : ∀ z : Fin n → Fin 2, noSharedSampleWeight n 2 P_X (binaryRR ε) z =
      prodTypeDist (fun _ ↦ q) z := fun z ↦ by
    simp only [noSharedSampleWeight_apply, prodTypeDist_apply, binaryRR_eq_kAryRR]; rfl
  have hdecomp : ∀ z : Fin n → Fin 2,
      prodTypeDist (fun _ ↦ q) z * binaryRREstimator n ε z x =
        ((Real.exp ε + 1) / ((n : ℝ) * (Real.exp ε - 1))) *
          (∑ i : Fin n, prodTypeDist (fun _ ↦ q) z * (if z i = x then (1 : ℝ) else 0)) -
          prodTypeDist (fun _ ↦ q) z / (Real.exp ε - 1) := fun z ↦ by
    rw [binaryRREstimator, ← Finset.mul_sum]; field_simp [hn_ne, hexp_sub]
  simp_rw [hsw, hdecomp, Finset.sum_sub_distrib, ← Finset.sum_div, hP.sum_eq_one]
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp_rw [sum_prodTypeDist_coord hq x, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  change ((Real.exp ε + 1) / ((n : ℝ) * (Real.exp ε - 1))) * ((n : ℝ) * kAryRRProb P_X ε x) -
      1 / (Real.exp ε - 1) = P_X x
  rw [binaryRRProb_apply hX hε x]; field_simp [hn_ne, hexp_sub, hD]; ring

theorem isUnbiasedShared_binaryRR_unit {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) :
    IsUnbiasedShared (fun _ : Unit ↦ 1) (fun _ ↦ binaryRR ε)
      (fun w ↦ binaryRREstimator n ε (fun i ↦ (w i).2)) :=
  isUnbiasedNoShared_iff_unit.mp (isUnbiasedNoShared_binaryRR hn hε)

/-- Exact expected squared error of binary randomized response for any $P_X \in \Delta_2$. -/
theorem noSharedExpectedSqError_binaryRR {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε : 0 < ε)
    {P_X : Fin 2 → ℝ} (hX : IsProbDist P_X) :
    noSharedExpectedSqError P_X (binaryRR ε) (binaryRREstimator n ε) =
      2 * ((Real.exp ε - 1) * P_X 0 + 1) * ((Real.exp ε - 1) * (1 - P_X 0) + 1) /
        (n * (Real.exp ε - 1) ^ 2) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hexp_sub : Real.exp ε - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr hε)).ne'
  have hD : Real.exp ε + 1 ≠ 0 := (add_pos (Real.exp_pos ε) one_pos).ne'
  let q := kAryRRProb P_X ε
  have hq : IsProbDist q := kAryRRProb_isProbDist (by norm_num) hX hε
  have hsw : ∀ z : Fin n → Fin 2, noSharedSampleWeight n 2 P_X (binaryRR ε) z =
      prodTypeDist (fun _ ↦ q) z := fun z ↦ by
    simp only [noSharedSampleWeight_apply, prodTypeDist_apply, binaryRR_eq_kAryRR]; rfl
  rw [noSharedExpectedSqError_eq_sum]; simp_rw [hsw, Finset.mul_sum]; rw [Finset.sum_comm]
  have hcoord : ∀ x : Fin 2,
      ∑ z : Fin n → Fin 2, prodTypeDist (fun _ ↦ q) z * (P_X x - binaryRREstimator n ε z x) ^ 2 =
        ((Real.exp ε + 1) ^ 2 / ((n : ℝ) * (Real.exp ε - 1) ^ 2)) * (q x * (1 - q x)) := fun x ↦ by
    let c : ℝ := (Real.exp ε + 1) / ((n : ℝ) * (Real.exp ε - 1))
    have hPx : P_X x = ((Real.exp ε + 1) * q x - 1) / (Real.exp ε - 1) := by
      dsimp [q]; rw [binaryRRProb_apply hX hε x]; field_simp [hD, hexp_sub]; ring
    have hdiff : ∀ z : Fin n → Fin 2,
        prodTypeDist (fun _ ↦ q) z * (P_X x - binaryRREstimator n ε z x) ^ 2 =
          c ^ 2 * (prodTypeDist (fun _ ↦ q) z *
            (∑ i : Fin n, ((if z i = x then (1 : ℝ) else 0) - q x)) ^ 2) := fun z ↦ by
      have hconst : ∑ _ : Fin n, q x = (n : ℝ) * q x := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      have hl : P_X x - binaryRREstimator n ε z x =
          -c * ∑ i : Fin n, ((if z i = x then (1 : ℝ) else 0) - q x) := by
        rw [Finset.sum_sub_distrib, hconst, hPx]
        dsimp [c, binaryRREstimator]; field_simp [hn_ne, hexp_sub]; ring
      rw [hl, mul_pow, neg_sq]; ring
    simp_rw [hdiff, ← Finset.mul_sum, sum_prodTypeDist_sum_centered_sq hq x]
    dsimp [c]; field_simp [hn_ne, hexp_sub]
  rw [Fin.sum_univ_two, hcoord 0, hcoord 1]
  have hq1 : q 1 * (1 - q 1) = q 0 * (1 - q 0) := by
    have : q 1 = 1 - q 0 := by
      linarith [show q 0 + q 1 = 1 from by simpa [Fin.sum_univ_two] using hq.sum_eq_one]
    rw [this]; ring
  rw [hq1]
  change ((Real.exp ε + 1) ^ 2 / ((n : ℝ) * (Real.exp ε - 1) ^ 2)) *
      (kAryRRProb P_X ε 0 * (1 - kAryRRProb P_X ε 0)) +
      ((Real.exp ε + 1) ^ 2 / ((n : ℝ) * (Real.exp ε - 1) ^ 2)) *
      (kAryRRProb P_X ε 0 * (1 - kAryRRProb P_X ε 0)) = _
  rw [binaryRRProb_apply hX hε 0]; field_simp [hn_ne, hexp_sub, hD]; ring

/-- Exact worst-case estimation loss of binary randomized response on $\mathrm{Fin}\,2$:
$L_n(2, \mathrm{RR}_\varepsilon, \hat{P}_n) =
\frac{(e^\varepsilon + 1)^2}{2 n (e^\varepsilon - 1)^2}$. -/
theorem noSharedSchemeLoss_binaryRR {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) :
    noSharedSchemeLoss (binaryRR ε) (binaryRREstimator n ε) =
      (Real.exp ε + 1) ^ 2 / (2 * n * (Real.exp ε - 1) ^ 2) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hexp_sub : 0 < Real.exp ε - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hε)
  refine le_antisymm (noSharedSchemeLoss_le_of_forall (v := 2) (by norm_num) _ _ ?_) ?_
  · intro P_X hX; rw [noSharedExpectedSqError_binaryRR hn hε hX]
    have hprod : ((Real.exp ε - 1) * P_X 0 + 1) * ((Real.exp ε - 1) * (1 - P_X 0) + 1) ≤
        (Real.exp ε + 1) ^ 2 / 4 := by
      have hsq : 0 ≤ ((Real.exp ε - 1) * (2 * P_X 0 - 1)) ^ 2 := sq_nonneg _; linarith
    have hnum : 2 * ((Real.exp ε - 1) * P_X 0 + 1) * ((Real.exp ε - 1) * (1 - P_X 0) + 1) ≤
        (Real.exp ε + 1) ^ 2 / 2 := by linarith
    exact (div_le_div_of_nonneg_right hnum (by positivity :
      0 ≤ (n : ℝ) * (Real.exp ε - 1) ^ 2)).trans_eq (by field_simp [hn_pos.ne', hexp_sub.ne'])
  · let P_half : Fin 2 → ℝ := binaryPrior (1 / 2)
    have hP_half : IsProbDist P_half := isProbDist_binaryPrior (by norm_num) (by norm_num)
    have hle := noSharedExpectedSqError_le_noSharedSchemeLoss hP_half (binaryRR ε)
      (binaryRREstimator n ε)
    rw [noSharedExpectedSqError_binaryRR hn hε hP_half] at hle
    have heq : 2 * ((Real.exp ε - 1) * P_half 0 + 1) * ((Real.exp ε - 1) * (1 - P_half 0) + 1) /
        ((n : ℝ) * (Real.exp ε - 1) ^ 2) =
        (Real.exp ε + 1) ^ 2 / (2 * n * (Real.exp ε - 1) ^ 2) := by
      rw [show P_half 0 = 1 / 2 from binaryPrior_zero (1 / 2)]
      field_simp [hn_pos.ne', hexp_sub.ne']; ring
    exact heq ▸ hle

end BinaryRRWitness


end Papers.arxiv_2307_03962
