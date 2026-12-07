module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yueqi Sheng, Qiang Wu, "Central limit
   theorem of overlap for the mean field Ghatak–Sherrington model", arXiv:2312.15774 (v2),
   https://arxiv.org/abs/2312.15774, DOI: https://doi.org/10.1063/5.0213436. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_15774.DerivSTSums

import Mathlib.Tactic

/-!
# Cavity Derivative Identities for `(T, S)` Products

This module formalizes Lemmas `derivative T` and `derivative S` (Section 4.3 of
Sheng–Wu, `arXiv:2312.15774v2`), evaluating the cavity derivative `nu0Deriv` of any `(T, S)`
basis product in terms of `nuST` and peeled-off variance constants up to `O_N(a + b + 1)`.

## Main declarations

- `lem_derivative_T_of_factors`, `lem_derivative_S_of_factors`: general factor-list versions.
- `lem_derivative_T`, `lem_derivative_S`: asymptotic evaluation of the `T`- and `S`-peeled
  cavity derivative terms to order `O_N(a + b + 1)`.

## Source correspondence

- `main.tex` (`arXiv:2312.15774v2`): Section 4.3
  (`\label{derivative T}`, `\label{derivative S}`).
-/

public section

open Finset Filter
open scoped BigOperators

namespace Papers.arxiv_2312_15774

private lemma overlapMinus_congr_lt {N S K : ℕ} (hN : 1 ≤ N) (k l : Fin K)
    {σ τ : Fin K → Config N S} (hst : ∀ r : Fin K, ∀ i : Fin N, i.1 < N - 1 → σ r i = τ r i) :
    overlapMinus hN k l σ = overlapMinus hN k l τ := by
  have hsum : ∀ η : Fin K → Config N S,
      overlapMinus hN k l η =
        (∑ i ∈ Finset.univ.erase (lastSiteIdx hN), (η k i).toReal * (η l i).toReal) / (N : ℝ) := by
    intro η
    rw [overlapMinus_def, overlap_def, lastSpinProd_def, lastSpin_def, lastSpin_def,
      ← lastSiteIdx_def hN]
    have hadd : (∑ i : Fin N, (η k i).toReal * (η l i).toReal) =
        (∑ i ∈ Finset.univ.erase (lastSiteIdx hN), (η k i).toReal * (η l i).toReal) +
          (η k (lastSiteIdx hN)).toReal * (η l (lastSiteIdx hN)).toReal :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ _)).symm.trans (add_comm _ _)
    rw [hadd, add_div, add_sub_cancel_right]
  rw [hsum σ, hsum τ]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hlt : i.1 < N - 1 := by
    have hne : i ≠ lastSiteIdx hN := (Finset.mem_erase.mp hi).1
    have hlast : (lastSiteIdx hN).1 = N - 1 := by simp [lastSiteIdx_def]
    have h1 : i.1 < N := i.2
    have h2 : i.1 ≠ N - 1 := fun h0 ↦ hne (Fin.ext (h0.trans hlast.symm))
    omega
  rw [hst k i hlt, hst l i hlt]

private lemma ovMinusProd_congr_lt {N S : ℕ} (hN : 1 ≤ N) (β D h : ℝ)
    (factors : List (BasisIdx 0)) (t : Finset (Fin factors.length)) {K : ℕ}
    (emb : Fin (0 + 2 * factors.length) ↪ Fin K) {σ τ : Fin K → Config N S}
    (hst : ∀ r : Fin K, ∀ i : Fin N, i.1 < N - 1 → σ r i = τ r i) :
    ovMinusProd hN β D h factors t (σ ∘ emb) = ovMinusProd hN β D h factors t (τ ∘ emb) := by
  simp only [ovMinusProd_def]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  rcases basisIdx0_eq_t_or_s (factors.get v) with h0 | h0
  · simp only [h0, basisOverlapFactorMinus_t]
    congr 1; exact overlapMinus_congr_lt hN _ _ fun r i hi ↦ hst (emb r) i hi
  · simp only [h0, basisOverlapFactorMinus_s]
    congr 1; exact overlapMinus_congr_lt hN _ _ fun r i hi ↦ hst (emb r) i hi

private lemma nu0_lastSpin_factor_mul_inter_t {N S : ℕ} (hN : 1 ≤ N) (β D h : ℝ)
    (factors : List (BasisIdx 0)) (t : Finset (Fin factors.length)) (v₀ : Fin factors.length)
    (x y : Fin (4 * (0 + 2 * factors.length))) :
    let M := 0 + 2 * factors.length
    let emb : Fin (0 + 2 * factors.length) ↪ Fin (4 * M) := Fin.castLEEmb (by omega)
    let p := fixedPointP S β D h; let q := fixedPointQ S β D h
    let e := freshEmb 0 factors.length
    let r₁ := freshR1 0 factors.length; let r₂ := freshR2 0 factors.length
    nu0 (N := N) (S := S) hN β D h (fun σ ↦
        lastSpinProd hN x y σ * (overlapMinus hN x y σ - targetOverlap S β D h x y) *
          (basisLastSpinFactor hN p q e .t (r₁ v₀) (r₂ v₀) (σ ∘ emb) *
            ovMinusProd hN β D h factors t (σ ∘ emb))) =
      coeffT S β D h (emb (r₁ v₀)) (emb (r₂ v₀)) x y *
        nu0 (N := N) (S := S) hN β D h (fun σ ↦
          (overlapMinus hN x y σ - targetOverlap S β D h x y) *
            ovMinusProd hN β D h factors t (σ ∘ emb)) := by
  dsimp only
  let M := 0 + 2 * factors.length
  let emb : Fin (0 + 2 * factors.length) ↪ Fin (4 * M) := Fin.castLEEmb (by omega)
  let p := fixedPointP S β D h; let q := fixedPointQ S β D h
  let r₁ := freshR1 0 factors.length; let r₂ := freshR2 0 factors.length
  let F : (Fin (4 * M) → Spin S) → ℝ := fun s ↦
    ((s (emb (r₁ v₀))).toReal * (s (emb (r₂ v₀))).toReal - q) * ((s x).toReal * (s y).toReal)
  have heq : (fun σ : Fin (4 * M) → Config N S ↦
      lastSpinProd hN x y σ * (overlapMinus hN x y σ - targetOverlap S β D h x y) *
        (basisLastSpinFactor hN p q (freshEmb 0 factors.length) .t (r₁ v₀) (r₂ v₀) (σ ∘ emb) *
          ovMinusProd hN β D h factors t (σ ∘ emb))) =
      fun σ ↦ F (fun r ↦ σ r (lastSiteIdx hN)) *
        ((overlapMinus hN x y σ - targetOverlap S β D h x y) *
          ovMinusProd hN β D h factors t (σ ∘ emb)) := funext fun σ ↦ by
    simp only [F, basisLastSpinFactor_t, lastSpinProd_def, lastSpin_def, lastSiteIdx_def,
      Function.comp_apply]
    ring
  rw [heq, nu0_lastSpin_mul_eq hN β D h F _ fun σ τ hst ↦ by
    congr 1
    · congr 1; exact overlapMinus_congr_lt hN x y hst
    · exact ovMinusProd_congr_lt hN β D h factors t emb hst]
  rw [nu0Fixed_t_mul β D h (emb.injective.ne (freshR1_ne_freshR2 v₀ v₀))]

private lemma nu0_lastSpin_factor_mul_inter_s {N S : ℕ} (hN : 1 ≤ N) (β D h : ℝ)
    (factors : List (BasisIdx 0)) (t : Finset (Fin factors.length)) (v₀ : Fin factors.length)
    (x y : Fin (4 * (0 + 2 * factors.length))) :
    let M := 0 + 2 * factors.length
    let emb : Fin (0 + 2 * factors.length) ↪ Fin (4 * M) := Fin.castLEEmb (by omega)
    let p := fixedPointP S β D h; let q := fixedPointQ S β D h
    let e := freshEmb 0 factors.length
    let r₁ := freshR1 0 factors.length; let r₂ := freshR2 0 factors.length
    nu0 (N := N) (S := S) hN β D h (fun σ ↦
        lastSpinProd hN x y σ * (overlapMinus hN x y σ - targetOverlap S β D h x y) *
          (basisLastSpinFactor hN p q e .s (r₁ v₀) (r₂ v₀) (σ ∘ emb) *
            ovMinusProd hN β D h factors t (σ ∘ emb))) =
      coeffS S β D h (emb (r₁ v₀)) x y *
        nu0 (N := N) (S := S) hN β D h (fun σ ↦
          (overlapMinus hN x y σ - targetOverlap S β D h x y) *
            ovMinusProd hN β D h factors t (σ ∘ emb)) := by
  dsimp only
  let M := 0 + 2 * factors.length
  let emb : Fin (0 + 2 * factors.length) ↪ Fin (4 * M) := Fin.castLEEmb (by omega)
  let p := fixedPointP S β D h
  let r₁ := freshR1 0 factors.length; let r₂ := freshR2 0 factors.length
  let F : (Fin (4 * M) → Spin S) → ℝ := fun s ↦
    ((s (emb (r₁ v₀))).toReal ^ 2 - p) * ((s x).toReal * (s y).toReal)
  have heq : (fun σ : Fin (4 * M) → Config N S ↦
      lastSpinProd hN x y σ * (overlapMinus hN x y σ - targetOverlap S β D h x y) *
        (basisLastSpinFactor hN p (fixedPointQ S β D h) (freshEmb 0 factors.length) .s (r₁ v₀)
            (r₂ v₀) (σ ∘ emb) *
          ovMinusProd hN β D h factors t (σ ∘ emb))) =
      fun σ ↦ F (fun r ↦ σ r (lastSiteIdx hN)) *
        ((overlapMinus hN x y σ - targetOverlap S β D h x y) *
          ovMinusProd hN β D h factors t (σ ∘ emb)) := funext fun σ ↦ by
    simp only [F, basisLastSpinFactor_s, lastSpinProd_def, lastSpin_def, lastSiteIdx_def,
      Function.comp_apply, sq]
    ring
  rw [heq, nu0_lastSpin_mul_eq hN β D h F _ fun σ τ hst ↦ by
    congr 1
    · congr 1; exact overlapMinus_congr_lt hN x y hst
    · exact ovMinusProd_congr_lt hN β D h factors t emb hst]
  rw [nu0Fixed_s_mul β D h (emb (r₁ v₀))]

/-- General-list `T`-derivative evaluation (`derivative T`) up to `O_N(|t| + 2)`. -/
theorem lem_derivative_T_of_factors {S : ℕ} {β : ℝ} (D h : ℝ) (hβ0 : 0 ≤ β)
    (hβ : β < betaTilde S) (factors : List (BasisIdx 0)) (t : Finset (Fin factors.length))
    {v₀ : Fin factors.length} (hv₀ : v₀ ∉ t) (hft0 : factors.get v₀ = .t) :
    let cT := countT factors t; let cS := countS factors t
    isOrderNO ((t.card : ℝ) + 2) (fun N ↦ if hN : 1 ≤ N then
      (nu0Deriv (S := S) hN β D h fun σ ↦
          basisLastSpinFactor (S := S) hN (fixedPointP S β D h) (fixedPointQ S β D h)
              (freshEmb 0 factors.length) (factors.get v₀)
              (freshR1 0 factors.length v₀) (freshR2 0 factors.length v₀) σ *
            ∏ v ∈ t,
              basisOverlapFactorMinus (S := S) hN (fixedPointP S β D h) (fixedPointQ S β D h)
                (freshEmb 0 factors.length) (factors.get v)
                (freshR1 0 factors.length v) (freshR2 0 factors.length v) σ) -
        (β ^ 2 * (constF S β D h - 3 * constG S β D h) * nuST N S β D h (cT + 1) cS +
          β ^ 2 * constE S β D h * nuST N S β D h cT (cS + 1) +
          (cT : ℝ) * (β ^ 2 * (constI5 S β D h * scaledCovC1 N S β D h +
            2 * (2 * constG S β D h - constI3 S β D h) * scaledVarA1 N S β D h +
            constI3 S β D h * scaledVarA2 N S β D h)) * nuST N S β D h (cT - 1) cS +
          (cS : ℝ) * (β ^ 2 * (1 / 2 * constI5 S β D h * scaledVarB1 N S β D h +
            (2 * constG S β D h - constI3 S β D h) * scaledCovC1 N S β D h)) *
            nuST N S β D h cT (cS - 1))
    else 0) := by
  classical
  dsimp only
  let M := 0 + 2 * factors.length
  let emb : Fin (0 + 2 * factors.length) ↪ Fin (4 * M) := Fin.castLEEmb (by omega)
  let j₁ := emb (freshR1 0 factors.length v₀)
  let j₂ := emb (freshR2 0 factors.length v₀)
  let term : Fin (2 * M) × Fin (2 * M) → ℕ → ℝ := fun ab N ↦
    if hN : 1 ≤ N then
      replicaSign M ab.1 ab.2 *
        (coeffT S β D h j₁ j₂ (derivCaFun M ab.1) (derivCaFun M ab.2) *
          (nu0 (N := N) (S := S) hN β D h (fun σ ↦
              (overlapMinus hN (derivCaFun M ab.1) (derivCaFun M ab.2) σ -
                targetOverlap S β D h (derivCaFun M ab.1) (derivCaFun M ab.2)) *
                ovMinusProd hN β D h factors t (σ ∘ emb)) -
            stInterCorrection S β D h N factors emb (derivCaFun M ab.1) (derivCaFun M ab.2) t) -
         coeffT S β D h j₁ j₂ (derivNaFun M ab.1) (derivNaFun M ab.2) *
          (nu0 (N := N) (S := S) hN β D h (fun σ ↦
              (overlapMinus hN (derivNaFun M ab.1) (derivNaFun M ab.2) σ -
                targetOverlap S β D h (derivNaFun M ab.1) (derivNaFun M ab.2)) *
                ovMinusProd hN β D h factors t (σ ∘ emb)) -
            stInterCorrection S β D h N factors emb (derivNaFun M ab.1) (derivNaFun M ab.2) t))
    else 0
  have hterm : ∀ ab ∈ (Finset.univ : Finset (Fin (2 * M) × Fin (2 * M))),
      isOrderNO ((t.card : ℝ) + 2) (term ab) := fun ab _ ↦ by
    have hca := isOrderNO_const_mul
      (coeffT S β D h j₁ j₂ (derivCaFun M ab.1) (derivCaFun M ab.2))
      (nu0_overlapMinus_sub_target_mul_ovMinusProd_st D h hβ0 hβ factors t emb
        (derivCaFun M ab.1) (derivCaFun M ab.2))
    have hna := isOrderNO_const_mul
      (coeffT S β D h j₁ j₂ (derivNaFun M ab.1) (derivNaFun M ab.2))
      (nu0_overlapMinus_sub_target_mul_ovMinusProd_st D h hβ0 hβ factors t emb
        (derivNaFun M ab.1) (derivNaFun M ab.2))
    refine (isOrderNO_congr fun N hN ↦ ?_).mp
      (isOrderNO_const_mul (replicaSign M ab.1 ab.2) (isOrderNO_sub hca hna))
    simp [term, hN]
  have hsum := isOrderNO_const_mul (β ^ 2 / 2) (isOrderNO_sum Finset.univ hterm)
  refine (isOrderNO_congr fun N hN ↦ ?_).mp hsum
  simp only [hN, ↓reduceDIte, hft0]
  rw [nu0Deriv_eq_sum_replicaSign]
  simp_rw [← derivCaFun_def, ← derivNaFun_def]
  have hrew : (∑ a : Fin (2 * M), ∑ b : Fin (2 * M), replicaSign M a b *
      ((nu0 (N := N) (S := S) hN β D h fun σ ↦
          lastSpinProd hN (derivCaFun M a) (derivCaFun M b) σ *
          (overlapMinus hN (derivCaFun M a) (derivCaFun M b) σ -
            targetOverlap S β D h (derivCaFun M a) (derivCaFun M b)) *
          (basisLastSpinFactor hN (fixedPointP S β D h) (fixedPointQ S β D h)
              (freshEmb 0 factors.length) .t (freshR1 0 factors.length v₀)
              (freshR2 0 factors.length v₀) (σ ∘ emb) *
            ∏ v ∈ t, basisOverlapFactorMinus hN (fixedPointP S β D h) (fixedPointQ S β D h)
              (freshEmb 0 factors.length) (factors.get v) (freshR1 0 factors.length v)
              (freshR2 0 factors.length v) (σ ∘ emb))) -
        nu0 (N := N) (S := S) hN β D h fun σ ↦
          lastSpinProd hN (derivNaFun M a) (derivNaFun M b) σ *
          (overlapMinus hN (derivNaFun M a) (derivNaFun M b) σ -
            targetOverlap S β D h (derivNaFun M a) (derivNaFun M b)) *
          (basisLastSpinFactor hN (fixedPointP S β D h) (fixedPointQ S β D h)
              (freshEmb 0 factors.length) .t (freshR1 0 factors.length v₀)
              (freshR2 0 factors.length v₀) (σ ∘ emb) *
            ∏ v ∈ t, basisOverlapFactorMinus hN (fixedPointP S β D h) (fixedPointQ S β D h)
              (freshEmb 0 factors.length) (factors.get v) (freshR1 0 factors.length v)
              (freshR2 0 factors.length v) (σ ∘ emb)))) =
      (∑ x : Fin (2 * M) × Fin (2 * M), term x N) +
        ∑ a : Fin (2 * M), ∑ b : Fin (2 * M), replicaSign M a b *
          (coeffT S β D h j₁ j₂ (derivCaFun M a) (derivCaFun M b) *
            stInterCorrection S β D h N factors emb (derivCaFun M a) (derivCaFun M b) t -
           coeffT S β D h j₁ j₂ (derivNaFun M a) (derivNaFun M b) *
            stInterCorrection S β D h N factors emb (derivNaFun M a) (derivNaFun M b) t) := by
    rw [Fintype.sum_prod_type (fun x ↦ term x N), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [term, hN, ↓reduceDIte]
    have hca := nu0_lastSpin_factor_mul_inter_t (S := S) hN β D h factors t v₀
      (derivCaFun M a) (derivCaFun M b)
    have hna := nu0_lastSpin_factor_mul_inter_t (S := S) hN β D h factors t v₀
      (derivNaFun M a) (derivNaFun M b)
    simp only [ovMinusProd_def] at hca hna
    rw [hca, hna]
    simp only [ovMinusProd_def]
    dsimp only [j₁, j₂, emb]
    ring
  change β ^ 2 / 2 * (∑ x, term x N) = β ^ 2 / 2 * _ - _
  rw [hrew, mul_add (β ^ 2 / 2), lem_T_deriv_sum S β D h N factors t hv₀ hft0]; ring

/-- General-list `S`-derivative evaluation (`derivative S`) up to `O_N(|t| + 2)`. -/
theorem lem_derivative_S_of_factors {S : ℕ} {β : ℝ} (D h : ℝ) (hβ0 : 0 ≤ β)
    (hβ : β < betaTilde S) (factors : List (BasisIdx 0)) (t : Finset (Fin factors.length))
    {v₀ : Fin factors.length} (hv₀ : v₀ ∉ t) (hfs0 : factors.get v₀ = .s) :
    let cT := countT factors t; let cS := countS factors t
    isOrderNO ((t.card : ℝ) + 2) (fun N ↦ if hN : 1 ≤ N then
      (nu0Deriv (S := S) hN β D h fun σ ↦
          basisLastSpinFactor (S := S) hN (fixedPointP S β D h) (fixedPointQ S β D h)
              (freshEmb 0 factors.length) (factors.get v₀)
              (freshR1 0 factors.length v₀) (freshR2 0 factors.length v₀) σ *
            ∏ v ∈ t,
              basisOverlapFactorMinus (S := S) hN (fixedPointP S β D h) (fixedPointQ S β D h)
                (freshEmb 0 factors.length) (factors.get v)
                (freshR1 0 factors.length v) (freshR2 0 factors.length v) σ) -
        (β ^ 2 / 2 * constD S β D h * nuST N S β D h cT (cS + 1) -
          β ^ 2 * constE S β D h * nuST N S β D h (cT + 1) cS +
          (cT : ℝ) * (β ^ 2 * (constK4 S β D h * scaledCovC1 N S β D h +
            2 * (constE S β D h - constK3 S β D h) * scaledVarA1 N S β D h +
            constK3 S β D h * scaledVarA2 N S β D h)) * nuST N S β D h (cT - 1) cS +
          (cS : ℝ) * (β ^ 2 * (1 / 2 * constK4 S β D h * scaledVarB1 N S β D h +
            (constE S β D h - constK3 S β D h) * scaledCovC1 N S β D h)) *
            nuST N S β D h cT (cS - 1))
    else 0) := by
  classical
  dsimp only
  let M := 0 + 2 * factors.length
  let emb : Fin (0 + 2 * factors.length) ↪ Fin (4 * M) := Fin.castLEEmb (by omega)
  let j₁ := emb (freshR1 0 factors.length v₀)
  let term : Fin (2 * M) × Fin (2 * M) → ℕ → ℝ := fun ab N ↦
    if hN : 1 ≤ N then
      replicaSign M ab.1 ab.2 *
        (coeffS S β D h j₁ (derivCaFun M ab.1) (derivCaFun M ab.2) *
          (nu0 (N := N) (S := S) hN β D h (fun σ ↦
              (overlapMinus hN (derivCaFun M ab.1) (derivCaFun M ab.2) σ -
                targetOverlap S β D h (derivCaFun M ab.1) (derivCaFun M ab.2)) *
                ovMinusProd hN β D h factors t (σ ∘ emb)) -
            stInterCorrection S β D h N factors emb (derivCaFun M ab.1) (derivCaFun M ab.2) t) -
         coeffS S β D h j₁ (derivNaFun M ab.1) (derivNaFun M ab.2) *
          (nu0 (N := N) (S := S) hN β D h (fun σ ↦
              (overlapMinus hN (derivNaFun M ab.1) (derivNaFun M ab.2) σ -
                targetOverlap S β D h (derivNaFun M ab.1) (derivNaFun M ab.2)) *
                ovMinusProd hN β D h factors t (σ ∘ emb)) -
            stInterCorrection S β D h N factors emb (derivNaFun M ab.1) (derivNaFun M ab.2) t))
    else 0
  have hterm : ∀ ab ∈ (Finset.univ : Finset (Fin (2 * M) × Fin (2 * M))),
      isOrderNO ((t.card : ℝ) + 2) (term ab) := fun ab _ ↦ by
    have hca := isOrderNO_const_mul
      (coeffS S β D h j₁ (derivCaFun M ab.1) (derivCaFun M ab.2))
      (nu0_overlapMinus_sub_target_mul_ovMinusProd_st D h hβ0 hβ factors t emb
        (derivCaFun M ab.1) (derivCaFun M ab.2))
    have hna := isOrderNO_const_mul
      (coeffS S β D h j₁ (derivNaFun M ab.1) (derivNaFun M ab.2))
      (nu0_overlapMinus_sub_target_mul_ovMinusProd_st D h hβ0 hβ factors t emb
        (derivNaFun M ab.1) (derivNaFun M ab.2))
    refine (isOrderNO_congr fun N hN ↦ ?_).mp
      (isOrderNO_const_mul (replicaSign M ab.1 ab.2) (isOrderNO_sub hca hna))
    simp [term, hN]
  have hsum := isOrderNO_const_mul (β ^ 2 / 2) (isOrderNO_sum Finset.univ hterm)
  refine (isOrderNO_congr fun N hN ↦ ?_).mp hsum
  simp only [hN, ↓reduceDIte, hfs0]
  rw [nu0Deriv_eq_sum_replicaSign]
  simp_rw [← derivCaFun_def, ← derivNaFun_def]
  have hrew : (∑ a : Fin (2 * M), ∑ b : Fin (2 * M), replicaSign M a b *
      ((nu0 (N := N) (S := S) hN β D h fun σ ↦
          lastSpinProd hN (derivCaFun M a) (derivCaFun M b) σ *
          (overlapMinus hN (derivCaFun M a) (derivCaFun M b) σ -
            targetOverlap S β D h (derivCaFun M a) (derivCaFun M b)) *
          (basisLastSpinFactor hN (fixedPointP S β D h) (fixedPointQ S β D h)
              (freshEmb 0 factors.length) .s (freshR1 0 factors.length v₀)
              (freshR2 0 factors.length v₀) (σ ∘ emb) *
            ∏ v ∈ t, basisOverlapFactorMinus hN (fixedPointP S β D h) (fixedPointQ S β D h)
              (freshEmb 0 factors.length) (factors.get v) (freshR1 0 factors.length v)
              (freshR2 0 factors.length v) (σ ∘ emb))) -
        nu0 (N := N) (S := S) hN β D h fun σ ↦
          lastSpinProd hN (derivNaFun M a) (derivNaFun M b) σ *
          (overlapMinus hN (derivNaFun M a) (derivNaFun M b) σ -
            targetOverlap S β D h (derivNaFun M a) (derivNaFun M b)) *
          (basisLastSpinFactor hN (fixedPointP S β D h) (fixedPointQ S β D h)
              (freshEmb 0 factors.length) .s (freshR1 0 factors.length v₀)
              (freshR2 0 factors.length v₀) (σ ∘ emb) *
            ∏ v ∈ t, basisOverlapFactorMinus hN (fixedPointP S β D h) (fixedPointQ S β D h)
              (freshEmb 0 factors.length) (factors.get v) (freshR1 0 factors.length v)
              (freshR2 0 factors.length v) (σ ∘ emb)))) =
      (∑ x : Fin (2 * M) × Fin (2 * M), term x N) +
        ∑ a : Fin (2 * M), ∑ b : Fin (2 * M), replicaSign M a b *
          (coeffS S β D h j₁ (derivCaFun M a) (derivCaFun M b) *
            stInterCorrection S β D h N factors emb (derivCaFun M a) (derivCaFun M b) t -
           coeffS S β D h j₁ (derivNaFun M a) (derivNaFun M b) *
            stInterCorrection S β D h N factors emb (derivNaFun M a) (derivNaFun M b) t) := by
    rw [Fintype.sum_prod_type (fun x ↦ term x N), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [term, hN, ↓reduceDIte]
    have hca := nu0_lastSpin_factor_mul_inter_s (S := S) hN β D h factors t v₀
      (derivCaFun M a) (derivCaFun M b)
    have hna := nu0_lastSpin_factor_mul_inter_s (S := S) hN β D h factors t v₀
      (derivNaFun M a) (derivNaFun M b)
    simp only [ovMinusProd_def] at hca hna
    rw [hca, hna]
    simp only [ovMinusProd_def]
    dsimp only [j₁, emb]
    ring
  change β ^ 2 / 2 * (∑ x, term x N) = β ^ 2 / 2 * _ - _
  rw [hrew, mul_add (β ^ 2 / 2), lem_S_deriv_sum S β D h N factors t hv₀ hfs0]; ring

/-- Section 4.3 (`\label{derivative T}`): cavity derivative identity for `T^a S^b` ($a \ge 1$)
peeling off one `T` factor up to `O_N(a + b + 1)`. -/
theorem lem_derivative_T {S : ℕ} {β : ℝ} (D h : ℝ) (hβ0 : 0 ≤ β)
    (hβ : β < betaTilde S) {a b : ℕ} (ha : 1 ≤ a) :
    let factors := stFactors a b
    let v₀ : Fin factors.length := ⟨0, by rw [stFactors_length]; omega⟩
    let t := (Finset.univ : Finset (Fin factors.length)).erase v₀
    isOrderNO ((a : ℝ) + b + 1) (fun N ↦ if hN : 1 ≤ N then
      let p := fixedPointP S β D h; let q := fixedPointQ S β D h
      let e := freshEmb 0 factors.length
      let r₁ := freshR1 0 factors.length; let r₂ := freshR2 0 factors.length
      (nu0Deriv (S := S) hN β D h fun σ ↦
          basisLastSpinFactor (S := S) hN p q e (factors.get v₀) (r₁ v₀) (r₂ v₀) σ *
            ∏ v ∈ t,
              basisOverlapFactorMinus (S := S) hN p q e (factors.get v) (r₁ v) (r₂ v) σ) -
        (β ^ 2 * (constF S β D h - 3 * constG S β D h) * nuST N S β D h a b +
          β ^ 2 * constE S β D h * nuST N S β D h (a - 1) (b + 1) +
          ((a : ℝ) - 1) * (β ^ 2 * (constI5 S β D h * scaledCovC1 N S β D h +
            2 * (2 * constG S β D h - constI3 S β D h) * scaledVarA1 N S β D h +
            constI3 S β D h * scaledVarA2 N S β D h)) * nuST N S β D h (a - 2) b +
          (b : ℝ) * (β ^ 2 * (1 / 2 * constI5 S β D h * scaledVarB1 N S β D h +
            (2 * constG S β D h - constI3 S β D h) * scaledCovC1 N S β D h)) *
            nuST N S β D h (a - 1) (b - 1))
    else 0) := by
  let factors := stFactors a b
  let v₀ : Fin factors.length := ⟨0, by rw [stFactors_length]; omega⟩
  let t := (Finset.univ : Finset (Fin factors.length)).erase v₀
  have hft0 : factors.get v₀ = .t := stFactors_get_lt ha
  have hcard : (t.card : ℝ) + 2 = (a : ℝ) + b + 1 := by
    have ht : t.card = factors.length - 1 := by
      simp [t, Finset.card_erase_of_mem (Finset.mem_univ v₀)]
    rw [ht, stFactors_length]
    exact_mod_cast (by omega : a + b - 1 + 2 = a + b + 1)
  have hc := countT_erase_of_t (Finset.mem_univ v₀) hft0
  rw [countT_stFactors, countS_stFactors] at hc
  have hres := lem_derivative_T_of_factors D h hβ0 hβ factors t (Finset.notMem_erase v₀ _) hft0
  rw [hcard] at hres
  refine (isOrderNO_congr fun N hN ↦ ?_).mp hres
  simp only [hN, ↓reduceDIte]
  rw [show countT factors t = a - 1 from hc.1, show countS factors t = b from hc.2,
    show a - 1 + 1 = a from by omega, show a - 1 - 1 = a - 2 from by omega,
    show ((a - 1 : ℕ) : ℝ) = (a : ℝ) - 1 from by rw [Nat.cast_sub ha, Nat.cast_one]]

/-- Section 4.3 (`\label{derivative S}`): cavity derivative identity for `T^a S^b` ($b \ge 1$)
peeling off one `S` factor up to `O_N(a + b + 1)`. -/
theorem lem_derivative_S {S : ℕ} {β : ℝ} (D h : ℝ) (hβ0 : 0 ≤ β)
    (hβ : β < betaTilde S) {a b : ℕ} (hb : 1 ≤ b) :
    let factors := stFactors a b
    let v₀ : Fin factors.length := ⟨a, by rw [stFactors_length]; omega⟩
    let t := (Finset.univ : Finset (Fin factors.length)).erase v₀
    isOrderNO ((a : ℝ) + b + 1) (fun N ↦ if hN : 1 ≤ N then
      let p := fixedPointP S β D h; let q := fixedPointQ S β D h
      let e := freshEmb 0 factors.length
      let r₁ := freshR1 0 factors.length; let r₂ := freshR2 0 factors.length
      (nu0Deriv (S := S) hN β D h fun σ ↦
          basisLastSpinFactor (S := S) hN p q e (factors.get v₀) (r₁ v₀) (r₂ v₀) σ *
            ∏ v ∈ t,
              basisOverlapFactorMinus (S := S) hN p q e (factors.get v) (r₁ v) (r₂ v) σ) -
        (β ^ 2 / 2 * constD S β D h * nuST N S β D h a b -
          β ^ 2 * constE S β D h * nuST N S β D h (a + 1) (b - 1) +
          (a : ℝ) * (β ^ 2 * (constK4 S β D h * scaledCovC1 N S β D h +
            2 * (constE S β D h - constK3 S β D h) * scaledVarA1 N S β D h +
            constK3 S β D h * scaledVarA2 N S β D h)) * nuST N S β D h (a - 1) (b - 1) +
          ((b : ℝ) - 1) * (β ^ 2 * (1 / 2 * constK4 S β D h * scaledVarB1 N S β D h +
            (constE S β D h - constK3 S β D h) * scaledCovC1 N S β D h)) *
            nuST N S β D h a (b - 2))
    else 0) := by
  let factors := stFactors a b
  let v₀ : Fin factors.length := ⟨a, by rw [stFactors_length]; omega⟩
  let t := (Finset.univ : Finset (Fin factors.length)).erase v₀
  have hfs0 : factors.get v₀ = .s := stFactors_get_ge le_rfl
  have hcard : (t.card : ℝ) + 2 = (a : ℝ) + b + 1 := by
    have ht : t.card = factors.length - 1 := by
      simp [t, Finset.card_erase_of_mem (Finset.mem_univ v₀)]
    rw [ht, stFactors_length]
    exact_mod_cast (by omega : a + b - 1 + 2 = a + b + 1)
  have hc := countS_erase_of_s (Finset.mem_univ v₀) hfs0
  rw [countT_stFactors, countS_stFactors] at hc
  have hres := lem_derivative_S_of_factors D h hβ0 hβ factors t (Finset.notMem_erase v₀ _) hfs0
  rw [hcard] at hres
  refine (isOrderNO_congr fun N hN ↦ ?_).mp hres
  simp only [hN, ↓reduceDIte]
  rw [show countT factors t = a from hc.1, show countS factors t = b - 1 from hc.2,
    show b - 1 + 1 = b from by omega, show b - 1 - 1 = b - 2 from by omega,
    show ((b - 1 : ℕ) : ℝ) = (b : ℝ) - 1 from by rw [Nat.cast_sub hb, Nat.cast_one]]

end Papers.arxiv_2312_15774
