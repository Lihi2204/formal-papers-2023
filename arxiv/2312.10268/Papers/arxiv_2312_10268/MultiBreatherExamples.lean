/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinbing Chen, Dmitry E. Pelinovsky, "Bright
   and dark breathers of the Benjamin-Ono equation on the traveling periodic background",
   arXiv:2312.10268 (v1), https://arxiv.org/abs/2312.10268v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_10268.MultiBreatherTheorem
public import Papers.arxiv_2312_10268.MatsunoDegeneration
public import Papers.arxiv_2312_10268.LaxSpectrum
public import Papers.arxiv_2312_10268.SingleBreatherPDE
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Multi-Breather Determinant Examples, Figure 2 Witnesses, and Multi-Periodic Lax Spectrum

This module formalizes the $N = 1$ and $N = 2$ explicit determinant expansions of Theorem 1, the
direct $N = 2$ conjugation check of Eq. (29), the three concrete Figure 2 two-breather solution
witnesses (`BBB`, `BDB`, `DDB`), and the Section 4 multi-periodic Lax spectral bands, degeneration
to breather eigenvalues, and Figure 3 spectral witnesses from Jinbing Chen and Dmitry E.
Pelinovsky, *Bright and dark breathers of the Benjamin–Ono equation on the traveling periodic
background* (`arXiv:2312.10268v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2312_10268.multiBreatherFC_one_eq_formula`,
  `Papers.arxiv_2312_10268.multiBreatherFC_one_eq_singleBreather`,
  `Papers.arxiv_2312_10268.multiBreatherF'C_one_eq_formula`,
  `Papers.arxiv_2312_10268.multiBreatherF'C_one_eq_singleBreather`,
  `Papers.arxiv_2312_10268.multiBreather_one_eq_singleBreather`: $N = 1$ determinant expansion
  recovering `singleBreatherFC`, `singleBreatherF'C`, and `singleBreather`.
- `Papers.arxiv_2312_10268.multiBreatherFC_two_eq`,
  `Papers.arxiv_2312_10268.multiBreatherF'C_two_eq`,
  `Papers.arxiv_2312_10268.multiBreatherF'_two_eq_conj`,
  `Papers.arxiv_2312_10268.multiBreatherF'_two_eq_conj_match`: $N = 2$ determinant expansion
  and direct real-axis verification of Eq. (29).
- `Papers.arxiv_2312_10268.two_lt_c0_one_half`, `Papers.arxiv_2312_10268.fig2_BBB`,
  `Papers.arxiv_2312_10268.fig2_BDB`, `Papers.arxiv_2312_10268.fig2_DDB`: bound
  $2 < c_0(1, 1/2)$ and the three Figure 2 two-breather witnesses via `theorem1_multiBreather`.
- `Papers.arxiv_2312_10268.multiPeriodicBandLeft`,
  `Papers.arxiv_2312_10268.multiPeriodicBandRight`,
  `Papers.arxiv_2312_10268.multiPeriodicBand`,
  `Papers.arxiv_2312_10268.multiPeriodicLaxSpectrum`,
  `Papers.arxiv_2312_10268.multiBreatherLaxSpectrum`,
  `Papers.arxiv_2312_10268.multiPeriodicLaxBands_disjoint`,
  `Papers.arxiv_2312_10268.multiBreather_spectral_degeneration`,
  `Papers.arxiv_2312_10268.fig3_threePeriodic_bands`,
  `Papers.arxiv_2312_10268.fig3_twoBreather_spectrum`: Section 4 multi-periodic Lax bands,
  degeneration to discrete breather eigenvalues, and Figure 3 witnesses.

## Source correspondence

- `BObreathersRev.tex`, lines 189–198 (Figure 2),
  lines 466–505 (Section 4 multi-periodic Lax spectrum, degeneration, and Figure 3), and
  lines 518–539 ($N = 1$ and $N = 2$ determinant examples).
-/

public section

namespace Papers.arxiv_2312_10268

open Filter Set Topology Complex Real Matrix
open scoped ComplexConjugate

private lemma forall_fin_two {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) : ∀ j : Fin 2, P j :=
  Fin.forall_fin_two.mpr ⟨h0, h1⟩

private lemma forall_fin_three {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) :
    ∀ j : Fin 3, P j := by
  intro j
  rcases j with ⟨_ | _ | _ | j, hj⟩
  · exact h0
  · exact h1
  · exact h2
  · omega

private lemma injective_pair {α : Type*} {f : Fin 2 → α} (h : f 0 ≠ f 1) :
    Function.Injective f := by
  intro i j hij
  rcases i with ⟨_ | _ | i, hi⟩ <;> rcases j with ⟨_ | _ | j, hj⟩
  · rfl
  · exact absurd hij h
  · omega
  · exact absurd hij.symm h
  · rfl
  · omega
  · omega
  · omega
  · omega

/-! ### 1. Exact `N = 1` Determinant Expansion and Single-Breather Equivalence -/

private lemma gap_sq_ne_zero_single {k φ c : ℝ} (hk : 0 < k) (hreg : k < |c - c0 k φ|) :
    (c - c0 k φ) ^ 2 - k ^ 2 ≠ 0 := by
  have hsq : k ^ 2 < |c - c0 k φ| ^ 2 := sq_lt_sq' (by linarith) hreg
  rw [sq_abs] at hsq
  linarith

private lemma k_add_c0_sub_ne_zero_single {k φ c : ℝ} (hk : 0 < k) (hreg : k < |c - c0 k φ|) :
    k + c0 k φ - c ≠ 0 := by
  intro h
  have heq : c - c0 k φ = k := by linarith
  rw [heq, abs_of_pos hk] at hreg
  exact lt_irrefl k hreg

private lemma k_add_c_sub_c0_ne_zero_single {k φ c : ℝ} (hk : 0 < k) (hreg : k < |c - c0 k φ|) :
    k + c - c0 k φ ≠ 0 := by
  intro h
  have heq : c - c0 k φ = -k := by linarith
  rw [heq, abs_neg, abs_of_pos hk] at hreg
  exact lt_irrefl k hreg

private lemma single_det_alg {k φ c : ℝ} (hk : 0 < k) (hreg : k < |c - c0 k φ|) (E U : ℂ) :
    (1 + E) * (-U - ((2 * k * c / ((c0 k φ - c) ^ 2 - k ^ 2) : ℝ) : ℂ)) -
        ((2 * k / (k + c0 k φ - c) : ℝ) : ℂ) * ((2 * c / (k + c - c0 k φ) : ℝ) : ℂ) =
      -(1 + E) * (U + (breatherBeta (c0 k φ) c k : ℂ)) +
        2 * (breatherBeta (c0 k φ) c k : ℂ) := by
  rw [breatherBeta_def]
  have ha : ((k + c0 k φ - c : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (k_add_c0_sub_ne_zero_single hk hreg)
  have hb : ((k + c - c0 k φ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (k_add_c_sub_c0_ne_zero_single hk hreg)
  have hgap : (((c - c0 k φ) ^ 2 - k ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (gap_sq_ne_zero_single hk hreg)
  have hgap' : (((c0 k φ - c) ^ 2 - k ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr fun h ↦ gap_sq_ne_zero_single hk hreg (by linear_combination h)
  push_cast at ha hb hgap hgap' ⊢
  field_simp [ha, hb, hgap, hgap']
  ring

/-- Exact `N = 1` determinant expansion for `multiBreatherFC` (`BObreathersRev.tex`, line 520). -/
theorem multiBreatherFC_one_eq_formula {k φ : ℝ} (ξ₀ c η₀ : ℝ)
    (hk : 0 < k) (hreg : k < |c - c0 k φ|) (z : ℂ) (t : ℝ) :
    multiBreatherFC k φ ξ₀ ![c] ![η₀] z t =
      -(1 + Complex.exp (I * (k : ℂ) * twCoordC (c0 k φ) ξ₀ z t + (φ : ℂ))) *
          (I * (c : ℂ) * twCoordC c η₀ z t + 1 + (breatherBeta (c0 k φ) c k : ℂ)) +
        2 * (breatherBeta (c0 k φ) c k : ℂ) := by
  rw [multiBreatherFC_def, Matrix.det_fin_two]
  let A := multiBreatherMatFC k φ ξ₀ ![c] ![η₀] z t
  have h00 : A 0 0 = 1 + Complex.exp (I * (k : ℂ) * twCoordC (c0 k φ) ξ₀ z t + (φ : ℂ)) := by
    dsimp only [A]
    rw [multiBreatherMatFC_def, Matrix.of_apply, Fin.cases_zero, Fin.cases_zero]
  have h01 : A 0 1 = ((2 * k / (k + c0 k φ - c) : ℝ) : ℂ) := by
    change multiBreatherMatFC k φ ξ₀ ![c] ![η₀] z t 0 (Fin.succ 0) = _
    rw [multiBreatherMatFC_def, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ]
    simp only [Matrix.cons_val_zero]
  have h10 : A 1 0 = ((2 * c / (k + c - c0 k φ) : ℝ) : ℂ) := by
    change multiBreatherMatFC k φ ξ₀ ![c] ![η₀] z t (Fin.succ 0) 0 = _
    rw [multiBreatherMatFC_def, Matrix.of_apply, Fin.cases_succ, Fin.cases_zero]
    simp only [Matrix.cons_val_zero]
  have h11 : A 1 1 = -(I * (c : ℂ) * twCoordC c η₀ z t + 1) -
      ((2 * k * c / ((c0 k φ - c) ^ 2 - k ^ 2) : ℝ) : ℂ) := by
    change multiBreatherMatFC k φ ξ₀ ![c] ![η₀] z t (Fin.succ 0) (Fin.succ 0) = _
    rw [multiBreatherMatFC_def, Matrix.of_apply, Fin.cases_succ, Fin.cases_succ]
    simp only [↓reduceIte, Matrix.cons_val_zero]
    ring
  change A 0 0 * A 1 1 - A 0 1 * A 1 0 = _
  rw [h00, h01, h10, h11]
  exact single_det_alg hk hreg _ _

/-- The `N = 1` multi-breather determinant `multiBreatherFC` coincides identically with
`singleBreatherFC`. -/
theorem multiBreatherFC_one_eq_singleBreather {k φ : ℝ} (ξ₀ c η₀ : ℝ)
    (hk : 0 < k) (hreg : k < |c - c0 k φ|) (z : ℂ) (t : ℝ) :
    multiBreatherFC k φ ξ₀ ![c] ![η₀] z t = singleBreatherFC k φ ξ₀ c η₀ z t := by
  rw [multiBreatherFC_one_eq_formula ξ₀ c η₀ hk hreg z t, singleBreatherFC_def]
  ring

/-- Exact `N = 1` determinant expansion for `multiBreatherF'C`
(`BObreathersRev.tex`, line 521). -/
theorem multiBreatherF'C_one_eq_formula {k φ : ℝ} (ξ₀ c η₀ : ℝ)
    (hk : 0 < k) (hreg : k < |c - c0 k φ|) (z : ℂ) (t : ℝ) :
    multiBreatherF'C k φ ξ₀ ![c] ![η₀] z t =
      -(1 + Complex.exp (I * (k : ℂ) * twCoordC (c0 k φ) ξ₀ z t - (φ : ℂ))) *
          (I * (c : ℂ) * twCoordC c η₀ z t - 1 + (breatherBeta (c0 k φ) c k : ℂ)) +
        2 * (breatherBeta (c0 k φ) c k : ℂ) := by
  rw [multiBreatherF'C_def, Matrix.det_fin_two]
  let A := multiBreatherMatF'C k φ ξ₀ ![c] ![η₀] z t
  have h00 : A 0 0 = 1 + Complex.exp (I * (k : ℂ) * twCoordC (c0 k φ) ξ₀ z t - (φ : ℂ)) := by
    dsimp only [A]
    rw [multiBreatherMatF'C_def, Matrix.of_apply, Fin.cases_zero, Fin.cases_zero]
  have h01 : A 0 1 = ((2 * k / (k + c0 k φ - c) : ℝ) : ℂ) := by
    change multiBreatherMatF'C k φ ξ₀ ![c] ![η₀] z t 0 (Fin.succ 0) = _
    rw [multiBreatherMatF'C_def, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ]
    simp only [Matrix.cons_val_zero]
  have h10 : A 1 0 = ((2 * c / (k + c - c0 k φ) : ℝ) : ℂ) := by
    change multiBreatherMatF'C k φ ξ₀ ![c] ![η₀] z t (Fin.succ 0) 0 = _
    rw [multiBreatherMatF'C_def, Matrix.of_apply, Fin.cases_succ, Fin.cases_zero]
    simp only [Matrix.cons_val_zero]
  have h11 : A 1 1 = -(I * (c : ℂ) * twCoordC c η₀ z t - 1) -
      ((2 * k * c / ((c0 k φ - c) ^ 2 - k ^ 2) : ℝ) : ℂ) := by
    change multiBreatherMatF'C k φ ξ₀ ![c] ![η₀] z t (Fin.succ 0) (Fin.succ 0) = _
    rw [multiBreatherMatF'C_def, Matrix.of_apply, Fin.cases_succ, Fin.cases_succ]
    simp only [↓reduceIte, Matrix.cons_val_zero]
    ring
  change A 0 0 * A 1 1 - A 0 1 * A 1 0 = _
  rw [h00, h01, h10, h11]
  exact single_det_alg hk hreg _ _

/-- The `N = 1` multi-breather determinant `multiBreatherF'C` coincides identically with
`singleBreatherF'C`. -/
theorem multiBreatherF'C_one_eq_singleBreather {k φ : ℝ} (ξ₀ c η₀ : ℝ)
    (hk : 0 < k) (hreg : k < |c - c0 k φ|) (z : ℂ) (t : ℝ) :
    multiBreatherF'C k φ ξ₀ ![c] ![η₀] z t = singleBreatherF'C k φ ξ₀ c η₀ z t := by
  rw [multiBreatherF'C_one_eq_formula ξ₀ c η₀ hk hreg z t, singleBreatherF'C_def]
  ring

/-- Exact `N = 1` equivalence of the Theorem 1 Hirota wave and the closed-form single breather
`singleBreather` (Eq. (4)). -/
theorem multiBreather_one_eq_singleBreather {k φ : ℝ} (ξ₀ c η₀ : ℝ)
    (hk : 0 < k) (hφ : 0 < φ) (hc : 0 < c) (hreg : k < |c - c0 k φ|) (x t : ℝ) :
    hirotaWave (multiBreatherF k φ ξ₀ ![c] ![η₀]) (multiBreatherF' k φ ξ₀ ![c] ![η₀]) x t =
      singleBreather k φ ξ₀ c η₀ x t := by
  have hF : multiBreatherF k φ ξ₀ ![c] ![η₀] = singleBreatherF k φ ξ₀ c η₀ := by
    ext y τ
    rw [multiBreatherF_def, multiBreatherMatF_def, ← multiBreatherFC_def,
      singleBreatherF_def, multiBreatherFC_one_eq_singleBreather ξ₀ c η₀ hk hreg (y : ℂ) τ]
  have hF' : multiBreatherF' k φ ξ₀ ![c] ![η₀] = singleBreatherF' k φ ξ₀ c η₀ := by
    ext y τ
    rw [multiBreatherF'_def, multiBreatherMatF'_def, ← multiBreatherF'C_def,
      singleBreatherF'_def, multiBreatherF'C_one_eq_singleBreather ξ₀ c η₀ hk hreg (y : ℂ) τ]
  rw [hF, hF', singleBreather_eq_hirotaWave_real hk hφ hc hreg x t]

/-! ### 2. Exact `N = 2` Determinant Expansion, Eq. (29) Check, and Figure 2 Witnesses -/

private lemma two_cyclic_sum_eq {k φ c₁ c₂ : ℝ}
    (hk : 0 < k) (hc₁ : k < |c₁ - c0 k φ|) (hc₂ : k < |c₂ - c0 k φ|) (hneq : c₁ ≠ c₂) :
    (2 * (c₁ : ℂ) / ((k : ℂ) + c₁ - c0 k φ)) *
          (2 * (k : ℂ) / ((k : ℂ) + c0 k φ - c₂)) *
          (2 * (c₂ : ℂ) / ((c₂ : ℂ) - c₁)) +
        (2 * (c₂ : ℂ) / ((k : ℂ) + c₂ - c0 k φ)) *
          (2 * (k : ℂ) / ((k : ℂ) + c0 k φ - c₁)) *
          (2 * (c₁ : ℂ) / ((c₁ : ℂ) - c₂)) =
      4 * (breatherBeta (c0 k φ) c₁ k : ℂ) * (breatherBeta (c0 k φ) c₂ k : ℂ) := by
  have ha₁ : ((k : ℂ) + c0 k φ - c₁) ≠ 0 := by
    exact_mod_cast k_add_c0_sub_ne_zero_single hk hc₁
  have hb₁ : ((k : ℂ) + c₁ - c0 k φ) ≠ 0 := by
    exact_mod_cast k_add_c_sub_c0_ne_zero_single hk hc₁
  have ha₂ : ((k : ℂ) + c0 k φ - c₂) ≠ 0 := by
    exact_mod_cast k_add_c0_sub_ne_zero_single hk hc₂
  have hb₂ : ((k : ℂ) + c₂ - c0 k φ) ≠ 0 := by
    exact_mod_cast k_add_c_sub_c0_ne_zero_single hk hc₂
  have hd₁ : (((c₁ : ℂ) - c0 k φ) ^ 2 - (k : ℂ) ^ 2) ≠ 0 := by
    exact_mod_cast gap_sq_ne_zero_single hk hc₁
  have hd₂ : (((c₂ : ℂ) - c0 k φ) ^ 2 - (k : ℂ) ^ 2) ≠ 0 := by
    exact_mod_cast gap_sq_ne_zero_single hk hc₂
  have h12 : ((c₁ : ℂ) - c₂) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hneq
  have h21 : ((c₂ : ℂ) - c₁) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hneq.symm
  rw [breatherBeta_def, breatherBeta_def]
  push_cast
  field_simp [ha₁, hb₁, ha₂, hb₂, hd₁, hd₂, h12, h21]
  ring

private lemma matFC_two_entries {k φ : ℝ} (ξ₀ c₁ c₂ x₁ x₂ : ℝ) (z : ℂ) (t : ℝ) :
    let A := multiBreatherMatFC k φ ξ₀ ![c₁, c₂] ![x₁, x₂] z t
    A 0 0 = 1 + Complex.exp (I * (k : ℂ) * twCoordC (c0 k φ) ξ₀ z t + (φ : ℂ)) ∧
    A 0 1 = 2 * (k : ℂ) / ((k : ℂ) + c0 k φ - c₁) ∧
    A 0 2 = 2 * (k : ℂ) / ((k : ℂ) + c0 k φ - c₂) ∧
    A 1 0 = 2 * (c₁ : ℂ) / ((k : ℂ) + c₁ - c0 k φ) ∧
    A 1 1 = -(1 + I * (c₁ : ℂ) * twCoordC c₁ x₁ z t) - (breatherBeta (c0 k φ) c₁ k : ℂ) ∧
    A 1 2 = 2 * (c₁ : ℂ) / ((c₁ : ℂ) - c₂) ∧
    A 2 0 = 2 * (c₂ : ℂ) / ((k : ℂ) + c₂ - c0 k φ) ∧
    A 2 1 = 2 * (c₂ : ℂ) / ((c₂ : ℂ) - c₁) ∧
    A 2 2 = -(1 + I * (c₂ : ℂ) * twCoordC c₂ x₂ z t) - (breatherBeta (c0 k φ) c₂ k : ℂ) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [multiBreatherMatFC_def, Matrix.of_apply, Fin.cases_zero, Fin.cases_zero]
  · change multiBreatherMatFC k φ ξ₀ ![c₁, c₂] ![x₁, x₂] z t 0 (Fin.succ 0) = _
    rw [multiBreatherMatFC_def, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ]
    simp only [Matrix.cons_val_zero]; push_cast; rfl
  · change multiBreatherMatFC k φ ξ₀ ![c₁, c₂] ![x₁, x₂] z t 0 (Fin.succ 1) = _
    rw [multiBreatherMatFC_def, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero]; push_cast; rfl
  · change multiBreatherMatFC k φ ξ₀ ![c₁, c₂] ![x₁, x₂] z t (Fin.succ 0) 0 = _
    rw [multiBreatherMatFC_def, Matrix.of_apply, Fin.cases_succ, Fin.cases_zero]
    simp only [Matrix.cons_val_zero]; push_cast; rfl
  · change multiBreatherMatFC k φ ξ₀ ![c₁, c₂] ![x₁, x₂] z t (Fin.succ 0) (Fin.succ 0) = _
    rw [multiBreatherMatFC_def, Matrix.of_apply, Fin.cases_succ, Fin.cases_succ]
    simp only [↓reduceIte, Matrix.cons_val_zero, breatherBeta_def]
    push_cast; ring_nf
  · change multiBreatherMatFC k φ ξ₀ ![c₁, c₂] ![x₁, x₂] z t (Fin.succ 0) (Fin.succ 1) = _
    rw [multiBreatherMatFC_def, Matrix.of_apply, Fin.cases_succ, Fin.cases_succ]
    simp only [zero_ne_one, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one]
    push_cast; rfl
  · change multiBreatherMatFC k φ ξ₀ ![c₁, c₂] ![x₁, x₂] z t (Fin.succ 1) 0 = _
    rw [multiBreatherMatFC_def, Matrix.of_apply, Fin.cases_succ, Fin.cases_zero]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero]; push_cast; rfl
  · change multiBreatherMatFC k φ ξ₀ ![c₁, c₂] ![x₁, x₂] z t (Fin.succ 1) (Fin.succ 0) = _
    rw [multiBreatherMatFC_def, Matrix.of_apply, Fin.cases_succ, Fin.cases_succ]
    simp only [one_ne_zero, ↓reduceIte, Matrix.cons_val_one, Matrix.cons_val_zero]
    push_cast; rfl
  · change multiBreatherMatFC k φ ξ₀ ![c₁, c₂] ![x₁, x₂] z t (Fin.succ 1) (Fin.succ 1) = _
    rw [multiBreatherMatFC_def, Matrix.of_apply, Fin.cases_succ, Fin.cases_succ]
    simp only [↓reduceIte, Matrix.cons_val_one, Matrix.cons_val_zero, breatherBeta_def]
    push_cast; ring_nf

private lemma matF'C_two_entries {k φ : ℝ} (ξ₀ c₁ c₂ x₁ x₂ : ℝ) (z : ℂ) (t : ℝ) :
    let A := multiBreatherMatF'C k φ ξ₀ ![c₁, c₂] ![x₁, x₂] z t
    A 0 0 = 1 + Complex.exp (I * (k : ℂ) * twCoordC (c0 k φ) ξ₀ z t - (φ : ℂ)) ∧
    A 0 1 = 2 * (k : ℂ) / ((k : ℂ) + c0 k φ - c₁) ∧
    A 0 2 = 2 * (k : ℂ) / ((k : ℂ) + c0 k φ - c₂) ∧
    A 1 0 = 2 * (c₁ : ℂ) / ((k : ℂ) + c₁ - c0 k φ) ∧
    A 1 1 = (1 - I * (c₁ : ℂ) * twCoordC c₁ x₁ z t) - (breatherBeta (c0 k φ) c₁ k : ℂ) ∧
    A 1 2 = 2 * (c₁ : ℂ) / ((c₁ : ℂ) - c₂) ∧
    A 2 0 = 2 * (c₂ : ℂ) / ((k : ℂ) + c₂ - c0 k φ) ∧
    A 2 1 = 2 * (c₂ : ℂ) / ((c₂ : ℂ) - c₁) ∧
    A 2 2 = (1 - I * (c₂ : ℂ) * twCoordC c₂ x₂ z t) - (breatherBeta (c0 k φ) c₂ k : ℂ) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [multiBreatherMatF'C_def, Matrix.of_apply, Fin.cases_zero, Fin.cases_zero]
  · change multiBreatherMatF'C k φ ξ₀ ![c₁, c₂] ![x₁, x₂] z t 0 (Fin.succ 0) = _
    rw [multiBreatherMatF'C_def, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ]
    simp only [Matrix.cons_val_zero]; push_cast; rfl
  · change multiBreatherMatF'C k φ ξ₀ ![c₁, c₂] ![x₁, x₂] z t 0 (Fin.succ 1) = _
    rw [multiBreatherMatF'C_def, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero]; push_cast; rfl
  · change multiBreatherMatF'C k φ ξ₀ ![c₁, c₂] ![x₁, x₂] z t (Fin.succ 0) 0 = _
    rw [multiBreatherMatF'C_def, Matrix.of_apply, Fin.cases_succ, Fin.cases_zero]
    simp only [Matrix.cons_val_zero]; push_cast; rfl
  · change multiBreatherMatF'C k φ ξ₀ ![c₁, c₂] ![x₁, x₂] z t (Fin.succ 0) (Fin.succ 0) = _
    rw [multiBreatherMatF'C_def, Matrix.of_apply, Fin.cases_succ, Fin.cases_succ]
    simp only [↓reduceIte, Matrix.cons_val_zero, breatherBeta_def]
    push_cast; ring_nf
  · change multiBreatherMatF'C k φ ξ₀ ![c₁, c₂] ![x₁, x₂] z t (Fin.succ 0) (Fin.succ 1) = _
    rw [multiBreatherMatF'C_def, Matrix.of_apply, Fin.cases_succ, Fin.cases_succ]
    simp only [zero_ne_one, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one]
    push_cast; rfl
  · change multiBreatherMatF'C k φ ξ₀ ![c₁, c₂] ![x₁, x₂] z t (Fin.succ 1) 0 = _
    rw [multiBreatherMatF'C_def, Matrix.of_apply, Fin.cases_succ, Fin.cases_zero]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero]; push_cast; rfl
  · change multiBreatherMatF'C k φ ξ₀ ![c₁, c₂] ![x₁, x₂] z t (Fin.succ 1) (Fin.succ 0) = _
    rw [multiBreatherMatF'C_def, Matrix.of_apply, Fin.cases_succ, Fin.cases_succ]
    simp only [one_ne_zero, ↓reduceIte, Matrix.cons_val_one, Matrix.cons_val_zero]
    push_cast; rfl
  · change multiBreatherMatF'C k φ ξ₀ ![c₁, c₂] ![x₁, x₂] z t (Fin.succ 1) (Fin.succ 1) = _
    rw [multiBreatherMatF'C_def, Matrix.of_apply, Fin.cases_succ, Fin.cases_succ]
    simp only [↓reduceIte, Matrix.cons_val_one, Matrix.cons_val_zero, breatherBeta_def]
    push_cast; ring_nf

private lemma det_fin_three_two_alg {a₁ a₂ b₁ b₂ d₁₂ d₂₁ E U₁ U₂ β₁ β₂ C₁₂ : ℂ}
    (h₁ : a₁ * b₁ = -2 * β₁) (h₂ : a₂ * b₂ = -2 * β₂)
    (hcyc : a₁ * b₂ * d₂₁ + a₂ * b₁ * d₁₂ = 4 * β₁ * β₂)
    (hd : d₁₂ * d₂₁ = -C₁₂) :
    (1 + E) * (-U₁ - β₁) * (-U₂ - β₂) - (1 + E) * d₁₂ * d₂₁ -
        b₁ * a₁ * (-U₂ - β₂) + b₁ * d₁₂ * a₂ + b₂ * a₁ * d₂₁ - b₂ * (-U₁ - β₁) * a₂ =
      (1 + E) * (U₁ * U₂ + C₁₂ + β₁ * β₂) + (E - 1) * (β₁ * U₂ + β₂ * U₁) := by
  have h1' : b₁ * a₁ = -2 * β₁ := by linear_combination h₁
  have h2' : b₂ * a₂ = -2 * β₂ := by linear_combination h₂
  have hcyc' : b₁ * d₁₂ * a₂ + b₂ * a₁ * d₂₁ = 4 * β₁ * β₂ := by
    linear_combination hcyc
  linear_combination -(1 + E) * hd + (U₂ + β₂) * h1' + (U₁ + β₁) * h2' + hcyc'

private lemma offdiag_pair_prod_eq_neg_two_beta {k φ c : ℝ}
    (hk : 0 < k) (hc : k < |c - c0 k φ|) :
    (2 * (c : ℂ) / ((k : ℂ) + c - c0 k φ)) * (2 * (k : ℂ) / ((k : ℂ) + c0 k φ - c)) =
      -2 * (breatherBeta (c0 k φ) c k : ℂ) := by
  have ha : ((k : ℂ) + c0 k φ - c) ≠ 0 := by
    exact_mod_cast k_add_c0_sub_ne_zero_single hk hc
  have hb : ((k : ℂ) + c - c0 k φ) ≠ 0 := by
    exact_mod_cast k_add_c_sub_c0_ne_zero_single hk hc
  have hd : (((c : ℂ) - c0 k φ) ^ 2 - (k : ℂ) ^ 2) ≠ 0 := by
    exact_mod_cast gap_sq_ne_zero_single hk hc
  rw [breatherBeta_def]
  push_cast
  field_simp [ha, hb, hd]
  ring

private lemma cross_pair_prod_eq {c₁ c₂ : ℝ} (hneq : c₁ ≠ c₂) :
    (2 * (c₁ : ℂ) / ((c₁ : ℂ) - c₂)) * (2 * (c₂ : ℂ) / ((c₂ : ℂ) - c₁)) =
      -(4 * (c₁ : ℂ) * (c₂ : ℂ) / ((c₁ : ℂ) - c₂) ^ 2) := by
  have h12 : ((c₁ : ℂ) - c₂) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hneq
  have h21 : ((c₂ : ℂ) - c₁) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hneq.symm
  field_simp [h12, h21]
  ring

/-- Exact `N = 2` determinant expansion for `multiBreatherFC` (`BObreathersRev.tex`,
lines 530–531). -/
theorem multiBreatherFC_two_eq {k φ : ℝ} (ξ₀ c₁ c₂ x₁ x₂ : ℝ)
    (hk : 0 < k) (hc₁ : k < |c₁ - c0 k φ|) (hc₂ : k < |c₂ - c0 k φ|) (hneq : c₁ ≠ c₂)
    (z : ℂ) (t : ℝ) :
    let β₁ : ℂ := (breatherBeta (c0 k φ) c₁ k : ℂ)
    let β₂ : ℂ := (breatherBeta (c0 k φ) c₂ k : ℂ)
    let Z₁ : ℂ := 1 + I * (c₁ : ℂ) * twCoordC c₁ x₁ z t
    let Z₂ : ℂ := 1 + I * (c₂ : ℂ) * twCoordC c₂ x₂ z t
    let E : ℂ := Complex.exp (I * (k : ℂ) * twCoordC (c0 k φ) ξ₀ z t + (φ : ℂ))
    multiBreatherFC k φ ξ₀ ![c₁, c₂] ![x₁, x₂] z t =
      (1 + E) * (Z₁ * Z₂ + 4 * (c₁ : ℂ) * (c₂ : ℂ) / ((c₁ : ℂ) - c₂) ^ 2 + β₁ * β₂) +
        (E - 1) * (β₁ * Z₂ + β₂ * Z₁) := by
  dsimp only
  rw [multiBreatherFC_def, Matrix.det_fin_three]
  obtain ⟨h00, h01, h02, h10, h11, h12, h20, h21, h22⟩ :=
    matFC_two_entries (k := k) (φ := φ) ξ₀ c₁ c₂ x₁ x₂ z t
  rw [h00, h01, h02, h10, h11, h12, h20, h21, h22]
  exact det_fin_three_two_alg
    (offdiag_pair_prod_eq_neg_two_beta hk hc₁)
    (offdiag_pair_prod_eq_neg_two_beta hk hc₂)
    (two_cyclic_sum_eq hk hc₁ hc₂ hneq)
    (cross_pair_prod_eq hneq)

/-- Exact `N = 2` determinant expansion for `multiBreatherF'C` (`BObreathersRev.tex`,
lines 532–534). -/
theorem multiBreatherF'C_two_eq {k φ : ℝ} (ξ₀ c₁ c₂ x₁ x₂ : ℝ)
    (hk : 0 < k) (hc₁ : k < |c₁ - c0 k φ|) (hc₂ : k < |c₂ - c0 k φ|) (hneq : c₁ ≠ c₂)
    (z : ℂ) (t : ℝ) :
    let β₁ : ℂ := (breatherBeta (c0 k φ) c₁ k : ℂ)
    let β₂ : ℂ := (breatherBeta (c0 k φ) c₂ k : ℂ)
    let W₁ : ℂ := 1 - I * (c₁ : ℂ) * twCoordC c₁ x₁ z t
    let W₂ : ℂ := 1 - I * (c₂ : ℂ) * twCoordC c₂ x₂ z t
    let E' : ℂ := Complex.exp (I * (k : ℂ) * twCoordC (c0 k φ) ξ₀ z t - (φ : ℂ))
    multiBreatherF'C k φ ξ₀ ![c₁, c₂] ![x₁, x₂] z t =
      (1 + E') * (W₁ * W₂ + 4 * (c₁ : ℂ) * (c₂ : ℂ) / ((c₁ : ℂ) - c₂) ^ 2 + β₁ * β₂) +
        (1 - E') * (β₁ * W₂ + β₂ * W₁) := by
  dsimp only
  rw [multiBreatherF'C_def, Matrix.det_fin_three]
  obtain ⟨h00, h01, h02, h10, h11, h12, h20, h21, h22⟩ :=
    matF'C_two_entries (k := k) (φ := φ) ξ₀ c₁ c₂ x₁ x₂ z t
  rw [h00, h01, h02, h10, h11, h12, h20, h21, h22]
  have h11' : (1 - I * (c₁ : ℂ) * twCoordC c₁ x₁ z t) - (breatherBeta (c0 k φ) c₁ k : ℂ) =
      -(-(1 - I * (c₁ : ℂ) * twCoordC c₁ x₁ z t)) - (breatherBeta (c0 k φ) c₁ k : ℂ) := by ring
  have h22' : (1 - I * (c₂ : ℂ) * twCoordC c₂ x₂ z t) - (breatherBeta (c0 k φ) c₂ k : ℂ) =
      -(-(1 - I * (c₂ : ℂ) * twCoordC c₂ x₂ z t)) - (breatherBeta (c0 k φ) c₂ k : ℂ) := by ring
  rw [h11', h22']
  have halg := det_fin_three_two_alg
    (E := Complex.exp (I * (k : ℂ) * twCoordC (c0 k φ) ξ₀ z t - (φ : ℂ)))
    (U₁ := -(1 - I * (c₁ : ℂ) * twCoordC c₁ x₁ z t))
    (U₂ := -(1 - I * (c₂ : ℂ) * twCoordC c₂ x₂ z t))
    (offdiag_pair_prod_eq_neg_two_beta hk hc₁)
    (offdiag_pair_prod_eq_neg_two_beta hk hc₂)
    (two_cyclic_sum_eq hk hc₁ hc₂ hneq)
    (cross_pair_prod_eq hneq)
  convert halg using 1
  ring

/-- Direct real-axis verification of Eq. (29) on the explicit `N = 2` formulas
(`BObreathersRev.tex`, lines 509 and 539), matching `multiBreatherF'_eq_conj`. -/
theorem multiBreatherF'_two_eq_conj {k φ : ℝ} (ξ₀ c₁ c₂ x₁ x₂ : ℝ)
    (hk : 0 < k) (hc₁ : k < |c₁ - c0 k φ|) (hc₂ : k < |c₂ - c0 k φ|) (hneq : c₁ ≠ c₂)
    (x t : ℝ) :
    multiBreatherF' k φ ξ₀ ![c₁, c₂] ![x₁, x₂] x t =
      Complex.exp (I * (k : ℂ) * (twCoord (c0 k φ) ξ₀ x t : ℂ) - (φ : ℂ)) *
        conj (multiBreatherF k φ ξ₀ ![c₁, c₂] ![x₁, x₂] x t) := by
  rw [multiBreatherF'_def, multiBreatherMatF'_def, ← multiBreatherF'C_def,
    multiBreatherF_def, multiBreatherMatF_def, ← multiBreatherFC_def,
    multiBreatherF'C_two_eq ξ₀ c₁ c₂ x₁ x₂ hk hc₁ hc₂ hneq (x : ℂ) t,
    multiBreatherFC_two_eq ξ₀ c₁ c₂ x₁ x₂ hk hc₁ hc₂ hneq (x : ℂ) t]
  simp only [twCoordC_ofReal]
  let E := Complex.exp (I * (k : ℂ) * (twCoord (c0 k φ) ξ₀ x t : ℂ) + (φ : ℂ))
  let E' := Complex.exp (I * (k : ℂ) * (twCoord (c0 k φ) ξ₀ x t : ℂ) - (φ : ℂ))
  let W₁ : ℂ := 1 - I * (c₁ : ℂ) * (twCoord c₁ x₁ x t : ℂ)
  let W₂ : ℂ := 1 - I * (c₂ : ℂ) * (twCoord c₂ x₂ x t : ℂ)
  let β₁ : ℂ := (breatherBeta (c0 k φ) c₁ k : ℂ)
  let β₂ : ℂ := (breatherBeta (c0 k φ) c₂ k : ℂ)
  let C₁₂ : ℂ := 4 * (c₁ : ℂ) * (c₂ : ℂ) / ((c₁ : ℂ) - c₂) ^ 2
  have hconjZ₁ : conj (1 + I * (c₁ : ℂ) * (twCoord c₁ x₁ x t : ℂ)) = W₁ := by
    simp only [map_add, map_one, map_mul, Complex.conj_I, Complex.conj_ofReal, W₁]
    ring
  have hconjZ₂ : conj (1 + I * (c₂ : ℂ) * (twCoord c₂ x₂ x t : ℂ)) = W₂ := by
    simp only [map_add, map_one, map_mul, Complex.conj_I, Complex.conj_ofReal, W₂]
    ring
  have hconjC₁₂ : conj (4 * (c₁ : ℂ) * (c₂ : ℂ) / ((c₁ : ℂ) - c₂) ^ 2) = C₁₂ := by
    simp only [map_div₀, map_mul, map_pow, map_sub, Complex.conj_ofReal, map_ofNat, C₁₂]
  have hEE' : E' * conj E = 1 := by
    dsimp only [E, E']
    rw [← Complex.exp_conj, ← Complex.exp_add]
    have h0 : I * (k : ℂ) * (twCoord (c0 k φ) ξ₀ x t : ℂ) - (φ : ℂ) +
        conj (I * (k : ℂ) * (twCoord (c0 k φ) ξ₀ x t : ℂ) + (φ : ℂ)) = 0 := by
      simp only [map_add, map_mul, Complex.conj_I, Complex.conj_ofReal]
      ring
    rw [h0, Complex.exp_zero]
  simp only [map_add, map_sub, map_mul, map_one, Complex.conj_ofReal, hconjZ₁, hconjZ₂, hconjC₁₂]
  change (1 + E') * (W₁ * W₂ + C₁₂ + β₁ * β₂) + (1 - E') * (β₁ * W₂ + β₂ * W₁) =
    E' * ((1 + conj E) * (W₁ * W₂ + C₁₂ + β₁ * β₂) + (conj E - 1) * (β₁ * W₂ + β₂ * W₁))
  linear_combination -(W₁ * W₂ + C₁₂ + β₁ * β₂ + (β₁ * W₂ + β₂ * W₁)) * hEE'

/-- Consistency of `multiBreatherF'_two_eq_conj` with `multiBreatherF'_eq_conj` at `N = 2`. -/
theorem multiBreatherF'_two_eq_conj_match {k φ : ℝ} (ξ₀ c₁ c₂ x₁ x₂ : ℝ)
    (hk : 0 < k) (hφ : 0 < φ) (hc₁_pos : 0 < c₁) (hc₂_pos : 0 < c₂)
    (hc₁ : k < |c₁ - c0 k φ|) (hc₂ : k < |c₂ - c0 k φ|) (hneq : c₁ ≠ c₂) (x t : ℝ) :
    multiBreatherF' k φ ξ₀ ![c₁, c₂] ![x₁, x₂] x t =
      (-1 : ℂ) ^ 2 *
        Complex.exp (I * (k : ℂ) * (twCoord (c0 k φ) ξ₀ x t : ℂ) - (φ : ℂ)) *
        conj (multiBreatherF k φ ξ₀ ![c₁, c₂] ![x₁, x₂] x t) := by
  have hc_pos : ∀ j : Fin 2, 0 < (![c₁, c₂] : Fin 2 → ℝ) j :=
    forall_fin_two hc₁_pos hc₂_pos
  have hc_gap : ∀ j : Fin 2, k < |(![c₁, c₂] : Fin 2 → ℝ) j - c0 k φ| :=
    forall_fin_two hc₁ hc₂
  have hc_inj : Function.Injective ![c₁, c₂] := injective_pair hneq
  rw [multiBreatherF'_two_eq_conj ξ₀ c₁ c₂ x₁ x₂ hk hc₁ hc₂ hneq x t]
  have hgen := multiBreatherF'_eq_conj (N := 2) ξ₀ ![x₁, x₂] hk hφ hc_pos hc_gap hc_inj x t
  rw [multiBreatherF'_two_eq_conj ξ₀ c₁ c₂ x₁ x₂ hk hc₁ hc₂ hneq x t] at hgen
  exact hgen

/-- Strict lower bound `2 < c₀(1, 1/2) = coth(1/2) = (e + 1)/(e - 1)`. -/
theorem two_lt_c0_one_half : (2 : ℝ) < c0 1 (1 / 2) := by
  have hexp_lt3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  rw [c0_def, one_mul, Real.cosh_eq, Real.sinh_eq]
  have he2 : Real.exp (-(1 / 2 : ℝ)) = (Real.exp (1 / 2 : ℝ))⁻¹ := Real.exp_neg _
  have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
    rw [sq, ← Real.exp_add]; ring_nf
  have hep_pos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
  have hsh_pos : 0 < (Real.exp (1 / 2 : ℝ) - Real.exp (-(1 / 2 : ℝ))) / 2 := by
    have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
    linarith [Real.sinh_eq (1 / 2 : ℝ), Real.sinh_pos_iff.mpr hhalf]
  rw [lt_div_iff₀ hsh_pos, he2]
  have h_inv_mul : Real.exp (1 / 2 : ℝ) * (Real.exp (1 / 2 : ℝ))⁻¹ = 1 :=
    mul_inv_cancel₀ hep_pos.ne'
  have h_eq : ((Real.exp (1 / 2 : ℝ) + (Real.exp (1 / 2 : ℝ))⁻¹) / 2 -
      2 * ((Real.exp (1 / 2 : ℝ) - (Real.exp (1 / 2 : ℝ))⁻¹) / 2)) *
      Real.exp (1 / 2 : ℝ) = (3 - Real.exp 1) / 2 := by
    linear_combination -(1 / 2 : ℝ) * hsq + (3 / 2 : ℝ) * h_inv_mul
  have hpos : 0 < ((3 - Real.exp 1) / 2) * (Real.exp (1 / 2 : ℝ))⁻¹ :=
    mul_pos (by linarith) (inv_pos.mpr hep_pos)
  have hcalc : (Real.exp (1 / 2 : ℝ) + (Real.exp (1 / 2 : ℝ))⁻¹) / 2 -
      2 * ((Real.exp (1 / 2 : ℝ) - (Real.exp (1 / 2 : ℝ))⁻¹) / 2) =
      ((3 - Real.exp 1) / 2) * (Real.exp (1 / 2 : ℝ))⁻¹ := by
    rw [← h_eq, mul_assoc, h_inv_mul, mul_one]
  linarith

private lemma c0_one_half_lt_three : c0 1 (1 / 2) < 3 := by
  have hexp_gt2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero)]
  rw [c0_def, one_mul, Real.cosh_eq, Real.sinh_eq]
  have he2 : Real.exp (-(1 / 2 : ℝ)) = (Real.exp (1 / 2 : ℝ))⁻¹ := Real.exp_neg _
  have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
    rw [sq, ← Real.exp_add]; ring_nf
  have hep_pos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
  have hsh_pos : 0 < (Real.exp (1 / 2 : ℝ) - Real.exp (-(1 / 2 : ℝ))) / 2 := by
    have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
    linarith [Real.sinh_eq (1 / 2 : ℝ), Real.sinh_pos_iff.mpr hhalf]
  rw [div_lt_iff₀ hsh_pos, he2]
  have h_inv_mul : Real.exp (1 / 2 : ℝ) * (Real.exp (1 / 2 : ℝ))⁻¹ = 1 :=
    mul_inv_cancel₀ hep_pos.ne'
  have h_eq : (3 * ((Real.exp (1 / 2 : ℝ) - (Real.exp (1 / 2 : ℝ))⁻¹) / 2) -
      (Real.exp (1 / 2 : ℝ) + (Real.exp (1 / 2 : ℝ))⁻¹) / 2) *
      Real.exp (1 / 2 : ℝ) = Real.exp 1 - 2 := by
    linear_combination hsq - 2 * h_inv_mul
  have hpos : 0 < (Real.exp 1 - 2) * (Real.exp (1 / 2 : ℝ))⁻¹ :=
    mul_pos (by linarith) (inv_pos.mpr hep_pos)
  have hcalc : 3 * ((Real.exp (1 / 2 : ℝ) - (Real.exp (1 / 2 : ℝ))⁻¹) / 2) -
      (Real.exp (1 / 2 : ℝ) + (Real.exp (1 / 2 : ℝ))⁻¹) / 2 =
      (Real.exp 1 - 2) * (Real.exp (1 / 2 : ℝ))⁻¹ := by
    rw [← h_eq, mul_assoc, h_inv_mul, mul_one]
  linarith

/-- Figure 2 left panel (`BBB`) two-bright-breather witness:
`k = 1`, `φ = 3`, `ξ₀ = 0`, `x₀ = ![0, 0]`, `c = ![c₀ + 3/2, c₀ + 3]`. -/
theorem fig2_BBB :
    let c : Fin 2 → ℝ := ![c0 1 3 + 3 / 2, c0 1 3 + 3]
    let x₀ : Fin 2 → ℝ := ![0, 0]
    (∀ j : Fin 2, IsBrightBreatherSpeed 1 3 (c j)) ∧
    Function.Injective c ∧
    (∀ x t : ℝ, multiBreatherF 1 3 0 c x₀ x t ≠ 0 ∧
      multiBreatherF' 1 3 0 c x₀ x t ≠ 0) ∧
    (∀ x t : ℝ,
      (hirotaWaveC (multiBreatherF 1 3 0 c x₀) (multiBreatherF' 1 3 0 c x₀) x t).im = 0) ∧
    (∃ B : ℝ, ∀ x t : ℝ,
      |hirotaWave (multiBreatherF 1 3 0 c x₀) (multiBreatherF' 1 3 0 c x₀) x t| ≤ B) ∧
    IsBOSolution (hirotaWave (multiBreatherF 1 3 0 c x₀) (multiBreatherF' 1 3 0 c x₀)) := by
  dsimp only
  set c : Fin 2 → ℝ := ![c0 1 3 + 3 / 2, c0 1 3 + 3]
  have hc0_eq : c 0 = c0 1 3 + 3 / 2 := rfl
  have hc1_eq : c 1 = c0 1 3 + 3 := rfl
  have hbb : ∀ j : Fin 2, IsBrightBreatherSpeed 1 3 (c j) := forall_fin_two
    ((isBrightBreatherSpeed_iff _ _ _).mpr ⟨by norm_num, by norm_num, by rw [hc0_eq]; linarith⟩)
    ((isBrightBreatherSpeed_iff _ _ _).mpr ⟨by norm_num, by norm_num, by rw [hc1_eq]; linarith⟩)
  have hc_inj : Function.Injective c := injective_pair (by rw [hc0_eq, hc1_eq]; linarith)
  obtain ⟨hne, him, hbdd, hbo⟩ := theorem1_multiBreather 0 ![0, 0] (by norm_num) (by norm_num)
    (fun j ↦ (hbb j).c_pos) (fun j ↦ (hbb j).abs_sub_c0_gt) hc_inj
  exact ⟨hbb, hc_inj, hne, him, hbdd, hbo⟩

/-- Figure 2 middle panel (`BDB`) bright–dark two-breather witness:
`k = 1`, `φ = 1/2`, `ξ₀ = 0`, `x₀ = ![0, 0]`, `c = ![c₀ - 3/2, c₀ + 3]`. -/
theorem fig2_BDB :
    let c : Fin 2 → ℝ := ![c0 1 (1 / 2) - 3 / 2, c0 1 (1 / 2) + 3]
    let x₀ : Fin 2 → ℝ := ![0, 0]
    IsDarkBreatherSpeed 1 (1 / 2) (c 0) ∧
    IsBrightBreatherSpeed 1 (1 / 2) (c 1) ∧
    Function.Injective c ∧
    (∀ x t : ℝ, multiBreatherF 1 (1 / 2) 0 c x₀ x t ≠ 0 ∧
      multiBreatherF' 1 (1 / 2) 0 c x₀ x t ≠ 0) ∧
    (∀ x t : ℝ,
      (hirotaWaveC (multiBreatherF 1 (1 / 2) 0 c x₀)
        (multiBreatherF' 1 (1 / 2) 0 c x₀) x t).im = 0) ∧
    (∃ B : ℝ, ∀ x t : ℝ,
      |hirotaWave (multiBreatherF 1 (1 / 2) 0 c x₀)
        (multiBreatherF' 1 (1 / 2) 0 c x₀) x t| ≤ B) ∧
    IsBOSolution (hirotaWave (multiBreatherF 1 (1 / 2) 0 c x₀)
      (multiBreatherF' 1 (1 / 2) 0 c x₀)) := by
  dsimp only
  set c : Fin 2 → ℝ := ![c0 1 (1 / 2) - 3 / 2, c0 1 (1 / 2) + 3]
  have hc0_eq : c 0 = c0 1 (1 / 2) - 3 / 2 := rfl
  have hc1_eq : c 1 = c0 1 (1 / 2) + 3 := rfl
  have hc0_gt2 := two_lt_c0_one_half
  have hdb0 : IsDarkBreatherSpeed 1 (1 / 2) (c 0) :=
    (isDarkBreatherSpeed_iff _ _ _).mpr
      ⟨by norm_num, by norm_num, by rw [hc0_eq]; linarith, by rw [hc0_eq]; linarith⟩
  have hbb1 : IsBrightBreatherSpeed 1 (1 / 2) (c 1) :=
    (isBrightBreatherSpeed_iff _ _ _).mpr ⟨by norm_num, by norm_num, by rw [hc1_eq]; linarith⟩
  have hc_pos : ∀ j : Fin 2, 0 < c j :=
    forall_fin_two ((isDarkBreatherSpeed_iff _ _ _).mp hdb0).2.2.1 hbb1.c_pos
  have hc_gap : ∀ j : Fin 2, 1 < |c j - c0 1 (1 / 2)| :=
    forall_fin_two hdb0.abs_sub_c0_gt hbb1.abs_sub_c0_gt
  have hc_inj : Function.Injective c := injective_pair (by rw [hc0_eq, hc1_eq]; linarith)
  obtain ⟨hne, him, hbdd, hbo⟩ :=
    theorem1_multiBreather 0 ![0, 0] (by norm_num) (by norm_num) hc_pos hc_gap hc_inj
  exact ⟨hdb0, hbb1, hc_inj, hne, him, hbdd, hbo⟩

/-- Figure 2 right panel (`DDB`) two-dark-breather witness:
`k = 1`, `φ = 1/2`, `ξ₀ = 0`, `x₀ = ![0, 0]`, `c = ![c₀ - 7/4, c₀ - 5/4]`. -/
theorem fig2_DDB :
    let c : Fin 2 → ℝ := ![c0 1 (1 / 2) - 7 / 4, c0 1 (1 / 2) - 5 / 4]
    let x₀ : Fin 2 → ℝ := ![0, 0]
    (∀ j : Fin 2, IsDarkBreatherSpeed 1 (1 / 2) (c j)) ∧
    Function.Injective c ∧
    (∀ x t : ℝ, multiBreatherF 1 (1 / 2) 0 c x₀ x t ≠ 0 ∧
      multiBreatherF' 1 (1 / 2) 0 c x₀ x t ≠ 0) ∧
    (∀ x t : ℝ,
      (hirotaWaveC (multiBreatherF 1 (1 / 2) 0 c x₀)
        (multiBreatherF' 1 (1 / 2) 0 c x₀) x t).im = 0) ∧
    (∃ B : ℝ, ∀ x t : ℝ,
      |hirotaWave (multiBreatherF 1 (1 / 2) 0 c x₀)
        (multiBreatherF' 1 (1 / 2) 0 c x₀) x t| ≤ B) ∧
    IsBOSolution (hirotaWave (multiBreatherF 1 (1 / 2) 0 c x₀)
      (multiBreatherF' 1 (1 / 2) 0 c x₀)) := by
  dsimp only
  set c : Fin 2 → ℝ := ![c0 1 (1 / 2) - 7 / 4, c0 1 (1 / 2) - 5 / 4]
  have hc0_eq : c 0 = c0 1 (1 / 2) - 7 / 4 := rfl
  have hc1_eq : c 1 = c0 1 (1 / 2) - 5 / 4 := rfl
  have hc0_gt2 := two_lt_c0_one_half
  have hdb : ∀ j : Fin 2, IsDarkBreatherSpeed 1 (1 / 2) (c j) := forall_fin_two
    ((isDarkBreatherSpeed_iff _ _ _).mpr
      ⟨by norm_num, by norm_num, by rw [hc0_eq]; linarith, by rw [hc0_eq]; linarith⟩)
    ((isDarkBreatherSpeed_iff _ _ _).mpr
      ⟨by norm_num, by norm_num, by rw [hc1_eq]; linarith, by rw [hc1_eq]; linarith⟩)
  have hc_inj : Function.Injective c := injective_pair (by rw [hc0_eq, hc1_eq]; linarith)
  obtain ⟨hne, him, hbdd, hbo⟩ := theorem1_multiBreather 0 ![0, 0] (by norm_num) (by norm_num)
    (fun j ↦ ((isDarkBreatherSpeed_iff _ _ _).mp (hdb j)).2.2.1)
    (fun j ↦ (hdb j).abs_sub_c0_gt) hc_inj
  exact ⟨hdb, hc_inj, hne, him, hbdd, hbo⟩

/-! ### 3. Section 4 Multi-Periodic Spectral Bands, Degeneration, and Figure 3 -/

/-- Left endpoint `λ_j = -(c_j + |k_j|) / 2` of the `j`-th finite Lax spectral band for a
multi-periodic Benjamin–Ono wave with `c_j = c0 k_j φ_j`. -/
@[expose] noncomputable def multiPeriodicBandLeft (k_j φ_j : ℝ) : ℝ :=
  -(c0 k_j φ_j + |k_j|) / 2

theorem multiPeriodicBandLeft_def (k_j φ_j : ℝ) :
    multiPeriodicBandLeft k_j φ_j = -(c0 k_j φ_j + |k_j|) / 2 := rfl

/-- Right endpoint `μ_j = -(c_j - |k_j|) / 2` of the `j`-th finite Lax spectral band for a
multi-periodic Benjamin–Ono wave with `c_j = c0 k_j φ_j`. -/
@[expose] noncomputable def multiPeriodicBandRight (k_j φ_j : ℝ) : ℝ :=
  -(c0 k_j φ_j - |k_j|) / 2

theorem multiPeriodicBandRight_def (k_j φ_j : ℝ) :
    multiPeriodicBandRight k_j φ_j = -(c0 k_j φ_j - |k_j|) / 2 := rfl

/-- The `j`-th finite Lax spectral band `[λ_j, μ_j]` of a multi-periodic Benjamin–Ono wave. -/
@[expose] noncomputable def multiPeriodicBand (k_j φ_j : ℝ) : Set ℝ :=
  Set.Icc (multiPeriodicBandLeft k_j φ_j) (multiPeriodicBandRight k_j φ_j)

theorem multiPeriodicBand_def (k_j φ_j : ℝ) :
    multiPeriodicBand k_j φ_j =
      Set.Icc (multiPeriodicBandLeft k_j φ_j) (multiPeriodicBandRight k_j φ_j) := rfl

/-- Lax spectrum `(⋃_j [λ_j, μ_j]) ∪ [0, ∞)` of an `M`-periodic Benjamin–Ono wave. -/
@[expose] noncomputable def multiPeriodicLaxSpectrum {M : ℕ} (k_vec φ_vec : Fin M → ℝ) :
    Set ℝ :=
  (⋃ a : Fin M, multiPeriodicBand (k_vec a) (φ_vec a)) ∪ Set.Ici 0

theorem multiPeriodicLaxSpectrum_def {M : ℕ} (k_vec φ_vec : Fin M → ℝ) :
    multiPeriodicLaxSpectrum k_vec φ_vec =
      (⋃ a : Fin M, multiPeriodicBand (k_vec a) (φ_vec a)) ∪ Set.Ici 0 := rfl

/-- Lax spectrum `({-c_j / 2 | j}) ∪ [λ₀, μ₀] ∪ [0, ∞)` of an `N`-breather solution on a
traveling periodic wave background. -/
@[expose] noncomputable def multiBreatherLaxSpectrum {N : ℕ} (k φ : ℝ) (c : Fin N → ℝ) :
    Set ℝ :=
  Set.range (fun j ↦ -c j / 2) ∪ periodicWaveLaxSpectrum k φ

theorem multiBreatherLaxSpectrum_def {N : ℕ} (k φ : ℝ) (c : Fin N → ℝ) :
    multiBreatherLaxSpectrum k φ c =
      Set.range (fun j ↦ -c j / 2) ∪ periodicWaveLaxSpectrum k φ := rfl

private lemma c0_gt_abs_of_mul_pos {k φ : ℝ} (hkφ : 0 < k * φ) : |k| < c0 k φ := by
  rcases mul_pos_iff.mp hkφ with ⟨hk, hφ⟩ | ⟨hk, hφ⟩
  · rw [abs_of_pos hk]
    exact c0_gt hk hφ
  · have hnk : 0 < -k := neg_pos.mpr hk
    have hnφ : 0 < -φ := neg_pos.mpr hφ
    rw [abs_of_neg hk]
    have hc0_eq : c0 k φ = c0 (-k) (-φ) := by
      rw [c0_def, c0_def, Real.cosh_neg, Real.sinh_neg]
      ring
    rw [hc0_eq]
    exact c0_gt hnk hnφ

private lemma abs_pos_of_mul_pos {k φ : ℝ} (hkφ : 0 < k * φ) : 0 < |k| := by
  refine abs_pos.mpr ?_
  intro hk0
  simp only [hk0, zero_mul, lt_self_iff_false] at hkφ

/-- Under the multi-periodic admissibility conditions `k_a φ_a > 0` and Eq. (28) separation
`(|k_a| + |k_b|)^2 < (c_a - c_b)^2` for `a ≠ b`, every finite spectral band `[λ_a, μ_a]` is
nonempty (`λ_a < μ_a`), lies strictly below `0`, is disjoint from `[0, ∞)`, and distinct bands are
pairwise disjoint. -/
theorem multiPeriodicLaxBands_disjoint {M : ℕ} (k_vec φ_vec : Fin M → ℝ)
    (hkφ : ∀ a : Fin M, 0 < k_vec a * φ_vec a)
    (hsep : ∀ a b : Fin M, a ≠ b →
      (|k_vec a| + |k_vec b|) ^ 2 <
        (c0 (k_vec a) (φ_vec a) - c0 (k_vec b) (φ_vec b)) ^ 2) :
    (∀ a : Fin M,
      multiPeriodicBandLeft (k_vec a) (φ_vec a) <
        multiPeriodicBandRight (k_vec a) (φ_vec a) ∧
      multiPeriodicBandRight (k_vec a) (φ_vec a) < 0 ∧
      Disjoint (multiPeriodicBand (k_vec a) (φ_vec a)) (Set.Ici 0)) ∧
    (∀ a b : Fin M, a ≠ b →
      Disjoint (multiPeriodicBand (k_vec a) (φ_vec a))
        (multiPeriodicBand (k_vec b) (φ_vec b))) := by
  refine ⟨fun a ↦ ?_, fun a b hab ↦ ?_⟩
  · have hka : 0 < |k_vec a| := abs_pos_of_mul_pos (hkφ a)
    have hca : |k_vec a| < c0 (k_vec a) (φ_vec a) := c0_gt_abs_of_mul_pos (hkφ a)
    have hlt : multiPeriodicBandLeft (k_vec a) (φ_vec a) <
        multiPeriodicBandRight (k_vec a) (φ_vec a) := by
      rw [multiPeriodicBandLeft_def, multiPeriodicBandRight_def]
      linarith
    have hneg : multiPeriodicBandRight (k_vec a) (φ_vec a) < 0 := by
      rw [multiPeriodicBandRight_def]
      linarith
    have hdisj : Disjoint (multiPeriodicBand (k_vec a) (φ_vec a)) (Set.Ici 0) := by
      rw [Set.disjoint_iff]
      intro x ⟨hx1, hx2⟩
      rw [multiPeriodicBand_def, Set.mem_Icc] at hx1
      rw [Set.mem_Ici] at hx2
      linarith [hx1.2]
    exact ⟨hlt, hneg, hdisj⟩
  · have hsum_nn : 0 ≤ |k_vec a| + |k_vec b| := by positivity
    have hsq : |k_vec a| + |k_vec b| < |c0 (k_vec a) (φ_vec a) - c0 (k_vec b) (φ_vec b)| := by
      have h1 : (|k_vec a| + |k_vec b|) ^ 2 <
          |c0 (k_vec a) (φ_vec a) - c0 (k_vec b) (φ_vec b)| ^ 2 := by
        rw [sq_abs]
        exact hsep a b hab
      exact (sq_lt_sq₀ hsum_nn (abs_nonneg _)).mp h1
    rw [Set.disjoint_iff]
    intro x ⟨hxa, hxb⟩
    rw [multiPeriodicBand_def, Set.mem_Icc] at hxa hxb
    rw [multiPeriodicBandLeft_def, multiPeriodicBandRight_def] at hxa hxb
    rcases lt_abs.mp hsq with hpos | hneg
    · linarith [hxa.2, hxb.1]
    · linarith [hxb.2, hxa.1]

private lemma matsunoDegenK_zero {N : ℕ} (k : ℝ) (c : Fin N → ℝ) (ψ : ℝ) :
    matsunoDegenK k c ψ 0 = k := rfl

private lemma matsunoDegenK_succ {N : ℕ} (k : ℝ) (c : Fin N → ℝ) (ψ : ℝ) (j : Fin N) :
    matsunoDegenK k c ψ j.succ = c j * Real.tanh ψ := rfl

private lemma matsunoDegenPhi_zero (N : ℕ) (φ ψ : ℝ) :
    matsunoDegenPhi N φ ψ 0 = φ := rfl

private lemma matsunoDegenPhi_succ (N : ℕ) (φ ψ : ℝ) (j : Fin N) :
    matsunoDegenPhi N φ ψ j.succ = ψ := rfl

private lemma continuous_tanh_real_ex : Continuous Real.tanh := by
  rw [funext Real.tanh_eq_sinh_div_cosh]
  exact Real.continuous_sinh.div Real.continuous_cosh fun y ↦ (Real.cosh_pos y).ne'

private lemma tendsto_tanh_zero_within : Tendsto Real.tanh (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have h := (continuous_tanh_real_ex.continuousAt (x := (0 : ℝ))).tendsto.mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi 0))
  rwa [Real.tanh_zero] at h

/-- Spectral degeneration from `(N + 1)`-periodic Lax bands along `matsunoDegenK` and
`matsunoDegenPhi` as `ψ → 0⁺` to the `N`-breather Lax spectrum:
1. the `0`-th band equals `[λ₀, μ₀]`;
2. every `j.succ` band collapses to the discrete eigenvalue `-c_j / 2`;
3. each `-c_j / 2` lies in `(-∞, λ₀) ∪ (μ₀, 0)` outside `periodicWaveLaxSpectrum k φ`;
4. injective speeds yield distinct breather eigenvalues; and
5. eventually as `ψ → 0⁺`, all `(N + 1)` finite bands lie below `0` and are pairwise disjoint. -/
theorem multiBreather_spectral_degeneration {N : ℕ} {k φ : ℝ} {c : Fin N → ℝ}
    (hk : 0 < k) (hφ : 0 < φ) (hc_pos : ∀ j, 0 < c j)
    (hc_gap : ∀ j, k < |c j - c0 k φ|) (hc_inj : Function.Injective c) :
    (∀ ψ : ℝ,
      multiPeriodicBand (matsunoDegenK k c ψ 0) (matsunoDegenPhi N φ ψ 0) =
        Set.Icc (laxBandZeroEnd k φ) (laxBandZeroRightEnd k φ)) ∧
    (∀ j : Fin N,
      Tendsto (fun ψ ↦ multiPeriodicBandLeft (matsunoDegenK k c ψ j.succ)
        (matsunoDegenPhi N φ ψ j.succ)) (𝓝[>] 0) (𝓝 (-c j / 2)) ∧
      Tendsto (fun ψ ↦ multiPeriodicBandRight (matsunoDegenK k c ψ j.succ)
        (matsunoDegenPhi N φ ψ j.succ)) (𝓝[>] 0) (𝓝 (-c j / 2))) ∧
    (∀ j : Fin N,
      (-c j / 2 ∈ Set.Iio (laxBandZeroEnd k φ) ∪
          Set.Ioo (laxBandZeroRightEnd k φ) 0) ∧
      -c j / 2 ∉ periodicWaveLaxSpectrum k φ) ∧
    Function.Injective (fun j : Fin N ↦ -c j / 2) ∧
    (∀ᶠ ψ : ℝ in 𝓝[>] 0,
      (∀ a : Fin (N + 1),
        multiPeriodicBandRight (matsunoDegenK k c ψ a) (matsunoDegenPhi N φ ψ a) < 0) ∧
      (∀ a b : Fin (N + 1), a ≠ b →
        Disjoint
          (multiPeriodicBand (matsunoDegenK k c ψ a) (matsunoDegenPhi N φ ψ a))
          (multiPeriodicBand (matsunoDegenK k c ψ b) (matsunoDegenPhi N φ ψ b)))) := by
  have htanh_pos : ∀ {ψ : ℝ}, 0 < ψ → 0 < Real.tanh ψ := fun {ψ} hψ ↦ by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr hψ) (Real.cosh_pos ψ)
  refine ⟨fun ψ ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, ?_, ?_⟩
  · rw [multiPeriodicBand_def, multiPeriodicBandLeft_def, multiPeriodicBandRight_def,
      matsunoDegenK_zero, matsunoDegenPhi_zero, abs_of_pos hk,
      laxBandZeroEnd_def, laxBandZeroRightEnd_def]
  · have hleft_eq : ∀ᶠ ψ : ℝ in 𝓝[>] 0,
        multiPeriodicBandLeft (matsunoDegenK k c ψ j.succ) (matsunoDegenPhi N φ ψ j.succ) =
          -(c j + c j * Real.tanh ψ) / 2 := by
      filter_upwards [self_mem_nhdsWithin] with ψ (hψ : 0 < ψ)
      rw [multiPeriodicBandLeft_def, matsunoDegenK_succ, matsunoDegenPhi_succ, c0_tanh_eq hψ,
        abs_of_pos (mul_pos (hc_pos j) (htanh_pos hψ))]
    have hright_eq : ∀ᶠ ψ : ℝ in 𝓝[>] 0,
        multiPeriodicBandRight (matsunoDegenK k c ψ j.succ) (matsunoDegenPhi N φ ψ j.succ) =
          -(c j - c j * Real.tanh ψ) / 2 := by
      filter_upwards [self_mem_nhdsWithin] with ψ (hψ : 0 < ψ)
      rw [multiPeriodicBandRight_def, matsunoDegenK_succ, matsunoDegenPhi_succ, c0_tanh_eq hψ,
        abs_of_pos (mul_pos (hc_pos j) (htanh_pos hψ))]
    have hL : Tendsto (fun ψ ↦ -(c j + c j * Real.tanh ψ) / 2) (𝓝[>] 0) (𝓝 (-c j / 2)) := by
      convert ((tendsto_const_nhds.add
        (tendsto_const_nhds.mul tendsto_tanh_zero_within)).neg).div_const (2 : ℝ) using 2
      ring
    have hR : Tendsto (fun ψ ↦ -(c j - c j * Real.tanh ψ) / 2) (𝓝[>] 0) (𝓝 (-c j / 2)) := by
      convert ((tendsto_const_nhds.sub
        (tendsto_const_nhds.mul tendsto_tanh_zero_within)).neg).div_const (2 : ℝ) using 2
      ring
    exact ⟨(tendsto_congr' hleft_eq).mpr hL, (tendsto_congr' hright_eq).mpr hR⟩
  · obtain ⟨hbb, hdb, hres⟩ := breather_spectral_gap_iff (k := k) (φ := φ) (hc_pos j)
    refine ⟨?_, hres.mpr (hc_gap j)⟩
    rcases (abs_sub_c0_gt_iff hk hφ (hc_pos j)).mp (hc_gap j) with hB | hD
    · exact Or.inl (hbb.mpr ((isBrightBreatherSpeed_iff _ _ _).mp hB).2.2)
    · exact Or.inr (hdb.mpr ((isDarkBreatherSpeed_iff _ _ _).mp hD).2.2)
  · intro i j hij
    exact hc_inj (by linarith)
  · have hbg : ∀ j : Fin N, ∀ᶠ ψ : ℝ in 𝓝[>] 0,
        k + c j * Real.tanh ψ < |c j - c0 k φ| := fun j ↦ by
      have hlim : Tendsto (fun ψ : ℝ ↦ k + c j * Real.tanh ψ) (𝓝[>] 0) (𝓝 k) := by
        simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_tanh_zero_within)
      exact hlim.eventually (Iio_mem_nhds (hc_gap j))
    have hss : ∀ j m : Fin N, j ≠ m → ∀ᶠ ψ : ℝ in 𝓝[>] 0,
        (c j + c m) * Real.tanh ψ < |c j - c m| := fun j m hjm ↦ by
      have hlim : Tendsto (fun ψ : ℝ ↦ (c j + c m) * Real.tanh ψ) (𝓝[>] 0) (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := c j + c m)).mul tendsto_tanh_zero_within
      exact hlim.eventually (Iio_mem_nhds (abs_pos.mpr (sub_ne_zero.mpr (hc_inj.ne hjm))))
    have hbg_all : ∀ᶠ ψ : ℝ in 𝓝[>] 0, ∀ j : Fin N, k + c j * Real.tanh ψ < |c j - c0 k φ| :=
      Filter.eventually_all.mpr hbg
    have hss_all : ∀ᶠ ψ : ℝ in 𝓝[>] 0, ∀ j m : Fin N,
        j ≠ m → (c j + c m) * Real.tanh ψ < |c j - c m| :=
      Filter.eventually_all.mpr fun j ↦ Filter.eventually_all.mpr fun m ↦ by
        by_cases hjm : j = m
        · exact Eventually.of_forall fun _ h ↦ absurd hjm h
        · exact Filter.Eventually.mono (hss j m hjm) fun ψ h _ ↦ h
    filter_upwards [self_mem_nhdsWithin, hbg_all, hss_all] with ψ (hψ : 0 < ψ) hbg_ψ hss_ψ
    have hth : 0 < Real.tanh ψ := htanh_pos hψ
    have hkφ_ψ : ∀ a : Fin (N + 1),
        0 < matsunoDegenK k c ψ a * matsunoDegenPhi N φ ψ a := fun a ↦ by
      rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨j, rfl⟩
      · rw [matsunoDegenK_zero, matsunoDegenPhi_zero]; exact mul_pos hk hφ
      · rw [matsunoDegenK_succ, matsunoDegenPhi_succ]; exact mul_pos (mul_pos (hc_pos j) hth) hψ
    have hc0_ψ : ∀ a : Fin (N + 1),
        c0 (matsunoDegenK k c ψ a) (matsunoDegenPhi N φ ψ a) =
          Fin.cases (c0 k φ) c a := fun a ↦ by
      rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨j, rfl⟩
      · rw [matsunoDegenK_zero, matsunoDegenPhi_zero, Fin.cases_zero]
      · rw [matsunoDegenK_succ, matsunoDegenPhi_succ, Fin.cases_succ, c0_tanh_eq hψ]
    have hsep_ψ : ∀ a b : Fin (N + 1), a ≠ b →
        (|matsunoDegenK k c ψ a| + |matsunoDegenK k c ψ b|) ^ 2 <
          (c0 (matsunoDegenK k c ψ a) (matsunoDegenPhi N φ ψ a) -
            c0 (matsunoDegenK k c ψ b) (matsunoDegenPhi N φ ψ b)) ^ 2 := by
      intro a b hab
      rw [hc0_ψ a, hc0_ψ b]
      rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨j, rfl⟩ <;>
        rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨m, rfl⟩
      · exact absurd rfl hab
      · rw [matsunoDegenK_zero, matsunoDegenK_succ, Fin.cases_zero, Fin.cases_succ,
          abs_of_pos hk, abs_of_pos (mul_pos (hc_pos m) hth)]
        have hlt : k + c m * Real.tanh ψ < |c0 k φ - c m| := by
          rw [abs_sub_comm]; exact hbg_ψ m
        have hsq : (k + c m * Real.tanh ψ) ^ 2 < |c0 k φ - c m| ^ 2 :=
          sq_lt_sq' (by nlinarith [hc_pos m]) hlt
        rwa [sq_abs] at hsq
      · rw [matsunoDegenK_succ, matsunoDegenK_zero, Fin.cases_succ, Fin.cases_zero,
          abs_of_pos (mul_pos (hc_pos j) hth), abs_of_pos hk]
        have hlt : c j * Real.tanh ψ + k < |c j - c0 k φ| := by
          linarith [hbg_ψ j]
        have hsq : (c j * Real.tanh ψ + k) ^ 2 < |c j - c0 k φ| ^ 2 :=
          sq_lt_sq' (by nlinarith [hc_pos j]) hlt
        rwa [sq_abs] at hsq
      · have hjm : j ≠ m := fun h ↦ hab (congrArg Fin.succ h)
        rw [matsunoDegenK_succ, matsunoDegenK_succ, Fin.cases_succ, Fin.cases_succ,
          abs_of_pos (mul_pos (hc_pos j) hth), abs_of_pos (mul_pos (hc_pos m) hth)]
        have hlt : c j * Real.tanh ψ + c m * Real.tanh ψ < |c j - c m| := by
          linarith [hss_ψ j m hjm]
        have hsq : (c j * Real.tanh ψ + c m * Real.tanh ψ) ^ 2 < |c j - c m| ^ 2 :=
          sq_lt_sq' (by nlinarith [hc_pos j, hc_pos m]) hlt
        rwa [sq_abs] at hsq
    obtain ⟨h1, h2⟩ := multiPeriodicLaxBands_disjoint
      (matsunoDegenK k c ψ) (matsunoDegenPhi N φ ψ) hkφ_ψ hsep_ψ
    exact ⟨fun a ↦ (h1 a).2.1, h2⟩

private lemma tanh_one_eighth_pos : 0 < Real.tanh (1 / 8 : ℝ) := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_pos (Real.sinh_pos_iff.mpr (by norm_num)) (Real.cosh_pos _)

private lemma tanh_one_eighth_lt_fifth : Real.tanh (1 / 8 : ℝ) < 1 / 5 := by
  have hexp_lt3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  have hep4 : Real.exp (1 / 4 : ℝ) ^ 4 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]; norm_num
  have h14_lt : Real.exp (1 / 4 : ℝ) < 3 / 2 := by
    have hpos : 0 ≤ Real.exp (1 / 4 : ℝ) := (Real.exp_pos _).le
    have h4 : Real.exp (1 / 4 : ℝ) ^ 4 < (3 / 2 : ℝ) ^ 4 := by
      rw [hep4]; norm_num at *; linarith
    exact (pow_lt_pow_iff_left₀ hpos (by norm_num) (by norm_num : 4 ≠ 0)).mp h4
  have hsq : Real.exp (1 / 8 : ℝ) ^ 2 = Real.exp (1 / 4 : ℝ) := by
    rw [sq, ← Real.exp_add]; ring_nf
  have he8_pos : 0 < Real.exp (1 / 8 : ℝ) := Real.exp_pos _
  have he8_ne : Real.exp (1 / 8 : ℝ) ≠ 0 := he8_pos.ne'
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, div_div_div_cancel_right₀
    (by norm_num : (2 : ℝ) ≠ 0)]
  have hch_pos : 0 < Real.exp (1 / 8 : ℝ) + Real.exp (-(1 / 8 : ℝ)) := by positivity
  rw [div_lt_iff₀ hch_pos, Real.exp_neg]
  have h_inv_mul : Real.exp (1 / 8 : ℝ) * (Real.exp (1 / 8 : ℝ))⁻¹ = 1 :=
    mul_inv_cancel₀ he8_ne
  have hmul : (1 / 5 * (Real.exp (1 / 8 : ℝ) + (Real.exp (1 / 8 : ℝ))⁻¹) -
      (Real.exp (1 / 8 : ℝ) - (Real.exp (1 / 8 : ℝ))⁻¹)) * Real.exp (1 / 8 : ℝ) =
      6 / 5 - 4 / 5 * Real.exp (1 / 4 : ℝ) := by
    linear_combination -(4 / 5 : ℝ) * hsq + (6 / 5 : ℝ) * h_inv_mul
  have hpos : 0 < (6 / 5 - 4 / 5 * Real.exp (1 / 4 : ℝ)) * (Real.exp (1 / 8 : ℝ))⁻¹ :=
    mul_pos (by linarith) (inv_pos.mpr he8_pos)
  have hcalc : 1 / 5 * (Real.exp (1 / 8 : ℝ) + (Real.exp (1 / 8 : ℝ))⁻¹) -
      (Real.exp (1 / 8 : ℝ) - (Real.exp (1 / 8 : ℝ))⁻¹) =
      (6 / 5 - 4 / 5 * Real.exp (1 / 4 : ℝ)) * (Real.exp (1 / 8 : ℝ))⁻¹ := by
    rw [← hmul, mul_assoc, h_inv_mul, mul_one]
  linarith

/-- Figure 3 top panel (`BandGap1.eps`) concrete three-periodic spectral-band witness:
`N = 2`, `k = 1`, `φ = 1/2`, `c = ![c₀ + 3, c₀ - 3/2]`, `ψ₀ = 1/8`. The three finite Lax bands
satisfy `λ₁ < μ₁ < λ₀ < μ₀ < λ₂ < μ₂ < 0` and are pairwise disjoint and disjoint from `[0, ∞)`. -/
theorem fig3_threePeriodic_bands :
    let c : Fin 2 → ℝ := ![c0 1 (1 / 2) + 3, c0 1 (1 / 2) - 3 / 2]
    let k_v : Fin 3 → ℝ := matsunoDegenK 1 c (1 / 8)
    let φ_v : Fin 3 → ℝ := matsunoDegenPhi 2 (1 / 2) (1 / 8)
    (∀ a : Fin 3, 0 < k_v a * φ_v a) ∧
    (∀ a b : Fin 3, a ≠ b →
      (|k_v a| + |k_v b|) ^ 2 < (c0 (k_v a) (φ_v a) - c0 (k_v b) (φ_v b)) ^ 2) ∧
    (∀ a : Fin 3, multiPeriodicBandRight (k_v a) (φ_v a) < 0 ∧
      Disjoint (multiPeriodicBand (k_v a) (φ_v a)) (Set.Ici 0)) ∧
    (∀ a b : Fin 3, a ≠ b →
      Disjoint (multiPeriodicBand (k_v a) (φ_v a))
        (multiPeriodicBand (k_v b) (φ_v b))) ∧
    multiPeriodicBandLeft (k_v 1) (φ_v 1) < multiPeriodicBandRight (k_v 1) (φ_v 1) ∧
    multiPeriodicBandRight (k_v 1) (φ_v 1) < multiPeriodicBandLeft (k_v 0) (φ_v 0) ∧
    multiPeriodicBandLeft (k_v 0) (φ_v 0) < multiPeriodicBandRight (k_v 0) (φ_v 0) ∧
    multiPeriodicBandRight (k_v 0) (φ_v 0) < multiPeriodicBandLeft (k_v 2) (φ_v 2) ∧
    multiPeriodicBandLeft (k_v 2) (φ_v 2) < multiPeriodicBandRight (k_v 2) (φ_v 2) ∧
    multiPeriodicBandRight (k_v 2) (φ_v 2) < 0 := by
  dsimp only
  set c : Fin 2 → ℝ := ![c0 1 (1 / 2) + 3, c0 1 (1 / 2) - 3 / 2]
  set k_v : Fin 3 → ℝ := matsunoDegenK 1 c (1 / 8)
  set φ_v : Fin 3 → ℝ := matsunoDegenPhi 2 (1 / 2) (1 / 8)
  have hc0_gt2 := two_lt_c0_one_half
  have hc0_lt3 := c0_one_half_lt_three
  have hth_pos := tanh_one_eighth_pos
  have hth_lt := tanh_one_eighth_lt_fifth
  have hc0_eq : c 0 = c0 1 (1 / 2) + 3 := rfl
  have hc1_eq : c 1 = c0 1 (1 / 2) - 3 / 2 := rfl
  have hc0_pos : 0 < c 0 := by rw [hc0_eq]; linarith
  have hc1_pos : 0 < c 1 := by rw [hc1_eq]; linarith
  have hkv0 : k_v 0 = 1 := matsunoDegenK_zero 1 c (1 / 8)
  have hkv1 : k_v 1 = c 0 * Real.tanh (1 / 8) := matsunoDegenK_succ 1 c (1 / 8) 0
  have hkv2 : k_v 2 = c 1 * Real.tanh (1 / 8) := matsunoDegenK_succ 1 c (1 / 8) 1
  have hφv0 : φ_v 0 = 1 / 2 := matsunoDegenPhi_zero 2 (1 / 2) (1 / 8)
  have hφv1 : φ_v 1 = 1 / 8 := matsunoDegenPhi_succ 2 (1 / 2) (1 / 8) 0
  have hφv2 : φ_v 2 = 1 / 8 := matsunoDegenPhi_succ 2 (1 / 2) (1 / 8) 1
  have hkφ : ∀ a : Fin 3, 0 < k_v a * φ_v a := forall_fin_three
    (by rw [hkv0, hφv0]; norm_num)
    (by rw [hkv1, hφv1]; exact mul_pos (mul_pos hc0_pos hth_pos) (by norm_num))
    (by rw [hkv2, hφv2]; exact mul_pos (mul_pos hc1_pos hth_pos) (by norm_num))
  have hc0_0 : c0 (k_v 0) (φ_v 0) = c0 1 (1 / 2) := by rw [hkv0, hφv0]
  have hc0_1 : c0 (k_v 1) (φ_v 1) = c 0 := by rw [hkv1, hφv1]; exact c0_tanh_eq (by norm_num)
  have hc0_2 : c0 (k_v 2) (φ_v 2) = c 1 := by rw [hkv2, hφv2]; exact c0_tanh_eq (by norm_num)
  have hk1_pos : 0 < k_v 1 := by rw [hkv1]; exact mul_pos hc0_pos hth_pos
  have hk2_pos : 0 < k_v 2 := by rw [hkv2]; exact mul_pos hc1_pos hth_pos
  have hk1_lt : k_v 1 < 6 / 5 := by rw [hkv1, hc0_eq]; nlinarith
  have hk2_lt : k_v 2 < 3 / 10 := by rw [hkv2, hc1_eq]; nlinarith
  have h01 : (|k_v 0| + |k_v 1|) ^ 2 < (c0 (k_v 0) (φ_v 0) - c0 (k_v 1) (φ_v 1)) ^ 2 := by
    rw [hc0_0, hc0_1, hkv0, abs_of_pos one_pos, abs_of_pos hk1_pos]
    have h1 : 1 + k_v 1 < c 0 - c0 1 (1 / 2) := by rw [hc0_eq]; linarith
    have hsq : (1 + k_v 1) ^ 2 < (c 0 - c0 1 (1 / 2)) ^ 2 := sq_lt_sq' (by nlinarith) h1
    have hsq_eq : (c 0 - c0 1 (1 / 2)) ^ 2 = (c0 1 (1 / 2) - c 0) ^ 2 := by ring
    linarith
  have h02 : (|k_v 0| + |k_v 2|) ^ 2 < (c0 (k_v 0) (φ_v 0) - c0 (k_v 2) (φ_v 2)) ^ 2 := by
    rw [hc0_0, hc0_2, hkv0, abs_of_pos one_pos, abs_of_pos hk2_pos]
    have h1 : 1 + k_v 2 < c0 1 (1 / 2) - c 1 := by rw [hc1_eq]; linarith
    exact sq_lt_sq' (by nlinarith) h1
  have h12 : (|k_v 1| + |k_v 2|) ^ 2 < (c0 (k_v 1) (φ_v 1) - c0 (k_v 2) (φ_v 2)) ^ 2 := by
    rw [hc0_1, hc0_2, abs_of_pos hk1_pos, abs_of_pos hk2_pos]
    have h1 : k_v 1 + k_v 2 < c 0 - c 1 := by rw [hc0_eq, hc1_eq]; linarith
    exact sq_lt_sq' (by nlinarith) h1
  have hsymm : ∀ a b : Fin 3,
      (|k_v a| + |k_v b|) ^ 2 < (c0 (k_v a) (φ_v a) - c0 (k_v b) (φ_v b)) ^ 2 →
      (|k_v b| + |k_v a|) ^ 2 < (c0 (k_v b) (φ_v b) - c0 (k_v a) (φ_v a)) ^ 2 := by
    intro a b h
    have h1 : (|k_v b| + |k_v a|) ^ 2 = (|k_v a| + |k_v b|) ^ 2 := by ring
    have h2 : (c0 (k_v b) (φ_v b) - c0 (k_v a) (φ_v a)) ^ 2 =
        (c0 (k_v a) (φ_v a) - c0 (k_v b) (φ_v b)) ^ 2 := by ring
    linarith
  have hsep : ∀ a b : Fin 3, a ≠ b →
      (|k_v a| + |k_v b|) ^ 2 < (c0 (k_v a) (φ_v a) - c0 (k_v b) (φ_v b)) ^ 2 :=
    forall_fin_three
      (forall_fin_three (fun h ↦ absurd rfl h) (fun _ ↦ h01) (fun _ ↦ h02))
      (forall_fin_three (fun _ ↦ hsymm 0 1 h01) (fun h ↦ absurd rfl h) (fun _ ↦ h12))
      (forall_fin_three (fun _ ↦ hsymm 0 2 h02) (fun _ ↦ hsymm 1 2 h12) (fun h ↦ absurd rfl h))
  obtain ⟨hband, hdisj⟩ := multiPeriodicLaxBands_disjoint k_v φ_v hkφ hsep
  refine ⟨hkφ, hsep, fun a ↦ (hband a).2, hdisj, (hband 1).1, ?_, (hband 0).1, ?_, (hband 2).1,
    (hband 2).2.1⟩
  · rw [multiPeriodicBandRight_def, multiPeriodicBandLeft_def, hc0_1, hc0_0, hkv0,
      abs_of_pos hk1_pos, abs_of_pos one_pos, hc0_eq]
    linarith
  · rw [multiPeriodicBandRight_def, multiPeriodicBandLeft_def, hc0_0, hc0_2, hkv0,
      abs_of_pos one_pos, abs_of_pos hk2_pos, hc1_eq]
    linarith

/-- Figure 3 bottom panel (`BandGap2.eps`) concrete two-breather Lax spectrum witness:
for `k = 1`, `φ = 1/2`, `c = ![c₀ + 3, c₀ - 3/2]`, the two breather eigenvalues satisfy
`-(c 0) / 2 < λ₀ < μ₀ < -(c 1) / 2 < 0`, lie outside `periodicWaveLaxSpectrum 1 (1/2)`, belong to
`multiBreatherLaxSpectrum 1 (1/2) c`, and arise as the `ψ → 0⁺` limit of the bands in
`fig3_threePeriodic_bands`. -/
theorem fig3_twoBreather_spectrum :
    let c : Fin 2 → ℝ := ![c0 1 (1 / 2) + 3, c0 1 (1 / 2) - 3 / 2];
    -c 0 / 2 < laxBandZeroEnd 1 (1 / 2) ∧
    laxBandZeroEnd 1 (1 / 2) < laxBandZeroRightEnd 1 (1 / 2) ∧
    laxBandZeroRightEnd 1 (1 / 2) < -c 1 / 2 ∧
    -c 1 / 2 < 0 ∧
    -c 0 / 2 ∉ periodicWaveLaxSpectrum 1 (1 / 2) ∧
    -c 1 / 2 ∉ periodicWaveLaxSpectrum 1 (1 / 2) ∧
    (∀ j : Fin 2, -c j / 2 ∈ multiBreatherLaxSpectrum 1 (1 / 2) c) ∧
    (∀ j : Fin 2,
      Tendsto (fun ψ ↦ multiPeriodicBandLeft (matsunoDegenK 1 c ψ j.succ)
        (matsunoDegenPhi 2 (1 / 2) ψ j.succ)) (𝓝[>] 0) (𝓝 (-c j / 2)) ∧
      Tendsto (fun ψ ↦ multiPeriodicBandRight (matsunoDegenK 1 c ψ j.succ)
        (matsunoDegenPhi 2 (1 / 2) ψ j.succ)) (𝓝[>] 0) (𝓝 (-c j / 2))) := by
  dsimp only
  set c : Fin 2 → ℝ := ![c0 1 (1 / 2) + 3, c0 1 (1 / 2) - 3 / 2]
  have hc0_eq : c 0 = c0 1 (1 / 2) + 3 := rfl
  have hc1_eq : c 1 = c0 1 (1 / 2) - 3 / 2 := rfl
  have hc0_gt2 := two_lt_c0_one_half
  have hord := laxBandZeroEnd_lt_laxBandZeroRightEnd (k := 1) (φ := 1 / 2) one_pos (by norm_num)
  have hc_pos : ∀ j : Fin 2, 0 < c j :=
    forall_fin_two (by rw [hc0_eq]; linarith) (by rw [hc1_eq]; linarith)
  have hc_gap : ∀ j : Fin 2, 1 < |c j - c0 1 (1 / 2)| := forall_fin_two
    (by rw [hc0_eq, add_sub_cancel_left, abs_of_pos (by norm_num)]; norm_num)
    (by rw [hc1_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (by norm_num)]; norm_num)
  have hc_inj : Function.Injective c := injective_pair (by rw [hc0_eq, hc1_eq]; linarith)
  obtain ⟨_, hconv, hgap_res, _, _⟩ := multiBreather_spectral_degeneration
    (k := 1) (φ := 1 / 2) (c := c) one_pos (by norm_num) hc_pos hc_gap hc_inj
  refine ⟨?_, hord.1, ?_, ?_, (hgap_res 0).2, (hgap_res 1).2, fun j ↦ ?_, hconv⟩
  · rw [laxBandZeroEnd_def, hc0_eq]; linarith
  · rw [laxBandZeroRightEnd_def, hc1_eq]; linarith
  · rw [hc1_eq]; linarith
  · rw [multiBreatherLaxSpectrum_def]
    exact Set.mem_union_left _ (Set.mem_range_self j)

end Papers.arxiv_2312_10268

end
