/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emanuele Viola, "New Sampling Lower Bounds
   via the Separator", lipics-ccc-2023-26, DOI: https://doi.org/10.4230/LIPIcs.CCC.2023.26.
   Original paper copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.lipics_ccc_2023_26.CMPredCore
public import Papers.lipics_ccc_2023_26.Defs
public import Papers.lipics_ccc_2023_26.EntropyAndComets
public import Papers.lipics_ccc_2023_26.Separator

import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.StatisticalDistance
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Colored-Multi-Predecessor Lower Bounds

This module formalizes Section 6 (`theorem_8`) of Emanuele Viola's CCC 2023 paper
"New Sampling Lower Bounds via the Separator", together with a non-vacuity witness.
See `CMPredToPred`, `Hierarchies`, and `HierarchyDataStructures` for the `CMPred`-to-`Pred`
reduction and Corollaries 9 and 10.
-/

public section

namespace Papers.lipics_ccc_2023_26

open scoped BigOperators Cslib.Probability.PMF
open PaperLib.CellProbe Cslib.Probability.PMF

/-! ### 1. Transpose Helper and Block-Color Formulas -/

/-- Transpose an `m × r` output matrix of `CMOut` entries into an `r × m` matrix. -/
@[expose]
def transposeCMOut {r m : ℕ} (M : Fin m → Fin r → CMOut) : Fin r → Fin m → CMOut :=
  fun i j => M j i

private def transposeCMOutEquiv (r m : ℕ) :
    (Fin m → Fin r → CMOut) ≃ (Fin r → Fin m → CMOut) where
  toFun := transposeCMOut
  invFun M j i := M i j
  left_inv _ := rfl
  right_inv _ := rfl

private theorem theorem_8_S_tr {r m w : ℕ} (hw2 : 2 ≤ w) (hw1 : 1 ≤ w) (hr_pos : 1 ≤ r)
    (hdiv : w ^ r ∣ m) :
    ∃ (S_tr : Finset (Fin m → Fin r → CMOut)) (hS_tr : S_tr.Nonempty),
      S_tr.card = Fintype.card (PiBlockChoice r m w) ∧
      2 ^ (m / w) ≤ S_tr.card ∧
      (uniformOfFinset S_tr hS_tr).map transposeCMOut = cmPredPMF r m w hw1 ∧
      (∀ y ∈ S_tr, ∃ ch : PiBlockChoice r m w,
        cmPred (piMatrixOfChoice hw1 ch) = transposeCMOut y) := by
  let encodeCM : PiBlockChoice r m w → (Fin r → Fin m → CMOut) :=
    fun ch => cmPred (piMatrixOfChoice hw1 ch)
  have henc_inj : Function.Injective encodeCM := cmPred_piMatrixOfChoice_injective hw1 hdiv
  let _ : Nonempty (PiBlockChoice r m w) := ⟨fun _ _ => (⟨0, pow_pos hw1 _⟩, false)⟩
  let S_cm : Finset (Fin r → Fin m → CMOut) := Finset.univ.image encodeCM
  have hS_cm_ne : S_cm.Nonempty :=
    ⟨encodeCM (Classical.arbitrary _), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have hcm_eq : cmPredPMF r m w hw1 = uniformOfFinset S_cm hS_cm_ne := by
    rw [cmPredPMF_eq_map_piBlockChoice]
    simpa [encodeCM, S_cm] using uniformOfFintype_map_eq_uniformOfFinset encodeCM henc_inj
  have hS_cm_card : S_cm.card = Fintype.card (PiBlockChoice r m w) :=
    Finset.card_image_of_injective Finset.univ henc_inj
  have hS_cm_ge : 2 ^ (m / w) ≤ S_cm.card := by
    rw [hS_cm_card]
    exact card_piBlockChoice_ge hw2 hr_pos
  let S_tr : Finset (Fin m → Fin r → CMOut) := S_cm.image (transposeCMOutEquiv r m).symm
  have hS_tr_ne : S_tr.Nonempty := by
    obtain ⟨y, hy⟩ := hS_cm_ne
    exact ⟨_, Finset.mem_image_of_mem _ hy⟩
  have hS_tr_card : S_tr.card = S_cm.card :=
    Finset.card_image_of_injective S_cm (transposeCMOutEquiv r m).symm.injective
  have hmap_S : (uniformOfFinset S_tr hS_tr_ne).map transposeCMOut = cmPredPMF r m w hw1 := by
    rw [hcm_eq]
    change (uniformOfFinset S_tr hS_tr_ne).map (transposeCMOutEquiv r m) =
      uniformOfFinset S_cm hS_cm_ne
    ext y
    rw [PMF.map_apply, uniformOfFinset_apply S_cm hS_cm_ne y]
    by_cases hy : y ∈ S_cm
    · simp only [hy, ↓reduceIte]
      rw [tsum_eq_single ((transposeCMOutEquiv r m).symm y)]
      · simp [S_tr, Finset.mem_image_of_mem _ hy, uniformOfFinset_apply, hS_tr_card]
      · intro x hx
        by_cases hx_mem : x ∈ S_tr
        · simp only [uniformOfFinset_apply, hx_mem, ↓reduceIte]
          split_ifs with heq
          · exact absurd (by rw [heq]; exact (transposeCMOutEquiv r m).symm_apply_apply x) hx
          · rfl
        · simp [uniformOfFinset_apply, hx_mem]
    · simp only [hy, ↓reduceIte]
      rw [tsum_fintype, Finset.sum_eq_zero]
      intro x _
      by_cases hx : x ∈ S_tr
      · have hne : y ≠ transposeCMOutEquiv r m x := by
          intro heq
          rw [heq] at hy
          rcases Finset.mem_image.mp hx with ⟨y', hy', rfl⟩
          rw [(transposeCMOutEquiv r m).apply_symm_apply y'] at hy
          exact hy hy'
        simp [hne]
      · simp [uniformOfFinset_apply, hx]
  refine ⟨S_tr, hS_tr_ne, hS_tr_card.trans hS_cm_card, hS_tr_card ▸ hS_cm_ge, hmap_S, ?_⟩
  intro y hy
  rcases Finset.mem_image.mp hy with ⟨y', hy', rfl⟩
  rcases Finset.mem_image.mp hy' with ⟨ch, _, rfl⟩
  exact ⟨ch, rfl⟩

private theorem theorem_8_entropy_contradiction
    {m w q r : ℕ} (hw1 : 1 ≤ w) (hw_ge_1280k : 1280000 ≤ w) (hqw : q ≤ w)
    (hdiv : w ^ r ∣ m) (f : DepthQForest m w (Fin r → CMOut) q)
    (α : ℝ) (hα_pos : 0 < α) (hα_le100 : α ≤ 1 / 100)
    (c14 : ℕ) (hc14 : 1 ≤ c14) (hc14_α_le_w : (c14 : ℝ) / α ≤ (w : ℝ))
    (row_idx : Fin r) (t_km1 t_k : ℝ) (htkm1_ge1 : 1 ≤ t_km1)
    (hk_m1 : t_km1 * (w : ℝ) ^ 20 = t_k)
    (n k_odd : ℕ) (hn_lb : t_k / (w : ℝ) ^ 11 ≤ (n : ℝ)) (hk_odd_ge : (n : ℝ) / 3 ≤ (k_odd : ℝ))
    (S_tr : Finset (Fin m → Fin r → CMOut))
    (hS_tr_card : S_tr.card = Fintype.card (PiBlockChoice r m w))
    (hS_tr_mem : ∀ y ∈ S_tr, ∃ ch : PiBlockChoice r m w,
      cmPred (piMatrixOfChoice hw1 ch) = transposeCMOut y)
    (D_k : Finset (Fin (max 1 f.supportBound) → Word w)) (hD_k : D_k.Nonempty)
    (T : Finset (Fin m))
    (hminH : Real.logb 2 (S_tr.card : ℝ) - 8 * t_km1 * ((q : ℝ) * (w : ℝ) / α) ^ 2 ≤
      minEntropy ((uniformOfFinset D_k hD_k).map fun x => f.eval (extendFin (fun _ => false) x)))
    (hsupp_S : ∀ x ∈ D_k, f.eval (extendFin (fun _ => false) x) ∈ S_tr)
    (hindep : ∀ i ∈ T, ∀ j ∈ T, i ≠ j →
      IsEpsIndep ((uniformOfFinset D_k hD_k).map fun x =>
        (f.eval (extendFin (fun _ => false) x) i,
         f.eval (extendFin (fun _ => false) x) j)) (5 * α))
    (I_u : Fin k_odd → Finset (Fin (m / w ^ (row_idx.1 + 1))))
    (hI_disj : Pairwise fun u₁ u₂ : Fin k_odd => Disjoint (I_u u₁) (I_u u₂))
    (h_u_data : ∀ u : Fin k_odd,
      let L := w ^ (row_idx.1 + 1)
      ∃ j_fin k_fin : Fin m, j_fin < k_fin ∧ j_fin ∈ T ∧ k_fin ∈ T ∧
        L ≤ j_fin.1 ∧ (k_fin.1 - j_fin.1) * w ^ 2 ≤ L ∧ (I_u u).card ≤ 3 ∧
        ∀ b' : Fin (m / L), j_fin.1 / L - 1 ≤ b'.1 → b'.1 ≤ k_fin.1 / L → b' ∈ I_u u) :
    False := by
  let L : ℕ := w ^ (row_idx.1 + 1)
  have hL_pos : 0 < L := pow_pos (by omega) _
  have : NeZero (w ^ (row_idx.1 + 1)) := ⟨hL_pos.ne'⟩
  let _ : Nonempty (Fin L × Bool) := ⟨⟨0, hL_pos⟩, false⟩
  let _ : Nonempty (PiBlockChoice r m w) := ⟨fun _ _ => (⟨0, pow_pos hw1 _⟩, false)⟩
  have hrow_div : L ∣ m := dvd_trans (pow_dvd_pow w row_idx.2) hdiv
  have hw_posR : (0 : ℝ) < (w : ℝ) := by positivity
  let encodeCM : PiBlockChoice r m w → (Fin r → Fin m → CMOut) :=
    fun ch => cmPred (piMatrixOfChoice hw1 ch)
  have henc_inj : Function.Injective encodeCM := cmPred_piMatrixOfChoice_injective hw1 hdiv
  let P_Dk := uniformOfFinset D_k hD_k
  let Y_mat : PMF (Fin r → Fin m → CMOut) :=
    P_Dk.map fun x => transposeCMOut (f.eval (extendFin (fun _ => false) x))
  have hY_minH : Real.logb 2 (S_tr.card : ℝ) -
      8 * t_km1 * ((q : ℝ) * (w : ℝ) / α) ^ 2 ≤ minEntropy Y_mat := by
    have hY_eq : Y_mat = (P_Dk.map fun x => f.eval (extendFin (fun _ => false) x)).map
        (transposeCMOutEquiv r m) := by
      rw [PMF.map_comp]; rfl
    rw [hY_eq, minEntropy_map_of_injective _ (transposeCMOutEquiv r m).injective]
    exact hminH
  let decCM : (Fin r → Fin m → CMOut) → PiBlockChoice r m w := Function.invFun encodeCM
  have hdec_injOn : Set.InjOn decCM Y_mat.support := by
    have hmem_S_cm : ∀ y ∈ Y_mat.support, ∃ ch : PiBlockChoice r m w, encodeCM ch = y := by
      intro y hy
      rw [PMF.mem_support_iff, PMF.map_apply] at hy
      by_contra hnot
      apply hy
      rw [tsum_fintype]
      refine Finset.sum_eq_zero fun x _ => ?_
      split_ifs with heq
      · by_cases hx : x ∈ D_k
        · obtain ⟨ch, hch⟩ := hS_tr_mem _ (hsupp_S x hx)
          exact absurd ⟨ch, hch.trans heq.symm⟩ hnot
        · simp [P_Dk, uniformOfFinset_apply, hx]
      · rfl
    intro y₁ hy₁ y₂ hy₂ heq
    obtain ⟨c₁, rfl⟩ := hmem_S_cm y₁ hy₁
    obtain ⟨c₂, rfl⟩ := hmem_S_cm y₂ hy₂
    have hc1 : decCM (encodeCM c₁) = c₁ := Function.leftInverse_invFun henc_inj c₁
    have hc2 : decCM (encodeCM c₂) = c₂ := Function.leftInverse_invFun henc_inj c₂
    rw [hc1, hc2] at heq
    rw [heq]
  let X : PMF (PiBlockChoice r m w) := Y_mat.map decCM
  have hX_H : Real.logb 2 (Fintype.card (PiBlockChoice r m w) : ℝ) -
      8 * t_km1 * ((q : ℝ) * (w : ℝ) / α) ^ 2 ≤ entropy X := by
    have h1 : entropy X = entropy Y_mat := entropy_map_of_injOn Y_mat hdec_injOn
    have h2 : minEntropy Y_mat ≤ entropy Y_mat := minEntropy_le_entropy Y_mat
    rw [← hS_tr_card]
    linarith
  let AllIdx := Σ i : Fin r, Fin (m / w ^ (i.1 + 1))
  let inWindows (p : AllIdx) : Prop :=
    ∃ (u : Fin k_odd) (h : p.1 = row_idx), (h ▸ p.2) ∈ I_u u
  let _ : DecidablePred inWindows := Classical.decPred _
  let RestIdx := {p : AllIdx // ¬ inWindows p}
  let WinBlock (u : Fin k_odd) := (b : I_u u) → Fin L × Bool
  let RestSpace := (p : RestIdx) → Fin (w ^ (p.1.1.1 + 1)) × Bool
  let _ : Nonempty RestSpace := ⟨fun p => (⟨0, pow_pos hw1 _⟩, false)⟩
  let splitEquiv : PiBlockChoice r m w ≃ (∀ u : Fin k_odd, WinBlock u) × RestSpace :=
    { toFun := fun ch => (fun u b => ch row_idx b.1, fun p => ch p.1.1 p.1.2)
      invFun := fun pair i b =>
        if hi : i = row_idx then
          if hu : ∃ u : Fin k_odd, (hi ▸ b) ∈ I_u u then
            let u := hu.choose
            have hb_mem : (hi ▸ b) ∈ I_u u := hu.choose_spec
            hi ▸ pair.1 u ⟨hi ▸ b, hb_mem⟩
          else pair.2 ⟨⟨i, b⟩, by rintro ⟨u, hreq, hmem⟩; cases hreq; exact hu ⟨u, hmem⟩⟩
        else pair.2 ⟨⟨i, b⟩, by rintro ⟨u, hreq, _⟩; exact hi hreq⟩
      left_inv := fun ch => by
        funext i b
        by_cases hi : i = row_idx
        · subst hi; dsimp only; split_ifs <;> rfl
        · simp [hi]
      right_inv := fun pair => by
        refine Prod.ext (funext fun u => funext fun b => ?_) (funext fun p => ?_)
        · dsimp only
          simp only [↓reduceDIte]
          have hex : ∃ u' : Fin k_odd, b.1 ∈ I_u u' := ⟨u, b.2⟩
          simp only [hex, ↓reduceDIte]
          have hu_eq : hex.choose = u := by
            by_contra hne
            exact Finset.disjoint_left.mp (hI_disj hne) hex.choose_spec b.2
          have hsub : ∀ {u₁ u₂ : Fin k_odd} (hu : u₁ = u₂) (b₁ : I_u u₁) (b₂ : I_u u₂),
              b₁.1 = b₂.1 → pair.1 u₁ b₁ = pair.1 u₂ b₂ := by
            rintro u₁ u₂ rfl b₁ b₂ hb; exact congrArg (pair.1 u₁) (Subtype.ext hb)
          exact hsub hu_eq _ _ rfl
        · have hp_not : ¬ inWindows p.1 := p.2
          dsimp only
          by_cases hi : p.1.1 = row_idx
          · simp only [hi, ↓reduceDIte]
            have hnot : ¬ ∃ u : Fin k_odd, (hi ▸ p.1.2) ∈ I_u u := by
              rintro ⟨u, hu⟩
              exact hp_not ⟨u, hi, hu⟩
            simp only [hnot, ↓reduceDIte]
            rfl
          · simp only [hi, ↓reduceDIte]
            rfl }
  let Z : PMF (∀ u : Fin k_odd, WinBlock u) := X.map fun ch => (splitEquiv ch).1
  let W_rest : PMF RestSpace := X.map fun ch => (splitEquiv ch).2
  have hZ_H : (∑ u : Fin k_odd, Real.logb 2 (Fintype.card (WinBlock u) : ℝ)) -
      8 * t_km1 * ((q : ℝ) * (w : ℝ) / α) ^ 2 ≤ entropy Z := by
    have hsplit_H : entropy X = entropy (X.map splitEquiv) :=
      (entropy_map_of_injective X splitEquiv.injective).symm
    have hsubadd : entropy (X.map splitEquiv) ≤ entropy Z + entropy W_rest := by
      have h1 : (X.map splitEquiv).map Prod.fst = Z := by rw [PMF.map_comp]; rfl
      have h2 : (X.map splitEquiv).map Prod.snd = W_rest := by rw [PMF.map_comp]; rfl
      have hcond := conditionalEntropy_le_entropy_map_snd (X.map splitEquiv)
      rw [conditionalEntropy, h1, h2] at hcond
      linarith
    have hW_le : entropy W_rest ≤ Real.logb 2 (Fintype.card RestSpace : ℝ) :=
      entropy_le_log_card W_rest
    have hcard_eq : Real.logb 2 (Fintype.card (PiBlockChoice r m w) : ℝ) =
        (∑ u : Fin k_odd, Real.logb 2 (Fintype.card (WinBlock u) : ℝ)) +
          Real.logb 2 (Fintype.card RestSpace : ℝ) := by
      have hnat : Fintype.card (PiBlockChoice r m w) =
          (∏ u : Fin k_odd, Fintype.card (WinBlock u)) * Fintype.card RestSpace := by
        rw [Fintype.card_congr splitEquiv, Fintype.card_prod, Fintype.card_pi]
      rw [hnat, Nat.cast_mul, Nat.cast_prod]
      have hpos_prod : (0 : ℝ) < ∏ u : Fin k_odd, (Fintype.card (WinBlock u) : ℝ) :=
        Finset.prod_pos fun u _ => Nat.cast_pos.mpr Fintype.card_pos
      have hpos_rest : (0 : ℝ) < (Fintype.card RestSpace : ℝ) :=
        Nat.cast_pos.mpr Fintype.card_pos
      rw [Real.logb_mul hpos_prod.ne' hpos_rest.ne']
      congr 1
      clear hsplit_H hsubadd hW_le hX_H
      induction (Finset.univ : Finset (Fin k_odd)) using Finset.induction_on with
      | empty => simp
      | insert u s hu ih =>
        rw [Finset.prod_insert hu, Finset.sum_insert hu, Real.logb_mul, ih]
        · positivity
        · exact (Finset.prod_pos fun v _ => Nat.cast_pos.mpr Fintype.card_pos).ne'
    linarith
  let ε : ℝ := 1 / 160000
  have hε_pos : 0 < ε := by norm_num
  have ha_nn : 0 ≤ 8 * t_km1 * ((q : ℝ) * (w : ℝ) / α) ^ 2 := by positivity
  obtain ⟨hG_card, hG_dist⟩ := lemma_22 Z ha_nn hε_pos hZ_H
  set G := Finset.univ.filter fun u : Fin k_odd =>
    Real.logb 2 (Fintype.card (WinBlock u) : ℝ) - ε ≤
      conditionalEntropy (Z.map fun z => ((fun j : Fin u => z ⟨j.1, by omega⟩), z u))
  have hG_ne : G.Nonempty := by
    have ha_ub : (8 * t_km1 * ((q : ℝ) * (w : ℝ) / α) ^ 2) / ε ≤ t_km1 * (w : ℝ) ^ 7 := by
      have hqR : (q : ℝ) ≤ (w : ℝ) := by exact_mod_cast hqw
      have hα_inv : 1 / α ≤ (w : ℝ) :=
        (div_le_div_of_nonneg_right (by exact_mod_cast hc14) hα_pos.le).trans hc14_α_le_w
      have hqwα : (q : ℝ) * (w : ℝ) / α ≤ (w : ℝ) ^ 3 := by
        rw [div_eq_mul_inv, mul_assoc]
        calc (q : ℝ) * ((w : ℝ) * α⁻¹)
            = (q : ℝ) * ((w : ℝ) * (1 / α)) := by rw [one_div]
          _ ≤ (w : ℝ) * ((w : ℝ) * (w : ℝ)) := by gcongr
          _ = (w : ℝ) ^ 3 := by ring
      have hconst : (8 : ℝ) / ε ≤ (w : ℝ) := by
        have : (8 : ℝ) / ε = 1280000 := by norm_num [ε]
        rw [this]
        exact_mod_cast hw_ge_1280k
      calc (8 * t_km1 * ((q : ℝ) * (w : ℝ) / α) ^ 2) / ε
          = ((8 : ℝ) / ε) * t_km1 * ((q : ℝ) * (w : ℝ) / α) ^ 2 := by ring
        _ ≤ (w : ℝ) * t_km1 * ((w : ℝ) ^ 3) ^ 2 := by gcongr
        _ = t_km1 * (w : ℝ) ^ 7 := by ring
    have hw_ge_6 : (6 : ℝ) ≤ (w : ℝ) ^ 2 := by
      have : (640000 : ℝ) ≤ (w : ℝ) := by exact_mod_cast (by omega : 640000 ≤ w)
      nlinarith
    have hk_lb : t_km1 * (w : ℝ) ^ 9 / 3 ≤ (k_odd : ℝ) := by
      calc t_km1 * (w : ℝ) ^ 9 / 3
          = t_km1 * (w : ℝ) ^ 20 / (3 * (w : ℝ) ^ 11) := by field_simp
        _ = t_k / (3 * (w : ℝ) ^ 11) := by rw [hk_m1]
        _ = (t_k / (w : ℝ) ^ 11) / 3 := by ring
        _ ≤ (n : ℝ) / 3 := div_le_div_of_nonneg_right hn_lb (by positivity)
        _ ≤ (k_odd : ℝ) := hk_odd_ge
    have h9_7 : t_km1 * (w : ℝ) ^ 7 + 1 ≤ t_km1 * (w : ℝ) ^ 9 / 3 := by
      have : t_km1 * (w : ℝ) ^ 9 / 3 - t_km1 * (w : ℝ) ^ 7 =
          t_km1 * (w : ℝ) ^ 7 * ((w : ℝ) ^ 2 / 3 - 1) := by ring
      have h1 : 1 ≤ (w : ℝ) ^ 2 / 3 - 1 := by linarith
      have h2 : 1 ≤ t_km1 * (w : ℝ) ^ 7 := by
        have : 1 ≤ (w : ℝ) ^ 7 := one_le_pow₀ (by exact_mod_cast hw1)
        nlinarith
      nlinarith
    have hG_posR : (0 : ℝ) < (G.card : ℝ) := by linarith
    exact Finset.card_pos.mp (Nat.cast_pos.mp hG_posR)
  obtain ⟨u_star, hu_star⟩ := hG_ne
  have hdist_u := hG_dist u_star hu_star
  have hsqrt_eq : 4 * Real.sqrt ε = 1 / 100 := by
    rw [show ε = (1 / 400 : ℝ) ^ 2 by norm_num [ε], Real.sqrt_sq (by norm_num)]; norm_num
  rw [hsqrt_eq] at hdist_u
  obtain ⟨j_fin, k_fin, hjk_fin, hj_T, hk_T, hL_le_j, hdiff_w2, hI_card_le, hI_sub_raw⟩ :=
    h_u_data u_star
  have hjk_ne : j_fin ≠ k_fin := Fin.ne_of_lt hjk_fin
  have hL_le_k : L ≤ k_fin.1 := hL_le_j.trans hjk_fin.le
  have hbj_lt : j_fin.1 / L < m / L := Nat.div_lt_of_lt_mul (by
    rw [Nat.mul_div_cancel' hrow_div]; exact j_fin.2)
  have hbk_lt : k_fin.1 / L < m / L := Nat.div_lt_of_lt_mul (by
    rw [Nat.mul_div_cancel' hrow_div]; exact k_fin.2)
  have hbj_pos : 1 ≤ j_fin.1 / L := Nat.div_pos hL_le_j hL_pos
  have hbk_pos : 1 ≤ k_fin.1 / L := Nat.div_pos hL_le_k hL_pos
  have hbj0_mem : (⟨j_fin.1 / L, hbj_lt⟩ : Fin (m / L)) ∈ I_u u_star :=
    hI_sub_raw _ (Nat.sub_le _ _) (Nat.div_le_div_right hjk_fin.le)
  have hbj1_mem : (⟨j_fin.1 / L - 1, by omega⟩ : Fin (m / L)) ∈ I_u u_star :=
    hI_sub_raw _ le_rfl ((Nat.sub_le _ _).trans (Nat.div_le_div_right hjk_fin.le))
  have hbk0_mem : (⟨k_fin.1 / L, hbk_lt⟩ : Fin (m / L)) ∈ I_u u_star :=
    hI_sub_raw _ ((Nat.sub_le _ _).trans (Nat.div_le_div_right hjk_fin.le)) le_rfl
  have hbk1_mem : (⟨k_fin.1 / L - 1, by omega⟩ : Fin (m / L)) ∈ I_u u_star :=
    hI_sub_raw _ (Nat.sub_le_sub_right (Nat.div_le_div_right hjk_fin.le) 1) (Nat.sub_le _ _)
  have hI_sub : ∀ b' : Fin (m / L),
      j_fin.1 / L ≤ b'.1 → b'.1 ≤ k_fin.1 / L → b' ∈ I_u u_star := fun b' hlo hhi =>
    hI_sub_raw b' ((Nat.sub_le _ _).trans hlo) hhi
  let chOf : WinBlock u_star → PiBlockChoice r m w :=
    rowBlockInsert hw1 row_idx (I_u u_star)
  let g_pair : WinBlock u_star → Bool × Bool := fun z =>
    (cmOutColor (cmPred (piMatrixOfChoice hw1 (chOf z)) row_idx j_fin),
     cmOutColor (cmPred (piMatrixOfChoice hw1 (chOf z)) row_idx k_fin))
  let Z_u : PMF (WinBlock u_star) := Z.map fun z => z u_star
  let J : PMF (Bool × Bool) := Z_u.map g_pair
  let U_win : PMF (WinBlock u_star) := uniformOfFintype (WinBlock u_star)
  have hJ_eq_proj : J = (((uniformOfFinset D_k hD_k).map fun x =>
      (f.eval (extendFin (fun _ => false) x) j_fin,
       f.eval (extendFin (fun _ => false) x) k_fin)).map fun p =>
      (cmOutColor (p.1 row_idx), cmOutColor (p.2 row_idx))) := by
    have hJ_comp : J = P_Dk.map (fun x =>
        g_pair ((splitEquiv (decCM (transposeCMOut
          (f.eval (extendFin (fun _ => false) x))))).1 u_star)) := by
      simp only [J, Z_u, Z, X, Y_mat, PMF.map_comp]; rfl
    have hR_comp : (((uniformOfFinset D_k hD_k).map fun x =>
        (f.eval (extendFin (fun _ => false) x) j_fin,
         f.eval (extendFin (fun _ => false) x) k_fin)).map fun p =>
        (cmOutColor (p.1 row_idx), cmOutColor (p.2 row_idx))) =
        P_Dk.map (fun x =>
          (cmOutColor (f.eval (extendFin (fun _ => false) x) j_fin row_idx),
           cmOutColor (f.eval (extendFin (fun _ => false) x) k_fin row_idx))) := by
      rw [PMF.map_comp]; rfl
    rw [hJ_comp, hR_comp]
    ext p
    rw [PMF.map_apply, PMF.map_apply]
    refine tsum_congr fun x => ?_
    by_cases hx : x ∈ D_k
    · obtain ⟨ch, hch⟩ := hS_tr_mem _ (hsupp_S x hx)
      have hdec_eq : decCM (transposeCMOut (f.eval (extendFin (fun _ => false) x))) = ch := by
        rw [← hch]; exact Function.leftInverse_invFun henc_inj ch
      have hf_eq : ∀ j' : Fin m, f.eval (extendFin (fun _ => false) x) j' row_idx =
          cmPred (piMatrixOfChoice hw1 ch) row_idx j' := fun j' => by
        have htr := congrFun (congrFun hch.symm row_idx) j'
        simpa [transposeCMOut] using htr
      have hch_block : ∀ (b' : Fin (m / L)), b' ∈ I_u u_star →
          chOf ((splitEquiv ch).1 u_star) row_idx b' = ch row_idx b' := by
        intro b' hb'; simp [chOf, rowBlockInsert_self, hb', splitEquiv]
      have hcol_j : g_pair ((splitEquiv ch).1 u_star) =
          (cmOutColor (cmPred (piMatrixOfChoice hw1 ch) row_idx j_fin),
           cmOutColor (cmPred (piMatrixOfChoice hw1 ch) row_idx k_fin)) := by
        ext1
        · exact cmOutColor_cmPred_piMatrixOfChoice_eq_of_block_vals hw1 row_idx hrow_div
            _ ch j_fin hL_le_j (hch_block _ hbj0_mem) (hch_block _ hbj1_mem)
        · exact cmOutColor_cmPred_piMatrixOfChoice_eq_of_block_vals hw1 row_idx hrow_div
            _ ch k_fin hL_le_k (hch_block _ hbk0_mem) (hch_block _ hbk1_mem)
      rw [hdec_eq, hcol_j, hf_eq j_fin, hf_eq k_fin]
    · simp [P_Dk, uniformOfFinset_apply, hx]
  have hJ_indep : IsEpsIndep J (1 / 20) := by
    have h_proj := isEpsIndep_map
      ((uniformOfFinset D_k hD_k).map fun x =>
        (f.eval (extendFin (fun _ => false) x) j_fin,
         f.eval (extendFin (fun _ => false) x) k_fin))
      (fun o : Fin r → CMOut => cmOutColor (o row_idx))
      (fun o : Fin r → CMOut => cmOutColor (o row_idx))
      (hindep j_fin hj_T k_fin hk_T hjk_ne)
    have h5 : IsEpsIndep J (5 * α) := by rw [hJ_eq_proj]; exact h_proj
    exact h5.mono (by linarith)
  have hJ_unif : dist J (U_win.map g_pair) ≤ 1 / 100 :=
    (dist_map_le Z_u U_win g_pair).trans hdist_u
  have hfst_unif : (U_win.map g_pair).map Prod.fst = uniformOfFintype Bool := by
    rw [PMF.map_comp]
    exact cmOutColor_uniform_block_prob hw1 row_idx hrow_div j_fin hL_le_j hbj0_mem hbj1_mem
  have hsnd_unif : (U_win.map g_pair).map Prod.snd = uniformOfFintype Bool := by
    rw [PMF.map_comp]
    exact cmOutColor_uniform_block_prob hw1 row_idx hrow_div k_fin hL_le_k hbk0_mem hbk1_mem
  have hfst_le : ∀ b : Bool, ((J.map Prod.fst) b).toReal ≤ 1 / 2 + 1 / 100 := by
    intro b
    have hd := (dist_map_le J (U_win.map g_pair) Prod.fst).trans hJ_unif
    rw [hfst_unif] at hd
    have habs := abs_sum_sub_sum_le_dist (J.map Prod.fst) (uniformOfFintype Bool) {b}
    simp only [Finset.sum_singleton, uniformOfFintype_apply, Fintype.card_bool,
      ENNReal.toReal_inv, Nat.cast_ofNat] at habs
    rw [ENNReal.toReal_ofNat] at habs
    linarith [(abs_le.mp (habs.trans hd)).2]
  have hsnd_le : ∀ b : Bool, ((J.map Prod.snd) b).toReal ≤ 1 / 2 + 1 / 100 := by
    intro b
    have hd := (dist_map_le J (U_win.map g_pair) Prod.snd).trans hJ_unif
    rw [hsnd_unif] at hd
    have habs := abs_sum_sub_sum_le_dist (J.map Prod.snd) (uniformOfFintype Bool) {b}
    simp only [Finset.sum_singleton, uniformOfFintype_apply, Fintype.card_bool,
      ENNReal.toReal_inv, Nat.cast_ofNat] at habs
    rw [ENNReal.toReal_ofNat] at habs
    linarith [(abs_le.mp (habs.trans hd)).2]
  let J_prod : PMF (Bool × Bool) :=
    (J.map Prod.fst).bind fun a => (J.map Prod.snd).map (a, ·)
  let T_eq : Finset (Bool × Bool) := {(true, true), (false, false)}
  let T_neq : Finset (Bool × Bool) := {(true, false), (false, true)}
  have hTeq_prod : ∑ p ∈ T_eq, (J_prod p).toReal ≤ 51 / 100 := by
    have hJprod_at : ∀ a b : Bool, (J_prod (a, b)).toReal =
        ((J.map Prod.fst) a).toReal * ((J.map Prod.snd) b).toReal := by
      intro a b
      simp only [J_prod, PMF.bind_apply, PMF.map_apply, tsum_fintype, Fintype.sum_bool]
      cases a <;> cases b <;> simp [ENNReal.toReal_mul]
    have hsum_eq : ∑ p ∈ T_eq, (J_prod p).toReal =
        (J_prod (true, true)).toReal + (J_prod (false, false)).toReal := by simp [T_eq]
    rw [hsum_eq, hJprod_at true true, hJprod_at false false]
    have h1 := mul_le_mul_of_nonneg_left (hsnd_le true)
      (ENNReal.toReal_nonneg (a := (J.map Prod.fst) true))
    have h2 := mul_le_mul_of_nonneg_left (hsnd_le false)
      (ENNReal.toReal_nonneg (a := (J.map Prod.fst) false))
    have hsum_fst : ((J.map Prod.fst) true).toReal + ((J.map Prod.fst) false).toReal = 1 := by
      simpa [Fintype.sum_bool] using sum_toReal (J.map Prod.fst)
    linarith
  have hTeq_J : ∑ p ∈ T_eq, (J p).toReal ≤ 56 / 100 := by
    have habs := abs_sum_sub_sum_le_dist J J_prod T_eq
    linarith [(abs_le.mp (habs.trans hJ_indep)).2, hTeq_prod]
  have hTneq_unif : ∑ p ∈ T_neq, ((U_win.map g_pair) p).toReal ≤ 1 / 100 := by
    have hsum_neq : ∑ p ∈ T_neq, ((U_win.map g_pair) p).toReal =
        ∑ z ∈ Finset.univ.filter (fun z : WinBlock u_star =>
          (g_pair z).1 ≠ (g_pair z).2), (U_win z).toReal := by
      rw [Finset.sum_pair (by decide : (true, false) ≠ (false, true))]
      rw [map_apply_toReal, map_apply_toReal]
      have hdisj : Disjoint
          (Finset.univ.filter fun z : WinBlock u_star => (true, false) = g_pair z)
          (Finset.univ.filter fun z : WinBlock u_star => (false, true) = g_pair z) := by
        rw [Finset.disjoint_left]
        intro z hz1 hz2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz1 hz2
        rw [← hz1] at hz2; simp at hz2
      have hunion : (Finset.univ.filter fun z : WinBlock u_star => (true, false) = g_pair z) ∪
          (Finset.univ.filter fun z : WinBlock u_star => (false, true) = g_pair z) =
          Finset.univ.filter fun z : WinBlock u_star => (g_pair z).1 ≠ (g_pair z).2 := by
        ext z
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        cases h1 : (g_pair z).1 <;> cases h2 : (g_pair z).2 <;> simp [Prod.ext_iff, h1, h2]
      simp only [Finset.sum_filter] at *
      rw [← Finset.sum_filter, ← Finset.sum_filter, ← Finset.sum_union hdisj, hunion,
        Finset.sum_filter]
    have hneq_le := cmOutColor_uniform_block_neq_le hw1 row_idx hrow_div j_fin k_fin
      hjk_fin hL_le_j hI_sub
    have hhead_le : ((k_fin.1 - j_fin.1 : ℕ) : ℝ) / (L : ℝ) ≤ 1 / (w : ℝ) ^ 2 := by
      have h1 : ((k_fin.1 - j_fin.1 : ℕ) : ℝ) * (w : ℝ) ^ 2 ≤ (L : ℝ) := by exact_mod_cast hdiff_w2
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      exact h1
    have hw2_ge : (1 / (w : ℝ) ^ 2 : ℝ) ≤ 1 / 640000 ^ 2 := by
      have : (640000 : ℝ) ^ 2 ≤ (w : ℝ) ^ 2 := by
        have : (640000 : ℝ) ≤ (w : ℝ) := by exact_mod_cast (by omega : 640000 ≤ w)
        nlinarith
      exact one_div_le_one_div_of_le (by positivity) this
    have hI_card_r : ((I_u u_star).card : ℝ) ≤ 3 := by exact_mod_cast hI_card_le
    have hbound_3 : ((I_u u_star).card : ℝ) * ((k_fin.1 - j_fin.1 : ℕ) : ℝ) / (L : ℝ) ≤
        3 / 640000 ^ 2 := by
      rw [mul_div_assoc]
      calc ((I_u u_star).card : ℝ) * (((k_fin.1 - j_fin.1 : ℕ) : ℝ) / (L : ℝ))
          ≤ 3 * (1 / 640000 ^ 2) := mul_le_mul hI_card_r (hhead_le.trans hw2_ge)
            (by positivity) (by positivity)
        _ = 3 / 640000 ^ 2 := by ring
    have h3_lt : (3 : ℝ) / 640000 ^ 2 ≤ 1 / 100 := by norm_num
    rw [hsum_neq]
    exact (hneq_le.trans hbound_3).trans h3_lt
  have hTneq_J : ∑ p ∈ T_neq, (J p).toReal ≤ 2 / 100 := by
    have habs := abs_sum_sub_sum_le_dist J (U_win.map g_pair) T_neq
    linarith [(abs_le.mp (habs.trans hJ_unif)).2, hTneq_unif]
  have hsum_tot : ∑ p ∈ T_eq, (J p).toReal + ∑ p ∈ T_neq, (J p).toReal = 1 := by
    have hsum1 : ∑ p : Bool × Bool, (J p).toReal = 1 := sum_toReal J
    have hpart : (∑ p ∈ T_eq, (J p).toReal) + (∑ p ∈ T_neq, (J p).toReal) =
        ∑ p : Bool × Bool, (J p).toReal := by
      simp [T_eq, T_neq, Fintype.sum_prod_type]
      ring
    linarith
  linarith

private theorem theorem_8_aux (c14 : ℕ) (hc14 : 1 ≤ c14)
    (h14 : ∀ {m w q : ℕ}, 1 ≤ w → 1 ≤ q → ∀ {Out : Type} [Fintype Out]
      (f : DepthQForest m w Out q) {α : ℝ}, 0 < α → α ≤ 1 / (c14 : ℝ) →
      ∀ (t : ℕ → ℝ), 1 ≤ t 0 → (∀ i, t i * ((c14 : ℝ) * (q : ℝ) * (w : ℝ) / α) ≤ t (i + 1)) →
      (∀ i : ℕ, 1 ≤ i → (i : ℝ) ≤ 8 * (q : ℝ) / α + 1 → t i ≤ (m : ℝ) / 2) →
      ∀ (S : Finset (Fin m → Out)) (hS : S.Nonempty),
        Real.sqrt (8 / (S.card : ℝ)) ≤ (2 : ℝ) ^ (-t 0) →
        dist f.outputPMF (uniformOfFinset S hS) ≤ 1 - (2 : ℝ) ^ (-t 0) →
        let s := max 1 f.supportBound
        ∃ (k : ℕ) (D_k : Finset (Fin s → Word w)) (hD_k : D_k.Nonempty) (T : Finset (Fin m)),
          1 ≤ k ∧ (k : ℝ) ≤ 8 * (q : ℝ) / α + 1 ∧ t k ≤ (T.card : ℝ) ∧
          Real.logb 2 (S.card : ℝ) - 8 * t (k - 1) * ((q : ℝ) * (w : ℝ) / α) ^ 2 ≤
            minEntropy
              ((uniformOfFinset D_k hD_k).map fun x => f.eval (extendFin (fun _ => false) x)) ∧
          (∀ x ∈ D_k, f.eval (extendFin (fun _ => false) x) ∈ S) ∧
          (∀ i ∈ T, ∀ j ∈ T, i ≠ j →
            IsEpsIndep ((uniformOfFinset D_k hD_k).map fun x =>
              (f.eval (extendFin (fun _ => false) x) i,
               f.eval (extendFin (fun _ => false) x) j)) (5 * α)))
    (α : ℝ) (hα_pos : 0 < α) (hα_le100 : α ≤ 1 / 100) (hα_le14 : α ≤ 1 / (c14 : ℝ))
    (Kmax c₁ c₀ c C : ℕ) (hKmax : 8 / α + 1 ≤ (Kmax : ℝ)) (hc₁ : c₁ = 20)
    (hc₀ : c₀ = c₁ * Kmax + 20) (hc_eq : c = c₀ + 10)
    (hC₁ : c₀ + 20 ≤ C) (hC₂ : 640000 ≤ C) (hC₃ : (c14 : ℝ) / α ≤ (C : ℝ))
    (hc_pos : 1 ≤ c) :
    ∀ {m w q : ℕ}, 2 ≤ w → Real.logb 2 m ≤ (w : ℝ) →
      ∀ (hw : 1 ≤ w) (_hdiv : w ^ (c * (q + 1)) ∣ m)
        (f : DepthQForest m w (Fin (c * (q + 1)) → CMOut) q),
        1 - 2 * (2 : ℝ) ^ (-(m : ℝ) / (w : ℝ) ^ (C * (q + 1))) ≤
          dist (f.outputPMF.map transposeCMOut) (cmPredPMF (c * (q + 1)) m w hw) := by
  classical
  intro m w q hw2 hlogm hw1 hdiv f
  let r : ℕ := c * (q + 1)
  have hr_pos : 1 ≤ r := Nat.mul_pos hc_pos (Nat.succ_pos q)
  have hw_posR : (0 : ℝ) < (w : ℝ) := by positivity
  by_cases hm_lt : m < w ^ (C * (q + 1))
  · have hratio_lt : (m : ℝ) / (w : ℝ) ^ (C * (q + 1)) < 1 := by
      rw [div_lt_one (by positivity)]; exact_mod_cast hm_lt
    have hrpow_gt : (1 / 2 : ℝ) < (2 : ℝ) ^ (-(m : ℝ) / (w : ℝ) ^ (C * (q + 1))) := by
      have h1 : (-1 : ℝ) < -(m : ℝ) / (w : ℝ) ^ (C * (q + 1)) := by rw [neg_div]; linarith
      have h2 := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) h1
      simpa [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)] using h2
    linarith [dist_nonneg (x := f.outputPMF.map transposeCMOut) (y := cmPredPMF r m w hw1)]
  · push Not at hm_lt
    have hm_pos : 1 ≤ m := by
      have : 1 ≤ w ^ (C * (q + 1)) := Nat.one_le_pow _ _ (by omega)
      omega
    obtain ⟨S_tr, hS_tr_ne, hS_tr_card, hS_tr_card_ge, hmap_S, hS_tr_mem⟩ :=
      theorem_8_S_tr hw2 hw1 hr_pos hdiv
    rcases Nat.eq_zero_or_pos q with rfl | hq_pos
    · have hpure : f.outputPMF = PMF.pure (f.eval fun _ _ => false) :=
        depth_zero_outputPMF_eq_pure f
      have hdist_eq : dist (f.outputPMF.map transposeCMOut) (cmPredPMF r m w hw1) =
          dist f.outputPMF (uniformOfFinset S_tr hS_tr_ne) := by
        rw [← hmap_S]
        exact dist_map_eq_of_injective f.outputPMF (uniformOfFinset S_tr hS_tr_ne)
          (transposeCMOutEquiv r m).injective
      rw [hdist_eq, hpure]
      have hdist := dist_pure_uniformOfFinset_ge (f.eval fun _ _ => false) S_tr hS_tr_ne
      have hdiv_w : w ∣ m := dvd_trans (dvd_pow_self w (Nat.ne_of_gt hr_pos)) hdiv
      have hm_div_eq : ((m / w : ℕ) : ℝ) = (m : ℝ) / (w : ℝ) := by
        have hmul : (m / w) * w = m := Nat.div_mul_cancel hdiv_w
        exact (eq_div_iff hw_posR.ne').mpr (by exact_mod_cast hmul)
      have hpow_le : (w : ℝ) ≤ (w : ℝ) ^ (C * (0 + 1)) := by
        simpa using (le_self_pow₀ (by exact_mod_cast hw1) (by omega : C * (0 + 1) ≠ 0))
      have hexp_le : (m : ℝ) / (w : ℝ) ^ (C * (0 + 1)) ≤ ((m / w : ℕ) : ℝ) := by
        rw [hm_div_eq]
        exact div_le_div_of_nonneg_left (Nat.cast_nonneg m) hw_posR hpow_le
      have hcard_rpow : (2 : ℝ) ^ ((m / w : ℕ) : ℝ) ≤ (S_tr.card : ℝ) := by
        exact_mod_cast (by simpa using hS_tr_card_ge : 2 ^ (m / w) ≤ S_tr.card)
      have h1 : 1 / (S_tr.card : ℝ) ≤ (2 : ℝ) ^ (-(m : ℝ) / (w : ℝ) ^ (C * (0 + 1))) := by
        calc 1 / (S_tr.card : ℝ) ≤ 1 / (2 : ℝ) ^ ((m / w : ℕ) : ℝ) :=
              one_div_le_one_div_of_le (by positivity) hcard_rpow
          _ = (2 : ℝ) ^ (-((m / w : ℕ) : ℝ)) := by rw [Real.rpow_neg (by norm_num), one_div]
          _ ≤ (2 : ℝ) ^ (-(m : ℝ) / (w : ℝ) ^ (C * (0 + 1))) := by
              rw [neg_div]
              exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg hexp_le)
      linarith [show (2 : ℝ) ^ (-(m : ℝ) / (w : ℝ) ^ (C * (0 + 1))) ≤
        2 * (2 : ℝ) ^ (-(m : ℝ) / (w : ℝ) ^ (C * (0 + 1))) by
        linarith [Real.rpow_pos_of_pos two_pos (-(m : ℝ) / (w : ℝ) ^ (C * (0 + 1)))]]
    · by_contra hcontra
      push Not at hcontra
      have hm_le_pow : m ≤ 2 ^ w := by
        have hmR : (m : ℝ) ≤ (2 : ℝ) ^ (w : ℝ) := by
          have h1 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hlogm
          rwa [Real.rpow_logb two_pos (by norm_num) (by exact_mod_cast hm_pos)] at h1
        exact_mod_cast (by simpa using hmR : (m : ℝ) ≤ ((2 ^ w : ℕ) : ℝ))
      have hCw : C * (q + 1) ≤ w := by
        have h1 : 2 ^ (C * (q + 1)) ≤ 2 ^ w :=
          (Nat.pow_le_pow_left hw2 _).trans (hm_lt.trans hm_le_pow)
        exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp h1
      have hw_ge_2C : 2 * C ≤ w := by
        have h2q : 2 ≤ q + 1 := by omega
        calc 2 * C = C * 2 := mul_comm 2 C
          _ ≤ C * (q + 1) := Nat.mul_le_mul_left C h2q
          _ ≤ w := hCw
      have hw_ge_640k_nat : 640000 ≤ w := by omega
      have hc14_α_le_w : (c14 : ℝ) / α ≤ (w : ℝ) :=
        hC₃.trans (by exact_mod_cast (by omega : C ≤ w))
      have hqw : q ≤ w := by
        have hC1 : 1 ≤ C := by omega
        calc q ≤ 1 * (q + 1) := by omega
          _ ≤ C * (q + 1) := Nat.mul_le_mul_right _ hC1
          _ ≤ w := hCw
      have hclog_le_w : Nat.clog 2 m ≤ w := (Nat.clog_le_iff_le_pow (by norm_num)).mpr hm_le_pow
      let t : ℕ → ℝ := fun i =>
        (m : ℝ) * (w : ℝ) ^ ((c₁ : ℤ) * (i : ℤ) - ((c₀ * (q + 1) : ℕ) : ℤ))
      have ht0_eq : t 0 = (m : ℝ) / (w : ℝ) ^ (c₀ * (q + 1)) := by
        simp only [t, Nat.cast_zero, mul_zero, zero_sub, zpow_neg, zpow_natCast, div_eq_mul_inv]
      have ht0_ge1 : 1 ≤ t 0 := by
        rw [ht0_eq, one_le_div (by positivity)]
        have h1 : c₀ * (q + 1) ≤ C * (q + 1) := Nat.mul_le_mul_right _ (by omega)
        have h2 : w ^ (c₀ * (q + 1)) ≤ m := (Nat.pow_le_pow_right hw1 h1).trans hm_lt
        exact_mod_cast h2
      have ht_grow : ∀ i, t i * ((c14 : ℝ) * (q : ℝ) * (w : ℝ) / α) ≤ t (i + 1) := by
        intro i
        have hti_pos : 0 < t i := by simp only [t]; positivity
        have hstep : t (i + 1) = t i * (w : ℝ) ^ c₁ := by
          simp only [t, Nat.cast_add, Nat.cast_one]
          rw [mul_assoc, ← zpow_natCast (w : ℝ) c₁, ← zpow_add₀ hw_posR.ne']
          congr 2; ring
        rw [hstep]
        refine mul_le_mul_of_nonneg_left ?_ hti_pos.le
        have hqR : (q : ℝ) ≤ (w : ℝ) := by exact_mod_cast hqw
        have h3 : (c14 : ℝ) * (q : ℝ) * (w : ℝ) / α = ((c14 : ℝ) / α) * (q : ℝ) * (w : ℝ) := by
          ring
        rw [h3]
        calc ((c14 : ℝ) / α) * (q : ℝ) * (w : ℝ) ≤ (w : ℝ) * (w : ℝ) * (w : ℝ) := by gcongr
          _ = (w : ℝ) ^ 3 := by ring
          _ ≤ (w : ℝ) ^ c₁ := pow_le_pow_right₀ (by exact_mod_cast hw1) (by omega)
      have ht_half : ∀ i : ℕ, 1 ≤ i → (i : ℝ) ≤ 8 * (q : ℝ) / α + 1 → t i ≤ (m : ℝ) / 2 := by
        intro i _ hi_le
        have hi_nat : i ≤ Kmax * q := by
          have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_pos
          have hR : (i : ℝ) ≤ ((Kmax * q : ℕ) : ℝ) := by
            calc (i : ℝ) ≤ (8 / α) * (q : ℝ) + 1 := by
                  linarith [show 8 * (q : ℝ) / α = (8 / α) * (q : ℝ) by ring]
              _ ≤ (8 / α + 1) * (q : ℝ) := by nlinarith
              _ ≤ (Kmax : ℝ) * (q : ℝ) := by gcongr
              _ = ((Kmax * q : ℕ) : ℝ) := by push_cast; ring
          exact_mod_cast hR
        have hexp_pos : c₁ * i + 1 ≤ c₀ * (q + 1) := by
          have : i ≤ Kmax * (q + 1) := hi_nat.trans (Nat.mul_le_mul_left _ (Nat.le_succ q))
          have h1 : c₁ * i ≤ c₁ * Kmax * (q + 1) := by
            rw [mul_assoc]; exact Nat.mul_le_mul_left c₁ this
          have h2 : c₁ * Kmax * (q + 1) + 1 ≤ (c₁ * Kmax + 20) * (q + 1) := by
            rw [add_mul]; omega
          rw [← hc₀] at h2
          omega
        have hexp_sub : ((c₁ : ℤ) * (i : ℤ) - ((c₀ * (q + 1) : ℕ) : ℤ)) =
            -((c₀ * (q + 1) - c₁ * i : ℕ) : ℤ) := by omega
        have hti_eq : t i = (m : ℝ) / (w : ℝ) ^ (c₀ * (q + 1) - c₁ * i) := by
          simp only [t, hexp_sub, zpow_neg, zpow_natCast, div_eq_mul_inv]
        rw [hti_eq]
        have hpow_ge : (2 : ℝ) ≤ (w : ℝ) ^ (c₀ * (q + 1) - c₁ * i) := by
          have h1 : 1 ≤ c₀ * (q + 1) - c₁ * i := by omega
          have h2 : w ≤ w ^ (c₀ * (q + 1) - c₁ * i) := Nat.le_self_pow (by omega) w
          exact_mod_cast hw2.trans h2
        exact div_le_div_of_nonneg_left (Nat.cast_nonneg m) (by positivity) hpow_ge
      have hε_lb : Real.sqrt (8 / (S_tr.card : ℝ)) ≤ (2 : ℝ) ^ (-t 0) := by
        have ht0_le : 2 * t 0 + 3 ≤ ((m / w : ℕ) : ℝ) := by
          have h5 : 2 * t 0 + 3 ≤ 5 * t 0 := by linarith
          have hm_div_eq : (m : ℝ) / (w : ℝ) - 1 ≤ ((m / w : ℕ) : ℝ) := by
            have hcast : (w : ℝ) * ((m / w : ℕ) : ℝ) + (w : ℝ) > (m : ℝ) := by
              have h1 := Nat.div_add_mod m w
              have h2 := Nat.mod_lt m (by omega : 0 < w)
              exact_mod_cast (by omega : w * (m / w) + w > m)
            rw [sub_le_iff_le_add, div_le_iff₀ hw_posR]
            linarith
          have hw_ge_6w : 6 * (w : ℝ) ≤ (w : ℝ) ^ (c₀ * (q + 1)) := by
            have h1 : 6 ≤ w := by omega
            have hc₀2 : 2 ≤ c₀ := by omega
            have h2_exp : 2 ≤ c₀ * (q + 1) :=
              hc₀2.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos q))
            have h2 : w ^ 2 ≤ w ^ (c₀ * (q + 1)) := Nat.pow_le_pow_right hw1 h2_exp
            have h3 : 6 * w ≤ w ^ 2 := by
              calc 6 * w ≤ w * w := Nat.mul_le_mul_right w h1
                _ = w ^ 2 := (sq w).symm
            exact_mod_cast h3.trans h2
          have h5t : 5 * t 0 + 1 ≤ (m : ℝ) / (w : ℝ) := by
            rw [ht0_eq]
            have hle1 : 5 * ((m : ℝ) / (w : ℝ) ^ (c₀ * (q + 1))) ≤
                5 / 6 * ((m : ℝ) / (w : ℝ)) := by
              calc 5 * ((m : ℝ) / (w : ℝ) ^ (c₀ * (q + 1)))
                  = 5 * (m : ℝ) / (w : ℝ) ^ (c₀ * (q + 1)) := by ring
                _ ≤ 5 * (m : ℝ) / (6 * (w : ℝ)) :=
                    div_le_div_of_nonneg_left (by positivity) (by positivity) hw_ge_6w
                _ = 5 / 6 * ((m : ℝ) / (w : ℝ)) := by ring
            have hm_ge_6w : (6 : ℝ) * (w : ℝ) ≤ (m : ℝ) := by
              have hC2 : 2 ≤ C * (q + 1) :=
                (by omega : 2 ≤ C).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos q))
              have h2 : w ^ 2 ≤ m := (Nat.pow_le_pow_right hw1 hC2).trans hm_lt
              have h3 : 6 * w ≤ w ^ 2 := by
                have h6 : 6 ≤ w := by omega
                calc 6 * w ≤ w * w := Nat.mul_le_mul_right w h6
                  _ = w ^ 2 := (sq w).symm
              exact_mod_cast h3.trans h2
            have h_one : (1 : ℝ) ≤ 1 / 6 * ((m : ℝ) / (w : ℝ)) := by
              calc (1 : ℝ) = (w : ℝ) / (w : ℝ) := (div_self hw_posR.ne').symm
                _ ≤ (1 / 6 * (m : ℝ)) / (w : ℝ) :=
                    div_le_div_of_nonneg_right (by linarith) hw_posR.le
                _ = 1 / 6 * ((m : ℝ) / (w : ℝ)) := by ring
            linarith
          linarith
        have hpow_le : (2 : ℝ) ^ (2 * t 0 + 3) ≤ (S_tr.card : ℝ) := by
          have h1 : (2 : ℝ) ^ (2 * t 0 + 3) ≤ (2 : ℝ) ^ ((m / w : ℕ) : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) ht0_le
          have h2 : (2 : ℝ) ^ ((m / w : ℕ) : ℝ) ≤ (S_tr.card : ℝ) := by
            exact_mod_cast (by simpa using hS_tr_card_ge : 2 ^ (m / w) ≤ S_tr.card)
          exact h1.trans h2
        have hdiv_le : 8 / (S_tr.card : ℝ) ≤ ((2 : ℝ) ^ (-t 0)) ^ 2 := by
          have h8 : (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) := by norm_num
          have hrhs : ((2 : ℝ) ^ (-t 0)) ^ 2 = (2 : ℝ) ^ (-(2 * t 0)) := by
            rw [sq, ← Real.rpow_add two_pos]; congr 1; ring
          rw [hrhs, div_le_iff₀ (by positivity : (0 : ℝ) < (S_tr.card : ℝ))]
          calc (8 : ℝ) = (2 : ℝ) ^ (-(2 * t 0)) * (2 : ℝ) ^ (2 * t 0 + 3) := by
                rw [← Real.rpow_add two_pos, show -(2 * t 0) + (2 * t 0 + 3) = 3 by ring, ← h8]
            _ ≤ (2 : ℝ) ^ (-(2 * t 0)) * (S_tr.card : ℝ) :=
                mul_le_mul_of_nonneg_left hpow_le (by positivity)
        calc Real.sqrt (8 / (S_tr.card : ℝ)) ≤ Real.sqrt (((2 : ℝ) ^ (-t 0)) ^ 2) :=
              Real.sqrt_le_sqrt hdiv_le
          _ = (2 : ℝ) ^ (-t 0) := Real.sqrt_sq (by positivity)
      have hdist_le : dist f.outputPMF (uniformOfFinset S_tr hS_tr_ne) ≤ 1 - (2 : ℝ) ^ (-t 0) := by
        have hdist_eq : dist f.outputPMF (uniformOfFinset S_tr hS_tr_ne) =
            dist (f.outputPMF.map transposeCMOut) (cmPredPMF r m w hw1) := by
          rw [← hmap_S]
          exact (dist_map_eq_of_injective f.outputPMF (uniformOfFinset S_tr hS_tr_ne)
            (transposeCMOutEquiv r m).injective).symm
        have hC_le_t0 : (m : ℝ) / (w : ℝ) ^ (C * (q + 1)) ≤ t 0 := by
          rw [ht0_eq]
          have h1 : c₀ * (q + 1) ≤ C * (q + 1) := Nat.mul_le_mul_right _ (by omega)
          exact div_le_div_of_nonneg_left (Nat.cast_nonneg m) (by positivity)
            (pow_le_pow_right₀ (by exact_mod_cast hw1) h1)
        have hrpow_le : (2 : ℝ) ^ (-t 0) ≤ (2 : ℝ) ^ (-(m : ℝ) / (w : ℝ) ^ (C * (q + 1))) := by
          rw [neg_div]
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg hC_le_t0)
        have hrpow_pos : (0 : ℝ) < (2 : ℝ) ^ (-(m : ℝ) / (w : ℝ) ^ (C * (q + 1))) :=
          Real.rpow_pos_of_pos (by norm_num) _
        rw [← hdist_eq] at hcontra
        linarith
      obtain ⟨k, D_k, hD_k, T, hk1, hk_le, hT_card, hminH, hsupp_S, hindep⟩ :=
        h14 hw1 hq_pos f hα_pos hα_le14 t ht0_ge1 ht_grow ht_half S_tr hS_tr_ne hε_lb hdist_le
      have hk_nat : k ≤ Kmax * q := by
        have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_pos
        have hR : (k : ℝ) ≤ ((Kmax * q : ℕ) : ℝ) := by
          calc (k : ℝ) ≤ (8 / α) * (q : ℝ) + 1 := by
                linarith [show 8 * (q : ℝ) / α = (8 / α) * (q : ℝ) by ring]
            _ ≤ (8 / α + 1) * (q : ℝ) := by nlinarith
            _ ≤ (Kmax : ℝ) * (q : ℝ) := by gcongr
            _ = ((Kmax * q : ℕ) : ℝ) := by push_cast; ring
        exact_mod_cast hR
      let b : ℕ := c₀ * (q + 1) - c₁ * k
      have hb_eq : c₁ * k ≤ c₀ * (q + 1) := by
        have : k ≤ Kmax * (q + 1) := hk_nat.trans (Nat.mul_le_mul_left _ (Nat.le_succ q))
        have h1 : c₁ * k ≤ c₁ * Kmax * (q + 1) := by
          rw [mul_assoc]; exact Nat.mul_le_mul_left c₁ this
        exact h1.trans (Nat.mul_le_mul_right (q + 1) (by omega))
      have hb_le_c0 : b + 20 ≤ c₀ * (q + 1) := by
        have h20 : 20 ≤ c₁ * k := by rw [hc₁]; exact Nat.le_mul_of_pos_right 20 hk1
        dsimp [b]; omega
      have hb_le_w : b ≤ w := by
        have : c₀ * (q + 1) ≤ C * (q + 1) := Nat.mul_le_mul_right _ (by omega)
        omega
      have hm_lb21 : w ^ (b + 3 + 8) ≤ m := by
        have h1 : b + 3 + 8 ≤ C * (q + 1) := by
          have : c₀ * (q + 1) ≤ C * (q + 1) := Nat.mul_le_mul_right _ (by omega)
          omega
        exact (Nat.pow_le_pow_right hw1 h1).trans hm_lt
      let A_T : Finset ℕ := T.image Fin.val
      have htk_eq : t k = (m : ℝ) / (w : ℝ) ^ b := by
        have hexp : ((c₁ : ℤ) * (k : ℤ) - ((c₀ * (q + 1) : ℕ) : ℤ)) = -(b : ℤ) := by omega
        simp only [t, hexp, zpow_neg, zpow_natCast, div_eq_mul_inv]
      have hA_T_card : (m : ℝ) / (w : ℝ) ^ b ≤ (A_T.card : ℝ) := by
        rw [Finset.card_image_of_injective T Fin.val_injective, ← htk_eq]
        exact hT_card
      obtain ⟨n, h, cs, hh_le, hn_lb, hdisj_cs, hcs_prop⟩ :=
        lemma_21 (m := m) (ℓ := w) (b := b) (c := 3) hw2 hclog_le_w hb_le_w
          (by omega : 3 ≤ w) hm_lb21 (A := A_T) (fun x hx => by
            rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; exact i.2) hA_T_card
      have hrow_lt : h + 2 < r := by
        have h1 : h + 2 ≤ b + 9 := by omega
        have h2 : b + 9 ≤ c₀ * (q + 1) := by omega
        have h3 : c₀ * (q + 1) ≤ c * (q + 1) := Nat.mul_le_mul_right _ (by omega)
        change h + 2 < c * (q + 1)
        omega
      let row_idx : Fin r := ⟨h + 2, hrow_lt⟩
      let L : ℕ := w ^ (row_idx.1 + 1)
      have hL_eq : L = w ^ (h + 3) := rfl
      have hL_pos : 0 < L := pow_pos (by omega) _
      have hL_div : L ∣ m := dvd_trans (pow_dvd_pow w (by omega : row_idx.1 + 1 ≤ r)) hdiv
      let P_set : Finset ℕ := Finset.univ.image fun u : Fin n => (cs u).1
      have hP_inj : Function.Injective fun u : Fin n => (cs u).1 := by
        intro u₁ u₂ heq
        by_contra hne
        have hd := hdisj_cs u₁ u₂ hne
        rw [Finset.disjoint_left] at hd
        have hc₁ := (hcs_prop u₁).1
        have hc₂ := (hcs_prop u₂).1
        exact hd (Finset.mem_Icc.mpr ⟨le_rfl, (hc₁.1.trans hc₁.2.1).le⟩)
          (Finset.mem_Icc.mpr ⟨heq.symm.le, heq.le.trans (hc₂.1.trans hc₂.2.1).le⟩)
      have hP_card : P_set.card = n := by
        rw [Finset.card_image_of_injective Finset.univ hP_inj, Finset.card_fin]
      let emb : Fin n ↪o ℕ := P_set.orderEmbOfFin hP_card
      choose σ hσ_eq using fun v : Fin n =>
        Finset.mem_image.mp (Finset.orderEmbOfFin_mem P_set hP_card v)
      have hσ_mono : ∀ {v₁ v₂ : Fin n}, v₁ < v₂ → (cs (σ v₁)).2.2 < (cs (σ v₂)).1 := by
        intro v₁ v₂ hv
        have hp_lt : (cs (σ v₁)).1 < (cs (σ v₂)).1 := by
          rw [(hσ_eq v₁).2, (hσ_eq v₂).2]; exact emb.strictMono hv
        have hne : σ v₁ ≠ σ v₂ := fun heq => by rw [heq] at hp_lt; exact lt_irrefl _ hp_lt
        have hd := hdisj_cs (σ v₁) (σ v₂) hne
        rw [Finset.disjoint_left] at hd
        have hc₁ := (hcs_prop (σ v₁)).1
        have hc₂ := (hcs_prop (σ v₂)).1
        by_contra hge
        push Not at hge
        rcases le_or_gt (cs (σ v₂)).2.2 (cs (σ v₁)).2.2 with h21 | h12
        · exact hd (Finset.mem_Icc.mpr ⟨(hp_lt.trans (hc₂.1.trans hc₂.2.1)).le, h21⟩)
            (Finset.mem_Icc.mpr ⟨(hc₂.1.trans hc₂.2.1).le, le_rfl⟩)
        · exact hd (Finset.mem_Icc.mpr ⟨(hc₁.1.trans hc₁.2.1).le, le_rfl⟩)
            (Finset.mem_Icc.mpr ⟨hge, h12.le⟩)
      let k_odd : ℕ := n / 2
      have hk_odd_ge : (n : ℝ) / 3 ≤ (k_odd : ℝ) := by
        have hn_ge_1000 : 1000 ≤ n := by
          have h5 : b + 11 + 9 ≤ c₀ * (q + 1) := by omega
          have h6 : w ^ (b + 11) * w ^ 9 ≤ m := by
            rw [← pow_add]
            have : b + 11 + 9 ≤ C * (q + 1) := h5.trans (Nat.mul_le_mul_right _
              (le_trans (by omega : c₀ ≤ c₀ + 20) hC₁))
            exact (Nat.pow_le_pow_right hw1 this).trans hm_lt
          have h8 : 1000 ≤ w ^ 9 :=
            (by omega : 1000 ≤ w).trans (Nat.le_self_pow (by norm_num) w)
          have h9 : ((1000 : ℕ) : ℝ) ≤ (m : ℝ) / (w : ℝ) ^ (b + 11) := by
            rw [le_div_iff₀ (by positivity)]
            rw [mul_comm] at h6
            exact_mod_cast (Nat.mul_le_mul_right (w ^ (b + 11)) h8).trans h6
          exact_mod_cast (h9.trans hn_lb)
        have hnat : n ≤ 3 * (n / 2) := by omega
        have hR : (n : ℝ) ≤ 3 * ((n / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
        linarith
      let oddComet (u : Fin k_odd) : ℕ × ℕ × ℕ := cs (σ ⟨2 * u.1 + 1, by omega⟩)
      have htail_ge_L : ∀ v : Fin n, L ≤ (cs v).2.1 - (cs v).1 := fun v => by
        have hc := hcs_prop v
        have h1 : w ^ 3 * w ^ h ≤ w ^ 3 * ((cs v).2.2 - (cs v).2.1) :=
          Nat.mul_le_mul_left _ hc.2.2.2.2.2.1
        have h2 : w ^ 3 * w ^ h = L := by rw [hL_eq, ← pow_add, add_comm 3 h]
        exact h2 ▸ h1.trans hc.1.2.2
      have hodd_j_ge_L : ∀ u : Fin k_odd, L ≤ (oddComet u).2.1 := fun u => by
        have h1 := htail_ge_L (σ ⟨2 * u.1 + 1, by omega⟩)
        dsimp [oddComet]
        omega
      let I_u (u : Fin k_odd) : Finset (Fin (m / L)) :=
        Finset.Icc
          ⟨(oddComet u).2.1 / L - 1, by
            have hlt : (oddComet u).2.1 < m :=
              (hcs_prop (σ ⟨2 * u.1 + 1, by omega⟩)).1.2.1.trans
                (hcs_prop (σ ⟨2 * u.1 + 1, by omega⟩)).2.1
            have hdiv_lt : (oddComet u).2.1 / L < m / L :=
              Nat.div_lt_of_lt_mul (by rw [Nat.mul_div_cancel' hL_div]; exact hlt)
            exact (Nat.sub_le _ _).trans_lt hdiv_lt⟩
          ⟨(oddComet u).2.2 / L,
            Nat.div_lt_of_lt_mul (by
              rw [Nat.mul_div_cancel' hL_div]
              exact (hcs_prop (σ ⟨2 * u.1 + 1, by omega⟩)).2.1)⟩
      have hI_disj : Pairwise fun u₁ u₂ : Fin k_odd => Disjoint (I_u u₁) (I_u u₂) := by
        have hlt_disj : ∀ {u₁ u₂ : Fin k_odd}, u₁ < u₂ → Disjoint (I_u u₁) (I_u u₂) := by
          intro u₁ u₂ hu
          have hgap1 := hσ_mono (show (⟨2 * u₁.1 + 1, by omega⟩ : Fin n) < ⟨2 * u₁.1 + 2, by omega⟩
            from Fin.mk_lt_mk.mpr (by omega))
          have hgap2 := hσ_mono (show (⟨2 * u₁.1 + 2, by omega⟩ : Fin n) < ⟨2 * u₂.1 + 1, by omega⟩
            from Fin.mk_lt_mk.mpr (by omega))
          have ht1 := htail_ge_L (σ ⟨2 * u₁.1 + 2, by omega⟩)
          have ht2 := htail_ge_L (σ ⟨2 * u₂.1 + 1, by omega⟩)
          have hjk1 := (hcs_prop (σ ⟨2 * u₁.1 + 2, by omega⟩)).1.2.1
          have hjk2 := (hcs_prop (σ ⟨2 * u₂.1 + 1, by omega⟩)).1.2.1
          have h_dist : (oddComet u₁).2.2 + 2 * L ≤ (oddComet u₂).2.1 := by
            dsimp [oddComet]; omega
          have hdiv_step : (oddComet u₁).2.2 / L + 2 ≤ (oddComet u₂).2.1 / L := by
            have h1 : ((oddComet u₁).2.2 + 2 * L) / L = (oddComet u₁).2.2 / L + 2 :=
              Nat.add_mul_div_right _ _ hL_pos
            exact h1 ▸ Nat.div_le_div_right h_dist
          rw [Finset.disjoint_left]
          intro b' hb₁ hb₂
          simp only [I_u, Finset.mem_Icc] at hb₁ hb₂
          have hb₁' : b'.1 ≤ (oddComet u₁).2.2 / L := hb₁.2
          have hb₂' : (oddComet u₂).2.1 / L - 1 ≤ b'.1 := hb₂.1
          omega
        intro u₁ u₂ hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hlt_disj hlt
        · exact (hlt_disj hgt).symm
      have hk_m1 : t (k - 1) * (w : ℝ) ^ 20 = t k := by
        simp only [t]
        rw [← hc₁, ← zpow_natCast (w : ℝ) c₁, mul_assoc (m : ℝ), ← zpow_add₀ hw_posR.ne']
        congr 2
        rw [Nat.cast_sub hk1]
        push_cast
        ring
      have htk_m1_ge1 : 1 ≤ t (k - 1) := by
        have h0_nn : (0 : ℤ) ≤ (c₁ : ℤ) * ((k - 1 : ℕ) : ℤ) :=
          mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        have hpow_ge : (w : ℝ) ^ (-((c₀ * (q + 1) : ℕ) : ℤ)) ≤
            (w : ℝ) ^ ((c₁ : ℤ) * ((k - 1 : ℕ) : ℤ) - ((c₀ * (q + 1) : ℕ) : ℤ)) :=
          zpow_le_zpow_right₀ (by exact_mod_cast hw1)
            (by simpa using sub_le_sub_right h0_nn ((c₀ * (q + 1) : ℕ) : ℤ))
        have h0_ge : 1 ≤ (m : ℝ) * (w : ℝ) ^ (-((c₀ * (q + 1) : ℕ) : ℤ)) := by
          simpa [t] using ht0_ge1
        exact h0_ge.trans (mul_le_mul_of_nonneg_left hpow_ge (Nat.cast_nonneg m))
      have hn_lb' : t k / (w : ℝ) ^ 11 ≤ (n : ℝ) := by
        rw [htk_eq, div_div, ← pow_add]
        exact hn_lb
      have h_u_data : ∀ u : Fin k_odd,
          ∃ j_fin k_fin : Fin m, j_fin < k_fin ∧ j_fin ∈ T ∧ k_fin ∈ T ∧
            L ≤ j_fin.1 ∧ (k_fin.1 - j_fin.1) * w ^ 2 ≤ L ∧ (I_u u).card ≤ 3 ∧
            ∀ b' : Fin (m / L), j_fin.1 / L - 1 ≤ b'.1 → b'.1 ≤ k_fin.1 / L → b' ∈ I_u u := by
        intro u
        have hc := hcs_prop (σ ⟨2 * u.1 + 1, by omega⟩)
        let j_fin : Fin m := ⟨(oddComet u).2.1, hc.1.2.1.trans hc.2.1⟩
        let k_fin : Fin m := ⟨(oddComet u).2.2, hc.2.1⟩
        have hj_T : j_fin ∈ T := by
          rcases Finset.mem_image.mp hc.2.2.2.1 with ⟨j', hj'T, hj'eq⟩
          have : j' = j_fin := Fin.ext hj'eq
          rwa [← this]
        have hk_T : k_fin ∈ T := by
          rcases Finset.mem_image.mp hc.2.2.2.2.1 with ⟨k', hk'T, hk'eq⟩
          have : k' = k_fin := Fin.ext hk'eq
          rwa [← this]
        have hdiff_w2 : (k_fin.1 - j_fin.1) * w ^ 2 ≤ L := by
          have h1 : k_fin.1 - j_fin.1 ≤ w ^ (h + 1) := hc.2.2.2.2.2.2
          have h2 : w ^ (h + 1) * w ^ 2 = L := by
            rw [hL_eq, ← pow_add, show h + 1 + 2 = h + 3 by omega]
          exact h2 ▸ Nat.mul_le_mul_right (w ^ 2) h1
        have hI_card_le : (I_u u).card ≤ 3 := by
          have hdiff : k_fin.1 - j_fin.1 ≤ L := by
            have h1 : k_fin.1 - j_fin.1 ≤ w ^ (h + 1) := hc.2.2.2.2.2.2
            rw [hL_eq]
            exact h1.trans (Nat.pow_le_pow_right hw1 (by omega))
          have hdiv_step : (oddComet u).2.2 / L ≤ (oddComet u).2.1 / L + 1 := by
            have hkl : k_fin.1 ≤ j_fin.1 + L := by omega
            calc (oddComet u).2.2 / L ≤ (j_fin.1 + L) / L := Nat.div_le_div_right hkl
              _ = (oddComet u).2.1 / L + 1 := by rw [Nat.add_div_right _ hL_pos]
          simp only [I_u, Fin.card_Icc]
          change (oddComet u).2.2 / L + 1 - ((oddComet u).2.1 / L - 1) ≤ 3
          omega
        refine ⟨j_fin, k_fin, hc.1.2.1, hj_T, hk_T, hodd_j_ge_L u, hdiff_w2, hI_card_le, ?_⟩
        intro b' hlo hhi
        simp only [I_u, Finset.mem_Icc]
        exact ⟨hlo, hhi⟩
      exact theorem_8_entropy_contradiction hw1 (by omega : 1280000 ≤ w) hqw hdiv f
        α hα_pos hα_le100 c14 hc14 hc14_α_le_w row_idx (t (k - 1)) (t k) htk_m1_ge1 hk_m1
        n k_odd hn_lb' hk_odd_ge S_tr hS_tr_card hS_tr_mem D_k hD_k T hminH hsupp_S hindep
        I_u hI_disj h_u_data

/-- **Theorem 8** (Viola, CCC 2023, Section 6): for `r = c * (q + 1)` and `w ≥ max(2, log₂ m)`
with `w^r ∣ m`, any depth-`q` forest with word size `w` fails to sample `CMPred(Π)` within
statistical distance `1 - 2 · 2^{-m / w^{C(q+1)}}`. -/
theorem theorem_8 :
    ∃ c C : ℕ, 1 ≤ c ∧ 1 ≤ C ∧ ∀ {m w q : ℕ},
      2 ≤ w → Real.logb 2 m ≤ (w : ℝ) →
      ∀ (hw : 1 ≤ w) (_hdiv : w ^ (c * (q + 1)) ∣ m)
        (f : DepthQForest m w (Fin (c * (q + 1)) → CMOut) q),
        1 - 2 * (2 : ℝ) ^ (-(m : ℝ) / (w : ℝ) ^ (C * (q + 1))) ≤
          dist (f.outputPMF.map transposeCMOut) (cmPredPMF (c * (q + 1)) m w hw) := by
  obtain ⟨c14, hc14, h14⟩ := theorem_14
  let α : ℝ := min (1 / 100 : ℝ) (1 / (c14 : ℝ))
  have hα_pos : 0 < α := lt_min (by norm_num) (by positivity)
  have hα_le100 : α ≤ 1 / 100 := min_le_left _ _
  have hα_le14 : α ≤ 1 / (c14 : ℝ) := min_le_right _ _
  let Kmax : ℕ := Nat.ceil (8 / α + 1)
  let c₁ : ℕ := 20
  let c₀ : ℕ := c₁ * Kmax + 20
  let c : ℕ := c₀ + 10
  let C : ℕ := max (c₀ + 20) (max 640000 (Nat.ceil ((c14 : ℝ) / α)))
  have hc_pos : 1 ≤ c := by omega
  have hC_pos : 1 ≤ C := le_trans (by omega : 1 ≤ c₀ + 20) (le_max_left _ _)
  exact ⟨c, C, hc_pos, hC_pos,
    theorem_8_aux c14 hc14 h14 α hα_pos hα_le100 hα_le14 Kmax c₁ c₀ c C
      (Nat.le_ceil _) rfl rfl rfl (le_max_left _ _)
      (le_trans (le_max_left _ _) (le_max_right _ _))
      (le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_right _ _) (le_max_right _ _)))
      hc_pos⟩

/-! ### 2. Unconditional Non-Vacuity Witness -/

/-- Non-degenerate witness inhabiting the hypotheses of `theorem_8` at `q = 1`. -/
private theorem theorem_8_nonvacuous :
    ∃ (c C : ℕ), 1 ≤ c ∧ 1 ≤ C ∧
      ∃ (m w q : ℕ) (hw1 : 1 ≤ w)
        (f : DepthQForest m w (Fin (c * (q + 1)) → CMOut) q),
        w ^ (c * (q + 1)) ∣ m ∧ 2 ≤ w ∧ Real.logb 2 m ≤ (w : ℝ) ∧
        1 - 2 * (2 : ℝ) ^ (-(m : ℝ) / (w : ℝ) ^ (C * (q + 1))) ≤
          dist (f.outputPMF.map transposeCMOut) (cmPredPMF (c * (q + 1)) m w hw1) := by
  obtain ⟨c, C, hc, hC, h8⟩ := theorem_8
  let k : ℕ := 2 * c + 5
  let w : ℕ := 2 ^ k
  let q : ℕ := 1
  let r : ℕ := c * (q + 1)
  let m : ℕ := w ^ r
  have hw2 : 2 ≤ w := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega : 1 ≤ k))
  have hw1 : 1 ≤ w := by omega
  have hdiv : w ^ r ∣ m := dvd_refl m
  have hck_le : r * k ≤ w := by
    have haux : ∀ n : ℕ, 4 * n ^ 2 + 10 * n ≤ 2 ^ (2 * n + 5) := by
      intro n
      induction n with
      | zero => norm_num
      | succ n ih =>
        have hlin : 8 * n + 14 ≤ 3 * 2 ^ (2 * n + 5) := by
          have hpow : 2 * n + 5 ≤ 2 ^ (2 * n + 5) := by
            have := Nat.lt_pow_self (a := 2) (by norm_num : 1 < 2) (n := 2 * n + 5)
            omega
          omega
        calc 4 * (n + 1) ^ 2 + 10 * (n + 1)
            = (4 * n ^ 2 + 10 * n) + (8 * n + 14) := by ring
          _ ≤ 2 ^ (2 * n + 5) + 3 * 2 ^ (2 * n + 5) := Nat.add_le_add ih hlin
          _ = 2 ^ (2 * (n + 1) + 5) := by
              rw [show 2 * (n + 1) + 5 = (2 * n + 5) + 2 by omega, pow_add]
              ring
    have hrk : r * k = 4 * c ^ 2 + 10 * c := by dsimp [r, k, q]; ring
    rw [hrk]
    exact haux c
  have hlog : Real.logb 2 m ≤ (w : ℝ) := by
    have hm_eq : (m : ℝ) = (2 : ℝ) ^ (r * k : ℕ) := by
      have : m = 2 ^ (k * r) := by dsimp [m, w]; rw [← pow_mul]
      rw [this, mul_comm k r]
      norm_cast
    rw [hm_eq, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
    exact_mod_cast hck_le
  let t0 : DTree ℕ (Word w) (Fin r → CMOut) :=
    .node 0 fun word => .leaf (fun _ => if word 0 then .hatStar else .hatO)
  have ht0_depth : t0.depth ≤ 1 := by
    simp only [t0, DTree.depth_node]
    have hsup : Finset.univ.sup (fun word : Word w =>
        (DTree.leaf (fun _ : Fin r => if word 0 then CMOut.hatStar else CMOut.hatO) :
          DTree ℕ (Word w) (Fin r → CMOut)).depth) = 0 := by
      refine le_antisymm (Finset.sup_le fun word _ => by simp) (Nat.zero_le _)
    rw [hsup]
  let f : DepthQForest m w (Fin r → CMOut) q := ⟨fun _ => t0, fun _ => ht0_depth⟩
  exact ⟨c, C, hc, hC, m, w, q, hw1, f, hdiv, hw2, hlog, h8 hw2 hlog hw1 hdiv f⟩

end Papers.lipics_ccc_2023_26


